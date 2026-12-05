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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Papers.arxiv_2606_21779.AffineEquiv
public import Papers.arxiv_2606_21779.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The AES Finite Field `𝔽_{2⁸}` and Cryptographic Properties of Field Inversion

This module formalizes Section 3.3 and Table 2 of Victor Duarte Melo,
*FrogBard-512: Design and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function*
(`arXiv:2606.21779`, `main.tex:200-226`).

## Main definitions

* `Papers.arxiv_2606_21779.aesPoly`: the Rijndael modulus `X⁸ + X⁴ + X³ + X + 1 ∈ 𝔽₂[X]`.
* `Bits8`, `GF256`: the AES finite field `𝔽_{2⁸} ≃+* 𝔽₂[X] / (aesPoly)` realized on 8-bit
  polynomial coordinate vectors and linked canonically to `Byte` (`BitVec 8`).
* `aesAffine`, `aesSBox`, `aesSBoxInv`: the AES affine bijection and AES S-box `S_AES`
  (Daemen–Rijmen 2002) with its exact inverse.
* `bitPerm`, `croackInAffine`, `croackOutAffine`: byte bit permutations `BP_p`
  (`output[k] = input[p[k]]`, matching Table 2's caption `main.tex:212`).
* `croackPin`, `croackPout`, `croackA`, `croackB`, `croackCounter`: the exact Table 2 metadata
  (`main.tex:210-226`) for `j ∈ {0, 1, 2, 3}`.
* `croackBox`, `croackBoxInv`: the four CroackBoxes
  `S_j(x) = BP_{p^{out}_j}(S_AES(BP_{p^{in}_j}(x ⊕ a_j))) ⊕ b_j` and their exact inverses.

## Main results

* `instFieldGF256`, `gf256RingEquivQuotient`: `GF256` is a characteristic-2 field isomorphic to
  `𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)`.
* `aesSBox_bijective`, `aesSBox_diffUniformity`, `aesSBox_nonlinearity`, `aesSBox_algDegree`:
  `S_AES` is bijective, has differential uniformity `4`, nonlinearity `112`, and degree `7`.
* `croackBoxInv_croackBox`, `croackBox_croackBoxInv`, `croackBox_bijective`: each CroackBox `S_j`
  is a bijection with explicit inverse `croackBoxInv j`.
* `croackBox_no_fixed_point`, `croackBox_no_opposite_fixed_point`: none of the four CroackBoxes
  from Table 2 has any fixed point (`S_j(x) ≠ x`) or opposite fixed point (`S_j(x) ≠ x ⊕ 0xff`)
  (`main.tex:206`).
* `croackBox_diffUniformity`, `croackBox_nonlinearity`, `croackBox_algDegree`: every CroackBox
  `S_j` (`j = 0, 1, 2, 3`) preserves differential uniformity `4`, nonlinearity `112`, and
  algebraic degree `7` from `S_AES` via affine equivalence (`main.tex:208`).
-/

public section

namespace Papers.arxiv_2606_21779

open Cslib

/-! ### Pure-Boolean 8-bit coordinate vector `Bits8` and AES `GF(2⁸)` arithmetic -/

/-- Explicit 8-bit tuple `(b₀, …, b₇)` representing a byte or degree-`< 8` polynomial over `𝔽₂`.
Pure-Boolean operations avoid `Nat.bitwise` overhead during kernel verification. -/
@[ext]
structure Bits8 where
  /-- Bit 0 (constant term). -/
  b0 : Bool
  /-- Bit 1 (`X` coefficient). -/
  b1 : Bool
  /-- Bit 2 (`X²` coefficient). -/
  b2 : Bool
  /-- Bit 3 (`X³` coefficient). -/
  b3 : Bool
  /-- Bit 4 (`X⁴` coefficient). -/
  b4 : Bool
  /-- Bit 5 (`X⁵` coefficient). -/
  b5 : Bool
  /-- Bit 6 (`X⁶` coefficient). -/
  b6 : Bool
  /-- Bit 7 (`X⁷` coefficient). -/
  b7 : Bool
  deriving DecidableEq

/-- Zero element of `Bits8`. -/
@[expose] def Bits8.zero : Bits8 :=
  ⟨false, false, false, false, false, false, false, false⟩

/-- Multiplicative identity `1` of `Bits8`. -/
@[expose] def Bits8.one : Bits8 :=
  ⟨true, false, false, false, false, false, false, false⟩

/-- Bitwise XOR on `Bits8`. -/
@[expose] def Bits8.xor (a b : Bits8) : Bits8 :=
  ⟨a.b0 ^^ b.b0, a.b1 ^^ b.b1, a.b2 ^^ b.b2, a.b3 ^^ b.b3,
   a.b4 ^^ b.b4, a.b5 ^^ b.b5, a.b6 ^^ b.b6, a.b7 ^^ b.b7⟩

/-- Read bit `i : Fin 8` of `Bits8`. -/
@[expose] def Bits8.get (x : Bits8) : Fin 8 → Bool
  | ⟨0, _⟩ => x.b0
  | ⟨1, _⟩ => x.b1
  | ⟨2, _⟩ => x.b2
  | ⟨3, _⟩ => x.b3
  | ⟨4, _⟩ => x.b4
  | ⟨5, _⟩ => x.b5
  | ⟨6, _⟩ => x.b6
  | ⟨7, _⟩ => x.b7

/-- Construct a `Bits8` from an 8-bit function `Fin 8 → Bool`. -/
@[expose] def Bits8.ofFn (f : Fin 8 → Bool) : Bits8 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- Convert a `Byte` (`BitVec 8`) to `Bits8`. -/
@[expose] def byteToBits8 (x : Byte) : Bits8 :=
  ⟨x.getLsbD 0, x.getLsbD 1, x.getLsbD 2, x.getLsbD 3,
   x.getLsbD 4, x.getLsbD 5, x.getLsbD 6, x.getLsbD 7⟩

/-- Convert `Bits8` to a `Byte` (`BitVec 8`). -/
@[expose] def bits8ToByte (x : Bits8) : Byte :=
  BitString.equivBitVec x.get

/-- Equivalence `Byte ≃ Bits8`. -/
@[expose] def byteEquivBits8 : Byte ≃ Bits8 where
  toFun := byteToBits8
  invFun := bits8ToByte
  left_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bits8ToByte, show i = (⟨i, hi⟩ : Fin 8).val from rfl, BitString.getLsbD_equivBitVec]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv x := by
    ext <;> simp only [byteToBits8, bits8ToByte]
    · exact BitString.getLsbD_equivBitVec x.get 0
    · exact BitString.getLsbD_equivBitVec x.get 1
    · exact BitString.getLsbD_equivBitVec x.get 2
    · exact BitString.getLsbD_equivBitVec x.get 3
    · exact BitString.getLsbD_equivBitVec x.get 4
    · exact BitString.getLsbD_equivBitVec x.get 5
    · exact BitString.getLsbD_equivBitVec x.get 6
    · exact BitString.getLsbD_equivBitVec x.get 7

/-- Equivalence `Bits8 ≃ Vec2 8`. -/
@[expose] def bits8EquivVec2 : Bits8 ≃ Vec2 8 :=
  byteEquivBits8.symm.trans byteEquivVec2

/-- Bit extraction from `Bits8.ofFn`. -/
theorem bits8_ofFn_get (f : Fin 8 → Bool) (k : Fin 8) : (Bits8.ofFn f).get k = f k := by
  fin_cases k <;> rfl

/-- Extensionality for `Bits8` via `Bits8.get`. -/
theorem bits8_ext_get {x y : Bits8} (h : ∀ k : Fin 8, x.get k = y.get k) : x = y :=
  Bits8.ext (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)

/-- `byteToBits8` preserves bitwise XOR. -/
theorem byteToBits8_xor (x y : Byte) :
    byteToBits8 (x ^^^ y) = (byteToBits8 x).xor (byteToBits8 y) := by
  ext <;> simp [byteToBits8, Bits8.xor]

/-- Coordinate evaluation of `bits8EquivVec2`. -/
theorem bits8EquivVec2_apply (x : Bits8) (i : Fin 8) :
    bits8EquivVec2 x i = BitString.bitVal (ZMod 2) (x.get i) := by
  change byteEquivVec2 (bits8ToByte x) i = BitString.bitVal (ZMod 2) (x.get i)
  rw [byteEquivVec2_apply, bits8ToByte, BitString.getLsbD_equivBitVec]

/-- `bits8EquivVec2` maps `Bits8.zero` to `0 : Vec2 8`. -/
theorem bits8EquivVec2_zero : bits8EquivVec2 Bits8.zero = 0 := by
  funext i
  rw [bits8EquivVec2_apply]
  fin_cases i <;> rfl

/-- Unsigned integer value `0..255` of a `Bits8`. -/
@[expose] def Bits8.toNat (x : Bits8) : ℕ :=
  (if x.b0 then 1 else 0) + (if x.b1 then 2 else 0) + (if x.b2 then 4 else 0) +
  (if x.b3 then 8 else 0) + (if x.b4 then 16 else 0) + (if x.b5 then 32 else 0) +
  (if x.b6 then 64 else 0) + (if x.b7 then 128 else 0)

/-- Construct `Bits8` from an unsigned byte constant `0..255`. -/
@[expose] def Bits8.ofNat (n : ℕ) : Bits8 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1,
   (n / 16) % 2 == 1, (n / 32) % 2 == 1, (n / 64) % 2 == 1, (n / 128) % 2 == 1⟩

/-- Multiplication by `X` modulo `X⁸ + X⁴ + X³ + X + 1` (`0x1b`) on `Bits8`. -/
@[expose] def Bits8.xtime (a : Bits8) : Bits8 :=
  ⟨a.b7, a.b0 ^^ a.b7, a.b1, a.b2 ^^ a.b7, a.b3 ^^ a.b7, a.b4, a.b5, a.b6⟩

/-- Multiplication in the AES field `𝔽_{2⁸} = 𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)` on `Bits8`. -/
@[expose] def Bits8.gfMul (a b : Bits8) : Bits8 :=
  let a1 := a.xtime
  let a2 := a1.xtime
  let a3 := a2.xtime
  let a4 := a3.xtime
  let a5 := a4.xtime
  let a6 := a5.xtime
  let a7 := a6.xtime
  let r0 := if b.b0 then a else Bits8.zero
  let r1 := if b.b1 then r0.xor a1 else r0
  let r2 := if b.b2 then r1.xor a2 else r1
  let r3 := if b.b3 then r2.xor a3 else r2
  let r4 := if b.b4 then r3.xor a4 else r3
  let r5 := if b.b5 then r4.xor a5 else r4
  let r6 := if b.b6 then r5.xor a6 else r5
  if b.b7 then r6.xor a7 else r6

/-- Fast linear squaring in `𝔽_{2⁸} = 𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)` on `Bits8`
(proved equal to `a.gfMul a` for all 256 elements in `gfSq_eq_gfMul`). -/
@[expose] def Bits8.gfSq (a : Bits8) : Bits8 :=
  ⟨a.b0 ^^ a.b4 ^^ a.b6,
   a.b4 ^^ a.b6 ^^ a.b7,
   a.b1 ^^ a.b5,
   a.b4 ^^ a.b5 ^^ a.b6 ^^ a.b7,
   a.b2 ^^ a.b4 ^^ a.b7,
   a.b5 ^^ a.b6,
   a.b3 ^^ a.b5,
   a.b6 ^^ a.b7⟩

/-- Multiplicative inversion `a ↦ a²⁵⁴` (sending `0 ↦ 0`) in `𝔽_{2⁸}` on `Bits8`. -/
@[expose] def Bits8.gfInv (a : Bits8) : Bits8 :=
  let a2 := a.gfSq
  let a4 := a2.gfSq
  let a8 := a4.gfSq
  let a16 := a8.gfSq
  let a32 := a16.gfSq
  let a64 := a32.gfSq
  let a128 := a64.gfSq
  ((a2.gfMul a4).gfMul (a8.gfMul a16)).gfMul ((a32.gfMul a64).gfMul a128)

/-- Field trace `Tr(x) = b₅ ⊕ b₇` on `Bits8`. -/
@[expose] def Bits8.gfTraceBool (x : Bits8) : Bool :=
  x.b5 ^^ x.b7

/-- Bitwise dot-product parity on `Bits8`. -/
@[expose] def Bits8.dotBool (m z : Bits8) : Bool :=
  (m.b0 && z.b0) ^^ (m.b1 && z.b1) ^^ (m.b2 && z.b2) ^^ (m.b3 && z.b3) ^^
    (m.b4 && z.b4) ^^ (m.b5 && z.b5) ^^ (m.b6 && z.b6) ^^ (m.b7 && z.b7)

/-- Forward AES linear map on `Bits8`:
`y ↦ y ⊕ ROTL₁(y) ⊕ ROTL₂(y) ⊕ ROTL₃(y) ⊕ ROTL₄(y)`. -/
@[expose] def Bits8.aesLin (y : Bits8) : Bits8 :=
  ⟨y.b0 ^^ y.b7 ^^ y.b6 ^^ y.b5 ^^ y.b4,
   y.b1 ^^ y.b0 ^^ y.b7 ^^ y.b6 ^^ y.b5,
   y.b2 ^^ y.b1 ^^ y.b0 ^^ y.b7 ^^ y.b6,
   y.b3 ^^ y.b2 ^^ y.b1 ^^ y.b0 ^^ y.b7,
   y.b4 ^^ y.b3 ^^ y.b2 ^^ y.b1 ^^ y.b0,
   y.b5 ^^ y.b4 ^^ y.b3 ^^ y.b2 ^^ y.b1,
   y.b6 ^^ y.b5 ^^ y.b4 ^^ y.b3 ^^ y.b2,
   y.b7 ^^ y.b6 ^^ y.b5 ^^ y.b4 ^^ y.b3⟩

/-- `Bits8.aesLin` is `𝔽₂`-linear with respect to `Bits8.xor`. -/
theorem aesLin_xor (x y : Bits8) : (x.xor y).aesLin = x.aesLin.xor y.aesLin := by
  have h5 : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
      ((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3) ^^ (a4 ^^ b4)) =
        ((a0 ^^ a1 ^^ a2 ^^ a3 ^^ a4) ^^ (b0 ^^ b1 ^^ b2 ^^ b3 ^^ b4)) := by
    intro a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    have h2 : ∀ u v w z : Bool, ((u ^^ v) ^^ (w ^^ z)) = ((u ^^ w) ^^ (v ^^ z)) := by
      intro u v w z; cases u <;> cases v <;> cases w <;> cases z <;> rfl
    rw [h2 a0 b0 a1 b1, h2 _ _ a2 b2, h2 _ _ a3 b3, h2 _ _ a4 b4]
  ext <;> simp only [Bits8.aesLin, Bits8.xor] <;> exact h5 _ _ _ _ _ _ _ _ _ _

/-- Inverse AES linear map on `Bits8`:
`z ↦ ROTL₁(z) ⊕ ROTL₃(z) ⊕ ROTL₆(z)`. -/
@[expose] def Bits8.aesLinInv (z : Bits8) : Bits8 :=
  ⟨z.b7 ^^ z.b5 ^^ z.b2,
   z.b0 ^^ z.b6 ^^ z.b3,
   z.b1 ^^ z.b7 ^^ z.b4,
   z.b2 ^^ z.b0 ^^ z.b5,
   z.b3 ^^ z.b1 ^^ z.b6,
   z.b4 ^^ z.b2 ^^ z.b7,
   z.b5 ^^ z.b3 ^^ z.b0,
   z.b6 ^^ z.b4 ^^ z.b1⟩

/-- Depth-1 Boolean universal checker. -/
@[expose] def allB (f : Bool → Bool) : Bool :=
  f false && f true

/-- Depth-8 binary-tree universal checker over all 256 elements of `Bits8`. -/
@[expose] def allBits8 (p : Bits8 → Bool) : Bool :=
  allB fun b0 ↦ allB fun b1 ↦ allB fun b2 ↦ allB fun b3 ↦
  allB fun b4 ↦ allB fun b5 ↦ allB fun b6 ↦ allB fun b7 ↦
    p ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

private theorem of_allB {f : Bool → Bool} (h : allB f = true) (b : Bool) : f b = true := by
  simp only [allB, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

/-- Soundness of the depth-8 universal checker `allBits8`. -/
theorem of_allBits8 {p : Bits8 → Bool} (h : allBits8 p = true) (x : Bits8) : p x = true :=
  of_allB (of_allB (of_allB (of_allB (of_allB (of_allB (of_allB (of_allB h
    x.b0) x.b1) x.b2) x.b3) x.b4) x.b5) x.b6) x.b7

/-- Depth-1 binary-tree sum over `Bool`. -/
@[expose] def treeSumB {α : Type*} (add : α → α → α) (g : Bool → α) : α :=
  add (g false) (g true)

/-- Depth-8 balanced binary-tree sum over all 256 elements of `Bits8`. -/
@[expose] def treeSumBits8 {α : Type*} (add : α → α → α) (f : Bits8 → α) : α :=
  treeSumB add fun b0 ↦ treeSumB add fun b1 ↦ treeSumB add fun b2 ↦ treeSumB add fun b3 ↦
  treeSumB add fun b4 ↦ treeSumB add fun b5 ↦ treeSumB add fun b6 ↦ treeSumB add fun b7 ↦
    f ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

/-- `Bits8` is finite of cardinality 256. -/
instance instFintypeBits8 : Fintype Bits8 :=
  Fintype.ofEquiv (Vec2 8) bits8EquivVec2.symm

private lemma sum_bool_eq_treeSumB {α : Type*} [AddCommMonoid α] (g : Bool → α) :
    ∑ b : Bool, g b = treeSumB (· + ·) g := by
  simp [treeSumB, add_comm]

private theorem sum_bits8_eq_treeSumBits8 {α : Type*} [AddCommMonoid α] (f : Bits8 → α) :
    ∑ x : Bits8, f x = treeSumBits8 (· + ·) f := by
  let e : (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) ≃ Bits8 :=
    { toFun := fun ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ ↦ ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
      invFun := fun x ↦ ⟨x.b0, x.b1, x.b2, x.b3, x.b4, x.b5, x.b6, x.b7⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv e _ f fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type, sum_bool_eq_treeSumB]
  rfl

/-- `GF(2⁸)` field element represented by its 8 polynomial bits over `𝔽₂`. -/
@[ext]
structure GF256 where
  /-- Underlying 8-bit polynomial coordinate vector. -/
  bits : Bits8
  deriving DecidableEq

/-- Equivalence `GF256 ≃ Bits8`. -/
@[expose] def gf256EquivBits8 : GF256 ≃ Bits8 where
  toFun := GF256.bits
  invFun := GF256.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeGF256 : Fintype GF256 :=
  Fintype.ofEquiv Bits8 gf256EquivBits8.symm

/-! ### Ring isomorphism `GF256 ≃+* 𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)` and `Field GF256` -/

/-- The AES irreducible polynomial `X⁸ + X⁴ + X³ + X + 1` over `𝔽₂`. -/
noncomputable def aesPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1

/-- The AES quotient ring `𝔽₂[X] / (aesPoly)`. -/
abbrev AESQuot := Polynomial (ZMod 2) ⧸ Ideal.span ({aesPoly} : Set (Polynomial (ZMod 2)))

/-- Polynomial lift of a `Bits8` vector into `𝔽₂[X]` of degree `< 8`. -/
noncomputable def bits8ToPoly (a : Bits8) : Polynomial (ZMod 2) :=
  ∑ i : Fin 8, Polynomial.C (BitString.bitVal (ZMod 2) (a.get i)) * Polynomial.X ^ i.val

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bitVal_xor (a b : Bool) :
    BitString.bitVal (ZMod 2) (a ^^ b) =
      BitString.bitVal (ZMod 2) a + BitString.bitVal (ZMod 2) b := by
  cases a <;> cases b <;> rfl

/-- `bits8EquivVec2` translates `Bits8.xor` into vector addition in `Vec2 8`. -/
theorem bits8EquivVec2_xor (x y : Bits8) :
    bits8EquivVec2 (x.xor y) = bits8EquivVec2 x + bits8EquivVec2 y := by
  funext i
  have hget : (x.xor y).get i = (x.get i ^^ y.get i) := by fin_cases i <;> rfl
  rw [bits8EquivVec2_apply, hget, bitVal_xor, Pi.add_apply,
    bits8EquivVec2_apply, bits8EquivVec2_apply]

private lemma bits8ToPoly_zero : bits8ToPoly Bits8.zero = 0 := by
  simp only [bits8ToPoly, Fin.sum_univ_eight]
  simp [Bits8.zero, Bits8.get, BitString.bitVal]

private lemma bits8ToPoly_one : bits8ToPoly Bits8.one = 1 := by
  simp only [bits8ToPoly, Fin.sum_univ_eight]
  simp [Bits8.one, Bits8.get, BitString.bitVal]

private lemma bits8ToPoly_xor (a b : Bits8) :
    bits8ToPoly (a.xor b) = bits8ToPoly a + bits8ToPoly b := by
  simp only [bits8ToPoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hget : (a.xor b).get i = (a.get i ^^ b.get i) := by
    fin_cases i <;> rfl
  rw [hget, bitVal_xor, map_add, add_mul]

private lemma coeff_bits8ToPoly (a : Bits8) (k : ℕ) :
    (bits8ToPoly a).coeff k =
      if hk : k < 8 then BitString.bitVal (ZMod 2) (a.get ⟨k, hk⟩) else 0 := by
  change (Polynomial.lcoeff (ZMod 2) k) (bits8ToPoly a) = _
  rw [bits8ToPoly, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.val := by omega
    simp [hne]

private lemma bits8ToPoly_injective : Function.Injective bits8ToPoly := by
  intro a b h
  have hbit : ∀ b₁ b₂ : Bool,
      BitString.bitVal (ZMod 2) b₁ = BitString.bitVal (ZMod 2) b₂ → b₁ = b₂ := by
    intro b₁ b₂ hb; cases b₁ <;> cases b₂ <;> simp_all [BitString.bitVal]
  have hget : ∀ i : Fin 8, a.get i = b.get i := fun i ↦ by
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i.val) h
    simp only [coeff_bits8ToPoly, i.isLt, dite_true] at hc
    exact hbit _ _ hc
  exact Bits8.ext (hget 0) (hget 1) (hget 2) (hget 3) (hget 4) (hget 5) (hget 6) (hget 7)

private lemma natDegree_bits8ToPoly_lt (a : Bits8) : (bits8ToPoly a).natDegree < 8 := by
  by_cases ha : bits8ToPoly a = 0
  · simp [ha]
  · rw [Polynomial.natDegree_lt_iff_degree_lt ha]
    refine (Polynomial.degree_lt_iff_coeff_zero _ 8).mpr fun m hm ↦ ?_
    rw [coeff_bits8ToPoly]
    split_ifs with h
    · omega
    · rfl

private lemma aesPoly_monic : aesPoly.Monic := by
  unfold aesPoly
  have hlt : (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)).degree <
      (Polynomial.X ^ 8 : Polynomial (ZMod 2)).degree := by
    compute_degree!
  have h1 : Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 =
      (Polynomial.X ^ 8 : Polynomial (ZMod 2)) +
        (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1) := by ring
  rw [h1]
  exact (Polynomial.monic_X_pow 8).add_of_left hlt

private lemma natDegree_aesPoly : aesPoly.natDegree = 8 := by
  unfold aesPoly
  compute_degree!

/-- Canonical quotient map `GF256 → 𝔽₂[X] / (aesPoly)`. -/
noncomputable def toAESQuot (a : GF256) : AESQuot :=
  Ideal.Quotient.mk (Ideal.span {aesPoly}) (bits8ToPoly a.bits)

/-- `toAESQuot` is injective because distinct degree-`< 8` polynomials differ by degree `< 8`. -/
theorem toAESQuot_injective : Function.Injective toAESQuot := by
  intro a b h
  rw [toAESQuot, toAESQuot, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at h
  have hsub_zero : bits8ToPoly a.bits - bits8ToPoly b.bits = 0 := by
    by_contra hne
    have hle : aesPoly.natDegree ≤ (bits8ToPoly a.bits - bits8ToPoly b.bits).natDegree :=
      aesPoly_monic.natDegree_le_of_dvd hne h
    have hlt : (bits8ToPoly a.bits - bits8ToPoly b.bits).natDegree < 8 := by
      have h1 := natDegree_bits8ToPoly_lt a.bits
      have h2 := natDegree_bits8ToPoly_lt b.bits
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
    rw [natDegree_aesPoly] at hle
    omega
  exact GF256.ext (bits8ToPoly_injective (sub_eq_zero.mp hsub_zero))

/-- `Bits8.xtime` implements multiplication by `X` modulo `aesPoly`. -/
theorem mk_bits8ToPoly_xtime (a : Bits8) :
    Ideal.Quotient.mk (Ideal.span {aesPoly}) (bits8ToPoly a.xtime) =
      Ideal.Quotient.mk (Ideal.span {aesPoly}) (Polynomial.X * bits8ToPoly a) := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  have hpoly : bits8ToPoly a.xtime - Polynomial.X * bits8ToPoly a =
      Polynomial.C (BitString.bitVal (ZMod 2) a.b7) * aesPoly := by
    ext k
    rw [Polynomial.coeff_sub, coeff_bits8ToPoly, Polynomial.coeff_C_mul]
    have hX : (Polynomial.X * bits8ToPoly a).coeff k =
        match k with | 0 => 0 | j + 1 => (bits8ToPoly a).coeff j := by
      cases k with
      | zero => simp [Polynomial.mul_coeff_zero]
      | succ j => rw [Polynomial.coeff_X_mul]
    rw [hX]
    have haes : ∀ m : ℕ, aesPoly.coeff m =
        if m = 8 ∨ m = 4 ∨ m = 3 ∨ m = 1 ∨ m = 0 then (1 : ZMod 2) else 0 := by
      intro m
      simp only [aesPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 8 ∨
        (m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 8)) with
        rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h3, h4, h8⟩
      · decide
      · decide
      · decide
      · decide
      · decide
      · simp [h0, h1, h1.symm, h3, h4, h8]
    rw [haes]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ 9 ≤ k) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk9
    · simp [Bits8.xtime, Bits8.get]
    · simp only [coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        bitVal_xor, true_or, or_true, ite_true, mul_one]
      cases a.b0 <;> cases a.b7 <;> decide
    · simp only [show 2 < 8 by decide, dite_true, coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        show ¬ (2 = 8 ∨ 2 = 4 ∨ 2 = 3 ∨ 2 = 1 ∨ 2 = 0) by decide, ite_false, mul_zero]
      cases a.b1 <;> decide
    · simp only [show 3 < 8 by decide, dite_true, coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        bitVal_xor, true_or, or_true, ite_true, mul_one]
      cases a.b2 <;> cases a.b7 <;> decide
    · simp only [show 4 < 8 by decide, dite_true, coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        bitVal_xor, true_or, or_true, ite_true, mul_one]
      cases a.b3 <;> cases a.b7 <;> decide
    · simp only [show 5 < 8 by decide, dite_true, coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        show ¬ (5 = 8 ∨ 5 = 4 ∨ 5 = 3 ∨ 5 = 1 ∨ 5 = 0) by decide, ite_false, mul_zero]
      cases a.b4 <;> decide
    · simp only [show 6 < 8 by decide, dite_true, coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        show ¬ (6 = 8 ∨ 6 = 4 ∨ 6 = 3 ∨ 6 = 1 ∨ 6 = 0) by decide, ite_false, mul_zero]
      cases a.b5 <;> decide
    · simp only [show 7 < 8 by decide, dite_true, coeff_bits8ToPoly, Bits8.xtime, Bits8.get,
        show ¬ (7 = 8 ∨ 7 = 4 ∨ 7 = 3 ∨ 7 = 1 ∨ 7 = 0) by decide, ite_false, mul_zero]
      cases a.b6 <;> decide
    · simp only [show ¬ (8 < 8) by decide, dite_false, coeff_bits8ToPoly, show 7 < 8 by decide,
        dite_true, Bits8.get, true_or, ite_true, mul_one, zero_sub]
      cases a.b7 <;> decide
    · cases k with
      | zero => omega
      | succ j =>
        have hk8 : ¬ (j + 1 < 8) := by omega
        have hj8 : ¬ (j < 8) := by omega
        have hne : ¬ (j + 1 = 8 ∨ j + 1 = 4 ∨ j + 1 = 3 ∨ j + 1 = 1 ∨ j + 1 = 0) := by omega
        simp only [hk8, dite_false, coeff_bits8ToPoly, hj8, sub_self, hne, ite_false, mul_zero]
  exact ⟨Polynomial.C (BitString.bitVal (ZMod 2) a.b7), by rw [hpoly, mul_comm]⟩

/-- `Bits8.gfMul` implements polynomial multiplication modulo `aesPoly`. -/
theorem mk_bits8ToPoly_gfMul (a b : Bits8) :
    Ideal.Quotient.mk (Ideal.span {aesPoly}) (bits8ToPoly (a.gfMul b)) =
      Ideal.Quotient.mk (Ideal.span {aesPoly}) (bits8ToPoly a) *
        Ideal.Quotient.mk (Ideal.span {aesPoly}) (bits8ToPoly b) := by
  let q := Ideal.Quotient.mk (Ideal.span {aesPoly})
  have hterm : ∀ (c : Bool) (u : Bits8),
      q (bits8ToPoly (if c then u else Bits8.zero)) =
        q (Polynomial.C (BitString.bitVal (ZMod 2) c)) * q (bits8ToPoly u) := by
    intro c u; cases c <;> simp [q, bits8ToPoly_zero, BitString.bitVal]
  have hstep : ∀ (c : Bool) (r u : Bits8),
      q (bits8ToPoly (if c then r.xor u else r)) =
        q (bits8ToPoly r) + q (Polynomial.C (BitString.bitVal (ZMod 2) c)) * q (bits8ToPoly u) := by
    intro c r u
    cases c <;> simp [q, bits8ToPoly_xor, BitString.bitVal, map_add, map_one, map_zero]
  have hxt : ∀ u : Bits8, q (bits8ToPoly u.xtime) = q Polynomial.X * q (bits8ToPoly u) := fun u ↦ by
    simpa [q] using mk_bits8ToPoly_xtime u
  change q (bits8ToPoly (a.gfMul b)) = q (bits8ToPoly a) * q (bits8ToPoly b)
  unfold Bits8.gfMul
  dsimp only
  simp only [hstep, hterm, hxt]
  have hb : q (bits8ToPoly b) =
      ∑ i : Fin 8,
        q (Polynomial.C (BitString.bitVal (ZMod 2) (b.get i))) * q Polynomial.X ^ i.val := by
    simp only [bits8ToPoly, map_sum, map_mul, map_pow]
  rw [hb, Fin.sum_univ_eight]
  simp only [Bits8.get, Fin.val_zero, Fin.val_one, Fin.val_two]
  change _ = q (bits8ToPoly a) *
    (q (Polynomial.C (BitString.bitVal (ZMod 2) b.b0)) * q Polynomial.X ^ 0 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b1)) * q Polynomial.X ^ 1 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b2)) * q Polynomial.X ^ 2 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b3)) * q Polynomial.X ^ 3 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b4)) * q Polynomial.X ^ 4 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b5)) * q Polynomial.X ^ 5 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b6)) * q Polynomial.X ^ 6 +
     q (Polynomial.C (BitString.bitVal (ZMod 2) b.b7)) * q Polynomial.X ^ 7)
  ring

private theorem gfSq_eq_gfMul_all :
    allBits8 (fun a ↦ a.gfSq == a.gfMul a) = true := by
  decide

/-- The linear squaring formula `Bits8.gfSq` agrees with `a.gfMul a` for all 256 elements. -/
theorem gfSq_eq_gfMul (a : Bits8) : a.gfSq = a.gfMul a :=
  beq_iff_eq.mp (of_allBits8 gfSq_eq_gfMul_all a)

/-- Every nonzero `Bits8` satisfies `a * a⁻¹ = 1` in `GF(2⁸)` (verified over all 256 elements). -/
theorem gfMul_gfInv_all :
    allBits8 (fun a ↦ a == Bits8.zero || a.gfMul a.gfInv == Bits8.one) = true := by
  decide

theorem gfMul_gfInv {a : Bits8} (ha : a ≠ Bits8.zero) : a.gfMul a.gfInv = Bits8.one := by
  have h := of_allBits8 gfMul_gfInv_all a
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.resolve_left ha

theorem bits8_xor_assoc (a b c : Bits8) : (a.xor b).xor c = a.xor (b.xor c) := by
  ext <;> simp [Bits8.xor]

theorem bits8_zero_xor (a : Bits8) : Bits8.zero.xor a = a := by
  ext <;> simp [Bits8.xor, Bits8.zero]

theorem bits8_xor_zero (a : Bits8) : a.xor Bits8.zero = a := by
  ext <;> simp [Bits8.xor, Bits8.zero]

theorem bits8_xor_comm (a b : Bits8) : a.xor b = b.xor a := by
  ext <;> simp [Bits8.xor, Bool.xor_comm]

theorem bits8_xor_self (a : Bits8) : a.xor a = Bits8.zero := by
  ext <;> simp [Bits8.xor, Bits8.zero]

private lemma toAESQuot_zero : toAESQuot ⟨Bits8.zero⟩ = 0 := by
  simp [toAESQuot, bits8ToPoly_zero]

private lemma toAESQuot_one : toAESQuot ⟨Bits8.one⟩ = 1 := by
  simp [toAESQuot, bits8ToPoly_one]

private lemma toAESQuot_xor (a b : Bits8) :
    toAESQuot ⟨a.xor b⟩ = toAESQuot ⟨a⟩ + toAESQuot ⟨b⟩ := by
  simp [toAESQuot, bits8ToPoly_xor]

private lemma toAESQuot_mul (a b : Bits8) :
    toAESQuot ⟨a.gfMul b⟩ = toAESQuot ⟨a⟩ * toAESQuot ⟨b⟩ :=
  mk_bits8ToPoly_gfMul a b

/-- `CommRing` structure on `GF256`, transporting ring identities via `toAESQuot_injective`. -/
instance instCommRingGF256 : CommRing GF256 where
  zero := ⟨Bits8.zero⟩
  one := ⟨Bits8.one⟩
  add a b := ⟨a.bits.xor b.bits⟩
  neg a := a
  sub a b := ⟨a.bits.xor b.bits⟩
  mul a b := ⟨a.bits.gfMul b.bits⟩
  nsmul n a := if n % 2 = 0 then ⟨Bits8.zero⟩ else a
  zsmul n a := if n % 2 = 0 then ⟨Bits8.zero⟩ else a
  nsmul_zero a := rfl
  nsmul_succ n a := by
    change (if (n + 1) % 2 = 0 then (⟨Bits8.zero⟩ : GF256) else a) =
      ⟨(if n % 2 = 0 then (⟨Bits8.zero⟩ : GF256) else a).bits.xor a.bits⟩
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · have h1' : (n + 1) % 2 ≠ 0 := by omega
      simp [h0, h1', bits8_zero_xor]
    · have h0' : (n + 1) % 2 = 0 := by omega
      have hne : n % 2 ≠ 0 := by omega
      simp [h0', hne, bits8_xor_self]
  zsmul_zero' a := rfl
  zsmul_succ' n a := by
    change (if ((n : ℤ) + 1) % 2 = 0 then (⟨Bits8.zero⟩ : GF256) else a) =
      ⟨(if (n : ℤ) % 2 = 0 then (⟨Bits8.zero⟩ : GF256) else a).bits.xor a.bits⟩
    have hmod : (((n : ℤ) + 1) % 2 = 0) ↔ ((n + 1) % 2 = 0) := by omega
    have hmodn : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · have h1' : (n + 1) % 2 ≠ 0 := by omega
      simp [hmod, hmodn, h0, h1', bits8_zero_xor]
    · have h0' : (n + 1) % 2 = 0 := by omega
      have hne : n % 2 ≠ 0 := by omega
      simp [hmod, hmodn, h0', hne, bits8_xor_self]
  zsmul_neg' n a := by
    change (if Int.negSucc n % 2 = 0 then (⟨Bits8.zero⟩ : GF256) else a) =
      (if ((n : ℤ) + 1) % 2 = 0 then (⟨Bits8.zero⟩ : GF256) else a)
    have h1 : (Int.negSucc n % 2 = 0) ↔ (((n : ℤ) + 1) % 2 = 0) := by omega
    simp [h1]
  add_assoc a b c := GF256.ext (bits8_xor_assoc a.bits b.bits c.bits)
  zero_add a := GF256.ext (bits8_zero_xor a.bits)
  add_zero a := GF256.ext (bits8_xor_zero a.bits)
  add_comm a b := GF256.ext (bits8_xor_comm a.bits b.bits)
  neg_add_cancel a := GF256.ext (bits8_xor_self a.bits)
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := toAESQuot_injective (by
    change toAESQuot ⟨(a.bits.gfMul b.bits).gfMul c.bits⟩ =
      toAESQuot ⟨a.bits.gfMul (b.bits.gfMul c.bits)⟩
    simp only [toAESQuot_mul, mul_assoc])
  one_mul a := toAESQuot_injective (by
    change toAESQuot ⟨Bits8.one.gfMul a.bits⟩ = toAESQuot a
    simp only [toAESQuot_mul, toAESQuot_one, one_mul])
  mul_one a := toAESQuot_injective (by
    change toAESQuot ⟨a.bits.gfMul Bits8.one⟩ = toAESQuot a
    simp only [toAESQuot_mul, toAESQuot_one, mul_one])
  zero_mul a := toAESQuot_injective (by
    change toAESQuot ⟨Bits8.zero.gfMul a.bits⟩ = toAESQuot ⟨Bits8.zero⟩
    simp only [toAESQuot_mul, toAESQuot_zero, zero_mul])
  mul_zero a := toAESQuot_injective (by
    change toAESQuot ⟨a.bits.gfMul Bits8.zero⟩ = toAESQuot ⟨Bits8.zero⟩
    simp only [toAESQuot_mul, toAESQuot_zero, mul_zero])
  left_distrib a b c := toAESQuot_injective (by
    change toAESQuot ⟨a.bits.gfMul (b.bits.xor c.bits)⟩ =
      toAESQuot ⟨(a.bits.gfMul b.bits).xor (a.bits.gfMul c.bits)⟩
    simp only [toAESQuot_mul, toAESQuot_xor, left_distrib])
  right_distrib a b c := toAESQuot_injective (by
    change toAESQuot ⟨(a.bits.xor b.bits).gfMul c.bits⟩ =
      toAESQuot ⟨(a.bits.gfMul c.bits).xor (b.bits.gfMul c.bits)⟩
    simp only [toAESQuot_mul, toAESQuot_xor, right_distrib])
  mul_comm a b := toAESQuot_injective (by
    change toAESQuot ⟨a.bits.gfMul b.bits⟩ = toAESQuot ⟨b.bits.gfMul a.bits⟩
    simp only [toAESQuot_mul, mul_comm])

/-- `GF256` is a field (`𝔽_{2⁸}`). -/
instance instFieldGF256 : Field GF256 where
  inv a := ⟨a.bits.gfInv⟩
  inv_zero := rfl
  exists_pair_ne := ⟨⟨Bits8.zero⟩, ⟨Bits8.one⟩, by decide⟩
  mul_inv_cancel a ha := by
    apply GF256.ext
    have hne : a.bits ≠ Bits8.zero := fun h ↦ ha (GF256.ext h)
    exact gfMul_gfInv hne
  nnqsmul := _
  qsmul := _

/-- `GF256` has characteristic 2. -/
instance instCharPGF256 : CharP GF256 2 :=
  ⟨fun n ↦ by
    have h2 : (2 : GF256) = 0 := by
      change (⟨Bits8.one.xor Bits8.one⟩ : GF256) = ⟨Bits8.zero⟩
      rfl
    constructor
    · intro hn
      have hmod : ((n % 2 : ℕ) : GF256) = 0 := by
        have hdiv := Nat.div_add_mod n 2
        have hcast := congrArg (fun m : ℕ ↦ (m : GF256)) hdiv
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add] at hcast
        rw [hcast, hn]
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
      · exact Nat.dvd_of_mod_eq_zero h0
      · exfalso
        rw [h1, Nat.cast_one] at hmod
        exact one_ne_zero hmod
    · rintro ⟨k, rfl⟩
      simp [h2]⟩

/-- `GF256` is an `𝔽₂`-vector space. -/
instance instModuleZMod2GF256 : Module (ZMod 2) GF256 where
  smul c x := if c = 0 then 0 else x
  one_smul x := by simp [HSMul.hSMul, SMul.smul]
  mul_smul c d x := by
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
      simp [HSMul.hSMul, SMul.smul]
  smul_zero c := by
    rcases zmod2_cases c with rfl | rfl <;> simp [HSMul.hSMul, SMul.smul]
  smul_add c x y := by
    rcases zmod2_cases c with rfl | rfl <;> simp [HSMul.hSMul, SMul.smul]
  add_smul c d x := by
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
    · simp [HSMul.hSMul, SMul.smul]
    · simp [HSMul.hSMul, SMul.smul]
    · simp [HSMul.hSMul, SMul.smul]
    · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      have hx : x + x = 0 := CharTwo.add_self_eq_zero x
      simp [HSMul.hSMul, SMul.smul, h11, hx]
  zero_smul x := by simp [HSMul.hSMul, SMul.smul]

/-- Ring homomorphism `GF256 →+* 𝔽₂[X] / (aesPoly)`. -/
noncomputable def gf256ToAESQuot : GF256 →+* AESQuot where
  toFun := toAESQuot
  map_one' := toAESQuot_one
  map_mul' a b := toAESQuot_mul a.bits b.bits
  map_zero' := toAESQuot_zero
  map_add' a b := toAESQuot_xor a.bits b.bits

/-- `GF256` is isomorphic as a ring to the AES quotient `𝔽₂[X] / (X⁸ + X⁴ + X³ + X + 1)`. -/
noncomputable def gf256RingEquivQuotient : GF256 ≃+* AESQuot := by
  have hsurj : Function.Surjective gf256ToAESQuot := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let r : Polynomial (ZMod 2) := p %ₘ aesPoly
    have hdeg : r.degree < 8 := by
      have hlt := Polynomial.degree_modByMonic_lt p aesPoly_monic
      rwa [Polynomial.degree_eq_natDegree aesPoly_monic.ne_zero, natDegree_aesPoly] at hlt
    let b : Bits8 := Bits8.ofFn fun i : Fin 8 ↦ decide (r.coeff i.val = 1)
    refine ⟨⟨b⟩, ?_⟩
    have hbp : bits8ToPoly b = r := by
      ext k
      rw [coeff_bits8ToPoly]
      split_ifs with hk
      · have hget : b.get ⟨k, hk⟩ = decide (r.coeff k = 1) := by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget]
        rcases zmod2_cases (r.coeff k) with h | h <;> simp [h, BitString.bitVal]
      · exact (Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt hk))).symm
    change Ideal.Quotient.mk (Ideal.span {aesPoly}) (bits8ToPoly b) =
      Ideal.Quotient.mk (Ideal.span {aesPoly}) p
    rw [hbp, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    have hmod : r + aesPoly * (p /ₘ aesPoly) = p := Polynomial.modByMonic_add_div p aesPoly
    refine ⟨-(p /ₘ aesPoly), ?_⟩
    have : r - p = -(aesPoly * (p /ₘ aesPoly)) := by
      calc r - p = r - (r + aesPoly * (p /ₘ aesPoly)) := by rw [hmod]
        _ = -(aesPoly * (p /ₘ aesPoly)) := by ring
    rw [this, mul_neg]
  exact RingEquiv.ofBijective gf256ToAESQuot ⟨toAESQuot_injective, hsurj⟩

/-- `𝔽₂`-linear isomorphism identifying `Vec2 8` with `GF256`. -/
def vec2EquivGF256 : Vec2 8 ≃ₗ[ZMod 2] GF256 where
  toFun v := ⟨bits8EquivVec2.symm v⟩
  invFun a := bits8EquivVec2 a.bits
  left_inv v := by simp
  right_inv a := by simp
  map_add' u v := by
    change (⟨bits8EquivVec2.symm (u + v)⟩ : GF256) =
      ⟨(bits8EquivVec2.symm u).xor (bits8EquivVec2.symm v)⟩
    apply GF256.ext
    apply bits8EquivVec2.injective
    rw [Equiv.apply_symm_apply, bits8EquivVec2_xor, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  map_smul' c v := by
    rcases zmod2_cases c with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      apply GF256.ext
      apply bits8EquivVec2.injective
      rw [Equiv.apply_symm_apply]
      exact bits8EquivVec2_zero.symm
    · simp only [one_smul, RingHom.id_apply]

/-- The finite-field inversion S-box `x ↦ x⁻¹` on `Vec2 8`. -/
@[expose] def aesInvVec : Vec2 8 → Vec2 8 :=
  invMap vec2EquivGF256

/-- `aesInvVec` computes `Bits8.gfInv` under the coordinate bijection `bits8EquivVec2`. -/
theorem aesInvVec_apply (x : Vec2 8) :
    aesInvVec x = bits8EquivVec2 (bits8EquivVec2.symm x).gfInv := by
  rw [aesInvVec, invMap_apply]
  rfl

private theorem aesInv_omega :
    (⟨Bits8.ofNat 0xbc⟩ : GF256) ^ 2 + ⟨Bits8.ofNat 0xbc⟩ + 1 = 0 := by
  change (⟨(Bits8.ofNat 0xbc).gfMul (Bits8.ofNat 0xbc) |>.xor (Bits8.ofNat 0xbc) |>.xor Bits8.one⟩ :
      GF256) = ⟨Bits8.zero⟩
  decide

/-- By Nyberg's theorem (1994), inversion in `GF256` has differential uniformity `4`. -/
theorem aesInvVec_diffUniformity : diffUniformity aesInvVec = 4 :=
  diffUniformity_invMap_eq_four vec2EquivGF256 ⟨Bits8.ofNat 0xbc⟩ aesInv_omega

/-! ### Algebraic degree 7 of `aesInvVec` -/

private theorem aesInv_even_sum_bit0 :
    treeSumBits8 (· ^^ ·) (fun x ↦ if x.b0 then false else x.gfInv.b0) = true := by
  decide

/-- The inversion map on `GF256` has exact algebraic degree `7`. -/
theorem aesInvVec_algDegree : algDegree aesInvVec = 7 := by
  apply le_antisymm
  · exact algDegree_le_pred_of_bijective (by decide) (invMap_bijective vec2EquivGF256)
  · refine le_trans ?_ (componentDeg_le_algDegree aesInvVec (Pi.single (0 : Fin 8) (1 : ZMod 2)))
    by_contra hlt
    have hle6 : componentDeg aesInvVec (Pi.single 0 1) ≤ 6 := by omega
    rw [componentDeg_le_iff_subsetMobius_eq_zero] at hle6
    let S : Finset (Fin 8) := Finset.univ.erase 0
    have hcardS : S.card = 7 := by decide
    have hzero := hle6 S (by omega)
    rw [subsetMobius_zmod2] at hzero
    let fromBits : Bits8 → Finset (Fin 8) := fun x ↦ Finset.univ.filter fun i ↦ x.get i = true
    have hsum_eq :
        (∑ T ∈ S.powerset,
            dot2 (Pi.single 0 1) (aesInvVec (bitStringEquivVec2 8 fun i ↦ decide (i ∈ T)))) =
          ∑ x : Bits8, BitString.bitVal (ZMod 2) (if x.b0 then false else x.gfInv.b0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Bits8 ↦ x.b0 = false)]
      have htrue_zero :
          ∑ x ∈ Finset.univ.filter (fun x : Bits8 ↦ ¬ x.b0 = false),
            BitString.bitVal (ZMod 2) (if x.b0 then false else x.gfInv.b0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hb0 : x.b0 = true := by
          cases h : x.b0
          · exact absurd h (Finset.mem_filter.mp hx).2
          · rfl
        simp [hb0, BitString.bitVal]
      rw [htrue_zero, add_zero]
      refine (Finset.sum_bij (fun x _ ↦ fromBits x) ?_ ?_ ?_ ?_).symm
      · intro x hx
        have hb0 : x.b0 = false := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_powerset]
        intro i hi
        have hxi : x.get i = true := (Finset.mem_filter.mp hi).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
        intro hi0; subst hi0
        change x.b0 = true at hxi
        rw [hb0] at hxi; cases hxi
      · intro x₁ _ x₂ _ heq
        have hget : ∀ i : Fin 8, x₁.get i = x₂.get i := fun i ↦ by
          have hm := Finset.ext_iff.mp heq i
          simp only [fromBits, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases h1 : x₁.get i <;> cases h2 : x₂.get i <;> simp_all
        exact Bits8.ext (hget 0) (hget 1) (hget 2) (hget 3) (hget 4) (hget 5) (hget 6) (hget 7)
      · intro T hT
        rw [Finset.mem_powerset] at hT
        let x : Bits8 := Bits8.ofFn fun i ↦ decide (i ∈ T)
        have hb0 : x.b0 = false := by
          have h0 : (0 : Fin 8) ∉ T := fun h ↦ (Finset.mem_erase.mp (hT h)).1 rfl
          simp [x, Bits8.ofFn, h0]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩, ?_⟩
        ext i
        have hxi : x.get i = decide (i ∈ T) := by fin_cases i <;> rfl
        simp [fromBits, hxi]
      · intro x hx
        have hb0 : x.b0 = false := (Finset.mem_filter.mp hx).2
        have hv : bitStringEquivVec2 8 (fun i ↦ decide (i ∈ fromBits x)) = bits8EquivVec2 x := by
          funext i
          have hmem : decide (i ∈ fromBits x) = x.get i := by
            simp only [fromBits, Finset.mem_filter, Finset.mem_univ, true_and]
            cases x.get i <;> rfl
          rw [bitStringEquivVec2_apply, bits8EquivVec2_apply, hmem]
        rw [hv, aesInvVec_apply, Equiv.symm_apply_apply, dot2_single_left, hb0,
          bits8EquivVec2_apply]
        rfl
    have htreeB : ∀ (g : Bool → Bool),
        treeSumB (· + ·) (fun b ↦ BitString.bitVal (ZMod 2) (g b)) =
          BitString.bitVal (ZMod 2) (treeSumB (· ^^ ·) g) := fun g ↦ by
      simp only [treeSumB, bitVal_xor]
    have htree_map : ∀ (f : Bits8 → Bool),
        treeSumBits8 (· + ·) (fun x ↦ BitString.bitVal (ZMod 2) (f x)) =
          BitString.bitVal (ZMod 2) (treeSumBits8 (· ^^ ·) f) := by
      intro f
      simp only [treeSumBits8, htreeB]
    rw [hsum_eq, sum_bits8_eq_treeSumBits8, htree_map, aesInv_even_sum_bit0] at hzero
    exact one_ne_zero hzero

/-! ### Nonlinearity 112 of `aesInvVec` via Kloosterman sums and Frobenius orbits -/

/-- The `GF(2)` field trace `Tr(x) = b₅ ⊕ b₇` on `GF256`. -/
@[expose] def gfTrace (x : GF256) : ZMod 2 :=
  BitString.bitVal (ZMod 2) x.bits.gfTraceBool

private lemma gfTrace_add (x y : GF256) : gfTrace (x + y) = gfTrace x + gfTrace y := by
  change BitString.bitVal (ZMod 2) ((x.bits.b5 ^^ y.bits.b5) ^^ (x.bits.b7 ^^ y.bits.b7)) =
    BitString.bitVal (ZMod 2) (x.bits.b5 ^^ x.bits.b7) +
      BitString.bitVal (ZMod 2) (y.bits.b5 ^^ y.bits.b7)
  cases x.bits.b5 <;> cases y.bits.b5 <;> cases x.bits.b7 <;> cases y.bits.b7 <;> rfl

private theorem gfTrace_sq_all :
    allBits8 (fun a ↦ a.gfSq.gfTraceBool == a.gfTraceBool) = true := by
  decide

private lemma gfTrace_sq (x : GF256) : gfTrace (x ^ 2) = gfTrace x := by
  have h := of_allBits8 gfTrace_sq_all x.bits
  have hsq : (x ^ 2).bits = x.bits.gfSq := by
    rw [sq, gfSq_eq_gfMul]
    rfl
  simp only [beq_iff_eq] at h
  simp only [gfTrace, hsq, h]

/-- Bilinear pairing `u ↦ (x ↦ Tr(u * x))` realized as a vector in `Vec2 8`. -/
@[expose] def traceVec (u : GF256) : Vec2 8 :=
  fun i ↦ gfTrace (u * vec2EquivGF256 (Pi.single i 1))

private lemma dot2_traceVec (u : GF256) (v : Vec2 8) :
    dot2 (traceVec u) v = gfTrace (u * vec2EquivGF256 v) := by
  have hv : v = ∑ i : Fin 8, v i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum, Finset.mul_sum]
  have htr_sum : ∀ (s : Finset (Fin 8)) (f : Fin 8 → GF256),
      gfTrace (∑ i ∈ s, f i) = ∑ i ∈ s, gfTrace (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gfTrace_add, ih]
  rw [htr_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases (v i) with hvi | hvi
  · rw [hvi, zero_smul, map_zero, mul_zero, mul_zero]
    rfl
  · rw [hvi, one_smul, mul_one]
    rfl

private lemma traceVec_bijective : Function.Bijective traceVec := by
  have hcard : Fintype.card GF256 = Fintype.card (Vec2 8) := by
    rw [Fintype.card_congr gf256EquivBits8, Fintype.card_congr bits8EquivVec2]
  refine (Fintype.bijective_iff_injective_and_card traceVec).mpr ⟨?_, hcard⟩
  intro u₁ u₂ h
  by_contra hne
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have htr_witness : gfTrace ⟨Bits8.ofNat 0x20⟩ = 1 := rfl
  let x : GF256 := (u₁ - u₂)⁻¹ * ⟨Bits8.ofNat 0x20⟩
  have hdot := congrArg (fun w : Vec2 8 ↦ dot2 w (vec2EquivGF256.symm x)) h
  rw [dot2_traceVec, dot2_traceVec, LinearEquiv.apply_symm_apply] at hdot
  have h0 : gfTrace ((u₁ - u₂) * x) = 0 := by
    have : (u₁ - u₂) * x = u₁ * x + u₂ * x := by
      have hneg : -u₂ = u₂ := rfl
      rw [sub_eq_add_neg, hneg, right_distrib]
    rw [this, gfTrace_add, hdot, zmod2_add_self]
  have hx : (u₁ - u₂) * x = ⟨Bits8.ofNat 0x20⟩ := by
    simp only [x, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
  rw [hx, htr_witness] at h0
  exact one_ne_zero h0

/-- Kloosterman sum `K(c) = ∑_{y ∈ GF256} (-1)^{Tr(c · y⁻¹ + y)}`. -/
@[expose] def kloosterman (c : GF256) : ℤ :=
  ∑ y : GF256, if gfTrace (c * y⁻¹ + y) = 0 then (1 : ℤ) else -1

private lemma sq_bijective_GF256 : Function.Bijective (fun y : GF256 ↦ y ^ 2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x y h
  have hxy_sq : x ^ 2 = y ^ 2 := h
  have h2 : (2 : GF256) = 0 := CharTwo.two_eq_zero
  have hsub : (x + y) ^ 2 = 0 := by
    calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]
      _ = y ^ 2 + y ^ 2 := by rw [hxy_sq]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hxy : x + y = 0 := sq_eq_zero_iff.mp hsub
  have := congrArg (· + y) hxy
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this

private lemma kloosterman_sq (c : GF256) : kloosterman (c ^ 2) = kloosterman c := by
  rw [kloosterman, kloosterman]
  refine (Fintype.sum_equiv (Equiv.ofBijective (fun y : GF256 ↦ y ^ 2) sq_bijective_GF256)
    _ _ fun y ↦ ?_).symm
  simp only [Equiv.ofBijective_apply]
  have hsq : c ^ 2 * (y ^ 2)⁻¹ + y ^ 2 = (c * y⁻¹ + y) ^ 2 := by
    have h2 : (2 : GF256) = 0 := CharTwo.two_eq_zero
    rw [← inv_pow]
    calc c ^ 2 * (y⁻¹) ^ 2 + y ^ 2 = (c * y⁻¹) ^ 2 + 2 * (c * y⁻¹ * y) + y ^ 2 := by
          rw [h2, zero_mul, add_zero, mul_pow]
      _ = (c * y⁻¹ + y) ^ 2 := by ring
  simp only [hsq, gfTrace_sq]

/-- Repeated Frobenius squaring `c ↦ c^{2^k}` on `Bits8`. -/
@[expose] def frobIter8 : ℕ → Bits8 → Bits8
  | 0, c => c
  | k + 1, c => frobIter8 k c.gfSq

private lemma kloosterman_frobIter8 (k : ℕ) (c : Bits8) :
    kloosterman ⟨frobIter8 k c⟩ = kloosterman ⟨c⟩ := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hsq : (⟨c.gfSq⟩ : GF256) = ⟨c⟩ ^ 2 := by
      rw [sq, gfSq_eq_gfMul]
      rfl
    rw [frobIter8, ih, hsq, kloosterman_sq]

/-- Minimum element in the Frobenius orbit `{c, c², ..., c¹²⁸}` of `Bits8`. -/
private def frobMin8 (c : Bits8) : Bits8 :=
  let c1 := c.gfSq
  let c2 := c1.gfSq
  let c3 := c2.gfSq
  let c4 := c3.gfSq
  let c5 := c4.gfSq
  let c6 := c5.gfSq
  let c7 := c6.gfSq
  let pick (m v : Bits8) : Bits8 := if v.toNat < m.toNat then v else m
  pick (pick (pick (pick (pick (pick (pick c c1) c2) c3) c4) c5) c6) c7

private lemma kloosterman_frobMin8 (c : Bits8) : kloosterman ⟨frobMin8 c⟩ = kloosterman ⟨c⟩ := by
  have hpick : ∀ m v : Bits8,
      kloosterman ⟨m⟩ = kloosterman ⟨c⟩ → kloosterman ⟨v⟩ = kloosterman ⟨c⟩ →
        kloosterman ⟨if v.toNat < m.toNat then v else m⟩ = kloosterman ⟨c⟩ := by
    intro m v hm hv; split_ifs <;> assumption
  have h0 : kloosterman ⟨c⟩ = kloosterman ⟨c⟩ := rfl
  have h1 : kloosterman ⟨c.gfSq⟩ = kloosterman ⟨c⟩ := kloosterman_frobIter8 1 c
  have h2 : kloosterman ⟨c.gfSq.gfSq⟩ = kloosterman ⟨c⟩ := kloosterman_frobIter8 2 c
  have h3 : kloosterman ⟨c.gfSq.gfSq.gfSq⟩ = kloosterman ⟨c⟩ := kloosterman_frobIter8 3 c
  have h4 : kloosterman ⟨c.gfSq.gfSq.gfSq.gfSq⟩ = kloosterman ⟨c⟩ := kloosterman_frobIter8 4 c
  have h5 : kloosterman ⟨c.gfSq.gfSq.gfSq.gfSq.gfSq⟩ = kloosterman ⟨c⟩ :=
    kloosterman_frobIter8 5 c
  have h6 : kloosterman ⟨c.gfSq.gfSq.gfSq.gfSq.gfSq.gfSq⟩ = kloosterman ⟨c⟩ :=
    kloosterman_frobIter8 6 c
  have h7 : kloosterman ⟨c.gfSq.gfSq.gfSq.gfSq.gfSq.gfSq.gfSq⟩ = kloosterman ⟨c⟩ :=
    kloosterman_frobIter8 7 c
  exact hpick _ _ (hpick _ _ (hpick _ _ (hpick _ _ (hpick _ _ (hpick _ _ (hpick _ _ h0 h1) h2) h3)
    h4) h5) h6) h7

/-- The 35 Frobenius cyclotomic coset representatives of `GF(2⁸)ˣ`. -/
private def frobReps8 : List Bits8 :=
  ([1, 2, 3, 6, 7, 8, 9, 12, 13, 14, 15, 18, 24, 25, 32, 33,
    34, 35, 36, 37, 38, 39, 46, 47, 48, 49, 50, 51, 66, 70, 71,
    92, 110, 111, 188] : List ℕ).map Bits8.ofNat

private theorem frobMin8_mem_frobReps8_all :
    allBits8 (fun c ↦ c == Bits8.zero || frobReps8.contains (frobMin8 c)) = true := by
  decide

private theorem frobMin8_mem_frobReps8 {c : Bits8} (hc : c ≠ Bits8.zero) :
    frobMin8 c ∈ frobReps8 := by
  have h := of_allBits8 frobMin8_mem_frobReps8_all c
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h.resolve_left hc

/-- Basis vector `e_i` of `Bits8`. -/
private def basisBits8 : Fin 8 → Bits8
  | ⟨0, _⟩ => ⟨true, false, false, false, false, false, false, false⟩
  | ⟨1, _⟩ => ⟨false, true, false, false, false, false, false, false⟩
  | ⟨2, _⟩ => ⟨false, false, true, false, false, false, false, false⟩
  | ⟨3, _⟩ => ⟨false, false, false, true, false, false, false, false⟩
  | ⟨4, _⟩ => ⟨false, false, false, false, true, false, false, false⟩
  | ⟨5, _⟩ => ⟨false, false, false, false, false, true, false, false⟩
  | ⟨6, _⟩ => ⟨false, false, false, false, false, false, true, false⟩
  | ⟨7, _⟩ => ⟨false, false, false, false, false, false, false, true⟩

/-- 1-byte linear functional mask `m(c)` satisfying `Tr(c * z) = m(c).dotBool z`. -/
private def traceMulMask8 (c : Bits8) : Bits8 :=
  ⟨(c.gfMul (basisBits8 0)).gfTraceBool, (c.gfMul (basisBits8 1)).gfTraceBool,
   (c.gfMul (basisBits8 2)).gfTraceBool, (c.gfMul (basisBits8 3)).gfTraceBool,
   (c.gfMul (basisBits8 4)).gfTraceBool, (c.gfMul (basisBits8 5)).gfTraceBool,
   (c.gfMul (basisBits8 6)).gfTraceBool, (c.gfMul (basisBits8 7)).gfTraceBool⟩

private lemma gfTraceBool_gfMul_eq_dotBool (c z : Bits8) :
    (c.gfMul z).gfTraceBool = (traceMulMask8 c).dotBool z := by
  have h1 : gfTrace (⟨c⟩ * ⟨z⟩) = dot2 (traceVec ⟨c⟩) (bits8EquivVec2 z) := by
    have h := (dot2_traceVec ⟨c⟩ (bits8EquivVec2 z)).symm
    simpa [vec2EquivGF256] using h
  have hbit : ∀ b₁ b₂ : Bool,
      BitString.bitVal (ZMod 2) b₁ = BitString.bitVal (ZMod 2) b₂ → b₁ = b₂ := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [BitString.bitVal]
  apply hbit
  change gfTrace (⟨c⟩ * ⟨z⟩) = BitString.bitVal (ZMod 2) ((traceMulMask8 c).dotBool z)
  rw [h1, dot2_eq_sum, Fin.sum_univ_eight]
  have hbasis : ∀ i : Fin 8, (vec2EquivGF256 (Pi.single i 1)).bits = basisBits8 i := by
    intro i
    apply bits8EquivVec2.injective
    have hlhs : bits8EquivVec2 (vec2EquivGF256 (Pi.single i 1)).bits = Pi.single i 1 := by
      simp [vec2EquivGF256]
    rw [hlhs]
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have htr : ∀ i : Fin 8, traceVec ⟨c⟩ i =
      BitString.bitVal (ZMod 2) ((c.gfMul (basisBits8 i)).gfTraceBool) := by
    intro i
    simp only [traceVec, gfTrace]
    change BitString.bitVal (ZMod 2) ((c.gfMul (vec2EquivGF256 (Pi.single i 1)).bits).gfTraceBool) =
      BitString.bitVal (ZMod 2) ((c.gfMul (basisBits8 i)).gfTraceBool)
    rw [hbasis i]
  have hz : ∀ i : Fin 8, bits8EquivVec2 z i = BitString.bitVal (ZMod 2) (z.get i) :=
    bits8EquivVec2_apply z
  have hand : ∀ a b : Bool,
      BitString.bitVal (ZMod 2) a * BitString.bitVal (ZMod 2) b =
        BitString.bitVal (ZMod 2) (a && b) := by
    intro a b; cases a <;> cases b <;> rfl
  simp only [htr, hz, hand, Bits8.dotBool, traceMulMask8, Bits8.get, bitVal_xor]

/-- Explicit literal values of `frobReps8.map traceMulMask8`, verified equal by `decide`
so kernel evaluation of `kloostermanBatchSums8` computes zero `gfMul`s at the 256 leaves. -/
private def frobRepMasks8Lit : List Bits8 :=
  ([160, 80, 240, 248, 88, 212, 116, 124, 220, 44, 140, 186, 62, 158, 117, 213,
    37, 133, 221, 125, 141, 45, 89, 249, 159, 63, 207, 111, 106, 194, 98, 172,
    99, 195, 126] : List ℕ).map Bits8.ofNat

private theorem frobRepMasks8Lit_eq : frobRepMasks8Lit = frobReps8.map traceMulMask8 := by
  decide

private def kloostermanBatchSums8 : List ℤ :=
  treeSumBits8 (List.zipWith (· + ·)) fun y ↦
    let iy := y.gfInv
    let ty := y.gfTraceBool
    frobRepMasks8Lit.map fun m ↦ if m.dotBool iy ^^ ty then (-1 : ℤ) else 1

private theorem kloostermanBatchSums8_check :
    let sums := kloostermanBatchSums8
    (sums.head? == some 32) && sums.all (fun s ↦ decide (s.natAbs ≤ 32)) = true := by
  decide

private theorem kloostermanBatchSums8_all_le_32 :
    kloostermanBatchSums8.all (fun s ↦ decide (s.natAbs ≤ 32)) = true :=
  (Bool.and_eq_true _ _ |>.mp kloostermanBatchSums8_check).2

private theorem kloostermanBatchSums8_head_eq_32 :
    kloostermanBatchSums8.head? = some 32 :=
  beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp kloostermanBatchSums8_check).1

private lemma treeSumB_zipWith_len {n : ℕ} (g : Bool → List ℤ) (h : ∀ b, (g b).length = n) :
    (treeSumB (List.zipWith (· + ·)) g).length = n := by
  simp [treeSumB, List.length_zipWith, h]

private lemma treeSumB_zipWith_get {n : ℕ} (g : Bool → List ℤ) (h : ∀ b, (g b).length = n)
    (j : ℕ) (hj : j < n) :
    (treeSumB (List.zipWith (· + ·)) g)[j]'(by rw [treeSumB_zipWith_len g h]; exact hj) =
      treeSumB (· + ·) fun b ↦ (g b)[j]'(by rw [h b]; exact hj) := by
  simp [treeSumB, List.getElem_zipWith]

private lemma kloostermanBatchSums8_length :
    kloostermanBatchSums8.length = frobReps8.length := by
  have hFlen : ∀ y : Bits8,
      (frobRepMasks8Lit.map fun m ↦
        if m.dotBool y.gfInv ^^ y.gfTraceBool then (-1 : ℤ) else 1).length = frobReps8.length := by
    intro _; simp [frobRepMasks8Lit_eq]
  unfold kloostermanBatchSums8 treeSumBits8
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  apply treeSumB_zipWith_len; intro _
  exact hFlen _

private lemma kloostermanBatchSums8_getElem (idx : ℕ) (hidx : idx < frobReps8.length) :
    kloostermanBatchSums8[idx]'(by rw [kloostermanBatchSums8_length]; exact hidx) =
      kloosterman ⟨frobReps8[idx]⟩ := by
  let F : Bits8 → List ℤ := fun y ↦
    let iy := y.gfInv
    let ty := y.gfTraceBool
    frobRepMasks8Lit.map fun m ↦ if m.dotBool iy ^^ ty then (-1 : ℤ) else 1
  have hL0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7, (F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ _ _ _ _ _ _ ↦ by simp [F, frobRepMasks8Lit_eq]
  have hL1 : ∀ b0 b1 b2 b3 b4 b5 b6,
      (treeSumB (List.zipWith (· + ·)) fun b7 ↦ F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ _ _ _ _ _ ↦ treeSumB_zipWith_len _ (hL0 _ _ _ _ _ _ _)
  have hL2 : ∀ b0 b1 b2 b3 b4 b5,
      (treeSumB (List.zipWith (· + ·)) fun b6 ↦ treeSumB (List.zipWith (· + ·)) fun b7 ↦
        F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ _ _ _ _ ↦ treeSumB_zipWith_len _ (hL1 _ _ _ _ _ _)
  have hL3 : ∀ b0 b1 b2 b3 b4,
      (treeSumB (List.zipWith (· + ·)) fun b5 ↦ treeSumB (List.zipWith (· + ·)) fun b6 ↦
        treeSumB (List.zipWith (· + ·)) fun b7 ↦
        F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ _ _ _ ↦ treeSumB_zipWith_len _ (hL2 _ _ _ _ _)
  have hL4 : ∀ b0 b1 b2 b3,
      (treeSumB (List.zipWith (· + ·)) fun b4 ↦ treeSumB (List.zipWith (· + ·)) fun b5 ↦
        treeSumB (List.zipWith (· + ·)) fun b6 ↦ treeSumB (List.zipWith (· + ·)) fun b7 ↦
        F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ _ _ ↦ treeSumB_zipWith_len _ (hL3 _ _ _ _)
  have hL5 : ∀ b0 b1 b2,
      (treeSumB (List.zipWith (· + ·)) fun b3 ↦ treeSumB (List.zipWith (· + ·)) fun b4 ↦
        treeSumB (List.zipWith (· + ·)) fun b5 ↦ treeSumB (List.zipWith (· + ·)) fun b6 ↦
        treeSumB (List.zipWith (· + ·)) fun b7 ↦
        F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ _ ↦ treeSumB_zipWith_len _ (hL4 _ _ _)
  have hL6 : ∀ b0 b1,
      (treeSumB (List.zipWith (· + ·)) fun b2 ↦ treeSumB (List.zipWith (· + ·)) fun b3 ↦
        treeSumB (List.zipWith (· + ·)) fun b4 ↦ treeSumB (List.zipWith (· + ·)) fun b5 ↦
        treeSumB (List.zipWith (· + ·)) fun b6 ↦ treeSumB (List.zipWith (· + ·)) fun b7 ↦
        F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ _ ↦ treeSumB_zipWith_len _ (hL5 _ _)
  have hL7 : ∀ b0,
      (treeSumB (List.zipWith (· + ·)) fun b1 ↦ treeSumB (List.zipWith (· + ·)) fun b2 ↦
        treeSumB (List.zipWith (· + ·)) fun b3 ↦ treeSumB (List.zipWith (· + ·)) fun b4 ↦
        treeSumB (List.zipWith (· + ·)) fun b5 ↦ treeSumB (List.zipWith (· + ·)) fun b6 ↦
        treeSumB (List.zipWith (· + ·)) fun b7 ↦
        F ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩).length =
      frobReps8.length := fun _ ↦ treeSumB_zipWith_len _ (hL6 _)
  have hget : (treeSumBits8 (List.zipWith (· + ·)) F)[idx]'(by
      rw [treeSumBits8, treeSumB_zipWith_len _ hL7]; exact hidx) =
      treeSumBits8 (· + ·) fun y ↦ (F y)[idx]'(by
        have : (F y).length = frobReps8.length := by simp [F, frobRepMasks8Lit_eq]
        omega) := by
    unfold treeSumBits8
    rw [treeSumB_zipWith_get _ hL7 idx hidx]
    congr 1; funext b0
    rw [treeSumB_zipWith_get _ (hL6 b0) idx hidx]
    congr 1; funext b1
    rw [treeSumB_zipWith_get _ (hL5 b0 b1) idx hidx]
    congr 1; funext b2
    rw [treeSumB_zipWith_get _ (hL4 b0 b1 b2) idx hidx]
    congr 1; funext b3
    rw [treeSumB_zipWith_get _ (hL3 b0 b1 b2 b3) idx hidx]
    congr 1; funext b4
    rw [treeSumB_zipWith_get _ (hL2 b0 b1 b2 b3 b4) idx hidx]
    congr 1; funext b5
    rw [treeSumB_zipWith_get _ (hL1 b0 b1 b2 b3 b4 b5) idx hidx]
    congr 1; funext b6
    exact treeSumB_zipWith_get _ (hL0 b0 b1 b2 b3 b4 b5 b6) idx hidx
  have hsame : kloostermanBatchSums8[idx]'(by rw [kloostermanBatchSums8_length]; exact hidx) =
      (treeSumBits8 (List.zipWith (· + ·)) F)[idx]'(by
        rw [treeSumBits8, treeSumB_zipWith_len _ hL7]; exact hidx) := rfl
  rw [hsame, hget, ← sum_bits8_eq_treeSumBits8]
  rw [kloosterman]
  refine (Fintype.sum_equiv gf256EquivBits8 _ _ fun y ↦ ?_).symm
  simp only [F, List.getElem_map, frobRepMasks8Lit_eq]
  change (if gfTrace (⟨frobReps8[idx]⟩ * y⁻¹ + y) = 0 then (1 : ℤ) else -1) =
    if (traceMulMask8 frobReps8[idx]).dotBool y.bits.gfInv ^^ y.bits.gfTraceBool then -1 else 1
  have htr : gfTrace (⟨frobReps8[idx]⟩ * y⁻¹ + y) =
      BitString.bitVal (ZMod 2)
        ((traceMulMask8 frobReps8[idx]).dotBool y.bits.gfInv ^^ y.bits.gfTraceBool) := by
    rw [gfTrace_add]
    have hmul : gfTrace (⟨frobReps8[idx]⟩ * y⁻¹) =
        BitString.bitVal (ZMod 2) ((traceMulMask8 frobReps8[idx]).dotBool y.bits.gfInv) := by
      change BitString.bitVal (ZMod 2) ((frobReps8[idx].gfMul y.bits.gfInv).gfTraceBool) = _
      rw [gfTraceBool_gfMul_eq_dotBool]
    rw [hmul, bitVal_xor]
    rfl
  rw [htr]
  cases (traceMulMask8 frobReps8[idx]).dotBool y.bits.gfInv ^^ y.bits.gfTraceBool <;> decide

private lemma kloosterman_natAbs_le_32 {c : GF256} (hc : c ≠ 0) :
    (kloosterman c).natAbs ≤ 32 := by
  have hcval : c.bits ≠ Bits8.zero := fun h ↦ hc (GF256.ext h)
  rw [← kloosterman_frobMin8 c.bits]
  have hmem : frobMin8 c.bits ∈ frobReps8 := frobMin8_mem_frobReps8 hcval
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  rw [← hget, ← kloostermanBatchSums8_getElem idx hidx]
  have hall := List.all_eq_true.mp kloostermanBatchSums8_all_le_32
    (kloostermanBatchSums8[idx]'(by rw [kloostermanBatchSums8_length]; exact hidx))
    (List.getElem_mem _)
  exact of_decide_eq_true hall

private lemma kloosterman_one : kloosterman (1 : GF256) = 32 := by
  have h0 : (0 : ℕ) < frobReps8.length := by decide
  have hget := kloostermanBatchSums8_getElem 0 h0
  have hlt : 0 < kloostermanBatchSums8.length := by
    rw [kloostermanBatchSums8_length]; exact h0
  have hhead : kloostermanBatchSums8[0]'hlt = 32 := by
    have h := kloostermanBatchSums8_head_eq_32
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  have hr0 : (⟨frobReps8[0]'h0⟩ : GF256) = 1 := rfl
  rw [hr0] at hget
  rw [← hget, hhead]

private lemma traceVec_zero : traceVec 0 = 0 := by
  funext i
  change gfTrace (0 * vec2EquivGF256 (Pi.single i 1)) = 0
  rw [zero_mul]
  rfl

private lemma sum_gfTrace_eq_zero :
    (∑ y : GF256, if gfTrace y = 0 then (1 : ℤ) else -1) = 0 := by
  let e : GF256 ≃ GF256 := Equiv.addRight ⟨Bits8.ofNat 0x20⟩
  have hshift : (∑ y : GF256, if gfTrace y = 0 then (1 : ℤ) else -1) =
      -(∑ y : GF256, if gfTrace y = 0 then (1 : ℤ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv e _ _ fun y ↦ ?_
    change (if gfTrace y = 0 then (1 : ℤ) else -1) =
      -(if gfTrace (y + ⟨Bits8.ofNat 0x20⟩) = 0 then (1 : ℤ) else -1)
    rw [gfTrace_add, show gfTrace ⟨Bits8.ofNat 0x20⟩ = 1 from rfl]
    rcases zmod2_cases (gfTrace y) with h | h <;> simp [h, zmod2_add_self]
  omega

/-- The maximum absolute Walsh coefficient of `GF256` inversion is `32`. -/
theorem aesInvVec_maxWalshAbs : maxWalshAbs aesInvVec = 32 := by
  apply le_antisymm
  · rw [maxWalshAbs_le_iff]
    intro b hb a
    obtain ⟨α, rfl⟩ := traceVec_bijective.2 a
    obtain ⟨β, rfl⟩ := traceVec_bijective.2 b
    have hβ : β ≠ 0 := by
      intro h0
      subst h0
      exact hb traceVec_zero
    have hwalsh : walshTransform aesInvVec (traceVec α) (traceVec β) =
        ∑ x : GF256, if gfTrace (β * x⁻¹ + α * x) = 0 then (1 : ℤ) else -1 := by
      rw [walshTransform_eq_sum]
      refine Fintype.sum_equiv vec2EquivGF256.toEquiv _ _ fun x ↦ ?_
      change (if dot2 (traceVec β) (aesInvVec x) + dot2 (traceVec α) x = 0 then (1 : ℤ) else -1) =
        if gfTrace (β * (vec2EquivGF256 x)⁻¹ + α * vec2EquivGF256 x) = 0 then (1 : ℤ) else -1
      rw [dot2_traceVec, dot2_traceVec, aesInvVec, invMap_apply, LinearEquiv.apply_symm_apply,
        gfTrace_add]
    rw [hwalsh]
    by_cases hα : α = 0
    · subst hα
      simp only [zero_mul, add_zero]
      have hbij : Function.Bijective (fun x : GF256 ↦ β * x⁻¹) :=
        (Equiv.mulLeft₀ β hβ).bijective.comp inv_involutive.bijective
      have h0 : (∑ x : GF256, if gfTrace (β * x⁻¹) = 0 then (1 : ℤ) else -1) =
          ∑ y : GF256, if gfTrace y = 0 then (1 : ℤ) else -1 :=
        Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ fun _ ↦ rfl
      rw [h0, sum_gfTrace_eq_zero]
      simp
    · have heq : (∑ x : GF256, if gfTrace (β * x⁻¹ + α * x) = 0 then (1 : ℤ) else -1) =
          kloosterman (α * β) := by
        rw [kloosterman]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ α hα) _ _ fun x ↦ ?_
        change (if gfTrace (β * x⁻¹ + α * x) = 0 then (1 : ℤ) else -1) =
          if gfTrace (α * β * (α * x)⁻¹ + α * x) = 0 then (1 : ℤ) else -1
        have hterm : α * β * (α * x)⁻¹ = β * x⁻¹ := by
          rw [mul_inv, mul_comm α β, mul_assoc, ← mul_assoc α α⁻¹ x⁻¹, mul_inv_cancel₀ hα, one_mul]
        rw [hterm]
      rw [heq]
      exact kloosterman_natAbs_le_32 (mul_ne_zero hα hβ)
  · have h1ne : traceVec (1 : GF256) ≠ 0 := by
      intro h0
      exact one_ne_zero (traceVec_bijective.1 (h0.trans traceVec_zero.symm))
    have hle : (walshTransform aesInvVec (traceVec 1) (traceVec 1)).natAbs ≤
        maxWalshAbs aesInvVec :=
      walshTransform_natAbs_le_maxWalshAbs aesInvVec (traceVec 1) h1ne
    have hval : walshTransform aesInvVec (traceVec 1) (traceVec 1) = 32 := by
      rw [walshTransform_eq_sum, ← kloosterman_one, kloosterman]
      refine Fintype.sum_equiv vec2EquivGF256.toEquiv _ _ fun x ↦ ?_
      change (if dot2 (traceVec 1) (aesInvVec x) + dot2 (traceVec 1) x = 0 then (1 : ℤ) else -1) =
        if gfTrace (1 * (vec2EquivGF256 x)⁻¹ + vec2EquivGF256 x) = 0 then (1 : ℤ) else -1
      rw [dot2_traceVec, dot2_traceVec, aesInvVec, invMap_apply, LinearEquiv.apply_symm_apply,
        gfTrace_add]
      simp only [one_mul]
    rw [hval] at hle
    exact hle

/-- The finite-field inversion S-box on `GF256` has exact nonlinearity `112`. -/
theorem aesInvVec_nonlinearity : nonlinearity aesInvVec = 112 := by
  have h := two_mul_nonlinearity_add_maxWalshAbs (by decide : 0 < 8) aesInvVec
  rw [aesInvVec_maxWalshAbs] at h
  omega


end Papers.arxiv_2606_21779
