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

public import Papers.arxiv_2606_21779.AESField
import Mathlib.Tactic.FinCases

/-!
# The AES S-Box and the Four FrogBard-512 CroackBoxes

This module formalizes Section 3.3 and Table 2 of Victor Duarte Melo,
*FrogBard-512: Design and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function*
(`arXiv:2606.21779`, `main.tex:200-226`).

## Main definitions

* `Papers.arxiv_2606_21779.aesLinearEquiv`, `aesAffine`, `aesSBox`, `aesSBoxInv`:
  the AES affine bijection and AES S-box `S_AES` (Daemen–Rijmen 2002) with its exact inverse.
* `bitPerm`, `croackInAffine`, `croackOutAffine`: byte bit permutations `BP_p`
  (`output[k] = input[p[k]]`, matching Table 2's caption `main.tex:212`).
* `croackPin`, `croackPout`, `croackA`, `croackB`, `croackCounter`: the exact Table 2 metadata
  (`main.tex:210-226`) for `j ∈ {0, 1, 2, 3}`.
* `croackBox`, `croackBoxInv`: the four CroackBoxes
  `S_j(x) = BP_{p^{out}_j}(S_AES(BP_{p^{in}_j}(x ⊕ a_j))) ⊕ b_j` and their exact inverses.

## Main results

* `aesSBox_bijective`, `aesSBox_diffUniformity`, `aesSBox_nonlinearity`, `aesSBox_algDegree`:
  `S_AES` is bijective, has differential uniformity `4`, nonlinearity `112`, and degree `7`.
* `croackBoxInv_croackBox`, `croackBox_croackBoxInv`, `croackBox_bijective`: each CroackBox `S_j`
  is a bijection with explicit inverse `croackBoxInv j`.
* `croackBox_no_fixed_point`, `croackBox_no_opposite_fixed_point`: none of the four Table 2
  CroackBoxes has any fixed point (`S_j(x) ≠ x`) or opposite fixed point (`S_j(x) ≠ x ⊕ 0xff`)
  (`main.tex:206`).
* `croackBox_diffUniformity`, `croackBox_nonlinearity`, `croackBox_algDegree`: every CroackBox
  `S_j` (`j = 0, 1, 2, 3`) preserves differential uniformity `4`, nonlinearity `112`, and
  algebraic degree `7` from `S_AES` via affine equivalence (`main.tex:208`).
-/

public section

namespace Papers.arxiv_2606_21779

open Cslib

/-! ### AES S-box `S_AES` (`main.tex:201`) -/

private def bits8Eq (x y : Bits8) : Bool :=
  (x.b0 == y.b0) && (x.b1 == y.b1) && (x.b2 == y.b2) && (x.b3 == y.b3) &&
  (x.b4 == y.b4) && (x.b5 == y.b5) && (x.b6 == y.b6) && (x.b7 == y.b7)

private lemma bits8Eq_iff (x y : Bits8) : bits8Eq x y = true ↔ x = y := by
  cases x; cases y; simp [bits8Eq, and_assoc]

private theorem aesLin_inv_left_all :
    allBits8 (fun y ↦ bits8Eq y.aesLin.aesLinInv y) = true := by
  decide

private theorem aesLin_inv_right_all :
    allBits8 (fun z ↦ bits8Eq z.aesLinInv.aesLin z) = true := by
  decide

private lemma aesLin_inv_left (y : Bits8) : y.aesLin.aesLinInv = y :=
  (bits8Eq_iff _ _).mp (of_allBits8 aesLin_inv_left_all y)

private lemma aesLin_inv_right (z : Bits8) : z.aesLinInv.aesLin = z :=
  (bits8Eq_iff _ _).mp (of_allBits8 aesLin_inv_right_all z)

/-- The AES linear bijection on `Vec2 8`. -/
def aesLinearEquiv : Vec2 8 ≃ₗ[ZMod 2] Vec2 8 where
  toFun v := bits8EquivVec2 (bits8EquivVec2.symm v).aesLin
  invFun w := bits8EquivVec2 (bits8EquivVec2.symm w).aesLinInv
  left_inv v := by simp [aesLin_inv_left]
  right_inv w := by simp [aesLin_inv_right]
  map_add' u v := by
    have hsymm : bits8EquivVec2.symm (u + v) =
        (bits8EquivVec2.symm u).xor (bits8EquivVec2.symm v) := by
      apply bits8EquivVec2.injective
      rw [Equiv.apply_symm_apply, bits8EquivVec2_xor, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    rw [hsymm, aesLin_xor, bits8EquivVec2_xor]
  map_smul' c v := by
    have hc : c = 0 ∨ c = 1 := by
      match c with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    rcases hc with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      have h0 : bits8EquivVec2.symm 0 = Bits8.zero := by
        apply bits8EquivVec2.injective
        rw [Equiv.apply_symm_apply, bits8EquivVec2_zero]
      rw [h0]
      have hl : Bits8.zero.aesLin = Bits8.zero := rfl
      rw [hl, bits8EquivVec2_zero]
    · simp only [one_smul, RingHom.id_apply]

/-- Construct an `AffineEquiv (ZMod 2) (Vec2 8) (Vec2 8)` from a linear equivalence `L`
and a constant translation `c` (`x ↦ L x + c`). -/
def mkAffineEquiv (L : Vec2 8 ≃ₗ[ZMod 2] Vec2 8) (c : Vec2 8) :
    AffineEquiv (ZMod 2) (Vec2 8) (Vec2 8) :=
  L.toAffineEquiv.trans (AffineEquiv.vaddConst (ZMod 2) c)

private theorem mkAffineEquiv_apply (L : Vec2 8 ≃ₗ[ZMod 2] Vec2 8) (c x : Vec2 8) :
    mkAffineEquiv L c x = L x + c := by
  simp [mkAffineEquiv, add_comm]

/-- The AES affine bijection `y ↦ aesLinearEquiv y + 0x63` on `Vec2 8`. -/
def aesAffine : AffineEquiv (ZMod 2) (Vec2 8) (Vec2 8) :=
  mkAffineEquiv aesLinearEquiv (bits8EquivVec2 (Bits8.ofNat 0x63))

/-- The AES S-box on `Bits8`: `y ↦ aesLin(y⁻¹) ⊕ 0x63`. -/
@[expose] def aesSBox8 (x : Bits8) : Bits8 :=
  x.gfInv.aesLin.xor (Bits8.ofNat 0x63)

/-- Exact inverse of the AES S-box on `Bits8`. -/
@[expose] def aesSBoxInv8 (y : Bits8) : Bits8 :=
  (y.xor (Bits8.ofNat 0x63)).aesLinInv.gfInv

/-- The standard AES S-box `S_AES : Byte → Byte` (Daemen–Rijmen 2002). -/
@[expose] def aesSBox (x : Byte) : Byte :=
  bits8ToByte (aesSBox8 (byteToBits8 x))

/-- Exact inverse AES S-box `S_AES⁻¹ : Byte → Byte`. -/
@[expose] def aesSBoxInv (y : Byte) : Byte :=
  bits8ToByte (aesSBoxInv8 (byteToBits8 y))

/-- `S_AES` transported to `Vec2 8`. -/
@[expose] def aesSBoxVec : Vec2 8 → Vec2 8 :=
  fun x ↦ byteEquivVec2 (aesSBox (byteEquivVec2.symm x))

theorem aesSBoxVec_eq_affine :
    aesSBoxVec = aesAffine ∘ aesInvVec ∘ AffineEquiv.refl (ZMod 2) (Vec2 8) := by
  funext x
  simp only [aesSBoxVec, aesSBox, aesSBox8, Function.comp_apply, AffineEquiv.refl_apply,
    aesAffine, mkAffineEquiv_apply, aesLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  have h1 : byteToBits8 (byteEquivVec2.symm x) = bits8EquivVec2.symm x := rfl
  have h2 : ∀ u : Bits8, byteEquivVec2 (bits8ToByte u) = bits8EquivVec2 u := fun _ ↦ rfl
  rw [h1, h2, aesInvVec_apply, Equiv.symm_apply_apply, bits8EquivVec2_xor]

private theorem aesSBox8_fips197_bool :
    (bits8Eq (aesSBox8 (Bits8.ofNat 0x00)) (Bits8.ofNat 0x63) &&
      bits8Eq (aesSBox8 (Bits8.ofNat 0x01)) (Bits8.ofNat 0x7c) &&
      bits8Eq (aesSBox8 (Bits8.ofNat 0x53)) (Bits8.ofNat 0xed) &&
      bits8Eq (aesSBox8 (Bits8.ofNat 0xff)) (Bits8.ofNat 0x16)) = true := by
  decide

/-- Standard FIPS 197 spot-check conformance values of `aesSBox8`. -/
theorem aesSBox8_fips197_checks :
    aesSBox8 (Bits8.ofNat 0x00) = Bits8.ofNat 0x63 ∧
      aesSBox8 (Bits8.ofNat 0x01) = Bits8.ofNat 0x7c ∧
      aesSBox8 (Bits8.ofNat 0x53) = Bits8.ofNat 0xed ∧
      aesSBox8 (Bits8.ofNat 0xff) = Bits8.ofNat 0x16 := by
  have h := aesSBox8_fips197_bool
  simp only [Bool.and_eq_true, bits8Eq_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

@[simp]
theorem aesSBoxInv8_aesSBox8 (x : Bits8) : aesSBoxInv8 (aesSBox8 x) = x := by
  simp only [aesSBoxInv8, aesSBox8, bits8_xor_assoc, bits8_xor_self, bits8_xor_zero,
    aesLin_inv_left]
  exact congrArg GF256.bits (inv_inv (⟨x⟩ : GF256))

@[simp]
theorem aesSBox8_aesSBoxInv8 (y : Bits8) : aesSBox8 (aesSBoxInv8 y) = y := by
  simp only [aesSBox8, aesSBoxInv8]
  have hinv : ((y.xor (Bits8.ofNat 0x63)).aesLinInv.gfInv).gfInv =
      (y.xor (Bits8.ofNat 0x63)).aesLinInv :=
    congrArg GF256.bits (inv_inv (⟨(y.xor (Bits8.ofNat 0x63)).aesLinInv⟩ : GF256))
  rw [hinv, aesLin_inv_right, bits8_xor_assoc, bits8_xor_self, bits8_xor_zero]

@[simp]
theorem aesSBoxInv_aesSBox (x : Byte) : aesSBoxInv (aesSBox x) = x := by
  simp only [aesSBoxInv, aesSBox]
  change bits8ToByte (aesSBoxInv8
    (byteEquivBits8 (byteEquivBits8.symm (aesSBox8 (byteToBits8 x))))) = x
  rw [Equiv.apply_symm_apply, aesSBoxInv8_aesSBox8]
  exact byteEquivBits8.left_inv x

@[simp]
theorem aesSBox_aesSBoxInv (y : Byte) : aesSBox (aesSBoxInv y) = y := by
  simp only [aesSBox, aesSBoxInv]
  change bits8ToByte (aesSBox8
    (byteEquivBits8 (byteEquivBits8.symm (aesSBoxInv8 (byteToBits8 y))))) = y
  rw [Equiv.apply_symm_apply, aesSBox8_aesSBoxInv8]
  exact byteEquivBits8.left_inv y

/-- `S_AES` is bijective on bytes. -/
theorem aesSBox_bijective : Function.Bijective aesSBox :=
  Function.bijective_iff_has_inverse.mpr ⟨aesSBoxInv, aesSBoxInv_aesSBox, aesSBox_aesSBoxInv⟩

/-- `S_AES` has differential uniformity `4` (`main.tex:208`). -/
theorem aesSBox_diffUniformity : diffUniformity aesSBoxVec = 4 := by
  rw [aesSBoxVec_eq_affine, diffUniformity_affineEquiv, aesInvVec_diffUniformity]

/-- `S_AES` has nonlinearity `112` (`main.tex:208`). -/
theorem aesSBox_nonlinearity : nonlinearity aesSBoxVec = 112 := by
  rw [aesSBoxVec_eq_affine, nonlinearity_affineEquiv, aesInvVec_nonlinearity]

/-- `S_AES` has algebraic degree `7` (`main.tex:208`). -/
theorem aesSBox_algDegree : algDegree aesSBoxVec = 7 := by
  rw [aesSBoxVec_eq_affine, algDegree_affineEquiv, aesInvVec_algDegree]

/-! ### Bit permutations `BP_p` and the four CroackBoxes (`§3.3`, Table 2, `main.tex:200-226`) -/

/-- Byte bit permutation `BP_p` on `Bits8`: output bit `k` selects input bit `p k`
(matching Table 2's caption, `main.tex:212`). -/
@[expose] def bitPerm8 (p : Equiv.Perm (Fin 8)) (x : Bits8) : Bits8 :=
  Bits8.ofFn fun k ↦ x.get (p k)

/-- Byte bit permutation `BP_p(x)` on `Byte`. -/
@[expose] def bitPerm (p : Equiv.Perm (Fin 8)) (x : Byte) : Byte :=
  bits8ToByte (bitPerm8 p (byteToBits8 x))

@[simp]
theorem bitPerm8_inv_left (p : Equiv.Perm (Fin 8)) (x : Bits8) :
    bitPerm8 p.symm (bitPerm8 p x) = x := by
  apply bits8_ext_get
  intro k
  simp only [bitPerm8, bits8_ofFn_get, Equiv.apply_symm_apply]

@[simp]
theorem bitPerm8_inv_right (p : Equiv.Perm (Fin 8)) (x : Bits8) :
    bitPerm8 p (bitPerm8 p.symm x) = x := by
  simpa only [Equiv.symm_symm] using bitPerm8_inv_left p.symm x

/-- `BP_p` is an invertible `𝔽₂`-linear bijection on `Vec2 8`. -/
def bitPermLinear (p : Equiv.Perm (Fin 8)) : Vec2 8 ≃ₗ[ZMod 2] Vec2 8 where
  toFun v k := v (p k)
  invFun w k := w (p.symm k)
  left_inv v := by funext k; simp
  right_inv w := by funext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The CroackBox input affine bijection `x ↦ BP_{p_in}(x ⊕ a)`. -/
def croackInAffine (p : Equiv.Perm (Fin 8)) (a : Byte) :
    AffineEquiv (ZMod 2) (Vec2 8) (Vec2 8) :=
  mkAffineEquiv (bitPermLinear p) (bitPermLinear p (byteEquivVec2 a))

/-- The CroackBox output affine bijection `y ↦ BP_{p_out}(y) ⊕ b`. -/
def croackOutAffine (p : Equiv.Perm (Fin 8)) (b : Byte) :
    AffineEquiv (ZMod 2) (Vec2 8) (Vec2 8) :=
  mkAffineEquiv (bitPermLinear p) (byteEquivVec2 b)

/-- Input bit permutations `p^{in}_j` from Table 2 (`main.tex:219-222`). -/
@[expose] def croackPin : Fin 4 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => ⟨![3, 6, 5, 7, 1, 0, 4, 2], ![5, 4, 7, 0, 6, 2, 1, 3], by decide, by decide⟩
  | ⟨1, _⟩ => ⟨![3, 7, 6, 0, 2, 4, 1, 5], ![3, 6, 4, 0, 5, 7, 2, 1], by decide, by decide⟩
  | ⟨2, _⟩ => ⟨![5, 3, 2, 4, 7, 6, 1, 0], ![7, 6, 2, 1, 3, 0, 5, 4], by decide, by decide⟩
  | ⟨3, _⟩ => ⟨![5, 7, 4, 2, 3, 1, 6, 0], ![7, 5, 3, 4, 2, 0, 6, 1], by decide, by decide⟩

/-- Output bit permutations `p^{out}_j` from Table 2 (`main.tex:219-222`). -/
@[expose] def croackPout : Fin 4 → Equiv.Perm (Fin 8)
  | ⟨0, _⟩ => ⟨![7, 6, 0, 3, 4, 5, 2, 1], ![2, 7, 6, 3, 4, 5, 1, 0], by decide, by decide⟩
  | ⟨1, _⟩ => ⟨![3, 0, 2, 5, 6, 4, 1, 7], ![1, 6, 2, 0, 5, 3, 4, 7], by decide, by decide⟩
  | ⟨2, _⟩ => ⟨![6, 7, 3, 4, 1, 5, 0, 2], ![6, 4, 7, 2, 3, 5, 0, 1], by decide, by decide⟩
  | ⟨3, _⟩ => ⟨![1, 3, 6, 2, 7, 0, 4, 5], ![5, 0, 3, 1, 6, 7, 2, 4], by decide, by decide⟩

/-- Input mask bytes `a_j` from Table 2 (`main.tex:219-222`). -/
@[expose] def croackA8 : Fin 4 → Bits8
  | ⟨0, _⟩ => Bits8.ofNat 0xa7
  | ⟨1, _⟩ => Bits8.ofNat 0x72
  | ⟨2, _⟩ => Bits8.ofNat 0x8f
  | ⟨3, _⟩ => Bits8.ofNat 0x8a

/-- Output mask bytes `b_j` from Table 2 (`main.tex:219-222`). -/
@[expose] def croackB8 : Fin 4 → Bits8
  | ⟨0, _⟩ => Bits8.ofNat 0x71
  | ⟨1, _⟩ => Bits8.ofNat 0x43
  | ⟨2, _⟩ => Bits8.ofNat 0x9e
  | ⟨3, _⟩ => Bits8.ofNat 0x76

/-- Input mask bytes `a_j` as `Byte` (`main.tex:219-222`). -/
@[expose] def croackA (j : Fin 4) : Byte :=
  bits8ToByte (croackA8 j)

/-- Output mask bytes `b_j` as `Byte` (`main.tex:219-222`). -/
@[expose] def croackB (j : Fin 4) : Byte :=
  bits8ToByte (croackB8 j)

/-- Accepted candidate counters for the four CroackBoxes (`main.tex:226`): `11, 6, 10, 18`. -/
@[expose] def croackCounter : Fin 4 → ℕ
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 18

/-- The `j`-th CroackBox on `Bits8`. -/
@[expose] def croackBox8 (j : Fin 4) (x : Bits8) : Bits8 :=
  (bitPerm8 (croackPout j) (aesSBox8 (bitPerm8 (croackPin j) (x.xor (croackA8 j))))).xor
    (croackB8 j)

/-- Exact inverse of the `j`-th CroackBox on `Bits8`. -/
@[expose] def croackBoxInv8 (j : Fin 4) (y : Bits8) : Bits8 :=
  (bitPerm8 (croackPin j).symm
    (aesSBoxInv8 (bitPerm8 (croackPout j).symm (y.xor (croackB8 j))))).xor (croackA8 j)

/-- The `j`-th FrogBard-512 CroackBox (`§3.3`, `main.tex:203-204`):
`S_j(x) = BP_{p^{out}_j}(S_AES(BP_{p^{in}_j}(x ⊕ a_j))) ⊕ b_j`. -/
@[expose] def croackBox (j : Fin 4) (x : Byte) : Byte :=
  bits8ToByte (croackBox8 j (byteToBits8 x))

/-- Exact inverse of the `j`-th CroackBox on `Byte`. -/
@[expose] def croackBoxInv (j : Fin 4) (y : Byte) : Byte :=
  bits8ToByte (croackBoxInv8 j (byteToBits8 y))

/-- The `j`-th CroackBox transported to `Vec2 8`. -/
@[expose] def croackBoxVec (j : Fin 4) : Vec2 8 → Vec2 8 :=
  fun x ↦ byteEquivVec2 (croackBox j (byteEquivVec2.symm x))

private lemma bits8EquivVec2_bitPerm8 (p : Equiv.Perm (Fin 8)) (x : Bits8) :
    bits8EquivVec2 (bitPerm8 p x) = fun k ↦ bits8EquivVec2 x (p k) := by
  funext k
  rw [bits8EquivVec2_apply, bitPerm8, bits8_ofFn_get, ← bits8EquivVec2_apply]

/-- Exact affine-equivalence factorization of each CroackBox in terms of `S_AES`
(`main.tex:203-208`). -/
theorem croackBoxVec_eq_affine (j : Fin 4) :
    croackBoxVec j =
      croackOutAffine (croackPout j) (croackB j) ∘ aesSBoxVec ∘
        croackInAffine (croackPin j) (croackA j) := by
  funext x
  simp only [croackBoxVec, croackBox, croackBox8, Function.comp_apply, croackOutAffine,
    croackInAffine, mkAffineEquiv_apply, aesSBoxVec, aesSBox, croackA, croackB]
  have h0 : byteToBits8 (byteEquivVec2.symm x) = bits8EquivVec2.symm x := rfl
  have h2 : ∀ u : Bits8, byteEquivVec2 (bits8ToByte u) = bits8EquivVec2 u := fun _ ↦ rfl
  rw [h0, h2, bits8EquivVec2_xor, bits8EquivVec2_bitPerm8, h2]
  have hinner :
      byteToBits8 (byteEquivVec2.symm
        (bitPermLinear (croackPin j) x +
          bitPermLinear (croackPin j) (byteEquivVec2 (bits8ToByte (croackA8 j))))) =
      bitPerm8 (croackPin j) ((bits8EquivVec2.symm x).xor (croackA8 j)) := by
    apply bits8EquivVec2.injective
    change bits8EquivVec2 (bits8EquivVec2.symm _) = _
    rw [Equiv.apply_symm_apply, bits8EquivVec2_bitPerm8, bits8EquivVec2_xor,
      Equiv.apply_symm_apply]
    rfl
  rw [hinner, h2]
  rfl

@[simp]
theorem croackBoxInv8_croackBox8 (j : Fin 4) (x : Bits8) :
    croackBoxInv8 j (croackBox8 j x) = x := by
  simp only [croackBoxInv8, croackBox8, bits8_xor_assoc, bits8_xor_self, bits8_xor_zero,
    bitPerm8_inv_left, aesSBoxInv8_aesSBox8]

@[simp]
theorem croackBox8_croackBoxInv8 (j : Fin 4) (y : Bits8) :
    croackBox8 j (croackBoxInv8 j y) = y := by
  simp only [croackBox8, croackBoxInv8, bits8_xor_assoc, bits8_xor_self, bits8_xor_zero,
    bitPerm8_inv_right, aesSBox8_aesSBoxInv8]

@[simp]
theorem croackBoxInv_croackBox (j : Fin 4) (x : Byte) :
    croackBoxInv j (croackBox j x) = x := by
  simp only [croackBoxInv, croackBox]
  change bits8ToByte (croackBoxInv8 j
    (byteEquivBits8 (byteEquivBits8.symm (croackBox8 j (byteToBits8 x))))) = x
  rw [Equiv.apply_symm_apply, croackBoxInv8_croackBox8]
  exact byteEquivBits8.left_inv x

@[simp]
theorem croackBox_croackBoxInv (j : Fin 4) (y : Byte) :
    croackBox j (croackBoxInv j y) = y := by
  simp only [croackBox, croackBoxInv]
  change bits8ToByte (croackBox8 j
    (byteEquivBits8 (byteEquivBits8.symm (croackBoxInv8 j (byteToBits8 y))))) = y
  rw [Equiv.apply_symm_apply, croackBox8_croackBoxInv8]
  exact byteEquivBits8.left_inv y

/-- Each CroackBox `S_j` is an explicit bijection (`Equiv`) on `Byte` (`main.tex:208`). -/
def croackBoxEquiv (j : Fin 4) : Byte ≃ Byte where
  toFun := croackBox j
  invFun := croackBoxInv j
  left_inv := croackBoxInv_croackBox j
  right_inv := croackBox_croackBoxInv j

/-- Every CroackBox `S_j` (`j = 0, 1, 2, 3`) is bijective (`main.tex:208`). -/
theorem croackBox_bijective (j : Fin 4) : Function.Bijective (croackBox j) :=
  (croackBoxEquiv j).bijective

/-- Every CroackBox `S_j` preserves differential uniformity `4` from `S_AES` (`main.tex:208`). -/
theorem croackBox_diffUniformity (j : Fin 4) : diffUniformity (croackBoxVec j) = 4 := by
  rw [croackBoxVec_eq_affine, diffUniformity_affineEquiv, aesSBox_diffUniformity]

/-- Every CroackBox `S_j` preserves nonlinearity `112` from `S_AES` (`main.tex:208`). -/
theorem croackBox_nonlinearity (j : Fin 4) : nonlinearity (croackBoxVec j) = 112 := by
  rw [croackBoxVec_eq_affine, nonlinearity_affineEquiv, aesSBox_nonlinearity]

/-- Every CroackBox `S_j` preserves algebraic degree `7` from `S_AES` (`main.tex:208`). -/
theorem croackBox_algDegree (j : Fin 4) : algDegree (croackBoxVec j) = 7 := by
  rw [croackBoxVec_eq_affine, algDegree_affineEquiv, aesSBox_algDegree]

private def bits8FF : Bits8 :=
  ⟨true, true, true, true, true, true, true, true⟩

private def aesC63Lit : Bits8 :=
  ⟨true, true, false, false, false, true, true, false⟩

private def pinInvFast : Fin 4 → Bits8 → Bits8
  | ⟨0, _⟩, y => ⟨y.b5, y.b4, y.b7, y.b0, y.b6, y.b2, y.b1, y.b3⟩
  | ⟨1, _⟩, y => ⟨y.b3, y.b6, y.b4, y.b0, y.b5, y.b7, y.b2, y.b1⟩
  | ⟨2, _⟩, y => ⟨y.b7, y.b6, y.b2, y.b1, y.b3, y.b0, y.b5, y.b4⟩
  | ⟨3, _⟩, y => ⟨y.b7, y.b5, y.b3, y.b4, y.b2, y.b0, y.b6, y.b1⟩

private def poutFast : Fin 4 → Bits8 → Bits8
  | ⟨0, _⟩, s => ⟨s.b7, s.b6, s.b0, s.b3, s.b4, s.b5, s.b2, s.b1⟩
  | ⟨1, _⟩, s => ⟨s.b3, s.b0, s.b2, s.b5, s.b6, s.b4, s.b1, s.b7⟩
  | ⟨2, _⟩, s => ⟨s.b6, s.b7, s.b3, s.b4, s.b1, s.b5, s.b0, s.b2⟩
  | ⟨3, _⟩, s => ⟨s.b1, s.b3, s.b6, s.b2, s.b7, s.b0, s.b4, s.b5⟩

private def croackALit : Fin 4 → Bits8
  | ⟨0, _⟩ => ⟨true, true, true, false, false, true, false, true⟩
  | ⟨1, _⟩ => ⟨false, true, false, false, true, true, true, false⟩
  | ⟨2, _⟩ => ⟨true, true, true, true, false, false, false, true⟩
  | ⟨3, _⟩ => ⟨false, true, false, true, false, false, false, true⟩

private def croackBLit : Fin 4 → Bits8
  | ⟨0, _⟩ => ⟨true, false, false, false, true, true, true, false⟩
  | ⟨1, _⟩ => ⟨true, true, false, false, false, false, true, false⟩
  | ⟨2, _⟩ => ⟨false, true, true, true, true, false, false, true⟩
  | ⟨3, _⟩ => ⟨false, true, true, false, true, true, true, false⟩

private lemma pinInvFast_eq (j : Fin 4) (y : Bits8) :
    pinInvFast j y = bitPerm8 (croackPin j).symm y := by
  fin_cases j <;> rfl

private lemma poutFast_eq (j : Fin 4) (s : Bits8) :
    poutFast j s = bitPerm8 (croackPout j) s := by
  fin_cases j <;> rfl

private lemma croackALit_eq (j : Fin 4) : croackALit j = croackA8 j := by
  fin_cases j <;> rfl

private lemma croackBLit_eq (j : Fin 4) : croackBLit j = croackB8 j := by
  fin_cases j <;> rfl

/-- Exhaustive fixed-point and opposite-fixed-point check over all 256 AES-inversion inputs `y`,
computing `aesSBox8 y` once per `y` and checking all four CroackBoxes simultaneously. -/
private theorem croackBox8_fp_check :
    allBits8 (fun y ↦
      let s := y.gfInv.aesLin.xor aesC63Lit
      let out0 := (poutFast 0 s).xor (croackBLit 0)
      let x0 := (pinInvFast 0 y).xor (croackALit 0)
      let out1 := (poutFast 1 s).xor (croackBLit 1)
      let x1 := (pinInvFast 1 y).xor (croackALit 1)
      let out2 := (poutFast 2 s).xor (croackBLit 2)
      let x2 := (pinInvFast 2 y).xor (croackALit 2)
      let out3 := (poutFast 3 s).xor (croackBLit 3)
      let x3 := (pinInvFast 3 y).xor (croackALit 3)
      !bits8Eq out0 x0 && !bits8Eq out0 (x0.xor bits8FF) &&
      !bits8Eq out1 x1 && !bits8Eq out1 (x1.xor bits8FF) &&
      !bits8Eq out2 x2 && !bits8Eq out2 (x2.xor bits8FF) &&
      !bits8Eq out3 x3 && !bits8Eq out3 (x3.xor bits8FF)) = true := by
  decide

private lemma croackBox8_y_subst (j : Fin 4) (x : Bits8) :
    let y := bitPerm8 (croackPin j) (x.xor (croackA8 j))
    (poutFast j (y.gfInv.aesLin.xor aesC63Lit)).xor (croackBLit j) = croackBox8 j x ∧
      (pinInvFast j y).xor (croackALit j) = x := by
  dsimp only
  have hc63 : aesC63Lit = Bits8.ofNat 0x63 := rfl
  constructor
  · rw [poutFast_eq, croackBLit_eq, hc63]
    rfl
  · rw [pinInvFast_eq, croackALit_eq, bitPerm8_inv_left, bits8_xor_assoc, bits8_xor_self,
      bits8_xor_zero]

/-- None of the four Table 2 CroackBoxes has a fixed point (`S_j(x) ≠ x`, `main.tex:206`). -/
theorem croackBox_no_fixed_point (j : Fin 4) (x : Byte) : croackBox j x ≠ x := by
  intro heq
  have h8 : croackBox8 j (byteToBits8 x) = byteToBits8 x := by
    have h := congrArg byteToBits8 heq
    change byteEquivBits8 (byteEquivBits8.symm (croackBox8 j (byteToBits8 x))) = byteToBits8 x at h
    simpa only [Equiv.apply_symm_apply] using h
  let y := bitPerm8 (croackPin j) ((byteToBits8 x).xor (croackA8 j))
  have ⟨hout, hx⟩ := croackBox8_y_subst j (byteToBits8 x)
  have hfp : (poutFast j (y.gfInv.aesLin.xor aesC63Lit)).xor (croackBLit j) =
      (pinInvFast j y).xor (croackALit j) := by
    rw [hout, hx, h8]
  have hall := of_allBits8 croackBox8_fp_check y
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, bits8Eq_iff] at hall
  fin_cases j
  · exact hall.1.1.1.1.1.1.1 hfp
  · exact hall.1.1.1.1.1.2 hfp
  · exact hall.1.1.1.2 hfp
  · exact hall.1.2 hfp

/-- None of the four Table 2 CroackBoxes has an opposite fixed point
(`S_j(x) ≠ x ⊕ 0xff`, `main.tex:206`). -/
theorem croackBox_no_opposite_fixed_point (j : Fin 4) (x : Byte) :
    croackBox j x ≠ x ^^^ 0xff#8 := by
  intro heq
  have h8 : croackBox8 j (byteToBits8 x) = (byteToBits8 x).xor bits8FF := by
    have h := congrArg byteToBits8 heq
    rw [byteToBits8_xor] at h
    have hff : byteToBits8 0xff#8 = bits8FF := rfl
    rw [hff] at h
    change byteEquivBits8 (byteEquivBits8.symm (croackBox8 j (byteToBits8 x))) = _ at h
    simpa only [Equiv.apply_symm_apply] using h
  let y := bitPerm8 (croackPin j) ((byteToBits8 x).xor (croackA8 j))
  have ⟨hout, hx⟩ := croackBox8_y_subst j (byteToBits8 x)
  have hfp : (poutFast j (y.gfInv.aesLin.xor aesC63Lit)).xor (croackBLit j) =
      ((pinInvFast j y).xor (croackALit j)).xor bits8FF := by
    rw [hout, hx, h8]
  have hall := of_allBits8 croackBox8_fp_check y
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, bits8Eq_iff] at hall
  fin_cases j
  · exact hall.1.1.1.1.1.1.2 hfp
  · exact hall.1.1.1.1.2 hfp
  · exact hall.1.1.2 hfp
  · exact hall.2 hfp

end Papers.arxiv_2606_21779
