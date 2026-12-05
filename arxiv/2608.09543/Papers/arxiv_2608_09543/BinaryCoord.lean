module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09543.BinaryEchelon
public import Papers.arxiv_2608_09543.WitnessGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Binary Coordinate Group `GCoordBV` and Subgroup Projection Calculus

This module establishes the `BitVec` coordinate model `GCoordBV` isomorphic to `GCoord` and
`WitnessG`, together with the projection `piSubgroup` (`π(M) ≤ V8`), central part
`centralSubmodule` (`C_M ≤ C35`), order formula `|M| = 2 ^ (dim π(M) + dim C_M)`
(`eq:order-from-projection`), and intersection/product formulas (`eq:intersection-recipe`) from
Appendix A of Shahram Khazaei, *Separating Abelian and Homomorphic Entropy Cones*
(`arXiv:2608.09543v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_09543

open scoped Pointwise commutatorElement

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

/-! ## Binary Bridges for `V8` and `C35` -/

/-- Convert `u : V8` to `BitVec 8`. -/
abbrev v8ToBV (u : V8) : BitVec 8 := vecToBV u

/-- Convert `x : BitVec 8` to `V8`. -/
abbrev bvToV8 (x : BitVec 8) : V8 := bvToVec x

/-- Equivalence `V8 ≃ BitVec 8` identifying `+` with `^^^`. -/
@[expose] def v8EquivBV : V8 ≃ BitVec 8 := vecEquivBV 8

@[simp] theorem v8EquivBV_apply (u : V8) : v8EquivBV u = v8ToBV u := rfl
@[simp] theorem v8EquivBV_symm_apply (x : BitVec 8) : v8EquivBV.symm x = bvToV8 x := rfl

/-- Map a basis label in `C35` to its bit index in `Fin 35`. -/
@[expose] def c35ToIdx : ({i : Fin 8 // i ≠ 5} ⊕ CommPair) → Fin 35
  | Sum.inl ⟨⟨iv, hiv⟩, hi⟩ =>
    ⟨if iv < 5 then iv else iv - 1, by
      have : iv ≠ 5 := fun h ↦ hi (Fin.ext (by simpa using h)); split_ifs <;> omega⟩
  | Sum.inr ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij⟩ =>
    ⟨7 + jv * (jv - 1) / 2 + iv, by
      have : iv < jv := hij; have : jv * (jv - 1) ≤ 7 * 6 := Nat.mul_le_mul (by omega) (by omega)
      omega⟩

/-- Map a bit index in `Fin 35` back to its basis label in `C35`. -/
@[expose] def idxToC35 (k : Fin 35) : ({i : Fin 8 // i ≠ 5} ⊕ CommPair) :=
  let kv := k.val; let m := kv - 7
  if _ : kv < 5 then Sum.inl ⟨⟨kv, by omega⟩, by simp [Fin.ext_iff]; omega⟩
  else if _ : kv < 7 then Sum.inl ⟨⟨kv + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
  else if _ : m < 1 then Sum.inr ⟨(⟨m, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]; omega⟩
  else if _ : m < 3 then Sum.inr ⟨(⟨m - 1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]; omega⟩
  else if _ : m < 6 then Sum.inr ⟨(⟨m - 3, by omega⟩, ⟨3, by omega⟩), by simp [Fin.lt_def]; omega⟩
  else if _ : m < 10 then
    Sum.inr ⟨(⟨m - 6, by omega⟩, ⟨4, by omega⟩), by simp [Fin.lt_def]; omega⟩
  else if _ : m < 15 then
    Sum.inr ⟨(⟨m - 10, by omega⟩, ⟨5, by omega⟩), by simp [Fin.lt_def]; omega⟩
  else if _ : m < 21 then
    Sum.inr ⟨(⟨m - 15, by omega⟩, ⟨6, by omega⟩), by simp [Fin.lt_def]; omega⟩
  else Sum.inr ⟨(⟨m - 21, by have := k.isLt; omega⟩, ⟨7, by omega⟩),
    by simp [Fin.lt_def]; have := k.isLt; omega⟩

/-- Equivalence between the 35 basis labels of `C35` and `Fin 35`. -/
@[expose] def c35IdxEquiv : ({i : Fin 8 // i ≠ 5} ⊕ CommPair) ≃ Fin 35 :=
  ⟨c35ToIdx, idxToC35, by decide, by decide⟩

/-- Convert `w : C35` to `Fin 35 → ZMod 2`. -/
@[expose] def c35ToFin35 (w : C35) : Fin 35 → ZMod 2 :=
  fun k ↦ match idxToC35 k with | Sum.inl i => w.1 i | Sum.inr p => w.2 p

/-- Convert `v : Fin 35 → ZMod 2` to `C35`. -/
@[expose] def fin35ToC35 (v : Fin 35 → ZMod 2) : C35 :=
  (fun i ↦ v (c35ToIdx (Sum.inl i)), fun p ↦ v (c35ToIdx (Sum.inr p)))

/-- `ZMod 2`-linear isomorphism `C35 ≃ₗ[ZMod 2] (Fin 35 → ZMod 2)`. -/
@[expose] def c35LinearEquiv : C35 ≃ₗ[ZMod 2] (Fin 35 → ZMod 2) where
  toFun := c35ToFin35; invFun := fin35ToC35
  map_add' _ _ := funext fun k ↦ by
    simp only [c35ToFin35, Pi.add_apply, Prod.fst_add, Prod.snd_add]; cases idxToC35 k <;> rfl
  map_smul' _ _ := funext fun k ↦ by
    simp only [c35ToFin35, RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
    cases idxToC35 k <;> rfl
  left_inv w := by
    ext i
    · dsimp [fin35ToC35, c35ToFin35]
      rw [show idxToC35 (c35ToIdx (Sum.inl i)) = Sum.inl i from c35IdxEquiv.left_inv _]
    · dsimp [fin35ToC35, c35ToFin35]
      rw [show idxToC35 (c35ToIdx (Sum.inr i)) = Sum.inr i from c35IdxEquiv.left_inv _]
  right_inv v := funext fun k ↦ by
    dsimp [c35ToFin35, fin35ToC35]
    cases h : idxToC35 k <;>
      simp only [show c35ToIdx (idxToC35 k) = k from c35IdxEquiv.right_inv k, ← h]

/-- Convert `w : C35` to `BitVec 35`. -/
@[expose] def c35ToBV (w : C35) : BitVec 35 := vecToBV (c35ToFin35 w)

/-- Convert `x : BitVec 35` to `C35`. -/
@[expose] def bvToC35 (x : BitVec 35) : C35 := fin35ToC35 (bvToVec x)

/-- Equivalence `C35 ≃ BitVec 35` identifying `+` with `^^^`. -/
@[expose] def c35EquivBV : C35 ≃ BitVec 35 := c35LinearEquiv.toEquiv.trans (vecEquivBV 35)

@[simp] theorem c35EquivBV_apply (w : C35) : c35EquivBV w = c35ToBV w := rfl
@[simp] theorem c35EquivBV_symm_apply (x : BitVec 35) : c35EquivBV.symm x = bvToC35 x := rfl
@[simp] theorem c35ToBV_bvToC35 (x : BitVec 35) : c35ToBV (bvToC35 x) = x :=
  c35EquivBV.apply_symm_apply x
@[simp] theorem bvToC35_c35ToBV (w : C35) : bvToC35 (c35ToBV w) = w :=
  c35EquivBV.symm_apply_apply w
@[simp] theorem c35ToFin35_bvToC35 (x : BitVec 35) : c35ToFin35 (bvToC35 x) = bvToVec x :=
  c35LinearEquiv.apply_symm_apply (bvToVec x)
@[simp] theorem bvToVec_c35ToBV (w : C35) : bvToVec (c35ToBV w) = c35ToFin35 w :=
  bvToVec_vecToBV (c35ToFin35 w)
@[simp] theorem c35ToBV_zero : c35ToBV 0 = 0#35 := by
  change vecToBV (c35LinearEquiv 0) = 0#35; simp
@[simp] theorem c35ToBV_add (w₁ w₂ : C35) : c35ToBV (w₁ + w₂) = c35ToBV w₁ ^^^ c35ToBV w₂ := by
  change vecToBV (c35LinearEquiv (w₁ + w₂)) = _; rw [map_add, vecToBV_add]; rfl
@[simp] theorem bvToC35_zero : bvToC35 0#35 = 0 := by
  change c35LinearEquiv.symm (bvToVec 0#35) = 0; simp
@[simp] theorem bvToC35_xor (x y : BitVec 35) : bvToC35 (x ^^^ y) = bvToC35 x + bvToC35 y := by
  change c35LinearEquiv.symm (bvToVec (x ^^^ y)) = _; rw [bvToVec_xor, map_add]; rfl

@[simp] theorem bvToC35_fst (x : BitVec 35) (i : {i : Fin 8 // i ≠ 5}) :
    (bvToC35 x).1 i = bvToVec x (c35ToIdx (Sum.inl i)) := rfl

@[simp] theorem bvToC35_snd (x : BitVec 35) (p : CommPair) :
    (bvToC35 x).2 p = bvToVec x (c35ToIdx (Sum.inr p)) := rfl

@[simp] theorem fin35ToC35_zero : fin35ToC35 0 = 0 := map_zero c35LinearEquiv.symm

@[simp] theorem fin35ToC35_add (a b : Fin 35 → ZMod 2) :
    fin35ToC35 (a + b) = fin35ToC35 a + fin35ToC35 b := map_add c35LinearEquiv.symm a b

@[simp] theorem fin35ToC35_fst (v : Fin 35 → ZMod 2) (i : {i : Fin 8 // i ≠ 5}) :
    (fin35ToC35 v).1 i = v (c35ToIdx (Sum.inl i)) := rfl

@[simp] theorem fin35ToC35_snd (v : Fin 35 → ZMod 2) (p : CommPair) :
    (fin35ToC35 v).2 p = v (c35ToIdx (Sum.inr p)) := rfl

/-! ## Bit-Parallel 2-Cocycle and Group Model `GCoordBV` -/

/-- Fast bit-parallel 2-cocycle `BitVec 8 → BitVec 8 → BitVec 35`. -/
@[expose] def cocycleBV (u v : BitVec 8) : BitVec 35 :=
  let sv := u.toNat &&& v.toNat; let vn := v.toNat
  let s := (sv &&& 31) ||| ((sv &&& 192) >>> 1)
  let c1 := if u.getLsbD 1 then (vn &&& 1) <<< 7 else 0
  let c2 := if u.getLsbD 2 then (vn &&& 3) <<< 8 else 0
  let c3 := if u.getLsbD 3 then (vn &&& 7) <<< 10 else 0
  let c4 := if u.getLsbD 4 then (vn &&& 15) <<< 13 else 0
  let c5 := if u.getLsbD 5 then (vn &&& 31) <<< 17 else 0
  let c6 := if u.getLsbD 6 then (vn &&& 63) <<< 22 else 0
  let c7 := if u.getLsbD 7 then (vn &&& 127) <<< 28 else 0
  BitVec.ofNat 35 (s ||| c1 ||| c2 ||| c3 ||| c4 ||| c5 ||| c6 ||| c7)

private lemma testBit_cBlock (b : Bool) (vn mask off k : ℕ) :
    (if b then (vn &&& mask) <<< off else 0).testBit k =
      (b && decide (off ≤ k) && mask.testBit (k - off) && vn.testBit (k - off)) := by
  cases b <;> simp [Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_comm, Bool.and_left_comm]

private lemma bool_and_zmod2 (a b : Bool) :
    (if (a && b) = true then (1 : ZMod 2) else 0) =
      (if a = true then (1 : ZMod 2) else 0) * (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- `bvToC35 (cocycleBV x y)` matches `cocycleF35 (bvToV8 x) (bvToV8 y)`. -/
theorem bvToC35_cocycleBV (x y : BitVec 8) :
    bvToC35 (cocycleBV x y) = cocycleF35 (bvToV8 x) (bvToV8 y) := by
  have hs_ge : ∀ k, 7 ≤ k →
      (((x.toNat &&& y.toNat) &&& 31) ||| (((x.toNat &&& y.toNat) &&& 192) >>> 1)).testBit k =
        false := fun k hk ↦ by
    have : (x.toNat &&& y.toNat) &&& 31 ≤ 31 := Nat.and_le_right
    have : (x.toNat &&& y.toNat) &&& 192 ≤ 192 := Nat.and_le_right
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.or_lt_two_pow (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) hk))
  ext i
  · rcases i with ⟨⟨iv, hiv⟩, hi⟩
    have hne : iv ≠ 5 := fun h ↦ hi (Fin.ext (by simpa using h))
    simp only [bvToC35, fin35ToC35_fst, bvToVec_apply, cocycleF35_fst_apply]
    rw [← bool_and_zmod2]; congr 1
    have hlt35 : (c35ToIdx (Sum.inl ⟨⟨iv, hiv⟩, hi⟩)).val < 35 := (c35ToIdx _).isLt
    rw [cocycleBV, BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_or, hlt35, decide_true, Bool.true_and, testBit_cBlock,
      Nat.testBit_shiftRight, Nat.testBit_and, BitVec.testBit_toNat]
    rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 6 ∨ iv = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [c35ToIdx] at hlt35 ⊢; simp [Nat.testBit])
  · rcases i with ⟨⟨⟨iv, hiv⟩, ⟨jv, hjv⟩⟩, hij⟩
    simp only [bvToC35, fin35ToC35_snd, bvToVec_apply, cocycleF35_snd_apply]
    rw [← bool_and_zmod2]; congr 1
    have hge7 : 7 ≤ (c35ToIdx (Sum.inr ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij⟩)).val := by
      dsimp [c35ToIdx]; omega
    have hlt35 : (c35ToIdx (Sum.inr ⟨(⟨iv, hiv⟩, ⟨jv, hjv⟩), hij⟩)).val < 35 := (c35ToIdx _).isLt
    rw [cocycleBV, BitVec.getLsbD_ofNat]
    simp only [Nat.testBit_or, hlt35, decide_true, Bool.true_and, hs_ge _ hge7, Bool.false_or,
      testBit_cBlock, BitVec.testBit_toNat]
    have hij' : iv < jv := hij; dsimp [c35ToIdx] at hge7 hlt35 ⊢
    rcases (show jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp [Nat.testBit]

/-- `cocycleBV` agrees with `c35ToBV (cocycleF35 u v)`. -/
theorem cocycleBV_eq (u v : V8) : cocycleBV (v8ToBV u) (v8ToBV v) = c35ToBV (cocycleF35 u v) :=
  c35EquivBV.symm.injective (by simp [bvToC35_cocycleBV])

/-- Explicit `BitVec` coordinate model `GCoordBV` of `GCoord`. -/
@[ext] structure GCoordBV where
  /-- 8-bit projection coordinate in `BitVec 8`. -/
  u : BitVec 8
  /-- 35-bit central coordinate in `BitVec 35`. -/
  c : BitVec 35
  deriving DecidableEq

/-- Group multiplication on `GCoordBV`. -/
@[expose] def mulBV (x y : GCoordBV) : GCoordBV :=
  ⟨x.u ^^^ y.u, x.c ^^^ y.c ^^^ cocycleBV x.u y.u⟩

/-- Group inversion on `GCoordBV`. -/
@[expose] def invBV (x : GCoordBV) : GCoordBV := ⟨x.u, x.c ^^^ cocycleBV x.u x.u⟩

/-- Fast squaring on `GCoordBV` (`x^2 = (0, f(u, u))`). -/
@[expose] def sqBV (x : GCoordBV) : GCoordBV := ⟨0#8, cocycleBV x.u x.u⟩

/-- Fast commutator `[x, y]` on `GCoordBV`. -/
@[expose] def commBV (x y : GCoordBV) : GCoordBV :=
  ⟨0#8, cocycleBV x.u y.u ^^^ cocycleBV y.u x.u⟩

/-- Standard generator `g_{i+1}` in `GCoordBV` (`i : Fin 8`). -/
@[expose] def gCoordBV (i : Fin 8) : GCoordBV := ⟨BitVec.twoPow 8 i.val, 0#35⟩

/-- Convert `GCoord` to `GCoordBV`. -/
@[expose] def gCoordToBV (x : GCoord) : GCoordBV := ⟨v8ToBV x.u, c35ToBV x.c⟩

/-- Convert `GCoordBV` to `GCoord`. -/
@[expose] def bvToGCoord (x : GCoordBV) : GCoord := ⟨bvToV8 x.u, bvToC35 x.c⟩

@[simp] theorem sqBV_u (x : GCoordBV) : (sqBV x).u = 0#8 := rfl
@[simp] theorem sqBV_c (x : GCoordBV) : (sqBV x).c = cocycleBV x.u x.u := rfl
@[simp] theorem commBV_u (x y : GCoordBV) : (commBV x y).u = 0#8 := rfl
@[simp] theorem commBV_c (x y : GCoordBV) :
    (commBV x y).c = cocycleBV x.u y.u ^^^ cocycleBV y.u x.u := rfl
@[simp] theorem gCoordBV_u (i : Fin 8) : (gCoordBV i).u = BitVec.twoPow 8 i.val := rfl
@[simp] theorem gCoordBV_c (i : Fin 8) : (gCoordBV i).c = 0#35 := rfl
@[simp] theorem bvToGCoord_u (x : GCoordBV) : (bvToGCoord x).u = bvToV8 x.u := rfl
@[simp] theorem bvToGCoord_c (x : GCoordBV) : (bvToGCoord x).c = bvToC35 x.c := rfl
theorem bvToGCoord_def (x : GCoordBV) : bvToGCoord x = ⟨bvToV8 x.u, bvToC35 x.c⟩ := rfl

@[simp] theorem gCoordToBV_bvToGCoord (x : GCoordBV) : gCoordToBV (bvToGCoord x) = x := by
  ext <;> simp [gCoordToBV, bvToGCoord]

@[simp] theorem bvToGCoord_gCoordToBV (x : GCoord) : bvToGCoord (gCoordToBV x) = x := by
  ext <;> simp [gCoordToBV, bvToGCoord]

/-- Injectivity of `bvToGCoord`. -/
theorem bvToGCoord_injective : Function.Injective bvToGCoord :=
  fun _ _ h ↦ by simpa using congrArg gCoordToBV h

@[simp] theorem bvToGCoord_mulBV (x y : GCoordBV) :
    bvToGCoord (mulBV x y) = bvToGCoord x * bvToGCoord y := by
  ext i <;> simp [bvToGCoord, mulBV, bvToC35_cocycleBV]

@[simp] theorem bvToGCoord_invBV (x : GCoordBV) :
    bvToGCoord (invBV x) = (bvToGCoord x)⁻¹ := by
  ext i <;> simp [bvToGCoord, invBV, bvToC35_cocycleBV]

@[simp] theorem bvToGCoord_zero : bvToGCoord ⟨0#8, 0#35⟩ = 1 := by ext i <;> simp [bvToGCoord]

instance instGroupGCoordBV : Group GCoordBV where
  one := ⟨0#8, 0#35⟩; mul := mulBV; inv := invBV
  mul_assoc x y z := bvToGCoord_injective (by
    change bvToGCoord (mulBV (mulBV x y) z) = bvToGCoord (mulBV x (mulBV y z)); simp [mul_assoc])
  one_mul x := bvToGCoord_injective (by
    change bvToGCoord (mulBV ⟨0#8, 0#35⟩ x) = bvToGCoord x; simp)
  mul_one x := bvToGCoord_injective (by
    change bvToGCoord (mulBV x ⟨0#8, 0#35⟩) = bvToGCoord x; simp)
  inv_mul_cancel x := bvToGCoord_injective (by
    change bvToGCoord (mulBV (invBV x) x) = bvToGCoord ⟨0#8, 0#35⟩; simp)

/-- Group isomorphism `GCoord ≃* GCoordBV`. -/
@[expose] def gCoordEquivBV : GCoord ≃* GCoordBV where
  toFun := gCoordToBV; invFun := bvToGCoord
  left_inv := bvToGCoord_gCoordToBV; right_inv := gCoordToBV_bvToGCoord
  map_mul' x y := bvToGCoord_injective (by
    change bvToGCoord (gCoordToBV (x * y)) =
      bvToGCoord (mulBV (gCoordToBV x) (gCoordToBV y)); simp)

instance instFintypeGCoordBV : Fintype GCoordBV := Fintype.ofEquiv GCoord gCoordEquivBV.toEquiv

@[simp] theorem GCoordBV.one_u : (1 : GCoordBV).u = 0#8 := rfl
@[simp] theorem GCoordBV.one_c : (1 : GCoordBV).c = 0#35 := rfl
@[simp] theorem GCoordBV.mul_def (x y : GCoordBV) : x * y = mulBV x y := rfl
@[simp] theorem GCoordBV.inv_def (x : GCoordBV) : x⁻¹ = invBV x := rfl
@[simp] theorem gCoordEquivBV_apply (x : GCoord) : gCoordEquivBV x = gCoordToBV x := rfl
@[simp] theorem gCoordEquivBV_symm_apply (x : GCoordBV) :
    gCoordEquivBV.symm x = bvToGCoord x := rfl

@[simp] theorem bvToGCoord_gCoordBV (i : Fin 8) : bvToGCoord (gCoordBV i) = gCoord i := by
  ext j <;> simp [bvToGCoord, gCoordBV, bvToVec_apply, Pi.single_apply, Fin.ext_iff, eq_comm]

@[simp] theorem gCoordToBV_gCoord (i : Fin 8) : gCoordToBV (gCoord i) = gCoordBV i :=
  bvToGCoord_injective (by simp)

@[simp] theorem bvToGCoord_sqBV (x : GCoordBV) : bvToGCoord (sqBV x) = bvToGCoord x ^ 2 := by
  rw [sq, ← bvToGCoord_mulBV]; ext <;> simp [sqBV, mulBV, BitVec.xor_self]

/-- Group isomorphism `WitnessG ≃* GCoordBV`. -/
noncomputable def witnessGToBV : WitnessG ≃* GCoordBV :=
  witnessGEquivGCoord.trans gCoordEquivBV

theorem witnessGToBV_def : witnessGToBV = witnessGEquivGCoord.trans gCoordEquivBV := by rfl

theorem witnessGToBV_apply (x : WitnessG) :
    witnessGToBV x = gCoordToBV (witnessGEquivGCoord x) := by rfl

@[simp] theorem witnessGToBV_gWitness (i : Fin 8) : witnessGToBV (gWitness i) = gCoordBV i := by
  simp [witnessGToBV]

/-- Commutator formula in `GCoord`. -/
theorem gCoord_commutator_eq (a b : GCoord) :
    ⁅a, b⁆ = ⟨0, cocycleF35 a.u b.u + cocycleF35 b.u a.u⟩ := by
  change a * b * a⁻¹ * b⁻¹ = _; ext i
  · simp only [GCoord.mul_u, GCoord.inv_u, Pi.add_apply, Pi.zero_apply]; ring_nf
    simp [show (2 : ZMod 2) = 0 from by decide]
  · simp only [GCoord.mul_c, GCoord.inv_c, GCoord.mul_u, GCoord.inv_u, Prod.fst_add,
      Pi.add_apply, cocycleF35_fst_apply]; ring_nf
    rw [show (2 : ZMod 2) = 0 from by decide, show (4 : ZMod 2) = 0 from by decide]; ring
  · simp only [GCoord.mul_c, GCoord.inv_c, GCoord.mul_u, GCoord.inv_u, Prod.snd_add,
      Pi.add_apply, cocycleF35_snd_apply]; ring_nf
    rw [show (2 : ZMod 2) = 0 from by decide, show (3 : ZMod 2) = 1 from by decide]; ring

@[simp] theorem bvToGCoord_commBV (x y : GCoordBV) :
    bvToGCoord (commBV x y) = ⁅bvToGCoord x, bvToGCoord y⁆ := by
  rw [gCoord_commutator_eq]; ext i <;> simp [commBV, bvToGCoord, bvToC35_cocycleBV]

/-- Conjugation formula `g * x * g⁻¹ = x * ⁅x, g⁆` in `GCoord`. -/
theorem gCoord_conj_eq (g x : GCoord) : g * x * g⁻¹ = x * ⁅x, g⁆ := by
  have hmc : g * x = x * (g * ⁅x, g⁆) := by
    rw [gCoord_commutator_eq]; ext i
    · simp [add_comm]
    · simp only [GCoord.mul_c, GCoord.mul_u, Prod.fst_add, Pi.add_apply, Pi.zero_apply,
        cocycleF35_fst_apply]; ring_nf; rw [show (3 : ZMod 2) = 1 from by decide]; ring
    · simp only [GCoord.mul_c, GCoord.mul_u, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
        cocycleF35_snd_apply]; ring_nf; rw [show (2 : ZMod 2) = 0 from by decide]; ring
  rw [hmc, mul_assoc, Subgroup.mem_center_iff.mp (commutator_mem_center x g) g,
    mul_assoc, mul_inv_cancel, mul_one]

/-- Product-of-lifts difference identity in `GCoord` when paired elements share projections. -/
theorem gCoord_list_prod_mul_inv (L : List (GCoord × GCoord)) (hu : ∀ p ∈ L, p.1.u = p.2.u) :
    (L.map Prod.fst).prod * ((L.map Prod.snd).prod)⁻¹ =
      ⟨0, (L.map fun p ↦ p.1.c + p.2.c).sum⟩ := by
  induction L with
  | nil => simp; rfl
  | cons p rest ih =>
    have hpu : p.1.u = p.2.u := hu p List.mem_cons_self
    have hrest := ih (fun q hq ↦ hu q (List.mem_cons_of_mem p hq))
    have hpair : p.1 * p.2⁻¹ = ⟨0, p.1.c + p.2.c⟩ := by
      ext i
      · simp [hpu, zmod2_add_self']
      · simp only [GCoord.mul_c, GCoord.inv_c, GCoord.inv_u, Prod.fst_add, Pi.add_apply,
          cocycleF35_fst_apply, hpu]
        rw [add_assoc (p.1.c.1 i), add_assoc (p.2.c.1 i), zmod2_add_self', add_zero]
      · simp only [GCoord.mul_c, GCoord.inv_c, GCoord.inv_u, Prod.snd_add, Pi.add_apply,
          cocycleF35_snd_apply, hpu]
        rw [add_assoc (p.1.c.2 i), add_assoc (p.2.c.2 i), zmod2_add_self', add_zero]
    have hcent : ((rest.map Prod.fst).prod * ((rest.map Prod.snd).prod)⁻¹) ∈
        Subgroup.center GCoord := by
      rw [hrest]; exact mem_center_of_u_eq_zero rfl
    set P1 := (rest.map Prod.fst).prod
    set P2 := (rest.map Prod.snd).prod
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_inv_rev]
    calc p.1 * P1 * (P2⁻¹ * p.2⁻¹)
        = p.1 * (P1 * P2⁻¹ * p.2⁻¹) := by simp only [mul_assoc]
      _ = (P1 * P2⁻¹) * (p.1 * p.2⁻¹) := by
            rw [← mul_assoc p.1 (P1 * P2⁻¹) p.2⁻¹,
              Subgroup.mem_center_iff.mp hcent p.1, mul_assoc]
      _ = ⟨0, (rest.map fun q ↦ q.1.c + q.2.c).sum⟩ * ⟨0, p.1.c + p.2.c⟩ := by
            rw [hrest, hpair]
      _ = ⟨0, p.1.c + p.2.c + (rest.map fun q ↦ q.1.c + q.2.c).sum⟩ := by
            apply GCoord.ext
            · simp
            · simp [add_comm]

/-! ## Projection and Central-Part Calculus (`eq:order-from-projection`) -/

/-- Projection `π(M) ≤ V8` of a subgroup `M ≤ GCoord` as an `𝔽₂`-submodule. -/
def piSubgroup (M : Subgroup GCoord) : Submodule (ZMod 2) V8 where
  carrier := {u : V8 | ∃ x ∈ M, x.u = u}
  zero_mem' := ⟨1, M.one_mem, rfl⟩
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, M.mul_mem hx hy, rfl⟩
  smul_mem' r _ hu := by
    rcases zmod2_eq_zero_or_one' r with rfl | rfl
    · exact ⟨1, M.one_mem, by simp⟩
    · simpa using hu

@[simp] theorem mem_piSubgroup_iff (M : Subgroup GCoord) (u : V8) :
    u ∈ piSubgroup M ↔ ∃ x ∈ M, x.u = u := Iff.rfl

/-- Central part `C_M = M ∩ C'` of a subgroup `M ≤ GCoord` as an `𝔽₂`-submodule of `C35`. -/
def centralSubmodule (M : Subgroup GCoord) : Submodule (ZMod 2) C35 where
  carrier := {w : C35 | (⟨0, w⟩ : GCoord) ∈ M}
  zero_mem' := M.one_mem
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    have hm : (⟨0, w₁⟩ : GCoord) * ⟨0, w₂⟩ = ⟨0, w₁ + w₂⟩ := by ext <;> simp
    change (⟨0, w₁ + w₂⟩ : GCoord) ∈ M; rw [← hm]; exact M.mul_mem hw₁ hw₂
  smul_mem' r w hw := by
    rcases zmod2_eq_zero_or_one' r with rfl | rfl
    · change (⟨0, (0 : ZMod 2) • w⟩ : GCoord) ∈ M; rw [zero_smul]; exact M.one_mem
    · change (⟨0, (1 : ZMod 2) • w⟩ : GCoord) ∈ M; rwa [one_smul]

@[simp] theorem mem_centralSubmodule_iff (M : Subgroup GCoord) (w : C35) :
    w ∈ centralSubmodule M ↔ (⟨0, w⟩ : GCoord) ∈ M := Iff.rfl

/-- Monotonicity of `piSubgroup`. -/
theorem piSubgroup_mono {M N : Subgroup GCoord} (h : M ≤ N) : piSubgroup M ≤ piSubgroup N :=
  fun _ ⟨x, hx, hu⟩ ↦ ⟨x, h hx, hu⟩

/-- Monotonicity of `centralSubmodule`. -/
theorem centralSubmodule_mono {M N : Subgroup GCoord} (h : M ≤ N) :
    centralSubmodule M ≤ centralSubmodule N := fun _ hw ↦ h hw

/-- Equation (`eq:order-from-projection`): `|M| = |π(M)| * |C_M|`. -/
theorem card_subgroup_eq_card_pi_mul_central (M : Subgroup GCoord) :
    Nat.card M = Nat.card (piSubgroup M) * Nat.card (centralSubmodule M) := by
  let φ : M →* Multiplicative V8 := piCoord.comp M.subtype
  have hcard : Nat.card M = Nat.card φ.range * Nat.card φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker]
    congr 1; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hpi : Nat.card φ.range = Nat.card (piSubgroup M) := Nat.card_congr
    ⟨fun x ↦ ⟨Multiplicative.toAdd x.1, let ⟨⟨y, hy⟩, hyx⟩ := x.2
        ⟨y, hy, by simpa [φ] using congrArg Multiplicative.toAdd hyx⟩⟩,
      fun u ↦ ⟨Multiplicative.ofAdd u.1, let ⟨y, hy, hyu⟩ := u.2; ⟨⟨y, hy⟩, by simp [φ, hyu]⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hker : Nat.card φ.ker = Nat.card (centralSubmodule M) := Nat.card_congr
    ⟨fun x ↦ ⟨x.1.1.c, by
        have hu : x.1.1.u = 0 := by
          simpa [φ] using congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp x.2)
        change (⟨0, x.1.1.c⟩ : GCoord) ∈ M; rw [← hu]; exact x.1.2⟩,
      fun w ↦ ⟨⟨⟨0, w.1⟩, w.2⟩, by simp [φ]⟩,
      fun x ↦ by
        have hu : x.1.1.u = 0 := by
          simpa [φ] using congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp x.2)
        ext i <;> first | exact (congrFun hu i).symm | rfl,
      fun _ ↦ rfl⟩
  rw [hcard, hpi, hker]

/-- Rank-cardinality formula `|M| = 2 ^ (dim π(M) + dim C_M)`. -/
theorem card_subgroup_eq_two_pow_finrank (M : Subgroup GCoord) :
    Nat.card M = 2 ^ (Module.finrank (ZMod 2) (piSubgroup M) +
      Module.finrank (ZMod 2) (centralSubmodule M)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_subgroup_eq_card_pi_mul_central,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := piSubgroup M),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := centralSubmodule M),
    Nat.card_eq_fintype_card, ZMod.card, ← pow_add]

/-- First half of (`eq:intersection-recipe`): `C_{M ∩ N} = C_M ∩ C_N`. -/
@[simp] theorem centralSubmodule_inf (M N : Subgroup GCoord) :
    centralSubmodule (M ⊓ N) = centralSubmodule M ⊓ centralSubmodule N := by
  ext w; simp [mem_centralSubmodule_iff, Subgroup.mem_inf]

/-- Second half of (`eq:intersection-recipe`): `u ∈ π(M ∩ N) ↔ m(u) n(u)⁻¹ ∈ C_M + C_N`. -/
theorem mem_piSubgroup_inf_iff {M N : Subgroup GCoord} {m n : GCoord}
    (hm : m ∈ M) (hn : n ∈ N) (huv : m.u = n.u) :
    m.u ∈ piSubgroup (M ⊓ N) ↔ (m * n⁻¹).c ∈ centralSubmodule M ⊔ centralSubmodule N := by
  have hu0 : (m * n⁻¹).u = 0 := by ext i; simp [huv, zmod2_add_self']
  constructor
  · rintro ⟨x, ⟨hxM, hxN⟩, hxu⟩
    have hmxu : (m * x⁻¹).u = 0 := by ext i; simp [hxu, zmod2_add_self']
    have hxnu : (x * n⁻¹).u = 0 := by ext i; simp [hxu, huv, zmod2_add_self']
    have hmxc : (m * x⁻¹).c ∈ centralSubmodule M := by
      rw [mem_centralSubmodule_iff, ← hmxu]; exact M.mul_mem hm (M.inv_mem hxM)
    have hxnc : (x * n⁻¹).c ∈ centralSubmodule N := by
      rw [mem_centralSubmodule_iff, ← hxnu]; exact N.mul_mem hxN (N.inv_mem hn)
    rw [show (m * n⁻¹).c = (m * x⁻¹).c + (x * n⁻¹).c by
      rw [← show (m * x⁻¹) * (x * n⁻¹) = m * n⁻¹ from by group, GCoord.mul_c, hmxu, hxnu]; simp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmxc) (Submodule.mem_sup_right hxnc)
  · intro hmem; rcases Submodule.mem_sup.mp hmem with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
    have hmn : m * n⁻¹ = ⟨0, w₁⟩ * ⟨0, w₂⟩ := by
      ext i <;> first | exact congrFun hu0 i | simp [← hsum]
    have hxeq : (⟨0, w₁⟩ : GCoord)⁻¹ * m = ⟨0, w₂⟩ * n := by
      calc (⟨0, w₁⟩ : GCoord)⁻¹ * m = (⟨0, w₁⟩ : GCoord)⁻¹ * (m * n⁻¹) * n := by group
        _ = (⟨0, w₁⟩ : GCoord)⁻¹ * (⟨0, w₁⟩ * ⟨0, w₂⟩) * n := by rw [hmn]
        _ = ⟨0, w₂⟩ * n := by group
    exact ⟨(⟨0, w₁⟩ : GCoord)⁻¹ * m,
      ⟨M.mul_mem (M.inv_mem hw₁) hm, hxeq ▸ N.mul_mem hw₂ hn⟩, by simp⟩

@[simp] theorem piSubgroup_sup (M N : Subgroup GCoord) :
    piSubgroup (M ⊔ N) = piSubgroup M ⊔ piSubgroup N := by
  apply le_antisymm
  · rintro u ⟨x, hx, rfl⟩
    have hcl : ∀ y ∈ Subgroup.closure ((M : Set GCoord) ∪ (N : Set GCoord)),
        y.u ∈ piSubgroup M ⊔ piSubgroup N := fun y hy ↦ by
      induction hy using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with hz | hz
        · exact Submodule.mem_sup_left ⟨z, hz, rfl⟩
        · exact Submodule.mem_sup_right ⟨z, hz, rfl⟩
      | one => exact Submodule.zero_mem _
      | mul _ _ _ _ ha hb => simpa [GCoord.mul_u] using Submodule.add_mem _ ha hb
      | inv _ _ ha => simpa [GCoord.inv_u] using ha
    exact hcl x (by simpa [Subgroup.sup_eq_closure] using hx)
  · exact sup_le (piSubgroup_mono le_sup_left) (piSubgroup_mono le_sup_right)

/-- For subgroups `M, N ≤ GCoord` with `N` normal and disjoint projections, `C_{MN} = C_M + C_N`. -/
theorem centralSubmodule_sup_eq_of_disjoint_pi (M N : Subgroup GCoord)
    [N.Normal] (hdisj : piSubgroup M ⊓ piSubgroup N = ⊥) :
    centralSubmodule (M ⊔ N) = centralSubmodule M ⊔ centralSubmodule N := by
  apply le_antisymm
  · intro w hw
    have hmul : (⟨0, w⟩ : GCoord) ∈ ((M : Set GCoord) * (N : Set GCoord)) := by
      rw [← Subgroup.mul_normal M N]; exact hw
    rcases Set.mem_mul.mp hmul with ⟨m, hm, n, hn, hmn⟩
    have hu_eq : m.u = n.u := funext fun i ↦ by
      have hi := congrFun (show m.u + n.u = 0 by simpa using congrArg GCoord.u hmn) i
      rcases zmod2_eq_zero_or_one' (m.u i) with h0 | h1 <;>
        rcases zmod2_eq_zero_or_one' (n.u i) with h2 | h3 <;>
        simp_all [show (1 : ZMod 2) + 1 = 0 from by decide]
    have hm_in : m.u ∈ piSubgroup M ⊓ piSubgroup N := ⟨⟨m, hm, rfl⟩, ⟨n, hn, hu_eq.symm⟩⟩
    rw [hdisj, Submodule.mem_bot] at hm_in; have hn0 : n.u = 0 := hu_eq.symm.trans hm_in
    have hmC : m.c ∈ centralSubmodule M := by rwa [mem_centralSubmodule_iff, ← hm_in]
    have hnC : n.c ∈ centralSubmodule N := by rwa [mem_centralSubmodule_iff, ← hn0]
    rw [show w = m.c + n.c by simpa [hm_in, hn0] using (congrArg GCoord.c hmn).symm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmC) (Submodule.mem_sup_right hnC)
  · exact sup_le (centralSubmodule_mono le_sup_left) (centralSubmodule_mono le_sup_right)

/-- Two subgroups with `H₁ ≤ H₂` agree if their projections and central parts coincide. -/
theorem eq_of_le_of_pi_of_central {H₁ H₂ : Subgroup GCoord} (hle : H₁ ≤ H₂)
    (hpi : piSubgroup H₂ ≤ piSubgroup H₁)
    (hc : centralSubmodule H₂ ≤ centralSubmodule H₁) : H₁ = H₂ := by
  apply le_antisymm hle; intro z hz
  rcases hpi ⟨z, hz, rfl⟩ with ⟨x, hx, hxu⟩
  have hzxu : (z * x⁻¹).u = 0 := by ext i; simp [hxu, zmod2_add_self']
  have hzx : (z * x⁻¹).c ∈ centralSubmodule H₂ := by
    rw [mem_centralSubmodule_iff, ← hzxu]; exact H₂.mul_mem hz (H₂.inv_mem (hle hx))
  have hzx1 : z * x⁻¹ ∈ H₁ := by have := hc hzx; rwa [mem_centralSubmodule_iff, ← hzxu] at this
  rw [← show (z * x⁻¹) * x = z from by group]; exact H₁.mul_mem hzx1 hx

end Papers.arxiv_2608_09543

end
