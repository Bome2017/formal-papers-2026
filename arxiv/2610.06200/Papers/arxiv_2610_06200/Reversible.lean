module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, "On Reversible Rings,
Their Generalization and Quasi-Idempotent Elements", arXiv:2610.06200 (v1),
https://arxiv.org/abs/2610.06200. Original paper copyright (c) 2026 Vivek Bhabani Lama, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import Papers.arxiv_2610_06200.QuasiIdempotent

import PaperLib.RingTheory.Nilpotent.UpperTriangular

/-!
# Quasi-Idempotent Characterizations of Reversible and i-Reversible Rings

This module formalizes the characterizations of reversible rings and i-reversible rings in terms of
idempotent and quasi-idempotent elements over unital associative rings (not assumed commutative),
following Section 2 of Vivek Bhabani Lama, *On Reversible Rings, Their Generalization and
Quasi-Idempotent Elements* (`arXiv:2610.06200v1`), together with structural invariance results and
concrete non-commutative separation witnesses over `ℤ`.

## Main declarations

* `Ring.IsReversible.isIdempotentElem_mul_comm`,
  `Ring.isReversible_iff_isIdempotentElem_mul_comm`: Jung–Kim–Lee–Ryu characterization of
  reversible unital rings by `IsIdempotentElem (a * b) → IsIdempotentElem (b * a)`.
* `Ring.IsReversible.isQuasiIdempotentElem_mul_comm`,
  `Ring.isReversible_iff_isQuasiIdempotentElem_mul_comm`: characterization of reversible unital
  rings by `Ring.IsQuasiIdempotentElem (a * b) → Ring.IsQuasiIdempotentElem (b * a)`.
* `Ring.IsIReversible`, `Ring.isIReversible_iff`, `Ring.isIReversible_of_isReversible`,
  `Ring.IsReversible.toIsIReversible`: i-reversible (quasi-reversible) rings, where every nonzero
  idempotent product `a * b` has an idempotent reverse product `b * a`, and the implication from
  `Ring.IsReversible`.
* `RingEquiv.isIReversible_iff`, `Ring.instIsIReversibleMulOpposite`,
  `MulOpposite.isIReversible_iff`: preservation of `Ring.IsIReversible` under ring equivalences
  and passage to the opposite magma with zero `Rᵐᵒᵖ`.
* `Ring.IsIReversible.isQuasiIdempotentElem_mul_comm_of_ne_zero`,
  `Ring.isIReversible_iff_isQuasiIdempotentElem_mul_comm`: characterization of i-reversible unital
  rings via nonzero quasi-idempotent products `a * b`.
* `Quaternion.instIsReversibleInt`, `Quaternion.isReversible_and_not_comm_int`: `Quaternion ℤ` is
  a non-commutative reversible ring.
* `Matrix.constDiagUpperTri3Int`, `Matrix.constDiagUpperTri3Int_def`,
  `Matrix.mem_constDiagUpperTri3Int_iff`, `Matrix.instIsIReversibleConstDiagUpperTri3Int`,
  `Matrix.not_isReversible_constDiagUpperTri3Int`,
  `Matrix.isIReversible_and_not_isReversible_constDiagUpperTri3Int`: the `3 × 3` constant-diagonal
  upper-triangular integer matrix subring is i-reversible and not reversible.
* `Matrix.not_isIReversible_fin_three_int`: the full matrix ring `Matrix (Fin 3) (Fin 3) ℤ` is not
  i-reversible.

## Source correspondence

* `main.tex` (`arXiv:2610.06200v1`, Introduction & Section 2,
  ):
  * Definition 2.4 (lines 256, 297–299) — `Ring.IsReversible`, `Ring.isReversible_iff`
    (reused from `PaperLib.RingTheory.Nilpotent.ReducedHierarchy`).
  * Theorem 2.5 (, lines 258, 304–306) —
    `Ring.IsReversible.isIdempotentElem_mul_comm`,
    `Ring.isReversible_iff_isIdempotentElem_mul_comm`.
  * Theorem A / Theorem 2.6 (, lines 261–262, 310–321) —
    `Ring.IsReversible.isQuasiIdempotentElem_mul_comm`,
    `Ring.isReversible_iff_isQuasiIdempotentElem_mul_comm`.
  * Definition 2.7 & Introduction (lines 265–266, 325–327) — `Ring.IsIReversible`,
    `Ring.isIReversible_iff`, `Ring.isIReversible_of_isReversible`,
    `Ring.IsReversible.toIsIReversible`, `RingEquiv.isIReversible_iff`,
    `Ring.instIsIReversibleMulOpposite`, `MulOpposite.isIReversible_iff`.
  * Theorem B / Theorem 2.8 (, lines 270–271, 328–353) —
    `Ring.IsIReversible.isQuasiIdempotentElem_mul_comm_of_ne_zero`,
    `Ring.isIReversible_iff_isQuasiIdempotentElem_mul_comm`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### 1. Idempotent and Quasi-Idempotent Characterizations of Reversible Rings -/

namespace Ring

/-- In a reversible unital associative ring `R`, if `a * b` is idempotent, then `b * a` is also
idempotent. -/
theorem IsReversible.isIdempotentElem_mul_comm {R : Type*} [Ring R] [Ring.IsReversible R]
    {a b : R} (hab : IsIdempotentElem (a * b)) : IsIdempotentElem (b * a) := by
  have hzero : a * (b * (a * b - 1)) = 0 := by
    calc
      a * (b * (a * b - 1)) = (a * b) * (a * b) - a * b := by
        rw [← mul_assoc, mul_sub, mul_one]
      _ = 0 := by rw [hab.eq, sub_self]
  have hcomm : (b * (a * b - 1)) * a = 0 := Ring.IsReversible.mul_zero_comm hzero
  have hba : (b * a) * (b * a) - b * a = 0 := by
    calc
      (b * a) * (b * a) - b * a = (b * (a * b) - b * 1) * a := by
        simp only [sub_mul, mul_one, mul_assoc]
      _ = (b * (a * b - 1)) * a := by rw [← mul_sub]
      _ = 0 := hcomm
  exact sub_eq_zero.mp hba

/-- A unital associative ring `R` is reversible if and only if for all `a, b : R`, `a * b` being
idempotent implies `b * a` is idempotent. -/
theorem isReversible_iff_isIdempotentElem_mul_comm {R : Type*} [Ring R] :
    Ring.IsReversible R ↔
      ∀ a b : R, IsIdempotentElem (a * b) → IsIdempotentElem (b * a) := by
  refine ⟨fun h a b hab ↦ @IsReversible.isIdempotentElem_mul_comm R _ h a b hab, ?_⟩
  intro h
  rw [Ring.isReversible_iff]
  intro a b hab
  have hidem : IsIdempotentElem (b * a) := h a b (hab ▸ IsIdempotentElem.zero)
  calc
    b * a = (b * a) * (b * a) := hidem.eq.symm
    _ = b * ((a * b) * a) := by simp only [mul_assoc]
    _ = 0 := by rw [hab, zero_mul, mul_zero]

/-- In a reversible unital associative ring `R`, if `a * b` is quasi-idempotent, then `b * a` is
also quasi-idempotent. -/
theorem IsReversible.isQuasiIdempotentElem_mul_comm {R : Type*} [Ring R] [Ring.IsReversible R]
    {a b : R} (hab : Ring.IsQuasiIdempotentElem (a * b)) :
    Ring.IsQuasiIdempotentElem (b * a) := by
  obtain ⟨k, hk, hkc, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp hab
  have hzero : a * (b * (a * b - k)) = 0 := by
    calc
      a * (b * (a * b - k)) = (a * b) ^ 2 - (a * b) * k := by
        rw [← mul_assoc, mul_sub, sq]
      _ = k * (a * b) - k * (a * b) := by
        rw [hsq, Subring.mem_center_iff.mp hkc (a * b)]
      _ = 0 := sub_self _
  have hcomm : (b * (a * b - k)) * a = 0 := Ring.IsReversible.mul_zero_comm hzero
  have hba : (b * a) ^ 2 - k * (b * a) = 0 := by
    calc
      (b * a) ^ 2 - k * (b * a) = (b * (a * b)) * a - (k * b) * a := by
        rw [sq]; simp only [mul_assoc]
      _ = (b * (a * b) - b * k) * a := by
        rw [← Subring.mem_center_iff.mp hkc b, sub_mul]
      _ = (b * (a * b - k)) * a := by rw [← mul_sub]
      _ = 0 := hcomm
  exact Ring.IsQuasiIdempotentElem.of_sq_eq hk hkc (sub_eq_zero.mp hba)

/-- A unital associative ring `R` is reversible if and only if for all `a, b : R`, `a * b` being
quasi-idempotent implies `b * a` is quasi-idempotent. -/
theorem isReversible_iff_isQuasiIdempotentElem_mul_comm {R : Type*} [Ring R] :
    Ring.IsReversible R ↔
      ∀ a b : R, Ring.IsQuasiIdempotentElem (a * b) → Ring.IsQuasiIdempotentElem (b * a) := by
  refine ⟨fun h a b hab ↦ @IsReversible.isQuasiIdempotentElem_mul_comm R _ h a b hab, ?_⟩
  intro h
  rw [Ring.isReversible_iff]
  intro a b hab
  have hq : Ring.IsQuasiIdempotentElem (b * a) :=
    h a b (hab ▸ Ring.IsQuasiIdempotentElem.zero)
  obtain ⟨k, hk, -, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp hq
  have hkba : k * (b * a) = 0 := by
    calc
      k * (b * a) = (b * a) ^ 2 := hsq.symm
      _ = b * ((a * b) * a) := by rw [sq]; simp only [mul_assoc]
      _ = 0 := by rw [hab, zero_mul, mul_zero]
  calc
    b * a = (↑hk.unit⁻¹ * k) * (b * a) := by rw [hk.val_inv_mul, one_mul]
    _ = ↑hk.unit⁻¹ * (k * (b * a)) := by rw [mul_assoc]
    _ = 0 := by rw [hkba, mul_zero]

/-! ### 2. i-Reversible Rings and Quasi-Idempotent Characterization -/

/-- A magma with zero `R` is *i-reversible* (Khurana–Khurana; also called *quasi-reversible*
by Jung et al.) if whenever `a * b` is a nonzero idempotent element of `R`, `b * a` is also
an idempotent element of `R`. -/
class IsIReversible (R : Type*) [Mul R] [Zero R] : Prop where
  /-- Reversibility of nonzero idempotent products. -/
  isIdempotentElem_mul_comm_of_ne_zero :
    ∀ ⦃a b : R⦄, IsIdempotentElem (a * b) → a * b ≠ 0 → IsIdempotentElem (b * a)

/-- Characterization of `Ring.IsIReversible R`: whenever `a * b` is a nonzero idempotent element
of `R`, `b * a` is also idempotent. -/
@[grind =]
theorem isIReversible_iff {R : Type*} [Mul R] [Zero R] :
    Ring.IsIReversible R ↔
      ∀ ⦃a b : R⦄, IsIdempotentElem (a * b) → a * b ≠ 0 → IsIdempotentElem (b * a) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every reversible unital associative ring is i-reversible. -/
theorem isIReversible_of_isReversible (R : Type*) [Ring R] [Ring.IsReversible R] :
    Ring.IsIReversible R :=
  ⟨fun {_ _} hab _ ↦ IsReversible.isIdempotentElem_mul_comm hab⟩

/-- Every reversible unital associative ring is i-reversible. -/
instance IsReversible.toIsIReversible {R : Type*} [Ring R] [Ring.IsReversible R] :
    Ring.IsIReversible R :=
  isIReversible_of_isReversible R

/-- The multiplicative opposite `Rᵐᵒᵖ` of an i-reversible magma with zero `R` is i-reversible. -/
instance instIsIReversibleMulOpposite {R : Type*} [Mul R] [Zero R] [Ring.IsIReversible R] :
    Ring.IsIReversible Rᵐᵒᵖ := by
  refine ⟨fun {A B} hAB hne ↦ ?_⟩
  have hidem : IsIdempotentElem (MulOpposite.unop B * MulOpposite.unop A) := by
    rw [IsIdempotentElem]
    apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using hAB.eq
  have hne' : MulOpposite.unop B * MulOpposite.unop A ≠ 0 := by
    intro h0
    apply hne
    rw [← MulOpposite.op_unop A, ← MulOpposite.op_unop B, ← MulOpposite.op_mul, h0,
      MulOpposite.op_zero]
  have hrev := IsIReversible.isIdempotentElem_mul_comm_of_ne_zero hidem hne'
  rw [IsIdempotentElem]
  rw [← MulOpposite.op_unop A, ← MulOpposite.op_unop B, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul, hrev.eq]

/-- In an i-reversible unital associative ring `R`, if `a * b` is a nonzero quasi-idempotent
element, then `b * a` is also quasi-idempotent. -/
theorem IsIReversible.isQuasiIdempotentElem_mul_comm_of_ne_zero {R : Type*} [Ring R]
    [Ring.IsIReversible R] {a b : R} (hab : IsQuasiIdempotentElem (a * b)) (hne : a * b ≠ 0) :
    IsQuasiIdempotentElem (b * a) := by
  obtain ⟨u, huc, -, -, hidem, hzero_iff⟩ := hab.exists_unit_isIdempotentElem_mul
  have hidem_ba : IsIdempotentElem (b * ((↑u⁻¹ : R) * a)) :=
    IsIReversible.isIdempotentElem_mul_comm_of_ne_zero hidem (mt hzero_iff.mp hne)
  exact (isQuasiIdempotentElem_mul_of_isIdempotentElem_inv_mul huc hidem_ba).2

/-- A unital associative ring `R` is i-reversible if and only if whenever `a * b` is a nonzero
quasi-idempotent element of `R`, `b * a` is also quasi-idempotent. -/
theorem isIReversible_iff_isQuasiIdempotentElem_mul_comm {R : Type*} [Ring R] :
    Ring.IsIReversible R ↔
      ∀ a b : R, Ring.IsQuasiIdempotentElem (a * b) → a * b ≠ 0 →
        Ring.IsQuasiIdempotentElem (b * a) := by
  refine ⟨fun h a b hab hne ↦
    @IsIReversible.isQuasiIdempotentElem_mul_comm_of_ne_zero R _ h a b hab hne, ?_⟩
  intro h
  rw [Ring.isIReversible_iff]
  intro a b hab hne
  have hq : Ring.IsQuasiIdempotentElem (b * a) := h a b hab.isQuasiIdempotentElem hne
  obtain ⟨k, hk, -, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp hq
  have hcube₁ : (b * a) ^ 3 = k * (b * a) := by
    calc
      (b * a) ^ 3 = (b * a) * ((b * a) * (b * a)) := pow_three (b * a)
      _ = b * (((a * b) * (a * b)) * a) := by simp only [mul_assoc]
      _ = b * ((a * b) * a) := by rw [hab.eq]
      _ = (b * a) ^ 2 := by rw [sq]; simp only [mul_assoc]
      _ = k * (b * a) := hsq
  have hcube₂ : (b * a) ^ 3 = k * (k * (b * a)) := by
    calc
      (b * a) ^ 3 = (b * a) ^ 2 * (b * a) := pow_succ (b * a) 2
      _ = (k * (b * a)) * (b * a) := by rw [hsq]
      _ = k * (b * a) ^ 2 := by rw [mul_assoc, sq]
      _ = k * (k * (b * a)) := by rw [hsq]
  have hk_eq : k * (k * (b * a)) = k * (b * a) := hcube₂.symm.trans hcube₁
  have hkba : k * (b * a) = b * a := by
    calc
      k * (b * a) = (↑hk.unit⁻¹ * k) * (k * (b * a)) := by rw [hk.val_inv_mul, one_mul]
      _ = ↑hk.unit⁻¹ * (k * (k * (b * a))) := by rw [mul_assoc]
      _ = ↑hk.unit⁻¹ * (k * (b * a)) := by rw [hk_eq]
      _ = b * a := by rw [← mul_assoc, hk.val_inv_mul, one_mul]
  rw [IsIdempotentElem, ← sq, hsq, hkba]

end Ring

section EquivAndOpposite

private theorem isIReversible_of_ringEquiv {R S : Type*} [Mul R] [AddZeroClass R]
    [Mul S] [AddZeroClass S] (e : R ≃+* S) (hS : Ring.IsIReversible S) :
    Ring.IsIReversible R := by
  refine ⟨fun {a b} hab hne ↦ ?_⟩
  have hidemS : IsIdempotentElem (e a * e b) := by
    rw [IsIdempotentElem, ← map_mul, ← map_mul, hab.eq]
  have hneS : e a * e b ≠ 0 := by
    rw [← map_mul]
    exact fun h0 ↦ hne ((map_eq_zero_iff e e.injective).mp h0)
  have hbaS := hS.isIdempotentElem_mul_comm_of_ne_zero hidemS hneS
  rw [IsIdempotentElem]
  apply e.injective
  simpa only [map_mul] using hbaS.eq

/-- Ring equivalences preserve and reflect `Ring.IsIReversible`. -/
theorem RingEquiv.isIReversible_iff {R S : Type*} [Mul R] [AddZeroClass R]
    [Mul S] [AddZeroClass S] (e : R ≃+* S) :
    Ring.IsIReversible R ↔ Ring.IsIReversible S :=
  ⟨isIReversible_of_ringEquiv e.symm, isIReversible_of_ringEquiv e⟩

/-- A magma with zero `R` has an i-reversible opposite `Rᵐᵒᵖ` if and only if `R` is i-reversible. -/
@[simp]
theorem MulOpposite.isIReversible_iff {R : Type*} [Mul R] [Zero R] :
    Ring.IsIReversible Rᵐᵒᵖ ↔ Ring.IsIReversible R := by
  refine ⟨fun h ↦ ⟨fun {a b} hab hne ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hidemOp : IsIdempotentElem (MulOpposite.op b * MulOpposite.op a) := by
    rw [IsIdempotentElem, ← MulOpposite.op_mul, ← MulOpposite.op_mul, hab.eq]
  have hneOp : MulOpposite.op b * MulOpposite.op a ≠ 0 := by
    rw [← MulOpposite.op_mul]
    exact fun h0 ↦ hne (MulOpposite.op_injective (h0.trans MulOpposite.op_zero.symm))
  have hrev := h.isIdempotentElem_mul_comm_of_ne_zero hidemOp hneOp
  rw [IsIdempotentElem]
  apply MulOpposite.op_injective
  simpa only [MulOpposite.op_mul] using hrev.eq

end EquivAndOpposite

/-! ### 3. Concrete Non-Commutative Intended-Domain & Strict-Separation Witnesses -/

/-- The integer quaternion ring `Quaternion ℤ` is reversible because `Quaternion ℤ` has no
nonzero zero divisors. -/
instance Quaternion.instIsReversibleInt : Ring.IsReversible (Quaternion ℤ) :=
  ⟨fun {_ _} hab ↦
    (eq_zero_or_eq_zero_of_mul_eq_zero hab).elim
      (fun ha ↦ by rw [ha, mul_zero])
      (fun hb ↦ by rw [hb, zero_mul])⟩

/-- The integer quaternion ring `Quaternion ℤ` is reversible and non-commutative. -/
theorem Quaternion.isReversible_and_not_comm_int :
    Ring.IsReversible (Quaternion ℤ) ∧ ∃ x y : Quaternion ℤ, x * y ≠ y * x := by
  refine ⟨Quaternion.instIsReversibleInt, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩
  intro hcomm
  have himK :
      (((⟨0, 1, 0, 0⟩ : Quaternion ℤ) * ⟨0, 0, 1, 0⟩).imK) =
        (((⟨0, 0, 1, 0⟩ : Quaternion ℤ) * ⟨0, 1, 0, 0⟩).imK) :=
    congrArg QuaternionAlgebra.imK hcomm
  norm_num at himK

namespace Matrix

/-- The subring of `3 × 3` integer upper-triangular matrices with constant main diagonal. -/
def constDiagUpperTri3Int : Subring (Matrix (Fin 3) (Fin 3) ℤ) where
  carrier := {M | (∀ i j : Fin 3, j < i → M i j = 0) ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, rfl, rfl⟩
  one_mem' := ⟨fun _ _ hji ↦ Matrix.one_apply_ne hji.ne', rfl, rfl⟩
  add_mem' {A B} hA hB :=
    ⟨fun i j hji ↦ by simp [hA.1 i j hji, hB.1 i j hji],
      by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩
  neg_mem' {A} hA :=
    ⟨fun i j hji ↦ by simp [hA.1 i j hji], by simp [hA.2.1], by simp [hA.2.2]⟩
  mul_mem' {A B} hA hB := by
    have hAut : A.IsUpperTriangular := fun i j hji ↦ hA.1 i j hji
    have hBut : B.IsUpperTriangular := fun i j hji ↦ hB.1 i j hji
    refine ⟨fun i j hji ↦ (hAut.mul hBut) hji, ?_, ?_⟩
    · rw [mul_apply_diag_of_isUpperTriangular hAut hBut,
        mul_apply_diag_of_isUpperTriangular hAut hBut, hA.2.1, hB.2.1]
    · rw [mul_apply_diag_of_isUpperTriangular hAut hBut,
        mul_apply_diag_of_isUpperTriangular hAut hBut, hA.2.2, hB.2.2]

/-- Definitional carrier equality for `Matrix.constDiagUpperTri3Int`. -/
theorem constDiagUpperTri3Int_def :
    (constDiagUpperTri3Int : Set (Matrix (Fin 3) (Fin 3) ℤ)) =
      {M | (∀ i j : Fin 3, j < i → M i j = 0) ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0} :=
  rfl

/-- Membership characterization for `Matrix.constDiagUpperTri3Int`. -/
@[simp, grind =]
theorem mem_constDiagUpperTri3Int_iff {M : Matrix (Fin 3) (Fin 3) ℤ} :
    M ∈ constDiagUpperTri3Int ↔
      (∀ i j : Fin 3, j < i → M i j = 0) ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0 :=
  Iff.rfl

private theorem eq_zero_of_isIdempotentElem_constDiagUpperTri3Int
    {M : constDiagUpperTri3Int} (hM : IsIdempotentElem M) (hd0 : M.1 0 0 = 0) :
    M = 0 := by
  obtain ⟨hlow, hd1, hd2⟩ := M.2
  have hstrict : M.1.IsStrictlyUpperTriangular := by
    rw [isStrictlyUpperTriangular_iff_le]
    intro i j hji
    rcases lt_or_eq_of_le hji with hlt | rfl
    · exact hlow i j hlt
    · fin_cases j <;> simp [hd0, hd1, hd2]
  have hpow0 : M.1 ^ 3 = 0 := by
    simpa [Fintype.card_fin] using hstrict.pow_card_eq_zero
  have hcube : M * (M * M) = M := by rw [hM.eq, hM.eq]
  apply Subtype.ext
  calc
    M.1 = M.1 * (M.1 * M.1) := (congrArg Subtype.val hcube).symm
    _ = M.1 ^ 3 := (pow_three M.1).symm
    _ = 0 := hpow0

private theorem eq_zero_or_eq_one_of_isIdempotentElem_constDiagUpperTri3Int
    {M : constDiagUpperTri3Int} (hM : IsIdempotentElem M) :
    M = 0 ∨ M = 1 := by
  have hAut : M.1.IsUpperTriangular := fun i j hji ↦ M.2.1 i j hji
  have hdiag_sq : M.1 0 0 * M.1 0 0 = M.1 0 0 := by
    have h00 : (M.1 * M.1) 0 0 = M.1 0 0 :=
      congrFun (congrFun (congrArg Subtype.val hM.eq) 0) 0
    rwa [mul_apply_diag_of_isUpperTriangular hAut hAut] at h00
  have hmul : M.1 0 0 * (M.1 0 0 - 1) = 0 := by
    rw [mul_sub, mul_one, hdiag_sq, sub_self]
  rcases mul_eq_zero.mp hmul with hd0 | hd1
  · exact Or.inl (eq_zero_of_isIdempotentElem_constDiagUpperTri3Int hM hd0)
  · right
    have hidem_sub : IsIdempotentElem (1 - M) := by
      rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hM.eq,
        sub_self, sub_zero]
    have hd_sub : (1 - M).1 0 0 = 0 := by
      change 1 - M.1 0 0 = 0
      rw [sub_eq_zero.mp hd1, sub_self]
    have hsub0 : 1 - M = 0 :=
      eq_zero_of_isIdempotentElem_constDiagUpperTri3Int hidem_sub hd_sub
    exact (sub_eq_zero.mp hsub0).symm

/-- The `3 × 3` constant-diagonal upper-triangular integer matrix subring
`Matrix.constDiagUpperTri3Int` is i-reversible. -/
instance instIsIReversibleConstDiagUpperTri3Int :
    Ring.IsIReversible constDiagUpperTri3Int := by
  refine ⟨fun {A B} hAB hne ↦ ?_⟩
  rcases eq_zero_or_eq_one_of_isIdempotentElem_constDiagUpperTri3Int hAB with h0 | h1
  · exact absurd h0 hne
  · have h1_mat : A.1 * B.1 = 1 := congrArg Subtype.val h1
    have hBA : B * A = 1 := Subtype.ext (mul_eq_one_comm.mp h1_mat)
    rw [hBA]
    exact IsIdempotentElem.one

private theorem single_mem_constDiagUpperTri3Int {i j : Fin 3} (hij : i < j) :
    Matrix.single i j (1 : ℤ) ∈ constDiagUpperTri3Int := by
  rw [mem_constDiagUpperTri3Int_iff]
  have hdiag (k : Fin 3) : Matrix.single i j (1 : ℤ) k k = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨hik, hjk⟩
    exact hij.ne (hik.trans hjk.symm)
  refine ⟨fun r s hsr ↦ ?_, by rw [hdiag 1, hdiag 0], by rw [hdiag 2, hdiag 0]⟩
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact hij.not_gt hsr

/-- The `3 × 3` constant-diagonal upper-triangular integer matrix subring
`Matrix.constDiagUpperTri3Int` is not reversible, witnessed by `E₁₂ * E₀₁ = 0` and
`E₀₁ * E₁₂ = E₀₂ ≠ 0`. -/
theorem not_isReversible_constDiagUpperTri3Int :
    ¬ Ring.IsReversible constDiagUpperTri3Int := by
  intro hrev
  let E₀₁ : constDiagUpperTri3Int :=
    ⟨Matrix.single 0 1 1, single_mem_constDiagUpperTri3Int (by decide : (0 : Fin 3) < 1)⟩
  let E₁₂ : constDiagUpperTri3Int :=
    ⟨Matrix.single 1 2 1, single_mem_constDiagUpperTri3Int (by decide : (1 : Fin 3) < 2)⟩
  have h12_01 : E₁₂ * E₀₁ = 0 := by
    apply Subtype.ext
    change Matrix.single (1 : Fin 3) 2 (1 : ℤ) * Matrix.single 0 1 1 = 0
    rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h01_12 : E₀₁ * E₁₂ =
      ⟨Matrix.single 0 2 1, single_mem_constDiagUpperTri3Int (by decide : (0 : Fin 3) < 2)⟩ := by
    apply Subtype.ext
    change Matrix.single (0 : Fin 3) 1 (1 : ℤ) * Matrix.single 1 2 1 = Matrix.single 0 2 1
    rw [Matrix.single_mul_single_same, one_mul]
  have hcomm := hrev.mul_zero_comm h12_01
  rw [h01_12] at hcomm
  have h02 : (Matrix.single (0 : Fin 3) 2 (1 : ℤ)) 0 2 = (0 : Matrix (Fin 3) (Fin 3) ℤ) 0 2 :=
    congrFun (congrFun (congrArg Subtype.val hcomm) 0) 2
  simp at h02

/-- Strict separation between i-reversible and reversible rings: `Matrix.constDiagUpperTri3Int`
is i-reversible and not reversible. -/
theorem isIReversible_and_not_isReversible_constDiagUpperTri3Int :
    Ring.IsIReversible constDiagUpperTri3Int ∧ ¬ Ring.IsReversible constDiagUpperTri3Int :=
  ⟨instIsIReversibleConstDiagUpperTri3Int, not_isReversible_constDiagUpperTri3Int⟩

/-- The full `3 × 3` integer matrix ring `Matrix (Fin 3) (Fin 3) ℤ` is not i-reversible,
witnessed by `A = E₀₀ + E₁₂` and `B = E₀₀ + E₁₁`, where `A * B = E₀₀` is a nonzero idempotent
while `B * A = E₀₀ + E₁₂` is not idempotent. -/
theorem not_isIReversible_fin_three_int :
    ¬ Ring.IsIReversible (Matrix (Fin 3) (Fin 3) ℤ) := by
  intro hIRev
  let E₀₀ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single 0 0 1
  let E₁₁ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single 1 1 1
  let E₁₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.single 1 2 1
  let A : Matrix (Fin 3) (Fin 3) ℤ := E₀₀ + E₁₂
  let B : Matrix (Fin 3) (Fin 3) ℤ := E₀₀ + E₁₁
  have h00_00 : E₀₀ * E₀₀ = E₀₀ := by
    dsimp only [E₀₀]; rw [Matrix.single_mul_single_same, one_mul]
  have h00_11 : E₀₀ * E₁₁ = 0 := by
    dsimp only [E₀₀, E₁₁]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h00_12 : E₀₀ * E₁₂ = 0 := by
    dsimp only [E₀₀, E₁₂]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h11_00 : E₁₁ * E₀₀ = 0 := by
    dsimp only [E₁₁, E₀₀]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h11_12 : E₁₁ * E₁₂ = E₁₂ := by
    dsimp only [E₁₁, E₁₂]; rw [Matrix.single_mul_single_same, one_mul]
  have h12_00 : E₁₂ * E₀₀ = 0 := by
    dsimp only [E₁₂, E₀₀]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h12_11 : E₁₂ * E₁₁ = 0 := by
    dsimp only [E₁₂, E₁₁]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have h12_12 : E₁₂ * E₁₂ = 0 := by
    dsimp only [E₁₂]; rw [Matrix.single_mul_single_of_ne (h := by decide)]
  have hAB : A * B = E₀₀ := by
    dsimp only [A, B]
    rw [add_mul, mul_add, mul_add, h00_00, h00_11, h12_00, h12_11, add_zero, add_zero, add_zero]
  have hidemAB : IsIdempotentElem (A * B) := by
    rw [IsIdempotentElem, hAB, h00_00]
  have hneAB : A * B ≠ 0 := by
    rw [hAB]
    intro h0
    have h00_entry : E₀₀ 0 0 = (0 : Matrix (Fin 3) (Fin 3) ℤ) 0 0 :=
      congrFun (congrFun h0 0) 0
    simp [E₀₀] at h00_entry
  have hidemBA : IsIdempotentElem (B * A) :=
    hIRev.isIdempotentElem_mul_comm_of_ne_zero hidemAB hneAB
  have hBA : B * A = E₀₀ + E₁₂ := by
    dsimp only [A, B]
    rw [add_mul, mul_add, mul_add, h00_00, h00_12, h11_00, h11_12, add_zero, zero_add]
  have hBAsq : (B * A) * (B * A) = E₀₀ := by
    rw [hBA, add_mul, mul_add, mul_add, h00_00, h00_12, h12_00, h12_12, add_zero, add_zero,
      add_zero]
  have heq : E₀₀ = E₀₀ + E₁₂ := hBAsq.symm.trans (hidemBA.eq.trans hBA)
  have h12_entry : E₀₀ 1 2 = (E₀₀ + E₁₂) 1 2 := congrFun (congrFun heq 1) 2
  simp [E₀₀, E₁₂] at h12_entry

end Matrix

end
