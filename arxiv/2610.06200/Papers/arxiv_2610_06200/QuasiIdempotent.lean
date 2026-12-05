module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, "On Reversible Rings,
Their Generalization and Quasi-Idempotent Elements", arXiv:2610.06200 (v1),
https://arxiv.org/abs/2610.06200. Original paper copyright (c) 2026 Vivek Bhabani Lama, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.Quaternion

/-!
# Quasi-Idempotent Elements in Associative Rings

This module formalizes quasi-idempotent elements in unital associative rings (not assumed
commutative) following Section 2 of Vivek Bhabani Lama, *On Reversible Rings, Their Generalization
and Quasi-Idempotent Elements* (`arXiv:2610.06200v1`), together with central-unit normalization
helpers, structural preservation under ring isomorphisms, opposite rings, and binary products, and
concrete intended-domain witnesses in `Quaternion ℤ × Quaternion ℤ` and `ℤ`.

## Main declarations

* `Units.coe_inv_mem_center`, `Units.coe_inv_mem_center_iff`, `IsUnit.inv_mem_center`,
  `Subring.isUnit_and_mem_center_iff`: closure of `Subring.center R` under unit inversion and
  identification of central units of `R` with `(Subring.center R)ˣ`.
* `Ring.IsQuasiIdempotentElem`, `Ring.isQuasiIdempotentElem_def`, `Ring.isQuasiIdempotentElem_iff`,
  `Ring.isQuasiIdempotentElem_iff_mul_self`, `Ring.isQuasiIdempotentElem_iff_units`,
  `Ring.isQuasiIdempotentElem_iff_centerUnits`, `Ring.IsQuasiIdempotentElem.of_sq_eq`:
  quasi-idempotent elements `e ^ 2 = k * e` with `k` a central unit of `R`, and equivalent
  characterizations.
* `Ring.IsQuasiIdempotentElem.exists_unit_isIdempotentElem`,
  `Ring.IsQuasiIdempotentElem.exists_unit_isIdempotentElem_mul`,
  `Ring.isQuasiIdempotentElem_mul_of_isIdempotentElem_inv_mul`: central-unit rescaling between
  quasi-idempotent elements (and products `a * b`, `b * a`) and genuine idempotent elements.
* `RingEquiv.isQuasiIdempotentElem_map_iff`, `MulOpposite.isQuasiIdempotentElem_op_iff`,
  `Prod.isQuasiIdempotentElem_iff`: invariance under ring equivalences, passage to `Rᵐᵒᵖ`, and
  product decomposition on `R × S`.
* `IsIdempotentElem.isQuasiIdempotentElem`, `Ring.IsQuasiIdempotentElem.zero`,
  `Ring.IsQuasiIdempotentElem.one`, `IsUnit.isQuasiIdempotentElem_of_mem_center`: idempotents
  (including `0` and `1`) and central units are quasi-idempotent.
* `IsIdempotentElem.isQuasiIdempotentElem_mul_of_mem_center`,
  `IsIdempotentElem.not_isIdempotentElem_mul_of_ne`,
  `IsIdempotentElem.isQuasiIdempotentElem_and_not_isIdempotentElem_mul`: for an idempotent `e` and
  central unit `k` with `e ≠ k * e`, `e * k` is quasi-idempotent and not idempotent.
* `Quaternion.isQuasiIdempotentElem_prod_neg_one_zero`, `Int.not_isQuasiIdempotentElem_two`:
  non-commutative separation witness `(-1, 0) : Quaternion ℤ × Quaternion ℤ` (quasi-idempotent,
  non-idempotent, non-unit, nonzero) and negative witness `(2 : ℤ)`.

## Source correspondence

* `main.tex` (`arXiv:2610.06200v1`, Section 2, ):
  * Definition 2.1 (, lines 280–283) —
    `Ring.IsQuasiIdempotentElem`, `Ring.isQuasiIdempotentElem_def`,
    `Ring.isQuasiIdempotentElem_iff`, `Ring.isQuasiIdempotentElem_iff_mul_self`,
    `Ring.isQuasiIdempotentElem_iff_units`, `Ring.isQuasiIdempotentElem_iff_centerUnits`.
  * Remark 2.2 (, lines 284–286) —
    `IsIdempotentElem.isQuasiIdempotentElem`, `Ring.IsQuasiIdempotentElem.zero`,
    `Ring.IsQuasiIdempotentElem.one`, `IsUnit.isQuasiIdempotentElem_of_mem_center`.
  * Example 2.3 (lines 291–293) —
    `IsIdempotentElem.isQuasiIdempotentElem_mul_of_mem_center`,
    `IsIdempotentElem.not_isIdempotentElem_mul_of_ne`,
    `IsIdempotentElem.isQuasiIdempotentElem_and_not_isIdempotentElem_mul`, instantiated on
    `Quaternion ℤ × Quaternion ℤ` by `Quaternion.isQuasiIdempotentElem_prod_neg_one_zero`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### 1. Central Unit Helpers -/

section CentralUnits

variable {R : Type*} [Ring R]

/-- If the underlying ring element of a unit `u : Rˣ` belongs to `Subring.center R`, then the
underlying ring element of its inverse `u⁻¹` also belongs to `Subring.center R`. -/
theorem Units.coe_inv_mem_center {u : Rˣ} (hu : (u : R) ∈ Subring.center R) :
    (↑u⁻¹ : R) ∈ Subring.center R :=
  Set.units_inv_mem_center hu

/-- For a unit `u : Rˣ`, `(↑u⁻¹ : R)` belongs to `Subring.center R` if and only if `(u : R)`
belongs to `Subring.center R`. -/
@[simp]
theorem Units.coe_inv_mem_center_iff {u : Rˣ} :
    (↑u⁻¹ : R) ∈ Subring.center R ↔ (u : R) ∈ Subring.center R :=
  ⟨fun h ↦ by simpa using Units.coe_inv_mem_center h, Units.coe_inv_mem_center⟩

/-- If `k : R` is a central unit (`hu : IsUnit k` and `hk : k ∈ Subring.center R`), then the
inverse `(↑hu.unit⁻¹ : R)` also belongs to `Subring.center R`. -/
theorem IsUnit.inv_mem_center {k : R} (hu : IsUnit k) (hk : k ∈ Subring.center R) :
    (↑hu.unit⁻¹ : R) ∈ Subring.center R :=
  Units.coe_inv_mem_center (by simpa only [IsUnit.unit_spec] using hk)

/-- An element `k` of a unital associative ring `R` is a central unit (`IsUnit k` and
`k ∈ Subring.center R`) if and only if `k` is the underlying element in `R` of a unit of the
center subring `(Subring.center R)ˣ`. -/
theorem Subring.isUnit_and_mem_center_iff {k : R} :
    IsUnit k ∧ k ∈ Subring.center R ↔
      ∃ u : (Subring.center R)ˣ, ((u : Subring.center R) : R) = k := by
  refine ⟨fun ⟨hu, hk⟩ ↦ ?_, fun ⟨u, hku⟩ ↦ ?_⟩
  · exact ⟨{ val := ⟨k, hk⟩
             inv := ⟨↑hu.unit⁻¹, hu.inv_mem_center hk⟩
             val_inv := Subtype.ext hu.mul_val_inv
             inv_val := Subtype.ext hu.val_inv_mul }, rfl⟩
  · subst hku
    exact ⟨u.isUnit.map (Subring.center R).subtype, (u : Subring.center R).2⟩

end CentralUnits

/-! ### 2. Quasi-Idempotent Elements and Rescaling API -/

namespace Ring

section Basic

variable {R : Type*} [Ring R]

/-- An element `e` of a unital associative ring `R` is *quasi-idempotent* if `e ^ 2 = k * e`
for some central unit `k` of `R` (`IsUnit k` and `k ∈ Subring.center R`). -/
def IsQuasiIdempotentElem (e : R) : Prop :=
  ∃ k : R, IsUnit k ∧ k ∈ Subring.center R ∧ e ^ 2 = k * e

/-- Definitional equality for `Ring.IsQuasiIdempotentElem`. -/
theorem isQuasiIdempotentElem_def (e : R) :
    IsQuasiIdempotentElem e = (∃ k : R, IsUnit k ∧ k ∈ Subring.center R ∧ e ^ 2 = k * e) :=
  rfl

/-- Unfolding characterization of `Ring.IsQuasiIdempotentElem`. -/
@[grind =]
theorem isQuasiIdempotentElem_iff {e : R} :
    IsQuasiIdempotentElem e ↔ ∃ k : R, IsUnit k ∧ k ∈ Subring.center R ∧ e ^ 2 = k * e :=
  Iff.rfl

/-- Multiplicative characterization of `Ring.IsQuasiIdempotentElem` using `e * e = k * e`. -/
theorem isQuasiIdempotentElem_iff_mul_self {e : R} :
    IsQuasiIdempotentElem e ↔ ∃ k : R, IsUnit k ∧ k ∈ Subring.center R ∧ e * e = k * e := by
  simp only [isQuasiIdempotentElem_iff, sq]

/-- Characterization of `Ring.IsQuasiIdempotentElem` quantifying over units `u : Rˣ` whose
underlying element lies in `Subring.center R`. -/
theorem isQuasiIdempotentElem_iff_units {e : R} :
    IsQuasiIdempotentElem e ↔ ∃ u : Rˣ, (u : R) ∈ Subring.center R ∧ e ^ 2 = (u : R) * e := by
  rw [isQuasiIdempotentElem_iff]
  refine ⟨fun ⟨k, hk, hkc, he⟩ ↦ ⟨hk.unit, ?_, ?_⟩, fun ⟨u, huc, he⟩ ↦ ⟨u, u.isUnit, huc, he⟩⟩
  · simpa only [IsUnit.unit_spec] using hkc
  · simpa only [IsUnit.unit_spec] using he

/-- Characterization of `Ring.IsQuasiIdempotentElem` quantifying over units
`u : (Subring.center R)ˣ` of the center subring. -/
theorem isQuasiIdempotentElem_iff_centerUnits {e : R} :
    IsQuasiIdempotentElem e ↔
      ∃ u : (Subring.center R)ˣ, e ^ 2 = ((u : Subring.center R) : R) * e := by
  rw [isQuasiIdempotentElem_iff]
  refine ⟨fun ⟨k, hk, hkc, he⟩ ↦ ?_, fun ⟨u, he⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Subring.isUnit_and_mem_center_iff.mp ⟨hk, hkc⟩
    exact ⟨u, he⟩
  · obtain ⟨hk, hkc⟩ := Subring.isUnit_and_mem_center_iff.mpr ⟨u, rfl⟩
    exact ⟨((u : Subring.center R) : R), hk, hkc, he⟩

/-- Constructs `Ring.IsQuasiIdempotentElem e` from a central unit `k` satisfying `e ^ 2 = k * e`. -/
theorem IsQuasiIdempotentElem.of_sq_eq {e k : R} (hk : IsUnit k) (hkc : k ∈ Subring.center R)
    (he : e ^ 2 = k * e) : IsQuasiIdempotentElem e :=
  ⟨k, hk, hkc, he⟩

/-- Every quasi-idempotent element `e` admits a central unit `u : Rˣ` (whose inverse also lies in
`Subring.center R`) such that `e ^ 2 = (u : R) * e` and `(↑u⁻¹ : R) * e` is idempotent. -/
theorem IsQuasiIdempotentElem.exists_unit_isIdempotentElem {e : R}
    (he : IsQuasiIdempotentElem e) :
    ∃ u : Rˣ, (u : R) ∈ Subring.center R ∧ (↑u⁻¹ : R) ∈ Subring.center R ∧
      e ^ 2 = (u : R) * e ∧ IsIdempotentElem ((↑u⁻¹ : R) * e) := by
  obtain ⟨u, huc, hsq⟩ := isQuasiIdempotentElem_iff_units.mp he
  have hinv : (↑u⁻¹ : R) ∈ Subring.center R := Units.coe_inv_mem_center huc
  refine ⟨u, huc, hinv, hsq, ?_⟩
  rw [IsIdempotentElem]
  have hcomm : e * (↑u⁻¹ : R) = (↑u⁻¹ : R) * e := Subring.mem_center_iff.mp hinv e
  calc
    ((↑u⁻¹ : R) * e) * ((↑u⁻¹ : R) * e) = (↑u⁻¹ : R) * ((e * (↑u⁻¹ : R)) * e) := by
      rw [mul_assoc, mul_assoc]
    _ = (↑u⁻¹ : R) * ((↑u⁻¹ : R) * (e ^ 2)) := by
      rw [hcomm, mul_assoc, sq]
    _ = (↑u⁻¹ : R) * (((↑u⁻¹ : R) * (u : R)) * e) := by
      rw [hsq, mul_assoc]
    _ = (↑u⁻¹ : R) * e := by
      rw [Units.inv_mul, one_mul]

/-- If a product `a * b` is quasi-idempotent, there exists a central unit `u : Rˣ` (with central
inverse) such that `(a * b) ^ 2 = (u : R) * (a * b)`, `((↑u⁻¹ : R) * a) * b` is idempotent, and
`((↑u⁻¹ : R) * a) * b = 0 ↔ a * b = 0`. -/
theorem IsQuasiIdempotentElem.exists_unit_isIdempotentElem_mul {a b : R}
    (hab : IsQuasiIdempotentElem (a * b)) :
    ∃ u : Rˣ, (u : R) ∈ Subring.center R ∧ (↑u⁻¹ : R) ∈ Subring.center R ∧
      (a * b) ^ 2 = (u : R) * (a * b) ∧ IsIdempotentElem (((↑u⁻¹ : R) * a) * b) ∧
      (((↑u⁻¹ : R) * a) * b = 0 ↔ a * b = 0) := by
  obtain ⟨u, huc, hinv, hsq, hidem⟩ := hab.exists_unit_isIdempotentElem
  refine ⟨u, huc, hinv, hsq, by rwa [mul_assoc], ?_⟩
  rw [mul_assoc]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, mul_zero]⟩
  calc
    a * b = ((u : R) * (↑u⁻¹ : R)) * (a * b) := by rw [Units.mul_inv, one_mul]
    _ = (u : R) * ((↑u⁻¹ : R) * (a * b)) := by rw [mul_assoc]
    _ = 0 := by rw [h0, mul_zero]

/-- If `u : Rˣ` lies in `Subring.center R` and `b * ((↑u⁻¹ : R) * a)` is idempotent, then
`(b * a) ^ 2 = (u : R) * (b * a)` and `b * a` is quasi-idempotent. -/
theorem isQuasiIdempotentElem_mul_of_isIdempotentElem_inv_mul {a b : R} {u : Rˣ}
    (hu : (u : R) ∈ Subring.center R) (h : IsIdempotentElem (b * ((↑u⁻¹ : R) * a))) :
    (b * a) ^ 2 = (u : R) * (b * a) ∧ IsQuasiIdempotentElem (b * a) := by
  have hinv : (↑u⁻¹ : R) ∈ Subring.center R := Units.coe_inv_mem_center hu
  have hba_eq : b * ((↑u⁻¹ : R) * a) = (↑u⁻¹ : R) * (b * a) := by
    rw [← mul_assoc, Subring.mem_center_iff.mp hinv b, mul_assoc]
  have hidem : ((↑u⁻¹ : R) * (b * a)) * ((↑u⁻¹ : R) * (b * a)) = (↑u⁻¹ : R) * (b * a) := by
    simpa only [IsIdempotentElem, hba_eq] using h.eq
  have hlhs :
      ((↑u⁻¹ : R) * (b * a)) * ((↑u⁻¹ : R) * (b * a)) =
        (↑u⁻¹ : R) * ((↑u⁻¹ : R) * (b * a) ^ 2) := by
    calc
      ((↑u⁻¹ : R) * (b * a)) * ((↑u⁻¹ : R) * (b * a)) =
          (↑u⁻¹ : R) * (((b * a) * (↑u⁻¹ : R)) * (b * a)) := by
        rw [mul_assoc (↑u⁻¹ : R) (b * a), ← mul_assoc (b * a) (↑u⁻¹ : R) (b * a)]
      _ = (↑u⁻¹ : R) * ((↑u⁻¹ : R) * (b * a) ^ 2) := by
        rw [Subring.mem_center_iff.mp hinv (b * a), mul_assoc, sq]
  have h1 : (↑u⁻¹ : R) * (b * a) ^ 2 = b * a := by
    calc
      (↑u⁻¹ : R) * (b * a) ^ 2 =
          (u : R) * ((↑u⁻¹ : R) * ((↑u⁻¹ : R) * (b * a) ^ 2)) := by
        rw [← mul_assoc (u : R), Units.mul_inv, one_mul]
      _ = (u : R) * ((↑u⁻¹ : R) * (b * a)) := by rw [← hlhs, hidem]
      _ = b * a := by rw [← mul_assoc, Units.mul_inv, one_mul]
  have hsq : (b * a) ^ 2 = (u : R) * (b * a) := by
    calc
      (b * a) ^ 2 = (u : R) * ((↑u⁻¹ : R) * (b * a) ^ 2) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = (u : R) * (b * a) := by rw [h1]
  exact ⟨hsq, IsQuasiIdempotentElem.of_sq_eq u.isUnit hu hsq⟩

end Basic

end Ring

/-! ### 3. Structural Preservation Under Isomorphisms, Opposites, and Products -/

section Preservation

variable {R S : Type*} [Ring R] [Ring S]

private theorem RingEquiv.isQuasiIdempotentElem_map (f : R ≃+* S) {e : R}
    (he : Ring.IsQuasiIdempotentElem e) : Ring.IsQuasiIdempotentElem (f e) := by
  obtain ⟨k, hk, hkc, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp he
  refine Ring.IsQuasiIdempotentElem.of_sq_eq (hk.map f) ?_ ?_
  · rw [Subring.mem_center_iff]
    intro s
    obtain ⟨r, rfl⟩ := f.surjective s
    rw [← map_mul, Subring.mem_center_iff.mp hkc r, map_mul]
  · rw [← map_pow, hsq, map_mul]

/-- Ring isomorphisms preserve and reflect quasi-idempotent elements. -/
@[simp]
theorem RingEquiv.isQuasiIdempotentElem_map_iff (f : R ≃+* S) {e : R} :
    Ring.IsQuasiIdempotentElem (f e) ↔ Ring.IsQuasiIdempotentElem e :=
  ⟨fun h ↦ by simpa using f.symm.isQuasiIdempotentElem_map h, f.isQuasiIdempotentElem_map⟩

/-- Passing to the multiplicative opposite ring `Rᵐᵒᵖ` preserves and reflects quasi-idempotent
elements. -/
@[simp]
theorem MulOpposite.isQuasiIdempotentElem_op_iff {e : R} :
    Ring.IsQuasiIdempotentElem (MulOpposite.op e) ↔ Ring.IsQuasiIdempotentElem e := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨K, ⟨uK, rfl⟩, hKc, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp h
    have hu_unop : IsUnit (MulOpposite.unop (uK : Rᵐᵒᵖ)) :=
      ⟨{ val := MulOpposite.unop (uK : Rᵐᵒᵖ)
         inv := MulOpposite.unop (↑uK⁻¹ : Rᵐᵒᵖ)
         val_inv := by rw [← unop_mul, Units.inv_mul, unop_one]
         inv_val := by rw [← unop_mul, Units.mul_inv, unop_one] }, rfl⟩
    refine Ring.IsQuasiIdempotentElem.of_sq_eq hu_unop ?_ ?_
    · rw [Subring.mem_center_iff]
      intro g
      apply MulOpposite.op_injective
      simpa only [op_mul, op_unop] using (Subring.mem_center_iff.mp hKc (MulOpposite.op g)).symm
    · have hcomm : e * MulOpposite.unop (uK : Rᵐᵒᵖ) = MulOpposite.unop (uK : Rᵐᵒᵖ) * e := by
        apply MulOpposite.op_injective
        simpa only [op_mul, op_unop] using (Subring.mem_center_iff.mp hKc (MulOpposite.op e)).symm
      apply MulOpposite.op_injective
      calc
        MulOpposite.op (e ^ 2) = (MulOpposite.op e) ^ 2 := by rw [sq, op_mul, ← sq]
        _ = (uK : Rᵐᵒᵖ) * MulOpposite.op e := hsq
        _ = MulOpposite.op (e * MulOpposite.unop (uK : Rᵐᵒᵖ)) := by rw [op_mul, op_unop]
        _ = MulOpposite.op (MulOpposite.unop (uK : Rᵐᵒᵖ) * e) := by rw [hcomm]
  · obtain ⟨k, ⟨uk, rfl⟩, hkc, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp h
    have hu_op : IsUnit (MulOpposite.op (uk : R)) :=
      ⟨{ val := MulOpposite.op (uk : R)
         inv := MulOpposite.op (↑uk⁻¹ : R)
         val_inv := by rw [← op_mul, Units.inv_mul, op_one]
         inv_val := by rw [← op_mul, Units.mul_inv, op_one] }, rfl⟩
    refine Ring.IsQuasiIdempotentElem.of_sq_eq hu_op ?_ ?_
    · rw [Subring.mem_center_iff]
      intro g
      obtain ⟨r, rfl⟩ := MulOpposite.op_surjective g
      rw [← op_mul, ← op_mul, Subring.mem_center_iff.mp hkc r]
    · calc
        (MulOpposite.op e) ^ 2 = MulOpposite.op (e ^ 2) := by rw [sq, ← op_mul, ← sq]
        _ = MulOpposite.op ((uk : R) * e) := by rw [hsq]
        _ = MulOpposite.op (e * (uk : R)) := by rw [Subring.mem_center_iff.mp hkc e]
        _ = MulOpposite.op (uk : R) * MulOpposite.op e := by rw [op_mul]

/-- An element `x` of a product ring `R × S` is quasi-idempotent if and only if both components
`x.1` and `x.2` are quasi-idempotent. -/
theorem Prod.isQuasiIdempotentElem_iff {x : R × S} :
    Ring.IsQuasiIdempotentElem x ↔
      Ring.IsQuasiIdempotentElem x.1 ∧ Ring.IsQuasiIdempotentElem x.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨k, hk, hkc, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp h
    obtain ⟨hk1, hk2⟩ := Prod.isUnit_iff.mp hk
    refine ⟨Ring.IsQuasiIdempotentElem.of_sq_eq hk1 ?_ (congrArg Prod.fst hsq),
      Ring.IsQuasiIdempotentElem.of_sq_eq hk2 ?_ (congrArg Prod.snd hsq)⟩
    · rw [Subring.mem_center_iff]
      intro r
      simpa using congrArg Prod.fst (Subring.mem_center_iff.mp hkc (r, 0))
    · rw [Subring.mem_center_iff]
      intro s
      simpa using congrArg Prod.snd (Subring.mem_center_iff.mp hkc (0, s))
  · obtain ⟨k₁, hk₁, hkc₁, hsq₁⟩ := Ring.isQuasiIdempotentElem_iff.mp h1
    obtain ⟨k₂, hk₂, hkc₂, hsq₂⟩ := Ring.isQuasiIdempotentElem_iff.mp h2
    refine Ring.IsQuasiIdempotentElem.of_sq_eq (k := (k₁, k₂))
      (Prod.isUnit_iff.mpr ⟨hk₁, hk₂⟩) ?_ (Prod.ext hsq₁ hsq₂)
    rw [Subring.mem_center_iff]
    intro y
    exact Prod.ext (Subring.mem_center_iff.mp hkc₁ y.1) (Subring.mem_center_iff.mp hkc₂ y.2)

end Preservation

/-! ### 4. Idempotents, Trivial Elements, Central Units, and Scaled Idempotents -/

section IdempotentsAndExamples

variable {R : Type*} [Ring R]

/-- Every idempotent element of a unital associative ring is quasi-idempotent, witnessed by the
central unit `1`. -/
theorem IsIdempotentElem.isQuasiIdempotentElem {e : R} (he : IsIdempotentElem e) :
    Ring.IsQuasiIdempotentElem e :=
  ⟨1, isUnit_one, Subring.one_mem (Subring.center R), by rw [sq, he.eq, one_mul]⟩

/-- Zero is a quasi-idempotent element of any unital associative ring. -/
@[simp]
theorem Ring.IsQuasiIdempotentElem.zero : Ring.IsQuasiIdempotentElem (0 : R) :=
  IsIdempotentElem.zero.isQuasiIdempotentElem

/-- One is a quasi-idempotent element of any unital associative ring. -/
@[simp]
theorem Ring.IsQuasiIdempotentElem.one : Ring.IsQuasiIdempotentElem (1 : R) :=
  IsIdempotentElem.one.isQuasiIdempotentElem

/-- Every central unit of a unital associative ring is quasi-idempotent, witnessed by itself. -/
theorem IsUnit.isQuasiIdempotentElem_of_mem_center {k : R} (hk : IsUnit k)
    (hkc : k ∈ Subring.center R) : Ring.IsQuasiIdempotentElem k :=
  ⟨k, hk, hkc, sq k⟩

/-- If `e` is an idempotent element of `R` and `k` is a central unit of `R`, then `e * k` is
quasi-idempotent. -/
theorem IsIdempotentElem.isQuasiIdempotentElem_mul_of_mem_center {e k : R}
    (he : IsIdempotentElem e) (hk : IsUnit k) (hkc : k ∈ Subring.center R) :
    Ring.IsQuasiIdempotentElem (e * k) := by
  refine Ring.IsQuasiIdempotentElem.of_sq_eq hk hkc ?_
  calc
    (e * k) ^ 2 = (k * e) * (e * k) := by rw [sq, Subring.mem_center_iff.mp hkc e]
    _ = k * ((e * e) * k) := by rw [mul_assoc, ← mul_assoc e e k]
    _ = k * (e * k) := by rw [he.eq]

/-- If `e` is an idempotent element of `R` and `k` is a central unit of `R` with `e ≠ k * e`,
then `e * k` is not idempotent. -/
theorem IsIdempotentElem.not_isIdempotentElem_mul_of_ne {e k : R}
    (he : IsIdempotentElem e) (hk : IsUnit k) (hkc : k ∈ Subring.center R) (hne : e ≠ k * e) :
    ¬ IsIdempotentElem (e * k) := by
  intro hidem
  apply hne
  have hke : (k * e) * k = e * k := by
    calc
      (k * e) * k = k * (e * k) := mul_assoc k e k
      _ = k * ((e * e) * k) := by rw [he.eq]
      _ = (k * e) * (e * k) := by rw [mul_assoc e e k, ← mul_assoc k e (e * k)]
      _ = (e * k) * (e * k) := by rw [Subring.mem_center_iff.mp hkc e]
      _ = e * k := hidem.eq
  calc
    e = e * (k * ↑hk.unit⁻¹) := by rw [hk.mul_val_inv, mul_one]
    _ = (e * k) * ↑hk.unit⁻¹ := by rw [← mul_assoc]
    _ = ((k * e) * k) * ↑hk.unit⁻¹ := by rw [← hke]
    _ = (k * e) * (k * ↑hk.unit⁻¹) := by rw [mul_assoc]
    _ = k * e := by rw [hk.mul_val_inv, mul_one]

/-- If `e` is an idempotent element of `R` and `k` is a central unit of `R` with `e ≠ k * e`,
then `e * k` is quasi-idempotent and not idempotent. -/
theorem IsIdempotentElem.isQuasiIdempotentElem_and_not_isIdempotentElem_mul {e k : R}
    (he : IsIdempotentElem e) (hk : IsUnit k) (hkc : k ∈ Subring.center R) (hne : e ≠ k * e) :
    Ring.IsQuasiIdempotentElem (e * k) ∧ ¬ IsIdempotentElem (e * k) :=
  ⟨he.isQuasiIdempotentElem_mul_of_mem_center hk hkc,
    he.not_isIdempotentElem_mul_of_ne hk hkc hne⟩

end IdempotentsAndExamples

/-! ### 5. Non-Commutative Intended-Domain & Non-Tautology Witnesses -/

/-- In the non-commutative unital ring `Quaternion ℤ × Quaternion ℤ`, the element `(-1, 0)` is
quasi-idempotent, not idempotent, not a unit, and nonzero. -/
theorem Quaternion.isQuasiIdempotentElem_prod_neg_one_zero :
    (∃ x y : Quaternion ℤ × Quaternion ℤ, x * y ≠ y * x) ∧
      Ring.IsQuasiIdempotentElem ((-1, 0) : Quaternion ℤ × Quaternion ℤ) ∧
      ¬ IsIdempotentElem ((-1, 0) : Quaternion ℤ × Quaternion ℤ) ∧
      ¬ IsUnit ((-1, 0) : Quaternion ℤ × Quaternion ℤ) ∧
      ((-1, 0) : Quaternion ℤ × Quaternion ℤ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine ⟨(⟨0, 1, 0, 0⟩, 0), (⟨0, 0, 1, 0⟩, 0), ?_⟩
    intro hcomm
    have himK :
        (((⟨0, 1, 0, 0⟩ : Quaternion ℤ) * ⟨0, 0, 1, 0⟩).imK) =
          (((⟨0, 0, 1, 0⟩ : Quaternion ℤ) * ⟨0, 1, 0, 0⟩).imK) :=
      congrArg (QuaternionAlgebra.imK ∘ Prod.fst) hcomm
    norm_num at himK
  · have he : IsIdempotentElem ((1, 0) : Quaternion ℤ × Quaternion ℤ) := by
      rw [IsIdempotentElem]
      ext <;> simp
    have hk : IsUnit ((-1 : Quaternion ℤ × Quaternion ℤ)) := isUnit_one.neg
    have hkc : (-1 : Quaternion ℤ × Quaternion ℤ) ∈
        Subring.center (Quaternion ℤ × Quaternion ℤ) :=
      Subring.neg_mem _ (Subring.one_mem _)
    have hne : ((1, 0) : Quaternion ℤ × Quaternion ℤ) ≠
        (-1 : Quaternion ℤ × Quaternion ℤ) * (1, 0) := by
      intro h
      have hre : ((1 : Quaternion ℤ).re) = (((-1 : Quaternion ℤ) * 1).re) :=
        congrArg (QuaternionAlgebra.re ∘ Prod.fst) h
      norm_num at hre
    have hek : ((1, 0) : Quaternion ℤ × Quaternion ℤ) * (-1) = (-1, 0) := by
      ext <;> simp
    obtain ⟨hq, hnot_idem⟩ :=
      he.isQuasiIdempotentElem_and_not_isIdempotentElem_mul hk hkc hne
    rw [hek] at hq hnot_idem
    refine ⟨hq, hnot_idem, ?_, ?_⟩
    · intro hu
      exact not_isUnit_zero (Prod.isUnit_iff.mp hu).2
    · intro h0
      have hre : ((-1 : Quaternion ℤ).re) = ((0 : Quaternion ℤ).re) :=
        congrArg (QuaternionAlgebra.re ∘ Prod.fst) h0
      norm_num at hre

/-- The integer `2` is not a quasi-idempotent element of `ℤ`. -/
theorem Int.not_isQuasiIdempotentElem_two : ¬ Ring.IsQuasiIdempotentElem (2 : ℤ) := by
  intro h
  obtain ⟨k, hk, _, hsq⟩ := Ring.isQuasiIdempotentElem_iff.mp h
  rcases Int.isUnit_iff.mp hk with rfl | rfl <;> omega
