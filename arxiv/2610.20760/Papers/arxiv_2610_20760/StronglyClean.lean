module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.UnimodularRow.SemisimpleStableRange
public import Papers.arxiv_2610_20760.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.Group.Finsupp
import Mathlib.Tactic.NoncommRing

/-!
# Strongly Clean Elements and Rings via Outer Inverses

This module formalizes Proposition 36, the direct-finiteness remark and infinite-dimensional shift
counterexample, Theorem 37, and Corollary 38 of Siddique (*Characterizations in terms of
Generalized Inverses*, `arXiv:2610.20760`):

1. **Proposition 36 (`isStronglyCleanElem_of_commute_sub`)**: if `x ∈ T(a)` and `y ∈ T(1 - a)`
   satisfy `a * x + (1 - a) * y = 1` and `Commute (x - y) a`, then `a` is strongly clean.
2. **Direct-finiteness remark and shift counterexample (`commute_mul_of_commute_sub`,
   `commute_sub_iff_commute_mul_of_isDedekindFiniteMonoid`, `shiftA`, `shiftX`, `shiftY`,
   `not_commute_shiftX_sub_shiftY_shiftA`)**: `Commute (x - y) a → Commute (x - y) (a * x)` holds
   in every ring, the converse holds in every directly finite ring (`IsDedekindFiniteMonoid`), and
   fails in `Module.End k (ℕ →₀ k)` for any nontrivial ring `k`.
3. **Theorem 37 and Corollary 38 (`isStronglyCleanElem_iff_exists_outerInverses_commute_sub`,
   `isStronglyCleanRing_iff_forall_exists_outerInverses_commute_sub`,
   `isStronglyCleanElem_iff_exists_outerInverses_commute_both`,
   `isStronglyCleanElem_iff_exists_outerInverses_left_commute_both`)**: outer-inverse
   characterizations of strongly clean elements and rings.
-/

public section

namespace Papers.arxiv_2610_20760

universe u

section StronglyCleanViaOuterInverses

variable {R : Type u} [Ring R]

/-- Helper identity for outer inverses `x ∈ T(a)` and `y ∈ T(1 - a)` with
`a * x + (1 - a) * y = 1`: `a * (x - y) - (x - y) * (1 - a * x) = 1`. -/
private lemma outerInverses_sylvester_sub {a x y : R}
    (hx : x ∈ outerInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) :
    a * (x - y) - (x - y) * (1 - a * x) = 1 := by
  have hx_eq : x * a * x = x := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hx)
  have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy)
  have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
  have hxe : x * (a * x) = x := by rw [← mul_assoc, hx_eq]
  have hy1e : y * (1 - a * x) = y := by rw [← h1ay, ← mul_assoc, hy_eq]
  have hx1e : x * (1 - a * x) = 0 := by
    calc
      x * (1 - a * x) = x - x * (a * x) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hxe.symm
  calc
    a * (x - y) - (x - y) * (1 - a * x)
      = a * x - a * y - x * (1 - a * x) + y * (1 - a * x) := by noncomm_ring
    _ = a * x - a * y - 0 + y := by rw [hx1e, hy1e]
    _ = a * x + (1 - a) * y := by noncomm_ring
    _ = 1 := hsum

/-- Auxiliary orthogonality and commutation identities when `x ∈ T(a)`, `y ∈ T(1 - a)`,
`a * x + (1 - a) * y = 1`, and `Commute (x - y) a`. -/
private lemma commute_sub_outerInverses_aux {a x y : R}
    (hx : x ∈ outerInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) (hcomm : Commute (x - y) a) :
    (a * x) * x = x ∧ (a * x) * y = 0 ∧ y * x = 0 ∧ x * y = 0 ∧
      (a - (1 - a * x)) * (x - y) = 1 ∧ (x - y) * (a - (1 - a * x)) = 1 := by
  have hx_eq : x * a * x = x := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hx)
  have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy)
  have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
  have hy1e : y * (1 - a * x) = y := by rw [← h1ay, ← mul_assoc, hy_eq]
  have hye : y * (a * x) = 0 := by
    calc
      y * (a * x) = y - y * (1 - a * x) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hy1e.symm
  have hxy_a : (x - y) * a = 1 - y := by
    calc
      (x - y) * a = a * (x - y) := hcomm.eq
      _ = (a * x + (1 - a) * y) - y := by noncomm_ring
      _ = 1 - y := by rw [hsum]
  have hyx : y * x = 0 := by
    have h1 : (x - y) * (a * x) = (1 - y) * x := by
      rw [← mul_assoc, hxy_a]
    have h2 : (x - y) * (a * x) = x - y * (a * x) := by
      calc
        (x - y) * (a * x) = x * a * x - y * (a * x) := by noncomm_ring
        _ = x - y * (a * x) := by rw [hx_eq]
    rw [h2, hye, sub_zero, one_sub_mul] at h1
    calc
      y * x = x - (x - y * x) := by noncomm_ring
      _ = x - x := by rw [← h1]
      _ = 0 := sub_self x
  have hex : (a * x) * x = x := by
    have h1 : (1 - a * x) * x = 0 := by
      calc
        (1 - a * x) * x = ((1 - a) * y) * x := by rw [h1ay]
        _ = (1 - a) * (y * x) := mul_assoc (1 - a) y x
        _ = 0 := by rw [hyx, mul_zero]
    calc
      (a * x) * x = x - (1 - a * x) * x := by noncomm_ring
      _ = x := by rw [h1, sub_zero]
  have hxe : x * (a * x) = x := by rw [← mul_assoc, hx_eq]
  have h_right_inv : (x - y) * (a - (1 - a * x)) = 1 := by
    calc
      (x - y) * (a - (1 - a * x))
        = (x - y) * a - x + x * (a * x) + y - y * (a * x) := by noncomm_ring
      _ = (1 - y) - x + x + y - 0 := by rw [hxy_a, hxe, hye]
      _ = 1 := by abel
  have h_left_prod : (a - (1 - a * x)) * (x - y) = 1 - (a * x) * y := by
    calc
      (a - (1 - a * x)) * (x - y)
        = (a * x + (1 - a) * y) - x + (a * x) * x - (a * x) * y := by noncomm_ring
      _ = 1 - x + x - (a * x) * y := by rw [hsum, hex]
      _ = 1 - (a * x) * y := by abel
  have hnilp : ((a * x) * y) * ((a * x) * y) = 0 := by
    calc
      ((a * x) * y) * ((a * x) * y) = (a * x) * (y * (a * x)) * y := by simp only [mul_assoc]
      _ = 0 := by rw [hye, mul_zero, zero_mul]
  have h_one_sub_inv : (1 - (a * x) * y) * (1 + (a * x) * y) = 1 := by
    calc
      (1 - (a * x) * y) * (1 + (a * x) * y)
        = 1 - ((a * x) * y) * ((a * x) * y) := by noncomm_ring
      _ = 1 := by rw [hnilp, sub_zero]
  have h_left_inv : (a - (1 - a * x)) * ((x - y) * (1 + (a * x) * y)) = 1 := by
    rw [← mul_assoc, h_left_prod, h_one_sub_inv]
  have h_xy_eq : x - y = (x - y) * (1 + (a * x) * y) := by
    calc
      x - y = (x - y) * 1 := (mul_one (x - y)).symm
      _ = (x - y) * ((a - (1 - a * x)) * ((x - y) * (1 + (a * x) * y))) := by rw [h_left_inv]
      _ = ((x - y) * (a - (1 - a * x))) * ((x - y) * (1 + (a * x) * y)) := by
        simp only [mul_assoc]
      _ = (x - y) * (1 + (a * x) * y) := by rw [h_right_inv, one_mul]
  have hey : (a * x) * y = 0 := by
    have h1 : (a - (1 - a * x)) * (x - y) =
        (a - (1 - a * x)) * ((x - y) * (1 + (a * x) * y)) :=
      congrArg ((a - (1 - a * x)) * ·) h_xy_eq
    rw [h_left_prod, h_left_inv] at h1
    calc
      (a * x) * y = 1 - (1 - (a * x) * y) := by abel
      _ = 1 - 1 := by rw [h1]
      _ = 0 := sub_self 1
  have hxy : x * y = 0 := by
    calc
      x * y = (x * (a * x)) * y := by rw [hxe]
      _ = x * ((a * x) * y) := mul_assoc x (a * x) y
      _ = 0 := by rw [hey, mul_zero]
  have h_left_inv' : (a - (1 - a * x)) * (x - y) = 1 := by
    rw [h_left_prod, hey, sub_zero]
  exact ⟨hex, hey, hyx, hxy, h_left_inv', h_right_inv⟩

/-- Remark after Proposition 36 (forward implication): in any ring `R`, if `x ∈ T(a)` and
`y ∈ T(1 - a)` satisfy `a * x + (1 - a) * y = 1` and `Commute (x - y) a`, then
`Commute (x - y) (a * x)`. -/
theorem commute_mul_of_commute_sub {a x y : R}
    (hx : x ∈ outerInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) (hcomm : Commute (x - y) a) :
    Commute (x - y) (a * x) := by
  obtain ⟨hex, hey, _, _, _, _⟩ := commute_sub_outerInverses_aux hx hy hsum hcomm
  have hx_eq : x * a * x = x := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hx)
  have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy)
  have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
  have hxe : x * (a * x) = x := by rw [← mul_assoc, hx_eq]
  have hy1e : y * (1 - a * x) = y := by rw [← h1ay, ← mul_assoc, hy_eq]
  have hye : y * (a * x) = 0 := by
    calc
      y * (a * x) = y - y * (1 - a * x) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hy1e.symm
  rw [Commute, SemiconjBy]
  calc
    (x - y) * (a * x) = x * (a * x) - y * (a * x) := sub_mul x y (a * x)
    _ = x := by rw [hxe, hye, sub_zero]
    _ = (a * x) * x - (a * x) * y := by rw [hex, hey, sub_zero]
    _ = (a * x) * (x - y) := (mul_sub (a * x) x y).symm

/-- Remark after Proposition 36 (directly finite equivalence): in a directly finite ring
(`IsDedekindFiniteMonoid R`), if `x ∈ T(a)` and `y ∈ T(1 - a)` satisfy `a * x + (1 - a) * y = 1`,
then `Commute (x - y) a ↔ Commute (x - y) (a * x)`. -/
theorem commute_sub_iff_commute_mul_of_isDedekindFiniteMonoid [IsDedekindFiniteMonoid R]
    {a x y : R} (hx : x ∈ outerInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) :
    Commute (x - y) a ↔ Commute (x - y) (a * x) := by
  refine ⟨commute_mul_of_commute_sub hx hy hsum, fun hcomm_e ↦ ?_⟩
  have hsylv : a * (x - y) - (x - y) * (1 - a * x) = 1 :=
    outerInverses_sylvester_sub hx hy hsum
  have hcomm_1e : Commute (x - y) (1 - a * x) :=
    (Commute.one_right (x - y)).sub_right hcomm_e
  have h_left : (a - (1 - a * x)) * (x - y) = 1 := by
    calc
      (a - (1 - a * x)) * (x - y)
        = a * (x - y) - (1 - a * x) * (x - y) := sub_mul a (1 - a * x) (x - y)
      _ = a * (x - y) - (x - y) * (1 - a * x) := by rw [hcomm_1e.eq]
      _ = 1 := hsylv
  have h_right : (x - y) * (a - (1 - a * x)) = 1 := mul_eq_one_symm h_left
  rw [Commute, SemiconjBy]
  calc
    (x - y) * a
      = (x - y) * (a - (1 - a * x)) + (x - y) * (1 - a * x) := by noncomm_ring
    _ = 1 + (x - y) * (1 - a * x) := by rw [h_right]
    _ = (a * (x - y) - (x - y) * (1 - a * x)) + (x - y) * (1 - a * x) := by rw [hsylv]
    _ = a * (x - y) := sub_add_cancel _ _

/-- Proposition 36: if `x ∈ T(a)` and `y ∈ T(1 - a)` satisfy `a * x + (1 - a) * y = 1` and
`x - y` commutes with `a`, then `x - y` is a unit and `a` is strongly clean. -/
theorem isStronglyCleanElem_of_commute_sub {a x y : R}
    (hx : x ∈ outerInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) (hcomm : Commute (x - y) a) :
    Ring.IsStronglyCleanElem a := by
  have he : IsIdempotentElem (a * x) :=
    (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_left
  have hcomm_e : Commute (x - y) (a * x) :=
    commute_mul_of_commute_sub hx hy hsum hcomm
  obtain ⟨_, _, _, _, h_left_inv, h_right_inv⟩ :=
    commute_sub_outerInverses_aux hx hy hsum hcomm
  let u : Rˣ := ⟨a - (1 - a * x), x - y, h_left_inv, h_right_inv⟩
  have hcomm_1e_xy : Commute (1 - a * x) (x - y) :=
    (Commute.one_left (x - y)).sub_left hcomm_e.symm
  have hcomm_1e_u : Commute (1 - a * x) (u : R) := by
    have hinv : (↑u⁻¹ : R) = x - y := rfl
    have hcomm_1e_uinv : Commute (1 - a * x) (↑u⁻¹ : R) := by
      rw [hinv]
      exact hcomm_1e_xy
    simpa only [inv_inv] using Commute.units_inv_right (u := u⁻¹) hcomm_1e_uinv
  refine ⟨1 - a * x, (u : R), he.one_sub, u.isUnit, hcomm_1e_u, ?_⟩
  dsimp only [u]
  noncomm_ring

/-- Theorem 37 (elementwise characterization): `a` is strongly clean if and only if there exist
`x ∈ T(a)` and `y ∈ T(1 - a)` such that `a * x + (1 - a) * y = 1` and `Commute (x - y) a`. -/
theorem isStronglyCleanElem_iff_exists_outerInverses_commute_sub (a : R) :
    Ring.IsStronglyCleanElem a ↔
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        a * x + (1 - a) * y = 1 ∧ Commute (x - y) a := by
  constructor
  · rintro ⟨f, v, hf, hv, hcomm_fv, rfl⟩
    rcases hv with ⟨w, rfl⟩
    let u := w⁻¹
    have hw_eq : (w : R) = (↑u⁻¹ : R) := rfl
    have hcomm_fu : Commute f (u : R) :=
      Commute.units_inv_right (u := w) hcomm_fv
    have hcomm_1fu : Commute (1 - f) (u : R) :=
      (Commute.one_left (u : R)).sub_left hcomm_fu
    let x := (u : R) * (1 - f)
    let y := -(u : R) * f
    have hxy : x - y = (u : R) := by
      dsimp only [x, y]
      noncomm_ring
    have hax : (f + (↑u⁻¹ : R)) * x = 1 - f := by
      dsimp only [x]
      calc
        (f + (↑u⁻¹ : R)) * ((u : R) * (1 - f))
          = (f * (u : R)) * (1 - f) + ((↑u⁻¹ : R) * (u : R)) * (1 - f) := by noncomm_ring
        _ = ((u : R) * f) * (1 - f) + 1 * (1 - f) := by rw [hcomm_fu.eq, u.inv_mul]
        _ = (u : R) * (f * (1 - f)) + (1 - f) := by noncomm_ring
        _ = 1 - f := by rw [hf.mul_one_sub_self, mul_zero, zero_add]
    have h1ay : (1 - (f + (↑u⁻¹ : R))) * y = f := by
      dsimp only [y]
      calc
        (1 - (f + (↑u⁻¹ : R))) * (-(u : R) * f)
          = -((1 - f) * (u : R)) * f + ((↑u⁻¹ : R) * (u : R)) * f := by noncomm_ring
        _ = -((u : R) * (1 - f)) * f + 1 * f := by rw [hcomm_1fu.eq, u.inv_mul]
        _ = -(u : R) * ((1 - f) * f) + f := by noncomm_ring
        _ = f := by rw [hf.one_sub_mul_self, mul_zero, zero_add]
    refine ⟨x, ?_, y, ?_, ?_, ?_⟩
    · rw [mem_outerInverses_iff, isOuterInverse_iff, hw_eq]
      calc
        x * (f + (↑u⁻¹ : R)) * x = x * ((f + (↑u⁻¹ : R)) * x) := mul_assoc x _ x
        _ = ((u : R) * (1 - f)) * (1 - f) := by rw [hax]
        _ = (u : R) * ((1 - f) * (1 - f)) := mul_assoc (u : R) (1 - f) (1 - f)
        _ = x := by rw [hf.one_sub.eq]
    · rw [mem_outerInverses_iff, isOuterInverse_iff, hw_eq]
      calc
        y * (1 - (f + (↑u⁻¹ : R))) * y = y * ((1 - (f + (↑u⁻¹ : R))) * y) := mul_assoc y _ y
        _ = (-(u : R) * f) * f := by rw [h1ay]
        _ = -(u : R) * (f * f) := mul_assoc (-(u : R)) f f
        _ = y := by rw [hf.eq]
    · rw [hw_eq, hax, h1ay]
      exact sub_add_cancel 1 f
    · rw [hxy, hw_eq]
      exact hcomm_fu.symm.add_right
        (Commute.units_inv_right (u := u) (Commute.refl (u : R)))
  · rintro ⟨x, hx, y, hy, hsum, hcomm⟩
    exact isStronglyCleanElem_of_commute_sub hx hy hsum hcomm

/-- Theorem 37 (ring-level characterization): `R` is a strongly clean ring if and only if every
element `a : R` admits `x ∈ T(a)` and `y ∈ T(1 - a)` with `a * x + (1 - a) * y = 1` and
`Commute (x - y) a`. -/
theorem isStronglyCleanRing_iff_forall_exists_outerInverses_commute_sub :
    Ring.IsStronglyCleanRing R ↔
      ∀ a : R, ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        a * x + (1 - a) * y = 1 ∧ Commute (x - y) a := by
  simp only [Ring.isStronglyCleanRing_iff,
    isStronglyCleanElem_iff_exists_outerInverses_commute_sub]

/-- Corollary 38 (right-handed form): `a` is strongly clean if and only if there exist
`x ∈ T(a)` and `y ∈ T(1 - a)` with `a * x + (1 - a) * y = 1` and `x, y ∈ C(a)`. -/
theorem isStronglyCleanElem_iff_exists_outerInverses_commute_both (a : R) :
    Ring.IsStronglyCleanElem a ↔
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        a * x + (1 - a) * y = 1 ∧ Commute x a ∧ Commute y a := by
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, hsum, hcomm⟩ :=
      (isStronglyCleanElem_iff_exists_outerInverses_commute_sub a).mp ha
    obtain ⟨hex, _, hyx, hxy, h_left_inv, h_right_inv⟩ :=
      commute_sub_outerInverses_aux hx hy hsum hcomm
    have hx_eq : x * a * x = x := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hx)
    have hxe : x * (a * x) = x := by rw [← mul_assoc, hx_eq]
    have hcomm_x_xy : Commute x (x - y) := by
      rw [Commute, SemiconjBy]
      calc
        x * (x - y) = x * x - x * y := mul_sub x x y
        _ = x * x - y * x := by rw [hxy, hyx]
        _ = (x - y) * x := (sub_mul x y x).symm
    have hcomm_x_inv : Commute x (a - (1 - a * x)) := by
      rw [Commute, SemiconjBy]
      calc
        x * (a - (1 - a * x))
          = 1 * (x * (a - (1 - a * x))) := (one_mul _).symm
        _ = ((a - (1 - a * x)) * (x - y)) * (x * (a - (1 - a * x))) := by rw [h_left_inv]
        _ = (a - (1 - a * x)) * ((x - y) * x) * (a - (1 - a * x)) := by simp only [mul_assoc]
        _ = (a - (1 - a * x)) * (x * (x - y)) * (a - (1 - a * x)) := by rw [hcomm_x_xy.eq]
        _ = (a - (1 - a * x)) * x * ((x - y) * (a - (1 - a * x))) := by simp only [mul_assoc]
        _ = (a - (1 - a * x)) * x := by rw [h_right_inv, mul_one]
    have hcomm_x_1e : Commute x (1 - a * x) := by
      rw [Commute, SemiconjBy]
      calc
        x * (1 - a * x) = x - x * (a * x) := by rw [mul_sub, mul_one]
        _ = x - (a * x) * x := by rw [hxe, hex]
        _ = (1 - a * x) * x := by rw [sub_mul, one_mul]
    have hcomm_x : Commute x a := by
      have hadd := hcomm_x_inv.add_right hcomm_x_1e
      have hsub_add : (a - (1 - a * x)) + (1 - a * x) = a := sub_add_cancel a (1 - a * x)
      rwa [hsub_add] at hadd
    have hcomm_y : Commute y a := by
      have hsub := hcomm_x.sub_left hcomm
      have hy_eq : x - (x - y) = y := sub_sub_cancel x y
      rwa [hy_eq] at hsub
    exact ⟨x, hx, y, hy, hsum, hcomm_x, hcomm_y⟩
  · rintro ⟨x, hx, y, hy, hsum, hcomm_x, hcomm_y⟩
    exact (isStronglyCleanElem_iff_exists_outerInverses_commute_sub a).mpr
      ⟨x, hx, y, hy, hsum, hcomm_x.sub_left hcomm_y⟩

/-- Corollary 38 (left-handed form): `a` is strongly clean if and only if there exist
`x ∈ T(a)` and `y ∈ T(1 - a)` with `x * a + y * (1 - a) = 1` and `x, y ∈ C(a)`. -/
theorem isStronglyCleanElem_iff_exists_outerInverses_left_commute_both (a : R) :
    Ring.IsStronglyCleanElem a ↔
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        x * a + y * (1 - a) = 1 ∧ Commute x a ∧ Commute y a := by
  rw [isStronglyCleanElem_iff_exists_outerInverses_commute_both]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hsum, hcomm_x, hcomm_y⟩
    have hcomm_y1a : Commute y (1 - a) := (Commute.one_right y).sub_right hcomm_y
    refine ⟨x, hx, y, hy, ?_, hcomm_x, hcomm_y⟩
    rw [hcomm_x.eq, hcomm_y1a.eq, hsum]
  · rintro ⟨x, hx, y, hy, hsum, hcomm_x, hcomm_y⟩
    have hcomm_y1a : Commute y (1 - a) := (Commute.one_right y).sub_right hcomm_y
    refine ⟨x, hx, y, hy, ?_, hcomm_x, hcomm_y⟩
    rw [← hcomm_x.eq, ← hcomm_y1a.eq, hsum]

end StronglyCleanViaOuterInverses

section ShiftCounterexample

/-- Construct a left `k`-linear endomorphism of `ℕ →₀ k` from its values on the basis vectors
`single i 1`, without assuming commutativity of `k`. -/
private noncomputable def mkShiftEnd {k : Type u} [Ring k] (f : ℕ → ℕ →₀ k) :
    Module.End k (ℕ →₀ k) where
  toFun v := v.sum fun i c ↦ c • f i
  map_add' v w :=
    Finsupp.sum_add_index' (h := fun i c ↦ c • f i)
      (fun _ ↦ zero_smul k _) (fun _ c₁ c₂ ↦ add_smul c₁ c₂ _)
  map_smul' r v := by
    simp only [RingHom.id_apply]
    refine Finsupp.induction_linear v (by simp) (fun v₁ v₂ ih₁ ih₂ ↦ ?_) (fun i c ↦ ?_)
    · rw [smul_add,
        Finsupp.sum_add_index' (h := fun i c ↦ c • f i)
          (fun _ ↦ zero_smul k _) (fun _ c₁ c₂ ↦ add_smul c₁ c₂ _),
        Finsupp.sum_add_index' (h := fun i c ↦ c • f i)
          (fun _ ↦ zero_smul k _) (fun _ c₁ c₂ ↦ add_smul c₁ c₂ _),
        ih₁, ih₂, smul_add]
    · rw [Finsupp.smul_single,
        Finsupp.sum_single_index (h := fun i c ↦ c • f i) (zero_smul k (f i)),
        Finsupp.sum_single_index (h := fun i c ↦ c • f i) (zero_smul k (f i)),
        smul_assoc]

private lemma mkShiftEnd_apply_single {k : Type u} [Ring k] (f : ℕ → ℕ →₀ k) (i : ℕ) (c : k) :
    mkShiftEnd f (Finsupp.single i c) = c • f i :=
  Finsupp.sum_single_index (h := fun i c ↦ c • f i) (zero_smul k (f i))

/-- Endomorphism `A ∈ End_k(ℕ →₀ k)` sending `v_0 ↦ 0`, `v_1 ↦ 0`, and `v_{i + 2} ↦ v_{i + 1}`
(Remark after Proposition 36, `Outer_Inverses.tex` lines 1115–1144). -/
noncomputable def shiftA (k : Type u) [Ring k] : Module.End k (ℕ →₀ k) :=
  mkShiftEnd fun
    | 0 => 0
    | 1 => 0
    | j + 2 => Finsupp.single (j + 1) 1

@[simp, grind =]
theorem shiftA_apply_single (k : Type u) [Ring k] (i : ℕ) (c : k) :
    shiftA k (Finsupp.single i c) =
      c • match i with
        | 0 => 0
        | 1 => 0
        | j + 2 => Finsupp.single (j + 1) 1 :=
  mkShiftEnd_apply_single _ i c

/-- Outer inverse `X ∈ End_k(ℕ →₀ k)` of `shiftA k` sending `v_0 ↦ 0` and
`v_{i + 1} ↦ v_{i + 2}`. -/
noncomputable def shiftX (k : Type u) [Ring k] : Module.End k (ℕ →₀ k) :=
  mkShiftEnd fun
    | 0 => 0
    | j + 1 => Finsupp.single (j + 2) 1

@[simp, grind =]
theorem shiftX_apply_single (k : Type u) [Ring k] (i : ℕ) (c : k) :
    shiftX k (Finsupp.single i c) =
      c • match i with
        | 0 => 0
        | j + 1 => Finsupp.single (j + 2) 1 :=
  mkShiftEnd_apply_single _ i c

/-- Complementary rank-one projection `Y ∈ End_k(ℕ →₀ k)` sending `v_0 ↦ v_0` and
`v_{i + 1} ↦ 0`. -/
noncomputable def shiftY (k : Type u) [Ring k] : Module.End k (ℕ →₀ k) :=
  mkShiftEnd fun
    | 0 => Finsupp.single 0 1
    | _ + 1 => 0

@[simp, grind =]
theorem shiftY_apply_single (k : Type u) [Ring k] (i : ℕ) (c : k) :
    shiftY k (Finsupp.single i c) =
      c • match i with
        | 0 => Finsupp.single 0 1
        | _ + 1 => 0 :=
  mkShiftEnd_apply_single _ i c

private lemma shiftEnd_ext {k : Type u} [Ring k] {f g : Module.End k (ℕ →₀ k)}
    (h : ∀ (i : ℕ) (c : k), f (Finsupp.single i c) = g (Finsupp.single i c)) : f = g := by
  ext v a
  exact congrArg (fun u ↦ u a) (h v 1)

/-- `shiftX k` is an outer inverse of `shiftA k`. -/
theorem shiftX_mem_outerInverses (k : Type u) [Ring k] :
    shiftX k ∈ outerInverses (shiftA k) := by
  rw [mem_outerInverses_iff, isOuterInverse_iff]
  apply shiftEnd_ext
  intro i c
  cases i with
  | zero => simp
  | succ j => simp

/-- `shiftY k` is an outer inverse of `1 - shiftA k`. -/
theorem shiftY_mem_outerInverses_one_sub (k : Type u) [Ring k] :
    shiftY k ∈ outerInverses (1 - shiftA k) := by
  rw [mem_outerInverses_iff, isOuterInverse_iff]
  apply shiftEnd_ext
  intro i c
  cases i with
  | zero => simp
  | succ j => simp

/-- `shiftA k * shiftX k + (1 - shiftA k) * shiftY k = 1` in `Module.End k (ℕ →₀ k)`. -/
theorem shiftA_mul_shiftX_add_one_sub_mul_shiftY (k : Type u) [Ring k] :
    shiftA k * shiftX k + (1 - shiftA k) * shiftY k = 1 := by
  apply shiftEnd_ext
  intro i c
  cases i with
  | zero => simp
  | succ j => simp

/-- `shiftX k - shiftY k` commutes with `shiftA k * shiftX k`. -/
theorem commute_shiftX_sub_shiftY_shiftA_mul_shiftX (k : Type u) [Ring k] :
    Commute (shiftX k - shiftY k) (shiftA k * shiftX k) := by
  rw [Commute, SemiconjBy]
  apply shiftEnd_ext
  intro i c
  cases i with
  | zero => simp
  | succ j => simp

/-- Over any nontrivial ring `k`, `shiftX k - shiftY k` does not commute with `shiftA k`
(tested on `Finsupp.single 1 1`), showing that `Commute (x - y) (a * x)` does not imply
`Commute (x - y) a` without direct finiteness. -/
theorem not_commute_shiftX_sub_shiftY_shiftA (k : Type u) [Ring k] [Nontrivial k] :
    ¬ Commute (shiftX k - shiftY k) (shiftA k) := by
  intro hcomm
  have hv1 := LinearMap.congr_fun hcomm.eq (Finsupp.single 1 (1 : k))
  simp at hv1
  have h10 : (Finsupp.single 1 (1 : k)) 1 = (0 : ℕ →₀ k) 1 := congrArg (fun f ↦ f 1) hv1.symm
  simp at h10

end ShiftCounterexample

end Papers.arxiv_2610_20760
