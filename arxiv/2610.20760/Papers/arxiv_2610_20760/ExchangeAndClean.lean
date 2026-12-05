module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import Papers.arxiv_2610_20760.UnitRegularity

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE

/-!
# Outer-Inverse Characterizations of Exchange and Clean Elements

This module formalizes Section 4 (Lemma 29 through Corollary 33) of Siddique (*Characterizations
in terms of Generalized Inverses*, `arXiv:2610.20760`):

1. **Complementary outer-inverse fibers (`outerInverseSumSet`)**: for an outer inverse `x ∈ T(a)`,
   the fiber `B_x = {y ∈ T(1 - a) | a * x + (1 - a) * y = 1}` is nonempty if and only if
   `1 - a * x ∈ (1 - a) R`, in which case it is parameterized by
   `{y₀ + k * (1 - a * x) | k ∈ ann_r(1 - a) ∩ R (1 - a * x)}` for any `y₀ ∈ B_x`
   (`exists_mem_outerInverses_one_sub_iff`, `outerInverseSumSet_eq_of_mem`).
2. **Regularity via reflexive/outer inverse difference
   (`isVonNeumannRegularElem_iff_exists_reflexive_outer_sum`,
   `isCleanElem_and_isUnitRegularElem_of_isUnit_sub`)**: `a` is von Neumann regular if and only if
   there exist `x ∈ Ref(a)` and `y ∈ T(1 - a)` with `a * x + (1 - a) * y = 1` and
   `a * (x - y) * a = a`; if `x - y` is a unit, then `a` is both clean and unit-regular.
3. **Exchange and clean characterizations (`isExchangeElem_outer_inverse_tfae`,
   `isExchangeElem_iff_exists_outer_sylvester_left`,
   `isCleanElem_iff_exists_outerInverses_isUnit_sub`)**: `a` is an exchange (suitable) element iff
   there exist `x ∈ T(a)` and `y ∈ T(1 - a)` with `a * x + (1 - a) * y = 1` (equivalently
   `a * (x - y) - (x - y) * (1 - a * x) = 1`), and `a` is clean iff such `x, y` exist with
   `x - y ∈ U(R)`.
-/

public section

namespace Papers.arxiv_2610_20760

universe u

section ComplementaryOuterInverses

variable {R : Type u} [Ring R]

/-- The set `B_x = {y ∈ T(1 - a) | a * x + (1 - a) * y = 1}` of outer inverses of `1 - a`
complementary to an outer inverse `x` of `a` (Lemma 29). -/
def outerInverseSumSet (a x : R) : Set R :=
  {y : R | y ∈ outerInverses (1 - a) ∧ a * x + (1 - a) * y = 1}

@[simp, grind =]
theorem mem_outerInverseSumSet_iff {a x y : R} :
    y ∈ outerInverseSumSet a x ↔ y ∈ outerInverses (1 - a) ∧ a * x + (1 - a) * y = 1 :=
  Iff.rfl

/-- Lemma 29 (equivalence): for any outer inverse `x ∈ T(a)`, `1 - a * x ∈ (1 - a) R` if and only
if `B_x = {y ∈ T(1 - a) | a * x + (1 - a) * y = 1}` is nonempty. -/
theorem exists_mem_outerInverses_one_sub_iff {a x : R} (hx : x ∈ outerInverses a) :
    1 - a * x ∈ Submodule.span Rᵐᵒᵖ ({1 - a} : Set R) ↔ (outerInverseSumSet a x).Nonempty := by
  have he : IsIdempotentElem (1 - a * x) :=
    (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_left.one_sub
  constructor
  · intro hmem
    rcases mem_span_singleton_right_iff.mp hmem with ⟨w, hw⟩
    let y := w * (1 - a * x)
    have h1ay : (1 - a) * y = 1 - a * x := by
      dsimp only [y]
      calc
        (1 - a) * (w * (1 - a * x)) = ((1 - a) * w) * (1 - a * x) :=
          (mul_assoc (1 - a) w (1 - a * x)).symm
        _ = (1 - a * x) * (1 - a * x) := by rw [← hw]
        _ = 1 - a * x := he.eq
    refine ⟨y, ?_, ?_⟩
    · rw [mem_outerInverses_iff, isOuterInverse_iff]
      dsimp only [y]
      calc
        w * (1 - a * x) * (1 - a) * (w * (1 - a * x))
          = w * (1 - a * x) * ((1 - a) * (w * (1 - a * x))) := by simp only [mul_assoc]
        _ = w * (1 - a * x) * (1 - a * x) := by rw [h1ay]
        _ = w * ((1 - a * x) * (1 - a * x)) := mul_assoc w (1 - a * x) (1 - a * x)
        _ = w * (1 - a * x) := by rw [he.eq]
    · rw [h1ay]
      exact add_sub_cancel (a * x) 1
  · rintro ⟨y, _, hsum⟩
    rw [mem_span_singleton_right_iff]
    exact ⟨y, (sub_eq_iff_eq_add'.mpr hsum.symm).symm⟩

/-- Lemma 29 (fiber parameterization): given any `y₀ ∈ B_x`, the fiber `B_x` equals
`{y₀ + k * (1 - a * x) | k ∈ ann_r(1 - a) ∩ R (1 - a * x)}`. -/
theorem outerInverseSumSet_eq_of_mem {a x y₀ : R} (hy₀ : y₀ ∈ outerInverseSumSet a x) :
    outerInverseSumSet a x =
      {y : R | ∃ k ∈ Ring.elemRightAnnihilator (1 - a),
        k ∈ Ideal.span ({1 - a * x} : Set R) ∧ y = y₀ + k * (1 - a * x)} := by
  have hy₀_out : y₀ * (1 - a) * y₀ = y₀ :=
    isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy₀.1)
  have h1ay₀ : (1 - a) * y₀ = 1 - a * x := (sub_eq_iff_eq_add'.mpr hy₀.2.symm).symm
  have hy₀_idem : y₀ * (1 - a * x) = y₀ := by
    rw [← h1ay₀, ← mul_assoc, hy₀_out]
  have he : IsIdempotentElem (1 - a * x) := by
    rw [IsIdempotentElem, ← h1ay₀]
    calc
      ((1 - a) * y₀) * ((1 - a) * y₀)
        = (1 - a) * (y₀ * (1 - a) * y₀) := by simp only [mul_assoc]
      _ = (1 - a) * y₀ := by rw [hy₀_out]
  ext y
  simp only [mem_outerInverseSumSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy_out, hsum⟩
    have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy_out)
    have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
    have hy_idem : y * (1 - a * x) = y := by
      rw [← h1ay, ← mul_assoc, hy_eq]
    refine ⟨y - y₀, ?_, ?_, ?_⟩
    · rw [Ring.mem_rightAnnihilator_iff]
      calc
        (1 - a) * (y - y₀) = (1 - a) * y - (1 - a) * y₀ := mul_sub (1 - a) y y₀
        _ = (1 - a * x) - (1 - a * x) := by rw [h1ay, h1ay₀]
        _ = 0 := sub_self _
    · rw [mem_span_singleton_left_iff]
      refine ⟨y - y₀, ?_⟩
      calc
        (y - y₀) * (1 - a * x) = y * (1 - a * x) - y₀ * (1 - a * x) := sub_mul y y₀ (1 - a * x)
        _ = y - y₀ := by rw [hy_idem, hy₀_idem]
    · symm
      calc
        y₀ + (y - y₀) * (1 - a * x)
          = y₀ + (y * (1 - a * x) - y₀ * (1 - a * x)) := by rw [sub_mul]
        _ = y₀ + (y - y₀) := by rw [hy_idem, hy₀_idem]
        _ = y := add_sub_cancel y₀ y
  · rintro ⟨k, hk_ann, _, rfl⟩
    rw [Ring.mem_rightAnnihilator_iff] at hk_ann
    have h1ay : (1 - a) * (y₀ + k * (1 - a * x)) = 1 - a * x := by
      calc
        (1 - a) * (y₀ + k * (1 - a * x))
          = (1 - a) * y₀ + ((1 - a) * k) * (1 - a * x) := by noncomm_ring
        _ = 1 - a * x := by rw [h1ay₀, hk_ann, zero_mul, add_zero]
    refine ⟨?_, ?_⟩
    · rw [mem_outerInverses_iff, isOuterInverse_iff]
      calc
        (y₀ + k * (1 - a * x)) * (1 - a) * (y₀ + k * (1 - a * x))
          = (y₀ + k * (1 - a * x)) * ((1 - a) * (y₀ + k * (1 - a * x))) := by
            simp only [mul_assoc]
        _ = (y₀ + k * (1 - a * x)) * (1 - a * x) := by rw [h1ay]
        _ = y₀ * (1 - a * x) + k * ((1 - a * x) * (1 - a * x)) := by
            rw [add_mul, mul_assoc]
        _ = y₀ + k * (1 - a * x) := by rw [hy₀_idem, he.eq]
    · rw [h1ay]
      exact add_sub_cancel (a * x) 1

end ComplementaryOuterInverses

section RegularityAndCleanViaOuterDifference

variable {R : Type u} [Ring R]

/-- Proposition 30 (main equivalence): `a` is von Neumann regular if and only if there exist a
reflexive inverse `x ∈ Ref(a)` and an outer inverse `y ∈ T(1 - a)` such that
`a * x + (1 - a) * y = 1` and `a * (x - y) * a = a`. -/
theorem isVonNeumannRegularElem_iff_exists_reflexive_outer_sum (a : R) :
    IsVonNeumannRegularElem a ↔
      ∃ x ∈ reflexiveInverses a, ∃ y ∈ outerInverses (1 - a),
        a * x + (1 - a) * y = 1 ∧ a * (x - y) * a = a := by
  constructor
  · rintro ⟨z, hz⟩
    have haza : a * z * a = a := isInnerInverse_iff.mp hz
    let x := z * a * z * (1 + a * (1 - a * z))
    have hax : a * x = a * z + a * (1 - a * z) := by
      dsimp only [x]
      calc
        a * (z * a * z * (1 + a * (1 - a * z)))
          = ((a * z * a) * z) * (1 + a * (1 - a * z)) := by simp only [mul_assoc]
        _ = (a * z) * (1 + a * (1 - a * z)) := by rw [haza]
        _ = a * z + (a * z * a) * (1 - a * z) := by noncomm_ring
        _ = a * z + a * (1 - a * z) := by rw [haza]
    have h1ax : 1 - a * x = (1 - a) * (1 - a * z) := by
      rw [hax]
      noncomm_ring
    have haxa : a * x * a = a := by
      calc
        a * x * a = (a * z + a * (1 - a * z)) * a := by rw [hax]
        _ = a * z * a + a * (a - a * z * a) := by noncomm_ring
        _ = a := by rw [haza, sub_self, mul_zero, add_zero]
    have hx_ref : x ∈ reflexiveInverses a := by
      rw [mem_reflexiveInverses_iff, isSemigroupInverse_iff]
      refine ⟨haxa, ?_⟩
      dsimp only [x]
      calc
        z * a * z * (1 + a * (1 - a * z)) * a * (z * a * z * (1 + a * (1 - a * z)))
          = z * a * z * ((1 + a * (1 - a * z)) * a) * (z * a * z * (1 + a * (1 - a * z))) := by
            simp only [mul_assoc]
        _ = z * a * z * a * (z * a * z * (1 + a * (1 - a * z))) := by
            have h1 : (1 + a * (1 - a * z)) * a = a := by
              calc
                (1 + a * (1 - a * z)) * a = a + a * (a - a * z * a) := by noncomm_ring
                _ = a := by rw [haza, sub_self, mul_zero, add_zero]
            rw [h1]
        _ = z * (a * z * a) * (z * a * z * (1 + a * (1 - a * z))) := by simp only [mul_assoc]
        _ = z * a * (z * a * z * (1 + a * (1 - a * z))) := by rw [haza]
        _ = (z * (a * z * a) * z) * (1 + a * (1 - a * z)) := by simp only [mul_assoc]
        _ = z * a * z * (1 + a * (1 - a * z)) := by rw [haza]
    have hmem : 1 - a * x ∈ Submodule.span Rᵐᵒᵖ ({1 - a} : Set R) :=
      mem_span_singleton_right_iff.mpr ⟨1 - a * z, h1ax.symm⟩
    obtain ⟨y, hy_out, hsum⟩ :=
      (exists_mem_outerInverses_one_sub_iff (mem_reflexiveInverses_iff.mp hx_ref).2).mp hmem
    have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy_out)
    have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
    have hya : y * a = 0 := by
      have h1 : y * (1 - a * x) = y := by rw [← h1ay, ← mul_assoc, hy_eq]
      calc
        y * a = (y * (1 - a * x)) * a := by rw [h1]
        _ = y * (a - a * x * a) := by noncomm_ring
        _ = 0 := by rw [haxa, sub_self, mul_zero]
    refine ⟨x, hx_ref, y, hy_out, hsum, ?_⟩
    calc
      a * (x - y) * a = a * x * a - a * (y * a) := by noncomm_ring
      _ = a := by rw [haxa, hya, mul_zero, sub_zero]
  · rintro ⟨x, hx_ref, _, _, _, _⟩
    exact ⟨x, (mem_reflexiveInverses_iff.mp hx_ref).1⟩

/-- Helper identity for outer inverses `x ∈ T(a)` and `y ∈ T(1 - a)` satisfying
`a * x + (1 - a) * y = 1`: with `e := a * x`, the Sylvester equation
`a * (x - y) - (x - y) * (1 - e) = 1` holds. -/
private lemma sylvester_of_outerInverses_sum_eq_one {a x y : R}
    (hx : x ∈ outerInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) :
    a * (x - y) - (x - y) * (1 - a * x) = 1 := by
  have hx_eq : x * a * x = x := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hx)
  have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy)
  have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
  have hxe : x * (a * x) = x := by rw [← mul_assoc, hx_eq]
  have hy1e : y * (1 - a * x) = y := by rw [← h1ay, ← mul_assoc, hy_eq]
  have hye : y * (a * x) = 0 := by
    calc
      y * (a * x) = y * (1 - (1 - a * x)) := by noncomm_ring
      _ = y - y * (1 - a * x) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hy1e.symm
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

/-- Proposition 30 (additional claim): if `x ∈ Ref(a)` and `y ∈ T(1 - a)` satisfy
`a * x + (1 - a) * y = 1` and `IsUnit (x - y)`, then `a` is both clean and unit-regular. -/
theorem isCleanElem_and_isUnitRegularElem_of_isUnit_sub {a x y : R}
    (hx : x ∈ reflexiveInverses a) (hy : y ∈ outerInverses (1 - a))
    (hsum : a * x + (1 - a) * y = 1) (hu : IsUnit (x - y)) :
    Ring.IsCleanElem a ∧ Monoid.IsUnitRegularElem a := by
  have hx_out : x ∈ outerInverses a := (mem_reflexiveInverses_iff.mp hx).2
  have haxa : a * x * a = a := (mem_reflexiveInverses_iff.mp hx).1
  have hy_eq : y * (1 - a) * y = y := isOuterInverse_iff.mp (mem_outerInverses_iff.mp hy)
  have h1ay : (1 - a) * y = 1 - a * x := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
  have hsylv : a * (x - y) - (x - y) * (1 - a * x) = 1 :=
    sylvester_of_outerInverses_sum_eq_one hx_out hy hsum
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨?_, ?_⟩
  · have ha_eq : a = (u : R) * (1 - a * x) * (↑u⁻¹ : R) + (↑u⁻¹ : R) := by
      have hau : a * (u : R) = 1 + (u : R) * (1 - a * x) := by
        rw [hu_eq]
        exact sub_eq_iff_eq_add.mp hsylv
      calc
        a = (a * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, u.mul_inv, mul_one]
        _ = (1 + (u : R) * (1 - a * x)) * (↑u⁻¹ : R) := by rw [hau]
        _ = (u : R) * (1 - a * x) * (↑u⁻¹ : R) + (↑u⁻¹ : R) := by noncomm_ring
    have he1 : IsIdempotentElem (1 - a * x) :=
      (mem_outerInverses_iff.mp hx_out).isIdempotentElem_mul_left.one_sub
    have hidem : IsIdempotentElem ((u : R) * (1 - a * x) * (↑u⁻¹ : R)) := by
      rw [IsIdempotentElem]
      calc
        ((u : R) * (1 - a * x) * (↑u⁻¹ : R)) * ((u : R) * (1 - a * x) * (↑u⁻¹ : R))
          = (u : R) * (1 - a * x) * ((↑u⁻¹ : R) * (u : R)) * (1 - a * x) * (↑u⁻¹ : R) := by
            simp only [mul_assoc]
        _ = (u : R) * ((1 - a * x) * (1 - a * x)) * (↑u⁻¹ : R) := by
            rw [u.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (u : R) * (1 - a * x) * (↑u⁻¹ : R) := by rw [he1.eq]
    exact ⟨(u : R) * (1 - a * x) * (↑u⁻¹ : R), (↑u⁻¹ : R), hidem, (u⁻¹).isUnit, ha_eq⟩
  · have hya : y * a = 0 := by
      have h1 : y * (1 - a * x) = y := by rw [← h1ay, ← mul_assoc, hy_eq]
      calc
        y * a = (y * (1 - a * x)) * a := by rw [h1]
        _ = y * (a - a * x * a) := by noncomm_ring
        _ = 0 := by rw [haxa, sub_self, mul_zero]
    refine ⟨u, ?_⟩
    calc
      a * (u : R) * a = a * (x - y) * a := by rw [hu_eq]
      _ = a * x * a - a * (y * a) := by noncomm_ring
      _ = a := by rw [haxa, hya, mul_zero, sub_zero]

/-- Left-right duality helper for exchange decompositions: if there exist an idempotent `h`
and elements `r, s` with `a * r = h` and `(1 - a) * s = 1 - h`, then `Ring.IsExchangeElem a`. -/
private lemma isExchangeElem_of_right_exchange {a h r s : R}
    (hh : IsIdempotentElem h) (har : a * r = h) (h1as : (1 - a) * s = 1 - h) :
    Ring.IsExchangeElem a := by
  let r' := r * h
  let s' := s * (1 - h)
  have har' : a * r' = h := by
    dsimp only [r']
    rw [← mul_assoc, har, hh.eq]
  have h1as' : (1 - a) * s' = 1 - h := by
    dsimp only [s']
    rw [← mul_assoc, h1as, hh.one_sub.eq]
  have hr'1h : r' * (1 - h) = 0 := by
    dsimp only [r']
    rw [mul_assoc, hh.mul_one_sub_self, mul_zero]
  have hs'1h : s' * (1 - h) = s' := by
    dsimp only [s']
    rw [mul_assoc, hh.one_sub.eq]
  let f' := r' * a
  have hf' : IsIdempotentElem f' := by
    rw [IsIdempotentElem]
    dsimp only [f']
    calc
      (r' * a) * (r' * a) = r' * ((a * r') * a) := by simp only [mul_assoc]
      _ = r' * (h * a) := by rw [har']
      _ = (r' * h) * a := by simp only [mul_assoc]
      _ = r' * a := by
          have hr'h : r' * h = r' := by dsimp only [r']; rw [mul_assoc, hh.eq]
          rw [hr'h]
  let w' := 1 + (s' - r') * a
  have h1f'_eq : 1 - f' = (1 - a) * w' := by
    dsimp only [f', w']
    have h1r' : 1 - r' = (1 - a) * (s' - r') := by
      calc
        1 - r' = (1 - h) - (r' - h) := by abel
        _ = (1 - a) * s' - (r' - a * r') := by rw [h1as', har']
        _ = (1 - a) * (s' - r') := by noncomm_ring
    calc
      1 - r' * a = (1 - a) + (1 - r') * a := by noncomm_ring
      _ = (1 - a) + ((1 - a) * (s' - r')) * a := by rw [h1r']
      _ = (1 - a) * (1 + (s' - r') * a) := by noncomm_ring
  have hw'1f' : w' * (1 - f') = 1 - r' * a + s' * a := by
    dsimp only [f', w']
    calc
      (1 + (s' - r') * a) * (1 - r' * a)
        = 1 - r' * a + (s' - r') * (a - (a * r') * a) := by noncomm_ring
      _ = 1 - r' * a + (s' * (1 - h) - r' * (1 - h)) * a := by rw [har']; noncomm_ring
      _ = 1 - r' * a + s' * a := by rw [hs'1h, hr'1h, sub_zero]
  let k' := (w' * (1 - f')) * (1 - a)
  have hk' : IsIdempotentElem k' := by
    rw [IsIdempotentElem]
    calc
      k' * k' = (w' * (1 - f')) * (((1 - a) * w') * (1 - f')) * (1 - a) := by
        dsimp only [k']; simp only [mul_assoc]
      _ = (w' * (1 - f')) * ((1 - f') * (1 - f')) * (1 - a) := by rw [← h1f'_eq]
      _ = (w' * (1 - f')) * (1 - f') * (1 - a) := by rw [hf'.one_sub.eq]
      _ = (w' * ((1 - f') * (1 - f'))) * (1 - a) := by rw [mul_assoc w' (1 - f') (1 - f')]
      _ = k' := by rw [hf'.one_sub.eq]
  refine ⟨1 - k', hk'.one_sub, ?_, ?_⟩
  · rw [Ideal.mem_span_singleton']
    refine ⟨(r' - s') + w' * (1 - f'), ?_⟩
    calc
      ((r' - s') + w' * (1 - f')) * a
        = (r' * a - s' * a) + w' * (1 - f') * a := by noncomm_ring
      _ = (1 - w' * (1 - f')) + w' * (1 - f') * a := by rw [hw'1f']; noncomm_ring
      _ = 1 - (w' * (1 - f')) * (1 - a) := by noncomm_ring
      _ = 1 - k' := rfl
  · rw [Ideal.mem_span_singleton']
    refine ⟨w' * (1 - f'), ?_⟩
    calc
      (w' * (1 - f')) * (1 - a) = k' := rfl
      _ = 1 - (1 - k') := (sub_sub_cancel 1 k').symm

/-- Theorem 31: outer-inverse characterizations of exchange (suitable) elements. -/
theorem isExchangeElem_outer_inverse_tfae (a : R) :
    List.TFAE [
      Ring.IsExchangeElem a,
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a), a * x + (1 - a) * y = 1,
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        a * (x - y) - (x - y) * (1 - a * x) = 1,
      Ring.IsExchangeElem (1 - a)
    ] := by
  tfae_have 1 → 2 := by
    intro hex
    rcases Ring.isExchangeElem_iff_exists_mul.mp hex with ⟨e, r₀, s₀, he, hr₀, hs₀⟩
    let r := e * r₀
    let s := (1 - e) * s₀
    have hr : r * a = e := by dsimp only [r]; rw [mul_assoc, hr₀, he.eq]
    have hs : s * (1 - a) = 1 - e := by dsimp only [s]; rw [mul_assoc, hs₀, he.one_sub.eq]
    have h1er : (1 - e) * r = 0 := by
      dsimp only [r]; rw [← mul_assoc, he.one_sub_mul_self, zero_mul]
    have h1es : (1 - e) * s = s := by dsimp only [s]; rw [← mul_assoc, he.one_sub.eq]
    let f := a * r
    have h1f_idem : IsIdempotentElem (1 - f) := by
      rw [IsIdempotentElem]
      dsimp only [f]
      calc
        (1 - a * r) * (1 - a * r)
          = 1 - a * r - a * r + a * ((r * a) * r) := by noncomm_ring
        _ = 1 - a * r - a * r + a * (e * r) := by rw [hr]
        _ = 1 - a * r := by
            have her : e * r = r := by dsimp only [r]; rw [← mul_assoc, he.eq]
            rw [her]; noncomm_ring
    let w := 1 + a * (s - r)
    have h1f_eq : 1 - f = w * (1 - a) := by
      dsimp only [f, w]
      have h1r : 1 - r = (s - r) * (1 - a) := by
        calc
          1 - r = (e + (1 - e)) - r := by rw [add_sub_cancel]
          _ = (r * a + s * (1 - a)) - r := by rw [hr, hs]
          _ = (s - r) * (1 - a) := by noncomm_ring
      calc
        1 - a * r = (1 - a) + a * (1 - r) := by noncomm_ring
        _ = (1 - a) + a * ((s - r) * (1 - a)) := by rw [h1r]
        _ = (1 + a * (s - r)) * (1 - a) := by noncomm_ring
    have h1fw : (1 - f) * w = 1 - a * r + a * s := by
      dsimp only [f, w]
      calc
        (1 - a * r) * (1 + a * (s - r))
          = 1 - a * r + (a - a * (r * a)) * (s - r) := by noncomm_ring
        _ = 1 - a * r + a * ((1 - e) * s - (1 - e) * r) := by rw [hr]; noncomm_ring
        _ = 1 - a * r + a * s := by rw [h1es, h1er, sub_zero]
    let k := (1 - a) * ((1 - f) * w)
    have hk : IsIdempotentElem k := by
      rw [IsIdempotentElem]
      calc
        k * k = (1 - a) * (((1 - f) * (w * (1 - a))) * ((1 - f) * w)) := by
          dsimp only [k]; simp only [mul_assoc]
        _ = (1 - a) * (((1 - f) * (1 - f)) * ((1 - f) * w)) := by rw [← h1f_eq]
        _ = (1 - a) * ((1 - f) * ((1 - f) * w)) := by rw [h1f_idem.eq]
        _ = (1 - a) * (((1 - f) * (1 - f)) * w) := by rw [mul_assoc (1 - f) (1 - f) w]
        _ = k := by rw [h1f_idem.eq]
    let u₀ := (r - s) + (1 - f) * w
    let v₀ := (1 - f) * w
    have hau₀ : a * u₀ = 1 - k := by
      dsimp only [u₀]
      calc
        a * ((r - s) + (1 - f) * w)
          = (a * r - a * s) + a * ((1 - f) * w) := by noncomm_ring
        _ = (1 - (1 - f) * w) + a * ((1 - f) * w) := by rw [h1fw]; noncomm_ring
        _ = 1 - (1 - a) * ((1 - f) * w) := by noncomm_ring
        _ = 1 - k := rfl
    have h1av₀ : (1 - a) * v₀ = k := rfl
    let x := u₀ * (1 - k)
    let y := v₀ * k
    have hax : a * x = 1 - k := by
      dsimp only [x]
      rw [← mul_assoc, hau₀, hk.one_sub.eq]
    have h1ay : (1 - a) * y = k := by
      dsimp only [y]
      rw [← mul_assoc, h1av₀, hk.eq]
    refine ⟨x, ?_, y, ?_, ?_⟩
    · rw [mem_outerInverses_iff, isOuterInverse_iff]
      dsimp only [x]
      calc
        u₀ * (1 - k) * a * (u₀ * (1 - k))
          = u₀ * (1 - k) * ((a * u₀) * (1 - k)) := by simp only [mul_assoc]
        _ = u₀ * (1 - k) * ((1 - k) * (1 - k)) := by rw [hau₀]
        _ = u₀ * ((1 - k) * (1 - k)) := by rw [hk.one_sub.eq, mul_assoc, hk.one_sub.eq]
        _ = u₀ * (1 - k) := by rw [hk.one_sub.eq]
    · rw [mem_outerInverses_iff, isOuterInverse_iff]
      dsimp only [y]
      calc
        v₀ * k * (1 - a) * (v₀ * k)
          = v₀ * k * (((1 - a) * v₀) * k) := by simp only [mul_assoc]
        _ = v₀ * k * (k * k) := by rw [h1av₀]
        _ = v₀ * (k * k) := by rw [hk.eq, mul_assoc, hk.eq]
        _ = v₀ * k := by rw [hk.eq]
    · rw [hax, h1ay]
      exact sub_add_cancel 1 k
  tfae_have 2 → 3 := by
    rintro ⟨x, hx, y, hy, hsum⟩
    exact ⟨x, hx, y, hy, sylvester_of_outerInverses_sum_eq_one hx hy hsum⟩
  tfae_have 3 → 1 := by
    rintro ⟨x, hx, y, _, hsylv⟩
    have hax_idem : IsIdempotentElem (a * x) :=
      (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_left
    have hf : IsIdempotentElem (1 - a * x) := hax_idem.one_sub
    have hf_mul : (1 - a * x) * (a * x) = 0 := by
      simpa [sub_sub_cancel] using hf.mul_one_sub_self
    have h1 : a * ((x - y) * (a * x)) = a * x := by
      calc
        a * ((x - y) * (a * x))
          = (a * (x - y) - (x - y) * (1 - a * x)) * (a * x) +
              (x - y) * ((1 - a * x) * (a * x)) := by noncomm_ring
        _ = 1 * (a * x) + (x - y) * 0 := by rw [hsylv, hf_mul]
        _ = a * x := by rw [one_mul, mul_zero, add_zero]
    have h2 : (1 - a) * ((y - x) * (1 - a * x)) = 1 - a * x := by
      calc
        (1 - a) * ((y - x) * (1 - a * x))
          = (a * (x - y) - (x - y) * (1 - a * x)) * (1 - a * x) +
              (x - y) * ((1 - a * x) * (1 - a * x)) - (x - y) * (1 - a * x) := by noncomm_ring
        _ = 1 * (1 - a * x) + (x - y) * (1 - a * x) - (x - y) * (1 - a * x) := by
            rw [hsylv, hf.eq]
        _ = 1 - a * x := by noncomm_ring
    exact isExchangeElem_of_right_exchange hax_idem h1 h2
  tfae_have 1 ↔ 4 := Ring.isExchangeElem_one_sub_iff.symm
  tfae_finish

/-- Remark 32: left-handed Sylvester criterion for exchange elements via outer inverses:
`a` is an exchange element if and only if there exist `x ∈ T(a)` and `y ∈ T(1 - a)` with
`(x - y) * a - (1 - x * a) * (x - y) = 1`. -/
theorem isExchangeElem_iff_exists_outer_sylvester_left (a : R) :
    Ring.IsExchangeElem a ↔
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        (x - y) * a - (1 - x * a) * (x - y) = 1 := by
  constructor
  · intro hex
    rcases Ring.isExchangeElem_iff_exists_mul.mp hex with ⟨e, r₀, s₀, he, hr₀, hs₀⟩
    let x := e * r₀
    let y := (1 - e) * s₀
    have hxa : x * a = e := by dsimp only [x]; rw [mul_assoc, hr₀, he.eq]
    have hy1a : y * (1 - a) = 1 - e := by dsimp only [y]; rw [mul_assoc, hs₀, he.one_sub.eq]
    have hx : x ∈ outerInverses a := by
      rw [mem_outerInverses_iff, isOuterInverse_iff]
      dsimp only [x]
      calc
        e * r₀ * a * (e * r₀) = ((e * r₀) * a) * (e * r₀) := by simp only [mul_assoc]
        _ = e * (e * r₀) := by rw [hxa]
        _ = (e * e) * r₀ := (mul_assoc e e r₀).symm
        _ = e * r₀ := by rw [he.eq]
    have hy : y ∈ outerInverses (1 - a) := by
      rw [mem_outerInverses_iff, isOuterInverse_iff]
      dsimp only [y]
      calc
        (1 - e) * s₀ * (1 - a) * ((1 - e) * s₀)
          = ((1 - e) * s₀ * (1 - a)) * ((1 - e) * s₀) := by simp only [mul_assoc]
        _ = (1 - e) * ((1 - e) * s₀) := by rw [hy1a]
        _ = ((1 - e) * (1 - e)) * s₀ := (mul_assoc (1 - e) (1 - e) s₀).symm
        _ = (1 - e) * s₀ := by rw [he.one_sub.eq]
    have hex_eq : e * x = x := by dsimp only [x]; rw [← mul_assoc, he.eq]
    have h1ey : (1 - e) * y = y := by dsimp only [y]; rw [← mul_assoc, he.one_sub.eq]
    have h1ex : (1 - e) * x = 0 := by
      calc
        (1 - e) * x = x - e * x := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hex_eq.symm
    refine ⟨x, hx, y, hy, ?_⟩
    rw [hxa]
    calc
      (x - y) * a - (1 - e) * (x - y)
        = x * a - y * a - (1 - e) * x + (1 - e) * y := by noncomm_ring
      _ = e - y * a - 0 + y := by rw [hxa, h1ex, h1ey]
      _ = e + y * (1 - a) := by noncomm_ring
      _ = e + (1 - e) := by rw [hy1a]
      _ = 1 := add_sub_cancel e 1
  · rintro ⟨x, hx, y, _, hsylv⟩
    have hf : IsIdempotentElem (1 - x * a) :=
      (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_right.one_sub
    have hf_mul : (x * a) * (1 - x * a) = 0 := by
      simpa [sub_sub_cancel] using hf.one_sub_mul_self
    have h1 : ((x * a) * (x - y)) * a = x * a := by
      calc
        ((x * a) * (x - y)) * a
          = (x * a) * ((x - y) * a - (1 - x * a) * (x - y)) +
              ((x * a) * (1 - x * a)) * (x - y) := by noncomm_ring
        _ = (x * a) * 1 + 0 * (x - y) := by rw [hsylv, hf_mul]
        _ = x * a := by rw [mul_one, zero_mul, add_zero]
    have h2 : ((1 - x * a) * (y - x)) * (1 - a) = 1 - x * a := by
      calc
        ((1 - x * a) * (y - x)) * (1 - a)
          = (1 - x * a) * ((x - y) * a - (1 - x * a) * (x - y)) +
              ((1 - x * a) * (1 - x * a)) * (x - y) - (1 - x * a) * (x - y) := by noncomm_ring
        _ = (1 - x * a) * 1 + (1 - x * a) * (x - y) - (1 - x * a) * (x - y) := by
            rw [hsylv, hf.eq]
        _ = 1 - x * a := by noncomm_ring
    refine ⟨x * a, (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_right, ?_, ?_⟩
    · rw [Ideal.mem_span_singleton']
      exact ⟨(x * a) * (x - y), h1⟩
    · rw [Ideal.mem_span_singleton']
      exact ⟨(1 - x * a) * (y - x), h2⟩

/-- Corollary 33: an element `a : R` is clean if and only if there exist outer inverses
`x ∈ T(a)` and `y ∈ T(1 - a)` such that `a * x + (1 - a) * y = 1` and `x - y` is a unit. -/
theorem isCleanElem_iff_exists_outerInverses_isUnit_sub (a : R) :
    Ring.IsCleanElem a ↔
      ∃ x ∈ outerInverses a, ∃ y ∈ outerInverses (1 - a),
        a * x + (1 - a) * y = 1 ∧ IsUnit (x - y) := by
  constructor
  · rintro ⟨f, v, hf, hv, rfl⟩
    rcases hv with ⟨w, rfl⟩
    let u := w⁻¹
    have hw_eq : (w : R) = (↑u⁻¹ : R) := rfl
    let e := 1 - (↑u⁻¹ : R) * f * (u : R)
    have he : IsIdempotentElem e := by
      rw [IsIdempotentElem]
      dsimp only [e]
      calc
        (1 - (↑u⁻¹ : R) * f * (u : R)) * (1 - (↑u⁻¹ : R) * f * (u : R))
          = 1 - (↑u⁻¹ : R) * f * (u : R) - (↑u⁻¹ : R) * f * (u : R) +
              (↑u⁻¹ : R) * f * ((u : R) * (↑u⁻¹ : R)) * f * (u : R) := by noncomm_ring
        _ = 1 - (↑u⁻¹ : R) * f * (u : R) - (↑u⁻¹ : R) * f * (u : R) +
              (↑u⁻¹ : R) * (f * f) * (u : R) := by rw [u.mul_inv, mul_one]; simp only [mul_assoc]
        _ = 1 - (↑u⁻¹ : R) * f * (u : R) := by rw [hf.eq]; noncomm_ring
    have hf_eq : f = (u : R) * (1 - e) * (↑u⁻¹ : R) := by
      dsimp only [e]
      calc
        f = 1 * f * 1 := by rw [one_mul, mul_one]
        _ = ((u : R) * (↑u⁻¹ : R)) * f * ((u : R) * (↑u⁻¹ : R)) := by rw [u.mul_inv]
        _ = (u : R) * (1 - (1 - (↑u⁻¹ : R) * f * (u : R))) * (↑u⁻¹ : R) := by noncomm_ring
    let x := (u : R) * e
    let y := -(u : R) * (1 - e)
    have hxy : x - y = (u : R) := by
      dsimp only [x, y]
      noncomm_ring
    have hax : (f + (w : R)) * x = e := by
      rw [hf_eq, hw_eq]
      dsimp only [x]
      calc
        ((u : R) * (1 - e) * (↑u⁻¹ : R) + (↑u⁻¹ : R)) * ((u : R) * e)
          = (u : R) * (1 - e) * (((↑u⁻¹ : R) * (u : R)) * e) + ((↑u⁻¹ : R) * (u : R)) * e := by
            noncomm_ring
        _ = (u : R) * ((1 - e) * e) + e := by rw [u.inv_mul]; noncomm_ring
        _ = e := by rw [he.one_sub_mul_self, mul_zero, zero_add]
    have h1ay : (1 - (f + (w : R))) * y = 1 - e := by
      rw [hf_eq, hw_eq]
      dsimp only [y]
      calc
        (1 - ((u : R) * (1 - e) * (↑u⁻¹ : R) + (↑u⁻¹ : R))) * (-(u : R) * (1 - e))
          = ((u : R) * e * (↑u⁻¹ : R) - (↑u⁻¹ : R)) * (-(u : R) * (1 - e)) := by
            have h1 : 1 - (u : R) * (1 - e) * (↑u⁻¹ : R) = (u : R) * e * (↑u⁻¹ : R) := by
              calc
                1 - (u : R) * (1 - e) * (↑u⁻¹ : R)
                  = (u : R) * (↑u⁻¹ : R) - (u : R) * (1 - e) * (↑u⁻¹ : R) := by rw [u.mul_inv]
                _ = (u : R) * e * (↑u⁻¹ : R) := by noncomm_ring
            calc
              (1 - ((u : R) * (1 - e) * (↑u⁻¹ : R) + (↑u⁻¹ : R))) * (-(u : R) * (1 - e))
                = ((1 - (u : R) * (1 - e) * (↑u⁻¹ : R)) - (↑u⁻¹ : R)) * (-(u : R) * (1 - e)) := by
                  noncomm_ring
              _ = ((u : R) * e * (↑u⁻¹ : R) - (↑u⁻¹ : R)) * (-(u : R) * (1 - e)) := by rw [h1]
        _ = -((u : R) * e * (((↑u⁻¹ : R) * (u : R)) * (1 - e))) +
              ((↑u⁻¹ : R) * (u : R)) * (1 - e) := by noncomm_ring
        _ = -(u : R) * (e * (1 - e)) + (1 - e) := by rw [u.inv_mul]; noncomm_ring
        _ = 1 - e := by rw [he.mul_one_sub_self, mul_zero, zero_add]
    refine ⟨x, ?_, y, ?_, ?_, hxy ▸ u.isUnit⟩
    · rw [mem_outerInverses_iff, isOuterInverse_iff]
      calc
        x * (f + (w : R)) * x = x * ((f + (w : R)) * x) := mul_assoc x (f + (w : R)) x
        _ = ((u : R) * e) * e := by rw [hax]
        _ = (u : R) * (e * e) := mul_assoc (u : R) e e
        _ = x := by rw [he.eq]
    · rw [mem_outerInverses_iff, isOuterInverse_iff]
      calc
        y * (1 - (f + (w : R))) * y
          = y * ((1 - (f + (w : R))) * y) := mul_assoc y (1 - (f + (w : R))) y
        _ = (-(u : R) * (1 - e)) * (1 - e) := by rw [h1ay]
        _ = -(u : R) * ((1 - e) * (1 - e)) := mul_assoc (-(u : R)) (1 - e) (1 - e)
        _ = y := by rw [he.one_sub.eq]
    · rw [hax, h1ay]
      exact add_sub_cancel e 1
  · rintro ⟨x, hx, y, hy, hsum, u, hu_eq⟩
    have hsylv : a * (x - y) - (x - y) * (1 - a * x) = 1 :=
      sylvester_of_outerInverses_sum_eq_one hx hy hsum
    have ha_eq : a = (u : R) * (1 - a * x) * (↑u⁻¹ : R) + (↑u⁻¹ : R) := by
      have hau : a * (u : R) = 1 + (u : R) * (1 - a * x) := by
        rw [hu_eq]
        exact sub_eq_iff_eq_add.mp hsylv
      calc
        a = (a * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, u.mul_inv, mul_one]
        _ = (1 + (u : R) * (1 - a * x)) * (↑u⁻¹ : R) := by rw [hau]
        _ = (u : R) * (1 - a * x) * (↑u⁻¹ : R) + (↑u⁻¹ : R) := by noncomm_ring
    have he1 : IsIdempotentElem (1 - a * x) :=
      (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_left.one_sub
    have hidem : IsIdempotentElem ((u : R) * (1 - a * x) * (↑u⁻¹ : R)) := by
      rw [IsIdempotentElem]
      calc
        ((u : R) * (1 - a * x) * (↑u⁻¹ : R)) * ((u : R) * (1 - a * x) * (↑u⁻¹ : R))
          = (u : R) * (1 - a * x) * ((↑u⁻¹ : R) * (u : R)) * (1 - a * x) * (↑u⁻¹ : R) := by
            simp only [mul_assoc]
        _ = (u : R) * ((1 - a * x) * (1 - a * x)) * (↑u⁻¹ : R) := by
            rw [u.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (u : R) * (1 - a * x) * (↑u⁻¹ : R) := by rw [he1.eq]
    exact ⟨(u : R) * (1 - a * x) * (↑u⁻¹ : R), (↑u⁻¹ : R), hidem, (u⁻¹).isUnit, ha_eq⟩

end RegularityAndCleanViaOuterDifference

end Papers.arxiv_2610_20760
