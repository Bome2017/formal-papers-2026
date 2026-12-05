module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import Papers.arxiv_2610_20760.ExchangeAndClean

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE

/-!
# Unit-Exchange and Unit-Clean Characterizations via Outer Inverses

This module formalizes the unit-exchange and unit-clean characterizations in Section 4 (Proposition
35) of Siddique (*Characterizations in terms of Generalized Inverses*, `arXiv:2610.20760`):

1. **Definitions (`IsLeftUnitExchangeElem`, `IsRightUnitExchangeElem`, `IsUnitCleanElem`)**:
   - `IsLeftUnitExchangeElem a`: there exist an idempotent `e` and a unit `u` such that `R e ≤ R a`
     and `R (1 - e) ≤ R (a - u)`.
   - `IsRightUnitExchangeElem a`: there exist an idempotent `f` and a unit `v` such that `f R ≤ a R`
     and `(1 - f) R ≤ (a - v) R`.
   - `IsUnitCleanElem a`: `a = e * u + v` for an idempotent `e` and units `u, v` (equivalently
     `a = r + v` for a unit-regular element `r` and unit `v`,
     `isUnitCleanElem_iff_exists_unitRegular_add_unit`).
2. **Left-right symmetry and reduction to exchange
   (`isLeftUnitExchangeElem_iff_isRightUnitExchangeElem`,
   `isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_left_mul`,
   `isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul`)**:
   left and right unit-exchange coincide and are equivalent to `u * a` (or `a * u`) being an
   exchange element for some unit `u`.
3. **Outer-inverse Sylvester criteria (`isUnitExchangeElem_tfae`,
   `isUnitCleanElem_iff_exists_outerInverses_isUnit_sub`)**: outer-inverse Sylvester
   characterizations of unit-exchange and unit-clean elements.
-/

public section

namespace Papers.arxiv_2610_20760

universe u

section UnitExchangeAndUnitClean

variable {R : Type u} [Ring R]

/-- An element `a : R` is *left unit-exchange* if there exist an idempotent `e` and a unit `u`
such that `R e ≤ R a` and `R (1 - e) ≤ R (a - u)`. -/
def IsLeftUnitExchangeElem (a : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧
    Ideal.span ({e} : Set R) ≤ Ideal.span ({a} : Set R) ∧
    Ideal.span ({1 - e} : Set R) ≤ Ideal.span ({a - u} : Set R)

@[simp, grind =]
theorem isLeftUnitExchangeElem_iff (a : R) :
    IsLeftUnitExchangeElem a ↔
      ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧
        Ideal.span ({e} : Set R) ≤ Ideal.span ({a} : Set R) ∧
        Ideal.span ({1 - e} : Set R) ≤ Ideal.span ({a - u} : Set R) :=
  Iff.rfl

/-- An element `a : R` is *right unit-exchange* if there exist an idempotent `f` and a unit `v`
such that `f R ≤ a R` and `(1 - f) R ≤ (a - v) R`. -/
def IsRightUnitExchangeElem (a : R) : Prop :=
  ∃ f v : R, IsIdempotentElem f ∧ IsUnit v ∧
    Submodule.span Rᵐᵒᵖ ({f} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
    Submodule.span Rᵐᵒᵖ ({1 - f} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a - v} : Set R)

@[simp, grind =]
theorem isRightUnitExchangeElem_iff (a : R) :
    IsRightUnitExchangeElem a ↔
      ∃ f v : R, IsIdempotentElem f ∧ IsUnit v ∧
        Submodule.span Rᵐᵒᵖ ({f} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
        Submodule.span Rᵐᵒᵖ ({1 - f} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a - v} : Set R) :=
  Iff.rfl

/-- An element `a : R` is *unit-clean* if it can be written as `a = e * u + v` for an idempotent
`e` and units `u, v`. -/
def IsUnitCleanElem (a : R) : Prop :=
  ∃ e u v : R, IsIdempotentElem e ∧ IsUnit u ∧ IsUnit v ∧ a = e * u + v

@[simp, grind =]
theorem isUnitCleanElem_iff (a : R) :
    IsUnitCleanElem a ↔ ∃ e u v : R, IsIdempotentElem e ∧ IsUnit u ∧ IsUnit v ∧ a = e * u + v :=
  Iff.rfl

/-- `a` is unit-clean if and only if it is the sum of a unit-regular element and a unit. -/
theorem isUnitCleanElem_iff_exists_unitRegular_add_unit (a : R) :
    IsUnitCleanElem a ↔ ∃ r v : R, Monoid.IsUnitRegularElem r ∧ IsUnit v ∧ a = r + v := by
  constructor
  · rintro ⟨e, u, v, he, ⟨w, rfl⟩, hv, rfl⟩
    refine ⟨e * (w : R), v, ⟨w⁻¹, ?_⟩, hv, rfl⟩
    calc
      (e * (w : R)) * (↑w⁻¹ : R) * (e * (w : R))
        = e * ((w : R) * (↑w⁻¹ : R)) * (e * (w : R)) := by simp only [mul_assoc]
      _ = (e * e) * (w : R) := by rw [w.mul_inv, mul_one]; simp only [mul_assoc]
      _ = e * (w : R) := by rw [he.eq]
  · rintro ⟨r, v, ⟨w, hw⟩, hv, rfl⟩
    have he : IsIdempotentElem (r * (w : R)) := by
      rw [IsIdempotentElem]
      calc
        (r * (w : R)) * (r * (w : R)) = (r * (w : R) * r) * (w : R) := by simp only [mul_assoc]
        _ = r * (w : R) := by rw [hw]
    refine ⟨r * (w : R), (↑w⁻¹ : R), v, he, (w⁻¹).isUnit, hv, ?_⟩
    rw [mul_assoc, w.mul_inv, mul_one]

/-- Conjugation by a unit preserves `Ring.IsExchangeElem`. -/
private lemma isExchangeElem_units_conj {x : R} (u : Rˣ) (hx : Ring.IsExchangeElem x) :
    Ring.IsExchangeElem ((u : R) * x * (↑u⁻¹ : R)) := by
  rcases hx with ⟨e, he, he1, he2⟩
  rw [Ideal.mem_span_singleton'] at he1 he2
  rcases he1 with ⟨r, hr⟩
  rcases he2 with ⟨s, hs⟩
  let e' := (u : R) * e * (↑u⁻¹ : R)
  have he' : IsIdempotentElem e' := by
    rw [IsIdempotentElem]
    dsimp only [e']
    calc
      ((u : R) * e * (↑u⁻¹ : R)) * ((u : R) * e * (↑u⁻¹ : R))
        = (u : R) * e * ((↑u⁻¹ : R) * (u : R)) * e * (↑u⁻¹ : R) := by simp only [mul_assoc]
      _ = (u : R) * (e * e) * (↑u⁻¹ : R) := by rw [u.inv_mul, mul_one]; simp only [mul_assoc]
      _ = (u : R) * e * (↑u⁻¹ : R) := by rw [he.eq]
  refine ⟨e', he', ?_, ?_⟩
  · rw [Ideal.mem_span_singleton']
    refine ⟨(u : R) * r * (↑u⁻¹ : R), ?_⟩
    dsimp only [e']
    calc
      ((u : R) * r * (↑u⁻¹ : R)) * ((u : R) * x * (↑u⁻¹ : R))
        = (u : R) * r * ((↑u⁻¹ : R) * (u : R)) * x * (↑u⁻¹ : R) := by simp only [mul_assoc]
      _ = (u : R) * (r * x) * (↑u⁻¹ : R) := by rw [u.inv_mul, mul_one]; simp only [mul_assoc]
      _ = (u : R) * e * (↑u⁻¹ : R) := by rw [hr]
  · rw [Ideal.mem_span_singleton']
    refine ⟨(u : R) * s * (↑u⁻¹ : R), ?_⟩
    dsimp only [e']
    have h1 : 1 - (u : R) * e * (↑u⁻¹ : R) = (u : R) * (1 - e) * (↑u⁻¹ : R) := by
      calc
        1 - (u : R) * e * (↑u⁻¹ : R)
          = (u : R) * (↑u⁻¹ : R) - (u : R) * e * (↑u⁻¹ : R) := by rw [u.mul_inv]
        _ = (u : R) * (1 - e) * (↑u⁻¹ : R) := by noncomm_ring
    have h2 : 1 - (u : R) * x * (↑u⁻¹ : R) = (u : R) * (1 - x) * (↑u⁻¹ : R) := by
      calc
        1 - (u : R) * x * (↑u⁻¹ : R)
          = (u : R) * (↑u⁻¹ : R) - (u : R) * x * (↑u⁻¹ : R) := by rw [u.mul_inv]
        _ = (u : R) * (1 - x) * (↑u⁻¹ : R) := by noncomm_ring
    rw [h1, h2]
    calc
      ((u : R) * s * (↑u⁻¹ : R)) * ((u : R) * (1 - x) * (↑u⁻¹ : R))
        = (u : R) * s * ((↑u⁻¹ : R) * (u : R)) * (1 - x) * (↑u⁻¹ : R) := by simp only [mul_assoc]
      _ = (u : R) * (s * (1 - x)) * (↑u⁻¹ : R) := by rw [u.inv_mul, mul_one]; simp only [mul_assoc]
      _ = (u : R) * (1 - e) * (↑u⁻¹ : R) := by rw [hs]

/-- `a` is left unit-exchange if and only if `u * a` is an exchange element for some unit `u`. -/
theorem isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_left_mul (a : R) :
    IsLeftUnitExchangeElem a ↔ ∃ u : R, IsUnit u ∧ Ring.IsExchangeElem (u * a) := by
  constructor
  · rintro ⟨e, v, he, ⟨w, rfl⟩, he1, he2⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton'] at he1 he2
    rcases he1 with ⟨r, hr⟩
    rcases he2 with ⟨s, hs⟩
    let e' := (w : R) * e * (↑w⁻¹ : R)
    have he' : IsIdempotentElem e' := by
      rw [IsIdempotentElem]
      dsimp only [e']
      calc
        ((w : R) * e * (↑w⁻¹ : R)) * ((w : R) * e * (↑w⁻¹ : R))
          = (w : R) * e * ((↑w⁻¹ : R) * (w : R)) * e * (↑w⁻¹ : R) := by simp only [mul_assoc]
        _ = (w : R) * (e * e) * (↑w⁻¹ : R) := by rw [w.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (w : R) * e * (↑w⁻¹ : R) := by rw [he.eq]
    have hex_right : Ring.IsExchangeElem (a * (↑w⁻¹ : R)) := by
      refine ⟨e', he', ?_, ?_⟩
      · rw [Ideal.mem_span_singleton']
        refine ⟨(w : R) * r, ?_⟩
        dsimp only [e']
        calc
          ((w : R) * r) * (a * (↑w⁻¹ : R)) = (w : R) * (r * a) * (↑w⁻¹ : R) := by
            simp only [mul_assoc]
          _ = (w : R) * e * (↑w⁻¹ : R) := by rw [hr]
      · rw [Ideal.mem_span_singleton']
        refine ⟨-(w : R) * s, ?_⟩
        dsimp only [e']
        have h1 : 1 - (w : R) * e * (↑w⁻¹ : R) = (w : R) * (1 - e) * (↑w⁻¹ : R) := by
          calc
            1 - (w : R) * e * (↑w⁻¹ : R)
              = (w : R) * (↑w⁻¹ : R) - (w : R) * e * (↑w⁻¹ : R) := by rw [w.mul_inv]
            _ = (w : R) * (1 - e) * (↑w⁻¹ : R) := by noncomm_ring
        rw [h1, ← hs]
        calc
          (-(w : R) * s) * (1 - a * (↑w⁻¹ : R))
            = (w : R) * s * (a * (↑w⁻¹ : R) - (w : R) * (↑w⁻¹ : R)) := by
              rw [w.mul_inv]; noncomm_ring
          _ = (w : R) * (s * (a - (w : R))) * (↑w⁻¹ : R) := by noncomm_ring
    have hex_left : Ring.IsExchangeElem ((↑w⁻¹ : R) * a) := by
      have hconj :
          (↑w⁻¹ : R) * (a * (↑w⁻¹ : R)) * (↑(w⁻¹)⁻¹ : R) = (↑w⁻¹ : R) * a := by
        simp only [inv_inv, mul_assoc, w.inv_mul, mul_one]
      rw [← hconj]
      exact isExchangeElem_units_conj w⁻¹ hex_right
    exact ⟨(↑w⁻¹ : R), (w⁻¹).isUnit, hex_left⟩
  · rintro ⟨u, ⟨w, rfl⟩, hex⟩
    rcases Ring.isExchangeElem_iff_exists_mul.mp hex with ⟨e, r, s, he, hr, hs⟩
    refine ⟨e, (↑w⁻¹ : R), he, (w⁻¹).isUnit, ?_, ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
      refine ⟨r * (w : R), ?_⟩
      rw [mul_assoc, hr]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
      refine ⟨-s * (w : R), ?_⟩
      calc
        (-s * (w : R)) * (a - (↑w⁻¹ : R))
          = s * ((w : R) * (↑w⁻¹ : R) - (w : R) * a) := by noncomm_ring
        _ = s * (1 - (w : R) * a) := by rw [w.mul_inv]
        _ = 1 - e := hs

/-- `a` is left unit-exchange if and only if `a * u` is an exchange element for some unit `u`. -/
theorem isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul (a : R) :
    IsLeftUnitExchangeElem a ↔ ∃ u : R, IsUnit u ∧ Ring.IsExchangeElem (a * u) := by
  rw [isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_left_mul]
  constructor
  · rintro ⟨u, ⟨w, rfl⟩, hex⟩
    have hconj : (↑w⁻¹ : R) * ((w : R) * a) * (↑(w⁻¹)⁻¹ : R) = a * (w : R) := by
      simp only [inv_inv, ← mul_assoc, w.inv_mul, one_mul]
    exact ⟨(w : R), w.isUnit, hconj ▸ isExchangeElem_units_conj w⁻¹ hex⟩
  · rintro ⟨u, ⟨w, rfl⟩, hex⟩
    have hconj : (w : R) * (a * (w : R)) * (↑w⁻¹ : R) = (w : R) * a := by
      simp only [mul_assoc, w.mul_inv, mul_one]
    exact ⟨(w : R), w.isUnit, hconj ▸ isExchangeElem_units_conj w hex⟩

/-- Right unit-exchange characterization via exchange of `a * u` for a unit `u`. -/
private lemma isRightUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul (a : R) :
    IsRightUnitExchangeElem a ↔ ∃ u : R, IsUnit u ∧ Ring.IsExchangeElem (a * u) := by
  constructor
  · rintro ⟨f, v, hf, ⟨w, rfl⟩, hf1, hf2⟩
    rw [span_singleton_right_le_iff] at hf1 hf2
    rcases hf1 with ⟨r, hr⟩
    rcases hf2 with ⟨s, hs⟩
    have hright : ∃ h r' s' : R, IsIdempotentElem h ∧
        (a * (↑w⁻¹ : R)) * r' = h ∧ (1 - a * (↑w⁻¹ : R)) * s' = 1 - h := by
      refine ⟨f, (w : R) * r, -(w : R) * s, hf, ?_, ?_⟩
      · calc
          (a * (↑w⁻¹ : R)) * ((w : R) * r) = a * ((↑w⁻¹ : R) * (w : R)) * r := by
            simp only [mul_assoc]
          _ = a * r := by rw [w.inv_mul, mul_one]
          _ = f := hr.symm
      · calc
          (1 - a * (↑w⁻¹ : R)) * (-(w : R) * s)
            = (a * (↑w⁻¹ : R) - (w : R) * (↑w⁻¹ : R)) * ((w : R) * s) := by
              rw [w.mul_inv]; noncomm_ring
          _ = (a - (w : R)) * (((↑w⁻¹ : R) * (w : R)) * s) := by noncomm_ring
          _ = (a - (w : R)) * s := by rw [w.inv_mul, one_mul]
          _ = 1 - f := hs.symm
    rcases hright with ⟨h, r', s', hh, har', h1as'⟩
    have hex_left : Ring.IsExchangeElem (a * (↑w⁻¹ : R)) := by
      have h12 :
          Ring.IsExchangeElem (a * (↑w⁻¹ : R)) ↔
            ∃ x ∈ outerInverses (a * (↑w⁻¹ : R)),
              ∃ y ∈ outerInverses (1 - a * (↑w⁻¹ : R)),
                (a * (↑w⁻¹ : R)) * x + (1 - a * (↑w⁻¹ : R)) * y = 1 :=
        (isExchangeElem_outer_inverse_tfae (a * (↑w⁻¹ : R))).out 1 2
      refine h12.mpr ⟨r' * h, ?_, s' * (1 - h), ?_, ?_⟩
      · rw [mem_outerInverses_iff, isOuterInverse_iff]
        calc
          r' * h * (a * (↑w⁻¹ : R)) * (r' * h)
            = r' * (h * ((a * (↑w⁻¹ : R)) * r')) * h := by simp only [mul_assoc]
          _ = r' * (h * h) * h := by rw [har']
          _ = r' * ((h * h) * h) := by simp only [mul_assoc]
          _ = r' * h := by rw [hh.eq, hh.eq]
      · rw [mem_outerInverses_iff, isOuterInverse_iff]
        calc
          s' * (1 - h) * (1 - a * (↑w⁻¹ : R)) * (s' * (1 - h))
            = s' * ((1 - h) * ((1 - a * (↑w⁻¹ : R)) * s')) * (1 - h) := by simp only [mul_assoc]
          _ = s' * ((1 - h) * (1 - h)) * (1 - h) := by rw [h1as']
          _ = s' * (((1 - h) * (1 - h)) * (1 - h)) := by simp only [mul_assoc]
          _ = s' * (1 - h) := by rw [hh.one_sub.eq, hh.one_sub.eq]
      · calc
          (a * (↑w⁻¹ : R)) * (r' * h) + (1 - a * (↑w⁻¹ : R)) * (s' * (1 - h))
            = ((a * (↑w⁻¹ : R)) * r') * h + ((1 - a * (↑w⁻¹ : R)) * s') * (1 - h) := by
              simp only [mul_assoc]
          _ = h * h + (1 - h) * (1 - h) := by rw [har', h1as']
          _ = h + (1 - h) := by rw [hh.eq, hh.one_sub.eq]
          _ = 1 := add_sub_cancel h 1
    exact ⟨(↑w⁻¹ : R), (w⁻¹).isUnit, hex_left⟩
  · rintro ⟨u, ⟨w, rfl⟩, hex⟩
    have h12 :
        Ring.IsExchangeElem (a * (w : R)) ↔
          ∃ x ∈ outerInverses (a * (w : R)),
            ∃ y ∈ outerInverses (1 - a * (w : R)),
              (a * (w : R)) * x + (1 - a * (w : R)) * y = 1 :=
      (isExchangeElem_outer_inverse_tfae (a * (w : R))).out 1 2
    obtain ⟨x, hx, y, hy, hsum⟩ := h12.mp hex
    let f := (a * (w : R)) * x
    have hf : IsIdempotentElem f :=
      (mem_outerInverses_iff.mp hx).isIdempotentElem_mul_left
    have h1f : (1 - a * (w : R)) * y = 1 - f := (sub_eq_iff_eq_add'.mpr hsum.symm).symm
    refine ⟨f, (↑w⁻¹ : R), hf, (w⁻¹).isUnit, ?_, ?_⟩
    · rw [span_singleton_right_le_iff]
      exact ⟨(w : R) * x, mul_assoc a (w : R) x⟩
    · rw [span_singleton_right_le_iff]
      refine ⟨-(w : R) * y, ?_⟩
      calc
        1 - f = (1 - a * (w : R)) * y := h1f.symm
        _ = (↑w⁻¹ : R) * ((w : R) * y) - a * ((w : R) * y) := by
            rw [← mul_assoc (↑w⁻¹ : R) (w : R) y, w.inv_mul, one_mul]
            noncomm_ring
        _ = (a - (↑w⁻¹ : R)) * (-(w : R) * y) := by noncomm_ring

/-- Symmetry of left and right unit-exchange elements (Section 4):
`a` is left unit-exchange if and only if `a` is right unit-exchange. -/
theorem isLeftUnitExchangeElem_iff_isRightUnitExchangeElem (a : R) :
    IsLeftUnitExchangeElem a ↔ IsRightUnitExchangeElem a := by
  rw [isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul,
    isRightUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul]

/-- Proposition 35 (unit-exchange equivalences): outer-inverse Sylvester characterizations of
unit-exchange elements. -/
theorem isUnitExchangeElem_tfae (a : R) :
    List.TFAE [
      IsLeftUnitExchangeElem a,
      ∃ u : R, IsUnit u ∧ ∃ r ∈ outerInverses (u * a), ∃ s ∈ outerInverses (1 - u * a),
        (r - s) * (u * a) - (1 - r * (u * a)) * (r - s) = 1,
      ∃ u : R, IsUnit u ∧ ∃ r ∈ outerInverses (a * u), ∃ s ∈ outerInverses (1 - a * u),
        (a * u) * (r - s) - (r - s) * (1 - (a * u) * r) = 1,
      IsRightUnitExchangeElem a
    ] := by
  tfae_have 1 → 2 := by
    intro hlu
    obtain ⟨u, hu, hex⟩ :=
      (isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_left_mul a).mp hlu
    obtain ⟨r, hr, s, hs, hsylv⟩ := (isExchangeElem_iff_exists_outer_sylvester_left (u * a)).mp hex
    exact ⟨u, hu, r, hr, s, hs, hsylv⟩
  tfae_have 2 → 1 := by
    rintro ⟨u, hu, r, hr, s, hs, hsylv⟩
    have hex : Ring.IsExchangeElem (u * a) :=
      (isExchangeElem_iff_exists_outer_sylvester_left (u * a)).mpr ⟨r, hr, s, hs, hsylv⟩
    exact (isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_left_mul a).mpr ⟨u, hu, hex⟩
  tfae_have 1 → 3 := by
    intro hlu
    obtain ⟨u, hu, hex⟩ := (isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul a).mp hlu
    have h13 :
        Ring.IsExchangeElem (a * u) ↔
          ∃ r ∈ outerInverses (a * u), ∃ s ∈ outerInverses (1 - a * u),
            (a * u) * (r - s) - (r - s) * (1 - (a * u) * r) = 1 :=
      (isExchangeElem_outer_inverse_tfae (a * u)).out 1 3
    obtain ⟨r, hr, s, hs, hsylv⟩ := h13.mp hex
    exact ⟨u, hu, r, hr, s, hs, hsylv⟩
  tfae_have 3 → 1 := by
    rintro ⟨u, hu, r, hr, s, hs, hsylv⟩
    have h13 :
        Ring.IsExchangeElem (a * u) ↔
          ∃ r ∈ outerInverses (a * u), ∃ s ∈ outerInverses (1 - a * u),
            (a * u) * (r - s) - (r - s) * (1 - (a * u) * r) = 1 :=
      (isExchangeElem_outer_inverse_tfae (a * u)).out 1 3
    exact (isLeftUnitExchangeElem_iff_exists_isUnit_isExchangeElem_mul a).mpr
      ⟨u, hu, h13.mpr ⟨r, hr, s, hs, hsylv⟩⟩
  tfae_have 1 ↔ 4 := isLeftUnitExchangeElem_iff_isRightUnitExchangeElem a
  tfae_finish

/-- Proposition 35 (unit-clean characterization): `a` is unit-clean if and only if there exist a
unit `u` and outer inverses `r ∈ T(a * u)`, `s ∈ T(1 - a * u)` with
`(a * u) * r + (1 - a * u) * s = 1` and `IsUnit (r - s)`. -/
theorem isUnitCleanElem_iff_exists_outerInverses_isUnit_sub (a : R) :
    IsUnitCleanElem a ↔
      ∃ u : R, IsUnit u ∧ ∃ r ∈ outerInverses (a * u), ∃ s ∈ outerInverses (1 - a * u),
        (a * u) * r + (1 - a * u) * s = 1 ∧ IsUnit (r - s) := by
  have hclean_iff : IsUnitCleanElem a ↔ ∃ u : R, IsUnit u ∧ Ring.IsCleanElem (a * u) := by
    constructor
    · rintro ⟨e, u, v, he, ⟨w, rfl⟩, ⟨z, rfl⟩, rfl⟩
      refine ⟨(↑w⁻¹ : R), (w⁻¹).isUnit, e, (z : R) * (↑w⁻¹ : R), he, (z * w⁻¹).isUnit, ?_⟩
      calc
        (e * (w : R) + (z : R)) * (↑w⁻¹ : R)
          = e * ((w : R) * (↑w⁻¹ : R)) + (z : R) * (↑w⁻¹ : R) := by noncomm_ring
        _ = e + (z : R) * (↑w⁻¹ : R) := by rw [w.mul_inv, mul_one]
    · rintro ⟨u, ⟨w, rfl⟩, e, v, he, hv, hau⟩
      refine ⟨e, (↑w⁻¹ : R), v * (↑w⁻¹ : R), he, (w⁻¹).isUnit, hv.mul (w⁻¹).isUnit, ?_⟩
      calc
        a = (a * (w : R)) * (↑w⁻¹ : R) := by rw [mul_assoc, w.mul_inv, mul_one]
        _ = (e + v) * (↑w⁻¹ : R) := by rw [hau]
        _ = e * (↑w⁻¹ : R) + v * (↑w⁻¹ : R) := add_mul e v (↑w⁻¹ : R)
  rw [hclean_iff]
  simp only [isCleanElem_iff_exists_outerInverses_isUnit_sub]

end UnitExchangeAndUnitClean

end Papers.arxiv_2610_20760
