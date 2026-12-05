module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import PaperLib.RingTheory.Idempotents.CleanExchange

import Mathlib.Tactic.NoncommRing

/-!
# Khurana–Lam–Nielsen Sylvester-Equation Characterizations

This module formalizes Khurana–Lam–Nielsen Theorem 2.1 (Theorem 34 in Siddique,
*Characterizations in terms of Generalized Inverses*, `arXiv:2610.20760`):

1. `isExchangeElem_iff_exists_idem_sub_mul`: `a` is an exchange (suitable) element iff there exist
   an idempotent `f` and an element `x` with `x * a - f * x = 1`.
2. `isCleanElem_iff_exists_idem_unit_sub_mul`: `a` is clean iff there exist an idempotent `f` and a
   unit `x` with `x * a - f * x = 1`.
3. `isStronglyCleanElem_iff_exists_idem_commute_sub_mul`: `a` is strongly clean iff there exist an
   idempotent `f` and an element `x` commuting with `a` such that `x * a - f * x = 1`.
-/

public section

namespace Papers.arxiv_2610_20760

universe u

section SylvesterEquations

variable {R : Type u} [Ring R]

/-- Khurana–Lam–Nielsen Theorem 2.1(i) (Theorem 34(i)): `a` is an exchange (suitable) element if
and only if there exist an idempotent `f` and an element `x` with `x * a - f * x = 1`. -/
theorem isExchangeElem_iff_exists_idem_sub_mul (a : R) :
    Ring.IsExchangeElem a ↔ ∃ f x : R, IsIdempotentElem f ∧ x * a - f * x = 1 := by
  constructor
  · intro hex
    rcases Ring.isExchangeElem_iff_exists_mul.mp hex with ⟨e, r₀, s₀, he, hr₀, hs₀⟩
    let r := e * r₀
    let s := (1 - e) * s₀
    have hr : r * a = e := by dsimp only [r]; rw [mul_assoc, hr₀, he.eq]
    have hs : s * (1 - a) = 1 - e := by dsimp only [s]; rw [mul_assoc, hs₀, he.one_sub.eq]
    have her : e * r = r := by dsimp only [r]; rw [← mul_assoc, he.eq]
    have h1es : (1 - e) * s = s := by dsimp only [s]; rw [← mul_assoc, he.one_sub.eq]
    refine ⟨1 - e, r - s, he.one_sub, ?_⟩
    calc
      (r - s) * a - (1 - e) * (r - s)
        = r * a - s * a - (r - e * r) + (1 - e) * s := by noncomm_ring
      _ = e - s * a - 0 + s := by rw [hr, her, sub_self, h1es]
      _ = e + s * (1 - a) := by noncomm_ring
      _ = e + (1 - e) := by rw [hs]
      _ = 1 := add_sub_cancel e 1
  · rintro ⟨f, x, hf, heq⟩
    have h1 : ((1 - f) * x) * a = 1 - f := by
      calc
        ((1 - f) * x) * a = (1 - f) * (x * a - f * x) + ((1 - f) * f) * x := by noncomm_ring
        _ = (1 - f) * 1 + 0 * x := by rw [heq, hf.one_sub_mul_self]
        _ = 1 - f := by rw [mul_one, zero_mul, add_zero]
    have h2 : (f * (-x)) * (1 - a) = f := by
      calc
        (f * (-x)) * (1 - a) = f * (x * a - f * x) + (f * f) * x - f * x := by noncomm_ring
        _ = f * 1 + f * x - f * x := by rw [heq, hf.eq]
        _ = f := by rw [mul_one, add_sub_cancel_right]
    refine ⟨1 - f, hf.one_sub, ?_, ?_⟩
    · rw [Ideal.mem_span_singleton']
      exact ⟨(1 - f) * x, h1⟩
    · rw [Ideal.mem_span_singleton']
      rw [sub_sub_cancel]
      exact ⟨f * (-x), h2⟩

/-- Khurana–Lam–Nielsen Theorem 2.1(ii) (Theorem 34(ii)): `a` is clean if and only if there exist
an idempotent `f` and a unit `x` with `x * a - f * x = 1`. -/
theorem isCleanElem_iff_exists_idem_unit_sub_mul (a : R) :
    Ring.IsCleanElem a ↔ ∃ f x : R, IsIdempotentElem f ∧ IsUnit x ∧ x * a - f * x = 1 := by
  constructor
  · rintro ⟨e, v, he, hv, rfl⟩
    rcases hv with ⟨w, rfl⟩
    let u := w⁻¹
    have hw_eq : (w : R) = (↑u⁻¹ : R) := rfl
    let f := (u : R) * e * (↑u⁻¹ : R)
    have hf : IsIdempotentElem f := by
      rw [IsIdempotentElem]
      dsimp only [f]
      calc
        ((u : R) * e * (↑u⁻¹ : R)) * ((u : R) * e * (↑u⁻¹ : R))
          = (u : R) * e * ((↑u⁻¹ : R) * (u : R)) * e * (↑u⁻¹ : R) := by simp only [mul_assoc]
        _ = (u : R) * (e * e) * (↑u⁻¹ : R) := by rw [u.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (u : R) * e * (↑u⁻¹ : R) := by rw [he.eq]
    refine ⟨f, (u : R), hf, u.isUnit, ?_⟩
    rw [hw_eq]
    dsimp only [f]
    calc
      (u : R) * (e + (↑u⁻¹ : R)) - (u : R) * e * (↑u⁻¹ : R) * (u : R)
        = (u : R) * e + (u : R) * (↑u⁻¹ : R) - (u : R) * e * ((↑u⁻¹ : R) * (u : R)) := by
          noncomm_ring
      _ = (u : R) * e + 1 - (u : R) * e := by rw [u.mul_inv, u.inv_mul, mul_one]
      _ = 1 := add_sub_cancel_left ((u : R) * e) 1
  · rintro ⟨f, x, hf, ⟨u, rfl⟩, heq⟩
    have ha_eq : a = (↑u⁻¹ : R) * f * (u : R) + (↑u⁻¹ : R) := by
      have hua : (u : R) * a = 1 + f * (u : R) := sub_eq_iff_eq_add.mp heq
      calc
        a = ((↑u⁻¹ : R) * (u : R)) * a := by rw [u.inv_mul, one_mul]
        _ = (↑u⁻¹ : R) * ((u : R) * a) := mul_assoc _ _ _
        _ = (↑u⁻¹ : R) * (1 + f * (u : R)) := by rw [hua]
        _ = (↑u⁻¹ : R) * f * (u : R) + (↑u⁻¹ : R) := by noncomm_ring
    have hidem : IsIdempotentElem ((↑u⁻¹ : R) * f * (u : R)) := by
      rw [IsIdempotentElem]
      calc
        ((↑u⁻¹ : R) * f * (u : R)) * ((↑u⁻¹ : R) * f * (u : R))
          = (↑u⁻¹ : R) * f * ((u : R) * (↑u⁻¹ : R)) * f * (u : R) := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * (f * f) * (u : R) := by rw [u.mul_inv, mul_one]; simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * f * (u : R) := by rw [hf.eq]
    exact ⟨(↑u⁻¹ : R) * f * (u : R), (↑u⁻¹ : R), hidem, (u⁻¹).isUnit, ha_eq⟩

/-- Khurana–Lam–Nielsen Theorem 2.1(iii) (Theorem 34(iii)): `a` is strongly clean if and only if
there exist an idempotent `f` and an element `x` commuting with `a` such that
`x * a - f * x = 1`. -/
theorem isStronglyCleanElem_iff_exists_idem_commute_sub_mul (a : R) :
    Ring.IsStronglyCleanElem a ↔
      ∃ f x : R, IsIdempotentElem f ∧ Commute x a ∧ x * a - f * x = 1 := by
  constructor
  · rintro ⟨e, v, he, hv, hcomm, rfl⟩
    rcases hv with ⟨w, rfl⟩
    let u := w⁻¹
    have hw_eq : (w : R) = (↑u⁻¹ : R) := rfl
    have hcomm_u : Commute (u : R) e :=
      (Commute.units_inv_right (u := w) hcomm).symm
    refine ⟨e, (u : R), he, ?_, ?_⟩
    · rw [hw_eq]
      exact hcomm_u.add_right (Commute.units_inv_right (u := u) (Commute.refl (u : R)))
    · rw [hw_eq]
      calc
        (u : R) * (e + (↑u⁻¹ : R)) - e * (u : R)
          = (u : R) * e + (u : R) * (↑u⁻¹ : R) - (u : R) * e := by
            rw [← hcomm_u.eq]; noncomm_ring
        _ = (u : R) * e + 1 - (u : R) * e := by rw [u.mul_inv]
        _ = 1 := add_sub_cancel_left ((u : R) * e) 1
  · rintro ⟨f, x, hf, hcomm, heq⟩
    have hfx_eq : f * x = x * a - 1 := eq_sub_iff_add_eq'.mpr (sub_eq_iff_eq_add.mp heq).symm
    have hcomm_fx_x : Commute (f * x) x := by
      rw [hfx_eq]
      exact ((Commute.refl x).mul_left hcomm.symm).sub_left (Commute.one_left x)
    have hcomm_a1_x : Commute (a - 1) x := hcomm.symm.sub_left (Commute.one_left x)
    have h1 : (a - f) * x = 1 := by
      calc
        (a - f) * x = x * a - f * x := by rw [sub_mul, hcomm.eq]
        _ = 1 := heq
    have hf_prod : f = (f * x) * (a - 1) := by
      calc
        f = f * ((a - f) * x) := by rw [h1, mul_one]
        _ = (f * a - f * f) * x := by noncomm_ring
        _ = (f * (a - 1)) * x := by rw [hf.eq]; noncomm_ring
        _ = f * ((a - 1) * x) := mul_assoc f (a - 1) x
        _ = f * (x * (a - 1)) := by rw [hcomm_a1_x.eq]
        _ = (f * x) * (a - 1) := (mul_assoc f x (a - 1)).symm
    have hcomm_f_x : Commute f x := by
      rw [hf_prod]
      exact hcomm_fx_x.mul_left hcomm_a1_x
    have h2 : x * (a - f) = 1 := by
      calc
        x * (a - f) = x * a - x * f := mul_sub x a f
        _ = x * a - f * x := by rw [hcomm_f_x.eq]
        _ = 1 := heq
    let u : Rˣ := ⟨a - f, x, h1, h2⟩
    have hcomm_f_u : Commute f (u : R) := by
      have hcomm_f_a : Commute f a := by
        have hxa1 : Commute f (x * a - 1) := by
          rw [← hfx_eq]
          exact (Commute.refl f).mul_right hcomm_f_x
        have h_eq : f * (x * a - 1) = (x * a - 1) * f := hxa1.eq
        have h_mul : x * (f * a) = x * (a * f) := by
          calc
            x * (f * a) = (x * f) * a := (mul_assoc x f a).symm
            _ = (f * x) * a := by rw [hcomm_f_x.eq]
            _ = (f * x) * a - f + f := by abel
            _ = f * (x * a - 1) + f := by noncomm_ring
            _ = (x * a - 1) * f + f := by rw [h_eq]
            _ = x * (a * f) := by noncomm_ring
        calc
          f * a = 1 * (f * a) := (one_mul _).symm
          _ = (x * (a - f)) * (f * a) := by rw [h2]
          _ = x * ((a - f) * (f * a)) := mul_assoc _ _ _
          _ = (a - f) * (x * (f * a)) := by
              have hcomm_af_x : Commute (a - f) x := hcomm.symm.sub_left hcomm_f_x
              calc
                x * ((a - f) * (f * a)) = (x * (a - f)) * (f * a) := (mul_assoc _ _ _).symm
                _ = ((a - f) * x) * (f * a) := by rw [hcomm_af_x.eq]
                _ = (a - f) * (x * (f * a)) := mul_assoc _ _ _
          _ = (a - f) * (x * (a * f)) := by rw [h_mul]
          _ = ((a - f) * x) * (a * f) := (mul_assoc _ _ _).symm
          _ = a * f := by rw [h1, one_mul]
      exact hcomm_f_a.sub_right (Commute.refl f)
    exact ⟨f, (u : R), hf, u.isUnit, hcomm_f_u, (add_sub_cancel f a).symm⟩

end SylvesterEquations

end Papers.arxiv_2610_20760
