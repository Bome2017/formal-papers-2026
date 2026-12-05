module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import Papers.arxiv_2610_20760.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Refinement of Regular Outer-Inverse Parametrizations and the Minus Partial Order

This module formalizes:

1. **Refined parametrizations of `outerInverses a` and `reflexiveInverses a`** for a von Neumann
   regular element `a` with inner inverse `z`: the refined form eliminating `idemLeftFactor`
   (`outerInverses_regular_eq_refined`, `reflexiveInverses_regular_eq_refined`) together with
   Lee–Lin's four-parameter representation (`outerInverses_regular_eq`,
   `reflexiveInverses_regular_eq`).
2. **The minus (natural) partial order `MinusLe`** on von Neumann regular elements, including
   reflexivity, antisymmetry, transitivity, and the five-way characterization (`minusLe_tfae`).
3. **Reflexive domination of outer inverses**: Bapat–Jain–Prasad–Raj's existence theorem
   (`exists_mem_reflexiveInverses_minusLe`) and the explicit two-parameter family `{x_{s, k}}`
   whose differences `x_{s, k} - x` share a common inner inverse and satisfy
   `MinusLe (x_{s, k} - x) x_{s, k}` (`outer_inverse_refinement_family`).

## Main declarations

- `outerInverses_regular_eq_refined`, `reflexiveInverses_regular_eq_refined`.
- `outerInverses_regular_eq`, `reflexiveInverses_regular_eq`.
- `MinusLe`, `MinusLe.refl`, `MinusLe.antisymm`, `MinusLe.trans`, `minusLe_tfae`.
- `exists_mem_reflexiveInverses_minusLe`, `outer_inverse_refinement_family`.
-/

public section

namespace Papers.arxiv_2610_20760

/-! ### 1. Refined Parametrizations for Von Neumann Regular Elements -/

section RegularParametrization

variable {R : Type*} [Ring R]

private lemma mul_inner_add_one_sub_mul {a z : R} (hz : z ∈ innerInverses a) (r : R) :
    a * (z + (1 - z * a) * r) = a * z := by
  calc
    a * (z + (1 - z * a) * r) = a * z + (a - a * z * a) * r := by noncomm_ring
    _ = a * z := by rw [hz.eq]; noncomm_ring

private lemma isIdempotentElem_mul_inner {a z : R} (hz : z ∈ innerInverses a) :
    IsIdempotentElem (a * z) :=
  IsInnerInverse.isIdempotentElem_mul_right hz

/-- Refined parametrization of `outerInverses a` for a von Neumann regular element `a` with
inner inverse `z`:
`T(a) = {(z + (1 - z*a)*r) * g * idemRightFactor (a*z) y | r, y ∈ R, g² = g ∈ (a*z)R(a*z)}`. -/
theorem outerInverses_regular_eq_refined {a z : R} (hz : z ∈ innerInverses a) :
    outerInverses a =
      {x : R | ∃ r y g : R, IsIdempotentElem g ∧ (∃ t : R, g = (a * z) * t * (a * z)) ∧
        x = (z + (1 - z * a) * r) * g * idemRightFactor (a * z) y} := by
  let e := a * z
  have he : IsIdempotentElem e := isIdempotentElem_mul_inner hz
  ext x
  simp only [mem_outerInverses_iff, isOuterInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨x, a * x, a * x * e, ?_, ⟨a * x, ?_⟩, ?_⟩
    · rw [IsIdempotentElem]
      calc
        (a * x * e) * (a * x * e) = a * x * (a * z * a) * x * e := by
          dsimp only [e]; simp only [mul_assoc]
        _ = a * (x * a * x) * e := by rw [hz.eq]; simp only [mul_assoc]
        _ = a * x * e := by rw [hx]
    · dsimp only [e]
      calc
        a * x * (a * z) = ((a * z * a) * x) * (a * z) := by rw [hz.eq]
        _ = (a * z) * (a * x) * (a * z) := by simp only [mul_assoc]
    · have h1 : (z + (1 - z * a) * x) * (a * x * e) = x * e := by
        calc
          (z + (1 - z * a) * x) * (a * x * e)
            = z * a * x * e + (x * a * x) * e - z * a * (x * a * x) * e := by noncomm_ring
          _ = z * a * x * e + x * e - z * a * x * e := by rw [hx]
          _ = x * e := by noncomm_ring
      rw [h1, idemRightFactor_def]
      calc
        x = x * e + x * (1 - e) := by noncomm_ring
        _ = x * e + (x * a * x) * (1 - e) := by rw [hx]
        _ = x * e + (x * (a * z * a) * x) * (1 - e) := by rw [hz.eq]
        _ = x * e + (x * (a * z)) * (a * x) * (1 - e) := by simp only [mul_assoc]
        _ = (x * e) * (1 + e * (a * x) * (1 - e)) := by
          dsimp only [e]
          calc
            x * (a * z) + (x * (a * z)) * (a * x) * (1 - a * z)
              = x * (a * z) + x * ((a * z) * (a * z)) * (a * x) * (1 - a * z) := by
                rw [he.eq]
            _ = (x * (a * z)) * (1 + (a * z) * (a * x) * (1 - a * z)) := by noncomm_ring
  · rintro ⟨r, y, g, hg, ⟨t, rfl⟩, rfl⟩
    have hge : (e * t * e) * e = e * t * e := by simp only [mul_assoc, he.eq]
    calc
      ((z + (1 - z * a) * r) * (e * t * e) * idemRightFactor e y) * a *
          ((z + (1 - z * a) * r) * (e * t * e) * idemRightFactor e y)
        = (z + (1 - z * a) * r) * (e * t * e) * idemRightFactor e y *
            (a * (z + (1 - z * a) * r)) * (e * t * e) * idemRightFactor e y := by
          simp only [mul_assoc]
      _ = (z + (1 - z * a) * r) * (e * t * e) * (idemRightFactor e y * e) *
            (e * t * e) * idemRightFactor e y := by
          rw [mul_inner_add_one_sub_mul hz r]; dsimp only [e]; simp only [mul_assoc]
      _ = (z + (1 - z * a) * r) * ((e * t * e) * e) * (e * t * e) * idemRightFactor e y := by
          rw [idemRightFactor_mul_of_idem he y]; simp only [mul_assoc]
      _ = (z + (1 - z * a) * r) * ((e * t * e) * (e * t * e)) * idemRightFactor e y := by
          rw [hge]; simp only [mul_assoc]
      _ = (z + (1 - z * a) * r) * (e * t * e) * idemRightFactor e y := by rw [hg.eq]

/-- Refined parametrization of `reflexiveInverses a` for a von Neumann regular element `a` with
inner inverse `z`:
`Ref(a) = {(z + (1 - z * a) * r) * (a * z) * idemRightFactor (a * z) y | r, y ∈ R}`. -/
theorem reflexiveInverses_regular_eq_refined {a z : R} (hz : z ∈ innerInverses a) :
    reflexiveInverses a =
      {x : R | ∃ r y : R, x = (z + (1 - z * a) * r) * (a * z) * idemRightFactor (a * z) y} := by
  let e := a * z
  have he : IsIdempotentElem e := isIdempotentElem_mul_inner hz
  ext x
  simp only [mem_reflexiveInverses_iff, isSemigroupInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx_out, hx_in⟩ ↦ ?_, ?_⟩
  · refine ⟨x, a * x, ?_⟩
    have hg : a * x * e = e := by
      dsimp only [e]
      calc
        a * x * (a * z) = (a * x * a) * z := (mul_assoc (a * x) a z).symm
        _ = a * z := by rw [hx_out]
    have h1 : (z + (1 - z * a) * x) * e = x * e := by
      calc
        (z + (1 - z * a) * x) * e = (z + (1 - z * a) * x) * (a * x * e) := by rw [hg]
        _ = z * a * x * e + (x * a * x) * e - z * a * (x * a * x) * e := by noncomm_ring
        _ = z * a * x * e + x * e - z * a * x * e := by rw [hx_in]
        _ = x * e := by noncomm_ring
    rw [h1, idemRightFactor_def]
    calc
      x = x * e + x * (1 - e) := by noncomm_ring
      _ = x * e + (x * a * x) * (1 - e) := by rw [hx_in]
      _ = x * e + (x * (a * z * a) * x) * (1 - e) := by rw [hz.eq]
      _ = x * e + (x * (a * z)) * (a * x) * (1 - e) := by simp only [mul_assoc]
      _ = (x * e) * (1 + e * (a * x) * (1 - e)) := by
        dsimp only [e]
        calc
          x * (a * z) + (x * (a * z)) * (a * x) * (1 - a * z)
            = x * (a * z) + x * ((a * z) * (a * z)) * (a * x) * (1 - a * z) := by
              rw [he.eq]
          _ = (x * (a * z)) * (1 + (a * z) * (a * x) * (1 - a * z)) := by noncomm_ring
  · rintro ⟨r, y, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        a * ((z + (1 - z * a) * r) * e * idemRightFactor e y) * a
          = (a * (z + (1 - z * a) * r)) * e * (idemRightFactor e y * a) := by
            simp only [mul_assoc]
        _ = e * e * (idemRightFactor e y * (a * z * a)) := by
            rw [mul_inner_add_one_sub_mul hz r, hz.eq]
        _ = e * e * ((idemRightFactor e y * e) * a) := by
            dsimp only [e]; simp only [mul_assoc]
        _ = e * (e * e) * a := by
            rw [idemRightFactor_mul_of_idem he y]; simp only [mul_assoc]
        _ = a * z * a := by rw [he.eq, he.eq]
        _ = a := hz.eq
    · have hmem : (z + (1 - z * a) * r) * e * idemRightFactor e y ∈ outerInverses a := by
        rw [outerInverses_regular_eq_refined hz]
        refine ⟨r, y, e, he, ⟨1, ?_⟩, rfl⟩
        calc
          e = e * e := he.eq.symm
          _ = e * 1 * e := by rw [mul_one]
      exact hmem.eq

/-- Lee–Lin parametrization of `outerInverses a` for a von Neumann regular element `a` with
inner inverse `z`. -/
theorem outerInverses_regular_eq {a z : R} (hz : z ∈ innerInverses a) :
    outerInverses a =
      {x : R | ∃ r s y g : R, IsIdempotentElem g ∧ (∃ t : R, g = (a * z) * t * (a * z)) ∧
        x = (z + (1 - z * a) * r) * idemLeftFactor (a * z) s * g *
          idemRightFactor (a * z) y} := by
  let e := a * z
  have he : IsIdempotentElem e := isIdempotentElem_mul_inner hz
  ext x
  rw [outerInverses_regular_eq_refined hz]
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, y, g, hg, hgt, rfl⟩
    refine ⟨r, 0, y, g, hg, hgt, ?_⟩
    rw [idemLeftFactor_def]
    simp only [mul_zero, zero_mul, add_zero, mul_one]
  · rintro ⟨r, s, y, g, hg, hgt, rfl⟩
    refine ⟨r + z * s * e + r * (1 - e) * s * e, y, g, hg, hgt, ?_⟩
    rw [idemLeftFactor_def]
    have h1 : (z + (1 - z * a) * r) * (1 + (1 - e) * s * e) =
        z + (1 - z * a) * (r + z * s * e + r * (1 - e) * s * e) := by
      dsimp only [e]
      noncomm_ring
    rw [h1]

/-- Lee–Lin parametrization of `reflexiveInverses a` for a von Neumann regular element `a` with
inner inverse `z`. -/
theorem reflexiveInverses_regular_eq {a z : R} (hz : z ∈ innerInverses a) :
    reflexiveInverses a =
      {x : R | ∃ r s y : R,
        x = (z + (1 - z * a) * r) * idemLeftFactor (a * z) s * (a * z) *
          idemRightFactor (a * z) y} := by
  let e := a * z
  ext x
  rw [reflexiveInverses_regular_eq_refined hz]
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, y, rfl⟩
    refine ⟨r, 0, y, ?_⟩
    rw [idemLeftFactor_def]
    simp only [mul_zero, zero_mul, add_zero, mul_one]
  · rintro ⟨r, s, y, rfl⟩
    refine ⟨r + z * s * e + r * (1 - e) * s * e, y, ?_⟩
    rw [idemLeftFactor_def]
    have h1 : (z + (1 - z * a) * r) * (1 + (1 - e) * s * e) =
        z + (1 - z * a) * (r + z * s * e + r * (1 - e) * s * e) := by
      dsimp only [e]
      noncomm_ring
    rw [h1]

end RegularParametrization

/-! ### 2. The Minus (Natural) Partial Order -/

section MinusOrder

variable {R : Type*} [Ring R]

/-- The Hartwig–Nambooripad *minus partial order* `a ≤⁻ b` on von Neumann regular elements of a
ring `R`: both `a` and `b` are von Neumann regular and there exists `x ∈ I(a)` with `a * x = b * x`
and `x * a = x * b`. -/
def MinusLe (a b : R) : Prop :=
  IsVonNeumannRegularElem a ∧ IsVonNeumannRegularElem b ∧
    ∃ x : R, x ∈ innerInverses a ∧ a * x = b * x ∧ x * a = x * b

/-- Unfolding equivalence for `MinusLe`. -/
@[grind =] theorem minusLe_iff {a b : R} :
    MinusLe a b ↔ IsVonNeumannRegularElem a ∧ IsVonNeumannRegularElem b ∧
      ∃ x : R, x ∈ innerInverses a ∧ a * x = b * x ∧ x * a = x * b := Iff.rfl

/-- Reflexivity of `MinusLe` on von Neumann regular elements. -/
theorem MinusLe.refl {a : R} (ha : IsVonNeumannRegularElem a) : MinusLe a a := by
  rcases ha with ⟨x, hx⟩
  exact ⟨⟨x, hx⟩, ⟨x, hx⟩, x, hx, rfl, rfl⟩

/-- Antisymmetry of `MinusLe`. -/
theorem MinusLe.antisymm {a b : R} (hab : MinusLe a b) (hba : MinusLe b a) : a = b := by
  rcases hab with ⟨_, _, x, hx, hax, hxa⟩
  rcases hba with ⟨_, _, y, hy, hby, hya⟩
  have haya : a * y * a = b := by
    calc
      a * y * a = (a * y) * a := rfl
      _ = (b * y) * a := by rw [← hby]
      _ = b * (y * a) := mul_assoc b y a
      _ = b * (y * b) := by rw [hya]
      _ = b * y * b := (mul_assoc b y b).symm
      _ = b := hy.eq
  calc
    a = a * x * a := hx.eq.symm
    _ = a * (x * a) := mul_assoc a x a
    _ = a * (x * b) := by rw [hxa]
    _ = (a * x) * b := (mul_assoc a x b).symm
    _ = (a * x) * (a * y * a) := by rw [haya]
    _ = (a * x * a) * (y * a) := by simp only [mul_assoc]
    _ = a * (y * a) := by rw [hx.eq]
    _ = a * (y * b) := by rw [hya]
    _ = (a * y) * b := (mul_assoc a y b).symm
    _ = (b * y) * b := by rw [← hby]
    _ = b := hy.eq

/-- Five-way characterization of the minus partial order `MinusLe a b` (Theorem 11). -/
theorem minusLe_tfae {a b : R} (ha : IsVonNeumannRegularElem a)
    (hb : IsVonNeumannRegularElem b) :
    List.TFAE [
      MinusLe a b,
      ∃ xr : R, xr ∈ reflexiveInverses a ∧ a = a * xr * a ∧ a = b * xr * a ∧ a = a * xr * b,
      ∃ xr : R, xr ∈ reflexiveInverses a ∧ a * xr = b * xr ∧ xr * a = xr * b,
      ∃ e f : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧ a = e * b ∧ a = b * f,
      ∃ aPlus s : R, aPlus ∈ reflexiveInverses a ∧
        b = a + (1 - a * aPlus) * s * (1 - aPlus * a)
    ] := by
  tfae_have 1 → 3 := by
    rintro ⟨_, _, x, hx, hax, hxa⟩
    refine ⟨x * a * x, mem_reflexiveInverses_mul_self_of_mem_innerInverses hx, ?_, ?_⟩
    · calc
        a * (x * a * x) = (a * x) * a * x := by simp only [mul_assoc]
        _ = (b * x) * a * x := by rw [hax]
        _ = b * (x * a * x) := by simp only [mul_assoc]
    · calc
        (x * a * x) * a = x * a * (x * a) := by simp only [mul_assoc]
        _ = x * a * (x * b) := by rw [hxa]
        _ = (x * a * x) * b := by simp only [mul_assoc]
  tfae_have 3 → 2 := by
    rintro ⟨xr, hxr, haxr, hxra⟩
    refine ⟨xr, hxr, hxr.1.symm, ?_, ?_⟩
    · calc
        a = a * xr * a := hxr.1.symm
        _ = b * xr * a := by rw [haxr]
    · calc
        a = a * xr * a := hxr.1.symm
        _ = a * (xr * a) := mul_assoc a xr a
        _ = a * (xr * b) := by rw [hxra]
        _ = a * xr * b := (mul_assoc a xr b).symm
  tfae_have 2 → 4 := by
    rintro ⟨xr, hxr, _, h1, h2⟩
    have hxr_in : IsInnerInverse a xr := hxr.1
    refine ⟨a * xr, xr * a, hxr_in.isIdempotentElem_mul_right,
      hxr_in.isIdempotentElem_mul_left, h2, ?_⟩
    calc
      a = b * xr * a := h1
      _ = b * (xr * a) := mul_assoc b xr a
  tfae_have 4 → 5 := by
    rintro ⟨e, f, he, hf, heb, hbf⟩
    rcases ha with ⟨z₀, hz₀⟩
    let z := z₀ * a * z₀
    have hz : z ∈ reflexiveInverses a := mem_reflexiveInverses_mul_self_of_mem_innerInverses hz₀
    have hea : e * a = a := by
      calc
        e * a = e * (e * b) := by rw [← heb]
        _ = (e * e) * b := (mul_assoc e e b).symm
        _ = e * b := by rw [he.eq]
        _ = a := heb.symm
    have haf : a * f = a := by
      calc
        a * f = (b * f) * f := by rw [← hbf]
        _ = b * (f * f) := mul_assoc b f f
        _ = b * f := by rw [hf.eq]
        _ = a := hbf.symm
    let aPlus := f * z * e
    have ha_in : a * aPlus * a = a := by
      dsimp only [aPlus]
      calc
        a * (f * z * e) * a = (a * f) * z * (e * a) := by simp only [mul_assoc]
        _ = a * z * a := by rw [haf, hea]
        _ = a := hz.1
    refine ⟨aPlus, b, ⟨ha_in, ?_⟩, ?_⟩
    · dsimp only [aPlus]
      calc
        (f * z * e) * a * (f * z * e) = f * z * (e * a) * f * z * e := by simp only [mul_assoc]
        _ = f * z * (a * f) * z * e := by rw [hea]; simp only [mul_assoc]
        _ = f * (z * a * z) * e := by rw [haf]; simp only [mul_assoc]
        _ = f * z * e := by rw [hz.2]
    · have hapb : a * aPlus * b = a := by
        dsimp only [aPlus]
        calc
          a * (f * z * e) * b = (a * f) * z * (e * b) := by simp only [mul_assoc]
          _ = a * z * a := by rw [haf, ← heb]
          _ = a := hz.1
      have hbpa : b * (aPlus * a) = a := by
        dsimp only [aPlus]
        calc
          b * (f * z * e * a) = (b * f) * z * (e * a) := by simp only [mul_assoc]
          _ = a * z * a := by rw [← hbf, hea]
          _ = a := hz.1
      calc
        b = a + (b - a) := (add_sub_cancel a b).symm
        _ = a + (b - a - a + a) := by noncomm_ring
        _ = a + (b - (a * aPlus * b) - b * (aPlus * a) +
              (a * aPlus * b) * (aPlus * a)) := by
          have ha2 : a * (aPlus * a) = a := by rw [← mul_assoc, ha_in]
          calc
            a + (b - a - a + a)
              = a + (b - a - a + a * (aPlus * a)) := by rw [ha2]
            _ = a + (b - (a * aPlus * b) - b * (aPlus * a) +
                  (a * aPlus * b) * (aPlus * a)) := by rw [hapb, hbpa]
        _ = a + (1 - a * aPlus) * b * (1 - aPlus * a) := by noncomm_ring
  tfae_have 5 → 1 := by
    rintro ⟨aPlus, s, haPlus, rfl⟩
    have ha2 : (1 - aPlus * a) * aPlus = 0 := by
      calc
        (1 - aPlus * a) * aPlus = aPlus - aPlus * a * aPlus := by noncomm_ring
        _ = aPlus - aPlus := by rw [haPlus.2]
        _ = 0 := sub_self aPlus
    have ha3 : aPlus * (1 - a * aPlus) = 0 := by
      calc
        aPlus * (1 - a * aPlus) = aPlus - aPlus * a * aPlus := by noncomm_ring
        _ = aPlus - aPlus := by rw [haPlus.2]
        _ = 0 := sub_self aPlus
    refine ⟨ha, hb, aPlus, haPlus.1, ?_, ?_⟩
    · calc
        a * aPlus = a * aPlus + (1 - a * aPlus) * s * ((1 - aPlus * a) * aPlus) := by
          rw [ha2, mul_zero, add_zero]
        _ = (a + (1 - a * aPlus) * s * (1 - aPlus * a)) * aPlus := by noncomm_ring
    · calc
        aPlus * a = aPlus * a + (aPlus * (1 - a * aPlus)) * s * (1 - aPlus * a) := by
          rw [ha3]; noncomm_ring
        _ = aPlus * (a + (1 - a * aPlus) * s * (1 - aPlus * a)) := by noncomm_ring
  tfae_finish

/-- Transitivity of `MinusLe`. -/
theorem MinusLe.trans {a b c : R} (hab : MinusLe a b) (hbc : MinusLe b c) : MinusLe a c := by
  have ha : IsVonNeumannRegularElem a := hab.1
  have hb : IsVonNeumannRegularElem b := hab.2.1
  have hc : IsVonNeumannRegularElem c := hbc.2.1
  have h4 : ∃ e f : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧ b = e * c ∧ b = c * f :=
    ((minusLe_tfae hb hc).out 1 4).mp hbc
  rcases h4 with ⟨e, f, _, _, hec, hcf⟩
  rcases hab with ⟨_, _, x, hx, hax, hxa⟩
  have haf : a * f = a := by
    calc
      a * f = (a * x * a) * f := by rw [hx.eq]
      _ = (a * x) * a * f := rfl
      _ = (b * x) * a * f := by rw [hax]
      _ = b * (x * a) * f := by simp only [mul_assoc]
      _ = b * (x * b) * f := by rw [hxa]
      _ = b * x * (b * f) := by simp only [mul_assoc]
      _ = b * x * b := by
        have hbf : b * f = b := by
          calc
            b * f = (c * f) * f := by rw [← hcf]
            _ = c * (f * f) := mul_assoc c f f
            _ = c * f := by rw [(‹IsIdempotentElem f›).eq]
            _ = b := hcf.symm
        rw [hbf]
      _ = (b * x) * b := rfl
      _ = (a * x) * b := by rw [← hax]
      _ = a * (x * b) := mul_assoc a x b
      _ = a * (x * a) := by rw [← hxa]
      _ = a * x * a := (mul_assoc a x a).symm
      _ = a := hx.eq
  have hea : e * a = a := by
    have heb : e * b = b := by
      calc
        e * b = e * (e * c) := by rw [← hec]
        _ = (e * e) * c := (mul_assoc e e c).symm
        _ = e * c := by rw [(‹IsIdempotentElem e›).eq]
        _ = b := hec.symm
    calc
      e * a = e * (a * x * a) := by rw [hx.eq]
      _ = (e * (a * x)) * a := by simp only [mul_assoc]
      _ = (e * (b * x)) * a := by rw [hax]
      _ = ((e * b) * x) * a := by simp only [mul_assoc]
      _ = (b * x) * a := by rw [heb]
      _ = (a * x) * a := by rw [← hax]
      _ = a := hx.eq
  refine ⟨ha, hc, f * x * e, ?_, ?_, ?_⟩
  · rw [mem_innerInverses_iff, isInnerInverse_iff]
    calc
      a * (f * x * e) * a = (a * f) * x * (e * a) := by simp only [mul_assoc]
      _ = a * x * a := by rw [haf, hea]
      _ = a := hx.eq
  · calc
      a * (f * x * e) = (a * f) * x * e := by simp only [mul_assoc]
      _ = a * x * e := by rw [haf]
      _ = b * x * e := by rw [hax]
      _ = (c * f) * x * e := by rw [hcf]
      _ = c * (f * x * e) := by simp only [mul_assoc]
  · calc
      (f * x * e) * a = f * x * (e * a) := by simp only [mul_assoc]
      _ = f * x * a := by rw [hea]
      _ = f * x * b := by rw [mul_assoc f x a, hxa, ← mul_assoc f x b]
      _ = f * x * (e * c) := by rw [hec]
      _ = (f * x * e) * c := by simp only [mul_assoc]

end MinusOrder

/-! ### 3. Reflexive Domination of Outer Inverses -/

section ReflexiveDomination

variable {R : Type*} [Ring R]

/-- Family of reflexive inverses `{x_{s, k}}` dominating a given outer inverse `x ∈ T(a)` of a
von Neumann regular element `a`, such that `x ≤⁻ x_{s, k}` and the differences `x_{s, k} - x`
are von Neumann regular with a common inner inverse and satisfy `x_{s, k} - x ≤⁻ x_{s, k}`
(Theorem 13). -/
theorem outer_inverse_refinement_family {a x : R} (ha : IsVonNeumannRegularElem a)
    (hx : x ∈ outerInverses a) :
    ∃ (xr : R → R → R) (c : R), ∀ s k : R,
      xr s k ∈ reflexiveInverses a ∧
      MinusLe x (xr s k) ∧
      c ∈ innerInverses (xr s k - x) ∧
      MinusLe (xr s k - x) (xr s k) := by
  rcases ha with ⟨z, hz⟩
  let e := a * z
  have he : IsIdempotentElem e := isIdempotentElem_mul_inner hz
  have hx_param := hx
  rw [outerInverses_regular_eq_refined hz] at hx_param
  rcases hx_param with ⟨r₀, y₀, g, hg, ⟨t, rfl⟩, hx_eq⟩
  let g₀ := e * t * e
  have hg₀ : IsIdempotentElem g₀ := hg
  have heg₀ : e * g₀ = g₀ := by
    dsimp only [g₀]
    calc
      e * (e * t * e) = (e * e) * t * e := by simp only [mul_assoc]
      _ = e * t * e := by rw [he.eq]
  have hg₀e : g₀ * e = g₀ := by
    dsimp only [g₀]
    rw [mul_assoc (e * t) e e, he.eq]
  let v := idemRightFactor e y₀
  let vk : R → R := fun k ↦ idemRightFactor e (g₀ * y₀ + (e - g₀) * k)
  let xr : R → R → R := fun s k ↦
    (z + (1 - z * a) * (r₀ + s * (e - g₀))) * e * vk k
  refine ⟨xr, a - g₀ * a, fun s k ↦ ?_⟩
  have hxr_ref : xr s k ∈ reflexiveInverses a := by
    rw [reflexiveInverses_regular_eq_refined hz]
    exact ⟨r₀ + s * (e - g₀), g₀ * y₀ + (e - g₀) * k, rfl⟩
  have haxr : a * xr s k = e * vk k := by
    dsimp only [xr]
    calc
      a * ((z + (1 - z * a) * (r₀ + s * (e - g₀))) * e * vk k)
        = (a * (z + (1 - z * a) * (r₀ + s * (e - g₀)))) * e * vk k := by simp only [mul_assoc]
      _ = (e * e) * vk k := by rw [mul_inner_add_one_sub_mul hz]
      _ = e * vk k := by rw [he.eq]
  have hv_g₀ : v * g₀ = g₀ := by
    dsimp only [v]
    rw [idemRightFactor_def]
    calc
      (1 + e * y₀ * (1 - e)) * g₀ = g₀ + e * y₀ * (g₀ - e * g₀) := by noncomm_ring
      _ = g₀ := by rw [heg₀]; noncomm_ring
  have hvk_g₀ : vk k * g₀ = g₀ := by
    dsimp only [vk]
    rw [idemRightFactor_def]
    calc
      (1 + e * (g₀ * y₀ + (e - g₀) * k) * (1 - e)) * g₀
        = g₀ + e * (g₀ * y₀ + (e - g₀) * k) * (g₀ - e * g₀) := by noncomm_ring
      _ = g₀ := by rw [heg₀]; noncomm_ring
  have hg₀_vk : g₀ * vk k = g₀ * v := by
    dsimp only [vk, v]
    rw [idemRightFactor_def, idemRightFactor_def]
    calc
      g₀ * (1 + e * (g₀ * y₀ + (e - g₀) * k) * (1 - e))
        = g₀ + (g₀ * e) * (g₀ * y₀ + (e - g₀) * k) * (1 - e) := by noncomm_ring
      _ = g₀ + g₀ * (g₀ * y₀ + (e - g₀) * k) * (1 - e) := by rw [hg₀e]
      _ = g₀ + ((g₀ * g₀) * y₀ + (g₀ * e - g₀ * g₀) * k) * (1 - e) := by noncomm_ring
      _ = g₀ + (g₀ * y₀) * (1 - e) := by rw [hg₀.eq, hg₀e, sub_self]; noncomm_ring
      _ = g₀ + (g₀ * e) * y₀ * (1 - e) := by rw [hg₀e]
      _ = g₀ * (1 + e * y₀ * (1 - e)) := by noncomm_ring
  have hax : a * x = g₀ * v := by
    rw [hx_eq]
    calc
      a * ((z + (1 - z * a) * r₀) * g₀ * v)
        = (a * (z + (1 - z * a) * r₀)) * g₀ * v := by simp only [mul_assoc]
      _ = (e * g₀) * v := by rw [mul_inner_add_one_sub_mul hz]
      _ = g₀ * v := by rw [heg₀]
  have hga_x : (g₀ * a) * x = g₀ * v := by
    calc
      (g₀ * a) * x = g₀ * (a * x) := mul_assoc g₀ a x
      _ = (g₀ * g₀) * v := by rw [hax]; simp only [mul_assoc]
      _ = g₀ * v := by rw [hg₀.eq]
  have hx_ga : x * (g₀ * a) = (z + (1 - z * a) * r₀) * g₀ * a := by
    rw [hx_eq]
    calc
      ((z + (1 - z * a) * r₀) * g₀ * v) * (g₀ * a)
        = (z + (1 - z * a) * r₀) * g₀ * (v * g₀) * a := by simp only [mul_assoc]
      _ = (z + (1 - z * a) * r₀) * (g₀ * g₀) * a := by rw [hv_g₀]; simp only [mul_assoc]
      _ = (z + (1 - z * a) * r₀) * g₀ * a := by rw [hg₀.eq]
  have hga_in : g₀ * a ∈ innerInverses x := by
    rw [mem_innerInverses_iff, isInnerInverse_iff]
    calc
      x * (g₀ * a) * x = x * ((g₀ * a) * x) := mul_assoc x (g₀ * a) x
      _ = ((z + (1 - z * a) * r₀) * g₀ * v) * (g₀ * v) := by rw [hga_x, hx_eq]
      _ = (z + (1 - z * a) * r₀) * g₀ * (v * g₀) * v := by simp only [mul_assoc]
      _ = (z + (1 - z * a) * r₀) * (g₀ * g₀) * v := by rw [hv_g₀]; simp only [mul_assoc]
      _ = (z + (1 - z * a) * r₀) * g₀ * v := by rw [hg₀.eq]
      _ = x := hx_eq.symm
  have hxr_ga : xr s k * (g₀ * a) = x * (g₀ * a) := by
    have h0 : (e - g₀) * (e * g₀) = 0 := by
      rw [heg₀]
      calc
        (e - g₀) * g₀ = e * g₀ - g₀ * g₀ := sub_mul e g₀ g₀
        _ = g₀ - g₀ := by rw [heg₀, hg₀.eq]
        _ = 0 := sub_self g₀
    calc
      xr s k * (g₀ * a)
        = (z + (1 - z * a) * (r₀ + s * (e - g₀))) * e * (vk k * g₀) * a := by
          dsimp only [xr]; simp only [mul_assoc]
      _ = (z + (1 - z * a) * (r₀ + s * (e - g₀))) * e * g₀ * a := by rw [hvk_g₀]
      _ = (z + (1 - z * a) * r₀) * e * g₀ * a +
            (1 - z * a) * s * ((e - g₀) * (e * g₀)) * a := by noncomm_ring
      _ = (z + (1 - z * a) * r₀) * (e * g₀) * a := by rw [h0]; noncomm_ring
      _ = (z + (1 - z * a) * r₀) * g₀ * a := by rw [heg₀]
      _ = x * (g₀ * a) := hx_ga.symm
  have hga_xr : (g₀ * a) * xr s k = (g₀ * a) * x := by
    calc
      (g₀ * a) * xr s k = g₀ * (a * xr s k) := mul_assoc g₀ a (xr s k)
      _ = g₀ * (e * vk k) := by rw [haxr]
      _ = (g₀ * e) * vk k := (mul_assoc g₀ e (vk k)).symm
      _ = g₀ * vk k := by rw [hg₀e]
      _ = g₀ * v := hg₀_vk
      _ = (g₀ * a) * x := hga_x.symm
  have hx_minus : MinusLe x (xr s k) :=
    ⟨⟨a, hx.eq⟩, ⟨a, hxr_ref.2⟩, g₀ * a, hga_in, hxr_ga.symm, hga_xr.symm⟩
  have hx_c : x * (a - g₀ * a) = 0 := by
    have hea' : e * a = a := by dsimp only [e]; exact hz.eq
    calc
      x * (a - g₀ * a) = x * a - x * (g₀ * a) := by noncomm_ring
      _ = ((z + (1 - z * a) * r₀) * g₀ * v) * a - (z + (1 - z * a) * r₀) * g₀ * a := by
        rw [hx_ga, hx_eq]
      _ = (z + (1 - z * a) * r₀) * g₀ * (v * a) - (z + (1 - z * a) * r₀) * g₀ * a := by
        simp only [mul_assoc]
      _ = (z + (1 - z * a) * r₀) * g₀ * (v * (e * a)) - (z + (1 - z * a) * r₀) * g₀ * a := by
        rw [hea']
      _ = (z + (1 - z * a) * r₀) * (g₀ * ((v * e) * a)) - (z + (1 - z * a) * r₀) * g₀ * a := by
        simp only [mul_assoc]
      _ = (z + (1 - z * a) * r₀) * (g₀ * (e * a)) - (z + (1 - z * a) * r₀) * g₀ * a := by
        rw [idemRightFactor_mul_of_idem he y₀]
      _ = (z + (1 - z * a) * r₀) * ((g₀ * e) * a) - (z + (1 - z * a) * r₀) * g₀ * a := by
        simp only [mul_assoc]
      _ = 0 := by rw [hg₀e, mul_assoc ((z + (1 - z * a) * r₀)) g₀ a, sub_self]
  have hc_x : (a - g₀ * a) * x = 0 := by
    calc
      (a - g₀ * a) * x = a * x - g₀ * (a * x) := by noncomm_ring
      _ = g₀ * v - g₀ * (g₀ * v) := by rw [hax]
      _ = g₀ * v - (g₀ * g₀) * v := by simp only [mul_assoc]
      _ = 0 := by rw [hg₀.eq, sub_self]
  have hc_in : a - g₀ * a ∈ innerInverses (xr s k - x) := by
    rw [mem_innerInverses_iff, isInnerInverse_iff]
    calc
      (xr s k - x) * (a - g₀ * a) * (xr s k - x)
        = (xr s k * (a - g₀ * a) - x * (a - g₀ * a)) * (xr s k - x) := by noncomm_ring
      _ = xr s k * ((a - g₀ * a) * xr s k) - xr s k * ((a - g₀ * a) * x) := by
        rw [hx_c, sub_zero]; noncomm_ring
      _ = xr s k * (a * xr s k - (g₀ * a) * xr s k) := by rw [hc_x]; noncomm_ring
      _ = xr s k * a * xr s k - (xr s k * (g₀ * a)) * xr s k := by noncomm_ring
      _ = xr s k - (x * (g₀ * a)) * xr s k := by rw [hxr_ref.2, hxr_ga]
      _ = xr s k - x * ((g₀ * a) * xr s k) := by simp only [mul_assoc]
      _ = xr s k - x * ((g₀ * a) * x) := by rw [hga_xr]
      _ = xr s k - x := by
        have : x * ((g₀ * a) * x) = x := by
          calc
            x * ((g₀ * a) * x) = x * (g₀ * a) * x := (mul_assoc x (g₀ * a) x).symm
            _ = x := hga_in.eq
        rw [this]
  refine ⟨hxr_ref, hx_minus, hc_in,
    ⟨⟨a - g₀ * a, hc_in.eq⟩, ⟨a, hxr_ref.2⟩, a - g₀ * a, hc_in, ?_, ?_⟩⟩
  · calc
      (xr s k - x) * (a - g₀ * a) = xr s k * (a - g₀ * a) - x * (a - g₀ * a) := sub_mul _ _ _
      _ = xr s k * (a - g₀ * a) := by rw [hx_c, sub_zero]
  · calc
      (a - g₀ * a) * (xr s k - x) = (a - g₀ * a) * xr s k - (a - g₀ * a) * x := mul_sub _ _ _
      _ = (a - g₀ * a) * xr s k := by rw [hc_x, sub_zero]

/-- Bapat–Jain–Prasad–Raj theorem: every outer inverse `x` of a von Neumann regular element `a`
is dominated in the minus partial order by some reflexive inverse `y` of `a`. -/
theorem exists_mem_reflexiveInverses_minusLe {a x : R} (ha : IsVonNeumannRegularElem a)
    (hx : x ∈ outerInverses a) :
    ∃ y ∈ reflexiveInverses a, MinusLe x y := by
  obtain ⟨xr, _, h⟩ := outer_inverse_refinement_family ha hx
  exact ⟨xr 0 0, (h 0 0).1, (h 0 0).2.1⟩

end ReflexiveDomination

end Papers.arxiv_2610_20760
