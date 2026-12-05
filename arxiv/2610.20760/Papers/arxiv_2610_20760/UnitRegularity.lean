module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import PaperLib.GroupTheory.Semigroup.UnitRegular
public import Papers.arxiv_2610_20760.RefinementAndMinusOrder

import Mathlib.Tactic.NoncommRing

/-!
# Unit-Regularity Characterizations via Outer and Reflexive Inverses

This module formalizes the outer-inverse and reflexive-inverse characterizations of unit-regular
elements in an associative unital ring `R`:

1. **Inner-inverse transfer (`isUnitRegularElem_iff_exists_mem_innerInverses`)**: an element `a`
   is unit-regular if and only if it admits a unit-regular inner inverse `y ∈ I(a)`.
2. **Outer-inverse characterization (`isUnitRegularElem_tfae`)**: for any von Neumann regular
   element `a`, unit-regularity of `a` is equivalent to every outer inverse `x ∈ T(a)` being
   unit-regular, and also to every reflexive inverse `x ∈ Ref(a)` being unit-regular
   (`isUnitRegularElem_iff_forall_mem_reflexiveInverses`).
3. **Ehrlich–Handelman-type unit-completion criteria (`isUnitRegularElem_outer_inverse_tfae`)**:
   for a von Neumann regular element `a`, unit-regularity is equivalent to every `x ∈ T(a)`
   admitting a unit `s` with `x + (1 - x * a) * s * (1 - a * x) ∈ U(R)`, and to every
   `x ∈ Ref(a)` admitting a unit `t` with `a + (1 - a * x) * t * (1 - x * a) ∈ U(R)`, along with
   Hartwig's existential formulations (`isUnitRegularElem_iff_exists_outer_unit_completion`,
   `isUnitRegularElem_iff_exists_reflexive_unit_completion`).
4. **Regularity via outer-reflexive difference
   (`isVonNeumannRegularElem_iff_exists_outer_reflexive_sub`)**: `a` is von Neumann regular if and
   only if there exist `y ∈ T(a)` and `x ∈ Ref(a)` whose difference `x - y` has the canonical
   two-sided factorized form.

## Main declarations

- `isUnitRegularElem_iff_exists_mem_innerInverses`.
- `isUnitRegularElem_tfae`, `isUnitRegularElem_iff_forall_mem_reflexiveInverses`.
- `isUnitRegularElem_outer_inverse_tfae`,
  `isUnitRegularElem_iff_exists_outer_unit_completion`,
  `isUnitRegularElem_iff_exists_reflexive_unit_completion`.
- `isVonNeumannRegularElem_iff_exists_outer_reflexive_sub`.
-/

public section

namespace Papers.arxiv_2610_20760

section UnitRegularCharacterizations

variable {R : Type*} [Ring R]

/-- An element `a : R` is unit-regular if and only if it possesses a unit-regular inner
inverse `y ∈ innerInverses a` (Corollary 15 `(i) ↔ (iii)`). -/
theorem isUnitRegularElem_iff_exists_mem_innerInverses (a : R) :
    Monoid.IsUnitRegularElem a ↔ ∃ y ∈ innerInverses a, Monoid.IsUnitRegularElem y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    refine ⟨(u : R), hu, ⟨u⁻¹, ?_⟩⟩
    calc
      (u : R) * (↑u⁻¹ : R) * (u : R) = ((u : R) * (↑u⁻¹ : R)) * (u : R) := rfl
      _ = 1 * (u : R) := by rw [u.mul_inv]
      _ = (u : R) := one_mul (u : R)
  · rintro ⟨y, hy, u, hu⟩
    let p := y * a * (1 - y * (u : R))
    have hp_sq : p * p = 0 := by
      dsimp only [p]
      have h1 : (1 - y * (u : R)) * y = 0 := by
        calc
          (1 - y * (u : R)) * y = y - y * (u : R) * y := by noncomm_ring
          _ = y - y := by rw [hu]
          _ = 0 := sub_self y
      calc
        y * a * (1 - y * (u : R)) * (y * a * (1 - y * (u : R)))
          = y * a * ((1 - y * (u : R)) * y) * a * (1 - y * (u : R)) := by simp only [mul_assoc]
        _ = 0 := by rw [h1]; noncomm_ring
    have h1p : IsUnit (1 - p) :=
      ⟨⟨1 - p, 1 + p, by calc
          (1 - p) * (1 + p) = 1 - p * p := by noncomm_ring
          _ = 1 := by rw [hp_sq, sub_zero],
        by calc
          (1 + p) * (1 - p) = 1 - p * p := by noncomm_ring
          _ = 1 := by rw [hp_sq, sub_zero]⟩, rfl⟩
    let v := y + (1 - y * a) * (1 - y * (u : R)) * (↑u⁻¹ : R)
    have hv_eq : v = (1 - p) * (↑u⁻¹ : R) := by
      dsimp only [v, p]
      calc
        y + (1 - y * a) * (1 - y * (u : R)) * (↑u⁻¹ : R)
          = y * ((u : R) * (↑u⁻¹ : R)) +
              (1 - y * a - y * (u : R) + y * a * y * (u : R)) * (↑u⁻¹ : R) := by
            rw [u.mul_inv]; noncomm_ring
        _ = (y * (u : R) + 1 - y * a - y * (u : R) + y * a * (y * (u : R))) * (↑u⁻¹ : R) := by
            noncomm_ring
        _ = (1 - y * a * (1 - y * (u : R))) * (↑u⁻¹ : R) := by noncomm_ring
    have hv_unit : IsUnit v := hv_eq ▸ h1p.mul u⁻¹.isUnit
    rcases hv_unit with ⟨vUnit, hvUnit⟩
    refine ⟨vUnit, ?_⟩
    rw [hvUnit]
    dsimp only [v]
    calc
      a * (y + (1 - y * a) * (1 - y * (u : R)) * (↑u⁻¹ : R)) * a
        = a * y * a + (a - a * y * a) * (1 - y * (u : R)) * (↑u⁻¹ : R) * a := by noncomm_ring
      _ = a := by rw [hy.eq]; noncomm_ring

/-- Every unit-regular element `x` satisfies `MinusLe x u` for some unit `u : Rˣ`. -/
private lemma exists_isUnit_minusLe_of_isUnitRegularElem {x : R}
    (hx : Monoid.IsUnitRegularElem x) :
    ∃ u : Rˣ, MinusLe x (u : R) := by
  rcases hx with ⟨u, hu⟩
  let e := x * (u : R)
  let w := (u : R) * e
  refine ⟨u⁻¹, ?_⟩
  rw [minusLe_iff]
  refine ⟨⟨(u : R), hu⟩, ⟨(u : R), ?_⟩, w, ?_, ?_, ?_⟩
  · calc
      (↑u⁻¹ : R) * (u : R) * (↑u⁻¹ : R) = ((↑u⁻¹ : R) * (u : R)) * (↑u⁻¹ : R) := rfl
      _ = 1 * (↑u⁻¹ : R) := by rw [u.inv_mul]
      _ = (↑u⁻¹ : R) := one_mul _
  · rw [mem_innerInverses_iff, isInnerInverse_iff]
    dsimp only [w, e]
    calc
      x * ((u : R) * (x * (u : R))) * x = (x * (u : R) * x) * ((u : R) * x) := by
        simp only [mul_assoc]
      _ = x * ((u : R) * x) := by rw [hu]
      _ = x * (u : R) * x := (mul_assoc x (u : R) x).symm
      _ = x := hu
  · dsimp only [w, e]
    calc
      x * ((u : R) * (x * (u : R))) = (x * (u : R) * x) * (u : R) := by simp only [mul_assoc]
      _ = x * (u : R) := by rw [hu]
      _ = (↑u⁻¹ : R) * ((u : R) * (x * (u : R))) := by
        calc
          x * (u : R) = 1 * (x * (u : R)) := (one_mul _).symm
          _ = ((↑u⁻¹ : R) * (u : R)) * (x * (u : R)) := by rw [u.inv_mul]
          _ = (↑u⁻¹ : R) * ((u : R) * (x * (u : R))) := mul_assoc _ _ _
  · dsimp only [w, e]
    calc
      (u : R) * (x * (u : R)) * x = (u : R) * (x * (u : R) * x) := by simp only [mul_assoc]
      _ = (u : R) * x := by rw [hu]
      _ = (u : R) * (x * 1) := by rw [mul_one]
      _ = (u : R) * (x * ((u : R) * (↑u⁻¹ : R))) := by rw [u.mul_inv]
      _ = (u : R) * (x * (u : R)) * (↑u⁻¹ : R) := by simp only [mul_assoc]

/-- Characterization of unit-regularity for a von Neumann regular element `a` in terms of its
outer and inner inverses (Corollary 15). -/
theorem isUnitRegularElem_tfae {a : R} (ha : IsVonNeumannRegularElem a) :
    List.TFAE [
      Monoid.IsUnitRegularElem a,
      ∀ x ∈ outerInverses a, Monoid.IsUnitRegularElem x,
      ∃ y ∈ innerInverses a, Monoid.IsUnitRegularElem y
    ] := by
  tfae_have 1 ↔ 3 := isUnitRegularElem_iff_exists_mem_innerInverses a
  tfae_have 1 → 2 := by
    intro ha_ur x hx
    obtain ⟨xr, hxr_ref, hxxr⟩ := exists_mem_reflexiveInverses_minusLe ha hx
    have hxr_ur : Monoid.IsUnitRegularElem xr :=
      (isUnitRegularElem_iff_exists_mem_innerInverses xr).mpr ⟨a, hxr_ref.2, ha_ur⟩
    obtain ⟨u, hxr_u⟩ := exists_isUnit_minusLe_of_isUnitRegularElem hxr_ur
    have hxu : MinusLe x (u : R) := hxxr.trans hxr_u
    rw [minusLe_iff] at hxu
    rcases hxu with ⟨_, _, b₀, hb₀, _, hb₀x⟩
    let b := b₀ * x * b₀
    have hb_ref : b ∈ reflexiveInverses x :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hb₀
    have hbx : b * x = b * (u : R) := by
      dsimp only [b]
      calc
        (b₀ * x * b₀) * x = b₀ * x * (b₀ * x) := by simp only [mul_assoc]
        _ = b₀ * x * (b₀ * (u : R)) := by rw [hb₀x]
        _ = (b₀ * x * b₀) * (u : R) := by simp only [mul_assoc]
    refine (isUnitRegularElem_iff_exists_mem_innerInverses x).mpr ⟨b, hb_ref.1, ⟨u, ?_⟩⟩
    calc
      b * (u : R) * b = (b * (u : R)) * b := rfl
      _ = (b * x) * b := by rw [← hbx]
      _ = b * x * b := rfl
      _ = b := hb_ref.2
  tfae_have 2 → 3 := by
    intro hall
    rcases ha with ⟨z, hz⟩
    let y := z * a * z
    have hy_ref : y ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    exact ⟨y, hy_ref.1, hall y hy_ref.2⟩
  tfae_finish

/-- Hartwig's reflexive-inverse criterion for unit-regularity (Proposition 16): a von Neumann
regular element `a` is unit-regular if and only if every reflexive inverse `x ∈ Ref(a)` is
unit-regular. -/
theorem isUnitRegularElem_iff_forall_mem_reflexiveInverses {a : R}
    (ha : IsVonNeumannRegularElem a) :
    Monoid.IsUnitRegularElem a ↔ ∀ x ∈ reflexiveInverses a, Monoid.IsUnitRegularElem x := by
  have h12 : Monoid.IsUnitRegularElem a ↔ ∀ x ∈ outerInverses a, Monoid.IsUnitRegularElem x :=
    (isUnitRegularElem_tfae ha).out 1 2
  refine ⟨fun ha_ur x hx ↦ h12.mp ha_ur x hx.2, fun hall ↦ ?_⟩
  rcases ha with ⟨z, hz⟩
  let y := z * a * z
  have hy_ref : y ∈ reflexiveInverses a :=
    mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
  exact (isUnitRegularElem_iff_exists_mem_innerInverses a).mpr ⟨y, hy_ref.1, hall y hy_ref⟩

private lemma ehrlich_handelman_pair {a x : R} (hx : x ∈ outerInverses a)
    (hx_ur : Monoid.IsUnitRegularElem x) :
    ∃ v : Rˣ,
      let e := a * x
      let f := x * a
      let c := (1 - f) * (↑v⁻¹ : R) * (1 - e)
      let d := (v : R) - (v : R) * x * (v : R)
      (1 - e) * d = d ∧ d * (1 - f) = d ∧
      (a * x * a + d) * (x + c) = 1 ∧ (x + c) * (a * x * a + d) = 1 := by
  rcases hx_ur with ⟨v, hv⟩
  let e := a * x
  let f := x * a
  let p := x * (v : R)
  let q := (v : R) * x
  let c := (1 - f) * (↑v⁻¹ : R) * (1 - e)
  let d := (v : R) - (v : R) * x * (v : R)
  have hfp : f * p = p := by
    dsimp only [f, p]
    calc
      x * a * (x * (v : R)) = (x * a * x) * (v : R) := by simp only [mul_assoc]
      _ = x * (v : R) := by rw [hx.eq]
  have hpf : p * f = f := by
    dsimp only [p, f]
    calc
      x * (v : R) * (x * a) = (x * (v : R) * x) * a := by simp only [mul_assoc]
      _ = x * a := by rw [hv]
  have heq : e * q = e := by
    dsimp only [e, q]
    calc
      a * x * ((v : R) * x) = a * (x * (v : R) * x) := by simp only [mul_assoc]
      _ = a * x := by rw [hv]
  have hqe : q * e = q := by
    dsimp only [q, e]
    calc
      (v : R) * x * (a * x) = (v : R) * (x * a * x) := by simp only [mul_assoc]
      _ = (v : R) * x := by rw [hx.eq]
  have h1f1p : (1 - f) * (1 - p) = 1 - f := by
    calc
      (1 - f) * (1 - p) = 1 - f - p + f * p := by noncomm_ring
      _ = 1 - f := by rw [hfp]; noncomm_ring
  have h1p1f : (1 - p) * (1 - f) = 1 - p := by
    calc
      (1 - p) * (1 - f) = 1 - p - f + p * f := by noncomm_ring
      _ = 1 - p := by rw [hpf]; noncomm_ring
  have h1e1q : (1 - e) * (1 - q) = 1 - q := by
    calc
      (1 - e) * (1 - q) = 1 - e - q + e * q := by noncomm_ring
      _ = 1 - q := by rw [heq]; noncomm_ring
  have h1q1e : (1 - q) * (1 - e) = 1 - e := by
    calc
      (1 - q) * (1 - e) = 1 - q - e + q * e := by noncomm_ring
      _ = 1 - e := by rw [hqe]; noncomm_ring
  have hd_eq1 : d = (1 - q) * (v : R) := by dsimp only [d, q]; noncomm_ring
  have hd_eq2 : d = (v : R) * (1 - p) := by dsimp only [d, p]; noncomm_ring
  have h1ed : (1 - e) * d = d := by rw [hd_eq1, ← mul_assoc, h1e1q]
  have hd1f : d * (1 - f) = d := by rw [hd_eq2, mul_assoc, h1p1f]
  have hcd : c * d = 1 - f := by
    calc
      c * d = (1 - f) * (↑v⁻¹ : R) * ((1 - e) * d) := by dsimp only [c]; simp only [mul_assoc]
      _ = (1 - f) * ((↑v⁻¹ : R) * (v : R)) * (1 - p) := by
        rw [h1ed, hd_eq2]; simp only [mul_assoc]
      _ = (1 - f) * (1 - p) := by rw [v.inv_mul, mul_one]
      _ = 1 - f := h1f1p
  have hdc : d * c = 1 - e := by
    calc
      d * c = (d * (1 - f)) * (↑v⁻¹ : R) * (1 - e) := by dsimp only [c]; simp only [mul_assoc]
      _ = (1 - q) * ((v : R) * (↑v⁻¹ : R)) * (1 - e) := by
        rw [hd1f, hd_eq1]; simp only [mul_assoc]
      _ = (1 - q) * (1 - e) := by rw [v.mul_inv, mul_one]
      _ = 1 - e := h1q1e
  have hfc : f * c = 0 := by
    dsimp only [c]
    have hff : f * f = f := hx.isIdempotentElem_mul_right.eq
    calc
      f * ((1 - f) * (↑v⁻¹ : R) * (1 - e)) = (f - f * f) * (↑v⁻¹ : R) * (1 - e) := by
        noncomm_ring
      _ = 0 := by rw [hff, sub_self]; noncomm_ring
  have hce : c * e = 0 := by
    dsimp only [c]
    have hee : e * e = e := hx.isIdempotentElem_mul_left.eq
    calc
      (1 - f) * (↑v⁻¹ : R) * (1 - e) * e = (1 - f) * (↑v⁻¹ : R) * (e - e * e) := by
        noncomm_ring
      _ = 0 := by rw [hee, sub_self]; noncomm_ring
  have hdx : d * x = 0 := by
    dsimp only [d]
    calc
      ((v : R) - (v : R) * x * (v : R)) * x = (v : R) * x - (v : R) * (x * (v : R) * x) := by
        noncomm_ring
      _ = 0 := by rw [hv, sub_self]
  have hxd : x * d = 0 := by
    dsimp only [d]
    calc
      x * ((v : R) - (v : R) * x * (v : R)) = x * (v : R) - (x * (v : R) * x) * (v : R) := by
        noncomm_ring
      _ = 0 := by rw [hv, sub_self]
  have hinv1 : (a * x * a + d) * (x + c) = 1 := by
    calc
      (a * x * a + d) * (x + c)
        = a * (x * a * x) + a * (f * c) + d * x + d * c := by dsimp only [f]; noncomm_ring
      _ = e + (1 - e) := by dsimp only [e]; rw [hx.eq, hfc, hdx, hdc]; noncomm_ring
      _ = 1 := add_sub_cancel e 1
  have hinv2 : (x + c) * (a * x * a + d) = 1 := by
    calc
      (x + c) * (a * x * a + d)
        = (x * a * x) * a + (c * e) * a + x * d + c * d := by dsimp only [e]; noncomm_ring
      _ = f + (1 - f) := by dsimp only [f]; rw [hx.eq, hce, hxd, hcd]; noncomm_ring
      _ = 1 := add_sub_cancel f 1
  exact ⟨v, h1ed, hd1f, hinv1, hinv2⟩

/-- Ehrlich–Handelman-type unit-completion characterization of unit-regularity for a von Neumann
regular element `a` (Theorem 18). -/
theorem isUnitRegularElem_outer_inverse_tfae {a : R} (ha : IsVonNeumannRegularElem a) :
    List.TFAE [
      Monoid.IsUnitRegularElem a,
      ∀ x ∈ outerInverses a, ∃ s : R, IsUnit s ∧ IsUnit (x + (1 - x * a) * s * (1 - a * x)),
      ∀ x ∈ reflexiveInverses a, ∃ t : R, IsUnit t ∧ IsUnit (a + (1 - a * x) * t * (1 - x * a))
    ] := by
  tfae_have 1 → 2 := by
    intro ha_ur x hx
    have h12 : Monoid.IsUnitRegularElem a ↔ ∀ y ∈ outerInverses a, Monoid.IsUnitRegularElem y :=
      (isUnitRegularElem_tfae ha).out 1 2
    have hx_ur : Monoid.IsUnitRegularElem x := h12.mp ha_ur x hx
    obtain ⟨v, _, _, hinv1, hinv2⟩ := ehrlich_handelman_pair hx hx_ur
    refine ⟨(↑v⁻¹ : R), v⁻¹.isUnit, ⟨⟨x + (1 - x * a) * (↑v⁻¹ : R) * (1 - a * x),
      a * x * a + ((v : R) - (v : R) * x * (v : R)), hinv2, hinv1⟩, rfl⟩⟩
  tfae_have 1 → 3 := by
    intro ha_ur x hx_ref
    have hx_ur : Monoid.IsUnitRegularElem x :=
      (isUnitRegularElem_iff_forall_mem_reflexiveInverses ha).mp ha_ur x hx_ref
    obtain ⟨v, h1ed, hd1f, hinv1, hinv2⟩ := ehrlich_handelman_pair hx_ref.2 hx_ur
    let e := a * x
    let f := x * a
    let c := (1 - f) * (↑v⁻¹ : R) * (1 - e)
    let d := (v : R) - (v : R) * x * (v : R)
    have hinv1' : (a + d) * (x + c) = 1 := by
      have haxa : a * x * a = a := hx_ref.1
      simpa only [haxa] using hinv1
    have hinv2' : (x + c) * (a + d) = 1 := by
      have haxa : a * x * a = a := hx_ref.1
      simpa only [haxa] using hinv2
    have ht_eq : a + (1 - e) * (a + d) * (1 - f) = a + d := by
      have h1eaf : (1 - e) * a * (1 - f) = 0 := by
        dsimp only [e]
        calc
          (1 - a * x) * a * (1 - f) = (a - a * x * a) * (1 - f) := by noncomm_ring
          _ = 0 := by rw [hx_ref.1]; noncomm_ring
      calc
        a + (1 - e) * (a + d) * (1 - f)
          = a + (1 - e) * a * (1 - f) + ((1 - e) * d) * (1 - f) := by noncomm_ring
        _ = a + d := by rw [h1eaf, h1ed, hd1f, add_zero]
    have had_unit : IsUnit (a + d) := ⟨⟨a + d, x + c, hinv1', hinv2'⟩, rfl⟩
    refine ⟨a + d, had_unit, ?_⟩
    dsimp only [e, f] at ht_eq
    rw [ht_eq]
    exact had_unit
  tfae_have 2 → 1 := by
    intro hall
    obtain ⟨z, hz⟩ := ha
    let y := z * a * z
    have hy_ref : y ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    obtain ⟨s, _, u, hu⟩ := hall y hy_ref.2
    refine ⟨u, ?_⟩
    rw [hu]
    calc
      a * (y + (1 - y * a) * s * (1 - a * y)) * a
        = a * y * a + (a - a * y * a) * s * (1 - a * y) * a := by noncomm_ring
      _ = a := by rw [hy_ref.1]; noncomm_ring
  tfae_have 3 → 1 := by
    intro hall
    obtain ⟨z, hz⟩ := ha
    let y := z * a * z
    have hy_ref : y ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    obtain ⟨t, _, u, hu⟩ := hall y hy_ref
    refine (isUnitRegularElem_iff_exists_mem_innerInverses a).mpr ⟨y, hy_ref.1, ⟨u, ?_⟩⟩
    rw [hu]
    calc
      y * (a + (1 - a * y) * t * (1 - y * a)) * y
        = y * a * y + (y - y * a * y) * t * (1 - y * a) * y := by noncomm_ring
      _ = y := by rw [hy_ref.2]; noncomm_ring
  tfae_finish

/-- Hartwig's existential unit-completion criterion (Proposition 17 `(i)`): a von Neumann regular
element `a` is unit-regular if and only if there exist `x ∈ Ref(a)` and `s : R` such that
`x + (1 - x * a) * s * (1 - a * x)` is a unit. -/
theorem isUnitRegularElem_iff_exists_outer_unit_completion {a : R}
    (ha : IsVonNeumannRegularElem a) :
    Monoid.IsUnitRegularElem a ↔
      ∃ x ∈ reflexiveInverses a, ∃ s : R, IsUnit (x + (1 - x * a) * s * (1 - a * x)) := by
  refine ⟨fun ha_ur ↦ ?_, ?_⟩
  · have h12 : Monoid.IsUnitRegularElem a ↔
        ∀ x ∈ outerInverses a, ∃ s : R, IsUnit s ∧ IsUnit (x + (1 - x * a) * s * (1 - a * x)) :=
      (isUnitRegularElem_outer_inverse_tfae ha).out 1 2
    obtain ⟨z, hz⟩ := ha
    let x := z * a * z
    have hx_ref : x ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    obtain ⟨s, _, hs⟩ := h12.mp ha_ur x hx_ref.2
    exact ⟨x, hx_ref, s, hs⟩
  · rintro ⟨x, hx_ref, s, u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu]
    calc
      a * (x + (1 - x * a) * s * (1 - a * x)) * a
        = a * x * a + (a - a * x * a) * s * (1 - a * x) * a := by noncomm_ring
      _ = a := by rw [hx_ref.1]; noncomm_ring

/-- Hartwig's existential unit-completion criterion (Proposition 17 `(ii)`): a von Neumann regular
element `a` is unit-regular if and only if there exist `x ∈ Ref(a)` and `s : R` such that
`a + (1 - a * x) * s * (1 - x * a)` is a unit. -/
theorem isUnitRegularElem_iff_exists_reflexive_unit_completion {a : R}
    (ha : IsVonNeumannRegularElem a) :
    Monoid.IsUnitRegularElem a ↔
      ∃ x ∈ reflexiveInverses a, ∃ s : R, IsUnit (a + (1 - a * x) * s * (1 - x * a)) := by
  refine ⟨fun ha_ur ↦ ?_, ?_⟩
  · have h13 : Monoid.IsUnitRegularElem a ↔
        ∀ x ∈ reflexiveInverses a, ∃ t : R, IsUnit t ∧
          IsUnit (a + (1 - a * x) * t * (1 - x * a)) :=
      (isUnitRegularElem_outer_inverse_tfae ha).out 1 3
    obtain ⟨z, hz⟩ := ha
    let x := z * a * z
    have hx_ref : x ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    obtain ⟨t, _, ht⟩ := h13.mp ha_ur x hx_ref
    exact ⟨x, hx_ref, t, ht⟩
  · rintro ⟨x, hx_ref, s, u, hu⟩
    refine (isUnitRegularElem_iff_exists_mem_innerInverses a).mpr ⟨x, hx_ref.1, ⟨u, ?_⟩⟩
    rw [hu]
    calc
      x * (a + (1 - a * x) * s * (1 - x * a)) * x
        = x * a * x + (x - x * a * x) * s * (1 - x * a) * x := by noncomm_ring
      _ = x := by rw [hx_ref.2]; noncomm_ring

/-- Characterization of von Neumann regularity via the difference of a reflexive inverse `x` and
an outer inverse `y` (Section 2, Proposition on line 783). -/
theorem isVonNeumannRegularElem_iff_exists_outer_reflexive_sub (a : R) :
    IsVonNeumannRegularElem a ↔
      ∃ y ∈ outerInverses a, ∃ x ∈ reflexiveInverses a, ∃ r₁ r₂ s : R,
        x - y = ((1 - y * a) - r₁ * (1 - y * a)) * s * ((1 - a * y) - (1 - a * y) * r₂) := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · rcases ha with ⟨z, hz⟩
    let x := z * a * z
    have hx_ref : x ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    exact ⟨0, zero_mem_outerInverses a, x, hx_ref, 0, 0, x, by simp⟩
  · rintro ⟨_, _, x, hx_ref, _, _, _, _⟩
    exact ⟨x, hx_ref.1⟩

end UnitRegularCharacterizations

end Papers.arxiv_2610_20760
