module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feroz Siddique, "Characterizations in terms
   of Generalized Inverses", arXiv:2610.20760, https://arxiv.org/abs/2610.20760. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import Papers.arxiv_2610_20760.UnitRegularity

import Mathlib.Tactic.NoncommRing

/-!
# Annihilator Stability, Unique Generation, and Outer-Inverse Union Descriptions

This module introduces annihilator-stable, uniquely generated, and partially unit-regular rings
and formalizes Canfell's equivalence and the outer-inverse union characterizations of annihilator
complements:

1. **Definitions**: `IsLeftASElem`, `IsLeftASRing`, `IsRightASElem`, `IsRightASRing`,
   `IsLeftUnit`, `IsRightUnit`, `IsLeftUGRing`, `IsRightUGRing`, and
   `IsPartiallyUnitRegularRing`.
2. **Canfell's characterization**: a ring `R` is left (resp. right) annihilator-stable if and
   only if it is left (resp. right) uniquely generated (`isLeftASRing_iff_isLeftUGRing`,
   `isRightASRing_iff_isRightUGRing`).
3. **Outer-inverse union descriptions**: in any ring `R`, `⋃ x ∈ T(a), x R ⊆ {b | R a + ann_l(b)
   = R}` (`iUnion_mul_right_outerInverses_subset_leftAnnihilator_top`) and `⋃ x ∈ T(a), R x ⊆
   {b | a R + ann_r(b) = R}` (`iUnion_mul_left_outerInverses_subset_rightAnnihilator_top`), with
   equality in every exchange ring (`setOf_span_sup_leftAnnihilator_eq_top_eq_iUnion`,
   `setOf_span_sup_rightAnnihilator_eq_top_eq_iUnion`).

## Main declarations

- `IsLeftASElem`, `IsLeftASRing`, `IsRightASElem`, `IsRightASRing`, `IsLeftUnit`, `IsRightUnit`,
  `IsLeftUGRing`, `IsRightUGRing`, `IsPartiallyUnitRegularRing`.
- `isLeftASRing_iff_isLeftUGRing`, `isRightASRing_iff_isRightUGRing`.
- `iUnion_mul_right_outerInverses_subset_leftAnnihilator_top`,
  `setOf_span_sup_leftAnnihilator_eq_top_eq_iUnion`,
  `iUnion_mul_left_outerInverses_subset_rightAnnihilator_top`,
  `setOf_span_sup_rightAnnihilator_eq_top_eq_iUnion`.
-/

public section

namespace Papers.arxiv_2610_20760

/-! ### 1. Definitions and Canfell's Characterization -/

section Defs

variable {R : Type*} [Ring R]

/-- An element `a : R` is *left annihilator-stable* (left AS) if whenever `R a + ann_l(b) = R`,
there exists a unit `u : R` with `a - u ∈ ann_l(b)`. -/
def IsLeftASElem (a : R) : Prop :=
  ∀ b : R, Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator b = ⊤ →
    ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator b

/-- Unfolding equivalence for `IsLeftASElem`. -/
@[simp, grind =] theorem isLeftASElem_iff {a : R} :
    IsLeftASElem a ↔
      ∀ b : R, Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator b = ⊤ →
        ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator b := Iff.rfl

variable (R) in
/-- A ring `R` is *left annihilator-stable* (left AS) if every element of `R` is left AS. -/
class IsLeftASRing : Prop where
  /-- Every element is left annihilator-stable. -/
  isLeftASElem : ∀ a : R, IsLeftASElem a

/-- An element `a : R` is *right annihilator-stable* (right AS) if whenever `a R + ann_r(b) = R`,
there exists a unit `u : R` with `a - u ∈ ann_r(b)`. -/
def IsRightASElem (a : R) : Prop :=
  ∀ b : R, Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator b = ⊤ →
    ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemRightAnnihilator b

/-- Unfolding equivalence for `IsRightASElem`. -/
@[simp, grind =] theorem isRightASElem_iff {a : R} :
    IsRightASElem a ↔
      ∀ b : R, Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator b = ⊤ →
        ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemRightAnnihilator b := Iff.rfl

variable (R) in
/-- A ring `R` is *right annihilator-stable* (right AS) if every element of `R` is right AS. -/
class IsRightASRing : Prop where
  /-- Every element is right annihilator-stable. -/
  isRightASElem : ∀ a : R, IsRightASElem a

/-- An element `v : R` is a *left unit* if `w * v = 1` for some `w : R`. -/
def IsLeftUnit (v : R) : Prop := ∃ w : R, w * v = 1

/-- An element `v : R` is a *right unit* if `v * w = 1` for some `w : R`. -/
def IsRightUnit (v : R) : Prop := ∃ w : R, v * w = 1

variable (R) in
/-- A ring `R` is *left uniquely generated* (left UG) if `R a = R b` implies `a = v * b` for some
left unit `v : R`. -/
class IsLeftUGRing : Prop where
  /-- Principal left ideal equality implies left-unit proportionality. -/
  exists_isLeftUnit_mul_eq :
    ∀ a b : R, Submodule.span R ({a} : Set R) = Submodule.span R ({b} : Set R) →
      ∃ v : R, IsLeftUnit v ∧ a = v * b

variable (R) in
/-- A ring `R` is *right uniquely generated* (right UG) if `a R = b R` implies `a = b * v` for
some right unit `v : R`. -/
class IsRightUGRing : Prop where
  /-- Principal right ideal equality implies right-unit proportionality. -/
  exists_isRightUnit_mul_eq :
    ∀ a b : R, Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) →
      ∃ v : R, IsRightUnit v ∧ a = b * v

variable (R) in
/-- A ring `R` is *partially unit-regular* if every von Neumann regular element of `R` is
unit-regular. -/
class IsPartiallyUnitRegularRing : Prop where
  /-- Every von Neumann regular element is unit-regular. -/
  isUnitRegularElem_of_isVonNeumannRegularElem :
    ∀ a : R, IsVonNeumannRegularElem a → Monoid.IsUnitRegularElem a

end Defs

section Canfell

variable {R : Type*} [Ring R]

private lemma span_leftAnnihilator_eq_top_iff {a b : R} :
    Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator b = ⊤ ↔ ∃ r : R, b = r * (a * b) := by
  rw [Submodule.eq_top_iff']
  refine ⟨fun h1 ↦ ?_, fun ⟨r, hr⟩ x ↦ ?_⟩
  · rcases Submodule.mem_sup.mp (h1 1) with ⟨x, hx, y, hy, hxy⟩
    rcases mem_span_singleton_left_iff.mp hx with ⟨r, rfl⟩
    rw [Ring.mem_leftAnnihilator_iff] at hy
    refine ⟨r, ?_⟩
    calc
      b = 1 * b := (one_mul b).symm
      _ = (r * a + y) * b := by rw [← hxy]
      _ = r * (a * b) + y * b := by noncomm_ring
      _ = r * (a * b) := by rw [hy, add_zero]
  · have hmem : 1 - r * a ∈ Ring.elemLeftAnnihilator b := by
      rw [Ring.mem_leftAnnihilator_iff]
      calc
        (1 - r * a) * b = b - r * (a * b) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hr
    have h1 : (1 : R) ∈ Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator b := by
      rw [← add_sub_cancel (r * a) 1]
      exact Submodule.add_mem_sup (mul_left_mem_span_singleton_left r a) hmem
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ x h1

private lemma span_rightAnnihilator_eq_top_iff {a b : R} :
    Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator b = ⊤ ↔
      ∃ r : R, b = (b * a) * r := by
  rw [Submodule.eq_top_iff']
  refine ⟨fun h1 ↦ ?_, fun ⟨r, hr⟩ x ↦ ?_⟩
  · rcases Submodule.mem_sup.mp (h1 1) with ⟨x, hx, y, hy, hxy⟩
    rcases mem_span_singleton_right_iff.mp hx with ⟨r, rfl⟩
    rw [Ring.mem_rightAnnihilator_iff] at hy
    refine ⟨r, ?_⟩
    calc
      b = b * 1 := (mul_one b).symm
      _ = b * (a * r + y) := by rw [← hxy]
      _ = (b * a) * r + b * y := by noncomm_ring
      _ = (b * a) * r := by rw [hy, add_zero]
  · have hmem : 1 - a * r ∈ Ring.elemRightAnnihilator b := by
      rw [Ring.mem_rightAnnihilator_iff]
      calc
        b * (1 - a * r) = b - (b * a) * r := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hr
    have h1 : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator b := by
      rw [← add_sub_cancel (a * r) 1]
      exact Submodule.add_mem_sup (mul_right_mem_span_singleton_right a r) hmem
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] using
      Submodule.smul_mem _ (MulOpposite.op x) h1

private lemma isUnit_of_isLeftUnit_of_isLeftUGRing [IsLeftUGRing R] {v : R}
    (hv : IsLeftUnit v) : IsUnit v := by
  rcases hv with ⟨w, hwv⟩
  let e := v * w
  have hspan : Submodule.span R ({w} : Set R) = Submodule.span R ({e} : Set R) := by
    apply le_antisymm
    · rw [span_singleton_left_le_iff]
      refine ⟨w, ?_⟩
      dsimp only [e]
      calc
        w = (w * v) * w := by rw [hwv, one_mul]
        _ = w * (v * w) := mul_assoc w v w
    · rw [span_singleton_left_le_iff]
      exact ⟨v, rfl⟩
  obtain ⟨z, ⟨t, htz⟩, hwze⟩ := IsLeftUGRing.exists_isLeftUnit_mul_eq w e hspan
  have hzv : z * v = 1 := by
    calc
      z * v = z * (v * 1) := by rw [mul_one]
      _ = z * (v * (w * v)) := by rw [hwv]
      _ = (z * e) * v := by dsimp only [e]; simp only [mul_assoc]
      _ = w * v := by rw [← hwze]
      _ = 1 := hwv
  have htv : t = v := by
    calc
      t = t * 1 := (mul_one t).symm
      _ = t * (z * v) := by rw [hzv]
      _ = (t * z) * v := (mul_assoc t z v).symm
      _ = v := by rw [htz, one_mul]
  have hvz : v * z = 1 := htv ▸ htz
  exact ⟨⟨v, z, hvz, hzv⟩, rfl⟩

private lemma isUnit_of_isRightUnit_of_isRightUGRing [IsRightUGRing R] {v : R}
    (hv : IsRightUnit v) : IsUnit v := by
  rcases hv with ⟨w, hvw⟩
  let e := w * v
  have hspan : Submodule.span Rᵐᵒᵖ ({w} : Set R) = Submodule.span Rᵐᵒᵖ ({e} : Set R) := by
    apply le_antisymm
    · rw [span_singleton_right_le_iff]
      refine ⟨w, ?_⟩
      dsimp only [e]
      calc
        w = w * (v * w) := by rw [hvw, mul_one]
        _ = (w * v) * w := (mul_assoc w v w).symm
    · rw [span_singleton_right_le_iff]
      exact ⟨v, rfl⟩
  obtain ⟨z, ⟨t, hzt⟩, hwez⟩ := IsRightUGRing.exists_isRightUnit_mul_eq w e hspan
  have hvz : v * z = 1 := by
    calc
      v * z = (1 * v) * z := by rw [one_mul]
      _ = ((v * w) * v) * z := by rw [hvw]
      _ = v * (e * z) := by dsimp only [e]; simp only [mul_assoc]
      _ = v * w := by rw [← hwez]
      _ = 1 := hvw
  have hvt : v = t := by
    calc
      v = v * 1 := (mul_one v).symm
      _ = v * (z * t) := by rw [hzt]
      _ = (v * z) * t := (mul_assoc v z t).symm
      _ = t := by rw [hvz, one_mul]
  have hzv : z * v = 1 := hvt.symm ▸ hzt
  exact ⟨⟨v, z, hvz, hzv⟩, rfl⟩

/-- Canfell's theorem (Theorem 21): a ring `R` is left annihilator-stable if and only if it is
left uniquely generated. -/
theorem isLeftASRing_iff_isLeftUGRing : IsLeftASRing R ↔ IsLeftUGRing R := by
  refine ⟨fun hAS ↦ ⟨fun a b hspan ↦ ?_⟩, fun hUG ↦ ⟨fun a b htop ↦ ?_⟩⟩
  · have ha : a ∈ Submodule.span R ({b} : Set R) := hspan ▸ Submodule.mem_span_singleton_self a
    have hb : b ∈ Submodule.span R ({a} : Set R) := hspan.symm ▸ Submodule.mem_span_singleton_self b
    rcases mem_span_singleton_left_iff.mp ha with ⟨r, rfl⟩
    rcases mem_span_singleton_left_iff.mp hb with ⟨s, hs⟩
    have htop : Ideal.span ({r} : Set R) ⊔ Ring.elemLeftAnnihilator b = ⊤ :=
      span_leftAnnihilator_eq_top_iff.mpr ⟨s, hs.symm⟩
    obtain ⟨u, ⟨uUnit, rfl⟩, hu_ann⟩ := hAS.isLeftASElem r b htop
    rw [Ring.mem_leftAnnihilator_iff, sub_mul] at hu_ann
    have hru : r * b = (uUnit : R) * b := sub_eq_zero.mp hu_ann
    exact ⟨(uUnit : R), ⟨(↑uUnit⁻¹ : R), uUnit.inv_mul⟩, hru⟩
  · obtain ⟨r, hr⟩ := span_leftAnnihilator_eq_top_iff.mp htop
    have hspan : Submodule.span R ({a * b} : Set R) = Submodule.span R ({b} : Set R) := by
      apply le_antisymm
      · rw [span_singleton_left_le_iff]; exact ⟨a, rfl⟩
      · rw [span_singleton_left_le_iff]; exact ⟨r, hr⟩
    obtain ⟨v, hv, habv⟩ := hUG.exists_isLeftUnit_mul_eq (a * b) b hspan
    refine ⟨v, isUnit_of_isLeftUnit_of_isLeftUGRing hv, ?_⟩
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, habv, sub_self]

/-- Right-handed version of Canfell's theorem: `R` is right annihilator-stable if and only if
it is right uniquely generated. -/
theorem isRightASRing_iff_isRightUGRing : IsRightASRing R ↔ IsRightUGRing R := by
  refine ⟨fun hAS ↦ ⟨fun a b hspan ↦ ?_⟩, fun hUG ↦ ⟨fun a b htop ↦ ?_⟩⟩
  · have ha : a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) :=
      hspan ▸ Submodule.mem_span_singleton_self a
    have hb : b ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
      hspan.symm ▸ Submodule.mem_span_singleton_self b
    rcases mem_span_singleton_right_iff.mp ha with ⟨r, rfl⟩
    rcases mem_span_singleton_right_iff.mp hb with ⟨s, hs⟩
    have htop : Submodule.span Rᵐᵒᵖ ({r} : Set R) ⊔ Ring.elemRightAnnihilator b = ⊤ :=
      span_rightAnnihilator_eq_top_iff.mpr ⟨s, hs.symm⟩
    obtain ⟨u, ⟨uUnit, rfl⟩, hu_ann⟩ := hAS.isRightASElem r b htop
    rw [Ring.mem_rightAnnihilator_iff, mul_sub] at hu_ann
    have hbu : b * r = b * (uUnit : R) := sub_eq_zero.mp hu_ann
    exact ⟨(uUnit : R), ⟨(↑uUnit⁻¹ : R), uUnit.mul_inv⟩, hbu⟩
  · obtain ⟨r, hr⟩ := span_rightAnnihilator_eq_top_iff.mp htop
    have hspan : Submodule.span Rᵐᵒᵖ ({b * a} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) := by
      apply le_antisymm
      · rw [span_singleton_right_le_iff]; exact ⟨a, rfl⟩
      · rw [span_singleton_right_le_iff]; exact ⟨r, hr⟩
    obtain ⟨v, hv, hbav⟩ := hUG.exists_isRightUnit_mul_eq (b * a) b hspan
    refine ⟨v, isUnit_of_isRightUnit_of_isRightUGRing hv, ?_⟩
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, hbav, sub_self]

end Canfell

/-! ### 2. Outer-Inverse Union Descriptions of Annihilator Complements -/

section OuterAnnihilators

variable {R : Type*} [Ring R]

/-- Universal inclusion in any ring `R`: `⋃ x ∈ T(a), x R ⊆ {b | R a + ann_l(b) = R}`
(Section 2, line 652). -/
theorem iUnion_mul_right_outerInverses_subset_leftAnnihilator_top (a : R) :
    (⋃ x ∈ outerInverses a, Set.range (x * ·)) ⊆
      {b : R | Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator b = ⊤} := by
  rintro b hb
  simp only [Set.mem_iUnion, Set.mem_range, mem_outerInverses_iff, isOuterInverse_iff] at hb
  rcases hb with ⟨x, hx, r, rfl⟩
  rw [Set.mem_ofPred_eq, span_leftAnnihilator_eq_top_iff]
  refine ⟨x, ?_⟩
  calc
    x * r = (x * a * x) * r := by rw [hx]
    _ = x * (a * (x * r)) := by simp only [mul_assoc]

/-- In an exchange ring `R`, `{b : R | R a + ann_l(b) = R} = ⋃ x ∈ T(a), x R` (Lemma 22). -/
theorem setOf_span_sup_leftAnnihilator_eq_top_eq_iUnion [Ring.IsExchangeRing R] (a : R) :
    {b : R | Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator b = ⊤} =
      ⋃ x ∈ outerInverses a, Set.range (x * ·) := by
  apply Set.Subset.antisymm _ (iUnion_mul_right_outerInverses_subset_leftAnnihilator_top a)
  intro b hb
  rw [Set.mem_ofPred_eq, span_leftAnnihilator_eq_top_iff] at hb
  rcases hb with ⟨r, hr⟩
  have hex : Ring.IsExchangeElem (r * a) := Ring.IsExchangeRing.isExchangeElem (r * a)
  rcases Ring.isExchangeElem_iff_exists_mul.mp hex with ⟨e, u, v, he, hu, hv⟩
  have heb : e * b = b := by
    have h1 : (1 - r * a) * b = 0 := by
      calc
        (1 - r * a) * b = b - r * (a * b) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hr
    have h2 : (1 - e) * b = 0 := by
      calc
        (1 - e) * b = v * ((1 - r * a) * b) := by rw [← hv, mul_assoc]
        _ = 0 := by rw [h1, mul_zero]
    have hsub : b - e * b = 0 := by
      calc
        b - e * b = (1 - e) * b := by noncomm_ring
        _ = 0 := h2
    exact (sub_eq_zero.mp hsub).symm
  let x := e * u * r
  have hxa : x * a = e := by
    dsimp only [x]
    calc
      e * u * r * a = e * (u * (r * a)) := by simp only [mul_assoc]
      _ = e * e := by rw [hu]
      _ = e := he.eq
  have hx : x ∈ outerInverses a := by
    rw [mem_outerInverses_iff, isOuterInverse_iff]
    calc
      x * a * x = e * (e * u * r) := by rw [hxa]
      _ = (e * e) * u * r := by simp only [mul_assoc]
      _ = e * u * r := by rw [he.eq]
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨x, hx, a * b, ?_⟩
  calc
    x * (a * b) = (x * a) * b := (mul_assoc x a b).symm
    _ = e * b := by rw [hxa]
    _ = b := heb

/-- Right-ideal exchange decomposition from `Ring.IsExchangeElem`: if `x` is an exchange element
of `R`, there exists an idempotent `h` with `h ∈ x R` and `1 - h ∈ (1 - x) R`. -/
private lemma exists_right_exchange_idem {x : R} (hx : Ring.IsExchangeElem x) :
    ∃ h a b : R, IsIdempotentElem h ∧ x * a = h ∧ (1 - x) * b = 1 - h := by
  rcases Ring.isExchangeElem_iff_exists_mul.mp hx with ⟨e, r₀, s₀, he, hr₀, hs₀⟩
  let r := e * r₀
  let s := (1 - e) * s₀
  have hr : r * x = e := by dsimp only [r]; rw [mul_assoc, hr₀, he.eq]
  have hs : s * (1 - x) = 1 - e := by dsimp only [s]; rw [mul_assoc, hs₀, he.one_sub.eq]
  have h1er : (1 - e) * r = 0 := by dsimp only [r]; rw [← mul_assoc, he.one_sub_mul_self, zero_mul]
  have h1es : (1 - e) * s = s := by dsimp only [s]; rw [← mul_assoc, he.one_sub.eq]
  let f := x * r
  have hf : IsIdempotentElem f := by
    rw [IsIdempotentElem]
    dsimp only [f]
    calc
      (x * r) * (x * r) = x * ((r * x) * r) := by simp only [mul_assoc]
      _ = x * (e * r) := by rw [hr]
      _ = x * r := by
        have her : e * r = r := by dsimp only [r]; rw [← mul_assoc, he.eq]
        rw [her]
  let w := 1 + x * (s - r)
  have h1f_eq : 1 - f = w * (1 - x) := by
    dsimp only [f, w]
    have h1r : 1 - r = (s - r) * (1 - x) := by
      calc
        1 - r = (e + (1 - e)) - r := by rw [add_sub_cancel]
        _ = (r * x + s * (1 - x)) - r := by rw [hr, hs]
        _ = (s - r) * (1 - x) := by noncomm_ring
    calc
      1 - x * r = (1 - x) + x * (1 - r) := by noncomm_ring
      _ = (1 - x) + x * ((s - r) * (1 - x)) := by rw [h1r]
      _ = (1 + x * (s - r)) * (1 - x) := by noncomm_ring
  have h1fw : (1 - f) * w = 1 - x * r + x * s := by
    dsimp only [f, w]
    calc
      (1 - x * r) * (1 + x * (s - r))
        = 1 - x * r + (x - x * (r * x)) * (s - r) := by noncomm_ring
      _ = 1 - x * r + x * ((1 - e) * s - (1 - e) * r) := by rw [hr]; noncomm_ring
      _ = 1 - x * r + x * s := by rw [h1es, h1er, sub_zero]
  let k := (1 - x) * ((1 - f) * w)
  have hk : IsIdempotentElem k := by
    rw [IsIdempotentElem]
    calc
      k * k = (1 - x) * (((1 - f) * (w * (1 - x))) * ((1 - f) * w)) := by
        dsimp only [k]; simp only [mul_assoc]
      _ = (1 - x) * (((1 - f) * (1 - f)) * ((1 - f) * w)) := by rw [← h1f_eq]
      _ = (1 - x) * ((1 - f) * ((1 - f) * w)) := by rw [hf.one_sub.eq]
      _ = (1 - x) * (((1 - f) * (1 - f)) * w) := by simp only [mul_assoc]
      _ = k := by rw [hf.one_sub.eq]
  refine ⟨1 - k, (r - s) + (1 - f) * w, (1 - f) * w, hk.one_sub, ?_, ?_⟩
  · calc
      x * ((r - s) + (1 - f) * w)
        = (x * r - x * s) + x * ((1 - f) * w) := by noncomm_ring
      _ = (1 - (1 - f) * w) + x * ((1 - f) * w) := by rw [h1fw]; noncomm_ring
      _ = 1 - (1 - x) * ((1 - f) * w) := by noncomm_ring
      _ = 1 - k := rfl
  · calc
      (1 - x) * ((1 - f) * w) = k := rfl
      _ = 1 - (1 - k) := (sub_sub_cancel 1 k).symm

/-- Universal inclusion in any ring `R`: `⋃ x ∈ T(a), R x ⊆ {b | a R + ann_r(b) = R}`. -/
theorem iUnion_mul_left_outerInverses_subset_rightAnnihilator_top (a : R) :
    (⋃ x ∈ outerInverses a, Set.range (· * x)) ⊆
      {b : R | Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator b = ⊤} := by
  rintro b hb
  simp only [Set.mem_iUnion, Set.mem_range, mem_outerInverses_iff, isOuterInverse_iff] at hb
  rcases hb with ⟨x, hx, r, rfl⟩
  rw [Set.mem_ofPred_eq, span_rightAnnihilator_eq_top_iff]
  refine ⟨x, ?_⟩
  calc
    r * x = r * (x * a * x) := by rw [hx]
    _ = ((r * x) * a) * x := by simp only [mul_assoc]

/-- Right-ideal analogue of Lemma 22 (Remark 23): in an exchange ring `R`,
`{b : R | a R + ann_r(b) = R} = ⋃ x ∈ T(a), R x`. -/
theorem setOf_span_sup_rightAnnihilator_eq_top_eq_iUnion [Ring.IsExchangeRing R] (a : R) :
    {b : R | Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator b = ⊤} =
      ⋃ x ∈ outerInverses a, Set.range (· * x) := by
  apply Set.Subset.antisymm _ (iUnion_mul_left_outerInverses_subset_rightAnnihilator_top a)
  intro b hb
  rw [Set.mem_ofPred_eq, span_rightAnnihilator_eq_top_iff] at hb
  rcases hb with ⟨r, hr⟩
  have hex : Ring.IsExchangeElem (a * r) := Ring.IsExchangeRing.isExchangeElem (a * r)
  obtain ⟨h, u, v, hh, hu, hv⟩ := exists_right_exchange_idem hex
  have hbh : b * h = b := by
    have h1 : b * (1 - a * r) = 0 := by
      calc
        b * (1 - a * r) = b - (b * a) * r := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hr
    have h2 : b * (1 - h) = 0 := by
      calc
        b * (1 - h) = (b * (1 - a * r)) * v := by rw [← hv, mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    have hsub : b - b * h = 0 := by
      calc
        b - b * h = b * (1 - h) := by noncomm_ring
        _ = 0 := h2
    exact (sub_eq_zero.mp hsub).symm
  let x := r * u * h
  have hax : a * x = h := by
    dsimp only [x]
    calc
      a * (r * u * h) = ((a * r) * u) * h := by simp only [mul_assoc]
      _ = h * h := by rw [hu]
      _ = h := hh.eq
  have hx : x ∈ outerInverses a := by
    rw [mem_outerInverses_iff, isOuterInverse_iff]
    calc
      x * a * x = x * (a * x) := mul_assoc x a x
      _ = (r * u * h) * h := by rw [hax]
      _ = r * u * (h * h) := by simp only [mul_assoc]
      _ = x := by rw [hh.eq]
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨x, hx, b * a, ?_⟩
  calc
    (b * a) * x = b * (a * x) := mul_assoc b a x
    _ = b * h := by rw [hax]
    _ = b := hbh

end OuterAnnihilators

end Papers.arxiv_2610_20760
