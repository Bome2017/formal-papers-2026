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

public import PaperLib.RingTheory.UnimodularRow.SemisimpleStableRange
public import Papers.arxiv_2610_20760.AnnihilatorStability

import Mathlib.Tactic.NoncommRing

/-!
# Partial Unit-Regularity, Marks's and Khurana–Lam's Theorems, and Stable Range One

This module establishes the outer-inverse characterizations of partially unit-regular rings and
their consequences for regular rings, exchange rings, and Bass stable range one:

1. **Partially unit-regular rings (`isPartiallyUnitRegularRing_tfae`,
   `isPartiallyUnitRegularRing_iff_right`)**: equivalence between partial unit-regularity and
   unit approximation modulo `ann_r(x) ∩ ann_l(x)` (or `ann_l(x)`, or `ann_r(x)`) for every
   `a ∈ R` and `x ∈ T(a)`.
2. **Exchange-ring AS equivalence (`isLeftASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing`,
   `isRightASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing`)**: in any exchange ring,
   being left (or right) AS is equivalent to being partially unit-regular.
3. **Marks's theorem (`isUnitRegular_iff_isLeftUGRing_of_isRegular`)**: a von Neumann regular ring
   is unit-regular if and only if it is left UG.
4. **Khurana–Lam symmetry (`isLeftUGRing_iff_isRightUGRing_of_isExchangeRing`)**: an exchange
   ring is left UG if and only if it is right UG.
5. **Chen's outer-inverse stable range one criterion (`hasStableRangeOne_tfae_of_isExchangeRing`)**:
   an exchange ring has Bass stable range one if and only if for every regular `a` and every
   `a⁺ ∈ T(a)` (equivalently, every `a⁺ ∈ Ref(a)`), there exist `e ∈ ann_r(a⁺) ∩ ann_l(a⁺)` and
   a unit `u` with `a = e + u`.

## Main declarations

- `isPartiallyUnitRegularRing_tfae`, `isPartiallyUnitRegularRing_iff_right`.
- `isLeftASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing`,
  `isRightASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing`.
- `isUnitRegular_iff_isLeftUGRing_of_isRegular`,
  `isLeftUGRing_iff_isRightUGRing_of_isExchangeRing`,
  `hasStableRangeOne_tfae_of_isExchangeRing`.
-/

public section

namespace Papers.arxiv_2610_20760

section PartiallyUnitRegular

variable {R : Type*} [Ring R]

/-- Characterization of partially unit-regular rings via unit approximation modulo outer-inverse
annihilators (Corollary 24). -/
theorem isPartiallyUnitRegularRing_tfae :
    List.TFAE [
      IsPartiallyUnitRegularRing R,
      ∀ a : R, ∀ x ∈ outerInverses a,
        ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator x ∧
          a - u ∈ Ring.elemRightAnnihilator x,
      ∀ a : R, ∀ x ∈ outerInverses a,
        ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator x
    ] := by
  tfae_have 1 → 2 := by
    intro hpur a x hx
    have hx_reg : IsVonNeumannRegularElem x := ⟨a, hx.eq⟩
    have hx_ur : Monoid.IsUnitRegularElem x :=
      hpur.isUnitRegularElem_of_isVonNeumannRegularElem x hx_reg
    have ha'_out : a * x * a ∈ outerInverses x := by
      rw [mem_outerInverses_iff, isOuterInverse_iff]
      calc
        (a * x * a) * x * (a * x * a) = a * ((x * a * x) * (a * x * a)) := by simp only [mul_assoc]
        _ = a * (x * (a * (x * a))) := by rw [hx.eq]; simp only [mul_assoc]
        _ = a * ((x * a * x) * a) := by simp only [mul_assoc]
        _ = a * (x * a) := by rw [hx.eq]
        _ = a * x * a := (mul_assoc a x a).symm
    have h12 :
        Monoid.IsUnitRegularElem x ↔
          ∀ y ∈ outerInverses x, ∃ s : R, IsUnit s ∧ IsUnit (y + (1 - y * x) * s * (1 - x * y)) :=
      (isUnitRegularElem_outer_inverse_tfae hx_reg).out 1 2
    obtain ⟨s, _, hu⟩ := h12.mp hx_ur (a * x * a) ha'_out
    let u := a * x * a + (1 - a * x * a * x) * s * (1 - x * (a * x * a))
    have hu_eq : u = a * x * a + (1 - a * x) * s * (1 - x * a) := by
      dsimp only [u]
      have h1 : a * x * a * x = a * x := by
        calc
          a * x * a * x = a * (x * a * x) := by simp only [mul_assoc]
          _ = a * x := by rw [hx.eq]
      have h2 : x * (a * x * a) = x * a := by
        calc
          x * (a * x * a) = (x * a * x) * a := by simp only [mul_assoc]
          _ = x * a := by rw [hx.eq]
      rw [h1, h2]
    refine ⟨u, hu, ?_, ?_⟩
    · rw [Ring.mem_leftAnnihilator_iff, hu_eq]
      calc
        (a - (a * x * a + (1 - a * x) * s * (1 - x * a))) * x
          = a * x - a * (x * a * x) - (1 - a * x) * s * (x - x * a * x) := by noncomm_ring
        _ = 0 := by rw [hx.eq]; noncomm_ring
    · rw [Ring.mem_rightAnnihilator_iff, hu_eq]
      calc
        x * (a - (a * x * a + (1 - a * x) * s * (1 - x * a)))
          = x * a - (x * a * x) * a - (x - x * a * x) * s * (1 - x * a) := by noncomm_ring
        _ = 0 := by rw [hx.eq]; noncomm_ring
  tfae_have 2 → 3 := fun h a x hx ↦ let ⟨u, hu, hl, _⟩ := h a x hx; ⟨u, hu, hl⟩
  tfae_have 3 → 1 := by
    intro hall
    refine ⟨fun a ha ↦ ?_⟩
    rcases ha with ⟨z, hz⟩
    let x := z * a * z
    have hx_ref : x ∈ reflexiveInverses a :=
      mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
    obtain ⟨u, hu, hl⟩ := hall a x hx_ref.2
    rw [Ring.mem_leftAnnihilator_iff] at hl
    have hax : a * x = u * x := sub_eq_zero.mp (by simpa [sub_mul] using hl)
    rcases hu with ⟨uUnit, rfl⟩
    refine ⟨uUnit⁻¹, ?_⟩
    calc
      a * (↑uUnit⁻¹ : R) * a = a * (↑uUnit⁻¹ : R) * (a * x * a) := by rw [hx_ref.1]
      _ = a * ((↑uUnit⁻¹ : R) * (a * x)) * a := by simp only [mul_assoc]
      _ = a * ((↑uUnit⁻¹ : R) * ((uUnit : R) * x)) * a := by rw [hax]
      _ = a * (((↑uUnit⁻¹ : R) * (uUnit : R)) * x) * a := by simp only [mul_assoc]
      _ = a * x * a := by rw [uUnit.inv_mul, one_mul]
      _ = a := hx_ref.1
  tfae_finish

/-- Right-handed characterization of partially unit-regular rings. -/
theorem isPartiallyUnitRegularRing_iff_right :
    IsPartiallyUnitRegularRing R ↔
      ∀ a : R, ∀ x ∈ outerInverses a,
        ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemRightAnnihilator x := by
  have h12 :
      IsPartiallyUnitRegularRing R ↔
        ∀ a : R, ∀ x ∈ outerInverses a,
          ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator x ∧
            a - u ∈ Ring.elemRightAnnihilator x :=
    (isPartiallyUnitRegularRing_tfae (R := R)).out 1 2
  refine ⟨fun h a x hx ↦ let ⟨u, hu, _, hr⟩ := h12.mp h a x hx; ⟨u, hu, hr⟩, fun hall ↦ ?_⟩
  refine ⟨fun a ha ↦ ?_⟩
  rcases ha with ⟨z, hz⟩
  let x := z * a * z
  have hx_ref : x ∈ reflexiveInverses a :=
    mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
  obtain ⟨u, hu, hr⟩ := hall a x hx_ref.2
  rw [Ring.mem_rightAnnihilator_iff] at hr
  have hxa : x * a = x * u := sub_eq_zero.mp (by simpa [mul_sub] using hr)
  rcases hu with ⟨uUnit, rfl⟩
  refine ⟨uUnit⁻¹, ?_⟩
  calc
    a * (↑uUnit⁻¹ : R) * a = (a * x * a) * (↑uUnit⁻¹ : R) * a := by rw [hx_ref.1]
    _ = a * ((x * a) * (↑uUnit⁻¹ : R)) * a := by simp only [mul_assoc]
    _ = a * ((x * (uUnit : R)) * (↑uUnit⁻¹ : R)) * a := by rw [hxa]
    _ = a * (x * ((uUnit : R) * (↑uUnit⁻¹ : R))) * a := by simp only [mul_assoc]
    _ = a * x * a := by rw [uUnit.mul_inv, mul_one]
    _ = a := hx_ref.1

/-- In an exchange ring `R`, `IsLeftASRing R` is equivalent to `IsPartiallyUnitRegularRing R`. -/
theorem isLeftASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing [Ring.IsExchangeRing R] :
    IsLeftASRing R ↔ IsPartiallyUnitRegularRing R := by
  have h13 :
      IsPartiallyUnitRegularRing R ↔
        ∀ a : R, ∀ x ∈ outerInverses a,
          ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator x :=
    (isPartiallyUnitRegularRing_tfae (R := R)).out 1 3
  refine ⟨fun hAS ↦ h13.mpr fun a x hx ↦ ?_,
    fun hpur ↦ ⟨fun a ↦ isLeftASElem_iff.mpr fun b hb ↦ ?_⟩⟩
  · have htop : Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator x = ⊤ :=
      iUnion_mul_right_outerInverses_subset_leftAnnihilator_top a
        (Set.mem_iUnion₂.mpr ⟨x, hx, ⟨1, mul_one x⟩⟩)
    exact (isLeftASElem_iff.mp (hAS.isLeftASElem a)) x htop
  · have hmem : b ∈ {c : R | Ideal.span ({a} : Set R) ⊔ Ring.elemLeftAnnihilator c = ⊤} := hb
    rw [setOf_span_sup_leftAnnihilator_eq_top_eq_iUnion a] at hmem
    simp only [Set.mem_iUnion, Set.mem_range] at hmem
    rcases hmem with ⟨x, hx, r, rfl⟩
    obtain ⟨u, hu, hl⟩ := h13.mp hpur a x hx
    rw [Ring.mem_leftAnnihilator_iff] at hl
    refine ⟨u, hu, ?_⟩
    rw [Ring.mem_leftAnnihilator_iff]
    calc
      (a - u) * (x * r) = ((a - u) * x) * r := (mul_assoc (a - u) x r).symm
      _ = 0 := by rw [hl, zero_mul]

/-- In an exchange ring `R`, `IsRightASRing R` is equivalent to `IsPartiallyUnitRegularRing R`. -/
theorem isRightASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing [Ring.IsExchangeRing R] :
    IsRightASRing R ↔ IsPartiallyUnitRegularRing R := by
  refine ⟨fun hAS ↦ (isPartiallyUnitRegularRing_iff_right (R := R)).mpr fun a x hx ↦ ?_,
    fun hpur ↦ ⟨fun a ↦ isRightASElem_iff.mpr fun b hb ↦ ?_⟩⟩
  · have htop : Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator x = ⊤ :=
      iUnion_mul_left_outerInverses_subset_rightAnnihilator_top a
        (Set.mem_iUnion₂.mpr ⟨x, hx, ⟨1, one_mul x⟩⟩)
    exact (isRightASElem_iff.mp (hAS.isRightASElem a)) x htop
  · have hmem :
        b ∈ {c : R | Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ Ring.elemRightAnnihilator c = ⊤} := hb
    rw [setOf_span_sup_rightAnnihilator_eq_top_eq_iUnion a] at hmem
    simp only [Set.mem_iUnion, Set.mem_range] at hmem
    rcases hmem with ⟨x, hx, r, rfl⟩
    obtain ⟨u, hu, hr⟩ := (isPartiallyUnitRegularRing_iff_right (R := R)).mp hpur a x hx
    rw [Ring.mem_rightAnnihilator_iff] at hr
    refine ⟨u, hu, ?_⟩
    rw [Ring.mem_rightAnnihilator_iff]
    calc
      (r * x) * (a - u) = r * (x * (a - u)) := mul_assoc r x (a - u)
      _ = 0 := by rw [hr, mul_zero]

/-- Marks's theorem (Corollary 25): a von Neumann regular ring `R` is unit-regular if and only if
it is left uniquely generated. -/
theorem isUnitRegular_iff_isLeftUGRing_of_isRegular
    (hreg : ∀ a : R, IsVonNeumannRegularElem a) :
    Monoid.IsUnitRegular R ↔ IsLeftUGRing R := by
  have hex : Ring.IsExchangeRing R := ⟨fun a ↦ by
    rcases hreg a with ⟨z, hz⟩
    let f := z * a
    have ha1f : a * (1 - f) = 0 := by
      dsimp only [f]
      calc
        a * (1 - z * a) = a - a * z * a := by noncomm_ring
        _ = a - a := by rw [hz.eq]
        _ = 0 := sub_self a
    have h1a1f : (1 - a) * (1 - f) = 1 - f := by
      calc
        (1 - a) * (1 - f) = (1 - f) - a * (1 - f) := by noncomm_ring
        _ = 1 - f := by rw [ha1f, sub_zero]
    rcases hreg (1 - f) with ⟨w, hw⟩
    let g := (1 - f) * w * (1 - a)
    have hg1f : g * (1 - f) = 1 - f := by
      dsimp only [g]
      calc
        (1 - f) * w * (1 - a) * (1 - f) = (1 - f) * w * ((1 - a) * (1 - f)) := by
          simp only [mul_assoc]
        _ = (1 - f) * w * (1 - f) := by rw [h1a1f]
        _ = 1 - f := hw.eq
    have hg : IsIdempotentElem g := by
      rw [IsIdempotentElem]
      calc
        g * g = (g * (1 - f)) * (w * (1 - a)) := by
          dsimp only [g]; simp only [mul_assoc]
        _ = (1 - f) * (w * (1 - a)) := by rw [hg1f]
        _ = g := by dsimp only [g]; simp only [mul_assoc]
    have h1g1f : (1 - g) * (1 - f) = 0 := by
      calc
        (1 - g) * (1 - f) = (1 - f) - g * (1 - f) := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hg1f.symm
    refine ⟨1 - g, hg.one_sub, ?_, ?_⟩
    · rw [Ideal.mem_span_singleton']
      refine ⟨(1 - g) * z, ?_⟩
      calc
        ((1 - g) * z) * a = (1 - g) * f := by dsimp only [f]; simp only [mul_assoc]
        _ = (1 - g) * f + (1 - g) * (1 - f) := by rw [h1g1f, add_zero]
        _ = 1 - g := by noncomm_ring
    · rw [Ideal.mem_span_singleton']
      refine ⟨(1 - f) * w, ?_⟩
      calc
        ((1 - f) * w) * (1 - a) = g := rfl
        _ = 1 - (1 - g) := (sub_sub_cancel 1 g).symm⟩
  rw [← isLeftASRing_iff_isLeftUGRing,
    isLeftASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing]
  exact ⟨fun hur ↦ ⟨fun a _ ↦ hur a⟩, fun hpur a ↦
    hpur.isUnitRegularElem_of_isVonNeumannRegularElem a (hreg a)⟩

/-- Khurana–Lam symmetry theorem (Theorem 26): an exchange ring `R` is left uniquely generated
if and only if it is right uniquely generated. -/
theorem isLeftUGRing_iff_isRightUGRing_of_isExchangeRing [Ring.IsExchangeRing R] :
    IsLeftUGRing R ↔ IsRightUGRing R := by
  rw [← isLeftASRing_iff_isLeftUGRing, ← isRightASRing_iff_isRightUGRing,
    isLeftASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing,
    isRightASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing]

/-- Every partially unit-regular ring is directly finite (`IsDedekindFiniteMonoid`). -/
private lemma isDedekindFiniteMonoid_of_isPartiallyUnitRegularRing
    [hpur : IsPartiallyUnitRegularRing R] : IsDedekindFiniteMonoid R := by
  refine ⟨fun {p q} hpq ↦ ?_⟩
  have hp_reg : IsVonNeumannRegularElem p := ⟨q, by rw [isInnerInverse_iff, hpq, one_mul]⟩
  obtain ⟨u, hu⟩ := hpur.isUnitRegularElem_of_isVonNeumannRegularElem p hp_reg
  have hpu : p * (u : R) = 1 := by
    calc
      p * (u : R) = (p * (u : R)) * 1 := (mul_one _).symm
      _ = (p * (u : R)) * (p * q) := by rw [hpq]
      _ = (p * (u : R) * p) * q := by simp only [mul_assoc]
      _ = p * q := by rw [hu]
      _ = 1 := hpq
  have hup : (u : R) * p = 1 := by
    calc
      (u : R) * p = ((u : R) * p) * 1 := (mul_one _).symm
      _ = ((u : R) * p) * ((u : R) * (↑u⁻¹ : R)) := by rw [u.mul_inv]
      _ = (u : R) * (p * (u : R)) * (↑u⁻¹ : R) := by simp only [mul_assoc]
      _ = (u : R) * 1 * (↑u⁻¹ : R) := by rw [hpu]
      _ = (u : R) * (↑u⁻¹ : R) := by rw [mul_one]
      _ = 1 := u.mul_inv
  have hqu : q = (u : R) := by
    calc
      q = 1 * q := (one_mul q).symm
      _ = ((u : R) * p) * q := by rw [hup]
      _ = (u : R) * (p * q) := mul_assoc (u : R) p q
      _ = (u : R) * 1 := by rw [hpq]
      _ = (u : R) := mul_one _
  rw [hqu, hup]

/-- Chen's outer-inverse criterion for Bass stable range one in exchange rings (Corollary 27 and
Remark 28): an exchange ring `R` has stable range one if and only if for every von Neumann
regular `a : R` and every outer inverse `aPlus ∈ T(a)` (equivalently, every reflexive inverse
`aPlus ∈ Ref(a)`), there exist `e ∈ ann_r(aPlus) ∩ ann_l(aPlus)` and a unit `u` with
`a = e + u`. -/
theorem hasStableRangeOne_tfae_of_isExchangeRing [Ring.IsExchangeRing R] :
    List.TFAE [
      Ring.HasStableRangeOne R,
      ∀ a : R, IsVonNeumannRegularElem a → ∀ aPlus ∈ outerInverses a,
        ∃ e u : R, e ∈ Ring.elemLeftAnnihilator aPlus ∧
          e ∈ Ring.elemRightAnnihilator aPlus ∧ IsUnit u ∧ a = e + u,
      ∀ a : R, IsVonNeumannRegularElem a → ∀ aPlus ∈ reflexiveInverses a,
        ∃ e u : R, e ∈ Ring.elemLeftAnnihilator aPlus ∧
          e ∈ Ring.elemRightAnnihilator aPlus ∧ IsUnit u ∧ a = e + u
    ] := by
  tfae_have 1 → 2 := by
    intro hsr1
    have hAS : IsLeftASRing R := ⟨fun a ↦ isLeftASElem_iff.mpr fun b htop ↦ by
      obtain ⟨y, hy, hu⟩ :=
        Ring.HasStableRangeOne.exists_mem_isUnit_add_of_span_sup_eq_top htop
      refine ⟨a + y, hu, ?_⟩
      have heq : a - (a + y) = -y := by noncomm_ring
      rw [heq]
      exact (Ring.elemLeftAnnihilator b).neg_mem hy⟩
    have hpur : IsPartiallyUnitRegularRing R :=
      isLeftASRing_iff_isPartiallyUnitRegularRing_of_isExchangeRing.mp hAS
    have h12 :
        IsPartiallyUnitRegularRing R ↔
          ∀ a : R, ∀ x ∈ outerInverses a,
            ∃ u : R, IsUnit u ∧ a - u ∈ Ring.elemLeftAnnihilator x ∧
              a - u ∈ Ring.elemRightAnnihilator x :=
      (isPartiallyUnitRegularRing_tfae (R := R)).out 1 2
    intro a _ aPlus haPlus
    obtain ⟨u, hu, hl, hr⟩ := h12.mp hpur a aPlus haPlus
    exact ⟨a - u, u, hl, hr, hu, (sub_add_cancel a u).symm⟩
  tfae_have 2 → 3 := fun h a ha aPlus haPlus ↦ h a ha aPlus haPlus.2
  tfae_have 3 → 1 := by
    intro hall
    have hpur : IsPartiallyUnitRegularRing R := ⟨fun a ha ↦ by
      rcases ha with ⟨z, hz⟩
      let x := z * a * z
      have hx_ref : x ∈ reflexiveInverses a :=
        mem_reflexiveInverses_mul_self_of_mem_innerInverses hz
      obtain ⟨e, u, hl, _, hu, ha_eq⟩ := hall a ⟨z, hz⟩ x hx_ref
      rw [Ring.mem_leftAnnihilator_iff] at hl
      have hux : u * x = a * x := by
        calc
          u * x = (e + u) * x := by rw [add_mul, hl, zero_add]
          _ = a * x := by rw [← ha_eq]
      rcases hu with ⟨uUnit, rfl⟩
      refine ⟨uUnit⁻¹, ?_⟩
      calc
        a * (↑uUnit⁻¹ : R) * a = a * (↑uUnit⁻¹ : R) * (a * x * a) := by rw [hx_ref.1]
        _ = a * ((↑uUnit⁻¹ : R) * (a * x)) * a := by simp only [mul_assoc]
        _ = a * ((↑uUnit⁻¹ : R) * ((uUnit : R) * x)) * a := by rw [← hux]
        _ = a * (((↑uUnit⁻¹ : R) * (uUnit : R)) * x) * a := by simp only [mul_assoc]
        _ = a * x * a := by rw [uUnit.inv_mul, one_mul]
        _ = a := hx_ref.1⟩
    have : IsDedekindFiniteMonoid R := isDedekindFiniteMonoid_of_isPartiallyUnitRegularRing
    rw [Ring.hasStableRangeOne_iff_forall_span_sup_eq_top]
    intro a J htop
    rw [Ideal.eq_top_iff_one] at htop
    rcases Submodule.mem_sup.mp htop with ⟨w, hw, y, hy, hwy⟩
    rcases Ideal.mem_span_singleton'.mp hw with ⟨r, rfl⟩
    have hex : Ring.IsExchangeElem (r * a) := Ring.IsExchangeRing.isExchangeElem (r * a)
    rcases Ring.isExchangeElem_iff_exists_mul.mp hex with ⟨e, s, t, he, hs, ht⟩
    have h1e_mem : 1 - e ∈ J := by
      have h1ra : 1 - r * a = y := sub_eq_iff_eq_add'.mpr hwy.symm
      rw [← ht, h1ra]
      exact J.mul_mem_left t hy
    let x := e * s * r
    have hxa : x * a = e := by
      dsimp only [x]
      calc
        e * s * r * a = e * (s * (r * a)) := by simp only [mul_assoc]
        _ = e * e := by rw [hs]
        _ = e := he.eq
    have hxax : x * a * x = x := by
      dsimp only [x]
      calc
        (e * s * r) * a * (e * s * r) = ((e * s * r) * a) * (e * s * r) := rfl
        _ = e * (e * s * r) := by rw [hxa]
        _ = (e * e) * s * r := by simp only [mul_assoc]
        _ = e * s * r := by rw [he.eq]
    have hx_reg : IsVonNeumannRegularElem x := ⟨a, hxax⟩
    obtain ⟨u, hu⟩ := hpur.isUnitRegularElem_of_isVonNeumannRegularElem x hx_reg
    let f := x * (u : R)
    let g := (u : R) * x
    let h := a * x
    have hf : f * f = f := by
      dsimp only [f]
      calc
        (x * (u : R)) * (x * (u : R)) = (x * (u : R) * x) * (u : R) := by simp only [mul_assoc]
        _ = x * (u : R) := by rw [hu]
    have hfe : f * e = e := by
      dsimp only [f]
      calc
        (x * (u : R)) * e = (x * (u : R)) * (x * a) := by rw [← hxa]
        _ = (x * (u : R) * x) * a := by simp only [mul_assoc]
        _ = x * a := by rw [hu]
        _ = e := hxa
    have h1f_mem : 1 - f ∈ J := by
      have h1fe : (1 - f) * (1 - e) = 1 - f := by
        calc
          (1 - f) * (1 - e) = 1 - f - e + f * e := by noncomm_ring
          _ = 1 - f := by rw [hfe]; noncomm_ring
      rw [← h1fe]
      exact J.mul_mem_left (1 - f) h1e_mem
    refine ⟨((u : R) - a) * (1 - f), J.mul_mem_left ((u : R) - a) h1f_mem, ?_⟩
    have hsum_eq : a + ((u : R) - a) * (1 - f) = h * (u : R) + (u : R) * (1 - f) := by
      dsimp only [h, f]
      noncomm_ring
    rw [hsum_eq]
    have hhg : h * g = h := by
      dsimp only [h, g]
      calc
        (a * x) * ((u : R) * x) = a * (x * (u : R) * x) := by simp only [mul_assoc]
        _ = a * x := by rw [hu]
    have h1h1g : (1 - h) * (1 - g) = 1 - g := by
      calc
        (1 - h) * (1 - g) = 1 - h - g + h * g := by noncomm_ring
        _ = 1 - g := by rw [hhg]; noncomm_ring
    have hu1f : (u : R) * (1 - f) = (1 - g) * (u : R) := by
      dsimp only [f, g]
      noncomm_ring
    have hxh : x * h = x := by
      dsimp only [h]
      calc
        x * (a * x) = x * a * x := (mul_assoc x a x).symm
        _ = x := hxax
    have hhh : h * h = h := by
      dsimp only [h]
      calc
        (a * x) * (a * x) = a * (x * a * x) := by simp only [mul_assoc]
        _ = a * x := by rw [hxax]
    have h1fh : (1 - f) * (↑u⁻¹ : R) * (1 - h) * (h * (u : R)) = 0 := by
      have h1hh : (1 - h) * h = 0 := by
        calc
          (1 - h) * h = h - h * h := by noncomm_ring
          _ = 0 := by rw [hhh, sub_self]
      calc
        (1 - f) * (↑u⁻¹ : R) * (1 - h) * (h * (u : R))
          = (1 - f) * (↑u⁻¹ : R) * ((1 - h) * h) * (u : R) := by simp only [mul_assoc]
        _ = 0 := by rw [h1hh]; noncomm_ring
    have hff0 : f * (1 - f) = 0 := by
      calc
        f * (1 - f) = f - f * f := by noncomm_ring
        _ = 0 := by rw [hf, sub_self]
    have h1f1f : (1 - f) * (1 - f) = 1 - f := by
      calc
        (1 - f) * (1 - f) = 1 - f - f + f * f := by noncomm_ring
        _ = 1 - f := by rw [hf]; noncomm_ring
    have hleft_inv :
        (x + (1 - f) * (↑u⁻¹ : R) * (1 - h)) * (h * (u : R) + (u : R) * (1 - f)) = 1 := by
      calc
        (x + (1 - f) * (↑u⁻¹ : R) * (1 - h)) * (h * (u : R) + (u : R) * (1 - f))
          = (x * h) * (u : R) + (x * (u : R)) * (1 - f) +
              (1 - f) * (↑u⁻¹ : R) * (1 - h) * (h * (u : R)) +
              (1 - f) * (↑u⁻¹ : R) * ((1 - h) * ((u : R) * (1 - f))) := by noncomm_ring
        _ = f + f * (1 - f) + 0 + (1 - f) * (↑u⁻¹ : R) * (((1 - h) * (1 - g)) * (u : R)) := by
            rw [hxh, h1fh, hu1f, mul_assoc (1 - h) (1 - g) (u : R)]
        _ = f + (1 - f) * (↑u⁻¹ : R) * ((1 - g) * (u : R)) := by
            rw [hff0, add_zero, add_zero, h1h1g]
        _ = f + (1 - f) * ((↑u⁻¹ : R) * (u : R)) * (1 - f) := by
            rw [← hu1f]; simp only [mul_assoc]
        _ = f + (1 - f) * (1 - f) := by rw [u.inv_mul, mul_one]
        _ = f + (1 - f) := by rw [h1f1f]
        _ = 1 := add_sub_cancel f 1
    exact isUnit_iff_exists.mpr
      ⟨x + (1 - f) * (↑u⁻¹ : R) * (1 - h), mul_eq_one_symm hleft_inv, hleft_inv⟩
  tfae_finish

end PartiallyUnitRegular

end Papers.arxiv_2610_20760
