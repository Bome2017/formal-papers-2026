module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_20760/README.md. -/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Algebra.Group.Idempotent

import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.NoncommRing

/-!
# Generalized Inverses, Matrix Reciprocity, and Classical Parametrizations

This module establishes the foundational definitions and classical parametrizations for inner,
outer, and reflexive generalized inverses in semigroups and associative unital rings:

1. **Core definitions**: outer inverses (`IsOuterInverse`, `outerInverses`), inner and reflexive
   inverse sets (`innerInverses`, `reflexiveInverses`), anti-regular elements and rings
   (`IsAntiRegularElem`, `IsAntiRegularRing`), element centralizers (`centralizerSet`), and the
   natural partial order on idempotents (`IdemLe`).
2. **Moore's reciprocal identities**: uniqueness (`moorePenrose_unique`) and column-space
   reciprocity (`moorePenrose_range_conjTranspose_eq`, `moorePenrose_range_eq_range_conjTranspose`)
   for `Matrix.IsMoorePenroseInverse` from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`
   (alongside upstream inner/outer/reflexive projection, rank equality, conjugate-transpose
   invariance, and symmetry).
3. **Classical parametrizations**: Rao–Mitra affine parametrizations of `innerInverses a`, the
   Bapat–Jain–Prasad–Raj characterization of outer-inverse existence and union decompositions of
   `outerInverses a`, Hartwig's idempotent parametrization, Rao–Mitra's left-right outer-inverse
   parametrizations, and Patrício–Hartwig's parametrizations for idempotents and group-invertible
   elements.

## Main declarations

- `IsOuterInverse`, `innerInverses`, `outerInverses`, `reflexiveInverses`, `IsAntiRegularElem`,
  `IsAntiRegularRing`, `centralizerSet`, `IdemLe`.
- `moorePenrose_unique`, `moorePenrose_range_conjTranspose_eq`,
  `moorePenrose_range_eq_range_conjTranspose`.
- `innerInverses_eq_add_mul_add_mul`, `innerInverses_eq_add_sub_mul`.
- `exists_isOuterInverse_tfae`, `outerInverses_eq_iUnion_right`, `outerInverses_eq_iUnion_left`.
- `outerInverses_eq_image_idem`, `outerInverses_eq_image_mul_left_right`,
  `outerInverses_eq_image_mul_same`.
- `outerInverses_idempotent_eq`, `outerInverses_groupInvertible_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2610_20760

/-! ### 1. Core Definitions for Inner, Outer, and Reflexive Inverses -/

section CoreDefs

variable {M : Type*} [Mul M]

/-- An element `b : M` is an *outer inverse* (`{2}`-inverse) of `a : M` if `b * a * b = b`. -/
def IsOuterInverse (a b : M) : Prop := b * a * b = b

/-- Unfolding equivalence for `IsOuterInverse`. -/
@[simp, grind =] theorem isOuterInverse_iff {a b : M} :
    IsOuterInverse a b ↔ b * a * b = b := Iff.rfl

/-- An element `b` is an outer inverse of `a` if and only if `a` is an inner inverse of `b`. -/
theorem isOuterInverse_iff_isInnerInverse {a b : M} :
    IsOuterInverse a b ↔ IsInnerInverse b a := Iff.rfl

/-- Equation projection for `IsOuterInverse`: `b * a * b = b`. -/
lemma IsOuterInverse.eq {a b : M} (h : IsOuterInverse a b) : b * a * b = b := h

/-- The set `I(a)` of all inner inverses of `a : M`. -/
def innerInverses (a : M) : Set M := {b : M | IsInnerInverse a b}

/-- Membership in `innerInverses a`. -/
@[simp, grind =] theorem mem_innerInverses_iff {a b : M} :
    b ∈ innerInverses a ↔ IsInnerInverse a b := Iff.rfl

/-- The set `T(a)` of all outer inverses of `a : M`. -/
def outerInverses (a : M) : Set M := {b : M | IsOuterInverse a b}

/-- Membership in `outerInverses a`. -/
@[simp, grind =] theorem mem_outerInverses_iff {a b : M} :
    b ∈ outerInverses a ↔ IsOuterInverse a b := Iff.rfl

/-- An element `a : M` is *anti-regular* if it admits an outer inverse `b : M`. -/
def IsAntiRegularElem (a : M) : Prop := ∃ b : M, IsOuterInverse a b

/-- Unfolding equivalence for `IsAntiRegularElem`. -/
@[grind =] theorem isAntiRegularElem_iff {a : M} :
    IsAntiRegularElem a ↔ ∃ b : M, IsOuterInverse a b := Iff.rfl

variable (M) in
/-- A multiplicative structure `M` is *anti-regular* if every element admits an outer inverse. -/
class IsAntiRegularRing : Prop where
  /-- Every element admits an outer inverse. -/
  isAntiRegularElem : ∀ a : M, IsAntiRegularElem a

/-- The centralizer set `C(a) = {x : M | Commute x a}` of an element `a : M`. -/
def centralizerSet (a : M) : Set M := {x : M | Commute x a}

/-- Membership in `centralizerSet a`. -/
@[simp, grind =] theorem mem_centralizerSet_iff {a x : M} :
    x ∈ centralizerSet a ↔ Commute x a := Iff.rfl

/-- The natural partial order on idempotents: `IdemLe e f` holds when `e` and `f` are idempotent
and `e * f = e` and `f * e = e`. -/
def IdemLe (e f : M) : Prop :=
  IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f = e ∧ f * e = e

/-- Unfolding equivalence for `IdemLe`. -/
@[simp, grind =] theorem idemLe_iff {e f : M} :
    IdemLe e f ↔ IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f = e ∧ f * e = e := Iff.rfl

end CoreDefs

section SemigroupBasics

variable {S : Type*} [Semigroup S]

/-- The set `Ref(a)` of all reflexive generalized inverses of `a : S`. -/
def reflexiveInverses (a : S) : Set S := {b : S | IsSemigroupInverse a b}

/-- Membership in `reflexiveInverses a`. -/
@[simp, grind =] theorem mem_reflexiveInverses_iff {a b : S} :
    b ∈ reflexiveInverses a ↔ IsSemigroupInverse a b := Iff.rfl

/-- A reflexive inverse is both an inner inverse and an outer inverse. -/
theorem mem_reflexiveInverses_iff_mem_inter {a b : S} :
    b ∈ reflexiveInverses a ↔ b ∈ innerInverses a ∧ b ∈ outerInverses a := Iff.rfl

/-- If `b` is an outer inverse of `a`, then `a * b` is idempotent. -/
lemma IsOuterInverse.isIdempotentElem_mul_left {a b : S} (h : IsOuterInverse a b) :
    IsIdempotentElem (a * b) :=
  isIdempotentElem_mul_of_mul_self h

/-- If `b` is an outer inverse of `a`, then `b * a` is idempotent. -/
lemma IsOuterInverse.isIdempotentElem_mul_right {a b : S} (h : IsOuterInverse a b) :
    IsIdempotentElem (b * a) := by
  rw [IsIdempotentElem, ← mul_assoc (b * a) b a, h]

/-- If `y` is an inner inverse of `a`, then `y * a * y` is a reflexive inverse of `a`. -/
lemma mem_reflexiveInverses_mul_self_of_mem_innerInverses {a y : S} (hy : y ∈ innerInverses a) :
    y * a * y ∈ reflexiveInverses a :=
  hy.isSemigroupInverse_mul_self

end SemigroupBasics

section RingBasics

variable {R : Type*} [Ring R]

/-- For an idempotent `e : R`, `IdemLe g e` holds if and only if `g` is an idempotent in `e R e`. -/
theorem idemLe_iff_exists_mul_self_mul {e g : R} (he : IsIdempotentElem e) :
    IdemLe g e ↔ IsIdempotentElem g ∧ ∃ r : R, g = e * r * e := by
  refine ⟨fun ⟨hg, _, hge, heg⟩ ↦ ⟨hg, g, ?_⟩, ?_⟩
  · calc
      g = e * g := heg.symm
      _ = e * (g * e) := by rw [hge]
      _ = e * g * e := (mul_assoc e g e).symm
  · rintro ⟨hg, r, rfl⟩
    refine ⟨hg, he, ?_, ?_⟩
    · simp only [mul_assoc, he.eq]
    · simp only [← mul_assoc, he.eq]

/-- `0` is an outer inverse of any element `a` in a ring `R`. -/
lemma zero_mem_outerInverses (a : R) : (0 : R) ∈ outerInverses a := by
  simp [IsOuterInverse]

/-- Every ring `R` is anti-regular (with `0` as a universal outer inverse). -/
instance instIsAntiRegularRing : IsAntiRegularRing R where
  isAntiRegularElem a := ⟨0, zero_mem_outerInverses a⟩

end RingBasics

/-! ### 2. Moore's Reciprocal Identities for Matrices -/

section MooreReciprocal

open Matrix

/-- Uniqueness of the Moore–Penrose general reciprocal over any star semiring. -/
theorem moorePenrose_unique {m n : Type*} [Fintype m] [Fintype n] {K : Type*}
    [Semiring K] [StarRing K] {A : Matrix m n K} {Λ₁ Λ₂ : Matrix n m K}
    (h1 : Matrix.IsMoorePenroseInverse A Λ₁) (h2 : Matrix.IsMoorePenroseInverse A Λ₂) :
    Λ₁ = Λ₂ := by
  have step1 : Λ₁ = Λ₁ * A * Λ₂ := by
    calc
      Λ₁ = Λ₁ * A * Λ₁ := h1.2.1.symm
      _ = Λ₁ * (A * Λ₁) := Matrix.mul_assoc Λ₁ A Λ₁
      _ = Λ₁ * (A * Λ₁)ᴴ := by rw [h1.2.2.1]
      _ = Λ₁ * (Λ₁ᴴ * Aᴴ) := by rw [conjTranspose_mul]
      _ = Λ₁ * (Λ₁ᴴ * (A * Λ₂ * A)ᴴ) := by rw [h2.1]
      _ = Λ₁ * Λ₁ᴴ * (Aᴴ * Λ₂ᴴ * Aᴴ) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Λ₁ * Λ₁ᴴ * Aᴴ) * (Λ₂ᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Λ₁ * (A * Λ₁)ᴴ) * (A * Λ₂)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Λ₁ * (A * Λ₁)) * (A * Λ₂) := by rw [h1.2.2.1, h2.2.2.1]
      _ = (Λ₁ * A * Λ₁) * A * Λ₂ := by simp only [Matrix.mul_assoc]
      _ = Λ₁ * A * Λ₂ := by rw [h1.2.1]
  have step2 : Λ₁ * A * Λ₂ = Λ₂ := by
    calc
      Λ₁ * A * Λ₂ = (Λ₁ * A)ᴴ * Λ₂ := by rw [h1.2.2.2]
      _ = (Aᴴ * Λ₁ᴴ) * Λ₂ := by rw [conjTranspose_mul]
      _ = ((A * Λ₂ * A)ᴴ * Λ₁ᴴ) * Λ₂ := by rw [h2.1]
      _ = (Aᴴ * Λ₂ᴴ) * (Aᴴ * Λ₁ᴴ) * Λ₂ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Λ₂ * A)ᴴ * (Λ₁ * A)ᴴ * Λ₂ := by simp only [conjTranspose_mul]
      _ = (Λ₂ * A) * (Λ₁ * A) * Λ₂ := by rw [h2.2.2.2, h1.2.2.2]
      _ = Λ₂ * (A * Λ₁ * A) * Λ₂ := by simp only [Matrix.mul_assoc]
      _ = Λ₂ * A * Λ₂ := by rw [h1.1]
      _ = Λ₂ := h2.2.1
  exact step1.trans step2

/-- The column space (range) of `Λᴴ` coincides with the column space of `A` (Moore (29.4)(3a)). -/
theorem moorePenrose_range_conjTranspose_eq {m n : Type*} [Fintype m] [Fintype n]
    {K : Type*} [CommRing K] [StarRing K]
    {A : Matrix m n K} {Λ : Matrix n m K} (h : Matrix.IsMoorePenroseInverse A Λ) :
    LinearMap.range Λᴴ.mulVecLin = LinearMap.range A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(Λ * Λᴴ).mulVec x, ?_⟩
    rw [mulVec_mulVec]
    have hmat : A * (Λ * Λᴴ) = Λᴴ := by
      calc
        A * (Λ * Λᴴ) = (A * Λ) * Λᴴ := (Matrix.mul_assoc A Λ Λᴴ).symm
        _ = (A * Λ)ᴴ * Λᴴ := by rw [h.2.2.1]
        _ = (Λ * (A * Λ))ᴴ := (conjTranspose_mul Λ (A * Λ)).symm
        _ = (Λ * A * Λ)ᴴ := by rw [Matrix.mul_assoc Λ A Λ]
        _ = Λᴴ := congrArg Matrix.conjTranspose h.2.1
    rw [hmat]
  · rintro ⟨y, rfl⟩
    refine ⟨(Aᴴ * A).mulVec y, ?_⟩
    rw [mulVec_mulVec]
    have hmat : Λᴴ * (Aᴴ * A) = A := by
      calc
        Λᴴ * (Aᴴ * A) = (Λᴴ * Aᴴ) * A := (Matrix.mul_assoc Λᴴ Aᴴ A).symm
        _ = (A * Λ)ᴴ * A := by rw [← conjTranspose_mul]
        _ = (A * Λ) * A := by rw [h.2.2.1]
        _ = A := h.1
    rw [hmat]

/-- The column space (range) of `Λ` coincides with the column space of `Aᴴ` (Moore (29.4)(3b)). -/
theorem moorePenrose_range_eq_range_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    {K : Type*} [CommRing K] [StarRing K]
    {A : Matrix m n K} {Λ : Matrix n m K} (h : Matrix.IsMoorePenroseInverse A Λ) :
    LinearMap.range Λ.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  have hconj : Matrix.IsMoorePenroseInverse Aᴴ Λᴴ :=
    Matrix.isMoorePenroseInverse_conjTranspose_iff.mpr h
  simpa only [conjTranspose_conjTranspose] using moorePenrose_range_conjTranspose_eq hconj

end MooreReciprocal

/-! ### 3. Classical Parametrizations of Inner and Outer Inverses -/

section InnerInverseParametrization

variable {R : Type*} [Ring R]

/-- Rao–Mitra two-parameter affine parametrization of `innerInverses a`: for any `x ∈ I(a)`,
`I(a) = {x + (1 - x * a) * b + c * (1 - a * x) | b, c ∈ R}`. -/
theorem innerInverses_eq_add_mul_add_mul {a x : R} (hx : x ∈ innerInverses a) :
    innerInverses a =
      {y : R | ∃ b c : R, y = x + (1 - x * a) * b + c * (1 - a * x)} := by
  ext y
  simp only [mem_innerInverses_iff, isInnerInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun ⟨b, c, hy⟩ ↦ ?_⟩
  · refine ⟨y - x, x * a * (y - x), ?_⟩
    have hxa : x * a * (y - x) * (1 - a * x) =
        x * a * (y - x) - x * (a * y * a - a * x * a) * x := by
      noncomm_ring
    rw [hxa, hy, hx.eq, sub_self, mul_zero, zero_mul, sub_zero]
    noncomm_ring
  · subst hy
    have h1 : a * (1 - x * a) = 0 := by
      calc
        a * (1 - x * a) = a - a * x * a := by noncomm_ring
        _ = a - a := by rw [hx.eq]
        _ = 0 := sub_self a
    have h2 : (1 - a * x) * a = 0 := by
      calc
        (1 - a * x) * a = a - a * x * a := by noncomm_ring
        _ = a - a := by rw [hx.eq]
        _ = 0 := sub_self a
    calc
      a * (x + (1 - x * a) * b + c * (1 - a * x)) * a
        = a * x * a + (a * (1 - x * a)) * b * a + a * c * ((1 - a * x) * a) := by noncomm_ring
      _ = a := by rw [hx.eq, h1, h2]; noncomm_ring

/-- Rao–Mitra one-parameter affine parametrization of `innerInverses a`: for any `x ∈ I(a)`,
`I(a) = {x + b - x * a * b * a * x | b ∈ R}`. -/
theorem innerInverses_eq_add_sub_mul {a x : R} (hx : x ∈ innerInverses a) :
    innerInverses a = {y : R | ∃ b : R, y = x + b - x * a * b * a * x} := by
  ext y
  simp only [mem_innerInverses_iff, isInnerInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun ⟨b, hy⟩ ↦ ?_⟩
  · refine ⟨y - x, ?_⟩
    have h1 : x * a * (y - x) * a * x = x * (a * y * a - a * x * a) * x := by noncomm_ring
    rw [h1, hy, hx.eq, sub_self, mul_zero, zero_mul, sub_zero, add_sub_cancel]
  · subst hy
    calc
      a * (x + b - x * a * b * a * x) * a
        = a * x * a + a * b * a - (a * x * a) * b * (a * x * a) := by noncomm_ring
      _ = a + a * b * a - a * b * a := by rw [hx.eq]
      _ = a := add_sub_cancel_right a (a * b * a)

end InnerInverseParametrization

section OuterInverseExistenceAndUnions

/-- Bapat–Jain–Prasad–Raj outer-inverse existence equivalence in a semigroup `S`:
(i) `a` has an outer inverse in `S`;
(ii) there exists an idempotent `e ∈ S` with `∀ s, ∃ t, e * s = a * t`;
(iii) there exists an idempotent `f ∈ S` with `∀ s, ∃ t, s * f = t * a`. -/
theorem exists_isOuterInverse_tfae {S : Type*} [Semigroup S] (a : S) :
    List.TFAE [
      IsAntiRegularElem a,
      ∃ e : S, IsIdempotentElem e ∧ ∀ s : S, ∃ t : S, e * s = a * t,
      ∃ f : S, IsIdempotentElem f ∧ ∀ s : S, ∃ t : S, s * f = t * a
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    refine ⟨a * x, hx.isIdempotentElem_mul_left, fun s ↦ ⟨x * s, ?_⟩⟩
    rw [mul_assoc]
  tfae_have 2 → 1 := by
    rintro ⟨e, he, hsub⟩
    obtain ⟨z, hz⟩ := hsub e
    have hez : e = a * z := (he.eq).symm.trans hz
    refine ⟨z * e, ?_⟩
    calc
      (z * e) * a * (z * e) = z * e * (a * z) * e := by simp only [mul_assoc]
      _ = z * (e * e * e) := by rw [← hez]; simp only [mul_assoc]
      _ = z * e := by rw [he.eq, he.eq]
  tfae_have 1 → 3 := by
    rintro ⟨y, hy⟩
    refine ⟨y * a, hy.isIdempotentElem_mul_right, fun s ↦ ⟨s * y, ?_⟩⟩
    rw [mul_assoc]
  tfae_have 3 → 1 := by
    rintro ⟨f, hf, hsub⟩
    obtain ⟨w, hw⟩ := hsub f
    have hfw : f = w * a := (hf.eq).symm.trans hw
    refine ⟨f * w, ?_⟩
    calc
      (f * w) * a * (f * w) = f * (w * a) * f * w := by simp only [mul_assoc]
      _ = f * f * f * w := by rw [← hfw]
      _ = f * w := by rw [hf.eq, hf.eq]
  tfae_finish

/-- Right-ideal union description of `outerInverses a`:
`T(a) = ⋃_{e² = e, e ∈ a R} {z * e | z ∈ R, a * z = e}`. -/
theorem outerInverses_eq_iUnion_right {R : Type*} [Ring R] (a : R) :
    outerInverses a =
      ⋃ (e : R) (_ : IsIdempotentElem e ∧ ∃ r : R, e = a * r),
        {x : R | ∃ z : R, a * z = e ∧ x = z * e} := by
  ext x
  simp only [mem_outerInverses_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨a * x, ⟨hx.isIdempotentElem_mul_left, x, rfl⟩, x, rfl, ?_⟩
    rw [← mul_assoc, hx.eq]
  · rintro ⟨e, ⟨he, _⟩, z, haz, rfl⟩
    rw [isOuterInverse_iff]
    calc
      (z * e) * a * (z * e) = z * e * (a * z) * e := by simp only [mul_assoc]
      _ = z * (e * e * e) := by rw [haz]; simp only [mul_assoc]
      _ = z * e := by rw [he.eq, he.eq]

/-- Left-ideal union description of `outerInverses a`:
`T(a) = ⋃_{f² = f, f ∈ R a} {f * w | w ∈ R, w * a = f}`. -/
theorem outerInverses_eq_iUnion_left {R : Type*} [Ring R] (a : R) :
    outerInverses a =
      ⋃ (f : R) (_ : IsIdempotentElem f ∧ ∃ r : R, f = r * a),
        {x : R | ∃ w : R, w * a = f ∧ x = f * w} := by
  ext x
  simp only [mem_outerInverses_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨x * a, ⟨hx.isIdempotentElem_mul_right, x, rfl⟩, x, rfl, hx.eq.symm⟩
  · rintro ⟨f, ⟨hf, _⟩, w, hwa, rfl⟩
    rw [isOuterInverse_iff]
    calc
      (f * w) * a * (f * w) = f * (w * a) * f * w := by simp only [mul_assoc]
      _ = f * f * f * w := by rw [hwa]
      _ = f * w := by rw [hf.eq, hf.eq]

end OuterInverseExistenceAndUnions

section ClassicalOuterParametrizations

variable {R : Type*} [Ring R]

/-- Hartwig's idempotent parametrization of outer inverses: in any ring `R`,
`T(a) = {f * w * e | e² = e, f² = f, w ∈ T(e * a * f)}`. -/
theorem outerInverses_eq_image_idem (a : R) :
    outerInverses a =
      {x : R | ∃ e f w : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧
        w ∈ outerInverses (e * a * f) ∧ x = f * w * e} := by
  ext x
  simp only [mem_outerInverses_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨a * x, x * a, x, hx.isIdempotentElem_mul_left, hx.isIdempotentElem_mul_right, ?_, ?_⟩
    · rw [isOuterInverse_iff]
      calc
        x * (a * x * a * (x * a)) * x = (x * a * x) * a * (x * a * x) := by simp only [mul_assoc]
        _ = x := by rw [hx.eq, hx.eq]
    · calc
        x = x * a * x := hx.eq.symm
        _ = (x * a * x) * a * x := by rw [hx.eq, hx.eq]
        _ = x * a * x * (a * x) := by simp only [mul_assoc]
  · rintro ⟨e, f, w, _, _, hw, rfl⟩
    rw [isOuterInverse_iff]
    calc
      (f * w * e) * a * (f * w * e) = f * (w * (e * a * f) * w) * e := by simp only [mul_assoc]
      _ = f * w * e := by rw [hw.eq]

/-- Rao–Mitra two-element parametrization of outer inverses: in any ring `R`,
`T(a) = {b * w * c | b, c ∈ R, w ∈ T(c * a * b)}`. -/
theorem outerInverses_eq_image_mul_left_right (a : R) :
    outerInverses a =
      {x : R | ∃ b c w : R, w ∈ outerInverses (c * a * b) ∧ x = b * w * c} := by
  ext x
  simp only [mem_outerInverses_iff, isOuterInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨1, 1, x, by simpa only [one_mul, mul_one] using hx, by simp⟩, ?_⟩
  rintro ⟨b, c, w, hw, rfl⟩
  calc
    (b * w * c) * a * (b * w * c) = b * (w * (c * a * b) * w) * c := by simp only [mul_assoc]
    _ = b * w * c := by rw [hw]

/-- Single-multiplier parametrization of outer inverses: in any ring `R`,
`T(a) = {b * w * b | b ∈ R, w ∈ T(b * a * b)}`. -/
theorem outerInverses_eq_image_mul_same (a : R) :
    outerInverses a =
      {x : R | ∃ b w : R, w ∈ outerInverses (b * a * b) ∧ x = b * w * b} := by
  ext x
  simp only [mem_outerInverses_iff, isOuterInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨1, x, by simpa only [one_mul, mul_one] using hx, by simp⟩, ?_⟩
  rintro ⟨b, w, hw, rfl⟩
  calc
    (b * w * b) * a * (b * w * b) = b * (w * (b * a * b) * w) * b := by simp only [mul_assoc]
    _ = b * w * b := by rw [hw]

/-- Left unipotent factor `v(x) = 1 + (1 - e) * x * e` associated to an idempotent `e`. -/
def idemLeftFactor (e x : R) : R := 1 + (1 - e) * x * e

/-- Definitional unfolding for `idemLeftFactor`. -/
theorem idemLeftFactor_def (e x : R) : idemLeftFactor e x = 1 + (1 - e) * x * e := rfl

/-- Right unipotent factor `w(y) = 1 + e * y * (1 - e)` associated to an idempotent `e`. -/
def idemRightFactor (e y : R) : R := 1 + e * y * (1 - e)

/-- Definitional unfolding for `idemRightFactor`. -/
theorem idemRightFactor_def (e y : R) : idemRightFactor e y = 1 + e * y * (1 - e) := rfl

lemma mul_idemLeftFactor_of_idem {e : R} (he : IsIdempotentElem e) (x : R) :
    e * idemLeftFactor e x = e := by
  rw [idemLeftFactor_def]
  calc
    e * (1 + (1 - e) * x * e) = e + (e - e * e) * x * e := by noncomm_ring
    _ = e := by rw [he.eq]; noncomm_ring

lemma idemRightFactor_mul_of_idem {e : R} (he : IsIdempotentElem e) (y : R) :
    idemRightFactor e y * e = e := by
  rw [idemRightFactor_def]
  calc
    (1 + e * y * (1 - e)) * e = e + e * y * (e - e * e) := by noncomm_ring
    _ = e := by rw [he.eq]; noncomm_ring

/-- Patrício–Hartwig parametrization of outer inverses of an idempotent `e`:
`T(e) = {idemLeftFactor e x * g * idemRightFactor e y | x, y ∈ R, IdemLe g e}`. -/
theorem outerInverses_idempotent_eq {e : R} (he : IsIdempotentElem e) :
    outerInverses e =
      {z : R | ∃ x y g : R, IdemLe g e ∧
        z = idemLeftFactor e x * g * idemRightFactor e y} := by
  ext z
  simp only [mem_outerInverses_iff, isOuterInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine ⟨z, z, e * z * e, ?_, ?_⟩
    · refine ⟨?_, he, ?_, ?_⟩
      · rw [IsIdempotentElem]
        calc
          (e * z * e) * (e * z * e) = e * z * (e * e) * z * e := by simp only [mul_assoc]
          _ = e * (z * e * z) * e := by rw [he.eq]; simp only [mul_assoc]
          _ = e * z * e := by rw [hz]
      · simp only [mul_assoc, he.eq]
      · simp only [← mul_assoc, he.eq]
    · have h1 : idemLeftFactor e z * (e * z * e) = z * e := by
        simp only [idemLeftFactor]
        calc
          (1 + (1 - e) * z * e) * (e * z * e)
            = e * z * e + (1 - e) * z * (e * e) * z * e := by noncomm_ring
          _ = e * z * e + (1 - e) * (z * e * z) * e := by rw [he.eq]; simp only [mul_assoc]
          _ = e * z * e + (1 - e) * z * e := by rw [hz]
          _ = z * e := by noncomm_ring
      rw [h1]
      simp only [idemRightFactor]
      calc
        z = z * e + (z - z * e) := by noncomm_ring
        _ = z * e + (z * e * z) * (1 - e) := by rw [hz]; noncomm_ring
        _ = z * e + z * (e * e) * z * (1 - e) := by rw [he.eq]
        _ = (z * e) * (1 + e * z * (1 - e)) := by noncomm_ring
  · rintro ⟨x, y, g, ⟨hg, _, hge, heg⟩, rfl⟩
    have hv : g * idemLeftFactor e x = g := by
      calc
        g * idemLeftFactor e x = (g * e) * idemLeftFactor e x := by rw [hge]
        _ = g * (e * idemLeftFactor e x) := by rw [mul_assoc]
        _ = g * e := by rw [mul_idemLeftFactor_of_idem he x]
        _ = g := hge
    have hw : idemRightFactor e y * g = g := by
      calc
        idemRightFactor e y * g = idemRightFactor e y * (e * g) := by rw [heg]
        _ = (idemRightFactor e y * e) * g := by rw [← mul_assoc]
        _ = e * g := by rw [idemRightFactor_mul_of_idem he y]
        _ = g := heg
    calc
      (idemLeftFactor e x * g * idemRightFactor e y) * e *
          (idemLeftFactor e x * g * idemRightFactor e y)
        = idemLeftFactor e x * g * (idemRightFactor e y * e) *
            idemLeftFactor e x * g * idemRightFactor e y := by simp only [mul_assoc]
      _ = idemLeftFactor e x * (g * e) * idemLeftFactor e x * g * idemRightFactor e y := by
          rw [idemRightFactor_mul_of_idem he y]; simp only [mul_assoc]
      _ = idemLeftFactor e x * (g * idemLeftFactor e x) * g * idemRightFactor e y := by
          rw [hge]; simp only [mul_assoc]
      _ = idemLeftFactor e x * (g * g) * idemRightFactor e y := by
          rw [hv]; simp only [mul_assoc]
      _ = idemLeftFactor e x * g * idemRightFactor e y := by rw [hg.eq]

/-- Patrício–Hartwig parametrization of outer inverses of a group-invertible element `a` with
group inverse `a♯`:
`T(a) = {idemLeftFactor (a * a♯) x * g * idemRightFactor (a * a♯) y * (a♯ + 1 - a * a♯) | ...}`. -/
theorem outerInverses_groupInvertible_eq {a aSharp : R} (h : IsDrazinInverseOf a aSharp 1) :
    outerInverses a =
      {z : R | ∃ x y g : R, IdemLe g (a * aSharp) ∧
        z = idemLeftFactor (a * aSharp) x * g * idemRightFactor (a * aSharp) y *
          (aSharp + 1 - a * aSharp)} := by
  have hcomm : a * aSharp = aSharp * a := h.commute.eq
  have ha1 : a * aSharp * a = a := by simpa only [pow_one] using h.pow_mul_self
  have hs1 : aSharp * a * aSharp = aSharp := h.mul_self
  have has2 : a * (aSharp * aSharp) = aSharp := by rw [← mul_assoc, hcomm, hs1]
  have ha2s : a * (a * aSharp) = a := by rw [hcomm, ← mul_assoc, ha1]
  have hsa2 : aSharp * (a * aSharp) = aSharp := by rw [← mul_assoc, hs1]
  let e := a * aSharp
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    calc
      a * aSharp * (a * aSharp) = (a * aSharp * a) * aSharp := by simp only [mul_assoc]
      _ = a * aSharp := by rw [ha1]
  let u := aSharp + 1 - e
  let uInv := a + 1 - e
  have hu1 : uInv * u = 1 := by
    dsimp only [uInv, u, e]
    calc
      (a + 1 - a * aSharp) * (aSharp + 1 - a * aSharp)
        = a * aSharp + a - a * (aSharp * aSharp) + aSharp + 1 - a * aSharp -
            a * (a * aSharp) - a * aSharp + a * (aSharp * (a * aSharp)) := by noncomm_ring
      _ = a * aSharp + a - aSharp + aSharp + 1 - a * aSharp - a - a * aSharp +
            a * aSharp := by rw [has2, ha2s, hsa2]
      _ = 1 := by noncomm_ring
  have hu2 : u * uInv = 1 := by
    dsimp only [uInv, u, e]
    calc
      (aSharp + 1 - a * aSharp) * (a + 1 - a * aSharp)
        = aSharp * a + aSharp - aSharp * (a * aSharp) + a + 1 - a * aSharp -
            (a * aSharp) * a - a * aSharp + (a * aSharp) * (a * aSharp) := by noncomm_ring
      _ = a * aSharp + aSharp - aSharp + a + 1 - a * aSharp - a - a * aSharp +
            a * aSharp := by rw [← hcomm, hsa2, ha1, mul_assoc, hsa2]
      _ = 1 := by noncomm_ring
  have hua : u * a = e := by
    dsimp only [u, e]
    calc
      (aSharp + 1 - a * aSharp) * a = aSharp * a + a - a * aSharp * a := by noncomm_ring
      _ = a * aSharp + a - a := by rw [← hcomm, ha1]
      _ = a * aSharp := add_sub_cancel_right (a * aSharp) a
  have huInve : uInv * e = a := by
    dsimp only [uInv, e]
    calc
      (a + 1 - a * aSharp) * (a * aSharp)
        = a * (a * aSharp) + a * aSharp - (a * aSharp) * (a * aSharp) := by noncomm_ring
      _ = a + a * aSharp - (a * aSharp * a) * aSharp := by rw [ha2s]; simp only [mul_assoc]
      _ = a + a * aSharp - a * aSharp := by rw [ha1]
      _ = a := add_sub_cancel_right a (a * aSharp)
  ext z
  simp only [mem_outerInverses_iff, isOuterInverse_iff, Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hw : z * uInv ∈ outerInverses e := by
      rw [mem_outerInverses_iff, isOuterInverse_iff]
      calc
        (z * uInv) * e * (z * uInv) = z * (uInv * e) * z * uInv := by simp only [mul_assoc]
        _ = (z * a * z) * uInv := by rw [huInve]
        _ = z * uInv := by rw [hz]
    rw [outerInverses_idempotent_eq he] at hw
    rcases hw with ⟨x, y, g, hg, hw_eq⟩
    refine ⟨x, y, g, hg, ?_⟩
    calc
      z = z * 1 := (mul_one z).symm
      _ = z * (uInv * u) := by rw [hu1]
      _ = (z * uInv) * u := by rw [mul_assoc]
      _ = idemLeftFactor e x * g * idemRightFactor e y * u := by rw [hw_eq]
  · rintro ⟨x, y, g, hg, rfl⟩
    have hw : idemLeftFactor e x * g * idemRightFactor e y ∈ outerInverses e := by
      rw [outerInverses_idempotent_eq he]
      exact ⟨x, y, g, hg, rfl⟩
    rw [mem_outerInverses_iff, isOuterInverse_iff] at hw
    calc
      (idemLeftFactor e x * g * idemRightFactor e y * u) * a *
          (idemLeftFactor e x * g * idemRightFactor e y * u)
        = (idemLeftFactor e x * g * idemRightFactor e y) * (u * a) *
            (idemLeftFactor e x * g * idemRightFactor e y) * u := by simp only [mul_assoc]
      _ = ((idemLeftFactor e x * g * idemRightFactor e y) * e *
            (idemLeftFactor e x * g * idemRightFactor e y)) * u := by rw [hua]
      _ = idemLeftFactor e x * g * idemRightFactor e y * u := by rw [hw]

end ClassicalOuterParametrizations

end Papers.arxiv_2610_20760
