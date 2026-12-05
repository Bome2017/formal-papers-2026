module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew S. Scott, "Convexity from order: a
   theory of faces and generalized separation", arXiv:2609.05775,
   https://arxiv.org/abs/2609.05775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.List.TFAE
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Prod
public import Papers.arxiv_2609_05775.Preorders

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# Dehomogenization, Oriented Affine Maps, Supporting Flats, and Faces of Convex Sets

This module formalizes the dehomogenization correspondence between convex sets in a real vector
space `X` and homogenization cones in `X × ℝ`, the bijection between oriented affine maps and
oriented linear maps, and the resulting order-theoretic characterizations of faces and supporting
flats of convex sets, following Matthew S. Scott's *Convexity from order: a theory of faces and
generalized separation* (`arXiv:2609.05775`). All results are proved under standard Lean axioms.

## Main declarations

- **Embeddings and homogenization cones**: `gamma1`, `gamma0`, `IsHomogCone`, `homogConeOfSet`,
  `dehomogenization_is_a_bijection_between_sets_and_homogenization_cones`, `homogPointedCone`,
  `IsConvexHomogCone`, `convex_iff_convex_homogConeOfSet`, `homogConeOfSet_eq_homogPointedCone`,
  `dehomogenization_is_a_lattice_isomorphism_between_convex_sets_and_homogenization_cones`.
- **Oriented affine maps and homogenization**: `affineMapOfLinearPair`, `homogLinearMapEquiv`,
  `linearPairEquivHomogLinearMap`,
  `oriented_linear_maps_are_in_bijection_with_oriented_affine_maps`,
  `preservation_of_orientation_in_dehomogenization`, `dehomogenization_of_kernels`,
  `span_dehomogenizes_to_the_affine_hull`.
- **Supporting flats and faces of convex sets**: `IsSupportingFlat`, `IsConvexFaceByKernel`,
  `dehomogenization_is_a_bijection_on_the_faces`,
  `dehomogenization_is_a_bijection_on_kernel_faces`, `convexFaceByKernelEquivExtreme`,
  `convex_set_mapped_with_supporting_kernel_has_pointed_image`,
  `isExtreme_iff_openSegment_inter`, `characterization_of_the_faces_of_convex_sets`,
  `characterization_of_supporting_flats`.
- **Non-vacuity witness on `Fin 2 → ℝ`**: `unitTriangle`, `xAxisLine`, `bottomEdge`, verifying joint
  satisfiability and non-degeneracy on a 2-simplex, a 1-dimensional edge face, and a supporting
  line in `ℝ²`.

## Source correspondence

- Section *Dehomogenization*:
  - *Dehomogenization is a bijection between sets and homogenization cones*:
    `dehomogenization_is_a_bijection_between_sets_and_homogenization_cones`.
  - *Dehomogenization is a lattice isomorphism between convex sets and homogenization cones*:
    `convex_iff_convex_homogConeOfSet`,
    `dehomogenization_is_a_lattice_isomorphism_between_convex_sets_and_homogenization_cones`.
  - *Oriented affine maps* & *Oriented linear maps are in bijection with oriented affine maps*:
    `affineMapOfLinearPair`, `homogLinearMapEquiv`, `linearPairEquivHomogLinearMap`,
    `oriented_linear_maps_are_in_bijection_with_oriented_affine_maps`.
  - *Preservation of orientation in dehomogenization*:
    `preservation_of_orientation_in_dehomogenization`.
  - *Dehomogenization of kernels*: `dehomogenization_of_kernels`,
    `dehomogenization_of_kernels_affineSubspace`.
  - *Span dehomogenizes to the affine hull*: `span_dehomogenizes_to_the_affine_hull`.
- Section *Positivity on convex sets*:
  - *Supporting flats* & *Faces of convex sets*: `IsSupportingFlat`, `IsConvexFaceByKernel`.
  - *Dehomogenization is a bijection on the faces*: `dehomogenization_is_a_bijection_on_the_faces`,
    `dehomogenization_is_a_bijection_on_kernel_faces`.
  - *Characterization of the faces of convex sets*: `isExtreme_iff_openSegment_inter`,
    `characterization_of_the_faces_of_convex_sets`.
  - *Convex set mapped with supporting kernel has a pointed image*:
    `convex_set_mapped_with_supporting_kernel_has_pointed_image`.
  - *Characterization of supporting flats*: `characterization_of_supporting_flats`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05775

universe u

section HomogenizationCones

/-- The affine embedding `γ₁ : X → X × ℝ` sending `x` to `(x, 1)`. -/
def gamma1 (X : Type u) [AddCommGroup X] [Module ℝ X] : X →ᵃ[ℝ] X × ℝ where
  toFun x := (x, 1)
  linear := LinearMap.inl ℝ X ℝ
  map_vadd' p v := by ext <;> simp [vadd_eq_add]

/-- The linear horizon embedding `γ₀ : X → X × ℝ` sending `x` to `(x, 0)`. -/
def gamma0 (X : Type u) [AddCommGroup X] [Module ℝ X] : X →ₗ[ℝ] X × ℝ :=
  LinearMap.inl ℝ X ℝ

/-- The linear part of `gamma1` is `gamma0`. -/
@[simp]
theorem gamma1_linear (X : Type u) [AddCommGroup X] [Module ℝ X] :
    (gamma1 X).linear = gamma0 X := rfl

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- Evaluation of `gamma1` at `x`. -/
@[simp]
theorem gamma1_apply (x : X) : gamma1 X x = (x, 1) := rfl

/-- Evaluation of `gamma0` at `x`. -/
@[simp]
theorem gamma0_apply (x : X) : gamma0 X x = (x, 0) := rfl

/-- Differences of points in `X × {1}` lie in the horizon subspace `X × {0}`. -/
theorem gamma1_sub_gamma1 (x y : X) : gamma1 X x - gamma1 X y = gamma0 X (x - y) := by
  ext <;> simp

/-- Membership in the `gamma1`-preimage of a set in `X × ℝ`. -/
theorem mem_preimage_gamma1 {K : Set (X × ℝ)} {x : X} :
    x ∈ gamma1 X ⁻¹' K ↔ (x, (1 : ℝ)) ∈ K := Iff.rfl

/-- Membership in the `gamma0`-preimage of a set in `X × ℝ`. -/
theorem mem_preimage_gamma0 {K : Set (X × ℝ)} {x : X} :
    x ∈ gamma0 X ⁻¹' K ↔ (x, (0 : ℝ)) ∈ K := Iff.rfl

/-- `gamma1` is injective. -/
theorem gamma1_injective : Function.Injective (gamma1 X) :=
  fun _ _ h => (Prod.ext_iff.mp h).1

/-- `gamma0` is injective. -/
theorem gamma0_injective : Function.Injective (gamma0 X) :=
  LinearMap.inl_injective

/-- Predicate asserting that `K : Set (X × ℝ)` is a homogenization cone: it contains `0`, is
closed under scaling by nonnegative reals, and is contained in `(X × ℝ_{++}) ∪ {0}`. -/
def IsHomogCone (K : Set (X × ℝ)) : Prop :=
  (0 : X × ℝ) ∈ K ∧ (∀ r : ℝ, 0 ≤ r → ∀ z ∈ K, r • z ∈ K) ∧
    K ⊆ {z : X × ℝ | 0 < z.2} ∪ {0}

/-- Definitional unfolding of `IsHomogCone`. -/
theorem isHomogCone_def (K : Set (X × ℝ)) :
    IsHomogCone K =
      ((0 : X × ℝ) ∈ K ∧ (∀ r : ℝ, 0 ≤ r → ∀ z ∈ K, r • z ∈ K) ∧
        K ⊆ {z : X × ℝ | 0 < z.2} ∪ {0}) := rfl

/-- Characterization of `IsHomogCone`. -/
theorem isHomogCone_iff {K : Set (X × ℝ)} :
    IsHomogCone K ↔
      (0 : X × ℝ) ∈ K ∧ (∀ r : ℝ, 0 ≤ r → ∀ z ∈ K, r • z ∈ K) ∧
        K ⊆ {z : X × ℝ | 0 < z.2} ∪ {0} := Iff.rfl

theorem IsHomogCone.zero_mem {K : Set (X × ℝ)} (hK : IsHomogCone K) : (0 : X × ℝ) ∈ K :=
  hK.1

theorem IsHomogCone.smul_mem {K : Set (X × ℝ)} (hK : IsHomogCone K) {r : ℝ} (hr : 0 ≤ r)
    {z : X × ℝ} (hz : z ∈ K) : r • z ∈ K :=
  hK.2.1 r hr z hz

theorem IsHomogCone.subset {K : Set (X × ℝ)} (hK : IsHomogCone K) :
    K ⊆ {z : X × ℝ | 0 < z.2} ∪ {0} :=
  hK.2.2

/-- The homogenization cone generated as rays through `S × {1}`, including `0` even when `S = ∅`. -/
def homogConeOfSet (S : Set X) : Set (X × ℝ) :=
  {z | z = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ x ∈ S, z = (r • x, r)}

/-- Definitional unfolding of `homogConeOfSet`. -/
theorem homogConeOfSet_def (S : Set X) :
    homogConeOfSet S = {z | z = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ x ∈ S, z = (r • x, r)} := rfl

/-- Membership characterization for `homogConeOfSet`. -/
theorem mem_homogConeOfSet {S : Set X} {z : X × ℝ} :
    z ∈ homogConeOfSet S ↔ z = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ x ∈ S, z = (r • x, r) := Iff.rfl

/-- `homogConeOfSet S` is a homogenization cone for every `S : Set X`. -/
theorem isHomogCone_homogConeOfSet (S : Set X) : IsHomogCone (homogConeOfSet S) := by
  refine ⟨Or.inl rfl, fun r hr z hz => ?_, fun z hz => ?_⟩
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [zero_smul, mem_homogConeOfSet]
      exact Or.inl rfl
    · rcases hz with rfl | ⟨s, hs, x, hx, rfl⟩
      · rw [smul_zero, mem_homogConeOfSet]
        exact Or.inl rfl
      · refine Or.inr ⟨r * s, mul_pos hrpos hs, x, hx, ?_⟩
        ext <;> simp [mul_smul, smul_eq_mul]
  · rcases hz with rfl | ⟨r, hr, x, _, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl hr

/-- Dehomogenization of `homogConeOfSet S` recovers `S`. -/
theorem preimage_gamma1_homogConeOfSet (S : Set X) :
    gamma1 X ⁻¹' homogConeOfSet S = S := by
  ext x
  rw [mem_preimage_gamma1, mem_homogConeOfSet]
  constructor
  · rintro (h0 | ⟨r, _, y, hy, hxy⟩)
    · have h1 : (1 : ℝ) = 0 := congrArg Prod.snd h0
      exact absurd h1 one_ne_zero
    · have hr : r = 1 := (congrArg Prod.snd hxy).symm
      have hx : x = r • y := congrArg Prod.fst hxy
      rw [hr, one_smul] at hx
      rwa [hx]
  · intro hx
    exact Or.inr ⟨1, zero_lt_one, x, hx, by ext <;> simp⟩

/-- Homogenizing the `gamma1`-preimage of a homogenization cone `K` recovers `K`. -/
theorem homogConeOfSet_preimage_gamma1 {K : Set (X × ℝ)} (hK : IsHomogCone K) :
    homogConeOfSet (gamma1 X ⁻¹' K) = K := by
  ext z
  rw [mem_homogConeOfSet]
  constructor
  · rintro (rfl | ⟨r, hr, x, hx, rfl⟩)
    · exact hK.zero_mem
    · rw [mem_preimage_gamma1] at hx
      have hsmul : r • (x, (1 : ℝ)) = (r • x, r) := by ext <;> simp
      rw [← hsmul]
      exact hK.smul_mem hr.le hx
  · intro hz
    rcases hK.subset hz with hz2 | hz0
    · change 0 < z.2 at hz2
      refine Or.inr ⟨z.2, hz2, z.2⁻¹ • z.1, ?_, ?_⟩
      · rw [mem_preimage_gamma1]
        have hinv : z.2⁻¹ • z = (z.2⁻¹ • z.1, (1 : ℝ)) := by
          ext
          · rfl
          · simp [smul_eq_mul, inv_mul_cancel₀ hz2.ne']
        rw [← hinv]
        exact hK.smul_mem (inv_pos.2 hz2).le hz
      · ext
        · simp [smul_smul, mul_inv_cancel₀ hz2.ne']
        · rfl
    · exact Or.inl hz0

/-- `homogConeOfSet` is monotone with respect to set inclusion. -/
theorem homogConeOfSet_mono {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    homogConeOfSet S₁ ⊆ homogConeOfSet S₂ := by
  rintro z (rfl | ⟨r, hr, x, hx, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨r, hr, x, h hx, rfl⟩

/-- `homogConeOfSet` reflects and preserves set inclusion. -/
theorem homogConeOfSet_subset_iff {S₁ S₂ : Set X} :
    homogConeOfSet S₁ ⊆ homogConeOfSet S₂ ↔ S₁ ⊆ S₂ := by
  constructor
  · intro h
    simpa only [preimage_gamma1_homogConeOfSet] using Set.preimage_mono (f := gamma1 X) h
  · exact homogConeOfSet_mono

end HomogenizationCones

/-- Dehomogenization `γ₁⁻¹` defines an order isomorphism between homogenization cones in `X × ℝ`
and subsets of `X`, with inverse `homogConeOfSet`. -/
noncomputable def dehomogenization_is_a_bijection_between_sets_and_homogenization_cones
    (X : Type u) [AddCommGroup X] [Module ℝ X] :
    {K : Set (X × ℝ) // IsHomogCone K} ≃o Set X where
  toFun K := gamma1 X ⁻¹' (K : Set (X × ℝ))
  invFun S := ⟨homogConeOfSet S, isHomogCone_homogConeOfSet S⟩
  left_inv K := Subtype.ext (homogConeOfSet_preimage_gamma1 K.2)
  right_inv S := preimage_gamma1_homogConeOfSet S
  map_rel_iff' := by
    intro K₁ K₂
    change gamma1 X ⁻¹' (K₁ : Set (X × ℝ)) ⊆ gamma1 X ⁻¹' (K₂ : Set (X × ℝ)) ↔
      (K₁ : Set (X × ℝ)) ⊆ (K₂ : Set (X × ℝ))
    constructor
    · intro h
      have h' := homogConeOfSet_mono h
      rwa [homogConeOfSet_preimage_gamma1 K₁.2, homogConeOfSet_preimage_gamma1 K₂.2] at h'
    · exact Set.preimage_mono

section HomogenizationCones

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The pointed convex cone generated by `gamma1 X '' C` in `X × ℝ`. -/
def homogPointedCone (C : Set X) : PointedCone ℝ (X × ℝ) :=
  PointedCone.hull ℝ (gamma1 X '' C)

/-- Definitional unfolding of `homogPointedCone`. -/
theorem homogPointedCone_def (C : Set X) :
    homogPointedCone C = PointedCone.hull ℝ (gamma1 X '' C) := rfl

/-- For `x ∈ C`, `(x, 1)` belongs to `homogPointedCone C`. -/
theorem gamma1_mem_homogPointedCone {C : Set X} {x : X} (hx : x ∈ C) :
    gamma1 X x ∈ homogPointedCone C :=
  PointedCone.subset_hull ⟨x, hx, rfl⟩

/-- `homogPointedCone` is monotone. -/
theorem homogPointedCone_mono {C₁ C₂ : Set X} (h : C₁ ⊆ C₂) :
    homogPointedCone C₁ ≤ homogPointedCone C₂ :=
  Submodule.span_mono (Set.image_mono h)

/-- A pointed cone `K` in `X × ℝ` is a convex homogenization cone if it lies in
`(X × ℝ_{++}) ∪ {0}`. -/
def IsConvexHomogCone (K : PointedCone ℝ (X × ℝ)) : Prop :=
  (K : Set (X × ℝ)) ⊆ {z : X × ℝ | 0 < z.2} ∪ {0}

/-- Definitional unfolding of `IsConvexHomogCone`. -/
theorem isConvexHomogCone_def (K : PointedCone ℝ (X × ℝ)) :
    IsConvexHomogCone K = ((K : Set (X × ℝ)) ⊆ {z : X × ℝ | 0 < z.2} ∪ {0}) := rfl

/-- Characterization of `IsConvexHomogCone`. -/
theorem isConvexHomogCone_iff {K : PointedCone ℝ (X × ℝ)} :
    IsConvexHomogCone K ↔ (K : Set (X × ℝ)) ⊆ {z : X × ℝ | 0 < z.2} ∪ {0} := Iff.rfl

/-- Every `IsConvexHomogCone` has underlying set satisfying `IsHomogCone`. -/
theorem IsConvexHomogCone.isHomogCone {K : PointedCone ℝ (X × ℝ)} (hK : IsConvexHomogCone K) :
    IsHomogCone (K : Set (X × ℝ)) :=
  ⟨K.zero_mem, fun _ hr _ hz => K.smul_mem hr hz, hK⟩

private def upperHalfSpaceHomogCone : PointedCone ℝ (X × ℝ) where
  carrier := {z : X × ℝ | 0 < z.2} ∪ {0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro z₁ z₂ (h₁ | rfl) (h₂ | rfl)
    · exact Or.inl (add_pos (show 0 < z₁.2 from h₁) (show 0 < z₂.2 from h₂))
    · simp [h₁]
    · simp [h₂]
    · simp
  smul_mem' := by
    rintro ⟨r, hr⟩ z (hz | rfl)
    · rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp
      · exact Or.inl (mul_pos hrpos (show 0 < z.2 from hz))
    · simp

/-- `homogPointedCone C` is always a convex homogenization cone. -/
theorem isConvexHomogCone_homogPointedCone (C : Set X) :
    IsConvexHomogCone (homogPointedCone C) := by
  have hle : homogPointedCone C ≤ upperHalfSpaceHomogCone (X := X) := by
    rw [homogPointedCone, PointedCone.hull, Submodule.span_le]
    rintro _ ⟨x, _, rfl⟩
    exact Or.inl (show (0 : ℝ) < (gamma1 X x).2 from zero_lt_one)
  exact hle

/-- Every convex homogenization cone has trivial lineality space. -/
theorem IsConvexHomogCone.lineal_eq_bot {K : PointedCone ℝ (X × ℝ)} (hK : IsConvexHomogCone K) :
    K.lineal = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [PointedCone.mem_lineal] at hz
  rcases hK hz.1 with hzpos | hz0
  · rcases hK hz.2 with hnzpos | hnz0
    · change (0 : ℝ) < z.2 at hzpos
      change (0 : ℝ) < -z.2 at hnzpos
      linarith
    · exact neg_eq_zero.mp hnz0
  · exact hz0

/-- In particular, `homogPointedCone C` always has trivial lineality space. -/
theorem homogPointedCone_lineal_eq_bot (C : Set X) :
    (homogPointedCone C).lineal = ⊥ :=
  (isConvexHomogCone_homogPointedCone C).lineal_eq_bot

/-- A set `C ⊆ X` is convex if and only if its homogenization cone `homogConeOfSet C` is
convex. -/
theorem convex_iff_convex_homogConeOfSet (C : Set X) :
    Convex ℝ C ↔ Convex ℝ (homogConeOfSet C) := by
  rw [convex_iff_add_mem, convex_iff_add_mem]
  constructor
  · intro hC z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hz₂
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hz₁
    rcases hz₁ with rfl | ⟨r₁, hr₁, x₁, hx₁, rfl⟩
    · rcases hz₂ with rfl | ⟨r₂, hr₂, x₂, hx₂, rfl⟩
      · simpa using (isHomogCone_homogConeOfSet C).zero_mem
      · refine Or.inr ⟨b * r₂, mul_pos hb_pos hr₂, x₂, hx₂, ?_⟩
        ext <;> simp [mul_smul, smul_eq_mul]
    · rcases hz₂ with rfl | ⟨r₂, hr₂, x₂, hx₂, rfl⟩
      · refine Or.inr ⟨a * r₁, mul_pos ha_pos hr₁, x₁, hx₁, ?_⟩
        ext <;> simp [mul_smul, smul_eq_mul]
      · let s : ℝ := a * r₁ + b * r₂
        have hs : 0 < s := add_pos (mul_pos ha_pos hr₁) (mul_pos hb_pos hr₂)
        let t₁ : ℝ := (a * r₁) / s
        let t₂ : ℝ := (b * r₂) / s
        have ht₁ : 0 ≤ t₁ := div_nonneg (mul_nonneg ha hr₁.le) hs.le
        have ht₂ : 0 ≤ t₂ := div_nonneg (mul_nonneg hb hr₂.le) hs.le
        have ht12 : t₁ + t₂ = 1 := by
          dsimp [t₁, t₂]
          rw [← add_div, div_self hs.ne']
        refine Or.inr ⟨s, hs, t₁ • x₁ + t₂ • x₂, hC hx₁ hx₂ ht₁ ht₂ ht12, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_smul, t₁, t₂]
          congr 1 <;> congr 1
          · field_simp [hs.ne']
          · field_simp [hs.ne']
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
  · intro hK x hx y hy a b ha hb hab
    have hxK : (x, (1 : ℝ)) ∈ homogConeOfSet C :=
      Or.inr ⟨1, zero_lt_one, x, hx, by ext <;> simp⟩
    have hyK : (y, (1 : ℝ)) ∈ homogConeOfSet C :=
      Or.inr ⟨1, zero_lt_one, y, hy, by ext <;> simp⟩
    have hsum := hK hxK hyK ha hb hab
    have h1 : a • (x, (1 : ℝ)) + b • (y, (1 : ℝ)) = (a • x + b • y, (1 : ℝ)) := by
      ext <;> simp [smul_eq_mul, hab]
    rw [h1, ← mem_preimage_gamma1, preimage_gamma1_homogConeOfSet] at hsum
    exact hsum

/-- When `C` is convex, `homogConeOfSet C` coincides with `homogPointedCone C`. -/
theorem homogConeOfSet_eq_homogPointedCone {C : Set X} (hC : Convex ℝ C) :
    homogConeOfSet C = (homogPointedCone C : Set (X × ℝ)) := by
  have hconv : Convex ℝ (homogConeOfSet C) := (convex_iff_convex_homogConeOfSet C).1 hC
  let K : PointedCone ℝ (X × ℝ) :=
    { carrier := homogConeOfSet C
      zero_mem' := Or.inl rfl
      smul_mem' := fun ⟨r, hr⟩ _ hz => (isHomogCone_homogConeOfSet C).smul_mem hr hz
      add_mem' := fun {z₁ z₂} hz₁ hz₂ => by
        have hmid : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ homogConeOfSet C :=
          hconv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
        have h2 : z₁ + z₂ = (2 : ℝ) • ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) := by
          rw [smul_add, smul_smul, smul_smul]
          norm_num
        rw [h2]
        exact (isHomogCone_homogConeOfSet C).smul_mem (by norm_num) hmid }
  apply Set.Subset.antisymm
  · rintro z (rfl | ⟨r, hr, x, hx, rfl⟩)
    · exact (homogPointedCone C).zero_mem
    · have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
      rw [hsmul]
      exact (homogPointedCone C).smul_mem hr.le (gamma1_mem_homogPointedCone hx)
  · have hle : homogPointedCone C ≤ K := by
      rw [homogPointedCone, PointedCone.hull, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨1, zero_lt_one, x, hx, by ext <;> simp⟩
    exact hle

/-- Dehomogenization of `homogPointedCone C` recovers `C` whenever `C` is convex. -/
theorem preimage_gamma1_homogPointedCone {C : Set X} (hC : Convex ℝ C) :
    gamma1 X ⁻¹' (homogPointedCone C : Set (X × ℝ)) = C := by
  rw [← homogConeOfSet_eq_homogPointedCone hC, preimage_gamma1_homogConeOfSet]

/-- Homogenizing the `gamma1`-preimage of a convex homogenization cone `K` recovers `K`. -/
theorem homogPointedCone_preimage_gamma1 {K : PointedCone ℝ (X × ℝ)} (hK : IsConvexHomogCone K) :
    homogPointedCone (gamma1 X ⁻¹' (K : Set (X × ℝ))) = K := by
  apply SetLike.coe_injective
  have hC : Convex ℝ (gamma1 X ⁻¹' (K : Set (X × ℝ))) := K.convex.affine_preimage (gamma1 X)
  rw [← homogConeOfSet_eq_homogPointedCone hC]
  exact homogConeOfSet_preimage_gamma1 hK.isHomogCone

end HomogenizationCones

/-- Dehomogenization `γ₁⁻¹` restricts to an order (and hence lattice) isomorphism between
convex homogenization cones in `X × ℝ` and convex sets in `X`, with inverse `homogPointedCone`. -/
noncomputable def
    dehomogenization_is_a_lattice_isomorphism_between_convex_sets_and_homogenization_cones
    (X : Type u) [AddCommGroup X] [Module ℝ X] :
    {K : PointedCone ℝ (X × ℝ) // IsConvexHomogCone K} ≃o {C : Set X // Convex ℝ C} where
  toFun K := ⟨gamma1 X ⁻¹' (K.1 : Set (X × ℝ)), K.1.convex.affine_preimage (gamma1 X)⟩
  invFun C := ⟨homogPointedCone C.1, isConvexHomogCone_homogPointedCone C.1⟩
  left_inv K := Subtype.ext (homogPointedCone_preimage_gamma1 K.2)
  right_inv C := Subtype.ext (preimage_gamma1_homogPointedCone C.2)
  map_rel_iff' := by
    intro K₁ K₂
    change gamma1 X ⁻¹' (K₁.1 : Set (X × ℝ)) ⊆ gamma1 X ⁻¹' (K₂.1 : Set (X × ℝ)) ↔ K₁.1 ≤ K₂.1
    constructor
    · intro h
      have h' := homogPointedCone_mono h
      rwa [homogPointedCone_preimage_gamma1 K₁.2, homogPointedCone_preimage_gamma1 K₂.2] at h'
    · intro h
      exact Set.preimage_mono h

section OrientedMaps

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Equivalence between pairs `(A, b) : (X →ₗ[ℝ] Y) × Y` and affine maps `f : X →ᵃ[ℝ] Y`,
sending `(A, b)` to `x ↦ A x + b`. -/
def affineMapOfLinearPair : (X →ₗ[ℝ] Y) × Y ≃ (X →ᵃ[ℝ] Y) where
  toFun p := p.1.toAffineMap + AffineMap.const ℝ X p.2
  invFun f := (f.linear, f 0)
  left_inv p := by
    ext x
    · simp
    · simp
  right_inv f := by
    ext x
    have h : f x - f 0 = f.linear x := by
      have hv := f.linear_apply_vsub x 0
      simpa using hv.symm
    change f.linear x + f 0 = f x
    exact (eq_add_of_sub_eq h).symm

/-- Evaluation of `affineMapOfLinearPair`. -/
@[simp]
theorem affineMapOfLinearPair_apply (p : (X →ₗ[ℝ] Y) × Y) (x : X) :
    affineMapOfLinearPair p x = p.1 x + p.2 := rfl

/-- The linear part of `affineMapOfLinearPair p`. -/
@[simp]
theorem affineMapOfLinearPair_linear (p : (X →ₗ[ℝ] Y) × Y) :
    (affineMapOfLinearPair p).linear = p.1 := by
  simp [affineMapOfLinearPair]

/-- Evaluation of `affineMapOfLinearPair.symm`. -/
@[simp]
theorem affineMapOfLinearPair_symm_apply (f : X →ᵃ[ℝ] Y) :
    affineMapOfLinearPair.symm f = (f.linear, f 0) := rfl

/-- For any affine map `f : X →ᵃ[ℝ] Y`, `f x - f 0 = f.linear x`. -/
theorem affineMap_sub_zero_eq_linear (f : X →ᵃ[ℝ] Y) (x : X) : f x - f 0 = f.linear x := by
  have h := f.linear_apply_vsub x 0
  simpa using h.symm

/-- Equivalence between affine maps `f : X →ᵃ[ℝ] Y` and linear maps `ψ : (X × ℝ) →ₗ[ℝ] Y`,
sending `f` to `(x, r) ↦ (f x - f 0) + r • f 0` and `ψ` to `ψ ∘ γ₁`. -/
def homogLinearMapEquiv : (X →ᵃ[ℝ] Y) ≃ ((X × ℝ) →ₗ[ℝ] Y) where
  toFun f :=
    { toFun := fun z => (f z.1 - f 0) + z.2 • f 0
      map_add' := fun z₁ z₂ => by
        simp only [Prod.fst_add, Prod.snd_add, affineMap_sub_zero_eq_linear, map_add, add_smul]
        abel
      map_smul' := fun c z => by
        simp only [Prod.smul_fst, Prod.smul_snd, affineMap_sub_zero_eq_linear, map_smul,
          smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  invFun ψ := ψ.toAffineMap.comp (gamma1 X)
  left_inv f := by
    ext x
    change (f x - f 0) + (1 : ℝ) • f 0 = f x
    simp
  right_inv ψ := by
    apply LinearMap.ext
    intro z
    have hsplit : z = gamma0 X z.1 + z.2 • (0, (1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    calc
      (ψ (z.1, 1) - ψ (0, 1)) + z.2 • ψ (0, 1)
          = ψ ((z.1, 1) - (0, 1)) + ψ (z.2 • (0, 1)) := by rw [← map_sub, ← map_smul]
      _ = ψ (gamma0 X z.1 + z.2 • (0, (1 : ℝ))) := by
        rw [← map_add]
        congr 1
        ext <;> simp
      _ = ψ z := by rw [← hsplit]

/-- Evaluation of `homogLinearMapEquiv`. -/
@[simp]
theorem homogLinearMapEquiv_apply (f : X →ᵃ[ℝ] Y) (z : X × ℝ) :
    homogLinearMapEquiv f z = (f z.1 - f 0) + z.2 • f 0 := rfl

/-- Linear-part expression for `homogLinearMapEquiv`. -/
theorem homogLinearMapEquiv_apply_linear (f : X →ᵃ[ℝ] Y) (z : X × ℝ) :
    homogLinearMapEquiv f z = f.linear z.1 + z.2 • f 0 := by
  rw [homogLinearMapEquiv_apply, affineMap_sub_zero_eq_linear]

/-- Evaluation of `homogLinearMapEquiv.symm`. -/
@[simp]
theorem homogLinearMapEquiv_symm_apply (ψ : (X × ℝ) →ₗ[ℝ] Y) (x : X) :
    homogLinearMapEquiv.symm ψ x = ψ (x, 1) := rfl

/-- Restriction of `homogLinearMapEquiv f` along `gamma1` recovers `f`. -/
theorem homogLinearMapEquiv_comp_gamma1 (f : X →ᵃ[ℝ] Y) (x : X) :
    homogLinearMapEquiv f (gamma1 X x) = f x := by
  simp

/-- Restriction of `homogLinearMapEquiv f` along `gamma0` recovers `f.linear`. -/
theorem homogLinearMapEquiv_comp_gamma0 (f : X →ᵃ[ℝ] Y) (x : X) :
    homogLinearMapEquiv f (gamma0 X x) = f.linear x := by
  simp [affineMap_sub_zero_eq_linear]

/-- Equivalence between pairs `(A, b) : (X →ₗ[ℝ] Y) × Y` and linear maps `(X × ℝ) →ₗ[ℝ] Y`. -/
def linearPairEquivHomogLinearMap : (X →ₗ[ℝ] Y) × Y ≃ ((X × ℝ) →ₗ[ℝ] Y) :=
  affineMapOfLinearPair.trans homogLinearMapEquiv

/-- Evaluation of `linearPairEquivHomogLinearMap`. -/
@[simp]
theorem linearPairEquivHomogLinearMap_apply (p : (X →ₗ[ℝ] Y) × Y) (z : X × ℝ) :
    linearPairEquivHomogLinearMap p z = p.1 z.1 + z.2 • p.2 := by
  simp [linearPairEquivHomogLinearMap]

/-- Evaluation of `linearPairEquivHomogLinearMap.symm`. -/
@[simp]
theorem linearPairEquivHomogLinearMap_symm_apply (ψ : (X × ℝ) →ₗ[ℝ] Y) :
    linearPairEquivHomogLinearMap.symm ψ = (ψ.comp (gamma0 X), ψ (0, 1)) := by
  apply Prod.ext
  · ext x
    simp [linearPairEquivHomogLinearMap, homogLinearMapEquiv]
  · simp [linearPairEquivHomogLinearMap, homogLinearMapEquiv]

/-- When `x₀ ∈ f ⁻¹' {0}`, `f x = f.linear (x - x₀)`. -/
theorem affineMap_eq_linear_sub_of_mem_ker {f : X →ᵃ[ℝ] Y} {x₀ : X} (hx₀ : x₀ ∈ f ⁻¹' {0})
    (x : X) : f x = f.linear (x - x₀) := by
  have hf0 : f x₀ = 0 := hx₀
  have h := f.linear_apply_vsub x x₀
  rw [vsub_eq_sub, vsub_eq_sub, hf0, sub_zero] at h
  exact h.symm

/-- When `x₀ ∈ f ⁻¹' {0}`, `homogLinearMapEquiv f (x, r) = f.linear (x - r • x₀)`. -/
theorem homogLinearMapEquiv_eq_linear_sub_of_mem_ker {f : X →ᵃ[ℝ] Y} {x₀ : X}
    (hx₀ : x₀ ∈ f ⁻¹' {0}) (x : X) (r : ℝ) :
    homogLinearMapEquiv f (x, r) = f.linear (x - r • x₀) := by
  have hf0 : f 0 = -f.linear x₀ := by
    have h := affineMap_eq_linear_sub_of_mem_ker hx₀ 0
    simpa [map_neg] using h
  rw [homogLinearMapEquiv_apply_linear, hf0, smul_neg, map_sub, map_smul, sub_eq_add_neg]

/-- Bijection and mutual inversion identities between linear pairs `(A, b)`, affine maps `f`,
and homogenized linear maps `ψ`, together with the simplified formulas when `x₀ ∈ f ⁻¹' {0}`. -/
theorem oriented_linear_maps_are_in_bijection_with_oriented_affine_maps
    (f : X →ᵃ[ℝ] Y) :
    let ψ := homogLinearMapEquiv f
    let p := affineMapOfLinearPair.symm f
    let A := p.1
    let b := p.2
    (∀ x, f x = ψ (gamma1 X x) ∧ f x = A x + b) ∧
    (∀ x, A x = ψ (gamma0 X x) ∧ A x = f x - f 0) ∧
    (b = f 0 ∧ b = ψ (0, 1)) ∧
    (∀ x r, ψ (x, r) = A x + r • b ∧ ψ (x, r) = (f x - f 0) + r • f 0) ∧
    homogLinearMapEquiv (affineMapOfLinearPair p) = linearPairEquivHomogLinearMap p ∧
    (∀ x₀ ∈ f ⁻¹' {0},
      (∀ x, f x = A (x - x₀)) ∧ (∀ x r, ψ (x, r) = A (x - r • x₀))) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, fun x r => ?_, rfl, fun x₀ hx₀ => ?_⟩
  · refine ⟨(homogLinearMapEquiv_comp_gamma1 f x).symm, ?_⟩
    simpa [affineMapOfLinearPair_symm_apply] using
      eq_add_of_sub_eq (affineMap_sub_zero_eq_linear f x)
  · exact ⟨(homogLinearMapEquiv_comp_gamma0 f x).symm, (affineMap_sub_zero_eq_linear f x).symm⟩
  · exact ⟨rfl, by simp⟩
  · exact ⟨homogLinearMapEquiv_apply_linear f (x, r), rfl⟩
  · exact ⟨affineMap_eq_linear_sub_of_mem_ker hx₀, homogLinearMapEquiv_eq_linear_sub_of_mem_ker hx₀⟩

/-- A homogenized linear map `ψ` is nonnegative on `homogPointedCone C` if and only if its
dehomogenization `homogLinearMapEquiv.symm ψ` is nonnegative on `C`. -/
theorem preservation_of_orientation_in_dehomogenization
    [PartialOrder Y] [IsOrderedModule ℝ Y]
    {C : Set X} (hC : Convex ℝ C) (ψ : (X × ℝ) →ₗ[ℝ] Y) :
    (∀ z ∈ homogPointedCone C, 0 ≤ ψ z) ↔
      (∀ x ∈ C, 0 ≤ (homogLinearMapEquiv.symm ψ) x) := by
  constructor
  · intro hψ x hx
    exact hψ (gamma1 X x) (gamma1_mem_homogPointedCone hx)
  · intro hf z hz
    rw [← SetLike.mem_coe, ← homogConeOfSet_eq_homogPointedCone hC, mem_homogConeOfSet] at hz
    rcases hz with rfl | ⟨r, hr, x, hx, rfl⟩
    · simp
    · have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
      rw [hsmul, map_smul]
      exact smul_nonneg hr.le (hf x hx)

/-- Dual form of `preservation_of_orientation_in_dehomogenization` starting from an affine map
`f : X →ᵃ[ℝ] Y`. -/
theorem preservation_of_orientation_in_dehomogenization_affine
    [PartialOrder Y] [IsOrderedModule ℝ Y]
    {C : Set X} (hC : Convex ℝ C) (f : X →ᵃ[ℝ] Y) :
    (∀ z ∈ homogPointedCone C, 0 ≤ homogLinearMapEquiv f z) ↔ (∀ x ∈ C, 0 ≤ f x) := by
  simpa using preservation_of_orientation_in_dehomogenization hC (homogLinearMapEquiv f)

/-- Kernels dehomogenize via `gamma1`: `f ⁻¹' {0} = gamma1 X ⁻¹' ker (homogLinearMapEquiv f)`. -/
theorem dehomogenization_of_kernels (f : X →ᵃ[ℝ] Y) :
    f ⁻¹' {0} = gamma1 X ⁻¹' (LinearMap.ker (homogLinearMapEquiv f) : Set (X × ℝ)) := by
  ext x
  simp [homogLinearMapEquiv_apply]

/-- Linear-map formulation of `dehomogenization_of_kernels`. -/
theorem dehomogenization_of_kernels_linear (ψ : (X × ℝ) →ₗ[ℝ] Y) :
    (homogLinearMapEquiv.symm ψ) ⁻¹' {0} = gamma1 X ⁻¹' (LinearMap.ker ψ : Set (X × ℝ)) := by
  ext x
  simp

/-- Affine-subspace formulation of `dehomogenization_of_kernels`. -/
theorem dehomogenization_of_kernels_affineSubspace (f : X →ᵃ[ℝ] Y) :
    AffineSubspace.comap f ({0} : AffineSubspace ℝ Y) =
      AffineSubspace.comap (gamma1 X) (LinearMap.ker (homogLinearMapEquiv f)).toAffineSubspace :=
  SetLike.coe_injective (dehomogenization_of_kernels f)

/-- For any convex set `S` (including `S = ∅`), the linear span of `homogPointedCone S`
dehomogenizes via `gamma1` to the affine hull `affineSpan ℝ S`. -/
theorem span_dehomogenizes_to_the_affine_hull {S : Set X} (hS : Convex ℝ S) :
    gamma1 X ⁻¹' (Submodule.span ℝ (homogPointedCone S : Set (X × ℝ)) : Set (X × ℝ)) =
      (affineSpan ℝ S : Set X) := by
  rw [← homogConeOfSet_eq_homogPointedCone hS]
  have hspan : Submodule.span ℝ (homogConeOfSet S) = Submodule.span ℝ (gamma1 X '' S) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro z (rfl | ⟨r, hr, x, hx, rfl⟩)
      · exact Submodule.zero_mem _
      · have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
        rw [hsmul]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨1, zero_lt_one, x, hx, by ext <;> simp⟩
  rw [hspan]
  apply Set.Subset.antisymm
  · rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · intro x hx
      rw [Set.image_empty, Submodule.span_empty, Set.mem_preimage, SetLike.mem_coe,
        Submodule.mem_bot, gamma1_apply] at hx
      exact absurd (congrArg Prod.snd hx) one_ne_zero
    · intro x hx
      rw [mem_preimage_gamma1] at hx
      let L := affineSpan ℝ S
      let φ : X × ℝ →ₗ[ℝ] X ⧸ L.direction :=
        L.direction.mkQ.comp (LinearMap.fst ℝ X ℝ - (LinearMap.snd ℝ X ℝ).smulRight s₀)
      have hle : Submodule.span ℝ (gamma1 X '' S) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
        change L.direction.mkQ (y - (1 : ℝ) • s₀) = 0
        rw [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hy)
          (subset_affineSpan ℝ S hs₀)
      have hker := hle hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at hker
      change L.direction.mkQ (x - (1 : ℝ) • s₀) = 0 at hker
      rw [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem
        (subset_affineSpan ℝ S hs₀) x).1 hker
  · change (affineSpan ℝ S : Set X) ⊆
      (AffineSubspace.comap (gamma1 X)
        (Submodule.span ℝ (gamma1 X '' S)).toAffineSubspace : Set X)
    rw [← AffineSubspace.le_def, affineSpan_le]
    rintro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩

end OrientedMaps

section FacesAndSupportingFlats

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- `L` is a supporting flat of `C` if `L = f ⁻¹' {0}` for some oriented affine map
`f : X →ᵃ[ℝ] Y` that is nonnegative on `C`. -/
def IsSupportingFlat (C : Set X) (L : AffineSubspace ℝ X) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
    (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
    (∀ x ∈ C, 0 ≤ f x) ∧ (L : Set X) = f ⁻¹' {0}

/-- Definitional unfolding of `IsSupportingFlat`. -/
theorem isSupportingFlat_def (C : Set X) (L : AffineSubspace ℝ X) :
    IsSupportingFlat C L =
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
        (∀ x ∈ C, 0 ≤ f x) ∧ (L : Set X) = f ⁻¹' {0} := rfl

/-- Characterization of `IsSupportingFlat`. -/
theorem isSupportingFlat_iff {C : Set X} {L : AffineSubspace ℝ X} :
    IsSupportingFlat C L ↔
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
        (∀ x ∈ C, 0 ≤ f x) ∧ (L : Set X) = f ⁻¹' {0} := Iff.rfl

/-- `F` is a kernel face of `C` if `F = C ∩ f ⁻¹' {0}` for some oriented affine map
`f : X →ᵃ[ℝ] Y` that is nonnegative on `C`. -/
def IsConvexFaceByKernel (C F : Set X) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
    (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
    (∀ x ∈ C, 0 ≤ f x) ∧ F = C ∩ f ⁻¹' {0}

/-- Definitional unfolding of `IsConvexFaceByKernel`. -/
theorem isConvexFaceByKernel_def (C F : Set X) :
    IsConvexFaceByKernel C F =
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
        (∀ x ∈ C, 0 ≤ f x) ∧ F = C ∩ f ⁻¹' {0} := rfl

/-- Characterization of `IsConvexFaceByKernel`. -/
theorem isConvexFaceByKernel_iff {C F : Set X} :
    IsConvexFaceByKernel C F ↔
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (f : X →ᵃ[ℝ] Y),
        (∀ x ∈ C, 0 ≤ f x) ∧ F = C ∩ f ⁻¹' {0} := Iff.rfl

/-- Subcones of convex homogenization cones that are faces remain convex homogenization cones. -/
theorem isConvexHomogCone_of_face {K : PointedCone ℝ (X × ℝ)} (hK : IsConvexHomogCone K)
    (T : PointedCone.Face K) : IsConvexHomogCone T.toPointedCone :=
  fun _ hz => hK (T.toPointedCone_le hz)

/-- Dehomogenization of a face of `homogPointedCone C` is an extreme subset of `C`. -/
theorem isExtreme_preimage_gamma1_of_face {C : Set X} (hC : Convex ℝ C)
    (T : PointedCone.Face (homogPointedCone C)) :
    IsExtreme ℝ C (gamma1 X ⁻¹' (T : Set (X × ℝ))) := by
  refine ⟨?_, ?_⟩
  · have hle : (T : Set (X × ℝ)) ⊆ (homogPointedCone C : Set (X × ℝ)) :=
      T.toPointedCone_le
    simpa only [preimage_gamma1_homogPointedCone hC] using Set.preimage_mono (f := gamma1 X) hle
  · rintro x hx y hy z hz ⟨a, b, ha, hb, hab, hxy⟩
    rw [Set.mem_preimage] at hz ⊢
    have hcombo : a • gamma1 X x + b • gamma1 X y = gamma1 X z := by
      ext <;> simp [hxy, hab, smul_eq_mul]
    have hxK : gamma1 X x ∈ homogPointedCone C := gamma1_mem_homogPointedCone hx
    have hyK : gamma1 X y ∈ homogPointedCone C := gamma1_mem_homogPointedCone hy
    exact T.isFaceOf.mem_of_smul_add_smul_mem_left hxK hyK ha hb (hcombo ▸ hz)

/-- Homogenization of a convex extreme subset `F` of `C` is a face of `homogPointedCone C`. -/
theorem isFaceOf_homogPointedCone_of_extreme {C F : Set X} (hC : Convex ℝ C)
    (hF : Convex ℝ F) (hFC : IsExtreme ℝ C F) :
    (homogPointedCone F).IsFaceOf (homogPointedCone C) := by
  refine (cone_isFaceOf_iff_add_mem (homogPointedCone_mono hFC.subset)).2 ?_
  intro z₁ hz₁ z₂ hz₂ hsum
  rw [← SetLike.mem_coe, ← homogConeOfSet_eq_homogPointedCone hC, mem_homogConeOfSet] at hz₁ hz₂
  rw [← SetLike.mem_coe, ← homogConeOfSet_eq_homogPointedCone hF, mem_homogConeOfSet] at hsum
  rcases hz₁ with rfl | ⟨r₁, hr₁, x₁, hx₁, rfl⟩
  · rw [zero_add] at hsum
    exact ⟨(homogPointedCone F).zero_mem, by rwa [← SetLike.mem_coe,
      ← homogConeOfSet_eq_homogPointedCone hF]⟩
  rcases hz₂ with rfl | ⟨r₂, hr₂, x₂, hx₂, rfl⟩
  · rw [add_zero] at hsum
    exact ⟨by rwa [← SetLike.mem_coe, ← homogConeOfSet_eq_homogPointedCone hF],
      (homogPointedCone F).zero_mem⟩
  have h12 : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hsum_ne : (r₁ • x₁, r₁) + (r₂ • x₂, r₂) ≠ (0 : X × ℝ) := by
    intro h0
    have h0' : r₁ + r₂ = 0 := congrArg Prod.snd h0
    exact h12.ne' h0'
  rcases hsum with h0 | ⟨s, _, y, hy, heq⟩
  · exact absurd h0 hsum_ne
  have hs : s = r₁ + r₂ := (congrArg Prod.snd heq).symm
  subst hs
  let a : ℝ := r₁ / (r₁ + r₂)
  let b : ℝ := r₂ / (r₁ + r₂)
  have ha : 0 < a := div_pos hr₁ h12
  have hb : 0 < b := div_pos hr₂ h12
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self h12.ne']
  have hfst : r₁ • x₁ + r₂ • x₂ = (r₁ + r₂) • y := congrArg Prod.fst heq
  have hy_eq : a • x₁ + b • x₂ = y := by
    dsimp [a, b]
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, hfst, smul_smul,
      inv_mul_cancel₀ h12.ne', one_smul]
  have hyseg : y ∈ openSegment ℝ x₁ x₂ := ⟨a, b, ha, hb, hab, hy_eq⟩
  have hx₁F : x₁ ∈ F := hFC.left_mem_of_mem_openSegment hx₁ hx₂ hy hyseg
  have hx₂F : x₂ ∈ F := hFC.right_mem_of_mem_openSegment hx₁ hx₂ hy hyseg
  have hsmul₁ : (r₁ • x₁, r₁) = r₁ • gamma1 X x₁ := by ext <;> simp
  have hsmul₂ : (r₂ • x₂, r₂) = r₂ • gamma1 X x₂ := by ext <;> simp
  exact ⟨hsmul₁ ▸ (homogPointedCone F).smul_mem hr₁.le (gamma1_mem_homogPointedCone hx₁F),
    hsmul₂ ▸ (homogPointedCone F).smul_mem hr₂.le (gamma1_mem_homogPointedCone hx₂F)⟩

/-- Dehomogenization `γ₁⁻¹` defines an order isomorphism from the face lattice of
`homogPointedCone C` to the convex extreme subsets of `C`. -/
noncomputable def dehomogenization_is_a_bijection_on_the_faces
    {C : Set X} (hC : Convex ℝ C) :
    PointedCone.Face (homogPointedCone C) ≃o {F : Set X // Convex ℝ F ∧ IsExtreme ℝ C F} where
  toFun T :=
    ⟨gamma1 X ⁻¹' (T : Set (X × ℝ)),
      T.toPointedCone.convex.affine_preimage (gamma1 X),
      isExtreme_preimage_gamma1_of_face hC T⟩
  invFun F :=
    ⟨homogPointedCone F.1, isFaceOf_homogPointedCone_of_extreme hC F.2.1 F.2.2⟩
  left_inv T := by
    have h := homogPointedCone_preimage_gamma1
      (isConvexHomogCone_of_face (isConvexHomogCone_homogPointedCone C) T)
    ext z
    exact SetLike.ext_iff.mp h z
  right_inv F := Subtype.ext (preimage_gamma1_homogPointedCone F.2.1)
  map_rel_iff' := by
    intro T₁ T₂
    change gamma1 X ⁻¹' (T₁ : Set (X × ℝ)) ⊆ gamma1 X ⁻¹' (T₂ : Set (X × ℝ)) ↔ T₁ ≤ T₂
    constructor
    · intro h
      have h' := homogPointedCone_mono h
      have hK₁ := isConvexHomogCone_of_face (isConvexHomogCone_homogPointedCone C) T₁
      have hK₂ := isConvexHomogCone_of_face (isConvexHomogCone_homogPointedCone C) T₂
      change homogPointedCone (gamma1 X ⁻¹' (T₁.toPointedCone : Set (X × ℝ))) ≤
        homogPointedCone (gamma1 X ⁻¹' (T₂.toPointedCone : Set (X × ℝ))) at h'
      rwa [homogPointedCone_preimage_gamma1 hK₁, homogPointedCone_preimage_gamma1 hK₂] at h'
    · intro h
      exact Set.preimage_mono h

/-- Dehomogenization of a face of `homogPointedCone C` is a kernel face of `C`. -/
theorem isConvexFaceByKernel_preimage_gamma1_of_face {C : Set X} (hC : Convex ℝ C)
    (T : PointedCone.Face (homogPointedCone C)) :
    IsConvexFaceByKernel C (gamma1 X ⁻¹' (T : Set (X × ℝ))) := by
  classical
  have hker := (isFaceOf_iff_isConeFaceByKernel T.toPointedCone_le).1 T.isFaceOf
  rcases hker with ⟨Y, _, _, _, _, _, ψ, hψ, hTeq⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    homogLinearMapEquiv.symm ψ,
    (preservation_of_orientation_in_dehomogenization hC ψ).1 hψ, ?_⟩
  ext x
  rw [dehomogenization_of_kernels_linear ψ]
  change (x, (1 : ℝ)) ∈ T.toPointedCone ↔ x ∈ C ∧ (x, (1 : ℝ)) ∈ LinearMap.ker ψ
  rw [hTeq, Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff,
    ← SetLike.mem_coe (p := homogPointedCone C),
    ← mem_preimage_gamma1 (K := (homogPointedCone C : Set (X × ℝ))),
    preimage_gamma1_homogPointedCone hC]

/-- Homogenization of a kernel face of `C` is a face of `homogPointedCone C`. -/
theorem isFaceOf_homogPointedCone_of_isConvexFaceByKernel {C F : Set X} (hC : Convex ℝ C)
    (hF : IsConvexFaceByKernel C F) :
    (homogPointedCone F).IsFaceOf (homogPointedCone C) := by
  rcases hF with ⟨Y, _, _, _, _, _, f, hf, rfl⟩
  have hFconv : Convex ℝ (C ∩ f ⁻¹' {0}) :=
    hC.inter ((convex_singleton (0 : Y)).affine_preimage f)
  have hle : homogPointedCone (C ∩ f ⁻¹' {0}) ≤ homogPointedCone C :=
    homogPointedCone_mono Set.inter_subset_left
  refine (isFaceOf_iff_isConeFaceByKernel hle).2 ?_
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    homogLinearMapEquiv f,
    (preservation_of_orientation_in_dehomogenization_affine hC f).2 hf, ?_⟩
  apply SetLike.coe_injective
  rw [← homogConeOfSet_eq_homogPointedCone hFconv, Submodule.coe_inf,
    PointedCone.coe_ofSubmodule, ← homogConeOfSet_eq_homogPointedCone hC]
  ext z
  rw [Set.mem_inter_iff, mem_homogConeOfSet, mem_homogConeOfSet, SetLike.mem_coe,
    LinearMap.mem_ker]
  constructor
  · rintro (rfl | ⟨r, hr, x, ⟨hxC, hfx⟩, rfl⟩)
    · exact ⟨Or.inl rfl, map_zero _⟩
    · refine ⟨Or.inr ⟨r, hr, x, hxC, rfl⟩, ?_⟩
      have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
      rw [hsmul, map_smul, homogLinearMapEquiv_comp_gamma1, hfx, smul_zero]
  · rintro ⟨rfl | ⟨r, hr, x, hxC, rfl⟩, hker⟩
    · exact Or.inl rfl
    · have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
      rw [hsmul, map_smul, homogLinearMapEquiv_comp_gamma1] at hker
      have hfx : f x = 0 := by
        simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using congrArg (r⁻¹ • ·) hker
      exact Or.inr ⟨r, hr, x, ⟨hxC, hfx⟩, rfl⟩

/-- Every kernel face of a convex set is convex. -/
theorem convex_of_isConvexFaceByKernel {C F : Set X} (hC : Convex ℝ C)
    (hF : IsConvexFaceByKernel C F) : Convex ℝ F := by
  rcases hF with ⟨Y, _, _, _, _, _, f, _, rfl⟩
  exact hC.inter ((convex_singleton (0 : Y)).affine_preimage f)

/-- Dehomogenization `γ₁⁻¹` also restricts to an order isomorphism from `PointedCone.Face` of
`homogPointedCone C` to kernel faces `{F : Set X // IsConvexFaceByKernel C F}`. -/
noncomputable def dehomogenization_is_a_bijection_on_kernel_faces
    {C : Set X} (hC : Convex ℝ C) :
    PointedCone.Face (homogPointedCone C) ≃o {F : Set X // IsConvexFaceByKernel C F} where
  toFun T :=
    ⟨gamma1 X ⁻¹' (T : Set (X × ℝ)), isConvexFaceByKernel_preimage_gamma1_of_face hC T⟩
  invFun F :=
    ⟨homogPointedCone F.1, isFaceOf_homogPointedCone_of_isConvexFaceByKernel hC F.2⟩
  left_inv T := by
    have h := homogPointedCone_preimage_gamma1
      (isConvexHomogCone_of_face (isConvexHomogCone_homogPointedCone C) T)
    ext z
    exact SetLike.ext_iff.mp h z
  right_inv F := Subtype.ext (preimage_gamma1_homogPointedCone
    (convex_of_isConvexFaceByKernel hC F.2))
  map_rel_iff' := by
    intro T₁ T₂
    change gamma1 X ⁻¹' (T₁ : Set (X × ℝ)) ⊆ gamma1 X ⁻¹' (T₂ : Set (X × ℝ)) ↔ T₁ ≤ T₂
    constructor
    · intro h
      have h' := homogPointedCone_mono h
      have hK₁ := isConvexHomogCone_of_face (isConvexHomogCone_homogPointedCone C) T₁
      have hK₂ := isConvexHomogCone_of_face (isConvexHomogCone_homogPointedCone C) T₂
      change homogPointedCone (gamma1 X ⁻¹' (T₁.toPointedCone : Set (X × ℝ))) ≤
        homogPointedCone (gamma1 X ⁻¹' (T₂.toPointedCone : Set (X × ℝ))) at h'
      rwa [homogPointedCone_preimage_gamma1 hK₁, homogPointedCone_preimage_gamma1 hK₂] at h'
    · intro h
      exact Set.preimage_mono h

/-- Order isomorphism between kernel faces and convex extreme subsets of a convex set `C`. -/
noncomputable def convexFaceByKernelEquivExtreme {C : Set X} (hC : Convex ℝ C) :
    {F : Set X // IsConvexFaceByKernel C F} ≃o {F : Set X // Convex ℝ F ∧ IsExtreme ℝ C F} :=
  (dehomogenization_is_a_bijection_on_kernel_faces hC).symm.trans
    (dehomogenization_is_a_bijection_on_the_faces hC)

private theorem isBluntConvexCone_homogConeOfSet_sdiff_zero_iff (D : Set X) :
    IsBluntConvexCone (homogConeOfSet D \ {0}) ↔ Convex ℝ D := by
  rw [isBluntConvexCone_iff_zero_notMem_add_smul]
  constructor
  · rintro ⟨_, hadd, hsmul⟩
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hx
    have hxS : (a • x, a) ∈ homogConeOfSet D \ {0} := by
      refine ⟨Or.inr ⟨a, ha_pos, x, hx, rfl⟩, fun h0 => ?_⟩
      exact ha_pos.ne' (congrArg Prod.snd h0)
    have hyS : (b • y, b) ∈ homogConeOfSet D \ {0} := by
      refine ⟨Or.inr ⟨b, hb_pos, y, hy, rfl⟩, fun h0 => ?_⟩
      exact hb_pos.ne' (congrArg Prod.snd h0)
    have hsum := hadd _ hxS _ hyS
    have hpt : (a • x, a) + (b • y, b) = (a • x + b • y, (1 : ℝ)) := by
      ext <;> simp [hab]
    rw [hpt] at hsum
    have hmem : a • x + b • y ∈ gamma1 X ⁻¹' homogConeOfSet D := hsum.1
    rwa [preimage_gamma1_homogConeOfSet] at hmem
  · intro hD
    have hconv : Convex ℝ (homogConeOfSet D) := (convex_iff_convex_homogConeOfSet D).1 hD
    have hcone := isHomogCone_homogConeOfSet D
    refine ⟨fun h => h.2 rfl, fun z₁ hz₁ z₂ hz₂ => ?_, fun r hr z hz => ?_⟩
    · have hz₁_pos : 0 < z₁.2 := (hcone.subset hz₁.1).resolve_right hz₁.2
      have hz₂_pos : 0 < z₂.2 := (hcone.subset hz₂.1).resolve_right hz₂.2
      have hmid : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ homogConeOfSet D :=
        hconv hz₁.1 hz₂.1 (by norm_num) (by norm_num) (by norm_num)
      have h2 : z₁ + z₂ = (2 : ℝ) • ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) := by
        rw [smul_add, smul_smul, smul_smul]
        norm_num
      refine ⟨h2 ▸ hcone.smul_mem (by norm_num) hmid, fun h0 => ?_⟩
      have hsum_pos : 0 < (z₁ + z₂).2 := add_pos hz₁_pos hz₂_pos
      rw [h0] at hsum_pos
      exact lt_irrefl (0 : ℝ) hsum_pos
    · have hz_pos : 0 < z.2 := (hcone.subset hz.1).resolve_right hz.2
      refine ⟨hcone.smul_mem hr.le hz.1, fun h0 => ?_⟩
      have hsmul_pos : 0 < (r • z).2 := mul_pos hr hz_pos
      rw [h0] at hsmul_pos
      exact lt_irrefl (0 : ℝ) hsmul_pos

/-- A convex set `C` has salient cone hull image under an affine map `φ : X →ᵃ[ℝ] Y` if and
only if `C \ φ ⁻¹' {0}` is convex. -/
theorem convex_set_mapped_with_supporting_kernel_has_pointed_image
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {C : Set X} (hC : Convex ℝ C) (φ : X →ᵃ[ℝ] Y) :
    (PointedCone.hull ℝ (φ '' C) : ConvexCone ℝ Y).Salient ↔
      Convex ℝ (C \ (φ ⁻¹' {0})) := by
  let ψ := homogLinearMapEquiv φ
  have hmap : (homogPointedCone C).map ψ = PointedCone.hull ℝ (φ '' C) := by
    apply SetLike.coe_injective
    change ((Submodule.span (Nonneg ℝ) (gamma1 X '' C)).map
      (ψ : (X × ℝ) →ₗ[Nonneg ℝ] Y) : Set Y) =
      (Submodule.span (Nonneg ℝ) (φ '' C) : Set Y)
    rw [Submodule.map_span, Set.image_image]
    congr 2
    ext x
    simp [ψ]
  rw [← hmap, convex_cone_mapped_with_supporting_kernel_has_pointed_image]
  have hsdiff :
      (homogPointedCone C : Set (X × ℝ)) \ (LinearMap.ker ψ : Set (X × ℝ)) =
        homogConeOfSet (C \ (φ ⁻¹' {0})) \ {0} := by
    rw [← homogConeOfSet_eq_homogPointedCone hC]
    ext z
    simp only [Set.mem_sdiff, SetLike.mem_coe, LinearMap.mem_ker, mem_homogConeOfSet,
      Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro ⟨rfl | ⟨r, hr, x, hxC, rfl⟩, hker⟩
      · exact absurd (map_zero ψ) hker
      · refine ⟨Or.inr ⟨r, hr, x, ⟨hxC, fun hfx => hker ?_⟩, rfl⟩, fun h0 => ?_⟩
        · have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
          rw [hsmul, map_smul, show ψ (gamma1 X x) = φ x from homogLinearMapEquiv_comp_gamma1 φ x,
            hfx, smul_zero]
        · exact hr.ne' (congrArg Prod.snd h0)
    · rintro ⟨rfl | ⟨r, hr, x, ⟨hxC, hfx⟩, rfl⟩, hz0⟩
      · exact absurd rfl hz0
      · refine ⟨Or.inr ⟨r, hr, x, hxC, rfl⟩, fun hker => hfx ?_⟩
        have hsmul : (r • x, r) = r • gamma1 X x := by ext <;> simp
        rw [hsmul, map_smul, homogLinearMapEquiv_comp_gamma1] at hker
        simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using congrArg (r⁻¹ • ·) hker
  rw [hsdiff, isBluntConvexCone_homogConeOfSet_sdiff_zero_iff]

/-- Elementwise open-segment characterization of `IsExtreme ℝ C F`. -/
theorem isExtreme_iff_openSegment_inter {C F : Set X} :
    IsExtreme ℝ C F ↔
      F ⊆ C ∧ ∀ x ∈ C, ∀ y ∈ C, (openSegment ℝ x y ∩ F).Nonempty → x ∈ F ∧ y ∈ F := by
  constructor
  · intro h
    refine ⟨h.subset, fun x hx y hy ⟨z, hzseg, hzF⟩ => ?_⟩
    exact ⟨h.left_mem_of_mem_openSegment hx hy hzF hzseg,
      h.right_mem_of_mem_openSegment hx hy hzF hzseg⟩
  · rintro ⟨hFC, hseg⟩
    refine ⟨hFC, fun x hx y hy z hz hzseg => ?_⟩
    exact (hseg x hx y hy ⟨z, hzseg, hz⟩).1

/-- Open-segment characterization of `IsExtreme ℝ C F` when `F ⊆ C` is already known. -/
theorem isExtreme_iff_openSegment_inter_of_subset {C F : Set X} (hFC : F ⊆ C) :
    IsExtreme ℝ C F ↔ ∀ x ∈ C, ∀ y ∈ C, (openSegment ℝ x y ∩ F).Nonempty → x ∈ F ∧ y ∈ F := by
  rw [isExtreme_iff_openSegment_inter]
  exact and_iff_right hFC

/-- Fivefold characterization of the faces of a convex set `C ⊆ X` (`TFAE` of 5 statements). -/
theorem characterization_of_the_faces_of_convex_sets
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    List.TFAE
      [ IsExtreme ℝ C F,
        ∃ T : PointedCone.Face (homogPointedCone C), F = gamma1 X ⁻¹' (T : Set (X × ℝ)),
        F = ∅ ∨ ∃ P : PointedCone ℝ X, F = minSet P C,
        IsConvexFaceByKernel C F,
        ∃ L : AffineSubspace ℝ X, IsSupportingFlat C L ∧ F = C ∩ (L : Set X) ] := by
  tfae_have 1 → 2 := by
    intro h1
    let e := dehomogenization_is_a_bijection_on_the_faces hC
    refine ⟨e.symm ⟨F, hF, h1⟩, ?_⟩
    change F = (e (e.symm ⟨F, hF, h1⟩)).1
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨F, hF, h1⟩)).symm
  tfae_have 2 → 4 := by
    rintro ⟨T, rfl⟩
    exact isConvexFaceByKernel_preimage_gamma1_of_face hC T
  tfae_have 4 → 1 := by
    rintro h4
    let e := convexFaceByKernelEquivExtreme hC
    have hFeq : (e ⟨F, h4⟩).1 = F := preimage_gamma1_homogPointedCone hF
    exact hFeq ▸ (e ⟨F, h4⟩).2.2
  tfae_have 3 → 4 := by
    rintro (rfl | ⟨P, rfl⟩)
    · refine ⟨LinealQuotient (homogPointedCone C), inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance,
        homogLinearMapEquiv.symm (LinealQuotient.mkQ (homogPointedCone C)), ?_, ?_⟩
      · intro x hx
        rw [homogLinearMapEquiv_symm_apply, ← gamma1_apply,
          ← map_zero (LinealQuotient.mkQ (homogPointedCone C)),
          ← linealQuotient_le_iff (homogPointedCone C) 0 (gamma1 X x), sub_zero]
        exact gamma1_mem_homogPointedCone hx
      · ext x
        simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_preimage,
          homogLinearMapEquiv_symm_apply, Set.mem_singleton_iff, false_iff, not_and]
        intro _ h0
        have hker : (x, (1 : ℝ)) ∈ LinearMap.ker (LinealQuotient.mkQ (homogPointedCone C)) := h0
        rw [LinealQuotient.ker_mkQ, homogPointedCone_lineal_eq_bot C, Submodule.mem_bot] at hker
        exact one_ne_zero (congrArg Prod.snd hker)
    · rcases (minSet P C).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
      · refine ⟨LinealQuotient (homogPointedCone C), inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance,
          homogLinearMapEquiv.symm (LinealQuotient.mkQ (homogPointedCone C)), ?_, ?_⟩
        · intro x hx
          rw [homogLinearMapEquiv_symm_apply, ← gamma1_apply,
            ← map_zero (LinealQuotient.mkQ (homogPointedCone C)),
            ← linealQuotient_le_iff (homogPointedCone C) 0 (gamma1 X x), sub_zero]
          exact gamma1_mem_homogPointedCone hx
        · rw [hempty]
          ext x
          simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_preimage,
            homogLinearMapEquiv_symm_apply, Set.mem_singleton_iff, false_iff, not_and]
          intro _ h0
          have hker : (x, (1 : ℝ)) ∈ LinearMap.ker (LinealQuotient.mkQ (homogPointedCone C)) := h0
          rw [LinealQuotient.ker_mkQ, homogPointedCone_lineal_eq_bot C, Submodule.mem_bot] at hker
          exact one_ne_zero (congrArg Prod.snd hker)
      · let f : X →ᵃ[ℝ] LinealQuotient P :=
          { toFun := fun x => LinealQuotient.mkQ P (x - x₀)
            linear := LinealQuotient.mkQ P
            map_vadd' := fun p v => by
              rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add] }
        refine ⟨LinealQuotient P, inferInstance, inferInstance, inferInstance, inferInstance,
          inferInstance, f, ?_, ?_⟩
        · intro x hx
          have hmem : x - x₀ ∈ P := hx₀.2 x hx
          change 0 ≤ LinealQuotient.mkQ P (x - x₀)
          rw [← map_zero (LinealQuotient.mkQ P), ← linealQuotient_le_iff P 0 (x - x₀), sub_zero]
          exact hmem
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, f,
            AffineMap.coe_mk, mem_minSet]
          constructor
          · intro hx
            refine ⟨hx.1, ?_⟩
            have hx₀C : x₀ ∈ C := hx₀.1
            have h1 : x - x₀ ∈ P := hx₀.2 x hx.1
            have h2 : -(x - x₀) ∈ P := by
              rw [neg_sub]
              exact hx.2 x₀ hx₀C
            have hlin : x - x₀ ∈ LinearMap.ker (LinealQuotient.mkQ P) := by
              rw [LinealQuotient.ker_mkQ, PointedCone.mem_lineal]
              exact ⟨h1, h2⟩
            exact hlin
          · rintro ⟨hxC, h0⟩
            have hlin : x - x₀ ∈ P.lineal := by
              rw [← LinealQuotient.ker_mkQ]
              exact h0
            rw [PointedCone.mem_lineal, neg_sub] at hlin
            refine ⟨hxC, fun s' hs' => ?_⟩
            have hsum : s' - x = (s' - x₀) + (x₀ - x) := by abel
            rw [hsum]
            exact P.add_mem (hx₀.2 s' hs') hlin.2
  tfae_have 4 → 3 := by
    rintro ⟨Y, _, _, _, _, _, f, hf, hFker⟩
    rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(PointedCone.positive ℝ Y).comap f.linear, ?_⟩
      have hx₀C : x₀ ∈ C := hFC hx₀
      have hfx₀ : f x₀ = 0 := by
        have hmem : x₀ ∈ C ∩ f ⁻¹' {0} := hFker ▸ hx₀
        exact hmem.2
      ext x
      rw [hFker, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_minSet]
      constructor
      · rintro ⟨hxC, hfx⟩
        refine ⟨hxC, fun s' hs' => ?_⟩
        rw [PointedCone.mem_comap, PointedCone.mem_positive, ← vsub_eq_sub,
          f.linear_apply_vsub, vsub_eq_sub, sub_nonneg, hfx]
        exact hf s' hs'
      · rintro ⟨hxC, hmin⟩
        refine ⟨hxC, ?_⟩
        have hle : x₀ - x ∈ (PointedCone.positive ℝ Y).comap f.linear := hmin x₀ hx₀C
        rw [PointedCone.mem_comap, PointedCone.mem_positive, ← vsub_eq_sub,
          f.linear_apply_vsub, vsub_eq_sub, sub_nonneg, hfx₀] at hle
        exact le_antisymm hle (hf x hxC)
  tfae_have 4 → 5 := by
    rintro ⟨Y, _, _, _, _, _, f, hf, hFker⟩
    let L : AffineSubspace ℝ X := AffineSubspace.comap f ({0} : AffineSubspace ℝ Y)
    refine ⟨L, ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f, hf, rfl⟩, hFker⟩
  tfae_have 5 → 4 := by
    rintro ⟨L, ⟨Y, _, _, _, _, _, f, hf, hL⟩, rfl⟩
    exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f, hf, by rw [hL]⟩
  tfae_finish

/-- Equivalence between `IsExtreme ℝ C F` and dehomogenization of a face of `homogPointedCone C`. -/
theorem isExtreme_iff_exists_face_homog
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    IsExtreme ℝ C F ↔
      ∃ T : PointedCone.Face (homogPointedCone C), F = gamma1 X ⁻¹' (T : Set (X × ℝ)) :=
  (characterization_of_the_faces_of_convex_sets hC hF hFC).out 1 2

/-- Equivalence between `IsExtreme ℝ C F` and being `∅` or a strong minimum set `minSet P C`. -/
theorem isExtreme_iff_empty_or_exists_minSet
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    IsExtreme ℝ C F ↔ F = ∅ ∨ ∃ P : PointedCone ℝ X, F = minSet P C :=
  (characterization_of_the_faces_of_convex_sets hC hF hFC).out 1 3

/-- Equivalence between `IsExtreme ℝ C F` and `IsConvexFaceByKernel C F`. -/
theorem isExtreme_iff_isConvexFaceByKernel
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    IsExtreme ℝ C F ↔ IsConvexFaceByKernel C F :=
  (characterization_of_the_faces_of_convex_sets hC hF hFC).out 1 4

/-- Equivalence between `IsExtreme ℝ C F` and intersection with a supporting flat of `C`. -/
theorem isExtreme_iff_exists_inter_supportingFlat
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    IsExtreme ℝ C F ↔ ∃ L : AffineSubspace ℝ X, IsSupportingFlat C L ∧ F = C ∩ (L : Set X) :=
  (characterization_of_the_faces_of_convex_sets hC hF hFC).out 1 5

/-- Equivalence between `∅ ∨ minSet` representation and kernel representation of faces. -/
theorem empty_or_exists_minSet_iff_isConvexFaceByKernel
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    (F = ∅ ∨ ∃ P : PointedCone ℝ X, F = minSet P C) ↔ IsConvexFaceByKernel C F :=
  (characterization_of_the_faces_of_convex_sets hC hF hFC).out 3 4

/-- Equivalence between kernel representation and supporting-flat intersection representation. -/
theorem isConvexFaceByKernel_iff_exists_inter_supportingFlat
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : F ⊆ C) :
    IsConvexFaceByKernel C F ↔
      ∃ L : AffineSubspace ℝ X, IsSupportingFlat C L ∧ F = C ∩ (L : Set X) :=
  (characterization_of_the_faces_of_convex_sets hC hF hFC).out 4 5

/-- Fourfold characterization of supporting flats of a convex set `C ⊆ X` (`TFAE` of 4
statements). -/
theorem characterization_of_supporting_flats
    {C : Set X} (hC : Convex ℝ C) (L : AffineSubspace ℝ X) :
    List.TFAE
      [ Convex ℝ (C \ (L : Set X)),
        IsSupportingFlat C L,
        IsExtreme ℝ C (C ∩ (L : Set X)),
        ∃ U : Submodule ℝ (X × ℝ),
          IsSupportingSubspace (homogPointedCone C) U ∧
            (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)) ] := by
  tfae_have 1 → 2 := by
    intro h1
    rcases L.eq_bot_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · refine ⟨LinealQuotient (homogPointedCone C), inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance,
        homogLinearMapEquiv.symm (LinealQuotient.mkQ (homogPointedCone C)), ?_, ?_⟩
      · intro x hx
        rw [homogLinearMapEquiv_symm_apply, ← gamma1_apply,
          ← map_zero (LinealQuotient.mkQ (homogPointedCone C)),
          ← linealQuotient_le_iff (homogPointedCone C) 0 (gamma1 X x), sub_zero]
        exact gamma1_mem_homogPointedCone hx
      · ext x
        simp only [AffineSubspace.bot_coe, Set.mem_empty_iff_false, Set.mem_preimage,
          homogLinearMapEquiv_symm_apply, Set.mem_singleton_iff, false_iff]
        intro h0
        have hker : (x, (1 : ℝ)) ∈ LinearMap.ker (LinealQuotient.mkQ (homogPointedCone C)) := h0
        rw [LinealQuotient.ker_mkQ, homogPointedCone_lineal_eq_bot C, Submodule.mem_bot] at hker
        exact one_ne_zero (congrArg Prod.snd hker)
    · let φ : X →ᵃ[ℝ] X ⧸ L.direction :=
        { toFun := fun x => L.direction.mkQ (x - x₀)
          linear := L.direction.mkQ
          map_vadd' := fun p v => by
            rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add] }
      have hkerφ : φ ⁻¹' {0} = (L : Set X) := by
        ext x
        change L.direction.mkQ (x - x₀) = 0 ↔ x ∈ L
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x
      let P : PointedCone ℝ (X ⧸ L.direction) := PointedCone.hull ℝ (φ '' C)
      have hsal : (P : ConvexCone ℝ (X ⧸ L.direction)).Salient := by
        rw [convex_set_mapped_with_supporting_kernel_has_pointed_image hC φ, hkerφ]
        exact h1
      have hlineal : P.lineal = ⊥ := by
        rw [eq_bot_iff]
        intro q hq
        rw [PointedCone.mem_lineal] at hq
        by_contra hne
        exact hsal q hq.1 hne hq.2
      let f : X →ᵃ[ℝ] LinealQuotient P := (LinealQuotient.mkQ P).toAffineMap.comp φ
      refine ⟨LinealQuotient P, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, f, ?_, ?_⟩
      · intro x hx
        change 0 ≤ LinealQuotient.mkQ P (φ x)
        rw [← map_zero (LinealQuotient.mkQ P), ← linealQuotient_le_iff P 0 (φ x), sub_zero]
        exact PointedCone.subset_hull ⟨x, hx, rfl⟩
      · ext x
        change x ∈ (L : Set X) ↔ LinealQuotient.mkQ P (φ x) = 0
        have hmem_ker :
            LinealQuotient.mkQ P (φ x) = 0 ↔ φ x ∈ LinearMap.ker (LinealQuotient.mkQ P) :=
          Iff.rfl
        rw [hmem_ker, LinealQuotient.ker_mkQ, hlineal, Submodule.mem_bot, ← hkerφ]
        rfl
  tfae_have 2 → 3 := by
    rintro ⟨Y, _, _, _, _, _, f, hf, hL⟩
    have hFC : IsConvexFaceByKernel C (C ∩ (L : Set X)) :=
      ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        f, hf, by rw [hL]⟩
    exact (isExtreme_iff_isConvexFaceByKernel hC (hC.inter L.convex)
      Set.inter_subset_left).2 hFC
  tfae_have 3 → 1 := by
    intro h3
    have hsdiff := h3.convex_sdiff hC
    have heq : C \ (C ∩ (L : Set X)) = C \ (L : Set X) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
      exact ⟨fun ⟨hxC, hnot⟩ => ⟨hxC, hnot hxC⟩, fun ⟨hxC, hxL⟩ => ⟨hxC, fun _ => hxL⟩⟩
    rwa [heq] at hsdiff
  tfae_have 2 → 4 := by
    rintro ⟨Y, _, _, _, _, _, f, hf, hL⟩
    let ψ := homogLinearMapEquiv f
    refine ⟨LinearMap.ker ψ, ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ψ, ?_, rfl⟩, ?_⟩
    · exact (preservation_of_orientation_in_dehomogenization_affine hC f).2 hf
    · rw [hL, dehomogenization_of_kernels f]
  tfae_have 4 → 2 := by
    rintro ⟨U, ⟨Y, _, _, _, _, _, ψ, hψ, hU⟩, hL⟩
    refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      homogLinearMapEquiv.symm ψ,
      (preservation_of_orientation_in_dehomogenization hC ψ).1 hψ, ?_⟩
    rw [hL, hU, dehomogenization_of_kernels_linear ψ]
  tfae_finish

/-- Convenience equivalence: `L` is a supporting flat of `C` iff `C \ L` is convex. -/
theorem isSupportingFlat_iff_convex_sdiff {C : Set X} (hC : Convex ℝ C)
    (L : AffineSubspace ℝ X) :
    IsSupportingFlat C L ↔ Convex ℝ (C \ (L : Set X)) :=
  (characterization_of_supporting_flats hC L).out 2 1

/-- Convenience equivalence: `L` is a supporting flat of `C` iff `C ∩ L` is an extreme
subset of `C`. -/
theorem isSupportingFlat_iff_isExtreme_inter {C : Set X} (hC : Convex ℝ C)
    (L : AffineSubspace ℝ X) :
    IsSupportingFlat C L ↔ IsExtreme ℝ C (C ∩ (L : Set X)) :=
  (characterization_of_supporting_flats hC L).out 2 3

/-- Convenience equivalence: `L` is a supporting flat of `C` iff `L` is the dehomogenization of
a supporting subspace of `homogPointedCone C`. -/
theorem isSupportingFlat_iff_exists_supportingSubspace {C : Set X} (hC : Convex ℝ C)
    (L : AffineSubspace ℝ X) :
    IsSupportingFlat C L ↔
      ∃ U : Submodule ℝ (X × ℝ),
        IsSupportingSubspace (homogPointedCone C) U ∧
          (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)) :=
  (characterization_of_supporting_flats hC L).out 2 4

/-- Convenience equivalence: `C \ L` is convex iff `C ∩ L` is an extreme subset of `C`. -/
theorem convex_sdiff_iff_isExtreme_inter {C : Set X} (hC : Convex ℝ C)
    (L : AffineSubspace ℝ X) :
    Convex ℝ (C \ (L : Set X)) ↔ IsExtreme ℝ C (C ∩ (L : Set X)) :=
  (characterization_of_supporting_flats hC L).out 1 3

/-- Convenience equivalence: `C \ L` is convex iff `L` dehomogenizes a supporting subspace. -/
theorem convex_sdiff_iff_exists_supportingSubspace {C : Set X} (hC : Convex ℝ C)
    (L : AffineSubspace ℝ X) :
    Convex ℝ (C \ (L : Set X)) ↔
      ∃ U : Submodule ℝ (X × ℝ),
        IsSupportingSubspace (homogPointedCone C) U ∧
          (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)) :=
  (characterization_of_supporting_flats hC L).out 1 4

/-- Convenience equivalence: `C ∩ L` is extreme in `C` iff `L` dehomogenizes a supporting
subspace. -/
theorem isExtreme_inter_iff_exists_supportingSubspace {C : Set X} (hC : Convex ℝ C)
    (L : AffineSubspace ℝ X) :
    IsExtreme ℝ C (C ∩ (L : Set X)) ↔
      ∃ U : Submodule ℝ (X × ℝ),
        IsSupportingSubspace (homogPointedCone C) U ∧
          (L : Set X) = gamma1 X ⁻¹' (U : Set (X × ℝ)) :=
  (characterization_of_supporting_flats hC L).out 3 4

end FacesAndSupportingFlats

section NonVacuityWitness

/-- The standard unit 2-simplex (triangle) in `ℝ²`, with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def unitTriangle : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- The horizontal `x`-axis in `ℝ²`, given as the kernel of the second coordinate projection. -/
def xAxisLine : AffineSubspace ℝ (Fin 2 → ℝ) :=
  (LinearMap.ker (LinearMap.proj (1 : Fin 2))).toAffineSubspace

/-- The bottom edge `unitTriangle ∩ xAxisLine` of `unitTriangle`. -/
def bottomEdge : Set (Fin 2 → ℝ) :=
  unitTriangle ∩ (xAxisLine : Set (Fin 2 → ℝ))

/-- Membership characterization for `unitTriangle`. -/
theorem mem_unitTriangle_iff (x : Fin 2 → ℝ) :
    x ∈ unitTriangle ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := Iff.rfl

/-- Membership characterization for `xAxisLine`. -/
theorem mem_xAxisLine_iff (x : Fin 2 → ℝ) :
    x ∈ (xAxisLine : Set (Fin 2 → ℝ)) ↔ x 1 = 0 := Iff.rfl

/-- `unitTriangle` is convex. -/
theorem unitTriangle_convex : Convex ℝ unitTriangle := by
  rw [convex_iff_add_mem]
  rintro x ⟨hx0, hx1, hxsum⟩ y ⟨hy0, hy1, hysum⟩ a b ha hb hab
  simp only [unitTriangle, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `bottomEdge` is convex. -/
theorem bottomEdge_convex : Convex ℝ bottomEdge :=
  unitTriangle_convex.inter xAxisLine.convex

/-- `xAxisLine` is a supporting flat of `unitTriangle`. -/
theorem xAxisLine_isSupportingFlat : IsSupportingFlat unitTriangle xAxisLine := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap,
    fun x hx => hx.2.1, ?_⟩
  ext x
  simp [xAxisLine]

/-- Joint satisfiability witness for all main dehomogenization theorems on `unitTriangle`,
`xAxisLine`, and `bottomEdge`. -/
theorem bottomEdge_witness :
    IsSupportingFlat unitTriangle xAxisLine ∧
      IsExtreme ℝ unitTriangle bottomEdge ∧
      IsConvexFaceByKernel unitTriangle bottomEdge ∧
      Convex ℝ (unitTriangle \ (xAxisLine : Set (Fin 2 → ℝ))) ∧
      IsConvexHomogCone (homogPointedCone unitTriangle) ∧
      (PointedCone.hull ℝ
        ((LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap '' unitTriangle) :
        ConvexCone ℝ ℝ).Salient := by
  have hsup : IsSupportingFlat unitTriangle xAxisLine := xAxisLine_isSupportingFlat
  have hext : IsExtreme ℝ unitTriangle bottomEdge :=
    (isSupportingFlat_iff_isExtreme_inter unitTriangle_convex xAxisLine).1 hsup
  have hker : IsConvexFaceByKernel unitTriangle bottomEdge :=
    (isExtreme_iff_isConvexFaceByKernel unitTriangle_convex bottomEdge_convex
      Set.inter_subset_left).1 hext
  have hsdiff : Convex ℝ (unitTriangle \ (xAxisLine : Set (Fin 2 → ℝ))) :=
    (isSupportingFlat_iff_convex_sdiff unitTriangle_convex xAxisLine).1 hsup
  have hhom : IsConvexHomogCone (homogPointedCone unitTriangle) :=
    isConvexHomogCone_homogPointedCone unitTriangle
  have hsal : (PointedCone.hull ℝ
      ((LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap '' unitTriangle) :
      ConvexCone ℝ ℝ).Salient := by
    rw [convex_set_mapped_with_supporting_kernel_has_pointed_image unitTriangle_convex]
    have hpre :
        (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap ⁻¹' {0} =
          (xAxisLine : Set (Fin 2 → ℝ)) := by
      ext x
      simp [xAxisLine]
    rwa [hpre]
  exact ⟨hsup, hext, hker, hsdiff, hhom, hsal⟩

/-- Non-degeneracy of the `ℝ²` witness: `bottomEdge` is a 1-dimensional proper edge containing
`0` and `(1, 0)`, `(0, 1) ∈ unitTriangle \ bottomEdge`, and `(2, 0) ∈ xAxisLine \ unitTriangle`. -/
theorem bottomEdge_nontrivial :
    ((0 : Fin 2 → ℝ) ∈ bottomEdge) ∧
      (Pi.single (0 : Fin 2) (1 : ℝ) ∈ bottomEdge) ∧
      (Pi.single (1 : Fin 2) (1 : ℝ) ∈ unitTriangle \ bottomEdge) ∧
      (Pi.single (0 : Fin 2) (2 : ℝ) ∈ (xAxisLine : Set (Fin 2 → ℝ)) \ unitTriangle) := by
  refine ⟨⟨⟨le_rfl, le_rfl, by norm_num⟩, rfl⟩,
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, by simp [xAxisLine]⟩,
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun h => ?_⟩,
    ⟨by simp [xAxisLine], fun h => ?_⟩⟩
  · have h1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := h.2
    simp at h1
  · have hsum := h.2.2
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hsum
    linarith

end NonVacuityWitness

end Papers.arxiv_2609_05775
