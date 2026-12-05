/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Hu and Yumo Liu,
   "A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles",
   arXiv:2609.00583 (v1), https://arxiv.org/abs/2609.00583.
   Original paper copyright (c) 2026 Gary Hu and Yumo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Parallelograms, Rectangles, and the Square-Sum Invariant (`arXiv:2609.00583v1`)

Foundational Euclidean and complex-plane infrastructure for Gary Hu and Yumo Liu,
*A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles* (`arXiv:2609.00583v1`,
`main.tex`), proved under standard Lean axioms, covering the
identification $\mathbb{R}^2 \simeq \mathbb{C}$, the alternating square-sum invariant,
parallelograms and rectangles with their planar Lebesgue areas, and monochromatic quadruples.

## Main declarations

* `Papers.arxiv_2609_00583.planeLinearIsometryEquiv`,
  `Papers.arxiv_2609_00583.planeLinearIsometryEquiv_def`,
  `Papers.arxiv_2609_00583.planeLinearIsometryEquiv_apply`,
  `Papers.arxiv_2609_00583.planeLinearIsometryEquiv_symm_apply_zero`,
  `Papers.arxiv_2609_00583.planeLinearIsometryEquiv_symm_apply_one`,
  `Papers.arxiv_2609_00583.dist_planeLinearIsometryEquiv`,
  `Papers.arxiv_2609_00583.measurePreserving_planeLinearIsometryEquiv`,
  `Papers.arxiv_2609_00583.measurePreserving_planeLinearIsometryEquiv_symm`.
* `Papers.arxiv_2609_00583.altSqSum`, `Papers.arxiv_2609_00583.altSqSum_def`,
  `Papers.arxiv_2609_00583.altSqSum_add`.
* `Papers.arxiv_2609_00583.IsParallelogram`, `Papers.arxiv_2609_00583.isParallelogram_def`,
  `Papers.arxiv_2609_00583.isParallelogram_iff_alt_sum`,
  `Papers.arxiv_2609_00583.isParallelogram_iff_exists_add`,
  `Papers.arxiv_2609_00583.IsParallelogram.smul`,
  `Papers.arxiv_2609_00583.IsParallelogram.add_left`,
  `Papers.arxiv_2609_00583.IsParallelogram.add_right`,
  `Papers.arxiv_2609_00583.isParallelogram_map_iff`,
  `Papers.arxiv_2609_00583.isParallelogram_equiv_iff`,
  `Papers.arxiv_2609_00583.isParallelogram_planeLinearIsometryEquiv_iff`,
  `Papers.arxiv_2609_00583.IsParallelogram.altSqSum_eq`,
  `Papers.arxiv_2609_00583.IsParallelogram.norm_altSqSum_eq`,
  `Papers.arxiv_2609_00583.IsParallelogram.norm_altSqSum_eq_two_iff`.
* `Papers.arxiv_2609_00583.IsRectangle`, `Papers.arxiv_2609_00583.isRectangle_def`,
  `Papers.arxiv_2609_00583.IsRectangle.isParallelogram`,
  `Papers.arxiv_2609_00583.IsRectangle.inner_eq_zero`,
  `Papers.arxiv_2609_00583.IsRectangle.smul`, `Papers.arxiv_2609_00583.IsRectangle.add_left`,
  `Papers.arxiv_2609_00583.IsRectangle.add_right`,
  `Papers.arxiv_2609_00583.isRectangle_map_iff`.
* `Papers.arxiv_2609_00583.parallelogramRegion`,
  `Papers.arxiv_2609_00583.volume_parallelogramRegion_plane`,
  `Papers.arxiv_2609_00583.det_sq_add_inner_sq_plane`,
  `Papers.arxiv_2609_00583.IsRectangle.volume_parallelogramRegion_eq_mul_dist`,
  `Papers.arxiv_2609_00583.exists_unit_area_parallelogram_one_lt_mul_dist`.
* `Papers.arxiv_2609_00583.IsMonochromaticQuad`,
  `Papers.arxiv_2609_00583.isMonochromaticQuad_def`,
  `Papers.arxiv_2609_00583.isMonochromaticQuad_iff_exists_color`.

## Source correspondence

* `main.tex` (`arXiv:2609.00583v1`):
  - Introduction (lines 47--53): `Papers.arxiv_2609_00583.IsParallelogram`,
    `Papers.arxiv_2609_00583.IsRectangle`, `Papers.arxiv_2609_00583.parallelogramRegion`,
    `Papers.arxiv_2609_00583.IsRectangle.volume_parallelogramRegion_eq_mul_dist`,
    `Papers.arxiv_2609_00583.exists_unit_area_parallelogram_one_lt_mul_dist`,
    `Papers.arxiv_2609_00583.IsMonochromaticQuad`.
  - Section 2 (`\label{eq:invariant}`, lines 57--64):
    `Papers.arxiv_2609_00583.planeLinearIsometryEquiv`,
    `Papers.arxiv_2609_00583.altSqSum`, `Papers.arxiv_2609_00583.altSqSum_add`,
    `Papers.arxiv_2609_00583.IsParallelogram.altSqSum_eq`,
    `Papers.arxiv_2609_00583.IsParallelogram.norm_altSqSum_eq`,
    `Papers.arxiv_2609_00583.IsParallelogram.norm_altSqSum_eq_two_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_00583

/-- The canonical real-linear isometric equivalence identifying the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` with `ℂ` via `(x 0, x 1) ↦ x 0 + x 1 * I`. -/
noncomputable def planeLinearIsometryEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Definitional unfolding of `planeLinearIsometryEquiv`. -/
theorem planeLinearIsometryEquiv_def :
    planeLinearIsometryEquiv = Complex.orthonormalBasisOneI.repr.symm :=
  rfl

@[simp, grind =]
theorem planeLinearIsometryEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeLinearIsometryEquiv x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
  rfl

/-- Coordinate expression of the inverse map `planeLinearIsometryEquiv.symm`. -/
theorem planeLinearIsometryEquiv_symm_apply (z : ℂ) :
    planeLinearIsometryEquiv.symm z = WithLp.toLp 2 ![z.re, z.im] :=
  rfl

@[simp, grind =]
theorem planeLinearIsometryEquiv_symm_apply_zero (z : ℂ) :
    (planeLinearIsometryEquiv.symm z) 0 = z.re :=
  rfl

@[simp, grind =]
theorem planeLinearIsometryEquiv_symm_apply_one (z : ℂ) :
    (planeLinearIsometryEquiv.symm z) 1 = z.im :=
  rfl

/-- `planeLinearIsometryEquiv` preserves Euclidean distance. -/
theorem dist_planeLinearIsometryEquiv (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (planeLinearIsometryEquiv x) (planeLinearIsometryEquiv y) = dist x y :=
  planeLinearIsometryEquiv.dist_map x y

/-- The inverse `planeLinearIsometryEquiv.symm` preserves Euclidean distance. -/
theorem dist_planeLinearIsometryEquiv_symm (z w : ℂ) :
    dist (planeLinearIsometryEquiv.symm z) (planeLinearIsometryEquiv.symm w) = dist z w :=
  planeLinearIsometryEquiv.symm.dist_map z w

/-- `planeLinearIsometryEquiv` preserves planar Lebesgue measure. -/
theorem measurePreserving_planeLinearIsometryEquiv :
    MeasureTheory.MeasurePreserving planeLinearIsometryEquiv
      MeasureTheory.volume MeasureTheory.volume :=
  planeLinearIsometryEquiv.measurePreserving

/-- `planeLinearIsometryEquiv.symm` preserves planar Lebesgue measure. -/
theorem measurePreserving_planeLinearIsometryEquiv_symm :
    MeasureTheory.MeasurePreserving planeLinearIsometryEquiv.symm
      MeasureTheory.volume MeasureTheory.volume :=
  planeLinearIsometryEquiv.symm.measurePreserving

/-- The alternating square sum `zA ^ 2 - zB ^ 2 + zC ^ 2 - zD ^ 2` of four complex vertices. -/
def altSqSum (zA zB zC zD : ℂ) : ℂ :=
  zA ^ 2 - zB ^ 2 + zC ^ 2 - zD ^ 2

/-- Definitional unfolding of `altSqSum`. -/
theorem altSqSum_def (zA zB zC zD : ℂ) :
    altSqSum zA zB zC zD = zA ^ 2 - zB ^ 2 + zC ^ 2 - zD ^ 2 :=
  rfl

@[simp, grind =]
theorem altSqSum_add (z u v : ℂ) :
    altSqSum z (z + u) (z + u + v) (z + v) = 2 * u * v := by
  rw [altSqSum_def]
  ring

/-- A (possibly degenerate) parallelogram `A B C D` in an additive commutative group, defined by
equality of opposite side vectors `B - A = C - D`. -/
def IsParallelogram {E : Type*} [AddCommGroup E] (A B C D : E) : Prop :=
  B - A = C - D

/-- Definitional unfolding of `IsParallelogram`. -/
theorem isParallelogram_def {E : Type*} [AddCommGroup E] (A B C D : E) :
    IsParallelogram A B C D = (B - A = C - D) :=
  rfl

/-- Alternating-sum characterization of a parallelogram: `B - A = C - D` iff
`A - B + C - D = 0`. -/
theorem isParallelogram_iff_alt_sum {E : Type*} [AddCommGroup E] (A B C D : E) :
    IsParallelogram A B C D ↔ A - B + C - D = 0 := by
  rw [isParallelogram_def]
  constructor
  · intro h
    have hsub : (C - D) - (B - A) = 0 := sub_eq_zero.mpr h.symm
    simpa only [show (C - D) - (B - A) = A - B + C - D by abel] using hsub
  · intro h
    have hsub : (C - D) - (B - A) = 0 := by
      simpa only [show (C - D) - (B - A) = A - B + C - D by abel] using h
    exact (sub_eq_zero.mp hsub).symm

/-- Side-vector parameterization of a parallelogram `A B C D` from vertex `A`. -/
theorem isParallelogram_iff_exists_add {E : Type*} [AddCommGroup E] (A B C D : E) :
    IsParallelogram A B C D ↔ ∃ u v : E, B = A + u ∧ C = A + u + v ∧ D = A + v := by
  rw [isParallelogram_def]
  constructor
  · intro h
    refine ⟨B - A, D - A, (add_sub_cancel A B).symm, ?_, (add_sub_cancel A D).symm⟩
    calc
      C = (C - D) + D := (sub_add_cancel C D).symm
      _ = (B - A) + D := by rw [h]
      _ = A + (B - A) + (D - A) := by abel
  · rintro ⟨u, v, rfl, rfl, rfl⟩
    abel

/-- Scaling all four vertices of a parallelogram preserves `IsParallelogram`. -/
theorem IsParallelogram.smul {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    {A B C D : E} (r : R) (h : IsParallelogram A B C D) :
    IsParallelogram (r • A) (r • B) (r • C) (r • D) := by
  rw [isParallelogram_def] at h ⊢
  rw [← smul_sub, ← smul_sub, h]

/-- Translating on the left preserves `IsParallelogram`. -/
theorem IsParallelogram.add_left {E : Type*} [AddCommGroup E] (v : E) {A B C D : E}
    (h : IsParallelogram A B C D) :
    IsParallelogram (v + A) (v + B) (v + C) (v + D) := by
  rw [isParallelogram_def] at h ⊢
  simpa [add_sub_add_left_eq_sub] using h

/-- Translating on the right preserves `IsParallelogram`. -/
theorem IsParallelogram.add_right {E : Type*} [AddCommGroup E] (v : E) {A B C D : E}
    (h : IsParallelogram A B C D) :
    IsParallelogram (A + v) (B + v) (C + v) (D + v) := by
  rw [isParallelogram_def] at h ⊢
  simpa [add_sub_add_right_eq_sub] using h

/-- Any injective additive map preserves and reflects `IsParallelogram`. -/
theorem isParallelogram_map_iff {E F 𝓕 : Type*} [AddCommGroup E] [AddCommGroup F]
    [FunLike 𝓕 E F] [AddHomClass 𝓕 E F] (f : 𝓕) (hf : Function.Injective f)
    (A B C D : E) :
    IsParallelogram (f A) (f B) (f C) (f D) ↔ IsParallelogram A B C D := by
  have hsub : ∀ x y : E, f (x - y) = f x - f y := fun x y ↦
    eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])
  rw [isParallelogram_def, isParallelogram_def, ← hsub B A, ← hsub C D, hf.eq_iff]

@[simp, grind =]
theorem isParallelogram_equiv_iff {E F 𝓕 : Type*} [AddCommGroup E] [AddCommGroup F]
    [EquivLike 𝓕 E F] [AddEquivClass 𝓕 E F] (e : 𝓕) (A B C D : E) :
    IsParallelogram (e A) (e B) (e C) (e D) ↔ IsParallelogram A B C D :=
  isParallelogram_map_iff e (EquivLike.injective e) A B C D

/-- Identification with `ℂ` via `planeLinearIsometryEquiv` preserves and reflects
`IsParallelogram`. -/
theorem isParallelogram_planeLinearIsometryEquiv_iff
    (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsParallelogram (planeLinearIsometryEquiv A)
      (planeLinearIsometryEquiv B) (planeLinearIsometryEquiv C)
      (planeLinearIsometryEquiv D) ↔ IsParallelogram A B C D :=
  isParallelogram_equiv_iff planeLinearIsometryEquiv A B C D

/-- For a complex parallelogram `zA zB zC zD`, the alternating square sum equals
`2 * (zB - zA) * (zD - zA)`. -/
theorem IsParallelogram.altSqSum_eq {zA zB zC zD : ℂ} (h : IsParallelogram zA zB zC zD) :
    altSqSum zA zB zC zD = 2 * (zB - zA) * (zD - zA) := by
  obtain ⟨u, v, rfl, rfl, rfl⟩ := (isParallelogram_iff_exists_add zA zB zC zD).mp h
  rw [altSqSum_add]
  ring

/-- The norm of the alternating square sum of a complex parallelogram equals twice the product of
its adjacent side lengths. -/
theorem IsParallelogram.norm_altSqSum_eq {zA zB zC zD : ℂ} (h : IsParallelogram zA zB zC zD) :
    ‖altSqSum zA zB zC zD‖ = 2 * (dist zA zB * dist zA zD) := by
  rw [h.altSqSum_eq, norm_mul, norm_mul, Complex.norm_ofNat, dist_comm zA zB, dist_comm zA zD,
    dist_eq_norm, dist_eq_norm, mul_assoc]

/-- The alternating square sum of a complex parallelogram has modulus `2` if and only if the
product of its adjacent side lengths is `1`. -/
theorem IsParallelogram.norm_altSqSum_eq_two_iff {zA zB zC zD : ℂ}
    (h : IsParallelogram zA zB zC zD) :
    ‖altSqSum zA zB zC zD‖ = 2 ↔ dist zA zB * dist zA zD = 1 := by
  rw [h.norm_altSqSum_eq]
  constructor <;> intro h1 <;> linarith

/-- A (possibly degenerate) rectangle `A B C D` in a real inner product space: a parallelogram
with orthogonal adjacent sides `B - A` and `D - A`. -/
def IsRectangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D : E) : Prop :=
  IsParallelogram A B C D ∧ inner ℝ (B - A) (D - A) = 0

/-- Definitional unfolding of `IsRectangle`. -/
theorem isRectangle_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D : E) :
    IsRectangle A B C D = (IsParallelogram A B C D ∧ inner ℝ (B - A) (D - A) = 0) :=
  rfl

/-- Every rectangle is a parallelogram. -/
theorem IsRectangle.isParallelogram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D : E} (h : IsRectangle A B C D) : IsParallelogram A B C D :=
  h.1

/-- Adjacent sides of a rectangle are orthogonal. -/
theorem IsRectangle.inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D : E} (h : IsRectangle A B C D) : inner ℝ (B - A) (D - A) = 0 :=
  h.2

/-- Scaling all four vertices of a rectangle by a real scalar preserves `IsRectangle`. -/
theorem IsRectangle.smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D : E} (r : ℝ) (h : IsRectangle A B C D) :
    IsRectangle (r • A) (r • B) (r • C) (r • D) := by
  rw [isRectangle_def] at h ⊢
  refine ⟨h.1.smul r, ?_⟩
  rw [← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right, h.2, mul_zero, mul_zero]

/-- Translating on the left preserves `IsRectangle`. -/
theorem IsRectangle.add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {A B C D : E} (h : IsRectangle A B C D) :
    IsRectangle (v + A) (v + B) (v + C) (v + D) := by
  rw [isRectangle_def] at h ⊢
  refine ⟨h.1.add_left v, ?_⟩
  simpa [add_sub_add_left_eq_sub] using h.2

/-- Translating on the right preserves `IsRectangle`. -/
theorem IsRectangle.add_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {A B C D : E} (h : IsRectangle A B C D) :
    IsRectangle (A + v) (B + v) (C + v) (D + v) := by
  rw [isRectangle_def] at h ⊢
  refine ⟨h.1.add_right v, ?_⟩
  simpa [add_sub_add_right_eq_sub] using h.2

@[simp, grind =]
theorem isRectangle_map_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (A B C D : E) :
    IsRectangle (e A) (e B) (e C) (e D) ↔ IsRectangle A B C D := by
  rw [isRectangle_def, isRectangle_def, isParallelogram_equiv_iff e, ← map_sub, ← map_sub,
    e.inner_map_map]

/-- The closed parallelogram region spanned from vertex `A` by adjacent vertices `B` and `D`:
`{A + s • (B - A) + t • (D - A) | s, t ∈ [0, 1]}`. -/
def parallelogramRegion {E : Type*} [AddCommGroup E] [Module ℝ E] (A B D : E) : Set E :=
  {p : E | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    p = A + s • (B - A) + t • (D - A)}

/-- Definitional unfolding of `parallelogramRegion`. -/
theorem parallelogramRegion_def {E : Type*} [AddCommGroup E] [Module ℝ E] (A B D : E) :
    parallelogramRegion A B D =
      {p : E | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = A + s • (B - A) + t • (D - A)} :=
  rfl

@[simp, grind =]
theorem mem_parallelogramRegion_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B D p : E} :
    p ∈ parallelogramRegion A B D ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        p = A + s • (B - A) + t • (D - A) :=
  Iff.rfl

private noncomputable def planarPairMap (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
    smul_smul]

private lemma planarPairMap_apply (u v x : EuclideanSpace ℝ (Fin 2)) :
    planarPairMap u v x = x 0 • u + x 1 • v :=
  rfl

private lemma det_planarPairMap (u v : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (planarPairMap u v) = u 0 * v 1 - u 1 * v 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h0 : b 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have h1 : b 1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hp0 : planarPairMap u v (b 0) = u := by
    rw [planarPairMap_apply, h0]
    simp
  have hp1 : planarPairMap u v (b 1) = v := by
    rw [planarPairMap_apply, h1]
    simp
  simp only [LinearMap.toMatrix_apply, hp0, hp1, b, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  ring

private lemma parallelogramRegion_eq_image_parallelepiped
    (A B D : EuclideanSpace ℝ (Fin 2)) :
    parallelogramRegion A B D =
      (A + ·) ''
        (planarPairMap (B - A) (D - A) ''
          parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ)) := by
  ext p
  rw [mem_parallelogramRegion_iff, Set.mem_image]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨planarPairMap (B - A) (D - A) (WithLp.toLp 2 ![s, t]), ?_, ?_⟩
    · refine ⟨WithLp.toLp 2 ![s, t], ?_, rfl⟩
      rw [show parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ) =
          parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis from rfl,
        parallelepiped_basis_eq]
      intro i
      fin_cases i
      · simpa using hs
      · simpa using ht
    · rw [planarPairMap_apply]
      simp [add_assoc]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [show parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ) =
        parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis from rfl,
      parallelepiped_basis_eq] at hx
    exact ⟨x 0, hx 0, x 1, hx 1, by rw [planarPairMap_apply, add_assoc]⟩

/-- Planar Lebesgue area of the parallelogram region `parallelogramRegion A B D` in
`EuclideanSpace ℝ (Fin 2)`, equal to `|(B - A) 0 * (D - A) 1 - (B - A) 1 * (D - A) 0|`. -/
theorem volume_parallelogramRegion_plane (A B D : EuclideanSpace ℝ (Fin 2)) :
    (MeasureTheory.volume (parallelogramRegion A B D)).toReal =
      |(B - A) 0 * (D - A) 1 - (B - A) 1 * (D - A) 0| := by
  rw [parallelogramRegion_eq_image_parallelepiped A B D, Set.image_add_left,
    MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_image_linearMap,
    (EuclideanSpace.basisFun (Fin 2) ℝ).volume_parallelepiped, mul_one,
    det_planarPairMap, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Planar Lagrange identity connecting the determinant, inner product, and product of side
lengths of two adjacent sides from `A` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem det_sq_add_inner_sq_plane (A B D : EuclideanSpace ℝ (Fin 2)) :
    ((B - A) 0 * (D - A) 1 - (B - A) 1 * (D - A) 0) ^ 2 + inner ℝ (B - A) (D - A) ^ 2 =
      (dist A B * dist A D) ^ 2 := by
  have hnormB : dist A B ^ 2 = (B - A) 0 ^ 2 + (B - A) 1 ^ 2 := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hnormD : dist A D ^ 2 = (D - A) 0 ^ 2 + (D - A) 1 ^ 2 := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hinner : inner ℝ (B - A) (D - A) = (B - A) 0 * (D - A) 0 + (B - A) 1 * (D - A) 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [mul_pow, hnormB, hnormD, hinner]
  ring

/-- The planar Lebesgue area of a rectangle in `EuclideanSpace ℝ (Fin 2)` equals the product of
its two adjacent side lengths `dist A B * dist A D`. -/
theorem IsRectangle.volume_parallelogramRegion_eq_mul_dist
    {A B C D : EuclideanSpace ℝ (Fin 2)} (h : IsRectangle A B C D) :
    (MeasureTheory.volume (parallelogramRegion A B D)).toReal = dist A B * dist A D := by
  have hsq : ((B - A) 0 * (D - A) 1 - (B - A) 1 * (D - A) 0) ^ 2 =
      (dist A B * dist A D) ^ 2 := by
    simpa [h.inner_eq_zero] using det_sq_add_inner_sq_plane A B D
  rw [volume_parallelogramRegion_plane, ← Real.sqrt_sq_eq_abs, hsq,
    Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)]

/-- There exists a planar parallelogram of unit Lebesgue area whose adjacent side-length product
strictly exceeds `1`. -/
theorem exists_unit_area_parallelogram_one_lt_mul_dist :
    ∃ A B C D : EuclideanSpace ℝ (Fin 2),
      IsParallelogram A B C D ∧
      (MeasureTheory.volume (parallelogramRegion A B D)).toReal = 1 ∧
      1 < dist A B * dist A D := by
  refine ⟨0, WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(2 : ℝ), 1],
    WithLp.toLp 2 ![(1 : ℝ), 1], ?_, ?_, ?_⟩
  · rw [isParallelogram_def]
    ext i
    fin_cases i
    · simp; norm_num
    · simp
  · rw [volume_parallelogramRegion_plane]
    simp
  · have hAB : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 := by
      rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have hAD : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![(1 : ℝ), 1]) = Real.sqrt 2 := by
      rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    rw [hAB, hAD, one_mul]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- A quadruple `(A, B, C, D)` is monochromatic under a coloring `c : X → α` when all four
vertices receive the same color. -/
def IsMonochromaticQuad {X α : Type*} (c : X → α) (A B C D : X) : Prop :=
  c A = c B ∧ c B = c C ∧ c C = c D

/-- Definitional unfolding of `IsMonochromaticQuad`. -/
theorem isMonochromaticQuad_def {X α : Type*} (c : X → α) (A B C D : X) :
    IsMonochromaticQuad c A B C D = (c A = c B ∧ c B = c C ∧ c C = c D) :=
  rfl

/-- Color-existence characterization of `IsMonochromaticQuad`. -/
theorem isMonochromaticQuad_iff_exists_color {X α : Type*} (c : X → α) (A B C D : X) :
    IsMonochromaticQuad c A B C D ↔
      ∃ j : α, c A = j ∧ c B = j ∧ c C = j ∧ c D = j := by
  rw [isMonochromaticQuad_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨c A, rfl, h1.symm, h2.symm.trans h1.symm, h3.symm.trans (h2.symm.trans h1.symm)⟩
  · rintro ⟨j, hA, hB, hC, hD⟩
    exact ⟨hA.trans hB.symm, hB.trans hC.symm, hC.trans hD.symm⟩

@[simp, grind =]
theorem isMonochromaticQuad_comp {X Y α : Type*} (c : Y → α) (f : X → Y) (A B C D : X) :
    IsMonochromaticQuad (c ∘ f) A B C D ↔ IsMonochromaticQuad c (f A) (f B) (f C) (f D) :=
  Iff.rfl

end Papers.arxiv_2609_00583
