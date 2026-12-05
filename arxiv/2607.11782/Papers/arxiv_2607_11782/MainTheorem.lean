module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, Wenjun
   Yu, "All simplices exhibit canonical Ramsey property", arXiv:2607.11782,
   https://arxiv.org/abs/2607.11782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11782.Contraction
public import Papers.arxiv_2607_11782.TreeProduct

import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# All Simplices Exhibit the Canonical Ramsey Property

Complete proof of the main theorem and concluding consequences of `arXiv:2607.11782` ("All simplices
exhibit canonical Ramsey property" by Gennian Ge, Yang Shu, Zixiang Xu, and Wenjun Yu), proved in
standard Lean axioms.

Every finite nondegenerate simplex `T` in a real inner product space admits a finite Euclidean
configuration `W` satisfying `CanonicalArrow W T T`, and hence has the canonical Ramsey property
(`IsCanonicallyRamsey T`): there exists an ambient dimension `n₀ = n₀(T)` independent of the number
of colors `r` such that `EuclideanGallaiRamsey n r T T` holds for all `r ≥ 1` and all `n ≥ n₀`.
Combining orthogonal simplex unions with simultaneous Gram-matrix contraction and orthogonal
regular-simplex lifting further yields the asymmetric canonical Ramsey theorem and nondegenerate
simplex witnesses `R` satisfying `CanonicalArrow R S T` for any pair of nondegenerate simplices `S`
and `T`.

## Main declarations

- `Papers.«arxiv-2607.11782».exists_finite_canonicalArrow_self_of_isNondegenerateSimplex`: for any
  nondegenerate simplex `T` in a real inner product space, there exists a finite configuration
  `W ⊆ ℝ^d` satisfying `CanonicalArrow W T T`.
- `Papers.«arxiv-2607.11782».exists_euclideanGallaiRamsey_of_isNondegenerateSimplex`,
  `Papers.«arxiv-2607.11782».isCanonicallyRamsey_of_isNondegenerateSimplex`,
  `Papers.«arxiv-2607.11782».main_theorem_canonical_ramsey_simplex`: ambient Gallai–Ramsey
  dimension threshold and canonical Ramsey property for all nondegenerate simplices, together with
  `Affine.Simplex` specializations (`exists_finite_canonicalArrow_range_simplex`,
  `exists_euclideanGallaiRamsey_range_simplex`, `isCanonicallyRamsey_range_simplex`).
- `Papers.«arxiv-2607.11782».jointEmbedLeft`, `Papers.«arxiv-2607.11782».jointEmbedRight`,
  `Papers.«arxiv-2607.11782».jointSimplexUnion`,
  `Papers.«arxiv-2607.11782».exists_joint_nondegenerateSimplex`: orthogonal union embedding two
  arbitrary nondegenerate simplices `S` and `T` as disjoint faces of a single nondegenerate simplex
  `U = S' ∪ T'`.
- `Papers.«arxiv-2607.11782».exists_finite_canonicalArrow_of_isNondegenerateSimplex`,
  `Papers.«arxiv-2607.11782».exists_asymmetric_euclideanGallaiRamsey_of_isNondegenerateSimplex`:
  asymmetric canonical Ramsey witness `CanonicalArrow W S T` and uniform ambient Gallai–Ramsey
  dimension threshold for any two nondegenerate simplices `S` and `T`.
- `Papers.«arxiv-2607.11782».exists_simplex_canonicalArrow_of_isNondegenerateSimplex`,
  `Papers.«arxiv-2607.11782».exists_simplex_canonicalArrow_self_of_isNondegenerateSimplex`:
  lifting canonical Ramsey witnesses to nondegenerate simplices `R ⊆ ℝ^N` satisfying
  `CanonicalArrow R S T` for arbitrary nondegenerate simplices `S` and `T`.
- `Papers.«arxiv-2607.11782».mul_pred_add_one_le_ncard_of_canonicalArrow`,
  `Papers.«arxiv-2607.11782».anisotropicTetrahedron`,
  `Papers.«arxiv-2607.11782».rightTriangle345`,
  `Papers.«arxiv-2607.11782».not_isNondegenerateSimplex_collinearThree`,
  `Papers.«arxiv-2607.11782».not_exists_contracted_of_dist_lt`: quantitative pigeonhole lower bound
  on canonical witnesses, explicit non-regular 2D/3D simplex instantiations, and hypothesis
  sharpness witnesses.

## Source correspondence

Corresponds to `all_simplices_canonical_ramsey.tex`:
- Section 1, `\label{thm:main}` and Subsection 2.2 (lines 178–184, 254–260, 311, 329–338):
  `exists_finite_canonicalArrow_self_of_isNondegenerateSimplex`,
  `exists_dim_finite_canonicalArrow_self_of_isNondegenerateSimplex`,
  `exists_euclideanGallaiRamsey_of_isNondegenerateSimplex`,
  `isCanonicallyRamsey_of_isNondegenerateSimplex`, `main_theorem_canonical_ramsey_simplex`.
- Section 2 circumsphere remark (line 193) and Section 3 sphericity remark (line 349):
  `IsNondegenerateSimplex.isSphericalInAffineSpan`, `IsNondegenerateSimplex.isSpherical`.
- Section 3 ("Asymmetric form", line 343): `jointEmbedLeft`, `jointEmbedRight`,
  `jointSimplexUnion`, `isNondegenerateSimplex_jointSimplexUnion`,
  `exists_joint_nondegenerateSimplex`, `exists_finite_canonicalArrow_of_isNondegenerateSimplex`,
  `exists_asymmetric_euclideanGallaiRamsey_of_isNondegenerateSimplex`.
- Section 3 ("Simplex witnesses", lines 345–346):
  `exists_simplex_canonicalArrow_of_isNondegenerateSimplex`,
  `exists_simplex_canonicalArrow_self_of_isNondegenerateSimplex`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_11782

/-! ### 1. Circumspheres and the Main Canonical Ramsey Theorem for Simplices -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nondegenerate simplex `B` lies on the sphere of squared radius `crad B hB ^ 2` centered at
`circumcenter B hB` inside `affineSpan ℝ B`. -/
theorem IsNondegenerateSimplex.isSphericalInAffineSpan {B : Set E} (hB : IsNondegenerateSimplex B) :
    B.IsSphericalInAffineSpan (circumcenter B hB) (crad B hB ^ 2) := by
  rw [Set.isSphericalInAffineSpan_def, Set.isSphericalOn_def]
  refine ⟨circumcenter_mem_affineSpan hB, fun x hx ↦ ?_⟩
  rw [← dist_eq_norm, dist_circumcenter_eq_crad hB hx]

/-- Every nondegenerate simplex `B` lies on the sphere of squared radius `crad B hB ^ 2` centered at
`circumcenter B hB`. -/
theorem IsNondegenerateSimplex.isSphericalOn_circumcenter {B : Set E}
    (hB : IsNondegenerateSimplex B) :
    B.IsSphericalOn (circumcenter B hB) (crad B hB ^ 2) :=
  ((Set.isSphericalInAffineSpan_def B _ _).mp hB.isSphericalInAffineSpan).2

/-- Every nondegenerate simplex in a real inner product space is spherical. -/
theorem IsNondegenerateSimplex.isSpherical {B : Set E} (hB : IsNondegenerateSimplex B) :
    B.IsSpherical :=
  (Set.isSpherical_def B).mpr ⟨circumcenter B hB, crad B hB ^ 2, hB.isSphericalOn_circumcenter⟩

/-- Every nondegenerate simplex `T` in a real inner product space admits a finite Euclidean
configuration `W ⊆ ℝ^d` that canonically arrows `(T; T)`. -/
theorem exists_finite_canonicalArrow_self_of_isNondegenerateSimplex
    {T : Set E} (hT : IsNondegenerateSimplex T) :
    ∃ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))),
      W.Finite ∧ CanonicalArrow W T T := by
  rcases eq_or_lt_of_le hT.ncard_pos with hk1 | hk_gt
  · obtain ⟨n₀, W₀, hW₀_fin, hcong⟩ := exists_congruent_subset_euclideanSpace hT.finite
    exact ⟨n₀, W₀, hW₀_fin,
      (canonicalArrow_self_of_ncard_eq_one hk1.symm).of_areCongruent_host hcong⟩
  · have hk : 2 ≤ T.ncard := by omega
    obtain ⟨t, ht_range, _, ht_indep⟩ := hT.exists_fin_indexing
    let h_star : ℝ := minSuccessiveHeight t hk
    have hh_star_pos : 0 < h_star := minSuccessiveHeight_pos ht_indep hk
    have hq : 1 ≤ T.ncard - 1 := by omega
    obtain ⟨M, B₀, hB₀, hB₀_arrow⟩ := exists_simplex_euclideanArrow hT hk hq
    let ρ₀ : ℝ := crad B₀ hB₀
    have hρ₀_nn : 0 ≤ ρ₀ := crad_nonneg hB₀
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (1 : ℝ) ((ρ₀ / h_star) ^ 2))
    have hm_gt_one : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    have hm : 1 ≤ m := by exact_mod_cast hm_gt_one.le
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_sqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hratio_sq : (ρ₀ / h_star) ^ 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
    have hratio_lt : ρ₀ / h_star < Real.sqrt (m : ℝ) := by
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg (ρ₀ / h_star)) hratio_sq
      rwa [Real.sqrt_sq (div_nonneg hρ₀_nn hh_star_pos.le)] at hsqrt
    have hρ₀_lt : ρ₀ < Real.sqrt (m : ℝ) * h_star := (div_lt_iff₀ hh_star_pos).mp hratio_lt
    let α : ℝ := (Real.sqrt (m : ℝ))⁻¹
    have hα_pos : 0 < α := inv_pos.mpr hm_sqrt_pos
    have hα_ne : α ≠ 0 := hα_pos.ne'
    let A : Set E := (α • ·) '' T
    let B : Set (EuclideanSpace ℝ (Fin M)) := (α • ·) '' B₀
    have hA : IsNondegenerateSimplex A := hT.image_smul hα_ne
    have hB : IsNondegenerateSimplex B := hB₀.image_smul hα_ne
    have hBA : B.EuclideanArrow (T.ncard - 1) A := hB₀_arrow.image_smul hα_ne
    have hcrad : crad B hB < h_star := by
      rw [crad_image_smul hα_pos hB₀]
      change (Real.sqrt (m : ℝ))⁻¹ * ρ₀ < h_star
      rw [inv_mul_eq_div, div_lt_iff₀ hm_sqrt_pos]
      linarith
    obtain ⟨_, R, hR, hR_arrow⟩ :=
      exists_tree_simplex_canonicalArrow hT hk t ht_range ht_indep hA hB hBA hcrad
    obtain ⟨d, W, hW_fin, hW_arrow⟩ :=
      exists_finite_canonicalArrow_euclidPow hA.nonempty hk hR hR_arrow hm
    obtain ⟨D, hD_sub, hTD_cong⟩ := exists_diagonal_copy_in_euclidPow T hm
    exact ⟨d, W, hW_fin,
      (hW_arrow.mono_monoTarget hD_sub).of_areCongruent_monoTarget hTD_cong.symm⟩

/-- Every nondegenerate simplex `T` admits an ambient dimension threshold `n₀` such that every
Euclidean space `ℝ^n` with `n ≥ n₀` contains a finite configuration `W` satisfying
`CanonicalArrow W T T`. -/
theorem exists_dim_finite_canonicalArrow_self_of_isNondegenerateSimplex
    {T : Set E} (hT : IsNondegenerateSimplex T) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ W : Set (EuclideanSpace ℝ (Fin n)), W.Finite ∧ CanonicalArrow W T T := by
  obtain ⟨n₀, W₀, hW₀_fin, hW₀_arrow⟩ :=
    exists_finite_canonicalArrow_self_of_isNondegenerateSimplex hT
  refine ⟨n₀, fun n hn ↦ ⟨coordIncl hn '' W₀, hW₀_fin.image _, ?_⟩⟩
  exact hW₀_arrow.of_areCongruent_host
    (Set.AreCongruent.of_isometry (coordIncl hn).isometry (coordIncl hn).injective)

/-- For every nondegenerate simplex `T` in a real inner product space, there exists an integer
`n₀ = n₀(T)` independent of the number of colors `r` such that `EuclideanGallaiRamsey n r T T`
holds for every `r ≥ 1` and every `n ≥ n₀`. -/
theorem exists_euclideanGallaiRamsey_of_isNondegenerateSimplex
    {T : Set E} (hT : IsNondegenerateSimplex T) :
    ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r T T := by
  obtain ⟨_, W, hW_fin, hW_arrow⟩ :=
    exists_finite_canonicalArrow_self_of_isNondegenerateSimplex hT
  exact exists_euclideanGallaiRamsey_of_canonicalArrow hW_fin hW_arrow

/-- Every nondegenerate simplex in a real inner product space has the canonical Ramsey property. -/
theorem isCanonicallyRamsey_of_isNondegenerateSimplex
    {T : Set E} (hT : IsNondegenerateSimplex T) :
    IsCanonicallyRamsey T := by
  obtain ⟨_, W, hW_fin, hW_arrow⟩ :=
    exists_finite_canonicalArrow_self_of_isNondegenerateSimplex hT
  exact IsCanonicallyRamsey.of_canonicalArrow hW_fin hW_arrow

/-- Combined form of the canonical simplex Ramsey theorem: every nondegenerate simplex `T` admits
both a finite witness `W` with `CanonicalArrow W T T` and a color-independent dimension threshold
`n₀` for `EuclideanGallaiRamsey n r T T`. -/
theorem main_theorem_canonical_ramsey_simplex
    {T : Set E} (hT : IsNondegenerateSimplex T) :
    (∃ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))), W.Finite ∧ CanonicalArrow W T T) ∧
      ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r T T :=
  ⟨exists_finite_canonicalArrow_self_of_isNondegenerateSimplex hT,
    exists_euclideanGallaiRamsey_of_isNondegenerateSimplex hT⟩

/-- Indexed form of the canonical simplex Ramsey theorem: the vertex range of any finite nonempty
affinely independent family in a real inner product space is canonically Ramsey. -/
theorem isCanonicallyRamsey_range_of_affineIndependent
    {ι : Type*} [Finite ι] [Nonempty ι] {p : ι → E} (hp : AffineIndependent ℝ p) :
    IsCanonicallyRamsey (Set.range p) :=
  isCanonicallyRamsey_of_isNondegenerateSimplex
    (isNondegenerateSimplex_range_of_affineIndependent hp)

/-- Finite canonical witness `CanonicalArrow W (Set.range s.points) (Set.range s.points)` for any
`Affine.Simplex ℝ E m`. -/
theorem exists_finite_canonicalArrow_range_simplex {m : ℕ} (s : Affine.Simplex ℝ E m) :
    ∃ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))),
      W.Finite ∧ CanonicalArrow W (Set.range s.points) (Set.range s.points) :=
  exists_finite_canonicalArrow_self_of_isNondegenerateSimplex
    (isNondegenerateSimplex_range_simplex s)

/-- Uniform ambient Gallai–Ramsey dimension threshold for the vertex set of any
`Affine.Simplex ℝ E m`. -/
theorem exists_euclideanGallaiRamsey_range_simplex {m : ℕ} (s : Affine.Simplex ℝ E m) :
    ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n →
      EuclideanGallaiRamsey n r (Set.range s.points) (Set.range s.points) :=
  exists_euclideanGallaiRamsey_of_isNondegenerateSimplex (isNondegenerateSimplex_range_simplex s)

/-- The vertex set of every `Affine.Simplex ℝ E m` has the canonical Ramsey property. -/
theorem isCanonicallyRamsey_range_simplex {m : ℕ} (s : Affine.Simplex ℝ E m) :
    IsCanonicallyRamsey (Set.range s.points) :=
  isCanonicallyRamsey_of_isNondegenerateSimplex (isNondegenerateSimplex_range_simplex s)

end MainTheorem

/-! ### 2. Orthogonal Union of Simplices and the Asymmetric Canonical Ramsey Theorem -/

section AsymmetricForm

/-- Isometric embedding `x ↦ ((x, 0), 0)` of `E₁` into the orthogonal `L²` sum
`WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)`. -/
def jointEmbedLeft {E₁ E₂ : Type*} [Zero E₂] (x : E₁) :
    WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0)

theorem jointEmbedLeft_def {E₁ E₂ : Type*} [Zero E₂] (x : E₁) :
    jointEmbedLeft (E₂ := E₂) x = WithLp.toLp 2 (WithLp.toLp 2 (x, 0), 0) := by rfl

@[simp, grind =]
theorem jointEmbedLeft_fst_fst {E₁ E₂ : Type*} [Zero E₂] (x : E₁) :
    (jointEmbedLeft (E₂ := E₂) x).fst.fst = x := by rfl

@[simp, grind =]
theorem jointEmbedLeft_fst_snd {E₁ E₂ : Type*} [Zero E₂] (x : E₁) :
    (jointEmbedLeft (E₂ := E₂) x).fst.snd = 0 := by rfl

@[simp, grind =]
theorem jointEmbedLeft_snd {E₁ E₂ : Type*} [Zero E₂] (x : E₁) :
    (jointEmbedLeft (E₂ := E₂) x).snd = 0 := by rfl

/-- Isometric embedding `y ↦ ((0, y), 1)` of `E₂` into the affine hyperplane at height `1` inside
`WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)`. -/
def jointEmbedRight {E₁ E₂ : Type*} [Zero E₁] (y : E₂) :
    WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 (0, y), 1)

theorem jointEmbedRight_def {E₁ E₂ : Type*} [Zero E₁] (y : E₂) :
    jointEmbedRight (E₁ := E₁) y = WithLp.toLp 2 (WithLp.toLp 2 (0, y), 1) := by rfl

@[simp, grind =]
theorem jointEmbedRight_fst_fst {E₁ E₂ : Type*} [Zero E₁] (y : E₂) :
    (jointEmbedRight (E₁ := E₁) y).fst.fst = 0 := by rfl

@[simp, grind =]
theorem jointEmbedRight_fst_snd {E₁ E₂ : Type*} [Zero E₁] (y : E₂) :
    (jointEmbedRight (E₁ := E₁) y).fst.snd = y := by rfl

@[simp, grind =]
theorem jointEmbedRight_snd {E₁ E₂ : Type*} [Zero E₁] (y : E₂) :
    (jointEmbedRight (E₁ := E₁) y).snd = 1 := by rfl

/-- Orthogonal union `S' ∪ T'` of two configurations `S ⊆ E₁` and `T ⊆ E₂` inside
`WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)`. -/
def jointSimplexUnion {E₁ E₂ : Type*} [Zero E₁] [Zero E₂] (S : Set E₁) (T : Set E₂) :
    Set (WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)) :=
  jointEmbedLeft (E₂ := E₂) '' S ∪ jointEmbedRight (E₁ := E₁) '' T

theorem jointSimplexUnion_def {E₁ E₂ : Type*} [Zero E₁] [Zero E₂] (S : Set E₁) (T : Set E₂) :
    jointSimplexUnion S T =
      jointEmbedLeft (E₂ := E₂) '' S ∪ jointEmbedRight (E₁ := E₁) '' T := by rfl

@[simp, grind =]
theorem mem_jointSimplexUnion_iff {E₁ E₂ : Type*} [Zero E₁] [Zero E₂]
    {S : Set E₁} {T : Set E₂} {z : WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)} :
    z ∈ jointSimplexUnion S T ↔
      z ∈ jointEmbedLeft (E₂ := E₂) '' S ∨ z ∈ jointEmbedRight (E₁ := E₁) '' T := by rfl

/-- `jointEmbedLeft` is an isometry. -/
theorem isometry_jointEmbedLeft {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] :
    Isometry (jointEmbedLeft (E₁ := E₁) (E₂ := E₂)) :=
  Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change (‖x₁ - x₂‖ ^ 2 + ‖(0 : E₂) - 0‖ ^ 2) + ‖(0 : ℝ) - 0‖ ^ 2 = ‖x₁ - x₂‖ ^ 2
    simp

/-- `jointEmbedRight` is an isometry. -/
theorem isometry_jointEmbedRight {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] :
    Isometry (jointEmbedRight (E₁ := E₁) (E₂ := E₂)) :=
  Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change (‖(0 : E₁) - 0‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) + ‖(1 : ℝ) - 1‖ ^ 2 = ‖y₁ - y₂‖ ^ 2
    simp

/-- Images under `jointEmbedLeft` and `jointEmbedRight` are disjoint because their last `ℝ`
coordinates are `0` and `1`. -/
theorem disjoint_image_jointEmbedLeft_jointEmbedRight {E₁ E₂ : Type*} [Zero E₁] [Zero E₂]
    (S : Set E₁) (T : Set E₂) :
    Disjoint (jointEmbedLeft (E₂ := E₂) '' S) (jointEmbedRight (E₁ := E₁) '' T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, heq⟩
  have hsnd := congrArg (fun p : WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ) ↦ p.snd) heq
  norm_num at hsnd

/-- If `S : Set E₁` and `T : Set E₂` are nondegenerate simplices, then their orthogonal union
`jointSimplexUnion S T` is a nondegenerate simplex. -/
theorem isNondegenerateSimplex_jointSimplexUnion
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₁} {T : Set E₂}
    (hS : IsNondegenerateSimplex S) (hT : IsNondegenerateSimplex T) :
    IsNondegenerateSimplex (jointSimplexUnion S T) := by
  classical
  have : Finite S := hS.finite.to_subtype
  have : Finite T := hT.finite.to_subtype
  have : Nonempty S := hS.nonempty.to_subtype
  cases nonempty_fintype S
  cases nonempty_fintype T
  let M := WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)
  let p : S ⊕ T → M :=
    Sum.elim (fun x : S ↦ jointEmbedLeft (E₂ := E₂) x.1)
      (fun y : T ↦ jointEmbedRight (E₁ := E₁) y.1)
  have hrange : Set.range p = jointSimplexUnion S T := by
    ext z
    rw [mem_jointSimplexUnion_iff, Set.mem_range, Sum.exists]
    simp only [p, Sum.elim_inl, Sum.elim_inr, Set.mem_image]
    exact ⟨fun h ↦ h.imp (fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩) (fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩),
      fun h ↦ h.imp (fun ⟨x, hx, heq⟩ ↦ ⟨⟨x, hx⟩, heq⟩) (fun ⟨y, hy, heq⟩ ↦ ⟨⟨y, hy⟩, heq⟩)⟩
  have hp_indep : AffineIndependent ℝ p := by
    rw [affineIndependent_iff]
    intro s c hc_sum hc_comb
    let c' : S ⊕ T → ℝ := fun z ↦ if z ∈ s then c z else 0
    have hc'_sum : ∑ z : S ⊕ T, c' z = 0 := by
      have hzero : ∀ z ∈ (Finset.univ : Finset (S ⊕ T)), z ∉ s → c' z = 0 :=
        fun z _ hz ↦ by simp [c', hz]
      rw [← Finset.sum_subset (Finset.subset_univ s) hzero]
      exact (Finset.sum_congr rfl fun z hz ↦ by simp [c', hz]).trans hc_sum
    have hc'_comb : ∑ z : S ⊕ T, c' z • p z = 0 := by
      have hzero : ∀ z ∈ (Finset.univ : Finset (S ⊕ T)), z ∉ s → c' z • p z = 0 :=
        fun z _ hz ↦ by simp [c', hz]
      rw [← Finset.sum_subset (Finset.subset_univ s) hzero]
      exact (Finset.sum_congr rfl fun z hz ↦ by simp [c', hz]).trans hc_comb
    rw [Fintype.sum_sum_type] at hc'_sum hc'_comb
    let projR : M →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ q.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let proj₁ : M →ₗ[ℝ] E₁ :=
      { toFun := fun q ↦ q.fst.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let proj₂ : M →ₗ[ℝ] E₂ :=
      { toFun := fun q ↦ q.fst.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hprojR : ∀ q : M, projR q = q.snd := fun _ ↦ rfl
    have hproj₁ : ∀ q : M, proj₁ q = q.fst.fst := fun _ ↦ rfl
    have hproj₂ : ∀ q : M, proj₂ q = q.fst.snd := fun _ ↦ rfl
    have hsumT : ∑ y : T, c' (Sum.inr y) = 0 := by
      have h := congrArg projR hc'_comb
      rw [map_add, map_sum, map_sum, map_zero] at h
      simp_rw [map_smul, hprojR] at h
      simpa [p] using h
    have hsumS : ∑ x : S, c' (Sum.inl x) = 0 := by linarith
    have hcombS : ∑ x : S, c' (Sum.inl x) • (x : E₁) = 0 := by
      have h := congrArg proj₁ hc'_comb
      rw [map_add, map_sum, map_sum, map_zero] at h
      simp_rw [map_smul, hproj₁] at h
      simpa [p] using h
    have hcombT : ∑ y : T, c' (Sum.inr y) • (y : E₂) = 0 := by
      have h := congrArg proj₂ hc'_comb
      rw [map_add, map_sum, map_sum, map_zero] at h
      simp_rw [map_smul, hproj₂] at h
      simpa [p] using h
    have hcS : ∀ x : S, c' (Sum.inl x) = 0 := fun x ↦
      affineIndependent_iff.mp hS.affineIndependent Finset.univ (fun x ↦ c' (Sum.inl x))
        hsumS hcombS x (Finset.mem_univ x)
    have hcT : ∀ y : T, c' (Sum.inr y) = 0 := fun y ↦
      affineIndependent_iff.mp hT.affineIndependent Finset.univ (fun y ↦ c' (Sum.inr y))
        hsumT hcombT y (Finset.mem_univ y)
    intro z hz
    suffices hcz : c' z = 0 by simpa [c', hz] using hcz
    rcases z with x | y
    · exact hcS x
    · exact hcT y
  have : Nonempty (S ⊕ T) := ⟨Sum.inl (Classical.arbitrary S)⟩
  exact hrange ▸ isNondegenerateSimplex_range_of_affineIndependent hp_indep

/-- Cardinality of `jointSimplexUnion S T` for finite configurations `S` and `T`. -/
theorem ncard_jointSimplexUnion
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {S : Set E₁} {T : Set E₂} (hS : S.Finite) (hT : T.Finite) :
    (jointSimplexUnion S T).ncard = S.ncard + T.ncard := by
  rw [jointSimplexUnion_def,
    Set.ncard_union_eq (disjoint_image_jointEmbedLeft_jointEmbedRight S T)
      (hS.image _) (hT.image _),
    Set.ncard_image_of_injective S isometry_jointEmbedLeft.injective,
    Set.ncard_image_of_injective T isometry_jointEmbedRight.injective]

/-- Any two nondegenerate simplices `S : Set E₁` and `T : Set E₂` embed as congruent subsets of a
single nondegenerate simplex `U` in `WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ)`. -/
theorem exists_joint_nondegenerateSimplex
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₁} {T : Set E₂}
    (hS : IsNondegenerateSimplex S) (hT : IsNondegenerateSimplex T) :
    ∃ (U S' T' : Set (WithLp 2 (WithLp 2 (E₁ × E₂) × ℝ))),
      IsNondegenerateSimplex U ∧ S' ⊆ U ∧ T' ⊆ U ∧
        S.AreCongruent S' ∧ T.AreCongruent T' := by
  refine ⟨jointSimplexUnion S T, jointEmbedLeft (E₂ := E₂) '' S,
    jointEmbedRight (E₁ := E₁) '' T, isNondegenerateSimplex_jointSimplexUnion hS hT, ?_, ?_,
    Set.AreCongruent.of_isometry isometry_jointEmbedLeft isometry_jointEmbedLeft.injective,
    Set.AreCongruent.of_isometry isometry_jointEmbedRight isometry_jointEmbedRight.injective⟩
  · rw [jointSimplexUnion_def]; exact Set.subset_union_left
  · rw [jointSimplexUnion_def]; exact Set.subset_union_right

/-- Coordinate-space realization of `exists_joint_nondegenerateSimplex`: any two nondegenerate
simplices `S` and `T` embed congruently into a single nondegenerate simplex `U ⊆ ℝ^d`. -/
theorem exists_joint_nondegenerateSimplex_euclideanSpace
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₁} {T : Set E₂}
    (hS : IsNondegenerateSimplex S) (hT : IsNondegenerateSimplex T) :
    ∃ (d : ℕ) (U S' T' : Set (EuclideanSpace ℝ (Fin d))),
      IsNondegenerateSimplex U ∧ S' ⊆ U ∧ T' ⊆ U ∧
        S.AreCongruent S' ∧ T.AreCongruent T' := by
  obtain ⟨U₀, S₀, T₀, hU₀, hS₀_sub, hT₀_sub, hS₀_cong, hT₀_cong⟩ :=
    exists_joint_nondegenerateSimplex hS hT
  obtain ⟨d, U, _, hU_cong⟩ := exists_congruent_subset_euclideanSpace hU₀.finite
  have hU_simp : IsNondegenerateSimplex U := hU₀.of_areCongruent hU_cong
  rw [Set.areCongruent_def] at hU_cong
  obtain ⟨e, he⟩ := hU_cong
  let pushSet : ∀ {A : Set _}, A ⊆ U₀ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun {A} hsub ↦ Set.range fun a : A ↦ (e ⟨a.1, hsub a.2⟩ : EuclideanSpace ℝ (Fin d))
  have hpush : ∀ {A : Set _} (hsub : A ⊆ U₀), pushSet hsub ⊆ U ∧ A.AreCongruent (pushSet hsub) := by
    intro A hsub
    let g : A → EuclideanSpace ℝ (Fin d) := fun a ↦ (e ⟨a.1, hsub a.2⟩ : EuclideanSpace ℝ (Fin d))
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext hab)))
    exact ⟨by rintro _ ⟨a, rfl⟩; exact (e ⟨a.1, hsub a.2⟩).2,
      (Set.areCongruent_def _ _).mpr
        ⟨Equiv.ofInjective g hg_inj, fun a b ↦ he ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩⟩⟩
  obtain ⟨hS'_sub, hS'_cong⟩ := hpush hS₀_sub
  obtain ⟨hT'_sub, hT'_cong⟩ := hpush hT₀_sub
  exact ⟨d, U, pushSet hS₀_sub, pushSet hT₀_sub, hU_simp, hS'_sub, hT'_sub,
    hS₀_cong.trans hS'_cong, hT₀_cong.trans hT'_cong⟩

/-- Asymmetric canonical Ramsey theorem for simplices: for any two nondegenerate simplices
`S : Set E₁` and `T : Set E₂`, there exists a finite configuration `W ⊆ ℝ^d` satisfying
`CanonicalArrow W S T`. -/
theorem exists_finite_canonicalArrow_of_isNondegenerateSimplex
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₁} {T : Set E₂}
    (hS : IsNondegenerateSimplex S) (hT : IsNondegenerateSimplex T) :
    ∃ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))),
      W.Finite ∧ CanonicalArrow W S T := by
  obtain ⟨U, S', T', hU, hS'_sub, hT'_sub, hS_cong, hT_cong⟩ :=
    exists_joint_nondegenerateSimplex hS hT
  obtain ⟨d, W, hW_fin, hW_arrow⟩ := exists_finite_canonicalArrow_self_of_isNondegenerateSimplex hU
  have h1 : CanonicalArrow W S U :=
    (hW_arrow.mono_monoTarget hS'_sub).of_areCongruent_monoTarget hS_cong.symm
  have h2 : CanonicalArrow W S T :=
    (h1.mono_rainbowTarget hT'_sub).of_areCongruent_rainbowTarget hT_cong.symm
  exact ⟨d, W, hW_fin, h2⟩

/-- Asymmetric ambient Euclidean Gallai–Ramsey consequence: for any two nondegenerate simplices
`S : Set E₁` and `T : Set E₂`, there exists a color-independent dimension threshold `n₀` such that
`EuclideanGallaiRamsey n r S T` holds for all `r ≥ 1` and all `n ≥ n₀`. -/
theorem exists_asymmetric_euclideanGallaiRamsey_of_isNondegenerateSimplex
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₁} {T : Set E₂}
    (hS : IsNondegenerateSimplex S) (hT : IsNondegenerateSimplex T) :
    ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n → EuclideanGallaiRamsey n r S T := by
  obtain ⟨_, W, hW_fin, hW_arrow⟩ :=
    exists_finite_canonicalArrow_of_isNondegenerateSimplex hS hT
  exact exists_euclideanGallaiRamsey_of_canonicalArrow hW_fin hW_arrow

/-- `Affine.Simplex` specialization of `exists_finite_canonicalArrow_of_isNondegenerateSimplex`. -/
theorem exists_finite_canonicalArrow_range_simplex_pair
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {m₁ m₂ : ℕ} (s₁ : Affine.Simplex ℝ E₁ m₁) (s₂ : Affine.Simplex ℝ E₂ m₂) :
    ∃ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))),
      W.Finite ∧ CanonicalArrow W (Set.range s₁.points) (Set.range s₂.points) :=
  exists_finite_canonicalArrow_of_isNondegenerateSimplex
    (isNondegenerateSimplex_range_simplex s₁) (isNondegenerateSimplex_range_simplex s₂)

end AsymmetricForm

/-! ### 3. Simplex Canonical Ramsey Witnesses -/

section SimplexCanonicalWitnesses

private lemma nonempty_of_canonicalArrow {E F G : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {Y : Set E} {S : Set F} {T : Set G}
    (hS : S.Nonempty) (hT : T.Nonempty) (harrow : CanonicalArrow Y S T) :
    Y.Nonempty := by
  rcases harrow.elim_coloring (fun _ : Y ↦ ()) with hmono | hrain
  · obtain ⟨S', hsub, hcong, _⟩ := hasMonoCopy_iff.mp hmono
    obtain ⟨s₀, hs₀⟩ := hS
    rw [Set.areCongruent_def] at hcong
    obtain ⟨e, _⟩ := hcong
    exact ⟨(e ⟨s₀, hs₀⟩).1, hsub (e ⟨s₀, hs₀⟩).2⟩
  · obtain ⟨T', hsub, hcong, _⟩ := hasRainbowCopy_iff.mp hrain
    obtain ⟨t₀, ht₀⟩ := hT
    rw [Set.areCongruent_def] at hcong
    obtain ⟨e, _⟩ := hcong
    exact ⟨(e ⟨t₀, ht₀⟩).1, hsub (e ⟨t₀, ht₀⟩).2⟩

/-- Simplex canonical Ramsey witness theorem: for any two nondegenerate simplices `S : Set E₁` and
`T : Set E₂`, there exists a nondegenerate simplex `R ⊆ ℝ^N` satisfying `CanonicalArrow R S T`. -/
theorem exists_simplex_canonicalArrow_of_isNondegenerateSimplex
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {S : Set E₁} {T : Set E₂}
    (hS : IsNondegenerateSimplex S) (hT : IsNondegenerateSimplex T) :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧ CanonicalArrow R S T := by
  rcases eq_or_lt_of_le hS.ncard_pos with hS1 | hS_gt
  · exact ⟨0, {(0 : EuclideanSpace ℝ (Fin 0))}, isNondegenerateSimplex_singleton 0,
      canonicalArrow_of_monoTarget_ncard_eq_one (Set.singleton_nonempty _) hS1.symm T⟩
  · rcases eq_or_lt_of_le hT.ncard_pos with hT1 | hT_gt
    · exact ⟨0, {(0 : EuclideanSpace ℝ (Fin 0))}, isNondegenerateSimplex_singleton 0,
        canonicalArrow_of_rainbowTarget_ncard_eq_one (Set.singleton_nonempty _) S hT1.symm⟩
    · have hkS : 2 ≤ S.ncard := by omega
      have hkT : 2 ≤ T.ncard := by omega
      obtain ⟨lamS, hlamS_pos, hcontrS⟩ := exists_contracted_simplex hS hkS
      obtain ⟨lamT, hlamT_pos, hcontrT⟩ := exists_contracted_simplex hT hkT
      have hmin_pos : 0 < min lamS lamT := lt_min hlamS_pos hlamT_pos
      let lam : ℝ := min lamS lamT / 2
      have hlam_pos : 0 < lam := half_pos hmin_pos
      have hlam_lt_S : lam < lamS := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
      have hlam_lt_T : lam < lamT := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
      obtain ⟨SMinus, eS, hSMinus, heS⟩ := hcontrS hlam_pos hlam_lt_S
      obtain ⟨TMinus, eT, hTMinus, heT⟩ := hcontrT hlam_pos hlam_lt_T
      obtain ⟨_, Y, hY_fin, hY_arrow⟩ :=
        exists_finite_canonicalArrow_of_isNondegenerateSimplex hSMinus hTMinus
      have hY_ne : Y.Nonempty :=
        nonempty_of_canonicalArrow hSMinus.nonempty hTMinus.nonempty hY_arrow
      exact exists_simplex_canonicalArrow_lift hlam_pos hY_fin hY_ne eS heS eT heT hY_arrow

/-- Symmetric specialization of `exists_simplex_canonicalArrow_of_isNondegenerateSimplex`: every
nondegenerate simplex `T` admits a nondegenerate simplex witness `R ⊆ ℝ^N` satisfying
`CanonicalArrow R T T`. -/
theorem exists_simplex_canonicalArrow_self_of_isNondegenerateSimplex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} (hT : IsNondegenerateSimplex T) :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧ CanonicalArrow R T T :=
  exists_simplex_canonicalArrow_of_isNondegenerateSimplex hT hT

/-- `Affine.Simplex` specialization of
`exists_simplex_canonicalArrow_of_isNondegenerateSimplex`. -/
theorem exists_simplex_canonicalArrow_range_simplex_pair
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {m₁ m₂ : ℕ} (s₁ : Affine.Simplex ℝ E₁ m₁) (s₂ : Affine.Simplex ℝ E₂ m₂) :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧
        CanonicalArrow R (Set.range s₁.points) (Set.range s₂.points) :=
  exists_simplex_canonicalArrow_of_isNondegenerateSimplex
    (isNondegenerateSimplex_range_simplex s₁) (isNondegenerateSimplex_range_simplex s₂)

/-- `Affine.Simplex` specialization of
`exists_simplex_canonicalArrow_self_of_isNondegenerateSimplex`. -/
theorem exists_simplex_canonicalArrow_range_simplex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (s : Affine.Simplex ℝ E m) :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧
        CanonicalArrow R (Set.range s.points) (Set.range s.points) :=
  exists_simplex_canonicalArrow_self_of_isNondegenerateSimplex
    (isNondegenerateSimplex_range_simplex s)

end SimplexCanonicalWitnesses

/-! ### 4. Quantitative Witness Lower Bounds, Anisotropic 3D Simplices, and Sharpness -/

section BenchmarksAndSharpness

/-- Quantitative pigeonhole lower bound for canonical Ramsey witnesses: if a finite configuration
`W` satisfies `CanonicalArrow W S T` for finite nonempty targets `S` and `T`, then
`(S.ncard - 1) * (T.ncard - 1) + 1 ≤ W.ncard`. -/
theorem mul_pred_add_one_le_ncard_of_canonicalArrow
    {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {W : Set E} {S : Set F} {T : Set G}
    (hW : W.Finite) (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    (hT_fin : T.Finite) (hT_ne : T.Nonempty)
    (harrow : CanonicalArrow W S T) :
    (S.ncard - 1) * (T.ncard - 1) + 1 ≤ W.ncard := by
  have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos hS_fin).mpr hS_ne
  have hT_pos : 1 ≤ T.ncard := (Set.ncard_pos hT_fin).mpr hT_ne
  have hW_ne : W.Nonempty := nonempty_of_canonicalArrow hS_ne hT_ne harrow
  have hW_pos : 1 ≤ W.ncard := (Set.ncard_pos hW).mpr hW_ne
  rcases eq_or_lt_of_le hS_pos with hS1 | hS_gt
  · rw [← hS1]; simp [hW_pos]
  · rcases eq_or_lt_of_le hT_pos with hT1 | hT_gt
    · rw [← hT1]; simp [hW_pos]
    · by_contra hlt
      push Not at hlt
      have hW_le : W.ncard ≤ (S.ncard - 1) * (T.ncard - 1) := by omega
      have : Finite W := hW.to_subtype
      let eW : W ≃ Fin W.ncard := Finite.equivFinOfCardEq (Set.ncard_def W).symm
      let p : ℕ := S.ncard - 1
      let q : ℕ := T.ncard - 1
      have hp_pos : 0 < p := by omega
      let χ : W → Fin q := fun w ↦
        ⟨(eW w).1 / p, Nat.div_lt_of_lt_mul (by have := (eW w).2; dsimp [p, q] at *; omega)⟩
      rcases harrow.elim_coloring χ with hmono | hrain
      · obtain ⟨c, S', hsub, hcong, hcol⟩ :=
          (hasMonoCopy_iff_exists_color_of_nonempty hS_ne).mp hmono
        have hS'_card : S'.ncard = S.ncard := hcong.ncard_eq.symm
        have : Finite S' := (hW.subset hsub).to_subtype
        let remMap : S' → Fin p := fun x ↦ ⟨(eW ⟨x.1, hsub x.2⟩).1 % p, Nat.mod_lt _ hp_pos⟩
        have hrem_inj : Function.Injective remMap := by
          intro x₁ x₂ hrem
          have hmod : (eW ⟨x₁.1, hsub x₁.2⟩).1 % p = (eW ⟨x₂.1, hsub x₂.2⟩).1 % p :=
            congrArg Fin.val hrem
          have hdiv₁ : (eW ⟨x₁.1, hsub x₁.2⟩).1 / p = c.1 :=
            congrArg Fin.val (hcol x₁.1 x₁.2)
          have hdiv₂ : (eW ⟨x₂.1, hsub x₂.2⟩).1 / p = c.1 :=
            congrArg Fin.val (hcol x₂.1 x₂.2)
          have hval : (eW ⟨x₁.1, hsub x₁.2⟩).1 = (eW ⟨x₂.1, hsub x₂.2⟩).1 := by
            rw [← Nat.div_add_mod (eW ⟨x₁.1, hsub x₁.2⟩).1 p,
              ← Nat.div_add_mod (eW ⟨x₂.1, hsub x₂.2⟩).1 p, hdiv₁, hdiv₂, hmod]
          have heW_eq := eW.injective (Fin.ext hval)
          exact Subtype.ext (congrArg (Subtype.val : W → E) heW_eq)
        have hcard_le : Nat.card S' ≤ Nat.card (Fin p) :=
          Nat.card_le_card_of_injective remMap hrem_inj
        rw [Nat.card_coe_set_eq S', hS'_card, Nat.card_fin] at hcard_le
        dsimp [p] at hcard_le
        omega
      · obtain ⟨T', hsub, hcong, hinj⟩ := hasRainbowCopy_iff.mp hrain
        have hT'_card : T'.ncard = T.ncard := hcong.ncard_eq.symm
        have : Finite T' := (hW.subset hsub).to_subtype
        let colMap : T' → Fin q := fun y ↦ χ ⟨y.1, hsub y.2⟩
        have hcol_inj : Function.Injective colMap := fun y₁ y₂ heq ↦
          Subtype.ext (hinj y₁.1 y₁.2 y₂.1 y₂.2 heq)
        have hcard_le : Nat.card T' ≤ Nat.card (Fin q) :=
          Nat.card_le_card_of_injective colMap hcol_inj
        rw [Nat.card_coe_set_eq T', hT'_card, Nat.card_fin] at hcard_le
        dsimp [q] at hcard_le
        omega

/-- Vertex tuple `(0, 0, 0), (1, 0, 0), (0, 2, 0), (0, 0, 3)` of an anisotropic non-regular
tetrahedron in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def anisotropicTetrahedronVert : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons 0
    (Fin.cons (EuclideanSpace.single 0 (1 : ℝ))
      (Fin.cons ((2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))
        (fun _ ↦ (3 : ℝ) • EuclideanSpace.single 2 (1 : ℝ))))

theorem anisotropicTetrahedronVert_def :
    anisotropicTetrahedronVert =
      Fin.cons 0
        (Fin.cons (EuclideanSpace.single 0 (1 : ℝ))
          (Fin.cons ((2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))
            (fun _ ↦ (3 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)))) := by rfl

@[simp, grind =]
theorem anisotropicTetrahedronVert_zero : anisotropicTetrahedronVert 0 = 0 := by rfl

@[simp, grind =]
theorem anisotropicTetrahedronVert_one :
    anisotropicTetrahedronVert 1 = EuclideanSpace.single 0 (1 : ℝ) := by rfl

@[simp, grind =]
theorem anisotropicTetrahedronVert_two :
    anisotropicTetrahedronVert 2 = (2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by rfl

@[simp, grind =]
theorem anisotropicTetrahedronVert_three :
    anisotropicTetrahedronVert 3 = (3 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by rfl

/-- The anisotropic non-regular 4-vertex tetrahedron in `ℝ^3` with vertices
`(0, 0, 0), (1, 0, 0), (0, 2, 0), (0, 0, 3)` and six pairwise distinct edge lengths
`1, 2, 3, √5, √10, √13`. -/
noncomputable def anisotropicTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range anisotropicTetrahedronVert

theorem anisotropicTetrahedron_def :
    anisotropicTetrahedron = Set.range anisotropicTetrahedronVert := by rfl

@[simp, grind =]
theorem mem_anisotropicTetrahedron_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ anisotropicTetrahedron ↔ ∃ i : Fin 4, anisotropicTetrahedronVert i = x := by
  rw [anisotropicTetrahedron_def, Set.mem_range]

/-- Affine independence of `anisotropicTetrahedronVert` in `ℝ^3`. -/
theorem affineIndependent_anisotropicTetrahedronVert :
    AffineIndependent ℝ anisotropicTetrahedronVert := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ anisotropicTetrahedronVert 0,
    Fintype.linearIndependent_iff]
  intro c hc
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have heval : ∀ k : Fin 3,
      ∑ x : {x : Fin 4 // x ≠ 0}, c x * (anisotropicTetrahedronVert x.1 k) = 0 := fun k ↦ by
    have hk : L (∑ x : {x : Fin 4 // x ≠ 0},
        c x • (anisotropicTetrahedronVert x.1 -ᵥ anisotropicTetrahedronVert 0)) k = 0 := by
      rw [hc, map_zero]; rfl
    rw [map_sum, Finset.sum_apply] at hk
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hk
    rw [map_smul]
    change _ = c x * (anisotropicTetrahedronVert x.1 k - 0)
    rw [sub_zero]
  let x₁ : {x : Fin 4 // x ≠ 0} := ⟨1, by decide⟩
  let x₂ : {x : Fin 4 // x ≠ 0} := ⟨2, by decide⟩
  let x₃ : {x : Fin 4 // x ≠ 0} := ⟨3, by decide⟩
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) = {x₁, x₂, x₃} := by decide
  have hc1 : c x₁ = 0 := by
    have h0 := heval 0
    rw [huniv] at h0
    simpa [x₁, x₂, x₃, EuclideanSpace.single] using h0
  have hc2 : c x₂ = 0 := by
    have h1 := heval 1
    rw [huniv] at h1
    simpa [x₁, x₂, x₃, EuclideanSpace.single] using h1
  have hc3 : c x₃ = 0 := by
    have h2 := heval 2
    rw [huniv] at h2
    simpa [x₁, x₂, x₃, EuclideanSpace.single] using h2
  intro x
  have hmem : x ∈ ({x₁, x₂, x₃} : Finset {x : Fin 4 // x ≠ 0}) := huniv ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact hc1
  · exact hc2
  · exact hc3

/-- `anisotropicTetrahedron` packaged as a Mathlib `3`-simplex in `ℝ^3`. -/
noncomputable def anisotropicTetrahedronSimplex :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨anisotropicTetrahedronVert, affineIndependent_anisotropicTetrahedronVert⟩

theorem anisotropicTetrahedronSimplex_def :
    anisotropicTetrahedronSimplex =
      ⟨anisotropicTetrahedronVert, affineIndependent_anisotropicTetrahedronVert⟩ := by rfl

@[simp, grind =]
theorem anisotropicTetrahedronSimplex_points :
    anisotropicTetrahedronSimplex.points = anisotropicTetrahedronVert := by rfl

/-- `anisotropicTetrahedron` is a nondegenerate simplex in `ℝ^3`. -/
theorem isNondegenerateSimplex_anisotropicTetrahedron :
    IsNondegenerateSimplex anisotropicTetrahedron :=
  isNondegenerateSimplex_range_of_affineIndependent affineIndependent_anisotropicTetrahedronVert

/-- `anisotropicTetrahedron` has exactly `4` vertices. -/
@[simp]
theorem ncard_anisotropicTetrahedron : anisotropicTetrahedron.ncard = 4 := by
  rw [anisotropicTetrahedron_def,
    Set.ncard_range_of_injective affineIndependent_anisotropicTetrahedronVert.injective,
    Nat.card_fin]

/-- Exact squared edge lengths `{1, 4, 9, 5, 10, 13}` of `anisotropicTetrahedron`, certifying that
all six edges have pairwise distinct lengths. -/
theorem anisotropicTetrahedronVert_sq_dists :
    ‖anisotropicTetrahedronVert 0 - anisotropicTetrahedronVert 1‖ ^ 2 = 1 ∧
    ‖anisotropicTetrahedronVert 0 - anisotropicTetrahedronVert 2‖ ^ 2 = 4 ∧
    ‖anisotropicTetrahedronVert 0 - anisotropicTetrahedronVert 3‖ ^ 2 = 9 ∧
    ‖anisotropicTetrahedronVert 1 - anisotropicTetrahedronVert 2‖ ^ 2 = 5 ∧
    ‖anisotropicTetrahedronVert 1 - anisotropicTetrahedronVert 3‖ ^ 2 = 10 ∧
    ‖anisotropicTetrahedronVert 2 - anisotropicTetrahedronVert 3‖ ^ 2 = 13 := by
  have evalSq : ∀ v w : EuclideanSpace ℝ (Fin 3),
      ‖v - w‖ ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 := fun v w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalSq]; simp [EuclideanSpace.single]
  · rw [evalSq]; simpa [EuclideanSpace.single] using (by norm_num : (2 : ℝ) ^ 2 = 4)
  · rw [evalSq]; simpa [EuclideanSpace.single] using (by norm_num : (3 : ℝ) ^ 2 = 9)
  · rw [evalSq]; simpa [EuclideanSpace.single] using (by norm_num : (1 : ℝ) + 2 ^ 2 = 5)
  · rw [evalSq]; simpa [EuclideanSpace.single] using (by norm_num : (1 : ℝ) + 3 ^ 2 = 10)
  · rw [evalSq]; simpa [EuclideanSpace.single] using (by norm_num : (2 : ℝ) ^ 2 + 3 ^ 2 = 13)

/-- Non-degenerate 3D instantiation of the main theorem: `anisotropicTetrahedron` admits a finite
canonical witness `W ⊆ ℝ^d` of size at least `10` satisfying
`CanonicalArrow W anisotropicTetrahedron anisotropicTetrahedron`. -/
theorem exists_finite_canonicalArrow_anisotropicTetrahedron :
    ∃ (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d))),
      W.Finite ∧ 10 ≤ W.ncard ∧
        CanonicalArrow W anisotropicTetrahedron anisotropicTetrahedron := by
  obtain ⟨d, W, hW_fin, hW_arrow⟩ :=
    exists_finite_canonicalArrow_self_of_isNondegenerateSimplex
      isNondegenerateSimplex_anisotropicTetrahedron
  have hcard := mul_pred_add_one_le_ncard_of_canonicalArrow hW_fin
    isNondegenerateSimplex_anisotropicTetrahedron.finite
    isNondegenerateSimplex_anisotropicTetrahedron.nonempty
    isNondegenerateSimplex_anisotropicTetrahedron.finite
    isNondegenerateSimplex_anisotropicTetrahedron.nonempty hW_arrow
  rw [ncard_anisotropicTetrahedron] at hcard
  exact ⟨d, W, hW_fin, by omega, hW_arrow⟩

/-- `anisotropicTetrahedron` has the canonical Ramsey property. -/
theorem isCanonicallyRamsey_anisotropicTetrahedron :
    IsCanonicallyRamsey anisotropicTetrahedron :=
  isCanonicallyRamsey_of_isNondegenerateSimplex isNondegenerateSimplex_anisotropicTetrahedron

/-- Uniform ambient Gallai–Ramsey dimension threshold for `anisotropicTetrahedron`. -/
theorem exists_euclideanGallaiRamsey_anisotropicTetrahedron :
    ∃ n₀ : ℕ, ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, n₀ ≤ n →
      EuclideanGallaiRamsey n r anisotropicTetrahedron anisotropicTetrahedron :=
  exists_euclideanGallaiRamsey_of_isNondegenerateSimplex
    isNondegenerateSimplex_anisotropicTetrahedron

/-- `anisotropicTetrahedron` admits a nondegenerate simplex witness `R ⊆ ℝ^N` of size at least `10`
satisfying `CanonicalArrow R anisotropicTetrahedron anisotropicTetrahedron`. -/
theorem exists_simplex_canonicalArrow_anisotropicTetrahedron :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧ 10 ≤ R.ncard ∧
        CanonicalArrow R anisotropicTetrahedron anisotropicTetrahedron := by
  obtain ⟨N, R, hR, hR_arrow⟩ :=
    exists_simplex_canonicalArrow_self_of_isNondegenerateSimplex
      isNondegenerateSimplex_anisotropicTetrahedron
  have hcard := mul_pred_add_one_le_ncard_of_canonicalArrow hR.finite
    isNondegenerateSimplex_anisotropicTetrahedron.finite
    isNondegenerateSimplex_anisotropicTetrahedron.nonempty
    isNondegenerateSimplex_anisotropicTetrahedron.finite
    isNondegenerateSimplex_anisotropicTetrahedron.nonempty hR_arrow
  rw [ncard_anisotropicTetrahedron] at hcard
  exact ⟨N, R, hR, by omega, hR_arrow⟩

/-- Vertex tuple `(0, 0), (3, 0), (0, 4)` of the scalene `(3, 4, 5)` right triangle in `ℝ^2`. -/
noncomputable def rightTriangle345Vert : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Fin.cons 0
    (Fin.cons ((3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
      (fun _ ↦ (4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)))

theorem rightTriangle345Vert_def :
    rightTriangle345Vert =
      Fin.cons 0
        (Fin.cons ((3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
          (fun _ ↦ (4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))) := by rfl

@[simp, grind =]
theorem rightTriangle345Vert_zero : rightTriangle345Vert 0 = 0 := by rfl

@[simp, grind =]
theorem rightTriangle345Vert_one :
    rightTriangle345Vert 1 = (3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by rfl

@[simp, grind =]
theorem rightTriangle345Vert_two :
    rightTriangle345Vert 2 = (4 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- The scalene `(3, 4, 5)` right triangle in `ℝ^2`. -/
noncomputable def rightTriangle345 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range rightTriangle345Vert

theorem rightTriangle345_def : rightTriangle345 = Set.range rightTriangle345Vert := by rfl

@[simp, grind =]
theorem mem_rightTriangle345_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightTriangle345 ↔ ∃ i : Fin 3, rightTriangle345Vert i = x := by
  rw [rightTriangle345_def, Set.mem_range]

/-- Affine independence of `rightTriangle345Vert` in `ℝ^2`. -/
theorem affineIndependent_rightTriangle345Vert :
    AffineIndependent ℝ rightTriangle345Vert := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ rightTriangle345Vert 0,
    Fintype.linearIndependent_iff]
  intro c hc
  let L := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
  have heval : ∀ k : Fin 2,
      ∑ x : {x : Fin 3 // x ≠ 0}, c x * (rightTriangle345Vert x.1 k) = 0 := fun k ↦ by
    have hk : L (∑ x : {x : Fin 3 // x ≠ 0},
        c x • (rightTriangle345Vert x.1 -ᵥ rightTriangle345Vert 0)) k = 0 := by
      rw [hc, map_zero]; rfl
    rw [map_sum, Finset.sum_apply] at hk
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hk
    rw [map_smul]
    change _ = c x * (rightTriangle345Vert x.1 k - 0)
    rw [sub_zero]
  let x₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let x₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {x₁, x₂} := by decide
  have hc1 : c x₁ = 0 := by
    have h0 := heval 0
    rw [huniv] at h0
    simpa [x₁, x₂, EuclideanSpace.single] using h0
  have hc2 : c x₂ = 0 := by
    have h1 := heval 1
    rw [huniv] at h1
    simpa [x₁, x₂, EuclideanSpace.single] using h1
  intro x
  have hmem : x ∈ ({x₁, x₂} : Finset {x : Fin 3 // x ≠ 0}) := huniv ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hc1
  · exact hc2

/-- `rightTriangle345` is a nondegenerate simplex in `ℝ^2`. -/
theorem isNondegenerateSimplex_rightTriangle345 : IsNondegenerateSimplex rightTriangle345 :=
  isNondegenerateSimplex_range_of_affineIndependent affineIndependent_rightTriangle345Vert

/-- `rightTriangle345` has `3` vertices. -/
@[simp]
theorem ncard_rightTriangle345 : rightTriangle345.ncard = 3 := by
  rw [rightTriangle345_def,
    Set.ncard_range_of_injective affineIndependent_rightTriangle345Vert.injective,
    Nat.card_fin]

/-- Asymmetric mixed-dimension instantiation: there exists a nondegenerate simplex `R ⊆ ℝ^N` of size
at least `7` satisfying `CanonicalArrow R rightTriangle345 anisotropicTetrahedron`. -/
theorem exists_simplex_canonicalArrow_rightTriangle345_anisotropicTetrahedron :
    ∃ (N : ℕ) (R : Set (EuclideanSpace ℝ (Fin N))),
      IsNondegenerateSimplex R ∧ 7 ≤ R.ncard ∧
        CanonicalArrow R rightTriangle345 anisotropicTetrahedron := by
  obtain ⟨N, R, hR, hR_arrow⟩ :=
    exists_simplex_canonicalArrow_of_isNondegenerateSimplex
      isNondegenerateSimplex_rightTriangle345 isNondegenerateSimplex_anisotropicTetrahedron
  have hcard := mul_pred_add_one_le_ncard_of_canonicalArrow hR.finite
    isNondegenerateSimplex_rightTriangle345.finite
    isNondegenerateSimplex_rightTriangle345.nonempty
    isNondegenerateSimplex_anisotropicTetrahedron.finite
    isNondegenerateSimplex_anisotropicTetrahedron.nonempty hR_arrow
  rw [ncard_rightTriangle345, ncard_anisotropicTetrahedron] at hcard
  exact ⟨N, R, hR, by omega, hR_arrow⟩

/-- Sharpness of affine independence: the equally spaced 3-point collinear configuration
`Set.collinearThree n` in `ℝ^{n + 1}` is not a nondegenerate simplex. -/
theorem not_isNondegenerateSimplex_collinearThree (n : ℕ) :
    ¬ IsNondegenerateSimplex (Set.collinearThree n) :=
  fun h ↦ Set.not_isSpherical_collinearThree n h.isSpherical

/-- Sharpness of finiteness in `IsCanonicallyRamsey`: no infinite subset of a pseudometric space has
the canonical Ramsey property. -/
theorem not_isCanonicallyRamsey_of_infinite {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : S.Infinite) : ¬ IsCanonicallyRamsey S :=
  fun h ↦ hS (isCanonicallyRamsey_iff.mp h).1

/-- Sharpness of the small-parameter threshold in simplex contraction: if two distinct vertices of
`A` have distance strictly less than `lam`, no configuration `AMinus` in any normed group can
decrease all squared edge lengths by `lam ^ 2`. -/
theorem not_exists_contracted_of_dist_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {A : Set E} {x y : A} (hxy : x ≠ y) {lam : ℝ} (hgt : ‖(x : E) - (y : E)‖ < lam) :
    ¬ ∃ (AMinus : Set F) (e : A ≃ AMinus),
        ∀ u v : A, u ≠ v →
          ‖(e u : F) - (e v : F)‖ ^ 2 = ‖(u : E) - (v : E)‖ ^ 2 - lam ^ 2 := by
  rintro ⟨AMinus, e, hdist⟩
  have heq := hdist x y hxy
  have hnn : 0 ≤ ‖(e x : F) - (e y : F)‖ ^ 2 := sq_nonneg _
  have hlt_sq : ‖(x : E) - (y : E)‖ ^ 2 < lam ^ 2 := by
    have hlam_pos : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hgt
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hlam_pos])
  linarith

end BenchmarksAndSharpness

end Papers.arxiv_2607_11782
