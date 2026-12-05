module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcavePillars
public import Papers.arxiv_2602_14847.Defs

import PaperLib.Geometry.Convex.Homothetic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine Banach–Mazur Distance, Attainment, and Distance Ellipsoids

Theory of `ConvexBody.banachMazurDist` for convex bodies in finite-dimensional real normed and
inner product spaces: image/projection helpers, symmetry and invariance, finite-dimensional
attainment, equivalence with `IsAffinelyOptimal`, and distance ellipsoid pairs.

## Main declarations

- `isConvexBody_image_linearEquiv`, `isConvexBody_image_linearMap_of_surjective`,
  `isConvexBody_image_linearProj`
- `banachMazurDist_le_of_subset`, `le_banachMazurDist_iff`, `banachMazurDist_lt_iff`,
  `banachMazurDist_comm`, `banachMazurDist_vadd_left`, `banachMazurDist_vadd_right`,
  `banachMazurDist_congr_linearEquiv`, `banachMazurDist_map_continuousLinearEquiv_left`,
  `banachMazurDist_map_continuousLinearEquiv_right`, `banachMazurDist_map_linearEquiv_left`,
  `banachMazurDist_map_linearEquiv_right`, `banachMazurDist_congr_affineEquiv_left`,
  `banachMazurDist_congr_affineEquiv_right`, `le_of_vadd_smul_subset_vadd_smul`,
  `banachMazurDist_le_div_of_chain_of_le`, `banachMazurDist_le_div_of_chain`,
  `banachMazurDist_lt_top`, `banachMazurDist_ne_top`, `one_le_banachMazurDist_toReal`,
  `ofReal_banachMazurDist_toReal`
- `exists_banachMazurDist_eq`, `exists_affineEquiv_banachMazurDist_ball_inner`,
  `exists_affineEquiv_banachMazurDist_ball_outer`
- `banachMazurDist_eq_div_iff_isAffinelyOptimal`, `isAffinelyOptimal_ball_iff_inv_chain`,
  `isAffinelyOptimal_vadd_smul_iff`, `isAffinelyOptimal_ball_inv_chain_iff`,
  `isAffinelyOptimal_ball_inv_iff`
- `IsPairOfDistanceEllipsoids`, `isPairOfDistanceEllipsoids_def`,
  `isPairOfDistanceEllipsoids_iff`, `IsPairOfDistanceEllipsoids.isEllipsoid_left`,
  `IsPairOfDistanceEllipsoids.isEllipsoid_right`, `IsPairOfDistanceEllipsoids.subset_left`,
  `IsPairOfDistanceEllipsoids.subset_right`,
  `isPairOfDistanceEllipsoids_image_affineEquiv_iff`, `isPairOfDistanceEllipsoids_closedBall_iff`,
  `isPairOfDistanceEllipsoids_vadd_closedBall_iff`, `exists_isPairOfDistanceEllipsoids`

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`.
- Affine Banach–Mazur distance (`eq:def_dBM`, L147–150): `banachMazurDist_comm`,
  `banachMazurDist_le_div_of_chain`, `exists_banachMazurDist_eq`.
- Affine optimality & distance (L289, L1848–1854): `banachMazurDist_eq_div_iff_isAffinelyOptimal`,
  `isAffinelyOptimal_ball_inv_iff`.
- Distance ellipsoids (L2122–2124) & convex body projection (L2248–2277):
  `IsPairOfDistanceEllipsoids`, `isConvexBody_image_linearProj`.
-/

public section

namespace Papers.arxiv_2602_14847

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise

/-! ### Private Set Helpers -/

private lemma vadd_smul_set_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) (lam : ℝ) (S : Set E) : lam • (x +ᵥ S) = (lam • x) +ᵥ (lam • S) := by
  ext z; simp only [mem_smul_set, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨lam • w, ⟨w, hw, rfl⟩, (smul_add lam x w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨x + w, ⟨w, hw, rfl⟩, smul_add lam x w⟩

private lemma linearEquiv_image_vadd {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E ≃ₗ[ℝ] F) (v : E) (S : Set E) :
    (T : E → F) '' (v +ᵥ S) = T v +ᵥ ((T : E → F) '' S) := by
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, (map_add T v x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨v + x, ⟨x, hx, rfl⟩, map_add T v x⟩

private lemma linearEquiv_image_smul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E ≃ₗ[ℝ] F) (r : ℝ) (S : Set E) :
    (T : E → F) '' (r • S) = r • ((T : E → F) '' S) := by
  ext y; simp only [mem_image, mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, (map_smul T r x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, map_smul T r x⟩

private lemma nonempty_interior_vadd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : (interior S).Nonempty) (v : E) {r : ℝ} (hr : r ≠ 0) :
    (interior (v +ᵥ (r • S))).Nonempty := by
  obtain ⟨x, hx⟩ := hS; refine ⟨v +ᵥ (r • x), ?_⟩
  rw [interior_vadd, interior_smul₀ hr]; exact ⟨r • x, Set.smul_mem_smul_set hx, rfl⟩

private lemma closedBall_eq_vadd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) :
    closedBall c r = c +ᵥ (r • closedBall (0 : E) 1) := by
  ext x; simp only [mem_closedBall, dist_eq_norm, mem_vadd_set, mem_smul_set, vadd_eq_add, sub_zero]
  constructor
  · intro hx
    refine ⟨x - c, ⟨r⁻¹ • (x - c), ?_, smul_inv_smul₀ hr.ne' _⟩, add_sub_cancel c x⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_one₀ hr]; exact hx
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hy

private lemma affineEquiv_image_eq_vadd_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (S : Set E) : (e : E → E) '' S = e 0 +ᵥ ((e.linear : E → E) '' S) := by
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  have he (x : E) : e x = e 0 + e.linear x := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨e.linear x, ⟨x, hx, rfl⟩, (he x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, he x⟩

/-! ### 1. Convex Body Projection and Affine Image Helpers -/

section ConvexBodyImages

/-- The image of a full-dimensional convex body under a linear equivalence is a convex body. -/
theorem isConvexBody_image_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃ₗ[ℝ] F) {K : Set E}
    (hK : Convex.IsConvexBody K) : Convex.IsConvexBody (T '' K) :=
  hK.image_affineEquiv T.toAffineEquiv

/-- The image of a full-dimensional convex body under a surjective linear map between
finite-dimensional real normed spaces is a full-dimensional convex body. -/
theorem isConvexBody_image_linearMap_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π)
    {K : Set E} (hK : Convex.IsConvexBody K) : Convex.IsConvexBody (π '' K) := by
  have : FiniteDimensional ℝ F := Module.Finite.of_surjective π hπ
  obtain ⟨x, hx⟩ := hK.nonempty_interior
  refine ⟨hK.convex.linear_image π, hK.isCompact.image π.continuous_of_finiteDimensional, π x, ?_⟩
  exact interior_maximal (Set.image_mono interior_subset)
    ((LinearMap.isOpenMap_of_finiteDimensional π hπ) _ isOpen_interior) ⟨x, hx, rfl⟩

/-- The image of a full-dimensional convex body under a surjective linear projection onto a
submodule `U` is a full-dimensional convex body in `U`. -/
theorem isConvexBody_image_linearProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Submodule ℝ E} (π : E →ₗ[ℝ] U)
    (hπ : Function.Surjective π) {K : Set E} (hK : Convex.IsConvexBody K) :
    Convex.IsConvexBody (π '' K) :=
  isConvexBody_image_linearMap_of_surjective π hπ hK

end ConvexBodyImages

/-! ### 2. Banach–Mazur Symmetry, Invariance, and Upper Bounds -/

section BanachMazurGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any witness `(lam, T, x, y)` for `x +ᵥ T '' K ⊆ y +ᵥ L ⊆ lam • (x +ᵥ T '' K)` bounds
`ConvexBody.banachMazurDist K L`. -/
theorem banachMazurDist_le_of_subset {K L : ConvexBody E} {lam : ℝ} (hlam : 1 ≤ lam)
    (T : E ≃ₗ[ℝ] E) (x y : E) (h₁ : x +ᵥ ((T : E → E) '' (K : Set E)) ⊆ y +ᵥ (L : Set E))
    (h₂ : y +ᵥ (L : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K : Set E)))) :
    ConvexBody.banachMazurDist K L ≤ ENNReal.ofReal lam := by
  rw [ConvexBody.banachMazurDist_def]
  exact iInf_le_of_le lam (iInf_le_of_le hlam (iInf_le_of_le T (iInf_le_of_le x
    (iInf_le_of_le y (iInf_le_of_le h₁ (iInf_le_of_le h₂ le_rfl))))))

/-- Universal lower-bound characterization of `ConvexBody.banachMazurDist K L`. -/
theorem le_banachMazurDist_iff {K L : ConvexBody E} {a : ℝ≥0∞} :
    a ≤ ConvexBody.banachMazurDist K L ↔
      ∀ (lam : ℝ), 1 ≤ lam → ∀ (T : E ≃ₗ[ℝ] E) (x y : E),
        x +ᵥ ((T : E → E) '' (K : Set E)) ⊆ y +ᵥ (L : Set E) →
        y +ᵥ (L : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K : Set E))) →
        a ≤ ENNReal.ofReal lam := by
  rw [ConvexBody.banachMazurDist_def]; simp only [le_iInf_iff]

/-- Strict upper-bound characterization of `ConvexBody.banachMazurDist K L`. -/
theorem banachMazurDist_lt_iff {K L : ConvexBody E} {a : ℝ≥0∞} :
    ConvexBody.banachMazurDist K L < a ↔
      ∃ (lam : ℝ), 1 ≤ lam ∧ ∃ (T : E ≃ₗ[ℝ] E) (x y : E),
        x +ᵥ ((T : E → E) '' (K : Set E)) ⊆ y +ᵥ (L : Set E) ∧
        y +ᵥ (L : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K : Set E))) ∧
        ENNReal.ofReal lam < a := by
  rw [ConvexBody.banachMazurDist_def]; simp only [iInf_lt_iff, exists_prop]

private theorem banachMazurDist_comm_le (K L : ConvexBody E) :
    ConvexBody.banachMazurDist L K ≤ ConvexBody.banachMazurDist K L := by
  rw [le_banachMazurDist_iff]
  intro lam hlam T x y h₁ h₂
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
  let T' : E ≃ₗ[ℝ] E :=
    T.symm.trans (LinearEquiv.smulOfNeZero ℝ E lam⁻¹ (inv_ne_zero hlam_pos.ne'))
  have hT' (w : E) : T' w = lam⁻¹ • T.symm w := rfl
  refine banachMazurDist_le_of_subset hlam T' (T.symm (lam⁻¹ • y)) (T.symm x) ?_ ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, hEq⟩ := h₂ ⟨w, hw, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hinv : lam⁻¹ • (y + w) = x + T k := by
      have hEq' : lam • (x + T k) = y + w := by simpa [vadd_eq_add] using hEq
      rw [← hEq', smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
    dsimp only; rw [vadd_eq_add, vadd_eq_add, hT', ← map_smul, ← map_add, ← smul_add, hinv,
      map_add, T.symm_apply_apply]
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨w, hw, hEq⟩ := h₁ ⟨T k, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨T.symm (lam⁻¹ • y) +ᵥ T' w, ⟨T' w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    have hEq' : y + w = x + T k := by simpa [vadd_eq_add] using hEq
    dsimp only; rw [vadd_eq_add, vadd_eq_add, hT', ← map_smul, ← map_add, ← smul_add, map_smul,
      smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, hEq', map_add, T.symm_apply_apply]

/-- Symmetry of the affine Banach–Mazur distance: `banachMazurDist K L = banachMazurDist L K`. -/
theorem banachMazurDist_comm (K L : ConvexBody E) :
    ConvexBody.banachMazurDist K L = ConvexBody.banachMazurDist L K :=
  le_antisymm (banachMazurDist_comm_le L K) (banachMazurDist_comm_le K L)

/-- Translation invariance of `ConvexBody.banachMazurDist` in the first argument. -/
theorem banachMazurDist_vadd_left (v : E) (K L : ConvexBody E) :
    ConvexBody.banachMazurDist (v +ᵥ K) L = ConvexBody.banachMazurDist K L := by
  have hle (u : E) (A B : ConvexBody E) :
      ConvexBody.banachMazurDist A B ≤ ConvexBody.banachMazurDist (u +ᵥ A) B := by
    rw [le_banachMazurDist_iff]
    intro lam hlam T x y h₁ h₂
    have hT : (T : E → E) '' ((u +ᵥ A : ConvexBody E) : Set E) =
        T u +ᵥ ((T : E → E) '' (A : Set E)) := by
      rw [ConvexBody.coe_vadd, linearEquiv_image_vadd]
    rw [hT, vadd_vadd] at h₁ h₂
    exact banachMazurDist_le_of_subset hlam T (x + T u) y h₁ h₂
  exact le_antisymm (by simpa [vadd_vadd] using hle (-v) (v +ᵥ K) L) (hle v K L)

/-- Translation invariance of `ConvexBody.banachMazurDist` in the second argument. -/
theorem banachMazurDist_vadd_right (v : E) (K L : ConvexBody E) :
    ConvexBody.banachMazurDist K (v +ᵥ L) = ConvexBody.banachMazurDist K L := by
  rw [banachMazurDist_comm, banachMazurDist_vadd_left, banachMazurDist_comm]

private lemma banachMazurDist_congr_linearEquiv_le {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (Ψ : A ≃ₗ[ℝ] B)
    (P Q : ConvexBody A) (P' Q' : ConvexBody B)
    (hP : (P' : Set B) = (Ψ : A → B) '' (P : Set A))
    (hQ : (Q' : Set B) = (Ψ : A → B) '' (Q : Set A)) :
    ConvexBody.banachMazurDist P' Q' ≤ ConvexBody.banachMazurDist P Q := by
  rw [le_banachMazurDist_iff]
  intro lam hlam T x y h₁ h₂
  let T' : B ≃ₗ[ℝ] B := Ψ.symm.trans (T.trans Ψ)
  have hT' : (T' : B → B) '' (P' : Set B) = (Ψ : A → B) '' ((T : A → A) '' (P : Set A)) := by
    rw [hP, ← Set.image_comp, ← Set.image_comp]; congr 1; ext z; simp [T']
  refine banachMazurDist_le_of_subset hlam T' (Ψ x) (Ψ y) ?_ ?_
  · rw [hT', hQ]; intro a ha
    rw [mem_vadd_set] at ha; obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨c, hc, rfl⟩ := hb; obtain ⟨z, hz, rfl⟩ := hc
    obtain ⟨w, hw, hEq⟩ := h₁ ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
    have hEq' : y + w = x + T z := by simpa [vadd_eq_add] using hEq
    refine ⟨Ψ w, ⟨w, hw, rfl⟩, ?_⟩
    dsimp only; rw [vadd_eq_add, vadd_eq_add, ← map_add Ψ, hEq', map_add Ψ]
  · rw [hT', hQ]; intro a ha
    rw [mem_vadd_set] at ha; obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    have hm := h₂ ⟨w, hw, rfl⟩; rw [vadd_smul_set_eq] at hm
    obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hEq⟩ := hm
    have hEq' : lam • (x + T z) = y + w := by simpa [vadd_eq_add] using hEq
    refine ⟨Ψ x +ᵥ Ψ (T z), ⟨Ψ (T z), ⟨T z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    dsimp only; rw [vadd_eq_add, vadd_eq_add, ← map_add Ψ, ← map_smul Ψ, hEq', map_add Ψ]

/-- Transfer of `ConvexBody.banachMazurDist` across a linear equivalence `Φ : E ≃ₗ[ℝ] F`. -/
theorem banachMazurDist_congr_linearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃ₗ[ℝ] F) {K L : ConvexBody E} {K' L' : ConvexBody F}
    (hK : (K' : Set F) = (Φ : E → F) '' (K : Set E))
    (hL : (L' : Set F) = (Φ : E → F) '' (L : Set E)) :
    ConvexBody.banachMazurDist K' L' = ConvexBody.banachMazurDist K L :=
  le_antisymm (banachMazurDist_congr_linearEquiv_le Φ K L K' L' hK hL)
    (banachMazurDist_congr_linearEquiv_le Φ.symm K' L' K L
      (by rw [hK, ← Set.image_comp]; ext z; simp)
      (by rw [hL, ← Set.image_comp]; ext z; simp))

/-- Invariance of `banachMazurDist` under continuous linear equivalences on the left. -/
theorem banachMazurDist_map_continuousLinearEquiv_left (T : E ≃L[ℝ] E) (K L : ConvexBody E) :
    ConvexBody.banachMazurDist (K.map (T : E →L[ℝ] E)) L = ConvexBody.banachMazurDist K L := by
  have hle (S : E ≃L[ℝ] E) (A B : ConvexBody E) :
      ConvexBody.banachMazurDist (A.map (S : E →L[ℝ] E)) B ≤ ConvexBody.banachMazurDist A B := by
    rw [le_banachMazurDist_iff]
    intro lam hlam U x y h₁ h₂
    let U' : E ≃ₗ[ℝ] E := S.toLinearEquiv.symm.trans U
    have hU' : (U' : E → E) '' ((A.map (S : E →L[ℝ] E) : ConvexBody E) : Set E) =
        (U : E → E) '' (A : Set E) := by
      rw [ConvexBody.coe_map, ← Set.image_comp]; congr 1; ext z; simp [U']
    rw [← hU'] at h₁ h₂; exact banachMazurDist_le_of_subset hlam U' x y h₁ h₂
  refine le_antisymm (hle T K L) ?_
  have hcomp : K = (K.map (T : E →L[ℝ] E)).map (T.symm : E →L[ℝ] E) := by
    apply ConvexBody.ext; rw [ConvexBody.coe_map, ConvexBody.coe_map, ← Set.image_comp]
    ext z; simp
  conv_lhs => rw [hcomp]
  exact hle T.symm (K.map (T : E →L[ℝ] E)) L

/-- Invariance of `banachMazurDist` under continuous linear equivalences on the right. -/
theorem banachMazurDist_map_continuousLinearEquiv_right (T : E ≃L[ℝ] E) (K L : ConvexBody E) :
    ConvexBody.banachMazurDist K (L.map (T : E →L[ℝ] E)) = ConvexBody.banachMazurDist K L := by
  rw [banachMazurDist_comm, banachMazurDist_map_continuousLinearEquiv_left, banachMazurDist_comm]

private lemma exists_ball_subset_and_subset_ball (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ closedBall (0 : E) a ⊆ (K : Set E) ∧
      ∀ x ∈ (K : Set E), ‖x‖ ≤ A := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨A, hA, hbd⟩ := K.isBounded.exists_pos_norm_le
  exact ⟨r / 2, A, half_pos hr, hA, (closedBall_subset_ball (half_lt_self hr)).trans hball, hbd⟩

end BanachMazurGeneral

section BanachMazurFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invariance of `banachMazurDist` under finite-dimensional linear equivalences on the left. -/
theorem banachMazurDist_map_linearEquiv_left (T : E ≃ₗ[ℝ] E) (K L : ConvexBody E) :
    ConvexBody.banachMazurDist (K.map (T.toContinuousLinearEquiv : E →L[ℝ] E)) L =
      ConvexBody.banachMazurDist K L :=
  banachMazurDist_map_continuousLinearEquiv_left T.toContinuousLinearEquiv K L

/-- Invariance of `banachMazurDist` under finite-dimensional linear equivalences on the right. -/
theorem banachMazurDist_map_linearEquiv_right (T : E ≃ₗ[ℝ] E) (K L : ConvexBody E) :
    ConvexBody.banachMazurDist K (L.map (T.toContinuousLinearEquiv : E →L[ℝ] E)) =
      ConvexBody.banachMazurDist K L :=
  banachMazurDist_map_continuousLinearEquiv_right T.toContinuousLinearEquiv K L

/-- Affine equivalence invariance of `ConvexBody.banachMazurDist` in the first argument. -/
theorem banachMazurDist_congr_affineEquiv_left (e : E ≃ᵃ[ℝ] E) {K K' L : ConvexBody E}
    (hK : (K' : Set E) = (e : E → E) '' (K : Set E)) :
    ConvexBody.banachMazurDist K' L = ConvexBody.banachMazurDist K L := by
  have hEq : K' = e 0 +ᵥ K.map (e.linear.toContinuousLinearEquiv : E →L[ℝ] E) := by
    apply ConvexBody.ext; rw [hK, ConvexBody.coe_vadd, ConvexBody.coe_map]
    exact affineEquiv_image_eq_vadd_linear e (K : Set E)
  rw [hEq, banachMazurDist_vadd_left, banachMazurDist_map_linearEquiv_left]

/-- Affine equivalence invariance of `ConvexBody.banachMazurDist` in the second argument. -/
theorem banachMazurDist_congr_affineEquiv_right (e : E ≃ᵃ[ℝ] E) {K L L' : ConvexBody E}
    (hL : (L' : Set E) = (e : E → E) '' (L : Set E)) :
    ConvexBody.banachMazurDist K L' = ConvexBody.banachMazurDist K L := by
  rw [banachMazurDist_comm, banachMazurDist_congr_affineEquiv_left e hL, banachMazurDist_comm]

/-- Containment `c +ᵥ (r • L) ⊆ d +ᵥ (R • L)` for a convex body `L` with nonempty interior in a
nontrivial finite-dimensional space forces `r ≤ R`. -/
theorem le_of_vadd_smul_subset_vadd_smul [Nontrivial E] {L : ConvexBody E}
    (hL_int : (interior (L : Set E)).Nonempty) {c d : E} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hsub : c +ᵥ (r • (L : Set E)) ⊆ d +ᵥ (R • (L : Set E))) : r ≤ R := by
  borelize E; set μ : Measure E := Measure.addHaar
  have hmono : μ (c +ᵥ (r • (L : Set E))) ≤ μ (d +ᵥ (R • (L : Set E))) := measure_mono hsub
  rw [measure_vadd, measure_vadd, μ.addHaar_smul_of_nonneg hr,
    μ.addHaar_smul_of_nonneg hR] at hmono
  have hL_pos : μ (L : Set E) ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos μ hL_int) (measure_mono interior_subset)).ne'
  have hpow := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hR _)).mp
    ((ENNReal.mul_le_mul_iff_left hL_pos L.isCompact.measure_lt_top.ne).mp hmono)
  exact (pow_le_pow_iff_left₀ hr hR finrank_pos.ne').mp hpow

/-- Upper bound `banachMazurDist K L ≤ ENNReal.ofReal (R / r)` from
`c +ᵥ (r • L) ⊆ K ⊆ d +ᵥ (R • L)` when `0 < r ≤ R`. -/
theorem banachMazurDist_le_div_of_chain_of_le {K L : ConvexBody E}
    (hL_int : (interior (L : Set E)).Nonempty) {c d : E} {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hsub₁ : c +ᵥ (r • (L : Set E)) ⊆ (K : Set E))
    (hsub₂ : (K : Set E) ⊆ d +ᵥ (R • (L : Set E))) :
    ConvexBody.banachMazurDist K L ≤ ENNReal.ofReal (R / r) := by
  rw [banachMazurDist_comm]
  let T : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hr.ne'
  have hTL : (T : E → E) '' (L : Set E) = r • (L : Set E) := Set.image_smul
  rcases hrR.eq_or_lt with rfl | hlt
  · borelize E; set μ : Measure E := Measure.addHaar
    have hμ_le : μ (K : Set E) ≤ μ (c +ᵥ (r • (L : Set E))) := by
      calc μ (K : Set E) ≤ μ (d +ᵥ (r • (L : Set E))) := measure_mono hsub₂
        _ = μ (c +ᵥ (r • (L : Set E))) := by rw [measure_vadd, measure_vadd]
    have heq : c +ᵥ (r • (L : Set E)) = (K : Set E) :=
      Convex.eq_of_subset_of_measure_le ((L.isCompact.smul r).isClosed.vadd c) K.convex
        (nonempty_interior_vadd_smul hL_int c hr.ne') hsub₁ K.isCompact.measure_lt_top.ne hμ_le
    simpa [div_self hr.ne'] using banachMazurDist_le_of_subset le_rfl T c 0
      (by rw [hTL, zero_vadd, heq]) (by rw [hTL, zero_vadd, one_smul, heq])
  · let lam : ℝ := R / r
    have hlam : 1 < lam := (one_lt_div hr).mpr hlt
    let x : E := (lam - 1)⁻¹ • (d - c)
    let y : E := x - c
    have h1 : x +ᵥ ((T : E → E) '' (L : Set E)) ⊆ y +ᵥ (K : Set E) := by
      rw [hTL, show x = y + c by simp [y], ← vadd_vadd]; exact Set.vadd_set_mono hsub₁
    have h2 : y +ᵥ (K : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (L : Set E))) := by
      have hyd : y + d = lam • x := by
        calc y + d = x + (d - c) := by dsimp [y]; abel
          _ = x + (lam - 1) • x := by
            dsimp [x]; rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hlam.ne'), one_smul]
          _ = lam • x := by rw [sub_smul, one_smul]; abel
      have hlamR : lam • (r • (L : Set E)) = R • (L : Set E) := by
        rw [smul_smul, div_mul_cancel₀ R hr.ne']
      rw [hTL, vadd_smul_set_eq, hlamR, ← hyd, ← vadd_vadd]; exact Set.vadd_set_mono hsub₂
    exact banachMazurDist_le_of_subset hlam.le T x y h1 h2

/-- In a nontrivial finite-dimensional space, `c +ᵥ (r • L) ⊆ K ⊆ d +ᵥ (R • L)` (`0 < r, R`)
implies `banachMazurDist K L ≤ ENNReal.ofReal (R / r)`. -/
theorem banachMazurDist_le_div_of_chain [Nontrivial E] {K L : ConvexBody E}
    (hL_int : (interior (L : Set E)).Nonempty) {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub₁ : c +ᵥ (r • (L : Set E)) ⊆ (K : Set E))
    (hsub₂ : (K : Set E) ⊆ d +ᵥ (R • (L : Set E))) :
    ConvexBody.banachMazurDist K L ≤ ENNReal.ofReal (R / r) :=
  banachMazurDist_le_div_of_chain_of_le hL_int hr
    (le_of_vadd_smul_subset_vadd_smul hL_int hr.le hR.le (hsub₁.trans hsub₂)) hsub₁ hsub₂

/-- The affine Banach–Mazur distance between convex bodies with nonempty interior is finite. -/
theorem banachMazurDist_lt_top (K L : ConvexBody E)
    (hK_int : (interior (K : Set E)).Nonempty) (hL_int : (interior (L : Set E)).Nonempty) :
    ConvexBody.banachMazurDist K L < ⊤ := by
  obtain ⟨p, hp⟩ := hK_int
  obtain ⟨q, hq⟩ := hL_int
  let K₀ : ConvexBody E := (-p) +ᵥ K
  let L₀ : ConvexBody E := (-q) +ᵥ L
  have hK₀ : (0 : E) ∈ interior (K₀ : Set E) := by
    rw [ConvexBody.coe_vadd, interior_vadd]; exact ⟨p, hp, by simp⟩
  have hL₀ : (0 : E) ∈ interior (L₀ : Set E) := by
    rw [ConvexBody.coe_vadd, interior_vadd]; exact ⟨q, hq, by simp⟩
  obtain ⟨a₁, A₁, ha₁, hA₁, hK₀_in, hK₀_out⟩ := exists_ball_subset_and_subset_ball K₀ hK₀
  obtain ⟨a₂, A₂, ha₂, hA₂, hL₀_in, hL₀_out⟩ := exists_ball_subset_and_subset_ball L₀ hL₀
  let r : ℝ := a₁ / A₂
  let R : ℝ := max r (A₁ / a₂)
  have hr : 0 < r := div_pos ha₁ hA₂
  have hrR : r ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le hr hrR
  have hsub₁ : (0 : E) +ᵥ (r • (L₀ : Set E)) ⊆ (K₀ : Set E) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine hK₀_in ?_
    dsimp only; rw [zero_vadd, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (hL₀_out y hy) hr.le).trans_eq (div_mul_cancel₀ _ hA₂.ne')
  have hsub₂ : (K₀ : Set E) ⊆ (0 : E) +ᵥ (R • (L₀ : Set E)) := by
    intro x hx
    refine ⟨R • (R⁻¹ • x), ⟨R⁻¹ • x, hL₀_in ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      calc R⁻¹ * ‖x‖ ≤ R⁻¹ * A₁ := mul_le_mul_of_nonneg_left (hK₀_out x hx) (by positivity)
        _ ≤ (A₁ / a₂)⁻¹ * A₁ := by gcongr; exact le_max_right _ _
        _ = a₂ := by field_simp [hA₁.ne']
    · dsimp only; rw [zero_vadd, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
  rw [← banachMazurDist_vadd_left (-p) K L, ← banachMazurDist_vadd_right (-q) K₀ L]
  exact (banachMazurDist_le_div_of_chain_of_le ⟨0, hL₀⟩ hr hrR hsub₁ hsub₂).trans_lt
    ENNReal.ofReal_lt_top

/-- The affine Banach–Mazur distance between convex bodies with nonempty interior is not `⊤`. -/
theorem banachMazurDist_ne_top (K L : ConvexBody E)
    (hK_int : (interior (K : Set E)).Nonempty) (hL_int : (interior (L : Set E)).Nonempty) :
    ConvexBody.banachMazurDist K L ≠ ⊤ :=
  (banachMazurDist_lt_top K L hK_int hL_int).ne

/-- For convex bodies with nonempty interior in finite dimensions,
`1 ≤ (banachMazurDist K L).toReal`. -/
theorem one_le_banachMazurDist_toReal (K L : ConvexBody E)
    (hK_int : (interior (K : Set E)).Nonempty) (hL_int : (interior (L : Set E)).Nonempty) :
    1 ≤ (ConvexBody.banachMazurDist K L).toReal := by
  simpa using ENNReal.toReal_mono (banachMazurDist_ne_top K L hK_int hL_int)
    (ConvexBody.one_le_banachMazurDist K L)

/-- For convex bodies with nonempty interior in finite dimensions,
`ENNReal.ofReal (banachMazurDist K L).toReal = banachMazurDist K L`. -/
theorem ofReal_banachMazurDist_toReal (K L : ConvexBody E)
    (hK_int : (interior (K : Set E)).Nonempty) (hL_int : (interior (L : Set E)).Nonempty) :
    ENNReal.ofReal (ConvexBody.banachMazurDist K L).toReal = ConvexBody.banachMazurDist K L :=
  ENNReal.ofReal_toReal (banachMazurDist_ne_top K L hK_int hL_int)

end BanachMazurFiniteDim

/-! ### 3. Finite-Dimensional Attainment and Ball-Sandwich Corollaries -/

section Attainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma attainment_seq_bounds {K₀ L₀ : ConvexBody E} {a₁ A₁ a₂ A₂ d lam : ℝ}
    (ha₁ : 0 < a₁) (hA₁ : 0 < A₁) (ha₂ : 0 < a₂)
    (hK₀_in : closedBall (0 : E) a₁ ⊆ (K₀ : Set E)) (hK₀_out : ∀ x ∈ (K₀ : Set E), ‖x‖ ≤ A₁)
    (hL₀_in : closedBall (0 : E) a₂ ⊆ (L₀ : Set E)) (hL₀_out : ∀ y ∈ (L₀ : Set E), ‖y‖ ≤ A₂)
    (h0K : (0 : E) ∈ (K₀ : Set E)) (h0L : (0 : E) ∈ (L₀ : Set E))
    (hlam : 1 ≤ lam) (hlam_bd : lam ≤ d + 1) (T : E ≃ₗ[ℝ] E) (x y : E)
    (h₁ : x +ᵥ ((T : E → E) '' (K₀ : Set E)) ⊆ y +ᵥ (L₀ : Set E))
    (h₂ : y +ᵥ (L₀ : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K₀ : Set E)))) :
    ‖x - y‖ ≤ A₂ ∧ ‖T.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 2 * A₂ / a₁ ∧
    ‖lam • x - y‖ ≤ (d + 1) * (2 * A₂ / a₁) * A₁ ∧
    ∀ u : E, (a₂ / ((d + 1) * (2 * A₁))) * ‖u‖ ≤ ‖T u‖ := by
  have hA₂ : 0 ≤ A₂ := le_trans (norm_nonneg 0) (hL₀_out 0 h0L)
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
  have hd_pos : 0 < d + 1 := lt_of_lt_of_le hlam_pos hlam_bd
  have hp_mem : x - y ∈ (L₀ : Set E) := by
    have hm : x +ᵥ T 0 ∈ y +ᵥ (L₀ : Set E) := h₁ ⟨T 0, ⟨0, h0K, rfl⟩, rfl⟩
    rw [map_zero] at hm; obtain ⟨w, hw, hEq⟩ := hm
    have hw_eq : w = x - y := by simp only [vadd_eq_add, add_zero] at hEq; rw [← hEq]; abel
    exact hw_eq ▸ hw
  have hp_norm : ‖x - y‖ ≤ A₂ := hL₀_out (x - y) hp_mem
  let Tc : E →L[ℝ] E := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hTc_norm : ‖Tc‖ ≤ 2 * A₂ / a₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let w : E := (a₁ / ‖u‖) • u
      have hw : w ∈ (K₀ : Set E) := hK₀_in <| by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hu_pos.ne']
      obtain ⟨z, hz, hEq⟩ := h₁ ⟨T w, ⟨w, hw, rfl⟩, rfl⟩
      have hTw : ‖T w‖ ≤ 2 * A₂ := by
        have hEq' : y + z = x + T w := by simpa [vadd_eq_add] using hEq
        have hsub : T w = z - (x - y) := by calc T w = (x + T w) - x := by abel
          _ = (y + z) - x := by rw [← hEq']
          _ = z - (x - y) := by abel
        calc ‖T w‖ ≤ ‖z‖ + ‖x - y‖ := hsub ▸ norm_sub_le z (x - y)
          _ ≤ A₂ + A₂ := add_le_add (hL₀_out z hz) hp_norm
          _ = 2 * A₂ := by ring
      have hsc : ‖T w‖ = (a₁ / ‖u‖) * ‖Tc u‖ := by
        change ‖T ((a₁ / ‖u‖) • u)‖ = _
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
      calc ‖Tc u‖ = (‖u‖ / a₁) * ‖T w‖ := by rw [hsc]; field_simp [ha₁.ne', hu_pos.ne']
        _ ≤ (‖u‖ / a₁) * (2 * A₂) := mul_le_mul_of_nonneg_left hTw (by positivity)
        _ = (2 * A₂ / a₁) * ‖u‖ := by ring
  have hq_norm : ‖lam • x - y‖ ≤ (d + 1) * (2 * A₂ / a₁) * A₁ := by
    have hm := h₂ ⟨0, h0L, rfl⟩; rw [vadd_smul_set_eq] at hm
    obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hEq⟩ := hm
    have hq_eq : -(lam • x - y) = lam • Tc u := by
      have hEq' : y = lam • x + lam • T u := by simpa [vadd_eq_add] using hEq.symm
      change _ = lam • T u; rw [hEq']; abel
    rw [← norm_neg (lam • x - y), hq_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    calc lam * ‖Tc u‖ ≤ lam * (‖Tc‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (Tc.le_opNorm u) hlam_pos.le
      _ ≤ (d + 1) * ((2 * A₂ / a₁) * A₁) := by gcongr; exact hK₀_out u hu
      _ = (d + 1) * (2 * A₂ / a₁) * A₁ := by ring
  have hTc_low (u : E) : (a₂ / ((d + 1) * (2 * A₁))) * ‖u‖ ≤ ‖T u‖ := by
    have hTinv_bd (v : E) : ‖T.symm v‖ ≤ ((d + 1) * (2 * A₁) / a₂) * ‖v‖ := by
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let v₀ : E := (a₂ / ‖v‖) • v
        have hv₀ : v₀ ∈ (L₀ : Set E) := hL₀_in <| by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hv_pos.ne']
        have hv1 := h₂ ⟨v₀, hv₀, rfl⟩; have hv0 := h₂ ⟨0, h0L, rfl⟩
        rw [vadd_smul_set_eq] at hv1 hv0
        obtain ⟨_, ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩, h1⟩ := hv1
        obtain ⟨_, ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩, h0⟩ := hv0
        have hv₀_eq : v₀ = lam • T (w₁ - w₀) := by
          have h1' : lam • x + lam • T w₁ = y + v₀ := by simpa [vadd_eq_add] using h1
          have h0' : lam • x + lam • T w₀ = y := by simpa [vadd_eq_add] using h0
          rw [show v₀ = (y + v₀) - y by abel, ← h1', ← h0', map_sub, smul_sub]; abel
        have hbd : ‖T.symm v₀‖ ≤ (d + 1) * (2 * A₁) := by
          rw [hv₀_eq, map_smul, T.symm_apply_apply, norm_smul, Real.norm_of_nonneg hlam_pos.le]
          calc lam * ‖w₁ - w₀‖ ≤ (d + 1) * (‖w₁‖ + ‖w₀‖) := by gcongr; exact norm_sub_le w₁ w₀
            _ ≤ (d + 1) * (A₁ + A₁) := by
                gcongr
                · exact hK₀_out w₁ hw₁
                · exact hK₀_out w₀ hw₀
            _ = (d + 1) * (2 * A₁) := by ring
        have hsc : ‖T.symm v₀‖ = (a₂ / ‖v‖) * ‖T.symm v‖ := by
          dsimp [v₀]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ‖T.symm v‖ = (‖v‖ / a₂) * ‖T.symm v₀‖ := by
              rw [hsc]; field_simp [ha₂.ne', hv_pos.ne']
          _ ≤ (‖v‖ / a₂) * ((d + 1) * (2 * A₁)) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = ((d + 1) * (2 * A₁) / a₂) * ‖v‖ := by ring
    have hu_le := hTinv_bd (T u); rw [T.symm_apply_apply u] at hu_le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc a₂ * ‖u‖ ≤ a₂ * (((d + 1) * (2 * A₁) / a₂) * ‖T u‖) :=
          mul_le_mul_of_nonneg_left hu_le ha₂.le
      _ = ‖T u‖ * ((d + 1) * (2 * A₁)) := by field_simp [ha₂.ne']
  exact ⟨hp_norm, hTc_norm, hq_norm, hTc_low⟩

private lemma exists_subseq_limit_sandwich (K₀ L₀ : ConvexBody E)
    {d A₂ M₁ M₂ δ : ℝ} (hδ : 0 < δ) (_hA₂ : 0 ≤ A₂) (_hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (lam : ℕ → ℝ) (Tc : ℕ → (E →L[ℝ] E)) (x y : ℕ → E)
    (hlam_tend : Tendsto lam atTop (𝓝 d))
    (hp_bd : ∀ k, ‖x k - y k‖ ≤ A₂) (hT_bd : ∀ k, ‖Tc k‖ ≤ M₁)
    (hq_bd : ∀ k, ‖lam k • x k - y k‖ ≤ M₂) (hT_low : ∀ k u, δ * ‖u‖ ≤ ‖Tc k u‖)
    (h₁ : ∀ k, x k +ᵥ ((Tc k : E → E) '' (K₀ : Set E)) ⊆ y k +ᵥ (L₀ : Set E))
    (h₂ : ∀ k, y k +ᵥ (L₀ : Set E) ⊆ lam k • (x k +ᵥ ((Tc k : E → E) '' (K₀ : Set E)))) :
    ∃ (Teq : E ≃ₗ[ℝ] E) (plim qlim : E),
      plim +ᵥ ((Teq : E → E) '' (K₀ : Set E)) ⊆ (L₀ : Set E) ∧
      (L₀ : Set E) ⊆ qlim +ᵥ (d • ((Teq : E → E) '' (K₀ : Set E))) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have hS_compact : IsCompact (closedBall (0 : E →L[ℝ] E) M₁ ×ˢ
      closedBall (0 : E) A₂ ×ˢ closedBall (0 : E) M₂) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let seq : ℕ → (E →L[ℝ] E) × E × E := fun k ↦ (Tc k, x k - y k, lam k • x k - y k)
  obtain ⟨⟨Tlim, plim, qlim⟩, _, φ, hφ_mono, hφ_tend⟩ :=
    hS_compact.tendsto_subseq (x := seq) fun k ↦
      ⟨mem_closedBall_zero_iff.mpr (hT_bd k), mem_closedBall_zero_iff.mpr (hp_bd k),
        mem_closedBall_zero_iff.mpr (hq_bd k)⟩
  have hTc_tend : Tendsto (fun k ↦ Tc (φ k)) atTop (𝓝 Tlim) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hp_tend : Tendsto (fun k ↦ x (φ k) - y (φ k)) atTop (𝓝 plim) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hq_tend : Tendsto (fun k ↦ lam (φ k) • x (φ k) - y (φ k)) atTop (𝓝 qlim) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hlamφ_tend : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 d) :=
    hlam_tend.comp hφ_mono.tendsto_atTop
  have hTlim_inj : Function.Injective Tlim := by
    refine (injective_iff_map_eq_zero Tlim).mpr fun u hu ↦ ?_
    have hu_tend : Tendsto (fun k ↦ ‖Tc (φ k) u‖) atTop (𝓝 ‖Tlim u‖) :=
      ((ContinuousLinearMap.apply ℝ E u).continuous.norm.continuousAt.tendsto).comp hTc_tend
    have hlow := ge_of_tendsto hu_tend (Eventually.of_forall fun k ↦ hT_low (φ k) u)
    rw [hu, norm_zero] at hlow
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hlow hδ) (norm_nonneg u))
  obtain ⟨Teq, hTeq⟩ : ∃ Teq : E ≃ₗ[ℝ] E, ∀ u, Teq u = Tlim u :=
    ⟨LinearEquiv.ofInjectiveEndo Tlim.toLinearMap hTlim_inj,
      fun u ↦ congrFun (LinearEquiv.coe_ofInjectiveEndo Tlim.toLinearMap hTlim_inj) u⟩
  have hp_sub : plim +ᵥ ((Teq : E → E) '' (K₀ : Set E)) ⊆ (L₀ : Set E) := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hev (k : ℕ) : (x (φ k) - y (φ k)) + Tc (φ k) u ∈ (L₀ : Set E) := by
      obtain ⟨w, hw, hEq⟩ := h₁ (φ k) ⟨Tc (φ k) u, ⟨u, hu, rfl⟩, rfl⟩
      have hEq' : y (φ k) + w = x (φ k) + Tc (φ k) u := by simpa [vadd_eq_add] using hEq
      have hw_eq : (x (φ k) - y (φ k)) + Tc (φ k) u = w := by
        calc (x (φ k) - y (φ k)) + Tc (φ k) u
            = (x (φ k) + Tc (φ k) u) - y (φ k) := by abel
          _ = (y (φ k) + w) - y (φ k) := by rw [← hEq']
          _ = w := by abel
      exact hw_eq ▸ hw
    have htend : Tendsto (fun k ↦ (x (φ k) - y (φ k)) + Tc (φ k) u) atTop
        (𝓝 (plim +ᵥ Teq u)) := by
      simpa [vadd_eq_add, hTeq] using hp_tend.add
        (((ContinuousLinearMap.apply ℝ E u).continuous.continuousAt.tendsto).comp hTc_tend)
    exact L₀.isClosed.mem_of_tendsto htend (Eventually.of_forall hev)
  have hq_sub : (L₀ : Set E) ⊆ qlim +ᵥ (d • ((Teq : E → E) '' (K₀ : Set E))) := by
    intro v hv
    have hex (k : ℕ) : ∃ u ∈ (K₀ : Set E),
        v = (lam (φ k) • x (φ k) - y (φ k)) + lam (φ k) • Tc (φ k) u := by
      have hm := h₂ (φ k) ⟨v, hv, rfl⟩; rw [vadd_smul_set_eq] at hm
      obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hEq⟩ := hm
      refine ⟨u, hu, ?_⟩
      have hEq' : y (φ k) + v = lam (φ k) • x (φ k) + lam (φ k) • Tc (φ k) u := by
        simpa [vadd_eq_add] using hEq.symm
      calc v = (y (φ k) + v) - y (φ k) := by abel
        _ = (lam (φ k) • x (φ k) - y (φ k)) + lam (φ k) • Tc (φ k) u := by rw [hEq']; abel
    choose u hu hveq using hex
    obtain ⟨u₀, hu₀, ψ, hψ_mono, huψ_tend⟩ := K₀.isCompact.tendsto_subseq hu
    have happ_tend : Tendsto (fun k ↦ Tc (φ (ψ k)) (u (ψ k))) atTop (𝓝 (Tlim u₀)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (Tlim, u₀)).comp
        ((hTc_tend.comp hψ_mono.tendsto_atTop).prodMk_nhds huψ_tend)
    have hsum_tend := (hq_tend.comp hψ_mono.tendsto_atTop).add
      ((hlamφ_tend.comp hψ_mono.tendsto_atTop).smul happ_tend)
    have hconst : Tendsto (fun k ↦ (lam (φ (ψ k)) • x (φ (ψ k)) - y (φ (ψ k))) +
        lam (φ (ψ k)) • Tc (φ (ψ k)) (u (ψ k))) atTop (𝓝 v) :=
      tendsto_const_nhds.congr fun k ↦ hveq (ψ k)
    refine ⟨d • Teq u₀, ⟨Teq u₀, ⟨u₀, hu₀, rfl⟩, rfl⟩, ?_⟩
    rw [tendsto_nhds_unique hconst hsum_tend, hTeq]; dsimp only; rw [vadd_eq_add]
  exact ⟨Teq, plim, qlim, hp_sub, hq_sub⟩

private theorem exists_banachMazurDist_eq_of_zero_mem_interior
    (K₀ L₀ : ConvexBody E) (hK₀ : (0 : E) ∈ interior (K₀ : Set E))
    (hL₀ : (0 : E) ∈ interior (L₀ : Set E)) :
    ∃ (T : E ≃ₗ[ℝ] E) (x y : E) (lam : ℝ),
      1 ≤ lam ∧ ENNReal.ofReal lam = ConvexBody.banachMazurDist K₀ L₀ ∧
      x +ᵥ ((T : E → E) '' (K₀ : Set E)) ⊆ y +ᵥ (L₀ : Set E) ∧
      y +ᵥ (L₀ : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K₀ : Set E))) := by
  obtain ⟨a₁, A₁, ha₁, hA₁, hK₀_in, hK₀_out⟩ := exists_ball_subset_and_subset_ball K₀ hK₀
  obtain ⟨a₂, A₂, ha₂, hA₂, hL₀_in, hL₀_out⟩ := exists_ball_subset_and_subset_ball L₀ hL₀
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (ConvexBody.banachMazurDist K₀ L₀).toReal := ⟨_, rfl⟩
  have hd_ge : 1 ≤ d := hd_def ▸ one_le_banachMazurDist_toReal K₀ L₀ ⟨0, hK₀⟩ ⟨0, hL₀⟩
  have hd_eq : ENNReal.ofReal d = ConvexBody.banachMazurDist K₀ L₀ :=
    hd_def ▸ ofReal_banachMazurDist_toReal K₀ L₀ ⟨0, hK₀⟩ ⟨0, hL₀⟩
  have happrox (k : ℕ) : ∃ (lam : ℝ), 1 ≤ lam ∧ ∃ (T : E ≃ₗ[ℝ] E) (x y : E),
      x +ᵥ ((T : E → E) '' (K₀ : Set E)) ⊆ y +ᵥ (L₀ : Set E) ∧
      y +ᵥ (L₀ : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K₀ : Set E))) ∧
      ENNReal.ofReal lam < ENNReal.ofReal (d + 1 / ((k : ℝ) + 1)) := by
    rw [← banachMazurDist_lt_iff, ← hd_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity])
  choose lam hlam T x y hsub₁ hsub₂ hlt using happrox
  have hlam_bd (k : ℕ) : lam k ≤ d + 1 := by
    have h1 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hlt k)
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hlam_tend : Tendsto lam atTop (𝓝 d) := by
    have htop : Tendsto (fun k : ℕ ↦ d + 1 / ((k : ℝ) + 1)) atTop (𝓝 d) := by
      simpa using (tendsto_const_nhds (x := d)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun k ↦ ?_)
      fun k ↦ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hlt k)).le
    have hle := banachMazurDist_le_of_subset (hlam k) (T k) (x k) (y k) (hsub₁ k) (hsub₂ k)
    rw [← hd_eq] at hle; exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hlam k])).mp hle
  have hbds (k : ℕ) := attainment_seq_bounds ha₁ hA₁ ha₂ hK₀_in hK₀_out hL₀_in hL₀_out
    (interior_subset hK₀) (interior_subset hL₀) (hlam k) (hlam_bd k)
    (T k) (x k) (y k) (hsub₁ k) (hsub₂ k)
  obtain ⟨Tc, hTc_eq⟩ : ∃ Tc : ℕ → (E →L[ℝ] E),
      ∀ k, Tc k = (T k).toContinuousLinearEquiv.toContinuousLinearMap := ⟨_, fun _ ↦ rfl⟩
  have hTc_img (k : ℕ) : (Tc k : E → E) '' (K₀ : Set E) = (T k : E → E) '' (K₀ : Set E) := by
    rw [hTc_eq k]; rfl
  obtain ⟨Teq, plim, qlim, hp_sub, hq_sub⟩ := exists_subseq_limit_sandwich K₀ L₀
    (div_pos ha₂ (mul_pos (show 0 < d + 1 by linarith) (mul_pos two_pos hA₁))) hA₂.le
    (by positivity) (by positivity) lam Tc x y hlam_tend (fun k ↦ (hbds k).1)
    (fun k ↦ hTc_eq k ▸ (hbds k).2.1) (fun k ↦ (hbds k).2.2.1)
    (fun k u ↦ by rw [hTc_eq k]; exact (hbds k).2.2.2 u)
    (fun k ↦ (hTc_img k).symm ▸ hsub₁ k)
    (fun k ↦ (hTc_img k).symm ▸ hsub₂ k)
  rcases hd_ge.eq_or_lt with hd1 | hd_gt
  · rw [← hd1] at hq_sub hd_eq
    borelize E; set μ : Measure E := Measure.addHaar
    have hint : (interior (plim +ᵥ ((Teq : E → E) '' (K₀ : Set E)))).Nonempty := by
      let hT : E ≃ₜ E := Teq.toContinuousLinearEquiv.toHomeomorph
      have himg : (Teq : E → E) '' (K₀ : Set E) = (hT : E → E) '' (K₀ : Set E) := rfl
      rw [himg]
      simpa only [one_smul] using nonempty_interior_vadd_smul
        ⟨hT 0, by rw [← hT.image_interior]; exact ⟨0, hK₀, rfl⟩⟩ plim one_ne_zero
    have hμ_le : μ (L₀ : Set E) ≤ μ (plim +ᵥ ((Teq : E → E) '' (K₀ : Set E))) := by
      calc μ (L₀ : Set E) ≤ μ (qlim +ᵥ ((1 : ℝ) • ((Teq : E → E) '' (K₀ : Set E)))) :=
            measure_mono hq_sub
        _ = μ (plim +ᵥ ((Teq : E → E) '' (K₀ : Set E))) := by
            rw [one_smul, measure_vadd, measure_vadd]
    have hK_cl : IsClosed (plim +ᵥ ((Teq : E → E) '' (K₀ : Set E))) :=
      (K₀.isCompact.image (Teq.toContinuousLinearEquiv.continuous :
        Continuous (Teq : E → E))).isClosed.vadd plim
    have heq := Convex.eq_of_subset_of_measure_le hK_cl L₀.convex hint hp_sub
      L₀.isCompact.measure_lt_top.ne hμ_le
    exact ⟨Teq, plim, 0, 1, le_rfl, hd_eq, by rw [zero_vadd, heq],
      by rw [zero_vadd, one_smul, heq]⟩
  · let x₀ : E := (1 - d)⁻¹ • (plim - qlim)
    let y₀ : E := x₀ - plim
    refine ⟨Teq, x₀, y₀, d, hd_ge, hd_eq, ?_, ?_⟩
    · rw [show x₀ = y₀ + plim by simp [y₀], ← vadd_vadd]; exact Set.vadd_set_mono hp_sub
    · have hyd : y₀ + qlim = d • x₀ := by
        calc y₀ + qlim = x₀ - (plim - qlim) := by dsimp [y₀]; abel
          _ = x₀ - (1 - d) • x₀ := by
            dsimp [x₀]; rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hd_gt.ne), one_smul]
          _ = d • x₀ := by rw [sub_smul, one_smul]; abel
      rw [vadd_smul_set_eq, ← hyd, ← vadd_vadd]; exact Set.vadd_set_mono hq_sub

/-- **Finite-dimensional attainment of the affine Banach–Mazur distance**: for convex bodies
`K, L` with nonempty interior in `E`, some `T : E ≃ₗ[ℝ] E` and `x, y : E` attain
`banachMazurDist K L`. -/
theorem exists_banachMazurDist_eq (K L : ConvexBody E)
    (hK_int : (interior (K : Set E)).Nonempty) (hL_int : (interior (L : Set E)).Nonempty) :
    ∃ (T : E ≃ₗ[ℝ] E) (x y : E) (lam : ℝ),
      1 ≤ lam ∧ ENNReal.ofReal lam = ConvexBody.banachMazurDist K L ∧
      x +ᵥ ((T : E → E) '' (K : Set E)) ⊆ y +ᵥ (L : Set E) ∧
      y +ᵥ (L : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K : Set E))) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have hK0 : (K : Set E) = {0} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨Subsingleton.elim K.nonempty.some 0 ▸ K.nonempty.some_mem,
        fun z _ ↦ Subsingleton.elim z 0⟩
    have hL0 : (L : Set E) = {0} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨Subsingleton.elim L.nonempty.some 0 ▸ L.nonempty.some_mem,
        fun z _ ↦ Subsingleton.elim z 0⟩
    have h1 : (0 : E) +ᵥ ((LinearEquiv.refl ℝ E : E → E) '' (K : Set E)) ⊆
        (0 : E) +ᵥ (L : Set E) := by simp [hK0, hL0]
    have h2 : (0 : E) +ᵥ (L : Set E) ⊆
        (1 : ℝ) • ((0 : E) +ᵥ ((LinearEquiv.refl ℝ E : E → E) '' (K : Set E))) := by
      simp [hK0, hL0]
    have hdist : ConvexBody.banachMazurDist K L = 1 := le_antisymm
      ((banachMazurDist_le_of_subset le_rfl (LinearEquiv.refl ℝ E) 0 0 h1 h2).trans_eq
        ENNReal.ofReal_one) (ConvexBody.one_le_banachMazurDist K L)
    exact ⟨LinearEquiv.refl ℝ E, 0, 0, 1, le_rfl, by simpa using hdist.symm, h1, h2⟩
  · obtain ⟨p₀, hp₀⟩ := hK_int
    obtain ⟨q₀, hq₀⟩ := hL_int
    let K₀ : ConvexBody E := (-p₀) +ᵥ K
    let L₀ : ConvexBody E := (-q₀) +ᵥ L
    have hK₀ : (0 : E) ∈ interior (K₀ : Set E) := by
      rw [ConvexBody.coe_vadd, interior_vadd]; exact ⟨p₀, hp₀, by simp⟩
    have hL₀ : (0 : E) ∈ interior (L₀ : Set E) := by
      rw [ConvexBody.coe_vadd, interior_vadd]; exact ⟨q₀, hq₀, by simp⟩
    obtain ⟨T, x₀, y₀, lam, hlam, hd, h1, h2⟩ :=
      exists_banachMazurDist_eq_of_zero_mem_interior K₀ L₀ hK₀ hL₀
    have hK_eq : (T : E → E) '' (K₀ : Set E) = (-(T p₀)) +ᵥ ((T : E → E) '' (K : Set E)) := by
      rw [ConvexBody.coe_vadd, linearEquiv_image_vadd, map_neg]
    rw [hK_eq, ConvexBody.coe_vadd, vadd_vadd, vadd_vadd] at h1 h2
    rw [banachMazurDist_vadd_left, banachMazurDist_vadd_right] at hd
    exact ⟨T, x₀ + -T p₀, y₀ + -q₀, lam, hlam, hd, h1, h2⟩

/-- Ball-sandwich attainment (inner centered ball): any convex body `K` can be affinely
transformed so `closedBall 0 1 ⊆ e '' K ⊆ d +ᵥ (R • closedBall 0 1)` with `R = d_BM(K, B¹)`. -/
theorem exists_affineEquiv_banachMazurDist_ball_inner {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃ (e : E ≃ᵃ[ℝ] E) (d : E),
      closedBall (0 : E) 1 ⊆ (e : E → E) '' K ∧
      (e : E → E) '' K ⊆ d +ᵥ ((ConvexBody.banachMazurDist hK.toConvexBody
        (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal • closedBall (0 : E) 1) := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_coe : (B₁ : Set E) = closedBall (0 : E) 1 := ConvexBody.coe_closedBall _ _ _
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [hB₁_coe]; exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  obtain ⟨T, x, y, lam, hlam, hd, h1, h2⟩ :=
    exists_banachMazurDist_eq B₁ hK.toConvexBody hB₁_int hK.nonempty_interior
  have hR_eq : lam = (ConvexBody.banachMazurDist hK.toConvexBody B₁).toReal := by
    rw [banachMazurDist_comm, ← hd, ENNReal.toReal_ofReal (by linarith)]
  rw [← hR_eq]
  let e : E ≃ᵃ[ℝ] E := (AffineEquiv.constVAdd ℝ E (y - x)).trans T.symm.toAffineEquiv
  have he (z : E) : e z = T.symm (y - x + z) := by simp [e, vadd_eq_add]
  refine ⟨e, T.symm ((lam - 1) • x), ?_, ?_⟩
  · intro w hw
    obtain ⟨k, hk, hEq⟩ := h1 ⟨T w, ⟨w, hB₁_coe ▸ hw, rfl⟩, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hEq' : y + k = x + T w := by simpa [vadd_eq_add] using hEq
    have hky : y - x + k = T w := by calc y - x + k = (y + k) - x := by abel
      _ = (x + T w) - x := by rw [hEq']
      _ = T w := by abel
    rw [he, hky, T.symm_apply_apply]
  · rintro _ ⟨k, hk, rfl⟩
    have hm := h2 ⟨k, hk, rfl⟩; rw [vadd_smul_set_eq] at hm
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hEq⟩ := hm
    have hEq' : lam • x + lam • T w = y + k := by simpa [vadd_eq_add] using hEq
    have hky : y - x + k = (lam - 1) • x + lam • T w := by
      calc y - x + k = (y + k) - x := by abel
        _ = (lam • x - x) + lam • T w := by rw [← hEq']; abel
        _ = (lam - 1) • x + lam • T w := by rw [sub_smul, one_smul]
    refine ⟨lam • w, Set.smul_mem_smul_set (hB₁_coe ▸ hw), ?_⟩
    simp only [vadd_eq_add]; rw [he, hky, map_add, map_smul, map_smul, T.symm_apply_apply]

/-- Ball-sandwich attainment (outer centered ball): any convex body `K` can be affinely
transformed so `c +ᵥ closedBall 0 1 ⊆ e '' K ⊆ R • closedBall 0 1` with `R = d_BM(K, B¹)`. -/
theorem exists_affineEquiv_banachMazurDist_ball_outer {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃ (e : E ≃ᵃ[ℝ] E) (c : E),
      c +ᵥ closedBall (0 : E) 1 ⊆ (e : E → E) '' K ∧
      (e : E → E) '' K ⊆ (ConvexBody.banachMazurDist hK.toConvexBody
        (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal • closedBall (0 : E) 1 := by
  obtain ⟨e, d, h1, h2⟩ := exists_affineEquiv_banachMazurDist_ball_inner hK
  let e' : E ≃ᵃ[ℝ] E := e.trans (AffineEquiv.constVAdd ℝ E (-d))
  have he' : (e' : E → E) '' K = (-d) +ᵥ ((e : E → E) '' K) := by
    ext y
    simp only [e', AffineEquiv.coe_trans, Function.comp_apply, AffineEquiv.constVAdd_apply,
      mem_image, mem_vadd_set]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  refine ⟨e', -d, ?_, ?_⟩
  · rw [he']; exact Set.vadd_set_mono h1
  · have h2' := Set.vadd_set_mono (a := -d) h2
    rwa [vadd_vadd, neg_add_cancel, zero_vadd, ← he'] at h2'

end Attainment

/-! ### 4. Bridge to `IsAffinelyOptimal` -/

section AffinelyOptimalBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equivalence between attaining `banachMazurDist K L = R / r` and affine optimality of
`c +ᵥ (r • L) ⊆ K ⊆ d +ᵥ (R • L)`. -/
theorem banachMazurDist_eq_div_iff_isAffinelyOptimal [Nontrivial E] (K L : ConvexBody E)
    (hL_int : (interior (L : Set E)).Nonempty) {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub₁ : c +ᵥ (r • (L : Set E)) ⊆ (K : Set E))
    (hsub₂ : (K : Set E) ⊆ d +ᵥ (R • (L : Set E))) :
    ConvexBody.banachMazurDist K L = ENNReal.ofReal (R / r) ↔
      IsAffinelyOptimal (K : Set E) (L : Set E) (L : Set E) c d r R := by
  have hle : ConvexBody.banachMazurDist K L ≤ ENNReal.ofReal (R / r) :=
    banachMazurDist_le_div_of_chain hL_int hr hR hsub₁ hsub₂
  rw [isAffinelyOptimal_iff_linearEquiv hL_int]
  constructor
  · intro hdist
    refine ⟨hr, hR, hsub₁, hsub₂, fun T c' d' r' R' hr' hR' h₁ h₂ ↦ ?_⟩
    have hdist' := banachMazurDist_le_div_of_chain
      (K := K.map (T.toContinuousLinearEquiv : E →L[ℝ] E)) hL_int hr' hR'
      (by simpa [ConvexBody.coe_map] using h₁) (by simpa [ConvexBody.coe_map] using h₂)
    rw [banachMazurDist_map_linearEquiv_left, hdist] at hdist'
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hR'.le hr'.le)).mp hdist'
  · rintro ⟨_, _, _, _, hopt⟩
    refine le_antisymm hle ?_
    rw [banachMazurDist_comm, le_banachMazurDist_iff]
    intro lam hlam T x y h₁ h₂
    have h1' : (T.symm x - T.symm y) +ᵥ ((1 : ℝ) • (L : Set E)) ⊆
        (T.symm : E → E) '' (K : Set E) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨w, hw, hEq⟩ := h₁ ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      have hEq' : y + w = x + T z := by simpa [vadd_eq_add] using hEq
      have hsym := congrArg T.symm hEq'
      rw [map_add, map_add, T.symm_apply_apply] at hsym
      dsimp only; rw [vadd_eq_add, one_smul]
      calc T.symm w = (T.symm y + T.symm w) - T.symm y := by abel
        _ = (T.symm x + z) - T.symm y := by rw [hsym]
        _ = (T.symm x - T.symm y) + z := by abel
    have h2' : (T.symm : E → E) '' (K : Set E) ⊆
        (lam • T.symm x - T.symm y) +ᵥ (lam • (L : Set E)) := by
      rintro _ ⟨k, hk, rfl⟩
      have hm := h₂ ⟨k, hk, rfl⟩; rw [vadd_smul_set_eq] at hm
      obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hEq⟩ := hm
      have hEq' : lam • x + lam • T z = y + k := by simpa [vadd_eq_add] using hEq
      have hsym := congrArg T.symm hEq'
      rw [map_add, map_smul, map_smul, map_add, T.symm_apply_apply] at hsym
      refine ⟨lam • z, Set.smul_mem_smul_set hz, ?_⟩
      dsimp only
      calc (lam • T.symm x - T.symm y) +ᵥ lam • z
          = (lam • T.symm x + lam • z) - T.symm y := by rw [vadd_eq_add]; abel
        _ = (T.symm y + T.symm k) - T.symm y := by rw [hsym]
        _ = T.symm k := by abel
    have hratio := hopt T.symm _ _ 1 lam one_pos (lt_of_lt_of_le one_pos hlam) h1' h2'
    rw [div_one] at hratio
    exact ENNReal.ofReal_le_ofReal hratio

omit [FiniteDimensional ℝ E] in
private lemma vadd_smul_subset_iff_subset_neg_inv {A B : Set E} {u : E} {a : ℝ} (ha : 0 < a) :
    u +ᵥ (a • A) ⊆ B ↔ A ⊆ (-(a⁻¹ • u)) +ᵥ (a⁻¹ • B) := by
  constructor
  · intro h x hx
    refine ⟨a⁻¹ • (u +ᵥ a • x), Set.mem_image_of_mem _ (h (Set.vadd_mem_vadd_set
      (Set.smul_mem_smul_set hx))), ?_⟩
    simp only [vadd_eq_add, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]; abel
  · rintro h _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, hEq⟩ := h hx
    have h1 := congrArg (fun z ↦ a • z) hEq
    simp only [vadd_eq_add, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ ha.ne',
      one_smul] at h1
    have hbx : b = u +ᵥ a • x := by rw [vadd_eq_add, ← h1]; abel
    change u +ᵥ a • x ∈ B; rwa [← hbx]

omit [FiniteDimensional ℝ E] in
private lemma subset_vadd_smul_iff_neg_inv_subset {A B : Set E} {u : E} {a : ℝ} (ha : 0 < a) :
    B ⊆ u +ᵥ (a • A) ↔ (-(a⁻¹ • u)) +ᵥ (a⁻¹ • B) ⊆ A := by
  constructor
  · rintro h _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hEq⟩ := h hb
    have hEq' : u + a • x = b := by simpa [vadd_eq_add] using hEq
    have hx_eq : -(a⁻¹ • u) +ᵥ a⁻¹ • b = x := by
      simp only [vadd_eq_add, ← hEq', smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      abel
    change -(a⁻¹ • u) +ᵥ a⁻¹ • b ∈ A; rwa [hx_eq]
  · intro h b hb
    refine ⟨a • (-(a⁻¹ • u) +ᵥ (a⁻¹ • b)), ⟨_, h (Set.vadd_mem_vadd_set
      (Set.smul_mem_smul_set hb)), rfl⟩, ?_⟩
    simp only [vadd_eq_add, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    abel

/-- Direct inversion equivalence for `IsAffinelyOptimal` with respect to `closedBall 0 1`. -/
theorem isAffinelyOptimal_ball_iff_inv_chain {K : Set E} (hK_int : (interior K).Nonempty)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IsAffinelyOptimal K (closedBall (0 : E) 1) (closedBall (0 : E) 1) c d r R ↔
      IsAffinelyOptimal (closedBall (0 : E) 1) K K (-(R⁻¹ • d)) (-(r⁻¹ • c)) R⁻¹ r⁻¹ := by
  have hB₁_int : (interior (closedBall (0 : E) 1)).Nonempty :=
    (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  rw [isAffinelyOptimal_iff_linearEquiv hB₁_int, isAffinelyOptimal_iff_linearEquiv hK_int]
  have hopt_iff (T : E ≃ₗ[ℝ] E) (c' d' : E) (r' R' : ℝ) (hr' : 0 < r') (hR' : 0 < R') :
      (c' +ᵥ (r' • closedBall (0 : E) 1) ⊆ (T : E → E) '' K ∧
        (T : E → E) '' K ⊆ d' +ᵥ (R' • closedBall (0 : E) 1)) ↔
      ((-(R'⁻¹ • T.symm d')) +ᵥ (R'⁻¹ • K) ⊆ (T.symm : E → E) '' closedBall (0 : E) 1 ∧
        (T.symm : E → E) '' closedBall (0 : E) 1 ⊆ (-(r'⁻¹ • T.symm c')) +ᵥ (r'⁻¹ • K)) := by
    have hswap₁ (A B : Set E) : A ⊆ (T : E → E) '' B ↔ (T.symm : E → E) '' A ⊆ B := by
      constructor
      · rintro h _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hEq⟩ := h ha
        rwa [← hEq, T.symm_apply_apply]
      · intro h a ha; exact ⟨T.symm a, h (Set.mem_image_of_mem _ ha), T.apply_symm_apply a⟩
    have hswap₂ (A B : Set E) : (T : E → E) '' A ⊆ B ↔ A ⊆ (T.symm : E → E) '' B := by
      constructor
      · intro h a ha; exact ⟨T a, h (Set.mem_image_of_mem _ ha), T.symm_apply_apply a⟩
      · rintro h _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hEq⟩ := h ha
        rwa [← hEq, T.apply_symm_apply]
    rw [hswap₁, hswap₂, linearEquiv_image_vadd, linearEquiv_image_vadd, linearEquiv_image_smul,
      linearEquiv_image_smul, ← vadd_smul_subset_iff_subset_neg_inv hr',
      ← subset_vadd_smul_iff_neg_inv_subset hR']
    tauto
  constructor
  · rintro ⟨_, _, h1, h2, hopt⟩
    refine ⟨inv_pos.mpr hR, inv_pos.mpr hr, (subset_vadd_smul_iff_neg_inv_subset hR).mp h2,
      (vadd_smul_subset_iff_subset_neg_inv hr).mp h1, fun S c' d' r' R' hr' hR' hs₁ hs₂ ↦ ?_⟩
    have hS := (hopt_iff S.symm (-(R'⁻¹ • S.symm d')) (-(r'⁻¹ • S.symm c')) R'⁻¹ r'⁻¹
      (inv_pos.mpr hR') (inv_pos.mpr hr')).mpr (by
        simpa [inv_inv, smul_neg, neg_neg, smul_smul, hr'.ne', hR'.ne',
          S.apply_symm_apply] using And.intro hs₁ hs₂)
    simpa [div_eq_mul_inv, mul_comm] using
      hopt S.symm _ _ R'⁻¹ r'⁻¹ (inv_pos.mpr hR') (inv_pos.mpr hr') hS.1 hS.2
  · rintro ⟨_, _, h1, h2, hopt⟩
    refine ⟨hr, hR, (vadd_smul_subset_iff_subset_neg_inv hr).mpr h2,
      (subset_vadd_smul_iff_neg_inv_subset hR).mpr h1, fun T c' d' r' R' hr' hR' ht₁ ht₂ ↦ ?_⟩
    have hT := (hopt_iff T c' d' r' R' hr' hR').mp ⟨ht₁, ht₂⟩
    simpa [div_eq_mul_inv, mul_comm] using
      hopt T.symm _ _ R'⁻¹ r'⁻¹ (inv_pos.mpr hR') (inv_pos.mpr hr') hT.1 hT.2

omit [FiniteDimensional ℝ E] in
/-- Shifting and rescaling the inner and outer bodies in `IsAffinelyOptimal` reduces
`(u, v, a, b)` to `(0, 0, 1, 1)`. -/
theorem isAffinelyOptimal_vadd_smul_iff (A L₁ L₂ : Set E) {u v : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IsAffinelyOptimal A L₁ L₂ u v a b ↔
      IsAffinelyOptimal A (u +ᵥ (a • L₁)) (v +ᵥ (b • L₂)) 0 0 1 1 := by
  simp only [isAffinelyOptimal_iff, zero_vadd, one_smul]
  constructor
  · rintro ⟨_, _, h1, h2, hopt⟩
    refine ⟨one_pos, one_pos, h1, h2, fun T c' d' r' R' hr' hR' hs₁ hs₂ ↦ ?_⟩
    rw [vadd_smul_set_eq, vadd_vadd, smul_smul] at hs₁ hs₂
    have hratio := hopt T (c' + r' • u) (d' + R' • v) (r' * a) (R' * b)
      (mul_pos hr' ha) (mul_pos hR' hb) hs₁ hs₂
    have hratio' : 1 * (b / a) ≤ (R' / r') * (b / a) := by
      calc 1 * (b / a) = b / a := one_mul _
        _ ≤ (R' * b) / (r' * a) := hratio
        _ = (R' / r') * (b / a) := by ring
    simpa [div_one] using le_of_mul_le_mul_right hratio' (div_pos hb ha)
  · rintro ⟨_, _, h1, h2, hopt⟩
    refine ⟨ha, hb, h1, h2, fun T c' d' r' R' hr' hR' hs₁ hs₂ ↦ ?_⟩
    have hs₁' : (c' - (r' / a) • u) +ᵥ ((r' / a) • (u +ᵥ (a • L₁))) ⊆ T '' A := by
      rw [vadd_smul_set_eq, vadd_vadd, smul_smul, div_mul_cancel₀ _ ha.ne', sub_add_cancel]
      exact hs₁
    have hs₂' : T '' A ⊆ (d' - (R' / b) • v) +ᵥ ((R' / b) • (v +ᵥ (b • L₂))) := by
      rw [vadd_smul_set_eq, vadd_vadd, smul_smul, div_mul_cancel₀ _ hb.ne', sub_add_cancel]
      exact hs₂
    have hratio := hopt T _ _ (r' / a) (R' / b) (div_pos hr' ha) (div_pos hR' hb) hs₁' hs₂'
    rw [div_one] at hratio
    calc b / a = 1 * (b / a) := (one_mul _).symm
      _ ≤ ((R' / b) / (r' / a)) * (b / a) := mul_le_mul_of_nonneg_right hratio (div_pos hb ha).le
      _ = R' / r' := by field_simp [ha.ne', hb.ne']

/-- Rewriting `d_BM(K, B¹) = R / r` as affine optimality of the inverted `L₁ = L₂ = K` chain. -/
theorem isAffinelyOptimal_ball_inv_chain_iff [Nontrivial E] {K : Set E}
    (hK : Convex.IsConvexBody K) {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub₁ : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (hsub₂ : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
        ENNReal.ofReal (R / r) ↔
      IsAffinelyOptimal (closedBall (0 : E) 1) K K (-(R⁻¹ • d)) (-(r⁻¹ • c)) R⁻¹ r⁻¹ := by
  have hB₁_coe : (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E) = closedBall (0 : E) 1 :=
    ConvexBody.coe_closedBall _ _ _
  have hB₁_int : (interior (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E)).Nonempty := by
    rw [hB₁_coe]; exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  have hK_coe : (hK.toConvexBody : Set E) = K := rfl
  rw [banachMazurDist_eq_div_iff_isAffinelyOptimal hK.toConvexBody
    (ConvexBody.closedBall (0 : E) 1 zero_le_one) hB₁_int hr hR
    (by simpa [hB₁_coe] using hsub₁) (by simpa [hB₁_coe] using hsub₂), hB₁_coe, hK_coe]
  exact isAffinelyOptimal_ball_iff_inv_chain hK.nonempty_interior hr hR

/-- Rewriting `d_BM(K, B¹) = R / r` as affine optimality of the normalized inverted chain
`R⁻¹ • ((-d) +ᵥ K) ⊆ B¹ ⊆ r⁻¹ • ((-c) +ᵥ K)`. -/
theorem isAffinelyOptimal_ball_inv_iff [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub₁ : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (hsub₂ : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
        ENNReal.ofReal (R / r) ↔
      IsAffinelyOptimal (closedBall (0 : E) 1) (R⁻¹ • ((-d) +ᵥ K))
        (r⁻¹ • ((-c) +ᵥ K)) 0 0 1 1 := by
  rw [isAffinelyOptimal_ball_inv_chain_iff hK hr hR hsub₁ hsub₂,
    isAffinelyOptimal_vadd_smul_iff (closedBall (0 : E) 1) K K (inv_pos.mpr hR) (inv_pos.mpr hr)]
  have hinv_eq (u : E) (a : ℝ) : (-(a • u)) +ᵥ (a • K) = a • ((-u) +ᵥ K) := by
    ext x; simp only [mem_vadd_set, mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨-u + k, ⟨k, hk, rfl⟩, ?_⟩; rw [smul_add, smul_neg]
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨a • k, ⟨k, hk, rfl⟩, ?_⟩; rw [smul_add, smul_neg]
  rw [hinv_eq d R⁻¹, hinv_eq c r⁻¹]

end AffinelyOptimalBridge

/-! ### 5. Pair of Distance Ellipsoids -/

section DistanceEllipsoids

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `(E₁, E₂)` is a **pair of distance ellipsoids** for `K` if both are ellipsoids,
`E₁ ⊆ K ⊆ E₂`, and `E₂` is a positive homothet of `E₁` with ratio `d_BM(K, closedBall 0 1)`. -/
def IsPairOfDistanceEllipsoids (K : ConvexBody E) (E₁ E₂ : Set E) : Prop :=
  Convex.IsEllipsoid E₁ ∧ Convex.IsEllipsoid E₂ ∧ E₁ ⊆ (K : Set E) ∧ (K : Set E) ⊆ E₂ ∧
    ∃ v : E, E₂ = v +ᵥ ((ConvexBody.banachMazurDist K
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal • E₁)

/-- Definitional unfolding of `IsPairOfDistanceEllipsoids`. -/
theorem isPairOfDistanceEllipsoids_def (K : ConvexBody E) (E₁ E₂ : Set E) :
    IsPairOfDistanceEllipsoids K E₁ E₂ =
      (Convex.IsEllipsoid E₁ ∧ Convex.IsEllipsoid E₂ ∧ E₁ ⊆ (K : Set E) ∧ (K : Set E) ⊆ E₂ ∧
        ∃ v : E, E₂ = v +ᵥ ((ConvexBody.banachMazurDist K
          (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal • E₁)) := by rfl

/-- Characterization of `IsPairOfDistanceEllipsoids`. -/
@[simp]
theorem isPairOfDistanceEllipsoids_iff {K : ConvexBody E} {E₁ E₂ : Set E} :
    IsPairOfDistanceEllipsoids K E₁ E₂ ↔
      Convex.IsEllipsoid E₁ ∧ Convex.IsEllipsoid E₂ ∧ E₁ ⊆ (K : Set E) ∧ (K : Set E) ⊆ E₂ ∧
        ∃ v : E, E₂ = v +ᵥ ((ConvexBody.banachMazurDist K
          (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal • E₁) := by rfl

theorem IsPairOfDistanceEllipsoids.isEllipsoid_left {K : ConvexBody E} {E₁ E₂ : Set E}
    (h : IsPairOfDistanceEllipsoids K E₁ E₂) : Convex.IsEllipsoid E₁ := h.1

theorem IsPairOfDistanceEllipsoids.isEllipsoid_right {K : ConvexBody E} {E₁ E₂ : Set E}
    (h : IsPairOfDistanceEllipsoids K E₁ E₂) : Convex.IsEllipsoid E₂ := h.2.1

theorem IsPairOfDistanceEllipsoids.subset_left {K : ConvexBody E} {E₁ E₂ : Set E}
    (h : IsPairOfDistanceEllipsoids K E₁ E₂) : E₁ ⊆ (K : Set E) := h.2.2.1

theorem IsPairOfDistanceEllipsoids.subset_right {K : ConvexBody E} {E₁ E₂ : Set E}
    (h : IsPairOfDistanceEllipsoids K E₁ E₂) : (K : Set E) ⊆ E₂ := h.2.2.2.1

/-- Affine-equivariance of `IsPairOfDistanceEllipsoids`. -/
theorem isPairOfDistanceEllipsoids_image_affineEquiv_iff (e : E ≃ᵃ[ℝ] E) {K K' : ConvexBody E}
    (hK : (K' : Set E) = (e : E → E) '' (K : Set E)) (E₁ E₂ : Set E) :
    IsPairOfDistanceEllipsoids K' ((e : E → E) '' E₁) ((e : E → E) '' E₂) ↔
      IsPairOfDistanceEllipsoids K E₁ E₂ := by
  have he_apply (x : E) : e x = e.linear x + e 0 := by
    simpa [vadd_eq_add] using e.map_vadd 0 x
  have he_vadd (v : E) (r : ℝ) :
      (e : E → E) '' (v +ᵥ (r • E₁)) = (e v - r • e 0) +ᵥ (r • ((e : E → E) '' E₁)) := by
    ext y; simp only [mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨r • e x, ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [he_apply (v + r • x), he_apply v, he_apply x, map_add, map_smul, smul_add]; abel
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨v + r • x, ⟨r • x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [he_apply (v + r • x), he_apply v, he_apply x, map_add, map_smul, smul_add]; abel
  have hv_iff (r : ℝ) : (∃ w : E, (e : E → E) '' E₂ = w +ᵥ (r • ((e : E → E) '' E₁))) ↔
      ∃ v : E, E₂ = v +ᵥ (r • E₁) := by
    constructor
    · rintro ⟨w, hw⟩; refine ⟨e.symm (w + r • e 0), ?_⟩
      have heq : w = e (e.symm (w + r • e 0)) - r • e 0 := by rw [e.apply_symm_apply]; abel
      rw [heq, ← he_vadd] at hw; exact e.injective.image_injective hw
    · rintro ⟨v, rfl⟩; exact ⟨e v - r • e 0, he_vadd v r⟩
  simp only [isPairOfDistanceEllipsoids_iff, Convex.isEllipsoid_image_affineEquiv_iff, hK,
    Set.image_subset_image_iff e.injective, banachMazurDist_congr_affineEquiv_left e hK, hv_iff]

omit [FiniteDimensional ℝ E] in
private lemma closedBall_eq_closedBall_iff [Nontrivial E] {c₁ c₂ : E} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    closedBall c₁ r₁ = closedBall c₂ r₂ ↔ c₁ = c₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hrep (c : E) {r : ℝ} (hr : 0 < r) : closedBall c r =
      (fun x ↦ (LinearEquiv.smulOfNeZero ℝ E r hr.ne') x + c) '' closedBall (0 : E) 1 := by
    rw [closedBall_eq_vadd_smul c hr]; ext y
    simp only [mem_vadd_set, mem_smul_set, mem_image, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (add_comm c _).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨r • x, ⟨x, hx, rfl⟩, add_comm c _⟩
  have hc : c₁ = c₂ :=
    Convex.IsEllipsoid.center_unique (by rw [← hrep c₁ hr₁, ← hrep c₂ hr₂, h])
  subst hc
  obtain ⟨u₁, hu₁⟩ := exists_norm_eq (E := E) hr₁.le
  obtain ⟨u₂, hu₂⟩ := exists_norm_eq (E := E) hr₂.le
  have h1 : r₁ ≤ r₂ := by
    have hm : c₁ + u₁ ∈ closedBall c₁ r₁ := by simp [dist_eq_norm, hu₁]
    rw [h] at hm; simpa [dist_eq_norm, hu₁] using hm
  have h2 : r₂ ≤ r₁ := by
    have hm : c₁ + u₂ ∈ closedBall c₁ r₂ := by simp [dist_eq_norm, hu₂]
    rw [← h] at hm; simpa [dist_eq_norm, hu₂] using hm
  exact ⟨rfl, le_antisymm h1 h2⟩

/-- Characterization of when `(closedBall c r, closedBall d R)` is a pair of distance
ellipsoids for `K`. -/
theorem isPairOfDistanceEllipsoids_closedBall_iff [Nontrivial E] (K : ConvexBody E) (c d : E)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IsPairOfDistanceEllipsoids K (closedBall c r) (closedBall d R) ↔
      closedBall c r ⊆ (K : Set E) ∧ (K : Set E) ⊆ closedBall d R ∧
        ConvexBody.banachMazurDist K (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
          ENNReal.ofReal (R / r) := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  constructor
  · rintro ⟨_, _, hc, hd, v, hv⟩
    have hK_int : (interior (K : Set E)).Nonempty :=
      (Convex.isConvexBody_closedBall c hr).nonempty_interior.mono (interior_mono hc)
    have hlam_pos : 0 < (ConvexBody.banachMazurDist K B₁).toReal :=
      lt_of_lt_of_le one_pos (one_le_banachMazurDist_toReal K B₁ hK_int hB₁_int)
    have hv_eq : v +ᵥ ((ConvexBody.banachMazurDist K B₁).toReal • closedBall c r) =
        closedBall (v + (ConvexBody.banachMazurDist K B₁).toReal • c)
          ((ConvexBody.banachMazurDist K B₁).toReal * r) := by
      rw [closedBall_eq_vadd_smul c hr, closedBall_eq_vadd_smul _ (mul_pos hlam_pos hr),
        vadd_smul_set_eq, smul_smul, vadd_vadd]
    rw [hv_eq] at hv
    have hR_eq := ((closedBall_eq_closedBall_iff hR (mul_pos hlam_pos hr)).mp hv).2
    refine ⟨hc, hd, ?_⟩
    rw [← ofReal_banachMazurDist_toReal K B₁ hK_int hB₁_int, hR_eq,
      mul_div_cancel_right₀ _ hr.ne']
  · rintro ⟨hc, hd, hdist⟩
    have hlam_eq : (ConvexBody.banachMazurDist K B₁).toReal = R / r := by
      rw [hdist, ENNReal.toReal_ofReal (div_nonneg hR.le hr.le)]
    refine ⟨Convex.isEllipsoid_closedBall c hr, Convex.isEllipsoid_closedBall d hR, hc, hd,
      d - (R / r) • c, ?_⟩
    rw [hlam_eq, closedBall_eq_vadd_smul c hr, vadd_smul_set_eq, smul_smul,
      div_mul_cancel₀ R hr.ne', vadd_vadd, sub_add_cancel, ← closedBall_eq_vadd_smul d hR]

/-- Characterization of when `(c +ᵥ closedBall 0 1, d +ᵥ (R • closedBall 0 1))` is a pair of
distance ellipsoids for `K`. -/
theorem isPairOfDistanceEllipsoids_vadd_closedBall_iff [Nontrivial E] (K : ConvexBody E)
    (c d : E) {R : ℝ} (hR : 0 < R) :
    IsPairOfDistanceEllipsoids K (c +ᵥ closedBall (0 : E) 1) (d +ᵥ (R • closedBall (0 : E) 1)) ↔
      c +ᵥ closedBall (0 : E) 1 ⊆ (K : Set E) ∧
        (K : Set E) ⊆ d +ᵥ (R • closedBall (0 : E) 1) ∧
        ConvexBody.banachMazurDist K (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
          ENNReal.ofReal R := by
  have hc_eq : closedBall c 1 = c +ᵥ closedBall (0 : E) 1 := by
    rw [closedBall_eq_vadd_smul c one_pos, one_smul]
  rw [← hc_eq, ← closedBall_eq_vadd_smul d hR,
    isPairOfDistanceEllipsoids_closedBall_iff K c d one_pos hR, div_one]

/-- Every convex body with nonempty interior in a finite-dimensional real normed space admits a
pair of distance ellipsoids. -/
theorem exists_isPairOfDistanceEllipsoids (K : ConvexBody E)
    (hK_int : (interior (K : Set E)).Nonempty) :
    ∃ E₁ E₂ : Set E, IsPairOfDistanceEllipsoids K E₁ E₂ := by
  let hK_body : Convex.IsConvexBody (K : Set E) := ⟨K.convex, K.isCompact, hK_int⟩
  obtain ⟨e, c, hsub₁, hsub₂⟩ := exists_affineEquiv_banachMazurDist_ball_outer hK_body
  let K' : ConvexBody E := (hK_body.image_affineEquiv e).toConvexBody
  have hK' : (K' : Set E) = (e : E → E) '' (K : Set E) := rfl
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  let R := (ConvexBody.banachMazurDist K B₁).toReal
  have hR_pos : 0 < R :=
    lt_of_lt_of_le one_pos (one_le_banachMazurDist_toReal K B₁ hK_int hB₁_int)
  have hpair' : IsPairOfDistanceEllipsoids K' (c +ᵥ closedBall (0 : E) 1)
      (R • closedBall (0 : E) 1) := by
    refine ⟨(Convex.isEllipsoid_closedBall_one).vadd c,
      (Convex.isEllipsoid_closedBall_one).smul hR_pos.ne', hsub₁, hsub₂, -(R • c), ?_⟩
    rw [banachMazurDist_congr_affineEquiv_left e hK', vadd_smul_set_eq, vadd_vadd,
      neg_add_cancel, zero_vadd]
  have hK_symm : (K : Set E) = (e.symm : E → E) '' (K' : Set E) := by
    rw [hK', ← Set.image_comp]; ext z; simp
  exact ⟨_, _, (isPairOfDistanceEllipsoids_image_affineEquiv_iff e.symm hK_symm _ _).mpr hpair'⟩

end DistanceEllipsoids

end Papers.arxiv_2602_14847
