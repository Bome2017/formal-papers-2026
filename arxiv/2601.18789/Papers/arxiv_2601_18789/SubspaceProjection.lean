module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_18789.SwapSpace

/-!
# Spanning and Subspace Projection Reduction (`arXiv:2601.18789v1`)

This module formalizes spanning of the swap-vector image $g(X)$ when $0 \in \mathrm{conv}(S)$,
the affine-orthogonal projection of a unit-sphere color palette $S \subseteq \mathbb{S}^{d-1}$
onto $\mathrm{vectorSpan}(S) \simeq \mathbb{R}^{d'}$, and the Pythagorean norm-transfer bounds
reducing general unit-sphere palettes to spanning palettes in $\mathbb{R}^{d'}$, corresponding to
Section 3 and Theorem 1.2 of Agnijo Banerjee and
Lawrence Hollom, *Uniformly balanced $H$-factors in multicoloured complete graphs*
(`arXiv:2601.18789v1`). All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_18789.span_swapVec_eq_top_of_zero_mem_convexHull`:
  if `Set.range s` spans `E` and `0 ∈ convexHull ℝ (Set.range s)`, then `swapVec s '' X` spans `E`.
- `Papers.arxiv_2601_18789.affineProjectionCenter`,
  `Papers.arxiv_2601_18789.affineProjectionRadius`,
  `Papers.arxiv_2601_18789.orthUnitSphereMap`,
  `Papers.arxiv_2601_18789.vectorSpanEquiv`,
  `Papers.arxiv_2601_18789.projectedSpherePalette`:
  affine-orthogonal decomposition $s_i = p_0 + R u_i$ onto the unit sphere of
  $\mathrm{vectorSpan}(S)$ and isometric identification with `EuclideanSpace ℝ (Fin d')`.
- `Papers.arxiv_2601_18789.norm_projectedSpherePalette`,
  `Papers.arxiv_2601_18789.projectedSpherePalette_injective`,
  `Papers.arxiv_2601_18789.span_swapVec_projectedSpherePalette_eq_top`,
  `Papers.arxiv_2601_18789.zero_mem_convexHull_projectedSpherePalette`:
  unit-norm, injectivity, full swap-vector spanning, and origin-in-convex-hull preservation for the
  projected palette.
- `Papers.arxiv_2601_18789.norm_sq_sum_palette_eq`,
  `Papers.arxiv_2601_18789.norm_sum_palette_eq_of_zero_mem_convexHull`,
  `Papers.arxiv_2601_18789.norm_sum_projectedSpherePalette_le`,
  `Papers.arxiv_2601_18789.projectedDiscrepancyBound`,
  `Papers.arxiv_2601_18789.norm_sum_palette_le_of_projected_bound`,
  `Papers.arxiv_2601_18789.norm_sum_palette_le_of_projected_norm_bound`:
  exact orthogonal-Pythagoras decomposition of edge-color sums and quantitative transfer of
  discrepancy bounds from the projected palette back to the ambient palette.

## Source correspondence

Corresponds to `main.tex`, Section 1 (,
lines 118–130) and Section 3 (, lines 284–299).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2601_18789

/-- If the color palette `Set.range s` spans `E`, contains `0` in its convex hull, and `2 ≤ r`,
then the swap vectors `swapVec s '' swapDiffSet k r` span `E`. -/
theorem span_swapVec_eq_top_of_zero_mem_convexHull {k r : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {s : Fin k → E}
    (hspan : Submodule.span ℝ (Set.range s) = ⊤)
    (hzero : (0 : E) ∈ convexHull ℝ (Set.range s))
    (hr : 2 ≤ r) :
    Submodule.span ℝ (swapVec s '' (swapDiffSet k r : Set (Fin k → ℤ))) = ⊤ := by
  classical
  let V : Submodule ℝ E := Submodule.span ℝ (swapVec s '' (swapDiffSet k r : Set (Fin k → ℤ)))
  have hdiff : ∀ i j : Fin k, s i - s j ∈ V := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [sub_self] using V.zero_mem
    · rw [← swapVec_single_sub_single s i j]
      exact Submodule.subset_span
        (Set.mem_image_of_mem _ (single_sub_single_mem_swapDiffSet hr hij))
  rw [convexHull_range_eq_exists_affineCombination] at hzero
  obtain ⟨t, w, _, hw₁, hcomb⟩ := hzero
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hcomb
  have hmem : ∀ j : Fin k, s j ∈ V := by
    intro j
    have hsum_mem : ∑ i ∈ t, w i • (s j - s i) ∈ V :=
      V.sum_mem fun i _ ↦ V.smul_mem (w i) (hdiff j i)
    have hsum_eq : ∑ i ∈ t, w i • (s j - s i) = s j := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul, hcomb, sub_zero]
    rwa [hsum_eq] at hsum_mem
  have hrange : Set.range s ⊆ (V : Set E) := by
    rintro _ ⟨j, rfl⟩
    exact hmem j
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  exact hrange

/-- The unique vector $p_0 \in (\mathrm{vectorSpan}(S))^\perp$ equal to $s_i - \pi_{W_0}(s_i)$
for every $i$, giving the affine-orthogonal projection center of $S$. -/
noncomputable def affineProjectionCenter {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) : EuclideanSpace ℝ (Fin d) :=
  s ⟨0, by omega⟩ - (vectorSpan ℝ (Set.range s)).starProjection (s ⟨0, by omega⟩)

/-- Definitional expansion of `affineProjectionCenter`. -/
theorem affineProjectionCenter_def {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    affineProjectionCenter s hk =
      s ⟨0, by omega⟩ - (vectorSpan ℝ (Set.range s)).starProjection (s ⟨0, by omega⟩) := by
  rfl

/-- `affineProjectionCenter s hk` is orthogonal to `vectorSpan ℝ (Set.range s)`. -/
theorem affineProjectionCenter_mem_orthogonal {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    affineProjectionCenter s hk ∈ (vectorSpan ℝ (Set.range s))ᗮ := by
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- Every shifted vector `s i - affineProjectionCenter s hk` lies in `vectorSpan ℝ (Set.range s)`.
-/
theorem sub_affineProjectionCenter_mem_vectorSpan {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) (i : Fin k) :
    s i - affineProjectionCenter s hk ∈ vectorSpan ℝ (Set.range s) := by
  have hsub : s i - s ⟨0, by omega⟩ ∈ vectorSpan ℝ (Set.range s) :=
    vsub_mem_vectorSpan ℝ (Set.mem_range_self i)
      (Set.mem_range_self (⟨0, by omega⟩ : Fin k))
  have hproj : (vectorSpan ℝ (Set.range s)).starProjection (s ⟨0, by omega⟩) ∈
      vectorSpan ℝ (Set.range s) :=
    Submodule.starProjection_apply_mem _ _
  have heq : s i - affineProjectionCenter s hk =
      (s i - s ⟨0, by omega⟩) +
        (vectorSpan ℝ (Set.range s)).starProjection (s ⟨0, by omega⟩) := by
    rw [affineProjectionCenter_def]
    abel
  rw [heq]
  exact Submodule.add_mem _ hsub hproj

/-- When `2 ≤ k` and `s` is injective, `vectorSpan ℝ (Set.range s)` has dimension at least `1`. -/
theorem one_le_finrank_vectorSpan {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k) (hs_inj : Function.Injective s) :
    1 ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range s)) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hne : s i₁ - s i₀ ≠ 0 := sub_ne_zero.mpr (hs_inj.ne hij.symm)
  have hmem : s i₁ - s i₀ ∈ vectorSpan ℝ (Set.range s) :=
    vsub_mem_vectorSpan ℝ (Set.mem_range_self i₁) (Set.mem_range_self i₀)
  have hnt : Nontrivial (vectorSpan ℝ (Set.range s)) :=
    ⟨⟨⟨s i₁ - s i₀, hmem⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- The dimension of `vectorSpan ℝ (Set.range s)` is at most `d`. -/
theorem finrank_vectorSpan_le {k d : ℕ} (s : Fin k → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range s)) ≤ d :=
  (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin

/-- The affine projection radius $\sqrt{1 - \|p_0\|^2}$ of $S$ inside the affine-orthogonal
projection onto $\mathrm{vectorSpan}(S)$. -/
noncomputable def affineProjectionRadius {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) : ℝ :=
  Real.sqrt (1 - ‖affineProjectionCenter s hk‖ ^ 2)

/-- Definitional expansion of `affineProjectionRadius`. -/
theorem affineProjectionRadius_def {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    affineProjectionRadius s hk = Real.sqrt (1 - ‖affineProjectionCenter s hk‖ ^ 2) := by
  rfl

/-- Every `s i - affineProjectionCenter s hk` has norm equal to `affineProjectionRadius s hk`
when all `s i` are unit vectors. -/
theorem norm_sub_affineProjectionCenter {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_norm : ∀ i, ‖s i‖ = 1) (i : Fin k) :
    ‖s i - affineProjectionCenter s hk‖ = affineProjectionRadius s hk := by
  let p₀ := affineProjectionCenter s hk
  have horth : ⟪s i - p₀, p₀⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (affineProjectionCenter_mem_orthogonal s hk) _
      (sub_affineProjectionCenter_mem_vectorSpan s hk i)
  have hpyth : ‖(s i - p₀) + p₀‖ ^ 2 = ‖s i - p₀‖ ^ 2 + ‖p₀‖ ^ 2 := by
    simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel, hs_norm i, one_pow] at hpyth
  have hsq : ‖s i - p₀‖ ^ 2 = 1 - ‖p₀‖ ^ 2 := by linarith
  rw [affineProjectionRadius_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- When `2 ≤ k`, `s` is injective, and all `s i` are unit vectors, `affineProjectionRadius s hk`
is strictly positive. -/
theorem affineProjectionRadius_pos {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) :
    0 < affineProjectionRadius s hk := by
  by_contra! hle
  have hzero : affineProjectionRadius s hk = 0 :=
    le_antisymm hle (Real.sqrt_nonneg _)
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h0 : s i₀ - affineProjectionCenter s hk = 0 := by
    rw [← norm_eq_zero, norm_sub_affineProjectionCenter hk hs_norm i₀, hzero]
  have h1 : s i₁ - affineProjectionCenter s hk = 0 := by
    rw [← norm_eq_zero, norm_sub_affineProjectionCenter hk hs_norm i₁, hzero]
  have heq : s i₀ = s i₁ := by
    rw [sub_eq_zero.mp h0, sub_eq_zero.mp h1]
  have hij : i₀ = i₁ := hs_inj heq
  simp [i₀, i₁, Fin.ext_iff] at hij

/-- `affineProjectionRadius s hk` is always at most `1`. -/
theorem affineProjectionRadius_le_one {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    affineProjectionRadius s hk ≤ 1 := by
  rw [affineProjectionRadius_def]
  calc
    Real.sqrt (1 - ‖affineProjectionCenter s hk‖ ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖affineProjectionCenter s hk‖])
    _ = 1 := Real.sqrt_one

/-- Normalized projection of `s` onto the unit sphere of `vectorSpan ℝ (Set.range s)`. -/
noncomputable def orthUnitSphereMap {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    Fin k → vectorSpan ℝ (Set.range s) :=
  fun i ↦ (affineProjectionRadius s hk)⁻¹ •
    ⟨s i - affineProjectionCenter s hk, sub_affineProjectionCenter_mem_vectorSpan s hk i⟩

/-- Definitional expansion of `orthUnitSphereMap`. -/
theorem orthUnitSphereMap_def {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    orthUnitSphereMap s hk = fun i ↦ (affineProjectionRadius s hk)⁻¹ •
      ⟨s i - affineProjectionCenter s hk, sub_affineProjectionCenter_mem_vectorSpan s hk i⟩ := by
  rfl

/-- Ambient Euclidean coordinates of `orthUnitSphereMap s hk i`. -/
@[simp, grind =]
theorem coe_orthUnitSphereMap {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) (i : Fin k) :
    ((orthUnitSphereMap s hk i : vectorSpan ℝ (Set.range s)) :
      EuclideanSpace ℝ (Fin d)) =
      (affineProjectionRadius s hk)⁻¹ • (s i - affineProjectionCenter s hk) := by
  rfl

/-- Every vector `orthUnitSphereMap s hk i` is a unit vector in `vectorSpan ℝ (Set.range s)`. -/
theorem norm_orthUnitSphereMap {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) (i : Fin k) :
    ‖orthUnitSphereMap s hk i‖ = 1 := by
  have hpos : 0 < affineProjectionRadius s hk := affineProjectionRadius_pos hk hs_inj hs_norm
  rw [← Submodule.norm_coe, coe_orthUnitSphereMap, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), norm_sub_affineProjectionCenter hk hs_norm i,
    inv_mul_cancel₀ hpos.ne']

/-- `orthUnitSphereMap s hk` is injective whenever `s` is injective on unit vectors and `2 ≤ k`. -/
theorem orthUnitSphereMap_injective {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) :
    Function.Injective (orthUnitSphereMap s hk) := by
  intro i j hij
  have hcoe := congrArg Subtype.val hij
  simp only [coe_orthUnitSphereMap] at hcoe
  have hpos : 0 < affineProjectionRadius s hk := affineProjectionRadius_pos hk hs_inj hs_norm
  have hsub : s i - affineProjectionCenter s hk = s j - affineProjectionCenter s hk :=
    smul_right_injective _ (inv_ne_zero hpos.ne') hcoe
  exact hs_inj (sub_left_inj.mp hsub)

/-- Affine-orthogonal decomposition
`s i = affineProjectionCenter s hk + affineProjectionRadius s hk • orthUnitSphereMap s hk i`. -/
theorem eq_affineProjectionCenter_add_smul_orthUnitSphereMap {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) (i : Fin k) :
    s i = affineProjectionCenter s hk +
      affineProjectionRadius s hk •
        (orthUnitSphereMap s hk i : EuclideanSpace ℝ (Fin d)) := by
  have hpos : 0 < affineProjectionRadius s hk := affineProjectionRadius_pos hk hs_inj hs_norm
  rw [coe_orthUnitSphereMap, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

/-- The swap vectors of `orthUnitSphereMap s hk` span `vectorSpan ℝ (Set.range s)`, without
assuming `0 ∈ convexHull ℝ (Set.range s)`. -/
theorem span_swapVec_orthUnitSphereMap_eq_top {k r d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) :
    Submodule.span ℝ
      (swapVec (orthUnitSphereMap s hk) '' (swapDiffSet k r : Set (Fin k → ℤ))) = ⊤ := by
  classical
  let u := orthUnitSphereMap s hk
  let R := affineProjectionRadius s hk
  let V : Submodule ℝ (vectorSpan ℝ (Set.range s)) :=
    Submodule.span ℝ (swapVec u '' (swapDiffSet k r : Set (Fin k → ℤ)))
  have hdiff : ∀ i j : Fin k, u i - u j ∈ V := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [sub_self] using V.zero_mem
    · rw [← swapVec_single_sub_single u i j]
      exact Submodule.subset_span
        (Set.mem_image_of_mem _ (single_sub_single_mem_swapDiffSet hr hij))
  have hW₀_le : vectorSpan ℝ (Set.range s) ≤ V.map (vectorSpan ℝ (Set.range s)).subtype := by
    nth_rw 1 [vectorSpan_range_eq_span_range_vsub_right ℝ s ⟨0, by omega⟩]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨R • (u i - u ⟨0, by omega⟩), V.smul_mem R (hdiff i ⟨0, by omega⟩), ?_⟩
    simp only [Submodule.coe_subtype, Submodule.coe_smul_of_tower, Submodule.coe_sub, vsub_eq_sub,
      smul_sub]
    have hsi := eq_affineProjectionCenter_add_smul_orthUnitSphereMap hk hs_inj hs_norm i
    have hs0 := eq_affineProjectionCenter_add_smul_orthUnitSphereMap hk hs_inj hs_norm ⟨0, by omega⟩
    rw [hsi, hs0]
    abel
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, hwV, hweq⟩ := hW₀_le v.2
  have hwv : w = v := Subtype.ext hweq
  rwa [← hwv]

/-- When `0 ∈ convexHull ℝ (Set.range s)`, the affine projection center vanishes. -/
theorem affineProjectionCenter_eq_zero_of_zero_mem_convexHull {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range s)) :
    affineProjectionCenter s hk = 0 := by
  rw [convexHull_range_eq_exists_affineCombination] at hzero
  obtain ⟨t, w, _, hw₁, hcomb⟩ := hzero
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hcomb
  have hs0 : s ⟨0, by omega⟩ = ∑ i ∈ t, w i • (s ⟨0, by omega⟩ - s i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul, hcomb, sub_zero]
  have hmem : s ⟨0, by omega⟩ ∈ vectorSpan ℝ (Set.range s) := by
    rw [hs0]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _))
  rw [affineProjectionCenter_def, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]

/-- When `0 ∈ convexHull ℝ (Set.range s)`, the affine projection radius equals `1`. -/
theorem affineProjectionRadius_eq_one_of_zero_mem_convexHull {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range s)) :
    affineProjectionRadius s hk = 1 := by
  rw [affineProjectionRadius_def, affineProjectionCenter_eq_zero_of_zero_mem_convexHull hk hzero]
  norm_num

/-- When `0 ∈ convexHull ℝ (Set.range s)`, the reduced map `orthUnitSphereMap s hk` also
contains `0` in its convex hull inside `vectorSpan ℝ (Set.range s)`. -/
theorem zero_mem_convexHull_orthUnitSphereMap {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range s)) :
    (0 : vectorSpan ℝ (Set.range s)) ∈ convexHull ℝ (Set.range (orthUnitSphereMap s hk)) := by
  have hp₀ : affineProjectionCenter s hk = 0 :=
    affineProjectionCenter_eq_zero_of_zero_mem_convexHull hk hzero
  have hR : affineProjectionRadius s hk = 1 :=
    affineProjectionRadius_eq_one_of_zero_mem_convexHull hk hzero
  have hval : ∀ i, ((orthUnitSphereMap s hk i : vectorSpan ℝ (Set.range s)) :
      EuclideanSpace ℝ (Fin d)) = s i := by
    intro i
    simp [coe_orthUnitSphereMap, hp₀, hR]
  rw [convexHull_range_eq_exists_affineCombination] at hzero ⊢
  obtain ⟨t, w, hw₀, hw₁, hcomb⟩ := hzero
  refine ⟨t, w, hw₀, hw₁, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hcomb ⊢
  apply Subtype.ext
  simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, hval]
  exact hcomb

/-- Canonical linear isometry equivalence between `vectorSpan ℝ (Set.range s)` and
`EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ (Set.range s))))` via
`stdOrthonormalBasis`. -/
noncomputable def vectorSpanEquiv {k d : ℕ} (s : Fin k → EuclideanSpace ℝ (Fin d)) :
    vectorSpan ℝ (Set.range s) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ (Set.range s)))) :=
  (stdOrthonormalBasis ℝ (vectorSpan ℝ (Set.range s))).repr

/-- Definitional expansion of `vectorSpanEquiv`. -/
theorem vectorSpanEquiv_def {k d : ℕ} (s : Fin k → EuclideanSpace ℝ (Fin d)) :
    vectorSpanEquiv s = (stdOrthonormalBasis ℝ (vectorSpan ℝ (Set.range s))).repr := by
  rfl

/-- Projected unit-sphere color palette in standard Euclidean space
`EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ (Set.range s))))`. -/
noncomputable def projectedSpherePalette {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    Fin k → EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ (Set.range s)))) :=
  fun i ↦ vectorSpanEquiv s (orthUnitSphereMap s hk i)

/-- Definitional expansion of `projectedSpherePalette`. -/
theorem projectedSpherePalette_def {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) :
    projectedSpherePalette s hk = fun i ↦ vectorSpanEquiv s (orthUnitSphereMap s hk i) := by
  rfl

/-- Pointwise evaluation of `projectedSpherePalette`. -/
theorem projectedSpherePalette_apply {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k) (i : Fin k) :
    projectedSpherePalette s hk i = vectorSpanEquiv s (orthUnitSphereMap s hk i) := by
  rfl

/-- Every vector in `projectedSpherePalette s hk` has unit norm whenever `s` is injective on unit
vectors and `2 ≤ k`. -/
theorem norm_projectedSpherePalette {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) (i : Fin k) :
    ‖projectedSpherePalette s hk i‖ = 1 := by
  rw [projectedSpherePalette_apply, LinearIsometryEquiv.norm_map,
    norm_orthUnitSphereMap hk hs_inj hs_norm i]

/-- `projectedSpherePalette s hk` is injective whenever `s` is injective on unit vectors and
`2 ≤ k`. -/
theorem projectedSpherePalette_injective {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) :
    Function.Injective (projectedSpherePalette s hk) := by
  exact (vectorSpanEquiv s).injective.comp (orthUnitSphereMap_injective hk hs_inj hs_norm)

/-- The swap vectors of `projectedSpherePalette s hk` span the reduced Euclidean space. -/
theorem span_swapVec_projectedSpherePalette_eq_top {k r d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1) :
    Submodule.span ℝ
      (swapVec (projectedSpherePalette s hk) '' (swapDiffSet k r : Set (Fin k → ℤ))) = ⊤ := by
  let f : vectorSpan ℝ (Set.range s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ (Set.range s)))) :=
    (vectorSpanEquiv s).toLinearMap
  have himg : swapVec (projectedSpherePalette s hk) '' (swapDiffSet k r : Set (Fin k → ℤ)) =
      f '' (swapVec (orthUnitSphereMap s hk) '' (swapDiffSet k r : Set (Fin k → ℤ))) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun x _ ↦ ?_
    have hcomp : projectedSpherePalette s hk = f ∘ orthUnitSphereMap s hk := by
      ext i
      rfl
    rw [hcomp]
    exact (map_swapVec f (orthUnitSphereMap s hk) x).symm
  rw [himg, ← Submodule.map_span, span_swapVec_orthUnitSphereMap_eq_top hk hr hs_inj hs_norm,
    Submodule.map_top, LinearMap.range_eq_top.mpr (vectorSpanEquiv s).surjective]

/-- When `0 ∈ convexHull ℝ (Set.range s)`, `projectedSpherePalette s hk` also contains `0` in its
convex hull. -/
theorem zero_mem_convexHull_projectedSpherePalette {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range s)) :
    (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ (Set.range s))))) ∈
      convexHull ℝ (Set.range (projectedSpherePalette s hk)) := by
  have horth := zero_mem_convexHull_orthUnitSphereMap hk hzero
  rw [convexHull_range_eq_exists_affineCombination] at horth ⊢
  obtain ⟨t, w, hw₀, hw₁, hcomb⟩ := horth
  refine ⟨t, w, hw₀, hw₁, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁] at hcomb ⊢
  simp_rw [projectedSpherePalette_apply, ← map_smul, ← map_sum, hcomb, map_zero]

/-- Orthogonal-Pythagoras identity decomposing the squared norm of an edge-color sum into its
component along `affineProjectionCenter s hk` and its component along `projectedSpherePalette`. -/
theorem norm_sq_sum_palette_eq {ι : Type*} {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1)
    (col : ι → Fin k) (A : Finset ι) :
    ‖∑ e ∈ A, s (col e)‖ ^ 2 =
      ((A.card : ℝ) * ‖affineProjectionCenter s hk‖) ^ 2 +
        (affineProjectionRadius s hk *
          ‖∑ e ∈ A, projectedSpherePalette s hk (col e)‖) ^ 2 := by
  let p₀ := affineProjectionCenter s hk
  let R := affineProjectionRadius s hk
  let u := orthUnitSphereMap s hk
  let S_u : vectorSpan ℝ (Set.range s) := ∑ e ∈ A, u (col e)
  have hR_pos : 0 < R := affineProjectionRadius_pos hk hs_inj hs_norm
  have hsum : ∑ e ∈ A, s (col e) =
      (A.card : ℝ) • p₀ + R • (S_u : EuclideanSpace ℝ (Fin d)) := by
    calc
      ∑ e ∈ A, s (col e) =
          ∑ e ∈ A, (p₀ + R • (u (col e) : EuclideanSpace ℝ (Fin d))) :=
        Finset.sum_congr rfl fun e _ ↦
          eq_affineProjectionCenter_add_smul_orthUnitSphereMap hk hs_inj hs_norm (col e)
      _ = (∑ _e ∈ A, p₀) + ∑ e ∈ A, R • (u (col e) : EuclideanSpace ℝ (Fin d)) :=
        Finset.sum_add_distrib
      _ = (A.card : ℝ) • p₀ + R • (S_u : EuclideanSpace ℝ (Fin d)) := by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul, ← Finset.smul_sum, Submodule.coe_sum]
  have horth_base : ⟪(S_u : EuclideanSpace ℝ (Fin d)), p₀⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (affineProjectionCenter_mem_orthogonal s hk) _ S_u.2
  have horth : ⟪(A.card : ℝ) • p₀, R • (S_u : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm _ p₀, horth_base,
      mul_zero, mul_zero]
  have hpyth : ‖(A.card : ℝ) • p₀ + R • (S_u : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      ‖(A.card : ℝ) • p₀‖ ^ 2 + ‖R • (S_u : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hnorm₀ : ‖(A.card : ℝ) • p₀‖ = (A.card : ℝ) * ‖p₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hnorm_proj : ‖∑ e ∈ A, projectedSpherePalette s hk (col e)‖ = ‖S_u‖ := by
    have hmap : ∑ e ∈ A, projectedSpherePalette s hk (col e) = vectorSpanEquiv s S_u := by
      simp only [S_u, u, projectedSpherePalette_apply, map_sum]
    rw [hmap, LinearIsometryEquiv.norm_map]
  have hnorm₁ : ‖R • (S_u : EuclideanSpace ℝ (Fin d))‖ =
      R * ‖∑ e ∈ A, projectedSpherePalette s hk (col e)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR_pos.le, Submodule.norm_coe, hnorm_proj]
  rw [hsum, hpyth, hnorm₀, hnorm₁]

/-- When `0 ∈ convexHull ℝ (Set.range s)`, the norm of any edge-color sum under `s` equals its
norm under `projectedSpherePalette s hk`. -/
theorem norm_sum_palette_eq_of_zero_mem_convexHull {ι : Type*} {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range s))
    (col : ι → Fin k) (A : Finset ι) :
    ‖∑ e ∈ A, s (col e)‖ = ‖∑ e ∈ A, projectedSpherePalette s hk (col e)‖ := by
  have hsq := norm_sq_sum_palette_eq hk hs_inj hs_norm col A
  rw [affineProjectionCenter_eq_zero_of_zero_mem_convexHull hk hzero,
    affineProjectionRadius_eq_one_of_zero_mem_convexHull hk hzero,
    norm_zero, mul_zero, zero_pow two_ne_zero, zero_add, one_mul] at hsq
  nlinarith [norm_nonneg (∑ e ∈ A, s (col e)),
    norm_nonneg (∑ e ∈ A, projectedSpherePalette s hk (col e))]

/-- Upper bound `‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖ ≤ α / R` induced by
`‖∑ e ∈ E_top, s (col e)‖ ≤ α`. -/
theorem norm_sum_projectedSpherePalette_le {ι : Type*} {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1)
    {col : ι → Fin k} {E_top : Finset ι} {α : ℝ}
    (hα : ‖∑ e ∈ E_top, s (col e)‖ ≤ α) :
    ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖ ≤
      α / affineProjectionRadius s hk := by
  have hR_pos : 0 < affineProjectionRadius s hk := affineProjectionRadius_pos hk hs_inj hs_norm
  have hα_nn : 0 ≤ α := (norm_nonneg _).trans hα
  have hsq : ‖∑ e ∈ E_top, s (col e)‖ ^ 2 ≤ α ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hα 2
  rw [norm_sq_sum_palette_eq hk hs_inj hs_norm col E_top] at hsq
  have hprod_nn : 0 ≤ affineProjectionRadius s hk *
      ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖ :=
    mul_nonneg hR_pos.le (norm_nonneg _)
  have hprod_le : affineProjectionRadius s hk *
      ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖ ≤ α := by
    nlinarith [sq_nonneg ((E_top.card : ℝ) * ‖affineProjectionCenter s hk‖)]
  exact (le_div_iff₀' hR_pos).mpr hprod_le

/-- Effective discrepancy parameter for the projected palette, positive whenever `0 < α` and
preserving the `2 * α / n` bound under orthogonal-Pythagoras reconstruction. -/
noncomputable def projectedDiscrepancyBound {ι : Type*} {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k)
    (col : ι → Fin k) (E_top : Finset ι) (α : ℝ) : ℝ :=
  max ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖
    (α / (2 * affineProjectionRadius s hk))

/-- Definitional expansion of `projectedDiscrepancyBound`. -/
theorem projectedDiscrepancyBound_def {ι : Type*} {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k)
    (col : ι → Fin k) (E_top : Finset ι) (α : ℝ) :
    projectedDiscrepancyBound s hk col E_top α =
      max ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖
        (α / (2 * affineProjectionRadius s hk)) := by
  rfl

/-- `projectedDiscrepancyBound` is strictly positive whenever `0 < α`. -/
theorem projectedDiscrepancyBound_pos {ι : Type*} {k d : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1)
    (col : ι → Fin k) (E_top : Finset ι) {α : ℝ} (hα : 0 < α) :
    0 < projectedDiscrepancyBound s hk col E_top α := by
  have hR : 0 < affineProjectionRadius s hk := affineProjectionRadius_pos hk hs_inj hs_norm
  rw [projectedDiscrepancyBound_def]
  exact lt_of_lt_of_le (div_pos hα (mul_pos two_pos hR)) (le_max_right _ _)

/-- The projected edge-color sum on `E_top` has norm at most `projectedDiscrepancyBound`. -/
theorem norm_sum_projectedSpherePalette_le_projectedDiscrepancyBound {ι : Type*} {k d : ℕ}
    (s : Fin k → EuclideanSpace ℝ (Fin d)) (hk : 2 ≤ k)
    (col : ι → Fin k) (E_top : Finset ι) (α : ℝ) :
    ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖ ≤
      projectedDiscrepancyBound s hk col E_top α := by
  rw [projectedDiscrepancyBound_def]
  exact le_max_left _ _

/-- Orthogonal-Pythagoras transfer: a discrepancy bound with `projectedDiscrepancyBound` on the
projected palette implies the discrepancy bound `C' + 2 * α / n` on the original palette `s`. -/
theorem norm_sum_palette_le_of_projected_bound {ι : Type*} {k d n : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1)
    {col : ι → Fin k} {E_top E_F : Finset ι} {α C' : ℝ}
    (hn : 1 ≤ n) (hcard : (E_F.card : ℝ) * (n : ℝ) ≤ (E_top.card : ℝ))
    (hα : ‖∑ e ∈ E_top, s (col e)‖ ≤ α) (hC' : 0 ≤ C')
    (hF : ‖∑ e ∈ E_F, projectedSpherePalette s hk (col e)‖ ≤
      C' + 2 * projectedDiscrepancyBound s hk col E_top α / (n : ℝ)) :
    ‖∑ e ∈ E_F, s (col e)‖ ≤ C' + 2 * α / (n : ℝ) := by
  let p₀ := affineProjectionCenter s hk
  let R := affineProjectionRadius s hk
  have hR_pos : 0 < R := affineProjectionRadius_pos hk hs_inj hs_norm
  have hR_le : R ≤ 1 := affineProjectionRadius_le_one s hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hα_nn : 0 ≤ α := (norm_nonneg _).trans hα
  let a₀ : ℝ := (E_top.card : ℝ) * ‖p₀‖
  let a₁ : ℝ := R * ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖
  have ha₀_nn : 0 ≤ a₀ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have ha₁_nn : 0 ≤ a₁ := mul_nonneg hR_pos.le (norm_nonneg _)
  have hpyth_top : a₀ ^ 2 + a₁ ^ 2 ≤ α ^ 2 := by
    rw [← norm_sq_sum_palette_eq hk hs_inj hs_norm col E_top]
    exact pow_le_pow_left₀ (norm_nonneg _) hα 2
  have ha₁_le : a₁ ≤ α := by nlinarith [sq_nonneg a₀]
  let b₁ : ℝ := max a₁ (α / 2)
  have hb₁_nn : 0 ≤ b₁ := le_trans ha₁_nn (le_max_left _ _)
  have hb₁_le : b₁ ≤ α := max_le ha₁_le (by linarith)
  have hquad_b₁ : a₀ ^ 2 + 4 * b₁ ^ 2 ≤ 4 * α ^ 2 := by
    rcases le_total (α / 2) a₁ with hcase | hcase
    · have hb : b₁ = a₁ := max_eq_left hcase
      rw [hb]
      nlinarith [sq_nonneg a₀]
    · have hb : b₁ = α / 2 := max_eq_right hcase
      rw [hb]
      nlinarith [sq_nonneg a₁]
  have hR_max : R * projectedDiscrepancyBound s hk col E_top α = b₁ := by
    rw [projectedDiscrepancyBound_def, mul_max_of_nonneg _ _ hR_pos.le]
    congr 1
    have hR_ne : affineProjectionRadius s hk ≠ 0 := hR_pos.ne'
    dsimp only [R]
    field_simp
  have hF₀ : (E_F.card : ℝ) * ‖p₀‖ ≤ a₀ / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    calc
      (E_F.card : ℝ) * ‖p₀‖ * (n : ℝ) = ((E_F.card : ℝ) * (n : ℝ)) * ‖p₀‖ := by ring
      _ ≤ (E_top.card : ℝ) * ‖p₀‖ := mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  have hF₁ : R * ‖∑ e ∈ E_F, projectedSpherePalette s hk (col e)‖ ≤
      C' + 2 * b₁ / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hF hR_pos.le
    calc
      R * ‖∑ e ∈ E_F, projectedSpherePalette s hk (col e)‖ ≤
          R * (C' + 2 * projectedDiscrepancyBound s hk col E_top α / (n : ℝ)) := hmul
      _ = R * C' + 2 * (R * projectedDiscrepancyBound s hk col E_top α) / (n : ℝ) := by ring
      _ = R * C' + 2 * b₁ / (n : ℝ) := by rw [hR_max]
      _ ≤ 1 * C' + 2 * b₁ / (n : ℝ) := by gcongr
      _ = C' + 2 * b₁ / (n : ℝ) := by ring
  have hsq_F : ‖∑ e ∈ E_F, s (col e)‖ ^ 2 ≤
      (a₀ / (n : ℝ)) ^ 2 + (C' + 2 * b₁ / (n : ℝ)) ^ 2 := by
    rw [norm_sq_sum_palette_eq hk hs_inj hs_norm col E_F]
    have hnn₀ : 0 ≤ (E_F.card : ℝ) * ‖p₀‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hnn₁ : 0 ≤ R * ‖∑ e ∈ E_F, projectedSpherePalette s hk (col e)‖ :=
      mul_nonneg hR_pos.le (norm_nonneg _)
    gcongr
  have hsq_rhs : (a₀ / (n : ℝ)) ^ 2 + (C' + 2 * b₁ / (n : ℝ)) ^ 2 ≤
      (C' + 2 * α / (n : ℝ)) ^ 2 := by
    have hn_sq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hnum : a₀ ^ 2 + ((n : ℝ) * C' + 2 * b₁) ^ 2 ≤ ((n : ℝ) * C' + 2 * α) ^ 2 := by
      have hmid : 4 * (n : ℝ) * C' * b₁ ≤ 4 * (n : ℝ) * C' * α :=
        mul_le_mul_of_nonneg_left hb₁_le (by positivity)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hn_sq_pos.le
    have hlhs_eq : (a₀ ^ 2 + ((n : ℝ) * C' + 2 * b₁) ^ 2) / (n : ℝ) ^ 2 =
        (a₀ / (n : ℝ)) ^ 2 + (C' + 2 * b₁ / (n : ℝ)) ^ 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    have hrhs_eq : ((n : ℝ) * C' + 2 * α) ^ 2 / (n : ℝ) ^ 2 = (C' + 2 * α / (n : ℝ)) ^ 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    rwa [hlhs_eq, hrhs_eq] at hdiv
  have htot := hsq_F.trans hsq_rhs
  have hrhs_nn : 0 ≤ C' + 2 * α / (n : ℝ) := by positivity
  nlinarith [norm_nonneg (∑ e ∈ E_F, s (col e))]

/-- Direct-norm corollary of `norm_sum_palette_le_of_projected_bound` when the projected bound is
stated directly in terms of `‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖`. -/
theorem norm_sum_palette_le_of_projected_norm_bound {ι : Type*} {k d n : ℕ}
    {s : Fin k → EuclideanSpace ℝ (Fin d)} (hk : 2 ≤ k)
    (hs_inj : Function.Injective s) (hs_norm : ∀ i, ‖s i‖ = 1)
    {col : ι → Fin k} {E_top E_F : Finset ι} {α C' : ℝ}
    (hn : 1 ≤ n) (hcard : (E_F.card : ℝ) * (n : ℝ) ≤ (E_top.card : ℝ))
    (hα : ‖∑ e ∈ E_top, s (col e)‖ ≤ α) (hC' : 0 ≤ C')
    (hF : ‖∑ e ∈ E_F, projectedSpherePalette s hk (col e)‖ ≤
      C' + 2 * ‖∑ e ∈ E_top, projectedSpherePalette s hk (col e)‖ / (n : ℝ)) :
    ‖∑ e ∈ E_F, s (col e)‖ ≤ C' + 2 * α / (n : ℝ) := by
  have hle := norm_sum_projectedSpherePalette_le_projectedDiscrepancyBound s hk col E_top α
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine norm_sum_palette_le_of_projected_bound hk hs_inj hs_norm hn hcard hα hC' (hF.trans ?_)
  gcongr

end Papers.arxiv_2601_18789
