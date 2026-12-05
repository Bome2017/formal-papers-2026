module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_18342.Defs

/-!
# Control Near Degenerate Directions

Face reduction, oblique projection onto `(A d)ᗮ` along a degenerate direction `d ∈ N₀`, the
pointwise trapping condition, permanent trapping under a lower-dimensional cycling bound, and the
finite-cover trapping corollary, following Section 3.2 of Tobias Harks, *A Robust Perceptron
Cycling Theorem and Applications* (`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».degenerateFace`, `Papers.«arxiv-2609.18342».orthSubspace`,
  `Papers.«arxiv-2609.18342».obliqueCoord`, `Papers.«arxiv-2609.18342».obliqueResidual`,
  `Papers.«arxiv-2609.18342».obliqueResidualSub`: oblique decomposition `E = span {d} ⊕ (A d)ᗮ`.
* `Papers.«arxiv-2609.18342».reducedFace`, `Papers.«arxiv-2609.18342».reducedOperator`:
  lower-dimensional face and projected coercive operator on `(A d)ᗮ`.
* `Papers.«arxiv-2609.18342».obliqueCoord_eq_and_isApproxTrajectorySegment_reduced`: reduction
  lemma preserving `B`-optimality on `(A d)ᗮ`.
* `Papers.«arxiv-2609.18342».degenerateScoreGap`,
  `Papers.«arxiv-2609.18342».mem_degenerateFace_of_trapping_cond`: pointwise trapping condition.
* `Papers.«arxiv-2609.18342».trappingEta`, `Papers.«arxiv-2609.18342».trappingThreshold`,
  `Papers.«arxiv-2609.18342».exists_cone_radius`,
  `Papers.«arxiv-2609.18342».permanent_trapping`: permanent trapping near a degenerate direction.
* `Papers.«arxiv-2609.18342».exists_finite_cover_trapping`: uniform finite-cover entrance bound
  on a proper open neighborhood of `N₀` in the unit sphere.

## Source correspondence

Formalized from Section 3.2 of `arXiv:2609.18342v2`:
* `\label{lem:reduction}`: `obliqueCoord_eq_and_isApproxTrajectorySegment_reduced`
* `\label{lem:trapping-condition}`: `degenerateScoreGap`, `mem_degenerateFace_of_trapping_cond`
* `\label{prop:trapping}`: `trappingEta`, `trappingThreshold`, `exists_cone_radius`,
  `permanent_trapping`
* `\label{cor:finite-cover}`: `exists_finite_cover_trapping`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_18342

section DegenerateControl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The degenerate face `F_d := minimizingUpdates U A d` associated with a direction `d`. -/
noncomputable def degenerateFace (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) : Finset E :=
  minimizingUpdates U A d

theorem degenerateFace_def (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) :
    degenerateFace U A d = minimizingUpdates U A d := by
  unfold degenerateFace; rfl

@[simp, grind =] theorem degenerateFace_eq (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) :
    degenerateFace U A d = minimizingUpdates U A d := by
  unfold degenerateFace; rfl

/-- For `d ∈ degenerateDirections U A`, `u ∈ degenerateFace U A d ↔ u ∈ U ∧ ⟪A d, u⟫_ℝ = 0`. -/
theorem mem_degenerateFace_iff_inner_eq_zero {U : Finset E} {A : E →ₗ[ℝ] E} {d u : E}
    (hd : d ∈ degenerateDirections U A) : u ∈ degenerateFace U A d ↔ u ∈ U ∧ ⟪A d, u⟫_ℝ = 0 := by
  have hmin : minLinearScore U (A d) = 0 := by
    have hH := (mem_degenerateDirections_iff.mp hd).2; rw [perceptronLyapunov_def] at hH; linarith
  rw [degenerateFace_def, mem_minimizingUpdates_iff, hmin]

/-- For `d ∈ degenerateDirections U A`, every `u ∈ U` satisfies `0 ≤ ⟪A d, u⟫_ℝ`. -/
theorem inner_nonneg_of_mem_degenerateDirections {U : Finset E} {A : E →ₗ[ℝ] E} {d u : E}
    (hd : d ∈ degenerateDirections U A) (hu : u ∈ U) : 0 ≤ ⟪A d, u⟫_ℝ := by
  have hmin : minLinearScore U (A d) = 0 := by
    have hH := (mem_degenerateDirections_iff.mp hd).2; rw [perceptronLyapunov_def] at hH; linarith
  exact hmin ▸ minLinearScore_le_inner hu (A d)

/-- The orthogonal hyperplane `H_d := (ℝ ∙ A d)ᗮ` of vectors orthogonal to `A d`. -/
noncomputable def orthSubspace (A : E →ₗ[ℝ] E) (d : E) : Submodule ℝ E := (ℝ ∙ A d)ᗮ

theorem orthSubspace_def (A : E →ₗ[ℝ] E) (d : E) : orthSubspace A d = (ℝ ∙ A d)ᗮ := by
  unfold orthSubspace; rfl

@[simp, grind =] theorem mem_orthSubspace_iff {A : E →ₗ[ℝ] E} {d y : E} :
    y ∈ orthSubspace A d ↔ ⟪A d, y⟫_ℝ = 0 := by
  rw [orthSubspace_def]; exact Submodule.mem_orthogonal_singleton_iff_inner_right

/-- `orthSubspace A d` has codimension `1` when `A` is coercive and `d ≠ 0`. -/
theorem finrank_orthSubspace_add_one [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) {d : E} (hd : d ≠ 0) :
    Module.finrank ℝ (orthSubspace A d) + 1 = Module.finrank ℝ E := by
  rw [orthSubspace_def]
  have hAd_ne : A d ≠ 0 := fun h0 ↦ hd (hA.injective (by simpa using h0))
  have hsum := (ℝ ∙ A d).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hAd_ne, add_comm] at hsum; exact hsum

/-- Oblique coordinate `α(z) = ⟪A d, z⟫_ℝ / ⟪A d, d⟫_ℝ` along `d` parallel to `orthSubspace A d`. -/
noncomputable def obliqueCoord (A : E →ₗ[ℝ] E) (d z : E) : ℝ := ⟪A d, z⟫_ℝ / ⟪A d, d⟫_ℝ

theorem obliqueCoord_def (A : E →ₗ[ℝ] E) (d z : E) :
    obliqueCoord A d z = ⟪A d, z⟫_ℝ / ⟪A d, d⟫_ℝ := by
  unfold obliqueCoord; rfl

@[simp, grind =] theorem obliqueCoord_apply (A : E →ₗ[ℝ] E) (d z : E) :
    obliqueCoord A d z = ⟪A d, z⟫_ℝ / ⟪A d, d⟫_ℝ := by
  unfold obliqueCoord; rfl

/-- `obliqueCoord A d` is additive. -/
theorem obliqueCoord_add (A : E →ₗ[ℝ] E) (d z₁ z₂ : E) :
    obliqueCoord A d (z₁ + z₂) = obliqueCoord A d z₁ + obliqueCoord A d z₂ := by
  rw [obliqueCoord_def, obliqueCoord_def, obliqueCoord_def, inner_add_right, add_div]

/-- `obliqueCoord A d` is homogeneous under scalar multiplication. -/
theorem obliqueCoord_smul (A : E →ₗ[ℝ] E) (d : E) (t : ℝ) (z : E) :
    obliqueCoord A d (t • z) = t * obliqueCoord A d z := by
  rw [obliqueCoord_def, obliqueCoord_def, real_inner_smul_right, mul_div_assoc]

/-- `obliqueCoord A d d = 1` when `A` is coercive and `d ≠ 0`. -/
theorem obliqueCoord_self {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E} (hd : d ≠ 0) :
    obliqueCoord A d d = 1 := by
  rw [obliqueCoord_def]; exact div_self (hA.inner_pos hd).ne'

/-- `obliqueCoord A d y = 0` for every `y ∈ orthSubspace A d`. -/
theorem obliqueCoord_of_mem_orthSubspace {A : E →ₗ[ℝ] E} {d y : E} (hy : y ∈ orthSubspace A d) :
    obliqueCoord A d y = 0 := by rw [obliqueCoord_def, mem_orthSubspace_iff.mp hy, zero_div]

/-- Continuity of `obliqueCoord A d`. -/
theorem continuous_obliqueCoord (A : E →ₗ[ℝ] E) (d : E) : Continuous (obliqueCoord A d) := by
  unfold obliqueCoord; exact (continuous_const.inner (𝕜 := ℝ) continuous_id).div_const _

/-- Oblique residual `y(z) = z - obliqueCoord A d z • d` in `orthSubspace A d`. -/
noncomputable def obliqueResidual (A : E →ₗ[ℝ] E) (d z : E) : E := z - obliqueCoord A d z • d

theorem obliqueResidual_def (A : E →ₗ[ℝ] E) (d z : E) :
    obliqueResidual A d z = z - obliqueCoord A d z • d := by
  unfold obliqueResidual; rfl

@[simp, grind =] theorem obliqueResidual_apply (A : E →ₗ[ℝ] E) (d z : E) :
    obliqueResidual A d z = z - obliqueCoord A d z • d := by
  unfold obliqueResidual; rfl

/-- The oblique residual lies in `orthSubspace A d` whenever `A` is coercive and `d ≠ 0`. -/
theorem obliqueResidual_mem_orthSubspace {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A)
    {d : E} (hd : d ≠ 0) (z : E) : obliqueResidual A d z ∈ orthSubspace A d := by
  rw [mem_orthSubspace_iff, obliqueResidual_def, inner_sub_right, real_inner_smul_right,
    obliqueCoord_def, div_mul_cancel₀ _ (hA.inner_pos hd).ne', sub_self]

/-- Reconstruction `z = obliqueCoord A d z • d + obliqueResidual A d z`. -/
theorem eq_obliqueCoord_smul_add_obliqueResidual (A : E →ₗ[ℝ] E) (d z : E) :
    z = obliqueCoord A d z • d + obliqueResidual A d z := by
  rw [obliqueResidual_def, add_sub_cancel]

/-- Uniqueness of the oblique decomposition `z = α • d + y` with `y ∈ orthSubspace A d`. -/
theorem oblique_decomp_unique {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E} (hd : d ≠ 0)
    {z y : E} {α : ℝ} (hy : y ∈ orthSubspace A d) (hz : z = α • d + y) :
    α = obliqueCoord A d z ∧ y = obliqueResidual A d z := by
  have hα : obliqueCoord A d z = α := by
    rw [hz, obliqueCoord_add, obliqueCoord_smul, obliqueCoord_self hA hd,
      obliqueCoord_of_mem_orthSubspace hy, mul_one, add_zero]
  exact ⟨hα.symm, by rw [obliqueResidual_def, hα, hz, add_sub_cancel_left]⟩

/-- `obliqueResidual A d` is additive. -/
theorem obliqueResidual_add (A : E →ₗ[ℝ] E) (d z₁ z₂ : E) :
    obliqueResidual A d (z₁ + z₂) = obliqueResidual A d z₁ + obliqueResidual A d z₂ := by
  rw [obliqueResidual_def, obliqueResidual_def, obliqueResidual_def, obliqueCoord_add, add_smul]
  abel

/-- `obliqueResidual A d` is homogeneous under scalar multiplication. -/
theorem obliqueResidual_smul (A : E →ₗ[ℝ] E) (d : E) (t : ℝ) (z : E) :
    obliqueResidual A d (t • z) = t • obliqueResidual A d z := by
  rw [obliqueResidual_def, obliqueResidual_def, obliqueCoord_smul, smul_sub, mul_smul]

/-- `obliqueResidual A d d = 0` when `A` is coercive and `d ≠ 0`. -/
theorem obliqueResidual_self {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E} (hd : d ≠ 0) :
    obliqueResidual A d d = 0 := by
  rw [obliqueResidual_def, obliqueCoord_self hA hd, one_smul, sub_self]

/-- `obliqueResidual A d y = y` for every `y ∈ orthSubspace A d`. -/
theorem obliqueResidual_of_mem_orthSubspace {A : E →ₗ[ℝ] E} {d y : E}
    (hy : y ∈ orthSubspace A d) : obliqueResidual A d y = y := by
  rw [obliqueResidual_def, obliqueCoord_of_mem_orthSubspace hy, zero_smul, sub_zero]

/-- Continuity of `obliqueResidual A d`. -/
theorem continuous_obliqueResidual (A : E →ₗ[ℝ] E) (d : E) : Continuous (obliqueResidual A d) := by
  unfold obliqueResidual
  exact continuous_id.sub ((continuous_obliqueCoord A d).smul continuous_const)

/-- Subspace-valued oblique residual `obliqueResidualSub hA hd z : orthSubspace A d`. -/
noncomputable def obliqueResidualSub {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E}
    (hd : d ≠ 0) (z : E) : orthSubspace A d :=
  ⟨obliqueResidual A d z, obliqueResidual_mem_orthSubspace hA hd z⟩

theorem obliqueResidualSub_def {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E}
    (hd : d ≠ 0) (z : E) : obliqueResidualSub hA hd z =
      ⟨obliqueResidual A d z, obliqueResidual_mem_orthSubspace hA hd z⟩ := by
  unfold obliqueResidualSub; rfl

@[simp, grind =] theorem coe_obliqueResidualSub {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A)
    {d : E} (hd : d ≠ 0) (z : E) : (obliqueResidualSub hA hd z : E) = obliqueResidual A d z := by
  rw [obliqueResidualSub_def]

@[grind =] theorem norm_obliqueResidualSub {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A)
    {d : E} (hd : d ≠ 0) (z : E) : ‖obliqueResidualSub hA hd z‖ = ‖obliqueResidual A d z‖ := by
  rw [obliqueResidualSub_def]; rfl

/-- Lift of the degenerate face `degenerateFace U A d` to a finite subset of `orthSubspace A d`. -/
noncomputable def reducedFace (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) :
    Finset (orthSubspace A d) := by
  classical
  exact Finset.filterMap
    (fun u : {x // x ∈ degenerateFace U A d} ↦
      if h : (u : E) ∈ orthSubspace A d then some ⟨u.1, h⟩ else none)
    (degenerateFace U A d).attach fun a b c ha hb ↦ by
      rw [Option.mem_def] at ha hb; split_ifs at ha hb with ha' hb'
      simp only [Option.some.injEq] at ha hb
      exact Subtype.ext (congrArg (Subtype.val : orthSubspace A d → E) (ha.trans hb.symm))

@[simp, grind =] theorem mem_reducedFace_iff {U : Finset E} {A : E →ₗ[ℝ] E} {d : E}
    {y : orthSubspace A d} : y ∈ reducedFace U A d ↔ (y : E) ∈ degenerateFace U A d := by
  classical
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [reducedFace, Finset.mem_filterMap] at hy; rcases hy with ⟨a, _, ha⟩
    split_ifs at ha with ha'; simp only [Option.some.injEq] at ha; exact ha ▸ a.2
  · rw [reducedFace, Finset.mem_filterMap]
    exact ⟨⟨y.1, hy⟩, Finset.mem_attach _ _, dite_eq_left y.2⟩

/-- Every element of `degenerateFace U A d` lies in `orthSubspace A d` for `d ∈ N₀`. -/
theorem mem_orthSubspace_of_mem_degenerateFace {U : Finset E} {A : E →ₗ[ℝ] E} {d u : E}
    (hd : d ∈ degenerateDirections U A) (hu : u ∈ degenerateFace U A d) :
    u ∈ orthSubspace A d :=
  mem_orthSubspace_iff.mpr ((mem_degenerateFace_iff_inner_eq_zero hd).mp hu).2

/-- When `U` is nonempty and `d ∈ degenerateDirections U A`, `reducedFace U A d` is nonempty. -/
theorem reducedFace_nonempty {U : Finset E} (hU : U.Nonempty) {A : E →ₗ[ℝ] E} {d : E}
    (hd : d ∈ degenerateDirections U A) : (reducedFace U A d).Nonempty := by
  obtain ⟨u, hu⟩ := minimizingUpdates_nonempty hU A d
  exact ⟨⟨u, mem_orthSubspace_of_mem_degenerateFace hd hu⟩, mem_reducedFace_iff.mpr hu⟩

/-- If `0 ∈ convexHull ℝ (U : Set E)` and `d ∈ degenerateDirections U A`, then
`0 ∈ convexHull ℝ (reducedFace U A d : Set (orthSubspace A d))`. -/
theorem zero_mem_convexHull_reducedFace {U : Finset E}
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) {A : E →ₗ[ℝ] E} {d : E}
    (hd : d ∈ degenerateDirections U A) :
    (0 : orthSubspace A d) ∈ convexHull ℝ (reducedFace U A d : Set (orthSubspace A d)) := by
  classical
  rw [Finset.mem_convexHull] at h0 ⊢; rcases h0 with ⟨w, hw0, hw1, hsum⟩
  have hsum_eq : ∑ u ∈ U, w u • u = 0 := by
    simpa [Finset.centerMass_eq_of_sum_1 U id hw1] using hsum
  have hinner_sum : ∑ u ∈ U, w u * ⟪A d, u⟫_ℝ = 0 := by
    have : ⟪A d, ∑ u ∈ U, w u • u⟫_ℝ = 0 := by rw [hsum_eq, inner_zero_right]
    rw [inner_sum] at this; simpa [real_inner_smul_right] using this
  have hzero_off : ∀ u ∈ U, u ∉ degenerateFace U A d → w u = 0 := fun u hu hnot ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      mul_nonneg (hw0 v hv) (inner_nonneg_of_mem_degenerateDirections hd hv)).mp hinner_sum u hu)
    ).resolve_right fun heq ↦ hnot ((mem_degenerateFace_iff_inner_eq_zero hd).mpr ⟨hu, heq⟩)
  have hsub := minimizingUpdates_subset U A d
  have hface_w1 : ∑ u ∈ degenerateFace U A d, w u = 1 := by
    rw [← hw1]; exact Finset.sum_subset hsub fun u hu hnot ↦ hzero_off u hu hnot
  have hface_sum : ∑ u ∈ degenerateFace U A d, w u • u = 0 := by
    rw [← hsum_eq]
    exact Finset.sum_subset hsub fun u hu hnot ↦ by rw [hzero_off u hu hnot, zero_smul]
  have hred_w1 : ∑ y ∈ reducedFace U A d, w y.1 = 1 :=
    (Finset.sum_bij (fun y _ ↦ y.1) (fun _ hy ↦ mem_reducedFace_iff.mp hy)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, mem_orthSubspace_of_mem_degenerateFace hd hu⟩,
        mem_reducedFace_iff.mpr hu, rfl⟩) (fun _ _ ↦ rfl)).trans hface_w1
  refine ⟨fun y ↦ w y.1, fun y hy ↦ hw0 y.1 (hsub (mem_reducedFace_iff.mp hy)), hred_w1, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hred_w1]; apply Subtype.ext
  simp only [id_eq, Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
  exact (Finset.sum_bij (fun y _ ↦ y.1) (fun _ hy ↦ mem_reducedFace_iff.mp hy)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, mem_orthSubspace_of_mem_degenerateFace hd hu⟩,
      mem_reducedFace_iff.mpr hu, rfl⟩) (fun _ _ ↦ rfl)).trans hface_sum

/-- The reduced operator `A_d := P_{H_d} ∘ A|_{H_d}` on `orthSubspace A d`. -/
noncomputable def reducedOperator [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (d : E) :
    orthSubspace A d →ₗ[ℝ] orthSubspace A d :=
  (orthSubspace A d).orthogonalProjectionOnto.toLinearMap.comp (A.comp (orthSubspace A d).subtype)

theorem reducedOperator_def [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (d : E) :
    reducedOperator A d = (orthSubspace A d).orthogonalProjectionOnto.toLinearMap.comp
      (A.comp (orthSubspace A d).subtype) := by
  unfold reducedOperator; rfl

@[grind =] theorem inner_reducedOperator [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (d : E)
    (y y' : orthSubspace A d) : ⟪reducedOperator A d y, y'⟫_ℝ = ⟪A (y : E), (y' : E)⟫_ℝ := by
  change ⟪((orthSubspace A d).orthogonalProjectionOnto (A (y : E)) : E), (y' : E)⟫_ℝ = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have horth := Submodule.starProjection_inner_eq_zero (K := orthSubspace A d)
    (A (y : E)) (y' : E) y'.2
  rw [inner_sub_left] at horth; linarith

@[simp] theorem inner_coe_reducedOperator [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (d : E)
    (y y' : orthSubspace A d) :
    ⟪(reducedOperator A d y : E), (y' : E)⟫_ℝ = ⟪A (y : E), (y' : E)⟫_ℝ :=
  inner_reducedOperator A d y y'

/-- The reduced operator `reducedOperator A d` inherits coercivity from `A`. -/
theorem isCoerciveLinearMap_reducedOperator [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}
    (hA : IsCoerciveLinearMap A) (d : E) : IsCoerciveLinearMap (reducedOperator A d) := by
  rcases (isCoerciveLinearMap_iff A).mp hA with ⟨μ, hμ, hcoer⟩
  exact (isCoerciveLinearMap_iff _).mpr
    ⟨μ, hμ, fun y ↦ by rw [inner_reducedOperator]; exact hcoer y.1⟩

/-- Every degenerate direction is nonzero. -/
theorem ne_zero_of_mem_degenerateDirections {U : Finset E} {A : E →ₗ[ℝ] E} {d : E}
    (hd : d ∈ degenerateDirections U A) : d ≠ 0 := by
  intro h0; have hs := (mem_degenerateDirections_iff.mp hd).1
  rw [h0, Metric.mem_sphere, dist_self] at hs; norm_num at hs

/-- Reduction lemma: while updates belong to `degenerateFace U A d` on `[k₀, k₁)`, the oblique
coordinate stays constant and the subspace residuals form a reduced `B`-approximate segment. -/
theorem obliqueCoord_eq_and_isApproxTrajectorySegment_reduced [FiniteDimensional ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E}
    (hd : d ∈ degenerateDirections U A) {B : ℝ} {z u : ℕ → E}
    (htraj : IsApproxTrajectory U A B z u) {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁)
    (hface : ∀ k, k₀ ≤ k → k < k₁ → u k ∈ degenerateFace U A d) :
    (∀ k, k₀ ≤ k → k ≤ k₁ → obliqueCoord A d (z k) = obliqueCoord A d (z k₀)) ∧
      IsApproxTrajectorySegment (reducedFace U A d) (reducedOperator A d) B k₀ k₁
        (fun k ↦ obliqueResidualSub hA (ne_zero_of_mem_degenerateDirections hd) (z k))
        (fun k ↦ obliqueResidualSub hA (ne_zero_of_mem_degenerateDirections hd) (u k)) := by
  have hd0 := ne_zero_of_mem_degenerateDirections hd
  have hconst : ∀ k, k₀ ≤ k → k ≤ k₁ → obliqueCoord A d (z k) = obliqueCoord A d (z k₀) := by
    intro k hk0 hk1; induction k with
    | zero => rw [Nat.eq_zero_of_le_zero hk0]
    | succ k ih =>
      by_cases heq : k₀ = k + 1
      · rw [heq]
      · have hk0' : k₀ ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hk0 heq)
        have hu_orth := mem_orthSubspace_of_mem_degenerateFace hd (hface k hk0' (by omega))
        rw [htraj.traj.step k, obliqueCoord_add, obliqueCoord_of_mem_orthSubspace hu_orth, add_zero]
        exact ih hk0' (by omega)
  rw [isApproxTrajectorySegment_iff, isTrajectorySegment_iff]
  refine ⟨hconst, ⟨⟨hk, fun k hk0 hk1 ↦ ?_⟩, fun k hk0 hk1 ↦ ?_⟩⟩
  · have huf := hface k hk0 hk1
    refine ⟨?_, Subtype.ext ?_⟩
    · rw [mem_reducedFace_iff, coe_obliqueResidualSub,
        obliqueResidual_of_mem_orthSubspace (mem_orthSubspace_of_mem_degenerateFace hd huf)]
      exact huf
    · rw [Submodule.coe_add, coe_obliqueResidualSub, coe_obliqueResidualSub, coe_obliqueResidualSub,
        htraj.traj.step k, obliqueResidual_add]
  · have huf := hface k hk0 hk1
    have hscore_eq : ∀ v : orthSubspace A d,
        ⟪reducedOperator A d (obliqueResidualSub hA hd0 (z k)), v⟫_ℝ = ⟪A (z k), (v : E)⟫_ℝ := by
      intro v
      rw [inner_reducedOperator, coe_obliqueResidualSub, obliqueResidual_def, map_sub, map_smul,
        inner_sub_left, real_inner_smul_left, mem_orthSubspace_iff.mp v.2, mul_zero, sub_zero]
    obtain ⟨v, hv, hveq⟩ := exists_mem_minLinearScore_eq
      (reducedFace_nonempty ⟨u k, htraj.traj.mem k⟩ hd)
      (reducedOperator A d (obliqueResidualSub hA hd0 (z k)))
    rw [hscore_eq, coe_obliqueResidualSub,
      obliqueResidual_of_mem_orthSubspace (mem_orthSubspace_of_mem_degenerateFace hd huf), ← hveq,
      hscore_eq v]
    have hvU : (v : E) ∈ U := minimizingUpdates_subset U A d (mem_reducedFace_iff.mp hv)
    linarith [htraj.score_le k, minLinearScore_le_inner hvU (A (z k))]

/-- The degenerate score gap `δ_d = min_{u ∈ U \ F_d} ⟪A d, u⟫_ℝ` (or `0` when `F_d = U`). -/
noncomputable def degenerateScoreGap (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) : ℝ :=
  faceScoreGap U A d

theorem degenerateScoreGap_def (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) :
    degenerateScoreGap U A d = faceScoreGap U A d := by
  unfold degenerateScoreGap; rfl

/-- Lower bound `degenerateScoreGap U A d ≤ ⟪A d, w⟫_ℝ` for `w ∈ U \ degenerateFace U A d`. -/
theorem degenerateScoreGap_le_inner {U : Finset E} {A : E →ₗ[ℝ] E} {d w : E}
    (hd : d ∈ degenerateDirections U A) (hwU : w ∈ U) (hw_not : w ∉ degenerateFace U A d) :
    degenerateScoreGap U A d ≤ ⟪A d, w⟫_ℝ := by
  have hmin : minLinearScore U (A d) = 0 := by
    have hH := (mem_degenerateDirections_iff.mp hd).2; rw [perceptronLyapunov_def] at hH; linarith
  rw [degenerateScoreGap_def]
  have hle := faceScoreGap_le_sub hwU (by simpa [degenerateFace_def] using hw_not)
  linarith

/-- Strict positivity of `degenerateScoreGap U A d` when `degenerateFace U A d ≠ U`. -/
theorem degenerateScoreGap_pos {U : Finset E} {A : E →ₗ[ℝ] E} {d : E}
    (hneq : degenerateFace U A d ≠ U) : 0 < degenerateScoreGap U A d := faceScoreGap_pos hneq

/-- Upper bound `degenerateScoreGap U A d ≤ ‖A‖ * maxNormFinset U` for
`d ∈ degenerateDirections U A`. -/
theorem degenerateScoreGap_le_opNorm_mul_maxNormFinset [FiniteDimensional ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {d : E} (hd : d ∈ degenerateDirections U A) :
    degenerateScoreGap U A d ≤ ‖A.toContinuousLinearMap‖ * maxNormFinset U := by
  by_cases hfull : degenerateFace U A d = U
  · rw [degenerateScoreGap_def,
      faceScoreGap_eq_zero_of_eq (by simpa [degenerateFace_def] using hfull)]
    exact mul_nonneg (norm_nonneg _) (maxNormFinset_nonneg U)
  · obtain ⟨w, hwU, hw_not⟩ :=
      exists_mem_not_mem_minimizingUpdates (by simpa [degenerateFace_def] using hfull)
    have hd_norm : ‖d‖ = 1 := by
      have hs := (mem_degenerateDirections_iff.mp hd).1
      rwa [Metric.mem_sphere, dist_zero_right] at hs
    calc
      degenerateScoreGap U A d ≤ ⟪A d, w⟫_ℝ :=
        degenerateScoreGap_le_inner hd hwU (by simpa [degenerateFace_def] using hw_not)
      _ ≤ ‖A d‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ (‖A.toContinuousLinearMap‖ * ‖d‖) * maxNormFinset U := by
        gcongr
        · exact A.toContinuousLinearMap.le_opNorm d
        · exact norm_le_maxNormFinset hwU
      _ = ‖A.toContinuousLinearMap‖ * maxNormFinset U := by rw [hd_norm, mul_one]

/-- Pointwise trapping condition forcing every `B`-optimal element `u ∈ U` at `z` into
`degenerateFace U A d`. -/
theorem mem_degenerateFace_of_trapping_cond [FiniteDimensional ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {d z u : E} {B : ℝ}
    (hd : d ∈ degenerateDirections U A) (hB : 0 ≤ B)
    (hu : u ∈ U) (hopt : ⟪A z, u⟫_ℝ ≤ minLinearScore U (A z) + B)
    (hcond : degenerateFace U A d = U ∨
      2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ‖obliqueResidual A d z‖ + B <
        obliqueCoord A d z * degenerateScoreGap U A d) :
    u ∈ degenerateFace U A d := by
  rcases hcond with hfull | htrap
  · rwa [hfull]
  · by_cases hfull : degenerateFace U A d = U
    · rwa [hfull]
    · by_contra hu_not
      have hα_pos : 0 < obliqueCoord A d z :=
        pos_of_mul_pos_left (lt_of_le_of_lt (add_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (norm_nonneg _)) (maxNormFinset_nonneg U)) (norm_nonneg _)) hB)
          htrap) (degenerateScoreGap_pos hfull).le
      have hdecomp := eq_obliqueCoord_smul_add_obliqueResidual A d z
      have h1 : ⟪A z, u⟫_ℝ =
          obliqueCoord A d z * ⟪A d, u⟫_ℝ + ⟪A (obliqueResidual A d z), u⟫_ℝ := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, inner_add_left, real_inner_smul_left]
      have h2 := mul_le_mul_of_nonneg_left (degenerateScoreGap_le_inner hd hu hu_not) hα_pos.le
      obtain ⟨v, hv⟩ := minimizingUpdates_nonempty ⟨u, hu⟩ A d
      have hvU : v ∈ U := minimizingUpdates_subset U A d hv
      have hv_inner : ⟪A d, v⟫_ℝ = 0 := ((mem_degenerateFace_iff_inner_eq_zero hd).mp hv).2
      have hv_eq : ⟪A z, v⟫_ℝ = ⟪A (obliqueResidual A d z), v⟫_ℝ := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hv_inner, mul_zero, zero_add]
      linarith [(abs_le.mp (abs_inner_apply_le_opNorm_mul_maxNormFinset A
          (obliqueResidual A d z) hu)).1, minLinearScore_le_inner hvU (A z),
        (abs_le.mp (abs_inner_apply_le_opNorm_mul_maxNormFinset A (obliqueResidual A d z) hvU)).2]

/-- Cone aperture parameter `η_d` for permanent trapping near a degenerate direction `d`. -/
noncomputable def trappingEta [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) (d : E)
    (C_d : ℝ) : ℝ := by
  classical
  exact if degenerateFace U A d = U then 1 / (4 * C_d)
    else degenerateScoreGap U A d / (4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d)

theorem trappingEta_def [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) (d : E) (C_d : ℝ) :
    trappingEta U A d C_d = (by
      classical
      exact if degenerateFace U A d = U then 1 / (4 * C_d)
        else degenerateScoreGap U A d /
          (4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d)) := by unfold trappingEta; rfl

/-- Radial threshold constant `K_d` for permanent trapping near a degenerate direction `d`. -/
noncomputable def trappingThreshold [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) (d : E)
    (C_d : ℝ) : ℝ := by
  classical
  exact if degenerateFace U A d = U then 0
    else 2 * (2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d + 1) / degenerateScoreGap U A d

theorem trappingThreshold_def [FiniteDimensional ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) (d : E)
    (C_d : ℝ) :
    trappingThreshold U A d C_d = (by
      classical
      exact if degenerateFace U A d = U then 0
        else 2 * (2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d + 1) /
          degenerateScoreGap U A d) := by unfold trappingThreshold; rfl

/-- `trappingEta U A d C_d` is strictly positive when `1 ≤ C_d`. -/
theorem trappingEta_pos [FiniteDimensional ℝ E] {U : Finset E} {A : E →ₗ[ℝ] E} {d : E}
    {C_d : ℝ} (hC : 1 ≤ C_d) : 0 < trappingEta U A d C_d := by
  classical
  unfold trappingEta; split_ifs with hfull
  · positivity
  · have hb := opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne
      (by simpa [degenerateFace_def] using hfull)
    refine div_pos (degenerateScoreGap_pos hfull) ?_
    rw [show 4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d =
      4 * (‖A.toContinuousLinearMap‖ * maxNormFinset U) * C_d by ring]; positivity

/-- `trappingThreshold U A d C_d` is nonnegative when `1 ≤ C_d`. -/
theorem trappingThreshold_nonneg [FiniteDimensional ℝ E] {U : Finset E} {A : E →ₗ[ℝ] E} {d : E}
    {C_d : ℝ} (hC : 1 ≤ C_d) : 0 ≤ trappingThreshold U A d C_d := by
  classical
  unfold trappingThreshold; split_ifs with hfull
  · exact le_rfl
  · refine div_nonneg ?_ (degenerateScoreGap_pos hfull).le
    have := mul_nonneg (mul_nonneg (norm_nonneg A.toContinuousLinearMap) (maxNormFinset_nonneg U))
      (by linarith : 0 ≤ C_d)
    linarith

/-- Existence of a spherical cone radius `ε > 0` around `d` on which `1 / 2 ≤ α(θ) ≤ 3 / 2` and
`‖y(θ)‖ ≤ η * α(θ)`. -/
theorem exists_cone_radius {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E} (hd : d ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ θ ∈ Metric.sphere (0 : E) 1, ‖θ - d‖ < ε →
      (1 / 2 : ℝ) ≤ obliqueCoord A d θ ∧ obliqueCoord A d θ ≤ 3 / 2 ∧
        ‖obliqueResidual A d θ‖ ≤ η * obliqueCoord A d θ := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp
    (continuous_obliqueCoord A d).continuousAt (1 / 2) (by norm_num)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.continuousAt_iff.mp
    (continuous_obliqueResidual A d).norm.continuousAt (η / 2) (by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun θ _ hθ ↦ ?_⟩
  have h1 := hε₁ (lt_of_lt_of_le (by simpa [dist_eq_norm] using hθ) (min_le_left _ _))
  have h2 := hε₂ (lt_of_lt_of_le (by simpa [dist_eq_norm] using hθ) (min_le_right _ _))
  rw [Real.dist_eq, obliqueCoord_self hA hd, abs_lt] at h1
  rw [Real.dist_eq, obliqueResidual_self hA hd, norm_zero, sub_zero,
    abs_of_nonneg (norm_nonneg _)] at h2
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- Permanent trapping near a degenerate direction `d` under a lower-dimensional cycling bound. -/
theorem permanent_trapping [FiniteDimensional ℝ E] {U : Finset E} (hU : U.Nonempty)
    {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) {d : E} (hd : d ∈ degenerateDirections U A)
    {C_d : ℝ}
    (hC : HasCyclingBound (orthSubspace A d) (reducedFace U A d) (reducedOperator A d) C_d)
    {ε_d : ℝ}
    (hcone : ∀ θ ∈ Metric.sphere (0 : E) 1, ‖θ - d‖ < ε_d →
      (1 / 2 : ℝ) ≤ obliqueCoord A d θ ∧ obliqueCoord A d θ ≤ 3 / 2 ∧
        ‖obliqueResidual A d θ‖ ≤ trappingEta U A d C_d * obliqueCoord A d θ)
    {B : ℝ} (hB : 0 ≤ B) {z u : ℕ → E} (htraj : IsApproxTrajectory U A B z u)
    {k₀ : ℕ} (hrho : 2 * trappingThreshold U A d C_d * (1 + B) < ‖z k₀‖)
    (hdir : ‖unitDirection (z k₀) - d‖ < ε_d) :
    ∀ k ≥ k₀, u k ∈ degenerateFace U A d ∧
      obliqueCoord A d (z k) = obliqueCoord A d (z k₀) ∧
      ‖z k‖ ≤ 2 * ‖z k₀‖ + C_d * (1 + B) := by
  classical
  have hd_norm : ‖d‖ = 1 := by
    have hs := (mem_degenerateDirections_iff.mp hd).1
    rwa [Metric.mem_sphere, dist_zero_right] at hs
  have hd0 := ne_zero_of_mem_degenerateDirections hd
  have hrho_pos : 0 < ‖z k₀‖ := by
    have h0 : 0 ≤ 2 * trappingThreshold U A d C_d * (1 + B) := by
      nlinarith [trappingThreshold_nonneg (U := U) (A := A) (d := d) hC.one_le]
    linarith
  have hθ_cone := hcone (unitDirection (z k₀))
    (unitDirection_mem_sphere (norm_pos_iff.mp hrho_pos)) hdir
  have hα0_eq : obliqueCoord A d (z k₀) = ‖z k₀‖ * obliqueCoord A d (unitDirection (z k₀)) := by
    conv_lhs => rw [← norm_smul_unitDirection (z k₀)]
    exact obliqueCoord_smul A d ‖z k₀‖ (unitDirection (z k₀))
  have hy0_eq : ‖obliqueResidual A d (z k₀)‖ =
      ‖z k₀‖ * ‖obliqueResidual A d (unitDirection (z k₀))‖ := by
    conv_lhs => rw [← norm_smul_unitDirection (z k₀)]
    rw [obliqueResidual_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  have hα0_low : ‖z k₀‖ / 2 ≤ obliqueCoord A d (z k₀) := by nlinarith [hθ_cone.1]
  have hα0_high : obliqueCoord A d (z k₀) ≤ 3 * ‖z k₀‖ / 2 := by nlinarith [hθ_cone.2.1]
  have hy0_le : ‖obliqueResidual A d (z k₀)‖ ≤
      trappingEta U A d C_d * obliqueCoord A d (z k₀) := by
    calc
      ‖obliqueResidual A d (z k₀)‖ = _ := hy0_eq
      _ ≤ ‖z k₀‖ * (trappingEta U A d C_d * obliqueCoord A d (unitDirection (z k₀))) :=
        mul_le_mul_of_nonneg_left hθ_cone.2.2 hrho_pos.le
      _ = trappingEta U A d C_d * obliqueCoord A d (z k₀) := by rw [hα0_eq]; ring
  have hred_ne := reducedFace_nonempty hU hd
  have hred_bound : ∀ k₁ ≥ k₀, (∀ k, k₀ ≤ k → k < k₁ → u k ∈ degenerateFace U A d) →
      obliqueCoord A d (z k₁) = obliqueCoord A d (z k₀) ∧
        ‖obliqueResidual A d (z k₁)‖ ≤ C_d * (1 + ‖obliqueResidual A d (z k₀)‖ + B) := by
    intro k₁ hk₁ hface
    have hred := obliqueCoord_eq_and_isApproxTrajectorySegment_reduced hA hd htraj hk₁ hface
    obtain ⟨z', u', htraj', hagree⟩ := hred.2.exists_isApproxTrajectory hred_ne hB
    have hstep := hC.norm_le hB htraj' (k₁ - k₀)
    have h0' : z' 0 = obliqueResidualSub hA hd0 (z k₀) := by simpa using hagree 0 (Nat.zero_le _)
    have hk' : z' (k₁ - k₀) = obliqueResidualSub hA hd0 (z k₁) := by
      have := hagree (k₁ - k₀) le_rfl; rwa [Nat.add_sub_of_le hk₁] at this
    rw [h0', hk', norm_obliqueResidualSub, norm_obliqueResidualSub] at hstep
    exact ⟨hred.1 k₁ hk₁ le_rfl, hstep⟩
  have hCpos : 0 < C_d := by linarith [hC.one_le]
  have hCη_le : C_d * trappingEta U A d C_d ≤ 1 / 4 := by
    unfold trappingEta; split_ifs with hfull
    · field_simp [hCpos.ne']; linarith
    · have hgap_le := degenerateScoreGap_le_opNorm_mul_maxNormFinset (U := U) (A := A) hd
      have hb_pos := opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne
        (by simpa [degenerateFace_def] using hfull)
      have hden : 0 < 4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d := by
        have h1 : 4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d =
            4 * (‖A.toContinuousLinearMap‖ * maxNormFinset U) * C_d := by ring
        rw [h1]; positivity
      rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
  have hall_face : ∀ k ≥ k₀, u k ∈ degenerateFace U A d := by
    by_cases hfull : degenerateFace U A d = U
    · intro k _; rw [hfull]; exact htraj.traj.mem k
    · have hgap_pos := degenerateScoreGap_pos hfull
      have hb_pos := opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne
        (by simpa [degenerateFace_def] using hfull)
      have hη_eq : trappingEta U A d C_d =
          degenerateScoreGap U A d / (4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d) := by
        unfold trappingEta; exact ite_eq_right hfull
      have hK_eq : trappingThreshold U A d C_d =
          2 * (2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d + 1) /
            degenerateScoreGap U A d := by unfold trappingThreshold; exact ite_eq_right hfull
      have hkey : (2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d + 1) * (1 + B) <
          degenerateScoreGap U A d / 2 * obliqueCoord A d (z k₀) := by
        have hmul := mul_lt_mul_of_pos_right
          (show trappingThreshold U A d C_d * (1 + B) < obliqueCoord A d (z k₀) by linarith)
          hgap_pos
        rw [hK_eq, div_mul_eq_mul_div, div_mul_cancel₀ _ hgap_pos.ne'] at hmul; linarith
      have hprod_η : 2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U *
          (C_d * trappingEta U A d C_d) = degenerateScoreGap U A d / 2 := by
        rw [hη_eq]
        have hd4 : 4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d ≠ 0 := by
          have h1 : 4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d =
              4 * (‖A.toContinuousLinearMap‖ * maxNormFinset U) * C_d := by ring
          rw [h1]; positivity
        calc
          2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U *
              (C_d * (degenerateScoreGap U A d /
                (4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d))) =
              degenerateScoreGap U A d *
                ((4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d) /
                  (4 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d)) / 2 := by ring
          _ = degenerateScoreGap U A d / 2 := by rw [div_self hd4, mul_one]
      have htrap_all : ∀ k ≥ k₀,
          2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * ‖obliqueResidual A d (z k)‖ + B <
            obliqueCoord A d (z k) * degenerateScoreGap U A d := by
        by_contra hnot; push Not at hnot
        let k₁ : ℕ := Nat.find hnot
        have hk₁_spec := Nat.find_spec hnot
        have hrb := hred_bound k₁ hk₁_spec.1 fun k hk0 hkk1 ↦
          mem_degenerateFace_of_trapping_cond hd hB (htraj.traj.mem k) (htraj.score_le k)
            (Or.inr (by by_contra hle; exact Nat.find_min hnot hkk1 ⟨hk0, not_lt.mp hle⟩))
        have hy_k₁ : ‖obliqueResidual A d (z k₁)‖ ≤
            C_d * (1 + trappingEta U A d C_d * obliqueCoord A d (z k₀) + B) :=
          hrb.2.trans (mul_le_mul_of_nonneg_left (by linarith) hCpos.le)
        have h2b_nonneg : 0 ≤ 2 * (‖A.toContinuousLinearMap‖ * maxNormFinset U) := by positivity
        have h1 : 2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U *
            ‖obliqueResidual A d (z k₁)‖ + B ≤
            2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U *
              (C_d * (1 + trappingEta U A d C_d * obliqueCoord A d (z k₀) + B)) + B := by nlinarith
        have h2 : 2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U *
              (C_d * (1 + trappingEta U A d C_d * obliqueCoord A d (z k₀) + B)) + B ≤
            2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U *
              (C_d * trappingEta U A d C_d) * obliqueCoord A d (z k₀) +
              (2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * C_d + 1) * (1 + B) := by linarith
        rw [hprod_η] at h2
        have hle_k₁ := hk₁_spec.2; rw [hrb.1] at hle_k₁; linarith
      exact fun k hk ↦ mem_degenerateFace_of_trapping_cond hd hB (htraj.traj.mem k)
        (htraj.score_le k) (Or.inr (htrap_all k hk))
  intro k hk
  have hrb := hred_bound k hk (fun j hj0 _ ↦ hall_face j hj0)
  refine ⟨hall_face k hk, hrb.1, ?_⟩
  have hnorm_zk : ‖z k‖ ≤ obliqueCoord A d (z k₀) + ‖obliqueResidual A d (z k)‖ := by
    calc
      ‖z k‖ = ‖obliqueCoord A d (z k₀) • d + obliqueResidual A d (z k)‖ :=
        congrArg norm (by rw [← hrb.1]; exact eq_obliqueCoord_smul_add_obliqueResidual A d (z k))
      _ ≤ ‖obliqueCoord A d (z k₀) • d‖ + ‖obliqueResidual A d (z k)‖ := norm_add_le _ _
      _ = obliqueCoord A d (z k₀) + ‖obliqueResidual A d (z k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, hd_norm, mul_one, abs_of_nonneg (by linarith)]
  have h1 := hrb.2.trans (mul_le_mul_of_nonneg_left (by linarith :
    1 + ‖obliqueResidual A d (z k₀)‖ + B ≤
      1 + trappingEta U A d C_d * obliqueCoord A d (z k₀) + B) hCpos.le)
  have hprod := mul_le_mul_of_nonneg_right hCη_le (by linarith : 0 ≤ obliqueCoord A d (z k₀))
  nlinarith

/-- If `U` contains a nonzero element and `A` is coercive on a finite-dimensional space, then
`degenerateDirections U A` cannot be the entire unit sphere. -/
theorem degenerateDirections_ne_sphere [FiniteDimensional ℝ E] {U : Finset E}
    (hU0 : ∃ u ∈ U, u ≠ 0) {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A) :
    degenerateDirections U A ≠ Metric.sphere (0 : E) 1 := by
  intro heq; rcases hU0 with ⟨u, hu, hu0⟩
  have hinner_zero : ∀ θ ∈ Metric.sphere (0 : E) 1, ⟪A θ, u⟫_ℝ = 0 := by
    intro θ hθ
    have hneg_deg : -θ ∈ degenerateDirections U A := by
      rw [heq, Metric.mem_sphere, dist_zero_right, norm_neg]
      rwa [Metric.mem_sphere, dist_zero_right] at hθ
    have h1 := inner_nonneg_of_mem_degenerateDirections (heq.symm ▸ hθ) hu
    have h2 := inner_nonneg_of_mem_degenerateDirections hneg_deg hu
    rw [map_neg, inner_neg_left] at h2; linarith
  have hinner_all : ∀ x : E, ⟪A x, u⟫_ℝ = 0 := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have := hinner_zero (unitDirection x) (unitDirection_mem_sphere hx)
      rw [unitDirection_def, map_smul, real_inner_smul_left] at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hadj : LinearMap.adjoint A u = 0 :=
    inner_self_eq_zero.mp (by rw [LinearMap.adjoint_inner_right]; exact hinner_all _)
  exact hu0 (hA.adjoint.injective (by simpa using hadj))

/-- Finite cover trapping corollary: under lower-dimensional cycling bounds at all degenerate
directions, there exist an open set `O` with `degenerateDirections U A ⊆ Metric.sphere 0 1 ∩ O`
proper in `Metric.sphere 0 1`, and `0 ≤ K`, `1 ≤ C_W` giving uniform permanent trapping on `W`. -/
theorem exists_finite_cover_trapping [FiniteDimensional ℝ E] {U : Finset E} (hU : U.Nonempty)
    (hU0 : ∃ u ∈ U, u ≠ 0) {A : E →ₗ[ℝ] E} (hA : IsCoerciveLinearMap A)
    (hind : ∀ d ∈ degenerateDirections U A,
      ∃ C_d : ℝ, HasCyclingBound (orthSubspace A d) (reducedFace U A d) (reducedOperator A d) C_d) :
    ∃ (O : Set E) (K C_W : ℝ), IsOpen O ∧
      degenerateDirections U A ⊆ Metric.sphere (0 : E) 1 ∩ O ∧
      Metric.sphere (0 : E) 1 ∩ O ≠ Metric.sphere (0 : E) 1 ∧ 0 ≤ K ∧ 1 ≤ C_W ∧
      ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E, IsApproxTrajectory U A B z u →
        ∀ k₀ : ℕ, 2 * K * (1 + B) < ‖z k₀‖ →
          unitDirection (z k₀) ∈ Metric.sphere (0 : E) 1 ∩ O →
          ∀ k ≥ k₀, ‖z k‖ ≤ 2 * ‖z k₀‖ + C_W * (1 + B) := by
  classical
  by_cases hN0 : degenerateDirections U A = ∅
  · rcases hU0 with ⟨u, _, hu0⟩
    have hsp_ne : (Metric.sphere (0 : E) 1).Nonempty := ⟨_, unitDirection_mem_sphere hu0⟩
    refine ⟨∅, 0, 1, isOpen_empty, by simp [hN0], fun heq ↦ ?_, le_rfl, le_rfl,
      fun _ _ _ _ _ _ _ hmem ↦ by simp at hmem⟩
    rw [Set.inter_empty] at heq; exact hsp_ne.ne_empty heq.symm
  · have hN0_ne := Set.nonempty_iff_ne_empty.mpr hN0
    obtain ⟨θ_star, hθ_sp, hθ_not⟩ : ∃ θ ∈ Metric.sphere (0 : E) 1,
        θ ∉ degenerateDirections U A := by
      by_contra hall; push Not at hall
      exact degenerateDirections_ne_sphere hU0 hA
        (Set.Subset.antisymm (fun _ hd ↦ (mem_degenerateDirections_iff.mp hd).1) hall)
    have hloc : ∀ d : degenerateDirections U A,
        ∃ (C_d r_d : ℝ), HasCyclingBound (orthSubspace A d.1) (reducedFace U A d.1)
            (reducedOperator A d.1) C_d ∧ 0 < r_d ∧ r_d ≤ ‖d.1 - θ_star‖ / 2 ∧
          ∀ θ ∈ Metric.sphere (0 : E) 1, ‖θ - d.1‖ < r_d →
            (1 / 2 : ℝ) ≤ obliqueCoord A d.1 θ ∧ obliqueCoord A d.1 θ ≤ 3 / 2 ∧
              ‖obliqueResidual A d.1 θ‖ ≤ trappingEta U A d.1 C_d * obliqueCoord A d.1 θ := by
      intro d; obtain ⟨C_d, hCd⟩ := hind d.1 d.2
      have hη : 0 < trappingEta U A d.1 C_d :=
        trappingEta_pos (U := U) (A := A) (d := d.1) hCd.one_le
      obtain ⟨ε_d, hε_pos, hcone⟩ :=
        exists_cone_radius hA (ne_zero_of_mem_degenerateDirections d.2) hη
      have hdist_pos : 0 < ‖d.1 - θ_star‖ / 2 :=
        half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hθ_not (heq ▸ d.2)))
      exact ⟨C_d, min ε_d (‖d.1 - θ_star‖ / 2), hCd, lt_min hε_pos hdist_pos, min_le_right _ _,
        fun θ hθ hlt ↦ hcone θ hθ (lt_of_lt_of_le hlt (min_le_left _ _))⟩
    choose C_fn r_fn hC_fn hr_pos hr_le hcone_fn using hloc
    obtain ⟨t, ht_cov⟩ := (isCompact_degenerateDirections U A).elim_finite_subcover
      (fun d : degenerateDirections U A ↦ Metric.ball d.1 (r_fn d)) (fun _ ↦ Metric.isOpen_ball)
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using hr_pos ⟨x, hx⟩⟩
    have ht_ne : t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨x, hx⟩ := hN0_ne; have := ht_cov hx; simp [hemp] at this
    let O : Set E := ⋃ d ∈ t, Metric.ball d.1 (r_fn d)
    let K : ℝ := t.sup' ht_ne (fun d ↦ trappingThreshold U A d.1 (C_fn d))
    let C_W : ℝ := t.sup' ht_ne C_fn
    refine ⟨O, K, C_W, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball,
      fun x hx ↦ ⟨(mem_degenerateDirections_iff.mp hx).1, ht_cov hx⟩, ?_, ?_, ?_, ?_⟩
    · intro heq
      rcases Set.mem_iUnion₂.mp ((heq.symm ▸ hθ_sp).2) with ⟨d, _, hθV⟩
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hθV
      have hpos : 0 < ‖d.1 - θ_star‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h0' ↦ hθ_not (h0' ▸ d.2))
      linarith [hr_le d]
    · obtain ⟨d, hdt⟩ := ht_ne
      exact (trappingThreshold_nonneg (hC_fn d).one_le).trans
        (Finset.le_sup' (fun x : degenerateDirections U A ↦ trappingThreshold U A x.1 (C_fn x)) hdt)
    · obtain ⟨d, hdt⟩ := ht_ne; exact (hC_fn d).one_le.trans (Finset.le_sup' C_fn hdt)
    · intro B hB z u htraj k₀ hrho hmem k hk
      rcases Set.mem_iUnion₂.mp hmem.2 with ⟨d, hdt, hdir⟩
      rw [Metric.mem_ball, dist_eq_norm] at hdir
      have hKd_le :=
        Finset.le_sup' (fun x : degenerateDirections U A ↦ trappingThreshold U A x.1 (C_fn x)) hdt
      have hCd_le : C_fn d ≤ C_W := Finset.le_sup' C_fn hdt
      have hrho_d : 2 * trappingThreshold U A d.1 (C_fn d) * (1 + B) < ‖z k₀‖ := by nlinarith
      have htrap := permanent_trapping hU hA d.2 (hC_fn d) (hcone_fn d) hB htraj hrho_d hdir k hk
      nlinarith [htrap.2.2]

end DegenerateControl

end Papers.arxiv_2609_18342
