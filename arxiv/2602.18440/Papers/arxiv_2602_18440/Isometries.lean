module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.Background
public import Papers.arxiv_2602_18440.Orthocentric
public import Papers.arxiv_2602_18440.Basic
public import Papers.arxiv_2602_18440.OrthoReflection

/-!
# Isometric Embeddings and Squash-and-Stretch Equivalences

This module formalizes Euclidean rigid-motion isometries, class permutations, squash-and-stretch
isometries, and the combined spacing isometry equivalence relations and maximal quotient carriers
from Subsections 2.5 and 2.7 of Michael Puthawala, *Maximal Equidistant Spacings*
(`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.EquidistantSpacing.mapAffineIsometryEquiv`,
  `Papers.arxiv_2602_18440.IsTriviallyIsomorphicBy`,
  `Papers.arxiv_2602_18440.AreTriviallyIsomorphic`,
  `Papers.arxiv_2602_18440.AreProperRigidIsomorphic`: ambient Euclidean rigid motions and
  equivalence of full and orientation-preserving rigid motions on maximal spacings.
* `Papers.arxiv_2602_18440.EquidistantSpacing.permuteClasses`: class permutations and `@[simp]`
  invariant structure API.
* `Papers.arxiv_2602_18440.IsSquashStretchOf`, `Papers.arxiv_2602_18440.IsSquashStretchIsoBy`,
  `Papers.arxiv_2602_18440.AreSquashStretchIsomorphic`,
  `Papers.arxiv_2602_18440.mkSquashStretchMap`: squash-and-stretch maps, affine-hull bijection,
  locus injectivity, center/direction/maximality preservation, and inverse construction.
* `Papers.arxiv_2602_18440.exampleUnitSquare`,
  `Papers.arxiv_2602_18440.exampleStretchedRhombus`,
  `Papers.arxiv_2602_18440.areSquashStretchIsomorphic_exampleUnitSquare_exampleStretchedRhombus`,
  `Papers.arxiv_2602_18440.not_exists_rigid_permute_exampleUnitSquare_eq_exampleStretchedRhombus`.
* `Papers.arxiv_2602_18440.AreSpacingIsometric`,
  `Papers.arxiv_2602_18440.AreProperSpacingIsometric`,
  `Papers.arxiv_2602_18440.MaxSpacingIsoClass`,
  `Papers.arxiv_2602_18440.MaxSpacingEqIsoClass`,
  `Papers.arxiv_2602_18440.MaxSpacingNeqIsoClass`: combined spacing isometry equivalences,
  preserved invariants, and maximal quotient carriers.

## Source correspondence

* `\label{def:unitary-isometry}`: `EquidistantSpacing.mapAffineIsometryEquiv`,
  `IsTriviallyIsomorphicBy`, `AreTriviallyIsomorphic`, `AreProperRigidIsomorphic`,
  `EquidistantSpacing.IsMaximal.areTriviallyIsomorphic_iff_areProperRigidIsomorphic`,
  `EquidistantSpacing.permuteClasses`.
* `\label{def:squash-stretch}`,
  `\label{prop:prop-of-squash-stretch}`: `IsSquashStretchOf`, `IsSquashStretchIsoBy`,
  `AreSquashStretchIsomorphic`, `IsSquashStretchOf.image_classAffineSpan_eq_mk'`,
  `IsSquashStretchOf.bijOn_classAffineSpan`, `IsSquashStretchIsoBy.injOn_locus`,
  `IsSquashStretchIsoBy.symm`, `mkSquashStretchMap`.
* `\label{examp:example-of-squash-stretch-isometries}`: `exampleUnitSquare`,
  `exampleStretchedRhombus`, `areSquashStretchIsomorphic_exampleUnitSquare_exampleStretchedRhombus`,
  `not_exists_rigid_permute_exampleUnitSquare_eq_exampleStretchedRhombus`.
* `\label{prop:sig-as-a-map-on-iso-classes-of-mps}`: `AreSpacingIsometric`,
  `AreProperSpacingIsometric`, `MaxSpacingIsoClass`, `MaxSpacingEqIsoClass`,
  `MaxSpacingNeqIsoClass`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

private lemma norm_eq_one_of_sq_iso {n : ℕ} {v : Euc n} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by
  nlinarith [norm_nonneg v]

/-! ### Section 1: Euclidean Rigid Motions and Class Permutations -/

namespace EquidistantSpacing

variable {I n : ℕ}

/-- Image of an equidistant spacing `Y` under an ambient Euclidean rigid motion
`U : ℝ^n ≃ᵃⁱ[ℝ] ℝ^n`. -/
def mapAffineIsometryEquiv (Y : EquidistantSpacing I n) (U : Euc n ≃ᵃⁱ[ℝ] Euc n) :
    EquidistantSpacing I n where
  classes i := U '' Y.classes i
  isEquidistant := by
    refine ⟨Y.one_le, fun i ↦ (Y.nonempty_classes i).image U, ?_, ?_⟩
    · rintro hI2 i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← dist_eq_norm, U.dist_map, dist_eq_norm]; exact Y.norm_sub_eq_one hij hx hy
    · intro hI1
      obtain ⟨c, r, hr0, hr1, hdist⟩ := Y.isEquidistant.2.2.2 hI1
      refine ⟨U c, r, hr0, hr1, ?_⟩
      rintro i _ ⟨y, hy, rfl⟩
      rw [← dist_eq_norm, U.dist_map, dist_eq_norm]; exact hdist i y hy

section
variable (Y : EquidistantSpacing I n) (U : Euc n ≃ᵃⁱ[ℝ] Euc n)

@[simp] theorem mapAffineIsometryEquiv_classes (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).classes i = U '' Y.classes i := by rfl
@[simp] theorem mapAffineIsometryEquiv_refl :
    Y.mapAffineIsometryEquiv (AffineIsometryEquiv.refl ℝ (Euc n)) = Y := by ext; simp
theorem mapAffineIsometryEquiv_trans (U₁ U₂ : Euc n ≃ᵃⁱ[ℝ] Euc n) :
    (Y.mapAffineIsometryEquiv U₁).mapAffineIsometryEquiv U₂ =
      Y.mapAffineIsometryEquiv (U₁.trans U₂) := by ext; simp [Set.image_image]
@[simp] theorem mapAffineIsometryEquiv_symm_self :
    (Y.mapAffineIsometryEquiv U).mapAffineIsometryEquiv U.symm = Y := by
  rw [mapAffineIsometryEquiv_trans, AffineIsometryEquiv.self_trans_symm,
    mapAffineIsometryEquiv_refl]
@[simp] theorem symm_mapAffineIsometryEquiv_self :
    (Y.mapAffineIsometryEquiv U.symm).mapAffineIsometryEquiv U = Y := by
  rw [mapAffineIsometryEquiv_trans, AffineIsometryEquiv.symm_trans_self,
    mapAffineIsometryEquiv_refl]
theorem mapAffineIsometryEquiv_le_iff {Y₁ Y₂ : EquidistantSpacing I n}
    (U : Euc n ≃ᵃⁱ[ℝ] Euc n) :
    Y₁.mapAffineIsometryEquiv U ≤ Y₂.mapAffineIsometryEquiv U ↔ Y₁ ≤ Y₂ := by
  simp only [le_iff_classes_subset, mapAffineIsometryEquiv_classes,
    Set.image_subset_image_iff U.injective]
@[simp] theorem mapAffineIsometryEquiv_locus :
    (Y.mapAffineIsometryEquiv U).locus = U '' Y.locus := by
  rw [locus_def, locus_def, Set.image_iUnion]; rfl
@[simp] theorem mapAffineIsometryEquiv_classAffineSpan (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).classAffineSpan i =
      (Y.classAffineSpan i).map U.toAffineIsometry.toAffineMap := by
  rw [classAffineSpan_def, classAffineSpan_def, mapAffineIsometryEquiv_classes,
    AffineSubspace.map_span]; rfl
@[simp] theorem mapAffineIsometryEquiv_classDirection (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).classDirection i =
      (Y.classDirection i).map U.linear.toLinearMap := by
  rw [classDirection_def, mapAffineIsometryEquiv_classAffineSpan, AffineSubspace.map_direction]; rfl
@[simp] theorem finrank_classDirection_mapAffineIsometryEquiv (i : Fin I) :
    Module.finrank ℝ ((Y.mapAffineIsometryEquiv U).classDirection i) =
      Module.finrank ℝ (Y.classDirection i) := by
  rw [mapAffineIsometryEquiv_classDirection]; exact U.linear.finrank_map_eq (Y.classDirection i)

private lemma mapAffineIsometryEquiv_center_and_radius (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).center i = U (Y.center i) ∧
      (Y.mapAffineIsometryEquiv U).radius i = Y.radius i := by
  have hc : U (Y.center i) ∈ (Y.mapAffineIsometryEquiv U).classAffineSpan i := by
    rw [mapAffineIsometryEquiv_classAffineSpan]
    exact AffineSubspace.mem_map_of_mem U.toAffineIsometry.toAffineMap
      (Y.center_mem_classAffineSpan i)
  have hdist : ∀ z ∈ (Y.mapAffineIsometryEquiv U).classes i, ‖z - U (Y.center i)‖ = Y.radius i := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← dist_eq_norm, U.dist_map, dist_eq_norm]; exact Y.norm_sub_center_eq_radius hy
  have hpair := (Y.mapAffineIsometryEquiv U).eq_center_and_radius_of_mem_classAffineSpan hc hdist
  exact ⟨hpair.1.symm, hpair.2.symm⟩

@[simp] theorem mapAffineIsometryEquiv_center (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).center i = U (Y.center i) :=
  (Y.mapAffineIsometryEquiv_center_and_radius U i).1
@[simp] theorem mapAffineIsometryEquiv_radius (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).radius i = Y.radius i :=
  (Y.mapAffineIsometryEquiv_center_and_radius U i).2
@[simp] theorem mapAffineIsometryEquiv_centersAffineSpan :
    (Y.mapAffineIsometryEquiv U).centersAffineSpan =
      Y.centersAffineSpan.map U.toAffineIsometry.toAffineMap := by
  rw [centersAffineSpan_def, centersAffineSpan_def, AffineSubspace.map_span]; congr 1; ext x; simp
@[simp] theorem mapAffineIsometryEquiv_centersDirection :
    (Y.mapAffineIsometryEquiv U).centersDirection =
      Y.centersDirection.map U.linear.toLinearMap := by
  rw [centersDirection_def, mapAffineIsometryEquiv_centersAffineSpan,
    AffineSubspace.map_direction]; rfl
@[simp] theorem finrank_centersDirection_mapAffineIsometryEquiv :
    Module.finrank ℝ (Y.mapAffineIsometryEquiv U).centersDirection =
      Module.finrank ℝ Y.centersDirection := by
  rw [mapAffineIsometryEquiv_centersDirection]; exact U.linear.finrank_map_eq Y.centersDirection
theorem mapAffineIsometryEquiv_isMaximal_iff :
    (Y.mapAffineIsometryEquiv U).IsMaximal ↔ Y.IsMaximal := by
  refine ⟨fun hmax Y' hle ↦ ?_, fun hmax Z hle ↦ ?_⟩
  · have heq := hmax (Y'.mapAffineIsometryEquiv U) ((mapAffineIsometryEquiv_le_iff U).mpr hle)
    simpa using congrArg (fun Z ↦ Z.mapAffineIsometryEquiv U.symm) heq
  · have hle' : Y ≤ Z.mapAffineIsometryEquiv U.symm := by
      rwa [← mapAffineIsometryEquiv_le_iff U, symm_mapAffineIsometryEquiv_self]
    simpa using congrArg (fun W ↦ W.mapAffineIsometryEquiv U) (hmax _ hle')
theorem mapAffineIsometryEquiv_centersCoincide_iff :
    (Y.mapAffineIsometryEquiv U).CentersCoincide ↔ Y.CentersCoincide := by
  simp [centersCoincide_iff, U.injective.eq_iff]
theorem mapAffineIsometryEquiv_isMaximalCoinciding_iff :
    (Y.mapAffineIsometryEquiv U).IsMaximalCoinciding ↔ Y.IsMaximalCoinciding := by
  rw [isMaximalCoinciding_iff, isMaximalCoinciding_iff, mapAffineIsometryEquiv_isMaximal_iff,
    mapAffineIsometryEquiv_centersCoincide_iff]
theorem mapAffineIsometryEquiv_isMaximalNonCoinciding_iff :
    (Y.mapAffineIsometryEquiv U).IsMaximalNonCoinciding ↔ Y.IsMaximalNonCoinciding := by
  rw [isMaximalNonCoinciding_iff, isMaximalNonCoinciding_iff, mapAffineIsometryEquiv_isMaximal_iff,
    mapAffineIsometryEquiv_centersCoincide_iff]
theorem mapAffineIsometryEquiv_isInnerClass_iff (i : Fin I) :
    (Y.mapAffineIsometryEquiv U).IsInnerClass i ↔ Y.IsInnerClass i := by
  rw [isInnerClass_iff, isInnerClass_iff]
  have himg : (Y.mapAffineIsometryEquiv U).center '' ({i}ᶜ : Set (Fin I)) =
      (U.toAffineIsometry.toAffineMap : Euc n → Euc n) ''
        (Y.center '' ({i}ᶜ : Set (Fin I))) := by ext x; simp
  rw [mapAffineIsometryEquiv_center, himg,
    ← AffineMap.image_convexHull U.toAffineIsometry.toAffineMap]
  change U (Y.center i) ∈ U '' convexHull ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) ↔ _
  exact ⟨fun ⟨y, hy, hyu⟩ ↦ U.injective hyu ▸ hy, fun hy ↦ ⟨_, hy, rfl⟩⟩

end

/-- Every maximal equidistant spacing in $\mathbb{R}^n$ with $1 \le n$ has at least one class of
positive dimension. -/
theorem IsMaximal.exists_finrank_classDirection_pos {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hn : 1 ≤ n) :
    ∃ i : Fin I, 0 < Module.finrank ℝ (Y.classDirection i) := by
  by_contra! hall
  have h0 : ∀ i : Fin I, Module.finrank ℝ (Y.classDirection i) = 0 := fun i ↦
    Nat.eq_zero_of_le_zero (hall i)
  have hr0 : ∀ i : Fin I, Y.radius i = 0 := fun i ↦
    (Y.radius_eq_zero_iff_finrank_classDirection_eq_zero i).mpr (h0 i)
  rcases le_or_gt 2 I with hI2 | hI1
  · have hp : ∀ i j : Fin I, i ≠ j → ‖Y.center i - Y.center j‖ = 1 := fun i j hij ↦ by
      apply norm_eq_one_of_sq_iso; rw [Y.norm_center_sub_center_sq hij, hr0 i, hr0 j]; ring
    have hind := affineIndependent_of_pairwise_norm_sub_eq zero_lt_one hp
    let i₀ : Fin I := ⟨0, Y.one_le⟩
    have hnot := hind.notMem_affineSpan_sdiff i₀ Set.univ
    have hsdiff : (Set.univ \ {i₀} : Set (Fin I)) = {i₀}ᶜ := by ext k; simp
    rw [hsdiff] at hnot; exact hnot (hY.center_mem_affineSpan_compl hI2 i₀)
  · have hIeq : I = 1 := by have := Y.one_le; omega
    have hc : Y.CentersCoincide := fun a b ↦ by
      subst hIeq; exact congrArg Y.center (Subsingleton.elim a b)
    have hc0 := Y.centersCoincide_iff_finrank_centersDirection_eq_zero.mp hc
    have hdim := hY.finrank_centersDirection_add_sum_finrank_classDirection
    simp only [hc0, h0, Finset.sum_const_zero, add_zero] at hdim; omega

/-- Every maximal equidistant spacing in $\mathbb{R}^n$ with $1 \le n$ has at least one class of
positive radius. -/
theorem IsMaximal.exists_radius_pos {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hn : 1 ≤ n) : ∃ i : Fin I, 0 < Y.radius i :=
  let ⟨i, hi⟩ := hY.exists_finrank_classDirection_pos hn
  ⟨i, (Y.radius_pos_iff_finrank_classDirection_pos i).mpr hi⟩

end EquidistantSpacing

/-- Two equidistant spacings `Y` and `Y'` are *trivially isomorphic by `U`* when `U ∈ E(n)` maps
each class `Y'_i` onto `Y_i`. -/
@[expose] def IsTriviallyIsomorphicBy {I n : ℕ} (Y Y' : EquidistantSpacing I n)
    (U : Euc n ≃ᵃⁱ[ℝ] Euc n) : Prop := ∀ i : Fin I, U '' Y'.classes i = Y.classes i
theorem isTriviallyIsomorphicBy_def {I n : ℕ} (Y Y' : EquidistantSpacing I n)
    (U : Euc n ≃ᵃⁱ[ℝ] Euc n) :
    IsTriviallyIsomorphicBy Y Y' U = ∀ i : Fin I, U '' Y'.classes i = Y.classes i := by rfl
@[simp] theorem isTriviallyIsomorphicBy_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {U : Euc n ≃ᵃⁱ[ℝ] Euc n} :
    IsTriviallyIsomorphicBy Y Y' U ↔ ∀ i : Fin I, U '' Y'.classes i = Y.classes i := by rfl

theorem isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} {U : Euc n ≃ᵃⁱ[ℝ] Euc n} :
    IsTriviallyIsomorphicBy Y Y' U ↔ Y = Y'.mapAffineIsometryEquiv U := by
  rw [EquidistantSpacing.ext_iff, funext_iff]; exact forall_congr' fun _ ↦ eq_comm

/-- Two equidistant spacings `Y` and `Y'` are *trivially isomorphic* when some Euclidean rigid
motion `U ∈ E(n)` maps each class of `Y'` onto the corresponding class of `Y`. -/
@[expose] def AreTriviallyIsomorphic {I n : ℕ} (Y Y' : EquidistantSpacing I n) : Prop :=
  ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n, IsTriviallyIsomorphicBy Y Y' U
theorem areTriviallyIsomorphic_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) :
    AreTriviallyIsomorphic Y Y' =
      ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n, IsTriviallyIsomorphicBy Y Y' U := by rfl
@[simp] theorem areTriviallyIsomorphic_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n} :
    AreTriviallyIsomorphic Y Y' ↔
      ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n, IsTriviallyIsomorphicBy Y Y' U := by rfl
theorem AreTriviallyIsomorphic.refl {I n : ℕ} (Y : EquidistantSpacing I n) :
    AreTriviallyIsomorphic Y Y := ⟨AffineIsometryEquiv.refl ℝ _, fun _ ↦ by simp⟩
theorem AreTriviallyIsomorphic.symm {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreTriviallyIsomorphic Y Y') : AreTriviallyIsomorphic Y' Y := by
  obtain ⟨U, hU⟩ := h; rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv] at hU
  exact ⟨U.symm, isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mpr <|
    by rw [hU, EquidistantSpacing.mapAffineIsometryEquiv_symm_self]⟩
theorem AreTriviallyIsomorphic.trans {I n : ℕ} {Y₁ Y₂ Y₃ : EquidistantSpacing I n}
    (h₁₂ : AreTriviallyIsomorphic Y₁ Y₂) (h₂₃ : AreTriviallyIsomorphic Y₂ Y₃) :
    AreTriviallyIsomorphic Y₁ Y₃ := by
  obtain ⟨U₁, hU₁⟩ := h₁₂; obtain ⟨U₂, hU₂⟩ := h₂₃
  rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv] at hU₁ hU₂
  exact ⟨U₂.trans U₁, isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mpr <|
    by rw [hU₁, hU₂, EquidistantSpacing.mapAffineIsometryEquiv_trans]⟩
theorem equivalence_areTriviallyIsomorphic (I n : ℕ) :
    Equivalence (@AreTriviallyIsomorphic I n) :=
  ⟨AreTriviallyIsomorphic.refl, AreTriviallyIsomorphic.symm, AreTriviallyIsomorphic.trans⟩

/-- Two equidistant spacings `Y` and `Y'` are *proper-rigid isomorphic* when they are trivially
isomorphic via an orientation-preserving rigid motion (`det U.linear = 1`). -/
@[expose] def AreProperRigidIsomorphic {I n : ℕ} (Y Y' : EquidistantSpacing I n) : Prop :=
  ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n, LinearMap.det U.linear.toLinearMap = 1 ∧ IsTriviallyIsomorphicBy Y Y' U
theorem areProperRigidIsomorphic_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) :
    AreProperRigidIsomorphic Y Y' = ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n,
      LinearMap.det U.linear.toLinearMap = 1 ∧ IsTriviallyIsomorphicBy Y Y' U := by rfl
@[simp] theorem areProperRigidIsomorphic_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n} :
    AreProperRigidIsomorphic Y Y' ↔ ∃ U : Euc n ≃ᵃⁱ[ℝ] Euc n,
      LinearMap.det U.linear.toLinearMap = 1 ∧ IsTriviallyIsomorphicBy Y Y' U := by rfl
theorem AreProperRigidIsomorphic.to_areTriviallyIsomorphic {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (h : AreProperRigidIsomorphic Y Y') :
    AreTriviallyIsomorphic Y Y' := let ⟨U, _, hU⟩ := h; ⟨U, hU⟩
theorem AreProperRigidIsomorphic.refl {I n : ℕ} (Y : EquidistantSpacing I n) :
    AreProperRigidIsomorphic Y Y :=
  ⟨AffineIsometryEquiv.refl ℝ _, LinearMap.det_id, fun _ ↦ by simp⟩
theorem AreProperRigidIsomorphic.symm {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreProperRigidIsomorphic Y Y') : AreProperRigidIsomorphic Y' Y := by
  obtain ⟨U, hdet, hU⟩ := h; rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv] at hU
  have hmul : LinearMap.det (U.symm.linear.toLinearMap.comp U.linear.toLinearMap) =
      LinearMap.det (LinearMap.id : Euc n →ₗ[ℝ] _) := by congr 1; ext x; simp
  rw [LinearMap.det_comp, LinearMap.det_id, hdet, mul_one] at hmul
  exact ⟨U.symm, hmul, isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mpr <|
    by rw [hU, EquidistantSpacing.mapAffineIsometryEquiv_symm_self]⟩
theorem AreProperRigidIsomorphic.trans {I n : ℕ} {Y₁ Y₂ Y₃ : EquidistantSpacing I n}
    (h₁₂ : AreProperRigidIsomorphic Y₁ Y₂) (h₂₃ : AreProperRigidIsomorphic Y₂ Y₃) :
    AreProperRigidIsomorphic Y₁ Y₃ := by
  obtain ⟨U₁, hdet₁, hU₁⟩ := h₁₂; obtain ⟨U₂, hdet₂, hU₂⟩ := h₂₃
  rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv] at hU₁ hU₂
  have hdet : LinearMap.det (U₂.trans U₁).linear.toLinearMap = 1 := by
    change LinearMap.det (U₁.linear.toLinearMap.comp U₂.linear.toLinearMap) = 1
    rw [LinearMap.det_comp, hdet₁, hdet₂, mul_one]
  exact ⟨U₂.trans U₁, hdet, isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mpr <|
    by rw [hU₁, hU₂, EquidistantSpacing.mapAffineIsometryEquiv_trans]⟩

/-- On maximal equidistant spacings, full Euclidean rigid isomorphism (`E(n)`) coincides with
proper rigid isomorphism (`det = 1`, rotations and translations). -/
theorem EquidistantSpacing.IsMaximal.areTriviallyIsomorphic_iff_areProperRigidIsomorphic
    {I n : ℕ} {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    AreTriviallyIsomorphic Y Y' ↔ AreProperRigidIsomorphic Y Y' := by
  refine ⟨?_, AreProperRigidIsomorphic.to_areTriviallyIsomorphic⟩
  rintro ⟨U, hU⟩
  let stdB := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet_sq : (LinearMap.det U.linear.toLinearMap) ^ 2 = 1 := by
    change (LinearMap.det U.linearIsometryEquiv.toLinearMap) ^ 2 = 1
    rw [← LinearMap.det_toMatrix stdB.toBasis]
    simpa [sq] using
      (Matrix.det_of_mem_unitary (U.linearIsometryEquiv.toMatrix_mem_unitaryGroup stdB stdB)).2
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · exact ⟨U, hdet1, hU⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · linarith [LinearMap.det_eq_one_of_subsingleton U.linear.toLinearMap]
    · obtain ⟨i₀, hpos⟩ := hY.exists_finrank_classDirection_pos hn_pos
      let b₀ := stdOrthonormalBasis ℝ (Y.classDirection i₀)
      let u : Euc n := (b₀ ⟨0, hpos⟩ : Euc n)
      have hu_mem : u ∈ Y.classDirection i₀ := (b₀ ⟨0, hpos⟩).2
      have hu_ne : u ≠ 0 := fun h0 ↦ by
        have hn1 : ‖u‖ = 1 := (Submodule.norm_coe _).trans (b₀.orthonormal.1 _)
        simp [h0] at hn1
      let L : Euc n ≃ₗᵢ[ℝ] Euc n := (Submodule.span ℝ {u})ᗮ.reflection
      have hdet_L : LinearMap.det L.toLinearMap = -1 := by
        dsimp only [L]; rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton hu_ne, pow_one]
      let R : Euc n ≃ᵃⁱ[ℝ] Euc n :=
        (AffineIsometryEquiv.vaddConst ℝ (-Y.center i₀)).trans
          (L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (Y.center i₀)))
      have hR_apply : ∀ x, R x = L (x - Y.center i₀) + Y.center i₀ := fun x ↦ by
        simp [R, vadd_eq_add, sub_eq_add_neg, add_comm]
      have hR_inv : ∀ x, R (R x) = x := fun x ↦ by
        rw [hR_apply, hR_apply, add_sub_cancel_right]
        dsimp only [L]; rw [Submodule.reflection_reflection, sub_add_cancel]
      have hR_mem_cls : ∀ j : Fin I, ∀ y ∈ Y.classes j, R y ∈ Y.classes j := fun j y hy ↦ by
        rw [Y.classes_eq_sphere_inter_of_isMaximal hY j] at hy ⊢
        obtain ⟨hys, hyA⟩ := hy
        have hdiff : R y - Y.center j = L (y - Y.center j) := by
          have horth : Y.center j - Y.center i₀ ∈ (Submodule.span ℝ {u})ᗮ := by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
            exact (Y.classDirection_ortho_centersDirection i₀).inner_eq hu_mem
              (AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan j)
                (Y.center_mem_centersAffineSpan i₀))
          have hlin : L (y - Y.center i₀) = L (y - Y.center j) + L (Y.center j - Y.center i₀) := by
            rw [← map_add]; congr 1; abel
          rw [hR_apply, hlin, Submodule.reflection_mem_subspace_eq_self horth]; abel
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_sphere, dist_eq_norm] at hys ⊢; rw [hdiff, L.norm_map, hys]
        · have hw : y - Y.center j ∈ Y.classDirection j :=
            AffineSubspace.vsub_mem_direction hyA (Y.center_mem_classAffineSpan j)
          have hLw : L (y - Y.center j) ∈ Y.classDirection j := by
            by_cases hji : j = i₀
            · subst hji; dsimp only [L]
              rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal_val]
              have hp : (((Submodule.span ℝ {u}).starProjection (y - Y.center j) : _) : Euc n) ∈
                  Y.classDirection j :=
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
                  (Submodule.starProjection_apply_mem _ _)
              exact (Y.classDirection j).sub_mem
                (nsmul_mem ((Y.classDirection j).sub_mem hw hp) 2) hw
            · have horth_w : y - Y.center j ∈ (Submodule.span ℝ {u})ᗮ := by
                rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
                exact (Y.classDirection_ortho (Ne.symm hji)).inner_eq hu_mem hw
              dsimp only [L]; rw [Submodule.reflection_mem_subspace_eq_self horth_w]; exact hw
          rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq (Y.center_mem_classAffineSpan j),
            AffineSubspace.mem_mk', vsub_eq_sub, hdiff]; exact hLw
      have hR_img : ∀ j : Fin I, R '' Y.classes j = Y.classes j := fun j ↦ by
        ext z; simp only [Set.mem_image]
        exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hR_mem_cls j y hy,
          fun hz ↦ ⟨R z, hR_mem_cls j z hz, hR_inv z⟩⟩
      refine ⟨U.trans R, ?_, fun j ↦ ?_⟩
      · have hR_lin : R.linear.toLinearMap = L.toLinearMap := LinearMap.ext fun x ↦ by
          have hm := R.map_vadd (Y.center i₀) x
          rw [vadd_eq_add, vadd_eq_add, hR_apply, hR_apply, add_sub_cancel_right, sub_self,
            map_zero, zero_add] at hm
          exact add_right_cancel hm.symm
        change LinearMap.det (R.linear.toLinearMap.comp U.linear.toLinearMap) = 1
        rw [LinearMap.det_comp, hR_lin, hdet_L, hdet_neg1]; ring
      · change (R ∘ U) '' Y'.classes j = Y.classes j; rw [Set.image_comp, hU j, hR_img j]

namespace EquidistantSpacing

variable {I n : ℕ} (Y : EquidistantSpacing I n) (σ : Fin I ≃ Fin I)

/-- Reindexing (permuting) the classes of an equidistant spacing `Y` along a bijection
`σ : Fin I ≃ Fin I`. -/
def permuteClasses : EquidistantSpacing I n where
  classes i := Y.classes (σ i)
  isEquidistant := (Y.restrict σ.toEmbedding Y.one_le).isEquidistant

@[simp] theorem permuteClasses_classes (i : Fin I) :
    (Y.permuteClasses σ).classes i = Y.classes (σ i) := by rfl
@[simp] theorem permuteClasses_refl : Y.permuteClasses (Equiv.refl (Fin I)) = Y := by ext; rfl
theorem permuteClasses_trans (σ₁ σ₂ : Fin I ≃ Fin I) :
    (Y.permuteClasses σ₁).permuteClasses σ₂ = Y.permuteClasses (σ₂.trans σ₁) := by ext; rfl
@[simp] theorem permuteClasses_symm_self : (Y.permuteClasses σ).permuteClasses σ.symm = Y := by
  ext; simp
@[simp] theorem symm_permuteClasses_self : (Y.permuteClasses σ.symm).permuteClasses σ = Y := by
  ext; simp
theorem mapAffineIsometryEquiv_permuteClasses (U : Euc n ≃ᵃⁱ[ℝ] Euc n) :
    (Y.permuteClasses σ).mapAffineIsometryEquiv U =
      (Y.mapAffineIsometryEquiv U).permuteClasses σ := by ext; rfl
@[simp] theorem permuteClasses_locus : (Y.permuteClasses σ).locus = Y.locus := by
  ext x; simp only [mem_locus_iff, permuteClasses_classes]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
@[simp] theorem permuteClasses_classAffineSpan (i : Fin I) :
    (Y.permuteClasses σ).classAffineSpan i = Y.classAffineSpan (σ i) := by
  rw [classAffineSpan_def, classAffineSpan_def, permuteClasses_classes]
@[simp] theorem permuteClasses_classDirection (i : Fin I) :
    (Y.permuteClasses σ).classDirection i = Y.classDirection (σ i) := by
  rw [classDirection_def, permuteClasses_classAffineSpan, classDirection_def]
@[simp] theorem permuteClasses_center (i : Fin I) :
    (Y.permuteClasses σ).center i = Y.center (σ i) := by
  exact Y.restrict_center σ.toEmbedding Y.one_le i
@[simp] theorem permuteClasses_radius (i : Fin I) :
    (Y.permuteClasses σ).radius i = Y.radius (σ i) := by
  exact Y.restrict_radius σ.toEmbedding Y.one_le i
@[simp] theorem permuteClasses_centersAffineSpan :
    (Y.permuteClasses σ).centersAffineSpan = Y.centersAffineSpan := by
  rw [centersAffineSpan_def, centersAffineSpan_def]; congr 1; ext x
  simp only [Set.mem_range, permuteClasses_center]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
@[simp] theorem permuteClasses_centersDirection :
    (Y.permuteClasses σ).centersDirection = Y.centersDirection := by
  rw [centersDirection_def, permuteClasses_centersAffineSpan, centersDirection_def]
theorem permuteClasses_le_iff {Y₁ Y₂ : EquidistantSpacing I n} (σ : Fin I ≃ Fin I) :
    Y₁.permuteClasses σ ≤ Y₂.permuteClasses σ ↔ Y₁ ≤ Y₂ := by
  simp only [le_iff_classes_subset, permuteClasses_classes]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
theorem permuteClasses_isMaximal_iff : (Y.permuteClasses σ).IsMaximal ↔ Y.IsMaximal := by
  refine ⟨fun hmax Y' hle ↦ ?_, fun hmax Z hle ↦ ?_⟩
  · have heq := hmax (Y'.permuteClasses σ) ((permuteClasses_le_iff σ).mpr hle)
    simpa using congrArg (fun Z ↦ Z.permuteClasses σ.symm) heq
  · have hle' : Y ≤ Z.permuteClasses σ.symm := by
      rwa [← permuteClasses_le_iff σ, symm_permuteClasses_self]
    simpa using congrArg (fun W ↦ W.permuteClasses σ) (hmax _ hle')
theorem permuteClasses_centersCoincide_iff :
    (Y.permuteClasses σ).CentersCoincide ↔ Y.CentersCoincide := by
  simp only [centersCoincide_iff, permuteClasses_center]
  exact ⟨fun h i j ↦ by simpa using h (σ.symm i) (σ.symm j), fun h i j ↦ h (σ i) (σ j)⟩
theorem permuteClasses_isMaximalCoinciding_iff :
    (Y.permuteClasses σ).IsMaximalCoinciding ↔ Y.IsMaximalCoinciding := by
  rw [isMaximalCoinciding_iff, isMaximalCoinciding_iff, permuteClasses_isMaximal_iff,
    permuteClasses_centersCoincide_iff]
theorem permuteClasses_isMaximalNonCoinciding_iff :
    (Y.permuteClasses σ).IsMaximalNonCoinciding ↔ Y.IsMaximalNonCoinciding := by
  rw [isMaximalNonCoinciding_iff, isMaximalNonCoinciding_iff, permuteClasses_isMaximal_iff,
    permuteClasses_centersCoincide_iff]
theorem permuteClasses_isInnerClass_iff (i : Fin I) :
    (Y.permuteClasses σ).IsInnerClass i ↔ Y.IsInnerClass (σ i) := by
  rw [isInnerClass_iff, isInnerClass_iff, permuteClasses_center]
  have himg : (Y.permuteClasses σ).center '' ({i}ᶜ : Set (Fin I)) =
      Y.center '' ({σ i}ᶜ : Set (Fin I)) := by
    ext x
    simp only [Set.mem_image, permuteClasses_center, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hji, hj⟩ ↦ ⟨σ j, σ.injective.ne hji, hj⟩,
      fun ⟨k, hk, hkx⟩ ↦ ⟨σ.symm k, fun h ↦ hk (by rw [← h, σ.apply_symm_apply]), by simp [hkx]⟩⟩
  rw [himg]

end EquidistantSpacing

/-! ### Section 2: Squash and Stretch Isometries -/

/-- A map $f : \mathbb{R}^n \to \mathbb{R}^n$ is a *squash and stretch of `Y`* when $f$ is
injective on the set of class centers $\{c_1, \dots, c_I\}$ and acts on each $V_i$ relative to
$c_i$ as a nonzero dilation $f(v + c_i) - f(c_i) = \alpha_i v$ ($\alpha_i \neq 0$). -/
@[expose] def IsSquashStretchOf {I n : ℕ} (Y : EquidistantSpacing I n) (f : Euc n → Euc n) :
    Prop :=
  Set.InjOn f (Set.range Y.center) ∧ ∀ i : Fin I, ∃ α : ℝ, α ≠ 0 ∧
    ∀ v ∈ Y.classDirection i, f (v + Y.center i) - f (Y.center i) = α • v
theorem isSquashStretchOf_def {I n : ℕ} (Y : EquidistantSpacing I n) (f : Euc n → Euc n) :
    IsSquashStretchOf Y f = (Set.InjOn f (Set.range Y.center) ∧ ∀ i : Fin I, ∃ α : ℝ, α ≠ 0 ∧
      ∀ v ∈ Y.classDirection i, f (v + Y.center i) - f (Y.center i) = α • v) := by rfl
@[simp] theorem isSquashStretchOf_iff {I n : ℕ} {Y : EquidistantSpacing I n} {f : Euc n → Euc n} :
    IsSquashStretchOf Y f ↔ Set.InjOn f (Set.range Y.center) ∧ ∀ i : Fin I, ∃ α : ℝ, α ≠ 0 ∧
      ∀ v ∈ Y.classDirection i, f (v + Y.center i) - f (Y.center i) = α • v := by rfl

/-- `Y` and `Y'` are *squash and stretch isomorphic by `f`* when `f` is a squash and stretch of `Y`
and maps each class `Y.classes i` onto `Y'.classes i`. -/
@[expose] def IsSquashStretchIsoBy {I n : ℕ} (Y Y' : EquidistantSpacing I n) (f : Euc n → Euc n) :
    Prop :=
  IsSquashStretchOf Y f ∧ ∀ i : Fin I, f '' Y.classes i = Y'.classes i
theorem isSquashStretchIsoBy_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) (f : Euc n → Euc n) :
    IsSquashStretchIsoBy Y Y' f =
      (IsSquashStretchOf Y f ∧ ∀ i : Fin I, f '' Y.classes i = Y'.classes i) := by rfl
@[simp] theorem isSquashStretchIsoBy_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {f : Euc n → Euc n} : IsSquashStretchIsoBy Y Y' f ↔
      IsSquashStretchOf Y f ∧ ∀ i : Fin I, f '' Y.classes i = Y'.classes i := by rfl

/-- Two equidistant spacings `Y` and `Y'` are *squash and stretch isomorphic* when some squash and
stretch `f` of `Y` maps each class of `Y` onto the corresponding class of `Y'`. -/
@[expose] def AreSquashStretchIsomorphic {I n : ℕ} (Y Y' : EquidistantSpacing I n) : Prop :=
  ∃ f : Euc n → Euc n, IsSquashStretchIsoBy Y Y' f
theorem areSquashStretchIsomorphic_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) :
    AreSquashStretchIsomorphic Y Y' = ∃ f : Euc n → Euc n, IsSquashStretchIsoBy Y Y' f := by rfl
@[simp] theorem areSquashStretchIsomorphic_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n} :
    AreSquashStretchIsomorphic Y Y' ↔ ∃ f : Euc n → Euc n, IsSquashStretchIsoBy Y Y' f := by rfl

/-- Pointwise evaluation of a squash and stretch `f` on `Y.classAffineSpan i`. -/
theorem IsSquashStretchOf.apply_of_mem_classAffineSpan {I n : ℕ} {Y : EquidistantSpacing I n}
    {f : Euc n → Euc n} {i : Fin I} {α : ℝ}
    (hα : ∀ v ∈ Y.classDirection i, f (v + Y.center i) - f (Y.center i) = α • v)
    {x : Euc n} (hx : x ∈ Y.classAffineSpan i) :
    f x = f (Y.center i) + α • (x - Y.center i) := by
  have hd := hα (x - Y.center i)
    (AffineSubspace.vsub_mem_direction hx (Y.center_mem_classAffineSpan i))
  rw [sub_add_cancel] at hd; rw [← hd]; abel

private alias apply_eq_center_add_smul := IsSquashStretchOf.apply_of_mem_classAffineSpan

section
variable {I n : ℕ} {Y Y' : EquidistantSpacing I n} {f : Euc n → Euc n}

/-- First property of squash and stretch maps (`mk'` form): `f` maps `Y.classAffineSpan i` onto
`AffineSubspace.mk' (f (Y.center i)) (Y.classDirection i)`. -/
theorem IsSquashStretchOf.image_classAffineSpan_eq_mk' (hf : IsSquashStretchOf Y f) (i : Fin I) :
    f '' (Y.classAffineSpan i : Set (Euc n)) =
      (AffineSubspace.mk' (f (Y.center i)) (Y.classDirection i) : Set (Euc n)) := by
  obtain ⟨α, hα0, hα⟩ := hf.2 i
  ext z; simp only [Set.mem_image, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩; rw [apply_eq_center_add_smul hα hx, add_sub_cancel_left]
    exact (Y.classDirection i).smul_mem α
      (AffineSubspace.vsub_mem_direction hx (Y.center_mem_classAffineSpan i))
  · let x := α⁻¹ • (z - f (Y.center i)) + Y.center i
    have hx : x ∈ Y.classAffineSpan i := AffineSubspace.vadd_mem_of_mem_direction
      ((Y.classDirection i).smul_mem α⁻¹ hz) (Y.center_mem_classAffineSpan i)
    refine ⟨x, hx, ?_⟩
    rw [apply_eq_center_add_smul hα hx]; dsimp only [x]
    rw [add_sub_cancel_right, smul_inv_smul₀ hα0]; abel

/-- First property of squash and stretch maps (translation form): `f '' Y.classAffineSpan i` is the
translate of `Y.classAffineSpan i` by `f (Y.center i) - Y.center i`. -/
theorem IsSquashStretchOf.image_classAffineSpan_eq_translate (hf : IsSquashStretchOf Y f)
    (i : Fin I) : f '' (Y.classAffineSpan i : Set (Euc n)) =
      ((f (Y.center i) - Y.center i) + ·) '' (Y.classAffineSpan i : Set (Euc n)) := by
  rw [hf.image_classAffineSpan_eq_mk' i]
  ext z; simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_image]
  refine ⟨fun hz ↦ ⟨(z - f (Y.center i)) + Y.center i,
    AffineSubspace.vadd_mem_of_mem_direction hz (Y.center_mem_classAffineSpan i), by abel⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  rw [show (f (Y.center i) - Y.center i + x) - f (Y.center i) = x - Y.center i by abel]
  exact AffineSubspace.vsub_mem_direction hx (Y.center_mem_classAffineSpan i)

theorem IsSquashStretchOf.injOn_classAffineSpan (hf : IsSquashStretchOf Y f) (i : Fin I) :
    Set.InjOn f (Y.classAffineSpan i : Set (Euc n)) := by
  obtain ⟨α, hα0, hα⟩ := hf.2 i; intro x₁ hx₁ x₂ hx₂ heq
  rw [apply_eq_center_add_smul hα hx₁, apply_eq_center_add_smul hα hx₂] at heq
  exact sub_left_inj.mp (smul_right_injective _ hα0 (add_left_cancel heq))

theorem IsSquashStretchOf.bijOn_classAffineSpan (hf : IsSquashStretchOf Y f) (i : Fin I) :
    Set.BijOn f (Y.classAffineSpan i : Set (Euc n)) (f '' (Y.classAffineSpan i : Set (Euc n))) :=
  (hf.injOn_classAffineSpan i).bijOn_image

theorem IsSquashStretchOf.bijOn_classAffineSpan_mk' (hf : IsSquashStretchOf Y f) (i : Fin I) :
    Set.BijOn f (Y.classAffineSpan i : Set (Euc n))
      (AffineSubspace.mk' (f (Y.center i)) (Y.classDirection i) : Set (Euc n)) := by
  rw [← hf.image_classAffineSpan_eq_mk' i]; exact hf.bijOn_classAffineSpan i

/-- Second property of squash and stretch maps: if `IsSquashStretchIsoBy Y Y' f`, then `f` is
injective on `Y.locus = ⋃ i, Y.classes i`. -/
theorem IsSquashStretchIsoBy.injOn_locus (hiso : IsSquashStretchIsoBy Y Y' f) :
    Set.InjOn f Y.locus := by
  intro x₁ hx₁ x₂ hx₂ heq
  obtain ⟨i, hxi⟩ := Y.mem_locus_iff.mp hx₁; obtain ⟨j, hxj⟩ := Y.mem_locus_iff.mp hx₂
  by_cases hij : i = j
  · subst hij
    exact hiso.1.injOn_classAffineSpan i (Y.classes_subset_classAffineSpan i hxi)
      (Y.classes_subset_classAffineSpan i hxj) heq
  · have hy₁ : f x₁ ∈ Y'.classes i := hiso.2 i ▸ Set.mem_image_of_mem f hxi
    have hy₂ : f x₁ ∈ Y'.classes j := heq ▸ (hiso.2 j ▸ Set.mem_image_of_mem f hxj)
    exact False.elim (Set.disjoint_left.mp (Y'.disjoint_classes hij) hy₁ hy₂)

theorem IsSquashStretchIsoBy.classAffineSpan_eq (hiso : IsSquashStretchIsoBy Y Y' f) (i : Fin I) :
    Y'.classAffineSpan i = AffineSubspace.mk' (f (Y.center i)) (Y.classDirection i) := by
  obtain ⟨α, hα0, hα⟩ := hiso.1.2 i
  let T : Euc n →ᵃ[ℝ] Euc n :=
    { toFun := fun x ↦ f (Y.center i) + α • (x - Y.center i)
      linear := α • LinearMap.id
      map_vadd' := fun _ _ ↦ by simp [vadd_eq_add]; module }
  have himg : Y'.classes i = T '' Y.classes i := by
    rw [← hiso.2 i]
    exact Set.image_congr fun x hx ↦
      apply_eq_center_add_smul hα (Y.classes_subset_classAffineSpan i hx)
  rw [EquidistantSpacing.classAffineSpan_def, himg, ← AffineSubspace.map_span,
    ← EquidistantSpacing.classAffineSpan_def]
  apply AffineSubspace.ext_of_direction_eq
  · rw [AffineSubspace.map_direction, AffineSubspace.direction_mk',
      ← EquidistantSpacing.classDirection_def]
    change (Y.classDirection i).map (α • LinearMap.id) = Y.classDirection i
    ext w; simp only [Submodule.mem_map, LinearMap.smul_apply, LinearMap.id_apply]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (Y.classDirection i).smul_mem α hv,
      fun hw ↦ ⟨α⁻¹ • w, (Y.classDirection i).smul_mem α⁻¹ hw, smul_inv_smul₀ hα0 w⟩⟩
  · refine ⟨T (Y.center i), AffineSubspace.mem_map_of_mem T (Y.center_mem_classAffineSpan i), ?_⟩
    have hTc : T (Y.center i) = f (Y.center i) := by simp [T]
    rw [hTc]; exact AffineSubspace.self_mem_mk' _ _

theorem IsSquashStretchIsoBy.classDirection_eq (hiso : IsSquashStretchIsoBy Y Y' f) (i : Fin I) :
    Y'.classDirection i = Y.classDirection i := by
  rw [EquidistantSpacing.classDirection_def, hiso.classAffineSpan_eq i,
    AffineSubspace.direction_mk']

theorem IsSquashStretchIsoBy.center_and_radius_eq (hiso : IsSquashStretchIsoBy Y Y' f) {i : Fin I}
    {α : ℝ} (hα : ∀ v ∈ Y.classDirection i, f (v + Y.center i) - f (Y.center i) = α • v) :
    Y'.center i = f (Y.center i) ∧ Y'.radius i = |α| * Y.radius i := by
  have hc : f (Y.center i) ∈ Y'.classAffineSpan i := by
    rw [hiso.classAffineSpan_eq i]; exact AffineSubspace.self_mem_mk' _ _
  have hdist : ∀ z ∈ Y'.classes i, ‖z - f (Y.center i)‖ = |α| * Y.radius i := by
    rw [← hiso.2 i]; rintro _ ⟨y, hy, rfl⟩
    rw [apply_eq_center_add_smul hα (Y.classes_subset_classAffineSpan i hy),
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Y.norm_sub_center_eq_radius hy]
  have hpair := Y'.eq_center_and_radius_of_mem_classAffineSpan hc hdist
  exact ⟨hpair.1.symm, hpair.2.symm⟩

theorem IsSquashStretchIsoBy.center_eq (hiso : IsSquashStretchIsoBy Y Y' f) (i : Fin I) :
    Y'.center i = f (Y.center i) := let ⟨_, _, hα⟩ := hiso.1.2 i; (hiso.center_and_radius_eq hα).1
theorem IsSquashStretchIsoBy.radius_pos_iff (hiso : IsSquashStretchIsoBy Y Y' f) (i : Fin I) :
    0 < Y'.radius i ↔ 0 < Y.radius i := by
  rw [Y'.radius_pos_iff_finrank_classDirection_pos, Y.radius_pos_iff_finrank_classDirection_pos,
    hiso.classDirection_eq i]
theorem IsSquashStretchIsoBy.radius_eq_zero_iff (hiso : IsSquashStretchIsoBy Y Y' f) (i : Fin I) :
    Y'.radius i = 0 ↔ Y.radius i = 0 := by
  rw [Y'.radius_eq_zero_iff_finrank_classDirection_eq_zero,
    Y.radius_eq_zero_iff_finrank_classDirection_eq_zero, hiso.classDirection_eq i]
theorem IsSquashStretchIsoBy.center_eq_center_iff (hiso : IsSquashStretchIsoBy Y Y' f)
    (i j : Fin I) : Y'.center i = Y'.center j ↔ Y.center i = Y.center j := by
  rw [hiso.center_eq i, hiso.center_eq j]
  exact ⟨fun h ↦ hiso.1.1 (Set.mem_range_self i) (Set.mem_range_self j) h, congrArg f⟩
theorem IsSquashStretchIsoBy.centersCoincide_iff (hiso : IsSquashStretchIsoBy Y Y' f) :
    Y'.CentersCoincide ↔ Y.CentersCoincide := by
  simp only [EquidistantSpacing.centersCoincide_iff, hiso.center_eq_center_iff]

end

/-- Intersection structure of minimal class affine hulls: if `x ∈ Y.classAffineSpan i` and
`x ∈ Y.classAffineSpan j` with `i ≠ j`, then `Y.center i = Y.center j` and `x = Y.center i`. -/
theorem EquidistantSpacing.eq_center_of_mem_classAffineSpan_inter {I n : ℕ}
    (Y : EquidistantSpacing I n) {i j : Fin I} (hij : i ≠ j)
    {x : Euc n} (hxi : x ∈ Y.classAffineSpan i) (hxj : x ∈ Y.classAffineSpan j) :
    Y.center i = Y.center j ∧ x = Y.center i := by
  have hvi := AffineSubspace.vsub_mem_direction hxi (Y.center_mem_classAffineSpan i)
  have hvj := AffineSubspace.vsub_mem_direction hxj (Y.center_mem_classAffineSpan j)
  have hcdiff_dir := AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan j)
    (Y.center_mem_centersAffineSpan i)
  have hcdiff_orth : Y.center j - Y.center i ∈ (Y.centersDirection)ᗮ := by
    rw [show Y.center j - Y.center i = (x - Y.center i) - (x - Y.center j) by abel]
    exact (Y.centersDirection)ᗮ.sub_mem
      (Submodule.isOrtho_iff_le.mp (Y.classDirection_ortho_centersDirection i) hvi)
      (Submodule.isOrtho_iff_le.mp (Y.classDirection_ortho_centersDirection j) hvj)
  have hczero : Y.center j - Y.center i = 0 := by
    have hm : Y.center j - Y.center i ∈ Y.centersDirection ⊓ (Y.centersDirection)ᗮ :=
      ⟨hcdiff_dir, hcdiff_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
  have hcij : Y.center i = Y.center j := (sub_eq_zero.mp hczero).symm
  rw [← hcij] at hvj
  have hxzero : x - Y.center i = 0 := by
    have hm : x - Y.center i ∈ Y.classDirection i ⊓ (Y.classDirection i)ᗮ :=
      ⟨hvi, Submodule.isOrtho_iff_le.mp (Y.classDirection_ortho hij.symm) hvj⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
  exact ⟨hcij, sub_eq_zero.mp hxzero⟩

/-- Explicit squash-and-stretch map constructor sending `x ∈ Y.classAffineSpan i` to
`c' i + α i • (x - Y.center i)` (and `0` outside `⋃ i, Y.classAffineSpan i`). -/
def mkSquashStretchMap {I n : ℕ} (Y : EquidistantSpacing I n) (c' : Fin I → Euc n)
    (α : Fin I → ℝ) (x : Euc n) : Euc n :=
  @dite _ (∃ i : Fin I, x ∈ Y.classAffineSpan i) (Classical.dec _)
    (fun h ↦ c' h.choose + α h.choose • (x - Y.center h.choose)) (fun _ ↦ 0)

theorem mkSquashStretchMap_apply_of_mem {I n : ℕ} (Y : EquidistantSpacing I n) {c' : Fin I → Euc n}
    (hc' : ∀ i j : Fin I, Y.center i = Y.center j → c' i = c' j)
    (α : Fin I → ℝ) {i : Fin I} {x : Euc n} (hx : x ∈ Y.classAffineSpan i) :
    mkSquashStretchMap Y c' α x = c' i + α i • (x - Y.center i) := by
  have hex : ∃ k : Fin I, x ∈ Y.classAffineSpan k := ⟨i, hx⟩
  unfold mkSquashStretchMap; rw [dite_eq_left hex]
  set j := hex.choose
  by_cases hji : j = i
  · subst hji; rfl
  · obtain ⟨hcij, hxc⟩ := Y.eq_center_of_mem_classAffineSpan_inter hji hex.choose_spec hx
    simp [hxc, hcij, hc' j i hcij]

theorem mkSquashStretchMap_center {I n : ℕ} (Y : EquidistantSpacing I n)
    {c' : Fin I → Euc n} (hc' : ∀ i j : Fin I, Y.center i = Y.center j → c' i = c' j)
    (α : Fin I → ℝ) (i : Fin I) : mkSquashStretchMap Y c' α (Y.center i) = c' i := by
  rw [mkSquashStretchMap_apply_of_mem Y hc' α (Y.center_mem_classAffineSpan i),
    sub_self, smul_zero, add_zero]

theorem mkSquashStretchMap_vadd_center {I n : ℕ} (Y : EquidistantSpacing I n) {c' : Fin I → Euc n}
    (hc' : ∀ i j : Fin I, Y.center i = Y.center j → c' i = c' j)
    (α : Fin I → ℝ) (i : Fin I) {v : Euc n} (hv : v ∈ Y.classDirection i) :
    mkSquashStretchMap Y c' α (v + Y.center i) = c' i + α i • v := by
  have hmem : v + Y.center i ∈ Y.classAffineSpan i :=
    AffineSubspace.vadd_mem_of_mem_direction hv (Y.center_mem_classAffineSpan i)
  rw [mkSquashStretchMap_apply_of_mem Y hc' α hmem, add_sub_cancel_right]

theorem isSquashStretchOf_mkSquashStretchMap {I n : ℕ} (Y : EquidistantSpacing I n)
    {c' : Fin I → Euc n} (hc' : ∀ i j : Fin I, Y.center i = Y.center j ↔ c' i = c' j)
    {α : Fin I → ℝ} (hα : ∀ i : Fin I, α i ≠ 0) :
    IsSquashStretchOf Y (mkSquashStretchMap Y c' α) := by
  have hc'_imp : ∀ i j : Fin I, Y.center i = Y.center j → c' i = c' j := fun i j h ↦ (hc' i j).mp h
  refine ⟨?_, fun i ↦ ⟨α i, hα i, fun v hv ↦ ?_⟩⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
    rw [mkSquashStretchMap_center Y hc'_imp α i, mkSquashStretchMap_center Y hc'_imp α j] at heq
    exact (hc' i j).mpr heq
  · rw [mkSquashStretchMap_vadd_center Y hc'_imp α i hv,
      mkSquashStretchMap_center Y hc'_imp α i, add_sub_cancel_left]

/-- Third property of squash and stretch maps (symmetry): if `IsSquashStretchIsoBy Y Y' f`, then
there exists `g : ℝ^n → ℝ^n` satisfying `IsSquashStretchIsoBy Y' Y g`. -/
theorem IsSquashStretchIsoBy.symm {I n : ℕ} {Y Y' : EquidistantSpacing I n} {f : Euc n → Euc n}
    (hiso : IsSquashStretchIsoBy Y Y' f) : ∃ g : Euc n → Euc n, IsSquashStretchIsoBy Y' Y g := by
  choose α hα0 hα using hiso.1.2
  have hc'_iff := hiso.center_eq_center_iff
  have hc'_imp : ∀ i j : Fin I, Y'.center i = Y'.center j → Y.center i = Y.center j :=
    fun i j h ↦ (hc'_iff i j).mp h
  let g := mkSquashStretchMap Y' Y.center (fun i ↦ (α i)⁻¹)
  refine ⟨g, isSquashStretchOf_mkSquashStretchMap Y' hc'_iff (fun i ↦ inv_ne_zero (hα0 i)),
    fun i ↦ ?_⟩
  rw [← hiso.2 i, ← Set.image_comp]
  have hid : ∀ y ∈ Y.classes i, (g ∘ f) y = y := fun y hy ↦ by
    have hfy : f y = (α i • (y - Y.center i)) + Y'.center i := by
      rw [apply_eq_center_add_smul (hα i) (Y.classes_subset_classAffineSpan i hy),
        ← hiso.center_eq i, add_comm]
    have hw : α i • (y - Y.center i) ∈ Y'.classDirection i := by
      rw [hiso.classDirection_eq i]
      exact (Y.classDirection i).smul_mem (α i) (Y.sub_center_mem_classDirection hy)
    change mkSquashStretchMap Y' Y.center (fun k ↦ (α k)⁻¹) (f y) = y
    rw [hfy, mkSquashStretchMap_vadd_center Y' hc'_imp (fun k ↦ (α k)⁻¹) i hw,
      inv_smul_smul₀ (hα0 i)]; abel
  rw [Set.image_congr hid]; simp

theorem IsSquashStretchIsoBy.refl {I n : ℕ} (Y : EquidistantSpacing I n) :
    IsSquashStretchIsoBy Y Y id :=
  ⟨⟨Set.injOn_id _, fun _ ↦ ⟨1, one_ne_zero, fun _ _ ↦ by simp⟩⟩, fun _ ↦ Set.image_id _⟩
theorem IsSquashStretchIsoBy.trans {I n : ℕ} {Y₁ Y₂ Y₃ : EquidistantSpacing I n}
    {f g : Euc n → Euc n} (h₁₂ : IsSquashStretchIsoBy Y₁ Y₂ f)
    (h₂₃ : IsSquashStretchIsoBy Y₂ Y₃ g) : IsSquashStretchIsoBy Y₁ Y₃ (g ∘ f) := by
  refine ⟨⟨?_, fun i ↦ ?_⟩, fun i ↦ by rw [Set.image_comp, h₁₂.2 i, h₂₃.2 i]⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
    change g (f (Y₁.center i)) = g (f (Y₁.center j)) at heq
    rw [← h₁₂.center_eq i, ← h₁₂.center_eq j] at heq
    exact (h₁₂.center_eq_center_iff i j).mp
      (h₂₃.1.1 (Set.mem_range_self i) (Set.mem_range_self j) heq)
  · obtain ⟨α₁, hα₁0, hα₁⟩ := h₁₂.1.2 i; obtain ⟨α₂, hα₂0, hα₂⟩ := h₂₃.1.2 i
    refine ⟨α₂ * α₁, mul_ne_zero hα₂0 hα₁0, fun v hv ↦ ?_⟩
    have hf_app : f (v + Y₁.center i) = (α₁ • v) + Y₂.center i := by
      have hd := hα₁ v hv; rw [← h₁₂.center_eq i] at hd; rw [← hd]; abel
    have hw : α₁ • v ∈ Y₂.classDirection i := by
      rw [h₁₂.classDirection_eq i]; exact (Y₁.classDirection i).smul_mem α₁ hv
    change g (f (v + Y₁.center i)) - g (f (Y₁.center i)) = (α₂ * α₁) • v
    rw [hf_app, ← h₁₂.center_eq i, mul_smul]; exact hα₂ (α₁ • v) hw

theorem AreSquashStretchIsomorphic.refl {I n : ℕ} (Y : EquidistantSpacing I n) :
    AreSquashStretchIsomorphic Y Y := ⟨id, IsSquashStretchIsoBy.refl Y⟩
theorem AreSquashStretchIsomorphic.symm {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSquashStretchIsomorphic Y Y') : AreSquashStretchIsomorphic Y' Y :=
  let ⟨_, hf⟩ := h; hf.symm
theorem AreSquashStretchIsomorphic.trans {I n : ℕ} {Y₁ Y₂ Y₃ : EquidistantSpacing I n}
    (h₁₂ : AreSquashStretchIsomorphic Y₁ Y₂) (h₂₃ : AreSquashStretchIsomorphic Y₂ Y₃) :
    AreSquashStretchIsomorphic Y₁ Y₃ :=
  let ⟨_, hf⟩ := h₁₂; let ⟨_, hg⟩ := h₂₃; ⟨_, hf.trans hg⟩
theorem equivalence_areSquashStretchIsomorphic (I n : ℕ) :
    Equivalence (@AreSquashStretchIsomorphic I n) :=
  ⟨AreSquashStretchIsomorphic.refl, AreSquashStretchIsomorphic.symm,
    AreSquashStretchIsomorphic.trans⟩

private lemma linearIndependent_of_ne_zero_of_ortho {k n : ℕ} {u : Fin k → Euc n}
    (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → ⟪u a, u b⟫_ℝ = 0) : LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]; intro w hw a
  have hin : ⟪∑ b : Fin k, w b • u b, u a⟫_ℝ = 0 := by rw [hw, inner_zero_left]
  rw [sum_inner (𝕜 := ℝ), Finset.sum_eq_single a] at hin
  · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, mul_eq_zero] at hin
    exact hin.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne a)))
  · intro b _ hba; rw [inner_smul_left, RCLike.conj_to_real, horth b a hba, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- When `3 ≤ I` and `Y.CentersCoincide`, every class of `Y` has radius `√2 / 2`. -/
theorem EquidistantSpacing.CentersCoincide.radius_eq_sqrt_two_div_two {I n : ℕ}
    {Y : EquidistantSpacing I n} (hc : Y.CentersCoincide) (hI : 3 ≤ I) (i : Fin I) :
    Y.radius i = Real.sqrt 2 / 2 := by
  let j : Fin I := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    dsimp only [j]; split_ifs with hi0 <;> [(rw [hi0]; simp [Fin.ext_iff]); exact hi0]
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hI
  have e1 := Y.norm_center_sub_center_sq hij
  have e2 := Y.norm_center_sub_center_sq hki.symm
  have e3 := Y.norm_center_sub_center_sq hkj.symm
  rw [hc i j, sub_self, norm_zero] at e1
  rw [hc i k, sub_self, norm_zero] at e2
  rw [hc j k, sub_self, norm_zero] at e3
  have hsq : Y.radius i ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
  exact (sq_eq_sq₀ (Y.radius_nonneg i) (by positivity)).mp hsq

private lemma finrank_centersDirection_ge_of_ortho_sub {m n : ℕ}
    (Y' : EquidistantSpacing (m + 1) n) (c₀ : Euc n) (hc'_inj : Function.Injective Y'.center)
    (horth_c₀ : ∀ p q : Fin (m + 1), p ≠ q → ⟪Y'.center p - c₀, Y'.center q - c₀⟫_ℝ = 0) :
    m ≤ Module.finrank ℝ Y'.centersDirection := by
  by_cases hex : ∃ p₀ : Fin (m + 1), Y'.center p₀ = c₀
  · obtain ⟨p₀, hp₀⟩ := hex
    let uW : Fin m → Y'.centersDirection := fun a ↦
      ⟨Y'.center (p₀.succAbove a) - c₀, by
        rw [← hp₀]
        exact AffineSubspace.vsub_mem_direction (Y'.center_mem_centersAffineSpan _)
          (Y'.center_mem_centersAffineSpan _)⟩
    have hli : LinearIndependent ℝ (Y'.centersDirection.subtype ∘ uW) :=
      linearIndependent_of_ne_zero_of_ortho
        (fun a ↦ sub_ne_zero.mpr (hp₀ ▸ hc'_inj.ne (p₀.succAbove_ne a)))
        (fun a b hab ↦ horth_c₀ _ _ (fun h ↦ hab (p₀.succAbove_right_injective h)))
    simpa using (LinearIndependent.of_comp Y'.centersDirection.subtype hli).fintype_card_le_finrank
  · push Not at hex
    let u : Fin (m + 1) → Euc n := fun p ↦ Y'.center p - c₀
    have hli := linearIndependent_of_ne_zero_of_ortho (u := u)
      (fun p ↦ sub_ne_zero.mpr (hex p)) horth_c₀
    have hind : AffineIndependent ℝ Y'.center := by
      rw [affineIndependent_iff_of_fintype]; intro w hw0 hw
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0] at hw
      have hwu : ∑ p : Fin (m + 1), w p • u p = 0 := by
        simp_rw [u, smul_sub, Finset.sum_sub_distrib, hw, ← Finset.sum_smul, hw0,
          zero_smul, sub_zero]
      exact Fintype.linearIndependent_iff.mp hli w hwu
    rw [Y'.centersDirection_eq_vectorSpan, hind.finrank_vectorSpan (Fintype.card_fin (m + 1))]

private lemma not_centersCoincide_of_le_of_center_injective {I n : ℕ}
    {Y' Z : EquidistantSpacing I n} (hI3 : 3 ≤ I) (hle' : Y' ≤ Z)
    (hc'_inj : Function.Injective Y'.center)
    (hsum_cls : ∑ i, Module.finrank ℝ (Y'.classDirection i) = n - (I - 2)) :
    ¬ Z.CentersCoincide := fun hZc ↦ by
  rcases I with _ | m
  · omega
  · let c₀ := Z.center ⟨0, Nat.succ_pos m⟩
    have hZ_rad : ∀ p : Fin (m + 1), Z.radius p ^ 2 = 1 / 2 := fun p ↦ by
      have hp := hZc.radius_eq_sqrt_two_div_two hI3 p
      rw [hp, div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hpyth_c₀ : ∀ p : Fin (m + 1), Y'.radius p ^ 2 + ‖Y'.center p - c₀‖ ^ 2 = 1 / 2 :=
      fun p ↦ by
        let qp := affineProj (Y'.classAffineSpan p) c₀
        obtain ⟨y₀, hy₀⟩ := Y'.nonempty_classes p
        have hzc : ∀ y ∈ Y'.classes p, ‖c₀ - y‖ ^ 2 = 1 / 2 := fun y hy ↦ by
          dsimp only [c₀]
          rw [norm_sub_rev, hZc ⟨0, Nat.succ_pos m⟩ p,
            Z.norm_sub_center_eq_radius (hle' p hy), hZ_rad p]
        have hp0 := norm_sub_sq_eq_norm_sub_affineProj_sq_add c₀
          (Y'.classes_subset_classAffineSpan p hy₀)
        have hnonneg : 0 ≤ 1 / 2 - ‖c₀ - qp‖ ^ 2 := by
          rw [hzc y₀ hy₀] at hp0; nlinarith [sq_nonneg ‖qp - y₀‖]
        have hqp_dist : ∀ y ∈ Y'.classes p, ‖y - qp‖ = Real.sqrt (1 / 2 - ‖c₀ - qp‖ ^ 2) :=
          fun y hy ↦ by
            have hp := norm_sub_sq_eq_norm_sub_affineProj_sq_add c₀
              (Y'.classes_subset_classAffineSpan p hy)
            rw [hzc y hy, norm_sub_rev qp y] at hp
            rw [← Real.sqrt_sq (norm_nonneg (y - qp)), show ‖y - qp‖ ^ 2 = 1 / 2 - ‖c₀ - qp‖ ^ 2
              by linarith]
        obtain ⟨hqeq, hreq⟩ := Y'.eq_center_and_radius_of_mem_classAffineSpan
          (affineProj_mem _ c₀) hqp_dist
        have hsq : Real.sqrt (1 / 2 - ‖c₀ - qp‖ ^ 2) ^ 2 = Y'.radius p ^ 2 := by rw [hreq]
        rw [Real.sq_sqrt hnonneg, show qp = Y'.center p from hqeq, norm_sub_rev] at hsq; linarith
    have horth_c₀ : ∀ p q : Fin (m + 1), p ≠ q → ⟪Y'.center p - c₀, Y'.center q - c₀⟫_ℝ = 0 :=
      fun p q hpq ↦ by
        have hn := norm_sub_sq_real (Y'.center p - c₀) (Y'.center q - c₀)
        rw [show (Y'.center p - c₀) - (Y'.center q - c₀) = Y'.center p - Y'.center q by abel,
          Y'.norm_center_sub_center_sq hpq] at hn
        linarith [hpyth_c₀ p, hpyth_c₀ q]
    have hfin_ge := finrank_centersDirection_ge_of_ortho_sub Y' c₀ hc'_inj horth_c₀
    have hle_tot := Y'.finrank_centersDirection_add_sum_finrank_classDirection_le
    omega

private lemma isMaximal_of_isSquashStretchIsoBy {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {f : Euc n → Euc n} (hiso : IsSquashStretchIsoBy Y Y' f) (hY : Y.IsMaximal) : Y'.IsMaximal := by
  have hfull' : ∀ i : Fin I, Y'.classes i = Metric.sphere (Y'.center i) (Y'.radius i) ∩
      (Y'.classAffineSpan i : Set (Euc n)) := fun i ↦ by
    refine Set.Subset.antisymm (fun y' hy' ↦
      ⟨Metric.mem_sphere.mpr (Y'.dist_center_eq_radius hy'),
        Y'.classes_subset_classAffineSpan i hy'⟩) ?_
    rintro y' ⟨hy's, hy'A⟩
    obtain ⟨α, hα0, hα⟩ := hiso.1.2 i
    obtain ⟨hc_eq, hr_eq⟩ := hiso.center_and_radius_eq hα
    have hw : y' - Y'.center i ∈ Y.classDirection i := by
      rw [← hiso.classDirection_eq i]
      exact AffineSubspace.vsub_mem_direction hy'A (Y'.center_mem_classAffineSpan i)
    let y := α⁻¹ • (y' - Y'.center i) + Y.center i
    have hyA : y ∈ Y.classAffineSpan i := AffineSubspace.vadd_mem_of_mem_direction
      ((Y.classDirection i).smul_mem α⁻¹ hw) (Y.center_mem_classAffineSpan i)
    have hys : y ∈ Metric.sphere (Y.center i) (Y.radius i) := by
      rw [Metric.mem_sphere, dist_eq_norm] at hy's ⊢; dsimp only [y]
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv, hy's, hr_eq,
        inv_mul_cancel_left₀ (abs_ne_zero.mpr hα0)]
    rw [← hiso.2 i]
    refine ⟨y, by rw [Y.classes_eq_sphere_inter_of_isMaximal hY i]; exact ⟨hys, hyA⟩, ?_⟩
    rw [apply_eq_center_add_smul hα hyA, ← hc_eq]
    dsimp only [y]; rw [add_sub_cancel_right, smul_inv_smul₀ hα0]; abel
  have hcongr : ∑ i, Module.finrank ℝ (Y'.classDirection i) =
      ∑ i, Module.finrank ℝ (Y.classDirection i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hiso.classDirection_eq i]
  have hdimY := hY.finrank_centersDirection_add_sum_finrank_classDirection
  by_cases hc : Y.CentersCoincide
  · have hc0 := Y.centersCoincide_iff_finrank_centersDirection_eq_zero.mp hc
    exact (Y'.isMaximal_of_coinciding_full hfull' (by omega)).1
  · have hYnc : Y.IsMaximalNonCoinciding := ⟨hY, hc⟩
    have hfinY := hYnc.finrank_centersDirection
    have hc'_inj : Function.Injective Y'.center := fun a b hab ↦
      hYnc.center_injective ((hiso.center_eq_center_iff a b).mp hab)
    intro Y'' hle
    obtain ⟨Z, hleZ, hZ⟩ := Y''.exists_isMaximal_ge
    have hle' : Y' ≤ Z := hle.trans hleZ
    have hZmaxnc : Z.IsMaximalNonCoinciding :=
      ⟨hZ, not_centersCoincide_of_le_of_center_injective hYnc.three_le hle' hc'_inj (by omega)⟩
    have hfinZ := hZmaxnc.finrank_centersDirection
    have hdimZ := hZ.finrank_centersDirection_add_sum_finrank_classDirection
    have hle_dir : ∀ i, Y'.classDirection i ≤ Z.classDirection i := fun i ↦
      AffineSubspace.direction_le (affineSpan_mono ℝ (hle' i))
    have heq_fin : ∀ i, Module.finrank ℝ (Y'.classDirection i) =
        Module.finrank ℝ (Z.classDirection i) := fun i ↦ by
      by_contra hne
      have hlt := Finset.sum_lt_sum (fun j _ ↦ Submodule.finrank_mono (hle_dir j))
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (Submodule.finrank_mono (hle_dir i)) hne⟩
      omega
    have hZY' : Z ≤ Y' := fun i y hy ↦ by
      have hdir_eq := Submodule.eq_of_le_of_finrank_eq (hle_dir i) (heq_fin i)
      obtain ⟨y₀, hy₀⟩ := Y'.nonempty_classes i
      have hspan_eq : Y'.classAffineSpan i = Z.classAffineSpan i := by
        rw [← AffineSubspace.mk'_eq (Y'.classes_subset_classAffineSpan i hy₀),
          ← AffineSubspace.mk'_eq (Z.classes_subset_classAffineSpan i (hle' i hy₀)),
          ← EquidistantSpacing.classDirection_def, hdir_eq, EquidistantSpacing.classDirection_def]
      have hcr := Y'.eq_center_and_radius_of_mem_classAffineSpan
        (hspan_eq.symm ▸ Z.center_mem_classAffineSpan i)
        (fun x hx ↦ Z.norm_sub_center_eq_radius (hle' i hx))
      rw [hfull' i]; refine ⟨?_, hspan_eq.symm ▸ Z.classes_subset_classAffineSpan i hy⟩
      rw [Metric.mem_sphere, ← hcr.1, ← hcr.2]; exact Z.dist_center_eq_radius hy
    exact le_antisymm hle (hleZ.trans hZY')

/-- Maximality is preserved under squash-and-stretch isomorphism. -/
theorem IsSquashStretchIsoBy.isMaximal_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {f : Euc n → Euc n} (hiso : IsSquashStretchIsoBy Y Y' f) : Y'.IsMaximal ↔ Y.IsMaximal :=
  ⟨fun hY' ↦ let ⟨_, hg⟩ := hiso.symm; isMaximal_of_isSquashStretchIsoBy hg hY',
    isMaximal_of_isSquashStretchIsoBy hiso⟩
theorem IsSquashStretchIsoBy.isMaximalCoinciding_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {f : Euc n → Euc n} (hiso : IsSquashStretchIsoBy Y Y' f) :
    Y'.IsMaximalCoinciding ↔ Y.IsMaximalCoinciding := by
  rw [EquidistantSpacing.isMaximalCoinciding_iff, EquidistantSpacing.isMaximalCoinciding_iff,
    hiso.isMaximal_iff, hiso.centersCoincide_iff]
theorem IsSquashStretchIsoBy.isMaximalNonCoinciding_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    {f : Euc n → Euc n} (hiso : IsSquashStretchIsoBy Y Y' f) :
    Y'.IsMaximalNonCoinciding ↔ Y.IsMaximalNonCoinciding := by
  rw [EquidistantSpacing.isMaximalNonCoinciding_iff, EquidistantSpacing.isMaximalNonCoinciding_iff,
    hiso.isMaximal_iff, hiso.centersCoincide_iff]
theorem AreSquashStretchIsomorphic.isMaximal_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSquashStretchIsomorphic Y Y') : Y.IsMaximal ↔ Y'.IsMaximal :=
  let ⟨_, hf⟩ := h; hf.isMaximal_iff.symm
theorem AreSquashStretchIsomorphic.centersCoincide_iff {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSquashStretchIsomorphic Y Y') : Y.CentersCoincide ↔ Y'.CentersCoincide :=
  let ⟨_, hf⟩ := h; hf.centersCoincide_iff.symm

/-! #### Benchmark Example: Unit Square vs. Stretched Rhombus in $\mathbb{R}^2$ -/

private lemma twoAxis_basis_ne_zero :
    (!₂[(1 : ℝ), 0] : Euc 2) ≠ 0 ∧ (!₂[(0 : ℝ), 1] : Euc 2) ≠ 0 :=
  ⟨fun h ↦ one_ne_zero (congrArg (fun v : Euc 2 ↦ v 0) h),
    fun h ↦ one_ne_zero (congrArg (fun v : Euc 2 ↦ v 1) h)⟩

/-- Two-class coinciding equidistant spacing in $\mathbb{R}^2$ along the coordinate axes with
positive radii `r₀, r₁` satisfying `r₀ ^ 2 + r₁ ^ 2 = 1`. -/
def twoAxisSpacing (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) : EquidistantSpacing 2 2 :=
  constructSpacing (by decide) ![r₀, r₁]
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_Icc]
      · exact ⟨hr₀.le, by nlinarith [sq_nonneg r₁]⟩
      · exact ⟨hr₁.le, by nlinarith [sq_nonneg r₀]⟩)
    (fun _ ↦ 0) ![Submodule.span ℝ {(!₂[1, 0] : Euc 2)}, Submodule.span ℝ {(!₂[0, 1] : Euc 2)}]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals simp; linarith)
    (fun i ↦ by
      fin_cases i
      · change 0 < r₀ ↔ 0 < Module.finrank ℝ (Submodule.span ℝ {(!₂[1, 0] : Euc 2)})
        rw [finrank_span_singleton twoAxis_basis_ne_zero.1]; simp [hr₀]
      · change 0 < r₁ ↔ 0 < Module.finrank ℝ (Submodule.span ℝ {(!₂[0, 1] : Euc 2)})
        rw [finrank_span_singleton twoAxis_basis_ne_zero.2]; simp [hr₁])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Submodule.isOrtho_span]; rintro _ ⟨rfl⟩ _ ⟨rfl⟩
        simp [PiLp.inner_apply, Fin.sum_univ_two])
    (fun _ ↦ by
      have hrange : Set.range (fun _ : Fin 2 ↦ (0 : Euc 2)) = {0} := by ext x; simp
      rw [hrange, vectorSpan_singleton]
      exact Submodule.isOrtho_iff_inner_eq.mpr fun _ _ _ hy ↦ by
        rw [(Submodule.mem_bot ℝ).mp hy, inner_zero_right])

@[simp] theorem twoAxisSpacing_classes (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (i : Fin 2) :
    (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).classes i =
      Metric.sphere 0 (![r₀, r₁] i) ∩
        (AffineSubspace.mk' (0 : Euc 2)
          (![Submodule.span ℝ {(!₂[1, 0] : Euc 2)},
            Submodule.span ℝ {(!₂[0, 1] : Euc 2)}] i) : Set (Euc 2)) := by
  unfold twoAxisSpacing; exact constructSpacing_classes _ _ _ _ _ _ _ _ _ i

@[simp] theorem twoAxisSpacing_center (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (i : Fin 2) :
    (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).center i = 0 := by
  unfold twoAxisSpacing; exact constructSpacing_center _ _ _ _ _ _ _ _ _ i

@[simp] theorem twoAxisSpacing_radius (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (i : Fin 2) :
    (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).radius i = ![r₀, r₁] i := by
  unfold twoAxisSpacing; exact constructSpacing_radius _ _ _ _ _ _ _ _ _ i

@[simp] theorem twoAxisSpacing_classDirection (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (i : Fin 2) :
    (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).classDirection i =
      ![Submodule.span ℝ {(!₂[1, 0] : Euc 2)}, Submodule.span ℝ {(!₂[0, 1] : Euc 2)}] i := by
  unfold twoAxisSpacing; exact constructSpacing_classDirection _ _ _ _ _ _ _ _ _ i

@[simp] theorem twoAxisSpacing_classAffineSpan (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (i : Fin 2) :
    (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).classAffineSpan i =
      AffineSubspace.mk' 0
        (![Submodule.span ℝ {(!₂[1, 0] : Euc 2)}, Submodule.span ℝ {(!₂[0, 1] : Euc 2)}] i) := by
  unfold twoAxisSpacing; exact constructSpacing_classAffineSpan _ _ _ _ _ _ _ _ _ i

theorem twoAxisSpacing_isMaximalCoinciding (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) : (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).IsMaximalCoinciding := by
  refine (twoAxisSpacing r₀ r₁ hr₀ hr₁ hsum).isMaximal_of_coinciding_full
    (fun i ↦ by simp) ?_
  rw [Fin.sum_univ_two, twoAxisSpacing_classDirection, twoAxisSpacing_classDirection]
  change Module.finrank ℝ (Submodule.span ℝ {(!₂[1, 0] : Euc 2)}) +
      Module.finrank ℝ (Submodule.span ℝ {(!₂[0, 1] : Euc 2)}) = 2
  rw [finrank_span_singleton twoAxis_basis_ne_zero.1,
    finrank_span_singleton twoAxis_basis_ne_zero.2]

/-- Maximal two-class equidistant spacing in $\mathbb{R}^2$ formed by the opposite vertex pairs
`{(√2/2, 0), (-√2/2, 0)}` and `{(0, √2/2), (0, -√2/2)}` of a unit-side square centered at `0`. -/
def exampleUnitSquare : EquidistantSpacing 2 2 :=
  twoAxisSpacing (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) (by positivity) (by positivity)
    (by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num)

/-- Maximal two-class equidistant spacing in $\mathbb{R}^2$ formed by the opposite vertex pairs
`{(3/5, 0), (-3/5, 0)}` and `{(0, 4/5), (0, -4/5)}` of a unit-side rhombus centered at `0`. -/
def exampleStretchedRhombus : EquidistantSpacing 2 2 :=
  twoAxisSpacing (3 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)

theorem isMaximalCoinciding_exampleUnitSquare : exampleUnitSquare.IsMaximalCoinciding :=
  twoAxisSpacing_isMaximalCoinciding _ _ _ _ _
theorem isMaximalCoinciding_exampleStretchedRhombus : exampleStretchedRhombus.IsMaximalCoinciding :=
  twoAxisSpacing_isMaximalCoinciding _ _ _ _ _

@[simp] theorem exampleUnitSquare_center (i : Fin 2) : exampleUnitSquare.center i = 0 := by
  unfold exampleUnitSquare; simp
@[simp] theorem exampleUnitSquare_radius (i : Fin 2) :
    exampleUnitSquare.radius i = Real.sqrt 2 / 2 := by
  unfold exampleUnitSquare; fin_cases i <;> simp
@[simp] theorem exampleStretchedRhombus_center (i : Fin 2) :
    exampleStretchedRhombus.center i = 0 := by
  unfold exampleStretchedRhombus; simp
@[simp] theorem exampleStretchedRhombus_radius (i : Fin 2) :
    exampleStretchedRhombus.radius i = ![3 / 5, 4 / 5] i := by
  unfold exampleStretchedRhombus; simp

private lemma image_smul_sphere_span {u : Euc 2} (hu : ‖u‖ = 1) {α r r' : ℝ} (hα : 0 < α)
    (hm : α * r = r') {f : Euc 2 → Euc 2} (hf : ∀ t : ℝ, f (t • u) = (α * t) • u) :
    f '' (Metric.sphere 0 r ∩ (AffineSubspace.mk' (0 : Euc 2) (Submodule.span ℝ {u}) : Set _)) =
      Metric.sphere 0 r' ∩ (AffineSubspace.mk' (0 : Euc 2) (Submodule.span ℝ {u}) : Set _) := by
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
    SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxn, hxs⟩, rfl⟩
    rcases Submodule.mem_span_singleton.mp hxs with ⟨t, rfl⟩
    rw [hf t]; refine ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at hxn ⊢
    rw [abs_mul, abs_of_pos hα, hxn, hm]
  · rintro ⟨hzn, hzs⟩
    rcases Submodule.mem_span_singleton.mp hzs with ⟨t, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at hzn
    refine ⟨(α⁻¹ * t) • u, ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_mul, abs_inv, abs_of_pos hα, hzn]
      exact inv_mul_eq_iff_eq_mul₀ hα.ne' |>.mpr hm.symm
    · rw [hf, mul_inv_cancel_left₀ hα.ne']

/-- `exampleUnitSquare` and `exampleStretchedRhombus` are squash-and-stretch isomorphic in
$\mathbb{R}^2$. -/
theorem areSquashStretchIsomorphic_exampleUnitSquare_exampleStretchedRhombus :
    AreSquashStretchIsomorphic exampleUnitSquare exampleStretchedRhombus := by
  let α₀ : ℝ := 3 * Real.sqrt 2 / 5; let α₁ : ℝ := 4 * Real.sqrt 2 / 5
  have hα₀ : 0 < α₀ := by positivity
  have hα₁ : 0 < α₁ := by positivity
  let f : Euc 2 → Euc 2 := fun x ↦ !₂[α₀ * x 0, α₁ * x 1]
  have hf0 : f 0 = 0 := by ext k; fin_cases k <;> simp [f]
  refine ⟨f, ⟨⟨?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; simp
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine ⟨α₀, hα₀.ne', fun v hv ↦ ?_⟩
      rw [exampleUnitSquare_center, add_zero, hf0, sub_zero]
      have hv' : v ∈ Submodule.span ℝ {(!₂[1, 0] : Euc 2)} := by
        simpa [exampleUnitSquare] using hv
      rcases Submodule.mem_span_singleton.mp hv' with ⟨t, rfl⟩
      ext k; fin_cases k <;> simp [f]
    · refine ⟨α₁, hα₁.ne', fun v hv ↦ ?_⟩
      rw [exampleUnitSquare_center, add_zero, hf0, sub_zero]
      have hv' : v ∈ Submodule.span ℝ {(!₂[0, 1] : Euc 2)} := by
        simpa [exampleUnitSquare] using hv
      rcases Submodule.mem_span_singleton.mp hv' with ⟨t, rfl⟩
      ext k; fin_cases k <;> simp [f]
  · have hn0 : ‖(!₂[(1 : ℝ), 0] : Euc 2)‖ = 1 :=
      norm_eq_one_of_sq_iso (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num)
    have hn1 : ‖(!₂[(0 : ℝ), 1] : Euc 2)‖ = 1 :=
      norm_eq_one_of_sq_iso (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num)
    fin_cases i
    · change f '' (exampleUnitSquare.classes 0) = exampleStretchedRhombus.classes 0
      unfold exampleUnitSquare exampleStretchedRhombus
      rw [twoAxisSpacing_classes, twoAxisSpacing_classes]
      exact image_smul_sphere_span hn0 hα₀
        (by simp only [Matrix.cons_val_zero, α₀]; nlinarith [Real.sq_sqrt zero_le_two])
        (fun t ↦ by ext k; fin_cases k <;> simp [f])
    · change f '' (exampleUnitSquare.classes 1) = exampleStretchedRhombus.classes 1
      unfold exampleUnitSquare exampleStretchedRhombus
      rw [twoAxisSpacing_classes, twoAxisSpacing_classes]
      exact image_smul_sphere_span hn1 hα₁
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, α₁]
            nlinarith [Real.sq_sqrt zero_le_two])
        (fun t ↦ by ext k; fin_cases k <;> simp [f])

/-- No Euclidean rigid motion and class permutation maps `exampleUnitSquare` to
`exampleStretchedRhombus`. -/
theorem not_exists_rigid_permute_exampleUnitSquare_eq_exampleStretchedRhombus :
    ¬ ∃ (U : Euc 2 ≃ᵃⁱ[ℝ] Euc 2) (σ : Fin 2 ≃ Fin 2),
      exampleStretchedRhombus = (exampleUnitSquare.mapAffineIsometryEquiv U).permuteClasses σ := by
  rintro ⟨U, σ, heq⟩
  have hrad := congrArg (fun Y : EquidistantSpacing 2 2 ↦ Y.radius 0 ^ 2) heq
  simp only [EquidistantSpacing.permuteClasses_radius,
    EquidistantSpacing.mapAffineIsometryEquiv_radius, exampleUnitSquare_radius,
    exampleStretchedRhombus_radius, Matrix.cons_val_zero, div_pow, Real.sq_sqrt zero_le_two] at hrad
  norm_num at hrad

/-! ### Section 3: Combined Spacing Isometry Equivalence and Quotient Carriers -/

/-- One-step generator of spacing isometries: ambient rigid motion, class permutation, or squash and
stretch isomorphism. -/
@[expose] def SpacingIsoStep {I n : ℕ} (Y Y' : EquidistantSpacing I n) : Prop :=
  AreTriviallyIsomorphic Y Y' ∨ (∃ σ : Fin I ≃ Fin I, Y' = Y.permuteClasses σ) ∨
    AreSquashStretchIsomorphic Y Y'

/-- Combined spacing isometry equivalence `Y ≅ Y'`, generated by Euclidean rigid motions, class
permutations, and squash-and-stretch isomorphisms. -/
@[expose] def AreSpacingIsometric {I n : ℕ} :
    EquidistantSpacing I n → EquidistantSpacing I n → Prop :=
  Relation.EqvGen SpacingIsoStep
theorem areSpacingIsometric_def {I n : ℕ} (Y Y' : EquidistantSpacing I n) :
    AreSpacingIsometric Y Y' = Relation.EqvGen SpacingIsoStep Y Y' := by rfl

section
variable {I n : ℕ} {Y Y' Y₁ Y₂ Y₃ : EquidistantSpacing I n}

theorem AreSpacingIsometric.of_triviallyIsomorphic (h : AreTriviallyIsomorphic Y Y') :
    AreSpacingIsometric Y Y' := Relation.EqvGen.rel _ _ (Or.inl h)
theorem AreSpacingIsometric.of_mapAffineIsometryEquiv (Y : EquidistantSpacing I n)
    (U : Euc n ≃ᵃⁱ[ℝ] Euc n) : AreSpacingIsometric Y (Y.mapAffineIsometryEquiv U) :=
  (AreSpacingIsometric.of_triviallyIsomorphic
    ⟨U, isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mpr rfl⟩).symm
theorem AreSpacingIsometric.of_permuteClasses (Y : EquidistantSpacing I n) (σ : Fin I ≃ Fin I) :
    AreSpacingIsometric Y (Y.permuteClasses σ) := Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨σ, rfl⟩))
theorem AreSpacingIsometric.of_squashStretchIsomorphic (h : AreSquashStretchIsomorphic Y Y') :
    AreSpacingIsometric Y Y' := Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))
theorem AreSpacingIsometric.refl (Y : EquidistantSpacing I n) : AreSpacingIsometric Y Y :=
  Relation.EqvGen.refl Y
theorem AreSpacingIsometric.symm (h : AreSpacingIsometric Y Y') : AreSpacingIsometric Y' Y :=
  Relation.EqvGen.symm _ _ h
theorem AreSpacingIsometric.trans (h₁₂ : AreSpacingIsometric Y₁ Y₂)
    (h₂₃ : AreSpacingIsometric Y₂ Y₃) : AreSpacingIsometric Y₁ Y₃ :=
  Relation.EqvGen.trans _ _ _ h₁₂ h₂₃
theorem equivalence_areSpacingIsometric (I n : ℕ) : Equivalence (@AreSpacingIsometric I n) :=
  Relation.EqvGen.is_equivalence SpacingIsoStep

/-- Maximality is invariant under `AreSpacingIsometric`. -/
theorem AreSpacingIsometric.isMaximal_iff (h : AreSpacingIsometric Y Y') :
    Y.IsMaximal ↔ Y'.IsMaximal := by
  induction h with
  | rel A _ hstep =>
    rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | hss
    · rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU,
        EquidistantSpacing.mapAffineIsometryEquiv_isMaximal_iff]
    · exact (A.permuteClasses_isMaximal_iff σ).symm
    · exact hss.isMaximal_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Center coincidence is invariant under `AreSpacingIsometric`. -/
theorem AreSpacingIsometric.centersCoincide_iff (h : AreSpacingIsometric Y Y') :
    Y.CentersCoincide ↔ Y'.CentersCoincide := by
  induction h with
  | rel A _ hstep =>
    rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | hss
    · rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU,
        EquidistantSpacing.mapAffineIsometryEquiv_centersCoincide_iff]
    · exact (A.permuteClasses_centersCoincide_iff σ).symm
    · exact hss.centersCoincide_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem AreSpacingIsometric.isMaximalCoinciding_iff (h : AreSpacingIsometric Y Y') :
    Y.IsMaximalCoinciding ↔ Y'.IsMaximalCoinciding := by
  rw [EquidistantSpacing.isMaximalCoinciding_iff, EquidistantSpacing.isMaximalCoinciding_iff,
    h.isMaximal_iff, h.centersCoincide_iff]
theorem AreSpacingIsometric.isMaximalNonCoinciding_iff (h : AreSpacingIsometric Y Y') :
    Y.IsMaximalNonCoinciding ↔ Y'.IsMaximalNonCoinciding := by
  rw [EquidistantSpacing.isMaximalNonCoinciding_iff, EquidistantSpacing.isMaximalNonCoinciding_iff,
    h.isMaximal_iff, h.centersCoincide_iff]

/-- The number of zero-radius classes is invariant under `AreSpacingIsometric`. -/
theorem AreSpacingIsometric.card_radius_eq_zero (h : AreSpacingIsometric Y Y') :
    #{i : Fin I | Y.radius i = 0} = #{i : Fin I | Y'.radius i = 0} := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | ⟨f, hf⟩
    · rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU]
      simp [EquidistantSpacing.mapAffineIsometryEquiv_radius]
    · simp only [EquidistantSpacing.permuteClasses_radius]
      exact Finset.card_bij (fun i _ ↦ σ.symm i) (fun _ hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j, by simpa using hj, σ.symm_apply_apply j⟩)
    · congr 1; ext i; simp [hf.radius_eq_zero_iff i]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The number of positive-radius classes is invariant under `AreSpacingIsometric`. -/
theorem AreSpacingIsometric.card_radius_pos (h : AreSpacingIsometric Y Y') :
    #{i : Fin I | 0 < Y.radius i} = #{i : Fin I | 0 < Y'.radius i} := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | ⟨f, hf⟩
    · rw [isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU]
      simp [EquidistantSpacing.mapAffineIsometryEquiv_radius]
    · simp only [EquidistantSpacing.permuteClasses_radius]
      exact Finset.card_bij (fun i _ ↦ σ.symm i) (fun _ hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j, by simpa using hj, σ.symm_apply_apply j⟩)
    · congr 1; ext i; simp [hf.radius_pos_iff i]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end

/-- Spacing isometry equivalence generated specifically by proper rigid motions (`det = 1`),
class permutations, and squash-and-stretch maps. -/
@[expose] def AreProperSpacingIsometric {I n : ℕ} :
    EquidistantSpacing I n → EquidistantSpacing I n → Prop :=
  Relation.EqvGen fun Y Y' ↦
    AreProperRigidIsomorphic Y Y' ∨ (∃ σ : Fin I ≃ Fin I, Y' = Y.permuteClasses σ) ∨
      AreSquashStretchIsomorphic Y Y'

theorem AreProperSpacingIsometric.to_areSpacingIsometric {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (h : AreProperSpacingIsometric Y Y') :
    AreSpacingIsometric Y Y' := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with hprop | hperm | hss
    · exact Relation.EqvGen.rel _ _ (Or.inl hprop.to_areTriviallyIsomorphic)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hperm))
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hss))
  | refl A => exact Relation.EqvGen.refl A
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- On maximal equidistant spacings, `AreSpacingIsometric` coincides with
`AreProperSpacingIsometric`. -/
theorem EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_areProperSpacingIsometric {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    AreSpacingIsometric Y Y' ↔ AreProperSpacingIsometric Y Y' := by
  refine ⟨fun h ↦ ?_, AreProperSpacingIsometric.to_areSpacingIsometric⟩
  have haux : ∀ A B : EquidistantSpacing I n, AreSpacingIsometric A B →
      A.IsMaximal → AreProperSpacingIsometric A B := by
    intro A B hAB; induction hAB with
    | rel X Z hstep =>
      intro hX; rcases hstep with htriv | hperm | hss
      · exact Relation.EqvGen.rel _ _
          (Or.inl ((hX.areTriviallyIsomorphic_iff_areProperRigidIsomorphic).mp htriv))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hperm))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hss))
    | refl X => exact fun _ ↦ Relation.EqvGen.refl X
    | symm X Z hXZ ih =>
      exact fun hZ ↦ Relation.EqvGen.symm _ _ (ih ((AreSpacingIsometric.isMaximal_iff hXZ).mpr hZ))
    | trans X W Z hXW _ ih₁ ih₂ =>
      exact fun hX ↦
        Relation.EqvGen.trans _ _ _ (ih₁ hX) (ih₂ ((AreSpacingIsometric.isMaximal_iff hXW).mp hX))
  exact haux Y Y' h hY

/-- Setoid of spacing isometries on maximal equidistant spacings. -/
@[expose] def maxSpacingIsoSetoid (I n : ℕ) :
    Setoid {Y : EquidistantSpacing I n // Y.IsMaximal} where
  r Y Y' := AreSpacingIsometric Y.1 Y'.1
  iseqv := ⟨fun Y ↦ AreSpacingIsometric.refl Y.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Setoid of spacing isometries on coinciding-center maximal equidistant spacings. -/
@[expose] def maxSpacingEqIsoSetoid (I n : ℕ) :
    Setoid {Y : EquidistantSpacing I n // Y.IsMaximalCoinciding} where
  r Y Y' := AreSpacingIsometric Y.1 Y'.1
  iseqv := ⟨fun Y ↦ AreSpacingIsometric.refl Y.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Setoid of spacing isometries on non-coinciding maximal equidistant spacings. -/
@[expose] def maxSpacingNeqIsoSetoid (I n : ℕ) :
    Setoid {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding} where
  r Y Y' := AreSpacingIsometric Y.1 Y'.1
  iseqv := ⟨fun Y ↦ AreSpacingIsometric.refl Y.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient $\mathrm{MPS}(I, \mathbb{R}^n) / {\cong}$ of maximal equidistant spacings modulo
spacing isometries. -/
@[expose] def MaxSpacingIsoClass (I n : ℕ) : Type := Quotient (maxSpacingIsoSetoid I n)
/-- Quotient $\mathrm{MPS}_{=}(I, \mathbb{R}^n) / {\cong}$ of coinciding-center maximal equidistant
spacings modulo spacing isometries. -/
@[expose] def MaxSpacingEqIsoClass (I n : ℕ) : Type := Quotient (maxSpacingEqIsoSetoid I n)
/-- Quotient $\mathrm{MPS}_{\neq}(I, \mathbb{R}^n) / {\cong}$ of non-coinciding maximal equidistant
spacings modulo spacing isometries. -/
@[expose] def MaxSpacingNeqIsoClass (I n : ℕ) : Type := Quotient (maxSpacingNeqIsoSetoid I n)

/-- Quotient projection into `MaxSpacingIsoClass I n`. -/
@[expose] def MaxSpacingIsoClass.mk {I n : ℕ} (Y : {Y : EquidistantSpacing I n // Y.IsMaximal}) :
    MaxSpacingIsoClass I n := Quotient.mk (maxSpacingIsoSetoid I n) Y
@[simp] theorem MaxSpacingIsoClass.mk_eq_mk_iff {I n : ℕ}
    {Y Y' : {Y : EquidistantSpacing I n // Y.IsMaximal}} :
    MaxSpacingIsoClass.mk Y = MaxSpacingIsoClass.mk Y' ↔ AreSpacingIsometric Y.1 Y'.1 := by
  exact Quotient.eq (r := maxSpacingIsoSetoid I n)
/-- Quotient projection into `MaxSpacingEqIsoClass I n`. -/
@[expose] def MaxSpacingEqIsoClass.mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalCoinciding}) :
    MaxSpacingEqIsoClass I n := Quotient.mk (maxSpacingEqIsoSetoid I n) Y
@[simp] theorem MaxSpacingEqIsoClass.mk_eq_mk_iff {I n : ℕ}
    {Y Y' : {Y : EquidistantSpacing I n // Y.IsMaximalCoinciding}} :
    MaxSpacingEqIsoClass.mk Y = MaxSpacingEqIsoClass.mk Y' ↔ AreSpacingIsometric Y.1 Y'.1 := by
  exact Quotient.eq (r := maxSpacingEqIsoSetoid I n)
/-- Quotient projection into `MaxSpacingNeqIsoClass I n`. -/
@[expose] def MaxSpacingNeqIsoClass.mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}) :
    MaxSpacingNeqIsoClass I n := Quotient.mk (maxSpacingNeqIsoSetoid I n) Y
@[simp] theorem MaxSpacingNeqIsoClass.mk_eq_mk_iff {I n : ℕ}
    {Y Y' : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}} :
    MaxSpacingNeqIsoClass.mk Y = MaxSpacingNeqIsoClass.mk Y' ↔ AreSpacingIsometric Y.1 Y'.1 := by
  exact Quotient.eq (r := maxSpacingNeqIsoSetoid I n)

end Papers.arxiv_2602_18440
