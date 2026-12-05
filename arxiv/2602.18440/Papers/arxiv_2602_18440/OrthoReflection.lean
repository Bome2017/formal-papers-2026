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
import Mathlib.Order.Zorn

/-!
# The Ortho-Reflection Lemma and Maximal Equidistant Spacings

This module formalizes the ortho-reflection construction, maximal equidistant spacings,
center-projection identities, the coinciding/non-coinciding partition, orthocentricity of centers,
dimension formulas, converse maximality criteria, small orthocentric system realizations, and inner
classes from Subsection 2.3 of Michael Puthawala, *Maximal Equidistant Spacings*
(`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `EquidistantSpacing.projCenterCompl`, `EquidistantSpacing.orthoReflect`: leave-one-out center
  projection $c_i^*$ and ortho-reflected spacing enlarging class $i$.
* `EquidistantSpacing.IsMaximal`, `maximalEquidistantSpacings`, `maximalSpacingsEq`,
  `maximalSpacingsNeq`: maximal spacings, Zorn extension, full circumscribing spheres, leave-out
  rank bounds, and the coinciding/non-coinciding partition.
* `EquidistantSpacing.affineProj_center_pair_compl_eq`, `EquidistantSpacing.projCenterPairCompl`,
  `EquidistantSpacing.norm_sub_projCenterPairCompl_sq_eq`: coinciding leave-two-out projections and
  projected radii.
* `EquidistantSpacing.IsMaximalNonCoinciding.isOrthocentricSystem_center`,
  `EquidistantSpacing.IsMaximal.finrank_centersDirection`,
  `EquidistantSpacing.isMaximal_of_coinciding_full`,
  `EquidistantSpacing.isMaximal_of_orthocentric_full`,
  `exists_isMaximalNonCoinciding_smul_of_isOrthocentricSystem`: orthocentricity of centers, ambient
  dimension identity, converse maximality criteria, and scaled orthocentric system realization.
* `EquidistantSpacing.IsInnerClass`, `EquidistantSpacing.IsNonInnerClass`,
  `EquidistantSpacing.IsMaximal.exists_isInnerClass`,
  `EquidistantSpacing.IsMaximalNonCoinciding.existsUnique_isInnerClass`: inner and non-inner
  classes, existence, and uniqueness.

## Source correspondence

* `\label{lem:ortho-reflection-lemma}`, `\label{eqn:lem:ortho-peojection-lemma:2}`:
  `EquidistantSpacing.projCenterCompl`, `EquidistantSpacing.orthoReflect`,
  `EquidistantSpacing.orthoReflect_last`.
* `\label{def:maximal-perf-spacing}`, `\label{prop:any-ortho-proj-implies-non-maximality}`:
  `EquidistantSpacing.IsMaximal`, `maximalEquidistantSpacings`,
  `EquidistantSpacing.exists_isMaximal_ge`,
  `EquidistantSpacing.classes_eq_sphere_inter_of_isMaximal`,
  `EquidistantSpacing.IsMaximal.center_mem_affineSpan_compl`.
* `\label{prop:center-ortho-projs-coincide}`,
  `\label{eqn:cor:proj-radii:2}`: `EquidistantSpacing.affineProj_center_pair_compl_eq`,
  `EquidistantSpacing.projCenterPairCompl_eq`,
  `EquidistantSpacing.norm_sub_projCenterPairCompl_sq_eq`,
  `EquidistantSpacing.norm_sub_center_sq_add_norm_center_sub_projCenterPairCompl_sq_eq`.
* `\label{thm:leave-two-out-affine-rank-implies-max-by-concide-centers}`,
  `\label{rmk:the-nature-of-equidistant-spacings-whose-centers-coincide}`:
  `EquidistantSpacing.exists_ge_centersCoincide_of_affineSpan_pair_compl_eq`,
  `EquidistantSpacing.IsMaximalNonCoinciding.leave_out_rank`,
  `EquidistantSpacing.IsMaximal.centersCoincide_of_center_eq`, `maximalSpacingsEq`,
  `maximalSpacingsNeq`, `maximalEquidistantSpacings_eq_union`.
* `\label{prop:centers-are-orthocentric-systems}`,
  `\label{thm:small-orthocentric-systems-correspond-to-centers-in-mps}`:
  `EquidistantSpacing.IsMaximalNonCoinciding.isOrthocentricSystem_center`,
  `EquidistantSpacing.IsMaximal.finrank_centersDirection`,
  `EquidistantSpacing.IsMaximal.finrank_centersDirection_add_sum_finrank_classDirection`,
  `EquidistantSpacing.isOrthocenterOf_projCenterCompl`,
  `EquidistantSpacing.isOrthocentricSimplex_centers`,
  `exists_isMaximalNonCoinciding_smul_of_isOrthocentricSystem`.
* `\label{def:inner-class}`, `\label{lem:existence-of-inner-center}`:
  `EquidistantSpacing.IsInnerClass`, `EquidistantSpacing.IsNonInnerClass`,
  `EquidistantSpacing.IsMaximal.exists_isInnerClass`,
  `EquidistantSpacing.IsMaximalNonCoinciding.existsUnique_isInnerClass`.

## Formalization Notes

* In Proposition 2.3.15 (`arXiv:2602.18440v1`), for affinely independent centers $c_1, \dots, c_I$,
  $c_I^*$ is always an orthocenter of $\triangle_{c_1, \dots, c_{I - 1}}$, whereas forming a
  non-degenerate $I$-point orthocentric system requires $c_I^* \notin \{c_1, \dots, c_{I - 1}\}$,
  equivalently $r_j \neq \sqrt{2} / 2$ for all $j \neq I$
  (`exists_affineIndependent_centers_projCenterCompl_not_isOrthocentricSystem`).
* In Theorem 2.3.17 (`arXiv:2602.18440v1`, line 951), an orthocentric system of $d + 2$ points
  corresponds after scaling to centers in $\mathrm{MPS}_{\neq}(d + 2, \mathbb{R}^m)$ with $d + 2$
  classes (matching line 961 of the proof), rather than $d + 1$ classes.
-/

@[expose] public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

private lemma norm_eq_one_of_sq {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by nlinarith [norm_nonneg v]

private lemma compl_singleton_nonempty_of_two_le {I : ℕ} (hI : 2 ≤ I) (i : Fin I) :
    ({i}ᶜ : Set (Fin I)).Nonempty := by
  by_cases h0 : (⟨0, by omega⟩ : Fin I) = i
  · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
    have heq : (⟨0, by omega⟩ : Fin I) = ⟨1, by omega⟩ :=
      h0.trans (Set.mem_singleton_iff.mp h1).symm
    simp at heq
  · exact ⟨⟨0, by omega⟩, h0⟩

private lemma compl_pair_nonempty_of_three_le {I : ℕ} (hI : 3 ≤ I) (i j : Fin I) :
    ({i, j}ᶜ : Set (Fin I)).Nonempty := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  exact ⟨k, by simp [hki, hkj]⟩

private lemma center_and_radius_eq_of_classes_eq {I n : ℕ}
    {Y₁ Y₂ : EquidistantSpacing I n} {i : Fin I} (h : Y₁.classes i = Y₂.classes i) :
    Y₁.center i = Y₂.center i ∧ Y₁.radius i = Y₂.radius i := by
  have hspan : Y₁.classAffineSpan i = Y₂.classAffineSpan i := by
    simp [EquidistantSpacing.classAffineSpan_def, h]
  exact Y₂.eq_center_and_radius_of_mem_classAffineSpan
    (hspan ▸ Y₁.center_mem_classAffineSpan i) fun y hy ↦ Y₁.norm_sub_center_eq_radius (h.symm ▸ hy)

private lemma range_comp_succAbove_eq_image_compl {d : ℕ} {α : Type*} (f : Fin (d + 2) → α)
    (i : Fin (d + 2)) : Set.range (f ∘ i.succAbove) = f '' ({i}ᶜ : Set (Fin (d + 2))) := by
  ext p; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨i.succAbove a, i.succAbove_ne a, ha⟩,
    fun ⟨j, hj, hp⟩ ↦ let ⟨a, ha⟩ := Fin.exists_succAbove_eq hj; ⟨a, ha ▸ hp⟩⟩

private lemma eq_of_pairwise_add_eq {m : ℕ} (hm : 1 ≤ m) {f g : Fin (m + 2) → ℝ}
    (h : ∀ p q : Fin (m + 2), p ≠ q → f p + f q = g p + g q) (p : Fin (m + 2)) : f p = g p := by
  let q := p.succAbove 0; let r := p.succAbove ⟨1, by omega⟩
  have hpq : p ≠ q := (p.succAbove_ne 0).symm
  have hpr : p ≠ r := (p.succAbove_ne ⟨1, by omega⟩).symm
  have hqr : q ≠ r := fun heq ↦ by
    have h01 : (0 : Fin (m + 1)) = ⟨1, by omega⟩ := p.succAbove_right_injective heq
    simp [Fin.ext_iff] at h01
  linarith [h p q hpq, h p r hpr, h q r hqr]

private lemma finrank_vectorSpan_of_isOrthocentricSystem {m k : ℕ}
    {x : Fin (m + 2) → EuclideanSpace ℝ (Fin k)} (hx : IsOrthocentricSystem x) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range x)) = m := by
  obtain ⟨h_ind, ho⟩ := hx 0
  have hspan : affineSpan ℝ (Set.range (x ∘ (0 : Fin (m + 2)).succAbove)) =
      affineSpan ℝ (Set.range x) := by
    refine le_antisymm (affineSpan_mono ℝ (Set.range_comp_subset_range _ _)) ?_
    rw [affineSpan_le]; rintro _ ⟨i, rfl⟩
    by_cases hi0 : i = 0
    · exact hi0 ▸ ho.mem_affineSpan
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi0
      exact ha ▸ mem_affineSpan ℝ (Set.mem_range_self a)
  rw [← direction_affineSpan, ← hspan, direction_affineSpan,
    h_ind.finrank_vectorSpan (Fintype.card_fin (m + 1))]

/-! ### Subsection 1: Leave-Out Center Projections and the Ortho-Reflection Construction -/

namespace EquidistantSpacing

variable {I d n : ℕ}

/-- When `2 ≤ I`, the affine span of all centers except `Y.center i` is nonempty. -/
theorem nonempty_affineSpan_center_compl (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    Nonempty (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))) := by
  obtain ⟨j, hj⟩ := compl_singleton_nonempty_of_two_le hI i
  exact ⟨⟨Y.center j, mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hj)⟩⟩

/-- Orthogonal projection $c_i^*$ of `Y.center i` onto the affine span of the remaining centers. -/
def projCenterCompl (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    EuclideanSpace ℝ (Fin n) :=
  have := Y.nonempty_affineSpan_center_compl hI i
  affineProj (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))) (Y.center i)

theorem projCenterCompl_def (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    have := Y.nonempty_affineSpan_center_compl hI i
    Y.projCenterCompl hI i =
      affineProj (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))) (Y.center i) := rfl

/-- `Y.projCenterCompl hI i` lies in the affine span of the remaining centers. -/
theorem projCenterCompl_mem (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    Y.projCenterCompl hI i ∈ affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) := by
  have := Y.nonempty_affineSpan_center_compl hI i; exact affineProj_mem _ (Y.center i)

/-- `Y.center i - Y.projCenterCompl hI i` lies in `(affineSpan ℝ (Y.center '' {i}ᶜ)).directionᗮ`. -/
theorem sub_projCenterCompl_mem_orthogonal (Y : EquidistantSpacing I n) (hI : 2 ≤ I)
    (i : Fin I) : Y.center i - Y.projCenterCompl hI i ∈
      (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))).directionᗮ := by
  have := Y.nonempty_affineSpan_center_compl hI i
  exact sub_affineProj_mem_orthogonal _ (Y.center i)

/-- `Y.projCenterCompl hI i` belongs to `Y.centersAffineSpan`. -/
theorem projCenterCompl_mem_centersAffineSpan (Y : EquidistantSpacing I n) (hI : 2 ≤ I)
    (i : Fin I) : Y.projCenterCompl hI i ∈ Y.centersAffineSpan :=
  affineSpan_mono ℝ (Set.image_subset_range Y.center _) (Y.projCenterCompl_mem hI i)

/-- `Y.center j - Y.projCenterCompl hI i` belongs to `Y.centersDirection`. -/
theorem center_sub_projCenterCompl_mem_centersDirection (Y : EquidistantSpacing I n) (hI : 2 ≤ I)
    (i j : Fin I) : Y.center j - Y.projCenterCompl hI i ∈ Y.centersDirection :=
  AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan j)
    (Y.projCenterCompl_mem_centersAffineSpan hI i)

/-- Squared distance from any point `y ∈ Y.classes i` to `Y.projCenterCompl hI i`. -/
theorem norm_sub_projCenterCompl_sq (Y : EquidistantSpacing I n) (hI : 2 ≤ I) {i : Fin I}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y.classes i) :
    ‖y - Y.projCenterCompl hI i‖ ^ 2 =
      Y.radius i ^ 2 + ‖Y.center i - Y.projCenterCompl hI i‖ ^ 2 := by
  have hortho : ⟪y - Y.center i, Y.center i - Y.projCenterCompl hI i⟫_ℝ = 0 :=
    (Y.classDirection_ortho_centersDirection i).inner_eq (Y.sub_center_mem_classDirection hy)
      (Y.center_sub_projCenterCompl_mem_centersDirection hI i i)
  rw [show y - Y.projCenterCompl hI i =
        (y - Y.center i) + (Y.center i - Y.projCenterCompl hI i) by abel,
    norm_add_sq_real, hortho, Y.norm_sub_center_eq_radius hy]; ring

private lemma norm_pointReflect_projCenterCompl_sub_eq_one (Y : EquidistantSpacing I n)
    (hI : 2 ≤ I) {i k : Fin I} (hki : k ≠ i) {yi yk : EuclideanSpace ℝ (Fin n)}
    (hyi : yi ∈ Y.classes i) (hyk : yk ∈ Y.classes k) :
    ‖((2 : ℝ) • Y.projCenterCompl hI i - yi) - yk‖ = 1 := by
  set cStar := Y.projCenterCompl hI i
  have hck_dir : Y.center k - cStar ∈
      (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))).direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hki))
      (Y.projCenterCompl_mem hI i)
  have h1 := (Y.classDirection_ortho hki.symm).inner_eq (Y.sub_center_mem_classDirection hyi)
    (Y.sub_center_mem_classDirection hyk)
  have h2 := (Y.classDirection_ortho_centersDirection i).inner_eq
    (Y.sub_center_mem_classDirection hyi) (Y.center_sub_projCenterCompl_mem_centersDirection hI i k)
  have h3 : ⟪Y.center i - cStar, yk - Y.center k⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Y.classDirection_ortho_centersDirection k).inner_eq (Y.sub_center_mem_classDirection hyk)
      (Y.center_sub_projCenterCompl_mem_centersDirection hI i i)
  have h4 := Submodule.inner_left_of_mem_orthogonal hck_dir
    (Y.sub_projCenterCompl_mem_orthogonal hI i)
  have hortho : ⟪yi - cStar, yk - cStar⟫_ℝ = 0 := by
    rw [show yi - cStar = (yi - Y.center i) + (Y.center i - cStar) by abel,
      show yk - cStar = (yk - Y.center k) + (Y.center k - cStar) by abel,
      inner_add_left, inner_add_right, inner_add_right, h1, h2, h3, h4]; ring
  apply norm_eq_one_of_sq
  have hneg : ((2 : ℝ) • cStar - yi) - yk = -((yi - cStar) + (yk - cStar)) := by module
  have hunit : ‖yi - yk‖ ^ 2 = 1 := by rw [Y.norm_sub_eq_one hki.symm hyi hyk]; norm_num
  rw [show yi - yk = (yi - cStar) - (yk - cStar) by abel, norm_sub_sq_real, hortho] at hunit
  rw [hneg, norm_neg, norm_add_sq_real, hortho]; linarith

/-- Ortho-reflection of `Y` (`2 ≤ I`) in class `i`, keeping classes `j ≠ i` unchanged and adjoining
`pointReflect (Y.projCenterCompl hI i) (Y.classes i)` to class `i`. -/
def orthoReflect (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    EquidistantSpacing I n where
  classes j :=
    if j = i then Y.classes i ∪ pointReflect (Y.projCenterCompl hI i) (Y.classes i)
    else Y.classes j
  isEquidistant := by
    refine IsEquidistantSpacing.of_two_le hI (fun j ↦ ?_) (fun j k hjk x hx y hy ↦ ?_)
    · split_ifs <;> [exact (Y.nonempty_classes i).mono Set.subset_union_left;
        exact Y.nonempty_classes j]
    · by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl] at hx; rw [ite_eq_right hjk.symm] at hy
        rcases hx with hx | ⟨yi, hyi, rfl⟩
        · exact Y.norm_sub_eq_one hjk hx hy
        · exact Y.norm_pointReflect_projCenterCompl_sub_eq_one hI hjk.symm hyi hy
      · rw [ite_eq_right hji] at hx
        by_cases hki : k = i
        · subst hki; rw [ite_eq_left rfl] at hy
          rcases hy with hy | ⟨yi, hyi, rfl⟩
          · exact Y.norm_sub_eq_one hjk hx hy
          · rw [norm_sub_rev]; exact Y.norm_pointReflect_projCenterCompl_sub_eq_one hI hji hyi hx
        · rw [ite_eq_right hki] at hy; exact Y.norm_sub_eq_one hjk hx hy

@[simp] theorem orthoReflect_classes (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i j : Fin I) :
    (Y.orthoReflect hI i).classes j =
      if j = i then Y.classes i ∪ pointReflect (Y.projCenterCompl hI i) (Y.classes i)
      else Y.classes j := rfl

/-- At indices `j ≠ i`, `Y.orthoReflect hI i` leaves class `j` unchanged. -/
theorem orthoReflect_classes_of_ne (Y : EquidistantSpacing I n) (hI : 2 ≤ I) {i j : Fin I}
    (hji : j ≠ i) : (Y.orthoReflect hI i).classes j = Y.classes j := by
  rw [orthoReflect_classes, ite_eq_right hji]

theorem orthoReflect_classes_self (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    (Y.orthoReflect hI i).classes i =
      Y.classes i ∪ pointReflect (Y.projCenterCompl hI i) (Y.classes i) := by
  rw [orthoReflect_classes, ite_eq_left rfl]

/-- `Y` is classwise contained in `Y.orthoReflect hI i`. -/
theorem le_orthoReflect (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    Y ≤ Y.orthoReflect hI i := fun j ↦ by
  rw [orthoReflect_classes]; split_ifs with hji <;> [exact hji ▸ Set.subset_union_left; rfl]

/-- At indices `j ≠ i`, `Y.orthoReflect hI i` preserves the center of class `j`. -/
theorem orthoReflect_center_of_ne (Y : EquidistantSpacing I n) (hI : 2 ≤ I) {i j : Fin I}
    (hji : j ≠ i) : (Y.orthoReflect hI i).center j = Y.center j :=
  (center_and_radius_eq_of_classes_eq (Y.orthoReflect_classes_of_ne hI hji)).1

/-- At indices `j ≠ i`, `Y.orthoReflect hI i` preserves the radius of class `j`. -/
theorem orthoReflect_radius_of_ne (Y : EquidistantSpacing I n) (hI : 2 ≤ I) {i j : Fin I}
    (hji : j ≠ i) : (Y.orthoReflect hI i).radius j = Y.radius j :=
  (center_and_radius_eq_of_classes_eq (Y.orthoReflect_classes_of_ne hI hji)).2

private lemma orthoReflect_center_and_radius_self_aux (Y : EquidistantSpacing I n) (hI : 2 ≤ I)
    (i : Fin I) :
    (Y.orthoReflect hI i).center i = Y.projCenterCompl hI i ∧
      (Y.orthoReflect hI i).radius i =
        Real.sqrt (Y.radius i ^ 2 + ‖Y.center i - Y.projCenterCompl hI i‖ ^ 2) := by
  obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes i
  have hc_mem : Y.projCenterCompl hI i ∈ (Y.orthoReflect hI i).classAffineSpan i := by
    rw [classAffineSpan_def, orthoReflect_classes_self]
    exact center_mem_affineSpan_union_pointReflect hy₀
  have hr_y : ∀ y ∈ Y.classes i, ‖y - Y.projCenterCompl hI i‖ =
      Real.sqrt (Y.radius i ^ 2 + ‖Y.center i - Y.projCenterCompl hI i‖ ^ 2) := fun y hy ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), Y.norm_sub_projCenterCompl_sq hI hy]
  have hdist : ∀ z ∈ (Y.orthoReflect hI i).classes i, ‖z - Y.projCenterCompl hI i‖ =
      Real.sqrt (Y.radius i ^ 2 + ‖Y.center i - Y.projCenterCompl hI i‖ ^ 2) := by
    rw [orthoReflect_classes_self]; rintro z (hz | hz)
    · exact hr_y z hz
    · obtain ⟨y, hy, -, hnorm⟩ := norm_sub_center_of_mem_pointReflect hz; rw [hnorm, hr_y y hy]
  have hpair := (Y.orthoReflect hI i).eq_center_and_radius_of_mem_classAffineSpan hc_mem hdist
  exact ⟨hpair.1.symm, hpair.2.symm⟩

/-- The center of class `i` in `Y.orthoReflect hI i` equals `Y.projCenterCompl hI i`. -/
@[simp] theorem orthoReflect_center_self (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    (Y.orthoReflect hI i).center i = Y.projCenterCompl hI i :=
  (Y.orthoReflect_center_and_radius_self_aux hI i).1

/-- Full center formula for `Y.orthoReflect hI i` at any index `j`. -/
theorem orthoReflect_center (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i j : Fin I) :
    (Y.orthoReflect hI i).center j = if j = i then Y.projCenterCompl hI i else Y.center j := by
  split_ifs with hji <;> [exact hji ▸ Y.orthoReflect_center_self hI i;
    exact Y.orthoReflect_center_of_ne hI hji]

/-- Radius of class `i` in `Y.orthoReflect hI i`. -/
theorem orthoReflect_radius_self (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    (Y.orthoReflect hI i).radius i =
      Real.sqrt (Y.radius i ^ 2 + ‖Y.center i - Y.projCenterCompl hI i‖ ^ 2) :=
  (Y.orthoReflect_center_and_radius_self_aux hI i).2

/-- Squared-radius identity for class `i` in `Y.orthoReflect hI i`. -/
theorem orthoReflect_radius_sq_self (Y : EquidistantSpacing I n) (hI : 2 ≤ I) (i : Fin I) :
    (Y.orthoReflect hI i).radius i ^ 2 =
      Y.radius i ^ 2 + ‖Y.center i - Y.projCenterCompl hI i‖ ^ 2 := by
  rw [Y.orthoReflect_radius_self hI i, Real.sq_sqrt (by positivity)]

/-- Specialization of the ortho-reflection lemma to `Fin.last (m + 1)` on `m + 2` classes. -/
theorem orthoReflect_last {m : ℕ} (Y : EquidistantSpacing (m + 2) n) :
    let hI : 2 ≤ m + 2 := by omega
    let Y' := Y.orthoReflect hI (Fin.last (m + 1))
    Y ≤ Y' ∧ (∀ j : Fin (m + 1), Y'.classes j.castSucc = Y.classes j.castSucc) ∧
      Y'.classes (Fin.last (m + 1)) = Y.classes (Fin.last (m + 1)) ∪
        pointReflect (Y.projCenterCompl hI (Fin.last (m + 1))) (Y.classes (Fin.last (m + 1))) ∧
      Y'.center (Fin.last (m + 1)) = Y.projCenterCompl hI (Fin.last (m + 1)) :=
  ⟨Y.le_orthoReflect _ _, fun j ↦ Y.orthoReflect_classes_of_ne _ (Fin.castSucc_ne_last j),
    Y.orthoReflect_classes_self _ _, Y.orthoReflect_center_self _ _⟩

/-! ### Subsection 2: Maximal Equidistant Spacings and Center-Projection Invariance -/

/-- An equidistant spacing `Y` is maximal when any spacing `Y' ≥ Y` equals `Y`. -/
def IsMaximal (Y : EquidistantSpacing I n) : Prop := ∀ Y' : EquidistantSpacing I n, Y ≤ Y' → Y = Y'

theorem isMaximal_def (Y : EquidistantSpacing I n) :
    Y.IsMaximal = ∀ Y' : EquidistantSpacing I n, Y ≤ Y' → Y = Y' := rfl
@[simp] theorem isMaximal_iff {Y : EquidistantSpacing I n} :
    Y.IsMaximal ↔ ∀ Y' : EquidistantSpacing I n, Y ≤ Y' → Y = Y' := Iff.rfl

/-- `Y.IsMaximal` is equivalent to order-theoretic maximality `IsMax Y`. -/
theorem isMaximal_iff_isMax {Y : EquidistantSpacing I n} : Y.IsMaximal ↔ IsMax Y :=
  ⟨fun h _ hle ↦ (h _ hle).ge, fun h _ hle ↦ le_antisymm hle (h hle)⟩

end EquidistantSpacing

/-- The set $\mathrm{MPS}(I, \mathbb{R}^n)$ of maximal equidistant spacings with `I` classes. -/
def maximalEquidistantSpacings (I n : ℕ) : Set (EquidistantSpacing I n) := {Y | Y.IsMaximal}
theorem maximalEquidistantSpacings_def (I n : ℕ) :
    maximalEquidistantSpacings I n = {Y | Y.IsMaximal} := rfl
@[simp] theorem mem_maximalEquidistantSpacings_iff {I n : ℕ} {Y : EquidistantSpacing I n} :
    Y ∈ maximalEquidistantSpacings I n ↔ Y.IsMaximal := Iff.rfl

namespace EquidistantSpacing

variable {I d n : ℕ}

/-- Every equidistant spacing can be extended to a maximal equidistant spacing. -/
theorem exists_isMaximal_ge (Y : EquidistantSpacing I n) :
    ∃ Y' : EquidistantSpacing I n, Y ≤ Y' ∧ Y'.IsMaximal := by
  classical
  let s : Set (EquidistantSpacing I n) := {Z | Y ≤ Z}
  have hs_chain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ z ∈ c, ∃ ub ∈ s, ∀ a ∈ c, a ≤ ub := by
    intro c hcs hc Z_init hZ_init
    let U : Fin I → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ ⋃ Z ∈ c, Z.classes i
    have hU_ne : ∀ i, (U i).Nonempty := fun i ↦
      (Z_init.nonempty_classes i).mono (Set.subset_biUnion_of_mem hZ_init)
    have hU_eq : IsEquidistantSpacing U := by
      rcases le_or_gt 2 I with hI2 | hI1
      · refine IsEquidistantSpacing.of_two_le hI2 hU_ne fun i j hij x hx y hy ↦ ?_
        simp only [U, Set.mem_iUnion, exists_prop] at hx hy
        obtain ⟨Z₁, hZ₁, hx₁⟩ := hx; obtain ⟨Z₂, hZ₂, hy₂⟩ := hy
        rcases hc.total hZ₁ hZ₂ with hle | hle
        · exact Z₂.norm_sub_eq_one hij (hle i hx₁) hy₂
        · exact Z₁.norm_sub_eq_one hij hx₁ (hle j hy₂)
      · have hIeq : I = 1 := by have := Y.one_le; omega
        let i₀ : Fin I := ⟨0, Y.one_le⟩
        let dims := (Finset.Iic n).filter fun k ↦
          ∃ Z ∈ c, Module.finrank ℝ (Z.classDirection i₀) = k
        have hdims_mem : ∀ Z ∈ c, Module.finrank ℝ (Z.classDirection i₀) ∈ dims := fun Z hZ ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, Z, hZ, rfl⟩
          have hle := Z.finrank_centersDirection_add_sum_finrank_classDirection_le
          have hi₀ := Finset.single_le_sum (f := fun i ↦ Module.finrank ℝ (Z.classDirection i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          omega
        obtain ⟨_, ⟨Z₀, hZ₀, hZ₀_eq⟩⟩ :=
          Finset.mem_filter.mp (dims.max'_mem ⟨_, hdims_mem Z_init hZ_init⟩)
        refine IsEquidistantSpacing.of_eq_one hIeq hU_ne (Z₀.center i₀) (Z₀.radius i₀)
          (Z₀.radius_nonneg i₀) (Z₀.radius_le_one i₀) fun i y hy ↦ ?_
        obtain rfl : i = i₀ := by subst hIeq; exact Subsingleton.elim i i₀
        simp only [U, Set.mem_iUnion, exists_prop] at hy; obtain ⟨Z, hZ, hyZ⟩ := hy
        rcases hc.total hZ hZ₀ with hle | hle
        · exact Z₀.norm_sub_center_eq_radius (hle i₀ hyZ)
        · have hsub_dir : Z₀.classDirection i₀ ≤ Z.classDirection i₀ :=
            AffineSubspace.direction_le (affineSpan_mono ℝ (hle i₀))
          have hdir_eq : Z₀.classDirection i₀ = Z.classDirection i₀ :=
            Submodule.eq_of_le_of_finrank_eq hsub_dir (le_antisymm (Submodule.finrank_mono hsub_dir)
              (hZ₀_eq ▸ Finset.le_max' dims _ (hdims_mem Z hZ)))
          obtain ⟨y₀, hy₀⟩ := Z₀.nonempty_classes i₀
          have hspan_eq : Z₀.classAffineSpan i₀ = Z.classAffineSpan i₀ := by
            rw [← AffineSubspace.mk'_eq (Z₀.classes_subset_classAffineSpan i₀ hy₀),
              ← AffineSubspace.mk'_eq (Z.classes_subset_classAffineSpan i₀ (hle i₀ hy₀)),
              ← classDirection_def, hdir_eq, classDirection_def]
          have hcr := Z₀.eq_center_and_radius_of_mem_classAffineSpan
            (hspan_eq.symm ▸ Z.center_mem_classAffineSpan i₀)
            (fun x hx ↦ Z.norm_sub_center_eq_radius (hle i₀ hx))
          rw [← hcr.1, ← hcr.2]; exact Z.norm_sub_center_eq_radius hyZ
    let Z_ub : EquidistantSpacing I n := ⟨U, hU_eq⟩
    have hZ_le : ∀ Z ∈ c, Z ≤ Z_ub := fun Z hZ i ↦
      Set.subset_biUnion_of_mem (u := fun W : EquidistantSpacing I n ↦ W.classes i) hZ
    exact ⟨Z_ub, (hcs hZ_init).trans (hZ_le Z_init hZ_init), hZ_le⟩
  obtain ⟨Y', hYY', hmax⟩ := zorn_le_nonempty₀ s hs_chain Y (le_rfl : Y ≤ Y)
  exact ⟨Y', hYY', fun Y'' hle ↦ le_antisymm hle (hmax.2 (hYY'.trans hle) hle)⟩

/-- Every class of a maximal equidistant spacing equals the full intersection of its minimal
circumscribing sphere with its minimal affine span. -/
theorem classes_eq_sphere_inter_of_isMaximal {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (i : Fin I) : Y.classes i = Metric.sphere (Y.center i) (Y.radius i) ∩
      (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))) := by
  have hVo : Pairwise (fun a b ↦ Y.classDirection a ⟂ Y.classDirection b) :=
    fun _ _ hab ↦ Y.classDirection_ortho hab
  let Y' := constructSpacing Y.one_le Y.radius Y.radius_mem_Icc Y.center Y.classDirection
    (fun _ _ hab ↦ Y.norm_center_sub_center_sq hab) Y.radius_pos_iff_finrank_classDirection_pos hVo
    (fun a ↦ Y.centersDirection_eq_vectorSpan ▸ Y.classDirection_ortho_centersDirection a)
  have hspan : ∀ j, AffineSubspace.mk' (Y.center j) (Y.classDirection j) = Y.classAffineSpan j :=
    fun j ↦ AffineSubspace.mk'_eq (Y.center_mem_classAffineSpan j)
  have hle : Y ≤ Y' := fun j y hy ↦ by
    dsimp only [Y']; rw [constructSpacing_classes, hspan j]
    exact ⟨Metric.mem_sphere.mpr (Y.dist_center_eq_radius hy),
      Y.classes_subset_classAffineSpan j hy⟩
  have hcls := congrArg (fun Z ↦ Z.classes i) (hY Y' hle)
  dsimp only [Y'] at hcls; rwa [constructSpacing_classes, hspan i] at hcls

/-- A maximal equidistant spacing is fixed by `orthoReflect`. -/
theorem IsMaximal.orthoReflect_eq_self {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 2 ≤ I) (i : Fin I) : Y.orthoReflect hI i = Y :=
  (hY (Y.orthoReflect hI i) (Y.le_orthoReflect hI i)).symm

/-- In a maximal equidistant spacing with `2 ≤ I`, every center equals `Y.projCenterCompl hI i`. -/
theorem IsMaximal.projCenterCompl_eq_center {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 2 ≤ I) (i : Fin I) : Y.projCenterCompl hI i = Y.center i := by
  rw [← Y.orthoReflect_center_self hI i, hY.orthoReflect_eq_self hI i]

/-- In a maximal equidistant spacing with `2 ≤ I`, every center lies in the affine span of the
remaining centers. -/
theorem IsMaximal.center_mem_affineSpan_compl {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 2 ≤ I) (i : Fin I) :
    Y.center i ∈ affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) := by
  rw [← hY.projCenterCompl_eq_center hI i]; exact Y.projCenterCompl_mem hI i

/-- Specialization of `IsMaximal.center_mem_affineSpan_compl` to `⟨I - 1, _⟩` when `2 ≤ I`. -/
theorem IsMaximal.center_last_mem_affineSpan_compl {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 2 ≤ I) :
    let i_last : Fin I := ⟨I - 1, by omega⟩
    Y.center i_last ∈ affineSpan ℝ (Y.center '' ({i_last}ᶜ : Set (Fin I))) :=
  hY.center_mem_affineSpan_compl hI ⟨I - 1, by omega⟩

/-! ### Subsection 3: Coinciding Center Projections and Projected Radii -/

/-- Unconditional opposite-edge orthogonality of centers: for `k ∉ {i, j}` and `m ∉ {i, j}`,
`⟪Y.center i - Y.center j, Y.center k - Y.center m⟫_ℝ = 0`. -/
theorem inner_center_sub_center_eq_zero (Y : EquidistantSpacing I n) {i j k m : Fin I}
    (hki : k ≠ i) (hkj : k ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) :
    ⟪Y.center i - Y.center j, Y.center k - Y.center m⟫_ℝ = 0 := by
  have hpol : 2 * ⟪Y.center i - Y.center j, Y.center k - Y.center m⟫_ℝ =
      ‖Y.center k - Y.center j‖ ^ 2 - ‖Y.center k - Y.center i‖ ^ 2 -
        ‖Y.center m - Y.center j‖ ^ 2 + ‖Y.center m - Y.center i‖ ^ 2 := by
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]
    linarith [real_inner_comm (Y.center i) (Y.center k), real_inner_comm (Y.center i) (Y.center m),
      real_inner_comm (Y.center j) (Y.center k), real_inner_comm (Y.center j) (Y.center m)]
  rw [Y.norm_center_sub_center_sq hkj, Y.norm_center_sub_center_sq hki,
    Y.norm_center_sub_center_sq hmj, Y.norm_center_sub_center_sq hmi] at hpol
  linarith

private lemma center_sub_center_mem_orthogonal_pair_compl (Y : EquidistantSpacing I n)
    (i j : Fin I) :
    Y.center i - Y.center j ∈
      (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I)))).directionᗮ := by
  rw [direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk hm
  change ⟪Y.center k - Y.center m, Y.center i - Y.center j⟫_ℝ = 0
  rw [real_inner_comm]; exact Y.inner_center_sub_center_eq_zero hk.1 hk.2 hm.1 hm.2

/-- When `3 ≤ I`, the affine span of all centers except `Y.center i` and `Y.center j` is
nonempty. -/
theorem nonempty_affineSpan_center_pair_compl (Y : EquidistantSpacing I n) (hI : 3 ≤ I)
    (i j : Fin I) : Nonempty (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I)))) := by
  obtain ⟨k, hk⟩ := compl_pair_nonempty_of_three_le hI i j
  exact ⟨⟨Y.center k, mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hk)⟩⟩

/-- Center orthogonal projections coincide onto any nonempty leave-two-out center affine span. -/
theorem affineProj_center_pair_compl_eq (Y : EquidistantSpacing I n) (i j : Fin I)
    [Nonempty (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I))))] :
    affineProj (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I)))) (Y.center i) =
      affineProj (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I)))) (Y.center j) :=
  affineProj_eq_of_sub_mem_orthogonal (Y.center_sub_center_mem_orthogonal_pair_compl i j)

/-- Orthogonal projection of `Y.center i` onto `affineSpan ℝ (Y.center '' {i, j}ᶜ)` for `3 ≤ I`. -/
def projCenterPairCompl (Y : EquidistantSpacing I n) (hI : 3 ≤ I) (i j : Fin I) :
    EuclideanSpace ℝ (Fin n) :=
  have := Y.nonempty_affineSpan_center_pair_compl hI i j
  affineProj (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I)))) (Y.center i)

theorem projCenterPairCompl_def (Y : EquidistantSpacing I n) (hI : 3 ≤ I) (i j : Fin I) :
    have := Y.nonempty_affineSpan_center_pair_compl hI i j
    Y.projCenterPairCompl hI i j =
      affineProj (affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I)))) (Y.center i) := rfl

theorem projCenterPairCompl_mem (Y : EquidistantSpacing I n) (hI : 3 ≤ I) (i j : Fin I) :
    Y.projCenterPairCompl hI i j ∈ affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I))) := by
  have := Y.nonempty_affineSpan_center_pair_compl hI i j
  exact affineProj_mem _ (Y.center i)

/-- For `3 ≤ I`, `Y.projCenterPairCompl hI i j = Y.projCenterPairCompl hI j i`. -/
theorem projCenterPairCompl_eq (Y : EquidistantSpacing I n) (hI : 3 ≤ I) (i j : Fin I) :
    Y.projCenterPairCompl hI i j = Y.projCenterPairCompl hI j i := by
  have := Y.nonempty_affineSpan_center_pair_compl hI i j
  have := Y.nonempty_affineSpan_center_pair_compl hI j i
  exact (Y.affineProj_center_pair_compl_eq i j).trans
    (affineProj_congr (by rw [Set.pair_comm]) (Y.center j))

/-- Specialization of coinciding center projections to `⟨I - 2, _⟩` and `⟨I - 1, _⟩` (`3 ≤ I`). -/
theorem affineProj_center_last_two_eq (Y : EquidistantSpacing I n) (hI : 3 ≤ I) :
    let i₁ : Fin I := ⟨I - 2, by omega⟩
    let i₂ : Fin I := ⟨I - 1, by omega⟩
    have := Y.nonempty_affineSpan_center_pair_compl hI i₁ i₂
    affineProj (affineSpan ℝ (Y.center '' ({i₁, i₂}ᶜ : Set (Fin I)))) (Y.center i₁) =
      affineProj (affineSpan ℝ (Y.center '' ({i₁, i₂}ᶜ : Set (Fin I)))) (Y.center i₂) :=
  let i₁ : Fin I := ⟨I - 2, by omega⟩
  let i₂ : Fin I := ⟨I - 1, by omega⟩
  have := Y.nonempty_affineSpan_center_pair_compl hI i₁ i₂
  Y.affineProj_center_pair_compl_eq i₁ i₂

/-- Squared-radius sum identity for leave-two-out center projections (`3 ≤ I`). -/
theorem radius_sq_add_norm_center_sub_projCenterPairCompl_sq_eq (Y : EquidistantSpacing I n)
    (hI : 3 ≤ I) (i j : Fin I) :
    Y.radius i ^ 2 + ‖Y.center i - Y.projCenterPairCompl hI i j‖ ^ 2 =
      Y.radius j ^ 2 + ‖Y.center j - Y.projCenterPairCompl hI j i‖ ^ 2 := by
  have := Y.nonempty_affineSpan_center_pair_compl hI i j
  obtain ⟨k, hk⟩ := compl_pair_nonempty_of_three_le hI i j
  have hk' : k ≠ i ∧ k ≠ j := by
    simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hk
  have hck : Y.center k ∈ affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I))) :=
    mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hk)
  have hpyth_i := norm_sub_sq_eq_norm_sub_affineProj_sq_add (Y.center i) hck
  have hpyth_j := norm_sub_sq_eq_norm_sub_affineProj_sq_add (Y.center j) hck
  rw [← Y.projCenterPairCompl_def hI i j] at hpyth_i
  rw [← Y.affineProj_center_pair_compl_eq i j, ← Y.projCenterPairCompl_def hI i j] at hpyth_j
  rw [← Y.projCenterPairCompl_eq hI i j]
  rw [Y.norm_center_sub_center_sq hk'.1.symm] at hpyth_i
  rw [Y.norm_center_sub_center_sq hk'.2.symm] at hpyth_j
  linarith

/-- Second projected-radii identity: for `3 ≤ I`, `yi ∈ Y.classes i`, and `yj ∈ Y.classes j`,
`‖yi - c_i‖ ^ 2 + ‖c_i - c*_i‖ ^ 2 = ‖yj - c_j‖ ^ 2 + ‖c_j - c*_j‖ ^ 2`. -/
theorem norm_sub_center_sq_add_norm_center_sub_projCenterPairCompl_sq_eq
    (Y : EquidistantSpacing I n) (hI : 3 ≤ I) {i j : Fin I}
    {yi yj : EuclideanSpace ℝ (Fin n)} (hyi : yi ∈ Y.classes i) (hyj : yj ∈ Y.classes j) :
    ‖yi - Y.center i‖ ^ 2 + ‖Y.center i - Y.projCenterPairCompl hI i j‖ ^ 2 =
      ‖yj - Y.center j‖ ^ 2 + ‖Y.center j - Y.projCenterPairCompl hI j i‖ ^ 2 := by
  rw [Y.norm_sub_center_eq_radius hyi, Y.norm_sub_center_eq_radius hyj]
  exact Y.radius_sq_add_norm_center_sub_projCenterPairCompl_sq_eq hI i j

/-- First projected-radii identity: for `3 ≤ I`, `yi ∈ Y.classes i`, and `yj ∈ Y.classes j`,
`‖yi - c*_i‖ ^ 2 = ‖yj - c*_j‖ ^ 2`. -/
theorem norm_sub_projCenterPairCompl_sq_eq (Y : EquidistantSpacing I n) (hI : 3 ≤ I) {i j : Fin I}
    {yi yj : EuclideanSpace ℝ (Fin n)} (hyi : yi ∈ Y.classes i) (hyj : yj ∈ Y.classes j) :
    ‖yi - Y.projCenterPairCompl hI i j‖ ^ 2 = ‖yj - Y.projCenterPairCompl hI j i‖ ^ 2 := by
  have hpyth : ∀ (a b : Fin I) {y : EuclideanSpace ℝ (Fin n)}, y ∈ Y.classes a →
      ‖y - Y.projCenterPairCompl hI a b‖ ^ 2 =
        ‖y - Y.center a‖ ^ 2 + ‖Y.center a - Y.projCenterPairCompl hI a b‖ ^ 2 := by
    intro a b y hy
    have hmem : Y.projCenterPairCompl hI a b ∈ Y.centersAffineSpan :=
      affineSpan_mono ℝ (Set.image_subset_range Y.center _) (Y.projCenterPairCompl_mem hI a b)
    have hortho : ⟪y - Y.center a, Y.center a - Y.projCenterPairCompl hI a b⟫_ℝ = 0 :=
      (Y.classDirection_ortho_centersDirection a).inner_eq (Y.sub_center_mem_classDirection hy)
        (AffineSubspace.vsub_mem_direction (Y.center_mem_centersAffineSpan a) hmem)
    rw [show y - Y.projCenterPairCompl hI a b =
          (y - Y.center a) + (Y.center a - Y.projCenterPairCompl hI a b) by abel,
      norm_add_sq_real, hortho]; ring
  rw [hpyth i j hyi, hpyth j i hyj]
  exact Y.norm_sub_center_sq_add_norm_center_sub_projCenterPairCompl_sq_eq hI hyi hyj

/-! ### Subsection 4: Leave-Two-Out Rank, Leave-Out Rank, and Coinciding/Non-Coinciding Split -/

/-- All class centers of `Y` coincide (`∀ i j, Y.center i = Y.center j`). -/
def CentersCoincide (Y : EquidistantSpacing I n) : Prop := ∀ i j : Fin I, Y.center i = Y.center j
theorem centersCoincide_def (Y : EquidistantSpacing I n) :
    Y.CentersCoincide = ∀ i j : Fin I, Y.center i = Y.center j := rfl
@[simp] theorem centersCoincide_iff {Y : EquidistantSpacing I n} :
    Y.CentersCoincide ↔ ∀ i j : Fin I, Y.center i = Y.center j := Iff.rfl

/-- `Y.CentersCoincide` holds if and only if `Module.finrank ℝ Y.centersDirection = 0`. -/
theorem centersCoincide_iff_finrank_centersDirection_eq_zero {Y : EquidistantSpacing I n} :
    Y.CentersCoincide ↔ Module.finrank ℝ Y.centersDirection = 0 := by
  rw [Submodule.finrank_eq_zero, centersDirection_eq_vectorSpan]
  refine ⟨fun hc ↦ ?_, fun hbot i j ↦ ?_⟩
  · let i₀ : Fin I := ⟨0, Y.one_le⟩
    have hrange : Set.range Y.center = {Y.center i₀} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hc i i₀, fun hx ↦ ⟨i₀, hx.symm⟩⟩
    rw [hrange, vectorSpan_singleton]
  · have hmem : Y.center i - Y.center j ∈ vectorSpan ℝ (Set.range Y.center) :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
    rwa [hbot, Submodule.mem_bot, sub_eq_zero] at hmem

/-- Leave-two-out affine rank implies maximization by coinciding centers: if `i ≠ j` and
`affineSpan ℝ (Y.center '' {i, j}ᶜ) = Y.centersAffineSpan`, then `3 ≤ I`,
`Y.center i = Y.center j`, `Y.radius i = Real.sqrt 2 / 2`, and `Y` extends to `Y' ≥ Y` all of
whose centers equal `Y.center i`. -/
theorem exists_ge_centersCoincide_of_affineSpan_pair_compl_eq (Y : EquidistantSpacing I n)
    {i j : Fin I} (hij : i ≠ j)
    (hspan : affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I))) = Y.centersAffineSpan) :
    3 ≤ I ∧ Y.center i = Y.center j ∧ Y.radius i = Real.sqrt 2 / 2 ∧
      ∃ Y' : EquidistantSpacing I n,
        Y ≤ Y' ∧ Y'.CentersCoincide ∧ ∀ a : Fin I, Y'.center a = Y.center i := by
  have hcompl_ne : ({i, j}ᶜ : Set (Fin I)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hx : Y.center i ∈ affineSpan ℝ (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
      have hmem := Y.center_mem_centersAffineSpan i; rwa [← hspan, hemp, Set.image_empty] at hmem
    exact affineSpan_induction' (fun _ hy ↦ False.elim hy) (fun _ _ _ _ _ _ _ ihu _ _ ↦ ihu) hx
  obtain ⟨k₀, hk₀⟩ := hcompl_ne
  have hk₀' : k₀ ≠ i ∧ k₀ ≠ j := by
    simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hk₀
  have hI3 : 3 ≤ I := by
    have hcard : ({i, j, k₀} : Finset (Fin I)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hk₀'.1.symm]),
        Finset.card_insert_of_notMem (by simp [hk₀'.2.symm]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({i, j, k₀} : Finset (Fin I))
    rw [hcard, Fintype.card_fin] at hle; exact hle
  have := Y.nonempty_affineSpan_center_pair_compl hI3 i j
  have hproj_i : Y.projCenterPairCompl hI3 i j = Y.center i := by
    rw [projCenterPairCompl_def, affineProj_eq_self_iff, hspan]
    exact Y.center_mem_centersAffineSpan i
  have hproj_j : Y.projCenterPairCompl hI3 j i = Y.center j := by
    rw [← Y.projCenterPairCompl_eq hI3 i j, projCenterPairCompl_def,
      Y.affineProj_center_pair_compl_eq i j, affineProj_eq_self_iff, hspan]
    exact Y.center_mem_centersAffineSpan j
  have hcij : Y.center i = Y.center j := by
    rw [← hproj_i, ← hproj_j]; exact Y.projCenterPairCompl_eq hI3 i j
  have hri_sq : Y.radius i ^ 2 = 1 / 2 := by
    have h1 := Y.radius_sq_add_norm_center_sub_projCenterPairCompl_sq_eq hI3 i j
    have h2 := Y.norm_center_sub_center_sq hij
    rw [hproj_i, hproj_j, sub_self, sub_self, norm_zero] at h1
    rw [hcij, sub_self, norm_zero] at h2; linarith
  have hri : Y.radius i = Real.sqrt 2 / 2 := by
    rw [← sq_eq_sq₀ (Y.radius_nonneg i) (by positivity), hri_sq, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hnorm_ci_sq : ∀ (a : Fin I) {y : EuclideanSpace ℝ (Fin n)},
      y ∈ Y.classes a → ‖y - Y.center i‖ ^ 2 = 1 / 2 := fun a y hy ↦ by
    rcases eq_or_ne a i with rfl | hai
    · rw [Y.norm_sub_center_eq_radius hy, hri_sq]
    · rw [show y - Y.center i = (y - Y.center a) + (Y.center a - Y.center i) by abel,
        norm_add_sq_real, Y.inner_sub_center_center_sub_center_eq_zero a i hy,
        Y.norm_sub_center_eq_radius hy, Y.norm_center_sub_center_sq hai, hri_sq]; ring
  have hinner_ci : ∀ {a b : Fin I}, a ≠ b → ∀ {ya yb : EuclideanSpace ℝ (Fin n)},
      ya ∈ Y.classes a → yb ∈ Y.classes b → ⟪ya - Y.center i, yb - Y.center i⟫_ℝ = 0 := by
    intro a b hab ya yb hya hyb
    have h1 : ‖ya - yb‖ ^ 2 = 1 := by rw [Y.norm_sub_eq_one hab hya hyb]; norm_num
    rw [show ya - yb = (ya - Y.center i) - (yb - Y.center i) by abel, norm_sub_sq_real,
      hnorm_ci_sq a hya, hnorm_ci_sq b hyb] at h1; linarith
  let U : Fin I → Set (EuclideanSpace ℝ (Fin n)) := fun a ↦
    if a = i ∨ a = j then Y.classes a else Y.classes a ∪ pointReflect (Y.center i) (Y.classes a)
  have hU_vec : ∀ {a : Fin I} {z : EuclideanSpace ℝ (Fin n)}, z ∈ U a →
      ∃ y ∈ Y.classes a, z - Y.center i = y - Y.center i ∨ z - Y.center i = -(y - Y.center i) := by
    intro a z hz; dsimp only [U] at hz; split_ifs at hz
    · exact ⟨z, hz, Or.inl rfl⟩
    · rcases hz with hz | ⟨y, hy, rfl⟩ <;> [exact ⟨z, hz, Or.inl rfl⟩;
        exact ⟨y, hy, Or.inr (by module)⟩]
  have hU_eq : IsEquidistantSpacing U := by
    refine IsEquidistantSpacing.of_two_le (by omega) (fun a ↦ ?_) (fun a b hab x hx y hy ↦ ?_)
    · dsimp only [U]; split_ifs <;> [exact Y.nonempty_classes a;
        exact (Y.nonempty_classes a).mono Set.subset_union_left]
    · obtain ⟨ya, hya, hxa⟩ := hU_vec hx; obtain ⟨yb, hyb, hyb'⟩ := hU_vec hy
      have hx_sq : ‖x - Y.center i‖ ^ 2 = 1 / 2 := by
        rcases hxa with h | h <;> rw [h] <;> [skip; rw [norm_neg]] <;> exact hnorm_ci_sq a hya
      have hy_sq : ‖y - Y.center i‖ ^ 2 = 1 / 2 := by
        rcases hyb' with h | h <;> rw [h] <;> [skip; rw [norm_neg]] <;> exact hnorm_ci_sq b hyb
      have hxy_in : ⟪x - Y.center i, y - Y.center i⟫_ℝ = 0 := by
        rcases hxa with ha | ha <;> rcases hyb' with hb | hb <;> rw [ha, hb]
        · exact hinner_ci hab hya hyb
        · rw [inner_neg_right, hinner_ci hab hya hyb, neg_zero]
        · rw [inner_neg_left, hinner_ci hab hya hyb, neg_zero]
        · rw [inner_neg_left, inner_neg_right, neg_neg]; exact hinner_ci hab hya hyb
      apply norm_eq_one_of_sq
      rw [show x - y = (x - Y.center i) - (y - Y.center i) by abel, norm_sub_sq_real,
        hx_sq, hy_sq, hxy_in]; norm_num
  let Y' : EquidistantSpacing I n := ⟨U, hU_eq⟩
  have hYY' : Y ≤ Y' := fun a ↦ by
    change Y.classes a ⊆ U a; dsimp only [U]; split_ifs <;> [rfl; exact Set.subset_union_left]
  have hY'_center : ∀ a : Fin I, Y'.center a = Y.center i := fun a ↦ by
    by_cases haij : a = i ∨ a = j
    · have hcls : Y'.classes a = Y.classes a := by change U a = Y.classes a; simp [U, haij]
      rw [(center_and_radius_eq_of_classes_eq hcls).1]
      rcases haij with rfl | rfl <;> [rfl; exact hcij.symm]
    · obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes a
      have hcls : Y'.classes a = Y.classes a ∪ pointReflect (Y.center i) (Y.classes a) := by
        change U a = _; simp [U, haij]
      have hc_mem : Y.center i ∈ Y'.classAffineSpan a := by
        rw [classAffineSpan_def, hcls]; exact center_mem_affineSpan_union_pointReflect hy₀
      have hdist : ∀ z ∈ Y'.classes a, ‖z - Y.center i‖ = Real.sqrt 2 / 2 := fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := hU_vec hz
        have hsq : ‖z - Y.center i‖ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
          rcases hzy with h | h <;> rw [h] <;> [skip; rw [norm_neg]] <;>
            · rw [hnorm_ci_sq a hy, div_pow, Real.sq_sqrt zero_le_two]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      exact (Y'.eq_center_and_radius_of_mem_classAffineSpan hc_mem hdist).1.symm
  exact ⟨hI3, hcij, hri, Y', hYY', fun a b ↦ by rw [hY'_center a, hY'_center b], hY'_center⟩

/-- Maximal equidistant spacing whose centers all coincide. -/
def IsMaximalCoinciding (Y : EquidistantSpacing I n) : Prop := Y.IsMaximal ∧ Y.CentersCoincide
theorem isMaximalCoinciding_def (Y : EquidistantSpacing I n) :
    Y.IsMaximalCoinciding = (Y.IsMaximal ∧ Y.CentersCoincide) := rfl
@[simp] theorem isMaximalCoinciding_iff {Y : EquidistantSpacing I n} :
    Y.IsMaximalCoinciding ↔ Y.IsMaximal ∧ Y.CentersCoincide := Iff.rfl

/-- Maximal equidistant spacing whose centers do not all coincide. -/
def IsMaximalNonCoinciding (Y : EquidistantSpacing I n) : Prop := Y.IsMaximal ∧ ¬ Y.CentersCoincide
theorem isMaximalNonCoinciding_def (Y : EquidistantSpacing I n) :
    Y.IsMaximalNonCoinciding = (Y.IsMaximal ∧ ¬ Y.CentersCoincide) := rfl
@[simp] theorem isMaximalNonCoinciding_iff {Y : EquidistantSpacing I n} :
    Y.IsMaximalNonCoinciding ↔ Y.IsMaximal ∧ ¬ Y.CentersCoincide := Iff.rfl

end EquidistantSpacing

/-- The subset $\mathrm{MPS}_{=}(I, \mathbb{R}^n)$ of maximal spacings whose centers coincide. -/
def maximalSpacingsEq (I n : ℕ) : Set (EquidistantSpacing I n) := {Y | Y.IsMaximalCoinciding}
theorem maximalSpacingsEq_def (I n : ℕ) : maximalSpacingsEq I n = {Y | Y.IsMaximalCoinciding} := rfl
@[simp] theorem mem_maximalSpacingsEq_iff {I n : ℕ} {Y : EquidistantSpacing I n} :
    Y ∈ maximalSpacingsEq I n ↔ Y.IsMaximalCoinciding := Iff.rfl

/-- The subset $\mathrm{MPS}_{\neq}(I, \mathbb{R}^n)$ of maximal spacings whose centers do not
coincide. -/
def maximalSpacingsNeq (I n : ℕ) : Set (EquidistantSpacing I n) := {Y | Y.IsMaximalNonCoinciding}
theorem maximalSpacingsNeq_def (I n : ℕ) :
    maximalSpacingsNeq I n = {Y | Y.IsMaximalNonCoinciding} := rfl
@[simp] theorem mem_maximalSpacingsNeq_iff {I n : ℕ} {Y : EquidistantSpacing I n} :
    Y ∈ maximalSpacingsNeq I n ↔ Y.IsMaximalNonCoinciding := Iff.rfl

/-- Partition of `maximalEquidistantSpacings I n` into `maximalSpacingsEq` and
`maximalSpacingsNeq`. -/
theorem maximalEquidistantSpacings_eq_union (I n : ℕ) :
    maximalEquidistantSpacings I n = maximalSpacingsEq I n ∪ maximalSpacingsNeq I n := by
  ext Y; by_cases hc : Y.CentersCoincide <;>
    [exact ⟨fun h ↦ .inl ⟨h, hc⟩, fun h ↦ h.elim And.left And.left⟩;
     exact ⟨fun h ↦ .inr ⟨h, hc⟩, fun h ↦ h.elim And.left And.left⟩]

/-- Disjointness of `maximalSpacingsEq I n` and `maximalSpacingsNeq I n`. -/
theorem disjoint_maximalSpacingsEq_maximalSpacingsNeq (I n : ℕ) :
    Disjoint (maximalSpacingsEq I n) (maximalSpacingsNeq I n) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2

namespace EquidistantSpacing

variable {I d n : ℕ}

/-- Every non-coinciding maximal equidistant spacing has at least `3` classes (`3 ≤ I`). -/
theorem IsMaximalNonCoinciding.three_le {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) : 3 ≤ I := by
  by_contra hlt; apply hY.2
  rcases eq_or_lt_of_le Y.one_le with rfl | h2
  · exact fun a b ↦ congrArg Y.center (Subsingleton.elim a b)
  · obtain rfl : I = 2 := by omega
    have hmem := hY.1.center_mem_affineSpan_compl (by decide) 0
    have hcompl : ({0}ᶜ : Set (Fin 2)) = {1} := by ext k; fin_cases k <;> simp
    rw [hcompl, Set.image_singleton, AffineSubspace.mem_affineSpan_singleton] at hmem
    intro a b; fin_cases a <;> fin_cases b <;> simp [hmem]

/-- Leave-one-out affine span equality for maximal spacings (`2 ≤ I`). -/
theorem IsMaximal.affineSpan_center_compl_eq {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 2 ≤ I) (i : Fin I) :
    affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) = Y.centersAffineSpan := by
  refine le_antisymm (affineSpan_mono ℝ (Set.image_subset_range Y.center _)) ?_
  rw [centersAffineSpan_def, affineSpan_le]; rintro _ ⟨k, rfl⟩
  by_cases hki : k = i <;> [exact hki ▸ hY.center_mem_affineSpan_compl hI i;
    exact mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hki)]

/-- Leave-one-out affine span equality for non-coinciding maximal spacings. -/
theorem IsMaximalNonCoinciding.affineSpan_center_compl_eq {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) (i : Fin I) :
    affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) = Y.centersAffineSpan :=
  hY.1.affineSpan_center_compl_eq (by have := hY.three_le; omega) i

/-- Leave-two-out strict affine-span inequality for non-coinciding maximal spacings (`i ≠ j`). -/
theorem IsMaximalNonCoinciding.affineSpan_center_pair_compl_lt {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) {i j : Fin I} (hij : i ≠ j) :
    affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I))) < Y.centersAffineSpan := by
  refine lt_of_le_of_ne (affineSpan_mono ℝ (Set.image_subset_range Y.center _)) fun heq ↦ ?_
  obtain ⟨-, -, -, Y', hle, hc', -⟩ :=
    Y.exists_ge_centersCoincide_of_affineSpan_pair_compl_eq hij heq
  exact hY.2 ((hY.1 Y' hle).symm ▸ hc')

/-- Combined leave-out affine rank properties of a non-coinciding maximal spacing. -/
theorem IsMaximalNonCoinciding.leave_out_rank {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) {i j : Fin I} (hij : i ≠ j) :
    affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) = Y.centersAffineSpan ∧
      affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin I))) < Y.centersAffineSpan :=
  ⟨hY.affineSpan_center_compl_eq i, hY.affineSpan_center_pair_compl_lt hij⟩

/-- If two distinct centers coincide in a maximal equidistant spacing, then all centers coincide. -/
theorem IsMaximal.centersCoincide_of_center_eq {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    {i j : Fin I} (hij : i ≠ j) (hci : Y.center i = Y.center j) : Y.CentersCoincide := by
  by_contra hnc
  have hYnc : Y.IsMaximalNonCoinciding := ⟨hY, hnc⟩
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hYnc.three_le
  have himg : Y.center '' ({i, k}ᶜ : Set (Fin I)) = Y.center '' ({k}ᶜ : Set (Fin I)) := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun ⟨m, ⟨_, hmk⟩, hm⟩ ↦ ⟨m, hmk, hm⟩, fun ⟨m, hmk, hm⟩ ↦ ?_⟩
    by_cases hmi : m = i <;> [exact ⟨j, ⟨hij.symm, hkj.symm⟩, hci.symm.trans (hmi ▸ hm)⟩;
      exact ⟨m, ⟨hmi, hmk⟩, hm⟩]
  have heq : affineSpan ℝ (Y.center '' ({i, k}ᶜ : Set (Fin I))) = Y.centersAffineSpan := by
    rw [himg, hYnc.affineSpan_center_compl_eq k]
  exact (hYnc.affineSpan_center_pair_compl_lt hki.symm).ne heq

/-- In a non-coinciding maximal spacing, all class centers are pairwise distinct. -/
theorem IsMaximalNonCoinciding.center_injective {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) : Function.Injective Y.center := fun _ _ hcij ↦ by
  by_contra hij; exact hY.2 (hY.1.centersCoincide_of_center_eq hij hcij)

/-! ### Subsection 5: Orthocentric Centers, Dimension of $\tilde A$, and Maximality Criteria -/

private lemma affineIndependent_center_succAbove_of_isMaximalNonCoinciding
    {Y : EquidistantSpacing (d + 2) n} (hY : Y.IsMaximalNonCoinciding) (i : Fin (d + 2)) :
    AffineIndependent ℝ (Y.center ∘ i.succAbove) := by
  by_contra hnot
  rw [affineIndependent_iff_of_fintype] at hnot; push Not at hnot
  obtain ⟨w, hw0, hw_vsub, a, hwa⟩ := hnot
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0] at hw_vsub
  let u : Fin (d + 1) → ℝ := fun b ↦ if b = a then 0 else -(w a)⁻¹ * w b
  have hu_eq : ∀ b, u b = -(w a)⁻¹ * w b + if b = a then 1 else 0 := fun b ↦ by
    dsimp only [u]; split_ifs with hba <;> [ (subst hba; rw [neg_mul, inv_mul_cancel₀ hwa,
      neg_add_cancel]); ring]
  have hu1 : ∑ b : Fin (d + 1), u b = 1 := by
    simp_rw [hu_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hw0, mul_zero, zero_add,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
  have hu_comb : Finset.univ.affineCombination ℝ (Y.center ∘ i.succAbove) u =
      Y.center (i.succAbove a) := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ _ u hu1]
    have hterm : ∀ b : Fin (d + 1), u b • (Y.center ∘ i.succAbove) b =
        (-(w a)⁻¹) • (w b • (Y.center ∘ i.succAbove) b) +
          if b = a then Y.center (i.succAbove a) else 0 := fun b ↦ by
      rw [hu_eq b, add_smul, mul_smul]; split_ifs with hba <;> simp [hba]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hw_vsub, smul_zero, zero_add,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
  let j := i.succAbove a
  have hmem_pair : Y.center j ∈ affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin (d + 2)))) := by
    have hsub : (Y.center ∘ i.succAbove) '' ({a}ᶜ : Set (Fin (d + 1))) ⊆
        Y.center '' ({i, j}ᶜ : Set (Fin (d + 2))) := by
      rintro _ ⟨b, hb, rfl⟩; refine ⟨i.succAbove b, ?_, rfl⟩
      simp only [j, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨i.succAbove_ne b, fun hjb ↦ hb (i.succAbove_right_injective hjb)⟩
    refine affineSpan_mono ℝ hsub (hu_comb ▸ affineCombination_mem_affineSpan_image hu1
      (fun b _ hb ↦ ?_) (Y.center ∘ i.succAbove))
    have hba : b = a := by simpa using hb
    simp [u, hba]
  have hle : Y.centersAffineSpan ≤ affineSpan ℝ (Y.center '' ({i, j}ᶜ : Set (Fin (d + 2)))) := by
    rw [← hY.affineSpan_center_compl_eq i, affineSpan_le]; rintro _ ⟨k, hk, rfl⟩
    have hki : k ≠ i := hk
    by_cases hkj : k = j <;> [exact hkj ▸ hmem_pair;
      exact mem_affineSpan ℝ (Set.mem_image_of_mem Y.center (by simp [hki, hkj]))]
  exact (hY.affineSpan_center_pair_compl_lt (i.succAbove_ne a).symm).not_ge hle

/-- Centers of a non-coinciding maximal spacing on `d + 2` classes form an orthocentric system. -/
theorem IsMaximalNonCoinciding.isOrthocentricSystem_center {Y : EquidistantSpacing (d + 2) n}
    (hY : Y.IsMaximalNonCoinciding) : IsOrthocentricSystem Y.center := fun i ↦
  ⟨affineIndependent_center_succAbove_of_isMaximalNonCoinciding hY i,
   isOrthocenterOf_iff_mem_affineSpan_and_inner.mpr
    ⟨range_comp_succAbove_eq_image_compl Y.center i ▸
      hY.1.center_mem_affineSpan_compl (by omega) i,
     fun _ b c hb hc ↦ Y.inner_center_sub_center_eq_zero (i.succAbove_ne b)
      (fun h ↦ hb (i.succAbove_right_injective h)) (i.succAbove_ne c)
      (fun h ↦ hc (i.succAbove_right_injective h))⟩⟩

/-- Centers of any non-coinciding maximal spacing `Y : EquidistantSpacing I n` (`3 ≤ I`) form an
orthocentric system after reindexing via `finCongr`. -/
theorem IsMaximalNonCoinciding.isOrthocentricSystem_center_finCongr {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) :
    IsOrthocentricSystem
      (Y.center ∘ finCongr (by have := hY.three_le; omega : (I - 2) + 2 = I)) := by
  have hI3 := hY.three_le; rcases I with _ | _ | d <;> try omega
  have hcomp : Y.center ∘ finCongr (by omega : (d + 2 - 2) + 2 = d + 2) = Y.center := by ext; rfl
  rw [hcomp]; exact hY.isOrthocentricSystem_center

/-- Dimension of `Y.centersDirection` for a non-coinciding maximal spacing is `I - 2`. -/
theorem IsMaximalNonCoinciding.finrank_centersDirection {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) : Module.finrank ℝ Y.centersDirection = I - 2 := by
  have hortho := hY.isOrthocentricSystem_center_finCongr
  have hrange : Set.range (Y.center ∘
      finCongr (by have := hY.three_le; omega : (I - 2) + 2 = I)) = Set.range Y.center := by
    ext p; simp [(finCongr _).surjective.exists]
  rw [centersDirection_eq_vectorSpan, ← hrange]
  exact finrank_vectorSpan_of_isOrthocentricSystem hortho

/-- Dimension formula for `Y.centersDirection` when `Y` is maximal (`0` if `Y.CentersCoincide`,
else `I - 2`). -/
theorem IsMaximal.finrank_centersDirection {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    Module.finrank ℝ Y.centersDirection =
      @ite ℕ Y.CentersCoincide (Classical.propDecidable Y.CentersCoincide) 0 (I - 2) := by
  split_ifs with hc
  · exact Y.centersCoincide_iff_finrank_centersDirection_eq_zero.mp hc
  · exact IsMaximalNonCoinciding.finrank_centersDirection ⟨hY, hc⟩

/-- Ambient dimension identity for maximal equidistant spacings:
`finrank Y.centersDirection + ∑ i, finrank (Y.classDirection i) = n`. -/
theorem IsMaximal.finrank_centersDirection_add_sum_finrank_classDirection
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    Module.finrank ℝ Y.centersDirection + ∑ i, Module.finrank ℝ (Y.classDirection i) = n := by
  classical
  have hle := Y.finrank_centersDirection_add_sum_finrank_classDirection_le
  by_contra hne; have hlt := lt_of_le_of_ne hle hne
  let W := (Finset.univ : Finset (Option (Fin I))).sup Y.extendedDirectionFamily
  have hW_le : Module.finrank ℝ W ≤
      Module.finrank ℝ Y.centersDirection + ∑ i, Module.finrank ℝ (Y.classDirection i) := by
    have hsup : ∀ s : Finset (Option (Fin I)),
        Module.finrank ℝ ↥(s.sup Y.extendedDirectionFamily) ≤
          ∑ a ∈ s, Module.finrank ℝ (Y.extendedDirectionFamily a) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq
          (Y.extendedDirectionFamily a) (s.sup Y.extendedDirectionFamily)
        omega
    have h := hsup Finset.univ; rw [Fintype.sum_option] at h; exact h
  have hWperp_pos : 0 < Module.finrank ℝ Wᗮ := by
    have hsum := W.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at hsum; omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let u : EuclideanSpace ℝ (Fin n) := (b ⟨0, hWperp_pos⟩ : EuclideanSpace ℝ (Fin n))
  have hu_mem : u ∈ Wᗮ := (b ⟨0, hWperp_pos⟩).2
  have hu_norm : ‖u‖ = 1 := (Submodule.norm_coe _).trans (b.orthonormal.1 _)
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  by_cases hex_pos : ∃ i : Fin I, 0 < Y.radius i
  · obtain ⟨i, hri_pos⟩ := hex_pos
    let z : EuclideanSpace ℝ (Fin n) := Y.center i + Y.radius i • u
    have hz_notMem : z ∉ Y.classes i := fun hz ↦ by
      have hmem := Y.sub_center_mem_classDirection hz
      rw [show z - Y.center i = Y.radius i • u by simp [z]] at hmem
      have hu_cls : u ∈ Y.classDirection i := by
        simpa [inv_smul_smul₀ hri_pos.ne'] using (Y.classDirection i).smul_mem (Y.radius i)⁻¹ hmem
      have h0 : ⟪u, u⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal
        (Finset.le_sup (f := Y.extendedDirectionFamily) (Finset.mem_univ (some i)) hu_cls) hu_mem
      rw [real_inner_self_eq_norm_sq, hu_norm] at h0; norm_num at h0
    let U : Fin I → Set (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ if j = i then insert z (Y.classes i) else Y.classes j
    have hU_ne : ∀ j, (U j).Nonempty := fun j ↦ by
      dsimp only [U]; split_ifs <;> [exact Set.insert_nonempty _ _; exact Y.nonempty_classes j]
    have hU_eq : IsEquidistantSpacing U := by
      rcases le_or_gt 2 I with hI2 | hI1
      · refine IsEquidistantSpacing.of_two_le hI2 hU_ne fun j k hjk x hx y hy ↦ ?_
        have hdist_z : ∀ {m : Fin I}, m ≠ i → ∀ ym ∈ Y.classes m, ‖z - ym‖ = 1 := by
          intro m hmi ym hym; apply norm_eq_one_of_sq
          have hw_mem : (Y.center i - Y.center m) + (Y.center m - ym) ∈ W := by
            refine W.add_mem (Finset.le_sup (f := Y.extendedDirectionFamily)
              (Finset.mem_univ none) (AffineSubspace.vsub_mem_direction
                (Y.center_mem_centersAffineSpan i) (Y.center_mem_centersAffineSpan m))) ?_
            rw [show Y.center m - ym = -(ym - Y.center m) by abel]
            exact W.neg_mem (Finset.le_sup (f := Y.extendedDirectionFamily)
              (Finset.mem_univ (some m)) (Y.sub_center_mem_classDirection hym))
          have ho1 : ⟪Y.radius i • u, (Y.center i - Y.center m) + (Y.center m - ym)⟫_ℝ = 0 := by
            rw [inner_smul_left, RCLike.conj_to_real,
              Submodule.inner_left_of_mem_orthogonal hw_mem hu_mem, mul_zero]
          have ho2 : ⟪Y.center i - Y.center m, Y.center m - ym⟫_ℝ = 0 := by
            rw [show Y.center m - ym = -(ym - Y.center m) by abel, inner_neg_right, real_inner_comm,
              Y.inner_sub_center_center_sub_center_eq_zero i m hym, neg_zero]
          rw [show z - ym = Y.radius i • u + ((Y.center i - Y.center m) + (Y.center m - ym)) by
                simp [z]; abel,
            norm_add_sq_real, ho1, norm_add_sq_real, ho2, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, hu_norm, Y.norm_center_sub_center_sq hmi.symm,
            Y.norm_center_sub_eq_radius hym]; ring
        dsimp only [U] at hx hy
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl] at hx; rw [ite_eq_right hjk.symm] at hy
          rcases hx with rfl | hx <;> [exact hdist_z hjk.symm y hy;
            exact Y.norm_sub_eq_one hjk hx hy]
        · rw [ite_eq_right hji] at hx
          by_cases hki : k = i
          · subst hki; rw [ite_eq_left rfl] at hy
            rcases hy with rfl | hy <;> [ (rw [norm_sub_rev]; exact hdist_z hji x hx);
              exact Y.norm_sub_eq_one hjk hx hy]
          · rw [ite_eq_right hki] at hy; exact Y.norm_sub_eq_one hjk hx hy
      · have hIeq : I = 1 := by have := Y.one_le; omega
        refine IsEquidistantSpacing.of_eq_one hIeq hU_ne (Y.center i) (Y.radius i)
          (Y.radius_nonneg i) (Y.radius_le_one i) fun j y hy ↦ ?_
        obtain rfl : j = i := by subst hIeq; exact Subsingleton.elim j i
        dsimp only [U] at hy; rw [ite_eq_left rfl] at hy
        rcases hy with rfl | hy <;> [simp [z, norm_smul, abs_of_pos hri_pos, hu_norm];
          exact Y.norm_sub_center_eq_radius hy]
    let Y' : EquidistantSpacing I n := ⟨U, hU_eq⟩
    have hle' : Y ≤ Y' := fun j ↦ by
      change Y.classes j ⊆ U j; dsimp only [U]
      split_ifs with hji <;> [exact hji ▸ Set.subset_insert _ _; rfl]
    have hmem : z ∈ Y.classes i := by rw [hY Y' hle']; change z ∈ U i; simp [U]
    exact hz_notMem hmem
  · push Not at hex_pos
    have hr0 : ∀ i : Fin I, Y.radius i = 0 := fun i ↦ le_antisymm (hex_pos i) (Y.radius_nonneg i)
    rcases le_or_gt 2 I with hI2 | hI1
    · have hp : ∀ i j : Fin I, i ≠ j → ‖Y.center i - Y.center j‖ = 1 := fun i j hij ↦ by
        apply norm_eq_one_of_sq; rw [Y.norm_center_sub_center_sq hij, hr0 i, hr0 j]; ring
      have hind := affineIndependent_of_pairwise_norm_sub_eq zero_lt_one hp
      let i₀ : Fin I := ⟨0, Y.one_le⟩
      have hnot := hind.notMem_affineSpan_sdiff i₀ Set.univ
      have hsdiff : (Set.univ \ {i₀} : Set (Fin I)) = {i₀}ᶜ := by ext k; simp
      rw [hsdiff] at hnot; exact hnot (hY.center_mem_affineSpan_compl hI2 i₀)
    · have hIeq : I = 1 := by have := Y.one_le; omega
      let i₀ : Fin I := ⟨0, Y.one_le⟩
      have hcls0 := (Y.radius_eq_zero_iff_classes_eq_singleton i₀).mp (hr0 i₀)
      let U : Fin I → Set (EuclideanSpace ℝ (Fin n)) := fun _ ↦ {Y.center i₀, Y.center i₀ + u}
      have hU_eq : IsEquidistantSpacing U := by
        refine IsEquidistantSpacing.of_eq_one hIeq (fun _ ↦ ⟨Y.center i₀, by simp [U]⟩)
          (Y.center i₀ + (1 / 2 : ℝ) • u) (1 / 2) (by norm_num) (by norm_num) fun _ y hy ↦ ?_
        rcases hy with rfl | rfl
        · rw [show Y.center i₀ - (Y.center i₀ + (1 / 2 : ℝ) • u) = -(1 / 2 : ℝ) • u by module,
            norm_smul, Real.norm_eq_abs, hu_norm]; norm_num
        · rw [show Y.center i₀ + u - (Y.center i₀ + (1 / 2 : ℝ) • u) = (1 / 2 : ℝ) • u by module,
            norm_smul, Real.norm_eq_abs, hu_norm]; norm_num
      let Y' : EquidistantSpacing I n := ⟨U, hU_eq⟩
      have hle' : Y ≤ Y' := fun j y hy ↦ by
        obtain rfl : j = i₀ := by subst hIeq; exact Subsingleton.elim j i₀
        rw [hcls0] at hy; rcases hy with rfl; simp [Y', U]
      have hmem : Y.center i₀ + u ∈ Y'.classes i₀ := by simp [Y', U]
      rw [← hY Y' hle', hcls0, Set.mem_singleton_iff] at hmem
      exact hu_ne (by simpa using congrArg (· - Y.center i₀) hmem)

private lemma eq_of_le_of_full_spheres_of_sum_finrank_ge {Y Y' : EquidistantSpacing I n}
    (hle : Y ≤ Y')
    (hfull : ∀ i : Fin I, Y.classes i = Metric.sphere (Y.center i) (Y.radius i) ∩
      (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))))
    (hsum : ∑ i, Module.finrank ℝ (Y'.classDirection i) ≤
      ∑ i, Module.finrank ℝ (Y.classDirection i)) : Y = Y' := by
  have hle_dir : ∀ i, Y.classDirection i ≤ Y'.classDirection i := fun i ↦
    AffineSubspace.direction_le (affineSpan_mono ℝ (hle i))
  have hle_fin : ∀ i, Module.finrank ℝ (Y.classDirection i) ≤
      Module.finrank ℝ (Y'.classDirection i) := fun i ↦ Submodule.finrank_mono (hle_dir i)
  have heq_fin : ∀ i, Module.finrank ℝ (Y.classDirection i) =
      Module.finrank ℝ (Y'.classDirection i) := fun i ↦ by
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle_fin j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_fin i) hne⟩
    omega
  refine le_antisymm hle fun i y hy ↦ ?_
  have hdir_eq := Submodule.eq_of_le_of_finrank_eq (hle_dir i) (heq_fin i)
  obtain ⟨y₀, hy₀⟩ := Y.nonempty_classes i
  have hspan_eq : Y.classAffineSpan i = Y'.classAffineSpan i := by
    rw [← AffineSubspace.mk'_eq (Y.classes_subset_classAffineSpan i hy₀),
      ← AffineSubspace.mk'_eq (Y'.classes_subset_classAffineSpan i (hle i hy₀)),
      ← classDirection_def, hdir_eq, classDirection_def]
  have hcr := Y.eq_center_and_radius_of_mem_classAffineSpan
    (hspan_eq.symm ▸ Y'.center_mem_classAffineSpan i)
    (fun x hx ↦ Y'.norm_sub_center_eq_radius (hle i hx))
  rw [hfull i]; refine ⟨?_, hspan_eq.symm ▸ Y'.classes_subset_classAffineSpan i hy⟩
  rw [Metric.mem_sphere, ← hcr.1, ← hcr.2]; exact Y'.dist_center_eq_radius hy

/-- Converse maximality criterion for coinciding-center spacings: full spheres plus
`∑ i, finrank (Y.classDirection i) = n` imply `Y.IsMaximalCoinciding`. -/
theorem isMaximal_of_coinciding_full (Y : EquidistantSpacing I n)
    (hfull : ∀ i : Fin I, Y.classes i = Metric.sphere (Y.center i) (Y.radius i) ∩
      (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))))
    (hdim : ∑ i, Module.finrank ℝ (Y.classDirection i) = n) : Y.IsMaximalCoinciding := by
  have hc : Y.CentersCoincide := by
    rw [centersCoincide_iff_finrank_centersDirection_eq_zero]
    have hle := Y.finrank_centersDirection_add_sum_finrank_classDirection_le; omega
  refine ⟨fun Y' hle ↦ eq_of_le_of_full_spheres_of_sum_finrank_ge hle hfull ?_, hc⟩
  have hle' := Y'.finrank_centersDirection_add_sum_finrank_classDirection_le; omega

private lemma exists_radius_sq_gt_half_of_isOrthocentricSystem {m : ℕ} (hm : 1 ≤ m)
    {Y : EquidistantSpacing (m + 2) n} (hortho : IsOrthocentricSystem Y.center) :
    ∃ i : Fin (m + 2), 1 / 2 < Y.radius i ^ 2 := by
  have h12 := ((isOrthocentricSystem_tfae hm Y.center).out 1 2).mp hortho
  obtain ⟨lam, hne, hdist, hsum, _⟩ := h12
  have hlam_eq : ∀ p : Fin (m + 2), lam p = 1 / 2 - Y.radius p ^ 2 :=
    eq_of_pairwise_add_eq hm (g := fun p ↦ 1 / 2 - Y.radius p ^ 2) fun p q hpq ↦ by
      linarith [hdist p q hpq, Y.norm_center_sub_center_sq hpq]
  have hex_neg : ∃ p : Fin (m + 2), lam p < 0 := by
    by_contra! hall
    have hpos : 0 < ∑ p : Fin (m + 2), (lam p)⁻¹ :=
      Finset.sum_pos (fun p _ ↦ inv_pos.mpr (lt_of_le_of_ne (hall p) (hne p).symm))
        Finset.univ_nonempty
    linarith
  obtain ⟨p, hp⟩ := hex_neg; exact ⟨p, by linarith [hlam_eq p]⟩

/-- Converse maximality criterion on `d + 2` classes (`1 ≤ d`) when `Y.center` is an orthocentric
system, every class is a full sphere, and total dimension equals `n`. -/
theorem isMaximalNonCoinciding_of_orthocentric_full_succ {d : ℕ} (hd : 1 ≤ d)
    (Y : EquidistantSpacing (d + 2) n) (hortho : IsOrthocentricSystem Y.center)
    (hfull : ∀ i : Fin (d + 2), Y.classes i = Metric.sphere (Y.center i) (Y.radius i) ∩
      (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))))
    (hdim : Module.finrank ℝ Y.centersDirection +
      ∑ i, Module.finrank ℝ (Y.classDirection i) = n) : Y.IsMaximalNonCoinciding := by
  have hnc : ¬ Y.CentersCoincide := fun hc ↦ by
    have h01 : (0 : Fin (d + 2)) = 1 := (hortho.injective hd) (hc 0 1); simp at h01
  refine ⟨fun Y' hle ↦ ?_, hnc⟩
  obtain ⟨Y'', hle', hmax''⟩ := Y'.exists_isMaximal_ge
  have hle'' : Y ≤ Y'' := hle.trans hle'
  have hnc'' : ¬ Y''.CentersCoincide := fun hc'' ↦ by
    obtain ⟨i₀, hi₀⟩ := exists_radius_sq_gt_half_of_isOrthocentricSystem hd hortho
    have hr''_sq : Y''.radius i₀ ^ 2 = 1 / 2 :=
      eq_of_pairwise_add_eq hd (f := fun p ↦ Y''.radius p ^ 2) (g := fun _ ↦ 1 / 2)
        (fun p q hpq ↦ by
          have e := Y''.norm_center_sub_center_sq hpq
          rw [hc'' p q, sub_self, norm_zero] at e; linarith) i₀
    have hpair : (Y''.center i₀, Y''.radius i₀) ∈ Y.equidistantPairs i₀ :=
      (Y.mem_equidistantPairs_iff).mpr fun y hy ↦ Y''.norm_sub_center_eq_radius (hle'' i₀ hy)
    have hr_le : Y.radius i₀ ≤ Y''.radius i₀ := (Y.isLeast_radius i₀).2 ⟨_, hpair, rfl⟩
    nlinarith [Y.radius_nonneg i₀, Y''.radius_nonneg i₀]
  have hfin_Y : Module.finrank ℝ Y.centersDirection = d := by
    rw [centersDirection_eq_vectorSpan]; exact finrank_vectorSpan_of_isOrthocentricSystem hortho
  have hfin_Y'' := IsMaximalNonCoinciding.finrank_centersDirection ⟨hmax'', hnc''⟩
  have hdim'' := hmax''.finrank_centersDirection_add_sum_finrank_classDirection
  have heq'' := eq_of_le_of_full_spheres_of_sum_finrank_ge hle'' hfull (by omega)
  exact le_antisymm hle (heq'' ▸ hle')

/-- Converse maximality criterion for general `I` (`3 ≤ I`) when the centers form an orthocentric
system. -/
theorem isMaximal_of_orthocentric_full (Y : EquidistantSpacing I n) (hI : 3 ≤ I)
    (hortho : IsOrthocentricSystem (Y.center ∘ finCongr (by omega : (I - 2) + 2 = I)))
    (hfull : ∀ i : Fin I, Y.classes i = Metric.sphere (Y.center i) (Y.radius i) ∩
      (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin n))))
    (hdim : Module.finrank ℝ Y.centersDirection +
      ∑ i, Module.finrank ℝ (Y.classDirection i) = n) : Y.IsMaximalNonCoinciding := by
  rcases I with _ | _ | d <;> try omega
  have hcomp : Y.center ∘ finCongr (by omega : (d + 2 - 2) + 2 = d + 2) = Y.center := by ext; rfl
  exact isMaximalNonCoinciding_of_orthocentric_full_succ (by omega) Y (hcomp ▸ hortho) hfull hdim

/-! ### Ortho-Reflection Orthocenters, Simplices, and Small Orthocentric Systems -/

/-- For `3 ≤ I` and `j ≠ i`, `Y.projCenterCompl _ i = Y.center j ↔ Y.radius j = √2 / 2`. -/
theorem projCenterCompl_eq_center_iff_radius_eq (Y : EquidistantSpacing I n) (hI : 3 ≤ I)
    {i j : Fin I} (hji : j ≠ i) :
    Y.projCenterCompl (by omega) i = Y.center j ↔ Y.radius j = Real.sqrt 2 / 2 := by
  have hI2 : 2 ≤ I := by omega
  have := Y.nonempty_affineSpan_center_compl hI2 i
  constructor
  · intro heq
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hI
    have hdir : Y.center j - Y.center k ∈
        (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hji))
        (mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hki))
    have horth_vec := Y.sub_projCenterCompl_mem_orthogonal hI2 i; rw [heq] at horth_vec
    have hortho := Submodule.inner_left_of_mem_orthogonal hdir horth_vec
    have hpyth : ‖Y.center i - Y.center k‖ ^ 2 =
        ‖Y.center i - Y.center j‖ ^ 2 + ‖Y.center j - Y.center k‖ ^ 2 := by
      rw [show Y.center i - Y.center k =
            (Y.center i - Y.center j) + (Y.center j - Y.center k) by abel,
        norm_add_sq_real, hortho]; ring
    rw [Y.norm_center_sub_center_sq hki.symm, Y.norm_center_sub_center_sq hji.symm,
      Y.norm_center_sub_center_sq hkj.symm] at hpyth
    have hrj_sq : Y.radius j ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
    exact (sq_eq_sq₀ (Y.radius_nonneg j) (by positivity)).mp hrj_sq
  · intro hrj
    have hrj_sq : Y.radius j ^ 2 = 1 / 2 := by
      rw [hrj, div_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [projCenterCompl_def, affineProj_eq_iff]
    refine ⟨mem_affineSpan ℝ (Set.mem_image_of_mem Y.center hji), ?_⟩
    rw [direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨_, ⟨k, hki, rfl⟩, _, ⟨m, hmi, rfl⟩, rfl⟩
    change ⟪Y.center k - Y.center m, Y.center i - Y.center j⟫_ℝ = 0
    have hsingle : ∀ a : Fin I, a ≠ i →
        ⟪Y.center j - Y.center a, Y.center i - Y.center j⟫_ℝ = 0 := fun a hai ↦ by
      by_cases haj : a = j
      · subst haj; simp
      · have hnorm := norm_add_sq_real (Y.center i - Y.center j) (Y.center j - Y.center a)
        rw [show (Y.center i - Y.center j) + (Y.center j - Y.center a) =
              Y.center i - Y.center a by abel,
          Y.norm_center_sub_center_sq hai.symm, Y.norm_center_sub_center_sq hji.symm,
          Y.norm_center_sub_center_sq (Ne.symm haj), hrj_sq, real_inner_comm] at hnorm
        linarith
    rw [show Y.center k - Y.center m =
          (Y.center j - Y.center m) - (Y.center j - Y.center k) by abel,
      inner_sub_left, hsingle m hmi, hsingle k hki, sub_zero]

/-- For `3 ≤ I`, `Y.projCenterCompl _ i` avoids all remaining centers iff `Y.radius j ≠ √2 / 2`
for every `j ≠ i`. -/
theorem projCenterCompl_notMem_image_compl_iff (Y : EquidistantSpacing I n) (hI : 3 ≤ I)
    (i : Fin I) : Y.projCenterCompl (by omega) i ∉ Y.center '' ({i}ᶜ : Set (Fin I)) ↔
      ∀ j : Fin I, j ≠ i → Y.radius j ≠ Real.sqrt 2 / 2 := by
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, not_exists, not_and]
  exact ⟨fun h j hji hr ↦ h j hji ((Y.projCenterCompl_eq_center_iff_radius_eq hI hji).mpr hr).symm,
    fun h j hji heq ↦ h j hji ((Y.projCenterCompl_eq_center_iff_radius_eq hI hji).mp heq.symm)⟩

/-- If `Y.center` is affinely independent on `d + 2` classes, then `Y.projCenterCompl _ i` is an
orthocenter of the `d`-simplex formed by the remaining `d + 1` centers. -/
theorem isOrthocenterOf_projCenterCompl (Y : EquidistantSpacing (d + 2) n)
    (hind : AffineIndependent ℝ Y.center) (i : Fin (d + 2)) :
    IsOrthocenterOf ⟨Y.center ∘ i.succAbove, hind.comp_embedding i.succAboveEmb⟩
      (Y.projCenterCompl (by omega) i) := by
  rw [isOrthocenterOf_iff_mem_affineSpan_and_inner]
  refine ⟨range_comp_succAbove_eq_image_compl Y.center i ▸ Y.projCenterCompl_mem (by omega) i,
    fun a b c hb hc ↦ ?_⟩
  change ⟪Y.projCenterCompl (by omega) i - Y.center (i.succAbove a),
    Y.center (i.succAbove b) - Y.center (i.succAbove c)⟫_ℝ = 0
  have hbc_dir : Y.center (i.succAbove b) - Y.center (i.succAbove c) ∈
      (affineSpan ℝ (Y.center '' ({i}ᶜ : Set (Fin (d + 2))))).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem Y.center (i.succAbove_ne b))
      (Set.mem_image_of_mem Y.center (i.succAbove_ne c))
  have horth_proj := Submodule.inner_left_of_mem_orthogonal hbc_dir
    (Y.sub_projCenterCompl_mem_orthogonal (by omega) i)
  have horth_edge := Y.inner_center_sub_center_eq_zero (i.succAbove_ne b)
    (fun h ↦ hb (i.succAbove_right_injective h)) (i.succAbove_ne c)
    (fun h ↦ hc (i.succAbove_right_injective h))
  rw [show Y.projCenterCompl (by omega) i - Y.center (i.succAbove a) =
        (Y.center i - Y.center (i.succAbove a)) -
          (Y.center i - Y.projCenterCompl (by omega) i) by abel,
    inner_sub_left, horth_edge, horth_proj, sub_zero]

/-- Specialization of `isOrthocenterOf_projCenterCompl` to `Fin.last (d + 1)`. -/
theorem isOrthocenterOf_projCenterCompl_last (Y : EquidistantSpacing (d + 2) n)
    (hind : AffineIndependent ℝ Y.center) :
    IsOrthocenterOf
      ⟨Y.center ∘ (Fin.last (d + 1)).succAbove,
        hind.comp_embedding (Fin.last (d + 1)).succAboveEmb⟩
      (Y.projCenterCompl (by omega) (Fin.last (d + 1))) :=
  Y.isOrthocenterOf_projCenterCompl hind (Fin.last (d + 1))

/-- For `1 ≤ d`, affinely independent centers `Y.center`, and `∀ j ≠ i, Y.radius j ≠ √2 / 2`,
replacing `Y.center i` by `Y.projCenterCompl _ i` yields a full non-degenerate orthocentric system.
-/
theorem isOrthocentricSystem_update_projCenterCompl {d : ℕ} (hd : 1 ≤ d)
    (Y : EquidistantSpacing (d + 2) n) (hind : AffineIndependent ℝ Y.center) (i : Fin (d + 2))
    (hrad : ∀ j : Fin (d + 2), j ≠ i → Y.radius j ≠ Real.sqrt 2 / 2) :
    IsOrthocentricSystem (Function.update Y.center i (Y.projCenterCompl (by omega) i)) := by
  let x' := Function.update Y.center i (Y.projCenterCompl (by omega) i)
  have hcomp : x' ∘ i.succAbove = Y.center ∘ i.succAbove := by ext a; simp [x']
  have hind_face : AffineIndependent ℝ (x' ∘ i.succAbove) :=
    hcomp ▸ hind.comp_embedding i.succAboveEmb
  have ho : IsOrthocenterOf ⟨x' ∘ i.succAbove, hind_face⟩ (x' i) := by
    rw [isOrthocenterOf_iff_mem_affineSpan_and_inner]
    have h1 := isOrthocenterOf_iff_mem_affineSpan_and_inner.mp
      (Y.isOrthocenterOf_projCenterCompl hind i)
    have hxi : x' i = Y.projCenterCompl (by omega) i := Function.update_self i _ _
    simpa only [hxi, hcomp] using h1
  refine IsOrthocentricSystem.of_isOrthocenterOf hd hind_face ho fun j hji ↦ ?_
  change Function.update Y.center i (Y.projCenterCompl (by omega) i) i ≠
    Function.update Y.center i (Y.projCenterCompl (by omega) i) j
  rw [Function.update_self, Function.update_of_ne hji]
  exact fun heq ↦ hrad j hji ((Y.projCenterCompl_eq_center_iff_radius_eq (by omega) hji).mp heq)

/-- Pairwise-distinct index formulation of opposite-edge orthogonality for centers. -/
theorem inner_center_sub_center_eq_zero_of_pairwise (Y : EquidistantSpacing I n)
    {i j k l : Fin I} (hpw : Pairwise ((· ≠ ·) on ![i, j, k, l])) :
    ⟪Y.center i - Y.center j, Y.center k - Y.center l⟫_ℝ = 0 :=
  Y.inner_center_sub_center_eq_zero (hpw (by decide : (2 : Fin 4) ≠ 0))
    (hpw (by decide : (2 : Fin 4) ≠ 1)) (hpw (by decide : (3 : Fin 4) ≠ 0))
    (hpw (by decide : (3 : Fin 4) ≠ 1))

/-- Whenever the centers of an equidistant spacing on `d + 1` classes are affinely independent,
they form an orthocentric `d`-simplex. -/
theorem isOrthocentricSimplex_centers (Y : EquidistantSpacing (d + 1) n)
    (h : AffineIndependent ℝ Y.center) : IsOrthocentricSimplex ⟨Y.center, h⟩ := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d := ⟨Y.center, h⟩
  rcases d with _ | _ | _ | m
  · exact ⟨s.points 0, isOrthocenterOf_zero_iff.mpr rfl⟩
  · refine ⟨s.points 0, fun i ↦ (mem_altitude_iff s i _).mpr ⟨s.mem_affineSpan_range 0, ?_⟩⟩
    have hcompl : ({i}ᶜ : Set (Fin 2)) = {i.rev} := by ext j; fin_cases i <;> fin_cases j <;> simp
    rw [hcompl, Set.image_singleton, vectorSpan_singleton]
    intro u hu; rw [(Submodule.mem_bot ℝ).mp hu, inner_zero_left]
  · exact isOrthocentricSimplex_triangle s
  · refine ⟨s.mongePoint, isOrthocenterOf_mongePoint_of_ortho_edges fun i j hij ↦ ?_⟩
    rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real]
    suffices h0 : ⟪Y.center i - Y.center j, v⟫_ℝ = 0 by rw [h0, mul_zero]
    rw [vectorSpan_def] at hv
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hv
    rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk hl
    exact Y.inner_center_sub_center_eq_zero hk.1 hk.2 hl.1 hl.2

/-! ### Subsection 6: Inner and Non-Inner Classes -/

/-- Class `i` of `Y` is an *inner class* when `Y.center i` lies in the convex hull of the
remaining centers. -/
def IsInnerClass (Y : EquidistantSpacing I n) (i : Fin I) : Prop :=
  Y.center i ∈ convexHull ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))
theorem isInnerClass_def (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.IsInnerClass i = (Y.center i ∈ convexHull ℝ (Y.center '' ({i}ᶜ : Set (Fin I)))) := rfl
@[simp] theorem isInnerClass_iff {Y : EquidistantSpacing I n} {i : Fin I} :
    Y.IsInnerClass i ↔ Y.center i ∈ convexHull ℝ (Y.center '' ({i}ᶜ : Set (Fin I))) := Iff.rfl

/-- Class `i` of `Y` is a *non-inner class* when it is not an inner class. -/
def IsNonInnerClass (Y : EquidistantSpacing I n) (i : Fin I) : Prop := ¬ Y.IsInnerClass i
theorem isNonInnerClass_def (Y : EquidistantSpacing I n) (i : Fin I) :
    Y.IsNonInnerClass i = ¬ Y.IsInnerClass i := rfl
@[simp] theorem isNonInnerClass_iff {Y : EquidistantSpacing I n} {i : Fin I} :
    Y.IsNonInnerClass i ↔ ¬ Y.IsInnerClass i := Iff.rfl

/-- Whenever `2 ≤ I` and `Y.CentersCoincide`, every class of `Y` is an inner class. -/
theorem CentersCoincide.isInnerClass {Y : EquidistantSpacing I n} (hc : Y.CentersCoincide)
    (hI : 2 ≤ I) (i : Fin I) : Y.IsInnerClass i := by
  obtain ⟨j, hj⟩ := compl_singleton_nonempty_of_two_le hI i
  rw [isInnerClass_iff, hc i j]; exact subset_convexHull ℝ _ (Set.mem_image_of_mem Y.center hj)

/-- Every non-coinciding maximal spacing has a unique inner class. -/
theorem IsMaximalNonCoinciding.existsUnique_isInnerClass {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximalNonCoinciding) : ∃! i : Fin I, Y.IsInnerClass i := by
  have hI3 := hY.three_le; rcases I with _ | _ | d <;> try omega
  exact existsUnique_mem_convexHull_compl_of_isOrthocentricSystem (by omega)
    hY.isOrthocentricSystem_center

/-- Every maximal equidistant spacing with `2 ≤ I` has at least one inner class. -/
theorem IsMaximal.exists_isInnerClass {Y : EquidistantSpacing I n} (hY : Y.IsMaximal)
    (hI : 2 ≤ I) : ∃ i : Fin I, Y.IsInnerClass i := by
  by_cases hc : Y.CentersCoincide
  · exact ⟨⟨0, by omega⟩, hc.isInnerClass hI _⟩
  · obtain ⟨i, hi, -⟩ := IsMaximalNonCoinciding.existsUnique_isInnerClass ⟨hY, hc⟩; exact ⟨i, hi⟩

end EquidistantSpacing

/-! ### Sharpness Counterexample and Realization of Scaled Orthocentric Systems -/

/-- Concrete `3`-class equidistant spacing in $\mathbb{R}^3$ (`r = ![√2 / 2, 0, 0]`,
`c = ![(0, 0, 0), (√2 / 2, 0, 0), (0, √2 / 2, 0)]`) whose centers are affinely independent, yet
projecting `c_2` onto `aff(c_0, c_1)` gives `c*_2 = c_0`, so replacing `c_2` by `c*_2` repeats
`c_0` and fails `IsOrthocentricSystem`. -/
theorem exists_affineIndependent_centers_projCenterCompl_not_isOrthocentricSystem :
    ∃ Y : EquidistantSpacing 3 3, AffineIndependent ℝ Y.center ∧
      Y.projCenterCompl (by decide) 2 = Y.center 0 ∧
      ¬ IsOrthocentricSystem (Function.update Y.center 2 (Y.projCenterCompl (by decide) 2)) := by
  let s : ℝ := Real.sqrt 2 / 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  let r : Fin 3 → ℝ := ![s, 0, 0]
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![!₂[(0 : ℝ), 0, 0], !₂[s, 0, 0], !₂[(0 : ℝ), s, 0]]
  let e₂ : EuclideanSpace ℝ (Fin 3) := !₂[(0 : ℝ), 0, 1]
  have he₂_ne : e₂ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h)
  let V : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ![Submodule.span ℝ {e₂}, ⊥, ⊥]
  have hr : ∀ i, r i ∈ Set.Icc 0 1 := fun i ↦ by
    have hs_le : s ≤ 1 := by nlinarith
    fin_cases i <;> simp [r, hs_pos.le, hs_le]
  have hc : ∀ i j, i ≠ j → ‖c i - c j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2 := fun i j hij ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [c, r, hs_sq]; ring
  have hdim : ∀ i, 0 < r i ↔ 0 < Module.finrank ℝ (V i) := fun i ↦ by
    fin_cases i
    · change 0 < s ↔ 0 < Module.finrank ℝ (Submodule.span ℝ {e₂})
      rw [finrank_span_singleton he₂_ne]; simp [hs_pos]
    · change (0 : ℝ) < 0 ↔ 0 < Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))); simp
    · change (0 : ℝ) < 0 ↔ 0 < Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))); simp
  have hVortho : Pairwise (fun i j ↦ V i ⟂ V j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp [V]
  have hVcenters : ∀ i, V i ⟂ vectorSpan ℝ (Set.range c) := fun i ↦ by
    rw [isOrtho_vectorSpan_range_iff_forall_inner_eq_zero]; intro a b v hv; fin_cases i
    · rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
      fin_cases a <;> fin_cases b <;> simp [c, e₂, PiLp.inner_apply, Fin.sum_univ_three]
    · rw [(Submodule.mem_bot ℝ).mp hv, inner_zero_left]
    · rw [(Submodule.mem_bot ℝ).mp hv, inner_zero_left]
  let Y := constructSpacing (by decide) r hr c V hc hdim hVortho hVcenters
  have hYc : Y.center = c := funext (constructSpacing_center _ _ _ _ _ _ _ _ _)
  have hYr0 : Y.radius 0 = Real.sqrt 2 / 2 := constructSpacing_radius _ _ _ _ _ _ _ _ _ 0
  have hind : AffineIndependent ℝ Y.center := by
    rw [hYc, affineIndependent_iff_of_fintype]; intro w hw0 hw
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0, Fin.sum_univ_three] at hw
    rw [Fin.sum_univ_three] at hw0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw; simp [c] at h0 h1
    have hw1 : w 1 = 0 := h0.resolve_right hs_pos.ne'
    have hw2 : w 2 = 0 := h1.resolve_right hs_pos.ne'
    intro a; fin_cases a <;> simp_all
  have hproj : Y.projCenterCompl (by decide) 2 = Y.center 0 :=
    (Y.projCenterCompl_eq_center_iff_radius_eq (by decide) (by decide : (0 : Fin 3) ≠ 2)).mpr hYr0
  refine ⟨Y, hind, hproj, fun hsys ↦ ?_⟩; obtain ⟨hind1, _⟩ := hsys 1
  have heq01 : (Function.update Y.center 2 (Y.projCenterCompl (by decide) 2) ∘
      (1 : Fin 3).succAbove) 0 = (Function.update Y.center 2 (Y.projCenterCompl (by decide) 2) ∘
      (1 : Fin 3).succAbove) 1 := by simp [hproj]
  exact absurd (hind1.injective heq01) (by decide)

/-- Nonzero scalar multiples of an orthocentric system form an orthocentric system. -/
theorem IsOrthocentricSystem.smul {d m : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0)
    {c : Fin (d + 2) → EuclideanSpace ℝ (Fin m)} (hc : IsOrthocentricSystem c) :
    IsOrthocentricSystem (fun i ↦ α • c i) := by
  obtain ⟨lam, hne, hdist, hsum, hpos⟩ := ((isOrthocentricSystem_tfae hd c).out 1 2).mp hc
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have h21 := ((isOrthocentricSystem_tfae hd (fun i ↦ α • c i)).out 2 1).mp
  refine h21 ⟨fun i ↦ α ^ 2 * lam i, fun i ↦ mul_ne_zero hα2_pos.ne' (hne i), ?_, ?_, ?_⟩
  · intro i j hij
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hdist i j hij, mul_add]
  · simp_rw [mul_inv_rev, ← Finset.sum_mul, hsum, zero_mul]
  · intro i j hij; rw [← mul_add]; exact mul_pos hα2_pos (hpos i j hij)

/-- Small orthocentric systems correspond up to positive scaling to centers in
$\mathrm{MPS}_{\neq}(d + 2, \mathbb{R}^m)$ whenever $2 d + 2 \le m$. -/
theorem exists_isMaximalNonCoinciding_smul_of_isOrthocentricSystem {d m : ℕ} (hd : 1 ≤ d)
    {c : Fin (d + 2) → EuclideanSpace ℝ (Fin m)} (hc : IsOrthocentricSystem c)
    (hm : 2 * d + 2 ≤ m) : ∃ (α : ℝ) (Y : EquidistantSpacing (d + 2) m),
      0 < α ∧ Y.IsMaximalNonCoinciding ∧ ∀ i : Fin (d + 2), Y.center i = α • c i := by
  obtain ⟨lam, _, hdist, _, _⟩ := ((isOrthocentricSystem_tfae hd c).out 1 2).mp hc
  let M : ℝ := 1 + ∑ i : Fin (d + 2), |lam i|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin (d + 2), |lam i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M]; linarith
  have hlam_abs : ∀ i : Fin (d + 2), |lam i| < M := fun i ↦ by
    have := Finset.single_le_sum (f := fun j ↦ |lam j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp only [M]; linarith
  let α : ℝ := 1 / (2 * Real.sqrt M); have hα_pos : 0 < α := by positivity
  have hα_sq : α ^ 2 = 1 / (4 * M) := by
    dsimp only [α]; rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]; ring
  have hrad_arg : ∀ i : Fin (d + 2),
      1 / 4 < 1 / 2 - α ^ 2 * lam i ∧ 1 / 2 - α ^ 2 * lam i < 3 / 4 := fun i ↦ by
    obtain ⟨h1, h2⟩ := abs_lt.mp (hlam_abs i); rw [hα_sq]
    have hlt1 : 1 / (4 * M) * lam i < 1 / 4 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hlt2 : -1 / 4 < 1 / (4 * M) * lam i := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact ⟨by linarith, by linarith⟩
  let r : Fin (d + 2) → ℝ := fun i ↦ Real.sqrt (1 / 2 - α ^ 2 * lam i)
  have hr_pos : ∀ i, 0 < r i := fun i ↦ Real.sqrt_pos.mpr (by linarith [(hrad_arg i).1])
  have hr_sq : ∀ i, r i ^ 2 = 1 / 2 - α ^ 2 * lam i := fun i ↦
    Real.sq_sqrt (by linarith [(hrad_arg i).1])
  have hr_mem : ∀ i, r i ∈ Set.Icc 0 1 := fun i ↦
    ⟨(hr_pos i).le, Real.sqrt_le_one.mpr (by linarith [(hrad_arg i).2])⟩
  let c' : Fin (d + 2) → EuclideanSpace ℝ (Fin m) := fun i ↦ α • c i
  have hc'_ortho : IsOrthocentricSystem c' := hc.smul hd hα_pos.ne'
  have hc'_dist : ∀ i j : Fin (d + 2), i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r i ^ 2 - r j ^ 2 := by
    intro i j hij; dsimp only [c']
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hdist i j hij, hr_sq i, hr_sq j]
    ring
  have hfin_c' := finrank_vectorSpan_of_isOrthocentricSystem hc'_ortho
  let dims : Fin (d + 2) → ℕ := fun i ↦ if i = 0 then m - (2 * d + 1) else 1
  have hdims_pos : ∀ i, 0 < dims i := fun i ↦ by dsimp only [dims]; split_ifs <;> omega
  have hdims0 : ∀ i, dims i = 0 ↔ r i = 0 := fun i ↦
    ⟨fun h ↦ absurd h (hdims_pos i).ne', fun h ↦ absurd h (hr_pos i).ne'⟩
  have hdims_sum : ∑ i : Fin (d + 2), dims i = m - d := by
    rw [Fin.sum_univ_succ]; have htail : (∑ j : Fin (d + 1), dims j.succ) = d + 1 := by simp [dims]
    rw [htail]; change (m - (2 * d + 1)) + (d + 1) = m - d; omega
  obtain ⟨V, hVdim, hdim_iff, hVortho, hVcenters⟩ :=
    exists_subspaces_with_finrank_of_sum_le r (fun i ↦ (hr_pos i).le) c' dims hdims0
      (by rw [hfin_c', hdims_sum]; omega)
  let Y := constructSpacing (by omega) r hr_mem c' V hc'_dist hdim_iff hVortho hVcenters
  have hYc : Y.center = c' := funext (constructSpacing_center _ _ _ _ _ _ _ _ _)
  have hYfull : ∀ i : Fin (d + 2), Y.classes i = Metric.sphere (Y.center i) (Y.radius i) ∩
      (Y.classAffineSpan i : Set (EuclideanSpace ℝ (Fin m))) := fun i ↦ by simp [Y]
  have hYdim : Module.finrank ℝ Y.centersDirection +
      ∑ i, Module.finrank ℝ (Y.classDirection i) = m := by
    have hcdir : Y.centersDirection = vectorSpan ℝ (Set.range c') := by
      rw [EquidistantSpacing.centersDirection_eq_vectorSpan, hYc]
    have hcls : ∑ i, Module.finrank ℝ (Y.classDirection i) = ∑ i, dims i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [constructSpacing_classDirection, hVdim i]
    rw [hcdir, hfin_c', hcls, hdims_sum]; omega
  exact ⟨α, Y, hα_pos, EquidistantSpacing.isMaximalNonCoinciding_of_orthocentric_full_succ hd Y
    (hYc ▸ hc'_ortho) hYfull hYdim, fun i ↦ congrFun hYc i⟩

end Papers.arxiv_2602_18440
