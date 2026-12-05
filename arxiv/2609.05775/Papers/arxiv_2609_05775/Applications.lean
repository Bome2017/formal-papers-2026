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
public import Papers.arxiv_2609_05775.Dehomogenization
public import Papers.arxiv_2609_05775.JointSupportingSubspace
public import Papers.arxiv_2609_05775.Preorders
public import Papers.arxiv_2609_05775.Separation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Applications to Faces of Differences, Minkowski Sums, and Intersections

This module formalizes the applications of order-theoretic convexity to faces of Minkowski
differences and sums of convex sets, and to faces of intersections of convex sets (resolving Open
Problem 5.10 of Weis), following Sections 6.1 and 6.2 of Matthew S. Scott's *Convexity from
order: a theory of faces and generalized separation* (`arXiv:2609.05775`). All results are proved
under standard Lean axioms.

## Main declarations

- **Faces of differences and Minkowski sums**: `minSet_subset`, `maxSet_subset`,
  `maxSet_eq_minSet_neg`, `maxSet_neg`, `minSet_neg`, `convex_minSet`, `convex_maxSet`,
  `isExtreme_minSet`, `isExtreme_maxSet`, `minSet_sub_eq`, `minSet_add_eq`,
  `eq_minSet_hull_sub_of_isExtreme`, `decomposition_of_faces_of_the_difference_of_minSet`,
  `decomposition_of_faces_of_the_difference_of_convex_sets`,
  `decomposition_of_faces_of_the_sum_of_minSet`,
  `decomposition_of_faces_of_the_sum_of_convex_sets`.
- **Faces of intersections**: `minimizers_for_intersection_of_preorders`,
  `difference_cone_with_intersection_of_containing_convex_sets`,
  `face_of_intersections_is_the_intersection_of_faces`.
- **Non-vacuity witnesses on `Fin 2 → ℝ`**: `diffBottomEdge`, `sumBottomEdge`,
  `applications_difference_sum_witness`, `rectLeft`, `rectRight`, `sharedBottomEdge`, and
  `applications_intersection_witness`, demonstrating nontrivial difference/sum decompositions and
  a proper intersection face `A` satisfying strict inclusions `A ⊂ F_C(A)` and `A ⊂ F_D(A)` with
  `A = F_C(A) ∩ F_D(A)`.

## Source correspondence

- `\label{loc:body.applications.faces_of_differences}`:
  - `\label{loc:decomposition_of_faces_of_the_difference_of_convex_sets.statement}`:
    `decomposition_of_faces_of_the_difference_of_minSet`,
    `decomposition_of_faces_of_the_difference_of_convex_sets`,
    `decomposition_of_faces_of_the_sum_of_minSet`,
    `decomposition_of_faces_of_the_sum_of_convex_sets`.
- `\label{loc:body.applications.faces_of_intersections}`:
  - `\label{loc:minimizers_for_intersection_of_preorders.statement}`:
    `minimizers_for_intersection_of_preorders`.
  - `\label{loc:difference_cone_with_intersection_of_containing_convex_sets.statement}`:
    `difference_cone_with_intersection_of_containing_convex_sets`.
  - `\label{loc:face_of_intersections_is_the_intersection_of_faces.statement}`:
    `face_of_intersections_is_the_intersection_of_faces`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05775

open scoped Pointwise

universe u

section FacesOfDifferencesAndSums

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- Every element of `minSet P S` belongs to `S`. -/
theorem minSet_subset (P : PointedCone ℝ X) (S : Set X) : minSet P S ⊆ S :=
  fun _ hx => hx.1

/-- Every element of `maxSet P S` belongs to `S`. -/
theorem maxSet_subset (P : PointedCone ℝ X) (S : Set X) : maxSet P S ⊆ S :=
  fun _ hx => hx.1

/-- Strong maxima under `P` coincide with strong minima under `-P`. -/
theorem maxSet_eq_minSet_neg (P : PointedCone ℝ X) (S : Set X) :
    maxSet P S = minSet (-P) S := by
  ext x
  simp only [mem_maxSet, mem_minSet, Submodule.mem_neg, neg_sub]

/-- Strong maxima of `-S` under `P` equal `-(minSet P S)`. -/
theorem maxSet_neg (P : PointedCone ℝ X) (S : Set X) :
    maxSet P (-S) = -(minSet P S) := by
  ext x
  simp only [Set.mem_neg, mem_maxSet, mem_minSet]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun s' hs' => ?_⟩
    have h := hmax (-s') (by simpa using hs')
    have heq : s' - (-x) = x - (-s') := by abel
    rwa [heq]
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun w hw => ?_⟩
    have h := hmin (-w) hw
    have heq : x - w = (-w) - (-x) := by abel
    rwa [heq]

/-- Strong minima of `-S` under `P` equal `-(maxSet P S)`. -/
theorem minSet_neg (P : PointedCone ℝ X) (S : Set X) :
    minSet P (-S) = -(maxSet P S) := by
  have h := congrArg Neg.neg (maxSet_neg P (-S))
  simpa [neg_neg] using h.symm

/-- The strong minimum set `minSet P C` of a convex set `C` is convex. -/
theorem convex_minSet {C : Set X} (hC : Convex ℝ C) (P : PointedCone ℝ X) :
    Convex ℝ (minSet P C) := by
  rw [convex_iff_add_mem]
  rintro x ⟨hxC, hxmin⟩ y ⟨hyC, hymin⟩ a b ha hb hab
  refine ⟨hC hxC hyC ha hb hab, fun s' hs' => ?_⟩
  have heq : s' - (a • x + b • y) = a • (s' - x) + b • (s' - y) := by
    rw [smul_sub, smul_sub]
    have hs1 : s' = (a + b) • s' := by rw [hab, one_smul]
    conv_lhs => rw [hs1, add_smul]
    abel
  rw [heq]
  exact P.add_mem (P.smul_mem ha (hxmin s' hs')) (P.smul_mem hb (hymin s' hs'))

/-- The strong maximum set `maxSet P D` of a convex set `D` is convex. -/
theorem convex_maxSet {D : Set X} (hD : Convex ℝ D) (P : PointedCone ℝ X) :
    Convex ℝ (maxSet P D) := by
  rw [maxSet_eq_minSet_neg]
  exact convex_minSet hD (-P)

/-- The strong minimum set `minSet P C` of a convex set `C` is a face of `C`. -/
theorem isExtreme_minSet {C : Set X} (hC : Convex ℝ C) (P : PointedCone ℝ X) :
    IsExtreme ℝ C (minSet P C) :=
  (isExtreme_iff_empty_or_exists_minSet hC (convex_minSet hC P) (minSet_subset P C)).2
    (Or.inr ⟨P, rfl⟩)

/-- The strong maximum set `maxSet P D` of a convex set `D` is a face of `D`. -/
theorem isExtreme_maxSet {D : Set X} (hD : Convex ℝ D) (P : PointedCone ℝ X) :
    IsExtreme ℝ D (maxSet P D) := by
  rw [maxSet_eq_minSet_neg]
  exact isExtreme_minSet hD (-P)

/-- Strong minima of a Minkowski difference decompose as `minSet P C - maxSet P D`. -/
theorem minSet_sub_eq (P : PointedCone ℝ X) (C D : Set X) :
    minSet P (C - D) = minSet P C - maxSet P D := by
  ext x
  rw [mem_minSet, Set.mem_sub]
  constructor
  · rintro ⟨⟨c, hc, d, hd, rfl⟩, hmin⟩
    refine ⟨c, ⟨hc, fun c' hc' => ?_⟩, d, ⟨hd, fun d' hd' => ?_⟩, rfl⟩
    · have h := hmin (c' - d) ⟨c', hc', d, hd, rfl⟩
      have heq : c' - c = (c' - d) - (c - d) := by abel
      rwa [heq]
    · have h := hmin (c - d') ⟨c, hc, d', hd', rfl⟩
      have heq : d - d' = (c - d') - (c - d) := by abel
      rwa [heq]
  · rintro ⟨c, ⟨hc, hminC⟩, d, ⟨hd, hmaxD⟩, rfl⟩
    refine ⟨⟨c, hc, d, hd, rfl⟩, ?_⟩
    rintro y ⟨c', hc', d', hd', rfl⟩
    have heq : (c' - d') - (c - d) = (c' - c) + (d - d') := by abel
    rw [heq]
    exact P.add_mem (hminC c' hc') (hmaxD d' hd')

omit [Module ℝ X] in
private lemma set_sub_neg_eq_add (C D : Set X) : C - (-D) = C + D := by
  ext x
  simp only [Set.mem_sub, Set.mem_neg, Set.mem_add]
  constructor
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨c, hc, -d, hd, (sub_eq_add_neg c d).symm⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨c, hc, -d, by simpa using hd, sub_neg_eq_add c d⟩

/-- Strong minima of a Minkowski sum decompose as `minSet P C + minSet P D`. -/
theorem minSet_add_eq (P : PointedCone ℝ X) (C D : Set X) :
    minSet P (C + D) = minSet P C + minSet P D := by
  rw [← set_sub_neg_eq_add C D, minSet_sub_eq, maxSet_neg, set_sub_neg_eq_add]

/-- Every nonempty convex face `F` of a convex set `S` is realized as the strong minimum set
of `S` under the canonical preorder cone `PointedCone.hull ℝ (S - F)`. -/
theorem eq_minSet_hull_sub_of_isExtreme
    {S F : Set X} (hS : Convex ℝ S) (hF : Convex ℝ F) (hFne : F.Nonempty)
    (hFext : IsExtreme ℝ S F) :
    F = minSet (PointedCone.hull ℝ (S - F)) S := by
  have hSFne : (S ∩ F).Nonempty := by
    rwa [Set.inter_eq_right.mpr hFext.subset]
  rw [← generatedFaceSet_eq_minSet_hull_sub_of_nonempty hS hF hSFne,
    generatedFaceSet_eq_self hF hFext]

/-- Given convex sets `C, D ⊆ X` and a preorder cone `P` realizing `F = minSet P (C - D)`,
`minSet P C` and `maxSet P D` are convex faces of `C` and `D` whose difference is `F`. -/
theorem decomposition_of_faces_of_the_difference_of_minSet
    {C D F : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (P : PointedCone ℝ X) (hFmin : F = minSet P (C - D)) :
    Convex ℝ (minSet P C) ∧
      IsExtreme ℝ C (minSet P C) ∧
      Convex ℝ (maxSet P D) ∧
      IsExtreme ℝ D (maxSet P D) ∧
      F = minSet P C - maxSet P D :=
  ⟨convex_minSet hC P, isExtreme_minSet hC P, convex_maxSet hD P, isExtreme_maxSet hD P,
    hFmin.trans (minSet_sub_eq P C D)⟩

/-- Decomposition of faces of the difference of convex sets: for convex `C, D ⊆ X` and any
nonempty convex face `F` of `C - D`, every preorder `P` with `F = minSet P (C - D)` decomposes `F`
as `minSet P C - maxSet P D` into convex faces of `C` and `D`, and the canonical cone
`PointedCone.hull ℝ ((C - D) - F)` always achieves `F = minSet P (C - D)`. -/
theorem decomposition_of_faces_of_the_difference_of_convex_sets
    {C D F : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hF : Convex ℝ F) (hFne : F.Nonempty) (hFext : IsExtreme ℝ (C - D) F) :
    (∀ P : PointedCone ℝ X, F = minSet P (C - D) →
      Convex ℝ (minSet P C) ∧
        IsExtreme ℝ C (minSet P C) ∧
        Convex ℝ (maxSet P D) ∧
        IsExtreme ℝ D (maxSet P D) ∧
        F = minSet P C - maxSet P D) ∧
      let P := PointedCone.hull ℝ ((C - D) - F)
      F = minSet P (C - D) ∧
        Convex ℝ (minSet P C) ∧
        IsExtreme ℝ C (minSet P C) ∧
        Convex ℝ (maxSet P D) ∧
        IsExtreme ℝ D (maxSet P D) ∧
        F = minSet P C - maxSet P D := by
  have hpartA : ∀ P : PointedCone ℝ X, F = minSet P (C - D) →
      Convex ℝ (minSet P C) ∧
        IsExtreme ℝ C (minSet P C) ∧
        Convex ℝ (maxSet P D) ∧
        IsExtreme ℝ D (maxSet P D) ∧
        F = minSet P C - maxSet P D :=
    fun P hFmin => decomposition_of_faces_of_the_difference_of_minSet hC hD P hFmin
  have hFmin : F = minSet (PointedCone.hull ℝ ((C - D) - F)) (C - D) :=
    eq_minSet_hull_sub_of_isExtreme (hC.sub hD) hF hFne hFext
  exact ⟨hpartA, hFmin, hpartA _ hFmin⟩

/-- Given convex sets `C, D ⊆ X` and a preorder cone `P` realizing `F = minSet P (C + D)`,
`minSet P C` and `minSet P D` are convex faces of `C` and `D` whose Minkowski sum is `F`. -/
theorem decomposition_of_faces_of_the_sum_of_minSet
    {C D F : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (P : PointedCone ℝ X) (hFmin : F = minSet P (C + D)) :
    Convex ℝ (minSet P C) ∧
      IsExtreme ℝ C (minSet P C) ∧
      Convex ℝ (minSet P D) ∧
      IsExtreme ℝ D (minSet P D) ∧
      F = minSet P C + minSet P D :=
  ⟨convex_minSet hC P, isExtreme_minSet hC P, convex_minSet hD P, isExtreme_minSet hD P,
    hFmin.trans (minSet_add_eq P C D)⟩

/-- Minkowski sum counterpart to `decomposition_of_faces_of_the_difference_of_convex_sets`: for
convex `C, D ⊆ X` and any nonempty convex face `F` of `C + D`, every preorder `P` with
`F = minSet P (C + D)` decomposes `F` as `minSet P C + minSet P D` into convex faces of `C` and
`D`, and `PointedCone.hull ℝ ((C + D) - F)` always realizes `F = minSet P (C + D)`. -/
theorem decomposition_of_faces_of_the_sum_of_convex_sets
    {C D F : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hF : Convex ℝ F) (hFne : F.Nonempty) (hFext : IsExtreme ℝ (C + D) F) :
    (∀ P : PointedCone ℝ X, F = minSet P (C + D) →
      Convex ℝ (minSet P C) ∧
        IsExtreme ℝ C (minSet P C) ∧
        Convex ℝ (minSet P D) ∧
        IsExtreme ℝ D (minSet P D) ∧
        F = minSet P C + minSet P D) ∧
      let P := PointedCone.hull ℝ ((C + D) - F)
      F = minSet P (C + D) ∧
        Convex ℝ (minSet P C) ∧
        IsExtreme ℝ C (minSet P C) ∧
        Convex ℝ (minSet P D) ∧
        IsExtreme ℝ D (minSet P D) ∧
        F = minSet P C + minSet P D := by
  have hpartA : ∀ P : PointedCone ℝ X, F = minSet P (C + D) →
      Convex ℝ (minSet P C) ∧
        IsExtreme ℝ C (minSet P C) ∧
        Convex ℝ (minSet P D) ∧
        IsExtreme ℝ D (minSet P D) ∧
        F = minSet P C + minSet P D :=
    fun P hFmin => decomposition_of_faces_of_the_sum_of_minSet hC hD P hFmin
  have hFmin : F = minSet (PointedCone.hull ℝ ((C + D) - F)) (C + D) :=
    eq_minSet_hull_sub_of_isExtreme (hC.add hD) hF hFne hFext
  exact ⟨hpartA, hFmin, hpartA _ hFmin⟩

end FacesOfDifferencesAndSums

section FacesOfIntersections

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The intersection of the strong minimum sets of `S` under preorders `K` and `G` equals the
strong minimum set of `S` under the intersection preorder `K ⊓ G`. -/
theorem minimizers_for_intersection_of_preorders
    (K G : PointedCone ℝ X) (S : Set X) :
    minSet K S ∩ minSet G S = minSet (K ⊓ G) S := by
  ext x
  simp only [Set.mem_inter_iff, mem_minSet, Submodule.mem_inf]
  exact ⟨fun ⟨⟨hx, hK⟩, ⟨_, hG⟩⟩ => ⟨hx, fun s' hs' => ⟨hK s' hs', hG s' hs'⟩⟩,
    fun ⟨hx, hKG⟩ => ⟨⟨hx, fun s' hs' => (hKG s' hs').1⟩,
      ⟨hx, fun s' hs' => (hKG s' hs').2⟩⟩⟩

/-- When a convex set `F` is contained in `C ∩ D` for convex sets `C, D ⊆ X`, the difference cone
`PointedCone.hull ℝ ((C ∩ D) - F)` equals the infimum of `PointedCone.hull ℝ (C - F)` and
`PointedCone.hull ℝ (D - F)`. -/
theorem difference_cone_with_intersection_of_containing_convex_sets
    {C D F : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hF : Convex ℝ F)
    (hFsub : F ⊆ C ∩ D) :
    PointedCone.hull ℝ ((C ∩ D) - F) =
      PointedCone.hull ℝ (C - F) ⊓ PointedCone.hull ℝ (D - F) := by
  apply le_antisymm
  · refine le_inf (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · exact Set.sub_subset_sub_right Set.inter_subset_left
    · exact Set.sub_subset_sub_right Set.inter_subset_right
  · intro x hx
    rw [Submodule.mem_inf, mem_pointedCone_hull_of_convex (hC.sub hF),
      mem_pointedCone_hull_of_convex (hD.sub hF)] at hx
    rcases hx with ⟨rfl | ⟨r₁, hr₁, _, ⟨c, hc, f₁, hf₁, rfl⟩, rfl⟩, hxD⟩
    · exact (PointedCone.hull ℝ ((C ∩ D) - F)).zero_mem
    · rcases hxD with h0 | ⟨r₂, hr₂, _, ⟨d, hd, f₂, hf₂, rfl⟩, hxeq⟩
      · rw [h0]
        exact (PointedCone.hull ℝ ((C ∩ D) - F)).zero_mem
      · let lam₁ : ℝ := r₁⁻¹
        let lam₂ : ℝ := r₂⁻¹
        let mu : ℝ := min lam₁ lam₂
        have hlam₁ : 0 < lam₁ := inv_pos.mpr hr₁
        have hlam₂ : 0 < lam₂ := inv_pos.mpr hr₂
        have hmu : 0 < mu := lt_min hlam₁ hlam₂
        let t₁ : ℝ := mu * r₁
        let t₂ : ℝ := mu * r₂
        have ht₁_pos : 0 < t₁ := mul_pos hmu hr₁
        have ht₂_pos : 0 < t₂ := mul_pos hmu hr₂
        have ht₁_le : t₁ ≤ 1 := by
          dsimp [t₁, mu, lam₁]
          calc
            min r₁⁻¹ r₂⁻¹ * r₁ ≤ r₁⁻¹ * r₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hr₁.le
            _ = 1 := inv_mul_cancel₀ hr₁.ne'
        have ht₂_le : t₂ ≤ 1 := by
          dsimp [t₂, mu, lam₂]
          calc
            min r₁⁻¹ r₂⁻¹ * r₂ ≤ r₂⁻¹ * r₂ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hr₂.le
            _ = 1 := inv_mul_cancel₀ hr₂.ne'
        let c' : X := t₁ • c + (1 - t₁) • f₁
        let d' : X := t₂ • d + (1 - t₂) • f₂
        have hc' : c' ∈ C :=
          hC hc (hFsub hf₁).1 ht₁_pos.le (sub_nonneg.mpr ht₁_le) (add_sub_cancel t₁ 1)
        have hd' : d' ∈ D :=
          hD hd (hFsub hf₂).2 ht₂_pos.le (sub_nonneg.mpr ht₂_le) (add_sub_cancel t₂ 1)
        let w : X := mu • (r₁ • (c - f₁))
        have hwc : w = c' - f₁ := by
          dsimp [w, c', t₁]
          rw [smul_smul, smul_sub, sub_smul, one_smul]
          abel
        have hwd : w = d' - f₂ := by
          dsimp [w, d', t₂]
          rw [hxeq, smul_smul, smul_sub, sub_smul, one_smul]
          abel
        let f : X := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
        have hfF : f ∈ F := hF hf₁ hf₂ (by norm_num) (by norm_num) (by norm_num)
        let m : X := f + (1 / 2 : ℝ) • w
        have hmC : m ∈ C := by
          have hm_eq : m = (1 / 2 : ℝ) • c' + (1 / 2 : ℝ) • f₂ := by
            dsimp [m, f]
            rw [hwc, smul_sub]
            abel
          rw [hm_eq]
          exact hC hc' (hFsub hf₂).1 (by norm_num) (by norm_num) (by norm_num)
        have hmD : m ∈ D := by
          have hm_eq : m = (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • d' := by
            dsimp [m, f]
            rw [hwd, smul_sub]
            abel
          rw [hm_eq]
          exact hD (hFsub hf₁).2 hd' (by norm_num) (by norm_num) (by norm_num)
        have hw_mem : (1 / 2 : ℝ) • w ∈ (C ∩ D) - F :=
          ⟨m, ⟨hmC, hmD⟩, f, hfF, by dsimp [m]; abel⟩
        have hx_eq : r₁ • (c - f₁) = (2 * mu⁻¹) • ((1 / 2 : ℝ) • w) := by
          dsimp [w]
          rw [smul_smul, smul_smul]
          have hcoef : 2 * mu⁻¹ * (1 / 2) * mu = 1 := by
            have hmu_ne : mu ≠ 0 := hmu.ne'
            calc
              2 * mu⁻¹ * (1 / 2) * mu = (2 * (1 / 2)) * (mu⁻¹ * mu) := by ring
              _ = 1 * 1 := by rw [mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
                inv_mul_cancel₀ hmu_ne]
              _ = 1 := mul_one 1
          rw [hcoef, one_smul]
        rw [hx_eq]
        exact smul_mem_pointedCone_hull (mul_nonneg (by norm_num) (inv_pos.mpr hmu).le) hw_mem

private lemma minSet_hull_sub_inter_right
    {C D A : Set X} (hAsub : A ⊆ C ∩ D) (hAne : A.Nonempty) :
    minSet (PointedCone.hull ℝ (C - A)) C ∩ D =
      minSet (PointedCone.hull ℝ (C - A)) (C ∩ D) := by
  ext x
  simp only [Set.mem_inter_iff, mem_minSet]
  constructor
  · rintro ⟨⟨hxC, hxCmin⟩, hxD⟩
    exact ⟨⟨hxC, hxD⟩, fun y hy => hxCmin y hy.1⟩
  · rintro ⟨⟨hxC, hxD⟩, hxCDmin⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have ha₀x : a₀ - x ∈ PointedCone.hull ℝ (C - A) := hxCDmin a₀ (hAsub ha₀)
    refine ⟨⟨hxC, fun c hc => ?_⟩, hxD⟩
    have hca₀ : c - a₀ ∈ PointedCone.hull ℝ (C - A) :=
      PointedCone.subset_hull ⟨c, hc, a₀, ha₀, rfl⟩
    have hsum : c - x = (c - a₀) + (a₀ - x) := by abel
    rw [hsum]
    exact (PointedCone.hull ℝ (C - A)).add_mem hca₀ ha₀x

/-- Any face `A` of the intersection `C ∩ D` of two convex sets `C, D ⊆ X` equals the
intersection `generatedFaceSet C A ∩ generatedFaceSet D A` of the faces it generates in `C` and
`D` separately (resolving Open Problem 5.10 of Weis). -/
theorem face_of_intersections_is_the_intersection_of_faces
    {C D A : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) (hA : Convex ℝ A)
    (hACD : IsExtreme ℝ (C ∩ D) A) :
    A = generatedFaceSet C A ∩ generatedFaceSet D A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [generatedFaceSet_eq_empty_of_disjoint C ∅ (Set.inter_empty C),
      generatedFaceSet_eq_empty_of_disjoint D ∅ (Set.inter_empty D), Set.inter_empty]
  · have hAsub : A ⊆ C ∩ D := hACD.subset
    have hCA : (C ∩ A).Nonempty := by
      rwa [Set.inter_eq_right.mpr (hAsub.trans Set.inter_subset_left)]
    have hDA : (D ∩ A).Nonempty := by
      rwa [Set.inter_eq_right.mpr (hAsub.trans Set.inter_subset_right)]
    have hCDA : ((C ∩ D) ∩ A).Nonempty := by
      rwa [Set.inter_eq_right.mpr hAsub]
    have hFC : generatedFaceSet C A = minSet (PointedCone.hull ℝ (C - A)) C :=
      generatedFaceSet_eq_minSet_hull_sub_of_nonempty hC hA hCA
    have hFD : generatedFaceSet D A = minSet (PointedCone.hull ℝ (D - A)) D :=
      generatedFaceSet_eq_minSet_hull_sub_of_nonempty hD hA hDA
    have hsplit :
        minSet (PointedCone.hull ℝ (C - A)) C ∩ minSet (PointedCone.hull ℝ (D - A)) D =
          (minSet (PointedCone.hull ℝ (C - A)) C ∩ D) ∩
            (minSet (PointedCone.hull ℝ (D - A)) D ∩ C) := by
      ext x
      simp only [Set.mem_inter_iff, mem_minSet]
      tauto
    have hAsub' : A ⊆ D ∩ C := by rwa [Set.inter_comm]
    calc
      A = generatedFaceSet (C ∩ D) A := (generatedFaceSet_eq_self hA hACD).symm
      _ = minSet (PointedCone.hull ℝ ((C ∩ D) - A)) (C ∩ D) :=
        generatedFaceSet_eq_minSet_hull_sub_of_nonempty (hC.inter hD) hA hCDA
      _ = minSet (PointedCone.hull ℝ (C - A) ⊓ PointedCone.hull ℝ (D - A)) (C ∩ D) := by
        rw [difference_cone_with_intersection_of_containing_convex_sets hC hD hA hAsub]
      _ = minSet (PointedCone.hull ℝ (C - A)) (C ∩ D) ∩
            minSet (PointedCone.hull ℝ (D - A)) (C ∩ D) :=
        (minimizers_for_intersection_of_preorders _ _ _).symm
      _ = (minSet (PointedCone.hull ℝ (C - A)) C ∩ D) ∩
            (minSet (PointedCone.hull ℝ (D - A)) D ∩ C) := by
        rw [minSet_hull_sub_inter_right hAsub hAne, Set.inter_comm C D,
          minSet_hull_sub_inter_right hAsub' hAne]
      _ = minSet (PointedCone.hull ℝ (C - A)) C ∩ minSet (PointedCone.hull ℝ (D - A)) D :=
        hsplit.symm
      _ = generatedFaceSet C A ∩ generatedFaceSet D A := by rw [← hFC, ← hFD]

end FacesOfIntersections

section NonVacuityWitness

/-- Bottom edge `(unitTriangle - shiftedLowerTriangle) ∩ xAxisLine` of the Minkowski difference
`unitTriangle - shiftedLowerTriangle` in `ℝ²`. -/
def diffBottomEdge : Set (Fin 2 → ℝ) :=
  (unitTriangle - shiftedLowerTriangle) ∩ (xAxisLine : Set (Fin 2 → ℝ))

/-- Bottom edge `(unitTriangle + unitTriangle) ∩ xAxisLine` of the Minkowski sum
`unitTriangle + unitTriangle` in `ℝ²`. -/
def sumBottomEdge : Set (Fin 2 → ℝ) :=
  (unitTriangle + unitTriangle) ∩ (xAxisLine : Set (Fin 2 → ℝ))

/-- Left rectangle `[0, 2] × [0, 1]` in `ℝ²`. -/
def rectLeft : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Right rectangle `[1, 3] × [0, 2]` in `ℝ²`. -/
def rectRight : Set (Fin 2 → ℝ) :=
  {x | 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2}

/-- Shared bottom edge `[1, 2] × {0}` of `rectLeft ∩ rectRight` in `ℝ²`. -/
def sharedBottomEdge : Set (Fin 2 → ℝ) :=
  (rectLeft ∩ rectRight) ∩ (xAxisLine : Set (Fin 2 → ℝ))

private lemma mem_rectLeft_iff (x : Fin 2 → ℝ) :
    x ∈ rectLeft ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl

private lemma mem_rectRight_iff (x : Fin 2 → ℝ) :
    x ∈ rectRight ↔ 1 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := Iff.rfl

private lemma mem_sharedBottomEdge_iff (x : Fin 2 → ℝ) :
    x ∈ sharedBottomEdge ↔ 1 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 1 = 0 := by
  change (x ∈ rectLeft ∧ x ∈ rectRight) ∧ x ∈ (xAxisLine : Set (Fin 2 → ℝ)) ↔
    1 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 1 = 0
  rw [mem_rectLeft_iff, mem_rectRight_iff, mem_xAxisLine_iff]
  constructor
  · rintro ⟨⟨⟨_, hx2, _, _⟩, ⟨hx1, _, _, _⟩⟩, hx0⟩
    exact ⟨hx1, hx2, hx0⟩
  · rintro ⟨hx1, hx2, hx0⟩
    exact ⟨⟨⟨by linarith, hx2, by linarith, by linarith⟩,
      ⟨hx1, by linarith, by linarith, by linarith⟩⟩, hx0⟩

/-- `diffBottomEdge` is convex. -/
theorem diffBottomEdge_convex : Convex ℝ diffBottomEdge :=
  (unitTriangle_convex.sub shiftedLowerTriangle_convex).inter xAxisLine.convex

/-- `sumBottomEdge` is convex. -/
theorem sumBottomEdge_convex : Convex ℝ sumBottomEdge :=
  (unitTriangle_convex.add unitTriangle_convex).inter xAxisLine.convex

/-- `rectLeft` is convex. -/
theorem rectLeft_convex : Convex ℝ rectLeft := by
  rw [convex_iff_add_mem]
  rintro x ⟨hx0, hx02, hx1, hx11⟩ y ⟨hy0, hy02, hy1, hy11⟩ a b ha hb hab
  simp only [rectLeft, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `rectRight` is convex. -/
theorem rectRight_convex : Convex ℝ rectRight := by
  rw [convex_iff_add_mem]
  rintro x ⟨hx0, hx03, hx1, hx12⟩ y ⟨hy0, hy03, hy1, hy12⟩ a b ha hb hab
  simp only [rectRight, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `sharedBottomEdge` is convex. -/
theorem sharedBottomEdge_convex : Convex ℝ sharedBottomEdge :=
  (rectLeft_convex.inter rectRight_convex).inter xAxisLine.convex

private lemma mem_hull_of_upper_halfplane {P : PointedCone ℝ (Fin 2 → ℝ)}
    (h_e1 : Pi.single (1 : Fin 2) (1 : ℝ) ∈ P)
    (h_pos0 : (2 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ) ∈ P)
    (h_neg0 : (-2 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ) ∈ P)
    {x : Fin 2 → ℝ} (hx1 : 0 ≤ x 1) : x ∈ P := by
  let e0 : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let e1 : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  rcases le_total 0 (x 0) with hx0 | hx0
  · have hdecomp : x = (x 0 / 2) • ((2 : ℝ) • e0) + x 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1, smul_eq_mul]
    rw [hdecomp]
    exact P.add_mem (P.smul_mem (div_nonneg hx0 (by norm_num)) h_pos0)
      (P.smul_mem hx1 h_e1)
  · have hdecomp : x = ((-x 0) / 2) • ((-2 : ℝ) • e0) + x 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1, smul_eq_mul]
    rw [hdecomp]
    exact P.add_mem (P.smul_mem (div_nonneg (neg_nonneg.mpr hx0) (by norm_num)) h_neg0)
      (P.smul_mem hx1 h_e1)

/-- Non-vacuity witness on `Fin 2 → ℝ` for difference and Minkowski sum face decompositions:
exhibits 1-dimensional proper edge faces `diffBottomEdge ⊂ unitTriangle - shiftedLowerTriangle` and
`sumBottomEdge ⊂ unitTriangle + unitTriangle`, decomposing via canonical preorder cones into
1-dimensional faces `bottomEdge` and `shiftedLowerTriangle ∩ xAxisLine`. -/
theorem applications_difference_sum_witness :
    let Pdiff := PointedCone.hull ℝ ((unitTriangle - shiftedLowerTriangle) - diffBottomEdge)
    let Psum := PointedCone.hull ℝ ((unitTriangle + unitTriangle) - sumBottomEdge)
    (∅ ⊂ diffBottomEdge) ∧
      (diffBottomEdge ⊂ unitTriangle - shiftedLowerTriangle) ∧
      IsExtreme ℝ (unitTriangle - shiftedLowerTriangle) diffBottomEdge ∧
      diffBottomEdge = minSet Pdiff unitTriangle - maxSet Pdiff shiftedLowerTriangle ∧
      minSet Pdiff unitTriangle = bottomEdge ∧
      maxSet Pdiff shiftedLowerTriangle = shiftedLowerTriangle ∩ (xAxisLine : Set (Fin 2 → ℝ)) ∧
      IsExtreme ℝ unitTriangle (minSet Pdiff unitTriangle) ∧
      IsExtreme ℝ shiftedLowerTriangle (maxSet Pdiff shiftedLowerTriangle) ∧
      (∅ ⊂ sumBottomEdge) ∧
      (sumBottomEdge ⊂ unitTriangle + unitTriangle) ∧
      IsExtreme ℝ (unitTriangle + unitTriangle) sumBottomEdge ∧
      sumBottomEdge = minSet Psum unitTriangle + minSet Psum unitTriangle ∧
      minSet Psum unitTriangle = bottomEdge ∧
      IsExtreme ℝ unitTriangle (minSet Psum unitTriangle) := by
  let Pdiff := PointedCone.hull ℝ ((unitTriangle - shiftedLowerTriangle) - diffBottomEdge)
  let Psum := PointedCone.hull ℝ ((unitTriangle + unitTriangle) - sumBottomEdge)
  let e0 : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let e1 : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  let p00 : Fin 2 → ℝ := 0
  let p10 : Fin 2 → ℝ := e0
  let p01 : Fin 2 → ℝ := e1
  let qHalf : Fin 2 → ℝ := fun i => if i = 0 then 1 / 2 else 0
  let q32 : Fin 2 → ℝ := fun i => if i = 0 then 3 / 2 else 0
  let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2)
  have hp00_C : p00 ∈ unitTriangle := (mem_unitTriangle_iff p00).2 (by norm_num [p00])
  have hp10_C : p10 ∈ unitTriangle := (mem_unitTriangle_iff p10).2 (by simp [p10, e0])
  have hp01_C : p01 ∈ unitTriangle := (mem_unitTriangle_iff p01).2 (by simp [p01, e1])
  have hqHalf_D : qHalf ∈ shiftedLowerTriangle :=
    (mem_shiftedLowerTriangle_iff qHalf).2 (by norm_num [qHalf])
  have hq32_D : q32 ∈ shiftedLowerTriangle :=
    (mem_shiftedLowerTriangle_iff q32).2 (by norm_num [q32])
  have hdiff_m32 : p00 - q32 ∈ diffBottomEdge :=
    ⟨⟨p00, hp00_C, q32, hq32_D, rfl⟩, (mem_xAxisLine_iff _).2 (by simp [p00, q32])⟩
  have hdiff_half : p10 - qHalf ∈ diffBottomEdge :=
    ⟨⟨p10, hp10_C, qHalf, hqHalf_D, rfl⟩, (mem_xAxisLine_iff _).2 (by simp [p10, e0, qHalf])⟩
  have hdiff_top : p01 - qHalf ∈ (unitTriangle - shiftedLowerTriangle) \ diffBottomEdge := by
    refine ⟨⟨p01, hp01_C, qHalf, hqHalf_D, rfl⟩, fun h => ?_⟩
    have h1 : (p01 - qHalf) 1 = 0 := (mem_xAxisLine_iff _).1 h.2
    simp [p01, e1, qHalf] at h1
  have hdiff_ker : IsConvexFaceByKernel (unitTriangle - shiftedLowerTriangle) diffBottomEdge := by
    refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      proj1.toAffineMap, ?_, ?_⟩
    · rintro _ ⟨c, hc, d, hd, rfl⟩
      change 0 ≤ c 1 - d 1
      linarith [(mem_unitTriangle_iff c).1 hc |>.2.1,
        (mem_shiftedLowerTriangle_iff d).1 hd |>.2.1]
    · ext x
      rfl
  have hdiff_ext : IsExtreme ℝ (unitTriangle - shiftedLowerTriangle) diffBottomEdge :=
    (isExtreme_iff_isConvexFaceByKernel (unitTriangle_convex.sub shiftedLowerTriangle_convex)
      diffBottomEdge_convex Set.inter_subset_left).2 hdiff_ker
  have hdiff_dec :=
    (decomposition_of_faces_of_the_difference_of_convex_sets unitTriangle_convex
      shiftedLowerTriangle_convex diffBottomEdge_convex ⟨p10 - qHalf, hdiff_half⟩ hdiff_ext).2
  have hPdiff_upper : ∀ z ∈ Pdiff, 0 ≤ z 1 := by
    intro z hz
    have hconv : Convex ℝ ((unitTriangle - shiftedLowerTriangle) - diffBottomEdge) :=
      (unitTriangle_convex.sub shiftedLowerTriangle_convex).sub diffBottomEdge_convex
    rw [mem_pointedCone_hull_of_convex hconv] at hz
    rcases hz with rfl | ⟨r, hr, _, ⟨_, ⟨c, hc, d, hd, rfl⟩, f, hf, rfl⟩, rfl⟩
    · simp
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hf1 : f 1 = 0 := (mem_xAxisLine_iff f).1 hf.2
      exact mul_nonneg hr.le (by
        linarith [(mem_unitTriangle_iff c).1 hc |>.2.1,
          (mem_shiftedLowerTriangle_iff d).1 hd |>.2.1])
  have h_upper_Pdiff : ∀ {x : Fin 2 → ℝ}, 0 ≤ x 1 → x ∈ Pdiff := by
    have he1_mem : e1 ∈ Pdiff := by
      have heq : e1 = (p01 - qHalf) - (p00 - qHalf) := by
        ext i; fin_cases i <;> simp [e1, p01, p00, qHalf]
      rw [heq]
      exact PointedCone.subset_hull ⟨p01 - qHalf, ⟨p01, hp01_C, qHalf, hqHalf_D, rfl⟩,
        p00 - qHalf, ⟨⟨p00, hp00_C, qHalf, hqHalf_D, rfl⟩,
          (mem_xAxisLine_iff _).2 (by simp [p00, qHalf])⟩, rfl⟩
    have hpos0_mem : (2 : ℝ) • e0 ∈ Pdiff := by
      have heq : (2 : ℝ) • e0 = (p10 - qHalf) - (p00 - q32) := by
        ext i; fin_cases i <;> simp [e0, p10, p00, qHalf, q32]; norm_num
      rw [heq]
      exact PointedCone.subset_hull ⟨p10 - qHalf, hdiff_half.1, p00 - q32, hdiff_m32, rfl⟩
    have hneg0_mem : (-2 : ℝ) • e0 ∈ Pdiff := by
      have heq : (-2 : ℝ) • e0 = (p00 - q32) - (p10 - qHalf) := by
        ext i; fin_cases i <;> simp [e0, p10, p00, qHalf, q32]; norm_num
      rw [heq]
      exact PointedCone.subset_hull ⟨p00 - q32, hdiff_m32.1, p10 - qHalf, hdiff_half, rfl⟩
    exact fun {_} hx1 => mem_hull_of_upper_halfplane he1_mem hpos0_mem hneg0_mem hx1
  have hmin_C : minSet Pdiff unitTriangle = bottomEdge := by
    ext c
    rw [mem_minSet]
    constructor
    · rintro ⟨hc, hmin⟩
      have hc0 := hPdiff_upper (p00 - c) (hmin p00 hp00_C)
      simp only [Pi.sub_apply, p00, Pi.zero_apply, zero_sub, neg_nonneg] at hc0
      exact ⟨hc, (mem_xAxisLine_iff c).2 (le_antisymm hc0 ((mem_unitTriangle_iff c).1 hc).2.1)⟩
    · rintro ⟨hc, hc1⟩
      refine ⟨hc, fun c' hc' => h_upper_Pdiff ?_⟩
      change 0 ≤ c' 1 - c 1
      rw [show c 1 = 0 from (mem_xAxisLine_iff c).1 hc1, sub_zero]
      exact ((mem_unitTriangle_iff c').1 hc').2.1
  have hmax_D :
      maxSet Pdiff shiftedLowerTriangle = shiftedLowerTriangle ∩ (xAxisLine : Set (Fin 2 → ℝ)) := by
    ext d
    rw [mem_maxSet]
    constructor
    · rintro ⟨hd, hmax⟩
      have hd0 := hPdiff_upper (d - qHalf) (hmax qHalf hqHalf_D)
      simp only [Pi.sub_apply, qHalf] at hd0
      have hq1 : (if (1 : Fin 2) = 0 then (1 : ℝ) / 2 else 0) = 0 := by simp
      rw [hq1, sub_zero] at hd0
      exact ⟨hd, (mem_xAxisLine_iff d).2
        (le_antisymm ((mem_shiftedLowerTriangle_iff d).1 hd).2.1 hd0)⟩
    · rintro ⟨hd, hd1⟩
      refine ⟨hd, fun d' hd' => h_upper_Pdiff ?_⟩
      change 0 ≤ d 1 - d' 1
      rw [show d 1 = 0 from (mem_xAxisLine_iff d).1 hd1, zero_sub, neg_nonneg]
      exact ((mem_shiftedLowerTriangle_iff d').1 hd').2.1
  have hsum_0 : p00 + p00 ∈ sumBottomEdge :=
    ⟨⟨p00, hp00_C, p00, hp00_C, rfl⟩, (mem_xAxisLine_iff _).2 (by simp [p00])⟩
  have hsum_2 : p10 + p10 ∈ sumBottomEdge :=
    ⟨⟨p10, hp10_C, p10, hp10_C, rfl⟩, (mem_xAxisLine_iff _).2 (by simp [p10, e0])⟩
  have hsum_top : p01 + p01 ∈ (unitTriangle + unitTriangle) \ sumBottomEdge := by
    refine ⟨⟨p01, hp01_C, p01, hp01_C, rfl⟩, fun h => ?_⟩
    have h1 : (p01 + p01) 1 = 0 := (mem_xAxisLine_iff _).1 h.2
    simp [p01, e1] at h1
  have hsum_ker : IsConvexFaceByKernel (unitTriangle + unitTriangle) sumBottomEdge := by
    refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      proj1.toAffineMap, ?_, ?_⟩
    · rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      exact add_nonneg ((mem_unitTriangle_iff c₁).1 hc₁).2.1
        ((mem_unitTriangle_iff c₂).1 hc₂).2.1
    · ext x
      rfl
  have hsum_ext : IsExtreme ℝ (unitTriangle + unitTriangle) sumBottomEdge :=
    (isExtreme_iff_isConvexFaceByKernel (unitTriangle_convex.add unitTriangle_convex)
      sumBottomEdge_convex Set.inter_subset_left).2 hsum_ker
  have hsum_dec :=
    (decomposition_of_faces_of_the_sum_of_convex_sets unitTriangle_convex unitTriangle_convex
      sumBottomEdge_convex ⟨p00 + p00, hsum_0⟩ hsum_ext).2
  have hPsum_upper : ∀ z ∈ Psum, 0 ≤ z 1 := by
    intro z hz
    have hconv : Convex ℝ ((unitTriangle + unitTriangle) - sumBottomEdge) :=
      (unitTriangle_convex.add unitTriangle_convex).sub sumBottomEdge_convex
    rw [mem_pointedCone_hull_of_convex hconv] at hz
    rcases hz with rfl | ⟨r, hr, _, ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, f, hf, rfl⟩, rfl⟩
    · simp
    · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      have hf1 : f 1 = 0 := (mem_xAxisLine_iff f).1 hf.2
      exact mul_nonneg hr.le (by
        linarith [(mem_unitTriangle_iff c₁).1 hc₁ |>.2.1,
          (mem_unitTriangle_iff c₂).1 hc₂ |>.2.1])
  have h_upper_Psum : ∀ {x : Fin 2 → ℝ}, 0 ≤ x 1 → x ∈ Psum := by
    have he1_mem : e1 ∈ Psum := by
      have heq : e1 = (p01 + p00) - (p00 + p00) := by
        ext i; fin_cases i <;> simp [e1, p01, p00]
      rw [heq]
      exact PointedCone.subset_hull ⟨p01 + p00, ⟨p01, hp01_C, p00, hp00_C, rfl⟩,
        p00 + p00, hsum_0, rfl⟩
    have hpos0_mem : (2 : ℝ) • e0 ∈ Psum := by
      have heq : (2 : ℝ) • e0 = (p10 + p10) - (p00 + p00) := by
        ext i; fin_cases i <;> simp [e0, p10, p00]; norm_num
      rw [heq]
      exact PointedCone.subset_hull ⟨p10 + p10, hsum_2.1, p00 + p00, hsum_0, rfl⟩
    have hneg0_mem : (-2 : ℝ) • e0 ∈ Psum := by
      have heq : (-2 : ℝ) • e0 = (p00 + p00) - (p10 + p10) := by
        ext i; fin_cases i <;> simp [e0, p10, p00]; norm_num
      rw [heq]
      exact PointedCone.subset_hull ⟨p00 + p00, hsum_0.1, p10 + p10, hsum_2, rfl⟩
    exact fun {_} hx1 => mem_hull_of_upper_halfplane he1_mem hpos0_mem hneg0_mem hx1
  have hmin_sum : minSet Psum unitTriangle = bottomEdge := by
    ext c
    rw [mem_minSet]
    constructor
    · rintro ⟨hc, hmin⟩
      have hc0 := hPsum_upper (p00 - c) (hmin p00 hp00_C)
      simp only [Pi.sub_apply, p00, Pi.zero_apply, zero_sub, neg_nonneg] at hc0
      exact ⟨hc, (mem_xAxisLine_iff c).2 (le_antisymm hc0 ((mem_unitTriangle_iff c).1 hc).2.1)⟩
    · rintro ⟨hc, hc1⟩
      refine ⟨hc, fun c' hc' => h_upper_Psum ?_⟩
      change 0 ≤ c' 1 - c 1
      rw [show c 1 = 0 from (mem_xAxisLine_iff c).1 hc1, sub_zero]
      exact ((mem_unitTriangle_iff c').1 hc').2.1
  exact ⟨⟨Set.empty_subset _, fun h => h hdiff_half⟩,
    ⟨Set.inter_subset_left, fun h => hdiff_top.2 (h hdiff_top.1)⟩,
    hdiff_ext, hdiff_dec.2.2.2.2.2, hmin_C, hmax_D, hdiff_dec.2.2.1, hdiff_dec.2.2.2.2.1,
    ⟨Set.empty_subset _, fun h => h hsum_0⟩,
    ⟨Set.inter_subset_left, fun h => hsum_top.2 (h hsum_top.1)⟩,
    hsum_ext, hsum_dec.2.2.2.2.2, hmin_sum, hsum_dec.2.2.1⟩

/-- Non-vacuity witness on `Fin 2 → ℝ` for intersection of faces: on the rectangles `rectLeft`
and `rectRight` meeting in `[1, 2] × [0, 1]`, the proper bottom edge `sharedBottomEdge` is a
1-dimensional extreme subset of `rectLeft ∩ rectRight` satisfying strict inclusions
`sharedBottomEdge ⊂ generatedFaceSet rectLeft sharedBottomEdge` and
`sharedBottomEdge ⊂ generatedFaceSet rectRight sharedBottomEdge` while
`sharedBottomEdge = generatedFaceSet rectLeft sharedBottomEdge ∩
generatedFaceSet rectRight sharedBottomEdge`. -/
theorem applications_intersection_witness :
    IsExtreme ℝ (rectLeft ∩ rectRight) sharedBottomEdge ∧
      (∅ ⊂ sharedBottomEdge) ∧
      (sharedBottomEdge ⊂ rectLeft ∩ rectRight) ∧
      (sharedBottomEdge ⊂ generatedFaceSet rectLeft sharedBottomEdge) ∧
      (sharedBottomEdge ⊂ generatedFaceSet rectRight sharedBottomEdge) ∧
      sharedBottomEdge =
        generatedFaceSet rectLeft sharedBottomEdge ∩
          generatedFaceSet rectRight sharedBottomEdge := by
  let p00 : Fin 2 → ℝ := 0
  let p10 : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let p32_0 : Fin 2 → ℝ := fun i => if i = 0 then 3 / 2 else 0
  let p20 : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0
  let p30 : Fin 2 → ℝ := fun i => if i = 0 then 3 else 0
  let p11 : Fin 2 → ℝ := fun _ => 1
  let proj1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2)
  have hp00_L : p00 ∈ rectLeft := (mem_rectLeft_iff p00).2 (by norm_num [p00])
  have hp20_L : p20 ∈ rectLeft := (mem_rectLeft_iff p20).2 (by norm_num [p20])
  have hp10_R : p10 ∈ rectRight := (mem_rectRight_iff p10).2 (by simp [p10])
  have hp30_R : p30 ∈ rectRight := (mem_rectRight_iff p30).2 (by norm_num [p30])
  have hp32_A : p32_0 ∈ sharedBottomEdge :=
    (mem_sharedBottomEdge_iff p32_0).2 (by norm_num [p32_0])
  have hp32_L : p32_0 ∈ rectLeft := (mem_rectLeft_iff p32_0).2 (by norm_num [p32_0])
  have hp32_R : p32_0 ∈ rectRight := (mem_rectRight_iff p32_0).2 (by norm_num [p32_0])
  have hp11_LR : p11 ∈ rectLeft ∩ rectRight :=
    ⟨(mem_rectLeft_iff p11).2 (by norm_num [p11]), (mem_rectRight_iff p11).2 (by norm_num [p11])⟩
  have hp11_not_A : p11 ∉ sharedBottomEdge := by
    intro h
    have h1 := ((mem_sharedBottomEdge_iff p11).1 h).2.2
    norm_num [p11] at h1
  have hp00_not_A : p00 ∉ sharedBottomEdge := by
    intro h
    have h0 := ((mem_sharedBottomEdge_iff p00).1 h).1
    norm_num [p00] at h0
  have hp30_not_A : p30 ∉ sharedBottomEdge := by
    intro h
    have h0 := ((mem_sharedBottomEdge_iff p30).1 h).2.1
    norm_num [p30] at h0
  have hker : IsConvexFaceByKernel (rectLeft ∩ rectRight) sharedBottomEdge := by
    refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      proj1.toAffineMap, ?_, ?_⟩
    · intro x hx
      exact ((mem_rectLeft_iff x).1 hx.1).2.2.1
    · ext x
      rfl
  have hext : IsExtreme ℝ (rectLeft ∩ rectRight) sharedBottomEdge :=
    (isExtreme_iff_isConvexFaceByKernel (rectLeft_convex.inter rectRight_convex)
      sharedBottomEdge_convex Set.inter_subset_left).2 hker
  have hinter :=
    face_of_intersections_is_the_intersection_of_faces rectLeft_convex rectRight_convex
      sharedBottomEdge_convex hext
  have hseg_L : p32_0 ∈ openSegment ℝ p00 p20 := by
    refine ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [p00, p20, p32_0]; norm_num
  have hseg_R : p32_0 ∈ openSegment ℝ p10 p30 := by
    refine ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [p10, p30, p32_0]; norm_num
  have hp00_gen : p00 ∈ generatedFaceSet rectLeft sharedBottomEdge :=
    (isExtreme_generatedFaceSet rectLeft_convex sharedBottomEdge).left_mem_of_mem_openSegment
      hp00_L hp20_L (inter_subset_generatedFaceSet _ _ ⟨hp32_L, hp32_A⟩) hseg_L
  have hp30_gen : p30 ∈ generatedFaceSet rectRight sharedBottomEdge :=
    (isExtreme_generatedFaceSet rectRight_convex sharedBottomEdge).right_mem_of_mem_openSegment
      hp10_R hp30_R (inter_subset_generatedFaceSet _ _ ⟨hp32_R, hp32_A⟩) hseg_R
  have hA_sub_L : sharedBottomEdge ⊆ generatedFaceSet rectLeft sharedBottomEdge := by
    have h := inter_subset_generatedFaceSet rectLeft sharedBottomEdge
    rwa [Set.inter_eq_right.mpr (hext.subset.trans Set.inter_subset_left)] at h
  have hA_sub_R : sharedBottomEdge ⊆ generatedFaceSet rectRight sharedBottomEdge := by
    have h := inter_subset_generatedFaceSet rectRight sharedBottomEdge
    rwa [Set.inter_eq_right.mpr (hext.subset.trans Set.inter_subset_right)] at h
  exact ⟨hext, ⟨Set.empty_subset _, fun h => h hp32_A⟩,
    ⟨hext.subset, fun h => hp11_not_A (h hp11_LR)⟩,
    ⟨hA_sub_L, fun h => hp00_not_A (h hp00_gen)⟩,
    ⟨hA_sub_R, fun h => hp30_not_A (h hp30_gen)⟩,
    hinter⟩

end NonVacuityWitness

end Papers.arxiv_2609_05775
