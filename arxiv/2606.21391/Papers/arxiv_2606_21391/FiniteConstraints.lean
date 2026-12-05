module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Martin Kružík, Stephan Weis,
   "Extreme points and faces in the moment problem", arXiv:2606.21391 (v1),
   https://arxiv.org/abs/2606.21391v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21391.AffineConstraints
public import Papers.arxiv_2606_21391.Simplices

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Extreme Points Under Finitely Many Affine Constraints

This module formalizes under standard Lean axioms the Weizsäcker–Winkler characterization of
extreme points under finitely many affine constraints, together with the sharpness counterexamples
showing that every structural assumption is essential.

Given convex sets `K ⊆ V` and `C ⊆ W` and a map `α : V → W` affine on `K`, define
`affIndepConstraintSet K α C` (`H'`) as the set of feasible points `x ∈ constraintSet K α C` that
are convex combinations of finitely many extreme points `z₀, …, z_{k-1}` of `K` whose images
`α (z₀), …, α (z_{k-1})` are affinely independent in `W` (when `W` is finite-dimensional of
dimension `d`, affine independence automatically enforces `k ≤ d + 1`; see
`mem_affIndepConstraintSet_iff_le_finrank`).

## Main declarations

* `Papers.arxiv_2606_21391.affIndepConstraintSet`: the affinely independent extreme-combination
  set `H'`, with definitional and simplification API (`affIndepConstraintSet_def`,
  `mem_affIndepConstraintSet_iff`, `affIndepConstraintSet_subset_constraintSet`,
  `mem_affIndepConstraintSet_iff_pos_weights`, `mem_affIndepConstraintSet_iff_pos_injective`,
  `mem_affIndepConstraintSet_iff_le_finrank`).
* `Papers.arxiv_2606_21391.extremePoints_constraintSet_subset_affIndepConstraintSet`: for
  linearly compact `K` and finite-dimensional `W`, every extreme point of `constraintSet K α C`
  belongs to `affIndepConstraintSet K α C`.
* `Papers.arxiv_2606_21391.affIndepConstraintSet_subset_extremePoints_constraintSet`: for
  `(dim W + 1)`-neighborly `K` and singleton `C`, every point of `affIndepConstraintSet K α C` is
  an extreme point of `constraintSet K α C`.
* `Papers.arxiv_2606_21391.extremePoints_constraintSet_eq_affIndepConstraintSet`,
  `extremePoints_constraintSet_eq_affIndepConstraintSet_of_isChoquetSimplex`: exact equality
  `ext H = H'` for linearly compact `(dim W + 1)`-neighborly sets and Choquet simplices with
  singleton target sets.
* `Papers.arxiv_2606_21391.example_not_linearlyCompact_ext_not_subset`,
  `Papers.arxiv_2606_21391.example_quadrilateral_not_two_neighborly`,
  `Papers.arxiv_2606_21391.example_triangle_nonSingleton_constraint`,
  `Papers.arxiv_2606_21391.affIndepConstraintSet_id_eq_inter`,
  `Papers.arxiv_2606_21391.example_compact_convex_id_embedding`: counterexamples illustrating
  failure of the two inclusions when linear compactness, `(d + 1)`-neighborliness, or the singleton
  constraint hypothesis is dropped.

## Source correspondence

Read against `\label{sec:finite}` (lines 531–654) of
`2026-06-19T15-Extreme-points-and-faces-in-the-moment-problem.tex`:
* `\label{eq:Hprime1}`: `affIndepConstraintSet`, `mem_affIndepConstraintSet_iff_pos_weights`,
  `mem_affIndepConstraintSet_iff_pos_injective`.
* `\label{pro:ext-fin}` (1): `extremePoints_constraintSet_subset_affIndepConstraintSet`.
* `\label{pro:ext-fin}` (2): `affIndepConstraintSet_subset_extremePoints_constraintSet`.
* `\label{exa:counter}` (1): `example_not_linearlyCompact_ext_not_subset`.
* `\label{exa:counter}` (2a): `example_quadrilateral_not_two_neighborly`.
* `\label{exa:counter}` (2b): `example_triangle_nonSingleton_constraint`.
* `\label{exa:counter}` (2c): `affIndepConstraintSet_id_eq_inter`,
  `affIndepConstraintSet_id_subset_extremePoints_iff_subsingleton`,
  `example_compact_convex_id_embedding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_21391

/-! ### Affinely Independent Extreme-Combination Set `H'` -/

section AffIndepConstraintSet

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The set of feasible points `x ∈ constraintSet K α C` expressible as a convex combination of
finitely many extreme points of `K` whose images under `α` are affinely independent in `W`. When
`W` is finite-dimensional, affine independence implies `k ≤ Module.finrank ℝ W + 1`
(`mem_affIndepConstraintSet_iff_le_finrank`). -/
def affIndepConstraintSet (K : Set V) (α : V → W) (C : Set W) : Set V :=
  {x ∈ constraintSet K α C |
    ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
      (∀ i, z i ∈ K.extremePoints ℝ) ∧
      (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧
      ∑ i, w i • z i = x ∧
      AffineIndependent ℝ (fun i ↦ α (z i))}

theorem affIndepConstraintSet_def (K : Set V) (α : V → W) (C : Set W) :
    affIndepConstraintSet K α C =
      {x ∈ constraintSet K α C |
        ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
          (∀ i, z i ∈ K.extremePoints ℝ) ∧
          (∀ i, 0 ≤ w i) ∧
          ∑ i, w i = 1 ∧
          ∑ i, w i • z i = x ∧
          AffineIndependent ℝ (fun i ↦ α (z i))} := by
  rfl

@[simp, grind =]
theorem mem_affIndepConstraintSet_iff {K : Set V} {α : V → W} {C : Set W} {x : V} :
    x ∈ affIndepConstraintSet K α C ↔
      x ∈ K ∧ α x ∈ C ∧
        ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
          (∀ i, z i ∈ K.extremePoints ℝ) ∧
          (∀ i, 0 ≤ w i) ∧
          ∑ i, w i = 1 ∧
          ∑ i, w i • z i = x ∧
          AffineIndependent ℝ (fun i ↦ α (z i)) := by
  rw [affIndepConstraintSet_def, Set.mem_sep_iff, mem_constraintSet_iff, and_assoc]

theorem affIndepConstraintSet_subset_constraintSet (K : Set V) (α : V → W) (C : Set W) :
    affIndepConstraintSet K α C ⊆ constraintSet K α C :=
  fun _ h ↦ h.1

theorem affIndepConstraintSet_subset (K : Set V) (α : V → W) (C : Set W) :
    affIndepConstraintSet K α C ⊆ K :=
  (affIndepConstraintSet_subset_constraintSet K α C).trans (constraintSet_subset K α C)

/-- Dropping zero weights reduces any witness in `affIndepConstraintSet K α C` to one with strictly
positive weights `0 < w i`. -/
theorem mem_affIndepConstraintSet_iff_pos_weights {K : Set V} {α : V → W} {C : Set W} {x : V} :
    x ∈ affIndepConstraintSet K α C ↔
      x ∈ constraintSet K α C ∧
        ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
          (∀ i, z i ∈ K.extremePoints ℝ) ∧
          (∀ i, 0 < w i) ∧
          ∑ i, w i = 1 ∧
          ∑ i, w i • z i = x ∧
          AffineIndependent ℝ (fun i ↦ α (z i)) := by
  constructor
  · rintro ⟨hxH, k, z, w, hz_ext, hw0, hw1, hx_sum, haff⟩
    classical
    let s : Finset (Fin k) := Finset.univ.filter (fun i ↦ 0 < w i)
    let e : Fin s.card ≃ s := (Finset.equivFin s).symm
    let idx : Fin s.card → Fin k := fun i ↦ (e i).1
    have hidx_inj : Function.Injective idx := Subtype.coe_injective.comp e.injective
    have hzero : ∀ i ∉ s, w i = 0 := fun i hi ↦ by
      have hnot : ¬ (0 < w i) := by simpa [s] using hi
      exact le_antisymm (not_lt.mp hnot) (hw0 i)
    refine ⟨hxH, s.card, z ∘ idx, w ∘ idx, fun i ↦ hz_ext (idx i),
      fun i ↦ (Finset.mem_filter.mp (e i).2).2, ?_, ?_, haff.comp_embedding ⟨idx, hidx_inj⟩⟩
    · change ∑ i : Fin s.card, w (e i).1 = 1
      rw [(e.sum_comp fun a : s ↦ w a.1).trans (Finset.sum_coe_sort s w),
        Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hzero i hi)]
      exact hw1
    · change ∑ i : Fin s.card, w (e i).1 • z (e i).1 = x
      rw [(e.sum_comp fun a : s ↦ w a.1 • z a.1).trans
          (Finset.sum_coe_sort s fun i ↦ w i • z i),
        Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [hzero i hi])]
      exact hx_sum
  · rintro ⟨hxH, k, z, w, hz_ext, hw_pos, hw1, hx_sum, haff⟩
    exact ⟨hxH, k, z, w, hz_ext, fun i ↦ (hw_pos i).le, hw1, hx_sum, haff⟩

/-- Characterization of `affIndepConstraintSet K α C` with strictly positive weights and an
injective family of extreme points `z`. -/
theorem mem_affIndepConstraintSet_iff_pos_injective {K : Set V} {α : V → W} {C : Set W} {x : V} :
    x ∈ affIndepConstraintSet K α C ↔
      x ∈ constraintSet K α C ∧
        ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
          Function.Injective z ∧
          (∀ i, z i ∈ K.extremePoints ℝ) ∧
          (∀ i, 0 < w i) ∧
          ∑ i, w i = 1 ∧
          ∑ i, w i • z i = x ∧
          AffineIndependent ℝ (fun i ↦ α (z i)) := by
  rw [mem_affIndepConstraintSet_iff_pos_weights]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨k, z, w, hz_ext, hw_pos, hw1, hx_sum, haff⟩
    have hinj : Function.Injective z := fun i j hij ↦ haff.injective (congrArg α hij)
    exact ⟨k, z, w, hinj, hz_ext, hw_pos, hw1, hx_sum, haff⟩
  · rintro ⟨k, z, w, _, hz_ext, hw_pos, hw1, hx_sum, haff⟩
    exact ⟨k, z, w, hz_ext, hw_pos, hw1, hx_sum, haff⟩

/-- When `W` is finite-dimensional, affine independence of `α ∘ z` implies the cardinality bound
`k ≤ Module.finrank ℝ W + 1`, matching the explicit `d + 1` bound for `d = dim W`. -/
theorem mem_affIndepConstraintSet_iff_le_finrank [FiniteDimensional ℝ W]
    {K : Set V} {α : V → W} {C : Set W} {x : V} :
    x ∈ affIndepConstraintSet K α C ↔
      x ∈ constraintSet K α C ∧
        ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
          k ≤ Module.finrank ℝ W + 1 ∧
          (∀ i, z i ∈ K.extremePoints ℝ) ∧
          (∀ i, 0 ≤ w i) ∧
          ∑ i, w i = 1 ∧
          ∑ i, w i • z i = x ∧
          AffineIndependent ℝ (fun i ↦ α (z i)) := by
  constructor
  · rintro ⟨hxH, k, z, w, hz_ext, hw0, hw1, hx_sum, haff⟩
    have hcard : k ≤ Module.finrank ℝ W + 1 := by
      have h1 := haff.card_le_finrank_succ
      rw [Fintype.card_fin] at h1
      exact h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    exact ⟨hxH, k, z, w, hcard, hz_ext, hw0, hw1, hx_sum, haff⟩
  · rintro ⟨hxH, k, z, w, _, hz_ext, hw0, hw1, hx_sum, haff⟩
    exact ⟨hxH, k, z, w, hz_ext, hw0, hw1, hx_sum, haff⟩

/-- Finite-dimensional strictly-positive injective characterization of
`affIndepConstraintSet K α C` with explicit `k ≤ Module.finrank ℝ W + 1` bound. -/
theorem mem_affIndepConstraintSet_iff_pos_injective_le_finrank [FiniteDimensional ℝ W]
    {K : Set V} {α : V → W} {C : Set W} {x : V} :
    x ∈ affIndepConstraintSet K α C ↔
      x ∈ constraintSet K α C ∧
        ∃ (k : ℕ) (z : Fin k → V) (w : Fin k → ℝ),
          k ≤ Module.finrank ℝ W + 1 ∧
          Function.Injective z ∧
          (∀ i, z i ∈ K.extremePoints ℝ) ∧
          (∀ i, 0 < w i) ∧
          ∑ i, w i = 1 ∧
          ∑ i, w i • z i = x ∧
          AffineIndependent ℝ (fun i ↦ α (z i)) := by
  rw [mem_affIndepConstraintSet_iff_pos_injective]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, z, w, hinj, hz_ext, hw_pos, hw1, hx_sum, haff⟩
    have hcard : k ≤ Module.finrank ℝ W + 1 := by
      have h1 := haff.card_le_finrank_succ
      rw [Fintype.card_fin] at h1
      exact h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    exact ⟨k, z, w, hcard, hinj, hz_ext, hw_pos, hw1, hx_sum, haff⟩
  · rintro ⟨k, z, w, _, hinj, hz_ext, hw_pos, hw1, hx_sum, haff⟩
    exact ⟨k, z, w, hinj, hz_ext, hw_pos, hw1, hx_sum, haff⟩

end AffIndepConstraintSet

/-! ### Weizsäcker–Winkler Characterization -/

section WeizsaeckerWinkler

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Weizsäcker–Winkler necessity**: if `W` is finite-dimensional, `K` is linearly compact, and
`α : V → W` is affine on `K`, then every extreme point of `constraintSet K α C` lies in
`affIndepConstraintSet K α C`. -/
theorem extremePoints_constraintSet_subset_affIndepConstraintSet [FiniteDimensional ℝ W]
    {K : Set V} {α : V → W} {C : Set W}
    (hK : IsLinearlyCompact K) (hα : IsAffineOn K α) :
    (constraintSet K α C).extremePoints ℝ ⊆ affIndepConstraintSet K α C := by
  intro x hx
  have hxH : x ∈ constraintSet K α C := extremePoints_subset hx
  have hxK : x ∈ K := (mem_constraintSet_iff.mp hxH).1
  let F : Set V := minFace K x
  have hF_face : Set.IsConvexFace K F := isConvexFace_minFace hK.convex hxK
  have hinj : Set.InjOn α F := injOn_minFace_of_mem_extremePoints_constraintSet hα hx
  have hFD : FiniteDimensional ℝ (vectorSpan ℝ F) :=
    (hα.finrank_vectorSpan_le hF_face.subset hF_face.convex hinj).1
  have hF_lc : IsLinearlyCompact F := hK.of_isConvexFace hF_face
  have hx_hull : x ∈ convexHull ℝ (F.extremePoints ℝ) := by
    rw [hF_lc.convexHull_extremePoints_eq hFD]
    exact self_mem_minFace
  obtain ⟨ι, _, z₀, w₀, hz₀_range, hz₀_aff, hw₀_pos, hw₀_sum, hx_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx_hull
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let z : Fin (Fintype.card ι) → V := z₀ ∘ e
  let w : Fin (Fintype.card ι) → ℝ := w₀ ∘ e
  have hz_extF : ∀ i, z i ∈ F.extremePoints ℝ := fun i ↦ hz₀_range (Set.mem_range_self (e i))
  have hz_extK : ∀ i, z i ∈ K.extremePoints ℝ := fun i ↦
    hF_face.isExtreme.extremePoints_subset_extremePoints (hz_extF i)
  have hzF : ∀ i, z i ∈ F := fun i ↦ extremePoints_subset (hz_extF i)
  have hz_aff : AffineIndependent ℝ z := hz₀_aff.comp_embedding e.toEmbedding
  have hαz_aff : AffineIndependent ℝ (fun i ↦ α (z i)) :=
    hα.affineIndependent_of_injOn hF_face.subset hF_face.convex hinj hzF hz_aff
  refine ⟨hxH, Fintype.card ι, z, w, hz_extK, fun i ↦ (hw₀_pos (e i)).le, ?_, ?_, hαz_aff⟩
  · exact (e.sum_comp w₀).trans hw₀_sum
  · exact (e.sum_comp fun j ↦ w₀ j • z₀ j).trans hx_comb

/-- **Weizsäcker–Winkler sufficiency**: if `W` is finite-dimensional, `K` is
`(Module.finrank ℝ W + 1)`-neighborly, `α : V → W` is affine on `K`, and `C` is a singleton, then
every point of `affIndepConstraintSet K α C` is an extreme point of `constraintSet K α C`. -/
theorem affIndepConstraintSet_subset_extremePoints_constraintSet [FiniteDimensional ℝ W]
    {K : Set V} {α : V → W} {C : Set W}
    (hK : IsNeighborly (Module.finrank ℝ W + 1) K) (hα : IsAffineOn K α)
    (hC : ∃ c : W, C = {c}) :
    affIndepConstraintSet K α C ⊆ (constraintSet K α C).extremePoints ℝ := by
  intro x hx
  rw [mem_affIndepConstraintSet_iff_le_finrank] at hx
  obtain ⟨hxH, k, z, w, hk, hz_ext, hw0, hw1, hx_sum, hαz_aff⟩ := hx
  let F : Set V := convexHull ℝ (Set.range z)
  have hzK : ∀ i, z i ∈ K := fun i ↦ extremePoints_subset (hz_ext i)
  have hinjF : Set.InjOn α F := hα.injOn_convexHull_of_affineIndependent hzK hαz_aff
  have hF_face : Set.IsConvexFace K F :=
    hK.isConvexFace_convexHull_range (by simpa only [Fintype.card_fin] using hk) hz_ext
  have hxF : x ∈ F := by
    rw [← hx_sum]
    exact (convex_convexHull ℝ (Set.range z)).sum_mem (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ subset_convexHull ℝ _ (Set.mem_range_self i)
  have hinj_min : Set.InjOn α (minFace K x) :=
    hinjF.mono (minFace_subset_of_isConvexFace hF_face hxF)
  exact mem_extremePoints_constraintSet_of_injOn_minFace hK.convex hC hxH hinj_min

/-- **Weizsäcker–Winkler characterization**: when `W` is finite-dimensional, `K` is both linearly
compact and `(Module.finrank ℝ W + 1)`-neighborly, `α : V → W` is affine on `K`, and `C` is a
singleton, the extreme points of `constraintSet K α C` coincide with
`affIndepConstraintSet K α C`. -/
theorem extremePoints_constraintSet_eq_affIndepConstraintSet [FiniteDimensional ℝ W]
    {K : Set V} {α : V → W} {C : Set W}
    (hK_lc : IsLinearlyCompact K) (hK_nb : IsNeighborly (Module.finrank ℝ W + 1) K)
    (hα : IsAffineOn K α) (hC : ∃ c : W, C = {c}) :
    (constraintSet K α C).extremePoints ℝ = affIndepConstraintSet K α C :=
  Set.Subset.antisymm
    (extremePoints_constraintSet_subset_affIndepConstraintSet hK_lc hα)
    (affIndepConstraintSet_subset_extremePoints_constraintSet hK_nb hα hC)

/-- Specialization of the Weizsäcker–Winkler characterization to Choquet simplices. -/
theorem extremePoints_constraintSet_eq_affIndepConstraintSet_of_isChoquetSimplex
    [FiniteDimensional ℝ W] {K : Set V} {α : V → W} {C : Set W}
    (hK : IsChoquetSimplex K) (hα : IsAffineOn K α) (hC : ∃ c : W, C = {c}) :
    (constraintSet K α C).extremePoints ℝ = affIndepConstraintSet K α C :=
  extremePoints_constraintSet_eq_affIndepConstraintSet
    hK.isLinearlyCompact (hK.isNeighborly _) hα hC

end WeizsaeckerWinkler

/-! ### Counterexamples Under Weaker Assumptions -/

section Counterexamples

/-- Every compact convex subset of a real normed space is linearly compact. -/
private lemma isLinearlyCompact_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K) : IsLinearlyCompact K := by
  rw [isLinearlyCompact_iff_isCompact_preimage]
  refine ⟨hK, fun x _ v hv ↦ ?_⟩
  let I : Set ℝ := {t : ℝ | x + t • v ∈ K}
  have hI_closed : IsClosed I :=
    hKc.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hI_bdd : Bornology.IsBounded I := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R / ‖v‖)).subset fun t ht ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hdist : ‖t • v‖ ≤ R := by
      simpa [dist_eq_norm] using hR ht
    rw [norm_smul, Real.norm_eq_abs] at hdist
    exact (le_div_iff₀ hv_pos).mpr hdist
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hI_closed, hI_bdd⟩

/-- Failure of `ext H ⊆ H'` without linear compactness: on the open unit interval `K = (0, 1)`
with `α = id` and `C = {1 / 2}`, the feasible point `1 / 2` is extreme in `H = {1 / 2}` while `K`
has no extreme points so `H' = ∅`. -/
theorem example_not_linearlyCompact_ext_not_subset :
    let K : Set ℝ := Set.Ioo (0 : ℝ) 1
    Convex ℝ K ∧ ¬ IsLinearlyCompact K ∧ IsAffineOn K id ∧
      ¬ ((constraintSet K id {(1 / 2 : ℝ)}).extremePoints ℝ ⊆
        affIndepConstraintSet K id {(1 / 2 : ℝ)}) := by
  intro K
  have hK_conv : Convex ℝ K := convex_Ioo 0 1
  have hnot_lc : ¬ IsLinearlyCompact K := by
    intro hlc
    rw [isLinearlyCompact_iff_isCompact_preimage] at hlc
    have hcomp := hlc.2 (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ (1 : ℝ) one_ne_zero
    have hI_eq : {t : ℝ | (1 / 2 : ℝ) + t • (1 : ℝ) ∈ K} = Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      ext t
      simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_one, K, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hI_eq] at hcomp
    have hclosed : IsClosed (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := hcomp.isClosed
    have hmem_cl : (1 / 2 : ℝ) ∈ closure (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
      rw [closure_Ioo (by norm_num)]
      exact Set.right_mem_Icc.mpr (by norm_num)
    have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hclosed.closure_subset hmem_cl
    linarith [hmem.2]
  refine ⟨hK_conv, hnot_lc, isAffineOn_id hK_conv, fun hsub ↦ ?_⟩
  have hH_eq : constraintSet K id {(1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by
    ext x
    simp only [mem_constraintSet_iff, id_eq, Set.mem_singleton_iff, K, Set.mem_Ioo]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; norm_num, h⟩⟩
  have hmem_extH : (1 / 2 : ℝ) ∈ (constraintSet K id {(1 / 2 : ℝ)}).extremePoints ℝ := by
    rw [hH_eq, extremePoints_singleton]
    exact Set.mem_singleton _
  obtain ⟨_, k, z, _, hz_ext, _, hw1, _, _⟩ := hsub hmem_extH
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp at hw1
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk_ne⟩
  have hz0 : z i₀ ∈ K.extremePoints ℝ := hz_ext i₀
  obtain ⟨⟨hz0_gt, hz0_lt⟩, hz0_seg⟩ := hz0
  let ε : ℝ := min (z i₀) (1 - z i₀) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact half_pos (lt_min hz0_gt (sub_pos.mpr hz0_lt))
  have hε_le1 : ε ≤ z i₀ / 2 := by
    dsimp only [ε]
    linarith [min_le_left (z i₀) (1 - z i₀)]
  have hε_le2 : ε ≤ (1 - z i₀) / 2 := by
    dsimp only [ε]
    linarith [min_le_right (z i₀) (1 - z i₀)]
  have hl_mem : z i₀ - ε ∈ K := ⟨by linarith, by linarith⟩
  have hr_mem : z i₀ + ε ∈ K := ⟨by linarith, by linarith⟩
  have hseg : z i₀ ∈ openSegment ℝ (z i₀ - ε) (z i₀ + ε) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ring⟩
  have heq := hz0_seg hl_mem hr_mem hseg
  linarith

/-- Helper lemma: `(0 : ℝ)` and `(1 : ℝ)` are extreme points of `Set.Icc (0 : ℝ) 1`. -/
private lemma zero_one_mem_extremePoints_Icc :
    (0 : ℝ) ∈ (Set.Icc (0 : ℝ) 1).extremePoints ℝ ∧
      (1 : ℝ) ∈ (Set.Icc (0 : ℝ) 1).extremePoints ℝ := by
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hsum⟩ ↦ ?_⟩,
    ⟨⟨zero_le_one, le_rfl⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hsum⟩ ↦ ?_⟩⟩
  · change a * x₁ + b * x₂ = 0 at hsum
    nlinarith [hx₁.1, hx₂.1]
  · change a * x₁ + b * x₂ = 1 at hsum
    nlinarith [hx₁.2, hx₂.2]

/-- Helper lemma: a `Fin 2 → ℝ` family with distinct values `f 0 ≠ f 1` is affinely independent. -/
private lemma affineIndependent_fin_two_of_ne {f : Fin 2 → ℝ} (hne : f 0 ≠ f 1) :
    AffineIndependent ℝ f := by
  rw [affineIndependent_iff]
  intro s w hw_sum hw_comb i hi
  classical
  let w' : Fin 2 → ℝ := fun j ↦ if j ∈ s then w j else 0
  have hw'_sum : w' 0 + w' 1 = 0 := by
    have hsum : ∑ j : Fin 2, w' j = 0 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw_sum
    simpa [Fin.sum_univ_two] using hsum
  have hw'_comb : w' 0 * f 0 + w' 1 * f 1 = 0 := by
    have hcomb : ∑ j : Fin 2, w' j • f j = 0 := by
      simpa [w', ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hw_comb
    simpa [Fin.sum_univ_two, smul_eq_mul] using hcomb
  have hw'1 : w' 1 = 0 := by
    have h1 : w' 0 = -w' 1 := eq_neg_of_add_eq_zero_left hw'_sum
    rw [h1] at hw'_comb
    have hmul : w' 1 * (f 1 - f 0) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)
  have hw'0 : w' 0 = 0 := by linarith
  have hi_zero : w' i = 0 := by fin_cases i <;> assumption
  simpa [w', hi] using hi_zero

/-- Failure of `H' ⊆ ext H` without `(d + 1)`-neighborliness: on the unit square
`K = [0, 1] × [0, 1] ⊆ ℝ × ℝ` with `α = Prod.fst` and `C = {1 / 2}`, `K` is linearly compact but
not `2`-neighborly, and the diagonal midpoint `(1 / 2, 1 / 2)` belongs to `H' \ ext H`. -/
theorem example_quadrilateral_not_two_neighborly :
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    IsLinearlyCompact K ∧ ¬ IsNeighborly 2 K ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
        affIndepConstraintSet K Prod.fst {(1 / 2 : ℝ)} \
          (constraintSet K Prod.fst {(1 / 2 : ℝ)}).extremePoints ℝ := by
  intro K
  have hK_conv : Convex ℝ K := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_lc : IsLinearlyCompact K := isLinearlyCompact_of_isCompact hK_comp hK_conv
  have h0_ext := zero_one_mem_extremePoints_Icc.1
  have h1_ext := zero_one_mem_extremePoints_Icc.2
  have h00_ext : ((0 : ℝ), (0 : ℝ)) ∈ K.extremePoints ℝ := by
    rw [extremePoints_prod]
    exact ⟨h0_ext, h0_ext⟩
  have h11_ext : ((1 : ℝ), (1 : ℝ)) ∈ K.extremePoints ℝ := by
    rw [extremePoints_prod]
    exact ⟨h1_ext, h1_ext⟩
  have hnot_nb : ¬ IsNeighborly 2 K := by
    intro hnb
    let S : Finset (ℝ × ℝ) := {((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))}
    have hS_sub : (S : Set (ℝ × ℝ)) ⊆ K.extremePoints ℝ := by
      rintro p hp
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> assumption
    have hS_card : S.card ≤ 2 := Finset.card_le_two
    have hface : Set.IsConvexFace K (convexHull ℝ (S : Set (ℝ × ℝ))) :=
      (isNeighborly_iff.mp hnb).2 S hS_sub hS_card
    have hmid_mem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := by
      have hcomb : ((1 / 2 : ℝ), (1 / 2 : ℝ)) =
          (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) := by
        ext <;> norm_num
      rw [hcomb]
      exact (convex_convexHull ℝ (S : Set (ℝ × ℝ)))
        (subset_convexHull ℝ _ (by simp [S])) (subset_convexHull ℝ _ (by simp [S]))
        (by norm_num) (by norm_num) (by norm_num)
    have h10_K : ((1 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
    have h01_K : ((0 : ℝ), (1 : ℝ)) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    have hseg : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
        openSegment ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    have h10_F : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (S : Set (ℝ × ℝ)) :=
      hface.isExtreme.left_mem_of_mem_openSegment h10_K h01_K hmid_mem hseg
    have hdiag : convexHull ℝ (S : Set (ℝ × ℝ)) ⊆ {p : ℝ × ℝ | p.1 = p.2} := by
      refine convexHull_min ?_ fun p hp q hq a b _ _ _ ↦ ?_
      · rintro p hp
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl <;> rfl
      · change a * p.1 + b * q.1 = a * p.2 + b * q.2
        have hp' : p.1 = p.2 := hp
        have hq' : q.1 = q.2 := hq
        rw [hp', hq']
    have h10_eq : (1 : ℝ) = 0 := hdiag h10_F
    norm_num at h10_eq
  refine ⟨hK_lc, hnot_nb, ?_, ?_⟩
  · have hmid_H : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ constraintSet K Prod.fst {(1 / 2 : ℝ)} :=
      mem_constraintSet_iff.mpr ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    let z : Fin 2 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    refine ⟨hmid_H, 2, z, w, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> [exact h00_ext; exact h11_ext]
    · intro i
      fin_cases i <;> norm_num [w]
    · simp [w, Fin.sum_univ_two]; norm_num
    · ext <;> simp [z, w, Fin.sum_univ_two]
    · exact affineIndependent_fin_two_of_ne (by simp [z])
  · intro hext
    have hbot : ((1 / 2 : ℝ), (0 : ℝ)) ∈ constraintSet K Prod.fst {(1 / 2 : ℝ)} :=
      mem_constraintSet_iff.mpr ⟨⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    have htop : ((1 / 2 : ℝ), (1 : ℝ)) ∈ constraintSet K Prod.fst {(1 / 2 : ℝ)} :=
      mem_constraintSet_iff.mpr ⟨⟨⟨by norm_num, by norm_num⟩, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩
    have hseg : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
        openSegment ℝ ((1 / 2 : ℝ), (0 : ℝ)) ((1 / 2 : ℝ), (1 : ℝ)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    have heq := hext.2 hbot htop hseg
    have h01 : (0 : ℝ) = 1 / 2 := congrArg Prod.snd heq
    norm_num at h01

/-- Failure of `H' ⊆ ext H` when the constraint set `C` is not a singleton: on the standard
triangle `K = convexHull ℝ {(0, 0), (1, 0), (0, 1)} ⊆ ℝ × ℝ` (which is `2`-neighborly) with
`α = Prod.fst` and `C = Set.Icc 0 1`, `(1 / 2, 0)` lies in `H' \ ext H`. -/
theorem example_triangle_nonSingleton_constraint :
    let K : Set (ℝ × ℝ) := convexHull ℝ {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)}
    let C : Set ℝ := Set.Icc (0 : ℝ) 1
    IsNeighborly 2 K ∧ ¬ (∃ c : ℝ, C = {c}) ∧
      ¬ (affIndepConstraintSet K Prod.fst C ⊆ (constraintSet K Prod.fst C).extremePoints ℝ) := by
  intro K C
  let v : Fin 3 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)]
  have hrange : Set.range v = {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, v]
    tauto
  have hv_aff : AffineIndependent ℝ v := by
    rw [affineIndependent_iff]
    intro s w hw_sum hw_comb i hi
    classical
    let w' : Fin 3 → ℝ := fun j ↦ if j ∈ s then w j else 0
    have hw'_sum : w' 0 + w' 1 + w' 2 = 0 := by
      have hsum : ∑ j : Fin 3, w' j = 0 := by
        simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw_sum
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hw'_comb : ∑ j : Fin 3, w' j • v j = 0 := by
      simpa [w', ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hw_comb
    have h1 : w' 1 = 0 := by
      simpa [Fin.sum_univ_three, v] using congrArg Prod.fst hw'_comb
    have h2 : w' 2 = 0 := by
      simpa [Fin.sum_univ_three, v] using congrArg Prod.snd hw'_comb
    have h0 : w' 0 = 0 := by linarith
    have hi_zero : w' i = 0 := by fin_cases i <;> assumption
    simpa [w', hi] using hi_zero
  have hK_simp : IsKSimplex 2 K :=
    isKSimplex_iff.mpr ⟨v, hv_aff, congrArg (convexHull ℝ) hrange.symm⟩
  have hK_nb : IsNeighborly 2 K := hK_simp.isNeighborly 2
  have hnot_sing : ¬ (∃ c : ℝ, C = {c}) := by
    rintro ⟨c, hc⟩
    have h0 : (0 : ℝ) ∈ ({c} : Set ℝ) := hc ▸ ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ ({c} : Set ℝ) := hc ▸ ⟨zero_le_one, le_rfl⟩
    rw [Set.mem_singleton_iff] at h0 h1
    linarith
  have hK_bound : K ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    refine convexHull_min ?_ fun p hp q hq a b ha hb hab ↦ ?_
    · rintro p (rfl | rfl | rfl) <;> norm_num
    · refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ a * p.1 + b * q.1
        nlinarith [hp.1, hq.1]
      · change 0 ≤ a * p.2 + b * q.2
        nlinarith [hp.2.1, hq.2.1]
      · change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ 1
        nlinarith [hp.2.2, hq.2.2]
  have h00_K : ((0 : ℝ), (0 : ℝ)) ∈ K := subset_convexHull ℝ _ (by simp)
  have h10_K : ((1 : ℝ), (0 : ℝ)) ∈ K := subset_convexHull ℝ _ (by simp)
  have h00_ext : ((0 : ℝ), (0 : ℝ)) ∈ K.extremePoints ℝ := by
    refine ⟨h00_K, fun p hp q hq ⟨a, b, ha, hb, _, hpq⟩ ↦ ?_⟩
    have hp_b := hK_bound hp
    have hq_b := hK_bound hq
    have hfst : a * p.1 + b * q.1 = 0 := congrArg Prod.fst hpq
    have hsnd : a * p.2 + b * q.2 = 0 := congrArg Prod.snd hpq
    ext <;> dsimp only
    · nlinarith [hp_b.1, hq_b.1]
    · nlinarith [hp_b.2.1, hq_b.2.1]
  have h10_ext : ((1 : ℝ), (0 : ℝ)) ∈ K.extremePoints ℝ := by
    refine ⟨h10_K, fun p hp q hq ⟨a, b, ha, hb, hab, hpq⟩ ↦ ?_⟩
    have hp_b := hK_bound hp
    have hq_b := hK_bound hq
    have hfst : a * p.1 + b * q.1 = 1 := congrArg Prod.fst hpq
    have hsnd : a * p.2 + b * q.2 = 0 := congrArg Prod.snd hpq
    have hp2 : p.2 = 0 := by nlinarith [hp_b.2.1, hq_b.2.1]
    have hq2 : q.2 = 0 := by nlinarith [hp_b.2.1, hq_b.2.1]
    have hp1_le : p.1 ≤ 1 := by linarith [hp_b.2.2, hp2]
    have hq1_le : q.1 ≤ 1 := by linarith [hq_b.2.2, hq2]
    ext <;> dsimp only
    · nlinarith
    · exact hp2
  refine ⟨hK_nb, hnot_sing, fun hsub ↦ ?_⟩
  have hmid_K : ((1 / 2 : ℝ), (0 : ℝ)) ∈ K := by
    have hcomb : ((1 / 2 : ℝ), (0 : ℝ)) =
        (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> norm_num
    rw [hcomb]
    exact (convex_convexHull ℝ _) h00_K h10_K (by norm_num) (by norm_num) (by norm_num)
  have hmid_H : ((1 / 2 : ℝ), (0 : ℝ)) ∈ constraintSet K Prod.fst C :=
    mem_constraintSet_iff.mpr ⟨hmid_K, by norm_num [C]⟩
  have hmid_H' : ((1 / 2 : ℝ), (0 : ℝ)) ∈ affIndepConstraintSet K Prod.fst C := by
    let z : Fin 2 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), (1, 0)]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    refine ⟨hmid_H, 2, z, w, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> [exact h00_ext; exact h10_ext]
    · intro i
      fin_cases i <;> norm_num [w]
    · simp [w, Fin.sum_univ_two]; norm_num
    · ext <;> simp [z, w, Fin.sum_univ_two]
    · exact affineIndependent_fin_two_of_ne (by simp [z])
  have hext := hsub hmid_H'
  have h00_H : ((0 : ℝ), (0 : ℝ)) ∈ constraintSet K Prod.fst C :=
    mem_constraintSet_iff.mpr ⟨h00_K, by norm_num [C]⟩
  have h10_H : ((1 : ℝ), (0 : ℝ)) ∈ constraintSet K Prod.fst C :=
    mem_constraintSet_iff.mpr ⟨h10_K, by norm_num [C]⟩
  have hseg : ((1 / 2 : ℝ), (0 : ℝ)) ∈
      openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  have heq : (0 : ℝ) = 1 / 2 := congrArg Prod.fst (hext.2 h00_H h10_H hseg)
  norm_num at heq

/-- For the identity embedding on a finite-dimensional compact convex set `K`, Minkowski's and
Carathéodory's theorems imply `affIndepConstraintSet K id C = C ∩ K`. -/
theorem affIndepConstraintSet_id_eq_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K C : Set E} (hKc : IsCompact K) (hK : Convex ℝ K) :
    affIndepConstraintSet K id C = C ∩ K := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hxH := mem_constraintSet_iff.mp (affIndepConstraintSet_subset_constraintSet K id C hx)
    exact ⟨hxH.2, hxH.1⟩
  · rintro x ⟨hxC, hxK⟩
    have hx_hull : x ∈ convexHull ℝ (K.extremePoints ℝ) := by
      rwa [hKc.convexHull_extremePoints hK]
    obtain ⟨ι, _, z₀, w₀, hz₀_range, hz₀_aff, hw₀_pos, hw₀_sum, hx_comb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx_hull
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let z : Fin (Fintype.card ι) → E := z₀ ∘ e
    let w : Fin (Fintype.card ι) → ℝ := w₀ ∘ e
    refine ⟨mem_constraintSet_iff.mpr ⟨hxK, hxC⟩, Fintype.card ι, z, w,
      fun i ↦ hz₀_range (Set.mem_range_self (e i)),
      fun i ↦ (hw₀_pos (e i)).le, ?_, ?_, hz₀_aff.comp_embedding e.toEmbedding⟩
    · exact (e.sum_comp w₀).trans hw₀_sum
    · exact (e.sum_comp fun j ↦ w₀ j • z₀ j).trans hx_comb

/-- Under the identity embedding on a finite-dimensional compact convex set `K` and a convex
target `C`, `affIndepConstraintSet K id C ⊆ (constraintSet K id C).extremePoints ℝ` holds if and
only if `C ∩ K` has at most one point. -/
theorem affIndepConstraintSet_id_subset_extremePoints_iff_subsingleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K C : Set E}
    (hKc : IsCompact K) (hK : Convex ℝ K) (hC : Convex ℝ C) :
    affIndepConstraintSet K id C ⊆ (constraintSet K id C).extremePoints ℝ ↔
      (C ∩ K).Subsingleton := by
  have hH_eq : constraintSet K id C = C ∩ K := by
    ext x
    rw [mem_constraintSet_iff, id_eq]
    exact and_comm
  rw [affIndepConstraintSet_id_eq_inter hKc hK, hH_eq]
  constructor
  · intro hsub a ha b hb
    by_contra hab
    let m : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm_mem : m ∈ C ∩ K :=
      (hC.inter hK) ha hb (by norm_num) (by norm_num) (by norm_num)
    have hm_ext := hsub hm_mem
    have hseg : m ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have ham : a = m := hm_ext.2 ha hb hseg
    have hdiff : (1 / 2 : ℝ) • (a - b) = 0 := by
      calc
        (1 / 2 : ℝ) • (a - b) = a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by module
        _ = a - m := rfl
        _ = 0 := sub_eq_zero.mpr ham
    have hab_eq : a - b = 0 := (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
    exact hab (sub_eq_zero.mp hab_eq)
  · intro hsub x hx
    exact ⟨hx, fun a ha _ _ _ ↦ hsub ha hx⟩

/-- Failure of `H' ⊆ ext H` for the identity embedding `α = id` on a finite-dimensional compact
convex set `K` whenever `C ∩ K` contains two distinct points `a ≠ b`: `H' = C ∩ K`, yet the
midpoint `(1 / 2) • a + (1 / 2) • b` lies in `(C ∩ K) \ ext (C ∩ K)`. -/
theorem example_compact_convex_id_embedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K C : Set E}
    (hKc : IsCompact K) (hK : Convex ℝ K) (hC : Convex ℝ C) :
    affIndepConstraintSet K id C = C ∩ K ∧
      ∀ a ∈ C ∩ K, ∀ b ∈ C ∩ K, a ≠ b →
        (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ (C ∩ K) \ (C ∩ K).extremePoints ℝ ∧
          ¬ (affIndepConstraintSet K id C ⊆ (constraintSet K id C).extremePoints ℝ) := by
  have hH'_eq : affIndepConstraintSet K id C = C ∩ K := affIndepConstraintSet_id_eq_inter hKc hK
  have hH_eq : constraintSet K id C = C ∩ K := by
    ext x
    rw [mem_constraintSet_iff, id_eq]
    exact and_comm
  refine ⟨hH'_eq, fun a ha b hb hab ↦ ?_⟩
  let m : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm_mem : m ∈ C ∩ K :=
    (hC.inter hK) ha hb (by norm_num) (by norm_num) (by norm_num)
  have hm_not_ext : m ∉ (C ∩ K).extremePoints ℝ := by
    intro hm_ext
    have hseg : m ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have ham : a = m := hm_ext.2 ha hb hseg
    have hdiff : (1 / 2 : ℝ) • (a - b) = 0 := by
      calc
        (1 / 2 : ℝ) • (a - b) = a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by module
        _ = a - m := rfl
        _ = 0 := sub_eq_zero.mpr ham
    exact hab (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by norm_num)))
  refine ⟨⟨hm_mem, hm_not_ext⟩, fun hsub ↦ ?_⟩
  have hm_H' : m ∈ affIndepConstraintSet K id C := hH'_eq ▸ hm_mem
  exact hm_not_ext (hH_eq ▸ hsub hm_H')

end Counterexamples

end Papers.arxiv_2606_21391

end
