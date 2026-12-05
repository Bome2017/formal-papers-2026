module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246 (v1),
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_17246.VariationalSelection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directional Strip Decomposition and Sparse Pairwise Intersections in Dimension Two

This module develops the two-dimensional geometric combinatorics of Córdoba–Fefferman $(P_2)$
dyadic rectangle families in $\mathbb{R}^2$:

1. **Coordinate projections of two-dimensional dyadic rectangles**: Cartesian product
   factorization `R = univ.pi ![π₁ R, π₂ R]`, dyadic interval membership of projections,
   inclusion characterization, and product Lebesgue measure identity.
2. **Directional strip decomposition (`dirStripSubfamily1`, `dirStripSubfamily2`)**: for an
   inclusion-antichain `ℱ` of two-dimensional dyadic rectangles and a $(P_2)$ subcollection
   `𝒢 ⊆ ℱ`, splitting `𝒢` around any `R ∈ ℱ \ 𝒢` into vertical strips `𝒢₁` spanning `π₂(R)` and
   horizontal strips `𝒢₂` spanning `π₁(R)`, yielding `volume R / 4 ≤ volume (R ∩ rectShadow 𝒢ᵢ)`
   for some `i ∈ {1, 2}` and the directional one-dimensional maximal function bound
   `rectShadow_sdiff_subset_maximal_strip`.
3. **Dyadic rectangle partial order `dyadicRect2LE` and directional good parts**: defining
   `R ≼ S ↔ π₁(R) ⊆ π₁(S) ∧ π₂(S) ⊆ π₂(R)`, directional neighbors `dirNeighbor1`, `dirNeighbor2`,
   directional good parts `dirGood1`, `dirGood2`, and pairwise good parts
   `pairGoodPart 𝒢 R S = dirGood2 𝒢 R ∩ dirGood1 𝒢 S`, proving pairwise disjointness, full
   covering of `rectShadow 𝒢`, the product hiding-spot lower bound
   `volume (R ∩ S) / 4 ≤ volume (pairGoodPart 𝒢 R S)`, `1 / 4`-sparsity of all pairwise
   intersections `𝒢^∧`, and exact partition of `R ∩ S` over `P ≼ R ≼ S ≼ Q`.
4. **Concrete two-dimensional benchmark** (`crossingDyadicRects_pairGoodPart_benchmark`): verifying
   the partial order, directional good parts, and disjoint decomposition on the crossing dyadic
   rectangles `[0, 1) × [0, 4)` and `[0, 4) × [0, 1)`.

## Main declarations

* `Papers.arxiv_2609_17246.dirStripSubfamily1`,
  `Papers.arxiv_2609_17246.dirStripSubfamily2`,
  `Papers.arxiv_2609_17246.volume_inter_dirStripSubfamily_ge_quarter`,
  `Papers.arxiv_2609_17246.rectShadow_sdiff_subset_maximal_strip`: directional strip decomposition
  and one-dimensional dyadic maximal function covering.
* `Papers.arxiv_2609_17246.dyadicRect2LE`,
  `Papers.arxiv_2609_17246.dyadicRect2LE_or_symm_of_isAntichain`: partial order on two-dimensional
  dyadic rectangles and comparability on intersecting antichain members.
* `Papers.arxiv_2609_17246.dirNeighbor1`, `Papers.arxiv_2609_17246.dirNeighbor2`,
  `Papers.arxiv_2609_17246.dirGood1`, `Papers.arxiv_2609_17246.dirGood2`,
  `Papers.arxiv_2609_17246.pairGoodPart`: directional neighbors and directional good parts.
* `Papers.arxiv_2609_17246.exists_prod_eq_pairGoodPart`,
  `Papers.arxiv_2609_17246.volume_pairGoodPart_ge_quarter`,
  `Papers.arxiv_2609_17246.pairGoodPart_pairwiseDisjoint`,
  `Papers.arxiv_2609_17246.biUnion_pairGoodPart_eq_rectShadow`,
  `Papers.arxiv_2609_17246.isEtaSparse_pairwiseIntersections`,
  `Papers.arxiv_2609_17246.inter_eq_biUnion_pairGoodPart`: `1 / 4`-sparsity and disjoint
  good-part decomposition for pairwise intersections of a $(P_2)$ dyadic rectangle family.
* `Papers.arxiv_2609_17246.crossingDyadicRects_pairGoodPart_benchmark`: concrete benchmark on
  `[0, 1) × [0, 4)` and `[0, 4) × [0, 1)`.

## Source correspondence

* `\label{p2_weighted_selection}` (`arXiv:2609.17246v1`, Section 2, lines 458–492):
  `Papers.arxiv_2609_17246.dirStripSubfamily1`,
  `Papers.arxiv_2609_17246.dirStripSubfamily2`,
  `Papers.arxiv_2609_17246.volume_inter_dirStripSubfamily_ge_quarter`,
  `Papers.arxiv_2609_17246.rectShadow_sdiff_subset_maximal_strip`.
* `\label{pwi:sparse_intersections}`, `\label{pwi:cover}`
  (`arXiv:2609.17246v1`, Section 2, lines 563–714):
  `Papers.arxiv_2609_17246.dyadicRect2LE`, `Papers.arxiv_2609_17246.dirNeighbor1`,
  `Papers.arxiv_2609_17246.dirNeighbor2`, `Papers.arxiv_2609_17246.dirGood1`,
  `Papers.arxiv_2609_17246.dirGood2`, `Papers.arxiv_2609_17246.pairGoodPart`,
  `Papers.arxiv_2609_17246.exists_prod_eq_pairGoodPart`,
  `Papers.arxiv_2609_17246.volume_pairGoodPart_ge_quarter`,
  `Papers.arxiv_2609_17246.pairGoodPart_pairwiseDisjoint`,
  `Papers.arxiv_2609_17246.biUnion_pairGoodPart_eq_rectShadow`,
  `Papers.arxiv_2609_17246.isEtaSparse_pairwiseIntersections`,
  `Papers.arxiv_2609_17246.inter_eq_biUnion_pairGoodPart`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2609_17246

/-! ### 1. Coordinate Projections of Two-Dimensional Dyadic Rectangles -/

section DyadicRect2Proj

private lemma mem_pi_two_iff {I J : Set ℝ} {x : Fin 2 → ℝ} :
    x ∈ Set.univ.pi ![I, J] ↔ x 0 ∈ I ∧ x 1 ∈ J := by
  simp [Fin.forall_fin_two]

private lemma proj0_pi_two {I J : Set ℝ} (hJ : J.Nonempty) :
    ((fun x : Fin 2 → ℝ ↦ x 0) '' Set.univ.pi ![I, J]) = I := by
  ext s
  simp only [mem_image, mem_pi_two_iff]
  constructor
  · rintro ⟨x, ⟨hx0, _⟩, rfl⟩
    exact hx0
  · intro hs
    obtain ⟨t, ht⟩ := hJ
    exact ⟨![s, t], ⟨hs, ht⟩, rfl⟩

private lemma proj1_pi_two {I J : Set ℝ} (hI : I.Nonempty) :
    ((fun x : Fin 2 → ℝ ↦ x 1) '' Set.univ.pi ![I, J]) = J := by
  ext t
  simp only [mem_image, mem_pi_two_iff]
  constructor
  · rintro ⟨x, ⟨_, hx1⟩, rfl⟩
    exact hx1
  · intro ht
    obtain ⟨s, hs⟩ := hI
    exact ⟨![s, t], ⟨hs, ht⟩, rfl⟩

private lemma volume_pi_two (I J : Set ℝ) :
    volume (Set.univ.pi ![I, J]) = volume I * volume J := by
  rw [volume_pi_pi, Fin.prod_univ_two]
  simp

private lemma isDyadicRect_two_iff_intervals {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)} :
    IsDyadicRect 𝒟 R ↔
      ∃ I J : Set ℝ, I ∈ (𝒟 0).intervals ∧ J ∈ (𝒟 1).intervals ∧ R = Set.univ.pi ![I, J] := by
  rw [isDyadicRect_iff_pi]
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨I 0, I 1, hI 0, hI 1, ?_⟩
    ext x
    simp [Fin.forall_fin_two]
  · rintro ⟨I, J, hI, hJ, rfl⟩
    refine ⟨![I, J], fun i ↦ ?_, rfl⟩
    fin_cases i
    · exact hI
    · exact hJ

private lemma proj0_mem_intervals_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ∈ (𝒟 0).intervals := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := isDyadicRect_two_iff_intervals.mp hR
  rwa [proj0_pi_two ((𝒟 1).isInterval1D_of_mem_intervals hJ).nonempty]

private lemma proj1_mem_intervals_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ∈ (𝒟 1).intervals := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := isDyadicRect_two_iff_intervals.mp hR
  rwa [proj1_pi_two ((𝒟 0).isInterval1D_of_mem_intervals hI).nonempty]

private lemma eq_pi_proj_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    R = Set.univ.pi ![(fun x : Fin 2 → ℝ ↦ x 0) '' R, (fun x : Fin 2 → ℝ ↦ x 1) '' R] := by
  obtain ⟨I, J, hI, hJ, rfl⟩ := isDyadicRect_two_iff_intervals.mp hR
  rw [proj0_pi_two ((𝒟 1).isInterval1D_of_mem_intervals hJ).nonempty,
    proj1_pi_two ((𝒟 0).isInterval1D_of_mem_intervals hI).nonempty]

private lemma mem_iff_proj_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) {x : Fin 2 → ℝ} :
    x ∈ R ↔ x 0 ∈ ((fun z : Fin 2 → ℝ ↦ z 0) '' R) ∧ x 1 ∈ ((fun z : Fin 2 → ℝ ↦ z 1) '' R) := by
  conv_lhs => rw [eq_pi_proj_of_isDyadicRect hR]
  exact mem_pi_two_iff

private lemma subset_iff_proj_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R S : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) (hS : IsDyadicRect 𝒟 S) :
    R ⊆ S ↔
      ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ∧
        ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S) := by
  constructor
  · intro hRS
    exact ⟨image_mono hRS, image_mono hRS⟩
  · rintro ⟨h0, h1⟩ x hx
    rw [mem_iff_proj_of_isDyadicRect hR] at hx
    rw [mem_iff_proj_of_isDyadicRect hS]
    exact ⟨h0 hx.1, h1 hx.2⟩

private lemma volume_eq_mul_proj_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    volume R =
      volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) * volume ((fun x : Fin 2 → ℝ ↦ x 1) '' R) := by
  conv_lhs => rw [eq_pi_proj_of_isDyadicRect hR]
  exact volume_pi_two _ _

private lemma volume_proj0_pos_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    0 < volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) :=
  ((isInterval1D_def _).mp
    ((𝒟 0).isInterval1D_of_mem_intervals (proj0_mem_intervals_of_isDyadicRect hR))).2.2

private lemma volume_proj0_ne_top_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ≠ ∞ :=
  ((𝒟 0).isInterval1D_of_mem_intervals (proj0_mem_intervals_of_isDyadicRect hR)).volume_ne_top

private lemma volume_proj1_pos_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    0 < volume ((fun x : Fin 2 → ℝ ↦ x 1) '' R) :=
  ((isInterval1D_def _).mp
    ((𝒟 1).isInterval1D_of_mem_intervals (proj1_mem_intervals_of_isDyadicRect hR))).2.2

private lemma volume_proj1_ne_top_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid} {R : Set (Fin 2 → ℝ)}
    (hR : IsDyadicRect 𝒟 R) :
    volume ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ≠ ∞ :=
  ((𝒟 1).isInterval1D_of_mem_intervals (proj1_mem_intervals_of_isDyadicRect hR)).volume_ne_top

end DyadicRect2Proj

/-! ### 2. Directional Strip Decomposition for Weighted Selection -/

section DirectionalStrips

/-- The vertical-strip subfamily `𝒢₁ = {S ∈ 𝒢 | (S ∩ R).Nonempty ∧ π₁(S) ⊆ π₁(R)}` of rectangles
in `𝒢` intersecting `R` whose first-coordinate projection is contained in that of `R`. -/
noncomputable def dirStripSubfamily1 (𝒢 : Finset (Set (Fin 2 → ℝ)))
    (R : Set (Fin 2 → ℝ)) : Finset (Set (Fin 2 → ℝ)) := by
  classical
  exact 𝒢.filter fun S ↦
    (S ∩ R).Nonempty ∧ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' R)

theorem dirStripSubfamily1_def (𝒢 : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirStripSubfamily1 𝒢 R =
      (by
        classical
        exact 𝒢.filter fun S ↦
          (S ∩ R).Nonempty ∧
            ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' R)) :=
  rfl

@[simp]
theorem mem_dirStripSubfamily1_iff {𝒢 : Finset (Set (Fin 2 → ℝ))} {R S : Set (Fin 2 → ℝ)} :
    S ∈ dirStripSubfamily1 𝒢 R ↔
      S ∈ 𝒢 ∧ (S ∩ R).Nonempty ∧
        ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' R) := by
  classical
  rw [dirStripSubfamily1_def, Finset.mem_filter]

/-- `dirStripSubfamily1 𝒢 R` is a subcollection of `𝒢`. -/
theorem dirStripSubfamily1_subset (𝒢 : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirStripSubfamily1 𝒢 R ⊆ 𝒢 :=
  fun _ hS ↦ (mem_dirStripSubfamily1_iff.mp hS).1

/-- The horizontal-strip subfamily `𝒢₂ = {S ∈ 𝒢 | (S ∩ R).Nonempty ∧ π₂(S) ⊆ π₂(R)}` of
rectangles in `𝒢` intersecting `R` whose second-coordinate projection is contained in that of
`R`. -/
noncomputable def dirStripSubfamily2 (𝒢 : Finset (Set (Fin 2 → ℝ)))
    (R : Set (Fin 2 → ℝ)) : Finset (Set (Fin 2 → ℝ)) := by
  classical
  exact 𝒢.filter fun S ↦
    (S ∩ R).Nonempty ∧ ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' R)

theorem dirStripSubfamily2_def (𝒢 : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirStripSubfamily2 𝒢 R =
      (by
        classical
        exact 𝒢.filter fun S ↦
          (S ∩ R).Nonempty ∧
            ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' R)) :=
  rfl

@[simp]
theorem mem_dirStripSubfamily2_iff {𝒢 : Finset (Set (Fin 2 → ℝ))} {R S : Set (Fin 2 → ℝ)} :
    S ∈ dirStripSubfamily2 𝒢 R ↔
      S ∈ 𝒢 ∧ (S ∩ R).Nonempty ∧
        ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' R) := by
  classical
  rw [dirStripSubfamily2_def, Finset.mem_filter]

/-- `dirStripSubfamily2 𝒢 R` is a subcollection of `𝒢`. -/
theorem dirStripSubfamily2_subset (𝒢 : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirStripSubfamily2 𝒢 R ⊆ 𝒢 :=
  fun _ hS ↦ (mem_dirStripSubfamily2_iff.mp hS).1

/-- Every rectangle `S ∈ dirStripSubfamily1 𝒢 R` spans the second-coordinate projection of `R`,
i.e. `π₂(R) ⊆ π₂(S)`. -/
theorem proj1_subset_of_mem_dirStripSubfamily1 {𝒟 : Fin 2 → DyadicGrid}
    {ℱ 𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin 2 → ℝ))))
    (hℱ : ∀ T ∈ ℱ, IsDyadicRect 𝒟 T) (h𝒢 : 𝒢 ⊆ ℱ)
    {R S : Set (Fin 2 → ℝ)} (hRℱ : R ∈ ℱ) (hR_not : R ∉ 𝒢)
    (hS : S ∈ dirStripSubfamily1 𝒢 R) :
    ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S) := by
  obtain ⟨hS𝒢, ⟨z, hzS, hzR⟩, hproj0⟩ := mem_dirStripSubfamily1_iff.mp hS
  have hSℱ : S ∈ ℱ := h𝒢 hS𝒢
  have hSR_ne : S ≠ R := fun heq ↦ hR_not (heq ▸ hS𝒢)
  have hR_rect : IsDyadicRect 𝒟 R := hℱ R hRℱ
  have hS_rect : IsDyadicRect 𝒟 S := hℱ S hSℱ
  rcases (𝒟 1).intervals_nested_or_disjoint
    (proj1_mem_intervals_of_isDyadicRect hS_rect)
    (proj1_mem_intervals_of_isDyadicRect hR_rect) with hsub | hsup | hdisj
  · exact absurd ((subset_iff_proj_of_isDyadicRect hS_rect hR_rect).mpr ⟨hproj0, hsub⟩)
      (hantichain hSℱ hRℱ hSR_ne)
  · exact hsup
  · exact absurd (mem_image_of_mem _ hzR)
      (Set.disjoint_left.mp hdisj (mem_image_of_mem _ hzS))

/-- Every rectangle `S ∈ dirStripSubfamily2 𝒢 R` spans the first-coordinate projection of `R`,
i.e. `π₁(R) ⊆ π₁(S)`. -/
theorem proj0_subset_of_mem_dirStripSubfamily2 {𝒟 : Fin 2 → DyadicGrid}
    {ℱ 𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin 2 → ℝ))))
    (hℱ : ∀ T ∈ ℱ, IsDyadicRect 𝒟 T) (h𝒢 : 𝒢 ⊆ ℱ)
    {R S : Set (Fin 2 → ℝ)} (hRℱ : R ∈ ℱ) (hR_not : R ∉ 𝒢)
    (hS : S ∈ dirStripSubfamily2 𝒢 R) :
    ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) := by
  obtain ⟨hS𝒢, ⟨z, hzS, hzR⟩, hproj1⟩ := mem_dirStripSubfamily2_iff.mp hS
  have hSℱ : S ∈ ℱ := h𝒢 hS𝒢
  have hSR_ne : S ≠ R := fun heq ↦ hR_not (heq ▸ hS𝒢)
  have hR_rect : IsDyadicRect 𝒟 R := hℱ R hRℱ
  have hS_rect : IsDyadicRect 𝒟 S := hℱ S hSℱ
  rcases (𝒟 0).intervals_nested_or_disjoint
    (proj0_mem_intervals_of_isDyadicRect hS_rect)
    (proj0_mem_intervals_of_isDyadicRect hR_rect) with hsub | hsup | hdisj
  · exact absurd ((subset_iff_proj_of_isDyadicRect hS_rect hR_rect).mpr ⟨hsub, hproj1⟩)
      (hantichain hSℱ hRℱ hSR_ne)
  · exact hsup
  · exact absurd (mem_image_of_mem _ hzR)
      (Set.disjoint_left.mp hdisj (mem_image_of_mem _ hzS))

/-- In a two-dimensional dyadic inclusion-antichain `ℱ`, the intersection of `R ∈ ℱ \ 𝒢` with
`rectShadow 𝒢` is covered by the intersections of `R` with the two directional strip subfamilies
`dirStripSubfamily1 𝒢 R` and `dirStripSubfamily2 𝒢 R`. -/
theorem inter_rectShadow_subset_dirStripSubfamily {𝒟 : Fin 2 → DyadicGrid}
    {ℱ 𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin 2 → ℝ))))
    (hℱ : ∀ T ∈ ℱ, IsDyadicRect 𝒟 T) (h𝒢 : 𝒢 ⊆ ℱ)
    {R : Set (Fin 2 → ℝ)} (hRℱ : R ∈ ℱ) (hR_not : R ∉ 𝒢) :
    R ∩ rectShadow 𝒢 ⊆
      (R ∩ rectShadow (dirStripSubfamily1 𝒢 R)) ∪ (R ∩ rectShadow (dirStripSubfamily2 𝒢 R)) := by
  intro x ⟨hxR, hx𝒢⟩
  obtain ⟨S, hS𝒢, hxS⟩ := mem_rectShadow_iff.mp hx𝒢
  have hSℱ : S ∈ ℱ := h𝒢 hS𝒢
  have hRS_ne : R ≠ S := fun heq ↦ hR_not (heq ▸ hS𝒢)
  have hR_rect : IsDyadicRect 𝒟 R := hℱ R hRℱ
  have hS_rect : IsDyadicRect 𝒟 S := hℱ S hSℱ
  have hne : (S ∩ R).Nonempty := ⟨x, hxS, hxR⟩
  rcases (𝒟 0).intervals_nested_or_disjoint
    (proj0_mem_intervals_of_isDyadicRect hS_rect)
    (proj0_mem_intervals_of_isDyadicRect hR_rect) with h0sub | h0sup | h0disj
  · exact Or.inl ⟨hxR, mem_rectShadow_iff.mpr
      ⟨S, mem_dirStripSubfamily1_iff.mpr ⟨hS𝒢, hne, h0sub⟩, hxS⟩⟩
  · have h1sub : ((fun y : Fin 2 → ℝ ↦ y 1) '' S) ⊆ ((fun y : Fin 2 → ℝ ↦ y 1) '' R) := by
      rcases (𝒟 1).intervals_nested_or_disjoint
        (proj1_mem_intervals_of_isDyadicRect hS_rect)
        (proj1_mem_intervals_of_isDyadicRect hR_rect) with h1sub | h1sup | h1disj
      · exact h1sub
      · exact absurd ((subset_iff_proj_of_isDyadicRect hR_rect hS_rect).mpr ⟨h0sup, h1sup⟩)
          (hantichain hRℱ hSℱ hRS_ne)
      · exact absurd (mem_image_of_mem _ hxR)
          (Set.disjoint_left.mp h1disj (mem_image_of_mem _ hxS))
    exact Or.inr ⟨hxR, mem_rectShadow_iff.mpr
      ⟨S, mem_dirStripSubfamily2_iff.mpr ⟨hS𝒢, hne, h1sub⟩, hxS⟩⟩
  · exact absurd (mem_image_of_mem _ hxR)
      (Set.disjoint_left.mp h0disj (mem_image_of_mem _ hxS))

/-- At least one of the two directional strip subfamilies captures at least `volume R / 4` of `R`
whenever `volume R / 2 ≤ volume (R ∩ rectShadow 𝒢)`. -/
theorem volume_inter_dirStripSubfamily_ge_quarter {𝒟 : Fin 2 → DyadicGrid}
    {ℱ 𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin 2 → ℝ))))
    (hℱ : ∀ T ∈ ℱ, IsDyadicRect 𝒟 T) (h𝒢 : 𝒢 ⊆ ℱ)
    {R : Set (Fin 2 → ℝ)} (hRℱ : R ∈ ℱ) (hR_not : R ∉ 𝒢)
    (hcov : volume R / 2 ≤ volume (R ∩ rectShadow 𝒢)) :
    volume R / 4 ≤ volume (R ∩ rectShadow (dirStripSubfamily1 𝒢 R)) ∨
      volume R / 4 ≤ volume (R ∩ rectShadow (dirStripSubfamily2 𝒢 R)) := by
  by_contra hlt
  push Not at hlt
  have hsum_lt :
      volume (R ∩ rectShadow (dirStripSubfamily1 𝒢 R)) +
          volume (R ∩ rectShadow (dirStripSubfamily2 𝒢 R)) <
        volume R / 4 + volume R / 4 :=
    ENNReal.add_lt_add hlt.1 hlt.2
  have hhalves : volume R / 4 + volume R / 4 = volume R / 2 := by
    rw [show volume R / 4 = (volume R / 2) / 2 by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        show (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ by
          rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (ENNReal.natCast_ne_top 2))]
          norm_num]
      ring]
    exact ENNReal.add_halves (volume R / 2)
  have hsub := inter_rectShadow_subset_dirStripSubfamily hantichain hℱ h𝒢 hRℱ hR_not
  have hle : volume (R ∩ rectShadow 𝒢) ≤
      volume (R ∩ rectShadow (dirStripSubfamily1 𝒢 R)) +
        volume (R ∩ rectShadow (dirStripSubfamily2 𝒢 R)) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  exact (hcov.trans hle).not_gt (hhalves ▸ hsum_lt)

private lemma quarter_le_dyadicMaximal1D_proj0_of_dirStrip {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 𝒢₁ : Finset (Set (Fin 2 → ℝ))} (h𝒢₁ : 𝒢₁ ⊆ 𝒢)
    (h𝒢₁_rect : ∀ S ∈ 𝒢₁, IsDyadicRect 𝒟 S)
    {R : Set (Fin 2 → ℝ)} (hR : IsDyadicRect 𝒟 R)
    (hspan : ∀ S ∈ 𝒢₁, ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S))
    (hcov : volume R / 4 ≤ volume (R ∩ rectShadow 𝒢₁))
    {x : Fin 2 → ℝ} (hxR : x ∈ R) :
    (1 / 4 : ℝ≥0∞) ≤
      dyadicMaximal1D (𝒟 0)
        (fun s ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, x 1]) (x 0) := by
  set I₀ : Set ℝ := (fun z : Fin 2 → ℝ ↦ z 0) '' R
  set I₁ : Set ℝ := (fun z : Fin 2 → ℝ ↦ z 1) '' R
  set U₀ : Set ℝ := I₀ ∩ ⋃ S ∈ 𝒢₁, ((fun z : Fin 2 → ℝ ↦ z 0) '' S)
  have hprod : R ∩ rectShadow 𝒢₁ = Set.univ.pi ![U₀, I₁] := by
    ext z
    simp only [mem_inter_iff, mem_rectShadow_iff, mem_pi_two_iff, U₀, I₀, I₁, mem_iUnion,
      exists_prop]
    rw [mem_iff_proj_of_isDyadicRect hR]
    constructor
    · rintro ⟨⟨hz0, hz1⟩, S, hS, hzS⟩
      exact ⟨⟨hz0, S, hS, mem_image_of_mem _ hzS⟩, hz1⟩
    · rintro ⟨⟨hz0, S, hS, hzS0⟩, hz1⟩
      refine ⟨⟨hz0, hz1⟩, S, hS, ?_⟩
      exact (mem_iff_proj_of_isDyadicRect (h𝒢₁_rect S hS)).mpr ⟨hzS0, hspan S hS hz1⟩
  have hvol_eq : volume (R ∩ rectShadow 𝒢₁) = volume U₀ * volume I₁ := by
    rw [hprod, volume_pi_two]
  have hR_vol : volume R = volume I₀ * volume I₁ := volume_eq_mul_proj_of_isDyadicRect hR
  have hdiv_eq : volume R / 4 = (volume I₀ / 4) * volume I₁ := by
    rw [hR_vol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  have hU₀_ge : volume I₀ / 4 ≤ volume U₀ := by
    rw [hdiv_eq, hvol_eq] at hcov
    exact (ENNReal.mul_le_mul_iff_left (volume_proj1_pos_of_isDyadicRect hR).ne'
      (volume_proj1_ne_top_of_isDyadicRect hR)).mp hcov
  set f₁ : ℝ → ℝ := fun s ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, x 1]
  have hx1 : x 1 ∈ I₁ := ((mem_iff_proj_of_isDyadicRect hR).mp hxR).2
  have hU₀_meas : MeasurableSet U₀ :=
    ((𝒟 0).isInterval1D_of_mem_intervals
      (proj0_mem_intervals_of_isDyadicRect hR)).measurableSet.inter
      (MeasurableSet.biUnion 𝒢₁.countable_toSet fun S hS ↦
        ((𝒟 0).isInterval1D_of_mem_intervals
          (proj0_mem_intervals_of_isDyadicRect (h𝒢₁_rect S hS))).measurableSet)
  have hint_ge : volume U₀ ≤ ∫⁻ s in I₀, ‖f₁ s‖ₑ ∂volume := by
    calc
      volume U₀ = ∫⁻ _ in U₀, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ s in U₀, ‖f₁ s‖ₑ ∂volume := by
          refine setLIntegral_mono' hU₀_meas fun s hs ↦ ?_
          simp only [U₀, mem_inter_iff, mem_iUnion, exists_prop] at hs
          obtain ⟨_, S, hS, hsS0⟩ := hs
          have hmem : ![s, x 1] ∈ S :=
            (mem_iff_proj_of_isDyadicRect (h𝒢₁_rect S hS)).mpr ⟨hsS0, hspan S hS hx1⟩
          have hsh : ![s, x 1] ∈ rectShadow 𝒢 :=
            mem_rectShadow_iff.mpr ⟨S, h𝒢₁ hS, hmem⟩
          simp [f₁, Set.indicator_of_mem hsh]
      _ ≤ ∫⁻ s in I₀, ‖f₁ s‖ₑ ∂volume := lintegral_mono_set Set.inter_subset_left
  have havg_ge : (1 / 4 : ℝ≥0∞) ≤ ⨍⁻ s in I₀, ‖f₁ s‖ₑ ∂volume := by
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl (volume_proj0_pos_of_isDyadicRect hR).ne')
      (.inl (volume_proj0_ne_top_of_isDyadicRect hR)),
      show (1 / 4 : ℝ≥0∞) * volume I₀ = volume I₀ / 4 by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring]
    exact hU₀_ge.trans hint_ge
  exact havg_ge.trans (setLAverage_le_dyadicMaximal1D_of_mem_intervals f₁
    (proj0_mem_intervals_of_isDyadicRect hR) ((mem_iff_proj_of_isDyadicRect hR).mp hxR).1)

private lemma quarter_le_dyadicMaximal1D_proj1_of_dirStrip {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 𝒢₂ : Finset (Set (Fin 2 → ℝ))} (h𝒢₂ : 𝒢₂ ⊆ 𝒢)
    (h𝒢₂_rect : ∀ S ∈ 𝒢₂, IsDyadicRect 𝒟 S)
    {R : Set (Fin 2 → ℝ)} (hR : IsDyadicRect 𝒟 R)
    (hspan : ∀ S ∈ 𝒢₂, ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S))
    (hcov : volume R / 4 ≤ volume (R ∩ rectShadow 𝒢₂))
    {x : Fin 2 → ℝ} (hxR : x ∈ R) :
    (1 / 4 : ℝ≥0∞) ≤
      dyadicMaximal1D (𝒟 1)
        (fun t ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![x 0, t]) (x 1) := by
  set I₀ : Set ℝ := (fun z : Fin 2 → ℝ ↦ z 0) '' R
  set I₁ : Set ℝ := (fun z : Fin 2 → ℝ ↦ z 1) '' R
  set U₁ : Set ℝ := I₁ ∩ ⋃ S ∈ 𝒢₂, ((fun z : Fin 2 → ℝ ↦ z 1) '' S)
  have hprod : R ∩ rectShadow 𝒢₂ = Set.univ.pi ![I₀, U₁] := by
    ext z
    simp only [mem_inter_iff, mem_rectShadow_iff, mem_pi_two_iff, U₁, I₀, I₁, mem_iUnion,
      exists_prop]
    rw [mem_iff_proj_of_isDyadicRect hR]
    constructor
    · rintro ⟨⟨hz0, hz1⟩, S, hS, hzS⟩
      exact ⟨hz0, ⟨hz1, S, hS, mem_image_of_mem _ hzS⟩⟩
    · rintro ⟨hz0, ⟨hz1, S, hS, hzS1⟩⟩
      refine ⟨⟨hz0, hz1⟩, S, hS, ?_⟩
      exact (mem_iff_proj_of_isDyadicRect (h𝒢₂_rect S hS)).mpr ⟨hspan S hS hz0, hzS1⟩
  have hvol_eq : volume (R ∩ rectShadow 𝒢₂) = volume I₀ * volume U₁ := by
    rw [hprod, volume_pi_two]
  have hR_vol : volume R = volume I₀ * volume I₁ := volume_eq_mul_proj_of_isDyadicRect hR
  have hdiv_eq : volume R / 4 = volume I₀ * (volume I₁ / 4) := by
    rw [hR_vol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  have hU₁_ge : volume I₁ / 4 ≤ volume U₁ := by
    rw [hdiv_eq, hvol_eq] at hcov
    exact (ENNReal.mul_le_mul_iff_right (volume_proj0_pos_of_isDyadicRect hR).ne'
      (volume_proj0_ne_top_of_isDyadicRect hR)).mp hcov
  set f₂ : ℝ → ℝ := fun t ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![x 0, t]
  have hx0 : x 0 ∈ I₀ := ((mem_iff_proj_of_isDyadicRect hR).mp hxR).1
  have hU₁_meas : MeasurableSet U₁ :=
    ((𝒟 1).isInterval1D_of_mem_intervals
      (proj1_mem_intervals_of_isDyadicRect hR)).measurableSet.inter
      (MeasurableSet.biUnion 𝒢₂.countable_toSet fun S hS ↦
        ((𝒟 1).isInterval1D_of_mem_intervals
          (proj1_mem_intervals_of_isDyadicRect (h𝒢₂_rect S hS))).measurableSet)
  have hint_ge : volume U₁ ≤ ∫⁻ t in I₁, ‖f₂ t‖ₑ ∂volume := by
    calc
      volume U₁ = ∫⁻ _ in U₁, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ t in U₁, ‖f₂ t‖ₑ ∂volume := by
          refine setLIntegral_mono' hU₁_meas fun t ht ↦ ?_
          simp only [U₁, mem_inter_iff, mem_iUnion, exists_prop] at ht
          obtain ⟨_, S, hS, htS1⟩ := ht
          have hmem : ![x 0, t] ∈ S :=
            (mem_iff_proj_of_isDyadicRect (h𝒢₂_rect S hS)).mpr ⟨hspan S hS hx0, htS1⟩
          have hsh : ![x 0, t] ∈ rectShadow 𝒢 :=
            mem_rectShadow_iff.mpr ⟨S, h𝒢₂ hS, hmem⟩
          simp [f₂, Set.indicator_of_mem hsh]
      _ ≤ ∫⁻ t in I₁, ‖f₂ t‖ₑ ∂volume := lintegral_mono_set Set.inter_subset_left
  have havg_ge : (1 / 4 : ℝ≥0∞) ≤ ⨍⁻ t in I₁, ‖f₂ t‖ₑ ∂volume := by
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl (volume_proj1_pos_of_isDyadicRect hR).ne')
      (.inl (volume_proj1_ne_top_of_isDyadicRect hR)),
      show (1 / 4 : ℝ≥0∞) * volume I₁ = volume I₁ / 4 by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring]
    exact hU₁_ge.trans hint_ge
  exact havg_ge.trans (setLAverage_le_dyadicMaximal1D_of_mem_intervals f₂
    (proj1_mem_intervals_of_isDyadicRect hR) ((mem_iff_proj_of_isDyadicRect hR).mp hxR).2)

/-- **Directional strip maximal-function bound for variational selection.** If `ℰ` is a finite
family of two-dimensional dyadic rectangles and `𝒢 ⊆ maximalRects ℰ` captures at least half the
measure of every unselected element of `maximalRects ℰ`, then every point `x ∈ rectShadow ℰ`
belongs to `{M₁(1_{sh(𝒢)}) ≥ 1/4} ∪ {M₂(1_{sh(𝒢)}) ≥ 1/4}`. -/
theorem rectShadow_sdiff_subset_maximal_strip {𝒟 : Fin 2 → DyadicGrid}
    {ℰ 𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hℰ : ∀ R ∈ ℰ, IsDyadicRect 𝒟 R)
    (h𝒢 : 𝒢 ⊆ maximalRects ℰ)
    (hrem : ∀ R ∈ maximalRects ℰ, R ∉ 𝒢 → volume R / 2 ≤ volume (R ∩ rectShadow 𝒢))
    {x : Fin 2 → ℝ} (hx : x ∈ rectShadow ℰ) :
    (1 / 4 : ℝ≥0∞) ≤
      dyadicMaximal1D (𝒟 0)
        (fun s ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, x 1]) (x 0) ∨
    (1 / 4 : ℝ≥0∞) ≤
      dyadicMaximal1D (𝒟 1)
        (fun t ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![x 0, t]) (x 1) := by
  have hx_max : x ∈ rectShadow (maximalRects ℰ) := by
    rwa [rectShadow_maximalRects]
  obtain ⟨R, hR_max, hxR⟩ := mem_rectShadow_iff.mp hx_max
  have hmax_rect : ∀ T ∈ maximalRects ℰ, IsDyadicRect 𝒟 T := fun T hT ↦
    hℰ T (maximalRects_subset ℰ hT)
  have hR_rect : IsDyadicRect 𝒟 R := hmax_rect R hR_max
  by_cases hR𝒢 : R ∈ 𝒢
  · refine Or.inl ?_
    set I₀ : Set ℝ := (fun z : Fin 2 → ℝ ↦ z 0) '' R
    set f₁ : ℝ → ℝ := fun s ↦ (rectShadow 𝒢).indicator (1 : (Fin 2 → ℝ) → ℝ) ![s, x 1]
    have hx0 : x 0 ∈ I₀ := ((mem_iff_proj_of_isDyadicRect hR_rect).mp hxR).1
    have hx1 : x 1 ∈ ((fun z : Fin 2 → ℝ ↦ z 1) '' R) :=
      ((mem_iff_proj_of_isDyadicRect hR_rect).mp hxR).2
    have hI₀_meas : MeasurableSet I₀ :=
      ((𝒟 0).isInterval1D_of_mem_intervals
        (proj0_mem_intervals_of_isDyadicRect hR_rect)).measurableSet
    have havg : ⨍⁻ s in I₀, ‖f₁ s‖ₑ ∂volume = 1 := by
      rw [setLAverage_congr_fun hI₀_meas (g := fun _ ↦ (1 : ℝ≥0∞)) fun s hs ↦ ?_]
      · exact setLAverage_one (volume_proj0_pos_of_isDyadicRect hR_rect).ne'
          (volume_proj0_ne_top_of_isDyadicRect hR_rect)
      · have hmem : ![s, x 1] ∈ R := (mem_iff_proj_of_isDyadicRect hR_rect).mpr ⟨hs, hx1⟩
        simp [f₁, Set.indicator_of_mem (subset_rectShadow hR𝒢 hmem)]
    have hquarter : (1 / 4 : ℝ≥0∞) ≤ 1 := by norm_num
    exact hquarter.trans (havg ▸ setLAverage_le_dyadicMaximal1D_of_mem_intervals f₁
      (proj0_mem_intervals_of_isDyadicRect hR_rect) hx0)
  · rcases volume_inter_dirStripSubfamily_ge_quarter (isAntichain_maximalRects ℰ) hmax_rect h𝒢
      hR_max hR𝒢 (hrem R hR_max hR𝒢) with h1 | h2
    · exact Or.inl (quarter_le_dyadicMaximal1D_proj0_of_dirStrip
        (dirStripSubfamily1_subset 𝒢 R)
        (fun S hS ↦ hmax_rect S (h𝒢 (dirStripSubfamily1_subset 𝒢 R hS)))
        hR_rect
        (fun S hS ↦ proj1_subset_of_mem_dirStripSubfamily1 (isAntichain_maximalRects ℰ)
          hmax_rect h𝒢 hR_max hR𝒢 hS)
        h1 hxR)
    · exact Or.inr (quarter_le_dyadicMaximal1D_proj1_of_dirStrip
        (dirStripSubfamily2_subset 𝒢 R)
        (fun S hS ↦ hmax_rect S (h𝒢 (dirStripSubfamily2_subset 𝒢 R hS)))
        hR_rect
        (fun S hS ↦ proj0_subset_of_mem_dirStripSubfamily2 (isAntichain_maximalRects ℰ)
          hmax_rect h𝒢 hR_max hR𝒢 hS)
        h2 hxR)

end DirectionalStrips

/-! ### 3. Dyadic Rectangle Partial Order and Pairwise Intersections -/

section PairwiseIntersections

/-- Partial order `R ≼ S` on two-dimensional rectangles: `π₁(R) ⊆ π₁(S)` and `π₂(S) ⊆ π₂(R)`. -/
def dyadicRect2LE (R S : Set (Fin 2 → ℝ)) : Prop :=
  ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ∧
    ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' R)

theorem dyadicRect2LE_def (R S : Set (Fin 2 → ℝ)) :
    dyadicRect2LE R S =
      (((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ∧
        ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' R)) :=
  rfl

@[simp]
theorem dyadicRect2LE_iff {R S : Set (Fin 2 → ℝ)} :
    dyadicRect2LE R S ↔
      ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) ∧
        ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' R) :=
  Iff.rfl

/-- Reflexivity of `dyadicRect2LE`. -/
theorem dyadicRect2LE_refl (R : Set (Fin 2 → ℝ)) : dyadicRect2LE R R :=
  ⟨Subset.rfl, Subset.rfl⟩

/-- Transitivity of `dyadicRect2LE`. -/
theorem dyadicRect2LE.trans {R S T : Set (Fin 2 → ℝ)}
    (hRS : dyadicRect2LE R S) (hST : dyadicRect2LE S T) :
    dyadicRect2LE R T :=
  ⟨hRS.1.trans hST.1, hST.2.trans hRS.2⟩

/-- Antisymmetry of `dyadicRect2LE` on two-dimensional dyadic rectangles. -/
theorem dyadicRect2LE.antisymm_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid}
    {R S : Set (Fin 2 → ℝ)} (hR : IsDyadicRect 𝒟 R) (hS : IsDyadicRect 𝒟 S)
    (hRS : dyadicRect2LE R S) (hSR : dyadicRect2LE S R) :
    R = S :=
  Subset.antisymm ((subset_iff_proj_of_isDyadicRect hR hS).mpr ⟨hRS.1, hSR.2⟩)
    ((subset_iff_proj_of_isDyadicRect hS hR).mpr ⟨hSR.1, hRS.2⟩)

/-- Any two intersecting two-dimensional dyadic rectangles in an inclusion-antichain `ℱ` are
comparable under `dyadicRect2LE`. -/
theorem dyadicRect2LE_or_symm_of_isAntichain {𝒟 : Fin 2 → DyadicGrid}
    {ℱ : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin 2 → ℝ))))
    (hℱ : ∀ T ∈ ℱ, IsDyadicRect 𝒟 T)
    {R S : Set (Fin 2 → ℝ)} (hR : R ∈ ℱ) (hS : S ∈ ℱ) (hne : (R ∩ S).Nonempty) :
    dyadicRect2LE R S ∨ dyadicRect2LE S R := by
  obtain ⟨z, hzR, hzS⟩ := hne
  have hR_rect : IsDyadicRect 𝒟 R := hℱ R hR
  have hS_rect : IsDyadicRect 𝒟 S := hℱ S hS
  rcases (𝒟 0).intervals_nested_or_disjoint
    (proj0_mem_intervals_of_isDyadicRect hR_rect)
    (proj0_mem_intervals_of_isDyadicRect hS_rect) with h0sub | h0sup | h0disj
  · rcases (𝒟 1).intervals_nested_or_disjoint
      (proj1_mem_intervals_of_isDyadicRect hR_rect)
      (proj1_mem_intervals_of_isDyadicRect hS_rect) with h1sub | h1sup | h1disj
    · by_cases hRS_eq : R = S
      · subst hRS_eq
        exact Or.inl (dyadicRect2LE_refl R)
      · exact absurd ((subset_iff_proj_of_isDyadicRect hR_rect hS_rect).mpr ⟨h0sub, h1sub⟩)
          (hantichain hR hS hRS_eq)
    · exact Or.inl ⟨h0sub, h1sup⟩
    · exact absurd (mem_image_of_mem _ hzS)
        (Set.disjoint_left.mp h1disj (mem_image_of_mem _ hzR))
  · rcases (𝒟 1).intervals_nested_or_disjoint
      (proj1_mem_intervals_of_isDyadicRect hR_rect)
      (proj1_mem_intervals_of_isDyadicRect hS_rect) with h1sub | h1sup | h1disj
    · exact Or.inr ⟨h0sup, h1sub⟩
    · by_cases hSR_eq : S = R
      · subst hSR_eq
        exact Or.inr (dyadicRect2LE_refl S)
      · exact absurd ((subset_iff_proj_of_isDyadicRect hS_rect hR_rect).mpr ⟨h0sup, h1sup⟩)
          (hantichain hS hR hSR_eq)
    · exact absurd (mem_image_of_mem _ hzS)
        (Set.disjoint_left.mp h1disj (mem_image_of_mem _ hzR))
  · exact absurd (mem_image_of_mem _ hzS)
      (Set.disjoint_left.mp h0disj (mem_image_of_mem _ hzR))

private lemma inter_eq_pi_of_dyadicRect2LE {𝒟 : Fin 2 → DyadicGrid}
    {R S : Set (Fin 2 → ℝ)} (hR : IsDyadicRect 𝒟 R) (hS : IsDyadicRect 𝒟 S)
    (hRS : dyadicRect2LE R S) :
    R ∩ S = Set.univ.pi ![(fun x : Fin 2 → ℝ ↦ x 0) '' R, (fun x : Fin 2 → ℝ ↦ x 1) '' S] := by
  ext z
  simp only [mem_inter_iff, mem_pi_two_iff]
  rw [mem_iff_proj_of_isDyadicRect hR, mem_iff_proj_of_isDyadicRect hS]
  exact ⟨fun ⟨⟨hz0, _⟩, ⟨_, hz1⟩⟩ ↦ ⟨hz0, hz1⟩,
    fun ⟨hz0, hz1⟩ ↦ ⟨⟨hz0, hRS.2 hz1⟩, ⟨hRS.1 hz0, hz1⟩⟩⟩

/-- The first-direction neighbor family `ξ₁(R; ℱ) = {S ∈ ℱ \ {R} | π₁(R) ⊆ π₁(S)}`. -/
noncomputable def dirNeighbor1 (ℱ : Finset (Set (Fin 2 → ℝ)))
    (R : Set (Fin 2 → ℝ)) : Finset (Set (Fin 2 → ℝ)) := by
  classical
  exact (ℱ.erase R).filter fun S ↦
    ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S)

theorem dirNeighbor1_def (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirNeighbor1 ℱ R =
      (by
        classical
        exact (ℱ.erase R).filter fun S ↦
          ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S)) :=
  rfl

@[simp]
theorem mem_dirNeighbor1_iff {ℱ : Finset (Set (Fin 2 → ℝ))} {R S : Set (Fin 2 → ℝ)} :
    S ∈ dirNeighbor1 ℱ R ↔
      S ≠ R ∧ S ∈ ℱ ∧ ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' S) := by
  classical
  rw [dirNeighbor1_def, Finset.mem_filter, Finset.mem_erase, and_assoc]

/-- The second-direction neighbor family `ξ₂(R; ℱ) = {S ∈ ℱ \ {R} | π₂(R) ⊆ π₂(S)}`. -/
noncomputable def dirNeighbor2 (ℱ : Finset (Set (Fin 2 → ℝ)))
    (R : Set (Fin 2 → ℝ)) : Finset (Set (Fin 2 → ℝ)) := by
  classical
  exact (ℱ.erase R).filter fun S ↦
    ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S)

theorem dirNeighbor2_def (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirNeighbor2 ℱ R =
      (by
        classical
        exact (ℱ.erase R).filter fun S ↦
          ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S)) :=
  rfl

@[simp]
theorem mem_dirNeighbor2_iff {ℱ : Finset (Set (Fin 2 → ℝ))} {R S : Set (Fin 2 → ℝ)} :
    S ∈ dirNeighbor2 ℱ R ↔
      S ≠ R ∧ S ∈ ℱ ∧ ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S) := by
  classical
  rw [dirNeighbor2_def, Finset.mem_filter, Finset.mem_erase, and_assoc]

/-- The first-direction good part `E₁(R; ℱ) = R \ sh(ξ₁(R; ℱ))`. -/
noncomputable def dirGood1 (ℱ : Finset (Set (Fin 2 → ℝ)))
    (R : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  R \ rectShadow (dirNeighbor1 ℱ R)

theorem dirGood1_def (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirGood1 ℱ R = R \ rectShadow (dirNeighbor1 ℱ R) :=
  rfl

@[simp]
theorem mem_dirGood1_iff {ℱ : Finset (Set (Fin 2 → ℝ))} {R : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} :
    x ∈ dirGood1 ℱ R ↔ x ∈ R ∧ x ∉ rectShadow (dirNeighbor1 ℱ R) :=
  Iff.rfl

/-- `dirGood1 ℱ R` is contained in `R`. -/
theorem dirGood1_subset (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirGood1 ℱ R ⊆ R :=
  Set.sdiff_subset

/-- The second-direction good part `E₂(R; ℱ) = R \ sh(ξ₂(R; ℱ))`. -/
noncomputable def dirGood2 (ℱ : Finset (Set (Fin 2 → ℝ)))
    (R : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  R \ rectShadow (dirNeighbor2 ℱ R)

theorem dirGood2_def (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirGood2 ℱ R = R \ rectShadow (dirNeighbor2 ℱ R) :=
  rfl

@[simp]
theorem mem_dirGood2_iff {ℱ : Finset (Set (Fin 2 → ℝ))} {R : Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} :
    x ∈ dirGood2 ℱ R ↔ x ∈ R ∧ x ∉ rectShadow (dirNeighbor2 ℱ R) :=
  Iff.rfl

/-- `dirGood2 ℱ R` is contained in `R`. -/
theorem dirGood2_subset (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    dirGood2 ℱ R ⊆ R :=
  Set.sdiff_subset

/-- The pairwise good part `E(R, S) = E₂(R; ℱ) ∩ E₁(S; ℱ)` associated with an ordered pair
`(R, S)`. -/
noncomputable def pairGoodPart (ℱ : Finset (Set (Fin 2 → ℝ)))
    (R S : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  dirGood2 ℱ R ∩ dirGood1 ℱ S

theorem pairGoodPart_def (ℱ : Finset (Set (Fin 2 → ℝ))) (R S : Set (Fin 2 → ℝ)) :
    pairGoodPart ℱ R S = dirGood2 ℱ R ∩ dirGood1 ℱ S :=
  rfl

@[simp]
theorem mem_pairGoodPart_iff {ℱ : Finset (Set (Fin 2 → ℝ))} {R S : Set (Fin 2 → ℝ)}
    {x : Fin 2 → ℝ} :
    x ∈ pairGoodPart ℱ R S ↔ x ∈ dirGood2 ℱ R ∧ x ∈ dirGood1 ℱ S :=
  Iff.rfl

/-- `pairGoodPart ℱ R S` is contained in `R ∩ S`. -/
theorem pairGoodPart_subset_inter (ℱ : Finset (Set (Fin 2 → ℝ))) (R S : Set (Fin 2 → ℝ)) :
    pairGoodPart ℱ R S ⊆ R ∩ S :=
  Set.inter_subset_inter (dirGood2_subset ℱ R) (dirGood1_subset ℱ S)

private lemma sdiff_rectShadow_erase_subset_dirGood1 [DecidableEq (Set (Fin 2 → ℝ))]
    (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    R \ rectShadow (ℱ.erase R) ⊆ dirGood1 ℱ R := by
  refine Set.sdiff_subset_sdiff_right (rectShadow_mono fun S hS ↦ ?_)
  obtain ⟨hne, hSℱ, _⟩ := mem_dirNeighbor1_iff.mp hS
  exact Finset.mem_erase.mpr ⟨hne, hSℱ⟩

private lemma sdiff_rectShadow_erase_subset_dirGood2 [DecidableEq (Set (Fin 2 → ℝ))]
    (ℱ : Finset (Set (Fin 2 → ℝ))) (R : Set (Fin 2 → ℝ)) :
    R \ rectShadow (ℱ.erase R) ⊆ dirGood2 ℱ R := by
  refine Set.sdiff_subset_sdiff_right (rectShadow_mono fun S hS ↦ ?_)
  obtain ⟨hne, hSℱ, _⟩ := mem_dirNeighbor2_iff.mp hS
  exact Finset.mem_erase.mpr ⟨hne, hSℱ⟩

/-- **Cartesian factorization of directional good parts.** For `R, S ∈ 𝒢` with `dyadicRect2LE R S`
in a two-dimensional $(P_2)$ dyadic rectangle family `𝒢`, there exist subsets `F₁ ⊆ π₁(R)` and
`F₂ ⊆ π₂(S)` of at least half the one-dimensional Lebesgue measure of `π₁(R)` and `π₂(S)` such
that `dirGood2 𝒢 R = F₁ × π₂(R)`, `dirGood1 𝒢 S = π₁(S) × F₂`, and
`pairGoodPart 𝒢 R S = F₁ × F₂`. -/
theorem exists_prod_eq_pairGoodPart {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {R S : Set (Fin 2 → ℝ)} (hR : R ∈ 𝒢) (hS : S ∈ 𝒢) (hRS : dyadicRect2LE R S) :
    ∃ F₁ F₂ : Set ℝ,
      F₁ ⊆ ((fun x : Fin 2 → ℝ ↦ x 0) '' R) ∧
      F₂ ⊆ ((fun x : Fin 2 → ℝ ↦ x 1) '' S) ∧
      dirGood2 𝒢 R = Set.univ.pi ![F₁, (fun x : Fin 2 → ℝ ↦ x 1) '' R] ∧
      dirGood1 𝒢 S = Set.univ.pi ![(fun x : Fin 2 → ℝ ↦ x 0) '' S, F₂] ∧
      pairGoodPart 𝒢 R S = Set.univ.pi ![F₁, F₂] ∧
      volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) / 2 ≤ volume F₁ ∧
      volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S) / 2 ≤ volume F₂ := by
  classical
  have hR_rect : IsDyadicRect 𝒟 R := h𝒢 R hR
  have hS_rect : IsDyadicRect 𝒟 S := h𝒢 S hS
  set F₁ : Set ℝ :=
    ((fun x : Fin 2 → ℝ ↦ x 0) '' R) \
      ⋃ T ∈ dirNeighbor2 𝒢 R, ((fun x : Fin 2 → ℝ ↦ x 0) '' T)
  set F₂ : Set ℝ :=
    ((fun x : Fin 2 → ℝ ↦ x 1) '' S) \
      ⋃ T ∈ dirNeighbor1 𝒢 S, ((fun x : Fin 2 → ℝ ↦ x 1) '' T)
  have hdir2_eq : dirGood2 𝒢 R = Set.univ.pi ![F₁, (fun x : Fin 2 → ℝ ↦ x 1) '' R] := by
    ext z
    simp only [mem_dirGood2_iff, mem_pi_two_iff, F₁, Set.mem_sdiff, mem_iUnion, exists_prop,
      mem_rectShadow_iff]
    rw [mem_iff_proj_of_isDyadicRect hR_rect]
    constructor
    · rintro ⟨⟨hz0, hz1⟩, hnot⟩
      refine ⟨⟨hz0, fun ⟨T, hT, hzT0⟩ ↦ hnot ⟨T, hT, ?_⟩⟩, hz1⟩
      obtain ⟨_, hT𝒢, hproj1⟩ := mem_dirNeighbor2_iff.mp hT
      exact (mem_iff_proj_of_isDyadicRect (h𝒢 T hT𝒢)).mpr ⟨hzT0, hproj1 hz1⟩
    · rintro ⟨⟨hz0, hnot0⟩, hz1⟩
      refine ⟨⟨hz0, hz1⟩, fun ⟨T, hT, hzT⟩ ↦ hnot0 ⟨T, hT, mem_image_of_mem _ hzT⟩⟩
  have hdir1_eq : dirGood1 𝒢 S = Set.univ.pi ![(fun x : Fin 2 → ℝ ↦ x 0) '' S, F₂] := by
    ext z
    simp only [mem_dirGood1_iff, mem_pi_two_iff, F₂, Set.mem_sdiff, mem_iUnion, exists_prop,
      mem_rectShadow_iff]
    rw [mem_iff_proj_of_isDyadicRect hS_rect]
    constructor
    · rintro ⟨⟨hz0, hz1⟩, hnot⟩
      refine ⟨hz0, ⟨hz1, fun ⟨T, hT, hzT1⟩ ↦ hnot ⟨T, hT, ?_⟩⟩⟩
      obtain ⟨_, hT𝒢, hproj0⟩ := mem_dirNeighbor1_iff.mp hT
      exact (mem_iff_proj_of_isDyadicRect (h𝒢 T hT𝒢)).mpr ⟨hproj0 hz0, hzT1⟩
    · rintro ⟨hz0, ⟨hz1, hnot1⟩⟩
      refine ⟨⟨hz0, hz1⟩, fun ⟨T, hT, hzT⟩ ↦ hnot1 ⟨T, hT, mem_image_of_mem _ hzT⟩⟩
  have hpair_eq : pairGoodPart 𝒢 R S = Set.univ.pi ![F₁, F₂] := by
    ext z
    simp only [mem_pairGoodPart_iff, hdir2_eq, hdir1_eq, mem_pi_two_iff]
    exact ⟨fun ⟨⟨hz0, _⟩, ⟨_, hz1⟩⟩ ↦ ⟨hz0, hz1⟩,
      fun ⟨hz0, hz1⟩ ↦ ⟨⟨hz0, hRS.2 hz1.1⟩, ⟨hRS.1 hz0.1, hz1⟩⟩⟩
  have hF₁_ge : volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) / 2 ≤ volume F₁ := by
    have hR_half : volume R / 2 ≤ volume (dirGood2 𝒢 R) :=
      (hP2.volume_diff_rectShadow_erase_ge hR (fun T hT ↦ (h𝒢 T hT).measurableSet)
        hR_rect.volume_ne_top).trans (measure_mono (sdiff_rectShadow_erase_subset_dirGood2 𝒢 R))
    rw [volume_eq_mul_proj_of_isDyadicRect hR_rect, hdir2_eq, volume_pi_two,
      ENNReal.div_eq_inv_mul] at hR_half
    have hR_half' :
        (2⁻¹ * volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R)) *
            volume ((fun x : Fin 2 → ℝ ↦ x 1) '' R) ≤
          volume F₁ * volume ((fun x : Fin 2 → ℝ ↦ x 1) '' R) := by
      rwa [mul_assoc]
    rw [ENNReal.div_eq_inv_mul]
    exact (ENNReal.mul_le_mul_iff_left (volume_proj1_pos_of_isDyadicRect hR_rect).ne'
      (volume_proj1_ne_top_of_isDyadicRect hR_rect)).mp hR_half'
  have hF₂_ge : volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S) / 2 ≤ volume F₂ := by
    have hS_half : volume S / 2 ≤ volume (dirGood1 𝒢 S) :=
      (hP2.volume_diff_rectShadow_erase_ge hS (fun T hT ↦ (h𝒢 T hT).measurableSet)
        hS_rect.volume_ne_top).trans (measure_mono (sdiff_rectShadow_erase_subset_dirGood1 𝒢 S))
    rw [volume_eq_mul_proj_of_isDyadicRect hS_rect, hdir1_eq, volume_pi_two,
      ENNReal.div_eq_inv_mul] at hS_half
    have hS_half' :
        volume ((fun x : Fin 2 → ℝ ↦ x 0) '' S) *
            (2⁻¹ * volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S)) ≤
          volume ((fun x : Fin 2 → ℝ ↦ x 0) '' S) * volume F₂ := by
      calc
        volume ((fun x : Fin 2 → ℝ ↦ x 0) '' S) *
            (2⁻¹ * volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S))
          = 2⁻¹ * (volume ((fun x : Fin 2 → ℝ ↦ x 0) '' S) *
              volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S)) := by ring
        _ ≤ volume ((fun x : Fin 2 → ℝ ↦ x 0) '' S) * volume F₂ := hS_half
    rw [ENNReal.div_eq_inv_mul]
    exact (ENNReal.mul_le_mul_iff_right (volume_proj0_pos_of_isDyadicRect hS_rect).ne'
      (volume_proj0_ne_top_of_isDyadicRect hS_rect)).mp hS_half'
  exact ⟨F₁, F₂, Set.sdiff_subset, Set.sdiff_subset, hdir2_eq, hdir1_eq, hpair_eq,
    hF₁_ge, hF₂_ge⟩

/-- **Large hiding spot for pairwise intersections.** For any
`R, S ∈ 𝒢` with `dyadicRect2LE R S` in a two-dimensional $(P_2)$ dyadic rectangle family `𝒢`,
`volume (R ∩ S) / 4 ≤ volume (pairGoodPart 𝒢 R S)`. -/
theorem volume_pairGoodPart_ge_quarter {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {R S : Set (Fin 2 → ℝ)} (hR : R ∈ 𝒢) (hS : S ∈ 𝒢) (hRS : dyadicRect2LE R S) :
    volume (R ∩ S) / 4 ≤ volume (pairGoodPart 𝒢 R S) := by
  obtain ⟨F₁, F₂, _, _, _, _, hpair_eq, hF₁_ge, hF₂_ge⟩ :=
    exists_prod_eq_pairGoodPart hP2 h𝒢 hR hS hRS
  have hR_rect : IsDyadicRect 𝒟 R := h𝒢 R hR
  have hS_rect : IsDyadicRect 𝒟 S := h𝒢 S hS
  have hinter_vol :
      volume (R ∩ S) =
        volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) * volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S) := by
    rw [inter_eq_pi_of_dyadicRect2LE hR_rect hS_rect hRS, volume_pi_two]
  rw [hinter_vol, hpair_eq, volume_pi_two]
  calc
    (volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) * volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S)) / 4
      = (volume ((fun x : Fin 2 → ℝ ↦ x 0) '' R) / 2) *
          (volume ((fun x : Fin 2 → ℝ ↦ x 1) '' S) / 2) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          show (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ by
            rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (ENNReal.natCast_ne_top 2))]
            norm_num]
        ring
    _ ≤ volume F₁ * volume F₂ := mul_le_mul' hF₁_ge hF₂_ge

private lemma exists_least_greatest_chain_of_antichain {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (𝒢 : Set (Set (Fin 2 → ℝ))))
    (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {z : Fin 2 → ℝ} (hz : z ∈ rectShadow 𝒢) :
    ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢, z ∈ P ∧ z ∈ Q ∧
      ∀ T ∈ 𝒢, z ∈ T → dyadicRect2LE P T ∧ dyadicRect2LE T Q := by
  classical
  set 𝒢z : Finset (Set (Fin 2 → ℝ)) := 𝒢.filter fun T ↦ z ∈ T
  have h𝒢z_ne : 𝒢z.Nonempty := by
    obtain ⟨T, hT, hzT⟩ := mem_rectShadow_iff.mp hz
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hzT⟩⟩
  have hcomp : ∀ T₁ ∈ 𝒢z, ∀ T₂ ∈ 𝒢z, dyadicRect2LE T₁ T₂ ∨ dyadicRect2LE T₂ T₁ := by
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨hT₁𝒢, hzT₁⟩ := Finset.mem_filter.mp hT₁
    obtain ⟨hT₂𝒢, hzT₂⟩ := Finset.mem_filter.mp hT₂
    exact dyadicRect2LE_or_symm_of_isAntichain hantichain h𝒢 hT₁𝒢 hT₂𝒢 ⟨z, hzT₁, hzT₂⟩
  have hex_least : ∀ (A : Finset (Set (Fin 2 → ℝ))), A.Nonempty →
      (∀ T₁ ∈ A, ∀ T₂ ∈ A, dyadicRect2LE T₁ T₂ ∨ dyadicRect2LE T₂ T₁) →
      ∃ P ∈ A, ∀ T ∈ A, dyadicRect2LE P T := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro hAne
      simp at hAne
    | insert a s ha ih =>
      intro _ hcompA
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · refine ⟨a, Finset.mem_singleton_self a, fun T hT ↦ ?_⟩
        rw [Finset.mem_singleton.mp hT]
        exact dyadicRect2LE_refl a
      · obtain ⟨P₀, hP₀s, hP₀_min⟩ := ih hsne fun T₁ hT₁ T₂ hT₂ ↦
          hcompA T₁ (Finset.mem_insert_of_mem hT₁) T₂ (Finset.mem_insert_of_mem hT₂)
        rcases hcompA a (Finset.mem_insert_self a s) P₀ (Finset.mem_insert_of_mem hP₀s) with
          haP₀ | hP₀a
        · refine ⟨a, Finset.mem_insert_self a s, fun T hT ↦ ?_⟩
          rcases Finset.mem_insert.mp hT with hTa | hTs
          · rw [hTa]
            exact dyadicRect2LE_refl a
          · exact haP₀.trans (hP₀_min T hTs)
        · refine ⟨P₀, Finset.mem_insert_of_mem hP₀s, fun T hT ↦ ?_⟩
          rcases Finset.mem_insert.mp hT with hTa | hTs
          · rw [hTa]
            exact hP₀a
          · exact hP₀_min T hTs
  have hex_greatest : ∀ (A : Finset (Set (Fin 2 → ℝ))), A.Nonempty →
      (∀ T₁ ∈ A, ∀ T₂ ∈ A, dyadicRect2LE T₁ T₂ ∨ dyadicRect2LE T₂ T₁) →
      ∃ Q ∈ A, ∀ T ∈ A, dyadicRect2LE T Q := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro hAne
      simp at hAne
    | insert a s ha ih =>
      intro _ hcompA
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · refine ⟨a, Finset.mem_singleton_self a, fun T hT ↦ ?_⟩
        rw [Finset.mem_singleton.mp hT]
        exact dyadicRect2LE_refl a
      · obtain ⟨Q₀, hQ₀s, hQ₀_max⟩ := ih hsne fun T₁ hT₁ T₂ hT₂ ↦
          hcompA T₁ (Finset.mem_insert_of_mem hT₁) T₂ (Finset.mem_insert_of_mem hT₂)
        rcases hcompA a (Finset.mem_insert_self a s) Q₀ (Finset.mem_insert_of_mem hQ₀s) with
          haQ₀ | hQ₀a
        · refine ⟨Q₀, Finset.mem_insert_of_mem hQ₀s, fun T hT ↦ ?_⟩
          rcases Finset.mem_insert.mp hT with hTa | hTs
          · rw [hTa]
            exact haQ₀
          · exact hQ₀_max T hTs
        · refine ⟨a, Finset.mem_insert_self a s, fun T hT ↦ ?_⟩
          rcases Finset.mem_insert.mp hT with hTa | hTs
          · rw [hTa]
            exact dyadicRect2LE_refl a
          · exact (hQ₀_max T hTs).trans hQ₀a
  obtain ⟨P, hP_mem, hP_min⟩ := hex_least 𝒢z h𝒢z_ne hcomp
  obtain ⟨Q, hQ_mem, hQ_max⟩ := hex_greatest 𝒢z h𝒢z_ne hcomp
  obtain ⟨hP𝒢, hzP⟩ := Finset.mem_filter.mp hP_mem
  obtain ⟨hQ𝒢, hzQ⟩ := Finset.mem_filter.mp hQ_mem
  refine ⟨P, hP𝒢, Q, hQ𝒢, hzP, hzQ, fun T hT𝒢 hzT ↦ ?_⟩
  have hT_mem : T ∈ 𝒢z := Finset.mem_filter.mpr ⟨hT𝒢, hzT⟩
  exact ⟨hP_min T hT_mem, hQ_max T hT_mem⟩

private lemma mem_pairGoodPart_iff_eq_least_greatest {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hantichain : IsAntichain (· ⊆ ·) (𝒢 : Set (Set (Fin 2 → ℝ))))
    (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {z : Fin 2 → ℝ} {P₀ Q₀ : Set (Fin 2 → ℝ)}
    (hP₀ : P₀ ∈ 𝒢) (hQ₀ : Q₀ ∈ 𝒢) (hzP₀ : z ∈ P₀) (hzQ₀ : z ∈ Q₀)
    (hbound : ∀ T ∈ 𝒢, z ∈ T → dyadicRect2LE P₀ T ∧ dyadicRect2LE T Q₀)
    {P Q : Set (Fin 2 → ℝ)} (hP : P ∈ 𝒢) (hQ : Q ∈ 𝒢) :
    z ∈ pairGoodPart 𝒢 P Q ↔ P = P₀ ∧ Q = Q₀ := by
  have hdir2 : z ∈ dirGood2 𝒢 P ↔ P = P₀ := by
    constructor
    · rintro ⟨hzP, hnot⟩
      by_contra hne
      have hle : dyadicRect2LE P₀ P := (hbound P hP hzP).1
      have hmem2 : P₀ ∈ dirNeighbor2 𝒢 P :=
        mem_dirNeighbor2_iff.mpr ⟨Ne.symm hne, hP₀, hle.2⟩
      exact hnot (mem_rectShadow_iff.mpr ⟨P₀, hmem2, hzP₀⟩)
    · intro hPP₀
      rw [hPP₀]
      refine ⟨hzP₀, fun hsh ↦ ?_⟩
      obtain ⟨U, hU2, hzU⟩ := mem_rectShadow_iff.mp hsh
      obtain ⟨hne, hU𝒢, hproj1⟩ := mem_dirNeighbor2_iff.mp hU2
      have hle : dyadicRect2LE P₀ U := (hbound U hU𝒢 hzU).1
      exact absurd ((subset_iff_proj_of_isDyadicRect (h𝒢 P₀ hP₀) (h𝒢 U hU𝒢)).mpr ⟨hle.1, hproj1⟩)
        (hantichain hP₀ hU𝒢 hne.symm)
  have hdir1 : z ∈ dirGood1 𝒢 Q ↔ Q = Q₀ := by
    constructor
    · rintro ⟨hzQ, hnot⟩
      by_contra hne
      have hle : dyadicRect2LE Q Q₀ := (hbound Q hQ hzQ).2
      have hmem1 : Q₀ ∈ dirNeighbor1 𝒢 Q :=
        mem_dirNeighbor1_iff.mpr ⟨Ne.symm hne, hQ₀, hle.1⟩
      exact hnot (mem_rectShadow_iff.mpr ⟨Q₀, hmem1, hzQ₀⟩)
    · intro hQQ₀
      rw [hQQ₀]
      refine ⟨hzQ₀, fun hsh ↦ ?_⟩
      obtain ⟨U, hU1, hzU⟩ := mem_rectShadow_iff.mp hsh
      obtain ⟨hne, hU𝒢, hproj0⟩ := mem_dirNeighbor1_iff.mp hU1
      have hle : dyadicRect2LE U Q₀ := (hbound U hU𝒢 hzU).2
      exact absurd ((subset_iff_proj_of_isDyadicRect (h𝒢 Q₀ hQ₀) (h𝒢 U hU𝒢)).mpr ⟨hproj0, hle.2⟩)
        (hantichain hQ₀ hU𝒢 hne.symm)
  rw [mem_pairGoodPart_iff, hdir2, hdir1]

/-- **Pairwise disjointness of `pairGoodPart`.** For a finite $(P_2)$ collection `𝒢` of
two-dimensional dyadic rectangles, the sets `pairGoodPart 𝒢 p.1 p.2` indexed by ordered pairs
`p ∈ 𝒢 ×ˢ 𝒢` with `dyadicRect2LE p.1 p.2` are pairwise disjoint. -/
theorem pairGoodPart_pairwiseDisjoint {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T) :
    (let _ := Classical.decPred fun p : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦
      dyadicRect2LE p.1 p.2
     (((𝒢 ×ˢ 𝒢).filter fun p ↦ dyadicRect2LE p.1 p.2 :
         Finset (Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ))) :
       Set (Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ))).PairwiseDisjoint
       fun p ↦ pairGoodPart 𝒢 p.1 p.2) := by
  classical
  have hantichain := hP2.isAntichain_of_isDyadicRect h𝒢
  intro _ p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  have hz_sh : z ∈ rectShadow 𝒢 :=
    mem_rectShadow_iff.mpr ⟨p₁.1, hp₁.1.1, (dirGood2_subset 𝒢 p₁.1) hz₁.1⟩
  obtain ⟨P₀, hP₀, Q₀, hQ₀, hzP₀, hzQ₀, hbound⟩ :=
    exists_least_greatest_chain_of_antichain hantichain h𝒢 hz_sh
  have heq₁ := (mem_pairGoodPart_iff_eq_least_greatest hantichain h𝒢 hP₀ hQ₀ hzP₀ hzQ₀ hbound
    hp₁.1.1 hp₁.1.2).mp hz₁
  have heq₂ := (mem_pairGoodPart_iff_eq_least_greatest hantichain h𝒢 hP₀ hQ₀ hzP₀ hzQ₀ hbound
    hp₂.1.1 hp₂.1.2).mp hz₂
  exact hne (Prod.ext (heq₁.1.trans heq₂.1.symm) (heq₁.2.trans heq₂.2.symm))

/-- **Full shadow covering by `pairGoodPart`.** For a finite $(P_2)$ collection `𝒢` of
two-dimensional dyadic rectangles, the union of `pairGoodPart 𝒢 p.1 p.2` over all ordered pairs
`p ∈ 𝒢 ×ˢ 𝒢` with `dyadicRect2LE p.1 p.2` equals `rectShadow 𝒢`. -/
theorem biUnion_pairGoodPart_eq_rectShadow {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T) :
    (let _ := Classical.decPred fun p : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦
      dyadicRect2LE p.1 p.2
     ⋃ p ∈ (𝒢 ×ˢ 𝒢).filter (fun p ↦ dyadicRect2LE p.1 p.2), pairGoodPart 𝒢 p.1 p.2) =
      rectShadow 𝒢 := by
  classical
  have hantichain := hP2.isAntichain_of_isDyadicRect h𝒢
  ext z
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_product, exists_prop]
  constructor
  · rintro ⟨p, ⟨⟨hp1, _⟩, _⟩, hzp⟩
    exact mem_rectShadow_iff.mpr ⟨p.1, hp1, (dirGood2_subset 𝒢 p.1) hzp.1⟩
  · intro hz
    obtain ⟨P₀, hP₀, Q₀, hQ₀, hzP₀, hzQ₀, hbound⟩ :=
      exists_least_greatest_chain_of_antichain hantichain h𝒢 hz
    have hPQ : dyadicRect2LE P₀ Q₀ := (hbound Q₀ hQ₀ hzQ₀).1
    refine ⟨(P₀, Q₀), ⟨⟨hP₀, hQ₀⟩, hPQ⟩, ?_⟩
    exact (mem_pairGoodPart_iff_eq_least_greatest hantichain h𝒢 hP₀ hQ₀ hzP₀ hzQ₀ hbound
      hP₀ hQ₀).mpr ⟨rfl, rfl⟩

/-- **`1 / 4`-sparsity of pairwise intersections.** For a finite $(P_2)$ collection `𝒢` of
two-dimensional dyadic rectangles, the collection
`𝒢^∧ = {R ∩ S | (R, S) ∈ 𝒢 ×ˢ 𝒢, dyadicRect2LE R S}` is `1 / 4`-sparse with respect to Lebesgue
measure. -/
theorem isEtaSparse_pairwiseIntersections {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T) :
    let _ := Classical.decEq (Set (Fin 2 → ℝ))
    let _ := Classical.decPred fun p : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦
      dyadicRect2LE p.1 p.2
    IsEtaSparse volume (1 / 4)
      (((𝒢 ×ˢ 𝒢).filter fun p ↦ dyadicRect2LE p.1 p.2).image fun p ↦ p.1 ∩ p.2) := by
  classical
  set 𝒢tri : Finset (Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ)) :=
    (𝒢 ×ˢ 𝒢).filter fun p ↦ dyadicRect2LE p.1 p.2
  set 𝒢inter : Finset (Set (Fin 2 → ℝ)) := 𝒢tri.image fun p ↦ p.1 ∩ p.2
  have hdisj_tri := pairGoodPart_pairwiseDisjoint hP2 h𝒢
  have hex : ∀ K ∈ 𝒢inter, ∃ p ∈ 𝒢tri, p.1 ∩ p.2 = K := fun K hK ↦ Finset.mem_image.mp hK
  let witness : Set (Fin 2 → ℝ) → Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) := fun K ↦
    if hK : K ∈ 𝒢inter then Classical.choose (hex K hK) else (∅, ∅)
  have hwitness_spec : ∀ {K : Set (Fin 2 → ℝ)} (hK : K ∈ 𝒢inter),
      witness K ∈ 𝒢tri ∧ (witness K).1 ∩ (witness K).2 = K := by
    intro K hK
    have hspec := Classical.choose_spec (hex K hK)
    simpa only [witness, hK, ↓reduceDIte] using hspec
  refine ⟨fun K ↦ pairGoodPart 𝒢 (witness K).1 (witness K).2, ?_, fun K hK ↦ ?_⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨hp₁, heq₁⟩ := hwitness_spec hK₁
    obtain ⟨hp₂, heq₂⟩ := hwitness_spec hK₂
    have hp_ne : witness K₁ ≠ witness K₂ := fun hp ↦ hne (heq₁.symm.trans (hp ▸ heq₂))
    exact hdisj_tri hp₁ hp₂ hp_ne
  · obtain ⟨hp, heq⟩ := hwitness_spec hK
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨h1𝒢, h2𝒢⟩ := Finset.mem_product.mp hp'.1
    have hmeas : MeasurableSet (pairGoodPart 𝒢 (witness K).1 (witness K).2) := by
      rw [pairGoodPart_def, dirGood2_def, dirGood1_def]
      exact ((h𝒢 _ h1𝒢).measurableSet.diff
        (measurableSet_rectShadow fun T hT ↦
          (h𝒢 T (mem_dirNeighbor2_iff.mp hT).2.1).measurableSet)).inter
        ((h𝒢 _ h2𝒢).measurableSet.diff
          (measurableSet_rectShadow fun T hT ↦
            (h𝒢 T (mem_dirNeighbor1_iff.mp hT).2.1).measurableSet))
    refine ⟨hmeas, ?_, ?_⟩
    · calc
        pairGoodPart 𝒢 (witness K).1 (witness K).2 ⊆ (witness K).1 ∩ (witness K).2 :=
          pairGoodPart_subset_inter 𝒢 _ _
        _ = K := heq
    · rw [one_div, mul_comm, ← div_eq_mul_inv]
      conv_lhs => rw [← heq]
      exact volume_pairGoodPart_ge_quarter hP2 h𝒢 h1𝒢 h2𝒢 hp'.2

/-- **Exact partition of pairwise intersections.** For any `R, S ∈ 𝒢` with
`dyadicRect2LE R S` in a two-dimensional $(P_2)$ dyadic rectangle family `𝒢`,
`R ∩ S = ⋃ p ∈ (𝒢 ×ˢ 𝒢).filter (fun p ↦ dyadicRect2LE p.1 R ∧ dyadicRect2LE R S ∧
dyadicRect2LE S p.2), pairGoodPart 𝒢 p.1 p.2`. -/
theorem inter_eq_biUnion_pairGoodPart {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {R S : Set (Fin 2 → ℝ)} (hR : R ∈ 𝒢) (hS : S ∈ 𝒢) (hRS : dyadicRect2LE R S) :
    R ∩ S =
      (let _ := Classical.decPred fun p : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦
        dyadicRect2LE p.1 R ∧ dyadicRect2LE R S ∧ dyadicRect2LE S p.2
       ⋃ p ∈ (𝒢 ×ˢ 𝒢).filter
         (fun p ↦ dyadicRect2LE p.1 R ∧ dyadicRect2LE R S ∧ dyadicRect2LE S p.2),
         pairGoodPart 𝒢 p.1 p.2) := by
  classical
  have hantichain := hP2.isAntichain_of_isDyadicRect h𝒢
  have hR_rect : IsDyadicRect 𝒟 R := h𝒢 R hR
  have hS_rect : IsDyadicRect 𝒟 S := h𝒢 S hS
  ext z
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_product, exists_prop]
  constructor
  · rintro ⟨hzR, hzS⟩
    have hz_sh : z ∈ rectShadow 𝒢 := mem_rectShadow_iff.mpr ⟨R, hR, hzR⟩
    obtain ⟨P₀, hP₀, Q₀, hQ₀, hzP₀, hzQ₀, hbound⟩ :=
      exists_least_greatest_chain_of_antichain hantichain h𝒢 hz_sh
    refine ⟨(P₀, Q₀), ⟨⟨hP₀, hQ₀⟩, (hbound R hR hzR).1, hRS, (hbound S hS hzS).2⟩, ?_⟩
    exact (mem_pairGoodPart_iff_eq_least_greatest hantichain h𝒢 hP₀ hQ₀ hzP₀ hzQ₀ hbound
      hP₀ hQ₀).mpr ⟨rfl, rfl⟩
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hPR, _, hSQ⟩, hzp⟩
    have hP_rect : IsDyadicRect 𝒟 p.1 := h𝒢 p.1 hp1
    have hQ_rect : IsDyadicRect 𝒟 p.2 := h𝒢 p.2 hp2
    have hPQ_inter : z ∈ p.1 ∩ p.2 := pairGoodPart_subset_inter 𝒢 p.1 p.2 hzp
    have hz0 : z 0 ∈ ((fun x : Fin 2 → ℝ ↦ x 0) '' R) :=
      hPR.1 (((mem_iff_proj_of_isDyadicRect hP_rect).mp hPQ_inter.1).1)
    have hz1 : z 1 ∈ ((fun x : Fin 2 → ℝ ↦ x 1) '' S) :=
      hSQ.2 (((mem_iff_proj_of_isDyadicRect hQ_rect).mp hPQ_inter.2).2)
    rw [inter_eq_pi_of_dyadicRect2LE hR_rect hS_rect hRS, mem_pi_two_iff]
    exact ⟨hz0, hz1⟩

end PairwiseIntersections

/-! ### 4. Concrete Two-Dimensional Crossing-Rectangles Benchmark -/

section Benchmarks

/-- **Concrete two-dimensional benchmark:** on the crossing standard dyadic rectangles
`R = [0, 1) × [0, 4)` and `S = [0, 4) × [0, 1)`, `{R, S}` is a $(P_2)$ dyadic rectangle family
with `dyadicRect2LE R S`, `dirGood2 {R, S} R = R`, `dirGood1 {R, S} S = S`,
`pairGoodPart {R, S} R S = R ∩ S`, `pairGoodPart {R, S} R R = R \ S`,
`pairGoodPart {R, S} S S = S \ R`, and `volume (R ∩ S) / 4 ≤ volume (pairGoodPart {R, S} R S)`. -/
theorem crossingDyadicRects_pairGoodPart_benchmark :
    let _ := Classical.decEq (Set (Fin 2 → ℝ))
    let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
    let R : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 4]
    let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 4, Ico 0 1]
    let 𝒢 : Finset (Set (Fin 2 → ℝ)) := {R, S}
    IsDyadicRect 𝒟 R ∧ IsDyadicRect 𝒟 S ∧
      IsP2Family volume 𝒢 ∧
      dyadicRect2LE R S ∧ ¬ dyadicRect2LE S R ∧
      dirGood2 𝒢 R = R ∧ dirGood1 𝒢 S = S ∧
      pairGoodPart 𝒢 R S = R ∩ S ∧
      pairGoodPart 𝒢 R R = R \ S ∧ pairGoodPart 𝒢 S S = S \ R ∧
      volume (R ∩ S) / 4 ≤ volume (pairGoodPart 𝒢 R S) := by
  classical
  let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
  let R : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 4]
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 4, Ico 0 1]
  let 𝒢 : Finset (Set (Fin 2 → ℝ)) := {R, S}
  have hI01 : Ico (0 : ℝ) 1 = DyadicGrid.standard.interval 0 0 := by
    rw [DyadicGrid.interval_def, DyadicGrid.standard_origin]
    norm_num
  have hI04 : Ico (0 : ℝ) 4 = DyadicGrid.standard.interval 2 0 := by
    rw [DyadicGrid.interval_def, DyadicGrid.standard_origin]
    norm_num
  have hR_rect : IsDyadicRect 𝒟 R := by
    refine isDyadicRect_two_iff_intervals.mpr ⟨Ico 0 1, Ico 0 4, ?_, ?_, rfl⟩
    · rw [hI01]
      exact DyadicGrid.standard.interval_mem_intervals 0 0
    · rw [hI04]
      exact DyadicGrid.standard.interval_mem_intervals 2 0
  have hS_rect : IsDyadicRect 𝒟 S := by
    refine isDyadicRect_two_iff_intervals.mpr ⟨Ico 0 4, Ico 0 1, ?_, ?_, rfl⟩
    · rw [hI04]
      exact DyadicGrid.standard.interval_mem_intervals 2 0
    · rw [hI01]
      exact DyadicGrid.standard.interval_mem_intervals 0 0
  have hprojR0 : ((fun x : Fin 2 → ℝ ↦ x 0) '' R) = Ico 0 1 :=
    proj0_pi_two ⟨0, by norm_num⟩
  have hprojR1 : ((fun x : Fin 2 → ℝ ↦ x 1) '' R) = Ico 0 4 :=
    proj1_pi_two ⟨0, by norm_num⟩
  have hprojS0 : ((fun x : Fin 2 → ℝ ↦ x 0) '' S) = Ico 0 4 :=
    proj0_pi_two ⟨0, by norm_num⟩
  have hprojS1 : ((fun x : Fin 2 → ℝ ↦ x 1) '' S) = Ico 0 1 :=
    proj1_pi_two ⟨0, by norm_num⟩
  have hRS_le : dyadicRect2LE R S := by
    rw [dyadicRect2LE_iff, hprojR0, hprojS0, hprojS1, hprojR1]
    exact ⟨Ico_subset_Ico_right (by norm_num), Ico_subset_Ico_right (by norm_num)⟩
  have hnot_SR : ¬ dyadicRect2LE S R := by
    intro hSR
    rw [dyadicRect2LE_iff, hprojS0, hprojR0] at hSR
    have h2 : (2 : ℝ) ∈ Ico (0 : ℝ) 1 := hSR.1 ⟨by norm_num, by norm_num⟩
    norm_num at h2
  have hRS_ne : R ≠ S := fun heq ↦ hnot_SR (heq ▸ hRS_le)
  have heraseR : 𝒢.erase R = {S} := by
    ext T
    simp only [𝒢, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hRS_ne.symm, Or.inr h⟩⟩
  have heraseS : 𝒢.erase S = {R} := by
    ext T
    simp only [𝒢, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hRS_ne, Or.inl h⟩⟩
  have hvolR : volume R = 4 := by
    rw [show R = Set.univ.pi ![Ico (0 : ℝ) 1, Ico 0 4] from rfl, volume_pi_two,
      Real.volume_Ico, Real.volume_Ico]
    norm_num
  have hvolS : volume S = 4 := by
    rw [show S = Set.univ.pi ![Ico (0 : ℝ) 4, Ico 0 1] from rfl, volume_pi_two,
      Real.volume_Ico, Real.volume_Ico]
    norm_num
  have hinter_eq : R ∩ S = Set.univ.pi ![Ico 0 1, Ico 0 1] := by
    rw [inter_eq_pi_of_dyadicRect2LE hR_rect hS_rect hRS_le, hprojR0, hprojS1]
  have hvol_inter : volume (R ∩ S) = 1 := by
    rw [hinter_eq, volume_pi_two, Real.volume_Ico]
    norm_num
  have hhalf4 : (1 : ℝ≥0∞) ≤ (4 : ℝ≥0∞) / 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_cancel_right two_ne_zero (ENNReal.natCast_ne_top 2)]
    norm_num
  have hP2 : IsP2Family volume 𝒢 := by
    rw [isP2Family_iff]
    intro T hT
    simp only [𝒢, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with hTR | hTS
    · rw [hTR, heraseR, rectShadow_singleton, hvol_inter, hvolR]
      exact hhalf4
    · rw [hTS, heraseS, rectShadow_singleton, Set.inter_comm, hvol_inter, hvolS]
      exact hhalf4
  have hnb2R : dirNeighbor2 𝒢 R = ∅ := by
    ext T
    simp only [mem_dirNeighbor2_iff, 𝒢, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    intro hne hT hsub
    rcases hT with hTR | hTS
    · exact hne hTR
    · rw [hTS, hprojR1, hprojS1] at hsub
      have h2 : (2 : ℝ) ∈ Ico (0 : ℝ) 1 := hsub ⟨by norm_num, by norm_num⟩
      norm_num at h2
  have hnb1S : dirNeighbor1 𝒢 S = ∅ := by
    ext T
    simp only [mem_dirNeighbor1_iff, 𝒢, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    intro hne hT hsub
    rcases hT with hTR | hTS
    · rw [hTR, hprojS0, hprojR0] at hsub
      have h2 : (2 : ℝ) ∈ Ico (0 : ℝ) 1 := hsub ⟨by norm_num, by norm_num⟩
      norm_num at h2
    · exact hne hTS
  have hnb1R : dirNeighbor1 𝒢 R = {S} := by
    ext T
    simp only [mem_dirNeighbor1_iff, 𝒢, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hTR | hTS, _⟩
      · exact absurd hTR hne
      · exact hTS
    · intro hTS
      rw [hTS]
      refine ⟨hRS_ne.symm, Or.inr rfl, ?_⟩
      rw [hprojR0, hprojS0]
      exact Ico_subset_Ico_right (by norm_num)
  have hnb2S : dirNeighbor2 𝒢 S = {R} := by
    ext T
    simp only [mem_dirNeighbor2_iff, 𝒢, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hTR | hTS, _⟩
      · exact hTR
      · exact absurd hTS hne
    · intro hTR
      rw [hTR]
      refine ⟨hRS_ne, Or.inl rfl, ?_⟩
      rw [hprojS1, hprojR1]
      exact Ico_subset_Ico_right (by norm_num)
  have hgood2R : dirGood2 𝒢 R = R := by
    rw [dirGood2_def, hnb2R, rectShadow_empty, Set.sdiff_empty]
  have hgood1S : dirGood1 𝒢 S = S := by
    rw [dirGood1_def, hnb1S, rectShadow_empty, Set.sdiff_empty]
  have hgood1R : dirGood1 𝒢 R = R \ S := by
    rw [dirGood1_def, hnb1R, rectShadow_singleton]
  have hgood2S : dirGood2 𝒢 S = S \ R := by
    rw [dirGood2_def, hnb2S, rectShadow_singleton]
  have hpairRS : pairGoodPart 𝒢 R S = R ∩ S := by
    rw [pairGoodPart_def, hgood2R, hgood1S]
  have hpairRR : pairGoodPart 𝒢 R R = R \ S := by
    rw [pairGoodPart_def, hgood2R, hgood1R]
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hxR, hxS⟩ ↦ ⟨hxR, hxR, hxS⟩⟩
  have hpairSS : pairGoodPart 𝒢 S S = S \ R := by
    rw [pairGoodPart_def, hgood2S, hgood1S]
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hxS, hxR⟩ ↦ ⟨⟨hxS, hxR⟩, hxS⟩⟩
  have h𝒢_rect : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T := by
    intro T hT
    simp only [𝒢, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with hTR | hTS
    · exact hTR ▸ hR_rect
    · exact hTS ▸ hS_rect
  exact ⟨hR_rect, hS_rect, hP2, hRS_le, hnot_SR, hgood2R, hgood1S, hpairRS, hpairRR, hpairSS,
    volume_pairGoodPart_ge_quarter hP2 h𝒢_rect (Finset.mem_insert_self R {S})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self S)) hRS_le⟩

end Benchmarks

end Papers.arxiv_2609_17246
