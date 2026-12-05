module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18692.SpectralExampleHelpers
public import Papers.arxiv_2607_18692.SpectralPersistence

/-!
# Example 6.1: Persistent Baseline — Same Barcode, Different Spectrum

Formalization of Example 6.1 (*Persistent baseline: same barcode, different spectrum*) in Section 6
("Experiments") of Chen and Wilcox (*Geometry-Induced Hodge Stars on Rips and Dowker--Rips
Complexes*, `arXiv:2607.18692`).

The planar four-point clouds `X_path = {(0,0), (1,0), (2,0), (3,0)}` and
`X_star = {(0,0), (1,0), (-1/2, √3/2), (-1/2, -√3/2)}` share the exact same `H_0` persistence
barcode across all scales `ε ≥ 0` (four components for `0 ≤ ε < 1`, one component for `1 ≤ ε`,
with identical persistence-map ranks for every `0 ≤ ε₁ ≤ ε₂`). At Rips scale `ε = 1.05`, both
complexes have `7` simplices (`4` vertices, `3` edges, `0` triangles) and `β₀ = 1, β₁ = 0`, yet
their `L_0` spectra under `identityStar` are distinct:
`{0, 2 - √2, 2, 2 + √2}` (`≈ {0, 0.586, 2, 3.414}`) versus `{0, 1, 1, 4}`.

## Main declarations

- **Point clouds and Rips complexes**: `pathPts`, `starPts`, `pathRips`, `starRips`.
- **Faces and Betti numbers at `ε = 1.05`**: `mem_pathRips_iff`, `mem_starRips_iff`,
  `isEmpty_pathRips_cell_two`, `isEmpty_starRips_cell_two`, `pathRips_faceCount_zero`,
  `pathRips_faceCount_one`, `pathRips_faceCount_two`, `pathRips_total_simplices`,
  `starRips_faceCount_zero`, `starRips_faceCount_one`, `starRips_faceCount_two`,
  `starRips_total_simplices`, `pathRips_bettiNumber_zero`, `pathRips_bettiNumber_one`,
  `starRips_bettiNumber_zero`, `starRips_bettiNumber_one`.
- **Identical `H_0` persistence across all scales `ε ≥ 0`**:
  `bettiNumber_zero_pathPts_of_lt_one`, `bettiNumber_zero_starPts_of_lt_one`,
  `bettiNumber_zero_pathPts_of_one_le`, `bettiNumber_zero_starPts_of_one_le`,
  `bettiNumber_zero_pathPts_eq_starPts`, `surjective_inducedSimplicialHomologyMap_zero`,
  `finrank_range_inducedSimplicialHomologyMap_zero`, `pathPts_persistence_rank_eq_starPts`.
- **Exact `L_0` spectra, certified bounds, and separation**: `pathRips_laplacianEigenvalues`,
  `pathRips_eigenvalue_one_bounds`, `pathRips_eigenvalue_three_bounds`,
  `starRips_laplacianEigenvalues`, `firstNonzeroEigenvalue_pathRips`,
  `firstNonzeroEigenvalue_starRips`, `firstNonzeroEigenvalue_pathRips_lt_starRips`,
  `spectrum_sym_pathRips_ne_starRips`, `spectrum_chain_pathRips_ne_starRips`.

## Source correspondence

- `paper_hodge_star.tex`, Section 6, Example 6.1 (*Persistent baseline: same barcode, different
  spectrum*).
-/

public section

noncomputable section

open Filter Polynomial Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_18692.Examples

open AbstractSimplicialComplex

/-! ### 1. Point clouds and pairwise Euclidean distances -/

section PointClouds

/-- The four-point path cloud `X_path = {(0,0), (1,0), (2,0), (3,0)}` in `ℝ²`. -/
def pathPts : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => r2Pt 0 0
  | 1 => r2Pt 1 0
  | 2 => r2Pt 2 0
  | 3 => r2Pt 3 0

/-- Definitional equation for `pathPts`. -/
theorem pathPts_def :
    pathPts = fun i : Fin 4 ↦ match i with
      | 0 => r2Pt 0 0 | 1 => r2Pt 1 0 | 2 => r2Pt 2 0 | 3 => r2Pt 3 0 := by rfl

@[simp, grind =] theorem pathPts_zero : pathPts 0 = r2Pt 0 0 := by rfl
@[simp, grind =] theorem pathPts_one : pathPts 1 = r2Pt 1 0 := by rfl
@[simp, grind =] theorem pathPts_two : pathPts 2 = r2Pt 2 0 := by rfl
@[simp, grind =] theorem pathPts_three : pathPts 3 = r2Pt 3 0 := by rfl

/-- The four-point star cloud `X_star = {(0,0), (1,0), (-1/2, √3/2), (-1/2, -√3/2)}` in `ℝ²`. -/
def starPts : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => r2Pt 0 0
  | 1 => r2Pt 1 0
  | 2 => r2Pt (-(1 / 2)) (Real.sqrt 3 / 2)
  | 3 => r2Pt (-(1 / 2)) (-(Real.sqrt 3 / 2))

/-- Definitional equation for `starPts`. -/
theorem starPts_def :
    starPts = fun i : Fin 4 ↦ match i with
      | 0 => r2Pt 0 0 | 1 => r2Pt 1 0
      | 2 => r2Pt (-(1 / 2)) (Real.sqrt 3 / 2)
      | 3 => r2Pt (-(1 / 2)) (-(Real.sqrt 3 / 2)) := by rfl

@[simp, grind =] theorem starPts_zero : starPts 0 = r2Pt 0 0 := by rfl
@[simp, grind =] theorem starPts_one : starPts 1 = r2Pt 1 0 := by rfl
@[simp, grind =] theorem starPts_two : starPts 2 = r2Pt (-(1 / 2)) (Real.sqrt 3 / 2) := by rfl
@[simp, grind =] theorem starPts_three : starPts 3 = r2Pt (-(1 / 2)) (-(Real.sqrt 3 / 2)) := by rfl

/-- Exact squared Euclidean distance formula for pairs in `pathPts`. -/
theorem dist_sq_pathPts (i j : Fin 4) :
    dist (pathPts i) (pathPts j) ^ 2 = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by
  fin_cases i <;> fin_cases j <;> simp [dist_sq_r2Pt]

/-- Exact squared Euclidean distance formula for pairs in `starPts`: `0` on the diagonal, `1` on
spokes incident to vertex `0`, and `3` between distinct outer leaves. -/
theorem dist_sq_starPts (i j : Fin 4) :
    dist (starPts i) (starPts j) ^ 2 =
      if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [dist_sq_r2Pt] <;> nlinarith

/-- Pairwise threshold characterization for `pathPts` at `ε = 105 / 100`. -/
theorem dist_pathPts_le_105_iff (i j : Fin 4) :
    dist (pathPts i) (pathPts j) ≤ 105 / 100 ↔ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1 := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_pathPts]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Pairwise threshold characterization for `starPts` at `ε = 105 / 100`. -/
theorem dist_starPts_le_105_iff (i j : Fin 4) :
    dist (starPts i) (starPts j) ≤ 105 / 100 ↔ i = j ∨ i = 0 ∨ j = 0 := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num), dist_sq_starPts]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

end PointClouds

/-! ### 2. Vietoris--Rips complexes at `ε = 1.05`, face counts, and Betti numbers -/

section ComplexesAt105

/-- Closed Vietoris--Rips complex of `pathPts` at scale `ε = 105 / 100`. -/
def pathRips : AbstractSimplicialComplex (Fin 4) := closedVietorisRips pathPts (105 / 100)

/-- Definitional equation for `pathRips`. -/
theorem pathRips_def : pathRips = closedVietorisRips pathPts (105 / 100) := by rfl

/-- Closed Vietoris--Rips complex of `starPts` at scale `ε = 105 / 100`. -/
def starRips : AbstractSimplicialComplex (Fin 4) := closedVietorisRips starPts (105 / 100)

/-- Definitional equation for `starRips`. -/
theorem starRips_def : starRips = closedVietorisRips starPts (105 / 100) := by rfl

/-- Exact simplex characterization for `pathRips`: the `4` vertices and `3` path edges
`{0, 1}`, `{1, 2}`, `{2, 3}`. -/
theorem mem_pathRips_iff (σ : Finset (Fin 4)) :
    σ ∈ pathRips ↔
      σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} ∨
        σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3} := by
  rw [pathRips_def, mem_closedVietorisRips_iff (by norm_num)]
  simp_rw [dist_pathPts_le_105_iff]
  decide +revert

/-- Exact simplex characterization for `starRips`: the `4` vertices and `3` star edges
`{0, 1}`, `{0, 2}`, `{0, 3}`. -/
theorem mem_starRips_iff (σ : Finset (Fin 4)) :
    σ ∈ starRips ↔
      σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} ∨
        σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {0, 3} := by
  rw [starRips_def, mem_closedVietorisRips_iff (by norm_num)]
  simp_rw [dist_starPts_le_105_iff]
  decide +revert

/-- Every simplex of `pathRips` has cardinality at most `2`. -/
theorem pathRips_card_le_two {σ : Finset (Fin 4)} (hσ : σ ∈ pathRips) : σ.card ≤ 2 := by
  rw [mem_pathRips_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every simplex of `starRips` has cardinality at most `2`. -/
theorem starRips_card_le_two {σ : Finset (Fin 4)} (hσ : σ ∈ starRips) : σ.card ≤ 2 := by
  rw [mem_starRips_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `pathRips` has no `2`-simplices (triangles). -/
theorem isEmpty_pathRips_cell_two : IsEmpty (pathRips.RealizationCell 2) :=
  ⟨fun c ↦ by have h := pathRips_card_le_two c.1.2; have hc := c.2; omega⟩

/-- `starRips` has no `2`-simplices (triangles). -/
theorem isEmpty_starRips_cell_two : IsEmpty (starRips.RealizationCell 2) :=
  ⟨fun c ↦ by have h := starRips_card_le_two c.1.2; have hc := c.2; omega⟩

private def fin4VertEquiv (K : AbstractSimplicialComplex (Fin 4)) :
    Fin 4 ≃ K.RealizationCell 0 where
  toFun := RealizationCell.vertex K
  invFun c := c.vertexEmbedding 0
  left_inv i := by simp
  right_inv c := c.eq_vertex.symm

/-- Explicit vertex enumeration `Fin 4 ≃ pathRips.RealizationCell 0`. -/
def pathVertEquiv : Fin 4 ≃ pathRips.RealizationCell 0 := fin4VertEquiv pathRips

@[simp] theorem pathVertEquiv_apply (i : Fin 4) :
    pathVertEquiv i = RealizationCell.vertex pathRips i := by rfl

/-- Explicit vertex enumeration `Fin 4 ≃ starRips.RealizationCell 0`. -/
def starVertEquiv : Fin 4 ≃ starRips.RealizationCell 0 := fin4VertEquiv starRips

@[simp] theorem starVertEquiv_apply (i : Fin 4) :
    starVertEquiv i = RealizationCell.vertex starRips i := by rfl

/-- `Fintype` instance on `pathRips.RealizationCell 0` induced by `pathVertEquiv`. -/
instance instFintypePathRipsCell0 : Fintype (pathRips.RealizationCell 0) :=
  Fintype.ofEquiv (Fin 4) pathVertEquiv

/-- `DecidableEq` instance on `pathRips.RealizationCell 0` induced by `pathVertEquiv`. -/
instance instDecidableEqPathRipsCell0 : DecidableEq (pathRips.RealizationCell 0) :=
  pathVertEquiv.symm.decidableEq

/-- `Fintype` instance on `starRips.RealizationCell 0` induced by `starVertEquiv`. -/
instance instFintypeStarRipsCell0 : Fintype (starRips.RealizationCell 0) :=
  Fintype.ofEquiv (Fin 4) starVertEquiv

/-- `DecidableEq` instance on `starRips.RealizationCell 0` induced by `starVertEquiv`. -/
instance instDecidableEqStarRipsCell0 : DecidableEq (starRips.RealizationCell 0) :=
  starVertEquiv.symm.decidableEq

private def pathEdgeCell : Fin 3 → pathRips.RealizationCell 1
  | 0 => mkCell pathRips 1 {0, 1} ((mem_pathRips_iff _).mpr (by simp)) (by decide)
  | 1 => mkCell pathRips 1 {1, 2} ((mem_pathRips_iff _).mpr (by simp)) (by decide)
  | 2 => mkCell pathRips 1 {2, 3} ((mem_pathRips_iff _).mpr (by simp)) (by decide)

/-- Edge enumeration `Fin 3 ≃ pathRips.RealizationCell 1` ordering `{0,1}, {1,2}, {2,3}`. -/
def pathEdgeEquiv : Fin 3 ≃ pathRips.RealizationCell 1 where
  toFun := pathEdgeCell
  invFun c := if c.1.1 = {0, 1} then 0 else if c.1.1 = {1, 2} then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv c := by
    have hmem := (mem_pathRips_iff c.1.1).mp c.1.2
    have hcard : c.1.1.card = 2 := c.2
    rcases hmem with h | h | h | h | h | h | h
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exact RealizationCell.ext (by dsimp only; rw [h]; decide)
    · exact RealizationCell.ext (by dsimp only; rw [h]; decide)
    · exact RealizationCell.ext (by dsimp only; rw [h]; decide)

private def starEdgeCell : Fin 3 → starRips.RealizationCell 1
  | 0 => mkCell starRips 1 {0, 1} ((mem_starRips_iff _).mpr (by simp)) (by decide)
  | 1 => mkCell starRips 1 {0, 2} ((mem_starRips_iff _).mpr (by simp)) (by decide)
  | 2 => mkCell starRips 1 {0, 3} ((mem_starRips_iff _).mpr (by simp)) (by decide)

/-- Edge enumeration `Fin 3 ≃ starRips.RealizationCell 1` ordering `{0,1}, {0,2}, {0,3}`. -/
def starEdgeEquiv : Fin 3 ≃ starRips.RealizationCell 1 where
  toFun := starEdgeCell
  invFun c := if c.1.1 = {0, 1} then 0 else if c.1.1 = {0, 2} then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv c := by
    have hmem := (mem_starRips_iff c.1.1).mp c.1.2
    have hcard : c.1.1.card = 2 := c.2
    rcases hmem with h | h | h | h | h | h | h
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exfalso; rw [h] at hcard; exact absurd hcard (by decide)
    · exact RealizationCell.ext (by dsimp only; rw [h]; decide)
    · exact RealizationCell.ext (by dsimp only; rw [h]; decide)
    · exact RealizationCell.ext (by dsimp only; rw [h]; decide)

/-- `pathRips` has `4` vertices. -/
theorem pathRips_faceCount_zero : pathRips.faceCount 0 = 4 :=
  faceCount_eq_card_equiv pathRips pathVertEquiv

/-- `pathRips` has `3` edges. -/
theorem pathRips_faceCount_one : pathRips.faceCount 1 = 3 :=
  faceCount_eq_card_equiv pathRips pathEdgeEquiv

/-- `pathRips` has `0` triangles. -/
theorem pathRips_faceCount_two : pathRips.faceCount 2 = 0 := by
  have := isEmpty_pathRips_cell_two
  exact faceCount_eq_card_equiv pathRips (Equiv.equivOfIsEmpty (Fin 0) _)

/-- `pathRips` has `7` simplices in total (`4` vertices, `3` edges, `0` triangles). -/
theorem pathRips_total_simplices :
    pathRips.faceCount 0 + pathRips.faceCount 1 + pathRips.faceCount 2 = 7 := by
  rw [pathRips_faceCount_zero, pathRips_faceCount_one, pathRips_faceCount_two]

/-- `starRips` has `4` vertices. -/
theorem starRips_faceCount_zero : starRips.faceCount 0 = 4 :=
  faceCount_eq_card_equiv starRips starVertEquiv

/-- `starRips` has `3` edges. -/
theorem starRips_faceCount_one : starRips.faceCount 1 = 3 :=
  faceCount_eq_card_equiv starRips starEdgeEquiv

/-- `starRips` has `0` triangles. -/
theorem starRips_faceCount_two : starRips.faceCount 2 = 0 := by
  have := isEmpty_starRips_cell_two
  exact faceCount_eq_card_equiv starRips (Equiv.equivOfIsEmpty (Fin 0) _)

/-- `starRips` has `7` simplices in total (`4` vertices, `3` edges, `0` triangles). -/
theorem starRips_total_simplices :
    starRips.faceCount 0 + starRips.faceCount 1 + starRips.faceCount 2 = 7 := by
  rw [starRips_faceCount_zero, starRips_faceCount_one, starRips_faceCount_two]

private theorem bettiNumber_zero_of_path_edges {K : AbstractSimplicialComplex (Fin 4)}
    (h01 : ({0, 1} : Finset (Fin 4)) ∈ K) (h12 : ({1, 2} : Finset (Fin 4)) ∈ K)
    (h23 : ({2, 3} : Finset (Fin 4)) ∈ K) : K.bettiNumber ℝ 0 = 1 := by
  refine bettiNumber_zero_eq_one_of_spans_sub (0 : Fin 4) fun w ↦ ?_
  have e10 := vertex_sub_mem_range_boundary_zero (K := K) (u := (1 : Fin 4)) (v := 0) (by decide)
    (by rwa [Finset.pair_comm])
  have e21 := vertex_sub_mem_range_boundary_zero (K := K) (u := (2 : Fin 4)) (v := 1) (by decide)
    (by rwa [Finset.pair_comm])
  have e32 := vertex_sub_mem_range_boundary_zero (K := K) (u := (3 : Fin 4)) (v := 2) (by decide)
    (by rwa [Finset.pair_comm])
  match w with
  | 0 => rw [sub_self]; exact Submodule.zero_mem _
  | 1 => exact e10
  | 2 => simpa only [sub_add_sub_cancel] using Submodule.add_mem _ e21 e10
  | 3 => simpa only [sub_add_sub_cancel] using Submodule.add_mem _ (Submodule.add_mem _ e32 e21) e10

private theorem bettiNumber_zero_of_star_edges {K : AbstractSimplicialComplex (Fin 4)}
    (h01 : ({0, 1} : Finset (Fin 4)) ∈ K) (h02 : ({0, 2} : Finset (Fin 4)) ∈ K)
    (h03 : ({0, 3} : Finset (Fin 4)) ∈ K) : K.bettiNumber ℝ 0 = 1 := by
  refine bettiNumber_zero_eq_one_of_spans_sub (0 : Fin 4) fun w ↦ ?_
  fin_cases w
  · change Finsupp.single (RealizationCell.vertex K 0) (1 : ℝ) -
      Finsupp.single (RealizationCell.vertex K 0) 1 ∈ _
    rw [sub_self]; exact Submodule.zero_mem _
  · exact vertex_sub_mem_range_boundary_zero (by decide) (by rwa [Finset.pair_comm])
  · exact vertex_sub_mem_range_boundary_zero (by decide) (by rwa [Finset.pair_comm])
  · exact vertex_sub_mem_range_boundary_zero (by decide) (by rwa [Finset.pair_comm])

/-- At `ε = 1.05`, `pathRips` is connected: `β₀(pathRips; ℝ) = 1`. -/
theorem pathRips_bettiNumber_zero : pathRips.bettiNumber ℝ 0 = 1 :=
  bettiNumber_zero_of_path_edges
    ((mem_pathRips_iff _).mpr (by simp))
    ((mem_pathRips_iff _).mpr (by simp))
    ((mem_pathRips_iff _).mpr (by simp))

/-- At `ε = 1.05`, `pathRips` is acyclic: `β₁(pathRips; ℝ) = 0`. -/
theorem pathRips_bettiNumber_one : pathRips.bettiNumber ℝ 1 = 0 := by
  have he := bettiNumber_one_eq_of_card_le_two (K := pathRips)
    (fun _ h ↦ pathRips_card_le_two h) (Set.toFinite _)
  rw [pathRips_faceCount_zero, pathRips_faceCount_one, pathRips_bettiNumber_zero] at he
  omega

/-- At `ε = 1.05`, `starRips` is connected: `β₀(starRips; ℝ) = 1`. -/
theorem starRips_bettiNumber_zero : starRips.bettiNumber ℝ 0 = 1 :=
  bettiNumber_zero_of_star_edges
    ((mem_starRips_iff _).mpr (by simp))
    ((mem_starRips_iff _).mpr (by simp))
    ((mem_starRips_iff _).mpr (by simp))

/-- At `ε = 1.05`, `starRips` is acyclic: `β₁(starRips; ℝ) = 0`. -/
theorem starRips_bettiNumber_one : starRips.bettiNumber ℝ 1 = 0 := by
  have he := bettiNumber_one_eq_of_card_le_two (K := starRips)
    (fun _ h ↦ starRips_card_le_two h) (Set.toFinite _)
  rw [starRips_faceCount_zero, starRips_faceCount_one, starRips_bettiNumber_zero] at he
  omega

end ComplexesAt105

/-! ### 3. Identical `H_0` persistence barcode across all scales `ε ≥ 0` -/

section ZeroPersistence

private lemma isEmpty_fin4_one_of_dist_sq_ge_one {x : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ a b : Fin 4, a ≠ b → 1 ≤ dist (x a) (x b) ^ 2) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    IsEmpty ((closedVietorisRips x ε).RealizationCell 1) := by
  refine ⟨fun c ↦ ?_⟩
  have hmem := (mem_closedVietorisRips_iff h0).mp c.1.2
  have h01 : c.vertexEmbedding 0 ≠ c.vertexEmbedding 1 :=
    (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne
  have hdist := hmem.2 (c.vertexEmbedding 0) (c.vertexEmbedding_mem 0)
    (c.vertexEmbedding 1) (c.vertexEmbedding_mem 1)
  have hsq : dist (x (c.vertexEmbedding 0)) (x (c.vertexEmbedding 1)) ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ dist_nonneg h0).mpr hdist
  have hge := hmin _ _ h01
  nlinarith

/-- For `0 ≤ ε < 1`, `closedVietorisRips pathPts ε` has no `1`-simplices. -/
theorem isEmpty_pathPts_one_of_lt_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    IsEmpty ((closedVietorisRips pathPts ε).RealizationCell 1) :=
  isEmpty_fin4_one_of_dist_sq_ge_one (fun a b hab ↦ by
    rw [dist_sq_pathPts]; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num)
    h0 h1

/-- For `0 ≤ ε < 1`, `closedVietorisRips starPts ε` has no `1`-simplices. -/
theorem isEmpty_starPts_one_of_lt_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    IsEmpty ((closedVietorisRips starPts ε).RealizationCell 1) :=
  isEmpty_fin4_one_of_dist_sq_ge_one (fun a b hab ↦ by
    rw [dist_sq_starPts]; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num)
    h0 h1

/-- For `0 ≤ ε < 1`, `β₀(VR_ε(X_path); ℝ) = 4`. -/
theorem bettiNumber_zero_pathPts_of_lt_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    (closedVietorisRips pathPts ε).bettiNumber ℝ 0 = 4 := by
  rw [bettiNumber_zero_eq_card_of_isEmpty_one (isEmpty_pathPts_one_of_lt_one h0 h1),
    faceCount_eq_card_equiv _ (fin4VertEquiv _)]

/-- For `0 ≤ ε < 1`, `β₀(VR_ε(X_star); ℝ) = 4`. -/
theorem bettiNumber_zero_starPts_of_lt_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    (closedVietorisRips starPts ε).bettiNumber ℝ 0 = 4 := by
  rw [bettiNumber_zero_eq_card_of_isEmpty_one (isEmpty_starPts_one_of_lt_one h0 h1),
    faceCount_eq_card_equiv _ (fin4VertEquiv _)]

private lemma pair_mem_rips_of_dist_sq_le_one {x : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {ε : ℝ} (h1 : 1 ≤ ε) {u v : Fin 4} (huv : dist (x u) (x v) ^ 2 ≤ 1) :
    ({u, v} : Finset (Fin 4)) ∈ closedVietorisRips x ε := by
  have h0 : 0 ≤ ε := by linarith
  have hle : dist (x u) (x v) ≤ ε := by
    have : dist (x u) (x v) ≤ 1 := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact (Real.sqrt_le_sqrt huv).trans_eq Real.sqrt_one
    linarith
  rw [mem_closedVietorisRips_iff h0]
  refine ⟨by simp, fun a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [h0]
  · exact hle
  · simpa only [dist_comm] using hle
  · simp [h0]

/-- For `1 ≤ ε`, `β₀(VR_ε(X_path); ℝ) = 1`. -/
theorem bettiNumber_zero_pathPts_of_one_le {ε : ℝ} (h1 : 1 ≤ ε) :
    (closedVietorisRips pathPts ε).bettiNumber ℝ 0 = 1 :=
  bettiNumber_zero_of_path_edges
    (pair_mem_rips_of_dist_sq_le_one h1 (by rw [dist_sq_pathPts]; norm_num))
    (pair_mem_rips_of_dist_sq_le_one h1 (by rw [dist_sq_pathPts]; norm_num))
    (pair_mem_rips_of_dist_sq_le_one h1 (by rw [dist_sq_pathPts]; norm_num))

/-- For `1 ≤ ε`, `β₀(VR_ε(X_star); ℝ) = 1`. -/
theorem bettiNumber_zero_starPts_of_one_le {ε : ℝ} (h1 : 1 ≤ ε) :
    (closedVietorisRips starPts ε).bettiNumber ℝ 0 = 1 :=
  bettiNumber_zero_of_star_edges
    (pair_mem_rips_of_dist_sq_le_one h1 (by rw [dist_sq_starPts]; norm_num))
    (pair_mem_rips_of_dist_sq_le_one h1 (by rw [dist_sq_starPts]; norm_num))
    (pair_mem_rips_of_dist_sq_le_one h1 (by rw [dist_sq_starPts]; norm_num))

/-- `X_path` and `X_star` have the same `0`-th Betti number at every nonnegative scale `ε ≥ 0`. -/
theorem bettiNumber_zero_pathPts_eq_starPts {ε : ℝ} (hε : 0 ≤ ε) :
    (closedVietorisRips pathPts ε).bettiNumber ℝ 0 =
      (closedVietorisRips starPts ε).bettiNumber ℝ 0 := by
  by_cases h1 : ε < 1
  · rw [bettiNumber_zero_pathPts_of_lt_one hε h1, bettiNumber_zero_starPts_of_lt_one hε h1]
  · push Not at h1
    rw [bettiNumber_zero_pathPts_of_one_le h1, bettiNumber_zero_starPts_of_one_le h1]

/-- For any subcomplex inclusion `hKL : K ≤ L` on the same vertex type, the inclusion-induced map
`H_0(K; ℝ) → H_0(L; ℝ)` is surjective because every vertex lies in `K`. -/
theorem surjective_inducedSimplicialHomologyMap_zero {ι : Type*} [LinearOrder ι]
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    Function.Surjective (SpectralPersistence.inducedSimplicialHomologyMap hKL 0) := by
  intro q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let f := PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (show K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex from hKL)
  let zK : TauCeti.OrderedSimplicialChain K ℝ 0 :=
    z.1.sum fun c a ↦ Finsupp.single (RealizationCell.vertex K (c.vertexEmbedding 0)) a
  refine ⟨Submodule.Quotient.mk ⟨zK, LinearMap.mem_ker.mpr rfl⟩, ?_⟩
  rw [SpectralPersistence.inducedSimplicialHomologyMap_mk]
  congr 1; apply Subtype.ext
  change TauCeti.OrderedSimplicialChain.map ℝ f 0 zK = z.1
  rw [map_finsuppSum]
  conv_rhs => rw [← z.1.sum_single]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmono : StrictMonoOn f (↑(RealizationCell.vertex K (c.vertexEmbedding 0)).1.1 : Set ι) :=
    fun _ _ _ _ h ↦ by simpa [f] using h
  dsimp only
  rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn (hc := hmono)]
  congr 1
  apply RealizationCell.ext
  conv_rhs => rw [c.eq_vertex]
  ext x
  simp [f, RealizationCell.vertex_val]

/-- For any inclusion `hKL : K ≤ L`, the persistent `H_0` map rank equals `β₀(L; ℝ)`. -/
theorem finrank_range_inducedSimplicialHomologyMap_zero {ι : Type*} [LinearOrder ι]
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    Module.finrank ℝ (LinearMap.range (SpectralPersistence.inducedSimplicialHomologyMap hKL 0)) =
      L.bettiNumber ℝ 0 := by
  rw [LinearMap.range_eq_top.mpr (surjective_inducedSimplicialHomologyMap_zero hKL),
    finrank_top, AbstractSimplicialComplex.bettiNumber_def]

/-- Complete `H_0` persistence-barcode agreement between `X_path` and `X_star`: for every pair of
scales `0 ≤ ε₁ ≤ ε₂`, the inclusion-induced maps on `H_0` have identical rank (`4` for `ε₂ < 1`
and `1` for `1 ≤ ε₂`), corresponding to three bars `[0, 1)` and one persistent bar `[0, ∞)`. -/
theorem pathPts_persistence_rank_eq_starPts {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    Module.finrank ℝ (LinearMap.range
      (SpectralPersistence.inducedSimplicialHomologyMap
        (closedVietorisRips_mono pathPts hle) 0)) =
    Module.finrank ℝ (LinearMap.range
      (SpectralPersistence.inducedSimplicialHomologyMap
        (closedVietorisRips_mono starPts hle) 0)) ∧
    Module.finrank ℝ (LinearMap.range
      (SpectralPersistence.inducedSimplicialHomologyMap
        (closedVietorisRips_mono pathPts hle) 0)) =
      if ε₂ < 1 then 4 else 1 := by
  have hε₂ : 0 ≤ ε₂ := h0.trans hle
  rw [finrank_range_inducedSimplicialHomologyMap_zero,
    finrank_range_inducedSimplicialHomologyMap_zero]
  refine ⟨bettiNumber_zero_pathPts_eq_starPts hε₂, ?_⟩
  split_ifs with h1
  · exact bettiNumber_zero_pathPts_of_lt_one hε₂ h1
  · push Not at h1
    exact bettiNumber_zero_pathPts_of_one_le h1

end ZeroPersistence

/-! ### 4. Exact `L_0` spectra with `identityStar` and spectral separation -/

section Spectra

private lemma boundaryMatrix_pathRips_zero :
    (boundaryMatrix pathRips 0).submatrix pathVertEquiv pathEdgeEquiv =
      !![(-1 : ℝ), 0, 0; 1, -1, 0; 0, 1, -1; 0, 0, 1] := by
  ext i j
  fin_cases j
  · have h := boundaryMatrix_zero_pair_apply (K := pathRips) (a := (0 : Fin 4)) (b := 1)
      (v := i) (by decide) (pathEdgeEquiv 0) rfl
    fin_cases i <;> simpa [pathVertEquiv, fin4VertEquiv] using h
  · have h := boundaryMatrix_zero_pair_apply (K := pathRips) (a := (1 : Fin 4)) (b := 2)
      (v := i) (by decide) (pathEdgeEquiv 1) rfl
    fin_cases i <;> simpa [pathVertEquiv, fin4VertEquiv] using h
  · have h := boundaryMatrix_zero_pair_apply (K := pathRips) (a := (2 : Fin 4)) (b := 3)
      (v := i) (by decide) (pathEdgeEquiv 2) rfl
    fin_cases i <;> simpa [pathVertEquiv, fin4VertEquiv] using h

private lemma chainLaplacian_pathRips_zero_submatrix :
    (chainLaplacianMatrix pathRips (identityStar pathRips) 0).submatrix
        pathVertEquiv pathVertEquiv =
      !![(1 : ℝ), -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 1] := by
  rw [chainLaplacianMatrix_zero_submatrix pathRips (identityStar pathRips) pathVertEquiv
    pathEdgeEquiv, boundaryMatrix_pathRips_zero]
  simp only [identityStar_apply, inv_one, Matrix.diagonal_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma charpoly_pathRips_zero :
    ((chainLaplacianMatrix pathRips (identityStar pathRips) 0).submatrix
        pathVertEquiv pathVertEquiv).charpoly =
      ∏ j : Fin 4, (X - C (![(0 : ℝ), 2 - Real.sqrt 2, 2, 2 + Real.sqrt 2] j)) := by
  let L := (chainLaplacianMatrix pathRips (identityStar pathRips) 0).submatrix
    pathVertEquiv pathVertEquiv
  let P : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 1, 0, 1; 0, 1, 0, -1; 1, 0, -1, 0]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • Pᵀ
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hB : Q * L * P = !![(1 : ℝ), -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 3] := by
    rw [show L = _ from chainLaplacian_pathRips_zero_submatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hsplit := charpoly_blockDiag_finAdd (m := 2) (n := 2) (Q * L * P)
    (fun i j ↦ by rw [hB]; fin_cases i <;> fin_cases j <;> simp)
    (fun i j ↦ by rw [hB]; fin_cases i <;> fin_cases j <;> simp)
  have h1 : ((Q * L * P).submatrix (Fin.castAdd 2) (Fin.castAdd 2)).charpoly =
      (X - C (0 : ℝ)) * (X - C (2 : ℝ)) := by
    rw [hB, Matrix.charpoly_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num; ring
  have h2 : ((Q * L * P).submatrix (Fin.natAdd 2 : Fin 2 → Fin 4)
      (Fin.natAdd 2 : Fin 2 → Fin 4)).charpoly =
      (X - C (2 - Real.sqrt 2)) * (X - C (2 + Real.sqrt 2)) := by
    rw [hB, Matrix.charpoly_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.trace_fin_two, Matrix.det_fin_two]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul : (2 - Real.sqrt 2) * (2 + Real.sqrt 2) = 2 := by nlinarith
    have hadd : (2 - Real.sqrt 2) + (2 + Real.sqrt 2) = 4 := by ring
    calc X ^ 2 - C (1 + 3 : ℝ) * X + C (1 * 3 - (-1) * (-1) : ℝ)
        = X ^ 2 - C ((2 - Real.sqrt 2) + (2 + Real.sqrt 2)) * X +
            C ((2 - Real.sqrt 2) * (2 + Real.sqrt 2)) := by rw [hadd, hmul]; norm_num
      _ = (X - C (2 - Real.sqrt 2)) * (X - C (2 + Real.sqrt 2)) := by
          simp only [map_add, map_mul]; ring
  rw [← charpoly_conj_eq_of_mul_eq_one hPQ, hsplit, h1, h2, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma path_eigs_monotone :
    Monotone ![(0 : ℝ), 2 - Real.sqrt 2, 2, 2 + Real.sqrt 2] := by
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [Fin.le_def] at hab ⊢ <;> linarith

/-- Exact ascending `L_0` eigenvalues of `pathRips` with `identityStar`:
`[0, 2 - √2, 2, 2 + √2]`. -/
theorem pathRips_laplacianEigenvalues (i : Fin (Fintype.card (pathRips.RealizationCell 0))) :
    laplacianEigenvalues pathRips (identityStar pathRips) 0 i =
      ![(0 : ℝ), 2 - Real.sqrt 2, 2, 2 + Real.sqrt 2]
        (i.cast (card_realizationCell_eq_of_equiv pathRips pathVertEquiv)) :=
  laplacianEigenvalues_eq_of_chain_charpoly pathRips (isPositiveSimplicialWeight_identityStar _)
    0 4 pathVertEquiv _ path_eigs_monotone charpoly_pathRips_zero i

/-- Certified numerical bounds on the first nonzero `L_0` eigenvalue `2 - √2` of `pathRips`,
matching the paper's `0.586` (since `0.5855 < 2 - √2 < 0.586`). -/
theorem pathRips_eigenvalue_one_bounds :
    5855 / 10000 < (2 - Real.sqrt 2 : ℝ) ∧ (2 - Real.sqrt 2 : ℝ) < 586 / 1000 := by
  have hlo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (14145 / 10000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Certified numerical bounds on the largest `L_0` eigenvalue `2 + √2` of `pathRips`,
matching the paper's `3.414` (since `3.414 < 2 + √2 < 3.4145`). -/
theorem pathRips_eigenvalue_three_bounds :
    3414 / 1000 < (2 + Real.sqrt 2 : ℝ) ∧ (2 + Real.sqrt 2 : ℝ) < 34145 / 10000 := by
  have hlo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (14145 / 10000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

private lemma boundaryMatrix_starRips_zero :
    (boundaryMatrix starRips 0).submatrix starVertEquiv starEdgeEquiv =
      !![(-1 : ℝ), -1, -1; 1, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j
  fin_cases j
  · have h := boundaryMatrix_zero_pair_apply (K := starRips) (a := (0 : Fin 4)) (b := 1)
      (v := i) (by decide) (starEdgeEquiv 0) rfl
    fin_cases i <;> simpa [starVertEquiv, fin4VertEquiv] using h
  · have h := boundaryMatrix_zero_pair_apply (K := starRips) (a := (0 : Fin 4)) (b := 2)
      (v := i) (by decide) (starEdgeEquiv 1) rfl
    fin_cases i <;> simpa [starVertEquiv, fin4VertEquiv] using h
  · have h := boundaryMatrix_zero_pair_apply (K := starRips) (a := (0 : Fin 4)) (b := 3)
      (v := i) (by decide) (starEdgeEquiv 2) rfl
    fin_cases i <;> simpa [starVertEquiv, fin4VertEquiv] using h

private lemma chainLaplacian_starRips_zero_submatrix :
    (chainLaplacianMatrix starRips (identityStar starRips) 0).submatrix
        starVertEquiv starVertEquiv =
      !![(3 : ℝ), -1, -1, -1; -1, 1, 0, 0; -1, 0, 1, 0; -1, 0, 0, 1] := by
  rw [chainLaplacianMatrix_zero_submatrix starRips (identityStar starRips) starVertEquiv
    starEdgeEquiv, boundaryMatrix_starRips_zero]
  simp only [identityStar_apply, inv_one, Matrix.diagonal_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num

private lemma charpoly_diagonal_fin {N : ℕ} (d : Fin N → ℝ) :
    (Matrix.diagonal d).charpoly = ∏ j : Fin N, (X - C (d j)) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hdiag : Matrix.scalar (Fin N) X - C.mapMatrix (Matrix.diagonal d) =
      Matrix.diagonal (fun j : Fin N ↦ X - C (d j)) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
  rw [hdiag, Matrix.det_diagonal]

private lemma charpoly_starRips_zero :
    ((chainLaplacianMatrix starRips (identityStar starRips) 0).submatrix
        starVertEquiv starVertEquiv).charpoly =
      ∏ j : Fin 4, (X - C (![(0 : ℝ), 1, 1, 4] j)) := by
  let L := (chainLaplacianMatrix starRips (identityStar starRips) 0).submatrix
    starVertEquiv starVertEquiv
  let P : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 3; 1, 1, 1, -1; 1, -1, 1, -1; 1, 0, -2, -1]
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal ![(1 / 4 : ℝ), 1 / 2, 1 / 6, 1 / 12] * Pᵀ
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hD : Q * L * P = Matrix.diagonal ![(0 : ℝ), 1, 1, 4] := by
    rw [show L = _ from chainLaplacian_starRips_zero_submatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [← charpoly_conj_eq_of_mul_eq_one hPQ, hD, charpoly_diagonal_fin]

private lemma star_eigs_monotone : Monotone ![(0 : ℝ), 1, 1, 4] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Exact ascending `L_0` eigenvalues of `starRips` with `identityStar`: `[0, 1, 1, 4]`. -/
theorem starRips_laplacianEigenvalues (i : Fin (Fintype.card (starRips.RealizationCell 0))) :
    laplacianEigenvalues starRips (identityStar starRips) 0 i =
      ![(0 : ℝ), 1, 1, 4]
        (i.cast (card_realizationCell_eq_of_equiv starRips starVertEquiv)) :=
  laplacianEigenvalues_eq_of_chain_charpoly starRips (isPositiveSimplicialWeight_identityStar _)
    0 4 starVertEquiv _ star_eigs_monotone charpoly_starRips_zero i

/-- The first nonzero `L_0` eigenvalue of `pathRips` is `2 - √2`. -/
theorem firstNonzeroEigenvalue_pathRips :
    firstNonzeroEigenvalue pathRips (identityStar pathRips) 0 = 2 - Real.sqrt 2 := by
  have hcard : Fintype.card (pathRips.RealizationCell 0) = 4 :=
    card_realizationCell_eq_of_equiv pathRips pathVertEquiv
  have hlt : pathRips.bettiNumber ℝ 0 < Fintype.card (pathRips.RealizationCell 0) := by
    rw [pathRips_bettiNumber_zero, hcard]; decide
  rw [firstNonzeroEigenvalue_eq pathRips (identityStar pathRips) 0 hlt,
    pathRips_laplacianEigenvalues]
  simp [pathRips_bettiNumber_zero]

/-- The first nonzero `L_0` eigenvalue of `starRips` is `1`. -/
theorem firstNonzeroEigenvalue_starRips :
    firstNonzeroEigenvalue starRips (identityStar starRips) 0 = 1 := by
  have hcard : Fintype.card (starRips.RealizationCell 0) = 4 :=
    card_realizationCell_eq_of_equiv starRips starVertEquiv
  have hlt : starRips.bettiNumber ℝ 0 < Fintype.card (starRips.RealizationCell 0) := by
    rw [starRips_bettiNumber_zero, hcard]; decide
  rw [firstNonzeroEigenvalue_eq starRips (identityStar starRips) 0 hlt,
    starRips_laplacianEigenvalues]
  simp [starRips_bettiNumber_zero]

/-- Spectral separation of algebraic connectivity: `λ₁(pathRips) = 2 - √2 < 1 = λ₁(starRips)`. -/
theorem firstNonzeroEigenvalue_pathRips_lt_starRips :
    firstNonzeroEigenvalue pathRips (identityStar pathRips) 0 <
      firstNonzeroEigenvalue starRips (identityStar starRips) 0 := by
  rw [firstNonzeroEigenvalue_pathRips, firstNonzeroEigenvalue_starRips]
  linarith [pathRips_eigenvalue_one_bounds.2]

/-- The symmetric `L_0` spectra of `pathRips` and `starRips` are distinct sets:
`1 ∈ Spec(L_0^star)` while `1 ∉ Spec(L_0^path)`. -/
theorem spectrum_sym_pathRips_ne_starRips :
    spectrum ℝ (symChainLaplacianMatrix pathRips (identityStar pathRips) 0) ≠
      spectrum ℝ (symChainLaplacianMatrix starRips (identityStar starRips) 0) := by
  intro heq
  have hstar_card : Fintype.card (starRips.RealizationCell 0) = 4 :=
    card_realizationCell_eq_of_equiv starRips starVertEquiv
  have hmem_star : (1 : ℝ) ∈ spectrum ℝ
      (symChainLaplacianMatrix starRips (identityStar starRips) 0) := by
    rw [mem_spectrum_symChainLaplacianMatrix_iff]
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [starRips_laplacianEigenvalues]; simp
  rw [← heq, mem_spectrum_symChainLaplacianMatrix_iff] at hmem_star
  obtain ⟨i, hi⟩ := hmem_star
  rw [pathRips_laplacianEigenvalues] at hi
  have hpath_card : Fintype.card (pathRips.RealizationCell 0) = 4 :=
    card_realizationCell_eq_of_equiv pathRips pathVertEquiv
  have hk : ∃ k : Fin 4, ![(0 : ℝ), 2 - Real.sqrt 2, 2, 2 + Real.sqrt 2] k = 1 :=
    ⟨i.cast hpath_card, hi⟩
  obtain ⟨k, hk⟩ := hk
  have hb1 := pathRips_eigenvalue_one_bounds
  have hb3 := pathRips_eigenvalue_three_bounds
  fin_cases k <;> simp at hk <;> linarith

/-- The chain `L_0` spectra of `pathRips` and `starRips` are distinct sets. -/
theorem spectrum_chain_pathRips_ne_starRips :
    spectrum ℝ (chainLaplacianMatrix pathRips (identityStar pathRips) 0) ≠
      spectrum ℝ (chainLaplacianMatrix starRips (identityStar starRips) 0) := by
  rw [spectrum_chainLaplacianMatrix_eq_sym pathRips (isPositiveSimplicialWeight_identityStar _) 0,
    spectrum_chainLaplacianMatrix_eq_sym starRips (isPositiveSimplicialWeight_identityStar _) 0]
  exact spectrum_sym_pathRips_ne_starRips

end Spectra

end Papers.arxiv_2607_18692.Examples
