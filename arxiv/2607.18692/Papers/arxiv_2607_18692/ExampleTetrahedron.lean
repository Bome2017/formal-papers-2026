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

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Example 6.5: Tetrahedral Three-Dimensional Validation

Formal verification of Example 6.5 (*Tetrahedral three-dimensional validation*) from Section 6
("Experiments") of Chen and Wilcox (*Geometry-Induced Hodge Stars on Rips and Dowker--Rips
Complexes*, `arXiv:2607.18692`). For `{(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} ⊂ ℝ³` at
`ε = 3 / 2`, the closed Rips complex is `⊤` (`15` simplices, `β₀ = 1`, `β₁ = β₂ = β₃ = 0`), and
`S₃` symmetry gives exact closed-form spectra of `L₂^W` and `L₃^W` for the simplex-volume and
self-witness soft Hodge stars under standard Lean axioms.

- **Source correspondence**: `paper_hodge_star.tex`, Section 6, Example 6.5.
-/

public section

noncomputable section

open Filter Polynomial Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_18692.Examples

/-! ### 1. Point cloud and exact pairwise distances -/

/-- The four tetrahedral vertices `(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)` in `ℝ³`. -/
def tetPts : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => r3Pt 0 0 0 | 1 => r3Pt 1 0 0 | 2 => r3Pt 0 1 0 | 3 => r3Pt 0 0 1

/-- Definitional equation for `tetPts`. -/
theorem tetPts_def :
    tetPts = fun i : Fin 4 ↦ match i with
      | 0 => r3Pt 0 0 0 | 1 => r3Pt 1 0 0 | 2 => r3Pt 0 1 0 | 3 => r3Pt 0 0 1 := by
  ext i j; fin_cases i <;> rfl

@[simp] theorem tetPts_zero : tetPts 0 = r3Pt 0 0 0 := by rfl
@[simp] theorem tetPts_one : tetPts 1 = r3Pt 1 0 0 := by rfl
@[simp] theorem tetPts_two : tetPts 2 = r3Pt 0 1 0 := by rfl
@[simp] theorem tetPts_three : tetPts 3 = r3Pt 0 0 1 := by rfl

/-- Unified squared-distance formula between any two vertices of `tetPts`. -/
theorem dist_sq_tetPts_eq (i j : Fin 4) :
    dist (tetPts i) (tetPts j) ^ 2 = if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2 := by
  fin_cases i <;> fin_cases j <;> simp [dist_sq_r3Pt] <;> norm_num

/-- Every axis edge from vertex `0` to vertex `i ≠ 0` has unit Euclidean length `1`. -/
theorem dist_tetPts_zero_of_ne {i : Fin 4} (hi : i ≠ 0) : dist (tetPts 0) (tetPts i) = 1 := by
  have hsq : dist (tetPts 0) (tetPts i) ^ 2 = 1 := by rw [dist_sq_tetPts_eq]; simp [hi.symm]
  nlinarith [dist_nonneg (x := tetPts 0) (y := tetPts i)]

/-- Every diagonal edge between distinct nonzero vertices `i, j ∈ {1, 2, 3}` has length `√2`. -/
theorem dist_tetPts_pos_ne {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    dist (tetPts i) (tetPts j) = Real.sqrt 2 := by
  have hsq : dist (tetPts i) (tetPts j) ^ 2 = 2 := by rw [dist_sq_tetPts_eq]; simp [hi, hj, hij]
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-! ### 2. Tetrahedral Vietoris--Rips complex and cell enumerations -/

/-- Closed Vietoris--Rips complex of `tetPts` at threshold `ε = 3 / 2`. -/
def tetRips : AbstractSimplicialComplex (Fin 4) := closedVietorisRips tetPts (3 / 2)
theorem tetRips_def : tetRips = closedVietorisRips tetPts (3 / 2) := by rfl

/-- Scoped `Fintype` instance on `tetRips.RealizationCell k` induced by `Fin 4`. -/
scoped instance instFintypeTetRipsCell (k : ℕ) : Fintype (tetRips.RealizationCell k) :=
  Fintype.ofFinite _

/-- Scoped `DecidableEq` instance on `tetRips.RealizationCell k` induced by `Finset (Fin 4)`. -/
scoped instance instDecidableEqTetRipsCell (k : ℕ) : DecidableEq (tetRips.RealizationCell k) :=
  fun a b ↦ decidable_of_iff (a.1.1 = b.1.1)
    ⟨fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h, fun h ↦ congrArg (·.1.1) h⟩

/-- At `ε = 3 / 2`, every pair in `tetPts` has distance `≤ √2 < 3 / 2`, so `tetRips = ⊤`. -/
theorem tetRips_eq_top : tetRips = ⊤ := by
  ext σ; change σ ∈ tetRips ↔ σ ∈ (⊤ : AbstractSimplicialComplex (Fin 4))
  rw [tetRips_def, mem_closedVietorisRips_iff (by norm_num : (0 : ℝ) ≤ 3 / 2),
    TauCeti.AbstractSimplicialComplex.mem_top_iff]
  refine and_iff_left_of_imp fun _ u _ v _ ↦ (sq_le_sq₀ dist_nonneg (by norm_num)).mp ?_
  rw [dist_sq_tetPts_eq]; split_ifs <;> norm_num

/-- Membership characterization for `tetRips`: every nonempty subset of `Fin 4` is a simplex. -/
@[simp] theorem mem_tetRips_iff {σ : Finset (Fin 4)} : σ ∈ tetRips ↔ σ.Nonempty := by
  rw [tetRips_eq_top, TauCeti.AbstractSimplicialComplex.mem_top_iff]

/-- Explicit enumeration of the `4` vertices of `tetRips`. -/
def tetCell0Equiv : Fin 4 ≃ tetRips.RealizationCell 0 where
  toFun v := AbstractSimplicialComplex.RealizationCell.vertex tetRips v
  invFun c := c.vertexEmbedding 0
  left_inv v := by simp
  right_inv c := c.eq_vertex.symm

@[simp] theorem tetCell0Equiv_apply_val (i : Fin 4) : (tetCell0Equiv i).1.1 = {i} :=
  AbstractSimplicialComplex.RealizationCell.vertex_val tetRips i

private def tetEdgeFinset : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1} | 1 => {0, 2} | 2 => {0, 3} | 3 => {1, 2} | 4 => {1, 3} | 5 => {2, 3}

/-- Explicit enumeration of the `6` edges of `tetRips`: axis edges `{0, 1}, {0, 2}, {0, 3}`
followed by diagonal edges `{1, 2}, {1, 3}, {2, 3}`. -/
def tetCell1Equiv : Fin 6 ≃ tetRips.RealizationCell 1 where
  toFun i := mkCell tetRips 1 (tetEdgeFinset i)
    (mem_tetRips_iff.mpr (by fin_cases i <;> decide)) (by fin_cases i <;> decide)
  invFun c :=
    if (0 : Fin 4) ∈ c.1.1 then
      if (1 : Fin 4) ∈ c.1.1 then 0 else if (2 : Fin 4) ∈ c.1.1 then 1 else 2
    else if (1 : Fin 4) ∈ c.1.1 then if (2 : Fin 4) ∈ c.1.1 then 3 else 4 else 5
  left_inv i := by fin_cases i <;> decide
  right_inv c := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have hmem : c.1.1 ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.2⟩
    have hlist : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
    rw [hlist] at hmem
    rcases (by simpa using hmem : c.1.1 = {0, 1} ∨ c.1.1 = {0, 2} ∨ c.1.1 = {0, 3} ∨
      c.1.1 = {1, 2} ∨ c.1.1 = {1, 3} ∨ c.1.1 = {2, 3}) with h | h | h | h | h | h <;>
      simp [h, tetEdgeFinset]

@[simp] theorem tetCell1Equiv_val_0 : (tetCell1Equiv 0).1.1 = {0, 1} := by rfl
@[simp] theorem tetCell1Equiv_val_1 : (tetCell1Equiv 1).1.1 = {0, 2} := by rfl
@[simp] theorem tetCell1Equiv_val_2 : (tetCell1Equiv 2).1.1 = {0, 3} := by rfl
@[simp] theorem tetCell1Equiv_val_3 : (tetCell1Equiv 3).1.1 = {1, 2} := by rfl
@[simp] theorem tetCell1Equiv_val_4 : (tetCell1Equiv 4).1.1 = {1, 3} := by rfl
@[simp] theorem tetCell1Equiv_val_5 : (tetCell1Equiv 5).1.1 = {2, 3} := by rfl

private def tetFaceFinset : Fin 4 → Finset (Fin 4)
  | 0 => {1, 2, 3} | 1 => {0, 2, 3} | 2 => {0, 1, 3} | 3 => {0, 1, 2}

/-- Explicit enumeration of the `4` triangular faces of `tetRips`: equilateral face `{1, 2, 3}`
followed by the three right-angled faces `{0, 2, 3}, {0, 1, 3}, {0, 1, 2}`. -/
def tetCell2Equiv : Fin 4 ≃ tetRips.RealizationCell 2 where
  toFun i := mkCell tetRips 2 (tetFaceFinset i)
    (mem_tetRips_iff.mpr (by fin_cases i <;> decide)) (by fin_cases i <;> decide)
  invFun c :=
    if (0 : Fin 4) ∉ c.1.1 then 0 else if (1 : Fin 4) ∉ c.1.1 then 1
    else if (2 : Fin 4) ∉ c.1.1 then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv c := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have hmem : c.1.1 ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.2⟩
    have hlist : Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) =
        {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}} := by decide
    rw [hlist] at hmem
    rcases (by simpa using hmem : c.1.1 = {1, 2, 3} ∨ c.1.1 = {0, 2, 3} ∨
      c.1.1 = {0, 1, 3} ∨ c.1.1 = {0, 1, 2}) with h | h | h | h <;> simp [h, tetFaceFinset]

@[simp] theorem tetCell2Equiv_val_0 : (tetCell2Equiv 0).1.1 = {1, 2, 3} := by rfl
@[simp] theorem tetCell2Equiv_val_1 : (tetCell2Equiv 1).1.1 = {0, 2, 3} := by rfl
@[simp] theorem tetCell2Equiv_val_2 : (tetCell2Equiv 2).1.1 = {0, 1, 3} := by rfl
@[simp] theorem tetCell2Equiv_val_3 : (tetCell2Equiv 3).1.1 = {0, 1, 2} := by rfl

/-- Explicit enumeration of the unique `3`-simplex `{0, 1, 2, 3}` of `tetRips`. -/
def tetCell3Equiv : Fin 1 ≃ tetRips.RealizationCell 3 where
  toFun _ := mkCell tetRips 3 {0, 1, 2, 3} (mem_tetRips_iff.mpr (by decide)) (by decide)
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv c := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have hmem : c.1.1 ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.2⟩
    have hlist : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {{0, 1, 2, 3}} := by decide
    rw [hlist] at hmem; simp only [Finset.mem_singleton] at hmem; exact hmem.symm

@[simp] theorem tetCell3Equiv_val_0 : (tetCell3Equiv 0).1.1 = {0, 1, 2, 3} := by rfl

/-- There are no `4`-simplices in `tetRips` since the vertex set has only `4` elements. -/
theorem isEmpty_tetRips_cell_four : IsEmpty (tetRips.RealizationCell 4) :=
  ⟨fun c ↦ by have := (Finset.card_le_univ c.1.1).trans_eq (Fintype.card_fin 4); have := c.2; omega⟩

theorem tetRips_faceCount_zero : tetRips.faceCount 0 = 4 := faceCount_eq_card_equiv _ tetCell0Equiv
theorem tetRips_faceCount_one : tetRips.faceCount 1 = 6 := faceCount_eq_card_equiv _ tetCell1Equiv
theorem tetRips_faceCount_two : tetRips.faceCount 2 = 4 := faceCount_eq_card_equiv _ tetCell2Equiv
theorem tetRips_faceCount_three : tetRips.faceCount 3 = 1 := faceCount_eq_card_equiv _ tetCell3Equiv

/-- Total simplex count `4 + 6 + 4 + 1 = 15` (all nonempty subsets of `Fin 4`). -/
theorem tetRips_total_simplices :
    tetRips.faceCount 0 + tetRips.faceCount 1 + tetRips.faceCount 2 + tetRips.faceCount 3 = 15 ∧
      tetRips.faces.ncard = 15 := by
  refine ⟨by rw [tetRips_faceCount_zero, tetRips_faceCount_one, tetRips_faceCount_two,
    tetRips_faceCount_three], ?_⟩
  have hset : tetRips.faces = ((Finset.univ.filter Finset.Nonempty : Finset (Finset (Fin 4))) :
      Set (Finset (Fin 4))) := by ext σ; exact mem_tetRips_iff.trans (by simp)
  rw [hset, Set.ncard_coe_finset]; decide

theorem card_tetRips_cell2 : Fintype.card (tetRips.RealizationCell 2) = 4 :=
  card_realizationCell_eq_of_equiv tetRips tetCell2Equiv
theorem card_tetRips_cell3 : Fintype.card (tetRips.RealizationCell 3) = 1 :=
  card_realizationCell_eq_of_equiv tetRips tetCell3Equiv

/-- `tetRips` is connected: `β₀(tetRips; ℝ) = 1`. -/
theorem tetRips_bettiNumber_zero : tetRips.bettiNumber ℝ 0 = 1 := by
  refine bettiNumber_zero_eq_one_of_spans_sub (0 : Fin 4) fun w ↦ ?_
  by_cases hw : w = 0
  · subst hw; simp
  · exact vertex_sub_mem_range_boundary_zero hw (mem_tetRips_iff.mpr (Finset.insert_nonempty w {0}))

/-! ### 3. Exact simplex volumes and three-dimensional Cayley--Menger evaluation -/

/-- Every `0`-simplex of `tetRips` has Euclidean volume `1`. -/
theorem simplexVolume_tetCell0 (i : Fin 4) : simplexVolume tetRips tetPts (tetCell0Equiv i) = 1 :=
  simplexVolume_zero tetRips tetPts (tetCell0Equiv i)

private lemma simplexVolume_edge {a b : Fin 4} (hab : a < b) (τ : tetRips.RealizationCell 1)
    (hτ : τ.1.1 = {a, b}) : simplexVolume tetRips tetPts τ = dist (tetPts a) (tetPts b) := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_pair hab τ hτ; rw [simplexVolume_one, h0, h1]

/-- Every axis edge `{0, 1}, {0, 2}, {0, 3}` has length `1`, and every diagonal edge
`{1, 2}, {1, 3}, {2, 3}` has length `√2`. -/
theorem simplexVolume_tetCell1 (i : Fin 6) :
    simplexVolume tetRips tetPts (tetCell1Equiv i) = if i.1 < 3 then 1 else Real.sqrt 2 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> (first
    | rw [simplexVolume_edge (by decide) _ tetCell1Equiv_val_0, dist_tetPts_zero_of_ne (by decide)]
    | rw [simplexVolume_edge (by decide) _ tetCell1Equiv_val_1, dist_tetPts_zero_of_ne (by decide)]
    | rw [simplexVolume_edge (by decide) _ tetCell1Equiv_val_2, dist_tetPts_zero_of_ne (by decide)]
    | rw [simplexVolume_edge (by decide) _ tetCell1Equiv_val_3,
        dist_tetPts_pos_ne (by decide) (by decide) (by decide)]
    | rw [simplexVolume_edge (by decide) _ tetCell1Equiv_val_4,
        dist_tetPts_pos_ne (by decide) (by decide) (by decide)]
    | rw [simplexVolume_edge (by decide) _ tetCell1Equiv_val_5,
        dist_tetPts_pos_ne (by decide) (by decide) (by decide)]) <;> simp

/-- The equilateral face `{1, 2, 3}` has Euclidean area `√3 / 2`. -/
theorem simplexVolume_tetCell2_zero :
    simplexVolume tetRips tetPts (tetCell2Equiv 0) = Real.sqrt 3 / 2 := by
  obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple
    (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) _ tetCell2Equiv_val_0
  rw [simplexVolume_two_heron, h0, h1, h2, dist_tetPts_pos_ne (by decide) (by decide) (by decide),
    dist_tetPts_pos_ne (by decide) (by decide) (by decide),
    dist_tetPts_pos_ne (by decide) (by decide) (by decide)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad : (Real.sqrt 2 + Real.sqrt 2 + Real.sqrt 2) / 2 *
      ((Real.sqrt 2 + Real.sqrt 2 + Real.sqrt 2) / 2 - Real.sqrt 2) *
      ((Real.sqrt 2 + Real.sqrt 2 + Real.sqrt 2) / 2 - Real.sqrt 2) *
      ((Real.sqrt 2 + Real.sqrt 2 + Real.sqrt 2) / 2 - Real.sqrt 2) = 3 / 4 := by nlinarith
  rw [hrad, Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma simplexVolume_right_face {b c : Fin 4} (hb : (0 : Fin 4) < b) (hbc : b < c)
    (τ : tetRips.RealizationCell 2) (hτ : τ.1.1 = {0, b, c}) :
    simplexVolume tetRips tetPts τ = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple hb hbc τ hτ
  rw [simplexVolume_two_heron, h0, h1, h2, dist_tetPts_zero_of_ne hb.ne',
    dist_tetPts_pos_ne hb.ne' (hb.trans hbc).ne' hbc.ne, dist_tetPts_zero_of_ne (hb.trans hbc).ne']
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad : (1 + Real.sqrt 2 + 1) / 2 * ((1 + Real.sqrt 2 + 1) / 2 - 1) *
      ((1 + Real.sqrt 2 + 1) / 2 - Real.sqrt 2) * ((1 + Real.sqrt 2 + 1) / 2 - 1) = 1 / 4 := by
    nlinarith
  rw [hrad, Real.sqrt_div (by norm_num), Real.sqrt_one,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Each right-angled face `{0, 2, 3}`, `{0, 1, 3}`, `{0, 1, 2}` has Euclidean area `1 / 2`. -/
theorem simplexVolume_tetCell2_of_ne_zero {i : Fin 4} (hi : i ≠ 0) :
    simplexVolume tetRips tetPts (tetCell2Equiv i) = 1 / 2 := by
  fin_cases i
  · exact absurd rfl hi
  · exact simplexVolume_right_face (by decide) (by decide) _ tetCell2Equiv_val_1
  · exact simplexVolume_right_face (by decide) (by decide) _ tetCell2Equiv_val_2
  · exact simplexVolume_right_face (by decide) (by decide) _ tetCell2Equiv_val_3

/-- The `5 × 5` Cayley--Menger determinant of the unit-corner tetrahedron `{0, 1, 2, 3}` is `8`. -/
theorem tetCell3_cayleyMenger_det :
    (pointCayleyMengerMatrix (tetPts ∘ (tetCell3Equiv 0).vertexEmbedding)).det = 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := vertexEmbedding_quad (by decide : (0 : Fin 4) < 1)
    (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) _ tetCell3Equiv_val_0
  have hv : ∀ k : Fin 4, (tetCell3Equiv 0).vertexEmbedding k = k
    | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
  rw [pointCayleyMengerMatrix_det_eq_gram]
  have hgram : pointGramMatrix (tetPts ∘ (tetCell3Equiv 0).vertexEmbedding) = 1 := by
    ext i j
    rw [pointGramMatrix_apply, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]
    simp only [Function.comp_apply, hv]
    fin_cases i <;> fin_cases j <;> simp [vsub_eq_sub, PiLp.sub_apply, star_trivial]
  rw [hgram, Matrix.det_one]; norm_num

/-- By the three-dimensional Cayley--Menger formula, `{0, 1, 2, 3}` has volume `1 / 6`. -/
theorem simplexVolume_tetCell3 : simplexVolume tetRips tetPts (tetCell3Equiv 0) = 1 / 6 := by
  rw [simplexVolume_three_eq_cayleyMenger, tetCell3_cayleyMenger_det,
    show (8 : ℝ) / 288 = (1 / 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 4. General `S₃`-symmetric diagonalization of `L₂^W` and `L₃^W` -/

/-- Up-Laplacian eigenvalue `(wF0 + 3 wF1) / wT` shared by `L₃^W` and `im(B₃)` in `L₂^W`. -/
def tetEigUp (wF0 wF1 wT : ℝ) : ℝ := (wF0 + 3 * wF1) / wT
theorem tetEigUp_def : tetEigUp = fun wF0 wF1 wT ↦ (wF0 + 3 * wF1) / wT := by rfl
theorem tetEigUp_apply (wF0 wF1 wT : ℝ) : tetEigUp wF0 wF1 wT = (wF0 + 3 * wF1) / wT := by rfl

/-- `S₃`-invariant down-Laplacian eigenvalue `wE2 * (3 / wF0 + 1 / wF1)` of `L₂^W`. -/
def tetEigDownInv (wE2 wF0 wF1 : ℝ) : ℝ := wE2 * (3 / wF0 + 1 / wF1)
theorem tetEigDownInv_def : tetEigDownInv = fun wE2 wF0 wF1 ↦ wE2 * (3 / wF0 + 1 / wF1) := by rfl
theorem tetEigDownInv_apply (wE2 wF0 wF1 : ℝ) :
    tetEigDownInv wE2 wF0 wF1 = wE2 * (3 / wF0 + 1 / wF1) := by rfl

/-- Doublet (standard `2`-dim `S₃`-irrep) down-Laplacian eigenvalue `(3 wE1 + wE2) / wF1`. -/
def tetEigDownStd (wE1 wE2 wF1 : ℝ) : ℝ := (3 * wE1 + wE2) / wF1
theorem tetEigDownStd_def : tetEigDownStd = fun wE1 wE2 wF1 ↦ (3 * wE1 + wE2) / wF1 := by rfl
theorem tetEigDownStd_apply (wE1 wE2 wF1 : ℝ) :
    tetEigDownStd wE1 wE2 wF1 = (3 * wE1 + wE2) / wF1 := by rfl

private def tetB1Int : Matrix (Fin 6) (Fin 4) ℤ :=
  !![0, 0, 1, 1; 0, 1, 0, -1; 0, -1, -1, 0; 1, 0, 0, 1; -1, 0, 1, 0; 1, 1, 0, 0]
private def tetB1Mat : Matrix (Fin 6) (Fin 4) ℝ :=
  !![0, 0, 1, 1; 0, 1, 0, -1; 0, -1, -1, 0; 1, 0, 0, 1; -1, 0, 1, 0; 1, 1, 0, 0]
private def tetB2Mat : Matrix (Fin 4) (Fin 1) ℝ := !![1; -1; 1; -1]

private lemma tetB1Int_cast_eq (i : Fin 6) (j : Fin 4) : (tetB1Int i j : ℝ) = tetB1Mat i j := by
  fin_cases i <;> fin_cases j <;> simp [tetB1Int, tetB1Mat]

private lemma tet_ite_triple_eval {S A B C : Finset (Fin 4)} {z : ℤ}
    (hz : (S = A ∧ z = 1) ∨ (S ≠ A ∧ S = B ∧ z = -1) ∨
      (S ≠ A ∧ S ≠ B ∧ S = C ∧ z = 1) ∨ (S ≠ A ∧ S ≠ B ∧ S ≠ C ∧ z = 0)) :
    (if S = A then (1 : ℝ) else if S = B then -1 else if S = C then 1 else 0) = (z : ℝ) := by
  rcases hz with ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;> simp [*]

private lemma tet_boundary1_submatrix_eq :
    (boundaryMatrix tetRips 1).submatrix tetCell1Equiv tetCell2Equiv = tetB1Mat := by
  ext i j; change boundaryMatrix tetRips 1 (tetCell1Equiv i) (tetCell2Equiv j) = tetB1Mat i j
  rw [← tetB1Int_cast_eq i j]
  have he : ∀ m : Fin 6, (tetCell1Equiv m).1.1 = tetEdgeFinset m := fun _ ↦ rfl
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    (first
      | rw [boundaryMatrix_one_triple_apply (by decide : (1 : Fin 4) < 2)
          (by decide : (2 : Fin 4) < 3) _ _ tetCell2Equiv_val_0, he]
      | rw [boundaryMatrix_one_triple_apply (by decide : (0 : Fin 4) < 2)
          (by decide : (2 : Fin 4) < 3) _ _ tetCell2Equiv_val_1, he]
      | rw [boundaryMatrix_one_triple_apply (by decide : (0 : Fin 4) < 1)
          (by decide : (1 : Fin 4) < 3) _ _ tetCell2Equiv_val_2, he]
      | rw [boundaryMatrix_one_triple_apply (by decide : (0 : Fin 4) < 1)
          (by decide : (1 : Fin 4) < 2) _ _ tetCell2Equiv_val_3, he]) <;>
    (fin_cases i <;> exact tet_ite_triple_eval (by decide))

private lemma tet_boundary2_submatrix_eq :
    (boundaryMatrix tetRips 2).submatrix tetCell2Equiv tetCell3Equiv = tetB2Mat := by
  ext i j; fin_cases j
  change boundaryMatrix tetRips 2 (tetCell2Equiv i) (tetCell3Equiv 0) = tetB2Mat i 0
  rw [boundaryMatrix_two_quad_apply (by decide : (0 : Fin 4) < 1)
    (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) _ _ tetCell3Equiv_val_0]
  fin_cases i
  · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · rw [ite_eq_right_iff.mpr (by decide)]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide)]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Explicit `1 × 1` entry of the top-degree Laplacian `L₃^W` for any `S₃`-symmetric weight. -/
theorem tetRips_L3_submatrix_eq {w : ∀ m, tetRips.RealizationCell m → ℝ} {wF0 wF1 wT : ℝ}
    (hwF0 : w 2 (tetCell2Equiv 0) = wF0)
    (hwF1 : ∀ i : Fin 4, i ≠ 0 → w 2 (tetCell2Equiv i) = wF1) (hwT : w 3 (tetCell3Equiv 0) = wT) :
    ((chainLaplacianMatrix tetRips w 3).submatrix tetCell3Equiv tetCell3Equiv) 0 0 =
      tetEigUp wF0 wF1 wT := by
  have : IsEmpty (tetRips.RealizationCell 4) := isEmpty_tetRips_cell_four
  rw [chainLaplacianMatrix_succ_top_submatrix tetRips w 2 tetCell2Equiv tetCell3Equiv,
    tet_boundary2_submatrix_eq, tetEigUp_apply]
  have hW2 : (fun m : Fin 4 ↦ w 2 (tetCell2Equiv m)) = ![wF0, wF1, wF1, wF1] := by
    ext m; fin_cases m <;> first | exact hwF0 | exact hwF1 _ (by decide)
  have hW3 : (fun m : Fin 1 ↦ (w 3 (tetCell3Equiv m))⁻¹) = ![wT⁻¹] := by
    ext m; fin_cases m; simp [hwT]
  rw [hW2, hW3]
  simp only [tetB2Mat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
    zero_ne_one, one_ne_zero, ↓reduceIte]; ring

/-- Exact top-degree eigenvalue of `L₃^W` for any positive `S₃`-symmetric weight family. -/
theorem tetRips_L3_eigenvalue_eq {w : ∀ m, tetRips.RealizationCell m → ℝ}
    (hw : tetRips.IsPositiveSimplicialWeight w) {wF0 wF1 wT : ℝ}
    (hwF0 : w 2 (tetCell2Equiv 0) = wF0)
    (hwF1 : ∀ i : Fin 4, i ≠ 0 → w 2 (tetCell2Equiv i) = wF1) (hwT : w 3 (tetCell3Equiv 0) = wT)
    (i : Fin (Fintype.card (tetRips.RealizationCell 3))) :
    laplacianEigenvalues tetRips w 3 i = tetEigUp wF0 wF1 wT := by
  have hpoly : ((chainLaplacianMatrix tetRips w 3).submatrix tetCell3Equiv tetCell3Equiv).charpoly =
      ∏ j : Fin 1, (X - C ((fun _ : Fin 1 ↦ tetEigUp wF0 wF1 wT) j)) := by
    rw [charpoly_fin_one, Fin.prod_univ_one, tetRips_L3_submatrix_eq hwF0 hwF1 hwT]
  exact laplacianEigenvalues_eq_of_chain_charpoly tetRips hw 3 1 tetCell3Equiv
    (fun _ ↦ tetEigUp wF0 wF1 wT) (fun _ _ _ ↦ le_rfl) hpoly i

private def tetL2Mat (wE1 wE2 wF0 wF1 wT : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3 * wE2 / wF0 + wF0 / wT, wE2 / wF0 - wF1 / wT, -wE2 / wF0 + wF1 / wT, wE2 / wF0 - wF1 / wT;
     wE2 / wF1 - wF0 / wT, (2 * wE1 + wE2) / wF1 + wF1 / wT, wE1 / wF1 - wF1 / wT,
       -wE1 / wF1 + wF1 / wT;
     -wE2 / wF1 + wF0 / wT, wE1 / wF1 - wF1 / wT, (2 * wE1 + wE2) / wF1 + wF1 / wT,
       wE1 / wF1 - wF1 / wT;
     wE2 / wF1 - wF0 / wT, -wE1 / wF1 + wF1 / wT, wE1 / wF1 - wF1 / wT,
       (2 * wE1 + wE2) / wF1 + wF1 / wT]

private lemma tetRips_L2_submatrix_eq {w : ∀ m, tetRips.RealizationCell m → ℝ}
    {wE1 wE2 wF0 wF1 wT : ℝ} (hwE1 : ∀ i : Fin 6, i.1 < 3 → w 1 (tetCell1Equiv i) = wE1)
    (hwE2 : ∀ i : Fin 6, 3 ≤ i.1 → w 1 (tetCell1Equiv i) = wE2)
    (hwF0 : w 2 (tetCell2Equiv 0) = wF0)
    (hwF1 : ∀ i : Fin 4, i ≠ 0 → w 2 (tetCell2Equiv i) = wF1) (hwT : w 3 (tetCell3Equiv 0) = wT) :
    (chainLaplacianMatrix tetRips w 2).submatrix tetCell2Equiv tetCell2Equiv =
      tetL2Mat wE1 wE2 wF0 wF1 wT := by
  rw [chainLaplacianMatrix_succ_submatrix tetRips w 1 tetCell1Equiv tetCell2Equiv tetCell3Equiv,
    tet_boundary1_submatrix_eq, tet_boundary2_submatrix_eq]
  have hW1 : (fun m : Fin 6 ↦ w 1 (tetCell1Equiv m)) = ![wE1, wE1, wE1, wE2, wE2, wE2] := by
    ext m; fin_cases m <;> first | exact hwE1 _ (by decide) | exact hwE2 _ (by decide)
  have hW2 : (fun m : Fin 4 ↦ w 2 (tetCell2Equiv m)) = ![wF0, wF1, wF1, wF1] := by
    ext m; fin_cases m <;> first | exact hwF0 | exact hwF1 _ (by decide)
  have hW2inv : (fun m : Fin 4 ↦ (w 2 (tetCell2Equiv m))⁻¹) = ![wF0⁻¹, wF1⁻¹, wF1⁻¹, wF1⁻¹] := by
    ext m; fin_cases m <;> simp [hwF0, hwF1]
  have hW3inv : (fun m : Fin 1 ↦ (w 3 (tetCell3Equiv m))⁻¹) = ![wT⁻¹] := by
    ext m; fin_cases m; simp [hwT]
  rw [hW1, hW2, hW2inv, hW3inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp only [tetB1Mat, tetB2Mat, tetL2Mat]
     simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
       Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
       Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
       Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.reduceEq, zero_ne_one, one_ne_zero, ↓reduceIte]; ring)

private def tetDiagP (wF0 wF1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 3 * wF1, 0, 0; -1, wF0, 1, 0; 1, -wF0, 1, 1; -1, wF0, 0, 1]

private def tetDiagQ (wF0 wF1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := wF0 + 3 * wF1
  !![wF0 / s, -wF1 / s, wF1 / s, -wF1 / s; 1 / s, 1 / (3 * s), -1 / (3 * s), 1 / (3 * s);
     0, 2 / 3, 1 / 3, -1 / 3; 0, -1 / 3, 1 / 3, 2 / 3]

private lemma tetDiagPQ_inv (wF0 wF1 : ℝ) (hs : wF0 + 3 * wF1 ≠ 0) :
    tetDiagQ wF0 wF1 * tetDiagP wF0 wF1 = 1 ∧ tetDiagP wF0 wF1 * tetDiagQ wF0 wF1 = 1 := by
  have hden : wF0 + wF1 * 3 ≠ 0 ∧ wF0 * 3 + wF1 * 9 ≠ 0 ∧ wF1 * 3 + wF0 ≠ 0 ∧
      wF1 * 9 + wF0 * 3 ≠ 0 := ⟨fun h ↦ hs (by linarith), fun h ↦ hs (by linarith),
    fun h ↦ hs (by linarith), fun h ↦ hs (by linarith)⟩
  rcases hden with ⟨hs', hs3, hs'', hs3'⟩
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp only [tetDiagP, tetDiagQ]
     simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.of_apply,
       Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.reduceEq, zero_ne_one, one_ne_zero, ↓reduceIte]; field_simp; ring))

private lemma tetL2Mat_mul_P {wE1 wE2 wF0 wF1 wT : ℝ}
    (hwF0 : wF0 ≠ 0) (hwF1 : wF1 ≠ 0) (hwT : wT ≠ 0) :
    tetL2Mat wE1 wE2 wF0 wF1 wT * tetDiagP wF0 wF1 =
      tetDiagP wF0 wF1 * Matrix.diagonal ![tetEigUp wF0 wF1 wT, tetEigDownInv wE2 wF0 wF1,
        tetEigDownStd wE1 wE2 wF1, tetEigDownStd wE1 wE2 wF1] := by
  rw [tetEigUp_apply, tetEigDownInv_apply, tetEigDownStd_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp only [tetL2Mat, tetDiagP]
     simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, Matrix.of_apply,
       Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.reduceEq, zero_ne_one, one_ne_zero, ↓reduceIte]; field_simp; ring)

/-- Complete exact characteristic polynomial factorization of `L₂^W` for any `S₃`-symmetric
positive weight family on `tetRips`. -/
theorem tetRips_L2_charpoly_eq {w : ∀ m, tetRips.RealizationCell m → ℝ}
    (hw : tetRips.IsPositiveSimplicialWeight w) {wE1 wE2 wF0 wF1 wT : ℝ}
    (hwE1 : ∀ i : Fin 6, i.1 < 3 → w 1 (tetCell1Equiv i) = wE1)
    (hwE2 : ∀ i : Fin 6, 3 ≤ i.1 → w 1 (tetCell1Equiv i) = wE2)
    (hwF0 : w 2 (tetCell2Equiv 0) = wF0)
    (hwF1 : ∀ i : Fin 4, i ≠ 0 → w 2 (tetCell2Equiv i) = wF1) (hwT : w 3 (tetCell3Equiv 0) = wT) :
    ((chainLaplacianMatrix tetRips w 2).submatrix tetCell2Equiv tetCell2Equiv).charpoly =
      (X - C (tetEigUp wF0 wF1 wT)) * (X - C (tetEigDownInv wE2 wF0 wF1)) *
        (X - C (tetEigDownStd wE1 wE2 wF1)) ^ 2 := by
  have hF0pos : 0 < wF0 := hwF0 ▸ hw 2 (tetCell2Equiv 0)
  have hF1pos : 0 < wF1 := hwF1 1 (by decide) ▸ hw 2 (tetCell2Equiv 1)
  have hTpos : 0 < wT := hwT ▸ hw 3 (tetCell3Equiv 0)
  obtain ⟨hQP, hPQ⟩ := tetDiagPQ_inv wF0 wF1 (by linarith)
  let d : Fin 4 → ℝ := ![tetEigUp wF0 wF1 wT, tetEigDownInv wE2 wF0 wF1,
    tetEigDownStd wE1 wE2 wF1, tetEigDownStd wE1 wE2 wF1]
  have hconj : tetDiagQ wF0 wF1 * tetL2Mat wE1 wE2 wF0 wF1 wT * tetDiagP wF0 wF1 =
      Matrix.diagonal d := by
    rw [Matrix.mul_assoc, tetL2Mat_mul_P hF0pos.ne' hF1pos.ne' hTpos.ne',
      ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [tetRips_L2_submatrix_eq hwE1 hwE2 hwF0 hwF1 hwT, ← charpoly_conj_eq_of_mul_eq_one hPQ,
    hconj, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma tetRips_L2_eigenvalue_eq_of_symm {w : ∀ m, tetRips.RealizationCell m → ℝ}
    (hw : tetRips.IsPositiveSimplicialWeight w) {wE1 wE2 wF0 wF1 wT : ℝ}
    (hwE1 : ∀ i : Fin 6, i.1 < 3 → w 1 (tetCell1Equiv i) = wE1)
    (hwE2 : ∀ i : Fin 6, 3 ≤ i.1 → w 1 (tetCell1Equiv i) = wE2)
    (hwF0 : w 2 (tetCell2Equiv 0) = wF0)
    (hwF1 : ∀ i : Fin 4, i ≠ 0 → w 2 (tetCell2Equiv i) = wF1) (hwT : w 3 (tetCell3Equiv 0) = wT)
    (r : Fin 4 → ℝ) (hmono : Monotone r)
    (hprod : ∏ j : Fin 4, (X - C (r j)) = (X - C (tetEigUp wF0 wF1 wT)) *
      (X - C (tetEigDownInv wE2 wF0 wF1)) * (X - C (tetEigDownStd wE1 wE2 wF1)) ^ 2)
    (i : Fin (Fintype.card (tetRips.RealizationCell 2))) :
    laplacianEigenvalues tetRips w 2 i = r ⟨i.1, lt_of_lt_of_eq i.2 card_tetRips_cell2⟩ :=
  laplacianEigenvalues_eq_of_chain_charpoly tetRips hw 2 4 tetCell2Equiv r hmono
    ((tetRips_L2_charpoly_eq hw hwE1 hwE2 hwF0 hwF1 hwT).trans hprod.symm) i

/-! ### 5. Simplex-volume Hodge star and complete homology of `tetRips` -/

private lemma sqrt_two_bounds :
    (141421 / 100000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private lemma sqrt_three_bounds :
    (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 173206 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Regularized simplex-volume Hodge star `w_k(σ) = |σ|_k + 10⁻⁸` on `tetRips`. -/
def tetVolumeStar : ∀ k, tetRips.RealizationCell k → ℝ :=
  volumeStar tetRips tetPts (10 ^ (-8 : ℤ))
theorem tetVolumeStar_def : tetVolumeStar = volumeStar tetRips tetPts (10 ^ (-8 : ℤ)) := by rfl
@[simp] theorem tetVolumeStar_apply (k : ℕ) (σ : tetRips.RealizationCell k) :
    tetVolumeStar k σ = simplexVolume tetRips tetPts σ + (10 : ℝ) ^ (-8 : ℤ) := by rfl
theorem isPositiveSimplicialWeight_tetVolumeStar :
    tetRips.IsPositiveSimplicialWeight tetVolumeStar :=
  isPositiveSimplicialWeight_volumeStar tetRips tetPts (by norm_num)

private lemma tetVolumeStar_symm_weights :
    (∀ i : Fin 6, i.1 < 3 → tetVolumeStar 1 (tetCell1Equiv i) = 1 + (10 : ℝ) ^ (-8 : ℤ)) ∧
      (∀ i : Fin 6, 3 ≤ i.1 →
        tetVolumeStar 1 (tetCell1Equiv i) = Real.sqrt 2 + (10 : ℝ) ^ (-8 : ℤ)) ∧
      tetVolumeStar 2 (tetCell2Equiv 0) = Real.sqrt 3 / 2 + (10 : ℝ) ^ (-8 : ℤ) ∧
      (∀ i : Fin 4, i ≠ 0 → tetVolumeStar 2 (tetCell2Equiv i) = 1 / 2 + (10 : ℝ) ^ (-8 : ℤ)) ∧
      tetVolumeStar 3 (tetCell3Equiv 0) = 1 / 6 + (10 : ℝ) ^ (-8 : ℤ) :=
  ⟨fun i _ ↦ by rw [tetVolumeStar_apply, simplexVolume_tetCell1, ite_eq_left_iff.mpr (by omega)],
    fun i _ ↦ by rw [tetVolumeStar_apply, simplexVolume_tetCell1, ite_eq_right_iff.mpr (by omega)],
    by rw [tetVolumeStar_apply, simplexVolume_tetCell2_zero],
    fun i hi ↦ by rw [tetVolumeStar_apply, simplexVolume_tetCell2_of_ne_zero hi],
    by rw [tetVolumeStar_apply, simplexVolume_tetCell3]⟩

private lemma tetVolumeStar_eig_bounds :
    let η : ℝ := (10 : ℝ) ^ (-8 : ℤ)
    (7727 / 1000 < tetEigDownInv (Real.sqrt 2 + η) (Real.sqrt 3 / 2 + η) (1 / 2 + η) ∧
        tetEigDownInv (Real.sqrt 2 + η) (Real.sqrt 3 / 2 + η) (1 / 2 + η) < 77275 / 10000) ∧
      (8828 / 1000 < tetEigDownStd (1 + η) (Real.sqrt 2 + η) (1 / 2 + η) ∧
        tetEigDownStd (1 + η) (Real.sqrt 2 + η) (1 / 2 + η) < 88285 / 10000) ∧
      (14196 / 1000 < tetEigUp (Real.sqrt 3 / 2 + η) (1 / 2 + η) (1 / 6 + η) ∧
        tetEigUp (Real.sqrt 3 / 2 + η) (1 / 2 + η) (1 / 6 + η) < 141965 / 10000) := by
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  obtain ⟨h3lo, h3hi⟩ := sqrt_three_bounds
  have hη : (10 : ℝ) ^ (-8 : ℤ) = 1 / 100000000 := by norm_num
  dsimp only; rw [tetEigDownInv_apply, tetEigDownStd_apply, tetEigUp_apply, hη]
  have hF0_pos : (0 : ℝ) < Real.sqrt 3 / 2 + 1 / 100000000 := by linarith
  refine ⟨⟨?_, ?_⟩,
    ⟨(lt_div_iff₀ (by norm_num)).mpr (by linarith), (div_lt_iff₀ (by norm_num)).mpr (by linarith)⟩,
    ⟨(lt_div_iff₀ (by norm_num)).mpr (by linarith), (div_lt_iff₀ (by norm_num)).mpr (by linarith)⟩⟩
  · have := (div_lt_div_iff₀ (by norm_num) hF0_pos).mpr (show 3 * (Real.sqrt 3 / 2 +
      1 / 100000000) < 3 * (173206 / 200000 + 1 / 100000000) by linarith)
    nlinarith
  · have := (div_lt_div_iff₀ hF0_pos (by norm_num)).mpr (show 3 * (173205 / 200000 +
      1 / 100000000) < 3 * (Real.sqrt 3 / 2 + 1 / 100000000) by linarith)
    nlinarith

/-- Exact ordered eigenvalues of the simplex-volume `2`-Laplacian `L₂^W` on `tetRips`. -/
theorem tetRips_volumeStar_L2_eigenvalue_eq
    (i : Fin (Fintype.card (tetRips.RealizationCell 2))) :
    let η : ℝ := (10 : ℝ) ^ (-8 : ℤ)
    let r : Fin 4 → ℝ :=
      ![tetEigDownInv (Real.sqrt 2 + η) (Real.sqrt 3 / 2 + η) (1 / 2 + η),
        tetEigDownStd (1 + η) (Real.sqrt 2 + η) (1 / 2 + η),
        tetEigDownStd (1 + η) (Real.sqrt 2 + η) (1 / 2 + η),
        tetEigUp (Real.sqrt 3 / 2 + η) (1 / 2 + η) (1 / 6 + η)]
    laplacianEigenvalues tetRips tetVolumeStar 2 i =
      r ⟨i.1, lt_of_lt_of_eq i.2 card_tetRips_cell2⟩ := by
  intro η r
  obtain ⟨hwE1, hwE2, hwF0, hwF1, hwT⟩ := tetVolumeStar_symm_weights
  obtain ⟨⟨_, h0hi⟩, ⟨h1lo, h1hi⟩, ⟨h3lo, _⟩⟩ := tetVolumeStar_eig_bounds
  refine tetRips_L2_eigenvalue_eq_of_symm isPositiveSimplicialWeight_tetVolumeStar
    hwE1 hwE2 hwF0 hwF1 hwT r (fun a b hab ↦ ?_) (by
      rw [Fin.prod_univ_four]
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) i
  fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢ <;> linarith

/-- Certified bounds matching the Example 6.5 simplex-volume `L₂` spectrum
`{7.727, 8.828, 8.828, 14.196}`. -/
theorem tetRips_volumeStar_L2_eigenvalues_bounds :
    let h4 : Fintype.card (tetRips.RealizationCell 2) = 4 := card_tetRips_cell2
    let lam₀ := laplacianEigenvalues tetRips tetVolumeStar 2 ⟨0, by omega⟩
    let lam₁ := laplacianEigenvalues tetRips tetVolumeStar 2 ⟨1, by omega⟩
    let lam₂ := laplacianEigenvalues tetRips tetVolumeStar 2 ⟨2, by omega⟩
    let lam₃ := laplacianEigenvalues tetRips tetVolumeStar 2 ⟨3, by omega⟩
    (7727 / 1000 < lam₀ ∧ lam₀ < 7728 / 1000) ∧ (8828 / 1000 < lam₁ ∧ lam₁ < 8829 / 1000) ∧
      lam₂ = lam₁ ∧ (14196 / 1000 < lam₃ ∧ lam₃ < 14197 / 1000) := by
  intro h4 lam₀ lam₁ lam₂ lam₃
  obtain ⟨⟨h0lo, h0hi⟩, ⟨h1lo, h1hi⟩, ⟨h3lo, h3hi⟩⟩ := tetVolumeStar_eig_bounds
  simp only [lam₀, lam₁, lam₂, lam₃, tetRips_volumeStar_L2_eigenvalue_eq, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨h0lo, by linarith⟩, ⟨h1lo, by linarith⟩, trivial, ⟨h3lo, by linarith⟩⟩

/-- The volume-weighted `L₃` spectrum consists of the single eigenvalue matching `λ₃(L₂)` in
`(14.196, 14.197)`. -/
theorem tetRips_volumeStar_L3_eigenvalue_bounds :
    let h1 : Fintype.card (tetRips.RealizationCell 3) = 1 := card_tetRips_cell3
    let h4 : Fintype.card (tetRips.RealizationCell 2) = 4 := card_tetRips_cell2
    let mu₀ := laplacianEigenvalues tetRips tetVolumeStar 3 ⟨0, by omega⟩
    let lam₃ := laplacianEigenvalues tetRips tetVolumeStar 2 ⟨3, by omega⟩
    mu₀ = lam₃ ∧ 14196 / 1000 < mu₀ ∧ mu₀ < 14197 / 1000 := by
  intro h1 h4 mu₀ lam₃
  obtain ⟨_, _, hwF0, hwF1, hwT⟩ := tetVolumeStar_symm_weights
  obtain ⟨_, _, ⟨h3lo, h3hi⟩⟩ := tetVolumeStar_eig_bounds
  have hmu : mu₀ = _ := tetRips_L3_eigenvalue_eq isPositiveSimplicialWeight_tetVolumeStar hwF0 hwF1
    hwT ⟨0, by omega⟩
  have hlam : lam₃ = _ := tetRips_volumeStar_L2_eigenvalue_eq ⟨3, by omega⟩
  dsimp only at hlam; rw [hmu, hlam]; exact ⟨rfl, h3lo, by linarith⟩

/-- Strictly positive `L₂` spectrum implies `β₂(tetRips; ℝ) = 0`. -/
theorem tetRips_bettiNumber_two : tetRips.bettiNumber ℝ 2 = 0 := by
  refine bettiNumber_eq_zero_of_forall_eigenvalue_pos tetRips
    isPositiveSimplicialWeight_tetVolumeStar 2 fun i ↦ ?_
  obtain ⟨⟨h0lo, _⟩, ⟨h1lo, _⟩, ⟨h3lo, _⟩⟩ := tetVolumeStar_eig_bounds
  rw [tetRips_volumeStar_L2_eigenvalue_eq i]
  generalize (⟨i.1, lt_of_lt_of_eq i.2 card_tetRips_cell2⟩ : Fin 4) = j
  fin_cases j <;> simp <;> linarith

/-- Strictly positive `L₃` spectrum implies `β₃(tetRips; ℝ) = 0`. -/
theorem tetRips_bettiNumber_three : tetRips.bettiNumber ℝ 3 = 0 := by
  obtain ⟨_, _, hwF0, hwF1, hwT⟩ := tetVolumeStar_symm_weights
  obtain ⟨_, _, ⟨h3lo, _⟩⟩ := tetVolumeStar_eig_bounds
  refine bettiNumber_eq_zero_of_forall_eigenvalue_pos tetRips
    isPositiveSimplicialWeight_tetVolumeStar 3 fun i ↦ ?_
  rw [tetRips_L3_eigenvalue_eq isPositiveSimplicialWeight_tetVolumeStar hwF0 hwF1 hwT i]; linarith

/-- Euler--Poincare relation `β₀ - β₁ + β₂ - β₃ = 4 - 6 + 4 - 1 = 1` gives `β₁(tetRips; ℝ) = 0`. -/
theorem tetRips_bettiNumber_one : tetRips.bettiNumber ℝ 1 = 0 := by
  have hd : ∀ σ ∈ tetRips, σ.card ≤ 4 := fun σ _ ↦
    (Finset.card_le_univ σ).trans_eq (Fintype.card_fin 4)
  have h1 := tetRips.eulerChar_eq_sum_bettiNumber ℝ hd
  have h2 := tetRips.eulerChar_eq_sum_faceCount (Set.toFinite _) hd
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h1 h2
  rw [tetRips_bettiNumber_zero, tetRips_bettiNumber_two, tetRips_bettiNumber_three] at h1
  rw [tetRips_faceCount_zero, tetRips_faceCount_one, tetRips_faceCount_two,
    tetRips_faceCount_three] at h2; omega

/-! ### 6. Self-witness soft Hodge star and summary theorem -/

/-- Self-witness soft Hodge star `w_k^{soft}(σ) = (s₁(σ; X) + 10⁻⁸) / (|σ|_k + 10⁻⁶)` on
`tetRips`. -/
def tetSoftStar : ∀ k, tetRips.RealizationCell k → ℝ :=
  selfSoftWitnessStar tetRips tetPts 1 (10 ^ (-8 : ℤ)) (10 ^ (-6 : ℤ))
theorem tetSoftStar_def :
    tetSoftStar = selfSoftWitnessStar tetRips tetPts 1 (10 ^ (-8 : ℤ)) (10 ^ (-6 : ℤ)) := by rfl
@[simp] theorem tetSoftStar_apply (k : ℕ) (σ : tetRips.RealizationCell k) :
    tetSoftStar k σ = (softWitnessSupport tetPts tetPts 1 σ.1.1 + (10 : ℝ) ^ (-8 : ℤ)) /
      (simplexVolume tetRips tetPts σ + (10 : ℝ) ^ (-6 : ℤ)) := by rfl
theorem isPositiveSimplicialWeight_tetSoftStar :
    tetRips.IsPositiveSimplicialWeight tetSoftStar :=
  isPositiveSimplicialWeight_selfSoftWitnessStar tetRips tetPts 1 (by norm_num) (by norm_num)

private lemma tet_witness_exp_sum (s : Finset (Fin 4)) (j : Fin 4) (n : ℕ)
    (hn : (∑ x ∈ s, if x = j then 0 else if x = 0 ∨ j = 0 then 1 else 2) = n) :
    Real.exp (-(witnessSqDistSum tetPts s (tetPts j) / 1)) = Real.exp (-1) ^ n := by
  have hsum : witnessSqDistSum tetPts s (tetPts j) = (n : ℝ) := by
    rw [witnessSqDistSum_apply]; simp_rw [dist_sq_tetPts_eq]
    rw [← hn]; push_cast; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
  rw [hsum, div_one, ← Real.exp_nat_mul]; ring_nf

private lemma tet_softWitnessSupport_of_set (s : Finset (Fin 4)) (n₀ n₁ n₂ n₃ : ℕ)
    (hn : (∑ x ∈ s, if x = 0 then 0 else if x = 0 ∨ (0 : Fin 4) = 0 then 1 else 2,
      ∑ x ∈ s, if x = 1 then 0 else if x = 0 ∨ (1 : Fin 4) = 0 then 1 else 2,
      ∑ x ∈ s, if x = 2 then 0 else if x = 0 ∨ (2 : Fin 4) = 0 then 1 else 2,
      ∑ x ∈ s, if x = 3 then 0 else if x = 0 ∨ (3 : Fin 4) = 0 then 1 else 2) =
      (n₀, n₁, n₂, n₃)) :
    softWitnessSupport tetPts tetPts 1 s =
      Real.exp (-1) ^ n₀ + Real.exp (-1) ^ n₁ + Real.exp (-1) ^ n₂ + Real.exp (-1) ^ n₃ := by
  rcases Prod.mk.inj hn with ⟨h0, h123⟩; rcases Prod.mk.inj h123 with ⟨h1, h23⟩
  rcases Prod.mk.inj h23 with ⟨h2, h3⟩
  rw [softWitnessSupport_apply, Fin.sum_univ_four, tet_witness_exp_sum s 0 n₀ h0,
    tet_witness_exp_sum s 1 n₁ h1, tet_witness_exp_sum s 2 n₂ h2, tet_witness_exp_sum s 3 n₃ h3]

private lemma tet_softWitnessSupport_axis {i : Fin 6} (hi : i.1 < 3) :
    softWitnessSupport tetPts tetPts 1 (tetCell1Equiv i).1.1 =
      2 * Real.exp (-1) + 2 * Real.exp (-1) ^ 3 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
  · rw [tetCell1Equiv_val_0, tet_softWitnessSupport_of_set _ 1 1 3 3 (by decide)]; ring
  · rw [tetCell1Equiv_val_1, tet_softWitnessSupport_of_set _ 1 3 1 3 (by decide)]; ring
  · rw [tetCell1Equiv_val_2, tet_softWitnessSupport_of_set _ 1 3 3 1 (by decide)]; ring
  all_goals exact absurd hi (by decide)

private lemma tet_softWitnessSupport_diag {i : Fin 6} (hi : 3 ≤ i.1) :
    softWitnessSupport tetPts tetPts 1 (tetCell1Equiv i).1.1 =
      3 * Real.exp (-1) ^ 2 + Real.exp (-1) ^ 4 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · rw [tetCell1Equiv_val_3, tet_softWitnessSupport_of_set _ 2 2 2 4 (by decide)]; ring
  · rw [tetCell1Equiv_val_4, tet_softWitnessSupport_of_set _ 2 2 4 2 (by decide)]; ring
  · rw [tetCell1Equiv_val_5, tet_softWitnessSupport_of_set _ 2 4 2 2 (by decide)]; ring

private lemma tet_softWitnessSupport_f0 :
    softWitnessSupport tetPts tetPts 1 (tetCell2Equiv 0).1.1 =
      Real.exp (-1) ^ 3 + 3 * Real.exp (-1) ^ 4 := by
  rw [tetCell2Equiv_val_0, tet_softWitnessSupport_of_set _ 3 4 4 4 (by decide)]; ring

private lemma tet_softWitnessSupport_f1 {i : Fin 4} (hi : i ≠ 0) :
    softWitnessSupport tetPts tetPts 1 (tetCell2Equiv i).1.1 =
      Real.exp (-1) ^ 2 + 2 * Real.exp (-1) ^ 3 + Real.exp (-1) ^ 5 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
  · exact absurd rfl hi
  · rw [tetCell2Equiv_val_1, tet_softWitnessSupport_of_set _ 2 5 3 3 (by decide)]; ring
  · rw [tetCell2Equiv_val_2, tet_softWitnessSupport_of_set _ 2 3 5 3 (by decide)]; ring
  · rw [tetCell2Equiv_val_3, tet_softWitnessSupport_of_set _ 2 3 3 5 (by decide)]; ring

private lemma tet_softWitnessSupport_tet :
    softWitnessSupport tetPts tetPts 1 (tetCell3Equiv 0).1.1 =
      Real.exp (-1) ^ 3 + 3 * Real.exp (-1) ^ 5 := by
  rw [tetCell3Equiv_val_0, tet_softWitnessSupport_of_set _ 3 5 5 5 (by decide)]; ring

private lemma tetSoftStar_symm_weights :
    (∀ i : Fin 6, i.1 < 3 → tetSoftStar 1 (tetCell1Equiv i) = tetSoftStar 1 (tetCell1Equiv 0)) ∧
      (∀ i : Fin 6, 3 ≤ i.1 →
        tetSoftStar 1 (tetCell1Equiv i) = tetSoftStar 1 (tetCell1Equiv 3)) ∧
      tetSoftStar 2 (tetCell2Equiv 0) = tetSoftStar 2 (tetCell2Equiv 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        tetSoftStar 2 (tetCell2Equiv i) = tetSoftStar 2 (tetCell2Equiv 1)) ∧
      tetSoftStar 3 (tetCell3Equiv 0) = tetSoftStar 3 (tetCell3Equiv 0) :=
  ⟨fun i hi ↦ by
    rw [tetSoftStar_apply, tetSoftStar_apply, tet_softWitnessSupport_axis hi,
      tet_softWitnessSupport_axis (by decide), simplexVolume_tetCell1, simplexVolume_tetCell1,
      ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by decide)],
    fun i hi ↦ by
      rw [tetSoftStar_apply, tetSoftStar_apply, tet_softWitnessSupport_diag hi,
        tet_softWitnessSupport_diag (by decide), simplexVolume_tetCell1, simplexVolume_tetCell1,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by decide)],
    rfl, fun i hi ↦ by
      rw [tetSoftStar_apply, tetSoftStar_apply, tet_softWitnessSupport_f1 hi,
        tet_softWitnessSupport_f1 (by decide), simplexVolume_tetCell2_of_ne_zero hi,
        simplexVolume_tetCell2_of_ne_zero (by decide)], rfl⟩

private lemma tetSoftStar_weight_intervals :
    ((835330 / 1000000 : ℝ) ≤ tetSoftStar 1 (tetCell1Equiv 0) ∧
        tetSoftStar 1 (tetCell1Equiv 0) ≤ 835333 / 1000000) ∧
      ((300037 / 1000000 : ℝ) ≤ tetSoftStar 1 (tetCell1Equiv 3) ∧
        tetSoftStar 1 (tetCell1Equiv 3) ≤ 300042 / 1000000) ∧
      ((120934 / 1000000 : ℝ) ≤ tetSoftStar 2 (tetCell2Equiv 0) ∧
        tetSoftStar 2 (tetCell2Equiv 0) ≤ 120937 / 1000000) ∧
      ((483291 / 1000000 : ℝ) ≤ tetSoftStar 2 (tetCell2Equiv 1) ∧
        tetSoftStar 2 (tetCell2Equiv 1) ≤ 483295 / 1000000) ∧
      ((419998 / 1000000 : ℝ) ≤ tetSoftStar 3 (tetCell3Equiv 0) ∧
        tetSoftStar 3 (tetCell3Equiv 0) ≤ 420005 / 1000000) := by
  have hb := exp_neg_div_pow_bounds (r := 1) (by norm_num) 1 (by omega) (by norm_num) 10 (by omega)
  dsimp only at hb; rw [pow_one, pow_one] at hb
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  set e : ℝ := Real.exp (-1)
  have he1 : (3678788 / 10000000 : ℝ) ≤ e ∧ e ≤ 3678795 / 10000000 :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds; obtain ⟨h3lo, h3hi⟩ := sqrt_three_bounds
  have he2 : (1353348 / 10000000 : ℝ) ≤ e ^ 2 ∧ e ^ 2 ≤ 1353354 / 10000000 :=
    ⟨by nlinarith [he1.1, he1.2], by nlinarith [he1.1, he1.2]⟩
  have he3 : (497868 / 10000000 : ℝ) ≤ e ^ 3 ∧ e ^ 3 ≤ 497872 / 10000000 := by
    rw [show e ^ 3 = e ^ 2 * e by ring]; exact ⟨by nlinarith, by nlinarith⟩
  have he4 : (183155 / 10000000 : ℝ) ≤ e ^ 4 ∧ e ^ 4 ≤ 183157 / 10000000 := by
    rw [show e ^ 4 = e ^ 3 * e by ring]; exact ⟨by nlinarith, by nlinarith⟩
  have he5 : (67378 / 10000000 : ℝ) ≤ e ^ 5 ∧ e ^ 5 ≤ 67380 / 10000000 := by
    rw [show e ^ 5 = e ^ 4 * e by ring]; exact ⟨by nlinarith, by nlinarith⟩
  have hd2 : (0 : ℝ) < Real.sqrt 2 + 1 / 1000000 := by linarith
  have hd3 : (0 : ℝ) < Real.sqrt 3 / 2 + 1 / 1000000 := by linarith
  rw [tetSoftStar_apply, tet_softWitnessSupport_axis (by decide), simplexVolume_tetCell1,
    tetSoftStar_apply, tet_softWitnessSupport_diag (by decide), simplexVolume_tetCell1,
    tetSoftStar_apply, tet_softWitnessSupport_f0, simplexVolume_tetCell2_zero,
    tetSoftStar_apply, tet_softWitnessSupport_f1 (by decide),
    simplexVolume_tetCell2_of_ne_zero (by decide), tetSoftStar_apply, tet_softWitnessSupport_tet,
    simplexVolume_tetCell3, show (10 : ℝ) ^ (-8 : ℤ) = 1 / 100000000 by norm_num,
    show (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 by norm_num]
  simp only [show (0 : Fin 6).1 < 3 by decide, ↓reduceIte, show ¬ (3 : Fin 6).1 < 3 by decide]
  exact ⟨⟨(le_div_iff₀ (by norm_num)).mpr (by linarith),
      (div_le_iff₀ (by norm_num)).mpr (by linarith)⟩,
    ⟨(le_div_iff₀ hd2).mpr (by linarith), (div_le_iff₀ hd2).mpr (by linarith)⟩,
    ⟨(le_div_iff₀ hd3).mpr (by linarith), (div_le_iff₀ hd3).mpr (by linarith)⟩,
    ⟨(le_div_iff₀ (by norm_num)).mpr (by linarith), (div_le_iff₀ (by norm_num)).mpr (by linarith)⟩,
    ⟨(le_div_iff₀ (by norm_num)).mpr (by linarith), (div_le_iff₀ (by norm_num)).mpr (by linarith)⟩⟩

private lemma tetSoftStar_eig_bounds :
    let wE1 := tetSoftStar 1 (tetCell1Equiv 0)
    let wE2 := tetSoftStar 1 (tetCell1Equiv 3)
    let wF0 := tetSoftStar 2 (tetCell2Equiv 0)
    let wF1 := tetSoftStar 2 (tetCell2Equiv 1)
    let wT := tetSoftStar 3 (tetCell3Equiv 0)
    (37395 / 10000 < tetEigUp wF0 wF1 wT ∧ tetEigUp wF0 wF1 wT < 37405 / 10000) ∧
      (58055 / 10000 < tetEigDownStd wE1 wE2 wF1 ∧
        tetEigDownStd wE1 wE2 wF1 < 58065 / 10000) ∧
      (80635 / 10000 < tetEigDownInv wE2 wF0 wF1 ∧
        tetEigDownInv wE2 wF0 wF1 < 80645 / 10000) := by
  obtain ⟨⟨hE1lo, hE1hi⟩, ⟨hE2lo, hE2hi⟩, ⟨hF0lo, hF0hi⟩, ⟨hF1lo, hF1hi⟩, ⟨hTlo, hThi⟩⟩ :=
    tetSoftStar_weight_intervals
  dsimp only
  have hF0pos : 0 < tetSoftStar 2 (tetCell2Equiv 0) := by linarith
  have hF1pos : 0 < tetSoftStar 2 (tetCell2Equiv 1) := by linarith
  have hTpos : 0 < tetSoftStar 3 (tetCell3Equiv 0) := by linarith
  rw [tetEigUp_apply, tetEigDownStd_apply, tetEigDownInv_apply]
  refine ⟨⟨(lt_div_iff₀ hTpos).mpr (by linarith), (div_lt_iff₀ hTpos).mpr (by linarith)⟩,
    ⟨(lt_div_iff₀ hF1pos).mpr (by linarith), (div_lt_iff₀ hF1pos).mpr (by linarith)⟩, ⟨?_, ?_⟩⟩
  · have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hF0pos hF0hi
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hF1pos hF1hi; nlinarith
  · have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num) hF0lo
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hF1lo; nlinarith

/-- Exact ordered eigenvalues of the self-witness soft-star `2`-Laplacian `L₂^W` on `tetRips`. -/
theorem tetRips_softStar_L2_eigenvalue_eq
    (i : Fin (Fintype.card (tetRips.RealizationCell 2))) :
    let wE1 := tetSoftStar 1 (tetCell1Equiv 0)
    let wE2 := tetSoftStar 1 (tetCell1Equiv 3)
    let wF0 := tetSoftStar 2 (tetCell2Equiv 0)
    let wF1 := tetSoftStar 2 (tetCell2Equiv 1)
    let wT := tetSoftStar 3 (tetCell3Equiv 0)
    let r : Fin 4 → ℝ :=
      ![tetEigUp wF0 wF1 wT, tetEigDownStd wE1 wE2 wF1,
        tetEigDownStd wE1 wE2 wF1, tetEigDownInv wE2 wF0 wF1]
    laplacianEigenvalues tetRips tetSoftStar 2 i =
      r ⟨i.1, lt_of_lt_of_eq i.2 card_tetRips_cell2⟩ := by
  intro wE1 wE2 wF0 wF1 wT r
  obtain ⟨hwE1, hwE2, hwF0, hwF1, hwT⟩ := tetSoftStar_symm_weights
  obtain ⟨⟨_, h0hi⟩, ⟨h1lo, h1hi⟩, ⟨h3lo, _⟩⟩ := tetSoftStar_eig_bounds
  refine tetRips_L2_eigenvalue_eq_of_symm isPositiveSimplicialWeight_tetSoftStar
    hwE1 hwE2 hwF0 hwF1 hwT r (fun a b hab ↦ ?_) (by
      rw [Fin.prod_univ_four]
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) i
  fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢ <;> linarith

/-- Certified bounds matching the Example 6.5 self-witness soft-star `L₂` spectrum
`{3.740, 5.806, 5.806, 8.064}`. -/
theorem tetRips_softStar_L2_eigenvalues_bounds :
    let h4 : Fintype.card (tetRips.RealizationCell 2) = 4 := card_tetRips_cell2
    let lam₀ := laplacianEigenvalues tetRips tetSoftStar 2 ⟨0, by omega⟩
    let lam₁ := laplacianEigenvalues tetRips tetSoftStar 2 ⟨1, by omega⟩
    let lam₂ := laplacianEigenvalues tetRips tetSoftStar 2 ⟨2, by omega⟩
    let lam₃ := laplacianEigenvalues tetRips tetSoftStar 2 ⟨3, by omega⟩
    (3739 / 1000 < lam₀ ∧ lam₀ < 3741 / 1000) ∧ (5805 / 1000 < lam₁ ∧ lam₁ < 5807 / 1000) ∧
      lam₂ = lam₁ ∧ (8063 / 1000 < lam₃ ∧ lam₃ < 8065 / 1000) := by
  intro h4 lam₀ lam₁ lam₂ lam₃
  obtain ⟨⟨h0lo, h0hi⟩, ⟨h1lo, h1hi⟩, ⟨h3lo, h3hi⟩⟩ := tetSoftStar_eig_bounds
  simp only [lam₀, lam₁, lam₂, lam₃, tetRips_softStar_L2_eigenvalue_eq, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial,
    ⟨by linarith, by linarith⟩⟩

/-- The self-witness soft-star `L₃` spectrum consists of the single eigenvalue matching `λ₀(L₂)`
in `(3.739, 3.741)`. -/
theorem tetRips_softStar_L3_eigenvalue_bounds :
    let h1 : Fintype.card (tetRips.RealizationCell 3) = 1 := card_tetRips_cell3
    let h4 : Fintype.card (tetRips.RealizationCell 2) = 4 := card_tetRips_cell2
    let mu₀ := laplacianEigenvalues tetRips tetSoftStar 3 ⟨0, by omega⟩
    let lam₀ := laplacianEigenvalues tetRips tetSoftStar 2 ⟨0, by omega⟩
    mu₀ = lam₀ ∧ 3739 / 1000 < mu₀ ∧ mu₀ < 3741 / 1000 := by
  intro h1 h4 mu₀ lam₀
  obtain ⟨_, _, hwF0, hwF1, hwT⟩ := tetSoftStar_symm_weights
  obtain ⟨⟨h0lo, h0hi⟩, _, _⟩ := tetSoftStar_eig_bounds
  have hmu : mu₀ = _ := tetRips_L3_eigenvalue_eq isPositiveSimplicialWeight_tetSoftStar hwF0 hwF1
    hwT ⟨0, by omega⟩
  have hlam : lam₀ = _ := tetRips_softStar_L2_eigenvalue_eq ⟨0, by omega⟩
  dsimp only at hlam; rw [hmu, hlam]
  simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact ⟨trivial, by linarith, by linarith⟩

/-- Combined summary of Example 6.5 (*Tetrahedral three-dimensional validation*): `15`-simplex
tetrahedral Rips complex, vanishing higher Betti numbers `β₁ = β₂ = β₃ = 0`, and certified `L₂`
and `L₃` spectra for both the simplex-volume and self-witness soft Hodge stars. -/
theorem example_6_5_tetrahedron :
    let h4 : Fintype.card (tetRips.RealizationCell 2) = 4 := card_tetRips_cell2
    let h1 : Fintype.card (tetRips.RealizationCell 3) = 1 := card_tetRips_cell3
    tetRips = ⊤ ∧
      tetRips.faceCount 0 = 4 ∧ tetRips.faceCount 1 = 6 ∧
      tetRips.faceCount 2 = 4 ∧ tetRips.faceCount 3 = 1 ∧
      tetRips.bettiNumber ℝ 0 = 1 ∧ tetRips.bettiNumber ℝ 1 = 0 ∧
      tetRips.bettiNumber ℝ 2 = 0 ∧ tetRips.bettiNumber ℝ 3 = 0 ∧
      (7727 / 1000 < laplacianEigenvalues tetRips tetVolumeStar 2 ⟨0, by omega⟩ ∧
        laplacianEigenvalues tetRips tetVolumeStar 2 ⟨0, by omega⟩ < 7728 / 1000) ∧
      (8828 / 1000 < laplacianEigenvalues tetRips tetVolumeStar 2 ⟨1, by omega⟩ ∧
        laplacianEigenvalues tetRips tetVolumeStar 2 ⟨1, by omega⟩ < 8829 / 1000) ∧
      laplacianEigenvalues tetRips tetVolumeStar 2 ⟨2, by omega⟩ =
        laplacianEigenvalues tetRips tetVolumeStar 2 ⟨1, by omega⟩ ∧
      (14196 / 1000 < laplacianEigenvalues tetRips tetVolumeStar 2 ⟨3, by omega⟩ ∧
        laplacianEigenvalues tetRips tetVolumeStar 2 ⟨3, by omega⟩ < 14197 / 1000) ∧
      laplacianEigenvalues tetRips tetVolumeStar 3 ⟨0, by omega⟩ =
        laplacianEigenvalues tetRips tetVolumeStar 2 ⟨3, by omega⟩ ∧
      (3739 / 1000 < laplacianEigenvalues tetRips tetSoftStar 2 ⟨0, by omega⟩ ∧
        laplacianEigenvalues tetRips tetSoftStar 2 ⟨0, by omega⟩ < 3741 / 1000) ∧
      (5805 / 1000 < laplacianEigenvalues tetRips tetSoftStar 2 ⟨1, by omega⟩ ∧
        laplacianEigenvalues tetRips tetSoftStar 2 ⟨1, by omega⟩ < 5807 / 1000) ∧
      laplacianEigenvalues tetRips tetSoftStar 2 ⟨2, by omega⟩ =
        laplacianEigenvalues tetRips tetSoftStar 2 ⟨1, by omega⟩ ∧
      (8063 / 1000 < laplacianEigenvalues tetRips tetSoftStar 2 ⟨3, by omega⟩ ∧
        laplacianEigenvalues tetRips tetSoftStar 2 ⟨3, by omega⟩ < 8065 / 1000) ∧
      laplacianEigenvalues tetRips tetSoftStar 3 ⟨0, by omega⟩ =
        laplacianEigenvalues tetRips tetSoftStar 2 ⟨0, by omega⟩ := by
  intro h4 h1
  obtain ⟨hv0, hv1, hv2, hv3⟩ := tetRips_volumeStar_L2_eigenvalues_bounds
  obtain ⟨hvL3, _, _⟩ := tetRips_volumeStar_L3_eigenvalue_bounds
  obtain ⟨hs0, hs1, hs2, hs3⟩ := tetRips_softStar_L2_eigenvalues_bounds
  obtain ⟨hsL3, _, _⟩ := tetRips_softStar_L3_eigenvalue_bounds
  exact ⟨tetRips_eq_top, tetRips_faceCount_zero, tetRips_faceCount_one, tetRips_faceCount_two,
    tetRips_faceCount_three, tetRips_bettiNumber_zero, tetRips_bettiNumber_one,
    tetRips_bettiNumber_two, tetRips_bettiNumber_three, hv0, hv1, hv2, hv3, hvL3, hs0, hs1, hs2,
    hs3, hsL3⟩

end Papers.arxiv_2607_18692.Examples
