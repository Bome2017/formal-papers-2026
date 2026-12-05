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

/-!
# Example 6.3 & Remark 6.4: Soft Witness Support and Spectral Effect under Flagification

Formalization of Example 6.3 (Table 1) and Remark 6.4 in Section 6 of Chen and Wilcox
(*Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes*, `arXiv:2607.18692`).
Landmarks `X = {(0,0), (1,0), (1/2, √3/2)}` and edge-midpoint witnesses `Y` under `R_{0.51}`
yield the hollow triangle `D_{0.51}(X, Y)` (`β₀ = β₁ = 1`) and the filled `2`-simplex
`DR_{0.51}(X, Y)` (`β₀ = 1, β₁ = β₂ = 0`). At `t = 0.2, η = δ = 10⁻⁸`, we prove exact witness
counts, `D*`, `s_t`, volumes, certified Table 1 bounds, and exact `L_1` spectra for binary and
soft witness Hodge stars (`{0, 6, 6}`, `{6, 6, 1.30 × 10⁸}`, `{18.73, 18.73, 21.43}`).

## Source correspondence

- `paper_hodge_star.tex`, Section 6, Example 6.3 (`\label{tab:witness-separation}`) and Remark 6.4.
-/

public section

noncomputable section

open Filter Polynomial Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_18692.Examples

open AbstractSimplicialComplex

/-! ### 1. Equilateral triangle landmarks, edge-midpoint witnesses, and relation `R_{0.51}` -/

/-- Unit equilateral triangle landmarks `X = {(0,0), (1,0), (1/2, √3/2)}` in `ℝ²`. -/
def triLandmarks : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => r2Pt 0 0 | 1 => r2Pt 1 0 | 2 => r2Pt (1 / 2) (Real.sqrt 3 / 2)
/-- Definitional equation for `triLandmarks`. -/
theorem triLandmarks_def : triLandmarks = fun i : Fin 3 ↦ match i with
    | 0 => r2Pt 0 0 | 1 => r2Pt 1 0 | 2 => r2Pt (1 / 2) (Real.sqrt 3 / 2) := by rfl
@[simp, grind =] theorem triLandmarks_zero : triLandmarks 0 = r2Pt 0 0 := by rfl
@[simp, grind =] theorem triLandmarks_one : triLandmarks 1 = r2Pt 1 0 := by rfl
@[simp, grind =] theorem triLandmarks_two :
    triLandmarks 2 = r2Pt (1 / 2) (Real.sqrt 3 / 2) := by rfl

/-- Edge-midpoint witnesses `Y = {(1/2, 0), (3/4, √3/4), (1/4, √3/4)}` in `ℝ²`. -/
def triWitnesses : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => r2Pt (1 / 2) 0 | 1 => r2Pt (3 / 4) (Real.sqrt 3 / 4) | 2 => r2Pt (1 / 4) (Real.sqrt 3 / 4)
/-- Definitional equation for `triWitnesses`. -/
theorem triWitnesses_def : triWitnesses = fun j : Fin 3 ↦ match j with
    | 0 => r2Pt (1 / 2) 0 | 1 => r2Pt (3 / 4) (Real.sqrt 3 / 4)
    | 2 => r2Pt (1 / 4) (Real.sqrt 3 / 4) := by rfl
@[simp, grind =] theorem triWitnesses_zero : triWitnesses 0 = r2Pt (1 / 2) 0 := by rfl
@[simp, grind =] theorem triWitnesses_one :
    triWitnesses 1 = r2Pt (3 / 4) (Real.sqrt 3 / 4) := by rfl
@[simp, grind =] theorem triWitnesses_two :
    triWitnesses 2 = r2Pt (1 / 4) (Real.sqrt 3 / 4) := by rfl

/-- Squared Euclidean distances between landmarks: `0` on the diagonal and `1` on every edge. -/
theorem dist_sq_triLandmarks (i j : Fin 3) :
    dist (triLandmarks i) (triLandmarks j) ^ 2 = if i = j then 0 else 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [dist_sq_r2Pt] <;> nlinarith
/-- Every pair of distinct landmarks lies at unit Euclidean distance `1`. -/
theorem dist_triLandmarks_of_ne {i j : Fin 3} (h : i ≠ j) :
    dist (triLandmarks i) (triLandmarks j) = 1 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_triLandmarks,
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), Real.sqrt_one]
/-- Squared Euclidean distances between landmarks `x_i` and midpoint witnesses `y_j`. -/
theorem dist_sq_triLandmarks_triWitnesses (i j : Fin 3) :
    dist (triLandmarks i) (triWitnesses j) ^ 2 =
      if j = i ∨ (j.1 + 1) % 3 = i.1 then 1 / 4 else 3 / 4 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [dist_sq_r2Pt] <;> nlinarith
/-- Exact characterization of `R_{0.51}`: entry `(i, j)` of `[[1,0,1],[1,1,0],[0,1,1]]` is `1`. -/
theorem metricRel_tri_iff (i j : Fin 3) :
    PreDowker.metricRel triLandmarks triWitnesses (51 / 100) i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by
  rw [PreDowker.metricRel_iff, ← sq_le_sq₀ dist_nonneg (by norm_num),
    dist_sq_triLandmarks_triWitnesses]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- The `0`/`1` incidence matrix of `R_{0.51}` is `[[1,0,1],[1,1,0],[0,1,1]]`. -/
theorem triIncidenceMatrix :
    Matrix.of (fun i j : Fin 3 ↦
      let := Classical.propDecidable
      if PreDowker.metricRel triLandmarks triWitnesses (51 / 100) i j then (1 : ℕ) else 0) =
      !![1, 0, 1; 1, 1, 0; 0, 1, 1] := by
  ext i j; simp only [Matrix.of_apply, metricRel_tri_iff]; fin_cases i <;> fin_cases j <;> decide
/-- Vertex coverage for `R_{0.51}`: every landmark `x_i` is witnessed by `y_i`. -/
theorem triCov : ∀ i : Fin 3, ∃ j : Fin 3, dist (triLandmarks i) (triWitnesses j) ≤ 51 / 100 :=
  fun i ↦ ⟨i, (metricRel_tri_iff i i).mpr (by fin_cases i <;> simp)⟩

/-! ### 2. Dowker complex `D_{0.51}` and flagified Dowker--Rips complex `DR_{0.51}` -/

/-- Metric Dowker complex `D_{0.51}(X, Y)` (hollow triangle: `3` vertices, `3` edges). -/
def triDowker : AbstractSimplicialComplex (Fin 3) :=
  metricDowker triLandmarks triWitnesses (51 / 100) triCov
/-- Definitional equation for `triDowker`. -/
theorem triDowker_def :
    triDowker = metricDowker triLandmarks triWitnesses (51 / 100) triCov := by rfl

/-- Flagified Dowker--Rips complex `DR_{0.51}(X, Y)` (filled `2`-simplex `⊤`). -/
def triDowkerRips : AbstractSimplicialComplex (Fin 3) :=
  metricDowkerRips triLandmarks triWitnesses (51 / 100) triCov
/-- Definitional equation for `triDowkerRips`. -/
theorem triDowkerRips_def :
    triDowkerRips = metricDowkerRips triLandmarks triWitnesses (51 / 100) triCov := by rfl

private lemma triCovRel :
    ∀ i : Fin 3, ∃ j : Fin 3, PreDowker.metricRel triLandmarks triWitnesses (51 / 100) i j := triCov

/-- Exact simplex membership in `triDowker`: all nonempty proper subsets of `Fin 3`. -/
theorem mem_triDowker_iff (σ : Finset (Fin 3)) :
    σ ∈ triDowker ↔ σ.Nonempty ∧ σ ≠ Finset.univ := by
  rw [triDowker_def]
  change σ ∈ dowker (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) triCovRel ↔ _
  rw [mem_dowker_iff]; refine and_congr_right fun _ ↦ ?_
  simp only [Set.Nonempty, PreDowker.mem_witnessSet_iff, metricRel_tri_iff]; decide +revert
/-- The full triangle `{0, 1, 2}` is absent from `triDowker`. -/
theorem univ_notMem_triDowker : (Finset.univ : Finset (Fin 3)) ∉ triDowker := by
  rw [mem_triDowker_iff]; simp
/-- Every simplex in `triDowker` has cardinality at most `2`. -/
theorem triDowker_card_le_two {σ : Finset (Fin 3)} (hσ : σ ∈ triDowker) : σ.card ≤ 2 := by
  by_contra h
  have hc : σ.card = Fintype.card (Fin 3) :=
    le_antisymm (Finset.card_le_univ σ) (by rw [Fintype.card_fin]; omega)
  exact ((mem_triDowker_iff σ).mp hσ).2 (Finset.eq_univ_of_card σ hc)
/-- `triDowker` has no `2`-simplices. -/
theorem isEmpty_triDowker_cell_two : IsEmpty (triDowker.RealizationCell 2) :=
  ⟨fun c ↦ by have h := triDowker_card_le_two c.1.2; have hc := c.2; omega⟩
/-- Exact simplex membership in `triDowkerRips`: every nonempty subset of `Fin 3`. -/
theorem mem_triDowkerRips_iff (σ : Finset (Fin 3)) : σ ∈ triDowkerRips ↔ σ.Nonempty := by
  rw [triDowkerRips_def]
  change σ ∈ dowkerRips (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) triCovRel ↔ _
  rw [mem_dowkerRips_iff]; simp only [metricRel_tri_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u _ v _ huv ↦ ?_⟩⟩
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
/-- `triDowkerRips` is the full `2`-simplex `⊤` on `Fin 3`. -/
theorem triDowkerRips_eq_top : triDowkerRips = ⊤ :=
  le_antisymm le_top fun σ hσ ↦ (mem_triDowkerRips_iff σ).mpr hσ

private def fin3VertEquiv (K : AbstractSimplicialComplex (Fin 3)) :
    Fin 3 ≃ K.RealizationCell 0 :=
  ⟨RealizationCell.vertex K, (·.vertexEmbedding 0), fun i ↦ by simp, fun c ↦ c.eq_vertex.symm⟩

private def fin3EdgeCell (K : AbstractSimplicialComplex (Fin 3))
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ K) (h02 : ({0, 2} : Finset (Fin 3)) ∈ K)
    (h12 : ({1, 2} : Finset (Fin 3)) ∈ K) : Fin 3 → K.RealizationCell 1
  | 0 => mkCell K 1 {0, 1} h01 (by decide)
  | 1 => mkCell K 1 {0, 2} h02 (by decide)
  | 2 => mkCell K 1 {1, 2} h12 (by decide)

private def fin3EdgeEquiv (K : AbstractSimplicialComplex (Fin 3))
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ K) (h02 : ({0, 2} : Finset (Fin 3)) ∈ K)
    (h12 : ({1, 2} : Finset (Fin 3)) ∈ K) : Fin 3 ≃ K.RealizationCell 1 :=
  have h1 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  ⟨fin3EdgeCell K h01 h02 h12,
    fun c ↦ if c.1.1 = {0, 1} then 0 else if c.1.1 = {0, 2} then 1 else 2,
    fun i ↦ by fin_cases i <;> simp [fin3EdgeCell, h1, h2, h3],
    fun c ↦ by
      have hcard : c.1.1.card = 2 := c.2
      have hcases : c.1.1 = {0, 1} ∨ c.1.1 = {0, 2} ∨ c.1.1 = {1, 2} := by
        generalize c.1.1 = σ at hcard; revert σ; decide
      rcases hcases with h | h | h <;>
        exact RealizationCell.ext (by dsimp only; rw [h]; simp [fin3EdgeCell, h1, h2, h3])⟩

/-- Vertex enumeration `Fin 3 ≃ triDowker.RealizationCell 0`. -/
def triDowkerVertEquiv : Fin 3 ≃ triDowker.RealizationCell 0 := fin3VertEquiv triDowker
/-- Edge enumeration `Fin 3 ≃ triDowker.RealizationCell 1` ordering `{0,1}, {0,2}, {1,2}`. -/
def triDowkerEdgeEquiv : Fin 3 ≃ triDowker.RealizationCell 1 :=
  fin3EdgeEquiv triDowker ((mem_triDowker_iff _).mpr (by decide))
    ((mem_triDowker_iff _).mpr (by decide)) ((mem_triDowker_iff _).mpr (by decide))
/-- Vertex enumeration `Fin 3 ≃ triDowkerRips.RealizationCell 0`. -/
def triDowkerRipsVertEquiv : Fin 3 ≃ triDowkerRips.RealizationCell 0 := fin3VertEquiv triDowkerRips
/-- Edge enumeration `Fin 3 ≃ triDowkerRips.RealizationCell 1` ordering `{0,1}, {0,2}, {1,2}`. -/
def triDowkerRipsEdgeEquiv : Fin 3 ≃ triDowkerRips.RealizationCell 1 :=
  fin3EdgeEquiv triDowkerRips ((mem_triDowkerRips_iff _).mpr (by decide))
    ((mem_triDowkerRips_iff _).mpr (by decide)) ((mem_triDowkerRips_iff _).mpr (by decide))

/-- `Fintype` instance on `triDowker.RealizationCell 1`. -/
instance instFintypeTriDowkerCell1 : Fintype (triDowker.RealizationCell 1) :=
  Fintype.ofEquiv (Fin 3) triDowkerEdgeEquiv
/-- `DecidableEq` instance on `triDowker.RealizationCell 1`. -/
instance instDecidableEqTriDowkerCell1 : DecidableEq (triDowker.RealizationCell 1) :=
  triDowkerEdgeEquiv.symm.decidableEq
/-- `Fintype` instance on `triDowkerRips.RealizationCell 1`. -/
instance instFintypeTriDowkerRipsCell1 : Fintype (triDowkerRips.RealizationCell 1) :=
  Fintype.ofEquiv (Fin 3) triDowkerRipsEdgeEquiv
/-- `DecidableEq` instance on `triDowkerRips.RealizationCell 1`. -/
instance instDecidableEqTriDowkerRipsCell1 : DecidableEq (triDowkerRips.RealizationCell 1) :=
  triDowkerRipsEdgeEquiv.symm.decidableEq

/-- The unique `2`-cell `{0, 1, 2}` of `triDowkerRips`. -/
def triFaceCell : triDowkerRips.RealizationCell 2 :=
  mkCell triDowkerRips 2 {0, 1, 2} ((mem_triDowkerRips_iff _).mpr (by decide)) (by decide)
@[simp] theorem triFaceCell_val : triFaceCell.1.1 = {0, 1, 2} := by rfl

/-- The edge `{0, 1}` as a `1`-cell of `triDowkerRips`. -/
def triEdge01Cell : triDowkerRips.RealizationCell 1 := triDowkerRipsEdgeEquiv 0
@[simp] theorem triEdge01Cell_val : triEdge01Cell.1.1 = {0, 1} := by rfl

private lemma cell_two_eq_univ (c : triDowkerRips.RealizationCell 2) : c.1.1 = {0, 1, 2} := by
  have hcard : c.1.1.card = 3 := c.2; generalize c.1.1 = σ at hcard; revert σ; decide

/-- Triangle enumeration `Fin 1 ≃ triDowkerRips.RealizationCell 2`. -/
def triDowkerRipsTriEquiv : Fin 1 ≃ triDowkerRips.RealizationCell 2 :=
  ⟨fun _ ↦ triFaceCell, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _,
    fun c ↦ RealizationCell.ext (cell_two_eq_univ c).symm⟩

/-- `triDowker` has `3` vertices. -/
theorem triDowker_faceCount_zero : triDowker.faceCount 0 = 3 :=
  faceCount_eq_card_equiv triDowker triDowkerVertEquiv
/-- `triDowker` has `3` edges. -/
theorem triDowker_faceCount_one : triDowker.faceCount 1 = 3 :=
  faceCount_eq_card_equiv triDowker triDowkerEdgeEquiv
/-- `triDowker` has `0` triangles. -/
theorem triDowker_faceCount_two : triDowker.faceCount 2 = 0 := by
  have := isEmpty_triDowker_cell_two
  exact faceCount_eq_card_equiv triDowker (Equiv.equivOfIsEmpty (Fin 0) _)
/-- `triDowkerRips` has `3` vertices. -/
theorem triDowkerRips_faceCount_zero : triDowkerRips.faceCount 0 = 3 :=
  faceCount_eq_card_equiv triDowkerRips triDowkerRipsVertEquiv
/-- `triDowkerRips` has `3` edges. -/
theorem triDowkerRips_faceCount_one : triDowkerRips.faceCount 1 = 3 :=
  faceCount_eq_card_equiv triDowkerRips triDowkerRipsEdgeEquiv
/-- `triDowkerRips` has `1` triangle. -/
theorem triDowkerRips_faceCount_two : triDowkerRips.faceCount 2 = 1 :=
  faceCount_eq_card_equiv triDowkerRips triDowkerRipsTriEquiv

private theorem bettiNumber_zero_fin3_of_edges {K : AbstractSimplicialComplex (Fin 3)}
    (h10 : ({1, 0} : Finset (Fin 3)) ∈ K) (h20 : ({2, 0} : Finset (Fin 3)) ∈ K) :
    K.bettiNumber ℝ 0 = 1 := by
  refine bettiNumber_zero_eq_one_of_spans_sub (0 : Fin 3) fun w ↦ ?_
  match w with
  | 0 => rw [sub_self]; exact Submodule.zero_mem _
  | 1 => exact vertex_sub_mem_range_boundary_zero (by decide) h10
  | 2 => exact vertex_sub_mem_range_boundary_zero (by decide) h20

/-- `triDowker` is connected: `β₀(triDowker; ℝ) = 1`. -/
theorem triDowker_bettiNumber_zero : triDowker.bettiNumber ℝ 0 = 1 :=
  bettiNumber_zero_fin3_of_edges ((mem_triDowker_iff _).mpr (by decide))
    ((mem_triDowker_iff _).mpr (by decide))

/-- `triDowker` has a single `1`-cycle: `β₁(triDowker; ℝ) = 1`. -/
theorem triDowker_bettiNumber_one : triDowker.bettiNumber ℝ 1 = 1 := by
  have he := bettiNumber_one_eq_of_card_le_two (K := triDowker)
    (fun _ h ↦ triDowker_card_le_two h) (Set.toFinite _)
  rw [triDowker_faceCount_zero, triDowker_faceCount_one, triDowker_bettiNumber_zero] at he; omega

/-- `triDowkerRips` is connected: `β₀(triDowkerRips; ℝ) = 1`. -/
theorem triDowkerRips_bettiNumber_zero : triDowkerRips.bettiNumber ℝ 0 = 1 :=
  bettiNumber_zero_fin3_of_edges ((mem_triDowkerRips_iff _).mpr (by decide))
    ((mem_triDowkerRips_iff _).mpr (by decide))

/-! ### 3. Witness counts, `D*`, soft support `s_t`, volumes, and Table 1 certified bounds -/

/-- Every vertex `{i}` has exactly `2` witnesses in `R_{0.51}`. -/
theorem witnessCount_tri_vertex (i : Fin 3) :
    witnessCount (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) {i} = 2 := by classical
  rw [witnessCount_def]
  simp only [PreDowker.mem_witnessSet_iff, Finset.mem_singleton, forall_eq, metricRel_tri_iff]
  fin_cases i <;> decide

/-- Every edge `{a, b}` (`a ≠ b`) has exactly `1` common witness in `R_{0.51}`. -/
theorem witnessCount_tri_edge {a b : Fin 3} (hab : a ≠ b) :
    witnessCount (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) {a, b} = 1 := by
  classical
  rw [witnessCount_def]
  simp only [PreDowker.mem_witnessSet_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, metricRel_tri_iff]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- The flagified-only triangle `{0, 1, 2}` has `0` common witnesses in `R_{0.51}`. -/
theorem witnessCount_tri_face :
    witnessCount (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) {0, 1, 2} = 0 := by
  classical
  rw [witnessCount_def]
  simp only [PreDowker.mem_witnessSet_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, metricRel_tri_iff]; decide

/-- Squared-distance sum `D({0, 1}, y_j)`: `1/2` at `y_0` and `1` at `y_1, y_2`. -/
theorem witnessSqDistSum_edge01_apply (j : Fin 3) :
    witnessSqDistSum triLandmarks {0, 1} (triWitnesses j) = if j = 0 then 1 / 2 else 1 := by
  rw [witnessSqDistSum_apply, Finset.sum_pair (by decide)]
  simp_rw [dist_sq_triLandmarks_triWitnesses]; fin_cases j <;> simp <;> norm_num

/-- Minimum squared-distance defect `D*({0, 1}) = 1/2` (attained at `y_0`). -/
theorem minWitnessSqDist_edge01 : minWitnessSqDist triLandmarks triWitnesses {0, 1} = 1 / 2 :=
  le_antisymm ((minWitnessSqDist_le _ _ _ 0).trans_eq (by
      rw [witnessSqDistSum_edge01_apply]; simp))
    ((le_minWitnessSqDist_iff _ _ _ _).mpr fun j ↦ by
      rw [witnessSqDistSum_edge01_apply]; split_ifs <;> norm_num)
/-- Squared-distance sum `D({0, 1, 2}, y_j) = 5/4` for every witness `y_j`. -/
theorem witnessSqDistSum_tri_apply (j : Fin 3) :
    witnessSqDistSum triLandmarks {0, 1, 2} (triWitnesses j) = 5 / 4 := by
  rw [witnessSqDistSum_apply, show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide,
    Fin.sum_univ_three]
  simp_rw [dist_sq_triLandmarks_triWitnesses]; fin_cases j <;> simp <;> norm_num
/-- Minimum squared-distance defect `D*({0, 1, 2}) = 5/4`. -/
theorem minWitnessSqDist_tri : minWitnessSqDist triLandmarks triWitnesses {0, 1, 2} = 5 / 4 :=
  le_antisymm ((minWitnessSqDist_le _ _ _ 0).trans_eq (witnessSqDistSum_tri_apply 0))
    ((le_minWitnessSqDist_iff _ _ _ _).mpr fun j ↦ (witnessSqDistSum_tri_apply j).ge)

/-- Exact soft witness support of any vertex `{i}` at `t = 1 / 5`. -/
theorem softWitnessSupport_tri_vertex (i : Fin 3) :
    softWitnessSupport triLandmarks triWitnesses (1 / 5) {i} =
      2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) := by
  rw [softWitnessSupport_apply, Fin.sum_univ_three]
  simp only [witnessSqDistSum_apply, Finset.sum_singleton, dist_sq_triLandmarks_triWitnesses]
  fin_cases i <;> simp <;> norm_num <;> ring
/-- Exact soft witness support of any edge `{a, b}` (`a ≠ b`) at `t = 1 / 5`. -/
theorem softWitnessSupport_tri_edge {a b : Fin 3} (hab : a ≠ b) :
    softWitnessSupport triLandmarks triWitnesses (1 / 5) {a, b} =
      Real.exp (-(5 / 2)) + 2 * Real.exp (-5) := by
  rw [softWitnessSupport_apply, Fin.sum_univ_three]
  simp only [witnessSqDistSum_apply, Finset.sum_pair hab, dist_sq_triLandmarks_triWitnesses]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp; norm_num; ring)
/-- Exact soft witness support of the flagified triangle `{0, 1, 2}` at `t = 1 / 5`. -/
theorem softWitnessSupport_tri_face :
    softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1, 2} = 3 * Real.exp (-(25 / 4)) := by
  rw [softWitnessSupport_apply, Fin.sum_univ_three]
  simp only [witnessSqDistSum_tri_apply]; norm_num; ring

/-- Every `1`-cell on `triLandmarks` has Euclidean length `1`. -/
theorem simplexVolume_tri_one (K : AbstractSimplicialComplex (Fin 3)) (c : K.RealizationCell 1) :
    simplexVolume K triLandmarks c = 1 := by
  rw [simplexVolume_one]
  exact dist_triLandmarks_of_ne (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne
/-- Every `2`-cell of `triDowkerRips` has Euclidean area `√3 / 4`. -/
theorem simplexVolume_tri_two (c : triDowkerRips.RealizationCell 2) :
    simplexVolume triDowkerRips triLandmarks c = Real.sqrt 3 / 4 := by
  rw [simplexVolume_two_heron]
  have h01 := (c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)).ne
  have h12 := (c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)).ne
  have h02 := (c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 2)).ne
  simp only [dist_triLandmarks_of_ne h01, dist_triLandmarks_of_ne h12, dist_triLandmarks_of_ne h02]
  rw [show ((1 + 1 + 1) / 2 * ((1 + 1 + 1) / 2 - 1) * ((1 + 1 + 1) / 2 - 1) *
      ((1 + 1 + 1) / 2 - 1) : ℝ) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num),
    show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma sqrt_three_bounds :
    (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma exp_neg_five_fourths_bounds :
    (286503 / 1000000 : ℝ) < Real.exp (-(5 / 4)) ∧
      Real.exp (-(5 / 4)) < (286505 / 1000000 : ℝ) := by
  have hb := exp_neg_div_pow_bounds (r := (5 / 4 : ℝ)) (by norm_num) 2 (by omega)
    (by norm_num) 8 (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma exp_pow_bounds (k : ℕ) (hk : k ≠ 0) :
    (286503 / 1000000 : ℝ) ^ k < Real.exp (-((k : ℝ) * (5 / 4))) ∧
      Real.exp (-((k : ℝ) * (5 / 4))) < (286505 / 1000000 : ℝ) ^ k := by
  obtain ⟨hlo, hhi⟩ := exp_neg_five_fourths_bounds
  rw [show Real.exp (-((k : ℝ) * (5 / 4))) = Real.exp (-(5 / 4 : ℝ)) ^ k by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact ⟨pow_lt_pow_left₀ hlo (by norm_num) hk, pow_lt_pow_left₀ hhi (Real.exp_pos _).le hk⟩

private lemma soft_vertex_bounds :
    (59652 / 100000 : ℝ) < 2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) ∧
      2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) < (59654 / 100000 : ℝ) := by
  have h1 := exp_neg_five_fourths_bounds; have h3 := exp_pow_bounds 3 (by omega)
  norm_num at h3; exact ⟨by linarith, by linarith⟩
private lemma soft_edge_bounds :
    (95559 / 1000000 : ℝ) < Real.exp (-(5 / 2)) + 2 * Real.exp (-5) ∧
      Real.exp (-(5 / 2)) + 2 * Real.exp (-5) < (95562 / 1000000 : ℝ) := by
  have h2 := exp_pow_bounds 2 (by omega); have h4 := exp_pow_bounds 4 (by omega)
  norm_num at h2 h4; exact ⟨by linarith, by linarith⟩
private lemma soft_tri_bounds :
    (5791 / 1000000 : ℝ) < 3 * Real.exp (-(25 / 4)) ∧
      3 * Real.exp (-(25 / 4)) < (5792 / 1000000 : ℝ) := by
  have h5 := exp_pow_bounds 5 (by omega); norm_num at h5; exact ⟨by linarith, by linarith⟩

/-- Table 1 certified bounds on `s_{0.2}({0, 1}; Y)` (rounds to `9.56 × 10⁻²`). -/
theorem softWitnessSupport_edge01_bounds :
    955 / 10000 < softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1} ∧
      softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1} < 957 / 10000 := by
  rw [softWitnessSupport_tri_edge (by decide)]
  exact ⟨by linarith [soft_edge_bounds.1], by linarith [soft_edge_bounds.2]⟩

/-- Table 1 certified bounds on `-t log s_t({0, 1}; Y)` at `t = 0.2` (rounds to `0.470`). -/
theorem neg_t_log_softWitnessSupport_edge01_bounds :
    469 / 1000 < -(1 / 5) * Real.log (softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1}) ∧
      -(1 / 5) * Real.log (softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1}) <
        470 / 1000 := by
  set s := softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1}
  have hs_pos : 0 < s := softWitnessSupport_pos _ _ _ _
  obtain ⟨hlo_s, hhi_s⟩ := (softWitnessSupport_tri_edge (by decide) : s = _) ▸ soft_edge_bounds
  have hexp_lo : Real.exp (-(47 / 20 : ℝ)) < (95559 / 1000000 : ℝ) := by
    have hb := (exp_neg_div_pow_bounds (r := 47 / 20) (by norm_num) 3 (by omega)
      (by norm_num) 6 (by omega)).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; linarith
  have hexp_hi : (95562 / 1000000 : ℝ) < Real.exp (-(469 / 200 : ℝ)) := by
    have hb := (exp_neg_div_pow_bounds (r := 469 / 200) (by norm_num) 3 (by omega)
      (by norm_num) 7 (by omega)).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; linarith
  have h1 : -(47 / 20 : ℝ) < Real.log s :=
    (Real.exp_lt_exp.mp (by rw [Real.exp_log hs_pos]; exact hexp_lo.trans hlo_s))
  have h2 : Real.log s < -(469 / 200 : ℝ) :=
    (Real.exp_lt_exp.mp (by rw [Real.exp_log hs_pos]; exact hhi_s.trans hexp_hi))
  exact ⟨by linarith, by linarith⟩
/-- Table 1 certified bounds on `w^{soft}({0, 1})` at `t = 0.2, η = δ = 10⁻⁸` (`≈ 9.56e-2`). -/
theorem softWitnessStar_edge01_bounds :
    955 / 10000 < softWitnessStar triDowkerRips triLandmarks triWitnesses
        (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) 1 triEdge01Cell ∧
      softWitnessStar triDowkerRips triLandmarks triWitnesses
        (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) 1 triEdge01Cell < 957 / 10000 := by
  rw [softWitnessStar_apply, triEdge01Cell_val, simplexVolume_tri_one,
    softWitnessSupport_tri_edge (by decide)]
  obtain ⟨hlo, hhi⟩ := soft_edge_bounds; have hd : (0 : ℝ) < 1 + 1 / 10 ^ 8 := by norm_num
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]; exact ⟨by linarith, by linarith⟩
/-- Table 1 certified bounds on `s_{0.2}({0, 1, 2}; Y)` (rounds to `5.79 × 10⁻³`). -/
theorem softWitnessSupport_tri_bounds :
    578 / 100000 < softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1, 2} ∧
      softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1, 2} < 580 / 100000 := by
  rw [softWitnessSupport_tri_face]
  exact ⟨by linarith [soft_tri_bounds.1], by linarith [soft_tri_bounds.2]⟩
/-- Table 1 certified bounds on `-t log s_t({0, 1, 2}; Y)` at `t = 0.2` (rounds to `1.030`). -/
theorem neg_t_log_softWitnessSupport_tri_bounds :
    1029 / 1000 <
        -(1 / 5) * Real.log (softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1, 2}) ∧
      -(1 / 5) * Real.log (softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1, 2}) <
        1031 / 1000 := by
  rw [softWitnessSupport_tri_face,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlo3 : Real.exp (-(221 / 200 : ℝ)) < (1 / 3 : ℝ) := by
    have hb := (exp_neg_div_pow_bounds (r := 221 / 200) (by norm_num) 2 (by omega)
      (by norm_num) 6 (by omega)).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; linarith
  have hhi3 : (1 / 3 : ℝ) < Real.exp (-(219 / 200 : ℝ)) := by
    have hb := (exp_neg_div_pow_bounds (r := 219 / 200) (by norm_num) 2 (by omega)
      (by norm_num) 6 (by omega)).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; linarith
  have hexp3 : Real.exp (-(Real.log 3)) = (1 / 3 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h1 : -(Real.log 3) < -(219 / 200 : ℝ) := Real.exp_lt_exp.mp (hexp3.symm ▸ hhi3)
  have h2 : -(221 / 200 : ℝ) < -(Real.log 3) := Real.exp_lt_exp.mp (hexp3.symm ▸ hlo3)
  exact ⟨by linarith, by linarith⟩

/-- Table 1 certified bounds on `w^{soft}({0, 1, 2})` at `t = 0.2, η = δ = 10⁻⁸` (`≈ 1.34e-2`). -/
theorem softWitnessStar_tri_bounds :
    133 / 10000 < softWitnessStar triDowkerRips triLandmarks triWitnesses
        (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) 2 triFaceCell ∧
      softWitnessStar triDowkerRips triLandmarks triWitnesses
        (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) 2 triFaceCell < 135 / 10000 := by
  rw [softWitnessStar_apply, triFaceCell_val, simplexVolume_tri_two, softWitnessSupport_tri_face]
  obtain ⟨hlo_s, hhi_s⟩ := soft_tri_bounds; obtain ⟨hlo3, hhi3⟩ := sqrt_three_bounds
  have hd : (0 : ℝ) < Real.sqrt 3 / 4 + 1 / 10 ^ 8 := by linarith
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict separation of minimum squared-distance defects: `D*({0, 1}) < D*({0, 1, 2})`. -/
theorem minWitnessSqDist_edge01_lt_tri :
    minWitnessSqDist triLandmarks triWitnesses {0, 1} <
      minWitnessSqDist triLandmarks triWitnesses {0, 1, 2} := by
  rw [minWitnessSqDist_edge01, minWitnessSqDist_tri]; norm_num
/-- Strict separation of soft witness supports: `s_{0.2}({0, 1, 2}; Y) < s_{0.2}({0, 1}; Y)`. -/
theorem softWitnessSupport_tri_lt_edge01 :
    softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1, 2} <
      softWitnessSupport triLandmarks triWitnesses (1 / 5) {0, 1} := by
  linarith [softWitnessSupport_tri_bounds.2, softWitnessSupport_edge01_bounds.1]
/-- Strict separation of soft witness weights: `w^{soft}({0, 1, 2}) < w^{soft}({0, 1})`. -/
theorem softWitnessStar_tri_lt_edge01 :
    softWitnessStar triDowkerRips triLandmarks triWitnesses
        (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) 2 triFaceCell <
      softWitnessStar triDowkerRips triLandmarks triWitnesses
        (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) 1 triEdge01Cell := by
  linarith [softWitnessStar_tri_bounds.2, softWitnessStar_edge01_bounds.1]

/-! ### 4. Remark 6.4: Exact `L_1` spectra and spectral effect of witness separation -/

private lemma charpoly_tri_sym (a b : ℝ) :
    (!![2 * a + b, a - b, -a + b; a - b, 2 * a + b, a - b;
        -a + b, a - b, 2 * a + b] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      ∏ j : Fin 3, (X - C (![3 * b, 3 * a, 3 * a] j)) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; -1, 1, -1; 1, 0, -2]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 3 : ℝ), 1 / 2, 1 / 6] * Pᵀ
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hconj : Q * !![2 * a + b, a - b, -a + b; a - b, 2 * a + b, a - b;
      -a + b, a - b, 2 * a + b] * P = Matrix.diagonal ![3 * b, 3 * a, 3 * a] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  rw [← charpoly_conj_eq_of_mul_eq_one hPQ, hconj, Matrix.charpoly, Matrix.charmatrix]
  have hdiag : Matrix.scalar (Fin 3) X - C.mapMatrix (Matrix.diagonal ![3 * b, 3 * a, 3 * a]) =
      Matrix.diagonal (fun j : Fin 3 ↦ X - C (![3 * b, 3 * a, 3 * a] j)) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
  rw [hdiag, Matrix.det_diagonal]

private lemma boundaryMatrix_fin3_zero (K : AbstractSimplicialComplex (Fin 3))
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ K) (h02 : ({0, 2} : Finset (Fin 3)) ∈ K)
    (h12 : ({1, 2} : Finset (Fin 3)) ∈ K) :
    (boundaryMatrix K 0).submatrix (fin3VertEquiv K) (fin3EdgeEquiv K h01 h02 h12) =
      !![(-1 : ℝ), -1, 0; 1, 0, -1; 0, 1, 1] := by
  ext i j; fin_cases j
  · have h := boundaryMatrix_zero_pair_apply (a := (0 : Fin 3)) (b := 1) (v := i) (by decide)
      (fin3EdgeEquiv K h01 h02 h12 0) rfl; fin_cases i <;> simpa [fin3VertEquiv] using h
  · have h := boundaryMatrix_zero_pair_apply (a := (0 : Fin 3)) (b := 2) (v := i) (by decide)
      (fin3EdgeEquiv K h01 h02 h12 1) rfl; fin_cases i <;> simpa [fin3VertEquiv] using h
  · have h := boundaryMatrix_zero_pair_apply (a := (1 : Fin 3)) (b := 2) (v := i) (by decide)
      (fin3EdgeEquiv K h01 h02 h12 2) rfl; fin_cases i <;> simpa [fin3VertEquiv] using h

private lemma boundaryMatrix_triDowkerRips_one :
    (boundaryMatrix triDowkerRips 1).submatrix triDowkerRipsEdgeEquiv triDowkerRipsTriEquiv =
      !![(1 : ℝ); -1; 1] := by
  have h1 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have h2 : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h3 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  ext i j; fin_cases j
  have h := boundaryMatrix_one_triple_apply (K := triDowkerRips) (a := (0 : Fin 3)) (b := 1)
    (c := 2) (by decide) (by decide) (triDowkerRipsEdgeEquiv i) (triDowkerRipsTriEquiv 0) rfl
  fin_cases i <;> simpa [triDowkerRipsEdgeEquiv, fin3EdgeEquiv, fin3EdgeCell, h1, h2, h3] using h

/-- Exact ascending `L_1` eigenvalues `[0, 3 w₀ / w₁, 3 w₀ / w₁]` on `triDowker` for any positive
degree-constant Hodge star. -/
theorem triDowker_laplacianEigenvalues_one_of_const
    {w : ∀ m, triDowker.RealizationCell m → ℝ} (hw : triDowker.IsPositiveSimplicialWeight w)
    {w₀ w₁ : ℝ} (hw₀ : ∀ c, w 0 c = w₀) (hw₁ : ∀ c, w 1 c = w₁)
    (i : Fin (Fintype.card (triDowker.RealizationCell 1))) :
    laplacianEigenvalues triDowker w 1 i =
      ![(0 : ℝ), 3 * w₀ / w₁, 3 * w₀ / w₁]
        (i.cast (card_realizationCell_eq_of_equiv triDowker triDowkerEdgeEquiv)) := by
  have := isEmpty_triDowker_cell_two
  have hw₀_pos : 0 < w₀ := hw₀ (triDowkerVertEquiv 0) ▸ hw 0 (triDowkerVertEquiv 0)
  have hw₁_pos : 0 < w₁ := hw₁ (triDowkerEdgeEquiv 0) ▸ hw 1 (triDowkerEdgeEquiv 0)
  have hB0 : (boundaryMatrix triDowker 0).submatrix triDowkerVertEquiv triDowkerEdgeEquiv =
      !![(-1 : ℝ), -1, 0; 1, 0, -1; 0, 1, 1] := boundaryMatrix_fin3_zero triDowker _ _ _
  have hL : (chainLaplacianMatrix triDowker w 1).submatrix triDowkerEdgeEquiv triDowkerEdgeEquiv =
      !![2 * (w₀ / w₁) + 0, (w₀ / w₁) - 0, -(w₀ / w₁) + 0;
         (w₀ / w₁) - 0, 2 * (w₀ / w₁) + 0, (w₀ / w₁) - 0;
         -(w₀ / w₁) + 0, (w₀ / w₁) - 0, 2 * (w₀ / w₁) + 0] := by
    rw [chainLaplacianMatrix_succ_top_submatrix triDowker w 0 triDowkerVertEquiv
      triDowkerEdgeEquiv, hB0]; simp_rw [hw₀, hw₁]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;> ring
  exact laplacianEigenvalues_eq_of_chain_charpoly triDowker hw 1 3 triDowkerEdgeEquiv
    ![(0 : ℝ), 3 * w₀ / w₁, 3 * w₀ / w₁]
    (by have : 0 ≤ 3 * w₀ / w₁ := by positivity
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
    (by rw [hL, charpoly_tri_sym]; simp [mul_div_assoc]) i

/-- Exact ascending `L_1` eigenvalues `[3 w₀ / w₁, 3 w₀ / w₁, 3 w₁ / w₂]` on `triDowkerRips` for
any positive degree-constant Hodge star with `3 w₀ / w₁ ≤ 3 w₁ / w₂`. -/
theorem triDowkerRips_laplacianEigenvalues_one_of_const
    {w : ∀ m, triDowkerRips.RealizationCell m → ℝ}
    (hw : triDowkerRips.IsPositiveSimplicialWeight w)
    {w₀ w₁ w₂ : ℝ} (hw₀ : ∀ c, w 0 c = w₀) (hw₁ : ∀ c, w 1 c = w₁) (hw₂ : ∀ c, w 2 c = w₂)
    (hle : 3 * w₀ / w₁ ≤ 3 * w₁ / w₂)
    (i : Fin (Fintype.card (triDowkerRips.RealizationCell 1))) :
    laplacianEigenvalues triDowkerRips w 1 i =
      ![3 * w₀ / w₁, 3 * w₀ / w₁, 3 * w₁ / w₂]
        (i.cast (card_realizationCell_eq_of_equiv triDowkerRips triDowkerRipsEdgeEquiv)) := by
  have hB0 : (boundaryMatrix triDowkerRips 0).submatrix triDowkerRipsVertEquiv
      triDowkerRipsEdgeEquiv = !![(-1 : ℝ), -1, 0; 1, 0, -1; 0, 1, 1] :=
    boundaryMatrix_fin3_zero triDowkerRips _ _ _
  have hL : (chainLaplacianMatrix triDowkerRips w 1).submatrix
      triDowkerRipsEdgeEquiv triDowkerRipsEdgeEquiv =
      !![2 * (w₀ / w₁) + (w₁ / w₂), (w₀ / w₁) - (w₁ / w₂), -(w₀ / w₁) + (w₁ / w₂);
         (w₀ / w₁) - (w₁ / w₂), 2 * (w₀ / w₁) + (w₁ / w₂), (w₀ / w₁) - (w₁ / w₂);
         -(w₀ / w₁) + (w₁ / w₂), (w₀ / w₁) - (w₁ / w₂), 2 * (w₀ / w₁) + (w₁ / w₂)] := by
    rw [chainLaplacianMatrix_succ_submatrix triDowkerRips w 0 triDowkerRipsVertEquiv
      triDowkerRipsEdgeEquiv triDowkerRipsTriEquiv, hB0, boundaryMatrix_triDowkerRips_one]
    simp_rw [hw₀, hw₁, hw₂]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Function.swap, Matrix.vecHead,
        Fin.sum_univ_three] <;> ring
  exact laplacianEigenvalues_eq_of_chain_charpoly triDowkerRips hw 1 3 triDowkerRipsEdgeEquiv
    ![3 * w₀ / w₁, 3 * w₀ / w₁, 3 * w₁ / w₂]
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    (by rw [hL, charpoly_tri_sym, Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_div_assoc]; ring)
    i

/-- After flagification, the inserted triangle kills the `1`-cycle: `β₁(triDowkerRips; ℝ) = 0`. -/
theorem triDowkerRips_bettiNumber_one : triDowkerRips.bettiNumber ℝ 1 = 0 := by
  refine bettiNumber_eq_zero_of_forall_eigenvalue_pos triDowkerRips
    (isPositiveSimplicialWeight_identityStar triDowkerRips) 1 fun i ↦ ?_
  rw [triDowkerRips_laplacianEigenvalues_one_of_const
    (isPositiveSimplicialWeight_identityStar triDowkerRips)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num) i]
  exact (fun k : Fin 3 ↦ by fin_cases k <;> norm_num :
    ∀ k : Fin 3, (0 : ℝ) < ![3 * 1 / 1, 3 * 1 / 1, 3 * 1 / 1] k) _
/-- `triDowkerRips` has no `2`-cycles: `β₂(triDowkerRips; ℝ) = 0`. -/
theorem triDowkerRips_bettiNumber_two : triDowkerRips.bettiNumber ℝ 2 = 0 := by
  have he := bettiNumber_one_eq_of_card_le_three (K := triDowkerRips)
    (fun σ _ ↦ Finset.card_le_univ σ) (Set.toFinite _)
  rw [triDowkerRips_faceCount_zero, triDowkerRips_faceCount_one, triDowkerRips_faceCount_two,
    triDowkerRips_bettiNumber_zero, triDowkerRips_bettiNumber_one] at he; omega

/-- Binary witness Hodge star (`η = δ = 10⁻⁸`) on `triDowker`. -/
def triDowkerBinaryStar : ∀ m, triDowker.RealizationCell m → ℝ :=
  countingWitnessVolumeStar triDowker (PreDowker.metricRel triLandmarks triWitnesses (51 / 100))
    triLandmarks (1 / 10 ^ 8) (1 / 10 ^ 8)
/-- Definitional equation for `triDowkerBinaryStar`. -/
theorem triDowkerBinaryStar_def : triDowkerBinaryStar = countingWitnessVolumeStar triDowker
    (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) triLandmarks
    (1 / 10 ^ 8) (1 / 10 ^ 8) := by rfl
/-- Binary witness Hodge star (`η = δ = 10⁻⁸`) on `triDowkerRips`. -/
def triDowkerRipsBinaryStar : ∀ m, triDowkerRips.RealizationCell m → ℝ :=
  countingWitnessVolumeStar triDowkerRips (PreDowker.metricRel triLandmarks triWitnesses (51 / 100))
    triLandmarks (1 / 10 ^ 8) (1 / 10 ^ 8)
/-- Definitional equation for `triDowkerRipsBinaryStar`. -/
theorem triDowkerRipsBinaryStar_def :
    triDowkerRipsBinaryStar = countingWitnessVolumeStar triDowkerRips
      (PreDowker.metricRel triLandmarks triWitnesses (51 / 100)) triLandmarks
      (1 / 10 ^ 8) (1 / 10 ^ 8) := by rfl
/-- Soft witness Hodge star (`t = 1/5`, `η = δ = 10⁻⁸`) on `triDowkerRips`. -/
def triDowkerRipsSoftStar : ∀ m, triDowkerRips.RealizationCell m → ℝ :=
  softWitnessStar triDowkerRips triLandmarks triWitnesses (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8)
/-- Definitional equation for `triDowkerRipsSoftStar`. -/
theorem triDowkerRipsSoftStar_def : triDowkerRipsSoftStar = softWitnessStar triDowkerRips
    triLandmarks triWitnesses (1 / 5) (1 / 10 ^ 8) (1 / 10 ^ 8) := by rfl

private lemma binaryStar_zero_const (K : AbstractSimplicialComplex (Fin 3))
    (c : K.RealizationCell 0) :
    countingWitnessVolumeStar K (PreDowker.metricRel triLandmarks triWitnesses (51 / 100))
      triLandmarks (1 / 10 ^ 8) (1 / 10 ^ 8) 0 c = (2 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8) := by
  rw [countingWitnessVolumeStar_apply, simplexVolume_zero, c.eq_vertex,
    RealizationCell.vertex_val, witnessCount_tri_vertex]; norm_num
private lemma binaryStar_one_const (K : AbstractSimplicialComplex (Fin 3))
    (c : K.RealizationCell 1) :
    countingWitnessVolumeStar K (PreDowker.metricRel triLandmarks triWitnesses (51 / 100))
      triLandmarks (1 / 10 ^ 8) (1 / 10 ^ 8) 1 c = (1 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8) := by
  obtain ⟨_, _, hab, hEq⟩ := Finset.card_eq_two.mp c.2
  rw [countingWitnessVolumeStar_apply, simplexVolume_tri_one, hEq, witnessCount_tri_edge hab]
  norm_num
private lemma binaryStar_two_const (c : triDowkerRips.RealizationCell 2) :
    triDowkerRipsBinaryStar 2 c = (1 / 10 ^ 8) / (Real.sqrt 3 / 4 + 1 / 10 ^ 8) := by
  rw [triDowkerRipsBinaryStar_def, countingWitnessVolumeStar_apply, simplexVolume_tri_two,
    cell_two_eq_univ c, witnessCount_tri_face]; norm_num
private lemma softStar_zero_const (c : triDowkerRips.RealizationCell 0) :
    triDowkerRipsSoftStar 0 c =
      (2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8) := by
  rw [triDowkerRipsSoftStar_def, softWitnessStar_apply, simplexVolume_zero, c.eq_vertex,
    RealizationCell.vertex_val, softWitnessSupport_tri_vertex]
private lemma softStar_one_const (c : triDowkerRips.RealizationCell 1) :
    triDowkerRipsSoftStar 1 c =
      (Real.exp (-(5 / 2)) + 2 * Real.exp (-5) + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8) := by
  obtain ⟨_, _, hab, hEq⟩ := Finset.card_eq_two.mp c.2
  rw [triDowkerRipsSoftStar_def, softWitnessStar_apply, simplexVolume_tri_one, hEq,
    softWitnessSupport_tri_edge hab]
private lemma softStar_two_const (c : triDowkerRips.RealizationCell 2) :
    triDowkerRipsSoftStar 2 c =
      (3 * Real.exp (-(25 / 4)) + 1 / 10 ^ 8) / (Real.sqrt 3 / 4 + 1 / 10 ^ 8) := by
  rw [triDowkerRipsSoftStar_def, softWitnessStar_apply, simplexVolume_tri_two, cell_two_eq_univ c,
    softWitnessSupport_tri_face]

/-- Remark 6.4 (`triDowker`, binary witness star): exact `L_1` eigenvalues
`[0, 3 w₀ / w₁, 3 w₀ / w₁]`. -/
theorem triDowker_binaryWitness_eigenvalues (i : Fin (Fintype.card (triDowker.RealizationCell 1))) :
    let w₀ : ℝ := (2 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₁ : ℝ := (1 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    laplacianEigenvalues triDowker triDowkerBinaryStar 1 i =
      ![0, 3 * w₀ / w₁, 3 * w₀ / w₁]
        (i.cast (card_realizationCell_eq_of_equiv triDowker triDowkerEdgeEquiv)) :=
  triDowker_laplacianEigenvalues_one_of_const
    (isPositiveSimplicialWeight_countingWitnessVolumeStar triDowker _ triLandmarks
      (by norm_num) (by norm_num))
    (binaryStar_zero_const triDowker) (binaryStar_one_const triDowker) i

/-- Remark 6.4 certified bounds for `triDowker` with binary witness star (`≈ {0, 6, 6}`). -/
theorem triDowker_binaryWitness_eigenvalue_bounds :
    let h3 : Fintype.card (triDowker.RealizationCell 1) = 3 :=
      card_realizationCell_eq_of_equiv triDowker triDowkerEdgeEquiv
    let lam := laplacianEigenvalues triDowker triDowkerBinaryStar 1
    lam ⟨0, by omega⟩ = 0 ∧ 5999 / 1000 < lam ⟨1, by omega⟩ ∧
      lam ⟨1, by omega⟩ < 6001 / 1000 ∧ lam ⟨2, by omega⟩ = lam ⟨1, by omega⟩ := by
  intro h3 lam; simp only [lam, triDowker_binaryWitness_eigenvalues]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> norm_num

private lemma binary_top_bounds :
    let w₁ : ℝ := (1 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₂ : ℝ := (1 / 10 ^ 8) / (Real.sqrt 3 / 4 + 1 / 10 ^ 8)
    (1295 * 10 ^ 5 : ℝ) < 3 * w₁ / w₂ ∧ 3 * w₁ / w₂ < (1305 * 10 ^ 5 : ℝ) := by
  intro w₁ w₂; obtain ⟨hlo3, hhi3⟩ := sqrt_three_bounds
  have hw1 : w₁ = 1 := div_self (by norm_num)
  dsimp only [w₂]; rw [hw1, mul_one, div_div_eq_mul_div]
  have hd : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]; exact ⟨by linarith, by linarith⟩

/-- Remark 6.4 (`triDowkerRips`, binary witness star): exact `L_1` eigenvalues
`[3 w₀ / w₁, 3 w₀ / w₁, 3 w₁ / w₂]`. -/
theorem triDowkerRips_binaryWitness_eigenvalues
    (i : Fin (Fintype.card (triDowkerRips.RealizationCell 1))) :
    let w₀ : ℝ := (2 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₁ : ℝ := (1 + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₂ : ℝ := (1 / 10 ^ 8) / (Real.sqrt 3 / 4 + 1 / 10 ^ 8)
    laplacianEigenvalues triDowkerRips triDowkerRipsBinaryStar 1 i =
      ![3 * w₀ / w₁, 3 * w₀ / w₁, 3 * w₁ / w₂]
        (i.cast (card_realizationCell_eq_of_equiv triDowkerRips triDowkerRipsEdgeEquiv)) := by
  intro w₀ w₁ w₂; have hlow : 3 * w₀ / w₁ < 6001 / 1000 := by dsimp [w₀, w₁]; norm_num
  exact triDowkerRips_laplacianEigenvalues_one_of_const
    (isPositiveSimplicialWeight_countingWitnessVolumeStar triDowkerRips _ triLandmarks
      (by norm_num) (by norm_num))
    (binaryStar_zero_const triDowkerRips) (binaryStar_one_const triDowkerRips)
    binaryStar_two_const (by linarith [binary_top_bounds.1]) i

/-- Remark 6.4 certified bounds for `triDowkerRips`, binary witness star (`≈ {6, 6, 1.30e8}`). -/
theorem triDowkerRips_binaryWitness_eigenvalue_bounds :
    let h3 : Fintype.card (triDowkerRips.RealizationCell 1) = 3 :=
      card_realizationCell_eq_of_equiv triDowkerRips triDowkerRipsEdgeEquiv
    let lam := laplacianEigenvalues triDowkerRips triDowkerRipsBinaryStar 1
    5999 / 1000 < lam ⟨0, by omega⟩ ∧ lam ⟨0, by omega⟩ < 6001 / 1000 ∧
      lam ⟨1, by omega⟩ = lam ⟨0, by omega⟩ ∧
      1295 * 10 ^ 5 < lam ⟨2, by omega⟩ ∧ lam ⟨2, by omega⟩ < 1305 * 10 ^ 5 := by
  intro h3 lam; simp only [lam, triDowkerRips_binaryWitness_eigenvalues]
  exact ⟨by norm_num, by norm_num, rfl, binary_top_bounds.1, binary_top_bounds.2⟩

private lemma soft_eig_bounds :
    let w₀ : ℝ := (2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₁ : ℝ := (Real.exp (-(5 / 2)) + 2 * Real.exp (-5) + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₂ : ℝ := (3 * Real.exp (-(25 / 4)) + 1 / 10 ^ 8) / (Real.sqrt 3 / 4 + 1 / 10 ^ 8)
    (1872 / 100 < 3 * w₀ / w₁ ∧ 3 * w₀ / w₁ < 1874 / 100) ∧
      (2142 / 100 < 3 * w₁ / w₂ ∧ 3 * w₁ / w₂ < 2145 / 100) := by
  intro w₀ w₁ w₂
  obtain ⟨hv_lo, hv_hi⟩ := soft_vertex_bounds; obtain ⟨hse_lo, hse_hi⟩ := soft_edge_bounds
  obtain ⟨hst_lo, hst_hi⟩ := soft_tri_bounds; obtain ⟨hlo3, hhi3⟩ := sqrt_three_bounds
  have h1 : (0 : ℝ) < 1 + 1 / 10 ^ 8 := by norm_num
  have h3 : (0 : ℝ) < Real.sqrt 3 / 4 + 1 / 10 ^ 8 := by linarith
  have hw2 : 0 < w₂ := div_pos (by positivity) h3
  have hd : 0 < Real.exp (-(5 / 2)) + 2 * Real.exp (-5) + 1 / 10 ^ 8 := by positivity
  have hc : 3 * w₀ / w₁ = 3 * (2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) + 1 / 10 ^ 8) /
      (Real.exp (-(5 / 2)) + 2 * Real.exp (-5) + 1 / 10 ^ 8) := by dsimp [w₀, w₁]; field_simp
  have hwt_lo : (13373 / 1000000 : ℝ) < w₂ := by dsimp [w₂]; rw [lt_div_iff₀ h3]; nlinarith
  have hwt_hi : w₂ < (13377 / 1000000 : ℝ) := by dsimp [w₂]; rw [div_lt_iff₀ h3]; nlinarith
  have hwe_lo : (95558 / 1000000 : ℝ) < w₁ := by dsimp [w₁]; rw [lt_div_iff₀ h1]; linarith
  have hwe_hi : w₁ < (95563 / 1000000 : ℝ) := by dsimp [w₁]; rw [div_lt_iff₀ h1]; linarith
  exact ⟨by rw [hc, lt_div_iff₀ hd, div_lt_iff₀ hd]; exact ⟨by linarith, by linarith⟩,
    by rw [lt_div_iff₀ hw2, div_lt_iff₀ hw2]; exact ⟨by nlinarith, by nlinarith⟩⟩

/-- Remark 6.4 (`triDowkerRips`, soft witness star, `t = 1/5, η = δ = 10⁻⁸`):
exact ascending `L_1` eigenvalues `[3 w₀ / w₁, 3 w₀ / w₁, 3 w₁ / w₂]`. -/
theorem triDowkerRips_softWitness_eigenvalues
    (i : Fin (Fintype.card (triDowkerRips.RealizationCell 1))) :
    let w₀ : ℝ := (2 * Real.exp (-(5 / 4)) + Real.exp (-(15 / 4)) + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₁ : ℝ := (Real.exp (-(5 / 2)) + 2 * Real.exp (-5) + 1 / 10 ^ 8) / (1 + 1 / 10 ^ 8)
    let w₂ : ℝ := (3 * Real.exp (-(25 / 4)) + 1 / 10 ^ 8) / (Real.sqrt 3 / 4 + 1 / 10 ^ 8)
    laplacianEigenvalues triDowkerRips triDowkerRipsSoftStar 1 i =
      ![3 * w₀ / w₁, 3 * w₀ / w₁, 3 * w₁ / w₂]
        (i.cast (card_realizationCell_eq_of_equiv triDowkerRips triDowkerRipsEdgeEquiv)) :=
  triDowkerRips_laplacianEigenvalues_one_of_const
    (isPositiveSimplicialWeight_softWitnessStar triDowkerRips triLandmarks triWitnesses
      (1 / 5) (by norm_num) (by norm_num))
    softStar_zero_const softStar_one_const softStar_two_const
    (by linarith [soft_eig_bounds.1.2, soft_eig_bounds.2.1]) i

/-- Remark 6.4 certified bounds for `triDowkerRips`, soft witness star
(`≈ {18.73, 18.73, 21.43}`). -/
theorem triDowkerRips_softWitness_eigenvalue_bounds :
    let h3 : Fintype.card (triDowkerRips.RealizationCell 1) = 3 :=
      card_realizationCell_eq_of_equiv triDowkerRips triDowkerRipsEdgeEquiv
    let lam := laplacianEigenvalues triDowkerRips triDowkerRipsSoftStar 1
    1872 / 100 < lam ⟨0, by omega⟩ ∧ lam ⟨0, by omega⟩ < 1874 / 100 ∧
      lam ⟨1, by omega⟩ = lam ⟨0, by omega⟩ ∧
      2142 / 100 < lam ⟨2, by omega⟩ ∧ lam ⟨2, by omega⟩ < 2145 / 100 := by
  intro h3 lam; simp only [lam, triDowkerRips_softWitness_eigenvalues]
  exact ⟨soft_eig_bounds.1.1, soft_eig_bounds.1.2, rfl, soft_eig_bounds.2.1, soft_eig_bounds.2.2⟩

/-- Regularizing effect of the soft witness star: its largest `L_1` eigenvalue (`< 21.45`) is
orders of magnitude smaller than that of the binary witness star (`> 1.295 × 10⁸`). -/
theorem triDowkerRips_soft_top_eigenvalue_lt_binary :
    let h3 : Fintype.card (triDowkerRips.RealizationCell 1) = 3 :=
      card_realizationCell_eq_of_equiv triDowkerRips triDowkerRipsEdgeEquiv
    laplacianEigenvalues triDowkerRips triDowkerRipsSoftStar 1 ⟨2, by omega⟩ <
      laplacianEigenvalues triDowkerRips triDowkerRipsBinaryStar 1 ⟨2, by omega⟩ := by
  intro h3
  linarith [triDowkerRips_softWitness_eigenvalue_bounds.2.2.2.2,
    triDowkerRips_binaryWitness_eigenvalue_bounds.2.2.2.1]

end Papers.arxiv_2607_18692.Examples
