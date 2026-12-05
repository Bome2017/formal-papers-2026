module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2601_19877.Operators

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Polygonal Cut-Cell Meshes, Cellwise Gauss--Green, and DG Function Space

Formalizes the 2D polygonal cut-cell mesh structure `CutCellMesh` on open bounded convex polygonal
cells (`TauCeti.openPolyhedron`), proves opposite outward normals across internal faces, proves
every 2D polygonal cell has at least 3 faces, establishes cellwise Gauss--Green integration by
parts, and defines the discontinuous Galerkin polynomial space $\mathcal{V}^r_h$ (`DGFunction`)
with its `L²(Ω)` inner product and norm.

## Main declarations

* `Papers.arxiv_2601_19877.CutCellMesh`
* `Papers.arxiv_2601_19877.CutCellMesh.cellMeasure`, `CutCellMesh.bgMeasure`,
  `CutCellMesh.faceMeasure`, `CutCellMesh.cellFaceOffset`, `CutCellMesh.faceCount`,
  `CutCellMesh.faceEquiv`, `CutCellMesh.faceAt`
* `Papers.arxiv_2601_19877.CutCellMesh.three_le_faceCount`, `CutCellMesh.outNormal_int_neg`,
  `Papers.arxiv_2601_19877.CutCellMesh.setIntegral_cell_trace_fderiv`,
  `Papers.arxiv_2601_19877.CutCellMesh.setIntegral_cell_fderiv_apply`
* `Papers.arxiv_2601_19877.DGFunction`, `toL2Fun`, `toL2Fun_injective`, `memLp_toL2Fun`,
  `l2Inner`, `l2NormSq`, `l2Inner_eq_sum_cell`, `l2NormSq_eq_lp_norm_sq`

## Source correspondence

* `main.tex`:
  cut-cell mesh $\mathcal{M}_h$, face sets $\Gamma^{\mathrm{i}}_h, \Gamma^{\mathrm{b}}_h$,
  face index sets $\mathbb{I}(E)$, and the DG space $\mathcal{V}^r_h$.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Polygonal Cut-Cell Mesh -/

section CutCellMesh

/-- A 2D polygonal cut-cell mesh on an open domain `Ω ⊆ EuclideanSpace ℝ (Fin 2)` obtained from
intersecting background cells `bgCell E` with `Ω`, with internal faces `intFaces`, boundary faces
`extFaces`, outward unit normals, and left/right orientation on internal faces. -/
structure CutCellMesh (Ω : Set (EuclideanSpace ℝ (Fin 2))) where
  /-- Finite index type of cut cells. -/
  Cell : Type*
  /-- Finite index type of mesh faces. -/
  Face : Type*
  /-- Fintype instance on cells. -/
  cellFintype : Fintype Cell
  /-- Fintype instance on faces. -/
  faceFintype : Fintype Face
  /-- Nonemptiness of the cell index type. -/
  cellNonempty : Nonempty Cell
  /-- `Ω` is open in `EuclideanSpace ℝ (Fin 2)`. -/
  omega_isOpen : IsOpen Ω
  /-- Open convex polygonal cut cell `E ⊆ Ω`. -/
  cell : Cell → Set (EuclideanSpace ℝ (Fin 2))
  /-- Associated background cell `Ê ⊇ E`. -/
  bgCell : Cell → Set (EuclideanSpace ℝ (Fin 2))
  /-- Every background cell is bounded. -/
  bgCell_isBounded : ∀ E, Bornology.IsBounded (bgCell E)
  /-- Every background cell is Borel measurable. -/
  bgCell_measurableSet : ∀ E, MeasurableSet (bgCell E)
  /-- Every background cell has strictly positive Lebesgue measure. -/
  bgCell_measure_pos : ∀ E, 0 < volume (bgCell E)
  /-- Every cut cell lies inside its background cell. -/
  cell_subset_bgCell : ∀ E, cell E ⊆ bgCell E
  /-- Every cell is nonempty. -/
  cell_nonempty : ∀ E, (cell E).Nonempty
  /-- Every cell is bounded. -/
  cell_isBounded : ∀ E, Bornology.IsBounded (cell E)
  /-- Every cell admits a finite unit-normal open polyhedron presentation. -/
  cell_polyhedral : ∀ E, ∃ (ι : Type) (_ : Fintype ι)
    (ν : ι → EuclideanSpace ℝ (Fin 2)) (c : ι → ℝ),
    (∀ j, ‖ν j‖ = 1) ∧ Pairwise (fun i j ↦ ν i ≠ ν j) ∧
      cell E = openPolyhedron ν c
  /-- Every cell lies inside `Ω`. -/
  cell_subset : ∀ E, cell E ⊆ Ω
  /-- Distinct cells are pairwise disjoint. -/
  cell_pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  /-- The closed cells cover `closure Ω`. -/
  iUnion_closure_cell : (⋃ E, closure (cell E)) = closure Ω
  /-- Closed face segment `γ`. -/
  face : Face → Set (EuclideanSpace ℝ (Fin 2))
  /-- Canonical unit normal `n_γ` associated to face `γ`. -/
  faceNormal : Face → EuclideanSpace ℝ (Fin 2)
  /-- Hyperplane offset of face `γ` with respect to `faceNormal γ`. -/
  faceOffset : Face → ℝ
  /-- `faceNormal γ` is a unit vector. -/
  faceNormal_norm : ∀ γ, ‖faceNormal γ‖ = 1
  /-- `face γ` lies in `{x | ⟪x, faceNormal γ⟫ = faceOffset γ}`. -/
  face_subset_hyperplane : ∀ γ, face γ ⊆ {x | ⟪x, faceNormal γ⟫ = faceOffset γ}
  /-- Every face is closed. -/
  face_isClosed : ∀ γ, IsClosed (face γ)
  /-- Every face is bounded. -/
  face_isBounded : ∀ γ, Bornology.IsBounded (face γ)
  /-- Every face has strictly positive 1D Hausdorff measure `|γ| > 0`. -/
  face_hausdorff_pos : ∀ γ, 0 < μHE[1] (face γ)
  /-- Distinct faces meet in a `μHE[1]`-null set. -/
  face_pairwise_null : Pairwise fun γ γ' ↦ μHE[1] (face γ ∩ face γ') = 0
  /-- Finite set of faces belonging to `cell E`. -/
  cellFaces : Cell → Finset Face
  /-- The faces of `E` cover `frontier (cell E)`. -/
  frontier_cell_eq : ∀ E, frontier (cell E) = ⋃ γ ∈ cellFaces E, face γ
  /-- Every face belongs to at least one cell. -/
  iUnion_cellFaces : (⋃ E, (cellFaces E : Set Face)) = univ
  /-- Outward unit normal to `face γ` pointing out of `cell E`. -/
  outNormal : Cell → Face → EuclideanSpace ℝ (Fin 2)
  /-- `outNormal E γ` has unit norm for `γ ∈ cellFaces E`. -/
  outNormal_norm : ∀ E, ∀ γ ∈ cellFaces E, ‖outNormal E γ‖ = 1
  /-- `outNormal E γ` is parallel to `faceNormal γ`. -/
  outNormal_parallel : ∀ E, ∀ γ ∈ cellFaces E,
    outNormal E γ = faceNormal γ ∨ outNormal E γ = -faceNormal γ
  /-- `outNormal E γ` points strictly outward from `cell E` toward `face γ`. -/
  outNormal_strict_outward : ∀ E, ∀ γ ∈ cellFaces E,
    ∀ x ∈ cell E, ∀ y ∈ face γ, 0 < ⟪y - x, outNormal E γ⟫
  /-- Finite set of internal faces `Γ_h^i`. -/
  intFaces : Finset Face
  /-- Finite set of boundary faces `Γ_h^b`. -/
  extFaces : Finset Face
  /-- Internal and boundary faces are disjoint. -/
  disjoint_int_ext : Disjoint intFaces extFaces
  /-- Internal and boundary faces partition all faces. -/
  faces_partition : (intFaces : Set Face) ∪ extFaces = univ
  /-- Each internal face separates two distinct cells along `closure E₁ ∩ closure E₂`. -/
  intFaces_spec : ∀ γ ∈ intFaces, ∃ E₁ E₂ : Cell, E₁ ≠ E₂ ∧
    (∀ E : Cell, γ ∈ cellFaces E ↔ E = E₁ ∨ E = E₂) ∧
      closure (cell E₁) ∩ closure (cell E₂) = face γ
  /-- Each boundary face belongs to a unique cell and lies in `frontier Ω`. -/
  extFaces_spec : ∀ γ ∈ extFaces,
    (∃! E : Cell, γ ∈ cellFaces E) ∧ face γ ⊆ frontier Ω
  /-- Left cell `E_γ^L` for internal faces. -/
  leftCell : Face → Cell
  /-- Right cell `E_γ^R` for internal faces. -/
  rightCell : Face → Cell
  /-- Left and right cells are distinct on internal faces. -/
  leftCell_ne_rightCell : ∀ γ ∈ intFaces, leftCell γ ≠ rightCell γ
  /-- Left cell is incident to internal face `γ`. -/
  leftCell_mem_cellFaces : ∀ γ ∈ intFaces, γ ∈ cellFaces (leftCell γ)
  /-- Right cell is incident to internal face `γ`. -/
  rightCell_mem_cellFaces : ∀ γ ∈ intFaces, γ ∈ cellFaces (rightCell γ)
  /-- On internal faces, `faceNormal γ` points from `leftCell γ` to `rightCell γ`. -/
  intFace_normal_eq : ∀ γ ∈ intFaces, faceNormal γ = outNormal (leftCell γ) γ
  /-- On boundary faces, `faceNormal γ` equals the cell outward normal. -/
  extFace_normal_eq : ∀ γ ∈ extFaces, ∀ E, γ ∈ cellFaces E → faceNormal γ = outNormal E γ

namespace CutCellMesh

section BasicAPI

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (M : CutCellMesh Ω)

instance instFintypeCell : Fintype M.Cell := M.cellFintype
instance instFintypeFace : Fintype M.Face := M.faceFintype
instance instNonemptyCell : Nonempty M.Cell := M.cellNonempty

/-- Every cut cell `M.cell E` is open. -/
theorem isOpen_cell (E : M.Cell) : IsOpen (M.cell E) := by
  obtain ⟨_, _, ν, c, _, _, hE⟩ := M.cell_polyhedral E
  exact hE ▸ isOpen_openPolyhedron ν c

/-- Every cut cell `M.cell E` is convex. -/
theorem convex_cell (E : M.Cell) : Convex ℝ (M.cell E) := by
  obtain ⟨_, _, ν, c, _, _, hE⟩ := M.cell_polyhedral E
  exact hE ▸ convex_openPolyhedron ν c

/-- Every cut cell `M.cell E` is Borel measurable. -/
theorem measurableSet_cell (E : M.Cell) : MeasurableSet (M.cell E) :=
  (M.isOpen_cell E).measurableSet

/-- Every closed cell `closure (M.cell E)` is compact. -/
theorem isCompact_closure_cell (E : M.Cell) : IsCompact (closure (M.cell E)) :=
  (M.cell_isBounded E).isCompact_closure

/-- Every face `M.face γ` is compact. -/
theorem isCompact_face (γ : M.Face) : IsCompact (M.face γ) :=
  Metric.isCompact_of_isClosed_isBounded (M.face_isClosed γ) (M.face_isBounded γ)

/-- Every face `M.face γ` is Borel measurable. -/
theorem measurableSet_face (γ : M.Face) : MeasurableSet (M.face γ) :=
  (M.face_isClosed γ).measurableSet

/-- Every face `M.face γ` is nonempty. -/
theorem face_nonempty (γ : M.Face) : (M.face γ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hpos := M.face_hausdorff_pos γ
  simp [h] at hpos

/-- 2D area `|E|` of cut cell `E`. -/
def cellMeasure (E : M.Cell) : ℝ := volume.real (M.cell E)

theorem cellMeasure_def (E : M.Cell) : M.cellMeasure E = volume.real (M.cell E) := by rfl

/-- Every cell has strictly positive finite Lebesgue measure `0 < M.cellMeasure E`. -/
theorem cellMeasure_pos (E : M.Cell) : 0 < M.cellMeasure E :=
  ENNReal.toReal_pos ((M.isOpen_cell E).measure_pos volume (M.cell_nonempty E)).ne'
    ((M.isCompact_closure_cell E).measure_lt_top.trans_le' (measure_mono subset_closure)).ne

/-- 2D area `|Ê|` of the background cell associated with `E`. -/
def bgMeasure (E : M.Cell) : ℝ := volume.real (M.bgCell E)

theorem bgMeasure_def (E : M.Cell) : M.bgMeasure E = volume.real (M.bgCell E) := by rfl

/-- Every background cell has strictly positive finite Lebesgue measure `0 < M.bgMeasure E`. -/
theorem bgMeasure_pos (E : M.Cell) : 0 < M.bgMeasure E :=
  ENNReal.toReal_pos (M.bgCell_measure_pos E).ne'
    (M.bgCell_isBounded E).measure_lt_top.ne

/-- Every face has finite 1D Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_face_lt_top (γ : M.Face) : μHE[1] (M.face γ) < ⊤ := by
  obtain ⟨R, hR⟩ := (M.face_isBounded γ).subset_closedBall 0
  refine (measure_mono (subset_inter hR (M.face_subset_hyperplane γ))).trans_lt ?_
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, M.faceNormal γ⟫ = M.faceOffset γ} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hdim : (μHE[(1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) =
      μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] := by simp
  rw [hdim, ← Measure.restrict_apply' hmeas,
    TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (M.faceNormal_norm γ),
    Measure.map_apply (isometry_smul_add_coe (M.faceOffset γ)).continuous.measurable
      measurableSet_closedBall]
  exact ((isometry_smul_add_coe (ν := M.faceNormal γ) (M.faceOffset γ)).isClosedEmbedding
    |>.isCompact_preimage (isCompact_closedBall 0 R)).measure_lt_top

/-- 1D length `|γ| = H¹(γ)` of face `γ`. -/
def faceMeasure (γ : M.Face) : ℝ := (μHE[1]).real (M.face γ)

theorem faceMeasure_def (γ : M.Face) : M.faceMeasure γ = (μHE[1]).real (M.face γ) := by rfl

/-- Every face has strictly positive finite length `0 < M.faceMeasure γ`. -/
theorem faceMeasure_pos (γ : M.Face) : 0 < M.faceMeasure γ :=
  ENNReal.toReal_pos (M.face_hausdorff_pos γ).ne'
    (M.euclideanHausdorffMeasure_face_lt_top γ).ne

/-- Hyperplane offset for `face γ` oriented with `M.outNormal E γ`. -/
def cellFaceOffset (E : M.Cell) (γ : M.Face) : ℝ := by
  classical
  exact if M.outNormal E γ = M.faceNormal γ then M.faceOffset γ else -M.faceOffset γ

theorem cellFaceOffset_spec {E : M.Cell} {γ : M.Face} (hE : γ ∈ M.cellFaces E)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ M.face γ) :
    ⟪x, M.outNormal E γ⟫ = M.cellFaceOffset E γ := by
  classical
  have hsub : ⟪x, M.faceNormal γ⟫ = M.faceOffset γ := M.face_subset_hyperplane γ hx
  dsimp [cellFaceOffset]
  split_ifs with heq
  · rw [heq, hsub]
  · rcases M.outNormal_parallel E γ hE with h | h
    · exact absurd h heq
    · rw [h, inner_neg_right, hsub]

/-- Every face is either internal or boundary. -/
theorem mem_intFaces_or_extFaces (γ : M.Face) : γ ∈ M.intFaces ∨ γ ∈ M.extFaces := by
  have hmem : γ ∈ ((M.intFaces : Set M.Face) ∪ M.extFaces) := by
    rw [M.faces_partition]; trivial
  exact hmem

/-- A boundary face is not an internal face. -/
theorem not_mem_intFaces_of_ext {γ : M.Face} (hγ : γ ∈ M.extFaces) : γ ∉ M.intFaces :=
  Finset.disjoint_right.1 M.disjoint_int_ext hγ

/-- An internal face is not a boundary face. -/
theorem not_mem_extFaces_of_int {γ : M.Face} (hγ : γ ∈ M.intFaces) : γ ∉ M.extFaces :=
  Finset.disjoint_left.1 M.disjoint_int_ext hγ

/-- Every internal face incident to `E` has a unique distinct neighbor cell `E' ≠ E`. -/
theorem otherCell_of_mem_intFaces {γ : M.Face} (hγ : γ ∈ M.intFaces) {E : M.Cell}
    (hE : γ ∈ M.cellFaces E) : ∃ E' : M.Cell, E ≠ E' ∧ γ ∈ M.cellFaces E' := by
  obtain ⟨E₁, E₂, hne, hiff, -⟩ := M.intFaces_spec γ hγ
  rcases (hiff E).1 hE with rfl | rfl
  · exact ⟨E₂, hne, (hiff E₂).2 (Or.inr rfl)⟩
  · exact ⟨E₁, hne.symm, (hiff E₁).2 (Or.inl rfl)⟩

/-- On an internal face `γ`, every incident cell is either `M.leftCell γ` or `M.rightCell γ`. -/
theorem eq_leftCell_or_rightCell {γ : M.Face} (hγ : γ ∈ M.intFaces) {E : M.Cell}
    (hE : γ ∈ M.cellFaces E) : E = M.leftCell γ ∨ E = M.rightCell γ := by
  obtain ⟨E₁, E₂, _, hiff, -⟩ := M.intFaces_spec γ hγ
  have hL := (hiff (M.leftCell γ)).1 (M.leftCell_mem_cellFaces γ hγ)
  have hR := (hiff (M.rightCell γ)).1 (M.rightCell_mem_cellFaces γ hγ)
  have hLR := M.leftCell_ne_rightCell γ hγ
  rcases (hiff E).1 hE with rfl | rfl <;> rcases hL with hL | hL <;> rcases hR with hR | hR
  · exact absurd (hL.trans hR.symm) hLR
  · exact Or.inl hL.symm
  · exact Or.inr hR.symm
  · exact absurd (hL.trans hR.symm) hLR
  · exact absurd (hL.trans hR.symm) hLR
  · exact Or.inr hR.symm
  · exact Or.inl hL.symm
  · exact absurd (hL.trans hR.symm) hLR

private lemma halfSpace_normal_eq_of_ball_subset {ν ν' : EuclideanSpace ℝ (Fin 2)}
    (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) {c c' : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ⟪y, ν⟫ = c) (hy' : ⟪y, ν'⟫ = c') {δ : ℝ} (hδ : 0 < δ)
    (hsub : {z | ⟪z, ν'⟫ < c'} ∩ ball y δ ⊆ {z | ⟪z, ν⟫ < c}) : ν' = ν := by
  by_contra hne
  by_cases hneg : ν' = -ν
  · have hlt := hsub (a := y + (δ / 2) • ν) ⟨by
      change ⟪y + (δ / 2) • ν, ν'⟫ < c'
      rw [hneg, inner_neg_right, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hy, ← hy', hneg, inner_neg_right, hy]; linarith,
      by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
          Real.norm_of_nonneg (by positivity)]; exact half_lt_self hδ⟩
    rw [mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hy]
      at hlt; linarith
  · let w := ν' - ⟪ν', ν⟫ • ν
    have hw_nu : ⟪w, ν⟫ = 0 := by simp [w, inner_sub_left, real_inner_smul_left, hν]
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hsub0 : ν' = ⟪ν', ν⟫ • ν := sub_eq_zero.1 hw0
      rcases (abs_eq zero_le_one).1
          (by simpa [norm_smul, hν, hν'] using (congrArg norm hsub0).symm) with h1 | hm1
      · exact hne (by simpa [h1] using hsub0)
      · exact hneg (by simpa [hm1] using hsub0)
    have hw_pos : 0 < ⟪w, ν'⟫ := by
      have heq : ⟪w, ν'⟫ = ⟪w, w⟫ := by
        conv_rhs => simp only [w, inner_sub_right, real_inner_smul_right, hw_nu, mul_zero, sub_zero]
      rw [heq, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 hw_ne)
    let t := δ / (2 * ‖w‖ + 2); have ht_pos : 0 < t := by positivity
    have hlt := hsub (a := y - t • w) ⟨by
      change ⟪y - t • w, ν'⟫ < c'; rw [inner_sub_left, real_inner_smul_left, hy']; nlinarith,
      by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
           Real.norm_of_nonneg ht_pos.le]
         have : ‖w‖ / (‖w‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
         have : t * ‖w‖ = (δ / 2) * (‖w‖ / (‖w‖ + 1)) := by dsimp [t]; field_simp
         nlinarith [half_lt_self hδ]⟩
    rw [mem_ofPred_eq, inner_sub_left, real_inner_smul_left, hw_nu, hy, mul_zero, sub_zero] at hlt
    exact lt_irrefl c hlt

private lemma face_subset_outNormal_hyperplane {E : M.Cell} {γ : M.Face}
    (hE : γ ∈ M.cellFaces E) {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ M.face γ) :
    M.face γ ⊆ {x | ⟪x, M.outNormal E γ⟫ = ⟪y₀, M.outNormal E γ⟫} := fun y hy ↦ by
  have h1 := M.face_subset_hyperplane γ hy
  have h2 := M.face_subset_hyperplane γ hy₀
  rcases M.outNormal_parallel E γ hE with h | h <;> simp_all

/-- Every face `γ ∈ M.cellFaces E` lies inside a unique polyhedron facet of `M.cell E` with
matching outward normal `M.outNormal E γ = ν i`. -/
theorem exists_polyhedronFacet_of_mem_cellFaces {E : M.Cell} {γ : M.Face}
    (hE : γ ∈ M.cellFaces E) {ι : Type} [Finite ι] {ν : ι → EuclideanSpace ℝ (Fin 2)}
    {c : ι → ℝ} (hν : ∀ j, ‖ν j‖ = 1) (hdist : Pairwise (fun i j ↦ ν i ≠ ν j))
    (hcell : M.cell E = openPolyhedron ν c) :
    ∃ i : ι, M.outNormal E γ = ν i ∧ M.face γ ⊆ polyhedronFacet ν c i := by
  have := Fintype.ofFinite ι
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  obtain ⟨y, hy_face, hy_nr⟩ := not_subset.1 fun hsub ↦ (M.face_hausdorff_pos γ).ne' <|
    measure_mono_null hsub <|
      hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c
  have hyf : y ∈ frontier (openPolyhedron ν c) :=
    hcell ▸ M.frontier_cell_eq E ▸ mem_biUnion hE hy_face
  obtain ⟨i, hyi⟩ := mem_iUnion.1
    (((frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus ν c).subset
      hyf).resolve_right hy_nr)
  obtain ⟨δ, hδ, hball, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hyi
  have hνi : ν i = M.outNormal E γ := halfSpace_normal_eq_of_ball_subset
    (M.outNormal_norm E γ hE) (hν i) rfl hyi.2.1 hδ fun z hz ↦ sub_pos.1 <| by
      simpa [inner_sub_left] using M.outNormal_strict_outward E γ hE z
        (hcell.symm ▸ (hball.symm.subset hz).1) y hy_face
  refine ⟨i, hνi.symm, fun z hz ↦
    ⟨hcell ▸ M.frontier_cell_eq E ▸ mem_biUnion hE hz, ?_⟩⟩
  rw [mem_polyhedronHyperplane_iff, hνi,
    show c i = ⟪y, M.outNormal E γ⟫ by rw [← hyi.2.1, hνi]]
  exact face_subset_outNormal_hyperplane M hE hy_face hz

/-- On a face `γ` shared by two distinct cells `E₁ ≠ E₂`, the outward unit normals are opposite:
`M.outNormal E₂ γ = - M.outNormal E₁ γ`. -/
theorem outNormal_int_neg {γ : M.Face} {E₁ E₂ : M.Cell} (hne : E₁ ≠ E₂)
    (hE₁ : γ ∈ M.cellFaces E₁) (hE₂ : γ ∈ M.cellFaces E₂) :
    M.outNormal E₂ γ = -M.outNormal E₁ γ := by
  have hneq : M.outNormal E₂ γ ≠ M.outNormal E₁ γ := fun hEq ↦ by
    obtain ⟨_, _, ν₁, c₁, hν₁, hdist₁, hcell₁⟩ := M.cell_polyhedral E₁
    obtain ⟨_, _, ν₂, c₂, hν₂, hdist₂, hcell₂⟩ := M.cell_polyhedral E₂
    obtain ⟨i, hν₁i, hsub₁⟩ := exists_polyhedronFacet_of_mem_cellFaces M hE₁ hν₁ hdist₁ hcell₁
    obtain ⟨j, hν₂j, hsub₂⟩ := exists_polyhedronFacet_of_mem_cellFaces M hE₂ hν₂ hdist₂ hcell₂
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
    obtain ⟨y, hy_face, hy_nr⟩ := not_subset.1 fun hsub :
        M.face γ ⊆ polyhedronRidgeLocus ν₁ c₁ ∪ polyhedronRidgeLocus ν₂ c₂ ↦
      (M.face_hausdorff_pos γ).ne' <| measure_mono_null hsub <| measure_union_null
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν₁ hdist₁ c₁)
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν₂ hdist₂ c₂)
    have hopen {ι : Type} [Fintype ι] {ν : ι → EuclideanSpace ℝ (Fin 2)} {c : ι → ℝ}
        {k : ι} (hf : y ∈ polyhedronFacet ν c k) (hnr : y ∉ polyhedronRidgeLocus ν c) :
        y ∈ openPolyhedronFacet ν c k :=
      ⟨hf.1, hf.2, fun l hlk ↦ lt_of_le_of_ne
        (closure_openPolyhedron_subset_closedPolyhedron ν c hf.1.1 l)
        fun heq ↦ hnr (mem_polyhedronRidgeLocus_iff.2 ⟨k, l, hlk, hf, heq⟩)⟩
    obtain ⟨δ₁, hδ₁, hball₁, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν₁ c₁
      (hopen (hsub₁ hy_face) fun h ↦ hy_nr (Or.inl h))
    obtain ⟨δ₂, hδ₂, hball₂, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν₂ c₂
      (hopen (hsub₂ hy_face) fun h ↦ hy_nr (Or.inr h))
    let ν := M.outNormal E₁ γ; have hν : ‖ν‖ = 1 := M.outNormal_norm E₁ γ hE₁
    have hνEq₂ : ν₂ j = ν := hν₂j.symm.trans hEq
    have hc₁ : c₁ i = ⟪y, ν⟫ := by rw [← (hsub₁ hy_face).2.out, ← hν₁i]
    have hc₂ : c₂ j = ⟪y, ν⟫ := by rw [← (hsub₂ hy_face).2.out, hνEq₂]
    let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hz_lt : ⟪y - (δ / 2) • ν, ν⟫ < ⟪y, ν⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; linarith
    have hball_pt {δ' : ℝ} (hle : δ ≤ δ') : y - (δ / 2) • ν ∈ ball y δ' := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hν, mul_one]
      exact (half_lt_self hδ).trans_le hle
    exact (M.cell_pairwise_disjoint hne).le_bot
      ⟨hcell₁.symm ▸ (hball₁.symm.subset ⟨by simpa [← hν₁i, hc₁] using hz_lt,
          hball_pt (min_le_left _ _)⟩).1,
       hcell₂.symm ▸ (hball₂.symm.subset ⟨by simpa [hνEq₂, hc₂] using hz_lt,
          hball_pt (min_le_right _ _)⟩).1⟩
  rcases M.outNormal_parallel E₁ γ hE₁ with h₁p | h₁n <;>
    rcases M.outNormal_parallel E₂ γ hE₂ with h₂p | h₂n <;>
    first | exact absurd (h₂p.trans h₁p.symm) hneq | rw [h₂n, h₁p] |
      rw [h₂p, h₁n, neg_neg] | exact absurd (h₂n.trans h₁n.symm) hneq

/-- Number of faces `|I(E)|` of cell `E`. -/
def faceCount (E : M.Cell) : ℕ := (M.cellFaces E).card

theorem faceCount_def (E : M.Cell) : M.faceCount E = (M.cellFaces E).card := by rfl

private lemma exists_nonzero_le_zero_two (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ ⟪w, v₁⟫ ≤ 0 ∧ ⟪w, v₂⟫ ≤ 0 := by
  by_cases hv₁ : v₁ = 0
  · by_cases hv₂ : v₂ = 0
    · refine ⟨EuclideanSpace.single 0 1, ?_, by simp [hv₁], by simp [hv₂]⟩
      intro h
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      simp at this
    · refine ⟨-v₂, neg_ne_zero.2 hv₂, by simp [hv₁], ?_⟩
      rw [inner_neg_left, neg_nonpos]
      exact real_inner_self_nonneg
  · let w₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-v₁ 1, v₁ 0]
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hv₁ (by
      ext k; fin_cases k
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
      · exact neg_eq_zero.1 (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h))
    have hw₀_v1 : ⟪w₀, v₁⟫ = 0 := by
      simp [w₀, PiLp.inner_apply, Fin.sum_univ_two]; ring
    by_cases hw₀_v2 : ⟪w₀, v₂⟫ ≤ 0
    · exact ⟨w₀, hw₀_ne, hw₀_v1.le, hw₀_v2⟩
    · exact ⟨-w₀, neg_ne_zero.2 hw₀_ne, by simp [inner_neg_left, hw₀_v1],
        by rw [inner_neg_left, neg_nonpos]; exact le_of_not_ge hw₀_v2⟩

/-- Every bounded nonempty 2D polygonal cell has at least 3 faces (hence `2 ≤ M.faceCount E`). -/
theorem three_le_faceCount (E : M.Cell) : 3 ≤ M.faceCount E := by
  classical
  by_contra hlt
  have hle : (M.cellFaces E).card ≤ 2 :=
    Nat.lt_succ_iff.mp (by simpa [faceCount_def] using Nat.lt_of_not_ge hlt)
  have hcov : ∃ γ₁ γ₂ : M.Face, ∀ γ ∈ M.cellFaces E, γ = γ₁ ∨ γ = γ₂ := by
    rcases Finset.eq_empty_or_nonempty (M.cellFaces E) with hem | ⟨γ₁, hγ₁⟩
    · exfalso
      rcases isClopen_iff.1 ⟨frontier_subset_iff_isClosed.1 (by simp [M.frontier_cell_eq E, hem]),
        M.isOpen_cell E⟩ with he | hu
      · exact (M.cell_nonempty E).ne_empty he
      · obtain ⟨R, hR⟩ := (M.cell_isBounded E).subset_closedBall 0
        have hmem := hR (a := (max R 0 + 1) • EuclideanSpace.single (0 : Fin 2) 1) (by simp [hu])
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          PiLp.norm_single, norm_one, mul_one] at hmem
        linarith [le_max_left R 0, le_max_right R 0]
    · rcases Finset.eq_empty_or_nonempty ((M.cellFaces E).erase γ₁) with hem' | ⟨γ₂, hγ₂⟩
      · refine ⟨γ₁, γ₁, fun γ hγ ↦ Or.inl ?_⟩
        by_contra hne
        exact (Finset.eq_empty_iff_forall_notMem.1 hem') γ (Finset.mem_erase.2 ⟨hne, hγ⟩)
      · refine ⟨γ₁, γ₂, fun γ hγ ↦ ?_⟩
        by_cases h1 : γ = γ₁
        · exact Or.inl h1
        · by_cases h2 : γ = γ₂
          · exact Or.inr h2
          · exfalso
            have hsub : ({γ₁, γ₂, γ} : Finset M.Face) ⊆ M.cellFaces E := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hγ₁
              · exact (Finset.mem_erase.1 hγ₂).2
              · exact hγ
            have h3 : ({γ₁, γ₂, γ} : Finset M.Face).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [Ne.symm h2]
              · simp [Ne.symm (Finset.mem_erase.1 hγ₂).1, Ne.symm h1]
            have := Finset.card_le_card hsub
            omega
  obtain ⟨γ₁, γ₂, hcov⟩ := hcov
  let v₁ : EuclideanSpace ℝ (Fin 2) := if γ₁ ∈ M.cellFaces E then M.outNormal E γ₁ else 0
  let v₂ : EuclideanSpace ℝ (Fin 2) := if γ₂ ∈ M.cellFaces E then M.outNormal E γ₂ else 0
  obtain ⟨w, hw_ne, hw1, hw2⟩ := exists_nonzero_le_zero_two v₁ v₂
  obtain ⟨x₀, hx₀⟩ := M.cell_nonempty E
  have hdisj_frontier : ∀ t : ℝ, 0 ≤ t → x₀ + t • w ∉ frontier (M.cell E) := fun t ht hfr ↦ by
    rw [M.frontier_cell_eq E] at hfr
    obtain ⟨γ, hγE, hxγ⟩ := mem_iUnion₂.1 hfr
    have hlt_off : ⟪x₀, M.outNormal E γ⟫ < M.cellFaceOffset E γ := by
      have hout := M.outNormal_strict_outward E γ hγE x₀ hx₀ (x₀ + t • w) hxγ
      rw [← cellFaceOffset_spec M hγE hxγ]
      rw [inner_sub_left] at hout
      linarith
    have hw_le : ⟪w, M.outNormal E γ⟫ ≤ 0 := by
      rcases hcov γ hγE with rfl | rfl
      · simpa [v₁, hγE] using hw1
      · simpa [v₂, hγE] using hw2
    have heq_off : ⟪x₀ + t • w, M.outNormal E γ⟫ = M.cellFaceOffset E γ :=
      cellFaceOffset_spec M hγE hxγ
    rw [inner_add_left, real_inner_smul_left] at heq_off
    have hle0 : t * ⟪w, M.outNormal E γ⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hw_le
    linarith
  have hpath : ∀ t : ℝ, 0 ≤ t → x₀ + t • w ∈ M.cell E := fun t ht ↦ by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := (fun s : ℝ ↦ x₀ + s • w) '' Ici 0
    have hS_conn : IsPreconnected S :=
      isPreconnected_Ici.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hS_sub : S ⊆ M.cell E ∪ (closure (M.cell E))ᶜ := fun z ⟨s, hs, hzs⟩ ↦ by
      dsimp at hzs
      by_cases hzm : z ∈ M.cell E
      · exact Or.inl hzm
      · right
        intro hcl
        have hfr : x₀ + s • w ∈ frontier (M.cell E) :=
          ⟨hzs ▸ hcl, by simpa [(M.isOpen_cell E).interior_eq, hzs] using hzm⟩
        exact hdisj_frontier s hs hfr
    have hS_ne : (S ∩ M.cell E).Nonempty := ⟨x₀, ⟨0, le_rfl, by simp⟩, hx₀⟩
    have hsub := hS_conn.subset_left_of_subset_union (M.isOpen_cell E) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hS_sub hS_ne
    exact hsub ⟨t, ht, rfl⟩
  obtain ⟨R, hR⟩ := (M.cell_isBounded E).subset_closedBall 0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖w‖
  have ht0 : 0 ≤ t := by positivity
  have hmem := hR (hpath t ht0)
  rw [mem_closedBall_zero_iff] at hmem
  have htri : t * ‖w‖ - ‖x₀‖ ≤ ‖x₀ + t • w‖ := by
    have := norm_sub_norm_le (t • w) (-x₀)
    simpa [sub_neg_eq_add, norm_smul, Real.norm_of_nonneg ht0, add_comm (t • w) x₀] using this
  have htw : t * ‖w‖ = max R 0 + ‖x₀‖ + 1 := by
    dsimp [t]; field_simp [norm_ne_zero_iff.2 hw_ne]
  linarith [le_max_left R 0]

theorem two_le_faceCount (E : M.Cell) : 2 ≤ M.faceCount E :=
  (by norm_num : 2 ≤ 3).trans (M.three_le_faceCount E)

/-- Canonical face enumeration `Fin (M.faceCount E) ≃ {γ // γ ∈ M.cellFaces E}`. -/
def faceEquiv (E : M.Cell) : Fin (M.faceCount E) ≃ {γ : M.Face // γ ∈ M.cellFaces E} :=
  ((M.cellFaces E).equivFin).symm

/-- `i`-th face `γ_i ∈ M.cellFaces E` for `i : Fin (M.faceCount E)`. -/
def faceAt (E : M.Cell) (i : Fin (M.faceCount E)) : M.Face :=
  (M.faceEquiv E i).1

theorem faceAt_mem (E : M.Cell) (i : Fin (M.faceCount E)) :
    M.faceAt E i ∈ M.cellFaces E :=
  (M.faceEquiv E i).2

theorem faceAt_injective (E : M.Cell) : Function.Injective (M.faceAt E) := fun _ _ h ↦
  (M.faceEquiv E).injective (Subtype.ext h)

theorem sum_faceAt {G : Type*} [AddCommMonoid G] (E : M.Cell) (f : M.Face → G) :
    ∑ i : Fin (M.faceCount E), f (M.faceAt E i) = ∑ γ ∈ M.cellFaces E, f γ := by
  have heq : ∑ i : Fin (M.faceCount E), f (M.faceAt E i) =
      ∑ x : {γ : M.Face // γ ∈ M.cellFaces E}, f x.1 :=
    Fintype.sum_equiv (M.faceEquiv E) _ (fun x ↦ f x.1) (fun _ ↦ rfl)
  rw [heq, Finset.univ_eq_attach]
  exact Finset.sum_attach (M.cellFaces E) f

/-- Cellwise Gauss--Green divergence theorem (`eq: surface forms int by parts` ingredient):
`∫_E tr(DΦ) = ∑ γ ∈ cellFaces E, ∫_γ ⟪Φ y, outNormal E γ⟫ dH¹(y)`. -/
theorem setIntegral_cell_trace_fderiv (E : M.Cell)
    {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in M.cell E, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
    ∑ γ ∈ M.cellFaces E, ∫ y in M.face γ, ⟪Φ y, M.outNormal E γ⟫ ∂μHE[1] := by
  classical
  obtain ⟨ι, _, ν, c, hν, hdist, hcell⟩ := M.cell_polyhedral E
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv hν hdist c
    (hcell ▸ M.cell_isBounded E) hΦ
  rw [← hcell, finrank_euclideanSpace_fin] at hgg
  norm_num at hgg
  rw [hgg]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  choose fIdx hfIdx using fun γ (hE : γ ∈ M.cellFaces E) ↦
    M.exists_polyhedronFacet_of_mem_cellFaces hE hν hdist hcell
  let F_of (i : ι) := (M.cellFaces E).filter (fun γ ↦ M.outNormal E γ = ν i)
  have hfacet_ae (i : ι) :
      polyhedronFacet ν c i =ᵐ[μHE[1]] ⋃ γ ∈ F_of i, M.face γ := by
    have hsub1 : (⋃ γ ∈ F_of i, M.face γ) ⊆ polyhedronFacet ν c i :=
      iUnion₂_subset fun γ hγ ↦ by
        rw [Finset.mem_filter] at hγ
        exact (by_contra fun hne ↦ hdist hne ((hfIdx γ hγ.1).1.symm.trans hγ.2) :
          fIdx γ hγ.1 = i) ▸ (hfIdx γ hγ.1).2
    refine ae_eq_set.2 ⟨measure_mono_null (t := polyhedronRidgeLocus ν c) (fun x hx ↦ ?_)
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c),
      by rw [sdiff_eq_empty.2 hsub1, measure_empty]⟩
    obtain ⟨γ, hγE, hxγ⟩ := mem_iUnion₂.1 (M.frontier_cell_eq E ▸ hcell ▸ hx.1.1)
    have hne : fIdx γ hγE ≠ i := fun heq ↦
      hx.2 (mem_biUnion (Finset.mem_filter.2 ⟨hγE, heq ▸ (hfIdx γ hγE).1⟩) hxγ)
    exact mem_polyhedronRidgeLocus_iff.2
      ⟨fIdx γ hγE, i, hne.symm, ⟨hx.1.1, ((hfIdx γ hγE).2 hxγ).2⟩, hx.1.2⟩
  have hsum_i (i : ι) : ∫ y in polyhedronFacet ν c i, ⟪Φ y, ν i⟫ ∂μHE[1] =
      ∑ γ ∈ F_of i, ∫ y in M.face γ, ⟪Φ y, M.outNormal E γ⟫ ∂μHE[1] := by
    rw [setIntegral_congr_set (hfacet_ae i)]
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪Φ y, ν i⟫ :=
      hΦ.continuous.inner continuous_const
    have hint (γ : M.Face) : IntegrableOn (fun y ↦ ⟪Φ y, ν i⟫) (M.face γ) μHE[1] :=
      let ⟨_, hC⟩ := (M.isCompact_face γ).exists_bound_of_continuousOn hcont.continuousOn
      Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top γ).ne
        hcont.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face γ)).mono hC)
    have hbi (s : Finset M.Face) :
        ∫ y in ⋃ γ ∈ s, M.face γ, ⟪Φ y, ν i⟫ ∂μHE[1] =
          ∑ γ ∈ s, ∫ y in M.face γ, ⟪Φ y, ν i⟫ ∂μHE[1] := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setIntegral_union₀ _ _ (hint a)
          (integrableOn_finset_iUnion.2 fun γ _ ↦ hint γ), ih]
        · rw [AEDisjoint, inter_iUnion₂]
          exact (measure_biUnion_null_iff s.countable_toSet).2 fun γ hγ ↦
            M.face_pairwise_null fun h ↦ ha (h ▸ hγ)
        · exact (MeasurableSet.biUnion s.countable_toSet
            fun γ _ ↦ M.measurableSet_face γ).nullMeasurableSet
    rw [hbi]
    exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.1 hγ).2]
  simp_rw [hsum_i]
  obtain ⟨γ₀, hγ₀⟩ :=
    Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (M.three_le_faceCount E))
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun γ ↦ if h : γ ∈ M.cellFaces E then fIdx γ h else fIdx γ₀ hγ₀)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr (by
    ext γ; simp only [F_of, Finset.mem_filter]
    refine ⟨fun ⟨hγE, hνeq⟩ ↦ ⟨hγE, ?_⟩,
      fun ⟨hγE, hfi⟩ ↦ ⟨hγE, (dite_eq_left hγE ▸ hfi) ▸ (hfIdx γ hγE).1⟩⟩
    rw [dite_eq_left hγE]
    exact by_contra fun hne ↦ hdist hne ((hfIdx γ hγE).1.symm.trans hνeq)) fun _ _ ↦ rfl

/-- Scalar directional cellwise Gauss--Green theorem for `g ∈ C¹(ℝ²; ℝ)` and `v ∈ ℝ²`. -/
theorem setIntegral_cell_fderiv_apply (E : M.Cell) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ 1 g) (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in M.cell E, fderiv ℝ g x v =
      ∑ γ ∈ M.cellFaces E, ⟪v, M.outNormal E γ⟫ * ∫ y in M.face γ, g y ∂μHE[1] := by
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ g x • v
  have hdiv := M.setIntegral_cell_trace_fderiv E (Φ := Φ) (hg.smul contDiff_const)
  have hlhs (x) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      fderiv ℝ g x v := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
    rw [((hg.differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv,
      LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
    conv_rhs => rw [← b.sum_repr' v, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hlhs] at hdiv
  rw [hdiv]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    simp_rw [Φ, real_inner_smul_left, mul_comm _ ⟪v, M.outNormal E γ⟫, integral_const_mul]

/-- The Lebesgue measure of `Ω \ ⋃ E, M.cell E` is zero. -/
theorem volume_omega_sdiff_iUnion_cell_eq_zero :
    volume (Ω \ ⋃ E, M.cell E) = 0 := by
  have hsub : Ω \ ⋃ E, M.cell E ⊆ ⋃ E, frontier (M.cell E) := fun x ⟨hxΩ, hxU⟩ ↦ by
    have hxcl : x ∈ closure Ω := subset_closure hxΩ
    rw [← M.iUnion_closure_cell] at hxcl
    obtain ⟨E, hEx⟩ := mem_iUnion.1 hxcl
    exact mem_iUnion.2 ⟨E, hEx, fun hxint ↦
      hxU (mem_iUnion.2 ⟨E, (M.isOpen_cell E).interior_eq ▸ hxint⟩)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun E ↦ ?_)
  have hfr : frontier (M.cell E) ⊆ ⋃ γ ∈ M.cellFaces E,
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, M.faceNormal γ⟫ = M.faceOffset γ} := by
    rw [M.frontier_cell_eq E]
    exact iUnion₂_mono fun γ _ ↦ M.face_subset_hyperplane γ
  refine measure_mono_null hfr ((measure_biUnion_null_iff (M.cellFaces E).countable_toSet).2
    fun γ _ ↦ ?_)
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | ⟪x, M.faceNormal γ⟫ = M.faceOffset γ}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
          real_inner_smul_left, inner_sub_left] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  have hne : H ≠ ⊤ := fun htop ↦ by
    have h1 : (M.faceOffset γ + 1) • M.faceNormal γ ∈ H := by
      rw [htop]; trivial
    change ⟪(M.faceOffset γ + 1) • M.faceNormal γ, M.faceNormal γ⟫ = M.faceOffset γ at h1
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, M.faceNormal_norm γ] at h1
    linarith
  exact Measure.addHaar_affineSubspace volume H hne

end BasicAPI

end CutCellMesh

end CutCellMesh

/-! ### 2. Discontinuous Galerkin Function Space `V_h^r` and `L²(Ω)` Inner Product -/

section DGSpace

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- The discontinuous Galerkin space `V_h^r` of piecewise polynomials of degree at most `r` on
`M : CutCellMesh Ω`. -/
abbrev DGFunction (M : CutCellMesh Ω) (r : ℕ) : Type _ :=
  M.Cell → PolyVec r

/-- Pointwise evaluation `toL2Fun M w_h : ℝ² → ℝ³` of a discrete function `w_h ∈ V_h^r` on `Ω`
(evaluating `w_h E` on `M.cell E` and `0` elsewhere). -/
def toL2Fun (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : ∃ E : M.Cell, x ∈ M.cell E then evalPolyVec (w h.choose) x else 0

theorem toL2Fun_of_mem_cell (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) {E : M.Cell}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ M.cell E) :
    toL2Fun M w x = evalPolyVec (w E) x := by
  classical
  have hex : ∃ E' : M.Cell, x ∈ M.cell E' := ⟨E, hx⟩
  rw [toL2Fun, dite_eq_left hex]
  have heq : hex.choose = E := by
    by_contra hne
    exact (M.cell_pairwise_disjoint hne).le_bot ⟨hex.choose_spec, hx⟩
  rw [heq]

theorem toL2Fun_zero (M : CutCellMesh Ω) (r : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    toL2Fun M (0 : DGFunction M r) x = 0 := by
  classical
  by_cases h : ∃ E : M.Cell, x ∈ M.cell E
  · rw [toL2Fun, dite_eq_left h]; simp
  · rw [toL2Fun, dite_eq_right h]

theorem toL2Fun_add (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    toL2Fun M (u + v) x = toL2Fun M u x + toL2Fun M v x := by
  classical
  by_cases h : ∃ E : M.Cell, x ∈ M.cell E
  · obtain ⟨E, hE⟩ := h
    simp [toL2Fun_of_mem_cell M _ hE]
  · simp [toL2Fun, dite_eq_right h]

theorem toL2Fun_sub (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    toL2Fun M (u - v) x = toL2Fun M u x - toL2Fun M v x := by
  classical
  by_cases h : ∃ E : M.Cell, x ∈ M.cell E
  · obtain ⟨E, hE⟩ := h
    simp [toL2Fun_of_mem_cell M _ hE]
  · simp [toL2Fun, dite_eq_right h]

theorem toL2Fun_smul (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (u : DGFunction M r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    toL2Fun M (c • u) x = c • toL2Fun M u x := by
  classical
  by_cases h : ∃ E : M.Cell, x ∈ M.cell E
  · obtain ⟨E, hE⟩ := h
    simp [toL2Fun_of_mem_cell M _ hE]
  · simp [toL2Fun, dite_eq_right h]

/-- `toL2Fun M` is injective on `DGFunction M r`. -/
theorem toL2Fun_injective (M : CutCellMesh Ω) {r : ℕ} :
    Function.Injective (toL2Fun M (r := r)) := fun u v heq ↦ by
  funext E
  refine eq_of_evalPolyVec_eqOn_open (M.isOpen_cell E) (M.cell_nonempty E) fun x hx ↦ ?_
  rw [← toL2Fun_of_mem_cell M u hx, ← toL2Fun_of_mem_cell M v hx, heq]

/-- Every `toL2Fun M w` is measurable (hence `AEStronglyMeasurable`) and in `L²(Ω)`. -/
theorem aestronglyMeasurable_toL2Fun (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) :
    AEStronglyMeasurable (toL2Fun M w) (volume.restrict Ω) := by
  classical
  have hsum : toL2Fun M w =
      fun x ↦ ∑ E : M.Cell, (M.cell E).indicator (evalPolyVec (w E)) x := by
    ext x
    by_cases h : ∃ E : M.Cell, x ∈ M.cell E
    · obtain ⟨E₀, hE₀⟩ := h
      rw [toL2Fun_of_mem_cell M w hE₀]
      symm
      rw [Finset.sum_eq_single E₀ (fun E _ hne ↦ Set.indicator_of_notMem
          (fun hx ↦ (M.cell_pairwise_disjoint hne).le_bot ⟨hx, hE₀⟩) _)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ E₀))), Set.indicator_of_mem hE₀]
    · have hmem : ∀ E : M.Cell, x ∉ M.cell E := fun E hx ↦ h ⟨E, hx⟩
      rw [toL2Fun, dite_eq_right h]
      simp [hmem]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun E _ ↦ ?_
  exact ((continuous_evalPolyVec (w E)).aestronglyMeasurable).indicator (M.measurableSet_cell E)

theorem memLp_toL2Fun (M : CutCellMesh Ω) {r : ℕ} (w : DGFunction M r) :
    MemLp (toL2Fun M w) 2 (volume.restrict Ω) := by
  have hbd : ∀ E : M.Cell, ∃ C : ℝ, ∀ x ∈ M.cell E, ‖evalPolyVec (w E) x‖ ≤ C := fun E ↦
    let ⟨C, hC⟩ := (M.isCompact_closure_cell E).exists_bound_of_continuousOn
      (continuous_evalPolyVec (w E)).continuousOn
    ⟨C, fun x hx ↦ hC x (subset_closure hx)⟩
  choose C hC using hbd
  let Cmax : ℝ := ∑ E : M.Cell, max (C E) 0
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun E _ ↦ le_max_right _ _
  have hae : ∀ᵐ x ∂(volume.restrict Ω), ‖toL2Fun M w x‖ ≤ Cmax := by
    filter_upwards [ae_restrict_mem M.omega_isOpen.measurableSet] with x _
    classical
    by_cases h : ∃ E : M.Cell, x ∈ M.cell E
    · obtain ⟨E, hE⟩ := h
      rw [toL2Fun_of_mem_cell M w hE]
      exact (hC E x hE).trans ((le_max_left _ 0).trans
        (Finset.single_le_sum (fun E' _ ↦ le_max_right (C E') 0) (Finset.mem_univ E)))
    · rw [toL2Fun, dite_eq_right h, norm_zero]
      exact hCmax_nn
  have hvol : volume Ω < ⊤ := by
    have hcl : Ω ⊆ ⋃ E : M.Cell, closure (M.cell E) := by
      rw [M.iUnion_closure_cell]; exact subset_closure
    refine (measure_mono hcl).trans_lt ((measure_iUnion_le _).trans_lt ?_)
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun E _ ↦ (M.isCompact_closure_cell E).measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvol⟩
  exact MemLp.of_bound (aestronglyMeasurable_toL2Fun M w) Cmax (hae.mono fun _ hx ↦ hx)

/-- Global `L²(Ω)` inner product of two DG functions `u, v ∈ V_h^r`. -/
def l2Inner (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) : ℝ :=
  ∫ x in Ω, ⟪toL2Fun M u x, toL2Fun M v x⟫

/-- Squared `L²(Ω)` norm `‖u‖_{L²(Ω)}²` of a DG function `u ∈ V_h^r`. -/
def l2NormSq (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) : ℝ :=
  ∫ x in Ω, ‖toL2Fun M u x‖ ^ 2

theorem l2Inner_def (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) :
    l2Inner M u v = ∫ x in Ω, ⟪toL2Fun M u x, toL2Fun M v x⟫ := by rfl

theorem l2NormSq_def (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) :
    l2NormSq M u = ∫ x in Ω, ‖toL2Fun M u x‖ ^ 2 := by rfl

theorem l2NormSq_eq_l2Inner (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) :
    l2NormSq M u = l2Inner M u u := by
  simp only [l2NormSq_def, l2Inner_def, real_inner_self_eq_norm_sq]

theorem l2NormSq_nonneg (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) :
    0 ≤ l2NormSq M u :=
  setIntegral_nonneg M.omega_isOpen.measurableSet fun _ _ ↦ sq_nonneg _

theorem integrableOn_inner_toL2Fun (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) :
    IntegrableOn (fun x ↦ ⟪toL2Fun M u x, toL2Fun M v x⟫) Ω volume := by
  have hu := memLp_toL2Fun M u
  have hv := memLp_toL2Fun M v
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
  rw [hxu, hxv]

theorem l2Inner_add_left (M : CutCellMesh Ω) {r : ℕ} (u₁ u₂ v : DGFunction M r) :
    l2Inner M (u₁ + u₂) v = l2Inner M u₁ v + l2Inner M u₂ v := by
  simp only [l2Inner_def, toL2Fun_add, inner_add_left]
  exact integral_add (integrableOn_inner_toL2Fun M u₁ v) (integrableOn_inner_toL2Fun M u₂ v)

theorem l2Inner_add_right (M : CutCellMesh Ω) {r : ℕ} (u v₁ v₂ : DGFunction M r) :
    l2Inner M u (v₁ + v₂) = l2Inner M u v₁ + l2Inner M u v₂ := by
  simp only [l2Inner_def, toL2Fun_add, inner_add_right]
  exact integral_add (integrableOn_inner_toL2Fun M u v₁) (integrableOn_inner_toL2Fun M u v₂)

theorem l2Inner_smul_left (M : CutCellMesh Ω) {r : ℕ} (k : ℝ) (u v : DGFunction M r) :
    l2Inner M (k • u) v = k * l2Inner M u v := by
  simp only [l2Inner_def, toL2Fun_smul, real_inner_smul_left, integral_const_mul]

theorem l2Inner_smul_right (M : CutCellMesh Ω) {r : ℕ} (k : ℝ) (u v : DGFunction M r) :
    l2Inner M u (k • v) = k * l2Inner M u v := by
  simp only [l2Inner_def, toL2Fun_smul, real_inner_smul_right, integral_const_mul]

theorem l2Inner_comm (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) :
    l2Inner M u v = l2Inner M v u := by
  simp only [l2Inner_def, real_inner_comm]

/-- Decomposition of the global `L²(Ω)` inner product as a sum of cell integrals. -/
theorem l2Inner_eq_sum_cell (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) :
    l2Inner M u v = ∑ E : M.Cell, ∫ x in M.cell E,
      ⟪evalPolyVec (u E) x, evalPolyVec (v E) x⟫ := by
  rw [l2Inner_def]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ E : M.Cell, M.cell E
  have hsub : U ⊆ Ω := iUnion_subset M.cell_subset
  have hdiff : volume (Ω \ U) = 0 := M.volume_omega_sdiff_iUnion_cell_eq_zero
  have hae : (Ω : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] U :=
    ae_eq_set.2 ⟨hdiff, by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩
  rw [setIntegral_congr_set hae,
    integral_iUnion (fun E ↦ M.measurableSet_cell E) M.cell_pairwise_disjoint
      ((integrableOn_inner_toL2Fun M u v).mono_set hsub), tsum_fintype]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  refine setIntegral_congr_fun (M.measurableSet_cell E) fun x hx ↦ ?_
  rw [toL2Fun_of_mem_cell M u hx, toL2Fun_of_mem_cell M v hx]

/-- Non-degeneracy of the `L²(Ω)` norm on `DGFunction M r`: `l2NormSq M u = 0 ↔ u = 0`. -/
theorem l2NormSq_eq_zero_iff (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) :
    l2NormSq M u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    rw [l2NormSq_eq_l2Inner, l2Inner_eq_sum_cell] at h0
    have hcell_nn (E : M.Cell) :
        0 ≤ ∫ x in M.cell E, ⟪evalPolyVec (u E) x, evalPolyVec (u E) x⟫ :=
      setIntegral_nonneg (M.measurableSet_cell E) fun x _ ↦ real_inner_self_nonneg
    have hcell_zero := (Finset.sum_eq_zero_iff_of_nonneg fun E _ ↦ hcell_nn E).1 h0
    funext E
    have hE0 := hcell_zero E (Finset.mem_univ E)
    have hint : IntegrableOn (fun x ↦ ⟪evalPolyVec (u E) x, evalPolyVec (u E) x⟫)
        (M.cell E) volume := by
      refine ((integrableOn_inner_toL2Fun M u u).mono_set (M.cell_subset E)).congr_fun
        (fun x hx ↦ ?_) (M.measurableSet_cell E)
      dsimp
      rw [toL2Fun_of_mem_cell M u hx]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ real_inner_self_nonneg) hint).1 hE0
    have hcont : Continuous fun x ↦ ⟪evalPolyVec (u E) x, evalPolyVec (u E) x⟫ :=
      (continuous_evalPolyVec (u E)).inner (continuous_evalPolyVec (u E))
    have hall : ∀ x ∈ M.cell E, ⟪evalPolyVec (u E) x, evalPolyVec (u E) x⟫ = 0 := fun x hx ↦ by
      by_contra hne
      have hopen : IsOpen (M.cell E ∩ {y | ⟪evalPolyVec (u E) y, evalPolyVec (u E) y⟫ ≠ 0}) :=
        (M.isOpen_cell E).inter (isOpen_ne_fun hcont continuous_const)
      have hpos :
          0 < volume (M.cell E ∩ {y | ⟪evalPolyVec (u E) y, evalPolyVec (u E) y⟫ ≠ 0}) :=
        hopen.measure_pos volume ⟨x, hx, hne⟩
      have hnull :
          volume (M.cell E ∩ {y | ⟪evalPolyVec (u E) y, evalPolyVec (u E) y⟫ ≠ 0}) = 0 := by
        rw [EventuallyEq, ae_iff,
          Measure.restrict_apply₀' (M.measurableSet_cell E).nullMeasurableSet] at hae
        simpa [Pi.zero_apply, inter_comm] using hae
      exact hpos.ne' hnull
    refine eq_of_evalPolyVec_eqOn_open (M.isOpen_cell E) (M.cell_nonempty E) fun x hx ↦ ?_
    simpa using inner_self_eq_zero.1 (hall x hx)
  · rintro rfl
    simp [l2NormSq_def, toL2Fun_zero]

/-- The `L²` norm squared of `u ∈ V_h^r` equals the Mathlib `Lp` norm squared on `Ω`. -/
theorem l2NormSq_eq_lp_norm_sq (M : CutCellMesh Ω) {r : ℕ} (u : DGFunction M r) :
    l2NormSq M u = ‖(memLp_toL2Fun M u).toLp (toL2Fun M u)‖ ^ 2 := by
  have hev : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hu := memLp_toL2Fun M u
  rw [l2NormSq_def, Lp.norm_toLp (toL2Fun M u) hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hev htop hu.aestronglyMeasurable,
    ← ENNReal.toReal_rpow]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hint : Integrable (fun x ↦ ‖toL2Fun M u x‖ ^ 2) (volume.restrict Ω) := by
    have := (integrableOn_inner_toL2Fun M u u).integrable
    simpa only [real_inner_self_eq_norm_sq] using this
  have hpos : 0 ≤ᵐ[volume.restrict Ω] (fun x ↦ ‖toL2Fun M u x‖ ^ 2) :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hpos hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]

end DGSpace

end Papers.arxiv_2601_19877
