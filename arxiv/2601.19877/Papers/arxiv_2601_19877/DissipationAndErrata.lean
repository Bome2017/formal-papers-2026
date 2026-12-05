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

public import Papers.arxiv_2601_19877.CutCellGeometryWitness
public import Papers.arxiv_2601_19877.DoDStabilization

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.PDE.CaffarelliSilvestre.Growth
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Global Dissipation, CFL Bounds, and Cut-Cell Counterexamples

Formalizes reflecting-wall boundary dissipativity, global energy dissipativity of the
DoD-stabilized diffusive bilinear form $s_h + J_h^s$ (Lemma 2 of Birke, Engwer, May, Petri, and
Ranocha, `arXiv:2601.19877v1`), the standard and cut-cell CFL bounds of Section 5.1 together with
concrete verification of all DoD mesh and stabilization-parameter hypotheses on `cutSquare4Mesh`,
and explicit counterexamples on `cutSquare4Mesh` for the statement discrepancies documented in
`README.md#formalization-notes`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_19877.IsBoundaryDissipative`,
  `isBoundaryDissipative_zeroDiffusiveOp`, `isBoundaryDissipative_laxFriedrichsOp`,
  `baseDissipationForm_self_nonneg`, `dodTotalDissipation_self_nonneg`,
  `dodTotalDissipation_laxFriedrichs_self_nonneg`
* `Papers.arxiv_2601_19877.standardCFLBound`, `cutCellCFLBound`,
  `volFraction_cutSquare4Mesh_zero`, `volFraction_cutSquare4Mesh_one`,
  `volFraction_cutSquare4Mesh_two`, `volFraction_cutSquare4Mesh_three`,
  `smallCells_cutSquare4Mesh_one_tenth`, `dodMeshHypotheses_cutSquare4Mesh_one_tenth`,
  `maxFaceMeasure_cutSquare4Mesh_three`, `cellCapacity_cutSquare4Mesh_three_at_cutCellCFL`,
  `stabParam_cutSquare4Mesh_at_cutCellCFL`
* `Papers.arxiv_2601_19877.stateVec`, `constPolyVec`, `coupledDiffusiveOp`,
  `negatedFaceSurfaceDecomp`, `faceOrientedSurfaceDecomp`, `faceOrientedCentralSurfPropForm`,
  `exists_counterexample_negatedFaceSurfaceDecomp`,
  `exists_counterexample_faceOriented_surfaceDecomp`,
  `exists_counterexample_faceOriented_centralPropBalance`,
  `exists_counterexample_lemma2_nonBoundaryDissipative`,
  `exists_counterexample_lemma2_negativeStabParam`

## Source correspondence

* `main.tex`:
  - Section 2.2 (`eq: surface forms`, unnumbered cellwise decomposition of $a_h$, lines 322--327)
  - Section 3 (`def: propagation forms`, `exam: central propagation forms`, lines 575--641)
  - Section 4 (`\label{lem: global dissipation}`, lines 1073--1095)
  - Section 5.1 (`\label{eq: standard cfl condition}`,
    lines 1132--1143)

## Formalization Notes

* Formalization notes on `cutSquare4Mesh` (`c = 1`, `α = 1/10`):
  1. In Section 2.2, distributing the leading minus sign over the cellwise surface sums in the
     unnumbered display for $a_h$ flips the sign of the surface terms
     (`exists_counterexample_negatedFaceSurfaceDecomp`).
  2. Using fixed face-oriented forms $b_\gamma$ rather than cell-outward forms $b_\gamma^E$ alters
     internal-face signs in the cellwise decomposition of $a_h$ and in Example 1's pairwise
     propagation balance (`exists_counterexample_faceOriented_surfaceDecomp`,
     `exists_counterexample_faceOriented_centralPropBalance`).
  3. Lemma 2 (`s_h(w_h, w_h) + J_h^s(w_h, w_h) ≥ 0`) uses two hypotheses stated in its proof body
     rather than its lemma header: compatibility of $S_n$ with reflecting-wall mirroring
     (`IsBoundaryDissipative S`, cf. `exists_counterexample_lemma2_nonBoundaryDissipative`) and
     nonnegativity of the stabilization parameter $\eta_E \in [0, 1]$ on small cells
     (`exists_counterexample_lemma2_negativeStabParam`).
-/

public section

noncomputable section

open Bornology Filter Matrix MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Boundary Dissipativity and Global Dissipation -/

section GlobalDissipation

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Reflecting-wall boundary dissipativity condition for a linear diffusive operator `S`:
for every unit normal `n` (`‖n‖ = 1`) and state `u ∈ ℝ³`, `0 ≤ ⟪S_n(u, M_n(u)), u⟫`. -/
def IsBoundaryDissipative (S : DiffusiveOp) : Prop :=
  ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
    ∀ u : EuclideanSpace ℝ (Fin 3), 0 ≤ ⟪S.eval n u (mirrorState n u), u⟫

theorem IsBoundaryDissipative_def (S : DiffusiveOp) :
    IsBoundaryDissipative S =
      (∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
        ∀ u : EuclideanSpace ℝ (Fin 3), 0 ≤ ⟪S.eval n u (mirrorState n u), u⟫) := by
  rfl

@[simp, grind =]
theorem isBoundaryDissipative_iff (S : DiffusiveOp) :
    IsBoundaryDissipative S ↔
      ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 →
        ∀ u : EuclideanSpace ℝ (Fin 3), 0 ≤ ⟪S.eval n u (mirrorState n u), u⟫ :=
  Iff.rfl

/-- The zero diffusive operator satisfies reflecting-wall boundary dissipativity. -/
theorem isBoundaryDissipative_zeroDiffusiveOp :
    IsBoundaryDissipative zeroDiffusiveOp := by
  intro n _ u
  simp

/-- The Lax--Friedrichs diffusive operator `S_n(u^μ, u^ν) = (c / 2)(u^μ - u^ν)` with `0 ≤ c`
satisfies reflecting-wall boundary dissipativity, since
`⟪(c / 2)(u - M_n(u)), u⟫ = c (v · n)² ≥ 0`. -/
theorem isBoundaryDissipative_laxFriedrichsOp (c : ℝ) (hc : 0 ≤ c) :
    IsBoundaryDissipative (laxFriedrichsOp c hc) := by
  intro n _ u
  rw [laxFriedrichsOp_eval]
  have hinner : ⟪(c / 2) • (u - mirrorState n u), u⟫ =
      c * (u 1 * n 0 + u 2 * n 1) ^ 2 := by
    rw [real_inner_smul_left, inner_sub_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      mirrorState_apply_zero, mirrorState_apply_one, mirrorState_apply_two]
    ring
  rw [hinner]
  exact mul_nonneg hc (sq_nonneg _)

/-- Under reflecting-wall boundary dissipativity `IsBoundaryDissipative S`, the base diffusive
bilinear form satisfies `0 ≤ s_h(w_h, w_h)` for all `w_h ∈ V_h^r`. -/
theorem baseDissipationForm_self_nonneg (M : CutCellMesh Ω) {r : ℕ} {S : DiffusiveOp}
    (hBdry : IsBoundaryDissipative S) (w : DGFunction M r) :
    0 ≤ baseDissipationForm M S w w := by
  rw [baseDissipationForm_def]
  refine add_nonneg (Finset.sum_nonneg fun γ _ ↦ ?_) (Finset.sum_nonneg fun γ _ ↦ ?_)
  · refine setIntegral_nonneg (M.measurableSet_face γ) fun y _ ↦ ?_
    rw [faceJump_def]
    exact inner_diffusiveOp_eval_sub_nonneg S (M.faceNormal_norm γ) _ _
  · refine setIntegral_nonneg (M.measurableSet_face γ) fun y _ ↦ ?_
    exact hBdry (M.faceNormal γ) (M.faceNormal_norm γ) (evalPolyVec (w (M.extCell γ)) y)

/-- The base Lax--Friedrichs diffusive bilinear form is nonnegative on the diagonal. -/
theorem baseDissipationForm_laxFriedrichs_self_nonneg (M : CutCellMesh Ω) {r : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (w : DGFunction M r) :
    0 ≤ baseDissipationForm M (laxFriedrichsOp c hc) w w :=
  baseDissipationForm_self_nonneg M (isBoundaryDissipative_laxFriedrichsOp c hc) w

private lemma sum_smallCells_face_le (M : CutCellMesh Ω) {α : ℝ} (hMesh : DoDMeshHypotheses M α)
    (S_faces : Finset M.Face) (G : M.Cell → Finset M.Face)
    (hG : ∀ E γ, γ ∈ G E ↔ γ ∈ M.cellFaces E ∧ γ ∈ S_faces)
    (η : M.Cell → ℝ) (g : M.Face → ℝ)
    (hη : ∀ E ∈ smallCells M α, η E ≤ 1)
    (hg : ∀ γ ∈ S_faces, 0 ≤ g γ) :
    (∑ E ∈ smallCells M α, η E * ∑ γ ∈ G E, g γ) ≤ ∑ γ ∈ S_faces, g γ := by
  classical
  have hfilter (E : M.Cell) :
      η E * ∑ γ ∈ G E, g γ =
        ∑ γ ∈ S_faces, if γ ∈ M.cellFaces E then η E * g γ else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext γ
    simp [hG E γ, and_comm]
  simp_rw [hfilter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun γ hγS ↦ ?_
  by_cases hex : ∃ E ∈ smallCells M α, γ ∈ M.cellFaces E
  · obtain ⟨E₀, hE₀, hγE₀⟩ := hex
    rw [Finset.sum_eq_single E₀
      (fun E hE hne ↦ ite_eq_right_iff.mpr fun hγE ↦
        absurd (hMesh.eq_of_mem_smallCells_of_mem_cellFaces hE hE₀ hγE hγE₀) hne)
      (fun hnot ↦ absurd hE₀ hnot),
      ite_eq_left_iff.mpr fun hnot ↦ absurd hγE₀ hnot]
    nlinarith [hη E₀ hE₀, hg γ hγS]
  · push Not at hex
    rw [Finset.sum_eq_zero fun E hE ↦
      ite_eq_right_iff.mpr fun hγE ↦ absurd hγE (hex E hE)]
    exact hg γ hγS

/-- Global energy dissipativity of the DoD-stabilized diffusive form: under `DoDMeshHypotheses M α`,
boundary dissipativity `IsBoundaryDissipative S`, and `stabParam M r c dt E ∈ [0, 1]` on all small
cut cells `E ∈ smallCells M α`, `0 ≤ s_h(w_h, w_h) + J_h^s(w_h, w_h)` for every `w_h ∈ V_h^r`. -/
theorem dodTotalDissipation_self_nonneg (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (hMesh : DoDMeshHypotheses M α) {S : DiffusiveOp} (hBdry : IsBoundaryDissipative S)
    (hEta : ∀ E ∈ smallCells M α, stabParam M r c dt E ∈ Set.Icc (0 : ℝ) 1)
    (w : DGFunction M r) :
    0 ≤ baseDissipationForm M S w w + dodDissStab M c dt α S w w := by
  let gInt : M.Face → ℝ := fun γ ↦
    ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (leftTrace M w γ y) (rightTrace M w γ y),
        faceJump M w γ y⟫ ∂μHE[1]
  let gExt : M.Face → ℝ := fun γ ↦
    ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (evalPolyVec (w (M.extCell γ)) y)
          (mirrorState (M.faceNormal γ) (evalPolyVec (w (M.extCell γ)) y)),
        evalPolyVec (w (M.extCell γ)) y⟫ ∂μHE[1]
  have hgInt_nn : ∀ γ ∈ M.intFaces, 0 ≤ gInt γ := fun γ _ ↦
    setIntegral_nonneg (M.measurableSet_face γ) fun y _ ↦ by
      rw [faceJump_def]
      exact inner_diffusiveOp_eval_sub_nonneg S (M.faceNormal_norm γ) _ _
  have hgExt_nn : ∀ γ ∈ M.extFaces, 0 ≤ gExt γ := fun γ _ ↦
    setIntegral_nonneg (M.measurableSet_face γ) fun y _ ↦
      hBdry (M.faceNormal γ) (M.faceNormal_norm γ) (evalPolyVec (w (M.extCell γ)) y)
  have hpair_nn : 0 ≤ ∑ E ∈ smallCells M α, stabParam M r c dt E *
      ∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
        dodPairDissTerm M S E p.1 p.2 w w :=
    Finset.sum_nonneg fun E hE ↦ mul_nonneg (hEta E hE).1
      (Finset.sum_nonneg fun p _ ↦ dodPairDissTerm_self_nonneg M S E p.1 p.2 w)
  have hint_le :
      (∑ E ∈ smallCells M α, stabParam M r c dt E * ∑ γ ∈ M.intCellFaces E, gInt γ) ≤
        ∑ γ ∈ M.intFaces, gInt γ :=
    sum_smallCells_face_le M hMesh M.intFaces M.intCellFaces M.mem_intCellFaces
      (stabParam M r c dt) gInt (fun E hE ↦ (hEta E hE).2) hgInt_nn
  have hext_cell_eq (E : M.Cell) :
      (∑ γ ∈ M.extCellFaces E, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (evalPolyVec (w E) y)
            (mirrorState (M.faceNormal γ) (evalPolyVec (w E) y)),
          evalPolyVec (w E) y⟫ ∂μHE[1]) =
      ∑ γ ∈ M.extCellFaces E, gExt γ :=
    Finset.sum_congr rfl fun γ hγ ↦ by
      obtain ⟨hγE, hγext⟩ := (M.mem_extCellFaces E γ).1 hγ
      dsimp [gExt]
      rw [(M.extCell_spec hγext).2 E hγE]
  have hext_le :
      (∑ E ∈ smallCells M α, stabParam M r c dt E * ∑ γ ∈ M.extCellFaces E, gExt γ) ≤
        ∑ γ ∈ M.extFaces, gExt γ :=
    sum_smallCells_face_le M hMesh M.extFaces M.extCellFaces M.mem_extCellFaces
      (stabParam M r c dt) gExt (fun E hE ↦ (hEta E hE).2) hgExt_nn
  rw [baseDissipationForm_def, dodDissStab_def]
  have hcell (E : M.Cell) :
      dodCellDissTerm M c dt S E w w =
        stabParam M r c dt E *
          (∑ p ∈ Finset.univ.filter
              (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
            dodPairDissTerm M S E p.1 p.2 w w)
        - stabParam M r c dt E * (∑ γ ∈ M.intCellFaces E, gInt γ)
        - stabParam M r c dt E * (∑ γ ∈ M.extCellFaces E, gExt γ) := by
    rw [dodCellDissTerm_def, hext_cell_eq E]
  simp_rw [hcell, Finset.sum_sub_distrib]
  change 0 ≤ ((∑ γ ∈ M.intFaces, gInt γ) + ∑ γ ∈ M.extFaces, gExt γ) + _
  linarith

/-- Specialization of global DoD energy dissipativity to Lax--Friedrichs dissipation with `0 ≤ c`.
-/
theorem dodTotalDissipation_laxFriedrichs_self_nonneg (M : CutCellMesh Ω) {r : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (dt α : ℝ) (hMesh : DoDMeshHypotheses M α)
    (hEta : ∀ E ∈ smallCells M α, stabParam M r c dt E ∈ Set.Icc (0 : ℝ) 1)
    (w : DGFunction M r) :
    0 ≤ baseDissipationForm M (laxFriedrichsOp c hc) w w +
      dodDissStab M c dt α (laxFriedrichsOp c hc) w w :=
  dodTotalDissipation_self_nonneg M c dt α hMesh (isBoundaryDissipative_laxFriedrichsOp c hc)
    hEta w

end GlobalDissipation

/-! ### 2. CFL Bounds and Concrete Verification on `cutSquare4Mesh` -/

section CFLAndCutSquareMesh

/-- Standard Cartesian-grid DG CFL bound `(1 / (2r + 1)) * (h / c)` for polynomial degree `r`,
sound speed `c`, and background Cartesian face length `h`. -/
def standardCFLBound (r : ℕ) (c h : ℝ) : ℝ :=
  (1 / (2 * (r : ℝ) + 1)) * (h / c)

theorem standardCFLBound_def (r : ℕ) (c h : ℝ) :
    standardCFLBound r c h = (1 / (2 * (r : ℝ) + 1)) * (h / c) := by rfl

/-- Relaxed cut-cell CFL bound `(1 / 4) * standardCFLBound r c h` depending only on the background
Cartesian mesh size `h`, polynomial degree `r`, and sound speed `c`. -/
def cutCellCFLBound (r : ℕ) (c h : ℝ) : ℝ :=
  (1 / 4 : ℝ) * standardCFLBound r c h

theorem cutCellCFLBound_def (r : ℕ) (c h : ℝ) :
    cutCellCFLBound r c h = (1 / 4 : ℝ) * standardCFLBound r c h := by rfl

/-- Positivity of `standardCFLBound r c h` for `0 < c` and `0 < h`. -/
theorem standardCFLBound_pos (r : ℕ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    0 < standardCFLBound r c h := by
  rw [standardCFLBound_def]
  positivity

/-- Positivity of `cutCellCFLBound r c h` for `0 < c` and `0 < h`. -/
theorem cutCellCFLBound_pos (r : ℕ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    0 < cutCellCFLBound r c h := by
  rw [cutCellCFLBound_def]
  exact mul_pos (by norm_num) (standardCFLBound_pos r hc hh)

/-- For `0 ≤ c` and `0 ≤ h`, the cut-cell CFL bound does not exceed the standard CFL bound. -/
theorem cutCellCFLBound_le_standardCFLBound (r : ℕ) {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) :
    cutCellCFLBound r c h ≤ standardCFLBound r c h := by
  have hnn : 0 ≤ standardCFLBound r c h := by
    rw [standardCFLBound_def]
    positivity
  rw [cutCellCFLBound_def]
  linarith

/-- Uncut unit cell `0` of `cutSquare4Mesh` has volume fraction `1`. -/
@[simp]
theorem volFraction_cutSquare4Mesh_zero : volFraction cutSquare4Mesh 0 = 1 := by
  rw [volFraction_def, cutSquare4Mesh_cellMeasure_zero, cutSquare4Mesh_bgMeasure]
  norm_num

/-- Cut cell `1` of `cutSquare4Mesh` has exact volume fraction `23 / 32`. -/
@[simp]
theorem volFraction_cutSquare4Mesh_one : volFraction cutSquare4Mesh 1 = 23 / 32 := by
  rw [volFraction_def, cutSquare4Mesh_cellMeasure_one, cutSquare4Mesh_bgMeasure]
  norm_num

/-- Cut cell `2` of `cutSquare4Mesh` has exact volume fraction `23 / 32`. -/
@[simp]
theorem volFraction_cutSquare4Mesh_two : volFraction cutSquare4Mesh 2 = 23 / 32 := by
  rw [volFraction_def, cutSquare4Mesh_cellMeasure_two, cutSquare4Mesh_bgMeasure]
  norm_num

/-- Small triangular cut cell `3` of `cutSquare4Mesh` has exact volume fraction `1 / 32`. -/
@[simp]
theorem volFraction_cutSquare4Mesh_three : volFraction cutSquare4Mesh 3 = 1 / 32 := by
  rw [volFraction_def, cutSquare4Mesh_cellMeasure_three, cutSquare4Mesh_bgMeasure]
  norm_num

/-- At volume-fraction threshold `α = 1 / 10`, the small-cell set of `cutSquare4Mesh` is `{3}`. -/
theorem smallCells_cutSquare4Mesh_one_tenth :
    smallCells cutSquare4Mesh (1 / 10) = {3} := by
  ext E
  rw [mem_smallCells, Finset.mem_singleton]
  fin_cases E
  · simp only [Fin.zero_eta, volFraction_cutSquare4Mesh_zero]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩
  · simp only [Fin.mk_one, volFraction_cutSquare4Mesh_one]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩
  · change volFraction cutSquare4Mesh 2 < 1 / 10 ↔ (2 : cutSquare4Mesh.Cell) = 3
    rw [volFraction_cutSquare4Mesh_two]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩
  · change volFraction cutSquare4Mesh 3 < 1 / 10 ↔ (3 : cutSquare4Mesh.Cell) = 3
    rw [volFraction_cutSquare4Mesh_three]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩

/-- `cutSquare4Mesh` satisfies all geometric `DoDMeshHypotheses` at threshold `α = 1 / 10`. -/
theorem dodMeshHypotheses_cutSquare4Mesh_one_tenth :
    DoDMeshHypotheses cutSquare4Mesh (1 / 10) where
  alpha_mem := by norm_num
  no_small_neighbors E hE _ _ _ E' hne _ hE' := by
    rw [smallCells_cutSquare4Mesh_one_tenth, Finset.mem_singleton] at hE hE'
    exact hne (hE.trans hE'.symm)
  at_most_one_extFace E hE γ₁ hγ₁ γ₂ hγ₂ hext₁ hext₂ := by
    rw [smallCells_cutSquare4Mesh_one_tenth, Finset.mem_singleton] at hE
    subst hE
    rw [cutSquare4Mesh_cellFaces_three] at hγ₁ hγ₂
    rw [cutSquare4Mesh_extFaces] at hext₁ hext₂
    revert γ₁ γ₂
    decide
  non_anisotropic := ⟨4, by norm_num, fun E hE ↦ by
    rw [smallCells_cutSquare4Mesh_one_tenth, Finset.mem_singleton] at hE
    subst hE
    exact diam_cell_three_sq_le⟩

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma seven_fifths_lt_sqrt_two : (7 / 5 : ℝ) < Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- The maximum 1D face measure on the small triangular cut cell `3` of `cutSquare4Mesh` is
`√2 / 4`, attained on the diagonal reflecting wall face `12`. -/
@[simp]
theorem maxFaceMeasure_cutSquare4Mesh_three :
    cutSquare4Mesh.maxFaceMeasure 3 = Real.sqrt 2 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [cutSquare4Mesh.maxFaceMeasure_le_iff]
    intro γ hγ
    rw [cutSquare4Mesh_cellFaces_three] at hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl | rfl
    · rw [cutSquare4Mesh_faceMeasure_two]
      linarith [one_lt_sqrt_two]
    · rw [cutSquare4Mesh_faceMeasure_three]
      linarith [one_lt_sqrt_two]
    · rw [cutSquare4Mesh_faceMeasure_twelve]
  · simpa using cutSquare4Mesh.faceMeasure_le_maxFaceMeasure
      (E := 3) (γ := 12) (by simp)

/-- At the cut-cell CFL step `dt = cutCellCFLBound r c 1` (`h = 1`), the cell capacity of the small
cut cell `3` on `cutSquare4Mesh` equals `√2 / 4` for every degree `r` and sound speed `0 < c`. -/
theorem cellCapacity_cutSquare4Mesh_three_at_cutCellCFL (r : ℕ) {c : ℝ} (hc : 0 < c) :
    cellCapacity cutSquare4Mesh r c (cutCellCFLBound r c 1) 3 = Real.sqrt 2 / 4 := by
  have hr : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [cellCapacity_def, cutCellCFLBound_def, standardCFLBound_def,
    cutSquare4Mesh_cellMeasure_three, maxFaceMeasure_cutSquare4Mesh_three]
  field_simp [hc.ne']
  rw [hsq]
  ring

/-- At the cut-cell CFL time step `dt = cutCellCFLBound r c 1` (`h = 1`) and threshold `α = 1 / 10`,
every small cell `E ∈ smallCells cutSquare4Mesh (1 / 10)` has `stabParam ∈ [0, 1]`. -/
theorem stabParam_cutSquare4Mesh_at_cutCellCFL (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ E ∈ smallCells cutSquare4Mesh (1 / 10),
      stabParam cutSquare4Mesh r c (cutCellCFLBound r c 1) E ∈ Set.Icc (0 : ℝ) 1 := by
  intro E hE
  rw [smallCells_cutSquare4Mesh_one_tenth, Finset.mem_singleton] at hE
  subst hE
  refine stabParam_mem_Icc_of_cellCapacity_le_one cutSquare4Mesh r hc
    (cutCellCFLBound_pos r hc zero_lt_one) ?_
  rw [cellCapacity_cutSquare4Mesh_three_at_cutCellCFL r hc]
  linarith [sqrt_two_lt_two]

end CFLAndCutSquareMesh

/-! ### 3. Constant Polynomial State Toolkit and Cut-Cell Counterexamples -/

section Counterexamples

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Acoustic state vector `(p, v₁, v₂)` in `EuclideanSpace ℝ (Fin 3)`. -/
def stateVec (p v₁ v₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p, v₁, v₂]

theorem stateVec_def (p v₁ v₂ : ℝ) :
    stateVec p v₁ v₂ = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p, v₁, v₂] := by rfl

@[simp, grind =]
theorem stateVec_apply_zero (p v₁ v₂ : ℝ) : stateVec p v₁ v₂ 0 = p := by rfl

@[simp, grind =]
theorem stateVec_apply_one (p v₁ v₂ : ℝ) : stateVec p v₁ v₂ 1 = v₁ := by rfl

@[simp, grind =]
theorem stateVec_apply_two (p v₁ v₂ : ℝ) : stateVec p v₁ v₂ 2 = v₂ := by rfl

@[simp]
theorem stateVec_zero : stateVec 0 0 0 = 0 := by
  ext a; fin_cases a <;> rfl

/-- Constant polynomial vector in `PolyVec r` taking the value `v : ℝ³` at every spatial point. -/
def constPolyVec {r : ℕ} (v : EuclideanSpace ℝ (Fin 3)) : PolyVec r :=
  fun a ↦ ⟨MvPolynomial.C (v a),
    HybridHighOrder.mem_polySpace_iff.2
      ((MvPolynomial.totalDegree_C (v a)).le.trans (Nat.zero_le r))⟩

theorem constPolyVec_def {r : ℕ} (v : EuclideanSpace ℝ (Fin 3)) :
    constPolyVec (r := r) v =
      fun a ↦ ⟨MvPolynomial.C (v a),
        HybridHighOrder.mem_polySpace_iff.2
          ((MvPolynomial.totalDegree_C (v a)).le.trans (Nat.zero_le r))⟩ := by rfl

@[simp, grind =]
theorem evalPolyVec_constPolyVec {r : ℕ} (v : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    evalPolyVec (constPolyVec (r := r) v) x = v := by
  ext a
  simp [constPolyVec_def,
    PaperLib.Analysis.PDE.CaffarelliSilvestre.evalEuclidean_def]

@[simp]
theorem constPolyVec_zero (r : ℕ) : constPolyVec (r := r) 0 = 0 := by
  apply eq_of_evalPolyVec_eqOn_open isOpen_univ ⟨0, trivial⟩
  intro x _
  simp

@[simp]
theorem polyPartial_constPolyVec {r : ℕ} (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polyPartial (constPolyVec (r := r) v) k x = 0 := by
  have heq : evalPolyVec (constPolyVec (r := r) v) = fun _ ↦ v := by
    funext y; simp
  simp [polyPartial_def, heq]

@[simp]
theorem fluxDotGrad_constPolyVec_right {r : ℕ} (c : ℝ) (u : PolyVec r)
    (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c u (constPolyVec v) x = 0 := by
  simp [fluxDotGrad_def]

@[simp]
theorem divFlux_constPolyVec {r : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    divFlux c (constPolyVec (r := r) v) x = 0 := by
  simp [divFlux_eq_sum_physFlux_polyPartial]

theorem mirrorPolyVec_constPolyVec {r : ℕ} (n : EuclideanSpace ℝ (Fin 2)) (offset : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mirrorPolyVec n offset (constPolyVec (r := r) v) = constPolyVec (mirrorState n v) := by
  apply eq_of_evalPolyVec_eqOn_open isOpen_univ ⟨0, trivial⟩
  intro x _
  rw [evalPolyVec_mirrorPolyVec]
  ext a; fin_cases a <;> simp

theorem surfaceForm_constPolyVec (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (γ : M.Face)
    (uμ uν w : EuclideanSpace ℝ (Fin 3)) :
    surfaceForm M c γ (constPolyVec (r := r) uμ) (constPolyVec (r := r) uν)
      (constPolyVec (r := r) w) =
    M.faceMeasure γ *
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) uμ + dirFlux c (M.faceNormal γ) uν), w⟫ := by
  simp [surfaceForm_def, M.faceMeasure_def, smul_eq_mul]

private lemma inner_avg_dirFlux_mirrorState_purePressure (c : ℝ)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (u : EuclideanSpace ℝ (Fin 3)) (p : ℝ) :
    ⟪(1 / 2 : ℝ) • (dirFlux c n u + dirFlux c n (mirrorState n u)), stateVec p 0 0⟫ = 0 := by
  have hnorm2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  rw [real_inner_smul_left, inner_add_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    dirFlux_apply, Fin.isValue, ite_true, mirrorState_apply_one, mirrorState_apply_two,
    stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two, zero_mul, add_zero]
  linear_combination -(p * c * (u 1 * n 0 + u 2 * n 1)) * hnorm2

/-- Cellwise decomposition of $a_h$ with the outer minus sign distributed across both volume and
surface sums. -/
def negatedFaceSurfaceDecomp (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (u w : DGFunction M r) : ℝ :=
  - ∑ E : M.Cell,
    ((∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
     + (∑ γ ∈ M.intCellFaces E,
         surfaceForm M c γ (u (M.leftCell γ)) (u (M.rightCell γ)) (w E))
     + ∑ γ ∈ M.extCellFaces E,
         surfaceForm M c γ (u E)
           (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (u E)) (w E))

theorem negatedFaceSurfaceDecomp_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (u w : DGFunction M r) :
    negatedFaceSurfaceDecomp M c u w =
      - ∑ E : M.Cell,
        ((∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
         + (∑ γ ∈ M.intCellFaces E,
             surfaceForm M c γ (u (M.leftCell γ)) (u (M.rightCell γ)) (w E))
         + ∑ γ ∈ M.extCellFaces E,
             surfaceForm M c γ (u E)
               (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (u E)) (w E)) := by rfl

/-- Cellwise decomposition of $a_h$ with positive outer sign on the surface sums, using
face-oriented `surfaceForm` $b_\gamma$ rather than cell-outward `cellSurfaceForm` $b_\gamma^E$. -/
def faceOrientedSurfaceDecomp (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (u w : DGFunction M r) : ℝ :=
  - (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
    + (∑ E : M.Cell, ∑ γ ∈ M.intCellFaces E,
        surfaceForm M c γ (u (M.leftCell γ)) (u (M.rightCell γ)) (w E))
    + ∑ E : M.Cell, ∑ γ ∈ M.extCellFaces E,
        surfaceForm M c γ (u E)
          (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (u E)) (w E)

theorem faceOrientedSurfaceDecomp_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (u w : DGFunction M r) :
    faceOrientedSurfaceDecomp M c u w =
      - (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x)
        + (∑ E : M.Cell, ∑ γ ∈ M.intCellFaces E,
            surfaceForm M c γ (u (M.leftCell γ)) (u (M.rightCell γ)) (w E))
        + ∑ E : M.Cell, ∑ γ ∈ M.extCellFaces E,
            surfaceForm M c γ (u E)
              (mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (u E)) (w E) := by rfl

/-- Face-oriented central surface propagation form on cell `E` obtained by replacing cell-outward
`cellSurfaceForm` $b_{\gamma_k}^E$ with face-oriented `surfaceForm` $b_{\gamma_k}$. -/
def faceOrientedCentralSurfPropForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) : ℝ :=
  let K : ℝ := M.faceCount E
  (1 / (K - 1)) * surfaceForm M c (M.faceAt E j) uμ uν w
    - ((K - 2) / (K * (K - 1))) * surfaceForm M c (M.faceAt E i) uμ uν w
    + (1 / (K * (K - 1))) *
        ∑ k ∈ (Finset.univ.erase i).erase j,
          surfaceForm M c (M.faceAt E k) uμ uν w

theorem faceOrientedCentralSurfPropForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    faceOrientedCentralSurfPropForm M c E i j uμ uν w =
      let K : ℝ := M.faceCount E
      (1 / (K - 1)) * surfaceForm M c (M.faceAt E j) uμ uν w
        - ((K - 2) / (K * (K - 1))) * surfaceForm M c (M.faceAt E i) uμ uν w
        + (1 / (K * (K - 1))) *
            ∑ k ∈ (Finset.univ.erase i).erase j,
              surfaceForm M c (M.faceAt E k) uμ uν w := by rfl

private lemma surfaceForm_zero_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (γ : M.Face)
    (uμ uν : PolyVec r) :
    surfaceForm M c γ uμ uν (0 : PolyVec r) = 0 := by
  simp [surfaceForm_def]

private lemma sum_cutSquare4Mesh_intFaces (f : cutSquare4Mesh.Face → ℝ) :
    ∑ γ ∈ cutSquare4Mesh.intFaces, f γ = f 0 + f 1 + f 2 + f 3 := by
  rw [cutSquare4Mesh_intFaces]
  change ∑ γ ∈ ({0, 1, 2, 3} : Finset (Fin 13)), f γ = f 0 + f 1 + f 2 + f 3
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

private def singleCellDG (E₀ : cutSquare4Mesh.Cell) (v : EuclideanSpace ℝ (Fin 3)) :
    DGFunction cutSquare4Mesh 0 :=
  fun E ↦ if E = E₀ then constPolyVec v else 0

@[simp]
private lemma singleCellDG_self (E₀ : cutSquare4Mesh.Cell) (v : EuclideanSpace ℝ (Fin 3)) :
    singleCellDG E₀ v E₀ = constPolyVec v := by
  simp [singleCellDG]

private lemma singleCellDG_of_ne {E E₀ : cutSquare4Mesh.Cell} (h : E ≠ E₀)
    (v : EuclideanSpace ℝ (Fin 3)) :
    singleCellDG E₀ v E = 0 := by
  simp [singleCellDG, h]

private lemma singleCellDG_purePressure_cell (E₀ E : cutSquare4Mesh.Cell) :
    ∃ p : ℝ, singleCellDG E₀ (stateVec 1 0 0) E = constPolyVec (stateVec p 0 0) := by
  by_cases hE : E = E₀
  · subst hE; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [singleCellDG_of_ne hE]⟩

private lemma singleCellDG_const (E₀ E : cutSquare4Mesh.Cell) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ u₀ : EuclideanSpace ℝ (Fin 3), singleCellDG E₀ v E = constPolyVec u₀ := by
  by_cases hE : E = E₀
  · subst hE; exact ⟨v, by simp⟩
  · exact ⟨0, by simp [singleCellDG_of_ne hE]⟩

private lemma cutSquare4Mesh_intCellFaces_zero :
    cutSquare4Mesh.intCellFaces 0 = {0, 1} := by
  ext γ; rw [CutCellMesh.mem_intCellFaces]
  fin_cases γ <;> decide

private lemma cutSquare4Mesh_intCellFaces_one :
    cutSquare4Mesh.intCellFaces 1 = {0, 2} := by
  ext γ; rw [CutCellMesh.mem_intCellFaces]
  fin_cases γ <;> decide

private lemma cutSquare4Mesh_intCellFaces_three :
    cutSquare4Mesh.intCellFaces 3 = {2, 3} := by
  ext γ; rw [CutCellMesh.mem_intCellFaces]
  fin_cases γ <;> decide

private lemma dirFlux_eq_stateVec (c : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (p v₁ v₂ : ℝ) :
    dirFlux c n (stateVec p v₁ v₂) =
      stateVec (c * (n 0 * v₁ + n 1 * v₂)) (c * n 0 * p) (c * n 1 * p) := by
  ext a; fin_cases a <;> simp

private lemma inner_stateVec (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪stateVec a₁ b₁ c₁, stateVec a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two]
  ring

private lemma intFace_central_const_eq (γ : cutSquare4Mesh.Face)
    (u w : DGFunction cutSquare4Mesh 0) (uL uR wL wR : EuclideanSpace ℝ (Fin 3))
    (huL : u (cutSquare4Mesh.leftCell γ) = constPolyVec uL)
    (huR : u (cutSquare4Mesh.rightCell γ) = constPolyVec uR)
    (hwL : w (cutSquare4Mesh.leftCell γ) = constPolyVec wL)
    (hwR : w (cutSquare4Mesh.rightCell γ) = constPolyVec wR) :
    (∫ y in cutSquare4Mesh.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux 1 (cutSquare4Mesh.faceNormal γ) (leftTrace cutSquare4Mesh u γ y) +
          dirFlux 1 (cutSquare4Mesh.faceNormal γ) (rightTrace cutSquare4Mesh u γ y)),
        faceJump cutSquare4Mesh w γ y⟫ ∂μHE[1]) =
    cutSquare4Mesh.faceMeasure γ *
      ⟪(1 / 2 : ℝ) • (dirFlux 1 (cutSquare4Mesh.faceNormal γ) uL +
          dirFlux 1 (cutSquare4Mesh.faceNormal γ) uR), wL - wR⟫ := by
  have hpt : ∀ y,
      ⟪(1 / 2 : ℝ) • (dirFlux 1 (cutSquare4Mesh.faceNormal γ) (leftTrace cutSquare4Mesh u γ y) +
          dirFlux 1 (cutSquare4Mesh.faceNormal γ) (rightTrace cutSquare4Mesh u γ y)),
        faceJump cutSquare4Mesh w γ y⟫ =
      ⟪(1 / 2 : ℝ) • (dirFlux 1 (cutSquare4Mesh.faceNormal γ) uL +
          dirFlux 1 (cutSquare4Mesh.faceNormal γ) uR), wL - wR⟫ := fun y ↦ by
    rw [faceJump_def, leftTrace_def, rightTrace_def, leftTrace_def, rightTrace_def,
      huL, huR, hwL, hwR, evalPolyVec_constPolyVec, evalPolyVec_constPolyVec,
      evalPolyVec_constPolyVec, evalPolyVec_constPolyVec]
  simp_rw [hpt, setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, smul_eq_mul]

private lemma baseBilinearForm_singleCellDG_purePressure (E₀ : cutSquare4Mesh.Cell)
    (v : EuclideanSpace ℝ (Fin 3)) :
    baseBilinearForm cutSquare4Mesh 1 (singleCellDG E₀ v) (singleCellDG E₀ (stateVec 1 0 0)) =
      ∑ γ ∈ cutSquare4Mesh.intFaces,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux 1 (cutSquare4Mesh.faceNormal γ)
                (leftTrace cutSquare4Mesh (singleCellDG E₀ v) γ y) +
              dirFlux 1 (cutSquare4Mesh.faceNormal γ)
                (rightTrace cutSquare4Mesh (singleCellDG E₀ v) γ y)),
            faceJump cutSquare4Mesh (singleCellDG E₀ (stateVec 1 0 0)) γ y⟫ ∂μHE[1] := by
  have hvol (E : cutSquare4Mesh.Cell) :
      ∫ x in cutSquare4Mesh.cell E,
        fluxDotGrad 1 (singleCellDG E₀ v E) (singleCellDG E₀ (stateVec 1 0 0) E) x = 0 := by
    obtain ⟨p, hp⟩ := singleCellDG_purePressure_cell E₀ E
    simp [hp]
  have hext : ∑ γ ∈ cutSquare4Mesh.extFaces,
      ∫ y in cutSquare4Mesh.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux 1 (cutSquare4Mesh.faceNormal γ)
              (evalPolyVec (singleCellDG E₀ v (cutSquare4Mesh.extCell γ)) y) +
            dirFlux 1 (cutSquare4Mesh.faceNormal γ)
              (mirrorState (cutSquare4Mesh.faceNormal γ)
                (evalPolyVec (singleCellDG E₀ v (cutSquare4Mesh.extCell γ)) y))),
          evalPolyVec (singleCellDG E₀ (stateVec 1 0 0) (cutSquare4Mesh.extCell γ)) y⟫ ∂μHE[1] =
        0 := by
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    obtain ⟨p, hp⟩ := singleCellDG_purePressure_cell E₀ (cutSquare4Mesh.extCell γ)
    simp_rw [hp, evalPolyVec_constPolyVec,
      inner_avg_dirFlux_mirrorState_purePressure 1 (cutSquare4Mesh.faceNormal_norm γ)]
    simp
  rw [baseBilinearForm_def]
  simp_rw [hvol]
  rw [Finset.sum_const_zero, neg_zero, zero_add, hext, add_zero]

private lemma faceOrientedSurfaceDecomp_singleCellDG_purePressure (E₀ : cutSquare4Mesh.Cell)
    (v : EuclideanSpace ℝ (Fin 3)) :
    faceOrientedSurfaceDecomp cutSquare4Mesh 1 (singleCellDG E₀ v)
        (singleCellDG E₀ (stateVec 1 0 0)) =
      ∑ γ ∈ cutSquare4Mesh.intCellFaces E₀,
        surfaceForm cutSquare4Mesh 1 γ
          (singleCellDG E₀ v (cutSquare4Mesh.leftCell γ))
          (singleCellDG E₀ v (cutSquare4Mesh.rightCell γ))
          (constPolyVec (stateVec 1 0 0)) := by
  have hvol (E : cutSquare4Mesh.Cell) :
      ∫ x in cutSquare4Mesh.cell E,
        fluxDotGrad 1 (singleCellDG E₀ v E) (singleCellDG E₀ (stateVec 1 0 0) E) x = 0 := by
    obtain ⟨p, hp⟩ := singleCellDG_purePressure_cell E₀ E
    simp [hp]
  have hext_surf (E : cutSquare4Mesh.Cell) (γ : cutSquare4Mesh.Face) :
      surfaceForm cutSquare4Mesh 1 γ (singleCellDG E₀ v E)
        (mirrorPolyVec (cutSquare4Mesh.faceNormal γ) (cutSquare4Mesh.faceOffset γ)
          (singleCellDG E₀ v E))
        (singleCellDG E₀ (stateVec 1 0 0) E) = 0 := by
    obtain ⟨p, hp⟩ := singleCellDG_purePressure_cell E₀ E
    obtain ⟨u₀, hu₀⟩ := singleCellDG_const E₀ E v
    rw [hu₀, hp, mirrorPolyVec_constPolyVec, surfaceForm_constPolyVec,
      inner_avg_dirFlux_mirrorState_purePressure 1 (cutSquare4Mesh.faceNormal_norm γ) u₀ p,
      mul_zero]
  rw [faceOrientedSurfaceDecomp_def]
  simp_rw [hvol, hext_surf, Finset.sum_const_zero, neg_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single E₀
    (fun E _ hne ↦ Finset.sum_eq_zero fun γ _ ↦ by
      simp [singleCellDG_of_ne hne, surfaceForm_zero_right])
    (fun hnot ↦ absurd (Finset.mem_univ E₀) hnot)]
  simp

private lemma negatedFaceSurfaceDecomp_singleCellDG_purePressure (E₀ : cutSquare4Mesh.Cell)
    (v : EuclideanSpace ℝ (Fin 3)) :
    negatedFaceSurfaceDecomp cutSquare4Mesh 1 (singleCellDG E₀ v)
        (singleCellDG E₀ (stateVec 1 0 0)) =
      - faceOrientedSurfaceDecomp cutSquare4Mesh 1 (singleCellDG E₀ v)
          (singleCellDG E₀ (stateVec 1 0 0)) := by
  have hvol (E : cutSquare4Mesh.Cell) :
      ∫ x in cutSquare4Mesh.cell E,
        fluxDotGrad 1 (singleCellDG E₀ v E) (singleCellDG E₀ (stateVec 1 0 0) E) x = 0 := by
    obtain ⟨p, hp⟩ := singleCellDG_purePressure_cell E₀ E
    simp [hp]
  rw [negatedFaceSurfaceDecomp_def, faceOrientedSurfaceDecomp_def]
  simp_rw [hvol, zero_add, Finset.sum_const_zero, neg_zero, Finset.sum_add_distrib]
  ring

/-- Counterexample on `cutSquare4Mesh` (`c = 1`, `r = 0`): distributing the outer minus sign across
the cellwise surface sums yields `-1 / 2`, whereas `baseBilinearForm` evaluates to `1 / 2`. -/
theorem exists_counterexample_negatedFaceSurfaceDecomp :
    ∃ u w : DGFunction cutSquare4Mesh 0,
      negatedFaceSurfaceDecomp cutSquare4Mesh 1 u w ≠ baseBilinearForm cutSquare4Mesh 1 u w := by
  let u := singleCellDG 0 (stateVec 0 1 0)
  let w := singleCellDG 0 (stateVec 1 0 0)
  have hu0 : u 0 = constPolyVec (stateVec 0 1 0) := by simp [u]
  have hu1 : u 1 = constPolyVec 0 := by
    simp [u, singleCellDG_of_ne (by decide : (1 : cutSquare4Mesh.Cell) ≠ 0)]
  have hu2 : u 2 = constPolyVec 0 := by
    simp [u, singleCellDG_of_ne (by decide : (2 : cutSquare4Mesh.Cell) ≠ 0)]
  have hu3 : u 3 = constPolyVec 0 := by
    simp [u, singleCellDG_of_ne (by decide : (3 : cutSquare4Mesh.Cell) ≠ 0)]
  have hw0 : w 0 = constPolyVec (stateVec 1 0 0) := by simp [w]
  have hw1 : w 1 = constPolyVec 0 := by
    simp [w, singleCellDG_of_ne (by decide : (1 : cutSquare4Mesh.Cell) ≠ 0)]
  have hw2 : w 2 = constPolyVec 0 := by
    simp [w, singleCellDG_of_ne (by decide : (2 : cutSquare4Mesh.Cell) ≠ 0)]
  have hw3 : w 3 = constPolyVec 0 := by
    simp [w, singleCellDG_of_ne (by decide : (3 : cutSquare4Mesh.Cell) ≠ 0)]
  have hneg : negatedFaceSurfaceDecomp cutSquare4Mesh 1 u w = -1 / 2 := by
    rw [negatedFaceSurfaceDecomp_singleCellDG_purePressure,
      faceOrientedSurfaceDecomp_singleCellDG_purePressure, cutSquare4Mesh_intCellFaces_zero,
      Finset.sum_pair (by decide)]
    have h0 : surfaceForm cutSquare4Mesh 1 0 (u (cutSquare4Mesh.leftCell 0))
        (u (cutSquare4Mesh.rightCell 0)) (constPolyVec (stateVec 1 0 0)) = 1 / 2 := by
      rw [cutSquare4Mesh_leftCell_zero, cutSquare4Mesh_rightCell_zero, hu0, hu1,
        surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_zero, cutSquare4Mesh_faceNormal_zero,
        map_zero, add_zero, dirFlux_eq_stateVec, gridPt_apply_zero, gridPt_apply_one,
        real_inner_smul_left, inner_stateVec]
      norm_num
    have h1 : surfaceForm cutSquare4Mesh 1 1 (u (cutSquare4Mesh.leftCell 1))
        (u (cutSquare4Mesh.rightCell 1)) (constPolyVec (stateVec 1 0 0)) = 0 := by
      rw [cutSquare4Mesh_leftCell_one, cutSquare4Mesh_rightCell_one, hu0, hu2,
        surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_one, cutSquare4Mesh_faceNormal_one,
        map_zero, add_zero, dirFlux_eq_stateVec, gridPt_apply_zero, gridPt_apply_one,
        real_inner_smul_left, inner_stateVec]
      norm_num
    rw [h0, h1]
    norm_num
  have hbase : baseBilinearForm cutSquare4Mesh 1 u w = 1 / 2 := by
    rw [baseBilinearForm_singleCellDG_purePressure, sum_cutSquare4Mesh_intFaces,
      intFace_central_const_eq 0 u w _ _ _ _ hu0 hu1 hw0 hw1,
      intFace_central_const_eq 1 u w _ _ _ _ hu0 hu2 hw0 hw2,
      intFace_central_const_eq 2 u w _ _ _ _ hu1 hu3 hw1 hw3,
      intFace_central_const_eq 3 u w _ _ _ _ hu2 hu3 hw2 hw3]
    simp only [cutSquare4Mesh_faceMeasure_zero, cutSquare4Mesh_faceNormal_zero,
      cutSquare4Mesh_faceNormal_one, map_zero, add_zero, sub_zero, sub_self,
      inner_zero_right, mul_zero, dirFlux_eq_stateVec,
      gridPt_apply_zero, gridPt_apply_one, real_inner_smul_left, inner_stateVec]
    norm_num
  exact ⟨u, w, by linarith⟩

/-- Counterexample on `cutSquare4Mesh` (`c = 1`, `r = 0`): replacing cell-outward `cellSurfaceForm`
$b_\gamma^E$ with face-oriented `surfaceForm` $b_\gamma$ in the cellwise decomposition of $a_h$
yields `1 / 2` on a state supported on cell `1`, whereas `baseBilinearForm` evaluates to `-1 / 2`.
-/
theorem exists_counterexample_faceOriented_surfaceDecomp :
    ∃ u w : DGFunction cutSquare4Mesh 0,
      faceOrientedSurfaceDecomp cutSquare4Mesh 1 u w ≠ baseBilinearForm cutSquare4Mesh 1 u w := by
  let u := singleCellDG 1 (stateVec 0 1 0)
  let w := singleCellDG 1 (stateVec 1 0 0)
  have hu0 : u 0 = constPolyVec 0 := by
    simp [u, singleCellDG_of_ne (by decide : (0 : cutSquare4Mesh.Cell) ≠ 1)]
  have hu1 : u 1 = constPolyVec (stateVec 0 1 0) := by simp [u]
  have hu2 : u 2 = constPolyVec 0 := by
    simp [u, singleCellDG_of_ne (by decide : (2 : cutSquare4Mesh.Cell) ≠ 1)]
  have hu3 : u 3 = constPolyVec 0 := by
    simp [u, singleCellDG_of_ne (by decide : (3 : cutSquare4Mesh.Cell) ≠ 1)]
  have hw0 : w 0 = constPolyVec 0 := by
    simp [w, singleCellDG_of_ne (by decide : (0 : cutSquare4Mesh.Cell) ≠ 1)]
  have hw1 : w 1 = constPolyVec (stateVec 1 0 0) := by simp [w]
  have hw2 : w 2 = constPolyVec 0 := by
    simp [w, singleCellDG_of_ne (by decide : (2 : cutSquare4Mesh.Cell) ≠ 1)]
  have hw3 : w 3 = constPolyVec 0 := by
    simp [w, singleCellDG_of_ne (by decide : (3 : cutSquare4Mesh.Cell) ≠ 1)]
  have hface : faceOrientedSurfaceDecomp cutSquare4Mesh 1 u w = 1 / 2 := by
    rw [faceOrientedSurfaceDecomp_singleCellDG_purePressure, cutSquare4Mesh_intCellFaces_one,
      Finset.sum_pair (by decide)]
    have h0 : surfaceForm cutSquare4Mesh 1 0 (u (cutSquare4Mesh.leftCell 0))
        (u (cutSquare4Mesh.rightCell 0)) (constPolyVec (stateVec 1 0 0)) = 1 / 2 := by
      rw [cutSquare4Mesh_leftCell_zero, cutSquare4Mesh_rightCell_zero, hu0, hu1,
        surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_zero, cutSquare4Mesh_faceNormal_zero,
        map_zero, zero_add, dirFlux_eq_stateVec, gridPt_apply_zero, gridPt_apply_one,
        real_inner_smul_left, inner_stateVec]
      norm_num
    have h2 : surfaceForm cutSquare4Mesh 1 2 (u (cutSquare4Mesh.leftCell 2))
        (u (cutSquare4Mesh.rightCell 2)) (constPolyVec (stateVec 1 0 0)) = 0 := by
      rw [cutSquare4Mesh_leftCell_two, cutSquare4Mesh_rightCell_two, hu1, hu3,
        surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_two, cutSquare4Mesh_faceNormal_two,
        map_zero, add_zero, dirFlux_eq_stateVec, gridPt_apply_zero, gridPt_apply_one,
        real_inner_smul_left, inner_stateVec]
      norm_num
    rw [h0, h2]
    norm_num
  have hbase : baseBilinearForm cutSquare4Mesh 1 u w = -1 / 2 := by
    rw [baseBilinearForm_singleCellDG_purePressure, sum_cutSquare4Mesh_intFaces,
      intFace_central_const_eq 0 u w _ _ _ _ hu0 hu1 hw0 hw1,
      intFace_central_const_eq 1 u w _ _ _ _ hu0 hu2 hw0 hw2,
      intFace_central_const_eq 2 u w _ _ _ _ hu1 hu3 hw1 hw3,
      intFace_central_const_eq 3 u w _ _ _ _ hu2 hu3 hw2 hw3]
    simp only [cutSquare4Mesh_faceMeasure_zero, cutSquare4Mesh_faceNormal_zero,
      cutSquare4Mesh_faceNormal_two, map_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self,
      inner_zero_right, mul_zero, inner_neg_right, dirFlux_eq_stateVec,
      gridPt_apply_zero, gridPt_apply_one, real_inner_smul_left, inner_stateVec]
    norm_num
  exact ⟨u, w, by linarith⟩

/-- Counterexample on the small cut cell `3 ∈ smallCells cutSquare4Mesh (1 / 10)` (`c = 1`,
`r = 0`): using face-oriented `surfaceForm` $b_{\gamma_k}$ instead of cell-outward
`cellSurfaceForm` $b_{\gamma_k}^E$ breaks the pairwise surface-volume propagation balance
`p_{ij}^E + p_{ji}^E = p_V^E + p_V^{E,*}`. -/
theorem exists_counterexample_faceOriented_centralPropBalance :
    ∃ i j : Fin (cutSquare4Mesh.faceCount 3), i ≠ j ∧
      ∃ u w : PolyVec 0,
        faceOrientedCentralSurfPropForm cutSquare4Mesh 1 3 i j u u w +
          faceOrientedCentralSurfPropForm cutSquare4Mesh 1 3 j i u u w ≠
        centralVolPropForm cutSquare4Mesh 1 3 u u w +
          centralVolAdjPropForm cutSquare4Mesh 1 3 u u w := by
  let i : Fin (cutSquare4Mesh.faceCount 3) := ⟨0, by rw [cutSquare4Mesh_faceCount_three]; omega⟩
  let j : Fin (cutSquare4Mesh.faceCount 3) := ⟨1, by rw [cutSquare4Mesh_faceCount_three]; omega⟩
  have hij : i ≠ j := by intro h; exact absurd (congrArg Fin.val h) (by decide)
  let u : PolyVec 0 := constPolyVec (stateVec 0 1 0)
  let w : PolyVec 0 := constPolyVec (stateVec 1 0 0)
  refine ⟨i, j, hij, u, w, ?_⟩
  have hrhs : centralVolPropForm cutSquare4Mesh 1 3 u u w +
      centralVolAdjPropForm cutSquare4Mesh 1 3 u u w = 0 := by
    simp [centralVolPropForm_def, centralVolAdjPropForm_def, u, w]
  let b : Fin (cutSquare4Mesh.faceCount 3) → ℝ :=
    fun k ↦ surfaceForm cutSquare4Mesh 1 (cutSquare4Mesh.faceAt 3 k) u u w
  have hdecomp : ∑ k : Fin (cutSquare4Mesh.faceCount 3), b k =
      b i + b j + ∑ k ∈ (Finset.univ.erase i).erase j, b k := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin (cutSquare4Mesh.faceCount 3))).erase i :=
      Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    have h1 := Finset.add_sum_erase
      (Finset.univ : Finset (Fin (cutSquare4Mesh.faceCount 3))) b (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase
      ((Finset.univ : Finset (Fin (cutSquare4Mesh.faceCount 3))).erase i) b hj_mem
    linarith
  have hlhs_sum : faceOrientedCentralSurfPropForm cutSquare4Mesh 1 3 i j u u w +
      faceOrientedCentralSurfPropForm cutSquare4Mesh 1 3 j i u u w =
      (1 / 3 : ℝ) * ∑ k : Fin (cutSquare4Mesh.faceCount 3), b k := by
    simp only [faceOrientedCentralSurfPropForm_def, cutSquare4Mesh_faceCount_three, Nat.cast_ofNat]
    change (1 / ((3 : ℝ) - 1)) * b j - (((3 : ℝ) - 2) / ((3 : ℝ) * ((3 : ℝ) - 1))) * b i +
        (1 / ((3 : ℝ) * ((3 : ℝ) - 1))) * (∑ k ∈ (Finset.univ.erase i).erase j, b k) +
        ((1 / ((3 : ℝ) - 1)) * b i - (((3 : ℝ) - 2) / ((3 : ℝ) * ((3 : ℝ) - 1))) * b j +
        (1 / ((3 : ℝ) * ((3 : ℝ) - 1))) * (∑ k ∈ (Finset.univ.erase j).erase i, b k)) =
        (1 / 3 : ℝ) * ∑ k : Fin (cutSquare4Mesh.faceCount 3), b k
    rw [Finset.erase_right_comm (a := j) (b := i), hdecomp]
    ring
  have hb_sum : ∑ k : Fin (cutSquare4Mesh.faceCount 3), b k = 1 / 2 := by
    dsimp [b]
    rw [cutSquare4Mesh.sum_faceAt 3 (fun γ ↦ surfaceForm cutSquare4Mesh 1 γ u u w),
      cutSquare4Mesh_cellFaces_three]
    change ∑ γ ∈ ({2, 3, 12} : Finset (Fin 13)), surfaceForm cutSquare4Mesh 1 γ u u w = 1 / 2
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hb2 : surfaceForm cutSquare4Mesh 1 2 u u w = 0 := by
      dsimp [u, w]
      rw [surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_two, cutSquare4Mesh_faceNormal_two,
        dirFlux_eq_stateVec, gridPt_apply_zero, gridPt_apply_one, real_inner_smul_left,
        inner_add_left, inner_stateVec]
      norm_num
    have hb3 : surfaceForm cutSquare4Mesh 1 3 u u w = 1 / 4 := by
      dsimp [u, w]
      rw [surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_three,
        cutSquare4Mesh_faceNormal_three, dirFlux_eq_stateVec, gridPt_apply_zero,
        gridPt_apply_one, real_inner_smul_left, inner_add_left, inner_stateVec]
      norm_num
    have hb12 : surfaceForm cutSquare4Mesh 1 12 u u w = 1 / 4 := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      dsimp [u, w]
      rw [surfaceForm_constPolyVec, cutSquare4Mesh_faceMeasure_twelve,
        cutSquare4Mesh_faceNormal_twelve.1, dirFlux_eq_stateVec, real_inner_smul_left,
        inner_add_left, inner_stateVec]
      dsimp
      field_simp [hs2]
      ring
    rw [hb2, hb3, hb12]
    norm_num
  rw [hlhs_sum, hb_sum, hrhs]
  norm_num

private def coupledDiffusiveMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i ≠ 2 ∧ j ≠ 2 then 1 else 0

private lemma posSemidef_coupledDiffusiveMat : coupledDiffusiveMat.PosSemidef := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledDiffusiveMat], fun x ↦ ?_⟩
  have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * coupledDiffusiveMat i j * xj) =
      ∑ i : Fin 3, ∑ j : Fin 3, x i * coupledDiffusiveMat i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rfl
  rw [h1]
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, x i * coupledDiffusiveMat i j * x j) =
      (x 0 + x 1) ^ 2 := by
    simp [Fin.sum_univ_three, coupledDiffusiveMat]
    ring
  rw [h2]
  exact sq_nonneg _

/-- Constant symmetric positive-semidefinite diffusive operator coupling pressure and first
velocity component via `S_n^M = [[1, 1, 0], [1, 1, 0], [0, 0, 0]]`. -/
def coupledDiffusiveOp : DiffusiveOp where
  mat _ := coupledDiffusiveMat
  posSemidef _ _ := posSemidef_coupledDiffusiveMat

private lemma coupledDiffusiveOp_eval (n : EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    coupledDiffusiveOp.eval n u v =
      stateVec ((u 0 - v 0) + (u 1 - v 1)) ((u 0 - v 0) + (u 1 - v 1)) 0 := by
  ext a
  fin_cases a <;>
    simp [DiffusiveOp.eval_def, coupledDiffusiveOp, coupledDiffusiveMat, stateVec_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma cutSquare4Mesh_faceMeasure_five : cutSquare4Mesh.faceMeasure 5 = 1 := by
  have hf5 : cutSquare4Mesh.face 5 = segment ℝ (gridPt 0 0) (gridPt 0 1) := rfl
  rw [CutCellMesh.faceMeasure_def, hf5, Measure.real,
    MeasureTheory.Measure.euclideanHausdorffMeasure_one,
    MeasureTheory.hausdorffMeasure_segment, ← dist_edist, dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Counterexample on `cutSquare4Mesh` (`c = 1`, `α = 1 / 10`, `r = 0`,
`dt = cutCellCFLBound 0 1 1`, where both `DoDMeshHypotheses` and `stabParam ∈ [0, 1]` hold):
a symmetric positive-semidefinite `DiffusiveOp` that violates `IsBoundaryDissipative` can make
`s_h(w_h, w_h) + J_h^s(w_h, w_h) < 0`. -/
theorem exists_counterexample_lemma2_nonBoundaryDissipative :
    ∃ S : DiffusiveOp, ¬ IsBoundaryDissipative S ∧
      ∃ w : DGFunction cutSquare4Mesh 0,
        baseDissipationForm cutSquare4Mesh S w w +
          dodDissStab cutSquare4Mesh 1 (cutCellCFLBound 0 1 1) (1 / 10) S w w < 0 := by
  let S := coupledDiffusiveOp
  let dt := cutCellCFLBound 0 1 1
  let w := singleCellDG 0 (stateVec (-3) 2 0)
  have hw_ne0 {E : cutSquare4Mesh.Cell} (hE : E ≠ 0) : w E = 0 :=
    singleCellDG_of_ne hE _
  have hnb_ne0 {γ : cutSquare4Mesh.Face} (hγ3 : γ ∈ cutSquare4Mesh.cellFaces 3)
      (hγint : γ ∈ cutSquare4Mesh.intFaces) :
      cutSquare4Mesh.neighborCell 3 γ ≠ 0 := by
    rw [cutSquare4Mesh_cellFaces_three] at hγ3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ3
    rcases hγ3 with rfl | rfl | rfl
    · rw [← cutSquare4Mesh_rightCell_two, cutSquare4Mesh.neighborCell_rightCell hγint,
        cutSquare4Mesh_leftCell_two]
      decide
    · rw [← cutSquare4Mesh_rightCell_three, cutSquare4Mesh.neighborCell_rightCell hγint,
        cutSquare4Mesh_leftCell_three]
      decide
    · exfalso; revert hγint; decide
  have hdod : dodDissStab cutSquare4Mesh 1 dt (1 / 10) S w w = 0 := by
    rw [dodDissStab_def, smallCells_cutSquare4Mesh_one_tenth, Finset.sum_singleton,
      dodCellDissTerm_def]
    have hpair : ∑ p ∈ Finset.univ.filter
        (fun p : Fin (cutSquare4Mesh.faceCount 3) × Fin (cutSquare4Mesh.faceCount 3) ↦ p.1 < p.2),
        dodPairDissTerm cutSquare4Mesh S 3 p.1 p.2 w w = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
      have h3_small : (3 : cutSquare4Mesh.Cell) ∈ smallCells cutSquare4Mesh (1 / 10) := by
        rw [smallCells_cutSquare4Mesh_one_tenth]; simp
      have hfirst : unifiedExtOp cutSquare4Mesh 3 p.1 p.2 .first w = 0 := by
        rcases dodMeshHypotheses_cutSquare4Mesh_one_tenth.faceAt_pair_cases h3_small hp_ne with
          ⟨hi, _⟩ | ⟨hi, hj⟩ | ⟨hi, _⟩
        · rw [unifiedExtOp_first_of_int _ _ _ _ hi, extOp_def,
            hw_ne0 (hnb_ne0 (cutSquare4Mesh.faceAt_mem 3 p.1) hi)]
        · rw [unifiedExtOp_first_of_ext _ _ _ _ hi, reflectedExtOp_def, extOp_def,
            hw_ne0 (hnb_ne0 (cutSquare4Mesh.faceAt_mem 3 p.2) hj), map_zero]
        · rw [unifiedExtOp_first_of_int _ _ _ _ hi, extOp_def,
            hw_ne0 (hnb_ne0 (cutSquare4Mesh.faceAt_mem 3 p.1) hi)]
      have hsecond : unifiedExtOp cutSquare4Mesh 3 p.1 p.2 .second w = 0 := by
        rcases dodMeshHypotheses_cutSquare4Mesh_one_tenth.faceAt_pair_cases h3_small hp_ne with
          ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨hi, hj⟩
        · rw [unifiedExtOp_second_of_int _ _ _ _ hj, extOp_def,
            hw_ne0 (hnb_ne0 (cutSquare4Mesh.faceAt_mem 3 p.2) hj)]
        · rw [unifiedExtOp_second_of_int _ _ _ _ hj, extOp_def,
            hw_ne0 (hnb_ne0 (cutSquare4Mesh.faceAt_mem 3 p.2) hj)]
        · rw [unifiedExtOp_second_of_ext _ _ _ _ hj, reflectedExtOp_def, extOp_def,
            hw_ne0 (hnb_ne0 (cutSquare4Mesh.faceAt_mem 3 p.1) hi), map_zero]
      simp [dodPairDissTerm_def, hfirst, hsecond]
    have hint3 : ∑ γ ∈ cutSquare4Mesh.intCellFaces 3,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (leftTrace cutSquare4Mesh w γ y)
              (rightTrace cutSquare4Mesh w γ y),
            faceJump cutSquare4Mesh w γ y⟫ ∂μHE[1] = 0 := by
      rw [cutSquare4Mesh_intCellFaces_three, Finset.sum_pair (by decide)]
      have hj2 : ∀ y, faceJump cutSquare4Mesh w 2 y = 0 := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_two,
          cutSquare4Mesh_rightCell_two, hw_ne0 (by decide), hw_ne0 (by decide), sub_self]
      have hj3 : ∀ y, faceJump cutSquare4Mesh w 3 y = 0 := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_three,
          cutSquare4Mesh_rightCell_three, hw_ne0 (by decide), hw_ne0 (by decide), sub_self]
      simp_rw [hj2, hj3, inner_zero_right]
      simp
    have hext3 : ∑ γ ∈ cutSquare4Mesh.extCellFaces 3,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w 3) y)
              (mirrorState (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w 3) y)),
            evalPolyVec (w 3) y⟫ ∂μHE[1] = 0 := by
      rw [hw_ne0 (by decide : (3 : cutSquare4Mesh.Cell) ≠ 0)]
      simp
    rw [hpair, hint3, hext3]
    ring
  have hbase : baseDissipationForm cutSquare4Mesh S w w = -2 := by
    rw [baseDissipationForm_def, sum_cutSquare4Mesh_intFaces]
    have hint0 : ∫ y in cutSquare4Mesh.face 0,
        ⟪S.eval (cutSquare4Mesh.faceNormal 0) (leftTrace cutSquare4Mesh w 0 y)
            (rightTrace cutSquare4Mesh w 0 y),
          faceJump cutSquare4Mesh w 0 y⟫ ∂μHE[1] = 1 := by
      have hpt : ∀ y,
          ⟪S.eval (cutSquare4Mesh.faceNormal 0) (leftTrace cutSquare4Mesh w 0 y)
              (rightTrace cutSquare4Mesh w 0 y),
            faceJump cutSquare4Mesh w 0 y⟫ = (1 : ℝ) := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_zero,
          cutSquare4Mesh_rightCell_zero, hw_ne0 (by decide : (1 : cutSquare4Mesh.Cell) ≠ 0)]
        dsimp [w, S]
        rw [singleCellDG_self, evalPolyVec_constPolyVec, evalPolyVec_zero, sub_zero,
          coupledDiffusiveOp_eval, inner_stateVec]
        simp
        norm_num
      simp_rw [hpt]
      rw [setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, cutSquare4Mesh_faceMeasure_zero]
      norm_num
    have hint1 : ∫ y in cutSquare4Mesh.face 1,
        ⟪S.eval (cutSquare4Mesh.faceNormal 1) (leftTrace cutSquare4Mesh w 1 y)
            (rightTrace cutSquare4Mesh w 1 y),
          faceJump cutSquare4Mesh w 1 y⟫ ∂μHE[1] = 1 := by
      have hpt : ∀ y,
          ⟪S.eval (cutSquare4Mesh.faceNormal 1) (leftTrace cutSquare4Mesh w 1 y)
              (rightTrace cutSquare4Mesh w 1 y),
            faceJump cutSquare4Mesh w 1 y⟫ = (1 : ℝ) := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_one,
          cutSquare4Mesh_rightCell_one, hw_ne0 (by decide : (2 : cutSquare4Mesh.Cell) ≠ 0)]
        dsimp [w, S]
        rw [singleCellDG_self, evalPolyVec_constPolyVec, evalPolyVec_zero, sub_zero,
          coupledDiffusiveOp_eval, inner_stateVec]
        simp
        norm_num
      simp_rw [hpt]
      rw [setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, cutSquare4Mesh_faceMeasure_one]
      norm_num
    have hint2 : ∫ y in cutSquare4Mesh.face 2,
        ⟪S.eval (cutSquare4Mesh.faceNormal 2) (leftTrace cutSquare4Mesh w 2 y)
            (rightTrace cutSquare4Mesh w 2 y),
          faceJump cutSquare4Mesh w 2 y⟫ ∂μHE[1] = 0 := by
      have hj2 : ∀ y, faceJump cutSquare4Mesh w 2 y = 0 := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_two,
          cutSquare4Mesh_rightCell_two, hw_ne0 (by decide), hw_ne0 (by decide), sub_self]
      simp_rw [hj2, inner_zero_right]
      simp
    have hint3 : ∫ y in cutSquare4Mesh.face 3,
        ⟪S.eval (cutSquare4Mesh.faceNormal 3) (leftTrace cutSquare4Mesh w 3 y)
            (rightTrace cutSquare4Mesh w 3 y),
          faceJump cutSquare4Mesh w 3 y⟫ ∂μHE[1] = 0 := by
      have hj3 : ∀ y, faceJump cutSquare4Mesh w 3 y = 0 := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_three,
          cutSquare4Mesh_rightCell_three, hw_ne0 (by decide), hw_ne0 (by decide), sub_self]
      simp_rw [hj3, inner_zero_right]
      simp
    have hext_split : ∑ γ ∈ cutSquare4Mesh.extFaces,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w (cutSquare4Mesh.extCell γ)) y)
              (mirrorState (cutSquare4Mesh.faceNormal γ)
                (evalPolyVec (w (cutSquare4Mesh.extCell γ)) y)),
            evalPolyVec (w (cutSquare4Mesh.extCell γ)) y⟫ ∂μHE[1] = -4 := by
      have h4_ext : (4 : cutSquare4Mesh.Face) ∈ cutSquare4Mesh.extFaces := by decide
      have h5_ext : (5 : cutSquare4Mesh.Face) ∈ cutSquare4Mesh.extFaces := by decide
      have hext4 : cutSquare4Mesh.extCell 4 = 0 :=
        ((cutSquare4Mesh.extCell_spec h4_ext).2 0 (by decide)).symm
      have hext5 : cutSquare4Mesh.extCell 5 = 0 :=
        ((cutSquare4Mesh.extCell_spec h5_ext).2 0 (by decide)).symm
      have hother : ∀ γ ∈ cutSquare4Mesh.extFaces, γ ≠ 4 → γ ≠ 5 →
          cutSquare4Mesh.extCell γ ≠ 0 := fun γ hγ hne4 hne5 h0 ↦ by
        have hmem := (cutSquare4Mesh.extCell_spec hγ).1
        rw [h0, cutSquare4Mesh_cellFaces_zero] at hmem
        clear h0
        revert γ
        decide
      have hsub : ({4, 5} : Finset cutSquare4Mesh.Face) ⊆ cutSquare4Mesh.extFaces := by decide
      have hsubset_eq := (Finset.sum_subset hsub
        (f := fun γ ↦ ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w (cutSquare4Mesh.extCell γ)) y)
              (mirrorState (cutSquare4Mesh.faceNormal γ)
                (evalPolyVec (w (cutSquare4Mesh.extCell γ)) y)),
            evalPolyVec (w (cutSquare4Mesh.extCell γ)) y⟫ ∂μHE[1])
        (fun γ hγ hnot ↦ by
          have hne4 : γ ≠ 4 := fun h ↦ hnot (by simp [h])
          have hne5 : γ ≠ 5 := fun h ↦ hnot (by simp [h])
          rw [hw_ne0 (hother γ hγ hne4 hne5)]
          simp)).symm
      rw [hsubset_eq, Finset.sum_pair (by decide : (4 : cutSquare4Mesh.Face) ≠ 5), hext4, hext5]
      have hf4 : ∫ y in cutSquare4Mesh.face 4,
          ⟪S.eval (cutSquare4Mesh.faceNormal 4) (evalPolyVec (w 0) y)
              (mirrorState (cutSquare4Mesh.faceNormal 4) (evalPolyVec (w 0) y)),
            evalPolyVec (w 0) y⟫ ∂μHE[1] = 0 := by
        have hpt : ∀ y,
            ⟪S.eval (cutSquare4Mesh.faceNormal 4) (evalPolyVec (w 0) y)
                (mirrorState (cutSquare4Mesh.faceNormal 4) (evalPolyVec (w 0) y)),
              evalPolyVec (w 0) y⟫ = (0 : ℝ) := fun y ↦ by
          have hn4 : cutSquare4Mesh.faceNormal 4 = gridPt 0 (-1) := rfl
          dsimp [w, S]
          rw [hn4, singleCellDG_self, evalPolyVec_constPolyVec, coupledDiffusiveOp_eval,
            inner_stateVec]
          simp
        simp_rw [hpt]
        simp
      have hf5 : ∫ y in cutSquare4Mesh.face 5,
          ⟪S.eval (cutSquare4Mesh.faceNormal 5) (evalPolyVec (w 0) y)
              (mirrorState (cutSquare4Mesh.faceNormal 5) (evalPolyVec (w 0) y)),
            evalPolyVec (w 0) y⟫ ∂μHE[1] = -4 := by
        have hpt : ∀ y,
            ⟪S.eval (cutSquare4Mesh.faceNormal 5) (evalPolyVec (w 0) y)
                (mirrorState (cutSquare4Mesh.faceNormal 5) (evalPolyVec (w 0) y)),
              evalPolyVec (w 0) y⟫ = (-4 : ℝ) := fun y ↦ by
          have hn5 : cutSquare4Mesh.faceNormal 5 = gridPt (-1) 0 := rfl
          dsimp [w, S]
          rw [hn5, singleCellDG_self, evalPolyVec_constPolyVec, coupledDiffusiveOp_eval,
            inner_stateVec]
          simp
          norm_num
        simp_rw [hpt]
        rw [setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, cutSquare4Mesh_faceMeasure_five]
        norm_num
      rw [hf4, hf5]
      norm_num
    rw [hint0, hint1, hint2, hint3, hext_split]
    norm_num
  have hlt : baseDissipationForm cutSquare4Mesh S w w +
      dodDissStab cutSquare4Mesh 1 dt (1 / 10) S w w < 0 := by
    linarith [hbase, hdod]
  have hnotBdry : ¬ IsBoundaryDissipative S := fun hBdry ↦ by
    have hnn := dodTotalDissipation_self_nonneg cutSquare4Mesh 1 dt (1 / 10)
      dodMeshHypotheses_cutSquare4Mesh_one_tenth hBdry
      (stabParam_cutSquare4Mesh_at_cutCellCFL 0 zero_lt_one) w
    linarith
  exact ⟨S, hnotBdry, w, hlt⟩

private lemma exists_faceAt_eq (M : CutCellMesh Ω) (E : M.Cell)
    {γ : M.Face} (hγ : γ ∈ M.cellFaces E) :
    ∃ i : Fin (M.faceCount E), M.faceAt E i = γ := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum := M.sum_faceAt E (fun γ' ↦ if γ' = γ then (1 : ℕ) else 0)
  have hlhs : (∑ i : Fin (M.faceCount E), if M.faceAt E i = γ then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnone i)
  have hrhs : (∑ γ' ∈ M.cellFaces E, if γ' = γ then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single γ
      (fun γ' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun hnot ↦ absurd hγ hnot),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  omega

/-- Counterexample on `cutSquare4Mesh` (`c = 1`, `α = 1 / 10`, `r = 0`, Lax--Friedrichs dissipation,
where both `DoDMeshHypotheses` and `IsBoundaryDissipative` hold): choosing a small positive time
step `0 < dt ≤ cutCellCFLBound 0 1 1` without `0 ≤ stabParam` makes `stabParam < 0` and yields
`s_h(w_h, w_h) + J_h^s(w_h, w_h) < 0`. -/
theorem exists_counterexample_lemma2_negativeStabParam :
    ∃ dt : ℝ, 0 < dt ∧ dt ≤ cutCellCFLBound 0 1 1 ∧
      ∃ w : DGFunction cutSquare4Mesh 0,
        baseDissipationForm cutSquare4Mesh (laxFriedrichsOp 1 zero_le_one) w w +
          dodDissStab cutSquare4Mesh 1 dt (1 / 10) (laxFriedrichsOp 1 zero_le_one) w w < 0 := by
  let S := laxFriedrichsOp 1 zero_le_one
  let dt : ℝ := 1 / 1000
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hdt_le : dt ≤ cutCellCFLBound 0 1 1 := by
    rw [cutCellCFLBound_def, standardCFLBound_def]
    norm_num [dt]
  let w : DGFunction cutSquare4Mesh 0 :=
    fun E ↦ if E = 0 ∨ E = 1 then constPolyVec (stateVec 1 0 0) else 0
  have hw0 : w 0 = constPolyVec (stateVec 1 0 0) := by simp [w]
  have hw1 : w 1 = constPolyVec (stateVec 1 0 0) := by simp [w]
  have hw2 : w 2 = 0 := by
    have h : ¬ ((2 : cutSquare4Mesh.Cell) = 0 ∨ (2 : cutSquare4Mesh.Cell) = 1) := by decide
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h
  have hw3 : w 3 = 0 := by
    have h : ¬ ((3 : cutSquare4Mesh.Cell) = 0 ∨ (3 : cutSquare4Mesh.Cell) = 1) := by decide
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h
  have hw_pure (E : cutSquare4Mesh.Cell) : ∃ p : ℝ, w E = constPolyVec (stateVec p 0 0) := by
    by_cases hE : E = 0 ∨ E = 1
    · exact ⟨1, ite_eq_left_iff.mpr fun hc ↦ absurd hE hc⟩
    · refine ⟨0, (ite_eq_right_iff.mpr fun hc ↦ absurd hc hE).trans ?_⟩
      simp
  have hmirror_w (E : cutSquare4Mesh.Cell) (n : EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 2)) :
      mirrorState n (evalPolyVec (w E) y) = evalPolyVec (w E) y := by
    obtain ⟨p, hp⟩ := hw_pure E
    rw [hp, evalPolyVec_constPolyVec]
    exact mirrorState_eq_self_of_vel_dot_zero (by simp)
  have hint2 : ∫ y in cutSquare4Mesh.face 2,
      ⟪S.eval (cutSquare4Mesh.faceNormal 2) (leftTrace cutSquare4Mesh w 2 y)
          (rightTrace cutSquare4Mesh w 2 y),
        faceJump cutSquare4Mesh w 2 y⟫ ∂μHE[1] = 1 / 8 := by
    have hpt : ∀ y,
        ⟪S.eval (cutSquare4Mesh.faceNormal 2) (leftTrace cutSquare4Mesh w 2 y)
            (rightTrace cutSquare4Mesh w 2 y),
          faceJump cutSquare4Mesh w 2 y⟫ = (1 / 2 : ℝ) := fun y ↦ by
      rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_two,
        cutSquare4Mesh_rightCell_two, hw1, hw3, evalPolyVec_constPolyVec, evalPolyVec_zero,
        sub_zero]
      dsimp [S]
      rw [laxFriedrichsOp_eval, sub_zero, real_inner_smul_left, inner_stateVec]
      norm_num
    simp_rw [hpt]
    rw [setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, cutSquare4Mesh_faceMeasure_two]
    norm_num
  have hint3 : ∫ y in cutSquare4Mesh.face 3,
      ⟪S.eval (cutSquare4Mesh.faceNormal 3) (leftTrace cutSquare4Mesh w 3 y)
          (rightTrace cutSquare4Mesh w 3 y),
        faceJump cutSquare4Mesh w 3 y⟫ ∂μHE[1] = 0 := by
    have hj : ∀ y, faceJump cutSquare4Mesh w 3 y = 0 := fun y ↦ by
      rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_three,
        cutSquare4Mesh_rightCell_three, hw2, hw3, sub_self]
    simp_rw [hj, inner_zero_right]
    simp
  have hbase : baseDissipationForm cutSquare4Mesh S w w = 5 / 8 := by
    rw [baseDissipationForm_def]
    have hext : ∑ γ ∈ cutSquare4Mesh.extFaces,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w (cutSquare4Mesh.extCell γ)) y)
              (mirrorState (cutSquare4Mesh.faceNormal γ)
                (evalPolyVec (w (cutSquare4Mesh.extCell γ)) y)),
            evalPolyVec (w (cutSquare4Mesh.extCell γ)) y⟫ ∂μHE[1] = 0 := by
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      simp_rw [hmirror_w, DiffusiveOp.eval_self, inner_zero_left]
      simp
    rw [hext, add_zero, sum_cutSquare4Mesh_intFaces]
    have hint0 : ∫ y in cutSquare4Mesh.face 0,
        ⟪S.eval (cutSquare4Mesh.faceNormal 0) (leftTrace cutSquare4Mesh w 0 y)
            (rightTrace cutSquare4Mesh w 0 y),
          faceJump cutSquare4Mesh w 0 y⟫ ∂μHE[1] = 0 := by
      have hj : ∀ y, faceJump cutSquare4Mesh w 0 y = 0 := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_zero,
          cutSquare4Mesh_rightCell_zero, hw0, hw1, sub_self]
      simp_rw [hj, inner_zero_right]
      simp
    have hint1 : ∫ y in cutSquare4Mesh.face 1,
        ⟪S.eval (cutSquare4Mesh.faceNormal 1) (leftTrace cutSquare4Mesh w 1 y)
            (rightTrace cutSquare4Mesh w 1 y),
          faceJump cutSquare4Mesh w 1 y⟫ ∂μHE[1] = 1 / 2 := by
      have hpt : ∀ y,
          ⟪S.eval (cutSquare4Mesh.faceNormal 1) (leftTrace cutSquare4Mesh w 1 y)
              (rightTrace cutSquare4Mesh w 1 y),
            faceJump cutSquare4Mesh w 1 y⟫ = (1 / 2 : ℝ) := fun y ↦ by
        rw [faceJump_def, leftTrace_def, rightTrace_def, cutSquare4Mesh_leftCell_one,
          cutSquare4Mesh_rightCell_one, hw0, hw2, evalPolyVec_constPolyVec, evalPolyVec_zero,
          sub_zero]
        dsimp [S]
        rw [laxFriedrichsOp_eval, sub_zero, real_inner_smul_left, inner_stateVec]
        norm_num
      simp_rw [hpt]
      rw [setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, cutSquare4Mesh_faceMeasure_one]
      norm_num
    rw [hint0, hint1, hint2, hint3]
    norm_num
  obtain ⟨i₂, hi₂⟩ := exists_faceAt_eq cutSquare4Mesh 3 (γ := 2) (by simp)
  obtain ⟨i₃, hi₃⟩ := exists_faceAt_eq cutSquare4Mesh 3 (γ := 3) (by simp)
  have hi₂_ne_i₃ : i₂ ≠ i₃ := fun h ↦ by
    have : (2 : cutSquare4Mesh.Face) = 3 :=
      hi₂.symm.trans ((congrArg (cutSquare4Mesh.faceAt 3) h).trans hi₃)
    revert this; decide
  have hpair_23 : dodPairDissTerm cutSquare4Mesh S 3 i₂ i₃ w w =
      (1 / 6 : ℝ) * (1 / 2 + Real.sqrt 2 / 4) := by
    have h2_int : cutSquare4Mesh.faceAt 3 i₂ ∈ cutSquare4Mesh.intFaces := by
      rw [hi₂]; decide
    have h3_int : cutSquare4Mesh.faceAt 3 i₃ ∈ cutSquare4Mesh.intFaces := by
      rw [hi₃]; decide
    have hnb2 : cutSquare4Mesh.neighborCell 3 (cutSquare4Mesh.faceAt 3 i₂) = 1 := by
      rw [hi₂, ← cutSquare4Mesh_rightCell_two,
        cutSquare4Mesh.neighborCell_rightCell (by decide)]
      rfl
    have hnb3 : cutSquare4Mesh.neighborCell 3 (cutSquare4Mesh.faceAt 3 i₃) = 2 := by
      rw [hi₃, ← cutSquare4Mesh_rightCell_three,
        cutSquare4Mesh.neighborCell_rightCell (by decide)]
      rfl
    have hfirst : unifiedExtOp cutSquare4Mesh 3 i₂ i₃ .first w =
        constPolyVec (stateVec 1 0 0) := by
      rw [unifiedExtOp_first_of_int _ _ _ _ h2_int, hnb2, extOp_def, hw1]
    have hsecond : unifiedExtOp cutSquare4Mesh 3 i₂ i₃ .second w = 0 := by
      rw [unifiedExtOp_second_of_int _ _ _ _ h3_int, hnb3, extOp_def, hw2]
    rw [dodPairDissTerm_def, hfirst, hsecond]
    have hface_1 (γ : cutSquare4Mesh.Face) :
        (∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ)
              (evalPolyVec (constPolyVec (r := 0) (stateVec 1 0 0)) y)
              (evalPolyVec (0 : PolyVec 0) y),
            evalPolyVec (constPolyVec (r := 0) (stateVec 1 0 0) - 0) y⟫ ∂μHE[1]) =
        (1 / 2 : ℝ) * cutSquare4Mesh.faceMeasure γ := by
      have h1 : ∀ y,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ)
              (evalPolyVec (constPolyVec (r := 0) (stateVec 1 0 0)) y)
              (evalPolyVec (0 : PolyVec 0) y),
            evalPolyVec (constPolyVec (r := 0) (stateVec 1 0 0) - 0) y⟫ = (1 / 2 : ℝ) :=
        fun y ↦ by
          dsimp [S]
          rw [sub_zero, evalPolyVec_constPolyVec, evalPolyVec_zero, laxFriedrichsOp_eval,
            sub_zero, real_inner_smul_left, inner_stateVec]
          norm_num
      simp_rw [h1, setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, smul_eq_mul, mul_comm]
    have hface_2 (γ : cutSquare4Mesh.Face) :
        (∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ)
              (evalPolyVec (0 : PolyVec 0) y)
              (evalPolyVec (constPolyVec (r := 0) (stateVec 1 0 0)) y),
            evalPolyVec (0 - constPolyVec (r := 0) (stateVec 1 0 0)) y⟫ ∂μHE[1]) =
        (1 / 2 : ℝ) * cutSquare4Mesh.faceMeasure γ := by
      have h2 : ∀ y,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ)
              (evalPolyVec (0 : PolyVec 0) y)
              (evalPolyVec (constPolyVec (r := 0) (stateVec 1 0 0)) y),
            evalPolyVec (0 - constPolyVec (r := 0) (stateVec 1 0 0)) y⟫ = (1 / 2 : ℝ) :=
        fun y ↦ by
          dsimp [S]
          rw [zero_sub, evalPolyVec_neg, evalPolyVec_constPolyVec, evalPolyVec_zero,
            laxFriedrichsOp_eval, zero_sub, smul_neg, inner_neg_left, inner_neg_right, neg_neg,
            real_inner_smul_left, inner_stateVec]
          norm_num
      simp_rw [h2, setIntegral_const, ← cutSquare4Mesh.faceMeasure_def, smul_eq_mul, mul_comm]
    simp_rw [hface_1, hface_2, ← Finset.mul_sum, cutSquare4Mesh_cellFaces_three]
    have hmeas_sum : ∑ γ ∈ ({2, 3, 12} : Finset cutSquare4Mesh.Face),
        cutSquare4Mesh.faceMeasure γ = 1 / 2 + Real.sqrt 2 / 4 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        cutSquare4Mesh_faceMeasure_two, cutSquare4Mesh_faceMeasure_three,
        cutSquare4Mesh_faceMeasure_twelve]
      ring
    rw [hmeas_sum]
    ring
  have hpair_ge : (17 / 120 : ℝ) ≤
      ∑ p ∈ Finset.univ.filter
          (fun p : Fin (cutSquare4Mesh.faceCount 3) × Fin (cutSquare4Mesh.faceCount 3) ↦
            p.1 < p.2),
        dodPairDissTerm cutSquare4Mesh S 3 p.1 p.2 w w := by
    let p₀ : Fin (cutSquare4Mesh.faceCount 3) × Fin (cutSquare4Mesh.faceCount 3) :=
      if i₂ < i₃ then (i₂, i₃) else (i₃, i₂)
    have hp₀_mem : p₀ ∈ Finset.univ.filter
        (fun p : Fin (cutSquare4Mesh.faceCount 3) × Fin (cutSquare4Mesh.faceCount 3) ↦
          p.1 < p.2) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [p₀]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (le_of_not_gt hlt) hi₂_ne_i₃.symm
    have hp₀_eq : dodPairDissTerm cutSquare4Mesh S 3 p₀.1 p₀.2 w w =
        dodPairDissTerm cutSquare4Mesh S 3 i₂ i₃ w w := by
      dsimp [p₀]
      split_ifs
      · rfl
      · exact dodPairDissTerm_symm cutSquare4Mesh S 3 i₃ i₂ w w
    have hsingle := Finset.single_le_sum
      (fun p _ ↦ dodPairDissTerm_self_nonneg cutSquare4Mesh S 3 p.1 p.2 w) hp₀_mem
    rw [hp₀_eq, hpair_23] at hsingle
    linarith [seven_fifths_lt_sqrt_two]
  have heta_lt : stabParam cutSquare4Mesh 0 1 dt 3 ≤ -60 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hcap : 61 ≤ cellCapacity cutSquare4Mesh 0 1 dt 3 := by
      rw [cellCapacity_def, cutSquare4Mesh_cellMeasure_three, maxFaceMeasure_cutSquare4Mesh_three]
      have hsimp : (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * ((1 / 32) / (dt * 1 * (Real.sqrt 2 / 4))) =
          125 / Real.sqrt 2 := by
        dsimp [dt]; field_simp [hs2_pos.ne']; ring
      rw [hsimp, le_div_iff₀ hs2_pos]
      linarith [sqrt_two_lt_two]
    rw [stabParam_def]
    linarith
  have hdod_le : dodDissStab cutSquare4Mesh 1 dt (1 / 10) S w w ≤ -1 := by
    rw [dodDissStab_def, smallCells_cutSquare4Mesh_one_tenth, Finset.sum_singleton,
      dodCellDissTerm_def]
    have hint_sub : ∑ γ ∈ cutSquare4Mesh.intCellFaces 3,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (leftTrace cutSquare4Mesh w γ y)
               (rightTrace cutSquare4Mesh w γ y),
             faceJump cutSquare4Mesh w γ y⟫ ∂μHE[1] = 1 / 8 := by
      rw [cutSquare4Mesh_intCellFaces_three, Finset.sum_pair (by decide), hint2, hint3]
      norm_num
    have hext_sub : ∑ γ ∈ cutSquare4Mesh.extCellFaces 3,
        ∫ y in cutSquare4Mesh.face γ,
          ⟪S.eval (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w 3) y)
              (mirrorState (cutSquare4Mesh.faceNormal γ) (evalPolyVec (w 3) y)),
            evalPolyVec (w 3) y⟫ ∂μHE[1] = 0 := by
      rw [hw3]
      simp
    rw [hint_sub, hext_sub]
    have heta_nonpos : stabParam cutSquare4Mesh 0 1 dt 3 ≤ 0 := by linarith
    nlinarith
  exact ⟨dt, hdt_pos, hdt_le, w, by linarith [hbase, hdod_le]⟩

end Counterexamples

end Papers.arxiv_2601_19877
