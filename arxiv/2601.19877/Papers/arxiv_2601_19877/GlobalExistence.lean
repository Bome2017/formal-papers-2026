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

public import Papers.arxiv_2601_19877.EnergyTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bilinearity of Spatial Forms, Global ODE Existence, and Joint Cut-Cell Witness

Establishes bilinearity of the base and DoD-stabilized spatial DG forms (including
`IsBilinearPropForms` for `centralPropForms`, `reflectingCentralPropForms`, and
`canonicalDoDPropForms`), proves global existence and uniqueness of base and stabilized
semi-discrete solutions on $\mathcal{V}_h^r$ via finite-dimensional Riesz representation and
operator exponentials for arbitrary initial data $u_0 \in \mathcal{V}_h^r$, and constructs the
joint intended-domain witness for Theorem 1 on `cutSquare4Mesh`.

## Main declarations

* `Papers.arxiv_2601_19877.baseBilinearForm_add_left`,
  `Papers.arxiv_2601_19877.baseBilinearForm_smul_left`,
  `Papers.arxiv_2601_19877.baseBilinearForm_add_right`,
  `Papers.arxiv_2601_19877.baseBilinearForm_smul_right`
* `Papers.arxiv_2601_19877.IsBilinearPropForms`,
  `Papers.arxiv_2601_19877.isBilinearPropForms_centralPropForms`,
  `Papers.arxiv_2601_19877.isBilinearPropForms_reflectingCentralPropForms`,
  `Papers.arxiv_2601_19877.isBilinearPropForms_canonicalDoDPropForms`
* `Papers.arxiv_2601_19877.dodCentralStab_add_left`,
  `Papers.arxiv_2601_19877.dodCentralStab_smul_left`,
  `Papers.arxiv_2601_19877.dodCentralStab_add_right`,
  `Papers.arxiv_2601_19877.dodCentralStab_smul_right`
* `Papers.arxiv_2601_19877.existsUnique_stabilizedSemiDiscreteSolution`,
  `Papers.arxiv_2601_19877.existsUnique_stabilizedSemiDiscreteSolution_canonical`,
  `Papers.arxiv_2601_19877.existsUnique_baseSemiDiscreteSolution`
* `Papers.arxiv_2601_19877.joint_cutSquare4Mesh_energyTheorem_witness`

## Source correspondence

* `main.tex`:
  - Section 2.1 (`\label{eq: base scheme}`, lines 293--296)
  - Section 3 (`\label{eq: stabilized scheme}`, lines 715--719)
  - Section 4, Theorem 1 (`\label{eq: energy theorem}`, lines 1097--1122)
  - Section 5.1 (`\label{eq: cut cell cfl condition}`, lines 1137--1143)
  - Section 5.4 (`E_h(t) = \|u_h(\cdot, t)\|_{L^2}`, line 1305)
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Bilinearity of Central Spatial and DoD Forms -/

section CentralBilinearity

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

private lemma integrableOn_cell_cont (M : CutCellMesh Ω) (E : M.Cell)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.cell E) volume :=
  let ⟨_, hC⟩ := (M.isCompact_closure_cell E).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded
    ((M.isCompact_closure_cell E).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_cell E)).mono
      fun x hx ↦ hC x (subset_closure hx))

private lemma integrableOn_face_cont (M : CutCellMesh Ω) (γ : M.Face)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.face γ) μHE[1] :=
  let ⟨_, hC⟩ := (M.isCompact_face γ).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top γ).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face γ)).mono hC)

private lemma continuous_faceCentral_integrand (c : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    Continuous fun y ↦ ⟪(1 / 2 : ℝ) • (dirFlux c n (f₁ y) + dirFlux c n (f₂ y)), g y⟫ :=
  (((((dirFlux c n).toContinuousLinearMap.continuous.comp hf₁).add
    ((dirFlux c n).toContinuousLinearMap.continuous.comp hf₂)).const_smul (1 / 2 : ℝ))).inner hg

private lemma faceCentralSum_add_left (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hL_cont : ∀ γ u, Continuous (L γ u)) (hR_cont : ∀ γ u, Continuous (R γ u))
    (hK_cont : ∀ γ w, Continuous (K γ w))
    (hL_add : ∀ γ u₁ u₂ y, L γ (u₁ + u₂) y = L γ u₁ y + L γ u₂ y)
    (hR_add : ∀ γ u₁ u₂ y, R γ (u₁ + u₂) y = R γ u₁ y + R γ u₂ y)
    (u₁ u₂ w : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ (u₁ + u₂) y) +
            dirFlux c (M.faceNormal γ) (R γ (u₁ + u₂) y)), K γ w y⟫ ∂μHE[1]) =
      (∑ γ ∈ F, ∫ y in M.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u₁ y) +
              dirFlux c (M.faceNormal γ) (R γ u₁ y)), K γ w y⟫ ∂μHE[1]) +
        ∑ γ ∈ F, ∫ y in M.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u₂ y) +
              dirFlux c (M.faceNormal γ) (R γ u₂ y)), K γ w y⟫ ∂μHE[1] := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ (u₁ + u₂) y) +
          dirFlux c (M.faceNormal γ) (R γ (u₁ + u₂) y)), K γ w y⟫) =
        fun y ↦
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u₁ y) +
              dirFlux c (M.faceNormal γ) (R γ u₁ y)), K γ w y⟫ +
            ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u₂ y) +
                dirFlux c (M.faceNormal γ) (R γ u₂ y)), K γ w y⟫ := by
    funext y
    simp only [hL_add, hR_add, map_add, smul_add, inner_add_left]
    ring
  rw [hpt]
  exact integral_add
    (integrableOn_face_cont M γ (continuous_faceCentral_integrand c (M.faceNormal γ)
      (hL_cont γ u₁) (hR_cont γ u₁) (hK_cont γ w)))
    (integrableOn_face_cont M γ (continuous_faceCentral_integrand c (M.faceNormal γ)
      (hL_cont γ u₂) (hR_cont γ u₂) (hK_cont γ w)))

private lemma faceCentralSum_smul_left (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hL_smul : ∀ γ (a : ℝ) u y, L γ (a • u) y = a • L γ u y)
    (hR_smul : ∀ γ (a : ℝ) u y, R γ (a • u) y = a • R γ u y)
    (a : ℝ) (u w : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ (a • u) y) +
            dirFlux c (M.faceNormal γ) (R γ (a • u) y)), K γ w y⟫ ∂μHE[1]) =
      a * ∑ γ ∈ F, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
            dirFlux c (M.faceNormal γ) (R γ u y)), K γ w y⟫ ∂μHE[1] := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ (a • u) y) +
          dirFlux c (M.faceNormal γ) (R γ (a • u) y)), K γ w y⟫) =
        fun y ↦ a * ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
            dirFlux c (M.faceNormal γ) (R γ u y)), K γ w y⟫ := by
    funext y
    simp only [hL_smul, hR_smul, map_smul, ← smul_add, smul_comm (1 / 2 : ℝ) a,
      real_inner_smul_left]
  rw [hpt, integral_const_mul]

private lemma faceCentralSum_add_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hL_cont : ∀ γ u, Continuous (L γ u)) (hR_cont : ∀ γ u, Continuous (R γ u))
    (hK_cont : ∀ γ w, Continuous (K γ w))
    (hK_add : ∀ γ w₁ w₂ y, K γ (w₁ + w₂) y = K γ w₁ y + K γ w₂ y)
    (u w₁ w₂ : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
            dirFlux c (M.faceNormal γ) (R γ u y)), K γ (w₁ + w₂) y⟫ ∂μHE[1]) =
      (∑ γ ∈ F, ∫ y in M.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
              dirFlux c (M.faceNormal γ) (R γ u y)), K γ w₁ y⟫ ∂μHE[1]) +
        ∑ γ ∈ F, ∫ y in M.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
              dirFlux c (M.faceNormal γ) (R γ u y)), K γ w₂ y⟫ ∂μHE[1] := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
          dirFlux c (M.faceNormal γ) (R γ u y)), K γ (w₁ + w₂) y⟫) =
        fun y ↦
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
              dirFlux c (M.faceNormal γ) (R γ u y)), K γ w₁ y⟫ +
            ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
                dirFlux c (M.faceNormal γ) (R γ u y)), K γ w₂ y⟫ := by
    funext y
    simp only [hK_add, inner_add_right]
  rw [hpt]
  exact integral_add
    (integrableOn_face_cont M γ (continuous_faceCentral_integrand c (M.faceNormal γ)
      (hL_cont γ u) (hR_cont γ u) (hK_cont γ w₁)))
    (integrableOn_face_cont M γ (continuous_faceCentral_integrand c (M.faceNormal γ)
      (hL_cont γ u) (hR_cont γ u) (hK_cont γ w₂)))

private lemma faceCentralSum_smul_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hK_smul : ∀ γ (a : ℝ) w y, K γ (a • w) y = a • K γ w y)
    (a : ℝ) (u w : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
            dirFlux c (M.faceNormal γ) (R γ u y)), K γ (a • w) y⟫ ∂μHE[1]) =
      a * ∑ γ ∈ F, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
            dirFlux c (M.faceNormal γ) (R γ u y)), K γ w y⟫ ∂μHE[1] := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
          dirFlux c (M.faceNormal γ) (R γ u y)), K γ (a • w) y⟫) =
        fun y ↦ a * ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (L γ u y) +
            dirFlux c (M.faceNormal γ) (R γ u y)), K γ w y⟫ := by
    funext y
    simp only [hK_smul, real_inner_smul_right]
  rw [hpt, integral_const_mul]

private lemma bdry_mirror_cont' (M : CutCellMesh Ω) {r : ℕ} (cellOf : M.Face → M.Cell)
    (γ : M.Face) (u : DGFunction M r) :
    Continuous fun y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (cellOf γ)) y) :=
  (mirrorState (M.faceNormal γ)).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec _)

/-- Left additivity of `baseBilinearForm`. -/
theorem baseBilinearForm_add_left (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (u₁ u₂ w : DGFunction M r) :
    baseBilinearForm M c (u₁ + u₂) w =
      baseBilinearForm M c u₁ w + baseBilinearForm M c u₂ w := by
  rw [baseBilinearForm_def, baseBilinearForm_def, baseBilinearForm_def]
  have hvol :
      (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c ((u₁ + u₂) E) (w E) x) =
        (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u₁ E) (w E) x) +
          ∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u₂ E) (w E) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp_rw [Pi.add_apply, fluxDotGrad_add_left]
    exact integral_add
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c (u₁ E) (w E)))
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c (u₂ E) (w E)))
  rw [hvol]
  rw [faceCentralSum_add_left M c M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ) (fun γ u ↦ continuous_rightTrace M u γ)
      (fun γ w ↦ continuous_faceJump M w γ)
      (fun γ u₁ u₂ y ↦ by simp [leftTrace_def])
      (fun γ u₁ u₂ y ↦ by simp [rightTrace_def])]
  rw [faceCentralSum_add_left M c M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ u ↦ continuous_evalPolyVec _) (bdry_mirror_cont' M M.extCell)
      (fun γ w ↦ continuous_evalPolyVec _)
      (fun γ u₁ u₂ y ↦ by simp) (fun γ u₁ u₂ y ↦ by simp)]
  ring

/-- Left homogeneity of `baseBilinearForm`. -/
theorem baseBilinearForm_smul_left (M : CutCellMesh Ω) {r : ℕ} (c a : ℝ)
    (u w : DGFunction M r) :
    baseBilinearForm M c (a • u) w = a * baseBilinearForm M c u w := by
  rw [baseBilinearForm_def, baseBilinearForm_def]
  have hvol :
      (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c ((a • u) E) (w E) x) =
        a * ∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp_rw [Pi.smul_apply, fluxDotGrad_smul_left, integral_const_mul]
  rw [hvol]
  rw [faceCentralSum_smul_left M c M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a u y ↦ by simp [leftTrace_def]) (fun γ a u y ↦ by simp [rightTrace_def])]
  rw [faceCentralSum_smul_left M c M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ a u y ↦ by simp) (fun γ a u y ↦ by simp)]
  ring

/-- Right additivity of `baseBilinearForm`. -/
theorem baseBilinearForm_add_right (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (u w₁ w₂ : DGFunction M r) :
    baseBilinearForm M c u (w₁ + w₂) =
      baseBilinearForm M c u w₁ + baseBilinearForm M c u w₂ := by
  rw [baseBilinearForm_def, baseBilinearForm_def, baseBilinearForm_def]
  have hvol :
      (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) ((w₁ + w₂) E) x) =
        (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w₁ E) x) +
          ∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w₂ E) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp_rw [Pi.add_apply, fluxDotGrad_add_right]
    exact integral_add
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c (u E) (w₁ E)))
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c (u E) (w₂ E)))
  rw [hvol]
  rw [faceCentralSum_add_right M c M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ) (fun γ u ↦ continuous_rightTrace M u γ)
      (fun γ w ↦ continuous_faceJump M w γ) (fun γ w₁ w₂ y ↦ by simp)]
  rw [faceCentralSum_add_right M c M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ u ↦ continuous_evalPolyVec _) (bdry_mirror_cont' M M.extCell)
      (fun γ w ↦ continuous_evalPolyVec _) (fun γ w₁ w₂ y ↦ by simp)]
  ring

/-- Right homogeneity of `baseBilinearForm`. -/
theorem baseBilinearForm_smul_right (M : CutCellMesh Ω) {r : ℕ} (c a : ℝ)
    (u w : DGFunction M r) :
    baseBilinearForm M c u (a • w) = a * baseBilinearForm M c u w := by
  rw [baseBilinearForm_def, baseBilinearForm_def]
  have hvol :
      (∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) ((a • w) E) x) =
        a * ∑ E : M.Cell, ∫ x in M.cell E, fluxDotGrad c (u E) (w E) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    simp_rw [Pi.smul_apply, fluxDotGrad_smul_right, integral_const_mul]
  rw [hvol]
  rw [faceCentralSum_smul_right M c M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a w y ↦ by simp)]
  rw [faceCentralSum_smul_right M c M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ a w y ↦ by simp)]
  ring

/-- Simultaneous linearity of propagation forms `(p_{ij}^E, p_V^E, p_V^{E,*})` in their
first-two polynomial state arguments `(u^μ, u^ν) ∈ (P^r(E))³ × (P^r(E))³`. -/
def IsBilinearPropForms (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) : Prop :=
  (∀ i j uμ₁ uμ₂ uν₁ uν₂ w,
    P.surf i j (uμ₁ + uμ₂) (uν₁ + uν₂) w = P.surf i j uμ₁ uν₁ w + P.surf i j uμ₂ uν₂ w) ∧
  (∀ i j a uμ uν w, P.surf i j (a • uμ) (a • uν) w = a * P.surf i j uμ uν w) ∧
  (∀ uμ₁ uμ₂ uν₁ uν₂ w,
    P.vol (uμ₁ + uμ₂) (uν₁ + uν₂) w = P.vol uμ₁ uν₁ w + P.vol uμ₂ uν₂ w) ∧
  (∀ a uμ uν w, P.vol (a • uμ) (a • uν) w = a * P.vol uμ uν w) ∧
  (∀ uμ₁ uμ₂ uν₁ uν₂ w,
    P.volAdj (uμ₁ + uμ₂) (uν₁ + uν₂) w = P.volAdj uμ₁ uν₁ w + P.volAdj uμ₂ uν₂ w) ∧
  (∀ a uμ uν w, P.volAdj (a • uμ) (a • uν) w = a * P.volAdj uμ uν w)

private lemma centralSurfPropForm_add_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ₁ uμ₂ uν₁ uν₂ w : PolyVec r) :
    centralSurfPropForm M c E i j (uμ₁ + uμ₂) (uν₁ + uν₂) w =
      centralSurfPropForm M c E i j uμ₁ uν₁ w + centralSurfPropForm M c E i j uμ₂ uν₂ w := by
  simp only [centralSurfPropForm_def, cellSurfaceForm_add_pair, Finset.sum_add_distrib]
  ring

private lemma centralSurfPropForm_smul_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (a : ℝ) (uμ uν w : PolyVec r) :
    centralSurfPropForm M c E i j (a • uμ) (a • uν) w =
      a * centralSurfPropForm M c E i j uμ uν w := by
  simp only [centralSurfPropForm_def, cellSurfaceForm_smul_pair, ← Finset.mul_sum]
  ring

private lemma centralVolPropForm_add_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (uμ₁ uμ₂ uν₁ uν₂ w : PolyVec r) :
    centralVolPropForm M c E (uμ₁ + uμ₂) (uν₁ + uν₂) w =
      centralVolPropForm M c E uμ₁ uν₁ w + centralVolPropForm M c E uμ₂ uν₂ w := by
  simp only [centralVolPropForm_def]
  have h1 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * (fluxDotGrad c uμ₁ w x + fluxDotGrad c uν₁ w x))
      (M.cell E) volume :=
    integrableOn_cell_cont M E (continuous_const.mul
      ((continuous_fluxDotGrad c uμ₁ w).add (continuous_fluxDotGrad c uν₁ w)))
  have h2 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * (fluxDotGrad c uμ₂ w x + fluxDotGrad c uν₂ w x))
      (M.cell E) volume :=
    integrableOn_cell_cont M E (continuous_const.mul
      ((continuous_fluxDotGrad c uμ₂ w).add (continuous_fluxDotGrad c uν₂ w)))
  have hpt :
      (fun x ↦ (1 / 2 : ℝ) * (fluxDotGrad c (uμ₁ + uμ₂) w x + fluxDotGrad c (uν₁ + uν₂) w x)) =
        fun x ↦
          (1 / 2 : ℝ) * (fluxDotGrad c uμ₁ w x + fluxDotGrad c uν₁ w x) +
            (1 / 2 : ℝ) * (fluxDotGrad c uμ₂ w x + fluxDotGrad c uν₂ w x) := by
    funext x; simp only [fluxDotGrad_add_left]; ring
  rw [hpt, integral_add h1 h2, mul_add]

private lemma centralVolPropForm_smul_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (a : ℝ) (uμ uν w : PolyVec r) :
    centralVolPropForm M c E (a • uμ) (a • uν) w = a * centralVolPropForm M c E uμ uν w := by
  simp only [centralVolPropForm_def]
  have hpt :
      (fun x ↦ (1 / 2 : ℝ) * (fluxDotGrad c (a • uμ) w x + fluxDotGrad c (a • uν) w x)) =
        fun x ↦ a * ((1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x)) := by
    funext x; simp only [fluxDotGrad_smul_left]; ring
  rw [hpt, integral_const_mul]
  ring

private lemma centralVolAdjPropForm_add_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (uμ₁ uμ₂ uν₁ uν₂ w : PolyVec r) :
    centralVolAdjPropForm M c E (uμ₁ + uμ₂) (uν₁ + uν₂) w =
      centralVolAdjPropForm M c E uμ₁ uν₁ w + centralVolAdjPropForm M c E uμ₂ uν₂ w := by
  simp only [centralVolAdjPropForm_def]
  have h1 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ⟪divFlux c uμ₁ x + divFlux c uν₁ x, evalPolyVec w x⟫)
      (M.cell E) volume :=
    integrableOn_cell_cont M E (continuous_const.mul
      (((continuous_divFlux c uμ₁).add (continuous_divFlux c uν₁)).inner
        (continuous_evalPolyVec w)))
  have h2 : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ⟪divFlux c uμ₂ x + divFlux c uν₂ x, evalPolyVec w x⟫)
      (M.cell E) volume :=
    integrableOn_cell_cont M E (continuous_const.mul
      (((continuous_divFlux c uμ₂).add (continuous_divFlux c uν₂)).inner
        (continuous_evalPolyVec w)))
  have hpt :
      (fun x ↦ (1 / 2 : ℝ) * ⟪divFlux c (uμ₁ + uμ₂) x + divFlux c (uν₁ + uν₂) x,
          evalPolyVec w x⟫) =
        fun x ↦
          (1 / 2 : ℝ) * ⟪divFlux c uμ₁ x + divFlux c uν₁ x, evalPolyVec w x⟫ +
            (1 / 2 : ℝ) * ⟪divFlux c uμ₂ x + divFlux c uν₂ x, evalPolyVec w x⟫ := by
    funext x
    simp only [divFlux_add, inner_add_left]
    ring
  rw [hpt, integral_add h1 h2, mul_add]

private lemma centralVolAdjPropForm_smul_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (a : ℝ) (uμ uν w : PolyVec r) :
    centralVolAdjPropForm M c E (a • uμ) (a • uν) w =
      a * centralVolAdjPropForm M c E uμ uν w := by
  simp only [centralVolAdjPropForm_def]
  have hpt :
      (fun x ↦ (1 / 2 : ℝ) * ⟪divFlux c (a • uμ) x + divFlux c (a • uν) x, evalPolyVec w x⟫) =
        fun x ↦ a * ((1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫) := by
    funext x
    simp only [divFlux_smul, ← smul_add, real_inner_smul_left]
    ring
  rw [hpt, integral_const_mul]
  ring

private lemma reflectingKernelSurf_add_pair (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (uμ₁ uμ₂ uν₁ uν₂ w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k (uμ₁ + uμ₂) (uν₁ + uν₂) w =
      reflectingKernelSurf M r c E i₀ j k uμ₁ uν₁ w +
        reflectingKernelSurf M r c E i₀ j k uμ₂ uν₂ w := by
  simp only [reflectingKernelSurf_def]
  split_ifs
  · ring
  · simp only [cellSurfaceForm_add_pair, Finset.sum_add_distrib]; ring
  · simp only [cellSurfaceForm_add_pair, Finset.sum_add_distrib]; ring
  · simp only [cellSurfaceForm_add_pair]; ring

private lemma reflectingKernelSurf_smul_pair (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell)
    (i₀ j k : Fin (M.faceCount E)) (a : ℝ) (uμ uν w : PolyVec r) :
    reflectingKernelSurf M r c E i₀ j k (a • uμ) (a • uν) w =
      a * reflectingKernelSurf M r c E i₀ j k uμ uν w := by
  simp only [reflectingKernelSurf_def]
  split_ifs
  · ring
  · simp only [cellSurfaceForm_smul_pair, ← Finset.mul_sum]; ring
  · simp only [cellSurfaceForm_smul_pair, ← Finset.mul_sum]; ring
  · simp only [cellSurfaceForm_smul_pair]; ring

/-- The central propagation forms `centralPropForms` satisfy `IsBilinearPropForms`. -/
theorem isBilinearPropForms_centralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    IsBilinearPropForms M (centralPropForms M r c E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j uμ₁ uμ₂ uν₁ uν₂ w
    rw [centralPropForms_surf]
    exact centralSurfPropForm_add_pair M c E i j uμ₁ uμ₂ uν₁ uν₂ w
  · intro i j a uμ uν w
    rw [centralPropForms_surf]
    exact centralSurfPropForm_smul_pair M c E i j a uμ uν w
  · intro uμ₁ uμ₂ uν₁ uν₂ w
    rw [centralPropForms_vol]
    exact centralVolPropForm_add_pair M c E uμ₁ uμ₂ uν₁ uν₂ w
  · intro a uμ uν w
    rw [centralPropForms_vol]
    exact centralVolPropForm_smul_pair M c E a uμ uν w
  · intro uμ₁ uμ₂ uν₁ uν₂ w
    rw [centralPropForms_volAdj]
    exact centralVolAdjPropForm_add_pair M c E uμ₁ uμ₂ uν₁ uν₂ w
  · intro a uμ uν w
    rw [centralPropForms_volAdj]
    exact centralVolAdjPropForm_smul_pair M c E a uμ uν w

/-- The reflecting central propagation forms `reflectingCentralPropForms` satisfy
`IsBilinearPropForms`. -/
theorem isBilinearPropForms_reflectingCentralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ)
    (E : M.Cell) (i₀ : Fin (M.faceCount E)) :
    IsBilinearPropForms M (reflectingCentralPropForms M r c E i₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j uμ₁ uμ₂ uν₁ uν₂ w
    simp only [reflectingCentralPropForms_surf_apply, centralSurfPropForm_add_pair,
      reflectingKernelSurf_add_pair]
    ring
  · intro i j a uμ uν w
    simp only [reflectingCentralPropForms_surf_apply, centralSurfPropForm_smul_pair,
      reflectingKernelSurf_smul_pair]
    ring
  · intro uμ₁ uμ₂ uν₁ uν₂ w
    rw [reflectingCentralPropForms_vol]
    exact centralVolPropForm_add_pair M c E uμ₁ uμ₂ uν₁ uν₂ w
  · intro a uμ uν w
    rw [reflectingCentralPropForms_vol]
    exact centralVolPropForm_smul_pair M c E a uμ uν w
  · intro uμ₁ uμ₂ uν₁ uν₂ w
    rw [reflectingCentralPropForms_volAdj]
    exact centralVolAdjPropForm_add_pair M c E uμ₁ uμ₂ uν₁ uν₂ w
  · intro a uμ uν w
    rw [reflectingCentralPropForms_volAdj]
    exact centralVolAdjPropForm_smul_pair M c E a uμ uν w

/-- The canonical cellwise propagation forms `canonicalDoDPropForms M r c E` satisfy
`IsBilinearPropForms` on every cell `E`. -/
theorem isBilinearPropForms_canonicalDoDPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ)
    (E : M.Cell) :
    IsBilinearPropForms M (canonicalDoDPropForms M r c E) := by
  classical
  rw [canonicalDoDPropForms_def]
  split_ifs with h
  · exact isBilinearPropForms_reflectingCentralPropForms M r c E h.choose
  · exact isBilinearPropForms_centralPropForms M r c E

private lemma dodPairSurfTerm_add_left {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (i j : Fin (M.faceCount E)) (u₁ u₂ w : DGFunction M r) :
    dodPairSurfTerm M P i j (u₁ + u₂) w =
      dodPairSurfTerm M P i j u₁ w + dodPairSurfTerm M P i j u₂ w := by
  classical
  simp only [dodPairSurfTerm_def, unifiedExtOp_add, hP.1]
  ring

private lemma dodPairSurfTerm_smul_left {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (i j : Fin (M.faceCount E)) (a : ℝ) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j (a • u) w = a * dodPairSurfTerm M P i j u w := by
  classical
  simp only [dodPairSurfTerm_def, unifiedExtOp_smul, hP.2.1]
  ring

private lemma dodPairSurfTerm_add_right {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E))
    (u w₁ w₂ : DGFunction M r) :
    dodPairSurfTerm M P i j u (w₁ + w₂) =
      dodPairSurfTerm M P i j u w₁ + dodPairSurfTerm M P i j u w₂ := by
  classical
  simp only [dodPairSurfTerm_def, extOp_add]
  have h1 :
      (if M.faceAt E j ∈ M.intFaces then
          extOp M E w₁ + extOp M E w₂ -
            (extOp M (M.neighborCell E (M.faceAt E j)) w₁ +
              extOp M (M.neighborCell E (M.faceAt E j)) w₂)
        else extOp M E w₁ + extOp M E w₂) =
        (if M.faceAt E j ∈ M.intFaces then
            extOp M E w₁ - extOp M (M.neighborCell E (M.faceAt E j)) w₁
          else extOp M E w₁) +
          (if M.faceAt E j ∈ M.intFaces then
            extOp M E w₂ - extOp M (M.neighborCell E (M.faceAt E j)) w₂
          else extOp M E w₂) := by
    split_ifs <;> abel
  have h2 :
      (if M.faceAt E i ∈ M.intFaces then
          extOp M E w₁ + extOp M E w₂ -
            (extOp M (M.neighborCell E (M.faceAt E i)) w₁ +
              extOp M (M.neighborCell E (M.faceAt E i)) w₂)
        else extOp M E w₁ + extOp M E w₂) =
        (if M.faceAt E i ∈ M.intFaces then
            extOp M E w₁ - extOp M (M.neighborCell E (M.faceAt E i)) w₁
          else extOp M E w₁) +
          (if M.faceAt E i ∈ M.intFaces then
            extOp M E w₂ - extOp M (M.neighborCell E (M.faceAt E i)) w₂
          else extOp M E w₂) := by
    split_ifs <;> abel
  rw [h1, h2, P.surf_add_right, P.surf_add_right]
  ring

private lemma dodPairSurfTerm_smul_right {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E))
    (a : ℝ) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j u (a • w) = a * dodPairSurfTerm M P i j u w := by
  classical
  simp only [dodPairSurfTerm_def, extOp_smul]
  have h1 :
      (if M.faceAt E j ∈ M.intFaces then
          a • extOp M E w - a • extOp M (M.neighborCell E (M.faceAt E j)) w
        else a • extOp M E w) =
        a • (if M.faceAt E j ∈ M.intFaces then
          extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w else extOp M E w) := by
    split_ifs <;> simp [smul_sub]
  have h2 :
      (if M.faceAt E i ∈ M.intFaces then
          a • extOp M E w - a • extOp M (M.neighborCell E (M.faceAt E i)) w
        else a • extOp M E w) =
        a • (if M.faceAt E i ∈ M.intFaces then
          extOp M E w - extOp M (M.neighborCell E (M.faceAt E i)) w else extOp M E w) := by
    split_ifs <;> simp [smul_sub]
  rw [h1, h2, P.surf_smul_right, P.surf_smul_right]
  ring

private lemma dodPairVolTerm_add_left {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (i j : Fin (M.faceCount E)) (u₁ u₂ w : DGFunction M r) :
    dodPairVolTerm M P i j (u₁ + u₂) w =
      dodPairVolTerm M P i j u₁ w + dodPairVolTerm M P i j u₂ w := by
  simp only [dodPairVolTerm_def, unifiedExtOp_add]
  have hvol (s : StencilSlot) :
      stencilWeight s *
          (P.vol (unifiedExtOp M E i j .first u₁ + unifiedExtOp M E i j .first u₂)
              (unifiedExtOp M E i j .second u₁ + unifiedExtOp M E i j .second u₂)
              (unifiedExtOp M E i j s w) -
            (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
              ∫ x in M.cell E, fluxDotGrad c
                (unifiedExtOp M E i j s u₁ + unifiedExtOp M E i j s u₂)
                (unifiedExtOp M E i j s w) x) =
        stencilWeight s *
            (P.vol (unifiedExtOp M E i j .first u₁) (unifiedExtOp M E i j .second u₁)
                (unifiedExtOp M E i j s w) -
              (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
                ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u₁)
                  (unifiedExtOp M E i j s w) x) +
          stencilWeight s *
            (P.vol (unifiedExtOp M E i j .first u₂) (unifiedExtOp M E i j .second u₂)
                (unifiedExtOp M E i j s w) -
              (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
                ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u₂)
                  (unifiedExtOp M E i j s w) x) := by
    simp_rw [hP.2.2.1, fluxDotGrad_add_left]
    rw [integral_add
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c _ _))
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c _ _))]
    ring
  have hadj (s : StencilSlot) :
      stencilWeight s *
          P.volAdj (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
            (unifiedExtOp M E i j s u₁ + unifiedExtOp M E i j s u₂) =
        stencilWeight s *
            P.volAdj (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
              (unifiedExtOp M E i j s u₁) +
          stencilWeight s *
            P.volAdj (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
              (unifiedExtOp M E i j s u₂) := by
    rw [P.volAdj_add_right]
    ring
  simp_rw [hvol, hadj, Finset.sum_add_distrib]
  ring

private lemma dodPairVolTerm_smul_left {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (i j : Fin (M.faceCount E)) (a : ℝ) (u w : DGFunction M r) :
    dodPairVolTerm M P i j (a • u) w = a * dodPairVolTerm M P i j u w := by
  simp only [dodPairVolTerm_def, unifiedExtOp_smul]
  have h1 (s : StencilSlot) :
      stencilWeight s *
          (P.vol (a • unifiedExtOp M E i j .first u) (a • unifiedExtOp M E i j .second u)
              (unifiedExtOp M E i j s w) -
            (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
              ∫ x in M.cell E, fluxDotGrad c (a • unifiedExtOp M E i j s u)
                (unifiedExtOp M E i j s w) x) =
        a * (stencilWeight s *
          (P.vol (unifiedExtOp M E i j .first u) (unifiedExtOp M E i j .second u)
              (unifiedExtOp M E i j s w) -
            (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
              ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u)
                (unifiedExtOp M E i j s w) x)) := by
    simp_rw [hP.2.2.2.1, fluxDotGrad_smul_left, integral_const_mul]
    ring
  have h2 (s : StencilSlot) :
      stencilWeight s *
          P.volAdj (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
            (a • unifiedExtOp M E i j s u) =
        a * (stencilWeight s *
          P.volAdj (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
            (unifiedExtOp M E i j s u)) := by
    rw [P.volAdj_smul_right]
    ring
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

private lemma dodPairVolTerm_add_right {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (i j : Fin (M.faceCount E)) (u w₁ w₂ : DGFunction M r) :
    dodPairVolTerm M P i j u (w₁ + w₂) =
      dodPairVolTerm M P i j u w₁ + dodPairVolTerm M P i j u w₂ := by
  simp only [dodPairVolTerm_def, unifiedExtOp_add]
  have hvol (s : StencilSlot) :
      stencilWeight s *
          (P.vol (unifiedExtOp M E i j .first u) (unifiedExtOp M E i j .second u)
              (unifiedExtOp M E i j s w₁ + unifiedExtOp M E i j s w₂) -
            (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
              ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u)
                (unifiedExtOp M E i j s w₁ + unifiedExtOp M E i j s w₂) x) =
        stencilWeight s *
            (P.vol (unifiedExtOp M E i j .first u) (unifiedExtOp M E i j .second u)
                (unifiedExtOp M E i j s w₁) -
              (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
                ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u)
                  (unifiedExtOp M E i j s w₁) x) +
          stencilWeight s *
            (P.vol (unifiedExtOp M E i j .first u) (unifiedExtOp M E i j .second u)
                (unifiedExtOp M E i j s w₂) -
              (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
                ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u)
                  (unifiedExtOp M E i j s w₂) x) := by
    simp_rw [P.vol_add_right, fluxDotGrad_add_right]
    rw [integral_add
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c _ _))
      (integrableOn_cell_cont M E (continuous_fluxDotGrad c _ _))]
    ring
  have hadj (s : StencilSlot) :
      stencilWeight s *
          P.volAdj (unifiedExtOp M E i j .first w₁ + unifiedExtOp M E i j .first w₂)
            (unifiedExtOp M E i j .second w₁ + unifiedExtOp M E i j .second w₂)
            (unifiedExtOp M E i j s u) =
        stencilWeight s *
            P.volAdj (unifiedExtOp M E i j .first w₁) (unifiedExtOp M E i j .second w₁)
              (unifiedExtOp M E i j s u) +
          stencilWeight s *
            P.volAdj (unifiedExtOp M E i j .first w₂) (unifiedExtOp M E i j .second w₂)
              (unifiedExtOp M E i j s u) := by
    rw [hP.2.2.2.2.1]
    ring
  simp_rw [hvol, hadj, Finset.sum_add_distrib]
  ring

private lemma dodPairVolTerm_smul_right {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (i j : Fin (M.faceCount E)) (a : ℝ) (u w : DGFunction M r) :
    dodPairVolTerm M P i j u (a • w) = a * dodPairVolTerm M P i j u w := by
  simp only [dodPairVolTerm_def, unifiedExtOp_smul]
  have h1 (s : StencilSlot) :
      stencilWeight s *
          (P.vol (unifiedExtOp M E i j .first u) (unifiedExtOp M E i j .second u)
              (a • unifiedExtOp M E i j s w) -
            (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
              ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u)
                (a • unifiedExtOp M E i j s w) x) =
        a * (stencilWeight s *
          (P.vol (unifiedExtOp M E i j .first u) (unifiedExtOp M E i j .second u)
              (unifiedExtOp M E i j s w) -
            (2 / ((M.faceCount E : ℝ) * ((M.faceCount E : ℝ) - 1))) *
              ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u)
                (unifiedExtOp M E i j s w) x)) := by
    simp_rw [P.vol_smul_right, fluxDotGrad_smul_right, integral_const_mul]
    ring
  have h2 (s : StencilSlot) :
      stencilWeight s *
          P.volAdj (a • unifiedExtOp M E i j .first w) (a • unifiedExtOp M E i j .second w)
            (unifiedExtOp M E i j s u) =
        a * (stencilWeight s *
          P.volAdj (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
            (unifiedExtOp M E i j s u)) := by
    rw [hP.2.2.2.2.2]
    ring
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

private lemma dodCellSurfTerm_add_left (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P) (u₁ u₂ w : DGFunction M r) :
    dodCellSurfTerm M dt P (u₁ + u₂) w =
      dodCellSurfTerm M dt P u₁ w + dodCellSurfTerm M dt P u₂ w := by
  simp only [dodCellSurfTerm_def, dodPairSurfTerm_add_left hP, Finset.sum_add_distrib]
  rw [faceCentralSum_add_left M c (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ)
      (fun γ u ↦ continuous_rightTrace M u γ) (fun γ w ↦ continuous_faceJump M w γ)
      (fun γ u₁ u₂ y ↦ by simp [leftTrace_def])
      (fun γ u₁ u₂ y ↦ by simp [rightTrace_def])]
  rw [faceCentralSum_add_left M c (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (bdry_mirror_cont' M (fun _ ↦ E))
      (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodCellSurfTerm_smul_left (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    {P : PropagationForms M r c E} (hP : IsBilinearPropForms M P)
    (a : ℝ) (u w : DGFunction M r) :
    dodCellSurfTerm M dt P (a • u) w = a * dodCellSurfTerm M dt P u w := by
  simp only [dodCellSurfTerm_def, dodPairSurfTerm_smul_left hP, ← Finset.mul_sum]
  rw [faceCentralSum_smul_left M c (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a u y ↦ by simp [leftTrace_def]) (fun γ a u y ↦ by simp [rightTrace_def])]
  rw [faceCentralSum_smul_left M c (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodCellSurfTerm_add_right (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    (P : PropagationForms M r c E) (u w₁ w₂ : DGFunction M r) :
    dodCellSurfTerm M dt P u (w₁ + w₂) =
      dodCellSurfTerm M dt P u w₁ + dodCellSurfTerm M dt P u w₂ := by
  simp only [dodCellSurfTerm_def, dodPairSurfTerm_add_right, Finset.sum_add_distrib]
  rw [faceCentralSum_add_right M c (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ)
      (fun γ u ↦ continuous_rightTrace M u γ) (fun γ w ↦ continuous_faceJump M w γ)
      (fun γ w₁ w₂ y ↦ by simp)]
  rw [faceCentralSum_add_right M c (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (bdry_mirror_cont' M (fun _ ↦ E))
      (fun _ _ ↦ continuous_evalPolyVec _) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodCellSurfTerm_smul_right (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    (P : PropagationForms M r c E) (a : ℝ) (u w : DGFunction M r) :
    dodCellSurfTerm M dt P u (a • w) = a * dodCellSurfTerm M dt P u w := by
  simp only [dodCellSurfTerm_def, dodPairSurfTerm_smul_right, ← Finset.mul_sum]
  rw [faceCentralSum_smul_right M c (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a w y ↦ by simp)]
  rw [faceCentralSum_smul_right M c (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y) (fun _ _ _ _ ↦ by simp)]
  ring

/-- Left additivity of `dodCentralStab`. -/
theorem dodCentralStab_add_left (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E))
    (u₁ u₂ w : DGFunction M r) :
    dodCentralStab M dt α P (u₁ + u₂) w =
      dodCentralStab M dt α P u₁ w + dodCentralStab M dt α P u₂ w := by
  rw [dodCentralStab_eq_sum, dodCentralStab_eq_sum, dodCentralStab_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [dodCellSurfTerm_add_left M dt (hP E hE)]
  simp only [dodCellVolTerm_def, dodPairVolTerm_add_left (hP E hE), Finset.sum_add_distrib]
  ring

/-- Left homogeneity of `dodCentralStab`. -/
theorem dodCentralStab_smul_left (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E))
    (a : ℝ) (u w : DGFunction M r) :
    dodCentralStab M dt α P (a • u) w = a * dodCentralStab M dt α P u w := by
  rw [dodCentralStab_eq_sum, dodCentralStab_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [dodCellSurfTerm_smul_left M dt (hP E hE)]
  simp only [dodCellVolTerm_def, dodPairVolTerm_smul_left (hP E hE), ← Finset.mul_sum]
  ring

/-- Right additivity of `dodCentralStab`. -/
theorem dodCentralStab_add_right (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E))
    (u w₁ w₂ : DGFunction M r) :
    dodCentralStab M dt α P u (w₁ + w₂) =
      dodCentralStab M dt α P u w₁ + dodCentralStab M dt α P u w₂ := by
  rw [dodCentralStab_eq_sum, dodCentralStab_eq_sum, dodCentralStab_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [dodCellSurfTerm_add_right M dt (P E)]
  simp only [dodCellVolTerm_def, dodPairVolTerm_add_right (hP E hE), Finset.sum_add_distrib]
  ring

/-- Right homogeneity of `dodCentralStab`. -/
theorem dodCentralStab_smul_right (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E))
    (a : ℝ) (u w : DGFunction M r) :
    dodCentralStab M dt α P u (a • w) = a * dodCentralStab M dt α P u w := by
  rw [dodCentralStab_eq_sum, dodCentralStab_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [dodCellSurfTerm_smul_right M dt (P E)]
  simp only [dodCellVolTerm_def, dodPairVolTerm_smul_right (hP E hE), ← Finset.mul_sum]
  ring

end CentralBilinearity

/-! ### 2. Global ODE Existence and Uniqueness on `V_h^r` -/

section GlobalExistence

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

private def toLpSubtypeEquiv (M : CutCellMesh Ω) (r : ℕ) :
    DGFunction M r ≃ₗᵢ[ℝ] LinearMap.range (toLpLinearMap M r) where
  toLinearEquiv := LinearEquiv.ofInjective (toLpLinearMap M r) (toLpLinearMap_injective M r)
  norm_map' _ := rfl

private def dgDualLinear {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (e : V ≃ₗᵢ[ℝ] U) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : U) : StrongDual ℝ U :=
  let Lx : U →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ -B (e.symm x) (e.symm y)
      map_add' := fun y₁ y₂ ↦ by
        have h1 := e.symm.map_add y₁ y₂
        rw [h1, (B (e.symm x)).map_add]
        ring
      map_smul' := fun a y ↦ by
        have h1 := e.symm.map_smul a y
        simp only [h1, (B (e.symm x)).map_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  ⟨Lx, Lx.continuous_of_finiteDimensional⟩

private def dgGenOp {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    (e : V ≃ₗᵢ[ℝ] U) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : U →L[ℝ] U :=
  let A_lin : U →ₗ[ℝ] U :=
    { toFun := fun x ↦ (InnerProductSpace.toDual ℝ U).symm (dgDualLinear e B x)
      map_add' := fun x₁ x₂ ↦ by
        have hphi : dgDualLinear e B (x₁ + x₂) =
            dgDualLinear e B x₁ + dgDualLinear e B x₂ := by
          refine ContinuousLinearMap.ext fun y ↦ ?_
          change -B (e.symm (x₁ + x₂)) (e.symm y) =
            -B (e.symm x₁) (e.symm y) + -B (e.symm x₂) (e.symm y)
          have h1 := e.symm.map_add x₁ x₂
          rw [h1, B.map_add, LinearMap.add_apply]
          ring
        rw [hphi, (InnerProductSpace.toDual ℝ U).symm.map_add]
      map_smul' := fun a x ↦ by
        have hphi : dgDualLinear e B (a • x) = a • dgDualLinear e B x := by
          refine ContinuousLinearMap.ext fun y ↦ ?_
          change -B (e.symm (a • x)) (e.symm y) = a * (-B (e.symm x) (e.symm y))
          have h1 := e.symm.map_smul a x
          simp only [h1, B.map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [hphi, (InnerProductSpace.toDual ℝ U).symm.map_smul, RingHom.id_apply] }
  ⟨A_lin, A_lin.continuous_of_finiteDimensional⟩

private lemma dgGenOp_inner {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    (e : V ≃ₗᵢ[ℝ] U) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : U) :
    ⟪dgGenOp e B x, y⟫ = -B (e.symm x) (e.symm y) := by
  change ⟪(InnerProductSpace.toDual ℝ U).symm (dgDualLinear e B x), y⟫ =
    -B (e.symm x) (e.symm y)
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := U),
    LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma existsUnique_ode_of_linearIsometryEquiv {V U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U]
    (e : V ≃ₗᵢ[ℝ] U) (innerV : V → V → ℝ)
    (hinner : ∀ x y : U, ⟪x, y⟫ = innerV (e.symm x) (e.symm y))
    (hinner_sub : ∀ x y z : V, innerV (x - y) z = innerV x z - innerV y z)
    (hinner_zero : ∀ x : V, innerV x x = 0 → x = 0)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₀ : V) :
    ∃! u : ℝ → V,
      Differentiable ℝ u ∧ u 0 = u₀ ∧ ∀ t w, innerV (deriv u t) w + B (u t) w = 0 := by
  let A : U →L[ℝ] U := dgGenOp e B
  let u : ℝ → V := fun t ↦ e.symm (NormedSpace.exp (t • A) (e u₀))
  have hy_deriv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) (e u₀))
        (A (NormedSpace.exp (t • A) (e u₀))) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (NormedSpace.exp (t • A) * A) t :=
      hasDerivAt_exp_smul_const A t
    have happ := hexp.clm_apply (hasDerivAt_const t (e u₀))
    have hcomm : Commute (NormedSpace.exp (t • A)) A :=
      ((Commute.refl A).smul_left t).exp_left
    have heq :
        (NormedSpace.exp (t • A) * A) (e u₀) + NormedSpace.exp (t • A) 0 =
          A (NormedSpace.exp (t • A) (e u₀)) := by
      rw [map_zero, add_zero, hcomm.eq]
      rfl
    rwa [heq] at happ
  have hu_deriv (t : ℝ) : HasDerivAt u (e.symm (A (e (u t)))) t := by
    have hcomp := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t (hy_deriv t)
    simpa [u, Function.comp_def] using hcomp
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_deriv t).differentiableAt
  have hu_zero : u 0 = u₀ := by
    simp [u, NormedSpace.exp_zero]
  have hu_ode : ∀ t w, innerV (deriv u t) w + B (u t) w = 0 := by
    intro t w
    have hw : innerV (e.symm (A (e (u t)))) w = ⟪A (e (u t)), e w⟫ := by
      rw [hinner, e.symm_apply_apply]
    rw [(hu_deriv t).deriv, hw, dgGenOp_inner, e.symm_apply_apply, e.symm_apply_apply]
    ring
  refine ⟨u, ⟨hu_diff, hu_zero, hu_ode⟩, fun v ⟨hv_diff, hv_zero, hv_ode⟩ ↦ ?_⟩
  have hderiv_v (t : ℝ) : deriv v t = e.symm (A (e (v t))) := by
    have h0 : innerV (deriv v t - e.symm (A (e (v t)))) (deriv v t - e.symm (A (e (v t)))) = 0 := by
      let z := deriv v t - e.symm (A (e (v t)))
      have h2 : innerV (e.symm (A (e (v t)))) z = -B (v t) z := by
        rw [← e.symm_apply_apply z, ← hinner, dgGenOp_inner, e.symm_apply_apply,
          e.symm_apply_apply]
      rw [hinner_sub, h2]
      linarith [hv_ode t z]
    exact sub_eq_zero.1 (hinner_zero _ h0)
  let y : ℝ → U := fun t ↦ e (v t)
  have hy_v (t : ℝ) : HasDerivAt y (A (y t)) t := by
    have hcomp : HasDerivAt y (e (deriv v t)) t :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hv_diff t).hasDerivAt
    rwa [hderiv_v t, e.apply_symm_apply] at hcomp
  let z : ℝ → U := fun t ↦ NormedSpace.exp ((-t) • A) (y t)
  have hz_deriv (t : ℝ) : HasDerivAt z 0 t := by
    have hexp0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
        (NormedSpace.exp ((-t) • A) * (-A)) t := by
      have h0 := hasDerivAt_exp_smul_const (-A) t
      have hfn : (fun s : ℝ ↦ NormedSpace.exp (s • (-A))) =
          fun s : ℝ ↦ NormedSpace.exp ((-s) • A) := by
        funext s; rw [smul_neg, neg_smul]
      have hval : NormedSpace.exp (t • (-A)) * (-A) = NormedSpace.exp ((-t) • A) * (-A) := by
        rw [smul_neg, neg_smul]
      rwa [hfn, hval] at h0
    have happ := hexp0.clm_apply (hy_v t)
    have hzero :
        (NormedSpace.exp ((-t) • A) * (-A)) (y t) + NormedSpace.exp ((-t) • A) (A (y t)) = 0 := by
      change NormedSpace.exp ((-t) • A) ((-A) (y t)) + NormedSpace.exp ((-t) • A) (A (y t)) = 0
      rw [neg_apply, map_neg, neg_add_cancel]
    rwa [hzero] at happ
  have hz_const : ∀ t : ℝ, z t = z 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hz_deriv s).differentiableAt)
      (fun s ↦ (hz_deriv s).deriv) t 0
  funext t
  have hzt := hz_const t
  have hz0 : z 0 = e u₀ := by
    simp [z, y, hv_zero, NormedSpace.exp_zero]
  rw [hz0] at hzt
  have hcancel : NormedSpace.exp (t • A) (z t) = y t := by
    have hball₁ :
        t • A ∈ Metric.eball (0 : U →L[ℝ] U) (NormedSpace.expSeries ℝ (U →L[ℝ] U)).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ (U →L[ℝ] U)).symm ▸ edist_lt_top _ _
    have hball₂ :
        (-t) • A ∈ Metric.eball (0 : U →L[ℝ] U) (NormedSpace.expSeries ℝ (U →L[ℝ] U)).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ (U →L[ℝ] U)).symm ▸ edist_lt_top _ _
    have heq := congrArg (fun T : U →L[ℝ] U ↦ T (y t))
      (NormedSpace.exp_add_of_commute_of_mem_ball
        ((Commute.refl A).smul_left t |>.smul_right (-t)) hball₁ hball₂)
    dsimp [z]
    change (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) (y t) = y t
    rw [← heq, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    rfl
  have hyt : y t = NormedSpace.exp (t • A) (e u₀) := by
    rw [← hcancel, hzt]
  calc v t = e.symm (y t) := (e.symm_apply_apply (v t)).symm
    _ = u t := by rw [hyt]

private lemma existsUnique_linearDG_ode (M : CutCellMesh Ω) {r : ℕ}
    (B : DGFunction M r →ₗ[ℝ] DGFunction M r →ₗ[ℝ] ℝ) (u₀ : DGFunction M r) :
    ∃! u : ℝ → DGFunction M r,
      Differentiable ℝ u ∧ u 0 = u₀ ∧ ∀ t w, l2Inner M (deriv u t) w + B (u t) w = 0 := by
  let U := LinearMap.range (toLpLinearMap M r)
  let e : DGFunction M r ≃ₗᵢ[ℝ] U := toLpSubtypeEquiv M r
  have : FiniteDimensional ℝ U := Module.Finite.equiv e.toLinearEquiv
  have : CompleteSpace U := (Submodule.isComplete_of_finiteDimensional U).completeSpace_coe
  have hinner (x y : U) : ⟪x, y⟫ = l2Inner M (e.symm x) (e.symm y) := by
    have hx : toLpLinearMap M r (e.symm x) = (x : Lp _ 2 (volume.restrict Ω)) :=
      congrArg Subtype.val (e.apply_symm_apply x)
    have hy : toLpLinearMap M r (e.symm y) = (y : Lp _ 2 (volume.restrict Ω)) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    rw [l2Inner_eq_lp_inner, hx, hy]
    rfl
  have hinner_sub (x y z : DGFunction M r) :
      l2Inner M (x - y) z = l2Inner M x z - l2Inner M y z := by
    rw [sub_eq_add_neg, l2Inner_add_left, ← neg_one_smul ℝ y, l2Inner_smul_left]
    ring
  have hinner_zero (x : DGFunction M r) (hx : l2Inner M x x = 0) : x = 0 :=
    (l2NormSq_eq_zero_iff M x).1 (by rw [l2NormSq_eq_l2Inner, hx])
  exact existsUnique_ode_of_linearIsometryEquiv e (l2Inner M) hinner hinner_sub hinner_zero B u₀

private def totalStabilizedBilin (M : CutCellMesh Ω) (r : ℕ) (c dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E)) (S : DiffusiveOp) :
    DGFunction M r →ₗ[ℝ] DGFunction M r →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun w ↦
        baseBilinearForm M c u w + dodCentralStab M dt α P u w +
          baseDissipationForm M S u w + dodDissStab M c dt α S u w
      map_add' := fun w₁ w₂ ↦ by
        rw [baseBilinearForm_add_right, dodCentralStab_add_right M dt α P hP,
          baseDissipationForm_add_right, dodDissStab_add_right]
        ring
      map_smul' := fun a w ↦ by
        rw [baseBilinearForm_smul_right, dodCentralStab_smul_right M dt α P hP,
          baseDissipationForm_smul_right, dodDissStab_smul_right,
          RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' u₁ u₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      baseBilinearForm_add_left, dodCentralStab_add_left M dt α P hP,
      baseDissipationForm_add_left, dodDissStab_add_left]
    ring
  map_smul' a u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, baseBilinearForm_smul_left, dodCentralStab_smul_left M dt α P hP,
      baseDissipationForm_smul_left, dodDissStab_smul_left]
    ring

private lemma totalStabilizedBilin_apply (M : CutCellMesh Ω) (r : ℕ) (c dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E)) (S : DiffusiveOp)
    (u w : DGFunction M r) :
    totalStabilizedBilin M r c dt α P hP S u w =
      baseBilinearForm M c u w + dodCentralStab M dt α P u w +
        baseDissipationForm M S u w + dodDissStab M c dt α S u w :=
  rfl

/-- Global existence and uniqueness of a DoD-stabilized semi-discrete DG solution
`IsStabilizedSemiDiscreteSolution M c dt α P S u` with arbitrary initial data `u 0 = u₀` whenever
`P` satisfies `IsBilinearPropForms` on `smallCells M α`. -/
theorem existsUnique_stabilizedSemiDiscreteSolution (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hP : ∀ E ∈ smallCells M α, IsBilinearPropForms M (P E)) (S : DiffusiveOp)
    (u₀ : DGFunction M r) :
    ∃! u : ℝ → DGFunction M r, IsStabilizedSemiDiscreteSolution M c dt α P S u ∧ u 0 = u₀ := by
  obtain ⟨u, ⟨hdiff, h0, hode⟩, huniq⟩ :=
    existsUnique_linearDG_ode M (totalStabilizedBilin M r c dt α P hP S) u₀
  refine ⟨u, ⟨(isStabilizedSemiDiscreteSolution_iff M c dt α P S u).2 ⟨hdiff, fun t w ↦ ?_⟩, h0⟩,
    fun v ⟨hv_sol, hv0⟩ ↦ ?_⟩
  · have h := hode t w
    rw [totalStabilizedBilin_apply] at h
    linarith
  · rw [isStabilizedSemiDiscreteSolution_iff] at hv_sol
    refine huniq v ⟨hv_sol.1, hv0, fun t w ↦ ?_⟩
    have h := hv_sol.2 t w
    rw [totalStabilizedBilin_apply]
    linarith

/-- Global existence and uniqueness of a stabilized semi-discrete solution for the canonical
propagation forms `canonicalDoDPropForms M r c` and arbitrary initial data `u₀ ∈ V_h^r`. -/
theorem existsUnique_stabilizedSemiDiscreteSolution_canonical (M : CutCellMesh Ω) {r : ℕ}
    (c dt α : ℝ) (S : DiffusiveOp) (u₀ : DGFunction M r) :
    ∃! u : ℝ → DGFunction M r,
      IsStabilizedSemiDiscreteSolution M c dt α (canonicalDoDPropForms M r c) S u ∧ u 0 = u₀ :=
  existsUnique_stabilizedSemiDiscreteSolution M c dt α (canonicalDoDPropForms M r c)
    (fun E _ ↦ isBilinearPropForms_canonicalDoDPropForms M r c E) S u₀

/-- Global existence and uniqueness of a base semi-discrete DG solution
`IsBaseSemiDiscreteSolution M c S u` with arbitrary initial data `u 0 = u₀`. -/
theorem existsUnique_baseSemiDiscreteSolution (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (S : DiffusiveOp) (u₀ : DGFunction M r) :
    ∃! u : ℝ → DGFunction M r, IsBaseSemiDiscreteSolution M c S u ∧ u 0 = u₀ := by
  let B : DGFunction M r →ₗ[ℝ] DGFunction M r →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun w ↦ baseBilinearForm M c u w + baseDissipationForm M S u w
          map_add' := fun w₁ w₂ ↦ by
            rw [baseBilinearForm_add_right, baseDissipationForm_add_right]; ring
          map_smul' := fun a w ↦ by
            rw [baseBilinearForm_smul_right, baseDissipationForm_smul_right,
              RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          baseBilinearForm_add_left, baseDissipationForm_add_left]
        ring
      map_smul' := fun a u ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, baseBilinearForm_smul_left, baseDissipationForm_smul_left]
        ring }
  have hB (u w : DGFunction M r) :
      B u w = baseBilinearForm M c u w + baseDissipationForm M S u w := rfl
  obtain ⟨u, ⟨hdiff, h0, hode⟩, huniq⟩ := existsUnique_linearDG_ode M B u₀
  refine ⟨u, ⟨(isBaseSemiDiscreteSolution_iff M c S u).2 ⟨hdiff, fun t w ↦ ?_⟩, h0⟩,
    fun v ⟨hv_sol, hv0⟩ ↦ ?_⟩
  · have h := hode t w
    rw [hB] at h
    linarith
  · rw [isBaseSemiDiscreteSolution_iff] at hv_sol
    refine huniq v ⟨hv_sol.1, hv0, fun t w ↦ ?_⟩
    have h := hv_sol.2 t w
    rw [hB]
    linarith

end GlobalExistence

/-! ### 3. Joint Intended-Domain Instantiation on `cutSquare4Mesh` -/

section IntendedDomainWitness

/-- Joint intended-domain witness for Theorem 1 on the four-cell polygonal cut-cell mesh
`cutSquare4Mesh` (`α = 1 / 10`, `dt = cutCellCFLBound r c 1`): for every polynomial degree `r : ℕ`
and sound speed `c > 0`, there exist nonzero semi-discrete solutions `uDiss` (Lax--Friedrichs
dissipation) and `uCons` (`S_n = 0`) satisfying all mesh, energy-preservation, reflection, boundary
dissipativity, and `η_E ∈ [0, 1]` hypotheses simultaneously, with strictly positive initial energy,
monotone energy decay `E_h(T) ≤ E_h(0)` (`T ≥ 0`) for `uDiss`, and exact energy conservation
`E_h(T) = E_h(0)` (`T : ℝ`) for `uCons`. -/
theorem joint_cutSquare4Mesh_energyTheorem_witness (r : ℕ) {c : ℝ} (hc : 0 < c) :
    let dt := cutCellCFLBound r c 1
    let P := canonicalDoDPropForms cutSquare4Mesh r c
    DoDMeshHypotheses cutSquare4Mesh (1 / 10) ∧
      (∀ E ∈ smallCells cutSquare4Mesh (1 / 10),
        IsEnergyPreserving cutSquare4Mesh (P E) ∧ IsReflecting cutSquare4Mesh (P E) ∧
          stabParam cutSquare4Mesh r c dt E ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ uDiss uCons : ℝ → DGFunction cutSquare4Mesh r,
        uDiss 0 ≠ 0 ∧ uCons 0 ≠ 0 ∧
          0 < discreteTotalEnergy cutSquare4Mesh (uDiss 0) ∧
          0 < discreteTotalEnergy cutSquare4Mesh (uCons 0) ∧
          IsStabilizedSemiDiscreteSolution cutSquare4Mesh c dt (1 / 10) P
            (laxFriedrichsOp c hc.le) uDiss ∧
          IsStabilizedSemiDiscreteSolution cutSquare4Mesh c dt (1 / 10) P
            zeroDiffusiveOp uCons ∧
          (∀ T : ℝ, 0 ≤ T →
            discreteTotalEnergy cutSquare4Mesh (uDiss T) ≤
              discreteTotalEnergy cutSquare4Mesh (uDiss 0)) ∧
          (∀ T : ℝ,
            discreteTotalEnergy cutSquare4Mesh (uCons T) =
              discreteTotalEnergy cutSquare4Mesh (uCons 0)) := by
  intro dt P
  have hMesh := dodMeshHypotheses_cutSquare4Mesh_one_tenth
  have hProps : ∀ E ∈ smallCells cutSquare4Mesh (1 / 10),
      IsEnergyPreserving cutSquare4Mesh (P E) ∧ IsReflecting cutSquare4Mesh (P E) ∧
        stabParam cutSquare4Mesh r c dt E ∈ Set.Icc (0 : ℝ) 1 := fun E hE ↦
    ⟨isEnergyPreserving_canonicalDoDPropForms cutSquare4Mesh r c E,
     isReflecting_canonicalDoDPropForms hMesh r c hE,
     stabParam_cutSquare4Mesh_at_cutCellCFL r hc E hE⟩
  let u₀ : DGFunction cutSquare4Mesh r :=
    fun E ↦ if E = 0 then constPolyVec (stateVec 1 0 0) else 0
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have heval := congrArg (fun f : DGFunction cutSquare4Mesh r ↦
      evalPolyVec (f 0) (gridPt (1 / 2) (1 / 2)) 0) h0
    simp [u₀] at heval
  have hE0_pos : 0 < discreteTotalEnergy cutSquare4Mesh u₀ := by
    refine lt_of_le_of_ne (discreteTotalEnergy_nonneg cutSquare4Mesh u₀) ?_
    intro h0
    exact hu₀_ne ((discreteTotalEnergy_eq_zero_iff cutSquare4Mesh u₀).1 h0.symm)
  obtain ⟨uDiss, ⟨hDiss_sol, hDiss_0⟩, -⟩ :=
    existsUnique_stabilizedSemiDiscreteSolution_canonical cutSquare4Mesh c dt (1 / 10)
      (laxFriedrichsOp c hc.le) u₀
  obtain ⟨uCons, ⟨hCons_sol, hCons_0⟩, -⟩ :=
    existsUnique_stabilizedSemiDiscreteSolution_canonical cutSquare4Mesh c dt (1 / 10)
      zeroDiffusiveOp u₀
  refine ⟨hMesh, hProps, uDiss, uCons, hDiss_0 ▸ hu₀_ne, hCons_0 ▸ hu₀_ne,
    hDiss_0 ▸ hE0_pos, hCons_0 ▸ hE0_pos, hDiss_sol, hCons_sol, ?_, ?_⟩
  · intro T hT
    exact discreteTotalEnergy_le_initial cutSquare4Mesh c dt (1 / 10) hMesh P
      (fun E hE ↦ (hProps E hE).1) (fun E hE ↦ (hProps E hE).2.1)
      (isBoundaryDissipative_laxFriedrichsOp c hc.le)
      (fun E hE ↦ (hProps E hE).2.2) hDiss_sol hT
  · intro T
    exact discreteTotalEnergy_eq_initial_of_zeroDiffusiveOp cutSquare4Mesh c dt (1 / 10) hMesh P
      (fun E hE ↦ (hProps E hE).1) (fun E hE ↦ (hProps E hE).2.1) hCons_sol T

end IntendedDomainWitness

end Papers.arxiv_2601_19877
