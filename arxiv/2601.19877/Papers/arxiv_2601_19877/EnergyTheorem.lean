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

public import Papers.arxiv_2601_19877.BenchmarksAndNorms
public import Papers.arxiv_2601_19877.CentralAndReflectingForms
public import Papers.arxiv_2601_19877.DissipationAndErrata

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Semi-Discrete Energy Stability and Exact Conservation (`eq: energy theorem`)

Formalizes Theorem 1 of Birke, Engwer, May, Petri, and Ranocha
(`arXiv:2601.19877v1`), establishing the semi-discrete energy identity, energy stability
$\frac{1}{2}\|u_h(T)\|_{L^2(\Omega)}^2 \le \frac{1}{2}\|u_h(0)\|_{L^2(\Omega)}^2$ for $T \ge 0$,
and exact energy conservation for $S_n = 0$ across all $T \in \mathbb{R}$, together with the
corresponding base-scheme energy theorems and bilinearity/continuity of the dissipative forms.

## Main declarations

* `Papers.arxiv_2601_19877.l2Inner_eq_lp_inner`,
  `Papers.arxiv_2601_19877.hasDerivAt_half_l2NormSq`
* `Papers.arxiv_2601_19877.baseDissipationForm_add_left`,
  `Papers.arxiv_2601_19877.baseDissipationForm_smul_left`,
  `Papers.arxiv_2601_19877.baseDissipationForm_add_right`,
  `Papers.arxiv_2601_19877.baseDissipationForm_smul_right`,
  `Papers.arxiv_2601_19877.dodDissStab_add_left`,
  `Papers.arxiv_2601_19877.dodDissStab_smul_left`,
  `Papers.arxiv_2601_19877.dodDissStab_add_right`,
  `Papers.arxiv_2601_19877.dodDissStab_smul_right`
* `Papers.arxiv_2601_19877.stabilizedEnergy_eq_initial_sub_integral`,
  `Papers.arxiv_2601_19877.stabilizedEnergy_le_initial`,
  `Papers.arxiv_2601_19877.stabilizedEnergy_eq_initial_of_zeroDiffusiveOp`,
  `Papers.arxiv_2601_19877.discreteTotalEnergy_le_initial`,
  `Papers.arxiv_2601_19877.discreteTotalEnergy_eq_initial_of_zeroDiffusiveOp`,
  `Papers.arxiv_2601_19877.stabilizedEnergy_canonical_laxFriedrichs_le_initial`,
  `Papers.arxiv_2601_19877.stabilizedEnergy_canonical_eq_initial_of_zeroDiffusiveOp`
* `Papers.arxiv_2601_19877.baseEnergy_eq_initial_sub_integral`,
  `Papers.arxiv_2601_19877.baseEnergy_le_initial`,
  `Papers.arxiv_2601_19877.baseEnergy_eq_initial_of_zeroDiffusiveOp`

## Source correspondence

* `main.tex`:
  - Section 2.1 (`\label{eq: base scheme}`, lines 293--296)
  - Section 4, Theorem 1 (`\label{eq: energy theorem}`, lines 1097--1122)
  - Section 5.4 (`E_h(t) = \|u_h(\cdot, t)\|_{L^2}`, line 1305)

## Formalization Notes

* Mirroring Lemma 2 (`README.md#formalization-notes` §2), Theorem 1 (`stabilizedEnergy_le_initial`)
  includes the
  two conditions used in Lemma 2 (`IsBoundaryDissipative S` and
  `stabParam M r c dt E ∈ Set.Icc 0 1` for `E ∈ smallCells M α`), both verified for
  Lax--Friedrichs dissipation on `cutSquare4Mesh` at `dt = cutCellCFLBound r c 1`.
  Exact energy conservation for `zeroDiffusiveOp` (`stabilizedEnergy_eq_initial_of_zeroDiffusiveOp`)
  holds for all `dt, T : ℝ` without either hypothesis.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. `L²(Ω)` Inner-Product Bridge and Energy Derivative on `DGFunction` -/

section L2Bridge

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- The `l2Inner M u v` integral agrees with the Mathlib `Lp` inner product of the canonical
embeddings `toLpLinearMap M r u` and `toLpLinearMap M r v`. -/
theorem l2Inner_eq_lp_inner (M : CutCellMesh Ω) {r : ℕ} (u v : DGFunction M r) :
    l2Inner M u v = ⟪toLpLinearMap M r u, toLpLinearMap M r v⟫ := by
  simp_rw [toLpLinearMap_apply]
  rw [MeasureTheory.L2.inner_def, l2Inner_def]
  have hae :
      (fun x ↦ ⟪((memLp_toL2Fun M u).toLp (toL2Fun M u)) x,
          ((memLp_toL2Fun M v).toLp (toL2Fun M v)) x⟫) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪toL2Fun M u x, toL2Fun M v x⟫ := by
    filter_upwards [(memLp_toL2Fun M u).coeFn_toLp,
      (memLp_toL2Fun M v).coeFn_toLp] with x hxu hxv
    rw [hxu, hxv]
  exact (integral_congr_ae hae).symm

private def toLpLinearIsometry (M : CutCellMesh Ω) (r : ℕ) :
    DGFunction M r →ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict Ω) where
  toLinearMap := toLpLinearMap M r
  norm_map' _ := rfl

private lemma finiteDimensional_dgFunction (M : CutCellMesh Ω) (r : ℕ) :
    FiniteDimensional ℝ (DGFunction M r) :=
  inferInstance

/-- Time derivative of half the squared `L²(Ω)` norm along a differentiable curve in
`DGFunction M r`: `d/dt (½ ‖u(t)‖_{L²}²) = ⟨u'(t), u(t)⟩_{L²}`. -/
theorem hasDerivAt_half_l2NormSq (M : CutCellMesh Ω) {r : ℕ}
    {u : ℝ → DGFunction M r} {u' : DGFunction M r} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * l2NormSq M (u s)) (l2Inner M u' (u t)) t := by
  have hderiv :
      HasDerivAt (fun s ↦ toLpLinearIsometry M r (u s)) (toLpLinearIsometry M r u') t :=
    (toLpLinearIsometry M r).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu
  have hnorm := hderiv.norm_sq.const_mul (1 / 2 : ℝ)
  have hfn : (fun s ↦ (1 / 2 : ℝ) * ‖toLpLinearIsometry M r (u s)‖ ^ 2) =
      fun s ↦ (1 / 2 : ℝ) * l2NormSq M (u s) := by
    funext s
    change (1 / 2 : ℝ) * ‖toLpLinearMap M r (u s)‖ ^ 2 = _
    rw [toLpLinearMap_apply, ← l2NormSq_eq_lp_norm_sq M (u s)]
  have hval :
      (1 / 2 : ℝ) * (2 * ⟪toLpLinearIsometry M r (u t), toLpLinearIsometry M r u'⟫) =
        l2Inner M u' (u t) := by
    change (1 / 2 : ℝ) * (2 * ⟪toLpLinearMap M r (u t), toLpLinearMap M r u'⟫) = _
    rw [real_inner_comm, ← l2Inner_eq_lp_inner M u' (u t)]
    ring
  rwa [hfn, hval] at hnorm

end L2Bridge

/-! ### 2. Bilinearity and Continuity of Dissipative Forms -/

section DissipationBilinearity

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

private lemma integrableOn_face_cont (M : CutCellMesh Ω) (γ : M.Face)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.face γ) μHE[1] :=
  let ⟨_, hC⟩ := (M.isCompact_face γ).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top γ).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face γ)).mono hC)

private lemma faceDiffusive_integrableOn (M : CutCellMesh Ω) (S : DiffusiveOp) (γ : M.Face)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    IntegrableOn (fun y ↦ ⟪S.eval (M.faceNormal γ) (f₁ y) (f₂ y), g y⟫) (M.face γ) μHE[1] :=
  integrableOn_face_cont M γ
    ((continuous_diffusiveOp_eval S (M.faceNormal γ) hf₁ hf₂).inner hg)

private lemma faceDiffSum_add_left (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hL_cont : ∀ γ u, Continuous (L γ u)) (hR_cont : ∀ γ u, Continuous (R γ u))
    (hK_cont : ∀ γ w, Continuous (K γ w))
    (hL_add : ∀ γ u₁ u₂ y, L γ (u₁ + u₂) y = L γ u₁ y + L γ u₂ y)
    (hR_add : ∀ γ u₁ u₂ y, R γ (u₁ + u₂) y = R γ u₁ y + R γ u₂ y)
    (u₁ u₂ w : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (L γ (u₁ + u₂) y) (R γ (u₁ + u₂) y), K γ w y⟫ ∂μHE[1]) =
      (∑ γ ∈ F, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (L γ u₁ y) (R γ u₁ y), K γ w y⟫ ∂μHE[1]) +
        ∑ γ ∈ F, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (L γ u₂ y) (R γ u₂ y), K γ w y⟫ ∂μHE[1] := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪S.eval (M.faceNormal γ) (L γ (u₁ + u₂) y) (R γ (u₁ + u₂) y), K γ w y⟫) =
        fun y ↦
          ⟪S.eval (M.faceNormal γ) (L γ u₁ y) (R γ u₁ y), K γ w y⟫ +
            ⟪S.eval (M.faceNormal γ) (L γ u₂ y) (R γ u₂ y), K γ w y⟫ := by
    funext y
    simp only [hL_add, hR_add, DiffusiveOp.eval_add, inner_add_left]
  rw [hpt]
  exact integral_add
    (faceDiffusive_integrableOn M S γ (hL_cont γ u₁) (hR_cont γ u₁) (hK_cont γ w))
    (faceDiffusive_integrableOn M S γ (hL_cont γ u₂) (hR_cont γ u₂) (hK_cont γ w))

private lemma faceDiffSum_smul_left (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hL_smul : ∀ γ (a : ℝ) u y, L γ (a • u) y = a • L γ u y)
    (hR_smul : ∀ γ (a : ℝ) u y, R γ (a • u) y = a • R γ u y)
    (a : ℝ) (u w : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (L γ (a • u) y) (R γ (a • u) y), K γ w y⟫ ∂μHE[1]) =
      a * ∑ γ ∈ F, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w y⟫ ∂μHE[1] := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪S.eval (M.faceNormal γ) (L γ (a • u) y) (R γ (a • u) y), K γ w y⟫) =
        fun y ↦ a * ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w y⟫ := by
    funext y
    simp only [hL_smul, hR_smul, DiffusiveOp.eval_smul, real_inner_smul_left]
  rw [hpt, integral_const_mul]

private lemma faceDiffSum_add_right (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hL_cont : ∀ γ u, Continuous (L γ u)) (hR_cont : ∀ γ u, Continuous (R γ u))
    (hK_cont : ∀ γ w, Continuous (K γ w))
    (hK_add : ∀ γ w₁ w₂ y, K γ (w₁ + w₂) y = K γ w₁ y + K γ w₂ y)
    (u w₁ w₂ : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ (w₁ + w₂) y⟫ ∂μHE[1]) =
      (∑ γ ∈ F, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w₁ y⟫ ∂μHE[1]) +
        ∑ γ ∈ F, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w₂ y⟫ ∂μHE[1] := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ (w₁ + w₂) y⟫) =
        fun y ↦
          ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w₁ y⟫ +
            ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w₂ y⟫ := by
    funext y
    simp only [hK_add, inner_add_right]
  rw [hpt]
  exact integral_add
    (faceDiffusive_integrableOn M S γ (hL_cont γ u) (hR_cont γ u) (hK_cont γ w₁))
    (faceDiffusive_integrableOn M S γ (hL_cont γ u) (hR_cont γ u) (hK_cont γ w₂))

private lemma faceDiffSum_smul_right (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (F : Finset M.Face)
    (L R K : M.Face → DGFunction M r → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hK_smul : ∀ γ (a : ℝ) w y, K γ (a • w) y = a • K γ w y)
    (a : ℝ) (u w : DGFunction M r) :
    (∑ γ ∈ F, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ (a • w) y⟫ ∂μHE[1]) =
      a * ∑ γ ∈ F, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w y⟫ ∂μHE[1] := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpt :
      (fun y ↦ ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ (a • w) y⟫) =
        fun y ↦ a * ⟪S.eval (M.faceNormal γ) (L γ u y) (R γ u y), K γ w y⟫ := by
    funext y
    simp only [hK_smul, real_inner_smul_right]
  rw [hpt, integral_const_mul]

private lemma bdry_mirror_cont (M : CutCellMesh Ω) {r : ℕ} (cellOf : M.Face → M.Cell)
    (γ : M.Face) (u : DGFunction M r) :
    Continuous fun y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (cellOf γ)) y) :=
  (mirrorState (M.faceNormal γ)).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec _)

/-- Left additivity of `baseDissipationForm`. -/
theorem baseDissipationForm_add_left (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (u₁ u₂ w : DGFunction M r) :
    baseDissipationForm M S (u₁ + u₂) w =
      baseDissipationForm M S u₁ w + baseDissipationForm M S u₂ w := by
  rw [baseDissipationForm_def, baseDissipationForm_def, baseDissipationForm_def]
  rw [faceDiffSum_add_left M S M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ) (fun γ u ↦ continuous_rightTrace M u γ)
      (fun γ w ↦ continuous_faceJump M w γ)
      (fun γ u₁ u₂ y ↦ by simp [leftTrace_def])
      (fun γ u₁ u₂ y ↦ by simp [rightTrace_def])]
  rw [faceDiffSum_add_left M S M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ u ↦ continuous_evalPolyVec _) (bdry_mirror_cont M M.extCell)
      (fun γ w ↦ continuous_evalPolyVec _)
      (fun γ u₁ u₂ y ↦ by simp) (fun γ u₁ u₂ y ↦ by simp)]
  ring

/-- Left homogeneity of `baseDissipationForm`. -/
theorem baseDissipationForm_smul_left (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (a : ℝ) (u w : DGFunction M r) :
    baseDissipationForm M S (a • u) w = a * baseDissipationForm M S u w := by
  rw [baseDissipationForm_def, baseDissipationForm_def]
  rw [faceDiffSum_smul_left M S M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a u y ↦ by simp [leftTrace_def]) (fun γ a u y ↦ by simp [rightTrace_def])]
  rw [faceDiffSum_smul_left M S M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ a u y ↦ by simp) (fun γ a u y ↦ by simp)]
  ring

/-- Right additivity of `baseDissipationForm`. -/
theorem baseDissipationForm_add_right (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (u w₁ w₂ : DGFunction M r) :
    baseDissipationForm M S u (w₁ + w₂) =
      baseDissipationForm M S u w₁ + baseDissipationForm M S u w₂ := by
  rw [baseDissipationForm_def, baseDissipationForm_def, baseDissipationForm_def]
  rw [faceDiffSum_add_right M S M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ) (fun γ u ↦ continuous_rightTrace M u γ)
      (fun γ w ↦ continuous_faceJump M w γ) (fun γ w₁ w₂ y ↦ by simp)]
  rw [faceDiffSum_add_right M S M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ u ↦ continuous_evalPolyVec _) (bdry_mirror_cont M M.extCell)
      (fun γ w ↦ continuous_evalPolyVec _) (fun γ w₁ w₂ y ↦ by simp)]
  ring

/-- Right homogeneity of `baseDissipationForm`. -/
theorem baseDissipationForm_smul_right (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (a : ℝ) (u w : DGFunction M r) :
    baseDissipationForm M S u (a • w) = a * baseDissipationForm M S u w := by
  rw [baseDissipationForm_def, baseDissipationForm_def]
  rw [faceDiffSum_smul_right M S M.intFaces (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a w y ↦ by simp)]
  rw [faceDiffSum_smul_right M S M.extFaces
      (fun γ u y ↦ evalPolyVec (u (M.extCell γ)) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u (M.extCell γ)) y))
      (fun γ w y ↦ evalPolyVec (w (M.extCell γ)) y)
      (fun γ a w y ↦ by simp)]
  ring

private lemma dodPairDissTerm_add_left (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (u₁ u₂ w : DGFunction M r) :
    dodPairDissTerm M S E i j (u₁ + u₂) w =
      dodPairDissTerm M S E i j u₁ w + dodPairDissTerm M S E i j u₂ w := by
  rw [dodPairDissTerm_def, dodPairDissTerm_def, dodPairDissTerm_def]
  dsimp only
  rw [faceDiffSum_add_left M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .first w - unifiedExtOp M E i j .second w) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  rw [faceDiffSum_add_left M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .second w - unifiedExtOp M E i j .first w) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodPairDissTerm_smul_left (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (a : ℝ) (u w : DGFunction M r) :
    dodPairDissTerm M S E i j (a • u) w = a * dodPairDissTerm M S E i j u w := by
  rw [dodPairDissTerm_def, dodPairDissTerm_def]
  dsimp only
  rw [faceDiffSum_smul_left M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .first w - unifiedExtOp M E i j .second w) y)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  rw [faceDiffSum_smul_left M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .second w - unifiedExtOp M E i j .first w) y)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodPairDissTerm_add_right (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (E : M.Cell) (i j : Fin (M.faceCount E)) (u w₁ w₂ : DGFunction M r) :
    dodPairDissTerm M S E i j u (w₁ + w₂) =
      dodPairDissTerm M S E i j u w₁ + dodPairDissTerm M S E i j u w₂ := by
  rw [dodPairDissTerm_def, dodPairDissTerm_def, dodPairDissTerm_def]
  dsimp only
  rw [faceDiffSum_add_right M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .first w - unifiedExtOp M E i j .second w) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ w₁ w₂ y ↦ by simp [evalPolyVec_sub]; abel)]
  rw [faceDiffSum_add_right M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .second w - unifiedExtOp M E i j .first w) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ w₁ w₂ y ↦ by simp [evalPolyVec_sub]; abel)]
  ring

private lemma dodPairDissTerm_smul_right (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (E : M.Cell) (i j : Fin (M.faceCount E)) (a : ℝ) (u w : DGFunction M r) :
    dodPairDissTerm M S E i j u (a • w) = a * dodPairDissTerm M S E i j u w := by
  rw [dodPairDissTerm_def, dodPairDissTerm_def]
  dsimp only
  rw [faceDiffSum_smul_right M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .first w - unifiedExtOp M E i j .second w) y)
      (fun _ a w y ↦ by simp [← smul_sub])]
  rw [faceDiffSum_smul_right M S (M.cellFaces E)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .second u) y)
      (fun _ u y ↦ evalPolyVec (unifiedExtOp M E i j .first u) y)
      (fun _ w y ↦ evalPolyVec (unifiedExtOp M E i j .second w - unifiedExtOp M E i j .first w) y)
      (fun _ a w y ↦ by simp [← smul_sub])]
  ring

private lemma dodCellDissTerm_add_left (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ) (S : DiffusiveOp)
    (E : M.Cell) (u₁ u₂ w : DGFunction M r) :
    dodCellDissTerm M c dt S E (u₁ + u₂) w =
      dodCellDissTerm M c dt S E u₁ w + dodCellDissTerm M c dt S E u₂ w := by
  simp only [dodCellDissTerm_def, dodPairDissTerm_add_left, Finset.sum_add_distrib]
  rw [faceDiffSum_add_left M S (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ) (fun γ u ↦ continuous_rightTrace M u γ)
      (fun γ w ↦ continuous_faceJump M w γ)
      (fun γ u₁ u₂ y ↦ by simp [leftTrace_def])
      (fun γ u₁ u₂ y ↦ by simp [rightTrace_def])]
  rw [faceDiffSum_add_left M S (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (bdry_mirror_cont M (fun _ ↦ E))
      (fun _ _ ↦ continuous_evalPolyVec _)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodCellDissTerm_smul_left (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ) (S : DiffusiveOp)
    (E : M.Cell) (a : ℝ) (u w : DGFunction M r) :
    dodCellDissTerm M c dt S E (a • u) w = a * dodCellDissTerm M c dt S E u w := by
  simp only [dodCellDissTerm_def, dodPairDissTerm_smul_left, ← Finset.mul_sum]
  rw [faceDiffSum_smul_left M S (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a u y ↦ by simp [leftTrace_def]) (fun γ a u y ↦ by simp [rightTrace_def])]
  rw [faceDiffSum_smul_left M S (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodCellDissTerm_add_right (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ) (S : DiffusiveOp)
    (E : M.Cell) (u w₁ w₂ : DGFunction M r) :
    dodCellDissTerm M c dt S E u (w₁ + w₂) =
      dodCellDissTerm M c dt S E u w₁ + dodCellDissTerm M c dt S E u w₂ := by
  simp only [dodCellDissTerm_def, dodPairDissTerm_add_right, Finset.sum_add_distrib]
  rw [faceDiffSum_add_right M S (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ u ↦ continuous_leftTrace M u γ) (fun γ u ↦ continuous_rightTrace M u γ)
      (fun γ w ↦ continuous_faceJump M w γ) (fun γ w₁ w₂ y ↦ by simp)]
  rw [faceDiffSum_add_right M S (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ ↦ continuous_evalPolyVec _) (bdry_mirror_cont M (fun _ ↦ E))
      (fun _ _ ↦ continuous_evalPolyVec _) (fun _ _ _ _ ↦ by simp)]
  ring

private lemma dodCellDissTerm_smul_right (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ) (S : DiffusiveOp)
    (E : M.Cell) (a : ℝ) (u w : DGFunction M r) :
    dodCellDissTerm M c dt S E u (a • w) = a * dodCellDissTerm M c dt S E u w := by
  simp only [dodCellDissTerm_def, dodPairDissTerm_smul_right, ← Finset.mul_sum]
  rw [faceDiffSum_smul_right M S (M.intCellFaces E) (fun γ u ↦ leftTrace M u γ)
      (fun γ u ↦ rightTrace M u γ) (fun γ w ↦ faceJump M w γ)
      (fun γ a w y ↦ by simp)]
  rw [faceDiffSum_smul_right M S (M.extCellFaces E)
      (fun _ u y ↦ evalPolyVec (u E) y)
      (fun γ u y ↦ mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))
      (fun _ w y ↦ evalPolyVec (w E) y)
      (fun _ _ _ _ ↦ by simp)]
  ring

/-- Left additivity of `dodDissStab`. -/
theorem dodDissStab_add_left (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ) (S : DiffusiveOp)
    (u₁ u₂ w : DGFunction M r) :
    dodDissStab M c dt α S (u₁ + u₂) w =
      dodDissStab M c dt α S u₁ w + dodDissStab M c dt α S u₂ w := by
  simp only [dodDissStab_def, dodCellDissTerm_add_left, Finset.sum_add_distrib]

/-- Left homogeneity of `dodDissStab`. -/
theorem dodDissStab_smul_left (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ) (S : DiffusiveOp)
    (a : ℝ) (u w : DGFunction M r) :
    dodDissStab M c dt α S (a • u) w = a * dodDissStab M c dt α S u w := by
  simp only [dodDissStab_def, dodCellDissTerm_smul_left, ← Finset.mul_sum]

/-- Right additivity of `dodDissStab`. -/
theorem dodDissStab_add_right (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ) (S : DiffusiveOp)
    (u w₁ w₂ : DGFunction M r) :
    dodDissStab M c dt α S u (w₁ + w₂) =
      dodDissStab M c dt α S u w₁ + dodDissStab M c dt α S u w₂ := by
  simp only [dodDissStab_def, dodCellDissTerm_add_right, Finset.sum_add_distrib]

/-- Right homogeneity of `dodDissStab`. -/
theorem dodDissStab_smul_right (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ) (S : DiffusiveOp)
    (a : ℝ) (u w : DGFunction M r) :
    dodDissStab M c dt α S u (a • w) = a * dodDissStab M c dt α S u w := by
  simp only [dodDissStab_def, dodCellDissTerm_smul_right, ← Finset.mul_sum]

private def baseDissipationBilin (M : CutCellMesh Ω) (r : ℕ) (S : DiffusiveOp) :
    DGFunction M r →ₗ[ℝ] DGFunction M r →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun w ↦ baseDissipationForm M S u w
      map_add' := baseDissipationForm_add_right M S u
      map_smul' := fun a w ↦ by
        rw [baseDissipationForm_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' u₁ u₂ := by ext w; exact baseDissipationForm_add_left M S u₁ u₂ w
  map_smul' a u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, baseDissipationForm_smul_left]

private def dodDissStabBilin (M : CutCellMesh Ω) (r : ℕ) (c dt α : ℝ) (S : DiffusiveOp) :
    DGFunction M r →ₗ[ℝ] DGFunction M r →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun w ↦ dodDissStab M c dt α S u w
      map_add' := dodDissStab_add_right M c dt α S u
      map_smul' := fun a w ↦ by
        rw [dodDissStab_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' u₁ u₂ := by ext w; exact dodDissStab_add_left M c dt α S u₁ u₂ w
  map_smul' a u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, dodDissStab_smul_left]

private lemma continuous_diag_of_bilinear (M : CutCellMesh Ω) {r : ℕ}
    (B : DGFunction M r →ₗ[ℝ] DGFunction M r →ₗ[ℝ] ℝ) :
    Continuous fun w : DGFunction M r ↦ B w w := by
  have hfin : FiniteDimensional ℝ (DGFunction M r) := finiteDimensional_dgFunction M r
  let f : DGFunction M r →ₗ[ℝ] (DGFunction M r →L[ℝ] ℝ) :=
    { toFun := fun u ↦ ⟨B u, (B u).continuous_of_finiteDimensional⟩
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun a u ↦ by ext v; simp }
  let F : DGFunction M r →L[ℝ] (DGFunction M r →L[ℝ] ℝ) :=
    ⟨f, f.continuous_of_finiteDimensional⟩
  exact F.continuous.clm_apply continuous_id

private lemma continuous_totalDissipation_diag (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (S : DiffusiveOp) {u : ℝ → DGFunction M r} (hu : Continuous u) :
    Continuous fun t ↦ baseDissipationForm M S (u t) (u t) + dodDissStab M c dt α S (u t) (u t) :=
  ((continuous_diag_of_bilinear M
      (baseDissipationBilin M r S + dodDissStabBilin M r c dt α S)).comp hu)

private lemma continuous_baseDissipation_diag (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    {u : ℝ → DGFunction M r} (hu : Continuous u) :
    Continuous fun t ↦ baseDissipationForm M S (u t) (u t) :=
  (continuous_diag_of_bilinear M (baseDissipationBilin M r S)).comp hu

end DissipationBilinearity

/-! ### 3. Semi-Discrete Energy Identity and Theorem 1 (`eq: energy theorem`) -/

section EnergyTheorems

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Integral energy balance identity for any DoD-stabilized semi-discrete solution using
energy-preserving and reflecting propagation forms:
`(1 / 2) ‖u(T)‖_{L²}² = (1 / 2) ‖u(0)‖_{L²}² - ∫₀^T (s_h(u(t), u(t)) + J_h^s(u(t), u(t))) dt`.
-/
theorem stabilizedEnergy_eq_initial_sub_integral (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (hMesh : DoDMeshHypotheses M α) (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hEP : ∀ E ∈ smallCells M α, IsEnergyPreserving M (P E))
    (hRefl : ∀ E ∈ smallCells M α, IsReflecting M (P E)) (S : DiffusiveOp)
    {u : ℝ → DGFunction M r} (hSol : IsStabilizedSemiDiscreteSolution M c dt α P S u) (T : ℝ) :
    (1 / 2 : ℝ) * l2NormSq M (u T) = (1 / 2 : ℝ) * l2NormSq M (u 0) -
      ∫ t in (0 : ℝ)..T,
        (baseDissipationForm M S (u t) (u t) + dodDissStab M c dt α S (u t) (u t)) := by
  rw [isStabilizedSemiDiscreteSolution_iff] at hSol
  obtain ⟨hdiff, hscheme⟩ := hSol
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * l2NormSq M (u s))
        (-(baseDissipationForm M S (u t) (u t) + dodDissStab M c dt α S (u t) (u t))) t := by
    intro t
    have hd := hasDerivAt_half_l2NormSq M (hdiff t).hasDerivAt
    have heq := hscheme t (u t)
    rw [baseBilinearForm_self_eq_zero M c (u t),
      dodCentralStab_self_eq_zero M dt α hMesh P hEP hRefl (u t)] at heq
    have hval : l2Inner M (deriv u t) (u t) =
        -(baseDissipationForm M S (u t) (u t) + dodDissStab M c dt α S (u t) (u t)) := by
      linarith
    rwa [hval] at hd
  have hint :
      IntervalIntegrable
        (fun t ↦ -(baseDissipationForm M S (u t) (u t) + dodDissStab M c dt α S (u t) (u t)))
        volume 0 T :=
    (continuous_totalDissipation_diag M c dt α S hdiff.continuous).neg.intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Theorem 1: for any `T ≥ 0`, DoD mesh satisfying
`DoDMeshHypotheses M α`, energy-preserving and reflecting propagation forms, reflecting-wall
boundary-dissipative operator `S`, and stabilization parameters `η_E(Δt) ∈ [0, 1]` on small
cells, the semi-discrete `L²` energy is nonincreasing:
`(1 / 2) ‖u_h(T)‖_{L²(Ω)}² ≤ (1 / 2) ‖u_h(0)‖_{L²(Ω)}²`. -/
theorem stabilizedEnergy_le_initial (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (hMesh : DoDMeshHypotheses M α) (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hEP : ∀ E ∈ smallCells M α, IsEnergyPreserving M (P E))
    (hRefl : ∀ E ∈ smallCells M α, IsReflecting M (P E)) {S : DiffusiveOp}
    (hBdry : IsBoundaryDissipative S)
    (hEta : ∀ E ∈ smallCells M α, stabParam M r c dt E ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ → DGFunction M r} (hSol : IsStabilizedSemiDiscreteSolution M c dt α P S u)
    {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * l2NormSq M (u T) ≤ (1 / 2 : ℝ) * l2NormSq M (u 0) := by
  rw [stabilizedEnergy_eq_initial_sub_integral M c dt α hMesh P hEP hRefl S hSol T]
  have hint_nn :
      0 ≤ ∫ t in (0 : ℝ)..T,
        (baseDissipationForm M S (u t) (u t) + dodDissStab M c dt α S (u t) (u t)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      dodTotalDissipation_self_nonneg M c dt α hMesh hBdry hEta (u t)
  linarith

/-- Theorem 1 equality case (`\label{eq: energy theorem}`, `S_n = 0`): without added numerical
dissipation (`zeroDiffusiveOp`), exact energy conservation
`(1 / 2) ‖u_h(T)‖_{L²(Ω)}² = (1 / 2) ‖u_h(0)‖_{L²(Ω)}²` holds for every `T : ℝ` and `dt : ℝ`
without requiring any bound on `η_E(Δt)`. -/
theorem stabilizedEnergy_eq_initial_of_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ}
    (c dt α : ℝ) (hMesh : DoDMeshHypotheses M α)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hEP : ∀ E ∈ smallCells M α, IsEnergyPreserving M (P E))
    (hRefl : ∀ E ∈ smallCells M α, IsReflecting M (P E)) {u : ℝ → DGFunction M r}
    (hSol : IsStabilizedSemiDiscreteSolution M c dt α P zeroDiffusiveOp u) (T : ℝ) :
    (1 / 2 : ℝ) * l2NormSq M (u T) = (1 / 2 : ℝ) * l2NormSq M (u 0) := by
  have heq := stabilizedEnergy_eq_initial_sub_integral M c dt α hMesh P hEP hRefl
    zeroDiffusiveOp hSol T
  simp only [baseDissipationForm_zeroDiffusiveOp, dodDissStab_zeroDiffusiveOp, add_zero,
    intervalIntegral.integral_zero, sub_zero] at heq
  exact heq

/-- Discrete total energy stability `E_h(T) ≤ E_h(0)` for `T ≥ 0` under Theorem 1 hypotheses. -/
theorem discreteTotalEnergy_le_initial (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (hMesh : DoDMeshHypotheses M α) (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hEP : ∀ E ∈ smallCells M α, IsEnergyPreserving M (P E))
    (hRefl : ∀ E ∈ smallCells M α, IsReflecting M (P E)) {S : DiffusiveOp}
    (hBdry : IsBoundaryDissipative S)
    (hEta : ∀ E ∈ smallCells M α, stabParam M r c dt E ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ → DGFunction M r} (hSol : IsStabilizedSemiDiscreteSolution M c dt α P S u)
    {T : ℝ} (hT : 0 ≤ T) :
    discreteTotalEnergy M (u T) ≤ discreteTotalEnergy M (u 0) := by
  rw [discreteTotalEnergy_def, discreteTotalEnergy_def]
  have hle := stabilizedEnergy_le_initial M c dt α hMesh P hEP hRefl hBdry hEta hSol hT
  exact Real.sqrt_le_sqrt (by linarith)

/-- Exact discrete total energy conservation `E_h(T) = E_h(0)` for all `T : ℝ` when `S_n = 0`. -/
theorem discreteTotalEnergy_eq_initial_of_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ}
    (c dt α : ℝ) (hMesh : DoDMeshHypotheses M α)
    (P : ∀ E : M.Cell, PropagationForms M r c E)
    (hEP : ∀ E ∈ smallCells M α, IsEnergyPreserving M (P E))
    (hRefl : ∀ E ∈ smallCells M α, IsReflecting M (P E)) {u : ℝ → DGFunction M r}
    (hSol : IsStabilizedSemiDiscreteSolution M c dt α P zeroDiffusiveOp u) (T : ℝ) :
    discreteTotalEnergy M (u T) = discreteTotalEnergy M (u 0) := by
  rw [discreteTotalEnergy_def, discreteTotalEnergy_def]
  have heq := stabilizedEnergy_eq_initial_of_zeroDiffusiveOp M c dt α hMesh P hEP hRefl hSol T
  rw [show l2NormSq M (u T) = l2NormSq M (u 0) by linarith]

/-- Specialization of Theorem 1 to canonical propagation forms `canonicalDoDPropForms M r c` and
Lax--Friedrichs dissipation `laxFriedrichsOp c hc` (`0 ≤ c`). -/
theorem stabilizedEnergy_canonical_laxFriedrichs_le_initial (M : CutCellMesh Ω) {r : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (dt α : ℝ) (hMesh : DoDMeshHypotheses M α)
    (hEta : ∀ E ∈ smallCells M α, stabParam M r c dt E ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ → DGFunction M r}
    (hSol : IsStabilizedSemiDiscreteSolution M c dt α (canonicalDoDPropForms M r c)
      (laxFriedrichsOp c hc) u)
    {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * l2NormSq M (u T) ≤ (1 / 2 : ℝ) * l2NormSq M (u 0) :=
  stabilizedEnergy_le_initial M c dt α hMesh (canonicalDoDPropForms M r c)
    (fun E _ ↦ isEnergyPreserving_canonicalDoDPropForms M r c E)
    (fun _ hE ↦ isReflecting_canonicalDoDPropForms hMesh r c hE)
    (isBoundaryDissipative_laxFriedrichsOp c hc) hEta hSol hT

/-- Specialization of Theorem 1 exact conservation to `canonicalDoDPropForms M r c` and
`zeroDiffusiveOp` (`S_n = 0`). -/
theorem stabilizedEnergy_canonical_eq_initial_of_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ}
    (c dt α : ℝ) (hMesh : DoDMeshHypotheses M α) {u : ℝ → DGFunction M r}
    (hSol : IsStabilizedSemiDiscreteSolution M c dt α (canonicalDoDPropForms M r c)
      zeroDiffusiveOp u) (T : ℝ) :
    (1 / 2 : ℝ) * l2NormSq M (u T) = (1 / 2 : ℝ) * l2NormSq M (u 0) :=
  stabilizedEnergy_eq_initial_of_zeroDiffusiveOp M c dt α hMesh (canonicalDoDPropForms M r c)
    (fun E _ ↦ isEnergyPreserving_canonicalDoDPropForms M r c E)
    (fun _ hE ↦ isReflecting_canonicalDoDPropForms hMesh r c hE) hSol T

/-- Integral energy balance identity for the underlying base DG scheme (`eq: base scheme`). -/
theorem baseEnergy_eq_initial_sub_integral (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    (S : DiffusiveOp) {u : ℝ → DGFunction M r}
    (hSol : IsBaseSemiDiscreteSolution M c S u) (T : ℝ) :
    (1 / 2 : ℝ) * l2NormSq M (u T) = (1 / 2 : ℝ) * l2NormSq M (u 0) -
      ∫ t in (0 : ℝ)..T, baseDissipationForm M S (u t) (u t) := by
  rw [isBaseSemiDiscreteSolution_iff] at hSol
  obtain ⟨hdiff, hscheme⟩ := hSol
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * l2NormSq M (u s))
        (-(baseDissipationForm M S (u t) (u t))) t := by
    intro t
    have hd := hasDerivAt_half_l2NormSq M (hdiff t).hasDerivAt
    have heq := hscheme t (u t)
    rw [baseBilinearForm_self_eq_zero M c (u t)] at heq
    have hval : l2Inner M (deriv u t) (u t) = -(baseDissipationForm M S (u t) (u t)) := by
      linarith
    rwa [hval] at hd
  have hint :
      IntervalIntegrable (fun t ↦ -(baseDissipationForm M S (u t) (u t))) volume 0 T :=
    (continuous_baseDissipation_diag M S hdiff.continuous).neg.intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Energy stability `(1 / 2) ‖u_h(T)‖_{L²}² ≤ (1 / 2) ‖u_h(0)‖_{L²}²` (`T ≥ 0`) for the base
DG scheme under `IsBoundaryDissipative S`. -/
theorem baseEnergy_le_initial (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) {S : DiffusiveOp}
    (hBdry : IsBoundaryDissipative S) {u : ℝ → DGFunction M r}
    (hSol : IsBaseSemiDiscreteSolution M c S u) {T : ℝ} (hT : 0 ≤ T) :
    (1 / 2 : ℝ) * l2NormSq M (u T) ≤ (1 / 2 : ℝ) * l2NormSq M (u 0) := by
  rw [baseEnergy_eq_initial_sub_integral M c S hSol T]
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, baseDissipationForm M S (u t) (u t) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ baseDissipationForm_self_nonneg M hBdry (u t)
  linarith

/-- Exact energy conservation for the base DG scheme when `S_n = 0` across all `T : ℝ`. -/
theorem baseEnergy_eq_initial_of_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {u : ℝ → DGFunction M r} (hSol : IsBaseSemiDiscreteSolution M c zeroDiffusiveOp u) (T : ℝ) :
    (1 / 2 : ℝ) * l2NormSq M (u T) = (1 / 2 : ℝ) * l2NormSq M (u 0) := by
  have heq := baseEnergy_eq_initial_sub_integral M c zeroDiffusiveOp hSol T
  simp only [baseDissipationForm_zeroDiffusiveOp, intervalIntegral.integral_zero, sub_zero] at heq
  exact heq

end EnergyTheorems

end Papers.arxiv_2601_19877
