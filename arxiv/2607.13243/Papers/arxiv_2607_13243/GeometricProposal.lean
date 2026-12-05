module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.Identifiability
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Instances.Matrix

/-!
# Tangent/Normal Projection and Anisotropic Gaussian Proposal

Formalizes the geometric decomposition and anisotropic proposal components of Section 3.1 of the
source preprint: tangent/normal space decomposition and orthogonal
normal projection `\Pi_N(\theta)` (`\eqref{eq:pin}`), anisotropic transition covariance
`\Sigma(\theta)`, and Gaussian transition proposal `q_P` (`\eqref{eq:qnormal}`).

## Main declarations
- `Papers.arxiv_2607_13243.tangentSpace`, `Papers.arxiv_2607_13243.normalSpace`,
  `Papers.arxiv_2607_13243.normalProj`, `Papers.arxiv_2607_13243.normalProjMatrix`
- `Papers.arxiv_2607_13243.transCovOp`, `Papers.arxiv_2607_13243.transCovMatrix`,
  `Papers.arxiv_2607_13243.transProposalDensity`,
  `Papers.arxiv_2607_13243.transProposalKernel`

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.1 (`\label{sec:geo}`, `\eqref{eq:pin}`--`\eqref{eq:qnormal}`).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2607_13243

/-! ### 1. Tangent/Normal Spaces and Orthogonal Projection (`\eqref{eq:pin}`) -/

section TangentNormalProjection

/-- Tangent space `T\mathcal{M}_c(\theta) := \ker(Df(\theta))`. -/
def tangentSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (θ : E) : Submodule ℝ E :=
  LinearMap.ker (fderiv ℝ f θ).toLinearMap

/-- Definitional unfolding of `tangentSpace`. -/
theorem tangentSpace_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (θ : E) :
    tangentSpace f θ = LinearMap.ker (fderiv ℝ f θ).toLinearMap := by rfl

/-- Membership characterization for `tangentSpace`. -/
@[simp, grind =]
theorem mem_tangentSpace_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {θ v : E} :
    v ∈ tangentSpace f θ ↔ fderiv ℝ f θ v = 0 := by exact Iff.rfl

section InnerSpaces

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Normal space `N\mathcal{M}_c(\theta) := \mathrm{range}(Df(\theta)^\top)`. -/
def normalSpace (f : E → F) (θ : E) : Submodule ℝ E :=
  LinearMap.range (fderiv ℝ f θ).adjoint.toLinearMap

/-- Definitional unfolding of `normalSpace`. -/
theorem normalSpace_def (f : E → F) (θ : E) :
    normalSpace f θ = LinearMap.range (fderiv ℝ f θ).adjoint.toLinearMap := by rfl

/-- Membership characterization for `normalSpace`. -/
@[simp, grind =]
theorem mem_normalSpace_iff {f : E → F} {θ v : E} :
    v ∈ normalSpace f θ ↔ ∃ w : F, (fderiv ℝ f θ).adjoint w = v := by exact Iff.rfl

/-- Orthogonal projection onto `normalSpace f θ` (`\eqref{eq:pin}`). -/
def normalProj (f : E → F) (θ : E) : E →L[ℝ] E :=
  let J := fderiv ℝ f θ
  J.adjoint.comp ((Ring.inverse (J.comp J.adjoint)).comp J)

/-- Definitional unfolding of `normalProj`. -/
theorem normalProj_def (f : E → F) (θ : E) :
    normalProj f θ = (fderiv ℝ f θ).adjoint.comp
      ((Ring.inverse ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint)).comp (fderiv ℝ f θ)) := by
  rfl

/-- Pointwise evaluation of `normalProj`. -/
@[simp, grind =]
theorem normalProj_apply (f : E → F) (θ v : E) :
    normalProj f θ v = (fderiv ℝ f θ).adjoint
      (Ring.inverse ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) (fderiv ℝ f θ v)) := by rfl

/-- `tangentSpace f θ` is the orthogonal complement of `normalSpace f θ`. -/
theorem tangentSpace_eq_orthogonal_normalSpace (f : E → F) (θ : E) :
    tangentSpace f θ = (normalSpace f θ)ᗮ := by
  rw [tangentSpace_def, normalSpace_def]
  have h := (ContinuousLinearMap.orthogonal_range (fderiv ℝ f θ).adjoint).symm
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  exact h

/-- `normalSpace f θ` is the orthogonal complement of `tangentSpace f θ`. -/
theorem normalSpace_eq_orthogonal_tangentSpace [FiniteDimensional ℝ E] (f : E → F) (θ : E) :
    normalSpace f θ = (tangentSpace f θ)ᗮ := by
  rw [tangentSpace_eq_orthogonal_normalSpace, Submodule.orthogonal_orthogonal]

/-- Ambient space decomposition `E = T\mathcal{M}_c(\theta) \oplus N\mathcal{M}_c(\theta)`. -/
theorem isCompl_tangentSpace_normalSpace [FiniteDimensional ℝ E] (f : E → F) (θ : E) :
    IsCompl (tangentSpace f θ) (normalSpace f θ) := by
  rw [normalSpace_eq_orthogonal_tangentSpace]
  exact Submodule.isCompl_orthogonal (K := tangentSpace f θ)

/-- When `Df(\theta)` is surjective, `Df(\theta) Df(\theta)^\top` is a unit in `F →L[ℝ] F`. -/
theorem isUnit_fderiv_comp_adjoint [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) :
    IsUnit ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) := by
  set J := fderiv ℝ f θ
  have hkerJ : J.adjoint.ker = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range]
    ext x
    simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
    exact ⟨fun h ↦ inner_self_eq_zero.mp (h x (hsurj x)), fun h ↦ by simp [h]⟩
  have hkerG : (J.comp J.adjoint).ker = ⊥ := by
    rw [ContinuousLinearMap.ker_self_comp_adjoint]; exact hkerJ
  have hinj : Function.Injective (J.comp J.adjoint) := LinearMap.ker_eq_bot.mp hkerG
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `normalProj f θ` is self-adjoint everywhere. -/
theorem normalProj_isSelfAdjoint (f : E → F) (θ : E) : IsSelfAdjoint (normalProj f θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', normalProj_def]
  set J := fderiv ℝ f θ
  have hG : (J.comp J.adjoint).adjoint = J.comp J.adjoint := by
    simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hinv : (Ring.inverse (J.comp J.adjoint)).adjoint = Ring.inverse (J.comp J.adjoint) := by
    rw [← ContinuousLinearMap.ringInverse_adjoint, hG]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hinv,
    ContinuousLinearMap.comp_assoc]

/-- Self-adjointness inner-product identity `⟪Π_N u, v⟫ = ⟪u, Π_N v⟫`. -/
theorem inner_normalProj_left (f : E → F) (θ u v : E) :
    ⟪normalProj f θ u, v⟫_ℝ = ⟪u, normalProj f θ v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, (normalProj_isSelfAdjoint f θ).adjoint_eq]

/-- Idempotence `\Pi_N(\theta)^2 = \Pi_N(\theta)` when `Df(\theta)` is surjective. -/
theorem normalProj_comp_normalProj [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) :
    (normalProj f θ).comp (normalProj f θ) = normalProj f θ := by
  set J := fderiv ℝ f θ; set G := J.comp J.adjoint
  have hmul : (Ring.inverse G).comp G = ContinuousLinearMap.id ℝ F :=
    Ring.inverse_mul_cancel G (isUnit_fderiv_comp_adjoint hsurj)
  rw [normalProj_def]
  calc
    (J.adjoint.comp ((Ring.inverse G).comp J)).comp (J.adjoint.comp ((Ring.inverse G).comp J))
      = J.adjoint.comp (((Ring.inverse G).comp G).comp ((Ring.inverse G).comp J)) := by
        simp [G, ContinuousLinearMap.comp_assoc]
    _ = J.adjoint.comp ((Ring.inverse G).comp J) := by rw [hmul, ContinuousLinearMap.id_comp]

/-- Pointwise idempotence `\Pi_N(\theta) (\Pi_N(\theta) v) = \Pi_N(\theta) v`. -/
theorem normalProj_normalProj [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) (v : E) :
    normalProj f θ (normalProj f θ v) = normalProj f θ v :=
  DFunLike.congr_fun (normalProj_comp_normalProj hsurj) v

/-- Range of `\Pi_N(\theta)` equals `normalSpace f θ` when `Df(\theta)` is surjective. -/
theorem range_normalProj [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) :
    LinearMap.range (normalProj f θ).toLinearMap = normalSpace f θ := by
  set J := fderiv ℝ f θ; set G := J.comp J.adjoint
  have hmul : (Ring.inverse G).comp G = ContinuousLinearMap.id ℝ F :=
    Ring.inverse_mul_cancel G (isUnit_fderiv_comp_adjoint hsurj)
  refine le_antisymm (fun _ ⟨v, hv⟩ ↦ ⟨Ring.inverse G (J v), hv⟩) (fun _ ⟨w, hw⟩ ↦ ?_)
  have hGw : Ring.inverse G (G w) = w := by
    rw [← ContinuousLinearMap.comp_apply, hmul, ContinuousLinearMap.id_apply]
  refine ⟨J.adjoint w, ?_⟩
  change J.adjoint (Ring.inverse G (G w)) = _
  rw [hGw]; exact hw

/-- Kernel of `\Pi_N(\theta)` equals `tangentSpace f θ` when `Df(\theta)` is surjective. -/
theorem ker_normalProj [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) :
    LinearMap.ker (normalProj f θ).toLinearMap = tangentSpace f θ := by
  set J := fderiv ℝ f θ; set G := J.comp J.adjoint
  have hmul : G.comp (Ring.inverse G) = ContinuousLinearMap.id ℝ F :=
    Ring.mul_inverse_cancel G (isUnit_fderiv_comp_adjoint hsurj)
  refine le_antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [LinearMap.mem_ker] at hv
    have h0 : G (Ring.inverse G (J v)) = 0 := by
      change J (J.adjoint (Ring.inverse G (J v))) = 0
      rw [show J.adjoint (Ring.inverse G (J v)) = 0 from hv, map_zero]
    rw [← ContinuousLinearMap.comp_apply, hmul, ContinuousLinearMap.id_apply] at h0; exact h0
  · rw [mem_tangentSpace_iff] at hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, normalProj_apply, hv, map_zero, map_zero]

/-- `normalProj f θ` equals `Submodule.starProjection` onto `normalSpace f θ`. -/
theorem normalProj_eq_starProjection [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {θ : E} (hsurj : Function.Surjective (fderiv ℝ f θ)) :
    normalProj f θ = (normalSpace f θ).starProjection := by
  have hisp : IsStarProjection (normalProj f θ) := by
    rw [ContinuousLinearMap.isStarProjection_iff_isIdempotentElem_and_isStarNormal]
    exact ⟨normalProj_comp_normalProj hsurj, (normalProj_isSelfAdjoint f θ).isStarNormal⟩
  refine (ContinuousLinearMap.IsStarProjection.ext_iff hisp
    isStarProjection_starProjection).mpr ?_
  rw [Submodule.range_starProjection, ← range_normalProj hsurj]

/-- `I - \Pi_N(\theta)` is the orthogonal projection onto `tangentSpace f θ`. -/
theorem id_sub_normalProj_eq_starProjection [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {θ : E} (hsurj : Function.Surjective (fderiv ℝ f θ)) :
    ContinuousLinearMap.id ℝ E - normalProj f θ = (tangentSpace f θ).starProjection := by
  rw [normalProj_eq_starProjection hsurj, ← Submodule.starProjection_orthogonal,
    tangentSpace_eq_orthogonal_normalSpace]

private lemma isUnit_fderiv_comp_adjoint_iff [FiniteDimensional ℝ F] {f : E → F} {θ : E} :
    IsUnit ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) ↔ Function.Surjective (fderiv ℝ f θ) :=
  ⟨fun hunit y ↦ let ⟨w, hw⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2 y
    ⟨(fderiv ℝ f θ).adjoint w, hw⟩, isUnit_fderiv_comp_adjoint⟩

/-- On an open set `U` where `f` is `C^1`, `{θ ∈ U | Surjective (Df θ)}` is open. -/
theorem isOpen_surjective_fderiv [FiniteDimensional ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    IsOpen {θ ∈ U | Function.Surjective (fderiv ℝ f θ)} := by
  have hcont_J : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont_adj : ContinuousOn (fun θ ↦ (fderiv ℝ f θ).adjoint) U :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hcont_J
  have hcont_G : ContinuousOn (fun θ ↦ (fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) U :=
    hcont_J.clm_comp hcont_adj
  have heq : {θ ∈ U | Function.Surjective (fderiv ℝ f θ)} =
      U ∩ (fun θ ↦ (fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) ⁻¹' {T | IsUnit T} := by
    ext θ; simp [isUnit_fderiv_comp_adjoint_iff]
  rw [heq]; exact hcont_G.isOpen_inter_preimage hU Units.isOpen

/-- Continuity of `\theta \mapsto \Pi_N(\theta)` on an open `C^1` regular locus. -/
theorem continuousOn_normalProj [FiniteDimensional ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hsurj : ∀ θ ∈ U, Function.Surjective (fderiv ℝ f θ)) :
    ContinuousOn (normalProj f) U := by
  have hcont_J : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont_adj : ContinuousOn (fun θ ↦ (fderiv ℝ f θ).adjoint) U :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hcont_J
  have hcont_G : ContinuousOn (fun θ ↦ (fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) U :=
    hcont_J.clm_comp hcont_adj
  have hcont_inv : ContinuousOn
      (fun θ ↦ Ring.inverse ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint)) U := fun θ hθ ↦ by
    have hci : ContinuousAt (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F))
        ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) :=
      NormedRing.inverse_continuousAt (isUnit_fderiv_comp_adjoint (hsurj θ hθ)).unit
    exact hci.comp_continuousWithinAt
      (f := fun θ ↦ (fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint) (hcont_G θ hθ)
  exact hcont_adj.clm_comp (hcont_inv.clm_comp hcont_J)

/-- Measurability of `\theta \mapsto \Pi_N(\theta)` for any `f : E → F`. -/
theorem measurable_normalProj [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [OpensMeasurableSpace E] (f : E → F) :
    Measurable (normalProj f) := by
  classical
  have hcont_inv : ContinuousOn (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F))
      {T : F →L[ℝ] F | IsUnit T} := fun T hT ↦
    (NormedRing.inverse_continuousAt hT.unit).continuousWithinAt
  have heq : (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) =
      Set.piecewise {T : F →L[ℝ] F | IsUnit T} Ring.inverse 0 := by
    ext1 T; by_cases hT : IsUnit T <;> simp [Set.piecewise, hT, Ring.inverse_non_unit]
  have hm_invOp : Measurable (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) := by
    rw [heq]
    exact hcont_inv.measurable_piecewise continuous_zero.continuousOn Units.isOpen.measurableSet
  have hm_J : Measurable (fderiv ℝ f) := measurable_fderiv ℝ f
  have hm_adj := ContinuousLinearMap.adjoint.continuous.measurable.comp hm_J
  have hm_G := (continuous_fst.clm_comp continuous_snd :
    Continuous (fun p : (E →L[ℝ] F) × (F →L[ℝ] E) ↦ p.1.comp p.2)).measurable.comp
      (hm_J.prodMk hm_adj)
  have hm_mid := (continuous_fst.clm_comp continuous_snd :
    Continuous (fun p : (F →L[ℝ] F) × (E →L[ℝ] F) ↦ p.1.comp p.2)).measurable.comp
      ((hm_invOp.comp hm_G).prodMk hm_J)
  exact (continuous_fst.clm_comp continuous_snd :
    Continuous (fun p : (F →L[ℝ] E) × (E →L[ℝ] F) ↦ p.1.comp p.2)).measurable.comp
      (hm_adj.prodMk hm_mid)

end InnerSpaces

section MatrixForm

variable {d q : ℕ}

/-- Matrix representation of `\Pi_N(\theta)` on `EuclideanSpace ℝ (Fin d)`. -/
def normalProjMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (normalProj f θ)

/-- Definitional unfolding of `normalProjMatrix`. -/
theorem normalProjMatrix_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    normalProjMatrix f θ =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (normalProj f θ) := by rfl

/-- Converting `normalProjMatrix` back to a continuous linear map recovers `normalProj`. -/
@[simp, grind =]
theorem toEuclideanCLM_normalProjMatrix
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (normalProjMatrix f θ) = normalProj f θ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply _

/-- Explicit Jacobian matrix formula `\Pi_N(\theta) = J^\top (J J^\top)^{-1} J`
(`\eqref{eq:pin}`). -/
theorem normalProjMatrix_eq_transpose_mul_inv
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    let J : Matrix (Fin q) (Fin d) ℝ :=
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin q) ℝ).toBasis (fderiv ℝ f θ).toLinearMap
    normalProjMatrix f θ = Jᵀ * (J * Jᵀ)⁻¹ * J := by
  intro J
  apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (normalProjMatrix f θ) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Jᵀ * (J * Jᵀ)⁻¹ * J)
  rw [toEuclideanCLM_normalProjMatrix]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hJ : J.toEuclideanLin = (fderiv ℝ f θ).toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hJT : (Jᵀ).toEuclideanLin = (fderiv ℝ f θ).adjoint.toLinearMap := by
    have hconj : Jᴴ = Jᵀ := by ext i j; simp
    rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hJ]
    exact (ContinuousLinearMap.adjoint_toLinearMap _).symm
  have hJJT : (J * Jᵀ).toEuclideanLin =
      ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint).toLinearMap := by
    rw [Matrix.toLpLin_mul_same, hJ, hJT]; rfl
  have hinv : ((J * Jᵀ)⁻¹).toEuclideanLin =
      (Ring.inverse ((fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint)).toLinearMap := by
    set G := (fderiv ℝ f θ).comp (fderiv ℝ f θ).adjoint
    have hG_eq : Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ) (J * Jᵀ) = G := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      rw [Matrix.toEuclideanCLM_apply]
      exact LinearMap.congr_fun hJJT y
    by_cases hdet : (J * Jᵀ).det = 0
    · have hinv0 : (J * Jᵀ)⁻¹ = 0 := by
        rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
      have hnu : ¬ IsUnit G := by
        intro hu
        have hcomp : G.comp (Ring.inverse G) = ContinuousLinearMap.id ℝ _ :=
          Ring.mul_inverse_cancel G hu
        have hdet_mul : LinearMap.det G.toLinearMap *
            LinearMap.det (Ring.inverse G).toLinearMap = 1 := by
          have h1 := congrArg (fun T : _ →L[ℝ] _ ↦ LinearMap.det T.toLinearMap) hcomp
          simpa [ContinuousLinearMap.comp_def, LinearMap.det_comp] using h1
        have hdetG : LinearMap.det G.toLinearMap = 0 := by
          rw [← hG_eq]
          exact (Matrix.det_toEuclideanCLM (J * Jᵀ)).trans hdet
        simp [hdetG] at hdet_mul
      rw [hinv0, Ring.inverse_non_unit G hnu]; simp
    · let H := Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ) (J * Jᵀ)⁻¹
      have hGH : G.comp H = ContinuousLinearMap.id ℝ _ := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        rw [ContinuousLinearMap.comp_apply, ← hG_eq]
        exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet y
      have hHG : H.comp G = ContinuousLinearMap.id ℝ _ := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        rw [ContinuousLinearMap.comp_apply, ← hG_eq, Matrix.toEuclideanCLM_apply,
          Matrix.toEuclideanCLM_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
        simp
      have hu : IsUnit G := ⟨⟨G, H, hGH, hHG⟩, rfl⟩
      have hmul : (Ring.inverse G).comp G = ContinuousLinearMap.id ℝ _ :=
        Ring.inverse_mul_cancel G hu
      have hRG : Ring.inverse G = H := by
        calc Ring.inverse G
            = (Ring.inverse G).comp (G.comp H) := by rw [hGH, ContinuousLinearMap.comp_id]
          _ = ((Ring.inverse G).comp G).comp H := (ContinuousLinearMap.comp_assoc _ _ _).symm
          _ = H := by rw [hmul, ContinuousLinearMap.id_comp]
      rw [hRG]
      refine LinearMap.ext fun y ↦ ?_
      exact (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) (J * Jᵀ)⁻¹ y).symm
  rw [Matrix.toEuclideanCLM_apply]
  change normalProj f θ v = (Jᵀ * (J * Jᵀ)⁻¹ * J).toEuclideanLin v
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  simp only [LinearMap.comp_apply, hJ, hJT, hinv, ContinuousLinearMap.coe_coe, normalProj_apply]

end MatrixForm

end TangentNormalProjection

/-! ### 2. Anisotropic Transition Covariance and Gaussian Proposal (`\eqref{eq:qnormal}`) -/

section AnisotropicTransition

section OperatorForm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Anisotropic covariance operator `\sigma_N^2 \Pi_N(\theta) + \sigma_T^2 (I - \Pi_N(\theta))`.
-/
def transCovOp (f : E → F) (σN σT : ℝ) (θ : E) : E →L[ℝ] E :=
  (σN ^ 2) • normalProj f θ + (σT ^ 2) • (ContinuousLinearMap.id ℝ E - normalProj f θ)

/-- Definitional unfolding of `transCovOp`. -/
theorem transCovOp_def (f : E → F) (σN σT : ℝ) (θ : E) :
    transCovOp f σN σT θ = (σN ^ 2) • normalProj f θ +
      (σT ^ 2) • (ContinuousLinearMap.id ℝ E - normalProj f θ) := by rfl

/-- Pointwise evaluation of `transCovOp`. -/
@[simp, grind =]
theorem transCovOp_apply (f : E → F) (σN σT : ℝ) (θ v : E) :
    transCovOp f σN σT θ v =
      σN ^ 2 • normalProj f θ v + σT ^ 2 • (v - normalProj f θ v) := by rfl

/-- `transCovOp f σN σT θ` is self-adjoint. -/
theorem transCovOp_isSelfAdjoint (f : E → F) (σN σT : ℝ) (θ : E) :
    IsSelfAdjoint (transCovOp f σN σT θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', transCovOp_def, map_add, map_smul, map_smul,
    map_sub, ContinuousLinearMap.adjoint_id, (normalProj_isSelfAdjoint f θ).adjoint_eq]

private lemma inner_normalProj_sub_self [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) (v : E) :
    ⟪normalProj f θ v, (ContinuousLinearMap.id ℝ E - normalProj f θ) v⟫_ℝ = 0 := by
  rw [inner_normalProj_left, _root_.sub_apply, ContinuousLinearMap.id_apply, map_sub,
    normalProj_normalProj hsurj, sub_self, inner_zero_right]

/-- Orthogonal norm decomposition `‖v‖^2 = ‖Π_N v‖^2 + ‖(I - Π_N) v‖^2`. -/
theorem norm_sq_eq_normalProj_add_tangent [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) (v : E) :
    ‖v‖ ^ 2 = ‖normalProj f θ v‖ ^ 2 +
      ‖(ContinuousLinearMap.id ℝ E - normalProj f θ) v‖ ^ 2 := by
  have horth := inner_normalProj_sub_self hsurj v
  have horth2 : ⟪(ContinuousLinearMap.id ℝ E - normalProj f θ) v, normalProj f θ v⟫_ℝ = 0 := by
    rw [real_inner_comm, horth]
  have hsum : normalProj f θ v + (ContinuousLinearMap.id ℝ E - normalProj f θ) v = v := by simp
  conv_lhs => rw [← hsum]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, horth,
    horth2, add_zero, zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Quadratic form identity for `transCovOp`. -/
theorem inner_transCovOp_self [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) (σN σT : ℝ) (v : E) :
    ⟪v, transCovOp f σN σT θ v⟫_ℝ =
      σN ^ 2 * ‖normalProj f θ v‖ ^ 2 +
        σT ^ 2 * ‖(ContinuousLinearMap.id ℝ E - normalProj f θ) v‖ ^ 2 := by
  have horth := inner_normalProj_sub_self hsurj v
  have h1 : ⟪v, normalProj f θ v⟫_ℝ = ‖normalProj f θ v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_normalProj_left, normalProj_normalProj hsurj]
  have h2 : ⟪v, (ContinuousLinearMap.id ℝ E - normalProj f θ) v⟫_ℝ =
      ‖(ContinuousLinearMap.id ℝ E - normalProj f θ) v‖ ^ 2 := by
    calc
      ⟪v, (ContinuousLinearMap.id ℝ E - normalProj f θ) v⟫_ℝ
        = ⟪normalProj f θ v + (ContinuousLinearMap.id ℝ E - normalProj f θ) v,
            (ContinuousLinearMap.id ℝ E - normalProj f θ) v⟫_ℝ := by simp
      _ = ‖(ContinuousLinearMap.id ℝ E - normalProj f θ) v‖ ^ 2 := by
        rw [inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
  rw [transCovOp_def, add_apply, smul_apply, smul_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, h1, h2]

/-- Sharp quadratic form bounds `\sigma_T^2 \|v\|^2 \le \langle v, \Sigma(\theta) v\rangle \le
\sigma_N^2 \|v\|^2` when `0 < \sigma_T \le \sigma_N`. -/
theorem transCovOp_inner_bounds [FiniteDimensional ℝ F] {f : E → F} {θ : E}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) {σN σT : ℝ} (hσT : 0 < σT) (hσ : σT ≤ σN)
    (v : E) :
    σT ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, transCovOp f σN σT θ v⟫_ℝ ∧
      ⟪v, transCovOp f σN σT θ v⟫_ℝ ≤ σN ^ 2 * ‖v‖ ^ 2 := by
  have hsq : σT ^ 2 ≤ σN ^ 2 := by nlinarith
  rw [inner_transCovOp_self hsurj, norm_sq_eq_normalProj_add_tangent hsurj v]
  exact ⟨by nlinarith [sq_nonneg ‖normalProj f θ v‖,
      sq_nonneg ‖(ContinuousLinearMap.id ℝ E - normalProj f θ) v‖],
    by nlinarith [sq_nonneg ‖normalProj f θ v‖,
      sq_nonneg ‖(ContinuousLinearMap.id ℝ E - normalProj f θ) v‖]⟩

end OperatorForm

section MatrixAndGaussian

variable {d q : ℕ}

/-- Anisotropic transition covariance matrix `\Sigma(\theta)` on `EuclideanSpace ℝ (Fin d)`. -/
def transCovMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (transCovOp f σN σT θ)

/-- Definitional unfolding of `transCovMatrix`. -/
theorem transCovMatrix_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    transCovMatrix f σN σT θ =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (transCovOp f σN σT θ) := by rfl

/-- Converting `transCovMatrix` back to a Euclidean operator recovers `transCovOp`. -/
@[simp, grind =]
theorem toEuclideanCLM_transCovMatrix
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (transCovMatrix f σN σT θ) = transCovOp f σN σT θ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply _

/-- `transCovMatrix` is Hermitian (symmetric). -/
theorem transCovMatrix_isHermitian
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (transCovMatrix f σN σT θ).IsHermitian := by
  change (transCovMatrix f σN σT θ)ᴴ = transCovMatrix f σN σT θ
  apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (transCovMatrix f σN σT θ)ᴴ =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (transCovMatrix f σN σT θ)
  rw [← Matrix.adjoint_toEuclideanCLM, toEuclideanCLM_transCovMatrix]
  exact (transCovOp_isSelfAdjoint f σN σT θ).adjoint_eq

/-- `transCovMatrix` is positive definite when `Df(\theta)` is surjective and `0 < \sigma_T,
\sigma_N`. -/
theorem transCovMatrix_posDef {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin d)} (hsurj : Function.Surjective (fderiv ℝ f θ))
    {σN σT : ℝ} (hσT : 0 < σT) (hσN : 0 < σN) :
    (transCovMatrix f σN σT θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (transCovMatrix_isHermitian f σN σT θ) ?_
  intro x hx
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrArg (fun u : _ ↦ u i) h0)
  have hinner : x ⬝ᵥ (transCovMatrix f σN σT θ *ᵥ x) = ⟪v, transCovOp f σN σT θ v⟫_ℝ := by
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (transCovMatrix f σN σT θ) v =
        WithLp.toLp 2 (transCovMatrix f σN σT θ *ᵥ x) := by
      rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [toEuclideanCLM_transCovMatrix] at hmul
    rw [hmul, PiLp.inner_apply]; simp [v, dotProduct, mul_comm]
  rw [star_trivial, hinner, inner_transCovOp_self hsurj]
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  rw [norm_sq_eq_normalProj_add_tangent hsurj v] at hnorm_pos
  rcases eq_or_lt_of_le (sq_nonneg ‖normalProj f θ v‖) with hnp | hnp
  · have htp : 0 <
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - normalProj f θ) v‖ ^ 2 := by
      linarith
    linarith [mul_nonneg (sq_nonneg σN) (sq_nonneg ‖normalProj f θ v‖),
      mul_pos (sq_pos_of_pos hσT) htp]
  · linarith [mul_pos (sq_pos_of_pos hσN) hnp,
      mul_nonneg (sq_nonneg σT)
        (sq_nonneg ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - normalProj f θ) v‖)]

/-- Continuity of `\theta \mapsto \Sigma(\theta)` on an open `C^1` regular locus. -/
theorem continuousOn_transCovMatrix {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hsurj : ∀ θ ∈ U, Function.Surjective (fderiv ℝ f θ)) (σN σT : ℝ) :
    ContinuousOn (transCovMatrix f σN σT) U := by
  have hproj := continuousOn_normalProj hU hf hsurj
  exact Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn
    ((hproj.const_smul (σN ^ 2)).add ((continuousOn_const.sub hproj).const_smul (σT ^ 2)))

/-- Measurability of `\theta \mapsto \Sigma(\theta)`. -/
theorem measurable_transCovMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) :
    Measurable (transCovMatrix f σN σT) := by
  have hm := measurable_normalProj f
  exact Matrix.continuous_toEuclideanCLM_symm.measurable.comp
    ((hm.const_smul (σN ^ 2)).add ((measurable_const.sub hm).const_smul (σT ^ 2)))

/-- Anisotropic Gaussian transition proposal density (`\eqref{eq:qnormal}`). -/
def transProposalDensity (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal θ (transCovMatrix f σN σT θ) θ'

/-- Definitional unfolding of `transProposalDensity`. -/
theorem transProposalDensity_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    transProposalDensity f σN σT θ θ' =
      TauCeti.Probability.multivariateGaussianPDFReal θ (transCovMatrix f σN σT θ) θ' := by
  rfl

/-- Pointwise evaluation of `transProposalDensity`. -/
@[simp, grind =]
theorem transProposalDensity_apply (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    transProposalDensity f σN σT θ θ' =
      TauCeti.Probability.multivariateGaussianPDFReal θ (transCovMatrix f σN σT θ) θ' := by
  rfl

/-- Nonnegativity of `transProposalDensity` everywhere. -/
theorem transProposalDensity_nonneg (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ transProposalDensity f σN σT θ θ' :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Strict positivity of `transProposalDensity` at every regular point with `0 < \sigma_T,
\sigma_N`. -/
theorem transProposalDensity_pos {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin d)} (hsurj : Function.Surjective (fderiv ℝ f θ))
    {σN σT : ℝ} (hσT : 0 < σT) (hσN : 0 < σN) (θ' : EuclideanSpace ℝ (Fin d)) :
    0 < transProposalDensity f σN σT θ θ' :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (transCovMatrix_posDef hsurj hσT hσN).det_pos θ θ'

private lemma uncurry_transProposalDensity_eq
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ) :
    Function.uncurry (transProposalDensity f σN σT) = fun p ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (transCovMatrix f σN σT p.1).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - p.1,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (transCovMatrix f σN σT p.1)⁻¹) (p.2 - p.1)⟫_ℝ / 2) :=
  by
  ext ⟨θ, θ'⟩
  rw [Function.uncurry_apply_pair, transProposalDensity_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp [Matrix.toEuclideanCLM_apply]

/-- Joint measurability of `Function.uncurry (transProposalDensity f σN σT)`. -/
theorem measurable_uncurry_transProposalDensity
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (σN σT : ℝ) :
    Measurable (Function.uncurry (transProposalDensity f σN σT)) := by
  rw [uncurry_transProposalDensity_eq]
  have hm_invM : Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
    have heq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
        fun A ↦ (Ring.inverse A.det) • A.adjugate := by ext1 A; rw [Matrix.inv_def]
    rw [heq]
    have hring : Measurable (Ring.inverse : ℝ → ℝ) := by
      simpa [Ring.inverse_eq_inv] using (measurable_inv : Measurable (fun x : ℝ ↦ x⁻¹))
    exact (hring.comp continuous_id.matrix_det.measurable).smul
      continuous_id.matrix_adjugate.measurable
  have hm_S : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      transCovMatrix f σN σT p.1) :=
    (measurable_transCovMatrix f σN σT).comp measurable_fst
  have hm_inv := Matrix.continuous_toEuclideanCLM.measurable.comp (hm_invM.comp hm_S)
  have hm_app := ContinuousLinearMap.measurable_apply₂.comp
    (hm_inv.prodMk (measurable_snd.sub measurable_fst))
  have hm_inner : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪p.2 - p.1, (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (transCovMatrix f σN σT p.1)⁻¹) (p.2 - p.1)⟫_ℝ) :=
    continuous_inner.measurable.comp ((measurable_snd.sub measurable_fst).prodMk hm_app)
  exact (measurable_const.mul ((continuous_id.matrix_det.measurable.comp hm_S).pow_const _)).mul
    ((hm_inner.neg.div_const 2).exp)

/-- Lebesgue normalization `\int_{\mathbb{R}^d} q_P(\theta' \mid \theta)\,d\theta' = 1`. -/
theorem lintegral_transProposalDensity_eq_one
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)} {θ : EuclideanSpace ℝ (Fin d)}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) {σN σT : ℝ} (hσT : 0 < σT) (hσN : 0 < σN) :
    ∫⁻ θ', ENNReal.ofReal (transProposalDensity f σN σT θ θ') ∂volume = 1 := by
  have hlaw := TauCeti.Probability.multivariateGaussian_eq_withDensity
    (transCovMatrix_posDef hsurj hσT hσN) θ
  have h1 : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF θ
      (transCovMatrix f σN σT θ))) Set.univ = 1 := by rw [← hlaw, measure_univ]
  simpa [withDensity_apply _ MeasurableSet.univ, TauCeti.Probability.multivariateGaussianPDF_def,
    transProposalDensity_def] using h1

/-- Joint continuity of `(\theta, \theta') \mapsto q_P(\theta' \mid \theta)` on `U \times
\mathbb{R}^d`. -/
theorem continuousOn_uncurry_transProposalDensity
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hsurj : ∀ θ ∈ U, Function.Surjective (fderiv ℝ f θ)) {σN σT : ℝ} (hσT : 0 < σT)
    (hσN : 0 < σN) :
    ContinuousOn (Function.uncurry (transProposalDensity f σN σT)) (U ×ˢ Set.univ) := by
  have hS_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      transCovMatrix f σN σT p.1) (U ×ˢ Set.univ) :=
    (continuousOn_transCovMatrix hU hf hsurj σN σT).comp continuousOn_fst (fun _ hp ↦ hp.1)
  rw [uncurry_transProposalDensity_eq]
  intro ⟨θ₀, θ₀'⟩ hp
  have hdet_pos := (transCovMatrix_posDef (hsurj θ₀ hp.1) hσT hσN).det_pos
  have hp_fst := hS_cont (θ₀, θ₀') hp
  have hdet_c : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  have hdet_mat := hdet_c.continuousAt.comp_continuousWithinAt hp_fst
  have hdet_at := hdet_mat.rpow (continuousWithinAt_const (b := -(1 : ℝ) / 2))
    (Or.inl hdet_pos.ne')
  have hadj_c : Continuous
      (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_id.matrix_adjugate
  have hadj_mat := hadj_c.continuousAt.comp_continuousWithinAt hp_fst
  have hinv_mat : ContinuousWithinAt
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (transCovMatrix f σN σT p.1)⁻¹) (U ×ˢ Set.univ) (θ₀, θ₀') := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hdet_mat.inv₀ hdet_pos.ne').smul hadj_mat
  have hinv_at := Matrix.continuous_toEuclideanCLM.continuousAt.comp_continuousWithinAt hinv_mat
  have hdiff_at : ContinuousWithinAt
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 - p.1)
      (U ×ˢ Set.univ) (θ₀, θ₀') :=
    continuousAt_snd.continuousWithinAt.sub continuousAt_fst.continuousWithinAt
  have hinner_at :=
    (continuous_inner :
      Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪q.1, q.2⟫_ℝ)).continuousAt.comp_continuousWithinAt
      (hdiff_at.prodMk (hinv_at.clm_apply hdiff_at))
  exact (continuousWithinAt_const.mul hdet_at).mul
    (Real.continuous_exp.continuousAt.comp_continuousWithinAt (hinner_at.neg.div_const 2))

/-- Anisotropic Gaussian transition proposal kernel `P` (`\eqref{eq:qnormal}`). -/
def transProposalKernel (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  proposalDensityKernel volume (fun θ θ' ↦ ENNReal.ofReal (transProposalDensity f σN σT θ θ'))

/-- Definitional unfolding of `transProposalKernel`. -/
theorem transProposalKernel_def (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) :
    transProposalKernel f σN σT =
      proposalDensityKernel volume
        (fun θ θ' ↦ ENNReal.ofReal (transProposalDensity f σN σT θ θ')) := by rfl

/-- Pointwise evaluation of `transProposalKernel`. -/
@[simp, grind =]
theorem transProposalKernel_apply (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (σN σT : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    transProposalKernel f σN σT θ =
      volume.withDensity (fun θ' ↦ ENNReal.ofReal (transProposalDensity f σN σT θ θ')) := by
  rw [transProposalKernel_def, proposalDensityKernel_apply]
  exact ENNReal.measurable_ofReal.comp (measurable_uncurry_transProposalDensity f σN σT)

/-- At every regular point with `0 < \sigma_T, \sigma_N`, `transProposalKernel f σN σT θ` is a
probability measure. -/
theorem isProbabilityMeasure_transProposalKernel
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)} {θ : EuclideanSpace ℝ (Fin d)}
    (hsurj : Function.Surjective (fderiv ℝ f θ)) {σN σT : ℝ} (hσT : 0 < σT) (hσN : 0 < σN) :
    IsProbabilityMeasure (transProposalKernel f σN σT θ) := by
  refine ⟨?_⟩
  rw [transProposalKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_transProposalDensity_eq_one hsurj hσT hσN

end MatrixAndGaussian

end AnisotropicTransition

end Papers.arxiv_2607_13243
