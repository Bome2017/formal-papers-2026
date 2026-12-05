module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2609_03061.GelfandLidskii
public import TauCeti.Geometry.Manifold.Instances.SymplecticGroup
public import TauCeti.Geometry.Manifold.Instances.Unitary

import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Manifold Diffeomorphism for the Gelfand–Lidskii Polar Decomposition (`Theorem \ref{thmGL1}`)

This module upgrades `glPolarHomeomorph` (`Papers.arxiv_2609_03061.GelfandLidskii`) to a smooth
real manifold diffeomorphism `glPolarDiffeomorph` from `Matrix.symplecticGroup (Fin m) ℝ` (carrying
`TauCeti.Lie.symplecticGroupChartedSpace`) onto `Matrix.unitaryGroup (Fin m) ℂ × ℝ^{m(m+1)/2} ×
ℝ^{m(m+1)/2}` (carrying the native unitary Lie-group charts `Unitary.instChartedSpace` and Euclidean
product charts), proving both `contMDiff_glPolarHomeomorph` and `contMDiff_glPolarHomeomorph_symm`
from Sylvain E. Cappell and Edward Y. Miller, *Maslov Indicies In Symplectic Geometry Revisited*
(`arXiv:2609.03061v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Matrix Manifold Set
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

private theorem contDiffOn_glPolarCoords_op (m : ℕ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (glPolarCoords m)
      {N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ | IsUnit N.det} := by
  let eR := (matRealEquivPi (Fin m ⊕ Fin m)).toContinuousLinearEquiv
  let eC := (matComplexEquivPi (Fin m)).toContinuousLinearEquiv
  have hpi : ContDiffOn ℝ k
      (fun N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ ↦
        (matComplexEquivPi (Fin m) (glPolarCoords m N).1, (glPolarCoords m N).2))
      {N | IsUnit N.det} := by
    refine ((contDiffOn_glPolarCoords_entrywise (m := m) (k := k)).comp
      eR.contDiff.contDiffOn fun N hN ↦ ?_).congr fun N _ ↦ ?_
    · change IsUnit ((matRealEquivPi (Fin m ⊕ Fin m)).symm (matRealEquivPi _ N)).det
      rwa [(matRealEquivPi (Fin m ⊕ Fin m)).symm_apply_apply]
    · change (matComplexEquivPi (Fin m) (glPolarCoords m N).1, (glPolarCoords m N).2) =
        let res := glPolarCoords m ((matRealEquivPi (Fin m ⊕ Fin m)).symm (matRealEquivPi _ N))
        (matComplexEquivPi (Fin m) res.1, res.2)
      dsimp only
      rw [(matRealEquivPi (Fin m ⊕ Fin m)).symm_apply_apply]
  have hcomp := ((eC.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).comp_contDiffOn hpi
  refine hcomp.congr fun N _ ↦ ?_
  change glPolarCoords m N =
    ((matComplexEquivPi (Fin m)).symm (matComplexEquivPi (Fin m) (glPolarCoords m N).1),
      (glPolarCoords m N).2)
  rw [(matComplexEquivPi (Fin m)).symm_apply_apply, Prod.mk.eta]

private theorem contDiff_glPolarInvCoords_op (m : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (glPolarInvCoords m) := by
  let eR := (matRealEquivPi (Fin m ⊕ Fin m)).toContinuousLinearEquiv
  let eC := (matComplexEquivPi (Fin m)).toContinuousLinearEquiv
  have hpi_eq : (fun p : Matrix (Fin m) (Fin m) ℂ ×
        (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦
        matRealEquivPi (Fin m ⊕ Fin m) (glPolarInvCoords m p)) =
      (fun q : (Fin m × Fin m → ℂ) ×
          (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦
          matRealEquivPi (Fin m ⊕ Fin m)
            (glPolarInvCoords m ((matComplexEquivPi (Fin m)).symm q.1, q.2))) ∘
        fun p ↦ (eC p.1, p.2) := by
    funext p
    change _ = matRealEquivPi (Fin m ⊕ Fin m)
      (glPolarInvCoords m ((matComplexEquivPi (Fin m)).symm (matComplexEquivPi (Fin m) p.1), p.2))
    rw [(matComplexEquivPi (Fin m)).symm_apply_apply]
  have hpi : ContDiff ℝ k
      (fun p : Matrix (Fin m) (Fin m) ℂ ×
          (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦
        matRealEquivPi (Fin m ⊕ Fin m) (glPolarInvCoords m p)) := by
    rw [hpi_eq]
    exact (contDiff_glPolarInvCoords_entrywise (m := m) (k := k)).comp
      ((eC.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hgoal : glPolarInvCoords m = fun p ↦
      eR.symm (matRealEquivPi (Fin m ⊕ Fin m) (glPolarInvCoords m p)) := by
    funext p
    exact ((matRealEquivPi (Fin m ⊕ Fin m)).symm_apply_apply _).symm
  rw [hgoal]
  exact eR.symm.contDiff.comp hpi

/-- Forward smoothness of `glPolarHomeomorph m` as a smooth manifold map
`Sp(2m, ℝ) → U(m) × ℝ^{m(m+1)/2} × ℝ^{m(m+1)/2}` (`Theorem \ref{thmGL1}`). -/
theorem contMDiff_glPolarHomeomorph (m : ℕ) :
    ContMDiff 𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ)
      ((Unitary.model (Matrix (Fin m) (Fin m) ℂ)).prod
        (𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ).prod 𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ))) ∞
      (glPolarHomeomorph m) := by
  have hSp_val : ContMDiff 𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ)
      𝓘(ℝ, Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) ∞
      (fun M : Matrix.symplecticGroup (Fin m) ℝ ↦ M.1) :=
    (Units.contMDiff_val.comp
      (TauCeti.Lie.isSmoothEmbedding_ofSymplecticGroup (Fin m) ℝ).contMDiff).congr
      fun M ↦ (TauCeti.GLSymplectic.coe_ofSymplecticGroup (Fin m) ℝ M).symm
  have hcoords : ContMDiff 𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ)
      𝓘(ℝ, Matrix (Fin m) (Fin m) ℂ ×
        (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) ∞
      (fun M : Matrix.symplecticGroup (Fin m) ℝ ↦
        (((glPolarHomeomorph m M).1 : Matrix (Fin m) (Fin m) ℂ),
          (glPolarHomeomorph m M).2)) :=
    ((contDiffOn_glPolarCoords_op m (k := ∞)).contMDiffOn.comp_contMDiff hSp_val
      fun M ↦ SymplecticGroup.symplectic_det M.2).congr
      fun M ↦ (glPolarCoords_symplectic m M).symm
  refine ContMDiff.prodMk ?_ ?_
  · apply (ContMDiff.iff_comp_isImmersion
      (Unitary.isImmersion_toUnits (R := Matrix (Fin m) (Fin m) ℂ))).mpr
    refine ⟨continuous_fst.comp (glPolarHomeomorph m).continuous, ?_⟩
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact (ContinuousLinearMap.fst ℝ (Matrix (Fin m) (Fin m) ℂ) _).contDiff.contMDiff.comp hcoords
  · have h21 : ContMDiff 𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ)
        𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ) ∞ (fun M ↦ (glPolarHomeomorph m M).2.1) :=
      (ContinuousLinearMap.fst ℝ (Fin (m * (m + 1) / 2) → ℝ) _).contDiff.contMDiff.comp
        ((ContinuousLinearMap.snd ℝ (Matrix (Fin m) (Fin m) ℂ) _).contDiff.contMDiff.comp hcoords)
    have h22 : ContMDiff 𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ)
        𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ) ∞ (fun M ↦ (glPolarHomeomorph m M).2.2) :=
      (ContinuousLinearMap.snd ℝ (Fin (m * (m + 1) / 2) → ℝ) _).contDiff.contMDiff.comp
        ((ContinuousLinearMap.snd ℝ (Matrix (Fin m) (Fin m) ℂ) _).contDiff.contMDiff.comp hcoords)
    exact h21.prodMk h22

/-- Inverse smoothness of `(glPolarHomeomorph m).symm` as a smooth manifold map
`U(m) × ℝ^{m(m+1)/2} × ℝ^{m(m+1)/2} → Sp(2m, ℝ)` (`Theorem \ref{thmGL1}`). -/
theorem contMDiff_glPolarHomeomorph_symm (m : ℕ) :
    ContMDiff
      ((Unitary.model (Matrix (Fin m) (Fin m) ℂ)).prod
        (𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ).prod 𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ)))
      𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ) ∞
      (glPolarHomeomorph m).symm := by
  rw [(TauCeti.Lie.isSmoothEmbedding_ofSymplecticGroup (Fin m) ℝ).contMDiff_iff_comp]
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hsrc : ContMDiff
      ((Unitary.model (Matrix (Fin m) (Fin m) ℂ)).prod
        (𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ).prod 𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ)))
      𝓘(ℝ, Matrix (Fin m) (Fin m) ℂ ×
        (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) ∞
      (fun p : Matrix.unitaryGroup (Fin m) ℂ ×
          (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ) ↦
        ((p.1 : Matrix (Fin m) (Fin m) ℂ), p.2)) :=
    ContMDiff.prodMk_space
      ((Units.contMDiff_val.comp Unitary.contMDiff_toUnits).comp contMDiff_fst)
      (ContMDiff.prodMk_space (contMDiff_fst.comp contMDiff_snd) (contMDiff_snd.comp contMDiff_snd))
  exact ((contDiff_glPolarInvCoords_op m (k := ∞)).contMDiff.comp hsrc).congr
    fun p ↦ (TauCeti.GLSymplectic.coe_ofSymplecticGroup (Fin m) ℝ
      ((glPolarHomeomorph m).symm p)).trans (glPolarInvCoords_prod m p).symm

/-- Global real smooth diffeomorphism (`Theorem \ref{thmGL1}`)
`Sp(2m, ℝ) ≃ₘ^∞ U(m) × ℝ^{m(m+1)/2} × ℝ^{m(m+1)/2}` whose underlying homeomorphism is
`glPolarHomeomorph m`. -/
def glPolarDiffeomorph (m : ℕ) :
    Matrix.symplecticGroup (Fin m) ℝ ≃ₘ^∞⟮
      𝓘(ℝ, TauCeti.Lie.SymplecticGroupModel (Fin m) ℝ),
      (Unitary.model (Matrix (Fin m) (Fin m) ℂ)).prod
        (𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ).prod 𝓘(ℝ, Fin (m * (m + 1) / 2) → ℝ))⟯
      (Matrix.unitaryGroup (Fin m) ℂ ×
        (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) where
  toEquiv := (glPolarHomeomorph m).toEquiv
  contMDiff_toFun := contMDiff_glPolarHomeomorph m
  contMDiff_invFun := contMDiff_glPolarHomeomorph_symm m

@[simp]
theorem glPolarDiffeomorph_toHomeomorph (m : ℕ) :
    (glPolarDiffeomorph m).toHomeomorph = glPolarHomeomorph m := by
  exact Homeomorph.ext fun _ ↦ rfl

@[simp]
theorem glPolarDiffeomorph_apply (m : ℕ) (M : Matrix.symplecticGroup (Fin m) ℝ) :
    glPolarDiffeomorph m M = glPolarHomeomorph m M := by
  rfl

@[simp]
theorem glPolarDiffeomorph_symm_apply (m : ℕ)
    (p : Matrix.unitaryGroup (Fin m) ℂ ×
      (Fin (m * (m + 1) / 2) → ℝ) × (Fin (m * (m + 1) / 2) → ℝ)) :
    (glPolarDiffeomorph m).symm p = (glPolarHomeomorph m).symm p := by
  rfl

end Papers.arxiv_2609_03061
