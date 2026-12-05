/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.SemicontinuousCrandallIshii
public import Papers.arxiv_2604_05578.LimitRegularityBounds

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Limit Coefficient Regularity `\eqref{l.3}`

Proves `exists_isLimitBellmanIsaacsRegular` (Section 4.1, `\eqref{l.3}` of `arXiv:2604.05578`):
under boundedness of `Ω` and the standing assumptions `\eqref{h.2}`, `\eqref{h.4}`, `\eqref{h.5}`,
and `\eqref{h.8}`, there exist `C_tilde > 0` and a uniform modulus `ω_tilde` satisfying
`IsLimitBellmanIsaacsRegular`.

## Main declarations

* `Papers.«arxiv-2604.05578».exists_isLimitBellmanIsaacsRegular`: existence of `(C_tilde, ω_tilde)`
  satisfying `IsLimitBellmanIsaacsRegular` (`\eqref{l.3}`).

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 4.1 (`\label{Limit-prob}`, `\eqref{l.3}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section LimitRegularity

private lemma continuousOn_rowVecToThin_zero {N : ℕ} (Ω : Set (SpatialVec N)) :
    ContinuousOn (fun x : SpatialVec N ↦ rowVecToThin x 0) (closure Ω) :=
  (continuous_rowVecToThin.comp (continuous_id.prodMk continuous_const)).continuousOn

private lemma continuousOn_obliqueProjMat {N : ℕ} {Ω : Set (SpatialVec N)}
    {γ₀ : SpatialVec N → SpatialVec N} (hγ₀ : ContinuousOn γ₀ (closure Ω)) :
    ContinuousOn (fun x ↦ obliqueProjMat γ₀ x) (closure Ω) := by
  rw [continuousOn_matrix_iff]; intro i j
  refine Fin.lastCases ?_ (fun _ ↦ by
    simpa only [obliqueProjMat_castSucc] using continuousOn_const) j
  simp_rw [obliqueProjMat_last]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp_continuousOn hγ₀).neg

private lemma limitSigma_continuousOn {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} (hγ₀ : ContinuousOn γ₀ (closure Ω))
    (hσ : ∀ (lam : L) (mu : M), ContinuousOn (σ lam mu) (thinProd (closure Ω) (Icc (-1) 1)))
    (lam : L) (mu : M) : ContinuousOn (limitSigma σ γ₀ lam mu) (closure Ω) := by
  have hσ0 : ContinuousOn (fun x ↦ σ lam mu (rowVecToThin x 0)) (closure Ω) :=
    (hσ lam mu).comp (continuousOn_rowVecToThin_zero Ω) fun _ hx ↦ mem_thinProd_zero hx
  have heq : limitSigma σ γ₀ lam mu =
      fun x ↦ σ lam mu (rowVecToThin x 0) * (obliqueProjMat γ₀ x)ᵀ :=
    funext (limitSigma_apply σ γ₀ lam mu)
  rw [heq]
  exact continuousOn_matrix_mul hσ0
    (continuousOn_matrix_transpose (continuousOn_obliqueProjMat hγ₀))

private lemma limitDriftVec_continuousOn {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {gMinus gPlus : SpatialVec N → ℝ}
    {γ₀ kPlus kMinus : SpatialVec N → SpatialVec N}
    (hγ₀ : ContinuousOn γ₀ (closure Ω)) (hDγ : ContinuousOn (fderiv ℝ γ₀) (closure Ω))
    (hauxV : ContinuousOn (limitAuxVec gMinus gPlus γ₀ kPlus kMinus) (closure Ω))
    (hσ : ∀ (lam : L) (mu : M), ContinuousOn (σ lam mu) (thinProd (closure Ω) (Icc (-1) 1)))
    (hb : ∀ (lam : L) (mu : M), ContinuousOn (b lam mu) (thinProd (closure Ω) (Icc (-1) 1)))
    (lam : L) (mu : M) :
    ContinuousOn (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu) (closure Ω) := by
  have heq : limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu = fun x ↦
      let A := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
      let eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
      Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
          ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))) -
        (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast) +
        (A (Fin.last N) (Fin.last N)) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x :=
    funext (limitDriftVec_apply σ b gMinus gPlus γ₀ kPlus kMinus lam mu)
  rw [heq]
  have hσ0 : ContinuousOn (fun x ↦ σ lam mu (rowVecToThin x 0)) (closure Ω) :=
    (hσ lam mu).comp (continuousOn_rowVecToThin_zero Ω) fun _ hx ↦ mem_thinProd_zero hx
  have hA : ContinuousOn (fun x ↦ (σ lam mu (rowVecToThin x 0))ᵀ *
      σ lam mu (rowVecToThin x 0)) (closure Ω) :=
    continuousOn_matrix_mul (continuousOn_matrix_transpose hσ0) hσ0
  have hb0 : ContinuousOn (fun x ↦ b lam mu (rowVecToThin x 0)) (closure Ω) :=
    (hb lam mu).comp (continuousOn_rowVecToThin_zero Ω) fun _ hx ↦ mem_thinProd_zero hx
  have hjac : ContinuousOn (fun x ↦ jacGammaLiftMat γ₀ x) (closure Ω) := by
    rw [continuousOn_matrix_iff]; intro j a
    refine Fin.lastCases
      (by simp_rw [jacGammaLiftMat_last]; exact continuousOn_const) (fun k ↦ ?_) a
    simp_rw [jacGammaLiftMat_castSucc]
    have hcomp_eq : (fun x ↦ spatialOpToMatrix (fderiv ℝ γ₀ x)) =
        fun x ↦ (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)).symm (fderiv ℝ γ₀ x) :=
      funext fun x ↦ spatialOpToMatrix_def (fderiv ℝ γ₀ x)
    have hcomp : ContinuousOn (fun x ↦ spatialOpToMatrix (fderiv ℝ γ₀ x)) (closure Ω) := by
      rw [hcomp_eq]; exact Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn hDγ
    exact (continuousOn_matrix_iff.mp hcomp) j k
  have ht1 := continuousOn_matrix_toEuclideanLin (continuousOn_obliqueProjMat hγ₀)
    ((thinSplitEquiv N).symm.continuous.comp_continuousOn hb0)
  have ht2 : ContinuousOn (fun x ↦ (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x)
      (Matrix.toEuclideanLin ((σ lam mu (rowVecToThin x 0))ᵀ *
        σ lam mu (rowVecToThin x 0)) (EuclideanSpace.single (Fin.last N) 1))) (closure Ω) :=
    (continuousOn_const (c := (2 : ℝ))).smul
      (continuousOn_matrix_toEuclideanLin hjac
        (continuousOn_matrix_toEuclideanLin hA
          (continuousOn_const (c := EuclideanSpace.single (Fin.last N) (1 : ℝ)))))
  have hA_last : ContinuousOn (fun x ↦ ((σ lam mu (rowVecToThin x 0))ᵀ *
      σ lam mu (rowVecToThin x 0)) (Fin.last N) (Fin.last N)) (closure Ω) :=
    (continuousOn_matrix_iff.mp hA) (Fin.last N) (Fin.last N)
  exact (ht1.sub ht2).add (hA_last.smul hauxV)

private lemma limitForcing_continuousOn {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ lPlus lMinus : SpatialVec N → ℝ}
    (hβ₀ : ContinuousOn β₀ (closure Ω)) (hDβ₀ : ContinuousOn (∇ β₀) (closure Ω))
    (hauxS : ContinuousOn (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus) (closure Ω))
    (hσ : ∀ (lam : L) (mu : M), ContinuousOn (σ lam mu) (thinProd (closure Ω) (Icc (-1) 1)))
    (hb : ∀ (lam : L) (mu : M), ContinuousOn (b lam mu) (thinProd (closure Ω) (Icc (-1) 1)))
    (hf : ∀ (lam : L) (mu : M), ContinuousOn (f lam mu) (thinProd (closure Ω) (Icc (-1) 1)))
    (lam : L) (mu : M) :
    ContinuousOn (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu) (closure Ω) := by
  have heq : limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu = fun x ↦
      f lam mu (rowVecToThin x 0) + (b lam mu (rowVecToThin x 0)).snd * β₀ x +
        (((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) *
          limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace :=
    funext (limitForcing_apply σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu)
  rw [heq]
  have hσ0 : ContinuousOn (fun x ↦ σ lam mu (rowVecToThin x 0)) (closure Ω) :=
    (hσ lam mu).comp (continuousOn_rowVecToThin_zero Ω) fun _ hx ↦ mem_thinProd_zero hx
  have hA : ContinuousOn (fun x ↦ (σ lam mu (rowVecToThin x 0))ᵀ *
      σ lam mu (rowVecToThin x 0)) (closure Ω) :=
    continuousOn_matrix_mul (continuousOn_matrix_transpose hσ0) hσ0
  have hf0 : ContinuousOn (fun x ↦ f lam mu (rowVecToThin x 0)) (closure Ω) :=
    (hf lam mu).comp (continuousOn_rowVecToThin_zero Ω) fun _ hx ↦ mem_thinProd_zero hx
  have hbs0 : ContinuousOn (fun x ↦ (b lam mu (rowVecToThin x 0)).snd) (closure Ω) :=
    (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.comp_continuousOn
      ((hb lam mu).comp (continuousOn_rowVecToThin_zero Ω) fun _ hx ↦ mem_thinProd_zero hx)
  have hLC : ContinuousOn (limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus) (closure Ω) := by
    rw [continuousOn_matrix_iff]; intro i j
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp_rw [limitLiftMatC_def, Matrix.of_apply, Fin.lastCases_last]; exact hauxS
      · simp_rw [limitLiftMatC_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) b).comp_continuousOn hDβ₀
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) j
      · simp_rw [limitLiftMatC_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) a).comp_continuousOn hDβ₀
      · simp_rw [limitLiftMatC_def, Matrix.of_apply, Fin.lastCases_castSucc]
        exact continuousOn_const
  have htr : ContinuousOn (fun x ↦ (((σ lam mu (rowVecToThin x 0))ᵀ *
      σ lam mu (rowVecToThin x 0)) *
      limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace) (closure Ω) := by
    have hM := continuousOn_matrix_mul hA hLC
    simp_rw [Matrix.trace, Matrix.diag_apply]
    exact continuousOn_finsetSum _ fun i _ ↦ (continuousOn_matrix_iff.mp hM) i i
  exact (hf0.add (hbs0.mul hβ₀)).add htr

/-- Limit coefficient regularity `\eqref{l.3}` on `closure Ω` deduced from `\eqref{h.2}`,
`\eqref{h.4}`, `\eqref{h.5}`, and `\eqref{h.8}`. -/
theorem exists_isLimitBellmanIsaacsRegular {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus) :
    ∃ C_tilde > 0, ∃ ω_tilde : ℝ → ℝ,
      IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        C_tilde ω_tilde := by
  rcases isBellmanIsaacsRegular_iff.mp hreg with ⟨hCF, hωF, hcontF, hbddF, hlipF⟩
  rcases isUniformModulus_iff.mp hωF with ⟨hωF0, hωF_nn, hωF_mono, hωF_lim⟩
  rcases isBoundaryRegularity_iff.mp hbdy with
    ⟨_, _, _, _, _, _, hγ₀_cd, hβ₀_cd, hkP_cd, hkM_cd, hlP_cont, hlM_cont, _⟩
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, _⟩
  obtain ⟨Mγ, hMγ_nn, hMγ_b, hMγ_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd
      (isContDiffOnClosure_of_le (by norm_num) hγ₀_cd)
  obtain ⟨MDγ, hMDγ_nn, hMDγ_b, hMDγ_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd (isContDiffOnClosure_fderiv_of_two hγ₀_cd)
  obtain ⟨Mβ₀, hMβ₀_nn, hMβ₀_b, hMβ₀_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd
      (isContDiffOnClosure_of_le (by norm_num) hβ₀_cd)
  obtain ⟨MDβ₀, hMDβ₀_nn, hMDβ₀_b, hMDβ₀_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd
      (isContDiffOnClosure_gradient_of_two hβ₀_cd)
  obtain ⟨MkP, _hMkP_nn, hMkP_b, hMkP_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd hkP_cd
  obtain ⟨MkM, _hMkM_nn, hMkM_b, hMkM_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd hkM_cd
  obtain ⟨MgM, hMgM_nn, hMgM_b, hMgM_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd hgM_cd
  obtain ⟨MgP, hMgP_nn, hMgP_b, hMgP_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd hgP_cd
  obtain ⟨Mrec, hMrec_nn, hMrec_b, hMrec_lip⟩ := exists_bdd_lipschitz_rec_sub hbdd hh
  have hk_cont : ContinuousOn (fun x ↦ gPlus x • kPlus x + gMinus x • kMinus x) (closure Ω) :=
    (hgP_cd.continuousOn.smul hkP_cd.continuousOn).add
      (hgM_cd.continuousOn.smul hkM_cd.continuousOn)
  have hrec_cont : ContinuousOn (fun x ↦ (gPlus x - gMinus x)⁻¹) (closure Ω) :=
    (hgP_cd.continuousOn.sub hgM_cd.continuousOn).inv₀ fun x hx ↦
      (sub_pos.mpr ((isHeightRegularity_iff.mp hh).2.2 x hx)).ne'
  have hDγ_cont : ContinuousOn (fun x ↦ fderiv ℝ γ₀ x) (closure Ω) :=
    (isContDiffOnClosure_fderiv_of_two hγ₀_cd).continuousOn
  have hDβ₀_cont : ContinuousOn (fun x ↦ ∇ β₀ x) (closure Ω) :=
    (isContDiffOnClosure_gradient_of_two hβ₀_cd).continuousOn
  have hauxVec_cont :
      ContinuousOn (limitAuxVec gMinus gPlus γ₀ kPlus kMinus) (closure Ω) := by
    have heq : limitAuxVec gMinus gPlus γ₀ kPlus kMinus = fun x ↦
        fderiv ℝ γ₀ x (γ₀ x) -
          (gPlus x - gMinus x)⁻¹ • (gPlus x • kPlus x + gMinus x • kMinus x) :=
      funext (limitAuxVec_apply gMinus gPlus γ₀ kPlus kMinus)
    rw [heq]
    exact (hDγ_cont.clm_apply hγ₀_cd.continuousOn).sub (hrec_cont.smul hk_cont)
  have hauxSc_cont :
      ContinuousOn (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus) (closure Ω) := by
    have heq : limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus = fun x ↦
        -⟪γ₀ x, ∇ β₀ x⟫_ℝ +
          (gPlus x - gMinus x)⁻¹ * (gPlus x * lPlus x + gMinus x * lMinus x) :=
      funext (limitAuxScalar_apply gMinus gPlus γ₀ β₀ lPlus lMinus)
    rw [heq]
    exact (hγ₀_cd.continuousOn.inner hDβ₀_cont).neg.add
      (hrec_cont.mul ((hgP_cd.continuousOn.mul hlP_cont).add (hgM_cd.continuousOn.mul hlM_cont)))
  obtain ⟨ω_aux, hω_aux_mod, hω_aux_bd⟩ := exists_uniformModulus_of_continuousOn hbdd hauxSc_cont
  rcases isUniformModulus_iff.mp hω_aux_mod with ⟨hωa0, hωa_nn, hωa_mono, hωa_lim⟩
  have hlPM_max : ∃ Ml ≥ (0 : ℝ), ∀ x ∈ closure Ω, |lPlus x| ≤ Ml ∧ |lMinus x| ≤ Ml := by
    rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
    · exact ⟨0, le_rfl, fun x hx ↦ (hempty ▸ hx).elim⟩
    obtain ⟨Ml1, hMl1⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hlP_cont
    obtain ⟨Ml2, hMl2⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hlM_cont
    exact ⟨max 0 (max Ml1 Ml2), le_max_left _ _, fun x hx ↦
      ⟨(Real.norm_eq_abs _ ▸ hMl1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (Real.norm_eq_abs _ ▸ hMl2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨Ml, _hMl_nn, hMl_b⟩ := hlPM_max
  obtain ⟨hauxV_b, hauxV_lip⟩ := limitAuxVec_bounds gMinus gPlus γ₀ kPlus kMinus hMDγ_nn
    hMgM_nn hMgP_nn hMrec_nn hMγ_b hMγ_lip hMDγ_b hMDγ_lip hMkP_b hMkP_lip hMkM_b
    hMkM_lip hMgM_b hMgM_lip hMgP_b hMgP_lip hMrec_b hMrec_lip
  let M_P : ℝ := Real.sqrt (N : ℝ) + Mγ
  have hMP_nn : 0 ≤ M_P := add_nonneg (Real.sqrt_nonneg _) hMγ_nn
  let M_auxV : ℝ := MDγ * Mγ + Mrec * (MgP * MkP + MgM * MkM)
  let L_auxV : ℝ :=
    MDγ * Mγ + MDγ * Mγ + Mrec * (MgP * MkP + MgM * MkM) +
      Mrec * (MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM)
  have hauxS_b : ∀ x ∈ closure Ω,
      |limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x| ≤
        Mγ * MDβ₀ + Mrec * (MgP * Ml + MgM * Ml) := fun x hx ↦ by
    rw [limitAuxScalar_apply]
    have h1 : |-⟪γ₀ x, ∇ β₀ x⟫_ℝ| ≤ Mγ * MDβ₀ := by
      rw [abs_neg]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hMγ_b x hx) (hMDβ₀_b x hx) (norm_nonneg _) hMγ_nn)
    have h2 : |(gPlus x - gMinus x)⁻¹ * (gPlus x * lPlus x + gMinus x * lMinus x)| ≤
        Mrec * (MgP * Ml + MgM * Ml) := by
      rw [abs_mul]
      refine mul_le_mul (hMrec_b x hx) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hMrec_nn
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (Real.norm_eq_abs _ ▸ hMgP_b x hx) (hMl_b x hx).1
        (abs_nonneg _) hMgP_nn) (mul_le_mul (Real.norm_eq_abs _ ▸ hMgM_b x hx) (hMl_b x hx).2
        (abs_nonneg _) hMgM_nn)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  let M_C : ℝ := (Mγ * MDβ₀ + Mrec * (MgP * Ml + MgM * Ml)) + 2 * MDβ₀
  have hMC_nn : 0 ≤ M_C := by positivity
  let B_sig : ℝ := C_F * M_P
  let B_b : ℝ := M_P * C_F + 2 * ((N : ℝ) * MDγ) * C_F ^ 2 + C_F ^ 2 * M_auxV
  let B_f : ℝ := C_F + C_F * Mβ₀ + C_F ^ 2 * M_C
  let L_sig : ℝ := C_F * M_P + C_F * Mγ
  let L_b : ℝ := (M_P * C_F + C_F * Mγ) +
    2 * (((N : ℝ) * MDγ) * (2 * C_F ^ 2) + C_F ^ 2 * ((N : ℝ) * MDγ)) +
    (2 * C_F ^ 2 * M_auxV + C_F ^ 2 * L_auxV)
  let C_tilde : ℝ := max (max C_F 1) (max (max B_sig (max B_b B_f)) (max L_sig L_b))
  have hCt_pos : 0 < C_tilde :=
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  let ω_tilde : ℝ → ℝ := fun t ↦
    ω_F t + (C_F * Mβ₀ + Mβ₀ * C_F) * max t 0 +
      (C_F ^ 2 * 2 * MDβ₀ + 2 * C_F ^ 2 * M_C) * max t 0 + C_F ^ 2 * ω_aux t
  have hωt_mod : IsUniformModulus ω_tilde := by
    rw [isUniformModulus_iff]
    refine ⟨by simp [ω_tilde, hωF0, hωa0], fun t ht ↦ ?_, fun a ha b hb hab ↦ ?_, ?_⟩
    · have h1 := hωF_nn t ht; have h2 := hωa_nn t ht
      have hm : 0 ≤ max t 0 := le_max_right _ _
      dsimp [ω_tilde]; positivity
    · have h1 := hωF_mono ha hb hab; have h2 := hωa_mono ha hb hab
      have hm : max a 0 ≤ max b 0 := max_le_max hab le_rfl
      have hc1 : 0 ≤ C_F * Mβ₀ + Mβ₀ * C_F := by positivity
      have hc2 : 0 ≤ C_F ^ 2 * 2 * MDβ₀ + 2 * C_F ^ 2 * M_C := by positivity
      dsimp [ω_tilde]; nlinarith [sq_nonneg C_F]
    · have hc : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
      have hmax0 : Tendsto (fun t : ℝ ↦ max t 0) (𝓝[≥] 0) (𝓝 0) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hlim := ((hωF_lim.add (hmax0.const_mul (C_F * Mβ₀ + Mβ₀ * C_F))).add
        (hmax0.const_mul (C_F ^ 2 * 2 * MDβ₀ + 2 * C_F ^ 2 * M_C))).add
        (hωa_lim.const_mul (C_F ^ 2))
      simpa [ω_tilde] using hlim
  refine ⟨C_tilde, hCt_pos, ω_tilde, isLimitBellmanIsaacsRegular_iff.mpr
    ⟨hCt_pos, hωt_mod, fun lam mu ↦ ?_, fun x hx lam mu ↦ ?_, fun x hx x' hx' lam mu ↦ ?_⟩⟩
  · have hσ_c := limitSigma_continuousOn hγ₀_cd.continuousOn (fun l m ↦ (hcontF l m).1) lam mu
    have hb_c := limitDriftVec_continuousOn hγ₀_cd.continuousOn hDγ_cont hauxVec_cont
      (fun l m ↦ (hcontF l m).1) (fun l m ↦ (hcontF l m).2.1) lam mu
    have hc_c : ContinuousOn (limitCoeffC c lam mu) (closure Ω) := by
      have heq : limitCoeffC c lam mu = fun x ↦ c lam mu (rowVecToThin x 0) :=
        funext (limitCoeffC_apply c lam mu)
      rw [heq]
      exact (hcontF lam mu).2.2.1.comp (continuousOn_rowVecToThin_zero Ω)
        fun _ hx ↦ mem_thinProd_zero hx
    have hf_c := limitForcing_continuousOn hβ₀_cd.continuousOn hDβ₀_cont hauxSc_cont
      (fun l m ↦ (hcontF l m).1) (fun l m ↦ (hcontF l m).2.1) (fun l m ↦ (hcontF l m).2.2.2)
      lam mu
    exact ⟨hσ_c, hb_c, hc_c, hf_c⟩
  · obtain ⟨hσ0, hb0, hc0, hf0⟩ := hbddF _ (mem_thinProd_zero hx) lam mu
    have hMP : ‖obliqueProjMat γ₀ x‖ ≤ M_P := norm_obliqueProjMat_le hMγ_nn (hMγ_b x hx)
    have hσ_b : ‖limitSigma σ γ₀ lam mu x‖ ≤ B_sig := by
      rw [limitSigma_apply]
      calc ‖σ lam mu (rowVecToThin x 0) * (obliqueProjMat γ₀ x)ᵀ‖
          ≤ ‖σ lam mu (rowVecToThin x 0)‖ * ‖(obliqueProjMat γ₀ x)ᵀ‖ :=
            Matrix.frobenius_norm_mul _ _
        _ ≤ C_F * M_P := by
            rw [Matrix.frobenius_norm_transpose]
            exact mul_le_mul hσ0 hMP (norm_nonneg _) hCF.le
    have hA_b : ‖(σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)‖ ≤ C_F ^ 2 := by
      calc ‖(σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)‖
          ≤ ‖(σ lam mu (rowVecToThin x 0))ᵀ‖ * ‖σ lam mu (rowVecToThin x 0)‖ :=
            Matrix.frobenius_norm_mul _ _
        _ ≤ C_F * C_F := by
            rw [Matrix.frobenius_norm_transpose]
            exact mul_le_mul hσ0 hσ0 (norm_nonneg _) hCF.le
        _ = C_F ^ 2 := (sq C_F).symm
    have hjac_b : ‖jacGammaLiftMat γ₀ x‖ ≤ (N : ℝ) * MDγ := by
      rw [norm_jacGammaLiftMat_eq]
      exact (norm_spatialOpToMatrix_le _).trans
        (mul_le_mul_of_nonneg_left (hMDγ_b x hx) (Nat.cast_nonneg N))
    have hb_b : ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ B_b := by
      rw [limitDriftVec_apply]
      set A := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
      set eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
      have h1 : ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
          ((thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0)))‖ ≤ M_P * C_F := by
        calc ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x) _‖
            ≤ ‖obliqueProjMat γ₀ x‖ *
                ‖(thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))‖ :=
              norm_toEuclideanLin_mat_le _ _
          _ ≤ M_P * C_F := by
              rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul hMP hb0 (norm_nonneg _) hMP_nn
      have h2 : ‖(2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x)
          (Matrix.toEuclideanLin A eLast)‖ ≤ 2 * ((N : ℝ) * MDγ) * C_F ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        have he : ‖eLast‖ = 1 := by simp [eLast, PiLp.norm_single]
        calc 2 * ‖Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin A eLast)‖
            ≤ 2 * (‖jacGammaLiftMat γ₀ x‖ * ‖Matrix.toEuclideanLin A eLast‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_mat_le _ _) zero_le_two
          _ ≤ 2 * (‖jacGammaLiftMat γ₀ x‖ * (‖A‖ * ‖eLast‖)) := by
              gcongr; exact norm_toEuclideanLin_mat_le _ _
          _ ≤ 2 * (((N : ℝ) * MDγ) * (C_F ^ 2 * 1)) := by rw [he]; gcongr
          _ = 2 * ((N : ℝ) * MDγ) * C_F ^ 2 := by ring
      have h3 : ‖A (Fin.last N) (Fin.last N) •
          limitAuxVec gMinus gPlus γ₀ kPlus kMinus x‖ ≤ C_F ^ 2 * M_auxV := by
        rw [norm_smul, Real.norm_eq_abs]
        have hAe : |A (Fin.last N) (Fin.last N)| ≤ C_F ^ 2 :=
          (Real.norm_eq_abs _ ▸
            Matrix.norm_apply_le_frobenius_norm A (Fin.last N) (Fin.last N)).trans hA_b
        exact mul_le_mul hAe (hauxV_b x hx) (norm_nonneg _) (sq_nonneg C_F)
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
    have hf_b : |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ B_f := by
      rw [limitForcing_apply]
      have h1 : |(b lam mu (rowVecToThin x 0)).snd * β₀ x| ≤ C_F * Mβ₀ := by
        rw [abs_mul]
        have hbs : |(b lam mu (rowVecToThin x 0)).snd| ≤ C_F :=
          (abs_snd_le_thinVec _).trans hb0
        exact mul_le_mul hbs (Real.norm_eq_abs _ ▸ hMβ₀_b x hx) (abs_nonneg _) hCF.le
      have h2 : |(((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) *
          limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace| ≤ C_F ^ 2 * M_C := by
        refine (abs_trace_mul_le_frobenius _ _).trans ?_
        have hLC : ‖limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x‖ ≤ M_C :=
          (norm_limitLiftMatC_le gMinus gPlus γ₀ β₀ lPlus lMinus x).trans
            (add_le_add (hauxS_b x hx) (mul_le_mul_of_nonneg_left (hMDβ₀_b x hx) zero_le_two))
        exact mul_le_mul hA_b hLC (norm_nonneg _) (sq_nonneg C_F)
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hf0 h1)) h2)
    have hc_b : |limitCoeffC c lam mu x| ≤ C_tilde := by
      rw [limitCoeffC_apply]; exact hc0.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨hσ_b.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
      hb_b.trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))),
      hc_b,
      hf_b.trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))⟩
  · obtain ⟨hσx, _, _, _⟩ := hbddF _ (mem_thinProd_zero hx) lam mu
    obtain ⟨hσx', hbx', _, _⟩ := hbddF _ (mem_thinProd_zero hx') lam mu
    obtain ⟨hlσ, hlb, hlc, hlf⟩ := hlipF _ (mem_thinProd_zero hx) _ (mem_thinProd_zero hx') lam mu
    rw [norm_rowVecToThin_zero_sub] at hlσ hlb hlc hlf
    have hMP_x : ‖obliqueProjMat γ₀ x‖ ≤ M_P := norm_obliqueProjMat_le hMγ_nn (hMγ_b x hx)
    have hσ_lip : ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu x'‖ ≤ L_sig * ‖x - x'‖ := by
      rw [limitSigma_apply, limitSigma_apply]
      set σx := σ lam mu (rowVecToThin x 0)
      set σx' := σ lam mu (rowVecToThin x' 0)
      have hid : σx * (obliqueProjMat γ₀ x)ᵀ - σx' * (obliqueProjMat γ₀ x')ᵀ =
          (σx - σx') * (obliqueProjMat γ₀ x)ᵀ +
            σx' * ((obliqueProjMat γ₀ x)ᵀ - (obliqueProjMat γ₀ x')ᵀ) := by
        symm; rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
      rw [hid]
      have h1 : ‖(σx - σx') * (obliqueProjMat γ₀ x)ᵀ‖ ≤ C_F * M_P * ‖x - x'‖ := by
        refine (Matrix.frobenius_norm_mul _ _).trans ?_; rw [Matrix.frobenius_norm_transpose]
        calc ‖σx - σx'‖ * ‖obliqueProjMat γ₀ x‖ ≤ (C_F * ‖x - x'‖) * M_P :=
              mul_le_mul hlσ hMP_x (norm_nonneg _) (by positivity)
          _ = C_F * M_P * ‖x - x'‖ := by ring
      have h2 : ‖σx' * ((obliqueProjMat γ₀ x)ᵀ - (obliqueProjMat γ₀ x')ᵀ)‖ ≤
          C_F * Mγ * ‖x - x'‖ := by
        refine (Matrix.frobenius_norm_mul _ _).trans ?_
        rw [← Matrix.transpose_sub, Matrix.frobenius_norm_transpose, norm_obliqueProjMat_sub_eq]
        calc ‖σx'‖ * ‖γ₀ x - γ₀ x'‖ ≤ C_F * (Mγ * ‖x - x'‖) :=
              mul_le_mul hσx' (hMγ_lip x hx x' hx') (norm_nonneg _) hCF.le
          _ = C_F * Mγ * ‖x - x'‖ := by ring
      exact (norm_add_le _ _).trans (by dsimp [L_sig]; linarith)
    set Ax := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
    set Ax' := (σ lam mu (rowVecToThin x' 0))ᵀ * σ lam mu (rowVecToThin x' 0)
    have hAx_b : ‖Ax‖ ≤ C_F ^ 2 := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [Matrix.frobenius_norm_transpose]
      calc ‖σ lam mu (rowVecToThin x 0)‖ * ‖σ lam mu (rowVecToThin x 0)‖
          ≤ C_F * C_F := mul_le_mul hσx hσx (norm_nonneg _) hCF.le
        _ = C_F ^ 2 := (sq C_F).symm
    have hAx'_b : ‖Ax'‖ ≤ C_F ^ 2 := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [Matrix.frobenius_norm_transpose]
      calc ‖σ lam mu (rowVecToThin x' 0)‖ * ‖σ lam mu (rowVecToThin x' 0)‖
          ≤ C_F * C_F := mul_le_mul hσx' hσx' (norm_nonneg _) hCF.le
        _ = C_F ^ 2 := (sq C_F).symm
    have hA_lip : ‖Ax - Ax'‖ ≤ 2 * C_F ^ 2 * ‖x - x'‖ := by
      set σx := σ lam mu (rowVecToThin x 0); set σx' := σ lam mu (rowVecToThin x' 0)
      have hid : σxᵀ * σx - σx'ᵀ * σx' = (σxᵀ - σx'ᵀ) * σx + σx'ᵀ * (σx - σx') := by
        symm; rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
      dsimp only [Ax, Ax']; rw [hid]
      have h1 : ‖(σxᵀ - σx'ᵀ) * σx‖ ≤ C_F ^ 2 * ‖x - x'‖ := by
        refine (Matrix.frobenius_norm_mul _ _).trans ?_
        rw [← Matrix.transpose_sub, Matrix.frobenius_norm_transpose]
        calc ‖σx - σx'‖ * ‖σx‖ ≤ (C_F * ‖x - x'‖) * C_F :=
              mul_le_mul hlσ hσx (norm_nonneg _) (by positivity)
          _ = C_F ^ 2 * ‖x - x'‖ := by ring
      have h2 : ‖σx'ᵀ * (σx - σx')‖ ≤ C_F ^ 2 * ‖x - x'‖ := by
        refine (Matrix.frobenius_norm_mul _ _).trans ?_
        rw [Matrix.frobenius_norm_transpose]
        calc ‖σx'‖ * ‖σx - σx'‖ ≤ C_F * (C_F * ‖x - x'‖) :=
              mul_le_mul hσx' hlσ (norm_nonneg _) hCF.le
          _ = C_F ^ 2 * ‖x - x'‖ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hjac_x' : ‖jacGammaLiftMat γ₀ x'‖ ≤ (N : ℝ) * MDγ := by
      rw [norm_jacGammaLiftMat_eq]
      exact (norm_spatialOpToMatrix_le _).trans
        (mul_le_mul_of_nonneg_left (hMDγ_b x' hx') (Nat.cast_nonneg N))
    have hjac_lip :
        ‖jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x'‖ ≤ (N : ℝ) * MDγ * ‖x - x'‖ := by
      rw [norm_jacGammaLiftMat_sub_eq, ← spatialOpToMatrix_sub]
      exact (norm_spatialOpToMatrix_le _).trans (by
        calc (N : ℝ) * ‖fderiv ℝ γ₀ x - fderiv ℝ γ₀ x'‖
            ≤ (N : ℝ) * (MDγ * ‖x - x'‖) :=
              mul_le_mul_of_nonneg_left (hMDγ_lip x hx x' hx') (Nat.cast_nonneg N)
          _ = (N : ℝ) * MDγ * ‖x - x'‖ := by ring)
    have hb_lip : ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
        limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x'‖ ≤ L_b * ‖x - x'‖ := by
      rw [limitDriftVec_apply, limitDriftVec_apply]
      set vx := (thinSplitEquiv N).symm (b lam mu (rowVecToThin x 0))
      set vx' := (thinSplitEquiv N).symm (b lam mu (rowVecToThin x' 0))
      have hvx'_b : ‖vx'‖ ≤ C_F := by rw [LinearIsometryEquiv.norm_map]; exact hbx'
      have hv_lip : ‖vx - vx'‖ ≤ C_F * ‖x - x'‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hlb
      have ht1 : ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x) vx -
          Matrix.toEuclideanLin (obliqueProjMat γ₀ x') vx'‖ ≤
          (M_P * C_F + C_F * Mγ) * ‖x - x'‖ := by
        have hid : Matrix.toEuclideanLin (obliqueProjMat γ₀ x) vx -
            Matrix.toEuclideanLin (obliqueProjMat γ₀ x') vx' =
            Matrix.toEuclideanLin (obliqueProjMat γ₀ x) (vx - vx') +
              Matrix.toEuclideanLin (obliqueProjMat γ₀ x - obliqueProjMat γ₀ x') vx' := by
          simp only [map_sub, LinearMap.sub_apply]; abel
        rw [hid]
        have h1 : ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x) (vx - vx')‖ ≤
            M_P * C_F * ‖x - x'‖ := by
          calc ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x) (vx - vx')‖
              ≤ ‖obliqueProjMat γ₀ x‖ * ‖vx - vx'‖ := norm_toEuclideanLin_mat_le _ _
            _ ≤ M_P * (C_F * ‖x - x'‖) := mul_le_mul hMP_x hv_lip (norm_nonneg _) hMP_nn
            _ = M_P * C_F * ‖x - x'‖ := by ring
        have h2 : ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x - obliqueProjMat γ₀ x') vx'‖ ≤
            C_F * Mγ * ‖x - x'‖ := by
          calc ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x - obliqueProjMat γ₀ x') vx'‖
              ≤ ‖obliqueProjMat γ₀ x - obliqueProjMat γ₀ x'‖ * ‖vx'‖ :=
                norm_toEuclideanLin_mat_le _ _
            _ = ‖γ₀ x - γ₀ x'‖ * ‖vx'‖ := by rw [norm_obliqueProjMat_sub_eq]
            _ ≤ (Mγ * ‖x - x'‖) * C_F :=
                mul_le_mul (hMγ_lip x hx x' hx') hvx'_b (norm_nonneg _) (by positivity)
            _ = C_F * Mγ * ‖x - x'‖ := by ring
        exact (norm_add_le _ _).trans (by linarith)
      set eLast : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single (Fin.last N) 1
      have he1 : ‖eLast‖ = 1 := by simp [eLast, PiLp.norm_single]
      have ht2 : ‖(2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x)
              (Matrix.toEuclideanLin Ax eLast) -
            (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x')
              (Matrix.toEuclideanLin Ax' eLast)‖ ≤
          2 * (((N : ℝ) * MDγ) * (2 * C_F ^ 2) + C_F ^ 2 * ((N : ℝ) * MDγ)) * ‖x - x'‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
        have hid : Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x) (Matrix.toEuclideanLin Ax eLast) -
            Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x') (Matrix.toEuclideanLin Ax' eLast) =
            Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x')
              (Matrix.toEuclideanLin Ax eLast) +
              Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x')
                (Matrix.toEuclideanLin (Ax - Ax') eLast) := by
          simp only [map_sub, LinearMap.sub_apply]; abel
        rw [hid]
        have ha : ‖Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x')
            (Matrix.toEuclideanLin Ax eLast)‖ ≤ ((N : ℝ) * MDγ) * C_F ^ 2 * ‖x - x'‖ := by
          calc ‖Matrix.toEuclideanLin _ (Matrix.toEuclideanLin Ax eLast)‖
              ≤ ‖jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x'‖ *
                  ‖Matrix.toEuclideanLin Ax eLast‖ := norm_toEuclideanLin_mat_le _ _
            _ ≤ ‖jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x'‖ * (‖Ax‖ * ‖eLast‖) := by
                gcongr; exact norm_toEuclideanLin_mat_le _ _
            _ ≤ ((N : ℝ) * MDγ * ‖x - x'‖) * (C_F ^ 2 * 1) := by rw [he1]; gcongr
            _ = ((N : ℝ) * MDγ) * C_F ^ 2 * ‖x - x'‖ := by ring
        have hb : ‖Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x')
            (Matrix.toEuclideanLin (Ax - Ax') eLast)‖ ≤
            ((N : ℝ) * MDγ) * (2 * C_F ^ 2) * ‖x - x'‖ := by
          calc ‖Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x') _‖
              ≤ ‖jacGammaLiftMat γ₀ x'‖ * ‖Matrix.toEuclideanLin (Ax - Ax') eLast‖ :=
                norm_toEuclideanLin_mat_le _ _
            _ ≤ ‖jacGammaLiftMat γ₀ x'‖ * (‖Ax - Ax'‖ * ‖eLast‖) := by
                gcongr; exact norm_toEuclideanLin_mat_le _ _
            _ ≤ ((N : ℝ) * MDγ) * ((2 * C_F ^ 2 * ‖x - x'‖) * 1) := by rw [he1]; gcongr
            _ = ((N : ℝ) * MDγ) * (2 * C_F ^ 2) * ‖x - x'‖ := by ring
        have hsum := (norm_add_le _ _).trans (add_le_add ha hb)
        linarith
      have ht3 : ‖Ax (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x -
            Ax' (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x'‖ ≤
          (2 * C_F ^ 2 * M_auxV + C_F ^ 2 * L_auxV) * ‖x - x'‖ := by
        set a := Ax (Fin.last N) (Fin.last N); set a' := Ax' (Fin.last N) (Fin.last N)
        set u := limitAuxVec gMinus gPlus γ₀ kPlus kMinus x
        set u' := limitAuxVec gMinus gPlus γ₀ kPlus kMinus x'
        have hid : a • u - a' • u' = (a - a') • u + a' • (u - u') := by
          rw [sub_smul, smul_sub]; abel
        rw [hid]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have ha : |a - a'| * ‖u‖ ≤ 2 * C_F ^ 2 * M_auxV * ‖x - x'‖ := by
          have ha_diff : |a - a'| ≤ 2 * C_F ^ 2 * ‖x - x'‖ :=
            (Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_frobenius_norm (Ax - Ax') (Fin.last N)
              (Fin.last N)).trans hA_lip
          calc |a - a'| * ‖u‖ ≤ (2 * C_F ^ 2 * ‖x - x'‖) * M_auxV :=
                mul_le_mul ha_diff (hauxV_b x hx) (norm_nonneg _) (by positivity)
            _ = 2 * C_F ^ 2 * M_auxV * ‖x - x'‖ := by ring
        have hb : |a'| * ‖u - u'‖ ≤ C_F ^ 2 * L_auxV * ‖x - x'‖ := by
          have ha'_b : |a'| ≤ C_F ^ 2 :=
            (Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_frobenius_norm Ax' (Fin.last N)
              (Fin.last N)).trans hAx'_b
          calc |a'| * ‖u - u'‖ ≤ C_F ^ 2 * (L_auxV * ‖x - x'‖) :=
                mul_le_mul ha'_b (hauxV_lip x hx x' hx') (norm_nonneg _) (sq_nonneg C_F)
            _ = C_F ^ 2 * L_auxV * ‖x - x'‖ := by ring
        linarith
      have htot : ‖(Matrix.toEuclideanLin (obliqueProjMat γ₀ x) vx -
            (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x)
              (Matrix.toEuclideanLin Ax eLast) +
            Ax (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x) -
            (Matrix.toEuclideanLin (obliqueProjMat γ₀ x') vx' -
            (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x')
              (Matrix.toEuclideanLin Ax' eLast) +
            Ax' (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x')‖ ≤
          ‖Matrix.toEuclideanLin (obliqueProjMat γ₀ x) vx -
            Matrix.toEuclideanLin (obliqueProjMat γ₀ x') vx'‖ +
          ‖(2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x)
              (Matrix.toEuclideanLin Ax eLast) -
            (2 : ℝ) • Matrix.toEuclideanLin (jacGammaLiftMat γ₀ x')
              (Matrix.toEuclideanLin Ax' eLast)‖ +
          ‖Ax (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x -
            Ax' (Fin.last N) (Fin.last N) • limitAuxVec gMinus gPlus γ₀ kPlus kMinus x'‖ := by
        have hid : ∀ p₁ p₂ p₃ q₁ q₂ q₃ : SpatialVec N,
            (p₁ - p₂ + p₃) - (q₁ - q₂ + q₃) = (p₁ - q₁) - (p₂ - q₂) + (p₃ - q₃) :=
          fun _ _ _ _ _ _ ↦ by abel
        rw [hid]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      exact htot.trans (by dsimp [L_b]; linarith)
    have hc_lip : |limitCoeffC c lam mu x - limitCoeffC c lam mu x'| ≤ ω_tilde ‖x - x'‖ := by
      rw [limitCoeffC_apply, limitCoeffC_apply]
      have hnn := norm_nonneg (x - x')
      have haux := hωa_nn ‖x - x'‖ hnn
      have hm : 0 ≤ max ‖x - x'‖ 0 := le_max_right _ _
      have hc1 : 0 ≤ C_F * Mβ₀ + Mβ₀ * C_F := by positivity
      have hc2 : 0 ≤ C_F ^ 2 * 2 * MDβ₀ + 2 * C_F ^ 2 * M_C := by positivity
      have h0 : 0 ≤ (C_F * Mβ₀ + Mβ₀ * C_F) * max ‖x - x'‖ 0 +
          (C_F ^ 2 * 2 * MDβ₀ + 2 * C_F ^ 2 * M_C) * max ‖x - x'‖ 0 +
          C_F ^ 2 * ω_aux ‖x - x'‖ := by positivity
      dsimp [ω_tilde]; linarith
    have hf_lip : |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x -
        limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x'| ≤ ω_tilde ‖x - x'‖ := by
      rw [limitForcing_apply, limitForcing_apply]
      have hmax_eq : max ‖x - x'‖ 0 = ‖x - x'‖ := max_eq_left (norm_nonneg _)
      have h1 : |(b lam mu (rowVecToThin x 0)).snd * β₀ x -
          (b lam mu (rowVecToThin x' 0)).snd * β₀ x'| ≤ (C_F * Mβ₀ + Mβ₀ * C_F) * ‖x - x'‖ := by
        set r₁ := (b lam mu (rowVecToThin x 0)).snd
        set r₂ := (b lam mu (rowVecToThin x' 0)).snd
        have hid : r₁ * β₀ x - r₂ * β₀ x' = r₁ * (β₀ x - β₀ x') + (r₁ - r₂) * β₀ x' := by ring
        have hr1 : |r₁| ≤ C_F :=
          (abs_snd_le_thinVec _).trans (hbddF _ (mem_thinProd_zero hx) lam mu).2.1
        have hrd : |r₁ - r₂| ≤ C_F * ‖x - x'‖ := by
          have heq : r₁ - r₂ = (b lam mu (rowVecToThin x 0) - b lam mu (rowVecToThin x' 0)).snd :=
            rfl
          rw [heq]; exact (abs_snd_le_thinVec _).trans hlb
        rw [hid]
        have ha : |r₁ * (β₀ x - β₀ x')| ≤ C_F * Mβ₀ * ‖x - x'‖ := by
          rw [abs_mul]
          calc |r₁| * |β₀ x - β₀ x'| ≤ C_F * (Mβ₀ * ‖x - x'‖) :=
                mul_le_mul hr1 (Real.norm_eq_abs _ ▸ hMβ₀_lip x hx x' hx') (abs_nonneg _) hCF.le
            _ = C_F * Mβ₀ * ‖x - x'‖ := by ring
        have hb : |(r₁ - r₂) * β₀ x'| ≤ Mβ₀ * C_F * ‖x - x'‖ := by
          rw [abs_mul]
          calc |r₁ - r₂| * |β₀ x'| ≤ (C_F * ‖x - x'‖) * Mβ₀ :=
                mul_le_mul hrd (Real.norm_eq_abs _ ▸ hMβ₀_b x' hx') (abs_nonneg _) (by positivity)
            _ = Mβ₀ * C_F * ‖x - x'‖ := by ring
        exact (abs_add_le _ _).trans (by linarith)
      have h2 : |(Ax * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace -
          (Ax' * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x').trace| ≤
          (C_F ^ 2 * 2 * MDβ₀ + 2 * C_F ^ 2 * M_C) * ‖x - x'‖ + C_F ^ 2 * ω_aux ‖x - x'‖ := by
        set Cx := limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x
        set Cx' := limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x'
        have hid : (Ax * Cx).trace - (Ax' * Cx').trace =
            (Ax * (Cx - Cx')).trace + ((Ax - Ax') * Cx').trace := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]; ring
        rw [hid]
        have hC_diff : ‖Cx - Cx'‖ ≤ ω_aux ‖x - x'‖ + 2 * MDβ₀ * ‖x - x'‖ :=
          (norm_limitLiftMatC_sub_le gMinus gPlus γ₀ β₀ lPlus lMinus x x').trans
            (add_le_add (hω_aux_bd x hx x' hx') (by linarith [hMDβ₀_lip x hx x' hx']))
        have hC'_b : ‖Cx'‖ ≤ M_C :=
          (norm_limitLiftMatC_le gMinus gPlus γ₀ β₀ lPlus lMinus x').trans
            (add_le_add (hauxS_b x' hx') (mul_le_mul_of_nonneg_left (hMDβ₀_b x' hx') zero_le_two))
        have ha : |(Ax * (Cx - Cx')).trace| ≤
            C_F ^ 2 * ω_aux ‖x - x'‖ + C_F ^ 2 * 2 * MDβ₀ * ‖x - x'‖ := by
          refine (abs_trace_mul_le_frobenius _ _).trans ?_
          calc ‖Ax‖ * ‖Cx - Cx'‖ ≤ C_F ^ 2 * (ω_aux ‖x - x'‖ + 2 * MDβ₀ * ‖x - x'‖) :=
                mul_le_mul hAx_b hC_diff (norm_nonneg _) (sq_nonneg C_F)
            _ = C_F ^ 2 * ω_aux ‖x - x'‖ + C_F ^ 2 * 2 * MDβ₀ * ‖x - x'‖ := by ring
        have hb : |((Ax - Ax') * Cx').trace| ≤ 2 * C_F ^ 2 * M_C * ‖x - x'‖ := by
          refine (abs_trace_mul_le_frobenius _ _).trans ?_
          calc ‖Ax - Ax'‖ * ‖Cx'‖ ≤ (2 * C_F ^ 2 * ‖x - x'‖) * M_C :=
                mul_le_mul hA_lip hC'_b (norm_nonneg _) (by positivity)
            _ = 2 * C_F ^ 2 * M_C * ‖x - x'‖ := by ring
        exact (abs_add_le _ _).trans (by linarith)
      have htot : |(f lam mu (rowVecToThin x 0) + (b lam mu (rowVecToThin x 0)).snd * β₀ x +
            (Ax * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace) -
            (f lam mu (rowVecToThin x' 0) + (b lam mu (rowVecToThin x' 0)).snd * β₀ x' +
            (Ax' * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x').trace)| ≤
          |f lam mu (rowVecToThin x 0) - f lam mu (rowVecToThin x' 0)| +
          |(b lam mu (rowVecToThin x 0)).snd * β₀ x -
            (b lam mu (rowVecToThin x' 0)).snd * β₀ x'| +
          |(Ax * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x).trace -
            (Ax' * limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x').trace| := by
        have hid : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ,
            (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) :=
          fun _ _ _ _ _ _ ↦ by ring
        rw [hid]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      dsimp [ω_tilde]; rw [hmax_eq]; linarith
    exact ⟨hσ_lip.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _)),
      hb_lip.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _)),
      hc_lip, hf_lip⟩

end LimitRegularity

end Papers.arxiv_2604_05578
