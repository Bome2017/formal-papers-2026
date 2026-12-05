module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Cao, Lihua Xie, "Element-based
   Formation Control: a Unified Perspective from Continuum Mechanics", arXiv:2604.04027 (v1),
   https://arxiv.org/abs/2604.04027v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import Papers.arxiv_2604_04027.Defs
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic

/-!
# Smoothness, Stress Gradients, and Second-Order Variations (`arXiv:2604.04027v1`)

Polar and fractional-power projection formulas and uniqueness on orientation-preserving matrices,
smoothness of the distortion energy densities and first Piola--Kirchhoff stress tensors, Envelope
Theorem derivations of the stress gradients and multi-agent configuration-space total-energy
gradients, and second-order Taylor variations of the rotation- and similarity-invariant distortion
energies at the identity deformation gradient under standard Lean axioms.

## Main declarations

- **Polar representation and uniqueness**: `projTR_eq_polarFactor_of_det_pos`,
  `norm_sub_sq_eq_psiTR_iff_of_det_pos`, `projTR_eq_mul_posSemidefRpow_of_det_pos`,
  `isLeast_psiTRS_of_det_pos`.
- **Smoothness**: `contDiff_psiT`, `contDiff_psiTS`, `contDiff_psiDE`, `contDiffOn_projTR_det_pos`,
  `contDiffOn_psiTR_det_pos`, `contDiffOn_projTRS_det_pos`, `contDiffOn_psiTRS_det_pos`.
- **Envelope theorem and gradients**: `inner_sub_projTS_fderiv_eq_zero`,
  `inner_sub_projTR_fderiv_eq_zero`, `inner_sub_projTRS_fderiv_eq_zero`,
  `hasGradientAt_totalEnergy_psiT`, `hasGradientAt_totalEnergy_psiTS`,
  `hasGradientAt_totalEnergy_psiTR_of_det_pos`, `hasGradientAt_totalEnergy_psiTRS_of_det_pos`,
  `hasGradientAt_totalEnergy_psiDE`.
- **Second-order variations**: `fderiv_projTR_one_apply`, `fderiv_stressTR_one_apply`,
  `fderiv_projTRS_one_apply`, `fderiv_stressTRS_one_apply`,
  `psiTR_one_add_sub_infinitesimalStrain_isLittleO`,
  `psiTRS_one_add_sub_deviatoric_infinitesimalStrain_isLittleO`.

## Source correspondence

- `main.tex` (`arXiv:2604.04027v1`), Section III-B and Appendix B: Envelope Theorem orthogonality,
  first Piola--Kirchhoff stress derivatives, and multi-agent configuration-space energy gradients.
- Appendix A: Polar factor and fractional-power representation of `Proj_TR`
  and `Proj_TRS` and uniqueness on `{F | 0 < F.det}`.
- Appendices D & E: Linearization of `Proj_TR`, `Proj_TRS`,
  `P_TR`, and `P_TRS` at `F = I`, and second-order infinitesimal-strain and deviatoric-strain
  Taylor approximations of `Ψ_TR(I + H)` and `Ψ_TRS(I + H)`.

## Formalization Notes

- For `F` with `det F < 0` or rank-deficient `F`, `Proj_TR` fails uniqueness and `Ψ_TR` fails
  differentiability (e.g. `diag(1, -1)`); uniqueness, smoothness, and Envelope differentiation hold
  on the open orientation-preserving locus `{F | 0 < F.det}`.
  See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_04027

open Matrix Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace Gradient Topology Asymptotics

/-! ### 1. Polar Decomposition, Fractional-Power Formula, and Uniqueness on `{F | 0 < F.det}` -/

section PolarAndUniqueness
variable {d : ℕ}

private def entryCLM (d : ℕ) (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j
private def transposeCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := fun _ _ ↦ by rw [Matrix.transpose_smul]; rfl }
    1 fun M ↦ by change ‖Mᵀ‖ ≤ 1 * ‖M‖; simp

/-- Orientation-preserving matrices `{F | 0 < F.det}` form an open subset of matrices. -/
theorem isOpen_det_pos (d : ℕ) : IsOpen {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} :=
  isOpen_lt continuous_const (Continuous.matrix_det continuous_id)
private lemma posDef_transpose_mul_self_of_det_ne_zero {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : F.det ≠ 0) : (Fᵀ * F).PosDef :=
  Matrix.rightCauchyGreen_def F ▸ Matrix.posDef_rightCauchyGreen_iff_det_ne_zero.mpr hdet

private lemma projTR_and_unique_aux {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    projTR F = PaperLib.Matrix.polarFactor F ∧
      ∀ Q ∈ orthogonalGroup (Fin d) ℝ, ‖F - Q‖ ^ 2 = psiTR F ↔ Q = projTR F := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD F
  obtain ⟨hU, hV, hs_nn, _, hF⟩ := (D.isFullSVD_iff F).mp hD
  let σ : Fin d → ℝ := fun i ↦ D.s (Fin.cast (min_self d).symm i)
  have hsig : D.sigmaMatrix = diagonal σ := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte, σ]; congr 1
    · simp [hij, Fin.val_ne_of_ne hij]
  have hF_eq : F = D.U * diagonal σ * D.Vᵀ := by rw [hF, Matrix.FullSVD.eval_def, hsig]
  have hdet_eq : F.det = (D.U * D.Vᵀ).det * ∏ i : Fin d, σ i := by
    rw [hF_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul]; ring
  have hprod_ne : (∏ i : Fin d, σ i) ≠ 0 := fun hp ↦
    hdet.ne' (by rw [hp, mul_zero] at hdet_eq; exact hdet_eq)
  have hσ_pos : ∀ i : Fin d, 0 < σ i := fun i ↦ lt_of_le_of_ne (hs_nn _)
    (Ne.symm ((Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)))
  have hprod_pos : 0 < ∏ i : Fin d, σ i := Finset.prod_pos fun i _ ↦ hσ_pos i
  have hUV_det_pos : 0 < (D.U * D.Vᵀ).det := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hprod_pos.le]
  have hkSign : Matrix.kabschSign D.U D.V = 1 := by
    have hks := Matrix.kabschSign_eq_det_mul_transpose hU hV
    rcases Matrix.kabschSign_eq_one_or_neg_one D.U D.V with h1 | hm1
    · exact h1
    · linarith
  have hUV_SO : D.U * D.Vᵀ ∈ specialOrthogonalGroup (Fin d) ℝ := by
    simpa [Matrix.kabschRotation_def, hkSign, Matrix.kabschDiag_one] using
      Matrix.kabschRotation_mem_specialOrthogonalGroup hU hV
  have hUtU : D.Uᵀ * D.U = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  have hpolar :=
    PaperLib.Matrix.polarFactor_eq_mul_transpose_of_real_svd_pos hUtU hVtV hσ_pos hF_eq
  have hFt : Fᵀ = D.V * diagonal σ * D.Uᵀ := by
    rw [hF_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hMax : Matrix.traceMaximizerSet Fᵀ = {D.U * D.Vᵀ} :=
    Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hVtV hUtU (fun i ↦ (hσ_pos i).le)
      hFt (by rw [Matrix.det_transpose]; exact hdet.ne')
  set c₀ := ‖F‖ ^ 2 + ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 - 2 * Matrix.nuclearNorm Fᵀ
  have hiff_c₀ : ∀ Q ∈ orthogonalGroup (Fin d) ℝ,
      ‖F - Q‖ ^ 2 = c₀ ↔ Q = D.U * D.Vᵀ := fun Q hQ ↦ by
    simpa only [Matrix.one_mul, Matrix.mul_one, hMax, Set.mem_singleton_iff] using
      Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet F 1
        ((mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ)
  have hge_c₀ : ∀ Q ∈ orthogonalGroup (Fin d) ℝ, c₀ ≤ ‖F - Q‖ ^ 2 := fun Q hQ ↦ by
    simpa only [Matrix.one_mul, Matrix.mul_one] using
      Matrix.frobenius_sub_mul_sq_ge F 1 ((mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ)
  have hUV_eq := (hiff_c₀ (D.U * D.Vᵀ) (mem_specialOrthogonalGroup_iff.mp hUV_SO).1).mpr rfl
  have hpsi_eq : psiTR F = c₀ := le_antisymm
    (hUV_eq ▸ (isLeast_psiTR F).2 ⟨D.U * D.Vᵀ, hUV_SO, rfl⟩)
    (psiTR_def F ▸ hge_c₀ (projTR F) (projTR_mem_orthogonalGroup F))
  have hproj_eq : projTR F = D.U * D.Vᵀ :=
    (hiff_c₀ (projTR F) (projTR_mem_orthogonalGroup F)).mp (by rw [← psiTR_def, hpsi_eq])
  exact ⟨hproj_eq.trans hpolar.symm, fun Q hQ ↦ by rw [hpsi_eq, hiff_c₀ Q hQ, hproj_eq]⟩

/-- On `{F | 0 < F.det}`, the `SO(d)` Procrustes projection `projTR F` equals `F.polarFactor`. -/
theorem projTR_eq_polarFactor_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    projTR F = PaperLib.Matrix.polarFactor F := (projTR_and_unique_aux hdet).1
/-- Uniqueness of the `SO(d)` Procrustes distance minimizer when `0 < F.det`. -/
theorem norm_sub_sq_eq_psiTR_iff_of_det_pos {F R : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) (hR : R ∈ specialOrthogonalGroup (Fin d) ℝ) :
    ‖F - R‖ ^ 2 = psiTR F ↔ R = projTR F :=
  (projTR_and_unique_aux hdet).2 R (mem_specialOrthogonalGroup_iff.mp hR).1
/-- Uniqueness of the `SO(d)` Procrustes trace maximizer when `0 < F.det`. -/
theorem eq_projTR_of_mem_specialOrthogonalGroup_of_trace_ge_of_det_pos
    {F R : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det)
    (hR : R ∈ specialOrthogonalGroup (Fin d) ℝ)
    (htr : ((projTR F)ᵀ * F).trace ≤ (Rᵀ * F).trace) : R = projTR F := by
  have htr_eq := le_antisymm (trace_transpose_mul_le_projTR F hR) htr
  refine (norm_sub_sq_eq_psiTR_iff_of_det_pos hdet hR).mp ?_
  have hexp := frobenius_sub_smul_sq_of_mem_orthogonalGroup (F := F)
    ((mem_specialOrthogonalGroup_iff.mp hR).1) 1
  simp only [one_smul, one_pow, mul_one, one_mul] at hexp
  rw [psiTR_eq_trace_formula, hexp, htr_eq]; ring
open scoped MatrixOrder in
private lemma sqrt_eq_posSemidefRpow_half {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A = Matrix.posSemidefRpow (1 / 2) A := by
  rw [CFC.sqrt_eq_iff A (Matrix.posSemidefRpow (1 / 2) A) hA.nonneg
    (Matrix.posSemidefRpow_posSemidef hA (1 / 2)).nonneg,
    Matrix.posSemidefRpow_mul_posSemidefRpow hA, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Matrix.posSemidefRpow_one hA.isHermitian]
private lemma projTR_transpose_mul_eq_posSemidefRpow_half {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) : (projTR F)ᵀ * F = Matrix.posSemidefRpow (1 / 2) (Fᵀ * F) := by
  have hpd := posDef_transpose_mul_self_of_det_ne_zero hdet.ne'
  rw [projTR_eq_polarFactor_of_det_pos hdet,
    PaperLib.Matrix.transpose_polarFactor_mul_self_eq_sqrt,
    sqrt_eq_posSemidefRpow_half hpd.posSemidef]

/-- Fractional-power polar formula `projTR F = F * (Fᵀ * F)^{-1/2}` on `{F | 0 < F.det}`. -/
theorem projTR_eq_mul_posSemidefRpow_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) : projTR F = F * Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F) := by
  have hpd := posDef_transpose_mul_self_of_det_ne_zero hdet.ne'
  have hmul : projTR F * Matrix.posSemidefRpow (1 / 2) (Fᵀ * F) = F := by
    rw [projTR_eq_polarFactor_of_det_pos hdet, ← sqrt_eq_posSemidefRpow_half hpd.posSemidef,
      PaperLib.Matrix.polarFactor_mul_sqrt_transpose_mul_self]
  calc projTR F = projTR F * Matrix.posSemidefRpow 0 (Fᵀ * F) := by
        rw [Matrix.posSemidefRpow_zero_of_posDef hpd, Matrix.mul_one]
    _ = projTR F * (Matrix.posSemidefRpow (1 / 2) (Fᵀ * F) *
          Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F)) := by
          rw [Matrix.posSemidefRpow_mul_posSemidefRpow hpd.posSemidef,
            show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num]
    _ = F * Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F) := by rw [← Matrix.mul_assoc, hmul]

theorem trace_projTR_transpose_mul_pos_of_det_pos [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) : 0 < ((projTR F)ᵀ * F).trace := by
  have hpd : ((projTR F)ᵀ * F).PosDef := projTR_transpose_mul_eq_posSemidefRpow_half hdet ▸
    Matrix.posSemidefRpow_posDef (posDef_transpose_mul_self_of_det_ne_zero hdet.ne') (1 / 2)
  exact Finset.sum_pos (fun _ _ ↦ hpd.diag_pos)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos d)))
theorem scaleTRS_pos_of_det_pos [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    0 < scaleTRS F :=
  scaleTRS_def F ▸ div_pos (trace_projTR_transpose_mul_pos_of_det_pos hdet)
    (Nat.cast_pos.mpr (NeZero.pos d))
theorem projTRS_mem_similarityCone_of_det_pos [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) : projTRS F ∈ similarityCone d :=
  mem_similarityCone_iff.mpr ⟨scaleTRS F, scaleTRS_pos_of_det_pos hdet, projTR F,
    projTR_mem_specialOrthogonalGroup F, projTRS_def F⟩

/-- For `d ≥ 1` and `0 < F.det`, `psiTRS F` is attained as the minimum over `similarityCone d`. -/
theorem isLeast_psiTRS_of_det_pos [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    IsLeast ((fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖F - X‖ ^ 2) '' similarityCone d)
      (psiTRS F) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine ⟨⟨projTRS F, projTRS_mem_similarityCone_of_det_pos hdet, (psiTRS_def F).symm⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩; obtain ⟨s, hs, Q, hQ, rfl⟩ := mem_similarityCone_iff.mp hX; dsimp only
  rw [frobenius_sub_smul_sq_of_mem_orthogonalGroup ((mem_specialOrthogonalGroup_iff.mp hQ).1) s,
    psiTRS_eq_trace_formula]
  set trMax := ((projTR F)ᵀ * F).trace
  have hlin : 2 * s * (Qᵀ * F).trace ≤ 2 * s * trMax :=
    mul_le_mul_of_nonneg_left (trace_transpose_mul_le_projTR F hQ) (by positivity)
  have hsq : 0 ≤ (d : ℝ) * (s - trMax / (d : ℝ)) ^ 2 := by positivity
  have hid : ‖F‖ ^ 2 - trMax ^ 2 / (d : ℝ) + (d : ℝ) * (s - trMax / (d : ℝ)) ^ 2 =
      ‖F‖ ^ 2 - 2 * s * trMax + s ^ 2 * (d : ℝ) := by field_simp [hd_ne]; ring
  linarith

end PolarAndUniqueness

/-! ### 2. Smoothness of Projections, Distortion Energies, and Stress Tensors -/

section Smoothness
variable {d : ℕ}

private lemma contDiff_frobenius_norm_sq {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖M‖ ^ 2) := by
  rw [show (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖M‖ ^ 2) =
      fun M ↦ ∑ i : Fin d, ∑ j : Fin d, entryCLM d j i M * entryCLM d j i M from by
    ext M; rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]; rfl]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (entryCLM d j i).contDiff.mul (entryCLM d j i).contDiff

private def projTSCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ((d : ℝ)⁻¹ • ∑ i : Fin d, entryCLM d i i).smulRight (1 : Matrix (Fin d) (Fin d) ℝ)

private lemma projTSCLM_eq (d : ℕ) :
    ⇑(projTSCLM d) = (projTS : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  ext M a b; simp only [projTSCLM, ContinuousLinearMap.smulRight_apply, smul_apply, sum_apply,
    projTS_def, scaleTS_def, div_eq_inv_mul, Matrix.trace, Matrix.diag_apply]; rfl

theorem contDiff_psiT : ContDiff ℝ (⊤ : ℕ∞) (psiT : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  rw [funext psiT_def]; exact contDiff_frobenius_norm_sq.comp (contDiff_id.sub contDiff_const)
theorem contDiff_stressT :
    ContDiff ℝ (⊤ : ℕ∞) (stressT : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [show (stressT : Matrix (Fin d) (Fin d) ℝ → _) = fun F ↦ (2 : ℝ) • (F - 1) from
    funext fun F ↦ by rw [stressT_def, projT_def]]
  exact (contDiff_id.sub contDiff_const).const_smul (2 : ℝ)
theorem contDiff_psiTS : ContDiff ℝ (⊤ : ℕ∞) (psiTS : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  rw [funext psiTS_def, ← projTSCLM_eq]
  exact contDiff_frobenius_norm_sq.comp (contDiff_id.sub (projTSCLM d).contDiff)
theorem contDiff_stressTS :
    ContDiff ℝ (⊤ : ℕ∞) (stressTS : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [funext stressTS_def, ← projTSCLM_eq]
  exact (contDiff_id.sub (projTSCLM d).contDiff).const_smul (2 : ℝ)
theorem contDiff_psiDE : ContDiff ℝ (⊤ : ℕ∞) (psiDE : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  rw [funext psiDE_def]; exact contDiff_frobenius_norm_sq
theorem contDiff_stressDE :
    ContDiff ℝ (⊤ : ℕ∞) (stressDE : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [funext stressDE_def]; exact contDiff_id.const_smul (2 : ℝ)

/-- Smoothness of `projTR` on `{F | 0 < F.det}` via fractional matrix power `(Fᵀ * F)^{-1/2}`. -/
theorem contDiffOn_projTR_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) projTR {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  let U : Set (Matrix (Fin d) (Fin d) ℝ) := {F | 0 < F.det}
  have hFtF : ContDiff ℝ (⊤ : ℕ∞) (fun F : Matrix (Fin d) (Fin d) ℝ ↦ Fᵀ * F) :=
    (transposeCLM d).contDiff.mul contDiff_id
  have hL : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun F : Matrix (Fin d) (Fin d) ℝ ↦
      (Fᵀ * F) i j) U := fun i j ↦ ((entryCLM d i j).contDiff.comp hFtF).contDiffOn
  have hrpow := fun i j ↦
    Matrix.contDiffOn_posSemidefRpow_apply_of_posDef (k := (⊤ : ℕ∞)) (-1 / 2) hL
      (fun _ (hF : 0 < _) ↦ posDef_transpose_mul_self_of_det_ne_zero hF.ne') i j
  have hrpow_mat : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun F : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F)) U := by
    rw [show (fun F : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F)) =
        fun F ↦ ∑ i : Fin d, ∑ j : Fin d,
          Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F) i j • Matrix.single i j (1 : ℝ) from by
      ext F a b
      conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.posSemidefRpow (-1 / 2) (Fᵀ * F))]
      simp [Matrix.smul_single]]
    exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hrpow i j).smul contDiffOn_const
  exact (contDiffOn_id.mul hrpow_mat).congr fun F hF ↦ projTR_eq_mul_posSemidefRpow_of_det_pos hF
private lemma diffAt_of_det_pos {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Matrix (Fin d) (Fin d) ℝ → G}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det})
    {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) : DifferentiableAt ℝ f F :=
  (hf.contDiffAt ((isOpen_det_pos d).mem_nhds hdet)).differentiableAt (by simp)
theorem differentiableAt_projTR_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    DifferentiableAt ℝ projTR F := diffAt_of_det_pos contDiffOn_projTR_det_pos hdet
theorem contDiffOn_scaleTRS_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) scaleTRS {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := ∑ i : Fin d, entryCLM d i i
  rw [show (scaleTRS : Matrix (Fin d) (Fin d) ℝ → ℝ) =
      fun F ↦ trCLM (transposeCLM d (projTR F) * F) / (d : ℝ) from by
    ext F; rw [scaleTRS_def, Matrix.trace, sum_apply]; rfl]
  exact (trCLM.contDiff.comp_contDiffOn (((transposeCLM d).contDiff.comp_contDiffOn
    contDiffOn_projTR_det_pos).mul contDiffOn_id)).div_const (d : ℝ)
theorem differentiableAt_scaleTRS_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    DifferentiableAt ℝ scaleTRS F := diffAt_of_det_pos contDiffOn_scaleTRS_det_pos hdet
theorem contDiffOn_projTRS_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) projTRS {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  rw [funext projTRS_def]; exact contDiffOn_scaleTRS_det_pos.smul contDiffOn_projTR_det_pos
theorem differentiableAt_projTRS_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    DifferentiableAt ℝ projTRS F := diffAt_of_det_pos contDiffOn_projTRS_det_pos hdet
theorem contDiffOn_psiTR_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) psiTR {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  rw [funext psiTR_def]
  exact contDiff_frobenius_norm_sq.comp_contDiffOn (contDiffOn_id.sub contDiffOn_projTR_det_pos)
theorem contDiffOn_stressTR_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) stressTR {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  rw [funext stressTR_def]; exact (contDiffOn_id.sub contDiffOn_projTR_det_pos).const_smul (2 : ℝ)
theorem contDiffOn_psiTRS_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) psiTRS {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  rw [funext psiTRS_def]
  exact contDiff_frobenius_norm_sq.comp_contDiffOn (contDiffOn_id.sub contDiffOn_projTRS_det_pos)
theorem contDiffOn_stressTRS_det_pos :
    ContDiffOn ℝ (⊤ : ℕ∞) stressTRS {F : Matrix (Fin d) (Fin d) ℝ | 0 < F.det} := by
  rw [funext stressTRS_def]
  exact (contDiffOn_id.sub contDiffOn_projTRS_det_pos).const_smul (2 : ℝ)

end Smoothness

/-! ### 3. Envelope Theorem, Stress Gradients, and Configuration-Space Gradients -/

section EnvelopeAndGradients
variable {d : ℕ}

private lemma frobenius_real_inner_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
private lemma frobenius_real_inner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]
private lemma hasFDerivAt_frobenius_norm_sq (M : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖X‖ ^ 2)
      (Matrix.frobeniusInnerCLM ((2 : ℝ) • M)) M := by
  rw [show (fun X : Matrix (Fin d) (Fin d) ℝ ↦ ‖X‖ ^ 2) =
      fun X ↦ ∑ i : Fin d, ∑ j : Fin d, entryCLM d i j X * entryCLM d i j X from by
    ext X; rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]; rfl]
  refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    (entryCLM d i j).hasFDerivAt.mul (entryCLM d i j).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  have hlhs : (∑ i : Fin d, ∑ j : Fin d,
      (entryCLM d i j M • entryCLM d i j + entryCLM d i j M • entryCLM d i j)) H =
      ∑ i : Fin d, ∑ j : Fin d, (M i j * H i j + M i j * H i j) := by simp [sum_apply]; rfl
  have hrhs : Matrix.frobeniusInnerCLM ((2 : ℝ) • M) H =
      ∑ i : Fin d, ∑ j : Fin d, ((2 : ℝ) • M) i j * H i j := by
    rw [Matrix.frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  refine hlhs.trans (Eq.trans (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_) hrhs.symm)
  simp only [Matrix.smul_apply, smul_eq_mul]; ring
private lemma hasFDerivAt_norm_sub_sq_of_orth
    {P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {P' : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hP : HasFDerivAt P P' F) (horth : ∀ H, ⟪F - P F, P' H⟫_ℝ = 0) :
    HasFDerivAt (fun X ↦ ‖X - P X‖ ^ 2) (Matrix.frobeniusInnerCLM ((2 : ℝ) • (F - P F))) F := by
  refine ((hasFDerivAt_frobenius_norm_sq (F - P F)).comp F
    ((hasFDerivAt_id F).sub hP)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  refine (Matrix.frobeniusInnerCLM_apply ((2 : ℝ) • (F - P F)) (H - P' H)).trans
    (Eq.trans ?_ (Matrix.frobeniusInnerCLM_apply ((2 : ℝ) • (F - P F)) H).symm)
  rw [inner_sub_right, frobenius_real_inner_smul_left (2 : ℝ) (F - P F) (P' H), horth H,
    mul_zero, sub_zero]

theorem hasFDerivAt_psiT (F : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt psiT (Matrix.frobeniusInnerCLM (stressT F)) F := by
  rw [funext psiT_def, stressT_def, projT_def]
  exact hasFDerivAt_norm_sub_sq_of_orth
    (hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) F) (fun _ ↦ by simp)
theorem hasGradientAt_psiT (F : Matrix (Fin d) (Fin d) ℝ) : HasGradientAt psiT (stressT F) F :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr (hasFDerivAt_psiT F)
theorem hasFDerivAt_psiDE (F : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt psiDE (Matrix.frobeniusInnerCLM (stressDE F)) F := by
  have h := hasFDerivAt_frobenius_norm_sq F; rwa [← funext psiDE_def, ← stressDE_def] at h
theorem hasGradientAt_psiDE (F : Matrix (Fin d) (Fin d) ℝ) : HasGradientAt psiDE (stressDE F) F :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr (hasFDerivAt_psiDE F)
/-- Envelope orthogonality for the scaling-invariant projection `projTS`. -/
theorem inner_sub_projTS_fderiv_eq_zero [NeZero d] (F H : Matrix (Fin d) (Fin d) ℝ) :
    ⟪F - projTS F, projTS H⟫_ℝ = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [show F - projTS F = Elasticity.deviatoric F from by
      rw [projTS_def, scaleTS_def, Elasticity.deviatoric_def, smul_smul, Fintype.card_fin,
        div_eq_inv_mul, mul_comm],
    projTS_def, frobenius_real_inner_smul_right, Elasticity.frobenius_inner_deviatoric_one,
    mul_zero]
theorem hasFDerivAt_psiTS [NeZero d] (F : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt psiTS (Matrix.frobeniusInnerCLM (stressTS F)) F := by
  rw [funext psiTS_def, stressTS_def]
  exact hasFDerivAt_norm_sub_sq_of_orth (projTSCLM_eq d ▸ (projTSCLM d).hasFDerivAt)
    (fun H ↦ by rw [projTSCLM_eq]; exact inner_sub_projTS_fderiv_eq_zero F H)
theorem hasGradientAt_psiTS [NeZero d] (F : Matrix (Fin d) (Fin d) ℝ) :
    HasGradientAt psiTS (stressTS F) F :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr (hasFDerivAt_psiTS F)

/-- Tangent-space skew-symmetry of `(projTR F)ᵀ * fderiv ℝ projTR F H` when `0 < F.det`. -/
theorem transpose_projTR_transpose_mul_fderiv_projTR {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) (H : Matrix (Fin d) (Fin d) ℝ) :
    ((projTR F)ᵀ * fderiv ℝ projTR F H)ᵀ = -((projTR F)ᵀ * fderiv ℝ projTR F H) := by
  have hP := (differentiableAt_projTR_of_det_pos hdet).hasFDerivAt
  have hconst : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (projTR X)ᵀ * projTR X)
      (0 : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ) F := by
    rw [show (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (projTR X)ᵀ * projTR X) = fun _ ↦ 1 from
      funext fun X ↦ (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (projTR_mem_orthogonalGroup X)]
    exact hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) F
  have h0 := ContinuousLinearMap.ext_iff.mp
    ((((transposeCLM d).hasFDerivAt.comp F hP).mul' hP).unique hconst) H
  change (projTR F)ᵀ * fderiv ℝ projTR F H + (fderiv ℝ projTR F H)ᵀ * projTR F = 0 at h0
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact eq_neg_of_add_eq_zero_right h0
private lemma trace_mul_eq_zero_of_isSymm_of_skew {S A : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (hA : Aᵀ = -A) : (S * A).trace = 0 := by
  have h : (S * A).trace = -(S * A).trace := by
    calc (S * A).trace = (S * A)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = ((-A) * S).trace := by rw [Matrix.transpose_mul, hA, hS.eq]
      _ = -(S * A).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith
/-- Envelope orthogonality `⟪F - projTR F, fderiv ℝ projTR F H⟫_ℝ = 0` when `0 < F.det`. -/
theorem inner_sub_projTR_fderiv_eq_zero {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) (H : Matrix (Fin d) (Fin d) ℝ) :
    ⟪F - projTR F, fderiv ℝ projTR F H⟫_ℝ = 0 := by
  let R := projTR F; let S := Rᵀ * (F - R)
  have hR_orth := projTR_mem_orthogonalGroup F
  have hRRt : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hR_orth
  have hRtR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR_orth
  have hS_symm : S.IsSymm := by
    rw [show S = Rᵀ * F - 1 from by dsimp only [S]; rw [Matrix.mul_sub, hRtR]]
    exact (projTR_transpose_mul_eq_posSemidefRpow_half hdet ▸
      Matrix.isSymm_posSemidefRpow (1 / 2) (Fᵀ * F)).sub Matrix.isSymm_one
  have hSR : (F - R)ᵀ * R = S := by
    calc (F - R)ᵀ * R = Sᵀ := by dsimp only [S]; rw [Matrix.transpose_mul, transpose_transpose]
      _ = S := hS_symm.eq
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    show (F - R)ᵀ * fderiv ℝ projTR F H = S * (Rᵀ * fderiv ℝ projTR F H) from by
      rw [← hSR, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRRt, Matrix.one_mul]]
  exact trace_mul_eq_zero_of_isSymm_of_skew hS_symm
    (transpose_projTR_transpose_mul_fderiv_projTR hdet H)
theorem hasFDerivAt_psiTR_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    HasFDerivAt psiTR (Matrix.frobeniusInnerCLM (stressTR F)) F := by
  rw [funext psiTR_def, stressTR_def]
  exact hasFDerivAt_norm_sub_sq_of_orth
    (differentiableAt_projTR_of_det_pos hdet).hasFDerivAt (inner_sub_projTR_fderiv_eq_zero hdet)
theorem hasGradientAt_psiTR_of_det_pos {F : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < F.det) :
    HasGradientAt psiTR (stressTR F) F :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr (hasFDerivAt_psiTR_of_det_pos hdet)
/-- Envelope orthogonality of `projTRS` when `d ≥ 1` and `0 < F.det`. -/
theorem inner_sub_projTRS_fderiv_eq_zero [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) (H : Matrix (Fin d) (Fin d) ℝ) :
    ⟪F - projTRS F, fderiv ℝ projTRS F H⟫_ℝ = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hP : HasFDerivAt projTRS
      (scaleTRS F • fderiv ℝ projTR F + (fderiv ℝ scaleTRS F).smulRight (projTR F)) F := by
    rw [funext projTRS_def]
    exact (differentiableAt_scaleTRS_of_det_pos hdet).hasFDerivAt.smul
      (differentiableAt_projTR_of_det_pos hdet).hasFDerivAt
  have hfderiv : fderiv ℝ projTRS F H =
      scaleTRS F • fderiv ℝ projTR F H + fderiv ℝ scaleTRS F H • projTR F := by
    rw [hP.fderiv]; rfl
  have horth_R : ⟪F - projTRS F, projTR F⟫_ℝ = 0 := by
    rw [projTRS_def, inner_sub_left, frobenius_real_inner_smul_left, real_inner_comm (projTR F) F,
      frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial,
      (mem_orthogonalGroup_iff' (Fin d) ℝ).mp (projTR_mem_orthogonalGroup F), Matrix.trace_one,
      Fintype.card_fin, scaleTRS_def, div_mul_cancel₀ _ hd_ne, sub_self]
  have horth_dR : ⟪projTR F, fderiv ℝ projTR F H⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.one_mul] using trace_mul_eq_zero_of_isSymm_of_skew Matrix.isSymm_one
      (transpose_projTR_transpose_mul_fderiv_projTR hdet H)
  have hsplit : F - projTRS F = (F - projTR F) + (1 - scaleTRS F) • projTR F := by
    rw [projTRS_def, sub_smul, one_smul]; abel
  rw [hfderiv, inner_add_right, frobenius_real_inner_smul_right, frobenius_real_inner_smul_right,
    horth_R, mul_zero, add_zero, hsplit, inner_add_left, frobenius_real_inner_smul_left,
    inner_sub_projTR_fderiv_eq_zero hdet H, horth_dR, mul_zero, add_zero, mul_zero]
theorem hasFDerivAt_psiTRS_of_det_pos [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) : HasFDerivAt psiTRS (Matrix.frobeniusInnerCLM (stressTRS F)) F := by
  rw [funext psiTRS_def, stressTRS_def]
  exact hasFDerivAt_norm_sub_sq_of_orth
    (differentiableAt_projTRS_of_det_pos hdet).hasFDerivAt (inner_sub_projTRS_fderiv_eq_zero hdet)
theorem hasGradientAt_psiTRS_of_det_pos [NeZero d] {F : Matrix (Fin d) (Fin d) ℝ}
    (hdet : 0 < F.det) : HasGradientAt psiTRS (stressTRS F) F :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr (hasFDerivAt_psiTRS_of_det_pos hdet)

section ConfigGradients
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

private lemma hasFDerivAt_totalEnergy_aux (F : SimplicialFormation V E d)
    (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ) {Ψ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {P_fn : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ} (p : Config V d)
    (hΨ : ∀ e : E, HasFDerivAt Ψ
      (Matrix.frobeniusInnerCLM (P_fn (deformationGrad F q p.ofLp e)))
      (deformationGrad F q p.ofLp e)) :
    HasFDerivAt (totalEnergy F q w Ψ) (innerSL ℝ (-controlField F q w P_fn p)) p := by
  rw [show totalEnergy F q w Ψ =
      fun x : Config V d ↦ ∑ e : E, w e * Ψ (deformationGradCLM F q e x) from by
    ext x; rw [totalEnergy_def]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [deformationGradCLM_apply]]
  have hcomp : ∀ e : E, HasFDerivAt (fun x : Config V d ↦ w e * Ψ (deformationGradCLM F q e x))
      (w e • ((Matrix.frobeniusInnerCLM (P_fn (deformationGrad F q p.ofLp e))).comp
        (deformationGradCLM F q e))) p := fun e ↦ by
    let Pe := P_fn (deformationGrad F q p.ofLp e)
    have he : HasFDerivAt Ψ (Matrix.frobeniusInnerCLM Pe) (deformationGrad F q p.ofLp e) := hΨ e
    rw [← deformationGradCLM_apply F q e p] at he
    exact (he.comp p (deformationGradCLM F q e).hasFDerivAt).const_mul (w e)
  refine (HasFDerivAt.fun_sum fun e _ ↦ hcomp e).congr_fderiv ?_
  ext u; rw [sum_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, deformationGradCLM_apply,
    Matrix.frobeniusInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, controlField_def, neg_neg,
    sum_inner, real_inner_smul_left, inner_elemForce_eq]

private lemma hasGradientAt_of_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g x : H} (hf : HasFDerivAt f (innerSL ℝ g) x) :
    HasGradientAt f g x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hf.congr_fderiv (by ext u; simp [InnerProductSpace.toDual_apply_apply]))

section AllDim
variable (F : SimplicialFormation V E d) (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)

theorem hasFDerivAt_totalEnergy_psiT (p : Config V d) :
    HasFDerivAt (totalEnergy F q w psiT) (innerSL ℝ (-controlField F q w stressT p)) p :=
  hasFDerivAt_totalEnergy_aux F q w p fun e ↦ hasFDerivAt_psiT (deformationGrad F q p.ofLp e)
theorem hasGradientAt_totalEnergy_psiT (p : Config V d) :
    HasGradientAt (totalEnergy F q w psiT) (-controlField F q w stressT p) p :=
  hasGradientAt_of_innerSL (hasFDerivAt_totalEnergy_psiT F q w p)
theorem gradient_totalEnergy_psiT (p : Config V d) :
    ∇ (totalEnergy F q w psiT) p = -controlField F q w stressT p :=
  (hasGradientAt_totalEnergy_psiT F q w p).gradient
theorem hasFDerivAt_totalEnergy_psiDE (p : Config V d) :
    HasFDerivAt (totalEnergy F q w psiDE) (innerSL ℝ (-controlField F q w stressDE p)) p :=
  hasFDerivAt_totalEnergy_aux F q w p fun e ↦ hasFDerivAt_psiDE (deformationGrad F q p.ofLp e)
theorem hasGradientAt_totalEnergy_psiDE (p : Config V d) :
    HasGradientAt (totalEnergy F q w psiDE) (-controlField F q w stressDE p) p :=
  hasGradientAt_of_innerSL (hasFDerivAt_totalEnergy_psiDE F q w p)
theorem gradient_totalEnergy_psiDE (p : Config V d) :
    ∇ (totalEnergy F q w psiDE) p = -controlField F q w stressDE p :=
  (hasGradientAt_totalEnergy_psiDE F q w p).gradient
theorem hasFDerivAt_totalEnergy_psiTR_of_det_pos {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) :
    HasFDerivAt (totalEnergy F q w psiTR) (innerSL ℝ (-controlField F q w stressTR p)) p :=
  hasFDerivAt_totalEnergy_aux F q w p fun e ↦ hasFDerivAt_psiTR_of_det_pos (hdet e)
theorem hasGradientAt_totalEnergy_psiTR_of_det_pos {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) :
    HasGradientAt (totalEnergy F q w psiTR) (-controlField F q w stressTR p) p :=
  hasGradientAt_of_innerSL (hasFDerivAt_totalEnergy_psiTR_of_det_pos F q w hdet)
theorem gradient_totalEnergy_psiTR_of_det_pos {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) :
    ∇ (totalEnergy F q w psiTR) p = -controlField F q w stressTR p :=
  (hasGradientAt_totalEnergy_psiTR_of_det_pos F q w hdet).gradient
end AllDim

section PositiveDim
variable [NeZero d] (F : SimplicialFormation V E d) (q : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)

theorem hasFDerivAt_totalEnergy_psiTS (p : Config V d) :
    HasFDerivAt (totalEnergy F q w psiTS) (innerSL ℝ (-controlField F q w stressTS p)) p :=
  hasFDerivAt_totalEnergy_aux F q w p fun e ↦ hasFDerivAt_psiTS (deformationGrad F q p.ofLp e)
theorem hasGradientAt_totalEnergy_psiTS (p : Config V d) :
    HasGradientAt (totalEnergy F q w psiTS) (-controlField F q w stressTS p) p :=
  hasGradientAt_of_innerSL (hasFDerivAt_totalEnergy_psiTS F q w p)
theorem gradient_totalEnergy_psiTS (p : Config V d) :
    ∇ (totalEnergy F q w psiTS) p = -controlField F q w stressTS p :=
  (hasGradientAt_totalEnergy_psiTS F q w p).gradient
theorem hasFDerivAt_totalEnergy_psiTRS_of_det_pos {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) :
    HasFDerivAt (totalEnergy F q w psiTRS) (innerSL ℝ (-controlField F q w stressTRS p)) p :=
  hasFDerivAt_totalEnergy_aux F q w p fun e ↦ hasFDerivAt_psiTRS_of_det_pos (hdet e)
theorem hasGradientAt_totalEnergy_psiTRS_of_det_pos {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) :
    HasGradientAt (totalEnergy F q w psiTRS) (-controlField F q w stressTRS p) p :=
  hasGradientAt_of_innerSL (hasFDerivAt_totalEnergy_psiTRS_of_det_pos F q w hdet)
theorem gradient_totalEnergy_psiTRS_of_det_pos {p : Config V d}
    (hdet : ∀ e : E, 0 < (deformationGrad F q p.ofLp e).det) :
    ∇ (totalEnergy F q w psiTRS) p = -controlField F q w stressTRS p :=
  (hasGradientAt_totalEnergy_psiTRS_of_det_pos F q w hdet).gradient
end PositiveDim
end ConfigGradients
end EnvelopeAndGradients

/-! ### 4. Second-Order Variations at the Identity Matrix -/

section SecondOrderVariations
variable {d : ℕ}

@[simp] theorem projTR_one : projTR (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [projTR_eq_polarFactor_of_det_pos (by simp), PaperLib.Matrix.polarFactor_one]
@[simp] theorem psiTR_one : psiTR (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [psiTR_def]
@[simp] theorem stressTR_one : stressTR (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [stressTR_def]
@[simp] theorem scaleTRS_one [NeZero d] : scaleTRS (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [scaleTRS_def, Nat.cast_ne_zero.mpr (NeZero.ne d)]
@[simp] theorem projTRS_one [NeZero d] : projTRS (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [projTRS_def]
@[simp] theorem psiTRS_one [NeZero d] : psiTRS (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [psiTRS_def]
@[simp] theorem stressTRS_one [NeZero d] : stressTRS (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [stressTRS_def]

/-- Continuous linear map sending `H` to `Matrix.infinitesimalRotation H`. -/
def infinitesimalRotationCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.infinitesimalRotation, map_add' := Matrix.infinitesimalRotation_add
      map_smul' := fun c _ ↦ by
        simp only [Matrix.infinitesimalRotation_def, Matrix.transpose_smul, ← smul_sub,
          smul_comm c (1 / 2 : ℝ), RingHom.id_apply] } 1 fun H ↦ by
      change ‖Matrix.infinitesimalRotation H‖ ≤ 1 * ‖H‖
      rw [Matrix.infinitesimalRotation_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_sub_le H Hᵀ, Matrix.frobenius_norm_transpose H]
theorem infinitesimalRotationCLM_def (d : ℕ) : ⇑(infinitesimalRotationCLM d) =
    (Matrix.infinitesimalRotation : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by rfl
@[simp, grind =] theorem infinitesimalRotationCLM_apply (H : Matrix (Fin d) (Fin d) ℝ) :
    infinitesimalRotationCLM d H = Matrix.infinitesimalRotation H := by rfl
/-- Continuous linear map sending `H` to `Matrix.infinitesimalStrain H`. -/
def infinitesimalStrainCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.infinitesimalStrain, map_add' := Matrix.infinitesimalStrain_add
      map_smul' := fun c _ ↦ by
        simp only [Matrix.infinitesimalStrain_def, Matrix.transpose_smul, ← smul_add,
          smul_comm c (1 / 2 : ℝ), RingHom.id_apply] } 1 fun H ↦ by
      change ‖Matrix.infinitesimalStrain H‖ ≤ 1 * ‖H‖
      rw [Matrix.infinitesimalStrain_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_add_le H Hᵀ, Matrix.frobenius_norm_transpose H]
theorem infinitesimalStrainCLM_def (d : ℕ) : ⇑(infinitesimalStrainCLM d) =
    (Matrix.infinitesimalStrain : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by rfl
@[simp, grind =] theorem infinitesimalStrainCLM_apply (H : Matrix (Fin d) (Fin d) ℝ) :
    infinitesimalStrainCLM d H = Matrix.infinitesimalStrain H := by rfl
/-- Continuous linear map sending `H` to `Elasticity.deviatoric H`. -/
def deviatoricCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := Elasticity.deviatoric, map_add' := Elasticity.deviatoric_add
      map_smul' := fun _ _ ↦ by rw [Elasticity.deviatoric_smul]; rfl } 1 fun H ↦ by
      change ‖Elasticity.deviatoric H‖ ≤ 1 * ‖H‖; rw [one_mul]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [Subsingleton.elim H 0]
      · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
        have hsq : ‖Elasticity.deviatoric H‖ ^ 2 ≤ ‖H‖ ^ 2 := by
          have h1 := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric H
          have hnn : 0 ≤ (Fintype.card (Fin d) : ℝ)⁻¹ * H.trace ^ 2 := by positivity
          linarith
        simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
theorem deviatoricCLM_def (d : ℕ) : ⇑(deviatoricCLM d) =
    (Elasticity.deviatoric : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by rfl
@[simp, grind =] theorem deviatoricCLM_apply (H : Matrix (Fin d) (Fin d) ℝ) :
    deviatoricCLM d H = Elasticity.deviatoric H := by rfl

/-- Fréchet derivative of `projTR` at `1` in direction `H`: `Matrix.infinitesimalRotation H`. -/
theorem fderiv_projTR_one_apply (H : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ projTR (1 : Matrix (Fin d) (Fin d) ℝ) H = Matrix.infinitesimalRotation H := by
  let I1 : Matrix (Fin d) (Fin d) ℝ := 1
  have hdet1 : 0 < I1.det := by simp [I1]
  have hP := (differentiableAt_projTR_of_det_pos hdet1).hasFDerivAt
  have hskew : (fderiv ℝ projTR I1 H)ᵀ = -(fderiv ℝ projTR I1 H) := by
    simpa [I1, projTR_one] using transpose_projTR_transpose_mul_fderiv_projTR hdet1 H
  have hev : (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (projTR X)ᵀ * X - Xᵀ * projTR X) =ᶠ[𝓝 I1] 0 := by
    filter_upwards [(isOpen_det_pos d).mem_nhds hdet1] with X hX
    have hsymm : ((projTR X)ᵀ * X).IsSymm := projTR_transpose_mul_eq_posSemidefRpow_half hX ▸
      Matrix.isSymm_posSemidefRpow (1 / 2) (Xᵀ * X)
    rw [Pi.zero_apply, show Xᵀ * projTR X = ((projTR X)ᵀ * X)ᵀ from by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose], hsymm.eq, sub_self]
  have hg0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Matrix (Fin d) (Fin d) ℝ) I1).congr_of_eventuallyEq hev
  have hg1 := (((transposeCLM d).hasFDerivAt.comp I1 hP).mul' (hasFDerivAt_id I1)).sub
    (((transposeCLM d).hasFDerivAt.comp I1 (hasFDerivAt_id I1)).mul' hP)
  have hzero := ContinuousLinearMap.ext_iff.mp (hg1.unique hg0) H
  change ((projTR I1)ᵀ * H + (fderiv ℝ projTR I1 H)ᵀ * I1) -
      (I1ᵀ * fderiv ℝ projTR I1 H + Hᵀ * projTR I1) = 0 at hzero
  simp only [I1, projTR_one, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_one, hskew] at hzero
  ext i j; have hij := congrFun (congrFun hzero i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
    Matrix.infinitesimalRotation_apply, Matrix.transpose_apply] at hij ⊢
  linarith

theorem hasFDerivAt_projTR_one :
    HasFDerivAt projTR (infinitesimalRotationCLM d) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine (differentiableAt_projTR_of_det_pos
    (F := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)).hasFDerivAt.congr_fderiv ?_
  ext H; rw [fderiv_projTR_one_apply, infinitesimalRotationCLM_apply]
theorem hasFDerivAt_stressTR_one :
    HasFDerivAt stressTR ((2 : ℝ) • infinitesimalStrainCLM d) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [funext stressTR_def]
  refine (((hasFDerivAt_id _).sub hasFDerivAt_projTR_one).const_smul (2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change (2 : ℝ) • (H - infinitesimalRotationCLM d H) = (2 : ℝ) • infinitesimalStrainCLM d H
  rw [infinitesimalRotationCLM_apply, infinitesimalStrainCLM_apply,
    (eq_sub_of_add_eq (Matrix.infinitesimalStrain_add_infinitesimalRotation H)).symm]
theorem fderiv_stressTR_one_apply (H : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ stressTR (1 : Matrix (Fin d) (Fin d) ℝ) H = (2 : ℝ) • Matrix.infinitesimalStrain H :=
  by rw [hasFDerivAt_stressTR_one.fderiv]; rfl

/-- For `d ≥ 1`, the Fréchet derivative of `scaleTRS` at `1` is `H ↦ H.trace / d`. -/
theorem fderiv_scaleTRS_one_apply [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ scaleTRS (1 : Matrix (Fin d) (Fin d) ℝ) H = H.trace / (d : ℝ) := by
  let I1 : Matrix (Fin d) (Fin d) ℝ := 1
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := ∑ i : Fin d, entryCLM d i i
  have hprod := ((transposeCLM d).hasFDerivAt.comp I1 hasFDerivAt_projTR_one).mul'
    (hasFDerivAt_id I1)
  have hmul : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (d : ℝ) * scaleTRS X)
      (trCLM.comp ((projTR I1)ᵀ • ContinuousLinearMap.id ℝ _ +
        MulOpposite.op I1 • ((transposeCLM d).comp (infinitesimalRotationCLM d)))) I1 := by
    rw [show (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (d : ℝ) * scaleTRS X) =
        fun X ↦ trCLM ((projTR X)ᵀ * X) from by
      ext X; rw [scaleTRS_def, mul_div_cancel₀ _ hd_ne, Matrix.trace, sum_apply]; rfl]
    exact trCLM.hasFDerivAt.comp I1 hprod
  have h1 := ContinuousLinearMap.ext_iff.mp
    (((differentiableAt_scaleTRS_of_det_pos (F := I1) (by simp [I1])).hasFDerivAt.const_mul
      (d : ℝ)).unique hmul) H
  rw [eq_div_iff hd_ne, mul_comm]; refine h1.trans ?_
  change trCLM ((projTR I1)ᵀ * H + (Matrix.infinitesimalRotation H)ᵀ * I1) = H.trace
  rw [sum_apply]
  change ((projTR I1)ᵀ * H + (Matrix.infinitesimalRotation H)ᵀ * I1).trace = H.trace
  simp only [I1, projTR_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_infinitesimalRotation, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_infinitesimalRotation, neg_zero, add_zero]
/-- For `d ≥ 1`, `fderiv ℝ projTRS 1 H = (H.trace / d) • 1 + Matrix.infinitesimalRotation H`. -/
theorem fderiv_projTRS_one_apply [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ projTRS (1 : Matrix (Fin d) (Fin d) ℝ) H =
      (H.trace / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.infinitesimalRotation H := by
  let I1 : Matrix (Fin d) (Fin d) ℝ := 1
  have hP : HasFDerivAt projTRS (scaleTRS I1 • infinitesimalRotationCLM d +
      (fderiv ℝ scaleTRS I1).smulRight (projTR I1)) I1 := by
    rw [funext projTRS_def]
    exact (differentiableAt_scaleTRS_of_det_pos (F := I1) (by simp [I1])).hasFDerivAt.smul
      hasFDerivAt_projTR_one
  rw [show (1 : Matrix (Fin d) (Fin d) ℝ) = I1 from rfl, hP.fderiv]
  change scaleTRS I1 • infinitesimalRotationCLM d H + fderiv ℝ scaleTRS I1 H • projTR I1 = _
  simp only [I1, scaleTRS_one, projTR_one, one_smul, infinitesimalRotationCLM_apply,
    fderiv_scaleTRS_one_apply, add_comm]
private lemma hasFDerivAt_projTRS_one [NeZero d] :
    HasFDerivAt projTRS
      ((ContinuousLinearMap.id ℝ _ - (deviatoricCLM d).comp (infinitesimalStrainCLM d)) :
        Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine (differentiableAt_projTRS_of_det_pos
    (F := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  rw [fderiv_projTRS_one_apply]
  change (H.trace / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.infinitesimalRotation H =
    H - Elasticity.deviatoric (Matrix.infinitesimalStrain H)
  rw [Elasticity.deviatoric_def, Matrix.trace_infinitesimalStrain, Fintype.card_fin, smul_smul,
    div_eq_inv_mul, mul_comm (d : ℝ)⁻¹,
    eq_sub_of_add_eq' (Matrix.infinitesimalStrain_add_infinitesimalRotation H)]; abel
theorem hasFDerivAt_stressTRS_one [NeZero d] :
    HasFDerivAt stressTRS ((2 : ℝ) • ((deviatoricCLM d).comp (infinitesimalStrainCLM d)))
      (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [funext stressTRS_def]
  refine (((hasFDerivAt_id _).sub hasFDerivAt_projTRS_one).const_smul (2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change (2 : ℝ) • (H - (H - Elasticity.deviatoric (Matrix.infinitesimalStrain H))) =
    (2 : ℝ) • Elasticity.deviatoric (Matrix.infinitesimalStrain H); rw [sub_sub_cancel]
theorem fderiv_stressTRS_one_apply [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ stressTRS (1 : Matrix (Fin d) (Fin d) ℝ) H =
      (2 : ℝ) • Elasticity.deviatoric (Matrix.infinitesimalStrain H) := by
  rw [hasFDerivAt_stressTRS_one.fderiv]; rfl
private lemma norm_one_add_sub_sq_isLittleO
    {P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ}
    (hP1 : P 1 = 1) (hP : HasFDerivAt P L 1) :
    (fun H : Matrix (Fin d) (Fin d) ℝ ↦
      ‖(1 + H) - P (1 + H)‖ ^ 2 - ‖H - L H‖ ^ 2) =o[nhds 0] (fun H ↦ ‖H‖ ^ 2) := by
  let A : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ContinuousLinearMap.id ℝ _ - L
  let R : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun H ↦ P (1 + H) - P 1 - L H
  have hR_norm : (fun H ↦ ‖R H‖) =o[nhds 0] (fun H ↦ ‖H‖) :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hP).norm_norm
  have hA_bigO : (fun H ↦ ‖A H‖) =O[nhds 0] (fun H ↦ ‖H‖) := (A.isBigO_id (nhds 0)).norm_norm
  have hprod : (fun H ↦ (2 * ‖A H‖ + ‖R H‖) * ‖R H‖) =o[nhds 0] (fun H ↦ ‖H‖ ^ 2) :=
    (((hA_bigO.const_mul_left 2).add hR_norm.isBigO).mul_isLittleO hR_norm).congr'
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun H ↦ (sq ‖H‖).symm)
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun H ↦ ?_)).trans_isLittleO
    hprod
  have hdiff : (1 + H) - P (1 + H) = A H - R H := by
    change (1 + H) - P (1 + H) = (H - L H) - (P (1 + H) - P 1 - L H); rw [hP1]; abel
  have hexp : ‖(1 + H) - P (1 + H)‖ ^ 2 - ‖A H‖ ^ 2 = -2 * ⟪A H, R H⟫_ℝ + ‖R H‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real]; ring
  change ‖‖(1 + H) - P (1 + H)‖ ^ 2 - ‖A H‖ ^ 2‖ ≤ 1 * ‖(2 * ‖A H‖ + ‖R H‖) * ‖R H‖‖
  rw [hexp, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  have h1 : |-2 * ⟪A H, R H⟫_ℝ| = 2 * |⟪A H, R H⟫_ℝ| := by
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  linarith [abs_add_le (-2 * ⟪A H, R H⟫_ℝ) (‖R H‖ ^ 2), abs_real_inner_le_norm (A H) (R H),
    abs_of_nonneg (sq_nonneg ‖R H‖),
    show (2 * ‖A H‖ + ‖R H‖) * ‖R H‖ = 2 * (‖A H‖ * ‖R H‖) + ‖R H‖ ^ 2 by ring]
/-- Second-order Taylor formula `Ψ_TR(1 + H) = ‖Matrix.infinitesimalStrain H‖_F^2 + o(‖H‖^2)`. -/
theorem psiTR_one_add_sub_infinitesimalStrain_isLittleO :
    (fun H : Matrix (Fin d) (Fin d) ℝ ↦ psiTR (1 + H) - ‖Matrix.infinitesimalStrain H‖ ^ 2)
      =o[nhds 0] (fun H ↦ ‖H‖ ^ 2) := by
  refine (norm_one_add_sub_sq_isLittleO projTR_one hasFDerivAt_projTR_one).congr'
    (Filter.Eventually.of_forall fun H ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [psiTR_def, infinitesimalRotationCLM_apply,
    (eq_sub_of_add_eq (Matrix.infinitesimalStrain_add_infinitesimalRotation H)).symm]
/-- Second-order Taylor formula
`Ψ_TRS(1 + H) = ‖Elasticity.deviatoric (Matrix.infinitesimalStrain H)‖_F^2 + o(‖H‖^2)`. -/
theorem psiTRS_one_add_sub_deviatoric_infinitesimalStrain_isLittleO [NeZero d] :
    (fun H : Matrix (Fin d) (Fin d) ℝ ↦
      psiTRS (1 + H) - ‖Elasticity.deviatoric (Matrix.infinitesimalStrain H)‖ ^ 2)
      =o[nhds 0] (fun H ↦ ‖H‖ ^ 2) := by
  refine (norm_one_add_sub_sq_isLittleO projTRS_one hasFDerivAt_projTRS_one).congr'
    (Filter.Eventually.of_forall fun H ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [psiTRS_def]
  change ‖1 + H - projTRS (1 + H)‖ ^ 2 -
    ‖H - (H - Elasticity.deviatoric (Matrix.infinitesimalStrain H))‖ ^ 2 = _
  rw [sub_sub_cancel]
end SecondOrderVariations
end Papers.arxiv_2604_04027
end
