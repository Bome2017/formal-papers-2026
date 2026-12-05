module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_38749.InaccurateGlobalRecovery

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.PosDef

/-!
# Regularization Correspondence, Gramian Trajectory, and Theorem 6

This module formalizes the $\tau \leftrightarrow \sigma$ regularization correspondence
(`\eqref{CorrespSigTau}`), the Gramian trajectory formula (`\eqref{FlaGramInac}`), Theorem 6
(`\label{ThmNov1}`), the unobserved-entry invariance remark, and the repaired exact-limit
conjugate-gradient extrapolation formula of Section 4.3 (along with a concrete counterexample to
the misprinted formula in L1909–1913) from Simon Foucart and Jingchun Shao, *Worst-Case Completion
of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`), entirely under standard Lean
axioms.

## Main declarations

- **Parametrization and Gramian formula (`\label{CorrespSigTau}`, `\label{FlaGramInac}`)**:
  `Papers.«arxiv-2609.38749».tauOfSigma`,
  `Papers.«arxiv-2609.38749».sigmaOfTau`,
  `Papers.«arxiv-2609.38749».isRegMinimizer_smul_iff_tauOfSigma`,
  `Papers.«arxiv-2609.38749».isRegMinimizer_trajectory`,
  `Papers.«arxiv-2609.38749».gramianCrossMat`,
  `Papers.«arxiv-2609.38749».isRegMinimizer_gramian_trajectory`,
  `Papers.«arxiv-2609.38749».regMap_gramian_trajectory`.
- **Repaired exact-limit extrapolation and counterexample (Section 4.3, L1901–1913)**:
  `Papers.«arxiv-2609.38749».exactLimit_affine_extrapolation`,
  `Papers.«arxiv-2609.38749».exactLimit_repaired_formula`,
  `Papers.«arxiv-2609.38749».erratum_exactLimit_counterexample_L1909_1913`.
- **Theorem 6 (`\label{ThmNov1}`) and non-vacuity witness**:
  `Papers.«arxiv-2609.38749».thmNov1_range_adjoint_le_ker`,
  `Papers.«arxiv-2609.38749».thmNov1_id`,
  `Papers.«arxiv-2609.38749».thmNov1_unobserved_eval_indep_of_tau`,
  `Papers.«arxiv-2609.38749».thmNov1_unobserved_regMap_indep_of_sigma`,
  `Papers.«arxiv-2609.38749».thmNov1_nonvacuity_witness`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`), Section 4:
- Section 4.1 (L1446–1467): `\eqref{FlaGramInac}`, `\eqref{CorrespSigTau}`.
- Section 4.2 (L1565–1740): Theorem 6 (`\label{ThmNov1}`) and Footnote 5 coercivity.
- Section 4.3 (L1901–1913): `exactLimit_repaired_formula`,
  `erratum_exactLimit_counterexample_L1909_1913`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Correspondence (`\label{CorrespSigTau}`), Gramian (`\label{FlaGramInac}`), Exact Limit -/

section TauSigmaParametrization

/-- Parameter correspondence `τ(σ) = σ ε² / ((1 - σ) η² + σ ε²)` (`\eqref{CorrespSigTau}`). -/
def tauOfSigma (ε η σ : ℝ) : ℝ :=
  σ * ε ^ 2 / ((1 - σ) * η ^ 2 + σ * ε ^ 2)

theorem tauOfSigma_def (ε η σ : ℝ) :
    tauOfSigma ε η σ = σ * ε ^ 2 / ((1 - σ) * η ^ 2 + σ * ε ^ 2) := by
  unfold tauOfSigma; rfl

/-- Inverse parameter correspondence `σ(τ) = τ η² / ((1 - τ) ε² + τ η²)`
(`\eqref{CorrespSigTau}`). -/
def sigmaOfTau (ε η τ : ℝ) : ℝ :=
  τ * η ^ 2 / ((1 - τ) * ε ^ 2 + τ * η ^ 2)

theorem sigmaOfTau_def (ε η τ : ℝ) :
    sigmaOfTau ε η τ = τ * η ^ 2 / ((1 - τ) * ε ^ 2 + τ * η ^ 2) := by
  unfold sigmaOfTau; rfl

@[simp]
theorem tauOfSigma_zero (ε η : ℝ) : tauOfSigma ε η 0 = 0 := by simp [tauOfSigma_def]

@[simp]
theorem tauOfSigma_one {ε : ℝ} (hε : ε ≠ 0) (η : ℝ) : tauOfSigma ε η 1 = 1 := by
  simp [tauOfSigma_def, hε]

@[simp]
theorem sigmaOfTau_zero (ε η : ℝ) : sigmaOfTau ε η 0 = 0 := by simp [sigmaOfTau_def]

@[simp]
theorem sigmaOfTau_one (ε : ℝ) {η : ℝ} (hη : η ≠ 0) : sigmaOfTau ε η 1 = 1 := by
  simp [sigmaOfTau_def, hη]

private lemma denom_tauOfSigma_pos {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - σ) * η ^ 2 + σ * ε ^ 2 := by
  rcases eq_or_lt_of_le hσ.1 with rfl | hpos
  · simp [hη]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hσ.2) (sq_nonneg _))
      (mul_pos hpos (sq_pos_of_ne_zero hε.ne'))

theorem tauOfSigma_mem_Icc {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    tauOfSigma ε η σ ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := denom_tauOfSigma_pos hε hη hσ
  rw [tauOfSigma_def]
  exact ⟨div_nonneg (mul_nonneg hσ.1 (sq_nonneg _)) hden.le,
    (div_le_one hden).mpr (by linarith [mul_nonneg (sub_nonneg.mpr hσ.2) (sq_nonneg η)])⟩

theorem tauOfSigma_mem_Ioo {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    tauOfSigma ε η σ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden := denom_tauOfSigma_pos hε hη ⟨hσ.1.le, hσ.2.le⟩
  rw [tauOfSigma_def]
  exact ⟨div_pos (mul_pos hσ.1 (sq_pos_of_ne_zero hε.ne')) hden,
    (div_lt_one hden).mpr (by linarith [mul_pos (sub_pos.mpr hσ.2) (sq_pos_of_ne_zero hη.ne')])⟩

theorem sigmaOfTau_mem_Icc {ε η τ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    sigmaOfTau ε η τ ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [sigmaOfTau_def, tauOfSigma_def] using tauOfSigma_mem_Icc hη hε hτ

theorem sigmaOfTau_mem_Ioo {ε η τ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    sigmaOfTau ε η τ ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa [sigmaOfTau_def, tauOfSigma_def] using tauOfSigma_mem_Ioo hη hε hτ

theorem sigmaOfTau_tauOfSigma {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    sigmaOfTau ε η (tauOfSigma ε η σ) = σ := by
  let D : ℝ := (1 - σ) * η ^ 2 + σ * ε ^ 2
  have hden : 0 < D := denom_tauOfSigma_pos hε hη hσ
  have hnum : (σ * ε ^ 2 / D) * η ^ 2 = σ * (ε ^ 2 * η ^ 2 / D) := by ring
  have hden2 : (1 - σ * ε ^ 2 / D) * ε ^ 2 + (σ * ε ^ 2 / D) * η ^ 2 = ε ^ 2 * η ^ 2 / D := by
    field_simp [hden.ne']; dsimp [D]; ring
  rw [sigmaOfTau_def, tauOfSigma_def]
  change (σ * ε ^ 2 / D) * η ^ 2 / ((1 - σ * ε ^ 2 / D) * ε ^ 2 + (σ * ε ^ 2 / D) * η ^ 2) = σ
  rw [hden2, hnum, mul_div_cancel_right₀ σ (by positivity)]

theorem tauOfSigma_sigmaOfTau {ε η τ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    tauOfSigma ε η (sigmaOfTau ε η τ) = τ := by
  simpa [sigmaOfTau_def, tauOfSigma_def] using sigmaOfTau_tauOfSigma hη hε hτ

end TauSigmaParametrization

section ParameterEquivalence

variable {F Y H₁ H₂ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Scaling coercivity when `T = ε⁻¹ • P` and `U = η⁻¹ • Q`. -/
theorem coercive_smul_of_coercive (P : F →L[ℝ] H₁) (Q : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖P f‖ ‖Q (Λ f)‖) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ f : F, δ' * ‖f‖ ≤ max ‖(ε⁻¹ • P) f‖ ‖(η⁻¹ • Q) (Λ f)‖ := by
  obtain ⟨δ, hδ, hbound⟩ := hcoerc
  let c : ℝ := min ε⁻¹ η⁻¹
  have hc : 0 < c := lt_min (inv_pos.mpr hε) (inv_pos.mpr hη)
  refine ⟨c * δ, mul_pos hc hδ, fun f ↦ ?_⟩
  rw [smul_apply, smul_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hε).le, Real.norm_of_nonneg (inv_pos.mpr hη).le]
  calc c * δ * ‖f‖ = c * (δ * ‖f‖) := by ring
    _ ≤ c * max ‖P f‖ ‖Q (Λ f)‖ := mul_le_mul_of_nonneg_left (hbound f) hc.le
    _ = max (c * ‖P f‖) (c * ‖Q (Λ f)‖) := mul_max_of_nonneg _ _ hc.le
    _ ≤ max (ε⁻¹ * ‖P f‖) (η⁻¹ * ‖Q (Λ f)‖) := max_le_max
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

/-- Equivalence of `IsRegMinimizer` under `σ ↔ τ(σ)` when `T = ε⁻¹ • P` and `U = η⁻¹ • Q`
(L1458–1466). -/
theorem isRegMinimizer_smul_iff_tauOfSigma (P : F →L[ℝ] H₁) (Q : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (y : Y) (f₀ : F) :
    IsRegMinimizer (ε⁻¹ • P) (η⁻¹ • Q) Λ σ y f₀ ↔
      IsRegMinimizer P Q Λ (tauOfSigma ε η σ) y f₀ := by
  let D : ℝ := (1 - σ) * η ^ 2 + σ * ε ^ 2
  have hden : 0 < D := denom_tauOfSigma_pos hε hη hσ
  have hc : 0 < ε ^ 2 * η ^ 2 / D := by positivity
  have hid : ∀ f : F,
      (1 - tauOfSigma ε η σ) * ‖P f‖ ^ 2 + tauOfSigma ε η σ * ‖Q (y - Λ f)‖ ^ 2 =
        (ε ^ 2 * η ^ 2 / D) *
          ((1 - σ) * ‖(ε⁻¹ • P) f‖ ^ 2 + σ * ‖(η⁻¹ • Q) (y - Λ f)‖ ^ 2) := fun f ↦ by
    rw [tauOfSigma_def, smul_apply, smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hε).le, Real.norm_of_nonneg (inv_pos.mpr hη).le,
      mul_pow, mul_pow, inv_pow, inv_pow]
    change (1 - σ * ε ^ 2 / D) * ‖P f‖ ^ 2 + (σ * ε ^ 2 / D) * ‖Q (y - Λ f)‖ ^ 2 = _
    field_simp [hden.ne', hε.ne', hη.ne']; dsimp [D]; ring
  simp only [isRegMinimizer_def, regObjective_def, hid]
  exact forall_congr' fun f ↦ (mul_le_mul_iff_of_pos_left hc).symm

/-- Equality of `regMap` under `σ ↔ τ(σ)` when `T = ε⁻¹ • P` and `U = η⁻¹ • Q`. -/
theorem regMap_smul_eq_tauOfSigma [CompleteSpace F] [CompleteSpace Y]
    [CompleteSpace H₁] [CompleteSpace H₂]
    (P : F →L[ℝ] H₁) (Q : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖P f‖ ‖Q (Λ f)‖)
    (y : Y) :
    regMap (ε⁻¹ • P) (η⁻¹ • Q) Λ (coercive_smul_of_coercive P Q Λ hε hη hcoerc) hσ y =
      regMap P Q Λ hcoerc (tauOfSigma_mem_Ioo hε hη hσ) y := by
  have hmin := isRegMinimizer_regMap (ε⁻¹ • P) (η⁻¹ • Q) Λ
    (coercive_smul_of_coercive P Q Λ hε hη hcoerc) hσ y
  rw [isRegMinimizer_smul_iff_tauOfSigma P Q Λ hε hη ⟨hσ.1.le, hσ.2.le⟩] at hmin
  exact eq_regMap_of_isRegMinimizer P Q Λ hcoerc (tauOfSigma_mem_Ioo hε hη hσ) hmin

end ParameterEquivalence

section GramianMatrixDef

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Cross-Gramian matrix `C_{i, j} = ⟪u i, v j⟫_ℝ` (`\eqref{FlaGram}`, L1164–1173). -/
def gramianCrossMat {m k : ℕ} (u : Fin m → F) (v : Fin k → F) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ

theorem gramianCrossMat_def {m k : ℕ} (u : Fin m → F) (v : Fin k → F) :
    gramianCrossMat u v = Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ := by
  unfold gramianCrossMat; rfl

@[simp]
theorem gramianCrossMat_apply {m k : ℕ} (u : Fin m → F) (v : Fin k → F) (i : Fin m) (j : Fin k) :
    gramianCrossMat u v i j = ⟪u i, v j⟫_ℝ := by
  unfold gramianCrossMat; rfl

end GramianMatrixDef

section BasisFreeAndGramian

variable {F Y : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Basis-free regularization trajectory**: whenever `u₀ ∈ Vᗮ ⊓ range Λ*`, `v₀ ∈ V`, and
`Λ (u₀ + v₀) = y`, the affine curve `f_{y, τ} = τ • u₀ + v₀` minimizes `(1 - τ) ‖P_{V⊥} f‖^2 +
τ ‖y - Λ f‖^2` for every `τ ∈ [0, 1]`. -/
theorem isRegMinimizer_trajectory (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    {y : Y} {u₀ v₀ : F} (hu₀_perp : u₀ ∈ Vᗮ)
    (hu₀_ran : u₀ ∈ LinearMap.range Λ.adjoint.toLinearMap) (hv₀ : v₀ ∈ V)
    (hinterp : Λ (u₀ + v₀) = y) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ τ y (τ • u₀ + v₀) := by
  rw [isRegMinimizer_iff_eulerLagrange _ _ _ hτ]
  obtain ⟨z, hz⟩ := hu₀_ran
  have hz_eq : Λ u₀ = z := by
    have h := congrArg Λ hz
    change Λ (Λ.adjoint z) = Λ u₀ at h
    rw [← ContinuousLinearMap.comp_apply, hΛ, ContinuousLinearMap.id_apply] at h
    exact h.symm
  have hAdj : Λ.adjoint (Λ u₀) = u₀ := hz_eq ▸ hz
  have hPu₀ : Vᗮ.starProjection u₀ = u₀ := Submodule.starProjection_eq_self_iff.mpr hu₀_perp
  intro w
  have hPf : Vᗮ.starProjection (τ • u₀ + v₀) = τ • u₀ := by
    rw [map_add, map_smul, hPu₀, Submodule.starProjection_orthogonal_apply_eq_zero hv₀, add_zero]
  have hyf : y - Λ (τ • u₀ + v₀) = (1 - τ) • Λ u₀ := by
    rw [← hinterp, map_add, map_add, map_smul]; module
  rw [hPf, hyf, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_left, starRingEnd_apply, starRingEnd_apply, star_trivial, star_trivial]
  rw [show ⟪u₀, Vᗮ.starProjection w⟫_ℝ = ⟪u₀, w⟫_ℝ by
      rw [← Submodule.inner_starProjection_left_eq_right, hPu₀],
    show ⟪Λ u₀, Λ w⟫_ℝ = ⟪u₀, w⟫_ℝ by rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]]
  ring

/-- Exact constrained minimization at `τ = 1`: `u₀ + v₀` solves `Λ f = y` and minimizes
`‖P_{V⊥} f‖` over all `f` satisfying `Λ f = y`. -/
theorem norm_proj_le_of_trajectory_one (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    {y : Y} {u₀ v₀ : F} (hu₀_perp : u₀ ∈ Vᗮ)
    (hu₀_ran : u₀ ∈ LinearMap.range Λ.adjoint.toLinearMap) (hv₀ : v₀ ∈ V)
    (hinterp : Λ (u₀ + v₀) = y) {f : F} (hf : Λ f = y) :
    ‖Vᗮ.starProjection (u₀ + v₀)‖ ≤ ‖Vᗮ.starProjection f‖ := by
  obtain ⟨z, hz⟩ := hu₀_ran
  have hz_eq : Λ u₀ = z := by
    have h := congrArg Λ hz
    change Λ (Λ.adjoint z) = Λ u₀ at h
    rw [← ContinuousLinearMap.comp_apply, hΛ, ContinuousLinearMap.id_apply] at h
    exact h.symm
  have hAdj : Λ.adjoint (Λ u₀) = u₀ := hz_eq ▸ hz
  have hPu₀ : Vᗮ.starProjection u₀ = u₀ := Submodule.starProjection_eq_self_iff.mpr hu₀_perp
  have hPsum : Vᗮ.starProjection (u₀ + v₀) = u₀ := by
    rw [map_add, hPu₀, Submodule.starProjection_orthogonal_apply_eq_zero hv₀, add_zero]
  have horth : ⟪u₀, Vᗮ.starProjection f - u₀⟫_ℝ = 0 := by
    have h1 : ⟪u₀, Vᗮ.starProjection f⟫_ℝ = ⟪u₀, f⟫_ℝ := by
      rw [← Submodule.inner_starProjection_left_eq_right, hPu₀]
    have h2 : ⟪u₀, f⟫_ℝ = ⟪u₀, u₀ + v₀⟫_ℝ := by
      conv_lhs => rw [← hAdj, ContinuousLinearMap.adjoint_inner_left, hf, ← hinterp]
      rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
    have h3 : ⟪u₀, v₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu₀_perp v₀ hv₀
    rw [inner_sub_right, h1, h2, inner_add_right, h3, add_zero, sub_self]
  have hpyth : ‖Vᗮ.starProjection f‖ ^ 2 = ‖u₀‖ ^ 2 + ‖Vᗮ.starProjection f - u₀‖ ^ 2 := by
    conv_lhs => rw [show Vᗮ.starProjection f = u₀ + (Vᗮ.starProjection f - u₀) by abel]
    rw [norm_add_sq_real, horth]; ring
  rw [hPsum]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖Vᗮ.starProjection f - u₀‖])

private lemma adjoint_repr_of_inner {m : ℕ} (u : Fin m → F)
    (Λ : F →L[ℝ] EuclideanSpace ℝ (Fin m)) (hΛu : ∀ (f : F) (i : Fin m), Λ f i = ⟪u i, f⟫_ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    Λ.adjoint a = ∑ i : Fin m, a i • u i := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct, sum_inner]
  simp only [star_trivial, dotProduct, inner_smul_left, starRingEnd_apply, star_trivial, hΛu]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Orthonormality of Riesz representers `(u_i)` implies `Λ ∘L Λ* = id`. -/
theorem comp_adjoint_eq_id_of_orthonormal {m : ℕ} {u : Fin m → F} (hu : Orthonormal ℝ u)
    (Λ : F →L[ℝ] EuclideanSpace ℝ (Fin m)) (hΛu : ∀ (f : F) (i : Fin m), Λ f i = ⟪u i, f⟫_ℝ) :
    Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  ext a i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    adjoint_repr_of_inner u Λ hΛu a, hΛu, inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hu.2 hj.symm, mul_zero]) (by simp)]
  simp [hu.1 i]

omit [CompleteSpace F] in
/-- Positive definiteness (and invertibility) of `Cᵀ * C` when `v` is a basis of `V` and
`V ⊓ ker Λ = ⊥`. -/
theorem gramianCrossMat_posDef_transpose_mul {m k : ℕ} (V : Submodule ℝ F)
    {u : Fin m → F} (Λ : F →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hΛu : ∀ (f : F) (i : Fin m), Λ f i = ⟪u i, f⟫_ℝ)
    {v : Fin k → F} (hv_mem : ∀ j, v j ∈ V) (hv_ind : LinearIndependent ℝ v)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) :
    ((gramianCrossMat u v)ᵀ * gramianCrossMat u v).PosDef := by
  let C := gramianCrossMat u v
  have hsymm : (Cᵀ * C).IsHermitian := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have heq : x ⬝ᵥ (Cᵀ * C) *ᵥ x = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [star_trivial, heq]
  have hCx_ne : C *ᵥ x ≠ 0 := by
    intro h0
    let w : F := ∑ j : Fin k, x j • v j
    have hwV : w ∈ V := Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V _ (hv_mem j)
    have hwΛ : w ∈ LinearMap.ker Λ.toLinearMap := by
      rw [LinearMap.mem_ker]; ext i
      have hi := congrFun h0 i
      simp only [C, Matrix.mulVec, dotProduct, gramianCrossMat_apply] at hi
      rw [ContinuousLinearMap.coe_coe, hΛu, inner_sum, PiLp.zero_apply]
      simp only [inner_smul_right]
      exact (Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) ⟪u i, v j⟫_ℝ).trans hi
    have hw0 : w = 0 := by
      have hmem : w ∈ V ⊓ LinearMap.ker Λ.toLinearMap := ⟨hwV, hwΛ⟩
      rwa [hVW, Submodule.mem_bot] at hmem
    exact hx (funext fun j ↦ (linearIndependent_iff'.mp hv_ind) Finset.univ x hw0 j
      (Finset.mem_univ j))
  rw [show (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = ∑ i : Fin m, ((C *ᵥ x) i) ^ 2 by simp [dotProduct, sq]]
  obtain ⟨i, hi⟩ : ∃ i, (C *ᵥ x) i ≠ 0 := by by_contra h; push Not at h; exact hCx_ne (funext h)
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- **Explicit Gramian trajectory formula (`\label{FlaGramInac}`, L1452–1466)**:
with `b = (Cᵀ C)⁻¹ Cᵀ y`, `a = y - C b`, and `f_{y, τ} = τ ∑ a_i u_i + ∑ b_j v_j`,
`f_{y, τ}` is a regularized minimizer for all `τ ∈ [0, 1]` and at `τ = 1` solves the accurate
Chebyshev-center problem `argmin {‖P_{V⊥} f‖ : Λ f = y}`. -/
theorem isRegMinimizer_gramian_trajectory {m k : ℕ} (V : Submodule ℝ F)
    [V.HasOrthogonalProjection] {u : Fin m → F} (hu : Orthonormal ℝ u)
    (Λ : F →L[ℝ] EuclideanSpace ℝ (Fin m)) (hΛu : ∀ (f : F) (i : Fin m), Λ f i = ⟪u i, f⟫_ℝ)
    {v : Fin k → F} (hv_mem : ∀ j, v j ∈ V) (hv_ind : LinearIndependent ℝ v)
    (hv_span : V ≤ Submodule.span ℝ (Set.range v))
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (y : EuclideanSpace ℝ (Fin m)) :
    let C := gramianCrossMat u v
    let b := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
    let a := y.ofLp - C *ᵥ b
    let u₀ : F := ∑ i : Fin m, a i • u i
    let v₀ : F := ∑ j : Fin k, b j • v j
    u₀ ∈ Vᗮ ∧ u₀ ∈ LinearMap.range Λ.adjoint.toLinearMap ∧ v₀ ∈ V ∧ Λ (u₀ + v₀) = y ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        IsRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ _) Λ τ y (τ • u₀ + v₀)) ∧
      (∀ f : F, Λ f = y → ‖Vᗮ.starProjection (u₀ + v₀)‖ ≤ ‖Vᗮ.starProjection f‖) := by
  intro C b a u₀ v₀
  have hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ _ :=
    comp_adjoint_eq_id_of_orthonormal hu Λ hΛu
  have hpos := gramianCrossMat_posDef_transpose_mul V Λ hΛu hv_mem hv_ind hVW
  have hunit : IsUnit (Cᵀ * C).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hCa : Cᵀ *ᵥ a = 0 := by
    dsimp [a, b]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, sub_self]
  have hu₀_perp : u₀ ∈ Vᗮ := by
    have horth_span : ∀ w ∈ Submodule.span ℝ (Set.range v), ⟪w, u₀⟫_ℝ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have hinner : ⟪v j, u₀⟫_ℝ = (Cᵀ *ᵥ a) j := by
          dsimp [u₀, C]; rw [inner_sum]
          simp only [inner_smul_right, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            gramianCrossMat_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, mul_comm]
        rw [hinner, hCa, Pi.zero_apply]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact fun w hw ↦ horth_span w (hv_span hw)
  have hu₀_ran : u₀ ∈ LinearMap.range Λ.adjoint.toLinearMap :=
    ⟨WithLp.toLp 2 a, adjoint_repr_of_inner u Λ hΛu (WithLp.toLp 2 a)⟩
  have hv₀_mem : v₀ ∈ V := Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V _ (hv_mem j)
  have hinterp : Λ (u₀ + v₀) = y := by
    ext i
    rw [map_add, PiLp.add_apply, hΛu u₀ i, hΛu v₀ i]
    have h1 : ⟪u i, u₀⟫_ℝ = a i := by
      dsimp [u₀]; rw [inner_sum]; simp only [inner_smul_right]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hu.2 hj.symm, mul_zero]) (by simp)]
      simp [hu.1 i]
    have h2 : ⟪u i, v₀⟫_ℝ = (C *ᵥ b) i := by
      dsimp [v₀, C]; rw [inner_sum]
      simp only [inner_smul_right, Matrix.mulVec, dotProduct, gramianCrossMat_apply, mul_comm]
    rw [h1, h2]; dsimp [a]; simp
  exact ⟨hu₀_perp, hu₀_ran, hv₀_mem, hinterp,
    fun τ hτ ↦ isRegMinimizer_trajectory V Λ hΛ hu₀_perp hu₀_ran hv₀_mem hinterp hτ,
    fun f hf ↦ norm_proj_le_of_trajectory_one V Λ hΛ hu₀_perp hu₀_ran hv₀_mem hinterp hf⟩

/-- Explicit `regMap` equality for `\eqref{FlaGramInac}` under `(ε, η, σ)` parametrization. -/
theorem regMap_gramian_trajectory {m k : ℕ} (V : Submodule ℝ F)
    [V.HasOrthogonalProjection] {u : Fin m → F} (hu : Orthonormal ℝ u)
    (Λ : F →L[ℝ] EuclideanSpace ℝ (Fin m)) (hΛu : ∀ (f : F) (i : Fin m), Λ f i = ⟪u i, f⟫_ℝ)
    {v : Fin k → F} (hv_mem : ∀ j, v j ∈ V) (hv_ind : LinearIndependent ℝ v)
    (hv_span : V ≤ Submodule.span ℝ (Set.range v))
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (y : EuclideanSpace ℝ (Fin m)) :
    let C := gramianCrossMat u v
    let b := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
    let a := y.ofLp - C *ᵥ b
    let u₀ : F := ∑ i : Fin m, a i • u i
    let v₀ : F := ∑ j : Fin k, b j • v j
    regMap (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ _) Λ
        (coercive_smul_of_coercive Vᗮ.starProjection (ContinuousLinearMap.id ℝ _) Λ hε hη hcoerc)
        hσ y =
      tauOfSigma ε η σ • u₀ + v₀ := by
  intro C b a u₀ v₀
  have hgram := isRegMinimizer_gramian_trajectory V hu Λ hΛu hv_mem hv_ind hv_span hVW y
  have hmin := hgram.2.2.2.2.1 (tauOfSigma ε η σ)
    (tauOfSigma_mem_Icc hε hη ⟨hσ.1.le, hσ.2.le⟩)
  rw [regMap_smul_eq_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ _) Λ hε hη hσ hcoerc y]
  exact (eq_regMap_of_isRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ _) Λ hcoerc
    (tauOfSigma_mem_Ioo hε hη hσ) hmin).symm

end BasisFreeAndGramian

/-! ### 4.3 Repaired Exact-Limit Extrapolation and Counterexample to L1909–1913 -/

section ExactLimitExtrapolation

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- General affine extrapolation along `f τ = τ • u₀ + v₀`. -/
theorem exactLimit_affine_extrapolation (u₀ v₀ : F) {τ τ₁ τ₂ : ℝ} (hne : τ₁ ≠ τ₂) :
    τ • u₀ + v₀ =
      ((τ - τ₁) / (τ₂ - τ₁)) • (τ₂ • u₀ + v₀) + ((τ₂ - τ) / (τ₂ - τ₁)) • (τ₁ • u₀ + v₀) := by
  have hden : τ₂ - τ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : (τ - τ₁) / (τ₂ - τ₁) + (τ₂ - τ) / (τ₂ - τ₁) = 1 := by field_simp [hden]; ring
  have htau : ((τ - τ₁) / (τ₂ - τ₁)) * τ₂ + ((τ₂ - τ) / (τ₂ - τ₁)) * τ₁ = τ := by
    field_simp [hden]; ring
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
    htau, hsum, one_smul]

/-- **Repaired exact-limit formula** (replacing the misprint `2 f_{y, 1/3} - f_{y, 2/3}` in
Section 4.3, L1909–1913): `f_{y, 1} = 2 • f_{y, 2/3} - f_{y, 1/3}`. -/
theorem exactLimit_repaired_formula (u₀ v₀ : F) :
    (1 : ℝ) • u₀ + v₀ =
      (2 : ℝ) • ((2 / 3 : ℝ) • u₀ + v₀) - ((1 / 3 : ℝ) • u₀ + v₀) := by
  have h := exactLimit_affine_extrapolation u₀ v₀ (τ := 1) (τ₁ := 1 / 3) (τ₂ := 2 / 3)
    (by norm_num)
  have hc1 : ((1 : ℝ) - 1 / 3) / (2 / 3 - 1 / 3) = 2 := by norm_num
  have hc2 : ((2 / 3 : ℝ) - 1) / (2 / 3 - 1 / 3) = -1 := by norm_num
  rw [hc1, hc2, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

end ExactLimitExtrapolation

/-- **Erratum counterexample to `OR_ANOVA.tex` L1909–1913**: on `EuclideanSpace ℝ (Fin 2)` with
`V = span {e₀}`, `Λ = id`, and `y = e₁`, all standing assumptions (`Λ Λ* = id`, `V ⊓ ker Λ = ⊥`,
coercivity) hold, the regularized minimizer is `f_{y, τ} = τ • e₁`, the accurate Chebyshev center
is `f_y = f_{y, 1} = e₁ = 2 • f_{y, 2/3} - f_{y, 1/3}`, whereas the printed formula
`2 • f_{y, 1/3} - f_{y, 2/3}` evaluates to `0 ≠ e₁` and fails `Λ f = y`. -/
theorem erratum_exactLimit_counterexample_L1909_1913 :
    let F := EuclideanSpace ℝ (Fin 2)
    let e₀ : F := EuclideanSpace.single 0 1
    let e₁ : F := EuclideanSpace.single 1 1
    let V : Submodule ℝ F := ℝ ∙ e₀
    let Λ : F →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let y : F := e₁
    Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ F ∧
      V ⊓ LinearMap.ker Λ.toLinearMap = ⊥ ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        IsRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ F) Λ τ y (τ • e₁)) ∧
      (∀ f : F, Λ f = y → ‖Vᗮ.starProjection e₁‖ ≤ ‖Vᗮ.starProjection f‖) ∧
      ((2 : ℝ) • ((2 / 3 : ℝ) • e₁) - (1 / 3 : ℝ) • e₁ = e₁) ∧
      ((2 : ℝ) • ((1 / 3 : ℝ) • e₁) - (2 / 3 : ℝ) • e₁ = 0 ∧
        (0 : F) ≠ e₁ ∧
        Λ ((2 : ℝ) • ((1 / 3 : ℝ) • e₁) - (2 / 3 : ℝ) • e₁) ≠ y) := by
  intro F e₀ e₁ V Λ y
  have hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ F := by
    simp [Λ, ContinuousLinearMap.adjoint_id]
  have hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥ := by
    rw [show LinearMap.ker Λ.toLinearMap = ⊥ from LinearMap.ker_id, inf_bot_eq]
  have hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖ :=
    ⟨1, one_pos, fun f ↦ by rw [one_mul]; exact le_max_right _ _⟩
  have he₁_perp : e₁ ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp [e₀, e₁]
    rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, PiLp.single_apply]
    simp
  have he₁_ran : e₁ ∈ LinearMap.range Λ.adjoint.toLinearMap :=
    ⟨e₁, by simp [Λ, ContinuousLinearMap.adjoint_id]⟩
  have hmin : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      IsRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ F) Λ τ y (τ • e₁) := fun τ hτ ↦ by
    simpa only [add_zero] using isRegMinimizer_trajectory V Λ hΛ he₁_perp he₁_ran
      (Submodule.zero_mem V) (by simp [Λ, y]) hτ
  have hcheb : ∀ f : F, Λ f = y → ‖Vᗮ.starProjection e₁‖ ≤ ‖Vᗮ.starProjection f‖ :=
    fun f hf ↦ by
      have hf' : f = e₁ := by simpa [Λ, y] using hf
      rw [hf']
  have hrep : (2 : ℝ) • ((2 / 3 : ℝ) • e₁) - (1 / 3 : ℝ) • e₁ = e₁ := by
    simpa only [one_smul, add_zero] using (exactLimit_repaired_formula e₁ (0 : F)).symm
  have hbad0 : (2 : ℝ) • ((1 / 3 : ℝ) • e₁) - (2 / 3 : ℝ) • e₁ = 0 := by module
  have hne : (0 : F) ≠ e₁ := fun h ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [e₁] at h1
  refine ⟨hΛ, hVW, hcoerc, hmin, hcheb, hrep, hbad0, hne, ?_⟩
  rw [hbad0, map_zero]; exact hne

/-! ### 5. Theorem 6 (`\label{ThmNov1}`), Unobserved-Entry Remark, and Non-Vacuity Witness -/

section TheoremNov1

variable {F Y G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace F] in
private lemma isClosed_of_hasOrthogonalProjection (V : Submodule ℝ F)
    [V.HasOrthogonalProjection] : IsClosed (V : Set F) := by
  have heq : (V : Set F) = (Vᗮ.starProjection : F → F) ⁻¹' {0} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  rw [heq]; exact isClosed_singleton.preimage Vᗮ.starProjection.continuous

/-- When `Λ ∘L Λ* = id`, `Λ*` is an isometry: `‖Λ* e‖ = ‖e‖`. -/
theorem norm_adjoint_eq_of_comp_adjoint_eq_id (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y) (e : Y) :
    ‖Λ.adjoint e‖ = ‖e‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hΛ,
    ContinuousLinearMap.id_apply]

/-- When `Λ ∘L Λ* = id` and `W = ker Λ`, `P_{W⊥} = Λ* ∘L Λ` (L1638–1639). -/
theorem starProjection_ker_orthogonal_eq (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y) :
    (LinearMap.ker Λ.toLinearMap)ᗮ.starProjection = Λ.adjoint.comp Λ := by
  let W := LinearMap.ker Λ.toLinearMap
  have : CompleteSpace W := (isClosed_singleton.preimage Λ.continuous).completeSpace_coe
  ext x
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · intro w hw
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      show Λ w = 0 from hw, inner_zero_left]
  · intro u hu
    have hx_ker : x - Λ.adjoint (Λ x) ∈ W := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
      change Λ x - (Λ.comp Λ.adjoint) (Λ x) = 0
      rw [hΛ, ContinuousLinearMap.id_apply, sub_self]
    rw [real_inner_comm]; exact hu _ hx_ker

/-- `V ⊔ ker Λ` is closed in `F` under Footnote 5 coercivity (making `(V ⊔ ker Λ)` a Hilbert
subspace with an orthogonal projection even in infinite dimensions). -/
theorem isClosed_sup_ker_of_coercive (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖) :
    IsClosed ((V ⊔ LinearMap.ker Λ.toLinearMap : Submodule ℝ F) : Set F) := by
  let W := LinearMap.ker Λ.toLinearMap
  have hW_cl : IsClosed (W : Set F) := isClosed_singleton.preimage Λ.continuous
  have hV_cl : IsClosed (V : Set F) := isClosed_of_hasOrthogonalProjection V
  have : CompleteSpace W := hW_cl.completeSpace_coe
  have hPW : Wᗮ.starProjection = Λ.adjoint.comp Λ := starProjection_ker_orthogonal_eq Λ hΛ
  obtain ⟨δ, hδ, hbound⟩ := hcoerc
  have hsep : ∀ v ∈ V, ∀ w ∈ W, δ * ‖v‖ ≤ ‖v + w‖ := fun v hv w hw ↦ by
    have hPv : Vᗮ.starProjection v = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hv
    have hΛw : Λ w = 0 := hw
    have hΛv : ‖Λ v‖ = ‖Wᗮ.starProjection (v + w)‖ := by
      rw [hPW, ContinuousLinearMap.comp_apply, map_add, hΛw, add_zero,
        norm_adjoint_eq_of_comp_adjoint_eq_id Λ hΛ]
    calc δ * ‖v‖ ≤ max ‖Vᗮ.starProjection v‖ ‖Λ v‖ := hbound v
      _ = ‖Λ v‖ := by rw [hPv, norm_zero, max_eq_right (norm_nonneg _)]
      _ = ‖Wᗮ.starProjection (v + w)‖ := hΛv
      _ ≤ ‖v + w‖ := Submodule.norm_starProjection_apply_le _ (v + w)
  refine IsSeqClosed.isClosed fun s l hs hlim ↦ ?_
  have hs' : ∀ n, ∃ v ∈ V, ∃ w ∈ W, s n = v + w := fun n ↦ by
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp (hs n)
    exact ⟨v, hv, w, hw, hvw.symm⟩
  choose v hv w hw hsvw using hs'
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (δ * ε) (mul_pos hδ hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle := hsep (v m - v n) (V.sub_mem (hv m) (hv n)) (w m - w n) (W.sub_mem (hw m) (hw n))
    rw [show (v m - v n) + (w m - w n) = s m - s n by rw [hsvw m, hsvw n]; abel,
      ← dist_eq_norm, ← dist_eq_norm] at hle
    have hdist := hN m hm n hn
    nlinarith
  obtain ⟨v₀, hv₀_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hv₀_mem : v₀ ∈ V := hV_cl.mem_of_tendsto hv₀_lim (Filter.Eventually.of_forall hv)
  have hw_lim : Filter.Tendsto w Filter.atTop (𝓝 (l - v₀)) := by
    rw [show w = fun n ↦ s n - v n by ext n; rw [hsvw n]; abel]
    exact hlim.sub hv₀_lim
  have hw₀_mem : l - v₀ ∈ W := hW_cl.mem_of_tendsto hw_lim (Filter.Eventually.of_forall hw)
  change l ∈ V ⊔ W
  rw [show l = v₀ + (l - v₀) by abel]
  exact Submodule.add_mem_sup hv₀_mem hw₀_mem

omit [CompleteSpace F] in
private lemma orthogonal_sup_eq_inf (V W : Submodule ℝ F) :
    (V ⊔ W)ᗮ = Vᗮ ⊓ Wᗮ := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun v hv ↦ h v (Submodule.mem_sup_left hv),
      fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩, fun ⟨hV, hW⟩ u hu ↦ ?_⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  rw [inner_add_left, hV v hv, hW w hw, add_zero]

omit [CompleteSpace F] in
private lemma starProjection_orthogonal_comm_of_le (Z Z' : Submodule ℝ F)
    [Z.HasOrthogonalProjection] [Z'.HasOrthogonalProjection] (h : Z ≤ Z') (x : F) :
    Z'.starProjection (Zᗮ.starProjection x) = Zᗮ.starProjection (Z'.starProjection x) := by
  have hcomm : Z.starProjection (Z'.starProjection x) = Z'.starProjection (Z.starProjection x) := by
    have h1 := congrArg (fun (L : F →L[ℝ] F) ↦ L x)
      (Submodule.starProjection_comp_starProjection_of_le h)
    have h2 : Z'.starProjection (Z.starProjection x) = Z.starProjection x :=
      Submodule.starProjection_eq_self_iff.mpr (h (Submodule.starProjection_apply_mem Z x))
    rw [ContinuousLinearMap.comp_apply] at h1
    rw [h1, h2]
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
    map_sub, hcomm]

theorem comp_adjoint_eq_zero_iff_range_adjoint_le_ker (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) :
    Γ.comp Λ.adjoint = 0 ↔ LinearMap.range Γ.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap := by
  constructor
  · intro h x hx
    obtain ⟨g, hg⟩ := hx
    rw [← hg, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have h' : (Γ.comp Λ.adjoint).adjoint = 0 := by rw [h, map_zero]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at h'
    exact congrArg (fun (L : G →L[ℝ] Y) ↦ L g) h'
  · intro h
    apply ContinuousLinearMap.adjoint.injective
    rw [map_zero, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    ext g; exact h ⟨g, rfl⟩

/-- Shared orthogonal splitting on `V ⊔ ker Λ` and `(V ⊔ ker Λ)ᗮ` for Theorem 6 (L1647–1726). -/
private lemma thmNov1_core_identities
    (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    [(V ⊔ LinearMap.ker Λ.toLinearMap).HasOrthogonalProjection]
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (f : F) (e : Y) :
    let W := LinearMap.ker Λ.toLinearMap
    let τ := tauOfSigma ε η σ
    let Δσ := regMap (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ Y) Λ
      (coercive_smul_of_coercive Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hcoerc) hσ
    let g := f - Δσ (Λ f + e)
    ‖Vᗮ.starProjection f‖ ^ 2 =
        ‖Vᗮ.starProjection ((V ⊔ W).starProjection g)‖ ^ 2 + ‖(V ⊔ W)ᗮ.starProjection f‖ ^ 2 ∧
      ‖e‖ ^ 2 =
        ‖Λ ((V ⊔ W).starProjection g)‖ ^ 2 + ‖(V ⊔ W)ᗮ.starProjection (Λ.adjoint e)‖ ^ 2 ∧
      ‖(V ⊔ W)ᗮ.starProjection g‖ ^ 2 ≤
        (1 - τ) * ‖(V ⊔ W)ᗮ.starProjection f‖ ^ 2 +
          τ * ‖(V ⊔ W)ᗮ.starProjection (Λ.adjoint e)‖ ^ 2 := by
  intro W τ Δσ g
  have hW_cl : IsClosed (W : Set F) := isClosed_singleton.preimage Λ.continuous
  have : CompleteSpace W := hW_cl.completeSpace_coe
  have hPW : Wᗮ.starProjection = Λ.adjoint.comp Λ := starProjection_ker_orthogonal_eq Λ hΛ
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := tauOfSigma_mem_Ioo hε hη hσ
  let f₀ : F := Δσ (Λ f + e)
  have hf₀_min : IsRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ τ (Λ f + e) f₀ :=
    (isRegMinimizer_smul_iff_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
      hε hη ⟨hσ.1.le, hσ.2.le⟩ (Λ f + e) f₀).mp
      (isRegMinimizer_regMap _ _ Λ _ hσ (Λ f + e))
  have hnorm := (eulerLagrange_iff_normalEq Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ τ
    (Λ f + e) f₀).mp
    ((isRegMinimizer_iff_eulerLagrange _ _ _ ⟨hτ.1.le, hτ.2.le⟩ _ _).mp hf₀_min)
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply] at hnorm
  have hPV_idem : ∀ x : F, Vᗮ.starProjection (Vᗮ.starProjection x) = Vᗮ.starProjection x :=
    fun x ↦ Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Vᗮ x)
  rw [(isSelfAdjoint_starProjection Vᗮ).adjoint_eq] at hnorm
  change (1 - τ) • Vᗮ.starProjection (Vᗮ.starProjection f₀) + τ • (Λ.adjoint.comp Λ) f₀ =
    τ • Λ.adjoint (Λ f + e) at hnorm
  rw [hPV_idem, ← hPW] at hnorm
  have hg_eq : (1 - τ) • Vᗮ.starProjection g + τ • Wᗮ.starProjection g =
      (1 - τ) • Vᗮ.starProjection f - τ • Λ.adjoint e := by
    have h1 : (1 - τ) • Vᗮ.starProjection g + τ • Wᗮ.starProjection g =
        ((1 - τ) • Vᗮ.starProjection f + τ • Wᗮ.starProjection f) -
          ((1 - τ) • Vᗮ.starProjection f₀ + τ • Wᗮ.starProjection f₀) := by
      dsimp [g]; rw [map_sub, map_sub]; module
    rw [h1, hnorm, hPW, ContinuousLinearMap.comp_apply, map_add]; module
  have hin_perp : (1 - τ) • (Vᗮ.starProjection g - Vᗮ.starProjection f) ∈ (V ⊔ W)ᗮ := by
    rw [orthogonal_sup_eq_inf]
    refine ⟨Submodule.smul_mem _ _ (Vᗮ.sub_mem
      (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)), ?_⟩
    rw [show (1 - τ) • (Vᗮ.starProjection g - Vᗮ.starProjection f) =
        (-τ) • (Λ.adjoint e + Wᗮ.starProjection g) by
      calc (1 - τ) • (Vᗮ.starProjection g - Vᗮ.starProjection f)
        _ = (1 - τ) • Vᗮ.starProjection g - (1 - τ) • Vᗮ.starProjection f := smul_sub _ _ _
        _ = -(τ • Λ.adjoint e + τ • Wᗮ.starProjection g) := by
            rw [show (1 - τ) • Vᗮ.starProjection g =
              ((1 - τ) • Vᗮ.starProjection f - τ • Λ.adjoint e) - τ • Wᗮ.starProjection g from
              eq_sub_of_add_eq hg_eq]; module
        _ = (-τ) • (Λ.adjoint e + Wᗮ.starProjection g) := by rw [neg_smul, smul_add]]
    refine Submodule.smul_mem _ _ (Wᗮ.add_mem ?_ (Submodule.starProjection_apply_mem _ _))
    intro w hw; rw [ContinuousLinearMap.adjoint_inner_right, show Λ w = 0 from hw, inner_zero_left]
  have hPVW_sub : (V ⊔ W).starProjection ((1 - τ) •
      (Vᗮ.starProjection g - Vᗮ.starProjection f)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := V ⊔ W)).mpr hin_perp
  have hPV_VW : (V ⊔ W).starProjection (Vᗮ.starProjection f) =
      (V ⊔ W).starProjection (Vᗮ.starProjection g) := by
    rw [map_smul, map_sub, smul_eq_zero] at hPVW_sub
    exact (sub_eq_zero.mp (hPVW_sub.resolve_left (sub_pos.mpr hτ.2).ne')).symm
  have hPW_VW : (V ⊔ W).starProjection (Λ.adjoint e) =
      -((V ⊔ W).starProjection (Wᗮ.starProjection g)) := by
    have hin_perp2 : (-τ) • (Λ.adjoint e + Wᗮ.starProjection g) ∈ (V ⊔ W)ᗮ := by
      have hsub : (1 - τ) • (Vᗮ.starProjection g - Vᗮ.starProjection f) =
          (-τ) • (Λ.adjoint e + Wᗮ.starProjection g) := by
        calc (1 - τ) • (Vᗮ.starProjection g - Vᗮ.starProjection f)
          _ = (1 - τ) • Vᗮ.starProjection g - (1 - τ) • Vᗮ.starProjection f := smul_sub _ _ _
          _ = -(τ • Λ.adjoint e + τ • Wᗮ.starProjection g) := by
              rw [show (1 - τ) • Vᗮ.starProjection g =
                ((1 - τ) • Vᗮ.starProjection f - τ • Λ.adjoint e) - τ • Wᗮ.starProjection g from
                eq_sub_of_add_eq hg_eq]; module
          _ = (-τ) • (Λ.adjoint e + Wᗮ.starProjection g) := by rw [neg_smul, smul_add]
      rwa [← hsub]
    have h0 := (Submodule.starProjection_apply_eq_zero_iff (K := V ⊔ W)).mpr hin_perp2
    rw [map_smul, map_add, smul_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left (h0.resolve_left (neg_ne_zero.mpr hτ.1.ne'))
  have hle_VW_V : (V ⊔ W)ᗮ ≤ Vᗮ := by rw [orthogonal_sup_eq_inf]; exact inf_le_left
  have hle_VW_W : (V ⊔ W)ᗮ ≤ Wᗮ := by rw [orthogonal_sup_eq_inf]; exact inf_le_right
  have hcomp_V : ∀ x : F, (V ⊔ W)ᗮ.starProjection (Vᗮ.starProjection x) =
      (V ⊔ W)ᗮ.starProjection x := fun x ↦ by
    simpa using congrArg (fun (L : F →L[ℝ] F) ↦ L x)
      (Submodule.starProjection_comp_starProjection_of_le hle_VW_V)
  have hcomp_W : ∀ x : F, (V ⊔ W)ᗮ.starProjection (Wᗮ.starProjection x) =
      (V ⊔ W)ᗮ.starProjection x := fun x ↦ by
    simpa using congrArg (fun (L : F →L[ℝ] F) ↦ L x)
      (Submodule.starProjection_comp_starProjection_of_le hle_VW_W)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Submodule.norm_sq_eq_add_norm_sq_starProjection (Vᗮ.starProjection f) (V ⊔ W)
    rw [hPV_VW, starProjection_orthogonal_comm_of_le V (V ⊔ W) le_sup_left g, hcomp_V f] at h1
    exact h1
  · have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection (Λ.adjoint e) (V ⊔ W)
    rw [norm_adjoint_eq_of_comp_adjoint_eq_id Λ hΛ, hPW_VW, norm_neg,
      starProjection_orthogonal_comm_of_le W (V ⊔ W) le_sup_right g] at h2
    have hnorm_W : ‖Wᗮ.starProjection ((V ⊔ W).starProjection g)‖ =
        ‖Λ ((V ⊔ W).starProjection g)‖ := by
      rw [hPW, ContinuousLinearMap.comp_apply, norm_adjoint_eq_of_comp_adjoint_eq_id Λ hΛ]
    rwa [hnorm_W] at h2
  · have hPperp_g : (V ⊔ W)ᗮ.starProjection g =
        (1 - τ) • (V ⊔ W)ᗮ.starProjection f - τ • (V ⊔ W)ᗮ.starProjection (Λ.adjoint e) := by
      have h := congrArg ((V ⊔ W)ᗮ.starProjection) hg_eq
      simp only [map_add, map_sub, map_smul, hcomp_V, hcomp_W] at h
      rwa [show (1 - τ) • (V ⊔ W)ᗮ.starProjection g + τ • (V ⊔ W)ᗮ.starProjection g =
        (V ⊔ W)ᗮ.starProjection g by rw [← add_smul, sub_add_cancel, one_smul]] at h
    let u := (V ⊔ W)ᗮ.starProjection f
    let v := -(V ⊔ W)ᗮ.starProjection (Λ.adjoint e)
    rw [show (V ⊔ W)ᗮ.starProjection g = (1 - τ) • u + τ • v by
      rw [hPperp_g]; dsimp [u, v]; module]
    have hquad : (1 - τ) * ‖u‖ ^ 2 + τ * ‖v‖ ^ 2 - ‖(1 - τ) • u + τ • v‖ ^ 2 =
        (1 - τ) * τ * ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2.le),
        Real.norm_of_nonneg hτ.1.le, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, norm_sub_sq_real]
      ring
    have hnn : 0 ≤ (1 - τ) * τ * ‖u - v‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2.le) hτ.1.le) (sq_nonneg _)
    have hnv : ‖v‖ = ‖(V ⊔ W)ᗮ.starProjection (Λ.adjoint e)‖ := norm_neg _
    dsimp only [u, v] at hquad hnn
    rw [hnv] at hquad
    linarith

/-- Core `\eqref{Const2bis} ↔ \eqref{Const1bis}` equivalence (L1640–1701) for Case 1:
`range(Γ*) ⊆ ker Λ`. -/
theorem sProcedure_const1_iff_const2_of_range_adjoint_le_ker
    (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (Γ : F →L[ℝ] G) (hΓ : LinearMap.range Γ.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let Δσ := regMap (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ Y) Λ
      (coercive_smul_of_coercive Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hcoerc) hσ
    (∀ f : F, ‖Γ f‖ ^ 2 ≤ c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖Λ f‖ ^ 2) ↔
      (∀ (f : F) (e : Y),
        ‖Γ (f - Δσ (Λ f + e))‖ ^ 2 ≤ c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖e‖ ^ 2) := by
  intro Δσ
  constructor
  · intro hconst2 f e
    let W := LinearMap.ker Λ.toLinearMap
    have : CompleteSpace (V ⊔ W : Submodule ℝ F) :=
      (isClosed_sup_ker_of_coercive V Λ hΛ hcoerc).completeSpace_coe
    let g := f - Δσ (Λ f + e)
    obtain ⟨hV_eq, he_eq, _⟩ := thmNov1_core_identities V Λ hΛ hcoerc hε hη hσ f e
    have hΓ_proj : Γ ((V ⊔ W).starProjection g) = Γ g := by
      refine eq_of_sub_eq_zero (ext_inner_right ℝ fun u ↦ ?_)
      have hmemVW : Γ.adjoint u ∈ V ⊔ W :=
        Submodule.mem_sup_right (show Γ.adjoint u ∈ W from hΓ ⟨u, rfl⟩)
      rw [inner_zero_left, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
        Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hmemVW,
        ContinuousLinearMap.adjoint_inner_right, sub_self]
    have h1 := hconst2 ((V ⊔ W).starProjection g)
    have h2 : c * ‖Vᗮ.starProjection ((V ⊔ W).starProjection g)‖ ^ 2 +
        d * ‖Λ ((V ⊔ W).starProjection g)‖ ^ 2 ≤ c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖e‖ ^ 2 := by
      rw [hV_eq, he_eq]
      nlinarith [sq_nonneg ‖(V ⊔ W)ᗮ.starProjection f‖,
        sq_nonneg ‖(V ⊔ W)ᗮ.starProjection (Λ.adjoint e)‖]
    change ‖Γ g‖ ^ 2 ≤ _
    rw [← hΓ_proj]
    exact h1.trans h2
  · intro hconst1 f
    have h := hconst1 f (-Λ f)
    rw [add_neg_cancel, map_zero, sub_zero, norm_neg] at h
    exact h

/-- Core `\eqref{Const2bis} ↔ \eqref{Const1bis}` equivalence (L1640–1728) for Case 2:
`Γ = Id`, under the explicit non-degeneracy assumptions `V ≠ ⊥` and `ker Λ ≠ ⊥` from L1719. -/
theorem sProcedure_const1_iff_const2_of_id
    (V : Submodule ℝ F) [V.HasOrthogonalProjection] (hV : V ≠ ⊥)
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let Δσ := regMap (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ Y) Λ
      (coercive_smul_of_coercive Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hcoerc) hσ
    (∀ f : F, ‖f‖ ^ 2 ≤ c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖Λ f‖ ^ 2) ↔
      (∀ (f : F) (e : Y),
        ‖f - Δσ (Λ f + e)‖ ^ 2 ≤ c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖e‖ ^ 2) := by
  intro Δσ
  constructor
  · intro hconst2 f e
    let W := LinearMap.ker Λ.toLinearMap
    have hW_cl : IsClosed (W : Set F) := isClosed_singleton.preimage Λ.continuous
    have : CompleteSpace W := hW_cl.completeSpace_coe
    have : CompleteSpace (V ⊔ W : Submodule ℝ F) :=
      (isClosed_sup_ker_of_coercive V Λ hΛ hcoerc).completeSpace_coe
    have hPW : Wᗮ.starProjection = Λ.adjoint.comp Λ := starProjection_ker_orthogonal_eq Λ hΛ
    have hc1 : 1 ≤ c := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have h0 := hconst2 w
      rw [show Λ w = 0 from hw, norm_zero, sq_eq_zero_iff.mpr rfl, mul_zero, add_zero] at h0
      have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0)
      have hP_le : ‖Vᗮ.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (Submodule.norm_starProjection_apply_le _ w)
      have h1 : ‖w‖ ^ 2 ≤ c * ‖w‖ ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hP_le hc)
      nlinarith
    have hd1 : 1 ≤ d := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      have h0 := hconst2 v
      rw [Submodule.starProjection_orthogonal_apply_eq_zero hv, norm_zero,
        sq_eq_zero_iff.mpr rfl, mul_zero, zero_add] at h0
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0)
      have hW_le : ‖Λ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← norm_adjoint_eq_of_comp_adjoint_eq_id Λ hΛ (Λ v), ← ContinuousLinearMap.comp_apply,
          ← hPW]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (Submodule.norm_starProjection_apply_le _ v)
      have h1 : ‖v‖ ^ 2 ≤ d * ‖v‖ ^ 2 := h0.trans (mul_le_mul_of_nonneg_left hW_le hd)
      nlinarith
    let g := f - Δσ (Λ f + e)
    obtain ⟨hV_eq, he_eq, hconv⟩ := thmNov1_core_identities V Λ hΛ hcoerc hε hη hσ f e
    have hτ := tauOfSigma_mem_Ioo hε hη hσ
    have hα : ‖(V ⊔ W).starProjection g‖ ^ 2 ≤
        c * ‖Vᗮ.starProjection ((V ⊔ W).starProjection g)‖ ^ 2 +
          d * ‖Λ ((V ⊔ W).starProjection g)‖ ^ 2 := hconst2 _
    have hβ : ‖(V ⊔ W)ᗮ.starProjection g‖ ^ 2 ≤
        c * ‖(V ⊔ W)ᗮ.starProjection f‖ ^ 2 +
          d * ‖(V ⊔ W)ᗮ.starProjection (Λ.adjoint e)‖ ^ 2 :=
      hconv.trans (add_le_add
        (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) (sq_nonneg _)))
    have hg_pyth := Submodule.norm_sq_eq_add_norm_sq_starProjection g (V ⊔ W)
    change ‖g‖ ^ 2 ≤ _
    rw [hg_pyth, hV_eq, he_eq]; linarith
  · intro hconst1 f
    have h := hconst1 f (-Λ f)
    rw [add_neg_cancel, map_zero, sub_zero, norm_neg] at h
    exact h

omit [CompleteSpace G] in
private theorem thmNov1_of_const_equiv
    (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hequiv : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      ((∀ f : F, ‖Γ f‖ ^ 2 ≤ c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖Λ f‖ ^ 2) ↔
        (∀ (f : F) (e : Y),
          ‖Γ (f - regMap (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ Y) Λ
            (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσ (Λ f + e))‖ ^ 2 ≤
            c * ‖Vᗮ.starProjection f‖ ^ 2 + d * ‖e‖ ^ 2))) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let Δσ := regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσ
    NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) (Γ.comp Δσ) ∧
      inaccurateGWCE T U Λ Γ (Γ.comp Δσ) =
        NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError
          (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) ∧
      inaccurateGWCE T U Λ Γ (Γ.comp Δσ) =
        sInf {r : ℝ | ∃ Δ : Y → G,
          BddAbove {x : ℝ | ∃ (f : F) (e : Y),
            ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ x = ‖Γ f - Δ (Λ f + e)‖} ∧
          r = inaccurateGWCE T U Λ Γ Δ} := by
  intro T U Δσ
  have hcoercTU := coercive_smul_of_coercive Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
    hε hη hcoerc
  have hBdd := bddAbove_sq_norm_comp_of_coercive T U Λ Γ hcoercTU
  have hleast := isLeast_sProcedure_two_sq_norm_comp
    T.toLinearMap U.toLinearMap Λ.toLinearMap Γ.toLinearMap hBdd
  obtain ⟨a, b, ha, hb, hs_eq, hquad⟩ := hleast.1
  let c : ℝ := a / ε ^ 2; let d : ℝ := b / η ^ 2
  have hc : 0 ≤ c := div_nonneg ha (sq_nonneg _)
  have hd : 0 ≤ d := div_nonneg hb (sq_nonneg _)
  have hT_eq : ∀ f : F, c * ‖Vᗮ.starProjection f‖ ^ 2 = a * ‖T f‖ ^ 2 := fun f ↦ by
    dsimp [c, T]; rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, mul_pow]
    field_simp [hε.ne']
  have hU_eq : ∀ y : Y, d * ‖y‖ ^ 2 = b * ‖U y‖ ^ 2 := fun y ↦ by
    dsimp [d, U]; rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hη).le, mul_pow]
    field_simp [hη.ne']
  have hconst1 := (hequiv c d hc hd).mp fun f ↦ by
    simpa only [ContinuousLinearMap.coe_coe, ← hT_eq f, ← hU_eq (Λ f)] using hquad f
  have hconst1_ab : ∀ (f : F) (e : Y),
      ‖(Γ - (Γ.comp Δσ).comp Λ) f - (Γ.comp Δσ) e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 :=
    fun f e ↦ by
      have h0 := hconst1 f e
      have hmap : (Γ - (Γ.comp Δσ).comp Λ) f - (Γ.comp Δσ) e = Γ (f - Δσ (Λ f + e)) := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]
        abel
      rw [hmap, ← hT_eq f, ← hU_eq e]; exact h0
  have hgwce_sq : (inaccurateGWCE T U Λ Γ (Γ.comp Δσ)) ^ 2 ≤ a + b :=
    (isLeast_sProcedure_inaccurateGWCE_sq_of_linear T U Λ Γ (Γ.comp Δσ)
      ⟨a + b, a, b, ha, hb, rfl, hconst1_ab⟩).2 ⟨a, b, ha, hb, rfl, hconst1_ab⟩
  have hBdd_σ : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ r = ‖Γ f - (Γ.comp Δσ) (Λ f + e)‖} := by
    refine (bddAbove_sq_norm_prod_iff T U Λ Γ (Γ.comp Δσ)).mpr ⟨a + b, ?_⟩
    rintro r ⟨f, e, hf, he, rfl⟩
    rw [show Γ f - (Γ.comp Δσ) (Λ f + e) = (Γ - (Γ.comp Δσ).comp Λ) f - (Γ.comp Δσ) e by
      simp [map_add]; abel]
    calc ‖(Γ - (Γ.comp Δσ).comp Λ) f - (Γ.comp Δσ) e‖ ^ 2
      _ ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 := hconst1_ab f e
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left he hb)
      _ = a + b := by ring
  have hintr_eq := intrinsicRecoveryError_compound_eq_ofReal T U Λ Γ hcoercTU
  have hab_eq : a + b = sInf {s : ℝ | ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ s = a' + b' ∧
      ∀ f : F, ‖Γ f‖ ^ 2 ≤ a' * ‖T f‖ ^ 2 + b' * ‖U (Λ f)‖ ^ 2} := by
    simpa [ContinuousLinearMap.coe_coe] using hs_eq.symm.trans hleast.csInf_eq.symm
  have hgwce_le_sqrt : inaccurateGWCE T U Λ Γ (Γ.comp Δσ) ≤ Real.sqrt (a + b) := by
    have hsq := Real.sqrt_le_sqrt hgwce_sq
    rwa [Real.sqrt_sq (inaccurateGWCE_nonneg _ _ _ _ _)] at hsq
  have herr_le : NumericalAnalysis.OptimalRecovery.recoveryError
      (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) (Γ.comp Δσ) ≤
      NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) := by
    rw [← ofReal_inaccurateGWCE_of_bddAbove T U Λ Γ (Γ.comp Δσ) hBdd_σ, hintr_eq, ← hab_eq]
    exact ENNReal.ofReal_le_ofReal hgwce_le_sqrt
  have hopt : NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
      (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) (Γ.comp Δσ) :=
    NumericalAnalysis.OptimalRecovery.isOptimalRecovery_iff_le.mpr herr_le
  have hreal_eq : inaccurateGWCE T U Λ Γ (Γ.comp Δσ) =
      NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) := by
    rw [inaccurateGWCE_eq_realRecoveryError,
      NumericalAnalysis.OptimalRecovery.realRecoveryError_def, hopt,
      ← NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError_def]
  refine ⟨hopt, hreal_eq, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, Γ.comp Δσ, hBdd_σ, rfl⟩ ?_
    rintro _ ⟨Δ, hBΔ, rfl⟩
    have h1 := NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_le_recoveryError
      (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) Δ
    rw [← hopt, ← ofReal_inaccurateGWCE_of_bddAbove T U Λ Γ (Γ.comp Δσ) hBdd_σ,
      ← ofReal_inaccurateGWCE_of_bddAbove T U Λ Γ Δ hBΔ] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (inaccurateGWCE_nonneg _ _ _ _ _),
      ENNReal.toReal_ofReal (inaccurateGWCE_nonneg _ _ _ _ _)] at h2
  · exact csInf_le ⟨0, by rintro _ ⟨Δ, _, rfl⟩; exact inaccurateGWCE_nonneg _ _ _ _ _⟩
      ⟨Γ.comp Δσ, hBdd_σ, rfl⟩

/-- **Theorem 6, Case 1 (`\label{ThmNov1}`, L1590–1701)**: when `Λ ∘L Λ* = id` and
`range(Γ*) ⊆ ker Λ`, every regularization map `Γ ∘ Δ^σ` (`σ ∈ (0, 1)`) is globally optimal. -/
theorem thmNov1_range_adjoint_le_ker
    (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (Γ : F →L[ℝ] G) (hΓ : LinearMap.range Γ.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let Δσ := regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσ
    NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
        (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) (Γ.comp Δσ) ∧
      inaccurateGWCE T U Λ Γ (Γ.comp Δσ) =
        NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError
          (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) ∧
      inaccurateGWCE T U Λ Γ (Γ.comp Δσ) =
        sInf {r : ℝ | ∃ Δ : Y → G,
          BddAbove {x : ℝ | ∃ (f : F) (e : Y),
            ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ x = ‖Γ f - Δ (Λ f + e)‖} ∧
          r = inaccurateGWCE T U Λ Γ Δ} :=
  thmNov1_of_const_equiv V Λ Γ hcoerc hε hη hσ fun _ _ hc hd ↦
    sProcedure_const1_iff_const2_of_range_adjoint_le_ker V Λ hΛ Γ hΓ hcoerc hε hη hσ hc hd

/-- **Theorem 6, Case 2 (`\label{ThmNov1}`, L1590–1728)**: when `Λ ∘L Λ* = id`, `Γ = Id`, and
nondegeneracy `V ≠ ⊥`, `ker Λ ≠ ⊥` holds (used at L1719 to force `c, d ≥ 1`), every regularization
map `Δ^σ` (`σ ∈ (0, 1)`) is globally optimal for full recovery. -/
theorem thmNov1_id
    (V : Submodule ℝ F) [V.HasOrthogonalProjection] (hV : V ≠ ⊥)
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let Δσ := regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσ
    NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
        (compoundTargetMap Y (ContinuousLinearMap.id ℝ F)) (compoundInfoMap Λ)
        (compoundModelSet T U) Δσ ∧
      inaccurateGWCE T U Λ (ContinuousLinearMap.id ℝ F) Δσ =
        NumericalAnalysis.OptimalRecovery.realIntrinsicRecoveryError
          (compoundTargetMap Y (ContinuousLinearMap.id ℝ F)) (compoundInfoMap Λ)
          (compoundModelSet T U) ∧
      inaccurateGWCE T U Λ (ContinuousLinearMap.id ℝ F) Δσ =
        sInf {r : ℝ | ∃ Δ : Y → F,
          BddAbove {x : ℝ | ∃ (f : F) (e : Y),
            ‖T f‖ ≤ 1 ∧ ‖U e‖ ≤ 1 ∧ x = ‖f - Δ (Λ f + e)‖} ∧
          r = inaccurateGWCE T U Λ (ContinuousLinearMap.id ℝ F) Δ} := by
  simpa using thmNov1_of_const_equiv V Λ (ContinuousLinearMap.id ℝ F) hcoerc hε hη hσ
    fun _ _ hc hd ↦ sProcedure_const1_iff_const2_of_id V hV Λ hΛ hW hcoerc hε hη hσ hc hd

omit [CompleteSpace G] in
/-- **Direct unobserved-entries remark (L1732–1740)**: when `Γ ∘L Λ* = 0` (so `range(Γ*) ⊆ ker Λ`),
`Γ (τ • u₀ + v₀) = Γ v₀` is independent of `τ` for any `u₀ ∈ range Λ*`. -/
theorem thmNov1_unobserved_eval_indep_of_tau
    (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (hΓ : Γ.comp Λ.adjoint = 0)
    {u₀ : F} (hu₀ : u₀ ∈ LinearMap.range Λ.adjoint.toLinearMap) (v₀ : F) (τ : ℝ) :
    Γ (τ • u₀ + v₀) = Γ v₀ := by
  obtain ⟨z, hz⟩ := hu₀
  have hΓu₀ : Γ u₀ = 0 := by rw [← hz]; exact congrArg (fun (L : Y →L[ℝ] G) ↦ L z) hΓ
  rw [map_add, map_smul, hΓu₀, smul_zero, zero_add]

omit [CompleteSpace G] in
/-- Specialization of `thmNov1_unobserved_eval_indep_of_tau` to `regMap`. -/
theorem thmNov1_unobserved_regMap_indep_of_sigma
    (V : Submodule ℝ F) [V.HasOrthogonalProjection]
    (Λ : F →L[ℝ] Y) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (Γ : F →L[ℝ] G) (hΓ : Γ.comp Λ.adjoint = 0)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ₁ σ₂ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
    {y : Y} {u₀ v₀ : F} (hu₀_perp : u₀ ∈ Vᗮ)
    (hu₀_ran : u₀ ∈ LinearMap.range Λ.adjoint.toLinearMap) (hv₀ : v₀ ∈ V)
    (hinterp : Λ (u₀ + v₀) = y) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let hT := coercive_smul_of_coercive _ _ Λ hε hη hcoerc
    Γ (regMap T U Λ hT hσ₁ y) = Γ (regMap T U Λ hT hσ₂ y) := by
  intro T U hT
  let τ₁ := tauOfSigma ε η σ₁; let τ₂ := tauOfSigma ε η σ₂
  have hτ₁ : τ₁ ∈ Set.Ioo (0 : ℝ) 1 := tauOfSigma_mem_Ioo hε hη hσ₁
  have hτ₂ : τ₂ ∈ Set.Ioo (0 : ℝ) 1 := tauOfSigma_mem_Ioo hε hη hσ₂
  have heq1 : regMap T U Λ hT hσ₁ y = τ₁ • u₀ + v₀ := by
    rw [regMap_smul_eq_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hσ₁ hcoerc]
    exact (eq_regMap_of_isRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hcoerc hτ₁
      (isRegMinimizer_trajectory V Λ hΛ hu₀_perp hu₀_ran hv₀ hinterp ⟨hτ₁.1.le, hτ₁.2.le⟩)).symm
  have heq2 : regMap T U Λ hT hσ₂ y = τ₂ • u₀ + v₀ := by
    rw [regMap_smul_eq_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hσ₂ hcoerc]
    exact (eq_regMap_of_isRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hcoerc hτ₂
      (isRegMinimizer_trajectory V Λ hΛ hu₀_perp hu₀_ran hv₀ hinterp ⟨hτ₂.1.le, hτ₂.2.le⟩)).symm
  rw [heq1, heq2, thmNov1_unobserved_eval_indep_of_tau Λ Γ hΓ hu₀_ran v₀ τ₁,
    thmNov1_unobserved_eval_indep_of_tau Λ Γ hΓ hu₀_ran v₀ τ₂]

/-- **Non-vacuity witness for Theorem 6 (`\label{ThmNov1}`)**: on `F = EuclideanSpace ℝ (Fin 2)`
with `V = span {(1, 1)}`, `Λ f = f 1`, `Γ f = f 0`, `ε = η = 1`, and `σ = 1 / 2`, all hypotheses
of both Case 1 (`range(Γ*) ⊆ ker Λ`, `Γ ≠ 0`) and Case 2 (`Γ = Id`, `V ≠ ⊥`, `ker Λ ≠ ⊥`,
coercivity, `Λ Λ* = id`) hold jointly and non-trivially. -/
theorem thmNov1_nonvacuity_witness :
    let F := EuclideanSpace ℝ (Fin 2)
    let diag : F := WithLp.toLp 2 ![1, 1]
    let e₀ : F := EuclideanSpace.single 0 1
    let e₁ : F := EuclideanSpace.single 1 1
    let V : Submodule ℝ F := ℝ ∙ diag
    let Λ : F →L[ℝ] ℝ := innerSL ℝ e₁
    let Γ : F →L[ℝ] ℝ := innerSL ℝ e₀
    let T : F →L[ℝ] F := (1 : ℝ)⁻¹ • Vᗮ.starProjection
    let U : ℝ →L[ℝ] ℝ := (1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    ∃ (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
      (hσ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1),
      V ≠ ⊥ ∧ LinearMap.ker Λ.toLinearMap ≠ ⊥ ∧
        Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ ℝ ∧
        Γ ≠ 0 ∧ LinearMap.range Γ.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap ∧
        NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
          (compoundTargetMap ℝ Γ) (compoundInfoMap Λ) (compoundModelSet T U)
          (Γ.comp (regMap T U Λ
            (coercive_smul_of_coercive _ _ Λ one_pos one_pos hcoerc) hσ)) ∧
        NumericalAnalysis.OptimalRecovery.IsOptimalRecovery
          (compoundTargetMap ℝ (ContinuousLinearMap.id ℝ F)) (compoundInfoMap Λ)
          (compoundModelSet T U)
          (regMap T U Λ
            (coercive_smul_of_coercive _ _ Λ one_pos one_pos hcoerc) hσ) := by
  intro F diag e₀ e₁ V Λ Γ T U
  have hdiag_ne : diag ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [diag] at h0
  have hV_ne : V ≠ ⊥ := fun hbot ↦ hdiag_ne <| by
    have hmem : diag ∈ V := Submodule.mem_span_singleton_self diag
    rwa [hbot, Submodule.mem_bot] at hmem
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e₀] at h0
  have hΛ_apply : ∀ f : F, Λ f = f 1 := fun f ↦ by
    change innerSL ℝ e₁ f = f 1
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
  have hΓ_apply : ∀ f : F, Γ f = f 0 := fun f ↦ by
    change innerSL ℝ e₀ f = f 0
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
  have hW_ne : LinearMap.ker Λ.toLinearMap ≠ ⊥ := fun hbot ↦ he₀_ne <| by
    have hmem : e₀ ∈ LinearMap.ker Λ.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΛ_apply]; simp [e₀]
    rwa [hbot, Submodule.mem_bot] at hmem
  have hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΛ_apply]
    dsimp [Λ]
    rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul]
    simp [e₁]
  have hΓ_ne : Γ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun (L : F →L[ℝ] ℝ) ↦ L e₀) h
    rw [zero_apply, hΓ_apply] at h0; simp [e₀] at h0
  have hΓ_ker : LinearMap.range Γ.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap := by
    rw [← comp_adjoint_eq_zero_iff_range_adjoint_le_ker]
    ext
    rw [ContinuousLinearMap.comp_apply, zero_apply, hΓ_apply]
    dsimp [Λ]
    rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul]
    simp [e₁]
  have hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖ := by
    refine ⟨1 / 3, by norm_num, fun f ↦ ?_⟩
    have hV_proj : V.starProjection f = ((f 0 + f 1) / 2) • diag := by
      have hnorm2 : ‖diag‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [diag, dotProduct, Fin.sum_univ_two]; norm_num
      have hin : ⟪diag, f⟫_ℝ = f 0 + f 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [diag, dotProduct, Fin.sum_univ_two]
      dsimp [V]
      rw [Submodule.starProjection_singleton, hnorm2, hin]; norm_num
    have hPV_sq : ‖Vᗮ.starProjection f‖ ^ 2 = (f 0 - f 1) ^ 2 / 2 := by
      rw [Submodule.starProjection_orthogonal_val, hV_proj, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply]
      simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      change (f 0 - ((f 0 + f 1) / 2) * (diag 0)) * (f 0 - ((f 0 + f 1) / 2) * (diag 0)) +
        (f 1 - ((f 0 + f 1) / 2) * (diag 1)) * (f 1 - ((f 0 + f 1) / 2) * (diag 1)) = _
      have hd0 : diag 0 = 1 := rfl
      have hd1 : diag 1 = 1 := rfl
      rw [hd0, hd1]
      ring
    have hnorm_sq : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, sq]
    have hΛ_sq : ‖Λ f‖ ^ 2 = f 1 ^ 2 := by rw [hΛ_apply, Real.norm_eq_abs, sq_abs]
    have hmax_sq : (1 / 3 * ‖f‖) ^ 2 ≤ (max ‖Vᗮ.starProjection f‖ ‖Λ f‖) ^ 2 := by
      have ha : (f 0 - f 1) ^ 2 / 2 ≤ (max ‖Vᗮ.starProjection f‖ ‖Λ f‖) ^ 2 := by
        rw [← hPV_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))).mpr (le_max_left _ _)
      have hb : f 1 ^ 2 ≤ (max ‖Vᗮ.starProjection f‖ ‖Λ f‖) ^ 2 := by
        rw [← hΛ_sq]
        exact (sq_le_sq₀ (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))).mpr (le_max_right _ _)
      have h4 : (f 0 ^ 2 + f 1 ^ 2) ≤ 8 * (max ‖Vᗮ.starProjection f‖ ‖Λ f‖) ^ 2 := by
        nlinarith [sq_nonneg (f 0 - 2 * f 1), sq_nonneg (f 0 + f 1)]
      rw [mul_pow, hnorm_sq]
      linarith [show (1 / 3 : ℝ) ^ 2 * (f 0 ^ 2 + f 1 ^ 2) ≤ (1 / 8 : ℝ) * (f 0 ^ 2 + f 1 ^ 2) by
        nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]]
    have hle_sqrt := Real.sqrt_le_sqrt hmax_sq
    rwa [Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _)),
      Real.sqrt_sq (le_max_of_le_left (norm_nonneg _))] at hle_sqrt
  have hσ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcase1 := thmNov1_range_adjoint_le_ker V Λ hΛ Γ hΓ_ker hcoerc one_pos one_pos hσ
  have hcase2 := thmNov1_id V hV_ne Λ hΛ hW_ne hcoerc one_pos one_pos hσ
  exact ⟨hcoerc, hσ, hV_ne, hW_ne, hΛ, hΓ_ne, hΓ_ker, hcase1.1, hcase2.1⟩

end TheoremNov1

end Papers.arxiv_2609_38749

end
