module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2603_21004.TestStatistics

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Centered Gaussian LM Representation, Drift, and Asymptotic Convergence Helpers

This module provides the foundational definitions and helper lemmas for Section 4 of Moreira,
Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`):

1. **Exact Gaussian representation of $LM_1$ (`\eqref{eq:LM1_rep}`)**:
   `centeredPivotalStat` ($U_S = S_{\mathrm{piv}} - \Delta \Sigma_{11}^{-1/2} \mu$),
   `centeredSufficientStat`
   ($U_T = T - (\Sigma^{22})^{1/2}(I_k - \Delta\Sigma_{21}\Sigma_{11}^{-1})\mu$),
   their joint standard Gaussian law `hasLaw_joint_centeredPivotalStat_centeredSufficientStat`,
   and the exact formula `lm1Stat_eq_rep`.
2. **LM drift and strong-instrument fixed-alternative variance**:
   `lmDrift` $c(\Delta, \mu)$, `sivFAGamma` $\gamma$, `orthProjCompl` $M_\gamma$,
   `sivFAAsympVar` $\sigma^2_{\mathrm{FA}}$, numerator/denominator decomposition
   `sivFAAsympVar_eq_sivFANumVar_add_sivFADenVar` (eqs. 4.4–4.5), and `one_le_sivFAAsympVar`.
3. **Asymptotic convergence helpers**:
   `tendsto_inv_sqrt_cfcSqrt_apply` via Hermitian functional-calculus continuity
   (`TauCeti.continuousOn_matrix_cfc`), `tendstoInMeasure_zero_of_tendstoInDistribution_zero`,
   and `map_inner_standard_joint`.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 4
(`\label{sec:LMbounds}`, lines 594–716): `\eqref{eq:LM1_rep}` and the objects entering
Proposition 2 and Theorem 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section MatrixHelpers

private lemma mulVec_dotProduct_mulVec {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    (A : Matrix m n ℝ) (B : Matrix m o ℝ) (x : n → ℝ) (y : o → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [← Matrix.vecMul_transpose A x, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    ⟪μ, A.toEuclideanLin μ⟫ = μ.ofLp ⬝ᵥ (A *ᵥ μ.ofLp) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

private lemma inv_cfcSqrt_mul_cfcSqrt_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M))

private lemma cfcSqrt_mul_inv_cfcSqrt_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M))

lemma inv_cfcSqrt_mul_self_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  have h0 := hM.inv_sub_smul_eq_conjugate 0 0
  simp only [zero_smul, sub_zero, Matrix.mul_one] at h0; exact h0.symm

lemma transpose_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (ProbabilityTheory.posDef_inv_cfcSqrt hM).isHermitian.eq

end MatrixHelpers

section LMRepresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered pivotal vector $U_S = S_{\mathrm{piv}} - \Delta \Sigma_{11}^{-1/2}\mu$. -/
def centeredPivotalStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : EuclideanSpace ℝ ι :=
  pivotalStat S β₀ vecR - Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)

lemma centeredPivotalStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    centeredPivotalStat S β₀ Δ μ vecR =
      pivotalStat S β₀ vecR - Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ) := by
  unfold centeredPivotalStat; rfl

/-- Centered sufficient vector
$U_T = T - (\Sigma^{22})^{1/2}(I_k - \Delta \Sigma_{21}\Sigma_{11}^{-1})\mu$. -/
def centeredSufficientStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : EuclideanSpace ℝ ι :=
  sufficientStat S β₀ vecR -
    (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
      (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)

lemma centeredSufficientStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    centeredSufficientStat S β₀ Δ μ vecR =
      sufficientStat S β₀ vecR -
        (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ) := by
  unfold centeredSufficientStat; rfl

@[fun_prop]
theorem measurable_centeredPivotalStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) : Measurable (centeredPivotalStat S β₀ Δ μ) := by
  have h : centeredPivotalStat S β₀ Δ μ = fun vecR ↦
      pivotalStat S β₀ vecR - Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ) :=
    funext fun vecR ↦ centeredPivotalStat_def S β₀ Δ μ vecR
  rw [h]; fun_prop

@[fun_prop]
theorem measurable_centeredSufficientStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) : Measurable (centeredSufficientStat S β₀ Δ μ) := by
  have h : centeredSufficientStat S β₀ Δ μ = fun vecR ↦
      sufficientStat S β₀ vecR -
        (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ) :=
    funext fun vecR ↦ centeredSufficientStat_def S β₀ Δ μ vecR
  rw [h]; fun_prop

/-- Joint standard Gaussian law of $(U_S, U_T)$ when
$\mathrm{vec}(R) \sim \mathcal{N}(\mathrm{vec}(\mu a_{\beta_0 + \Delta}'), S)$. -/
theorem hasLaw_joint_centeredPivotalStat_centeredSufficientStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (centeredPivotalStat S β₀ Δ μ (vecR ω)).ofLp
        (centeredSufficientStat S β₀ Δ μ (vecR ω)).ofLp))
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P := by
  have hj := hasLaw_joint_pivotalStat_sufficientStat hS β₀ Δ μ hR
  let m₀ : EuclideanSpace ℝ (ι ⊕ ι) :=
    WithLp.toLp 2 (Sum.elim
      (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)).ofLp
      ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
        (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)).ofLp)
  have hshift := (HasLaw.mk (by fun_prop)
    (TauCeti.Probability.map_add_smul_multivariateGaussian m₀
      Matrix.PosSemidef.one (-m₀) 1)).fun_comp hj
  have hfun : (fun ω ↦ -m₀ + (1 : ℝ) • WithLp.toLp 2
      (Sum.elim (pivotalStat S β₀ (vecR ω)).ofLp (sufficientStat S β₀ (vecR ω)).ofLp)) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (centeredPivotalStat S β₀ Δ μ (vecR ω)).ofLp
        (centeredSufficientStat S β₀ Δ μ (vecR ω)).ofLp) := by
    ext ω (i | i) <;>
      simp [m₀, centeredPivotalStat_def, centeredSufficientStat_def, sub_eq_add_neg, add_comm]
  have hmean : -m₀ + (1 : ℝ) • m₀ = 0 := by simp
  have hcov : ((1 : ℝ) ^ 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 1 := by simp
  rwa [hfun, hmean, hcov] at hshift

private lemma lmWeightVec_sufficientStat_eq_rep
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lmWeightVec S β₀ (sufficientStat S β₀ vecR) =
      ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
        ((μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ) +
          ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
            (centeredSufficientStat S β₀ Δ μ vecR)) := by
  let v := μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ
  have hT : sufficientStat S β₀ vecR =
      (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin v + centeredSufficientStat S β₀ Δ μ vecR := by
    rw [centeredSufficientStat_def, add_sub_cancel]
  rw [lmWeightVec_def, hT, map_add, map_add]
  have hmul := inv_cfcSqrt_mul_cfcSqrt_self (posDef_sigmaInv22 hS β₀)
  congr 1 <;> ext i <;>
    simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]

/-- **Exact Gaussian representation of $LM_1$ (`\eqref{eq:LM1_rep}`)**:
expresses `lm1Stat S β₀ vecR` in terms of $U_S = \text{centeredPivotalStat}$ and
$U_T = \text{centeredSufficientStat}$. -/
theorem lm1Stat_eq_rep {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    lm1Stat S β₀ vecR =
      ⟪Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ) +
          centeredPivotalStat S β₀ Δ μ vecR,
        ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
          ((μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ) +
            ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
              (centeredSufficientStat S β₀ Δ μ vecR))⟫ /
      ‖((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
        ((μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ) +
          ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
            (centeredSufficientStat S β₀ Δ μ vecR))‖ := by
  have hS_piv : pivotalStat S β₀ vecR =
      Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ) +
        centeredPivotalStat S β₀ Δ μ vecR := by
    rw [centeredPivotalStat_def, add_sub_cancel]
  rw [lm1Stat_def, hS_piv, lmWeightVec_sufficientStat_eq_rep hS]

end LMRepresentation

section LMDriftAndVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Deterministic LM drift $c(\Delta, \mu)$ from eq. (4.3) in Theorem 2. -/
def lmDrift (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) : ℝ :=
  (Δ * ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ -
      Δ ^ 2 * ⟪μ, ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫) /
    Real.sqrt
      ⟪μ, ((1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀)) * (sigma11 S β₀)⁻¹ *
        (1 - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹))).toEuclideanLin μ⟫

lemma lmDrift_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    lmDrift S β₀ Δ μ =
      (Δ * ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ -
          Δ ^ 2 * ⟪μ, ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫) /
        Real.sqrt
          ⟪μ, ((1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀)) * (sigma11 S β₀)⁻¹ *
            (1 - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹))).toEuclideanLin μ⟫ := by
  unfold lmDrift; rfl

/-- Direction vector $\gamma = \Sigma_{11}^{-1/2}(I_k - \Delta \Sigma_{21}\Sigma_{11}^{-1})
D^{1/2}\pi$ from Theorem 2. -/
def sivFAGamma (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
    ((CFC.sqrt D).toEuclideanLin π -
      Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin ((CFC.sqrt D).toEuclideanLin π))

lemma sivFAGamma_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) :
    sivFAGamma S β₀ D Δ π =
      ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
        ((CFC.sqrt D).toEuclideanLin π -
          Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
            ((CFC.sqrt D).toEuclideanLin π)) := by
  unfold sivFAGamma; rfl

/-- Orthogonal complement projection matrix $M_\gamma = I_k - \frac{\gamma \gamma'}{\|\gamma\|^2}$
from Theorem 2. -/
def orthProjCompl (γ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - (‖γ‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ γ i * γ j

lemma orthProjCompl_def (γ : EuclideanSpace ℝ ι) :
    orthProjCompl γ = 1 - (‖γ‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ γ i * γ j := by
  unfold orthProjCompl; rfl

/-- Asymptotic variance $\sigma^2_{\mathrm{FA}}$ in Theorem 2 (`\label{Thm SIV-FA}`, eq. 4.2). -/
def sivFAAsympVar (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) : ℝ :=
  let γ := sivFAGamma S β₀ D Δ π; let Mγ := orthProjCompl γ
  let u := ((CFC.sqrt D).toEuclideanLin π)
  1 + ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
    ⟪u, ((CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ * (CFC.sqrt (sigma11 S β₀))⁻¹ *
      (sigmaInv22 S β₀)⁻¹ * (CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ *
      (CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin u⟫

lemma sivFAAsympVar_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) :
    sivFAAsympVar S β₀ D Δ π =
      let γ := sivFAGamma S β₀ D Δ π; let Mγ := orthProjCompl γ
      let u := ((CFC.sqrt D).toEuclideanLin π)
      1 + ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
        ⟪u, ((CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ * (CFC.sqrt (sigma11 S β₀))⁻¹ *
          (sigmaInv22 S β₀)⁻¹ * (CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ *
          (CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin u⟫ := by
  unfold sivFAAsympVar; rfl

/-- Numerator-variation component of the asymptotic variance from equation (4.4). -/
def sivFANumVar (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) : ℝ :=
  let γ := sivFAGamma S β₀ D Δ π; let u := ((CFC.sqrt D).toEuclideanLin π)
  1 + ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
    ⟪u, ((sigma11 S β₀)⁻¹ * (sigmaInv22 S β₀)⁻¹ * (sigma11 S β₀)⁻¹).toEuclideanLin u⟫

lemma sivFANumVar_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) :
    sivFANumVar S β₀ D Δ π =
      let γ := sivFAGamma S β₀ D Δ π; let u := ((CFC.sqrt D).toEuclideanLin π)
      1 + ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
        ⟪u, ((sigma11 S β₀)⁻¹ * (sigmaInv22 S β₀)⁻¹ * (sigma11 S β₀)⁻¹).toEuclideanLin u⟫ := by
  unfold sivFANumVar; rfl

/-- Denominator-variation component of the asymptotic variance from equation (4.5). -/
def sivFADenVar (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) : ℝ :=
  let γ := sivFAGamma S β₀ D Δ π; let Mγ := orthProjCompl γ
  let u := ((CFC.sqrt D).toEuclideanLin π)
  ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
    ⟪u, ((CFC.sqrt (sigma11 S β₀))⁻¹ *
      (Mγ * (CFC.sqrt (sigma11 S β₀))⁻¹ * (sigmaInv22 S β₀)⁻¹ *
        (CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ -
        (CFC.sqrt (sigma11 S β₀))⁻¹ * (sigmaInv22 S β₀)⁻¹ *
          (CFC.sqrt (sigma11 S β₀))⁻¹) *
      (CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin u⟫

lemma sivFADenVar_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) :
    sivFADenVar S β₀ D Δ π =
      let γ := sivFAGamma S β₀ D Δ π; let Mγ := orthProjCompl γ
      let u := ((CFC.sqrt D).toEuclideanLin π)
      ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
        ⟪u, ((CFC.sqrt (sigma11 S β₀))⁻¹ *
          (Mγ * (CFC.sqrt (sigma11 S β₀))⁻¹ * (sigmaInv22 S β₀)⁻¹ *
            (CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ -
            (CFC.sqrt (sigma11 S β₀))⁻¹ * (sigmaInv22 S β₀)⁻¹ *
              (CFC.sqrt (sigma11 S β₀))⁻¹) *
          (CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin u⟫ := by
  unfold sivFADenVar; rfl

/-- Decomposition of `sivFAAsympVar` into numerator variation (eq. 4.4) plus denominator
variation (eq. 4.5). -/
theorem sivFAAsympVar_eq_sivFANumVar_add_sivFADenVar
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) :
    sivFAAsympVar S β₀ D Δ π = sivFANumVar S β₀ D Δ π + sivFADenVar S β₀ D Δ π := by
  rw [sivFAAsympVar_def, sivFANumVar_def, sivFADenVar_def]
  set γ := sivFAGamma S β₀ D Δ π; set Mγ := orthProjCompl γ
  set u := (CFC.sqrt D).toEuclideanLin π; set R11 := (CFC.sqrt (sigma11 S β₀))⁻¹
  set Q := (sigmaInv22 S β₀)⁻¹
  have hRR := inv_cfcSqrt_mul_self_eq_inv (posDef_sigma11 hS β₀)
  have hmat : R11 * (Mγ * R11 * Q * R11 * Mγ - R11 * Q * R11) * R11 =
      R11 * Mγ * R11 * Q * R11 * Mγ * R11 - (sigma11 S β₀)⁻¹ * Q * (sigma11 S β₀)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; congr 1
    · simp only [Matrix.mul_assoc]
    · calc R11 * (R11 * Q * R11) * R11 = (R11 * R11) * Q * (R11 * R11) := by
            simp only [Matrix.mul_assoc]
        _ = (sigma11 S β₀)⁻¹ * Q * (sigma11 S β₀)⁻¹ := by rw [hRR]
  have hinner :
      ⟪u, (R11 * (Mγ * R11 * Q * R11 * Mγ - R11 * Q * R11) * R11).toEuclideanLin u⟫ =
        ⟪u, (R11 * Mγ * R11 * Q * R11 * Mγ * R11).toEuclideanLin u⟫ -
          ⟪u, ((sigma11 S β₀)⁻¹ * Q * (sigma11 S β₀)⁻¹).toEuclideanLin u⟫ := by
    have hsub_lin : (R11 * (Mγ * R11 * Q * R11 * Mγ - R11 * Q * R11) * R11).toEuclideanLin u =
        (R11 * Mγ * R11 * Q * R11 * Mγ * R11).toEuclideanLin u -
          ((sigma11 S β₀)⁻¹ * Q * (sigma11 S β₀)⁻¹).toEuclideanLin u := by
      ext i; simp [hmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hsub_lin, inner_sub_right]
  dsimp only; rw [hinner]; ring

lemma transpose_orthProjCompl (γ : EuclideanSpace ℝ ι) :
    (orthProjCompl γ)ᵀ = orthProjCompl γ := by
  ext i j; simp [orthProjCompl_def, Matrix.one_apply, eq_comm, mul_comm]

/-- The asymptotic variance in Theorem 2 satisfies $\sigma^2_{\mathrm{FA}} \ge 1$. -/
theorem one_le_sivFAAsympVar
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (D : Matrix ι ι ℝ) (Δ : ℝ) (π : EuclideanSpace ℝ ι) :
    1 ≤ sivFAAsympVar S β₀ D Δ π := by
  rw [sivFAAsympVar_def]
  set γ := sivFAGamma S β₀ D Δ π; set Mγ := orthProjCompl γ
  set u := (CFC.sqrt D).toEuclideanLin π; set R11 := (CFC.sqrt (sigma11 S β₀))⁻¹
  let w : EuclideanSpace ℝ ι := (R11 * Mγ * R11).toEuclideanLin u
  have htr : (R11 * Mγ * R11)ᵀ = R11 * Mγ * R11 := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_inv_cfcSqrt (posDef_sigma11 hS β₀),
      transpose_orthProjCompl, Matrix.mul_assoc]
  have hquad_eq :
      ⟪u, (R11 * Mγ * R11 * (sigmaInv22 S β₀)⁻¹ * R11 * Mγ * R11).toEuclideanLin u⟫ =
        ProbabilityTheory.mahalanobisForm (sigmaInv22 S β₀) w := by
    rw [ProbabilityTheory.mahalanobisForm_def, inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_eq_dotProduct]
    change u.ofLp ⬝ᵥ ((R11 * Mγ * R11 * (sigmaInv22 S β₀)⁻¹ * R11 * Mγ * R11) *ᵥ u.ofLp) =
      ((R11 * Mγ * R11) *ᵥ u.ofLp) ⬝ᵥ ((sigmaInv22 S β₀)⁻¹ *ᵥ ((R11 * Mγ * R11) *ᵥ u.ofLp))
    rw [mulVec_dotProduct_mulVec (R11 * Mγ * R11) (sigmaInv22 S β₀)⁻¹ u.ofLp
      ((R11 * Mγ * R11) *ᵥ u.ofLp), htr, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  dsimp only; rw [hquad_eq]
  have hnonneg : 0 ≤ ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
      ProbabilityTheory.mahalanobisForm (sigmaInv22 S β₀) w :=
    mul_nonneg (mul_nonneg (zpow_nonneg (norm_nonneg γ) _) (sq_nonneg Δ))
      (ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigmaInv22 hS β₀) w)
  linarith

lemma lmDrift_eq_inner_div_norm
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    let uμ := Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)
    let vμ := ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
      (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)
    lmDrift S β₀ Δ μ = ⟪uμ, vμ⟫ / ‖vμ‖ := by
  intro uμ vμ
  set R11 := (CFC.sqrt (sigma11 S β₀))⁻¹
  have hR11T := transpose_inv_cfcSqrt (posDef_sigma11 hS β₀)
  have hRR := inv_cfcSqrt_mul_self_eq_inv (posDef_sigma11 hS β₀)
  have h11_invT : ((sigma11 S β₀)⁻¹)ᵀ = (sigma11 S β₀)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_sigma11 hS β₀).inv.isHermitian.eq
  let A := 1 - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹)
  have hAT : Aᵀ = 1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀) := by
    dsimp [A]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, h11_invT, sigma21_eq_transpose hS β₀, Matrix.transpose_transpose]
  have hv_eq : vμ = (R11 * A).toEuclideanLin μ := by
    ext i; simp [vμ, A, R11, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnum : ⟪uμ, vμ⟫ = Δ * ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ -
      Δ ^ 2 * ⟪μ, ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ := by
    rw [hv_eq]; dsimp [uμ]; rw [inner_smul_left, conj_trivial]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    dsimp only [R11]
    simp_rw [mul_comm _ (((CFC.sqrt (sigma11 S β₀))⁻¹ *ᵥ μ.ofLp) _), mul_comm _ (μ.ofLp _)]
    change Δ * ((R11 *ᵥ μ.ofLp) ⬝ᵥ ((R11 * A) *ᵥ μ.ofLp)) =
      Δ * (μ.ofLp ⬝ᵥ ((sigma11 S β₀)⁻¹ *ᵥ μ.ofLp)) -
        Δ ^ 2 * (μ.ofLp ⬝ᵥ (((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹) *ᵥ μ.ofLp))
    have hdot : (R11 *ᵥ μ.ofLp) ⬝ᵥ ((R11 * A) *ᵥ μ.ofLp) =
        μ.ofLp ⬝ᵥ (((sigma11 S β₀)⁻¹ * A) *ᵥ μ.ofLp) := by
      rw [mulVec_dotProduct_mulVec, hR11T, ← Matrix.mul_assoc, hRR]
    rw [hdot]; dsimp [A]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc]; ring
  have hden : ‖vμ‖ = Real.sqrt
      ⟪μ, ((1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀)) * (sigma11 S β₀)⁻¹ *
        (1 - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹))).toEuclideanLin μ⟫ := by
    rw [← Real.sqrt_sq (norm_nonneg vμ), ← real_inner_self_eq_norm_sq, hv_eq]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp_rw [mul_comm _ (((R11 * A) *ᵥ μ.ofLp) _), mul_comm _ (μ.ofLp _)]
    change ((R11 * A) *ᵥ μ.ofLp) ⬝ᵥ ((R11 * A) *ᵥ μ.ofLp) =
      μ.ofLp ⬝ᵥ (((1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀)) * (sigma11 S β₀)⁻¹ * A) *ᵥ μ.ofLp)
    calc ((R11 * A) *ᵥ μ.ofLp) ⬝ᵥ ((R11 * A) *ᵥ μ.ofLp)
          = μ.ofLp ⬝ᵥ (((R11 * A)ᵀ * (R11 * A)) *ᵥ μ.ofLp) :=
            mulVec_dotProduct_mulVec (R11 * A) (R11 * A) μ.ofLp μ.ofLp
      _ = μ.ofLp ⬝ᵥ ((Aᵀ * (R11 * R11) * A) *ᵥ μ.ofLp) := by
            rw [Matrix.transpose_mul, hR11T]; simp only [R11, Matrix.mul_assoc]
      _ = μ.ofLp ⬝ᵥ (((1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀)) * (sigma11 S β₀)⁻¹ * A) *ᵥ
            μ.ofLp) := by rw [hAT, hRR]
  rw [lmDrift_def, hnum, hden]

end LMDriftAndVariance

section AsymptoticConvergenceHelpers

lemma norm_le_add_norm_sub {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
  calc ‖y‖ = ‖x + (y - x)‖ := by abel_nf
    _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
    _ = ‖x‖ + ‖x - y‖ := by rw [norm_sub_rev]

lemma measurable_lm1Stat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    Measurable (lm1Stat S β₀) := by
  have h : lm1Stat S β₀ = fun vecR ↦
      ⟪pivotalStat S β₀ vecR, lmWeightVec S β₀ (sufficientStat S β₀ vecR)⟫ /
        ‖lmWeightVec S β₀ (sufficientStat S β₀ vecR)‖ := funext fun vecR ↦ lm1Stat_def S β₀ vecR
  rw [h]
  have hwt : Measurable (fun vecR ↦ lmWeightVec S β₀ (sufficientStat S β₀ vecR)) := by
    have hwt' : lmWeightVec S β₀ =
        ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin :=
      funext fun t ↦ lmWeightVec_def S β₀ t
    rw [hwt']; fun_prop
  fun_prop

lemma tendsto_inv_sqrt_nat : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendstoInMeasure_const_of_tendsto {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoMetricSpace E]
    {y : ℕ → E} {c : E} (hy : Tendsto y atTop (𝓝 c)) :
    TendstoInMeasure P (fun n _ ↦ y n) atTop (fun _ ↦ c) := by
  classical
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.find (eventually_atTop.mp
    (Metric.tendsto_nhds.mp hy ε hε))) fun n hn ↦ ?_
  have hdist : dist (y n) c < ε :=
    (Nat.find_spec (eventually_atTop.mp (Metric.tendsto_nhds.mp hy ε hε))) n hn
  have hemp : {x : Ω | ε ≤ dist (y n) c} = ∅ := by ext _; simp [not_le.mpr hdist]
  simp [hemp]

lemma tendstoInMeasure_zero_of_tendstoInDistribution_zero
    {Ω Ω' E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E}
    (hY : TendstoInDistribution Y atTop (fun _ : Ω' ↦ (0 : E)) (fun _ ↦ P) P') :
    TendstoInMeasure P Y atTop (fun _ ↦ (0 : E)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  let F : Set E := {x : E | ε ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hlimsup_raw :=
    MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hY.tendsto hF_closed
  have hlim0 : P'.map (fun _ : Ω' ↦ (0 : E)) F = 0 := by
    rw [Measure.map_apply measurable_const hF_closed.measurableSet]
    have hemp : (fun _ : Ω' ↦ (0 : E)) ⁻¹' F = ∅ := by ext _; simp [F, not_le.mpr hε]
    simp [hemp]
  have hlimsup : Filter.limsup (fun n ↦ P.map (Y n) F) atTop ≤ 0 := by
    simpa only [ProbabilityMeasure.coe_mk, hlim0] using hlimsup_raw
  have htends_enn : Tendsto (fun n ↦ P.map (Y n) F) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε' hε'
    rw [← Filter.eventually_atTop]
    filter_upwards [eventually_lt_of_limsup_lt (hlimsup.trans_lt hε')] with n hn
    exact hn.le
  have hrew : (fun n ↦ P.real {x | ε ≤ ‖Y n x - 0‖}) = fun n ↦ (P.map (Y n) F).toReal := by
    ext n
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hY.forall_aemeasurable n)
      hF_closed.measurableSet]
    simp [F]
  rw [hrew]
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htends_enn

lemma tendstoInDistribution_id_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {L : Ω' → ℝ}
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h : TendstoInDistribution X atTop L (fun _ ↦ P) P') (hmap : P'.map L = Q) :
    TendstoInDistribution X atTop id (fun _ ↦ P) Q :=
  ⟨h.forall_aemeasurable, aemeasurable_id, by
    have ht := h.tendsto
    convert ht using 2
    ext1; simp [hmap]⟩

lemma map_inner_standard_joint {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z_S Z_T : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp))
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P')
    (w_S w_T : EuclideanSpace ℝ ι) :
    P'.map (fun ω' ↦ ⟪w_S, Z_S ω'⟫ + ⟪w_T, Z_T ω'⟫) =
      gaussianReal 0 (⟨‖w_S‖ ^ 2 + ‖w_T‖ ^ 2, by positivity⟩ : ℝ≥0) := by
  let q : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim w_S.ofLp w_T.ofLp)
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (ι ⊕ ι)) q Matrix.PosSemidef.one
  rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable] at hmap
  have hfun : ((fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ⟪q, x⟫) ∘
      fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp)) =
      fun ω' ↦ ⟪w_S, Z_S ω'⟫ + ⟪w_T, Z_T ω'⟫ := by
    ext ω'; simp [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
  have hq_eq : ⟪q, (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin q⟫ =
      ‖w_S‖ ^ 2 + ‖w_T‖ ^ 2 := by
    simp [q, Fintype.sum_sum_type, Matrix.toEuclideanLin, EuclideanSpace.real_norm_sq_eq]
  have hvar : (⟪q, (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin q⟫).toNNReal =
      (⟨‖w_S‖ ^ 2 + ‖w_T‖ ^ 2, by positivity⟩ : ℝ≥0) := by
    apply NNReal.eq
    rw [hq_eq, Real.coe_toNNReal _ (by positivity)]
    rfl
  rw [hfun, inner_zero_right, hvar] at hmap; exact hmap

private lemma cfcSqrt_eq_cfc_realSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    CFC.sqrt M = cfc Real.sqrt M := by
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc]

lemma tendsto_inv_sqrt_cfcSqrt_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) {ZtZ : ℕ → Matrix ι ι ℝ}
    (hZtZ_psd : ∀ n, (ZtZ n).PosSemidef)
    (hZtZ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop (𝓝 D))
    (π : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • (CFC.sqrt (ZtZ n)).toEuclideanLin π) atTop
      (𝓝 ((CFC.sqrt D).toEuclideanLin π)) := by
  have hcont := (TauCeti.continuousOn_matrix_cfc (n := ι) (𝕜 := ℝ)
    Real.continuous_sqrt D hD.isHermitian).tendsto
  have hwithin : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop
      (𝓝[{A : Matrix ι ι ℝ | A.IsHermitian}] D) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hZtZ
      (Eventually.of_forall fun n ↦ ((hZtZ_psd n).smul (by positivity)).isHermitian)
  have hcfc_tendsto : Tendsto (fun n : ℕ ↦ cfc Real.sqrt ((n : ℝ)⁻¹ • ZtZ n)) atTop
      (𝓝 (cfc Real.sqrt D)) := hcont.comp hwithin
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ CFC.sqrt ((n : ℝ)⁻¹ • ZtZ n)) atTop
      (𝓝 (CFC.sqrt D)) := by
    rw [cfcSqrt_eq_cfc_realSqrt hD.posSemidef]
    refine hcfc_tendsto.congr fun n ↦ ?_
    exact (cfcSqrt_eq_cfc_realSqrt ((hZtZ_psd n).smul (by positivity))).symm
  have hlin_cont : Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin π) := by
    have h : (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin π) =
        fun M ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M) π :=
      funext fun M ↦ by simp
    rw [h]
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) π).continuous).comp
      Matrix.continuous_toEuclideanCLM
  refine ((hlin_cont.tendsto (CFC.sqrt D)).comp hsqrt_tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsmul : CFC.sqrt ((n : ℝ)⁻¹ • ZtZ n) = Real.sqrt (n : ℝ)⁻¹ • CFC.sqrt (ZtZ n) := by
    rw [CFC.sqrt_eq_iff ((n : ℝ)⁻¹ • ZtZ n) (Real.sqrt (n : ℝ)⁻¹ • CFC.sqrt (ZtZ n))
      (smul_nonneg (inv_nonneg.mpr hn_pos.le) (hZtZ_psd n).nonneg)
      (smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _)),
      smul_mul_smul_comm, ← sq, Real.sq_sqrt (inv_nonneg.mpr hn_pos.le),
      CFC.sqrt_mul_sqrt_self _ (hZtZ_psd n).nonneg]
  rw [Function.comp_apply, hsmul, Real.sqrt_inv]
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

lemma cfcSqrt_toEuclideanLin_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    (CFC.sqrt M).toEuclideanLin x ≠ 0 := by
  intro h0; apply hx
  have hinv := inv_cfcSqrt_mul_cfcSqrt_self hM
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ ((CFC.sqrt M)⁻¹.toEuclideanLin v) i) h0
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hinv] using hi

lemma inv_cfcSqrt_toEuclideanLin_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    ((CFC.sqrt M)⁻¹).toEuclideanLin x ≠ 0 := by
  intro h0; apply hx
  have hmul := cfcSqrt_mul_inv_cfcSqrt_self hM
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ ((CFC.sqrt M).toEuclideanLin v) i) h0
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul] using hi

end AsymptoticConvergenceHelpers

end Papers.arxiv_2603_21004

end
