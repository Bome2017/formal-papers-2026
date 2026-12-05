module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_31544.AffineFlow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Similarity-Constrained Flows and Geometric-Template Pushforward Preservation

This module formalizes the similarity-group ODE representation theorem, the geometric-template
source pushforward preservation theorem, and the concrete two-dimensional unit-square geometric
witness of Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework for Neural Representational
Dissimilarity* (`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.similarityLin`, `Papers.arxiv_2609_31544.similarityDrift`,
  `Papers.arxiv_2609_31544.similarityVel_eq_affineVel`: rewrite of similarity-group velocity
  $a_t + \Omega_t(x - o_t) + \lambda_t(x - o_t)$ into affine form $A_t x + r_t$.
- `Papers.arxiv_2609_31544.similarityScale`, `Papers.arxiv_2609_31544.similarityRot`,
  `Papers.arxiv_2609_31544.similarityTrans`,
  `Papers.arxiv_2609_31544.similarityRot_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2609_31544.eq_similarity_of_hasDerivWithinAt`,
  `Papers.arxiv_2609_31544.exists_similarity_rep_of_hasDerivWithinAt`: factorization of the
  time-one similarity flow map into $s > 0$, $R \in \mathrm{SO}(d)$, and $u \in \mathbb{R}^d$.
- `Papers.arxiv_2609_31544.map_similarity_geomTemplateSource`,
  `Papers.arxiv_2609_31544.map_similarityFlow_geomTemplateSource`: exact pushforward preservation
  of the geometric-template source law under similarity maps and time-one similarity flows.
- `Papers.arxiv_2609_31544.squareBoundary`, `Papers.arxiv_2609_31544.unitSquareParamMeasure`,
  `Papers.arxiv_2609_31544.skewMat2`, `Papers.arxiv_2609_31544.rotMat2`,
  `Papers.arxiv_2609_31544.exists_squareTemplate_similarityWitness`: concrete 2D noisy square
  witness with side-length-one source template, scale factor $2$, and $\pi / 4$ rotation.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A:
    `\label{prop:app-fm-geometric}`.
  - Appendix C:
    `\label{eq:geom-source}`, `\label{eq:similarity}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Similarity Velocity Bridge and Orientation-Preserving Similarity Representation -/

section SimilarityFlowRepresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Time-dependent matrix generator $A_t = \Omega_t + \lambda_t I$ of a similarity velocity. -/
def similarityLin (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  Ω t + lam t • (1 : Matrix ι ι ℝ)

omit [Fintype ι] in
lemma similarityLin_def (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) :
    similarityLin Ω lam = fun t ↦ Ω t + lam t • (1 : Matrix ι ι ℝ) := by rfl

omit [Fintype ι] in
@[simp, grind =]
theorem similarityLin_apply (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    similarityLin Ω lam t = Ω t + lam t • (1 : Matrix ι ι ℝ) := by rfl

omit [Fintype ι] in
/-- Continuity on $[0, 1]$ of the linear coefficient `similarityLin Ω lam`. -/
theorem continuousOn_similarityLin {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1)) :
    ContinuousOn (similarityLin Ω lam) (Icc 0 1) := hΩ.add (hlam.smul continuousOn_const)

/-- Time-dependent affine drift $r_t = a_t - (\Omega_t + \lambda_t I) o_t$. -/
def similarityDrift (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ)
    (t : ℝ) : EuclideanSpace ℝ ι :=
  a t - (similarityLin Ω lam t).toEuclideanLin (o t)

lemma similarityDrift_def (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) :
    similarityDrift a o Ω lam = fun t ↦ a t - (similarityLin Ω lam t).toEuclideanLin (o t) := by
  rfl

@[simp, grind =]
theorem similarityDrift_apply (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ)
    (lam : ℝ → ℝ) (t : ℝ) :
    similarityDrift a o Ω lam t = a t - (similarityLin Ω lam t).toEuclideanLin (o t) := by rfl

/-- Rewriting `similarityVel` in state-affine form
`affineVel (similarityLin Ω lam) (similarityDrift a o Ω lam)`. -/
theorem similarityVel_eq_affineVel (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ)
    (lam : ℝ → ℝ) :
    similarityVel a o Ω lam = affineVel (similarityLin Ω lam) (similarityDrift a o Ω lam) := by
  funext t x
  simp only [similarityVel_apply, affineVel_apply, similarityLin_apply, similarityDrift_apply,
    Matrix.toEuclideanLin, map_add, map_sub, map_smul, Matrix.toLpLin_one, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_sub]
  abel

/-- Continuity on $[0, 1]$ of the affine drift `similarityDrift a o Ω lam`. -/
theorem continuousOn_similarityDrift {a o : ℝ → EuclideanSpace ℝ ι} {Ω : ℝ → Matrix ι ι ℝ}
    {lam : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (ho : ContinuousOn o (Icc 0 1))
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1)) :
    ContinuousOn (similarityDrift a o Ω lam) (Icc 0 1) := by
  have hclm : ContinuousOn
      (fun t ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (similarityLin Ω lam t)) (Icc 0 1) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn (continuousOn_similarityLin hΩ hlam)
  exact ha.sub (by simpa only [Matrix.toEuclideanCLM_apply] using hclm.clm_apply ho)

/-- Isotropic scaling factor $s_t = \exp\!\bigl(\int_0^t \lambda_\tau\,d\tau\bigr)$. -/
def similarityScale (lam : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ τ in (0 : ℝ)..t, lam τ)

lemma similarityScale_def (lam : ℝ → ℝ) :
    similarityScale lam = fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, lam τ) := by rfl

theorem similarityScale_apply (lam : ℝ → ℝ) (t : ℝ) :
    similarityScale lam t = Real.exp (∫ τ in (0 : ℝ)..t, lam τ) := by rfl

/-- Initial condition $s_0 = 1$ for `similarityScale`. -/
@[simp] theorem similarityScale_zero (lam : ℝ → ℝ) : similarityScale lam 0 = 1 := by
  simp [similarityScale_apply]

/-- Strict positivity $s_t > 0$ of `similarityScale`. -/
theorem similarityScale_pos (lam : ℝ → ℝ) (t : ℝ) : 0 < similarityScale lam t := Real.exp_pos _

/-- Normalized matrix factor $R_t = s_t^{-1} \Phi_t$ associated to the similarity generator. -/
def similarityRot (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (similarityScale lam t)⁻¹ • affinePropagator (similarityLin Ω lam) t

lemma similarityRot_def (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) :
    similarityRot Ω lam =
      fun t ↦ (similarityScale lam t)⁻¹ • affinePropagator (similarityLin Ω lam) t := by rfl

theorem similarityRot_apply (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    similarityRot Ω lam t =
      (similarityScale lam t)⁻¹ • affinePropagator (similarityLin Ω lam) t := by rfl

/-- Initial condition $R_0 = I$ for `similarityRot`. -/
@[simp] theorem similarityRot_zero (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) :
    similarityRot Ω lam 0 = 1 := by simp [similarityRot_apply]

/-- Endpoint translation vector $u_t = \eta_t$ associated to the similarity velocity. -/
def similarityTrans (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ)
    (t : ℝ) : EuclideanSpace ℝ ι :=
  affineShift (similarityLin Ω lam) (similarityDrift a o Ω lam) t

lemma similarityTrans_def (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) :
    similarityTrans a o Ω lam =
      affineShift (similarityLin Ω lam) (similarityDrift a o Ω lam) := by rfl

theorem similarityTrans_apply (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ)
    (lam : ℝ → ℝ) (t : ℝ) :
    similarityTrans a o Ω lam t =
      affineShift (similarityLin Ω lam) (similarityDrift a o Ω lam) t := by rfl

/-- Initial condition $u_0 = 0$ for `similarityTrans`. -/
@[simp] theorem similarityTrans_zero (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ)
    (lam : ℝ → ℝ) : similarityTrans a o Ω lam 0 = 0 := by simp [similarityTrans_apply]

/-- Derivative within $[0, 1]$ of the scale factor $\dot s_t = \lambda_t s_t$. -/
theorem hasDerivWithinAt_similarityScale {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (similarityScale lam) (lam t * similarityScale lam t) (Icc 0 1) t := by
  let lamc : ℝ → ℝ := fun s ↦ lam (Set.projIcc (0 : ℝ) 1 zero_le_one s)
  have hcont : Continuous lamc := hlam.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2
  have heq : ∀ u ∈ Icc (0 : ℝ) 1,
      similarityScale lam u = Real.exp (∫ τ in (0 : ℝ)..u, lamc τ) := fun u hu ↦ by
    rw [similarityScale_apply]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hu.1] at hτ
    simp [lamc, Set.projIcc_of_mem zero_le_one ⟨hτ.1, hτ.2.trans hu.2⟩]
  have hint : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, lamc τ) (lamc t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).hasDerivAt
  refine (hint.exp.hasDerivWithinAt.congr_deriv ?_).congr heq (heq t ht)
  rw [show lamc t = lam t by simp [lamc, Set.projIcc_of_mem zero_le_one ht], ← heq t ht, mul_comm]

/-- Continuity on $[0, 1]$ of `similarityScale lam`. -/
theorem continuousOn_similarityScale {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc 0 1)) :
    ContinuousOn (similarityScale lam) (Icc 0 1) := fun _ ht ↦
  (hasDerivWithinAt_similarityScale hlam ht).continuousWithinAt

/-- Continuity on $[0, 1]$ of `similarityRot Ω lam`. -/
theorem continuousOn_similarityRot {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1)) :
    ContinuousOn (similarityRot Ω lam) (Icc 0 1) :=
  ((continuousOn_similarityScale hlam).inv₀ fun t _ ↦ (similarityScale_pos lam t).ne').smul
    (continuous_affinePropagator (continuousOn_similarityLin hΩ hlam)).continuousOn

/-- Entrywise derivative within $[0, 1]$ of $R_t = s_t^{-1}\Phi_t$: $\dot R_t = \Omega_t R_t$. -/
theorem hasDerivWithinAt_similarityRot {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivWithinAt (fun s ↦ similarityRot Ω lam s i j) ((Ω t * similarityRot Ω lam t) i j)
      (Icc 0 1) t := by
  have hs_ne : similarityScale lam t ≠ 0 := (similarityScale_pos lam t).ne'
  have hinv : HasDerivWithinAt (fun s ↦ (similarityScale lam s)⁻¹)
      (-(lam t * (similarityScale lam t)⁻¹)) (Icc 0 1) t :=
    ((hasDerivWithinAt_similarityScale hlam ht).inv hs_ne).congr_deriv (by field_simp [hs_ne])
  refine (hinv.mul (hasDerivWithinAt_affinePropagator (continuousOn_similarityLin hΩ hlam)
    ht i j)).congr_deriv ?_
  simp only [similarityRot_apply, similarityLin_apply, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivWithinAt_similarityRot_transpose_mul {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivWithinAt (fun s ↦ ((similarityRot Ω lam s)ᵀ * similarityRot Ω lam s) i j)
      0 (Icc 0 1) t := by
  have hsum : (fun s ↦ ((similarityRot Ω lam s)ᵀ * similarityRot Ω lam s) i j) =
      fun s ↦ ∑ k : ι, similarityRot Ω lam s k i * similarityRot Ω lam s k j :=
    funext fun s ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum]
  refine (HasDerivWithinAt.fun_sum fun k _ ↦
    (hasDerivWithinAt_similarityRot hΩ hlam ht k i).mul
      (hasDerivWithinAt_similarityRot hΩ hlam ht k j)).congr_deriv ?_
  set R := similarityRot Ω lam t
  have hOmega : ∀ k l : ι, Ω t l k = -Ω t k l := fun k l ↦ by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun (hskew t ht) k) l
  simp only [Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l ↦ (Ω t k l * R l i) * R k j), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [hOmega k l]; ring

/-- Orthogonality relation $R_t^\top R_t = I$ along $[0, 1]$ for skew-symmetric $\Omega_t$. -/
theorem similarityRot_transpose_mul_self {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (similarityRot Ω lam t)ᵀ * similarityRot Ω lam t = 1 := by
  ext i j
  have hbound : ‖((similarityRot Ω lam t)ᵀ * similarityRot Ω lam t) i j -
      ((similarityRot Ω lam 0)ᵀ * similarityRot Ω lam 0) i j‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ hasDerivWithinAt_similarityRot_transpose_mul hΩ hlam hskew hs i j)
      (fun _ _ ↦ by simp) (left_mem_Icc.mpr zero_le_one) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  simpa [similarityRot_zero] using hbound

/-- Scaled propagator orthogonality identity $s_t^{-2} \Phi_t^\top \Phi_t = I$ on $[0, 1]$. -/
theorem similarityScale_inv_sq_smul_propagator_transpose_mul_self {Ω : ℝ → Matrix ι ι ℝ}
    {lam : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (similarityScale lam t) ^ (-2 : ℤ) •
      ((affinePropagator (similarityLin Ω lam) t)ᵀ * affinePropagator (similarityLin Ω lam) t) =
      1 := by
  have hR := similarityRot_transpose_mul_self hΩ hlam hskew ht
  rw [similarityRot_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show ((similarityScale lam t)⁻¹ * (similarityScale lam t)⁻¹) =
      (similarityScale lam t) ^ (-2 : ℤ) by rw [zpow_neg, zpow_two, mul_inv]] at hR
  exact hR

/-- Propagator norm-squared identity $\Phi_t^\top \Phi_t = s_t^2 I$ on $[0, 1]$. -/
theorem affinePropagator_similarityLin_transpose_mul_self {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (affinePropagator (similarityLin Ω lam) t)ᵀ * affinePropagator (similarityLin Ω lam) t =
      (similarityScale lam t ^ 2) • (1 : Matrix ι ι ℝ) := by
  have h := congr_arg ((similarityScale lam t ^ 2) • ·)
    (similarityScale_inv_sq_smul_propagator_transpose_mul_self hΩ hlam hskew ht)
  simpa [smul_smul, zpow_neg, zpow_two,
    mul_inv_cancel₀ (pow_ne_zero 2 (similarityScale_pos lam t).ne')] using h

/-- Membership $R_t \in \mathrm{O}(d)$ along $[0, 1]$ for skew-symmetric $\Omega_t$. -/
theorem similarityRot_mem_orthogonalGroup {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) :
    similarityRot Ω lam t ∈ Matrix.orthogonalGroup ι ℝ :=
  (Matrix.mem_orthogonalGroup_iff' ι ℝ).mpr (similarityRot_transpose_mul_self hΩ hlam hskew ht)

/-- Unit determinant $\det R_t = 1$ along $[0, 1]$ via continuity and the Intermediate Value
Theorem from $R_0 = I$ and $R_t^\top R_t = I$. -/
theorem det_similarityRot_eq_one {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (similarityRot Ω lam t).det = 1 := by
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, (similarityRot Ω lam s).det ^ 2 = 1 := fun s hs ↦ by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq] using
      congr_arg Matrix.det (similarityRot_transpose_mul_self hΩ hlam hskew hs)
  rcases sq_eq_one_iff.mp (hsq t ht) with hpos | hneg
  · exact hpos
  · exfalso
    have hcont : ContinuousOn (fun s ↦ (similarityRot Ω lam s).det) (uIcc 0 t) :=
      (continuous_id.matrix_det.comp_continuousOn (continuousOn_similarityRot hΩ hlam)).mono
        (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht)
    have hmem : (0 : ℝ) ∈ uIcc ((similarityRot Ω lam 0).det) ((similarityRot Ω lam t).det) := by
      rw [similarityRot_zero, Matrix.det_one, hneg]
      exact mem_uIcc.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
    rcases intermediate_value_uIcc hcont hmem with ⟨s, hs_u, hs_det⟩
    dsimp only at hs_det
    have hsq_s := hsq s (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht hs_u)
    rw [hs_det] at hsq_s; norm_num at hsq_s

/-- Membership $R_t \in \mathrm{SO}(d)$ along $[0, 1]$ for continuous skew-symmetric $\Omega_t$ and
continuous $\lambda_t$. -/
theorem similarityRot_mem_specialOrthogonalGroup {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {t : ℝ} (ht : t ∈ Icc 0 1) :
    similarityRot Ω lam t ∈ Matrix.specialOrthogonalGroup ι ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨similarityRot_mem_orthogonalGroup hΩ hlam hskew ht,
      det_similarityRot_eq_one hΩ hlam hskew ht⟩

/-- Algebraic factorization $T_t(z) = s_t R_t z + u_t$ of the affine flow map generated by a
similarity velocity. -/
theorem similarityFlowMap_eq (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ ι) :
    affineFlowMap (similarityLin Ω lam) (similarityDrift a o Ω lam) t z =
      similarityScale lam t • (similarityRot Ω lam t).toEuclideanLin z +
        similarityTrans a o Ω lam t := by
  rw [affineFlowMap_apply, similarityTrans_apply]; congr 1; symm
  rw [similarityRot_apply, map_smul, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ (similarityScale_pos lam t).ne', one_smul]

/-- Trajectory representation along $[0, 1]$ for any solution of the similarity ODE
$\dot X_t = a_t + \Omega_t (X_t - o_t) + \lambda_t (X_t - o_t)$. -/
theorem eq_similarity_of_hasDerivWithinAt {a o : ℝ → EuclideanSpace ℝ ι} {Ω : ℝ → Matrix ι ι ℝ}
    {lam : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (ho : ContinuousOn o (Icc 0 1))
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    {X : ℝ → EuclideanSpace ℝ ι}
    (hX : ∀ t ∈ Icc 0 1, HasDerivWithinAt X (similarityVel a o Ω lam t (X t)) (Icc 0 1) t) :
    ∀ t ∈ Icc 0 1,
      X t = similarityScale lam t • (similarityRot Ω lam t).toEuclideanLin (X 0) +
        similarityTrans a o Ω lam t := fun t ht ↦ by
  have heq := eq_affineFlowMap_of_hasDerivWithinAt (continuousOn_similarityLin hΩ hlam)
    (continuousOn_similarityDrift ha ho hΩ hlam)
    (fun s hs ↦ by simpa only [similarityVel_eq_affineVel] using hX s hs) t ht
  rw [heq, similarityFlowMap_eq]

/-- Time-one orientation-preserving similarity representation for trajectories of a continuous
similarity velocity field with skew-symmetric $\Omega_t^\top = -\Omega_t$. -/
theorem similarityFlow_timeOne_eq {a o : ℝ → EuclideanSpace ℝ ι} {Ω : ℝ → Matrix ι ι ℝ}
    {lam : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (ho : ContinuousOn o (Icc 0 1))
    (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) {X : ℝ → EuclideanSpace ℝ ι}
    (hX : ∀ t ∈ Icc 0 1, HasDerivWithinAt X (similarityVel a o Ω lam t (X t)) (Icc 0 1) t) :
    0 < similarityScale lam 1 ∧
      similarityRot Ω lam 1 ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
      X 1 = similarityScale lam 1 • (similarityRot Ω lam 1).toEuclideanLin (X 0) +
        similarityTrans a o Ω lam 1 :=
  ⟨similarityScale_pos lam 1,
    similarityRot_mem_specialOrthogonalGroup hΩ hlam hskew (right_mem_Icc.mpr zero_le_one),
    eq_similarity_of_hasDerivWithinAt ha ho hΩ hlam hX 1 (right_mem_Icc.mpr zero_le_one)⟩

/-- Time-one similarity representation for any flow map $T : \mathbb{R}^d \to \mathbb{R}^d$
integrating the continuous similarity ODE with $\Omega_t^\top = -\Omega_t$: there exist $s > 0$,
$R \in \mathrm{SO}(d)$, and $u \in \mathbb{R}^d$ with $T(z) = s R z + u$ for all $z$. -/
theorem exists_similarity_rep_of_hasDerivWithinAt {a o : ℝ → EuclideanSpace ℝ ι}
    {Ω : ℝ → Matrix ι ι ℝ} {lam : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (ho : ContinuousOn o (Icc 0 1)) (hΩ : ContinuousOn Ω (Icc 0 1))
    (hlam : ContinuousOn lam (Icc 0 1)) (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t)
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : ∀ z : EuclideanSpace ℝ ι, ∃ X : ℝ → EuclideanSpace ℝ ι, X 0 = z ∧ X 1 = T z ∧
      ∀ t ∈ Icc 0 1, HasDerivWithinAt X (similarityVel a o Ω lam t (X t)) (Icc 0 1) t) :
    ∃ s : ℝ, 0 < s ∧ ∃ R ∈ Matrix.specialOrthogonalGroup ι ℝ, ∃ u : EuclideanSpace ℝ ι,
      ∀ z : EuclideanSpace ℝ ι, T z = s • R.toEuclideanLin z + u := by
  refine ⟨similarityScale lam 1, similarityScale_pos lam 1, similarityRot Ω lam 1,
    similarityRot_mem_specialOrthogonalGroup hΩ hlam hskew (right_mem_Icc.mpr zero_le_one),
    similarityTrans a o Ω lam 1, fun z ↦ ?_⟩
  rcases hT z with ⟨X, hX0, hX1, hX⟩
  have h1 := eq_similarity_of_hasDerivWithinAt ha ho hΩ hlam hX 1 (right_mem_Icc.mpr zero_le_one)
  rwa [hX0, hX1] at h1

end SimilarityFlowRepresentation

/-! ### 2. Geometric-Template Source Pushforward Preservation -/

section GeometricTemplatePushforward

variable {U ι : Type*} [MeasurableSpace U] [Fintype ι] [DecidableEq ι]

/-- Under a measurable template `f` and probability measure `μU`, `geomTemplateSource μU f σ` is
a probability measure. -/
theorem isProbabilityMeasure_geomTemplateSource {μU : Measure U} [IsProbabilityMeasure μU]
    {f : U → EuclideanSpace ℝ ι} (hf : Measurable f) (σ : ℝ) :
    IsProbabilityMeasure (geomTemplateSource μU f σ) := by
  rw [geomTemplateSource_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((hf.comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance

/-- Pushforward of `geomTemplateSource μU f σ` under any orthogonal similarity map
$z \mapsto s R z + u$ with $R \in \mathrm{O}(d)$ preserves the template structure with
transformed template $w \mapsto s R f(w) + u$ and scaled noise parameter $s \sigma$. -/
theorem map_orthogonal_geomTemplateSource (μU : Measure U) {f : U → EuclideanSpace ℝ ι}
    (hf : Measurable f) (σ s : ℝ) {R : Matrix ι ι ℝ} (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    (geomTemplateSource μU f σ).map (fun z ↦ s • R.toEuclideanLin z + u) =
      geomTemplateSource μU (fun w ↦ s • R.toEuclideanLin (f w) + u) (s * σ) := by
  set ν : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix ι ι ℝ))
  have hm1 : Measurable (fun z : U × EuclideanSpace ℝ ι ↦ f z.1 + z.2) :=
    (hf.comp measurable_fst).add measurable_snd
  have hmT : Measurable (fun z : EuclideanSpace ℝ ι ↦ s • R.toEuclideanLin z + u) := by
    change Measurable (fun z ↦ s • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) R z + u); fun_prop
  have hmS : Measurable (fun z₂ : EuclideanSpace ℝ ι ↦ s • R.toEuclideanLin z₂) := by
    change Measurable (fun z₂ ↦ s • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) R z₂); fun_prop
  have hm2 : Measurable (fun w : U × EuclideanSpace ℝ ι ↦
      (s • R.toEuclideanLin (f w.1) + u) + w.2) :=
    ((hmT.comp hf).comp measurable_fst).add measurable_snd
  have hcomp :
      (fun z : EuclideanSpace ℝ ι ↦ s • R.toEuclideanLin z + u) ∘
        (fun z : U × EuclideanSpace ℝ ι ↦ f z.1 + z.2) =
      (fun w : U × EuclideanSpace ℝ ι ↦ (s • R.toEuclideanLin (f w.1) + u) + w.2) ∘
        Prod.map id (fun z₂ : EuclideanSpace ℝ ι ↦ s • R.toEuclideanLin z₂) := by
    funext z; simp only [Function.comp_apply, Prod.map, id_eq, map_add, smul_add]; abel
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef.smul (sq_nonneg σ)
  have hgauss : ν.map (fun z₂ ↦ s • R.toEuclideanLin z₂) =
      multivariateGaussian 0 (((s * σ) ^ 2) • (1 : Matrix ι ι ℝ)) := by
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS (s • R) 0
    have hfn : (fun z₂ : EuclideanSpace ℝ ι ↦ (s • R).toEuclideanLin z₂ + 0) =
        fun z₂ ↦ s • R.toEuclideanLin z₂ := funext fun z₂ ↦ by simp
    have hcov : (s • R) * ((σ ^ 2) • (1 : Matrix ι ι ℝ)) * (s • R)ᵀ =
        ((s * σ) ^ 2) • (1 : Matrix ι ι ℝ) := by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hR]
      congr 1; ring
    rw [hfn, map_zero, add_zero, hcov] at haff; exact haff
  rw [geomTemplateSource_def, geomTemplateSource_def, Measure.map_map hmT hm1, hcomp,
    ← Measure.map_map hm2 (measurable_id.prodMap hmS),
    ← Measure.map_prod_map μU ν measurable_id hmS, Measure.map_id, hgauss]

/-- Pushforward of `geomTemplateSource μU f σ` along an orientation-preserving similarity map
$z \mapsto s R z + u$ with $R \in \mathrm{SO}(d)$ preserves the geometric template structure. -/
theorem map_similarity_geomTemplateSource (μU : Measure U) {f : U → EuclideanSpace ℝ ι}
    (hf : Measurable f) (σ s : ℝ) {R : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup ι ℝ) (u : EuclideanSpace ℝ ι) :
    (geomTemplateSource μU f σ).map (fun z ↦ s • R.toEuclideanLin z + u) =
      geomTemplateSource μU (fun w ↦ s • R.toEuclideanLin (f w) + u) (s * σ) :=
  map_orthogonal_geomTemplateSource μU hf σ s hR.1 u

/-- Time-one similarity flow pushforward preservation for a geometric-template source law under
continuous $a, o, \Omega, \lambda$ on $[0, 1]$ with $\Omega_t^\top = -\Omega_t$. -/
theorem map_similarityFlow_geomTemplateSource (μU : Measure U) {f : U → EuclideanSpace ℝ ι}
    (hf : Measurable f) (σ : ℝ) (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ)
    (lam : ℝ → ℝ) (hΩ : ContinuousOn Ω (Icc 0 1)) (hlam : ContinuousOn lam (Icc 0 1))
    (hskew : ∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) :
    0 < similarityScale lam 1 ∧
      similarityRot Ω lam 1 ∈ Matrix.specialOrthogonalGroup ι ℝ ∧
      (geomTemplateSource μU f σ).map
          (affineFlowMap (similarityLin Ω lam) (similarityDrift a o Ω lam) 1) =
        geomTemplateSource μU (fun w ↦ similarityScale lam 1 •
          (similarityRot Ω lam 1).toEuclideanLin (f w) + similarityTrans a o Ω lam 1)
          (similarityScale lam 1 * σ) := by
  have hR : similarityRot Ω lam 1 ∈ Matrix.specialOrthogonalGroup ι ℝ :=
    similarityRot_mem_specialOrthogonalGroup hΩ hlam hskew (right_mem_Icc.mpr zero_le_one)
  refine ⟨similarityScale_pos lam 1, hR, ?_⟩
  rw [show affineFlowMap (similarityLin Ω lam) (similarityDrift a o Ω lam) 1 =
      fun z ↦ similarityScale lam 1 • (similarityRot Ω lam 1).toEuclideanLin z +
        similarityTrans a o Ω lam 1 from funext (similarityFlowMap_eq a o Ω lam 1)]
  exact map_similarity_geomTemplateSource μU hf σ (similarityScale lam 1) hR
    (similarityTrans a o Ω lam 1)

end GeometricTemplatePushforward

/-! ### 3. Concrete 2D Unit-Square Geometric Witness -/

section SquareTemplateWitness

/-- Constant-speed parameterization $s_\ell(u)$ of the boundary of a centered square of side
length $\ell$ over $u \in [0, 4]$. -/
def squareBoundary (ℓ u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 <|
    if u < 1 then ![ℓ * (u - 1 / 2), -(ℓ / 2)]
    else if u < 2 then ![ℓ / 2, ℓ * (u - 3 / 2)]
    else if u < 3 then ![ℓ * (5 / 2 - u), ℓ / 2]
    else ![-(ℓ / 2), ℓ * (7 / 2 - u)]

lemma squareBoundary_def (ℓ : ℝ) :
    squareBoundary ℓ = fun u ↦ WithLp.toLp 2 <|
      if u < 1 then ![ℓ * (u - 1 / 2), -(ℓ / 2)]
      else if u < 2 then ![ℓ / 2, ℓ * (u - 3 / 2)]
      else if u < 3 then ![ℓ * (5 / 2 - u), ℓ / 2]
      else ![-(ℓ / 2), ℓ * (7 / 2 - u)] := by rfl

/-- Scaling the side length rescales `squareBoundary` homogeneously. -/
theorem squareBoundary_smul (ℓ u : ℝ) : squareBoundary ℓ u = ℓ • squareBoundary 1 u := by
  ext i
  simp only [squareBoundary, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> fin_cases i <;> simp <;> ring

/-- Measurability of the square-boundary parameterization `squareBoundary ℓ`. -/
theorem measurable_squareBoundary (ℓ : ℝ) : Measurable (squareBoundary ℓ) := by
  have mk : ∀ {a b : ℝ → ℝ}, Measurable a → Measurable b → Measurable (fun u ↦ ![a u, b u]) :=
    fun ha hb ↦ measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> assumption
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp <|
    Measurable.ite measurableSet_Iio (mk (by fun_prop) (by fun_prop)) <|
      Measurable.ite measurableSet_Iio (mk (by fun_prop) (by fun_prop)) <|
        Measurable.ite measurableSet_Iio (mk (by fun_prop) (by fun_prop))
          (mk (by fun_prop) (by fun_prop))

/-- For $u \in [0, 4]$ and $\ell \ge 0$, every point `squareBoundary ℓ u` lies on the boundary of
$[-\ell/2, \ell/2]^2$. -/
theorem squareBoundary_mem_boundary {ℓ u : ℝ} (hℓ : 0 ≤ ℓ) (hu : u ∈ Icc 0 4) :
    max |squareBoundary ℓ u 0| |squareBoundary ℓ u 1| = ℓ / 2 := by
  rcases hu with ⟨hu0, hu4⟩
  have hhalf : |ℓ / 2| = ℓ / 2 := abs_of_nonneg (div_nonneg hℓ zero_le_two)
  have hbd : ∀ a : ℝ, |a| ≤ 1 / 2 → ℓ * |a| ≤ ℓ / 2 :=
    fun a ha ↦ (mul_le_mul_of_nonneg_left ha hℓ).trans_eq (by ring)
  by_cases h1 : u < 1
  · simp only [squareBoundary, h1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg, abs_mul, abs_of_nonneg hℓ, hhalf]
    exact max_eq_right (hbd _ (abs_le.mpr ⟨by linarith, by linarith⟩))
  · by_cases h2 : u < 2
    · simp only [squareBoundary, h1, h2, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_of_nonneg hℓ, hhalf]
      exact max_eq_left (hbd _ (abs_le.mpr ⟨by linarith, by linarith⟩))
    · by_cases h3 : u < 3
      · simp only [squareBoundary, h1, h2, h3, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_of_nonneg hℓ, hhalf]
        exact max_eq_right (hbd _ (abs_le.mpr ⟨by linarith, by linarith⟩))
      · simp only [squareBoundary, h1, h2, h3, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg, abs_mul, abs_of_nonneg hℓ, hhalf]
        exact max_eq_left (hbd _ (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- Uniform probability measure $\mathrm{Unif}[0, 4]$ on the square-perimeter parameter. -/
def unitSquareParamMeasure : Measure ℝ :=
  (4 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 4)

lemma unitSquareParamMeasure_def :
    unitSquareParamMeasure = (4 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 4) := by rfl

instance instIsProbabilityMeasureUnitSquareParamMeasure :
    IsProbabilityMeasure unitSquareParamMeasure := by
  refine ⟨?_⟩
  rw [unitSquareParamMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, show ENNReal.ofReal 4 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Planar skew-symmetric generator matrix $\begin{pmatrix} 0 & -\omega \\ \omega & 0
\end{pmatrix}$. -/
def skewMat2 (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else -ω) else (if j = 0 then ω else 0)

lemma skewMat2_def (ω : ℝ) :
    skewMat2 ω = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -ω) else (if j = 0 then ω else 0) := by
  rfl

@[simp] theorem skewMat2_transpose (ω : ℝ) : (skewMat2 ω)ᵀ = -skewMat2 ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat2]

/-- Planar rotation matrix $R_\theta = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta &
\cos\theta \end{pmatrix}$. -/
def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

lemma rotMat2_def (θ : ℝ) :
    rotMat2 θ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := by
  rfl

/-- Every planar rotation matrix `rotMat2 θ` belongs to
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rotMat2_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMat2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨by simp [rotMat2], by simp [rotMat2], ?_⟩
  simp [rotMat2, Real.cos_sq_add_sin_sq]

private lemma eq_fin2_basis (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_const_similarityTrajectory (ω c t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ (Real.exp (s * c) • rotMat2 (s * ω)).toEuclideanLin x₀)
      ((skewMat2 ω + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        ((Real.exp (t * c) • rotMat2 (t * ω)).toEuclideanLin x₀)) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos (s * ω)) (-ω * Real.sin (t * ω)) t := by
    have h := (Real.hasDerivAt_cos (t * ω)).comp t ((hasDerivAt_id t).mul_const ω)
    exact h.congr_deriv (by ring)
  have hs : HasDerivAt (fun s ↦ Real.sin (s * ω)) (ω * Real.cos (t * ω)) t := by
    have h := (Real.hasDerivAt_sin (t * ω)).comp t ((hasDerivAt_id t).mul_const ω)
    exact h.congr_deriv (by ring)
  have he : HasDerivAt (fun s ↦ Real.exp (s * c)) (c * Real.exp (t * c)) t := by
    have h := (Real.hasDerivAt_exp (t * c)).comp t ((hasDerivAt_id t).mul_const c)
    exact h.congr_deriv (by ring)
  let f0 : ℝ → ℝ := fun s ↦ Real.exp (s * c) * Real.cos (s * ω) * x₀ 0 +
    Real.exp (s * c) * (-Real.sin (s * ω)) * x₀ 1
  let f1 : ℝ → ℝ := fun s ↦ Real.exp (s * c) * Real.sin (s * ω) * x₀ 0 +
    Real.exp (s * c) * Real.cos (s * ω) * x₀ 1
  have hf0 : HasDerivAt f0 (((skewMat2 ω + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
      ((Real.exp (t * c) • rotMat2 (t * ω)).toEuclideanLin x₀)) 0) t := by
    refine (((he.mul hc).mul_const (x₀ 0)).add ((he.mul hs.neg).mul_const (x₀ 1))).congr_deriv ?_
    simp [skewMat2, rotMat2, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two]
    ring
  have hf1 : HasDerivAt f1 (((skewMat2 ω + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
      ((Real.exp (t * c) • rotMat2 (t * ω)).toEuclideanLin x₀)) 1) t := by
    refine (((he.mul hs).mul_const (x₀ 0)).add ((he.mul hc).mul_const (x₀ 1))).congr_deriv ?_
    simp [skewMat2, rotMat2, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two]
    ring
  have hcomb : HasDerivAt (fun s ↦ f0 s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        f1 s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (((skewMat2 ω + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        ((Real.exp (t * c) • rotMat2 (t * ω)).toEuclideanLin x₀)) 0 •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
       ((skewMat2 ω + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        ((Real.exp (t * c) • rotMat2 (t * ω)).toEuclideanLin x₀)) 1 •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
    (hf0.smul_const _).add (hf1.smul_const _)
  have hfun : (fun s ↦ f0 s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      f1 s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun s ↦ (Real.exp (s * c) • rotMat2 (s * ω)).toEuclideanLin x₀ := by
    funext s
    rw [eq_fin2_basis ((Real.exp (s * c) • rotMat2 (s * ω)).toEuclideanLin x₀)]
    simp [f0, f1, rotMat2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hfun] at hcomb
  exact hcomb.congr_deriv (eq_fin2_basis _).symm

private lemma affineShift_zero_drift (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    affineShift A (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t = 0 := by simp [affineShift_def]

/-- Exact closed-form evaluation of `affinePropagator` for constant planar similarity generator
$\Omega_t \equiv \omega J$ and constant expansion rate $\lambda_t \equiv c$. -/
theorem affinePropagator_const_similarity2 (ω c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    affinePropagator (similarityLin (fun _ ↦ skewMat2 ω) (fun _ ↦ c)) t =
      Real.exp (t * c) • rotMat2 (t * ω) := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := similarityLin (fun _ ↦ skewMat2 ω) (fun _ ↦ c)
  have hA : ContinuousOn A (Icc 0 1) := continuousOn_const
  have hr : ContinuousOn (0 : ℝ → EuclideanSpace ℝ (Fin 2)) (Icc 0 1) := continuousOn_const
  ext i j
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
  let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (Real.exp (s * c) • rotMat2 (s * ω)).toEuclideanLin x₀
  have heq : X t = affineFlowMap A 0 t (X 0) := by
    refine eq_affineFlowMap_of_hasDerivWithinAt hA hr (fun s _ ↦ ?_) t ht
    refine ((hasDerivAt_const_similarityTrajectory ω c s x₀).hasDerivWithinAt
      (s := Icc 0 1)).congr_deriv ?_
    simp only [A, X, affineVel_apply, similarityLin_apply, map_add, map_smul,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_add, Pi.zero_apply, add_zero]
  have hX0 : X 0 = x₀ := by
    have hrot0 : rotMat2 0 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [rotMat2]
    simp [X, hrot0]
  rw [hX0, affineFlowMap_apply, affineShift_zero_drift, add_zero] at heq
  simpa [X, x₀, Matrix.toLpLin_apply, Matrix.mulVec_single_one] using
    (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq).symm

/-- Exact evaluation of `similarityRot` for constant planar similarity generator $\Omega_t \equiv
\omega J$ and constant expansion rate $\lambda_t \equiv c$. -/
theorem similarityRot_const_similarity2 (ω c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    similarityRot (fun _ ↦ skewMat2 ω) (fun _ ↦ c) t = rotMat2 (t * ω) := by
  have hsc : similarityScale (fun _ ↦ c) t = Real.exp (t * c) := by
    simp [similarityScale_apply, intervalIntegral.integral_const, smul_eq_mul]
  rw [similarityRot_apply, hsc, affinePropagator_const_similarity2 ω c ht, smul_smul,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- Concrete 2D unit-square witness for the geometry-preserving template framework: from the
unit-square source template `geomTemplateSource unitSquareParamMeasure (squareBoundary 1) 0.1`,
the constant planar similarity generator $(\Omega, \lambda) = (\text{skewMat2}(\pi / 4), \log 2)$
with zero translation yields scale factor $s = 2$, nontrivial special orthogonal rotation
$R = R_{\pi/4} \in \mathrm{SO}(2)$ ($R \neq I$), zero shift $u = 0$, and transports the noisy unit
square into the target noisy side-length-two rotated square template with noise scale $0.2$. -/
theorem exists_squareTemplate_similarityWitness :
    ∃ (μU : Measure ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
      (a o : ℝ → EuclideanSpace ℝ (Fin 2)) (Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ → ℝ),
      IsProbabilityMeasure μU ∧ Measurable f ∧ 0 < σ ∧
      ContinuousOn a (Icc 0 1) ∧ ContinuousOn o (Icc 0 1) ∧
      ContinuousOn Ω (Icc 0 1) ∧ ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, (Ω t)ᵀ = -Ω t) ∧ Ω 0 ≠ 0 ∧
      similarityScale lam 1 = 2 ∧
      similarityRot Ω lam 1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      similarityRot Ω lam 1 ≠ 1 ∧ similarityTrans a o Ω lam 1 = 0 ∧
      IsProbabilityMeasure (geomTemplateSource μU f σ) ∧
      (geomTemplateSource μU f σ).map
          (affineFlowMap (similarityLin Ω lam) (similarityDrift a o Ω lam) 1) =
        geomTemplateSource μU
          (fun w ↦ (rotMat2 (Real.pi / 4)).toEuclideanLin (squareBoundary 2 w)) 0.2 := by
  have hsc : similarityScale (fun _ ↦ Real.log 2) 1 = 2 := by
    simp [similarityScale_apply, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hrot : similarityRot (fun _ ↦ skewMat2 (Real.pi / 4)) (fun _ ↦ Real.log 2) 1 =
      rotMat2 (Real.pi / 4) := by
    rw [similarityRot_const_similarity2 _ _ (right_mem_Icc.mpr zero_le_one), one_mul]
  have htr : similarityTrans (0 : ℝ → EuclideanSpace ℝ (Fin 2)) 0
      (fun _ ↦ skewMat2 (Real.pi / 4)) (fun _ ↦ Real.log 2) 1 = 0 := by
    simp only [similarityTrans_apply, similarityDrift_def, Pi.zero_apply, map_zero, sub_zero]
    exact affineShift_zero_drift _ 1
  refine ⟨unitSquareParamMeasure, squareBoundary 1, (0.1 : ℝ), 0, 0,
    (fun _ ↦ skewMat2 (Real.pi / 4)), (fun _ ↦ Real.log 2),
    instIsProbabilityMeasureUnitSquareParamMeasure, measurable_squareBoundary 1,
    by norm_num, continuousOn_const, continuousOn_const, continuousOn_const,
    continuousOn_const, fun _ _ ↦ skewMat2_transpose _, ?_, hsc,
    hrot ▸ rotMat2_mem_specialOrthogonalGroup _, ?_, htr,
    isProbabilityMeasure_geomTemplateSource (measurable_squareBoundary 1) (0.1 : ℝ), ?_⟩
  · intro h0
    have h10 := congr_fun (congr_fun h0 1) 0
    simp [skewMat2] at h10
  · rw [hrot]
    intro h1
    have h10 := congr_fun (congr_fun h1 1) 0
    simp [rotMat2] at h10
  · have hflow := (map_similarityFlow_geomTemplateSource unitSquareParamMeasure
      (measurable_squareBoundary 1) (0.1 : ℝ) 0 0 (fun _ ↦ skewMat2 (Real.pi / 4))
      (fun _ ↦ Real.log 2) continuousOn_const continuousOn_const
      fun _ _ ↦ skewMat2_transpose _).2.2
    rw [hsc, hrot, htr] at hflow
    refine hflow.trans ?_
    have hfun : (fun w ↦
        (2 : ℝ) • (rotMat2 (Real.pi / 4)).toEuclideanLin (squareBoundary 1 w) + 0) =
        fun w ↦ (rotMat2 (Real.pi / 4)).toEuclideanLin (squareBoundary 2 w) :=
      funext fun w ↦ by rw [add_zero, ← map_smul, ← squareBoundary_smul 2 w]
    have hsig : (2 : ℝ) * 0.1 = 0.2 := by norm_num
    rw [hfun, hsig]

end SquareTemplateWitness

end Papers.arxiv_2609_31544
