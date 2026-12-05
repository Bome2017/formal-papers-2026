module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04246.UOTAlgorithm

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosDef

/-!
# Entropic Unbalanced Optimal Transport for Gaussians and Numerical Reference Pairs

Formalization of static entropic unbalanced optimal transport (EUOT) for multivariate Gaussian
reference measures in `arXiv:2605.04246` under standard Lean axioms: joint Gaussian plans,
Gaussian plan optimality, finite-dimensional reduction, the dimension-term erratum and `d = 1`
counterexample, global EUOT minimizer existence, and 1D numerical reference pairs.

## Main declarations

* `Papers.arxiv_2605_04246.jointGaussianPlan`, `Papers.arxiv_2605_04246.euotMeanCost`,
  `Papers.arxiv_2605_04246.prod_unbalancedGaussian_eq_jointGaussianPlan`,
  `Papers.arxiv_2605_04246.ref_prod_eq_jointGaussianPlan`, `Papers.arxiv_2605_04246.euotPsi`,
  `Papers.arxiv_2605_04246.momentMatchedJointGaussianPlan`,
  `Papers.arxiv_2605_04246.euotCovCost`, `Papers.arxiv_2605_04246.euotPsiPaper`,
  `Papers.arxiv_2605_04246.euotObjective_momentMatchedJointGaussianPlan_le`,
  `Papers.arxiv_2605_04246.euotPsiPaper_eq_euotPsi_add`,
  `Papers.arxiv_2605_04246.toReal_euotObjective_jointGaussian`,
  `Papers.arxiv_2605_04246.euotPsiPaper_discrepancy_counterexample`,
  `Papers.arxiv_2605_04246.exists_euot_minimizer`, `Papers.arxiv_2605_04246.uotCase1Ref`,
  `Papers.arxiv_2605_04246.uotCase2Ref`,
  `Papers.arxiv_2605_04246.uotCase1Ref_algorithm_nonvacuity`.

## Source correspondence

* `\label{subsec:entropic-uot}`,
  `\label{eq:finite-dim-euot}` (`sections/3-Glob_Sol_UOT.tex`, `arXiv:2605.04246`):
  `jointGaussianPlan`, `prod_unbalancedGaussian_eq_jointGaussianPlan`,
  `ref_prod_eq_jointGaussianPlan`, `momentMatchedJointGaussianPlan`, `euotMeanCost`,
  `euotCovCost`, `euotObjective_momentMatchedJointGaussianPlan_le`, `euotPsiPaper`, `euotPsi`,
  `euotPsiPaper_eq_euotPsi_add`, `toReal_euotObjective_jointGaussian`,
  `euotPsiPaper_discrepancy_counterexample`, `exists_euot_minimizer`.
* `\label{subsec:simulation-uot}` (`sections/6-Numerics.tex`, `arXiv:2605.04246`): `uotCase1Ref`,
  `uotCase2Ref`, `uotCase1Ref_algorithm_nonvacuity`.

## Formalization Notes

In `\eqref{eq:finite-dim-euot}` (`sections/3-Glob_Sol_UOT.tex`, lines 335–336), the displayed
functional `\bar{\psi}(c) = c(\sigma + 2\gamma)(\log c - 1 - d/2) + \dots` has dimension term
`-c(\sigma + 2\gamma)d/2`, whereas expanding `\sigma \mathrm{KL}(\pi^{\mathrm{G}} \Vert
\alpha \otimes \beta) + \gamma \mathrm{KL}(\pi_1^{\mathrm{G}} \Vert \alpha) +
\gamma \mathrm{KL}(\pi_2^{\mathrm{G}} \Vert \beta)` gives `-c(\sigma + \gamma)d`. Both
`euotPsiPaper` and `euotPsi`, `euotPsiPaper_eq_euotPsi_add`, and a `d = 1` counterexample
(`euotPsiPaper_discrepancy_counterexample`) are formalized.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Ring

namespace Papers.arxiv_2605_04246

section EntropicUOTAndNumerics
variable {d : ℕ}

private lemma inner_inv_sub_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) : ⟪x - y, A.toEuclideanLin (x - y)⟫ =
      ⟪y - x, A.toEuclideanLin (y - x)⟫ := by
  rw [show x - y = -(y - x) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

private lemma klDiv_map_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃L[ℝ] F) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have hm := e.continuous.measurable; have hs := e.symm.continuous.measurable
  have h2 := InformationTheory.klDiv_map_le (μ := μ.map e) (ν := ν.map e) hs
  rw [Measure.map_map hs hm, Measure.map_map hs hm, show (⇑e.symm ∘ ⇑e) = id from
    funext e.symm_apply_apply, Measure.map_id, Measure.map_id] at h2
  exact le_antisymm (InformationTheory.klDiv_map_le (μ := μ) (ν := ν) hm) h2

private lemma totalMass_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) (μ : Measure X) : totalMass (μ.map f) = totalMass μ := by
  rw [totalMass_def, totalMass_def, Measure.real_def, Measure.real_def,
    Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]

private lemma normalizeMeasure_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) :
    normalizeMeasure (μ.map f) = (normalizeMeasure μ).map f := by
  rw [normalizeMeasure_def, normalizeMeasure_def, Measure.map_apply hf MeasurableSet.univ,
    Set.preimage_univ, Measure.map_smul _ hf.aemeasurable]

/-- Joint unbalanced Gaussian transport plan `c • N((m₁, m₂), [[S₁, S₃], [S₃ᵀ, S₂]])`. -/
noncomputable def jointGaussianPlan (c : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (unbalancedGaussian c (WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp))
    (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂)).map EuclideanSpace.sumEquivProd

/-- Definitional unfolding of `jointGaussianPlan`. -/
theorem jointGaussianPlan_def (c : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) : jointGaussianPlan c m₁ m₂ S₁ S₂ S₃ =
      (unbalancedGaussian c (WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp))
        (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂)).map EuclideanSpace.sumEquivProd := by rfl

@[simp] theorem jointGaussianPlan_zero (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) : jointGaussianPlan 0 m₁ m₂ S₁ S₂ S₃ = 0 := by
  rw [jointGaussianPlan_def, unbalancedGaussian_zero, Measure.map_zero]

/-- Every `jointGaussianPlan` is a finite measure. -/
instance instIsFiniteMeasureJointGaussianPlan (c : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) :
    IsFiniteMeasure (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃) := by
  rw [jointGaussianPlan_def]; infer_instance

/-- Every `jointGaussianPlan` has finite second moment. -/
@[simp] theorem hasFiniteSecondMoment_jointGaussianPlan (c : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteSecondMoment (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃) := by
  rw [jointGaussianPlan_def]; simpa only [add_zero, ContinuousLinearEquiv.coe_coe] using
    (hasFiniteSecondMoment_unbalancedGaussian c (WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp))
      (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂)).map_affine
      EuclideanSpace.sumEquivProd.toContinuousLinearMap 0

/-- Total mass of `jointGaussianPlan` for `0 ≤ c`. -/
@[simp] theorem totalMass_jointGaussianPlan {c : ℝ} (hc : 0 ≤ c)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) :
    totalMass (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃) = c := by
  rw [jointGaussianPlan_def, totalMass_map_eq EuclideanSpace.sumEquivProd.continuous.measurable,
    totalMass_unbalancedGaussian hc]

/-- First marginal of `jointGaussianPlan` when `fromBlocks S₁ S₃ S₃ᵀ S₂` is PSD. -/
theorem fst_jointGaussianPlan (c : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ} (hS : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosSemidef) :
    (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃).fst = unbalancedGaussian c m₁ S₁ := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  have hm := measurable_fst.comp e.continuous.measurable
  rw [Measure.fst, jointGaussianPlan_def, Measure.map_map measurable_fst e.continuous.measurable,
    unbalancedGaussian_def, unbalancedGaussian_def, Measure.map_smul _ hm.aemeasurable]; congr 1
  change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inl k)) = _
  rw [TauCeti.Probability.map_comp_multivariateGaussian _ hS Sum.inl]; congr 1

/-- Second marginal of `jointGaussianPlan` when `fromBlocks S₁ S₃ S₃ᵀ S₂` is PSD. -/
theorem snd_jointGaussianPlan (c : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ} (hS : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosSemidef) :
    (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃).snd = unbalancedGaussian c m₂ S₂ := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  have hm := measurable_snd.comp e.continuous.measurable
  rw [Measure.snd, jointGaussianPlan_def, Measure.map_map measurable_snd e.continuous.measurable,
    unbalancedGaussian_def, unbalancedGaussian_def, Measure.map_smul _ hm.aemeasurable]; congr 1
  change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k)) = _
  rw [TauCeti.Probability.map_comp_multivariateGaussian _ hS Sum.inr]; congr 1

/-- Quadratic transport cost of `jointGaussianPlan` (`0 ≤ c`, PSD block matrix). -/
theorem integral_norm_sub_sq_jointGaussianPlan {c : ℝ} (hc : 0 ≤ c)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ}
    (hS : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosSemidef) :
    (∫ z, ‖z.2 - z.1‖ ^ 2 ∂jointGaussianPlan c m₁ m₂ S₁ S₂ S₃) =
      c * (‖m₂ - m₁‖ ^ 2 + S₁.trace + S₂.trace - 2 * S₃.trace) := by
  set m := WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp)
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  have hm : Measurable ⇑e := e.continuous.measurable
  set P := (multivariateGaussian m (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂)).map e
  have hcoupl : TauCeti.IsCoupling P (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) :=
    ⟨by simpa only [jointGaussianPlan_def, unbalancedGaussian_def, ENNReal.ofReal_one, one_smul]
        using fst_jointGaussianPlan 1 m₁ m₂ hS,
     by simpa only [jointGaussianPlan_def, unbalancedGaussian_def, ENNReal.ofReal_one, one_smul]
        using snd_jointGaussianPlan 1 m₁ m₂ hS⟩
  have hcross : crossCovMatrix P Prod.fst Prod.snd = S₃ := by
    ext i j; rw [crossCovMatrix_apply, covariance, integral_map hm.aemeasurable (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
    have hentry := covariance_eval_multivariateGaussian (μ := m) hS (Sum.inl i) (Sum.inr j)
    rw [covariance, Matrix.fromBlocks_apply₁₂] at hentry
    exact (integral_congr_ae (.of_forall fun _ ↦ rfl)).trans hentry
  have hcostP := MeasureTheory.integral_norm_sub_sq_eq_of_isCoupling hcoupl
    (hasFiniteSecondMoment_multivariateGaussian m₁ S₁).memLp_two
    (hasFiniteSecondMoment_multivariateGaussian m₂ S₂).memLp_two
  rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian m₁ (show S₁.PosSemidef from
      hS.submatrix Sum.inl),
    TauCeti.Probability.covMatrix_multivariateGaussian m₂ (show S₂.PosSemidef from
      hS.submatrix Sum.inr), hcross, norm_sub_rev] at hcostP
  have hrevP : (∫ z, ‖z.2 - z.1‖ ^ 2 ∂P) = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  rw [jointGaussianPlan_def, unbalancedGaussian_def, Measure.map_smul _ hm.aemeasurable,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc, hrevP, hcostP]

/-- Product of two unbalanced Gaussians equals the block-diagonal `jointGaussianPlan`. -/
theorem prod_unbalancedGaussian_eq_jointGaussianPlan {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (unbalancedGaussian c₁ m₁ S₁).prod (unbalancedGaussian c₂ m₂ S₂) =
      jointGaussianPlan (c₁ * c₂) m₁ m₂ S₁ S₂ 0 := by
  have hm : Measurable ⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)) :=
    EuclideanSpace.sumEquivProd.continuous.measurable
  have hblk : (Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ) 0 S₂).PosSemidef :=
    Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hS₁, hS₂⟩
  have hblk' : (Matrix.fromBlocks S₁ (0 : Matrix (Fin d) (Fin d) ℝ)
      (0 : Matrix (Fin d) (Fin d) ℝ)ᵀ S₂).PosSemidef := by rwa [Matrix.transpose_zero]
  have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
    (WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp)) hblk).mpr (by ext i j; simp)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp hm).aemeasurable
    (measurable_snd.comp hm).aemeasurable).mp hind
  have h1 : (multivariateGaussian (WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp))
      (Matrix.fromBlocks S₁ 0 0 S₂)).map (Prod.fst ∘ ⇑EuclideanSpace.sumEquivProd) =
      multivariateGaussian m₁ S₁ := by
    simpa only [Measure.fst, jointGaussianPlan_def, unbalancedGaussian_def, ENNReal.ofReal_one,
      one_smul, Measure.map_map measurable_fst hm, Matrix.transpose_zero] using
      fst_jointGaussianPlan 1 m₁ m₂ hblk'
  have h2 : (multivariateGaussian (WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp))
      (Matrix.fromBlocks S₁ 0 0 S₂)).map (Prod.snd ∘ ⇑EuclideanSpace.sumEquivProd) =
      multivariateGaussian m₂ S₂ := by
    simpa only [Measure.snd, jointGaussianPlan_def, unbalancedGaussian_def, ENNReal.ofReal_one,
      one_smul, Measure.map_map measurable_snd hm, Matrix.transpose_zero] using
      snd_jointGaussianPlan 1 m₁ m₂ hblk'
  rw [h1, h2] at hmap; rw [jointGaussianPlan_def, Matrix.transpose_zero, unbalancedGaussian_def,
    unbalancedGaussian_def, unbalancedGaussian_def, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul hc₁,
    Measure.map_smul _ hm.aemeasurable]; congr 1; exact hmap.symm

/-- Product reference measure `ref.α.prod ref.β` as a block-diagonal `jointGaussianPlan`. -/
theorem ref_prod_eq_jointGaussianPlan (ref : ReferenceGaussianPair d) :
    ref.α.prod ref.β = jointGaussianPlan (ref.cα * ref.cβ) ref.mα ref.mβ ref.covα ref.covβ 0 :=
  prod_unbalancedGaussian_eq_jointGaussianPlan ref.hcα.le ref.hcβ.le ref.mα ref.mβ
    ref.hcovα.posSemidef ref.hcovβ.posSemidef

/-- Moment-matched joint Gaussian plan associated to an arbitrary plan `p`. -/
noncomputable def momentMatchedJointGaussianPlan
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  jointGaussianPlan (totalMass p) (∫ x, x ∂normalizeMeasure p.fst)
    (∫ y, y ∂normalizeMeasure p.snd) (TauCeti.covMatrix (normalizeMeasure p.fst))
    (TauCeti.covMatrix (normalizeMeasure p.snd)) (crossCovMatrix (normalizeMeasure p) Prod.fst
      Prod.snd)

/-- Definitional unfolding of `momentMatchedJointGaussianPlan`. -/
theorem momentMatchedJointGaussianPlan_def
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    momentMatchedJointGaussianPlan p = jointGaussianPlan (totalMass p)
      (∫ x, x ∂normalizeMeasure p.fst) (∫ y, y ∂normalizeMeasure p.snd)
      (TauCeti.covMatrix (normalizeMeasure p.fst)) (TauCeti.covMatrix (normalizeMeasure p.snd))
      (crossCovMatrix (normalizeMeasure p) Prod.fst Prod.snd) := by rfl

@[simp] theorem momentMatchedJointGaussianPlan_zero :
    momentMatchedJointGaussianPlan
      (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [momentMatchedJointGaussianPlan_def, totalMass_zero, jointGaussianPlan_zero]

private lemma posDef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; classical
  refine (Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hA.posSemidef, hB.posSemidef⟩)
    |>.posDef_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_fromBlocks_zero₁₂]; exact mul_ne_zero hA.det_pos.ne' hB.det_pos.ne'

private lemma map_sumEquivProd_symm_ref (ref : ReferenceGaussianPair d) :
    (ref.α.prod ref.β).map EuclideanSpace.sumEquivProd.symm =
      unbalancedGaussian (ref.cα * ref.cβ) (WithLp.toLp 2 (Sum.elim ref.mα.ofLp ref.mβ.ofLp))
        (Matrix.fromBlocks ref.covα 0 0 ref.covβ) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  rw [ref_prod_eq_jointGaussianPlan, jointGaussianPlan_def, Matrix.transpose_zero,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (⇑e.symm ∘ ⇑e) = id from funext fun x ↦ e.symm_apply_apply x, Measure.map_id]

private lemma integral_map_sumEquivProd_symm_eq
    {P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) : (∫ u, u ∂P.map EuclideanSpace.sumEquivProd.symm) =
      WithLp.toLp 2 (Sum.elim (∫ x, x ∂P.fst).ofLp (∫ y, y ∂P.snd).ofLp) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z) P :=
    hP.memLp_two.integrable one_le_two
  have hfst : (∫ z, z ∂P).1 = ∫ x, x ∂P.fst :=
    ((ContinuousLinearMap.fst ℝ _ _).integral_comp_comm hint).symm.trans
      (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
  have hsnd : (∫ z, z ∂P).2 = ∫ y, y ∂P.snd :=
    ((ContinuousLinearMap.snd ℝ _ _).integral_comp_comm hint).symm.trans
      (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
  have hprod : ∫ z, z ∂P = (∫ x, x ∂P.fst, ∫ y, y ∂P.snd) := Prod.ext hfst hsnd
  have he : (∫ u, u ∂P.map e.symm) = e.symm (∫ z, z ∂P) :=
    (integral_map e.symm.continuous.aemeasurable aestronglyMeasurable_id).trans
      (e.symm.toContinuousLinearMap.integral_comp_comm hint)
  rw [he, hprod]; rfl

private lemma covMatrix_map_sumEquivProd_symm_eq
    (P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    TauCeti.covMatrix (P.map EuclideanSpace.sumEquivProd.symm) =
      Matrix.fromBlocks (TauCeti.covMatrix P.fst) (crossCovMatrix P Prod.fst Prod.snd)
        (crossCovMatrix P Prod.fst Prod.snd)ᵀ (TauCeti.covMatrix P.snd) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
  have hP_ae : AEMeasurable ⇑e.symm P := e.symm.continuous.measurable.aemeasurable
  have hfst_ae : AEMeasurable Prod.fst P := measurable_fst.aemeasurable
  have hsnd_ae : AEMeasurable Prod.snd P := measurable_snd.aemeasurable
  ext (i | i) (j | j)
  · simp only [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₁₁, covariance, Measure.fst]
    rw [integral_map hP_ae (by fun_prop), integral_map hP_ae (by fun_prop),
      integral_map hP_ae (by fun_prop), integral_map hfst_ae (by fun_prop),
      integral_map hfst_ae (by fun_prop), integral_map hfst_ae (by fun_prop)]; rfl
  · simp only [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₁₂, crossCovMatrix_apply,
      covariance]
    rw [integral_map hP_ae (by fun_prop), integral_map hP_ae (by fun_prop),
      integral_map hP_ae (by fun_prop)]; rfl
  · simp only [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      crossCovMatrix_apply, covariance]
    rw [integral_map hP_ae (by fun_prop), integral_map hP_ae (by fun_prop),
      integral_map hP_ae (by fun_prop)]
    exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
  · simp only [TauCeti.covMatrix_apply, Matrix.fromBlocks_apply₂₂, covariance, Measure.snd]
    rw [integral_map hP_ae (by fun_prop), integral_map hP_ae (by fun_prop),
      integral_map hP_ae (by fun_prop), integral_map hsnd_ae (by fun_prop),
      integral_map hsnd_ae (by fun_prop), integral_map hsnd_ae (by fun_prop)]; rfl

/-- **Unconditional Gaussian optimality for EUOT**: for *every* finite-second-moment plan `p`,
`0 < σ`, and `0 < γ`, `momentMatchedJointGaussianPlan p` achieves no larger `euotObjective`. -/
theorem euotObjective_momentMatchedJointGaussianPlan_le (ref : ReferenceGaussianPair d)
    {σ γ : ℝ} (_hσ : 0 < σ) (_hγ : 0 < γ)
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) :
    euotObjective ref σ γ (momentMatchedJointGaussianPlan p) ≤ euotObjective ref σ γ p := by
  have := hp.isFiniteMeasure
  rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm; subst hp0; simp
  · by_cases htop : euotObjective ref σ γ p = ⊤
    · rw [htop]; exact le_top
    · let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
      set c := totalMass p; set P := normalizeMeasure p
      have : IsProbabilityMeasure P := isProbabilityMeasure_normalizeMeasure hc
      have := hp.fst.isFiniteMeasure; have := hp.snd.isFiniteMeasure
      have : IsProbabilityMeasure (normalizeMeasure p.fst) :=
        isProbabilityMeasure_normalizeMeasure (by rwa [totalMass_fst])
      have : IsProbabilityMeasure (normalizeMeasure p.snd) :=
        isProbabilityMeasure_normalizeMeasure (by rwa [totalMass_snd])
      set m₁ := ∫ x, x ∂normalizeMeasure p.fst; set m₂ := ∫ y, y ∂normalizeMeasure p.snd
      set S₁ := TauCeti.covMatrix (normalizeMeasure p.fst)
      set S₂ := TauCeti.covMatrix (normalizeMeasure p.snd)
      set S₃ := crossCovMatrix P Prod.fst Prod.snd
      have hP_fst : P.fst = normalizeMeasure p.fst := (normalizeMeasure_fst p).symm
      have hP_snd : P.snd = normalizeMeasure p.snd := (normalizeMeasure_snd p).symm
      have hcoupl : TauCeti.IsCoupling P (normalizeMeasure p.fst) (normalizeMeasure p.snd) :=
        ⟨hP_fst, hP_snd⟩
      have hmem₁ := memLp_two_normalizeMeasure hp.fst.memLp_two
      have hmem₂ := memLp_two_normalizeMeasure hp.snd.memLp_two
      have hblk_psd := MeasureTheory.posSemidef_fromBlocks_covMatrix_of_isCoupling hcoupl hmem₁
        hmem₂
      have hcost_eq : (∫ z, ‖z.2 - z.1‖ ^ 2 ∂momentMatchedJointGaussianPlan p) =
          ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p := by
        have hcostP := MeasureTheory.integral_norm_sub_sq_eq_of_isCoupling hcoupl hmem₁ hmem₂
        have hrevP : (∫ z, ‖z.2 - z.1‖ ^ 2 ∂P) = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂P :=
          integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
        rw [momentMatchedJointGaussianPlan_def,
          integral_norm_sub_sq_jointGaussianPlan hc.le m₁ m₂ hblk_psd]
        conv_rhs => rw [show p = ENNReal.ofReal c • P from (ofReal_smul_normalizeMeasure p).symm]
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc.le, hrevP, hcostP,
          norm_sub_rev]
      have hcost_lint : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)
            ∂momentMatchedJointGaussianPlan p) = ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p := by
        rw [momentMatchedJointGaussianPlan_def, ← ofReal_integral_eq_lintegral_ofReal
            (hasFiniteSecondMoment_jointGaussianPlan ..).integrable_norm_sub_sq
            (.of_forall fun _ ↦ sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hp.integrable_norm_sub_sq
            (.of_forall fun _ ↦ sq_nonneg _), ← momentMatchedJointGaussianPlan_def, hcost_eq]
      have hkl₁ : klDiv (momentMatchedJointGaussianPlan p).fst ref.α ≤ klDiv p.fst ref.α := by
        rw [momentMatchedJointGaussianPlan_def, fst_jointGaussianPlan _ m₁ m₂ hblk_psd,
          ReferenceGaussianPair.α_def]
        simpa only [totalMass_fst] using
          klDiv_unbalancedGaussian_covMatrix_le_klDiv hp.fst ref.hcα ref.mα ref.hcovα
      have hkl₂ : klDiv (momentMatchedJointGaussianPlan p).snd ref.β ≤ klDiv p.snd ref.β := by
        rw [momentMatchedJointGaussianPlan_def, snd_jointGaussianPlan _ m₁ m₂ hblk_psd,
          ReferenceGaussianPair.β_def]
        simpa only [totalMass_snd] using
          klDiv_unbalancedGaussian_covMatrix_le_klDiv hp.snd ref.hcβ ref.mβ ref.hcovβ
      have hkl_joint : klDiv (momentMatchedJointGaussianPlan p) (ref.α.prod ref.β) ≤
          klDiv p (ref.α.prod ref.β) := by
        have hq_fin : HasFiniteSecondMoment (p.map e.symm) := by
          simpa only [add_zero, ContinuousLinearEquiv.coe_coe] using
            hp.map_affine e.symm.toContinuousLinearMap 0
        have hmass_q := totalMass_map_eq e.symm.continuous.measurable p
        have hnorm_q := normalizeMeasure_map_eq e.symm.continuous.measurable p
        have hm_q : (∫ u, u ∂normalizeMeasure (p.map e.symm)) =
            WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp) := by
          rw [hnorm_q, integral_map_sumEquivProd_symm_eq
            ⟨inferInstance, memLp_two_normalizeMeasure hp.memLp_two⟩, hP_fst, hP_snd]
        have hcov_q : TauCeti.covMatrix (normalizeMeasure (p.map e.symm)) =
            Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂ := by
          rw [hnorm_q, covMatrix_map_sumEquivProd_symm_eq, hP_fst, hP_snd]
        rw [← klDiv_map_cle e.symm p (ref.α.prod ref.β), map_sumEquivProd_symm_ref,
          momentMatchedJointGaussianPlan_def, jointGaussianPlan_def,
          ref_prod_eq_jointGaussianPlan, jointGaussianPlan_def, Matrix.transpose_zero,
          klDiv_map_cle e]
        simpa only [hmass_q, hm_q, hcov_q] using
          klDiv_unbalancedGaussian_covMatrix_le_klDiv hq_fin (mul_pos ref.hcα ref.hcβ)
            (WithLp.toLp 2 (Sum.elim ref.mα.ofLp ref.mβ.ofLp))
            (posDef_fromBlocks_zero ref.hcovα ref.hcovβ)
      rw [euotObjective_def, euotObjective_def, hcost_lint]
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right hkl_joint _))
        (mul_le_mul_right hkl₁ _)) (mul_le_mul_right hkl₂ _)

/-- Reduced mean cost `M̄(m₁, m₂)` in the finite-dimensional EUOT reformulation. -/
noncomputable def euotMeanCost (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖m₂ - m₁‖ ^ 2 + (σ + γ) / 2 * ⟪m₁ - ref.mα, ref.covα⁻¹.toEuclideanLin (m₁ - ref.mα)⟫ +
    (σ + γ) / 2 * ⟪m₂ - ref.mβ, ref.covβ⁻¹.toEuclideanLin (m₂ - ref.mβ)⟫

/-- Definitional unfolding of `euotMeanCost`. -/
theorem euotMeanCost_def (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) : euotMeanCost ref σ γ m₁ m₂ = ‖m₂ - m₁‖ ^ 2 +
      (σ + γ) / 2 * ⟪m₁ - ref.mα, ref.covα⁻¹.toEuclideanLin (m₁ - ref.mα)⟫ +
      (σ + γ) / 2 * ⟪m₂ - ref.mβ, ref.covβ⁻¹.toEuclideanLin (m₂ - ref.mβ)⟫ := by rfl

/-- `euotMeanCost ref σ γ` equals `uotMeanCost ref (σ + γ)`. -/
theorem euotMeanCost_eq_uotMeanCost (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    euotMeanCost ref σ γ m₁ m₂ = uotMeanCost ref (σ + γ) m₁ m₂ := by
  rw [euotMeanCost_def, uotMeanCost_def]

/-- Reduced covariance cost `C̄(S₁, S₂, S₃)` in the finite-dimensional EUOT reformulation. -/
noncomputable def euotCovCost (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  S₁.trace + S₂.trace - 2 * S₃.trace +
    (σ + γ) / 2 * ((ref.covα⁻¹ * S₁).trace + (ref.covβ⁻¹ * S₂).trace - Real.log S₁.det) -
    σ / 2 * Real.log (S₂ - S₃ᵀ * S₁⁻¹ * S₃).det - γ / 2 * Real.log S₂.det

/-- Definitional unfolding of `euotCovCost`. -/
theorem euotCovCost_def (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    (S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ) : euotCovCost ref σ γ S₁ S₂ S₃ =
      S₁.trace + S₂.trace - 2 * S₃.trace +
        (σ + γ) / 2 * ((ref.covα⁻¹ * S₁).trace + (ref.covβ⁻¹ * S₂).trace - Real.log S₁.det) -
        σ / 2 * Real.log (S₂ - S₃ᵀ * S₁⁻¹ * S₃).det - γ / 2 * Real.log S₂.det := by rfl

/-- Literal paper formula `ψ̄_paper(c)` displaying `c * (σ + 2γ) * (log c - 1 - d / 2)`. -/
noncomputable def euotPsiPaper (ref : ReferenceGaussianPair d) (σ γ c : ℝ) : ℝ :=
  c * (σ + 2 * γ) * (Real.log c - 1 - (d : ℝ) / 2) +
    c * (σ + γ) / 2 * (Real.log ref.covα.det + Real.log ref.covβ.det -
      2 * Real.log (ref.cα * ref.cβ)) + σ * ref.cα * ref.cβ + γ * (ref.cα + ref.cβ)

/-- Definitional unfolding of `euotPsiPaper`. -/
theorem euotPsiPaper_def (ref : ReferenceGaussianPair d) (σ γ c : ℝ) :
    euotPsiPaper ref σ γ c = c * (σ + 2 * γ) * (Real.log c - 1 - (d : ℝ) / 2) +
      c * (σ + γ) / 2 * (Real.log ref.covα.det + Real.log ref.covβ.det -
        2 * Real.log (ref.cα * ref.cβ)) + σ * ref.cα * ref.cβ + γ * (ref.cα + ref.cβ) := by rfl

/-- Exact scalar mass functional `ψ̄(c)` in the EUOT reduction with `-c(σ + γ)d`. -/
noncomputable def euotPsi (ref : ReferenceGaussianPair d) (σ γ c : ℝ) : ℝ :=
  c * (σ + 2 * γ) * (Real.log c - 1) - c * (σ + γ) * (d : ℝ) +
    c * (σ + γ) / 2 * (Real.log ref.covα.det + Real.log ref.covβ.det -
      2 * Real.log (ref.cα * ref.cβ)) + σ * ref.cα * ref.cβ + γ * (ref.cα + ref.cβ)

/-- Definitional unfolding of `euotPsi`. -/
theorem euotPsi_def (ref : ReferenceGaussianPair d) (σ γ c : ℝ) :
    euotPsi ref σ γ c = c * (σ + 2 * γ) * (Real.log c - 1) - c * (σ + γ) * (d : ℝ) +
      c * (σ + γ) / 2 * (Real.log ref.covα.det + Real.log ref.covβ.det -
        2 * Real.log (ref.cα * ref.cβ)) + σ * ref.cα * ref.cβ + γ * (ref.cα + ref.cβ) := by rfl

/-- Exact discrepancy identity: `euotPsiPaper ref σ γ c = euotPsi ref σ γ c + 2⁻¹ * c * σ * d`. -/
theorem euotPsiPaper_eq_euotPsi_add (ref : ReferenceGaussianPair d) (σ γ c : ℝ) :
    euotPsiPaper ref σ γ c = euotPsi ref σ γ c + 2⁻¹ * c * σ * (d : ℝ) := by
  rw [euotPsiPaper_def, euotPsi_def]; ring

private lemma fromBlocks_inv_diag {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix (Fin d) (Fin d) ℝ) 0 B)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := Matrix.inv_eq_right_inv <| by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit,
    Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit, Matrix.fromBlocks_one]

private lemma trace_fromBlocks_inv_diag_mul {A B S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ((Matrix.fromBlocks A 0 0 B)⁻¹ * Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).trace =
      (A⁻¹ * S₁).trace + (B⁻¹ * S₂).trace := by
  rw [fromBlocks_inv_diag hA hB, Matrix.fromBlocks_multiply]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, add_zero, zero_add]

private lemma log_det_fromBlocks_posDef {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ}
    (hS : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosDef) :
    Real.log (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).det =
      Real.log S₁.det + Real.log (S₂ - S₃ᵀ * S₁⁻¹ * S₃).det := by
  have hS₁ : S₁.PosDef := by convert hS.submatrix Sum.inl_injective using 1; ext i j; simp
  have : Invertible S₁ := Matrix.invertibleOfIsUnitDet S₁ hS₁.det_pos.ne'.isUnit
  have hdet : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).det = S₁.det * (S₂ - S₃ᵀ * S₁⁻¹ * S₃).det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  rw [hdet, Real.log_mul hS₁.det_pos.ne'
    (pos_of_mul_pos_right (hdet ▸ hS.det_pos) hS₁.det_pos.le).ne']

private lemma euotObjective_jointGaussian_ne_top (ref : ReferenceGaussianPair d) (σ γ : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ} (hS : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosDef) :
    euotObjective ref σ γ (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃) ≠ ⊤ := by
  have hS₁ : S₁.PosDef := by convert hS.submatrix Sum.inl_injective using 1; ext i j; simp
  have hS₂ : S₂.PosDef := by convert hS.submatrix Sum.inr_injective using 1; ext i j; simp
  rw [euotObjective_def]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨(hasFiniteSecondMoment_jointGaussianPlan ..).integrable_norm_sub_sq.lintegral_lt_top.ne,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
       rw [jointGaussianPlan_def, ref_prod_eq_jointGaussianPlan, jointGaussianPlan_def,
         Matrix.transpose_zero,
         klDiv_map_cle (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d))]
       exact klDiv_unbalancedGaussian_ne_top hc (mul_pos ref.hcα ref.hcβ) hS
         (posDef_fromBlocks_zero ref.hcovα ref.hcovβ))⟩,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
       rw [fst_jointGaussianPlan _ m₁ m₂ hS.posSemidef, ReferenceGaussianPair.α_def]
       exact klDiv_unbalancedGaussian_ne_top hc ref.hcα hS₁ ref.hcovα)⟩,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
       rw [snd_jointGaussianPlan _ m₁ m₂ hS.posSemidef, ReferenceGaussianPair.β_def]
       exact klDiv_unbalancedGaussian_ne_top hc ref.hcβ hS₂ ref.hcovβ)⟩

/-- Exact finite-dimensional reduction of `(euotObjective ...).toReal` on `jointGaussianPlan`
(`0 < c`, `0 < σ`, `0 < γ`, `(Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosDef`). -/
theorem toReal_euotObjective_jointGaussian (ref : ReferenceGaussianPair d)
    {σ γ c : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hc : 0 < c) (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ} (hS : (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosDef) :
    (euotObjective ref σ γ (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃)).toReal =
      c * euotMeanCost ref σ γ m₁ m₂ + c * euotCovCost ref σ γ S₁ S₂ S₃ + euotPsi ref σ γ c := by
  set m := WithLp.toLp 2 (Sum.elim m₁.ofLp m₂.ofLp)
  set mref := WithLp.toLp 2 (Sum.elim ref.mα.ofLp ref.mβ.ofLp)
  have hS₁ : S₁.PosDef := by convert hS.submatrix Sum.inl_injective using 1; ext i j; simp
  have hS₂ : S₂.PosDef := by convert hS.submatrix Sum.inr_injective using 1; ext i j; simp
  have hblk_ref := posDef_fromBlocks_zero ref.hcovα ref.hcovβ
  obtain ⟨h123, h4⟩ := ENNReal.add_ne_top.mp (euotObjective_def ref σ γ _ ▸
    euotObjective_jointGaussian_ne_top ref σ γ hc.le m₁ m₂ hS)
  obtain ⟨h12, h3⟩ := ENNReal.add_ne_top.mp h123; obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp h12
  rw [euotObjective_def, ENNReal.toReal_add h123 h4, ENNReal.toReal_add h12 h3,
    ENNReal.toReal_add h1 h2, ← ofReal_integral_eq_lintegral_ofReal
      (hasFiniteSecondMoment_jointGaussianPlan ..).integrable_norm_sub_sq
      (.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.le,
    ENNReal.toReal_ofReal hγ.le, integral_norm_sub_sq_jointGaussianPlan hc.le m₁ m₂ hS.posSemidef,
    fst_jointGaussianPlan _ m₁ m₂ hS.posSemidef, snd_jointGaussianPlan _ m₁ m₂ hS.posSemidef,
    show klDiv (jointGaussianPlan c m₁ m₂ S₁ S₂ S₃) (ref.α.prod ref.β) =
      klDiv (unbalancedGaussian c m (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂))
        (unbalancedGaussian (ref.cα * ref.cβ) mref (Matrix.fromBlocks ref.covα 0 0 ref.covβ)) by
      rw [jointGaussianPlan_def, ref_prod_eq_jointGaussianPlan, jointGaussianPlan_def,
        Matrix.transpose_zero, klDiv_map_cle (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d)
          (κ := Fin d))], ReferenceGaussianPair.α_def, ReferenceGaussianPair.β_def,
    toReal_klDiv_unbalancedGaussian hc (mul_pos ref.hcα ref.hcβ) _ _ hS hblk_ref,
    toReal_klDiv_unbalancedGaussian hc ref.hcα m₁ ref.mα hS₁ ref.hcovα,
    toReal_klDiv_unbalancedGaussian hc ref.hcβ m₂ ref.mβ hS₂ ref.hcovβ]
  have hquad_j : ⟪mref - m, (Matrix.fromBlocks ref.covα 0 0 ref.covβ)⁻¹.toEuclideanLin
        (mref - m)⟫ = ⟪m₁ - ref.mα, ref.covα⁻¹.toEuclideanLin (m₁ - ref.mα)⟫ +
        ⟪m₂ - ref.mβ, ref.covβ⁻¹.toEuclideanLin (m₂ - ref.mβ)⟫ := by
    rw [fromBlocks_inv_diag ref.hcovα ref.hcovβ, ← inner_inv_sub_comm _ ref.mα m₁,
      ← inner_inv_sub_comm _ ref.mβ m₂]
    simp only [mref, m, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Sum.elim_inl, Sum.elim_inr]
  have hlog_ref : Real.log (Matrix.fromBlocks ref.covα 0 0 ref.covβ).det =
      Real.log ref.covα.det + Real.log ref.covβ.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Real.log_mul ref.hcovα.det_pos.ne' ref.hcovβ.det_pos.ne']
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
    trace_fromBlocks_inv_diag_mul ref.hcovα ref.hcovβ, hquad_j,
    Real.log_div hblk_ref.det_pos.ne' hS.det_pos.ne', hlog_ref, log_det_fromBlocks_posDef hS,
    Real.log_div ref.hcovα.det_pos.ne' hS₁.det_pos.ne',
    Real.log_div ref.hcovβ.det_pos.ne' hS₂.det_pos.ne', massKLTerm_def,
    Real.log_div hc.ne' (mul_pos ref.hcα ref.hcβ).ne', Real.log_div hc.ne' ref.hcα.ne',
    Real.log_div hc.ne' ref.hcβ.ne', Real.log_mul ref.hcα.ne' ref.hcβ.ne',
    inner_inv_sub_comm _ ref.mα m₁, inner_inv_sub_comm _ ref.mβ m₂, euotMeanCost_def,
    euotCovCost_def, euotPsi_def]; ring

/-- **Concrete `d = 1` counterexample to `euotPsiPaper`**: on `ReferenceGaussianPair.std 1`,
`(euotObjective ref 1 1 (jointGaussianPlan 1 0 0 1 1 0)).toReal = 2` while `euotPsiPaper` gives
`5 / 2 ≠ 2`. -/
theorem euotPsiPaper_discrepancy_counterexample :
    let ref := ReferenceGaussianPair.std 1
    (euotObjective ref 1 1 (jointGaussianPlan 1 0 0 1 1 0)).toReal = 2 ∧
      1 * euotMeanCost ref 1 1 0 0 + 1 * euotCovCost ref 1 1 1 1 0 + euotPsiPaper ref 1 1 1 =
        (5 : ℝ) / 2 ∧
      (euotObjective ref 1 1 (jointGaussianPlan 1 0 0 1 1 0)).toReal ≠
        1 * euotMeanCost ref 1 1 0 0 + 1 * euotCovCost ref 1 1 1 1 0 +
          euotPsiPaper ref 1 1 1 := by
  intro ref; have hcα : ref.cα = 1 := rfl; have hcβ : ref.cβ = 1 := rfl
  have hmα : ref.mα = 0 := rfl; have hmβ : ref.mβ = 0 := rfl
  have hcovα : ref.covα = 1 := rfl; have hcovβ : ref.covβ = 1 := rfl
  have hval : 1 * euotMeanCost ref 1 1 0 0 + 1 * euotCovCost ref 1 1 1 1 0 +
      euotPsi ref 1 1 1 = 2 := by
    simp [euotMeanCost_def, euotCovCost_def, euotPsi_def, hcα, hcβ, hmα, hmβ, hcovα, hcovβ]
    norm_num
  have h1 : (euotObjective ref 1 1 (jointGaussianPlan 1 0 0 1 1 0)).toReal = 2 := by
    have hblk : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ 1).PosDef := by
      rw [Matrix.transpose_zero, Matrix.fromBlocks_one]; exact Matrix.PosDef.one
    rw [toReal_euotObjective_jointGaussian ref zero_lt_one zero_lt_one zero_lt_one 0 0 hblk, hval]
  have h2 : 1 * euotMeanCost ref 1 1 0 0 + 1 * euotCovCost ref 1 1 1 1 0 +
      euotPsiPaper ref 1 1 1 = (5 : ℝ) / 2 := by
    rw [euotPsiPaper_eq_euotPsi_add]; push_cast; linarith
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

private lemma exists_euotCovCost_minimizer (ref : ReferenceGaussianPair d) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) : ∃ S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ,
      (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosDef ∧
      ∀ S₁' S₂' S₃' : Matrix (Fin d) (Fin d) ℝ, (Matrix.fromBlocks S₁' S₃' S₃'ᵀ S₂').PosDef →
        euotCovCost ref σ γ S₁ S₂ S₃ ≤ euotCovCost ref σ γ S₁' S₂' S₃' := by
  have hblk_ref := posDef_fromBlocks_zero ref.hcovα ref.hcovβ
  let F : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ → ℝ := fun S ↦
    S.toBlocks₁₁.trace + S.toBlocks₂₂.trace - 2 * S.toBlocks₁₂.trace +
      σ / 2 * (((Matrix.fromBlocks ref.covα 0 0 ref.covβ)⁻¹ * S).trace - Real.log S.det) +
      γ / 2 * ((ref.covα⁻¹ * S.toBlocks₁₁).trace - Real.log S.toBlocks₁₁.det) +
      γ / 2 * ((ref.covβ⁻¹ * S.toBlocks₂₂).trace - Real.log S.toBlocks₂₂.det)
  have hS_blk : ∀ {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}, S.PosDef →
      S = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᵀ S.toBlocks₂₂ :=
    fun {S} hS ↦ by
      ext (i | i) (j | j) <;>
        first | rfl | exact (congrFun (congrFun hS.isHermitian.eq (Sum.inr i)) (Sum.inl j)).symm
  have hF_eq : ∀ {S₁ S₂ S₃ : Matrix (Fin d) (Fin d) ℝ},
      (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂).PosDef →
      euotCovCost ref σ γ S₁ S₂ S₃ = F (Matrix.fromBlocks S₁ S₃ S₃ᵀ S₂) := fun {S₁ S₂ S₃} hS ↦ by
    dsimp only [F]; rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₂, trace_fromBlocks_inv_diag_mul ref.hcovα ref.hcovβ,
      log_det_fromBlocks_posDef hS, euotCovCost_def]; ring
  set C₀ : ℝ := F (Matrix.fromBlocks ref.covα 0 0 ref.covβ)
  obtain ⟨_, K, hK_comp, hK_pd, hK_sub⟩ := exists_compact_sublevel_trace_sub_log_det hblk_ref
    (2 * (C₀ - γ / 2 * ((d : ℝ) - Real.log ref.covα.det) -
      γ / 2 * ((d : ℝ) - Real.log ref.covβ.det)) / σ)
  obtain ⟨hlb₁, _, _, _⟩ := exists_compact_sublevel_trace_sub_log_det ref.hcovα 0
  obtain ⟨hlb₂, _, _, _⟩ := exists_compact_sublevel_trace_sub_log_det ref.hcovβ 0
  simp only [Fintype.card_fin] at hlb₁ hlb₂
  have hsub : ∀ {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}, S.PosDef → F S ≤ C₀ → S ∈ K :=
    fun {S} hS hle ↦ by
      have hS₁ : S.toBlocks₁₁.PosDef := hS.submatrix Sum.inl_injective
      have hS₂ : S.toBlocks₂₂.PosDef := hS.submatrix Sum.inr_injective
      have htr_nn : 0 ≤ S.toBlocks₁₁.trace + S.toBlocks₂₂.trace - 2 * S.toBlocks₁₂.trace := by
        have h1 := MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks
          (hS_blk hS ▸ hS.posSemidef)
        have h2 := MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef
          hS₁.posSemidef hS₂.posSemidef 0 0
        rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero,
          zero_add] at h2; linarith [le_abs_self S.toBlocks₁₂.trace]
      have h1 := hlb₁ S.toBlocks₁₁ hS₁; have h2 := hlb₂ S.toBlocks₂₂ hS₂
      exact hK_sub S hS (by rw [le_div_iff₀ hσ]; dsimp only [F] at hle; nlinarith)
  have hmem₀ : Matrix.fromBlocks ref.covα 0 0 ref.covβ ∈ K := hsub hblk_ref le_rfl
  have hc11 : Continuous (fun S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ S.toBlocks₁₁) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem (Sum.inl i) (Sum.inl j)
  have hc12 : Continuous (fun S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ S.toBlocks₁₂) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem (Sum.inl i) (Sum.inr j)
  have hc22 : Continuous (fun S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ S.toBlocks₂₂) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem (Sum.inr i) (Sum.inr j)
  have hcont : ContinuousOn F K := by
    have hlin : Continuous (fun S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦
        S.toBlocks₁₁.trace + S.toBlocks₂₂.trace - 2 * S.toBlocks₁₂.trace +
          σ / 2 * ((Matrix.fromBlocks ref.covα 0 0 ref.covβ)⁻¹ * S).trace +
          γ / 2 * (ref.covα⁻¹ * S.toBlocks₁₁).trace +
          γ / 2 * (ref.covβ⁻¹ * S.toBlocks₂₂).trace) :=
      ((((hc11.matrix_trace.add hc22.matrix_trace).sub
          (continuous_const.mul hc12.matrix_trace)).add
        (continuous_const.mul (continuous_const.mul continuous_id).matrix_trace)).add
        (continuous_const.mul (continuous_const.mul hc11).matrix_trace)).add
        (continuous_const.mul (continuous_const.mul hc22).matrix_trace)
    rw [show F = fun S ↦ (S.toBlocks₁₁.trace + S.toBlocks₂₂.trace - 2 * S.toBlocks₁₂.trace +
          σ / 2 * ((Matrix.fromBlocks ref.covα 0 0 ref.covβ)⁻¹ * S).trace +
          γ / 2 * (ref.covα⁻¹ * S.toBlocks₁₁).trace +
          γ / 2 * (ref.covβ⁻¹ * S.toBlocks₂₂).trace) -
          σ / 2 * Real.log S.det - γ / 2 * Real.log S.toBlocks₁₁.det -
          γ / 2 * Real.log S.toBlocks₂₂.det from funext fun S ↦ by dsimp only [F]; ring]
    exact ((hlin.continuousOn.sub (continuousOn_const.mul (ContinuousOn.log
        continuous_id.matrix_det.continuousOn fun S hS ↦ (hK_pd S hS).2.2.det_pos.ne'))).sub
      (continuousOn_const.mul (ContinuousOn.log hc11.matrix_det.continuousOn fun S hS ↦
        ((hK_pd S hS).2.2.submatrix Sum.inl_injective).det_pos.ne'))).sub
      (continuousOn_const.mul (ContinuousOn.log hc22.matrix_det.continuousOn fun S hS ↦
        ((hK_pd S hS).2.2.submatrix Sum.inr_injective).det_pos.ne'))
  obtain ⟨S, hS_mem, hmin⟩ := hK_comp.exists_isMinOn ⟨_, hmem₀⟩ hcont
  rw [isMinOn_iff] at hmin; have hS_pd : S.PosDef := (hK_pd S hS_mem).2.2
  refine ⟨S.toBlocks₁₁, S.toBlocks₂₂, S.toBlocks₁₂, hS_blk hS_pd ▸ hS_pd,
    fun S₁' S₂' S₃' hS' ↦ ?_⟩
  rw [hF_eq (hS_blk hS_pd ▸ hS_pd), ← hS_blk hS_pd, hF_eq hS']
  by_cases hle : F (Matrix.fromBlocks S₁' S₃' S₃'ᵀ S₂') ≤ C₀
  · exact hmin _ (hsub hS' hle)
  · exact (hmin _ hmem₀).trans (not_le.mp hle).le

/-- **Existence of a global minimizer for EUOT**: for any `ReferenceGaussianPair d`, `0 < σ`, and
`0 < γ`, there exists a finite-second-moment plan globally minimizing `euotObjective ref σ γ`. -/
theorem exists_euot_minimizer (ref : ReferenceGaussianPair d) {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ pStar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      HasFiniteSecondMoment pStar ∧
      ∀ p, HasFiniteSecondMoment p → euotObjective ref σ γ pStar ≤ euotObjective ref σ γ p := by
  obtain ⟨m₁, m₂, hm_min⟩ := exists_uotMeanCost_minimizer ref (add_pos hσ hγ)
  obtain ⟨S₁, S₂, S₃, hS_pd, hcov_min⟩ := exists_euotCovCost_minimizer ref hσ hγ
  set pVal := euotMeanCost ref σ γ m₁ m₂ + euotCovCost ref σ γ S₁ S₂ S₃
  set a : ℝ := σ + 2 * γ; have ha : 0 < a := by linarith
  set b : ℝ := pVal - (σ + γ) * (d : ℝ) + (σ + γ) / 2 *
    (Real.log ref.covα.det + Real.log ref.covβ.det - 2 * Real.log (ref.cα * ref.cβ))
  set cStar : ℝ := Real.exp (-b / a); have hcStar : 0 < cStar := Real.exp_pos _
  have hobj_eq : ∀ {c : ℝ}, 0 < c → c * pVal + euotPsi ref σ γ c =
      σ * ref.cα * ref.cβ + γ * (ref.cα + ref.cβ) + a * c * (Real.log (c / cStar) - 1) :=
    fun {c} hc ↦ by
      rw [euotPsi_def, Real.log_div hc.ne' hcStar.ne', Real.log_exp]
      have hba : a * (-b / a) = -b := mul_div_cancel₀ (-b) ha.ne'
      have hb_eq : c * b = c * pVal - c * (σ + γ) * (d : ℝ) + c * (σ + γ) / 2 *
          (Real.log ref.covα.det + Real.log ref.covβ.det - 2 * Real.log (ref.cα * ref.cβ)) := by
        dsimp only [b]; ring
      linear_combination c * hba - hb_eq
  have hmass_opt : ∀ {c : ℝ}, 0 ≤ c →
      cStar * pVal + euotPsi ref σ γ cStar ≤ c * pVal + euotPsi ref σ γ c := fun {c} hc ↦ by
    rw [hobj_eq hcStar, div_self hcStar.ne', Real.log_one]
    rcases hc.eq_or_lt with rfl | hc_pos
    · rw [zero_mul, zero_add, euotPsi_def]; linarith [mul_pos ha hcStar]
    · rw [hobj_eq hc_pos]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hcStar hc_pos)
      have hrew : Real.log (c / cStar) = -Real.log (cStar / c) := by
        rw [Real.log_div hc_pos.ne' hcStar.ne', Real.log_div hcStar.ne' hc_pos.ne']; ring
      have hdiff : a * c * (Real.log (c / cStar) - 1) - a * cStar * (0 - 1) =
          a * c * (cStar / c - 1 - Real.log (cStar / c)) := by
        rw [hrew]; field_simp [hc_pos.ne']; ring
      linarith [mul_nonneg (mul_pos ha hc_pos).le (show 0 ≤ cStar / c - 1 - Real.log (cStar / c)
        by linarith)]
  have hstar_eq : euotObjective ref σ γ (jointGaussianPlan cStar m₁ m₂ S₁ S₂ S₃) =
      ENNReal.ofReal (cStar * pVal + euotPsi ref σ γ cStar) := by
    rw [← ENNReal.ofReal_toReal
        (euotObjective_jointGaussian_ne_top ref σ γ hcStar.le m₁ m₂ hS_pd),
      toReal_euotObjective_jointGaussian ref hσ hγ hcStar m₁ m₂ hS_pd]; congr 1
    dsimp only [pVal]; ring
  refine ⟨jointGaussianPlan cStar m₁ m₂ S₁ S₂ S₃, hasFiniteSecondMoment_jointGaussianPlan ..,
    fun p hp ↦ ?_⟩
  have := hp.isFiniteMeasure; rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm; subst hp0
    rw [hstar_eq, euotObjective_zero_of_nonneg ref hσ.le hγ.le]
    refine ENNReal.ofReal_le_ofReal ?_; have hm0 := hmass_opt le_rfl
    have hpsi0 : euotPsi ref σ γ 0 = σ * (ref.cα * ref.cβ) + γ * (ref.cα + ref.cβ) := by
      rw [euotPsi_def]; ring
    linarith
  · by_cases htop : euotObjective ref σ γ p = ⊤
    · rw [htop]; exact le_top
    · refine le_trans ?_ (euotObjective_momentMatchedJointGaussianPlan_le ref hσ hγ hp)
      let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)
      have hm_symm : Measurable ⇑e.symm := e.symm.continuous.measurable
      have hkl_j_ne : klDiv p (ref.α.prod ref.β) ≠ ⊤ := by
        rw [euotObjective_def] at htop; have h2 := (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp
          (ENNReal.add_ne_top.mp htop).1).1).2
        exact fun ht ↦ h2 (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ).ne'])
      have hq_fin : HasFiniteSecondMoment (p.map e.symm) := by
        simpa only [add_zero, ContinuousLinearEquiv.coe_coe] using
          hp.map_affine e.symm.toContinuousLinearMap 0
      have hkl_q_ne : klDiv (p.map e.symm) (unbalancedGaussian (ref.cα * ref.cβ)
          (WithLp.toLp 2 (Sum.elim ref.mα.ofLp ref.mβ.ofLp))
          (Matrix.fromBlocks ref.covα 0 0 ref.covβ)) ≠ ⊤ := by
        rwa [← map_sumEquivProd_symm_ref ref, klDiv_map_cle e.symm]
      have hS'_pd : (Matrix.fromBlocks (TauCeti.covMatrix (normalizeMeasure p.fst))
          (crossCovMatrix (normalizeMeasure p) Prod.fst Prod.snd)
          (crossCovMatrix (normalizeMeasure p) Prod.fst Prod.snd)ᵀ
          (TauCeti.covMatrix (normalizeMeasure p.snd))).PosDef := by
        have h := posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top hq_fin
          ((totalMass_map_eq hm_symm p).symm ▸ hc) (mul_pos ref.hcα ref.hcβ)
          (posDef_fromBlocks_zero ref.hcovα ref.hcovβ) hkl_q_ne
        rwa [normalizeMeasure_map_eq hm_symm p, covMatrix_map_sumEquivProd_symm_eq,
          ← normalizeMeasure_fst, ← normalizeMeasure_snd] at h
      have hG_ne : euotObjective ref σ γ (momentMatchedJointGaussianPlan p) ≠ ⊤ :=
        ne_top_of_le_ne_top htop (euotObjective_momentMatchedJointGaussianPlan_le ref hσ hγ hp)
      rw [hstar_eq, ← ENNReal.ofReal_toReal hG_ne, momentMatchedJointGaussianPlan_def,
        toReal_euotObjective_jointGaussian ref hσ hγ hc _ _ hS'_pd]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm_le := hm_min (∫ x, x ∂normalizeMeasure p.fst) (∫ y, y ∂normalizeMeasure p.snd)
      have hc_le := hcov_min _ _ _ hS'_pd; have hopt_c := hmass_opt hc.le
      rw [← euotMeanCost_eq_uotMeanCost, ← euotMeanCost_eq_uotMeanCost] at hm_le; nlinarith

/-- Unbalanced 1D Gaussian reference pair `(1.0 • N(-1.0, 0.9²), 0.6 • N(1.2, 0.6²))`. -/
noncomputable def uotCase1Ref : ReferenceGaussianPair 1 :=
  ⟨1, (3 : ℝ) / 5, by norm_num, by norm_num, WithLp.toLp 2 fun _ ↦ (-1 : ℝ),
    WithLp.toLp 2 fun _ ↦ (6 : ℝ) / 5, ((81 : ℝ) / 100) • 1, ((9 : ℝ) / 25) • 1,
    Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num)⟩

/-- Balanced 1D Gaussian reference pair `(1.0 • N(-1.0, 0.9²), 1.0 • N(1.2, 0.6²))`. -/
noncomputable def uotCase2Ref : ReferenceGaussianPair 1 :=
  ⟨1, 1, by norm_num, by norm_num, WithLp.toLp 2 fun _ ↦ (-1 : ℝ),
    WithLp.toLp 2 fun _ ↦ (6 : ℝ) / 5, ((81 : ℝ) / 100) • 1, ((9 : ℝ) / 25) • 1,
    Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num)⟩

/-- Intended-domain non-vacuity witness instantiating subproblem existence, algorithmic global
optimality, positive optimal mass, and UOT minimizer existence on `uotCase1Ref`. -/
theorem uotCase1Ref_algorithm_nonvacuity {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m₁ : EuclideanSpace ℝ (Fin 1)) (S₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (m₂ : EuclideanSpace ℝ (Fin 1)) (S₂ : Matrix (Fin 1) (Fin 1) ℝ),
      IsPosDefCovPair S₁ S₂ ∧ 0 < totalMass (uotAlgorithmPlan uotCase1Ref γ m₁ S₁ m₂ S₂) ∧
      HasFiniteSecondMoment (uotAlgorithmPlan uotCase1Ref γ m₁ S₁ m₂ S₂) ∧
      ∀ p, HasFiniteSecondMoment p →
        uotObjective uotCase1Ref γ (uotAlgorithmPlan uotCase1Ref γ m₁ S₁ m₂ S₂) ≤
          uotObjective uotCase1Ref γ p := by
  obtain ⟨m₁, S₁, m₂, S₂, hS, hmin⟩ := exists_uotSubproblem_minimizer uotCase1Ref hγ
  exact ⟨m₁, S₁, m₂, S₂, hS, by rw [totalMass_uotAlgorithmPlan]; exact optimalMassFormula_pos ..,
    hasFiniteSecondMoment_uotAlgorithmPlan ..,
    fun p hp ↦ uotObjective_uotAlgorithmPlan_le uotCase1Ref hγ hS hmin hp⟩

end EntropicUOTAndNumerics

end Papers.arxiv_2605_04246
