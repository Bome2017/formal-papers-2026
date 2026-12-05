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

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Papers.arxiv_2605_04246.Setup
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import TauCeti.Analysis.Matrix.PosDef

/-!
# Affine Bures Couplings and Gaussian Plan Optimality for Unbalanced Optimal Transport

Formalization of the affine Bures transport coupling, moment-constrained quadratic transport
lower bound, unbalanced Gaussian relative-entropy minimization, and unconditional Gaussian plan
optimality for static unbalanced optimal transport (UOT) in `arXiv:2605.04246` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04246.uotTransportMatrix`, `Papers.arxiv_2605_04246.uotAffineMap`,
  `Papers.arxiv_2605_04246.affineGaussianCoupling`,
  `Papers.arxiv_2605_04246.uotMomentCouplingSet`,
  `Papers.arxiv_2605_04246.le_sInf_transport_cost_uotMomentCouplingSet`,
  `Papers.arxiv_2605_04246.isLeast_transport_cost_uotMomentCouplingSet`,
  `Papers.arxiv_2605_04246.sInf_transport_cost_uotMomentCouplingSet`,
  `Papers.arxiv_2605_04246.isLeast_transport_cost_gaussian_marginals`.
* `Papers.arxiv_2605_04246.klDiv_unbalancedGaussian_eq_sub_diffEntropyEuclidean`,
  `Papers.arxiv_2605_04246.gaussian_minimizes_kl`,
  `Papers.arxiv_2605_04246.momentMatchedAffineGaussianPlan`,
  `Papers.arxiv_2605_04246.uotObjective_affineGaussianCoupling_le`,
  `Papers.arxiv_2605_04246.posDef_marginals_of_uotObjective_ne_top`,
  `Papers.arxiv_2605_04246.uotObjective_momentMatchedAffineGaussianPlan_le`,
  `Papers.arxiv_2605_04246.uotObjective_eq_momentMatchedAffineGaussianPlan_iff`.

## Source correspondence

* `\label{prop:transport-lb}`, `\label{eq:uot-affine-map}` (`sections/3-Glob_Sol_UOT.tex`,
  `arXiv:2605.04246`): `uotTransportMatrix`, `uotAffineMap`, `affineGaussianCoupling`,
  `uotMomentCouplingSet`, `le_sInf_transport_cost_uotMomentCouplingSet`,
  `isLeast_transport_cost_uotMomentCouplingSet`, `sInf_transport_cost_uotMomentCouplingSet`,
  `isLeast_transport_cost_gaussian_marginals`.
* `\label{prop:gauss-min-kl}` (`sections/3-Glob_Sol_UOT.tex`, `arXiv:2605.04246`):
  `klDiv_unbalancedGaussian_eq_sub_diffEntropyEuclidean`, `gaussian_minimizes_kl`.
* `\label{thm:gaussian-optimality}` (`sections/3-Glob_Sol_UOT.tex`, `arXiv:2605.04246`):
  `momentMatchedAffineGaussianPlan`, `uotObjective_affineGaussianCoupling_le`,
  `posDef_marginals_of_uotObjective_ne_top`, `uotObjective_momentMatchedAffineGaussianPlan_le`,
  `uotObjective_eq_momentMatchedAffineGaussianPlan_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Ring

namespace Papers.arxiv_2605_04246

/-! ### 1. Affine Bures map and quadratic transport lower bound -/

section AffineBuresAndTransportBound
variable {d : ℕ}

/-- Symmetric positive-definite Bures transport matrix
`(√S₁)⁻¹ * √(√S₁ * S₂ * √S₁) * (√S₁)⁻¹` on `Fin d`. -/
noncomputable def uotTransportMatrix (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt S₁)⁻¹ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹

/-- Definitional unfolding of `uotTransportMatrix`. -/
theorem uotTransportMatrix_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotTransportMatrix S₁ S₂ =
      (CFC.sqrt S₁)⁻¹ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹ := by rfl

/-- When `S₁.PosDef`, `uotTransportMatrix S₁ S₂ = TauCeti.geometricMean S₁⁻¹ʳ S₂`. -/
theorem uotTransportMatrix_eq_geometricMean {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotTransportMatrix S₁ S₂ = TauCeti.geometricMean S₁⁻¹ʳ S₂ := by
  rw [uotTransportMatrix_def]
  exact (Matrix.PosDef.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt hS₁).symm

/-- Deterministic affine Bures map `x ↦ T x + (m₂ - T m₁)` with `T = uotTransportMatrix S₁ S₂`. -/
noncomputable def uotAffineMap (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (uotTransportMatrix S₁ S₂).toEuclideanLin x +
    (m₂ - (uotTransportMatrix S₁ S₂).toEuclideanLin m₁)

/-- Definitional unfolding of `uotAffineMap`. -/
theorem uotAffineMap_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    uotAffineMap S₁ S₂ m₁ m₂ = fun x ↦ (uotTransportMatrix S₁ S₂).toEuclideanLin x +
      (m₂ - (uotTransportMatrix S₁ S₂).toEuclideanLin m₁) := by rfl

@[simp]
theorem uotAffineMap_apply_self (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) : uotAffineMap S₁ S₂ m₁ m₂ m₁ = m₂ := by
  rw [uotAffineMap_def]; dsimp only; abel

/-- When `S₁.PosDef`, `uotAffineMap S₁ S₂ m₁ m₂` agrees pointwise with `affineGeometricMean`. -/
theorem uotAffineMap_eq_affineGeometricMean {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (S₂ : Matrix (Fin d) (Fin d) ℝ) (m₁ m₂ x : EuclideanSpace ℝ (Fin d)) :
    uotAffineMap S₁ S₂ m₁ m₂ x = TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x := by
  rw [uotAffineMap_def]; dsimp only
  rw [uotTransportMatrix_eq_geometricMean hS₁, TauCeti.Probability.affineGeometricMean_sub,
    map_sub]; abel

/-- Unbalanced deterministic affine Gaussian coupling of mass `c` pushing
`unbalancedGaussian c m₁ S₁` forward along `x ↦ (x, affineGeometricMean S₁ S₂ m₁ m₂ x)`. -/
noncomputable def affineGaussianCoupling (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (unbalancedGaussian c m₁ S₁).map fun x ↦
    (x, TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x)

/-- Definitional unfolding of `affineGaussianCoupling`. -/
theorem affineGaussianCoupling_def (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : affineGaussianCoupling c m₁ S₁ m₂ S₂ =
      (unbalancedGaussian c m₁ S₁).map fun x ↦
        (x, TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x) := by rfl

/-- When `S₁.PosDef`, `affineGaussianCoupling` is the graph pushforward under `uotAffineMap`. -/
theorem affineGaussianCoupling_eq_map_uotAffineMap (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : affineGaussianCoupling c m₁ S₁ m₂ S₂ =
      (unbalancedGaussian c m₁ S₁).map fun x ↦ (x, uotAffineMap S₁ S₂ m₁ m₂ x) := by
  rw [affineGaussianCoupling_def]; congr 1; funext x; rw [uotAffineMap_eq_affineGeometricMean hS₁]

/-- For `c ≤ 0`, `affineGaussianCoupling c m₁ S₁ m₂ S₂` is the zero measure. -/
theorem affineGaussianCoupling_of_nonpos {c : ℝ} (hc : c ≤ 0) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : affineGaussianCoupling c m₁ S₁ m₂ S₂ = 0 := by
  rw [affineGaussianCoupling_def, unbalancedGaussian_of_nonpos hc, Measure.map_zero]

@[simp]
theorem affineGaussianCoupling_zero (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    affineGaussianCoupling 0 m₁ S₁ m₂ S₂ = 0 :=
  affineGaussianCoupling_of_nonpos le_rfl m₁ S₁ m₂ S₂

/-- Every `affineGaussianCoupling` is a finite measure. -/
instance instIsFiniteMeasureAffineGaussianCoupling (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : IsFiniteMeasure (affineGaussianCoupling c m₁ S₁ m₂ S₂) := by
  rw [affineGaussianCoupling_def]; infer_instance

/-- Every `affineGaussianCoupling` has finite second moment. -/
@[simp]
theorem hasFiniteSecondMoment_affineGaussianCoupling (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteSecondMoment (affineGaussianCoupling c m₁ S₁ m₂ S₂) := by
  let T := (TauCeti.geometricMean S₁⁻¹ʳ S₂).toEuclideanLin.toContinuousLinearMap
  let L := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod T
  let b : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (0, m₂ - T m₁)
  rw [affineGaussianCoupling_def, show (fun x ↦ (x, TauCeti.Probability.affineGeometricMean S₁ S₂
      m₁ m₂ x)) = fun x ↦ L x + b from funext fun x ↦ Prod.ext (by simp [L, b]) (by
    simp only [L, b, T, ContinuousLinearMap.prod_apply, Prod.mk_add_mk,
      LinearMap.coe_toContinuousLinearMap', TauCeti.Probability.affineGeometricMean_sub, map_sub]
    abel)]
  exact (hasFiniteSecondMoment_unbalancedGaussian c m₁ S₁).map_affine L b

/-- First marginal of `affineGaussianCoupling c m₁ S₁ m₂ S₂`. -/
@[simp]
theorem fst_affineGaussianCoupling (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    (affineGaussianCoupling c m₁ S₁ m₂ S₂).fst = unbalancedGaussian c m₁ S₁ := by
  have hm : Measurable fun x ↦ (x, TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x) :=
    measurable_id.prodMk (TauCeti.Probability.measurable_affineGeometricMean S₁ S₂ m₁ m₂)
  rw [Measure.fst, affineGaussianCoupling_def, Measure.map_map measurable_fst hm]
  exact Measure.map_id

/-- Second marginal of `affineGaussianCoupling c m₁ S₁ m₂ S₂` (`S₁.PosDef`, `S₂.PosSemidef`). -/
theorem snd_affineGaussianCoupling (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (m₂ : EuclideanSpace ℝ (Fin d))
    {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    (affineGaussianCoupling c m₁ S₁ m₂ S₂).snd = unbalancedGaussian c m₂ S₂ := by
  have hm : Measurable fun x ↦ (x, TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x) :=
    measurable_id.prodMk (TauCeti.Probability.measurable_affineGeometricMean S₁ S₂ m₁ m₂)
  rw [Measure.snd, affineGaussianCoupling_def, Measure.map_map measurable_snd hm,
    unbalancedGaussian_def, unbalancedGaussian_def,
    Measure.map_smul _ (measurable_snd.comp hm).aemeasurable]
  exact congrArg (ENNReal.ofReal c • ·)
    (TauCeti.Probability.map_affineGeometricMean_multivariateGaussian m₁ m₂ hS₁ hS₂)

/-- Total mass of `affineGaussianCoupling c m₁ S₁ m₂ S₂` for `0 ≤ c`. -/
@[simp]
theorem totalMass_affineGaussianCoupling {c : ℝ} (hc : 0 ≤ c) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : totalMass (affineGaussianCoupling c m₁ S₁ m₂ S₂) = c := by
  rw [← totalMass_fst, fst_affineGaussianCoupling, totalMass_unbalancedGaussian hc]

/-- Exact quadratic transport cost of `affineGaussianCoupling` (`0 ≤ c`, `S₁.PosDef`,
`S₂.PosSemidef`). -/
theorem integral_norm_sub_sq_affineGaussianCoupling {c : ℝ} (hc : 0 ≤ c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    (∫ z, ‖z.2 - z.1‖ ^ 2 ∂affineGaussianCoupling c m₁ S₁ m₂ S₂) =
      c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  have hm : Measurable fun x ↦ (x, TauCeti.Probability.affineGeometricMean S₁ S₂ m₁ m₂ x) :=
    measurable_id.prodMk (TauCeti.Probability.measurable_affineGeometricMean S₁ S₂ m₁ m₂)
  rw [affineGaussianCoupling_def, integral_map hm.aemeasurable (by fun_prop),
    unbalancedGaussian_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc]
  dsimp only
  rw [integral_congr_ae (.of_forall fun x ↦ congrArg (· ^ 2) (norm_sub_rev _ x)),
    TauCeti.Probability.integral_norm_sub_affineGeometricMean_sq hS₁ hS₂ m₁ m₂]

/-- Moment-constrained unbalanced coupling class: finite-second-moment plans `p` of mass `c` whose
normalized marginals have means `m₁, m₂` and covariances `S₁, S₂`. -/
def uotMomentCouplingSet (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  {p | HasFiniteSecondMoment p ∧ totalMass p = c ∧
    (∫ x, x ∂normalizeMeasure p.fst) = m₁ ∧ TauCeti.covMatrix (normalizeMeasure p.fst) = S₁ ∧
    (∫ y, y ∂normalizeMeasure p.snd) = m₂ ∧ TauCeti.covMatrix (normalizeMeasure p.snd) = S₂}

/-- Definitional unfolding of `uotMomentCouplingSet`. -/
theorem uotMomentCouplingSet_def (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : uotMomentCouplingSet c m₁ S₁ m₂ S₂ =
      {p | HasFiniteSecondMoment p ∧ totalMass p = c ∧
        (∫ x, x ∂normalizeMeasure p.fst) = m₁ ∧
        TauCeti.covMatrix (normalizeMeasure p.fst) = S₁ ∧
        (∫ y, y ∂normalizeMeasure p.snd) = m₂ ∧
        TauCeti.covMatrix (normalizeMeasure p.snd) = S₂} := by
  rfl

@[simp]
theorem mem_uotMomentCouplingSet_iff {c : ℝ} {m₁ : EuclideanSpace ℝ (Fin d)}
    {S₁ : Matrix (Fin d) (Fin d) ℝ} {m₂ : EuclideanSpace ℝ (Fin d)}
    {S₂ : Matrix (Fin d) (Fin d) ℝ}
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    p ∈ uotMomentCouplingSet c m₁ S₁ m₂ S₂ ↔ HasFiniteSecondMoment p ∧ totalMass p = c ∧
      (∫ x, x ∂normalizeMeasure p.fst) = m₁ ∧ TauCeti.covMatrix (normalizeMeasure p.fst) = S₁ ∧
      (∫ y, y ∂normalizeMeasure p.snd) = m₂ ∧
      TauCeti.covMatrix (normalizeMeasure p.snd) = S₂ := by
  rfl

/-- Pointwise Gelbrich-scaled quadratic transport lower bound for every coupling
`p ∈ uotMomentCouplingSet c m₁ S₁ m₂ S₂` (`0 < c`, no positive-definiteness assumption). -/
theorem transport_cost_ge_of_mem_uotMomentCouplingSet {c : ℝ} (hc : 0 < c)
    {m₁ : EuclideanSpace ℝ (Fin d)} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    {m₂ : EuclideanSpace ℝ (Fin d)} {S₂ : Matrix (Fin d) (Fin d) ℝ}
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : p ∈ uotMomentCouplingSet c m₁ S₁ m₂ S₂) :
    c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p := by
  rcases mem_uotMomentCouplingSet_iff.mp hp with ⟨hfin, hmass, hm₁, hS₁, hm₂, hS₂⟩
  have := hfin.isFiniteMeasure; have := hfin.fst.isFiniteMeasure; have := hfin.snd.isFiniteMeasure
  have : IsProbabilityMeasure (normalizeMeasure p) :=
    isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  have : IsProbabilityMeasure (normalizeMeasure p.fst) :=
    isProbabilityMeasure_normalizeMeasure (by rwa [totalMass_fst, hmass])
  have : IsProbabilityMeasure (normalizeMeasure p.snd) :=
    isProbabilityMeasure_normalizeMeasure (by rwa [totalMass_snd, hmass])
  have hgel := MeasureTheory.gelbrich_le_integral_norm_sub_sq
    (⟨(normalizeMeasure_fst p).symm, (normalizeMeasure_snd p).symm⟩ :
      TauCeti.IsCoupling (normalizeMeasure p) (normalizeMeasure p.fst) (normalizeMeasure p.snd))
    (memLp_two_normalizeMeasure hfin.fst.memLp_two)
    (memLp_two_normalizeMeasure hfin.snd.memLp_two)
  have hrev : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂normalizeMeasure p) =
      ∫ z, ‖z.2 - z.1‖ ^ 2 ∂normalizeMeasure p :=
    integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  rw [hm₁, hm₂, hS₁, hS₂, hrev] at hgel
  rw [show p = ENNReal.ofReal c • normalizeMeasure p by
      rw [← hmass, ofReal_smul_normalizeMeasure],
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc.le]
  exact mul_le_mul_of_nonneg_left hgel hc.le

/-- Nonemptiness of `uotMomentCouplingSet c m₁ S₁ m₂ S₂` (`0 < c`, PSD `S₁, S₂`). -/
theorem nonempty_uotMomentCouplingSet {c : ℝ} (hc : 0 < c) (m₁ : EuclideanSpace ℝ (Fin d))
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosSemidef) (m₂ : EuclideanSpace ℝ (Fin d))
    {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    (uotMomentCouplingSet c m₁ S₁ m₂ S₂).Nonempty := by
  let P := (multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)
  have hP_fin : HasFiniteSecondMoment P := ⟨inferInstance, MemLp.mono'
    (((hasFiniteSecondMoment_multivariateGaussian m₁ S₁).memLp_two.comp_measurePreserving
        measurePreserving_fst).norm.add
      ((hasFiniteSecondMoment_multivariateGaussian m₂ S₂).memLp_two.comp_measurePreserving
        measurePreserving_snd).norm)
    aestronglyMeasurable_id (.of_forall fun z ↦ by
      dsimp only [id_eq, Pi.add_apply]; rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg z.2))
        (le_add_of_nonneg_left (norm_nonneg z.1)))⟩
  have hfst : (ENNReal.ofReal c • P).fst = unbalancedGaussian c m₁ S₁ := by
    rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, ← Measure.fst,
      Measure.fst_prod, unbalancedGaussian_def]
  have hsnd : (ENNReal.ofReal c • P).snd = unbalancedGaussian c m₂ S₂ := by
    rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable, ← Measure.snd,
      Measure.snd_prod, unbalancedGaussian_def]
  refine ⟨ENNReal.ofReal c • P, mem_uotMomentCouplingSet_iff.mpr ⟨hP_fin.smul_ofReal c,
    by rw [totalMass_ofReal_smul hc.le, totalMass_prob, mul_one],
    by rw [hfst, normalizeMeasure_unbalancedGaussian hc]; exact integral_id_multivariateGaussian,
    by rw [hfst, normalizeMeasure_unbalancedGaussian hc]
       exact TauCeti.Probability.covMatrix_multivariateGaussian m₁ hS₁,
    by rw [hsnd, normalizeMeasure_unbalancedGaussian hc]; exact integral_id_multivariateGaussian,
    by rw [hsnd, normalizeMeasure_unbalancedGaussian hc]
       exact TauCeti.Probability.covMatrix_multivariateGaussian m₂ hS₂⟩⟩

/-- Infimum form of the Gelbrich-scaled quadratic transport lower bound over
`uotMomentCouplingSet` (`0 < c`, PSD `S₁, S₂`). -/
theorem le_sInf_transport_cost_uotMomentCouplingSet {c : ℝ} (hc : 0 < c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosSemidef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ≤
      sInf ((fun p ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) '' uotMomentCouplingSet c m₁ S₁ m₂ S₂) := by
  refine le_csInf ((nonempty_uotMomentCouplingSet hc m₁ hS₁ m₂ hS₂).image _) ?_
  rintro _ ⟨p, hp, rfl⟩; exact transport_cost_ge_of_mem_uotMomentCouplingSet hc hp

/-- Membership of `affineGaussianCoupling` in `uotMomentCouplingSet` (`0 < c`, `S₁.PosDef`,
`S₂.PosSemidef`). -/
theorem affineGaussianCoupling_mem_uotMomentCouplingSet {c : ℝ} (hc : 0 < c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    affineGaussianCoupling c m₁ S₁ m₂ S₂ ∈ uotMomentCouplingSet c m₁ S₁ m₂ S₂ :=
  mem_uotMomentCouplingSet_iff.mpr ⟨hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂,
    totalMass_affineGaussianCoupling hc.le m₁ S₁ m₂ S₂,
    by rw [fst_affineGaussianCoupling, normalizeMeasure_unbalancedGaussian hc]
       exact integral_id_multivariateGaussian,
    by rw [fst_affineGaussianCoupling, normalizeMeasure_unbalancedGaussian hc]
       exact TauCeti.Probability.covMatrix_multivariateGaussian m₁ hS₁.posSemidef,
    by rw [snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂, normalizeMeasure_unbalancedGaussian hc]
       exact integral_id_multivariateGaussian,
    by rw [snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂, normalizeMeasure_unbalancedGaussian hc]
       exact TauCeti.Probability.covMatrix_multivariateGaussian m₂ hS₂⟩

/-- Exact attainment of the quadratic transport lower bound over `uotMomentCouplingSet`. -/
theorem isLeast_transport_cost_uotMomentCouplingSet {c : ℝ} (hc : 0 < c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    IsLeast ((fun p ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) '' uotMomentCouplingSet c m₁ S₁ m₂ S₂)
      (c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) :=
  ⟨⟨affineGaussianCoupling c m₁ S₁ m₂ S₂,
    affineGaussianCoupling_mem_uotMomentCouplingSet hc m₁ hS₁ m₂ hS₂,
    integral_norm_sub_sq_affineGaussianCoupling hc.le m₁ hS₁ m₂ hS₂⟩,
   by rintro _ ⟨p, hp, rfl⟩; exact transport_cost_ge_of_mem_uotMomentCouplingSet hc hp⟩

/-- Exact infimum transport cost over `uotMomentCouplingSet`. -/
theorem sInf_transport_cost_uotMomentCouplingSet {c : ℝ} (hc : 0 < c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    sInf ((fun p ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) '' uotMomentCouplingSet c m₁ S₁ m₂ S₂) =
      c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ :=
  (isLeast_transport_cost_uotMomentCouplingSet hc m₁ hS₁ m₂ hS₂).csInf_eq

/-- Exact attainment of the quadratic transport infimum among all finite-second-moment couplings
with marginals `unbalancedGaussian c m₁ S₁` and `unbalancedGaussian c m₂ S₂`. -/
theorem isLeast_transport_cost_gaussian_marginals {c : ℝ} (hc : 0 < c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    IsLeast ((fun p ↦ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) '' {p | HasFiniteSecondMoment p ∧
        p.fst = unbalancedGaussian c m₁ S₁ ∧ p.snd = unbalancedGaussian c m₂ S₂})
      (c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  refine ⟨⟨affineGaussianCoupling c m₁ S₁ m₂ S₂,
    ⟨hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂,
      fst_affineGaussianCoupling c m₁ S₁ m₂ S₂, snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂⟩,
    integral_norm_sub_sq_affineGaussianCoupling hc.le m₁ hS₁ m₂ hS₂⟩, ?_⟩
  rintro _ ⟨p, ⟨hp, hfst, hsnd⟩, rfl⟩
  refine transport_cost_ge_of_mem_uotMomentCouplingSet hc (mem_uotMomentCouplingSet_iff.mpr
    ⟨hp, by rw [← totalMass_fst, hfst, totalMass_unbalancedGaussian hc.le],
      by rw [hfst, normalizeMeasure_unbalancedGaussian hc]
         exact integral_id_multivariateGaussian,
      by rw [hfst, normalizeMeasure_unbalancedGaussian hc]
         exact TauCeti.Probability.covMatrix_multivariateGaussian m₁ hS₁.posSemidef,
      by rw [hsnd, normalizeMeasure_unbalancedGaussian hc]
         exact integral_id_multivariateGaussian,
      by rw [hsnd, normalizeMeasure_unbalancedGaussian hc]
         exact TauCeti.Probability.covMatrix_multivariateGaussian m₂ hS₂⟩)

end AffineBuresAndTransportBound

/-! ### 2. Gaussian relative-entropy minimization and Gaussian plan optimality -/

section GaussianOptimality
variable {d : ℕ}

/-- Differential-entropy representation of unbalanced Gaussian relative entropy in `EReal`:
`klDiv p (unbalancedGaussian c' m' S')` splits into `-c * diffEntropyEuclidean` on
`normalizeMeasure p` plus a constant depending only on `(c, c', m, m', S, S')`. -/
theorem klDiv_unbalancedGaussian_eq_sub_diffEntropyEuclidean
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : HasFiniteSecondMoment p)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hmass : totalMass p = c) (hm : ∫ x, x ∂normalizeMeasure p = m)
    (hcov : TauCeti.covMatrix (normalizeMeasure p) = S)
    (m' : EuclideanSpace ℝ (Fin d)) {S' : Matrix (Fin d) (Fin d) ℝ} (hS' : S'.PosDef) :
    (klDiv p (unbalancedGaussian c' m' S') : EReal) =
      -((c : EReal) * diffEntropyEuclidean (normalizeMeasure p)) +
        ((c * 2⁻¹ * ((S'⁻¹ * S).trace + ⟪m - m', S'⁻¹.toEuclideanLin (m - m')⟫ +
            (d : ℝ) * Real.log (2 * Real.pi) + Real.log S'.det) +
          massKLTerm c' c : ℝ) : EReal) := by
  have := hp.isFiniteMeasure; let P := normalizeMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  have hP : MemLp id 2 P := memLp_two_normalizeMeasure hp.memLp_two
  have hscale := klDiv_eq_smul_klDiv_normalizeMeasure_add p (multivariateGaussian m' S') hc'
  rw [← unbalancedGaussian_def, hmass] at hscale
  have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add hP m' hS'
  have hquad := integral_inner_toEuclideanLin_sub_eq_trace_add hP hS'.inv.isHermitian m'
  rw [hm, hcov] at hquad; simp only [Fintype.card_fin] at hbridge; rw [hquad] at hbridge
  set q : ℝ := 2⁻¹ * ((S'⁻¹ * S).trace + ⟪m - m', S'⁻¹.toEuclideanLin (m - m')⟫) +
    2⁻¹ * ((d : ℝ) * Real.log (2 * Real.pi) + Real.log S'.det)
  rw [show c * 2⁻¹ * ((S'⁻¹ * S).trace + ⟪m - m', S'⁻¹.toEuclideanLin (m - m')⟫ +
        (d : ℝ) * Real.log (2 * Real.pi) + Real.log S'.det) + massKLTerm c' c =
      c * q + massKLTerm c' c by dsimp only [q]; ring, hscale, EReal.coe_ennreal_add,
    EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc.le, EReal.coe_ennreal_ofReal,
    max_eq_left (massKLTerm_nonneg hc' hc.le), hbridge]
  rcases eq_bot_or_bot_lt (diffEntropyEuclidean P) with hbot | hbot_lt
  · rw [hbot, EReal.neg_bot, EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe,
      EReal.coe_mul_bot_of_pos hc, EReal.neg_bot, EReal.top_add_coe]
  · lift diffEntropyEuclidean P to ℝ using ⟨diffEntropyEuclidean_ne_top_of_memLp_two hP,
      hbot_lt.ne'⟩ with hval hval_eq
    change ((c : ℝ) : EReal) * (-(hval : EReal) + (q : EReal)) + (massKLTerm c' c : EReal) =
      -(((c : ℝ) : EReal) * diffEntropyEuclidean P) + ((c * q + massKLTerm c' c : ℝ) : EReal)
    rw [← hval_eq]; simp only [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul]; congr 1; ring

/-- Among finite-second-moment measures `p` of mass `c > 0`, mean `m`, and positive-definite
covariance `S`, `unbalancedGaussian c m S` minimizes `klDiv · (unbalancedGaussian c' m' S')`. -/
theorem gaussian_minimizes_kl {p : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ (Fin d)) {S S' : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS' : S'.PosDef) (hmass : totalMass p = c)
    (hm : ∫ x, x ∂normalizeMeasure p = m) (hcov : TauCeti.covMatrix (normalizeMeasure p) = S) :
    klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') ≤
      klDiv p (unbalancedGaussian c' m' S') := by
  have := hp.isFiniteMeasure
  have : IsProbabilityMeasure (normalizeMeasure p) :=
    isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  have hP : MemLp id 2 (normalizeMeasure p) := memLp_two_normalizeMeasure hp.memLp_two
  have hent := diffEntropyEuclidean_le_diffEntropyEuclidean_multivariateGaussian hP m
  rw [hcov] at hent
  have hmul : (c : EReal) * diffEntropyEuclidean (normalizeMeasure p) ≤
      (c : EReal) * diffEntropyEuclidean (multivariateGaussian m S) :=
    mul_le_mul_of_nonneg_left hent (EReal.coe_nonneg.mpr hc.le)
  have h1 := klDiv_unbalancedGaussian_eq_sub_diffEntropyEuclidean hp hc hc' hmass hm hcov m' hS'
  have hmG : ∫ x, x ∂normalizeMeasure (unbalancedGaussian c m S) = m := by
    rw [normalizeMeasure_unbalancedGaussian hc]; exact integral_id_multivariateGaussian
  have hcovG : TauCeti.covMatrix (normalizeMeasure (unbalancedGaussian c m S)) = S := by
    rw [normalizeMeasure_unbalancedGaussian hc]
    exact TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef
  have h2 := klDiv_unbalancedGaussian_eq_sub_diffEntropyEuclidean
    (hasFiniteSecondMoment_unbalancedGaussian c m S) hc hc'
    (totalMass_unbalancedGaussian hc.le m S) hmG hcovG m' hS'
  rw [normalizeMeasure_unbalancedGaussian hc] at h2
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, h2, h1]
  exact add_le_add_left (EReal.neg_le_neg_iff.mpr hmul) _

/-- Moment-matched deterministic affine Gaussian transport plan associated to a plan `p`
on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def momentMatchedAffineGaussianPlan
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  affineGaussianCoupling (totalMass p)
    (∫ x, x ∂normalizeMeasure p.fst) (TauCeti.covMatrix (normalizeMeasure p.fst))
    (∫ y, y ∂normalizeMeasure p.snd) (TauCeti.covMatrix (normalizeMeasure p.snd))

/-- Definitional unfolding of `momentMatchedAffineGaussianPlan`. -/
theorem momentMatchedAffineGaussianPlan_def
    (p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    momentMatchedAffineGaussianPlan p = affineGaussianCoupling (totalMass p)
      (∫ x, x ∂normalizeMeasure p.fst) (TauCeti.covMatrix (normalizeMeasure p.fst))
      (∫ y, y ∂normalizeMeasure p.snd) (TauCeti.covMatrix (normalizeMeasure p.snd)) := by rfl

@[simp]
theorem momentMatchedAffineGaussianPlan_zero :
    momentMatchedAffineGaussianPlan
      (0 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [momentMatchedAffineGaussianPlan_def, totalMass_zero, affineGaussianCoupling_zero]

/-- `momentMatchedAffineGaussianPlan` fixes every `affineGaussianCoupling` (`0 ≤ c`, `S₁.PosDef`,
`S₂.PosSemidef`). -/
theorem momentMatchedAffineGaussianPlan_affineGaussianCoupling {c : ℝ} (hc : 0 ≤ c)
    (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosSemidef) :
    momentMatchedAffineGaussianPlan (affineGaussianCoupling c m₁ S₁ m₂ S₂) =
      affineGaussianCoupling c m₁ S₁ m₂ S₂ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rcases (mem_uotMomentCouplingSet_iff.mp
      (affineGaussianCoupling_mem_uotMomentCouplingSet hc_pos m₁ hS₁ m₂ hS₂)) with
      ⟨_, hmass, hm₁, hcov₁, hm₂, hcov₂⟩
    rw [momentMatchedAffineGaussianPlan_def, hmass, hm₁, hcov₁, hm₂, hcov₂]

/-- Parameterized optimality of `affineGaussianCoupling` for `uotObjective` over
`uotMomentCouplingSet c m₁ S₁ m₂ S₂` (`0 < c`, `S₁.PosDef`, `S₂.PosDef`, `0 ≤ γ`). -/
theorem uotObjective_affineGaussianCoupling_le (ref : ReferenceGaussianPair d)
    {γ : ℝ} (_hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c)
    {m₁ : EuclideanSpace ℝ (Fin d)} {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef)
    {m₂ : EuclideanSpace ℝ (Fin d)} {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosDef)
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : p ∈ uotMomentCouplingSet c m₁ S₁ m₂ S₂) :
    uotObjective ref γ (affineGaussianCoupling c m₁ S₁ m₂ S₂) ≤ uotObjective ref γ p := by
  rcases mem_uotMomentCouplingSet_iff.mp hp with ⟨hfin, hmass, hm₁, hcov₁, hm₂, hcov₂⟩
  have hcost_le : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)
        ∂affineGaussianCoupling c m₁ S₁ m₂ S₂) ≤ ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂p := by
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂).integrable_norm_sub_sq
        (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hfin.integrable_norm_sub_sq
        (.of_forall fun _ ↦ sq_nonneg _),
      integral_norm_sub_sq_affineGaussianCoupling hc.le m₁ hS₁ m₂ hS₂.posSemidef]
    exact ENNReal.ofReal_le_ofReal (transport_cost_ge_of_mem_uotMomentCouplingSet hc hp)
  have hkl₁ : klDiv (affineGaussianCoupling c m₁ S₁ m₂ S₂).fst ref.α ≤ klDiv p.fst ref.α := by
    rw [fst_affineGaussianCoupling, ReferenceGaussianPair.α_def]
    exact gaussian_minimizes_kl hfin.fst hc ref.hcα m₁ ref.mα hS₁ ref.hcovα
      (by rw [totalMass_fst, hmass]) hm₁ hcov₁
  have hkl₂ : klDiv (affineGaussianCoupling c m₁ S₁ m₂ S₂).snd ref.β ≤ klDiv p.snd ref.β := by
    rw [snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂.posSemidef, ReferenceGaussianPair.β_def]
    exact gaussian_minimizes_kl hfin.snd hc ref.hcβ m₂ ref.mβ hS₂ ref.hcovβ
      (by rw [totalMass_snd, hmass]) hm₂ hcov₂
  rw [uotObjective_def, uotObjective_def]
  exact add_le_add (add_le_add hcost_le (mul_le_mul_right hkl₁ _)) (mul_le_mul_right hkl₂ _)

/-- Finite UOT objective value at positive total mass and positive marginal penalty `γ` forces
finite marginal KL divergences and positive-definite normalized marginal covariances. -/
theorem posDef_marginals_of_uotObjective_ne_top (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 < γ) {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) (hc : 0 < totalMass p) (hfin : uotObjective ref γ p ≠ ⊤) :
    klDiv p.fst ref.α ≠ ⊤ ∧ klDiv p.snd ref.β ≠ ⊤ ∧
      (TauCeti.covMatrix (normalizeMeasure p.fst)).PosDef ∧
      (TauCeti.covMatrix (normalizeMeasure p.snd)).PosDef := by
  have hγ0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  rw [uotObjective_def] at hfin
  obtain ⟨h12, h3⟩ := ENNReal.add_ne_top.mp hfin; obtain ⟨_, h2⟩ := ENNReal.add_ne_top.mp h12
  exact ⟨fun ht ↦ h2 (by rw [ht, ENNReal.mul_top hγ0]),
    fun ht ↦ h3 (by rw [ht, ENNReal.mul_top hγ0]),
    posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top hp.fst (by rwa [totalMass_fst]) ref.hcα
      ref.hcovα (by rw [← ReferenceGaussianPair.α_def]; exact fun ht ↦ h2 (by
        rw [ht, ENNReal.mul_top hγ0])),
    posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top hp.snd (by rwa [totalMass_snd]) ref.hcβ
      ref.hcovβ (by rw [← ReferenceGaussianPair.β_def]; exact fun ht ↦ h3 (by
        rw [ht, ENNReal.mul_top hγ0]))⟩

/-- **Unconditional Gaussian optimality for UOT**: for *every* finite-second-moment transport plan
`p` and `0 < γ`, `momentMatchedAffineGaussianPlan p` achieves less or equal `uotObjective`. -/
theorem uotObjective_momentMatchedAffineGaussianPlan_le (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 < γ) {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) :
    uotObjective ref γ (momentMatchedAffineGaussianPlan p) ≤ uotObjective ref γ p := by
  have := hp.isFiniteMeasure
  rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm; subst hp0; simp
  · by_cases htop : uotObjective ref γ p = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨_, _, hS₁, hS₂⟩ := posDef_marginals_of_uotObjective_ne_top ref hγ hp hc htop
      rw [momentMatchedAffineGaussianPlan_def]
      exact uotObjective_affineGaussianCoupling_le ref hγ.le hc hS₁ hS₂
        (mem_uotMomentCouplingSet_iff.mpr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)

/-- Equality characterization in `uotObjective_momentMatchedAffineGaussianPlan_le` when
`0 < totalMass p`, `0 < γ`, and `uotObjective ref γ p ≠ ⊤`. -/
theorem uotObjective_eq_momentMatchedAffineGaussianPlan_iff (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 < γ) {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) (hc : 0 < totalMass p) (hfin : uotObjective ref γ p ≠ ⊤) :
    uotObjective ref γ p = uotObjective ref γ (momentMatchedAffineGaussianPlan p) ↔
      p.fst = unbalancedGaussian (totalMass p) (∫ x, x ∂normalizeMeasure p.fst)
          (TauCeti.covMatrix (normalizeMeasure p.fst)) ∧
        p.snd = unbalancedGaussian (totalMass p) (∫ y, y ∂normalizeMeasure p.snd)
          (TauCeti.covMatrix (normalizeMeasure p.snd)) ∧
        (∫ z, ‖z.2 - z.1‖ ^ 2 ∂p) = totalMass p * TauCeti.gaussianWassersteinSq
          (∫ x, x ∂normalizeMeasure p.fst) (∫ y, y ∂normalizeMeasure p.snd)
          (TauCeti.covMatrix (normalizeMeasure p.fst))
          (TauCeti.covMatrix (normalizeMeasure p.snd)) := by
  set c := totalMass p; set m₁ := ∫ x, x ∂normalizeMeasure p.fst
  set S₁ := TauCeti.covMatrix (normalizeMeasure p.fst); set m₂ := ∫ y, y ∂normalizeMeasure p.snd
  set S₂ := TauCeti.covMatrix (normalizeMeasure p.snd)
  have hpG_eq : momentMatchedAffineGaussianPlan p = affineGaussianCoupling c m₁ S₁ m₂ S₂ := rfl
  obtain ⟨hkl₁_fin, hkl₂_fin, hS₁, hS₂⟩ :=
    posDef_marginals_of_uotObjective_ne_top ref hγ hp hc hfin
  have hpG_fin : uotObjective ref γ (affineGaussianCoupling c m₁ S₁ m₂ S₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hpG_eq ▸ uotObjective_momentMatchedAffineGaussianPlan_le ref hγ hp)
  have hpG_fst : (affineGaussianCoupling c m₁ S₁ m₂ S₂).fst = unbalancedGaussian c m₁ S₁ :=
    fst_affineGaussianCoupling c m₁ S₁ m₂ S₂
  have hpG_snd : (affineGaussianCoupling c m₁ S₁ m₂ S₂).snd = unbalancedGaussian c m₂ S₂ :=
    snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂.posSemidef
  have hpG_cost : (∫ z, ‖z.2 - z.1‖ ^ 2 ∂affineGaussianCoupling c m₁ S₁ m₂ S₂) =
      c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ :=
    integral_norm_sub_sq_affineGaussianCoupling hc.le m₁ hS₁ m₂ hS₂.posSemidef
  have hcost_ge : c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂p :=
    transport_cost_ge_of_mem_uotMomentCouplingSet hc
      (mem_uotMomentCouplingSet_iff.mpr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩)
  have hkl₁_le : klDiv (unbalancedGaussian c m₁ S₁) ref.α ≤ klDiv p.fst ref.α := by
    simpa only [totalMass_fst, ReferenceGaussianPair.α_def] using
      klDiv_unbalancedGaussian_covMatrix_le_klDiv hp.fst ref.hcα ref.mα ref.hcovα
  have hkl₂_le : klDiv (unbalancedGaussian c m₂ S₂) ref.β ≤ klDiv p.snd ref.β := by
    simpa only [totalMass_snd, ReferenceGaussianPair.β_def] using
      klDiv_unbalancedGaussian_covMatrix_le_klDiv hp.snd ref.hcβ ref.mβ ref.hcovβ
  have hkl₁_toReal_le := ENNReal.toReal_mono hkl₁_fin hkl₁_le
  have hkl₂_toReal_le := ENNReal.toReal_mono hkl₂_fin hkl₂_le
  rw [hpG_eq]; constructor
  · intro heq
    have htr := congrArg ENNReal.toReal heq
    rw [toReal_uotObjective ref hγ.le hp hfin, toReal_uotObjective ref hγ.le
      (hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂) hpG_fin,
      hpG_fst, hpG_snd, hpG_cost] at htr
    have hkl₁_eq := (ENNReal.toReal_eq_toReal_iff' hkl₁_fin
      (ne_top_of_le_ne_top hkl₁_fin hkl₁_le)).mp (by nlinarith)
    have hkl₂_eq := (ENNReal.toReal_eq_toReal_iff' hkl₂_fin
      (ne_top_of_le_ne_top hkl₂_fin hkl₂_le)).mp (by nlinarith)
    refine ⟨?_, ?_, by nlinarith⟩
    · have hiff := klDiv_eq_klDiv_unbalancedGaussian_covMatrix_iff hp.fst ref.hcα ref.hcovα
        (by rwa [← ReferenceGaussianPair.α_def])
      rw [← ReferenceGaussianPair.α_def, totalMass_fst] at hiff; exact hiff.mp hkl₁_eq
    · have hiff := klDiv_eq_klDiv_unbalancedGaussian_covMatrix_iff hp.snd ref.hcβ ref.hcovβ
        (by rwa [← ReferenceGaussianPair.β_def])
      rw [← ReferenceGaussianPair.β_def, totalMass_snd] at hiff; exact hiff.mp hkl₂_eq
  · rintro ⟨hfst_eq, hsnd_eq, hcost_eq⟩
    rw [← ENNReal.toReal_eq_toReal_iff' hfin hpG_fin, toReal_uotObjective ref hγ.le hp hfin,
      toReal_uotObjective ref hγ.le (hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂)
        hpG_fin, hpG_fst, hpG_snd, hpG_cost, hcost_eq, hfst_eq, hsnd_eq]

end GaussianOptimality

end Papers.arxiv_2605_04246
