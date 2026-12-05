module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.KullbackLeibler.Projection
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Disintegration and Even Sinkhorn Iteration

This module formalizes the finite-horizon Gaussian disintegrations and the even Sinkhorn
projection step from Section 3 of Daran Xu and Amirhossein Taghvaei, *"Causal Optimal Coupling
for Gaussian Input-Output Distributional Data"* (`arXiv:2604.01406v1`), using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.01406».volumePreserving_sumEquivProd`,
  `Papers.«arxiv-2604.01406».jointGaussianMeasure`: joint Gaussian measure on
  `EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)`, marginal laws, and mutual absolute
  continuity when covariance is positive definite.
* `Papers.«arxiv-2604.01406».posDef_submatrix_inl`,
  `Papers.«arxiv-2604.01406».posDef_submatrix_inr`,
  `Papers.«arxiv-2604.01406».posDef_gaussianCondCov`,
  `Papers.«arxiv-2604.01406».det_eq_mul_det_gaussianCondCov`,
  `Papers.«arxiv-2604.01406».multivariateGaussianPDFReal_eq_mul_gaussianCond`: two-block Schur
  complement positive definiteness, determinant factorization, and density factorization.
* `Papers.«arxiv-2604.01406».MarginalCondGaussian`,
  `Papers.«arxiv-2604.01406».marginalCondOfGaussian`,
  `Papers.«arxiv-2604.01406».condDistrib_eval_marginalCondOfGaussian`,
  `Papers.«arxiv-2604.01406».multivariateGaussianPDFReal_eq_prod_marginalCond`: temporal
  disintegration of a nondegenerate marginal Gaussian and sequential density factorization.
* `Papers.«arxiv-2604.01406».JointUGivenYGaussian`,
  `Papers.«arxiv-2604.01406».jointUGivenYOfGaussian`,
  `Papers.«arxiv-2604.01406».gaussianOfJointUGivenY`: mutual-inverse `(U | Y, Y)` parametrization of
  a nondegenerate joint Gaussian distribution.
* `Papers.«arxiv-2604.01406».evenSinkhornParams`,
  `Papers.«arxiv-2604.01406».evenSinkhornMeasure`,
  `Papers.«arxiv-2604.01406».primal_even_iteration_eq_fitLaw`,
  `Papers.«arxiv-2604.01406».primal_even_iteration_snd`,
  `Papers.«arxiv-2604.01406».primal_even_iteration_pythagorean`,
  `Papers.«arxiv-2604.01406».primal_even_iteration_le`,
  `Papers.«arxiv-2604.01406».primal_even_iteration_eq_iff`,
  `Papers.«arxiv-2604.01406».primal_even_iteration_unique`: explicit solution, Pythagorean
  identity, and unique optimality for the even Sinkhorn projection step.

## Source correspondence

* Section 3 of `arXiv:2604.01406v1`: temporal marginal disintegration (`MarginalCondGaussian`,
  `marginalCondOfGaussian`, `condDistrib_eval_marginalCondOfGaussian`,
  `multivariateGaussianPDFReal_eq_prod_marginalCond`), `U`-given-`Y` joint parametrization
  (`JointUGivenYGaussian`, `jointUGivenYOfGaussian`, `gaussianOfJointUGivenY`), and the even
  Sinkhorn iteration (`evenSinkhornMeasure`, `primal_even_iteration_eq_fitLaw`,
  `primal_even_iteration_snd`, `primal_even_iteration_pythagorean`, `primal_even_iteration_le`,
  `primal_even_iteration_eq_iff`, `primal_even_iteration_unique`).

## Formalization notes

* In Section 3 of `arXiv:2604.01406v1`, the displayed even-iteration theorem prints the updated
  `Y`-marginal parameters with superscript `γ` (`m^π_y = m^γ`, `Σ^π_y = Σ^γ`) rather than the
  prescribed target marginal `ν` (`m^π_y = m^ν`, `Σ^π_y = Σ^ν`). Here `evenSinkhornParams` uses the
  target parameters `meanY := mν` and `covY := Sν` required by the constraint `π.snd = ν`.
-/

public section

namespace Papers.arxiv_2604_01406

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section JointGaussian

private lemma sumEquivProd_fst_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (EuclideanSpace.sumEquivProd x).1 = WithLp.toLp 2 (fun i ↦ x (Sum.inl i)) := by
  ext i; rfl

private lemma sumEquivProd_snd_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (EuclideanSpace.sumEquivProd x).2 = WithLp.toLp 2 (fun j ↦ x (Sum.inr j)) := by
  ext j; rfl

/-- The coordinate splitting `EuclideanSpace.sumEquivProd` preserves Lebesgue volume. -/
theorem volumePreserving_sumEquivProd {ι κ : Type*} [Fintype ι] [Fintype κ] :
    MeasurePreserving (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ))
      volume volume :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ι ⊕ κ ↦ ℝ)).measurePreserving

/-- A joint multivariate Gaussian measure on `EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)`,
obtained by pushing `multivariateGaussian m S` along `EuclideanSpace.sumEquivProd`. -/
@[expose] noncomputable def jointGaussianMeasure {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ) :
    Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)) :=
  (multivariateGaussian m S).map EuclideanSpace.sumEquivProd

/-- Definitional unfolding of `jointGaussianMeasure`. -/
theorem jointGaussianMeasure_def {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ) :
    jointGaussianMeasure m S = (multivariateGaussian m S).map EuclideanSpace.sumEquivProd :=
  rfl

/-- Every `jointGaussianMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureJointGaussianMeasure {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ) :
    IsProbabilityMeasure (jointGaussianMeasure m S) := by
  rw [jointGaussianMeasure_def]
  infer_instance

/-- The first marginal of `jointGaussianMeasure m S` for positive-semidefinite `S`. -/
theorem fst_jointGaussianMeasure {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosSemidef) :
    (jointGaussianMeasure m S).fst =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).1 (S.submatrix Sum.inl Sum.inl) := by
  rw [jointGaussianMeasure_def, Measure.fst_map_prodMk₀ (by fun_prop) (by fun_prop)]
  simpa only [← sumEquivProd_fst_eq] using map_comp_multivariateGaussian m hS Sum.inl

/-- The second marginal of `jointGaussianMeasure m S` for positive-semidefinite `S`. -/
theorem snd_jointGaussianMeasure {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosSemidef) :
    (jointGaussianMeasure m S).snd =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr) := by
  rw [jointGaussianMeasure_def, Measure.snd_map_prodMk₀ (by fun_prop) (by fun_prop)]
  simpa only [← sumEquivProd_snd_eq] using map_comp_multivariateGaussian m hS Sum.inr

/-- Every nondegenerate `jointGaussianMeasure` is absolutely continuous with respect to product
Lebesgue measure. -/
theorem jointGaussianMeasure_absolutelyContinuous_volumeProd {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    jointGaussianMeasure m S ≪ (volume : Measure (EuclideanSpace ℝ (Fin T))).prod volume := by
  rw [jointGaussianMeasure_def, ← Measure.volume_eq_prod,
    ← (volumePreserving_sumEquivProd (ι := Fin T) (κ := Fin T)).map_eq]
  exact (multivariateGaussian_absolutelyContinuous_volume m hS).map (by fun_prop)

/-- Product Lebesgue measure is absolutely continuous with respect to every nondegenerate
`jointGaussianMeasure`. -/
theorem volumeProd_absolutelyContinuous_jointGaussianMeasure {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (volume : Measure (EuclideanSpace ℝ (Fin T))).prod volume ≪ jointGaussianMeasure m S := by
  rw [jointGaussianMeasure_def, ← Measure.volume_eq_prod,
    ← (volumePreserving_sumEquivProd (ι := Fin T) (κ := Fin T)).map_eq]
  exact (volume_absolutelyContinuous_multivariateGaussian m hS).map (by fun_prop)

/-- Any two nondegenerate `jointGaussianMeasure` distributions are mutually absolutely
continuous. -/
theorem jointGaussianMeasure_absolutelyContinuous {T : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S₁ S₂ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    jointGaussianMeasure m₁ S₁ ≪ jointGaussianMeasure m₂ S₂ :=
  (jointGaussianMeasure_absolutelyContinuous_volumeProd m₁ hS₁).trans
    (volumeProd_absolutelyContinuous_jointGaussianMeasure m₂ hS₂)

end JointGaussian

section BlockSchurAndPDF

/-- The upper-left diagonal block of a positive-definite block matrix is positive definite. -/
theorem posDef_submatrix_inl {ι κ : Type*} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    (S.submatrix Sum.inl Sum.inl).PosDef :=
  hS.submatrix Sum.inl_injective

/-- The lower-right diagonal block of a positive-definite block matrix is positive definite. -/
theorem posDef_submatrix_inr {ι κ : Type*} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    (S.submatrix Sum.inr Sum.inr).PosDef :=
  hS.submatrix Sum.inr_injective

/-- The conditional covariance (Schur complement) of a positive-definite block matrix is positive
definite. -/
theorem posDef_gaussianCondCov {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) : S.gaussianCondCov.PosDef :=
  hS.gaussianCondCov

/-- Determinant factorization of a positive-definite block matrix in terms of the lower-right
block and its Schur complement `S.gaussianCondCov`. -/
theorem det_eq_mul_det_gaussianCondCov {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    S.det = (S.submatrix Sum.inr Sum.inr).det * S.gaussianCondCov.det := by
  have hS₂₂ := posDef_submatrix_inr hS
  let _ : Invertible (S.submatrix Sum.inr Sum.inr) := hS₂₂.isUnit.invertible
  have hblk : Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inr Sum.inl) (S.submatrix Sum.inr Sum.inr) = S := by
    ext (i | i) (j | j) <;> rfl
  conv_lhs => rw [← hblk, Matrix.det_fromBlocks₂₂]
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, Matrix.invOf_eq_nonsing_inv]

private lemma continuous_multivariateGaussianPDFReal_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S p.2 := by
  simp only [multivariateGaussianPDFReal_def]
  have hlin : Continuous fun z : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin z :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  have hdiff : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - p.1 := by
    fun_prop
  have hquad : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫ :=
    hdiff.inner (hlin.comp hdiff)
  fun_prop

private lemma continuous_gaussianCondMean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    Continuous (m.gaussianCondMean S) := by
  simp only [funext (EuclideanSpace.gaussianCondMean_def m S)]
  let L := (S.submatrix Sum.inl Sum.inr *
    (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin.toContinuousLinearMap
  have hL : ∀ x₂, (S.submatrix Sum.inl Sum.inr *
      (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
        (x₂ - (EuclideanSpace.sumEquivProd m).2) =
      L (x₂ - (EuclideanSpace.sumEquivProd m).2) := fun _ ↦ rfl
  simp_rw [hL]
  fun_prop

/-- **Two-block Gaussian density factorization**: for `S.PosDef`, the joint Gaussian density
factors everywhere into the second-block marginal density and the conditional density of the
first block given the second. -/
theorem multivariateGaussianPDFReal_eq_mul_gaussianCond {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    multivariateGaussianPDFReal m S x =
      multivariateGaussianPDFReal (EuclideanSpace.sumEquivProd m).2
        (S.submatrix Sum.inr Sum.inr) (EuclideanSpace.sumEquivProd x).2 *
      multivariateGaussianPDFReal (m.gaussianCondMean S (EuclideanSpace.sumEquivProd x).2)
        S.gaussianCondCov (EuclideanSpace.sumEquivProd x).1 := by
  let m₂ := (EuclideanSpace.sumEquivProd m).2
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := posDef_submatrix_inr hS
  have hSc : S.gaussianCondCov.PosDef := posDef_gaussianCondCov hS
  let e : EuclideanSpace ℝ (ι ⊕ κ) ≃ᵐ EuclideanSpace ℝ κ × EuclideanSpace ℝ ι :=
    EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv.trans MeasurableEquiv.prodComm
  have he_mp : MeasurePreserving e volume volume := by
    have hswap : MeasurePreserving
        (MeasurableEquiv.prodComm :
          EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)
        volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact hswap.comp volumePreserving_sumEquivProd
  let p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → ℝ :=
    fun y ↦ multivariateGaussianPDFReal m S (e.symm y)
  let q : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → ℝ :=
    fun y ↦ multivariateGaussianPDFReal m₂ S₂₂ y.1 *
      multivariateGaussianPDFReal (m.gaussianCondMean S y.1) S.gaussianCondCov y.2
  have hp_cont : Continuous p :=
    (continuous_multivariateGaussianPDFReal_pair S).comp
      (continuous_const.prodMk (EuclideanSpace.sumEquivProd.symm.continuous.comp continuous_swap))
  have hq_cont : Continuous q :=
    ((continuous_multivariateGaussianPDFReal_pair S₂₂).comp
        (continuous_const.prodMk continuous_fst)).mul
      ((continuous_multivariateGaussianPDFReal_pair S.gaussianCondCov).comp
        (((continuous_gaussianCondMean m S).comp continuous_fst).prodMk continuous_snd))
  have hmeas_lhs :
      (volume : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)).withDensity
          (fun y ↦ ENNReal.ofReal (p y)) =
        multivariateGaussian m₂ S₂₂ ⊗ₘ m.gaussianCondKernel S := by
    calc (volume : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)).withDensity
          (fun y ↦ ENNReal.ofReal (p y))
        = (volume.map e).withDensity (fun y ↦ multivariateGaussianPDF m S (e.symm y)) := by
          rw [he_mp.map_eq]; simp only [p, multivariateGaussianPDF_def]
      _ = (volume.withDensity (multivariateGaussianPDF m S)).map e :=
          (MeasurableEquiv.map_withDensity e volume (multivariateGaussianPDF m S)).symm
      _ = (multivariateGaussian m S).map
            (fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) := by
          rw [← multivariateGaussian_eq_withDensity hS]; rfl
      _ = multivariateGaussian m₂ S₂₂ ⊗ₘ m.gaussianCondKernel S :=
          EuclideanSpace.map_snd_fst_multivariateGaussian m hS.posSemidef
  have hmeas_rhs :
      (volume : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)).withDensity
          (fun y ↦ ENNReal.ofReal (q y)) =
        multivariateGaussian m₂ S₂₂ ⊗ₘ m.gaussianCondKernel S := by
    ext A hA
    rw [withDensity_apply _ hA, Measure.compProd_apply hA,
      multivariateGaussian_eq_withDensity hS₂₂,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF m₂ S₂₂)
        ((m.gaussianCondKernel S).measurable_kernel_prodMk_left hA),
      Measure.volume_eq_prod, ← lintegral_indicator hA, lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x₂ ↦ ?_
    dsimp only [Pi.mul_apply]
    have hAx₂ : MeasurableSet (Prod.mk x₂ ⁻¹' A) := measurable_prodMk_left hA
    have hmul :
        (fun x₁ : EuclideanSpace ℝ ι ↦
          A.indicator (fun a ↦ ENNReal.ofReal (q a)) (x₂, x₁)) =
        fun x₁ ↦ multivariateGaussianPDF m₂ S₂₂ x₂ *
          (Prod.mk x₂ ⁻¹' A).indicator
            (multivariateGaussianPDF (m.gaussianCondMean S x₂) S.gaussianCondCov) x₁ := by
      funext x₁
      by_cases hmem : (x₂, x₁) ∈ A
      · simp only [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show x₁ ∈ Prod.mk x₂ ⁻¹' A from hmem), q,
          multivariateGaussianPDF_def,
          ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
      · simp only [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (show x₁ ∉ Prod.mk x₂ ⁻¹' A from hmem), mul_zero]
    rw [EuclideanSpace.gaussianCondKernel_apply, multivariateGaussian_eq_withDensity hSc,
      withDensity_apply _ hAx₂, ← lintegral_indicator hAx₂, lintegral_congr (congrFun hmul),
      lintegral_const_mul _ ((measurable_multivariateGaussianPDF _ _).indicator hAx₂)]
  have hpq : p = q := continuous_eq_of_withDensity_ofReal_eq hp_cont hq_cont
    (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
    (fun _ ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
      (multivariateGaussianPDFReal_nonneg _ _ _))
    (hmeas_lhs.trans hmeas_rhs.symm)
  have hx := congrFun hpq (e x)
  dsimp only [p, q] at hx
  rw [e.symm_apply_apply] at hx
  exact hx

end BlockSchurAndPDF

section TemporalDisintegration

/-- Parameters of the temporal disintegration of a nondegenerate marginal Gaussian distribution on
`EuclideanSpace ℝ (Fin T)`, storing at each time `t` the regression gain on `Fin t.val`,
constant offset, and positive conditional variance. -/
@[ext]
structure MarginalCondGaussian (T : ℕ) where
  /-- Linear gain on the past coordinates `s < t`. -/
  gain : (t : Fin T) → Fin t.val → ℝ
  /-- Affine offset at time `t`. -/
  offset : Fin T → ℝ
  /-- Conditional variance at time `t`. -/
  condVar : Fin T → ℝ
  /-- Positivity of the conditional variance at every time `t`. -/
  condVar_pos : ∀ t, 0 < condVar t

private def prefixTargetMap {T : ℕ} (t : Fin T) : Unit ⊕ Fin t.val → Fin T :=
  Sum.elim (fun _ ↦ t) (Fin.castLE t.isLt.le)

private lemma prefixTargetMap_injective {T : ℕ} (t : Fin T) :
    Function.Injective (prefixTargetMap t) := by
  rintro (_ | s₁) (_ | s₂) h
  · rfl
  · simp only [prefixTargetMap, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castLE] at h
    exact absurd s₂.isLt (by omega)
  · simp only [prefixTargetMap, Sum.elim_inr, Sum.elim_inl, Fin.ext_iff, Fin.val_castLE] at h
    exact absurd s₁.isLt (by omega)
  · simp only [prefixTargetMap, Sum.elim_inr, Fin.ext_iff, Fin.val_castLE] at h
    exact congrArg Sum.inr (Fin.ext h)

private def prefixMean {T : ℕ} (m : EuclideanSpace ℝ (Fin T)) (t : Fin T) :
    EuclideanSpace ℝ (Unit ⊕ Fin t.val) :=
  WithLp.toLp 2 fun i ↦ m (prefixTargetMap t i)

private def prefixCov {T : ℕ} (S : Matrix (Fin T) (Fin T) ℝ) (t : Fin T) :
    Matrix (Unit ⊕ Fin t.val) (Unit ⊕ Fin t.val) ℝ :=
  S.submatrix (prefixTargetMap t) (prefixTargetMap t)

private lemma posDef_prefixCov {T : ℕ} {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef)
    (t : Fin T) : (prefixCov S t).PosDef :=
  hS.submatrix (prefixTargetMap_injective t)

/-- Extracts the temporal conditional Gaussian parameters (`gain`, `offset`, `condVar`) of a
nondegenerate Gaussian `multivariateGaussian m S` on `EuclideanSpace ℝ (Fin T)`. -/
noncomputable def marginalCondOfGaussian {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) : MarginalCondGaussian T where
  gain t s :=
    ((prefixCov S t).submatrix Sum.inl Sum.inr *
      ((prefixCov S t).submatrix Sum.inr Sum.inr)⁻¹) () s
  offset t := (prefixMean m t).gaussianCondMean (prefixCov S t) 0 ()
  condVar t := (prefixCov S t).gaussianCondCov () ()
  condVar_pos t := (posDef_prefixCov hS t).gaussianCondCov.diag_pos

private lemma toEuclideanLin_unit_apply {n : ℕ} (A : Matrix Unit (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin w) () = ∑ s : Fin n, A () s * w s := by
  have happly : (A.toEuclideanLin w).ofLp = A.mulVec w.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A w
  change (A.toEuclideanLin w).ofLp () = _
  rw [happly, Matrix.mulVec, dotProduct]

private lemma gaussianCondMean_prefix_apply {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (t : Fin T)
    (w : EuclideanSpace ℝ (Fin t.val)) :
    ((prefixMean m t).gaussianCondMean (prefixCov S t) w) () =
      (∑ s : Fin t.val, (marginalCondOfGaussian m hS).gain t s * w s) +
        (marginalCondOfGaussian m hS).offset t := by
  have hS₂₂ := posDef_submatrix_inr (posDef_prefixCov hS t)
  have h0 : (marginalCondOfGaussian m hS).offset t =
      (EuclideanSpace.sumEquivProd (prefixMean m t)).1 () -
        (((prefixCov S t).submatrix Sum.inl Sum.inr *
          ((prefixCov S t).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (EuclideanSpace.sumEquivProd (prefixMean m t)).2) () := by
    change (prefixMean m t).gaussianCondMean (prefixCov S t) 0 () = _
    rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, PiLp.add_apply, zero_sub, map_neg,
      PiLp.neg_apply, sub_eq_add_neg]
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, PiLp.add_apply, map_sub,
    PiLp.sub_apply, h0, toEuclideanLin_unit_apply]
  have hgain : ∀ s : Fin t.val,
      ((prefixCov S t).submatrix Sum.inl Sum.inr *
        ((prefixCov S t).submatrix Sum.inr Sum.inr)⁻¹) () s =
        (marginalCondOfGaussian m hS).gain t s := fun _ ↦ rfl
  simp_rw [hgain]
  ring

/-- Formula for the affine offset of `marginalCondOfGaussian`. -/
theorem marginalCondOfGaussian_offset {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (t : Fin T) :
    (marginalCondOfGaussian m hS).offset t =
      m t - ∑ s : Fin t.val,
        (marginalCondOfGaussian m hS).gain t s * m (Fin.castLE t.isLt.le s) := by
  have hS₂₂ := posDef_submatrix_inr (posDef_prefixCov hS t)
  change (prefixMean m t).gaussianCondMean (prefixCov S t) 0 () = _
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, PiLp.add_apply, zero_sub, map_neg,
    PiLp.neg_apply, ← sub_eq_add_neg, toEuclideanLin_unit_apply]
  simp [prefixMean, prefixTargetMap, marginalCondOfGaussian]

/-- Formula for the regression gain of `marginalCondOfGaussian`. -/
theorem marginalCondOfGaussian_gain {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (t : Fin T) (s : Fin t.val) :
    (marginalCondOfGaussian m hS).gain t s =
      ((S.submatrix (Sum.elim (fun _ : Unit ↦ t) (Fin.castLE t.isLt.le))
          (Sum.elim (fun _ : Unit ↦ t) (Fin.castLE t.isLt.le))).submatrix Sum.inl Sum.inr *
        ((S.submatrix (Sum.elim (fun _ : Unit ↦ t) (Fin.castLE t.isLt.le))
          (Sum.elim (fun _ : Unit ↦ t) (Fin.castLE t.isLt.le))).submatrix Sum.inr Sum.inr)⁻¹)
          () s := by
  dsimp [marginalCondOfGaussian, prefixCov, prefixTargetMap]

/-- Formula for the conditional variance of `marginalCondOfGaussian`. -/
theorem marginalCondOfGaussian_condVar {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (t : Fin T) :
    (marginalCondOfGaussian m hS).condVar t =
      (S.submatrix (Sum.elim (fun _ : Unit ↦ t) (Fin.castLE t.isLt.le))
        (Sum.elim (fun _ : Unit ↦ t) (Fin.castLE t.isLt.le))).gaussianCondCov () () := by
  dsimp [marginalCondOfGaussian, prefixCov, prefixTargetMap]

/-- **Temporal conditional law of a multivariate Gaussian**: under `multivariateGaussian m S` with
`S.PosDef`, the regular conditional distribution of `u t` given `(u s)_{s < t}` agrees almost
surely with the real Gaussian law determined by `marginalCondOfGaussian m hS`. -/
theorem condDistrib_eval_marginalCondOfGaussian {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T)) {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef)
    (t : Fin T) :
    condDistrib (fun u : EuclideanSpace ℝ (Fin T) ↦ u t)
        (fun u : EuclideanSpace ℝ (Fin T) ↦
          WithLp.toLp 2 (fun s : Fin t.val ↦ u (Fin.castLE t.isLt.le s)))
        (multivariateGaussian m S) =ᵐ[
      (multivariateGaussian m S).map (fun u : EuclideanSpace ℝ (Fin T) ↦
        WithLp.toLp 2 (fun s : Fin t.val ↦ u (Fin.castLE t.isLt.le s)))]
      fun w : EuclideanSpace ℝ (Fin t.val) ↦
        gaussianReal
          ((∑ s : Fin t.val, (marginalCondOfGaussian m hS).gain t s * w s) +
            (marginalCondOfGaussian m hS).offset t)
          (⟨(marginalCondOfGaussian m hS).condVar t,
            ((marginalCondOfGaussian m hS).condVar_pos t).le⟩ : ℝ≥0) := by
  let X : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Unit ⊕ Fin t.val) :=
    fun u ↦ WithLp.toLp 2 fun i ↦ u (prefixTargetMap t i)
  have hX : HasLaw X (multivariateGaussian (prefixMean m t) (prefixCov S t))
      (multivariateGaussian m S) :=
    ⟨by fun_prop, map_comp_multivariateGaussian m hS.posSemidef (prefixTargetMap t)⟩
  have hX₂ : (fun u ↦ (EuclideanSpace.sumEquivProd (X u)).2) =
      fun u ↦ WithLp.toLp 2 (fun s : Fin t.val ↦ u (Fin.castLE t.isLt.le s)) := by
    funext u; rw [sumEquivProd_snd_eq]; rfl
  have hcond := condDistrib_multivariateGaussian X (prefixMean m t) hX
    (posDef_prefixCov hS t).posSemidef
  have hcomp := condDistrib_comp (μ := multivariateGaussian m S)
    (X := fun u ↦ (EuclideanSpace.sumEquivProd (X u)).2)
    (Y := fun u ↦ (EuclideanSpace.sumEquivProd (X u)).1)
    (by fun_prop) (by fun_prop) (f := fun v : EuclideanSpace ℝ Unit ↦ v ()) (by fun_prop)
  have htarget : (fun v : EuclideanSpace ℝ Unit ↦ v ()) ∘
      (fun u ↦ (EuclideanSpace.sumEquivProd (X u)).1) = fun u ↦ u t := by
    funext u; simp [X, prefixTargetMap]
  rw [htarget] at hcomp
  rw [hX₂] at hcomp hcond
  filter_upwards [hcomp, hcond] with w hw₁ hw₂
  rw [hw₁, Kernel.map_apply _ (by fun_prop), hw₂, EuclideanSpace.gaussianCondKernel_apply]
  have hSc : (prefixCov S t).gaussianCondCov.PosDef := (posDef_prefixCov hS t).gaussianCondCov
  rw [(measurePreserving_eval_multivariateGaussian hSc.posSemidef (i := ())).map_eq,
    gaussianCondMean_prefix_apply m hS t w]
  congr 1; ext; exact Real.coe_toNNReal _ hSc.diag_pos.le

private lemma multivariateGaussianPDFReal_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x =
      multivariateGaussianPDFReal (WithLp.toLp 2 (fun k ↦ m (e k))) (S.submatrix e e)
        (WithLp.toLp 2 (fun k ↦ x (e k))) := by
  let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  have hL_apply (z : EuclideanSpace ℝ ι) : L z = WithLp.toLp 2 fun k ↦ z (e k) := by
    ext k; simp [L, Equiv.piCongrLeft'_apply]
  have hS' : (S.submatrix e e).PosDef := hS.submatrix e.injective
  let p : EuclideanSpace ℝ κ → ℝ := fun y ↦ multivariateGaussianPDFReal m S (L.symm y)
  let q : EuclideanSpace ℝ κ → ℝ :=
    fun y ↦ multivariateGaussianPDFReal (L m) (S.submatrix e e) y
  have hmeas :
      (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (p y)) =
        (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
    calc (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (p y))
        = (volume.map L).withDensity (fun y ↦ multivariateGaussianPDF m S (L.symm y)) := by
          rw [L.measurePreserving.map_eq]; simp only [p, multivariateGaussianPDF_def]
      _ = (volume.withDensity (multivariateGaussianPDF m S)).map
            L.toHomeomorph.toMeasurableEquiv :=
          (MeasurableEquiv.map_withDensity L.toHomeomorph.toMeasurableEquiv volume
            (multivariateGaussianPDF m S)).symm
      _ = (multivariateGaussian m S).map L := by
          rw [← multivariateGaussian_eq_withDensity hS]; rfl
      _ = multivariateGaussian (L m) (S.submatrix e e) := by
          simpa only [← hL_apply] using map_comp_multivariateGaussian m hS.posSemidef e
      _ = (volume : Measure (EuclideanSpace ℝ κ)).withDensity
            (fun y ↦ ENNReal.ofReal (q y)) := by
          rw [multivariateGaussian_eq_withDensity hS']; simp only [q, multivariateGaussianPDF_def]
  have hpq := continuous_eq_of_withDensity_ofReal_eq
    ((continuous_multivariateGaussianPDFReal_pair S).comp
      (continuous_const.prodMk L.symm.continuous))
    ((continuous_multivariateGaussianPDFReal_pair (S.submatrix e e)).comp
      (continuous_const.prodMk continuous_id))
    (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
    (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _) hmeas
  have h := congrFun hpq (L x)
  dsimp only [Function.comp_apply, id_eq] at h
  rwa [L.symm_apply_apply, hL_apply, hL_apply] at h

private lemma multivariateGaussianPDFReal_unique {ι : Type*} [Unique ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x =
      gaussianPDFReal (m default) ⟨S default default, hS.diag_pos.le⟩ (x default) := by
  have hv : 0 < S default default := hS.diag_pos
  have hquad : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ =
      (x default - m default) ^ 2 / S default default := by
    have happly : (S⁻¹.toEuclideanLin (x - m)).ofLp = S⁻¹.mulVec (x - m).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (x - m)
    rw [PiLp.inner_apply]
    simp only [Fintype.sum_unique, RCLike.inner_apply, conj_trivial]
    change (S⁻¹.toEuclideanLin (x - m)).ofLp default * (x - m) default = _
    rw [happly, Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.inv_subsingleton]
    simp [div_eq_mul_inv]; ring
  simp only [multivariateGaussianPDFReal_def, gaussianPDFReal]
  rw [Fintype.card_unique, Matrix.det_unique S, hquad]
  have h2π : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (S default default) ^ (-(1 : ℝ) / 2) =
      (√(2 * Real.pi * S default default))⁻¹ := by
    rw [← Real.mul_rpow (by positivity) hv.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  rw [Nat.cast_one, h2π]
  congr 2
  change -((x.ofLp default - m.ofLp default) ^ 2 / S default default) / 2 =
    -(x.ofLp default - m.ofLp default) ^ 2 / (2 * S default default)
  ring

private lemma marginalCondOfGaussian_castSucc {n : ℕ} (m : EuclideanSpace ℝ (Fin (n + 1)))
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef) (t : Fin n) :
    let mPre := WithLp.toLp 2 (fun i : Fin n ↦ m i.castSucc)
    let SPre := S.submatrix Fin.castSucc Fin.castSucc
    have hSPre : SPre.PosDef := hS.submatrix (Fin.castSucc_injective (n := n))
    (∀ s : Fin t.val,
        (marginalCondOfGaussian m hS).gain t.castSucc s =
          (marginalCondOfGaussian mPre hSPre).gain t s) ∧
      (marginalCondOfGaussian m hS).offset t.castSucc =
        (marginalCondOfGaussian mPre hSPre).offset t ∧
      (marginalCondOfGaussian m hS).condVar t.castSucc =
        (marginalCondOfGaussian mPre hSPre).condVar t := by
  intro mPre SPre hSPre
  have hm : prefixMean m t.castSucc = prefixMean mPre t := by ext (_ | s) <;> rfl
  have hcov : prefixCov S t.castSucc = prefixCov SPre t := by ext (_ | a) (_ | b) <;> rfl
  exact ⟨fun _ ↦ by simp [marginalCondOfGaussian, hcov],
    by simp [marginalCondOfGaussian, hm, hcov], by simp [marginalCondOfGaussian, hcov]⟩

/-- **Sequential PDF factorization**: the multivariate Gaussian density on
`EuclideanSpace ℝ (Fin T)` factors everywhere into the product of the univariate conditional
Gaussian densities given by `marginalCondOfGaussian m hS`. -/
theorem multivariateGaussianPDFReal_eq_prod_marginalCond {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T)) {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ (Fin T)) :
    multivariateGaussianPDFReal m S u =
      ∏ t : Fin T,
        gaussianPDFReal
          ((∑ s : Fin t.val, (marginalCondOfGaussian m hS).gain t s *
            u (Fin.castLE t.isLt.le s)) + (marginalCondOfGaussian m hS).offset t)
          ⟨(marginalCondOfGaussian m hS).condVar t,
            ((marginalCondOfGaussian m hS).condVar_pos t).le⟩
          (u t) := by
  induction T with
  | zero =>
    rw [Subsingleton.elim u m, multivariateGaussianPDFReal_def]
    simp
  | succ n ih =>
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ ↦ Fin.last n) Fin.castSucc
        invFun := Fin.lastCases (Sum.inl ()) Sum.inr
        left_inv := by rintro (_ | s) <;> simp
        right_inv := Fin.lastCases (by simp) (fun s ↦ by simp) }
    let m' : EuclideanSpace ℝ (Unit ⊕ Fin n) := WithLp.toLp 2 fun k ↦ m (e k)
    let S' : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := S.submatrix e e
    have hS' : S'.PosDef := hS.submatrix e.injective
    let u' : EuclideanSpace ℝ (Unit ⊕ Fin n) := WithLp.toLp 2 fun k ↦ u (e k)
    let mPre : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ m i.castSucc
    let SPre : Matrix (Fin n) (Fin n) ℝ := S.submatrix Fin.castSucc Fin.castSucc
    have hSPre : SPre.PosDef := hS.submatrix (Fin.castSucc_injective (n := n))
    let uPre : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ u i.castSucc
    have hm_snd : (EuclideanSpace.sumEquivProd m').2 = mPre := by
      ext i; rw [sumEquivProd_snd_eq]; rfl
    have hu_snd : (EuclideanSpace.sumEquivProd u').2 = uPre := by
      ext i; rw [sumEquivProd_snd_eq]; rfl
    have hS_snd : S'.submatrix Sum.inr Sum.inr = SPre := by ext i j; rfl
    have hm'_last : m' = prefixMean m (Fin.last n) := by ext (_ | i) <;> rfl
    have hS'_last : S' = prefixCov S (Fin.last n) := by ext (_ | i) (_ | j) <;> rfl
    have hu_last : (EuclideanSpace.sumEquivProd u').1 () = u (Fin.last n) := by
      rw [sumEquivProd_fst_eq]; rfl
    rw [multivariateGaussianPDFReal_reindex e m hS u,
      multivariateGaussianPDFReal_eq_mul_gaussianCond m' hS' u', hm_snd, hu_snd, hS_snd,
      ih mPre hSPre uPre, multivariateGaussianPDFReal_unique _ (posDef_gaussianCondCov hS'),
      Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      obtain ⟨hgain, hoffset, hvar⟩ := marginalCondOfGaussian_castSucc m hS t
      have hmean :
          (∑ s : Fin t.val, (marginalCondOfGaussian mPre hSPre).gain t s *
            uPre (Fin.castLE t.isLt.le s)) + (marginalCondOfGaussian mPre hSPre).offset t =
            (∑ s : Fin t.castSucc.val, (marginalCondOfGaussian m hS).gain t.castSucc s *
              u (Fin.castLE t.castSucc.isLt.le s)) +
              (marginalCondOfGaussian m hS).offset t.castSucc := by
        rw [hoffset]; congr 1
      have hvar_nn :
          (⟨(marginalCondOfGaussian mPre hSPre).condVar t,
            ((marginalCondOfGaussian mPre hSPre).condVar_pos t).le⟩ : ℝ≥0) =
            ⟨(marginalCondOfGaussian m hS).condVar t.castSucc,
              ((marginalCondOfGaussian m hS).condVar_pos t.castSucc).le⟩ := by
        ext; exact hvar.symm
      rw [hmean, hvar_nn]
    · have hmean_last : (m'.gaussianCondMean S' uPre) () =
          (∑ s : Fin (Fin.last n).val, (marginalCondOfGaussian m hS).gain (Fin.last n) s *
            u (Fin.castLE (Fin.last n).isLt.le s)) +
            (marginalCondOfGaussian m hS).offset (Fin.last n) := by
        rw [hm'_last, hS'_last, gaussianCondMean_prefix_apply m hS (Fin.last n) uPre]
        rfl
      have hvar_last : S'.gaussianCondCov () () =
          (marginalCondOfGaussian m hS).condVar (Fin.last n) := by
        rw [hS'_last]; rfl
      rw [hmean_last, hu_last]
      congr 2

end TemporalDisintegration

section UGivenYAndEvenIteration

/-- The `U`-given-`Y` conditional disintegration parametrization of a nondegenerate joint Gaussian
distribution on `EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)`. -/
@[ext]
structure JointUGivenYGaussian (T : ℕ) where
  /-- Conditional regression gain matrix `K_{u | y}`. -/
  gainUY : Matrix (Fin T) (Fin T) ℝ
  /-- Conditional offset vector `m_{u | y}`. -/
  offsetUY : EuclideanSpace ℝ (Fin T)
  /-- Conditional covariance matrix `Σ_{u | y}`. -/
  covUY : Matrix (Fin T) (Fin T) ℝ
  /-- Marginal mean vector `m_y` of `Y`. -/
  meanY : EuclideanSpace ℝ (Fin T)
  /-- Marginal covariance matrix `Σ_y` of `Y`. -/
  covY : Matrix (Fin T) (Fin T) ℝ
  /-- Positive definiteness of the conditional covariance `Σ_{u | y}`. -/
  covUY_posDef : covUY.PosDef
  /-- Positive definiteness of the marginal covariance `Σ_y`. -/
  covY_posDef : covY.PosDef

/-- Extracts the `U`-given-`Y` conditional Gaussian parametrization from `(m, S)` with
`S.PosDef`. -/
@[expose] noncomputable def jointUGivenYOfGaussian {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    JointUGivenYGaussian T where
  gainUY := S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹
  offsetUY := (EuclideanSpace.sumEquivProd m).1 -
    (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
      (EuclideanSpace.sumEquivProd m).2
  covUY := S.gaussianCondCov
  meanY := (EuclideanSpace.sumEquivProd m).2
  covY := S.submatrix Sum.inr Sum.inr
  covUY_posDef := by exact posDef_gaussianCondCov hS
  covY_posDef := by exact posDef_submatrix_inr hS

@[simp] theorem jointUGivenYOfGaussian_gainUY {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (jointUGivenYOfGaussian m hS).gainUY =
      S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ := rfl

@[simp] theorem jointUGivenYOfGaussian_offsetUY {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (jointUGivenYOfGaussian m hS).offsetUY =
      (EuclideanSpace.sumEquivProd m).1 -
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (EuclideanSpace.sumEquivProd m).2 := rfl

@[simp] theorem jointUGivenYOfGaussian_covUY {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (jointUGivenYOfGaussian m hS).covUY = S.gaussianCondCov := rfl

@[simp] theorem jointUGivenYOfGaussian_meanY {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (jointUGivenYOfGaussian m hS).meanY = (EuclideanSpace.sumEquivProd m).2 := rfl

@[simp] theorem jointUGivenYOfGaussian_covY {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (jointUGivenYOfGaussian m hS).covY = S.submatrix Sum.inr Sum.inr := rfl

private lemma posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hD.isHermitian⟩
  · have hsum : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by
        cases i with | inl a => exact congrFun h.1 a | inr b => exact congrFun h.2 b)
    rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    rcases hsum with hl | hr
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
        (hD.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
        (hD.dotProduct_mulVec_pos hr)

private lemma posDef_reconstructed_jointCov {T : ℕ} (p : JointUGivenYGaussian T) :
    (Matrix.fromBlocks
      (p.gainUY * p.covY * p.gainUYᵀ + p.covUY) (p.gainUY * p.covY)
      (p.covY * p.gainUYᵀ) p.covY).PosDef := by
  let U : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ := Matrix.fromBlocks 1 p.gainUY 0 1
  have hU : IsUnit U := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have hcongr : U * Matrix.fromBlocks p.covUY 0 0 p.covY * star U =
      Matrix.fromBlocks (p.gainUY * p.covY * p.gainUYᵀ + p.covUY) (p.gainUY * p.covY)
        (p.covY * p.gainUYᵀ) p.covY := by
    have hstar : star U = Matrix.fromBlocks 1 0 p.gainUYᵀ 1 := by
      ext (i | i) (j | j) <;> simp [U, Matrix.star_apply, Matrix.one_apply, eq_comm]
    rw [hstar, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, add_comm p.covUY, Matrix.mul_assoc]
  rw [← hcongr]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mpr
    (posDef_fromBlocks_diag p.covUY_posDef p.covY_posDef)

/-- Reconstructs the joint Gaussian mean vector and positive-definite covariance matrix from a
`U`-given-`Y` parametrization `JointUGivenYGaussian T`. -/
@[expose] noncomputable def gaussianOfJointUGivenY {T : ℕ} (p : JointUGivenYGaussian T) :
    EuclideanSpace ℝ (Fin T ⊕ Fin T) ×
      {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ // S.PosDef} :=
  (EuclideanSpace.sumEquivProd.symm (p.gainUY.toEuclideanLin p.meanY + p.offsetUY, p.meanY),
    ⟨Matrix.fromBlocks
      (p.gainUY * p.covY * p.gainUYᵀ + p.covUY) (p.gainUY * p.covY)
      (p.covY * p.gainUYᵀ) p.covY,
     by exact posDef_reconstructed_jointCov p⟩)

@[simp] theorem gaussianOfJointUGivenY_fst {T : ℕ} (p : JointUGivenYGaussian T) :
    (gaussianOfJointUGivenY p).1 =
      EuclideanSpace.sumEquivProd.symm
        (p.gainUY.toEuclideanLin p.meanY + p.offsetUY, p.meanY) := rfl

@[simp] theorem gaussianOfJointUGivenY_snd_val {T : ℕ} (p : JointUGivenYGaussian T) :
    (gaussianOfJointUGivenY p).2.1 =
      Matrix.fromBlocks
        (p.gainUY * p.covY * p.gainUYᵀ + p.covUY) (p.gainUY * p.covY)
        (p.covY * p.gainUYᵀ) p.covY := rfl

/-- Extracting the `U`-given-`Y` parametrization from a reconstructed joint Gaussian recovers the
original parametrization. -/
theorem jointUGivenYOfGaussian_gaussianOfJointUGivenY {T : ℕ} (p : JointUGivenYGaussian T) :
    jointUGivenYOfGaussian (gaussianOfJointUGivenY p).1 (gaussianOfJointUGivenY p).2.2 = p := by
  have hunit : IsUnit p.covY.det := isUnit_iff_ne_zero.mpr p.covY_posDef.det_pos.ne'
  have hS₂₂ : ((gaussianOfJointUGivenY p).2.1.submatrix Sum.inr Sum.inr).PosDef :=
    posDef_submatrix_inr (gaussianOfJointUGivenY p).2.2
  have hsub₁₁ : (gaussianOfJointUGivenY p).2.1.submatrix Sum.inl Sum.inl =
      p.gainUY * p.covY * p.gainUYᵀ + p.covUY := rfl
  have hsub₁₂ : (gaussianOfJointUGivenY p).2.1.submatrix Sum.inl Sum.inr = p.gainUY * p.covY := rfl
  have hsub₂₁ : (gaussianOfJointUGivenY p).2.1.submatrix Sum.inr Sum.inl = p.covY * p.gainUYᵀ := rfl
  have hsub₂₂ : (gaussianOfJointUGivenY p).2.1.submatrix Sum.inr Sum.inr = p.covY := rfl
  have hm : EuclideanSpace.sumEquivProd (gaussianOfJointUGivenY p).1 =
      (p.gainUY.toEuclideanLin p.meanY + p.offsetUY, p.meanY) := by
    rw [gaussianOfJointUGivenY_fst, ContinuousLinearEquiv.apply_symm_apply]
  ext : 1
  · rw [jointUGivenYOfGaussian_gainUY, hsub₁₂, hsub₂₂,
      Matrix.mul_nonsing_inv_cancel_right _ _ hunit]
  · rw [jointUGivenYOfGaussian_offsetUY, hsub₁₂, hsub₂₂,
      Matrix.mul_nonsing_inv_cancel_right _ _ hunit, hm]
    simp
  · rw [jointUGivenYOfGaussian_covUY, Matrix.gaussianCondCov_of_posDef hS₂₂,
      hsub₁₁, hsub₁₂, hsub₂₁, hsub₂₂, Matrix.mul_nonsing_inv_cancel_right _ _ hunit,
      Matrix.mul_assoc, add_sub_cancel_left]
  · rw [jointUGivenYOfGaussian_meanY, hm]
  · rw [jointUGivenYOfGaussian_covY, hsub₂₂]

/-- Reconstructing joint Gaussian parameters from `jointUGivenYOfGaussian m hS` recovers
`(m, S)`. -/
theorem gaussianOfJointUGivenY_jointUGivenYOfGaussian {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (gaussianOfJointUGivenY (jointUGivenYOfGaussian m hS)).1 = m ∧
      (gaussianOfJointUGivenY (jointUGivenYOfGaussian m hS)).2.1 = S := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := posDef_submatrix_inr hS
  have hunit : IsUnit S₂₂.det := isUnit_iff_ne_zero.mpr hS₂₂.det_pos.ne'
  have hKT : (S₁₂ * S₂₂⁻¹)ᵀ = S₂₂⁻¹ * S₂₁ := by
    have h12T : S₁₂ᵀ = S₂₁ := by
      ext i j
      dsimp only [S₁₂, S₂₁, Matrix.transpose_apply, Matrix.submatrix_apply]
      simpa using (hS.isHermitian.apply (Sum.inl j) (Sum.inr i)).symm
    rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hS₂₂.inv.isHermitian.eq, h12T]
  constructor
  · simp only [gaussianOfJointUGivenY_fst, jointUGivenYOfGaussian_gainUY,
      jointUGivenYOfGaussian_meanY, jointUGivenYOfGaussian_offsetUY, add_sub_cancel]
    ext (i | j) <;> rfl
  · rw [gaussianOfJointUGivenY_snd_val, jointUGivenYOfGaussian_gainUY,
      jointUGivenYOfGaussian_covUY, jointUGivenYOfGaussian_covY,
      Matrix.gaussianCondCov_of_posDef hS₂₂]
    change Matrix.fromBlocks
        (S₁₂ * S₂₂⁻¹ * S₂₂ * (S₁₂ * S₂₂⁻¹)ᵀ + (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁))
        (S₁₂ * S₂₂⁻¹ * S₂₂) (S₂₂ * (S₁₂ * S₂₂⁻¹)ᵀ) S₂₂ = S
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hunit, hKT,
      Matrix.mul_nonsing_inv_cancel_left _ _ hunit, ← Matrix.mul_assoc S₁₂ S₂₂⁻¹ S₂₁,
      add_sub_cancel]
    ext (i | i) (j | j) <;> rfl

/-- The `U`-given-`Y` parameters of the even Sinkhorn projection of `γ = N(mγ, Sγ)` onto the
target `Y`-marginal `ν = N(mν, Sν)`. -/
@[expose] noncomputable def evenSinkhornParams {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) : JointUGivenYGaussian T :=
  let pγ := jointUGivenYOfGaussian mγ hSγ
  { gainUY := pγ.gainUY
    offsetUY := pγ.offsetUY
    covUY := pγ.covUY
    meanY := mν
    covY := Sν
    covUY_posDef := pγ.covUY_posDef
    covY_posDef := hSν }

@[simp] theorem evenSinkhornParams_gainUY {T : ℕ} (mν : EuclideanSpace ℝ (Fin T))
    {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef) (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hSγ : Sγ.PosDef) :
    (evenSinkhornParams mν hSν mγ hSγ).gainUY = (jointUGivenYOfGaussian mγ hSγ).gainUY := rfl

@[simp] theorem evenSinkhornParams_offsetUY {T : ℕ} (mν : EuclideanSpace ℝ (Fin T))
    {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef) (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hSγ : Sγ.PosDef) :
    (evenSinkhornParams mν hSν mγ hSγ).offsetUY = (jointUGivenYOfGaussian mγ hSγ).offsetUY := rfl

@[simp] theorem evenSinkhornParams_covUY {T : ℕ} (mν : EuclideanSpace ℝ (Fin T))
    {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef) (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hSγ : Sγ.PosDef) :
    (evenSinkhornParams mν hSν mγ hSγ).covUY = (jointUGivenYOfGaussian mγ hSγ).covUY := rfl

@[simp] theorem evenSinkhornParams_meanY {T : ℕ} (mν : EuclideanSpace ℝ (Fin T))
    {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef) (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hSγ : Sγ.PosDef) :
    (evenSinkhornParams mν hSν mγ hSγ).meanY = mν := rfl

@[simp] theorem evenSinkhornParams_covY {T : ℕ} (mν : EuclideanSpace ℝ (Fin T))
    {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef) (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hSγ : Sγ.PosDef) :
    (evenSinkhornParams mν hSν mγ hSγ).covY = Sν := rfl

/-- The explicit joint Gaussian measure solving the even Sinkhorn projection step. -/
@[expose] noncomputable def evenSinkhornMeasure {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)) :=
  let pStar := evenSinkhornParams mν hSν mγ hSγ
  jointGaussianMeasure (gaussianOfJointUGivenY pStar).1 (gaussianOfJointUGivenY pStar).2.1

/-- Definitional unfolding of `evenSinkhornMeasure`. -/
theorem evenSinkhornMeasure_def {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    evenSinkhornMeasure mν hSν mγ hSγ =
      jointGaussianMeasure
        (gaussianOfJointUGivenY (evenSinkhornParams mν hSν mγ hSγ)).1
        (gaussianOfJointUGivenY (evenSinkhornParams mν hSν mγ hSγ)).2.1 := rfl

/-- Every `evenSinkhornMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureEvenSinkhornMeasure {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    IsProbabilityMeasure (evenSinkhornMeasure mν hSν mγ hSγ) := by
  rw [evenSinkhornMeasure_def]; infer_instance

private lemma condKernel_evenSinkhorn_eq {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    let gStar := gaussianOfJointUGivenY (evenSinkhornParams mν hSν mγ hSγ)
    gStar.1.gaussianCondKernel gStar.2.1 = mγ.gaussianCondKernel Sγ := by
  intro gStar
  have hinv := jointUGivenYOfGaussian_gaussianOfJointUGivenY (evenSinkhornParams mν hSν mγ hSγ)
  have hSStar₂₂ := posDef_submatrix_inr gStar.2.2
  have hSγ₂₂ := posDef_submatrix_inr hSγ
  have hcov : gStar.2.1.gaussianCondCov = Sγ.gaussianCondCov := by
    simpa [gStar] using congrArg JointUGivenYGaussian.covUY hinv
  have hgain : (jointUGivenYOfGaussian gStar.1 gStar.2.2).gainUY =
      (jointUGivenYOfGaussian mγ hSγ).gainUY :=
    (congrArg JointUGivenYGaussian.gainUY hinv).trans (evenSinkhornParams_gainUY mν hSν mγ hSγ)
  have hoffset : (jointUGivenYOfGaussian gStar.1 gStar.2.2).offsetUY =
      (jointUGivenYOfGaussian mγ hSγ).offsetUY :=
    (congrArg JointUGivenYGaussian.offsetUY hinv).trans
      (evenSinkhornParams_offsetUY mν hSν mγ hSγ)
  have hmean_eq : ∀ y, gStar.1.gaussianCondMean gStar.2.1 y = mγ.gaussianCondMean Sγ y := fun y ↦ by
    rw [EuclideanSpace.gaussianCondMean_of_posDef _ hSStar₂₂,
      EuclideanSpace.gaussianCondMean_of_posDef _ hSγ₂₂, map_sub, map_sub]
    have hadd : ∀ a b c : EuclideanSpace ℝ (Fin T), a + (b - c) = b + (a - c) := by
      intro a b c; abel
    rw [hadd (EuclideanSpace.sumEquivProd gStar.1).1, hadd (EuclideanSpace.sumEquivProd mγ).1]
    change (jointUGivenYOfGaussian gStar.1 gStar.2.2).gainUY.toEuclideanLin y +
        (jointUGivenYOfGaussian gStar.1 gStar.2.2).offsetUY =
      (jointUGivenYOfGaussian mγ hSγ).gainUY.toEuclideanLin y +
        (jointUGivenYOfGaussian mγ hSγ).offsetUY
    rw [hgain, hoffset]
  ext y s hs
  rw [EuclideanSpace.gaussianCondKernel_apply, EuclideanSpace.gaussianCondKernel_apply,
    hmean_eq y, hcov]

private lemma evenSinkhorn_snd_ac {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    multivariateGaussian mν Sν ≪ (jointGaussianMeasure mγ Sγ).map Prod.snd := by
  change multivariateGaussian mν Sν ≪ (jointGaussianMeasure mγ Sγ).snd
  rw [snd_jointGaussianMeasure mγ hSγ.posSemidef]
  exact multivariateGaussian_absolutelyContinuous_multivariateGaussian
    mν _ hSν (posDef_submatrix_inr hSγ)

/-- **Even Sinkhorn iteration as relative-entropy projection**: `evenSinkhornMeasure` equals
`(jointGaussianMeasure mγ Sγ).fitLaw Prod.snd (multivariateGaussian mν Sν)`. -/
theorem primal_even_iteration_eq_fitLaw {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    evenSinkhornMeasure mν hSν mγ hSγ =
      (jointGaussianMeasure mγ Sγ).fitLaw Prod.snd (multivariateGaussian mν Sν) := by
  let pStar := evenSinkhornParams mν hSν mγ hSγ
  let gStar := gaussianOfJointUGivenY pStar
  let ν := multivariateGaussian mν Sν
  let γ := jointGaussianMeasure mγ Sγ
  have hac := evenSinkhorn_snd_ac mν hSν mγ hSγ
  have hγ_snd : γ.map Prod.snd =
      multivariateGaussian (EuclideanSpace.sumEquivProd mγ).2 (Sγ.submatrix Sum.inr Sum.inr) :=
    snd_jointGaussianMeasure mγ hSγ.posSemidef
  let _ : IsProbabilityMeasure (γ.map Prod.snd) := by rw [hγ_snd]; infer_instance
  let _ : ν.HaveLebesgueDecomposition (γ.map Prod.snd) :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hswap_γ : γ.map Prod.swap = (γ.map Prod.snd) ⊗ₘ (mγ.gaussianCondKernel Sγ) := by
    rw [hγ_snd]
    dsimp only [γ]
    rw [jointGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    exact EuclideanSpace.map_snd_fst_multivariateGaussian mγ hSγ.posSemidef
  have hswap_star : (evenSinkhornMeasure mν hSν mγ hSγ).map Prod.swap =
      ν ⊗ₘ (mγ.gaussianCondKernel Sγ) := by
    rw [evenSinkhornMeasure_def, jointGaussianMeasure_def,
      Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian gStar.1 gStar.2.1).map
        (fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) = _
    rw [EuclideanSpace.map_snd_fst_multivariateGaussian gStar.1 gStar.2.2.posSemidef,
      condKernel_evenSinkhorn_eq mν hSν mγ hSγ]
    have hinv := jointUGivenYOfGaussian_gaussianOfJointUGivenY pStar
    have hm_eq : (EuclideanSpace.sumEquivProd gStar.1).2 = mν := by
      simp [gStar, pStar]
    have hS_eq : gStar.2.1.submatrix Sum.inr Sum.inr = Sν := by
      simpa [gStar, pStar] using congrArg JointUGivenYGaussian.covY hinv
    rw [hm_eq, hS_eq]
  have hswap_fit : (γ.fitLaw Prod.snd ν).map Prod.swap = ν ⊗ₘ (mγ.gaussianCondKernel Sγ) := by
    rw [Measure.fitLaw_def]
    change (γ.withDensity fun ω ↦ ν.rnDeriv (γ.map Prod.snd) (Prod.snd ω)).map
      MeasurableEquiv.prodComm = _
    rw [MeasurableEquiv.prodComm.map_withDensity]
    change (γ.map Prod.swap).withDensity (fun ω ↦ ν.rnDeriv (γ.map Prod.snd) ω.1) = _
    rw [hswap_γ, ← Measure.withDensity_compProd (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ hac]
  have hswap_eq : (evenSinkhornMeasure mν hSν mγ hSγ).map Prod.swap =
      (γ.fitLaw Prod.snd ν).map Prod.swap := hswap_star.trans hswap_fit.symm
  have hswap2 := congrArg (Measure.map Prod.swap) hswap_eq
  simpa only [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
    Measure.map_id] using hswap2

/-- The `Y`-marginal of `evenSinkhornMeasure` is `multivariateGaussian mν Sν`. -/
theorem primal_even_iteration_snd {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    (evenSinkhornMeasure mν hSν mγ hSγ).snd = multivariateGaussian mν Sν := by
  let pStar := evenSinkhornParams mν hSν mγ hSγ
  let gStar := gaussianOfJointUGivenY pStar
  have hinv := jointUGivenYOfGaussian_gaussianOfJointUGivenY pStar
  have hm_eq : (EuclideanSpace.sumEquivProd gStar.1).2 = mν := by
    simp [gStar, pStar]
  have hS_eq : gStar.2.1.submatrix Sum.inr Sum.inr = Sν := by
    simpa [gStar, pStar] using congrArg JointUGivenYGaussian.covY hinv
  rw [evenSinkhornMeasure_def, snd_jointGaussianMeasure gStar.1 gStar.2.2.posSemidef,
    hm_eq, hS_eq]

/-- The relative entropy between `evenSinkhornMeasure` and `jointGaussianMeasure mγ Sγ` is
finite. -/
theorem primal_even_iteration_klDiv_ne_top {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    klDiv (evenSinkhornMeasure mν hSν mγ hSγ) (jointGaussianMeasure mγ Sγ) ≠ ∞ := by
  rw [primal_even_iteration_eq_fitLaw,
    TauCeti.klDiv_fitLaw measurable_snd (evenSinkhorn_snd_ac mν hSν mγ hSγ)]
  change klDiv (multivariateGaussian mν Sν) (jointGaussianMeasure mγ Sγ).snd ≠ ∞
  rw [snd_jointGaussianMeasure mγ hSγ.posSemidef]
  exact klDiv_multivariateGaussian_ne_top hSν (posDef_submatrix_inr hSγ)

/-- **Pythagorean identity for the even Sinkhorn projection**: for any probability measure `π'`
whose `Y`-marginal equals `multivariateGaussian mν Sν`,
`klDiv π' γ = klDiv π' π* + klDiv π* γ`. -/
theorem primal_even_iteration_pythagorean {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef)
    (π' : Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)))
    [IsProbabilityMeasure π'] (hπ' : π'.snd = multivariateGaussian mν Sν) :
    klDiv π' (jointGaussianMeasure mγ Sγ) =
      klDiv π' (evenSinkhornMeasure mν hSν mγ hSγ) +
        klDiv (evenSinkhornMeasure mν hSν mγ hSγ) (jointGaussianMeasure mγ Sγ) := by
  have h1 := @TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw
    _ _ _ _ (jointGaussianMeasure mγ Sγ) π' Prod.snd (multivariateGaussian mν Sν)
    _ _ measurable_snd hπ'
  rw [← primal_even_iteration_eq_fitLaw mν hSν mγ hSγ, add_comm] at h1
  rwa [primal_even_iteration_eq_fitLaw mν hSν mγ hSγ,
    TauCeti.klDiv_fitLaw measurable_snd (evenSinkhorn_snd_ac mν hSν mγ hSγ),
    ← primal_even_iteration_eq_fitLaw mν hSν mγ hSγ]

/-- **Optimality of the even Sinkhorn projection**: `evenSinkhornMeasure` minimizes relative
entropy against `jointGaussianMeasure mγ Sγ` over all probability measures with `Y`-marginal
`multivariateGaussian mν Sν`. -/
theorem primal_even_iteration_le {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef)
    (π' : Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)))
    [IsProbabilityMeasure π'] (hπ' : π'.snd = multivariateGaussian mν Sν) :
    klDiv (evenSinkhornMeasure mν hSν mγ hSγ) (jointGaussianMeasure mγ Sγ) ≤
      klDiv π' (jointGaussianMeasure mγ Sγ) := by
  rw [primal_even_iteration_pythagorean mν hSν mγ hSγ π' hπ']
  exact le_add_self

/-- **Attainment characterization for the even Sinkhorn projection**: a probability measure with
`Y`-marginal `multivariateGaussian mν Sν` achieves the minimum relative entropy iff it equals
`evenSinkhornMeasure`. -/
theorem primal_even_iteration_eq_iff {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef)
    (π' : Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)))
    [IsProbabilityMeasure π'] (hπ' : π'.snd = multivariateGaussian mν Sν) :
    klDiv π' (jointGaussianMeasure mγ Sγ) =
        klDiv (evenSinkhornMeasure mν hSν mγ hSγ) (jointGaussianMeasure mγ Sγ) ↔
      π' = evenSinkhornMeasure mν hSν mγ hSγ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hfin : klDiv π' (jointGaussianMeasure mγ Sγ) ≠ ∞ :=
    heq ▸ primal_even_iteration_klDiv_ne_top mν hSν mγ hSγ
  rw [primal_even_iteration_eq_fitLaw]
  exact TauCeti.eq_fitLaw_of_klDiv_le measurable_snd hπ'
    (by rw [← primal_even_iteration_eq_fitLaw mν hSν mγ hSγ, heq]) hfin

/-- **Unique optimality of the even Sinkhorn projection**: `evenSinkhornMeasure` is the unique
probability measure with `Y`-marginal `multivariateGaussian mν Sν` minimizing relative entropy
against `jointGaussianMeasure mγ Sγ`. -/
theorem primal_even_iteration_unique {T : ℕ}
    (mν : EuclideanSpace ℝ (Fin T)) {Sν : Matrix (Fin T) (Fin T) ℝ} (hSν : Sν.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    ∃! πStar : Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)),
      IsProbabilityMeasure πStar ∧
        πStar.snd = multivariateGaussian mν Sν ∧
        ∀ π' : Measure (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)),
          IsProbabilityMeasure π' → π'.snd = multivariateGaussian mν Sν →
          klDiv πStar (jointGaussianMeasure mγ Sγ) ≤
            klDiv π' (jointGaussianMeasure mγ Sγ) := by
  refine ⟨evenSinkhornMeasure mν hSν mγ hSγ,
    ⟨inferInstance, primal_even_iteration_snd mν hSν mγ hSγ, fun π' _ hπ' ↦
      primal_even_iteration_le mν hSν mγ hSγ π' hπ'⟩, ?_⟩
  rintro π' ⟨_, hπ', hmin⟩
  have hle₁ := hmin (evenSinkhornMeasure mν hSν mγ hSγ) inferInstance
    (primal_even_iteration_snd mν hSν mγ hSγ)
  have hle₂ := primal_even_iteration_le mν hSν mγ hSγ π' hπ'
  exact (primal_even_iteration_eq_iff mν hSν mγ hSγ π' hπ').mp (le_antisymm hle₁ hle₂)

end UGivenYAndEvenIteration

end Papers.arxiv_2604_01406
