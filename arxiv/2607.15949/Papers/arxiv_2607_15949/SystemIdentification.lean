module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Alberto Padoan, Ivan
   Markovsky, Florian Dörfler, "Gaussian behaviors and stochastic data-driven control",
   arXiv:2607.15949 (v1), https://arxiv.org/abs/2607.15949. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MultivariateRegressionJoint
public import Papers.arxiv_2607_15949.BehavioralControlPrelims
public import Papers.arxiv_2607_15949.GaussianBehaviors
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.FisherSnedecor.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# System Identification and Prediction

This module formalizes Section 4 ("System identification and prediction", lines 425--631) and
the random-walk forecast error covariance model from Section 7.2 (lines 1107--1109) of András
Sasfi, Alberto Padoan, Ivan Markovsky, and Florian Dörfler, *"Gaussian behaviors and stochastic
data-driven control"* (`arXiv:2607.15949v1`), under standard Lean axioms.

## Main declarations

- **Endogenous Gaussian sampling (Assumption 1)**:
  `Papers.arxiv_2607_15949.IsEndogenousGaussianSample`,
  `Papers.arxiv_2607_15949.hasLaw_trajectory_add_exogenous`.
- **Conditional prediction & sample identification (Subsection 4.1, Assumption 2, Proposition 2,
  Remark 1)**:
  `Papers.arxiv_2607_15949.covFreeBlock`, `Papers.arxiv_2607_15949.covDepFreeBlock`,
  `Papers.arxiv_2607_15949.covDepBlock`, `Papers.arxiv_2607_15949.condPredMatrix`,
  `Papers.arxiv_2607_15949.condPredCov`,
  `Papers.arxiv_2607_15949.gaussianCondKernel_submatrix_sumComm_apply`,
  `Papers.arxiv_2607_15949.posDef_mul_transpose_iff_rank_eq`,
  `Papers.arxiv_2607_15949.sampleJointCov`, `Papers.arxiv_2607_15949.empPredMatrix`,
  `Papers.arxiv_2607_15949.empPredCov`,
  `Papers.arxiv_2607_15949.condPredMatrix_sampleJointCov_eq_empPredMatrix`,
  `Papers.arxiv_2607_15949.condPredCov_sampleJointCov_eq_empPredCov`,
  `Papers.arxiv_2607_15949.posSemidef_empPredCov`,
  `Papers.arxiv_2607_15949.inducedPredBehavior`,
  `Papers.arxiv_2607_15949.inducedPredExogenousCov`,
  `Papers.arxiv_2607_15949.inducedPredGaussianBehavior`,
  `Papers.arxiv_2607_15949.finrank_inducedPredBehavior`,
  `Papers.arxiv_2607_15949.hasGaussianDecomposition_inducedPredTrajectory`,
  `Papers.arxiv_2607_15949.hasLaw_inducedPredTrajectory`,
  `Papers.arxiv_2607_15949.range_sampleCov_le_behavior_of_cols_mem`,
  `Papers.arxiv_2607_15949.empPredMatrix_subspacePredictor`.
- **Finite-sample confidence ellipsoids & epistemic decay (Subsection 4.2, Lemma 1)**:
  `Papers.arxiv_2607_15949.confidenceEllipsoidRadius`,
  `Papers.arxiv_2607_15949.measureReal_confidenceEllipsoid_joint_eq`,
  `Papers.arxiv_2607_15949.measureReal_confidenceEllipsoid_fixed_eq`,
  `Papers.arxiv_2607_15949.weightedSqNorm_inv_smul_posDef`,
  `Papers.arxiv_2607_15949.tendsto_weightedSqNorm_inv_smul_atTop`.
- **Uncertain forecasts & random-walk forecast error (Subsection 4.3 & Subsection 7.2)**:
  `Papers.arxiv_2607_15949.embedForecastNoise`, `Papers.arxiv_2607_15949.embedForecastCov`,
  `Papers.arxiv_2607_15949.forecastAugmentedGaussianBehavior`,
  `Papers.arxiv_2607_15949.hasGaussianDecomposition_proxyTrajectory`,
  `Papers.arxiv_2607_15949.cumulativeForecastError`, `Papers.arxiv_2607_15949.randomWalkCov`,
  `Papers.arxiv_2607_15949.hasLaw_cumulativeForecastError`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2607_15949.exampleInducedGaussianBehavior`,
  `Papers.arxiv_2607_15949.confidenceEllipsoidRadius_witness_eq`,
  `Papers.arxiv_2607_15949.exists_confidenceEllipsoid_calibration_witness`,
  `Papers.arxiv_2607_15949.exists_confidenceEllipsoid_naiveF_undercoverage_witness`.

## Source correspondence (`main.tex`)

- Section 4 (System identification and prediction, Assumption 1):
  `IsEndogenousGaussianSample`, `hasLaw_trajectory_add_exogenous`.
- Subsection 4.1 (Estimation of the predictive distribution, Assumption 2, Proposition 2,
  Remark 1):
  `covFreeBlock`, `covDepFreeBlock`, `covDepBlock`, `condPredMatrix`, `condPredCov`,
  `gaussianCondKernel_submatrix_sumComm_apply`, `posDef_mul_transpose_iff_rank_eq`,
  `sampleJointCov`, `empPredMatrix`, `empPredCov`,
  `condPredMatrix_sampleJointCov_eq_empPredMatrix`, `condPredCov_sampleJointCov_eq_empPredCov`,
  `posSemidef_empPredCov`, `inducedPredBehavior`, `inducedPredExogenousCov`,
  `inducedPredGaussianBehavior`, `finrank_inducedPredBehavior`,
  `hasGaussianDecomposition_inducedPredTrajectory`, `hasLaw_inducedPredTrajectory`,
  `range_sampleCov_le_behavior_of_cols_mem`, `empPredMatrix_subspacePredictor`.
- Subsection 4.2 (Confidence bound on the prediction, Lemma 1):
  `confidenceEllipsoidRadius`, `measureReal_confidenceEllipsoid_joint_eq`,
  `measureReal_confidenceEllipsoid_fixed_eq`, `weightedSqNorm_inv_smul_posDef`,
  `tendsto_weightedSqNorm_inv_smul_atTop`.
- Subsection 4.3 (Incorporating uncertain forecasts in the prediction) and Subsection 7.2
  (lines 1107--1109):
  `embedForecastNoise`, `embedForecastCov`, `forecastAugmentedGaussianBehavior`,
  `hasGaussianDecomposition_proxyTrajectory`, `cumulativeForecastError`, `randomWalkCov`,
  `hasLaw_cumulativeForecastError`.

## Formalization notes

- In Lemma 1 (`main.tex:566`), the paper writes
  $r(\varepsilon) := \frac{D \cdot (q L - d)}{D - q L + 1} F_{d, D - q L + 1}(1 - \varepsilon)$
  with numerator degrees of freedom $d$ instead of the response dimension $q L - d$. Because the
  prediction residual $w_{\mathrm{dep}} - \widehat{M} w_{\mathrm{free}}$ lives in
  $\mathbb{R}^{q L - d}$, exact Hotelling $T^2$ calibration requires $q L - d$ numerator degrees
  of freedom (`confidenceEllipsoidRadius`); using $d$ causes strict finite-sample under-coverage
  when $d < q L - d$, as witnessed by `exists_confidenceEllipsoid_naiveF_undercoverage_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2607_15949

/-! ### 1. Endogenous Gaussian Sampling (Assumption 1) -/

section EndogenousGaussian

/-- Assumption 1: a sample of `D > card ι` trajectories
$w^{\mathrm{d}}_i = \overline{w}^{\mathrm{d}}_i + e_i$ of a Gaussian behavior `gb`, where
$\overline{w}^{\mathrm{d}}_i \sim \mathcal{N}(0, \overline{\Sigma})$ takes values in
`gb.behavior` almost surely and is independent of $e_i \sim \mathcal{N}(0, \Sigma^{\mathrm{e}})$.
-/
def IsEndogenousGaussianSample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gb : GaussianBehavior ι) (SigmaBar : Matrix ι ι ℝ)
    {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar e w : Fin D → Ω → EuclideanSpace ℝ ι) : Prop :=
  Fintype.card ι < D ∧
    SigmaBar.PosSemidef ∧
    ∀ i : Fin D,
      Measurable (wBar i) ∧
      Measurable (e i) ∧
      (∀ᵐ ω ∂P, wBar i ω ∈ gb.behavior) ∧
      HasLaw (wBar i) (multivariateGaussian 0 SigmaBar) P ∧
      HasLaw (e i) (multivariateGaussian 0 gb.cov) P ∧
      IndepFun (wBar i) (e i) P ∧
      (∀ ω, w i ω = wBar i ω + e i ω)

/-- Definitional unfolding of `IsEndogenousGaussianSample`. -/
theorem isEndogenousGaussianSample_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gb : GaussianBehavior ι) (SigmaBar : Matrix ι ι ℝ)
    {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wBar e w : Fin D → Ω → EuclideanSpace ℝ ι) :
    IsEndogenousGaussianSample gb SigmaBar P wBar e w ↔
      Fintype.card ι < D ∧
        SigmaBar.PosSemidef ∧
        ∀ i : Fin D,
          Measurable (wBar i) ∧
          Measurable (e i) ∧
          (∀ᵐ ω ∂P, wBar i ω ∈ gb.behavior) ∧
          HasLaw (wBar i) (multivariateGaussian 0 SigmaBar) P ∧
          HasLaw (e i) (multivariateGaussian 0 gb.cov) P ∧
          IndepFun (wBar i) (e i) P ∧
          (∀ ω, w i ω = wBar i ω + e i ω) :=
  Iff.rfl

/-- Each trajectory in an endogenous Gaussian sample admits a Gaussian decomposition for `gb`. -/
theorem IsEndogenousGaussianSample.hasGaussianDecomposition {ι : Type*} [Fintype ι]
    [DecidableEq ι] {gb : GaussianBehavior ι} {SigmaBar : Matrix ι ι ℝ}
    {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wBar e w : Fin D → Ω → EuclideanSpace ℝ ι}
    (hsamp : IsEndogenousGaussianSample gb SigmaBar P wBar e w) (i : Fin D) :
    HasGaussianDecomposition gb P (w i) := by
  obtain ⟨_, _, hi⟩ := hsamp
  obtain ⟨hwBar, he, hmem, _, heLaw, _, hsum⟩ := hi i
  exact ⟨wBar i, e i, hwBar, he, hmem, heLaw, hsum⟩

/-- Sum of two independent centered multivariate Gaussian vectors has covariance `S₁ + S₂`. -/
theorem hasLaw_add_of_indepFun_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {X Y : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian 0 S₁) P)
    (hY : HasLaw Y (multivariateGaussian 0 S₂) P)
    (hindep : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (multivariateGaussian 0 (S₁ + S₂)) P := by
  have hAdd := hindep.hasLaw_fun_add hX hY
  rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂,
    zero_add] at hAdd

/-- Under Assumption 1, each trajectory $w^{\mathrm{d}}_i = \overline{w}^{\mathrm{d}}_i + e_i$
follows $\mathcal{N}(0, \overline{\Sigma} + \Sigma^{\mathrm{e}})$. -/
theorem hasLaw_trajectory_add_exogenous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gb : GaussianBehavior ι} {SigmaBar : Matrix ι ι ℝ}
    {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wBar e w : Fin D → Ω → EuclideanSpace ℝ ι}
    (hsamp : IsEndogenousGaussianSample gb SigmaBar P wBar e w) (i : Fin D) :
    HasLaw (w i) (multivariateGaussian 0 (SigmaBar + gb.cov)) P := by
  obtain ⟨_, hSigmaBar, hi⟩ := hsamp
  obtain ⟨_, _, _, hwBarLaw, heLaw, hindep, hsum⟩ := hi i
  have hAdd := hasLaw_add_of_indepFun_multivariateGaussian hSigmaBar gb.cov_posSemidef
    hwBarLaw heLaw hindep
  rwa [show (fun ω ↦ wBar i ω + e i ω) = w i from (funext hsum).symm] at hAdd

end EndogenousGaussian

/-! ### 2. Conditional Predictive Distribution and Data-Driven Identification (Subsection 4.1) -/

section PredictiveDistribution

/-- Free-variable covariance block $\Sigma^w_{\mathrm{ff}}$ of a partitioned joint covariance. -/
def covFreeBlock {ιf ιp : Type*} (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    Matrix ιf ιf ℝ :=
  SigmaW.submatrix Sum.inl Sum.inl

/-- Entrywise evaluation of `covFreeBlock`. -/
@[simp, grind =] lemma covFreeBlock_apply {ιf ιp : Type*}
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) (i j : ιf) :
    covFreeBlock SigmaW i j = SigmaW (Sum.inl i) (Sum.inl j) := rfl

/-- Cross-covariance block $\Sigma^w_{\mathrm{df}}$ between dependent and free variables. -/
def covDepFreeBlock {ιf ιp : Type*} (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    Matrix ιp ιf ℝ :=
  SigmaW.submatrix Sum.inr Sum.inl

/-- Entrywise evaluation of `covDepFreeBlock`. -/
@[simp, grind =] lemma covDepFreeBlock_apply {ιf ιp : Type*}
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) (i : ιp) (j : ιf) :
    covDepFreeBlock SigmaW i j = SigmaW (Sum.inr i) (Sum.inl j) := rfl

/-- Dependent-variable covariance block $\Sigma^w_{\mathrm{dd}}$. -/
def covDepBlock {ιf ιp : Type*} (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    Matrix ιp ιp ℝ :=
  SigmaW.submatrix Sum.inr Sum.inr

/-- Entrywise evaluation of `covDepBlock`. -/
@[simp, grind =] lemma covDepBlock_apply {ιf ιp : Type*}
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) (i j : ιp) :
    covDepBlock SigmaW i j = SigmaW (Sum.inr i) (Sum.inr j) := rfl

/-- Conditional predictor matrix $M = \Sigma^w_{\mathrm{df}} (\Sigma^w_{\mathrm{ff}})^{-1}$. -/
noncomputable def condPredMatrix {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) : Matrix ιp ιf ℝ :=
  covDepFreeBlock SigmaW * (covFreeBlock SigmaW)⁻¹

/-- Definitional unfolding of `condPredMatrix`. -/
theorem condPredMatrix_def {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    condPredMatrix SigmaW = covDepFreeBlock SigmaW * (covFreeBlock SigmaW)⁻¹ := rfl

/-- Conditional residual covariance matrix
$\Sigma_{\mathrm{pred}} = \Sigma^w_{\mathrm{dd}} -
\Sigma^w_{\mathrm{df}} (\Sigma^w_{\mathrm{ff}})^{-1} (\Sigma^w_{\mathrm{df}})^\top$. -/
noncomputable def condPredCov {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) : Matrix ιp ιp ℝ :=
  covDepBlock SigmaW -
    covDepFreeBlock SigmaW * (covFreeBlock SigmaW)⁻¹ * (covDepFreeBlock SigmaW)ᵀ

/-- Definitional unfolding of `condPredCov`. -/
theorem condPredCov_def {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    condPredCov SigmaW =
      covDepBlock SigmaW -
        covDepFreeBlock SigmaW * (covFreeBlock SigmaW)⁻¹ * (covDepFreeBlock SigmaW)ᵀ := rfl

private lemma submatrix_sumComm_inl_inl {ιf ιp : Type*}
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)).submatrix Sum.inl Sum.inl =
      covDepBlock SigmaW := by
  ext i j; rfl

private lemma submatrix_sumComm_inl_inr {ιf ιp : Type*}
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)).submatrix Sum.inl Sum.inr =
      covDepFreeBlock SigmaW := by
  ext i j; rfl

private lemma submatrix_sumComm_inr_inr {ιf ιp : Type*}
    (SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ) :
    (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)).submatrix Sum.inr Sum.inr =
      covFreeBlock SigmaW := by
  ext i j; rfl

private lemma submatrix_sumComm_inr_inl_of_isHermitian {ιf ιp : Type*}
    {SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ} (hHerm : SigmaW.IsHermitian) :
    (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)).submatrix Sum.inr Sum.inl =
      (covDepFreeBlock SigmaW)ᵀ := by
  ext i j
  simpa [covDepFreeBlock, Equiv.sumComm] using (hHerm.apply (Sum.inl i) (Sum.inr j)).symm

/-- Bridge to `TauCeti`'s `EuclideanSpace.gaussianCondMean`: under Assumption 2
($\Sigma^w_{\mathrm{ff}} \succ 0$), the conditional mean of $w_{\mathrm{dep}}$ given
$w_{\mathrm{free}}$ is $M w_{\mathrm{free}}$. -/
theorem gaussianCondMean_submatrix_sumComm {ιf ιp : Type*} [Fintype ιf] [Fintype ιp]
    [DecidableEq ιf]
    {SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ}
    (hff : (covFreeBlock SigmaW).PosDef) (wfree : EuclideanSpace ℝ ιf) :
    (0 : EuclideanSpace ℝ (ιp ⊕ ιf)).gaussianCondMean
        (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)) wfree =
      (condPredMatrix SigmaW).toEuclideanLin wfree := by
  have hS₂₂ : ((SigmaW.submatrix (Equiv.sumComm ιp ιf)
      (Equiv.sumComm ιp ιf)).submatrix Sum.inr Sum.inr).PosDef := by
    rwa [submatrix_sumComm_inr_inr]
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, submatrix_sumComm_inl_inr,
    submatrix_sumComm_inr_inr, condPredMatrix_def]
  simp [EuclideanSpace.sumEquivProd]

/-- Bridge to `TauCeti`'s `Matrix.gaussianCondCov`: for Hermitian $\Sigma^w$ with
$\Sigma^w_{\mathrm{ff}} \succ 0$, `gaussianCondCov` recovers `condPredCov SigmaW`. -/
theorem gaussianCondCov_submatrix_sumComm {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    {SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ}
    (hHerm : SigmaW.IsHermitian) (hff : (covFreeBlock SigmaW).PosDef) :
    (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)).gaussianCondCov =
      condPredCov SigmaW := by
  have hS₂₂ : ((SigmaW.submatrix (Equiv.sumComm ιp ιf)
      (Equiv.sumComm ιp ιf)).submatrix Sum.inr Sum.inr).PosDef := by
    rwa [submatrix_sumComm_inr_inr]
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, submatrix_sumComm_inl_inl,
    submatrix_sumComm_inl_inr, submatrix_sumComm_inr_inr,
    submatrix_sumComm_inr_inl_of_isHermitian hHerm, condPredCov_def]

/-- Conditional distribution formula:
$w_{\mathrm{dep}} \mid w_{\mathrm{free}} \sim
\mathcal{N}(M w_{\mathrm{free}}, \Sigma_{\mathrm{pred}})$
under Assumption 2 ($\Sigma^w_{\mathrm{ff}} \succ 0$). -/
theorem gaussianCondKernel_submatrix_sumComm_apply {ιf ιp : Type*} [Fintype ιf] [Fintype ιp]
    [DecidableEq ιf] [DecidableEq ιp]
    {SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ}
    (hHerm : SigmaW.IsHermitian) (hff : (covFreeBlock SigmaW).PosDef)
    (wfree : EuclideanSpace ℝ ιf) :
    (0 : EuclideanSpace ℝ (ιp ⊕ ιf)).gaussianCondKernel
        (SigmaW.submatrix (Equiv.sumComm ιp ιf) (Equiv.sumComm ιp ιf)) wfree =
      multivariateGaussian ((condPredMatrix SigmaW).toEuclideanLin wfree)
        (condPredCov SigmaW) := by
  rw [EuclideanSpace.gaussianCondKernel_apply, gaussianCondMean_submatrix_sumComm hff wfree,
    gaussianCondCov_submatrix_sumComm hHerm hff]

/-- The conditional covariance `condPredCov SigmaW` is positive semidefinite whenever
$\Sigma^w \succeq 0$ and $\Sigma^w_{\mathrm{ff}} \succ 0$. -/
theorem posSemidef_condPredCov {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    {SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ}
    (hSigmaW : SigmaW.PosSemidef) (hff : (covFreeBlock SigmaW).PosDef) :
    (condPredCov SigmaW).PosSemidef := by
  rw [← gaussianCondCov_submatrix_sumComm hSigmaW.isHermitian hff]
  exact (Matrix.PosSemidef.submatrix hSigmaW
    (Equiv.sumComm ιp ιf : ιp ⊕ ιf → ιf ⊕ ιp)).gaussianCondCov

/-- The conditional covariance `condPredCov SigmaW` is positive definite whenever
$\Sigma^w \succ 0$. -/
theorem posDef_condPredCov {ιf ιp : Type*} [Fintype ιf] [Finite ιp] [DecidableEq ιf]
    {SigmaW : Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ} (hSigmaW : SigmaW.PosDef) :
    (condPredCov SigmaW).PosDef := by
  rw [← gaussianCondCov_submatrix_sumComm hSigmaW.isHermitian
    (hSigmaW.submatrix Sum.inl_injective)]
  exact (Matrix.PosDef.submatrix hSigmaW (Equiv.sumComm ιp ιf).injective).gaussianCondCov

private lemma vecMul_injective_of_posDef_mul_transpose {ιf ιD : Type*} [Fintype ιf] [Fintype ιD]
    {Wfree : Matrix ιf ιD ℝ} (hW : (Wfree * Wfreeᵀ).PosDef) :
    Function.Injective Wfree.vecMul := by
  intro v₁ v₂ hv
  have hsub : (v₁ - v₂) ᵥ* Wfree = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply, sub_eq_zero]
    exact congrFun hv j
  have h0 : star (v₁ - v₂) ⬝ᵥ ((Wfree * Wfreeᵀ) *ᵥ (v₁ - v₂)) = 0 := by
    have hmul : (Wfree * Wfreeᵀ) *ᵥ (v₁ - v₂) = 0 := by
      rw [← Matrix.vecMul_transpose]
      simp [Matrix.transpose_mul, ← Matrix.vecMul_vecMul, hsub]
    simp [hmul]
  by_contra hne
  exact (hW.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)).ne' h0

/-- Full row rank $\mathrm{rank}(W^{\mathrm{free}}) = \mathrm{card}(\iota_{\mathrm{f}})$ is
equivalent to positive definiteness of $W^{\mathrm{free}} (W^{\mathrm{free}})^\top$. -/
theorem posDef_mul_transpose_iff_rank_eq {ιf ιD : Type*} [Fintype ιf] [Fintype ιD]
    (Wfree : Matrix ιf ιD ℝ) :
    (Wfree * Wfreeᵀ).PosDef ↔ Wfree.rank = Fintype.card ιf := by
  classical
  constructor
  · intro hW
    have hinj : Function.Injective Wfree.vecMul := vecMul_injective_of_posDef_mul_transpose hW
    have hinjT : Function.Injective Wfreeᵀ.toEuclideanLin := by
      intro x y hxy
      apply WithLp.ofLp_injective 2
      apply hinj
      ext j
      have h' := congrFun (congrArg WithLp.ofLp hxy) j
      simpa [Matrix.toLpLin_apply, ← Matrix.vecMul_transpose] using h'
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_range_toEuclideanLin,
      LinearMap.finrank_range_of_inj hinjT, finrank_euclideanSpace]
  · intro hrank
    have hrankT : Wfreeᵀ.rank = Fintype.card ιf := by rwa [Matrix.rank_transpose]
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hrankT
    have hinjT : Function.Injective Wfreeᵀ.toEuclideanLin := by
      rw [← LinearMap.ker_eq_bot]
      have hnull := LinearMap.finrank_range_add_finrank_ker Wfreeᵀ.toEuclideanLin
      rw [hrankT, finrank_euclideanSpace] at hnull
      exact Submodule.finrank_eq_zero.mp (by omega)
    rw [Matrix.PosDef]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · have hx' : Wfreeᵀ *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        have hlin : Wfreeᵀ.toEuclideanLin (WithLp.toLp 2 (x : ιf → ℝ)) = 0 := by
          ext j
          simpa [Matrix.toLpLin_apply] using congrFun h0 j
        have hzero : WithLp.toLp 2 (x : ιf → ℝ) = WithLp.toLp 2 (0 : ιf → ℝ) :=
          hinjT (hlin.trans (map_zero _).symm)
        have hfun : (x : ιf → ℝ) = 0 := congrArg WithLp.ofLp hzero
        ext i
        exact congrFun hfun i
      have hpos : 0 < (Wfreeᵀ *ᵥ (x : ιf → ℝ)) ⬝ᵥ (Wfreeᵀ *ᵥ (x : ιf → ℝ)) := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hx'
        exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
          ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
      have heq : x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * (Wfree * Wfreeᵀ) i j * xj)) =
          (Wfreeᵀ *ᵥ (x : ιf → ℝ)) ⬝ᵥ (Wfreeᵀ *ᵥ (x : ιf → ℝ)) := by
        have hsum : x.sum (fun i xi ↦ x.sum (fun j xj ↦ star xi * (Wfree * Wfreeᵀ) i j * xj)) =
            (x : ιf → ℝ) ⬝ᵥ ((Wfree * Wfreeᵀ) *ᵥ (x : ιf → ℝ)) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp only [star_trivial]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.vecMul_transpose Wfreeᵀ, Matrix.transpose_transpose]
      rw [heq]
      exact hpos

/-- Sample joint covariance matrix $\widehat{\Sigma}^w = \frac{1}{D} W W^\top$ where
$W = \begin{bmatrix} W^{\mathrm{free}} \\ W^{\mathrm{dep}} \end{bmatrix}$. -/
noncomputable def sampleJointCov {ιf ιp : Type*} {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ :=
  (1 / (D : ℝ)) • (stackRows Wfree Wdep * (stackRows Wfree Wdep)ᵀ)

/-- Definitional unfolding of `sampleJointCov`. -/
theorem sampleJointCov_def {ιf ιp : Type*} {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    sampleJointCov Wfree Wdep =
      (1 / (D : ℝ)) • (stackRows Wfree Wdep * (stackRows Wfree Wdep)ᵀ) := rfl

/-- Sample joint covariance is always positive semidefinite. -/
theorem posSemidef_sampleJointCov {ιf ιp : Type*} [Finite ιf] [Finite ιp] {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    (sampleJointCov Wfree Wdep).PosSemidef := by
  rw [sampleJointCov_def]
  have hgram : (stackRows Wfree Wdep * (stackRows Wfree Wdep)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (stackRows Wfree Wdep)
  exact hgram.smul (by positivity)

private lemma covFreeBlock_sampleJointCov {ιf ιp : Type*} {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    covFreeBlock (sampleJointCov Wfree Wdep) = (1 / (D : ℝ)) • (Wfree * Wfreeᵀ) := by
  ext i j; simp [sampleJointCov_def, Matrix.mul_apply]

private lemma covDepFreeBlock_sampleJointCov {ιf ιp : Type*} {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    covDepFreeBlock (sampleJointCov Wfree Wdep) = (1 / (D : ℝ)) • (Wdep * Wfreeᵀ) := by
  ext i j; simp [sampleJointCov_def, Matrix.mul_apply]

private lemma covDepBlock_sampleJointCov {ιf ιp : Type*} {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    covDepBlock (sampleJointCov Wfree Wdep) = (1 / (D : ℝ)) • (Wdep * Wdepᵀ) := by
  ext i j; simp [sampleJointCov_def, Matrix.mul_apply]

/-- Empirical conditional predictor matrix
$\widehat{M} = W^{\mathrm{dep}} (W^{\mathrm{free}})^\dagger$. -/
noncomputable def empPredMatrix {ιf ιp : Type*} [Fintype ιf] {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    Matrix ιp ιf ℝ :=
  Wdep * Wfree.pinv

/-- Definitional unfolding of `empPredMatrix`. -/
theorem empPredMatrix_def {ιf ιp : Type*} [Fintype ιf] {D : ℕ}
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    empPredMatrix Wfree Wdep = Wdep * Wfree.pinv := rfl

/-- Empirical conditional residual covariance matrix
$\widehat{\Sigma}_{\mathrm{pred}} =
\frac{1}{D} W^{\mathrm{dep}} (I - (W^{\mathrm{free}})^\dagger W^{\mathrm{free}})
(W^{\mathrm{dep}})^\top$. -/
noncomputable def empPredCov {ιf ιp : Type*} [Fintype ιf] (D : ℕ)
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    Matrix ιp ιp ℝ :=
  (1 / (D : ℝ)) • (Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ)

/-- Definitional unfolding of `empPredCov`. -/
theorem empPredCov_def {ιf ιp : Type*} [Fintype ιf] (D : ℕ)
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    empPredCov D Wfree Wdep =
      (1 / (D : ℝ)) • (Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ) := rfl

private lemma inv_smul_posDef' {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) (hc : c ≠ 0)
    {A : Matrix α α ℝ} (hA : A.PosDef) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  exact Matrix.inv_eq_right_inv (by
    calc (c • A) * (c⁻¹ • A⁻¹)
        = (c * c⁻¹) • (A * A⁻¹) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv _ hunit])

/-- Proposition 2 (mean predictor): substituting
$\widehat{\Sigma}^w = \frac{1}{D} W W^\top$ into `condPredMatrix` yields
$\widehat{M} = W^{\mathrm{dep}} (W^{\mathrm{free}})^\dagger$ whenever $D > 0$ and
$W^{\mathrm{free}} (W^{\mathrm{free}})^\top \succ 0$. -/
theorem condPredMatrix_sampleJointCov_eq_empPredMatrix {ιf ιp : Type*} [Fintype ιf]
    [DecidableEq ιf] {D : ℕ} (hD : 0 < D)
    {Wfree : Matrix ιf (Fin D) ℝ} (hWfree : (Wfree * Wfreeᵀ).PosDef)
    (Wdep : Matrix ιp (Fin D) ℝ) :
    condPredMatrix (sampleJointCov Wfree Wdep) = empPredMatrix Wfree Wdep := by
  have hc_ne : (1 / (D : ℝ)) ≠ 0 := by positivity
  have hinj : Function.Injective Wfree.vecMul := vecMul_injective_of_posDef_mul_transpose hWfree
  have hpinv : Wfree.pinv = Wfreeᵀ * (Wfree * Wfreeᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hinj
  rw [condPredMatrix_def, covDepFreeBlock_sampleJointCov, covFreeBlock_sampleJointCov,
    empPredMatrix_def, hpinv, inv_smul_posDef' (1 / (D : ℝ)) hc_ne hWfree,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
    Matrix.mul_assoc]

/-- Proposition 2 (residual covariance): substituting
$\widehat{\Sigma}^w = \frac{1}{D} W W^\top$ into `condPredCov` yields
$\widehat{\Sigma}_{\mathrm{pred}} =
\frac{1}{D} W^{\mathrm{dep}} (I - (W^{\mathrm{free}})^\dagger W^{\mathrm{free}})
(W^{\mathrm{dep}})^\top$. -/
theorem condPredCov_sampleJointCov_eq_empPredCov {ιf ιp : Type*} [Fintype ιf]
    [DecidableEq ιf] {D : ℕ} (hD : 0 < D)
    {Wfree : Matrix ιf (Fin D) ℝ} (hWfree : (Wfree * Wfreeᵀ).PosDef)
    (Wdep : Matrix ιp (Fin D) ℝ) :
    condPredCov (sampleJointCov Wfree Wdep) = empPredCov D Wfree Wdep := by
  rw [condPredCov_def, ← condPredMatrix_def,
    condPredMatrix_sampleJointCov_eq_empPredMatrix hD hWfree Wdep,
    covDepBlock_sampleJointCov, covDepFreeBlock_sampleJointCov, empPredMatrix_def, empPredCov_def,
    Matrix.transpose_smul, Matrix.mul_smul, ← smul_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- The empirical conditional residual covariance `empPredCov D Wfree Wdep` is positive
semidefinite for any data matrices `Wfree`, `Wdep` and sample count `D`. -/
theorem posSemidef_empPredCov {ιf ιp : Type*} [Fintype ιf] [Finite ιp] (D : ℕ)
    (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    (empPredCov D Wfree Wdep).PosSemidef := by
  let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wfree.pinv * Wfree
  have hherm : Porth.IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul Wfree)
  have hidemp : Porth * Porth = Porth := by
    simp only [Porth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]; abel
  have hPorth : Porth.PosSemidef := by
    have hgram : (Porth * Porthᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Porth
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
    rw [show Porthᵀ = Porth from hherm.eq, hidemp] at hgram
    exact hgram
  rw [empPredCov_def]
  have hquad : (Wdep * Porth * Wdepᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPorth.mul_mul_conjTranspose_same Wdep
  exact hquad.smul (by positivity)

/-- Nominal behavior subspace
$\widehat{\mathcal{B}}_L = \mathrm{im} \begin{bmatrix} I \\ \widehat{M} \end{bmatrix}$
induced by a predictor matrix $\widehat{M}$ (`main.tex:527`). -/
noncomputable def inducedPredBehavior {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (Mhat : Matrix ιp ιf ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (ιf ⊕ ιp)) :=
  LinearMap.range (Matrix.fromRows (1 : Matrix ιf ιf ℝ) Mhat).toEuclideanLin

/-- Definitional unfolding of `inducedPredBehavior`. -/
theorem inducedPredBehavior_def {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (Mhat : Matrix ιp ιf ℝ) :
    inducedPredBehavior Mhat =
      LinearMap.range (Matrix.fromRows (1 : Matrix ιf ιf ℝ) Mhat).toEuclideanLin :=
  rfl

/-- Exogenous noise covariance $\begin{bmatrix} 0 & 0 \\ 0 & \widehat{\Sigma}_{\mathrm{pred}}
\end{bmatrix}$ induced by a residual covariance $\widehat{\Sigma}_{\mathrm{pred}}$
(`main.tex:527`). -/
def inducedPredExogenousCov {ιf ιp : Type*} (Spred : Matrix ιp ιp ℝ) :
    Matrix (ιf ⊕ ιp) (ιf ⊕ ιp) ℝ :=
  Matrix.fromBlocks (0 : Matrix ιf ιf ℝ) 0 0 Spred

/-- Definitional unfolding of `inducedPredExogenousCov`. -/
theorem inducedPredExogenousCov_def {ιf ιp : Type*} (Spred : Matrix ιp ιp ℝ) :
    inducedPredExogenousCov Spred =
      Matrix.fromBlocks (0 : Matrix ιf ιf ℝ) 0 0 Spred := rfl

private lemma fromRows_zero_one_mul_mul_transpose' {α β : Type*} [Fintype β]
    [DecidableEq β] (S : Matrix β β ℝ) :
    (Matrix.fromRows (0 : Matrix α β ℝ) 1) * S *
      (Matrix.fromRows (0 : Matrix α β ℝ) 1)ᵀ =
      Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 S := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]

/-- Positive semidefiniteness of `inducedPredExogenousCov Spred` when `Spred.PosSemidef`. -/
theorem posSemidef_inducedPredExogenousCov (ιf : Type*) {ιp : Type*} [Finite ιf] [Finite ιp]
    {Spred : Matrix ιp ιp ℝ} (hSpred : Spred.PosSemidef) :
    (inducedPredExogenousCov (ιf := ιf) Spred).PosSemidef := by
  classical
  have := Fintype.ofFinite ιp
  let E : Matrix (ιf ⊕ ιp) ιp ℝ := Matrix.fromRows 0 1
  have hEq : inducedPredExogenousCov (ιf := ιf) Spred = E * Spred * Eᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, inducedPredExogenousCov_def]
    exact (fromRows_zero_one_mul_mul_transpose' (α := ιf) Spred).symm
  rw [hEq]
  exact hSpred.mul_mul_conjTranspose_same E

/-- Induced Gaussian behavior $(\widehat{\mathcal{B}}_L, \widehat{\Sigma}^{\mathrm{e}})$
constructed from $(\widehat{M}, \widehat{\Sigma}_{\mathrm{pred}})$ (`main.tex:525`). -/
noncomputable def inducedPredGaussianBehavior {ιf ιp : Type*} [Fintype ιf] [Fintype ιp]
    [DecidableEq ιf] [DecidableEq ιp]
    (Mhat : Matrix ιp ιf ℝ) (Spred : Matrix ιp ιp ℝ)
    (hSpred : Spred.PosSemidef) : GaussianBehavior (ιf ⊕ ιp) where
  behavior := inducedPredBehavior Mhat
  cov := inducedPredExogenousCov Spred
  cov_posSemidef := posSemidef_inducedPredExogenousCov ιf hSpred

/-- Definitional unfolding of `inducedPredGaussianBehavior`. -/
theorem inducedPredGaussianBehavior_def {ιf ιp : Type*} [Fintype ιf] [Fintype ιp]
    [DecidableEq ιf] [DecidableEq ιp]
    (Mhat : Matrix ιp ιf ℝ) (Spred : Matrix ιp ιp ℝ)
    (hSpred : Spred.PosSemidef) :
    inducedPredGaussianBehavior Mhat Spred hSpred =
      { behavior := inducedPredBehavior Mhat
        cov := inducedPredExogenousCov Spred
        cov_posSemidef := posSemidef_inducedPredExogenousCov ιf hSpred } := rfl

/-- Underlying subspace of `inducedPredGaussianBehavior`. -/
@[simp, grind =] theorem inducedPredGaussianBehavior_behavior {ιf ιp : Type*} [Fintype ιf]
    [Fintype ιp] [DecidableEq ιf] [DecidableEq ιp]
    (Mhat : Matrix ιp ιf ℝ) (Spred : Matrix ιp ιp ℝ)
    (hSpred : Spred.PosSemidef) :
    (inducedPredGaussianBehavior Mhat Spred hSpred).behavior = inducedPredBehavior Mhat := rfl

/-- Exogenous covariance of `inducedPredGaussianBehavior`. -/
@[simp, grind =] theorem inducedPredGaussianBehavior_cov {ιf ιp : Type*} [Fintype ιf]
    [Fintype ιp] [DecidableEq ιf] [DecidableEq ιp]
    (Mhat : Matrix ιp ιf ℝ) (Spred : Matrix ιp ιp ℝ)
    (hSpred : Spred.PosSemidef) :
    (inducedPredGaussianBehavior Mhat Spred hSpred).cov = inducedPredExogenousCov Spred := rfl

/-- Dimension formula $\dim \widehat{\mathcal{B}}_L = \mathrm{card}(\iota_{\mathrm{f}})$
(`main.tex:530`). -/
theorem finrank_inducedPredBehavior {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (Mhat : Matrix ιp ιf ℝ) :
    Module.finrank ℝ (inducedPredBehavior Mhat) = Fintype.card ιf := by
  have hinj : Function.Injective
      (Matrix.fromRows (1 : Matrix ιf ιf ℝ) Mhat).toEuclideanLin := by
    intro x y hxy
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (ιf ⊕ ιp) ↦ v (Sum.inl i)) hxy
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using hi
  rw [inducedPredBehavior_def, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]

private lemma fromRows_one_mul_mul_transpose {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    (Mhat : Matrix ιp ιf ℝ) (G : Matrix ιf ιf ℝ) :
    Matrix.fromRows (1 : Matrix ιf ιf ℝ) Mhat * G *
        (Matrix.fromRows (1 : Matrix ιf ιf ℝ) Mhat)ᵀ =
      Matrix.fromBlocks G (G * Mhatᵀ) (Mhat * G) (Mhat * G * Mhatᵀ) := by
  ext (i | i) (j | j)
  · simp [Matrix.mul_apply, Matrix.one_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Matrix.one_apply]
  · simp [Matrix.mul_apply]

private theorem inducedPredCov_eq_sampleJointCov {ιf ιp : Type*} [Fintype ιf] [DecidableEq ιf]
    {D : ℕ} (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ) :
    let E₁ : Matrix (ιf ⊕ ιp) ιf ℝ := Matrix.fromRows 1 (empPredMatrix Wfree Wdep)
    let Sff : Matrix ιf ιf ℝ := (1 / (D : ℝ)) • (Wfree * Wfreeᵀ)
    E₁ * Sff * E₁ᵀ + inducedPredExogenousCov (empPredCov D Wfree Wdep) =
      sampleJointCov Wfree Wdep := by
  intro E₁ Sff
  have hPinvHerm : (Wfree.pinv * Wfree)ᵀ = Wfree.pinv * Wfree :=
    (Matrix.isHermitian_pinv_mul Wfree).eq
  have hInner : Wfree * Wfree.pinv * Wfree = Wfree := Matrix.mul_pinv_mul_self Wfree
  have hBlock12 : (Wfree * Wfreeᵀ) * (empPredMatrix Wfree Wdep)ᵀ = Wfree * Wdepᵀ := by
    rw [empPredMatrix_def, Matrix.transpose_mul, ← Matrix.mul_assoc]
    congr 1
    calc Wfree * Wfreeᵀ * (Wfree.pinv)ᵀ
        = Wfree * (Wfreeᵀ * (Wfree.pinv)ᵀ) := Matrix.mul_assoc _ _ _
      _ = Wfree * (Wfree.pinv * Wfree)ᵀ := by rw [← Matrix.transpose_mul]
      _ = Wfree * (Wfree.pinv * Wfree) := by rw [hPinvHerm]
      _ = Wfree := by rw [← Matrix.mul_assoc, hInner]
  have hBlock21 : empPredMatrix Wfree Wdep * (Wfree * Wfreeᵀ) = Wdep * Wfreeᵀ := by
    have hT : Wfree.pinv * Wfree * Wfreeᵀ = Wfreeᵀ := by
      calc Wfree.pinv * Wfree * Wfreeᵀ
          = (Wfree.pinv * Wfree)ᵀ * Wfreeᵀ := by rw [hPinvHerm]
        _ = (Wfree * (Wfree.pinv * Wfree))ᵀ := by rw [← Matrix.transpose_mul]
        _ = (Wfree * Wfree.pinv * Wfree)ᵀ := by rw [← Matrix.mul_assoc]
        _ = Wfreeᵀ := by rw [hInner]
    calc Wdep * Wfree.pinv * (Wfree * Wfreeᵀ)
        = Wdep * (Wfree.pinv * Wfree * Wfreeᵀ) := by simp only [Matrix.mul_assoc]
      _ = Wdep * Wfreeᵀ := by rw [hT]
  have hBlock22 : empPredMatrix Wfree Wdep * (Wfree * Wfreeᵀ) * (empPredMatrix Wfree Wdep)ᵀ +
      Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ = Wdep * Wdepᵀ := by
    rw [hBlock21, empPredMatrix_def, Matrix.transpose_mul]
    have hT2 : Wfreeᵀ * (Wfree.pinv)ᵀ = Wfree.pinv * Wfree := by
      rw [← Matrix.transpose_mul, hPinvHerm]
    calc Wdep * Wfreeᵀ * ((Wfree.pinv)ᵀ * Wdepᵀ) + Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ
        = Wdep * (Wfreeᵀ * (Wfree.pinv)ᵀ) * Wdepᵀ + Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Wdep * (Wfree.pinv * Wfree) * Wdepᵀ + Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ := by
            rw [hT2]
      _ = (Wdep * (Wfree.pinv * Wfree) + Wdep * (1 - Wfree.pinv * Wfree)) * Wdepᵀ := by
            rw [← Matrix.add_mul]
      _ = Wdep * (Wfree.pinv * Wfree + (1 - Wfree.pinv * Wfree)) * Wdepᵀ := by
            rw [← Matrix.mul_add]
      _ = Wdep * Wdepᵀ := by rw [add_sub_cancel, Matrix.mul_one]
  have hSff_eq : E₁ * Sff * E₁ᵀ = (1 / (D : ℝ)) • (E₁ * (Wfree * Wfreeᵀ) * E₁ᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hSff_eq, empPredCov_def, show inducedPredExogenousCov ((1 / (D : ℝ)) •
      (Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ)) =
      (1 / (D : ℝ)) • inducedPredExogenousCov (Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ) from by
        ext (i | i) (j | j) <;> simp [inducedPredExogenousCov],
    ← smul_add, sampleJointCov_def]
  congr 1
  change E₁ * (Wfree * Wfreeᵀ) * E₁ᵀ +
      Matrix.fromBlocks 0 0 0 (Wdep * (1 - Wfree.pinv * Wfree) * Wdepᵀ) =
    stackRows Wfree Wdep * (stackRows Wfree Wdep)ᵀ
  rw [fromRows_one_mul_mul_transpose (empPredMatrix Wfree Wdep) (Wfree * Wfreeᵀ),
    Matrix.fromBlocks_add, add_zero, add_zero, add_zero, hBlock12, hBlock22]
  have h21' : empPredMatrix Wfree Wdep * (Wfree * Wfreeᵀ) = Wdep * Wfreeᵀ := hBlock21
  rw [h21']
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, stackRows_apply_inl, stackRows_apply_inr]

private theorem hasLaw_matrix_toEuclideanLin' {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ α} {S : Matrix α α ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (M : Matrix β α ℝ) :
    HasLaw (fun ω ↦ M.toEuclideanLin (X ω)) (multivariateGaussian 0 (M * S * Mᵀ)) P := by
  have hAff : HasLaw (fun z : EuclideanSpace ℝ α ↦ M.toEuclideanLin z + 0)
      (multivariateGaussian (M.toEuclideanLin 0 + 0) (M * S * Mᵀ))
      (multivariateGaussian 0 S) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hS M 0⟩
  simpa only [map_zero, add_zero, Function.comp_def] using hAff.comp hX

/-- Induced trajectory decomposition (`main.tex:520--528`):
$[w_{\mathrm{free}}; \widehat{M} w_{\mathrm{free}} + e_{\mathrm{pred}}] =
[w_{\mathrm{free}}; \widehat{M} w_{\mathrm{free}}] + [0; e_{\mathrm{pred}}]$
admits a Gaussian decomposition for `inducedPredGaussianBehavior`. -/
theorem hasGaussianDecomposition_inducedPredTrajectory {ιf ιp Ω : Type*} [Fintype ιf]
    [Fintype ιp] [DecidableEq ιf] [DecidableEq ιp] [MeasurableSpace Ω] {P : Measure Ω}
    (Mhat : Matrix ιp ιf ℝ) {Spred : Matrix ιp ιp ℝ} (hSpred : Spred.PosSemidef)
    {wfree : Ω → EuclideanSpace ℝ ιf} {epred : Ω → EuclideanSpace ℝ ιp}
    (hwfree : Measurable wfree) (hepredMeas : Measurable epred)
    (hepred : HasLaw epred (multivariateGaussian 0 Spred) P) :
    HasGaussianDecomposition (inducedPredGaussianBehavior Mhat Spred hSpred) P
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm
        (wfree ω, Mhat.toEuclideanLin (wfree ω) + epred ω)) := by
  let E₁ : Matrix (ιf ⊕ ιp) ιf ℝ := Matrix.fromRows 1 Mhat
  let E₂ : Matrix (ιf ⊕ ιp) ιp ℝ := Matrix.fromRows 0 1
  have h2 := hasLaw_matrix_toEuclideanLin' hSpred hepred E₂
  have h2Cov : E₂ * Spred * E₂ᵀ = inducedPredExogenousCov Spred :=
    fromRows_zero_one_mul_mul_transpose' Spred
  rw [h2Cov] at h2
  refine ⟨fun ω ↦ E₁.toEuclideanLin (wfree ω), fun ω ↦ E₂.toEuclideanLin (epred ω),
    E₁.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hwfree,
    E₂.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hepredMeas,
    ae_of_all P fun ω ↦ ⟨wfree ω, rfl⟩, h2, fun ω ↦ ?_⟩
  ext (i | j) <;>
    simp [E₁, E₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.sumEquivProd]

/-- Reproducing the sample joint covariance (`main.tex:529`): if
$w_{\mathrm{free}} \sim \mathcal{N}(0, \frac{1}{D} W^{\mathrm{free}} (W^{\mathrm{free}})^\top)$
and $e_{\mathrm{pred}} \sim \mathcal{N}(0, \widehat{\Sigma}_{\mathrm{pred}})$ are independent,
then $[w_{\mathrm{free}}; \widehat{M} w_{\mathrm{free}} + e_{\mathrm{pred}}] \sim
\mathcal{N}(0, \widehat{\Sigma}^w)$. -/
theorem hasLaw_inducedPredTrajectory {ιf ιp : Type*} [Fintype ιf] [Fintype ιp]
    [DecidableEq ιf] [DecidableEq ιp] {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Wfree : Matrix ιf (Fin D) ℝ) (Wdep : Matrix ιp (Fin D) ℝ)
    {wfree : Ω → EuclideanSpace ℝ ιf} {epred : Ω → EuclideanSpace ℝ ιp}
    (hwfree : HasLaw wfree
      (multivariateGaussian 0 ((1 / (D : ℝ)) • (Wfree * Wfreeᵀ))) P)
    (hepred : HasLaw epred (multivariateGaussian 0 (empPredCov D Wfree Wdep)) P)
    (hindep : IndepFun wfree epred P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd).symm
        (wfree ω, (empPredMatrix Wfree Wdep).toEuclideanLin (wfree ω) + epred ω))
      (multivariateGaussian 0 (sampleJointCov Wfree Wdep)) P := by
  let E₁ : Matrix (ιf ⊕ ιp) ιf ℝ := Matrix.fromRows 1 (empPredMatrix Wfree Wdep)
  let E₂ : Matrix (ιf ⊕ ιp) ιp ℝ := Matrix.fromRows 0 1
  let Sff : Matrix ιf ιf ℝ := (1 / (D : ℝ)) • (Wfree * Wfreeᵀ)
  have hSff : Sff.PosSemidef := by
    have hgram : (Wfree * Wfreeᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose Wfree
    exact hgram.smul (by positivity)
  have hSpred : (empPredCov D Wfree Wdep).PosSemidef := posSemidef_empPredCov D Wfree Wdep
  have h1 := hasLaw_matrix_toEuclideanLin' hSff hwfree E₁
  have h2 := hasLaw_matrix_toEuclideanLin' hSpred hepred E₂
  have h2Cov : E₂ * empPredCov D Wfree Wdep * E₂ᵀ =
      inducedPredExogenousCov (empPredCov D Wfree Wdep) :=
    fromRows_zero_one_mul_mul_transpose' (empPredCov D Wfree Wdep)
  rw [h2Cov] at h2
  have hindep' : IndepFun (fun ω ↦ E₁.toEuclideanLin (wfree ω))
      (fun ω ↦ E₂.toEuclideanLin (epred ω)) P :=
    hindep.comp (by fun_prop) (by fun_prop)
  have hSum := hasLaw_add_of_indepFun_multivariateGaussian
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSff.mul_mul_conjTranspose_same E₁)
    (posSemidef_inducedPredExogenousCov ιf hSpred) h1 h2 hindep'
  rw [inducedPredCov_eq_sampleJointCov] at hSum
  have hVec : (fun ω ↦ E₁.toEuclideanLin (wfree ω) + E₂.toEuclideanLin (epred ω)) =
      fun ω ↦ (EuclideanSpace.sumEquivProd).symm
        (wfree ω, (empPredMatrix Wfree Wdep).toEuclideanLin (wfree ω) + epred ω) := by
    ext ω (i | j) <;>
      simp [E₁, E₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.sumEquivProd]
  rwa [hVec] at hSum

/-- Remark 1 (first part, `main.tex:535`): when every column of $W$ lies in `gb.behavior`
(in particular when $\Sigma^{\mathrm{e}} = 0$ and the data columns lie in $\mathcal{B}_L$),
$\mathrm{im}(\widehat{\Sigma}^w) \subseteq \mathcal{B}_L$. -/
theorem range_sampleCov_le_behavior_of_cols_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (gb : GaussianBehavior ι) (W : Matrix ι (Fin D) ℝ)
    (hcols : ∀ j : Fin D, WithLp.toLp 2 (fun i ↦ W i j) ∈ gb.behavior) :
    LinearMap.range ((1 / (D : ℝ)) • (W * Wᵀ)).toEuclideanLin ≤ gb.behavior := by
  rintro _ ⟨v, rfl⟩
  have heq : ((1 / (D : ℝ)) • (W * Wᵀ)).toEuclideanLin v =
      ∑ j : Fin D, ((1 / (D : ℝ)) * (Wᵀ *ᵥ v) j) • WithLp.toLp 2 (fun i ↦ W i j) := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, WithLp.ofLp_toLp]
    rw [Finset.mul_sum]
    calc ∑ x : ι, 1 / (D : ℝ) * ((∑ j : Fin D, W i j * W x j) * v x)
        = ∑ x : ι, ∑ j : Fin D, (1 / (D : ℝ) * (Wᵀ j x * v x)) * W i j := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [Matrix.transpose_apply]
            ring
      _ = ∑ j : Fin D, ∑ x : ι, (1 / (D : ℝ) * (Wᵀ j x * v x)) * W i j := Finset.sum_comm
      _ = ∑ j : Fin D, (1 / (D : ℝ) * ∑ x : ι, Wᵀ j x * v x) * W i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcols j)

/-- Remark 1 (second part, `main.tex:537--539`): partitioning
$w_{\mathrm{free}} = [w_{\mathrm{ini}}^\top \; u_{\mathrm{f}}^\top]^\top$ and
$w_{\mathrm{dep}} = y_{\mathrm{f}}$, the empirical predictor $\widehat{M}$ coincides with the
subspace predictor (`subspacePredictor`). -/
theorem empPredMatrix_subspacePredictor {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) :
    (empPredMatrix (stackRows (pastDataBlock W) (futureInputDataBlock W))
        (futureOutputDataBlock W)).toEuclideanLin
      ((EuclideanSpace.sumEquivProd).symm (wi, uf)) =
      subspacePredictor W wi uf := by
  ext k
  simp [empPredMatrix_def, subspacePredictor_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, EuclideanSpace.sumEquivProd]

end PredictiveDistribution

/-! ### 3. Finite-Sample Confidence Ellipsoids and Epistemic Decay (Subsection 4.2) -/

section ConfidenceEllipsoid

/-- Finite-sample confidence ellipsoid scaling factor
$r(\varepsilon) = \frac{D (q L - d)}{D - q L + 1} F_{q L - d,\, D - q L + 1}^{-1}(1 - \varepsilon)$
for $d$-dimensional free variables and $(q L - d)$-dimensional dependent variables from $D$
independent trajectory samples (Lemma 1). -/
noncomputable def confidenceEllipsoidRadius (q L d D : ℕ) (ε : ℝ) : ℝ :=
  ((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - q * L + 1 : ℕ) : ℝ)) *
    (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
      ((D - q * L + 1 : ℕ) : ℝ)).quantile (1 - ε)

/-- Definitional unfolding of `confidenceEllipsoidRadius`. -/
theorem confidenceEllipsoidRadius_def (q L d D : ℕ) (ε : ℝ) :
    confidenceEllipsoidRadius q L d D ε =
      ((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - q * L + 1 : ℕ) : ℝ)) *
        (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
          ((D - q * L + 1 : ℕ) : ℝ)).quantile (1 - ε) := rfl

/-- Lemma 1 (joint random-design formulation):
for i.i.d. zero-mean Gaussian trajectories $w_0, W_{\cdot, 1}, \dots, W_{\cdot, D} \sim
\mathcal{N}(0, \Sigma^w)$ with $\Sigma^w \succ 0$, $d + 1 \le q L$, $q L + 1 \le D$, and
$\varepsilon \in (0, 1)$, the prediction ellipsoid has exact probability $1 - \varepsilon$. -/
theorem measureReal_confidenceEllipsoid_joint_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q L d D : ℕ}
    (hd : d + 1 ≤ q * L) (hD : q * L + 1 ≤ D)
    {SigmaW : Matrix (Fin d ⊕ Fin (q * L - d)) (Fin d ⊕ Fin (q * L - d)) ℝ}
    (hSigmaW : SigmaW.PosDef)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin (q * L - d)))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin (q * L - d)))
    (hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P)
    (hw₀ : HasLaw w₀ (multivariateGaussian 0 SigmaW) P)
    (hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 SigmaW) P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let Wfree : Ω → Matrix (Fin d) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
    let Wdep : Ω → Matrix (Fin (q * L - d)) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
    let wfree : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ w₀ ω (Sum.inl i)
    let wdep : Ω → EuclideanSpace ℝ (Fin (q * L - d)) :=
      fun ω ↦ WithLp.toLp 2 fun j : Fin (q * L - d) ↦ w₀ ω (Sum.inr j)
    P.real {ω | weightedSqNorm (empPredCov D (Wfree ω) (Wdep ω))⁻¹
        (wdep ω - (empPredMatrix (Wfree ω) (Wdep ω)).toEuclideanLin (wfree ω)) ≤
      (1 + weightedSqNorm (Wfree ω * (Wfree ω)ᵀ)⁻¹ (wfree ω)) *
        confidenceEllipsoidRadius q L d D ε} = 1 - ε := by
  intro Wfree Wdep wfree wdep
  have hp : 1 ≤ q * L - d := by omega
  have hdp : d + (q * L - d) = q * L := by omega
  have hdpD : d + (q * L - d) ≤ D := by omega
  have hcov := ProbabilityTheory.measureReal_multivariateRegressionPredEllipsoid_joint_eq
    (P := P) hp hdpD hSigmaW w₀ W hindep hw₀ hW hε
  have hSff : (covFreeBlock SigmaW).PosDef := hSigmaW.submatrix Sum.inl_injective
  have hae_Wfree : ∀ᵐ ω ∂P, (Wfree ω * (Wfree ω)ᵀ).PosDef := by
    let Pinl : Matrix (Fin d) (Fin d ⊕ Fin (q * L - d)) ℝ :=
      Matrix.of fun i r ↦ Sum.elim (fun i' ↦ if i = i' then 1 else 0) (fun _ ↦ 0) r
    have hPinl_cov : Pinl * SigmaW * Pinlᵀ = covFreeBlock SigmaW := by
      ext i j
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, Pinl,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
        mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, one_mul,
        zero_mul, covFreeBlock_apply]
    have hcol_law : ∀ k : Fin D,
        HasLaw (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ W k ω (Sum.inl i))
          (multivariateGaussian 0 (covFreeBlock SigmaW)) P := by
      intro k
      have heq : (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ W k ω (Sum.inl i)) =
          fun ω ↦ Pinl.toEuclideanLin (W k ω) := by
        ext ω i; simp [Pinl, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [heq, ← hPinl_cov]
      exact hasLaw_matrix_toEuclideanLin' hSigmaW.posSemidef (hW k) Pinl
    have hcol_indep : iIndepFun
        (fun k ω ↦ WithLp.toLp 2 fun i : Fin d ↦ W k ω (Sum.inl i)) P :=
      (hindep.precomp (Option.some_injective (α := Fin D))).comp
        (fun _ v ↦ WithLp.toLp 2 fun i : Fin d ↦ v (Sum.inl i))
        (fun _ ↦ (PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (Sum.inl i)).measurable))
    let G : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
      fun ω ↦ TauCeti.Probability.wishartGram
        (fun k : Fin D ↦ WithLp.toLp 2 fun i : Fin d ↦ W k ω (Sum.inl i))
    have hG_law : HasLaw G (TauCeti.Probability.wishartGramMeasure D (covFreeBlock SigmaW)) P :=
      TauCeti.Probability.hasLaw_wishartGram_gaussian hcol_law hcol_indep
    have hae_G : ∀ᵐ ω ∂P, (G ω : Matrix (Fin d) (Fin d) ℝ).PosDef :=
      (hG_law.ae_iff (TauCeti.measurableSet_posDefMatrix d).mem).mpr
        (TauCeti.Probability.ae_posDef_wishartGramMeasure hSff (by omega))
    filter_upwards [hae_G] with ω hω
    have hEq : (G ω : Matrix (Fin d) (Fin d) ℝ) = Wfree ω * (Wfree ω)ᵀ := by
      ext i j
      simp [G, TauCeti.Probability.coe_wishartGram, Wfree, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Matrix.mul_apply]
    rwa [← hEq]
  have hset_ae :
      {ω | weightedSqNorm (empPredCov D (Wfree ω) (Wdep ω))⁻¹
          (wdep ω - (empPredMatrix (Wfree ω) (Wdep ω)).toEuclideanLin (wfree ω)) ≤
        (1 + weightedSqNorm (Wfree ω * (Wfree ω)ᵀ)⁻¹ (wfree ω)) *
          confidenceEllipsoidRadius q L d D ε} =ᵐ[P]
      {ω | ⟪wdep ω - (multivariateRegressionOLS (Wfree ω) (Wdep ω)).toEuclideanLin (wfree ω),
          (multivariateRegressionSampleCov (Wfree ω) (Wdep ω))⁻¹.toEuclideanLin
            (wdep ω - (multivariateRegressionOLS (Wfree ω) (Wdep ω)).toEuclideanLin (wfree ω))⟫_ℝ ≤
        ((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - (d + (q * L - d)) + 1 : ℕ) : ℝ)) *
          (1 + ⟪wfree ω, (Wfree ω * (Wfree ω)ᵀ)⁻¹.toEuclideanLin (wfree ω)⟫_ℝ) *
          (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
            ((D - (d + (q * L - d)) + 1 : ℕ) : ℝ)).quantile (1 - ε)} := by
    filter_upwards [hae_Wfree] with ω hWω
    rw [weightedSqNorm_def, weightedSqNorm_def, confidenceEllipsoidRadius_def, empPredMatrix_def,
      empPredCov_def, hdp]
    rw [← ProbabilityTheory.multivariateRegressionOLS_eq_mul_pinv hWω (Wdep ω),
      ← ProbabilityTheory.multivariateRegressionSampleCov_eq_pinv hWω (Wdep ω)]
    have hcomm :
        (1 + ⟪wfree ω, (Wfree ω * (Wfree ω)ᵀ)⁻¹.toEuclideanLin (wfree ω)⟫_ℝ) *
          (((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - q * L + 1 : ℕ) : ℝ)) *
            (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
              ((D - q * L + 1 : ℕ) : ℝ)).quantile (1 - ε)) =
        ((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - q * L + 1 : ℕ) : ℝ)) *
          (1 + ⟪wfree ω, (Wfree ω * (Wfree ω)ᵀ)⁻¹.toEuclideanLin (wfree ω)⟫_ℝ) *
          (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
            ((D - q * L + 1 : ℕ) : ℝ)).quantile (1 - ε) := by
      ring
    rw [hcomm]
  rw [measureReal_congr hset_ae]
  exact hcov

/-- Lemma 1 (fixed-design conditional formulation):
given fixed $w_{\mathrm{free}}$ and $W^{\mathrm{free}}$ with
$W^{\mathrm{free}} (W^{\mathrm{free}})^\top \succ 0$, and i.i.d. residual noises
$e_0, E_{\cdot, 1}, \dots, E_{\cdot, D} \sim \mathcal{N}(0, \Sigma_{\mathrm{pred}})$ with
$\Sigma_{\mathrm{pred}} \succ 0$, the prediction ellipsoid has exact probability $1 - \varepsilon$.
-/
theorem measureReal_confidenceEllipsoid_fixed_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q L d D : ℕ}
    (hd : d + 1 ≤ q * L) (hD : q * L + 1 ≤ D)
    {Wfree : Matrix (Fin d) (Fin D) ℝ} (hWfree : (Wfree * Wfreeᵀ).PosDef)
    {Spred : Matrix (Fin (q * L - d)) (Fin (q * L - d)) ℝ} (hSpred : Spred.PosDef)
    (M : Matrix (Fin (q * L - d)) (Fin d) ℝ)
    (E : Fin D → Ω → EuclideanSpace ℝ (Fin (q * L - d)))
    (e₀ : Ω → EuclideanSpace ℝ (Fin (q * L - d)))
    (hindep : iIndepFun (fun k ↦ Option.elim k e₀ E) P)
    (he₀ : HasLaw e₀ (multivariateGaussian 0 Spred) P)
    (hE : ∀ k, HasLaw (E k) (multivariateGaussian 0 Spred) P)
    (wfree : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let Wdep : Ω → Matrix (Fin (q * L - d)) (Fin D) ℝ :=
      fun ω ↦ M * Wfree + Matrix.of fun i k ↦ E k ω i
    let wdep : Ω → EuclideanSpace ℝ (Fin (q * L - d)) :=
      fun ω ↦ M.toEuclideanLin wfree + e₀ ω
    P.real {ω | weightedSqNorm (empPredCov D Wfree (Wdep ω))⁻¹
        (wdep ω - (empPredMatrix Wfree (Wdep ω)).toEuclideanLin wfree) ≤
      (1 + weightedSqNorm (Wfree * Wfreeᵀ)⁻¹ wfree) *
        confidenceEllipsoidRadius q L d D ε} = 1 - ε := by
  intro Wdep wdep
  have hp : 1 ≤ q * L - d := by omega
  have hdp : d + (q * L - d) = q * L := by omega
  have hdpD : d + (q * L - d) ≤ D := by omega
  have hcov := ProbabilityTheory.measureReal_multivariateRegressionPredEllipsoid_eq
    (P := P) hp hdpD hWfree hSpred M E e₀ hindep he₀ hE wfree hε
  have hset :
      {ω | weightedSqNorm (empPredCov D Wfree (Wdep ω))⁻¹
          (wdep ω - (empPredMatrix Wfree (Wdep ω)).toEuclideanLin wfree) ≤
        (1 + weightedSqNorm (Wfree * Wfreeᵀ)⁻¹ wfree) *
          confidenceEllipsoidRadius q L d D ε} =
      {ω | ⟪wdep ω - (multivariateRegressionOLS Wfree (Wdep ω)).toEuclideanLin wfree,
          (multivariateRegressionSampleCov Wfree (Wdep ω))⁻¹.toEuclideanLin
            (wdep ω - (multivariateRegressionOLS Wfree (Wdep ω)).toEuclideanLin wfree)⟫_ℝ ≤
        ((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - (d + (q * L - d)) + 1 : ℕ) : ℝ)) *
          (1 + ⟪wfree, (Wfree * Wfreeᵀ)⁻¹.toEuclideanLin wfree⟫_ℝ) *
          (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
            ((D - (d + (q * L - d)) + 1 : ℕ) : ℝ)).quantile (1 - ε)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [weightedSqNorm_def, weightedSqNorm_def, confidenceEllipsoidRadius_def, empPredMatrix_def,
      empPredCov_def, hdp]
    rw [← ProbabilityTheory.multivariateRegressionOLS_eq_mul_pinv hWfree (Wdep ω),
      ← ProbabilityTheory.multivariateRegressionSampleCov_eq_pinv hWfree (Wdep ω)]
    have hcomm :
        (1 + ⟪wfree, (Wfree * Wfreeᵀ)⁻¹.toEuclideanLin wfree⟫_ℝ) *
          (((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - q * L + 1 : ℕ) : ℝ)) *
            (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
              ((D - q * L + 1 : ℕ) : ℝ)).quantile (1 - ε)) =
        ((D : ℝ) * ((q * L - d : ℕ) : ℝ) / ((D - q * L + 1 : ℕ) : ℝ)) *
          (1 + ⟪wfree, (Wfree * Wfreeᵀ)⁻¹.toEuclideanLin wfree⟫_ℝ) *
          (TauCeti.Probability.fisherSnedecorMeasure ((q * L - d : ℕ) : ℝ)
            ((D - q * L + 1 : ℕ) : ℝ)).quantile (1 - ε) := by
      ring
    rw [hcomm]
  rw [hset]
  exact hcov

/-- Scaling identity for the epistemic quadratic form (`main.tex:571--572`): for $S_0 \succ 0$ and
$D > 0$, $\|w_{\mathrm{free}}\|_{(D S_0)^{-1}}^2 = \frac{1}{D} \|w_{\mathrm{free}}\|_{S_0^{-1}}^2$.
-/
theorem weightedSqNorm_inv_smul_posDef {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) {D : ℕ} (hD : 0 < D) (wfree : EuclideanSpace ℝ (Fin d)) :
    weightedSqNorm (((D : ℝ) • S₀)⁻¹) wfree = (1 / (D : ℝ)) * weightedSqNorm S₀⁻¹ wfree := by
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  rw [inv_smul_posDef' (D : ℝ) hD_ne hS₀, weightedSqNorm_smul_left, one_div]

/-- Asymptotic epistemic uncertainty decay (`main.tex:571--573`): as $D \to \infty$,
$\|w_{\mathrm{free}}\|_{(D S_0)^{-1}}^2 \to 0$. -/
theorem tendsto_weightedSqNorm_inv_smul_atTop {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (wfree : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun D : ℕ ↦ weightedSqNorm (((D : ℝ) • S₀)⁻¹) wfree) atTop (𝓝 0) := by
  have hlim : Tendsto (fun D : ℕ ↦ (1 / (D : ℝ)) * weightedSqNorm S₀⁻¹ wfree) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (weightedSqNorm S₀⁻¹ wfree)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  exact (weightedSqNorm_inv_smul_posDef hS₀ hD wfree).symm

end ConfidenceEllipsoid

/-! ### 4. Incorporating Uncertain Forecasts and Random-Walk Forecast Errors (Subsection 4.3) -/

section ForecastUncertainty

/-- Embeds forecast error $e_v \in \mathbb{R}^{\iota_v}$ into the forecast slot of the augmented
trajectory space $\mathbb{R}^{\iota_{\mathrm{base}} \oplus \iota_v}$ as
$\begin{bmatrix} 0 \\ e_v \end{bmatrix}$ (`main.tex:600--602`). -/
noncomputable def embedForecastNoise {ι_base ι_v : Type*} [Fintype ι_base] [Fintype ι_v]
    (ev : EuclideanSpace ℝ ι_v) : EuclideanSpace ℝ (ι_base ⊕ ι_v) :=
  (EuclideanSpace.sumEquivProd).symm (0, ev)

/-- Base-coordinate evaluation of `embedForecastNoise`. -/
@[simp, grind =] lemma embedForecastNoise_inl {ι_base ι_v : Type*} [Fintype ι_base] [Fintype ι_v]
    (ev : EuclideanSpace ℝ ι_v) (i : ι_base) :
    embedForecastNoise (ι_base := ι_base) ev (Sum.inl i) = 0 := rfl

/-- Forecast-coordinate evaluation of `embedForecastNoise`. -/
@[simp, grind =] lemma embedForecastNoise_inr {ι_base ι_v : Type*} [Fintype ι_base] [Fintype ι_v]
    (ev : EuclideanSpace ℝ ι_v) (j : ι_v) :
    embedForecastNoise (ι_base := ι_base) ev (Sum.inr j) = ev j := rfl

/-- Measurability of `embedForecastNoise`. -/
@[fun_prop] lemma measurable_embedForecastNoise {ι_base ι_v : Type*} [Fintype ι_base]
    [Fintype ι_v] :
    Measurable (embedForecastNoise (ι_base := ι_base) (ι_v := ι_v)) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι_base) (κ := ι_v)).symm.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)

/-- Block-diagonal covariance $\begin{bmatrix} 0 & 0 \\ 0 & \Sigma^v \end{bmatrix}$ induced on
$\mathbb{R}^{\iota_{\mathrm{base}} \oplus \iota_v}$ by forecast error covariance $\Sigma^v$. -/
def embedForecastCov (ι_base : Type*) {ι_v : Type*}
    (SigmaV : Matrix ι_v ι_v ℝ) : Matrix (ι_base ⊕ ι_v) (ι_base ⊕ ι_v) ℝ :=
  Matrix.fromBlocks (0 : Matrix ι_base ι_base ℝ) 0 0 SigmaV

/-- Definitional unfolding of `embedForecastCov`. -/
theorem embedForecastCov_def (ι_base : Type*) {ι_v : Type*}
    (SigmaV : Matrix ι_v ι_v ℝ) :
    embedForecastCov ι_base SigmaV =
      Matrix.fromBlocks (0 : Matrix ι_base ι_base ℝ) 0 0 SigmaV := rfl

/-- Embedding a positive-semidefinite forecast covariance preserves positive semidefiniteness. -/
theorem posSemidef_embedForecastCov (ι_base : Type*) {ι_v : Type*} [Finite ι_base] [Finite ι_v]
    {SigmaV : Matrix ι_v ι_v ℝ} (hSigmaV : SigmaV.PosSemidef) :
    (embedForecastCov ι_base SigmaV).PosSemidef := by
  classical
  have := Fintype.ofFinite ι_v
  let E : Matrix (ι_base ⊕ ι_v) ι_v ℝ := Matrix.fromRows 0 1
  have hEq : embedForecastCov ι_base SigmaV = E * SigmaV * Eᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, embedForecastCov_def]
    exact (fromRows_zero_one_mul_mul_transpose' (α := ι_base) SigmaV).symm
  rw [hEq]
  exact hSigmaV.mul_mul_conjTranspose_same E

/-- Law of the embedded forecast noise vector `embedForecastNoise ∘ ev`. -/
theorem hasLaw_embedForecastNoise {ι_base ι_v Ω : Type*} [Fintype ι_base] [Fintype ι_v]
    [DecidableEq ι_base] [DecidableEq ι_v] [MeasurableSpace Ω] {P : Measure Ω}
    {SigmaV : Matrix ι_v ι_v ℝ} (hSigmaV : SigmaV.PosSemidef)
    {ev : Ω → EuclideanSpace ℝ ι_v}
    (hev : HasLaw ev (multivariateGaussian 0 SigmaV) P) :
    HasLaw (fun ω ↦ embedForecastNoise (ι_base := ι_base) (ev ω))
      (multivariateGaussian 0 (embedForecastCov ι_base SigmaV)) P := by
  let E : Matrix (ι_base ⊕ ι_v) ι_v ℝ := Matrix.fromRows 0 1
  have hFun : (fun ω ↦ embedForecastNoise (ι_base := ι_base) (ev ω)) =
      fun ω ↦ E.toEuclideanLin (ev ω) := by
    ext ω (i | j) <;>
      simp [E, embedForecastNoise, Matrix.toLpLin_apply, EuclideanSpace.sumEquivProd]
  rw [hFun, show embedForecastCov ι_base SigmaV = E * SigmaV * Eᵀ from
    (fromRows_zero_one_mul_mul_transpose' SigmaV).symm]
  exact hasLaw_matrix_toEuclideanLin' hSigmaV hev E

/-- Gaussian behavior obtained by lumping forecast error covariance $\Sigma^v$ into the exogenous
noise covariance $\Sigma^{\mathrm{e}}$ (`main.tex:603`). -/
def forecastAugmentedGaussianBehavior {ι_base ι_v : Type*} [Fintype ι_base] [Fintype ι_v]
    [DecidableEq ι_base] [DecidableEq ι_v]
    (gb : GaussianBehavior (ι_base ⊕ ι_v)) (SigmaV : Matrix ι_v ι_v ℝ)
    (hSigmaV : SigmaV.PosSemidef) : GaussianBehavior (ι_base ⊕ ι_v) where
  behavior := gb.behavior
  cov := gb.cov + embedForecastCov ι_base SigmaV
  cov_posSemidef := gb.cov_posSemidef.add (posSemidef_embedForecastCov ι_base hSigmaV)

/-- Nominal subspace of `forecastAugmentedGaussianBehavior`. -/
@[simp, grind =] theorem forecastAugmentedGaussianBehavior_behavior {ι_base ι_v : Type*}
    [Fintype ι_base] [Fintype ι_v] [DecidableEq ι_base] [DecidableEq ι_v]
    (gb : GaussianBehavior (ι_base ⊕ ι_v)) (SigmaV : Matrix ι_v ι_v ℝ)
    (hSigmaV : SigmaV.PosSemidef) :
    (forecastAugmentedGaussianBehavior gb SigmaV hSigmaV).behavior = gb.behavior := rfl

/-- Exogenous covariance of `forecastAugmentedGaussianBehavior`. -/
@[simp, grind =] theorem forecastAugmentedGaussianBehavior_cov {ι_base ι_v : Type*}
    [Fintype ι_base] [Fintype ι_v] [DecidableEq ι_base] [DecidableEq ι_v]
    (gb : GaussianBehavior (ι_base ⊕ ι_v)) (SigmaV : Matrix ι_v ι_v ℝ)
    (hSigmaV : SigmaV.PosSemidef) :
    (forecastAugmentedGaussianBehavior gb SigmaV hSigmaV).cov =
      gb.cov + embedForecastCov ι_base SigmaV := rfl

/-- Lumping forecast uncertainty into the exogenous noise (`main.tex:595--605`): if
$w_{\mathrm{true}} = \overline{w} + e$ admits a Gaussian decomposition for
$(\mathcal{B}_L, \Sigma^{\mathrm{e}})$ and $e_v \sim \mathcal{N}(0, \Sigma^v)$ is independent of
$e$, then the proxy trajectory $w_{\mathrm{proxy}} = w_{\mathrm{true}} + [0; e_v]$ admits a
Gaussian decomposition for $(\mathcal{B}_L, \Sigma^{\mathrm{e}} + \mathrm{diag}(0, \Sigma^v))$. -/
theorem hasGaussianDecomposition_proxyTrajectory {ι_base ι_v Ω : Type*}
    [Fintype ι_base] [Fintype ι_v] [DecidableEq ι_base] [DecidableEq ι_v]
    [MeasurableSpace Ω] {P : Measure Ω}
    {gb : GaussianBehavior (ι_base ⊕ ι_v)}
    {SigmaV : Matrix ι_v ι_v ℝ} (hSigmaV : SigmaV.PosSemidef)
    {wTrue wBar e : Ω → EuclideanSpace ℝ (ι_base ⊕ ι_v)}
    {ev : Ω → EuclideanSpace ℝ ι_v}
    (hwBar : Measurable wBar) (he : Measurable e)
    (hmem : ∀ᵐ ω ∂P, wBar ω ∈ gb.behavior)
    (heLaw : HasLaw e (multivariateGaussian 0 gb.cov) P)
    (hsum : ∀ ω, wTrue ω = wBar ω + e ω)
    (hev : Measurable ev)
    (hevLaw : HasLaw ev (multivariateGaussian 0 SigmaV) P)
    (hindep : IndepFun e ev P) :
    HasGaussianDecomposition (forecastAugmentedGaussianBehavior gb SigmaV hSigmaV) P
      (fun ω ↦ wTrue ω + embedForecastNoise (ev ω)) := by
  have hevEmbed := hasLaw_embedForecastNoise (ι_base := ι_base) hSigmaV hevLaw
  have hindepEmbed : IndepFun e (fun ω ↦ embedForecastNoise (ι_base := ι_base) (ev ω)) P :=
    hindep.comp measurable_id measurable_embedForecastNoise
  have hNoiseLaw := hasLaw_add_of_indepFun_multivariateGaussian gb.cov_posSemidef
    (posSemidef_embedForecastCov ι_base hSigmaV) heLaw hevEmbed hindepEmbed
  refine ⟨wBar, fun ω ↦ e ω + embedForecastNoise (ev ω), hwBar,
    he.add (measurable_embedForecastNoise.comp hev), hmem, hNoiseLaw, fun ω ↦ ?_⟩
  change wTrue ω + embedForecastNoise (ev ω) = wBar ω + (e ω + embedForecastNoise (ev ω))
  rw [hsum ω, add_assoc]

/-- Cumulative random-walk forecast error $S_k = \sum_{j \le k} e_j$ over horizon `Tf`
(`main.tex:1107`). -/
noncomputable def cumulativeForecastError {Tf : ℕ} {Ω : Type*}
    (e : Fin Tf → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin Tf) :=
  WithLp.toLp 2 fun k : Fin Tf ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin Tf ↦ j.1 ≤ k.1), e j ω

/-- Coordinate evaluation of `cumulativeForecastError`. -/
@[simp, grind =] lemma cumulativeForecastError_apply {Tf : ℕ} {Ω : Type*}
    (e : Fin Tf → Ω → ℝ) (ω : Ω) (k : Fin Tf) :
    cumulativeForecastError e ω k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin Tf ↦ j.1 ≤ k.1), e j ω := rfl

/-- Random-walk cumulative covariance matrix with $(a, b)$ entry
$\sigma^2 (\min(a, b) + 1)$ (`main.tex:1107--1109`). -/
def randomWalkCov (Tf : ℕ) (σ : ℝ) : Matrix (Fin Tf) (Fin Tf) ℝ :=
  Matrix.of fun a b ↦ σ ^ 2 * ((min a.1 b.1 + 1 : ℕ) : ℝ)

/-- Entrywise evaluation of `randomWalkCov`. -/
@[simp, grind =] lemma randomWalkCov_apply (Tf : ℕ) (σ : ℝ) (a b : Fin Tf) :
    randomWalkCov Tf σ a b = σ ^ 2 * ((min a.1 b.1 + 1 : ℕ) : ℝ) := rfl

private def lowerTriOnesMatrix (Tf : ℕ) : Matrix (Fin Tf) (Fin Tf) ℝ :=
  Matrix.of fun k j ↦ if j.1 ≤ k.1 then 1 else 0

private lemma lowerTriOnesMatrix_mul_smul_one_mul_transpose (Tf : ℕ) (σ : ℝ) :
    lowerTriOnesMatrix Tf * (σ ^ 2 • (1 : Matrix (Fin Tf) (Fin Tf) ℝ)) *
      (lowerTriOnesMatrix Tf)ᵀ = randomWalkCov Tf σ := by
  ext a b
  simp only [lowerTriOnesMatrix, randomWalkCov, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hterm (x : Fin Tf) :
      (∑ x_1 : Fin Tf, (if x_1.1 ≤ a.1 then (1 : ℝ) else 0) *
        (σ ^ 2 * if x_1 = x then 1 else 0)) * (if x.1 ≤ b.1 then 1 else 0) =
      if x.1 ≤ min a.1 b.1 then σ ^ 2 else 0 := by
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ x) h)]
    by_cases ha : x.1 ≤ a.1 <;> by_cases hb : x.1 ≤ b.1 <;> simp [ha, hb, Nat.le_min]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : Fin Tf ↦ x.1 ≤ min a.1 b.1)).card =
      min a.1 b.1 + 1 := by
    have hlt : min a.1 b.1 + 1 ≤ Tf := by omega
    rw [show (Finset.univ.filter (fun x : Fin Tf ↦ x.1 ≤ min a.1 b.1)) =
        Finset.univ.filter (fun x : Fin Tf ↦ x.1 < min a.1 b.1 + 1) from by
          ext x; simp,
      Fin.card_filter_val_lt]
    exact min_eq_right hlt
  rw [hcard]; ring

private lemma hasLaw_toLp_iIndepFun_gaussianReal {Tf : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (σ : ℝ)
    {e : Fin Tf → Ω → ℝ} (hmeas : ∀ j, Measurable (e j))
    (hindep : iIndepFun e P)
    (hlaw : ∀ j, HasLaw (e j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun j : Fin Tf ↦ e j ω)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin Tf) (Fin Tf) ℝ))) P := by
  let X : Ω → EuclideanSpace ℝ (Fin Tf) := fun ω ↦ WithLp.toLp 2 fun j : Fin Tf ↦ e j ω
  have hXmeas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : Fin Tf ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hmeas)
  refine ⟨hXmeas.aemeasurable, ?_⟩
  have hProb : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext z
  have hChar1 : charFun (P.map X) z =
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun j : Fin Tf ↦ e j ω))) z := rfl
  have hCharPi : charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun j : Fin Tf ↦ e j ω))) z =
      ∏ j : Fin Tf, charFun (P.map (e j)) (z j) :=
    (iIndepFun_iff_charFun_pi (fun j ↦ (hmeas j).aemeasurable)).mp hindep z
  have hS : (σ ^ 2 • (1 : Matrix (Fin Tf) (Fin Tf) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [hChar1, hCharPi, charFun_multivariateGaussian hS]
  have hTerm (j : Fin Tf) : charFun (P.map (e j)) (z j) =
      Complex.exp (- (((σ ^ 2 * (z j) ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [(hlaw j).map_eq]
    have hcg := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ))
      (v := (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) (z j)
    rw [hcg]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 2
    norm_cast
  simp_rw [hTerm, ← Complex.exp_sum]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 3
  simp [dotProduct, Matrix.mulVec, Matrix.one_apply, sq, mul_left_comm]

/-- Random-walk cumulative forecast error law (`main.tex:1107--1109`): if $e_j \sim
\mathcal{N}(0, \sigma^2)$ are i.i.d. increments for $j \in \mathrm{Fin}\, T_{\mathrm{f}}$, then
$S_k = \sum_{j \le k} e_j$ is centered multivariate Gaussian with covariance
$\mathrm{Cov}(S_a, S_b) = \sigma^2 (\min(a, b) + 1)$. -/
theorem hasLaw_cumulativeForecastError {Tf : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (σ : ℝ)
    {e : Fin Tf → Ω → ℝ} (hmeas : ∀ j, Measurable (e j))
    (hindep : iIndepFun e P)
    (hlaw : ∀ j, HasLaw (e j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (cumulativeForecastError e) (multivariateGaussian 0 (randomWalkCov Tf σ)) P := by
  have hBase := hasLaw_toLp_iIndepFun_gaussianReal σ hmeas hindep hlaw
  have hS : (σ ^ 2 • (1 : Matrix (Fin Tf) (Fin Tf) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hLin : cumulativeForecastError e =
      fun ω ↦ (lowerTriOnesMatrix Tf).toEuclideanLin
        (WithLp.toLp 2 fun j : Fin Tf ↦ e j ω) := by
    ext ω k
    simp [cumulativeForecastError_apply, lowerTriOnesMatrix, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_filter]
  rw [hLin, ← lowerTriOnesMatrix_mul_smul_one_mul_transpose Tf σ]
  exact hasLaw_matrix_toEuclideanLin' hS hBase (lowerTriOnesMatrix Tf)

/-- The random-walk cumulative covariance matrix `randomWalkCov Tf σ` is positive semidefinite. -/
theorem posSemidef_randomWalkCov (Tf : ℕ) (σ : ℝ) : (randomWalkCov Tf σ).PosSemidef := by
  rw [← lowerTriOnesMatrix_mul_smul_one_mul_transpose Tf σ]
  have hS : (σ ^ 2 • (1 : Matrix (Fin Tf) (Fin Tf) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (lowerTriOnesMatrix Tf)

end ForecastUncertainty

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete full-row-rank free-variable data matrix $W^{\mathrm{free}} \in \mathbb{R}^{1 \times 4}$
with rows $[1, 2, 3, 4]$. -/
def exampleFreeData : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 2, 3, 4]]

/-- Concrete dependent-variable data matrix $W^{\mathrm{dep}} \in \mathbb{R}^{2 \times 4}$. -/
def exampleDepData : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 3, 2, 5], ![2, 1, 4, 3]]

/-- Non-degeneracy of `exampleFreeData`:
$W^{\mathrm{free}} (W^{\mathrm{free}})^\top = [30] \succ 0$. -/
theorem posDef_exampleFreeData_mul_transpose :
    (exampleFreeData * exampleFreeDataᵀ).PosDef := by
  rw [Matrix.PosDef]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · have hx0 : x 0 ≠ 0 := by
      intro h
      apply hx
      refine Finsupp.ext fun i ↦ ?_
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact h
    have hcalc : x.sum (fun i xi ↦ x.sum (fun j xj ↦
        star xi * (exampleFreeData * exampleFreeDataᵀ) i j * xj)) = 30 * (x 0) ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial,
        exampleFreeData, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_four]
      norm_num
      ring
    rw [hcalc]
    positivity

/-- Concrete induced Gaussian behavior for $d_{\mathrm{f}} = 1, d_{\mathrm{p}} = 2, D = 4$
constructed from `exampleFreeData` and `exampleDepData`. -/
noncomputable def exampleInducedGaussianBehavior : GaussianBehavior (Fin 1 ⊕ Fin 2) :=
  inducedPredGaussianBehavior
    (empPredMatrix exampleFreeData exampleDepData)
    (empPredCov 4 exampleFreeData exampleDepData)
    (posSemidef_empPredCov 4 exampleFreeData exampleDepData)

/-- The concrete induced behavior `exampleInducedGaussianBehavior.behavior` is a proper
$1$-dimensional subspace of $\mathbb{R}^{1 + 2}$. -/
theorem finrank_exampleInducedGaussianBehavior :
    Module.finrank ℝ exampleInducedGaussianBehavior.behavior = 1 := by
  rw [exampleInducedGaussianBehavior, inducedPredGaussianBehavior_behavior]
  exact finrank_inducedPredBehavior _

private lemma quantile_fisherSnedecor_two_two_three_quarters' :
    (TauCeti.Probability.fisherSnedecorMeasure 2 2).quantile (3 / 4 : ℝ) = 3 := by
  have hu : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [TauCeti.Probability.quantile_fisherSnedecorMeasure (by norm_num) (by norm_num) hu,
    ← TauCeti.Probability.quantile_betaMeasure (by norm_num) (by norm_num) hu]
  have hbeta := TauCeti.Probability.quantile_betaMeasure_one_right (a := (1 : ℝ)) one_pos hu
  norm_num at hbeta ⊢
  rw [hbeta]
  norm_num

/-- Exact evaluation of `confidenceEllipsoidRadius` at
$q = 1, L = 3, d = 1, D = 4, \varepsilon = 1/4$:
$r(1/4) = \frac{4 \cdot 2}{4 - 3 + 1} F_{2, 2}^{-1}(3/4) = 4 \cdot 3 = 12$. -/
theorem confidenceEllipsoidRadius_witness_eq :
    confidenceEllipsoidRadius 1 3 1 4 (1 / 4) = 12 := by
  rw [confidenceEllipsoidRadius_def]
  have h1 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  have hq : (TauCeti.Probability.fisherSnedecorMeasure ((1 * 3 - 1 : ℕ) : ℝ)
      ((4 - 1 * 3 + 1 : ℕ) : ℝ)).quantile (1 - 1 / 4) = 3 := by
    norm_num [h1, quantile_fisherSnedecor_two_two_three_quarters']
  rw [hq]
  norm_num

/-- Non-vacuity calibration witness for Lemma 1 (`q = 1, L = 3, d = 1, D = 4, ε = 1 / 4`):
with the true response degrees of freedom $q L - d = 2$, the confidence ellipsoid with radius
$r(1/4) = 12$ achieves exact coverage $1 - 1/4 = 3/4$. -/
theorem exists_confidenceEllipsoid_calibration_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin (1 * 3 - 1)))
      (W : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin (1 * 3 - 1))),
      IsProbabilityMeasure P ∧
        iIndepFun (fun k ↦ Option.elim k w₀ W) P ∧
        HasLaw w₀ (multivariateGaussian 0 1) P ∧
        (∀ k, HasLaw (W k) (multivariateGaussian 0 1) P) ∧
        let Wfree : Ω → Matrix (Fin 1) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
        let Wdep : Ω → Matrix (Fin (1 * 3 - 1)) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
        let wfree : Ω → EuclideanSpace ℝ (Fin 1) :=
          fun ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)
        let wdep : Ω → EuclideanSpace ℝ (Fin (1 * 3 - 1)) :=
          fun ω ↦ WithLp.toLp 2 fun j : Fin (1 * 3 - 1) ↦ w₀ ω (Sum.inr j)
        P.real {ω | weightedSqNorm (empPredCov 4 (Wfree ω) (Wdep ω))⁻¹
            (wdep ω - (empPredMatrix (Wfree ω) (Wdep ω)).toEuclideanLin (wfree ω)) ≤
          (1 + weightedSqNorm (Wfree ω * (Wfree ω)ᵀ)⁻¹ (wfree ω)) *
            confidenceEllipsoidRadius 1 3 1 4 (1 / 4)} = 3 / 4 := by
  let Ω := Option (Fin 4) → EuclideanSpace ℝ (Fin 1 ⊕ Fin (1 * 3 - 1))
  let P : Measure Ω := Measure.pi fun _ : Option (Fin 4) ↦ multivariateGaussian 0 1
  let _ : IsProbabilityMeasure P := inferInstance
  let w₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin (1 * 3 - 1)) := fun ω ↦ ω none
  let W : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin (1 * 3 - 1)) := fun k ω ↦ ω (some k)
  have hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P := by
    have hpi : iIndepFun (fun (k : Option (Fin 4)) (ω : Ω) ↦ ω k) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    refine hpi.congr fun k ↦ ae_of_all P fun ω ↦ ?_
    cases k <;> rfl
  have hw₀ : HasLaw w₀ (multivariateGaussian 0 1) P :=
    (measurePreserving_eval (fun _ : Option (Fin 4) ↦ multivariateGaussian 0 1) none).hasLaw
  have hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 1) P := fun k ↦
    (measurePreserving_eval (fun _ : Option (Fin 4) ↦ multivariateGaussian 0 1) (some k)).hasLaw
  have hcov := measureReal_confidenceEllipsoid_joint_eq (P := P)
    (q := 1) (L := 3) (d := 1) (D := 4) (by norm_num) (by norm_num) Matrix.PosDef.one
    w₀ W hindep hw₀ hW (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
  have h34 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rw [h34] at hcov
  exact ⟨Ω, inferInstance, P, w₀, W, inferInstance, hindep, hw₀, hW, hcov⟩

/-- Under-coverage witness for the swapped numerator degrees of freedom $F_{d, D - q L + 1}$ in
Lemma 1 (`main.tex:566`): for $d = 1, q L - d = 2, D = 4, \varepsilon = 1/4$, using
$F_{1, 2}^{-1}(3/4)$ instead of $F_{2, 2}^{-1}(3/4)$ gives coverage $18/25 < 3/4 = 1 - \varepsilon$.
-/
theorem exists_confidenceEllipsoid_naiveF_undercoverage_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
      (W : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)),
      IsProbabilityMeasure P ∧
        iIndepFun (fun k ↦ Option.elim k w₀ W) P ∧
        HasLaw w₀ (multivariateGaussian 0 1) P ∧
        (∀ k, HasLaw (W k) (multivariateGaussian 0 1) P) ∧
        let X : Ω → Matrix (Fin 1) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
        let Y : Ω → Matrix (Fin 2) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
        let x₀ : Ω → EuclideanSpace ℝ (Fin 1) :=
          fun ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)
        let y₀ : Ω → EuclideanSpace ℝ (Fin 2) :=
          fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ w₀ ω (Sum.inr j)
        let rNaive : ℝ := (4 * 2 / (4 - 3 + 1 : ℝ)) *
          (TauCeti.Probability.fisherSnedecorMeasure 1 2).quantile (1 - 1 / 4)
        P.real {ω | ⟪y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω),
            (multivariateRegressionSampleCov (X ω) (Y ω))⁻¹.toEuclideanLin
              (y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω))⟫_ℝ ≤
            rNaive * (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫_ℝ)} = 18 / 25 ∧
        (18 / 25 : ℝ) < 1 - 1 / 4 :=
  ProbabilityTheory.exists_fin2_hotellingT2_naiveF_undercoverage_witness

end Witnesses

end Papers.arxiv_2607_15949
