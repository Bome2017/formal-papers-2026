module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfei Xiang, "Neural operator
   preconditioning from mixed dataset for the Helmholtz equations: Application to transcranial
   ultrasound", arXiv:2607.16906, https://arxiv.org/abs/2607.16906. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2607_16906.FlexibleGMRESPrecond
public import Papers.arxiv_2607_16906.HelmholtzPML
public import Papers.arxiv_2607_16906.UNetOperator

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Mixed Training Datasets, Physics-Informed Loss, and Global Optimality

Formalization of Sections 3.2, 3.3, 4.2.1, and Appendix B of Yanfei Xiang,
*Neural operator preconditioning from mixed dataset for the Helmholtz equations: Application to
transcranial ultrasound* (`arXiv:2607.16906`).

## Main declarations

* Mixed training dataset distributions (`tab:cases_mixed_dataset`): `VelocityDistKind`,
  `SourceDistKind`, `DatasetConfig`, `velocityModePMF`, `sourceModePMF`, `datasetModePMF`,
  exact weight, marginal, support, total-probability, and shared-distribution identities across
  `D0`–`D5`.
* Source and velocity constructors and energy matching: `diracSource`, `dirac1Source`,
  `dirac4Source`, `mDiracSource`, `norm_diracSource`, `norm_dirac4Source`,
  `norm_mDiracSource_unit`, `gaussianUnitExpectedNormSq`, `sum_secondMoment_gaussianReal_zero_one`,
  `randConstantVelocity`, `squareVelocity`, `layered4Velocity`, and `faulted4Velocity` with
  `[1, 2]` value bounds and fault-discontinuity verification.
* Smoothed source profile and source discrepancy: `dirac1SmoothRaw`, `dirac1Smooth`, the
  counterexample `dirac1SmoothRaw_paper_params_discrepancy`, peak characterization, radial symmetry,
  and $C^\infty$ smoothness (`contDiff_dirac1Smooth`).
* Physics-informed loss and expected cost (`eq:nn_optim`–`eq:nn_loss_fn`): `physicsLoss`,
  `physicsLoss_eq_relBackwardError_sq`, `physicsLoss_eq_relativeResidualSq`,
  `physicsLoss_eq_zero_iff`, `physicsLoss_eq_zero_iff_inv`, `expectedCost`,
  `expectedCost_eq_zero_of_ae_inv`, `isMinOn_expectedCost_of_ae_inv`,
  `ae_eq_inv_of_expectedCost_eq_zero`, `isMinOn_expectedCost_param_of_ae_inv`, and
  `UNet2D.precondOp` specializations.
* Non-vacuity witness on `N = 2` (`n = 4`): `twoGridHelmholtzOp`, `twoGridSamplePMF`, exact
  inverse global optimality (`expectedCost_twoGrid_exact_inv`), strictly positive cost for the
  identity preconditioner (`expectedCost_twoGrid_id_pos`), and `UNet2D.precondOp` specialization
  (`expectedCost_twoGrid_unet`).

## Source correspondence

From `headct.tex`:

* Section 3.2 (`\label{sec:dataset-training}`, blocks `\label{list_data_c}`–`\label{list_data_b}`,
  and Table `\label{tab:cases_mixed_dataset}`): `VelocityDistKind`, `SourceDistKind`,
  `DatasetConfig`, `velocityModePMF`, `sourceModePMF`, `datasetModePMF`, `diracSource`,
  `dirac1Source`, `dirac4Source`, `gaussianUnitExpectedNormSq`, `randConstantVelocity`,
  `squareVelocity`.
* Section 3.3 (`\label{sec:training}`, Eqs. `\label{eq:nn_optim}`–`\label{eq:nn_loss_fn}`):
  `physicsLoss`, `expectedCost`, `isMinOn_expectedCost_of_ae_inv`,
  `ae_eq_inv_of_expectedCost_eq_zero`, `isMinOn_expectedCost_param_of_ae_inv`.
* Section 4.2.1: `testDirac1Pos64`, `dirac1SmoothRaw`,
  `dirac1Smooth`, `dirac1SmoothRaw_paper_params_discrepancy`, `dirac1Smooth_peak_paper`,
  `contDiff_dirac1Smooth`.
* Appendix B: `mDiracSource`, `norm_mDiracSource_unit`,
  `layered4Velocity`, `faulted4Velocity`.

## Formalization Notes

In Section 4.2.1, the formula printed for `dirac1_smooth` reads
$\exp(-((x - c_x)^2 + (x - c_y)^2) / (2\sigma^2))$, repeating $x$ in the second squared term
instead of $(y - c_y)^2$. At the paper's parameters $(c_x, c_y) = (60, 32)$ and $\sigma = 2$,
this literal formula evaluates to $\exp(-98) < 1$ at the center $(60, 32)$ and is constant in $y$
(`dirac1SmoothRaw_paper_params_discrepancy`). Replacing $(x - c_y)^2$ with $(y - c_y)^2$ yields the
smooth radial 2D Gaussian `dirac1Smooth` peaking at $1$ at $(60, 32)$ (`dirac1Smooth_peak_paper`,
`dirac1Smooth_eq_one_iff`).
-/

public section

namespace Papers.arxiv_2607_16906

open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

/-! ### 1. Mixed Training Datasets `D0`–`D5` -/

section MixedDatasets

/-- Velocity field distribution families appearing in the mixed training datasets. -/
inductive VelocityDistKind
  | uniform12
  | truncIdealSkulls
  | randConstant
  | square
  deriving DecidableEq

/-- Source field distribution families appearing in the mixed training datasets. -/
inductive SourceDistKind
  | normal01
  | dirac
  | dirac1
  | dirac4
  deriving DecidableEq

/-- Identifiers `D0`–`D5` for the six mixed training dataset compositions. -/
inductive DatasetConfig
  | D0
  | D1
  | D2
  | D3
  | D4
  | D5
  deriving DecidableEq

/-- Equivalence between `VelocityDistKind` and `Fin 4`. -/
def velocityDistEquivFin4 : VelocityDistKind ≃ Fin 4 where
  toFun
    | .uniform12 => 0
    | .truncIdealSkulls => 1
    | .randConstant => 2
    | .square => 3
  invFun
    | 0 => .uniform12
    | 1 => .truncIdealSkulls
    | 2 => .randConstant
    | 3 => .square
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between `SourceDistKind` and `Fin 4`. -/
def sourceDistEquivFin4 : SourceDistKind ≃ Fin 4 where
  toFun
    | .normal01 => 0
    | .dirac => 1
    | .dirac1 => 2
    | .dirac4 => 3
  invFun
    | 0 => .normal01
    | 1 => .dirac
    | 2 => .dirac1
    | 3 => .dirac4
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between `DatasetConfig` and `Fin 6`. -/
def datasetConfigEquivFin6 : DatasetConfig ≃ Fin 6 where
  toFun
    | .D0 => 0
    | .D1 => 1
    | .D2 => 2
    | .D3 => 3
    | .D4 => 4
    | .D5 => 5
  invFun
    | 0 => .D0
    | 1 => .D1
    | 2 => .D2
    | 3 => .D3
    | 4 => .D4
    | 5 => .D5
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance for `VelocityDistKind` (`4` modes). -/
instance : Fintype VelocityDistKind := Fintype.ofEquiv (Fin 4) velocityDistEquivFin4.symm

/-- Finite enumeration instance for `SourceDistKind` (`4` modes). -/
instance : Fintype SourceDistKind := Fintype.ofEquiv (Fin 4) sourceDistEquivFin4.symm

/-- Finite enumeration instance for `DatasetConfig` (`6` datasets `D0`–`D5`). -/
instance : Fintype DatasetConfig := Fintype.ofEquiv (Fin 6) datasetConfigEquivFin6.symm

private lemma sum_velocityDistKind {M : Type*} [AddCommMonoid M] (f : VelocityDistKind → M) :
    ∑ v : VelocityDistKind, f v =
      f .uniform12 + f .truncIdealSkulls + f .randConstant + f .square := by
  rw [Fintype.sum_equiv velocityDistEquivFin4 f (fun i ↦ f (velocityDistEquivFin4.symm i))
    (fun v ↦ by simp)]
  rw [Fin.sum_univ_four]
  rfl

private lemma sum_sourceDistKind {M : Type*} [AddCommMonoid M] (f : SourceDistKind → M) :
    ∑ s : SourceDistKind, f s = f .normal01 + f .dirac + f .dirac1 + f .dirac4 := by
  rw [Fintype.sum_equiv sourceDistEquivFin4 f (fun i ↦ f (sourceDistEquivFin4.symm i))
    (fun s ↦ by simp)]
  rw [Fin.sum_univ_four]
  rfl

private noncomputable def velocityWeights01 : VelocityDistKind → ℝ≥0∞
  | .uniform12 => 1 / 2
  | .truncIdealSkulls => 1 / 2
  | .randConstant => 0
  | .square => 0

private noncomputable def velocityWeights23 : VelocityDistKind → ℝ≥0∞
  | .uniform12 => 4 / 10
  | .truncIdealSkulls => 4 / 10
  | .randConstant => 1 / 10
  | .square => 1 / 10

private noncomputable def sourceWeights02 : SourceDistKind → ℝ≥0∞
  | .normal01 => 6 / 10
  | .dirac => 3 / 10
  | .dirac1 => 1 / 20
  | .dirac4 => 1 / 20

private lemma ennreal_sum_velocity01 : ∑ v : VelocityDistKind, velocityWeights01 v = 1 := by
  rw [sum_velocityDistKind]
  simp only [velocityWeights01, add_zero]
  exact ENNReal.add_halves 1

private lemma ennreal_sum_velocity23 : ∑ v : VelocityDistKind, velocityWeights23 v = 1 := by
  rw [sum_velocityDistKind]
  simp only [velocityWeights23]
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  norm_num [ENNReal.div_self]

private lemma ennreal_sum_source02 : ∑ s : SourceDistKind, sourceWeights02 s = 1 := by
  rw [sum_sourceDistKind]
  simp only [sourceWeights02]
  have h6 : (6 : ℝ≥0∞) / 10 = ((6 / 10 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; simp
  have h3 : (3 : ℝ≥0∞) / 10 = ((3 / 10 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; simp
  have h1 : (1 : ℝ≥0∞) / 20 = ((1 / 20 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; simp
  rw [h6, h3, h1]
  norm_cast
  ext
  norm_num

/-- Discrete $\sigma$-algebra on `VelocityDistKind`. -/
instance : MeasurableSpace VelocityDistKind := ⊤

/-- Singleton measurability for `VelocityDistKind`. -/
instance : MeasurableSingletonClass VelocityDistKind := ⟨fun _ ↦ trivial⟩

/-- Discrete $\sigma$-algebra on `SourceDistKind`. -/
instance : MeasurableSpace SourceDistKind := ⊤

/-- Singleton measurability for `SourceDistKind`. -/
instance : MeasurableSingletonClass SourceDistKind := ⟨fun _ ↦ trivial⟩

/-- Discrete mixture distribution over `VelocityDistKind` for dataset configuration `d`. -/
noncomputable def velocityModePMF : DatasetConfig → PMF VelocityDistKind
  | .D0 => PMF.ofFintype velocityWeights01 ennreal_sum_velocity01
  | .D1 => PMF.ofFintype velocityWeights01 ennreal_sum_velocity01
  | .D2 => PMF.ofFintype velocityWeights23 ennreal_sum_velocity23
  | .D3 => PMF.ofFintype velocityWeights23 ennreal_sum_velocity23
  | .D4 => PMF.pure .truncIdealSkulls
  | .D5 => PMF.pure .uniform12

/-- Discrete mixture distribution over `SourceDistKind` for dataset configuration `d`. -/
noncomputable def sourceModePMF : DatasetConfig → PMF SourceDistKind
  | .D0 => PMF.ofFintype sourceWeights02 ennreal_sum_source02
  | .D1 => PMF.pure .normal01
  | .D2 => PMF.ofFintype sourceWeights02 ennreal_sum_source02
  | .D3 => PMF.pure .normal01
  | .D4 => PMF.pure .normal01
  | .D5 => PMF.pure .normal01

/-- Joint product distribution over `(SourceDistKind, VelocityDistKind)` pairs obtained by
independently sampling the source mode and velocity mode for dataset `d`. -/
noncomputable def datasetModePMF (d : DatasetConfig) : PMF (SourceDistKind × VelocityDistKind) :=
  (sourceModePMF d).bind fun s ↦ (velocityModePMF d).map fun v ↦ (s, v)

theorem datasetModePMF_def (d : DatasetConfig) :
    datasetModePMF d = (sourceModePMF d).bind fun s ↦ (velocityModePMF d).map fun v ↦ (s, v) := by
  rfl

@[simp, grind =]
theorem datasetModePMF_apply (d : DatasetConfig) (s : SourceDistKind) (v : VelocityDistKind) :
    datasetModePMF d (s, v) = sourceModePMF d s * velocityModePMF d v := by
  classical
  rw [datasetModePMF_def, PMF.bind_apply]
  have hinner : ∀ s' : SourceDistKind,
      ((velocityModePMF d).map fun v' ↦ (s', v')) (s, v) =
        if s = s' then velocityModePMF d v else 0 := by
    intro s'
    rw [PMF.map_apply]
    by_cases hs : s = s'
    · subst hs
      simp
    · simp [hs]
  simp_rw [hinner]
  have hterm : (fun s' : SourceDistKind ↦
      sourceModePMF d s' * if s = s' then velocityModePMF d v else 0) =
      fun s' ↦ if s' = s then sourceModePMF d s * velocityModePMF d v else 0 := by
    ext s'
    by_cases hs : s' = s
    · subst hs; simp
    · simp [Ne.symm hs, hs]
  rw [hterm, tsum_ite_eq]

/-- Marginalizing `datasetModePMF d` onto the source component recovers `sourceModePMF d`. -/
@[simp, grind =]
theorem datasetModePMF_map_fst (d : DatasetConfig) :
    (datasetModePMF d).map Prod.fst = sourceModePMF d := by
  classical
  ext s
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · have hsum1 : ∑ v : VelocityDistKind, velocityModePMF d v = 1 := by
      simpa [tsum_eq_sum] using (velocityModePMF d).tsum_coe
    simp [datasetModePMF_apply, ← Finset.mul_sum, hsum1]
  · intro s' _ hs'
    simp [Ne.symm hs']
  · intro hmem
    exact absurd (Finset.mem_univ s) hmem

/-- Marginalizing `datasetModePMF d` onto the velocity component recovers `velocityModePMF d`. -/
@[simp, grind =]
theorem datasetModePMF_map_snd (d : DatasetConfig) :
    (datasetModePMF d).map Prod.snd = velocityModePMF d := by
  classical
  ext v
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h)]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single v]
  · have hsum1 : ∑ s : SourceDistKind, sourceModePMF d s = 1 := by
      simpa [tsum_eq_sum] using (sourceModePMF d).tsum_coe
    simp [datasetModePMF_apply, ← Finset.sum_mul, hsum1]
  · intro v' _ hv'
    simp [Ne.symm hv']
  · intro hmem
    exact absurd (Finset.mem_univ v) hmem

/-- Total probability over `VelocityDistKind` equals `1` for every dataset configuration. -/
theorem velocityModePMF_sum_eq_one (d : DatasetConfig) :
    ∑ v : VelocityDistKind, velocityModePMF d v = 1 := by
  simpa [tsum_eq_sum] using (velocityModePMF d).tsum_coe

/-- Total probability over `SourceDistKind` equals `1` for every dataset configuration. -/
theorem sourceModePMF_sum_eq_one (d : DatasetConfig) :
    ∑ s : SourceDistKind, sourceModePMF d s = 1 := by
  simpa [tsum_eq_sum] using (sourceModePMF d).tsum_coe

/-- Total probability over `SourceDistKind × VelocityDistKind` equals `1` for every dataset. -/
theorem datasetModePMF_sum_eq_one (d : DatasetConfig) :
    ∑ p : SourceDistKind × VelocityDistKind, datasetModePMF d p = 1 := by
  simpa [tsum_eq_sum] using (datasetModePMF d).tsum_coe

/-- The probability measure associated to `datasetModePMF d` assigns mass `1` to `Set.univ`. -/
theorem datasetModePMF_toMeasure_univ (d : DatasetConfig) :
    (datasetModePMF d).toMeasure Set.univ = 1 := by
  rw [PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.univ]
  exact Set.subset_univ _

@[simp]
theorem velocityModePMF_D0_apply (v : VelocityDistKind) :
    velocityModePMF .D0 v =
      match v with
      | .uniform12 => 1 / 2
      | .truncIdealSkulls => 1 / 2
      | .randConstant => 0
      | .square => 0 := by rfl

@[simp]
theorem velocityModePMF_D2_apply (v : VelocityDistKind) :
    velocityModePMF .D2 v =
      match v with
      | .uniform12 => 4 / 10
      | .truncIdealSkulls => 4 / 10
      | .randConstant => 1 / 10
      | .square => 1 / 10 := by rfl

@[simp]
theorem sourceModePMF_D0_apply (s : SourceDistKind) :
    sourceModePMF .D0 s =
      match s with
      | .normal01 => 6 / 10
      | .dirac => 3 / 10
      | .dirac1 => 1 / 20
      | .dirac4 => 1 / 20 := by rfl

/-- `D0` and `D1` share the identical velocity mode distribution `[1/2, 1/2]` on
`{uniform12, truncIdealSkulls}`. -/
theorem velocityModePMF_D0_eq_D1 : velocityModePMF .D0 = velocityModePMF .D1 := by rfl

/-- `D2` and `D3` share the identical velocity mode distribution `[4/10, 4/10, 1/10, 1/10]`. -/
theorem velocityModePMF_D2_eq_D3 : velocityModePMF .D2 = velocityModePMF .D3 := by rfl

/-- `D0` and `D2` share the identical source mode distribution `[6/10, 3/10, 1/20, 1/20]`. -/
theorem sourceModePMF_D0_eq_D2 : sourceModePMF .D0 = sourceModePMF .D2 := by rfl

/-- Datasets `D1`, `D3`, `D4`, and `D5` all use the pure standard-normal source mode
`PMF.pure .normal01`. -/
theorem sourceModePMF_D1_eq_pure : sourceModePMF .D1 = PMF.pure .normal01 := by rfl

/-- `sourceModePMF .D3` equals `PMF.pure .normal01`. -/
theorem sourceModePMF_D3_eq_pure : sourceModePMF .D3 = PMF.pure .normal01 := by rfl

/-- `sourceModePMF .D4` equals `PMF.pure .normal01`. -/
theorem sourceModePMF_D4_eq_pure : sourceModePMF .D4 = PMF.pure .normal01 := by rfl

/-- `sourceModePMF .D5` equals `PMF.pure .normal01`. -/
theorem sourceModePMF_D5_eq_pure : sourceModePMF .D5 = PMF.pure .normal01 := by rfl

/-- `D4` and `D5` share the same source distribution while differing in velocity distribution. -/
theorem sourceModePMF_D4_eq_D5_and_velocity_ne :
    sourceModePMF .D4 = sourceModePMF .D5 ∧
      velocityModePMF .D4 ≠ velocityModePMF .D5 := by
  refine ⟨by rfl, fun h ↦ ?_⟩
  have h0 := congrArg (fun p : PMF VelocityDistKind ↦ p .uniform12) h
  simp [velocityModePMF] at h0

/-- Datasets `D0` and `D1` differ in their source mode distributions. -/
theorem sourceModePMF_D0_ne_D1 : sourceModePMF .D0 ≠ sourceModePMF .D1 := by
  intro h
  have hdirac := congrArg (fun p : PMF SourceDistKind ↦ p .dirac) h
  simp [sourceModePMF_D1_eq_pure] at hdirac

/-- Datasets `D2` and `D3` differ in their source mode distributions. -/
theorem sourceModePMF_D2_ne_D3 : sourceModePMF .D2 ≠ sourceModePMF .D3 := by
  rw [← sourceModePMF_D0_eq_D2, sourceModePMF_D3_eq_pure, ← sourceModePMF_D1_eq_pure]
  exact sourceModePMF_D0_ne_D1

/-- Support of `velocityModePMF .D0` is `{.uniform12, .truncIdealSkulls}`. -/
theorem support_velocityModePMF_D0 :
    (velocityModePMF .D0).support = {.uniform12, .truncIdealSkulls} := by
  ext v
  cases v <;> simp [PMF.mem_support_iff]

/-- Support of `velocityModePMF .D1` is `{.uniform12, .truncIdealSkulls}`. -/
theorem support_velocityModePMF_D1 :
    (velocityModePMF .D1).support = {.uniform12, .truncIdealSkulls} := by
  rw [← velocityModePMF_D0_eq_D1]
  exact support_velocityModePMF_D0

/-- Support of `velocityModePMF .D2` is all of `VelocityDistKind`. -/
theorem support_velocityModePMF_D2 : (velocityModePMF .D2).support = Set.univ := by
  ext v
  cases v <;> simp [PMF.mem_support_iff]

/-- Support of `velocityModePMF .D3` is all of `VelocityDistKind`. -/
theorem support_velocityModePMF_D3 : (velocityModePMF .D3).support = Set.univ := by
  rw [← velocityModePMF_D2_eq_D3]
  exact support_velocityModePMF_D2

/-- Support of `velocityModePMF .D4` is the singleton `{.truncIdealSkulls}`. -/
theorem support_velocityModePMF_D4 :
    (velocityModePMF .D4).support = {.truncIdealSkulls} := by
  simp [velocityModePMF]

/-- Support of `velocityModePMF .D5` is the singleton `{.uniform12}`. -/
theorem support_velocityModePMF_D5 :
    (velocityModePMF .D5).support = {.uniform12} := by
  simp [velocityModePMF]

/-- Support of `sourceModePMF .D0` is all of `SourceDistKind`. -/
theorem support_sourceModePMF_D0 : (sourceModePMF .D0).support = Set.univ := by
  ext s
  cases s <;> simp [PMF.mem_support_iff]

/-- Support of `sourceModePMF .D2` is all of `SourceDistKind`. -/
theorem support_sourceModePMF_D2 : (sourceModePMF .D2).support = Set.univ := by
  rw [← sourceModePMF_D0_eq_D2]
  exact support_sourceModePMF_D0

/-- Support of `sourceModePMF .D1` is `{.normal01}`. -/
theorem support_sourceModePMF_D1 : (sourceModePMF .D1).support = {.normal01} := by
  simp [sourceModePMF]

/-- Support of `sourceModePMF .D3` is `{.normal01}`. -/
theorem support_sourceModePMF_D3 : (sourceModePMF .D3).support = {.normal01} := by
  simp [sourceModePMF]

/-- Support of `sourceModePMF .D4` is `{.normal01}`. -/
theorem support_sourceModePMF_D4 : (sourceModePMF .D4).support = {.normal01} := by
  simp [sourceModePMF]

/-- Support of `sourceModePMF .D5` is `{.normal01}`. -/
theorem support_sourceModePMF_D5 : (sourceModePMF .D5).support = {.normal01} := by
  simp [sourceModePMF]

/-- Support of the joint dataset distribution equals the Cartesian product of source and velocity
supports. -/
theorem support_datasetModePMF (d : DatasetConfig) :
    (datasetModePMF d).support = (sourceModePMF d).support ×ˢ (velocityModePMF d).support := by
  ext ⟨s, v⟩
  simp [PMF.mem_support_iff, mul_eq_zero]

end MixedDatasets

/-! ### 2. Source & Velocity Field Constructors and Energy Matching -/

section FieldConstructors

/-- Single point source of amplitude `amp` placed at 2D grid coordinate `pos` (flattened via
`finProdFinEquiv`) in `EuclideanSpace ℂ (Fin (N * N))`. -/
noncomputable def diracSource (N : ℕ) (amp : ℝ) (pos : Fin N × Fin N) :
    EuclideanSpace ℂ (Fin (N * N)) :=
  EuclideanSpace.single (finProdFinEquiv pos) (amp : ℂ)

theorem diracSource_def (N : ℕ) (amp : ℝ) (pos : Fin N × Fin N) :
    diracSource N amp pos = EuclideanSpace.single (finProdFinEquiv pos) (amp : ℂ) := by
  rfl

@[simp, grind =]
theorem diracSource_apply (N : ℕ) (amp : ℝ) (pos : Fin N × Fin N) (i : Fin (N * N)) :
    (diracSource N amp pos).ofLp i = if i = finProdFinEquiv pos then (amp : ℂ) else 0 := by
  classical
  simp [diracSource_def, EuclideanSpace.single, PiLp.single_apply]

/-- Fixed-location single point source specialization (`dirac1`). -/
noncomputable def dirac1Source (N : ℕ) (amp : ℝ) (pos : Fin N × Fin N) :
    EuclideanSpace ℂ (Fin (N * N)) :=
  diracSource N amp pos

theorem dirac1Source_def (N : ℕ) (amp : ℝ) (pos : Fin N × Fin N) :
    dirac1Source N amp pos = diracSource N amp pos := by
  rfl

/-- Center grid coordinate `(N / 2, N / 2)` on an `N × N` grid with `NeZero N`. -/
def centerGridPos (N : ℕ) [NeZero N] : Fin N × Fin N :=
  (⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩,
   ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩)

/-- Fixed test source location `(60, 32)` on the `64 × 64` grid. -/
def testDirac1Pos64 : Fin 64 × Fin 64 :=
  (⟨60, by decide⟩, ⟨32, by decide⟩)

/-- Four-point source configuration (`dirac4`) placing amplitude `amp` at four grid locations. -/
noncomputable def dirac4Source (N : ℕ) (amp : ℝ) (pts : Fin 4 → Fin N × Fin N) :
    EuclideanSpace ℂ (Fin (N * N)) :=
  ∑ k : Fin 4, diracSource N amp (pts k)

theorem dirac4Source_def (N : ℕ) (amp : ℝ) (pts : Fin 4 → Fin N × Fin N) :
    dirac4Source N amp pts = ∑ k : Fin 4, diracSource N amp (pts k) := by
  rfl

/-- Multi-point source configuration (`m dirac`) placing real weights `signs k` (typically `±1`)
at `m` grid locations `pts k`. -/
noncomputable def mDiracSource (N m : ℕ) (pts : Fin m → Fin N × Fin N) (signs : Fin m → ℝ) :
    EuclideanSpace ℂ (Fin (N * N)) :=
  ∑ k : Fin m, diracSource N (signs k) (pts k)

theorem mDiracSource_def (N m : ℕ) (pts : Fin m → Fin N × Fin N) (signs : Fin m → ℝ) :
    mDiracSource N m pts signs = ∑ k : Fin m, diracSource N (signs k) (pts k) := by
  rfl

/-- The Euclidean norm of `diracSource N amp pos` equals `|amp|`. -/
theorem norm_diracSource_abs (N : ℕ) (amp : ℝ) (pos : Fin N × Fin N) :
    ‖diracSource N amp pos‖ = |amp| := by
  rw [diracSource_def, PiLp.norm_single, Complex.norm_real, Real.norm_eq_abs]

/-- For `0 ≤ amp`, the Euclidean norm of `diracSource N amp pos` equals `amp`. -/
theorem norm_diracSource {N : ℕ} {amp : ℝ} (hamp : 0 ≤ amp) (pos : Fin N × Fin N) :
    ‖diracSource N amp pos‖ = amp := by
  rw [norm_diracSource_abs, abs_of_nonneg hamp]

/-- For `0 ≤ amp`, the Euclidean norm of `dirac1Source N amp pos` equals `amp`. -/
theorem norm_dirac1Source {N : ℕ} {amp : ℝ} (hamp : 0 ≤ amp) (pos : Fin N × Fin N) :
    ‖dirac1Source N amp pos‖ = amp :=
  norm_diracSource hamp pos

/-- On a `64 × 64` grid with amplitude `60`, `diracSource` has Euclidean norm `60`. -/
theorem norm_diracSource_64_60 (pos : Fin 64 × Fin 64) : ‖diracSource 64 60 pos‖ = 60 :=
  norm_diracSource (by norm_num) pos

/-- On a `64 × 64` grid with amplitude `60` at the center, `dirac1Source` has norm `60`. -/
theorem norm_dirac1Source_64_center : ‖dirac1Source 64 60 (centerGridPos 64)‖ = 60 :=
  norm_dirac1Source (by norm_num) _

/-- The Section 4.2.1 unit-amplitude test source at `(60, 32)` on `64 × 64` has norm `1`. -/
theorem norm_dirac1Source_64_test : ‖dirac1Source 64 1 testDirac1Pos64‖ = 1 :=
  norm_dirac1Source (by norm_num) _

private lemma inner_diracSource_of_ne {N : ℕ} (a b : ℝ) {p q : Fin N × Fin N} (hpq : p ≠ q) :
    inner ℂ (diracSource N a p) (diracSource N b q) = 0 := by
  have hne : finProdFinEquiv p ≠ finProdFinEquiv q := fun h ↦ hpq (finProdFinEquiv.injective h)
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change inner ℂ ((diracSource N a p).ofLp i) ((diracSource N b q).ofLp i) = 0
  rw [diracSource_apply, diracSource_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · exact inner_zero_right _
  · exact inner_zero_left _
  · exact inner_zero_left _

private lemma norm_sq_sum_diracSource {N m : ℕ} {pts : Fin m → Fin N × Fin N}
    (hpts : Function.Injective pts) (amps : Fin m → ℝ) :
    ‖∑ k : Fin m, diracSource N (amps k) (pts k)‖ ^ 2 = ∑ k : Fin m, (amps k) ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  simp only [inner_sum, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [← @norm_sq_eq_re_inner ℂ, norm_diracSource_abs, sq_abs]
  · intro k _ hkj
    rw [inner_diracSource_of_ne (amps k) (amps j) (fun h ↦ hkj (hpts h)), map_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For four distinct grid points, `‖dirac4Source N amp pts‖ = 2 * |amp|`. -/
theorem norm_dirac4Source {N : ℕ} (amp : ℝ) {pts : Fin 4 → Fin N × Fin N}
    (hpts : Function.Injective pts) :
    ‖dirac4Source N amp pts‖ = 2 * |amp| := by
  have hsq : ‖dirac4Source N amp pts‖ ^ 2 = (2 * |amp|) ^ 2 := by
    rw [dirac4Source_def, norm_sq_sum_diracSource hpts]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [mul_pow, sq_abs]
    ring
  have hnonneg : 0 ≤ 2 * |amp| := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hnonneg]

/-- At amplitude `30`, a four-point `dirac4Source` on a `64 × 64` grid has Euclidean norm `60`. -/
theorem norm_dirac4Source_64_30 {pts : Fin 4 → Fin 64 × Fin 64}
    (hpts : Function.Injective pts) :
    ‖dirac4Source 64 30 pts‖ = 60 := by
  rw [norm_dirac4Source 30 hpts]
  norm_num

/-- An `m`-point signed unit Dirac source `mDiracSource` on distinct grid points has Euclidean norm
`√m`. -/
theorem norm_mDiracSource_unit {N m : ℕ} {pts : Fin m → Fin N × Fin N}
    (hpts : Function.Injective pts) {signs : Fin m → ℝ} (hsigns : ∀ k, |signs k| = 1) :
    ‖mDiracSource N m pts signs‖ = Real.sqrt m := by
  have hsq : ‖mDiracSource N m pts signs‖ ^ 2 = (m : ℝ) := by
    rw [mDiracSource_def, norm_sq_sum_diracSource hpts]
    have hones : ∀ k : Fin m, (signs k) ^ 2 = 1 := fun k ↦ by
      rw [← sq_abs, hsigns k, one_pow]
    simp [hones]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Expected squared Euclidean norm `N^2` of a vector of i.i.d. unit-variance zero-mean entries on
an `N × N` grid. -/
def gaussianUnitExpectedNormSq (N : ℕ) : ℝ :=
  (N * N : ℝ)

theorem gaussianUnitExpectedNormSq_def (N : ℕ) :
    gaussianUnitExpectedNormSq N = (N * N : ℝ) := by
  rfl

/-- On a `64 × 64` grid, `gaussianUnitExpectedNormSq 64 = 4096`. -/
theorem gaussianUnitExpectedNormSq_64 : gaussianUnitExpectedNormSq 64 = 4096 := by
  norm_num [gaussianUnitExpectedNormSq]

/-- Square root of `gaussianUnitExpectedNormSq N` equals `N`. -/
theorem sqrt_gaussianUnitExpectedNormSq (N : ℕ) :
    Real.sqrt (gaussianUnitExpectedNormSq N) = N := by
  rw [gaussianUnitExpectedNormSq_def, ← sq, Real.sqrt_sq (Nat.cast_nonneg N)]

/-- On a `64 × 64` grid, the root-mean-square magnitude of standard normal noise is `64`. -/
theorem sqrt_gaussianUnitExpectedNormSq_64 :
    Real.sqrt (gaussianUnitExpectedNormSq 64) = 64 := by
  simpa using sqrt_gaussianUnitExpectedNormSq 64

/-- Sum of second moments of `N * N` independent real standard normal `N(0, 1)` entries equals
`gaussianUnitExpectedNormSq N`. -/
theorem sum_secondMoment_gaussianReal_zero_one (N : ℕ) :
    (∑ _ : Fin (N * N), ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) =
      gaussianUnitExpectedNormSq N := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [ProbabilityTheory.integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
  rw [hvar]
  simp [gaussianUnitExpectedNormSq_def]

/-- Spatially constant velocity field (`randConstant` / `γ-constant`) equal to `γ` everywhere. -/
def randConstantVelocity (N : ℕ) (γ : ℝ) : Fin (N * N) → ℝ :=
  fun _ ↦ γ

theorem randConstantVelocity_def (N : ℕ) (γ : ℝ) :
    randConstantVelocity N γ = fun _ ↦ γ := by
  rfl

@[simp, grind =]
theorem randConstantVelocity_apply (N : ℕ) (γ : ℝ) (i : Fin (N * N)) :
    randConstantVelocity N γ i = γ := by
  rfl

/-- When `γ ∈ [1, 2]`, `randConstantVelocity N γ` takes values in `[1, 2]`. -/
theorem randConstantVelocity_bounds {N : ℕ} {γ : ℝ} (hγ₁ : 1 ≤ γ) (hγ₂ : γ ≤ 2)
    (i : Fin (N * N)) :
    1 ≤ randConstantVelocity N γ i ∧ randConstantVelocity N γ i ≤ 2 :=
  ⟨hγ₁, hγ₂⟩

/-- For any constant velocity field `randConstantVelocity N γ`, the flattened discrete Helmholtz
matrix is BCCB under `finProdFinEquiv`. -/
theorem isBCCB2D_discreteHelmholtz_randConstantVelocity (N : ℕ) (L ω γ : ℝ) :
    Matrix.IsBCCB2D
      (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (discreteHelmholtzMatrix N L ω (randConstantVelocity N γ))) :=
  isBCCB2D_discreteHelmholtz_const N L ω γ

/-- Square-inclusion velocity field (`square`): `2` inside `[r0, r1] × [c0, c1]` and `1`
outside. -/
def squareVelocity (N : ℕ) (r0 r1 c0 c1 : ℕ) : Fin (N * N) → ℝ :=
  fun i ↦
    let p := finProdFinEquiv.symm i
    if r0 ≤ p.1.1 ∧ p.1.1 ≤ r1 ∧ c0 ≤ p.2.1 ∧ p.2.1 ≤ c1 then 2 else 1

theorem squareVelocity_def (N : ℕ) (r0 r1 c0 c1 : ℕ) (i : Fin (N * N)) :
    squareVelocity N r0 r1 c0 c1 i =
      let p := finProdFinEquiv.symm i
      if r0 ≤ p.1.1 ∧ p.1.1 ≤ r1 ∧ c0 ≤ p.2.1 ∧ p.2.1 ≤ c1 then 2 else 1 := by
  rfl

/-- Inside `[r0, r1] × [c0, c1]`, `squareVelocity` takes the value `2`. -/
theorem squareVelocity_inside {N : ℕ} {r0 r1 c0 c1 : ℕ} {p : Fin N × Fin N}
    (hr₀ : r0 ≤ p.1.1) (hr₁ : p.1.1 ≤ r1) (hc₀ : c0 ≤ p.2.1) (hc₁ : p.2.1 ≤ c1) :
    squareVelocity N r0 r1 c0 c1 (finProdFinEquiv p) = 2 := by
  simp [squareVelocity, hr₀, hr₁, hc₀, hc₁]

/-- Outside `[r0, r1] × [c0, c1]`, `squareVelocity` takes the background value `1`. -/
theorem squareVelocity_outside {N : ℕ} {r0 r1 c0 c1 : ℕ} {p : Fin N × Fin N}
    (hout : ¬ (r0 ≤ p.1.1 ∧ p.1.1 ≤ r1 ∧ c0 ≤ p.2.1 ∧ p.2.1 ≤ c1)) :
    squareVelocity N r0 r1 c0 c1 (finProdFinEquiv p) = 1 := by
  simp [squareVelocity, hout]

/-- All entries of `squareVelocity` lie in `[1, 2]`. -/
theorem squareVelocity_bounds (N r0 r1 c0 c1 : ℕ) (i : Fin (N * N)) :
    1 ≤ squareVelocity N r0 r1 c0 c1 i ∧ squareVelocity N r0 r1 c0 c1 i ≤ 2 := by
  dsimp only [squareVelocity]
  split_ifs <;> norm_num

/-- Four-layer horizontal velocity field (`4layered`) partitioned by row cutoffs `cuts` with
constant layer values `vals`. -/
def layered4Velocity (N : ℕ) (cuts : Fin 3 → ℕ) (vals : Fin 4 → ℝ) : Fin (N * N) → ℝ :=
  fun i ↦
    let r := (finProdFinEquiv.symm i).1.1
    if r < cuts 0 then vals 0
    else if r < cuts 1 then vals 1
    else if r < cuts 2 then vals 2
    else vals 3

theorem layered4Velocity_def (N : ℕ) (cuts : Fin 3 → ℕ) (vals : Fin 4 → ℝ) (i : Fin (N * N)) :
    layered4Velocity N cuts vals i =
      let r := (finProdFinEquiv.symm i).1.1
      if r < cuts 0 then vals 0
      else if r < cuts 1 then vals 1
      else if r < cuts 2 then vals 2
      else vals 3 := by
  rfl

/-- If each layer constant lies in `[α, β]`, every entry of `layered4Velocity` lies in `[α, β]`. -/
theorem layered4Velocity_mem_Icc {N : ℕ} {cuts : Fin 3 → ℕ} {vals : Fin 4 → ℝ} {α β : ℝ}
    (hvals : ∀ k : Fin 4, α ≤ vals k ∧ vals k ≤ β) (i : Fin (N * N)) :
    α ≤ layered4Velocity N cuts vals i ∧ layered4Velocity N cuts vals i ≤ β := by
  dsimp only [layered4Velocity]
  split_ifs
  · exact hvals 0
  · exact hvals 1
  · exact hvals 2
  · exact hvals 3

/-- Specialization of `layered4Velocity_mem_Icc` to the default velocity interval `[1, 2]`. -/
theorem layered4Velocity_bounds {N : ℕ} {cuts : Fin 3 → ℕ} {vals : Fin 4 → ℝ}
    (hvals : ∀ k : Fin 4, 1 ≤ vals k ∧ vals k ≤ 2) (i : Fin (N * N)) :
    1 ≤ layered4Velocity N cuts vals i ∧ layered4Velocity N cuts vals i ≤ 2 :=
  layered4Velocity_mem_Icc hvals i

/-- Four-layer faulted velocity field (`4faulted`): matches `layered4Velocity N cuts vals` for
columns `col < colSplit` and vertically shifts the layer cutoffs by `shift : ℤ` on columns
`colSplit ≤ col`. -/
def faulted4Velocity (N : ℕ) (cuts : Fin 3 → ℕ) (colSplit : ℕ) (shift : ℤ)
    (vals : Fin 4 → ℝ) : Fin (N * N) → ℝ :=
  fun i ↦
    let p := finProdFinEquiv.symm i
    let r : ℤ := p.1.1
    let offset : ℤ := if p.2.1 < colSplit then 0 else shift
    if r < (cuts 0 : ℤ) + offset then vals 0
    else if r < (cuts 1 : ℤ) + offset then vals 1
    else if r < (cuts 2 : ℤ) + offset then vals 2
    else vals 3

theorem faulted4Velocity_def (N : ℕ) (cuts : Fin 3 → ℕ) (colSplit : ℕ) (shift : ℤ)
    (vals : Fin 4 → ℝ) (i : Fin (N * N)) :
    faulted4Velocity N cuts colSplit shift vals i =
      let p := finProdFinEquiv.symm i
      let r : ℤ := p.1.1
      let offset : ℤ := if p.2.1 < colSplit then 0 else shift
      if r < (cuts 0 : ℤ) + offset then vals 0
      else if r < (cuts 1 : ℤ) + offset then vals 1
      else if r < (cuts 2 : ℤ) + offset then vals 2
      else vals 3 := by
  rfl

/-- To the left of `colSplit`, `faulted4Velocity` agrees identically with `layered4Velocity`. -/
theorem faulted4Velocity_left {N : ℕ} (cuts : Fin 3 → ℕ) {colSplit : ℕ} (shift : ℤ)
    (vals : Fin 4 → ℝ) {p : Fin N × Fin N} (hp : p.2.1 < colSplit) :
    faulted4Velocity N cuts colSplit shift vals (finProdFinEquiv p) =
      layered4Velocity N cuts vals (finProdFinEquiv p) := by
  simp [faulted4Velocity, layered4Velocity, hp]

/-- At zero vertical fault shift `shift = 0`, `faulted4Velocity` reduces to `layered4Velocity`. -/
theorem faulted4Velocity_shift_zero (N : ℕ) (cuts : Fin 3 → ℕ) (colSplit : ℕ)
    (vals : Fin 4 → ℝ) :
    faulted4Velocity N cuts colSplit 0 vals = layered4Velocity N cuts vals := by
  ext i
  simp only [faulted4Velocity_def, layered4Velocity_def, ite_self, add_zero, Int.ofNat_lt]

/-- If each layer constant lies in `[α, β]`, every entry of `faulted4Velocity` lies in `[α, β]`. -/
theorem faulted4Velocity_mem_Icc {N : ℕ} {cuts : Fin 3 → ℕ} {colSplit : ℕ} {shift : ℤ}
    {vals : Fin 4 → ℝ} {α β : ℝ} (hvals : ∀ k : Fin 4, α ≤ vals k ∧ vals k ≤ β)
    (i : Fin (N * N)) :
    α ≤ faulted4Velocity N cuts colSplit shift vals i ∧
      faulted4Velocity N cuts colSplit shift vals i ≤ β := by
  dsimp only [faulted4Velocity]
  split_ifs <;> exact hvals _

/-- Specialization of `faulted4Velocity_mem_Icc` to the default velocity interval `[1, 2]`. -/
theorem faulted4Velocity_bounds {N : ℕ} {cuts : Fin 3 → ℕ} {colSplit : ℕ} {shift : ℤ}
    {vals : Fin 4 → ℝ} (hvals : ∀ k : Fin 4, 1 ≤ vals k ∧ vals k ≤ 2) (i : Fin (N * N)) :
    1 ≤ faulted4Velocity N cuts colSplit shift vals i ∧
      faulted4Velocity N cuts colSplit shift vals i ≤ 2 :=
  faulted4Velocity_mem_Icc hvals i

/-- Concrete `64 × 64` witness showing `faulted4Velocity` breaks horizontal alignment across the
fault column `colSplit = 32` when `shift = 4`. -/
theorem faulted4Velocity_ne_layered4Velocity_example :
    let cuts : Fin 3 → ℕ := ![16, 32, 48]
    let vals : Fin 4 → ℝ := ![1, 5 / 4, 3 / 2, 2]
    let pLeft : Fin 64 × Fin 64 := (⟨18, by decide⟩, ⟨10, by decide⟩)
    let pRight : Fin 64 × Fin 64 := (⟨18, by decide⟩, ⟨40, by decide⟩)
    (∀ k : Fin 4, 1 ≤ vals k ∧ vals k ≤ 2) ∧
      faulted4Velocity 64 cuts 32 4 vals (finProdFinEquiv pLeft) = 5 / 4 ∧
      faulted4Velocity 64 cuts 32 4 vals (finProdFinEquiv pRight) = 1 ∧
      faulted4Velocity 64 cuts 32 4 vals ≠ layered4Velocity 64 cuts vals := by
  intro cuts vals pLeft pRight
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [vals], ?_, ?_, fun h ↦ ?_⟩
  · simp [faulted4Velocity, cuts, vals, pLeft]
  · simp [faulted4Velocity, cuts, vals, pRight]
  · have hEq := congrFun h (finProdFinEquiv pRight)
    have hL : faulted4Velocity 64 cuts 32 4 vals (finProdFinEquiv pRight) = 1 := by
      simp [faulted4Velocity, cuts, vals, pRight]
    have hR : layered4Velocity 64 cuts vals (finProdFinEquiv pRight) = 5 / 4 := by
      simp [layered4Velocity, cuts, vals, pRight]
    rw [hL, hR] at hEq
    norm_num at hEq

end FieldConstructors

/-! ### 3. Smoothed Source `dirac1_smooth` and Source Discrepancy -/

section SmoothedSource

/-- Literal un-repaired formula printed for the smoothed Gaussian source, repeating `(x - cy)^2`
in place of `(y - cy)^2`. -/
noncomputable def dirac1SmoothRaw (cx cy σ x _y : ℝ) : ℝ :=
  Real.exp (-(((x - cx) ^ 2 + (x - cy) ^ 2) / (2 * σ ^ 2)))

theorem dirac1SmoothRaw_def (cx cy σ x y : ℝ) :
    dirac1SmoothRaw cx cy σ x y =
      Real.exp (-(((x - cx) ^ 2 + (x - cy) ^ 2) / (2 * σ ^ 2))) := by
  rfl

/-- `dirac1SmoothRaw` is completely independent of the second spatial coordinate `y`. -/
theorem dirac1SmoothRaw_indep_y (cx cy σ x y₁ y₂ : ℝ) :
    dirac1SmoothRaw cx cy σ x y₁ = dirac1SmoothRaw cx cy σ x y₂ := by
  rfl

/-- Counterexample demonstrating the printed typo in `dirac1_smooth`: at the paper's parameters
`(cx, cy) = (60, 32)` and `σ = 2`, `dirac1SmoothRaw` evaluates to `exp(-98) < 1` at the target
center `(60, 32)` and does not depend on `y`. -/
theorem dirac1SmoothRaw_paper_params_discrepancy :
    dirac1SmoothRaw 60 32 2 60 32 = Real.exp (-98) ∧
      dirac1SmoothRaw 60 32 2 60 32 < 1 ∧
      dirac1SmoothRaw 60 32 2 60 0 = dirac1SmoothRaw 60 32 2 60 32 := by
  have hval : dirac1SmoothRaw 60 32 2 60 32 = Real.exp (-98) := by
    rw [dirac1SmoothRaw_def]
    congr 1
    norm_num
  refine ⟨hval, ?_, by rfl⟩
  rw [hval, Real.exp_lt_one_iff]
  norm_num

/-- Repaired radial 2D Gaussian smoothed source profile centered at `(cx, cy)` with width `σ`. -/
noncomputable def dirac1Smooth (cx cy σ x y : ℝ) : ℝ :=
  Real.exp (-(((x - cx) ^ 2 + (y - cy) ^ 2) / (2 * σ ^ 2)))

theorem dirac1Smooth_def (cx cy σ x y : ℝ) :
    dirac1Smooth cx cy σ x y = Real.exp (-(((x - cx) ^ 2 + (y - cy) ^ 2) / (2 * σ ^ 2))) := by
  rfl

/-- Positivity of the repaired radial Gaussian source profile `dirac1Smooth`. -/
theorem dirac1Smooth_pos (cx cy σ x y : ℝ) : 0 < dirac1Smooth cx cy σ x y :=
  Real.exp_pos _

/-- Upper bound `dirac1Smooth cx cy σ x y ≤ 1` everywhere. -/
theorem dirac1Smooth_le_one (cx cy σ x y : ℝ) : dirac1Smooth cx cy σ x y ≤ 1 := by
  rw [dirac1Smooth_def, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- For `σ ≠ 0`, `dirac1Smooth` attains its maximum `1` if and only if `(x, y) = (cx, cy)`. -/
theorem dirac1Smooth_eq_one_iff {cx cy σ x y : ℝ} (hσ : σ ≠ 0) :
    dirac1Smooth cx cy σ x y = 1 ↔ x = cx ∧ y = cy := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  rw [dirac1Smooth_def, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff]
  simp only [hden.ne', or_false]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    sub_eq_zero, sub_eq_zero]

/-- Strictly away from `(cx, cy)` when `σ ≠ 0`, `dirac1Smooth` is strictly less than `1`. -/
theorem dirac1Smooth_lt_one_of_ne {cx cy σ x y : ℝ} (hσ : σ ≠ 0) (hne : x ≠ cx ∨ y ≠ cy) :
    dirac1Smooth cx cy σ x y < 1 := by
  refine lt_of_le_of_ne (dirac1Smooth_le_one cx cy σ x y) fun h ↦ ?_
  have hxy := (dirac1Smooth_eq_one_iff hσ).mp h
  rcases hne with hx | hy
  · exact hx hxy.1
  · exact hy hxy.2

/-- At the paper's center `(60, 32)` with `σ = 2`, the repaired profile `dirac1Smooth` attains
unit peak `1`. -/
theorem dirac1Smooth_peak_paper : dirac1Smooth 60 32 2 60 32 = 1 := by
  simp [dirac1Smooth]

/-- `dirac1Smooth` is radially symmetric about `(cx, cy)`. -/
theorem dirac1Smooth_radial (cx cy σ : ℝ) {x₁ y₁ x₂ y₂ : ℝ}
    (h : (x₁ - cx) ^ 2 + (y₁ - cy) ^ 2 = (x₂ - cx) ^ 2 + (y₂ - cy) ^ 2) :
    dirac1Smooth cx cy σ x₁ y₁ = dirac1Smooth cx cy σ x₂ y₂ := by
  simp [dirac1Smooth, h]

/-- `dirac1Smooth` is $C^\infty$ smooth in `(x, y) : ℝ × ℝ`. -/
theorem contDiff_dirac1Smooth (cx cy σ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ dirac1Smooth cx cy σ p.1 p.2) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
    Real.exp (-(((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2) / (2 * σ ^ 2))))
  exact (((((contDiff_fst.sub contDiff_const).pow 2).add
    ((contDiff_snd.sub contDiff_const).pow 2)).div_const (2 * σ ^ 2)).neg).exp

/-- Discretized grid sample of `dirac1Smooth` on an `N × N` grid in
`EuclideanSpace ℂ (Fin (N * N))`. -/
noncomputable def dirac1SmoothSource (N : ℕ) (cx cy σ : ℝ) : EuclideanSpace ℂ (Fin (N * N)) :=
  WithLp.toLp 2 fun i ↦
    let p := finProdFinEquiv.symm i
    (dirac1Smooth cx cy σ (p.1 : ℝ) (p.2 : ℝ) : ℂ)

/-- The discretized `64 × 64` smoothed source `dirac1SmoothSource` has entry `1` at `(60, 32)`. -/
theorem dirac1SmoothSource_paper_peak :
    (dirac1SmoothSource 64 60 32 2).ofLp (finProdFinEquiv testDirac1Pos64) = 1 := by
  simp [dirac1SmoothSource, testDirac1Pos64, dirac1Smooth_peak_paper]

end SmoothedSource

/-! ### 4. Physics-Informed Loss, Cost Functional, and Global Optimality -/

section PhysicsInformedTraining

/-- Physics-informed squared relative residual loss
`‖b - A(c, σ) N_op(b, c, σ)‖² / ‖b‖²` (evaluated as `0` when `b = 0`). -/
noncomputable def physicsLoss {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (b : Fin n → ℂ) (c : Fin n → ℝ) (σ : Fin n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 b - (A c σ).toEuclideanLin (WithLp.toLp 2 (N_op b c σ))‖ ^ 2 /
    ‖WithLp.toLp 2 b‖ ^ 2

theorem physicsLoss_def {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (b : Fin n → ℂ) (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    physicsLoss A N_op b c σ =
      ‖WithLp.toLp 2 b - (A c σ).toEuclideanLin (WithLp.toLp 2 (N_op b c σ))‖ ^ 2 /
        ‖WithLp.toLp 2 b‖ ^ 2 := by
  rfl

private lemma toEuclideanLin_toLp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ)
    (i : Fin n) :
    (M.toEuclideanLin (WithLp.toLp 2 x)).ofLp i = Matrix.mulVec M x i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_toLp_eq_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    M.toEuclideanLin (WithLp.toLp 2 x) = WithLp.toLp 2 y ↔ Matrix.mulVec M x = y := by
  constructor
  · intro h
    ext i
    rw [← toEuclideanLin_toLp_apply M x i, h]
  · intro h
    apply WithLp.ofLp_injective 2
    ext i
    rw [toEuclideanLin_toLp_apply M x i]
    exact congrFun h i

/-- `physicsLoss` coincides identically with the squared relative backward error
`relBackwardError (A c σ) b (N_op b c σ) ^ 2`. -/
theorem physicsLoss_eq_relBackwardError_sq {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (b : Fin n → ℂ) (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    physicsLoss A N_op b c σ =
      (relBackwardError (A c σ) (WithLp.toLp 2 b) (WithLp.toLp 2 (N_op b c σ))) ^ 2 := by
  rw [physicsLoss_def, relBackwardError_def, Matrix.linearResidual_def, div_pow]

/-- `physicsLoss` coincides with `UNet2D.relativeResidualSq` at `(A c σ, b, N_op b c σ)`. -/
theorem physicsLoss_eq_relativeResidualSq {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (b : Fin n → ℂ) (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    physicsLoss A N_op b c σ =
      UNet2D.relativeResidualSq (A c σ) b (N_op b c σ) := by
  have hrel : UNet2D.relativeResidualSq (A c σ) b (N_op b c σ) =
      (∑ i : Fin n, ‖b i - Matrix.mulVec (A c σ) (N_op b c σ) i‖ ^ 2) /
        (∑ i : Fin n, ‖b i‖ ^ 2) := rfl
  rw [physicsLoss_def, hrel, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [PiLp.sub_apply, toEuclideanLin_toLp_apply]

/-- Nonnegativity of `physicsLoss`. -/
theorem physicsLoss_nonneg {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (b : Fin n → ℂ) (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    0 ≤ physicsLoss A N_op b c σ :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp]
theorem physicsLoss_zero_left {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    physicsLoss A N_op 0 c σ = 0 := by
  have h0 : WithLp.toLp 2 (0 : Fin n → ℂ) = 0 := rfl
  simp [physicsLoss_def, h0]

/-- For nonzero `b`, `physicsLoss` vanishes if and only if `(A c σ).toEuclideanLin` maps
`N_op b c σ` to `b`. -/
theorem physicsLoss_eq_zero_iff_toEuclideanLin {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    {b : Fin n → ℂ} (hb : b ≠ 0) (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    physicsLoss A N_op b c σ = 0 ↔
      (A c σ).toEuclideanLin (WithLp.toLp 2 (N_op b c σ)) = WithLp.toLp 2 b := by
  have hbt : WithLp.toLp 2 b ≠ 0 := fun h ↦ hb (congrArg WithLp.ofLp h)
  rw [physicsLoss_eq_relBackwardError_sq, sq_eq_zero_iff, relBackwardError_eq_zero_iff hbt]

/-- For nonzero `b`, `physicsLoss` vanishes if and only if `Matrix.mulVec (A c σ) (N_op b c σ) = b`.
-/
theorem physicsLoss_eq_zero_iff {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    {b : Fin n → ℂ} (hb : b ≠ 0) (c : Fin n → ℝ) (σ : Fin n → ℂ) :
    physicsLoss A N_op b c σ = 0 ↔ Matrix.mulVec (A c σ) (N_op b c σ) = b :=
  (physicsLoss_eq_zero_iff_toEuclideanLin hb c σ).trans (toEuclideanLin_toLp_eq_iff _ _ _)

/-- For nonzero `b` and invertible `A c σ`, `physicsLoss` vanishes if and only if
`N_op b c σ = (A c σ)⁻¹ *ᵥ b`. -/
theorem physicsLoss_eq_zero_iff_inv {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    {b : Fin n → ℂ} (hb : b ≠ 0) {c : Fin n → ℝ} {σ : Fin n → ℂ} (hA : IsUnit (A c σ)) :
    physicsLoss A N_op b c σ = 0 ↔ N_op b c σ = Matrix.mulVec (A c σ)⁻¹ b := by
  have hdet : IsUnit (A c σ).det := (A c σ).isUnit_iff_isUnit_det.mp hA
  rw [physicsLoss_eq_zero_iff hb c σ]
  constructor
  · intro hmul
    calc
      N_op b c σ = Matrix.mulVec 1 (N_op b c σ) := by rw [Matrix.one_mulVec]
      _ = Matrix.mulVec ((A c σ)⁻¹ * A c σ) (N_op b c σ) := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = Matrix.mulVec (A c σ)⁻¹ (Matrix.mulVec (A c σ) (N_op b c σ)) := by
        rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (A c σ)⁻¹ b := by rw [hmul]
  · intro hinv
    calc
      Matrix.mulVec (A c σ) (N_op b c σ)
          = Matrix.mulVec (A c σ) (Matrix.mulVec (A c σ)⁻¹ b) := by rw [hinv]
      _ = Matrix.mulVec (A c σ * (A c σ)⁻¹) b := by rw [← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec 1 b := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = b := Matrix.one_mulVec b

/-- Expected physics-informed training cost `E_{(b, c, σ) ~ μ}[physicsLoss A N_op b c σ]`. -/
noncomputable def expectedCost {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ)))
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)) : ℝ :=
  ∫ s, physicsLoss A N_op s.1 s.2.1 s.2.2 ∂μ

theorem expectedCost_def {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ)))
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)) :
    expectedCost A μ N_op = ∫ s, physicsLoss A N_op s.1 s.2.1 s.2.2 ∂μ := by
  rfl

/-- Nonnegativity of `expectedCost` for any nonnegative measure `μ`. -/
theorem expectedCost_nonneg {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ)))
    (N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)) :
    0 ≤ expectedCost A μ N_op :=
  MeasureTheory.integral_nonneg fun s ↦ physicsLoss_nonneg A N_op s.1 s.2.1 s.2.2

/-- If `A s.2.1 s.2.2 *ᵥ N_op s.1 s.2.1 s.2.2 = s.1` holds `μ`-a.e., then `expectedCost` vanishes.
-/
theorem expectedCost_eq_zero_of_ae_mulVec {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ))}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    (hmul : ∀ᵐ s ∂μ, Matrix.mulVec (A s.2.1 s.2.2) (N_op s.1 s.2.1 s.2.2) = s.1) :
    expectedCost A μ N_op = 0 := by
  have hae : (fun s : (Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ) ↦
      physicsLoss A N_op s.1 s.2.1 s.2.2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hmul] with s hs
    by_cases hb : s.1 = 0
    · simp [hb]
    · exact (physicsLoss_eq_zero_iff hb s.2.1 s.2.2).mpr hs
  rw [expectedCost_def, MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]

/-- Any operator agreeing `μ`-a.e. with `(A c σ)⁻¹ *ᵥ b` (when `A c σ` is `μ`-a.e. invertible)
achieves zero expected cost. -/
theorem expectedCost_eq_zero_of_ae_inv {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ))}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : ∀ᵐ s ∂μ, IsUnit (A s.2.1 s.2.2))
    (hinv : ∀ᵐ s ∂μ, N_op s.1 s.2.1 s.2.2 = Matrix.mulVec (A s.2.1 s.2.2)⁻¹ s.1) :
    expectedCost A μ N_op = 0 := by
  refine expectedCost_eq_zero_of_ae_mulVec ?_
  filter_upwards [hA, hinv] with s hsA hsinv
  have hdet : IsUnit (A s.2.1 s.2.2).det := (A s.2.1 s.2.2).isUnit_iff_isUnit_det.mp hsA
  rw [hsinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Global optimality of the exact inverse preconditioner for `expectedCost` over any operator
class `S`. -/
theorem isMinOn_expectedCost_of_ae_inv {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ)))
    (S : Set ((Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)))
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : ∀ᵐ s ∂μ, IsUnit (A s.2.1 s.2.2))
    (hinv : ∀ᵐ s ∂μ, N_op s.1 s.2.1 s.2.2 = Matrix.mulVec (A s.2.1 s.2.2)⁻¹ s.1) :
    IsMinOn (expectedCost A μ) S N_op := by
  intro N' _
  dsimp only
  rw [expectedCost_eq_zero_of_ae_inv hA hinv]
  exact expectedCost_nonneg A μ N'

/-- Converse characterization: if `expectedCost A μ N_op = 0` under integrability, `μ`-a.e.
nonzero right-hand side `s.1 ≠ 0`, and `μ`-a.e. invertibility `IsUnit (A s.2.1 s.2.2)`, then
`N_op` equals `(A c σ)⁻¹ *ᵥ b` `μ`-almost everywhere. -/
theorem ae_eq_inv_of_expectedCost_eq_zero {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ))}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    (hint : MeasureTheory.Integrable (fun s ↦ physicsLoss A N_op s.1 s.2.1 s.2.2) μ)
    (hb : ∀ᵐ s ∂μ, s.1 ≠ 0)
    (hA : ∀ᵐ s ∂μ, IsUnit (A s.2.1 s.2.2))
    (hcost : expectedCost A μ N_op = 0) :
    ∀ᵐ s ∂μ, N_op s.1 s.2.1 s.2.2 = Matrix.mulVec (A s.2.1 s.2.2)⁻¹ s.1 := by
  rw [expectedCost_def] at hcost
  have hnn : ∀ s : (Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ),
      0 ≤ physicsLoss A N_op s.1 s.2.1 s.2.2 :=
    fun s ↦ physicsLoss_nonneg A N_op s.1 s.2.1 s.2.2
  have hae0 : ∀ᵐ s ∂μ, physicsLoss A N_op s.1 s.2.1 s.2.2 = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hnn hint).mp hcost
  filter_upwards [hae0, hb, hA] with s hs0 hsb hsA
  exact (physicsLoss_eq_zero_iff_inv hsb hsA).mp hs0

/-- Equivalence characterizing zero expected cost under integrability, `μ`-a.e. nonzero `b`, and
`μ`-a.e. invertible `A`. -/
theorem expectedCost_eq_zero_iff {n : ℕ}
    {A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ))}
    {N_op : (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    (hint : MeasureTheory.Integrable (fun s ↦ physicsLoss A N_op s.1 s.2.1 s.2.2) μ)
    (hb : ∀ᵐ s ∂μ, s.1 ≠ 0)
    (hA : ∀ᵐ s ∂μ, IsUnit (A s.2.1 s.2.2)) :
    expectedCost A μ N_op = 0 ↔
      ∀ᵐ s ∂μ, N_op s.1 s.2.1 s.2.2 = Matrix.mulVec (A s.2.1 s.2.2)⁻¹ s.1 :=
  ⟨ae_eq_inv_of_expectedCost_eq_zero hint hb hA, expectedCost_eq_zero_of_ae_inv hA⟩

/-- Parametric optimization corollary: any parameter vector `θStar` whose induced operator agrees
`μ`-a.e. with `(A c σ)⁻¹ *ᵥ b` minimizes `θ ↦ expectedCost A μ (paramNet θ)` over any parameter
subset `S ⊆ Θ`. -/
theorem isMinOn_expectedCost_param_of_ae_inv {n : ℕ} {Θ : Type*}
    (A : (Fin n → ℝ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : MeasureTheory.Measure ((Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ)))
    (paramNet : Θ → (Fin n → ℂ) → (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℂ))
    (S : Set Θ) {θStar : Θ}
    (hA : ∀ᵐ s ∂μ, IsUnit (A s.2.1 s.2.2))
    (hinv : ∀ᵐ s ∂μ, paramNet θStar s.1 s.2.1 s.2.2 = Matrix.mulVec (A s.2.1 s.2.2)⁻¹ s.1) :
    IsMinOn (fun θ ↦ expectedCost A μ (paramNet θ)) S θStar := by
  intro θ _
  dsimp only
  rw [expectedCost_eq_zero_of_ae_inv hA hinv]
  exact expectedCost_nonneg A μ (paramNet θ)

/-- Specialization of `expectedCost` to `UNet2D.precondOp` in terms of `UNet2D.relativeResidualSq`.
-/
theorem expectedCost_unet_eq_integral_relativeResidualSq {hiddenCh kSize depth N : ℕ}
    (A : (Fin (N * N) → ℝ) → (Fin (N * N) → ℂ) → Matrix (Fin (N * N)) (Fin (N * N)) ℂ)
    (μ : MeasureTheory.Measure ((Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)))
    (u : UNet2D 5 2 hiddenCh kSize depth) :
    expectedCost A μ (u.precondOp N) =
      ∫ s, UNet2D.relativeResidualSq (A s.2.1 s.2.2) s.1 (u.precondOp N s.1 s.2.1 s.2.2) ∂μ := by
  rw [expectedCost_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact physicsLoss_eq_relativeResidualSq A (u.precondOp N) s.1 s.2.1 s.2.2

/-- Specialization of parametric optimality to `UNet2D.precondOp`. -/
theorem isMinOn_expectedCost_unet_of_ae_inv {hiddenCh kSize depth N : ℕ}
    (A : (Fin (N * N) → ℝ) → (Fin (N * N) → ℂ) → Matrix (Fin (N * N)) (Fin (N * N)) ℂ)
    (μ : MeasureTheory.Measure ((Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)))
    (S : Set (UNet2D 5 2 hiddenCh kSize depth))
    {uStar : UNet2D 5 2 hiddenCh kSize depth}
    (hA : ∀ᵐ s ∂μ, IsUnit (A s.2.1 s.2.2))
    (hinv : ∀ᵐ s ∂μ, uStar.precondOp N s.1 s.2.1 s.2.2 = Matrix.mulVec (A s.2.1 s.2.2)⁻¹ s.1) :
    IsMinOn (fun u ↦ expectedCost A μ (u.precondOp N)) S uStar := by
  intro u _
  dsimp only
  rw [expectedCost_eq_zero_of_ae_inv hA hinv]
  exact expectedCost_nonneg A μ (u.precondOp N)

end PhysicsInformedTraining

/-! ### 5. Non-Vacuity Witness on `N = 2` (`n = 4`) -/

section TwoGridWitness

/-- Discrete Helmholtz matrix operator on a `2 × 2` grid (`n = 4`) with `L = 20`, `ω = 1`. -/
noncomputable def twoGridHelmholtzOp (c : Fin 4 → ℝ) (_ : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  discreteHelmholtzMatrix 2 20 1 c

/-- First nonzero `Fin 4 → ℂ` Dirac source vector (`(0, 0)` on `2 × 2`). -/
noncomputable def twoGridSourceA : Fin 4 → ℂ :=
  (diracSource 2 1 ((0 : Fin 2), (0 : Fin 2))).ofLp

/-- Second nonzero `Fin 4 → ℂ` Dirac source vector (`(1, 1)` on `2 × 2`). -/
noncomputable def twoGridSourceB : Fin 4 → ℂ :=
  (diracSource 2 1 ((1 : Fin 2), (1 : Fin 2))).ofLp

/-- `twoGridSourceA` is nonzero. -/
theorem twoGridSourceA_ne_zero : twoGridSourceA ≠ 0 := by
  intro h
  have h0 := congrFun h (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
  simp [twoGridSourceA] at h0

/-- `twoGridSourceB` is nonzero. -/
theorem twoGridSourceB_ne_zero : twoGridSourceB ≠ 0 := by
  intro h
  have h1 := congrFun h (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))
  simp [twoGridSourceB] at h1

/-- The `2 × 2` unit-velocity Helmholtz matrix `twoGridHelmholtzOp 1 0` is invertible. -/
theorem twoGridHelmholtz_isUnit : IsUnit (twoGridHelmholtzOp (randConstantVelocity 2 1) 0) :=
  discreteHelmholtzMatrix_two_posDef.isUnit

private noncomputable def twoCoinPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]
    exact ENNReal.add_halves 1)

private noncomputable def twoGridSampleMap :
    Fin 2 → (Fin 4 → ℂ) × (Fin 4 → ℝ) × (Fin 4 → ℂ)
  | 0 => (twoGridSourceA, randConstantVelocity 2 1, 0)
  | 1 => (twoGridSourceB, randConstantVelocity 2 1, 0)

/-- Uniform two-point `PMF` over `(twoGridSourceA, 1, 0)` and `(twoGridSourceB, 1, 0)` on the
`2 × 2` grid. -/
noncomputable def twoGridSamplePMF : PMF ((Fin 4 → ℂ) × (Fin 4 → ℝ) × (Fin 4 → ℂ)) :=
  twoCoinPMF.map twoGridSampleMap

private lemma twoCoinPMF_toMeasure_eq :
    twoCoinPMF.toMeasure =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 1 := by
  ext s _
  rw [PMF.toMeasure_apply_fintype, Fin.sum_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
    simp [twoCoinPMF, h0, h1]

private lemma twoGridSamplePMF_toMeasure_eq :
    twoGridSamplePMF.toMeasure =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (twoGridSampleMap 0) +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (twoGridSampleMap 1) := by
  have hm : Measurable twoGridSampleMap := measurable_of_countable twoGridSampleMap
  rw [twoGridSamplePMF, ← PMF.toMeasure_map twoGridSampleMap twoCoinPMF hm, twoCoinPMF_toMeasure_eq,
    MeasureTheory.Measure.map_add _ _ hm, MeasureTheory.Measure.map_smul,
    MeasureTheory.Measure.map_smul]
  · simp_rw [MeasureTheory.Measure.map_dirac' hm]
  all_goals exact hm.aemeasurable

private lemma half_ennreal_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness

/-- Every operator `N_op` has integrable `physicsLoss` under `twoGridSamplePMF.toMeasure`. -/
theorem twoGrid_integrable
    (N_op : (Fin 4 → ℂ) → (Fin 4 → ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ)) :
    MeasureTheory.Integrable
      (fun s ↦ physicsLoss twoGridHelmholtzOp N_op s.1 s.2.1 s.2.2)
      twoGridSamplePMF.toMeasure := by
  rw [twoGridSamplePMF_toMeasure_eq, MeasureTheory.integrable_add_measure]
  constructor
  · exact (MeasureTheory.integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  · exact (MeasureTheory.integrable_dirac (by simp)).smul_measure half_ennreal_ne_top

/-- Closed-form evaluation of `expectedCost` under `twoGridSamplePMF.toMeasure`. -/
theorem expectedCost_twoGrid_eq
    (N_op : (Fin 4 → ℂ) → (Fin 4 → ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ)) :
    expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure N_op =
      (1 / 2 : ℝ) *
          physicsLoss twoGridHelmholtzOp N_op twoGridSourceA (randConstantVelocity 2 1) 0 +
        (1 / 2 : ℝ) *
          physicsLoss twoGridHelmholtzOp N_op twoGridSourceB (randConstantVelocity 2 1) 0 := by
  let f : (Fin 4 → ℂ) × (Fin 4 → ℝ) × (Fin 4 → ℂ) → ℝ :=
    fun s ↦ physicsLoss twoGridHelmholtzOp N_op s.1 s.2.1 s.2.2
  have hi0 : MeasureTheory.Integrable f
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (twoGridSampleMap 0)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  have hi1 : MeasureTheory.Integrable f
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (twoGridSampleMap 1)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  rw [expectedCost_def]
  change ∫ s, f s ∂twoGridSamplePMF.toMeasure = _
  rw [twoGridSamplePMF_toMeasure_eq, MeasureTheory.integral_add_measure hi0 hi1,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, smul_eq_mul, smul_eq_mul]
  rfl

private lemma twoGrid_ae_nonzero_and_isUnit :
    (∀ᵐ s ∂twoGridSamplePMF.toMeasure, s.1 ≠ 0) ∧
      (∀ᵐ s ∂twoGridSamplePMF.toMeasure, IsUnit (twoGridHelmholtzOp s.2.1 s.2.2)) := by
  have hnonzero : ∀ᵐ s ∂twoGridSamplePMF.toMeasure, s.1 ≠ 0 := by
    rw [MeasureTheory.ae_iff, twoGridSamplePMF_toMeasure_eq]
    simp [twoGridSampleMap, twoGridSourceA_ne_zero, twoGridSourceB_ne_zero]
  have hunit : ∀ᵐ s ∂twoGridSamplePMF.toMeasure, IsUnit (twoGridHelmholtzOp s.2.1 s.2.2) := by
    rw [MeasureTheory.ae_iff, twoGridSamplePMF_toMeasure_eq]
    simp [twoGridSampleMap, twoGridHelmholtz_isUnit]
  exact ⟨hnonzero, hunit⟩

/-- On the `2 × 2` Helmholtz witness `twoGridSamplePMF`, the exact inverse preconditioner achieves
zero expected cost and global optimality (`IsMinOn`) over all preconditioners. -/
theorem expectedCost_twoGrid_exact_inv :
    let N_exact : (Fin 4 → ℂ) → (Fin 4 → ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) :=
      fun b c σ ↦ Matrix.mulVec (twoGridHelmholtzOp c σ)⁻¹ b
    expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure N_exact = 0 ∧
      IsMinOn (expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure) Set.univ N_exact := by
  intro N_exact
  have hA := twoGrid_ae_nonzero_and_isUnit.2
  have hinv : ∀ᵐ s ∂twoGridSamplePMF.toMeasure,
      N_exact s.1 s.2.1 s.2.2 = Matrix.mulVec (twoGridHelmholtzOp s.2.1 s.2.2)⁻¹ s.1 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  exact ⟨expectedCost_eq_zero_of_ae_inv hA hinv,
    isMinOn_expectedCost_of_ae_inv twoGridHelmholtzOp twoGridSamplePMF.toMeasure Set.univ hA hinv⟩

/-- On the `2 × 2` Helmholtz witness `twoGridSamplePMF`, the naive identity preconditioner
`N_id b c σ = b` incurs strictly positive expected cost. -/
theorem expectedCost_twoGrid_id_pos :
    0 < expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure (fun b _ _ ↦ b) := by
  rw [expectedCost_twoGrid_eq]
  have hlossB : 0 ≤ physicsLoss twoGridHelmholtzOp (fun b _ _ ↦ b)
      twoGridSourceB (randConstantVelocity 2 1) 0 :=
    physicsLoss_nonneg _ _ _ _ _
  have hlossA_pos : 0 < physicsLoss twoGridHelmholtzOp (fun b _ _ ↦ b)
      twoGridSourceA (randConstantVelocity 2 1) 0 := by
    refine lt_of_le_of_ne (physicsLoss_nonneg _ _ _ _ _) ?_
    intro h0
    have hmul := (physicsLoss_eq_zero_iff twoGridSourceA_ne_zero _ _).mp h0.symm
    let p00 : Fin 2 × Fin 2 := (0, 0)
    have hcoord := congrFun hmul (finProdFinEquiv p00)
    have hA00 : twoGridHelmholtzOp (randConstantVelocity 2 1) 0
        (finProdFinEquiv p00) (finProdFinEquiv p00) =
        (-((Real.pi / 20) ^ 2) : ℝ) + 1 := by
      have hspec := (spectralLaplacian2D_two_ne_zero (L := 20) (by norm_num)).2.2.1
      rw [twoGridHelmholtzOp, discreteHelmholtzMatrix_def, spectralLaplacian2DFlat_def]
      simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, p00, hspec, Matrix.diagonal_apply, ↓reduceIte,
        randConstantVelocity_apply, div_one, one_pow, Complex.ofReal_one]
    have hmul_eval : Matrix.mulVec (twoGridHelmholtzOp (randConstantVelocity 2 1) 0)
        twoGridSourceA (finProdFinEquiv p00) =
        twoGridHelmholtzOp (randConstantVelocity 2 1) 0
          (finProdFinEquiv p00) (finProdFinEquiv p00) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (finProdFinEquiv p00)]
      · simp [twoGridSourceA, p00]
      · intro j _ hj
        simp [twoGridSourceA, p00, hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hrhs : twoGridSourceA (finProdFinEquiv p00) = 1 := by
      simp [twoGridSourceA, p00]
    rw [hmul_eval, hA00, hrhs] at hcoord
    simp at hcoord
  linarith

/-- Specialization of the `2 × 2` witness to any `UNet2D` preconditioner `u.precondOp 2`: the
expected cost equals the average of `UNet2D.relativeResidualSq` at `twoGridSourceA` and
`twoGridSourceB`, and vanishes if and only if `u.precondOp 2` recovers the exact inverse on both
sources; in particular, `tableExampleUNet.precondOp 2` has nonnegative expected cost. -/
theorem expectedCost_twoGrid_unet {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) :
    expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure (u.precondOp 2) =
        (1 / 2 : ℝ) * UNet2D.relativeResidualSq
            (twoGridHelmholtzOp (randConstantVelocity 2 1) 0) twoGridSourceA
            (u.precondOp 2 twoGridSourceA (randConstantVelocity 2 1) 0) +
          (1 / 2 : ℝ) * UNet2D.relativeResidualSq
            (twoGridHelmholtzOp (randConstantVelocity 2 1) 0) twoGridSourceB
            (u.precondOp 2 twoGridSourceB (randConstantVelocity 2 1) 0) ∧
      (expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure (u.precondOp 2) = 0 ↔
        u.precondOp 2 twoGridSourceA (randConstantVelocity 2 1) 0 =
            Matrix.mulVec (twoGridHelmholtzOp (randConstantVelocity 2 1) 0)⁻¹ twoGridSourceA ∧
          u.precondOp 2 twoGridSourceB (randConstantVelocity 2 1) 0 =
            Matrix.mulVec (twoGridHelmholtzOp (randConstantVelocity 2 1) 0)⁻¹ twoGridSourceB) ∧
      0 ≤ expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure
        (tableExampleUNet.precondOp 2) := by
  let A₀ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
    twoGridHelmholtzOp (randConstantVelocity 2 1) 0
  let c₀ : Fin (2 * 2) → ℝ := randConstantVelocity 2 1
  let σ₀ : Fin (2 * 2) → ℂ := 0
  let bA : Fin (2 * 2) → ℂ := twoGridSourceA
  let bB : Fin (2 * 2) → ℂ := twoGridSourceB
  have heq : expectedCost twoGridHelmholtzOp twoGridSamplePMF.toMeasure (u.precondOp 2) =
      (1 / 2 : ℝ) * UNet2D.relativeResidualSq A₀ bA (u.precondOp 2 bA c₀ σ₀) +
        (1 / 2 : ℝ) * UNet2D.relativeResidualSq A₀ bB (u.precondOp 2 bB c₀ σ₀) := by
    rw [expectedCost_twoGrid_eq,
      physicsLoss_eq_relativeResidualSq twoGridHelmholtzOp (u.precondOp 2) bA c₀ σ₀,
      physicsLoss_eq_relativeResidualSq twoGridHelmholtzOp (u.precondOp 2) bB c₀ σ₀]
  refine ⟨heq, ?_, expectedCost_nonneg _ _ _⟩
  have hunit_det : IsUnit A₀.det := A₀.isUnit_iff_isUnit_det.mp twoGridHelmholtz_isUnit
  have hlossA_nn : 0 ≤ physicsLoss twoGridHelmholtzOp (u.precondOp 2) bA c₀ σ₀ :=
    physicsLoss_nonneg _ _ _ _ _
  have hlossB_nn : 0 ≤ physicsLoss twoGridHelmholtzOp (u.precondOp 2) bB c₀ σ₀ :=
    physicsLoss_nonneg _ _ _ _ _
  constructor
  · intro h0
    rw [expectedCost_twoGrid_eq] at h0
    have hA0 : physicsLoss twoGridHelmholtzOp (u.precondOp 2) bA c₀ σ₀ = 0 := by linarith
    have hB0 : physicsLoss twoGridHelmholtzOp (u.precondOp 2) bB c₀ σ₀ = 0 := by linarith
    rw [physicsLoss_eq_relativeResidualSq] at hA0 hB0
    exact ⟨u.precondOp_eq_inv_mulVec_of_relativeResidualSq_eq_zero A₀ twoGridSourceA_ne_zero
        c₀ σ₀ hA0 hunit_det,
      u.precondOp_eq_inv_mulVec_of_relativeResidualSq_eq_zero A₀ twoGridSourceB_ne_zero
        c₀ σ₀ hB0 hunit_det⟩
  · rintro ⟨hA, hB⟩
    rw [expectedCost_twoGrid_eq,
      (physicsLoss_eq_zero_iff_inv twoGridSourceA_ne_zero twoGridHelmholtz_isUnit).mpr hA,
      (physicsLoss_eq_zero_iff_inv twoGridSourceB_ne_zero twoGridHelmholtz_isUnit).mpr hB]
    ring

end TwoGridWitness

end Papers.arxiv_2607_16906

end
