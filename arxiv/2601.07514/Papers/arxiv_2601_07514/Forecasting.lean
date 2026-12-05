module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Garbelli, "Data-Driven Stochastic
   VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management",
   arXiv:2601.07514 (v1), https://arxiv.org/abs/2601.07514. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.DecisionTree.TreeEnsemble
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_07514.ChanceFeasibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Forecasting Models, Uncertainty Estimation, Evaluation, and Duration Strategies

This module formalizes Sections 4.1–4.2, 5.2, 6.0, and Appendix A.1 of `arXiv:2601.07514v1` under
standard Lean axioms:

1. **Gradient-boosting duration models (`expectedForecastRisk`, `stdRegularizedRisk`,
   `weightedEmpiricalRisk`, `dualPredictor`, `domainRegularizedRisk`,
   `domainWeightedRegularizedRisk`)**: wired directly to `BinaryDecisionTree.TreeEnsemble` and
   `ProbabilityTheory.populationRisk`, with exact macro-class equivalence for inverse-frequency
   weighting (`domainWeightedEmpiricalRisk_eq_macro_class_avg`) and separate regime objectives for
   the Dual-Weighted architecture (`dualComponentWeightedRisk`).
2. **Stratified uncertainty estimation, evaluation metrics & features (`stratifiedProxyVariance`,
   `closed_loop_route_chance_feasibility`, `forecastMAE`, `forecastRMSE`, `forecastMAPE`,
   `bayesianEI`, `cyclicalTimeEncoding`, `featureGainImportance`)**: closed-loop Proposition 3.1
   integration, MAPE zero-target guard, `S¹` cyclical encoding, and split-gain conservation.
3. **Duration estimation strategies (`realDuration`, `defaultClassDuration`,
   `defaultCustomerDuration`, `forecastDuration`)**: historical completion difference, static
   activity-class mean, contextual ML forecast, and buffer tightening under reduced proxy variance.

## Source correspondence

From `manuscript.tex` (`arXiv:2601.07514v1`):

- Sections 4.1–4.2 (lines 448–595): `expectedForecastRisk`, `squaredLoss`, `domainRegularizedRisk`,
  `stdRegularizedRisk`, `invFreqWeight`, `domainWeightedEmpiricalRisk_eq_macro_class_avg`,
  `heterogeneousPredictor`, `dualPredictor`, `dualComponentWeightedRisk`.
- Section 4.2.1 (lines 627–695): `stratifiedProxyVariance`, `stratifiedProxyVarianceNNReal`,
  `closed_loop_route_chance_feasibility`, `forecastMAE`, `forecastRMSE`, `forecastMAPE`,
  `exists_forecastMAPE_zero_of_zero_target`, `valExpectedLoss`, `bayesianEI`.
- Section 5.2 (lines 845–851) & Appendix A.1 (lines 1184–1191): `cyclicalTimeEncoding`,
  `cyclicalTimeEncoding_mem_sphere`, `cyclicalTimeEncoding_periodic`, `featureGainImportance`,
  `sum_featureGainImportance`.
- Section 6.0 (lines 1040–1058): `realDuration`, `defaultClassDuration`,
  `defaultCustomerDuration`, `forecastDuration`, `subgaussianRouteBuffer_forecast_lt_default`.
-/

public section

namespace Papers.arxiv_2601_07514

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-! ### Gradient-boosting duration models, proxy variance, evaluation, and features -/

section ForecastingAndEvaluation

/-- Expected population risk `E[L(Y, f(X))]` via `ProbabilityTheory.populationRisk`. -/
noncomputable def expectedForecastRisk {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → ℝ) (L : ℝ → ℝ → ℝ) (f : 𝒳 → ℝ) : ℝ :=
  ProbabilityTheory.populationRisk P (fun g ω ↦ L (Y ω) (g (X ω))) f

theorem expectedForecastRisk_def {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Y : Ω → ℝ) (L : ℝ → ℝ → ℝ) (f : 𝒳 → ℝ) :
    expectedForecastRisk P X Y L f =
      ProbabilityTheory.populationRisk P (fun g ω ↦ L (Y ω) (g (X ω))) f := by
  rfl

/-- Squared error loss `(y - yhat) ^ 2`. -/
def squaredLoss (y yhat : ℝ) : ℝ := (y - yhat) ^ 2

@[simp]
theorem squaredLoss_apply (y yhat : ℝ) : squaredLoss y yhat = (y - yhat) ^ 2 := by rfl

/-- Nonnegativity of `squaredLoss`. -/
theorem squaredLoss_nonneg (y yhat : ℝ) : 0 ≤ squaredLoss y yhat := sq_nonneg _

/-- Zero-loss characterization for `squaredLoss`: loss vanishes iff `y = yhat`. -/
theorem squaredLoss_eq_zero_iff {y yhat : ℝ} : squaredLoss y yhat = 0 ↔ y = yhat := by
  simp [squaredLoss_apply, sub_eq_zero]

/-- Regularized gradient-boosting empirical risk on index subset `S : Finset (Fin n)`, evaluated
directly on `TE : BinaryDecisionTree.TreeEnsemble E J ℝ` and tree complexity penalty `Φ`. -/
noncomputable def domainRegularizedRisk {E J : Type*} [Fintype E] [Fintype J] {n : ℕ}
    (L : ℝ → ℝ → ℝ) (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (S : Finset (Fin n)) (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, L (y i) (TE.ensembleScore (x i)) + lam * ∑ e : E, Φ (TE.tree e)

theorem domainRegularizedRisk_def {E J : Type*} [Fintype E] [Fintype J] {n : ℕ}
    (L : ℝ → ℝ → ℝ) (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (S : Finset (Fin n)) (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) :
    domainRegularizedRisk L Φ S x y lam TE =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, L (y i) (TE.ensembleScore (x i)) +
        lam * ∑ e : E, Φ (TE.tree e) := by
  rfl

/-- Standard baseline gradient-boosting regularized risk over the full sample `Finset.univ`. -/
noncomputable def stdRegularizedRisk {E J : Type*} [Fintype E] [Fintype J] {n : ℕ}
    (L : ℝ → ℝ → ℝ) (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) : ℝ :=
  domainRegularizedRisk L Φ Finset.univ x y lam TE

theorem stdRegularizedRisk_def {E J : Type*} [Fintype E] [Fintype J] {n : ℕ}
    (L : ℝ → ℝ → ℝ) (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) :
    stdRegularizedRisk L Φ x y lam TE =
      domainRegularizedRisk L Φ Finset.univ x y lam TE := by
  rfl

/-- Inverse class-frequency sample weight `n / (n_c * numClasses)`. -/
noncomputable def invFreqWeight (n n_c numClasses : ℕ) : ℝ :=
  (n : ℝ) / ((n_c : ℝ) * (numClasses : ℝ))

theorem invFreqWeight_def (n n_c numClasses : ℕ) :
    invFreqWeight n n_c numClasses = (n : ℝ) / ((n_c : ℝ) * (numClasses : ℝ)) := by rfl

/-- Sample count of class `k` inside domain index subset `S`. -/
def domainClassCount {n : ℕ} {C : Type*} [DecidableEq C] (S : Finset (Fin n))
    (c : Fin n → C) (k : C) : ℕ :=
  (S.filter fun i ↦ c i = k).card

theorem domainClassCount_def {n : ℕ} {C : Type*} [DecidableEq C] (S : Finset (Fin n))
    (c : Fin n → C) (k : C) :
    domainClassCount S c k = (S.filter fun i ↦ c i = k).card := by rfl

/-- Within-domain inverse-frequency weighted empirical risk over sample subset `S` and class
vocabulary `Cset`. -/
noncomputable def domainWeightedEmpiricalRisk {n : ℕ} {C : Type*} [DecidableEq C]
    (L : ℝ → ℝ → ℝ) (S : Finset (Fin n)) (Cset : Finset C) (c : Fin n → C)
    (y yhat : Fin n → ℝ) : ℝ :=
  (1 / (S.card : ℝ)) *
    ∑ i ∈ S, invFreqWeight S.card (domainClassCount S c (c i)) Cset.card * L (y i) (yhat i)

theorem domainWeightedEmpiricalRisk_def {n : ℕ} {C : Type*} [DecidableEq C]
    (L : ℝ → ℝ → ℝ) (S : Finset (Fin n)) (Cset : Finset C) (c : Fin n → C)
    (y yhat : Fin n → ℝ) :
    domainWeightedEmpiricalRisk L S Cset c y yhat =
      (1 / (S.card : ℝ)) *
        ∑ i ∈ S, invFreqWeight S.card (domainClassCount S c (c i)) Cset.card *
          L (y i) (yhat i) := by
  rfl

/-- Full-sample frequency-weighted empirical risk (`S = Finset.univ`). -/
noncomputable def weightedEmpiricalRisk {n : ℕ} {C : Type*} [DecidableEq C]
    (L : ℝ → ℝ → ℝ) (Cset : Finset C) (c : Fin n → C) (y yhat : Fin n → ℝ) : ℝ :=
  domainWeightedEmpiricalRisk L Finset.univ Cset c y yhat

theorem weightedEmpiricalRisk_def {n : ℕ} {C : Type*} [DecidableEq C]
    (L : ℝ → ℝ → ℝ) (Cset : Finset C) (c : Fin n → C) (y yhat : Fin n → ℝ) :
    weightedEmpiricalRisk L Cset c y yhat =
      domainWeightedEmpiricalRisk L Finset.univ Cset c y yhat := by
  rfl

/-- Within-domain frequency-weighted regularized GBDT risk for a `TreeEnsemble` component. -/
noncomputable def domainWeightedRegularizedRisk {E J C : Type*} [Fintype E] [Fintype J]
    [DecidableEq C] {n : ℕ} (L : ℝ → ℝ → ℝ)
    (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (S : Finset (Fin n)) (Cset : Finset C) (c : Fin n → C) (x : Fin n → J → ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) : ℝ :=
  domainWeightedEmpiricalRisk L S Cset c y (fun i ↦ TE.ensembleScore (x i)) +
    lam * ∑ e : E, Φ (TE.tree e)

theorem domainWeightedRegularizedRisk_def {E J C : Type*} [Fintype E] [Fintype J]
    [DecidableEq C] {n : ℕ} (L : ℝ → ℝ → ℝ)
    (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (S : Finset (Fin n)) (Cset : Finset C) (c : Fin n → C) (x : Fin n → J → ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) :
    domainWeightedRegularizedRisk L Φ S Cset c x y lam TE =
      domainWeightedEmpiricalRisk L S Cset c y (fun i ↦ TE.ensembleScore (x i)) +
        lam * ∑ e : E, Φ (TE.tree e) := by
  rfl

/-- Full-sample frequency-weighted regularized GBDT risk. -/
noncomputable def weightedRegularizedRisk {E J C : Type*} [Fintype E] [Fintype J] [DecidableEq C]
    {n : ℕ} (L : ℝ → ℝ → ℝ) (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (Cset : Finset C) (c : Fin n → C) (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) : ℝ :=
  domainWeightedRegularizedRisk L Φ Finset.univ Cset c x y lam TE

theorem weightedRegularizedRisk_def {E J C : Type*} [Fintype E] [Fintype J] [DecidableEq C]
    {n : ℕ} (L : ℝ → ℝ → ℝ) (Φ : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (Cset : Finset C) (c : Fin n → C) (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (TE : BinaryDecisionTree.TreeEnsemble E J ℝ) :
    weightedRegularizedRisk L Φ Cset c x y lam TE =
      domainWeightedRegularizedRisk L Φ Finset.univ Cset c x y lam TE := by
  rfl

/-- Exact equivalence between within-domain inverse-frequency weighted empirical risk and the
macro-average of per-class empirical risks across `Cset`. -/
theorem domainWeightedEmpiricalRisk_eq_macro_class_avg {n : ℕ} {C : Type*} [DecidableEq C]
    (L : ℝ → ℝ → ℝ) (S : Finset (Fin n)) (Cset : Finset C) (c : Fin n → C)
    (y yhat : Fin n → ℝ) (hS : 0 < S.card) (hC : 0 < Cset.card)
    (hc : ∀ i ∈ S, c i ∈ Cset) (hpos : ∀ k ∈ Cset, 0 < domainClassCount S c k) :
    domainWeightedEmpiricalRisk L S Cset c y yhat =
      (1 / (Cset.card : ℝ)) * ∑ k ∈ Cset, (1 / (domainClassCount S c k : ℝ)) *
        ∑ i ∈ S.filter (fun i ↦ c i = k), L (y i) (yhat i) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  have hC_ne : (Cset.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC).ne'
  rw [domainWeightedEmpiricalRisk_def]
  have hfib :
      ∑ i ∈ S, invFreqWeight S.card (domainClassCount S c (c i)) Cset.card * L (y i) (yhat i) =
        ∑ k ∈ Cset, ∑ i ∈ S.filter (fun i ↦ c i = k),
          invFreqWeight S.card (domainClassCount S c k) Cset.card * L (y i) (yhat i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Cset) (g := c) (fun i hi ↦ hc i hi)
      (fun i ↦ invFreqWeight S.card (domainClassCount S c (c i)) Cset.card * L (y i) (yhat i))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hfib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_ne : (domainClassCount S c k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hpos k hk)).ne'
  rw [← Finset.mul_sum, invFreqWeight_def]
  field_simp [hS_ne, hC_ne, hk_ne]

/-- Heterogeneous partitioned predictor `∑ k, 1_{part x = k} * f k x`. -/
def heterogeneousPredictor {X K : Type*} [Fintype K] [DecidableEq K] (part : X → K)
    (f : K → X → ℝ) (x : X) : ℝ :=
  ∑ k : K, (if part x = k then (1 : ℝ) else 0) * f k x

theorem heterogeneousPredictor_def {X K : Type*} [Fintype K] [DecidableEq K] (part : X → K)
    (f : K → X → ℝ) (x : X) :
    heterogeneousPredictor part f x =
      ∑ k : K, (if part x = k then (1 : ℝ) else 0) * f k x := by
  rfl

/-- Dual architecture predictor routing Type-`Z` inputs (`a x = zTag`) to `fZ` and all other
activities to `fOther`. -/
def dualPredictor {X C : Type*} [DecidableEq C] (a : X → C) (zTag : C) (fZ fOther : X → ℝ)
    (x : X) : ℝ :=
  if a x = zTag then fZ x else fOther x

theorem dualPredictor_def {X C : Type*} [DecidableEq C] (a : X → C) (zTag : C)
    (fZ fOther : X → ℝ) (x : X) :
    dualPredictor a zTag fZ fOther x = if a x = zTag then fZ x else fOther x := by rfl

/-- Separate within-regime training objectives for the dual-weighted GBDT architecture: Type-`Z`
component `TEZ` minimizes frequency-weighted regularized risk on `{i | a (x i) = zTag}` while
non-`Z` component `TEOther` minimizes frequency-weighted regularized risk on its complement. -/
noncomputable def dualComponentWeightedRisk {EZ EO J C D : Type*} [Fintype EZ] [Fintype EO]
    [Fintype J] [DecidableEq C] [DecidableEq D] {n : ℕ} (L : ℝ → ℝ → ℝ)
    (ΦZ ΦOther : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (a : (J → ℝ) → C) (zTag : C) (Dz Dother : Finset D) (d : Fin n → D)
    (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lamZ lamOther : ℝ)
    (TEZ : BinaryDecisionTree.TreeEnsemble EZ J ℝ)
    (TEOther : BinaryDecisionTree.TreeEnsemble EO J ℝ) : ℝ × ℝ :=
  (domainWeightedRegularizedRisk L ΦZ (Finset.univ.filter fun i ↦ a (x i) = zTag)
      Dz d x y lamZ TEZ,
    domainWeightedRegularizedRisk L ΦOther (Finset.univ.filter fun i ↦ a (x i) ≠ zTag)
      Dother d x y lamOther TEOther)

theorem dualComponentWeightedRisk_def {EZ EO J C D : Type*} [Fintype EZ] [Fintype EO]
    [Fintype J] [DecidableEq C] [DecidableEq D] {n : ℕ} (L : ℝ → ℝ → ℝ)
    (ΦZ ΦOther : BinaryDecisionTree.ObliqueDecisionTree J ℝ → ℝ)
    (a : (J → ℝ) → C) (zTag : C) (Dz Dother : Finset D) (d : Fin n → D)
    (x : Fin n → J → ℝ) (y : Fin n → ℝ) (lamZ lamOther : ℝ)
    (TEZ : BinaryDecisionTree.TreeEnsemble EZ J ℝ)
    (TEOther : BinaryDecisionTree.TreeEnsemble EO J ℝ) :
    dualComponentWeightedRisk L ΦZ ΦOther a zTag Dz Dother d x y lamZ lamOther TEZ TEOther =
      (domainWeightedRegularizedRisk L ΦZ (Finset.univ.filter fun i ↦ a (x i) = zTag)
          Dz d x y lamZ TEZ,
        domainWeightedRegularizedRisk L ΦOther (Finset.univ.filter fun i ↦ a (x i) ≠ zTag)
          Dother d x y lamOther TEOther) := by
  rfl

/-- Class-stratified empirical proxy variance `\hat{σ}_c^2 = |V_c|⁻¹ * ∑ i ∈ V_c, (y i - μ i)^2`. -/
noncomputable def stratifiedProxyVariance {ι : Type*} (V_c : Finset ι) (y μ : ι → ℝ) : ℝ :=
  (1 / (V_c.card : ℝ)) * ∑ i ∈ V_c, (y i - μ i) ^ 2

theorem stratifiedProxyVariance_def {ι : Type*} (V_c : Finset ι) (y μ : ι → ℝ) :
    stratifiedProxyVariance V_c y μ = (1 / (V_c.card : ℝ)) * ∑ i ∈ V_c, (y i - μ i) ^ 2 := by
  rfl

/-- Nonnegativity of `stratifiedProxyVariance`. -/
theorem stratifiedProxyVariance_nonneg {ι : Type*} (V_c : Finset ι) (y μ : ι → ℝ) :
    0 ≤ stratifiedProxyVariance V_c y μ :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegative `ℝ≥0` proxy variance for sub-Gaussian buffer computation. -/
noncomputable def stratifiedProxyVarianceNNReal {ι : Type*} (V_c : Finset ι)
    (y μ : ι → ℝ) : ℝ≥0 :=
  Real.toNNReal (stratifiedProxyVariance V_c y μ)

theorem stratifiedProxyVarianceNNReal_def {ι : Type*} (V_c : Finset ι) (y μ : ι → ℝ) :
    stratifiedProxyVarianceNNReal V_c y μ =
      Real.toNNReal (stratifiedProxyVariance V_c y μ) := by
  rfl

@[simp]
theorem coe_stratifiedProxyVarianceNNReal {ι : Type*} (V_c : Finset ι) (y μ : ι → ℝ) :
    (stratifiedProxyVarianceNNReal V_c y μ : ℝ) = stratifiedProxyVariance V_c y μ :=
  Real.coe_toNNReal _ (stratifiedProxyVariance_nonneg V_c y μ)

/-- Closed-loop route chance feasibility using class-stratified empirical proxy variances
`\hat{σ}_c^2`. -/
theorem closed_loop_route_chance_feasibility {ι N C Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (act : N → C) (valBucket : C → Finset ι) (y μ_val : ι → ℝ)
    (μ : N → ℝ) (ε : N → Ω → ℝ) (t : DepotVertex N → DepotVertex N → ℝ) {H α : ℝ} {R : List N}
    (hR : R.Nodup) (h_indep : iIndepFun ε P)
    (h_subG : ∀ i ∈ R,
      HasSubgaussianMGF (ε i) (stratifiedProxyVarianceNNReal (valBucket (act i)) y μ_val) P)
    (hα : α ∈ Set.Ioc 0 1)
    (h_buf : routeMeanService μ R + routeTravelTime t R +
      subgaussianRouteBuffer
        (fun i ↦ stratifiedProxyVarianceNNReal (valBucket (act i)) y μ_val) α R ≤ H) :
    IsRouteChanceFeasible P (serviceDuration μ ε) t H α R :=
  route_chance_feasibility_of_subgaussian_buffer hR h_indep h_subG hα h_buf

/-- Mean Absolute Error `(1 / |s|) * ∑ i ∈ s, |y i - yhat i|`. -/
noncomputable def forecastMAE {ι : Type*} (s : Finset ι) (y yhat : ι → ℝ) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ i ∈ s, |y i - yhat i|

theorem forecastMAE_def {ι : Type*} (s : Finset ι) (y yhat : ι → ℝ) :
    forecastMAE s y yhat = (1 / (s.card : ℝ)) * ∑ i ∈ s, |y i - yhat i| := by rfl

/-- Root Mean Squared Error `√((1 / |s|) * ∑ i ∈ s, (y i - yhat i)^2)`. -/
noncomputable def forecastRMSE {ι : Type*} (s : Finset ι) (y yhat : ι → ℝ) : ℝ :=
  √((1 / (s.card : ℝ)) * ∑ i ∈ s, (y i - yhat i) ^ 2)

theorem forecastRMSE_def {ι : Type*} (s : Finset ι) (y yhat : ι → ℝ) :
    forecastRMSE s y yhat = √((1 / (s.card : ℝ)) * ∑ i ∈ s, (y i - yhat i) ^ 2) := by rfl

/-- Mean Absolute Percentage Error `(100 / |s|) * ∑ i ∈ s, |(y i - yhat i) / y i|`. -/
noncomputable def forecastMAPE {ι : Type*} (s : Finset ι) (y yhat : ι → ℝ) : ℝ :=
  (100 / (s.card : ℝ)) * ∑ i ∈ s, |(y i - yhat i) / y i|

theorem forecastMAPE_def {ι : Type*} (s : Finset ι) (y yhat : ι → ℝ) :
    forecastMAPE s y yhat = (100 / (s.card : ℝ)) * ∑ i ∈ s, |(y i - yhat i) / y i| := by rfl

/-- Sharpness guard for `forecastMAPE`: under totalized division `a / 0 = 0`, zero targets yield
zero MAPE even when predictions differ. -/
theorem exists_forecastMAPE_zero_of_zero_target :
    ∃ (s : Finset (Fin 1)) (y yhat : Fin 1 → ℝ),
      s.Nonempty ∧ forecastMAPE s y yhat = 0 ∧ y ≠ yhat := by
  refine ⟨Finset.univ, fun _ ↦ 0, fun _ ↦ 1, Finset.univ_nonempty, ?_, ?_⟩
  · simp [forecastMAPE_def]
  · intro h; have h0 := congrFun h 0; norm_num at h0

/-- Expected validation loss `E_val[L(θ)]` via `ProbabilityTheory.populationRisk`. -/
noncomputable def valExpectedLoss {Θ Ω : Type*} [MeasurableSpace Ω] (P_val : Measure Ω)
    (L : Θ → Ω → ℝ) (θ : Θ) : ℝ :=
  ProbabilityTheory.populationRisk P_val L θ

theorem valExpectedLoss_def {Θ Ω : Type*} [MeasurableSpace Ω] (P_val : Measure Ω)
    (L : Θ → Ω → ℝ) (θ : Θ) :
    valExpectedLoss P_val L θ = ProbabilityTheory.populationRisk P_val L θ := by rfl

/-- Gaussian Expected Improvement acquisition `EI(f_min, μ, σ)` via
`ProbabilityTheory.expectedImprovement`. -/
noncomputable def bayesianEI (f_min μ σ : ℝ) : ℝ :=
  ProbabilityTheory.expectedImprovement f_min μ σ

theorem bayesianEI_def (f_min μ σ : ℝ) :
    bayesianEI f_min μ σ = ProbabilityTheory.expectedImprovement f_min μ σ := by rfl

/-- Cyclical temporal encoding `\phi_{cyc}(t; T) = (\sin(2πt/T), \cos(2πt/T)) ∈ S^1`. -/
noncomputable def cyclicalTimeEncoding (T t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![Real.sin (2 * Real.pi * t / T), Real.cos (2 * Real.pi * t / T)]

theorem cyclicalTimeEncoding_def (T t : ℝ) :
    cyclicalTimeEncoding T t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.sin (2 * Real.pi * t / T), Real.cos (2 * Real.pi * t / T)] := by
  rfl

/-- Unconditional unit-circle membership of `cyclicalTimeEncoding T t` in `Metric.sphere 0 1`. -/
theorem cyclicalTimeEncoding_mem_sphere (T t : ℝ) :
    cyclicalTimeEncoding T t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖cyclicalTimeEncoding T t‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change Real.sin (2 * Real.pi * t / T) ^ 2 + Real.cos (2 * Real.pi * t / T) ^ 2 = 1 ^ 2
    rw [Real.sin_sq_add_cos_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Exact `T`-periodicity of `cyclicalTimeEncoding` when `T ≠ 0`. -/
theorem cyclicalTimeEncoding_periodic {T : ℝ} (hT : T ≠ 0) (t : ℝ) (k : ℤ) :
    cyclicalTimeEncoding T (t + k * T) = cyclicalTimeEncoding T t := by
  ext i
  have hangle : 2 * Real.pi * (t + k * T) / T = 2 * Real.pi * t / T + k * (2 * Real.pi) := by
    field_simp [hT]
  fin_cases i
  · change Real.sin (2 * Real.pi * (t + k * T) / T) = Real.sin (2 * Real.pi * t / T)
    rw [hangle, Real.sin_add_int_mul_two_pi]
  · change Real.cos (2 * Real.pi * (t + k * T) / T) = Real.cos (2 * Real.pi * t / T)
    rw [hangle, Real.cos_add_int_mul_two_pi]

/-- Split-gain feature importance `Gain_j` averaged over `M` trees. -/
noncomputable def featureGainImportance {M : ℕ} {S J : Type*} [DecidableEq J]
    (splits : Fin M → Finset S) (splitFeat : S → J) (gain : S → ℝ) (j : J) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ∑ s ∈ (splits m).filter (fun s ↦ splitFeat s = j), gain s

theorem featureGainImportance_def {M : ℕ} {S J : Type*} [DecidableEq J]
    (splits : Fin M → Finset S) (splitFeat : S → J) (gain : S → ℝ) (j : J) :
    featureGainImportance splits splitFeat gain j =
      (1 / (M : ℝ)) *
        ∑ m : Fin M, ∑ s ∈ (splits m).filter (fun s ↦ splitFeat s = j), gain s := by
  rfl

/-- Conservation of total split-gain importance across all features `j : J`. -/
theorem sum_featureGainImportance {M : ℕ} {S J : Type*} [Fintype J] [DecidableEq J]
    (splits : Fin M → Finset S) (splitFeat : S → J) (gain : S → ℝ) :
    ∑ j : J, featureGainImportance splits splitFeat gain j =
      (1 / (M : ℝ)) * ∑ m : Fin M, ∑ s ∈ splits m, gain s := by
  simp_rw [featureGainImportance_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_fiberwise (splits m) splitFeat gain

end ForecastingAndEvaluation

/-! ### Section 6.0: Real, Default, and Forecast Duration Strategies -/

section DurationStrategies

/-- Real observed duration `τ_i^{real} = t_{completion, i} - t_{start, i}` from start and
completion timestamps. -/
def realDuration {N : Type*} (tStart tCompletion : N → ℝ) (i : N) : ℝ :=
  tCompletion i - tStart i

@[simp]
theorem realDuration_apply {N : Type*} (tStart tCompletion : N → ℝ) (i : N) :
    realDuration tStart tCompletion i = tCompletion i - tStart i := by rfl

/-- Empirical default class duration `|V_c|⁻¹ * ∑ j ∈ V_c, τ j` computed as the historical mean
over observations `V_c` of an activity class. -/
noncomputable def defaultClassDuration {ι : Type*} (V_c : Finset ι) (τ : ι → ℝ) : ℝ :=
  (∑ j ∈ V_c, τ j) / (V_c.card : ℝ)

@[simp]
theorem defaultClassDuration_apply {ι : Type*} (V_c : Finset ι) (τ : ι → ℝ) :
    defaultClassDuration V_c τ = (∑ j ∈ V_c, τ j) / (V_c.card : ℝ) := by rfl

/-- Nonnegativity of `defaultClassDuration` under nonnegative historical observations. -/
theorem defaultClassDuration_nonneg {ι : Type*} {V_c : Finset ι} {τ : ι → ℝ}
    (hτ : ∀ j ∈ V_c, 0 ≤ τ j) : 0 ≤ defaultClassDuration V_c τ :=
  div_nonneg (Finset.sum_nonneg hτ) (Nat.cast_nonneg _)

/-- Default duration strategy `τ_i^{default}` assigning the empirical historical mean of
`histBucket (act i)` to each customer `i`. -/
noncomputable def defaultCustomerDuration {N C ι : Type*} (act : N → C)
    (histBucket : C → Finset ι) (τ : ι → ℝ) (i : N) : ℝ :=
  defaultClassDuration (histBucket (act i)) τ

@[simp]
theorem defaultCustomerDuration_apply {N C ι : Type*} (act : N → C) (histBucket : C → Finset ι)
    (τ : ι → ℝ) (i : N) :
    defaultCustomerDuration act histBucket τ i = defaultClassDuration (histBucket (act i)) τ := by
  rfl

/-- Nonnegativity of `defaultCustomerDuration` under nonnegative historical observations. -/
theorem defaultCustomerDuration_nonneg {N C ι : Type*} (act : N → C)
    (histBucket : C → Finset ι) {τ : ι → ℝ} (hτ : ∀ j, 0 ≤ τ j) (i : N) :
    0 ≤ defaultCustomerDuration act histBucket τ i :=
  defaultClassDuration_nonneg fun j _ ↦ hτ j

/-- Contextual ML forecast duration strategy `τ_i^{forecast} = f(x_i)` evaluating predictor `f`
on customer feature vector `feat i`. -/
def forecastDuration {N X : Type*} (f : X → ℝ) (feat : N → X) (i : N) : ℝ :=
  f (feat i)

@[simp]
theorem forecastDuration_apply {N X : Type*} (f : X → ℝ) (feat : N → X) (i : N) :
    forecastDuration f feat i = f (feat i) := by rfl

/-- Strictly tighter sub-Gaussian safety buffer under contextual forecasts compared with default
class means whenever contextual residual proxy variance is strictly smaller along a non-empty
route `R`. -/
theorem subgaussianRouteBuffer_forecast_lt_default {N C ι : Type*} (act : N → C)
    (valBucket : C → Finset ι) (y μ_fcst μ_def : ι → ℝ) {α : ℝ} {R : List N}
    (h_ne : R ≠ []) (hα : α ∈ Set.Ioo 0 1)
    (hlt : ∀ i ∈ R,
      stratifiedProxyVarianceNNReal (valBucket (act i)) y μ_fcst <
        stratifiedProxyVarianceNNReal (valBucket (act i)) y μ_def) :
    subgaussianRouteBuffer
        (fun i ↦ stratifiedProxyVarianceNNReal (valBucket (act i)) y μ_fcst) α R <
      subgaussianRouteBuffer
        (fun i ↦ stratifiedProxyVarianceNNReal (valBucket (act i)) y μ_def) α R := by
  refine subgaussianRouteBuffer_lt_of_variance_lt hα ?_
  rcases List.exists_cons_of_ne_nil h_ne with ⟨i, rest, rfl⟩
  simp only [routeProxyVariance_cons]
  exact add_lt_add_of_lt_of_le (hlt i List.mem_cons_self)
    (routeProxyVariance_mono fun j hj ↦ (hlt j (List.mem_cons_of_mem i hj)).le)

end DurationStrategies

end Papers.arxiv_2601_07514
