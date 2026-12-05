module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Yang, Yiran Wang, Shuai Li, Fujun
   Cao, Xuefei Yan, Junmin Liu, "From Simple to Complex: Curriculum-Guided Physics-Informed
   Neural Networks via Gaussian Mixture Models", arXiv:2605.19263 (v1),
   https://arxiv.org/abs/2605.19263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# CGMPINN Definitions, Curriculum Weighting, and Assumptions

Core definitions, curriculum-guided Gaussian mixture (CGM) sample weighting, ReLoBRaLo adaptive
loss balancing, optimization assumptions, and statistical risk functionals for CGMPINN.

## Main declarations

- `Papers.arxiv_2605_19263.pdeResidual`, `bcResidual`, `icResidual`, `unweightedEmpiricalLoss`,
  `weightedEmpiricalLoss`, `bcLoss`, `icLoss`, `standardPinnTotalLoss`, `totalLoss`:
  PINN pointwise residuals and unweighted/weighted empirical MSE losses.
- `Papers.arxiv_2605_19263.gmmDensity`, `gmmResponsibility`, `componentDifficulty`,
  `normalizedDifficulty`, `curriculumParam`, `easyWeight`, `hardWeight`, `clComponentWeight`,
  `precisionFactor`, `effectivePrecision`, `combinedComponentWeight`, `rawSampleWeight`,
  `normalizedSampleWeight`, `cgmSampleWeights`: CGM residual modeling and dual curriculum weights.
- `Papers.arxiv_2605_19263.relobraloEMA`, `relobraloRatio`, `relobraloWeight`:
  ReLoBRaLo exponential moving average and temperature-scaled softmax loss weights.
- `Papers.arxiv_2605_19263.IsSmoothTotalLoss`, `IsBoundedGMMVariances`, `IsGDSequence`,
  `HasSummableDrift`, `IsUniformPL`, `HasBoundedDrift`, `IsBoundedResidualClass`,
  `IsBoundedWeightFunction`: formal counterparts of Appendix A assumptions (`A.1`, `A.3`, `A.5`,
  `A.11`, `A.12`, `A.16`, `A.17`).
- `Papers.arxiv_2605_19263.spaceTimeDomain`, `populationUnweightedRisk`,
  `populationWeightedRisk`, `squaredResidualClass`, `weightedSquaredResidualClass`:
  population PDE risks and hypothesis classes over space-time domains.

## Source correspondence

Formalizes Section 2 (`sec:cgmpinn`) and Appendix A.1 / A.3 setup (`app:assumptions`,
`app:generalization`) of `main.tex` (`arXiv:2605.19263v1`):
- Eqs. `eq:pde_ibvp`, `eq:res_pde`--`eq:res_ic`, `eq:standard_pinn_loss`:
  `pdeResidual`, `bcResidual`, `icResidual`, `unweightedEmpiricalLoss`, `standardPinnTotalLoss`.
- Eqs. `eq:gmm_pdf`--`eq:weighted_pde_loss`: `gmmDensity`, `gmmResponsibility`,
  `componentDifficulty`, `normalizedDifficulty`, `curriculumParam`, `easyWeight`, `hardWeight`,
  `clComponentWeight`, `precisionFactor`, `effectivePrecision`, `combinedComponentWeight`,
  `rawSampleWeight`, `normalizedSampleWeight`, `weightedEmpiricalLoss`, `cgmSampleWeights`.
- Eqs. `eq:relobralo_ema`--`eq:bc_ic_loss`: `relobraloEMA`, `relobraloRatio`, `relobraloWeight`,
  `totalLoss`, `bcLoss`, `icLoss`.
- Assumptions `ass:smooth_total`, `ass:bounded_variances`, `ass:summable_drift`, `ass:PL`,
  `ass:bounded_drift`, `ass:bounded_residual`, `ass:bounded_weight_function` and Eqs.
  `eq:app_population_unweighted`, `eq:app_population_weighted`, `eq:app_function_class`,
  `eq:app_weighted_function_class`.

## Formalization Notes

None for the definitions and assumptions in this module.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_19263

/-! ### 1. PINN Residuals and Empirical Losses -/

section ResidualsAndLosses

/-- Pointwise interior PDE residual
$r_{\mathrm{PDE}}(\boldsymbol{x}, t; \theta) = \mathcal{D}[\hat{u}_\theta](\boldsymbol{x}, t) -
f(\boldsymbol{x}, t)$. -/
def pdeResidual {d p : ℕ}
    (D : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  D (uHat θ) z - f z

lemma pdeResidual_def {d p : ℕ}
    (D : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    pdeResidual D uHat f θ z = D (uHat θ) z - f z := rfl

@[simp]
lemma pdeResidual_apply {d p : ℕ}
    (D : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    pdeResidual D uHat f θ z = D (uHat θ) z - f z := rfl

/-- Pointwise boundary residual
$r_{\mathrm{BC}}(\boldsymbol{x}, t; \theta) = \mathcal{B}[\hat{u}_\theta](\boldsymbol{x}, t) -
g(\boldsymbol{x}, t)$. -/
def bcResidual {d p : ℕ}
    (B : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  B (uHat θ) z - g z

lemma bcResidual_def {d p : ℕ}
    (B : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    bcResidual B uHat g θ z = B (uHat θ) z - g z := rfl

@[simp]
lemma bcResidual_apply {d p : ℕ}
    (B : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    bcResidual B uHat g θ z = B (uHat θ) z - g z := rfl

/-- Pointwise initial-condition residual
$r_{\mathrm{IC}}(\boldsymbol{x}; \theta) = \hat{u}_\theta(\boldsymbol{x}, 0) -
u_0(\boldsymbol{x})$. -/
def icResidual {d p : ℕ}
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uHat θ (x, 0) - u₀ x

lemma icResidual_def {d p : ℕ}
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) :
    icResidual uHat u₀ θ x = uHat θ (x, 0) - u₀ x := rfl

@[simp]
lemma icResidual_apply {d p : ℕ}
    (uHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) :
    icResidual uHat u₀ θ x = uHat θ (x, 0) - u₀ x := rfl

/-- Standard unweighted empirical PDE MSE loss
$\mathcal{L}_{\mathrm{PDE}} = \frac{1}{N} \sum_{i=1}^{N} r_i^2$. -/
def unweightedEmpiricalLoss {N : ℕ} (r : Fin N → ℝ) : ℝ :=
  ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, r i ^ 2

lemma unweightedEmpiricalLoss_def {N : ℕ} (r : Fin N → ℝ) :
    unweightedEmpiricalLoss r = ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, r i ^ 2 := rfl

@[simp]
lemma unweightedEmpiricalLoss_apply {N : ℕ} (r : Fin N → ℝ) :
    unweightedEmpiricalLoss r = ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, r i ^ 2 := rfl

/-- Unweighted empirical MSE loss is nonnegative. -/
theorem unweightedEmpiricalLoss_nonneg {N : ℕ} (r : Fin N → ℝ) :
    0 ≤ unweightedEmpiricalLoss r := by
  rw [unweightedEmpiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i))

/-- Curriculum-weighted empirical PDE loss
$\mathcal{L}_{\mathrm{PDE}}^w = \frac{1}{N} \sum_{i=1}^{N} w_i r_i^2$. -/
def weightedEmpiricalLoss {N : ℕ} (w r : Fin N → ℝ) : ℝ :=
  ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, w i * r i ^ 2

lemma weightedEmpiricalLoss_def {N : ℕ} (w r : Fin N → ℝ) :
    weightedEmpiricalLoss w r = ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, w i * r i ^ 2 := rfl

@[simp]
lemma weightedEmpiricalLoss_apply {N : ℕ} (w r : Fin N → ℝ) :
    weightedEmpiricalLoss w r = ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin N, w i * r i ^ 2 := rfl

/-- Weighted empirical MSE loss is nonnegative when all weights are nonnegative. -/
theorem weightedEmpiricalLoss_nonneg {N : ℕ} {w r : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ weightedEmpiricalLoss w r := by
  rw [weightedEmpiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (r i)))

/-- Unweighted empirical loss expressed via `ProbabilityTheory.empiricalExpectation`. -/
theorem unweightedEmpiricalLoss_eq_empiricalExpectation {α : Type*} {N : ℕ}
    (z : Fin N → α) (r : α → ℝ) :
    unweightedEmpiricalLoss (fun i ↦ r (z i)) =
      ProbabilityTheory.empiricalExpectation z (fun a ↦ r a ^ 2) := by
  simp [ProbabilityTheory.empiricalExpectation_def]

/-- Weighted empirical loss expressed via `ProbabilityTheory.empiricalExpectation`. -/
theorem weightedEmpiricalLoss_eq_empiricalExpectation {α : Type*} {N : ℕ}
    (z : Fin N → α) (w r : α → ℝ) :
    weightedEmpiricalLoss (fun i ↦ w (z i)) (fun i ↦ r (z i)) =
      ProbabilityTheory.empiricalExpectation z (fun a ↦ w a * r a ^ 2) := by
  simp [ProbabilityTheory.empiricalExpectation_def]

/-- Boundary MSE loss $\mathcal{L}_{\mathrm{BC}}$. -/
def bcLoss {N : ℕ} (rBC : Fin N → ℝ) : ℝ :=
  unweightedEmpiricalLoss rBC

lemma bcLoss_def {N : ℕ} (rBC : Fin N → ℝ) : bcLoss rBC = unweightedEmpiricalLoss rBC := rfl

@[simp]
lemma bcLoss_apply {N : ℕ} (rBC : Fin N → ℝ) : bcLoss rBC = unweightedEmpiricalLoss rBC := rfl

/-- Initial-condition MSE loss $\mathcal{L}_{\mathrm{IC}}$. -/
def icLoss {N : ℕ} (rIC : Fin N → ℝ) : ℝ :=
  unweightedEmpiricalLoss rIC

lemma icLoss_def {N : ℕ} (rIC : Fin N → ℝ) : icLoss rIC = unweightedEmpiricalLoss rIC := rfl

@[simp]
lemma icLoss_apply {N : ℕ} (rIC : Fin N → ℝ) : icLoss rIC = unweightedEmpiricalLoss rIC := rfl

/-- Standard PINN composite loss
$\mathcal{L}_{\mathrm{PDE}} + \lambda_{\mathrm{BC}} \mathcal{L}_{\mathrm{BC}} +
\lambda_{\mathrm{IC}} \mathcal{L}_{\mathrm{IC}}$. -/
def standardPinnTotalLoss {NΩ NBC NIC : ℕ} (rPDE : Fin NΩ → ℝ) (rBC : Fin NBC → ℝ)
    (rIC : Fin NIC → ℝ) (lamBC lamIC : ℝ) : ℝ :=
  unweightedEmpiricalLoss rPDE + lamBC * bcLoss rBC + lamIC * icLoss rIC

lemma standardPinnTotalLoss_def {NΩ NBC NIC : ℕ} (rPDE : Fin NΩ → ℝ) (rBC : Fin NBC → ℝ)
    (rIC : Fin NIC → ℝ) (lamBC lamIC : ℝ) :
    standardPinnTotalLoss rPDE rBC rIC lamBC lamIC =
      unweightedEmpiricalLoss rPDE + lamBC * bcLoss rBC + lamIC * icLoss rIC := rfl

/-- Standard PINN composite loss is nonnegative for nonnegative penalty weights `lamBC`,
`lamIC`. -/
theorem standardPinnTotalLoss_nonneg {NΩ NBC NIC : ℕ} (rPDE : Fin NΩ → ℝ) (rBC : Fin NBC → ℝ)
    (rIC : Fin NIC → ℝ) {lamBC lamIC : ℝ} (hBC : 0 ≤ lamBC) (hIC : 0 ≤ lamIC) :
    0 ≤ standardPinnTotalLoss rPDE rBC rIC lamBC lamIC := by
  rw [standardPinnTotalLoss_def, bcLoss_def, icLoss_def]
  exact add_nonneg
    (add_nonneg (unweightedEmpiricalLoss_nonneg _)
      (mul_nonneg hBC (unweightedEmpiricalLoss_nonneg _)))
    (mul_nonneg hIC (unweightedEmpiricalLoss_nonneg _))

/-- Adaptive total loss
$\lambda_{\mathrm{PDE}} \mathcal{L}_{\mathrm{PDE}}^w + \lambda_{\mathrm{BC}}
\mathcal{L}_{\mathrm{BC}} + \lambda_{\mathrm{IC}} \mathcal{L}_{\mathrm{IC}}$. -/
def totalLoss (lamPDE lamBC lamIC lPDEW lBC lIC : ℝ) : ℝ :=
  lamPDE * lPDEW + lamBC * lBC + lamIC * lIC

lemma totalLoss_def (lamPDE lamBC lamIC lPDEW lBC lIC : ℝ) :
    totalLoss lamPDE lamBC lamIC lPDEW lBC lIC =
      lamPDE * lPDEW + lamBC * lBC + lamIC * lIC := rfl

@[simp]
lemma totalLoss_apply (lamPDE lamBC lamIC lPDEW lBC lIC : ℝ) :
    totalLoss lamPDE lamBC lamIC lPDEW lBC lIC =
      lamPDE * lPDEW + lamBC * lBC + lamIC * lIC := rfl

/-- Adaptive total loss is nonnegative when weights and loss components are nonnegative. -/
theorem totalLoss_nonneg {lamPDE lamBC lamIC lPDEW lBC lIC : ℝ}
    (h1 : 0 ≤ lamPDE) (h2 : 0 ≤ lamBC) (h3 : 0 ≤ lamIC)
    (hl1 : 0 ≤ lPDEW) (hl2 : 0 ≤ lBC) (hl3 : 0 ≤ lIC) :
    0 ≤ totalLoss lamPDE lamBC lamIC lPDEW lBC lIC := by
  rw [totalLoss_def]
  exact add_nonneg (add_nonneg (mul_nonneg h1 hl1) (mul_nonneg h2 hl2)) (mul_nonneg h3 hl3)

end ResidualsAndLosses

/-! ### 2. Curriculum-Guided Gaussian Mixture (CGM) Module -/

section CGMModule

/-- Gaussian mixture model probability density $p(r) = \sum_{m=1}^K \pi_m
\mathcal{N}(r \mid \mu_m, \sigma_m^2)$, directly reusing
`TauCeti.Probability.gaussianMixturePDFReal`. -/
def gmmDensity {K : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) (var : Fin K → ℝ≥0)
    (r : ℝ) : ℝ :=
  TauCeti.Probability.gaussianMixturePDFReal mix μ var r

lemma gmmDensity_def {K : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ) (var : Fin K → ℝ≥0)
    (r : ℝ) :
    gmmDensity mix μ var r = TauCeti.Probability.gaussianMixturePDFReal mix μ var r := rfl

@[simp]
lemma gmmDensity_apply {K : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    (var : Fin K → ℝ≥0) (r : ℝ) :
    gmmDensity mix μ var r =
      ∑ m : Fin K, (mix.weights m : ℝ) * gaussianPDFReal (μ m) (var m) r :=
  TauCeti.Probability.gaussianMixturePDFReal_def mix μ var r

/-- Posterior responsibility $\gamma_{im}$ of Gaussian component $m$ for residual $r_i$. -/
def gmmResponsibility {K N : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    (var : Fin K → ℝ≥0) (r : Fin N → ℝ) (i : Fin N) (m : Fin K) : ℝ :=
  ((mix.weights m : ℝ) * gaussianPDFReal (μ m) (var m) (r i)) /
    TauCeti.Probability.gaussianMixturePDFReal mix μ var (r i)

lemma gmmResponsibility_def {K N : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    (var : Fin K → ℝ≥0) (r : Fin N → ℝ) (i : Fin N) (m : Fin K) :
    gmmResponsibility mix μ var r i m =
      ((mix.weights m : ℝ) * gaussianPDFReal (μ m) (var m) (r i)) /
        TauCeti.Probability.gaussianMixturePDFReal mix μ var (r i) := rfl

/-- Every GMM posterior responsibility is nonnegative. -/
theorem gmmResponsibility_nonneg {K N : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    (var : Fin K → ℝ≥0) (r : Fin N → ℝ) (i : Fin N) (m : Fin K) :
    0 ≤ gmmResponsibility mix μ var r i m := by
  rw [gmmResponsibility_def]
  exact div_nonneg
    (mul_nonneg (NNReal.coe_nonneg _) (gaussianPDFReal_nonneg _ _ _))
    (TauCeti.Probability.gaussianMixturePDFReal_nonneg mix μ var (r i))

/-- Under positive component variances, `gmmDensity` is strictly positive everywhere. -/
theorem gmmDensity_pos {K : ℕ} (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    {var : Fin K → ℝ≥0} (hσ : ∀ m : Fin K, var m ≠ 0) (r : ℝ) :
    0 < gmmDensity mix μ var r := by
  rw [gmmDensity_def]
  have hsum : ∑ m : Fin K, (mix.weights m : ℝ) = 1 := by
    exact_mod_cast mix.total_of_fintype
  have hpos_m : ∃ m : Fin K, 0 < mix.weights m := by
    by_contra hno
    push Not at hno
    have hzero : ∀ m : Fin K, (mix.weights m : ℝ) = 0 := fun m ↦ by
      have hm : mix.weights m = 0 := le_antisymm (hno m) (mix.weights_nonneg m)
      simp [hm]
    simp [hzero] at hsum
  obtain ⟨m, hm⟩ := hpos_m
  exact TauCeti.Probability.gaussianMixturePDFReal_pos ⟨m, hm, hσ m⟩ r

/-- For each sample $i$, the GMM posterior responsibilities $\gamma_{im}$ sum to $1$. -/
theorem gmmResponsibility_sum_eq_one {K N : ℕ} (mix : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → ℝ) {var : Fin K → ℝ≥0} (hσ : ∀ m : Fin K, var m ≠ 0) (r : Fin N → ℝ)
    (i : Fin N) :
    ∑ m : Fin K, gmmResponsibility mix μ var r i m = 1 := by
  have hden : 0 < TauCeti.Probability.gaussianMixturePDFReal mix μ var (r i) :=
    gmmDensity_pos mix μ hσ (r i)
  simp only [gmmResponsibility_def, ← Finset.sum_div,
    ← TauCeti.Probability.gaussianMixturePDFReal_def]
  exact div_self hden.ne'

/-- Under positive variances, every posterior responsibility lies in `[0, 1]`. -/
theorem gmmResponsibility_le_one {K N : ℕ} (mix : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → ℝ) {var : Fin K → ℝ≥0} (hσ : ∀ m : Fin K, var m ≠ 0) (r : Fin N → ℝ)
    (i : Fin N) (m : Fin K) :
    gmmResponsibility mix μ var r i m ≤ 1 := by
  have hle : gmmResponsibility mix μ var r i m ≤
      ∑ l : Fin K, gmmResponsibility mix μ var r i l :=
    Finset.single_le_sum (fun l _ ↦ gmmResponsibility_nonneg mix μ var r i l) (Finset.mem_univ m)
  simpa [gmmResponsibility_sum_eq_one mix μ hσ r i] using hle

/-- Component-level difficulty score
$d_m = \frac{\sum_{i=1}^N \gamma_{im} r_i^2}{\sum_{i=1}^N \gamma_{im} + \epsilon}$. -/
def componentDifficulty {K N : ℕ} (γ : Fin N → Fin K → ℝ) (r : Fin N → ℝ) (ε : ℝ)
    (m : Fin K) : ℝ :=
  (∑ i : Fin N, γ i m * r i ^ 2) / ((∑ i : Fin N, γ i m) + ε)

lemma componentDifficulty_def {K N : ℕ} (γ : Fin N → Fin K → ℝ) (r : Fin N → ℝ) (ε : ℝ)
    (m : Fin K) :
    componentDifficulty γ r ε m =
      (∑ i : Fin N, γ i m * r i ^ 2) / ((∑ i : Fin N, γ i m) + ε) := rfl

/-- Component difficulty is nonnegative when responsibilities are nonnegative and $\epsilon > 0$. -/
theorem componentDifficulty_nonneg {K N : ℕ} {γ : Fin N → Fin K → ℝ}
    (hγ : ∀ i m, 0 ≤ γ i m) (r : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) (m : Fin K) :
    0 ≤ componentDifficulty γ r ε m := by
  rw [componentDifficulty_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i m) (sq_nonneg _))
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hγ i m) hε.le)

/-- Normalized component difficulty
$\tilde{d}_m = \frac{d_m - d_{\min}}{d_{\max} - d_{\min} + \epsilon}$. -/
def normalizedDifficulty {K : ℕ} [NeZero K] (d : Fin K → ℝ) (ε : ℝ) (m : Fin K) : ℝ :=
  let dMin := Finset.univ.inf' Finset.univ_nonempty d
  let dMax := Finset.univ.sup' Finset.univ_nonempty d
  (d m - dMin) / (dMax - dMin + ε)

lemma normalizedDifficulty_def {K : ℕ} [NeZero K] (d : Fin K → ℝ) (ε : ℝ) (m : Fin K) :
    normalizedDifficulty d ε m =
      (d m - Finset.univ.inf' Finset.univ_nonempty d) /
        (Finset.univ.sup' Finset.univ_nonempty d -
          Finset.univ.inf' Finset.univ_nonempty d + ε) := rfl

/-- Normalized component difficulty lies in `[0, 1]` whenever `0 < ε`. -/
theorem normalizedDifficulty_mem_Icc {K : ℕ} [NeZero K] (d : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε)
    (m : Fin K) :
    normalizedDifficulty d ε m ∈ Set.Icc 0 1 := by
  rw [normalizedDifficulty_def, Set.mem_Icc]
  have hmin : Finset.univ.inf' Finset.univ_nonempty d ≤ d m :=
    Finset.inf'_le d (Finset.mem_univ m)
  have hmax : d m ≤ Finset.univ.sup' Finset.univ_nonempty d :=
    Finset.le_sup' d (Finset.mem_univ m)
  have hden : 0 < Finset.univ.sup' Finset.univ_nonempty d -
      Finset.univ.inf' Finset.univ_nonempty d + ε := by linarith
  exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Curriculum schedule parameter $\tau(k) = \min\bigl(k / (k_{\max} c_{\mathrm{sat}}), 1\bigr)$. -/
def curriculumParam (k kMax : ℕ) (cSat : ℝ) : ℝ :=
  min ((k : ℝ) / ((kMax : ℝ) * cSat)) 1

lemma curriculumParam_def (k kMax : ℕ) (cSat : ℝ) :
    curriculumParam k kMax cSat = min ((k : ℝ) / ((kMax : ℝ) * cSat)) 1 := rfl

/-- Curriculum parameter lies in `[0, 1]` whenever `0 ≤ cSat`. -/
theorem curriculumParam_mem_Icc (k kMax : ℕ) {cSat : ℝ} (hc : 0 ≤ cSat) :
    curriculumParam k kMax cSat ∈ Set.Icc 0 1 := by
  rw [curriculumParam_def, Set.mem_Icc]
  have hnn : 0 ≤ (k : ℝ) / ((kMax : ℝ) * cSat) :=
    div_nonneg (Nat.cast_nonneg k) (mul_nonneg (Nat.cast_nonneg kMax) hc)
  exact ⟨le_min hnn zero_le_one, min_le_right _ _⟩

/-- Curriculum parameter is monotonically nondecreasing in iteration `k`. -/
theorem curriculumParam_mono {k₁ k₂ kMax : ℕ} (hk : k₁ ≤ k₂) {cSat : ℝ} (hc : 0 ≤ cSat) :
    curriculumParam k₁ kMax cSat ≤ curriculumParam k₂ kMax cSat := by
  simp only [curriculumParam_def]
  refine min_le_min ?_ le_rfl
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
    (mul_nonneg (Nat.cast_nonneg kMax) hc)

/-- Curriculum parameter saturates identically to `1` once `k ≥ kMax * cSat`. -/
theorem curriculumParam_eq_one_of_ge {k kMax : ℕ} (hkMax : 0 < kMax) {cSat : ℝ} (hc : 0 < cSat)
    (hsat : (kMax : ℝ) * cSat ≤ (k : ℝ)) :
    curriculumParam k kMax cSat = 1 := by
  rw [curriculumParam_def, min_eq_right_iff]
  have hden : 0 < (kMax : ℝ) * cSat := mul_pos (Nat.cast_pos.mpr hkMax) hc
  exact (one_le_div hden).mpr hsat

/-- Easy-favoring component weight $w_m^{\mathrm{easy}} = \exp(-\beta \tilde{d}_m)$. -/
def easyWeight (β dTilde : ℝ) : ℝ :=
  Real.exp (-β * dTilde)

lemma easyWeight_def (β dTilde : ℝ) : easyWeight β dTilde = Real.exp (-β * dTilde) := rfl

@[simp]
lemma easyWeight_apply (β dTilde : ℝ) : easyWeight β dTilde = Real.exp (-β * dTilde) := rfl

/-- Hard-favoring component weight $w_m^{\mathrm{hard}} = \exp(-\beta (1 - \tilde{d}_m))$. -/
def hardWeight (β dTilde : ℝ) : ℝ :=
  Real.exp (-β * (1 - dTilde))

lemma hardWeight_def (β dTilde : ℝ) :
    hardWeight β dTilde = Real.exp (-β * (1 - dTilde)) := rfl

@[simp]
lemma hardWeight_apply (β dTilde : ℝ) :
    hardWeight β dTilde = Real.exp (-β * (1 - dTilde)) := rfl

/-- Curriculum-controlled component weight
$w_m^{\mathrm{CL}}(\tau) = (1 - \tau) w_m^{\mathrm{easy}} + \tau w_m^{\mathrm{hard}}$. -/
def clComponentWeight (β τ dTilde : ℝ) : ℝ :=
  (1 - τ) * easyWeight β dTilde + τ * hardWeight β dTilde

lemma clComponentWeight_def (β τ dTilde : ℝ) :
    clComponentWeight β τ dTilde = (1 - τ) * easyWeight β dTilde + τ * hardWeight β dTilde := rfl

@[simp]
lemma clComponentWeight_apply (β τ dTilde : ℝ) :
    clComponentWeight β τ dTilde = (1 - τ) * easyWeight β dTilde + τ * hardWeight β dTilde := rfl

/-- Normalized component precision factor
$v_m = (\sigma_m^2 + \epsilon)^{-1} / \max_l (\sigma_l^2 + \epsilon)^{-1}$. -/
def precisionFactor {K : ℕ} [NeZero K] (var : Fin K → ℝ≥0) (ε : ℝ) (m : Fin K) : ℝ :=
  ((var m : ℝ) + ε)⁻¹ /
    Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹)

lemma precisionFactor_def {K : ℕ} [NeZero K] (var : Fin K → ℝ≥0) (ε : ℝ) (m : Fin K) :
    precisionFactor var ε m =
      ((var m : ℝ) + ε)⁻¹ /
        Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) := rfl

/-- Precision factor is strictly positive for `0 < ε`. -/
theorem precisionFactor_pos {K : ℕ} [NeZero K] (var : Fin K → ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (m : Fin K) :
    0 < precisionFactor var ε m := by
  rw [precisionFactor_def]
  have hterm : ∀ l : Fin K, 0 < ((var l : ℝ) + ε)⁻¹ := fun l ↦
    inv_pos.mpr (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε)
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) :=
    lt_of_lt_of_le (hterm m) (Finset.le_sup' (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹)
      (Finset.mem_univ m))
  exact div_pos (hterm m) hsup

/-- Precision factor is at most `1` for `0 < ε`. -/
theorem precisionFactor_le_one {K : ℕ} [NeZero K] (var : Fin K → ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (m : Fin K) :
    precisionFactor var ε m ≤ 1 := by
  rw [precisionFactor_def]
  have hterm : ∀ l : Fin K, 0 < ((var l : ℝ) + ε)⁻¹ := fun l ↦
    inv_pos.mpr (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε)
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹) :=
    lt_of_lt_of_le (hterm m) (Finset.le_sup' (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹)
      (Finset.mem_univ m))
  exact (div_le_one hsup).mpr (Finset.le_sup' (fun l : Fin K ↦ ((var l : ℝ) + ε)⁻¹)
    (Finset.mem_univ m))

/-- Effective modulated precision $\tilde{v}_m(\tau) = (1 - \tau) v_m + \tau$. -/
def effectivePrecision (v τ : ℝ) : ℝ :=
  (1 - τ) * v + τ

lemma effectivePrecision_def (v τ : ℝ) : effectivePrecision v τ = (1 - τ) * v + τ := rfl

@[simp]
lemma effectivePrecision_apply (v τ : ℝ) : effectivePrecision v τ = (1 - τ) * v + τ := rfl

/-- Combined component-level weight $w_m^{\mathrm{comp}}(\tau) = w_m^{\mathrm{CL}}(\tau)
\tilde{v}_m(\tau)$. -/
def combinedComponentWeight (wCL vTilde : ℝ) : ℝ :=
  wCL * vTilde

lemma combinedComponentWeight_def (wCL vTilde : ℝ) :
    combinedComponentWeight wCL vTilde = wCL * vTilde := rfl

@[simp]
lemma combinedComponentWeight_apply (wCL vTilde : ℝ) :
    combinedComponentWeight wCL vTilde = wCL * vTilde := rfl

/-- Pre-normalized sample weight $w_i^{\mathrm{raw}} = \sum_{m=1}^K \gamma_{im}
w_m^{\mathrm{comp}}$. -/
def rawSampleWeight {K N : ℕ} (γ : Fin N → Fin K → ℝ) (wComp : Fin K → ℝ) (i : Fin N) : ℝ :=
  ∑ m : Fin K, γ i m * wComp m

lemma rawSampleWeight_def {K N : ℕ} (γ : Fin N → Fin K → ℝ) (wComp : Fin K → ℝ) (i : Fin N) :
    rawSampleWeight γ wComp i = ∑ m : Fin K, γ i m * wComp m := rfl

/-- Normalized sample weight
$w_i = \frac{N_\Omega w_i^{\mathrm{raw}}}{\sum_{j=1}^{N_\Omega} w_j^{\mathrm{raw}} + \epsilon}$. -/
def normalizedSampleWeight {N : ℕ} (wRaw : Fin N → ℝ) (ε : ℝ) (i : Fin N) : ℝ :=
  ((N : ℝ) * wRaw i) / ((∑ j : Fin N, wRaw j) + ε)

lemma normalizedSampleWeight_def {N : ℕ} (wRaw : Fin N → ℝ) (ε : ℝ) (i : Fin N) :
    normalizedSampleWeight wRaw ε i = ((N : ℝ) * wRaw i) / ((∑ j : Fin N, wRaw j) + ε) := rfl

/-- End-to-end CGM normalized sample weights computed from GMM parameters `(mix, μ, var)`,
snapshot residuals `r`, hyperparameters `(β, ε)`, and curriculum parameter `τ`. -/
def cgmSampleWeights {K N : ℕ} [NeZero K] (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    (var : Fin K → ℝ≥0) (r : Fin N → ℝ) (β ε τ : ℝ) : Fin N → ℝ :=
  let γ := gmmResponsibility mix μ var r
  let d := componentDifficulty γ r ε
  let dTilde := normalizedDifficulty d ε
  let v := precisionFactor var ε
  let wComp : Fin K → ℝ := fun m ↦
    combinedComponentWeight (clComponentWeight β τ (dTilde m)) (effectivePrecision (v m) τ)
  let wRaw := rawSampleWeight γ wComp
  normalizedSampleWeight wRaw ε

lemma cgmSampleWeights_def {K N : ℕ} [NeZero K] (mix : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → ℝ)
    (var : Fin K → ℝ≥0) (r : Fin N → ℝ) (β ε τ : ℝ) :
    cgmSampleWeights mix μ var r β ε τ =
      normalizedSampleWeight
        (rawSampleWeight (gmmResponsibility mix μ var r) fun m ↦
          combinedComponentWeight
            (clComponentWeight β τ (normalizedDifficulty
              (componentDifficulty (gmmResponsibility mix μ var r) r ε) ε m))
            (effectivePrecision (precisionFactor var ε m) τ))
        ε := rfl

end CGMModule

/-! ### 3. ReLoBRaLo Adaptive Loss Balancing -/

section ReLoBRaLo

/-- ReLoBRaLo exponential moving average update
$\bar{L}_c(k) = \alpha \bar{L}_c(k - 1) + (1 - \alpha) L_c(k)$. -/
def relobraloEMA (α LPrev LCurr : ℝ) : ℝ :=
  α * LPrev + (1 - α) * LCurr

lemma relobraloEMA_def (α LPrev LCurr : ℝ) :
    relobraloEMA α LPrev LCurr = α * LPrev + (1 - α) * LCurr := rfl

@[simp]
lemma relobraloEMA_apply (α LPrev LCurr : ℝ) :
    relobraloEMA α LPrev LCurr = α * LPrev + (1 - α) * LCurr := rfl

/-- Relative loss ratio $\varrho_c = L_c / (L_c^{\mathrm{ref}} + \epsilon)$. -/
def relobraloRatio (L LRef ε : ℝ) : ℝ :=
  L / (LRef + ε)

lemma relobraloRatio_def (L LRef ε : ℝ) : relobraloRatio L LRef ε = L / (LRef + ε) := rfl

/-- ReLoBRaLo $\kappa$-scaled softmax loss weight $\lambda_c$. -/
def relobraloWeight {C : ℕ} (L LRef : Fin C → ℝ) (ε κ : ℝ) (c : Fin C) : ℝ :=
  (C : ℝ) * Real.exp (relobraloRatio (L c) (LRef c) ε / κ) /
    ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ)

lemma relobraloWeight_def {C : ℕ} (L LRef : Fin C → ℝ) (ε κ : ℝ) (c : Fin C) :
    relobraloWeight L LRef ε κ c =
      (C : ℝ) * Real.exp (relobraloRatio (L c) (LRef c) ε / κ) /
        ∑ c' : Fin C, Real.exp (relobraloRatio (L c') (LRef c') ε / κ) := rfl

end ReLoBRaLo

/-! ### 4. Optimization and Generalization Assumptions -/

section Assumptions

/-- Smoothness and uniform lower-boundedness condition on the time-varying total loss: for every
iteration `k`, `LTotal k` is continuously differentiable (`ContDiff ℝ 1`), `L`-smooth (`L > 0`)
with gradient `gradient (LTotal k)`, and uniformly bounded below by `LInf`. -/
def IsSmoothTotalLoss {p : ℕ} (L LInf : ℝ)
    (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  0 < L ∧
    (∀ k : ℕ, ContDiff ℝ 1 (LTotal k)) ∧
    (∀ k : ℕ, TauCeti.HasLipschitzGrad L (LTotal k) (gradient (LTotal k))) ∧
    ∀ k : ℕ, ∀ θ : EuclideanSpace ℝ (Fin p), LInf ≤ LTotal k θ

lemma isSmoothTotalLoss_def {p : ℕ} (L LInf : ℝ)
    (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) :
    IsSmoothTotalLoss L LInf LTotal =
      (0 < L ∧ (∀ k : ℕ, ContDiff ℝ 1 (LTotal k)) ∧
        (∀ k : ℕ, TauCeti.HasLipschitzGrad L (LTotal k) (gradient (LTotal k))) ∧
        ∀ k : ℕ, ∀ θ : EuclideanSpace ℝ (Fin p), LInf ≤ LTotal k θ) := rfl

@[simp]
lemma isSmoothTotalLoss_iff {p : ℕ} {L LInf : ℝ}
    {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} :
    IsSmoothTotalLoss L LInf LTotal ↔
      0 < L ∧ (∀ k : ℕ, ContDiff ℝ 1 (LTotal k)) ∧
        (∀ k : ℕ, TauCeti.HasLipschitzGrad L (LTotal k) (gradient (LTotal k))) ∧
        ∀ k : ℕ, ∀ θ : EuclideanSpace ℝ (Fin p), LInf ≤ LTotal k θ := Iff.rfl

/-- Uniform two-sided bounds $0 < \underline{\sigma}^2 \le \sigma_m^2 \le \overline{\sigma}^2$
on all Gaussian mixture component variances. -/
def IsBoundedGMMVariances {K : ℕ} (σLoSq σHiSq : ℝ) (var : Fin K → ℝ≥0) : Prop :=
  0 < σLoSq ∧ σLoSq ≤ σHiSq ∧ ∀ m : Fin K, σLoSq ≤ (var m : ℝ) ∧ (var m : ℝ) ≤ σHiSq

lemma isBoundedGMMVariances_def {K : ℕ} (σLoSq σHiSq : ℝ) (var : Fin K → ℝ≥0) :
    IsBoundedGMMVariances σLoSq σHiSq var =
      (0 < σLoSq ∧ σLoSq ≤ σHiSq ∧
        ∀ m : Fin K, σLoSq ≤ (var m : ℝ) ∧ (var m : ℝ) ≤ σHiSq) := rfl

@[simp]
lemma isBoundedGMMVariances_iff {K : ℕ} {σLoSq σHiSq : ℝ} {var : Fin K → ℝ≥0} :
    IsBoundedGMMVariances σLoSq σHiSq var ↔
      0 < σLoSq ∧ σLoSq ≤ σHiSq ∧
        ∀ m : Fin K, σLoSq ≤ (var m : ℝ) ∧ (var m : ℝ) ≤ σHiSq := Iff.rfl

/-- Under `IsBoundedGMMVariances`, every component variance is nonzero. -/
theorem IsBoundedGMMVariances.ne_zero {K : ℕ} {σLoSq σHiSq : ℝ} {var : Fin K → ℝ≥0}
    (h : IsBoundedGMMVariances σLoSq σHiSq var) (m : Fin K) : var m ≠ 0 := by
  have hpos : (0 : ℝ) < (var m : ℝ) := lt_of_lt_of_le h.1 (h.2.2 m).1
  exact NNReal.coe_pos.mp hpos |>.ne'

/-- Full-batch gradient descent iterate sequence $\theta_{k+1} = \theta_k - \eta \nabla_\theta
\mathcal{L}_{\mathrm{total}}(\theta_k; k)$. -/
def IsGDSequence {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : ℕ, θ (k + 1) = θ k - η • gradient (LTotal k) (θ k)

lemma isGDSequence_def {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) :
    IsGDSequence LTotal η θ =
      ∀ k : ℕ, θ (k + 1) = θ k - η • gradient (LTotal k) (θ k) := rfl

@[simp]
lemma isGDSequence_iff {p : ℕ} {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {η : ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin p)} :
    IsGDSequence LTotal η θ ↔
      ∀ k : ℕ, θ (k + 1) = θ k - η • gradient (LTotal k) (θ k) := Iff.rfl

/-- Summable inter-iteration objective drift along gradient descent iterates: nonnegative drift
bounds $\xi_k \ge 0$ with $\sum_{k=0}^\infty \xi_k < \infty$ and
$\mathcal{L}_{\mathrm{total}}(\theta_{k+1}; k + 1) - \mathcal{L}_{\mathrm{total}}(\theta_{k+1}; k)
\le \xi_k$. -/
def HasSummableDrift {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) (ξ : ℕ → ℝ) : Prop :=
  IsGDSequence LTotal η θ ∧
    (∀ k : ℕ, 0 ≤ ξ k) ∧
    Summable ξ ∧
    ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k

lemma hasSummableDrift_def {p : ℕ} (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin p)) (ξ : ℕ → ℝ) :
    HasSummableDrift LTotal η θ ξ =
      (IsGDSequence LTotal η θ ∧ (∀ k : ℕ, 0 ≤ ξ k) ∧ Summable ξ ∧
        ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k) := rfl

@[simp]
lemma hasSummableDrift_iff {p : ℕ} {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {η : ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin p)} {ξ : ℕ → ℝ} :
    HasSummableDrift LTotal η θ ξ ↔
      IsGDSequence LTotal η θ ∧ (∀ k : ℕ, 0 ≤ ξ k) ∧ Summable ξ ∧
        ∀ k : ℕ, LTotal (k + 1) (θ (k + 1)) - LTotal k (θ (k + 1)) ≤ ξ k := Iff.rfl

/-- Uniform Polyak--Łojasiewicz condition across all iterations `k` with common reference level
`LStar`, reusing `TauCeti.IsPolyakLojasiewicz`. -/
def IsUniformPL {p : ℕ} (μ LStar : ℝ) (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  ∀ k : ℕ, TauCeti.IsPolyakLojasiewicz μ LStar (LTotal k) (gradient (LTotal k))

lemma isUniformPL_def {p : ℕ} (μ LStar : ℝ) (LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ) :
    IsUniformPL μ LStar LTotal =
      ∀ k : ℕ, TauCeti.IsPolyakLojasiewicz μ LStar (LTotal k) (gradient (LTotal k)) := rfl

@[simp]
lemma isUniformPL_iff {p : ℕ} {μ LStar : ℝ} {LTotal : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} :
    IsUniformPL μ LStar LTotal ↔
      ∀ k : ℕ, TauCeti.IsPolyakLojasiewicz μ LStar (LTotal k) (gradient (LTotal k)) := Iff.rfl

/-- Uniform upper bound $\xi_k \le \bar{\xi}$ ($\bar{\xi} \ge 0$) on the objective drift
amplitude sequence. -/
def HasBoundedDrift (ξ : ℕ → ℝ) (ξBar : ℝ) : Prop :=
  0 ≤ ξBar ∧ ∀ k : ℕ, ξ k ≤ ξBar

lemma hasBoundedDrift_def (ξ : ℕ → ℝ) (ξBar : ℝ) :
    HasBoundedDrift ξ ξBar = (0 ≤ ξBar ∧ ∀ k : ℕ, ξ k ≤ ξBar) := rfl

@[simp]
lemma hasBoundedDrift_iff {ξ : ℕ → ℝ} {ξBar : ℝ} :
    HasBoundedDrift ξ ξBar ↔ 0 ≤ ξBar ∧ ∀ k : ℕ, ξ k ≤ ξBar := Iff.rfl

/-- Uniform bound $|r_{\mathrm{PDE}}(z; \theta)| \le M$ on a parameter subset `S` with $M > 0$
(whence $r_{\mathrm{PDE}}^2 \le M^2$). -/
def IsBoundedResidualClass {α Θ : Type*} (rPDE : α → Θ → ℝ) (S : Set Θ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ θ ∈ S, ∀ z : α, |rPDE z θ| ≤ M

lemma isBoundedResidualClass_def {α Θ : Type*} (rPDE : α → Θ → ℝ) (S : Set Θ) (M : ℝ) :
    IsBoundedResidualClass rPDE S M = (0 < M ∧ ∀ θ ∈ S, ∀ z : α, |rPDE z θ| ≤ M) := rfl

@[simp]
lemma isBoundedResidualClass_iff {α Θ : Type*} {rPDE : α → Θ → ℝ} {S : Set Θ} {M : ℝ} :
    IsBoundedResidualClass rPDE S M ↔ 0 < M ∧ ∀ θ ∈ S, ∀ z : α, |rPDE z θ| ≤ M := Iff.rfl

/-- From `|rPDE z θ| ≤ M` (`0 < M`), the squared residual lies in `[0, M ^ 2]`. -/
theorem IsBoundedResidualClass.sq_mem_Icc {α Θ : Type*} {rPDE : α → Θ → ℝ} {S : Set Θ}
    {M : ℝ} (h : IsBoundedResidualClass rPDE S M) {θ : Θ} (hθ : θ ∈ S) (z : α) :
    rPDE z θ ^ 2 ∈ Set.Icc 0 (M ^ 2) := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [← sq_abs (rPDE z θ)]
  exact sq_le_sq' (by linarith [abs_nonneg (rPDE z θ), h.2 θ hθ z]) (h.2 θ hθ z)

/-- Boundedness of a frozen weight function $0 \le w(z) \le W$ with $W \ge 1$. -/
def IsBoundedWeightFunction {α : Type*} (w : α → ℝ) (W : ℝ) : Prop :=
  1 ≤ W ∧ ∀ z : α, 0 ≤ w z ∧ w z ≤ W

lemma isBoundedWeightFunction_def {α : Type*} (w : α → ℝ) (W : ℝ) :
    IsBoundedWeightFunction w W = (1 ≤ W ∧ ∀ z : α, 0 ≤ w z ∧ w z ≤ W) := rfl

@[simp]
lemma isBoundedWeightFunction_iff {α : Type*} {w : α → ℝ} {W : ℝ} :
    IsBoundedWeightFunction w W ↔ 1 ≤ W ∧ ∀ z : α, 0 ≤ w z ∧ w z ≤ W := Iff.rfl

end Assumptions

/-! ### 5. Population PDE Risks and Function Classes -/

section PopulationRisks

/-- Space-time domain $\Omega \times [0, T] \subseteq \mathbb{R}^d \times \mathbb{R}$. -/
abbrev spaceTimeDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) : Type :=
  ↥(Ω ×ˢ Set.Icc (0 : ℝ) T)

/-- Unweighted population PDE risk
$\mathcal{E}_{\mathrm{PDE}}(\theta) = \mathbb{E}_{z \sim \rho}[r_{\mathrm{PDE}}(z; \theta)^2]$. -/
def populationUnweightedRisk {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    (rPDE : α → Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ z, rPDE z θ ^ 2 ∂ρ

lemma populationUnweightedRisk_def {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    (rPDE : α → Θ → ℝ) (θ : Θ) :
    populationUnweightedRisk ρ rPDE θ = ∫ z, rPDE z θ ^ 2 ∂ρ := rfl

/-- Weighted population PDE risk
$\mathcal{E}_{\mathrm{PDE}}^w(\theta) =
\mathbb{E}_{z \sim \rho}[w(z) r_{\mathrm{PDE}}(z; \theta)^2]$. -/
def populationWeightedRisk {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    (w : α → ℝ) (rPDE : α → Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ z, w z * rPDE z θ ^ 2 ∂ρ

lemma populationWeightedRisk_def {α Θ : Type*} [MeasurableSpace α] (ρ : Measure α)
    (w : α → ℝ) (rPDE : α → Θ → ℝ) (θ : Θ) :
    populationWeightedRisk ρ w rPDE θ = ∫ z, w z * rPDE z θ ^ 2 ∂ρ := rfl

/-- Squared-residual function class
$\mathcal{F} = \{z \mapsto r_{\mathrm{PDE}}(z; \theta)^2 : \theta \in \Theta\}$. -/
def squaredResidualClass {α Θ : Type*} (rPDE : α → Θ → ℝ) (S : Set Θ) : Set (α → ℝ) :=
  (fun θ z ↦ rPDE z θ ^ 2) '' S

lemma squaredResidualClass_def {α Θ : Type*} (rPDE : α → Θ → ℝ) (S : Set Θ) :
    squaredResidualClass rPDE S = (fun θ z ↦ rPDE z θ ^ 2) '' S := rfl

@[simp]
lemma mem_squaredResidualClass_iff {α Θ : Type*} {rPDE : α → Θ → ℝ} {S : Set Θ}
    {f : α → ℝ} :
    f ∈ squaredResidualClass rPDE S ↔ ∃ θ ∈ S, (fun z ↦ rPDE z θ ^ 2) = f := Iff.rfl

/-- Weighted squared-residual function class
$w \mathcal{F} = \{z \mapsto w(z) r_{\mathrm{PDE}}(z; \theta)^2 : \theta \in \Theta\}$. -/
def weightedSquaredResidualClass {α Θ : Type*} (w : α → ℝ) (rPDE : α → Θ → ℝ)
    (S : Set Θ) : Set (α → ℝ) :=
  (fun f z ↦ w z * f z) '' squaredResidualClass rPDE S

lemma weightedSquaredResidualClass_def {α Θ : Type*} (w : α → ℝ) (rPDE : α → Θ → ℝ)
    (S : Set Θ) :
    weightedSquaredResidualClass w rPDE S =
      (fun f z ↦ w z * f z) '' squaredResidualClass rPDE S := rfl

@[simp]
lemma mem_weightedSquaredResidualClass_iff {α Θ : Type*} {w : α → ℝ} {rPDE : α → Θ → ℝ}
    {S : Set Θ} {g : α → ℝ} :
    g ∈ weightedSquaredResidualClass w rPDE S ↔
      ∃ θ ∈ S, (fun z ↦ w z * rPDE z θ ^ 2) = g := by
  simp [weightedSquaredResidualClass_def, squaredResidualClass_def]

end PopulationRisks

end Papers.arxiv_2605_19263
