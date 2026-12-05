module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon, "Relative
   Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems",
   arXiv:2607.16977, https://arxiv.org/abs/2607.16977. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_16977.VariationalBound

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Linearized Covariance Steering, Discrete Relative Entropy Integration, and CRTBP Benchmark

This module formalizes Sections V (`covariance_steering.tex`) and VI (`results.tex`) of Trevor N.
Wolf and Jay W. McMahon, *Relative Entropy-Bounded Ambiguous Chance Constraints for Robust Planning
in Nonlinear Systems* (`arXiv:2607.16977`), under standard Lean axioms.

## Main declarations

* `linearFeedback`, `closedLoopLinearDrift_eq`: state-deviation feedback and closed-loop drift.
* `fohStateMat`, `fohInputMinus`, `fohInputPlus`, `fohNoiseCov`, `fohInputMinus_add_fohInputPlus`,
  `isSymm_fohNoiseCov`, `posSemidef_fohNoiseCov`: FOH discretization matrices, ZOH sum identity,
  and noise covariance symmetry / positive semidefiniteness.
* `fohStateStep`, `map_fohStateStep_multivariateGaussian`, `bilateralCovStep_iff_expanded`:
  discrete FOH state transition, Gaussian pushforward law, and expanded covariance propagation.
* `recoveredGain`, `convexCovStepRHS`, `covSteeringBlock`, `covSteeringBlock_posSemidef_iff`,
  `convexCovStepRHS_slack_identity`, `convexCovStepRHS_iff_bilateral_of_tight`, `covSteeringCost`:
  convexified covariance steering, Schur-complement LMI, tightness equivalence, and cost.
* `eulerStep`, `eulerRollout`, `discreteHessianKLDRate`, `discreteKLDRollout`: discrete Euler KLD
  upper-bound rollout and monotonicity properties.
* `crtbpMassRatio`, `crtbpR1Sq`, `crtbpR2Sq`, `crtbpAccel`, `crtbpDrift`, `crtbpJacobiConstant`,
  `hasDerivAt_crtbpJacobiConstant_zero`: 6D CRTBP dynamics and Jacobi integral conservation.
* `empiricalMean`, `empiricalCov`, `paperGaussianKLDSurrogate`,
  `paperGaussianKLDSurrogate_sub_toReal_klDiv_eq`: Monte Carlo empirical moments and KLD mismatch.
* `counterexample_covariance_evolution_missing_transpose`,
  `counterexample_foh_convex_relaxation_gap`,
  `counterexample_paper_gaussian_kld_missing_dim_term`: source discrepancy counterexamples.
* `crtbpInitialMean`, `crtbpInitialCov`, `crtbpPerturbedDist`,
  `crtbpPerturbedDist_ne_multivariateGaussian`, `crtbp_joint_variational_risk_theorem`:
  Table I 6D Earth-Moon benchmark state and end-to-end variational risk theorem.

## Source correspondence

* Section V (`covariance_steering.tex`, Eqs. (24)–(36)): `linearFeedback`, `fohStateMat`,
  `fohInputMinus`, `fohInputPlus`, `fohNoiseCov`, `fohStateStep`,
  `map_fohStateStep_multivariateGaussian`, `recoveredGain`, `convexCovStepRHS`,
  `covSteeringBlock`, `covSteeringCost`.
* Section V-A (`covariance_steering.tex`, Eqs. (37)–(38)):
  `eulerStep`, `eulerRollout`, `discreteHessianKLDRate`, `discreteKLDRollout`.
* Section VI (`results.tex`, Table I, Eq. (41)): `crtbpMassRatio`,
  `crtbpR1Sq`, `crtbpR2Sq`, `crtbpAccel`, `crtbpDrift`, `crtbpJacobiConstant`,
  `keepOutAdmissibleSet`, `empiricalMean`, `empiricalCov`, `paperGaussianKLDSurrogate`,
  `crtbpInitialMean`, `crtbpInitialCov`, `crtbp_joint_variational_risk_theorem`.

## Formalization Notes

* Section V (`covariance_steering.tex`, line 33): the third
  RHS term omits the transpose on `A_k`, writing `B_k^- K_k P_k A_k` instead of
  `B_k^- K_k P_k A_k^\top` (`counterexample_covariance_evolution_missing_transpose`).
* Section V (`covariance_steering.tex`, lines 58–74, `\label{eqn:convex_covariance_evolution}`–
  `\label{eqn:psd_constraint}`): relaxing `Y_k = U_k P_k^{-1} U_k^\top` to
  `covSteeringBlock P_k U_k Y_k ⪰ 0` is conservative when `B_k^+ = 0`, but under FOH with
  `B_k^+ ≠ 0` the negative `-B_k^+ Y_{k+1} B_k^{+\top}` term allows `P_{k+1}` to strictly
  underestimate the true covariance of the recovered gains
  (`counterexample_foh_convex_relaxation_gap`).
* Section VI (`results.tex`, lines 84–90, Eq. (41)): the multivariate Gaussian KLD formula omits
  `-n`, overestimating `(klDiv π_mc π_ref).toReal` by `n / 2` nats
  (`counterexample_paper_gaussian_kld_missing_dim_term`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2607_16977

/-! ### Section V: Linear State-Deviation Feedback and FOH Discretization -/

section LinearFeedback

/-- Continuous-time linear state-deviation feedback control law `δu_t = K_t δx_t`. -/
def linearFeedback {m n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (δx : EuclideanSpace ℝ n) : EuclideanSpace ℝ m := K.toEuclideanLin δx

/-- Definitional equation for `linearFeedback`. -/
lemma linearFeedback_def {m n : Type*} [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) :
    linearFeedback K = fun δx ↦ K.toEuclideanLin δx := rfl

/-- Pointwise evaluation of `linearFeedback`. -/
@[simp, grind =] lemma linearFeedback_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (δx : EuclideanSpace ℝ n) :
    linearFeedback K δx = K.toEuclideanLin δx := rfl

/-- Closed-loop linearized drift identity `A δx + B (K δx) = (A + B K) δx`. -/
theorem closedLoopLinearDrift_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (δx : EuclideanSpace ℝ n) :
    A.toEuclideanLin δx + B.toEuclideanLin (linearFeedback K δx) =
      (A + B * K).toEuclideanLin δx := by
  rw [linearFeedback_apply, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]; rfl

/-- Closed-loop linearized stochastic drift identity with additive process noise `G w`. -/
theorem closedLoopLinearDrift_with_noise_eq {m n q : Type*} [Fintype m] [Fintype n] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq q] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (G : Matrix n q ℝ) (K : Matrix m n ℝ) (δx : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ q) :
    A.toEuclideanLin δx + B.toEuclideanLin (linearFeedback K δx) + G.toEuclideanLin w =
      (A + B * K).toEuclideanLin δx + G.toEuclideanLin w := by rw [closedLoopLinearDrift_eq]

end LinearFeedback

section FOHDiscretization

/-- Discrete-time state transition matrix `A_k = Φ(t₁, t₀)` over `[t₀, t₁]`. -/
def fohStateMat {n : Type*} (Φ : ℝ → ℝ → Matrix n n ℝ) (t₀ t₁ : ℝ) : Matrix n n ℝ := Φ t₁ t₀
/-- Definitional equation for `fohStateMat`. -/
@[simp, grind =] lemma fohStateMat_def {n : Type*} (Φ : ℝ → ℝ → Matrix n n ℝ) (t₀ t₁ : ℝ) :
    fohStateMat Φ t₀ t₁ = Φ t₁ t₀ := rfl

/-- First-order hold (FOH) left-node input matrix
`B_k^- = Φ(t₁, t₀) * ∫ τ in t₀..t₁, ((t₁ - τ) / (t₁ - t₀)) (Φ(τ, t₀)⁻¹ * B)`. -/
def fohInputMinus {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (t₀ t₁ : ℝ) : Matrix n m ℝ :=
  Φ t₁ t₀ * Matrix.of fun i j ↦ ∫ τ in t₀..t₁, ((t₁ - τ) / (t₁ - t₀)) * ((Φ τ t₀)⁻¹ * B) i j
/-- Definitional equation for `fohInputMinus`. -/
lemma fohInputMinus_def {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (t₀ t₁ : ℝ) :
    fohInputMinus Φ B t₀ t₁ = Φ t₁ t₀ * Matrix.of fun i j ↦
      ∫ τ in t₀..t₁, ((t₁ - τ) / (t₁ - t₀)) * ((Φ τ t₀)⁻¹ * B) i j := rfl

/-- First-order hold (FOH) right-node input matrix
`B_k^+ = Φ(t₁, t₀) * ∫ τ in t₀..t₁, ((τ - t₀) / (t₁ - t₀)) (Φ(τ, t₀)⁻¹ * B)`. -/
def fohInputPlus {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (t₀ t₁ : ℝ) : Matrix n m ℝ :=
  Φ t₁ t₀ * Matrix.of fun i j ↦ ∫ τ in t₀..t₁, ((τ - t₀) / (t₁ - t₀)) * ((Φ τ t₀)⁻¹ * B) i j
/-- Definitional equation for `fohInputPlus`. -/
lemma fohInputPlus_def {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (t₀ t₁ : ℝ) :
    fohInputPlus Φ B t₀ t₁ = Φ t₁ t₀ * Matrix.of fun i j ↦
      ∫ τ in t₀..t₁, ((τ - t₀) / (t₁ - t₀)) * ((Φ τ t₀)⁻¹ * B) i j := rfl

/-- Discrete-time process noise covariance `Q_k = ∫ τ in t₀..t₁, Φ(t₁, τ) (G Gᵀ) Φ(t₁, τ)ᵀ`. -/
def fohNoiseCov {n q : Type*} [Fintype n] [Fintype q]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (G : Matrix n q ℝ) (t₀ t₁ : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ τ in t₀..t₁, (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j
/-- Definitional equation for `fohNoiseCov`. -/
lemma fohNoiseCov_def {n q : Type*} [Fintype n] [Fintype q]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (G : Matrix n q ℝ) (t₀ t₁ : ℝ) :
    fohNoiseCov Φ G t₀ t₁ =
      Matrix.of fun i j ↦ ∫ τ in t₀..t₁, (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j := rfl
/-- Entrywise evaluation of `fohNoiseCov`. -/
@[simp, grind =] lemma fohNoiseCov_apply {n q : Type*} [Fintype n] [Fintype q]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (G : Matrix n q ℝ) (t₀ t₁ : ℝ) (i j : n) :
    fohNoiseCov Φ G t₀ t₁ i j = ∫ τ in t₀..t₁, (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j := rfl

private lemma intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t₀ t₁ : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume t₀ t₁) :
    IntervalIntegrable (fun τ ↦ ∑ i ∈ s, f i τ) volume t₀ t₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun τ ↦ ∑ i ∈ insert a s, f i τ) = fun τ ↦ f a τ + ∑ i ∈ s, f i τ := by
      ext τ; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- FOH input matrix partition-of-unity identity recovering the ZOH input matrix for `t₀ ≠ t₁`. -/
theorem fohInputMinus_add_fohInputPlus {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (hInt : ∀ i j, IntervalIntegrable (fun τ ↦ ((Φ τ t₀)⁻¹ * B) i j) volume t₀ t₁) :
    fohInputMinus Φ B t₀ t₁ + fohInputPlus Φ B t₀ t₁ =
      Φ t₁ t₀ * Matrix.of fun i j ↦ ∫ τ in t₀..t₁, ((Φ τ t₀)⁻¹ * B) i j := by
  have hden : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  have hc1 : ContinuousOn (fun τ ↦ (t₁ - τ) / (t₁ - t₀)) (Set.uIcc t₀ t₁) :=
    ((continuous_const.sub continuous_id).div_const _).continuousOn
  have hc2 : ContinuousOn (fun τ ↦ (τ - t₀) / (t₁ - t₀)) (Set.uIcc t₀ t₁) :=
    ((continuous_id.sub continuous_const).div_const _).continuousOn
  rw [fohInputMinus_def, fohInputPlus_def, ← Matrix.mul_add]
  congr 1; ext i j; simp only [Matrix.add_apply, Matrix.of_apply]
  rw [← intervalIntegral.integral_add ((hInt i j).continuousOn_mul hc1)
    ((hInt i j).continuousOn_mul hc2)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_; field_simp [hden]; ring

/-- Continuous-integrand version of `fohInputMinus_add_fohInputPlus`. -/
theorem fohInputMinus_add_fohInputPlus_of_continuousOn {m n : Type*} [Fintype n] [DecidableEq n]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (hCont : ∀ i j, ContinuousOn (fun τ ↦ ((Φ τ t₀)⁻¹ * B) i j) (Set.uIcc t₀ t₁)) :
    fohInputMinus Φ B t₀ t₁ + fohInputPlus Φ B t₀ t₁ =
      Φ t₁ t₀ * Matrix.of fun i j ↦ ∫ τ in t₀..t₁, ((Φ τ t₀)⁻¹ * B) i j :=
  fohInputMinus_add_fohInputPlus Φ B ht fun i j ↦ (hCont i j).intervalIntegrable

/-- Under `Φ(t₁, t₀) * Φ(τ, t₀)⁻¹ = Φ(t₁, τ)`, the FOH input sum equals the variation-of-constants
integral `∫ τ in t₀..t₁, Φ(t₁, τ) * B`. -/
theorem fohInputMinus_add_fohInputPlus_eq_variationOfConstants {m n : Type*} [Fintype n]
    [DecidableEq n] (Φ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (hInt : ∀ i j, IntervalIntegrable (fun τ ↦ ((Φ τ t₀)⁻¹ * B) i j) volume t₀ t₁)
    (hΦ : ∀ τ ∈ Set.uIcc t₀ t₁, Φ t₁ t₀ * (Φ τ t₀)⁻¹ = Φ t₁ τ) :
    fohInputMinus Φ B t₀ t₁ + fohInputPlus Φ B t₀ t₁ =
      Matrix.of fun i j ↦ ∫ τ in t₀..t₁, (Φ t₁ τ * B) i j := by
  rw [fohInputMinus_add_fohInputPlus Φ B ht hInt]; ext i j
  conv_lhs => rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
  rw [Matrix.of_apply]
  have hsum : ∑ k : n, Φ t₁ t₀ i k * (∫ τ in t₀..t₁, ((Φ τ t₀)⁻¹ * B) k j) =
      ∑ k : n, ∫ τ in t₀..t₁, Φ t₁ t₀ i k * ((Φ τ t₀)⁻¹ * B) k j :=
    Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_const_mul (Φ t₁ t₀ i k) _).symm
  rw [hsum, ← intervalIntegral.integral_finsetSum
    (fun k _ ↦ (hInt k j).const_mul (Φ t₁ t₀ i k))]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hmul : ∑ k : n, Φ t₁ t₀ i k * ((Φ τ t₀)⁻¹ * B) k j = (Φ t₁ t₀ * ((Φ τ t₀)⁻¹ * B)) i j := by
    rw [Matrix.mul_apply]
  rw [hmul, ← Matrix.mul_assoc, hΦ τ hτ]

/-- Symmetry of the FOH discrete process noise covariance matrix `fohNoiseCov`. -/
theorem isSymm_fohNoiseCov {n q : Type*} [Fintype n] [Fintype q]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (G : Matrix n q ℝ) (t₀ t₁ : ℝ) :
    (fohNoiseCov Φ G t₀ t₁).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, fohNoiseCov_apply, fohNoiseCov_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hsymm : (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun hsymm i) j

/-- Positive semidefiniteness of `fohNoiseCov` when `t₀ ≤ t₁`. -/
theorem posSemidef_fohNoiseCov {n q : Type*} [Fintype n] [Fintype q]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (G : Matrix n q ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hInt : ∀ i j,
      IntervalIntegrable (fun τ ↦ (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j) volume t₀ t₁) :
    (fohNoiseCov Φ G t₀ t₁).PosSemidef := by
  have hHerm : (fohNoiseCov Φ G t₀ t₁).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_fohNoiseCov Φ G t₀ t₁)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hquad : star x ⬝ᵥ (fohNoiseCov Φ G t₀ t₁ *ᵥ x) =
      ∫ τ in t₀..t₁, star x ⬝ᵥ ((Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) *ᵥ x) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, fohNoiseCov_apply, Finset.mul_sum]
    have hinner : ∀ i : n,
        (∑ j : n, x i * ((∫ τ in t₀..t₁, (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j) * x j)) =
          ∫ τ in t₀..t₁, ∑ j : n, x i * ((Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j * x j) := by
      intro i
      have hterm : ∑ j : n,
          x i * ((∫ τ in t₀..t₁, (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j) * x j) =
            ∑ j : n, ∫ τ in t₀..t₁, x i * ((Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j * x j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      rw [hterm]
      exact (intervalIntegral.integral_finsetSum fun j _ ↦
        ((hInt i j).mul_const (x j)).const_mul (x i)).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    refine (intervalIntegral.integral_finsetSum fun i _ ↦ ?_).symm
    exact intervalIntegrable_finsetSum _ fun j _ ↦ ((hInt i j).mul_const (x j)).const_mul (x i)
  rw [hquad]
  refine intervalIntegral.integral_nonneg ht fun τ _ ↦ ?_
  have hGG : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  have hM : (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hGG.mul_mul_conjTranspose_same (Φ t₁ τ)
  exact hM.dotProduct_mulVec_nonneg x

/-- Continuous-integrand positive semidefiniteness of `fohNoiseCov` for `t₀ ≤ t₁`. -/
theorem posSemidef_fohNoiseCov_of_continuousOn {n q : Type*} [Fintype n] [Fintype q]
    (Φ : ℝ → ℝ → Matrix n n ℝ) (G : Matrix n q ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hCont : ∀ i j,
      ContinuousOn (fun τ ↦ (Φ t₁ τ * (G * Gᵀ) * (Φ t₁ τ)ᵀ) i j) (Set.Icc t₀ t₁)) :
    (fohNoiseCov Φ G t₀ t₁).PosSemidef :=
  posSemidef_fohNoiseCov Φ G ht fun i j ↦ (Set.uIcc_of_le ht ▸ hCont i j).intervalIntegrable

end FOHDiscretization

/-! ### Section V: Discrete FOH State Transition, Covariance Propagation, and Convexification -/

section DiscreteCovarianceSteering

/-- Discrete-time FOH closed-loop state-deviation transition step
`δx_{k+1} = (I - B_k^+ K_{k+1})⁻¹ ((A_k + B_k^- K_k) δx_k + w_k)`. -/
def fohStateStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_k : Matrix n n ℝ) (B_minus B_plus : Matrix n m ℝ)
    (K_k K_next : Matrix m n ℝ) (δx_k w_k : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (1 - B_plus * K_next)⁻¹.toEuclideanLin ((A_k + B_minus * K_k).toEuclideanLin δx_k + w_k)

/-- Definitional equation for `fohStateStep`. -/
lemma fohStateStep_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_k : Matrix n n ℝ) (B_minus B_plus : Matrix n m ℝ) (K_k K_next : Matrix m n ℝ) :
    fohStateStep A_k B_minus B_plus K_k K_next = fun δx_k w_k ↦
      (1 - B_plus * K_next)⁻¹.toEuclideanLin ((A_k + B_minus * K_k).toEuclideanLin δx_k + w_k) :=
  rfl

/-- Pointwise evaluation of `fohStateStep`. -/
@[simp, grind =] lemma fohStateStep_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_k : Matrix n n ℝ) (B_minus B_plus : Matrix n m ℝ) (K_k K_next : Matrix m n ℝ)
    (δx_k w_k : EuclideanSpace ℝ n) :
    fohStateStep A_k B_minus B_plus K_k K_next δx_k w_k =
      (1 - B_plus * K_next)⁻¹.toEuclideanLin
        ((A_k + B_minus * K_k).toEuclideanLin δx_k + w_k) := rfl

/-- Implicit FOH state equation when `I - B_k^+ K_{k+1}` is invertible. -/
theorem mul_fohStateStep_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A_k : Matrix n n ℝ} {B_minus B_plus : Matrix n m ℝ} {K_k K_next : Matrix m n ℝ}
    (hUnit : IsUnit (1 - B_plus * K_next)) (δx_k w_k : EuclideanSpace ℝ n) :
    (1 - B_plus * K_next).toEuclideanLin
        (fohStateStep A_k B_minus B_plus K_k K_next δx_k w_k) =
      (A_k + B_minus * K_k).toEuclideanLin δx_k + w_k := by
  have hmul : (1 - B_plus * K_next) * (1 - B_plus * K_next)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  rw [fohStateStep_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul]; simp

private lemma map_fohStateStep_multivariateGaussian_aux {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A_k : Matrix n n ℝ} {B_minus B_plus : Matrix n m ℝ}
    {K_k K_next : Matrix m n ℝ} {P_k Q_k : Matrix n n ℝ}
    (hPk : P_k.PosSemidef) (hQk : Q_k.PosSemidef) :
    let C := 1 - B_plus * K_next
    let D := A_k + B_minus * K_k
    ((multivariateGaussian 0 P_k).prod (multivariateGaussian 0 Q_k)).map
        (fun p ↦ fohStateStep A_k B_minus B_plus K_k K_next p.1 p.2) =
      multivariateGaussian 0
        ((C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ + C⁻¹ * Q_k * (C⁻¹)ᵀ) := by
  intro C D
  have hfun : ((fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦ p.1 + p.2) ∘
      Prod.map ⇑(C⁻¹ * D).toEuclideanLin ⇑C⁻¹.toEuclideanLin) =
      fun p ↦ fohStateStep A_k B_minus B_plus K_k K_next p.1 p.2 := by
    ext1 p; dsimp only [Function.comp_apply, Prod.map]
    rw [fohStateStep_apply, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hconv : ((multivariateGaussian 0 P_k).prod (multivariateGaussian 0 Q_k)).map
      (fun p ↦ fohStateStep A_k B_minus B_plus K_k K_next p.1 p.2) =
      ((multivariateGaussian 0 P_k).map (C⁻¹ * D).toEuclideanLin) ∗
        ((multivariateGaussian 0 Q_k).map C⁻¹.toEuclideanLin) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), hfun]
  have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ n) P_k).map (C⁻¹ * D).toEuclideanLin =
      multivariateGaussian 0 ((C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ) := by
    convert TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ n) hPk (C⁻¹ * D) 0 using 1
    · congr 1; ext1 x; simp
    · simp
  have h2 : (multivariateGaussian (0 : EuclideanSpace ℝ n) Q_k).map C⁻¹.toEuclideanLin =
      multivariateGaussian 0 (C⁻¹ * Q_k * (C⁻¹)ᵀ) := by
    convert TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ n) hQk C⁻¹ 0 using 1
    · congr 1; ext1 x; simp
    · simp
  have hpsd1 : ((C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPk.mul_mul_conjTranspose_same (C⁻¹ * D)
  have hpsd2 : (C⁻¹ * Q_k * (C⁻¹)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQk.mul_mul_conjTranspose_same C⁻¹
  have hconv_gauss :
      multivariateGaussian (0 : EuclideanSpace ℝ n) ((C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ) ∗
        multivariateGaussian 0 (C⁻¹ * Q_k * (C⁻¹)ᵀ) =
      multivariateGaussian 0 ((C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ + C⁻¹ * Q_k * (C⁻¹)ᵀ) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_conv, charFun_multivariateGaussian hpsd1, charFun_multivariateGaussian hpsd2,
      charFun_multivariateGaussian (hpsd1.add hpsd2), ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
    ring
  rw [hconv, h1, h2, hconv_gauss]

/-- **Gaussian law pushforward for FOH covariance propagation**: pushing independent Gaussian
`δx_k ~ N(0, P_k)` and `w_k ~ N(0, Q_k)` through `fohStateStep` yields `N(0, P_{k+1})` whenever
`I - B_k^+ K_{k+1}` is invertible and the bilateral covariance equation holds. -/
theorem map_fohStateStep_multivariateGaussian {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A_k : Matrix n n ℝ} {B_minus B_plus : Matrix n m ℝ}
    {K_k K_next : Matrix m n ℝ} {P_k Q_k P_next : Matrix n n ℝ}
    (hPk : P_k.PosSemidef) (hQk : Q_k.PosSemidef) (hUnit : IsUnit (1 - B_plus * K_next))
    (hEq : (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
      (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k) :
    ((multivariateGaussian 0 P_k).prod (multivariateGaussian 0 Q_k)).map
        (fun p ↦ fohStateStep A_k B_minus B_plus K_k K_next p.1 p.2) =
      multivariateGaussian 0 P_next := by
  set C := 1 - B_plus * K_next
  set D := A_k + B_minus * K_k
  have hC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hUnit
  have hCT : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have hCL : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
  have hCR : Cᵀ * (Cᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Cᵀ hCT
  have hinvT : (C⁻¹)ᵀ = (Cᵀ)⁻¹ := Matrix.transpose_nonsing_inv C
  have hPnext : P_next = (C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ + C⁻¹ * Q_k * (C⁻¹)ᵀ := by
    calc P_next = (C⁻¹ * C) * P_next * (Cᵀ * (Cᵀ)⁻¹) := by
          rw [hCL, hCR, Matrix.one_mul, Matrix.mul_one]
      _ = C⁻¹ * (C * P_next * Cᵀ) * (Cᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (D * P_k * Dᵀ + Q_k) * (Cᵀ)⁻¹ := by rw [hEq]
      _ = (C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ + C⁻¹ * Q_k * (C⁻¹)ᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, hinvT]
          simp only [Matrix.mul_assoc]
  rw [map_fohStateStep_multivariateGaussian_aux hPk hQk, hPnext]

/-- Equivalence between Gaussian law pushforward `N(0, P_{k+1})` and the bilateral FOH covariance
propagation equation when `P_k, Q_k, P_{k+1}` are positive semidefinite and `I - B_k^+ K_{k+1}`
is invertible. -/
theorem map_fohStateStep_multivariateGaussian_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A_k : Matrix n n ℝ} {B_minus B_plus : Matrix n m ℝ}
    {K_k K_next : Matrix m n ℝ} {P_k Q_k P_next : Matrix n n ℝ}
    (hPk : P_k.PosSemidef) (hQk : Q_k.PosSemidef) (hPnext : P_next.PosSemidef)
    (hUnit : IsUnit (1 - B_plus * K_next)) :
    ((multivariateGaussian 0 P_k).prod (multivariateGaussian 0 Q_k)).map
          (fun p ↦ fohStateStep A_k B_minus B_plus K_k K_next p.1 p.2) =
        multivariateGaussian 0 P_next ↔
      (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
        (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k := by
  constructor
  · intro hmap
    rw [map_fohStateStep_multivariateGaussian_aux hPk hQk] at hmap
    have hcov := congrArg TauCeti.covMatrix hmap
    set C := 1 - B_plus * K_next; set D := A_k + B_minus * K_k
    have hpsd1 : ((C⁻¹ * D) * P_k * (C⁻¹ * D)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hPk.mul_mul_conjTranspose_same (C⁻¹ * D)
    have hpsd2 : (C⁻¹ * Q_k * (C⁻¹)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hQk.mul_mul_conjTranspose_same C⁻¹
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hpsd1.add hpsd2),
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hPnext] at hcov
    have hC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hUnit
    have hCT : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
    have hCR : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
    have hCTL : (Cᵀ)⁻¹ * Cᵀ = 1 := Matrix.nonsing_inv_mul Cᵀ hCT
    have hinvT : (C⁻¹)ᵀ = (Cᵀ)⁻¹ := Matrix.transpose_nonsing_inv C
    have hconj := congrArg (fun M ↦ C * M * Cᵀ) hcov.symm
    rw [Matrix.mul_add, Matrix.add_mul] at hconj
    have ht1 : C * (C⁻¹ * D * P_k * (C⁻¹ * D)ᵀ) * Cᵀ = D * P_k * Dᵀ := by
      rw [Matrix.transpose_mul, hinvT]
      calc C * (C⁻¹ * D * P_k * (Dᵀ * (Cᵀ)⁻¹)) * Cᵀ
          = (C * C⁻¹) * D * P_k * Dᵀ * ((Cᵀ)⁻¹ * Cᵀ) := by simp only [Matrix.mul_assoc]
        _ = D * P_k * Dᵀ := by rw [hCR, hCTL, Matrix.one_mul, Matrix.mul_one]
    have ht2 : C * (C⁻¹ * Q_k * (C⁻¹)ᵀ) * Cᵀ = Q_k := by
      rw [hinvT]
      calc C * (C⁻¹ * Q_k * (Cᵀ)⁻¹) * Cᵀ
          = (C * C⁻¹) * Q_k * ((Cᵀ)⁻¹ * Cᵀ) := by simp only [Matrix.mul_assoc]
        _ = Q_k := by rw [hCR, hCTL, Matrix.one_mul, Matrix.mul_one]
    rw [ht1, ht2] at hconj; exact hconj
  · exact map_fohStateStep_multivariateGaussian hPk hQk hUnit

/-- Exact equivalence between the bilateral FOH covariance identity and its expanded form. -/
theorem bilateralCovStep_iff_expanded {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_k : Matrix n n ℝ) (B_minus B_plus : Matrix n m ℝ) (K_k K_next : Matrix m n ℝ)
    (P_k Q_k P_next : Matrix n n ℝ) :
    (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
        (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k ↔
      P_next - P_next * K_nextᵀ * B_plusᵀ - B_plus * K_next * P_next +
          B_plus * K_next * P_next * K_nextᵀ * B_plusᵀ =
        A_k * P_k * A_kᵀ + A_k * P_k * K_kᵀ * B_minusᵀ + B_minus * K_k * P_k * A_kᵀ +
          B_minus * K_k * P_k * K_kᵀ * B_minusᵀ + Q_k := by
  have hlhs : (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
      P_next - P_next * K_nextᵀ * B_plusᵀ - B_plus * K_next * P_next +
        B_plus * K_next * P_next * K_nextᵀ * B_plusᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  have hrhs : (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k =
      A_k * P_k * A_kᵀ + A_k * P_k * K_kᵀ * B_minusᵀ + B_minus * K_k * P_k * A_kᵀ +
        B_minus * K_k * P_k * K_kᵀ * B_minusᵀ + Q_k := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.mul_assoc]; abel
  rw [hlhs, hrhs]

/-- Printed right-hand side of the covariance evolution display omitting the transpose on `A_k`
in the third term `B_k^- K_k P_k A_k`. -/
def paperCovStepRHS_typo {m n : Type*} [Fintype m] [Fintype n] (A_k : Matrix n n ℝ)
    (B_minus : Matrix n m ℝ) (Q_k P_k : Matrix n n ℝ) (K_k : Matrix m n ℝ) : Matrix n n ℝ :=
  A_k * P_k * A_kᵀ + A_k * P_k * K_kᵀ * B_minusᵀ + B_minus * K_k * P_k * A_k +
    B_minus * K_k * P_k * K_kᵀ * B_minusᵀ + Q_k

/-- Definitional equation for `paperCovStepRHS_typo`. -/
lemma paperCovStepRHS_typo_def {m n : Type*} [Fintype m] [Fintype n] (A_k : Matrix n n ℝ)
    (B_minus : Matrix n m ℝ) (Q_k P_k : Matrix n n ℝ) (K_k : Matrix m n ℝ) :
    paperCovStepRHS_typo A_k B_minus Q_k P_k K_k =
      A_k * P_k * A_kᵀ + A_k * P_k * K_kᵀ * B_minusᵀ + B_minus * K_k * P_k * A_k +
        B_minus * K_k * P_k * K_kᵀ * B_minusᵀ + Q_k := rfl

/-- Counterexample showing that omitting the transpose on `A_k` in `B_k^- K_k P_k A_k` violates
symmetry and disagrees with the true propagated covariance. -/
theorem counterexample_covariance_evolution_missing_transpose :
    let A_k : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_typo := paperCovStepRHS_typo A_k I₂ I₂ I₂ I₂
    let R_true := (A_k + I₂ * I₂) * I₂ * (A_k + I₂ * I₂)ᵀ + I₂
    I₂.PosDef ∧ ¬ R_typo.IsSymm ∧ R_typo ≠ R_true := by
  intro A_k I₂ R_typo R_true
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · intro hsymm
    have h01 := congrFun (congrFun hsymm 0) 1
    simp only [Matrix.transpose_apply, R_typo, paperCovStepRHS_typo_def, A_k, I₂,
      Matrix.mul_one, Matrix.one_mul, Matrix.transpose_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [R_typo, R_true, paperCovStepRHS_typo_def, A_k, I₂, Matrix.mul_one, Matrix.one_mul,
      Matrix.transpose_one, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h01
    norm_num at h01

/-- Post-processing feedback gain recovery `K_k = U_k P_k⁻¹`. -/
def recoveredGain {m n : Type*} [Fintype n] [DecidableEq n]
    (U_k : Matrix m n ℝ) (P_k : Matrix n n ℝ) : Matrix m n ℝ := U_k * P_k⁻¹

/-- Definitional equation for `recoveredGain`. -/
lemma recoveredGain_def {m n : Type*} [Fintype n] [DecidableEq n]
    (U_k : Matrix m n ℝ) (P_k : Matrix n n ℝ) : recoveredGain U_k P_k = U_k * P_k⁻¹ := rfl

/-- Gain recovery inverts `U_k = K_k P_k` whenever `P_k` is positive definite. -/
theorem recoveredGain_mul_self {m n : Type*} [Fintype n] [DecidableEq n]
    {P_k : Matrix n n ℝ} (hP : P_k.PosDef) (K_k : Matrix m n ℝ) :
    recoveredGain (K_k * P_k) P_k = K_k := by
  rw [recoveredGain_def, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P_k ((Matrix.isUnit_iff_isUnit_det P_k).mp hP.isUnit), Matrix.mul_one]

/-- Right-multiplication by positive-definite `P_k` recovers `U_k` from `recoveredGain U_k P_k`. -/
theorem recoveredGain_mul_cov {m n : Type*} [Fintype n] [DecidableEq n]
    {P_k : Matrix n n ℝ} (hP : P_k.PosDef) (U_k : Matrix m n ℝ) :
    recoveredGain U_k P_k * P_k = U_k := by
  rw [recoveredGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P_k ((Matrix.isUnit_iff_isUnit_det P_k).mp hP.isUnit), Matrix.mul_one]

/-- Left-multiplication of `(recoveredGain U_k P_k)ᵀ` by positive-definite `P_k` gives `U_kᵀ`. -/
theorem cov_mul_recoveredGain_transpose {m n : Type*} [Fintype n] [DecidableEq n]
    {P_k : Matrix n n ℝ} (hP : P_k.PosDef) (U_k : Matrix m n ℝ) :
    P_k * (recoveredGain U_k P_k)ᵀ = U_kᵀ := by
  have hinvT : (P_k⁻¹)ᵀ = P_k⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq
  rw [recoveredGain_def, Matrix.transpose_mul, hinvT, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P_k ((Matrix.isUnit_iff_isUnit_det P_k).mp hP.isUnit), Matrix.one_mul]

/-- Right-hand side of the convexified covariance evolution equation in `(P, U, Y)`. -/
def convexCovStepRHS {m n : Type*} [Fintype m] [Fintype n] (A_k : Matrix n n ℝ)
    (B_minus B_plus : Matrix n m ℝ) (Q_k P_k : Matrix n n ℝ) (U_k : Matrix m n ℝ)
    (Y_k : Matrix m m ℝ) (U_next : Matrix m n ℝ) (Y_next : Matrix m m ℝ) : Matrix n n ℝ :=
  A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
    B_minus * Y_k * B_minusᵀ + U_nextᵀ * B_plusᵀ + B_plus * U_next -
    B_plus * Y_next * B_plusᵀ + Q_k

/-- Definitional equation for `convexCovStepRHS`. -/
lemma convexCovStepRHS_def {m n : Type*} [Fintype m] [Fintype n] (A_k : Matrix n n ℝ)
    (B_minus B_plus : Matrix n m ℝ) (Q_k P_k : Matrix n n ℝ) (U_k : Matrix m n ℝ)
    (Y_k : Matrix m m ℝ) (U_next : Matrix m n ℝ) (Y_next : Matrix m m ℝ) :
    convexCovStepRHS A_k B_minus B_plus Q_k P_k U_k Y_k U_next Y_next =
      A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
        B_minus * Y_k * B_minusᵀ + U_nextᵀ * B_plusᵀ + B_plus * U_next -
        B_plus * Y_next * B_plusᵀ + Q_k := rfl

/-- Symmetric `(n ⊕ m) × (n ⊕ m)` LMI block matrix `[[P_k, U_kᵀ], [U_k, Y_k]]`. -/
def covSteeringBlock {m n : Type*} (P_k : Matrix n n ℝ) (U_k : Matrix m n ℝ)
    (Y_k : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks P_k U_kᵀ U_k Y_k

/-- Definitional equation for `covSteeringBlock`. -/
lemma covSteeringBlock_def {m n : Type*} (P_k : Matrix n n ℝ) (U_k : Matrix m n ℝ)
    (Y_k : Matrix m m ℝ) : covSteeringBlock P_k U_k Y_k = Matrix.fromBlocks P_k U_kᵀ U_k Y_k := rfl

/-- Schur complement characterization: when `P_k` is positive definite,
`[[P_k, U_kᵀ], [U_k, Y_k]] ⪰ 0` if and only if `Y_k - U_k P_k⁻¹ U_kᵀ ⪰ 0`. -/
theorem covSteeringBlock_posSemidef_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {P_k : Matrix n n ℝ} (hP : P_k.PosDef) (U_k : Matrix m n ℝ) (Y_k : Matrix m m ℝ) :
    (covSteeringBlock P_k U_k Y_k).PosSemidef ↔ (Y_k - U_k * P_k⁻¹ * U_kᵀ).PosSemidef := by
  let : Invertible P_k := hP.isUnit.invertible
  have hU : (U_kᵀ)ᴴ = U_k := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [covSteeringBlock_def]
  have hschur := Matrix.PosDef.fromBlocks₁₁ U_kᵀ Y_k hP
  simpa only [hU] using hschur

/-- General algebraic slack identity linking `convexCovStepRHS` and the exact bilateral covariance
step for the recovered gains `K_k = U_k P_k⁻¹`, `K_{k+1} = U_{k+1} P_{k+1}⁻¹`. -/
theorem convexCovStepRHS_slack_identity {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_k : Matrix n n ℝ) (B_minus B_plus : Matrix n m ℝ) (Q_k : Matrix n n ℝ)
    {P_k P_next : Matrix n n ℝ} (hPk : P_k.PosDef) (hPnext : P_next.PosDef)
    (U_k : Matrix m n ℝ) (Y_k : Matrix m m ℝ) (U_next : Matrix m n ℝ) (Y_next : Matrix m m ℝ) :
    let K_k := recoveredGain U_k P_k
    let K_next := recoveredGain U_next P_next
    P_next - convexCovStepRHS A_k B_minus B_plus Q_k P_k U_k Y_k U_next Y_next =
      ((1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ -
        ((A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k)) -
        B_minus * (Y_k - U_k * P_k⁻¹ * U_kᵀ) * B_minusᵀ +
        B_plus * (Y_next - U_next * P_next⁻¹ * U_nextᵀ) * B_plusᵀ := by
  intro K_k K_next
  have hPk_invT : (P_k⁻¹)ᵀ = P_k⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hPk.inv.isHermitian.eq
  have hPn_invT : (P_next⁻¹)ᵀ = P_next⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hPnext.inv.isHermitian.eq
  have hKPk : K_k * P_k = U_k := recoveredGain_mul_cov hPk U_k
  have hPkKT : P_k * K_kᵀ = U_kᵀ := cov_mul_recoveredGain_transpose hPk U_k
  have hUKT : U_k * K_kᵀ = U_k * P_k⁻¹ * U_kᵀ := by
    dsimp only [K_k]; rw [recoveredGain_def, Matrix.transpose_mul, hPk_invT, Matrix.mul_assoc]
  have hKPnext : K_next * P_next = U_next := recoveredGain_mul_cov hPnext U_next
  have hPnextKT : P_next * K_nextᵀ = U_nextᵀ := cov_mul_recoveredGain_transpose hPnext U_next
  have hUKT_next : U_next * K_nextᵀ = U_next * P_next⁻¹ * U_nextᵀ := by
    dsimp only [K_next]; rw [recoveredGain_def, Matrix.transpose_mul, hPn_invT, Matrix.mul_assoc]
  have hlhs_exp : (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
      P_next - U_nextᵀ * B_plusᵀ - B_plus * U_next +
        B_plus * (U_next * P_next⁻¹ * U_nextᵀ) * B_plusᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc B_plus K_next P_next, hKPnext,
      ← Matrix.mul_assoc P_next K_nextᵀ B_plusᵀ, hPnextKT,
      ← Matrix.mul_assoc (B_plus * U_next) K_nextᵀ B_plusᵀ,
      Matrix.mul_assoc B_plus U_next K_nextᵀ, hUKT_next]
    abel
  have hrhs_exp : (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k =
      A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
        B_minus * (U_k * P_k⁻¹ * U_kᵀ) * B_minusᵀ + Q_k := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul]
    rw [Matrix.mul_assoc B_minus K_k P_k, hKPk, Matrix.mul_assoc A_k P_k (K_kᵀ * B_minusᵀ),
      ← Matrix.mul_assoc P_k K_kᵀ B_minusᵀ, hPkKT, ← Matrix.mul_assoc A_k U_kᵀ B_minusᵀ,
      ← Matrix.mul_assoc (B_minus * U_k) K_kᵀ B_minusᵀ,
      Matrix.mul_assoc B_minus U_k K_kᵀ, hUKT]
    abel
  rw [convexCovStepRHS_def, hlhs_exp, hrhs_exp]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- Exact substitution equivalence when `Y_k = U_k P_k⁻¹ U_kᵀ` and
`Y_{k+1} = U_{k+1} P_{k+1}⁻¹ U_{k+1}ᵀ`. -/
theorem convexCovStepRHS_iff_bilateral_of_tight {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A_k : Matrix n n ℝ) (B_minus B_plus : Matrix n m ℝ) (Q_k : Matrix n n ℝ)
    {P_k P_next : Matrix n n ℝ} (hPk : P_k.PosDef) (hPnext : P_next.PosDef)
    (U_k : Matrix m n ℝ) {Y_k : Matrix m m ℝ} (U_next : Matrix m n ℝ) {Y_next : Matrix m m ℝ}
    (hYk : Y_k = U_k * P_k⁻¹ * U_kᵀ) (hYnext : Y_next = U_next * P_next⁻¹ * U_nextᵀ) :
    let K_k := recoveredGain U_k P_k
    let K_next := recoveredGain U_next P_next
    ((covSteeringBlock P_k U_k Y_k).PosSemidef ∧
        P_next = convexCovStepRHS A_k B_minus B_plus Q_k P_k U_k Y_k U_next Y_next) ↔
      (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
        (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k := by
  subst hYk; subst hYnext; intro K_k K_next
  have hLMI : (covSteeringBlock P_k U_k (U_k * P_k⁻¹ * U_kᵀ)).PosSemidef := by
    rw [covSteeringBlock_posSemidef_iff hPk, sub_self]; exact Matrix.PosSemidef.zero
  have hslack := convexCovStepRHS_slack_identity A_k B_minus B_plus Q_k hPk hPnext
    U_k (U_k * P_k⁻¹ * U_kᵀ) U_next (U_next * P_next⁻¹ * U_nextᵀ)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero] at hslack
  exact ⟨fun ⟨_, hEq⟩ ↦ sub_eq_zero.mp ((sub_eq_zero.mpr hEq ▸ hslack).symm),
    fun hEq ↦ ⟨hLMI, sub_eq_zero.mp (hslack.trans (sub_eq_zero.mpr hEq))⟩⟩

/-- Under zero-order hold (`B_plus = 0`), the block LMI relaxation provides a valid Loewner upper
bound on the true propagated covariance. -/
theorem zoh_convexCovStepRHS_posSemidef_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A_k : Matrix n n ℝ) (B_minus : Matrix n m ℝ) (Q_k : Matrix n n ℝ)
    {P_k P_next : Matrix n n ℝ} (hPk : P_k.PosDef) (hPnext : P_next.PosDef)
    (U_k : Matrix m n ℝ) (Y_k : Matrix m m ℝ) (U_next : Matrix m n ℝ) (Y_next : Matrix m m ℝ)
    (hLMI : (covSteeringBlock P_k U_k Y_k).PosSemidef)
    (hStep : P_next = convexCovStepRHS A_k B_minus 0 Q_k P_k U_k Y_k U_next Y_next) :
    let K_k := recoveredGain U_k P_k
    (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k ≤ P_next := by
  intro K_k
  have hslack := convexCovStepRHS_slack_identity A_k B_minus 0 Q_k hPk hPnext U_k Y_k U_next Y_next
  rw [← hStep, sub_self] at hslack
  simp only [Matrix.zero_mul, sub_zero, add_zero, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one] at hslack
  have hdiff : P_next - ((A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + Q_k) =
      B_minus * (Y_k - U_k * P_k⁻¹ * U_kᵀ) * B_minusᵀ := sub_eq_zero.mp hslack.symm
  rw [Matrix.le_iff, hdiff]
  have hS : (Y_k - U_k * P_k⁻¹ * U_kᵀ).PosSemidef :=
    (covSteeringBlock_posSemidef_iff hPk U_k Y_k).mp hLMI
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same B_minus

/-- Counterexample showing that under FOH with `B_plus ≠ 0`, relaxing `Y_k = U_k P_k⁻¹ U_kᵀ` to
`covSteeringBlock P_k U_k Y_k ⪰ 0` allows `P_{k+1}` to strictly underestimate the true covariance
of the recovered feedback gains. -/
theorem counterexample_foh_convex_relaxation_gap :
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B_plus : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K₀ := recoveredGain U₀ P₀
    let K₁ := recoveredGain U₁ P₁
    P₀.PosDef ∧ P₁.PosDef ∧
      (covSteeringBlock P₀ U₀ Y₀).PosSemidef ∧ (covSteeringBlock P₁ U₁ Y₁).PosSemidef ∧
      P₁ = convexCovStepRHS 1 0 B_plus 1 P₀ U₀ Y₀ U₁ Y₁ ∧ IsUnit (1 - B_plus * K₁) ∧
      (1 - B_plus * K₁) * P₁ * (1 - B_plus * K₁)ᵀ ≠ (1 + 0 * K₀) * P₀ * (1 + 0 * K₀)ᵀ + 1 := by
  intro P₀ P₁ B_plus U₀ U₁ Y₀ Y₁ K₀ K₁
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [covSteeringBlock_posSemidef_iff Matrix.PosDef.one]
    simp only [U₀, Y₀, Matrix.zero_mul, sub_self]; exact Matrix.PosSemidef.zero
  · rw [covSteeringBlock_posSemidef_iff Matrix.PosDef.one]
    simp only [U₁, Y₁, Matrix.zero_mul, sub_zero]; exact Matrix.PosSemidef.one
  · simp [convexCovStepRHS_def, P₀, P₁, B_plus, U₀, U₁, Y₀, Y₁]
  · simp only [K₁, recoveredGain_def, U₁, P₁, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    exact isUnit_one
  · simp only [K₀, K₁, recoveredGain_def, U₀, U₁, P₀, P₁, B_plus,
      Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, Matrix.transpose_one, Matrix.mul_one]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte] at h00; norm_num at h00

/-- Trapezoidal control energy objective `J = ∑ k, (Δt_k / 2) (tr(Y_k) + tr(Y_{k+1}))`. -/
def covSteeringCost {m : Type*} [Fintype m] (N : ℕ) (dt : Fin N → ℝ)
    (Y : Fin (N + 1) → Matrix m m ℝ) : ℝ :=
  ∑ k : Fin N, (dt k / 2) * ((Y k.castSucc).trace + (Y k.succ).trace)

/-- Definitional equation for `covSteeringCost`. -/
lemma covSteeringCost_def {m : Type*} [Fintype m] (N : ℕ) (dt : Fin N → ℝ)
    (Y : Fin (N + 1) → Matrix m m ℝ) :
    covSteeringCost N dt Y =
      ∑ k : Fin N, (dt k / 2) * ((Y k.castSucc).trace + (Y k.succ).trace) := rfl

/-- Nonnegativity of `covSteeringCost` for nonnegative steps and positive-semidefinite `Y_k`. -/
theorem covSteeringCost_nonneg {m : Type*} [Fintype m] {N : ℕ} {dt : Fin N → ℝ}
    {Y : Fin (N + 1) → Matrix m m ℝ} (hdt : ∀ k, 0 ≤ dt k) (hY : ∀ j, (Y j).PosSemidef) :
    0 ≤ covSteeringCost N dt Y := by
  rw [covSteeringCost_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hdt k) zero_le_two)
    (add_nonneg (hY k.castSucc).trace_nonneg (hY k.succ).trace_nonneg)

/-- Loewner monotonicity of `covSteeringCost` when all time steps are nonnegative. -/
theorem covSteeringCost_le_of_le {m : Type*} [Fintype m] {N : ℕ} {dt : Fin N → ℝ}
    {Y₁ Y₂ : Fin (N + 1) → Matrix m m ℝ} (hdt : ∀ k, 0 ≤ dt k) (hY : ∀ j, Y₁ j ≤ Y₂ j) :
    covSteeringCost N dt Y₁ ≤ covSteeringCost N dt Y₂ := by
  rw [covSteeringCost_def, covSteeringCost_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (div_nonneg (hdt k) zero_le_two)
  have htr : ∀ j, (Y₁ j).trace ≤ (Y₂ j).trace := fun j ↦ by
    have hnn := (Matrix.le_iff.mp (hY j)).trace_nonneg; rw [Matrix.trace_sub] at hnn; linarith
  exact add_le_add (htr k.castSucc) (htr k.succ)

end DiscreteCovarianceSteering

/-! ### Section V-A: Discrete Euler Integration of Relative Entropy Bound -/

section DiscreteEntropyIntegration

/-- Single explicit Euler integration step `R̄_{k+1} = R̄_k + Δt_k * R̄̇_k`. -/
def eulerStep (R_bar dt R_dot : ℝ) : ℝ := R_bar + dt * R_dot
/-- Definitional equation for `eulerStep`. -/
@[simp, grind =] lemma eulerStep_def (R_bar dt R_dot : ℝ) :
    eulerStep R_bar dt R_dot = R_bar + dt * R_dot := rfl

/-- Multi-step explicit Euler rollout starting at `R₀` with step sequence `dt` and rates `R_dot`.
-/
def eulerRollout (R₀ : ℝ) (dt R_dot : ℕ → ℝ) : ℕ → ℝ
  | 0 => R₀
  | k + 1 => eulerStep (eulerRollout R₀ dt R_dot k) (dt k) (R_dot k)
/-- Base step of `eulerRollout`. -/
@[simp, grind =] lemma eulerRollout_zero (R₀ : ℝ) (dt R_dot : ℕ → ℝ) :
    eulerRollout R₀ dt R_dot 0 = R₀ := rfl
/-- Inductive step of `eulerRollout`. -/
@[simp, grind =] lemma eulerRollout_succ (R₀ : ℝ) (dt R_dot : ℕ → ℝ) (k : ℕ) :
    eulerRollout R₀ dt R_dot (k + 1) = eulerStep (eulerRollout R₀ dt R_dot k) (dt k) (R_dot k) :=
  rfl

/-- Nonnegativity of `eulerRollout` for nonnegative initial bound, steps, and rates. -/
theorem eulerRollout_nonneg {R₀ : ℝ} {dt R_dot : ℕ → ℝ} (hR₀ : 0 ≤ R₀)
    (hdt : ∀ k, 0 ≤ dt k) (hdot : ∀ k, 0 ≤ R_dot k) (k : ℕ) :
    0 ≤ eulerRollout R₀ dt R_dot k := by
  induction k with
  | zero => simpa using hR₀
  | succ k ih =>
    rw [eulerRollout_succ, eulerStep_def]; exact add_nonneg ih (mul_nonneg (hdt k) (hdot k))

/-- Monotonicity of `eulerRollout` for nonnegative time steps and rates. -/
theorem monotone_eulerRollout (R₀ : ℝ) {dt R_dot : ℕ → ℝ} (hdt : ∀ k, 0 ≤ dt k)
    (hdot : ∀ k, 0 ≤ R_dot k) : Monotone (eulerRollout R₀ dt R_dot) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [eulerRollout_succ, eulerStep_def]; exact le_add_of_nonneg_right (mul_nonneg (hdt k) (hdot k))

/-- Exact telescoping sum representation of `eulerRollout`. -/
theorem eulerRollout_eq_add_sum (R₀ : ℝ) (dt R_dot : ℕ → ℝ) (N : ℕ) :
    eulerRollout R₀ dt R_dot N = R₀ + ∑ k ∈ Finset.range N, dt k * R_dot k := by
  induction N with
  | zero => simp
  | succ N ih => rw [eulerRollout_succ, eulerStep_def, ih, Finset.sum_range_succ]; ring

/-- Discrete-time Hessian-covariance trace factor `∑ i, (tr(H^i P)^2 + 2 tr((H^i P)^2))`. -/
def discreteHessianTraceSum {ι : Type*} [Fintype ι]
    (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ((H i * P).trace ^ 2 + 2 * (H i * P * (H i * P)).trace)
/-- Definitional equation for `discreteHessianTraceSum`. -/
lemma discreteHessianTraceSum_def {ι : Type*} [Fintype ι]
    (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    discreteHessianTraceSum H P =
      ∑ i : ι, ((H i * P).trace ^ 2 + 2 * (H i * P * (H i * P)).trace) := rfl

private lemma trace_sq_symm_mul_posSemidef_nonneg {ι : Type*} [Fintype ι]
    {S P : Matrix ι ι ℝ} (hS : S.IsSymm) (hP : P.PosSemidef) :
    0 ≤ (S * P * (S * P)).trace := by
  classical
  set R : Matrix ι ι ℝ := CFC.sqrt P
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  set M : Matrix ι ι ℝ := R * S * R
  have hM_symm : M.IsSymm := by
    change (R * S * R)ᵀ = R * S * R
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_symm.eq, hS.eq, Matrix.mul_assoc]
  have htr : (S * P * (S * P)).trace = (M * M).trace := by
    rw [← hRR]
    calc (S * (R * R) * (S * (R * R))).trace
        = ((S * R * R * S * R) * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (S * R * R * S * R)).trace := Matrix.trace_mul_comm _ R
      _ = (M * M).trace := by simp only [M, Matrix.mul_assoc]
  rw [htr]
  have hM_sq : (M * M).trace = ∑ a : ι, ∑ b : ι, M a b ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hba : M b a = M a b := congrFun (congrFun hM_symm.eq a) b; rw [hba]
  rw [hM_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `discreteHessianTraceSum` for symmetric Hessians and PSD `P`. -/
theorem discreteHessianTraceSum_nonneg {ι : Type*} [Fintype ι]
    {H : ι → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hH : ∀ i, (H i).IsSymm) (hP : P.PosSemidef) :
    0 ≤ discreteHessianTraceSum H P := by
  rw [discreteHessianTraceSum_def]
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _)
    (mul_nonneg zero_le_two (trace_sq_symm_mul_posSemidef_nonneg (hH i) hP))

/-- Discrete-time heuristic relative entropy growth rate
`(1 / (8 σ^2)) * discreteHessianTraceSum H P * (1 + ((1 + γ) / √2) √R̄_k)`. -/
def discreteHessianKLDRate {ι : Type*} [Fintype ι]
    (σ γ : ℝ) (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) (R_bar : ℝ) : ℝ :=
  (1 / (8 * σ ^ 2)) * discreteHessianTraceSum H P *
    (1 + ((1 + γ) / Real.sqrt 2) * Real.sqrt R_bar)

/-- Definitional equation for `discreteHessianKLDRate`. -/
lemma discreteHessianKLDRate_def {ι : Type*} [Fintype ι]
    (σ γ : ℝ) (H : ι → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) (R_bar : ℝ) :
    discreteHessianKLDRate σ γ H P R_bar =
      (1 / (8 * σ ^ 2)) * discreteHessianTraceSum H P *
        (1 + ((1 + γ) / Real.sqrt 2) * Real.sqrt R_bar) := rfl

/-- Nonnegativity of `discreteHessianKLDRate` for symmetric Hessians, PSD `P`, and `γ ≥ -1`. -/
theorem discreteHessianKLDRate_nonneg {ι : Type*} [Fintype ι]
    (σ : ℝ) {γ : ℝ} (hγ : -1 ≤ γ) {H : ι → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hH : ∀ i, (H i).IsSymm) (hP : P.PosSemidef) (R_bar : ℝ) :
    0 ≤ discreteHessianKLDRate σ γ H P R_bar := by
  rw [discreteHessianKLDRate_def]
  refine mul_nonneg (mul_nonneg (by positivity) (discreteHessianTraceSum_nonneg hH hP)) ?_
  have h1γ : 0 ≤ 1 + γ := by linarith
  have hterm : 0 ≤ ((1 + γ) / Real.sqrt 2) * Real.sqrt R_bar := by positivity
  linarith

/-- Autonomous discrete-time Euler integration of the Hessian relative entropy upper bound. -/
def discreteKLDRollout {ι : Type*} [Fintype ι] (σ γ : ℝ) (H : ℕ → ι → Matrix ι ι ℝ)
    (P : ℕ → Matrix ι ι ℝ) (dt : ℕ → ℝ) (R₀ : ℝ) : ℕ → ℝ
  | 0 => R₀
  | k + 1 =>
    let R_k := discreteKLDRollout σ γ H P dt R₀ k
    eulerStep R_k (dt k) (discreteHessianKLDRate σ γ (H k) (P k) R_k)

/-- Base step of `discreteKLDRollout`. -/
@[simp, grind =] lemma discreteKLDRollout_zero {ι : Type*} [Fintype ι] (σ γ : ℝ)
    (H : ℕ → ι → Matrix ι ι ℝ) (P : ℕ → Matrix ι ι ℝ) (dt : ℕ → ℝ) (R₀ : ℝ) :
    discreteKLDRollout σ γ H P dt R₀ 0 = R₀ := rfl

/-- Inductive step of `discreteKLDRollout`. -/
@[simp, grind =] lemma discreteKLDRollout_succ {ι : Type*} [Fintype ι] (σ γ : ℝ)
    (H : ℕ → ι → Matrix ι ι ℝ) (P : ℕ → Matrix ι ι ℝ) (dt : ℕ → ℝ) (R₀ : ℝ) (k : ℕ) :
    discreteKLDRollout σ γ H P dt R₀ (k + 1) =
      eulerStep (discreteKLDRollout σ γ H P dt R₀ k) (dt k)
        (discreteHessianKLDRate σ γ (H k) (P k) (discreteKLDRollout σ γ H P dt R₀ k)) := rfl

/-- Nonnegativity of `discreteKLDRollout`. -/
theorem discreteKLDRollout_nonneg {ι : Type*} [Fintype ι]
    (σ : ℝ) {γ : ℝ} (hγ : -1 ≤ γ) {H : ℕ → ι → Matrix ι ι ℝ} {P : ℕ → Matrix ι ι ℝ}
    (hH : ∀ k i, (H k i).IsSymm) (hP : ∀ k, (P k).PosSemidef)
    {dt : ℕ → ℝ} (hdt : ∀ k, 0 ≤ dt k) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (k : ℕ) :
    0 ≤ discreteKLDRollout σ γ H P dt R₀ k := by
  induction k with
  | zero => simpa using hR₀
  | succ k ih =>
    rw [discreteKLDRollout_succ, eulerStep_def]
    exact add_nonneg ih (mul_nonneg (hdt k) (discreteHessianKLDRate_nonneg σ hγ (hH k) (hP k) _))

/-- Monotonicity of `discreteKLDRollout`. -/
theorem monotone_discreteKLDRollout {ι : Type*} [Fintype ι]
    (σ : ℝ) {γ : ℝ} (hγ : -1 ≤ γ) {H : ℕ → ι → Matrix ι ι ℝ} {P : ℕ → Matrix ι ι ℝ}
    (hH : ∀ k i, (H k i).IsSymm) (hP : ∀ k, (P k).PosSemidef)
    {dt : ℕ → ℝ} (hdt : ∀ k, 0 ≤ dt k) (R₀ : ℝ) :
    Monotone (discreteKLDRollout σ γ H P dt R₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [discreteKLDRollout_succ, eulerStep_def]
  exact le_add_of_nonneg_right
    (mul_nonneg (hdt k) (discreteHessianKLDRate_nonneg σ hγ (hH k) (hP k) _))

/-- Identification of `discreteKLDRollout` with `eulerRollout` of its discrete KLD rates. -/
theorem discreteKLDRollout_eq_eulerRollout {ι : Type*} [Fintype ι]
    (σ γ : ℝ) (H : ℕ → ι → Matrix ι ι ℝ) (P : ℕ → Matrix ι ι ℝ)
    (dt : ℕ → ℝ) (R₀ : ℝ) (k : ℕ) :
    discreteKLDRollout σ γ H P dt R₀ k =
      eulerRollout R₀ dt
        (fun j ↦ discreteHessianKLDRate σ γ (H j) (P j)
          (discreteKLDRollout σ γ H P dt R₀ j)) k := by
  induction k with | zero => rfl | succ k ih => rw [discreteKLDRollout_succ, eulerRollout_succ, ih]

end DiscreteEntropyIntegration

/-! ### Section VI: CRTBP Dynamics, Empirical Gaussian Moments, and Benchmark State -/

section CRTBPDynamics

/-- CRTBP gravitational mass ratio `μ = m₂ / (m₁ + m₂)`. -/
def crtbpMassRatio (m₁ m₂ : ℝ) : ℝ := m₂ / (m₁ + m₂)

/-- Definitional equation for `crtbpMassRatio`. -/
lemma crtbpMassRatio_def (m₁ m₂ : ℝ) : crtbpMassRatio m₁ m₂ = m₂ / (m₁ + m₂) := rfl

/-- For positive primary masses `m₁, m₂ > 0`, `crtbpMassRatio m₁ m₂ ∈ (0, 1)`. -/
theorem crtbpMassRatio_mem_Ioo {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    crtbpMassRatio m₁ m₂ ∈ Set.Ioo 0 1 := by
  rw [crtbpMassRatio_def]
  exact ⟨div_pos hm₂ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Squared distance `r₁² = (x + μ)² + y² + z²` to the larger primary in the CRTBP. -/
def crtbpR1Sq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2

/-- Definitional equation for `crtbpR1Sq`. -/
@[simp, grind =] lemma crtbpR1Sq_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    crtbpR1Sq μ r = (r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := rfl

/-- Squared distance `r₂² = (x + μ - 1)² + y² + z²` to the smaller primary in the CRTBP. -/
def crtbpR2Sq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2

/-- Definitional equation for `crtbpR2Sq`. -/
@[simp, grind =] lemma crtbpR2Sq_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    crtbpR2Sq μ r = (r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := rfl

/-- Distance `r₁ = √((x + μ)² + y² + z²)` to the larger primary in the CRTBP. -/
def crtbpR1 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (crtbpR1Sq μ r)

/-- Definitional equation for `crtbpR1`. -/
lemma crtbpR1_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    crtbpR1 μ r = Real.sqrt (crtbpR1Sq μ r) := rfl

/-- Distance `r₂ = √((x + μ - 1)² + y² + z²)` to the smaller primary in the CRTBP. -/
def crtbpR2 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (crtbpR2Sq μ r)

/-- Definitional equation for `crtbpR2`. -/
lemma crtbpR2_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    crtbpR2 μ r = Real.sqrt (crtbpR2Sq μ r) := rfl

/-- 3D CRTBP acceleration vector `(ẍ, ÿ, z̈)` in the synodic rotating frame. -/
def crtbpAccel (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    2 * v 1 + r 0 - (1 - μ) * ((r 0 + μ) / crtbpR1 μ r ^ 3) -
      μ * ((r 0 + μ - 1) / crtbpR2 μ r ^ 3),
    -2 * v 0 + r 1 - (1 - μ) * (r 1 / crtbpR1 μ r ^ 3) -
      μ * (r 1 / crtbpR2 μ r ^ 3),
    -(1 - μ) * (r 2 / crtbpR1 μ r ^ 3) - μ * (r 2 / crtbpR2 μ r ^ 3)
  ]

/-- Position subvector `(x, y, z)` of a 6D spacecraft state. -/
def statePosition (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, x 2]
/-- Velocity subvector `(ẋ, ẏ, ż)` of a 6D spacecraft state. -/
def stateVelocity (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 3, x 4, x 5]
/-- Packs position and velocity vectors in `EuclideanSpace ℝ (Fin 3)` into a 6D state vector. -/
def prodToState6 (r v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![r 0, r 1, r 2, v 0, v 1, v 2]
/-- Coordinate `0` of `statePosition`. -/
@[simp, grind =] lemma statePosition_apply_zero (x : EuclideanSpace ℝ (Fin 6)) :
    statePosition x 0 = x 0 := rfl
/-- Coordinate `1` of `statePosition`. -/
@[simp, grind =] lemma statePosition_apply_one (x : EuclideanSpace ℝ (Fin 6)) :
    statePosition x 1 = x 1 := rfl
/-- Coordinate `2` of `statePosition`. -/
@[simp, grind =] lemma statePosition_apply_two (x : EuclideanSpace ℝ (Fin 6)) :
    statePosition x 2 = x 2 := rfl

/-- Extracting `statePosition` of `prodToState6 r v` returns `r`. -/
@[simp, grind =] lemma statePosition_prodToState6 (r v : EuclideanSpace ℝ (Fin 3)) :
    statePosition (prodToState6 r v) = r := by ext i; fin_cases i <;> rfl

/-- Extracting `stateVelocity` of `prodToState6 r v` returns `v`. -/
@[simp, grind =] lemma stateVelocity_prodToState6 (r v : EuclideanSpace ℝ (Fin 3)) :
    stateVelocity (prodToState6 r v) = v := by ext i; fin_cases i <;> rfl

/-- Packing `statePosition x` and `stateVelocity x` recovers `x`. -/
@[simp, grind =] lemma prodToState6_statePosition_stateVelocity (x : EuclideanSpace ℝ (Fin 6)) :
    prodToState6 (statePosition x) (stateVelocity x) = x := by ext i; fin_cases i <;> rfl

/-- `statePosition` is continuous on `EuclideanSpace ℝ (Fin 6)`. -/
@[fun_prop] lemma continuous_statePosition : Continuous statePosition := by
  rw [continuous_iff_continuousAt]; intro x
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous.continuousAt

/-- `statePosition` is Borel measurable on `EuclideanSpace ℝ (Fin 6)`. -/
@[fun_prop] lemma measurable_statePosition : Measurable statePosition :=
  continuous_statePosition.measurable

/-- 6D CRTBP nonlinear drift vector field `(v, crtbpAccel μ r v)`. -/
def crtbpDrift (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  prodToState6 (stateVelocity x) (crtbpAccel μ (statePosition x) (stateVelocity x))
/-- Definitional equation for `crtbpDrift`. -/
lemma crtbpDrift_def (μ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : crtbpDrift μ x =
    prodToState6 (stateVelocity x) (crtbpAccel μ (statePosition x) (stateVelocity x)) := rfl

/-- CRTBP effective pseudo-potential `U_eff(x, y, z) = (x² + y²) / 2 + (1 - μ) / r₁ + μ / r₂`. -/
def crtbpEffectivePotential (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) + (1 - μ) / crtbpR1 μ r + μ / crtbpR2 μ r
/-- Definitional equation for `crtbpEffectivePotential`. -/
lemma crtbpEffectivePotential_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    crtbpEffectivePotential μ r =
      (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) + (1 - μ) / crtbpR1 μ r + μ / crtbpR2 μ r := rfl

/-- CRTBP Jacobi constant `C = 2 U_eff(r) - ‖v‖²`. -/
def crtbpJacobiConstant (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * crtbpEffectivePotential μ r - ‖v‖ ^ 2
/-- Definitional equation for `crtbpJacobiConstant`. -/
lemma crtbpJacobiConstant_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    crtbpJacobiConstant μ r v = 2 * crtbpEffectivePotential μ r - ‖v‖ ^ 2 := rfl

private lemma hasDerivAt_inv_crtbpR1 {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : ∀ i : Fin 3, HasDerivAt (fun s ↦ r s i) (v t i) t) (hr1 : 0 < crtbpR1Sq μ (r t)) :
    HasDerivAt (fun s ↦ (crtbpR1 μ (r s))⁻¹)
      (-((r t 0 + μ) * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) / crtbpR1 μ (r t) ^ 3) t := by
  have hd_sq : HasDerivAt (fun s ↦ crtbpR1Sq μ (r s))
      (2 * (r t 0 + μ) * v t 0 + 2 * r t 1 * v t 1 + 2 * r t 2 * v t 2) t := by
    simp only [crtbpR1Sq_def]
    convert (((((hr 0).add_const μ).pow 2).add ((hr 1).pow 2)).add ((hr 2).pow 2)) using 1; ring
  have hd_sqrt : HasDerivAt (fun s ↦ crtbpR1 μ (r s))
      ((2 * (r t 0 + μ) * v t 0 + 2 * r t 1 * v t 1 + 2 * r t 2 * v t 2) /
        (2 * crtbpR1 μ (r t))) t := by
    refine ((Real.hasDerivAt_sqrt hr1.ne').comp t hd_sq).congr_deriv ?_; rw [crtbpR1_def]; ring
  have hr1_pos : 0 < crtbpR1 μ (r t) := Real.sqrt_pos.mpr hr1
  refine (hd_sqrt.inv hr1_pos.ne').congr_deriv ?_; field_simp [hr1_pos.ne']

private lemma hasDerivAt_inv_crtbpR2 {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : ∀ i : Fin 3, HasDerivAt (fun s ↦ r s i) (v t i) t) (hr2 : 0 < crtbpR2Sq μ (r t)) :
    HasDerivAt (fun s ↦ (crtbpR2 μ (r s))⁻¹)
      (-((r t 0 + μ - 1) * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) /
        crtbpR2 μ (r t) ^ 3) t := by
  have hd_sq : HasDerivAt (fun s ↦ crtbpR2Sq μ (r s))
      (2 * (r t 0 + μ - 1) * v t 0 + 2 * r t 1 * v t 1 + 2 * r t 2 * v t 2) t := by
    simp only [crtbpR2Sq_def]
    convert ((((((hr 0).add_const μ).sub_const 1).pow 2).add
      ((hr 1).pow 2)).add ((hr 2).pow 2)) using 1; ring
  have hd_sqrt : HasDerivAt (fun s ↦ crtbpR2 μ (r s))
      ((2 * (r t 0 + μ - 1) * v t 0 + 2 * r t 1 * v t 1 + 2 * r t 2 * v t 2) /
        (2 * crtbpR2 μ (r t))) t := by
    refine ((Real.hasDerivAt_sqrt hr2.ne').comp t hd_sq).congr_deriv ?_; rw [crtbpR2_def]; ring
  have hr2_pos : 0 < crtbpR2 μ (r t) := Real.sqrt_pos.mpr hr2
  refine (hd_sqrt.inv hr2_pos.ne').congr_deriv ?_; field_simp [hr2_pos.ne']

/-- **Conservation of the CRTBP Jacobi integral**: along any differentiable CRTBP trajectory away
from the primaries (`r₁² > 0` and `r₂² > 0`), `d/dt (2 U_eff(r(t)) - ‖v(t)‖²) = 0`. -/
theorem hasDerivAt_crtbpJacobiConstant_zero {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (crtbpAccel μ (r t) (v t)) t)
    (hr1 : 0 < crtbpR1Sq μ (r t)) (hr2 : 0 < crtbpR2Sq μ (r t)) :
    HasDerivAt (fun s ↦ crtbpJacobiConstant μ (r s) (v s)) 0 t := by
  have hr_coord : ∀ i : Fin 3, HasDerivAt (fun s ↦ r s i) (v t i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hr
  have hv_coord : ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (crtbpAccel μ (r t) (v t) i) t :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hv
  have hnorm_v : HasDerivAt (fun s ↦ ‖v s‖ ^ 2)
      (2 * (v t 0 * crtbpAccel μ (r t) (v t) 0 + v t 1 * crtbpAccel μ (r t) (v t) 1 +
        v t 2 * crtbpAccel μ (r t) (v t) 2)) t := by
    have heq : (fun s ↦ ‖v s‖ ^ 2) = fun s ↦ v s 0 ^ 2 + v s 1 ^ 2 + v s 2 ^ 2 := by
      ext s; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [heq]
    convert ((((hv_coord 0).pow 2).add ((hv_coord 1).pow 2)).add ((hv_coord 2).pow 2)) using 1; ring
  have hcent : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (r s 0 ^ 2 + r s 1 ^ 2))
      (r t 0 * v t 0 + r t 1 * v t 1) t := by
    convert (((hr_coord 0).pow 2).add ((hr_coord 1).pow 2)).const_mul (1 / 2 : ℝ) using 1; ring
  have hU : HasDerivAt (fun s ↦ crtbpEffectivePotential μ (r s))
      ((r t 0 * v t 0 + r t 1 * v t 1) +
        (1 - μ) * (-((r t 0 + μ) * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) /
          crtbpR1 μ (r t) ^ 3) +
        μ * (-((r t 0 + μ - 1) * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) /
          crtbpR2 μ (r t) ^ 3)) t := by
    simp only [crtbpEffectivePotential_def, div_eq_mul_inv]
    exact (hcent.add ((hasDerivAt_inv_crtbpR1 hr_coord hr1).const_mul (1 - μ))).add
      ((hasDerivAt_inv_crtbpR2 hr_coord hr2).const_mul μ)
  refine ((hU.const_mul 2).sub hnorm_v).congr_deriv ?_
  have ha0 : crtbpAccel μ (r t) (v t) 0 = 2 * v t 1 + r t 0 -
      (1 - μ) * ((r t 0 + μ) / crtbpR1 μ (r t) ^ 3) -
      μ * ((r t 0 + μ - 1) / crtbpR2 μ (r t) ^ 3) := rfl
  have ha1 : crtbpAccel μ (r t) (v t) 1 = -2 * v t 0 + r t 1 -
      (1 - μ) * (r t 1 / crtbpR1 μ (r t) ^ 3) - μ * (r t 1 / crtbpR2 μ (r t) ^ 3) := rfl
  have ha2 : crtbpAccel μ (r t) (v t) 2 =
      -(1 - μ) * (r t 2 / crtbpR1 μ (r t) ^ 3) - μ * (r t 2 / crtbpR2 μ (r t) ^ 3) := rfl
  rw [ha0, ha1, ha2]; ring

/-- Keep-out collision-avoidance admissible set `{x | r_min < ‖statePosition x - r_c‖}`. -/
def keepOutAdmissibleSet (r_c : EuclideanSpace ℝ (Fin 3)) (r_min : ℝ) :
    Set (EuclideanSpace ℝ (Fin 6)) := {x | r_min < ‖statePosition x - r_c‖}
/-- Collision ball complement `{x | ‖statePosition x - r_c‖ ≤ r_min}`. -/
def collisionBallSet (r_c : EuclideanSpace ℝ (Fin 3)) (r_min : ℝ) :
    Set (EuclideanSpace ℝ (Fin 6)) := (keepOutAdmissibleSet r_c r_min)ᶜ

/-- `keepOutAdmissibleSet` is open and Borel measurable. -/
theorem measurableSet_keepOutAdmissibleSet (r_c : EuclideanSpace ℝ (Fin 3)) (r_min : ℝ) :
    MeasurableSet (keepOutAdmissibleSet r_c r_min) :=
  (isOpen_lt continuous_const (continuous_statePosition.sub continuous_const).norm).measurableSet

/-- `collisionBallSet` is closed and Borel measurable. -/
theorem measurableSet_collisionBallSet (r_c : EuclideanSpace ℝ (Fin 3)) (r_min : ℝ) :
    MeasurableSet (collisionBallSet r_c r_min) :=
  (measurableSet_keepOutAdmissibleSet r_c r_min).compl

/-- Any tangent halfspace `halfspaceAdmissibleSet (prodToState6 (-u) 0) b` with unit normal
`‖u‖ = 1` and threshold `b < -(⟪u, r_c⟫ + r_min)` lies inside `keepOutAdmissibleSet r_c r_min`.
-/
theorem halfspaceAdmissibleSet_subset_keepOutAdmissibleSet {u r_c : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) {r_min b : ℝ} (hb : b < -(⟪u, r_c⟫_ℝ + r_min)) :
    halfspaceAdmissibleSet (prodToState6 (-u) 0) b ⊆ keepOutAdmissibleSet r_c r_min := by
  intro x hx; rw [mem_halfspaceAdmissibleSet_iff] at hx
  have hinner : ⟪prodToState6 (-u) 0, x⟫_ℝ = -⟪u, statePosition x⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, prodToState6, statePosition,
      Fin.sum_univ_six, Fin.sum_univ_three]
    simp [Fin.isValue]; ring
  rw [hinner] at hx
  have hsep : r_min < ⟪u, statePosition x - r_c⟫_ℝ := by rw [inner_sub_right]; linarith
  have hcs : ⟪u, statePosition x - r_c⟫_ℝ ≤ ‖u‖ * ‖statePosition x - r_c‖ :=
    real_inner_le_norm _ _
  rw [hu, one_mul] at hcs; exact hsep.trans_le hcs

end CRTBPDynamics

/-! ### Section VI: Empirical Moments, Gaussian KLD Formula, and Erratum #5 -/

section EmpiricalAndGaussianKLD

/-- Empirical Monte Carlo sample mean `μ_MC = (1 / N_MC) ∑ s, x_s`. -/
def empiricalMean {ι : Type*} {N_mc : ℕ}
    (samples : Fin N_mc → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((N_mc : ℝ)⁻¹) • ∑ s : Fin N_mc, samples s
/-- Definitional equation for `empiricalMean`. -/
lemma empiricalMean_def {ι : Type*} {N_mc : ℕ} (samples : Fin N_mc → EuclideanSpace ℝ ι) :
    empiricalMean samples = ((N_mc : ℝ)⁻¹) • ∑ s : Fin N_mc, samples s := rfl
/-- Coordinatewise evaluation of `empiricalMean`. -/
@[simp, grind =] lemma empiricalMean_apply {ι : Type*} {N_mc : ℕ}
    (samples : Fin N_mc → EuclideanSpace ℝ ι) (i : ι) :
    empiricalMean samples i = ((N_mc : ℝ)⁻¹) * ∑ s : Fin N_mc, samples s i := by
  simp [empiricalMean_def, Finset.sum_apply]

/-- Centered Monte Carlo deviations sum to zero whenever `N_mc > 0`. -/
theorem sum_sub_empiricalMean_eq_zero {ι : Type*} {N_mc : ℕ} (hN : 0 < N_mc)
    (samples : Fin N_mc → EuclideanSpace ℝ ι) :
    ∑ s : Fin N_mc, (samples s - empiricalMean samples) = 0 := by
  have hN_ne : (N_mc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    empiricalMean_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne, one_smul,
    sub_self]

/-- Bessel-corrected empirical Monte Carlo sample covariance matrix
`P_MC = (1 / (N_MC - 1)) ∑ s, (x_s - μ_MC) (x_s - μ_MC)ᵀ`. -/
def empiricalCov {ι : Type*} {N_mc : ℕ}
    (samples : Fin N_mc → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (1 / ((N_mc : ℝ) - 1)) • ∑ s : Fin N_mc,
    Matrix.vecMulVec (samples s - empiricalMean samples).ofLp
      (samples s - empiricalMean samples).ofLp
/-- Definitional equation for `empiricalCov`. -/
lemma empiricalCov_def {ι : Type*} {N_mc : ℕ} (samples : Fin N_mc → EuclideanSpace ℝ ι) :
    empiricalCov samples = (1 / ((N_mc : ℝ) - 1)) • ∑ s : Fin N_mc,
      Matrix.vecMulVec (samples s - empiricalMean samples).ofLp
        (samples s - empiricalMean samples).ofLp := rfl
/-- Entrywise evaluation of `empiricalCov`. -/
lemma empiricalCov_apply {ι : Type*} {N_mc : ℕ}
    (samples : Fin N_mc → EuclideanSpace ℝ ι) (i j : ι) :
    empiricalCov samples i j = (1 / ((N_mc : ℝ) - 1)) * ∑ s : Fin N_mc,
      (samples s i - empiricalMean samples i) * (samples s j - empiricalMean samples j) := by
  simp [empiricalCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `empiricalCov samples` is symmetric for every sample size `N_mc`. -/
theorem isSymm_empiricalCov {ι : Type*} {N_mc : ℕ} (samples : Fin N_mc → EuclideanSpace ℝ ι) :
    (empiricalCov samples).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, empiricalCov_apply, empiricalCov_apply]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- `empiricalCov samples` is positive semidefinite whenever `1 < N_mc`. -/
theorem posSemidef_empiricalCov {ι : Type*} [Finite ι] {N_mc : ℕ} (hN : 1 < N_mc)
    (samples : Fin N_mc → EuclideanSpace ℝ ι) : (empiricalCov samples).PosSemidef := by
  have hcoeff : 0 ≤ (1 / ((N_mc : ℝ) - 1)) := by
    have hN1 : (1 : ℝ) < N_mc := by exact_mod_cast hN
    positivity
  rw [empiricalCov_def]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum Finset.univ fun s _ ↦ ?_) hcoeff
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (samples s - empiricalMean samples).ofLp

/-- Printed multivariate Gaussian relative entropy formula omitting `-n`. -/
def paperGaussianKLDSurrogate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_mc : EuclideanSpace ℝ ι) (P_mc : Matrix ι ι ℝ)
    (μ_ref : EuclideanSpace ℝ ι) (P_ref : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (P_ref.det / P_mc.det) + (P_ref⁻¹ * P_mc).trace +
    ⟪μ_ref - μ_mc, P_ref⁻¹.toEuclideanLin (μ_ref - μ_mc)⟫_ℝ)
/-- Definitional equation for `paperGaussianKLDSurrogate`. -/
lemma paperGaussianKLDSurrogate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_mc : EuclideanSpace ℝ ι) (P_mc : Matrix ι ι ℝ)
    (μ_ref : EuclideanSpace ℝ ι) (P_ref : Matrix ι ι ℝ) :
    paperGaussianKLDSurrogate μ_mc P_mc μ_ref P_ref =
      (1 / 2 : ℝ) * (Real.log (P_ref.det / P_mc.det) + (P_ref⁻¹ * P_mc).trace +
        ⟪μ_ref - μ_mc, P_ref⁻¹.toEuclideanLin (μ_ref - μ_mc)⟫_ℝ) := rfl

/-- Exact discrepancy of the printed Gaussian KLD formula: for positive-definite `P_mc` and
`P_ref`, `paperGaussianKLDSurrogate` exceeds `(klDiv π_mc π_ref).toReal` by `n / 2` nats. -/
theorem paperGaussianKLDSurrogate_sub_toReal_klDiv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_mc : EuclideanSpace ℝ ι) {P_mc : Matrix ι ι ℝ} (hPmc : P_mc.PosDef)
    (μ_ref : EuclideanSpace ℝ ι) {P_ref : Matrix ι ι ℝ} (hPref : P_ref.PosDef) :
    paperGaussianKLDSurrogate μ_mc P_mc μ_ref P_ref -
        (klDiv (multivariateGaussian μ_mc P_mc) (multivariateGaussian μ_ref P_ref)).toReal =
      (Fintype.card ι : ℝ) / 2 := by
  rw [paperGaussianKLDSurrogate_def,
    InformationTheory.toReal_klDiv_multivariateGaussian μ_mc μ_ref hPmc hPref]; ring

end EmpiricalAndGaussianKLD

/-! ### Section VI: Earth-Moon CRTBP Benchmark Parameters and Joint Non-Vacuity -/

section CRTBPBenchmark

/-- Earth-Moon gravitational parameter `μ = 0.012151`. -/
def crtbpMuTable : ℝ := 12151 / 1000000
/-- Discretization node count `N = 150`. -/
def crtbpNodesTable : ℕ := 150
/-- Monte Carlo trial count `N^MC = 4000`. -/
def crtbpMCTrialsTable : ℕ := 4000
/-- Larger diffusion magnitude `σ^(1) = 5 × 10^{-6}`. -/
def crtbpSigma1Table : ℝ := 5 / 1000000
/-- Smaller diffusion magnitude `σ^(2) = 1 × 10^{-6}`. -/
def crtbpSigma2Table : ℝ := 1 / 1000000
/-- Initial and targeted position standard deviation `σ_r^* = 600`. -/
def crtbpPosStdTable : ℝ := 600
/-- Initial and targeted velocity standard deviation `σ_v^* = 6 × 10^{-3}`. -/
def crtbpVelStdTable : ℝ := 6 / 1000
/-- Scenario orbit period `T = 3.7247`. -/
def crtbpPeriodTable : ℝ := 37247 / 10000
/-- Chaser keep-out radius `r_min = 100.0`. -/
def crtbpKeepOutRadiusTable : ℝ := 100

/-- Initial reference mean `μ₀ = [0.77819, 0, 0, 0, 0.55593, 0]ᵀ` in the 6D CRTBP state space. -/
def crtbpInitialMean : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![77819 / 100000, 0, 0, 0, 55593 / 100000, 0]

/-- Diagonal 6D position-velocity covariance `diag(σ_r², σ_r², σ_r², σ_v², σ_v², σ_v²)`. -/
def crtbpDiagCov (σ_r σ_v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![σ_r ^ 2, σ_r ^ 2, σ_r ^ 2, σ_v ^ 2, σ_v ^ 2, σ_v ^ 2]

/-- Initial reference covariance matrix `P₀` built from the CRTBP benchmark uncertainties. -/
def crtbpInitialCov : Matrix (Fin 6) (Fin 6) ℝ := crtbpDiagCov crtbpPosStdTable crtbpVelStdTable

/-- Positive definiteness of `crtbpDiagCov σ_r σ_v` whenever `σ_r ≠ 0` and `σ_v ≠ 0`. -/
theorem crtbpDiagCov_posDef {σ_r σ_v : ℝ} (hr : σ_r ≠ 0) (hv : σ_v ≠ 0) :
    (crtbpDiagCov σ_r σ_v).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp [sq_pos_iff, hr, hv]

/-- `crtbpInitialCov` is positive definite. -/
theorem crtbpInitialCov_posDef : crtbpInitialCov.PosDef :=
  crtbpDiagCov_posDef (by norm_num [crtbpPosStdTable]) (by norm_num [crtbpVelStdTable])

/-- Initial reference position `statePosition crtbpInitialMean` lies strictly away from both
CRTBP primaries (`r₁² > 0` and `r₂² > 0`). -/
theorem crtbpInitialMean_noncollision :
    0 < crtbpR1Sq crtbpMuTable (statePosition crtbpInitialMean) ∧
      0 < crtbpR2Sq crtbpMuTable (statePosition crtbpInitialMean) := by
  simp only [crtbpR1Sq_def, crtbpR2Sq_def, statePosition_apply_zero, statePosition_apply_one,
    statePosition_apply_two, crtbpMuTable, crtbpInitialMean]; norm_num

/-- Counterexample showing that omitting `-n` from the Gaussian KLD formula gives `3` instead of
`0` for `klDiv N(crtbpInitialMean, crtbpInitialCov) N(crtbpInitialMean, crtbpInitialCov)`. -/
theorem counterexample_paper_gaussian_kld_missing_dim_term :
    (klDiv (multivariateGaussian crtbpInitialMean crtbpInitialCov)
        (multivariateGaussian crtbpInitialMean crtbpInitialCov)).toReal = 0 ∧
      paperGaussianKLDSurrogate crtbpInitialMean crtbpInitialCov
        crtbpInitialMean crtbpInitialCov = 3 := by
  refine ⟨by simp, ?_⟩
  have hdiff := paperGaussianKLDSurrogate_sub_toReal_klDiv_eq
    crtbpInitialMean crtbpInitialCov_posDef crtbpInitialMean crtbpInitialCov_posDef
  simp only [klDiv_self, ENNReal.toReal_zero, sub_zero, Fintype.card_fin] at hdiff; norm_num [hdiff]

/-- Non-Gaussian two-component symmetric mixture on the 6D CRTBP state space centered at
`crtbpInitialMean` with component shifts `±e₀` along `x` and covariance `crtbpInitialCov`. -/
def crtbpPerturbedDist : Measure (EuclideanSpace ℝ (Fin 6)) :=
  let e₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
  (2⁻¹ : ℝ≥0) • multivariateGaussian (crtbpInitialMean - e₀) crtbpInitialCov +
    (2⁻¹ : ℝ≥0) • multivariateGaussian (crtbpInitialMean + e₀) crtbpInitialCov

/-- Definitional equation for `crtbpPerturbedDist`. -/
lemma crtbpPerturbedDist_def :
    crtbpPerturbedDist =
      (2⁻¹ : ℝ≥0) • multivariateGaussian
          (crtbpInitialMean - EuclideanSpace.single 0 1) crtbpInitialCov +
        (2⁻¹ : ℝ≥0) • multivariateGaussian
          (crtbpInitialMean + EuclideanSpace.single 0 1) crtbpInitialCov := rfl

/-- `crtbpPerturbedDist` is a Borel probability measure on `EuclideanSpace ℝ (Fin 6)`. -/
instance instIsProbabilityMeasureCrtbpPerturbedDist :
    IsProbabilityMeasure crtbpPerturbedDist where
  measure_univ := by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [crtbpPerturbedDist_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, ← add_smul, hhalf, one_smul]

/-- `crtbpPerturbedDist` is genuinely non-Gaussian: its characteristic function vanishes at
`t = (π / 2) e₀`, whereas every multivariate Gaussian has a nowhere-vanishing characteristic
function. -/
theorem crtbpPerturbedDist_ne_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 6))
    (S : Matrix (Fin 6) (Fin 6) ℝ) : crtbpPerturbedDist ≠ multivariateGaussian μ S := by
  intro heq
  set e₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
  set t : EuclideanSpace ℝ (Fin 6) := (Real.pi / 2) • e₀
  have hcf := congrArg (fun M ↦ charFun M t) heq
  have hrhs : charFun (multivariateGaussian μ S) t ≠ 0 := by
    by_cases hS : S.PosSemidef
    · rw [charFun_multivariateGaussian hS]; exact Complex.exp_ne_zero _
    · rw [multivariateGaussian_of_not_posSemidef μ hS, charFun_dirac]; exact Complex.exp_ne_zero _
  have hint : ∀ M : Measure (EuclideanSpace ℝ (Fin 6)), IsFiniteMeasure M →
      Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ Complex.exp (⟪x, t⟫_ℝ * Complex.I)) M :=
    fun M _ ↦ (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp)
  have hadd : charFun crtbpPerturbedDist t =
      (2⁻¹ : ℂ) * charFun (multivariateGaussian (crtbpInitialMean - e₀) crtbpInitialCov) t +
        (2⁻¹ : ℂ) * charFun (multivariateGaussian (crtbpInitialMean + e₀) crtbpInitialCov) t := by
    rw [crtbpPerturbedDist_def, charFun_apply, charFun_apply, charFun_apply]
    change ∫ x, Complex.exp (↑⟪x, t⟫_ℝ * Complex.I) ∂
        (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • multivariateGaussian (crtbpInitialMean - e₀) crtbpInitialCov +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • multivariateGaussian (crtbpInitialMean + e₀) crtbpInitialCov) = _
    rw [MeasureTheory.integral_add_measure ((hint _ inferInstance).smul_measure (by simp))
        ((hint _ inferInstance).smul_measure (by simp)),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure]
    simp [ENNReal.toReal_inv]
  have hinner_e : ⟪t, e₀⟫_ℝ = Real.pi / 2 := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp [e₀]
  have h1 : charFun (multivariateGaussian (crtbpInitialMean - e₀) crtbpInitialCov) t =
      Complex.exp (⟪t, crtbpInitialMean⟫_ℝ * Complex.I -
        (t.ofLp ⬝ᵥ crtbpInitialCov *ᵥ t.ofLp : ℝ) / 2) * (-Complex.I) := by
    rw [charFun_multivariateGaussian crtbpInitialCov_posDef.posSemidef, inner_sub_right, hinner_e]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hsplit : (⟪t, crtbpInitialMean⟫_ℝ - Real.pi / 2 : ℂ) * Complex.I -
        (t.ofLp ⬝ᵥ crtbpInitialCov *ᵥ t.ofLp : ℝ) / 2 =
        (⟪t, crtbpInitialMean⟫_ℝ * Complex.I - (t.ofLp ⬝ᵥ crtbpInitialCov *ᵥ t.ofLp : ℝ) / 2) +
          (-(Real.pi / 2 * Complex.I)) := by ring
    rw [hsplit, Complex.exp_add]; congr 1
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; simp
  have h2 : charFun (multivariateGaussian (crtbpInitialMean + e₀) crtbpInitialCov) t =
      Complex.exp (⟪t, crtbpInitialMean⟫_ℝ * Complex.I -
        (t.ofLp ⬝ᵥ crtbpInitialCov *ᵥ t.ofLp : ℝ) / 2) * Complex.I := by
    rw [charFun_multivariateGaussian crtbpInitialCov_posDef.posSemidef, inner_add_right, hinner_e]
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hsplit : (⟪t, crtbpInitialMean⟫_ℝ + Real.pi / 2 : ℂ) * Complex.I -
        (t.ofLp ⬝ᵥ crtbpInitialCov *ᵥ t.ofLp : ℝ) / 2 =
        (⟪t, crtbpInitialMean⟫_ℝ * Complex.I - (t.ofLp ⬝ᵥ crtbpInitialCov *ᵥ t.ofLp : ℝ) / 2) +
          (Real.pi / 2 * Complex.I) := by ring
    rw [hsplit, Complex.exp_add]; congr 1; exact Complex.exp_pi_div_two_mul_I
  have hlhs : charFun crtbpPerturbedDist t = 0 := by rw [hadd, h1, h2]; ring
  exact hrhs (hlhs ▸ hcf.symm)

/-- The relative entropy of `crtbpPerturbedDist` with respect to
`N(crtbpInitialMean, crtbpInitialCov)` is strictly positive, finite, and below `log 2`. -/
theorem klDiv_crtbpPerturbedDist_bounds :
    let Q₀ := multivariateGaussian crtbpInitialMean crtbpInitialCov
    klDiv crtbpPerturbedDist Q₀ ≠ ∞ ∧ 0 < (klDiv crtbpPerturbedDist Q₀).toReal ∧
      (klDiv crtbpPerturbedDist Q₀).toReal ≤ 1 / 720000 ∧
      (klDiv crtbpPerturbedDist Q₀).toReal < Real.log 2 := by
  intro Q₀; set e₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
  have hinv_diag : crtbpInitialCov⁻¹ 0 0 = 1 / 360000 := by
    have hmul : crtbpInitialCov * Matrix.diagonal ![1 / 360000, 1 / 360000, 1 / 360000,
        1000000 / 36, 1000000 / 36, 1000000 / 36] = 1 := by
      ext i j
      simp only [crtbpInitialCov, crtbpDiagCov, crtbpPosStdTable, crtbpVelStdTable,
        Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [Matrix.inv_eq_right_inv hmul]; simp
  have hquad_pos : ⟪e₀, crtbpInitialCov⁻¹.toEuclideanLin e₀⟫_ℝ = 1 / 360000 := by
    rw [EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_trivial, one_mul, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_eq_single 0]
    · simp [e₀, hinv_diag]
    · intro i _ hi0; simp [e₀, hi0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hquad_neg : ⟪-e₀, crtbpInitialCov⁻¹.toEuclideanLin (-e₀)⟫_ℝ = 1 / 360000 := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, hquad_pos]
  have hkl1 : klDiv (multivariateGaussian (crtbpInitialMean - e₀) crtbpInitialCov) Q₀ =
      ENNReal.ofReal (1 / 720000) := by
    rw [InformationTheory.klDiv_multivariateGaussian_same_cov _ _ crtbpInitialCov_posDef]
    have hsub : crtbpInitialMean - (crtbpInitialMean - e₀) = e₀ := by abel
    rw [hsub, hquad_pos]; norm_num
  have hkl2 : klDiv (multivariateGaussian (crtbpInitialMean + e₀) crtbpInitialCov) Q₀ =
      ENNReal.ofReal (1 / 720000) := by
    rw [InformationTheory.klDiv_multivariateGaussian_same_cov _ _ crtbpInitialCov_posDef]
    have hsub : crtbpInitialMean - (crtbpInitialMean + e₀) = -e₀ := by abel
    rw [hsub, hquad_neg]; norm_num
  have hle_enn : klDiv crtbpPerturbedDist Q₀ ≤ ENNReal.ofReal (1 / 720000) := by
    rw [crtbpPerturbedDist_def]
    refine (TauCeti.klDiv_smul_add_smul_le (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)).trans ?_
    rw [hkl1, hkl2, ← add_mul]
    have h1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by norm_cast; norm_num
    rw [h1, one_mul]
  have hfin : klDiv crtbpPerturbedDist Q₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_enn
  have hle_real : (klDiv crtbpPerturbedDist Q₀).toReal ≤ 1 / 720000 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_enn
  have hne_zero : klDiv crtbpPerturbedDist Q₀ ≠ 0 := fun h0 ↦
    crtbpPerturbedDist_ne_multivariateGaussian crtbpInitialMean crtbpInitialCov
      (klDiv_eq_zero_iff.mp h0)
  have hpos_real : 0 < (klDiv crtbpPerturbedDist Q₀).toReal := ENNReal.toReal_pos hne_zero hfin
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hfin, hpos_real, hle_real, by linarith⟩

/-- **Joint intended-domain 6D CRTBP non-vacuity and variational risk bound theorem**:
instantiates the non-Gaussian 6D state distribution `crtbpPerturbedDist` around the benchmark
Gaussian reference `N(crtbpInitialMean, crtbpInitialCov)`, a chaser keep-out ball
`collisionBallSet r_c crtbpKeepOutRadiusTable`, and a separating halfspace
`halfspaceAdmissibleSet a b` (`a ≠ 0`), showing positive finite relative entropy below
`-log (1 - c)`, a unique optimal `λ* > 0`, and risk bound strictly below `1`. -/
theorem crtbp_joint_variational_risk_theorem :
    let μ₀ := crtbpInitialMean; let P₀ := crtbpInitialCov
    let Q₀ := multivariateGaussian μ₀ P₀; let μ_pert := crtbpPerturbedDist
    let a : EuclideanSpace ℝ (Fin 6) := prodToState6 (-EuclideanSpace.single 0 1) 0
    let b : ℝ := -(μ₀ 0)
    let r_c : EuclideanSpace ℝ (Fin 3) :=
      statePosition μ₀ - (crtbpKeepOutRadiusTable + 1) • EuclideanSpace.single 0 1
    let R := (klDiv μ_pert Q₀).toReal
    let c := stdNormalCDF ((b - ⟪a, μ₀⟫_ℝ) / Real.sqrt ⟪a, P₀.toEuclideanLin a⟫_ℝ)
    a ≠ 0 ∧ 0 < R ∧ R < -Real.log (1 - c) ∧
      (∃! lamStar : ℝ, 0 < lamStar ∧
        ∀ lam > 0, variationalRiskBound c R lamStar ≤ variationalRiskBound c R lam) ∧
      (∀ lamStar > 0,
        (∀ lam > 0, variationalRiskBound c R lamStar ≤ variationalRiskBound c R lam) →
          μ_pert.real (collisionBallSet r_c crtbpKeepOutRadiusTable) ≤
            μ_pert.real (halfspaceAdmissibleSet a b)ᶜ ∧
          μ_pert.real (halfspaceAdmissibleSet a b)ᶜ ≤ variationalRiskBound c R lamStar ∧
          variationalRiskBound c R lamStar < 1) := by
  intro μ₀ P₀ Q₀ μ_pert a b r_c R c
  have ha_eq : a = -EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [a, prodToState6, Fin.isValue]
  have ha_ne : a ≠ 0 := by
    intro hz; have h0 := congrFun (congrArg WithLp.ofLp hz) 0; rw [ha_eq] at h0; simp at h0
  have hinner_a : ⟪a, μ₀⟫_ℝ = -(μ₀ 0) := by
    rw [ha_eq, inner_neg_left, EuclideanSpace.inner_single_left]; simp
  have hz : (b - ⟪a, μ₀⟫_ℝ) / Real.sqrt ⟪a, P₀.toEuclideanLin a⟫_ℝ = 0 := by
    rw [hinner_a]; simp [b]
  have hc_val : c = 1 / 2 := by dsimp only [c]; rw [hz, stdNormalCDF_zero]
  have hc0 : 0 < c := by linarith [hc_val]
  have hc1 : c < 1 := by linarith [hc_val]
  obtain ⟨hfin, hR0, _, hR_log⟩ := klDiv_crtbpPerturbedDist_bounds
  have hR1 : R < -Real.log (1 - c) := by
    rw [hc_val]; norm_num; rw [← Real.log_inv]; norm_num; exact hR_log
  refine ⟨ha_ne, hR0, hR1, existsUnique_minimizer_variationalRiskBound hc0 hc1 hR0 hR1,
    fun lamStar hlam_pos hmin ↦ ?_⟩
  have hsub : halfspaceAdmissibleSet a b ⊆ keepOutAdmissibleSet r_c crtbpKeepOutRadiusTable := by
    refine halfspaceAdmissibleSet_subset_keepOutAdmissibleSet
      (u := EuclideanSpace.single 0 1) (by simp) ?_
    have hinner_rc : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)), r_c⟫_ℝ =
        μ₀ 0 - (crtbpKeepOutRadiusTable + 1) := by
      rw [inner_sub_right, EuclideanSpace.inner_single_left, inner_smul_right,
        EuclideanSpace.inner_single_left]; simp
    rw [hinner_rc]; dsimp only [b]; linarith
  have hprob_mono : μ_pert.real (collisionBallSet r_c crtbpKeepOutRadiusTable) ≤
      μ_pert.real (halfspaceAdmissibleSet a b)ᶜ :=
    measureReal_mono (Set.compl_subset_compl.mpr hsub)
  have hprob_bound : μ_pert.real (halfspaceAdmissibleSet a b)ᶜ ≤
      variationalRiskBound c R lamStar :=
    prob_compl_halfspace_le_variationalRiskBound μ₀ crtbpInitialCov_posDef ha_ne b hlam_pos hfin
  have hval : variationalRiskBound c R lamStar = (1 - c) / (1 - (1 - Real.exp (-lamStar)) * c) :=
    variationalRiskBound_eq_at_critical hc0.le hc1 hlam_pos.ne'
      (variationalRiskAux_eq_of_minimizer hc0 hc1 hR0 hR1 hlam_pos hmin)
  have hu_pos : 0 < 1 - (1 - Real.exp (-lamStar)) * c :=
    one_sub_one_sub_exp_neg_mul_pos_of_lt_one hc0.le hc1 lamStar
  have hlt_one : variationalRiskBound c R lamStar < 1 := by
    rw [hval, div_lt_one hu_pos]
    have hmul_pos : 0 < c * Real.exp (-lamStar) := mul_pos hc0 (Real.exp_pos (-lamStar))
    linarith
  exact ⟨hprob_mono, hprob_bound, hlt_one⟩

end CRTBPBenchmark

end Papers.arxiv_2607_16977
