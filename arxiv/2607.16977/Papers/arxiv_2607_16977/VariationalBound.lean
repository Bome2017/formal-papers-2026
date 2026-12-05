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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Variational Upper Bound for Relative Entropy-Bounded Chance Constraints

This module formalizes Sections I-A, II, and III of Trevor N. Wolf and Jay W. McMahon,
*Relative Entropy-Bounded Ambiguous Chance Constraints for Robust Planning in Nonlinear Systems*
(`arXiv:2607.16977`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_16977.meanVector` and `covMatrix_apply_eq_integral`: first two central
  moments on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2607_16977.conservativeDrift`, `linearizedStateCLM`, `linearizedStateMat`,
  `linearizedResidual`, and `affineApproxDrift`: conservative potential-driven drift and its
  first-order affine Taylor linearization.
* `Papers.arxiv_2607_16977.one_sub_le_prob_iff_prob_compl_le` and
  `counterexample_chance_constraint_strict_iff`: exact complement formulation of chance constraints
  and Gaussian boundary counterexample to strict-inequality equivalence.
* `Papers.arxiv_2607_16977.donskerVaradhan_sSup_eq`, `donskerVaradhan_iSup_eq`,
  `donskerVaradhan_tilted_attains`, and `donskerVaradhan_eq_iff_eq_tilted`: Donsker–Varadhan
  variational formula with unique attainment at the exponentially tilted measure.
* `Papers.arxiv_2607_16977.variationalRiskBound`, `prob_compl_le_variationalRiskBound`, and
  `prob_compl_halfspace_le_variationalRiskBound`: variational chance-constraint upper bound and its
  closed-form Gaussian halfspace specialization.
* `Papers.arxiv_2607_16977.existsUnique_minimizer_variationalRiskBound`,
  `tendsto_minimizer_variationalRiskBound_zero`, and
  `tendsto_variationalRiskBound_halfspace_zero_divergence`: unique positive minimizer `λ*` in the
  non-degenerate regime `0 < R < -log (1 - c)`, boundary non-existence when `R = 0` or
  `R ≥ -log (1 - c)`, and recovery of the nominal risk in the zero-divergence limit.

## Source correspondence

* Section I-A (Notation and Definitions): `meanVector`, `covMatrix_apply_eq_integral`.
* Section II (Model Definition and Structural Approximations, Eqs. (2)–(7)): `conservativeDrift`,
  `linearizedStateCLM`, `linearizedStateMat`, `linearizedResidual`, `affineApproxDrift`.
* Section III (Chance Constraint Variational Upper Bound, Eqs. (8)–(14), Theorem 1):
  `one_sub_le_prob_iff_prob_compl_le`, `prob_compl_eq_integral_one_sub_indicator`,
  `donskerVaradhan_sSup_eq`, `variationalRiskBound`, `prob_compl_le_variationalRiskBound`,
  `prob_compl_halfspace_le_variationalRiskBound`, `existsUnique_minimizer_variationalRiskBound`,
  `tendsto_variationalRiskBound_halfspace_zero_divergence`.

## Formalization Notes

* Section III, chance constraint equivalence: `P[x ∈ S] ≥ 1 - ε` is equivalent to
  `P[x ∉ S] ≤ ε` (non-strict), not `P[x ∉ S] < ε` when `P[x ∈ S] = 1 - ε`
  (`counterexample_chance_constraint_strict_iff`).
* Section III, uniqueness of `λ*`: for nominal safe probability `c ∈ (0, 1)`, a positive minimizer
  `λ* > 0` exists and is unique iff `0 < R < -log (1 - c)`; when `R = 0` or `R ≥ -log (1 - c)`,
  no minimizer exists on `(0, ∞)` (`no_minimizer_variationalRiskBound_zero`,
  `no_minimizer_variationalRiskBound_of_ge`, `counterexample_variationalRiskBound_no_minimizer`).
* Section III, small-`λ` expansion prose: `1 - exp (-λ) = λ + O(λ^2)` rather than `1 - exp λ`
  (`hasDerivAt_one_sub_exp_neg`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_16977

/-! ### Section I-A & II: Moments, Conservative Drift, and Affine Linearization -/

section MomentsAndDynamics

variable {ι : Type*} [Fintype ι]

/-- The mean vector `μ = ∫ x, x ∂P` of a measure `P` on `EuclideanSpace ℝ ι`. -/
def meanVector (P : Measure (EuclideanSpace ℝ ι)) : EuclideanSpace ℝ ι :=
  ∫ x, x ∂P

/-- Definitional unfolding of `meanVector`. -/
theorem meanVector_def (P : Measure (EuclideanSpace ℝ ι)) :
    meanVector P = ∫ x, x ∂P :=
  rfl

/-- Coordinatewise identity `(meanVector P) i = ∫ x, x i ∂P` for an integrable vector law. -/
theorem meanVector_apply_eq_integral {P : Measure (EuclideanSpace ℝ ι)}
    (hP : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) P) (i : ι) :
    meanVector P i = ∫ x, x i ∂P := by
  simpa [meanVector] using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hP).symm

/-- Coordinatewise equivalence between `TauCeti.covMatrix P` and the centred outer-product
integral `∫ x, (x - μ) (x - μ)ᵀ ∂P`. -/
theorem covMatrix_apply_eq_integral {P : Measure (EuclideanSpace ℝ ι)}
    (hP : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) P) (i j : ι) :
    TauCeti.covMatrix P i j =
      ∫ x, (x i - meanVector P i) * (x j - meanVector P j) ∂P := by
  rw [TauCeti.covMatrix_apply, covariance, meanVector_apply_eq_integral hP i,
    meanVector_apply_eq_integral hP j]

/-- For a positive-semidefinite multivariate Gaussian law, `meanVector` and `TauCeti.covMatrix`
recover the mean and covariance parameters. -/
theorem meanVector_multivariateGaussian [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    {P_cov : Matrix ι ι ℝ} (hP : P_cov.PosSemidef) :
    meanVector (multivariateGaussian μ P_cov) = μ ∧
      TauCeti.covMatrix (multivariateGaussian μ P_cov) = P_cov :=
  ⟨by simp [meanVector], TauCeti.Probability.covMatrix_multivariateGaussian μ hP⟩

/-- Conservative potential-driven drift on position-velocity phase space
`EuclideanSpace ℝ (ι ⊕ ι)`, combining velocity `v`, negative potential gradient `-∇_r U(r; θ)`,
and affine control input `B u`. -/
def conservativeDrift {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι)) (u : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  EuclideanSpace.sumEquivProd.symm
    ((EuclideanSpace.sumEquivProd x).2,
      -gradient (U θ) (EuclideanSpace.sumEquivProd x).1) + B.toEuclideanLin u

/-- Definitional unfolding of `conservativeDrift`. -/
theorem conservativeDrift_def {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι)) (u : EuclideanSpace ℝ κ) :
    conservativeDrift U B θ x u =
      EuclideanSpace.sumEquivProd.symm
        ((EuclideanSpace.sumEquivProd x).2,
          -gradient (U θ) (EuclideanSpace.sumEquivProd x).1) + B.toEuclideanLin u :=
  rfl

/-- Coordinatewise position-block (`Sum.inl i`) evaluation of `conservativeDrift`. -/
@[simp, grind =]
theorem conservativeDrift_inl {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι)) (u : EuclideanSpace ℝ κ) (i : ι) :
    conservativeDrift U B θ x u (Sum.inl i) =
      x (Sum.inr i) + B.toEuclideanLin u (Sum.inl i) := by
  simp [conservativeDrift]

/-- Coordinatewise velocity-block (`Sum.inr i`) evaluation of `conservativeDrift`. -/
@[simp, grind =]
theorem conservativeDrift_inr {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι)) (u : EuclideanSpace ℝ κ) (i : ι) :
    conservativeDrift U B θ x u (Sum.inr i) =
      -gradient (U θ) (EuclideanSpace.sumEquivProd x).1 i + B.toEuclideanLin u (Sum.inr i) := by
  simp [conservativeDrift]

/-- Position-block (velocity) component of `conservativeDrift`. -/
theorem conservativeDrift_fst {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι)) (u : EuclideanSpace ℝ κ) :
    (EuclideanSpace.sumEquivProd (conservativeDrift U B θ x u)).1 =
      (EuclideanSpace.sumEquivProd x).2 +
        (EuclideanSpace.sumEquivProd (B.toEuclideanLin u)).1 := by
  simp [conservativeDrift]

/-- Velocity-block (acceleration) component of `conservativeDrift`. -/
theorem conservativeDrift_snd {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    (θ : Θ) (x : EuclideanSpace ℝ (ι ⊕ ι)) (u : EuclideanSpace ℝ κ) :
    (EuclideanSpace.sumEquivProd (conservativeDrift U B θ x u)).2 =
      -gradient (U θ) (EuclideanSpace.sumEquivProd x).1 +
        (EuclideanSpace.sumEquivProd (B.toEuclideanLin u)).2 := by
  simp [conservativeDrift]

/-- When the estimated parameter vector `θHat` equals the true parameter `θ`, the approximate
nonlinear model drift coincides with the true conservative drift. -/
theorem conservativeDrift_eq_of_param_eq {Θ κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Θ → EuclideanSpace ℝ ι → ℝ) (B : Matrix (ι ⊕ ι) κ ℝ)
    {θHat θ : Θ} (hθ : θHat = θ) :
    conservativeDrift U B θHat = conservativeDrift U B θ := by
  subst hθ
  rfl

/-- Linearized state Jacobian continuous linear map `A_t = D_x f_t(μ_t, u_t)`. -/
def linearizedStateCLM {n m : Type*}
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  fderiv ℝ (fun x ↦ f x u) μ

/-- Definitional unfolding of `linearizedStateCLM`. -/
theorem linearizedStateCLM_def {n m : Type*}
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    linearizedStateCLM f μ u = fderiv ℝ (fun x ↦ f x u) μ :=
  rfl

/-- Matrix representation `A_t` of `linearizedStateCLM` in the standard orthonormal basis on
`EuclideanSpace ℝ n`. -/
def linearizedStateMat {n m : Type*} [Fintype n] [DecidableEq n]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : Matrix n n ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
    (EuclideanSpace.basisFun n ℝ).toBasis (linearizedStateCLM f μ u)

/-- Definitional unfolding of `linearizedStateMat`. -/
theorem linearizedStateMat_def {n m : Type*} [Fintype n] [DecidableEq n]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    linearizedStateMat f μ u =
      LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
        (EuclideanSpace.basisFun n ℝ).toBasis (linearizedStateCLM f μ u) :=
  rfl

/-- `linearizedStateMat.toEuclideanLin` coincides with the underlying linear map of
`linearizedStateCLM`. -/
theorem linearizedStateMat_toEuclideanLin {n m : Type*} [Fintype n] [DecidableEq n]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    (linearizedStateMat f μ u).toEuclideanLin =
      (linearizedStateCLM f μ u : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, linearizedStateMat, Matrix.toLin_toMatrix]

/-- Affine linearization residual `r_t = f_t(μ_t, u_t) - A_t μ_t - B u_t`. -/
def linearizedResidual {n m : Type*} [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ n :=
  f μ u - linearizedStateCLM f μ u μ - B.toEuclideanLin u

/-- Definitional unfolding of `linearizedResidual`. -/
theorem linearizedResidual_def {n m : Type*} [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    linearizedResidual f B μ u = f μ u - linearizedStateCLM f μ u μ - B.toEuclideanLin u :=
  rfl

/-- First-order affine approximation `f̂_t(x, u) = A_t x + B u + r_t` of the nonlinear drift `f`.
-/
def affineApproxDrift {n m : Type*} [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  linearizedStateCLM f μ u x + B.toEuclideanLin u + linearizedResidual f B μ u

/-- Definitional unfolding of `affineApproxDrift`. -/
theorem affineApproxDrift_def {n m : Type*} [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    affineApproxDrift f B μ u x =
      linearizedStateCLM f μ u x + B.toEuclideanLin u + linearizedResidual f B μ u :=
  rfl

/-- The affine approximation agrees with `f` at the expansion mean `μ`. -/
@[simp]
theorem affineApproxDrift_self {n m : Type*} [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    affineApproxDrift f B μ u μ = f μ u := by
  simp [affineApproxDrift, linearizedResidual]

/-- First-order affine decomposition `f̂_t(x, u) = f_t(μ, u) + A_t (x - μ)`. -/
theorem affineApproxDrift_eq_add_fderiv {n m : Type*} [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    affineApproxDrift f B μ u x = f μ u + linearizedStateCLM f μ u (x - μ) := by
  simp only [affineApproxDrift, linearizedResidual, map_sub]
  abel

/-- First-order Fréchet Taylor tangency: `f(·, u) - affineApproxDrift f B μ u` has zero Fréchet
derivative at `μ` whenever `f(·, u)` is differentiable at `μ`. -/
theorem hasFDerivAt_sub_affineApproxDrift {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n)
    (B : Matrix n m ℝ) (μ : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m)
    (hf : DifferentiableAt ℝ (fun x ↦ f x u) μ) :
    HasFDerivAt (fun x ↦ f x u - affineApproxDrift f B μ u x)
      (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) μ := by
  have := Fintype.ofFinite n
  have hlin : HasFDerivAt (fun x ↦ affineApproxDrift f B μ u x)
      (linearizedStateCLM f μ u) μ := by
    have h1 : HasFDerivAt (fun x ↦ linearizedStateCLM f μ u x) (linearizedStateCLM f μ u) μ :=
      (linearizedStateCLM f μ u).hasFDerivAt
    simpa [affineApproxDrift, add_assoc] using
      h1.add_const (B.toEuclideanLin u + linearizedResidual f B μ u)
  convert hf.hasFDerivAt.sub hlin using 1
  exact (sub_self _).symm

end MomentsAndDynamics

/-! ### Section III: Chance Constraints and Violation Probability -/

section ChanceConstraints

variable {α : Type*} [MeasurableSpace α]

/-- Complement probability identity `P(Sᶜ) = 1 - P(S)` for a measurable set `S`. -/
private lemma prob_compl_eq_one_sub {P : Measure α} [IsProbabilityMeasure P] {S : Set α}
    (hS : MeasurableSet S) :
    P.real Sᶜ = 1 - P.real S := by
  rw [measureReal_compl hS, probReal_univ]

/-- Exact complement form of a chance constraint: `P(S) ≥ 1 - ε` iff `P(Sᶜ) ≤ ε`. -/
theorem one_sub_le_prob_iff_prob_compl_le {P : Measure α} [IsProbabilityMeasure P] {S : Set α}
    (hS : MeasurableSet S) (ε : ℝ) :
    1 - ε ≤ P.real S ↔ P.real Sᶜ ≤ ε := by
  rw [prob_compl_eq_one_sub hS]
  constructor <;> intro h <;> linarith

/-- Strict complement equivalence: `P(S) > 1 - ε` iff `P(Sᶜ) < ε`. -/
theorem one_sub_lt_prob_iff_prob_compl_lt {P : Measure α} [IsProbabilityMeasure P] {S : Set α}
    (hS : MeasurableSet S) (ε : ℝ) :
    1 - ε < P.real S ↔ P.real Sᶜ < ε := by
  rw [prob_compl_eq_one_sub hS]
  constructor <;> intro h <;> linarith

/-- Strict violation bound `P(Sᶜ) < ε` implies the non-strict chance constraint `P(S) ≥ 1 - ε`.
-/
theorem one_sub_le_prob_of_prob_compl_lt {P : Measure α} [IsProbabilityMeasure P] {S : Set α}
    (hS : MeasurableSet S) {ε : ℝ} (h : P.real Sᶜ < ε) :
    1 - ε ≤ P.real S :=
  (one_sub_le_prob_iff_prob_compl_le hS ε).2 h.le

/-- Counterexample showing that `P(S) ≥ 1 - ε` does not imply the strict inequality `P(Sᶜ) < ε`,
even for a standard continuous Gaussian distribution `N(0, 1)` on the halfline `(-∞, 0]` with
`ε = 1 / 2`. -/
theorem counterexample_chance_constraint_strict_iff :
    let P := gaussianReal 0 1
    let S : Set ℝ := Set.Iic 0
    let ε : ℝ := 1 / 2
    1 - ε ≤ P.real S ∧ ¬ (P.real Sᶜ < ε) := by
  dsimp only
  have hS : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hSc : (gaussianReal 0 1).real (Set.Iic 0)ᶜ = 1 / 2 := by
    rw [prob_compl_eq_one_sub measurableSet_Iic, hS]
    norm_num
  rw [hS, hSc]
  norm_num

/-- Indicator expectation form of the violation probability:
`P(Sᶜ) = ∫ x, (1 - 1_S(x)) ∂P`. -/
theorem prob_compl_eq_integral_one_sub_indicator {P : Measure α} [IsProbabilityMeasure P]
    {S : Set α} (hS : MeasurableSet S) :
    P.real Sᶜ = ∫ x, (1 - S.indicator (1 : α → ℝ) x) ∂P := by
  have h1 : (fun x ↦ 1 - S.indicator (1 : α → ℝ) x) =
      fun x ↦ (1 : ℝ) - S.indicator (fun _ ↦ (1 : ℝ)) x := rfl
  rw [h1, integral_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hS),
    integral_const, probReal_univ, one_smul, integral_indicator hS, setIntegral_const,
    smul_eq_mul, mul_one, prob_compl_eq_one_sub hS]

end ChanceConstraints

/-! ### Section III: Donsker–Varadhan Variational Formula (Theorem 1) -/

section DonskerVaradhan

variable {α : Type*} [MeasurableSpace α]

/-- Objective functional `-λ⁻¹ R(P ‖ Q) + E_P[g]` in the Donsker–Varadhan variational formula
for finite-KL measures. -/
def donskerVaradhanObjective (Q : Measure α) (g : α → ℝ) (lam : ℝ) (P : Measure α) : ℝ :=
  -lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P

/-- Definitional unfolding of `donskerVaradhanObjective`. -/
theorem donskerVaradhanObjective_def (Q : Measure α) (g : α → ℝ) (lam : ℝ) (P : Measure α) :
    donskerVaradhanObjective Q g lam P = -lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P :=
  rfl

/-- A bounded measurable function `g` is `P`-integrable for any finite measure `P`, and
`exp (lam * g)` is `Q`-integrable for any finite measure `Q`. -/
private lemma integrable_and_exp_mul_integrable {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {g : α → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (lam : ℝ) :
    Integrable g P ∧ Integrable (fun x ↦ Real.exp (lam * g x)) Q := by
  refine ⟨.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM), ?_⟩
  refine .of_bound (measurable_const.mul hg).exp.aestronglyMeasurable (Real.exp (|lam| * M))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg lam)

/-- Pointwise Donsker–Varadhan inequality for bounded measurable `g` and `λ > 0`:
`-λ⁻¹ R(P ‖ Q) + E_P[g] ≤ λ⁻¹ log E_Q[exp (λ g)]` whenever `klDiv P Q ≠ ∞`. -/
theorem donskerVaradhan_le {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam) (hkl : klDiv P Q ≠ ∞) :
    donskerVaradhanObjective Q g lam P ≤
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) := by
  obtain ⟨hgP, hexpQ⟩ := integrable_and_exp_mul_integrable (P := P) (Q := Q) hg hM lam
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := P) (ν := Q) (hgP.const_mul lam) hexpQ
  have hreal : ∫ x, lam * g x ∂P - Real.log (∫ x, Real.exp (lam * g x) ∂Q) ≤
      (klDiv P Q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hkl).1 hdv
  rw [integral_const_mul] at hreal
  rw [donskerVaradhanObjective]
  have hmul : lam * (-lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P) ≤
      Real.log (∫ x, Real.exp (lam * g x) ∂Q) := by
    calc lam * (-lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P)
        = lam * ∫ x, g x ∂P - (klDiv P Q).toReal := by
          field_simp [hlam.ne']
          ring
      _ ≤ Real.log (∫ x, Real.exp (lam * g x) ∂Q) := by linarith
  calc -lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P
      = lam⁻¹ * (lam * (-lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    _ ≤ lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hlam.le)

/-- Expectation upper bound form of Donsker–Varadhan:
`E_P[g] ≤ λ⁻¹ (log E_Q[exp (λ g)] + R(P ‖ Q))` whenever `klDiv P Q ≠ ∞` and `λ > 0`. -/
theorem integral_le_inv_mul_log_integral_exp_add_klDiv {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : α → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {lam : ℝ} (hlam : 0 < lam) (hkl : klDiv P Q ≠ ∞) :
    ∫ x, g x ∂P ≤
      lam⁻¹ * (Real.log (∫ x, Real.exp (lam * g x) ∂Q) + (klDiv P Q).toReal) := by
  have h := donskerVaradhan_le hg hM hlam hkl
  rw [donskerVaradhanObjective] at h
  linarith [show lam⁻¹ * (Real.log (∫ x, Real.exp (lam * g x) ∂Q) + (klDiv P Q).toReal) =
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) + lam⁻¹ * (klDiv P Q).toReal by ring]

/-- The exponentially tilted measure `Q.tilted (lam * ·)` is a probability measure when `Q` is a
probability measure and `g` is bounded and measurable. -/
theorem tiltedMeasure_isProbabilityMeasure (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (lam : ℝ) :
    IsProbabilityMeasure (Q.tilted (fun x ↦ lam * g x)) :=
  isProbabilityMeasure_tilted
    (integrable_and_exp_mul_integrable (P := Q) (Q := Q) hg hM lam).2

/-- The relative entropy of the exponentially tilted measure `Q.tilted (lam * g)` with respect to
`Q` is finite and equals `λ E_{P*}[g] - log E_Q[exp (λ g)]`. -/
theorem klDiv_tilted_ne_top_and_toReal {Q : Measure α} [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (lam : ℝ) :
    let Pstar := Q.tilted (fun x ↦ lam * g x)
    klDiv Pstar Q ≠ ∞ ∧
      (klDiv Pstar Q).toReal =
        lam * ∫ x, g x ∂Pstar - Real.log (∫ x, Real.exp (lam * g x) ∂Q) := by
  intro Pstar
  have hexpQ := (integrable_and_exp_mul_integrable (P := Q) (Q := Q) hg hM lam).2
  have hPstar_prob : IsProbabilityMeasure Pstar := tiltedMeasure_isProbabilityMeasure Q hg hM lam
  have hgP := (integrable_and_exp_mul_integrable (P := Pstar) (Q := Q) hg hM lam).1
  have hac : Pstar ≪ Q := tilted_absolutelyContinuous Q _
  have hllr_ae : llr Pstar Q =ᵐ[Pstar]
      fun x ↦ lam * g x - Real.log (∫ y, Real.exp (lam * g y) ∂Q) := by
    have hlog := hac.ae_le (log_rnDeriv_tilted_left_self (μ := Q) hexpQ)
    filter_upwards [hlog] with x hx
    exact hx
  have hllr_int : Integrable (llr Pstar Q) Pstar := by
    rw [integrable_congr hllr_ae]
    exact (hgP.const_mul lam).sub (integrable_const _)
  have hne : klDiv Pstar Q ≠ ∞ := klDiv_ne_top hac hllr_int
  refine ⟨hne, ?_⟩
  rw [toReal_klDiv hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_ae, integral_sub (hgP.const_mul lam) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The exponentially tilted measure `Q.tilted (lam * g)` attains the Donsker–Varadhan
supremum. -/
theorem donskerVaradhan_tilted_attains {Q : Measure α} [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam) :
    donskerVaradhanObjective Q g lam (Q.tilted (fun x ↦ lam * g x)) =
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) := by
  have hPstar_prob : IsProbabilityMeasure (Q.tilted (fun x ↦ lam * g x)) :=
    tiltedMeasure_isProbabilityMeasure Q hg hM lam
  obtain ⟨_, htoReal⟩ := klDiv_tilted_ne_top_and_toReal (Q := Q) hg hM lam
  rw [donskerVaradhanObjective, htoReal]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- Uniqueness of the Donsker–Varadhan maximizer: among probability measures with finite relative
entropy to `Q`, the supremum is attained if and only if `P = Q.tilted (lam * g)`. -/
theorem donskerVaradhan_eq_iff_eq_tilted {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam) (hkl : klDiv P Q ≠ ∞) :
    donskerVaradhanObjective Q g lam P =
        lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) ↔
      P = Q.tilted (fun x ↦ lam * g x) := by
  set Z := ∫ x, Real.exp (lam * g x) ∂Q
  have hexpQ := (integrable_and_exp_mul_integrable (P := Q) (Q := Q) hg hM lam).2
  have hgP := (integrable_and_exp_mul_integrable (P := P) (Q := Q) hg hM lam).1
  have hZ : 0 < Z := integral_exp_pos hexpQ
  set f : α → ℝ := fun x ↦ lam * g x - Real.log Z
  have hfP : Integrable f P := (hgP.const_mul lam).sub (integrable_const _)
  have hexpf : (fun x ↦ Real.exp (f x)) = fun x ↦ Real.exp (lam * g x) / Z := by
    ext x
    rw [Real.exp_sub, Real.exp_log hZ]
  have heffQ : Integrable (Set.univ.indicator fun x ↦ Real.exp (f x)) Q := by
    rw [Set.indicator_univ, hexpf]
    exact hexpQ.div_const Z
  have hint_exp : ∫ x, (Set.univ.indicator (fun x ↦ Real.exp (f x)) x - 1) ∂Q = 0 := by
    simp only [Set.indicator_univ, hexpf]
    rw [integral_sub (hexpQ.div_const Z) (integrable_const 1), integral_div,
      div_self hZ.ne', integral_const, probReal_univ, one_smul, sub_self]
  have hobj : ∫ x, f x ∂P - ∫ x, (Set.univ.indicator (fun x ↦ Real.exp (f x)) x - 1) ∂Q =
      lam * ∫ x, g x ∂P - Real.log Z := by
    rw [hint_exp, sub_zero, integral_sub (hgP.const_mul lam) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have heq_iff := TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
    (μ := P) (ν := Q) (s := Set.univ) (ae_of_all _ Set.mem_univ) hfP heffQ hkl
  have htilted_eq : Q.withDensity (fun x ↦ ENNReal.ofReal (Set.univ.indicator
      (fun x ↦ Real.exp (f x)) x)) = Q.tilted (fun x ↦ lam * g x) := by
    simp only [Set.indicator_univ, hexpf, Measure.tilted]
    rfl
  rw [htilted_eq, hobj] at heq_iff
  rw [← heq_iff, donskerVaradhanObjective]
  have hne : lam ≠ 0 := hlam.ne'
  constructor <;> intro h
  · have h' := congrArg (fun t ↦ lam * t) h
    have h'' : lam * (-lam⁻¹ * (klDiv P Q).toReal + ∫ x, g x ∂P) =
        lam * (lam⁻¹ * Real.log Z) := h'
    field_simp [hne] at h''
    linarith
  · rw [← h]
    field_simp [hne]
    ring

/-- Donsker–Varadhan variational formula (`sSup` over finite-KL probability measures): for any
probability measure `Q`, bounded measurable `g`, and `λ > 0`, the scaled cumulant generating
function equals the supremum of `-λ⁻¹ R(P ‖ Q) + E_P[g]` over all probability measures `P` with
`klDiv P Q ≠ ∞`. -/
theorem donskerVaradhan_sSup_eq {Q : Measure α} [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam) :
    let S_Q : Set (ProbabilityMeasure α) := {P | klDiv (P : Measure α) Q ≠ ∞}
    S_Q.Nonempty ∧
      BddAbove (donskerVaradhanObjective Q g lam ∘ (Subtype.val : ProbabilityMeasure α → Measure α)
        '' S_Q) ∧
      lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) =
        sSup (donskerVaradhanObjective Q g lam ∘ (Subtype.val : ProbabilityMeasure α → Measure α)
          '' S_Q) := by
  intro S_Q
  let Qprob : ProbabilityMeasure α := ⟨Q, inferInstance⟩
  have hQ_mem : Qprob ∈ S_Q := by
    change klDiv Q Q ≠ ∞
    simp
  have hne : S_Q.Nonempty := ⟨Qprob, hQ_mem⟩
  have hbdd : BddAbove (donskerVaradhanObjective Q g lam ∘
      (Subtype.val : ProbabilityMeasure α → Measure α) '' S_Q) := by
    refine ⟨lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact @donskerVaradhan_le _ _ (P : Measure α) Q P.prop _ _ hg _ hM _ hlam hP
  refine ⟨hne, hbdd, le_antisymm ?_ ?_⟩
  · have hPstar_prob : IsProbabilityMeasure (Q.tilted (fun x ↦ lam * g x)) :=
      tiltedMeasure_isProbabilityMeasure Q hg hM lam
    let Pstar : ProbabilityMeasure α := ⟨Q.tilted (fun x ↦ lam * g x), hPstar_prob⟩
    have hPstar_mem : Pstar ∈ S_Q := (klDiv_tilted_ne_top_and_toReal hg hM lam).1
    rw [← donskerVaradhan_tilted_attains hg hM hlam]
    exact le_csSup hbdd ⟨Pstar, hPstar_mem, rfl⟩
  · exact csSup_le (hne.image _) (by
      rintro _ ⟨P, hP, rfl⟩
      exact @donskerVaradhan_le _ _ (P : Measure α) Q P.prop _ _ hg _ hM _ hlam hP)

/-- Donsker–Varadhan variational formula (`iSup` over the nonempty subtype of finite-KL
probability measures): for any probability measure `Q`, bounded measurable `g`, and `λ > 0`, the
scaled cumulant generating function equals the supremum of `-λ⁻¹ R(P ‖ Q) + E_P[g]` over finite-KL
probability measures. -/
theorem donskerVaradhan_iSup_eq {Q : Measure α} [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam) :
    lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) =
      ⨆ P : {P : ProbabilityMeasure α // klDiv (P : Measure α) Q ≠ ∞},
        donskerVaradhanObjective Q g lam (P.1 : Measure α) := by
  have hPstar_prob : IsProbabilityMeasure (Q.tilted (fun x ↦ lam * g x)) :=
    tiltedMeasure_isProbabilityMeasure Q hg hM lam
  let Pstar : {P : ProbabilityMeasure α // klDiv (P : Measure α) Q ≠ ∞} :=
    ⟨⟨Q.tilted (fun x ↦ lam * g x), hPstar_prob⟩,
      (klDiv_tilted_ne_top_and_toReal hg hM lam).1⟩
  have hbdd : BddAbove (Set.range fun
      P : {P : ProbabilityMeasure α // klDiv (P : Measure α) Q ≠ ∞} ↦
        donskerVaradhanObjective Q g lam (P.1 : Measure α)) := by
    refine ⟨lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q), ?_⟩
    rintro _ ⟨P, rfl⟩
    exact donskerVaradhan_le hg hM hlam P.2
  refine le_antisymm ?_ ?_
  · rw [← donskerVaradhan_tilted_attains hg hM hlam, iSup]
    exact le_csSup hbdd ⟨Pstar, rfl⟩
  · rw [iSup]
    exact csSup_le ⟨_, Pstar, rfl⟩ (by
      rintro _ ⟨P, rfl⟩
      exact donskerVaradhan_le hg hM hlam P.2)

/-- Donsker–Varadhan variational formula (`EReal` formulation over all probability measures `P`,
assigning `⊥` when `klDiv P Q = ∞`). -/
theorem donskerVaradhan_ereal_iSup_eq {Q : Measure α} [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam) :
    ((lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) : ℝ) : EReal) =
      ⨆ P : ProbabilityMeasure α,
        if klDiv (P : Measure α) Q = ∞ then ⊥
        else (donskerVaradhanObjective Q g lam (P : Measure α) : EReal) := by
  have hPstar_prob : IsProbabilityMeasure (Q.tilted (fun x ↦ lam * g x)) :=
    tiltedMeasure_isProbabilityMeasure Q hg hM lam
  let Pstar : ProbabilityMeasure α := ⟨Q.tilted (fun x ↦ lam * g x), hPstar_prob⟩
  have hPstar_ne : klDiv (Pstar : Measure α) Q ≠ ∞ :=
    (klDiv_tilted_ne_top_and_toReal hg hM lam).1
  refine le_antisymm ?_ (iSup_le fun P ↦ ?_)
  · refine le_trans ?_ (le_iSup (fun P : ProbabilityMeasure α ↦
        if klDiv (P : Measure α) Q = ∞ then (⊥ : EReal)
        else (donskerVaradhanObjective Q g lam (P : Measure α) : EReal)) Pstar)
    rw [ite_eq_right hPstar_ne, EReal.coe_le_coe_iff]
    change lam⁻¹ * Real.log (∫ x, Real.exp (lam * g x) ∂Q) ≤
      donskerVaradhanObjective Q g lam (Q.tilted (fun x ↦ lam * g x))
    rw [donskerVaradhan_tilted_attains hg hM hlam]
  · by_cases hkl : klDiv (P : Measure α) Q = ∞
    · simp [hkl]
    · rw [ite_eq_right hkl, EReal.coe_le_coe_iff]
      exact donskerVaradhan_le hg hM hlam hkl

/-- Sharpness witness for the finite-KL restriction in real-valued `donskerVaradhanObjective`
(where `ENNReal.toReal ∞ = 0`): taking `P` and `Q` to be the Lebesgue-absolutely-continuous
uniform distributions on `[0, 1]` and `[2, 3]` respectively, with `g = 1_{[0, 1]}` and `λ = 1`,
gives `klDiv P Q = ∞` and `donskerVaradhanObjective Q g 1 P = 1 > 0 = log E_Q[exp g]`. -/
theorem counterexample_dv_unrestricted_toReal_klDiv :
    let P : Measure ℝ := volume.withDensity ((Set.Icc (0 : ℝ) 1).indicator 1)
    let Q : Measure ℝ := volume.withDensity ((Set.Icc (2 : ℝ) 3).indicator 1)
    let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ volume ∧ Q ≪ volume ∧ Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      klDiv P Q = ∞ ∧
      Real.log (∫ x, Real.exp (1 * g x) ∂Q) < donskerVaradhanObjective Q g 1 P := by
  intro P Q g
  have hP_ac : P ≪ volume := withDensity_absolutelyContinuous _ _
  have hQ_ac : Q ≪ volume := withDensity_absolutelyContinuous _ _
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      show (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) =
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    norm_num
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      show (Set.Icc (2 : ℝ) 3).indicator (1 : ℝ → ℝ≥0∞) =
        (Set.Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    norm_num
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hx]
  have hnot_ac : ¬ P ≪ Q := by
    intro hac
    have hQ0 : Q (Set.Icc (0 : ℝ) 1) = 0 := by
      rw [withDensity_apply _ measurableSet_Icc]
      refine setLIntegral_eq_zero measurableSet_Icc fun x hx ↦ ?_
      by_cases hx2 : x ∈ Set.Icc (2 : ℝ) 3
      · exfalso; linarith [hx.2, hx2.1]
      · simp [hx2]
    have hP1 : P (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [withDensity_apply _ measurableSet_Icc,
        show (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
        setLIntegral_indicator measurableSet_Icc, Set.inter_self,
        setLIntegral_const, Real.volume_Icc]
      norm_num
    have hP0 := hac hQ0
    rw [hP1] at hP0
    exact one_ne_zero hP0
  have hkl : klDiv P Q = ∞ := klDiv_of_not_ac hnot_ac
  have hint_P : ∫ x, g x ∂P = 1 := by
    have hae : g =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      change ∀ᵐ x ∂volume.withDensity ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞))),
        g x = 1
      rw [ae_withDensity_iff (measurable_const.indicator measurableSet_Icc)]
      filter_upwards with x hx
      by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1
      · simp [g, hx1]
      · exfalso; exact hx (by simp [hx1])
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hint_Q : ∫ x, Real.exp (1 * g x) ∂Q = 1 := by
    have hae : (fun x ↦ Real.exp (1 * g x)) =ᵐ[Q] fun _ ↦ (1 : ℝ) := by
      change ∀ᵐ x ∂volume.withDensity ((Set.Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ≥0∞))),
        Real.exp (1 * g x) = 1
      rw [ae_withDensity_iff (measurable_const.indicator measurableSet_Icc)]
      filter_upwards with x hx
      by_cases hx2 : x ∈ Set.Icc (2 : ℝ) 3
      · have hx1 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2, hx2.1]
        simp [g, hx1]
      · exfalso; exact hx (by simp [hx2])
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨hP_prob, hQ_prob, hP_ac, hQ_ac, hg_meas, hg_bd, hkl, ?_⟩
  rw [donskerVaradhanObjective, hkl, ENNReal.toReal_top, mul_zero, zero_add, hint_P, hint_Q,
    Real.log_one]
  norm_num

end DonskerVaradhan

/-! ### Section III: Variational Chance Constraint Bound and Gaussian Halfspace Specialization -/

section VariationalUpperBound

/-- Variational upper bound function
`1 + λ⁻¹ (log (1 - (1 - e^{-λ}) c) + R)`
on the violation probability, where `c = Q(S)` is the nominal safe probability, `R` is the
relative entropy bound, and `λ > 0` is the inverse temperature tuning parameter. -/
def variationalRiskBound (c R lam : ℝ) : ℝ :=
  1 + lam⁻¹ * (Real.log (1 - (1 - Real.exp (-lam)) * c) + R)

/-- Definitional unfolding of `variationalRiskBound`. -/
theorem variationalRiskBound_def (c R lam : ℝ) :
    variationalRiskBound c R lam =
      1 + lam⁻¹ * (Real.log (1 - (1 - Real.exp (-lam)) * c) + R) :=
  rfl

/-- Positivity of `1 - (1 - exp (-λ)) c` for `c ≤ 1` and `λ ≥ 0`. -/
theorem one_sub_one_sub_exp_neg_mul_pos {c lam : ℝ} (hc : c ≤ 1) (hlam : 0 ≤ lam) :
    0 < 1 - (1 - Real.exp (-lam)) * c := by
  have hexp_pos : 0 < Real.exp (-lam) := Real.exp_pos _
  have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hlam)
  have h1 : 0 ≤ 1 - Real.exp (-lam) := sub_nonneg.2 hexp_le
  have h2 : (1 - Real.exp (-lam)) * c ≤ (1 - Real.exp (-lam)) * 1 :=
    mul_le_mul_of_nonneg_left hc h1
  linarith

/-- Positivity of `1 - (1 - exp (-λ)) c = (1 - c) + c exp (-λ)` for `c ∈ [0, 1)` and any real
`λ`. -/
theorem one_sub_one_sub_exp_neg_mul_pos_of_lt_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (lam : ℝ) : 0 < 1 - (1 - Real.exp (-lam)) * c := by
  have hrewrite : 1 - (1 - Real.exp (-lam)) * c = (1 - c) + c * Real.exp (-lam) := by ring
  rw [hrewrite]
  have h1 : 0 < 1 - c := sub_pos.2 hc1
  have h2 : 0 ≤ c * Real.exp (-lam) := mul_nonneg hc0 (Real.exp_pos _).le
  linarith

/-- Closed-form exponential moment of the violation indicator `1 - 1_S` under a probability
measure `Q`. -/
theorem integral_exp_mul_one_sub_indicator {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {S : Set α} (hS : MeasurableSet S) (lam : ℝ) :
    ∫ x, Real.exp (lam * (1 - S.indicator (1 : α → ℝ) x)) ∂Q =
      Real.exp lam * (1 - (1 - Real.exp (-lam)) * Q.real S) := by
  have hpt : (fun x ↦ Real.exp (lam * (1 - S.indicator (1 : α → ℝ) x))) =
      fun x ↦ Real.exp lam - (Real.exp lam - 1) * S.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hpt,
    integral_sub (integrable_const _) (((integrable_const (1 : ℝ)).indicator hS).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator hS,
    setIntegral_const, smul_eq_mul, mul_one]
  have hexp : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(Q.real S) * hexp

/-- Logarithm of the exponential moment of `1 - 1_S` for `λ ≥ 0`. -/
theorem log_integral_exp_mul_one_sub_indicator {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {S : Set α} (hS : MeasurableSet S)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.log (∫ x, Real.exp (lam * (1 - S.indicator (1 : α → ℝ) x)) ∂Q) =
      lam + Real.log (1 - (1 - Real.exp (-lam)) * Q.real S) := by
  have hQle : Q.real S ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top (measure_mono (Set.subset_univ S) |>.trans_eq
        measure_univ)
  rw [integral_exp_mul_one_sub_indicator hS lam,
    Real.log_mul (Real.exp_pos _).ne'
      (one_sub_one_sub_exp_neg_mul_pos hQle hlam).ne',
    Real.log_exp]

/-- Variational chance constraint upper bound (exact KL form):
for `0 < λ` and `klDiv P Q ≠ ∞`,
`P(Sᶜ) ≤ variationalRiskBound (Q.real S) (klDiv P Q).toReal λ`. -/
theorem prob_compl_le_variationalRiskBound {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set α} (hS : MeasurableSet S) {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv P Q ≠ ∞) :
    P.real Sᶜ ≤ variationalRiskBound (Q.real S) (klDiv P Q).toReal lam := by
  let g : α → ℝ := fun x ↦ 1 - S.indicator (1 : α → ℝ) x
  have hg : Measurable g := measurable_const.sub (measurable_const.indicator hS)
  have hM : ∀ x, |g x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hdv := integral_le_inv_mul_log_integral_exp_add_klDiv (P := P) (Q := Q) hg hM hlam hkl
  rw [← prob_compl_eq_integral_one_sub_indicator hS,
    log_integral_exp_mul_one_sub_indicator hS hlam.le] at hdv
  have heq : lam⁻¹ * (lam + Real.log (1 - (1 - Real.exp (-lam)) * Q.real S) +
      (klDiv P Q).toReal) = variationalRiskBound (Q.real S) (klDiv P Q).toReal lam := by
    rw [variationalRiskBound, add_assoc, mul_add, inv_mul_cancel₀ hlam.ne']
  exact hdv.trans_eq heq

/-- Variational chance constraint upper bound under a relative entropy budget `klDiv P Q ≤ R`. -/
theorem prob_compl_le_variationalRiskBound_of_le {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set α} (hS : MeasurableSet S) {lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hkl : klDiv P Q ≤ ENNReal.ofReal R) :
    P.real Sᶜ ≤ variationalRiskBound (Q.real S) R lam := by
  have hne : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have htoReal : (klDiv P Q).toReal ≤ R := ENNReal.toReal_le_of_le_ofReal hR hkl
  have h1 := prob_compl_le_variationalRiskBound hS hlam hne
  have h2 : variationalRiskBound (Q.real S) (klDiv P Q).toReal lam ≤
      variationalRiskBound (Q.real S) R lam := by
    rw [variationalRiskBound, variationalRiskBound]
    gcongr
  exact h1.trans h2

/-- Halfspace admissible set `S = {x | ⟪a, x⟫ ≤ b}` in `EuclideanSpace ℝ ι`. -/
def halfspaceAdmissibleSet {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) (b : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ⟪a, x⟫ ≤ b}

/-- Definitional unfolding of `halfspaceAdmissibleSet`. -/
theorem halfspaceAdmissibleSet_def {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) (b : ℝ) :
    halfspaceAdmissibleSet a b = {x | ⟪a, x⟫ ≤ b} :=
  rfl

/-- Membership characterization of `halfspaceAdmissibleSet`. -/
@[simp, grind =]
theorem mem_halfspaceAdmissibleSet_iff {ι : Type*} [Fintype ι]
    {a x : EuclideanSpace ℝ ι} {b : ℝ} :
    x ∈ halfspaceAdmissibleSet a b ↔ ⟪a, x⟫_ℝ ≤ b :=
  Iff.rfl

/-- Standard normal cumulative distribution function `Φ(z) = P_{Z ~ N(0, 1)}[Z ≤ z]`. -/
def stdNormalCDF (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- Definitional unfolding of `stdNormalCDF`. -/
theorem stdNormalCDF_def (z : ℝ) :
    stdNormalCDF z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z :=
  rfl

/-- The standard normal cumulative distribution function takes the value `1 / 2` at `0`. -/
@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- The standard normal cumulative distribution function is strictly positive everywhere. -/
theorem stdNormalCDF_pos (z : ℝ) : 0 < stdNormalCDF z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- The standard normal cumulative distribution function is strictly less than `1` everywhere. -/
theorem stdNormalCDF_lt_one (z : ℝ) : stdNormalCDF z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-- The standard normal cumulative distribution function is strictly increasing. -/
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Halfspace admissible sets are Borel measurable. -/
theorem measurableSet_halfspaceAdmissibleSet {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) (b : ℝ) :
    MeasurableSet (halfspaceAdmissibleSet a b) :=
  measurableSet_Iic.preimage (innerSL ℝ a).continuous.measurable

/-- A positive definite matrix `P_cov` satisfies `0 < ⟪a, P_cov.toEuclideanLin a⟫` for every
nonzero `a`. -/
theorem posDef_inner_toEuclideanLin_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P_cov : Matrix ι ι ℝ} (hP : P_cov.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    0 < ⟪a, P_cov.toEuclideanLin a⟫ := by
  have ha' : a.ofLp ≠ 0 := fun h ↦ ha ((WithLp.equiv 2 (ι → ℝ)).injective h)
  have hinner : ⟪a, P_cov.toEuclideanLin a⟫ = a.ofLp ⬝ᵥ P_cov.mulVec a.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  rw [hinner]
  exact hP.dotProduct_mulVec_pos ha'

/-- Exact Gaussian probability of a linear halfspace `{x | ⟪a, x⟫ ≤ b}` under
`N(μ, P_cov)` whenever `0 < ⟪a, P_cov.toEuclideanLin a⟫`. -/
theorem multivariateGaussian_real_halfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {P_cov : Matrix ι ι ℝ} (hP : P_cov.PosSemidef)
    (a : EuclideanSpace ℝ ι) (ha : 0 < ⟪a, P_cov.toEuclideanLin a⟫) (b : ℝ) :
    (multivariateGaussian μ P_cov).real (halfspaceAdmissibleSet a b) =
      stdNormalCDF ((b - ⟪a, μ⟫) / Real.sqrt ⟪a, P_cov.toEuclideanLin a⟫) := by
  set ν := multivariateGaussian μ P_cov
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ a
  have hpre : halfspaceAdmissibleSet a b = L ⁻¹' Set.Iic b := rfl
  rw [hpre, ← map_measureReal_apply L.continuous.measurable measurableSet_Iic,
    IsGaussian.map_eq_gaussianReal L, ← cdf_eq_real]
  have hmean : ν[L] = ⟪a, μ⟫ := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian]
    rfl
  have hvar : Var[L; ν] = ⟪a, P_cov.toEuclideanLin a⟫ := by
    rw [← covariance_self L.continuous.aemeasurable]
    change cov[fun u ↦ ⟪a, u⟫, fun u ↦ ⟪a, u⟫; ν] = ⟪a, P_cov.toEuclideanLin a⟫
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      TauCeti.covarianceBilin_eq_covMatrix ν IsGaussian.memLp_two_id a a,
      TauCeti.Probability.covMatrix_multivariateGaussian μ hP]
  have hv_ne : (Var[L; ν]).toNNReal ≠ 0 := by
    rw [hvar]
    exact ne_of_gt (Real.toNNReal_pos.2 ha)
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv_ne, hmean, hvar,
    Real.coe_toNNReal _ ha.le]
  rfl

/-- Exact Gaussian probability of a linear halfspace `{x | ⟪a, x⟫ ≤ b}` under `N(μ, P_cov)` for
positive definite `P_cov` and `a ≠ 0`. -/
theorem multivariateGaussian_real_halfspace_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {P_cov : Matrix ι ι ℝ} (hP : P_cov.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b : ℝ) :
    (multivariateGaussian μ P_cov).real (halfspaceAdmissibleSet a b) =
      stdNormalCDF ((b - ⟪a, μ⟫) / Real.sqrt ⟪a, P_cov.toEuclideanLin a⟫) :=
  multivariateGaussian_real_halfspace μ hP.posSemidef a (posDef_inner_toEuclideanLin_pos hP ha) b

/-- Gaussian halfspace specialization of the variational chance constraint upper bound:
`P(Sᶜ) ≤ variationalRiskBound (Φ ((b - ⟪a, μ⟫) / √⟪a, P_cov a⟫)) (klDiv P N(μ, P_cov)).toReal λ`.
-/
theorem prob_compl_halfspace_le_variationalRiskBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (μ : EuclideanSpace ℝ ι) {P_cov : Matrix ι ι ℝ} (hP : P_cov.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hkl : klDiv P (multivariateGaussian μ P_cov) ≠ ∞) :
    P.real (halfspaceAdmissibleSet a b)ᶜ ≤
      variationalRiskBound
        (stdNormalCDF ((b - ⟪a, μ⟫) / Real.sqrt ⟪a, P_cov.toEuclideanLin a⟫))
        (klDiv P (multivariateGaussian μ P_cov)).toReal lam := by
  have h := prob_compl_le_variationalRiskBound (P := P) (Q := multivariateGaussian μ P_cov)
    (measurableSet_halfspaceAdmissibleSet a b) hlam hkl
  rwa [multivariateGaussian_real_halfspace_posDef μ hP ha b] at h

/-- Gaussian halfspace variational bound under a relative entropy budget `klDiv P N(μ, P_cov) ≤ R`.
-/
theorem prob_compl_halfspace_le_variationalRiskBound_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (μ : EuclideanSpace ℝ ι) {P_cov : Matrix ι ι ℝ} (hP : P_cov.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b : ℝ) {lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hkl : klDiv P (multivariateGaussian μ P_cov) ≤ ENNReal.ofReal R) :
    P.real (halfspaceAdmissibleSet a b)ᶜ ≤
      variationalRiskBound
        (stdNormalCDF ((b - ⟪a, μ⟫) / Real.sqrt ⟪a, P_cov.toEuclideanLin a⟫)) R lam := by
  have h := prob_compl_le_variationalRiskBound_of_le (P := P) (Q := multivariateGaussian μ P_cov)
    (measurableSet_halfspaceAdmissibleSet a b) hlam hR hkl
  rwa [multivariateGaussian_real_halfspace_posDef μ hP ha b] at h

end VariationalUpperBound

/-! ### Section III: Minimizer `λ*`, Boundary Degeneracies, and Zero-Divergence Limit -/

section MinimizerAndLimit

/-- Auxiliary function `g₀(c, λ) = -λ c e^{-λ} / u(c, λ) - log u(c, λ)` governing the numerator
of `d/dλ variationalRiskBound c R λ = (g₀(c, λ) - R) / λ²`, where
`u(c, λ) = 1 - (1 - e^{-λ}) c`. -/
def variationalRiskAux (c lam : ℝ) : ℝ :=
  -lam * c * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c) -
    Real.log (1 - (1 - Real.exp (-lam)) * c)

/-- Definitional unfolding of `variationalRiskAux`. -/
theorem variationalRiskAux_def (c lam : ℝ) :
    variationalRiskAux c lam =
      -lam * c * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c) -
        Real.log (1 - (1 - Real.exp (-lam)) * c) :=
  rfl

/-- Value of `variationalRiskAux c 0 = 0`. -/
@[simp]
theorem variationalRiskAux_zero (c : ℝ) : variationalRiskAux c 0 = 0 := by
  simp [variationalRiskAux]

/-- Derivative of `λ ↦ 1 - (1 - exp (-λ)) c` is `λ ↦ -c exp (-λ)`. -/
private lemma hasDerivAt_u (c lam : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - (1 - Real.exp (-x)) * c) (-c * Real.exp (-lam)) lam := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-lam)) lam := by
    simpa using (hasDerivAt_id lam).neg.exp
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) * c) (Real.exp (-lam) * c) lam := by
    simpa using ((hasDerivAt_const lam (1 : ℝ)).sub h1).mul_const c
  convert (hasDerivAt_const lam (1 : ℝ)).sub h2 using 1
  ring

/-- Derivative of `variationalRiskBound c R` on `(0, ∞)` is `(variationalRiskAux c λ - R) / λ²`.
-/
theorem hasDerivAt_variationalRiskBound {c R lam : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : 0 < lam) :
    HasDerivAt (variationalRiskBound c R) ((variationalRiskAux c lam - R) / lam ^ 2) lam := by
  set u := fun x : ℝ ↦ 1 - (1 - Real.exp (-x)) * c
  have hu_pos : 0 < u lam := one_sub_one_sub_exp_neg_mul_pos_of_lt_one hc0 hc1 lam
  have hlog : HasDerivAt (fun x ↦ Real.log (u x) + R) (-c * Real.exp (-lam) / u lam) lam := by
    have hl := (hasDerivAt_u c lam).log hu_pos.ne'
    simpa [div_eq_mul_inv] using hl.add_const R
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1 / lam ^ 2) lam := by
    convert (hasDerivAt_id lam).inv hlam.ne' using 1
    · rfl
    · rfl
  have hprod := hinv.mul hlog
  have hderiv : (-1 / lam ^ 2) * (Real.log (u lam) + R) +
      lam⁻¹ * (-c * Real.exp (-lam) / u lam) =
      (variationalRiskAux c lam - R) / lam ^ 2 := by
    rw [variationalRiskAux]
    dsimp only [u]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hu_ne : 1 - (1 - Real.exp (-lam)) * c ≠ 0 := hu_pos.ne'
    have hu_ne' : 1 - c + c * Real.exp (-lam) ≠ 0 := by
      have : 1 - c + c * Real.exp (-lam) = 1 - (1 - Real.exp (-lam)) * c := by ring
      rwa [this]
    field_simp [hlam_ne, hu_ne, hu_ne']
    ring
  convert (hasDerivAt_const lam (1 : ℝ)).add hprod using 1
  · ext x
    simp [variationalRiskBound, u]
  · linarith [hderiv]

/-- Derivative of `variationalRiskAux c` is
`λ c (1 - c) e^{-λ} / (1 - (1 - e^{-λ}) c)²`. -/
theorem hasDerivAt_variationalRiskAux {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (lam : ℝ) :
    HasDerivAt (variationalRiskAux c)
      (lam * c * (1 - c) * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c) ^ 2) lam := by
  set u := fun x : ℝ ↦ 1 - (1 - Real.exp (-x)) * c
  have hu_pos : 0 < u lam := one_sub_one_sub_exp_neg_mul_pos_of_lt_one hc0 hc1 lam
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-lam)) lam := by
    simpa using (hasDerivAt_id lam).neg.exp
  have hnum : HasDerivAt (fun x : ℝ ↦ -x * c * Real.exp (-x))
      ((-c + lam * c) * Real.exp (-lam)) lam := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * c) (-c) lam := by
      simpa using (hasDerivAt_id lam).neg.mul_const c
    convert h1.mul hexp using 1
    ring
  have hquot := hnum.div (hasDerivAt_u c lam) hu_pos.ne'
  have hlog := (hasDerivAt_u c lam).log hu_pos.ne'
  have hsub := hquot.sub hlog
  have hderiv :
      ((-c + lam * c) * Real.exp (-lam) * u lam - (-lam * c * Real.exp (-lam)) *
        (-c * Real.exp (-lam))) / (u lam) ^ 2 - (-c * Real.exp (-lam)) / u lam =
      lam * c * (1 - c) * Real.exp (-lam) / (u lam) ^ 2 := by
    have hu_ne : u lam ≠ 0 := hu_pos.ne'
    dsimp only [u] at hu_ne ⊢
    have hu_ne' : 1 - c + c * Real.exp (-lam) ≠ 0 := by
      have : 1 - c + c * Real.exp (-lam) = 1 - (1 - Real.exp (-lam)) * c := by ring
      rwa [this]
    field_simp [hu_ne, hu_ne']
    ring
  rw [hderiv] at hsub
  exact hsub

/-- `variationalRiskAux c` is strictly increasing on `[0, ∞)` whenever `c ∈ (0, 1)`. -/
theorem strictMonoOn_variationalRiskAux {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMonoOn (variationalRiskAux c) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (f' := fun x ↦ x * c * (1 - c) * Real.exp (-x) / (1 - (1 - Real.exp (-x)) * c) ^ 2) ?_ ?_ ?_
  · intro x _
    exact (hasDerivAt_variationalRiskAux hc0.le hc1 x).continuousAt.continuousWithinAt
  · intro x _
    exact (hasDerivAt_variationalRiskAux hc0.le hc1 x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hu_pos : 0 < 1 - (1 - Real.exp (-x)) * c :=
      one_sub_one_sub_exp_neg_mul_pos_of_lt_one hc0.le hc1 x
    have hxpos : 0 < x := hx
    have h1c : 0 < 1 - c := sub_pos.2 hc1
    positivity

/-- Limit `lim_{λ → ∞} variationalRiskAux c λ = -log (1 - c)` for `c < 1`. -/
theorem tendsto_variationalRiskAux_atTop {c : ℝ} (hc1 : c < 1) :
    Tendsto (variationalRiskAux c) atTop (𝓝 (-Real.log (1 - c))) := by
  have h1 : Tendsto (fun lam : ℝ ↦ lam * Real.exp (-lam)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun lam : ℝ ↦ Real.exp (-lam)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hu : Tendsto (fun lam : ℝ ↦ 1 - (1 - Real.exp (-lam)) * c) atTop (𝓝 (1 - c)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).mul_const c)
    simpa using h
  have h1c : 1 - c ≠ 0 := (sub_pos.2 hc1).ne'
  have hnum : Tendsto (fun lam : ℝ ↦ -lam * c * Real.exp (-lam)) atTop (𝓝 0) := by
    have h := h1.const_mul (-c)
    have h0 : (-c) * (0 : ℝ) = 0 := mul_zero _
    rw [h0] at h
    refine h.congr (fun lam ↦ by ring)
  have hquot : Tendsto (fun lam : ℝ ↦
      -lam * c * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c)) atTop (𝓝 0) := by
    convert hnum.div hu h1c using 1
    simp
  have hlog : Tendsto (fun lam : ℝ ↦ Real.log (1 - (1 - Real.exp (-lam)) * c))
      atTop (𝓝 (Real.log (1 - c))) :=
    (Real.continuousAt_log h1c).tendsto.comp hu
  have hsub : Tendsto (fun lam : ℝ ↦
      -lam * c * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c) -
        Real.log (1 - (1 - Real.exp (-lam)) * c)) atTop (𝓝 (0 - Real.log (1 - c))) :=
    hquot.sub hlog
  convert hsub using 1
  · ext lam
    simp [variationalRiskAux]
  · simp

/-- Positivity of `variationalRiskAux c λ` for `λ > 0` and `c ∈ (0, 1)`. -/
theorem variationalRiskAux_pos {c lam : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hlam : 0 < lam) :
    0 < variationalRiskAux c lam := by
  simpa using strictMonoOn_variationalRiskAux hc0 hc1
    (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hlam.le) hlam

/-- Strict upper bound `variationalRiskAux c λ < -log (1 - c)` for all `λ ≥ 0` and `c ∈ (0, 1)`.
-/
theorem variationalRiskAux_lt_neg_log {c lam : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hlam : 0 ≤ lam) :
    variationalRiskAux c lam < -Real.log (1 - c) := by
  have hmono := strictMonoOn_variationalRiskAux hc0 hc1
  have hlt : variationalRiskAux c lam < variationalRiskAux c (lam + 1) :=
    hmono (Set.mem_Ici.2 hlam) (Set.mem_Ici.2 (by linarith)) (by linarith)
  have hle : variationalRiskAux c (lam + 1) ≤ -Real.log (1 - c) := by
    refine ge_of_tendsto (tendsto_variationalRiskAux_atTop hc1) ?_
    filter_upwards [eventually_ge_atTop (lam + 1)] with y hy
    exact hmono.monotoneOn (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) hy
  exact hlt.trans_le hle

/-- Closed-form value of `variationalRiskBound c R lam` at any critical point satisfying
`variationalRiskAux c lam = R`, assuming `0 ≤ c < 1` and `λ ≠ 0`. -/
theorem variationalRiskBound_eq_at_critical {c R lam : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlam : lam ≠ 0) (hcrit : variationalRiskAux c lam = R) :
    variationalRiskBound c R lam = (1 - c) / (1 - (1 - Real.exp (-lam)) * c) := by
  have hu_ne : 1 - (1 - Real.exp (-lam)) * c ≠ 0 :=
    (one_sub_one_sub_exp_neg_mul_pos_of_lt_one hc0 hc1 lam).ne'
  rw [← hcrit, variationalRiskBound, variationalRiskAux]
  have hsum : Real.log (1 - (1 - Real.exp (-lam)) * c) +
      (-lam * c * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c) -
        Real.log (1 - (1 - Real.exp (-lam)) * c)) =
      -lam * c * Real.exp (-lam) / (1 - (1 - Real.exp (-lam)) * c) := by ring
  rw [hsum]
  have hu_ne' : 1 - c + c * Real.exp (-lam) ≠ 0 := by
    have : 1 - c + c * Real.exp (-lam) = 1 - (1 - Real.exp (-lam)) * c := by ring
    rwa [this]
  rw [show 1 - (1 - Real.exp (-lam)) * c = 1 - c + c * Real.exp (-lam) by ring]
  field_simp [hlam, hu_ne']
  ring

/-- Existence and uniqueness of the critical point `λ* > 0` satisfying
`variationalRiskAux c λ* = R` when `c ∈ (0, 1)` and `0 < R < -log (1 - c)`. -/
theorem existsUnique_critical_variationalRiskAux {c R : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hR0 : 0 < R) (hR1 : R < -Real.log (1 - c)) :
    ∃! lamStar : ℝ, 0 < lamStar ∧ variationalRiskAux c lamStar = R := by
  have hlim := tendsto_variationalRiskAux_atTop hc1
  obtain ⟨M, hM⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (Ioi_mem_nhds hR1))).exists
  have hcont : ContinuousOn (variationalRiskAux c) (Set.Icc 0 M) := fun x _ ↦
    (hasDerivAt_variationalRiskAux hc0.le hc1 x).continuousAt.continuousWithinAt
  have hmem : R ∈ Set.Icc (variationalRiskAux c 0) (variationalRiskAux c M) := by
    rw [variationalRiskAux_zero]
    exact ⟨hR0.le, (hM.2 : R < variationalRiskAux c M).le⟩
  obtain ⟨lamStar, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc hM.1.le hcont hmem
  have hlam_pos : 0 < lamStar := by
    rcases eq_or_lt_of_le hlam_mem.1 with h0 | hpos
    · exfalso
      rw [← h0, variationalRiskAux_zero] at hlam_eq
      linarith
    · exact hpos
  refine ⟨lamStar, ⟨hlam_pos, hlam_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y lamStar with hlt | rfl | hgt
  · exfalso
    have hlt' := strictMonoOn_variationalRiskAux hc0 hc1 hy_pos.le hlam_pos.le hlt
    linarith
  · rfl
  · exfalso
    have hlt' := strictMonoOn_variationalRiskAux hc0 hc1 hlam_pos.le hy_pos.le hgt
    linarith

/-- For `c ∈ (0, 1)` and `0 < R < -log (1 - c)`, there exists a unique global minimizer
`λ* > 0` of `λ ↦ variationalRiskBound c R λ` on `(0, ∞)`, characterized by
`variationalRiskAux c λ* = R`. -/
theorem existsUnique_minimizer_variationalRiskBound {c R : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hR0 : 0 < R) (hR1 : R < -Real.log (1 - c)) :
    ∃! lamStar : ℝ, 0 < lamStar ∧
      ∀ lam > 0, variationalRiskBound c R lamStar ≤ variationalRiskBound c R lam := by
  obtain ⟨lamStar, ⟨hlam_pos, hlam_eq⟩, _⟩ :=
    existsUnique_critical_variationalRiskAux hc0 hc1 hR0 hR1
  have hmono_aux := strictMonoOn_variationalRiskAux hc0 hc1
  have hanti : StrictAntiOn (variationalRiskBound c R) (Set.Ioc 0 lamStar) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 lamStar)
      (f' := fun x ↦ (variationalRiskAux c x - R) / x ^ 2) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hlt : variationalRiskAux c x < R := by
        rw [← hlam_eq]
        exact hmono_aux hx.1.le hlam_pos.le hx.2
      exact div_neg_of_neg_of_pos (sub_neg.2 hlt) (sq_pos_of_pos hx.1)
  have hmono : StrictMonoOn (variationalRiskBound c R) (Set.Ici lamStar) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici lamStar)
      (f' := fun x ↦ (variationalRiskAux c x - R) / x ^ 2) ?_ ?_ ?_
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hlam_pos hx
      exact (hasDerivAt_variationalRiskBound hc0.le hc1 hxpos).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_variationalRiskBound hc0.le hc1 (hlam_pos.trans hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hgt : R < variationalRiskAux c x := by
        rw [← hlam_eq]
        exact hmono_aux hlam_pos.le (hlam_pos.trans hx).le hx
      exact div_pos (sub_pos.2 hgt) (sq_pos_of_pos (hlam_pos.trans hx))
  have hstrict : ∀ lam > 0, lam ≠ lamStar →
      variationalRiskBound c R lamStar < variationalRiskBound c R lam := by
    intro lam hlam hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hlam, hlt.le⟩ ⟨hlam_pos, le_rfl⟩ hlt
    · exact hmono (Set.mem_Ici.2 le_rfl) hgt.le hgt
  refine ⟨lamStar, ⟨hlam_pos, fun lam hlam ↦ ?_⟩, fun y ⟨hy_pos, hy_min⟩ ↦ ?_⟩
  · by_cases hne : lam = lamStar
    · rw [hne]
    · exact (hstrict lam hlam hne).le
  · by_contra hne
    have hlt := hstrict y hy_pos hne
    have hle := hy_min lamStar hlam_pos
    linarith

/-- Any minimizer `λ*(R)` in the non-degenerate regime `0 < R < -log (1 - c)` satisfies the
first-order condition `variationalRiskAux c (λ*(R)) = R`. -/
theorem variationalRiskAux_eq_of_minimizer {c R lamStar : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hR0 : 0 < R) (hR1 : R < -Real.log (1 - c)) (hlam_pos : 0 < lamStar)
    (hmin : ∀ lam > 0, variationalRiskBound c R lamStar ≤ variationalRiskBound c R lam) :
    variationalRiskAux c lamStar = R := by
  obtain ⟨lam₀, ⟨hlam₀_pos, hlam₀_eq⟩, _⟩ :=
    existsUnique_critical_variationalRiskAux hc0 hc1 hR0 hR1
  obtain ⟨lam₁, _, huniq₁⟩ :=
    existsUnique_minimizer_variationalRiskBound hc0 hc1 hR0 hR1
  have hcrit_min : ∀ lam > 0, variationalRiskBound c R lam₀ ≤ variationalRiskBound c R lam := by
    have hmono_aux := strictMonoOn_variationalRiskAux hc0 hc1
    have hanti : StrictAntiOn (variationalRiskBound c R) (Set.Ioc 0 lam₀) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 lam₀)
        (f' := fun x ↦ (variationalRiskAux c x - R) / x ^ 2) ?_ ?_ ?_
      · intro x hx
        exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx.1).hasDerivWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact div_neg_of_neg_of_pos
          (sub_neg.2 (hlam₀_eq ▸ hmono_aux hx.1.le hlam₀_pos.le hx.2)) (sq_pos_of_pos hx.1)
    have hmono : StrictMonoOn (variationalRiskBound c R) (Set.Ici lam₀) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici lam₀)
        (f' := fun x ↦ (variationalRiskAux c x - R) / x ^ 2) ?_ ?_ ?_
      · intro x hx
        exact (hasDerivAt_variationalRiskBound hc0.le hc1
          (hlam₀_pos.trans_le hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_variationalRiskBound hc0.le hc1 (hlam₀_pos.trans hx)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact div_pos (sub_pos.2 (hlam₀_eq ▸ hmono_aux hlam₀_pos.le
          (hlam₀_pos.trans hx).le hx)) (sq_pos_of_pos (hlam₀_pos.trans hx))
    intro lam hlam
    rcases lt_trichotomy lam lam₀ with hlt | rfl | hgt
    · exact (hanti ⟨hlam, hlt.le⟩ ⟨hlam₀_pos, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hmono (Set.mem_Ici.2 le_rfl) hgt.le hgt).le
  have h_eq1 : lamStar = lam₁ := huniq₁ lamStar ⟨hlam_pos, hmin⟩
  have h_eq2 : lam₀ = lam₁ := huniq₁ lam₀ ⟨hlam₀_pos, hcrit_min⟩
  rw [h_eq1, ← h_eq2, hlam₀_eq]

/-- As `R → 0⁺`, any minimizer `λ*(R)` converges to `0⁺`, and the optimal variational risk
bound `variationalRiskBound c R (λ*(R))` converges to the nominal risk `1 - c`. -/
theorem tendsto_minimizer_variationalRiskBound_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (lamOf : ℝ → ℝ)
    (hmin : ∀ R ∈ Set.Ioo 0 (-Real.log (1 - c)),
      0 < lamOf R ∧ ∀ lam > 0, variationalRiskBound c R (lamOf R) ≤ variationalRiskBound c R lam) :
    Tendsto lamOf (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun R ↦ variationalRiskBound c R (lamOf R)) (𝓝[>] 0) (𝓝 (1 - c)) := by
  have hlog_pos : 0 < -Real.log (1 - c) :=
    neg_pos.2 (Real.log_neg (sub_pos.2 hc1) (by linarith))
  have hlam_tend : Tendsto lamOf (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    set R₀ := min (variationalRiskAux c (δ / 2)) (-Real.log (1 - c))
    have hR₀_pos : 0 < R₀ :=
      lt_min (variationalRiskAux_pos hc0 hc1 (half_pos hδ)) hlog_pos
    refine ⟨R₀, hR₀_pos, fun {R} hR hR_dist ↦ ?_⟩
    have hR_pos : 0 < R := hR
    rw [Real.dist_eq, sub_zero, abs_of_pos hR_pos] at hR_dist
    have hR_lt_log : R < -Real.log (1 - c) := lt_of_lt_of_le hR_dist (min_le_right _ _)
    have hR_lt_aux : R < variationalRiskAux c (δ / 2) := lt_of_lt_of_le hR_dist (min_le_left _ _)
    obtain ⟨hlam_pos, hlam_min⟩ := hmin R ⟨hR_pos, hR_lt_log⟩
    have hcrit := variationalRiskAux_eq_of_minimizer hc0 hc1 hR_pos hR_lt_log hlam_pos hlam_min
    have hlam_lt : lamOf R < δ / 2 := by
      by_contra hle
      push Not at hle
      have haux_le : variationalRiskAux c (δ / 2) ≤ variationalRiskAux c (lamOf R) :=
        (strictMonoOn_variationalRiskAux hc0 hc1).monotoneOn (half_pos hδ).le hlam_pos.le hle
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
    linarith
  have hval_tend : Tendsto (fun R ↦ variationalRiskBound c R (lamOf R)) (𝓝[>] 0) (𝓝 (1 - c)) := by
    have hev : (fun R ↦ variationalRiskBound c R (lamOf R)) =ᶠ[𝓝[>] 0]
        fun R ↦ (1 - c) / (1 - (1 - Real.exp (-(lamOf R))) * c) := by
      filter_upwards [Ioo_mem_nhdsGT hlog_pos] with R hR
      obtain ⟨hlam_pos, hlam_min⟩ := hmin R hR
      have hcrit := variationalRiskAux_eq_of_minimizer hc0 hc1 hR.1 hR.2 hlam_pos hlam_min
      exact variationalRiskBound_eq_at_critical hc0.le hc1 hlam_pos.ne' hcrit
    refine Tendsto.congr' hev.symm ?_
    have hden : Tendsto (fun R ↦ 1 - (1 - Real.exp (-(lamOf R))) * c) (𝓝[>] 0) (𝓝 1) := by
      have hexp : Tendsto (fun R ↦ Real.exp (-(lamOf R))) (𝓝[>] 0) (𝓝 1) := by
        convert (Real.continuous_exp.tendsto (-0)).comp hlam_tend.neg using 1
        · rfl
        · simp
      have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).mul_const c
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
      simpa using h
    have hdiv : Tendsto (fun R ↦ (1 - c) / (1 - (1 - Real.exp (-(lamOf R))) * c))
        (𝓝[>] 0) (𝓝 ((1 - c) / 1)) :=
      (tendsto_const_nhds (x := 1 - c)).div hden one_ne_zero
    simpa only [div_one] using hdiv
  exact ⟨hlam_tend, hval_tend⟩

/-- When `R = 0` and `c ∈ (0, 1)`, `λ ↦ variationalRiskBound c 0 λ` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_variationalRiskBound_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMonoOn (variationalRiskBound c 0) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (f' := fun x ↦ (variationalRiskAux c x - 0) / x ^ 2) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [sub_zero]
    exact div_pos (variationalRiskAux_pos hc0 hc1 hx) (sq_pos_of_pos hx)

/-- Boundary non-existence at `R = 0`: when `c ∈ (0, 1)`, `λ ↦ variationalRiskBound c 0 λ`
attains no minimum on `(0, ∞)`. -/
theorem no_minimizer_variationalRiskBound_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ ∃ lamStar : ℝ, 0 < lamStar ∧
      ∀ lam > 0, variationalRiskBound c 0 lamStar ≤ variationalRiskBound c 0 lam := by
  rintro ⟨lamStar, hlam_pos, hmin⟩
  have hlt := strictMonoOn_variationalRiskBound_zero hc0 hc1
    (half_pos hlam_pos) hlam_pos (half_lt_self hlam_pos)
  have hle := hmin (lamStar / 2) (half_pos hlam_pos)
  linarith

/-- When `R ≥ -log (1 - c)` and `c ∈ (0, 1)`, `λ ↦ variationalRiskBound c R λ` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_variationalRiskBound_of_ge {c R : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hR : -Real.log (1 - c) ≤ R) :
    StrictAntiOn (variationalRiskBound c R) (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun x ↦ (variationalRiskAux c x - R) / x ^ 2) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_variationalRiskBound hc0.le hc1 hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hlt : variationalRiskAux c x < R :=
      (variationalRiskAux_lt_neg_log hc0 hc1 hx.le).trans_le hR
    exact div_neg_of_neg_of_pos (sub_neg.2 hlt) (sq_pos_of_pos hx)

/-- Boundary non-existence when `R ≥ -log (1 - c)`: for `c ∈ (0, 1)`,
`λ ↦ variationalRiskBound c R λ` attains no minimum on `(0, ∞)`. -/
theorem no_minimizer_variationalRiskBound_of_ge {c R : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hR : -Real.log (1 - c) ≤ R) :
    ¬ ∃ lamStar : ℝ, 0 < lamStar ∧
      ∀ lam > 0, variationalRiskBound c R lamStar ≤ variationalRiskBound c R lam := by
  rintro ⟨lamStar, hlam_pos, hmin⟩
  have hlt := strictAntiOn_variationalRiskBound_of_ge hc0 hc1 hR
    hlam_pos (by linarith : (0 : ℝ) < lamStar + 1) (by linarith)
  have hle := hmin (lamStar + 1) (by linarith)
  linarith

/-- Concrete Gaussian halfspace counterexample demonstrating that a minimizer `λ* > 0` does not
exist at either boundary `R = 0` or `R = -log (1 - c) = log 2`, for `N(0, 1)` on `(-∞, 0]`. -/
theorem counterexample_variationalRiskBound_no_minimizer :
    let c := (gaussianReal 0 1).real (Set.Iic 0)
    c = 1 / 2 ∧
      (¬ ∃ lamStar : ℝ, 0 < lamStar ∧
        ∀ lam > 0, variationalRiskBound c 0 lamStar ≤ variationalRiskBound c 0 lam) ∧
      (¬ ∃ lamStar : ℝ, 0 < lamStar ∧
        ∀ lam > 0, variationalRiskBound c (Real.log 2) lamStar ≤
          variationalRiskBound c (Real.log 2) lam) := by
  intro c
  have hc : c = 1 / 2 := by
    change (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hR : -Real.log (1 - c) ≤ Real.log 2 := by
    rw [hc]
    norm_num
    rw [← Real.log_inv]
    norm_num
  exact ⟨hc, no_minimizer_variationalRiskBound_zero hc0 hc1,
    no_minimizer_variationalRiskBound_of_ge hc0 hc1 hR⟩

/-- Exact first derivative of `λ ↦ 1 - exp (-λ)` at `λ = 0` is `1` (correcting the sign typo
`1 - exp λ` in the prose). -/
theorem hasDerivAt_one_sub_exp_neg :
    HasDerivAt (fun lam : ℝ ↦ 1 - Real.exp (-lam)) 1 0 := by
  have h1 : HasDerivAt (fun lam : ℝ ↦ Real.exp (-lam)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1
  norm_num

/-- Exact first derivative of `λ ↦ log (1 - (1 - exp (-λ)) c)` at `λ = 0` is `-c`. -/
theorem hasDerivAt_log_one_sub_one_sub_exp_neg_mul (c : ℝ) :
    HasDerivAt (fun lam : ℝ ↦ Real.log (1 - (1 - Real.exp (-lam)) * c)) (-c) 0 := by
  have h1 : HasDerivAt (fun lam : ℝ ↦ 1 - (1 - Real.exp (-lam)) * c) (-c) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_one_sub_exp_neg.mul_const c) using 1
    ring
  have hval : (1 - (1 - Real.exp (-(0 : ℝ))) * c) ≠ 0 := by simp
  simpa using h1.log hval

/-- Zero-divergence limit (`R = 0`, `λ → 0⁺`):
`lim_{λ → 0⁺} variationalRiskBound c 0 λ = 1 - c` for every real `c`. -/
theorem tendsto_variationalRiskBound_zero_nhdsWithin_zero (c : ℝ) :
    Tendsto (variationalRiskBound c 0) (𝓝[>] 0) (𝓝 (1 - c)) := by
  let h : ℝ → ℝ := fun lam ↦ Real.log (1 - (1 - Real.exp (-lam)) * c)
  have hderiv : HasDerivAt h (-c) 0 := hasDerivAt_log_one_sub_one_sub_exp_neg_mul c
  have hslope : Tendsto (fun lam : ℝ ↦ lam⁻¹ * (h lam - h 0)) (𝓝[≠] 0) (𝓝 (-c)) := by
    convert hderiv.tendsto_slope using 1
    ext lam
    simp [slope_def_field, div_eq_inv_mul]
  have h0 : h 0 = 0 := by simp [h]
  have hlim_ne : Tendsto (fun lam : ℝ ↦ lam⁻¹ * h lam) (𝓝[≠] 0) (𝓝 (-c)) := by
    simpa [h0] using hslope
  have hmono_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ (fun _ hx ↦ ne_of_gt hx)
  have hlim_gt : Tendsto (fun lam : ℝ ↦ 1 + lam⁻¹ * h lam) (𝓝[>] 0) (𝓝 (1 + -c)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add (hlim_ne.mono_left hmono_nhds)
  convert hlim_gt using 1
  ext lam
  simp [variationalRiskBound, h]

/-- Recovery of the exact nominal Gaussian halfspace risk probability in the zero-divergence
limit `λ → 0⁺`. -/
theorem tendsto_variationalRiskBound_halfspace_zero_divergence {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : EuclideanSpace ℝ ι) (P_cov : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b : ℝ) :
    let c := stdNormalCDF ((b - ⟪a, μ⟫) / Real.sqrt ⟪a, P_cov.toEuclideanLin a⟫)
    Tendsto (variationalRiskBound c 0) (𝓝[>] 0) (𝓝 (1 - c)) :=
  tendsto_variationalRiskBound_zero_nhdsWithin_zero _

end MinimizerAndLimit

end Papers.arxiv_2607_16977
