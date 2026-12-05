module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino,
   "Identification and Inference in Nonlinear Dynamic Network Models",
   arXiv:2604.04961 (v1), https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.HighDimensional.MatrixRegression
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nonlinear Dynamic Network Models: Core Definitions and Operators

This module formalizes the foundational mathematical objects, operators, path laws, moment
conditions, estimators, and test statistics from Sections 2--7 of Diego Vallarino,
*"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`,
`main.tex`).

## Main declarations

- **Nonlinear network dynamics and local representation (Section 2)**:
  `Papers.«arxiv-2604.04961».generalDynamicsStep`,
  `Papers.«arxiv-2604.04961».componentwiseLift`,
  `Papers.«arxiv-2604.04961».nonlinearVecStep`,
  `Papers.«arxiv-2604.04961».nonlinearNetworkStep`,
  `Papers.«arxiv-2604.04961».linearNetworkStep`,
  `Papers.«arxiv-2604.04961».jacobianMatrix`,
  `Papers.«arxiv-2604.04961».effectiveOperator`.
- **Trajectories, induced path laws, and observational equivalence (Section 3)**:
  `Papers.«arxiv-2604.04961».nonlinearTrajectory`,
  `Papers.«arxiv-2604.04961».linearTrajectory`,
  `Papers.«arxiv-2604.04961».nonlinearPathLaw`,
  `Papers.«arxiv-2604.04961».linearPathLaw`,
  `Papers.«arxiv-2604.04961».ObservationallyEquivalent`,
  `Papers.«arxiv-2604.04961».LinearObservationallyEquivalent`.
- **Discrete Lyapunov equation, exchangeability, and spectral dispersion (Section 4)**:
  `Papers.«arxiv-2604.04961».IsDiscreteLyapunovSol`,
  `Papers.«arxiv-2604.04961».exchangeableMatrix`,
  `Papers.«arxiv-2604.04961».spatialCovOperator`,
  `Papers.«arxiv-2604.04961».spectralMean`,
  `Papers.«arxiv-2604.04961».spectralDispersion`.
- **Moment conditions, GMM/minimum-distance objective, and high-dimensional norms (Sections 5--6)**:
  `Papers.«arxiv-2604.04961».popMoment`, `Papers.«arxiv-2604.04961».sampleCov`,
  `Papers.«arxiv-2604.04961».sampleLagCov`, `Papers.«arxiv-2604.04961».sampleMoment`,
  `Papers.«arxiv-2604.04961».weightedVecNormSq`,
  `Papers.«arxiv-2604.04961».gmmObjective`, `Papers.«arxiv-2604.04961».popGmmObjective`,
  `Papers.«arxiv-2604.04961».momentVec`, `Papers.«arxiv-2604.04961».gmmJacobian`,
  `Papers.«arxiv-2604.04961».entryL1Norm`, `Papers.«arxiv-2604.04961».maxRowSumNorm`,
  `Papers.«arxiv-2604.04961».entryMaxNorm`, `Papers.«arxiv-2604.04961».lassoObjective`,
  `Papers.«arxiv-2604.04961».spectralRadiusReal`.
- **Network dependence test statistics (Section 7)**:
  `Papers.«arxiv-2604.04961».deviationMatrix`, `Papers.«arxiv-2604.04961».frobTestStat`,
  `Papers.«arxiv-2604.04961».specTestStat`, `Papers.«arxiv-2604.04961».waldTestStat`.

## Source correspondence

- Section 2 (`\label{eq:2.general_dynamics}`, `\label{eq:2.nonlinear_network}`,
  `\label{eq:2.jacobian}`, `\label{eq:2.linearization}`, `\label{eq:2.operator_B}`,
  `\label{eq:2.linear_network}`): `generalDynamicsStep`, `componentwiseLift`,
  `nonlinearVecStep`, `nonlinearNetworkStep`, `linearNetworkStep`, `jacobianMatrix`,
  `effectiveOperator`.
- Section 3 (`\label{eq:3.distribution}`, `\label{eq:3.obs_equiv}`, `\label{eq:3.local}`,
  `\label{eq:3.operator}`): `nonlinearTrajectory`, `linearTrajectory`, `nonlinearPathLaw`,
  `linearPathLaw`, `ObservationallyEquivalent`, `LinearObservationallyEquivalent`.
- Section 4 (`\label{eq:4.lyapunov}`, `\label{eq:4.exchangeable}`, `\label{eq:spec_mech_sigma}`,
  `\label{eq:spec_dispersion}`): `IsDiscreteLyapunovSol`, `exchangeableMatrix`,
  `spatialCovOperator`, `spectralMean`, `spectralDispersion`.
- Section 5 (`\label{eq:5.M}`, `\label{eq:5.gamma0hat}`, `\label{eq:5.gamma1hat}`,
  `\label{eq:5.Mhat}`, `\label{eq:5.estimator}`, `\label{eq:5.norm}`, `\label{eq:5.gt}`,
  `\label{eq:5.G}`): `popMoment`, `sampleCov`, `sampleLagCov`, `sampleMoment`,
  `weightedVecNormSq`, `gmmObjective`, `popGmmObjective`, `momentVec`, `gmmJacobian`.
- Section 6 (`\label{eq:6.sparsity}`, `\label{eq:6.stability}`, `\label{eq:6.lasso}`,
  `\label{eq:6.frobenius}`): `entryL1Norm`, `maxRowSumNorm`, `entryMaxNorm`,
  `lassoObjective`, `spectralRadiusReal`.
- Section 7 (`\label{eq:7.delta}`, `\label{eq:7.stat}`, `\label{eq:7.spec}`):
  `deviationMatrix`, `frobTestStat`, `specTestStat`, `waldTestStat`.

## Formalization notes

See `README.md#formalization-notes` and the downstream modules `Identification.lean`,
`Estimation.lean`, `HighDim.lean`, and `Testing.lean` for statement discrepancies and repaired
results.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_04961

/-! ### Section 2: Nonlinear Network Dynamics and Local Representation -/

section Dynamics

/-- General nonlinear dynamic transition `z_{t+1} = G(z_t, A, θ, ε_t)`. -/
def generalDynamicsStep {n Θ : Type*}
    (G : (n → ℝ) → Matrix n n ℝ → Θ → (n → ℝ) → (n → ℝ))
    (A : Matrix n n ℝ) (θ : Θ) (z ε : n → ℝ) : n → ℝ :=
  G z A θ ε

/-- Definitional unfolding of `generalDynamicsStep`. -/
theorem generalDynamicsStep_def {n Θ : Type*}
    (G : (n → ℝ) → Matrix n n ℝ → Θ → (n → ℝ) → (n → ℝ))
    (A : Matrix n n ℝ) (θ : Θ) (z ε : n → ℝ) :
    generalDynamicsStep G A θ z ε = G z A θ ε := rfl

/-- Evaluation of `generalDynamicsStep`. -/
@[simp, grind =]
theorem generalDynamicsStep_apply {n Θ : Type*}
    (G : (n → ℝ) → Matrix n n ℝ → Θ → (n → ℝ) → (n → ℝ))
    (A : Matrix n n ℝ) (θ : Θ) (z ε : n → ℝ) (i : n) :
    generalDynamicsStep G A θ z ε i = G z A θ ε i := rfl

/-- Componentwise application of a scalar nonlinear map `f : ℝ → Θ → ℝ` to a state vector `z`. -/
def componentwiseLift {n Θ : Type*} (f : ℝ → Θ → ℝ) (z : n → ℝ) (θ : Θ) : n → ℝ :=
  fun i ↦ f (z i) θ

/-- Definitional unfolding of `componentwiseLift`. -/
theorem componentwiseLift_def {n Θ : Type*} (f : ℝ → Θ → ℝ) (z : n → ℝ) (θ : Θ) :
    componentwiseLift f z θ = fun i ↦ f (z i) θ := rfl

/-- Coordinate evaluation of `componentwiseLift`. -/
@[simp, grind =]
theorem componentwiseLift_apply {n Θ : Type*} (f : ℝ → Θ → ℝ) (z : n → ℝ) (θ : Θ) (i : n) :
    componentwiseLift f z θ i = f (z i) θ := rfl

/-- Vector-valued nonlinear network transition `(1 - δ) z + A F(z, θ) + s + ε`. -/
def nonlinearVecStep {n Θ : Type*} [Fintype n] (δ : ℝ)
    (F : (n → ℝ) → Θ → (n → ℝ)) (A : Matrix n n ℝ) (θ : Θ)
    (z s ε : n → ℝ) : n → ℝ :=
  (1 - δ) • z + A *ᵥ F z θ + s + ε

/-- Definitional unfolding of `nonlinearVecStep`. -/
theorem nonlinearVecStep_def {n Θ : Type*} [Fintype n] (δ : ℝ)
    (F : (n → ℝ) → Θ → (n → ℝ)) (A : Matrix n n ℝ) (θ : Θ)
    (z s ε : n → ℝ) :
    nonlinearVecStep δ F A θ z s ε = (1 - δ) • z + A *ᵥ F z θ + s + ε := rfl

/-- Coordinate evaluation of `nonlinearVecStep`. -/
@[simp, grind =]
theorem nonlinearVecStep_apply {n Θ : Type*} [Fintype n] (δ : ℝ)
    (F : (n → ℝ) → Θ → (n → ℝ)) (A : Matrix n n ℝ) (θ : Θ)
    (z s ε : n → ℝ) (i : n) :
    nonlinearVecStep δ F A θ z s ε i =
      (1 - δ) * z i + (A *ᵥ F z θ) i + s i + ε i := by
  simp [nonlinearVecStep]

/-- Componentwise nonlinear network transition `(1 - δ) z + A f(z, θ) + s + ε`. -/
def nonlinearNetworkStep {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (z s ε : n → ℝ) : n → ℝ :=
  nonlinearVecStep δ (componentwiseLift f) A θ z s ε

/-- Definitional unfolding of `nonlinearNetworkStep`. -/
theorem nonlinearNetworkStep_def {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (z s ε : n → ℝ) :
    nonlinearNetworkStep δ f A θ z s ε =
      (1 - δ) • z + A *ᵥ (fun i ↦ f (z i) θ) + s + ε := rfl

/-- Coordinate evaluation of `nonlinearNetworkStep`. -/
@[simp, grind =]
theorem nonlinearNetworkStep_apply {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (z s ε : n → ℝ) (i : n) :
    nonlinearNetworkStep δ f A θ z s ε i =
      (1 - δ) * z i + (A *ᵥ (fun j ↦ f (z j) θ)) i + s i + ε i := by
  rw [nonlinearNetworkStep_def]
  simp

/-- Linear network autoregression transition `(1 - δ) z + A z + ε`. -/
def linearNetworkStep {n : Type*} [Fintype n] (δ : ℝ) (A : Matrix n n ℝ)
    (z ε : n → ℝ) : n → ℝ :=
  (1 - δ) • z + A *ᵥ z + ε

/-- Definitional unfolding of `linearNetworkStep`. -/
theorem linearNetworkStep_def {n : Type*} [Fintype n] (δ : ℝ) (A : Matrix n n ℝ)
    (z ε : n → ℝ) :
    linearNetworkStep δ A z ε = (1 - δ) • z + A *ᵥ z + ε := rfl

/-- Coordinate evaluation of `linearNetworkStep`. -/
@[simp, grind =]
theorem linearNetworkStep_apply {n : Type*} [Fintype n] (δ : ℝ) (A : Matrix n n ℝ)
    (z ε : n → ℝ) (i : n) :
    linearNetworkStep δ A z ε i = (1 - δ) * z i + (A *ᵥ z) i + ε i := by
  simp [linearNetworkStep]

/-- When `f(x, θ) = x` and `s = 0`, `nonlinearNetworkStep` reduces to `linearNetworkStep`. -/
theorem nonlinearNetworkStep_id_eq_linearNetworkStep {n : Type*} [Fintype n]
    (δ : ℝ) (A : Matrix n n ℝ) (z ε : n → ℝ) :
    nonlinearNetworkStep δ (fun x _ ↦ x) A () z 0 ε = linearNetworkStep δ A z ε := by
  rw [nonlinearNetworkStep_def, linearNetworkStep_def]
  simp

/-- Jacobian matrix `D_F(z) = ∂F(z)/∂z` of a map `F : (n → ℝ) → (n → ℝ)` at `z`. -/
def jacobianMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (F : (n → ℝ) → (n → ℝ)) (z : n → ℝ) : Matrix n n ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n) (fderiv ℝ F z).toLinearMap

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (F : (n → ℝ) → (n → ℝ)) (z : n → ℝ) :
    jacobianMatrix F z =
      LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n) (fderiv ℝ F z).toLinearMap := rfl

/-- Action of `jacobianMatrix F z` on a tangent vector equals `fderiv ℝ F z`. -/
theorem jacobianMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (F : (n → ℝ) → (n → ℝ)) (z h : n → ℝ) :
    jacobianMatrix F z *ᵥ h = fderiv ℝ F z h := by
  ext i
  rw [jacobianMatrix_def, Matrix.mulVec, dotProduct]
  have hrepr : h = ∑ j : n, h j • (Pi.basisFun ℝ n j) :=
    ((Pi.basisFun ℝ n).sum_repr h).symm
  conv_rhs => rw [hrepr, map_sum]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, Pi.basisFun_repr,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The Jacobian matrix of a componentwise differentiable map is diagonal with entries `f' i`. -/
theorem jacobianMatrix_componentwiseLift {n Θ : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Θ → ℝ) (θ : Θ) (z f' : n → ℝ)
    (hf : ∀ i, HasDerivAt (fun x ↦ f x θ) (f' i) (z i)) :
    jacobianMatrix (fun x ↦ componentwiseLift f x θ) z = Matrix.diagonal f' := by
  have hpi : HasFDerivAt (fun x : n → ℝ ↦ componentwiseLift f x θ)
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (f' i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)) z :=
    hasFDerivAt_pi.mpr fun i ↦
      HasFDerivAt.comp (g := fun x : ℝ ↦ f x θ) z
        (hf i).hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
  ext i j
  rw [jacobianMatrix_def, LinearMap.toMatrix_apply, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
    hpi.fderiv, Pi.basisFun_repr, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Effective interaction operator `B = (1 - δ) I + A D_f`. -/
def effectiveOperator {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - δ) • (1 : Matrix n n ℝ) + A * D_f

/-- Definitional unfolding of `effectiveOperator`. -/
theorem effectiveOperator_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f A : Matrix n n ℝ) :
    effectiveOperator δ D_f A = (1 - δ) • (1 : Matrix n n ℝ) + A * D_f := rfl

/-- Entrywise evaluation of `effectiveOperator`. -/
@[simp, grind =]
theorem effectiveOperator_apply {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f A : Matrix n n ℝ) (i j : n) :
    effectiveOperator δ D_f A i j = (1 - δ) * (1 : Matrix n n ℝ) i j + (A * D_f) i j := by
  simp [effectiveOperator]

/-- Under `A = 0`, `effectiveOperator δ D_f 0 = (1 - δ) • 1`. -/
@[simp]
theorem effectiveOperator_zero_right {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f : Matrix n n ℝ) :
    effectiveOperator δ D_f 0 = (1 - δ) • (1 : Matrix n n ℝ) := by
  simp [effectiveOperator]

/-- Under `D_f = 1`, `effectiveOperator δ 1 A = (1 - δ) • 1 + A`. -/
@[simp]
theorem effectiveOperator_one_right {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (A : Matrix n n ℝ) :
    effectiveOperator δ 1 A = (1 - δ) • (1 : Matrix n n ℝ) + A := by
  simp [effectiveOperator]

/-- When `D_f = 1`, applying `effectiveOperator δ 1 A` recovers `linearNetworkStep`. -/
theorem effectiveOperator_one_mulVec_add {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (A : Matrix n n ℝ) (z ε : n → ℝ) :
    effectiveOperator δ 1 A *ᵥ z + ε = linearNetworkStep δ A z ε := by
  simp [effectiveOperator, linearNetworkStep, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Conjugation equivariance of `effectiveOperator` when `Q` is invertible and commutes with
`D_f`. -/
theorem effectiveOperator_conj {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A Q : Matrix n n ℝ) (hQ : IsUnit Q) (hcomm : Commute Q D_f) :
    Q * effectiveOperator δ D_f A * Q⁻¹ = effectiveOperator δ D_f (Q * A * Q⁻¹) := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hcomm_inv : D_f * Q⁻¹ = Q⁻¹ * D_f := by
    calc
      D_f * Q⁻¹ = (Q⁻¹ * Q) * (D_f * Q⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = Q⁻¹ * ((Q * D_f) * Q⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * ((D_f * Q) * Q⁻¹) := by rw [hcomm.eq]
      _ = Q⁻¹ * (D_f * (Q * Q⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * D_f := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [effectiveOperator_def, effectiveOperator_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  congr 1
  calc
    Q * (A * D_f) * Q⁻¹ = Q * A * (D_f * Q⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Q * A * (Q⁻¹ * D_f) := by rw [hcomm_inv]
    _ = Q * A * Q⁻¹ * D_f := by simp only [Matrix.mul_assoc]

end Dynamics

/-! ### Section 3: Trajectories, Path Laws, and Observational Equivalence -/

section ObservationalEquivalence

/-- Recursive state trajectory `{z_t}_{t ≥ 0}` of the nonlinear network model. -/
def nonlinearTrajectory {n Θ : Type*} [Fintype n] (δ : ℝ) (f : ℝ → Θ → ℝ)
    (A : Matrix n n ℝ) (θ : Θ) (s : ℕ → n → ℝ) (z₀ : n → ℝ)
    (ε : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => z₀
  | t + 1 =>
      nonlinearNetworkStep δ f A θ (nonlinearTrajectory δ f A θ s z₀ ε t) (s t) (ε t)

/-- Initial condition of `nonlinearTrajectory`. -/
@[simp]
theorem nonlinearTrajectory_zero {n Θ : Type*} [Fintype n] (δ : ℝ) (f : ℝ → Θ → ℝ)
    (A : Matrix n n ℝ) (θ : Θ) (s : ℕ → n → ℝ) (z₀ : n → ℝ) (ε : ℕ → n → ℝ) :
    nonlinearTrajectory δ f A θ s z₀ ε 0 = z₀ := rfl

/-- One-step recursion of `nonlinearTrajectory`. -/
@[simp]
theorem nonlinearTrajectory_succ {n Θ : Type*} [Fintype n] (δ : ℝ) (f : ℝ → Θ → ℝ)
    (A : Matrix n n ℝ) (θ : Θ) (s : ℕ → n → ℝ) (z₀ : n → ℝ) (ε : ℕ → n → ℝ) (t : ℕ) :
    nonlinearTrajectory δ f A θ s z₀ ε (t + 1) =
      nonlinearNetworkStep δ f A θ (nonlinearTrajectory δ f A θ s z₀ ε t) (s t) (ε t) := rfl

/-- Measurability of the nonlinear trajectory map `(z₀, ε) ↦ {z_t}` when `x ↦ f x θ` is
measurable. -/
theorem measurable_nonlinearTrajectory {n Θ : Type*} [Fintype n] (δ : ℝ) (f : ℝ → Θ → ℝ)
    (A : Matrix n n ℝ) (θ : Θ) (s : ℕ → n → ℝ) (hf : Measurable fun x ↦ f x θ) :
    Measurable (fun p : (n → ℝ) × (ℕ → n → ℝ) ↦ nonlinearTrajectory δ f A θ s p.1 p.2) := by
  refine Measurable.of_eval fun t ↦ ?_
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
      refine Measurable.of_eval fun i ↦ ?_
      simp only [nonlinearTrajectory_succ, nonlinearNetworkStep_apply]
      have h1 : Measurable fun p : (n → ℝ) × (ℕ → n → ℝ) ↦
          (1 - δ) * nonlinearTrajectory δ f A θ s p.1 p.2 t i :=
        measurable_const.mul ((measurable_pi_apply i).comp ih)
      have h2 : Measurable fun p : (n → ℝ) × (ℕ → n → ℝ) ↦
          (A *ᵥ fun j ↦ f (nonlinearTrajectory δ f A θ s p.1 p.2 t j) θ) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul (hf.comp ((measurable_pi_apply j).comp ih))
      have h3 : Measurable fun _ : (n → ℝ) × (ℕ → n → ℝ) ↦ s t i := measurable_const
      have h4 : Measurable fun p : (n → ℝ) × (ℕ → n → ℝ) ↦ p.2 t i :=
        (measurable_pi_apply i).comp ((measurable_pi_apply t).comp measurable_snd)
      exact ((h1.add h2).add h3).add h4

/-- Recursive state trajectory `{z_t}_{t ≥ 0}` of the linearized dynamics
`z_{t+1} = B z_t + ε_t`. -/
def linearTrajectory {n : Type*} [Fintype n] (B : Matrix n n ℝ) (z₀ : n → ℝ)
    (ε : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => z₀
  | t + 1 => B *ᵥ linearTrajectory B z₀ ε t + ε t

/-- Initial condition of `linearTrajectory`. -/
@[simp]
theorem linearTrajectory_zero {n : Type*} [Fintype n] (B : Matrix n n ℝ) (z₀ : n → ℝ)
    (ε : ℕ → n → ℝ) :
    linearTrajectory B z₀ ε 0 = z₀ := rfl

/-- One-step recursion of `linearTrajectory`. -/
@[simp]
theorem linearTrajectory_succ {n : Type*} [Fintype n] (B : Matrix n n ℝ) (z₀ : n → ℝ)
    (ε : ℕ → n → ℝ) (t : ℕ) :
    linearTrajectory B z₀ ε (t + 1) = B *ᵥ linearTrajectory B z₀ ε t + ε t := rfl

/-- Measurability of the linearized trajectory map `(z₀, ε) ↦ {z_t}`. -/
theorem measurable_linearTrajectory {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    Measurable (fun p : (n → ℝ) × (ℕ → n → ℝ) ↦ linearTrajectory B p.1 p.2) := by
  refine Measurable.of_eval fun t ↦ ?_
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
      refine Measurable.of_eval fun i ↦ ?_
      simp only [linearTrajectory_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
      have h1 : Measurable fun p : (n → ℝ) × (ℕ → n → ℝ) ↦
          ∑ j : n, B i j * linearTrajectory B p.1 p.2 t j :=
        Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp ih)
      have h2 : Measurable fun p : (n → ℝ) × (ℕ → n → ℝ) ↦ p.2 t i :=
        (measurable_pi_apply i).comp ((measurable_pi_apply t).comp measurable_snd)
      exact h1.add h2

/-- Conjugating `B` by an invertible matrix `Q` transforms `linearTrajectory` by left
multiplication by `Q` when initial state and shocks are transformed by `Q`. -/
theorem linearTrajectory_conj {n : Type*} [Fintype n] [DecidableEq n]
    (B Q : Matrix n n ℝ) (hQ : IsUnit Q) (z₀ : n → ℝ) (ε : ℕ → n → ℝ) (t : ℕ) :
    Q *ᵥ linearTrajectory B z₀ ε t =
      linearTrajectory (Q * B * Q⁻¹) (Q *ᵥ z₀) (fun k ↦ Q *ᵥ ε k) t := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  induction t with
  | zero => simp
  | succ t ih =>
      rw [linearTrajectory_succ, Matrix.mulVec_add, linearTrajectory_succ, ← ih]
      congr 1
      calc
        Q *ᵥ (B *ᵥ linearTrajectory B z₀ ε t) = (Q * B) *ᵥ linearTrajectory B z₀ ε t := by
          rw [Matrix.mulVec_mulVec]
        _ = (Q * B * (Q⁻¹ * Q)) *ᵥ linearTrajectory B z₀ ε t := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
        _ = (Q * B * Q⁻¹) *ᵥ (Q *ᵥ linearTrajectory B z₀ ε t) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Probability law `P_{A, θ}` induced on path space `ℕ → (n → ℝ)` by `nonlinearTrajectory`. -/
def nonlinearPathLaw {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (s : ℕ → n → ℝ)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ))) : Measure (ℕ → n → ℝ) :=
  μ.map (fun p ↦ nonlinearTrajectory δ f A θ s p.1 p.2)

/-- Definitional unfolding of `nonlinearPathLaw`. -/
theorem nonlinearPathLaw_def {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (A : Matrix n n ℝ) (θ : Θ) (s : ℕ → n → ℝ)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ))) :
    nonlinearPathLaw δ f A θ s μ =
      μ.map (fun p ↦ nonlinearTrajectory δ f A θ s p.1 p.2) := rfl

/-- Probability law induced on path space `ℕ → (n → ℝ)` by `linearTrajectory`. -/
def linearPathLaw {n : Type*} [Fintype n] (B : Matrix n n ℝ)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ))) : Measure (ℕ → n → ℝ) :=
  μ.map (fun p ↦ linearTrajectory B p.1 p.2)

/-- Definitional unfolding of `linearPathLaw`. -/
theorem linearPathLaw_def {n : Type*} [Fintype n] (B : Matrix n n ℝ)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ))) :
    linearPathLaw B μ = μ.map (fun p ↦ linearTrajectory B p.1 p.2) := rfl

/-- Observational equivalence of two nonlinear network parameterizations `(A, θ)` and `(A', θ')`:
equality of their induced path laws `P_{A, θ} = P_{A', θ'}`. -/
def ObservationallyEquivalent {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (s : ℕ → n → ℝ)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ)))
    (A : Matrix n n ℝ) (θ : Θ) (A' : Matrix n n ℝ) (θ' : Θ) : Prop :=
  nonlinearPathLaw δ f A θ s μ = nonlinearPathLaw δ f A' θ' s μ

/-- Definitional unfolding of `ObservationallyEquivalent`. -/
theorem observationallyEquivalent_def {n Θ : Type*} [Fintype n] (δ : ℝ)
    (f : ℝ → Θ → ℝ) (s : ℕ → n → ℝ)
    (μ : Measure ((n → ℝ) × (ℕ → n → ℝ)))
    (A : Matrix n n ℝ) (θ : Θ) (A' : Matrix n n ℝ) (θ' : Θ) :
    ObservationallyEquivalent δ f s μ A θ A' θ' ↔
      nonlinearPathLaw δ f A θ s μ = nonlinearPathLaw δ f A' θ' s μ := Iff.rfl

/-- Observational equivalence of two interaction matrices `A` and `A'` in the linearized model
`z_{t+1} = B z_t + ε_t`. -/
def LinearObservationallyEquivalent {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f : Matrix n n ℝ) (μ : Measure ((n → ℝ) × (ℕ → n → ℝ)))
    (A A' : Matrix n n ℝ) : Prop :=
  linearPathLaw (effectiveOperator δ D_f A) μ =
    linearPathLaw (effectiveOperator δ D_f A') μ

/-- Definitional unfolding of `LinearObservationallyEquivalent`. -/
theorem linearObservationallyEquivalent_def {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f : Matrix n n ℝ) (μ : Measure ((n → ℝ) × (ℕ → n → ℝ)))
    (A A' : Matrix n n ℝ) :
    LinearObservationallyEquivalent δ D_f μ A A' ↔
      linearPathLaw (effectiveOperator δ D_f A) μ =
        linearPathLaw (effectiveOperator δ D_f A') μ := Iff.rfl

end ObservationalEquivalence

/-! ### Section 4: Discrete Lyapunov Equation, Exchangeability, and Spectral Dispersion -/

section IdentificationObjects

/-- Discrete Lyapunov equation `S = B S Bᵀ + Ω` for stationary state covariance `S`. -/
def IsDiscreteLyapunovSol {n : Type*} [Fintype n]
    (B Ω S : Matrix n n ℝ) : Prop :=
  S = B * S * Bᵀ + Ω

/-- Definitional unfolding of `IsDiscreteLyapunovSol`. -/
theorem isDiscreteLyapunovSol_def {n : Type*} [Fintype n]
    (B Ω S : Matrix n n ℝ) :
    IsDiscreteLyapunovSol B Ω S ↔ S = B * S * Bᵀ + Ω := Iff.rfl

/-- Equivalence between `IsDiscreteLyapunovSol B Ω S` and `Matrix.steinLinearMap Bᵀ S = Ω`. -/
theorem isDiscreteLyapunovSol_iff_steinLinearMap {n : Type*} [Fintype n]
    (B Ω S : Matrix n n ℝ) :
    IsDiscreteLyapunovSol B Ω S ↔ Matrix.steinLinearMap Bᵀ S = Ω := by
  rw [isDiscreteLyapunovSol_def, Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  constructor
  · intro h
    nth_rw 1 [h]
    abel
  · intro h
    rw [← h]
    abel

/-- Orthogonal conjugation preserves discrete Lyapunov solutions. -/
theorem isDiscreteLyapunovSol_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (B Ω S Q : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) (hsol : IsDiscreteLyapunovSol B Ω S) :
    IsDiscreteLyapunovSol (Q * B * Qᵀ) (Q * Ω * Qᵀ) (Q * S * Qᵀ) := by
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  rw [isDiscreteLyapunovSol_def] at hsol ⊢
  conv_lhs => rw [hsol]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  congr 1
  symm
  calc
    Q * (B * (Qᵀ * (Q * (S * (Qᵀ * (Q * (Bᵀ * Qᵀ)))))))
        = Q * (B * ((Qᵀ * Q) * (S * ((Qᵀ * Q) * (Bᵀ * Qᵀ))))) := by simp only [Matrix.mul_assoc]
    _ = Q * (B * (S * (Bᵀ * Qᵀ))) := by rw [hQt, Matrix.one_mul, Matrix.one_mul]

/-- Exchangeable covariance matrix `σ² I + τ² 𝟏 𝟏ᵀ`. -/
def exchangeableMatrix (n : Type*) [DecidableEq n] (σSq τSq : ℝ) : Matrix n n ℝ :=
  σSq • (1 : Matrix n n ℝ) + τSq • Matrix.of (fun _ _ : n ↦ (1 : ℝ))

/-- Definitional unfolding of `exchangeableMatrix`. -/
theorem exchangeableMatrix_def (n : Type*) [DecidableEq n] (σSq τSq : ℝ) :
    exchangeableMatrix n σSq τSq =
      σSq • (1 : Matrix n n ℝ) + τSq • Matrix.of (fun _ _ : n ↦ (1 : ℝ)) := rfl

/-- Entrywise evaluation of `exchangeableMatrix`. -/
@[simp, grind =]
theorem exchangeableMatrix_apply {n : Type*} [DecidableEq n] (σSq τSq : ℝ) (i j : n) :
    exchangeableMatrix n σSq τSq i j = σSq * (if i = j then 1 else 0) + τSq := by
  simp [exchangeableMatrix, Matrix.one_apply]

/-- `exchangeableMatrix n σSq τSq` is symmetric. -/
theorem isSymm_exchangeableMatrix (n : Type*) [DecidableEq n] (σSq τSq : ℝ) :
    (exchangeableMatrix n σSq τSq).IsSymm := by
  ext i j
  simp [eq_comm]

/-- `exchangeableMatrix n σSq τSq` is Hermitian. -/
theorem isHermitian_exchangeableMatrix (n : Type*) [DecidableEq n] (σSq τSq : ℝ) :
    (exchangeableMatrix n σSq τSq).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_exchangeableMatrix n σSq τSq)

/-- Spatial/reduced-form covariance operator `Σ_U = σ² (I - ρ A)⁻¹ (I - ρ Aᵀ)⁻¹`. -/
def spatialCovOperator {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ρ σSq : ℝ) : Matrix n n ℝ :=
  σSq • ((1 - ρ • A)⁻¹ * (1 - ρ • Aᵀ)⁻¹)

/-- Definitional unfolding of `spatialCovOperator`. -/
theorem spatialCovOperator_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ρ σSq : ℝ) :
    spatialCovOperator A ρ σSq = σSq • ((1 - ρ • A)⁻¹ * (1 - ρ • Aᵀ)⁻¹) := rfl

/-- Arithmetic mean `(1 / n) ∑_k λ_k` of a finite family of eigenvalues. -/
def spectralMean {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, lam k

/-- Definitional unfolding of `spectralMean`. -/
theorem spectralMean_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    spectralMean lam = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, lam k := rfl

/-- Spectral dispersion `D(A) = (1 / n) ∑_k (λ_k - λ̄)²`. -/
def spectralDispersion {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, (lam k - spectralMean lam) ^ 2

/-- Definitional unfolding of `spectralDispersion`. -/
theorem spectralDispersion_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    spectralDispersion lam =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, (lam k - spectralMean lam) ^ 2 := rfl

/-- Spectral dispersion is always nonnegative. -/
theorem spectralDispersion_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    0 ≤ spectralDispersion lam := by
  rw [spectralDispersion_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a nonempty index type, spectral dispersion vanishes if and only if all eigenvalues are
equal to their mean. -/
theorem spectralDispersion_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ι → ℝ) :
    spectralDispersion lam = 0 ↔ ∀ k : ι, lam k = spectralMean lam := by
  rw [spectralDispersion_def]
  have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

end IdentificationObjects

/-! ### Sections 5--7: Moments, Estimators, Norms, and Test Statistics -/

section EstimationAndTesting

/-- Population moment function `M(A) = Γ₁ - [(1 - δ) I + A D_f] Γ₀`. -/
def popMoment {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀ Γ₁ A : Matrix n n ℝ) : Matrix n n ℝ :=
  Γ₁ - effectiveOperator δ D_f A * Γ₀

/-- Definitional unfolding of `popMoment`. -/
theorem popMoment_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀ Γ₁ A : Matrix n n ℝ) :
    popMoment δ D_f Γ₀ Γ₁ A = Γ₁ - effectiveOperator δ D_f A * Γ₀ := rfl

/-- Sample second-moment matrix `Γ̂₀ = (1 / T) ∑_{t=0}^{T-1} z_t z_tᵀ` (`0` when `T = 0`). -/
def sampleCov {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) : Matrix n n ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (z t.val) (z t.val)

/-- Definitional unfolding of `sampleCov`. -/
theorem sampleCov_def {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) :
    sampleCov z T = (T : ℝ)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (z t.val) (z t.val) := rfl

/-- At `T = 0`, `sampleCov` vanishes. -/
@[simp]
theorem sampleCov_zero {n : Type*} (z : ℕ → n → ℝ) :
    sampleCov z 0 = 0 := by
  simp [sampleCov]

/-- `sampleCov z T` is symmetric. -/
theorem isSymm_sampleCov {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) :
    (sampleCov z T).IsSymm := by
  ext i j
  simp [sampleCov, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Sample lag-1 autocovariance matrix `Γ̂₁ = (1 / T) ∑_{t=0}^{T-1} z_{t+1} z_tᵀ`
(`0` when `T = 0`). -/
def sampleLagCov {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) : Matrix n n ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (z (t.val + 1)) (z t.val)

/-- Definitional unfolding of `sampleLagCov`. -/
theorem sampleLagCov_def {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) :
    sampleLagCov z T =
      (T : ℝ)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (z (t.val + 1)) (z t.val) := rfl

/-- At `T = 0`, `sampleLagCov` vanishes. -/
@[simp]
theorem sampleLagCov_zero {n : Type*} (z : ℕ → n → ℝ) :
    sampleLagCov z 0 = 0 := by
  simp [sampleLagCov]

/-- Sample moment function `M̂(A) = Γ̂₁ - [(1 - δ) I + A D_f] Γ̂₀`. -/
def sampleMoment {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀_hat Γ₁_hat A : Matrix n n ℝ) : Matrix n n ℝ :=
  Γ₁_hat - effectiveOperator δ D_f A * Γ₀_hat

/-- Definitional unfolding of `sampleMoment`. -/
theorem sampleMoment_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀_hat Γ₁_hat A : Matrix n n ℝ) :
    sampleMoment δ D_f Γ₀_hat Γ₁_hat A = Γ₁_hat - effectiveOperator δ D_f A * Γ₀_hat := rfl

/-- Affine difference identity `M̂(A) - M̂(A₀) = -(A - A₀) D_f Γ̂₀`. -/
theorem sampleMoment_sub {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀_hat Γ₁_hat A A₀ : Matrix n n ℝ) :
    sampleMoment δ D_f Γ₀_hat Γ₁_hat A - sampleMoment δ D_f Γ₀_hat Γ₁_hat A₀ =
      -((A - A₀) * D_f * Γ₀_hat) := by
  rw [sampleMoment_def, sampleMoment_def]
  calc
    Γ₁_hat - effectiveOperator δ D_f A * Γ₀_hat -
        (Γ₁_hat - effectiveOperator δ D_f A₀ * Γ₀_hat)
        = (effectiveOperator δ D_f A₀ - effectiveOperator δ D_f A) * Γ₀_hat := by
          rw [Matrix.sub_mul]
          abel
    _ = -((effectiveOperator δ D_f A - effectiveOperator δ D_f A₀) * Γ₀_hat) := by
          rw [← Matrix.neg_mul, neg_sub]
    _ = -((A - A₀) * D_f * Γ₀_hat) := by
          rw [effectiveOperator_def, effectiveOperator_def, add_sub_add_left_eq_sub,
            ← Matrix.sub_mul]

/-- Weighted squared vectorization norm `‖X‖_W² = vec(X)ᵀ W vec(X)`. -/
def weightedVecNormSq {n : Type*} [Fintype n]
    (W : Matrix (n × n) (n × n) ℝ) (X : Matrix n n ℝ) : ℝ :=
  X.vec ⬝ᵥ (W *ᵥ X.vec)

/-- Definitional unfolding of `weightedVecNormSq`. -/
theorem weightedVecNormSq_def {n : Type*} [Fintype n]
    (W : Matrix (n × n) (n × n) ℝ) (X : Matrix n n ℝ) :
    weightedVecNormSq W X = X.vec ⬝ᵥ (W *ᵥ X.vec) := rfl

/-- When `W` is positive semidefinite, `weightedVecNormSq W X ≥ 0`. -/
theorem weightedVecNormSq_nonneg {n : Type*} [Fintype n]
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosSemidef) (X : Matrix n n ℝ) :
    0 ≤ weightedVecNormSq W X :=
  hW.dotProduct_mulVec_nonneg X.vec

/-- Sample GMM / minimum-distance objective `‖M̂(A)‖_W²`. -/
def gmmObjective {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀_hat Γ₁_hat : Matrix n n ℝ)
    (W : Matrix (n × n) (n × n) ℝ) (A : Matrix n n ℝ) : ℝ :=
  weightedVecNormSq W (sampleMoment δ D_f Γ₀_hat Γ₁_hat A)

/-- Definitional unfolding of `gmmObjective`. -/
theorem gmmObjective_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀_hat Γ₁_hat : Matrix n n ℝ)
    (W : Matrix (n × n) (n × n) ℝ) (A : Matrix n n ℝ) :
    gmmObjective δ D_f Γ₀_hat Γ₁_hat W A =
      weightedVecNormSq W (sampleMoment δ D_f Γ₀_hat Γ₁_hat A) := rfl

/-- Population GMM objective `‖M(A)‖_W²`. -/
def popGmmObjective {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀ Γ₁ : Matrix n n ℝ)
    (W : Matrix (n × n) (n × n) ℝ) (A : Matrix n n ℝ) : ℝ :=
  weightedVecNormSq W (popMoment δ D_f Γ₀ Γ₁ A)

/-- Definitional unfolding of `popGmmObjective`. -/
theorem popGmmObjective_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀ Γ₁ : Matrix n n ℝ)
    (W : Matrix (n × n) (n × n) ℝ) (A : Matrix n n ℝ) :
    popGmmObjective δ D_f Γ₀ Γ₁ W A =
      weightedVecNormSq W (popMoment δ D_f Γ₀ Γ₁ A) := rfl

/-- Per-period vectorized moment function
`g_t(A) = vec(z_{t+1} z_tᵀ - [(1 - δ)I + A D_f] z_t z_tᵀ)`. -/
def momentVec {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f A : Matrix n n ℝ) (z_curr z_next : n → ℝ) : n × n → ℝ :=
  (Matrix.vecMulVec z_next z_curr -
    effectiveOperator δ D_f A * Matrix.vecMulVec z_curr z_curr).vec

/-- Definitional unfolding of `momentVec`. -/
theorem momentVec_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f A : Matrix n n ℝ) (z_curr z_next : n → ℝ) :
    momentVec δ D_f A z_curr z_next =
      (Matrix.vecMulVec z_next z_curr -
        effectiveOperator δ D_f A * Matrix.vecMulVec z_curr z_curr).vec := rfl

/-- Sample average of `momentVec` over `Fin T` equals `(sampleMoment ...).vec`. -/
theorem mean_momentVec_eq_sampleMoment_vec {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A : Matrix n n ℝ) (z : ℕ → n → ℝ) (T : ℕ) :
    ((T : ℝ)⁻¹ • ∑ t : Fin T, momentVec δ D_f A (z t.val) (z (t.val + 1))) =
      (sampleMoment δ D_f (sampleCov z T) (sampleLagCov z T) A).vec := by
  have hlin : (T : ℝ)⁻¹ • ∑ t : Fin T,
      (Matrix.vecMulVec (z (t.val + 1)) (z t.val) -
        effectiveOperator δ D_f A * Matrix.vecMulVec (z t.val) (z t.val)) =
      sampleMoment δ D_f (sampleCov z T) (sampleLagCov z T) A := by
    rw [Finset.sum_sub_distrib, smul_sub, ← Finset.mul_sum, ← Matrix.mul_smul,
      sampleMoment_def, sampleLagCov_def, sampleCov_def]
  simp only [momentVec_def, ← Matrix.coe_vecLinearEquiv]
  rw [← map_sum, ← map_smul, hlin]

/-- Jacobian matrix `G = ∂E[g_t(A)]/∂vec(A)ᵀ = -((Γ₀ᵀ D_fᵀ) ⊗ₖ I_n)`. -/
def gmmJacobian {n : Type*} [Fintype n] [DecidableEq n]
    (D_f Γ₀ : Matrix n n ℝ) : Matrix (n × n) (n × n) ℝ :=
  -((Γ₀ᵀ * D_fᵀ) ⊗ₖ (1 : Matrix n n ℝ))

/-- Definitional unfolding of `gmmJacobian`. -/
theorem gmmJacobian_def {n : Type*} [Fintype n] [DecidableEq n]
    (D_f Γ₀ : Matrix n n ℝ) :
    gmmJacobian D_f Γ₀ = -((Γ₀ᵀ * D_fᵀ) ⊗ₖ (1 : Matrix n n ℝ)) := rfl

/-- When `Γ₀` is symmetric, `gmmJacobian D_f Γ₀ = -((Γ₀ D_fᵀ) ⊗ₖ I_n)`. -/
theorem gmmJacobian_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    (D_f Γ₀ : Matrix n n ℝ) (hΓ : Γ₀.IsSymm) :
    gmmJacobian D_f Γ₀ = -((Γ₀ * D_fᵀ) ⊗ₖ (1 : Matrix n n ℝ)) := by
  rw [gmmJacobian_def, hΓ.eq]

/-- Exact Kronecker-vectorization linearization `vec(M̂(A)) - vec(M̂(A₀)) = Ĝ_T *ᵥ vec(A - A₀)`. -/
theorem sampleMoment_vec_sub {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f Γ₀_hat Γ₁_hat A A₀ : Matrix n n ℝ) :
    (sampleMoment δ D_f Γ₀_hat Γ₁_hat A).vec -
      (sampleMoment δ D_f Γ₀_hat Γ₁_hat A₀).vec =
        gmmJacobian D_f Γ₀_hat *ᵥ (A - A₀).vec := by
  rw [← Matrix.vec_sub, sampleMoment_sub, gmmJacobian_def, Matrix.neg_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rfl

/-- Entrywise `ℓ₁` matrix norm `‖A‖₁ = ∑_{i, j} |A_{ij}|`. -/
def entryL1Norm {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, |A i j|

/-- Definitional unfolding of `entryL1Norm`. -/
theorem entryL1Norm_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    entryL1Norm A = ∑ i : n, ∑ j : n, |A i j| := rfl

/-- `entryL1Norm` is nonnegative. -/
theorem entryL1Norm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ entryL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Maximum row-sum norm `max_i ∑_j |A_{ij}|`. -/
def maxRowSumNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  sSup (Set.range fun i : n ↦ ∑ j : n, |A i j|)

/-- Definitional unfolding of `maxRowSumNorm`. -/
theorem maxRowSumNorm_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    maxRowSumNorm A = sSup (Set.range fun i : n ↦ ∑ j : n, |A i j|) := rfl

/-- On a nonempty index type, `maxRowSumNorm A ≤ C` holds iff every row sum is at most `C`. -/
theorem maxRowSumNorm_le_iff {n : Type*} [Fintype n] [Nonempty n] (A : Matrix n n ℝ) (C : ℝ) :
    maxRowSumNorm A ≤ C ↔ ∀ i : n, ∑ j : n, |A i j| ≤ C := by
  rw [maxRowSumNorm_def, csSup_le_iff (Set.toFinite _).bddAbove (Set.range_nonempty _)]
  simp

/-- Entrywise maximum norm `‖X‖_max = max_{i, j} |X_{ij}|`. -/
def entryMaxNorm {n : Type*} (X : Matrix n n ℝ) : ℝ :=
  sSup (Set.range fun p : n × n ↦ |X p.1 p.2|)

/-- Definitional unfolding of `entryMaxNorm`. -/
theorem entryMaxNorm_def {n : Type*} (X : Matrix n n ℝ) :
    entryMaxNorm X = sSup (Set.range fun p : n × n ↦ |X p.1 p.2|) := rfl

/-- On a nonempty finite index type, `entryMaxNorm X ≤ C` holds iff every `|X i j| ≤ C`. -/
theorem entryMaxNorm_le_iff {n : Type*} [Finite n] [Nonempty n] (X : Matrix n n ℝ) (C : ℝ) :
    entryMaxNorm X ≤ C ↔ ∀ i j : n, |X i j| ≤ C := by
  rw [entryMaxNorm_def, csSup_le_iff (Set.toFinite _).bddAbove (Set.range_nonempty _)]
  exact ⟨fun h i j ↦ h _ ⟨(i, j), rfl⟩, by rintro h _ ⟨⟨i, j⟩, rfl⟩; exact h i j⟩

/-- High-dimensional `ℓ₁`-regularized (Lasso) minimum-distance objective
`‖M̂(A)‖_F² + λ ‖A‖₁`. -/
def lassoObjective {n : Type*} [Fintype n] [DecidableEq n] (δ lam : ℝ)
    (D_f Γ₀_hat Γ₁_hat A : Matrix n n ℝ) : ℝ :=
  ‖sampleMoment δ D_f Γ₀_hat Γ₁_hat A‖ ^ 2 + lam * entryL1Norm A

/-- Definitional unfolding of `lassoObjective`. -/
theorem lassoObjective_def {n : Type*} [Fintype n] [DecidableEq n] (δ lam : ℝ)
    (D_f Γ₀_hat Γ₁_hat A : Matrix n n ℝ) :
    lassoObjective δ lam D_f Γ₀_hat Γ₁_hat A =
      ‖sampleMoment δ D_f Γ₀_hat Γ₁_hat A‖ ^ 2 + lam * entryL1Norm A := rfl

/-- Real-valued spectral radius `ρ(M) = sup { ‖μ‖ : μ ∈ spectrum ℂ M }` of a real square matrix. -/
def spectralRadiusReal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ℝ :=
  sSup (norm '' spectrum ℂ (M.map Complex.ofRealHom))

/-- Definitional unfolding of `spectralRadiusReal`. -/
theorem spectralRadiusReal_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    spectralRadiusReal M = sSup (norm '' spectrum ℂ (M.map Complex.ofRealHom)) := rfl

/-- Deviation matrix `Δ = Γ₁ - (1 - δ) Γ₀` for testing `H₀ : A = 0`. -/
def deviationMatrix {n : Type*} (δ : ℝ) (Γ₀ Γ₁ : Matrix n n ℝ) : Matrix n n ℝ :=
  Γ₁ - (1 - δ) • Γ₀

/-- Definitional unfolding of `deviationMatrix`. -/
theorem deviationMatrix_def {n : Type*} (δ : ℝ) (Γ₀ Γ₁ : Matrix n n ℝ) :
    deviationMatrix δ Γ₀ Γ₁ = Γ₁ - (1 - δ) • Γ₀ := rfl

/-- Evaluating `popMoment` at `A = 0` equals `deviationMatrix`. -/
@[simp]
theorem popMoment_zero {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀ Γ₁ : Matrix n n ℝ) :
    popMoment δ D_f Γ₀ Γ₁ 0 = deviationMatrix δ Γ₀ Γ₁ := by
  simp [popMoment, deviationMatrix]

/-- Frobenius-norm test statistic `T_n = ‖Δ̂‖_F² = tr(Δ̂ᵀ Δ̂)`. -/
def frobTestStat {n : Type*} [Fintype n] (Δ_hat : Matrix n n ℝ) : ℝ :=
  ‖Δ_hat‖ ^ 2

/-- Definitional unfolding of `frobTestStat`. -/
theorem frobTestStat_def {n : Type*} [Fintype n] (Δ_hat : Matrix n n ℝ) :
    frobTestStat Δ_hat = ‖Δ_hat‖ ^ 2 := rfl

/-- `frobTestStat` is always nonnegative. -/
theorem frobTestStat_nonneg {n : Type*} [Fintype n] (Δ_hat : Matrix n n ℝ) :
    0 ≤ frobTestStat Δ_hat :=
  sq_nonneg _

/-- Spectral-radius test statistic `S_n = max_k |λ_k(Δ̂)|`. -/
def specTestStat {n : Type*} [Fintype n] [DecidableEq n]
    (Δ_hat : Matrix n n ℝ) : ℝ :=
  spectralRadiusReal Δ_hat

/-- Definitional unfolding of `specTestStat`. -/
theorem specTestStat_def {n : Type*} [Fintype n] [DecidableEq n]
    (Δ_hat : Matrix n n ℝ) :
    specTestStat Δ_hat = spectralRadiusReal Δ_hat := rfl

/-- Standardized Mahalanobis/Wald quadratic-form test statistic `vec(Δ̂)ᵀ V⁻¹ vec(Δ̂)`. -/
def waldTestStat {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix (n × n) (n × n) ℝ) (Δ_hat : Matrix n n ℝ) : ℝ :=
  ProbabilityTheory.mahalanobisForm V (WithLp.toLp 2 Δ_hat.vec)

/-- Definitional unfolding of `waldTestStat`. -/
theorem waldTestStat_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix (n × n) (n × n) ℝ) (Δ_hat : Matrix n n ℝ) :
    waldTestStat V Δ_hat =
      ProbabilityTheory.mahalanobisForm V (WithLp.toLp 2 Δ_hat.vec) := rfl

end EstimationAndTesting

end Papers.arxiv_2604_04961
