module

public import PaperLib.LinearAlgebra.QuantumInformation.CyclicNNCircuit
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumTangentKernel
public import PaperLib.Probability.SelfNormalized.ConfidenceEllipsoid
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.QuantumInformation.Defs
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqi Huang, Vincent Y. F Tan, Sharu Theresa
   Jose, "Quantum-Enhanced Neural Contextual Bandit Algorithms", arXiv:2601.02870 (v1),
   https://arxiv.org/abs/2601.02870v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Core Definitions, Assumptions, and QNTK-UCB Algorithm

Defines the problem setup, QNN architecture interface, Gram matrices, standing assumptions,
quantum effective dimension (`def:q-eff-dim`), and QNTK-UCB algorithm (`alg:qntk-ucb`) for
*Quantum-Enhanced Neural Contextual Bandit Algorithms* (`arXiv:2601.02870v1`), together with its
canonical instantiation on `QuantumInformation.cyclicNNCircuit`.
-/

public section

namespace Papers.arxiv_2601_02870

open Filter MeasureTheory ProbabilityTheory QuantumInformation Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

section QNNSetup

/-- Width-indexed Quantum Neural Network (QNN) architecture over `d`-dimensional contexts, acting
on `m` qubits with `numParams m` parameters, `numObs m` local observables, output normalization
`outputNorm m`, and QNTK normalization `kernelNorm m`. -/
structure QNNArchitecture (d : ℕ) where
  /-- Number of trainable parameters `p = p(m)` at width `m`. -/
  numParams : ℕ → ℕ
  /-- Circuit depth `L = L(m)` at width `m`. -/
  depth : ℕ → ℕ
  /-- Number of local observables `κ(m)` at width `m`. -/
  numObs : ℕ → ℕ
  /-- Initial quantum state `|0^m⟩` or normalized reference state on `m` qubits. -/
  initState : ∀ m, QubitSpace m
  /-- Data-dependent parameterized quantum circuit at width `m` and context `x`. -/
  circuit : ∀ m, EuclideanSpace ℝ (Fin d) → List (CircuitBlock m (numParams m))
  /-- Local observables `O_k` measured at width `m`. -/
  obs : ∀ m, Fin (numObs m) → QubitSpace m →ₗ[ℂ] QubitSpace m
  /-- Qubit supports for the local observables `O_k`. -/
  obsSupp : ∀ m, Fin (numObs m) → Finset (Fin m)
  /-- Output normalization `N(m)`. -/
  outputNorm : ℕ → ℝ
  /-- QNTK normalization `N_K(m)`. -/
  kernelNorm : ℕ → ℝ

/-- Structural regularity of a width-indexed QNN architecture: normalized initial state, local
symmetric contraction observables, and strictly positive normalizations at positive widths. -/
structure IsValidQNNArchitecture {d : ℕ} (arch : QNNArchitecture d) : Prop where
  /-- Initial state has unit norm. -/
  initState_normalized : ∀ m, IsNormalizedState (arch.initState m)
  /-- Each observable `O_k` acts nontrivially only on `obsSupp m k`. -/
  obs_supported : ∀ m k, HasQubitSupport (arch.obsSupp m k) (arch.obs m k)
  /-- Each observable `O_k` is Hermitian / symmetric. -/
  obs_symmetric : ∀ m k, (arch.obs m k).IsSymmetric
  /-- Each observable `O_k` has spectrum bounded by `1` (`‖O_k ψ‖ ≤ ‖ψ‖`). -/
  obs_norm_le : ∀ m k ψ, ‖arch.obs m k ψ‖ ≤ ‖ψ‖
  /-- Positive output normalization `N(m) > 0` for `m > 0`. -/
  outputNorm_pos : ∀ m, 0 < m → 0 < arch.outputNorm m
  /-- Positive kernel normalization `N_K(m) > 0` for `m > 0`. -/
  kernelNorm_pos : ∀ m, 0 < m → 0 < arch.kernelNorm m

/-- Local single-observable expectation `f_k(x; θ) = ⟨ψ₀ | U(θ, x)† O_k U(θ, x) | ψ₀⟩`. -/
noncomputable def qnnSiteOutput {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ)
    (k : Fin (arch.numObs m)) : ℝ :=
  circuitObsExpectation (arch.initState m) (arch.circuit m x) (arch.obs m k) θ

/-- Definitional expansion of `qnnSiteOutput`. -/
lemma qnnSiteOutput_def {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ)
    (k : Fin (arch.numObs m)) :
    qnnSiteOutput arch m x θ k =
      circuitObsExpectation (arch.initState m) (arch.circuit m x) (arch.obs m k) θ := by rfl

/-- Pointwise evaluation of `qnnSiteOutput`. -/
@[simp] lemma qnnSiteOutput_apply {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ)
    (k : Fin (arch.numObs m)) :
    qnnSiteOutput arch m x θ k =
      circuitObsExpectation (arch.initState m) (arch.circuit m x) (arch.obs m k) θ := by rfl

/-- QNN model output `f(x; θ) = (1 / N(m)) ∑_k f_k(x; θ)` (`sn-article.tex`, Eq. (4)). -/
noncomputable def qnnModelOutput {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ) : ℝ :=
  qnnOutput (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m) θ

/-- Definitional expansion of `qnnModelOutput`. -/
lemma qnnModelOutput_def {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    qnnModelOutput arch m x =
      qnnOutput (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m) := by rfl

/-- Pointwise evaluation of `qnnModelOutput`. -/
@[simp] lemma qnnModelOutput_apply {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ) :
    qnnModelOutput arch m x θ =
      qnnOutput (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m) θ := by
  rfl

/-- Centered QNN output `f̃(x; θ) = f(x; θ) - f(x; θ₀)` (`sn-article.tex`, Section A). -/
noncomputable def qnnCenteredOutput {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (θ₀ : Fin (arch.numParams m) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : Fin (arch.numParams m) → ℝ) : ℝ :=
  qnnModelOutput arch m x θ - qnnModelOutput arch m x θ₀

/-- Definitional expansion of `qnnCenteredOutput`. -/
lemma qnnCenteredOutput_def {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (θ₀ : Fin (arch.numParams m) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qnnCenteredOutput arch m θ₀ x =
      fun θ ↦ qnnModelOutput arch m x θ - qnnModelOutput arch m x θ₀ := by
  rfl

/-- Pointwise evaluation of `qnnCenteredOutput`. -/
@[simp] lemma qnnCenteredOutput_apply {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (θ₀ : Fin (arch.numParams m) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (θ : Fin (arch.numParams m) → ℝ) :
    qnnCenteredOutput arch m θ₀ x θ = qnnModelOutput arch m x θ - qnnModelOutput arch m x θ₀ := by
  rfl

/-- Centering ensures `f̃(x; θ₀) = 0` (`sn-article.tex`, Section A). -/
theorem qnnCenteredOutput_self {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (θ₀ : Fin (arch.numParams m) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qnnCenteredOutput arch m θ₀ x θ₀ = 0 := sub_self _

/-- QNN parameter gradient `∇_θ f(x; θ) ∈ EuclideanSpace ℝ (Fin (numParams m))`. -/
noncomputable def qnnModelGrad {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ) :
    EuclideanSpace ℝ (Fin (arch.numParams m)) :=
  qnnGrad (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m) θ

/-- Pointwise coordinate evaluation of `qnnModelGrad`. -/
@[simp] lemma qnnModelGrad_apply {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ)
    (i : Fin (arch.numParams m)) :
    (qnnModelGrad arch m x θ).ofLp i =
      qnnPartialDeriv (arch.outputNorm m) (arch.initState m) (arch.circuit m x)
        (arch.obs m) θ i := by
  exact qnnGrad_apply (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m) θ i

/-- Centering preserves all partial derivatives at every `θ` (`sn-article.tex`, Section A). -/
theorem deriv_qnnCenteredOutput_eq {d : ℕ} (arch : QNNArchitecture d)
    (harch : IsValidQNNArchitecture arch) (m : ℕ) (θ₀ : Fin (arch.numParams m) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin (arch.numParams m) → ℝ)
    (i : Fin (arch.numParams m)) :
    deriv (fun t ↦ qnnCenteredOutput arch m θ₀ x (Function.update θ i t)) (θ i) =
      (qnnModelGrad arch m x θ).ofLp i := by
  have hd : HasDerivAt (fun t ↦ qnnModelOutput arch m x (Function.update θ i t))
      (qnnPartialDeriv (arch.outputNorm m) (arch.initState m) (arch.circuit m x) (arch.obs m)
        (Function.update θ i (θ i)) i) (θ i) :=
    hasDerivAt_qnnOutput (arch.outputNorm m) (arch.initState m) (arch.circuit m x)
      (harch.obs_symmetric m) θ i (θ i)
  have hdc : HasDerivAt (fun t ↦ qnnCenteredOutput arch m θ₀ x (Function.update θ i t))
      ((qnnModelGrad arch m x θ).ofLp i) (θ i) := by
    simpa only [qnnCenteredOutput_apply, qnnModelGrad_apply, Function.update_eq_self] using
      hd.sub_const (qnnModelOutput arch m x θ₀)
  exact hdc.deriv

/-- QNTK tangent feature map `φ(x) = (1 / √N_K(m)) ∇_θ f(x; θ₀)` (`sn-article.tex`, Eq. (10)). -/
noncomputable def qnnInitFeatureMap {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    EuclideanSpace ℝ (Fin (arch.numParams m)) :=
  qnnFeatureMap (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
    (arch.circuit m x) (arch.obs m) θ₀

/-- Definitional expansion of `qnnInitFeatureMap`. -/
lemma qnnInitFeatureMap_def {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    qnnInitFeatureMap arch m x θ₀ =
      qnnFeatureMap (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
        (arch.circuit m x) (arch.obs m) θ₀ := by rfl

/-- Coordinate evaluation of `qnnInitFeatureMap`. -/
@[simp] lemma qnnInitFeatureMap_apply {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ)
    (i : Fin (arch.numParams m)) :
    (qnnInitFeatureMap arch m x θ₀).ofLp i =
      (1 / Real.sqrt (arch.kernelNorm m)) * (qnnModelGrad arch m x θ₀).ofLp i := by
  rw [qnnInitFeatureMap_def, qnnFeatureMap_apply, qnnModelGrad_apply]

/-- Empirical QNTK `K̂_{θ₀}(x, x') = (1 / N_K(m)) ⟨∇_θ f(x; θ₀), ∇_θ f(x'; θ₀)⟩`
(`sn-article.tex`, Eq. (5)). -/
noncomputable def qnnEmpiricalKernel {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) : ℝ :=
  empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
    (arch.circuit m x) (arch.circuit m x') (arch.obs m) θ₀

/-- Definitional expansion of `qnnEmpiricalKernel`. -/
lemma qnnEmpiricalKernel_def {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    qnnEmpiricalKernel arch m x x' θ₀ =
      empiricalQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
        (arch.circuit m x) (arch.circuit m x') (arch.obs m) θ₀ := by rfl

/-- Feature-space inner product reproduces the empirical QNTK when `0 ≤ kernelNorm m`
(`sn-article.tex`, Section 3.1). -/
theorem inner_qnnInitFeatureMap_eq_qnnEmpiricalKernel {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (hNK : 0 ≤ arch.kernelNorm m) (x x' : EuclideanSpace ℝ (Fin d))
    (θ₀ : Fin (arch.numParams m) → ℝ) :
    ⟪qnnInitFeatureMap arch m x θ₀, qnnInitFeatureMap arch m x' θ₀⟫_ℝ =
      qnnEmpiricalKernel arch m x x' θ₀ := by
  simpa only [qnnInitFeatureMap_def, qnnEmpiricalKernel_def] using
    inner_qnnFeatureMap_eq_empiricalQNTK (arch.outputNorm m) hNK (arch.initState m)
      (arch.circuit m x) (arch.circuit m x') (arch.obs m) θ₀

/-- Analytic QNTK `K^{(m)}(x, x') = 𝔼_{θ₀}[K̂_{θ₀}(x, x')]` under `qnnInitMeasure (numParams m)`
(`sn-article.tex`, Eq. (6)). -/
noncomputable def qnnAnalyticKernel {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  analyticQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
    (arch.circuit m x) (arch.circuit m x') (arch.obs m)

/-- Definitional expansion of `qnnAnalyticKernel`. -/
lemma qnnAnalyticKernel_def {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    qnnAnalyticKernel arch m x x' =
      analyticQNTK (arch.outputNorm m) (arch.kernelNorm m) (arch.initState m)
        (arch.circuit m x) (arch.circuit m x') (arch.obs m) := by rfl

/-- Kernel Gram matrix indexed by `(t, a) : Fin T × Fin K` (`sn-article.tex`, Section 3.2). -/
def kernelGramMatrix {d T K : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ :=
  Matrix.of fun i j ↦ κ (contexts i.1 i.2) (contexts j.1 j.2)

/-- Entrywise evaluation of `kernelGramMatrix`. -/
@[simp] lemma kernelGramMatrix_apply {d T K : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (i j : Fin T × Fin K) :
    kernelGramMatrix κ contexts i j = κ (contexts i.1 i.2) (contexts j.1 j.2) := by rfl

/-- Empirical QNTK Gram matrix `K̂ ∈ ℝ^{TK × TK}` evaluated at initialization `θ₀`. -/
noncomputable def qnnEmpiricalGram {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ :=
  kernelGramMatrix (fun x x' ↦ qnnEmpiricalKernel arch m x x' θ₀) contexts

/-- Definitional expansion of `qnnEmpiricalGram`. -/
lemma qnnEmpiricalGram_def {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    qnnEmpiricalGram arch m contexts θ₀ =
      kernelGramMatrix (fun x x' ↦ qnnEmpiricalKernel arch m x x' θ₀) contexts := by rfl

/-- Analytic QNTK Gram matrix `K^{(m)} ∈ ℝ^{TK × TK}`. -/
noncomputable def qnnAnalyticGram {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ :=
  kernelGramMatrix (qnnAnalyticKernel arch m) contexts

/-- Definitional expansion of `qnnAnalyticGram`. -/
lemma qnnAnalyticGram_def {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) :
    qnnAnalyticGram arch m contexts = kernelGramMatrix (qnnAnalyticKernel arch m) contexts := by rfl

/-- Feature/scaled-Jacobian matrix `Φ ∈ ℝ^{p × TK}` whose `(p, i)` entry is `(φ(x^i))_p`. -/
noncomputable def qnnFeatureMatrix {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    Matrix (Fin (arch.numParams m)) (Fin T × Fin K) ℝ :=
  Matrix.of fun r i ↦ (qnnInitFeatureMap arch m (contexts i.1 i.2) θ₀).ofLp r

/-- Definitional expansion of `qnnFeatureMatrix`. -/
lemma qnnFeatureMatrix_def {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ) :
    qnnFeatureMatrix arch m contexts θ₀ =
      Matrix.of fun r i ↦ (qnnInitFeatureMap arch m (contexts i.1 i.2) θ₀).ofLp r := by rfl

/-- Entrywise evaluation of `qnnFeatureMatrix`. -/
@[simp] lemma qnnFeatureMatrix_apply {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin (arch.numParams m) → ℝ)
    (r : Fin (arch.numParams m)) (i : Fin T × Fin K) :
    qnnFeatureMatrix arch m contexts θ₀ r i =
      (qnnInitFeatureMap arch m (contexts i.1 i.2) θ₀).ofLp r := by rfl

/-- Empirical QNTK Gram matrix factors as `Φᵀ * Φ` whenever `0 ≤ kernelNorm m`
(`sn-article.tex`, Eq. (18)). -/
theorem qnnEmpiricalGram_eq_transpose_mul_self {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (hNK : 0 ≤ arch.kernelNorm m) (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (θ₀ : Fin (arch.numParams m) → ℝ) :
    qnnEmpiricalGram arch m contexts θ₀ =
      (qnnFeatureMatrix arch m contexts θ₀)ᵀ * qnnFeatureMatrix arch m contexts θ₀ := by
  ext i j
  rw [qnnEmpiricalGram_def, kernelGramMatrix_apply, Matrix.mul_apply]
  rw [← inner_qnnInitFeatureMap_eq_qnnEmpiricalKernel arch m hNK]
  simp only [qnnFeatureMatrix, Matrix.transpose_apply, Matrix.of_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [star_trivial, mul_comm]

/-- Positive semidefiniteness of `qnnEmpiricalGram` when `0 ≤ kernelNorm m`. -/
theorem qnnEmpiricalGram_posSemidef {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (hNK : 0 ≤ arch.kernelNorm m) (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (θ₀ : Fin (arch.numParams m) → ℝ) :
    (qnnEmpiricalGram arch m contexts θ₀).PosSemidef := by
  rw [qnnEmpiricalGram_eq_transpose_mul_self arch m hNK]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (qnnFeatureMatrix arch m contexts θ₀)

end QNNSetup

section Assumptions

/-- **Assumption 1 (`fcvgtogp`, `sn-article.tex`, lines 308–319)**: zero-mean site outputs
`𝔼[f_k(x; θ)] = 0` and uniform infinite-width covariance limit `𝔼[f(x; θ) f(x'; θ)] → κ_gp(x, x')`
with strictly positive diagonal `κ_gp(x, x) > 0`. (The source writes `f_k` inside the covariance
formula; using `qnnModelOutput` matches `N(m)` in Eq. (4) and the preceding prose.) -/
structure HasGaussianProcessLimit {d : ℕ} (arch : QNNArchitecture d)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (κ_gp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Local observables have zero mean at initialization. -/
  site_mean_zero : ∀ m x k, x ∈ X →
    (∫ θ, qnnSiteOutput arch m x θ k ∂qnnInitMeasure (arch.numParams m)) = 0
  /-- Strictly positive limiting variance on the diagonal. -/
  diag_pos : ∀ x ∈ X, 0 < κ_gp x x
  /-- Uniform convergence of the model covariance to `κ_gp` as `m → ∞`. -/
  cov_uniform_tendsto : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ x ∈ X, ∀ x' ∈ X,
    |(∫ θ, qnnModelOutput arch m x θ * qnnModelOutput arch m x' θ
        ∂qnnInitMeasure (arch.numParams m)) - κ_gp x x'| ≤ ε

/-- **Assumption 2 (`ass:cvgtolimqntk`, `sn-article.tex`, lines 352–358)**: uniform infinite-width
convergence of the analytic QNTK `K^{(m)}` to the limiting QNTK `kLim` over `X × X`. -/
@[expose] def HasLimitingQNTK {d : ℕ} (arch : QNNArchitecture d)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ x ∈ X, ∀ x' ∈ X,
    |qnnAnalyticKernel arch m x x' - kLim x x'| ≤ ε

/-- Characterization of `HasLimitingQNTK`. -/
lemma hasLimitingQNTK_iff {d : ℕ} (arch : QNNArchitecture d)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasLimitingQNTK arch X kLim ↔
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ x ∈ X, ∀ x' ∈ X,
        |qnnAnalyticKernel arch m x x' - kLim x x'| ≤ ε := by rfl

/-- Architectural parameter-count and causal light-cone bounds on a QNN family: each parameter
appears at most `C_use` times, total parameters `p ≤ L * m`, past light cones have size `≤ N_cone`,
and future light cones have size `≤ M_cone`. -/
structure HasCircuitLightConeBounds {d : ℕ} (arch : QNNArchitecture d) (C_use : ℕ)
    (M_cone N_cone : ℕ → ℕ) : Prop where
  /-- Parameter repetition count per circuit is uniformly bounded by `C_use`. -/
  paramCount_le : ∀ m x i, circuitParamCount (arch.circuit m x) i ≤ C_use
  /-- Past light cone of each observable has size at most `N_cone m`. -/
  pastLightCone_le : ∀ m x k,
    (circuitPastLightCone (arch.circuit m x) (arch.obsSupp m k)).card ≤ N_cone m
  /-- Future light cone of each parameter has size at most `M_cone m`. -/
  futureLightCone_le : ∀ m x i,
    (circuitFutureLightCone (arch.circuit m x) (arch.obsSupp m) i).card ≤ M_cone m
  /-- Total parameter count is bounded by `depth m * m`. -/
  numParams_le : ∀ m, arch.numParams m ≤ arch.depth m * m

/-- **Assumption 3 (`circuitstruct`, `sn-article.tex`, lines 362–365)**: light-cone scaling
condition `L(m) * m * |M(m)|^4 * |N(m)|^2 / N(m)^4 → 0` as `m → ∞`. -/
@[expose] def HasLightConeScaling {d : ℕ} (arch : QNNArchitecture d)
    (M_cone N_cone : ℕ → ℕ) : Prop :=
  Tendsto (fun m : ℕ ↦ ((arch.depth m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 *
    (N_cone m : ℝ) ^ 2) / (arch.outputNorm m) ^ 4) atTop (𝓝 0)

/-- Characterization of `HasLightConeScaling`. -/
lemma hasLightConeScaling_iff {d : ℕ} (arch : QNNArchitecture d) (M_cone N_cone : ℕ → ℕ) :
    HasLightConeScaling arch M_cone N_cone ↔
      Tendsto (fun m : ℕ ↦ ((arch.depth m : ℝ) * (m : ℝ) * (M_cone m : ℝ) ^ 4 *
        (N_cone m : ℝ) ^ 2) / (arch.outputNorm m) ^ 4) atTop (𝓝 0) := by rfl

/-- Uniform positive lower bound `0 < c_K ≤ |N_K(m)|` on the QNTK normalization. -/
@[expose] def HasUniformKernelNormLowerBound {d : ℕ} (arch : QNNArchitecture d) : Prop :=
  ∃ c_K : ℝ, 0 < c_K ∧ ∀ m : ℕ, 0 < m → c_K ≤ |arch.kernelNorm m|

/-- Characterization of `HasUniformKernelNormLowerBound`. -/
lemma hasUniformKernelNormLowerBound_iff {d : ℕ} (arch : QNNArchitecture d) :
    HasUniformKernelNormLowerBound arch ↔
      ∃ c_K : ℝ, 0 < c_K ∧ ∀ m : ℕ, 0 < m → c_K ≤ |arch.kernelNorm m| := by rfl

/-- **Assumption 4 (`ass1`, `sn-article.tex`, lines 570–574)**: unit Euclidean norm `‖x_{t,a}‖ = 1`
for every round `t` and arm `a`. -/
@[expose] def AreNormalizedContexts {d T K : ℕ}
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t a, ‖contexts t a‖ = 1

/-- Characterization of `AreNormalizedContexts`. -/
lemma areNormalizedContexts_iff {d T K : ℕ}
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) :
    AreNormalizedContexts contexts ↔ ∀ t a, ‖contexts t a‖ = 1 := by rfl

/-- **Assumption 5 (`ass2`, `sn-article.tex`, lines 577–579)**: positive definiteness of the
limiting QNTK Gram matrix with minimum eigenvalue lower bound `λ₀ > 0`, i.e., `K̄ ⪰ λ₀ I`. -/
@[expose] def IsLimitingQNTKPosDef {d T K : ℕ}
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (lam0 : ℝ) : Prop :=
  0 < lam0 ∧ lam0 • (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ) ≤
    kernelGramMatrix kLim contexts

/-- Characterization of `IsLimitingQNTKPosDef`. -/
lemma isLimitingQNTKPosDef_iff {d T K : ℕ}
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (lam0 : ℝ) :
    IsLimitingQNTKPosDef kLim contexts lam0 ↔
      0 < lam0 ∧ lam0 • (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ) ≤
        kernelGramMatrix kLim contexts := by rfl

/-- Strict positivity of `lam0` from `IsLimitingQNTKPosDef`. -/
lemma IsLimitingQNTKPosDef.lam0_pos {d T K : ℕ}
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (h : IsLimitingQNTKPosDef kLim contexts lam0) : 0 < lam0 := h.1

/-- Spectral lower bound `lam0 • 1 ≤ kernelGramMatrix kLim contexts` from `IsLimitingQNTKPosDef`. -/
lemma IsLimitingQNTKPosDef.lam0_smul_le {d T K : ℕ}
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (h : IsLimitingQNTKPosDef kLim contexts lam0) :
    lam0 • (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ) ≤ kernelGramMatrix kLim contexts := h.2

/-- Positive definiteness of `kernelGramMatrix kLim contexts` under `IsLimitingQNTKPosDef`. -/
lemma IsLimitingQNTKPosDef.posDef {d T K : ℕ}
    {kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ}
    (h : IsLimitingQNTKPosDef kLim contexts lam0) :
    (kernelGramMatrix kLim contexts).PosDef := by
  have hdiff : (kernelGramMatrix kLim contexts -
      lam0 • (1 : Matrix (Fin T × Fin K) (Fin T × Fin K) ℝ)).PosSemidef :=
    Matrix.le_iff.mp h.2
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul h.1).add_posSemidef hdiff

/-- **Assumption 6 (`ass:zero_output`, `sn-article.tex`, lines 1013–1018)**: QNN model is centered
at initialization `θ₀`, i.e., `f(x; θ₀) = 0` for all `x ∈ X`. -/
@[expose] def IsCenteredQNNOutput {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (θ₀ : Fin (arch.numParams m) → ℝ) : Prop :=
  ∀ x ∈ X, qnnModelOutput arch m x θ₀ = 0

/-- Characterization of `IsCenteredQNNOutput`. -/
lemma isCenteredQNNOutput_iff {d : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (θ₀ : Fin (arch.numParams m) → ℝ) :
    IsCenteredQNNOutput arch m X θ₀ ↔ ∀ x ∈ X, qnnModelOutput arch m x θ₀ = 0 := by rfl

end Assumptions

section CyclicNNInstantiation

/-- Canonical depth-1 cyclic nearest-neighbor QNN architecture (`cyclicNNCircuit`) with
`p(m) = m`, `L(m) = 1`, `N(m) = √m`, and `N_K(m) = 1`. -/
@[expose] noncomputable def cyclicNNArchitecture {d : ℕ} (hd : 0 < d) : QNNArchitecture d where
  numParams := id
  depth := fun _ ↦ 1
  numObs := id
  initState := fun m ↦ ket fun _ : Fin m ↦ false
  circuit := fun _ x ↦ cyclicNNCircuit hd x
  obs := fun _ ↦ pauliZOp
  obsSupp := cyclicNNObsSupp
  outputNorm := fun m ↦ Real.sqrt m
  kernelNorm := fun _ ↦ 1

/-- `cyclicNNArchitecture` satisfies `IsValidQNNArchitecture`. -/
theorem isValidQNNArchitecture_cyclicNNArchitecture {d : ℕ} (hd : 0 < d) :
    IsValidQNNArchitecture (cyclicNNArchitecture hd) where
  initState_normalized := fun _ ↦ isNormalizedState_ket _
  obs_supported := fun m (k : Fin m) ↦ by
    dsimp only [cyclicNNArchitecture]; rw [cyclicNNObsSupp_def]; exact hasQubitSupport_pauliZOp k
  obs_symmetric := fun _ k ↦ isSymmetric_pauliZOp k
  obs_norm_le := fun _ k ψ ↦ (norm_pauliZOp k ψ).le
  outputNorm_pos := fun _ hm ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  kernelNorm_pos := fun _ _ ↦ zero_lt_one

/-- `cyclicNNArchitecture` has `C_use = 1` and light cones bounded by `3`. -/
theorem hasCircuitLightConeBounds_cyclicNNArchitecture {d : ℕ} (hd : 0 < d) :
    HasCircuitLightConeBounds (cyclicNNArchitecture hd) 1 (fun _ ↦ 3) (fun _ ↦ 3) where
  paramCount_le := fun _ x i ↦ (circuitParamCount_cyclicNNCircuit hd x i).le
  pastLightCone_le := fun _ x k ↦ card_circuitPastLightCone_cyclicNNCircuit_le hd x k
  futureLightCone_le := fun _ x i ↦ card_circuitFutureLightCone_cyclicNNCircuit_le hd x i
  numParams_le := fun m ↦ by simp [cyclicNNArchitecture]

/-- `cyclicNNArchitecture` satisfies `HasLightConeScaling` with `M_cone = 3` and `N_cone = 3`. -/
theorem hasLightConeScaling_cyclicNNArchitecture {d : ℕ} (hd : 0 < d) :
    HasLightConeScaling (cyclicNNArchitecture hd) (fun _ ↦ 3) (fun _ ↦ 3) := by
  have hev : (fun m : ℕ ↦
      (((cyclicNNArchitecture hd).depth m : ℝ) * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) /
        ((cyclicNNArchitecture hd).outputNorm m) ^ 4) =ᶠ[atTop]
      fun m : ℕ ↦ (729 : ℝ) * (m : ℝ)⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only [cyclicNNArchitecture]
    have hsq : (Real.sqrt (m : ℝ)) ^ 4 = (m : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hm_pos.le]
    rw [hsq]
    field_simp [hm_pos.ne']
    norm_num
  have htend : Tendsto (fun m : ℕ ↦ (729 : ℝ) * (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact htend.congr' hev.symm

/-- `cyclicNNArchitecture` has uniform lower bound `c_K = 1` on `kernelNorm`. -/
theorem hasUniformKernelNormLowerBound_cyclicNNArchitecture {d : ℕ} (hd : 0 < d) :
    HasUniformKernelNormLowerBound (cyclicNNArchitecture hd) :=
  ⟨1, zero_lt_one, fun _ _ ↦ by simp [cyclicNNArchitecture]⟩

/-- `cyclicNNArchitecture` satisfies `HasLimitingQNTK` on `Set.univ` with limiting kernel
`cyclicNNLimitingQNTK`. -/
theorem hasLimitingQNTK_cyclicNNArchitecture {d : ℕ} (hd : 0 < d) :
    HasLimitingQNTK (cyclicNNArchitecture hd) Set.univ cyclicNNLimitingQNTK := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (d : ℝ) / ε)
  refine ⟨max M₀ 1, fun m hm x _ x' _ ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm)
  have hm_gt : 2 * (d : ℝ) / ε < m :=
    lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
  refine (abs_analyticQNTK_cyclicNNCircuit_sub_limiting_le hd hm_pos x x').trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
  have h1 : 2 * (d : ℝ) < ε * (m : ℝ) := (div_lt_iff₀ hε).mp hm_gt |>.trans_eq (mul_comm _ _)
  linarith

/-- `cyclicNNArchitecture` satisfies `HasGaussianProcessLimit` on `Set.univ` with covariance limit
`(1 / 4) * cyclicNNLimitingQNTK x x'`. -/
theorem hasGaussianProcessLimit_cyclicNNArchitecture {d : ℕ} (hd : 0 < d) :
    HasGaussianProcessLimit (cyclicNNArchitecture hd) Set.univ
      (fun x x' ↦ (1 / 4 : ℝ) * cyclicNNLimitingQNTK x x') where
  site_mean_zero := fun m x k _ ↦ by
    let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
    let k' : Fin m := k
    change (∫ θ : Fin m → ℝ,
        circuitObsExpectation (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) (pauliZOp k') θ
        ∂qnnInitMeasure m) = 0
    simp_rw [circuitObsExpectation_cyclicNNCircuit, qnnInitMeasure_def]
    have hint : Integrable (fun θ : Fin m → ℝ ↦
          Real.cos (2 * (θ k' + cyclicCoordEncode hd x k')))
        (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    rw [← TauCeti.integral_integral_update_pi
      (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) k' hint]
    have hinner : ∀ θ : Fin m → ℝ, (∫ t : ℝ,
          Real.cos (2 * (Function.update θ k' t k' + cyclicCoordEncode hd x k'))
          ∂TauCeti.Probability.uniformMeasure 0 Real.pi) = 0 := fun θ ↦ by
      simp_rw [Function.update_self, TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le]
      have hderiv : ∀ t ∈ Set.uIcc 0 Real.pi,
          HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * (s + cyclicCoordEncode hd x k')))
            (Real.cos (2 * (t + cyclicCoordEncode hd x k'))) t := fun t _ ↦ by
        have hi : HasDerivAt (fun s : ℝ ↦ 2 * (s + cyclicCoordEncode hd x k')) 2 t := by
          simpa using (((hasDerivAt_id t).add_const (cyclicCoordEncode hd x k')).const_mul (2 : ℝ))
        have hs := (Real.hasDerivAt_sin (2 * (t + cyclicCoordEncode hd x k'))).comp t hi
        refine (hs.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        ring
      have hint_iv := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 Real.pi)
      have hs1 : Real.sin (2 * (Real.pi + cyclicCoordEncode hd x k')) =
          Real.sin (2 * (0 + cyclicCoordEncode hd x k')) := by
        rw [show 2 * (Real.pi + cyclicCoordEncode hd x k') =
            2 * (0 + cyclicCoordEncode hd x k') + ((1 : ℕ) : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi]
      rw [hint_iv, hs1, sub_self, smul_zero]
    simp_rw [hinner]; simp
  diag_pos := fun x _ ↦ by rw [cyclicNNLimitingQNTK_self hd x]; norm_num
  cov_uniform_tendsto := fun ε hε ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((d : ℝ) / (2 * ε))
    refine ⟨max M₀ 1, fun m hm x _ x' _ ↦ ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm)
    have hm_gt : (d : ℝ) / (2 * ε) < m :=
      lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
    have hmul : (∫ θ, qnnModelOutput (cyclicNNArchitecture hd) m x θ *
          qnnModelOutput (cyclicNNArchitecture hd) m x' θ
          ∂qnnInitMeasure ((cyclicNNArchitecture hd).numParams m)) =
        (1 / 4 : ℝ) * analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
          (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      change (∫ θ : Fin m → ℝ,
          qnnOutput (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) pauliZOp θ *
          qnnOutput (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x') pauliZOp θ
          ∂qnnInitMeasure m) = _
      rw [← cyclicNNOutput_def hd x, ← cyclicNNOutput_def hd x',
        integral_cyclicNNOutput_mul_eq hd hm_pos, analyticQNTK_cyclicNNCircuit]
      field_simp [hm0]; ring
    rw [hmul]
    have hana := abs_analyticQNTK_cyclicNNCircuit_sub_limiting_le hd hm_pos x x'
    have hdiff_eq : (1 / 4 : ℝ) * analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
          (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp -
        (1 / 4 : ℝ) * cyclicNNLimitingQNTK x x' =
        (1 / 4 : ℝ) * (analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
          (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp -
          cyclicNNLimitingQNTK x x') := by ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num)]
    calc (1 / 4 : ℝ) * |analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
            (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp -
            cyclicNNLimitingQNTK x x'|
        ≤ (1 / 4 : ℝ) * (2 * (d : ℝ) / (m : ℝ)) := by gcongr
      _ = (d : ℝ) / (2 * (m : ℝ)) := by ring
      _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (d : ℝ) < (2 * ε) * (m : ℝ) :=
          (div_lt_iff₀ (by positivity)).mp hm_gt |>.trans_eq (mul_comm _ _)
        linarith

end CyclicNNInstantiation

section QuantumEffectiveDim

/-- **Quantum effective dimension** `d̃_q(λ) = log det(I + K̄ / λ) / log(1 + TK / λ)`
(`sn-article.tex`, Definition 1 / `def:q-eff-dim`, line 556). -/
noncomputable def quantumEffectiveDim {d T K : ℕ}
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (lam : ℝ) : ℝ :=
  Real.log (1 + (1 / lam) • kernelGramMatrix kLim contexts).det /
    Real.log (1 + ((T * K : ℕ) : ℝ) / lam)

/-- Definitional expansion of `quantumEffectiveDim`. -/
lemma quantumEffectiveDim_def {d T K : ℕ}
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    quantumEffectiveDim kLim contexts lam =
      Real.log (1 + (1 / lam) • kernelGramMatrix kLim contexts).det /
        Real.log (1 + ((T * K : ℕ) : ℝ) / lam) := by rfl

/-- Exact denominator cancellation `log det(I + K̄ / λ) = d̃_q(λ) * log(1 + TK / λ)` when
`0 < T`, `0 < K`, and `0 < λ`. -/
theorem log_det_one_add_smul_kernelGramMatrix_eq {d T K : ℕ} (hT : 0 < T) (hK : 0 < K)
    {lam : ℝ} (hlam : 0 < lam)
    (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) :
    Real.log (1 + (1 / lam) • kernelGramMatrix kLim contexts).det =
      quantumEffectiveDim kLim contexts lam * Real.log (1 + ((T * K : ℕ) : ℝ) / lam) := by
  have hTK : 0 < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hlog_pos : 0 < Real.log (1 + ((T * K : ℕ) : ℝ) / lam) :=
    Real.log_pos (by linarith [div_pos hTK hlam])
  rw [quantumEffectiveDim_def, div_mul_cancel₀ _ hlog_pos.ne']

/-- Nonnegativity of `quantumEffectiveDim` when `0 < T`, `0 < K`, `0 < λ`, and `K̄` is positive
semidefinite. -/
theorem quantumEffectiveDim_nonneg {d T K : ℕ} (hT : 0 < T) (hK : 0 < K) {lam : ℝ}
    (hlam : 0 < lam) (kLim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (hKpsd : (kernelGramMatrix kLim contexts).PosSemidef) :
    0 ≤ quantumEffectiveDim kLim contexts lam := by
  have hTK : 0 < ((T * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hK)
  have hlog_pos : 0 < Real.log (1 + ((T * K : ℕ) : ℝ) / lam) :=
    Real.log_pos (by linarith [div_pos hTK hlam])
  have : Nonempty (Fin T × Fin K) := ⟨⟨⟨0, hT⟩, ⟨0, hK⟩⟩⟩
  have hS : ((1 / lam) • kernelGramMatrix kLim contexts).PosSemidef := hKpsd.smul (by positivity)
  have hMink := Matrix.PosSemidef.det_rpow_add_det_rpow_le (Matrix.PosSemidef.one) hS
  have hdet_ge : (1 : ℝ) ≤ (1 + (1 / lam) • kernelGramMatrix kLim contexts).det := by
    have hc : (0 : ℝ) < Fintype.card (Fin T × Fin K) := Nat.cast_pos.mpr Fintype.card_pos
    have hrpow : (1 : ℝ) ≤ (1 + (1 / lam) • kernelGramMatrix kLim contexts).det ^
        (Fintype.card (Fin T × Fin K) : ℝ)⁻¹ := by
      simp only [Matrix.det_one, Real.one_rpow] at hMink
      linarith [Real.rpow_nonneg hS.det_nonneg (Fintype.card (Fin T × Fin K) : ℝ)⁻¹]
    have hpow := Real.rpow_le_rpow zero_le_one hrpow hc.le
    rw [Real.one_rpow, ← Real.rpow_mul (Matrix.PosSemidef.one.add hS).det_nonneg,
      inv_mul_cancel₀ hc.ne', Real.rpow_one] at hpow
    exact hpow
  exact div_nonneg (Real.log_nonneg hdet_ge) hlog_pos.le

end QuantumEffectiveDim

section AlgorithmQNTKUCB

/-- Sequence of selected tangent features `X t ω = φ(x_{t, a_t})` for `t < T`, padded by `0`
for `t ≥ T`. -/
noncomputable def banditFeatureSeq {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (arch.numParams m)) :=
  if ht : t < T then qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ (actions ω ⟨t, ht⟩)) (θ₀ ω)
  else 0

/-- Evaluation of `banditFeatureSeq` for `t < T`. -/
@[simp] lemma banditFeatureSeq_of_lt {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) {t : ℕ} (ht : t < T) (ω : Ω) :
    banditFeatureSeq arch m contexts actions θ₀ t ω =
      qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ (actions ω ⟨t, ht⟩)) (θ₀ ω) := by
  simp [banditFeatureSeq, ht]

/-- Evaluation of `banditFeatureSeq` for `T ≤ t`. -/
@[simp] lemma banditFeatureSeq_of_ge {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) {t : ℕ} (ht : T ≤ t) (ω : Ω) :
    banditFeatureSeq arch m contexts actions θ₀ t ω = 0 := by
  simp [banditFeatureSeq, not_lt.mpr ht]

/-- Regularized design matrix `Z_t = λ I + ∑_{s < t} φ(x_{s, a_s}) φ(x_{s, a_s})ᵀ`
(`sn-article.tex`, Algorithm 1). -/
noncomputable def qntkUCBDesignMatrix {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω) :
    Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ :=
  selfNormDesignMatrix (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
    (banditFeatureSeq arch m contexts actions θ₀) t ω

/-- Definitional expansion of `qntkUCBDesignMatrix`. -/
lemma qntkUCBDesignMatrix_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω) :
    qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω =
      selfNormDesignMatrix (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
        (banditFeatureSeq arch m contexts actions θ₀) t ω := by rfl

/-- Reward-weighted feature sum `b_t = ∑_{s < t} r_s φ(x_{s, a_s})`
(`sn-article.tex`, Algorithm 1). -/
noncomputable def qntkUCBRewardTarget {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (arch.numParams m)) :=
  selfNormRidgeTarget (banditFeatureSeq arch m contexts actions θ₀) rewards t ω

/-- Definitional expansion of `qntkUCBRewardTarget`. -/
lemma qntkUCBRewardTarget_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    qntkUCBRewardTarget arch m contexts actions θ₀ rewards t ω =
      selfNormRidgeTarget (banditFeatureSeq arch m contexts actions θ₀) rewards t ω := by rfl

/-- Ridge parameter offset `θ̂_t - θ₀ = Z_t⁻¹ b_t` (`sn-article.tex`, Algorithm 1, line 9). -/
noncomputable def qntkUCBEstimateOffset {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d)
    (m : ℕ) (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (actions : Ω → Fin T → Fin K) (θ₀ : Ω → Fin (arch.numParams m) → ℝ)
    (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (arch.numParams m)) :=
  selfNormRidgeEstimate (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
    (banditFeatureSeq arch m contexts actions θ₀) rewards t ω

/-- Definitional expansion of `qntkUCBEstimateOffset`. -/
lemma qntkUCBEstimateOffset_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω) :
    qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω =
      selfNormRidgeEstimate (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
        (banditFeatureSeq arch m contexts actions θ₀) rewards t ω := by rfl

/-- Ridge regression parameter vector `θ̂_t = Z_t⁻¹ b_t + θ₀`
(`sn-article.tex`, Algorithm 1, line 9). -/
noncomputable def qntkUCBEstimate {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω) :
    Fin (arch.numParams m) → ℝ :=
  fun i ↦ (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω).ofLp i + θ₀ ω i

/-- Definitional expansion of `qntkUCBEstimate`. -/
lemma qntkUCBEstimate_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω) :
    qntkUCBEstimate arch m contexts actions θ₀ rewards lam t ω =
      fun i ↦ (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω).ofLp i +
        θ₀ ω i := by
  rfl

/-- Coordinatewise evaluation of `qntkUCBEstimate`. -/
@[simp] lemma qntkUCBEstimate_apply {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ) (ω : Ω)
    (i : Fin (arch.numParams m)) :
    qntkUCBEstimate arch m contexts actions θ₀ rewards lam t ω i =
      (qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω).ofLp i + θ₀ ω i := by
  rfl

/-- Exploration radius
`β_t = ν * √(log (det Z_t / det (λ I)) + 2 * log (1 / δ)) + √λ * S`
(`sn-article.tex`, Algorithm 1, line 10). -/
noncomputable def qntkUCBRadius {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam nu delta S : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  selfNormConfidenceRadius nu delta (Real.sqrt lam * S)
    (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
    (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)

/-- Definitional expansion of `qntkUCBRadius`. -/
lemma qntkUCBRadius_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam nu delta S : ℝ) (t : ℕ) (ω : Ω) :
    qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t ω =
      selfNormConfidenceRadius nu delta (Real.sqrt lam * S)
        (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ))
        (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω) := by rfl

/-- Explicit formula for `qntkUCBRadius` when `0 ≤ ν`. -/
lemma qntkUCBRadius_eq {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam : ℝ) {nu : ℝ} (hnu : 0 ≤ nu)
    (delta S : ℝ) (t : ℕ) (ω : Ω) :
    qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t ω =
      nu * Real.sqrt (Real.log ((qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω).det /
        (lam • (1 : Matrix (Fin (arch.numParams m)) (Fin (arch.numParams m)) ℝ)).det) +
        2 * Real.log (1 / delta)) + Real.sqrt lam * S := by
  simp only [qntkUCBRadius, selfNormConfidenceRadius_apply, abs_of_nonneg hnu]

/-- Monotonicity of `qntkUCBRadius` in time step `t` for `0 < λ`. -/
theorem qntkUCBRadius_mono {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (nu delta S : ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (ω : Ω) :
    qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t₁ ω ≤
      qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t₂ ω :=
  selfNormConfidenceRadius_designMatrix_mono nu delta (Real.sqrt lam * S)
    (Matrix.PosDef.one.smul hlam) (banditFeatureSeq arch m contexts actions θ₀) ht ω

/-- Predicted reward `ĥ_t(x) = ⟨φ(x), θ̂_t - θ₀⟩` (`sn-article.tex`, Algorithm 1, line 13). -/
noncomputable def qntkUCBPredReward {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  ⟪qnnInitFeatureMap arch m x (θ₀ ω),
    qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω⟫_ℝ

/-- Definitional expansion of `qntkUCBPredReward`. -/
lemma qntkUCBPredReward_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    qntkUCBPredReward arch m contexts actions θ₀ rewards lam t x ω =
      ⟪qnnInitFeatureMap arch m x (θ₀ ω),
        qntkUCBEstimateOffset arch m contexts actions θ₀ rewards lam t ω⟫_ℝ := by rfl

/-- Confidence bonus width `w_t(x) = β_t * √(φ(x)ᵀ Z_t⁻¹ φ(x))`
(`sn-article.tex`, Algorithm 1, line 14). -/
noncomputable def qntkUCBWidth {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam nu delta S : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t ω *
    Real.sqrt (selfNormDesignNormSq (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)
      (qnnInitFeatureMap arch m x (θ₀ ω)))

/-- Definitional expansion of `qntkUCBWidth`. -/
lemma qntkUCBWidth_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (lam nu delta S : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t x ω =
      qntkUCBRadius arch m contexts actions θ₀ lam nu delta S t ω *
        Real.sqrt (selfNormDesignNormSq (qntkUCBDesignMatrix arch m contexts actions θ₀ lam t ω)
          (qnnInitFeatureMap arch m x (θ₀ ω))) := by rfl

/-- Upper confidence bound index `U_{t, x} = ĥ_{t-1}(x) + w_{t-1}(x)`
(`sn-article.tex`, Algorithm 1, line 15). -/
noncomputable def qntkUCBScore {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam nu delta S : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  qntkUCBPredReward arch m contexts actions θ₀ rewards lam t x ω +
    qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t x ω

/-- Definitional expansion of `qntkUCBScore`. -/
lemma qntkUCBScore_def {Ω : Type*} {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ) (lam nu delta S : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t x ω =
      qntkUCBPredReward arch m contexts actions θ₀ rewards lam t x ω +
        qntkUCBWidth arch m contexts actions θ₀ lam nu delta S t x ω := by rfl

/-- QNTK-UCB action-selection rule (`sn-article.tex`, Algorithm 1, line 17): the action `a_t` at
round `t` (0-based) is `ℱ t`-measurable and maximizes `qntkUCBScore` over all arms `a : Fin K`. -/
structure IsQNTKUCBPolicy {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (rewards : ℕ → Ω → ℝ)
    (lam nu delta S : ℝ) : Prop where
  /-- Action at 0-based round `t` is determined by history up to `ℱ t`. -/
  actions_adapted : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t)
  /-- Chosen arm maximizes the upper confidence bound score at round `t`. -/
  arm_argmax : ∀ ω (t : Fin T) (a : Fin K),
    qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t.val (contexts t a) ω ≤
      qntkUCBScore arch m contexts actions θ₀ rewards lam nu delta S t.val
        (contexts t (actions ω t)) ω

/-- Stochastic `K`-armed contextual bandit data model (`sn-article.tex`, Section 2.1): mean reward
`h ∈ [0, 1]`, conditionally `ν`-sub-Gaussian noise `ξ_t`, observed reward
`r_t = h(x_{t, a_t}) + ξ_t`, and `ℱ 0`-measurable random QNN initialization `θ₀`. -/
structure IsBanditRewardModel {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) {d T K : ℕ} (arch : QNNArchitecture d) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (actions : Ω → Fin T → Fin K)
    (θ₀ : Ω → Fin (arch.numParams m) → ℝ) (noise rewards : ℕ → Ω → ℝ) (nu : ℝ) : Prop where
  /-- Mean reward function takes values in `[0, 1]`. -/
  reward_range : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1
  /-- Sub-Gaussian scale parameter `ν ≥ 0`. -/
  noise_nonneg : 0 ≤ nu
  /-- Reward noise is conditionally `ν`-sub-Gaussian w.r.t. `ℱ`. -/
  noise_subgaussian : IsCondSubgaussian ℱ P noise nu
  /-- Observed reward satisfies `r_t = h(x_{t, a_t}) + ξ_t` for `t < T`. -/
  reward_eq : ∀ (t : Fin T) ω, rewards t.val ω = h (contexts t (actions ω t)) + noise t.val ω
  /-- Initial QNN parameter vector `θ₀` is determined at time `0`. -/
  theta0_measurable : Measurable[ℱ 0] θ₀

/-- Optimal-arm oracle `a_t^* ∈ argmax_{a ∈ [K]} h(x_{t, a})` (`sn-article.tex`, Section 2.1). -/
@[expose] def IsOptimalArm {d T K : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (optArm : Fin T → Fin K) : Prop :=
  ∀ (t : Fin T) (a : Fin K), h (contexts t a) ≤ h (contexts t (optArm t))

/-- Characterization of `IsOptimalArm`. -/
lemma isOptimalArm_iff {d T K : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) (optArm : Fin T → Fin K) :
    IsOptimalArm h contexts optArm ↔
      ∀ (t : Fin T) (a : Fin K), h (contexts t a) ≤ h (contexts t (optArm t)) := by
  rfl

/-- Cumulative regret `R_T = ∑_{t=1}^T (h(x_{t, a_t^*}) - h(x_{t, a_t}))`
(`sn-article.tex`, Theorem 2). -/
noncomputable def cumulativeRegret {Ω : Type*} {d T K : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (optArm : Fin T → Fin K) (actions : Ω → Fin T → Fin K) (ω : Ω) : ℝ :=
  ∑ t : Fin T, (h (contexts t (optArm t)) - h (contexts t (actions ω t)))

/-- Definitional expansion of `cumulativeRegret`. -/
lemma cumulativeRegret_def {Ω : Type*} {d T K : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (optArm : Fin T → Fin K) (actions : Ω → Fin T → Fin K) (ω : Ω) :
    cumulativeRegret h contexts optArm actions ω =
      ∑ t : Fin T, (h (contexts t (optArm t)) - h (contexts t (actions ω t))) := by rfl

/-- Expected cumulative regret `R̄_T = 𝔼[R_T]` (`sn-article.tex`, Eq. (2)). -/
noncomputable def expectedCumulativeRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d T K : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (optArm : Fin T → Fin K) (actions : Ω → Fin T → Fin K) : ℝ :=
  ∫ ω, cumulativeRegret h contexts optArm actions ω ∂P

/-- Definitional expansion of `expectedCumulativeRegret`. -/
lemma expectedCumulativeRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d T K : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d))
    (optArm : Fin T → Fin K) (actions : Ω → Fin T → Fin K) :
    expectedCumulativeRegret P h contexts optArm actions =
      ∫ ω, cumulativeRegret h contexts optArm actions ω ∂P := by rfl

/-- Strong adaptability of `banditFeatureSeq` when `θ₀` is `ℱ 0`-measurable and actions are
`ℱ t`-adapted, for any valid QNN architecture. -/
theorem stronglyAdapted_banditFeatureSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {d T K : ℕ} {arch : QNNArchitecture d}
    (harch : IsValidQNNArchitecture arch) (m : ℕ)
    (contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)) {actions : Ω → Fin T → Fin K}
    {θ₀ : Ω → Fin (arch.numParams m) → ℝ} (hθ₀ : Measurable[ℱ 0] θ₀)
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t)) :
    StronglyAdapted ℱ (banditFeatureSeq arch m contexts actions θ₀) := by
  intro t
  by_cases ht : t < T
  · have hfn_eq : banditFeatureSeq arch m contexts actions θ₀ t =
        fun ω ↦ qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ (actions ω ⟨t, ht⟩)) (θ₀ ω) := by
      ext1 ω; exact banditFeatureSeq_of_lt arch m contexts actions θ₀ ht ω
    rw [hfn_eq]
    have hcont : Continuous (fun p : Fin K × (Fin (arch.numParams m) → ℝ) ↦
        qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ p.1) p.2) := by
      rw [continuous_iff_continuousAt]
      intro ⟨a₀, θ⟩
      have hcont_a : Continuous (fun θ' : Fin (arch.numParams m) → ℝ ↦
          qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ a₀) θ') := by
        simp_rw [qnnInitFeatureMap_def, qnnFeatureMap_def]
        exact Continuous.smul (continuous_const (y := (1 / Real.sqrt (arch.kernelNorm m) : ℝ)))
          (continuous_qnnGrad (arch.outputNorm m) (arch.initState m)
            (arch.circuit m (contexts ⟨t, ht⟩ a₀)) (harch.obs_symmetric m))
      have heq_nhds : (fun p : Fin K × (Fin (arch.numParams m) → ℝ) ↦
            qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ p.1) p.2) =ᶠ[𝓝 (a₀, θ)]
          fun p ↦ qnnInitFeatureMap arch m (contexts ⟨t, ht⟩ a₀) p.2 := by
        filter_upwards [(isOpen_discrete ({a₀} : Set (Fin K))).preimage continuous_fst |>.mem_nhds
          (by simp)] with p hp
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
        rw [hp]
      exact (hcont_a.continuousAt.comp continuousAt_snd).congr heq_nhds.symm
    have hpair : Measurable[ℱ t] (fun ω ↦ (actions ω ⟨t, ht⟩, θ₀ ω)) :=
      (hact ⟨t, ht⟩).prodMk (hθ₀.mono (ℱ.mono (Nat.zero_le t)) le_rfl)
    exact (hcont.measurable.comp hpair).stronglyMeasurable
  · have hzero : banditFeatureSeq arch m contexts actions θ₀ t = 0 := by
      ext1 ω; exact banditFeatureSeq_of_ge arch m contexts actions θ₀ (not_lt.mp ht) ω
    rw [hzero]
    exact stronglyMeasurable_const

/-- Pointwise bounds `0 ≤ cumulativeRegret ≤ T` when `h x ∈ [0, 1]` and `optArm` is optimal. -/
theorem cumulativeRegret_mem_Icc {Ω : Type*} {d T K : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {optArm : Fin T → Fin K}
    (hopt : IsOptimalArm h contexts optArm) (actions : Ω → Fin T → Fin K) (ω : Ω) :
    cumulativeRegret h contexts optArm actions ω ∈ Set.Icc (0 : ℝ) (T : ℝ) := by
  rw [cumulativeRegret_def]
  constructor
  · exact Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (hopt t (actions ω t))
  · calc ∑ t : Fin T, (h (contexts t (optArm t)) - h (contexts t (actions ω t)))
        ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
          linarith [(hh (contexts t (optArm t))).2, (hh (contexts t (actions ω t))).1]
      _ = (T : ℝ) := by simp

/-- Integrability of `cumulativeRegret` on any finite measure space when actions are `ℱ t`-adapted
and `h x ∈ [0, 1]`. -/
theorem integrable_cumulativeRegret {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {d T K : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {contexts : Fin T → Fin K → EuclideanSpace ℝ (Fin d)} {optArm : Fin T → Fin K}
    (hopt : IsOptimalArm h contexts optArm) {actions : Ω → Fin T → Fin K}
    (hact : ∀ t : Fin T, Measurable[ℱ t.val] (fun ω ↦ actions ω t)) :
    Integrable (cumulativeRegret h contexts optArm actions) P := by
  refine (integrable_const (T : ℝ)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
  · rw [show cumulativeRegret h contexts optArm actions =
        fun ω ↦ ∑ t : Fin T, (h (contexts t (optArm t)) - h (contexts t (actions ω t))) from
      funext (cumulativeRegret_def h contexts optArm actions)]
    refine (Finset.measurable_sum (Finset.univ : Finset (Fin T)) fun t _ ↦ ?_).aestronglyMeasurable
    exact Measurable.sub measurable_const
      ((measurable_of_countable (fun a : Fin K ↦ h (contexts t a))).comp
        ((hact t).mono (ℱ.le t.val) le_rfl))
  · have hmem := cumulativeRegret_mem_Icc hh hopt actions ω
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2

end AlgorithmQNTKUCB

end Papers.arxiv_2601_02870

end

