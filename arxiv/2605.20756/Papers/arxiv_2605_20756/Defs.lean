module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Nayak, Julia White, Urchade
   Zaratiana, Kelton Zhang, Henrijs Princis, Dhruv Atreja, Henry Fawcett, Matthew Thomas, George
   Hurn-Maloney, Ash Lewis, "Correcting Stochastic Update Bias in Preconditioned Language Model
   Optimizers", arXiv:2605.20756 (v1), https://arxiv.org/abs/2605.20756v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Independence.ConditionalFactorization
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import PaperLib.Statistics.Asymptotic.DeltaMethodBias
public import PaperLib.Statistics.Resampling.Jackknife
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Bias-Corrected Preconditioned Stochastic Optimization

Shared domain definitions for `arxiv:2605.20756v1` (*Correcting Stochastic Update Bias in
Preconditioned Language Model Optimizers*, formalized in Lean 4 with standard Lean axioms):

1. Empirical minibatch/microbatch averages, preconditioned updates, conditional update bias and
   variance, coupling bias, and inverse-preconditioner bias.
2. Diagonal second-order delta-method inverse correction, leave-one-microbatch-out jackknife
   correction, and spectral inverse-root correction for symmetric matrix preconditioners.
3. Spectral preconditioner bounds (`OperatorSpectralBounds`), Assumption 1
   (`PrecondOptAssump`), Polyak–Łojasiewicz compatibility (`TauCeti.IsPolyakLojasiewicz`), and the
   effective descent constant `cBias`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2605_20756

/-! ### 1. Batch Averages, Preconditioned Updates, and Finite-Sample Biases -/

section UpdatesAndBiases

/-- Empirical average of a vector-valued statistic over a finite minibatch `B`. -/
def batchAvg {α E : Type*} [AddCommMonoid E] [Module ℝ E] (B : Finset α) (v : α → E) : E :=
  ProbabilityTheory.miniBatchAvg v B

/-- Unapplied definitional equality for `batchAvg`. -/
theorem batchAvg_def {α E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (batchAvg : Finset α → (α → E) → E) = fun B v ↦ ProbabilityTheory.miniBatchAvg v B := by
  rfl

/-- Pointwise evaluation of `batchAvg`. -/
@[simp, grind =]
theorem batchAvg_apply {α E : Type*} [AddCommMonoid E] [Module ℝ E] (B : Finset α) (v : α → E) :
    batchAvg B v = (#B : ℝ)⁻¹ • ∑ i ∈ B, v i := by
  rw [batchAvg_def]; dsimp only; rw [ProbabilityTheory.miniBatchAvg_def]

/-- Microbatch empirical mean over a finite index type `ι`. -/
def microbatchMean {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E] (P : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, P j

/-- Unapplied definitional equality for `microbatchMean`. -/
theorem microbatchMean_def {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E] :
    (microbatchMean : (ι → E) → E) = fun P ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, P j := by
  rfl

/-- Pointwise evaluation of `microbatchMean`. -/
@[simp, grind =]
theorem microbatchMean_apply {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (P : ι → E) : microbatchMean P = (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, P j := by
  rfl

/-- On real microbatch statistics, `microbatchMean` agrees with `ProbabilityTheory.sampleMean`. -/
theorem microbatchMean_real {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    microbatchMean p = ProbabilityTheory.sampleMean p := by
  rw [microbatchMean_apply, ProbabilityTheory.sampleMean_apply, smul_eq_mul, inv_mul_eq_div]

/-- Operator-valued preconditioned update `H g`. -/
def precondOpUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : E →L[ℝ] E)
    (g : E) : E := H g

/-- Unapplied definitional equality for `precondOpUpdate`. -/
theorem precondOpUpdate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] E) : (precondOpUpdate H : E → E) = fun g ↦ H g := by
  rfl

/-- Pointwise evaluation of `precondOpUpdate`. -/
@[simp, grind =]
theorem precondOpUpdate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] E) (g : E) : precondOpUpdate H g = H g := by
  rfl

/-- Matrix-vector preconditioned update `H *ᵥ g`. -/
def matrixPrecondUpdate {d : Type*} [Fintype d] (H : Matrix d d ℝ) (g : d → ℝ) : d → ℝ := H *ᵥ g

/-- Unapplied definitional equality for `matrixPrecondUpdate`. -/
theorem matrixPrecondUpdate_def {d : Type*} [Fintype d] (H : Matrix d d ℝ) :
    matrixPrecondUpdate H = fun g ↦ H *ᵥ g := by
  rfl

/-- Pointwise evaluation of `matrixPrecondUpdate`. -/
@[simp, grind =]
theorem matrixPrecondUpdate_apply {d : Type*} [Fintype d] (H : Matrix d d ℝ) (g : d → ℝ) :
    matrixPrecondUpdate H g = H *ᵥ g := by
  rfl

/-- Diagonal coordinatewise preconditioned update `k ↦ hInv k * g k`. -/
def diagPrecondUpdate {κ : Type*} (hInv g : κ → ℝ) : κ → ℝ := fun k ↦ hInv k * g k

/-- Unapplied definitional equality for `diagPrecondUpdate`. -/
theorem diagPrecondUpdate_def {κ : Type*} (hInv g : κ → ℝ) :
    diagPrecondUpdate hInv g = fun k ↦ hInv k * g k := by
  rfl

/-- Pointwise evaluation of `diagPrecondUpdate`. -/
@[simp, grind =]
theorem diagPrecondUpdate_apply {κ : Type*} (hInv g : κ → ℝ) (k : κ) :
    diagPrecondUpdate hInv g k = hInv k * g k := by
  rfl

/-- Conditional stochastic-update bias `b_t = E[uHat | m'] - target`. -/
def condUpdateBias {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (uHat target : Ω → E) : Ω → E :=
  fun ω ↦ P[uHat | m'] ω - target ω

/-- Unapplied definitional equality for `condUpdateBias`. -/
theorem condUpdateBias_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (uHat target : Ω → E) :
    condUpdateBias m' P uHat target = fun ω ↦ P[uHat | m'] ω - target ω := by
  rfl

/-- Pointwise evaluation of `condUpdateBias`. -/
@[simp, grind =]
theorem condUpdateBias_apply {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (uHat target : Ω → E) (ω : Ω) :
    condUpdateBias m' P uHat target ω = P[uHat | m'] ω - target ω := by
  rfl

/-- Conditional update variance `σ_t^2 = E[‖uHat - E[uHat | m']‖^2 | m']`. -/
def condUpdateVar {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (uHat : Ω → E) : Ω → ℝ :=
  fun ω ↦ P[fun ω' ↦ ‖uHat ω' - P[uHat | m'] ω'‖ ^ 2 | m'] ω

/-- Unapplied definitional equality for `condUpdateVar`. -/
theorem condUpdateVar_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (uHat : Ω → E) :
    condUpdateVar m' P uHat =
      fun ω ↦ P[fun ω' ↦ ‖uHat ω' - P[uHat | m'] ω'‖ ^ 2 | m'] ω := by
  rfl

/-- Pointwise evaluation of `condUpdateVar`. -/
@[simp, grind =]
theorem condUpdateVar_apply {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω)
    (uHat : Ω → E) (ω : Ω) :
    condUpdateVar m' P uHat ω = P[fun ω' ↦ ‖uHat ω' - P[uHat | m'] ω'‖ ^ 2 | m'] ω := by
  rfl

/-- Scalar gradient–preconditioner coupling bias
`E[hHat * gHat | m'] - E[hHat | m'] * E[gHat | m']`. -/
def couplingBiasScalar {Ω : Type*} {mΩ : MeasurableSpace Ω} (m' : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) (hHat gHat : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ P[fun ω' ↦ hHat ω' * gHat ω' | m'] ω - P[hHat | m'] ω * P[gHat | m'] ω

/-- Unapplied definitional equality for `couplingBiasScalar`. -/
theorem couplingBiasScalar_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (m' : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) (hHat gHat : Ω → ℝ) :
    couplingBiasScalar m' P hHat gHat =
      fun ω ↦ P[fun ω' ↦ hHat ω' * gHat ω' | m'] ω - P[hHat | m'] ω * P[gHat | m'] ω := by
  rfl

/-- Pointwise evaluation of `couplingBiasScalar`. -/
@[simp, grind =]
theorem couplingBiasScalar_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (m' : MeasurableSpace Ω)
    (P : Measure[mΩ] Ω) (hHat gHat : Ω → ℝ) (ω : Ω) :
    couplingBiasScalar m' P hHat gHat ω =
      P[fun ω' ↦ hHat ω' * gHat ω' | m'] ω - P[hHat | m'] ω * P[gHat | m'] ω := by
  rfl

section MatrixBiasDefs

open scoped Matrix.Norms.Elementwise

/-- Matrix gradient–preconditioner coupling bias
`E[Hhat *ᵥ ghat | m'] - E[Hhat | m'] *ᵥ E[ghat | m']` under the elementwise matrix norm. -/
def couplingBiasMat {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (Hhat : Ω → Matrix d d ℝ) (ghat : Ω → d → ℝ) :
    Ω → d → ℝ :=
  fun ω ↦ P[fun ω' ↦ Hhat ω' *ᵥ ghat ω' | m'] ω - (P[Hhat | m'] ω) *ᵥ (P[ghat | m'] ω)

/-- Unapplied definitional equality for `couplingBiasMat`. -/
theorem couplingBiasMat_def {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (Hhat : Ω → Matrix d d ℝ) (ghat : Ω → d → ℝ) :
    couplingBiasMat m' P Hhat ghat =
      fun ω ↦ P[fun ω' ↦ Hhat ω' *ᵥ ghat ω' | m'] ω - (P[Hhat | m'] ω) *ᵥ (P[ghat | m'] ω) := by
  rfl

/-- Pointwise evaluation of `couplingBiasMat`. -/
@[simp, grind =]
theorem couplingBiasMat_apply {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (Hhat : Ω → Matrix d d ℝ) (ghat : Ω → d → ℝ)
    (ω : Ω) :
    couplingBiasMat m' P Hhat ghat ω =
      P[fun ω' ↦ Hhat ω' *ᵥ ghat ω' | m'] ω - (P[Hhat | m'] ω) *ᵥ (P[ghat | m'] ω) := by
  rfl

/-- Matrix inverse-preconditioner bias `(E[Hhat | m'] - H) *ᵥ grad` under the elementwise
matrix norm. -/
def inverseBiasMat {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (Hhat : Ω → Matrix d d ℝ) (H : Matrix d d ℝ)
    (grad : d → ℝ) : Ω → d → ℝ :=
  fun ω ↦ (P[Hhat | m'] ω - H) *ᵥ grad

/-- Unapplied definitional equality for `inverseBiasMat`. -/
theorem inverseBiasMat_def {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (Hhat : Ω → Matrix d d ℝ) (H : Matrix d d ℝ)
    (grad : d → ℝ) :
    inverseBiasMat m' P Hhat H grad = fun ω ↦ (P[Hhat | m'] ω - H) *ᵥ grad := by
  rfl

/-- Pointwise evaluation of `inverseBiasMat`. -/
@[simp, grind =]
theorem inverseBiasMat_apply {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    (m' : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (Hhat : Ω → Matrix d d ℝ) (H : Matrix d d ℝ)
    (grad : d → ℝ) (ω : Ω) :
    inverseBiasMat m' P Hhat H grad ω = (P[Hhat | m'] ω - H) *ᵥ grad := by
  rfl

end MatrixBiasDefs

end UpdatesAndBiases

/-! ### 2. Diagonal, Jackknife, and Matrix Inverse-Root Corrections -/

section BiasCorrections

/-- Damped scalar inverse map `p ↦ (p + λ)⁻¹`. -/
def invDamped (lam p : ℝ) : ℝ := (p + lam)⁻¹

/-- Unapplied definitional equality for `invDamped`. -/
theorem invDamped_def (lam : ℝ) : invDamped lam = fun p ↦ (p + lam)⁻¹ := by
  rfl

/-- Pointwise evaluation of `invDamped`. -/
@[simp, grind =]
theorem invDamped_apply (lam p : ℝ) : invDamped lam p = (p + lam)⁻¹ := by
  rfl

/-- Second derivative `2 / (p + λ)^3` of `invDamped lam`. -/
def invDampedDeriv2 (lam p : ℝ) : ℝ := 2 / (p + lam) ^ 3

/-- Unapplied definitional equality for `invDampedDeriv2`. -/
theorem invDampedDeriv2_def (lam : ℝ) : invDampedDeriv2 lam = fun p ↦ 2 / (p + lam) ^ 3 := by
  rfl

/-- Pointwise evaluation of `invDampedDeriv2`. -/
@[simp, grind =]
theorem invDampedDeriv2_apply (lam p : ℝ) : invDampedDeriv2 lam p = 2 / (p + lam) ^ 3 := by
  rfl

/-- Second-order delta-method corrected inverse `(p̄ + λ)⁻¹ - V̂(p̄) / (p̄ + λ)³`. -/
def diagCorrectedInv (lam : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ProbabilityTheory.deltaMethodBiasCorrected (invDamped lam) (invDampedDeriv2 lam) p

/-- Unapplied definitional equality for `diagCorrectedInv`. -/
theorem diagCorrectedInv_def (lam : ℝ) {ι : Type*} [Fintype ι] :
    (diagCorrectedInv lam : (ι → ℝ) → ℝ) =
      ProbabilityTheory.deltaMethodBiasCorrected (invDamped lam) (invDampedDeriv2 lam) := by
  rfl

/-- Explicit algebraic formula for `diagCorrectedInv`. -/
@[simp, grind =]
theorem diagCorrectedInv_apply (lam : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    diagCorrectedInv lam p =
      (ProbabilityTheory.sampleMean p + lam)⁻¹ -
        ProbabilityTheory.sampleVarOfMean p / (ProbabilityTheory.sampleMean p + lam) ^ 3 := by
  rw [diagCorrectedInv_def, ProbabilityTheory.deltaMethodBiasCorrected_apply, invDamped_apply,
    invDampedDeriv2_apply]
  ring

/-- Nonnegatively clipped diagonal bias-corrected inverse `max 0 (diagCorrectedInv lam p)`. -/
def diagCorrectedInvClipped (lam : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  max 0 (diagCorrectedInv lam p)

/-- Unapplied definitional equality for `diagCorrectedInvClipped`. -/
theorem diagCorrectedInvClipped_def (lam : ℝ) {ι : Type*} [Fintype ι] :
    (diagCorrectedInvClipped lam : (ι → ℝ) → ℝ) = fun p ↦ max 0 (diagCorrectedInv lam p) := by
  rfl

/-- Pointwise evaluation of `diagCorrectedInvClipped`. -/
@[simp, grind =]
theorem diagCorrectedInvClipped_apply (lam : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    diagCorrectedInvClipped lam p = max 0 (diagCorrectedInv lam p) := by
  rfl

/-- `diagCorrectedInvClipped` is unconditionally nonnegative. -/
theorem diagCorrectedInvClipped_nonneg (lam : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    0 ≤ diagCorrectedInvClipped lam p := le_max_left 0 _

/-- Coordinatewise clipped diagonal bias-corrected inverse preconditioner. -/
def diagCorrectedInvVec (lam : ℝ) {ι κ : Type*} [Fintype ι] (p : ι → κ → ℝ) : κ → ℝ :=
  fun k ↦ diagCorrectedInvClipped lam (fun j ↦ p j k)

/-- Unapplied definitional equality for `diagCorrectedInvVec`. -/
theorem diagCorrectedInvVec_def (lam : ℝ) {ι κ : Type*} [Fintype ι] (p : ι → κ → ℝ) :
    diagCorrectedInvVec lam p = fun k ↦ diagCorrectedInvClipped lam (fun j ↦ p j k) := by
  rfl

/-- Pointwise evaluation of `diagCorrectedInvVec`. -/
@[simp, grind =]
theorem diagCorrectedInvVec_apply (lam : ℝ) {ι κ : Type*} [Fintype ι] (p : ι → κ → ℝ) (k : κ) :
    diagCorrectedInvVec lam p k = diagCorrectedInvClipped lam (fun j ↦ p j k) := by
  rfl

/-- Leave-one-microbatch-out mean `P̄_{(-j)} = n⁻¹ • ∑ l ≠ j, P l` on `n + 1` microbatches. -/
def looMicrobatchMean {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Fin (n + 1) → E) (j : Fin (n + 1)) : E :=
  microbatchMean (j.removeNth P)

/-- Unapplied definitional equality for `looMicrobatchMean`. -/
theorem looMicrobatchMean_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Fin (n + 1) → E) :
    looMicrobatchMean P = fun j ↦ microbatchMean (j.removeNth P) := by
  rfl

/-- Pointwise evaluation of `looMicrobatchMean`. -/
@[simp, grind =]
theorem looMicrobatchMean_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Fin (n + 1) → E) (j : Fin (n + 1)) :
    looMicrobatchMean P j = (n : ℝ)⁻¹ • ∑ l : Fin n, j.removeNth P l := by
  rw [looMicrobatchMean_def]
  simp [microbatchMean_apply]

/-- Quenouille delete-one-microbatch jackknife bias-corrected inverse `T_jack(P)`. -/
def jackknifeInvCorrected {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (P : Fin (n + 1) → E) : E :=
  ProbabilityTheory.jackknifeBiasCorrected
    (fun z : Fin (n + 1) → E ↦ T (microbatchMean z))
    (fun y : Fin n → E ↦ T (microbatchMean y)) P

/-- Unapplied definitional equality for `jackknifeInvCorrected`. -/
theorem jackknifeInvCorrected_def {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) :
    jackknifeInvCorrected (n := n) T = fun P ↦ ProbabilityTheory.jackknifeBiasCorrected
      (fun z : Fin (n + 1) → E ↦ T (microbatchMean z))
      (fun y : Fin n → E ↦ T (microbatchMean y)) P := by
  rfl

/-- Explicit replicate formula `m T(P̄) - ((m - 1) / m) • ∑ j, T(P̄_{(-j)})` for `m = n + 1`. -/
theorem jackknifeInvCorrected_apply {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (P : Fin (n + 1) → E) :
    jackknifeInvCorrected T P =
      ((n + 1 : ℕ) : ℝ) • T (microbatchMean P) -
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) • ∑ j : Fin (n + 1), T (looMicrobatchMean P j) := by
  rw [jackknifeInvCorrected_def]; dsimp only
  rw [ProbabilityTheory.jackknifeBiasCorrected_def, ProbabilityTheory.jackknifeMean_def]
  simp only [ProbabilityTheory.jackknifeReplicate_apply, smul_smul]
  simp_rw [looMicrobatchMean_def]
  rw [← div_eq_mul_inv]

/-- Damped scalar inverse-root map `x ↦ (x + λ₀)^(-α)`. -/
def invRootDamped (alpha lam0 x : ℝ) : ℝ := (x + lam0) ^ (-alpha)

/-- Unapplied definitional equality for `invRootDamped`. -/
theorem invRootDamped_def (alpha lam0 : ℝ) :
    invRootDamped alpha lam0 = fun x ↦ (x + lam0) ^ (-alpha) := by
  rfl

/-- Pointwise evaluation of `invRootDamped`. -/
@[simp, grind =]
theorem invRootDamped_apply (alpha lam0 x : ℝ) :
    invRootDamped alpha lam0 x = (x + lam0) ^ (-alpha) := by
  rfl

/-- Second derivative `α(α + 1)(x + λ₀)^(-α - 2)` of `invRootDamped alpha lam0`. -/
def invRootDampedDeriv2 (alpha lam0 x : ℝ) : ℝ :=
  alpha * (alpha + 1) * (x + lam0) ^ (-alpha - 2)

/-- Unapplied definitional equality for `invRootDampedDeriv2`. -/
theorem invRootDampedDeriv2_def (alpha lam0 : ℝ) :
    invRootDampedDeriv2 alpha lam0 =
      fun x ↦ alpha * (alpha + 1) * (x + lam0) ^ (-alpha - 2) := by
  rfl

/-- Pointwise evaluation of `invRootDampedDeriv2`. -/
@[simp, grind =]
theorem invRootDampedDeriv2_apply (alpha lam0 x : ℝ) :
    invRootDampedDeriv2 alpha lam0 x = alpha * (alpha + 1) * (x + lam0) ^ (-alpha - 2) := by
  rfl

/-- Projected microbatch diagonal `(Qᵀ * P_j * Q)_{k,k}` in the eigenbasis `Q` of `P̄`. -/
def projMicrobatchDiag {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (j : ι) (k : d) : ℝ :=
  let Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
  (Qᵀ * P j * Q) k k

/-- Unapplied definitional equality for `projMicrobatchDiag`. -/
theorem projMicrobatchDiag_def {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (j : ι) :
    projMicrobatchDiag hPbar j = fun k ↦
      let Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
      (Qᵀ * P j * Q) k k := by
  rfl

/-- Pointwise evaluation of `projMicrobatchDiag`. -/
@[simp, grind =]
theorem projMicrobatchDiag_apply {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (j : ι) (k : d) :
    projMicrobatchDiag hPbar j k =
      (((Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary : Matrix d d ℝ)ᵀ * P j *
        ((Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary : Matrix d d ℝ)) k k := by
  rfl

/-- Averaging the projected microbatch diagonal entries recovers the `k`-th eigenvalue of `P̄`. -/
theorem sampleMean_projMicrobatchDiag {ι d : Type*} [Fintype ι] [Nonempty ι] [Fintype d]
    [DecidableEq d] {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (k : d) :
    ProbabilityTheory.sampleMean (fun j ↦ projMicrobatchDiag hPbar j k) =
      (Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvalues k := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hPbar
  let Q : Matrix d d ℝ := ↑hH.eigenvectorUnitary
  have hm : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean_mat : Qᵀ * microbatchMean P * Q = Matrix.diagonal hH.eigenvalues := by
    have hspec : microbatchMean P = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
      simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hUU : Qᵀ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    calc Qᵀ * microbatchMean P * Q
        = Qᵀ * (Q * Matrix.diagonal hH.eigenvalues * Qᵀ) * Q := by
          conv_lhs => rw [hspec]
      _ = (Qᵀ * Q) * Matrix.diagonal hH.eigenvalues * (Qᵀ * Q) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hsum_mat :
      ∑ j : ι, (Qᵀ * P j * Q) k k = (Fintype.card ι : ℝ) * (Qᵀ * microbatchMean P * Q) k k := by
    rw [microbatchMean_apply, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    have hmul : Qᵀ * (∑ j : ι, P j) * Q = ∑ j : ι, Qᵀ * P j * Q := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hmul, Matrix.sum_apply]
  rw [ProbabilityTheory.sampleMean_apply]
  simp_rw [projMicrobatchDiag_apply]
  change (∑ j : ι, (Qᵀ * P j * Q) k k) / (Fintype.card ι : ℝ) = _
  rw [hsum_mat, hmean_mat, Matrix.diagonal_apply_eq, mul_div_cancel_left₀ _ hm]

/-- Bias-corrected inverse-root eigenvalue `d̃_k = T_α(λ_k) - (1/2) T_α''(λ_k) V̂(λ̄_k)`. -/
def matrixInvRootEig (alpha lam0 : ℝ) {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (k : d) : ℝ :=
  ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
    (invRootDampedDeriv2 alpha lam0) (fun j ↦ projMicrobatchDiag hPbar j k)

/-- Unapplied definitional equality for `matrixInvRootEig`. -/
theorem matrixInvRootEig_def (alpha lam0 : ℝ) {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) :
    matrixInvRootEig alpha lam0 hPbar = fun k ↦
      ProbabilityTheory.deltaMethodBiasCorrected (invRootDamped alpha lam0)
        (invRootDampedDeriv2 alpha lam0) (fun j ↦ projMicrobatchDiag hPbar j k) := by
  rfl

/-- Pointwise evaluation of `matrixInvRootEig` using the eigenvalues of `P̄` when `ι` is
nonempty. -/
theorem matrixInvRootEig_apply (alpha lam0 : ℝ) {ι d : Type*} [Fintype ι] [Nonempty ι] [Fintype d]
    [DecidableEq d] {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (k : d) :
    matrixInvRootEig alpha lam0 hPbar k =
      ((Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvalues k + lam0) ^ (-alpha) -
        (1 / 2 : ℝ) * alpha * (alpha + 1) *
          ((Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvalues k + lam0) ^ (-alpha - 2) *
          ProbabilityTheory.sampleVarOfMean (fun j ↦ projMicrobatchDiag hPbar j k) := by
  rw [matrixInvRootEig_def]; dsimp only
  rw [ProbabilityTheory.deltaMethodBiasCorrected_apply, sampleMean_projMicrobatchDiag hPbar k,
    invRootDamped_apply, invRootDampedDeriv2_apply]
  ring

/-- Optional `[0, dMax]` spectral eigenvalue clamp. -/
def clipSpectrum (dMax : Option ℝ) (x : ℝ) : ℝ :=
  match dMax with
  | none => max 0 x
  | some M => min M (max 0 x)

/-- Pointwise evaluation of `clipSpectrum` with no upper cap. -/
@[simp, grind =]
theorem clipSpectrum_none (x : ℝ) : clipSpectrum none x = max 0 x := by
  rfl

/-- Pointwise evaluation of `clipSpectrum` with upper cap `M`. -/
@[simp, grind =]
theorem clipSpectrum_some (M x : ℝ) : clipSpectrum (some M) x = min M (max 0 x) := by
  rfl

/-- Corrected matrix inverse-root preconditioner `Q diag(d̃) Qᵀ` reconstructed in the eigenbasis
`Q` of `P̄`. -/
def matrixCorrectedInvRoot (alpha lam0 : ℝ) (dMax : Option ℝ) {ι d : Type*} [Fintype ι]
    [Fintype d] [DecidableEq d] {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) :
    Matrix d d ℝ :=
  let Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
  Q * Matrix.diagonal (fun k ↦ clipSpectrum dMax (matrixInvRootEig alpha lam0 hPbar k)) * Qᵀ

/-- Definitional formula for `matrixCorrectedInvRoot`. -/
theorem matrixCorrectedInvRoot_def (alpha lam0 : ℝ) (dMax : Option ℝ) {ι d : Type*} [Fintype ι]
    [Fintype d] [DecidableEq d] {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) :
    matrixCorrectedInvRoot alpha lam0 dMax hPbar =
      let Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
      Q * Matrix.diagonal (fun k ↦ clipSpectrum dMax (matrixInvRootEig alpha lam0 hPbar k)) *
        Qᵀ := by
  rfl

/-- The reconstructed matrix `matrixCorrectedInvRoot` is symmetric (and PSD whenever `0 ≤ dMax`). -/
theorem matrixCorrectedInvRoot_isSymm (alpha lam0 : ℝ) (dMax : Option ℝ) {ι d : Type*}
    [Fintype ι] [Fintype d] [DecidableEq d] {P : ι → Matrix d d ℝ}
    (hPbar : (microbatchMean P).IsSymm) :
    (matrixCorrectedInvRoot alpha lam0 dMax hPbar).IsSymm := by
  rw [matrixCorrectedInvRoot_def]
  dsimp only
  set Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
  set dVec : d → ℝ := fun k ↦ clipSpectrum dMax (matrixInvRootEig alpha lam0 hPbar k)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

end BiasCorrections

/-! ### 3. Spectral Bounds and Convergence Assumptions (`ass:smooth`, `ass:pl`) -/

section ConvergenceAssumptions

/-- Symmetric two-sided spectral operator bounds `μ_H I ⪯ H ⪯ M_H I` (`0 < μ_H ≤ M_H`) on a real
inner product space. -/
def OperatorSpectralBounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (muH MH : ℝ) (H : E →L[ℝ] E) : Prop :=
  0 < muH ∧ muH ≤ MH ∧ (H : E →ₗ[ℝ] E).IsSymmetric ∧
    ∀ x : E, muH * ‖x‖ ^ 2 ≤ ⟪x, H x⟫ ∧ ⟪x, H x⟫ ≤ MH * ‖x‖ ^ 2

/-- Definitional unfolding of `OperatorSpectralBounds`. -/
theorem operatorSpectralBounds_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (muH MH : ℝ) (H : E →L[ℝ] E) :
    OperatorSpectralBounds muH MH H =
      (0 < muH ∧ muH ≤ MH ∧ (H : E →ₗ[ℝ] E).IsSymmetric ∧
        ∀ x : E, muH * ‖x‖ ^ 2 ≤ ⟪x, H x⟫ ∧ ⟪x, H x⟫ ≤ MH * ‖x‖ ^ 2) := by
  rfl

/-- Characterization of `OperatorSpectralBounds`. -/
@[simp, grind =]
theorem operatorSpectralBounds_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {muH MH : ℝ} {H : E →L[ℝ] E} :
    OperatorSpectralBounds muH MH H ↔
      0 < muH ∧ muH ≤ MH ∧ (H : E →ₗ[ℝ] E).IsSymmetric ∧
        ∀ x : E, muH * ‖x‖ ^ 2 ≤ ⟪x, H x⟫ ∧ ⟪x, H x⟫ ≤ MH * ‖x‖ ^ 2 := by
  exact Iff.rfl

/-- Effective one-step descent coefficient
`c_bias = η μ_H (1 - ρ_bias) - (L η² / 2)(M_H + ρ_bias μ_H)²`. -/
def cBias (L muH MH rhoBias eta : ℝ) : ℝ :=
  eta * muH * (1 - rhoBias) - (L * eta ^ 2 / 2) * (MH + rhoBias * muH) ^ 2

/-- Unapplied definitional equality for `cBias`. -/
theorem cBias_def (L muH MH rhoBias : ℝ) :
    cBias L muH MH rhoBias = fun eta ↦
      eta * muH * (1 - rhoBias) - (L * eta ^ 2 / 2) * (MH + rhoBias * muH) ^ 2 := by
  rfl

/-- Pointwise evaluation of `cBias`. -/
@[simp, grind =]
theorem cBias_apply (L muH MH rhoBias eta : ℝ) :
    cBias L muH MH rhoBias eta =
      eta * muH * (1 - rhoBias) - (L * eta ^ 2 / 2) * (MH + rhoBias * muH) ^ 2 := by
  rfl

/-- Smoothness, lower bound, spectral preconditioning, bounded relative bias, and bounded
conditional variance along the stochastic preconditioned iteration `θ_{t+1} = θ_t - η uHat_t`
(Assumption `\label{ass:smooth}`). -/
structure PrecondOptAssump {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ℱ : Filtration ℕ mΩ) (P : Measure[mΩ] Ω)
    (f : E → ℝ) (grad : E → E) (theta uHat : ℕ → Ω → E) (H : ℕ → Ω → (E →L[ℝ] E))
    (L fStar muH MH rhoBias sigmaSq eta : ℝ) : Prop where
  /-- Objective `f` is `L`-smooth with gradient `grad`. -/
  smooth : TauCeti.HasLipschitzGrad L f grad
  /-- Strict positivity of the smoothness constant `L > 0`. -/
  L_pos : 0 < L
  /-- Uniform lower bound `fStar ≤ f x`. -/
  lower_bound : ∀ x : E, fStar ≤ f x
  /-- Symmetric positive-definite spectral bounds `μ_H I ⪯ H_t ⪯ M_H I`. -/
  spectral_bounds : ∀ t ω, OperatorSpectralBounds muH MH (H t ω)
  /-- Nonnegativity of relative bias level `0 ≤ ρ_bias`. -/
  rhoBias_nonneg : 0 ≤ rhoBias
  /-- Strict contraction of relative bias `ρ_bias < 1`. -/
  rhoBias_lt_one : rhoBias < 1
  /-- Nonnegativity of conditional variance bound `0 ≤ σ²`. -/
  sigmaSq_nonneg : 0 ≤ sigmaSq
  /-- Positivity of constant step size `η > 0`. -/
  eta_pos : 0 < eta
  /-- Initial iterate `θ₀` is strongly `ℱ 0`-measurable. -/
  theta_zero_adapted : StronglyMeasurable[ℱ 0] (theta 0)
  /-- Initial iterate `θ₀` belongs to `L²(P)`. -/
  theta_zero_L2 : MemLp (theta 0) 2 P
  /-- Preconditioned stochastic update recursion `θ_{t+1} = θ_t - η • uHat_t`. -/
  theta_step : ∀ t ω, theta (t + 1) ω = theta t ω - eta • uHat t ω
  /-- Stochastic update `uHat_t` is strongly `ℱ (t + 1)`-measurable. -/
  uHat_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (uHat t)
  /-- Stochastic update `uHat_t` belongs to `L²(P)`. -/
  uHat_L2 : ∀ t, MemLp (uHat t) 2 P
  /-- Bounded relative conditional bias
  `‖E[uHat_t | ℱ_t] - H_t ∇f(θ_t)‖ ≤ ρ_bias μ_H ‖∇f(θ_t)‖`. -/
  rel_bias_le : ∀ t, ∀ᵐ ω ∂P,
    ‖P[uHat t | ℱ t] ω - H t ω (grad (theta t ω))‖ ≤ rhoBias * muH * ‖grad (theta t ω)‖
  /-- Bounded conditional update variance `E[‖uHat_t - E[uHat_t | ℱ_t]‖² | ℱ_t] ≤ σ²`. -/
  cond_var_le : ∀ t, ∀ᵐ ω ∂P,
    condUpdateVar (ℱ t) P (uHat t) ω ≤ sigmaSq

/-- Polyak–Łojasiewicz condition (Assumption `\label{ass:pl}`) via
`TauCeti.IsPolyakLojasiewicz`. -/
def PLCondition {E : Type*} [SeminormedAddCommGroup E]
    (muPL fStar : ℝ) (f : E → ℝ) (grad : E → E) : Prop :=
  TauCeti.IsPolyakLojasiewicz muPL fStar f grad

/-- Unapplied definitional equality for `PLCondition`. -/
theorem plCondition_def {E : Type*} [SeminormedAddCommGroup E]
    (muPL fStar : ℝ) (f : E → ℝ) (grad : E → E) :
    PLCondition muPL fStar f grad = TauCeti.IsPolyakLojasiewicz muPL fStar f grad := by
  rfl

/-- Characterization of `PLCondition`. -/
@[simp, grind =]
theorem plCondition_iff {E : Type*} [SeminormedAddCommGroup E]
    {muPL fStar : ℝ} {f : E → ℝ} {grad : E → E} :
    PLCondition muPL fStar f grad ↔ TauCeti.IsPolyakLojasiewicz muPL fStar f grad := by
  exact Iff.rfl

end ConvergenceAssumptions

end Papers.arxiv_2605_20756

end
