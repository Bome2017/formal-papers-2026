module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Resolvent Fixed-Point System and MCR² Deterministic Equivalents

Deterministic-equivalent fixed-point definitions, matrix positivity API, and concrete non-vacuity
witnesses for cooperative multi-device MIMO precoding (Section 4 of Hongru Li et al.,
*Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`),
formalized with standard Lean axioms.

## Main definitions

1. **Resolvent fixed-point system and MCR² deterministic equivalents**
   (`04-deterministic-equivalent.tex`):
   `sumFactorMatrix`, `resolventMat`, `thetaReceive`, `thetaTransmit`, `fpStepReceive`,
   `fpStepTransmit`, `IsResolventFixedPoint`, `alg1Step`, `alg1Iterate`, `blockDeltaMat`,
   `mcrThetaReceive`, `mcrThetaTransmit`, `IsMcrFixedPoint`, `detEquivRateRepaired`,
   `detEquivRateLiteral`, `detEquivUtilityRepaired`, `detEquivUtilityLiteral`.
2. **Resolvent and deterministic-equivalent positivity properties**:
   Positivity, invertibility, and determinant bounds for `resolventMat`, `thetaReceive`,
   `thetaTransmit`, `blockDeltaMat`, and `mcrThetaReceive`.
3. **Concrete non-vacuity witness**:
   `exists_nondegenerate_witness` on `K = 2`, `N_r = 2`, `N_t = ![2, 2]`, `d = ![2, 2]`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

/-! ### 1. Resolvent Fixed-Point System and MCR² Deterministic Equivalents -/

/-- Sum of factorized bilinear random matrix products `∑ k, A k * X k * Atilde k`. -/
def sumFactorMatrix {K : ℕ} {ιr ιt : Type*} {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) : Matrix ιr ιt ℂ :=
  ∑ k : Fin K, A k * X k * Atilde k

/-- Definitional equality for `sumFactorMatrix`. -/
theorem sumFactorMatrix_def {K : ℕ} {ιr ιt : Type*} {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    sumFactorMatrix A X Atilde = ∑ k : Fin K, A k * X k * Atilde k := by rfl

/-- Entrywise evaluation of `sumFactorMatrix`. -/
@[simp]
theorem sumFactorMatrix_apply {K : ℕ} {ιr ιt : Type*} {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (i : ιr) (j : ιt) :
    sumFactorMatrix A X Atilde i j = ∑ k : Fin K, (A k * X k * Atilde k) i j := by
  simp [sumFactorMatrix, Matrix.sum_apply]

/-- Resolvent matrix `(-z * I + Z * Zᴴ)⁻¹` of a sample matrix `Z` at parameter `z`. -/
def resolventMat {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    (Z : Matrix ιr ιt ℂ) (z : ℝ) : Matrix ιr ιr ℂ :=
  (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z * Zᴴ)⁻¹

/-- Definitional equality for `resolventMat`. -/
theorem resolventMat_def {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    (Z : Matrix ιr ιt ℂ) (z : ℝ) :
    resolventMat Z z = (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z * Zᴴ)⁻¹ := by rfl

/-- Deterministic receive-side resolvent approximation `Θ(z)`. -/
def thetaReceive {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (z : ℝ) (δtilde : Fin K → ℝ) : Matrix ιr ιr ℂ :=
  ((-z⁻¹ : ℝ) : ℂ) • (1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k)⁻¹

/-- Definitional equality for `thetaReceive`. -/
theorem thetaReceive_def {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (z : ℝ) (δtilde : Fin K → ℝ) :
    thetaReceive Ω z δtilde =
      ((-z⁻¹ : ℝ) : ℂ) • (1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k)⁻¹ := by rfl

/-- Deterministic transmit-side resolvent approximation `Θ̃(z)`. -/
def thetaTransmit {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    (Ωtilde : Fin K → Matrix ιt ιt ℂ) (z : ℝ) (δ : Fin K → ℝ) : Matrix ιt ιt ℂ :=
  ((-z⁻¹ : ℝ) : ℂ) • (1 + ∑ k : Fin K, (δ k : ℂ) • Ωtilde k)⁻¹

/-- Definitional equality for `thetaTransmit`. -/
theorem thetaTransmit_def {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    (Ωtilde : Fin K → Matrix ιt ιt ℂ) (z : ℝ) (δ : Fin K → ℝ) :
    thetaTransmit Ωtilde z δ =
      ((-z⁻¹ : ℝ) : ℂ) • (1 + ∑ k : Fin K, (δ k : ℂ) • Ωtilde k)⁻¹ := by rfl

/-- Receive-side fixed-point update map sending `δtilde` to `δ`. -/
def fpStepReceive {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (z : ℝ)
    (δtilde : Fin K → ℝ) (k : Fin K) : ℝ :=
  (M k : ℝ)⁻¹ * (Ω k * thetaReceive Ω z δtilde).trace.re

/-- Definitional equality for `fpStepReceive`. -/
theorem fpStepReceive_def {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (z : ℝ) :
    fpStepReceive Ω M z = fun δtilde k ↦
      (M k : ℝ)⁻¹ * (Ω k * thetaReceive Ω z δtilde).trace.re := by rfl

/-- Coordinatewise evaluation of `fpStepReceive`. -/
@[simp]
theorem fpStepReceive_apply {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    (Ω : Fin K → Matrix ιr ιr ℂ) (M : Fin K → ℕ) (z : ℝ) (δtilde : Fin K → ℝ) (k : Fin K) :
    fpStepReceive Ω M z δtilde k =
      (M k : ℝ)⁻¹ * (Ω k * thetaReceive Ω z δtilde).trace.re := by rfl

/-- Transmit-side fixed-point update map sending `δ` to `δtilde`. -/
def fpStepTransmit {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) (z : ℝ)
    (δ : Fin K → ℝ) (k : Fin K) : ℝ :=
  (M k : ℝ)⁻¹ * (Ωtilde k * thetaTransmit Ωtilde z δ).trace.re

/-- Definitional equality for `fpStepTransmit`. -/
theorem fpStepTransmit_def {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) (z : ℝ) :
    fpStepTransmit Ωtilde M z = fun δ k ↦
      (M k : ℝ)⁻¹ * (Ωtilde k * thetaTransmit Ωtilde z δ).trace.re := by rfl

/-- Coordinatewise evaluation of `fpStepTransmit`. -/
@[simp]
theorem fpStepTransmit_apply {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) (z : ℝ) (δ : Fin K → ℝ) (k : Fin K) :
    fpStepTransmit Ωtilde M z δ k =
      (M k : ℝ)⁻¹ * (Ωtilde k * thetaTransmit Ωtilde z δ).trace.re := by rfl

section ResolventFP
variable {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
  (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) (z : ℝ)

/-- Positive solution predicate for the general resolvent fixed-point system. -/
def IsResolventFixedPoint (δ δtilde : Fin K → ℝ) : Prop :=
  (∀ k, 0 < δ k ∧ 0 < δtilde k) ∧
    δ = fpStepReceive Ω M z δtilde ∧ δtilde = fpStepTransmit Ωtilde M z δ

/-- Definitional equality for `IsResolventFixedPoint`. -/
theorem isResolventFixedPoint_def (δ δtilde : Fin K → ℝ) :
    IsResolventFixedPoint Ω Ωtilde M z δ δtilde =
      ((∀ k, 0 < δ k ∧ 0 < δtilde k) ∧
        δ = fpStepReceive Ω M z δtilde ∧ δtilde = fpStepTransmit Ωtilde M z δ) := by rfl

/-- Characterization of `IsResolventFixedPoint`. -/
@[simp]
theorem isResolventFixedPoint_iff (δ δtilde : Fin K → ℝ) :
    IsResolventFixedPoint Ω Ωtilde M z δ δtilde ↔
      (∀ k, 0 < δ k ∧ 0 < δtilde k) ∧
        δ = fpStepReceive Ω M z δtilde ∧ δtilde = fpStepTransmit Ωtilde M z δ := by
  dsimp [IsResolventFixedPoint]; exact Iff.rfl

/-- Single synchronous fixed-point iteration step. -/
def alg1Step (p : (Fin K → ℝ) × (Fin K → ℝ)) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (fpStepReceive Ω M z p.2, fpStepTransmit Ωtilde M z p.1)

/-- Definitional equality for `alg1Step`. -/
theorem alg1Step_def : alg1Step Ω Ωtilde M z = fun p ↦
    (fpStepReceive Ω M z p.2, fpStepTransmit Ωtilde M z p.1) := by rfl

/-- Evaluation formula for `alg1Step`. -/
@[simp]
theorem alg1Step_apply (p : (Fin K → ℝ) × (Fin K → ℝ)) :
    alg1Step Ω Ωtilde M z p = (fpStepReceive Ω M z p.2, fpStepTransmit Ωtilde M z p.1) := by rfl

/-- `t`-fold iterate of the fixed-point algorithm from initial positive parameters. -/
def alg1Iterate (δ₀ δtilde₀ : Fin K → ℝ) (t : ℕ) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (alg1Step Ω Ωtilde M z)^[t] (δ₀, δtilde₀)

/-- Definitional equality for `alg1Iterate`. -/
theorem alg1Iterate_def (δ₀ δtilde₀ : Fin K → ℝ) (t : ℕ) :
    alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t =
      (alg1Step Ω Ωtilde M z)^[t] (δ₀, δtilde₀) := by rfl

/-- Base step of `alg1Iterate`. -/
@[simp]
theorem alg1Iterate_zero (δ₀ δtilde₀ : Fin K → ℝ) :
    alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ 0 = (δ₀, δtilde₀) := by rfl

/-- Inductive step of `alg1Iterate`. -/
theorem alg1Iterate_succ (δ₀ δtilde₀ : Fin K → ℝ) (t : ℕ) :
    alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ (t + 1) =
      alg1Step Ω Ωtilde M z (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Equivalence between `IsResolventFixedPoint` and positive fixed points of `alg1Step`. -/
theorem isResolventFixedPoint_iff_alg1Step (δ δtilde : Fin K → ℝ) :
    IsResolventFixedPoint Ω Ωtilde M z δ δtilde ↔
      (∀ k, 0 < δ k ∧ 0 < δtilde k) ∧ alg1Step Ω Ωtilde M z (δ, δtilde) = (δ, δtilde) := by
  simp [IsResolventFixedPoint, alg1Step, Prod.ext_iff, eq_comm]

end ResolventFP

/-- Block-diagonal weighted transmit correlation matrix `D_{C,δ}`. -/
def blockDeltaMat {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (δ : Fin K → ℝ) :
    Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
  Matrix.blockDiagonal' fun k ↦ (δ k : ℂ) • T k

/-- Definitional equality for `blockDeltaMat`. -/
theorem blockDeltaMat_def {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (δ : Fin K → ℝ) :
    blockDeltaMat T δ = Matrix.blockDiagonal' fun k ↦ (δ k : ℂ) • T k := by rfl

/-- Diagonal-block entry evaluation of `blockDeltaMat`. -/
@[simp]
theorem blockDeltaMat_apply_eq {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (δ : Fin K → ℝ)
    (k : Fin K) (i j : Fin (N_t k)) :
    blockDeltaMat T δ ⟨k, i⟩ ⟨k, j⟩ = (δ k : ℂ) * T k i j := by simp [blockDeltaMat]

/-- Off-diagonal block entries of `blockDeltaMat` vanish. -/
@[simp]
theorem blockDeltaMat_apply_ne {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (δ : Fin K → ℝ)
    {k k' : Fin K} (i : Fin (N_t k)) (j : Fin (N_t k')) (h : k ≠ k') :
    blockDeltaMat T δ ⟨k, i⟩ ⟨k', j⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun k ↦ (δ k : ℂ) • T k) i j h

/-- Expansion of `blockDeltaMat` as a weighted sum of `blockTxCorr`. -/
theorem blockDeltaMat_eq_sum_blockTxCorr {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (δ : Fin K → ℝ) :
    blockDeltaMat T δ = ∑ k : Fin K, (δ k : ℂ) • blockTxCorr T k := by
  rw [blockDeltaMat, ← sum_blockTxCorr]
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases ha : a = k <;> by_cases hb : b = k
  · rcases ha with rfl; rcases hb with rfl; simp [blockTxCorr_apply]
  · simp [blockTxCorr_apply, hb]
  · simp [blockTxCorr_apply, ha]
  · simp [blockTxCorr_apply, ha]

/-- Receive-side matrix inverse appearing in the MCR² deterministic equivalent. -/
def mcrThetaReceive {K N_r : ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (δtilde : Fin K → ℝ) :
    Matrix (Fin N_r) (Fin N_r) ℂ :=
  (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k)⁻¹

/-- Definitional equality for `mcrThetaReceive`. -/
theorem mcrThetaReceive_def {K N_r : ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (δtilde : Fin K → ℝ) :
    mcrThetaReceive B δtilde = (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k)⁻¹ := by rfl

/-- Transmit-side matrix inverse appearing in the MCR² deterministic equivalent. -/
def mcrThetaTransmit {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (δ : Fin K → ℝ) :
    Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
  (1 + blockDeltaMat T δ * P)⁻¹

/-- Definitional equality for `mcrThetaTransmit`. -/
theorem mcrThetaTransmit_def {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (δ : Fin K → ℝ) :
    mcrThetaTransmit T P δ = (1 + blockDeltaMat T δ * P)⁻¹ := by rfl

section DetEquiv
variable {K N_r J : ℕ} {N_t : Fin K → ℕ}
  (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)

/-- Positive solution predicate for the MCR² deterministic-equivalent fixed-point system. -/
def IsMcrFixedPoint (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) : Prop :=
  (∀ k, 0 < δ k ∧ 0 < δtilde k) ∧
    (∀ k, δ k = (σsq * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re) ∧
    (∀ k, δtilde k =
      (σsq * (N_t k : ℝ))⁻¹ * (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace.re)

/-- Definitional equality for `IsMcrFixedPoint`. -/
theorem isMcrFixedPoint_def (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) :
    IsMcrFixedPoint B T P σsq δ δtilde =
      ((∀ k, 0 < δ k ∧ 0 < δtilde k) ∧
        (∀ k, δ k = (σsq * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re) ∧
        (∀ k, δtilde k = (σsq * (N_t k : ℝ))⁻¹ *
          (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace.re)) := by rfl

/-- Characterization of `IsMcrFixedPoint`. -/
@[simp]
theorem isMcrFixedPoint_iff (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) :
    IsMcrFixedPoint B T P σsq δ δtilde ↔
      (∀ k, 0 < δ k ∧ 0 < δtilde k) ∧
        (∀ k, δ k = (σsq * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re) ∧
        (∀ k, δtilde k = (σsq * (N_t k : ℝ))⁻¹ *
          (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace.re) := by
  dsimp [IsMcrFixedPoint]; exact Iff.rfl

/-- Repaired deterministic equivalent of the coding-rate term with the `N_{t,k}` factor. -/
def detEquivRateRepaired (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) : ℝ :=
  Real.log (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k).det.re +
    Real.log (1 + blockDeltaMat T δ * P).det.re -
    ∑ k : Fin K, σsq * (N_t k : ℝ) * δ k * δtilde k

/-- Definitional equality for `detEquivRateRepaired`. -/
theorem detEquivRateRepaired_def (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) :
    detEquivRateRepaired B T P σsq δ δtilde =
      Real.log (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T δ * P).det.re -
        ∑ k : Fin K, σsq * (N_t k : ℝ) * δ k * δtilde k := by rfl

/-- Evaluation formula for `detEquivRateRepaired`. -/
@[simp]
theorem detEquivRateRepaired_apply (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) :
    detEquivRateRepaired B T P σsq δ δtilde =
      Real.log (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T δ * P).det.re -
        ∑ k : Fin K, σsq * (N_t k : ℝ) * δ k * δtilde k := by rfl

/-- Compiled literal deterministic-equivalent formula omitting `N_{t,k}` in the coupling sum. -/
def detEquivRateLiteral (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) : ℝ :=
  Real.log (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k).det.re +
    Real.log (1 + blockDeltaMat T δ * P).det.re - ∑ k : Fin K, σsq * δ k * δtilde k

/-- Definitional equality for `detEquivRateLiteral`. -/
theorem detEquivRateLiteral_def (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) :
    detEquivRateLiteral B T P σsq δ δtilde =
      Real.log (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T δ * P).det.re -
        ∑ k : Fin K, σsq * δ k * δtilde k := by rfl

/-- Evaluation formula for `detEquivRateLiteral`. -/
@[simp]
theorem detEquivRateLiteral_apply (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ)
    (δ δtilde : Fin K → ℝ) :
    detEquivRateLiteral B T P σsq δ δtilde =
      Real.log (1 + ∑ k : Fin K, (δtilde k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T δ * P).det.re -
        ∑ k : Fin K, σsq * δ k * δtilde k := by rfl

/-- Repaired deterministic equivalent of the full MCR² utility. -/
def detEquivUtilityRepaired (Ptot : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (Pcls : Fin J → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (δtot δtildeTot : Fin K → ℝ) (δcls δtildeCls : Fin J → Fin K → ℝ) : ℝ :=
  detEquivRateRepaired B T Ptot σsq δtot δtildeTot -
    ∑ j : Fin J, p j * detEquivRateRepaired B T (Pcls j) σsq (δcls j) (δtildeCls j)

/-- Definitional equality for `detEquivUtilityRepaired`. -/
theorem detEquivUtilityRepaired_def (Ptot : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (Pcls : Fin J → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (δtot δtildeTot : Fin K → ℝ) (δcls δtildeCls : Fin J → Fin K → ℝ) :
    detEquivUtilityRepaired B T Ptot Pcls p σsq δtot δtildeTot δcls δtildeCls =
      detEquivRateRepaired B T Ptot σsq δtot δtildeTot -
        ∑ j : Fin J, p j * detEquivRateRepaired B T (Pcls j) σsq (δcls j) (δtildeCls j) := by rfl

/-- Expanded evaluation formula for `detEquivUtilityRepaired`. -/
@[simp]
theorem detEquivUtilityRepaired_apply (Ptot : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (Pcls : Fin J → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (δtot δtildeTot : Fin K → ℝ) (δcls δtildeCls : Fin J → Fin K → ℝ) :
    detEquivUtilityRepaired B T Ptot Pcls p σsq δtot δtildeTot δcls δtildeCls =
      (Real.log (1 + ∑ k : Fin K, (δtildeTot k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T δtot * Ptot).det.re -
        ∑ k : Fin K, σsq * (N_t k : ℝ) * δtot k * δtildeTot k) -
        ∑ j : Fin J, p j *
          (Real.log (1 + ∑ k : Fin K, (δtildeCls j k : ℂ) • B k).det.re +
            Real.log (1 + blockDeltaMat T (δcls j) * Pcls j).det.re -
            ∑ k : Fin K, σsq * (N_t k : ℝ) * δcls j k * δtildeCls j k) := by rfl

/-- Literal deterministic equivalent of the full MCR² utility without `N_{t,k}`. -/
def detEquivUtilityLiteral (Ptot : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (Pcls : Fin J → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (δtot δtildeTot : Fin K → ℝ) (δcls δtildeCls : Fin J → Fin K → ℝ) : ℝ :=
  detEquivRateLiteral B T Ptot σsq δtot δtildeTot -
    ∑ j : Fin J, p j * detEquivRateLiteral B T (Pcls j) σsq (δcls j) (δtildeCls j)

/-- Definitional equality for `detEquivUtilityLiteral`. -/
theorem detEquivUtilityLiteral_def (Ptot : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (Pcls : Fin J → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (δtot δtildeTot : Fin K → ℝ) (δcls δtildeCls : Fin J → Fin K → ℝ) :
    detEquivUtilityLiteral B T Ptot Pcls p σsq δtot δtildeTot δcls δtildeCls =
      detEquivRateLiteral B T Ptot σsq δtot δtildeTot -
        ∑ j : Fin J, p j * detEquivRateLiteral B T (Pcls j) σsq (δcls j) (δtildeCls j) := by rfl

/-- Expanded evaluation formula for `detEquivUtilityLiteral`. -/
@[simp]
theorem detEquivUtilityLiteral_apply (Ptot : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (Pcls : Fin J → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (δtot δtildeTot : Fin K → ℝ) (δcls δtildeCls : Fin J → Fin K → ℝ) :
    detEquivUtilityLiteral B T Ptot Pcls p σsq δtot δtildeTot δcls δtildeCls =
      (Real.log (1 + ∑ k : Fin K, (δtildeTot k : ℂ) • B k).det.re +
        Real.log (1 + blockDeltaMat T δtot * Ptot).det.re -
        ∑ k : Fin K, σsq * δtot k * δtildeTot k) -
        ∑ j : Fin J, p j *
          (Real.log (1 + ∑ k : Fin K, (δtildeCls j k : ℂ) • B k).det.re +
            Real.log (1 + blockDeltaMat T (δcls j) * Pcls j).det.re -
            ∑ k : Fin K, σsq * δcls j k * δtildeCls j k) := by rfl

end DetEquiv

/-! ### 2. Resolvent and Deterministic-Equivalent Positivity Properties -/

private lemma posSemidef_real_smul {n : Type*} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ((r : ℂ) • A).PosSemidef := by
  have h : ((r : ℂ) • A) = r • A := by ext i j; simp [Complex.real_smul]
  rw [h]; exact hA.smul hr

private lemma posDef_one_add_sum_smul {K : ℕ} {ι : Type*} [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : (1 + ∑ k : Fin K, (δ k : ℂ) • Ω k).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ posSemidef_real_smul (hδ k) (hΩ k))

/-- For `z < 0`, `-z • I + Z * Zᴴ` is positive definite. -/
theorem posDef_neg_smul_add_mul_conjTranspose {ιr ιt : Type*}
    [Finite ιr] [DecidableEq ιr] [Fintype ιt] (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z * Zᴴ).PosDef :=
  (Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨neg_pos.mpr hz, rfl⟩)).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose Z)

/-- For `z < 0`, `resolventMat Z z` is positive definite. -/
theorem resolventMat_posDef {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) : (resolventMat Z z).PosDef := by
  rw [resolventMat_def]; exact (posDef_neg_smul_add_mul_conjTranspose Z hz).inv

/-- `thetaReceive` is positive definite for `z < 0`, PSD `Ω_k`, and `0 ≤ δtilde_k`. -/
theorem thetaReceive_posDef {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) :
    (thetaReceive Ω z δtilde).PosDef := by
  rw [thetaReceive_def]
  exact (posDef_one_add_sum_smul hΩ hδ).inv.smul
    (Complex.pos_iff.mpr ⟨neg_pos.mpr (inv_neg''.mpr hz), rfl⟩)

/-- `thetaTransmit` is positive definite for `z < 0`, PSD `Ωtilde_k`, and `0 ≤ δ_k`. -/
theorem thetaTransmit_posDef {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩ : ∀ k, (Ωtilde k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    (thetaTransmit Ωtilde z δ).PosDef := by
  rw [thetaTransmit_def]
  exact (posDef_one_add_sum_smul hΩ hδ).inv.smul
    (Complex.pos_iff.mpr ⟨neg_pos.mpr (inv_neg''.mpr hz), rfl⟩)

/-- `blockDeltaMat T δ` is Hermitian when every `T k` is Hermitian. -/
theorem blockDeltaMat_isHermitian {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).IsHermitian)
    (δ : Fin K → ℝ) : (blockDeltaMat T δ).IsHermitian := by
  rw [blockDeltaMat_eq_sum_blockTxCorr]
  refine isSelfAdjoint_sum Finset.univ fun k _ ↦ ?_
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, (blockTxCorr_isHermitian (hT k)).eq]

/-- `blockDeltaMat T δ` is positive semidefinite when every `T k` is PSD and `0 ≤ δ k`. -/
theorem blockDeltaMat_posSemidef {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : (blockDeltaMat T δ).PosSemidef := by
  rw [blockDeltaMat_eq_sum_blockTxCorr]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦
    posSemidef_real_smul (hδ k) (blockTxCorr_posSemidef (hT k))

/-- `mcrThetaReceive` is positive definite when every `B k` is PSD and `0 ≤ δtilde k`. -/
theorem mcrThetaReceive_posDef {K N_r : ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hB : ∀ k, (B k).PosSemidef)
    {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) : (mcrThetaReceive B δtilde).PosDef := by
  rw [mcrThetaReceive_def]; exact (posDef_one_add_sum_smul hB hδ).inv

private lemma one_le_det_one_add_blockDelta_complex {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    (1 : ℂ) ≤ (1 + blockDeltaMat T δ * P).det := by
  have hD : (blockDeltaMat T δ).PosSemidef := blockDeltaMat_posSemidef hT hδ
  have hS : (CFC.sqrt (blockDeltaMat T δ)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (blockDeltaMat T δ))).isHermitian
  have hsym : (CFC.sqrt (blockDeltaMat T δ) * P * CFC.sqrt (blockDeltaMat T δ)).PosSemidef := by
    simpa [hS.eq] using hP.mul_mul_conjTranspose_same (CFC.sqrt (blockDeltaMat T δ))
  rw [Matrix.det_one_add_mul_comm, show (1 : Matrix _ _ ℂ) + P * blockDeltaMat T δ =
      1 - (-1 : ℂ) • (P * blockDeltaMat T δ) by simp,
    ← hD.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul P (-1 : ℂ)]
  simpa using hsym.one_le_det_one_add

/-- For PSD `T k`, PSD `P`, and `0 ≤ δ k`, `det (I + D * P)` has real part at least `1`. -/
theorem one_le_re_det_one_add_blockDelta_mul {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : 1 ≤ (1 + blockDeltaMat T δ * P).det.re := by
  simpa using (Complex.nonneg_iff.mp
    (sub_nonneg.mpr (one_le_det_one_add_blockDelta_complex hT hP hδ))).1

/-- For PSD `T k`, PSD `P`, and `0 ≤ δ k`, `det (I + D * P)` has zero imaginary part. -/
theorem det_one_add_blockDelta_mul_im_eq_zero {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : (1 + blockDeltaMat T δ * P).det.im = 0 := by
  simpa using (Complex.nonneg_iff.mp
    (sub_nonneg.mpr (one_le_det_one_add_blockDelta_complex hT hP hδ))).2.symm

/-- `I + blockDeltaMat T δ * P` is invertible when `T k` and `P` are PSD and `0 ≤ δ k`. -/
theorem isUnit_one_add_blockDelta_mul {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : IsUnit (1 + blockDeltaMat T δ * P) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| Ne.isUnit fun h0 ↦ by
    linarith [one_le_re_det_one_add_blockDelta_mul hT hP hδ,
      show (1 + blockDeltaMat T δ * P).det.re = 0 by rw [h0]; rfl]

/-! ### 3. Concrete Non-Vacuity Witness (`K = 2, N_r = 2, N_t = ![2, 2], d = ![2, 2]`) -/

private abbrev witnessNt : Fin 2 → ℕ := fun _ ↦ 2

private abbrev witnessD : Fin 2 → ℕ := fun _ ↦ 2

private def witnessB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (1 / 2 : ℂ) • 1
  | ⟨1, _⟩ => (3 / 2 : ℂ) • 1

private def witnessT : ∀ k : Fin 2, Matrix (Fin (witnessNt k)) (Fin (witnessNt k)) ℂ
  | ⟨0, _⟩ => (4 / 7 : ℂ) • 1
  | ⟨1, _⟩ => (4 / 5 : ℂ) • 1

private def witnessV : ∀ k : Fin 2, Matrix (Fin (witnessNt k)) (Fin (witnessD k)) ℂ :=
  fun _ ↦ 1

private def witnessDelta : Fin 2 → ℝ := ![1 / 4, 3 / 4]

private def witnessDeltaTilde : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private def witnessThetaBlk : ∀ k : Fin 2, Matrix (Fin (witnessNt k)) (Fin (witnessNt k)) ℂ
  | ⟨0, _⟩ => (7 / 8 : ℂ) • 1
  | ⟨1, _⟩ => (5 / 8 : ℂ) • 1

private lemma inv_smul_one_complex {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) : (c • (1 : Matrix n n ℂ))⁻¹ = c⁻¹ • (1 : Matrix n n ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

private lemma witness_sum_B :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ k : Fin 2, (witnessDeltaTilde k : ℂ) • witnessB k =
      (2 : ℂ) • 1 := by
  rw [Fin.sum_univ_two]
  ext i j
  by_cases hij : i = j <;> simp [witnessB, witnessDeltaTilde, hij]; norm_num

private lemma witness_inv_block :
    (1 + blockDeltaMat witnessT witnessDelta)⁻¹ = Matrix.blockDiagonal' witnessThetaBlk := by
  rw [blockDeltaMat_def, ← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_add]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal'_mul]
  have h1 (a b : ℂ) : b • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + a • 1) = (b * (1 + a)) • 1 := by
    rw [smul_add, smul_smul, ← add_smul, mul_add, mul_one]
  have hblk : (fun k : Fin 2 ↦
      ((1 : ∀ j : Fin 2, Matrix (Fin (witnessNt j)) (Fin (witnessNt j)) ℂ) +
        fun j ↦ (witnessDelta j : ℂ) • witnessT j) k * witnessThetaBlk k) = 1 := by
    funext k
    fin_cases k <;>
    · simp only [Pi.add_apply, Pi.one_apply, witnessT, witnessDelta, witnessThetaBlk,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rw [h1]; convert one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ); norm_num
  rw [hblk, Matrix.blockDiagonal'_one]

private lemma trace_blockTxCorr_blockDiagonal' (k : Fin 2) :
    (blockTxCorr witnessT k * Matrix.blockDiagonal' witnessThetaBlk).trace =
      (witnessT k * witnessThetaBlk k).trace := by
  rw [blockTxCorr_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc (witnessT k), ← blockDiagFeatCov_eq_selectionMatrix,
    blockDiagFeatCov_def, Matrix.blockDiag'_blockDiagonal']

/-- Explicit non-degenerate `K = 2, N_r = 2, N_t = ![2, 2], d = ![2, 2]` witness inhabiting
`IsFeasiblePrecoder`, `IsMcrFixedPoint`, and `IsResolventFixedPoint`, and showing that the
repaired and literal deterministic-equivalent rates differ. -/
theorem exists_nondegenerate_witness :
    ∃ (N_t d : Fin 2 → ℕ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
      (Pbud : Fin 2 → ℝ)
      (SigmaTot : Matrix (FeatIdx 2 d) (FeatIdx 2 d) ℂ)
      (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
      (δ δtilde : Fin 2 → ℝ),
      N_t = ![2, 2] ∧ d = ![2, 2] ∧
      (∀ k, (B k).PosDef) ∧ (∀ k, (T k).PosDef) ∧ SigmaTot.PosDef ∧ (∀ k, V k ≠ 0) ∧
      IsFeasiblePrecoder N_t Pbud SigmaTot V ∧
      IsMcrFixedPoint B T (precodedCov SigmaTot V) 1 δ δtilde ∧
      IsResolventFixedPoint B (blockTxCorr T) N_t (-1) δ δtilde ∧
      detEquivRateRepaired B T (precodedCov SigmaTot V) 1 δ δtilde ≠
        detEquivRateLiteral B T (precodedCov SigmaTot V) 1 δ δtilde := by
  refine ⟨witnessNt, witnessD, witnessB, witnessT, ![1, 1], 1, witnessV,
    witnessDelta, witnessDeltaTilde, by ext k; fin_cases k <;> rfl,
    by ext k; fin_cases k <;> rfl, ?_, ?_, Matrix.PosDef.one, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;>
      exact Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨by norm_num, by norm_num⟩)
  · intro k; fin_cases k <;>
      exact Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨by norm_num, by norm_num⟩)
  · intro k h; have h00 := congrArg (fun M ↦ M 0 0) h; simp [witnessV] at h00
  · rw [isFeasiblePrecoder_iff]
    intro k
    rw [blockDiagFeatCov_def, Matrix.blockDiag'_one]
    fin_cases k <;> simp [witnessV]
  · have hP : precodedCov
        (1 : Matrix (FeatIdx 2 witnessD) (FeatIdx 2 witnessD) ℂ) witnessV = 1 := by
      rw [precodedCov_def, Matrix.mul_one, blockDiagPrecoder_def,
        Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
      simp [witnessV, ← Matrix.blockDiagonal'_one]; rfl
    have hθr : mcrThetaReceive witnessB witnessDeltaTilde = (1 / 2 : ℂ) • 1 := by
      rw [mcrThetaReceive_def, witness_sum_B, inv_smul_one_complex (by norm_num : (2 : ℂ) ≠ 0)]
      norm_num
    have hθt : mcrThetaTransmit witnessT
        (1 : Matrix (TxIdx 2 witnessNt) (TxIdx 2 witnessNt) ℂ) witnessDelta =
        Matrix.blockDiagonal' witnessThetaBlk := by
      rw [mcrThetaTransmit_def, Matrix.mul_one, witness_inv_block]
    rw [isMcrFixedPoint_iff, hP]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [witnessDelta, witnessDeltaTilde], ?_, ?_⟩
    · intro k
      rw [hθr, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      fin_cases k <;> simp [witnessDelta, witnessB] <;> norm_num
    · intro k
      rw [Matrix.mul_one, hθt, trace_blockTxCorr_blockDiagonal']
      fin_cases k <;> simp [witnessDeltaTilde, witnessT, witnessThetaBlk, Matrix.trace_smul] <;>
        norm_num
  · have hθr : thetaReceive witnessB (-1) witnessDeltaTilde = (1 / 2 : ℂ) • 1 := by
      rw [thetaReceive_def, witness_sum_B, inv_smul_one_complex (by norm_num : (2 : ℂ) ≠ 0)]
      norm_num
    have hθt : thetaTransmit (blockTxCorr witnessT) (-1) witnessDelta =
        Matrix.blockDiagonal' witnessThetaBlk := by
      rw [thetaTransmit_def, ← blockDeltaMat_eq_sum_blockTxCorr, witness_inv_block]; norm_num
    rw [isResolventFixedPoint_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [witnessDelta, witnessDeltaTilde], ?_, ?_⟩
    · funext k
      rw [fpStepReceive_apply, hθr, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      fin_cases k <;> simp [witnessDelta, witnessB] <;> norm_num
    · funext k
      rw [fpStepTransmit_apply, hθt, trace_blockTxCorr_blockDiagonal']
      fin_cases k <;> simp [witnessDeltaTilde, witnessT, witnessThetaBlk, Matrix.trace_smul] <;>
        norm_num
  · simp only [detEquivRateRepaired_apply, detEquivRateLiteral_apply, ne_eq, sub_right_inj]
    simp [Fin.sum_univ_two, witnessDelta, witnessDeltaTilde]; norm_num

end

end Papers.arxiv_2607_17877

end
