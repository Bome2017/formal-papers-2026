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

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Task-Oriented MIMO Precoding System Model and MCR² Utility

Core definitions and system-model matrix-positivity API for multi-device cooperative MIMO edge
inference under statistical CSIT (Section 3 of Hongru Li et al., *Task-Oriented Precoding for
Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`), formalized with standard
Lean axioms.

## Main definitions

1. **Index types and block-diagonal plumbing**:
   `TxIdx`, `FeatIdx`, `aggTxDim`, `selectionMatrix`, `blockTxCorr`, `blockDiagPrecoder`,
   `blockDiagFeatCov`.
2. **System model and MCR² utility** (`03-system-model.tex`):
   `deviceTxSignal`, `deviceAvgPower`, `IsFeasibleBlockPrecoder`, `IsFeasiblePrecoder`,
   `kronChannelBlock`, `effectiveRxCorr`, `aggChannel`, `receivedSignal`, `precodedCov`,
   `mcrRateTerm`, `mcrUtility`, `mcrAlpha`, `mcrBeta`, `mcrSigmaSq`,
   `channelEnsembleMeasure`, `expectedMcrRateTerm`, `expectedMcrUtility`.
3. **System-model matrix positivity and spectral properties**:
   Hermitian, positive semidefinite, positive definite, and determinant bounds for
   `blockTxCorr`, `blockDiagFeatCov`, `deviceAvgPower`, `precodedCov`, `effectiveRxCorr`,
   `kronChannelBlock`, and `mcrRateTerm`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder Matrix MatrixOrder

/-! ### 1. Index Types and Block-Diagonal Plumbing -/

/-- Disjoint union index type for aggregate transmit antennas across `K` devices. -/
abbrev TxIdx (K : ℕ) (N_t : Fin K → ℕ) : Type := Σ k : Fin K, Fin (N_t k)

/-- Disjoint union index type for aggregate encoded feature dimensions across `K` devices. -/
abbrev FeatIdx (K : ℕ) (d : Fin K → ℕ) : Type := Σ k : Fin K, Fin (d k)

/-- Total number of transmit antennas summed across all devices. -/
def aggTxDim {K : ℕ} (N_t : Fin K → ℕ) : ℕ := ∑ k : Fin K, N_t k

/-- Definitional equality for `aggTxDim`. -/
theorem aggTxDim_def {K : ℕ} : (aggTxDim (K := K)) = fun N_t ↦ ∑ k : Fin K, N_t k := by rfl

/-- Evaluation formula for `aggTxDim`. -/
@[simp]
theorem aggTxDim_apply {K : ℕ} (N_t : Fin K → ℕ) : aggTxDim N_t = ∑ k : Fin K, N_t k := by rfl

/-- Cardinality of the aggregate transmit index type equals `aggTxDim`. -/
theorem card_txIdx {K : ℕ} (N_t : Fin K → ℕ) :
    Fintype.card (TxIdx K N_t) = aggTxDim N_t := by simp [aggTxDim, Fintype.card_sigma]

/-- Canonical selection matrix picking out the `k`-th device transmit block. -/
def selectionMatrix {K : ℕ} (N_t : Fin K → ℕ) (k : Fin K) :
    Matrix (Fin (N_t k)) (TxIdx K N_t) ℂ :=
  Matrix.of fun r p ↦ if p = ⟨k, r⟩ then 1 else 0

/-- Definitional equality for `selectionMatrix`. -/
theorem selectionMatrix_def {K : ℕ} (N_t : Fin K → ℕ) (k : Fin K) :
    selectionMatrix N_t k = Matrix.of fun r p ↦ if p = ⟨k, r⟩ then 1 else 0 := by rfl

/-- Entrywise evaluation of `selectionMatrix`. -/
@[simp]
theorem selectionMatrix_apply {K : ℕ} (N_t : Fin K → ℕ) (k : Fin K)
    (r : Fin (N_t k)) (p : TxIdx K N_t) :
    selectionMatrix N_t k r p = if p = ⟨k, r⟩ then 1 else 0 := by rfl

/-- Selection matrices have orthonormal rows within each block. -/
@[simp]
theorem selectionMatrix_mul_conjTranspose_self {K : ℕ} (N_t : Fin K → ℕ) (k : Fin K) :
    selectionMatrix N_t k * (selectionMatrix N_t k)ᴴ = 1 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectionMatrix_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨k, r⟩]
  · by_cases hrs : r = s <;> simp [hrs]
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Selection matrices from distinct devices have orthogonal rows. -/
theorem selectionMatrix_mul_conjTranspose_ne {K : ℕ} (N_t : Fin K → ℕ) {k j : Fin K}
    (hkj : k ≠ j) : selectionMatrix N_t k * (selectionMatrix N_t j)ᴴ = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectionMatrix_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hpk : p = ⟨k, r⟩
  · subst hpk; simp [hkj]
  · simp [hpk]

/-- Orthogonal projections onto device transmit blocks sum to the identity matrix. -/
@[simp]
theorem sum_conjTranspose_mul_selectionMatrix {K : ℕ} (N_t : Fin K → ℕ) :
    ∑ k : Fin K, (selectionMatrix N_t k)ᴴ * selectionMatrix N_t k = 1 := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    selectionMatrix_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin K, ∑ r : Fin (N_t k),
      star (if p = ⟨k, r⟩ then (1 : ℂ) else 0) * (if q = ⟨k, r⟩ then 1 else 0)) =
      ∑ x : TxIdx K N_t,
        star (if p = x then (1 : ℂ) else 0) * (if q = x then 1 else 0) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [hsum, Finset.sum_eq_single p]
  · by_cases hpq : p = q <;> simp [hpq, eq_comm]
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-embedded transmit spatial correlation matrix for device `k`. -/
def blockTxCorr {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (k : Fin K) :
    Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
  (selectionMatrix N_t k)ᴴ * T k * selectionMatrix N_t k

/-- Definitional equality for `blockTxCorr`. -/
theorem blockTxCorr_def {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (k : Fin K) :
    blockTxCorr T k = (selectionMatrix N_t k)ᴴ * T k * selectionMatrix N_t k := by rfl

/-- Entrywise evaluation of `blockTxCorr`. -/
theorem blockTxCorr_apply {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (k : Fin K) (p q : TxIdx K N_t) :
    blockTxCorr T k p q =
      if hp : p.1 = k then
        if hq : q.1 = k then T k (hp ▸ p.2) (hq ▸ q.2) else 0
      else 0 := by
  rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
  simp only [blockTxCorr, Matrix.mul_apply, Matrix.conjTranspose_apply, selectionMatrix_apply]
  by_cases ha : a = k
  · rcases ha with rfl
    by_cases hb : b = a
    · rcases hb with rfl
      simp only [dite_true]
      rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp
        · intro r _ hr; simp [hr.symm]
      · intro s _ hs; simp [hs.symm]
    · simp only [dite_true, hb, dite_false]
      exact Finset.sum_eq_zero fun s _ ↦ mul_eq_zero_of_right _ (by simp [hb])
  · simp only [ha, dite_false]
    exact Finset.sum_eq_zero fun s _ ↦
      mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ ↦ by simp [ha]) _

/-- Diagonal-block evaluation of `blockTxCorr`. -/
@[simp]
theorem blockTxCorr_apply_same {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (k : Fin K) (i j : Fin (N_t k)) :
    blockTxCorr T k ⟨k, i⟩ ⟨k, j⟩ = T k i j := by simp [blockTxCorr_apply]

/-- Off-block evaluation of `blockTxCorr` vanishes when the row block differs from `k`. -/
@[simp]
theorem blockTxCorr_apply_ne_left {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) {k a : Fin K} (h : a ≠ k)
    (i : Fin (N_t a)) (q : TxIdx K N_t) : blockTxCorr T k ⟨a, i⟩ q = 0 := by
  simp [blockTxCorr_apply, h]

/-- Off-block evaluation of `blockTxCorr` vanishes when the column block differs from `k`. -/
@[simp]
theorem blockTxCorr_apply_ne_right {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) {k b : Fin K} (h : b ≠ k)
    (p : TxIdx K N_t) (j : Fin (N_t b)) : blockTxCorr T k p ⟨b, j⟩ = 0 := by
  simp [blockTxCorr_apply, h]

/-- Conjugate transpose of `blockTxCorr`. -/
@[simp]
theorem blockTxCorr_conjTranspose {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (k : Fin K) :
    (blockTxCorr T k)ᴴ = blockTxCorr (fun j ↦ (T j)ᴴ) k := by simp [blockTxCorr, Matrix.mul_assoc]

/-- Summing `blockTxCorr` over all devices yields `Matrix.blockDiagonal'`. -/
theorem sum_blockTxCorr {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) :
    ∑ k : Fin K, blockTxCorr T k = Matrix.blockDiagonal' T := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.sum_apply, Matrix.blockDiagonal'_apply]
  by_cases hab : a = b
  · rcases hab with rfl
    rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [hab, dite_false]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hak : a = k
    · rcases hak with rfl; simp [Ne.symm hab]
    · simp [hak]

/-- Block-diagonal aggregate linear precoder across all devices. -/
def blockDiagPrecoder {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    Matrix (TxIdx K N_t) (FeatIdx K d) ℂ := Matrix.blockDiagonal' V

/-- Definitional equality for `blockDiagPrecoder`. -/
theorem blockDiagPrecoder_def {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    blockDiagPrecoder V = Matrix.blockDiagonal' V := by rfl

/-- Entrywise evaluation of `blockDiagPrecoder`. -/
theorem blockDiagPrecoder_apply {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (p : TxIdx K N_t) (q : FeatIdx K d) :
    blockDiagPrecoder V p q =
      if h : p.1 = q.1 then V p.1 p.2 (cast congr(Fin (d $h.symm)) q.2) else 0 := by
  rw [blockDiagPrecoder_def, Matrix.blockDiagonal'_apply]

/-- Diagonal-block entry evaluation of `blockDiagPrecoder`. -/
@[simp]
theorem blockDiagPrecoder_apply_eq {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (k : Fin K) (i : Fin (N_t k)) (j : Fin (d k)) :
    blockDiagPrecoder V ⟨k, i⟩ ⟨k, j⟩ = V k i j := by
  rw [blockDiagPrecoder_def, Matrix.blockDiagonal'_apply_eq]

/-- Off-diagonal block entries of `blockDiagPrecoder` vanish. -/
@[simp]
theorem blockDiagPrecoder_apply_ne {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {k k' : Fin K} (i : Fin (N_t k)) (j : Fin (d k')) (h : k ≠ k') :
    blockDiagPrecoder V ⟨k, i⟩ ⟨k', j⟩ = 0 := by
  rw [blockDiagPrecoder_def, Matrix.blockDiagonal'_apply_ne V i j h]

/-- Conjugate transpose of `blockDiagPrecoder`. -/
@[simp]
theorem blockDiagPrecoder_conjTranspose {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    (blockDiagPrecoder V)ᴴ = blockDiagPrecoder fun k ↦ (V k)ᴴ := by
  rw [blockDiagPrecoder_def, Matrix.blockDiagonal'_conjTranspose, blockDiagPrecoder_def]

/-- Transpose of `blockDiagPrecoder`. -/
@[simp]
theorem blockDiagPrecoder_transpose {K : ℕ} {N_t d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    (blockDiagPrecoder V)ᵀ = blockDiagPrecoder fun k ↦ (V k)ᵀ := by
  rw [blockDiagPrecoder_def, Matrix.blockDiagonal'_transpose, blockDiagPrecoder_def]

/-- Zero block-diagonal precoder. -/
@[simp]
theorem blockDiagPrecoder_zero {K : ℕ} {N_t d : Fin K → ℕ} :
    blockDiagPrecoder (0 : ∀ k : Fin K, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) = 0 := by
  rw [blockDiagPrecoder_def, Matrix.blockDiagonal'_zero]

/-- Addition of block-diagonal precoders. -/
@[simp]
theorem blockDiagPrecoder_add {K : ℕ} {N_t d : Fin K → ℕ}
    (V W : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    blockDiagPrecoder (V + W) = blockDiagPrecoder V + blockDiagPrecoder W := by
  simp only [blockDiagPrecoder_def, Matrix.blockDiagonal'_add]

/-- Scalar multiplication of block-diagonal precoders. -/
@[simp]
theorem blockDiagPrecoder_smul {K : ℕ} {N_t d : Fin K → ℕ} (c : ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    blockDiagPrecoder (c • V) = c • blockDiagPrecoder V := by
  simp only [blockDiagPrecoder_def, Matrix.blockDiagonal'_smul]

/-- Blockwise multiplication of block-diagonal matrices. -/
@[simp]
theorem blockDiagPrecoder_mul {K : ℕ} {N_t m d : Fin K → ℕ}
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (m k)) ℂ)
    (W : ∀ k, Matrix (Fin (m k)) (Fin (d k)) ℂ) :
    blockDiagPrecoder V * blockDiagPrecoder W = blockDiagPrecoder fun k ↦ V k * W k := by
  simp only [blockDiagPrecoder_def, Matrix.blockDiagonal'_mul]

/-- Diagonal `k`-th feature covariance block extracted from an aggregate feature covariance. -/
def blockDiagFeatCov {K : ℕ} {d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (k : Fin K) :
    Matrix (Fin (d k)) (Fin (d k)) ℂ := Matrix.blockDiag' C k

/-- Definitional equality for `blockDiagFeatCov`. -/
theorem blockDiagFeatCov_def {K : ℕ} {d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (k : Fin K) :
    blockDiagFeatCov C k = Matrix.blockDiag' C k := by rfl

/-- Entrywise evaluation of `blockDiagFeatCov`. -/
@[simp]
theorem blockDiagFeatCov_apply {K : ℕ} {d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (k : Fin K) (i j : Fin (d k)) :
    blockDiagFeatCov C k i j = C ⟨k, i⟩ ⟨k, j⟩ := by rfl

/-- Conjugate transpose commutes with extracting the `k`-th feature covariance block. -/
@[simp]
theorem blockDiagFeatCov_conjTranspose {K : ℕ} {d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (k : Fin K) :
    blockDiagFeatCov Cᴴ k = (blockDiagFeatCov C k)ᴴ := by
  rw [blockDiagFeatCov_def, blockDiagFeatCov_def, Matrix.blockDiag'_conjTranspose]

/-- Characterization of `blockDiagFeatCov` via selection matrices. -/
theorem blockDiagFeatCov_eq_selectionMatrix {K : ℕ} {d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (k : Fin K) :
    blockDiagFeatCov C k = selectionMatrix d k * C * (selectionMatrix d k)ᴴ := by
  ext i j
  rw [blockDiagFeatCov_apply, Matrix.mul_apply,
    Finset.sum_eq_single ⟨k, j⟩ (fun _ _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Matrix.mul_apply, Finset.sum_eq_single ⟨k, i⟩ (fun _ _ hp ↦ by simp [hp])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-! ### 2. System Model and MCR² Utility -/

/-- Precoded transmitted signal vector of a single edge device. -/
def deviceTxSignal {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (z_k : Fin d_k → ℂ) : Fin N_t_k → ℂ := V_k *ᵥ z_k

/-- Definitional equality for `deviceTxSignal`. -/
theorem deviceTxSignal_def {N_t_k d_k : ℕ} :
    (deviceTxSignal (N_t_k := N_t_k) (d_k := d_k)) = fun V_k z_k ↦ V_k *ᵥ z_k := by rfl

/-- Coordinatewise evaluation of `deviceTxSignal`. -/
@[simp]
theorem deviceTxSignal_apply {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (z_k : Fin d_k → ℂ) (i : Fin N_t_k) :
    deviceTxSignal V_k z_k i = (V_k *ᵥ z_k) i := by rfl

/-- Average transmit power consumed by a single device precoder under local covariance. -/
def deviceAvgPower {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) : ℝ :=
  (V_k * Sigma_kk * V_kᴴ).trace.re

/-- Definitional equality for `deviceAvgPower`. -/
theorem deviceAvgPower_def {N_t_k d_k : ℕ} :
    (deviceAvgPower (N_t_k := N_t_k) (d_k := d_k)) =
      fun V_k Sigma_kk ↦ (V_k * Sigma_kk * V_kᴴ).trace.re := by rfl

/-- Evaluation formula for `deviceAvgPower`. -/
@[simp]
theorem deviceAvgPower_apply {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) :
    deviceAvgPower V_k Sigma_kk = (V_k * Sigma_kk * V_kᴴ).trace.re := by rfl

/-- Per-device transmit power feasibility predicate. -/
def IsFeasibleBlockPrecoder (N_t_k : ℕ) (P_k : ℝ) {d_k : ℕ}
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) : Prop :=
  deviceAvgPower V_k Sigma_kk ≤ (N_t_k : ℝ) * P_k

/-- Definitional equality for `IsFeasibleBlockPrecoder`. -/
theorem isFeasibleBlockPrecoder_def (N_t_k : ℕ) (P_k : ℝ) {d_k : ℕ}
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) :
    IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk V_k =
      (deviceAvgPower V_k Sigma_kk ≤ (N_t_k : ℝ) * P_k) := by rfl

/-- Characterization of per-device precoder feasibility. -/
@[simp]
theorem isFeasibleBlockPrecoder_iff (N_t_k : ℕ) (P_k : ℝ) {d_k : ℕ}
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ) :
    IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk V_k ↔
      (V_k * Sigma_kk * V_kᴴ).trace.re ≤ (N_t_k : ℝ) * P_k := by
  dsimp [IsFeasibleBlockPrecoder]; exact Iff.rfl

/-- Joint multi-device precoder feasibility predicate across all `K` devices. -/
def IsFeasiblePrecoder {K : ℕ} (N_t : Fin K → ℕ) (P : Fin K → ℝ) {d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : Prop :=
  ∀ k, IsFeasibleBlockPrecoder (N_t k) (P k) (blockDiagFeatCov SigmaTot k) (V k)

/-- Definitional equality for `IsFeasiblePrecoder`. -/
theorem isFeasiblePrecoder_def {K : ℕ} (N_t : Fin K → ℕ) (P : Fin K → ℝ) {d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    IsFeasiblePrecoder N_t P SigmaTot V =
      (∀ k, IsFeasibleBlockPrecoder (N_t k) (P k) (blockDiagFeatCov SigmaTot k) (V k)) := by rfl

/-- Characterization of joint multi-device precoder feasibility. -/
@[simp]
theorem isFeasiblePrecoder_iff {K : ℕ} (N_t : Fin K → ℕ) (P : Fin K → ℝ) {d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    IsFeasiblePrecoder N_t P SigmaTot V ↔
      ∀ k, ((V k) * blockDiagFeatCov SigmaTot k * (V k)ᴴ).trace.re ≤ (N_t k : ℝ) * P k := by
  dsimp [IsFeasiblePrecoder]; exact Iff.rfl

/-- Kronecker-correlated Rayleigh fading channel block for a single device. -/
def kronChannelBlock {N_r N_t_k : ℕ} (β_k : ℝ)
    (R_k : Matrix (Fin N_r) (Fin N_r) ℂ) (T_k : Matrix (Fin N_t_k) (Fin N_t_k) ℂ)
    (X_k : Matrix (Fin N_r) (Fin N_t_k) ℂ) : Matrix (Fin N_r) (Fin N_t_k) ℂ :=
  (Real.sqrt β_k : ℂ) • (CFC.sqrt R_k * X_k * CFC.sqrt T_k)

/-- Definitional equality for `kronChannelBlock`. -/
theorem kronChannelBlock_def {N_r N_t_k : ℕ} (β_k : ℝ)
    (R_k : Matrix (Fin N_r) (Fin N_r) ℂ) (T_k : Matrix (Fin N_t_k) (Fin N_t_k) ℂ)
    (X_k : Matrix (Fin N_r) (Fin N_t_k) ℂ) :
    kronChannelBlock β_k R_k T_k X_k =
      (Real.sqrt β_k : ℂ) • (CFC.sqrt R_k * X_k * CFC.sqrt T_k) := by rfl

/-- Evaluation formula for `kronChannelBlock`. -/
@[simp]
theorem kronChannelBlock_apply {N_r N_t_k : ℕ} (β_k : ℝ)
    (R_k : Matrix (Fin N_r) (Fin N_r) ℂ) (T_k : Matrix (Fin N_t_k) (Fin N_t_k) ℂ)
    (X_k : Matrix (Fin N_r) (Fin N_t_k) ℂ) (i : Fin N_r) (j : Fin N_t_k) :
    kronChannelBlock β_k R_k T_k X_k i j =
      (Real.sqrt β_k : ℂ) * (CFC.sqrt R_k * X_k * CFC.sqrt T_k) i j := by rfl

/-- Effective receive spatial correlation matrix scaling `R_k` by path-loss factor `β_k`. -/
def effectiveRxCorr {N_r : ℕ} (β_k : ℝ)
    (R_k : Matrix (Fin N_r) (Fin N_r) ℂ) : Matrix (Fin N_r) (Fin N_r) ℂ := (β_k : ℂ) • R_k

/-- Definitional equality for `effectiveRxCorr`. -/
theorem effectiveRxCorr_def {N_r : ℕ} (β_k : ℝ) :
    (effectiveRxCorr (N_r := N_r) β_k) = fun R_k ↦ (β_k : ℂ) • R_k := by rfl

/-- Entrywise evaluation of `effectiveRxCorr`. -/
@[simp]
theorem effectiveRxCorr_apply {N_r : ℕ} (β_k : ℝ)
    (R_k : Matrix (Fin N_r) (Fin N_r) ℂ) (i j : Fin N_r) :
    effectiveRxCorr β_k R_k i j = (β_k : ℂ) * R_k i j := by rfl

/-- Horizontal concatenation of device channel blocks into the aggregate MIMO channel matrix. -/
def aggChannel {K N_r : ℕ} {N_t : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) : Matrix (Fin N_r) (TxIdx K N_t) ℂ :=
  Matrix.of fun i p ↦ H p.1 i p.2

/-- Definitional equality for `aggChannel`. -/
theorem aggChannel_def {K N_r : ℕ} {N_t : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) :
    aggChannel H = Matrix.of fun i p ↦ H p.1 i p.2 := by rfl

/-- Entrywise evaluation of `aggChannel`. -/
@[simp]
theorem aggChannel_apply {K N_r : ℕ} {N_t : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) (i : Fin N_r) (p : TxIdx K N_t) :
    aggChannel H i p = H p.1 i p.2 := by rfl

/-- Selecting device `k` columns from `aggChannel` recovers `H k`. -/
@[simp]
theorem aggChannel_mul_selectionMatrix_conjTranspose {K N_r : ℕ} {N_t : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) (k : Fin K) :
    aggChannel H * (selectionMatrix N_t k)ᴴ = H k := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectionMatrix_apply,
    aggChannel_apply]
  rw [Finset.sum_eq_single ⟨k, j⟩ (fun _ _ hp ↦ by simp [hp])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Decomposing `aggChannel H` via selection matrices. -/
theorem aggChannel_eq_sum {K N_r : ℕ} {N_t : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ) :
    aggChannel H = ∑ k : Fin K, H k * selectionMatrix N_t k := by
  ext i ⟨a, j⟩
  rw [aggChannel_apply, Matrix.sum_apply,
    Finset.sum_eq_single a (fun _ _ hk ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Matrix.mul_apply, Finset.sum_eq_single j (fun _ _ hr ↦ by simp [hr.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Multiplying the aggregate channel by the block-diagonal precoder acts blockwise. -/
theorem aggChannel_mul_blockDiagPrecoder {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (i : Fin N_r) (q : FeatIdx K d) :
    (aggChannel H * blockDiagPrecoder V) i q = (H q.1 * V q.1) i q.2 := by
  rcases q with ⟨k, j⟩
  simp only [Matrix.mul_apply, aggChannel_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single k (fun _ _ ha ↦ Finset.sum_eq_zero fun r _ ↦ by simp [ha])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Received signal vector at the edge server from concatenated channel, precoder, and noise. -/
def receivedSignal {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (z : FeatIdx K d → ℂ) (n : Fin N_r → ℂ) : Fin N_r → ℂ :=
  H *ᵥ (blockDiagPrecoder V *ᵥ z) + n

/-- Definitional equality for `receivedSignal`. -/
theorem receivedSignal_def {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (z : FeatIdx K d → ℂ) (n : Fin N_r → ℂ) :
    receivedSignal H V z n = H *ᵥ (blockDiagPrecoder V *ᵥ z) + n := by rfl

/-- Coordinatewise evaluation of `receivedSignal`. -/
@[simp]
theorem receivedSignal_apply {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (z : FeatIdx K d → ℂ) (n : Fin N_r → ℂ) (i : Fin N_r) :
    receivedSignal H V z n i = (H *ᵥ (blockDiagPrecoder V *ᵥ z)) i + n i := by rfl

/-- Decomposition of `receivedSignal` on an aggregate block channel into per-device signals. -/
theorem receivedSignal_aggChannel {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin N_r) (Fin (N_t k)) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (z : FeatIdx K d → ℂ) (n : Fin N_r → ℂ) :
    receivedSignal (aggChannel H) V z n =
      (∑ k : Fin K, H k *ᵥ deviceTxSignal (V k) fun j ↦ z ⟨k, j⟩) + n := by
  ext i
  rw [receivedSignal_apply, Matrix.mulVec_mulVec, Pi.add_apply, Finset.sum_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, deviceTxSignal_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc ∑ j : Fin (d k), (aggChannel H * blockDiagPrecoder V) i ⟨k, j⟩ * z ⟨k, j⟩
      = ∑ j : Fin (d k), (H k * V k) i j * z ⟨k, j⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [aggChannel_mul_blockDiagPrecoder]
    _ = ∑ r : Fin (N_t k), H k i r * (∑ j : Fin (d k), V k r j * z ⟨k, j⟩) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Precoded feature covariance matrix `V * C * Vᴴ`. -/
def precodedCov {K : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
  blockDiagPrecoder V * C * (blockDiagPrecoder V)ᴴ

/-- Definitional equality for `precodedCov`. -/
theorem precodedCov_def {K : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    precodedCov C V = blockDiagPrecoder V * C * (blockDiagPrecoder V)ᴴ := by rfl

/-- Evaluation formula for `precodedCov`. -/
@[simp]
theorem precodedCov_apply {K : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (p q : TxIdx K N_t) :
    precodedCov C V p q = (blockDiagPrecoder V * C * (blockDiagPrecoder V)ᴴ) p q := by rfl

/-- Coding-rate log-determinant term associated with covariance matrix `C`. -/
def mcrRateTerm {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (σsq : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) : ℝ :=
  Real.log (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re

/-- Definitional equality for `mcrRateTerm`. -/
theorem mcrRateTerm_def {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (σsq : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    mcrRateTerm C V σsq H =
      Real.log (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re := by rfl

/-- Evaluation formula for `mcrRateTerm`. -/
@[simp]
theorem mcrRateTerm_apply {K N_r : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (σsq : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    mcrRateTerm C V σsq H =
      Real.log (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re := by rfl

/-- Instantaneous MCR² class-separability utility function. -/
def mcrUtility {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    (σsq : ℝ) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) : ℝ :=
  mcrRateTerm SigmaTot V σsq H - ∑ j : Fin J, p j * mcrRateTerm (SigmaCls j) V σsq H

/-- Definitional equality for `mcrUtility`. -/
theorem mcrUtility_def {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ)
    (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    mcrUtility SigmaTot SigmaCls p V σsq H =
      mcrRateTerm SigmaTot V σsq H -
        ∑ j : Fin J, p j * mcrRateTerm (SigmaCls j) V σsq H := by rfl

/-- Expanded evaluation formula for `mcrUtility`. -/
@[simp]
theorem mcrUtility_apply {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ)
    (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    mcrUtility SigmaTot SigmaCls p V σsq H =
      Real.log (1 + (σsq : ℂ)⁻¹ • (H * precodedCov SigmaTot V * Hᴴ)).det.re -
        ∑ j : Fin J, p j *
          Real.log (1 + (σsq : ℂ)⁻¹ • (H * precodedCov (SigmaCls j) V * Hᴴ)).det.re := by rfl

/-- Scaling parameter `α = N_r / ε^2` in the MCR² rate distortion formulation. -/
def mcrAlpha (N_r : ℕ) (ε : ℝ) : ℝ := (N_r : ℝ) / ε ^ 2

/-- Definitional equality for `mcrAlpha`. -/
theorem mcrAlpha_def : mcrAlpha = fun (N_r : ℕ) (ε : ℝ) ↦ (N_r : ℝ) / ε ^ 2 := by rfl

/-- Evaluation formula for `mcrAlpha`. -/
@[simp]
theorem mcrAlpha_apply (N_r : ℕ) (ε : ℝ) : mcrAlpha N_r ε = (N_r : ℝ) / ε ^ 2 := by rfl

/-- Positivity of `mcrAlpha` when `0 < N_r` and `ε ≠ 0`. -/
theorem mcrAlpha_pos {N_r : ℕ} {ε : ℝ} (hN : 0 < N_r) (hε : ε ≠ 0) : 0 < mcrAlpha N_r ε :=
  div_pos (Nat.cast_pos.mpr hN) (sq_pos_of_ne_zero hε)

/-- Regularization parameter `β = 1 + α * δ_0^2`. -/
def mcrBeta (α δ₀Sq : ℝ) : ℝ := 1 + α * δ₀Sq

/-- Definitional equality for `mcrBeta`. -/
theorem mcrBeta_def : mcrBeta = fun α δ₀Sq ↦ 1 + α * δ₀Sq := by rfl

/-- Evaluation formula for `mcrBeta`. -/
@[simp]
theorem mcrBeta_apply (α δ₀Sq : ℝ) : mcrBeta α δ₀Sq = 1 + α * δ₀Sq := by rfl

/-- Lower bound `1 ≤ mcrBeta α δ₀Sq` for nonnegative inputs. -/
theorem one_le_mcrBeta {α δ₀Sq : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ₀Sq) : 1 ≤ mcrBeta α δ₀Sq :=
  le_add_of_nonneg_right (mul_nonneg hα hδ)

/-- Effective normalized noise variance `σ^2 = β / α`. -/
def mcrSigmaSq (N_r : ℕ) (ε δ₀Sq : ℝ) : ℝ := mcrBeta (mcrAlpha N_r ε) δ₀Sq / mcrAlpha N_r ε

/-- Definitional equality for `mcrSigmaSq`. -/
theorem mcrSigmaSq_def :
    mcrSigmaSq = fun N_r ε δ₀Sq ↦ mcrBeta (mcrAlpha N_r ε) δ₀Sq / mcrAlpha N_r ε := by rfl

/-- Factored evaluation formula for `mcrSigmaSq` in terms of `mcrBeta` and `mcrAlpha`. -/
theorem mcrSigmaSq_eq_beta_div_alpha (N_r : ℕ) (ε δ₀Sq : ℝ) :
    mcrSigmaSq N_r ε δ₀Sq = mcrBeta (mcrAlpha N_r ε) δ₀Sq / mcrAlpha N_r ε := by rfl

/-- Expanded evaluation formula for `mcrSigmaSq`. -/
@[simp]
theorem mcrSigmaSq_apply (N_r : ℕ) (ε δ₀Sq : ℝ) :
    mcrSigmaSq N_r ε δ₀Sq = (1 + (N_r : ℝ) / ε ^ 2 * δ₀Sq) / ((N_r : ℝ) / ε ^ 2) := by rfl

/-- Positivity of `mcrSigmaSq` under positive dimension, nonzero precision,
and nonnegative noise. -/
theorem mcrSigmaSq_pos {N_r : ℕ} {ε δ₀Sq : ℝ} (hN : 0 < N_r) (hε : ε ≠ 0) (hδ : 0 ≤ δ₀Sq) :
    0 < mcrSigmaSq N_r ε δ₀Sq :=
  div_pos (lt_of_lt_of_le zero_lt_one (one_le_mcrBeta (mcrAlpha_pos hN hε).le hδ))
    (mcrAlpha_pos hN hε)

/-- Joint product probability measure of independent i.i.d. `CN(0, N_{t,k}^{-1})` matrices. -/
def channelEnsembleMeasure (K N_r : ℕ) (N_t : Fin K → ℕ) :
    Measure (∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ) :=
  Measure.pi fun k ↦
    ProbabilityTheory.complexGaussianMatrix N_r (N_t k) 0 ((((N_t k : ℝ)⁻¹ : ℝ) : ℂ) • 1)

/-- Definitional equality for `channelEnsembleMeasure`. -/
theorem channelEnsembleMeasure_def (K N_r : ℕ) (N_t : Fin K → ℕ) :
    channelEnsembleMeasure K N_r N_t =
      Measure.pi fun k ↦ ProbabilityTheory.complexGaussianMatrix N_r (N_t k) 0
        ((((N_t k : ℝ)⁻¹ : ℝ) : ℂ) • 1) := by rfl

/-- `channelEnsembleMeasure` is a probability measure. -/
instance isProbabilityMeasure_channelEnsembleMeasure (K N_r : ℕ) (N_t : Fin K → ℕ) :
    IsProbabilityMeasure (channelEnsembleMeasure K N_r N_t) := by
  rw [channelEnsembleMeasure_def]; infer_instance

section ExpectedMcr
variable {K N_r J : ℕ} {N_t d : Fin K → ℕ} (β : Fin K → ℝ)
  (R : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)

/-- Expected coding-rate term over the random Kronecker channel ensemble. -/
def expectedMcrRateTerm (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ) : ℝ :=
  ∫ X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ,
    mcrRateTerm C V σsq (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k))
    ∂channelEnsembleMeasure K N_r N_t

/-- Definitional equality for `expectedMcrRateTerm`. -/
theorem expectedMcrRateTerm_def (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ) :
    expectedMcrRateTerm β R T C V σsq =
      ∫ X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ,
        mcrRateTerm C V σsq (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k))
        ∂channelEnsembleMeasure K N_r N_t := by rfl

/-- Expected MCR² utility over the random Kronecker channel ensemble. -/
def expectedMcrUtility (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ) : ℝ :=
  ∫ X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ,
    mcrUtility SigmaTot SigmaCls p V σsq
      (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k))
    ∂channelEnsembleMeasure K N_r N_t

/-- Definitional equality for `expectedMcrUtility`. -/
theorem expectedMcrUtility_def (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (σsq : ℝ) :
    expectedMcrUtility β R T SigmaTot SigmaCls p V σsq =
      ∫ X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ,
        mcrUtility SigmaTot SigmaCls p V σsq
          (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k))
        ∂channelEnsembleMeasure K N_r N_t := by rfl

end ExpectedMcr

/-! ### 3. System-Model Matrix Positivity and Spectral Properties -/

private lemma isHermitian_real_smul {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma posSemidef_real_smul {n : Type*} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ((r : ℂ) • A).PosSemidef := by
  have h : ((r : ℂ) • A) = r • A := by ext i j; simp [Complex.real_smul]
  rw [h]; exact hA.smul hr

private lemma one_le_re_of_one_le_complex {z : ℂ} (hz : (1 : ℂ) ≤ z) : 1 ≤ z.re := by
  have h0 : (0 : ℂ) ≤ z - 1 := sub_nonneg.mpr hz
  have hre : 0 ≤ (z - 1).re := (Complex.nonneg_iff.mp h0).1
  simpa using hre

private lemma im_eq_zero_of_one_le_complex {z : ℂ} (hz : (1 : ℂ) ≤ z) : z.im = 0 := by
  have h0 : (0 : ℂ) ≤ z - 1 := sub_nonneg.mpr hz
  have him : (z - 1).im = 0 := (Complex.nonneg_iff.mp h0).2.symm
  simpa using him

/-- `blockTxCorr T k` is Hermitian when `T k` is Hermitian. -/
theorem blockTxCorr_isHermitian {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} {k : Fin K}
    (hT : (T k).IsHermitian) : (blockTxCorr T k).IsHermitian := by
  rw [blockTxCorr_def]; exact Matrix.isHermitian_conjTranspose_mul_mul _ hT

/-- `blockTxCorr T k` is positive semidefinite when `T k` is positive semidefinite. -/
theorem blockTxCorr_posSemidef {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} {k : Fin K}
    (hT : (T k).PosSemidef) : (blockTxCorr T k).PosSemidef := by
  rw [blockTxCorr_def]; exact hT.conjTranspose_mul_mul_same (selectionMatrix N_t k)

/-- `blockDiagFeatCov C k` is Hermitian when `C` is Hermitian. -/
theorem blockDiagFeatCov_isHermitian {K : ℕ} {d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.IsHermitian) (k : Fin K) :
    (blockDiagFeatCov C k).IsHermitian :=
  hC.submatrix (fun i : Fin (d k) ↦ (⟨k, i⟩ : FeatIdx K d))

/-- `blockDiagFeatCov C k` is positive semidefinite when `C` is positive semidefinite. -/
theorem blockDiagFeatCov_posSemidef {K : ℕ} {d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef) (k : Fin K) :
    (blockDiagFeatCov C k).PosSemidef :=
  hC.submatrix (fun i : Fin (d k) ↦ (⟨k, i⟩ : FeatIdx K d))

/-- The trace of `V_k * Sigma_kk * V_kᴴ` has zero imaginary part when `Sigma_kk` is Hermitian. -/
theorem deviceAvgPower_trace_im_eq_zero {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.IsHermitian) :
    (V_k * Sigma_kk * V_kᴴ).trace.im = 0 := by
  have hH : (V_k * Sigma_kk * V_kᴴ).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose V_k hS
  have htr : star (V_k * Sigma_kk * V_kᴴ).trace = (V_k * Sigma_kk * V_kᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp htr

/-- The trace of `V_k * Sigma_kk * V_kᴴ` equals its real part when `Sigma_kk` is Hermitian. -/
theorem deviceAvgPower_cast_eq_trace {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.IsHermitian) :
    ((deviceAvgPower V_k Sigma_kk : ℝ) : ℂ) = (V_k * Sigma_kk * V_kᴴ).trace := by
  apply Complex.ext
  · simp [deviceAvgPower_apply]
  · simpa [deviceAvgPower_apply] using (deviceAvgPower_trace_im_eq_zero V_k hS).symm

/-- `deviceAvgPower V_k Sigma_kk` is nonnegative when `Sigma_kk` is positive semidefinite. -/
theorem deviceAvgPower_nonneg {N_t_k d_k : ℕ}
    (V_k : Matrix (Fin N_t_k) (Fin d_k) ℂ)
    {Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ} (hS : Sigma_kk.PosSemidef) :
    0 ≤ deviceAvgPower V_k Sigma_kk := by
  have hpsd : (V_k * Sigma_kk * V_kᴴ).PosSemidef := hS.mul_mul_conjTranspose_same V_k
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

/-- The zero precoder satisfies the block power constraint for any nonnegative budget. -/
theorem isFeasibleBlockPrecoder_zero (N_t_k : ℕ) {P_k : ℝ} (hP : 0 ≤ P_k) {d_k : ℕ}
    (Sigma_kk : Matrix (Fin d_k) (Fin d_k) ℂ) : IsFeasibleBlockPrecoder N_t_k P_k Sigma_kk 0 := by
  simp only [isFeasibleBlockPrecoder_iff, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  exact mul_nonneg (Nat.cast_nonneg N_t_k) hP

/-- The zero aggregate precoder is feasible whenever all device budgets are nonnegative. -/
theorem isFeasiblePrecoder_zero {K : ℕ} (N_t : Fin K → ℕ) {P : Fin K → ℝ}
    (hP : ∀ k, 0 ≤ P k) {d : Fin K → ℕ}
    (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) : IsFeasiblePrecoder N_t P SigmaTot 0 := by
  intro k; simpa using isFeasibleBlockPrecoder_zero (N_t k) (hP k) (blockDiagFeatCov SigmaTot k)

/-- `precodedCov C V` is Hermitian when `C` is Hermitian. -/
theorem precodedCov_isHermitian {K : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.IsHermitian)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : (precodedCov C V).IsHermitian := by
  rw [precodedCov_def]; exact Matrix.isHermitian_mul_mul_conjTranspose (blockDiagPrecoder V) hC

/-- `precodedCov C V` is positive semidefinite when `C` is positive semidefinite. -/
theorem precodedCov_posSemidef {K : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : (precodedCov C V).PosSemidef := by
  rw [precodedCov_def]; exact hC.mul_mul_conjTranspose_same (blockDiagPrecoder V)

private lemma cfcSqrt_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (_hA : A.PosSemidef) : (CFC.sqrt A).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)

private lemma cfcSqrt_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : (CFC.sqrt A).IsHermitian :=
  (cfcSqrt_posSemidef hA).isHermitian

private lemma cfcSqrt_mul_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A := by
  rw [← sq, CFC.sq_sqrt A hA.nonneg]

/-- `effectiveRxCorr β_k R_k` is Hermitian when `R_k` is Hermitian. -/
theorem effectiveRxCorr_isHermitian {N_r : ℕ} (β_k : ℝ)
    {R_k : Matrix (Fin N_r) (Fin N_r) ℂ} (hR : R_k.IsHermitian) :
    (effectiveRxCorr β_k R_k).IsHermitian := by
  rw [effectiveRxCorr_def]; exact isHermitian_real_smul β_k hR

/-- `effectiveRxCorr β_k R_k` is positive semidefinite for `0 ≤ β_k` and `R_k.PosSemidef`. -/
theorem effectiveRxCorr_posSemidef {N_r : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    {R_k : Matrix (Fin N_r) (Fin N_r) ℂ} (hR : R_k.PosSemidef) :
    (effectiveRxCorr β_k R_k).PosSemidef := by
  rw [effectiveRxCorr_def]; exact posSemidef_real_smul hβ hR

/-- Factorization of the effective receive correlation matrix `β_k • R_k`. -/
theorem effectiveRxFactor_mul_conjTranspose {N_r : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    {R_k : Matrix (Fin N_r) (Fin N_r) ℂ} (hR : R_k.PosSemidef) :
    ((Real.sqrt β_k : ℂ) • CFC.sqrt R_k) * ((Real.sqrt β_k : ℂ) • CFC.sqrt R_k)ᴴ =
      effectiveRxCorr β_k R_k := by
  have hH : (CFC.sqrt R_k).IsHermitian := cfcSqrt_isHermitian hR
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ,
    cfcSqrt_mul_cfcSqrt hR, effectiveRxCorr_def]

/-- `H_k * H_kᴴ` is always positive semidefinite for Kronecker channel blocks. -/
theorem kronChannelBlock_mul_conjTranspose_posSemidef {N_r N_t_k : ℕ} (β_k : ℝ)
    (R_k : Matrix (Fin N_r) (Fin N_r) ℂ) (T_k : Matrix (Fin N_t_k) (Fin N_t_k) ℂ)
    (X_k : Matrix (Fin N_r) (Fin N_t_k) ℂ) :
    (kronChannelBlock β_k R_k T_k X_k * (kronChannelBlock β_k R_k T_k X_k)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

private lemma mcrGram_posSemidef {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    ((σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).PosSemidef := by
  have hG : (H * precodedCov C V * Hᴴ).PosSemidef :=
    (precodedCov_posSemidef hC V).mul_mul_conjTranspose_same H
  have hinv : (σsq : ℂ)⁻¹ = ((σsq⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv]
  exact posSemidef_real_smul (inv_nonneg.mpr hσ.le) hG

/-- The Gram matrix inside `mcrRateTerm` yields a positive definite matrix
`I + σ⁻² H P_C Hᴴ`. -/
theorem posDef_one_add_mcrGram {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).PosDef :=
  Matrix.PosDef.one.add_posSemidef (mcrGram_posSemidef hC V hσ H)

/-- Determinant inside `mcrRateTerm` has real part at least `1`. -/
theorem one_le_re_det_one_add_mcrGram {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    1 ≤ (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re :=
  one_le_re_of_one_le_complex (mcrGram_posSemidef hC V hσ H).one_le_det_one_add

/-- Determinant inside `mcrRateTerm` is strictly positive real. -/
theorem det_one_add_mcrGram_pos {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    0 < (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.re :=
  lt_of_lt_of_le zero_lt_one (one_le_re_det_one_add_mcrGram hC V hσ H)

/-- Determinant inside `mcrRateTerm` has zero imaginary part. -/
theorem det_one_add_mcrGram_im_eq_zero {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    (1 + (σsq : ℂ)⁻¹ • (H * precodedCov C V * Hᴴ)).det.im = 0 :=
  im_eq_zero_of_one_le_complex (mcrGram_posSemidef hC V hσ H).one_le_det_one_add

/-- The MCR² coding-rate term is nonnegative for PSD covariance `C` and `0 < σsq`. -/
theorem mcrRateTerm_nonneg {K N_r : ℕ} {N_t d : Fin K → ℕ}
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (H : Matrix (Fin N_r) (TxIdx K N_t) ℂ) :
    0 ≤ mcrRateTerm C V σsq H := by
  rw [mcrRateTerm_apply]; exact Real.log_nonneg (one_le_re_det_one_add_mcrGram hC V hσ H)

end

end Papers.arxiv_2607_17877

end
