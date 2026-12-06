module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import PaperLib.Probability.MarkovChain.TimeReversal
public import TauCeti.Probability.Kernel.Matrix.Invariance

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Markov Chains, Stationary Distributions, and Matrix Time Reversal

Formalization of Section 2.1 of Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak,
*Linking PageRank, Time Reversal, and Policy Evaluation* (`arXiv:2605.00532v2`,
`conference_final.tex`).

## Main declarations

- **Section 2.1 — Stationary distributions & kernel bridges**:
  - `Papers.«arxiv-2605.00532».rowStochasticNNReal`,
    `Papers.«arxiv-2605.00532».rowStochasticNNReal_def`,
    `Papers.«arxiv-2605.00532».rowStochasticNNReal_apply`,
    `Papers.«arxiv-2605.00532».coe_rowStochasticNNReal_apply`: `ℝ≥0`-valued row-stochastic matrix
    bridge.
  - `Papers.«arxiv-2605.00532».stationaryDist`, `Papers.«arxiv-2605.00532».stationaryDist_def`,
    `Papers.«arxiv-2605.00532».stationaryDist_pos`,
    `Papers.«arxiv-2605.00532».sum_stationaryDist_eq_one`,
    `Papers.«arxiv-2605.00532».isProbVec_stationaryDist`,
    `Papers.«arxiv-2605.00532».vecMul_stationaryDist`,
    `Papers.«arxiv-2605.00532».eq_stationaryDist_of_vecMul`,
    `Papers.«arxiv-2605.00532».eq_stationaryDist_of_vecMul_of_sum_eq_one`,
    `Papers.«arxiv-2605.00532».eq_stationaryDist_of_vecMul_of_nonneg`: unique strictly positive
    stationary distribution of an irreducible finite row-stochastic matrix.
  - `Papers.«arxiv-2605.00532».stationaryPMF`, `Papers.«arxiv-2605.00532».stationaryPMF_def`,
    `Papers.«arxiv-2605.00532».stationaryPMF_apply`,
    `Papers.«arxiv-2605.00532».invariant_toKernel_stationaryPMF`: PMF and `TauCeti` Markov-kernel
    invariance bridge.
- **Section 2.1 — Matrix time reversal (Equation (1), Equation (9))**:
  - `Papers.«arxiv-2605.00532».timeRevMatrix`, `Papers.«arxiv-2605.00532».timeRevMatrix_def`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_apply`: time-reversed transition matrix `D⁻¹ Pᵀ D`.
  - `Papers.«arxiv-2605.00532».timeRevMatrix_mem_rowStochastic`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_isIrreducible`,
    `Papers.«arxiv-2605.00532».vecMul_timeRevMatrix`,
    `Papers.«arxiv-2605.00532».stationaryDist_timeRevMatrix`: preservation of row-stochasticity,
    irreducibility, and stationary distribution.
  - `Papers.«arxiv-2605.00532».charpoly_timeRevMatrix`,
    `Papers.«arxiv-2605.00532».spectrum_timeRevMatrix`,
    `Papers.«arxiv-2605.00532».spectrum_map_ofReal_timeRevMatrix`,
    `Papers.«arxiv-2605.00532».perronRoot_timeRevMatrix`: invariance of characteristic polynomial,
    real and complex spectrum, and Perron root.
  - `Papers.«arxiv-2605.00532».pow_timeRevMatrix`,
    `Papers.«arxiv-2605.00532».pow_timeRevMatrix_apply`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_timeRevMatrix`: matrix-power telescoping formula and
    involution.
  - `Papers.«arxiv-2605.00532».toKernel_timeRevMatrix_eq_timeReversed_of_pos`,
    `Papers.«arxiv-2605.00532».toKernel_timeRevMatrix_eq_timeReversed`,
    `Papers.«arxiv-2605.00532».invariant_toKernel_timeRevMatrix`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_eq_self_iff_detailedBalance`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_eq_self_iff_isSymm_diagonal_mul`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_eq_self_iff_isReversible_toKernel`: agreement with
    countable kernel time reversal and detailed-balance characterizations of reversibility.
- **Concrete `Fin 3` witness**:
  - `Papers.«arxiv-2605.00532».cycleThreeBiasMatrix`,
    `Papers.«arxiv-2605.00532».stationaryDist_cycleThreeBiasMatrix`,
    `Papers.«arxiv-2605.00532».timeRevMatrix_cycleThreeBiasMatrix`,
    `Papers.«arxiv-2605.00532».cycleThreeBiasMatrix_not_reversible`,
    `Papers.«arxiv-2605.00532».charpoly_cycleThreeBiasMatrix`: non-reversible 3-state cyclic chain.

## Source correspondence

- `conference_final.tex`, Section 2.1 (Equation (1), Equation (9)): stationary distribution,
  `timeRevMatrix`, and its stochastic, irreducibility, spectral, power-telescoping, involution,
  kernel, and detailed-balance properties.
-/

public section

namespace Papers.arxiv_2605_00532

open Filter Matrix Polynomial MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Stationary distributions of irreducible row-stochastic matrices -/

section StationaryDistribution

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Nonnegative-real coercion of a real row-stochastic matrix `P ∈ Matrix.rowStochastic ℝ S` into
`Matrix.rowStochastic ℝ≥0 S` for kernel bridges. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rowStochasticNNReal {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun x y ↦ Real.toNNReal (P x y), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ NNReal.zero_le_coe, fun x ↦ NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum, NNReal.coe_one, ← Matrix.sum_row_of_mem_rowStochastic hP x]
    exact Finset.sum_congr rfl fun y _ ↦
      Real.coe_toNNReal _ (Matrix.nonneg_of_mem_rowStochastic hP)⟩

/-- Definitional formula for `rowStochasticNNReal`. -/
theorem rowStochasticNNReal_def {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    (rowStochasticNNReal hP).val = Matrix.of fun x y ↦ Real.toNNReal (P x y) := rfl

/-- Entrywise evaluation of `rowStochasticNNReal`. -/
@[simp, grind =]
theorem rowStochasticNNReal_apply {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (x y : S) :
    (rowStochasticNNReal hP).val x y = Real.toNNReal (P x y) := rfl

/-- Coercing an entry of `rowStochasticNNReal` back to `ℝ` recovers `P x y`. -/
theorem coe_rowStochasticNNReal_apply {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (x y : S) :
    ((rowStochasticNNReal hP).val x y : ℝ) = P x y :=
  Real.coe_toNNReal _ (Matrix.nonneg_of_mem_rowStochastic hP)

/-- Unique stationary distribution of a finite irreducible row-stochastic matrix `P` on a nonempty
state space (and `0` outside that domain). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stationaryDist (P : Matrix S S ℝ) : S → ℝ := by
  classical
  exact if h : Nonempty S ∧ P ∈ Matrix.rowStochastic ℝ S ∧ P.IsIrreducible then
    (@Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
      S _ _ h.1 P h.2.1 h.2.2).exists.choose
  else 0

/-- Definitional formula for `stationaryDist`. -/
theorem stationaryDist_def (P : Matrix S S ℝ) :
    stationaryDist P = by
      classical
      exact if h : Nonempty S ∧ P ∈ Matrix.rowStochastic ℝ S ∧ P.IsIrreducible then
        (@Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
          S _ _ h.1 P h.2.1 h.2.2).exists.choose
      else 0 := rfl

private lemma stationaryDist_spec [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) :
    (∀ s, 0 < stationaryDist P s) ∧ (∑ s, stationaryDist P s = 1) ∧
      stationaryDist P ᵥ* P = stationaryDist P := by
  classical
  have h : Nonempty S ∧ P ∈ Matrix.rowStochastic ℝ S ∧ P.IsIrreducible := ⟨‹_›, hP, hirr⟩
  rw [stationaryDist_def]
  split_ifs
  exact (@Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    S _ _ h.1 P h.2.1 h.2.2).exists.choose_spec

/-- Every entry of the stationary distribution of an irreducible row-stochastic matrix is strictly
positive. -/
theorem stationaryDist_pos [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) (s : S) :
    0 < stationaryDist P s :=
  (stationaryDist_spec hP hirr).1 s

/-- The entries of `stationaryDist P` sum to `1`. -/
theorem sum_stationaryDist_eq_one [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) :
    ∑ s, stationaryDist P s = 1 :=
  (stationaryDist_spec hP hirr).2.1

/-- `stationaryDist P` is a probability vector. -/
theorem isProbVec_stationaryDist [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) :
    Matrix.IsProbVec (stationaryDist P) :=
  Matrix.isProbVec_iff.mpr ⟨fun s ↦ (stationaryDist_pos hP hirr s).le,
    sum_stationaryDist_eq_one hP hirr⟩

/-- `stationaryDist P` satisfies the left stationary equation `μ ᵥ* P = μ`. -/
theorem vecMul_stationaryDist [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) :
    stationaryDist P ᵥ* P = stationaryDist P :=
  (stationaryDist_spec hP hirr).2.2

/-- Uniqueness of the strictly positive stationary distribution of an irreducible row-stochastic
matrix. -/
theorem eq_stationaryDist_of_vecMul [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {ν : S → ℝ} (hν_pos : ∀ s, 0 < ν s) (hν_sum : ∑ s, ν s = 1) (hνP : ν ᵥ* P = ν) :
    ν = stationaryDist P :=
  (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hP hirr).unique
    ⟨hν_pos, hν_sum, hνP⟩ (stationaryDist_spec hP hirr)

/-- Uniqueness of the normalized stationary vector of an irreducible row-stochastic matrix
(with no sign hypothesis), proved via `Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq`. -/
theorem eq_stationaryDist_of_vecMul_of_sum_eq_one [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {ν : S → ℝ} (hν_sum : ∑ s, ν s = 1) (hνP : ν ᵥ* P = ν) :
    ν = stationaryDist P := by
  have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν_sum
  have hnorm := (Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq hirr
    (stationaryDist_pos hP hirr) (sum_stationaryDist_eq_one hP hirr)
    (vecMul_stationaryDist hP hirr) hν0 hνP).2
  simpa [hν_sum] using hnorm

/-- Uniqueness of the nonnegative normalized stationary distribution of an irreducible
row-stochastic matrix. -/
theorem eq_stationaryDist_of_vecMul_of_nonneg [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {ν : S → ℝ} (hν_nn : ∀ s, 0 ≤ ν s) (hν_sum : ∑ s, ν s = 1) (hνP : ν ᵥ* P = ν) :
    ν = stationaryDist P := by
  have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν_sum
  have hpos : ∀ s, 0 < ν s :=
    hirr.transpose.pos_of_mulVec_eq_smul hν_nn hν0 (by rwa [Matrix.mulVec_transpose, one_smul])
  exact eq_stationaryDist_of_vecMul hP hirr hpos hν_sum hνP

/-- The stationary distribution of an irreducible row-stochastic matrix bundled as a `PMF S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stationaryPMF [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) : PMF S :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (stationaryDist P s)) (by
    have hnn : ∀ s, 0 ≤ stationaryDist P s := fun s ↦ (stationaryDist_pos hP hirr s).le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hnn s), sum_stationaryDist_eq_one hP hirr,
      ENNReal.ofReal_one])

/-- Definitional formula for `stationaryPMF`. -/
theorem stationaryPMF_def [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) :
    stationaryPMF hP hirr =
      PMF.ofFintype (fun s ↦ ENNReal.ofReal (stationaryDist P s)) (by
        have hnn : ∀ s, 0 ≤ stationaryDist P s := fun s ↦ (stationaryDist_pos hP hirr s).le
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hnn s), sum_stationaryDist_eq_one hP hirr,
          ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `stationaryPMF`. -/
@[simp, grind =]
theorem stationaryPMF_apply [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) (s : S) :
    stationaryPMF hP hirr s = ENNReal.ofReal (stationaryDist P s) := rfl

/-- The measure associated with `stationaryPMF` is invariant for the Markov kernel
`Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)`. -/
theorem invariant_toKernel_stationaryPMF [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) :
    (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)).Invariant
      (stationaryPMF hP hirr).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext y
  have hcoe : ∀ x : S, (((stationaryPMF hP hirr x).toNNReal : ℝ)) = stationaryDist P x := by
    intro x
    rw [stationaryPMF_apply, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (stationaryDist_pos hP hirr x).le]
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, hcoe,
    coe_rowStochasticNNReal_apply]
  exact congrFun (vecMul_stationaryDist hP hirr) y

end StationaryDistribution

/-! ### 2. Matrix time reversal (Equation (1)) -/

section TimeReversal

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Time-reversal matrix `P^* = D⁻¹ Pᵀ D` with `D = Matrix.diagonal μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def timeRevMatrix (P : Matrix S S ℝ) (μ : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal (fun s ↦ (μ s)⁻¹) * Pᵀ * Matrix.diagonal μ

/-- Definitional formula for `timeRevMatrix`. -/
theorem timeRevMatrix_def (P : Matrix S S ℝ) (μ : S → ℝ) :
    timeRevMatrix P μ = Matrix.diagonal (fun s ↦ (μ s)⁻¹) * Pᵀ * Matrix.diagonal μ := rfl

/-- Entrywise evaluation of `timeRevMatrix`: `(D⁻¹ Pᵀ D) x s = (μ s / μ x) P s x`. -/
@[simp, grind =]
theorem timeRevMatrix_apply (P : Matrix S S ℝ) (μ : S → ℝ) (x s : S) :
    timeRevMatrix P μ x s = (μ s / μ x) * P s x := by
  simp only [timeRevMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

/-- When `P` is row-stochastic and `μ` is strictly positive and `P`-stationary (`μ ᵥ* P = μ`), the
time-reversal matrix `timeRevMatrix P μ` is row-stochastic. -/
theorem timeRevMatrix_mem_rowStochastic {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {μ : S → ℝ} (hμ_pos : ∀ s, 0 < μ s) (hμP : μ ᵥ* P = μ) :
    timeRevMatrix P μ ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x s ↦ ?_, fun x ↦ ?_⟩
  · rw [timeRevMatrix_apply]
    exact mul_nonneg (div_nonneg (hμ_pos s).le (hμ_pos x).le)
      (Matrix.nonneg_of_mem_rowStochastic hP)
  · calc ∑ s : S, timeRevMatrix P μ x s
        = ∑ s : S, (μ x)⁻¹ * (μ s * P s x) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [timeRevMatrix_apply]; ring
      _ = (μ x)⁻¹ * ∑ s : S, μ s * P s x := (Finset.mul_sum _ _ _).symm
      _ = (μ x)⁻¹ * (μ ᵥ* P) x := rfl
      _ = (μ x)⁻¹ * μ x := by rw [hμP]
      _ = 1 := inv_mul_cancel₀ (hμ_pos x).ne'

/-- Matrix powers of the time reversal equal the time reversal of the forward matrix powers
whenever `μ` is nowhere zero. -/
theorem pow_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) (t : ℕ) :
    (timeRevMatrix P μ) ^ t = timeRevMatrix (P ^ t) μ := by
  have hDD : Matrix.diagonal μ * Matrix.diagonal (fun s ↦ (μ s)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, mul_inv_cancel₀ (hμ _)]
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, timeRevMatrix_def, Matrix.transpose_one, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, inv_mul_cancel₀ (hμ _)]
  | succ t ih =>
    rw [pow_succ, pow_succ', ih]
    simp only [timeRevMatrix_def, Matrix.transpose_mul]
    calc (Matrix.diagonal (fun s ↦ (μ s)⁻¹) * (P ^ t)ᵀ * Matrix.diagonal μ) *
          (Matrix.diagonal (fun s ↦ (μ s)⁻¹) * Pᵀ * Matrix.diagonal μ)
        = Matrix.diagonal (fun s ↦ (μ s)⁻¹) *
            ((P ^ t)ᵀ * (Matrix.diagonal μ * Matrix.diagonal (fun s ↦ (μ s)⁻¹)) * Pᵀ) *
            Matrix.diagonal μ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun s ↦ (μ s)⁻¹) * ((P ^ t)ᵀ * Pᵀ) * Matrix.diagonal μ := by
          rw [hDD, Matrix.mul_one]

/-- Telescoping multi-step formula (Equation (9)):
`((timeRevMatrix P μ) ^ t) x s = (μ s / μ x) * (P ^ t) s x` whenever `∀ s, μ s ≠ 0`. -/
theorem pow_timeRevMatrix_apply (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0)
    (t : ℕ) (x s : S) :
    ((timeRevMatrix P μ) ^ t) x s = (μ s / μ x) * (P ^ t) s x := by
  rw [pow_timeRevMatrix P hμ t, timeRevMatrix_apply]

/-- Time reversal with respect to a strictly positive vector preserves irreducibility. -/
theorem timeRevMatrix_isIrreducible {P : Matrix S S ℝ} (hirr : P.IsIrreducible)
    {μ : S → ℝ} (hμ_pos : ∀ s, 0 < μ s) :
    (timeRevMatrix P μ).IsIrreducible := by
  have hnn : ∀ x s, 0 ≤ timeRevMatrix P μ x s := fun x s ↦ by
    rw [timeRevMatrix_apply]
    exact mul_nonneg (div_nonneg (hμ_pos s).le (hμ_pos x).le) (hirr.nonneg s x)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro x s
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr s x
  refine ⟨k, hk_pos, ?_⟩
  rw [pow_timeRevMatrix_apply P (fun a ↦ (hμ_pos a).ne') k x s]
  exact mul_pos (div_pos (hμ_pos s) (hμ_pos x)) hk

/-- Any nowhere-zero vector `μ` is a left `1`-eigenvector of `timeRevMatrix P μ` whenever `P` is
row-stochastic. -/
theorem vecMul_timeRevMatrix {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) :
    μ ᵥ* timeRevMatrix P μ = μ := by
  ext s
  calc (μ ᵥ* timeRevMatrix P μ) s
      = ∑ x : S, μ x * ((μ s / μ x) * P s x) := by
        simp only [Matrix.vecMul, dotProduct, timeRevMatrix_apply]
    _ = ∑ x : S, μ s * P s x :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [← mul_assoc, mul_div_cancel₀ _ (hμ x)]
    _ = μ s * ∑ x : S, P s x := (Finset.mul_sum _ _ _).symm
    _ = μ s := by rw [Matrix.sum_row_of_mem_rowStochastic hP s, mul_one]

/-- The time-reversed matrix `timeRevMatrix P (stationaryDist P)` has the same unique stationary
distribution as `P`. -/
theorem stationaryDist_timeRevMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) :
    stationaryDist (timeRevMatrix P (stationaryDist P)) = stationaryDist P := by
  have hpos := stationaryDist_pos hP hirr
  have hsto := timeRevMatrix_mem_rowStochastic hP hpos (vecMul_stationaryDist hP hirr)
  have hirr' := timeRevMatrix_isIrreducible hirr hpos
  exact (eq_stationaryDist_of_vecMul hsto hirr' hpos (sum_stationaryDist_eq_one hP hirr)
    (vecMul_timeRevMatrix hP fun s ↦ (hpos s).ne')).symm

/-- Time reversal preserves the characteristic polynomial whenever `∀ s, μ s ≠ 0`. -/
theorem charpoly_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) :
    (timeRevMatrix P μ).charpoly = P.charpoly := by
  let u : (Matrix S S ℝ)ˣ :=
    ⟨Matrix.diagonal μ, Matrix.diagonal (fun s ↦ (μ s)⁻¹),
      by rw [Matrix.diagonal_mul_diagonal]
         ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, mul_inv_cancel₀ (hμ _)],
      by rw [Matrix.diagonal_mul_diagonal]
         ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, inv_mul_cancel₀ (hμ _)]⟩
  have hinv : u.val⁻¹ = Matrix.diagonal (fun s ↦ (μ s)⁻¹) :=
    Matrix.inv_eq_right_inv u.mul_inv
  have heq : timeRevMatrix P μ = u.val⁻¹ * Pᵀ * u.val := by
    rw [timeRevMatrix_def, hinv]
  rw [heq, Matrix.charpoly_units_conj' u Pᵀ, Matrix.charpoly_transpose]

/-- Time reversal preserves the real spectrum whenever `∀ s, μ s ≠ 0`. -/
theorem spectrum_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) :
    spectrum ℝ (timeRevMatrix P μ) = spectrum ℝ P := by
  ext r
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_timeRevMatrix P hμ]

/-- Time reversal preserves the complex spectrum whenever `∀ s, μ s ≠ 0`. -/
theorem spectrum_map_ofReal_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) :
    spectrum ℂ ((timeRevMatrix P μ).map Complex.ofReal) =
      spectrum ℂ (P.map Complex.ofReal) := by
  ext z
  have h1 : (timeRevMatrix P μ).map Complex.ofReal =
      (timeRevMatrix P μ).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have h2 : P.map Complex.ofReal = P.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  rw [h1, h2, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_map, Matrix.charpoly_map, charpoly_timeRevMatrix P hμ]

/-- Time reversal preserves the Perron root whenever `∀ s, μ s ≠ 0`. -/
theorem perronRoot_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) :
    Matrix.perronRoot (timeRevMatrix P μ) = Matrix.perronRoot P := by
  simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital,
    spectrum_map_ofReal_timeRevMatrix P hμ]

/-- Time reversal is an involution whenever `μ` is nowhere zero. -/
theorem timeRevMatrix_timeRevMatrix (P : Matrix S S ℝ) {μ : S → ℝ} (hμ : ∀ s, μ s ≠ 0) :
    timeRevMatrix (timeRevMatrix P μ) μ = P := by
  ext x y
  simp only [timeRevMatrix_apply]
  field_simp [hμ x, hμ y]

/-- For any strictly positive stationary probability vector `μ`, the Markov kernel of
`timeRevMatrix P μ` equals `Kernel.timeReversed` of the Markov kernel of `P` with respect to the
corresponding PMF measure. -/
theorem toKernel_timeRevMatrix_eq_timeReversed_of_pos [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {μ : S → ℝ} (hμ_pos : ∀ s, 0 < μ s) (hμ_sum : ∑ s, μ s = 1) (hμP : μ ᵥ* P = μ) :
    let π : PMF S := PMF.ofFintype (fun s ↦ ENNReal.ofReal (μ s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ (hμ_pos s).le), hμ_sum, ENNReal.ofReal_one])
    Matrix.rowStochastic.toKernel
        (rowStochasticNNReal (timeRevMatrix_mem_rowStochastic hP hμ_pos hμP)) =
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)).timeReversed π.toMeasure := by
  intro π
  ext x : 1
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hπx : π.toMeasure {x} = ENNReal.ofReal (μ x) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    rfl
  have hπy : π.toMeasure {y} = ENNReal.ofReal (μ y) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    rfl
  have hpos : 0 < π.toMeasure {x} := by
    rw [hπx, ENNReal.ofReal_pos]
    exact hμ_pos x
  have hlt : π.toMeasure {x} < ∞ := by
    rw [hπx]
    exact ENNReal.ofReal_lt_top
  rw [Matrix.rowStochastic.toKernel_apply_singleton, Kernel.timeReversed_apply_singleton,
    ite_eq_left ⟨hpos, hlt⟩, hπx, hπy, Matrix.rowStochastic.toKernel_apply_singleton]
  simp only [rowStochasticNNReal_apply]
  change ENNReal.ofReal (timeRevMatrix P μ x y) =
    (ENNReal.ofReal (μ x))⁻¹ * (ENNReal.ofReal (μ y) * ENNReal.ofReal (P y x))
  rw [← ENNReal.ofReal_inv_of_pos (hμ_pos x), ← ENNReal.ofReal_mul (hμ_pos y).le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (hμ_pos x).le), timeRevMatrix_apply, div_eq_inv_mul,
    mul_assoc]

/-- The Markov kernel associated with `timeRevMatrix P (stationaryDist P)` coincides with
`Kernel.timeReversed` applied to the Markov kernel of `P` and `stationaryPMF hP hirr`. -/
theorem toKernel_timeRevMatrix_eq_timeReversed [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) :
    Matrix.rowStochastic.toKernel
        (rowStochasticNNReal (timeRevMatrix_mem_rowStochastic hP
          (stationaryDist_pos hP hirr) (vecMul_stationaryDist hP hirr))) =
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)).timeReversed
        (stationaryPMF hP hirr).toMeasure := by
  simpa [stationaryPMF_def] using toKernel_timeRevMatrix_eq_timeReversed_of_pos hP
    (stationaryDist_pos hP hirr) (sum_stationaryDist_eq_one hP hirr)
    (vecMul_stationaryDist hP hirr)

/-- The stationary PMF measure is invariant under the Markov kernel of the time-reversed matrix
`timeRevMatrix P (stationaryDist P)`. -/
theorem invariant_toKernel_timeRevMatrix [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) :
    (Matrix.rowStochastic.toKernel
        (rowStochasticNNReal (timeRevMatrix_mem_rowStochastic hP
          (stationaryDist_pos hP hirr) (vecMul_stationaryDist hP hirr)))).Invariant
      (stationaryPMF hP hirr).toMeasure := by
  rw [toKernel_timeRevMatrix_eq_timeReversed hP hirr]
  exact (invariant_toKernel_stationaryPMF hP hirr).timeReversed

/-- For nowhere-zero `μ`, `timeRevMatrix P μ = P` if and only if `P` satisfies detailed balance
`μ x * P x y = μ y * P y x` for all `x, y : S`. -/
theorem timeRevMatrix_eq_self_iff_detailedBalance (P : Matrix S S ℝ) {μ : S → ℝ}
    (hμ : ∀ s, μ s ≠ 0) :
    timeRevMatrix P μ = P ↔ ∀ x y, μ x * P x y = μ y * P y x := by
  constructor
  · intro h x y
    have hxy := congrFun₂ h y x
    rw [timeRevMatrix_apply] at hxy
    have hmul : μ y * ((μ x / μ y) * P x y) = μ y * P y x := congrArg (μ y * ·) hxy
    rw [← mul_assoc, mul_div_cancel₀ _ (hμ y)] at hmul
    exact hmul
  · intro hdb
    ext x y
    rw [timeRevMatrix_apply, div_mul_eq_mul_div, ← hdb x y, mul_div_cancel_left₀ _ (hμ x)]

/-- For nowhere-zero `μ`, `timeRevMatrix P μ = P` if and only if `Matrix.diagonal μ * P` is
symmetric. -/
theorem timeRevMatrix_eq_self_iff_isSymm_diagonal_mul (P : Matrix S S ℝ) {μ : S → ℝ}
    (hμ : ∀ s, μ s ≠ 0) :
    timeRevMatrix P μ = P ↔ (Matrix.diagonal μ * P).IsSymm := by
  rw [timeRevMatrix_eq_self_iff_detailedBalance P hμ, Matrix.IsSymm.ext_iff]
  simp only [Matrix.diagonal_mul]
  exact ⟨fun h i j ↦ (h i j).symm, fun h i j ↦ (h i j).symm⟩

/-- For an irreducible row-stochastic matrix `P`, `timeRevMatrix P (stationaryDist P) = P` if and
only if the associated Markov kernel is reversible with respect to `stationaryPMF hP hirr`. -/
theorem timeRevMatrix_eq_self_iff_isReversible_toKernel [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) :
    timeRevMatrix P (stationaryDist P) = P ↔
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)).IsReversible
        (stationaryPMF hP hirr).toMeasure := by
  have hpos : ∀ s, 0 < (stationaryPMF hP hirr).toMeasure {s} := fun s ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), stationaryPMF_apply,
      ENNReal.ofReal_pos]
    exact stationaryDist_pos hP hirr s
  rw [(invariant_toKernel_stationaryPMF hP hirr).isReversible_iff_timeReversed_eq hpos,
    ← toKernel_timeRevMatrix_eq_timeReversed hP hirr]
  constructor
  · intro heq
    apply (Kernel.toMatrix_inj _ _).mp
    simp only [Matrix.rowStochastic.toMatrix_toKernel]
    ext x y
    simp only [coe_rowStochasticNNReal_apply, heq]
  · intro heq
    have hmat := (Kernel.toMatrix_inj _ _).mpr heq
    simp only [Matrix.rowStochastic.toMatrix_toKernel] at hmat
    ext x y
    have hxy := congrArg (fun M : Matrix S S ℝ≥0 ↦ (M x y : ℝ)) hmat
    simpa only [coe_rowStochasticNNReal_apply] using hxy

end TimeReversal

/-! ### 3. Concrete `Fin 3` non-reversible cyclic witness -/

section Witness

/-- Concrete `3 × 3` biased cyclic transition matrix on `Fin 3`:
`[[0, 1, 0], [0, 0, 1], [1/2, 1/2, 0]]`, advancing `0 → 1 → 2` deterministically and jumping from
`2` equally to `0` and `1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cycleThreeBiasMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1 / 2, 1 / 2, 0]]

/-- Definitional formula for `cycleThreeBiasMatrix`. -/
theorem cycleThreeBiasMatrix_def :
    cycleThreeBiasMatrix = Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1 / 2, 1 / 2, 0]] := rfl

/-- Entrywise evaluation of `cycleThreeBiasMatrix`. -/
@[simp, grind =]
theorem cycleThreeBiasMatrix_apply (i j : Fin 3) :
    cycleThreeBiasMatrix i j =
      ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1 / 2, 1 / 2, 0]] i j := rfl

/-- `cycleThreeBiasMatrix` is row-stochastic. -/
theorem cycleThreeBiasMatrix_mem_rowStochastic :
    cycleThreeBiasMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cycleThreeBiasMatrix_apply]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, cycleThreeBiasMatrix_apply]

/-- `cycleThreeBiasMatrix` is irreducible (with `(P ^ 5) i j > 0` for all `i, j`). -/
theorem cycleThreeBiasMatrix_isIrreducible : cycleThreeBiasMatrix.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ cycleThreeBiasMatrix i j := fun i j ↦
    Matrix.nonneg_of_mem_rowStochastic cycleThreeBiasMatrix_mem_rowStochastic
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  refine ⟨5, by norm_num, ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, cycleThreeBiasMatrix_apply]

/-- Exact stationary distribution `![1 / 5, 2 / 5, 2 / 5]` of `cycleThreeBiasMatrix`. -/
theorem stationaryDist_cycleThreeBiasMatrix :
    stationaryDist cycleThreeBiasMatrix = ![(1 / 5 : ℝ), 2 / 5, 2 / 5] := by
  let μ : Fin 3 → ℝ := ![(1 / 5 : ℝ), 2 / 5, 2 / 5]
  have hpos : ∀ s : Fin 3, 0 < μ s := fun s ↦ by fin_cases s <;> norm_num [μ]
  have hsum : ∑ s : Fin 3, μ s = 1 := by norm_num [Fin.sum_univ_three, μ]
  have hvm : μ ᵥ* cycleThreeBiasMatrix = μ := by
    ext j
    fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, μ, cycleThreeBiasMatrix_apply]
  exact (eq_stationaryDist_of_vecMul cycleThreeBiasMatrix_mem_rowStochastic
    cycleThreeBiasMatrix_isIrreducible hpos hsum hvm).symm

/-- Explicit matrix time reversal of `cycleThreeBiasMatrix` with respect to its stationary
distribution `![1 / 5, 2 / 5, 2 / 5]`. -/
theorem timeRevMatrix_cycleThreeBiasMatrix :
    timeRevMatrix cycleThreeBiasMatrix (stationaryDist cycleThreeBiasMatrix) =
      Matrix.of ![![(0 : ℝ), 0, 1], ![1 / 2, 0, 1 / 2], ![0, 1, 0]] := by
  rw [stationaryDist_cycleThreeBiasMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [timeRevMatrix_apply, cycleThreeBiasMatrix_apply]

/-- `cycleThreeBiasMatrix` is non-reversible: its time reversal differs from itself and its
Markov kernel is not reversible with respect to `stationaryPMF`. -/
theorem cycleThreeBiasMatrix_not_reversible :
    timeRevMatrix cycleThreeBiasMatrix (stationaryDist cycleThreeBiasMatrix) ≠
        cycleThreeBiasMatrix ∧
      ∀ [MeasurableSpace (Fin 3)] [MeasurableSingletonClass (Fin 3)],
        ¬ (Matrix.rowStochastic.toKernel
            (rowStochasticNNReal cycleThreeBiasMatrix_mem_rowStochastic)).IsReversible
          (stationaryPMF cycleThreeBiasMatrix_mem_rowStochastic
            cycleThreeBiasMatrix_isIrreducible).toMeasure := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h01 := congrFun₂ h 0 1
    rw [timeRevMatrix_cycleThreeBiasMatrix] at h01
    norm_num [cycleThreeBiasMatrix_apply] at h01
  · intro _ _ hrev
    have heq := (timeRevMatrix_eq_self_iff_isReversible_toKernel
      cycleThreeBiasMatrix_mem_rowStochastic cycleThreeBiasMatrix_isIrreducible).mpr hrev
    have h01 := congrFun₂ heq 0 1
    rw [timeRevMatrix_cycleThreeBiasMatrix] at h01
    norm_num [cycleThreeBiasMatrix_apply] at h01

/-- Explicit characteristic polynomial `X ^ 3 - C (1 / 2) * X - C (1 / 2)` of
`cycleThreeBiasMatrix` and invariance under time reversal. -/
theorem charpoly_cycleThreeBiasMatrix :
    cycleThreeBiasMatrix.charpoly = X ^ 3 - C (1 / 2 : ℝ) * X - C (1 / 2 : ℝ) ∧
      (timeRevMatrix cycleThreeBiasMatrix (stationaryDist cycleThreeBiasMatrix)).charpoly =
        cycleThreeBiasMatrix.charpoly := by
  refine ⟨?_, charpoly_timeRevMatrix cycleThreeBiasMatrix fun s ↦
    (stationaryDist_pos cycleThreeBiasMatrix_mem_rowStochastic
      cycleThreeBiasMatrix_isIrreducible s).ne'⟩
  have h00 : cycleThreeBiasMatrix 0 0 = 0 := by norm_num [cycleThreeBiasMatrix_apply]
  have h01 : cycleThreeBiasMatrix 0 1 = 1 := by norm_num [cycleThreeBiasMatrix_apply]
  have h02 : cycleThreeBiasMatrix 0 2 = 0 := by norm_num [cycleThreeBiasMatrix_apply]
  have h10 : cycleThreeBiasMatrix 1 0 = 0 := by norm_num [cycleThreeBiasMatrix_apply]
  have h11 : cycleThreeBiasMatrix 1 1 = 0 := by norm_num [cycleThreeBiasMatrix_apply]
  have h12 : cycleThreeBiasMatrix 1 2 = 1 := by norm_num [cycleThreeBiasMatrix_apply]
  have h20 : cycleThreeBiasMatrix 2 0 = 1 / 2 := by norm_num [cycleThreeBiasMatrix_apply]
  have h21 : cycleThreeBiasMatrix 2 1 = 1 / 2 := by norm_num [cycleThreeBiasMatrix_apply]
  have h22 : cycleThreeBiasMatrix 2 2 = 0 := by norm_num [cycleThreeBiasMatrix_apply]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, h00, h01, h02, h10, h11, h12, h20, h21, h22, map_zero, map_one]
  ring

end Witness

end Papers.arxiv_2605_00532
