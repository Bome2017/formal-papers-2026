module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natham Aguirre, "Asymptotic values of solutions to a periodic linear difference equation modeling
discrimination training", arXiv:2601.07113 (v1), https://arxiv.org/abs/2601.07113. Original paper
copyright (c) 2026 Natham Aguirre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_07113/README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.Intervals
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

/-!
# Periodic Linear Difference Equation and Autonomous Reduction for Discrimination Training

This module formalizes the periodic linear difference equation modeling associative discrimination
training, its standing structural assumptions, the concrete kernel-machine instantiation, and the
reduction at integer multiples of the training period to an autonomous linear recurrence driven by
the monodromy matrix and block forcing vector.

## Main declarations

* `IsLinearDiffSolution`, `linearDiffSolution`: solution predicate and canonical
  initial-value solution for `w(t) - w(t - 1) = F(t) - A(t) w(t - 1)` (`t ≥ 1`), with existence
  and uniqueness (`isLinearDiffSolution_linearDiffSolution`,
  `eq_linearDiffSolution_of_isLinearDiffSolution`).
* `IsDiscriminationTraining`: standing periodicity, piecewise-constancy, active-row,
  entry-bound, and positive-diagonal symmetrizability assumptions on `(T, A, F)`.
* `blockLength`, `trainingMatrix`, `trainingVector`,
  `blockDecay`, `blockGeomSum`, `effectiveTrainingMatrix`: training
  parameters `L_i = T_i - T_{i-1}`, `Σ = ∑_i A(T_i)`, `F = ∑_i F(T_i)`, `γ_i = (1 - a_{i,i})^{L_i}`,
  `r_i = (1 - γ_i) / a_{i,i}`, and the lower-triangular effective training matrix `L`.
* `kernelTrainingCoeff`, `kernelTrainingForcing`,
  `isDiscriminationTraining_kernelTraining`: concrete periodic discrimination-training
  schedules constructed from a positive semidefinite kernel matrix `K`, learning rates `δ`, and
  reinforcement targets `Λ`, satisfying `Σ = diag(δ) K` and `D Σ = K` for `D = diag(δ⁻¹)`.
* `hasEigenvalue_one_sub_coeff_diag`, `hasEigenvalue_one_sub_coeff_one`,
  `eq_one_or_eq_one_sub_diag_of_hasEigenvalue`,
  `eq_one_or_eq_one_sub_diag_of_hasEigenvalue_complex`,
  `setOf_hasEigenvalue_one_sub_coeff`, `setOf_hasEigenvalue_complex_one_sub_coeff`,
  `not_hasEigenvalue_one_sub_coeff_one_of_eq_one`,
  `not_hasEigenvalue_complex_one_sub_coeff_one_of_eq_one`,
  `setOf_hasEigenvalue_one_sub_coeff_of_eq_one`,
  `exists_discriminationTraining_one_not_hasEigenvalue_one`,
  `finrank_eigenspace_coeff_diag`, `finrank_eigenspace_coeff_zero`,
  `isUnit_one_sub_coeff_block`, `isUnit_one_sub_coeff`: real and complex spectral structure and
  invertibility of `I - A(T_i)` and `I - A(t)`, including the `n = 1` counterexample to
  Proposition 2.
* `fundamentalMatrix`, `solution_eq_variation_of_parameters`: right-to-left
  fundamental matrix `Φ(t) = ∏_{s=1}^t (I - A(s))` and variation-of-parameters formula.
* `monodromySuffix`, `monodromyMatrix`, `blockForcingVector`,
  `monodromyMatrix_eq_fundamentalMatrix`, `solution_period_succ`,
  `solution_period_sub_one`, `solution_period_mul`: monodromy matrix `M = Φ(T_n)`
  and autonomous recurrence `w(m T_n) = M w((m - 1) T_n) + b = M^m w(0) + ∑_{s=0}^{m-1} M^s b`.

## Source correspondence

* `AV_arxiv.tex`, Section 1, equation (`\label{eq}`, lines 63–67): `IsLinearDiffSolution`,
  `linearDiffSolution`.
* `AV_arxiv.tex`, Section 1, standing assumptions i)–v) (lines 69–83):
  `IsDiscriminationTraining`.
* `AV_arxiv.tex`, Section 1, kernel-machine error-correction specialization (lines 97–115):
  `kernelTrainingCoeff`, `kernelTrainingForcing`,
  `isDiscriminationTraining_kernelTraining`, `trainingMatrix_kernelTraining`,
  `diagonal_inv_mul_trainingMatrix_kernelTraining`,
  `trainingVector_kernelTraining`.
* `AV_arxiv.tex`, Section 1, training definitions and `\label{main_thm}` matrix `L` (lines 124–138,
  254–264): `trainingMatrix`, `trainingVector`, `blockLength`,
  `blockDecay`, `blockGeomSum`, `effectiveTrainingMatrix`.
* `AV_arxiv.tex`, Section 2 (`\label{derivations}`, lines 180–238): eigenvalues and geometric
  multiplicities of `A_i` and `I - A_i`, invertibility of `I - A(t)`, fundamental matrix `Φ(t)`
  and variation of parameters, monodromy matrix `M = Φ(T_n)`, forcing vector `b`, and autonomous
  recurrence for `y(m) = w(m T_n)`.

## Formalization notes

* Missing `2 ≤ n` hypothesis in Proposition 2 (`AV_arxiv.tex:189–191`, `arXiv:2601.07113v1`): the
  source states unconditionally that the eigenvalues of `I - A_i` are `1` and `1 - a_{i,i}` in
  `(0, 1)`, without excluding `n = 1`. For `n = 1`, `I - A_1` has `0`-dimensional `1`-eigenspace
  (`n - 1 = 0`) and spectrum `{1 - a_{0,0}}`. See `hasEigenvalue_one_sub_coeff_one`,
  `setOf_hasEigenvalue_one_sub_coeff`, `setOf_hasEigenvalue_complex_one_sub_coeff`,
  `not_hasEigenvalue_one_sub_coeff_one_of_eq_one`,
  `not_hasEigenvalue_complex_one_sub_coeff_one_of_eq_one`,
  `setOf_hasEigenvalue_one_sub_coeff_of_eq_one`, the unconditional `n = 1` counterexample
  `exists_discriminationTraining_one_not_hasEigenvalue_one`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_07113

open scoped Matrix

/-! ### Periodic linear difference equation -/

section LinearDiffEquation

variable {n : ℕ}

/-- Predicate stating that `w : ℕ → (Fin n → ℝ)` satisfies the inhomogeneous linear difference
equation `w(t) - w(t - 1) = F(t) - A(t) w(t - 1)` for all `t ≥ 1`. -/
def IsLinearDiffSolution (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ))
    (w : ℕ → (Fin n → ℝ)) : Prop :=
  ∀ t : ℕ, 1 ≤ t → w t - w (t - 1) = F t - A t *ᵥ w (t - 1)

lemma isLinearDiffSolution_def (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ))
    (w : ℕ → (Fin n → ℝ)) :
    IsLinearDiffSolution A F w ↔ ∀ t : ℕ, 1 ≤ t → w t - w (t - 1) = F t - A t *ᵥ w (t - 1) :=
  Iff.rfl

@[simp]
lemma isLinearDiffSolution_iff_succ (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ))
    (w : ℕ → (Fin n → ℝ)) :
    IsLinearDiffSolution A F w ↔ ∀ t : ℕ, w (t + 1) = (1 - A (t + 1)) *ᵥ w t + F (t + 1) := by
  constructor
  · intro hw t
    have h := hw (t + 1) (Nat.le_add_left 1 t)
    simp only [Nat.add_sub_cancel] at h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add.mp h]
    abel
  · intro hw t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [Nat.add_sub_cancel]
    rw [hw k, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel

/-- Canonical solution `w` of the linear difference equation `w(t + 1) = (I - A(t + 1)) w(t) +
F(t + 1)` with initial condition `w(0) = w₀`. -/
def linearDiffSolution (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ))
    (w₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => w₀
  | t + 1 => (1 - A (t + 1)) *ᵥ linearDiffSolution A F w₀ t + F (t + 1)

@[simp]
lemma linearDiffSolution_zero (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ))
    (w₀ : Fin n → ℝ) :
    linearDiffSolution A F w₀ 0 = w₀ :=
  rfl

@[simp]
lemma linearDiffSolution_succ (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ))
    (w₀ : Fin n → ℝ) (t : ℕ) :
    linearDiffSolution A F w₀ (t + 1) =
      (1 - A (t + 1)) *ᵥ linearDiffSolution A F w₀ t + F (t + 1) :=
  rfl

/-- The recursively defined sequence `linearDiffSolution A F w₀` solves the linear difference
equation. -/
lemma isLinearDiffSolution_linearDiffSolution (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (F : ℕ → (Fin n → ℝ)) (w₀ : Fin n → ℝ) :
    IsLinearDiffSolution A F (linearDiffSolution A F w₀) := by
  simp

/-- Any solution `w` of the linear difference equation coincides with `linearDiffSolution` for its
initial value `w 0`. -/
theorem eq_linearDiffSolution_of_isLinearDiffSolution {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) :
    w = linearDiffSolution A F (w 0) := by
  have hsucc := (isLinearDiffSolution_iff_succ A F w).mp hw
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [hsucc t, ih, linearDiffSolution_succ]

end LinearDiffEquation

/-! ### Standing discrimination-training assumptions -/

/-- Standing structural assumptions on the block boundary times `0 = T_0 < T_1 < ⋯ < T_n`,
coefficient matrices `A(t)`, and forcing vectors `F(t)` modeling periodic discrimination training
across `n` stimuli. -/
class IsDiscriminationTraining {n : ℕ} (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (F : ℕ → (Fin n → ℝ)) : Prop where
  /-- The initial block boundary is `T 0 = 0`. -/
  zero_eq : T 0 = 0
  /-- The block boundary times `T 0 < T 1 < ⋯ < T n` are strictly increasing. -/
  strictMono_time : StrictMono T
  /-- The forcing vector is periodic with period `T (Fin.last n)` for `t ≥ 1`. -/
  periodic_forcing : ∀ t : ℕ, 1 ≤ t → F (t + T (Fin.last n)) = F t
  /-- The coefficient matrix is periodic with period `T (Fin.last n)` for `t ≥ 1`. -/
  periodic_coeff : ∀ t : ℕ, 1 ≤ t → A (t + T (Fin.last n)) = A t
  /-- On each block `[T_{i-1} + 1, T_i]`, the forcing vector `F(t)` is constant. -/
  const_forcing : ∀ (i : Fin n) (t : ℕ),
    t ∈ Set.Icc (T i.castSucc + 1) (T i.succ) → F t = F (T i.succ)
  /-- On each block `[T_{i-1} + 1, T_i]`, the coefficient matrix `A(t)` is constant. -/
  const_coeff : ∀ (i : Fin n) (t : ℕ),
    t ∈ Set.Icc (T i.castSucc + 1) (T i.succ) → A t = A (T i.succ)
  /-- On the `i`-th training block, the `(i, i)` diagonal entry of `A(t)` is nonzero. -/
  diag_ne_zero : ∀ (i : Fin n) (t : ℕ),
    t ∈ Set.Icc (T i.castSucc + 1) (T i.succ) → A t i i ≠ 0
  /-- On the `i`-th training block, rows other than row `i` of `F(t)` are zero. -/
  forcing_eq_zero_of_ne : ∀ (i : Fin n) (t : ℕ),
    t ∈ Set.Icc (T i.castSucc + 1) (T i.succ) → ∀ r : Fin n, r ≠ i → F t r = 0
  /-- On the `i`-th training block, rows other than row `i` of `A(t)` are zero. -/
  coeff_eq_zero_of_ne : ∀ (i : Fin n) (t : ℕ),
    t ∈ Set.Icc (T i.castSucc + 1) (T i.succ) → ∀ r : Fin n, r ≠ i → ∀ c : Fin n, A t r c = 0
  /-- For all `t ≥ 1`, every entry of `A(t)` belongs to `[0, 1)`. -/
  entry_mem_Ico : ∀ (t : ℕ), 1 ≤ t → ∀ r c : Fin n, A t r c ∈ Set.Ico (0 : ℝ) 1
  /-- There exists a positive diagonal matrix `D` such that `D ∑_i A(T_i)` is symmetric positive
  semidefinite. -/
  exists_pos_diag_posSemidef :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ (Matrix.diagonal d * ∑ i : Fin n, A (T i.succ)).PosSemidef

/-! ### Partition helpers for strictly increasing block schedules -/

section ScheduleHelpers

private lemma sum_sub_strictMono_add_zero {n : ℕ} (T : Fin (n + 1) → ℕ) (hT : StrictMono T) :
    (∑ i : Fin n, (T i.succ - T i.castSucc)) + T 0 = T (Fin.last n) := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hT' : StrictMono (fun k : Fin (n + 1) ↦ T k.castSucc) :=
      fun _ _ hab ↦ hT (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hstep := ih (fun k ↦ T k.castSucc) hT'
    simp only [Fin.castSucc_zero] at hstep
    have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun i ↦ by ext; simp
    simp only [hcast]
    have hle : T (Fin.last n).castSucc ≤ T (Fin.last n).succ :=
      hT.monotone (Fin.castSucc_lt_succ (i := Fin.last n)).le
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    rw [hlast] at hle ⊢
    omega

private lemma exists_mem_block_Icc {n : ℕ} {T : Fin (n + 1) → ℕ} (hT0 : T 0 = 0)
    (hT : StrictMono T) {t : ℕ} (ht : t ∈ Set.Icc 1 (T (Fin.last n))) :
    ∃ i : Fin n, t ∈ Set.Icc (T i.castSucc + 1) (T i.succ) := by
  induction n with
  | zero =>
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, hT0] at ht
    rcases ht with ⟨ht1, ht0⟩
    omega
  | succ n ih =>
    by_cases hle : t ≤ T (Fin.last n).castSucc
    · have hT' : StrictMono (fun k : Fin (n + 1) ↦ T k.castSucc) :=
        fun _ _ hab ↦ hT (Fin.castSucc_lt_castSucc_iff.mpr hab)
      obtain ⟨j, hj⟩ := ih (by simpa using hT0) hT' ⟨ht.1, hle⟩
      have hcast : j.castSucc.succ = j.succ.castSucc := by ext; simp
      exact ⟨j.castSucc, hcast.symm ▸ hj⟩
    · refine ⟨Fin.last n, ?_⟩
      rw [Fin.succ_last]
      rcases ht with ⟨_, ht2⟩
      exact ⟨by omega, ht2⟩

private lemma eq_of_mem_block_Icc {n : ℕ} {T : Fin (n + 1) → ℕ} (hT : StrictMono T)
    {i j : Fin n} {t : ℕ} (hi : t ∈ Set.Icc (T i.castSucc + 1) (T i.succ))
    (hj : t ∈ Set.Icc (T j.castSucc + 1) (T j.succ)) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hTle := hT.monotone (Fin.le_def.mpr hij : i.succ ≤ j.castSucc)
    rcases hi with ⟨_, hi2⟩; rcases hj with ⟨hj1, _⟩; omega
  · rfl
  · have hTle := hT.monotone (Fin.le_def.mpr hji : j.succ ≤ i.castSucc)
    rcases hi with ⟨hi1, _⟩; rcases hj with ⟨_, hj2⟩; omega

end ScheduleHelpers

/-! ### Training parameters and effective training matrix -/

section TrainingDefs

variable {n : ℕ}

/-- Length `L_i = T_i - T_{i-1}` of the `i`-th stimulus training block `[T_{i-1} + 1, T_i]`. -/
def blockLength (T : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  T i.succ - T i.castSucc

lemma blockLength_def (T : Fin (n + 1) → ℕ) (i : Fin n) :
    blockLength T i = T i.succ - T i.castSucc := rfl

/-- Training matrix `Σ = ∑_{i=1}^n A(T_i)` collecting the active rows across one period. -/
def trainingMatrix (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, A (T i.succ)

lemma trainingMatrix_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    trainingMatrix T A = ∑ i : Fin n, A (T i.succ) := rfl

/-- Training vector `F = ∑_{i=1}^n F(T_i)` collecting the active forcing entries across one
period. -/
def trainingVector (T : Fin (n + 1) → ℕ) (F : ℕ → (Fin n → ℝ)) : Fin n → ℝ :=
  ∑ i : Fin n, F (T i.succ)

lemma trainingVector_def (T : Fin (n + 1) → ℕ) (F : ℕ → (Fin n → ℝ)) :
    trainingVector T F = ∑ i : Fin n, F (T i.succ) := rfl

/-- Diagonal decay factor `γ_i = (1 - a_{i,i})^{L_i}` across the `i`-th training block. -/
def blockDecay (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (1 - trainingMatrix T A i i) ^ blockLength T i

lemma blockDecay_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    blockDecay T A i = (1 - trainingMatrix T A i i) ^ blockLength T i := rfl

/-- Geometric block weight `r_i = (1 - γ_i) / a_{i,i}` associated with the `i`-th training
block. -/
noncomputable def blockGeomSum (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  (1 - blockDecay T A i) / trainingMatrix T A i i

lemma blockGeomSum_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    blockGeomSum T A i = (1 - blockDecay T A i) / trainingMatrix T A i i := rfl

/-- Lower-triangular effective training matrix `L` with strictly lower-triangular entries `a_{i,j}`
and diagonal entries `r_i⁻¹ = a_{i,i} / (1 - (1 - a_{i,i})^{T_i - T_{i-1}})`. -/
noncomputable def effectiveTrainingMatrix (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j < i then trainingMatrix T A i j else if j = i then (blockGeomSum T A i)⁻¹ else 0

lemma effectiveTrainingMatrix_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    effectiveTrainingMatrix T A = Matrix.of fun i j ↦
      if j < i then trainingMatrix T A i j else if j = i then (blockGeomSum T A i)⁻¹ else 0 := rfl

/-- Below the diagonal (`j < i`), `effectiveTrainingMatrix` agrees with `trainingMatrix`. -/
lemma effectiveTrainingMatrix_apply_of_lt (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : j < i) :
    effectiveTrainingMatrix T A i j = trainingMatrix T A i j := by
  simp [effectiveTrainingMatrix, h]

@[simp]
lemma effectiveTrainingMatrix_apply_self (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    effectiveTrainingMatrix T A i i = (blockGeomSum T A i)⁻¹ := by
  simp [effectiveTrainingMatrix]

/-- Above the diagonal (`i < j`), `effectiveTrainingMatrix` vanishes. -/
lemma effectiveTrainingMatrix_apply_of_gt (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : i < j) :
    effectiveTrainingMatrix T A i j = 0 := by
  simp [effectiveTrainingMatrix, not_lt.mpr h.le, h.ne']

/-- Explicit ratio formula `r_i⁻¹ = a_{i,i} / (1 - (1 - a_{i,i})^{T_i - T_{i-1}})` for the diagonal
entries of the effective training matrix. -/
lemma inv_blockGeomSum (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (blockGeomSum T A i)⁻¹ =
      trainingMatrix T A i i / (1 - (1 - trainingMatrix T A i i) ^ (T i.succ - T i.castSucc)) := by
  rw [blockGeomSum_def, blockDecay_def, blockLength_def, inv_div]

end TrainingDefs

section TrainingProperties

/-- Every stimulus training block has strictly positive length `0 < T_i - T_{i-1}`. -/
lemma blockLength_pos {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    0 < blockLength T i := by
  have hlt : T i.castSucc < T i.succ :=
    ‹IsDiscriminationTraining T A F›.strictMono_time (Fin.castSucc_lt_succ (i := i))
  rw [blockLength_def]
  omega

/-- The right endpoint `T_i` belongs to the `i`-th training interval `[T_{i-1} + 1, T_i]`. -/
lemma succ_mem_block_Icc {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    T i.succ ∈ Set.Icc (T i.castSucc + 1) (T i.succ) := by
  have hlt : T i.castSucc < T i.succ :=
    ‹IsDiscriminationTraining T A F›.strictMono_time (Fin.castSucc_lt_succ (i := i))
  exact ⟨by omega, le_rfl⟩

/-- The sum of the block lengths `L_i = T_i - T_{i-1}` equals the full training period `T_n`. -/
lemma sum_blockLength_eq_period {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] :
    ∑ i : Fin n, blockLength T i = T (Fin.last n) := by
  have hdt := ‹IsDiscriminationTraining T A F›
  have h := sum_sub_strictMono_add_zero T hdt.strictMono_time
  rw [hdt.zero_eq, add_zero] at h
  exact h

/-- Row `i` of `trainingMatrix T A` coincides with row `i` of the `i`-th block matrix `A(T_i)`. -/
lemma trainingMatrix_apply {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i j : Fin n) :
    trainingMatrix T A i j = A (T i.succ) i j := by
  have hdt := ‹IsDiscriminationTraining T A F›
  rw [trainingMatrix_def, Matrix.sum_apply, Finset.sum_eq_single i]
  · intro k _ hki
    exact hdt.coeff_eq_zero_of_ne k (T k.succ)
      (succ_mem_block_Icc (T := T) (A := A) (F := F) k) i hki.symm j
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Entrywise characterization of the `i`-th block matrix `A(T_i)` in terms of `trainingMatrix`. -/
lemma coeff_block_apply {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i r c : Fin n) :
    A (T i.succ) r c = if r = i then trainingMatrix T A i c else 0 := by
  have hdt := ‹IsDiscriminationTraining T A F›
  split_ifs with hri
  · subst hri
    exact (trainingMatrix_apply (T := T) (A := A) (F := F) r c).symm
  · exact hdt.coeff_eq_zero_of_ne i (T i.succ)
      (succ_mem_block_Icc (T := T) (A := A) (F := F) i) r hri c

/-- Every entry of `trainingMatrix T A` lies in `[0, 1)`. -/
lemma trainingMatrix_entry_mem_Ico {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i j : Fin n) :
    trainingMatrix T A i j ∈ Set.Ico (0 : ℝ) 1 := by
  have hdt := ‹IsDiscriminationTraining T A F›
  rw [trainingMatrix_apply (T := T) (A := A) (F := F)]
  have hpos : 1 ≤ T i.succ := by
    have hmem := (succ_mem_block_Icc (T := T) (A := A) (F := F) i).1
    omega
  exact hdt.entry_mem_Ico (T i.succ) hpos i j

/-- Every diagonal entry `a_{i,i}` of `trainingMatrix T A` is strictly positive. -/
lemma trainingMatrix_diag_pos {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    0 < trainingMatrix T A i i := by
  have hdt := ‹IsDiscriminationTraining T A F›
  have hmem := trainingMatrix_entry_mem_Ico (T := T) (A := A) (F := F) i i
  have hne : trainingMatrix T A i i ≠ 0 := by
    rw [trainingMatrix_apply (T := T) (A := A) (F := F)]
    exact hdt.diag_ne_zero i (T i.succ) (succ_mem_block_Icc (T := T) (A := A) (F := F) i)
  exact lt_of_le_of_ne hmem.1 hne.symm

/-- Every diagonal entry `a_{i,i}` of `trainingMatrix T A` is strictly less than `1`. -/
lemma trainingMatrix_diag_lt_one {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    trainingMatrix T A i i < 1 :=
  (trainingMatrix_entry_mem_Ico (T := T) (A := A) (F := F) i i).2

/-- Entry `i` of `trainingVector T F` coincides with entry `i` of the `i`-th block forcing vector
`F(T_i)`. -/
lemma trainingVector_apply {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    trainingVector T F i = F (T i.succ) i := by
  have hdt := ‹IsDiscriminationTraining T A F›
  rw [trainingVector_def, Finset.sum_apply, Finset.sum_eq_single i]
  · intro k _ hki
    exact hdt.forcing_eq_zero_of_ne k (T k.succ)
      (succ_mem_block_Icc (T := T) (A := A) (F := F) k) i hki.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The `i`-th block forcing vector `F(T_i)` equals `f_i e_i`, where
`f_i = trainingVector T F i`. -/
lemma forcing_block_eq_smul_single {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    F (T i.succ) = trainingVector T F i • Pi.single i 1 := by
  have hdt := ‹IsDiscriminationTraining T A F›
  ext r
  by_cases hri : r = i
  · subst hri
    simp [trainingVector_apply (T := T) (A := A) (F := F)]
  · simp [Pi.single_eq_of_ne hri, hdt.forcing_eq_zero_of_ne i (T i.succ)
      (succ_mem_block_Icc (T := T) (A := A) (F := F) i) r hri]

/-- For each stimulus `i`, the complementary diagonal coefficient `1 - a_{i,i}` lies in `(0, 1)`. -/
lemma one_sub_trainingMatrix_diag_mem_Ioo {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    1 - trainingMatrix T A i i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos := trainingMatrix_diag_pos (T := T) (A := A) (F := F) i
  have hlt := trainingMatrix_diag_lt_one (T := T) (A := A) (F := F) i
  exact ⟨by linarith, by linarith⟩

/-- Each diagonal block decay factor `γ_i = (1 - a_{i,i})^{L_i}` lies strictly between `0` and
`1`. -/
lemma blockDecay_mem_Ioo {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    blockDecay T A i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := one_sub_trainingMatrix_diag_mem_Ioo (T := T) (A := A) (F := F) i
  have hL := blockLength_pos (T := T) (A := A) (F := F) i
  rw [blockDecay_def]
  exact ⟨pow_pos h1.1 _, pow_lt_one₀ h1.1.le h1.2 hL.ne'⟩

/-- For each block `i`, `0 < 1 - γ_i`. -/
lemma one_sub_blockDecay_pos {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    0 < 1 - blockDecay T A i :=
  sub_pos.mpr (blockDecay_mem_Ioo (T := T) (A := A) (F := F) i).2

/-- Each geometric block weight `r_i = (1 - γ_i) / a_{i,i}` is strictly positive. -/
lemma blockGeomSum_pos {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    0 < blockGeomSum T A i :=
  div_pos (one_sub_blockDecay_pos (T := T) (A := A) (F := F) i)
    (trainingMatrix_diag_pos (T := T) (A := A) (F := F) i)

/-- Each geometric block weight `r_i` is nonzero. -/
lemma blockGeomSum_ne_zero {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    blockGeomSum T A i ≠ 0 :=
  (blockGeomSum_pos (T := T) (A := A) (F := F) i).ne'

/-- Identity `r_i = ∑_{s=0}^{L_i - 1} (1 - a_{i,i})^s` equating the closed-form geometric weight
with the finite geometric sum over the `i`-th block. -/
lemma blockGeomSum_eq_sum_range {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (i : Fin n) :
    blockGeomSum T A i =
      ∑ s ∈ Finset.range (blockLength T i), (1 - trainingMatrix T A i i) ^ s := by
  have ha : trainingMatrix T A i i ≠ 0 :=
    (trainingMatrix_diag_pos (T := T) (A := A) (F := F) i).ne'
  rw [blockGeomSum_def, blockDecay_def, div_eq_iff ha]
  have hgeom := mul_geom_sum (1 - trainingMatrix T A i i) (blockLength T i)
  linear_combination hgeom

end TrainingProperties

/-! ### Kernel-machine construction -/

section KernelMachine

variable {n : ℕ}

/-- Periodic coefficient schedule `A(t)` for a kernel-machine discrimination-training protocol with
block boundaries `T`, kernel matrix `K`, and stimulus learning rates `δ`: when the periodic phase
`(t - 1) mod T_n + 1` lies in `[T_{i-1} + 1, T_i]`, row `i` equals `δ_i K_{i,•}` and all other rows
vanish. -/
noncomputable def kernelTrainingCoeff (T : Fin (n + 1) → ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (δ : Fin n → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n,
    if (t - 1) % T (Fin.last n) + 1 ∈ Set.Icc (T i.castSucc + 1) (T i.succ) then
      Matrix.of fun r c ↦ if r = i then δ i * K i c else 0
    else 0

lemma kernelTrainingCoeff_def (T : Fin (n + 1) → ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (δ : Fin n → ℝ) (t : ℕ) :
    kernelTrainingCoeff T K δ t =
      ∑ i : Fin n,
        if (t - 1) % T (Fin.last n) + 1 ∈ Set.Icc (T i.castSucc + 1) (T i.succ) then
          Matrix.of fun r c ↦ if r = i then δ i * K i c else 0
        else 0 := rfl

/-- Periodic forcing schedule `F(t)` for a kernel-machine discrimination-training protocol with
block boundaries `T`, stimulus learning rates `δ`, and target reinforcement levels `Λ`: when the
periodic phase `(t - 1) mod T_n + 1` lies in `[T_{i-1} + 1, T_i]`, `F(t) = (δ_i Λ_i) e_i`. -/
noncomputable def kernelTrainingForcing (T : Fin (n + 1) → ℕ) (δ : Fin n → ℝ)
    (Λ : Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  ∑ i : Fin n,
    if (t - 1) % T (Fin.last n) + 1 ∈ Set.Icc (T i.castSucc + 1) (T i.succ) then
      (δ i * Λ i) • Pi.single i 1
    else 0

lemma kernelTrainingForcing_def (T : Fin (n + 1) → ℕ) (δ : Fin n → ℝ)
    (Λ : Fin n → ℝ) (t : ℕ) :
    kernelTrainingForcing T δ Λ t =
      ∑ i : Fin n,
        if (t - 1) % T (Fin.last n) + 1 ∈ Set.Icc (T i.castSucc + 1) (T i.succ) then
          (δ i * Λ i) • Pi.single i 1
        else 0 := rfl

private lemma mod_period_eq_self_of_mem_block {T : Fin (n + 1) → ℕ} (hT : StrictMono T)
    {i : Fin n} {t : ℕ} (ht : t ∈ Set.Icc (T i.castSucc + 1) (T i.succ)) :
    (t - 1) % T (Fin.last n) + 1 = t := by
  have hle_last : T i.succ ≤ T (Fin.last n) := hT.monotone (Fin.le_last i.succ)
  rcases ht with ⟨ht1, ht2⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma kernelTrainingCoeff_eq_of_mem_Icc {T : Fin (n + 1) → ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (δ : Fin n → ℝ) (hT : StrictMono T) {i : Fin n} {t : ℕ}
    (ht : t ∈ Set.Icc (T i.castSucc + 1) (T i.succ)) :
    kernelTrainingCoeff T K δ t = Matrix.of fun r c ↦ if r = i then δ i * K i c else 0 := by
  rw [kernelTrainingCoeff_def, mod_period_eq_self_of_mem_block hT ht, Finset.sum_eq_single i]
  · simp [ht]
  · intro j _ hji
    split_ifs with hjt
    · exact absurd (eq_of_mem_block_Icc hT hjt ht) hji
    · rfl
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma kernelTrainingForcing_eq_of_mem_Icc {T : Fin (n + 1) → ℕ}
    (δ : Fin n → ℝ) (Λ : Fin n → ℝ) (hT : StrictMono T) {i : Fin n} {t : ℕ}
    (ht : t ∈ Set.Icc (T i.castSucc + 1) (T i.succ)) :
    kernelTrainingForcing T δ Λ t = (δ i * Λ i) • Pi.single i 1 := by
  rw [kernelTrainingForcing_def, mod_period_eq_self_of_mem_block hT ht, Finset.sum_eq_single i]
  · simp [ht]
  · intro j _ hji
    split_ifs with hjt
    · exact absurd (eq_of_mem_block_Icc hT hjt ht) hji
    · rfl
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- For the kernel-machine schedule, the training matrix `Σ = ∑_i A(T_i)` equals `diag(δ) * K`. -/
theorem trainingMatrix_kernelTraining {T : Fin (n + 1) → ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (δ : Fin n → ℝ) (hT : StrictMono T) :
    trainingMatrix T (kernelTrainingCoeff T K δ) = Matrix.diagonal δ * K := by
  ext r c
  rw [trainingMatrix_def, Matrix.sum_apply, Matrix.diagonal_mul]
  have hmem : ∀ i : Fin n, T i.succ ∈ Set.Icc (T i.castSucc + 1) (T i.succ) := fun i ↦ by
    have hlt := hT (Fin.castSucc_lt_succ (i := i))
    exact ⟨by omega, le_rfl⟩
  rw [Finset.sum_eq_single r]
  · rw [kernelTrainingCoeff_eq_of_mem_Icc K δ hT (hmem r)]; simp
  · intro i _ hir
    rw [kernelTrainingCoeff_eq_of_mem_Icc K δ hT (hmem i)]; simp [hir.symm]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- Multiplying `trainingMatrix T (kernelTrainingCoeff T K δ)` on the left by `diag(δ⁻¹)` recovers
the kernel matrix `K`. -/
theorem diagonal_inv_mul_trainingMatrix_kernelTraining {T : Fin (n + 1) → ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) {δ : Fin n → ℝ} (hT : StrictMono T) (hδ : ∀ i, 0 < δ i) :
    Matrix.diagonal (fun i ↦ (δ i)⁻¹) * trainingMatrix T (kernelTrainingCoeff T K δ) = K := by
  rw [trainingMatrix_kernelTraining K δ hT, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hinv : (fun i : Fin n ↦ (δ i)⁻¹ * δ i) = fun _ ↦ 1 := by
    ext i
    exact inv_mul_cancel₀ (hδ i).ne'
  rw [hinv, Matrix.diagonal_one, Matrix.one_mul]

/-- For the kernel-machine schedule, the training vector `F = ∑_i F(T_i)` has `i`-th component
`δ_i Λ_i`. -/
theorem trainingVector_kernelTraining {T : Fin (n + 1) → ℕ} (δ : Fin n → ℝ) (Λ : Fin n → ℝ)
    (hT : StrictMono T) :
    trainingVector T (kernelTrainingForcing T δ Λ) = fun i ↦ δ i * Λ i := by
  ext r
  rw [trainingVector_def, Finset.sum_apply]
  have hmem : ∀ i : Fin n, T i.succ ∈ Set.Icc (T i.castSucc + 1) (T i.succ) := fun i ↦ by
    have hlt := hT (Fin.castSucc_lt_succ (i := i))
    exact ⟨by omega, le_rfl⟩
  rw [Finset.sum_eq_single r]
  · rw [kernelTrainingForcing_eq_of_mem_Icc δ Λ hT (hmem r)]; simp
  · intro i _ hir
    rw [kernelTrainingForcing_eq_of_mem_Icc δ Λ hT (hmem i)]
    simp [Pi.single_eq_of_ne hir.symm]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- A kernel-machine discrimination-training schedule built from a positive semidefinite kernel `K`
with positive diagonal entries and learning rates `δ_i > 0` satisfying `δ_i K_{i,j} ∈ [0, 1)`
satisfies all standing assumptions of `IsDiscriminationTraining`. -/
theorem isDiscriminationTraining_kernelTraining [NeZero n] {T : Fin (n + 1) → ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {δ Λ : Fin n → ℝ} (hT0 : T 0 = 0) (hT : StrictMono T)
    (hK : K.PosSemidef) (hK_diag : ∀ i, 0 < K i i) (hδ : ∀ i, 0 < δ i)
    (hδK : ∀ i j, δ i * K i j ∈ Set.Ico (0 : ℝ) 1) :
    IsDiscriminationTraining T (kernelTrainingCoeff T K δ) (kernelTrainingForcing T δ Λ) where
  zero_eq := hT0
  strictMono_time := hT
  periodic_forcing t ht := by
    have hsub : t + T (Fin.last n) - 1 = (t - 1) + T (Fin.last n) := by omega
    simp only [kernelTrainingForcing_def, hsub, Nat.add_mod_right]
  periodic_coeff t ht := by
    have hsub : t + T (Fin.last n) - 1 = (t - 1) + T (Fin.last n) := by omega
    simp only [kernelTrainingCoeff_def, hsub, Nat.add_mod_right]
  const_forcing i t ht := by
    have hsucc : T i.succ ∈ Set.Icc (T i.castSucc + 1) (T i.succ) := by
      have hlt := hT (Fin.castSucc_lt_succ (i := i))
      exact ⟨by omega, le_rfl⟩
    rw [kernelTrainingForcing_eq_of_mem_Icc δ Λ hT ht,
      kernelTrainingForcing_eq_of_mem_Icc δ Λ hT hsucc]
  const_coeff i t ht := by
    have hsucc : T i.succ ∈ Set.Icc (T i.castSucc + 1) (T i.succ) := by
      have hlt := hT (Fin.castSucc_lt_succ (i := i))
      exact ⟨by omega, le_rfl⟩
    rw [kernelTrainingCoeff_eq_of_mem_Icc K δ hT ht,
      kernelTrainingCoeff_eq_of_mem_Icc K δ hT hsucc]
  diag_ne_zero i t ht := by
    rw [kernelTrainingCoeff_eq_of_mem_Icc K δ hT ht]
    simp only [Matrix.of_apply, ↓reduceIte]
    exact (mul_pos (hδ i) (hK_diag i)).ne'
  forcing_eq_zero_of_ne i t ht r hri := by
    rw [kernelTrainingForcing_eq_of_mem_Icc δ Λ hT ht]
    simp [Pi.single_eq_of_ne hri]
  coeff_eq_zero_of_ne i t ht r hri c := by
    rw [kernelTrainingCoeff_eq_of_mem_Icc K δ hT ht]
    simp [hri]
  entry_mem_Ico t _ r c := by
    have h0lt : (0 : Fin (n + 1)) < Fin.last n := Fin.lt_def.mpr (by simpa using NeZero.pos n)
    have hP : 0 < T (Fin.last n) := by have := hT h0lt; omega
    have hs_mem : (t - 1) % T (Fin.last n) + 1 ∈ Set.Icc 1 (T (Fin.last n)) := by
      have := Nat.mod_lt (t - 1) hP; exact ⟨by omega, by omega⟩
    obtain ⟨i, hi⟩ := exists_mem_block_Icc hT0 hT hs_mem
    rw [kernelTrainingCoeff_def, Matrix.sum_apply, Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte, Matrix.of_apply]
      split_ifs with hri
      · exact hδK i c
      · exact ⟨le_rfl, zero_lt_one⟩
    · intro j _ hji
      split_ifs with hj
      · exact absurd (eq_of_mem_block_Icc hT hj hi) hji
      · rfl
    · exact fun hi_univ ↦ absurd (Finset.mem_univ i) hi_univ
  exists_pos_diag_posSemidef := by
    refine ⟨fun i ↦ (δ i)⁻¹, fun i ↦ inv_pos.mpr (hδ i), ?_⟩
    rw [← trainingMatrix_def, diagonal_inv_mul_trainingMatrix_kernelTraining K hT hδ]
    exact hK

end KernelMachine

/-! ### Eigenvalues, multiplicities, and invertibility of single-block operators -/

section BlockSpectrum

private lemma coeff_block_mulVec {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) (x : Fin n → ℝ) :
    A (T i.succ) *ᵥ x = (∑ c : Fin n, trainingMatrix T A i c * x c) • Pi.single i 1 := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases hri : r = i
  · subst hri
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coeff_block_apply (T := T) (A := A) (F := F) r r c]
    simp
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hri, smul_eq_mul, mul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [coeff_block_apply (T := T) (A := A) (F := F) i r c]
    simp [hri]

private lemma coeff_block_mulVec_single_self {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    A (T i.succ) *ᵥ (Pi.single i 1 : Fin n → ℝ) = trainingMatrix T A i i • Pi.single i 1 := by
  rw [coeff_block_mulVec (T := T) (A := A) (F := F) i]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci; simp [Pi.single_eq_of_ne hci]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma one_sub_coeff_block_mulVec_single_self {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    (1 - A (T i.succ)) *ᵥ (Pi.single i 1 : Fin n → ℝ) =
      (1 - trainingMatrix T A i i) • Pi.single i 1 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec,
    coeff_block_mulVec_single_self (T := T) (A := A) (F := F) i, sub_smul, one_smul]

private lemma eigenspace_one_sub_coeff_eq {n : ℕ} (T : Fin (n + 1) → ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (μ : ℝ) :
    Module.End.eigenspace (1 - A (T i.succ)).toLin' μ =
      Module.End.eigenspace (A (T i.succ)).toLin' (1 - μ) := by
  ext v
  simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_smul, one_smul]
  constructor <;> intro h <;> ext r <;> have hr := congr_fun h r <;> simp at hr ⊢ <;> linarith

/-- The complementary diagonal entry `1 - a_{i,i}` is an eigenvalue of `I - A(T_i)`. -/
theorem hasEigenvalue_one_sub_coeff_diag {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    Module.End.HasEigenvalue (1 - A (T i.succ)).toLin' (1 - trainingMatrix T A i i) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := (Pi.single i 1 : Fin n → ℝ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact one_sub_coeff_block_mulVec_single_self (T := T) (A := A) (F := F) i
  · intro h0
    have := congr_fun h0 i
    simp at this

/-- When `2 ≤ n`, `1` is an eigenvalue of `I - A(T_i)`. -/
theorem hasEigenvalue_one_sub_coeff_one {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) (hn : 2 ≤ n) :
    Module.End.HasEigenvalue (1 - A (T i.succ)).toLin' 1 := by
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hval : (1 : ℕ) = i.val := congr_arg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have hval : (0 : ℕ) = i.val := congr_arg Fin.val h
      omega
  let c : ℝ := trainingMatrix T A i j / trainingMatrix T A i i
  let v : Fin n → ℝ := Pi.single j 1 - c • Pi.single i 1
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_self]
    have hj_mul : A (T i.succ) *ᵥ (Pi.single j 1 : Fin n → ℝ) =
        trainingMatrix T A i j • Pi.single i 1 := by
      rw [coeff_block_mulVec (T := T) (A := A) (F := F) i]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · exact fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hj_mul,
      coeff_block_mulVec_single_self (T := T) (A := A) (F := F) i, smul_smul,
      div_mul_cancel₀ _ (trainingMatrix_diag_pos (T := T) (A := A) (F := F) i).ne', sub_self]
  · intro hv0
    have hvj := congr_fun hv0 j
    simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji,
      smul_eq_mul, mul_zero, sub_zero, Pi.zero_apply, one_ne_zero] at hvj

/-- Every real eigenvalue of `I - A(T_i)` equals either `1` or `1 - a_{i,i}`. -/
theorem eq_one_or_eq_one_sub_diag_of_hasEigenvalue {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    ∀ μ : ℝ, Module.End.HasEigenvalue (1 - A (T i.succ)).toLin' μ →
      μ = 1 ∨ μ = 1 - trainingMatrix T A i i := by
  intro μ hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hv_mem
  have hv_coeff : A (T i.succ) *ᵥ v = (1 - μ) • v := by
    ext r
    have hr := congr_fun hv_mem r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    linarith
  rw [coeff_block_mulVec (T := T) (A := A) (F := F) i] at hv_coeff
  by_cases hμ1 : μ = 1
  · exact Or.inl hμ1
  · right
    have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
    have hvr : ∀ r : Fin n, r ≠ i → v r = 0 := by
      intro r hri
      have hr := congr_fun hv_coeff r
      simp only [Pi.smul_apply, Pi.single_eq_of_ne hri, smul_eq_mul, mul_zero] at hr
      exact (mul_eq_zero.mp hr.symm).resolve_left h1μ
    have hvi : v i ≠ 0 := by
      intro hvi0
      apply hv_ne
      ext r
      by_cases hri : r = i
      · subst hri; exact hvi0
      · exact hvr r hri
    have hrow := congr_fun hv_coeff i
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hrow
    rw [Finset.sum_eq_single i (fun c _ hci ↦ by rw [hvr c hci, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hrow
    have heq : trainingMatrix T A i i = 1 - μ := mul_right_cancel₀ hvi hrow
    linarith

/-- For `2 ≤ n`, the set of eigenvalues of `I - A(T_i)` is `{1, 1 - a_{i,i}}`. -/
theorem setOf_hasEigenvalue_one_sub_coeff {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) (hn : 2 ≤ n) :
    {μ : ℝ | Module.End.HasEigenvalue (1 - A (T i.succ)).toLin' μ} =
      {1, 1 - trainingMatrix T A i i} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨eq_one_or_eq_one_sub_diag_of_hasEigenvalue (T := T) (A := A) (F := F) i μ, ?_⟩
  rintro (rfl | rfl)
  · exact hasEigenvalue_one_sub_coeff_one (T := T) (A := A) (F := F) i hn
  · exact hasEigenvalue_one_sub_coeff_diag (T := T) (A := A) (F := F) i

private lemma coeff_block_map_ofRealHom_mulVec {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) (x : Fin n → ℂ) :
    ((A (T i.succ)).map Complex.ofRealHom) *ᵥ x =
      (∑ c : Fin n, ((trainingMatrix T A i c : ℝ) : ℂ) * x c) • Pi.single i (1 : ℂ) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases hri : r = i
  · subst hri
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.map_apply, coeff_block_apply (T := T) (A := A) (F := F) r r c]
    simp
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hri, smul_eq_mul, mul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Matrix.map_apply, coeff_block_apply (T := T) (A := A) (F := F) i r c]
    simp [hri]

private lemma hasEigenvalue_map_ofRealHom {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue M.toLin' μ) :
    Module.End.HasEigenvalue (M.map Complex.ofRealHom).toLin' (μ : ℂ) := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun k ↦ (v k : ℂ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext r
    have hr := congr_fun hv_mem r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul] at hr ⊢
    simpa only [map_sum, map_mul, Complex.ofRealHom_eq_coe] using
      congr_arg Complex.ofRealHom hr
  · intro h0
    apply hv_ne
    ext k
    exact Complex.ofReal_eq_zero.mp (congr_fun h0 k)

/-- Every complex eigenvalue of `I - A(T_i)` equals either `1` or `1 - a_{i,i}`. -/
theorem eq_one_or_eq_one_sub_diag_of_hasEigenvalue_complex {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    ∀ μ : ℂ,
      Module.End.HasEigenvalue ((1 - A (T i.succ)).map Complex.ofRealHom).toLin' μ →
      μ = 1 ∨ μ = ((1 - trainingMatrix T A i i : ℝ) : ℂ) := by
  intro μ hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hmap : (1 - A (T i.succ)).map Complex.ofRealHom =
      1 - (A (T i.succ)).map Complex.ofRealHom := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hmap, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hv_mem
  have hv_coeff : ((A (T i.succ)).map Complex.ofRealHom) *ᵥ v = (1 - μ) • v := by
    ext r
    have hr := congr_fun hv_mem r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    linear_combination -hr
  rw [coeff_block_map_ofRealHom_mulVec (T := T) (A := A) (F := F) i] at hv_coeff
  by_cases hμ1 : μ = 1
  · exact Or.inl hμ1
  · right
    have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
    have hvr : ∀ r : Fin n, r ≠ i → v r = 0 := by
      intro r hri
      have hr := congr_fun hv_coeff r
      simp only [Pi.smul_apply, Pi.single_eq_of_ne hri, smul_eq_mul, mul_zero] at hr
      exact (mul_eq_zero.mp hr.symm).resolve_left h1μ
    have hvi : v i ≠ 0 := by
      intro hvi0
      apply hv_ne
      ext r
      by_cases hri : r = i
      · subst hri; exact hvi0
      · exact hvr r hri
    have hrow := congr_fun hv_coeff i
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hrow
    rw [Finset.sum_eq_single i (fun c _ hci ↦ by rw [hvr c hci, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hrow
    have heq : ((trainingMatrix T A i i : ℝ) : ℂ) = 1 - μ := mul_right_cancel₀ hvi hrow
    calc
      μ = 1 - (1 - μ) := by ring
      _ = 1 - ((trainingMatrix T A i i : ℝ) : ℂ) := by rw [heq]
      _ = ((1 - trainingMatrix T A i i : ℝ) : ℂ) := by simp

/-- For `2 ≤ n`, the set of complex eigenvalues of `I - A(T_i)` is `{1, 1 - a_{i,i}}`. -/
theorem setOf_hasEigenvalue_complex_one_sub_coeff {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) (hn : 2 ≤ n) :
    {μ : ℂ | Module.End.HasEigenvalue ((1 - A (T i.succ)).map Complex.ofRealHom).toLin' μ} =
      {1, ((1 - trainingMatrix T A i i : ℝ) : ℂ)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨eq_one_or_eq_one_sub_diag_of_hasEigenvalue_complex (T := T) (A := A) (F := F) i μ, ?_⟩
  rintro (rfl | rfl)
  · simpa using hasEigenvalue_map_ofRealHom (1 - A (T i.succ))
      (hasEigenvalue_one_sub_coeff_one (T := T) (A := A) (F := F) i hn)
  · exact hasEigenvalue_map_ofRealHom (1 - A (T i.succ))
      (hasEigenvalue_one_sub_coeff_diag (T := T) (A := A) (F := F) i)

/-- For `n = 1`, `1` is not a complex eigenvalue of `I - A(T_0)`. -/
theorem not_hasEigenvalue_complex_one_sub_coeff_one_of_eq_one {T : Fin 2 → ℕ}
    {A : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {F : ℕ → (Fin 1 → ℝ)}
    [IsDiscriminationTraining T A F] :
    ¬ Module.End.HasEigenvalue
      ((1 - A (T (0 : Fin 1).succ)).map Complex.ofRealHom).toLin' 1 := by
  intro h1
  obtain ⟨v, hv_mem, hv_ne⟩ := h1.exists_hasEigenvector
  have hmap : (1 - A (T (0 : Fin 1).succ)).map Complex.ofRealHom =
      1 - (A (T (0 : Fin 1).succ)).map Complex.ofRealHom := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply, hmap, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_self] at hv_mem
  rw [coeff_block_map_ofRealHom_mulVec (T := T) (A := A) (F := F) (0 : Fin 1)] at hv_mem
  have hrow := congr_fun hv_mem (0 : Fin 1)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at hrow
  have ha_ne : ((trainingMatrix T A (0 : Fin 1) (0 : Fin 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (trainingMatrix_diag_pos (T := T) (A := A) (F := F) (0 : Fin 1)).ne'
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hrow).resolve_left ha_ne
  apply hv_ne
  ext r
  rw [Fin.eq_zero r, hv0, Pi.zero_apply]

/-- For `n = 1`, `1` is not a real eigenvalue of `I - A(T_0)`. -/
theorem not_hasEigenvalue_one_sub_coeff_one_of_eq_one {T : Fin 2 → ℕ}
    {A : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {F : ℕ → (Fin 1 → ℝ)}
    [IsDiscriminationTraining T A F] :
    ¬ Module.End.HasEigenvalue (1 - A (T (0 : Fin 1).succ)).toLin' 1 := fun h ↦
  not_hasEigenvalue_complex_one_sub_coeff_one_of_eq_one (T := T) (A := A) (F := F)
    (by simpa using hasEigenvalue_map_ofRealHom (1 - A (T (0 : Fin 1).succ)) h)

/-- For `n = 1`, the set of real eigenvalues of `I - A(T_0)` is `{1 - a_{0,0}}`. -/
theorem setOf_hasEigenvalue_one_sub_coeff_of_eq_one {T : Fin 2 → ℕ}
    {A : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {F : ℕ → (Fin 1 → ℝ)}
    [IsDiscriminationTraining T A F] :
    {μ : ℝ | Module.End.HasEigenvalue (1 - A (T (0 : Fin 1).succ)).toLin' μ} =
      {1 - trainingMatrix T A 0 0} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hμ
    rcases eq_one_or_eq_one_sub_diag_of_hasEigenvalue (T := T) (A := A) (F := F) (0 : Fin 1) μ hμ
      with rfl | hdiag
    · exact absurd hμ (not_hasEigenvalue_one_sub_coeff_one_of_eq_one (T := T) (A := A) (F := F))
    · exact hdiag
  · rintro rfl
    exact hasEigenvalue_one_sub_coeff_diag (T := T) (A := A) (F := F) (0 : Fin 1)

/-- Unconditional `n = 1` counterexample to Proposition 2 (`AV_arxiv.tex:189–191` in
`arXiv:2601.07113v1`): there exists a valid single-stimulus discrimination-training schedule
`(T, A, F)` for which `1` is neither a real nor a complex eigenvalue of `I - A(T_0)`. -/
theorem exists_discriminationTraining_one_not_hasEigenvalue_one :
    ∃ (T : Fin 2 → ℕ) (A : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (F : ℕ → (Fin 1 → ℝ)),
      IsDiscriminationTraining T A F ∧
        ¬ Module.End.HasEigenvalue (1 - A (T (0 : Fin 1).succ)).toLin' 1 ∧
        ¬ Module.End.HasEigenvalue
          ((1 - A (T (0 : Fin 1).succ)).map Complex.ofRealHom).toLin' 1 := by
  let T : Fin 2 → ℕ := fun k ↦ k.val
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
  let δ : Fin 1 → ℝ := fun _ ↦ 1
  let Λ : Fin 1 → ℝ := fun _ ↦ 1
  have hK : K.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl, fun x ↦ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_trivial, K,
        Matrix.of_apply, Matrix.cons_val_zero]
      nlinarith [sq_nonneg (x 0)]⟩
  have hdt : IsDiscriminationTraining T (kernelTrainingCoeff T K δ)
      (kernelTrainingForcing T δ Λ) :=
    isDiscriminationTraining_kernelTraining rfl (fun _ _ h ↦ h) hK
      (fun i ↦ by rw [Fin.eq_zero i]; simp [K]) (fun _ ↦ zero_lt_one)
      (fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; simp [δ, K]; norm_num)
  exact ⟨T, kernelTrainingCoeff T K δ, kernelTrainingForcing T δ Λ, hdt,
    @not_hasEigenvalue_one_sub_coeff_one_of_eq_one T _ _ hdt,
    @not_hasEigenvalue_complex_one_sub_coeff_one_of_eq_one T _ _ hdt⟩

/-- The eigenspace of `A(T_i)` for eigenvalue `a_{i,i}` has dimension `1`. -/
theorem finrank_eigenspace_coeff_diag {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    Module.finrank ℝ (Module.End.eigenspace (A (T i.succ)).toLin' (trainingMatrix T A i i)) =
      1 := by
  have hspan : Module.End.eigenspace (A (T i.succ)).toLin' (trainingMatrix T A i i) =
      ℝ ∙ (Pi.single i 1 : Fin n → ℝ) := by
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
        coeff_block_mulVec (T := T) (A := A) (F := F) i] at hv
      have ha : trainingMatrix T A i i ≠ 0 :=
        (trainingMatrix_diag_pos (T := T) (A := A) (F := F) i).ne'
      have hv_eq : v = ((trainingMatrix T A i i)⁻¹ * ∑ c, trainingMatrix T A i c * v c) •
          (Pi.single i 1 : Fin n → ℝ) := by
        calc v = (trainingMatrix T A i i)⁻¹ • (trainingMatrix T A i i • v) := by
              rw [inv_smul_smul₀ ha]
          _ = (trainingMatrix T A i i)⁻¹ •
              ((∑ c, trainingMatrix T A i c * v c) • Pi.single i 1) := by rw [← hv]
          _ = _ := by rw [smul_smul]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact coeff_block_mulVec_single_self (T := T) (A := A) (F := F) i
  have hne : (Pi.single i 1 : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 i; simp at this
  rw [hspan, finrank_span_singleton hne]

/-- The `0`-eigenspace (kernel) of `A(T_i)` has dimension `n - 1`. -/
theorem finrank_eigenspace_coeff_zero {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    Module.finrank ℝ (Module.End.eigenspace (A (T i.succ)).toLin' 0) = n - 1 := by
  rw [Module.End.eigenspace_zero]
  have hrange : LinearMap.range (A (T i.succ)).toLin' = ℝ ∙ (Pi.single i 1 : Fin n → ℝ) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Matrix.toLin'_apply, coeff_block_mulVec (T := T) (A := A) (F := F) i]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(trainingMatrix T A i i)⁻¹ • Pi.single i 1, ?_⟩
      rw [map_smul, Matrix.toLin'_apply,
        coeff_block_mulVec_single_self (T := T) (A := A) (F := F) i,
        inv_smul_smul₀ (trainingMatrix_diag_pos (T := T) (A := A) (F := F) i).ne']
  have hne : (Pi.single i 1 : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 i; simp at this
  have hrk : Module.finrank ℝ (LinearMap.range (A (T i.succ)).toLin') = 1 := by
    rw [hrange, finrank_span_singleton hne]
  have hdim := LinearMap.finrank_range_add_finrank_ker (A (T i.succ)).toLin'
  rw [hrk, Module.finrank_fin_fun] at hdim
  omega

/-- The eigenspace of `I - A(T_i)` for eigenvalue `1 - a_{i,i}` has dimension `1`. -/
theorem finrank_eigenspace_one_sub_coeff_diag {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    Module.finrank ℝ
      (Module.End.eigenspace (1 - A (T i.succ)).toLin' (1 - trainingMatrix T A i i)) = 1 := by
  rw [eigenspace_one_sub_coeff_eq, sub_sub_cancel]
  exact finrank_eigenspace_coeff_diag (T := T) (A := A) (F := F) i

/-- The `1`-eigenspace of `I - A(T_i)` has dimension `n - 1`. -/
theorem finrank_eigenspace_one_sub_coeff_one {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    Module.finrank ℝ (Module.End.eigenspace (1 - A (T i.succ)).toLin' 1) = n - 1 := by
  rw [eigenspace_one_sub_coeff_eq, sub_self]
  exact finrank_eigenspace_coeff_zero (T := T) (A := A) (F := F) i

/-- Each block transition matrix `I - A(T_i)` is invertible. -/
theorem isUnit_one_sub_coeff_block {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] (i : Fin n) :
    IsUnit (1 - A (T i.succ)) := by
  have hsq : A (T i.succ) * A (T i.succ) = trainingMatrix T A i i • A (T i.succ) := by
    ext r c
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single i]
    · rw [coeff_block_apply (T := T) (A := A) (F := F) i r i,
        coeff_block_apply (T := T) (A := A) (F := F) i i c,
        coeff_block_apply (T := T) (A := A) (F := F) i r c]
      by_cases hri : r = i <;> simp [hri]
    · intro k _ hki
      rw [coeff_block_apply (T := T) (A := A) (F := F) i k c]
      simp [hki]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  let c : ℝ := (1 - trainingMatrix T A i i)⁻¹
  have hc : 1 - trainingMatrix T A i i ≠ 0 :=
    (one_sub_trainingMatrix_diag_mem_Ioo (T := T) (A := A) (F := F) i).1.ne'
  have hscalar : c - 1 - c * trainingMatrix T A i i = 0 := by
    have hmul : (1 - trainingMatrix T A i i) * c = 1 := mul_inv_cancel₀ hc
    linear_combination hmul
  refine ⟨⟨1 - A (T i.succ), 1 + c • A (T i.succ), ?_, ?_⟩, rfl⟩
  · simp only [mul_add, sub_mul, mul_one, one_mul, Algebra.mul_smul_comm, hsq]
    ext r j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hscalar * A (T i.succ) r j
  · simp only [add_mul, mul_sub, mul_one, one_mul, Algebra.smul_mul_assoc, hsq, smul_smul]
    ext r j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hscalar * A (T i.succ) r j

private lemma periodic_coeff_add_mul {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    A (t + m * T (Fin.last n)) = A t := by
  have hdt := ‹IsDiscriminationTraining T A F›
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : t + (m + 1) * T (Fin.last n) = (t + m * T (Fin.last n)) + T (Fin.last n) := by
      ring
    rw [hadd, hdt.periodic_coeff (t + m * T (Fin.last n)) (by omega), ih]

private lemma periodic_forcing_add_mul {n : ℕ} {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    F (t + m * T (Fin.last n)) = F t := by
  have hdt := ‹IsDiscriminationTraining T A F›
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : t + (m + 1) * T (Fin.last n) = (t + m * T (Fin.last n)) + T (Fin.last n) := by
      ring
    rw [hadd, hdt.periodic_forcing (t + m * T (Fin.last n)) (by omega), ih]

/-- Every one-step transition matrix `I - A(t)` for `t ≥ 1` is invertible. -/
theorem isUnit_one_sub_coeff {n : ℕ} {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] {t : ℕ} (ht : 1 ≤ t) :
    IsUnit (1 - A t) := by
  have hdt := ‹IsDiscriminationTraining T A F›
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (1 - A t) (1 : Matrix (Fin 0) (Fin 0) ℝ)]
    exact isUnit_one
  · have h0lt : (0 : Fin (n + 1)) < Fin.last n := Fin.lt_def.mpr (by simpa using hn)
    have hP : 0 < T (Fin.last n) := by
      have := hdt.strictMono_time h0lt; have := hdt.zero_eq; omega
    let r : ℕ := (t - 1) % T (Fin.last n) + 1
    let q : ℕ := (t - 1) / T (Fin.last n)
    have ht_eq : t = r + q * T (Fin.last n) := by
      dsimp only [r, q]
      have := Nat.mod_add_div' (t - 1) (T (Fin.last n))
      omega
    have hr_mem : r ∈ Set.Icc 1 (T (Fin.last n)) := by
      have := Nat.mod_lt (t - 1) hP; exact ⟨by omega, by omega⟩
    obtain ⟨i, hi⟩ := exists_mem_block_Icc hdt.zero_eq hdt.strictMono_time hr_mem
    rw [ht_eq, periodic_coeff_add_mul (T := T) (A := A) (F := F) hr_mem.1 q, hdt.const_coeff i r hi]
    exact isUnit_one_sub_coeff_block (T := T) (A := A) (F := F) i

end BlockSpectrum

/-! ### Fundamental matrix and variation of parameters -/

section FundamentalMatrix

variable {n : ℕ}

/-- Right-to-left fundamental matrix `Φ(t) = (I - A(t)) ⋯ (I - A(1))` of the homogeneous linear
difference equation, with `Φ(0) = I`. -/
def fundamentalMatrix (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | t + 1 => (1 - A (t + 1)) * fundamentalMatrix A t

@[simp]
lemma fundamentalMatrix_zero (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    fundamentalMatrix A 0 = 1 := rfl

@[simp]
lemma fundamentalMatrix_succ (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    fundamentalMatrix A (t + 1) = (1 - A (t + 1)) * fundamentalMatrix A t := rfl

/-- Representation of `fundamentalMatrix A t` as the right-to-left product
`∏_{s=1}^t (I - A(s))`. -/
theorem fundamentalMatrix_eq_reverse_prod (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    fundamentalMatrix A t = (((List.Ico 1 (t + 1)).reverse).map fun s ↦ 1 - A s).prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [fundamentalMatrix_succ, ih, List.Ico.succ_top (Nat.le_add_left 1 t)]
    simp

/-- Under `IsDiscriminationTraining`, the fundamental matrix `Φ(t)` is invertible for every
`t : ℕ`. -/
theorem isUnit_fundamentalMatrix {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F] (t : ℕ) :
    IsUnit (fundamentalMatrix A t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [fundamentalMatrix_succ]
    exact (isUnit_one_sub_coeff (T := T) (A := A) (F := F) (Nat.le_add_left 1 t)).mul ih

/-- Variation-of-parameters formula `w(t) = Φ(t) w(0) + Φ(t) ∑_{s=1}^t Φ(s)⁻¹ F(s)` for any
solution `w` of the linear difference equation. -/
theorem solution_eq_variation_of_parameters {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)} [IsDiscriminationTraining T A F]
    {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) (t : ℕ) :
    w t = fundamentalMatrix A t *ᵥ w 0 +
      fundamentalMatrix A t *ᵥ ∑ s ∈ Finset.Icc 1 t, (fundamentalMatrix A s)⁻¹ *ᵥ F s := by
  have hsucc := (isLinearDiffSolution_iff_succ A F w).mp hw
  induction t with
  | zero => simp
  | succ t ih =>
    have hdet : IsUnit (fundamentalMatrix A (t + 1)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_fundamentalMatrix (T := T) (A := A) (F := F) (t + 1))
    rw [hsucc t, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← fundamentalMatrix_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t), Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, add_assoc]

end FundamentalMatrix

/-! ### Monodromy matrix and autonomous reduction at multiples of the period -/

section Monodromy

variable {n : ℕ}

/-- Suffix right-to-left product `∏_{i=k+1}^n (I - A(T_i))^{L_i}` over blocks `k ≤ i < n`
(`0`-indexed). -/
def monodromySuffix (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (((List.finRange n).drop k).reverse.map fun i ↦ (1 - A (T i.succ)) ^ blockLength T i).prod

lemma monodromySuffix_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    monodromySuffix T A k =
      (((List.finRange n).drop k).reverse.map fun i ↦ (1 - A (T i.succ)) ^ blockLength T i).prod :=
  rfl

/-- Monodromy matrix `M = ∏_{i=1}^n (I - A(T_i))^{L_i}` over one full discrimination-training
period. -/
def monodromyMatrix (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  monodromySuffix T A 0

lemma monodromyMatrix_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    monodromyMatrix T A = monodromySuffix T A 0 := rfl

/-- For `n ≤ k`, the empty monodromy suffix product equals `1`. -/
lemma monodromySuffix_of_ge (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : n ≤ k) :
    monodromySuffix T A k = 1 := by
  rw [monodromySuffix_def, List.drop_eq_nil_of_le (by simpa using hk)]
  simp

/-- Right-to-left step factorization `monodromySuffix T A i = monodromySuffix T A (i + 1) *
(I - A(T_i))^{L_i}` for `i : Fin n`. -/
lemma monodromySuffix_step (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    monodromySuffix T A i.val =
      monodromySuffix T A (i.val + 1) * (1 - A (T i.succ)) ^ blockLength T i := by
  have hlt : i.val < (List.finRange n).length := by simp
  have hdrop : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons hlt]; simp
  rw [monodromySuffix_def, monodromySuffix_def, hdrop]
  simp

/-- Autonomous block forcing vector `b = ∑_{l=1}^n f_l r_l (∏_{i=l+1}^n (I - A_i)^{L_i}) e_l`. -/
noncomputable def blockForcingVector (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (F : ℕ → (Fin n → ℝ)) : Fin n → ℝ :=
  ∑ l : Fin n,
    (trainingVector T F l * blockGeomSum T A l) • (monodromySuffix T A (l.val + 1) *ᵥ Pi.single l 1)

lemma blockForcingVector_def (T : Fin (n + 1) → ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (F : ℕ → (Fin n → ℝ)) :
    blockForcingVector T A F =
      ∑ l : Fin n, (trainingVector T F l * blockGeomSum T A l) •
        (monodromySuffix T A (l.val + 1) *ᵥ Pi.single l 1) := rfl

private lemma fundamentalMatrix_add_const (A : ℕ → Matrix (Fin n) (Fin n) ℝ) {t₀ L : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ s ∈ Set.Icc (t₀ + 1) (t₀ + L), A s = B) :
    fundamentalMatrix A (t₀ + L) = (1 - B) ^ L * fundamentalMatrix A t₀ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprev : ∀ s ∈ Set.Icc (t₀ + 1) (t₀ + L), A s = B := by
      intro s hs
      exact hA s ⟨hs.1, by have := hs.2; omega⟩
    have htop : A (t₀ + L + 1) = B := hA (t₀ + L + 1) ⟨by omega, by omega⟩
    rw [← Nat.add_assoc t₀ L 1, fundamentalMatrix_succ, htop, ih hprev,
      ← Matrix.mul_assoc, ← pow_succ']

/-- The monodromy matrix `M = ∏_{i=1}^n (I - A(T_i))^{L_i}` equals the fundamental matrix evaluated
at the full period `T_n`. -/
theorem monodromyMatrix_eq_fundamentalMatrix {T : Fin (n + 1) → ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
    [IsDiscriminationTraining T A F] :
    monodromyMatrix T A = fundamentalMatrix A (T (Fin.last n)) := by
  have hdt := ‹IsDiscriminationTraining T A F›
  suffices h : ∀ (k : ℕ) (hk : k ≤ n),
      monodromyMatrix T A =
        monodromySuffix T A k * fundamentalMatrix A (T ⟨k, Nat.lt_succ_of_le hk⟩) by
    have hn := h n le_rfl
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hn, monodromySuffix_of_ge T A le_rfl, Matrix.one_mul, hlast]
  intro k hk
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, hdt.zero_eq, fundamentalMatrix_zero, Matrix.mul_one, monodromyMatrix_def]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have hcast : i.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
    have hsucc : i.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    have hle : T i.castSucc ≤ T i.succ :=
      (hdt.strictMono_time (Fin.castSucc_lt_succ (i := i))).le
    have hadd : T i.succ = T i.castSucc + blockLength T i := by rw [blockLength_def]; omega
    have hconst : ∀ s ∈ Set.Icc (T i.castSucc + 1) (T i.castSucc + blockLength T i),
        A s = A (T i.succ) := by
      intro s hs; rw [← hadd] at hs; exact hdt.const_coeff i s hs
    rw [ih (Nat.le_of_succ_le hk), ← hcast, ← hsucc, monodromySuffix_step T A i,
      Matrix.mul_assoc, ← fundamentalMatrix_add_const A hconst, ← hadd]

section AutonomousRecurrence

variable {T : Fin (n + 1) → ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {F : ℕ → (Fin n → ℝ)}
  [IsDiscriminationTraining T A F]

private lemma solution_block_step {u : ℕ → (Fin n → ℝ)} (hu : IsLinearDiffSolution A F u)
    (i : Fin n) :
    u (T i.succ) = ((1 - A (T i.succ)) ^ blockLength T i) *ᵥ u (T i.castSucc) +
      (trainingVector T F i * blockGeomSum T A i) • Pi.single i 1 := by
  have hdt := ‹IsDiscriminationTraining T A F›
  have hsucc := (isLinearDiffSolution_iff_succ A F u).mp hu
  have hle : T i.castSucc ≤ T i.succ := (hdt.strictMono_time (Fin.castSucc_lt_succ (i := i))).le
  have hadd : T i.succ = T i.castSucc + blockLength T i := by rw [blockLength_def]; omega
  have hstep : ∀ (r : ℕ), r ≤ blockLength T i →
      u (T i.castSucc + r) = ((1 - A (T i.succ)) ^ r) *ᵥ u (T i.castSucc) +
        (∑ s ∈ Finset.range r, (trainingVector T F i * (1 - trainingMatrix T A i i) ^ s) •
          (Pi.single i 1 : Fin n → ℝ)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hmem : T i.castSucc + r + 1 ∈ Set.Icc (T i.castSucc + 1) (T i.succ) :=
        ⟨by omega, by omega⟩
      have hA : A (T i.castSucc + r + 1) = A (T i.succ) := hdt.const_coeff i _ hmem
      have hF : F (T i.castSucc + r + 1) = trainingVector T F i • Pi.single i 1 := by
        rw [hdt.const_forcing i _ hmem, forcing_block_eq_smul_single (T := T) (A := A) (F := F) i]
      rw [← Nat.add_assoc, hsucc (T i.castSucc + r), hA, hF, ih (Nat.le_of_succ_le hr),
        Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
        Finset.sum_range_succ']
      simp only [pow_zero, mul_one, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mulVec_smul,
        one_sub_coeff_block_mulVec_single_self (T := T) (A := A) (F := F) i, smul_smul, pow_succ',
        ← mul_assoc, mul_right_comm (trainingVector T F i)]
  have hu_succ : u (T i.succ) = u (T i.castSucc + blockLength T i) := congr_arg u hadd
  rw [hu_succ, hstep (blockLength T i) le_rfl,
    blockGeomSum_eq_sum_range (T := T) (A := A) (F := F) i, Finset.mul_sum, Finset.sum_smul]

private lemma solution_one_period {u : ℕ → (Fin n → ℝ)} (hu : IsLinearDiffSolution A F u) :
    u (T (Fin.last n)) = monodromyMatrix T A *ᵥ u 0 + blockForcingVector T A F := by
  have hdt := ‹IsDiscriminationTraining T A F›
  let term : Fin n → (Fin n → ℝ) := fun l ↦
    (trainingVector T F l * blockGeomSum T A l) • (monodromySuffix T A (l.val + 1) *ᵥ Pi.single l 1)
  suffices h : ∀ (k : ℕ) (hk : k ≤ n),
      monodromyMatrix T A *ᵥ u 0 + blockForcingVector T A F =
        monodromySuffix T A k *ᵥ u (T ⟨k, Nat.lt_succ_of_le hk⟩) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ k ≤ l.val), term l by
    have hn := h n le_rfl
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    have hempty : Finset.univ.filter (fun l : Fin n ↦ n ≤ l.val) = ∅ := by
      ext l; simp [Nat.not_le.mpr l.isLt]
    rw [monodromySuffix_of_ge T A le_rfl, Matrix.one_mulVec, hlast, hempty, Finset.sum_empty,
      add_zero] at hn
    exact hn.symm
  intro k hk
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    have huniv : Finset.univ.filter (fun l : Fin n ↦ 0 ≤ l.val) = Finset.univ := by ext l; simp
    rw [h0, hdt.zero_eq, ← monodromyMatrix_def, huniv, blockForcingVector_def]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have hcast : i.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
    have hsucc : i.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    have hfilter : Finset.univ.filter (fun l : Fin n ↦ k ≤ l.val) =
        insert i (Finset.univ.filter (fun l : Fin n ↦ k + 1 ≤ l.val)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      change k ≤ l.val ↔ l.val = k ∨ k + 1 ≤ l.val
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun l : Fin n ↦ k + 1 ≤ l.val) := by simp [i]
    rw [ih (Nat.le_of_succ_le hk), ← hcast, ← hsucc, hfilter, Finset.sum_insert hnotmem]
    have hstep := solution_block_step (T := T) (A := A) (F := F) hu i
    have hmul : monodromySuffix T A (k + 1) *ᵥ u (T i.succ) =
        monodromySuffix T A k *ᵥ u (T i.castSucc) + term i := by
      rw [hstep, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      have hi_val : i.val = k := rfl
      rw [← hi_val, ← monodromySuffix_step T A i]
    rw [← add_assoc, ← hmul]

/-- One-period autonomous step `w((m + 1) T_n) = M w(m T_n) + b` for any solution `w` of the
periodic linear difference equation. -/
theorem solution_period_succ {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) (m : ℕ) :
    w ((m + 1) * T (Fin.last n)) =
      monodromyMatrix T A *ᵥ w (m * T (Fin.last n)) + blockForcingVector T A F := by
  let u : ℕ → (Fin n → ℝ) := fun t ↦ w (t + m * T (Fin.last n))
  have hu : IsLinearDiffSolution A F u := by
    rw [isLinearDiffSolution_iff_succ]
    intro t
    have hsucc := (isLinearDiffSolution_iff_succ A F w).mp hw (t + m * T (Fin.last n))
    have ht1 : (t + 1) + m * T (Fin.last n) = (t + m * T (Fin.last n)) + 1 := by ring
    simp only [u, ht1]
    rw [hsucc, ← ht1, periodic_coeff_add_mul (T := T) (A := A) (F := F) (Nat.le_add_left 1 t) m,
      periodic_forcing_add_mul (T := T) (A := A) (F := F) (Nat.le_add_left 1 t) m]
  have hperiod := solution_one_period (T := T) (A := A) (F := F) hu
  have hm : T (Fin.last n) + m * T (Fin.last n) = (m + 1) * T (Fin.last n) := by ring
  simpa [u, hm] using hperiod

/-- Autonomous recurrence `w(m T_n) = M w((m - 1) T_n) + b` for `1 ≤ m`. -/
theorem solution_period_sub_one {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w)
    {m : ℕ} (hm : 1 ≤ m) :
    w (m * T (Fin.last n)) =
      monodromyMatrix T A *ᵥ w ((m - 1) * T (Fin.last n)) + blockForcingVector T A F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using solution_period_succ (T := T) (A := A) (F := F) hw k

/-- Explicit formula `w(m T_n) = M^m w(0) + ∑_{s=0}^{m-1} M^s b` at integer multiples of the
training period. -/
theorem solution_period_mul {w : ℕ → (Fin n → ℝ)} (hw : IsLinearDiffSolution A F w) (m : ℕ) :
    w (m * T (Fin.last n)) =
      (monodromyMatrix T A ^ m) *ᵥ w 0 +
        ∑ s ∈ Finset.range m, (monodromyMatrix T A ^ s) *ᵥ blockForcingVector T A F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [solution_period_succ (T := T) (A := A) (F := F) hw m, ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mulVec, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← pow_succ']

end AutonomousRecurrence

end Monodromy

end Papers.arxiv_2601_07113
