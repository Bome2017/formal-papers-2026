module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröeder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Multi-Criteria Inverse Robustness in Radiotherapy Planning Using
   Semidefinite Programming", arXiv:2601.17750 (v1), https://arxiv.org/abs/2601.17750. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Matrices, Rohn's Solvability Theorems, and Inverse-Robust QCQP

This module formalizes under standard Lean axioms the interval-matrix uncertainty calculus,
Rohn's strong solvability and linear characterization theorems, and the inverse-robust
multi-criteria quadratically constrained quadratic program (QCQP) together with its fixed-level
robustness linear program (LP) slices from `arXiv:2601.17750v1`:

- **Interval matrices and interval vectors**: componentwise matrix order intervals
  `intervalMatrix A_lo A_hi` and vector intervals `intervalVec b_lo b_hi`, together with center and
  offset decompositions `centerMatrix`, `offsetMatrix`, `centerVec`, and `offsetVec`, nonemptiness
  criteria, convexity, and entrywise absolute-deviation characterizations.
- **Strong solvability and strong solutions**: scenario-wise solvability `IsStronglySolvable`
  (requiring each realization `(A, b)` to admit its own solution `x`) versus universal feasibility
  `IsStrongSolution` (requiring a single `x` to satisfy `A *ᵥ x ≤ b` across all realizations).
- **Rohn's linear characterization of strong solutions**: componentwise positive and negative parts
  `vecPos` and `vecNeg` (`x = vecPos x - vecNeg x`, `|x| = vecPos x + vecNeg x`), and the three-way
  equivalence between `IsStrongSolution A_lo A_hi b_lo b_hi x`, the center-offset inequality
  `centerMatrix A_lo A_hi *ᵥ x - centerVec b_lo b_hi ≤ -(offsetMatrix A_lo A_hi *ᵥ |x|) -
  offsetVec b_lo b_hi`, the canonical split inequality
  `A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x ≤ b_lo`, and the existential nonnegative split system
  `x = xPos - xNeg` with `0 ≤ xPos`, `0 ≤ xNeg`, and `A_hi *ᵥ xPos - A_lo *ᵥ xNeg ≤ b_lo`.
- **Rohn's strong solvability theorem via Farkas duality**: unconditional proof of
  `exists_isStrongSolution_of_isStronglySolvable` on finite-dimensional coordinate spaces
  (`IsStronglySolvable A_lo A_hi b_lo b_hi → ∃ x, IsStrongSolution A_lo A_hi b_lo b_hi x`),
  constructing an explicit rank-interpolated realization `A ∈ intervalMatrix A_lo A_hi` with
  `Aᵀ *ᵥ y = 0` from any infeasible dual certificate of the split linear system.
- **Inverse-robust QCQP and robustness-level-`r` LP slices**: scaled bounds `upperMatR`,
  `lowerMatR`, `upperVecR`, `lowerVecR`, product uncertainty sets `uncertaintySet`,
  `scaledUncertaintySet`, and `scaledUncertaintyFamily`, semi-infinite constraint reduction at
  level `r ≥ 0`, the full multi-criteria inverse-robust QCQP (`irQCQPFeasibleSet`, `irQCQPObj`),
  the associated robustness-level-`r` multi-criteria LP (`robLPFeasibleSet`,
  `robLPUnboundedFeasibleSet`, `robLPObj`), exact fixed-`r` slice equivalence, convexity of LP
  slices, and antitonicity of feasible sets in `r`.
- **Two-dimensional `Fin 2` benchmarks**: concrete `2 × 2` interval linear systems witnessing both
  strong solvability with an explicit strong solution and failure of strong solvability via
  conflicting scenario inequalities.

## Main declarations

- `Papers.arxiv_2601_17750.intervalMatrix`, `Papers.arxiv_2601_17750.centerMatrix`,
  `Papers.arxiv_2601_17750.offsetMatrix`, `Papers.arxiv_2601_17750.intervalVec`,
  `Papers.arxiv_2601_17750.centerVec`, `Papers.arxiv_2601_17750.offsetVec`,
  `Papers.arxiv_2601_17750.mem_intervalMatrix_iff_abs_sub_le`.
- `Papers.arxiv_2601_17750.IsStronglySolvable`, `Papers.arxiv_2601_17750.IsStrongSolution`,
  `Papers.arxiv_2601_17750.IsStrongSolution.isStronglySolvable`.
- `Papers.arxiv_2601_17750.vecPos`, `Papers.arxiv_2601_17750.vecNeg`,
  `Papers.arxiv_2601_17750.isStrongSolution_iff_center_offset`,
  `Papers.arxiv_2601_17750.isStrongSolution_iff_vecPos_vecNeg`,
  `Papers.arxiv_2601_17750.isStrongSolution_iff_exists_split`.
- `Papers.arxiv_2601_17750.exists_isStrongSolution_of_isStronglySolvable`.
- `Papers.arxiv_2601_17750.upperMatR`, `Papers.arxiv_2601_17750.lowerMatR`,
  `Papers.arxiv_2601_17750.upperVecR`, `Papers.arxiv_2601_17750.lowerVecR`,
  `Papers.arxiv_2601_17750.uncertaintySet`, `Papers.arxiv_2601_17750.scaledUncertaintySet`,
  `Papers.arxiv_2601_17750.scaledUncertaintyFamily`,
  `Papers.arxiv_2601_17750.forall_mem_scaledUncertaintySet_mulVec_le_iff`.
- `Papers.arxiv_2601_17750.irQCQPFeasibleSet`, `Papers.arxiv_2601_17750.irQCQPObj`,
  `Papers.arxiv_2601_17750.robLPFeasibleSet`,
  `Papers.arxiv_2601_17750.robLPUnboundedFeasibleSet`,
  `Papers.arxiv_2601_17750.robLPObj`,
  `Papers.arxiv_2601_17750.mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet`,
  `Papers.arxiv_2601_17750.robLPFeasibleSet_anti`,
  `Papers.arxiv_2601_17750.robLPUnboundedFeasibleSet_anti`.

## Source correspondence

Anchored to `IntervalMatricesInRadiotherapyPlanning.tex`
(`arXiv:2601.17750v1`, `\subsection{Interval Matrices}`, `\label{intmat}`):

- Interval matrices and interval vectors: `intervalMatrix`, `centerMatrix`, `offsetMatrix`,
  `intervalVec`, `centerVec`, `offsetVec`, `centerMatrix_add_offsetMatrix`,
  `centerMatrix_sub_offsetMatrix`, `intervalMatrix_nonempty_iff`,
  `mem_intervalMatrix_iff_abs_sub_le`.
- Strong solvability and strong solutions: `IsStronglySolvable`, `IsStrongSolution`,
  `IsStrongSolution.isStronglySolvable`.
- Rohn's strong solvability theorem: `exists_isStrongSolution_of_isStronglySolvable`,
  `isStronglySolvable_iff_exists_isStrongSolution`.
- Rohn's linear characterization theorem (`\label{IntMatLinear}`, `\eqref{eq:rohn2}`,
  `\eqref{eq:rohn3}`, `\eqref{eq:rohn3a}`): `vecPos`, `vecNeg`,
  `isStrongSolution_iff_center_offset`, `isStrongSolution_iff_vecPos_vecNeg`,
  `isStrongSolution_iff_exists_split`.
- Inverse-robust uncertainty sets and semi-infinite reduction
  (`\eqref{eq:invrobsetupbegin}`–`\eqref{eq:invrobsetupend}`): `uncertaintySet`,
  `scaledUncertaintySet`, `scaledUncertaintyFamily`, `upperMatR`, `lowerMatR`, `upperVecR`,
  `lowerVecR`, `forall_mem_scaledUncertaintySet_mulVec_le_iff`.
- Multi-criteria inverse-robust QCQP (`\label{eq:myqcqp}`, `\eqref{eq:myqcqpcon}`,
  `\eqref{eq:myqcqpcon2}`) and associated robustness-level-`r` multi-criteria LP:
  `irQCQPFeasibleSet`, `irQCQPObj`, `robLPFeasibleSet`, `robLPUnboundedFeasibleSet`, `robLPObj`,
  `mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet`, `robLPFeasibleSet_anti`,
  `robLPUnboundedFeasibleSet_anti`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open Matrix

/-! ### Scoped entrywise partial order on rectangular matrices -/

/-- Entrywise partial order on rectangular matrices `Matrix m n α` (`A ≤ B ↔ ∀ i j, A i j ≤ B i j`),
scoped to `Papers.arxiv_2601_17750` so it does not collide globally with the Loewner partial
order on square matrices. -/
scoped instance matrixEntrywisePartialOrder {m n α : Type*} [PartialOrder α] :
    PartialOrder (Matrix m n α) :=
  fast_instance% Pi.partialOrder

/-- Entrywise characterization of `A ≤ B` on `Matrix m n α`. -/
@[simp, grind =]
theorem matrix_le_iff {m n α : Type*} [PartialOrder α] {A B : Matrix m n α} :
    A ≤ B ↔ ∀ i j, A i j ≤ B i j :=
  Iff.rfl

/-! ### Interval matrices and interval vectors -/

section IntervalDefs

/-- An interval matrix `[A_lo, A_hi]` is the set of all real `m × n` matrices `A` satisfying the
componentwise bounds `A_lo ≤ A` and `A ≤ A_hi`. -/
def intervalMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {A | A_lo ≤ A ∧ A ≤ A_hi}

/-- Definitional equality for `intervalMatrix`. -/
theorem intervalMatrix_def {m n : Type*} (A_lo A_hi : Matrix m n ℝ) :
    intervalMatrix A_lo A_hi = {A | A_lo ≤ A ∧ A ≤ A_hi} :=
  rfl

/-- Membership in `intervalMatrix A_lo A_hi` holds iff `A_lo ≤ A` and `A ≤ A_hi` componentwise. -/
@[simp, grind =]
theorem mem_intervalMatrix_iff {m n : Type*} {A_lo A_hi A : Matrix m n ℝ} :
    A ∈ intervalMatrix A_lo A_hi ↔ A_lo ≤ A ∧ A ≤ A_hi :=
  Iff.rfl

/-- The center matrix `A_c = (1 / 2) • (A_hi + A_lo)` of an interval matrix `[A_lo, A_hi]`. -/
noncomputable def centerMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ) : Matrix m n ℝ :=
  (2⁻¹ : ℝ) • (A_hi + A_lo)

/-- Definitional equality for `centerMatrix`. -/
theorem centerMatrix_def {m n : Type*} (A_lo A_hi : Matrix m n ℝ) :
    centerMatrix A_lo A_hi = (2⁻¹ : ℝ) • (A_hi + A_lo) :=
  rfl

/-- Entrywise evaluation of `centerMatrix`. -/
@[simp, grind =]
theorem centerMatrix_apply {m n : Type*} (A_lo A_hi : Matrix m n ℝ) (i : m) (j : n) :
    centerMatrix A_lo A_hi i j = 2⁻¹ * (A_hi i j + A_lo i j) :=
  rfl

/-- The offset (radius) matrix `A_δ = (1 / 2) • (A_hi - A_lo)` of an interval matrix
`[A_lo, A_hi]`. -/
noncomputable def offsetMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ) : Matrix m n ℝ :=
  (2⁻¹ : ℝ) • (A_hi - A_lo)

/-- Definitional equality for `offsetMatrix`. -/
theorem offsetMatrix_def {m n : Type*} (A_lo A_hi : Matrix m n ℝ) :
    offsetMatrix A_lo A_hi = (2⁻¹ : ℝ) • (A_hi - A_lo) :=
  rfl

/-- Entrywise evaluation of `offsetMatrix`. -/
@[simp, grind =]
theorem offsetMatrix_apply {m n : Type*} (A_lo A_hi : Matrix m n ℝ) (i : m) (j : n) :
    offsetMatrix A_lo A_hi i j = 2⁻¹ * (A_hi i j - A_lo i j) :=
  rfl

/-- An interval vector `[b_lo, b_hi]` is the set of all real vectors `b : m → ℝ` satisfying the
componentwise bounds `b_lo ≤ b` and `b ≤ b_hi`. -/
def intervalVec {m : Type*} (b_lo b_hi : m → ℝ) : Set (m → ℝ) :=
  {b | b_lo ≤ b ∧ b ≤ b_hi}

/-- Definitional equality for `intervalVec`. -/
theorem intervalVec_def {m : Type*} (b_lo b_hi : m → ℝ) :
    intervalVec b_lo b_hi = {b | b_lo ≤ b ∧ b ≤ b_hi} :=
  rfl

/-- Membership in `intervalVec b_lo b_hi` holds iff `b_lo ≤ b` and `b ≤ b_hi` componentwise. -/
@[simp, grind =]
theorem mem_intervalVec_iff {m : Type*} {b_lo b_hi b : m → ℝ} :
    b ∈ intervalVec b_lo b_hi ↔ b_lo ≤ b ∧ b ≤ b_hi :=
  Iff.rfl

/-- The center vector `b_c = (1 / 2) • (b_hi + b_lo)` of an interval vector `[b_lo, b_hi]`. -/
noncomputable def centerVec {m : Type*} (b_lo b_hi : m → ℝ) : m → ℝ :=
  (2⁻¹ : ℝ) • (b_hi + b_lo)

/-- Definitional equality for `centerVec`. -/
theorem centerVec_def {m : Type*} (b_lo b_hi : m → ℝ) :
    centerVec b_lo b_hi = (2⁻¹ : ℝ) • (b_hi + b_lo) :=
  rfl

/-- Coordinatewise evaluation of `centerVec`. -/
@[simp, grind =]
theorem centerVec_apply {m : Type*} (b_lo b_hi : m → ℝ) (i : m) :
    centerVec b_lo b_hi i = 2⁻¹ * (b_hi i + b_lo i) :=
  rfl

/-- The offset (radius) vector `b_δ = (1 / 2) • (b_hi - b_lo)` of an interval vector
`[b_lo, b_hi]`. -/
noncomputable def offsetVec {m : Type*} (b_lo b_hi : m → ℝ) : m → ℝ :=
  (2⁻¹ : ℝ) • (b_hi - b_lo)

/-- Definitional equality for `offsetVec`. -/
theorem offsetVec_def {m : Type*} (b_lo b_hi : m → ℝ) :
    offsetVec b_lo b_hi = (2⁻¹ : ℝ) • (b_hi - b_lo) :=
  rfl

/-- Coordinatewise evaluation of `offsetVec`. -/
@[simp, grind =]
theorem offsetVec_apply {m : Type*} (b_lo b_hi : m → ℝ) (i : m) :
    offsetVec b_lo b_hi i = 2⁻¹ * (b_hi i - b_lo i) :=
  rfl

/-- Adding `centerMatrix` and `offsetMatrix` recovers the upper bound `A_hi`. -/
@[simp]
theorem centerMatrix_add_offsetMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ) :
    centerMatrix A_lo A_hi + offsetMatrix A_lo A_hi = A_hi := by
  ext i j
  simp only [Matrix.add_apply, centerMatrix_apply, offsetMatrix_apply]
  ring

/-- Subtracting `offsetMatrix` from `centerMatrix` recovers the lower bound `A_lo`. -/
@[simp]
theorem centerMatrix_sub_offsetMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ) :
    centerMatrix A_lo A_hi - offsetMatrix A_lo A_hi = A_lo := by
  ext i j
  simp only [Matrix.sub_apply, centerMatrix_apply, offsetMatrix_apply]
  ring

/-- Adding `centerVec` and `offsetVec` recovers the upper bound `b_hi`. -/
@[simp]
theorem centerVec_add_offsetVec {m : Type*} (b_lo b_hi : m → ℝ) :
    centerVec b_lo b_hi + offsetVec b_lo b_hi = b_hi := by
  ext i
  simp only [Pi.add_apply, centerVec_apply, offsetVec_apply]
  ring

/-- Subtracting `offsetVec` from `centerVec` recovers the lower bound `b_lo`. -/
@[simp]
theorem centerVec_sub_offsetVec {m : Type*} (b_lo b_hi : m → ℝ) :
    centerVec b_lo b_hi - offsetVec b_lo b_hi = b_lo := by
  ext i
  simp only [Pi.sub_apply, centerVec_apply, offsetVec_apply]
  ring

/-- The offset matrix `offsetMatrix A_lo A_hi` is entrywise nonnegative iff `A_lo ≤ A_hi`. -/
theorem offsetMatrix_nonneg_iff {m n : Type*} {A_lo A_hi : Matrix m n ℝ} :
    0 ≤ offsetMatrix A_lo A_hi ↔ A_lo ≤ A_hi := by
  simp only [matrix_le_iff, Matrix.zero_apply, offsetMatrix_apply]
  exact forall₂_congr fun i j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The offset vector `offsetVec b_lo b_hi` is coordinatewise nonnegative iff `b_lo ≤ b_hi`. -/
@[simp]
theorem offsetVec_nonneg_iff {m : Type*} {b_lo b_hi : m → ℝ} :
    0 ≤ offsetVec b_lo b_hi ↔ b_lo ≤ b_hi := by
  simp only [Pi.le_def, Pi.zero_apply, offsetVec_apply]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- An interval matrix `intervalMatrix A_lo A_hi` is nonempty iff `A_lo ≤ A_hi`. -/
@[simp]
theorem intervalMatrix_nonempty_iff {m n : Type*} {A_lo A_hi : Matrix m n ℝ} :
    (intervalMatrix A_lo A_hi).Nonempty ↔ A_lo ≤ A_hi :=
  ⟨fun ⟨_, hlo, hhi⟩ ↦ hlo.trans hhi, fun h ↦ ⟨A_lo, le_rfl, h⟩⟩

/-- An interval vector `intervalVec b_lo b_hi` is nonempty iff `b_lo ≤ b_hi`. -/
@[simp]
theorem intervalVec_nonempty_iff {m : Type*} {b_lo b_hi : m → ℝ} :
    (intervalVec b_lo b_hi).Nonempty ↔ b_lo ≤ b_hi :=
  ⟨fun ⟨_, hlo, hhi⟩ ↦ hlo.trans hhi, fun h ↦ ⟨b_lo, le_rfl, h⟩⟩

/-- When `A_lo ≤ A_hi`, the center matrix belongs to `intervalMatrix A_lo A_hi`. -/
theorem centerMatrix_mem_intervalMatrix {m n : Type*} {A_lo A_hi : Matrix m n ℝ}
    (hA : A_lo ≤ A_hi) : centerMatrix A_lo A_hi ∈ intervalMatrix A_lo A_hi := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    · have hij := hA i j
      simp only [centerMatrix_apply]
      linarith

/-- When `b_lo ≤ b_hi`, the center vector belongs to `intervalVec b_lo b_hi`. -/
theorem centerVec_mem_intervalVec {m : Type*} {b_lo b_hi : m → ℝ} (hb : b_lo ≤ b_hi) :
    centerVec b_lo b_hi ∈ intervalVec b_lo b_hi := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · have hi := hb i
      simp only [centerVec_apply]
      linarith

/-- Both endpoint matrices `A_lo` and `A_hi` belong to `intervalMatrix A_lo A_hi` whenever
`A_lo ≤ A_hi`. -/
theorem endpoints_mem_intervalMatrix {m n : Type*} {A_lo A_hi : Matrix m n ℝ}
    (hA : A_lo ≤ A_hi) :
    A_lo ∈ intervalMatrix A_lo A_hi ∧ A_hi ∈ intervalMatrix A_lo A_hi :=
  ⟨⟨le_rfl, hA⟩, ⟨hA, le_rfl⟩⟩

/-- Both endpoint vectors `b_lo` and `b_hi` belong to `intervalVec b_lo b_hi` whenever
`b_lo ≤ b_hi`. -/
theorem endpoints_mem_intervalVec {m : Type*} {b_lo b_hi : m → ℝ} (hb : b_lo ≤ b_hi) :
    b_lo ∈ intervalVec b_lo b_hi ∧ b_hi ∈ intervalVec b_lo b_hi :=
  ⟨⟨le_rfl, hb⟩, ⟨hb, le_rfl⟩⟩

/-- Entrywise absolute-deviation characterization of `intervalMatrix`: unconditionally for all
`A_lo`, `A_hi`, and `A`, a matrix `A` lies in `intervalMatrix A_lo A_hi` iff
`|A i j - centerMatrix A_lo A_hi i j| ≤ offsetMatrix A_lo A_hi i j` for all `i, j`. -/
theorem mem_intervalMatrix_iff_abs_sub_le {m n : Type*} {A_lo A_hi A : Matrix m n ℝ} :
    A ∈ intervalMatrix A_lo A_hi ↔
      ∀ i j, |A i j - centerMatrix A_lo A_hi i j| ≤ offsetMatrix A_lo A_hi i j := by
  simp only [mem_intervalMatrix_iff, matrix_le_iff, abs_le, centerMatrix_apply,
    offsetMatrix_apply]
  refine ⟨fun ⟨hlo, hhi⟩ i j ↦ ⟨by linarith [hlo i j], by linarith [hhi i j]⟩,
    fun h ↦ ⟨fun i j ↦ by linarith [(h i j).1], fun i j ↦ by linarith [(h i j).2]⟩⟩

/-- Every interval matrix `intervalMatrix A_lo A_hi` is a convex subset of `Matrix m n ℝ`. -/
theorem convex_intervalMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ) :
    Convex ℝ (intervalMatrix A_lo A_hi) := by
  intro A₁ h₁ A₂ h₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hlo1 := mul_le_mul_of_nonneg_left (h₁.1 i j) hc₁
    have hlo2 := mul_le_mul_of_nonneg_left (h₂.1 i j) hc₂
    have hcomb : c₁ * A_lo i j + c₂ * A_lo i j = A_lo i j := by
      linear_combination A_lo i j * hsum
    linarith
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hhi1 := mul_le_mul_of_nonneg_left (h₁.2 i j) hc₁
    have hhi2 := mul_le_mul_of_nonneg_left (h₂.2 i j) hc₂
    have hcomb : c₁ * A_hi i j + c₂ * A_hi i j = A_hi i j := by
      linear_combination A_hi i j * hsum
    linarith

/-- Every interval vector `intervalVec b_lo b_hi` is a convex subset of `m → ℝ`. -/
theorem convex_intervalVec {m : Type*} (b_lo b_hi : m → ℝ) :
    Convex ℝ (intervalVec b_lo b_hi) := by
  intro b₁ h₁ b₂ h₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlo1 := mul_le_mul_of_nonneg_left (h₁.1 i) hc₁
    have hlo2 := mul_le_mul_of_nonneg_left (h₂.1 i) hc₂
    have hcomb : c₁ * b_lo i + c₂ * b_lo i = b_lo i := by linear_combination b_lo i * hsum
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hhi1 := mul_le_mul_of_nonneg_left (h₁.2 i) hc₁
    have hhi2 := mul_le_mul_of_nonneg_left (h₂.2 i) hc₂
    have hcomb : c₁ * b_hi i + c₂ * b_hi i = b_hi i := by linear_combination b_hi i * hsum
    linarith

end IntervalDefs

/-! ### Strong solvability and strong solutions -/

section StrongSolvability

/-- An interval linear inequality system `[A_lo, A_hi] x ≤ [b_lo, b_hi]` is **strongly solvable**
if for every matrix realization `A ∈ intervalMatrix A_lo A_hi` and right-hand side realization
`b ∈ intervalVec b_lo b_hi`, there exists a vector `x : n → ℝ` satisfying `A *ᵥ x ≤ b`. -/
def IsStronglySolvable {m n : Type*} [Fintype n] (A_lo A_hi : Matrix m n ℝ)
    (b_lo b_hi : m → ℝ) : Prop :=
  ∀ A ∈ intervalMatrix A_lo A_hi, ∀ b ∈ intervalVec b_lo b_hi, ∃ x : n → ℝ, A *ᵥ x ≤ b

/-- Definitional equality for `IsStronglySolvable`. -/
theorem isStronglySolvable_def {m n : Type*} [Fintype n] (A_lo A_hi : Matrix m n ℝ)
    (b_lo b_hi : m → ℝ) :
    IsStronglySolvable A_lo A_hi b_lo b_hi =
      (∀ A ∈ intervalMatrix A_lo A_hi, ∀ b ∈ intervalVec b_lo b_hi, ∃ x : n → ℝ, A *ᵥ x ≤ b) :=
  rfl

/-- Unfolding equivalence for `IsStronglySolvable`. -/
@[simp, grind =]
theorem isStronglySolvable_iff {m n : Type*} [Fintype n] {A_lo A_hi : Matrix m n ℝ}
    {b_lo b_hi : m → ℝ} :
    IsStronglySolvable A_lo A_hi b_lo b_hi ↔
      ∀ A ∈ intervalMatrix A_lo A_hi, ∀ b ∈ intervalVec b_lo b_hi, ∃ x : n → ℝ, A *ᵥ x ≤ b :=
  Iff.rfl

/-- A vector `x : n → ℝ` is a **strong solution** of the interval linear inequality system
`[A_lo, A_hi] x ≤ [b_lo, b_hi]` if `A *ᵥ x ≤ b` holds simultaneously for every
`A ∈ intervalMatrix A_lo A_hi` and every `b ∈ intervalVec b_lo b_hi`. -/
def IsStrongSolution {m n : Type*} [Fintype n] (A_lo A_hi : Matrix m n ℝ)
    (b_lo b_hi : m → ℝ) (x : n → ℝ) : Prop :=
  ∀ A ∈ intervalMatrix A_lo A_hi, ∀ b ∈ intervalVec b_lo b_hi, A *ᵥ x ≤ b

/-- Definitional equality for `IsStrongSolution`. -/
theorem isStrongSolution_def {m n : Type*} [Fintype n] (A_lo A_hi : Matrix m n ℝ)
    (b_lo b_hi : m → ℝ) (x : n → ℝ) :
    IsStrongSolution A_lo A_hi b_lo b_hi x =
      (∀ A ∈ intervalMatrix A_lo A_hi, ∀ b ∈ intervalVec b_lo b_hi, A *ᵥ x ≤ b) :=
  rfl

/-- Unfolding equivalence for `IsStrongSolution`. -/
@[simp, grind =]
theorem isStrongSolution_iff {m n : Type*} [Fintype n] {A_lo A_hi : Matrix m n ℝ}
    {b_lo b_hi : m → ℝ} {x : n → ℝ} :
    IsStrongSolution A_lo A_hi b_lo b_hi x ↔
      ∀ A ∈ intervalMatrix A_lo A_hi, ∀ b ∈ intervalVec b_lo b_hi, A *ᵥ x ≤ b :=
  Iff.rfl

/-- Existence of a strong solution `x` immediately implies strong solvability of the interval
system. -/
theorem IsStrongSolution.isStronglySolvable {m n : Type*} [Fintype n] {A_lo A_hi : Matrix m n ℝ}
    {b_lo b_hi : m → ℝ} {x : n → ℝ} (hx : IsStrongSolution A_lo A_hi b_lo b_hi x) :
    IsStronglySolvable A_lo A_hi b_lo b_hi :=
  fun A hA b hb ↦ ⟨x, hx A hA b hb⟩

/-- The set of strong solutions `{x | IsStrongSolution A_lo A_hi b_lo b_hi x}` is convex. -/
theorem convex_setOf_isStrongSolution {m n : Type*} [Fintype n] (A_lo A_hi : Matrix m n ℝ)
    (b_lo b_hi : m → ℝ) :
    Convex ℝ {x : n → ℝ | IsStrongSolution A_lo A_hi b_lo b_hi x} := by
  intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum A hA b hb i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx₁ A hA b hb i) hc₁
  have h2 := mul_le_mul_of_nonneg_left (hx₂ A hA b hb i) hc₂
  have hcomb : c₁ * b i + c₂ * b i = b i := by linear_combination b i * hsum
  linarith

end StrongSolvability

/-! ### Positive/negative vector parts and Rohn's linear characterization theorem -/

section RohnCharacterization

/-- Componentwise positive part `x_+ = max(x, 0)` of a real vector `x : n → ℝ`. -/
def vecPos {n : Type*} (x : n → ℝ) : n → ℝ :=
  fun j ↦ max (x j) 0

/-- Definitional equality for `vecPos`. -/
theorem vecPos_def {n : Type*} (x : n → ℝ) :
    vecPos x = fun j ↦ max (x j) 0 :=
  rfl

/-- Coordinatewise evaluation of `vecPos`. -/
@[simp, grind =]
theorem vecPos_apply {n : Type*} (x : n → ℝ) (j : n) :
    vecPos x j = max (x j) 0 :=
  rfl

/-- Componentwise negative part `x_- = max(-x, 0)` of a real vector `x : n → ℝ`. -/
def vecNeg {n : Type*} (x : n → ℝ) : n → ℝ :=
  fun j ↦ max (-x j) 0

/-- Definitional equality for `vecNeg`. -/
theorem vecNeg_def {n : Type*} (x : n → ℝ) :
    vecNeg x = fun j ↦ max (-x j) 0 :=
  rfl

/-- Coordinatewise evaluation of `vecNeg`. -/
@[simp, grind =]
theorem vecNeg_apply {n : Type*} (x : n → ℝ) (j : n) :
    vecNeg x j = max (-x j) 0 :=
  rfl

/-- The positive part `vecPos x` is coordinatewise nonnegative. -/
theorem vecPos_nonneg {n : Type*} (x : n → ℝ) : 0 ≤ vecPos x :=
  fun _ ↦ le_max_right _ 0

/-- The negative part `vecNeg x` is coordinatewise nonnegative. -/
theorem vecNeg_nonneg {n : Type*} (x : n → ℝ) : 0 ≤ vecNeg x :=
  fun _ ↦ le_max_right _ 0

/-- Canonical Jordan decomposition of a vector into positive minus negative part:
`vecPos x - vecNeg x = x`. -/
@[simp]
theorem vecPos_sub_vecNeg {n : Type*} (x : n → ℝ) :
    vecPos x - vecNeg x = x := by
  ext j
  simp only [Pi.sub_apply, vecPos_apply, vecNeg_apply]
  rcases le_total 0 (x j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Adding the positive and negative parts yields the componentwise absolute value:
`vecPos x + vecNeg x = |x|`. -/
@[simp]
theorem vecPos_add_vecNeg {n : Type*} (x : n → ℝ) :
    vecPos x + vecNeg x = |x| := by
  ext j
  simp only [Pi.add_apply, Pi.abs_apply, vecPos_apply, vecNeg_apply]
  rcases le_total 0 (x j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- Worst-case scenario matrix achieving `(worstCaseMatrix A_lo A_hi x *ᵥ x) i =
(A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x) i` on every row `i`. -/
private noncomputable def worstCaseMatrix {m n : Type*} (A_lo A_hi : Matrix m n ℝ)
    (x : n → ℝ) : Matrix m n ℝ := by
  classical
  exact Matrix.of fun i j ↦ if 0 ≤ x j then A_hi i j else A_lo i j

private lemma worstCaseMatrix_mem_intervalMatrix {m n : Type*} {A_lo A_hi : Matrix m n ℝ}
    (hA : A_lo ≤ A_hi) (x : n → ℝ) :
    worstCaseMatrix A_lo A_hi x ∈ intervalMatrix A_lo A_hi := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [worstCaseMatrix, Matrix.of_apply]
    split_ifs
    · exact hA i j
    · exact le_rfl
  · simp only [worstCaseMatrix, Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact hA i j

private lemma worstCaseMatrix_mulVec {m n : Type*} [Fintype n] (A_lo A_hi : Matrix m n ℝ)
    (x : n → ℝ) :
    worstCaseMatrix A_lo A_hi x *ᵥ x = A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, worstCaseMatrix,
    Matrix.of_apply, vecPos_apply, vecNeg_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hxj
  · rw [max_eq_left hxj, max_eq_right (neg_nonpos.mpr hxj), mul_zero, sub_zero]
  · have hle : x j ≤ 0 := le_of_not_ge hxj
    rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), mul_zero, zero_sub]
    ring

/-- Algebraic identity equating the canonical split expression `A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x`
with the center-offset expression `centerMatrix A_lo A_hi *ᵥ x + offsetMatrix A_lo A_hi *ᵥ |x|`. -/
theorem mulVec_vecPos_sub_mulVec_vecNeg_eq_center_offset {m n : Type*} [Fintype n]
    (A_lo A_hi : Matrix m n ℝ) (x : n → ℝ) :
    A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x =
      centerMatrix A_lo A_hi *ᵥ x + offsetMatrix A_lo A_hi *ᵥ |x| := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.abs_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, centerMatrix_apply, offsetMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub := congr_fun (vecPos_sub_vecNeg x) j
  have hadd := congr_fun (vecPos_add_vecNeg x) j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.abs_apply] at hsub hadd
  rw [← hadd, ← hsub]
  ring

/-- **Rohn's linear characterization of strong solutions (canonical positive/negative split)**:
for nonempty interval data (`A_lo ≤ A_hi` and `b_lo ≤ b_hi`), `x` is a strong solution of
`[A_lo, A_hi] x ≤ [b_lo, b_hi]` if and only if `A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x ≤ b_lo`. -/
theorem isStrongSolution_iff_vecPos_vecNeg {m n : Type*} [Fintype n]
    {A_lo A_hi : Matrix m n ℝ} {b_lo b_hi : m → ℝ} (hA : A_lo ≤ A_hi) (hb : b_lo ≤ b_hi)
    {x : n → ℝ} :
    IsStrongSolution A_lo A_hi b_lo b_hi x ↔
      A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x ≤ b_lo := by
  constructor
  · intro hx
    rw [← worstCaseMatrix_mulVec]
    exact hx (worstCaseMatrix A_lo A_hi x) (worstCaseMatrix_mem_intervalMatrix hA x)
      b_lo ⟨le_rfl, hb⟩
  · intro hsplit A ⟨hAlo, hAhi⟩ b ⟨hblo, _⟩ i
    have hle : (A *ᵥ x) i ≤ (A_hi *ᵥ vecPos x - A_lo *ᵥ vecNeg x) i := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsub := congr_fun (vecPos_sub_vecNeg x) j
      simp only [Pi.sub_apply] at hsub
      have hpos : 0 ≤ vecPos x j := vecPos_nonneg x j
      have hneg : 0 ≤ vecNeg x j := vecNeg_nonneg x j
      have h1 : A i j * vecPos x j ≤ A_hi i j * vecPos x j :=
        mul_le_mul_of_nonneg_right (hAhi i j) hpos
      have h2 : A_lo i j * vecNeg x j ≤ A i j * vecNeg x j :=
        mul_le_mul_of_nonneg_right (hAlo i j) hneg
      rw [← hsub, mul_sub]
      linarith
    exact (hle.trans (hsplit i)).trans (hblo i)

/-- **Rohn's linear characterization of strong solutions (center-offset form)**:
for nonempty interval data (`A_lo ≤ A_hi` and `b_lo ≤ b_hi`), `x` is a strong solution of
`[A_lo, A_hi] x ≤ [b_lo, b_hi]` if and only if
`centerMatrix A_lo A_hi *ᵥ x - centerVec b_lo b_hi ≤
-(offsetMatrix A_lo A_hi *ᵥ |x|) - offsetVec b_lo b_hi`. -/
theorem isStrongSolution_iff_center_offset {m n : Type*} [Fintype n]
    {A_lo A_hi : Matrix m n ℝ} {b_lo b_hi : m → ℝ} (hA : A_lo ≤ A_hi) (hb : b_lo ≤ b_hi)
    {x : n → ℝ} :
    IsStrongSolution A_lo A_hi b_lo b_hi x ↔
      centerMatrix A_lo A_hi *ᵥ x - centerVec b_lo b_hi ≤
        -(offsetMatrix A_lo A_hi *ᵥ |x|) - offsetVec b_lo b_hi := by
  rw [isStrongSolution_iff_vecPos_vecNeg hA hb, mulVec_vecPos_sub_mulVec_vecNeg_eq_center_offset]
  have hcb (i : m) : b_lo i = centerVec b_lo b_hi i - offsetVec b_lo b_hi i := by
    simpa only [Pi.sub_apply] using (congr_fun (centerVec_sub_offsetVec b_lo b_hi) i).symm
  simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith [hcb i], fun h ↦ by linarith [hcb i]⟩

/-- **Rohn's linear characterization of strong solutions (existential nonnegative split)**:
for nonempty interval data (`A_lo ≤ A_hi` and `b_lo ≤ b_hi`), `x` is a strong solution of
`[A_lo, A_hi] x ≤ [b_lo, b_hi]` if and only if there exist nonnegative vectors `xPos, xNeg ≥ 0`
with `x = xPos - xNeg` and `A_hi *ᵥ xPos - A_lo *ᵥ xNeg ≤ b_lo`. -/
theorem isStrongSolution_iff_exists_split {m n : Type*} [Fintype n]
    {A_lo A_hi : Matrix m n ℝ} {b_lo b_hi : m → ℝ} (hA : A_lo ≤ A_hi) (hb : b_lo ≤ b_hi)
    {x : n → ℝ} :
    IsStrongSolution A_lo A_hi b_lo b_hi x ↔
      ∃ xPos xNeg : n → ℝ,
        x = xPos - xNeg ∧ 0 ≤ xPos ∧ 0 ≤ xNeg ∧ A_hi *ᵥ xPos - A_lo *ᵥ xNeg ≤ b_lo := by
  rw [isStrongSolution_iff_vecPos_vecNeg hA hb]
  constructor
  · intro h
    exact ⟨vecPos x, vecNeg x, (vecPos_sub_vecNeg x).symm, vecPos_nonneg x, vecNeg_nonneg x, h⟩
  · rintro ⟨xPos, xNeg, rfl, hxPos, hxNeg, hle⟩ i
    let d : n → ℝ := fun j ↦ min (xPos j) (xNeg j)
    have hd_nonneg (j : n) : 0 ≤ d j := le_min (hxPos j) (hxNeg j)
    have hxPos_eq : xPos = vecPos (xPos - xNeg) + d := by
      ext j
      simp only [d, Pi.add_apply, Pi.sub_apply, vecPos_apply]
      rcases le_total (xNeg j) (xPos j) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_add_cancel]
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, zero_add]
    have hxNeg_eq : xNeg = vecNeg (xPos - xNeg) + d := by
      ext j
      simp only [d, Pi.add_apply, Pi.sub_apply, vecNeg_apply, neg_sub]
      rcases le_total (xPos j) (xNeg j) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h, sub_add_cancel]
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, zero_add]
    have hp_mul :
        A_hi *ᵥ xPos = A_hi *ᵥ vecPos (xPos - xNeg) + A_hi *ᵥ d := by
      conv_lhs => rw [hxPos_eq]
      exact Matrix.mulVec_add A_hi _ d
    have hn_mul :
        A_lo *ᵥ xNeg = A_lo *ᵥ vecNeg (xPos - xNeg) + A_lo *ᵥ d := by
      conv_lhs => rw [hxNeg_eq]
      exact Matrix.mulVec_add A_lo _ d
    have hexpand :
        (A_hi *ᵥ xPos - A_lo *ᵥ xNeg) i =
          (A_hi *ᵥ vecPos (xPos - xNeg) - A_lo *ᵥ vecNeg (xPos - xNeg)) i +
            ((A_hi - A_lo) *ᵥ d) i := by
      simp only [Pi.sub_apply, Matrix.sub_mulVec, hp_mul, hn_mul, Pi.add_apply]
      ring
    have hdiff_nonneg : 0 ≤ ((A_hi - A_lo) *ᵥ d) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hA i j)) (hd_nonneg j)
    linarith [hle i]

end RohnCharacterization

/-! ### Rohn's strong solvability theorem via Farkas duality -/

section RohnStrongSolvability

/-- **Rohn's strong solvability theorem**: if an interval linear inequality system
`[A_lo, A_hi] x ≤ [b_lo, b_hi]` over finite-dimensional real coordinate spaces is strongly solvable
(every realization `(A, b)` admits some solution `x`), then it admits a single strong solution `x`
working simultaneously for all realizations `(A, b)`. -/
theorem exists_isStrongSolution_of_isStronglySolvable {m n : Type*} [Finite m] [Fintype n]
    {A_lo A_hi : Matrix m n ℝ} {b_lo b_hi : m → ℝ}
    (h : IsStronglySolvable A_lo A_hi b_lo b_hi) :
    ∃ x : n → ℝ, IsStrongSolution A_lo A_hi b_lo b_hi x := by
  classical
  let _ := Fintype.ofFinite m
  by_cases hne : A_lo ≤ A_hi ∧ b_lo ≤ b_hi
  · rcases hne with ⟨hA, hb⟩
    let D : Matrix (m ⊕ (n ⊕ n)) (n ⊕ n) ℝ :=
      Matrix.of fun r c ↦
        match r with
        | Sum.inl i =>
          match c with
          | Sum.inl j => A_hi i j
          | Sum.inr j => -A_lo i j
        | Sum.inr c' => if c' = c then -1 else 0
    let d : m ⊕ (n ⊕ n) → ℝ := Sum.elim b_lo 0
    by_cases hfeas : ∃ z : n ⊕ n → ℝ, D *ᵥ z ≤ d
    · obtain ⟨z, hz⟩ := hfeas
      let xPos : n → ℝ := z ∘ Sum.inl
      let xNeg : n → ℝ := z ∘ Sum.inr
      have hxPos : 0 ≤ xPos := fun j ↦ by
        have hj := hz (Sum.inr (Sum.inl j))
        simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true] at hj
        exact neg_nonpos.mp hj
      have hxNeg : 0 ≤ xNeg := fun j ↦ by
        have hj := hz (Sum.inr (Sum.inr j))
        simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true] at hj
        exact neg_nonpos.mp hj
      have hsplit : A_hi *ᵥ xPos - A_lo *ᵥ xNeg ≤ b_lo := fun i ↦ by
        have hi := hz (Sum.inl i)
        simp only [D, d, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
          Sum.elim_inl, neg_mul, Finset.sum_neg_distrib] at hi
        change (A_hi *ᵥ xPos) i + -(A_lo *ᵥ xNeg) i ≤ b_lo i at hi
        rw [Pi.sub_apply]
        linarith
      exact ⟨xPos - xNeg,
        (isStrongSolution_iff_exists_split hA hb).mpr
          ⟨xPos, xNeg, rfl, hxPos, hxNeg, hsplit⟩⟩
    · exfalso
      have hdual : ∃ w : m ⊕ (n ⊕ n) → ℝ, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
        by_contra hno
        exact hfeas ((D.exists_mulVec_le_iff_not_exists_dual d).mpr hno)
      obtain ⟨w, hw, hDw, hwd⟩ := hdual
      let y : m → ℝ := w ∘ Sum.inl
      have hy_nonneg : 0 ≤ y := fun i ↦ hw (Sum.inl i)
      have hyb_lt : y ⬝ᵥ b_lo < 0 := by
        simpa only [d, y, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Function.comp_apply] using hwd
      have hAhi_nonneg (j : n) : 0 ≤ (A_hiᵀ *ᵥ y) j := by
        have hj := congr_fun hDw (Sum.inl j)
        have hexp :
            (Dᵀ *ᵥ w) (Sum.inl j) = (A_hiᵀ *ᵥ y) j - w (Sum.inr (Sum.inl j)) := by
          simp only [D, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply]
          have hsum2 :
              (∑ x : n, (if (Sum.inl x : n ⊕ n) = Sum.inl j then (-1 : ℝ) else 0) *
                  w (Sum.inr (Sum.inl x))) +
                (∑ x : n, (if (Sum.inr x : n ⊕ n) = Sum.inl j then (-1 : ℝ) else 0) *
                  w (Sum.inr (Sum.inr x))) = -w (Sum.inr (Sum.inl j)) := by
            simp [ite_mul]
          linarith
        have hwnn : 0 ≤ w (Sum.inr (Sum.inl j)) := hw (Sum.inr (Sum.inl j))
        rw [Pi.zero_apply] at hj
        linarith
      have hAlo_nonpos (j : n) : (A_loᵀ *ᵥ y) j ≤ 0 := by
        have hj := congr_fun hDw (Sum.inr j)
        have hexp :
            (Dᵀ *ᵥ w) (Sum.inr j) = -(A_loᵀ *ᵥ y) j - w (Sum.inr (Sum.inr j)) := by
          simp only [D, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply, neg_mul,
            Finset.sum_neg_distrib]
          have hsum2 :
              (∑ x : n, (if (Sum.inl x : n ⊕ n) = Sum.inr j then (-1 : ℝ) else 0) *
                  w (Sum.inr (Sum.inl x))) +
                (∑ x : n, (if (Sum.inr x : n ⊕ n) = Sum.inr j then (-1 : ℝ) else 0) *
                  w (Sum.inr (Sum.inr x))) = -w (Sum.inr (Sum.inr j)) := by
            simp [ite_mul]
          linarith
        have hwnn : 0 ≤ w (Sum.inr (Sum.inr j)) := hw (Sum.inr (Sum.inr j))
        rw [Pi.zero_apply] at hj
        linarith
      let u_col : n → ℝ := A_loᵀ *ᵥ y
      let v_col : n → ℝ := A_hiᵀ *ᵥ y
      let t : n → ℝ := fun j ↦
        if u_col j < v_col j then -u_col j / (v_col j - u_col j) else 0
      have ht_bounds (j : n) : 0 ≤ t j ∧ t j ≤ 1 := by
        simp only [t]
        split_ifs with hlt
        · have hpos : 0 < v_col j - u_col j := sub_pos.mpr hlt
          refine ⟨div_nonneg (neg_nonneg.mpr (hAlo_nonpos j)) hpos.le,
            (div_le_one hpos).mpr ?_⟩
          linarith [hAhi_nonneg j]
        · exact ⟨le_rfl, zero_le_one⟩
      let A : Matrix m n ℝ :=
        Matrix.of fun i j ↦ (1 - t j) * A_lo i j + t j * A_hi i j
      have hA_mem : A ∈ intervalMatrix A_lo A_hi := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
          · simp only [A, Matrix.of_apply]
            nlinarith [hA i j, (ht_bounds j).1, (ht_bounds j).2]
      have hATy : Aᵀ *ᵥ y = 0 := by
        ext j
        have hexp : (Aᵀ *ᵥ y) j = (1 - t j) * u_col j + t j * v_col j := by
          simp only [A, u_col, v_col, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
        rw [hexp, Pi.zero_apply]
        simp only [t]
        split_ifs with hlt
        · have hne_denom : v_col j - u_col j ≠ 0 := (sub_pos.mpr hlt).ne'
          have hcalc :
              (1 - -u_col j / (v_col j - u_col j)) * u_col j +
                (-u_col j / (v_col j - u_col j)) * v_col j =
              ((v_col j - u_col j + u_col j) * u_col j - u_col j * v_col j) /
                (v_col j - u_col j) := by
            field_simp [hne_denom]
            ring
          rw [hcalc]
          ring
        · have hu : u_col j ≤ 0 := hAlo_nonpos j
          have hv : 0 ≤ v_col j := hAhi_nonneg j
          have huv0 : u_col j = 0 ∧ v_col j = 0 := ⟨by linarith, by linarith⟩
          simp [huv0.1, huv0.2]
      obtain ⟨x, hx⟩ := h A hA_mem b_lo ⟨le_rfl, hb⟩
      have hyAx_le : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b_lo :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hy_nonneg i)
      have hyAx_zero : y ⬝ᵥ (A *ᵥ x) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hATy, zero_dotProduct]
      linarith
  · refine ⟨0, fun A hA b hb ↦ False.elim (hne ⟨?_, ?_⟩)⟩
    · exact intervalMatrix_nonempty_iff.mp ⟨A, hA⟩
    · exact intervalVec_nonempty_iff.mp ⟨b, hb⟩

/-- Equivalence between strong solvability and existence of a strong solution on finite-dimensional
real coordinate spaces. -/
theorem isStronglySolvable_iff_exists_isStrongSolution {m n : Type*} [Finite m] [Fintype n]
    {A_lo A_hi : Matrix m n ℝ} {b_lo b_hi : m → ℝ} :
    IsStronglySolvable A_lo A_hi b_lo b_hi ↔
      ∃ x : n → ℝ, IsStrongSolution A_lo A_hi b_lo b_hi x :=
  ⟨exists_isStrongSolution_of_isStronglySolvable, fun ⟨_, hx⟩ ↦ hx.isStronglySolvable⟩

end RohnStrongSolvability

/-! ### Inverse-robustness setup, multi-criteria QCQP, and robustness-level-`r` LP -/

section InverseRobustQCQP

/-- Upper matrix bound `A_c + r • A_δ` at robustness scaling parameter `r`. -/
def upperMatR {m n : Type*} (A_c A_δ : Matrix m n ℝ) (r : ℝ) : Matrix m n ℝ :=
  A_c + r • A_δ

/-- Definitional equality for `upperMatR`. -/
theorem upperMatR_def {m n : Type*} (A_c A_δ : Matrix m n ℝ) (r : ℝ) :
    upperMatR A_c A_δ r = A_c + r • A_δ :=
  rfl

/-- Entrywise evaluation of `upperMatR`. -/
@[simp, grind =]
theorem upperMatR_apply {m n : Type*} (A_c A_δ : Matrix m n ℝ) (r : ℝ) (i : m) (j : n) :
    upperMatR A_c A_δ r i j = A_c i j + r * A_δ i j :=
  rfl

/-- Lower matrix bound `A_c - r • A_δ` at robustness scaling parameter `r`. -/
def lowerMatR {m n : Type*} (A_c A_δ : Matrix m n ℝ) (r : ℝ) : Matrix m n ℝ :=
  A_c - r • A_δ

/-- Definitional equality for `lowerMatR`. -/
theorem lowerMatR_def {m n : Type*} (A_c A_δ : Matrix m n ℝ) (r : ℝ) :
    lowerMatR A_c A_δ r = A_c - r • A_δ :=
  rfl

/-- Entrywise evaluation of `lowerMatR`. -/
@[simp, grind =]
theorem lowerMatR_apply {m n : Type*} (A_c A_δ : Matrix m n ℝ) (r : ℝ) (i : m) (j : n) :
    lowerMatR A_c A_δ r i j = A_c i j - r * A_δ i j :=
  rfl

/-- Upper right-hand side vector `b_c + r • b_δ` at robustness scaling parameter `r`. -/
def upperVecR {m : Type*} (b_c b_δ : m → ℝ) (r : ℝ) : m → ℝ :=
  b_c + r • b_δ

/-- Definitional equality for `upperVecR`. -/
theorem upperVecR_def {m : Type*} (b_c b_δ : m → ℝ) (r : ℝ) :
    upperVecR b_c b_δ r = b_c + r • b_δ :=
  rfl

/-- Coordinatewise evaluation of `upperVecR`. -/
@[simp, grind =]
theorem upperVecR_apply {m : Type*} (b_c b_δ : m → ℝ) (r : ℝ) (i : m) :
    upperVecR b_c b_δ r i = b_c i + r * b_δ i :=
  rfl

/-- Lower right-hand side vector `b_c - r • b_δ` at robustness scaling parameter `r`. -/
def lowerVecR {m : Type*} (b_c b_δ : m → ℝ) (r : ℝ) : m → ℝ :=
  b_c - r • b_δ

/-- Definitional equality for `lowerVecR`. -/
theorem lowerVecR_def {m : Type*} (b_c b_δ : m → ℝ) (r : ℝ) :
    lowerVecR b_c b_δ r = b_c - r • b_δ :=
  rfl

/-- Coordinatewise evaluation of `lowerVecR`. -/
@[simp, grind =]
theorem lowerVecR_apply {m : Type*} (b_c b_δ : m → ℝ) (r : ℝ) (i : m) :
    lowerVecR b_c b_δ r i = b_c i - r * b_δ i :=
  rfl

/-- At `r = 0`, both `upperMatR` and `lowerMatR` collapse to the nominal center matrix `A_c`. -/
@[simp]
theorem upperMatR_zero {m n : Type*} (A_c A_δ : Matrix m n ℝ) :
    upperMatR A_c A_δ 0 = A_c := by
  ext i j; simp

/-- At `r = 0`, `lowerMatR` collapses to the nominal center matrix `A_c`. -/
@[simp]
theorem lowerMatR_zero {m n : Type*} (A_c A_δ : Matrix m n ℝ) :
    lowerMatR A_c A_δ 0 = A_c := by
  ext i j; simp

/-- At `r = 0`, `upperVecR` collapses to the nominal center vector `b_c`. -/
@[simp]
theorem upperVecR_zero {m : Type*} (b_c b_δ : m → ℝ) :
    upperVecR b_c b_δ 0 = b_c := by
  ext i; simp

/-- At `r = 0`, `lowerVecR` collapses to the nominal center vector `b_c`. -/
@[simp]
theorem lowerVecR_zero {m : Type*} (b_c b_δ : m → ℝ) :
    lowerVecR b_c b_δ 0 = b_c := by
  ext i; simp

/-- When `0 ≤ r` and `0 ≤ A_δ`, `lowerMatR A_c A_δ r ≤ upperMatR A_c A_δ r`. -/
theorem lowerMatR_le_upperMatR {m n : Type*} {A_c A_δ : Matrix m n ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A_δ) :
    lowerMatR A_c A_δ r ≤ upperMatR A_c A_δ r := by
  intro i j
  simp only [lowerMatR_apply, upperMatR_apply]
  have hmul : 0 ≤ r * A_δ i j := mul_nonneg hr (hA i j)
  linarith

/-- When `0 ≤ r` and `0 ≤ b_δ`, `lowerVecR b_c b_δ r ≤ upperVecR b_c b_δ r`. -/
theorem lowerVecR_le_upperVecR {m : Type*} {b_c b_δ : m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ b_δ) :
    lowerVecR b_c b_δ r ≤ upperVecR b_c b_δ r := by
  intro i
  simp only [lowerVecR_apply, upperVecR_apply]
  have hmul : 0 ≤ r * b_δ i := mul_nonneg hr (hb i)
  linarith

/-- Full interval product uncertainty set
`U = intervalMatrix A_lo A_hi ×ˢ intervalVec b_lo b_hi`. -/
def uncertaintySet {m n : Type*} (A_lo A_hi : Matrix m n ℝ) (b_lo b_hi : m → ℝ) :
    Set (Matrix m n ℝ × (m → ℝ)) :=
  intervalMatrix A_lo A_hi ×ˢ intervalVec b_lo b_hi

/-- Definitional equality for `uncertaintySet`. -/
theorem uncertaintySet_def {m n : Type*} (A_lo A_hi : Matrix m n ℝ) (b_lo b_hi : m → ℝ) :
    uncertaintySet A_lo A_hi b_lo b_hi =
      intervalMatrix A_lo A_hi ×ˢ intervalVec b_lo b_hi :=
  rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet_iff {m n : Type*} {A_lo A_hi : Matrix m n ℝ} {b_lo b_hi : m → ℝ}
    {p : Matrix m n ℝ × (m → ℝ)} :
    p ∈ uncertaintySet A_lo A_hi b_lo b_hi ↔
      p.1 ∈ intervalMatrix A_lo A_hi ∧ p.2 ∈ intervalVec b_lo b_hi :=
  Iff.rfl

/-- Scaled uncertainty set `W(r) = [A_c - r A_δ, A_c + r A_δ] × [b_c - r b_δ, b_c + r b_δ]`
parameterized by the robustness level `r : ℝ`. -/
def scaledUncertaintySet {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (r : ℝ) :
    Set (Matrix m n ℝ × (m → ℝ)) :=
  intervalMatrix (lowerMatR A_c A_δ r) (upperMatR A_c A_δ r) ×ˢ
    intervalVec (lowerVecR b_c b_δ r) (upperVecR b_c b_δ r)

/-- Definitional equality for `scaledUncertaintySet`. -/
theorem scaledUncertaintySet_def {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (r : ℝ) :
    scaledUncertaintySet A_c A_δ b_c b_δ r =
      intervalMatrix (lowerMatR A_c A_δ r) (upperMatR A_c A_δ r) ×ˢ
        intervalVec (lowerVecR b_c b_δ r) (upperVecR b_c b_δ r) :=
  rfl

/-- Membership characterization for `scaledUncertaintySet`. -/
@[simp, grind =]
theorem mem_scaledUncertaintySet_iff {m n : Type*} {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {r : ℝ} {p : Matrix m n ℝ × (m → ℝ)} :
    p ∈ scaledUncertaintySet A_c A_δ b_c b_δ r ↔
      p.1 ∈ intervalMatrix (lowerMatR A_c A_δ r) (upperMatR A_c A_δ r) ∧
        p.2 ∈ intervalVec (lowerVecR b_c b_δ r) (upperVecR b_c b_δ r) :=
  Iff.rfl

/-- Monotonicity of `scaledUncertaintySet` in `r`: for `0 ≤ A_δ`, `0 ≤ b_δ`, and `r₁ ≤ r₂`,
`scaledUncertaintySet A_c A_δ b_c b_δ r₁ ⊆ scaledUncertaintySet A_c A_δ b_c b_δ r₂`. -/
theorem scaledUncertaintySet_mono {m n : Type*} {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ}
    {r₁ r₂ : ℝ} (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) (hr : r₁ ≤ r₂) :
    scaledUncertaintySet A_c A_δ b_c b_δ r₁ ⊆ scaledUncertaintySet A_c A_δ b_c b_δ r₂ := by
  rintro ⟨A, b⟩ ⟨⟨hAlo, hAhi⟩, ⟨hblo, hbhi⟩⟩
  refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hmul : r₁ * A_δ i j ≤ r₂ * A_δ i j := mul_le_mul_of_nonneg_right hr (hA i j)
    have hij : lowerMatR A_c A_δ r₁ i j ≤ A i j := hAlo i j
    simp only [lowerMatR_apply] at hij ⊢; linarith
  · have hmul : r₁ * A_δ i j ≤ r₂ * A_δ i j := mul_le_mul_of_nonneg_right hr (hA i j)
    have hij : A i j ≤ upperMatR A_c A_δ r₁ i j := hAhi i j
    simp only [upperMatR_apply] at hij ⊢; linarith
  · have hmul : r₁ * b_δ i ≤ r₂ * b_δ i := mul_le_mul_of_nonneg_right hr (hb i)
    have hi : lowerVecR b_c b_δ r₁ i ≤ b i := hblo i
    simp only [lowerVecR_apply] at hi ⊢; linarith
  · have hmul : r₁ * b_δ i ≤ r₂ * b_δ i := mul_le_mul_of_nonneg_right hr (hb i)
    have hi : b i ≤ upperVecR b_c b_δ r₁ i := hbhi i
    simp only [upperVecR_apply] at hi ⊢; linarith

/-- At `r = 0`, `scaledUncertaintySet A_c A_δ b_c b_δ 0` is the singleton `{(A_c, b_c)}`. -/
@[simp]
theorem scaledUncertaintySet_zero {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) :
    scaledUncertaintySet A_c A_δ b_c b_δ 0 = {(A_c, b_c)} := by
  ext ⟨A, b⟩
  simp only [mem_scaledUncertaintySet_iff, lowerMatR_zero, upperMatR_zero, lowerVecR_zero,
    upperVecR_zero, mem_intervalMatrix_iff, mem_intervalVec_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ Prod.ext (le_antisymm h2 h1) (le_antisymm h4 h3),
    by rintro ⟨rfl, rfl⟩; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩

/-- At `r = 1` with `centerMatrix A_lo A_hi` and `offsetMatrix A_lo A_hi`,
`scaledUncertaintySet` recovers the full product uncertainty set `uncertaintySet`. -/
theorem scaledUncertaintySet_one_center_offset {m n : Type*} (A_lo A_hi : Matrix m n ℝ)
    (b_lo b_hi : m → ℝ) :
    scaledUncertaintySet (centerMatrix A_lo A_hi) (offsetMatrix A_lo A_hi)
      (centerVec b_lo b_hi) (offsetVec b_lo b_hi) 1 =
      uncertaintySet A_lo A_hi b_lo b_hi := by
  simp only [scaledUncertaintySet_def, uncertaintySet_def, lowerMatR_def, upperMatR_def,
    lowerVecR_def, upperVecR_def, one_smul, centerMatrix_sub_offsetMatrix,
    centerMatrix_add_offsetMatrix, centerVec_sub_offsetVec, centerVec_add_offsetVec]

/-- Family of scaled uncertainty sets `𝒲 = {W(r) | r ∈ [0, 1]}`. -/
def scaledUncertaintyFamily {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) :
    Set (Set (Matrix m n ℝ × (m → ℝ))) :=
  scaledUncertaintySet A_c A_δ b_c b_δ '' Set.Icc (0 : ℝ) 1

/-- Definitional equality for `scaledUncertaintyFamily`. -/
theorem scaledUncertaintyFamily_def {m n : Type*} (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) :
    scaledUncertaintyFamily A_c A_δ b_c b_δ =
      scaledUncertaintySet A_c A_δ b_c b_δ '' Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Membership characterization for `scaledUncertaintyFamily`. -/
@[simp, grind =]
theorem mem_scaledUncertaintyFamily_iff {m n : Type*} {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {W : Set (Matrix m n ℝ × (m → ℝ))} :
    W ∈ scaledUncertaintyFamily A_c A_δ b_c b_δ ↔
      ∃ r ∈ Set.Icc (0 : ℝ) 1, scaledUncertaintySet A_c A_δ b_c b_δ r = W :=
  Iff.rfl

/-- **Semi-infinite constraint reduction at robustness level `r`**: for `0 ≤ r`, `0 ≤ A_δ`, and
`0 ≤ b_δ`, a vector `x : n → ℝ` satisfies `p.1 *ᵥ x ≤ p.2` for all scenarios
`p ∈ scaledUncertaintySet A_c A_δ b_c b_δ r` if and only if there exist nonnegative vectors
`xPos, xNeg ≥ 0` with `x = xPos - xNeg` and
`upperMatR A_c A_δ r *ᵥ xPos - lowerMatR A_c A_δ r *ᵥ xNeg ≤ lowerVecR b_c b_δ r`. -/
theorem forall_mem_scaledUncertaintySet_mulVec_le_iff {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) {x : n → ℝ} :
    (∀ p ∈ scaledUncertaintySet A_c A_δ b_c b_δ r, p.1 *ᵥ x ≤ p.2) ↔
      ∃ xPos xNeg : n → ℝ,
        x = xPos - xNeg ∧ 0 ≤ xPos ∧ 0 ≤ xNeg ∧
          upperMatR A_c A_δ r *ᵥ xPos - lowerMatR A_c A_δ r *ᵥ xNeg ≤ lowerVecR b_c b_δ r := by
  have hstrong :
      (∀ p ∈ scaledUncertaintySet A_c A_δ b_c b_δ r, p.1 *ᵥ x ≤ p.2) ↔
        IsStrongSolution (lowerMatR A_c A_δ r) (upperMatR A_c A_δ r)
          (lowerVecR b_c b_δ r) (upperVecR b_c b_δ r) x := by
    simp only [Prod.forall, mem_scaledUncertaintySet_iff, isStrongSolution_iff]
    exact ⟨fun h A hAm b hbm ↦ h A b ⟨hAm, hbm⟩, fun h A b ⟨hAm, hbm⟩ ↦ h A hAm b hbm⟩
  rw [hstrong]
  exact isStrongSolution_iff_exists_split (lowerMatR_le_upperMatR hr hA)
    (lowerVecR_le_upperVecR hr hb)

/-- Feasible set of the multi-criteria inverse-robust QCQP over triples `(xPos, xNeg, r)` in
`(n → ℝ) × (n → ℝ) × ℝ`, with `0 ≤ xPos`, `0 ≤ xNeg`, `r ∈ [0, 1]`, bilinear robustness constraint
`A_c *ᵥ xPos - A_c *ᵥ xNeg + r • (A_δ *ᵥ xPos) + r • (A_δ *ᵥ xNeg) + r • b_δ - b_c ≤ 0`, and box
bounds `ℓ ≤ xPos - xNeg ≤ u`. -/
def irQCQPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (ℓ u : n → ℝ) : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    A_c *ᵥ p.1 - A_c *ᵥ p.2.1 + p.2.2 • (A_δ *ᵥ p.1) + p.2.2 • (A_δ *ᵥ p.2.1) +
      p.2.2 • b_δ - b_c ≤ 0 ∧
    ℓ ≤ p.1 - p.2.1 ∧ p.1 - p.2.1 ≤ u}

/-- Definitional equality for `irQCQPFeasibleSet`. -/
theorem irQCQPFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) :
    irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u =
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ p.1 - A_c *ᵥ p.2.1 + p.2.2 • (A_δ *ᵥ p.1) + p.2.2 • (A_δ *ᵥ p.2.1) +
          p.2.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ p.1 - p.2.1 ∧ p.1 - p.2.1 ≤ u} :=
  rfl

/-- Membership characterization for `irQCQPFeasibleSet`. -/
@[simp, grind =]
theorem mem_irQCQPFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {p : (n → ℝ) × (n → ℝ) × ℝ} :
    p ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        A_c *ᵥ p.1 - A_c *ᵥ p.2.1 + p.2.2 • (A_δ *ᵥ p.1) + p.2.2 • (A_δ *ᵥ p.2.1) +
          p.2.2 • b_δ - b_c ≤ 0 ∧
        ℓ ≤ p.1 - p.2.1 ∧ p.1 - p.2.1 ≤ u :=
  Iff.rfl

/-- Multi-criteria objective vector `(G *ᵥ (xPos - xNeg), -r)` of the inverse-robust QCQP indexed
by `k ⊕ Unit`. -/
def irQCQPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (p : (n → ℝ) × (n → ℝ) × ℝ) :
    k ⊕ Unit → ℝ :=
  Sum.elim (G *ᵥ (p.1 - p.2.1)) (fun _ ↦ -p.2.2)

/-- Definitional equality for `irQCQPObj`. -/
theorem irQCQPObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (p : (n → ℝ) × (n → ℝ) × ℝ) :
    irQCQPObj G p = Sum.elim (G *ᵥ (p.1 - p.2.1)) (fun _ ↦ -p.2.2) :=
  rfl

/-- Evaluating `irQCQPObj` on a primary objective index `Sum.inl i` returns
`(G *ᵥ (p.1 - p.2.1)) i`. -/
@[simp, grind =]
theorem irQCQPObj_inl {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (p : (n → ℝ) × (n → ℝ) × ℝ) (i : k) :
    irQCQPObj G p (Sum.inl i) = (G *ᵥ (p.1 - p.2.1)) i :=
  rfl

/-- Evaluating `irQCQPObj` on the robustness objective index `Sum.inr u` returns `-p.2.2`. -/
@[simp, grind =]
theorem irQCQPObj_inr {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (p : (n → ℝ) × (n → ℝ) × ℝ) (u : Unit) :
    irQCQPObj G p (Sum.inr u) = -p.2.2 :=
  rfl

/-- Feasible set of the multi-criteria linear program of robustness level `r` with box bounds
`ℓ ≤ xPos - xNeg ≤ u` associated with the inverse-robust QCQP. -/
def robLPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ)
    (ℓ u : n → ℝ) (r : ℝ) : Set ((n → ℝ) × (n → ℝ)) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    upperMatR A_c A_δ r *ᵥ q.1 - lowerMatR A_c A_δ r *ᵥ q.2 ≤ lowerVecR b_c b_δ r ∧
    ℓ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ u}

/-- Definitional equality for `robLPFeasibleSet`. -/
theorem robLPFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) (r : ℝ) :
    robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r =
      {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        upperMatR A_c A_δ r *ᵥ q.1 - lowerMatR A_c A_δ r *ᵥ q.2 ≤ lowerVecR b_c b_δ r ∧
        ℓ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ u} :=
  rfl

/-- Membership characterization for `robLPFeasibleSet`. -/
@[simp, grind =]
theorem mem_robLPFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {r : ℝ} {q : (n → ℝ) × (n → ℝ)} :
    q ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r ↔
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        upperMatR A_c A_δ r *ᵥ q.1 - lowerMatR A_c A_δ r *ᵥ q.2 ≤ lowerVecR b_c b_δ r ∧
        ℓ ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ u :=
  Iff.rfl

/-- Unbounded-box feasible set of the multi-criteria linear program of robustness level `r`
(omitting the explicit box bounds `ℓ ≤ xPos - xNeg ≤ u`). -/
def robLPUnboundedFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (r : ℝ) : Set ((n → ℝ) × (n → ℝ)) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    upperMatR A_c A_δ r *ᵥ q.1 - lowerMatR A_c A_δ r *ᵥ q.2 ≤ lowerVecR b_c b_δ r}

/-- Definitional equality for `robLPUnboundedFeasibleSet`. -/
theorem robLPUnboundedFeasibleSet_def {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (r : ℝ) :
    robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r =
      {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        upperMatR A_c A_δ r *ᵥ q.1 - lowerMatR A_c A_δ r *ᵥ q.2 ≤ lowerVecR b_c b_δ r} :=
  rfl

/-- Membership characterization for `robLPUnboundedFeasibleSet`. -/
@[simp, grind =]
theorem mem_robLPUnboundedFeasibleSet_iff {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {r : ℝ} {q : (n → ℝ) × (n → ℝ)} :
    q ∈ robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r ↔
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        upperMatR A_c A_δ r *ᵥ q.1 - lowerMatR A_c A_δ r *ᵥ q.2 ≤ lowerVecR b_c b_δ r :=
  Iff.rfl

/-- Multi-criteria objective `G *ᵥ (q.1 - q.2)` of the robustness-level-`r` LP. -/
def robLPObj {k n : Type*} [Fintype n] (G : Matrix k n ℝ) (q : (n → ℝ) × (n → ℝ)) : k → ℝ :=
  G *ᵥ (q.1 - q.2)

/-- Definitional equality for `robLPObj`. -/
theorem robLPObj_def {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (q : (n → ℝ) × (n → ℝ)) :
    robLPObj G q = G *ᵥ (q.1 - q.2) :=
  rfl

/-- Coordinatewise evaluation of `robLPObj`. -/
@[simp, grind =]
theorem robLPObj_apply {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (q : (n → ℝ) × (n → ℝ)) (i : k) :
    robLPObj G q i = (G *ᵥ (q.1 - q.2)) i :=
  rfl

/-- Inclusion of `robLPFeasibleSet` into `robLPUnboundedFeasibleSet` obtained by dropping the box
bounds `ℓ ≤ q.1 - q.2 ≤ u`. -/
theorem robLPFeasibleSet_subset_unbounded {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) (r : ℝ) :
    robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r ⊆ robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1⟩

/-- The primary-objective block of `irQCQPObj G (xPos, xNeg, r)` agrees with
`robLPObj G (xPos, xNeg)`. -/
@[simp]
theorem irQCQPObj_comp_inl {k n : Type*} [Fintype n] (G : Matrix k n ℝ)
    (xPos xNeg : n → ℝ) (r : ℝ) :
    irQCQPObj G (xPos, xNeg, r) ∘ Sum.inl = robLPObj G (xPos, xNeg) :=
  rfl

/-- Algebraic identity relating the bilinear constraint residual of `irQCQPFeasibleSet` to the
robustness-level-`r` linear constraint residual of `robLPFeasibleSet`. -/
theorem upperMatR_mulVec_sub_lowerMatR_mulVec_sub_lowerVecR {m n : Type*} [Fintype n]
    (A_c A_δ : Matrix m n ℝ) (b_c b_δ : m → ℝ) (xPos xNeg : n → ℝ) (r : ℝ) :
    upperMatR A_c A_δ r *ᵥ xPos - lowerMatR A_c A_δ r *ᵥ xNeg - lowerVecR b_c b_δ r =
      A_c *ᵥ xPos - A_c *ᵥ xNeg + r • (A_δ *ᵥ xPos) + r • (A_δ *ᵥ xNeg) + r • b_δ - b_c := by
  ext i
  simp only [upperMatR_def, lowerMatR_def, lowerVecR_def, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact fixed-`r` slice equivalence between the inverse-robust QCQP and the level-`r` LP**:
`(xPos, xNeg, r)` is feasible for `irQCQPFeasibleSet` if and only if `r ∈ [0, 1]` and `(xPos, xNeg)`
is feasible for `robLPFeasibleSet` at level `r`. -/
theorem mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet {m n : Type*} [Fintype n]
    {A_c A_δ : Matrix m n ℝ} {b_c b_δ : m → ℝ} {ℓ u : n → ℝ}
    {xPos xNeg : n → ℝ} {r : ℝ} :
    (xPos, xNeg, r) ∈ irQCQPFeasibleSet A_c A_δ b_c b_δ ℓ u ↔
      r ∈ Set.Icc (0 : ℝ) 1 ∧ (xPos, xNeg) ∈ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r := by
  rw [mem_irQCQPFeasibleSet_iff, mem_robLPFeasibleSet_iff,
    ← upperMatR_mulVec_sub_lowerMatR_mulVec_sub_lowerVecR]
  simp only [Pi.le_def, Pi.sub_apply, Pi.zero_apply]
  refine ⟨fun ⟨hxP, hxN, hr, hcon, hℓ, hu⟩ ↦
      ⟨hr, hxP, hxN, fun i ↦ sub_nonpos.mp (hcon i), hℓ, hu⟩,
    fun ⟨hr, hxP, hxN, hcon, hℓ, hu⟩ ↦
      ⟨hxP, hxN, hr, fun i ↦ sub_nonpos.mpr (hcon i), hℓ, hu⟩⟩

/-- **Antitonicity of `robLPUnboundedFeasibleSet` in the robustness level `r`**: when `0 ≤ A_δ`,
`0 ≤ b_δ`, and `r₁ ≤ r₂`, every split pair feasible at higher robustness level `r₂` remains
feasible at lower robustness level `r₁`. -/
theorem robLPUnboundedFeasibleSet_anti {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {r₁ r₂ : ℝ} (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ) (hr : r₁ ≤ r₂) :
    robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r₂ ⊆
      robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r₁ := by
  rintro ⟨xPos, xNeg⟩ ⟨hxPos, hxNeg, hcon⟩
  refine ⟨hxPos, hxNeg, fun i ↦ ?_⟩
  have h2 :
      (upperMatR A_c A_δ r₂ *ᵥ xPos - lowerMatR A_c A_δ r₂ *ᵥ xNeg - lowerVecR b_c b_δ r₂) i ≤
        0 := sub_nonpos.mpr (hcon i)
  rw [← sub_nonpos]
  change (upperMatR A_c A_δ r₁ *ᵥ xPos - lowerMatR A_c A_δ r₁ *ᵥ xNeg -
    lowerVecR b_c b_δ r₁) i ≤ 0
  rw [upperMatR_mulVec_sub_lowerMatR_mulVec_sub_lowerVecR] at h2 ⊢
  have hAp : 0 ≤ (A_δ *ᵥ xPos) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hxPos j)
  have hAn : 0 ≤ (A_δ *ᵥ xNeg) i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hxNeg j)
  have hsum_nn : 0 ≤ (A_δ *ᵥ xPos) i + (A_δ *ᵥ xNeg) i + b_δ i :=
    add_nonneg (add_nonneg hAp hAn) (hb i)
  have hmul :
      r₁ * ((A_δ *ᵥ xPos) i + (A_δ *ᵥ xNeg) i + b_δ i) ≤
        r₂ * ((A_δ *ᵥ xPos) i + (A_δ *ᵥ xNeg) i + b_δ i) :=
    mul_le_mul_of_nonneg_right hr hsum_nn
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
  linarith

/-- **Antitonicity of `robLPFeasibleSet` in the robustness level `r`**: when `0 ≤ A_δ`, `0 ≤ b_δ`,
and `r₁ ≤ r₂`, `robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r₂ ⊆
robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r₁`. -/
theorem robLPFeasibleSet_anti {m n : Type*} [Fintype n] {A_c A_δ : Matrix m n ℝ}
    {b_c b_δ : m → ℝ} {ℓ u : n → ℝ} {r₁ r₂ : ℝ} (hA : 0 ≤ A_δ) (hb : 0 ≤ b_δ)
    (hr : r₁ ≤ r₂) :
    robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r₂ ⊆ robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r₁ := by
  intro q hq
  have hq' := robLPUnboundedFeasibleSet_anti hA hb hr
    (robLPFeasibleSet_subset_unbounded A_c A_δ b_c b_δ ℓ u r₂ hq)
  exact ⟨hq'.1, hq'.2.1, hq'.2.2, hq.2.2.2⟩

/-- For any fixed robustness level `r : ℝ`, `robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r` is a
convex subset of `(n → ℝ) × (n → ℝ)`. -/
theorem convex_robLPUnboundedFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (r : ℝ) :
    Convex ℝ (robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r) := by
  intro q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc₁ (hq₁.1 j)) (mul_nonneg hc₂ (hq₂.1 j))
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc₁ (hq₁.2.1 j)) (mul_nonneg hc₂ (hq₂.2.1 j))
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hq₁.2.2 i) hc₁
    have h2 := mul_le_mul_of_nonneg_left (hq₂.2.2 i) hc₂
    simp only [Pi.sub_apply] at h1 h2
    have hcomb : c₁ * lowerVecR b_c b_δ r i + c₂ * lowerVecR b_c b_δ r i =
        lowerVecR b_c b_δ r i := by linear_combination lowerVecR b_c b_δ r i * hsum
    linarith

/-- For any fixed robustness level `r : ℝ`, `robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r` is a convex
subset of `(n → ℝ) × (n → ℝ)`. -/
theorem convex_robLPFeasibleSet {m n : Type*} [Fintype n] (A_c A_δ : Matrix m n ℝ)
    (b_c b_δ : m → ℝ) (ℓ u : n → ℝ) (r : ℝ) :
    Convex ℝ (robLPFeasibleSet A_c A_δ b_c b_δ ℓ u r) := by
  intro q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
  have hunb := convex_robLPUnboundedFeasibleSet A_c A_δ b_c b_δ r
    (robLPFeasibleSet_subset_unbounded A_c A_δ b_c b_δ ℓ u r hq₁)
    (robLPFeasibleSet_subset_unbounded A_c A_δ b_c b_δ ℓ u r hq₂) hc₁ hc₂ hsum
  refine ⟨hunb.1, hunb.2.1, hunb.2.2, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hq₁.2.2.2.1 j) hc₁
    have h2 := mul_le_mul_of_nonneg_left (hq₂.2.2.2.1 j) hc₂
    simp only [Pi.sub_apply] at h1 h2
    have hcomb : c₁ * ℓ j + c₂ * ℓ j = ℓ j := by linear_combination ℓ j * hsum
    linarith
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hq₁.2.2.2.2 j) hc₁
    have h2 := mul_le_mul_of_nonneg_left (hq₂.2.2.2.2 j) hc₂
    simp only [Pi.sub_apply] at h1 h2
    have hcomb : c₁ * u j + c₂ * u j = u j := by linear_combination u j * hsum
    linarith

end InverseRobustQCQP

/-! ### Concrete `2 × 2` interval-matrix benchmarks on `Fin 2` -/

section Fin2Benchmarks

/-- Lower `2 × 2` endpoint matrix `!![1, -1; 0, 1]` for the strongly solvable benchmark. -/
def solvMatLo : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]

/-- Upper `2 × 2` endpoint matrix `!![2, 0; 1, 2]` for the strongly solvable benchmark. -/
def solvMatHi : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 2]

/-- Lower right-hand side `![3, 4]` for the strongly solvable benchmark. -/
def solvRhsLo : Fin 2 → ℝ := ![3, 4]

/-- Upper right-hand side `![5, 6]` for the strongly solvable benchmark. -/
def solvRhsHi : Fin 2 → ℝ := ![5, 6]

/-- Concrete `2 × 2` non-degenerate interval linear system `[solvMatLo, solvMatHi] x ≤
[solvRhsLo, solvRhsHi]` with mixed-sign entries where `x = ![1, -1]` is a strong solution (and
hence the system is strongly solvable) and `(![1, 0], ![0, 1], 1)` is feasible for the associated
inverse-robust QCQP at full robustness level `r = 1`. -/
theorem exists_fin2_strongSolution_and_irQCQP_witness :
    solvMatLo ≤ solvMatHi ∧ solvRhsLo ≤ solvRhsHi ∧
      IsStrongSolution solvMatLo solvMatHi solvRhsLo solvRhsHi ![1, -1] ∧
      IsStronglySolvable solvMatLo solvMatHi solvRhsLo solvRhsHi ∧
      ((![1, 0], ![0, 1], (1 : ℝ)) ∈
        irQCQPFeasibleSet (centerMatrix solvMatLo solvMatHi) (offsetMatrix solvMatLo solvMatHi)
          (centerVec solvRhsLo solvRhsHi) (offsetVec solvRhsLo solvRhsHi) ![-2, -2] ![2, 2]) := by
  have hA : solvMatLo ≤ solvMatHi := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [solvMatLo, solvMatHi]
  have hb : solvRhsLo ≤ solvRhsHi := by
    intro i
    fin_cases i <;> norm_num [solvRhsLo, solvRhsHi]
  have hx : IsStrongSolution solvMatLo solvMatHi solvRhsLo solvRhsHi ![1, -1] := by
    rw [isStrongSolution_iff_vecPos_vecNeg hA hb]
    intro i
    fin_cases i <;>
      · simp only [solvMatLo, solvMatHi, solvRhsLo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Pi.sub_apply, vecPos_apply, vecNeg_apply, of_apply, cons_val_zero, cons_val_one,
          cons_val_fin_one]
        norm_num
  have hqcqp :
      (![1, 0], ![0, 1], (1 : ℝ)) ∈
        irQCQPFeasibleSet (centerMatrix solvMatLo solvMatHi) (offsetMatrix solvMatLo solvMatHi)
          (centerVec solvRhsLo solvRhsHi) (offsetVec solvRhsLo solvRhsHi) ![-2, -2] ![2, 2] := by
    rw [mem_irQCQPFeasibleSet_iff_mem_robLPFeasibleSet]
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [mem_robLPFeasibleSet_iff, upperMatR_def, lowerMatR_def, lowerVecR_def]
    simp only [one_smul, centerMatrix_add_offsetMatrix, centerMatrix_sub_offsetMatrix,
      centerVec_sub_offsetVec]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num,
      fun i ↦ ?_, fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩
    fin_cases i <;>
      · simp only [solvMatLo, solvMatHi, solvRhsLo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Pi.sub_apply, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
        norm_num
  exact ⟨hA, hb, hx, hx.isStronglySolvable, hqcqp⟩

/-- Lower `2 × 2` endpoint matrix `!![-1, 0; -1, 0]` for the conflicting-scenario benchmark. -/
def unsolvMatLo : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; -1, 0]

/-- Upper `2 × 2` endpoint matrix `!![1, 0; 1, 0]` for the conflicting-scenario benchmark. -/
def unsolvMatHi : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]

/-- Right-hand side `![-1, -1]` for the conflicting-scenario benchmark. -/
def unsolvRhs : Fin 2 → ℝ := ![-1, -1]

/-- Concrete `2 × 2` interval linear system demonstrating Rohn's dichotomy: both extreme scenarios
`unsolvMatLo *ᵥ x ≤ unsolvRhs` (`x = ![1, 0]`) and `unsolvMatHi *ᵥ x ≤ unsolvRhs` (`x = ![-1, 0]`)
are individually feasible in `intervalMatrix unsolvMatLo unsolvMatHi`, yet no single vector solves
both simultaneously and the midpoint realization `centerMatrix = 0` is infeasible, so strong
solvability and strong solutions both fail. -/
theorem fin2_not_isStronglySolvable_and_no_strongSolution :
    unsolvMatLo ≤ unsolvMatHi ∧
      (∃ x : Fin 2 → ℝ, unsolvMatLo *ᵥ x ≤ unsolvRhs) ∧
      (∃ x : Fin 2 → ℝ, unsolvMatHi *ᵥ x ≤ unsolvRhs) ∧
      ¬ IsStronglySolvable unsolvMatLo unsolvMatHi unsolvRhs unsolvRhs ∧
      ¬ ∃ x : Fin 2 → ℝ, IsStrongSolution unsolvMatLo unsolvMatHi unsolvRhs unsolvRhs x := by
  have hA : unsolvMatLo ≤ unsolvMatHi := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [unsolvMatLo, unsolvMatHi]
  have hLo : ∃ x : Fin 2 → ℝ, unsolvMatLo *ᵥ x ≤ unsolvRhs := by
    refine ⟨![1, 0], fun i ↦ ?_⟩
    fin_cases i <;>
      · simp only [unsolvMatLo, unsolvRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one]
        norm_num
  have hHi : ∃ x : Fin 2 → ℝ, unsolvMatHi *ᵥ x ≤ unsolvRhs := by
    refine ⟨![-1, 0], fun i ↦ ?_⟩
    fin_cases i <;>
      · simp only [unsolvMatHi, unsolvRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one]
        norm_num
  have hnot_strong :
      ¬ ∃ x : Fin 2 → ℝ, IsStrongSolution unsolvMatLo unsolvMatHi unsolvRhs unsolvRhs x := by
    rintro ⟨x, hx⟩
    have hxLo := hx unsolvMatLo ⟨le_rfl, hA⟩ unsolvRhs ⟨le_rfl, le_rfl⟩ 0
    have hxHi := hx unsolvMatHi ⟨hA, le_rfl⟩ unsolvRhs ⟨le_rfl, le_rfl⟩ 0
    simp only [unsolvMatLo, unsolvMatHi, unsolvRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one, cons_val_fin_one] at hxLo hxHi
    linarith
  exact ⟨hA, hLo, hHi,
    mt isStronglySolvable_iff_exists_isStrongSolution.mp hnot_strong, hnot_strong⟩

end Fin2Benchmarks

/-! ### Bridge to canonical `NumericalAnalysis.IntervalMatrix` -/

section NumericalAnalysisBridge

/-- Embed a nonempty interval `[A_lo, A_hi]` (`A_lo ≤ A_hi`) into
`NumericalAnalysis.IntervalMatrix`. -/
def toNumericalIntervalMatrix {m n : Type*} {A_lo A_hi : Matrix m n ℝ} (hA : A_lo ≤ A_hi) :
    NumericalAnalysis.IntervalMatrix m n :=
  ⟨A_lo, A_hi, hA⟩

/-- Membership in `toNumericalIntervalMatrix hA` agrees with membership in `intervalMatrix`. -/
@[simp] theorem mem_toNumericalIntervalMatrix_iff {m n : Type*} {A_lo A_hi A : Matrix m n ℝ}
    (hA : A_lo ≤ A_hi) : (toNumericalIntervalMatrix hA).mem A ↔ A ∈ intervalMatrix A_lo A_hi :=
  ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩, fun ⟨hlo, hhi⟩ i j ↦ ⟨hlo i j, hhi i j⟩⟩

/-- Midpoint of `toNumericalIntervalMatrix hA` equals `centerMatrix A_lo A_hi`. -/
@[simp] theorem toNumericalIntervalMatrix_mid {m n : Type*} {A_lo A_hi : Matrix m n ℝ}
    (hA : A_lo ≤ A_hi) : (toNumericalIntervalMatrix hA).mid = centerMatrix A_lo A_hi := by
  ext i j; simp only [NumericalAnalysis.IntervalMatrix.mid_apply, toNumericalIntervalMatrix,
    centerMatrix_apply]; ring

/-- Radius of `toNumericalIntervalMatrix hA` equals `offsetMatrix A_lo A_hi`. -/
@[simp] theorem toNumericalIntervalMatrix_rad {m n : Type*} {A_lo A_hi : Matrix m n ℝ}
    (hA : A_lo ≤ A_hi) : (toNumericalIntervalMatrix hA).rad = offsetMatrix A_lo A_hi := by
  ext i j; simp only [NumericalAnalysis.IntervalMatrix.rad_apply, toNumericalIntervalMatrix,
    offsetMatrix_apply]; ring

/-- Membership in `ofMidRad M R hR` agrees with `intervalMatrix (M - R) (M + R)`. -/
theorem mem_ofMidRad_iff_mem_intervalMatrix {m n : Type*} {M R A : Matrix m n ℝ}
    (hR : ∀ i j, 0 ≤ R i j) :
    (NumericalAnalysis.IntervalMatrix.ofMidRad M R hR).mem A ↔
      A ∈ intervalMatrix (M - R) (M + R) :=
  ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩, fun ⟨hlo, hhi⟩ i j ↦ ⟨hlo i j, hhi i j⟩⟩

/-- Rohn's strong solvability theorem on `NumericalAnalysis.IntervalMatrix`. -/
theorem exists_isStrongSolution_of_numericalIntervalMatrix {m n : Type*} [Finite m] [Fintype n]
    (A : NumericalAnalysis.IntervalMatrix m n) {b_lo b_hi : m → ℝ}
    (h : IsStronglySolvable A.lo A.hi b_lo b_hi) :
    ∃ x : n → ℝ, IsStrongSolution A.lo A.hi b_lo b_hi x :=
  exists_isStrongSolution_of_isStronglySolvable h

/-- Rohn's center-offset strong-solution characterization on `NumericalAnalysis.IntervalMatrix`. -/
theorem isStrongSolution_numericalIntervalMatrix_iff_center_offset {m n : Type*} [Fintype n]
    (A : NumericalAnalysis.IntervalMatrix m n) {b_lo b_hi : m → ℝ} (hb : b_lo ≤ b_hi) {x : n → ℝ} :
    IsStrongSolution A.lo A.hi b_lo b_hi x ↔
      A.mid *ᵥ x - centerVec b_lo b_hi ≤ -(A.rad *ᵥ |x|) - offsetVec b_lo b_hi := by
  rw [show A.mid = centerMatrix A.lo A.hi from toNumericalIntervalMatrix_mid A.le,
    show A.rad = offsetMatrix A.lo A.hi from toNumericalIntervalMatrix_rad A.le]
  exact isStrongSolution_iff_center_offset A.le hb

/-- Rohn's existential split strong-solution characterization on
`NumericalAnalysis.IntervalMatrix`. -/
theorem isStrongSolution_numericalIntervalMatrix_iff_exists_split {m n : Type*} [Fintype n]
    (A : NumericalAnalysis.IntervalMatrix m n) {b_lo b_hi : m → ℝ} (hb : b_lo ≤ b_hi) {x : n → ℝ} :
    IsStrongSolution A.lo A.hi b_lo b_hi x ↔
      ∃ xPos xNeg : n → ℝ,
        x = xPos - xNeg ∧ 0 ≤ xPos ∧ 0 ≤ xNeg ∧ A.hi *ᵥ xPos - A.lo *ᵥ xNeg ≤ b_lo :=
  isStrongSolution_iff_exists_split A.le hb

end NumericalAnalysisBridge

end Papers.arxiv_2601_17750
