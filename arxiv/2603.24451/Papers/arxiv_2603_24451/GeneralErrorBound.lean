module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Driscoll, Sigal Gottlieb, Zachary J.
   Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens, "Stable
   corrections for perturbed diagonally implicit Runge--Kutta methods", arXiv:2603.24451,
   https://arxiv.org/abs/2603.24451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_24451.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Stage Error Bound, Convergence, and Explicit-First-Stage Counterexample

General `s`-stage internal error propagation, single-step and `N`-step error growth bounds for
perturbed diagonally implicit Runge–Kutta (DIRK) schemes on real inner product spaces, plus a
smooth contractive counterexample showing that an explicit first stage (`a_{11} = 0`) breaks
uniform `L`-independent stage error bounds.

## Main declarations
- `Papers.arxiv_2603_24451.diagMatrixPart`, `Papers.arxiv_2603_24451.absMatrix`,
  `Papers.arxiv_2603_24451.onesVec`, `Papers.arxiv_2603_24451.stagePropMatrix`,
  `Papers.arxiv_2603_24451.stageK`, `Papers.arxiv_2603_24451.stageC`,
  `Papers.arxiv_2603_24451.errorTheta`, `Papers.arxiv_2603_24451.errorOmega`.
- `Papers.arxiv_2603_24451.matrix_inv_eq_zero_of_lt`,
  `Papers.arxiv_2603_24451.stagePropMatrix_eq_zero_of_le`,
  `Papers.arxiv_2603_24451.abs_one_sub_sub_diagMatrixPart_mul_inv_apply`,
  `Papers.arxiv_2603_24451.stagePropMatrix_pow_self`,
  `Papers.arxiv_2603_24451.geom_sum_stagePropMatrix_mul_one_sub`,
  `Papers.arxiv_2603_24451.geom_sum_stagePropMatrix_mul_one_add`.
- `Papers.arxiv_2603_24451.lemma2_norm_stage_error_le`,
  `Papers.arxiv_2603_24451.edirkCounterexampleTableau`, `Papers.arxiv_2603_24451.edirkField`,
  `Papers.arxiv_2603_24451.edirk_counterexample_unbounded_stage_error`.
- `Papers.arxiv_2603_24451.norm_step_error_le_general`,
  `Papers.arxiv_2603_24451.norm_step_error_le_of_mul_le_general`,
  `Papers.arxiv_2603_24451.thm1_norm_step_error_le`,
  `Papers.arxiv_2603_24451.thm1_norm_step_error_le_of_mul_le`,
  `Papers.arxiv_2603_24451.thm1_norm_step_error_le_of_large_dt`,
  `Papers.arxiv_2603_24451.norm_rollout_error_le`,
  `Papers.arxiv_2603_24451.norm_rollout_error_le_of_mul_le`,
  `Papers.arxiv_2603_24451.exists_nondegenerate_thm1_instance`.

## Source correspondence
- `main.tex` (`arXiv:2603.24451`, Section 2.2, Section 4, Section 7):
  - `main.tex:675-683, 734-764, 788-796`: `diagMatrixPart`, `absMatrix`, `onesVec`,
    `stagePropMatrix`, `stageK`, `stageC`, `errorTheta`, `errorOmega`, triangular/Neumann lemmas.
  - `\label{lem2}`, `\label{StageErrorBound}` (`main.tex:664-769`): `lemma2_norm_stage_error_le`.
  - `main.tex:722-723`: `edirkCounterexampleTableau`, `edirkField`,
    `edirk_counterexample_unbounded_stage_error`, `edirk_counterexample_violates_stage_bound`.
  - `\label{thm:FinalConv}`, `\label{ErrorGrowth2}` (`main.tex:780-844`):
    `norm_step_error_le_general`, `norm_step_error_le_of_mul_le_general`, `thm1_norm_step_error_le`,
    `thm1_norm_step_error_le_of_mul_le`, `thm1_norm_step_error_le_of_large_dt`.
  - `main.tex:1199-1203, 2198-2206`: `norm_rollout_sub_le_of_step`, `norm_rollout_error_le`,
    `norm_rollout_error_le_of_mul_le`, `exists_nondegenerate_thm1_instance`.

## Formalization Notes
In `main.tex:722-723`, a parenthetical remark suggests treating an explicit first stage (`a_{11}=0`)
separately. When `a_{11} = 0`, `A` is singular and coupled stages depend on `f(z_n) - f(y_n)`,
breaking any `L`-independent bound `K_i` (`edirk_counterexample_unbounded_stage_error`). Strict
diagonal positivity `HasPositiveDiag T` restores invertibility and `lemma2_norm_stage_error_le`.
-/

public section
namespace Papers.arxiv_2603_24451
open scoped Matrix

/-! ### Matrix and Tableau Propagation Constants -/
section PropagationConstants
variable {s : ℕ}
/-- Diagonal matrix extraction `Â = diag(a_{11}, …, a_{ss})` of a square real matrix `A`. -/
def diagMatrixPart (A : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.diagonal (Matrix.diag A)
/-- Definitional equality unfolding `diagMatrixPart`. -/
lemma diagMatrixPart_def (A : Matrix (Fin s) (Fin s) ℝ) :
    diagMatrixPart A = Matrix.diagonal (Matrix.diag A) := by rfl
/-- Entrywise evaluation of `diagMatrixPart`. -/
@[simp, grind =] lemma diagMatrixPart_apply (A : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) :
    diagMatrixPart A i j = if i = j then A i i else 0 := by
  simp [diagMatrixPart_def, Matrix.diagonal_apply]
/-- Matrix-vector product evaluation `(diagMatrixPart A *ᵥ v) i = A i i * v i`. -/
lemma diagMatrixPart_mulVec_apply (A : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → ℝ) (i : Fin s) :
    (diagMatrixPart A *ᵥ v) i = A i i * v i := by simp [diagMatrixPart_def, Matrix.mulVec_diagonal]
/-- Componentwise absolute value `|M|` of a real matrix `M`. -/
def absMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun i j ↦ |M i j|
/-- Definitional equality unfolding `absMatrix`. -/
lemma absMatrix_def {m n : Type*} (M : Matrix m n ℝ) :
    absMatrix M = Matrix.of fun i j ↦ |M i j| := by rfl
/-- Entrywise evaluation of `absMatrix`. -/
@[simp, grind =] lemma absMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    absMatrix M i j = |M i j| := by rfl
/-- Every entry of `absMatrix M` is non-negative. -/
theorem absMatrix_nonneg {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ absMatrix M i j := by simp
/-- All-ones vector `e = (1, …, 1)` in `Fin s → ℝ`. -/
def onesVec (s : ℕ) : Fin s → ℝ := fun _ ↦ 1
/-- Definitional equality unfolding `onesVec`. -/
lemma onesVec_def (s : ℕ) : onesVec s = fun _ ↦ 1 := by rfl
/-- Componentwise evaluation of `onesVec`. -/
@[simp, grind =] lemma onesVec_apply (s : ℕ) (i : Fin s) : onesVec s i = 1 := by rfl
/-- Entrywise non-negative stage error propagation matrix `P = |(A - Â) A⁻¹|` of `T`. -/
noncomputable def stagePropMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  absMatrix ((T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹)
/-- Definitional equality unfolding `stagePropMatrix`. -/
lemma stagePropMatrix_def (T : ButcherTableau s) :
    stagePropMatrix T = absMatrix ((T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹) := by rfl
/-- Entrywise evaluation of `stagePropMatrix`. -/
lemma stagePropMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    stagePropMatrix T i j = |((T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹) i j| := by rfl
/-- Every entry of `stagePropMatrix T` is non-negative. -/
theorem stagePropMatrix_nonneg (T : ButcherTableau s) (i j : Fin s) :
    0 ≤ stagePropMatrix T i j := by rw [stagePropMatrix_def]; exact absMatrix_nonneg _ i j
/-- Every matrix power of `stagePropMatrix T` has non-negative entries. -/
theorem stagePropMatrix_pow_nonneg (T : ButcherTableau s) :
    ∀ (ℓ : ℕ) (i j : Fin s), 0 ≤ (stagePropMatrix T ^ ℓ) i j
  | 0, _, _ => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | ℓ + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (stagePropMatrix_pow_nonneg T ℓ i k) (stagePropMatrix_nonneg T k j)
/-- Stage initial-error amplification factor `K_i = 1 + 2 ((∑_{ℓ=1}^{s-1} P^ℓ) e)_i`. -/
noncomputable def stageK (T : ButcherTableau s) (i : Fin s) : ℝ :=
  1 + 2 * ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ onesVec s) i
/-- Definitional equality unfolding `stageK`. -/
lemma stageK_def (T : ButcherTableau s) : stageK T =
    fun i ↦ 1 + 2 * ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ onesVec s) i := by rfl
/-- Componentwise evaluation of `stageK`. -/
lemma stageK_apply (T : ButcherTableau s) (i : Fin s) :
    stageK T i = 1 + 2 * ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ onesVec s) i := by rfl
/-- Every stage amplification factor satisfies `1 ≤ stageK T i`. -/
theorem one_le_stageK (T : ButcherTableau s) (i : Fin s) : 1 ≤ stageK T i := by
  rw [stageK_apply]
  have h : 0 ≤ ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ onesVec s) i := by
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Matrix.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun ℓ _ ↦ stagePropMatrix_pow_nonneg T ℓ i j
  linarith
/-- Every stage amplification factor `stageK T i` is strictly positive. -/
theorem stageK_pos (T : ButcherTableau s) (i : Fin s) : 0 < stageK T i := by
  linarith [one_le_stageK T i]
/-- Stage perturbation accumulation constant `C_i = a_{ii} h_i + 2 ((∑_{ℓ=1}^{s-1} P^ℓ) Â h)_i`. -/
noncomputable def stageC (T : ButcherTableau s) (hBound : Fin s → ℝ) (i : Fin s) : ℝ :=
  T.matrix i i * hBound i +
    2 * ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) i
/-- Definitional equality unfolding `stageC`. -/
lemma stageC_def (T : ButcherTableau s) (hBound : Fin s → ℝ) : stageC T hBound = fun i ↦
    T.matrix i i * hBound i + 2 * ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ
      (diagMatrixPart T.matrix *ᵥ hBound)) i := by rfl
/-- Componentwise evaluation of `stageC`. -/
lemma stageC_apply (T : ButcherTableau s) (hBound : Fin s → ℝ) (i : Fin s) : stageC T hBound i =
    T.matrix i i * hBound i + 2 * ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ
      (diagMatrixPart T.matrix *ᵥ hBound)) i := by rfl
/-- At zero perturbation bound `hBound = 0`, `stageC T 0` vanishes identically. -/
@[simp, grind =] theorem stageC_zero (T : ButcherTableau s) (i : Fin s) :
    stageC T 0 i = 0 := by simp [stageC_apply]
/-- Non-negativity of `stageC T hBound i` when `0 ≤ a_{jj}` and `0 ≤ hBound j` for all stages. -/
theorem stageC_nonneg (T : ButcherTableau s) {hBound : Fin s → ℝ}
    (ha : ∀ j : Fin s, 0 ≤ T.matrix j j) (hh : ∀ j : Fin s, 0 ≤ hBound j) (i : Fin s) :
    0 ≤ stageC T hBound i := by
  rw [stageC_apply]
  have h2 : 0 ≤ ((∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) *ᵥ
      (diagMatrixPart T.matrix *ᵥ hBound)) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
    · rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun ℓ _ ↦ stagePropMatrix_pow_nonneg T ℓ i j
    · rw [diagMatrixPart_mulVec_apply]; exact mul_nonneg (ha j) (hh j)
  linarith [mul_nonneg (ha i) (hh i)]
/-- Linear perturbation error growth coefficient `Θ = ∑_i ε_i b_i a_{ii} K_i`. -/
noncomputable def errorTheta (T : ButcherTableau s) (ε : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ε i * T.weights i * T.matrix i i * stageK T i
/-- Definitional equality unfolding `errorTheta`. -/
lemma errorTheta_def (T : ButcherTableau s) (ε : Fin s → ℝ) :
    errorTheta T ε = ∑ i : Fin s, ε i * T.weights i * T.matrix i i * stageK T i := by rfl
/-- Non-negativity of `errorTheta T ε` for non-negative `ε`, weights `b`, and diagonal `a_{ii}`. -/
theorem errorTheta_nonneg (T : ButcherTableau s) {ε : Fin s → ℝ}
    (hε : ∀ i : Fin s, 0 ≤ ε i) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (ha : ∀ i : Fin s, 0 ≤ T.matrix i i) : 0 ≤ errorTheta T ε := by
  rw [errorTheta_def]; exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hε i) (hb i)) (ha i)) (stageK_pos T i).le
/-- Quadratic perturbation error growth coefficient `Ω = ∑_i ε_i b_i a_{ii} C_i`. -/
noncomputable def errorOmega (T : ButcherTableau s) (ε hBound : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ε i * T.weights i * T.matrix i i * stageC T hBound i
/-- Definitional equality unfolding `errorOmega`. -/
lemma errorOmega_def (T : ButcherTableau s) (ε hBound : Fin s → ℝ) :
    errorOmega T ε hBound = ∑ i : Fin s, ε i * T.weights i * T.matrix i i * stageC T hBound i := by
  rfl
/-- Non-negativity of `errorOmega T ε hBound` under non-negative stage bounds and coefficients. -/
theorem errorOmega_nonneg (T : ButcherTableau s) {ε hBound : Fin s → ℝ}
    (hε : ∀ i : Fin s, 0 ≤ ε i) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (ha : ∀ i : Fin s, 0 ≤ T.matrix i i) (hh : ∀ i : Fin s, 0 ≤ hBound i) :
    0 ≤ errorOmega T ε hBound := by
  rw [errorOmega_def]; exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hε i) (hb i)) (ha i)) (stageC_nonneg T ha hh i)
/-- Because `0 < stageK T i`, vanishing of `errorTheta T ε` under non-negative `ε`, `b`, and
`a_{ii}` forces `ε_i b_i a_{ii} = 0` and hence `errorOmega T ε hBound = 0`. -/
theorem errorOmega_eq_zero_of_errorTheta_eq_zero (T : ButcherTableau s) {ε hBound : Fin s → ℝ}
    (hε : ∀ i : Fin s, 0 ≤ ε i) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (ha : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθ : errorTheta T ε = 0) :
    errorOmega T ε hBound = 0 := by
  rw [errorTheta_def] at hθ
  have hz : ∀ i : Fin s, ε i * T.weights i * T.matrix i i * stageK T i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hε j) (hb j)) (ha j)) (stageK_pos T j).le).mp hθ i
        (Finset.mem_univ i)
  rw [errorOmega_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(mul_eq_zero.mp (hz i)).resolve_right (stageK_pos T i).ne', zero_mul]
end PropagationConstants

/-! ### Strict Lower Triangularity, Nilpotency, and Truncated Neumann Series -/
section TriangularNilpotent
variable {s : ℕ} {T : ButcherTableau s}
/-- For a diagonally implicit Butcher tableau with positive diagonal, `T.matrix⁻¹` is lower
triangular (`i < j → T.matrix⁻¹ i j = 0`). -/
theorem matrix_inv_eq_zero_of_lt (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T)
    {i j : Fin s} (hij : i < j) : T.matrix⁻¹ i j = 0 := by
  let _ : Invertible T.matrix := Matrix.invertibleOfIsUnitDet T.matrix (hpos.isUnit_det hdirk)
  have htri : T.matrix.BlockTriangular OrderDual.toDual := fun _ _ hlt ↦ hdirk _ _ hlt
  exact Matrix.blockTriangular_inv_of_blockTriangular htri hij
/-- Strict lower triangularity of `(A - Â) A⁻¹` (`i ≤ j → ((A - Â) A⁻¹)_{ij} = 0`). -/
theorem sub_diagMatrixPart_mul_inv_eq_zero_of_le (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) {i j : Fin s} (hij : i ≤ j) :
    ((T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹) i j = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · rw [matrix_inv_eq_zero_of_lt hdirk hpos (lt_of_lt_of_le hlt hij), mul_zero]
  · simp [Matrix.sub_apply, diagMatrixPart_apply]
  · simp [Matrix.sub_apply, diagMatrixPart_apply, hgt.ne, hdirk i k hgt]
/-- Strict lower triangularity of `stagePropMatrix T`: `stagePropMatrix T i j = 0` for `i ≤ j`. -/
theorem stagePropMatrix_eq_zero_of_le (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T)
    {i j : Fin s} (hij : i ≤ j) : stagePropMatrix T i j = 0 := by
  rw [stagePropMatrix_apply, sub_diagMatrixPart_mul_inv_eq_zero_of_le hdirk hpos hij, abs_zero]
/-- Exact entrywise modulus identity `|(I - (A - Â) A⁻¹) i j| = (I + P) i j`. -/
theorem abs_one_sub_sub_diagMatrixPart_mul_inv_apply (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (i j : Fin s) :
    |(1 - (T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹) i j| =
      (1 + stagePropMatrix T) i j := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
      sub_diagMatrixPart_mul_inv_eq_zero_of_le hdirk hpos le_rfl,
      stagePropMatrix_eq_zero_of_le hdirk hpos le_rfl, sub_zero, abs_one, add_zero]
  · rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hij, zero_sub, zero_add, abs_neg,
      stagePropMatrix_apply]
/-- Band-vanishing of powers of `stagePropMatrix T`: `(P ^ ℓ) i j = 0` whenever `i.1 < j.1 + ℓ`. -/
theorem stagePropMatrix_pow_eq_zero_of_lt_add (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) :
    ∀ (ℓ : ℕ) {i j : Fin s}, i.1 < j.1 + ℓ → (stagePropMatrix T ^ ℓ) i j = 0
  | 0, _, _, hij => by rw [pow_zero, Matrix.one_apply_ne (fun h ↦ by subst h; omega)]
  | ℓ + 1, _, j, hij => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k ≤ j
    · rw [stagePropMatrix_eq_zero_of_le hdirk hpos hkj, mul_zero]
    · have _ : j.1 + 1 ≤ k.1 := not_le.mp hkj
      rw [stagePropMatrix_pow_eq_zero_of_lt_add hdirk hpos ℓ (by omega), zero_mul]
/-- Powers `stagePropMatrix T ^ ℓ` vanish identically for all `s ≤ ℓ`. -/
theorem stagePropMatrix_pow_eq_zero_of_le (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) {ℓ : ℕ} (hℓ : s ≤ ℓ) : stagePropMatrix T ^ ℓ = 0 := by
  ext i j; exact stagePropMatrix_pow_eq_zero_of_lt_add hdirk hpos ℓ (by omega)
/-- Nilpotency `stagePropMatrix T ^ s = 0` at the stage count `s`. -/
theorem stagePropMatrix_pow_self (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) :
    stagePropMatrix T ^ s = 0 := by exact stagePropMatrix_pow_eq_zero_of_le hdirk hpos le_rfl
/-- Truncated Neumann-series inverse identity `(∑_{ℓ < s} P^ℓ) * (I - P) = I`. -/
theorem geom_sum_stagePropMatrix_mul_one_sub (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) :
    (∑ ℓ ∈ Finset.range s, stagePropMatrix T ^ ℓ) * (1 - stagePropMatrix T) = 1 := by
  rw [mul_sub, mul_one, Finset.sum_mul]; simp_rw [← pow_succ]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext i; exact Fin.elim0 i
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [Finset.sum_range_succ', pow_zero, Finset.sum_range_succ,
      stagePropMatrix_pow_self hdirk hpos, add_zero]; abel
/-- Truncated Cayley–Neumann identity `(∑_{ℓ < s} P^ℓ) * (I + P) = I + 2 • ∑_{ℓ=1}^{s-1} P^ℓ`. -/
theorem geom_sum_stagePropMatrix_mul_one_add (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) :
    (∑ ℓ ∈ Finset.range s, stagePropMatrix T ^ ℓ) * (1 + stagePropMatrix T) =
      1 + 2 • ∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext i; exact Fin.elim0 i
  · have hsplit : (1 : Matrix (Fin s) (Fin s) ℝ) + stagePropMatrix T =
        (1 - stagePropMatrix T) + 2 • stagePropMatrix T := by rw [two_smul]; abel
    rw [hsplit, mul_add, geom_sum_stagePropMatrix_mul_one_sub hdirk hpos, mul_smul_comm,
      Finset.sum_mul]; congr 2; simp_rw [← pow_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [Finset.sum_range_succ, stagePropMatrix_pow_self hdirk hpos, add_zero]
    have hIco : Finset.Ico 1 (m + 1) = (Finset.range m).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun _ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_map]; rfl
end TriangularNilpotent

/-! ### General Internal Stage Error Bound -/
section StageErrorBound
variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Internal stage error bound for mixed-accuracy / perturbed DIRK schemes under strict diagonal
positivity `HasPositiveDiag T`:
`‖zStage i - yStage i‖ ≤ stageK T i * ‖z_n - y_n‖ + dt * stageC T hBound i`. -/
theorem lemma2_norm_stage_error_le {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) {f fApprox : H → H} (hcontr : IsContractive f) {dt : ℝ}
    (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin s → H} {hBound : Fin s → ℝ}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) (i : Fin s) :
    ‖zStage i - yStage i‖ ≤ stageK T i * ‖z_n - y_n‖ + dt * stageC T hBound i := by
  let d0 : H := z_n - y_n; let eStage : Fin s → H := fun k ↦ zStage k - yStage k
  let ψ : Fin s → H := fun k ↦ dt • (f (zStage k) - f (yStage k))
  let q : Fin s → H := fun k ↦ (dt * T.matrix k k) • perturbation f fApprox (yStage k)
  let R : Matrix (Fin s) (Fin s) ℝ := (T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹
  let P : Matrix (Fin s) (Fin s) ℝ := stagePropMatrix T
  have heq : ∀ k : Fin s, (∑ j : Fin s, T.matrix k j • ψ j) = eStage k - d0 - q k := fun k ↦ by
    have hk := stage_error_eq_sum_univ hdirk hz hy k
    have hsum : dt • (∑ j : Fin s, T.matrix k j • (f (zStage j) - f (yStage j))) =
        ∑ j : Fin s, T.matrix k j • ψ j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_comm dt (T.matrix k j) _
    dsimp only [eStage, d0, q]; rw [hsum] at hk; rw [hk]; abel
  have hRA : ∀ k : Fin s, (∑ j : Fin s, (T.matrix k j - diagMatrixPart T.matrix k j) • ψ j) =
      ∑ m : Fin s, R k m • (eStage m - d0 - q m) := fun k ↦ by
    have hmul : R * T.matrix = T.matrix - diagMatrixPart T.matrix := by
      dsimp only [R]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hpos.isUnit_det hdirk), Matrix.mul_one]
    have hentry : ∀ j : Fin s, T.matrix k j - diagMatrixPart T.matrix k j =
        ∑ m : Fin s, R k m * T.matrix m j := fun j ↦ by
      simpa [Matrix.sub_apply, Matrix.mul_apply] using (congr_fun (congr_fun hmul k) j).symm
    simp_rw [hentry, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.smul_sum, heq m]
  have hcomp : ∀ k : Fin s, ‖eStage k‖ ≤ ((1 + P) *ᵥ onesVec s) k * ‖d0‖ +
      (P *ᵥ fun m ↦ ‖eStage m‖) k +
        dt * ((1 + P) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) k := fun k ↦ by
    have hmon := prop1_norm_sub_le_of_isContractive hcontr
      (mul_nonneg hdt (hpos.diag_nonneg k)) (yStage k) (zStage k)
    have hpsi_k : (dt * T.matrix k k) • (f (zStage k) - f (yStage k)) =
        ∑ j : Fin s, diagMatrixPart T.matrix k j • ψ j := by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [diagMatrixPart_apply, hjk.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp [diagMatrixPart_apply, ψ, smul_smul, mul_comm dt]
    have hident : eStage k - (dt * T.matrix k k) • (f (zStage k) - f (yStage k)) =
        (∑ m : Fin s, (1 - R) k m • d0) + (∑ m : Fin s, R k m • eStage m) +
          (∑ m : Fin s, (1 - R) k m • q m) := by
      have hed0 : eStage k = d0 + (∑ j : Fin s, T.matrix k j • ψ j) + q k := by rw [heq k]; abel
      have h1d0 : (∑ m : Fin s, (1 - R) k m • d0) = d0 - ∑ m : Fin s, R k m • d0 := by
        simp [Matrix.sub_apply, sub_smul, Matrix.one_apply]
      have h1q : (∑ m : Fin s, (1 - R) k m • q m) = q k - ∑ m : Fin s, R k m • q m := by
        simp [Matrix.sub_apply, sub_smul, Matrix.one_apply]
      have hcomb : (∑ j : Fin s, T.matrix k j • ψ j) -
          (∑ j : Fin s, diagMatrixPart T.matrix k j • ψ j) =
          (∑ m : Fin s, R k m • eStage m) - (∑ m : Fin s, R k m • d0) -
            ∑ m : Fin s, R k m • q m := by
        rw [← Finset.sum_sub_distrib]; simp_rw [← sub_smul]; rw [hRA k]
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [hpsi_k, hed0, h1d0, h1q]
      calc d0 + (∑ j : Fin s, T.matrix k j • ψ j) + q k -
            ∑ j : Fin s, diagMatrixPart T.matrix k j • ψ j
          = d0 + ((∑ j : Fin s, T.matrix k j • ψ j) -
              ∑ j : Fin s, diagMatrixPart T.matrix k j • ψ j) + q k := by abel
        _ = d0 + ((∑ m : Fin s, R k m • eStage m) - (∑ m : Fin s, R k m • d0) -
              ∑ m : Fin s, R k m • q m) + q k := by rw [hcomb]
        _ = (d0 - ∑ m : Fin s, R k m • d0) + (∑ m : Fin s, R k m • eStage m) +
              (q k - ∑ m : Fin s, R k m • q m) := by abel
    have h1R_abs : ∀ m : Fin s, |(1 - R) k m| = (1 + P) k m := fun m ↦
      abs_one_sub_sub_diagMatrixPart_mul_inv_apply hdirk hpos k m
    have hb1 : ‖∑ m : Fin s, (1 - R) k m • d0‖ ≤ ((1 + P) *ᵥ onesVec s) k * ‖d0‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs, h1R_abs m]
    have hb2 : ‖∑ m : Fin s, R k m • eStage m‖ ≤ (P *ᵥ fun m ↦ ‖eStage m‖) k := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_); simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs]; rfl
    have hb3 : ‖∑ m : Fin s, (1 - R) k m • q m‖ ≤
        dt * ((1 + P) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) k := by
      refine (norm_sum_le _ _).trans ?_
      have hqm : ∀ m : Fin s, ‖q m‖ ≤ dt * (diagMatrixPart T.matrix *ᵥ hBound) m := fun m ↦ by
        rw [diagMatrixPart_mulVec_apply, ← mul_assoc]; dsimp only [q]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdt (hpos.diag_nonneg m))]
        exact mul_le_mul_of_nonneg_left (hpert m) (mul_nonneg hdt (hpos.diag_nonneg m))
      refine (Finset.sum_le_sum (g := fun m ↦ (1 + P) k m *
        (dt * (diagMatrixPart T.matrix *ᵥ hBound) m)) fun m _ ↦ ?_).trans_eq ?_
      · rw [norm_smul, Real.norm_eq_abs, h1R_abs m]
        exact mul_le_mul_of_nonneg_left (hqm m) (h1R_abs m ▸ abs_nonneg _)
      · rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hmon' : ‖eStage k‖ ≤ ‖(∑ m : Fin s, (1 - R) k m • d0) +
        (∑ m : Fin s, R k m • eStage m) + ∑ m : Fin s, (1 - R) k m • q m‖ := by
      simpa [eStage, hident] using hmon
    linarith [hmon', norm_add_le ((∑ m : Fin s, (1 - R) k m • d0) +
      ∑ m : Fin s, R k m • eStage m) (∑ m : Fin s, (1 - R) k m • q m),
      norm_add_le (∑ m : Fin s, (1 - R) k m • d0) (∑ m : Fin s, R k m • eStage m), hb1, hb2, hb3]
  let N : Matrix (Fin s) (Fin s) ℝ := ∑ ℓ ∈ Finset.range s, P ^ ℓ
  let w : Fin s → ℝ := fun m ↦ ‖eStage m‖
  let rhs : Fin s → ℝ := fun k ↦
    ((1 + P) *ᵥ onesVec s) k * ‖d0‖ + dt * ((1 + P) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) k
  have h1Pw : ∀ k : Fin s, ((1 - P) *ᵥ w) k ≤ rhs k := fun k ↦ by
    have hk := hcomp k; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, w, rhs]
    linarith
  have hN_nonneg : ∀ k : Fin s, 0 ≤ N i k := fun k ↦ by
    simp only [N, Matrix.sum_apply]
    exact Finset.sum_nonneg fun ℓ _ ↦ stagePropMatrix_pow_nonneg T ℓ i k
  have hmul_le : (N *ᵥ ((1 - P) *ᵥ w)) i ≤ (N *ᵥ rhs) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h1Pw k) (hN_nonneg k)
  have hlhs : (N *ᵥ ((1 - P) *ᵥ w)) i = ‖zStage i - yStage i‖ := by
    rw [Matrix.mulVec_mulVec, geom_sum_stagePropMatrix_mul_one_sub hdirk hpos, Matrix.one_mulVec]
  have hrhs : (N *ᵥ rhs) i = stageK T i * ‖d0‖ + dt * stageC T hBound i := by
    have hrhs_vec : rhs = ‖d0‖ • ((1 + P) *ᵥ onesVec s) +
        dt • ((1 + P) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) := by ext k; simp [rhs, mul_comm]
    rw [hrhs_vec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, geom_sum_stagePropMatrix_mul_one_add hdirk hpos]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, onesVec_apply, diagMatrixPart_mulVec_apply, stageK_apply, stageC_apply]
    ring
  rwa [hlhs, hrhs] at hmul_le
end StageErrorBound

/-! ### Smooth Contractive Counterexample When `a_{11} = 0` -/
section ExplicitFirstStageCounterexample
/-- Three-stage EDIRK Butcher tableau with explicit first stage (`a_{00} = 0`, `a_{10} = 1`,
`a_{11} = 1 / 4`, `a_{22} = 1`), weights `b = (0, 0, 1)`, and nodes `c = (0, 5 / 4, 1)`. -/
noncomputable def edirkCounterexampleTableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 | 1, 1 => 1 / 4 | 2, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 2 => 1 | _ => 0
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 5 / 4 | _ => 1
/-- Definitional equality unfolding `edirkCounterexampleTableau`. -/
lemma edirkCounterexampleTableau_def : edirkCounterexampleTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | 1, 1 => 1 / 4 | 2, 2 => 1 | _, _ => 0,
      fun i ↦ match i.1 with | 2 => 1 | _ => 0,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 5 / 4 | _ => 1⟩ := by rfl
/-- `edirkCounterexampleTableau` satisfies all six conditions of `HasPerturbedDIRKCoeffs`. -/
theorem edirkCounterexampleTableau_hasPerturbedDIRKCoeffs :
    HasPerturbedDIRKCoeffs edirkCounterexampleTableau := by
  rw [hasPerturbedDIRKCoeffs_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [edirkCounterexampleTableau]
  · intro i; fin_cases i <;> norm_num [edirkCounterexampleTableau]
  · intro i; fin_cases i <;> norm_num [edirkCounterexampleTableau]
  · rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [edirkCounterexampleTableau]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [edirkCounterexampleTableau] at hij
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨edirkCounterexampleTableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩
    have hquad : dotProduct (star x) (edirkCounterexampleTableau.burrageButcherMatrix *ᵥ x) =
        x 2 * x 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        ButcherTableau.burrageButcherMatrix_apply]; norm_num [edirkCounterexampleTableau]
    rw [hquad]; exact mul_self_nonneg (x 2)
/-- Smooth dissipative scalar field `edirkField L y = -(L / 2) * (y + √(y^2 + 1) - 1)`. -/
noncomputable def edirkField (L : ℝ) (y : ℝ) : ℝ := -(L / 2) * (y + Real.sqrt (y ^ 2 + 1) - 1)
/-- Definitional equality unfolding `edirkField`. -/
lemma edirkField_def (L : ℝ) :
    edirkField L = fun y ↦ -(L / 2) * (y + Real.sqrt (y ^ 2 + 1) - 1) := by rfl
/-- Pointwise evaluation of `edirkField`. -/
@[simp, grind =] lemma edirkField_apply (L y : ℝ) :
    edirkField L y = -(L / 2) * (y + Real.sqrt (y ^ 2 + 1) - 1) := by rfl
private lemma hasDerivAt_edirkField (L y : ℝ) :
    HasDerivAt (edirkField L) (-(L / 2) * (1 + y / Real.sqrt (y ^ 2 + 1))) y := by
  have hpos : 0 < y ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) (y / Real.sqrt (y ^ 2 + 1)) y := by
    refine (hsq.sqrt hpos.ne').congr_deriv ?_
    have hs : Real.sqrt (y ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; field_simp
  exact (((hasDerivAt_id y).add hsqrt).sub_const 1).const_mul (-(L / 2))
private lemma one_add_div_sqrt_bounds (y : ℝ) :
    0 ≤ 1 + y / Real.sqrt (y ^ 2 + 1) ∧ 1 + y / Real.sqrt (y ^ 2 + 1) ≤ 2 := by
  have hpos : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have habs : |y| ≤ Real.sqrt (y ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiv1 : -1 ≤ y / Real.sqrt (y ^ 2 + 1) := by
    rw [le_div_iff₀ hpos]; linarith [neg_le_of_abs_le habs]
  have hdiv2 : y / Real.sqrt (y ^ 2 + 1) ≤ 1 := (div_le_one hpos).mpr ((le_abs_self y).trans habs)
  exact ⟨by linarith, by linarith⟩
private lemma edirkField_antitone {L : ℝ} (hL : 0 < L) : Antitone (edirkField L) := by
  refine antitone_of_deriv_nonpos (fun y ↦ (hasDerivAt_edirkField L y).differentiableAt) fun y ↦ ?_
  rw [(hasDerivAt_edirkField L y).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (one_add_div_sqrt_bounds y).1
/-- For every `0 < L`, `edirkField L` is contractive (`IsContractive`) on `ℝ`. -/
theorem edirkField_isContractive {L : ℝ} (hL : 0 < L) : IsContractive (edirkField L) := by
  rw [isContractive_iff]; intro x y; simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (edirkField_antitone hL hxy))
      (sub_nonpos.mpr hxy)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (edirkField_antitone hL hyx))
      (sub_nonneg.mpr hyx)
/-- For every `0 < L`, `edirkField L` is globally differentiable with derivative norm bound `L`. -/
theorem edirkField_hasBoundedDerivative {L : ℝ} (hL : 0 < L) :
    HasBoundedDerivative (edirkField L) L := by
  rw [hasBoundedDerivative_iff]
  refine ⟨fun y ↦ (hasDerivAt_edirkField L y).differentiableAt, fun y ↦ ?_⟩
  rw [← norm_deriv_eq_norm_fderiv, (hasDerivAt_edirkField L y).deriv, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_pos (half_pos hL), abs_of_nonneg (one_add_div_sqrt_bounds y).1]
  linarith [mul_le_mul_of_nonneg_left (one_add_div_sqrt_bounds y).2 (half_pos hL).le]
private lemma exists_implicit_edirkField_sol {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (rhs : ℝ) :
    ∃ z : ℝ, z - α * edirkField L z = rhs := by
  let φ : ℝ → ℝ := fun z ↦ z - α * edirkField L z
  have hdiff : Differentiable ℝ (edirkField L) :=
    fun y ↦ (hasDerivAt_edirkField L y).differentiableAt
  have hcont : Continuous φ := continuous_id.sub (continuous_const.mul hdiff.continuous)
  have hf0 : edirkField L 0 = 0 := by simp [edirkField_apply]
  have hab : min 0 rhs ≤ max 0 rhs := (min_le_left 0 rhs).trans (le_max_left 0 rhs)
  have hφa : φ (min 0 rhs) ≤ rhs := by
    have ha0 := edirkField_antitone hL (min_le_left 0 rhs); rw [hf0] at ha0
    dsimp only [φ]; linarith [mul_nonneg hα ha0, min_le_right 0 rhs]
  have hφb : rhs ≤ φ (max 0 rhs) := by
    have hb0 := edirkField_antitone hL (le_max_left 0 rhs); rw [hf0] at hb0
    dsimp only [φ]; linarith [mul_nonpos_of_nonneg_of_nonpos hα hb0, le_max_right 0 rhs]
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hφa, hφb⟩; exact ⟨z, hz⟩
/-- For every putative `L`-independent constant `K : ℝ`, there exist `0 < L` and exact stage
solutions `zStage, yStage : Fin 3 → ℝ` of `edirkCounterexampleTableau` at `dt = 1`, `z_n = 2`,
`y_n = 0`, and zero perturbation (`fApprox = edirkField L`) with
`K * ‖(2 : ℝ) - 0‖ < ‖zStage 1 - yStage 1‖`. -/
theorem edirk_counterexample_unbounded_stage_error (K : ℝ) :
    ∃ (L : ℝ) (zStage yStage : Fin 3 → ℝ),
      0 < L ∧ IsContractive (edirkField L) ∧ HasBoundedDerivative (edirkField L) L ∧
      edirkCounterexampleTableau.IsStageSolution (edirkField L) 1 2 zStage ∧
      IsMPDIRKStageSolution edirkCounterexampleTableau (edirkField L) (edirkField L) 1 0 yStage ∧
      K * ‖(2 : ℝ) - 0‖ < ‖zStage 1 - yStage 1‖ := by
  let L : ℝ := 2 * |K| + 4
  have hL : 0 < L := by dsimp only [L]; linarith [abs_nonneg K]
  obtain ⟨z1, hz1⟩ := exists_implicit_edirkField_sol hL (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (2 + edirkField L 2)
  obtain ⟨z2, hz2⟩ := exists_implicit_edirkField_sol hL zero_le_one 2
  let zStage : Fin 3 → ℝ := ![2, z1, z2]; let yStage : Fin 3 → ℝ := 0
  have hdirk := edirkCounterexampleTableau_hasPerturbedDIRKCoeffs.isDiagonallyImplicit
  have hz_sol : edirkCounterexampleTableau.IsStageSolution (edirkField L) 1 2 zStage := by
    rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_three]; fin_cases i
    · simp [edirkCounterexampleTableau, zStage]
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        edirkCounterexampleTableau, Matrix.of_apply, zStage, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
      linarith [hz1]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        edirkCounterexampleTableau, Matrix.of_apply, zStage, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
      linarith [hz2]
  have hy_sol : IsMPDIRKStageSolution edirkCounterexampleTableau (edirkField L) (edirkField L)
      1 0 yStage := by
    rw [isMPDIRKStageSolution_self_iff hdirk, ButcherTableau.isStageSolution_iff_forall]
    intro i; simp [yStage, edirkField_apply]
  have hf_upper : edirkField L z1 ≤ L / 2 := by
    have hsqrt_ge : -z1 ≤ Real.sqrt (z1 ^ 2 + 1) := (neg_le_abs z1).trans
      ((Real.sqrt_sq_eq_abs z1).symm ▸ Real.sqrt_le_sqrt (by linarith))
    rw [edirkField_apply]
    linarith [mul_le_mul_of_nonpos_left (show -1 ≤ z1 + Real.sqrt (z1 ^ 2 + 1) - 1 by linarith)
      (show -(L / 2) ≤ 0 by linarith)]
  have hf2_le : edirkField L 2 ≤ -(3 / 2) * L := by
    have hsqrt5 : (2 : ℝ) ≤ Real.sqrt (2 ^ 2 + 1) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [edirkField_apply]
    linarith [mul_le_mul_of_nonpos_left (show (3 : ℝ) ≤ 2 + Real.sqrt (2 ^ 2 + 1) - 1 by linarith)
      (show -(L / 2) ≤ 0 by linarith)]
  have hz1_upper : z1 ≤ 2 - (11 / 8) * L := by linarith [hz1, hf_upper, hf2_le]
  have hbound : K * ‖(2 : ℝ) - 0‖ < ‖zStage 1 - yStage 1‖ := by
    rw [show ‖(2 : ℝ) - 0‖ = 2 by norm_num,
      show ‖zStage 1 - yStage 1‖ = |z1| by simp [zStage, yStage]]
    dsimp only [L] at hz1_upper; linarith [neg_le_abs z1, le_abs_self K, hz1_upper]
  exact ⟨L, zStage, yStage, hL, edirkField_isContractive hL, edirkField_hasBoundedDerivative hL,
    hz_sol, hy_sol, hbound⟩
/-- Concrete violation of the literal stage-error bound expression at stage index `1` on
`edirkCounterexampleTableau` when `HasPositiveDiag` is omitted (`a_{00} = 0`). -/
theorem edirk_counterexample_violates_stage_bound :
    ∃ (L : ℝ) (zStage yStage : Fin 3 → ℝ),
      0 < L ∧ IsContractive (edirkField L) ∧ HasBoundedDerivative (edirkField L) L ∧
      edirkCounterexampleTableau.IsStageSolution (edirkField L) 1 2 zStage ∧
      IsMPDIRKStageSolution edirkCounterexampleTableau (edirkField L) (edirkField L) 1 0 yStage ∧
      (∀ i : Fin 3, ‖perturbation (edirkField L) (edirkField L) (yStage i)‖ ≤ (0 : Fin 3 → ℝ) i) ∧
      stageK edirkCounterexampleTableau 1 * ‖(2 : ℝ) - 0‖ +
        1 * stageC edirkCounterexampleTableau 0 1 < ‖zStage 1 - yStage 1‖ := by
  obtain ⟨L, zStage, yStage, hL, hcontr, hderiv, hz, hy, hgt⟩ :=
    edirk_counterexample_unbounded_stage_error (stageK edirkCounterexampleTableau 1)
  exact ⟨L, zStage, yStage, hL, hcontr, hderiv, hz, hy, fun _ ↦ by simp,
    by simpa [stageC_zero] using hgt⟩
end ExplicitFirstStageCounterexample

/-! ### Single-Step and Final-Time Error Growth Theorems -/
section MainErrorGrowth
/-- Telescoping rollout error bound across `N` steps from matching initial states `zSeq 0 = ySeq 0`
when each step adds at most `dt * c` to the state error norm. -/
theorem norm_rollout_sub_le_of_step {E : Type*} [NormedAddCommGroup E] {zSeq ySeq : ℕ → E}
    {dt c : ℝ} {N : ℕ} (hinit : zSeq 0 = ySeq 0)
    (hstep : ∀ n < N, ‖zSeq (n + 1) - ySeq (n + 1)‖ ≤ ‖zSeq n - ySeq n‖ + dt * c) :
    ‖zSeq N - ySeq N‖ ≤ ((N : ℝ) * dt) * c := by
  have hrec : ∀ m ≤ N, ‖zSeq m - ySeq m‖ ≤ ‖zSeq 0 - ySeq 0‖ + (m : ℝ) * (dt * c) := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih =>
      have hk := ih (Nat.le_of_succ_le hm); have hlast := hstep k (Nat.lt_of_succ_le hm)
      push_cast; linarith
  have hN := hrec N le_rfl
  rw [hinit, sub_self, norm_zero, zero_add] at hN; exact hN.trans_eq (by ring)

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma norm_step_error_sq_combined {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    {z_n y_n : H} {zStage yStage : Fin s → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hε : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i)
    (hh : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 ≤
      (‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε) ^ 2 +
        dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) := by
  have h1 := norm_step_error_sq_le_of_lipschitz hdirk hpos.diag_nonneg halg hdt hL
    hcontr hlip hz hy hε
  have hsum : (∑ i : Fin s, ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖) ≤
      errorTheta T ε * ‖z_n - y_n‖ + dt * errorOmega T ε hBound := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (lemma2_norm_stage_error_le hdirk hpos hcontr hdt hz hy hh i)
      (mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hε i)) (halg.1 i))
        (hpos.diag_nonneg i))).trans_eq ?_
    simp only [errorTheta_def, errorOmega_def, Finset.sum_mul, Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * dt ^ 2 * L by positivity)
  linarith [show ‖z_n - y_n‖ ^ 2 +
      2 * dt ^ 2 * L * (errorTheta T ε * ‖z_n - y_n‖ + dt * errorOmega T ε hBound) =
    (‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε) ^ 2 +
      dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) by ring]

/-- General algebraically-stable Lipschitz single-step perturbation error bound (without node
injectivity): `‖z_{n+1} - y_{n+1}‖ ≤ ‖z_n - y_n‖ + dt^2 L Θ + dt √(2 Ω L dt)`. -/
theorem norm_step_error_le_general {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    {z_n y_n : H} {zStage yStage : Fin s → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hε : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i)
    (hh : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε +
        dt * Real.sqrt (2 * errorOmega T ε hBound * L * dt) := by
  have hcomb := norm_step_error_sq_combined hdirk hpos halg hdt hL hcontr hlip hz hy hε hh
  have hθ : 0 ≤ errorTheta T ε := errorTheta_nonneg T
    (fun i ↦ (norm_nonneg _).trans (hε i)) halg.1 hpos.diag_nonneg
  have hω : 0 ≤ errorOmega T ε hBound := errorOmega_nonneg T
    (fun i ↦ (norm_nonneg _).trans (hε i)) halg.1 hpos.diag_nonneg
    (fun i ↦ (norm_nonneg _).trans (hh i))
  let A : ℝ := ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε
  let B : ℝ := dt * Real.sqrt (2 * errorOmega T ε hBound * L * dt)
  have hA : 0 ≤ A := add_nonneg (norm_nonneg _) (by positivity)
  have hB : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = 2 * dt ^ 3 * L * errorOmega T ε hBound := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hdrop : dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) ≤ B ^ 2 := by
    rw [hB_sq]; have _ : 0 ≤ dt ^ 4 * L ^ 2 * errorTheta T ε ^ 2 := by positivity
    linarith [show dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) =
      2 * dt ^ 3 * L * errorOmega T ε hBound - dt ^ 4 * L ^ 2 * errorTheta T ε ^ 2 by ring]
  have hAB : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
  have hsq : ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 ≤ (A + B) ^ 2 := by
    dsimp only [A] at hAB ⊢; linarith
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg hA hB)).2
/-- General algebraically-stable Lipschitz improved single-step error bound under
`2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2`. -/
theorem norm_step_error_le_of_mul_le_general {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hmul : 2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2)
    {z_n y_n : H} {zStage yStage : Fin s → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hε : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i)
    (hh : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε := by
  have hcomb := norm_step_error_sq_combined hdirk hpos halg hdt hL hcontr hlip hz hy hε hh
  have hθ : 0 ≤ errorTheta T ε := errorTheta_nonneg T
    (fun i ↦ (norm_nonneg _).trans (hε i)) halg.1 hpos.diag_nonneg
  have hrem : dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  exact (abs_le_of_sq_le_sq' (by linarith) (add_nonneg (norm_nonneg _) (by positivity))).2
/-- Single-step perturbation error bound under `HasPerturbedDIRKCoeffs`, `HasPositiveDiag`,
`IsContractive f`, and `HasBoundedDerivative f L`:
`‖z_{n+1} - y_{n+1}‖ ≤ ‖z_n - y_n‖ + dt^2 L Θ + dt √(2 Ω L dt)`. -/
theorem thm1_norm_step_error_le {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) (hpos : HasPositiveDiag T)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin s → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hε : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i)
    (hh : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε +
        dt * Real.sqrt (2 * errorOmega T ε hBound * L * dt) := by
  exact norm_step_error_le_general hT.isDiagonallyImplicit hpos hT.isAlgebraicallyStable
    hdt hf.nonneg hcontr hf.norm_sub_le hz hy hε hh
/-- Division-free improved single-step perturbation error bound under `HasPerturbedDIRKCoeffs`,
`HasPositiveDiag`, `IsContractive f`, `HasBoundedDerivative f L`, and
`2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2`. -/
theorem thm1_norm_step_error_le_of_mul_le {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) (hpos : HasPositiveDiag T)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    (hmul : 2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2)
    {z_n y_n : H} {zStage yStage : Fin s → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hε : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i)
    (hh : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε := by
  exact norm_step_error_le_of_mul_le_general hT.isDiagonallyImplicit hpos hT.isAlgebraicallyStable
    hdt hf.nonneg hcontr hf.norm_sub_le hmul hz hy hε hh
/-- Improved single-step perturbation error bound in the large time-step regime
`2 * errorOmega T ε hBound / (L * errorTheta T ε ^ 2) ≤ dt` (`0 < L`, `0 < errorTheta T ε`). -/
theorem thm1_norm_step_error_le_of_large_dt {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) (hpos : HasPositiveDiag T)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ}
    (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    (hL_pos : 0 < L) (hθ_pos : 0 < errorTheta T ε)
    (hdt_large : 2 * errorOmega T ε hBound / (L * errorTheta T ε ^ 2) ≤ dt)
    {z_n y_n : H} {zStage yStage : Fin s → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hε : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i)
    (hh : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε := by
  have hden_pos : 0 < L * errorTheta T ε ^ 2 := mul_pos hL_pos (sq_pos_of_pos hθ_pos)
  have hω_nonneg : 0 ≤ errorOmega T ε hBound := errorOmega_nonneg T
    (fun i ↦ (norm_nonneg _).trans (hε i)) hT.weights_nonneg hT.diag_nonneg
    (fun i ↦ (norm_nonneg _).trans (hh i))
  have hdt : 0 ≤ dt := (div_nonneg (by positivity) hden_pos.le).trans hdt_large
  have hmul : 2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2 := by
    linarith [(div_le_iff₀ hden_pos).mp hdt_large]
  exact thm1_norm_step_error_le_of_mul_le hT hpos hdt hcontr hf hmul hz hy hε hh
/-- Multi-step final-time (`T_f = N * dt`) rollout error bound from `zSeq 0 = ySeq 0`:
`‖zSeq N - ySeq N‖ ≤ (N * dt) * (dt * L * Θ + √(2 Ω L dt))`. -/
theorem norm_rollout_error_le {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    {zSeq ySeq : ℕ → H} {N : ℕ} (hinit : zSeq 0 = ySeq 0)
    (hsteps : ∀ n < N, ∃ zStage yStage : Fin s → H,
      T.IsStageSolution f dt (zSeq n) zStage ∧ zSeq (n + 1) = T.stageOut f dt (zSeq n) zStage ∧
      IsMPDIRKStageSolution T f fApprox dt (ySeq n) yStage ∧
      ySeq (n + 1) = T.stageOut f dt (ySeq n) yStage ∧
      (∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) ∧
      (∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i)) :
    ‖zSeq N - ySeq N‖ ≤ ((N : ℝ) * dt) *
      (dt * L * errorTheta T ε + Real.sqrt (2 * errorOmega T ε hBound * L * dt)) := by
  refine norm_rollout_sub_le_of_step (dt := dt) hinit fun n hn ↦ ?_
  obtain ⟨zStage, yStage, hz, hz_out, hy, hy_out, hε, hh⟩ := hsteps n hn; rw [hz_out, hy_out]
  linarith [norm_step_error_le_general hdirk hpos halg hdt hL hcontr hlip hz hy hε hh]
/-- Linear final-time (`T_f = N * dt`) rollout error bound `‖zSeq N - ySeq N‖ ≤ (N * dt) dt L Θ`
under `2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2`. -/
theorem norm_rollout_error_le_of_mul_le {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable)
    {f fApprox : H → H} {L dt : ℝ} {ε hBound : Fin s → ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hmul : 2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2)
    {zSeq ySeq : ℕ → H} {N : ℕ} (hinit : zSeq 0 = ySeq 0)
    (hsteps : ∀ n < N, ∃ zStage yStage : Fin s → H,
      T.IsStageSolution f dt (zSeq n) zStage ∧ zSeq (n + 1) = T.stageOut f dt (zSeq n) zStage ∧
      IsMPDIRKStageSolution T f fApprox dt (ySeq n) yStage ∧
      ySeq (n + 1) = T.stageOut f dt (ySeq n) yStage ∧
      (∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) ∧
      (∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i)) :
    ‖zSeq N - ySeq N‖ ≤ ((N : ℝ) * dt) * dt * L * errorTheta T ε := by
  have h := norm_rollout_sub_le_of_step (dt := dt) (c := dt * L * errorTheta T ε) hinit
    fun n hn ↦ by
      obtain ⟨zStage, yStage, hz, hz_out, hy, hy_out, hε, hh⟩ := hsteps n hn; rw [hz_out, hy_out]
      linarith [norm_step_error_le_of_mul_le_general hdirk hpos halg hdt hL hcontr hlip hmul
        hz hy hε hh]
  exact h.trans_eq (by ring)
end MainErrorGrowth

/-! ### Intended-Domain Non-Vacuity on `EuclideanSpace ℝ (Fin 2)` -/
section NonVacuity
/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating `implicitMidpointTableau`,
`f(u) = -10 • u` (`L = 10`), non-zero perturbation `fApprox`, `Θ = 1 / 2 > 0`, `Ω = 1 / 4`,
`z_n ≠ y_n`, and `dt = 1 ≥ 2 * Ω / (L * Θ ^ 2)` satisfying `thm1_norm_step_error_le_of_large_dt`. -/
theorem exists_nondegenerate_thm1_instance :
    ∃ (f fApprox : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (dt : ℝ) (ε hBound : Fin 1 → ℝ)
      (z_n y_n : EuclideanSpace ℝ (Fin 2)) (zStage yStage : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      HasPerturbedDIRKCoeffs implicitMidpointTableau ∧
      HasPositiveDiag implicitMidpointTableau ∧
      IsContractive f ∧ HasBoundedDerivative f 10 ∧ (0 : ℝ) < 10 ∧
      0 < errorTheta implicitMidpointTableau ε ∧
      2 * errorOmega implicitMidpointTableau ε hBound /
        (10 * errorTheta implicitMidpointTableau ε ^ 2) ≤ dt ∧
      z_n ≠ y_n ∧ fApprox ≠ f ∧
      implicitMidpointTableau.IsStageSolution f dt z_n zStage ∧
      IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage ∧
      (∀ i : Fin 1, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) ∧
      (∀ i : Fin 1, ‖perturbation f fApprox (yStage i)‖ ≤ hBound i) ∧
      ‖implicitMidpointTableau.stageOut f dt z_n zStage -
          implicitMidpointTableau.stageOut f dt y_n yStage‖ ≤
        ‖z_n - y_n‖ + dt ^ 2 * 10 * errorTheta implicitMidpointTableau ε := by
  let H2 := EuclideanSpace ℝ (Fin 2); let v0 : H2 := EuclideanSpace.single 0 1
  have hv0_norm : ‖v0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let fCLM : H2 →L[ℝ] H2 := (-10 : ℝ) • ContinuousLinearMap.id ℝ H2
  let f : H2 → H2 := fun u ↦ (-10 : ℝ) • u; let fApprox : H2 → H2 := fun u ↦ (-10 : ℝ) • u - v0
  let ε : Fin 1 → ℝ := fun _ ↦ 1; let z_n : H2 := (2 : ℝ) • v0; let y_n : H2 := 0
  let zStage : Fin 1 → H2 := fun _ ↦ (1 / 3 : ℝ) • v0
  let yStage : Fin 1 → H2 := fun _ ↦ (-1 / 12 : ℝ) • v0
  have hT : HasPerturbedDIRKCoeffs implicitMidpointTableau := by
    rw [hasPerturbedDIRKCoeffs_iff]
    exact ⟨implicitMidpointTableau_isDiagonallyImplicit, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      implicitMidpointTableau_isNodeConsistent, Function.injective_of_subsingleton _,
      implicitMidpointTableau_isAlgebraicallyStable.2⟩
  have hpos : HasPositiveDiag implicitMidpointTableau := by
    rw [hasPositiveDiag_iff]; intro _; norm_num
  have hcontr : IsContractive f := by
    simpa [f, neg_smul] using isContractive_neg_smul_id (H := H2) (by norm_num : (0 : ℝ) ≤ 10)
  have hf_eq : f = ⇑fCLM := by ext u i; simp [f, fCLM]
  have hf_deriv : HasBoundedDerivative f 10 := by
    rw [hf_eq, hasBoundedDerivative_iff]; refine ⟨fCLM.differentiable, fun _ ↦ ?_⟩
    rw [fCLM.fderiv]; dsimp only [fCLM]; rw [norm_smul, Real.norm_eq_abs]
    nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H2), show |(-10 : ℝ)| = 10 by norm_num]
  have hθ_val : errorTheta implicitMidpointTableau ε = 1 / 2 := by
    simp [errorTheta_def, stageK_apply, ε]
  have hω_val : errorOmega implicitMidpointTableau ε ε = 1 / 4 := by
    simp [errorOmega_def, stageC_apply, ε]; norm_num
  have hθ_pos : 0 < errorTheta implicitMidpointTableau ε := by linarith
  have hdt_large : 2 * errorOmega implicitMidpointTableau ε ε /
      (10 * errorTheta implicitMidpointTableau ε ^ 2) ≤ (1 : ℝ) := by rw [hθ_val, hω_val]; norm_num
  have hzn_ne : z_n ≠ y_n := by
    intro h; have hn : ‖z_n‖ = 0 := by simp [h, y_n]
    dsimp only [z_n] at hn; rw [norm_smul, Real.norm_eq_abs, hv0_norm] at hn; norm_num at hn
  have hfApprox_ne : fApprox ≠ f := by
    intro h; have hn : ‖fApprox 0 - f 0‖ = 0 := by simp [congr_fun h 0]
    have hdiff : fApprox 0 - f 0 = -v0 := by simp [fApprox, f]
    rw [hdiff, norm_neg, hv0_norm] at hn; norm_num at hn
  have hz_sol : implicitMidpointTableau.IsStageSolution f 1 z_n zStage := by
    rw [ButcherTableau.isStageSolution_iff_forall]; intro _
    simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, one_smul, f, z_n, zStage]
    module
  have hy_sol : IsMPDIRKStageSolution implicitMidpointTableau f fApprox 1 y_n yStage := by
    rw [isMPDIRKStageSolution_iff]; intro i
    have hIio : Finset.Iio i = ∅ := by ext j; simp [Subsingleton.elim j i]
    rw [hIio]; simp only [Finset.sum_empty, zero_add, implicitMidpointTableau_matrix_apply,
      one_smul, fApprox, y_n, yStage]; module
  have hpert : ∀ i : Fin 1, ‖perturbation f fApprox (yStage i)‖ ≤ ε i := fun i ↦ by
    have hp : perturbation f fApprox (yStage 0) = v0 := by simp [perturbation_apply, f, fApprox]
    rw [Subsingleton.elim i 0, hp, hv0_norm]
  have hstep := thm1_norm_step_error_le_of_large_dt hT hpos hcontr hf_deriv (by norm_num)
    hθ_pos hdt_large hz_sol hy_sol hpert hpert
  exact ⟨f, fApprox, 1, ε, ε, z_n, y_n, zStage, yStage, hT, hpos, hcontr, hf_deriv, by norm_num,
    hθ_pos, hdt_large, hzn_ne, hfApprox_ne, hz_sol, hy_sol, hpert, hpert, hstep⟩
end NonVacuity

end Papers.arxiv_2603_24451
end
