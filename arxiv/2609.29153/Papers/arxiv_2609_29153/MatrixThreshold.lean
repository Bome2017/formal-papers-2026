module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.SmallN
public import Papers.arxiv_2609_29153.LargeN
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Step Base Matrix, Eigenvalue Threshold, and Qualitative Clustering

Formalizes the horizontal two-step vertex-update matrix analysis, the sharp integer threshold
between `n ≤ 5` and `n ≥ 6`, complex-conjugate eigenvalues and Euclidean base Gram scaling for
`2 ≤ n ≤ 5`, real eigenvalues and anisotropic eigenvectors for `n ≥ 6`, and Edelsbrunner's
qualitative distinction between flat (`2 ≤ n ≤ 5`) and `2`--`1`--`1` skinny (`n ≥ 6`) rescaled
limits under standard Lean axioms.

## Main declarations

- `baseCycleMatrix`, `baseCycleMatrix_mulVec`, `twoStepStencil_horizontal_mulVec`,
  `baseCycleMatrix_pow_mulVec`: two-step horizontal base update matrix `M_n` and stencil action
- `baseCycleMatrix_secular_det`, `baseCycleMatrix_secular_det_complex`,
  `baseCycleMatrix_charpoly`: secular determinant and characteristic polynomial
- `matrixDiscriminant`, `matrixDiscriminant_eq`, `matrixDiscriminant_larger_zero`,
  `matrixDiscriminant_eq_neg_deltaSmall`, `matrixDiscriminant_neg_iff`,
  `matrixDiscriminant_pos_iff`, `matrixDiscriminant_ne_zero`: discriminant and `5` vs `6` split
- `smallEigenvaluePlus`, `smallEigenvalueMinus`, `smallEigenvalue_conj`,
  `smallEigenvalue_im_ne_zero`, `smallEigenvalue_mul`, `smallEigenvalue_norm`,
  `smallEigenvalue_isRoot_charpoly`: complex-conjugate eigenvalues of modulus `n^{-1/2}`
- `proposedBaseGram`, `proposedBaseGram_posDef_iff`, `smallBase_gram_entries`,
  `smallBase_gram_posDef_iff`, `smallBase_gram_update`: Euclidean base Gram matrix and `1 / n`
  contraction
- `baseCycleMatrix_charpoly_roots_large`, `baseCycleMatrix_mulVec_pLarge`,
  `baseCycleMatrix_mulVec_qLarge`, `largeTet_horizontal_eq_neg_baseCycleMatrix_pow`: real
  eigenvalues `-p`, `-q` and anisotropic coordinate columns
- `smallTet_flat_rescaled_limits`, `smallTet_flat_base_noncollinear`,
  `largeTet_skinny_rescaled_limits`, `largeTet_skinny_interior_point`: rescaled vertex limits

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 6, Subsection 6.1 (, L492–511)
  - Section 6, Subsection 6.2 (eigenvalues and integer threshold, L512–525)
  - Section 6, Subsection 6.3 (complex eigenvalues and base Gram scaling, L526–541)
  - Section 6, Subsection 6.4 (real eigenvalues, anisotropic base contraction, and qualitative
    flat vs `2`--`1`--`1` skinny vertex clustering, L542–568)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Two-Step Horizontal Base-Cycle Matrix `M_n` (`eq:matrixcycle`) -/

/-- The `2 × 2` matrix governing one two-step horizontal vertex-coordinate cycle. -/
@[expose] noncomputable def baseCycleMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => -(1 / (n : ℝ))
    | 1, 0 => 1
    | 1, 1 => -(((n : ℝ) - 1) / n)

/-- Definitional expansion of `baseCycleMatrix`. -/
theorem baseCycleMatrix_def (n : ℕ) :
    baseCycleMatrix n = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => -(1 / (n : ℝ))
      | 1, 0 => 1
      | 1, 1 => -(((n : ℝ) - 1) / n) := rfl

@[simp, grind =]
theorem baseCycleMatrix_zero_zero (n : ℕ) : baseCycleMatrix n 0 0 = 0 := rfl

@[simp, grind =]
theorem baseCycleMatrix_zero_one (n : ℕ) : baseCycleMatrix n 0 1 = -(1 / (n : ℝ)) := rfl

@[simp, grind =]
theorem baseCycleMatrix_one_zero (n : ℕ) : baseCycleMatrix n 1 0 = 1 := rfl

@[simp, grind =]
theorem baseCycleMatrix_one_one (n : ℕ) :
    baseCycleMatrix n 1 1 = -(((n : ℝ) - 1) / n) := rfl

/-- Action of `baseCycleMatrix n` on a horizontal coordinate pair `(c, d)`. -/
theorem baseCycleMatrix_mulVec (n : ℕ) (c d : ℝ) :
    baseCycleMatrix n *ᵥ ![c, d] =
      ![-(1 / (n : ℝ)) * d, c - ((n : ℝ) - 1) / n * d] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]

/-- In the geometric two-step refinement stencil, both horizontal coordinate pairs `(x_C, x_D)`
and `(y_C, y_D)` transform by multiplication by `baseCycleMatrix n`, while the vertical apex
contracts separately by `1 / n`. -/
theorem twoStepStencil_horizontal_mulVec {n : ℕ} (hn : 2 ≤ n) (h cx cy dx dy : ℝ) :
    let A := mkVec3 0 0 h
    let B := mkVec3 0 0 0
    let C := mkVec3 cx cy 0
    let D := mkVec3 dx dy 0
    let M := subdivPoint A D n (n - 1)
    let P := subdivPoint B D n (n - 2)
    let N := subdivPoint B D n (n - 1)
    ![(P - N) 0, (C - N) 0] = baseCycleMatrix n *ᵥ ![cx, dx] ∧
      ![(P - N) 1, (C - N) 1] = baseCycleMatrix n *ᵥ ![cy, dy] ∧
      M - N = mkVec3 0 0 (h / n) := by
  obtain ⟨hMN, _, hPN, hCN⟩ := twoStepStencil_map hn h cx cy dx dy
  refine ⟨?_, ?_, hMN⟩
  · rw [hPN, hCN, baseCycleMatrix_mulVec]
    ext i
    fin_cases i <;> simp
  · rw [hPN, hCN, baseCycleMatrix_mulVec]
    ext i
    fin_cases i <;> simp

/-- Iterating the horizontal coordinate update `k` times multiplies by `baseCycleMatrix n ^ k`. -/
theorem baseCycleMatrix_pow_mulVec (n k : ℕ) (v : Fin 2 → ℝ) :
    ((baseCycleMatrix n).mulVec)^[k] v = (baseCycleMatrix n ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, ← pow_succ']

/-! ### 2. Characteristic Polynomial and the Integer Threshold `5` vs `6` -/

/-- Trace of `baseCycleMatrix n`. -/
theorem baseCycleMatrix_trace (n : ℕ) :
    (baseCycleMatrix n).trace = -(((n : ℝ) - 1) / n) := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `baseCycleMatrix n`. -/
theorem baseCycleMatrix_det (n : ℕ) :
    (baseCycleMatrix n).det = 1 / (n : ℝ) := by
  rw [Matrix.det_fin_two]
  simp

/-- Real secular determinant `det (λ I - M_n) = λ^2 + ((n - 1) / n) λ + 1 / n`. -/
theorem baseCycleMatrix_secular_det (n : ℕ) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - baseCycleMatrix n).det =
      lam ^ 2 + (((n : ℝ) - 1) / n) * lam + 1 / (n : ℝ) := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Complex secular determinant `det (λ I - M_n) = λ^2 + ((n - 1) / n) λ + 1 / n`. -/
theorem baseCycleMatrix_secular_det_complex (n : ℕ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (baseCycleMatrix n).map (algebraMap ℝ ℂ)).det =
      lam ^ 2 + ((((n : ℝ) - 1) / n : ℝ) : ℂ) * lam + 1 / (n : ℂ) := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Characteristic polynomial `X^2 + ((n - 1) / n) X + 1 / n` of `baseCycleMatrix n`. -/
theorem baseCycleMatrix_charpoly (n : ℕ) :
    (baseCycleMatrix n).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (((n : ℝ) - 1) / n) * Polynomial.X +
        Polynomial.C (1 / (n : ℝ)) := by
  rw [Matrix.charpoly_fin_two, baseCycleMatrix_trace, baseCycleMatrix_det, map_neg, neg_mul,
    sub_neg_eq_add]

/-- Characteristic discriminant `((n - 1) / n)^2 - 4 / n` of `baseCycleMatrix n`. -/
@[expose] noncomputable def matrixDiscriminant (n : ℕ) : ℝ :=
  (((n : ℝ) - 1) / n) ^ 2 - 4 / (n : ℝ)

/-- Definitional expansion of `matrixDiscriminant`. -/
theorem matrixDiscriminant_def (n : ℕ) :
    matrixDiscriminant n = (((n : ℝ) - 1) / n) ^ 2 - 4 / (n : ℝ) := rfl

/-- Rational form `(n^2 - 6 n + 1) / n^2` and completed-square numerator `(n - 3)^2 - 8` of
`matrixDiscriminant n`. -/
theorem matrixDiscriminant_eq {n : ℕ} (hn : 2 ≤ n) :
    matrixDiscriminant n = ((n : ℝ) ^ 2 - 6 * n + 1) / (n : ℝ) ^ 2 ∧
      (n : ℝ) ^ 2 - 6 * n + 1 = ((n : ℝ) - 3) ^ 2 - 8 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨?_, by ring⟩
  rw [matrixDiscriminant_def]
  field_simp [hn0]
  ring

/-- The larger zero `3 + 2 √2` of `x^2 - 6 x + 1` lies strictly between `5` and `6`. -/
theorem matrixDiscriminant_larger_zero :
    let r : ℝ := 3 + 2 * Real.sqrt 2
    r ^ 2 - 6 * r + 1 = 0 ∧ 5 < r ∧ r < 6 := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨by linear_combination 4 * hsq, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Exact opposite-sign proportionality between `matrixDiscriminant n` and `deltaSmall n`. -/
theorem matrixDiscriminant_eq_neg_deltaSmall {n : ℕ} (hn : 2 ≤ n) :
    matrixDiscriminant n = -4 * deltaSmall n / (n : ℝ) ^ 2 := by
  rw [(matrixDiscriminant_eq hn).1, deltaSmall_def]
  congr 1
  ring

/-- For integer `n ≥ 2`, the characteristic discriminant is negative if and only if `n ≤ 5`. -/
theorem matrixDiscriminant_neg_iff {n : ℕ} (hn : 2 ≤ n) :
    matrixDiscriminant n < 0 ↔ n ≤ 5 := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [matrixDiscriminant_eq_neg_deltaSmall hn, div_lt_iff₀ hn2_pos, zero_mul,
    ← deltaSmall_pos_iff hn]
  constructor <;> intro h <;> linarith

/-- For integer `n ≥ 2`, the characteristic discriminant is positive if and only if `6 ≤ n`. -/
theorem matrixDiscriminant_pos_iff {n : ℕ} (hn : 2 ≤ n) :
    0 < matrixDiscriminant n ↔ 6 ≤ n := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [matrixDiscriminant_eq_neg_deltaSmall hn, lt_div_iff₀ hn2_pos, zero_mul]
  constructor
  · intro h
    by_contra hlt
    have hn5 : n ≤ 5 := by omega
    linarith [deltaSmall_pos hn hn5]
  · intro h6
    have h6r : (6 : ℝ) ≤ n := by exact_mod_cast h6
    have hdel : deltaSmall n < 0 := by
      rw [deltaSmall_def]
      nlinarith
    linarith

/-- There is no integer repeated-eigenvalue case for `n ≥ 2`. -/
theorem matrixDiscriminant_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    matrixDiscriminant n ≠ 0 := by
  rcases le_or_gt n 5 with hn5 | h6
  · exact ((matrixDiscriminant_neg_iff hn).mpr hn5).ne
  · exact ((matrixDiscriminant_pos_iff hn).mpr h6).ne'

/-! ### 3. Complex Conjugate Eigenvalues and Base Gram Contraction (`2 ≤ n ≤ 5`) -/

/-- Complex eigenvalue `(-(n - 1) + i √(4 Δ_n)) / (2 n)` of `baseCycleMatrix n` for `2 ≤ n ≤ 5`. -/
@[expose] noncomputable def smallEigenvaluePlus (n : ℕ) : ℂ :=
  ((-((n : ℝ) - 1) : ℝ) + Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) / (2 * (n : ℂ))

/-- Complex eigenvalue `(-(n - 1) - i √(4 Δ_n)) / (2 n)` of `baseCycleMatrix n` for `2 ≤ n ≤ 5`. -/
@[expose] noncomputable def smallEigenvalueMinus (n : ℕ) : ℂ :=
  ((-((n : ℝ) - 1) : ℝ) - Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) / (2 * (n : ℂ))

/-- Definitional expansion of `smallEigenvaluePlus`. -/
theorem smallEigenvaluePlus_def (n : ℕ) :
    smallEigenvaluePlus n =
      ((-((n : ℝ) - 1) : ℝ) + Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) / (2 * (n : ℂ)) :=
  rfl

/-- Definitional expansion of `smallEigenvalueMinus`. -/
theorem smallEigenvalueMinus_def (n : ℕ) :
    smallEigenvalueMinus n =
      ((-((n : ℝ) - 1) : ℝ) - Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) / (2 * (n : ℂ)) :=
  rfl

/-- `smallEigenvaluePlus n` and `smallEigenvalueMinus n` form a complex-conjugate pair. -/
theorem smallEigenvalue_conj (n : ℕ) :
    starRingEnd ℂ (smallEigenvaluePlus n) = smallEigenvalueMinus n := by
  rw [smallEigenvaluePlus_def, smallEigenvalueMinus_def]
  simp [sub_eq_add_neg, map_ofNat]

/-- For `2 ≤ n ≤ 5`, `smallEigenvaluePlus n` has nonzero imaginary part and is distinct from its
complex conjugate `smallEigenvalueMinus n`. -/
theorem smallEigenvalue_im_ne_zero {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (smallEigenvaluePlus n).im ≠ 0 ∧ smallEigenvaluePlus n ≠ smallEigenvalueMinus n := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hn_pos : (0 : ℝ) < n := by positivity
  have him_plus : (smallEigenvaluePlus n).im = Real.sqrt (4 * deltaSmall n) / (2 * n) := by
    rw [smallEigenvaluePlus_def]
    have h2n : (2 * (n : ℂ)) = ((2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2n, Complex.div_ofReal_im]
    simp
  have him_minus : (smallEigenvalueMinus n).im = -(Real.sqrt (4 * deltaSmall n) / (2 * n)) := by
    rw [← smallEigenvalue_conj, Complex.conj_im, him_plus]
  have him_pos : 0 < Real.sqrt (4 * deltaSmall n) / (2 * n) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  refine ⟨him_plus ▸ him_pos.ne', fun heq ↦ ?_⟩
  have h := congrArg Complex.im heq
  linarith

private lemma smallEigenvalue_add {n : ℕ} (hn2 : 2 ≤ n) :
    smallEigenvaluePlus n + smallEigenvalueMinus n =
      -((((n : ℝ) - 1) / n : ℝ) : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smallEigenvaluePlus_def, smallEigenvalueMinus_def]
  push_cast
  field_simp [hn0]
  ring

/-- For `2 ≤ n ≤ 5`, the product of the conjugate eigenvalue pair is `1 / n`. -/
theorem smallEigenvalue_mul {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    smallEigenvaluePlus n * smallEigenvalueMinus n = 1 / (n : ℂ) := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_real : Real.sqrt (4 * deltaSmall n) ^ 2 = 4 * (n : ℝ) - ((n : ℝ) - 1) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), deltaSmall_def]
    ring
  have hsq : ((Real.sqrt (4 * deltaSmall n) : ℝ) : ℂ) ^ 2 =
      4 * (n : ℂ) - ((n : ℂ) - 1) ^ 2 := by
    exact_mod_cast hsq_real
  rw [smallEigenvaluePlus_def, smallEigenvalueMinus_def]
  have hnum :
      (((-((n : ℝ) - 1) : ℝ) : ℂ) + Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) *
        (((-((n : ℝ) - 1) : ℝ) : ℂ) - Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) =
        4 * (n : ℂ) := by
    calc
      (((-((n : ℝ) - 1) : ℝ) : ℂ) + Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ)) *
          (((-((n : ℝ) - 1) : ℝ) : ℂ) - Complex.I * (Real.sqrt (4 * deltaSmall n) : ℝ))
        = (((-((n : ℝ) - 1) : ℝ) : ℂ) ^ 2 -
            Complex.I ^ 2 * ((Real.sqrt (4 * deltaSmall n) : ℝ) : ℂ) ^ 2) := by ring
      _ = (((n : ℂ) - 1) ^ 2 + ((Real.sqrt (4 * deltaSmall n) : ℝ) : ℂ) ^ 2) := by
            rw [Complex.I_sq]
            push_cast
            ring
      _ = 4 * (n : ℂ) := by
            rw [hsq]
            ring
  rw [div_mul_div_comm, hnum]
  field_simp [hn0]
  ring

/-- For `2 ≤ n ≤ 5`, both complex eigenvalues have Euclidean modulus `1 / √n`. -/
theorem smallEigenvalue_norm {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ‖smallEigenvaluePlus n‖ = 1 / Real.sqrt n ∧
      ‖smallEigenvalueMinus n‖ = 1 / Real.sqrt n := by
  have hmul := smallEigenvalue_mul hn2 hn5
  rw [← smallEigenvalue_conj, Complex.mul_conj] at hmul
  have hnsq : Complex.normSq (smallEigenvaluePlus n) = 1 / (n : ℝ) := by
    have hre := congrArg Complex.re hmul
    simpa [one_div] using hre
  have hnorm_plus : ‖smallEigenvaluePlus n‖ = 1 / Real.sqrt n := by
    rw [Complex.norm_def, hnsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨hnorm_plus, ?_⟩
  rw [← smallEigenvalue_conj, Complex.norm_conj, hnorm_plus]

/-- For `2 ≤ n ≤ 5`, `smallEigenvaluePlus n` and `smallEigenvalueMinus n` are roots of the
characteristic polynomial of `baseCycleMatrix n` over `ℂ`. -/
theorem smallEigenvalue_isRoot_charpoly {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    Polynomial.aeval (smallEigenvaluePlus n) (baseCycleMatrix n).charpoly = 0 ∧
      Polynomial.aeval (smallEigenvalueMinus n) (baseCycleMatrix n).charpoly = 0 := by
  have hadd := smallEigenvalue_add hn2
  have hmul := smallEigenvalue_mul hn2 hn5
  have ht : algebraMap ℝ ℂ (((n : ℝ) - 1) / n) =
      -(smallEigenvaluePlus n + smallEigenvalueMinus n) := by
    change ((((n : ℝ) - 1) / n : ℝ) : ℂ) = -(smallEigenvaluePlus n + smallEigenvalueMinus n)
    rw [hadd, neg_neg]
  have hc : algebraMap ℝ ℂ (1 / (n : ℝ)) = smallEigenvaluePlus n * smallEigenvalueMinus n := by
    change ((1 / (n : ℝ) : ℝ) : ℂ) = smallEigenvaluePlus n * smallEigenvalueMinus n
    rw [hmul]
    push_cast
    rfl
  rw [baseCycleMatrix_charpoly]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ht, hc]
  exact ⟨by ring, by ring⟩

/-- Proposed symmetric `2 × 2` base Gram matrix prescribed by `|C|^2 = a`, `|D|^2 = n a`, and
`C · D = (n - 1) / 2 · a`. -/
@[expose] noncomputable def proposedBaseGram (n : ℕ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => ((n : ℝ) - 1) / 2 * a
    | 1, 0 => ((n : ℝ) - 1) / 2 * a
    | 1, 1 => (n : ℝ) * a

/-- Definitional expansion of `proposedBaseGram`. -/
theorem proposedBaseGram_def (n : ℕ) (a : ℝ) :
    proposedBaseGram n a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => ((n : ℝ) - 1) / 2 * a
      | 1, 0 => ((n : ℝ) - 1) / 2 * a
      | 1, 1 => (n : ℝ) * a := rfl

/-- Determinant `a^2 Δ_n` of `proposedBaseGram n a`. -/
theorem proposedBaseGram_det (n : ℕ) (a : ℝ) :
    (proposedBaseGram n a).det = a ^ 2 * deltaSmall n := by
  rw [proposedBaseGram_def, Matrix.det_fin_two, deltaSmall_def]
  simp [Matrix.of_apply]
  ring

/-- Metric entries and Gram determinant of the canonical horizontal base `C, D` for `2 ≤ n ≤ 5`
and `a > 0`. -/
theorem smallBase_gram_entries {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    let C := smallTetPoints n a 2
    let D := smallTetPoints n a 3
    ‖C‖ ^ 2 = a ∧
      ‖D‖ ^ 2 = (n : ℝ) * a ∧
      ⟪C, D⟫ = ((n : ℝ) - 1) / 2 * a ∧
      (Matrix.gram ℝ ![C, D]).det = a ^ 2 * deltaSmall n := by
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqΔa : Real.sqrt (deltaSmall n * a) ^ 2 = deltaSmall n * a :=
    Real.sq_sqrt (mul_pos hΔ ha).le
  have hmul_a : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hC : ‖smallTetPoints n a 2‖ ^ 2 = a := by
    rw [smallTetPoints_two, norm_sq_mkVec3, hsqa]
    ring
  have hD : ‖smallTetPoints n a 3‖ ^ 2 = (n : ℝ) * a := by
    rw [smallTetPoints_three, norm_sq_mkVec3, mul_pow, hsqa, hsqΔa, deltaSmall_def]
    ring
  have hCD : ⟪smallTetPoints n a 2, smallTetPoints n a 3⟫ = ((n : ℝ) - 1) / 2 * a := by
    rw [smallTetPoints_two, smallTetPoints_three, inner_mkVec3]
    calc
      Real.sqrt a * (((n : ℝ) - 1) / 2 * Real.sqrt a) + 0 * Real.sqrt (deltaSmall n * a) + 0 * 0
        = ((n : ℝ) - 1) / 2 * (Real.sqrt a * Real.sqrt a) := by ring
      _ = ((n : ℝ) - 1) / 2 * a := by rw [hmul_a]
  refine ⟨hC, hD, hCD, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, hC, hD]
  have hDC : ⟪smallTetPoints n a 3, smallTetPoints n a 2⟫ = ((n : ℝ) - 1) / 2 * a := by
    rw [real_inner_comm]
    exact hCD
  rw [hCD, hDC, deltaSmall_def]
  ring

/-- For `2 ≤ n ≤ 5` and `a > 0`, the Euclidean Gram matrix of `C, D` realizes `proposedBaseGram`. -/
theorem smallBase_gram_eq_proposed {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    Matrix.gram ℝ ![smallTetPoints n a 2, smallTetPoints n a 3] = proposedBaseGram n a := by
  obtain ⟨hC, hD, hCD, _⟩ := smallBase_gram_entries hn2 hn5 ha
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [proposedBaseGram_def, real_inner_self_eq_norm_sq] using hC
  · simpa [proposedBaseGram_def] using hCD
  · simpa [proposedBaseGram_def, real_inner_comm] using hCD
  · simpa [proposedBaseGram_def, real_inner_self_eq_norm_sq] using hD

/-- Positive definiteness of the Euclidean Gram matrix of the coordinate formula `(C, D)` holds if
and only if `n ≤ 5` (for `n ≥ 6`, `Δ_n < 0` collapses the second coordinate of `D` to `0`). -/
theorem smallBase_gram_posDef_iff {n : ℕ} (hn2 : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    (Matrix.gram ℝ
        ![mkVec3 (Real.sqrt a) 0 0,
          mkVec3 (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a)) 0]).PosDef ↔
      n ≤ 5 := by
  let v : Fin 2 → Vec3 :=
    ![mkVec3 (Real.sqrt a) 0 0,
      mkVec3 (((n : ℝ) - 1) / 2 * Real.sqrt a) (Real.sqrt (deltaSmall n * a)) 0]
  rw [Matrix.posDef_gram_iff_linearIndependent, ← Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro hdet
    by_contra hgt
    have hdel_le : deltaSmall n ≤ 0 := by
      by_contra hpos
      exact hgt ((deltaSmall_pos_iff hn2).mp (lt_of_not_ge hpos))
    have hsqrt0 : Real.sqrt (deltaSmall n * a) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hdel_le ha.le)
    apply hdet
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsqrt0, inner_mkVec3]
    ring
  · intro hn5
    have hent := (smallBase_gram_entries hn2 hn5 ha).2.2.2
    have hpos : 0 < a ^ 2 * deltaSmall n := mul_pos (pow_pos ha 2) (deltaSmall_pos hn2 hn5)
    change (Matrix.gram ℝ v).det ≠ 0
    rw [show v = ![smallTetPoints n a 2, smallTetPoints n a 3] by
      ext i
      fin_cases i <;> simp [v, smallTetPoints_two, smallTetPoints_three]]
    rw [hent]
    exact hpos.ne'

/-- Positive definiteness of the un-clamped symmetric `2 × 2` matrix `proposedBaseGram n a` holds
if and only if `n ≤ 5` (equivalently `matrixDiscriminant n < 0`). -/
theorem proposedBaseGram_posDef_iff {n : ℕ} (hn2 : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    (proposedBaseGram n a).PosDef ↔ n ≤ 5 := by
  constructor
  · intro hpd
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hpd
    let x : Fin 2 → ℝ := ![-(((n : ℝ) - 1) / 2), 1]
    have hx : x ≠ 0 := by
      intro h0
      have h1 : x 1 = 0 := congrFun h0 1
      norm_num [x] at h1
    have hqf : 0 < star x ⬝ᵥ (proposedBaseGram n a *ᵥ x) := hpd.2 hx
    have hval : star x ⬝ᵥ (proposedBaseGram n a *ᵥ x) = deltaSmall n * a := by
      simp [x, proposedBaseGram_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, deltaSmall_def]
      ring
    rw [hval] at hqf
    exact (deltaSmall_pos_iff hn2).mp (pos_of_mul_pos_left hqf ha.le)
  · intro hn5
    rw [← smallBase_gram_eq_proposed hn2 hn5 ha, smallTetPoints_two, smallTetPoints_three]
    exact (smallBase_gram_posDef_iff hn2 ha).mpr hn5

/-- Under one two-step horizontal update `C' = -D / n`, `D' = C - ((n - 1) / n) D`, every entry of
the Euclidean base Gram matrix scales by `1 / n`. -/
theorem smallBase_gram_update {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {a : ℝ} (ha : 0 < a) :
    let C := smallTetPoints n a 2
    let D := smallTetPoints n a 3
    let C' := (-((1 : ℝ) / n)) • D
    let D' := C - (((n : ℝ) - 1) / n) • D
    ‖C'‖ ^ 2 = a / n ∧
      ‖D'‖ ^ 2 = a ∧
      ⟪C', D'⟫ = ((n : ℝ) - 1) / (2 * n) * a ∧
      Matrix.gram ℝ ![C', D'] = (1 / (n : ℝ)) • Matrix.gram ℝ ![C, D] := by
  obtain ⟨hC, hD, hCD, _⟩ := smallBase_gram_entries hn2 hn5 ha
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let C := smallTetPoints n a 2
  let D := smallTetPoints n a 3
  let C' := (-((1 : ℝ) / n)) • D
  let D' := C - (((n : ℝ) - 1) / n) • D
  have hC' : ‖C'‖ ^ 2 = a / n := by
    dsimp [C']
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hD]
    field_simp [hn0]
  have hD' : ‖D'‖ ^ 2 = a := by
    dsimp [D']
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hC, hCD, hD]
    field_simp [hn0]
    ring
  have hCD' : ⟪C', D'⟫ = ((n : ℝ) - 1) / (2 * n) * a := by
    dsimp [C', D']
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm]
    change -((1 : ℝ) / n) * ⟪smallTetPoints n a 2, smallTetPoints n a 3⟫ -
        -((1 : ℝ) / n) * ((((n : ℝ) - 1) / n) * ‖smallTetPoints n a 3‖ ^ 2) =
      ((n : ℝ) - 1) / (2 * n) * a
    rw [hCD, hD]
    field_simp [hn0]
    ring
  refine ⟨hC', hD', hCD', ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪C', C'⟫ = (1 / (n : ℝ)) * ⟪C, C⟫
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hC', hC]
    ring
  · change ⟪C', D'⟫ = (1 / (n : ℝ)) * ⟪C, D⟫
    rw [hCD', hCD]
    ring
  · have hDC' : ⟪D', C'⟫ = ((n : ℝ) - 1) / (2 * n) * a := by
      rw [real_inner_comm]
      exact hCD'
    have hDC : ⟪D, C⟫ = ((n : ℝ) - 1) / 2 * a := by
      rw [real_inner_comm]
      exact hCD
    change ⟪D', C'⟫ = (1 / (n : ℝ)) * ⟪D, C⟫
    rw [hDC', hDC]
    ring
  · change ⟪D', D'⟫ = (1 / (n : ℝ)) * ⟪D, D⟫
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hD', hD]
    field_simp [hn0]

/-! ### 4. Real Eigenvalues, Eigenvectors, and Flat vs `2`--`1`--`1` Skinny Clustering -/

/-- For `n ≥ 6`, the characteristic polynomial of `baseCycleMatrix n` has distinct negative real
roots `-qLarge n < -pLarge n < 0`. -/
theorem baseCycleMatrix_charpoly_roots_large {n : ℕ} (hn : 6 ≤ n) :
    Polynomial.eval (-pLarge n) (baseCycleMatrix n).charpoly = 0 ∧
      Polynomial.eval (-qLarge n) (baseCycleMatrix n).charpoly = 0 ∧
      -qLarge n < -pLarge n ∧
      -pLarge n < 0 := by
  have hadd := pLarge_add_qLarge hn
  have hmul := pLarge_mul_qLarge hn
  rw [baseCycleMatrix_charpoly, ← hadd, ← hmul]
  refine ⟨?_, ?_, neg_lt_neg (pLarge_lt_qLarge hn), neg_lt_zero.mpr (pLarge_pos hn)⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    ring

/-- For `n ≥ 6`, `(pLarge n, 1)` is an eigenvector of `baseCycleMatrix n` with eigenvalue
`-qLarge n`. -/
theorem baseCycleMatrix_mulVec_pLarge {n : ℕ} (hn : 6 ≤ n) :
    baseCycleMatrix n *ᵥ ![pLarge n, 1] = (-qLarge n) • ![pLarge n, 1] := by
  rw [baseCycleMatrix_mulVec, ← pLarge_mul_qLarge hn, ← pLarge_add_qLarge hn]
  ext i
  fin_cases i <;> simp; ring

/-- For `n ≥ 6`, `(qLarge n, 1)` is an eigenvector of `baseCycleMatrix n` with eigenvalue
`-pLarge n`. -/
theorem baseCycleMatrix_mulVec_qLarge {n : ℕ} (hn : 6 ≤ n) :
    baseCycleMatrix n *ᵥ ![qLarge n, 1] = (-pLarge n) • ![qLarge n, 1] := by
  rw [baseCycleMatrix_mulVec, ← pLarge_mul_qLarge hn, ← pLarge_add_qLarge hn]
  ext i
  fin_cases i <;> simp

/-- After incorporating the sign-reversing `π`-rotation `-baseCycleMatrix n` at each cycle, the
`k`-th horizontal coordinate columns of `largeTetPoints n k` are generated by iterating
`-baseCycleMatrix n` on the eigenvectors `(pLarge n, 1)` and `(qLarge n, 1)`. -/
theorem largeTet_horizontal_eq_neg_baseCycleMatrix_pow {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    ![(largeTetPoints n k 2) 0, (largeTetPoints n k 3) 0] =
        ((-baseCycleMatrix n) ^ k) *ᵥ ![pLarge n, 1] ∧
      ![(largeTetPoints n k 2) 1, (largeTetPoints n k 3) 1] =
        ((-baseCycleMatrix n) ^ k) *ᵥ ![qLarge n, 1] := by
  have hp_pow :
      ((-baseCycleMatrix n) ^ k) *ᵥ ![pLarge n, 1] = (qLarge n) ^ k • ![pLarge n, 1] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.neg_mulVec,
        baseCycleMatrix_mulVec_pLarge hn, neg_smul, neg_neg, smul_smul, ← pow_succ]
  have hq_pow :
      ((-baseCycleMatrix n) ^ k) *ᵥ ![qLarge n, 1] = (pLarge n) ^ k • ![qLarge n, 1] := by
    clear hp_pow
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.neg_mulVec,
        baseCycleMatrix_mulVec_qLarge hn, neg_smul, neg_neg, smul_smul, ← pow_succ]
  rw [hp_pow, hq_pow]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [mul_comm]
  · ext i
    fin_cases i <;> simp [mul_comm]

private lemma tendsto_mkVec3 {α : Type*} {l : Filter α} {fx fy fz : α → ℝ} {x y z : ℝ}
    (hx : Tendsto fx l (nhds x)) (hy : Tendsto fy l (nhds y)) (hz : Tendsto fz l (nhds z)) :
    Tendsto (fun t ↦ mkVec3 (fx t) (fy t) (fz t)) l (nhds (mkVec3 x y z)) := by
  have heq (a b c : ℝ) :
      mkVec3 a b c = a • mkVec3 1 0 0 + b • mkVec3 0 1 0 + c • mkVec3 0 0 1 := by
    apply vec3_ext <;> simp
  rw [show (fun t ↦ mkVec3 (fx t) (fy t) (fz t)) =
      fun t ↦ fx t • mkVec3 1 0 0 + fy t • mkVec3 0 1 0 + fz t • mkVec3 0 0 1 from
      funext fun t ↦ heq _ _ _, heq x y z]
  exact ((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)

/-- Nondegeneracy of the rescaled limiting base triangle for `2 ≤ n ≤ 5`. -/
theorem smallTet_flat_base_noncollinear {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    ¬ Collinear ℝ
      ({mkVec3 0 0 0, mkVec3 1 0 0,
        mkVec3 (((n : ℝ) - 1) / 2) (Real.sqrt (deltaSmall n)) 0} : Set Vec3) := by
  rw [← affineIndependent_iff_not_collinear_set (k := ℝ)]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
  let e2 : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  rw [← linearIndependent_equiv e2]
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hsum :
      c 0 • (mkVec3 1 0 0 - mkVec3 0 0 0) +
        c 1 • (mkVec3 (((n : ℝ) - 1) / 2) (Real.sqrt (deltaSmall n)) 0 - mkVec3 0 0 0) = 0 := by
    simpa [Fin.sum_univ_two, e2, vsub_eq_sub] using hc
  have hsqΔ : Real.sqrt (deltaSmall n) ≠ 0 :=
    (Real.sqrt_pos.mpr (deltaSmall_pos hn2 hn5)).ne'
  have h1 : c 1 * Real.sqrt (deltaSmall n) = 0 := by
    simpa using congrArg (fun v : Vec3 ↦ v 1) hsum
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hsqΔ
  have h0 : c 0 + c 1 * (((n : ℝ) - 1) / 2) = 0 := by
    simpa using congrArg (fun v : Vec3 ↦ v 0) hsum
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_mul, add_zero] at h0
    exact h0
  fin_cases i <;> assumption

/-- Flat rescaled vertex limits for `2 ≤ n ≤ 5`: rescaling `E_n(n^{-k})` by `(√n)^k` leaves the
nondegenerate horizontal base triangle fixed while the apex `A_k` coalesces with
`B_k = (0, 0, 0)`. -/
theorem smallTet_flat_rescaled_limits {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (∀ k : ℕ, (Real.sqrt n) ^ k • smallTetPoints n (1 / (n : ℝ) ^ k) 1 = mkVec3 0 0 0) ∧
      (∀ k : ℕ, (Real.sqrt n) ^ k • smallTetPoints n (1 / (n : ℝ) ^ k) 2 = mkVec3 1 0 0) ∧
      (∀ k : ℕ, (Real.sqrt n) ^ k • smallTetPoints n (1 / (n : ℝ) ^ k) 3 =
        mkVec3 (((n : ℝ) - 1) / 2) (Real.sqrt (deltaSmall n)) 0) ∧
      Tendsto (fun k : ℕ ↦ (Real.sqrt n) ^ k • smallTetPoints n (1 / (n : ℝ) ^ k) 0)
        atTop (nhds (mkVec3 0 0 0)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hΔ : 0 < deltaSmall n := deltaSmall_pos hn2 hn5
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_pow (k : ℕ) : Real.sqrt ((n : ℝ) ^ k) = (Real.sqrt n) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hn_pos.le k), ih, pow_succ]
  have hcancel (k : ℕ) : (Real.sqrt n) ^ k * Real.sqrt (1 / (n : ℝ) ^ k) = 1 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt_pow,
      mul_one_div_cancel (pow_pos hsqrt_pos k).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simp
  · intro k
    rw [smallTetPoints_two, mkVec3_smul, hcancel k, mul_zero]
  · intro k
    rw [smallTetPoints_three, mkVec3_smul, Real.sqrt_mul hΔ.le, mul_zero]
    congr 1
    · calc
        (Real.sqrt n) ^ k * (((n : ℝ) - 1) / 2 * Real.sqrt (1 / (n : ℝ) ^ k))
          = ((n : ℝ) - 1) / 2 * ((Real.sqrt n) ^ k * Real.sqrt (1 / (n : ℝ) ^ k)) := by ring
        _ = ((n : ℝ) - 1) / 2 := by rw [hcancel k, mul_one]
    · calc
        (Real.sqrt n) ^ k * (Real.sqrt (deltaSmall n) * Real.sqrt (1 / (n : ℝ) ^ k))
          = Real.sqrt (deltaSmall n) * ((Real.sqrt n) ^ k * Real.sqrt (1 / (n : ℝ) ^ k)) := by ring
        _ = Real.sqrt (deltaSmall n) := by rw [hcancel k, mul_one]
  · have hz (k : ℕ) :
        (Real.sqrt n) ^ k • smallTetPoints n (1 / (n : ℝ) ^ k) 0 =
          mkVec3 0 0 ((1 / Real.sqrt n) ^ k) := by
      rw [smallTetPoints_zero, mkVec3_smul, mul_zero]
      congr 1
      have hnk : (n : ℝ) ^ k = (Real.sqrt n) ^ k * (Real.sqrt n) ^ k := by
        rw [← mul_pow, Real.mul_self_sqrt hn_pos.le]
      rw [one_div_pow, hnk]
      field_simp [(pow_pos hsqrt_pos k).ne']
    simp_rw [hz]
    have hlt1 : 1 / Real.sqrt n < 1 := by
      rw [div_lt_one hsqrt_pos, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
    exact tendsto_mkVec3 tendsto_const_nhds tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1)

/-- Skinny `2`--`1`--`1` rescaled vertex limits for `n ≥ 6`: rescaling `F_k` by `q^{-k}` sends
`A_k` and `B_k` to `(0, 0, 0)`, `C_k` to the interior point `(p, 0, 0)`, and `D_k` to
`(1, 0, 0)`. -/
theorem largeTet_skinny_rescaled_limits {n : ℕ} (hn : 6 ≤ n) :
    Tendsto (fun k : ℕ ↦ (qLarge n)⁻¹ ^ k • largeTetPoints n k 0)
        atTop (nhds (mkVec3 0 0 0)) ∧
      (∀ k : ℕ, (qLarge n)⁻¹ ^ k • largeTetPoints n k 1 = mkVec3 0 0 0) ∧
      Tendsto (fun k : ℕ ↦ (qLarge n)⁻¹ ^ k • largeTetPoints n k 2)
        atTop (nhds (mkVec3 (pLarge n) 0 0)) ∧
      Tendsto (fun k : ℕ ↦ (qLarge n)⁻¹ ^ k • largeTetPoints n k 3)
        atTop (nhds (mkVec3 1 0 0)) ∧
      0 < pLarge n ∧ pLarge n < 1 := by
  have hp_pos : 0 < pLarge n := pLarge_pos hn
  have hq_pos : 0 < qLarge n := qLarge_pos hn
  have hp_lt_one : pLarge n < 1 := pLarge_lt_one hn
  have hratio_lt_one : pLarge n / qLarge n < 1 := pLarge_div_qLarge_lt_one hn
  have hpow_p : Tendsto (fun k : ℕ ↦ (pLarge n) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp_pos.le hp_lt_one
  have hpow_ratio : Tendsto (fun k : ℕ ↦ (pLarge n / qLarge n) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt_one
  refine ⟨?_, ?_, ?_, ?_, hp_pos, hp_lt_one⟩
  · have h0 (k : ℕ) :
        (qLarge n)⁻¹ ^ k • largeTetPoints n k 0 = mkVec3 0 0 ((pLarge n) ^ k) := by
      have hinv : (qLarge n)⁻¹ * (n : ℝ)⁻¹ = pLarge n := by
        have hmul : pLarge n * qLarge n = (n : ℝ)⁻¹ := by
          simpa [one_div] using pLarge_mul_qLarge hn
        rw [← hmul]
        field_simp [hq_pos.ne']
      rw [largeTetPoints_zero, mkVec3_smul, mul_zero, ← mul_pow, hinv]
    simp_rw [h0]
    exact tendsto_mkVec3 tendsto_const_nhds tendsto_const_nhds hpow_p
  · intro k
    simp
  · have h2 (k : ℕ) :
        (qLarge n)⁻¹ ^ k • largeTetPoints n k 2 =
          mkVec3 (pLarge n) (qLarge n * (pLarge n / qLarge n) ^ k) 0 := by
      rw [largeTetPoints_two, mkVec3_smul, mul_zero]
      congr 1
      · rw [inv_pow]
        field_simp [(pow_pos hq_pos k).ne']
      · rw [div_pow, inv_pow]
        field_simp [(pow_pos hq_pos k).ne']
    simp_rw [h2]
    have hy : Tendsto (fun k : ℕ ↦ qLarge n * (pLarge n / qLarge n) ^ k) atTop (nhds 0) := by
      simpa using hpow_ratio.const_mul (qLarge n)
    exact tendsto_mkVec3 tendsto_const_nhds hy tendsto_const_nhds
  · have h3 (k : ℕ) :
        (qLarge n)⁻¹ ^ k • largeTetPoints n k 3 =
          mkVec3 1 ((pLarge n / qLarge n) ^ k) 0 := by
      rw [largeTetPoints_three, mkVec3_smul, mul_zero]
      congr 1
      · rw [inv_pow]
        exact inv_mul_cancel₀ (pow_pos hq_pos k).ne'
      · rw [div_pow, inv_pow, inv_mul_eq_div]
    simp_rw [h3]
    exact tendsto_mkVec3 tendsto_const_nhds hpow_ratio tendsto_const_nhds

/-- For `n ≥ 6`, the limiting rescaled vertex `(pLarge n, 0, 0)` of `C_k` lies strictly in the
open line segment between the endpoints `(0, 0, 0)` and `(1, 0, 0)`. -/
theorem largeTet_skinny_interior_point {n : ℕ} (hn : 6 ≤ n) :
    mkVec3 (pLarge n) 0 0 ∈ openSegment ℝ (mkVec3 0 0 0) (mkVec3 1 0 0) := by
  refine ⟨1 - pLarge n, pLarge n, sub_pos.mpr (pLarge_lt_one hn), pLarge_pos hn, by ring, ?_⟩
  apply vec3_ext <;> simp

end Papers.arxiv_2609_29153
