module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Norms, Relative Backward Errors, and Kantorovich Contraction

This module bridges `PaperLib`'s matrix spectral norms, extremal eigenvalues, energy norms,
and normwise backward errors into `namespace Papers.«arxiv-2609.08066»`:

1. **Entrywise-to-spectral norm comparison (`c_A = ‖|A|‖_2 / ‖A‖_2 ∈ [1, √n]`)** and
   symmetrization / skew-symmetrization norm contractions.
2. **Normwise relative and matrix-only backward errors** (`relBackwardError`,
   `matrixOnlyBackwardError`), Rigal–Gaches optimality, and exact scaling invariance.
3. **SPD inverse energy norm and Kantorovich inequality**: `invEnergyNorm` (bridged to
   `Matrix.energyNorm` on `A⁻¹`), extremal Rayleigh bounds, the Kantorovich inequality, and
   exact steepest-descent contraction in the `A⁻¹`-norm.

## Main declarations

- `Papers.«arxiv-2609.08066».l2_opNorm_le_of_entryAbs_le`,
  `Papers.«arxiv-2609.08066».spectralNorm_le_of_entryAbs_le`,
  `Papers.«arxiv-2609.08066».entryAbsCondFactor`,
  `Papers.«arxiv-2609.08066».one_le_entryAbsCondFactor`,
  `Papers.«arxiv-2609.08066».entryAbsCondFactor_le_sqrt`.
- `Papers.«arxiv-2609.08066».relBackwardError`,
  `Papers.«arxiv-2609.08066».matrixOnlyBackwardError`,
  `Papers.«arxiv-2609.08066».isLeast_relBackwardError`,
  `Papers.«arxiv-2609.08066».relBackwardError_smul_scaling`,
  `Papers.«arxiv-2609.08066».matrixOnlyBackwardError_smul_scaling`.
- `Papers.«arxiv-2609.08066».symPart`, `Papers.«arxiv-2609.08066».skewPart`,
  `Papers.«arxiv-2609.08066».spectralNorm_symPart_le`,
  `Papers.«arxiv-2609.08066».spectralNorm_skewPart_le`.
- `Papers.«arxiv-2609.08066».invEnergyNorm`,
  `l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`,
  `Papers.«arxiv-2609.08066».sq_norm_le_energyNorm_mul_invEnergyNorm`,
  `Papers.«arxiv-2609.08066».kantorovich_ineq`,
  `Papers.«arxiv-2609.08066».kantorovich_ineq_l2CondNumber`,
  `Papers.«arxiv-2609.08066».invEnergyNorm_sd_exact_contraction`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - `\label{eq:backward-error}`, `\label{eq:matrix-only-eta}`, `\label{eq:matrix-only-cross}`,
    `\label{eq:cg-scaling-map}`: `relBackwardError`, `matrixOnlyBackwardError`,
    `matrixOnlyBackwardError_le_iff`, `relBackwardError_smul_scaling`,
    `matrixOnlyBackwardError_smul_scaling`.
  - Section `\label{sec:sd-positive}` ($c_A \in [1, \sqrt n]$, Kantorovich inequality,
    `\label{eq:three-inequalities}`): `entryAbsCondFactor`,
    `sq_norm_le_energyNorm_mul_invEnergyNorm`, `kantorovich_ineq`,
    `invEnergyNorm_sd_exact_contraction`.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### `entryAbs` spectral-norm comparison and `c_A = ‖|A|‖_2 / ‖A‖_2` -/

section EntryAbsL2OpNorm

/-- Monotonicity of the `ℓ²` operator norm under an entrywise absolute-value bound:
if `|E i j| ≤ B i j` for all `i, j`, then `‖E‖ ≤ ‖B‖`. -/
theorem l2_opNorm_le_of_entryAbs_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {E B : Matrix m n ℝ} (h : ∀ i j, |E i j| ≤ B i j) : ‖E‖ ≤ ‖B‖ := by
  let TE := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap E
  refine TE.opNorm_le_bound (norm_nonneg B) fun x ↦ ?_
  let xabs : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ |x.ofLp j|)
  have hxabs_norm : ‖xabs‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [xabs]
  have hsq : ‖TE x‖ ^ 2 ≤ ‖B.toEuclideanLin xabs‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ‖(TE x).ofLp i‖ ≤ ‖(B.toEuclideanLin xabs).ofLp i‖ := by
      have hBnn : 0 ≤ (B.toEuclideanLin xabs).ofLp i := by
        change 0 ≤ ∑ j : n, B i j * |x.ofLp j|
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg ((abs_nonneg (E i j)).trans (h i j)) (abs_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hBnn]
      change |∑ j : n, E i j * x.ofLp j| ≤ ∑ j : n, B i j * |x.ofLp j|
      calc |∑ j : n, E i j * x.ofLp j|
          ≤ ∑ j : n, |E i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |E i j| * |x.ofLp j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : n, B i j * |x.ofLp j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  have hle : ‖TE x‖ ≤ ‖B.toEuclideanLin xabs‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hBx : ‖B.toEuclideanLin xabs‖ ≤ ‖B‖ * ‖xabs‖ := by
    have hm := B.l2_opNorm_mulVec xabs
    have heq : (EuclideanSpace.equiv m ℝ).symm (B *ᵥ xabs.ofLp) = B.toEuclideanLin xabs := rfl
    rwa [heq] at hm
  exact hle.trans (hBx.trans_eq (by rw [hxabs_norm]))

/-- Monotonicity of `Matrix.spectralNorm` under an entrywise absolute-value bound:
if `|E i j| ≤ B i j` for all `i, j`, then `Matrix.spectralNorm E ≤ Matrix.spectralNorm B`. -/
theorem spectralNorm_le_of_entryAbs_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {E B : Matrix m n ℝ} (h : ∀ i j, |E i j| ≤ B i j) :
    Matrix.spectralNorm E ≤ Matrix.spectralNorm B := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
  exact l2_opNorm_le_of_entryAbs_le h

/-- `‖A‖ ≤ ‖Matrix.entryAbs A‖` in the `ℓ²` operator norm. -/
theorem l2_opNorm_le_l2_opNorm_entryAbs {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ ‖A.entryAbs‖ :=
  l2_opNorm_le_of_entryAbs_le fun i j ↦ by simp [Matrix.entryAbs_apply]

/-- `‖Matrix.entryAbs A‖ ≤ √(Fintype.card n) * ‖A‖` in the `ℓ²` operator norm. -/
theorem l2_opNorm_entryAbs_le_sqrt_mul_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A.entryAbs‖ ≤ Real.sqrt (Fintype.card n) * ‖A‖ := by
  have h1 := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A.entryAbs).1
  have h2 := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).2
  have hsum : ∑ i : m, ∑ j : n, ‖A.entryAbs i j‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.entryAbs_apply, Real.norm_eq_abs]
  rw [hsum] at h1
  have hrank : A.rank ≤ Fintype.card n := by
    simpa using A.rank_le_card_width
  have hsqrt : Real.sqrt A.rank ≤ Real.sqrt (Fintype.card n) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hrank)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg A)))

/-- The entrywise-to-spectral norm ratio `c_A = ‖Matrix.entryAbs A‖ / ‖A‖`. -/
noncomputable def entryAbsCondFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖A.entryAbs‖ / ‖A‖

/-- Definitional expansion of `entryAbsCondFactor`. -/
theorem entryAbsCondFactor_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    entryAbsCondFactor A = ‖A.entryAbs‖ / ‖A‖ := by rfl

/-- For every nonzero square matrix `A`, `1 ≤ entryAbsCondFactor A`. -/
theorem one_le_entryAbsCondFactor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) :
    1 ≤ entryAbsCondFactor A := by
  rw [entryAbsCondFactor_def, one_le_div (norm_pos_iff.mpr hA)]
  exact l2_opNorm_le_l2_opNorm_entryAbs A

/-- For every square matrix `A`, `entryAbsCondFactor A ≤ Real.sqrt n`. -/
theorem entryAbsCondFactor_le_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    entryAbsCondFactor A ≤ Real.sqrt n := by
  by_cases hA : A = 0
  · subst hA; simp [entryAbsCondFactor_def]
  · rw [entryAbsCondFactor_def, div_le_iff₀ (norm_pos_iff.mpr hA)]
    simpa [Fintype.card_fin] using l2_opNorm_entryAbs_le_sqrt_mul_l2_opNorm A

end EntryAbsL2OpNorm

/-! ### Symmetrization contractions in `Matrix.spectralNorm` -/

section SymSkew

/-- Symmetric part `(1 / 2) • (X + Xᵀ)` of a square real matrix. -/
noncomputable def symPart {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X + Xᵀ)

/-- Skew-symmetric part `(1 / 2) • (X - Xᵀ)` of a square real matrix. -/
noncomputable def skewPart {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X - Xᵀ)

theorem symPart_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    symPart X = (1 / 2 : ℝ) • (X + Xᵀ) := by rfl

theorem skewPart_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    skewPart X = (1 / 2 : ℝ) • (X - Xᵀ) := by rfl

theorem isSymm_symPart {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : (symPart X).IsSymm := by
  ext i j; simp [symPart_def]; ring

theorem transpose_skewPart {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (skewPart X)ᵀ = -skewPart X := by
  ext i j; simp [skewPart_def]; ring

/-- Symmetrization is a contraction in the spectral norm: `‖symPart X‖₂ ≤ ‖X‖₂`. -/
theorem spectralNorm_symPart_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (symPart X) ≤ Matrix.spectralNorm X := by
  rw [symPart_def, Matrix.spectralNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * Matrix.spectralNorm (X + Xᵀ)
      ≤ (1 / 2 : ℝ) * (Matrix.spectralNorm X + Matrix.spectralNorm Xᵀ) :=
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_add_le X Xᵀ) (by norm_num)
    _ = (1 / 2 : ℝ) * (Matrix.spectralNorm X + Matrix.spectralNorm X) := by
        rw [Matrix.spectralNorm_transpose]
    _ = Matrix.spectralNorm X := by ring

/-- Skew-symmetrization is a contraction in the spectral norm: `‖skewPart X‖₂ ≤ ‖X‖₂`. -/
theorem spectralNorm_skewPart_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (skewPart X) ≤ Matrix.spectralNorm X := by
  rw [skewPart_def, Matrix.spectralNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * Matrix.spectralNorm (X - Xᵀ)
      ≤ (1 / 2 : ℝ) * (Matrix.spectralNorm X + Matrix.spectralNorm Xᵀ) :=
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le X Xᵀ) (by norm_num)
    _ = (1 / 2 : ℝ) * (Matrix.spectralNorm X + Matrix.spectralNorm X) := by
        rw [Matrix.spectralNorm_transpose]
    _ = Matrix.spectralNorm X := by ring

end SymSkew

/-! ### Normwise relative and matrix-only backward errors -/

section RelativeBackwardErrors

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Normwise relative backward error `η(x) = ‖b - A x‖ / (‖A‖ * ‖x‖ + ‖b‖)` (and `0` when the
denominator vanishes). -/
noncomputable def relBackwardError (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : ℝ :=
  A.normwiseBackwardError b x ‖A‖ ‖b‖

/-- Definitional expansion of `relBackwardError`. -/
theorem relBackwardError_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    relBackwardError A b x = A.normwiseBackwardError b x ‖A‖ ‖b‖ := by rfl

/-- Matrix-only relative backward error `η_A(x) = ‖b - A x‖ / (‖A‖ * ‖x‖)` (and `0` when
`‖A‖ * ‖x‖ = 0`). -/
noncomputable def matrixOnlyBackwardError (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : ℝ :=
  A.normwiseBackwardError b x ‖A‖ 0

/-- Definitional expansion of `matrixOnlyBackwardError`. -/
theorem matrixOnlyBackwardError_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    matrixOnlyBackwardError A b x = A.normwiseBackwardError b x ‖A‖ 0 := by rfl

theorem relBackwardError_nonneg (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : 0 ≤ relBackwardError A b x :=
  A.normwiseBackwardError_nonneg b x ‖A‖ ‖b‖

theorem matrixOnlyBackwardError_nonneg (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : 0 ≤ matrixOnlyBackwardError A b x :=
  A.normwiseBackwardError_nonneg b x ‖A‖ 0

/-- Explicit quotient formula for `relBackwardError` when `0 < ‖A‖ * ‖x‖ + ‖b‖`. -/
theorem relBackwardError_of_pos (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (hpos : 0 < ‖A‖ * ‖x‖ + ‖b‖) :
    relBackwardError A b x = ‖b - A.toEuclideanLin x‖ / (‖A‖ * ‖x‖ + ‖b‖) :=
  A.normwiseBackwardError_of_pos b x hpos

/-- Explicit quotient formula for `matrixOnlyBackwardError` when `A ≠ 0` and `x ≠ 0`. -/
theorem matrixOnlyBackwardError_of_ne_zero {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hA : A ≠ 0) (hx : x ≠ 0) :
    matrixOnlyBackwardError A b x = ‖b - A.toEuclideanLin x‖ / (‖A‖ * ‖x‖) := by
  have hpos : 0 < ‖A‖ * ‖x‖ + 0 := by
    rw [add_zero]; exact mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hx)
  simpa [matrixOnlyBackwardError_def] using A.normwiseBackwardError_of_pos b x hpos

/-- At `x = 0` with `b ≠ 0`, the normwise relative backward error equals `1`. -/
theorem relBackwardError_zero_right (A : Matrix m n 𝕜) {b : EuclideanSpace 𝕜 m} (hb : b ≠ 0) :
    relBackwardError A b 0 = 1 := by
  have hpos : 0 < ‖A‖ * ‖(0 : EuclideanSpace 𝕜 n)‖ + ‖b‖ := by
    simpa using norm_pos_iff.mpr hb
  rw [relBackwardError_of_pos A b 0 hpos]
  simp [div_self (norm_ne_zero_iff.mpr hb)]

/-- For nonzero `A` and `x`, `η(x) ≤ η_A(x)`. -/
theorem relBackwardError_le_matrixOnlyBackwardError {A : Matrix m n 𝕜}
    (b : EuclideanSpace 𝕜 m) {x : EuclideanSpace 𝕜 n} (hA : A ≠ 0) (hx : x ≠ 0) :
    relBackwardError A b x ≤ matrixOnlyBackwardError A b x := by
  have hAx_pos : 0 < ‖A‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hx)
  have hden_pos : 0 < ‖A‖ * ‖x‖ + ‖b‖ := by linarith [norm_nonneg b]
  rw [relBackwardError_of_pos A b x hden_pos, matrixOnlyBackwardError_of_ne_zero hA hx]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hAx_pos (by linarith [norm_nonneg b])

/-- Cross-multiplied characterization of `matrixOnlyBackwardError`: for `A ≠ 0` and `x ≠ 0`,
`matrixOnlyBackwardError A b x ≤ ε ↔ ‖b - A x‖ ≤ ε * ‖A‖ * ‖x‖`. -/
theorem matrixOnlyBackwardError_le_iff {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {x : EuclideanSpace 𝕜 n} (hA : A ≠ 0) (hx : x ≠ 0) (ε : ℝ) :
    matrixOnlyBackwardError A b x ≤ ε ↔ ‖b - A.toEuclideanLin x‖ ≤ ε * ‖A‖ * ‖x‖ := by
  have hpos : 0 < ‖A‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hx)
  rw [matrixOnlyBackwardError_of_ne_zero hA hx, div_le_iff₀ hpos, mul_assoc]

/-- Rigal–Gaches variational minimality of `relBackwardError`: when `0 < ‖A‖ * ‖x‖ + ‖b‖`,
`relBackwardError A b x` is the least relative normwise perturbation making `x` an exact
solution. -/
theorem isLeast_relBackwardError (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) (hpos : 0 < ‖A‖ * ‖x‖ + ‖b‖) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix m n 𝕜) (Δb : EuclideanSpace 𝕜 m),
        (A + ΔA).toEuclideanLin x = b + Δb ∧ ‖ΔA‖ ≤ ε * ‖A‖ ∧ ‖Δb‖ ≤ ε * ‖b‖}
      (relBackwardError A b x) :=
  A.isLeast_normwiseBackwardError b x (norm_nonneg A) (norm_nonneg b) hpos

omit [Fintype m] in
private lemma toEuclideanLin_smul_scaling {sA sb : ℝ} (hsA : sA ≠ 0)
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ((sA : 𝕜) • A).toEuclideanLin (((sb / sA : ℝ) : 𝕜) • x) =
      (sb : 𝕜) • A.toEuclideanLin x := by
  have h1 : ((sA : 𝕜) • A).toEuclideanLin = (sA : 𝕜) • A.toEuclideanLin := map_smul _ _ _
  rw [h1, LinearMap.smul_apply, map_smul, smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ hsA]

/-- Exact invariance of `relBackwardError` under positive scaling
`A' = sA • A`, `b' = sb • b`, `x' = (sb / sA) • x`. -/
theorem relBackwardError_smul_scaling {sA sb : ℝ} (hsA : 0 < sA) (hsb : 0 < sb)
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    relBackwardError ((sA : 𝕜) • A) ((sb : 𝕜) • b) (((sb / sA : ℝ) : 𝕜) • x) =
      relBackwardError A b x := by
  have hnorm_A : ‖(sA : 𝕜) • A‖ = sA * ‖A‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hsA]
  have hnorm_b : ‖(sb : 𝕜) • b‖ = sb * ‖b‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hsb]
  have hnorm_x : ‖((sb / sA : ℝ) : 𝕜) • x‖ = (sb / sA) * ‖x‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hsb hsA)]
  have hden : ‖(sA : 𝕜) • A‖ * ‖((sb / sA : ℝ) : 𝕜) • x‖ + ‖(sb : 𝕜) • b‖ =
      sb * (‖A‖ * ‖x‖ + ‖b‖) := by
    rw [hnorm_A, hnorm_x, hnorm_b]; field_simp [hsA.ne']
  have hnum : ‖(sb : 𝕜) • b - ((sA : 𝕜) • A).toEuclideanLin (((sb / sA : ℝ) : 𝕜) • x)‖ =
      sb * ‖b - A.toEuclideanLin x‖ := by
    rw [toEuclideanLin_smul_scaling hsA.ne', ← smul_sub, norm_smul, RCLike.norm_ofReal,
      abs_of_pos hsb]
  rw [relBackwardError_def, relBackwardError_def, Matrix.normwiseBackwardError_def,
    Matrix.normwiseBackwardError_def, hden, hnum]
  by_cases hpos : 0 < ‖A‖ * ‖x‖ + ‖b‖
  · have hpos' : 0 < sb * (‖A‖ * ‖x‖ + ‖b‖) := mul_pos hsb hpos
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos'),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos), mul_div_mul_left _ _ hsb.ne']
  · have hpos' : ¬ 0 < sb * (‖A‖ * ‖x‖ + ‖b‖) := fun h ↦ hpos (pos_of_mul_pos_right h hsb.le)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpos' h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hpos h)]

/-- Exact invariance of `matrixOnlyBackwardError` under positive scaling
`A' = sA • A`, `b' = sb • b`, `x' = (sb / sA) • x`. -/
theorem matrixOnlyBackwardError_smul_scaling {sA sb : ℝ} (hsA : 0 < sA) (hsb : 0 < sb)
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    matrixOnlyBackwardError ((sA : 𝕜) • A) ((sb : 𝕜) • b) (((sb / sA : ℝ) : 𝕜) • x) =
      matrixOnlyBackwardError A b x := by
  have hnorm_A : ‖(sA : 𝕜) • A‖ = sA * ‖A‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hsA]
  have hnorm_x : ‖((sb / sA : ℝ) : 𝕜) • x‖ = (sb / sA) * ‖x‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hsb hsA)]
  have hden : ‖(sA : 𝕜) • A‖ * ‖((sb / sA : ℝ) : 𝕜) • x‖ + 0 = sb * (‖A‖ * ‖x‖ + 0) := by
    rw [hnorm_A, hnorm_x]; field_simp [hsA.ne']
    ring
  have hnum : ‖(sb : 𝕜) • b - ((sA : 𝕜) • A).toEuclideanLin (((sb / sA : ℝ) : 𝕜) • x)‖ =
      sb * ‖b - A.toEuclideanLin x‖ := by
    rw [toEuclideanLin_smul_scaling hsA.ne', ← smul_sub, norm_smul, RCLike.norm_ofReal,
      abs_of_pos hsb]
  rw [matrixOnlyBackwardError_def, matrixOnlyBackwardError_def, Matrix.normwiseBackwardError_def,
    Matrix.normwiseBackwardError_def, hden, hnum]
  by_cases hpos : 0 < ‖A‖ * ‖x‖ + 0
  · have hpos' : 0 < sb * (‖A‖ * ‖x‖ + 0) := mul_pos hsb hpos
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos'),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos), mul_div_mul_left _ _ hsb.ne']
  · have hpos' : ¬ 0 < sb * (‖A‖ * ‖x‖ + 0) := fun h ↦ hpos (pos_of_mul_pos_right h hsb.le)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpos' h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hpos h)]

end RelativeBackwardErrors

/-! ### Inverse energy norm, Rayleigh bounds, and Kantorovich inequality -/

section InvEnergyAndKantorovich

private lemma toEuclideanLin_apply_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix n n ℝ) *ᵥ x.ofLp = x.ofLp
  rw [Matrix.one_mulVec]

private lemma real_inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (x y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

private lemma posSemidef_inner_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ n) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have hdot := hM.dotProduct_mulVec_nonneg x.ofLp
  refine hdot.trans_eq ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply', conj_trivial, dotProduct, star_trivial,
    toEuclideanLin_apply_ofLp]

/-- The `A⁻¹`-energy norm `‖x‖_{A⁻¹} = (xᵀ A⁻¹ x)^{1/2}` defined as `Matrix.energyNorm A⁻¹ x`. -/
noncomputable def invEnergyNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  A⁻¹.energyNorm x

theorem invEnergyNorm_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    invEnergyNorm A x = A⁻¹.energyNorm x := by rfl

theorem invEnergyNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : 0 ≤ invEnergyNorm A x :=
  A⁻¹.energyNorm_nonneg x

@[simp, grind =] theorem invEnergyNorm_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : invEnergyNorm A 0 = 0 :=
  A⁻¹.energyNorm_zero_right

@[simp, grind =] theorem invEnergyNorm_neg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : invEnergyNorm A (-x) = invEnergyNorm A x :=
  A⁻¹.energyNorm_neg x

theorem invEnergyNorm_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (c : ℝ) (x : EuclideanSpace ℝ n) :
    invEnergyNorm A (c • x) = |c| * invEnergyNorm A x := by
  simpa [invEnergyNorm_def, Real.norm_eq_abs] using A⁻¹.energyNorm_smul hA.inv c x

theorem invEnergyNorm_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x y : EuclideanSpace ℝ n) :
    invEnergyNorm A (x + y) ≤ invEnergyNorm A x + invEnergyNorm A y :=
  A⁻¹.energyNorm_add_le hA.inv x y

theorem invEnergyNorm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x y : EuclideanSpace ℝ n) :
    invEnergyNorm A (x - y) ≤ invEnergyNorm A x + invEnergyNorm A y := by
  rw [sub_eq_add_neg]
  exact (invEnergyNorm_add_le hA x (-y)).trans_eq (by rw [invEnergyNorm_neg])

theorem invEnergyNorm_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ n} :
    invEnergyNorm A x = 0 ↔ x = 0 :=
  A⁻¹.energyNorm_eq_zero_iff hA.inv

theorem energyNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ n) :
    A.energyNorm x ^ 2 = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.energyNorm_def]
  have hnn : 0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := posSemidef_inner_nonneg hA.posSemidef x
  simpa only [RCLike.re_to_real] using Real.sq_sqrt hnn

theorem invEnergyNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ n) :
    invEnergyNorm A x ^ 2 = ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ := by
  rw [invEnergyNorm_def, Matrix.energyNorm_def]
  have hnn : 0 ≤ ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ := posSemidef_inner_nonneg hA.inv.posSemidef x
  simpa only [RCLike.re_to_real] using Real.sq_sqrt hnn

/-- For SPD `A`, `‖A y‖_{A⁻¹} = ‖y‖_A`. -/
theorem invEnergyNorm_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (y : EuclideanSpace ℝ n) :
    invEnergyNorm A (A.toEuclideanLin y) = A.energyNorm y := by
  rw [invEnergyNorm_def, Matrix.energyNorm_def, Matrix.energyNorm_def]
  congr 1
  simp only [RCLike.re_to_real]
  rw [← mul_toEuclideanLin_apply,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    one_toEuclideanLin_apply, real_inner_comm]

/-- For SPD `A` on a nonempty index type, `Matrix.l2CondNumber A = λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    Matrix.l2CondNumber A = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def, hA.l2_opNorm_mul_l2_opNorm_inv]

/-- Equivalence `‖r‖₂ ≤ λ_max(A)^{1/2} ‖r‖_{A⁻¹}` for SPD `A`. -/
theorem norm_le_sqrt_maxEigenvalue_mul_invEnergyNorm {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    ‖r‖ ≤ Real.sqrt hA.isHermitian.maxEigenvalue * invEnergyNorm A r := by
  have hmax : 0 < hA.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (invEnergyNorm_nonneg A r))).mp ?_
  rw [mul_pow, Real.sq_sqrt hmax.le, invEnergyNorm_sq hA]
  have hnormA : ‖A‖ = hA.isHermitian.maxEigenvalue := hA.posSemidef.l2_opNorm_eq_maxEigenvalue
  have hinv := (hA.inv_quadratic_bounds r).1
  simp only [RCLike.re_to_real, hnormA] at hinv
  exact (inv_mul_le_iff₀ hmax).mp hinv

/-- Equivalence `‖r‖_{A⁻¹} ≤ λ_min(A)^{-1/2} ‖r‖₂` for SPD `A`. -/
theorem invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    invEnergyNorm A r ≤ (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * ‖r‖ := by
  have hmin : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  refine (sq_le_sq₀ (invEnergyNorm_nonneg A r)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hmin.le, invEnergyNorm_sq hA]
  have hinv := (hA.inv_quadratic_bounds r).2
  simpa only [RCLike.re_to_real] using hinv

/-- Equivalence `‖r‖₂ ≤ λ_min(A)^{-1/2} ‖r‖_A` for SPD `A`. -/
theorem norm_le_inv_sqrt_minEigenvalue_mul_energyNorm {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    ‖r‖ ≤ (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * A.energyNorm r := by
  have hmin : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (A.energyNorm_nonneg r))).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hmin.le, energyNorm_sq hA]
  have hlo := hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner r
  simp only [RCLike.re_to_real] at hlo
  rw [← le_div_iff₀' hmin] at hlo
  rwa [div_eq_inv_mul] at hlo

private lemma inner_eigenvectorBasis_sum {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (mu : n → ℝ)
    (hspec : ∀ i : n, M.toEuclideanLin (b i) = mu i • b i) (r : EuclideanSpace ℝ n) :
    ⟪r, M.toEuclideanLin r⟫_ℝ = ∑ i : n, mu i * (b.repr r i) ^ 2 := by
  calc ⟪r, M.toEuclideanLin r⟫_ℝ
      = ⟪b.repr r, b.repr (M.toEuclideanLin r)⟫_ℝ := (b.repr.inner_map_map r _).symm
    _ = ∑ i : n, (b.repr (M.toEuclideanLin r) i) * (b.repr r i) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply', conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ i : n, mu i * (b.repr r i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp : b.repr (M.toEuclideanLin r) i = mu i * b.repr r i := by
          rw [b.repr_apply_apply, real_inner_toEuclideanLin_symm hM, hspec i, inner_smul_left,
            conj_trivial, ← b.repr_apply_apply]
        rw [hcomp]; ring

private lemma spectral_quad_sums {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    let b := hA.isHermitian.eigenvectorBasis
    ‖r‖ ^ 2 = ∑ i : n, (b.repr r i) ^ 2 ∧
    A.energyNorm r ^ 2 = ∑ i : n, hA.isHermitian.eigenvalues i * (b.repr r i) ^ 2 ∧
    invEnergyNorm A r ^ 2 = ∑ i : n, (hA.isHermitian.eigenvalues i)⁻¹ * (b.repr r i) ^ 2 := by
  dsimp only
  let b := hA.isHermitian.eigenvectorBasis
  have hspec : ∀ i : n, A.toEuclideanLin (b i) = hA.isHermitian.eigenvalues i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    exact hA.isHermitian.mulVec_eigenvectorBasis i
  have hinv_b : ∀ i : n, A⁻¹.toEuclideanLin (b i) = (hA.isHermitian.eigenvalues i)⁻¹ • b i := by
    intro i
    have hi_pos : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
    have h := congrArg A⁻¹.toEuclideanLin (hspec i)
    rw [← mul_toEuclideanLin_apply,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_toEuclideanLin_apply, map_smul] at h
    calc A⁻¹.toEuclideanLin (b i)
        = (hA.isHermitian.eigenvalues i)⁻¹ •
            (hA.isHermitian.eigenvalues i • A⁻¹.toEuclideanLin (b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hi_pos, one_smul]
      _ = (hA.isHermitian.eigenvalues i)⁻¹ • b i := by rw [← h]
  have hnorm_sum : ‖r‖ ^ 2 = ∑ i : n, (b.repr r i) ^ 2 := by
    rw [← b.repr.norm_map r, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hA_sum : A.energyNorm r ^ 2 =
      ∑ i : n, hA.isHermitian.eigenvalues i * (b.repr r i) ^ 2 := by
    rw [energyNorm_sq hA]
    exact inner_eigenvectorBasis_sum hA.isHermitian b hA.isHermitian.eigenvalues hspec r
  have hinv_sum : invEnergyNorm A r ^ 2 =
      ∑ i : n, (hA.isHermitian.eigenvalues i)⁻¹ * (b.repr r i) ^ 2 := by
    rw [invEnergyNorm_sq hA]
    exact inner_eigenvectorBasis_sum hA.inv.isHermitian b _ hinv_b r
  exact ⟨hnorm_sum, hA_sum, hinv_sum⟩

/-- Cauchy–Schwarz between `A`-energy norm and `A⁻¹`-energy norm:
`‖r‖₂ ^ 2 ≤ ‖r‖_A * ‖r‖_{A⁻¹}`. -/
theorem sq_norm_le_energyNorm_mul_invEnergyNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    ‖r‖ ^ 2 ≤ A.energyNorm r * invEnergyNorm A r := by
  let b := hA.isHermitian.eigenvectorBasis
  obtain ⟨hnorm_sum, hA_sum, hinv_sum⟩ := spectral_quad_sums hA r
  let f : n → ℝ := fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i) * b.repr r i
  let g : n → ℝ := fun i ↦ (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ * b.repr r i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hfg : ∑ i : n, f i * g i = ‖r‖ ^ 2 := by
    rw [hnorm_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsqrt_ne : Real.sqrt (hA.isHermitian.eigenvalues i) ≠ 0 :=
      (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
    calc f i * g i = (Real.sqrt (hA.isHermitian.eigenvalues i) *
          (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) * (b.repr r i) ^ 2 := by
          simp only [f, g]; ring
      _ = (b.repr r i) ^ 2 := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hf2 : ∑ i : n, f i ^ 2 = A.energyNorm r ^ 2 := by
    rw [hA_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, mul_pow, Real.sq_sqrt (hA.eigenvalues_pos i).le]
    rfl
  have hg2 : ∑ i : n, g i ^ 2 = invEnergyNorm A r ^ 2 := by
    rw [hinv_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g, mul_pow, inv_pow, Real.sq_sqrt (hA.eigenvalues_pos i).le]
    rfl
  rw [hfg, hf2, hg2, ← mul_pow] at hcs
  exact (sq_le_sq₀ (sq_nonneg ‖r‖)
    (mul_nonneg (A.energyNorm_nonneg r) (invEnergyNorm_nonneg A r))).mp hcs

/-- **Kantorovich inequality** in extremal eigenvalues for SPD `A`:
`‖r‖_A ^ 2 * ‖r‖_{A⁻¹} ^ 2 ≤ ((λ_min(A) + λ_max(A)) ^ 2 / (4 * λ_min(A) * λ_max(A))) * ‖r‖₂ ^ 4`. -/
theorem kantorovich_ineq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    A.energyNorm r ^ 2 * invEnergyNorm A r ^ 2 ≤
      ((hA.isHermitian.minEigenvalue + hA.isHermitian.maxEigenvalue) ^ 2 /
        (4 * hA.isHermitian.minEigenvalue * hA.isHermitian.maxEigenvalue)) * ‖r‖ ^ 4 := by
  let b := hA.isHermitian.eigenvectorBasis
  obtain ⟨hnorm_sum, hA_sum, hinv_sum⟩ := spectral_quad_sums hA r
  set lamMin := hA.isHermitian.minEigenvalue
  set lamMax := hA.isHermitian.maxEigenvalue
  have hLamMinPos : 0 < lamMin := hA.minEigenvalue_pos
  have hLamMaxPos : 0 < lamMax :=
    lt_of_lt_of_le hLamMinPos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hterm : ∀ i : n,
      hA.isHermitian.eigenvalues i * (b.repr r i) ^ 2 +
        (lamMin * lamMax) * ((hA.isHermitian.eigenvalues i)⁻¹ * (b.repr r i) ^ 2) ≤
      (lamMin + lamMax) * (b.repr r i) ^ 2 := by
    intro i
    set mu := hA.isHermitian.eigenvalues i
    have hmu_pos : 0 < mu := hA.eigenvalues_pos i
    have hlo : lamMin ≤ mu := hA.isHermitian.minEigenvalue_le_eigenvalues i
    have hhi : mu ≤ lamMax := hA.isHermitian.eigenvalues_le_maxEigenvalue i
    have hpoly : 0 ≤ (mu - lamMin) * (lamMax - mu) :=
      mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    have hinv_le : mu + lamMin * lamMax * mu⁻¹ ≤ lamMin + lamMax := by
      have hid : (lamMin + lamMax) - (mu + lamMin * lamMax * mu⁻¹) =
          (mu - lamMin) * (lamMax - mu) * mu⁻¹ := by
        field_simp [hmu_pos.ne']
        ring
      have hrhs : 0 ≤ (mu - lamMin) * (lamMax - mu) * mu⁻¹ :=
        mul_nonneg hpoly (inv_nonneg.mpr hmu_pos.le)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg (b.repr r i))
    linarith
  have hsum : A.energyNorm r ^ 2 + (lamMin * lamMax) * invEnergyNorm A r ^ 2 ≤
      (lamMin + lamMax) * ‖r‖ ^ 2 := by
    rw [hA_sum, hinv_sum, hnorm_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hterm i
    linarith
  have hamgm : 4 * (A.energyNorm r ^ 2 * ((lamMin * lamMax) * invEnergyNorm A r ^ 2)) ≤
      (A.energyNorm r ^ 2 + (lamMin * lamMax) * invEnergyNorm A r ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (A.energyNorm r ^ 2 - (lamMin * lamMax) * invEnergyNorm A r ^ 2)]
  have hsum_nn : 0 ≤ A.energyNorm r ^ 2 + (lamMin * lamMax) * invEnergyNorm A r ^ 2 := by
    positivity
  have hsq : (A.energyNorm r ^ 2 + (lamMin * lamMax) * invEnergyNorm A r ^ 2) ^ 2 ≤
      ((lamMin + lamMax) * ‖r‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ hsum_nn hsum 2
  have hclear : 4 * lamMin * lamMax * (A.energyNorm r ^ 2 * invEnergyNorm A r ^ 2) ≤
      (lamMin + lamMax) ^ 2 * ‖r‖ ^ 4 := by
    calc 4 * lamMin * lamMax * (A.energyNorm r ^ 2 * invEnergyNorm A r ^ 2)
        = 4 * (A.energyNorm r ^ 2 * ((lamMin * lamMax) * invEnergyNorm A r ^ 2)) := by ring
      _ ≤ ((lamMin + lamMax) * ‖r‖ ^ 2) ^ 2 := hamgm.trans hsq
      _ = (lamMin + lamMax) ^ 2 * ‖r‖ ^ 4 := by ring
  have hden_pos : 0 < 4 * lamMin * lamMax := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
  nlinarith

/-- **Kantorovich inequality** in condition number `κ = Matrix.l2CondNumber A`:
`‖r‖_A ^ 2 * ‖r‖_{A⁻¹} ^ 2 ≤ ((κ + 1) ^ 2 / (4 * κ)) * ‖r‖₂ ^ 4`. -/
theorem kantorovich_ineq_l2CondNumber {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (r : EuclideanSpace ℝ n) :
    A.energyNorm r ^ 2 * invEnergyNorm A r ^ 2 ≤
      ((Matrix.l2CondNumber A + 1) ^ 2 / (4 * Matrix.l2CondNumber A)) * ‖r‖ ^ 4 := by
  have hk := kantorovich_ineq hA r
  have hLamMinPos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hLamMaxPos : 0 < hA.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hLamMinPos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hKappa : Matrix.l2CondNumber A =
      hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue :=
    l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA
  have heq : (Matrix.l2CondNumber A + 1) ^ 2 / (4 * Matrix.l2CondNumber A) =
      (hA.isHermitian.minEigenvalue + hA.isHermitian.maxEigenvalue) ^ 2 /
        (4 * hA.isHermitian.minEigenvalue * hA.isHermitian.maxEigenvalue) := by
    rw [hKappa]
    field_simp [hLamMinPos.ne', hLamMaxPos.ne']
    ring
  rwa [heq]

/-- **Exact steepest-descent contraction** in the `A⁻¹`-energy norm for SPD `A`:
with `aTilde = ⟪r, r⟫_ℝ / ⟪A r, r⟫_ℝ`,
`‖r - aTilde • A r‖_{A⁻¹} ≤ ((κ_2(A) - 1) / (κ_2(A) + 1)) * ‖r‖_{A⁻¹}`. -/
theorem invEnergyNorm_sd_exact_contraction {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {r : EuclideanSpace ℝ n} (hr : r ≠ 0) :
    let aTilde : ℝ := ⟪r, r⟫_ℝ / ⟪A.toEuclideanLin r, r⟫_ℝ
    invEnergyNorm A (r - aTilde • A.toEuclideanLin r) ≤
      ((Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1)) * invEnergyNorm A r := by
  dsimp only
  set aTilde : ℝ := ⟪r, r⟫_ℝ / ⟪A.toEuclideanLin r, r⟫_ℝ
  have hKappaGe : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hKappaPos : 0 < Matrix.l2CondNumber A := by linarith
  have hAr_eq : ⟪A.toEuclideanLin r, r⟫_ℝ = A.energyNorm r ^ 2 := by
    rw [energyNorm_sq hA, real_inner_comm]
  have hE_pos : 0 < A.energyNorm r := by
    have hne : A.energyNorm r ≠ 0 := by rwa [ne_eq, A.energyNorm_eq_zero_iff hA]
    exact lt_of_le_of_ne (A.energyNorm_nonneg r) (Ne.symm hne)
  have hF_pos : 0 < invEnergyNorm A r := by
    have hne : invEnergyNorm A r ≠ 0 := by rwa [ne_eq, invEnergyNorm_eq_zero_iff hA]
    exact lt_of_le_of_ne (invEnergyNorm_nonneg A r) (Ne.symm hne)
  have hAAinv : A⁻¹.toEuclideanLin (A.toEuclideanLin r) = r := by
    rw [← mul_toEuclideanLin_apply,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_toEuclideanLin_apply]
  have hinv_A_symm : ⟪A.toEuclideanLin r, A⁻¹.toEuclideanLin r⟫_ℝ = ⟪r, r⟫_ℝ := by
    rw [real_inner_toEuclideanLin_symm hA.inv.isHermitian, hAAinv]
  have hsq_exp : invEnergyNorm A (r - aTilde • A.toEuclideanLin r) ^ 2 =
      invEnergyNorm A r ^ 2 - ‖r‖ ^ 4 / A.energyNorm r ^ 2 := by
    rw [invEnergyNorm_sq hA, map_sub, map_smul, hAAinv, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hinv_A_symm, real_inner_self_eq_norm_sq, hAr_eq, ← invEnergyNorm_sq hA]
    have ha_eq : aTilde = ‖r‖ ^ 2 / A.energyNorm r ^ 2 := by
      change ⟪r, r⟫_ℝ / ⟪A.toEuclideanLin r, r⟫_ℝ = ‖r‖ ^ 2 / A.energyNorm r ^ 2
      rw [real_inner_self_eq_norm_sq, hAr_eq]
    rw [ha_eq]
    field_simp [hE_pos.ne']
    ring
  have hkant := kantorovich_ineq_l2CondNumber hA r
  have hrat : (4 * Matrix.l2CondNumber A) / (Matrix.l2CondNumber A + 1) ^ 2 *
      invEnergyNorm A r ^ 2 ≤ ‖r‖ ^ 4 / A.energyNorm r ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * Matrix.l2CondNumber A * invEnergyNorm A r ^ 2 * A.energyNorm r ^ 2
        = 4 * Matrix.l2CondNumber A * (A.energyNorm r ^ 2 * invEnergyNorm A r ^ 2) := by ring
      _ ≤ 4 * Matrix.l2CondNumber A *
            (((Matrix.l2CondNumber A + 1) ^ 2 / (4 * Matrix.l2CondNumber A)) * ‖r‖ ^ 4) := by
          gcongr
      _ = ‖r‖ ^ 4 * (Matrix.l2CondNumber A + 1) ^ 2 := by
          field_simp [hKappaPos.ne']
  have hbound_sq : invEnergyNorm A (r - aTilde • A.toEuclideanLin r) ^ 2 ≤
      (((Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1)) * invEnergyNorm A r) ^ 2 := by
    rw [hsq_exp]
    have hid : ((Matrix.l2CondNumber A - 1) / (Matrix.l2CondNumber A + 1)) ^ 2 =
        1 - (4 * Matrix.l2CondNumber A) / (Matrix.l2CondNumber A + 1) ^ 2 := by
      field_simp [show Matrix.l2CondNumber A + 1 ≠ 0 by linarith]
      ring
    rw [mul_pow, hid]
    linarith
  exact (sq_le_sq₀ (invEnergyNorm_nonneg _ _) (by
    refine mul_nonneg (div_nonneg (sub_nonneg.mpr hKappaGe) (by linarith)) hF_pos.le)).mp hbound_sq

end InvEnergyAndKantorovich

end Papers.arxiv_2609_08066
