module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Definitions for Optimizer-Induced Mode Connectivity (`arXiv:2605.09991v1`)

Foundational norms, two-layer ReLU model evaluation, hyperplane arrangement patterns,
optimizer-regularized solution sets, connectivity predicates, inactive-neuron removal,
non-mergeable and equalized solution sets, and the convexified `(t, s)` solution polytope
for Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi Jiang, and Mert Pilanci,
*Optimizer-Induced Mode Connectivity: From AdamW to Muon* (`arXiv:2605.09991v1`), formalized
under standard Lean axioms.

## Main declarations

- **Matrix and vector norms**: `matMaxNorm`, `matEntryL1Norm`, `matFrobNorm`, `matOpNorm`,
  `matNuclearNorm`, `vecInfNorm`, `vecTwoNorm`, `vecOneNorm`, plus norm-comparison, continuity,
  and closed-ball compactness lemmas.
- **Two-layer ReLU model and patterns**: `relu`, `weightCol`, `twoLayerReLU`, `twoLayerSqLoss`,
  `TwoLayerRealizable`, `actPattern`, `patternsFinset`, `patternCount`, `patternVec`,
  `patternDiag`.
- **Regularized solution sets and connectivity**: `regSolSet`, `maxRegNorm`, `frobRegNorm`,
  `opRegNorm`, `twoLayerRegSolSet`, `zeroLossSet`, `IsIntraConnected`, `IsInterConnected`.
- **Structural reductions**: `HasInactiveRemoved`, `nonMergeableSolSet`, `equalizedSolSet`,
  `equalizedTypedSolSet`, `convexifiedSet`.

## Source correspondence

- `arXiv:2605.09991v1`, Section 2 (Notation), Definition 3.1 (regularized solution sets),
  realizability assumption, and Sections 3.1–3.2 (intra-mode connectivity setup).
-/

@[expose] public section

namespace Papers.arxiv_2605_09991

open Set
open scoped Matrix

/-! ### 1. Matrix and Vector Norms -/

section VectorNorms

/-- Vector $\ell_\infty$ norm on `m → ℝ`, backed by Mathlib's `Pi` supremum norm. -/
noncomputable def vecInfNorm {m : Type*} [Fintype m] (v : m → ℝ) : ℝ := ‖v‖

/-- Definitional expansion of `vecInfNorm`. -/
theorem vecInfNorm_def {m : Type*} [Fintype m] (v : m → ℝ) : vecInfNorm v = ‖v‖ := rfl

@[simp, grind =]
theorem vecInfNorm_zero {m : Type*} [Fintype m] : vecInfNorm (0 : m → ℝ) = 0 := norm_zero

@[simp, grind =]
theorem vecInfNorm_neg {m : Type*} [Fintype m] (v : m → ℝ) : vecInfNorm (-v) = vecInfNorm v :=
  norm_neg v

@[simp, grind =]
theorem vecInfNorm_smul {m : Type*} [Fintype m] (c : ℝ) (v : m → ℝ) :
    vecInfNorm (c • v) = |c| * vecInfNorm v := norm_smul c v

theorem vecInfNorm_nonneg {m : Type*} [Fintype m] (v : m → ℝ) : 0 ≤ vecInfNorm v :=
  norm_nonneg v

theorem vecInfNorm_add_le {m : Type*} [Fintype m] (u v : m → ℝ) :
    vecInfNorm (u + v) ≤ vecInfNorm u + vecInfNorm v := norm_add_le u v

theorem vecInfNorm_le_iff {m : Type*} [Fintype m] {v : m → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    vecInfNorm v ≤ r ↔ ∀ i, |v i| ≤ r := by
  rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

theorem abs_apply_le_vecInfNorm {m : Type*} [Fintype m] (v : m → ℝ) (i : m) :
    |v i| ≤ vecInfNorm v := by
  simpa only [vecInfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm v i

theorem continuous_vecInfNorm {m : Type*} [Fintype m] : Continuous (vecInfNorm (m := m)) :=
  continuous_norm

/-- Vector $\ell_2$ norm on `m → ℝ`, backed by `EuclideanSpace ℝ m` (`WithLp 2`). -/
noncomputable def vecTwoNorm {m : Type*} [Fintype m] (v : m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

/-- Definitional expansion of `vecTwoNorm`. -/
theorem vecTwoNorm_def {m : Type*} [Fintype m] (v : m → ℝ) :
    vecTwoNorm v = ‖WithLp.toLp 2 v‖ := rfl

@[simp, grind =]
theorem vecTwoNorm_zero {m : Type*} [Fintype m] : vecTwoNorm (0 : m → ℝ) = 0 := by
  simp [vecTwoNorm_def]

@[simp, grind =]
theorem vecTwoNorm_neg {m : Type*} [Fintype m] (v : m → ℝ) : vecTwoNorm (-v) = vecTwoNorm v := by
  simp [vecTwoNorm_def]

@[simp, grind =]
theorem vecTwoNorm_smul {m : Type*} [Fintype m] (c : ℝ) (v : m → ℝ) :
    vecTwoNorm (c • v) = |c| * vecTwoNorm v := by
  simp [vecTwoNorm_def, norm_smul]

theorem vecTwoNorm_nonneg {m : Type*} [Fintype m] (v : m → ℝ) : 0 ≤ vecTwoNorm v :=
  norm_nonneg _

theorem vecTwoNorm_eq_zero_iff {m : Type*} [Fintype m] {v : m → ℝ} :
    vecTwoNorm v = 0 ↔ v = 0 := by
  rw [vecTwoNorm_def, norm_eq_zero]
  constructor
  · intro h; ext i; exact congrFun (congrArg WithLp.ofLp h) i
  · intro h; subst h; rfl

theorem vecTwoNorm_add_le {m : Type*} [Fintype m] (u v : m → ℝ) :
    vecTwoNorm (u + v) ≤ vecTwoNorm u + vecTwoNorm v :=
  norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem vecTwoNorm_sq_eq_sum {m : Type*} [Fintype m] (v : m → ℝ) :
    vecTwoNorm v ^ 2 = ∑ i : m, v i ^ 2 := by
  rw [vecTwoNorm_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

theorem vecTwoNorm_eq_sqrt_sum {m : Type*} [Fintype m] (v : m → ℝ) :
    vecTwoNorm v = Real.sqrt (∑ i : m, v i ^ 2) := by
  rw [← vecTwoNorm_sq_eq_sum, Real.sqrt_sq (vecTwoNorm_nonneg v)]

theorem abs_apply_le_vecTwoNorm {m : Type*} [Fintype m] (v : m → ℝ) (i : m) :
    |v i| ≤ vecTwoNorm v := by
  simpa only [vecTwoNorm_def, PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 v) i

theorem vecInfNorm_le_vecTwoNorm {m : Type*} [Fintype m] (v : m → ℝ) :
    vecInfNorm v ≤ vecTwoNorm v :=
  (vecInfNorm_le_iff (vecTwoNorm_nonneg v)).2 fun i ↦ abs_apply_le_vecTwoNorm v i

theorem continuous_vecTwoNorm {m : Type*} [Fintype m] : Continuous (vecTwoNorm (m := m)) := by
  have h : Continuous (fun v : m → ℝ ↦ WithLp.toLp 2 v) :=
    (EuclideanSpace.equiv m ℝ).symm.continuous
  exact continuous_norm.comp h

/-- Vector $\ell_1$ norm `∑ i, |v i|` on `m → ℝ`. -/
def vecOneNorm {m : Type*} [Fintype m] (v : m → ℝ) : ℝ := ∑ i : m, |v i|

/-- Definitional expansion of `vecOneNorm`. -/
theorem vecOneNorm_def {m : Type*} [Fintype m] (v : m → ℝ) : vecOneNorm v = ∑ i : m, |v i| := rfl

@[simp, grind =]
theorem vecOneNorm_zero {m : Type*} [Fintype m] : vecOneNorm (0 : m → ℝ) = 0 := by
  simp [vecOneNorm_def]

@[simp, grind =]
theorem vecOneNorm_neg {m : Type*} [Fintype m] (v : m → ℝ) : vecOneNorm (-v) = vecOneNorm v := by
  simp [vecOneNorm_def, abs_neg]

@[simp, grind =]
theorem vecOneNorm_smul {m : Type*} [Fintype m] (c : ℝ) (v : m → ℝ) :
    vecOneNorm (c • v) = |c| * vecOneNorm v := by
  simp [vecOneNorm_def, abs_mul, Finset.mul_sum]

theorem vecOneNorm_nonneg {m : Type*} [Fintype m] (v : m → ℝ) : 0 ≤ vecOneNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end VectorNorms

section MatrixMaxNorm

open scoped Matrix.Norms.Elementwise

/-- Entrywise max norm `‖W‖_max = max_{i, j} |W i j|` on `Matrix m n ℝ`, backed by Mathlib's
`Matrix.Norms.Elementwise`. -/
noncomputable def matMaxNorm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) : ℝ :=
  ‖W‖

/-- Definitional expansion of `matMaxNorm`. -/
theorem matMaxNorm_def {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matMaxNorm W = ‖W‖ := rfl

@[simp, grind =]
theorem matMaxNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matMaxNorm (0 : Matrix m n ℝ) = 0 := norm_zero

@[simp, grind =]
theorem matMaxNorm_neg {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matMaxNorm (-W) = matMaxNorm W := norm_neg W

@[simp, grind =]
theorem matMaxNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (W : Matrix m n ℝ) :
    matMaxNorm (c • W) = |c| * matMaxNorm W := norm_smul c W

theorem matMaxNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    0 ≤ matMaxNorm W := norm_nonneg W

theorem matMaxNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matMaxNorm (A + B) ≤ matMaxNorm A + matMaxNorm B := norm_add_le A B

theorem matMaxNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℝ} {r : ℝ}
    (hr : 0 ≤ r) : matMaxNorm W ≤ r ↔ ∀ i j, |W i j| ≤ r := by
  rw [matMaxNorm_def, Matrix.norm_le_iff hr]
  simp only [Real.norm_eq_abs]

theorem abs_apply_le_matMaxNorm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ)
    (i : m) (j : n) : |W i j| ≤ matMaxNorm W := by
  simpa only [matMaxNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_norm W

theorem matMaxNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℝ} :
    matMaxNorm W = 0 ↔ W = 0 := norm_eq_zero

theorem continuous_matMaxNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matMaxNorm (m := m) (n := n)) := continuous_norm

end MatrixMaxNorm

section MatrixFrobNorm

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm `‖W‖_F` on `Matrix m n ℝ`, backed by Mathlib's `Matrix.Norms.Frobenius`. -/
noncomputable def matFrobNorm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) : ℝ :=
  ‖W‖

/-- Definitional expansion of `matFrobNorm`. -/
theorem matFrobNorm_def {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matFrobNorm W = ‖W‖ := rfl

@[simp, grind =]
theorem matFrobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matFrobNorm (0 : Matrix m n ℝ) = 0 := norm_zero

@[simp, grind =]
theorem matFrobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matFrobNorm (-W) = matFrobNorm W := norm_neg W

@[simp, grind =]
theorem matFrobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (W : Matrix m n ℝ) :
    matFrobNorm (c • W) = |c| * matFrobNorm W := norm_smul c W

theorem matFrobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    0 ≤ matFrobNorm W := norm_nonneg W

theorem matFrobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matFrobNorm (A + B) ≤ matFrobNorm A + matFrobNorm B := norm_add_le A B

theorem matFrobNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] {W : Matrix m n ℝ} :
    matFrobNorm W = 0 ↔ W = 0 := norm_eq_zero

theorem abs_apply_le_matFrobNorm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ)
    (i : m) (j : n) : |W i j| ≤ matFrobNorm W := by
  simpa only [matFrobNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm W i j

theorem matFrobNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matFrobNorm W ^ 2 = ∑ i : m, ∑ j : n, W i j ^ 2 := by
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖W i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [matFrobNorm_def, Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

theorem continuous_matFrobNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matFrobNorm (m := m) (n := n)) := continuous_norm

end MatrixFrobNorm

section MatrixOpNorm

open scoped Matrix.Norms.L2Operator

/-- Spectral (Euclidean $\ell_2$ operator) norm `‖W‖_op` on `Matrix m n ℝ`, backed by Mathlib's
`Matrix.Norms.L2Operator`. -/
noncomputable def matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : ℝ :=
  ‖W‖

/-- Definitional expansion of `matOpNorm`. -/
theorem matOpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (W : Matrix m n ℝ) :
    matOpNorm W = ‖W‖ := rfl

@[simp, grind =]
theorem matOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    matOpNorm (0 : Matrix m n ℝ) = 0 := norm_zero

@[simp, grind =]
theorem matOpNorm_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : matOpNorm (-W) = matOpNorm W := norm_neg W

@[simp, grind =]
theorem matOpNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (W : Matrix m n ℝ) : matOpNorm (c • W) = |c| * matOpNorm W := norm_smul c W

theorem matOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : 0 ≤ matOpNorm W := norm_nonneg W

theorem matOpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := norm_add_le A B

theorem matOpNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W : Matrix m n ℝ} : matOpNorm W = 0 ↔ W = 0 := norm_eq_zero

theorem abs_apply_le_matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (i : m) (j : n) : |W i j| ≤ matOpNorm W := by
  simpa only [matOpNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm W i j

theorem matOpNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) : matOpNorm Wᵀ = matOpNorm W := by
  simpa only [matOpNorm_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose W

theorem matOpNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := Matrix.l2_opNorm_mul A B

theorem matOpNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    matOpNorm (Matrix.diagonal v) = vecInfNorm v := by
  simpa only [matOpNorm_def, vecInfNorm_def] using Matrix.l2_opNorm_diagonal v

theorem matOpNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (x : n → ℝ) :
    vecTwoNorm (W *ᵥ x) ≤ matOpNorm W * vecTwoNorm x := by
  simpa only [vecTwoNorm_def, matOpNorm_def, PiLp.coe_symm_continuousLinearEquiv] using
    W.l2_opNorm_mulVec (WithLp.toLp 2 x)

theorem matOpNorm_le_of_mulVec_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℝ, vecTwoNorm (W *ᵥ x) ≤ C * vecTwoNorm x) : matOpNorm W ≤ C := by
  rw [matOpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hx := h x.ofLp
  rw [vecTwoNorm_def, vecTwoNorm_def, WithLp.toLp_ofLp] at hx
  change ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ≤ C * ‖x‖
  exact hx

theorem continuous_matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Continuous (matOpNorm (m := m) (n := n)) := continuous_norm

end MatrixOpNorm

section MatrixNormRelations

/-- Entrywise $\ell_1$ norm `‖W‖_1 = ∑ i, ∑ j, |W i j|` on `Matrix m n ℝ`. -/
def matEntryL1Norm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, |W i j|

/-- Definitional expansion of `matEntryL1Norm`. -/
theorem matEntryL1Norm_def {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matEntryL1Norm W = ∑ i : m, ∑ j : n, |W i j| := rfl

/-- Matrix nuclear norm `‖W‖_*`, backed directly by `Matrix.nuclearNorm`. -/
noncomputable abbrev matNuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : ℝ := Matrix.nuclearNorm W

theorem matMaxNorm_le_matFrobNorm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) :
    matMaxNorm W ≤ matFrobNorm W :=
  (matMaxNorm_le_iff (matFrobNorm_nonneg W)).2 fun i j ↦ abs_apply_le_matFrobNorm W i j

theorem matMaxNorm_le_matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : matMaxNorm W ≤ matOpNorm W :=
  (matMaxNorm_le_iff (matOpNorm_nonneg W)).2 fun i j ↦ abs_apply_le_matOpNorm W i j

theorem matFrobNorm_le_sqrt_card_mul_matOpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) :
    matFrobNorm W ≤ Real.sqrt (Fintype.card n : ℝ) * matOpNorm W :=
  Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm W

theorem matOpNorm_le_matFrobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) : matOpNorm W ≤ matFrobNorm W := by
  refine matOpNorm_le_of_mulVec_bound (matFrobNorm_nonneg W) fun x ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (matFrobNorm_nonneg W) (vecTwoNorm_nonneg x)) ?_
  rw [vecTwoNorm_sq_eq_sum, mul_pow, matFrobNorm_sq_eq_sum, vecTwoNorm_sq_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ W i j) x

theorem matFrobNorm_sq_eq_sum_col {d m : Type*} [Fintype d] [Fintype m] (W : Matrix d m ℝ) :
    matFrobNorm W ^ 2 = ∑ j : m, vecTwoNorm (fun i : d ↦ W i j) ^ 2 := by
  rw [matFrobNorm_sq_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (vecTwoNorm_sq_eq_sum (fun i ↦ W i j)).symm

end MatrixNormRelations

/-! ### 2. Two-Layer ReLU Network and Hyperplane Arrangement Patterns -/

section TwoLayerReLU

/-- Scalar ReLU activation `(x)_+ = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Definitional expansion of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max x 0 := rfl

@[simp]
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

@[simp]
theorem relu_zero : relu 0 = 0 := max_self 0

theorem relu_pos_smul {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  simp only [relu_def]
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hc hx)]
  · rw [max_eq_right hx.le, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx.le), mul_zero]

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

/-- Column `j` of a weight matrix `W : Matrix ιD ιM ℝ`. -/
def weightCol {ιD ιM : Type*} (W : Matrix ιD ιM ℝ) (j : ιM) : ιD → ℝ := fun i ↦ W i j

/-- Definitional expansion of `weightCol`. -/
theorem weightCol_def {ιD ιM : Type*} (W : Matrix ιD ιM ℝ) (j : ιM) :
    weightCol W j = fun i ↦ W i j := rfl

@[simp, grind =]
theorem weightCol_apply {ιD ιM : Type*} (W : Matrix ιD ιM ℝ) (j : ιM) (i : ιD) :
    weightCol W j i = W i j := rfl

/-- Two-layer ReLU network output `f(X) = (XW)_+ α`. -/
def twoLayerReLU {ιN ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (X : Matrix ιN ιD ℝ) (W : Matrix ιD ιM ℝ) (α : ιM → ℝ) : ιN → ℝ :=
  fun i ↦ ∑ j : ιM, relu ((X * W) i j) * α j

/-- Definitional expansion of `twoLayerReLU`. -/
theorem twoLayerReLU_def {ιN ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (X : Matrix ιN ιD ℝ) (W : Matrix ιD ιM ℝ) (α : ιM → ℝ) :
    twoLayerReLU X W α = fun i ↦ ∑ j : ιM, relu ((X * W) i j) * α j := rfl

@[simp, grind =]
theorem twoLayerReLU_apply {ιN ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (X : Matrix ιN ιD ℝ) (W : Matrix ιD ιM ℝ) (α : ιM → ℝ) (i : ιN) :
    twoLayerReLU X W α i = ∑ j : ιM, relu ((X * W) i j) * α j := rfl

theorem twoLayerReLU_eq_sum_col {ιN ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (X : Matrix ιN ιD ℝ) (W : Matrix ιD ιM ℝ) (α : ιM → ℝ) (i : ιN) :
    twoLayerReLU X W α i = ∑ j : ιM, relu ((X *ᵥ weightCol W j) i) * α j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]; rfl

theorem continuous_twoLayerReLU {ιN ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (X : Matrix ιN ιD ℝ) :
    Continuous (fun p : Matrix ιD ιM ℝ × (ιM → ℝ) ↦ twoLayerReLU X p.1 p.2) := by
  simp only [twoLayerReLU_def, relu_def, Matrix.mul_apply]
  fun_prop

/-- Squared interpolation loss `L(x, y) = (1 / 2) * ∑ i, (x i - y i)^2`. -/
noncomputable def twoLayerSqLoss {ιN : Type*} [Fintype ιN] (pred y : ιN → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ιN, (pred i - y i) ^ 2

/-- Definitional expansion of `twoLayerSqLoss`. -/
theorem twoLayerSqLoss_def {ιN : Type*} [Fintype ιN] (pred y : ιN → ℝ) :
    twoLayerSqLoss pred y = (1 / 2 : ℝ) * ∑ i : ιN, (pred i - y i) ^ 2 := rfl

theorem twoLayerSqLoss_nonneg {ιN : Type*} [Fintype ιN] (pred y : ιN → ℝ) :
    0 ≤ twoLayerSqLoss pred y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem twoLayerSqLoss_eq_zero_iff {ιN : Type*} [Fintype ιN] (pred y : ιN → ℝ) :
    twoLayerSqLoss pred y = 0 ↔ pred = y := by
  rw [twoLayerSqLoss_def, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero, funext_iff]

/-- Two-layer realizability condition: there exists a width-`m₀` interpolating two-layer ReLU
network `(W₀, α₀)` with `m₀ ≤ m` and `twoLayerReLU X W₀ α₀ = y`. -/
def TwoLayerRealizable {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    (m : ℕ) : Prop :=
  ∃ m₀ : ℕ, m₀ ≤ m ∧ ∃ (W₀ : Matrix ιD (Fin m₀) ℝ) (α₀ : Fin m₀ → ℝ),
    twoLayerReLU X W₀ α₀ = y

/-- Definitional unfolding of `TwoLayerRealizable`. -/
theorem twoLayerRealizable_def {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) (m : ℕ) :
    TwoLayerRealizable X y m ↔ ∃ m₀ : ℕ, m₀ ≤ m ∧
      ∃ (W₀ : Matrix ιD (Fin m₀) ℝ) (α₀ : Fin m₀ → ℝ), twoLayerReLU X W₀ α₀ = y := Iff.rfl

/-- Hyperplane arrangement activation sign vector `1(Xh ≥ 0) ∈ {false, true}^n` for
`h : ιD → ℝ`. -/
noncomputable def actPattern {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (h : ιD → ℝ) : ιN → Bool := by
  classical
  exact fun i ↦ decide (0 ≤ (X *ᵥ h) i)

/-- Definitional expansion of `actPattern`. -/
theorem actPattern_def {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (h : ιD → ℝ) (i : ιN) :
    actPattern X h i = true ↔ 0 ≤ (X *ᵥ h) i := by
  classical
  simp [actPattern]

theorem actPattern_eq_false_iff {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (h : ιD → ℝ) (i : ιN) : actPattern X h i = false ↔ (X *ᵥ h) i < 0 := by
  classical
  simp [actPattern]

theorem actPattern_smul_of_pos {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    {c : ℝ} (hc : 0 < c) (h : ιD → ℝ) : actPattern X (c • h) = actPattern X h := by
  ext i
  suffices actPattern X (c • h) i = true ↔ actPattern X h i = true by
    cases h₁ : actPattern X (c • h) i <;> cases h₂ : actPattern X h i <;> simp_all
  rw [actPattern_def, actPattern_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg_iff_of_pos_left hc

/-- Finset of all realized hyperplane arrangement patterns `1(Xh ≥ 0)` as `h` varies over
`ιD → ℝ`. -/
noncomputable def patternsFinset {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) : Finset (ιN → Bool) := by
  classical
  exact (Set.range (actPattern X)).toFinset

/-- Number `P(X)` of distinct hyperplane arrangement patterns realized by `X`. -/
noncomputable def patternCount {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) : ℕ :=
  (patternsFinset X).card

@[simp]
theorem mem_patternsFinset_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) {s : ιN → Bool} :
    s ∈ patternsFinset X ↔ ∃ h : ιD → ℝ, actPattern X h = s := by
  classical
  simp [patternsFinset]

theorem patternCount_pos {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) : 0 < patternCount X := by
  rw [patternCount, Finset.card_pos]
  exact ⟨actPattern X 0, (mem_patternsFinset_iff X).mpr ⟨0, rfl⟩⟩

/-- Canonical enumeration `D₁, ..., D_P` of realized activation patterns in `patternsFinset X`. -/
noncomputable def patternVec {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (p : Fin (patternCount X)) : ιN → Bool :=
  ((Finset.equivFin (patternsFinset X)).symm p).1

theorem patternVec_mem {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (p : Fin (patternCount X)) : patternVec X p ∈ patternsFinset X :=
  ((Finset.equivFin (patternsFinset X)).symm p).2

theorem patternVec_injective {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) : Function.Injective (patternVec X) := fun _ _ h ↦
  (Finset.equivFin (patternsFinset X)).symm.injective (Subtype.ext h)

theorem exists_patternVec_eq {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (h : ιD → ℝ) :
    ∃! p : Fin (patternCount X), patternVec X p = actPattern X h := by
  let s : patternsFinset X := ⟨actPattern X h, (mem_patternsFinset_iff X).mpr ⟨h, rfl⟩⟩
  refine ⟨Finset.equivFin (patternsFinset X) s, ?_, fun q hq ↦ ?_⟩
  · simp [patternVec, s]
  · exact patternVec_injective X (hq.trans (by simp [patternVec, s]))

/-- Diagonal activation matrix `D_p` associated with the `p`-th realized hyperplane pattern. -/
noncomputable def patternDiag {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (p : Fin (patternCount X)) : Matrix ιN ιN ℝ :=
  Matrix.diagonal fun i ↦ if patternVec X p i then (1 : ℝ) else 0

theorem patternDiag_mulVec_apply {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (p : Fin (patternCount X)) (v : ιN → ℝ) (i : ιN) :
    (patternDiag X p *ᵥ v) i = if patternVec X p i then v i else 0 := by
  rw [patternDiag, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem patternDiag_mulVec_eq_relu {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (p : Fin (patternCount X)) {u : ιD → ℝ}
    (hu : u = 0 ∨ actPattern X u = patternVec X p) (i : ιN) :
    (patternDiag X p *ᵥ (X *ᵥ u)) i = relu ((X *ᵥ u) i) := by
  rw [patternDiag_mulVec_apply]
  rcases hu with rfl | hpat
  · simp
  · have hiff := congrFun hpat i
    by_cases hp : patternVec X p i = true
    · have h0 : 0 ≤ (X *ᵥ u) i := (actPattern_def X u i).mp (hiff.trans hp)
      simp [hp, relu_of_nonneg h0]
    · have hf : patternVec X p i = false := Bool.eq_false_iff.mpr hp
      have hlt : (X *ᵥ u) i < 0 := (actPattern_eq_false_iff X u i).mp (hiff.trans hf)
      simp [hf, relu_of_nonpos hlt.le]

end TwoLayerReLU

/-! ### 3. Regularized Solution Sets and Connectivity Definitions -/

section RegularizedSets

/-- General regularized optimal solution set `O_R(λ) = argmin f ∩ {θ | R θ ≤ 1 / λ}`. -/
def regSolSet {E : Type*} (f : E → ℝ) (R : E → ℝ) (lam : ℝ) : Set E :=
  {θ | IsMinOn f Set.univ θ ∧ R θ ≤ 1 / lam}

/-- Definitional expansion of `regSolSet`. -/
theorem regSolSet_def {E : Type*} (f : E → ℝ) (R : E → ℝ) (lam : ℝ) :
    regSolSet f R lam = {θ | IsMinOn f Set.univ θ ∧ R θ ≤ 1 / lam} := rfl

@[simp, grind =]
theorem mem_regSolSet_iff {E : Type*} {f : E → ℝ} {R : E → ℝ} {lam : ℝ} {θ : E} :
    θ ∈ regSolSet f R lam ↔ IsMinOn f Set.univ θ ∧ R θ ≤ 1 / lam := Iff.rfl

/-- Joint max-norm regularizer `max { ‖W‖_max, ‖α‖_∞ }` for AdamW and Signum on `(W, α)`. -/
noncomputable def maxRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : ℝ :=
  max (matMaxNorm p.1) (vecInfNorm p.2)

/-- Joint Frobenius-L2 regularizer `max { ‖W‖_F, ‖α‖_2 }` for normalized GD with momentum. -/
noncomputable def frobRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : ℝ :=
  max (matFrobNorm p.1) (vecTwoNorm p.2)

/-- Joint operator-L2 regularizer `max { ‖W‖_op, ‖α‖_2 }` for Muon. -/
noncomputable def opRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : ℝ :=
  max (matOpNorm p.1) (vecTwoNorm p.2)

@[simp]
theorem maxRegNorm_apply {ιD : Type*} [Fintype ιD] {m : ℕ}
    (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) :
    maxRegNorm (W, α) = max (matMaxNorm W) (vecInfNorm α) := rfl

theorem maxRegNorm_def {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :
    maxRegNorm p = max (matMaxNorm p.1) (vecInfNorm p.2) := rfl

@[simp]
theorem frobRegNorm_apply {ιD : Type*} [Fintype ιD] {m : ℕ}
    (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) :
    frobRegNorm (W, α) = max (matFrobNorm W) (vecTwoNorm α) := rfl

theorem frobRegNorm_def {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :
    frobRegNorm p = max (matFrobNorm p.1) (vecTwoNorm p.2) := rfl

@[simp]
theorem opRegNorm_apply {ιD : Type*} [Fintype ιD] {m : ℕ}
    (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) :
    opRegNorm (W, α) = max (matOpNorm W) (vecTwoNorm α) := rfl

theorem opRegNorm_def {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :
    opRegNorm p = max (matOpNorm p.1) (vecTwoNorm p.2) := rfl

theorem maxRegNorm_nonneg {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : 0 ≤ maxRegNorm p :=
  le_max_of_le_left (matMaxNorm_nonneg p.1)

theorem frobRegNorm_nonneg {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : 0 ≤ frobRegNorm p :=
  le_max_of_le_left (matFrobNorm_nonneg p.1)

theorem opRegNorm_nonneg {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : 0 ≤ opRegNorm p :=
  le_max_of_le_left (matOpNorm_nonneg p.1)

theorem continuous_maxRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ} :
    Continuous (maxRegNorm (ιD := ιD) (m := m)) :=
  (continuous_matMaxNorm.comp continuous_fst).max (continuous_vecInfNorm.comp continuous_snd)

theorem continuous_frobRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ} :
    Continuous (frobRegNorm (ιD := ιD) (m := m)) :=
  (continuous_matFrobNorm.comp continuous_fst).max (continuous_vecTwoNorm.comp continuous_snd)

theorem continuous_opRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ} :
    Continuous (opRegNorm (ιD := ιD) (m := m)) :=
  (continuous_matOpNorm.comp continuous_fst).max (continuous_vecTwoNorm.comp continuous_snd)

theorem maxRegNorm_le_opRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : maxRegNorm p ≤ opRegNorm p :=
  max_le_max (matMaxNorm_le_matOpNorm p.1) (vecInfNorm_le_vecTwoNorm p.2)

theorem maxRegNorm_le_frobRegNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : maxRegNorm p ≤ frobRegNorm p :=
  max_le_max (matMaxNorm_le_matFrobNorm p.1) (vecInfNorm_le_vecTwoNorm p.2)

/-- Zero-loss interpolating solution set `O = {(W, α) | (XW)_+ α = y}`. -/
def zeroLossSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  {p | twoLayerReLU X p.1 p.2 = y}

/-- Definitional expansion of `zeroLossSet`. -/
theorem zeroLossSet_def {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    (m : ℕ) : zeroLossSet X y m = {p | twoLayerReLU X p.1 p.2 = y} := rfl

@[simp, grind =]
theorem mem_zeroLossSet_iff {ιN ιD : Type*} [Fintype ιD] {X : Matrix ιN ιD ℝ}
    {y : ιN → ℝ} {m : ℕ} {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} :
    p ∈ zeroLossSet X y m ↔ twoLayerReLU X p.1 p.2 = y := Iff.rfl

/-- Optimizer-regularized interpolating solution set
`O_R(m, λ) = {(W, α) | (XW)_+ α = y ∧ R(W, α) ≤ 1 / λ}`. -/
def twoLayerRegSolSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    {m : ℕ} (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam : ℝ) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  {p | twoLayerReLU X p.1 p.2 = y ∧ R p ≤ 1 / lam}

/-- Definitional expansion of `twoLayerRegSolSet`. -/
theorem twoLayerRegSolSet_def {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    {m : ℕ} (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam : ℝ) :
    twoLayerRegSolSet X y R lam = {p | twoLayerReLU X p.1 p.2 = y ∧ R p ≤ 1 / lam} := rfl

@[simp, grind =]
theorem mem_twoLayerRegSolSet_iff {ιN ιD : Type*} [Fintype ιD] {X : Matrix ιN ιD ℝ}
    {y : ιN → ℝ} {m : ℕ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ} {lam : ℝ}
    {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} :
    p ∈ twoLayerRegSolSet X y R lam ↔ twoLayerReLU X p.1 p.2 = y ∧ R p ≤ 1 / lam := Iff.rfl

theorem twoLayerRegSolSet_subset_zeroLossSet {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam : ℝ) :
    twoLayerRegSolSet X y R lam ⊆ zeroLossSet X y m := fun _ hp ↦ hp.1

theorem twoLayerRegSolSet_antitone {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) {lam₁ lam₂ : ℝ}
    (h1 : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    twoLayerRegSolSet X y R lam₂ ⊆ twoLayerRegSolSet X y R lam₁ := fun _ hp ↦
  ⟨hp.1, hp.2.trans (one_div_le_one_div_of_le h1 hle)⟩

/-- Under `TwoLayerRealizable X y m`, any faithful loss `L` minimizing at `0` iff `pred = y`
identifies `regSolSet (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R lam` with `twoLayerRegSolSet`. -/
theorem regSolSet_twoLayer_eq {ιN ιD : Type*} [Fintype ιD] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ}
    {m : ℕ} (hreal : TwoLayerRealizable X y m) (L : (ιN → ℝ) → (ιN → ℝ) → ℝ)
    (hL_nonneg : ∀ a b, 0 ≤ L a b) (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam : ℝ) :
    regSolSet (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R lam = twoLayerRegSolSet X y R lam := by
  rcases hreal with ⟨m₀, hm₀, W₀, α₀, hfit⟩
  let Wpad : Matrix ιD (Fin m) ℝ := Matrix.of fun i j ↦
    if hj : j.1 < m₀ then W₀ i ⟨j.1, hj⟩ else 0
  let αpad : Fin m → ℝ := fun j ↦ if hj : j.1 < m₀ then α₀ ⟨j.1, hj⟩ else 0
  have hpad : twoLayerReLU X Wpad αpad = y := by
    rw [← hfit]; ext i
    simp only [twoLayerReLU_eq_sum_col]
    have hsum : ∀ j : Fin m, (if hj : j.1 < m₀ then
        relu ((X *ᵥ weightCol W₀ ⟨j.1, hj⟩) i) * α₀ ⟨j.1, hj⟩ else 0) =
        relu ((X *ᵥ weightCol Wpad j) i) * αpad j := fun j ↦ by
      by_cases hj : j.1 < m₀
      · have hcol : weightCol Wpad j = weightCol W₀ ⟨j.1, hj⟩ := by
          ext k; simp [Wpad, hj]
        rw [hcol]; simp [hj, αpad]
      · simp [hj, αpad]
    simp_rw [← hsum]
    have hinj : Function.Injective (Fin.castLE hm₀) := Fin.castLE_injective hm₀
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm₀)))]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
    · intro j _ hjmem
      have hnot : ¬ j.1 < m₀ := fun hlt ↦ hjmem (Finset.mem_image.mpr
        ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  ext p
  simp only [mem_regSolSet_iff, mem_twoLayerRegSolSet_iff, and_congr_left_iff]
  intro _
  constructor
  · intro hmin
    have hle := isMinOn_iff.mp hmin (Wpad, αpad) (Set.mem_univ _)
    rw [hpad, (hL_zero y y).mpr rfl] at hle
    exact (hL_zero _ y).mp (le_antisymm hle (hL_nonneg _ _))
  · intro hp
    refine isMinOn_iff.mpr fun q _ ↦ ?_
    rw [hp, (hL_zero y y).mpr rfl]
    exact hL_nonneg _ _

theorem isClosed_zeroLossSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    (m : ℕ) : IsClosed (zeroLossSet X y m) :=
  isClosed_eq (continuous_twoLayerReLU X) continuous_const

theorem isCompact_twoLayerRegSolSet {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) {m : ℕ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = maxRegNorm ∨ R = frobRegNorm ∨ R = opRegNorm) (lam : ℝ) :
    IsCompact (twoLayerRegSolSet X y R lam) := by
  have hcont : Continuous R := by
    rcases hR with rfl | rfl | rfl
    · exact continuous_maxRegNorm
    · exact continuous_frobRegNorm
    · exact continuous_opRegNorm
  have hclosed : IsClosed (twoLayerRegSolSet X y R lam) :=
    (isClosed_zeroLossSet X y m).inter (isClosed_le hcont continuous_const)
  let B : ℝ := max (1 / lam) 0
  have hsub : twoLayerRegSolSet X y R lam ⊆
      (Set.univ.pi fun _ : ιD ↦ Set.univ.pi fun _ : Fin m ↦ Set.Icc (-B) B) ×ˢ
        (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-B) B) := by
    rintro ⟨W, α⟩ ⟨_, hle⟩
    have hmax : maxRegNorm (W, α) ≤ B := by
      refine le_trans ?_ (hle.trans (le_max_left _ _))
      rcases hR with rfl | rfl | rfl
      · exact le_rfl
      · exact maxRegNorm_le_frobRegNorm (W, α)
      · exact maxRegNorm_le_opRegNorm (W, α)
    have hB : 0 ≤ B := le_max_right _ _
    have hW : matMaxNorm W ≤ B := (le_max_left _ _).trans hmax
    have hα : vecInfNorm α ≤ B := (le_max_right _ _).trans hmax
    refine ⟨fun i _ j _ ↦ abs_le.mp ((matMaxNorm_le_iff hB).mp hW i j),
      fun j _ ↦ abs_le.mp ((vecInfNorm_le_iff hB).mp hα j)⟩
  have hbox : IsCompact
      ((Set.univ.pi fun _ : ιD ↦ Set.univ.pi fun _ : Fin m ↦ Set.Icc (-B) B) ×ˢ
        (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-B) B)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Intra-optimizer connectivity for a regularizer `R`: connectedness of `regSolSet f R lam`. -/
def IsIntraConnected {E : Type*} [TopologicalSpace E] (f : E → ℝ) (R : E → ℝ) (lam : ℝ) : Prop :=
  IsConnected (regSolSet f R lam)

/-- Definitional unfolding of `IsIntraConnected`. -/
theorem isIntraConnected_def {E : Type*} [TopologicalSpace E] (f : E → ℝ) (R : E → ℝ)
    (lam : ℝ) : IsIntraConnected f R lam ↔ IsConnected (regSolSet f R lam) := Iff.rfl

@[simp, grind =]
theorem isIntraConnected_iff {E : Type*} [TopologicalSpace E] (f : E → ℝ) (R : E → ℝ)
    (lam : ℝ) : IsIntraConnected f R lam ↔ IsConnected (regSolSet f R lam) := Iff.rfl

/-- Inter-optimizer connectivity for regularizers `R₁, R₂`: connectedness of
`regSolSet f R₁ lam₁ ∪ regSolSet f R₂ lam₂`. -/
def IsInterConnected {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (R₁ R₂ : E → ℝ) (lam₁ lam₂ : ℝ) : Prop :=
  IsConnected (regSolSet f R₁ lam₁ ∪ regSolSet f R₂ lam₂)

/-- Definitional unfolding of `IsInterConnected`. -/
theorem isInterConnected_def {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (R₁ R₂ : E → ℝ) (lam₁ lam₂ : ℝ) :
    IsInterConnected f R₁ R₂ lam₁ lam₂ ↔ IsConnected (regSolSet f R₁ lam₁ ∪ regSolSet f R₂ lam₂) :=
  Iff.rfl

@[simp, grind =]
theorem isInterConnected_iff {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (R₁ R₂ : E → ℝ) (lam₁ lam₂ : ℝ) :
    IsInterConnected f R₁ R₂ lam₁ lam₂ ↔ IsConnected (regSolSet f R₁ lam₁ ∪ regSolSet f R₂ lam₂) :=
  Iff.rfl

end RegularizedSets

/-! ### 4. Inactive-Neuron Removal, Non-Mergeable, Equalized, and Convexified Sets -/

section ReductionSets

/-- Predicate that `(W, α)` has inactive neurons removed: `W_i = 0 ∨ α_i = 0 → W_i = 0 ∧ α_i = 0`
(equivalently `weightCol W i = 0 ↔ α i = 0`). -/
def HasInactiveRemoved {ιD : Type*} {m : ℕ} (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, (weightCol W i = 0 ∨ α i = 0) → weightCol W i = 0 ∧ α i = 0

/-- Definitional unfolding of `HasInactiveRemoved`. -/
theorem hasInactiveRemoved_def {ιD : Type*} {m : ℕ} (W : Matrix ιD (Fin m) ℝ) (α : Fin m → ℝ) :
    HasInactiveRemoved W α ↔
      ∀ i : Fin m, (weightCol W i = 0 ∨ α i = 0) → weightCol W i = 0 ∧ α i = 0 := Iff.rfl

theorem hasInactiveRemoved_iff_iff {ιD : Type*} {m : ℕ} {W : Matrix ιD (Fin m) ℝ}
    {α : Fin m → ℝ} : HasInactiveRemoved W α ↔ ∀ i : Fin m, (weightCol W i = 0 ↔ α i = 0) :=
  ⟨fun h i ↦ ⟨fun hw ↦ (h i (Or.inl hw)).2, fun ha ↦ (h i (Or.inr ha)).1⟩,
   fun h i h0 ↦ h0.elim (fun hw ↦ ⟨hw, (h i).mp hw⟩) (fun ha ↦ ⟨(h i).mpr ha, ha⟩)⟩

/-- Non-mergeable regularized solution set `O_R^{nm}(λ)`. -/
noncomputable def nonMergeableSolSet {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam : ℝ) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  {p ∈ twoLayerRegSolSet X y R lam | HasInactiveRemoved p.1 p.2 ∧
    ∀ i j : Fin m, i ≠ j → weightCol p.1 i ≠ 0 → p.2 i ≠ 0 → weightCol p.1 j ≠ 0 →
      p.2 j ≠ 0 → actPattern X (weightCol p.1 i) ≠ actPattern X (weightCol p.1 j) ∨
        (0 ≤ p.2 i) ≠ (0 ≤ p.2 j)}

@[simp, grind =]
theorem mem_nonMergeableSolSet_iff {ιN ιD : Type*} [Fintype ιD]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ} {lam : ℝ}
    {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} :
    p ∈ nonMergeableSolSet X y R lam ↔
      p ∈ twoLayerRegSolSet X y R lam ∧ HasInactiveRemoved p.1 p.2 ∧
        ∀ i j : Fin m, i ≠ j → weightCol p.1 i ≠ 0 → p.2 i ≠ 0 → weightCol p.1 j ≠ 0 →
          p.2 j ≠ 0 → actPattern X (weightCol p.1 i) ≠ actPattern X (weightCol p.1 j) ∨
            (0 ≤ p.2 i) ≠ (0 ≤ p.2 j) := Iff.rfl

/-- Equalized max-norm solution set `O_{‖·‖_max}^{eq}(λ)`. -/
noncomputable def equalizedSolSet {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) (lam : ℝ) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  {p ∈ twoLayerRegSolSet X y maxRegNorm lam | HasInactiveRemoved p.1 p.2 ∧
    (∀ i : Fin m, p.2 i = 0 ∨ p.2 i = 1 / lam ∨ p.2 i = -(1 / lam)) ∧
    ∀ i j : Fin m, i ≠ j → actPattern X (weightCol p.1 i) = actPattern X (weightCol p.1 j) →
      p.2 i = p.2 j → weightCol p.1 i = weightCol p.1 j}

@[simp, grind =]
theorem mem_equalizedSolSet_iff {ιN ιD : Type*} [Fintype ιD]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ} {lam : ℝ}
    {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} :
    p ∈ equalizedSolSet X y m lam ↔
      p ∈ twoLayerRegSolSet X y maxRegNorm lam ∧ HasInactiveRemoved p.1 p.2 ∧
        (∀ i : Fin m, p.2 i = 0 ∨ p.2 i = 1 / lam ∨ p.2 i = -(1 / lam)) ∧
        ∀ i j : Fin m, i ≠ j →
          actPattern X (weightCol p.1 i) = actPattern X (weightCol p.1 j) →
          p.2 i = p.2 j → weightCol p.1 i = weightCol p.1 j := Iff.rfl

/-- `(t, s)`-typed equalized solution set `O_{‖·‖_max, (t, s)}^{eq}(λ)`. -/
noncomputable def equalizedTypedSolSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) (lam : ℝ)
    (t s : Fin (patternCount X) → ℕ) :
    Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) :=
  {p ∈ equalizedSolSet X y m lam | ∀ q : Fin (patternCount X),
    Finset.card (Finset.univ.filter fun i : Fin m ↦
      actPattern X (weightCol p.1 i) = patternVec X q ∧ 0 < p.2 i) = t q ∧
    Finset.card (Finset.univ.filter fun i : Fin m ↦
      actPattern X (weightCol p.1 i) = patternVec X q ∧ p.2 i < 0) = s q}

@[simp, grind =]
theorem mem_equalizedTypedSolSet_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ} {lam : ℝ}
    {t s : Fin (patternCount X) → ℕ} {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} :
    p ∈ equalizedTypedSolSet X y m lam t s ↔
      p ∈ equalizedSolSet X y m lam ∧ ∀ q : Fin (patternCount X),
        Finset.card (Finset.univ.filter fun i : Fin m ↦
          actPattern X (weightCol p.1 i) = patternVec X q ∧ 0 < p.2 i) = t q ∧
        Finset.card (Finset.univ.filter fun i : Fin m ↦
          actPattern X (weightCol p.1 i) = patternVec X q ∧ p.2 i < 0) = s q := Iff.rfl

/-- Convexified `(t, s)` solution set `P_{(t, s)}(λ)` indexed over realized activation patterns
`q : Fin (patternCount X)`. -/
noncomputable def convexifiedSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (lam : ℝ)
    (ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)) :
    Set ((Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ)) :=
  {uv | (∑ q : Fin (patternCount X),
      patternDiag X q *ᵥ (X *ᵥ (uv.1 q - uv.2 q))) = y ∧
    (∀ q, vecInfNorm (uv.1 q) ≤ (ts.1 q : ℝ) / lam ^ 2 ∧
      vecInfNorm (uv.2 q) ≤ (ts.2 q : ℝ) / lam ^ 2) ∧
    (∀ q, uv.1 q ≠ 0 → actPattern X (uv.1 q) = patternVec X q) ∧
    (∀ q, uv.2 q ≠ 0 → actPattern X (uv.2 q) = patternVec X q)}

@[simp, grind =]
theorem mem_convexifiedSet_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ}
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)}
    {uv : (Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ)} :
    uv ∈ convexifiedSet X y lam ts ↔
      (∑ q : Fin (patternCount X),
        patternDiag X q *ᵥ (X *ᵥ (uv.1 q - uv.2 q))) = y ∧
      (∀ q, vecInfNorm (uv.1 q) ≤ (ts.1 q : ℝ) / lam ^ 2 ∧
        vecInfNorm (uv.2 q) ≤ (ts.2 q : ℝ) / lam ^ 2) ∧
      (∀ q, uv.1 q ≠ 0 → actPattern X (uv.1 q) = patternVec X q) ∧
      (∀ q, uv.2 q ≠ 0 → actPattern X (uv.2 q) = patternVec X q) := Iff.rfl

end ReductionSets

end Papers.arxiv_2605_09991
