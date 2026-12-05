module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Graphical Modeling from Marginal Information via Optimal Transport

This module defines the shared matrix, graph, coupling, and spectral carriers used across the
formalization of *Graphical Modeling from Marginal Information via Optimal Transport*
(`arXiv:2610.40070v1`):

* Frobenius inner products (`frobInner`, `tupleFrobInner`) and norms on `Matrix (Fin d) (Fin d) ℝ`
  and `Fin p → Matrix (Fin d) (Fin d) ℝ`.
* Block extraction (`blockDiag`, `blockOffDiag`) and its adjoint block-diagonal embedding
  (`blockDiagAdj`), together with determinant, inverse, symmetry, and positive-definiteness APIs.
* Multi-marginal graphical ground cost (`graphGroundCost`), coupling constraint set (`CouplingSet`),
  covariance constraint set (`CovConstraintSet`), tensorized graph Laplacian (`tensorLaplacian`),
  total correlation (`totalCorrelation`), and the graphical model class (`GraphicalModelClass`).
* Weighted interaction space (`WeightTuple`), weighted Laplacian (`weightedLaplacian`), and
  uniform spectral-band sets (`SpectralBandSet`).

## Main declarations

* `frobInner`, `frobNormSq`, `frobNorm`, `tupleFrobInner`, `tupleFrobNormSq`, `tupleFrobNorm`
* `blockDiag`, `blockOffDiag`, `blockDiagAdj`, `tupleFrobInner_blockDiag`, `det_blockDiagAdj`,
  `inv_blockDiagAdj`, `posDef_blockDiagAdj_iff`
* `coordProj`, `graphGroundCost`, `CouplingSet`, `CovConstraintSet`, `graphLaplacian`,
  `tensorLaplacian`, `totalCorrelation`, `GraphicalModelClass`
* `WeightTuple`, `weightInner`, `weightNormSq`, `weightNorm`, `defaultGraphWeights`,
  `weightedLaplacian`, `SpectralBandSet`

## Source correspondence

* Notation and conventions (`multimargins_main.tex:53-57`).
* Section 2.1 (`multimargins_main.tex:69-100`) and Appendix A.2 (`appendix.tex:47-56`):
  `graphGroundCost`, `CouplingSet`, `CovConstraintSet`, `graphLaplacian`, `tensorLaplacian`.
* Section 2.2 (`multimargins_main.tex:114-140`): `totalCorrelation`.
* Section 2.4 (`multimargins_main.tex:185-205`): `WeightTuple`, `weightedLaplacian`.
* Section 3.1 (`multimargins_main.tex:222-226`) and Section 5.1 (`multimargins_main.tex:430-433`):
  `GraphicalModelClass`, `SpectralBandSet`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped Kronecker Matrix.Norms.L2Operator ENNReal

public section

/-! ### Frobenius Inner Products and Norms -/

/-- Frobenius inner product `\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A B^\top)` on
real matrices. -/
noncomputable def frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  (A * Bᵀ).trace

lemma frobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = (A * Bᵀ).trace := by rfl

@[simp]
lemma frobInner_apply {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp [frobInner_def, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]

lemma frobInner_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma frobInner_zero_left {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobInner 0 B = 0 := by
  simp [frobInner_apply]

lemma frobInner_zero_right {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A 0 = 0 := by
  simp [frobInner_apply]

lemma frobInner_add_left {m n : Type*} [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner_apply, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right {m n : Type*} [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner_apply, mul_add, Finset.sum_add_distrib]

lemma frobInner_sub_left {m n : Type*} [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp [frobInner_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_sub_right {m n : Type*} [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp [frobInner_apply, mul_sub, Finset.sum_sub_distrib]

lemma frobInner_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_apply, mul_assoc, Finset.mul_sum]

lemma frobInner_smul_right {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

lemma frobInner_transpose {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  simp only [frobInner_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma frobInner_eq_trace_mul_of_isSymm {n : Type*} [Fintype n] {B : Matrix n n ℝ}
    (hB : B.IsSymm) (A : Matrix n n ℝ) :
    frobInner A B = (A * B).trace := by
  rw [frobInner_def, hB.eq]

/-- Squared Frobenius norm `\|A\|_{\mathrm{F}}^2 = \langle A, A \rangle_{\mathrm{F}}`. -/
noncomputable def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  frobInner A A

lemma frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = frobInner A A := by rfl

@[simp]
lemma frobNormSq_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := by
  simp [frobNormSq_def, frobInner_apply, sq]

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

lemma frobNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)]
  simp only [Finset.mem_univ, forall_true_left, Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ sq_nonneg _, sq_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext h, fun h ↦ by subst h; simp⟩

lemma frobNormSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq Aᵀ = frobNormSq A :=
  frobInner_transpose A A

/-- Frobenius norm `\|A\|_{\mathrm{F}} = \sqrt{\langle A, A \rangle_{\mathrm{F}}}`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

lemma frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = Real.sqrt (frobNormSq A) := by rfl

@[simp]
lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

@[simp]
lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

@[simp]
lemma frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobNorm_def, frobNormSq_apply]

@[simp]
lemma frobNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_eq_zero_iff]

lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNormSq_def, frobInner_smul_left, frobInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← frobNormSq_def,
    ← frobNorm_def]

lemma frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_def, frobNormSq_transpose, ← frobNorm_def]

/-- Inner product `\langle \underline{A}, \underline{B} \rangle_{\mathcal{X}} =
\sum_{i=1}^p \langle A_i, B_i \rangle_{\mathrm{F}}` on tuples of `d × d` matrices. -/
noncomputable def tupleFrobInner {p d : ℕ}
    (A B : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, frobInner (A i) (B i)

lemma tupleFrobInner_def {p d : ℕ} (A B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner A B = ∑ i, frobInner (A i) (B i) := by rfl

lemma tupleFrobInner_comm {p d : ℕ} (A B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner A B = tupleFrobInner B A := by
  simp only [tupleFrobInner_def, frobInner_comm]

@[simp]
lemma tupleFrobInner_zero_left {p d : ℕ} (B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner 0 B = 0 := by
  simp [tupleFrobInner_def]

@[simp]
lemma tupleFrobInner_zero_right {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner A 0 = 0 := by
  simp [tupleFrobInner_def]

lemma tupleFrobInner_add_left {p d : ℕ} (A₁ A₂ B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner (A₁ + A₂) B = tupleFrobInner A₁ B + tupleFrobInner A₂ B := by
  simp only [tupleFrobInner_def, Pi.add_apply, frobInner_add_left, Finset.sum_add_distrib]

lemma tupleFrobInner_add_right {p d : ℕ} (A B₁ B₂ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner A (B₁ + B₂) = tupleFrobInner A B₁ + tupleFrobInner A B₂ := by
  simp only [tupleFrobInner_def, Pi.add_apply, frobInner_add_right, Finset.sum_add_distrib]

lemma tupleFrobInner_sub_left {p d : ℕ} (A₁ A₂ B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner (A₁ - A₂) B = tupleFrobInner A₁ B - tupleFrobInner A₂ B := by
  simp only [tupleFrobInner_def, Pi.sub_apply, frobInner_sub_left, Finset.sum_sub_distrib]

lemma tupleFrobInner_sub_right {p d : ℕ} (A B₁ B₂ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner A (B₁ - B₂) = tupleFrobInner A B₁ - tupleFrobInner A B₂ := by
  simp only [tupleFrobInner_def, Pi.sub_apply, frobInner_sub_right, Finset.sum_sub_distrib]

lemma tupleFrobInner_smul_left {p d : ℕ} (c : ℝ) (A B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner (c • A) B = c * tupleFrobInner A B := by
  simp only [tupleFrobInner_def, Pi.smul_apply, frobInner_smul_left, Finset.mul_sum]

lemma tupleFrobInner_smul_right {p d : ℕ} (c : ℝ) (A B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobInner A (c • B) = c * tupleFrobInner A B := by
  simp only [tupleFrobInner_def, Pi.smul_apply, frobInner_smul_right, Finset.mul_sum]

/-- Squared tuple Frobenius norm `\|\underline{A}\|_{\mathcal{X}}^2`. -/
noncomputable def tupleFrobNormSq {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  tupleFrobInner A A

lemma tupleFrobNormSq_def {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobNormSq A = tupleFrobInner A A := by rfl

lemma tupleFrobNormSq_nonneg {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ tupleFrobNormSq A := by
  rw [tupleFrobNormSq_def, tupleFrobInner_def]
  exact Finset.sum_nonneg fun i _ ↦ frobNormSq_nonneg (A i)

lemma tupleFrobNormSq_eq_zero_iff {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobNormSq A = 0 ↔ A = 0 := by
  rw [tupleFrobNormSq_def, tupleFrobInner_def]
  simp_rw [← frobNormSq_def]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ frobNormSq_nonneg (A i)]
  simp only [Finset.mem_univ, forall_true_left, frobNormSq_eq_zero_iff]
  exact ⟨fun h ↦ funext h, fun h ↦ by subst h; simp⟩

/-- Tuple Frobenius norm `\|\underline{A}\|_{\mathcal{X}}`. -/
noncomputable def tupleFrobNorm {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (tupleFrobNormSq A)

lemma tupleFrobNorm_def {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobNorm A = Real.sqrt (tupleFrobNormSq A) := by rfl

@[simp]
lemma tupleFrobNorm_nonneg {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ tupleFrobNorm A :=
  Real.sqrt_nonneg _

@[simp]
lemma tupleFrobNorm_sq {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    (tupleFrobNorm A) ^ 2 = tupleFrobNormSq A :=
  Real.sq_sqrt (tupleFrobNormSq_nonneg A)

@[simp]
lemma tupleFrobNorm_zero {p d : ℕ} :
    tupleFrobNorm (0 : Fin p → Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [tupleFrobNorm_def, tupleFrobNormSq_def]

@[simp]
lemma tupleFrobNorm_eq_zero_iff {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    tupleFrobNorm A = 0 ↔ A = 0 := by
  rw [tupleFrobNorm_def, Real.sqrt_eq_zero (tupleFrobNormSq_nonneg A), tupleFrobNormSq_eq_zero_iff]

/-! ### Block Extraction and Block-Diagonal Adjoint -/

/-- Extraction of the `i`-th diagonal `d × d` block of a `(p × d) × (p × d)` matrix. -/
def blockDiag {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i : Fin p) :
    Matrix (Fin d) (Fin d) ℝ :=
  C.submatrix (Prod.mk i) (Prod.mk i)

lemma blockDiag_def {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i : Fin p) :
    blockDiag C i = C.submatrix (Prod.mk i) (Prod.mk i) := by rfl

@[simp]
lemma blockDiag_apply {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i : Fin p) (a b : Fin d) :
    blockDiag C i a b = C (i, a) (i, b) := by rfl

/-- Extraction of the `(i, j)` block of size `d × d` of a `(p × d) × (p × d)` matrix. -/
def blockOffDiag {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i j : Fin p) :
    Matrix (Fin d) (Fin d) ℝ :=
  C.submatrix (Prod.mk i) (Prod.mk j)

lemma blockOffDiag_def {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i j : Fin p) :
    blockOffDiag C i j = C.submatrix (Prod.mk i) (Prod.mk j) := by rfl

@[simp]
lemma blockOffDiag_apply {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) (a b : Fin d) :
    blockOffDiag C i j a b = C (i, a) (j, b) := by rfl

@[simp]
lemma blockOffDiag_self {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i : Fin p) :
    blockOffDiag C i i = blockDiag C i := by rfl

lemma blockOffDiag_transpose {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) :
    blockOffDiag Cᵀ i j = (blockOffDiag C j i)ᵀ := by
  ext a b; rfl

@[simp]
lemma blockOffDiag_zero {p d : ℕ} (i j : Fin p) :
    blockOffDiag (0 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) i j = 0 := by
  ext a b; simp

@[simp]
lemma blockOffDiag_add {p d : ℕ} (C₁ C₂ : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) :
    blockOffDiag (C₁ + C₂) i j = blockOffDiag C₁ i j + blockOffDiag C₂ i j := by
  ext a b; simp

@[simp]
lemma blockOffDiag_sub {p d : ℕ} (C₁ C₂ : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) :
    blockOffDiag (C₁ - C₂) i j = blockOffDiag C₁ i j - blockOffDiag C₂ i j := by
  ext a b; simp

@[simp]
lemma blockOffDiag_neg {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) :
    blockOffDiag (-C) i j = -blockOffDiag C i j := by
  ext a b; simp

@[simp]
lemma blockOffDiag_smul {p d : ℕ} (c : ℝ) (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (i j : Fin p) :
    blockOffDiag (c • C) i j = c • blockOffDiag C i j := by
  ext a b; simp

/-- Block-diagonal embedding `\mathrm{diag}^* : (S_d(\mathbb{R}))^p \to S_{dp}(\mathbb{R})`
mapping `(A_1, \dots, A_p)` to the block-diagonal matrix with diagonal blocks `A_i`. -/
def blockDiagAdj {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦ if i = j then A i a b else 0

lemma blockDiagAdj_def {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiagAdj A = Matrix.of fun (i, a) (j, b) ↦ if i = j then A i a b else 0 := by rfl

@[simp]
lemma blockDiagAdj_apply {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin p) (a b : Fin d) :
    blockDiagAdj A (i, a) (j, b) = if i = j then A i a b else 0 := by rfl

@[simp]
lemma blockDiag_blockDiagAdj {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiag (blockDiagAdj A) = A := by
  ext i a b
  simp

@[simp]
lemma blockOffDiag_blockDiagAdj_of_ne {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    {i j : Fin p} (hij : i ≠ j) :
    blockOffDiag (blockDiagAdj A) i j = 0 := by
  ext a b
  simp [hij]

@[simp]
lemma blockDiag_zero {p d : ℕ} :
    blockDiag (0 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) = 0 := by
  ext i a b; simp

@[simp]
lemma blockDiag_add {p d : ℕ} (C₁ C₂ : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    blockDiag (C₁ + C₂) = blockDiag C₁ + blockDiag C₂ := by
  ext i a b; simp

@[simp]
lemma blockDiag_sub {p d : ℕ} (C₁ C₂ : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    blockDiag (C₁ - C₂) = blockDiag C₁ - blockDiag C₂ := by
  ext i a b; simp

@[simp]
lemma blockDiag_neg {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    blockDiag (-C) = -blockDiag C := by
  ext i a b; simp

@[simp]
lemma blockDiag_smul {p d : ℕ} (c : ℝ) (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    blockDiag (c • C) = c • blockDiag C := by
  ext i a b; simp

@[simp]
lemma blockDiagAdj_zero {p d : ℕ} :
    blockDiagAdj (0 : Fin p → Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp

@[simp]
lemma blockDiagAdj_add {p d : ℕ} (A₁ A₂ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiagAdj (A₁ + A₂) = blockDiagAdj A₁ + blockDiagAdj A₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, blockDiagAdj_apply, Pi.add_apply]
  split_ifs <;> simp

@[simp]
lemma blockDiagAdj_sub {p d : ℕ} (A₁ A₂ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiagAdj (A₁ - A₂) = blockDiagAdj A₁ - blockDiagAdj A₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, blockDiagAdj_apply, Pi.sub_apply]
  split_ifs <;> simp

@[simp]
lemma blockDiagAdj_neg {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiagAdj (-A) = -blockDiagAdj A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, blockDiagAdj_apply, Pi.neg_apply]
  split_ifs <;> simp

@[simp]
lemma blockDiagAdj_smul {p d : ℕ} (c : ℝ) (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiagAdj (c • A) = c • blockDiagAdj A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, blockDiagAdj_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma blockDiagAdj_inj {p d : ℕ} {A B : Fin p → Matrix (Fin d) (Fin d) ℝ} :
    blockDiagAdj A = blockDiagAdj B ↔ A = B :=
  ⟨fun h ↦ by simpa using congrArg blockDiag h, fun h ↦ h ▸ rfl⟩

/-- Adjointness of `blockDiag` and `blockDiagAdj` with respect to Frobenius inner products:
`\langle \underline{A}, \mathrm{diag}(C) \rangle_{\mathcal{X}} =
\langle \mathrm{diag}^*(\underline{A}), C \rangle_{\mathrm{F}}`. -/
theorem tupleFrobInner_blockDiag {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    tupleFrobInner A (blockDiag C) = frobInner (blockDiagAdj A) C := by
  simp only [tupleFrobInner_def, frobInner_apply, blockDiag_apply, blockDiagAdj_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  symm
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Block-matrix multiplication entry formula `(A * B)_{ij} = \sum_k A_{ik} B_{kj}`. -/
lemma blockOffDiag_mul {p d : ℕ}
    (A B : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i j : Fin p) :
    blockOffDiag (A * B) i j = ∑ k : Fin p, blockOffDiag A i k * blockOffDiag B k j := by
  ext a b
  simp only [blockOffDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma blockDiag_mul_blockDiagAdj {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i j : Fin p) :
    blockOffDiag (blockDiagAdj A * C) i j = A i * blockOffDiag C i j := by
  rw [blockOffDiag_mul, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    rw [blockOffDiag_blockDiagAdj_of_ne A hki.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma blockOffDiag_mul_blockDiagAdj {p d : ℕ} (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ) (i j : Fin p) :
    blockOffDiag (C * blockDiagAdj A) i j = blockOffDiag C i j * A j := by
  rw [blockOffDiag_mul, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [blockOffDiag_blockDiagAdj_of_ne A hkj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp]
lemma blockDiagAdj_mul_blockDiagAdj {p d : ℕ} (A B : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    blockDiagAdj A * blockDiagAdj B = blockDiagAdj (fun i ↦ A i * B i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagAdj_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    split_ifs with hij
    · subst hij; simp
    · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
lemma blockDiagAdj_one {p d : ℕ} :
    blockDiagAdj (fun _ : Fin p ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockDiagAdj_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
lemma det_blockDiagAdj {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagAdj A).det = ∏ i, (A i).det := by
  have heq : (blockDiagAdj A).reindex (Equiv.prodComm (Fin p) (Fin d))
      (Equiv.prodComm (Fin p) (Fin d)) = Matrix.blockDiagonal A := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [Matrix.blockDiagonal_apply]
  rw [← Matrix.det_reindex_self (Equiv.prodComm (Fin p) (Fin d)), heq, Matrix.det_blockDiagonal]

lemma inv_blockDiagAdj {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, IsUnit (A i).det) :
    (blockDiagAdj A)⁻¹ = blockDiagAdj (fun i ↦ (A i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [blockDiagAdj_mul_blockDiagAdj]
  have h1 : (fun i ↦ A i * (A i)⁻¹) = fun _ ↦ 1 := by
    funext i
    exact Matrix.mul_nonsing_inv (A i) (hA i)
  rw [h1, blockDiagAdj_one]

lemma isSymm_blockDiagAdj_iff {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagAdj A).IsSymm ↔ ∀ i, (A i).IsSymm := by
  constructor
  · intro h i
    ext a b
    have h1 := congr_fun (congr_fun h (i, a)) (i, b)
    simpa [Matrix.transpose_apply] using h1
  · intro h
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, blockDiagAdj_apply]
    by_cases hij : i = j
    · subst hij; simp [(h i).apply b a]
    · simp [hij, Ne.symm hij]

lemma posDef_blockDiagAdj_iff {p d : ℕ} (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagAdj A).PosDef ↔ ∀ i, (A i).PosDef := by
  simp only [Matrix.posDef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  constructor
  · rintro ⟨hsymm, hpos⟩ i
    refine ⟨(isSymm_blockDiagAdj_iff A).mp hsymm i, fun {x} hx ↦ ?_⟩
    let y : Fin p × Fin d → ℝ := fun q ↦ if q.1 = i then x q.2 else 0
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      ext a
      have := congr_fun h0 (i, a)
      simpa [y] using this
    have hq := hpos hy
    have hcalc : star y ⬝ᵥ (blockDiagAdj A).mulVec y = star x ⬝ᵥ (A i).mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, y, blockDiagAdj_apply,
        star_trivial]
      rw [Finset.sum_eq_single i]
      · simp [Finset.mul_sum]
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hcalc] at hq
  · intro h
    refine ⟨(isSymm_blockDiagAdj_iff A).mpr fun i ↦ (h i).1, fun {y} hy ↦ ?_⟩
    have hex : ∃ i, (fun a ↦ y (i, a)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy
      ext ⟨i, a⟩
      exact congr_fun (hall i) a
    have hsum : star y ⬝ᵥ (blockDiagAdj A).mulVec y =
        ∑ i, star (fun a ↦ y (i, a)) ⬝ᵥ (A i).mulVec (fun a ↦ y (i, a)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagAdj_apply,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ by
      by_cases hi : (fun a ↦ y (i, a)) = 0
      · simp [hi]
      · exact le_of_lt ((h i).2 hi)) ⟨i₀, Finset.mem_univ i₀, (h i₀).2 hi₀⟩

lemma frobInner_eq_sum_blockOffDiag {p d : ℕ}
    (C₁ C₂ : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    frobInner C₁ C₂ = ∑ i : Fin p, ∑ j : Fin p,
      frobInner (blockOffDiag C₁ i j) (blockOffDiag C₂ i j) := by
  simp only [frobInner_apply, Fintype.sum_prod_type, blockOffDiag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

lemma frobNormSq_eq_sum_blockOffDiag {p d : ℕ}
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    frobNormSq C = ∑ i : Fin p, ∑ j : Fin p, frobNormSq (blockOffDiag C i j) :=
  frobInner_eq_sum_blockOffDiag C C

lemma tupleFrobNormSq_blockDiag_le {p d : ℕ}
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    tupleFrobNormSq (blockDiag C) ≤ frobNormSq C := by
  rw [tupleFrobNormSq_def, tupleFrobInner_def, frobNormSq_eq_sum_blockOffDiag]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [frobNormSq_def, blockOffDiag_self] using
    Finset.single_le_sum (f := fun j : Fin p ↦ frobNormSq (blockOffDiag C i j))
      (fun j _ ↦ frobNormSq_nonneg _) (Finset.mem_univ i)

lemma tupleFrobNorm_blockDiag_le {p d : ℕ}
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    tupleFrobNorm (blockDiag C) ≤ frobNorm C := by
  rw [tupleFrobNorm_def, frobNorm_def]
  exact Real.sqrt_le_sqrt (tupleFrobNormSq_blockDiag_le C)

/-! ### Graphical Optimal Transport Carriers -/

/-- Coordinate projection `\mathrm{proj}_i : \mathbb{R}^{d \times p} \to \mathbb{R}^d`
extracting the `i`-th marginal block. -/
noncomputable def coordProj {p d : ℕ} (i : Fin p) :
    EuclideanSpace ℝ (Fin p × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun a ↦ x.ofLp (i, a)
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

lemma coordProj_def {p d : ℕ} (i : Fin p) (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    coordProj i x = WithLp.toLp 2 fun a ↦ x.ofLp (i, a) := by rfl

@[simp]
lemma coordProj_apply {p d : ℕ} (i : Fin p) (x : EuclideanSpace ℝ (Fin p × Fin d)) (a : Fin d) :
    (coordProj i x).ofLp a = x.ofLp (i, a) := by rfl

lemma measurable_coordProj {p d : ℕ} (i : Fin p) :
    Measurable (coordProj (p := p) (d := d) i) :=
  (coordProj i).toContinuousLinearMap.continuous.measurable

/-- Graphical ground cost `c_G(x_1, \dots, x_p) = \sum_{\{i,j\} \in E} \|x_i - x_j\|^2
= \frac{1}{2} \sum_{i,j} \mathbf{1}_{i \sim j} \|x_i - x_j\|^2`. -/
noncomputable def graphGroundCost {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ (Fin p × Fin d)) : ℝ :=
  2⁻¹ * ∑ i : Fin p, ∑ j : Fin p, if G.Adj i j then ‖coordProj i x - coordProj j x‖ ^ 2 else 0

lemma graphGroundCost_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    graphGroundCost G x =
      2⁻¹ * ∑ i : Fin p, ∑ j : Fin p,
        if G.Adj i j then ‖coordProj i x - coordProj j x‖ ^ 2 else 0 := by
  rfl

/-- Multi-marginal coupling constraint set `\Pi(\underline{\mu})` of Borel probability measures on
`\mathbb{R}^{d \times p}` with prescribed marginals `\mu_1, \dots, \mu_p`. -/
def CouplingSet {p d : ℕ} (μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))) :
    Set (Measure (EuclideanSpace ℝ (Fin p × Fin d))) :=
  {π | IsProbabilityMeasure π ∧ ∀ j : Fin p, π.map (coordProj j) = μ j}

lemma couplingSet_def {p d : ℕ} (μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))) :
    CouplingSet μ = {π | IsProbabilityMeasure π ∧ ∀ j : Fin p, π.map (coordProj j) = μ j} := by
  rfl

@[simp]
lemma mem_couplingSet_iff {p d : ℕ} {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} :
    π ∈ CouplingSet μ ↔ IsProbabilityMeasure π ∧ ∀ j : Fin p, π.map (coordProj j) = μ j := by
  rfl

/-- Covariance matrix constraint set `\Pi(\underline{\Sigma})` of positive semidefinite
`dp × dp` matrices with diagonal blocks `\Sigma_1, \dots, \Sigma_p`. -/
def CovConstraintSet {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    Set (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :=
  {C | C.PosSemidef ∧ blockDiag C = S}

lemma covConstraintSet_def {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    CovConstraintSet S = {C | C.PosSemidef ∧ blockDiag C = S} := by rfl

@[simp]
lemma mem_covConstraintSet_iff {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} :
    C ∈ CovConstraintSet S ↔ C.PosSemidef ∧ blockDiag C = S := by
  rfl

/-- Graph Laplacian `L(G) = D(G) - A(G) \in S_p(\mathbb{R})`. -/
def graphLaplacian {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    Matrix (Fin p) (Fin p) ℝ :=
  G.lapMatrix ℝ

lemma graphLaplacian_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    graphLaplacian G = G.lapMatrix ℝ := by rfl

/-- Tensorized graph Laplacian `L = L(G) \otimes I_d \in S_{dp}(\mathbb{R})`. -/
def tensorLaplacian {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  graphLaplacian G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

lemma tensorLaplacian_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ) :
    tensorLaplacian G d = graphLaplacian G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Total correlation
`\mathcal{D}(C) = \mathrm{KL}(N(0, C) \,\|\, N(0, \mathrm{diag}^*(\underline{\Sigma})))`. -/
noncomputable def totalCorrelation {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) : ℝ≥0∞ :=
  klDiv (multivariateGaussian 0 C) (multivariateGaussian 0 (blockDiagAdj S))

lemma totalCorrelation_def {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    totalCorrelation S C =
      klDiv (multivariateGaussian 0 C) (multivariateGaussian 0 (blockDiagAdj S)) := by rfl

/-- Graphical model class `\mathcal{M}(G, \underline{\Sigma})` of positive-definite covariances
matching `\underline{\Sigma}` on the diagonal whose precision matrix vanishes off the edges of
`G`. -/
def GraphicalModelClass {p d : ℕ} (G : SimpleGraph (Fin p))
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    Set (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :=
  {C | C.PosDef ∧ blockDiag C = S ∧
    ∀ i j : Fin p, i ≠ j → ¬ G.Adj i j → blockOffDiag C⁻¹ i j = 0}

lemma graphicalModelClass_def {p d : ℕ} (G : SimpleGraph (Fin p))
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    GraphicalModelClass G S = {C | C.PosDef ∧ blockDiag C = S ∧
      ∀ i j : Fin p, i ≠ j → ¬ G.Adj i j → blockOffDiag C⁻¹ i j = 0} := by rfl

@[simp]
lemma mem_graphicalModelClass_iff {p d : ℕ} {G : SimpleGraph (Fin p)}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} :
    C ∈ GraphicalModelClass G S ↔ C.PosDef ∧ blockDiag C = S ∧
      ∀ i j : Fin p, i ≠ j → ¬ G.Adj i j → blockOffDiag C⁻¹ i j = 0 := by
  rfl

/-! ### Weighted Interactions and Spectral Bands -/

/-- Space `\mathcal{W}_d` of symmetric pairwise matrix weights `\underline{w} = (w_{ij})_{i,j}`
satisfying `w_{ii} = 0` and `w_{ji} = w_{ij}^\top`. -/
@[ext]
structure WeightTuple (p d : ℕ) : Type where
  /-- Pairwise interaction weight matrix `w_{ij} \in M_d(\mathbb{R})`. -/
  val : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ
  /-- Zero self-interaction `w_{ii} = 0`. -/
  diag_zero : ∀ i, val i i = 0
  /-- Transpose symmetry `w_{ji} = w_{ij}^\top`. -/
  symm : ∀ i j, val j i = (val i j)ᵀ

namespace WeightTuple

instance (p d : ℕ) : Zero (WeightTuple p d) where
  zero := ⟨0, fun _ ↦ rfl, fun _ _ ↦ by simp⟩

instance (p d : ℕ) : Add (WeightTuple p d) where
  add h k := ⟨h.val + k.val,
    fun i ↦ by simp [h.diag_zero i, k.diag_zero i],
    fun i j ↦ by simp [h.symm i j, k.symm i j, Matrix.transpose_add]⟩

instance (p d : ℕ) : Neg (WeightTuple p d) where
  neg h := ⟨-h.val,
    fun i ↦ by simp [h.diag_zero i],
    fun i j ↦ by simp [h.symm i j, Matrix.transpose_neg]⟩

instance (p d : ℕ) : Sub (WeightTuple p d) where
  sub h k := ⟨h.val - k.val,
    fun i ↦ by simp [h.diag_zero i, k.diag_zero i],
    fun i j ↦ by simp [h.symm i j, k.symm i j, Matrix.transpose_sub]⟩

instance (p d : ℕ) : SMul ℝ (WeightTuple p d) where
  smul c h := ⟨c • h.val,
    fun i ↦ by simp [h.diag_zero i],
    fun i j ↦ by simp [h.symm i j, Matrix.transpose_smul]⟩

@[simp] lemma val_zero (p d : ℕ) (i j : Fin p) : (0 : WeightTuple p d).val i j = 0 := rfl

@[simp] lemma val_add {p d : ℕ} (h k : WeightTuple p d) (i j : Fin p) :
    (h + k).val i j = h.val i j + k.val i j := rfl

@[simp] lemma val_neg {p d : ℕ} (h : WeightTuple p d) (i j : Fin p) :
    (-h).val i j = -h.val i j := rfl

@[simp] lemma val_sub {p d : ℕ} (h k : WeightTuple p d) (i j : Fin p) :
    (h - k).val i j = h.val i j - k.val i j := rfl

@[simp] lemma val_smul {p d : ℕ} (c : ℝ) (h : WeightTuple p d) (i j : Fin p) :
    (c • h).val i j = c • h.val i j := rfl

instance (p d : ℕ) : AddCommGroup (WeightTuple p d) where
  add_assoc a b c := by ext i j x y; simp [add_assoc]
  zero_add a := by ext i j x y; simp
  add_zero a := by ext i j x y; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i j x y; simp
  add_comm a b := by ext i j x y; simp [add_comm]
  sub_eq_add_neg a b := by ext i j x y; simp [sub_eq_add_neg]

instance (p d : ℕ) : Module ℝ (WeightTuple p d) where
  one_smul a := by ext i j x y; simp
  mul_smul c₁ c₂ a := by ext i j x y; simp [mul_assoc]
  smul_zero c := by ext i j x y; simp
  smul_add c a b := by ext i j x y; simp [mul_add]
  add_smul c₁ c₂ a := by ext i j x y; simp [add_mul]
  zero_smul a := by ext i j x y; simp

end WeightTuple

/-- Inner product on `\mathcal{W}_d`:
`\langle \underline{h}, \underline{k} \rangle_{\mathcal{W}_d} =
\frac{1}{2} \sum_{i \ne j} \langle h_{ij}, k_{ij} \rangle_{\mathrm{F}}`. -/
noncomputable def weightInner {p d : ℕ} (h k : WeightTuple p d) : ℝ :=
  2⁻¹ * ∑ i : Fin p, ∑ j : Fin p, frobInner (h.val i j) (k.val i j)

lemma weightInner_def {p d : ℕ} (h k : WeightTuple p d) :
    weightInner h k = 2⁻¹ * ∑ i : Fin p, ∑ j : Fin p, frobInner (h.val i j) (k.val i j) := by
  rfl

lemma weightInner_comm {p d : ℕ} (h k : WeightTuple p d) :
    weightInner h k = weightInner k h := by
  simp only [weightInner_def, frobInner_comm]

lemma weightInner_add_left {p d : ℕ} (h₁ h₂ k : WeightTuple p d) :
    weightInner (h₁ + h₂) k = weightInner h₁ k + weightInner h₂ k := by
  simp only [weightInner_def, WeightTuple.val_add, frobInner_add_left, Finset.sum_add_distrib,
    mul_add]

lemma weightInner_smul_left {p d : ℕ} (c : ℝ) (h k : WeightTuple p d) :
    weightInner (c • h) k = c * weightInner h k := by
  simp only [weightInner_def, WeightTuple.val_smul, frobInner_smul_left, ← Finset.mul_sum]
  ring

/-- Squared norm `\|\underline{h}\|_{\mathcal{W}_d}^2 = \sum_{i < j} \|h_{ij}\|_{\mathrm{F}}^2`. -/
noncomputable def weightNormSq {p d : ℕ} (h : WeightTuple p d) : ℝ :=
  weightInner h h

lemma weightNormSq_def {p d : ℕ} (h : WeightTuple p d) :
    weightNormSq h = weightInner h h := by rfl

lemma weightNormSq_nonneg {p d : ℕ} (h : WeightTuple p d) :
    0 ≤ weightNormSq h := by
  rw [weightNormSq_def, weightInner_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ frobNormSq_nonneg (h.val i j))

lemma weightNormSq_eq_zero_iff {p d : ℕ} (h : WeightTuple p d) :
    weightNormSq h = 0 ↔ h = 0 := by
  rw [weightNormSq_def, weightInner_def, mul_eq_zero]
  simp only [inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  simp_rw [← frobNormSq_def]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ frobNormSq_nonneg (h.val i j)]
  simp only [Finset.mem_univ, forall_true_left, Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ frobNormSq_nonneg _, frobNormSq_eq_zero_iff]
  exact ⟨fun h0 ↦ by ext i j a b; simp [h0 i j], fun h0 ↦ by subst h0; simp⟩

lemma weightNormSq_eq_sum_lt {p d : ℕ} (h : WeightTuple p d) :
    weightNormSq h = ∑ i : Fin p, ∑ j : Fin p, if i < j then frobNormSq (h.val i j) else 0 := by
  rw [weightNormSq_def, weightInner_def]
  have hsplit : (∑ i : Fin p, ∑ j : Fin p, frobInner (h.val i j) (h.val i j)) =
      (∑ i : Fin p, ∑ j : Fin p, if i < j then frobNormSq (h.val i j) else 0) +
        (∑ i : Fin p, ∑ j : Fin p, if j < i then frobNormSq (h.val i j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.not_gt, sq]
    · simp [h.diag_zero i]
    · simp [hij, hij.not_gt, sq]
  have hsw : (∑ i : Fin p, ∑ j : Fin p, if j < i then frobNormSq (h.val i j) else 0) =
      ∑ i : Fin p, ∑ j : Fin p, if i < j then frobNormSq (h.val i j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte, h.symm j i, frobNormSq_transpose]
    · simp [hji]
  rw [hsplit, hsw]
  ring

/-- Norm `\|\underline{h}\|_{\mathcal{W}_d}` on pairwise matrix weights. -/
noncomputable def weightNorm {p d : ℕ} (h : WeightTuple p d) : ℝ :=
  Real.sqrt (weightNormSq h)

lemma weightNorm_def {p d : ℕ} (h : WeightTuple p d) :
    weightNorm h = Real.sqrt (weightNormSq h) := by rfl

@[simp]
lemma weightNorm_nonneg {p d : ℕ} (h : WeightTuple p d) : 0 ≤ weightNorm h :=
  Real.sqrt_nonneg _

@[simp]
lemma weightNorm_sq {p d : ℕ} (h : WeightTuple p d) : (weightNorm h) ^ 2 = weightNormSq h :=
  Real.sq_sqrt (weightNormSq_nonneg h)

noncomputable instance instNormedAddCommGroupWeightTuple (p d : ℕ) :
    NormedAddCommGroup (WeightTuple p d) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightTuple p d) _ _ _
    { inner := weightInner
      conj_inner_symm := fun h k ↦ weightInner_comm k h
      re_inner_nonneg := fun h ↦ (weightNormSq_def h) ▸ weightNormSq_nonneg h
      add_left := weightInner_add_left
      smul_left := fun h k r ↦ weightInner_smul_left r h k
      definite := fun h hh ↦ (weightNormSq_eq_zero_iff h).mp ((weightNormSq_def h).trans hh) }

noncomputable instance instInnerProductSpaceWeightTuple (p d : ℕ) :
    InnerProductSpace ℝ (WeightTuple p d) :=
  InnerProductSpace.ofCore
    ({ inner := weightInner
       conj_inner_symm := fun h k ↦ weightInner_comm k h
       re_inner_nonneg := fun h ↦ (weightNormSq_def h) ▸ weightNormSq_nonneg h
       add_left := weightInner_add_left
       smul_left := fun h k r ↦ weightInner_smul_left r h k
       definite := fun h hh ↦ (weightNormSq_eq_zero_iff h).mp ((weightNormSq_def h).trans hh) } :
      InnerProductSpace.Core ℝ (WeightTuple p d)).toCore

instance instModuleFiniteWeightTuple (p d : ℕ) : Module.Finite ℝ (WeightTuple p d) :=
  Module.Finite.of_injective
    ({ toFun := WeightTuple.val
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : WeightTuple p d →ₗ[ℝ]
        (Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ))
    fun _ _ h ↦ WeightTuple.ext h

noncomputable instance instCompleteSpaceWeightTuple (p d : ℕ) : CompleteSpace (WeightTuple p d) :=
  FiniteDimensional.completeSpace ℝ (WeightTuple p d)

@[simp]
lemma WeightTuple.inner_eq_weightInner {p d : ℕ} (h k : WeightTuple p d) :
    @inner ℝ (WeightTuple p d) _ h k = weightInner h k := by rfl

@[simp]
lemma WeightTuple.norm_eq_weightNorm {p d : ℕ} (h : WeightTuple p d) :
    ‖h‖ = weightNorm h := by rfl

/-- Default graph weights `\mathbf{1}_E \otimes I_d \in \mathcal{W}_d`. -/
def defaultGraphWeights {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ) :
    WeightTuple p d where
  val i j := if G.Adj i j then (1 : Matrix (Fin d) (Fin d) ℝ) else 0
  diag_zero i := by simp
  symm i j := by
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := (G.adj_comm i j).mp hij
      simp [hij, hji]
    · have hji : ¬ G.Adj j i := fun h ↦ hij ((G.adj_comm j i).mp h)
      simp [hij, hji]

lemma defaultGraphWeights_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ) :
    defaultGraphWeights G d =
      { val := fun i j ↦ if G.Adj i j then (1 : Matrix (Fin d) (Fin d) ℝ) else 0
        diag_zero := fun i ↦ by simp
        symm := fun i j ↦ by
          by_cases hij : G.Adj i j
          · simp [hij, (G.adj_comm i j).mp hij]
          · simp [hij, show ¬ G.Adj j i from fun h ↦ hij ((G.adj_comm j i).mp h)] } := by rfl

@[simp]
lemma defaultGraphWeights_val {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ)
    (i j : Fin p) :
    (defaultGraphWeights G d).val i j =
      if G.Adj i j then (1 : Matrix (Fin d) (Fin d) ℝ) else 0 := by
  rfl

/-- Weighted graph Laplacian `L_{\underline{w}} \in S_{dp}(\mathbb{R})` with off-diagonal blocks
`-w_{ij}` and diagonal blocks `\sum_{j \ne i} \mathrm{sym}(w_{ij})`. -/
noncomputable def weightedLaplacian {p d : ℕ} (w : WeightTuple p d) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i = j then
      (∑ k : Fin p, 2⁻¹ * (w.val i k a b + w.val i k b a))
    else
      -(w.val i j a b)

lemma weightedLaplacian_def {p d : ℕ} (w : WeightTuple p d) :
    weightedLaplacian w = Matrix.of fun (i, a) (j, b) ↦
      if i = j then
        (∑ k : Fin p, 2⁻¹ * (w.val i k a b + w.val i k b a))
      else
        -(w.val i j a b) := by rfl

@[simp]
lemma weightedLaplacian_apply {p d : ℕ} (w : WeightTuple p d) (i j : Fin p) (a b : Fin d) :
    weightedLaplacian w (i, a) (j, b) =
      if i = j then (∑ k : Fin p, 2⁻¹ * (w.val i k a b + w.val i k b a)) else -(w.val i j a b) := by
  rfl

@[simp]
lemma weightedLaplacian_zero {p d : ℕ} :
    weightedLaplacian (0 : WeightTuple p d) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

@[simp]
lemma weightedLaplacian_add {p d : ℕ} (w₁ w₂ : WeightTuple p d) :
    weightedLaplacian (w₁ + w₂) = weightedLaplacian w₁ + weightedLaplacian w₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, weightedLaplacian_apply, WeightTuple.val_add]
  split_ifs
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · ring

@[simp]
lemma weightedLaplacian_neg {p d : ℕ} (w : WeightTuple p d) :
    weightedLaplacian (-w) = -weightedLaplacian w := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, weightedLaplacian_apply, WeightTuple.val_neg]
  split_ifs
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · ring

@[simp]
lemma weightedLaplacian_sub {p d : ℕ} (w₁ w₂ : WeightTuple p d) :
    weightedLaplacian (w₁ - w₂) = weightedLaplacian w₁ - weightedLaplacian w₂ := by
  rw [sub_eq_add_neg, weightedLaplacian_add, weightedLaplacian_neg, ← sub_eq_add_neg]

@[simp]
lemma weightedLaplacian_smul {p d : ℕ} (c : ℝ) (w : WeightTuple p d) :
    weightedLaplacian (c • w) = c • weightedLaplacian w := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, smul_eq_mul, weightedLaplacian_apply, WeightTuple.val_smul]
  split_ifs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · ring

lemma blockOffDiag_weightedLaplacian_of_ne {p d : ℕ} (w : WeightTuple p d)
    {i j : Fin p} (hij : i ≠ j) :
    blockOffDiag (weightedLaplacian w) i j = -(w.val i j) := by
  ext a b
  simp [hij]

/-- Convex spectral-band set `\mathcal{K}(\sigma_{\min}^2, \sigma_{\max}^2)` of matrix tuples
satisfying `\sigma_{\min}^2 I_d \preceq \Sigma_i \preceq \sigma_{\max}^2 I_d` for all `i`. -/
def SpectralBandSet (p d : ℕ) (σMinSq σMaxSq : ℝ) :
    Set (Fin p → Matrix (Fin d) (Fin d) ℝ) :=
  {S | ∀ i : Fin p, (S i).IsSymm ∧
    (S i - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - S i).PosSemidef}

lemma spectralBandSet_def (p d : ℕ) (σMinSq σMaxSq : ℝ) :
    SpectralBandSet p d σMinSq σMaxSq =
      {S | ∀ i : Fin p, (S i).IsSymm ∧
        (S i - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - S i).PosSemidef} := by rfl

@[simp]
lemma mem_spectralBandSet_iff {p d : ℕ} {σMinSq σMaxSq : ℝ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} :
    S ∈ SpectralBandSet p d σMinSq σMaxSq ↔
      ∀ i : Fin p, (S i).IsSymm ∧
        (S i - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) - S i).PosSemidef := by
  rfl

end

end Papers.arxiv_2610_40070
