module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Ryszard Smarzewski,
   "Efficient tensor bases for pairwise comparisons", arXiv:2608.25923 (v1),
   https://arxiv.org/abs/2608.25923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Reciprocal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tensor Algebra of Pairwise Comparison, Consistent, and Skew-Symmetric Matrices

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
tensor notation, Hadamard matrix algebra, multiplicative pairwise comparison (PC) group
$\mathcal{M}_n$, consistent subgroup $\mathcal{C}_n$, skew-symmetric additive group
$\mathcal{S}_n$, additively consistent subspace $\mathcal{A}_n$, and entrywise logarithmic and
exponential group isomorphisms from Section 3 (and subspace definitions from Section 5) of
Konrad Kułakowski and Ryszard Smarzewski, *"Efficient tensor bases for pairwise comparisons"*,
`arXiv:2608.25923v1` (2026).

All matrix constructions are built on canonical `Mathlib` and `PaperLib` carriers:
`Matrix.vecMulVec`, `Matrix.hadamard`, `Matrix.ratioMatrix`, `Matrix.IsPositiveReciprocal`,
`Matrix.IsMultiplicativelyConsistent`, and `skewAdjoint`.

## Main declarations

- Tensor and Hadamard operations: `onesVec`, `tensorProd`, `tensorSum`, `tensorQuot`, `tensorDiff`,
  `hadamardMul`, `hadamardDiv`, `hadamardInv`, `vecHadamardInv`, `vecHadamardDiv`,
  `tensorProd_mulVec`, `tensorSum_mulVec`, `tensorQuot_eq_tensorProd_vecHadamardInv`,
  `tensorDiff_eq_tensorSum_neg`.
- Matrix classes and group closures: `IsPosVec`, `IsPosMatrix`, `IsPCMatrix`, `IsConsistentMatrix`,
  `isConsistentMatrix_iff_ordered_triples`, `isConsistentMatrix_iff_exists_tensorQuot`,
  `exists_pos_smul_eq_of_tensorQuot_eq`, `priority_eq_mul_last`, `IsSkewSymmMatrix`,
  `IsAddConsistentMatrix`, `isAddConsistentMatrix_iff_ordered_triples`,
  `isAddConsistentMatrix_iff_exists_tensorDiff`, `exists_add_const_eq_of_tensorDiff_eq`,
  `addPriority_eq_add_last`.
- Submodules and dimension of $\mathcal{S}_n$: `skewSymmSubmodule`, `addConsistentSubmodule`,
  `finrank_skewSymmSubmodule`.
- Entrywise logarithm and exponential isomorphisms: `matrixLog`, `matrixExp`,
  `matrixLog_matrixExp`, `matrixExp_matrixLog`, `matrixLog_hadamardMul`, `matrixExp_add`,
  `isSkewSymmMatrix_matrixLog_iff`, `isPCMatrix_matrixExp_iff`,
  `isAddConsistentMatrix_matrixLog_iff`, `isConsistentMatrix_matrixExp_iff`,
  `matrixExp_tensorDiff`, `matrixLog_tensorQuot`.

## Source correspondence

Corresponds to `smarzewski_tensor_art_v1.1_arxiv.tex`:
- Section 3, Equations (1)–(6):
  all tensor operations, matrix classes, ordered-triple characterizations, priority vector
  uniqueness, and entrywise $\ln$/$\exp$ group isomorphisms.
- Section 5 (`\label{sec:Characterization-of-additive}`, lines 809–817): `skewSymmSubmodule`,
  `addConsistentSubmodule`, and `finrank_skewSymmSubmodule`
  ($\dim_{\mathbb{R}} \mathcal{S}_n = \frac{1}{2} n(n - 1)$).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_25923

/-! ### Section 1: Tensor Notation and Hadamard Algebra -/

/-- The all-ones vector $e = (1, \dots, 1)^T \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Unfolded definition of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- The outer tensor product $x \otimes y = x y^T = [x_i y_j]$, backed by `Matrix.vecMulVec`. -/
def tensorProd {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec x y

/-- Unfolded definition of `tensorProd`. -/
theorem tensorProd_def {n : ℕ} (x y : Fin n → ℝ) :
    tensorProd x y = Matrix.vecMulVec x y := by rfl

/-- Entrywise evaluation of `tensorProd`. -/
@[simp, grind =] theorem tensorProd_apply {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    tensorProd x y i j = x i * y j := by rfl

/-- The tensor sum $x \oplus y = [x_i + y_j]$ of two vectors in $\mathbb{R}^n$. -/
def tensorSum {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i + y j

/-- Unfolded definition of `tensorSum`. -/
theorem tensorSum_def {n : ℕ} (x y : Fin n → ℝ) :
    tensorSum x y = Matrix.of fun i j ↦ x i + y j := by rfl

/-- Entrywise evaluation of `tensorSum`. -/
@[simp, grind =] theorem tensorSum_apply {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    tensorSum x y i j = x i + y j := by rfl

/-- The tensor quotient $x \oslash x = [x_i / x_j]$, backed by `Matrix.ratioMatrix`. -/
noncomputable def tensorQuot {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.ratioMatrix x

/-- Unfolded definition of `tensorQuot`. -/
theorem tensorQuot_def {n : ℕ} (x : Fin n → ℝ) : tensorQuot x = Matrix.ratioMatrix x := by rfl

/-- Entrywise evaluation of `tensorQuot`. -/
@[simp, grind =] theorem tensorQuot_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    tensorQuot x i j = x i / x j := by rfl

/-- Scaling a priority vector $x$ by a nonzero scalar $c$ leaves $x \oslash x$ unchanged. -/
theorem tensorQuot_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    tensorQuot (c • x) = tensorQuot x := by
  rw [tensorQuot_def, tensorQuot_def]
  exact Matrix.ratioMatrix_smul hc x

/-- The tensor difference $y \ominus y = [y_i - y_j]$ associated with an additive priority vector
$y \in \mathbb{R}^n$. -/
def tensorDiff {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ y i - y j

/-- Unfolded definition of `tensorDiff`. -/
theorem tensorDiff_def {n : ℕ} (y : Fin n → ℝ) :
    tensorDiff y = Matrix.of fun i j ↦ y i - y j := by rfl

/-- Entrywise evaluation of `tensorDiff`. -/
@[simp, grind =] theorem tensorDiff_apply {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    tensorDiff y i j = y i - y j := by rfl

/-- The Hadamard (entrywise) product $M \cdot N = [m_{ij} n_{ij}]$, backed by `Matrix.hadamard`. -/
def hadamardMul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.hadamard M N

/-- Unfolded definition of `hadamardMul`. -/
theorem hadamardMul_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    hadamardMul M N = Matrix.hadamard M N := by rfl

/-- Entrywise evaluation of `hadamardMul`. -/
@[simp, grind =] theorem hadamardMul_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    hadamardMul M N i j = M i j * N i j := by rfl

/-- The Hadamard (entrywise) quotient $[m_{ij} / n_{ij}]$ of two $n \times n$ real matrices. -/
noncomputable def hadamardDiv {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M i j / N i j

/-- Unfolded definition of `hadamardDiv`. -/
theorem hadamardDiv_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    hadamardDiv M N = Matrix.of fun i j ↦ M i j / N i j := by rfl

/-- Entrywise evaluation of `hadamardDiv`. -/
@[simp, grind =] theorem hadamardDiv_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    hadamardDiv M N i j = M i j / N i j := by rfl

/-- The Hadamard (entrywise) inverse $[m_{ij}^{-1}]$ of an $n \times n$ real matrix. -/
noncomputable def hadamardInv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (M i j)⁻¹

/-- Unfolded definition of `hadamardInv`. -/
theorem hadamardInv_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    hadamardInv M = Matrix.of fun i j ↦ (M i j)⁻¹ := by rfl

/-- Entrywise evaluation of `hadamardInv`. -/
@[simp, grind =] theorem hadamardInv_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hadamardInv M i j = (M i j)⁻¹ := by rfl

/-- The entrywise reciprocal vector $x^{-1} = (x_1^{-1}, \dots, x_n^{-1})^T$. -/
noncomputable def vecHadamardInv {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (x i)⁻¹

/-- Unfolded definition of `vecHadamardInv`. -/
theorem vecHadamardInv_def {n : ℕ} (x : Fin n → ℝ) :
    vecHadamardInv x = fun i ↦ (x i)⁻¹ := by rfl

/-- Coordinate evaluation of `vecHadamardInv`. -/
@[simp, grind =] theorem vecHadamardInv_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    vecHadamardInv x i = (x i)⁻¹ := by rfl

/-- The entrywise quotient vector $x / y = (x_1 / y_1, \dots, x_n / y_n)^T$. -/
noncomputable def vecHadamardDiv {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i ↦ x i / y i

/-- Unfolded definition of `vecHadamardDiv`. -/
theorem vecHadamardDiv_def {n : ℕ} (x y : Fin n → ℝ) :
    vecHadamardDiv x y = fun i ↦ x i / y i := by rfl

/-- Coordinate evaluation of `vecHadamardDiv`. -/
@[simp, grind =] theorem vecHadamardDiv_apply {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    vecHadamardDiv x y i = x i / y i := by rfl

/-- Endomorphism action of a tensor product: $(x \otimes y)(z) = \langle z, y \rangle x$. -/
theorem tensorProd_mulVec {n : ℕ} (x y z : Fin n → ℝ) :
    (tensorProd x y) *ᵥ z = (z ⬝ᵥ y) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, tensorProd_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Endomorphism action of a tensor sum:
$(x \oplus y)(z) = \langle z, e \rangle x + \langle z, y \rangle e$. -/
theorem tensorSum_mulVec {n : ℕ} (x y z : Fin n → ℝ) :
    (tensorSum x y) *ᵥ z = (z ⬝ᵥ onesVec n) • x + (z ⬝ᵥ y) • onesVec n := by
  ext i
  simp only [Matrix.mulVec, dotProduct, tensorSum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, onesVec_apply, mul_one, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The tensor quotient $x \oslash x$ equals the tensor product $x \otimes x^{-1}$. -/
theorem tensorQuot_eq_tensorProd_vecHadamardInv {n : ℕ} (x : Fin n → ℝ) :
    tensorQuot x = tensorProd x (vecHadamardInv x) := by
  ext i j
  simp only [tensorQuot_apply, tensorProd_apply, vecHadamardInv_apply, div_eq_mul_inv]

/-- The tensor difference $y \ominus y$ equals the tensor sum $y \oplus (-y)$. -/
theorem tensorDiff_eq_tensorSum_neg {n : ℕ} (y : Fin n → ℝ) :
    tensorDiff y = tensorSum y (-y) := by
  ext i j
  simp only [tensorDiff_apply, tensorSum_apply, Pi.neg_apply, sub_eq_add_neg]

/-! ### Section 2: Positive, PC, Consistent, Skew-Symmetric, and Additively Consistent Matrices -/

/-- A vector $x \in \mathbb{R}^n$ is strictly positive if $x_i > 0$ for all $i$. -/
def IsPosVec {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, 0 < x i

/-- Unfolded definition of `IsPosVec`. -/
theorem isPosVec_def {n : ℕ} (x : Fin n → ℝ) : IsPosVec x ↔ ∀ i, 0 < x i := Iff.rfl

/-- Characterization of `IsPosVec`. -/
@[simp, grind =] theorem isPosVec_iff {n : ℕ} {x : Fin n → ℝ} :
    IsPosVec x ↔ ∀ i, 0 < x i := Iff.rfl

/-- The all-ones vector $e \in \mathbb{R}^n$ is strictly positive. -/
theorem isPosVec_onesVec (n : ℕ) : IsPosVec (onesVec n) := fun _ ↦ zero_lt_one

/-- An $n \times n$ real matrix $M$ is strictly positive if $m_{ij} > 0$ for all $i, j$. -/
def IsPosMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, 0 < M i j

/-- Unfolded definition of `IsPosMatrix`. -/
theorem isPosMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsPosMatrix M ↔ ∀ i j, 0 < M i j := Iff.rfl

/-- Characterization of `IsPosMatrix`. -/
@[simp, grind =] theorem isPosMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsPosMatrix M ↔ ∀ i j, 0 < M i j := Iff.rfl

/-- An $n \times n$ real matrix $M$ belongs to the pairwise comparison (PC) matrix group
$\mathcal{M}_n$ if it is positive reciprocal ($m_{ij} > 0$ and $m_{ji} = m_{ij}^{-1}$), backed by
`Matrix.IsPositiveReciprocal`. -/
def IsPCMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop := M.IsPositiveReciprocal

/-- Unfolded definition of `IsPCMatrix`. -/
theorem isPCMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsPCMatrix M ↔ M.IsPositiveReciprocal := Iff.rfl

/-- Characterization of `IsPCMatrix`. -/
@[simp, grind =] theorem isPCMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsPCMatrix M ↔ M.IsPositiveReciprocal := Iff.rfl

/-- Every PC matrix is strictly positive. -/
theorem IsPCMatrix.isPosMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPCMatrix M) :
    IsPosMatrix M := fun i j ↦ hM.pos i j

/-- An $n \times n$ real matrix $C$ belongs to the consistent matrix group $\mathcal{C}_n$ if it is
multiplicatively consistent ($c_{ij} > 0$ and $c_{ik} = c_{ij} c_{jk}$ for all $i, j, k$), backed
by `Matrix.IsMultiplicativelyConsistent`. -/
def IsConsistentMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.IsMultiplicativelyConsistent

/-- Unfolded definition of `IsConsistentMatrix`. -/
theorem isConsistentMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsConsistentMatrix C ↔ C.IsMultiplicativelyConsistent := Iff.rfl

/-- Characterization of `IsConsistentMatrix`. -/
@[simp, grind =] theorem isConsistentMatrix_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsConsistentMatrix C ↔ C.IsMultiplicativelyConsistent := Iff.rfl

/-- Every consistent matrix is a PC matrix. -/
theorem IsConsistentMatrix.isPCMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsConsistentMatrix C) : IsPCMatrix C := hC.isPositiveReciprocal

/-- Every consistent matrix is strictly positive. -/
theorem IsConsistentMatrix.isPosMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsConsistentMatrix C) : IsPosMatrix C := hC.isPCMatrix.isPosMatrix

/-- For a PC matrix $C \in \mathcal{M}_n$, multiplicative consistency holds for all triples if and
only if it holds for all strictly ordered index triples $i < k < j$. -/
theorem isConsistentMatrix_iff_ordered_triples {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hPC : IsPCMatrix C) :
    IsConsistentMatrix C ↔ ∀ i k j : Fin n, i < k → k < j → C i j = C i k * C k j := by
  refine ⟨fun h i k j _ _ ↦ h.2 i k j, fun hord ↦ ⟨hPC.pos, fun i k j ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · let z : Fin n := ⟨0, hn⟩
    have hz_le (a : Fin n) : z ≤ a := Nat.zero_le a.1
    have hrel (a b : Fin n) : C a b = C a z * C z b := by
      rcases eq_or_lt_of_le (hz_le a) with rfl | ha
      · rw [hPC.diag_eq_one z, one_mul]
      · rcases eq_or_lt_of_le (hz_le b) with rfl | hb
        · rw [hPC.diag_eq_one z, mul_one]
        · rcases lt_trichotomy a b with hab | rfl | hba
          · have h1 := hord z a b ha hab
            calc C a b = C a z * (C z a * C a b) := by
                  rw [← mul_assoc, hPC.mul_swap_eq_one a z, one_mul]
              _ = C a z * C z b := by rw [← h1]
          · rw [hPC.diag_eq_one a, hPC.mul_swap_eq_one a z]
          · have h1 := hord z b a hb hba
            have h2 : C b a = C b z * C z a := by
              calc C b a = C b z * (C z b * C b a) := by
                    rw [← mul_assoc, hPC.mul_swap_eq_one b z, one_mul]
                _ = C b z * C z a := by rw [← h1]
            rw [(hPC b a).2, h2, mul_inv_rev, (hPC.inv_eq_swap b z), (hPC.inv_eq_swap z a)]
    rw [hrel i j, hrel i k, hrel k j]
    calc C i z * C z j = C i z * (C z k * C k z) * C z j := by
          rw [hPC.mul_swap_eq_one z k, mul_one]
      _ = (C i z * C z k) * (C k z * C z j) := by ring

/-- The identity matrix $e \oslash e$ for the Hadamard product is a PC matrix. -/
theorem isPCMatrix_tensorQuot_onesVec (n : ℕ) : IsPCMatrix (tensorQuot (onesVec n)) :=
  Matrix.isPositiveReciprocal_of_ratio (isPosVec_onesVec n)

/-- The identity matrix $e \oslash e$ for the Hadamard product is consistent. -/
theorem isConsistentMatrix_tensorQuot_onesVec (n : ℕ) :
    IsConsistentMatrix (tensorQuot (onesVec n)) :=
  Matrix.isMultiplicativelyConsistent_ratioMatrix (isPosVec_onesVec n)

/-- Commutativity of the Hadamard product. -/
theorem hadamardMul_comm {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    hadamardMul M N = hadamardMul N M := by
  rw [hadamardMul_def, hadamardMul_def]
  exact Matrix.hadamard_comm M N

/-- Associativity of the Hadamard product. -/
theorem hadamardMul_assoc {n : ℕ} (L M N : Matrix (Fin n) (Fin n) ℝ) :
    hadamardMul (hadamardMul L M) N = hadamardMul L (hadamardMul M N) := by
  simp only [hadamardMul_def]
  exact Matrix.hadamard_assoc L M N

/-- Right identity law for the Hadamard product with $e \oslash e$. -/
@[simp] theorem hadamardMul_tensorQuot_onesVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    hadamardMul M (tensorQuot (onesVec n)) = M := by ext i j; simp

/-- Left identity law for the Hadamard product with $e \oslash e$. -/
@[simp] theorem tensorQuot_onesVec_hadamardMul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    hadamardMul (tensorQuot (onesVec n)) M = M := by ext i j; simp

/-- A positive matrix multiplied entrywise by its Hadamard inverse equals $e \oslash e$. -/
theorem hadamardMul_hadamardInv_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    hadamardMul M (hadamardInv M) = tensorQuot (onesVec n) := by
  ext i j
  simp only [hadamardMul_apply, hadamardInv_apply, tensorQuot_apply, onesVec_apply, div_one]
  exact mul_inv_cancel₀ (hM i j).ne'

/-- The Hadamard quotient equals the Hadamard product with the Hadamard inverse. -/
theorem hadamardDiv_eq_hadamardMul_hadamardInv {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    hadamardDiv M N = hadamardMul M (hadamardInv N) := by ext i j; simp [div_eq_mul_inv]

/-- The group $\mathcal{M}_n$ of PC matrices is closed under the Hadamard product. -/
theorem IsPCMatrix.hadamardMul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPCMatrix M) (hN : IsPCMatrix N) : IsPCMatrix (hadamardMul M N) := by
  intro i j; refine ⟨mul_pos (hM.pos i j) (hN.pos i j), ?_⟩
  simp only [hadamardMul_apply, (hM i j).2, (hN i j).2, mul_inv]

/-- The group $\mathcal{M}_n$ of PC matrices is closed under the Hadamard inverse. -/
theorem IsPCMatrix.hadamardInv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPCMatrix M) : IsPCMatrix (hadamardInv M) := by
  intro i j; refine ⟨inv_pos.mpr (hM.pos i j), ?_⟩; simp only [hadamardInv_apply, (hM i j).2]

/-- The group $\mathcal{M}_n$ of PC matrices is closed under the Hadamard quotient. -/
theorem IsPCMatrix.hadamardDiv {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPCMatrix M) (hN : IsPCMatrix N) : IsPCMatrix (hadamardDiv M N) := by
  rw [hadamardDiv_eq_hadamardMul_hadamardInv]; exact hM.hadamardMul hN.hadamardInv

/-- The subgroup $\mathcal{C}_n$ of consistent matrices is closed under the Hadamard product. -/
theorem IsConsistentMatrix.hadamardMul {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsConsistentMatrix C) (hD : IsConsistentMatrix D) :
    IsConsistentMatrix (hadamardMul C D) := by
  refine ⟨fun i j ↦ mul_pos (hC.pos i j) (hD.pos i j), fun i j k ↦ ?_⟩
  simp only [hadamardMul_apply, hC.2 i j k, hD.2 i j k]; ring

/-- The subgroup $\mathcal{C}_n$ of consistent matrices is closed under the Hadamard inverse. -/
theorem IsConsistentMatrix.hadamardInv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsConsistentMatrix C) : IsConsistentMatrix (hadamardInv C) := by
  refine ⟨fun i j ↦ inv_pos.mpr (hC.pos i j), fun i j k ↦ ?_⟩
  simp only [hadamardInv_apply, hC.2 i j k, mul_inv]

/-- The subgroup $\mathcal{C}_n$ of consistent matrices is closed under the Hadamard quotient. -/
theorem IsConsistentMatrix.hadamardDiv {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsConsistentMatrix C) (hD : IsConsistentMatrix D) :
    IsConsistentMatrix (hadamardDiv C D) := by
  rw [hadamardDiv_eq_hadamardMul_hadamardInv]; exact hC.hadamardMul hD.hadamardInv

/-- The tensor quotient $x \oslash x$ of any strictly positive vector $x$ is consistent. -/
theorem isConsistentMatrix_tensorQuot {n : ℕ} {x : Fin n → ℝ} (hx : IsPosVec x) :
    IsConsistentMatrix (tensorQuot x) :=
  Matrix.isMultiplicativelyConsistent_ratioMatrix hx

/-- A matrix $C$ is consistent if and only if $C = x \oslash x$ for some strictly positive priority
vector $x \in \mathbb{R}^n$. -/
theorem isConsistentMatrix_iff_exists_tensorQuot {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsConsistentMatrix C ↔ ∃ x : Fin n → ℝ, IsPosVec x ∧ C = tensorQuot x :=
  Matrix.isMultiplicativelyConsistent_iff_exists_ratioMatrix

/-- Two strictly positive priority vectors define the same consistent matrix $x \oslash x$ only if
one is a positive scalar multiple of the other. -/
theorem exists_pos_smul_eq_of_tensorQuot_eq {n : ℕ} {x x' : Fin n → ℝ}
    (hx : IsPosVec x) (hx' : IsPosVec x') (h : tensorQuot x = tensorQuot x') :
    ∃ c : ℝ, 0 < c ∧ ∀ i, x' i = c * x i :=
  Matrix.exists_pos_smul_eq_of_ratioMatrix_eq hx hx' h

/-- If $C = x \oslash x$ for a positive priority vector $x$ with $x_n = \alpha$, then
$x_i = \alpha c_{in}$ for all $i$. -/
theorem priority_eq_mul_last {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {x : Fin (m + 1) → ℝ} {α : ℝ} (hpos : IsPosVec x) (hC : C = tensorQuot x)
    (hlast : x (Fin.last m) = α) (i : Fin (m + 1)) :
    x i = α * C i (Fin.last m) := by
  have hne : x (Fin.last m) ≠ 0 := (hpos (Fin.last m)).ne'
  rw [hC, tensorQuot_apply, ← hlast, mul_div_cancel₀ _ hne]

/-- An $n \times n$ real matrix $S$ belongs to the skew-symmetric additive group $\mathcal{S}_n$
if $S \in \mathrm{skewAdjoint}(\mathbb{R}^{n \times n})$, i.e., $s_{ij} = -s_{ji}$ for all
$i, j$. -/
def IsSkewSymmMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ)

/-- Unfolded definition of `IsSkewSymmMatrix`. -/
theorem isSkewSymmMatrix_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmMatrix S ↔ S ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := Iff.rfl

/-- Entrywise characterization of `IsSkewSymmMatrix`: $S \in \mathcal{S}_n \iff
\forall i, j,\; s_{ij} = -s_{ji}$. -/
@[simp, grind =] theorem isSkewSymmMatrix_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsSkewSymmMatrix S ↔ ∀ i j, S i j = -S j i := by
  rw [isSkewSymmMatrix_def, skewAdjoint.mem_iff]
  constructor
  · intro h i j
    have hji := congr_fun (congr_fun h j) i
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hji
  · intro h
    ext i j
    simp [h j i]

/-- Transpose characterization of `IsSkewSymmMatrix`: $S \in \mathcal{S}_n \iff S^T = -S$. -/
theorem isSkewSymmMatrix_iff_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsSkewSymmMatrix S ↔ Sᵀ = -S := by
  rw [isSkewSymmMatrix_iff]
  constructor
  · intro h; ext i j; simp [h j i]
  · intro h i j; have hij := congr_fun (congr_fun h j) i; simpa using hij

/-- Every diagonal entry of a skew-symmetric matrix is zero. -/
theorem IsSkewSymmMatrix.diag_eq_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix S) (i : Fin n) : S i i = 0 := by
  have h := isSkewSymmMatrix_iff.mp hS i i
  linarith

/-- The zero matrix is skew-symmetric. -/
theorem isSkewSymmMatrix_zero (n : ℕ) : IsSkewSymmMatrix (0 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isSkewSymmMatrix_iff]; intro i j; simp

/-- The sum of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymmMatrix.add {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix S) (hT : IsSkewSymmMatrix T) : IsSkewSymmMatrix (S + T) := by
  rw [isSkewSymmMatrix_iff] at hS hT ⊢
  intro i j; simp only [Matrix.add_apply, hS i j, hT i j]; ring

/-- The negation of a skew-symmetric matrix is skew-symmetric. -/
theorem IsSkewSymmMatrix.neg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix S) : IsSkewSymmMatrix (-S) := by
  rw [isSkewSymmMatrix_iff] at hS ⊢
  intro i j; simp only [Matrix.neg_apply, hS i j]

/-- The difference of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymmMatrix.sub {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix S) (hT : IsSkewSymmMatrix T) : IsSkewSymmMatrix (S - T) := by
  rw [isSkewSymmMatrix_iff] at hS hT ⊢
  intro i j; simp only [Matrix.sub_apply, hS i j, hT i j]; ring

/-- Scalar multiplication preserves skew-symmetry. -/
theorem IsSkewSymmMatrix.smul {n : ℕ} (c : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix S) : IsSkewSymmMatrix (c • S) := by
  rw [isSkewSymmMatrix_iff] at hS ⊢
  intro i j; simp only [Matrix.smul_apply, smul_eq_mul, hS i j]; ring

/-- An $n \times n$ real matrix $A$ belongs to the additively consistent subgroup $\mathcal{A}_n$
if it is skew-symmetric and satisfies $a_{ij} = a_{ik} + a_{kj}$ for all $i, j, k$. -/
def IsAddConsistentMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSkewSymmMatrix A ∧ ∀ i j k, A i j = A i k + A k j

/-- Unfolded definition of `IsAddConsistentMatrix`. -/
theorem isAddConsistentMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAddConsistentMatrix A ↔ IsSkewSymmMatrix A ∧ ∀ i j k, A i j = A i k + A k j := Iff.rfl

/-- Characterization of `IsAddConsistentMatrix`. -/
@[simp, grind =] theorem isAddConsistentMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsAddConsistentMatrix A ↔ IsSkewSymmMatrix A ∧ ∀ i j k, A i j = A i k + A k j := Iff.rfl

/-- Every additively consistent matrix is skew-symmetric. -/
theorem IsAddConsistentMatrix.isSkewSymmMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAddConsistentMatrix A) : IsSkewSymmMatrix A := hA.1

/-- The zero matrix is additively consistent. -/
theorem isAddConsistentMatrix_zero (n : ℕ) :
    IsAddConsistentMatrix (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨isSkewSymmMatrix_zero n, fun _ _ _ ↦ by simp⟩

/-- The sum of two additively consistent matrices is additively consistent. -/
theorem IsAddConsistentMatrix.add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAddConsistentMatrix A) (hB : IsAddConsistentMatrix B) :
    IsAddConsistentMatrix (A + B) := by
  refine ⟨hA.1.add hB.1, fun i j k ↦ ?_⟩
  simp only [Matrix.add_apply, hA.2 i j k, hB.2 i j k]; ring

/-- The negation of an additively consistent matrix is additively consistent. -/
theorem IsAddConsistentMatrix.neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAddConsistentMatrix A) : IsAddConsistentMatrix (-A) := by
  refine ⟨hA.1.neg, fun i j k ↦ ?_⟩
  simp only [Matrix.neg_apply, hA.2 i j k]; ring

/-- The difference of two additively consistent matrices is additively consistent. -/
theorem IsAddConsistentMatrix.sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAddConsistentMatrix A) (hB : IsAddConsistentMatrix B) :
    IsAddConsistentMatrix (A - B) := by
  refine ⟨hA.1.sub hB.1, fun i j k ↦ ?_⟩
  simp only [Matrix.sub_apply, hA.2 i j k, hB.2 i j k]; ring

/-- Scalar multiplication preserves additive consistency. -/
theorem IsAddConsistentMatrix.smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAddConsistentMatrix A) : IsAddConsistentMatrix (c • A) := by
  refine ⟨hA.1.smul c, fun i j k ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hA.2 i j k]; ring

/-- For a skew-symmetric matrix $A \in \mathcal{S}_n$, additive consistency holds for all triples if
and only if it holds for all strictly ordered index triples $i < k < j$. -/
theorem isAddConsistentMatrix_iff_ordered_triples {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix A) :
    IsAddConsistentMatrix A ↔ ∀ i k j : Fin n, i < k → k < j → A i j = A i k + A k j := by
  refine ⟨fun h i k j _ _ ↦ h.2 i j k, fun hord ↦ ⟨hS, fun i j k ↦ ?_⟩⟩
  have hS' := isSkewSymmMatrix_iff.mp hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · let z : Fin n := ⟨0, hn⟩
    have hz_le (a : Fin n) : z ≤ a := Nat.zero_le a.1
    have hrel (a b : Fin n) : A a b = A a z + A z b := by
      rcases eq_or_lt_of_le (hz_le a) with rfl | ha
      · rw [hS.diag_eq_zero z, zero_add]
      · rcases eq_or_lt_of_le (hz_le b) with rfl | hb
        · rw [hS.diag_eq_zero z, add_zero]
        · rcases lt_trichotomy a b with hab | rfl | hba
          · have h1 := hord z a b ha hab; have h2 := hS' a z; linarith
          · have h1 := hS.diag_eq_zero a; have h2 := hS' a z; linarith
          · have h1 := hord z b a hb hba; have h2 := hS' a b; have h3 := hS' a z; linarith
    have h_ij := hrel i j; have h_ik := hrel i k; have h_kj := hrel k j; have h_kz := hS' k z
    linarith

/-- Every tensor difference $y \ominus y$ is additively consistent. -/
theorem isAddConsistentMatrix_tensorDiff {n : ℕ} (y : Fin n → ℝ) :
    IsAddConsistentMatrix (tensorDiff y) := by
  refine ⟨isSkewSymmMatrix_iff.mpr fun i j ↦ ?_, fun i j k ↦ ?_⟩ <;>
    simp only [tensorDiff_apply] <;> ring

/-- A matrix $A$ is additively consistent if and only if $A = y \ominus y$ for some additive
priority vector $y \in \mathbb{R}^n$. -/
theorem isAddConsistentMatrix_iff_exists_tensorDiff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsAddConsistentMatrix A ↔ ∃ y : Fin n → ℝ, A = tensorDiff y := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, by ext i; exact Fin.elim0 i⟩
    · let z : Fin n := ⟨0, hn⟩
      refine ⟨fun i ↦ A i z, ?_⟩
      have hS := isSkewSymmMatrix_iff.mp hA.1
      ext i j; rw [tensorDiff_apply, hA.2 i j z, hS z j, sub_eq_add_neg]
  · rintro ⟨y, rfl⟩; exact isAddConsistentMatrix_tensorDiff y

/-- Two additive priority vectors define the same tensor difference $y \ominus y$ only if they
differ by an additive constant. -/
theorem exists_add_const_eq_of_tensorDiff_eq {n : ℕ} {y y' : Fin n → ℝ}
    (h : tensorDiff y = tensorDiff y') :
    ∃ c : ℝ, ∀ i, y' i = y i + c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  · let z : Fin n := ⟨0, hn⟩
    refine ⟨y' z - y z, fun i ↦ ?_⟩
    have hi : y i - y z = y' i - y' z := by
      simpa only [tensorDiff_apply] using congr_fun (congr_fun h i) z
    linarith

/-- If $A = y \ominus y$ and $y_n = \beta$, then $y_i = \beta + a_{in}$ for all $i$. -/
theorem addPriority_eq_add_last {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {y : Fin (m + 1) → ℝ} {β : ℝ} (hA : A = tensorDiff y) (hlast : y (Fin.last m) = β)
    (i : Fin (m + 1)) :
    y i = β + A i (Fin.last m) := by
  rw [hA, tensorDiff_apply, hlast, add_sub_cancel]

/-! ### Section 3: Submodules $\mathcal{S}_n$ and $\mathcal{A}_n$ -/

/-- The $\mathbb{R}$-linear subspace $\mathcal{S}_n \subseteq \mathbb{R}^{n \times n}$ of
skew-symmetric matrices. -/
def skewSymmSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {S | IsSkewSymmMatrix S}
  add_mem' hS hT := hS.add hT
  zero_mem' := isSkewSymmMatrix_zero n
  smul_mem' c _ hS := hS.smul c

/-- Membership in `skewSymmSubmodule n` is equivalent to `IsSkewSymmMatrix`. -/
@[simp, grind =] theorem mem_skewSymmSubmodule_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ skewSymmSubmodule n ↔ IsSkewSymmMatrix S := Iff.rfl

/-- The $\mathbb{R}$-linear subspace $\mathcal{A}_n \subseteq \mathbb{R}^{n \times n}$ of
additively consistent matrices. -/
def addConsistentSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | IsAddConsistentMatrix A}
  add_mem' hA hB := hA.add hB
  zero_mem' := isAddConsistentMatrix_zero n
  smul_mem' c _ hA := hA.smul c

/-- Membership in `addConsistentSubmodule n` is equivalent to `IsAddConsistentMatrix`. -/
@[simp, grind =] theorem mem_addConsistentSubmodule_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ addConsistentSubmodule n ↔ IsAddConsistentMatrix A := Iff.rfl

/-- $\mathcal{A}_n$ is a linear subspace of $\mathcal{S}_n$. -/
theorem addConsistentSubmodule_le_skewSymmSubmodule (n : ℕ) :
    addConsistentSubmodule n ≤ skewSymmSubmodule n :=
  fun _ hA ↦ hA.isSkewSymmMatrix

private def upperTriEquivSkewSymm (n : ℕ) :
    ({p : Fin n × Fin n // p.1 < p.2} → ℝ) ≃ₗ[ℝ] skewSymmSubmodule n where
  toFun f :=
    ⟨Matrix.of fun i j ↦
        if h : i < j then f ⟨(i, j), h⟩
        else if h' : j < i then -f ⟨(j, i), h'⟩
        else 0, by
      rw [mem_skewSymmSubmodule_iff, isSkewSymmMatrix_iff]
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ j < i := not_lt_of_gt hij
        simp [hij, hnot]
      · simp
      · have hnot : ¬ i < j := not_lt_of_gt hji
        simp [hji, hnot]⟩
  invFun S p := S.1 p.1.1 p.1.2
  map_add' f g := by
    apply Subtype.ext; ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp [hji, hnot]; ring
  map_smul' c f := by
    apply Subtype.ext; ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp [hji, hnot]
  left_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]
  right_inv S := by
    apply Subtype.ext; ext i j
    have hS := isSkewSymmMatrix_iff.mp S.2
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [S.2.diag_eq_zero i]
    · have hnot : ¬ i < j := not_lt_of_gt hji
      simp [hji, hnot, hS j i]

private lemma card_upperTri_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have hcard :
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} =
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have h1 :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card =
        (Finset.offDiag (Finset.univ : Finset (Fin n))).card / 2 := by
    let ltSet := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
    let gtSet := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1
    have hunion : Finset.offDiag (Finset.univ : Finset (Fin n)) = ltSet ∪ gtSet := by
      ext ⟨i, j⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, ltSet, gtSet]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint ltSet gtSet := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ltSet, gtSet] at h1 h2
      exact lt_asymm h1 h2
    have hcard_eq : gtSet.card = ltSet.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp; simpa [ltSet, gtSet] using hp
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
      · rintro ⟨i, j⟩ hp; exact ⟨(j, i), by simpa [ltSet, gtSet] using hp, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul,
      Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  rw [h1, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hmul : n * n - n = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hmul]

/-- The skew-symmetric matrix subspace $\mathcal{S}_n \subseteq \mathbb{R}^{n \times n}$ has
dimension $\frac{1}{2} n(n - 1)$. -/
theorem finrank_skewSymmSubmodule (n : ℕ) :
    Module.finrank ℝ (skewSymmSubmodule n) = n * (n - 1) / 2 := by
  rw [← (upperTriEquivSkewSymm n).finrank_eq, Module.finrank_pi, card_upperTri_fin]

/-! ### Section 4: Entrywise Matrix Logarithm and Exponential Isomorphisms -/

/-- Entrywise matrix logarithm $\ln M = [\ln m_{ij}]$. -/
noncomputable def matrixLog {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.log (M i j)

/-- Unfolded definition of `matrixLog`. -/
theorem matrixLog_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixLog M = Matrix.of fun i j ↦ Real.log (M i j) := by rfl

/-- Entrywise evaluation of `matrixLog`. -/
@[simp, grind =] theorem matrixLog_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixLog M i j = Real.log (M i j) := by rfl

/-- Entrywise matrix exponential $\exp S = [\exp s_{ij}]$. -/
noncomputable def matrixExp {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (S i j)

/-- Unfolded definition of `matrixExp`. -/
theorem matrixExp_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    matrixExp S = Matrix.of fun i j ↦ Real.exp (S i j) := by rfl

/-- Entrywise evaluation of `matrixExp`. -/
@[simp, grind =] theorem matrixExp_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixExp S i j = Real.exp (S i j) := by rfl

/-- Every entrywise matrix exponential is strictly positive. -/
theorem isPosMatrix_matrixExp {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsPosMatrix (matrixExp S) := fun i j ↦ Real.exp_pos (S i j)

/-- $\ln(\exp S) = S$ for any matrix $S \in \mathbb{R}^{n \times n}$. -/
@[simp] theorem matrixLog_matrixExp {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    matrixLog (matrixExp S) = S := by ext i j; simp [Real.log_exp]

/-- $\exp(\ln M) = M$ for any strictly positive matrix $M \in \mathbb{R}^{n \times n}$. -/
theorem matrixExp_matrixLog {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    matrixExp (matrixLog M) = M := by ext i j; simp [Real.exp_log (hM i j)]

/-- Entrywise logarithm converts the Hadamard product of positive matrices into matrix addition. -/
theorem matrixLog_hadamardMul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) (hN : IsPosMatrix N) :
    matrixLog (hadamardMul M N) = matrixLog M + matrixLog N := by
  ext i j; simp only [matrixLog_apply, hadamardMul_apply, Matrix.add_apply]
  exact Real.log_mul (hM i j).ne' (hN i j).ne'

/-- Entrywise exponential converts matrix addition into the Hadamard product. -/
theorem matrixExp_add {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ) :
    matrixExp (S + T) = hadamardMul (matrixExp S) (matrixExp T) := by
  ext i j; simp [Real.exp_add]

/-- For a strictly positive matrix $M$, $\ln M$ is skew-symmetric if and only if $M$ is a PC
matrix. -/
theorem isSkewSymmMatrix_matrixLog_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    IsSkewSymmMatrix (matrixLog M) ↔ IsPCMatrix M := by
  rw [isSkewSymmMatrix_iff]
  refine ⟨fun hS i j ↦ ⟨hM i j, ?_⟩, fun hPC i j ↦ ?_⟩
  · have hlog : Real.log (M j i) = Real.log ((M i j)⁻¹) := by rw [Real.log_inv]; exact hS j i
    exact Real.log_injOn_pos (hM j i) (inv_pos.mpr (hM i j)) hlog
  · simp only [matrixLog_apply, (hPC i j).2, Real.log_inv, neg_neg]

/-- For any matrix $S$, $\exp S$ is a PC matrix if and only if $S$ is skew-symmetric. -/
theorem isPCMatrix_matrixExp_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsPCMatrix (matrixExp S) ↔ IsSkewSymmMatrix S := by
  rw [← isSkewSymmMatrix_matrixLog_iff (isPosMatrix_matrixExp S), matrixLog_matrixExp]

/-- For a strictly positive matrix $C$, $\ln C$ is additively consistent if and only if $C$ is
multiplicatively consistent. -/
theorem isAddConsistentMatrix_matrixLog_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsPosMatrix C) :
    IsAddConsistentMatrix (matrixLog C) ↔ IsConsistentMatrix C := by
  refine ⟨fun hA ↦ ⟨hC, fun i j k ↦ ?_⟩, fun hcons ↦ ⟨?_, fun i j k ↦ ?_⟩⟩
  · have hlog : Real.log (C i k) = Real.log (C i j * C j k) := by
      rw [Real.log_mul (hC i j).ne' (hC j k).ne']; exact hA.2 i k j
    exact Real.log_injOn_pos (hC i k) (mul_pos (hC i j) (hC j k)) hlog
  · exact (isSkewSymmMatrix_matrixLog_iff hC).mpr hcons.isPCMatrix
  · simp only [matrixLog_apply, hcons.2 i k j, Real.log_mul (hC i k).ne' (hC k j).ne']

/-- For any matrix $A$, $\exp A$ is multiplicatively consistent if and only if $A$ is additively
consistent. -/
theorem isConsistentMatrix_matrixExp_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsConsistentMatrix (matrixExp A) ↔ IsAddConsistentMatrix A := by
  rw [← isAddConsistentMatrix_matrixLog_iff (isPosMatrix_matrixExp A), matrixLog_matrixExp]

/-- Entrywise exponential maps a tensor difference $y \ominus y$ to the tensor quotient of
$\exp y$. -/
theorem matrixExp_tensorDiff {n : ℕ} (y : Fin n → ℝ) :
    matrixExp (tensorDiff y) = tensorQuot (fun i ↦ Real.exp (y i)) := by
  ext i j; simp [Real.exp_sub]

/-- Entrywise logarithm maps a tensor quotient $x \oslash x$ of a positive vector $x$ to the tensor
difference of $\ln x$. -/
theorem matrixLog_tensorQuot {n : ℕ} {x : Fin n → ℝ} (hx : IsPosVec x) :
    matrixLog (tensorQuot x) = tensorDiff (fun i ↦ Real.log (x i)) := by
  ext i j; simp only [matrixLog_apply, tensorQuot_apply, tensorDiff_apply]
  exact Real.log_div (hx i).ne' (hx j).ne'

end Papers.arxiv_2608_25923
