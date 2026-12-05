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

public import Papers.arxiv_2608_25923.ConsistentApprox
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Minimal-Support and Koczkodaj–Orłowski Tensor Bases of Additively Consistent Matrices

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
row- and column-constant tensor decompositions, the minimal-support basis $\{A_1, \dots, A_{n-1}\}$
of the additively consistent subspace $\mathcal{A}_n$ and its dimension $\dim_{\mathbb{R}}
\mathcal{A}_n = n - 1$, its support cardinality $2(n - 1)$, the Koczkodaj–Orłowski basis
$\{\hat{A}_1, \dots, \hat{A}_{n-1}\}$ together with its basis proof and support cardinality
$2k(n - k)$, and the explicit low-dimensional matrix checks for $n = 3$ and $n = 4$ from Sections 2
and 5 of Konrad Kułakowski and Ryszard Smarzewski, *"Efficient tensor bases for pairwise
comparisons"*, `arXiv:2608.25923v1` (2026).

## Main declarations

- Standard basis vectors and constant-row/column decomposition: `stdBasisVec`, `stdBasisVec_def`,
  `stdBasisVec_apply`, `sum_stdBasisVec_eq_onesVec`, `rowConstMatrix`, `rowConstMatrix_def`,
  `rowConstMatrix_apply`, `colConstMatrix`, `colConstMatrix_def`, `colConstMatrix_apply`,
  `rowConstMatrix_transpose`, `tensorDiff_eq_rowConstMatrix_sub_colConstMatrix`.
- Minimal-support basis $\{A_k\}$ and linear operator $L(x) = x \ominus x$: `basisMatrix`,
  `basisMatrix_def`, `basisMatrix_apply`, `basisMatrix_eq_tensorProd_sub`,
  `sum_basisMatrix_eq_zero`, `isAddConsistentMatrix_basisMatrix`, `isSkewSymmMatrix_basisMatrix`,
  `basisMatrix_mem_addConsistentSubmodule`, `tensorDiffLin`, `tensorDiffLin_def`,
  `tensorDiffLin_apply`, `tensorDiffLin_stdBasisVec`.
- Basis expansion, linear independence, and dimension of $\mathcal{A}_n$:
  `tensorDiff_eq_sum_basisMatrix`, `addConsistent_eq_sum_weightedRowMean_basisMatrix`,
  `linearIndependent_basisMatrix`, `span_basisMatrix_eq_addConsistentSubmodule`,
  `addConsistentBasis`, `coe_addConsistentBasis`, `finrank_addConsistentSubmodule`.
- Matrix support and minimal-support cardinality: `basisMatrix_apply_ite`, `matrixSupport`,
  `matrixSupport_def`, `mem_matrixSupport_iff`, `card_matrixSupport_basisMatrix`.
- Koczkodaj–Orłowski basis $\{\hat{A}_k\}$: `koczkodajBasisMatrix`, `koczkodajBasisMatrix_def`,
  `koczkodajBasisMatrix_apply`, `koczkodajBasisMatrix_eq_tensorDiff`,
  `isAddConsistentMatrix_koczkodajBasisMatrix`, `koczkodajBasisMatrix_mem_addConsistentSubmodule`,
  `card_matrixSupport_koczkodajBasisMatrix`, `basisMatrix_eq_koczkodajBasisMatrix_sub`,
  `linearIndependent_koczkodajBasisMatrix`, `span_koczkodajBasisMatrix_eq_addConsistentSubmodule`,
  `koczkodajAddConsistentBasis`, `coe_koczkodajAddConsistentBasis`.
- Low-dimensional matrix checks ($n = 3, 4$): `example_5_1_basisMatrix_zero`,
  `example_5_1_basisMatrix_one`, `example_5_2_basisMatrix_zero`, `example_5_2_basisMatrix_one`,
  `example_5_2_basisMatrix_two`, `example_5_2_koczkodajBasisMatrix_zero`,
  `example_5_2_koczkodajBasisMatrix_one`, `example_5_2_koczkodajBasisMatrix_two`,
  `example_5_2_support_comparison`.

## Source correspondence

Corresponds to `smarzewski_tensor_art_v1.1_arxiv.tex`:
- Section 2 (lines 338–369): Koczkodaj–Orłowski basis $\{\hat{A}_k\}$ of $\mathcal{A}_n$ and its
  support cardinality $2k(n - k)$.
- Section 5: Equations `\label{eq:eq-4-6}` and
  `\label{eq:eq-4-7}`, Theorem 5.2 (`\label{th:every-additively-consistent-matrix-4-2}`, Equations
  `\label{eq:eq-4-8}`–`\label{eq:eq-4-9}`), Remark 5.3, Example 5.1
  (lines 978–1027), and Example 5.2 (lines 1029–1089).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_25923

/-! ### Section 1: Standard Basis Vectors and Constant-Row/Column Decomposition -/

/-- The $k$-th standard basis vector $e_k \in \mathbb{R}^n$, with $1$ at coordinate $k$ and $0$
elsewhere. -/
def stdBasisVec (n : ℕ) (k : Fin n) : Fin n → ℝ := Pi.single k 1

/-- Unfolded definition of `stdBasisVec`. -/
theorem stdBasisVec_def (n : ℕ) (k : Fin n) : stdBasisVec n k = Pi.single k 1 := by rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp, grind =] theorem stdBasisVec_apply (n : ℕ) (k i : Fin n) :
    stdBasisVec n k i = if i = k then 1 else 0 := by
  simp [stdBasisVec_def, Pi.single_apply]

/-- The sum of the standard basis vectors $e_1 + \dots + e_n$ equals the all-ones vector $e$. -/
theorem sum_stdBasisVec_eq_onesVec (n : ℕ) :
    ∑ k : Fin n, stdBasisVec n k = onesVec n := by
  ext i
  simp [Finset.sum_apply, stdBasisVec_apply, onesVec_apply]

/-- The row-constant matrix $B = \sum_{k=1}^n y_k (e_k \otimes e)$ whose $i$-th row has all entries
equal to $y_i$. -/
def rowConstMatrix {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin n, y k • tensorProd (stdBasisVec n k) (onesVec n)

/-- Unfolded definition of `rowConstMatrix`. -/
theorem rowConstMatrix_def {n : ℕ} (y : Fin n → ℝ) :
    rowConstMatrix y = ∑ k : Fin n, y k • tensorProd (stdBasisVec n k) (onesVec n) := by rfl

/-- Entrywise evaluation of `rowConstMatrix`. -/
@[simp, grind =] theorem rowConstMatrix_apply {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    rowConstMatrix y i j = y i := by
  simp [rowConstMatrix_def, Matrix.sum_apply, stdBasisVec_apply]

/-- The column-constant matrix $B^T = \sum_{k=1}^n y_k (e \otimes e_k)$ whose $j$-th column has all
entries equal to $y_j$. -/
def colConstMatrix {n : ℕ} (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin n, y k • tensorProd (onesVec n) (stdBasisVec n k)

/-- Unfolded definition of `colConstMatrix`. -/
theorem colConstMatrix_def {n : ℕ} (y : Fin n → ℝ) :
    colConstMatrix y = ∑ k : Fin n, y k • tensorProd (onesVec n) (stdBasisVec n k) := by rfl

/-- Entrywise evaluation of `colConstMatrix`. -/
@[simp, grind =] theorem colConstMatrix_apply {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    colConstMatrix y i j = y j := by
  simp [colConstMatrix_def, Matrix.sum_apply, stdBasisVec_apply]

/-- The transpose of the row-constant matrix `rowConstMatrix y` is the column-constant matrix
`colConstMatrix y`. -/
theorem rowConstMatrix_transpose {n : ℕ} (y : Fin n → ℝ) :
    (rowConstMatrix y)ᵀ = colConstMatrix y := by
  ext i j
  simp

/-- The tensor difference $y \ominus y$ decomposes as the difference between the row-constant
matrix and the column-constant matrix associated with $y$. -/
theorem tensorDiff_eq_rowConstMatrix_sub_colConstMatrix {n : ℕ} (y : Fin n → ℝ) :
    tensorDiff y = rowConstMatrix y - colConstMatrix y := by
  ext i j
  simp

/-! ### Section 2: Minimal-Support Tensor Basis $\{A_k\}$ of $\mathcal{A}_n$ -/

/-- The $k$-th minimal-support additively consistent basis matrix $A_k = e_k \ominus e_k$. -/
def basisMatrix (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  tensorDiff (stdBasisVec n k)

/-- Unfolded definition of `basisMatrix`. -/
theorem basisMatrix_def (n : ℕ) (k : Fin n) :
    basisMatrix n k = tensorDiff (stdBasisVec n k) := by rfl

/-- Entrywise evaluation of `basisMatrix`. -/
@[simp, grind =] theorem basisMatrix_apply (n : ℕ) (k i j : Fin n) :
    basisMatrix n k i j = stdBasisVec n k i - stdBasisVec n k j := by
  rw [basisMatrix_def, tensorDiff_apply]

/-- Outer-product representation $A_k = e_k \otimes e - e \otimes e_k$ of the $k$-th basis
matrix. -/
theorem basisMatrix_eq_tensorProd_sub (n : ℕ) (k : Fin n) :
    basisMatrix n k =
      tensorProd (stdBasisVec n k) (onesVec n) - tensorProd (onesVec n) (stdBasisVec n k) := by
  ext i j
  simp

/-- The sum of all $n$ matrices $A_k = e_k \ominus e_k$ over $k = 1, \dots, n$ vanishes:
$\sum_{k=1}^n A_k = 0$. -/
theorem sum_basisMatrix_eq_zero (n : ℕ) :
    ∑ k : Fin n, basisMatrix n k = 0 := by
  ext i j
  simp [Matrix.sum_apply, Finset.sum_sub_distrib, stdBasisVec_apply]

/-- Every basis matrix $A_k = e_k \ominus e_k$ is additively consistent. -/
theorem isAddConsistentMatrix_basisMatrix (n : ℕ) (k : Fin n) :
    IsAddConsistentMatrix (basisMatrix n k) := by
  rw [basisMatrix_def]
  exact isAddConsistentMatrix_tensorDiff (stdBasisVec n k)

/-- Every basis matrix $A_k = e_k \ominus e_k$ is skew-symmetric. -/
theorem isSkewSymmMatrix_basisMatrix (n : ℕ) (k : Fin n) :
    IsSkewSymmMatrix (basisMatrix n k) :=
  (isAddConsistentMatrix_basisMatrix n k).isSkewSymmMatrix

/-- Every basis matrix $A_k$ belongs to `addConsistentSubmodule n`. -/
theorem basisMatrix_mem_addConsistentSubmodule (n : ℕ) (k : Fin n) :
    basisMatrix n k ∈ addConsistentSubmodule n :=
  mem_addConsistentSubmodule_iff.mpr (isAddConsistentMatrix_basisMatrix n k)

/-- The linear mapping $L : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ defined by
$L(x) = x \otimes e - e \otimes x = x \ominus x$. -/
def tensorDiffLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := tensorDiff
  map_add' x y := by
    ext i j
    simp only [tensorDiff_apply, Pi.add_apply, Matrix.add_apply]
    ring
  map_smul' c x := by
    ext i j
    simp only [tensorDiff_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Unfolded function equality for `tensorDiffLin`. -/
theorem tensorDiffLin_def (n : ℕ) :
    (tensorDiffLin n : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) = tensorDiff := by rfl

/-- Evaluation of `tensorDiffLin`. -/
@[simp, grind =] theorem tensorDiffLin_apply (n : ℕ) (x : Fin n → ℝ) :
    tensorDiffLin n x = tensorDiff x := by rfl

/-- The linear map $L(x) = x \ominus x$ sends the $k$-th standard basis vector $e_k$ to the $k$-th
basis matrix $A_k$. -/
theorem tensorDiffLin_stdBasisVec (n : ℕ) (k : Fin n) :
    tensorDiffLin n (stdBasisVec n k) = basisMatrix n k := by
  rw [tensorDiffLin_apply, basisMatrix_def]

/-- Every tensor difference $A = y \ominus y \in \mathcal{A}_{m+1}$ expands as the linear
combination $\sum_{k=1}^m (y_k - y_{m+1}) A_k$. -/
theorem tensorDiff_eq_sum_basisMatrix {m : ℕ} (y : Fin (m + 1) → ℝ) :
    tensorDiff y =
      ∑ k : Fin m, (y k.castSucc - y (Fin.last m)) • basisMatrix (m + 1) k.castSucc := by
  have hfull :
      tensorDiff y = ∑ k : Fin (m + 1), (y k - y (Fin.last m)) • basisMatrix (m + 1) k := by
    ext i j
    simp only [tensorDiff_apply, Matrix.sum_apply, Matrix.smul_apply, basisMatrix_apply,
      stdBasisVec_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hfull, Fin.sum_univ_castSucc, sub_self, zero_smul, add_zero]

/-- Every additively consistent matrix $A \in \mathcal{A}_{m+1}$ is represented as the linear
combination $A = \sum_{k=1}^m (y_k - y_{m+1}) A_k$, where $y_1, \dots, y_{m+1}$ are the weighted
arithmetic row means of $A$ with respect to any positive weight vector $\varrho > 0$. -/
theorem addConsistent_eq_sum_weightedRowMean_basisMatrix {m : ℕ} {ρ : Fin (m + 1) → ℝ}
    (hρ : IsPosVec ρ) {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : IsAddConsistentMatrix A) :
    A = ∑ k : Fin m,
      (weightedRowMean ρ A k.castSucc - weightedRowMean ρ A (Fin.last m)) •
        basisMatrix (m + 1) k.castSucc := by
  have hproj : addConsistentProj ρ A = A :=
    (isAddConsistentMatrix_iff_addConsistentProj_eq_self hρ hA.isSkewSymmMatrix).mp hA
  calc
    A = tensorDiff (weightedRowMean ρ A) := by rw [← addConsistentProj_def, hproj]
    _ = ∑ k : Fin m,
          (weightedRowMean ρ A k.castSucc - weightedRowMean ρ A (Fin.last m)) •
            basisMatrix (m + 1) k.castSucc :=
      tensorDiff_eq_sum_basisMatrix (weightedRowMean ρ A)

/-- The $m$ basis matrices $A_1, \dots, A_m \in \mathcal{A}_{m+1}$ are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_basisMatrix (m : ℕ) :
    LinearIndependent ℝ (fun k : Fin m ↦ basisMatrix (m + 1) k.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hentry := congr_fun (congr_fun hg i.castSucc) (Fin.last m)
  have hlast_ne (k : Fin m) : Fin.last m ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
  simp only [Matrix.sum_apply, Matrix.smul_apply, basisMatrix_apply, stdBasisVec_apply,
    Fin.castSucc_inj, hlast_ne, ↓reduceIte, sub_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, Matrix.zero_apply] at hentry
  exact hentry

/-- The linear span of $\{A_1, \dots, A_m\}$ equals the additively consistent subspace
$\mathcal{A}_{m+1}$. -/
theorem span_basisMatrix_eq_addConsistentSubmodule (m : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin m ↦ basisMatrix (m + 1) k.castSucc) =
      addConsistentSubmodule (m + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact basisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc
  · intro A hA
    obtain ⟨y, rfl⟩ :=
      isAddConsistentMatrix_iff_exists_tensorDiff.mp (mem_addConsistentSubmodule_iff.mp hA)
    rw [tensorDiff_eq_sum_basisMatrix y]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, rfl⟩

private theorem top_le_span_subtype_of_span_eq {m : ℕ}
    (v : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hv : ∀ k, v k ∈ addConsistentSubmodule (m + 1))
    (hspan : Submodule.span ℝ (Set.range v) = addConsistentSubmodule (m + 1)) :
    ⊤ ≤ Submodule.span ℝ (Set.range fun k : Fin m ↦
      (⟨v k, hv k⟩ : addConsistentSubmodule (m + 1))) := by
  rintro ⟨A, hA⟩ _
  have hA_mem : A ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    exact hA
  have hmap :
      Submodule.map (addConsistentSubmodule (m + 1)).subtype
        (Submodule.span ℝ (Set.range fun k : Fin m ↦
          (⟨v k, hv k⟩ : addConsistentSubmodule (m + 1)))) =
        Submodule.span ℝ (Set.range v) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap] at hA_mem
  rcases hA_mem with ⟨x, hx, hval⟩
  have hx_eq : x = ⟨A, hA⟩ := Subtype.ext hval
  exact hx_eq ▸ hx

/-- The canonical basis $\{A_1, \dots, A_m\}$ of the additively consistent subspace
$\mathcal{A}_{m+1}$. -/
noncomputable def addConsistentBasis (m : ℕ) :
    Module.Basis (Fin m) ℝ (addConsistentSubmodule (m + 1)) :=
  Module.Basis.mk
    (v := fun k : Fin m ↦
      ⟨basisMatrix (m + 1) k.castSucc, basisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc⟩)
    (LinearIndependent.of_comp (addConsistentSubmodule (m + 1)).subtype
      (linearIndependent_basisMatrix m))
    (top_le_span_subtype_of_span_eq
      (fun k : Fin m ↦ basisMatrix (m + 1) k.castSucc)
      (fun k ↦ basisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc)
      (span_basisMatrix_eq_addConsistentSubmodule m))

/-- Coercion of the $k$-th element of `addConsistentBasis m` to the ambient matrix space is
`basisMatrix (m + 1) k.castSucc`. -/
@[simp, grind =] theorem coe_addConsistentBasis (m : ℕ) (k : Fin m) :
    (addConsistentBasis m k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      basisMatrix (m + 1) k.castSucc := by
  simp [addConsistentBasis]

/-- The dimension of the additively consistent subspace $\mathcal{A}_{m+1}$ is $m$ (i.e. $n - 1$
for $n = m + 1$). -/
theorem finrank_addConsistentSubmodule (m : ℕ) :
    Module.finrank ℝ (addConsistentSubmodule (m + 1)) = m := by
  rw [Module.finrank_eq_card_basis (addConsistentBasis m), Fintype.card_fin]

/-! ### Section 3: Matrix Support and Minimal-Support Cardinality -/

/-- Explicit piecewise entry formula for the $k$-th basis matrix $A_k$:
$a^k_{ij} = 1$ if $i = k \land j \ne k$, $-1$ if $i \ne k \land j = k$, and $0$ otherwise. -/
theorem basisMatrix_apply_ite (n : ℕ) (k i j : Fin n) :
    basisMatrix n k i j =
      if i = k ∧ j ≠ k then 1 else if i ≠ k ∧ j = k then -1 else 0 := by
  rw [basisMatrix_apply, stdBasisVec_apply, stdBasisVec_apply]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

/-- The support $\mathrm{supp}(A) = \{(i, j) \in \{1, \dots, n\}^2 : a_{ij} \ne 0\}$ of an
$n \times n$ matrix $A$. -/
noncomputable def matrixSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) :=
  have := Classical.decPred fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0
  Finset.univ.filter fun p ↦ A p.1 p.2 ≠ 0

/-- Unfolded definition of `matrixSupport`. -/
theorem matrixSupport_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixSupport A =
      @Finset.filter (Fin n × Fin n) (fun p ↦ A p.1 p.2 ≠ 0)
        (Classical.decPred _) Finset.univ := by rfl

/-- Characterization of membership in `matrixSupport`. -/
@[simp, grind =] theorem mem_matrixSupport_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n × Fin n} :
    p ∈ matrixSupport A ↔ A p.1 p.2 ≠ 0 := by
  classical
  simp [matrixSupport_def]

/-- Each basis matrix $A_k \in \mathcal{A}_{m+1}$ has minimal support of constant cardinality
$2m = 2(m + 1) - 2$. -/
theorem card_matrixSupport_basisMatrix (m : ℕ) (k : Fin (m + 1)) :
    (matrixSupport (basisMatrix (m + 1) k)).card = 2 * m := by
  classical
  let rowSet : Finset (Fin (m + 1) × Fin (m + 1)) :=
    ({k} : Finset (Fin (m + 1))) ×ˢ (Finset.univ.erase k)
  let colSet : Finset (Fin (m + 1) × Fin (m + 1)) :=
    (Finset.univ.erase k) ×ˢ ({k} : Finset (Fin (m + 1)))
  have hsupp : matrixSupport (basisMatrix (m + 1) k) = rowSet ∪ colSet := by
    ext ⟨i, j⟩
    simp only [mem_matrixSupport_iff, basisMatrix_apply_ite, rowSet, colSet, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  have hdisj : Disjoint rowSet colSet := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hrow hcol
    simp only [rowSet, colSet, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_erase] at hrow hcol
    exact hcol.1.1 hrow.1
  rw [hsupp, Finset.card_union_of_disjoint hdisj]
  simp only [rowSet, colSet, Finset.card_product, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, one_mul, mul_one, two_mul]

/-! ### Section 4: The Koczkodaj–Orłowski Basis $\{\hat{A}_k\}$ -/

/-- The $k$-th Koczkodaj–Orłowski matrix $\hat{A}_k = [\hat{a}^k_{ij}]$, defined by
$\hat{a}^k_{ij} = 1$ for $i \le k < j$, $-1$ for $j \le k < i$, and $0$ otherwise. -/
def koczkodajBasisMatrix (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ k ∧ k < j then 1 else if j ≤ k ∧ k < i then -1 else 0

/-- Unfolded definition of `koczkodajBasisMatrix`. -/
theorem koczkodajBasisMatrix_def (n : ℕ) (k : Fin n) :
    koczkodajBasisMatrix n k =
      Matrix.of fun i j ↦ if i ≤ k ∧ k < j then 1 else if j ≤ k ∧ k < i then -1 else 0 := by rfl

/-- Entrywise evaluation of `koczkodajBasisMatrix`. -/
@[simp, grind =] theorem koczkodajBasisMatrix_apply (n : ℕ) (k i j : Fin n) :
    koczkodajBasisMatrix n k i j =
      if i ≤ k ∧ k < j then 1 else if j ≤ k ∧ k < i then -1 else 0 := by rfl

/-- The Koczkodaj–Orłowski matrix $\hat{A}_k$ equals the tensor difference of the step vector
$v_i = \mathbf{1}_{i \le k}$. -/
theorem koczkodajBasisMatrix_eq_tensorDiff (n : ℕ) (k : Fin n) :
    koczkodajBasisMatrix n k = tensorDiff (fun i : Fin n ↦ if i ≤ k then (1 : ℝ) else 0) := by
  ext i j
  rw [koczkodajBasisMatrix_apply, tensorDiff_apply]
  by_cases hi : i ≤ k <;> by_cases hj : j ≤ k
  · have h1 : ¬(k < j) := not_lt.mpr hj
    have h2 : ¬(k < i) := not_lt.mpr hi
    simp [hi, hj, h1, h2]
  · have h1 : k < j := not_le.mp hj
    simp [hi, hj, h1]
  · have h2 : k < i := not_le.mp hi
    simp [hi, hj, h2]
  · simp [hi, hj]

/-- Every Koczkodaj–Orłowski matrix $\hat{A}_k$ is additively consistent. -/
theorem isAddConsistentMatrix_koczkodajBasisMatrix (n : ℕ) (k : Fin n) :
    IsAddConsistentMatrix (koczkodajBasisMatrix n k) := by
  rw [koczkodajBasisMatrix_eq_tensorDiff]
  exact isAddConsistentMatrix_tensorDiff _

/-- Every Koczkodaj–Orłowski matrix $\hat{A}_k$ belongs to `addConsistentSubmodule n`. -/
theorem koczkodajBasisMatrix_mem_addConsistentSubmodule (n : ℕ) (k : Fin n) :
    koczkodajBasisMatrix n k ∈ addConsistentSubmodule n :=
  mem_addConsistentSubmodule_iff.mpr (isAddConsistentMatrix_koczkodajBasisMatrix n k)

/-- The support of the $k$-th Koczkodaj–Orłowski matrix $\hat{A}_k$ has cardinality
$2(k + 1)(n - (k + 1))$ in 0-indexed coordinates (corresponding to $2 k_{\mathrm{1-idx}}
(n - k_{\mathrm{1-idx}})$ for 1-indexed $k_{\mathrm{1-idx}} = k + 1$). -/
theorem card_matrixSupport_koczkodajBasisMatrix (n : ℕ) (k : Fin n) :
    (matrixSupport (koczkodajBasisMatrix n k)).card = 2 * (k.1 + 1) * (n - (k.1 + 1)) := by
  classical
  let L : Finset (Fin n) := Finset.Iic k
  let R : Finset (Fin n) := Finset.Ioi k
  have hsupp : matrixSupport (koczkodajBasisMatrix n k) = L ×ˢ R ∪ R ×ˢ L := by
    ext ⟨i, j⟩
    simp only [mem_matrixSupport_iff, koczkodajBasisMatrix_apply, L, R, Finset.mem_union,
      Finset.mem_product, Finset.mem_Iic, Finset.mem_Ioi]
    by_cases h1 : i ≤ k ∧ k < j
    · simp [h1]
    · by_cases h2 : j ≤ k ∧ k < i
      · simp [h1, h2]
      · have h2' : ¬(k < i ∧ j ≤ k) := fun h ↦ h2 ⟨h.2, h.1⟩
        simp [h1, h2, h2']
  have hdisj : Disjoint (L ×ˢ R) (R ×ˢ L) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hLR hRL
    simp only [L, R, Finset.mem_product, Finset.mem_Iic, Finset.mem_Ioi] at hLR hRL
    exact (not_lt_of_ge hLR.1) hRL.1
  have hL_card : L.card = k.1 + 1 := Fin.card_Iic k
  have hR_card : R.card = n - (k.1 + 1) := by
    have hLR_union : L ∪ R = Finset.univ := by
      ext i
      simp only [L, R, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ,
        iff_true]
      exact le_or_gt i k
    have hLR_disj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro i hiL hiR
      simp only [L, R, Finset.mem_Iic, Finset.mem_Ioi] at hiL hiR
      exact (not_lt_of_ge hiL) hiR
    have hsum : L.card + R.card = n := by
      rw [← Finset.card_union_of_disjoint hLR_disj, hLR_union, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsupp, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    hL_card, hR_card]
  ring

/-- Transition identity between the minimal-support basis $\{A_k\}$ and the Koczkodaj–Orłowski
basis $\{\hat{A}_k\}$: $A_0 = \hat{A}_0$, and $A_k = \hat{A}_k - \hat{A}_{k-1}$ for $k > 0$. -/
theorem basisMatrix_eq_koczkodajBasisMatrix_sub {n : ℕ} (k : Fin n) :
    basisMatrix n k =
      if h : 0 < k.1 then
        koczkodajBasisMatrix n k - koczkodajBasisMatrix n ⟨k.1 - 1, by omega⟩
      else
        koczkodajBasisMatrix n k := by
  split_ifs with h
  · ext i j
    simp only [basisMatrix_apply, stdBasisVec_apply, Matrix.sub_apply,
      koczkodajBasisMatrix_eq_tensorDiff, tensorDiff_apply]
    have hprev (a : Fin n) :
        (if a ≤ k then (1 : ℝ) else 0) - (if a ≤ ⟨k.1 - 1, by omega⟩ then (1 : ℝ) else 0) =
          if a = k then 1 else 0 := by
      by_cases ha : a = k
      · subst ha
        have hlt : ¬ (a ≤ ⟨a.1 - 1, by omega⟩) := by
          simp only [Fin.le_def]
          omega
        simp [hlt]
      · have hne : a.1 ≠ k.1 := fun heq ↦ ha (Fin.ext heq)
        by_cases hle : a ≤ k
        · have hle' : a ≤ ⟨k.1 - 1, by omega⟩ := by
            simp only [Fin.le_def] at hle ⊢
            omega
          simp [ha, hle, hle']
        · have hle' : ¬ a ≤ ⟨k.1 - 1, by omega⟩ := by
            simp only [Fin.le_def] at hle ⊢
            omega
          simp [ha, hle, hle']
    have hi := hprev i
    have hj := hprev j
    linarith
  · have hk0 : k.1 = 0 := by omega
    ext i j
    simp only [basisMatrix_apply, stdBasisVec_apply, koczkodajBasisMatrix_eq_tensorDiff,
      tensorDiff_apply]
    have heq (a : Fin n) : (a = k) ↔ (a ≤ k) := by
      rw [Fin.ext_iff, Fin.le_def, hk0]
      omega
    simp [heq]

/-- The $m$ Koczkodaj–Orłowski matrices $\hat{A}_1, \dots, \hat{A}_m \in \mathcal{A}_{m+1}$ are
linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_koczkodajBasisMatrix (m : ℕ) :
    LinearIndependent ℝ (fun k : Fin m ↦ koczkodajBasisMatrix (m + 1) k.castSucc) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hentry := congr_fun (congr_fun hg i.castSucc) i.succ
  have hsuper (k : Fin m) :
      koczkodajBasisMatrix (m + 1) k.castSucc i.castSucc i.succ = if k = i then 1 else 0 := by
    rw [koczkodajBasisMatrix_apply]
    have hcond1 : (i.castSucc ≤ k.castSucc ∧ k.castSucc < i.succ) ↔ k = i := by
      rw [Fin.le_def, Fin.lt_def, Fin.ext_iff]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hcond2 : ¬(i.succ ≤ k.castSucc ∧ k.castSucc < i.castSucc) := by
      rw [Fin.le_def, Fin.lt_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [hcond1, hcond2, ↓reduceIte]
  simp only [Matrix.sum_apply, Matrix.smul_apply, hsuper, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hentry
  exact hentry

/-- The linear span of the Koczkodaj–Orłowski matrices $\{\hat{A}_1, \dots, \hat{A}_m\}$ equals
the additively consistent subspace $\mathcal{A}_{m+1}$. -/
theorem span_koczkodajBasisMatrix_eq_addConsistentSubmodule (m : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin m ↦ koczkodajBasisMatrix (m + 1) k.castSucc) =
      addConsistentSubmodule (m + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact koczkodajBasisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc
  · rw [← span_basisMatrix_eq_addConsistentSubmodule m, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, basisMatrix_eq_koczkodajBasisMatrix_sub]
    split_ifs with h
    · refine Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩) ?_
      have hprev :
          (⟨k.castSucc.1 - 1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 - 1, by omega⟩ : Fin m).castSucc := by
        ext
        simp
      rw [hprev]
      exact Submodule.subset_span ⟨⟨k.1 - 1, by omega⟩, rfl⟩
    · exact Submodule.subset_span ⟨k, rfl⟩

/-- The Koczkodaj–Orłowski basis $\{\hat{A}_1, \dots, \hat{A}_m\}$ of the additively consistent
subspace $\mathcal{A}_{m+1}$. -/
noncomputable def koczkodajAddConsistentBasis (m : ℕ) :
    Module.Basis (Fin m) ℝ (addConsistentSubmodule (m + 1)) :=
  Module.Basis.mk
    (v := fun k : Fin m ↦
      ⟨koczkodajBasisMatrix (m + 1) k.castSucc,
        koczkodajBasisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc⟩)
    (LinearIndependent.of_comp (addConsistentSubmodule (m + 1)).subtype
      (linearIndependent_koczkodajBasisMatrix m))
    (top_le_span_subtype_of_span_eq
      (fun k : Fin m ↦ koczkodajBasisMatrix (m + 1) k.castSucc)
      (fun k ↦ koczkodajBasisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc)
      (span_koczkodajBasisMatrix_eq_addConsistentSubmodule m))

/-- Coercion of the $k$-th element of `koczkodajAddConsistentBasis m` to the ambient matrix space
is `koczkodajBasisMatrix (m + 1) k.castSucc`. -/
@[simp, grind =] theorem coe_koczkodajAddConsistentBasis (m : ℕ) (k : Fin m) :
    (koczkodajAddConsistentBasis m k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      koczkodajBasisMatrix (m + 1) k.castSucc := by
  simp [koczkodajAddConsistentBasis]

/-! ### Section 5: Explicit Low-Dimensional Basis Checks ($n = 3$ and $n = 4$) -/

/-- Explicit entry verification for the first minimal-support basis matrix $A_1 \in \mathcal{A}_3$
(0-indexed $k = 0$). -/
theorem example_5_1_basisMatrix_zero :
    basisMatrix 3 0 = !![(0 : ℝ), 1, 1; -1, 0, 0; -1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the second minimal-support basis matrix $A_2 \in \mathcal{A}_3$
(0-indexed $k = 1$). -/
theorem example_5_1_basisMatrix_one :
    basisMatrix 3 1 = !![(0 : ℝ), -1, 0; 1, 0, 1; 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the first minimal-support basis matrix $A_1 \in \mathcal{A}_4$
(0-indexed $k = 0$). -/
theorem example_5_2_basisMatrix_zero :
    basisMatrix 4 0 =
      !![(0 : ℝ), 1, 1, 1; -1, 0, 0, 0; -1, 0, 0, 0; -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the second minimal-support basis matrix $A_2 \in \mathcal{A}_4$
(0-indexed $k = 1$). -/
theorem example_5_2_basisMatrix_one :
    basisMatrix 4 1 =
      !![(0 : ℝ), -1, 0, 0; 1, 0, 1, 1; 0, -1, 0, 0; 0, -1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the third minimal-support basis matrix $A_3 \in \mathcal{A}_4$
(0-indexed $k = 2$). -/
theorem example_5_2_basisMatrix_two :
    basisMatrix 4 2 =
      !![(0 : ℝ), 0, -1, 0; 0, 0, -1, 0; 1, 1, 0, 1; 0, 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the first Koczkodaj–Orłowski basis matrix
$\hat{A}_1 = A_1 \in \mathcal{A}_4$ (0-indexed $k = 0$). -/
theorem example_5_2_koczkodajBasisMatrix_zero :
    koczkodajBasisMatrix 4 0 =
      !![(0 : ℝ), 1, 1, 1; -1, 0, 0, 0; -1, 0, 0, 0; -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the second Koczkodaj–Orłowski basis matrix
$\hat{A}_2 \in \mathcal{A}_4$ (0-indexed $k = 1$). -/
theorem example_5_2_koczkodajBasisMatrix_one :
    koczkodajBasisMatrix 4 1 =
      !![(0 : ℝ), 0, 1, 1; 0, 0, 1, 1; -1, -1, 0, 0; -1, -1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entry verification for the third Koczkodaj–Orłowski basis matrix
$\hat{A}_3 \in \mathcal{A}_4$ (0-indexed $k = 2$). -/
theorem example_5_2_koczkodajBasisMatrix_two :
    koczkodajBasisMatrix 4 2 =
      !![(0 : ℝ), 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 1; -1, -1, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Support cardinality comparison for $n = 4$: the second Koczkodaj–Orłowski basis matrix
$\hat{A}_2$ has $8$ nonzero entries, strictly exceeding the minimal support cardinality $6$ of
$A_2$. -/
theorem example_5_2_support_comparison :
    (matrixSupport (koczkodajBasisMatrix 4 1)).card = 8 ∧
      (matrixSupport (basisMatrix 4 1)).card = 6 ∧
      (matrixSupport (basisMatrix 4 1)).card <
        (matrixSupport (koczkodajBasisMatrix 4 1)).card := by
  have hk : (matrixSupport (koczkodajBasisMatrix 4 1)).card = 8 := by
    simpa using card_matrixSupport_koczkodajBasisMatrix 4 (1 : Fin 4)
  have hb : (matrixSupport (basisMatrix 4 1)).card = 6 := by
    simpa using card_matrixSupport_basisMatrix 3 (1 : Fin 4)
  exact ⟨hk, hb, by omega⟩

end Papers.arxiv_2608_25923
