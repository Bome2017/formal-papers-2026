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
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Saaty Eigenvector Windowing of Pairwise Comparison Matrices

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Perron
pairs, strong uniqueness of the Perron eigenpair, Saaty's eigenvector consistent projection
(windowing) operator $\mathcal{R}_{\mathcal{C}}$, its collapse on positive row-stochastic matrices
(backed by Mathlib's `Matrix.rowStochastic`), its Hadamard quotient factorization via Doob
stochastic matrices, the collapse of the logarithmic pairwise comparison (PC) projection
$\mathcal{P}_{\mathcal{C}}$ on multiplicatively stochastic matrices and matrices with vanishing
weighted logarithmic row means, and the Perron-weighted logarithmic PC projection
$\mathcal{P}_{\mathcal{C}}$ with $\varrho = x^+$ from Section 8 of Konrad Kułakowski and Ryszard
Smarzewski, *"Efficient tensor bases for pairwise comparisons"*, `arXiv:2608.25923v1` (2026).

## Main declarations

- Perron pairs and strong uniqueness: `IsPerronPair`, `isPerronPair_def`, `isPerronPair_iff`,
  `isPrimitive_of_isPosMatrix`, `isIrreducible_of_isPosMatrix`, `perronRoot_pos_of_isPosMatrix`,
  `isPerronPair_perronRoot_perronVec`, `eq_perronRoot_and_exists_pos_smul_of_isPerronPair`,
  `isPosMatrix_transpose`, `isPosMatrix_mul`, `dotProduct_pos_of_isPosVec`,
  `perronRoot_transpose_eq_of_isPosMatrix`,
  `dotProduct_perronVec_transpose_eq_zero_of_mulVec_eq_smul`,
  `not_nonneg_and_not_nonpos_of_eigenpair_lt_perronRoot`,
  `exists_pos_and_exists_neg_of_eigenpair_lt_perronRoot`.
- Saaty consistent projection $\mathcal{R}_{\mathcal{C}}$: `saatyProj`, `saatyProj_def`,
  `saatyProj_apply`, `saatyProj_eq_tensorQuot_of_isPerronPair`, `isConsistentMatrix_saatyProj`,
  `IsPCMatrix.isConsistentMatrix_saatyProj`.
- Positive row-stochastic matrices and Hadamard quotient factorization: `IsRowStochasticPos`,
  `isRowStochasticPos_def`, `isRowStochasticPos_iff`, `IsRowStochasticPos.isPosMatrix`,
  `IsRowStochasticPos.mem_rowStochastic`, `IsRowStochasticPos.sum_row`,
  `mulVec_onesVec_of_isRowStochasticPos`, `isPerronPair_one_onesVec_of_isRowStochasticPos`,
  `perronRoot_eq_one_of_isRowStochasticPos`, `saatyProj_eq_ones_of_isRowStochasticPos`,
  `IsRowStochasticPos.mul`, `exists_isRowStochasticPos_saatyProj_eq`.
- Multiplicatively stochastic matrices and Perron-weighted PC projection: `IsMultStochasticPos`,
  `isMultStochasticPos_def`, `isMultStochasticPos_iff`,
  `pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero`,
  `unweightedPcProj_eq_ones_of_isMultStochasticPos`, `weightedRowMean_pos_of_isPosMatrix`,
  `saatyWeightedPcProj`, `saatyWeightedPcProj_def`, `saatyWeightedPcProj_apply`,
  `isConsistentMatrix_saatyWeightedPcProj`, `saatyWindowing_nonvacuous_witnesses`.

## Source correspondence

Corresponds to `smarzewski_tensor_art_v1.1_arxiv.tex`:
- Section 8:
  - Remark 8.1: `IsPerronPair`, `isPerronPair_perronRoot_perronVec`,
    `eq_perronRoot_and_exists_pos_smul_of_isPerronPair`, `perronRoot_transpose_eq_of_isPosMatrix`,
    `dotProduct_perronVec_transpose_eq_zero_of_mulVec_eq_smul`,
    `not_nonneg_and_not_nonpos_of_eigenpair_lt_perronRoot`,
    `exists_pos_and_exists_neg_of_eigenpair_lt_perronRoot`.
  - Definition 8.1: `saatyProj`,
    `saatyProj_eq_tensorQuot_of_isPerronPair`, `isConsistentMatrix_saatyProj`,
    `IsPCMatrix.isConsistentMatrix_saatyProj`.
  - Example 8.1 (lines 1496–1511): `IsRowStochasticPos`, `mulVec_onesVec_of_isRowStochasticPos`,
    `isPerronPair_one_onesVec_of_isRowStochasticPos`, `perronRoot_eq_one_of_isRowStochasticPos`,
    `saatyProj_eq_ones_of_isRowStochasticPos`, `IsRowStochasticPos.mul`.
  - Proposition 8.1 (`\label{prop:prop-7-3}`, Equation `\label{eq:eq-7-1}`):
    `exists_isRowStochasticPos_saatyProj_eq`.
  - Equation `\label{eq:eq-7-2}` and Example 8.2 (lines 1561–1584): `IsMultStochasticPos`,
    `pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero`,
    `unweightedPcProj_eq_ones_of_isMultStochasticPos`, `weightedRowMean_pos_of_isPosMatrix`.
  - Remark 8.2: `saatyWeightedPcProj`,
    `isConsistentMatrix_saatyWeightedPcProj`.

## Formalization Notes

- In Example 8.2 (line 1575), the weighted condition for $\mathcal{P}_{\mathcal{C}} Q = e \oslash e$
  is printed as $\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j q_{ij} = 0$ without $\ln$, which is
  never satisfied for $n \ge 1$, $\varrho > 0$, and $Q > 0$ (verified in
  `weightedRowMean_pos_of_isPosMatrix`). The intended logarithmic condition
  $\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j \ln q_{ij} = 0$ is proved in
  `pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_25923

/-! ### Section 1: Perron Pairs and Strong Uniqueness -/

/-- A pair $(\lambda, x) \in \mathbb{R} \times \mathbb{R}^n$ is a Perron pair of a matrix
$M \in \mathbb{R}^{n \times n}$ if $\lambda > 0$, $x > 0$, and $M x = \lambda x$. -/
def IsPerronPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : Fin n → ℝ) : Prop :=
  0 < lam ∧ IsPosVec x ∧ M *ᵥ x = lam • x

/-- Unfolded definition of `IsPerronPair`. -/
theorem isPerronPair_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsPerronPair M lam x ↔ 0 < lam ∧ IsPosVec x ∧ M *ᵥ x = lam • x := Iff.rfl

/-- Characterization of `IsPerronPair`. -/
@[simp, grind =] theorem isPerronPair_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {x : Fin n → ℝ} :
    IsPerronPair M lam x ↔ 0 < lam ∧ IsPosVec x ∧ M *ᵥ x = lam • x := Iff.rfl

/-- Every strictly positive matrix $M > 0$ is primitive. -/
theorem isPrimitive_of_isPosMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : M.IsPrimitive := by
  have hM' := isPosMatrix_iff.mp hM
  exact ⟨fun i j ↦ (hM' i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hM' i j⟩

/-- Every strictly positive matrix $M > 0$ is irreducible. -/
theorem isIrreducible_of_isPosMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : M.IsIrreducible :=
  (isPrimitive_of_isPosMatrix hM).isIrreducible

/-- For any strictly positive matrix $M$ in a nonempty dimension $n$, its Perron root
$\lambda_{\max}(M) = \mathrm{perronRoot}\ M$ is strictly positive. -/
theorem perronRoot_pos_of_isPosMatrix {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : 0 < Matrix.perronRoot M := by
  have hM' := isPosMatrix_iff.mp hM
  have hirr := isIrreducible_of_isPosMatrix hM
  have heig := Matrix.mulVec_perronVec hirr
  have hpos := isPosVec_iff.mp (isPosVec_perronVec hM)
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  have hsum_pos : 0 < (M *ᵥ Matrix.perronVec M) i₀ :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hM' i₀ j) (hpos j)) Finset.univ_nonempty
  rw [heig, Pi.smul_apply, smul_eq_mul] at hsum_pos
  exact pos_of_mul_pos_left hsum_pos (hpos i₀).le

/-- For any strictly positive matrix $M$ in a nonempty dimension $n$,
$(\mathrm{perronRoot}\ M, \mathrm{perronVec}\ M)$ is a Perron pair of $M$. -/
theorem isPerronPair_perronRoot_perronVec {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) :
    IsPerronPair M (Matrix.perronRoot M) (Matrix.perronVec M) :=
  (isPerronPair_def _ _ _).mpr ⟨perronRoot_pos_of_isPosMatrix hM, isPosVec_perronVec hM,
    Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix hM)⟩

/-- Uniqueness of the Perron pair: if $(\lambda, x)$ is any Perron pair of a strictly positive
matrix $M > 0$, then $\lambda = \mathrm{perronRoot}\ M$ and $x$ is a positive scalar multiple of
$\mathrm{perronVec}\ M$. -/
theorem eq_perronRoot_and_exists_pos_smul_of_isPerronPair {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) {lam : ℝ} {x : Fin n → ℝ}
    (h : IsPerronPair M lam x) :
    lam = Matrix.perronRoot M ∧ ∃ c : ℝ, 0 < c ∧ x = c • Matrix.perronVec M := by
  obtain ⟨_, hx_pos, heig⟩ := (isPerronPair_def _ _ _).mp h
  have hx' := isPosVec_iff.mp hx_pos
  have hirr := isIrreducible_of_isPosMatrix hM
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hx0 : x ≠ 0 := fun h0 ↦ (hx' i₀).ne' (congrFun h0 i₀)
  have hx_nn : 0 ≤ x := fun i ↦ (hx' i).le
  have hlam : lam = Matrix.perronRoot M :=
    Matrix.eigenvalue_eq_perronRoot_of_nonneg hirr hx_nn hx0 heig
  refine ⟨hlam, ?_⟩
  obtain ⟨c, hc_eq⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hirr (hlam ▸ heig)
  have hv_pos := isPosVec_iff.mp (isPosVec_perronVec hM)
  have hci₀ : 0 < c * Matrix.perronVec M i₀ := by
    have hxi₀ := hx' i₀
    rwa [hc_eq, Pi.smul_apply, smul_eq_mul] at hxi₀
  exact ⟨c, pos_of_mul_pos_left hci₀ (hv_pos i₀).le, hc_eq⟩

/-- The transpose of a strictly positive matrix is strictly positive. -/
theorem isPosMatrix_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosMatrix Mᵀ :=
  isPosMatrix_iff.mpr fun i j ↦ isPosMatrix_iff.mp hM j i

/-- The matrix product of two strictly positive matrices in a nonempty dimension $n$ is strictly
positive. -/
theorem isPosMatrix_mul {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosMatrix A) (hB : IsPosMatrix B) : IsPosMatrix (A * B) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [isPosMatrix_iff]
  intro i j
  exact Finset.sum_pos
    (fun k _ ↦ mul_pos (isPosMatrix_iff.mp hA i k) (isPosMatrix_iff.mp hB k j))
    Finset.univ_nonempty

/-- The inner product $\langle x, y \rangle = x \⬝ᵥ y$ of two strictly positive vectors in a
nonempty dimension $n$ is strictly positive. -/
theorem dotProduct_pos_of_isPosVec {n : ℕ} [NeZero n] {x y : Fin n → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y) : 0 < x ⬝ᵥ y := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  exact Finset.sum_pos
    (fun i _ ↦ mul_pos (isPosVec_iff.mp hx i) (isPosVec_iff.mp hy i)) Finset.univ_nonempty

private lemma dotProduct_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : Fin n → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- A strictly positive matrix $M$ and its transpose $M^T$ have the same Perron root. -/
theorem perronRoot_transpose_eq_of_isPosMatrix {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    Matrix.perronRoot Mᵀ = Matrix.perronRoot M := by
  have hMt := isPosMatrix_transpose hM
  let v := Matrix.perronVec M
  let z := Matrix.perronVec Mᵀ
  have hv : M *ᵥ v = Matrix.perronRoot M • v :=
    Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix hM)
  have hz : Mᵀ *ᵥ z = Matrix.perronRoot Mᵀ • z :=
    Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix hMt)
  have hdot_pos : 0 < v ⬝ᵥ z :=
    dotProduct_pos_of_isPosVec (isPosVec_perronVec hM) (isPosVec_perronVec hMt)
  have hbilin : v ⬝ᵥ (Mᵀ *ᵥ z) = (M *ᵥ v) ⬝ᵥ z := dotProduct_transpose_mulVec M v z
  rw [hz, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hbilin
  exact mul_right_cancel₀ hdot_pos.ne' hbilin

/-- Strong uniqueness orthogonality relation: if $M > 0$, $M y = \lambda y$, and
$\lambda \ne \mathrm{perronRoot}\ M$, then $y$ is orthogonal to the Perron eigenvector $z > 0$ of
$M^T$. -/
theorem dotProduct_perronVec_transpose_eq_zero_of_mulVec_eq_smul {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) {lam : ℝ} {y : Fin n → ℝ}
    (hy : M *ᵥ y = lam • y) (hlam : lam ≠ Matrix.perronRoot M) :
    y ⬝ᵥ Matrix.perronVec Mᵀ = 0 := by
  have hMt := isPosMatrix_transpose hM
  let z := Matrix.perronVec Mᵀ
  have hz : Mᵀ *ᵥ z = Matrix.perronRoot M • z := by
    rw [← perronRoot_transpose_eq_of_isPosMatrix hM]
    exact Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix hMt)
  have hbilin : y ⬝ᵥ (Mᵀ *ᵥ z) = (M *ᵥ y) ⬝ᵥ z := dotProduct_transpose_mulVec M y z
  rw [hz, hy, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hbilin
  have hsub : (lam - Matrix.perronRoot M) * (y ⬝ᵥ z) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam)

/-- If $(\lambda, y)$ is an eigenpair of a strictly positive matrix $M > 0$ with $y \ne 0$ and
$|\lambda| < \mathrm{perronRoot}\ M$, then $y$ is neither entrywise nonnegative nor entrywise
nonpositive. -/
theorem not_nonneg_and_not_nonpos_of_eigenpair_lt_perronRoot {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) {lam : ℝ} {y : Fin n → ℝ}
    (hy0 : y ≠ 0) (hy : M *ᵥ y = lam • y) (hlam : |lam| < Matrix.perronRoot M) :
    ¬ (∀ i, 0 ≤ y i) ∧ ¬ (∀ i, y i ≤ 0) := by
  have hlam_ne : lam ≠ Matrix.perronRoot M := ((le_abs_self lam).trans_lt hlam).ne
  have horth : y ⬝ᵥ Matrix.perronVec Mᵀ = 0 :=
    dotProduct_perronVec_transpose_eq_zero_of_mulVec_eq_smul hM hy hlam_ne
  have hz_pos := isPosVec_iff.mp (isPosVec_perronVec (isPosMatrix_transpose hM))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy0
  constructor
  · intro hnn
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ y i * Matrix.perronVec Mᵀ i :=
      fun i _ ↦ mul_nonneg (hnn i) (hz_pos i).le
    have hk_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp horth k (Finset.mem_univ k)
    exact hk ((mul_eq_zero.mp hk_zero).resolve_right (hz_pos k).ne')
  · intro hnp
    have hneg_orth : ∑ i : Fin n, (-y i) * Matrix.perronVec Mᵀ i = 0 := by
      simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact horth
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (-y i) * Matrix.perronVec Mᵀ i :=
      fun i _ ↦ mul_nonneg (neg_nonneg.mpr (hnp i)) (hz_pos i).le
    have hk_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hneg_orth k (Finset.mem_univ k)
    exact hk (neg_eq_zero.mp ((mul_eq_zero.mp hk_zero).resolve_right (hz_pos k).ne'))

/-- Every nonzero eigenvector $y$ of a strictly positive matrix $M > 0$ corresponding to an
eigenvalue $\lambda$ with $|\lambda| < \mathrm{perronRoot}\ M$ has both a strictly positive
component and a strictly negative component. -/
theorem exists_pos_and_exists_neg_of_eigenpair_lt_perronRoot {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) {lam : ℝ} {y : Fin n → ℝ}
    (hy0 : y ≠ 0) (hy : M *ᵥ y = lam • y) (hlam : |lam| < Matrix.perronRoot M) :
    (∃ i, 0 < y i) ∧ (∃ j, y j < 0) := by
  obtain ⟨hnot_nn, hnot_np⟩ :=
    not_nonneg_and_not_nonpos_of_eigenpair_lt_perronRoot hM hy0 hy hlam
  push Not at hnot_nn hnot_np
  exact ⟨hnot_np, hnot_nn⟩

/-! ### Section 2: Saaty Consistent Projection $\mathcal{R}_{\mathcal{C}}$ -/

/-- The Saaty consistent projection (eigenvector windowing) operator
$\mathcal{R}_{\mathcal{C}} M = x^+ \oslash x^+$ onto the consistent subgroup $\mathcal{C}_n$, where
$x^+ = \mathrm{perronVec}\ M$ is the Perron eigenvector of $M$. -/
noncomputable def saatyProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  tensorQuot (Matrix.perronVec M)

/-- Unfolded definition of `saatyProj`. -/
theorem saatyProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    saatyProj M = tensorQuot (Matrix.perronVec M) := by rfl

/-- Entrywise evaluation of `saatyProj`. -/
@[simp, grind =] theorem saatyProj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    saatyProj M i j = Matrix.perronVec M i / Matrix.perronVec M j := by
  rw [saatyProj_def, tensorQuot_apply]

/-- The Saaty projection $\mathcal{R}_{\mathcal{C}} M$ equals $x \oslash x$ for any Perron pair
$(\lambda, x)$ of a strictly positive matrix $M > 0$. -/
theorem saatyProj_eq_tensorQuot_of_isPerronPair {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) {lam : ℝ} {x : Fin n → ℝ}
    (h : IsPerronPair M lam x) :
    saatyProj M = tensorQuot x := by
  obtain ⟨_, c, hc, rfl⟩ := eq_perronRoot_and_exists_pos_smul_of_isPerronPair hM h
  rw [saatyProj_def, tensorQuot_smul hc.ne']

/-- For any strictly positive matrix $M > 0$, its Saaty projection $\mathcal{R}_{\mathcal{C}} M$
belongs to the consistent matrix group $\mathcal{C}_n$. -/
theorem isConsistentMatrix_saatyProj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsConsistentMatrix (saatyProj M) := by
  rw [saatyProj_def]
  exact isConsistentMatrix_tensorQuot (isPosVec_perronVec hM)

/-- For any PC matrix $M \in \mathcal{M}_n$, its Saaty projection $\mathcal{R}_{\mathcal{C}} M$
belongs to the consistent matrix group $\mathcal{C}_n$. -/
theorem IsPCMatrix.isConsistentMatrix_saatyProj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPCMatrix M) : IsConsistentMatrix (saatyProj M) :=
  Papers.arxiv_2608_25923.isConsistentMatrix_saatyProj hM.isPosMatrix

/-! ### Section 3: Positive Row-Stochastic Matrices and Hadamard Quotient Factorization -/

/-- A matrix $P \in \mathbb{R}^{n \times n}$ is a strictly positive row-stochastic matrix if
$P > 0$ and $P$ belongs to Mathlib's canonical `Matrix.rowStochastic` submonoid. -/
def IsRowStochasticPos {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPosMatrix P ∧ P ∈ Matrix.rowStochastic ℝ (Fin n)

/-- Unfolded definition of `IsRowStochasticPos`. -/
theorem isRowStochasticPos_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsRowStochasticPos P ↔ IsPosMatrix P ∧ P ∈ Matrix.rowStochastic ℝ (Fin n) := Iff.rfl

/-- Characterization of `IsRowStochasticPos` in terms of entrywise positivity and unit row sums. -/
@[simp, grind =] theorem isRowStochasticPos_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsRowStochasticPos P ↔ IsPosMatrix P ∧ ∀ i, ∑ j, P i j = 1 := by
  rw [isRowStochasticPos_def, Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun ⟨hpos, _, hsum⟩ ↦ ⟨hpos, hsum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨hpos, fun i j ↦ (isPosMatrix_iff.mp hpos i j).le, hsum⟩⟩

/-- Every strictly positive row-stochastic matrix is entrywise strictly positive. -/
theorem IsRowStochasticPos.isPosMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) : IsPosMatrix P :=
  ((isRowStochasticPos_def P).mp hP).1

/-- Every strictly positive row-stochastic matrix belongs to `Matrix.rowStochastic`. -/
theorem IsRowStochasticPos.mem_rowStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) : P ∈ Matrix.rowStochastic ℝ (Fin n) :=
  ((isRowStochasticPos_def P).mp hP).2

/-- Every row of a strictly positive row-stochastic matrix sums to $1$. -/
theorem IsRowStochasticPos.sum_row {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) (i : Fin n) : ∑ j, P i j = 1 :=
  Matrix.sum_row_of_mem_rowStochastic hP.mem_rowStochastic i

/-- Every positive row-stochastic matrix $P$ fixes the all-ones vector $e$: $P e = e$. -/
theorem mulVec_onesVec_of_isRowStochasticPos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) : P *ᵥ onesVec n = onesVec n := by
  ext i
  simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, hP.sum_row i]

/-- For every positive row-stochastic matrix $P$, $(1, e)$ is a Perron pair of $P$. -/
theorem isPerronPair_one_onesVec_of_isRowStochasticPos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) : IsPerronPair P 1 (onesVec n) :=
  (isPerronPair_def _ _ _).mpr
    ⟨zero_lt_one, isPosVec_onesVec n, by rw [mulVec_onesVec_of_isRowStochasticPos hP, one_smul]⟩

/-- Every positive row-stochastic matrix $P$ in a nonempty dimension $n$ has Perron root $1$. -/
theorem perronRoot_eq_one_of_isRowStochasticPos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) : Matrix.perronRoot P = 1 :=
  (eq_perronRoot_and_exists_pos_smul_of_isPerronPair hP.isPosMatrix
    (isPerronPair_one_onesVec_of_isRowStochasticPos hP)).1.symm

/-- Saaty's projection maps every positive row-stochastic matrix $P$ to the all-ones matrix
$e \oslash e$, and therefore does not distinguish between any two positive row-stochastic
matrices. -/
theorem saatyProj_eq_ones_of_isRowStochasticPos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) : saatyProj P = tensorQuot (onesVec n) :=
  saatyProj_eq_tensorQuot_of_isPerronPair hP.isPosMatrix
    (isPerronPair_one_onesVec_of_isRowStochasticPos hP)

/-- The product of two strictly positive row-stochastic matrices in a nonempty dimension $n$ is
again strictly positive and row-stochastic. -/
theorem IsRowStochasticPos.mul {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRowStochasticPos P) (hQ : IsRowStochasticPos Q) :
    IsRowStochasticPos (P * Q) :=
  (isRowStochasticPos_def _).mpr
    ⟨isPosMatrix_mul hP.isPosMatrix hQ.isPosMatrix,
      Submonoid.mul_mem _ hP.mem_rowStochastic hQ.mem_rowStochastic⟩

/-- Every strictly positive matrix $M \in \mathbb{R}^{n \times n}$ admits a positive row-stochastic
matrix $P$ such that $\mathcal{R}_{\mathcal{C}} M = (\lambda_{\max}^{-1} M) / P$ entrywise. -/
theorem exists_isRowStochasticPos_saatyProj_eq {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochasticPos P ∧ saatyProj M = hadamardDiv ((Matrix.perronRoot M)⁻¹ • M) P := by
  have hx := isPosVec_iff.mp (isPosVec_perronVec hM)
  have hM' := isPosMatrix_iff.mp hM
  have hlam : 0 < Matrix.perronRoot M := perronRoot_pos_of_isPosMatrix hM
  have heig : M *ᵥ Matrix.perronVec M = Matrix.perronRoot M • Matrix.perronVec M :=
    Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix hM)
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.doobStochastic M (Matrix.perronVec M) (Matrix.perronRoot M)
  have hP_pos : IsPosMatrix P := isPosMatrix_iff.mpr fun i j ↦
    (Matrix.doobStochastic_pos_iff M hx hlam i j).mpr (hM' i j)
  have hP_sum : ∀ i, ∑ j, P i j = 1 :=
    Matrix.sum_doobStochastic_eq_one (fun i ↦ (hx i).ne') hlam.ne' heig
  refine ⟨P, isRowStochasticPos_iff.mpr ⟨hP_pos, hP_sum⟩, ?_⟩
  ext i j
  simp only [saatyProj_apply, hadamardDiv_apply, Matrix.smul_apply, smul_eq_mul, P,
    Matrix.doobStochastic_apply]
  have hxi : Matrix.perronVec M i ≠ 0 := (hx i).ne'
  have hxj : Matrix.perronVec M j ≠ 0 := (hx j).ne'
  have hlam_ne : Matrix.perronRoot M ≠ 0 := hlam.ne'
  have hmij : M i j ≠ 0 := (hM' i j).ne'
  field_simp

/-! ### Section 4: Multiplicatively Stochastic Matrices and Perron-Weighted PC Projection -/

/-- A matrix $Q \in \mathbb{R}^{n \times n}$ is multiplicatively stochastic if $Q > 0$ and the
product of the entries in each row is $1$: $\prod_{j=1}^n q_{ij} = 1$. -/
def IsMultStochasticPos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPosMatrix Q ∧ ∀ i, ∏ j, Q i j = 1

/-- Unfolded definition of `IsMultStochasticPos`. -/
theorem isMultStochasticPos_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsMultStochasticPos Q ↔ IsPosMatrix Q ∧ ∀ i, ∏ j, Q i j = 1 := Iff.rfl

/-- Characterization of `IsMultStochasticPos`. -/
@[simp, grind =] theorem isMultStochasticPos_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    IsMultStochasticPos Q ↔ IsPosMatrix Q ∧ ∀ i, ∏ j, Q i j = 1 := Iff.rfl

/-- If $Q > 0$ has vanishing weighted logarithmic row means
$\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j \ln q_{ij} = 0$ for all $i$, then the weighted PC
projection $\mathcal{P}_{\mathcal{C}} Q$ equals $e \oslash e$. -/
theorem pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero {n : ℕ} {ρ : Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsPosMatrix Q)
    (hrow : ∀ i, weightedRowMean ρ (matrixLog Q) i = 0) :
    pcProj ρ Q = tensorQuot (onesVec n) := by
  rw [pcProj_eq_matrixExp_addConsistentProj_matrixLog ρ hQ, addConsistentProj_def]
  ext i j
  simp only [matrixExp_apply, tensorDiff_apply, hrow i, hrow j, sub_self, Real.exp_zero,
    tensorQuot_apply, onesVec_apply, div_one]

/-- The unweighted PC projection $\mathcal{P}_{\mathcal{C}}$ maps every multiplicatively stochastic
matrix $Q$ to the all-ones matrix $e \oslash e$, and therefore does not distinguish between any two
multiplicatively stochastic matrices. -/
theorem unweightedPcProj_eq_ones_of_isMultStochasticPos {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsMultStochasticPos Q) :
    unweightedPcProj Q = tensorQuot (onesVec n) := by
  obtain ⟨hQ_pos, hQ_prod⟩ := (isMultStochasticPos_def Q).mp hQ
  rw [unweightedPcProj_def]
  refine pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero hQ_pos fun i ↦ ?_
  rw [weightedRowMean_onesVec, rowMean_apply]
  have hlog : ∑ j : Fin n, matrixLog Q i j = 0 := by
    simp only [matrixLog_apply]
    rw [← Real.log_prod (fun j _ ↦ (isPosMatrix_iff.mp hQ_pos i j).ne'), hQ_prod i, Real.log_one]
  rw [hlog, mul_zero]

/-- For a nonempty dimension $n$, positive weights $\varrho > 0$, and a strictly positive matrix
$Q > 0$, every weighted row mean $\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j q_{ij}$ is strictly
positive (and hence never zero). Thus the unweighted-without-logarithm vanishing condition is
vacuous for positive matrices, whereas the logarithmic condition in
`pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero` is the operative hypothesis. -/
theorem weightedRowMean_pos_of_isPosMatrix {n : ℕ} [NeZero n] {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsPosMatrix Q) (i : Fin n) :
    0 < weightedRowMean ρ Q i := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [weightedRowMean_apply]
  refine mul_pos (inv_pos.mpr (weightSum_pos hρ)) ?_
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos (isPosVec_iff.mp hρ j) (isPosMatrix_iff.mp hQ i j)) Finset.univ_nonempty

/-- The Perron-weighted logarithmic PC projection $\mathcal{P}_{\mathcal{C}} M$ formed by choosing
the weight vector $\varrho = x^+ = \mathrm{perronVec}\ M$ in the weighted Frobenius logarithmic
consistent approximation problem. -/
noncomputable def saatyWeightedPcProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  pcProj (Matrix.perronVec M) M

/-- Unfolded definition of `saatyWeightedPcProj`. -/
theorem saatyWeightedPcProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    saatyWeightedPcProj M = pcProj (Matrix.perronVec M) M := by rfl

/-- Entrywise evaluation of `saatyWeightedPcProj`. -/
@[simp, grind =] theorem saatyWeightedPcProj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    saatyWeightedPcProj M i j =
      (∏ k, (M i k / M j k) ^ (Matrix.perronVec M k)) ^ (weightSum (Matrix.perronVec M))⁻¹ := by
  rw [saatyWeightedPcProj_def, pcProj_apply]

/-- For every strictly positive matrix $M > 0$, the Perron-weighted logarithmic PC projection
`saatyWeightedPcProj M` belongs to the consistent matrix group $\mathcal{C}_n$. -/
theorem isConsistentMatrix_saatyWeightedPcProj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsConsistentMatrix (saatyWeightedPcProj M) := by
  rw [saatyWeightedPcProj_def]
  exact isConsistentMatrix_pcProj (Matrix.perronVec M) hM

/-! ### Section 5: Non-Vacuity Witnesses -/

/-- Concrete non-trivial witnesses showing joint satisfiability of the matrix classes studied in
this module: a non-consistent $3 \times 3$ pairwise comparison matrix, a non-constant $2 \times 2$
strictly positive row-stochastic matrix, and a non-constant $2 \times 2$ strictly positive
multiplicatively stochastic matrix. -/
theorem saatyWindowing_nonvacuous_witnesses :
    (∃ M : Matrix (Fin 3) (Fin 3) ℝ, IsPCMatrix M ∧ ¬ IsConsistentMatrix M) ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsRowStochasticPos P ∧ P 0 0 ≠ P 0 1 ∧ P 0 0 ≠ P 1 0) ∧
    (∃ Q : Matrix (Fin 2) (Fin 2) ℝ, IsMultStochasticPos Q ∧ Q 0 0 ≠ Q 0 1 ∧ Q 0 0 ≠ Q 1 0) := by
  refine ⟨?_, ?_, ?_⟩
  · let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 1; (1 / 2 : ℝ), 1, 2; 1, (1 / 2 : ℝ), 1]
    refine ⟨M, ?_, ?_⟩
    · rw [isPCMatrix_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [M]
    · intro hC
      have h02 := (isConsistentMatrix_iff.mp hC).2 0 1 2
      norm_num [M] at h02
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), (3 / 4 : ℝ); (2 / 3 : ℝ), (1 / 3 : ℝ)]
    refine ⟨P, ?_, by norm_num [P], by norm_num [P]⟩
    rw [isRowStochasticPos_iff, isPosMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · fin_cases i <;> simp only [Fin.sum_univ_two] <;> norm_num [P]
  · let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), (1 / 2 : ℝ); (3 : ℝ), (1 / 3 : ℝ)]
    refine ⟨Q, ?_, by norm_num [Q], by norm_num [Q]⟩
    rw [isMultStochasticPos_iff, isPosMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [Q]
    · fin_cases i <;> simp only [Fin.prod_univ_two] <;> norm_num [Q]

end Papers.arxiv_2608_25923
