module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

/-!
# Low-Rank Density Matrix Truncation and Completely Positive Kraus Maps

This module formalizes the density-matrix SVD rank compression theory, trace normalization,
inexact tensor-train linear-combination perturbation bounds, and complete positivity of low-rank
truncation superoperators from `arXiv:2605.01494v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01494.vecNorm2`, `Papers.arxiv_2605_01494.colNorm2`: Euclidean vector
  $\ell^2$-norm and matrix column $\ell^2$-norm, together with trace-normalization identities
  `trace_mul_conjTranspose_eq_frobenius_norm_sq` and `frobenius_norm_sq_eq_sum_colNorm2_sq`.
* `Papers.arxiv_2605_01494.leadingCols`, `Papers.arxiv_2605_01494.exactSVDFactor`:
  leading-$r$ column slice $V_r$ and exact SVD factor $\tilde{X}^{\mathrm{exact}} = X V_r$,
  Gram eigendecomposition `conjTranspose_mul_self_eq_of_isUnitaryFullSVD`, exact Frobenius tail
  formula `frobenius_norm_sub_exactSVDFactor_eq`, universal squared-singular-value upper
  bound `frobenius_norm_sub_exactSVDFactor_le_sum_sq`, and positive-rank strict-inequality witness
  `frobenius_norm_sub_exactSVDFactor_ne_sum_sq_fin_three_rank_one`.
* `Papers.arxiv_2605_01494.frobenius_norm_vecMulVec`,
  `Papers.arxiv_2605_01494.frobenius_norm_add_vecMulVec_sub_le`,
  `Papers.arxiv_2605_01494.frobenius_norm_add_vecMulVec_sub_eq_of_smul`,
  `Papers.arxiv_2605_01494.frobenius_norm_tt_perturbation_le`,
  `Papers.arxiv_2605_01494.frobenius_norm_svd_and_tt_truncation_le`: outer-product Frobenius
  identities, sharp single-column perturbation bound with attainment, and multi-column
  tensor-train perturbation and total density-matrix truncation error bounds.
* `Papers.arxiv_2605_01494.truncSelectMatrix`, `Papers.arxiv_2605_01494.singleKrausMap`,
  `Papers.arxiv_2605_01494.rawTruncKrausOp`, `Papers.arxiv_2605_01494.svdTruncKrausOp`,
  `Papers.arxiv_2605_01494.svdTruncRank`: Kraus selection operator, full-column-rank and
  universal right-singular-frame completely positive truncation theorems, SVD Moore–Penrose
  pseudoinverse formula `pinv_eq_of_isUnitaryFullSVD`, and minimal SVD rank selector.

## Source correspondence

Corresponds to `arXiv:2605.01494v1` (`main.tex`):
* Section 3 (Eq. (3.6)) and Section 4.2 (`\label{sec:rank-truncation}`, Eqs. (4.2)–(4.4)): Gram
  eigendecomposition $X^\dagger X =
  V \Sigma^2 V^\dagger$, exact SVD factor $\tilde{X}^{\mathrm{exact}} = X V_r$, Frobenius tail
  identity and upper bound, and inexact linear-combination error bounds.
* Section 4.3 (`\label{sec:truncation-is-CP}`, Eqs. (4.5)–(4.6)): Kraus representation of
  density-matrix truncation and complete positivity.
* Section 4.6: trace normalization $\mathrm{Tr}(V V^\dagger) = \|V\|_F^2 = \sum_i \|v_i\|_2^2$.

## Formalization Notes

Two statement discrepancies in `arXiv:2605.01494v1` are documented with standing-assumption
unit-trace positive-semidefinite density-matrix counterexamples and sharp repaired theorems:
1. In Section 3, Eq. (3.6), $\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F$ equals
   $\bigl(\sum_{i > \tilde{r}} \sigma_i^4\bigr)^{1/2}$ (the Schatten-$2$ norm of the discarded
   tail, bounded above by the trace-norm tail $\sum_{i > \tilde{r}} \sigma_i^2$ used in
   Eq. (4.4)) rather than $\sum_{i > \tilde{r}} \sigma_i^2$; see
   `frobenius_norm_sub_exactSVDFactor_ne_sum_sq_fin_two`.
2. In Section 4.3, $G = \tilde{X} D X^+$ satisfies $G (X X^\dagger) G^\dagger =
   \tilde{X}\tilde{X}^\dagger$ when $X$ has full column rank (`singleKrausMap_rawTruncKrausOp`),
   whereas for rank-deficient $X$ (such as wide stage matrices with $R > N$ or linearly
   dependent columns) $X^+ X$ is an orthogonal projection rather than $I_R$ and can fail to fix
   coordinate columns (`singleKrausMap_rawTruncKrausOp_ne_fin_two`); inserting $V^\dagger$ yields
   $G = \tilde{X} D V^\dagger X^+$, which maps $X X^\dagger$ to $\tilde{X}\tilde{X}^\dagger$ for
   every matrix $X$ whenever the $r$ retained singular values are positive
   (`singleKrausMap_svdTruncKrausOp`).
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder

namespace Papers.arxiv_2605_01494

/-! ### 1. Euclidean Vector/Column $\ell^2$-Norms, Trace Normalization, and Outer Products -/

section VectorNorms

variable {ι : Type*} [Fintype ι]

/-- Euclidean $\ell^2$-norm $\|v\|_2 = \bigl(\sum_i \|v_i\|^2\bigr)^{1/2}$ of a complex vector
`v : ι → ℂ`, defined as the norm of `WithLp.toLp 2 v` in `EuclideanSpace ℂ ι`. -/
def vecNorm2 (v : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

/-- Definitional characterization of `vecNorm2` via `EuclideanSpace ℂ ι`. -/
theorem vecNorm2_def (v : ι → ℂ) :
    vecNorm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ :=
  rfl

/-- Explicit coordinate-sum formula $\|v\|_2 = \sqrt{\sum_i \|v_i\|^2}$ for `vecNorm2`. -/
theorem vecNorm2_eq_sqrt_sum (v : ι → ℂ) :
    vecNorm2 v = Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) :=
  EuclideanSpace.norm_eq (WithLp.toLp 2 v)

@[simp, grind =]
theorem vecNorm2_sq (v : ι → ℂ) :
    vecNorm2 v ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)

@[simp]
theorem vecNorm2_nonneg (v : ι → ℂ) : 0 ≤ vecNorm2 v :=
  norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ ι)

@[simp, grind =]
theorem vecNorm2_zero : vecNorm2 (0 : ι → ℂ) = 0 := by
  simp [vecNorm2_def]

@[simp, grind =]
theorem vecNorm2_eq_zero_iff {v : ι → ℂ} : vecNorm2 v = 0 ↔ v = 0 := by
  rw [vecNorm2_def, norm_eq_zero]
  exact ⟨congrArg WithLp.ofLp, fun h ↦ by subst h; rfl⟩

@[simp, grind =]
theorem vecNorm2_neg (v : ι → ℂ) : vecNorm2 (-v) = vecNorm2 v := by
  change ‖-(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = _
  exact norm_neg _

@[simp, grind =]
theorem vecNorm2_star (v : ι → ℂ) : vecNorm2 (star v) = vecNorm2 v := by
  rw [vecNorm2_eq_sqrt_sum, vecNorm2_eq_sqrt_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

@[simp, grind =]
theorem vecNorm2_smul (c : ℂ) (v : ι → ℂ) : vecNorm2 (c • v) = ‖c‖ * vecNorm2 v := by
  change ‖c • (WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = _
  exact norm_smul c _

/-- Triangle inequality for `vecNorm2`. -/
theorem vecNorm2_add_le (u v : ι → ℂ) : vecNorm2 (u + v) ≤ vecNorm2 u + vecNorm2 v :=
  norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v)

end VectorNorms

section ColumnNorms

variable {ι κ : Type*} [Fintype ι]

/-- Euclidean $\ell^2$-norm $\|A_{:,j}\|_2$ of the $j$-th column of `A : Matrix ι κ ℂ`. -/
def colNorm2 (A : Matrix ι κ ℂ) (j : κ) : ℝ :=
  vecNorm2 fun i ↦ A i j

/-- Definitional expansion of `colNorm2`. -/
theorem colNorm2_def (A : Matrix ι κ ℂ) (j : κ) :
    colNorm2 A j = vecNorm2 fun i ↦ A i j :=
  rfl

/-- Explicit coordinate-sum formula for `colNorm2`. -/
theorem colNorm2_eq_sqrt_sum (A : Matrix ι κ ℂ) (j : κ) :
    colNorm2 A j = Real.sqrt (∑ i : ι, ‖A i j‖ ^ 2) :=
  vecNorm2_eq_sqrt_sum _

@[simp, grind =]
theorem colNorm2_sq (A : Matrix ι κ ℂ) (j : κ) :
    colNorm2 A j ^ 2 = ∑ i : ι, ‖A i j‖ ^ 2 :=
  vecNorm2_sq _

@[simp]
theorem colNorm2_nonneg (A : Matrix ι κ ℂ) (j : κ) : 0 ≤ colNorm2 A j :=
  vecNorm2_nonneg _

@[simp, grind =]
theorem colNorm2_zero (j : κ) : colNorm2 (0 : Matrix ι κ ℂ) j = 0 :=
  vecNorm2_zero

@[simp, grind =]
theorem colNorm2_smul (c : ℂ) (A : Matrix ι κ ℂ) (j : κ) :
    colNorm2 (c • A) j = ‖c‖ * colNorm2 A j :=
  vecNorm2_smul c _

end ColumnNorms

section MatrixFrobeniusAndOuter

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Frobenius norm of a matrix equals the sum of squared Euclidean norms of its
columns. -/
theorem frobenius_norm_sq_eq_sum_colNorm2_sq (A : Matrix ι κ ℂ) :
    ‖A‖ ^ 2 = ∑ j : κ, colNorm2 A j ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colNorm2_sq]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.normSq_eq_norm_sq (A i j)

/-- Trace identity $\mathrm{Tr}(A A^\dagger) = \|A\|_F^2$ underlying density-matrix trace
normalization $\rho = V V^\dagger \mapsto V / \|V\|_F$. -/
theorem trace_mul_conjTranspose_eq_frobenius_norm_sq (A : Matrix ι κ ℂ) :
    (A * Aᴴ).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Rescaling a nonzero factor $V$ by $\|V\|_F^{-1}$ produces a positive-semidefinite Hermitian
density matrix $\rho = V' (V')^\dagger$ of unit trace. -/
theorem trace_smul_inv_frobenius_norm_mul_conjTranspose {V : Matrix ι κ ℂ} (hV : V ≠ 0) :
    let V' : Matrix ι κ ℂ := ((‖V‖⁻¹ : ℝ) : ℂ) • V
    (V' * V'ᴴ).PosSemidef ∧ (V' * V'ᴴ).IsHermitian ∧ (V' * V'ᴴ).trace = 1 := by
  intro V'
  have hnorm : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hV
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose V',
    Matrix.isHermitian_mul_conjTranspose_self V', ?_⟩
  rw [trace_mul_conjTranspose_eq_frobenius_norm_sq]
  have hV'norm : ‖V'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg V)),
      inv_mul_cancel₀ hnorm]
  rw [hV'norm, one_pow, Complex.ofReal_one]

/-- Frobenius norm of a rank-one outer product: $\|u w^\dagger\|_F = \|u\|_2 \|w\|_2$. -/
theorem frobenius_norm_vecMulVec (u : ι → ℂ) (w : κ → ℂ) :
    ‖Matrix.vecMulVec u (star w)‖ = vecNorm2 u * vecNorm2 w := by
  have hsq : ‖Matrix.vecMulVec u (star w)‖ ^ 2 = (vecNorm2 u * vecNorm2 w) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, mul_pow, vecNorm2_sq, vecNorm2_sq,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.vecMulVec_apply, Complex.normSq_mul, Pi.star_apply, RCLike.star_def,
      Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (vecNorm2_nonneg u) (vecNorm2_nonneg w))).mp hsq

end MatrixFrobeniusAndOuter

/-- Outer-product expansion $A A^\dagger = \sum_j a_j a_j^\dagger$ of a factorized density matrix
in terms of its columns. -/
theorem mul_conjTranspose_eq_sum_vecMulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) :
    A * Aᴴ = ∑ j : κ, Matrix.vecMulVec (fun i ↦ A i j) (star fun i ↦ A i j) := by
  ext m n
  rw [Matrix.mul_apply, Matrix.sum_apply]
  rfl

/-- Self outer-product Frobenius identity $\|u u^\dagger\|_F = \|u\|_2^2$. -/
@[simp, grind =]
theorem frobenius_norm_vecMulVec_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    ‖Matrix.vecMulVec u (star u)‖ = vecNorm2 u ^ 2 := by
  rw [frobenius_norm_vecMulVec, sq]

/-! ### 2. Gram Eigendecomposition and Exact SVD Density-Matrix Rank Truncation -/

section ExactSVDTruncation

/-- Right Gram eigendecomposition $X^\dagger X = V \Sigma^2 V^\dagger$ associated with any full
unitary singular value decomposition $X = U \Sigma V^\dagger$. -/
theorem conjTranspose_mul_self_eq_of_isUnitaryFullSVD {N R : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) :
    Xᴴ * X =
      (V : Matrix (Fin R) (Fin R) ℂ) *
        Matrix.diagonal (fun j : Fin R ↦
          if h : j.1 < min N R then ((σ ⟨j.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) *
        (V : Matrix (Fin R) (Fin R) ℂ)ᴴ := by
  have hgram := Matrix.conjTranspose_mul_self_mul_eq_of_isUnitaryFullSVD hSVD
  have hVV : (V : Matrix (Fin R) (Fin R) ℂ) * (V : Matrix (Fin R) (Fin R) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hdiag :
      (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)))ᴴ * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) =
        Matrix.diagonal (fun j : Fin R ↦
          if h : j.1 < min N R then ((σ ⟨j.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) := by
    rw [Matrix.conjTranspose_rectDiagMatrix_mul]
    congr 1; funext j
    split_ifs with h
    · simp [RCLike.star_def, sq]
    · rfl
  calc Xᴴ * X
      = (Xᴴ * X) * ((V : Matrix (Fin R) (Fin R) ℂ) * (V : Matrix (Fin R) (Fin R) ℂ)ᴴ) := by
          rw [hVV, Matrix.mul_one]
    _ = ((Xᴴ * X) * (V : Matrix (Fin R) (Fin R) ℂ)) * (V : Matrix (Fin R) (Fin R) ℂ)ᴴ := by
          rw [← Matrix.mul_assoc]
    _ = (V : Matrix (Fin R) (Fin R) ℂ) *
          Matrix.diagonal (fun j : Fin R ↦
            if h : j.1 < min N R then ((σ ⟨j.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) *
          (V : Matrix (Fin R) (Fin R) ℂ)ᴴ := by
          rw [hgram]; congr 2

/-- Left Gram eigendecomposition $X X^\dagger = U \Sigma \Sigma^\dagger U^\dagger$ associated
with any full unitary singular value decomposition $X = U \Sigma V^\dagger$. -/
theorem self_mul_conjTranspose_eq_of_isUnitaryFullSVD {N R : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) :
    X * Xᴴ =
      (U : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun i : Fin N ↦
          if h : i.1 < min N R then ((σ ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have hgram := Matrix.mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hSVD
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hdiag :
      Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) * (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)))ᴴ =
        Matrix.diagonal (fun i : Fin N ↦
          if h : i.1 < min N R then ((σ ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) := by
    rw [Matrix.rectDiagMatrix_mul_conjTranspose]
    congr 1; funext i
    split_ifs with h
    · simp [RCLike.star_def, sq]
    · rfl
  calc X * Xᴴ
      = (X * Xᴴ) * ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
          rw [hUU, Matrix.mul_one]
    _ = ((X * Xᴴ) * (U : Matrix (Fin N) (Fin N) ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
          rw [← Matrix.mul_assoc]
    _ = (U : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun i : Fin N ↦
            if h : i.1 < min N R then ((σ ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
          rw [hgram]; congr 2

/-- Leading-$r$ column submatrix $V(:, :r)$ of a matrix $V$ with $R$ columns when $r \le R$. -/
def leadingCols {M R r : ℕ} (V : Matrix (Fin M) (Fin R) ℂ) (hr : r ≤ R) :
    Matrix (Fin M) (Fin r) ℂ :=
  V.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `leadingCols`. -/
theorem leadingCols_def {M R r : ℕ} (V : Matrix (Fin M) (Fin R) ℂ) (hr : r ≤ R) :
    leadingCols V hr = V.submatrix id (Fin.castLE hr) :=
  rfl

@[simp, grind =]
theorem leadingCols_apply {M R r : ℕ} (V : Matrix (Fin M) (Fin R) ℂ) (hr : r ≤ R)
    (m : Fin M) (i : Fin r) :
    leadingCols V hr m i = V m (Fin.castLE hr i) :=
  rfl

/-- Exact rank-$r$ SVD factor $\tilde{X}^{\mathrm{exact}} = X V_r$ obtained by forming the
leading-$r$ right-singular linear combinations of the columns of $X$. -/
def exactSVDFactor {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (V : Matrix (Fin R) (Fin R) ℂ) (hr : r ≤ R) : Matrix (Fin N) (Fin r) ℂ :=
  X * leadingCols V hr

/-- Definitional expansion of `exactSVDFactor`. -/
theorem exactSVDFactor_def {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (V : Matrix (Fin R) (Fin R) ℂ) (hr : r ≤ R) :
    exactSVDFactor X V hr = X * leadingCols V hr :=
  rfl

@[simp, grind =]
theorem exactSVDFactor_apply {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (V : Matrix (Fin R) (Fin R) ℂ) (hr : r ≤ R) (m : Fin N) (i : Fin r) :
    exactSVDFactor X V hr m i = ∑ j : Fin R, X m j * V j (Fin.castLE hr i) := by
  rw [exactSVDFactor_def, Matrix.mul_apply]
  rfl

/-- Column linear-combination identity $\tilde{x}_i^{\mathrm{exact}} = \sum_{j=1}^R V(j, i) x_j$
for the $i$-th column of `exactSVDFactor`. -/
theorem exactSVDFactor_col {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (V : Matrix (Fin R) (Fin R) ℂ) (hr : r ≤ R) (i : Fin r) :
    (fun m ↦ exactSVDFactor X V hr m i) =
      ∑ j : Fin R, V j (Fin.castLE hr i) • (fun m ↦ X m j) := by
  ext m
  simp [Finset.sum_apply, mul_comm]

/-- For a full unitary SVD $X = U \Sigma V^\dagger$ and $r \le \min(N, R)$, the exact factor
`exactSVDFactor X V hrR` equals $U_r \Sigma_r$. -/
theorem exactSVDFactor_eq_leadingCols_mul_diagonal {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R) :
    exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ) (hr.trans (Nat.min_le_right N R)) =
      leadingCols (U : Matrix (Fin N) (Fin N) ℂ) (hr.trans (Nat.min_le_left N R)) *
        Matrix.diagonal (fun i : Fin r ↦ (σ (Fin.castLE hr i) : ℂ)) := by
  obtain ⟨_, _, hX⟩ := (Matrix.isUnitaryFullSVD_def X U σ V).mp hSVD
  have hrN : r ≤ N := hr.trans (Nat.min_le_left N R)
  have hrR : r ≤ R := hr.trans (Nat.min_le_right N R)
  let Umat : Matrix (Fin N) (Fin N) ℂ := U
  have hX' : X = Umat * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin R) (Fin R) ℂ)ᴴ := hX
  have hVV : (V : Matrix (Fin R) (Fin R) ℂ)ᴴ * (V : Matrix (Fin R) (Fin R) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have hVlead :
      (V : Matrix (Fin R) (Fin R) ℂ)ᴴ * leadingCols (V : Matrix (Fin R) (Fin R) ℂ) hrR =
        Matrix.of fun (j : Fin R) (i : Fin r) ↦ if j.1 = i.1 then 1 else 0 := by
    ext j i
    have hij := congrFun (congrFun hVV j) (Fin.castLE hrR i)
    simp only [Matrix.mul_apply, leadingCols_apply, Matrix.of_apply] at hij ⊢
    rw [hij, Matrix.one_apply]
    by_cases hji : j.1 = i.1
    · have hfin : j = Fin.castLE hrR i := Fin.ext hji
      simp [hfin]
    · have hfin : j ≠ Fin.castLE hrR i := fun h ↦ hji (congrArg Fin.val h)
      simp [hji, hfin]
  change exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ) hrR =
    leadingCols Umat hrN * Matrix.diagonal (fun i : Fin r ↦ (σ (Fin.castLE hr i) : ℂ))
  rw [exactSVDFactor_def, hX', Matrix.mul_assoc, hVlead, Matrix.mul_assoc]
  ext m i
  rw [Matrix.mul_apply, Matrix.mul_diagonal, leadingCols_apply]
  have hinner : ∀ k : Fin N,
      (Matrix.rectDiagMatrix (fun l ↦ (σ l : ℂ)) *
        Matrix.of fun (j : Fin R) (i' : Fin r) ↦ if j.1 = i'.1 then (1 : ℂ) else 0) k i =
        if k.1 = i.1 then (σ (Fin.castLE hr i) : ℂ) else 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Matrix.rectDiagMatrix_apply, Matrix.of_apply]
    by_cases hki : k.1 = i.1
    · rw [Finset.sum_eq_single (Fin.castLE hrR i)]
      · simp [hki]; rfl
      · intro j _ hj
        have hji : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
        simp [hji]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hki, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j.1 = i.1
      · have hkj : k.1 ≠ j.1 := fun h ↦ hki (h.trans hji)
        simp [hkj]
      · simp [hji]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Fin.castLE hrN i)]
  · simp
  · intro k _ hk
    have hki : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
    simp [hki]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Each column $\tilde{x}_i^{\mathrm{exact}}$ of `exactSVDFactor` equals $\sigma_i u_i$. -/
theorem exactSVDFactor_col_eq_smul_col_U {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R) (i : Fin r) :
    (fun m ↦ exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ)
      (hr.trans (Nat.min_le_right N R)) m i) =
      (σ (Fin.castLE hr i) : ℂ) • fun m ↦
        (U : Matrix (Fin N) (Fin N) ℂ) m (Fin.castLE (hr.trans (Nat.min_le_left N R)) i) := by
  ext m
  rw [exactSVDFactor_eq_leadingCols_mul_diagonal hSVD hr, Matrix.mul_diagonal, leadingCols_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Each column of a unitary matrix has unit Euclidean $\ell^2$-norm. -/
private lemma colNorm2_of_mem_unitaryGroup {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (j : Fin M) :
    colNorm2 U j = 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hdiag := congrArg Complex.re (congrFun (congrFun hUU j) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hdiag
  have hsq : colNorm2 U j ^ 2 = 1 ^ 2 := by
    rw [colNorm2_sq, one_pow, ← hdiag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  exact (sq_eq_sq₀ (colNorm2_nonneg U j) zero_le_one).mp hsq

/-- Euclidean $\ell^2$-norm of the $i$-th column of `exactSVDFactor` equals $\sigma_i$. -/
theorem colNorm2_exactSVDFactor {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R) (i : Fin r) :
    colNorm2 (exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ)
      (hr.trans (Nat.min_le_right N R))) i = σ (Fin.castLE hr i) := by
  obtain ⟨hσ, _, _⟩ := (Matrix.isUnitaryFullSVD_def X U σ V).mp hSVD
  rw [colNorm2_def, exactSVDFactor_col_eq_smul_col_U hSVD hr i, vecNorm2_smul]
  have hcol : vecNorm2 (fun m ↦ (U : Matrix (Fin N) (Fin N) ℂ) m
      (Fin.castLE (hr.trans (Nat.min_le_left N R)) i)) = 1 :=
    colNorm2_of_mem_unitaryGroup U.2 _
  rw [hcol, mul_one, Complex.norm_real, Real.norm_of_nonneg (hσ _)]

/-- Spectral representation of the density-matrix residual $X X^\dagger - \tilde{X}_{\mathrm{ex}}
\tilde{X}_{\mathrm{ex}}^\dagger$ in the left-singular basis $U$. -/
theorem sub_exactSVDFactor_mul_conjTranspose_eq {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R) :
    let X_ex := exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ) (hr.trans (Nat.min_le_right N R))
    X * Xᴴ - X_ex * X_exᴴ =
      (U : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun i : Fin N ↦
          if h : i.1 < min N R then
            if r ≤ i.1 then ((σ ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0
          else 0) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  intro X_ex
  have hrN : r ≤ N := hr.trans (Nat.min_le_left N R)
  let Umat : Matrix (Fin N) (Fin N) ℂ := U
  have hXex : X_ex * X_exᴴ =
      Umat *
        Matrix.diagonal (fun i : Fin N ↦
          if h : i.1 < r then ((σ ⟨i.1, Nat.lt_of_lt_of_le h hr⟩ ^ 2 : ℝ) : ℂ) else 0) *
        Umatᴴ := by
    have hfac : X_ex =
        leadingCols Umat hrN * Matrix.diagonal (fun i : Fin r ↦ (σ (Fin.castLE hr i) : ℂ)) :=
      exactSVDFactor_eq_leadingCols_mul_diagonal hSVD hr
    rw [hfac]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, Matrix.mul_diagonal, leadingCols_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hrN)))]
    · rw [Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hrN hxy]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (Fin.castLE hrN k).1 < r := k.2
      rw [dite_eq_left hk]
      simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
      change Umat a (Fin.castLE hrN k) * (σ (Fin.castLE hr k) : ℂ) *
          ((starRingEnd ℂ) (Umat b (Fin.castLE hrN k)) * (σ (Fin.castLE hr k) : ℂ)) =
        Umat a (Fin.castLE hrN k) * (σ (Fin.castLE hr k) : ℂ) ^ 2 *
          (starRingEnd ℂ) (Umat b (Fin.castLE hrN k))
      ring
    · intro x _ hx
      have hnot : ¬ x.1 < r := fun hlt ↦
        hx (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [dite_eq_right hnot, mul_zero, zero_mul]
  rw [self_mul_conjTranspose_eq_of_isUnitaryFullSVD hSVD, hXex, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
    by_cases hmin : i.1 < min N R
    · by_cases hri : r ≤ i.1
      · have hnot : ¬ i.1 < r := Nat.not_lt.mpr hri
        simp [hmin, hri, hnot]
      · have hlt : i.1 < r := Nat.lt_of_not_ge hri
        simp [hmin, hri, hlt]
    · have hnot : ¬ i.1 < r := fun hlt ↦ hmin (Nat.lt_of_lt_of_le hlt hr)
      simp [hmin, hnot]
  · simp [hij]

/-- Exact Frobenius tail error formula for rank-$r$ SVD truncation of a factorized density matrix
$\rho = X X^\dagger$: $\|X X^\dagger - \tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F
= \bigl(\sum_{i \ge r} \sigma_i^4\bigr)^{1/2}$. -/
theorem frobenius_norm_sub_exactSVDFactor_eq {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R) :
    let X_ex := exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ) (hr.trans (Nat.min_le_right N R))
    ‖X * Xᴴ - X_ex * X_exᴴ‖ =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1), σ i ^ 4) := by
  intro X_ex
  let d : Fin N → ℂ := fun i ↦
    if h : i.1 < min N R then
      if r ≤ i.1 then ((σ ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0
    else 0
  let Umat : Matrix (Fin N) (Fin N) ℂ := U
  have hUU : Umatᴴ * Umat = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : ‖X * Xᴴ - X_ex * X_exᴴ‖ ^ 2 = ‖Matrix.diagonal d‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← trace_mul_conjTranspose_eq_frobenius_norm_sq,
      ← trace_mul_conjTranspose_eq_frobenius_norm_sq]
    have hres : X * Xᴴ - X_ex * X_exᴴ = Umat * Matrix.diagonal d * Umatᴴ :=
      sub_exactSVDFactor_mul_conjTranspose_eq hSVD hr
    rw [hres]
    calc (Umat * Matrix.diagonal d * Umatᴴ * (Umat * Matrix.diagonal d * Umatᴴ)ᴴ).trace
        = (Umat * (Matrix.diagonal d * (Umatᴴ * Umat) * (Matrix.diagonal d)ᴴ) * Umatᴴ).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = (Umat * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * Umatᴴ).trace := by
            rw [hUU, Matrix.mul_one]
      _ = (Umatᴴ * (Umat * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ))).trace :=
            Matrix.trace_mul_comm _ Umatᴴ
      _ = ((Umatᴴ * Umat) * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ)).trace := by
            rw [← Matrix.mul_assoc]
      _ = (Matrix.diagonal d * (Matrix.diagonal d)ᴴ).trace := by
            rw [hUU, Matrix.one_mul]
  have hdiag_sq : ‖Matrix.diagonal d‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1), σ i ^ 4 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hrow : ∀ i : Fin N, (∑ j : Fin N, Complex.normSq (Matrix.diagonal d i j)) =
        Complex.normSq (d i) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Matrix.diagonal_apply_ne _ hji.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hrow]
    have hminN : min N R ≤ N := Nat.min_le_left N R
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hminN)))]
    · rw [Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hminN hxy, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [d, Fin.val_castLE, dite_eq_left k.2]
      split_ifs with hrk
      · rw [Complex.normSq_ofReal]
        ring
      · simp
    · intro x _ hx
      have hnot : ¬ x.1 < min N R := fun hlt ↦
        hx (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      dsimp only [d]
      rw [dite_eq_right hnot, Complex.normSq_zero]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, hdiag_sq]

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, f a ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
    have hx : 0 ≤ f x := hf x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ a ∈ t, f a :=
      Finset.sum_nonneg fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    have hi := ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    nlinarith

/-- Universal squared-singular-value (trace-norm) upper bound on the exact SVD density-matrix
truncation error: $\|X X^\dagger - \tilde{X}_{\mathrm{ex}}\tilde{X}_{\mathrm{ex}}^\dagger\|_F
\le \sum_{i \ge r} \sigma_i^2$. -/
theorem frobenius_norm_sub_exactSVDFactor_le_sum_sq {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R) :
    let X_ex := exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ) (hr.trans (Nat.min_le_right N R))
    ‖X * Xᴴ - X_ex * X_exᴴ‖ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1), σ i ^ 2 := by
  intro X_ex
  rw [frobenius_norm_sub_exactSVDFactor_eq hSVD hr]
  let S := Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1)
  have hrew : (∑ i ∈ S, σ i ^ 4) = ∑ i ∈ S, (σ i ^ 2) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : 0 ≤ ∑ i ∈ S, σ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (σ i)
  rw [hrew, ← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (sum_sq_le_sq_sum_of_nonneg S fun i _ ↦ sq_nonneg (σ i))

/-- Standing-assumption counterexample showing that the Frobenius tail error is strictly smaller
than $\sum_{i > r} \sigma_i^2$ when multiple nonzero singular values are discarded: for the
maximally mixed $2 \times 2$ unit-trace density matrix $\rho = \tfrac{1}{2} I_2 = X X^\dagger$
with $X = 2^{-1/2} I_2$, $\sigma = (2^{-1/2}, 2^{-1/2})$, and $r = 0$, the Frobenius error is
$2^{-1/2}$ whereas $\sum_{i=1}^2 \sigma_i^2 = 1$. -/
theorem frobenius_norm_sub_exactSVDFactor_ne_sum_sq_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let V : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let σ : Fin (min 2 2) → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
    let X_ex : Matrix (Fin 2) (Fin 0) ℂ :=
      exactSVDFactor X (V : Matrix (Fin 2) (Fin 2) ℂ) (Nat.zero_le 2)
    (X * Xᴴ).PosSemidef ∧ (X * Xᴴ).IsHermitian ∧ (X * Xᴴ).trace = 1 ∧
      Matrix.IsUnitaryFullSVD X U σ V ∧
      ‖X * Xᴴ - X_ex * X_exᴴ‖ = (Real.sqrt 2)⁻¹ ∧
      (∑ i : Fin (min 2 2), σ i ^ 2) = 1 ∧
      ‖X * Xᴴ - X_ex * X_exᴴ‖ ≠ ∑ i : Fin (min 2 2), σ i ^ 2 := by
  intro X U V σ X_ex
  have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hXX : X * Xᴴ = (((1 / 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [X]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
      Complex.conj_ofReal, smul_mul_assoc, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, ← sq, hsq2]
  have htr : (X * Xᴴ).trace = 1 := by
    rw [hXX, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hSVD : Matrix.IsUnitaryFullSVD X U σ V := by
    refine (Matrix.isUnitaryFullSVD_def X U σ V).mpr ⟨fun _ ↦ by positivity, fun _ _ _ ↦ le_rfl, ?_⟩
    ext i j
    simp only [X, U, V, σ, OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.rectDiagMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  have hnorm : ‖X * Xᴴ - X_ex * X_exᴴ‖ = (Real.sqrt 2)⁻¹ := by
    have h0 : (0 : ℕ) ≤ min 2 2 := Nat.zero_le _
    have hf := frobenius_norm_sub_exactSVDFactor_eq hSVD h0
    have hfilt : Finset.univ.filter (fun i : Fin (min 2 2) ↦ 0 ≤ i.1) = Finset.univ := by
      ext i; simp
    change ‖X * Xᴴ - X_ex * X_exᴴ‖ = _ at hf
    rw [hf, hfilt]
    have h4 : ∑ _i : Fin (min 2 2), σ _i ^ 4 = (1 / 2 : ℝ) := by
      change ∑ _i : Fin 2, ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = (1 / 2 : ℝ)
      rw [Fin.sum_univ_two]
      have hp4 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
        calc ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) ^ 2 := by ring
          _ = 1 / 4 := by rw [hsq2]; norm_num
      rw [hp4]; norm_num
    rw [h4, one_div, Real.sqrt_inv]
  have hsum : (∑ i : Fin (min 2 2), σ i ^ 2) = 1 := by
    change ∑ _i : Fin 2, ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1
    rw [Fin.sum_univ_two, hsq2]
    norm_num
  have hne : ‖X * Xᴴ - X_ex * X_exᴴ‖ ≠ ∑ i : Fin (min 2 2), σ i ^ 2 := by
    rw [hnorm, hsum]
    intro heq
    have hrt : Real.sqrt 2 = 1 := inv_eq_one.mp heq
    have h2 : (2 : ℝ) = 1 := by
      have := congrArg (· ^ 2) hrt
      rwa [Real.sq_sqrt (by positivity), one_pow] at this
    norm_num at h2
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
    Matrix.isHermitian_mul_conjTranspose_self X, htr, hSVD, hnorm, hsum, hne⟩

/-- Positive-rank (`r = 1 < 3`) unit-trace density-matrix counterexample for Eq. (3.6): for the
maximally mixed 3-level state $\rho = \tfrac{1}{3} I_3 = X X^\dagger$ with $X = 3^{-1/2} I_3$,
$\sigma = (3^{-1/2}, 3^{-1/2}, 3^{-1/2})$, and target rank $r = 1$, the Frobenius truncation error
is $\sqrt{2}/3$ whereas the trace-norm tail $\sum_{i \ge 1} \sigma_i^2$ equals $2/3$. -/
theorem frobenius_norm_sub_exactSVDFactor_ne_sum_sq_fin_three_rank_one :
    let X : Matrix (Fin 3) (Fin 3) ℂ :=
      (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U : Matrix.unitaryGroup (Fin 3) ℂ := 1
    let V : Matrix.unitaryGroup (Fin 3) ℂ := 1
    let σ : Fin (min 3 3) → ℝ := fun _ ↦ (Real.sqrt 3)⁻¹
    let X_ex : Matrix (Fin 3) (Fin 1) ℂ :=
      exactSVDFactor X (V : Matrix (Fin 3) (Fin 3) ℂ) (by decide : 1 ≤ 3)
    let tailIdx : Finset (Fin (min 3 3)) :=
      Finset.univ.filter (fun i : Fin (min 3 3) ↦ 1 ≤ i.1)
    (X * Xᴴ).PosSemidef ∧ (X * Xᴴ).IsHermitian ∧ (X * Xᴴ).trace = 1 ∧
      Matrix.IsUnitaryFullSVD X U σ V ∧
      ‖X * Xᴴ - X_ex * X_exᴴ‖ = Real.sqrt 2 / 3 ∧
      (∑ i ∈ tailIdx, σ i ^ 2) = 2 / 3 ∧
      ‖X * Xᴴ - X_ex * X_exᴴ‖ < ∑ i ∈ tailIdx, σ i ^ 2 ∧
      ‖X * Xᴴ - X_ex * X_exᴴ‖ ≠ ∑ i ∈ tailIdx, σ i ^ 2 := by
  intro X U V σ X_ex tailIdx
  have hsq3 : (Real.sqrt 3)⁻¹ ^ 2 = (1 / 3 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hXX : X * Xᴴ = (((1 / 3 : ℝ) : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    dsimp only [X]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
      Complex.conj_ofReal, smul_mul_assoc, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, ← sq, hsq3]
  have htr : (X * Xᴴ).trace = 1 := by
    rw [hXX, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hSVD : Matrix.IsUnitaryFullSVD X U σ V := by
    refine (Matrix.isUnitaryFullSVD_def X U σ V).mpr ⟨fun _ ↦ by positivity, fun _ _ _ ↦ le_rfl, ?_⟩
    ext i j
    simp only [X, U, V, σ, OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.rectDiagMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  have hcard : tailIdx.card = 2 := by decide
  have hnorm : ‖X * Xᴴ - X_ex * X_exᴴ‖ = Real.sqrt 2 / 3 := by
    have h1 : (1 : ℕ) ≤ min 3 3 := by decide
    have hf := frobenius_norm_sub_exactSVDFactor_eq hSVD h1
    change ‖X * Xᴴ - X_ex * X_exᴴ‖ = Real.sqrt (∑ i ∈ tailIdx, σ i ^ 4) at hf
    rw [hf]
    have h4 : (∑ i ∈ tailIdx, σ i ^ 4) = 2 / 9 := by
      have hp4 : ∀ i : Fin (min 3 3), σ i ^ 4 = 1 / 9 := fun _ ↦ by
        calc ((Real.sqrt 3)⁻¹ : ℝ) ^ 4 = (((Real.sqrt 3)⁻¹ : ℝ) ^ 2) ^ 2 := by ring
          _ = 1 / 9 := by rw [hsq3]; norm_num
      simp_rw [hp4, Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    rw [h4, Real.sqrt_div (by positivity), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hsum : (∑ i ∈ tailIdx, σ i ^ 2) = 2 / 3 := by
    simp_rw [σ, hsq3, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hlt : ‖X * Xᴴ - X_ex * X_exᴴ‖ < ∑ i ∈ tailIdx, σ i ^ 2 := by
    rw [hnorm, hsum]
    have hrt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
    Matrix.isHermitian_mul_conjTranspose_self X, htr, hSVD, hnorm, hsum, hlt, hlt.ne⟩

end ExactSVDTruncation

/-! ### 3. Inexact Tensor-Train Linear-Combination Perturbation Bounds -/

section TTPerturbationBounds

variable {ι : Type*} [Fintype ι]

/-- Single-column outer-product perturbation bound: for $\tilde{x} = x_{\mathrm{ex}} + e$,
$\|\tilde{x}\tilde{x}^\dagger - x_{\mathrm{ex}} x_{\mathrm{ex}}^\dagger\|_F \le
\|e\|_2^2 + 2 \|e\|_2 \|x_{\mathrm{ex}}\|_2$. -/
theorem frobenius_norm_add_vecMulVec_sub_le (x_ex e : ι → ℂ) :
    ‖Matrix.vecMulVec (x_ex + e) (star (x_ex + e)) - Matrix.vecMulVec x_ex (star x_ex)‖ ≤
      vecNorm2 e ^ 2 + 2 * vecNorm2 e * vecNorm2 x_ex := by
  have hsplit :
      Matrix.vecMulVec (x_ex + e) (star (x_ex + e)) - Matrix.vecMulVec x_ex (star x_ex) =
        Matrix.vecMulVec e (star e) + Matrix.vecMulVec x_ex (star e) +
          Matrix.vecMulVec e (star x_ex) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.star_apply, star_add]
    ring
  rw [hsplit]
  calc ‖Matrix.vecMulVec e (star e) + Matrix.vecMulVec x_ex (star e) +
          Matrix.vecMulVec e (star x_ex)‖
      ≤ ‖Matrix.vecMulVec e (star e) + Matrix.vecMulVec x_ex (star e)‖ +
          ‖Matrix.vecMulVec e (star x_ex)‖ := norm_add_le _ _
    _ ≤ ‖Matrix.vecMulVec e (star e)‖ + ‖Matrix.vecMulVec x_ex (star e)‖ +
          ‖Matrix.vecMulVec e (star x_ex)‖ := by
        gcongr
        exact norm_add_le _ _
    _ = vecNorm2 e ^ 2 + vecNorm2 x_ex * vecNorm2 e + vecNorm2 e * vecNorm2 x_ex := by
        rw [frobenius_norm_vecMulVec_self, frobenius_norm_vecMulVec, frobenius_norm_vecMulVec]
    _ = vecNorm2 e ^ 2 + 2 * vecNorm2 e * vecNorm2 x_ex := by ring

/-- Sharpness (attainment) of the single-column perturbation bound along collinear perturbations
$e = (\delta / \|x_{\mathrm{ex}}\|_2) x_{\mathrm{ex}}$ for $x_{\mathrm{ex}} \ne 0$ and
$\delta \ge 0$. -/
theorem frobenius_norm_add_vecMulVec_sub_eq_of_smul {x_ex : ι → ℂ} (hx : x_ex ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let e : ι → ℂ := (((δ / vecNorm2 x_ex : ℝ) : ℂ)) • x_ex
    vecNorm2 e = δ ∧
      ‖Matrix.vecMulVec (x_ex + e) (star (x_ex + e)) - Matrix.vecMulVec x_ex (star x_ex)‖ =
        δ ^ 2 + 2 * δ * vecNorm2 x_ex := by
  intro e
  have hnx_ne : vecNorm2 x_ex ≠ 0 := vecNorm2_eq_zero_iff.not.mpr hx
  have hnx_pos : 0 < vecNorm2 x_ex := lt_of_le_of_ne (vecNorm2_nonneg x_ex) hnx_ne.symm
  let c : ℝ := δ / vecNorm2 x_ex
  have hc_nonneg : 0 ≤ c := div_nonneg hδ hnx_pos.le
  have hne : vecNorm2 e = δ := by
    rw [vecNorm2_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg,
      div_mul_cancel₀ δ hnx_ne]
  refine ⟨hne, ?_⟩
  have hscale :
      Matrix.vecMulVec (x_ex + e) (star (x_ex + e)) - Matrix.vecMulVec x_ex (star x_ex) =
        (((c ^ 2 + 2 * c : ℝ) : ℂ)) • Matrix.vecMulVec x_ex (star x_ex) := by
    ext i j
    simp only [e, c, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', RCLike.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  have hc_coef : 0 ≤ c ^ 2 + 2 * c := by positivity
  rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_coef,
    frobenius_norm_vecMulVec_self]
  dsimp [c]
  field_simp [hnx_ne]

/-- Multi-column tensor-train perturbation bound on the density matrix: for $\tilde{X} =
\tilde{X}^{\mathrm{exact}} + E$, $\|\tilde{X}\tilde{X}^\dagger -
\tilde{X}^{\mathrm{exact}}(\tilde{X}^{\mathrm{exact}})^\dagger\|_F \le \sum_{i=1}^r
(\|e_i\|_2^2 + 2 \|e_i\|_2 \|\tilde{x}_i^{\mathrm{exact}}\|_2)$. -/
theorem frobenius_norm_tt_perturbation_le {κ : Type*} [Fintype κ]
    (X_ex E : Matrix ι κ ℂ) :
    ‖(X_ex + E) * (X_ex + E)ᴴ - X_ex * X_exᴴ‖ ≤
      ∑ i : κ, (colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i) := by
  rw [mul_conjTranspose_eq_sum_vecMulVec (X_ex + E), mul_conjTranspose_eq_sum_vecMulVec X_ex,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact frobenius_norm_add_vecMulVec_sub_le (fun m ↦ X_ex m i) (fun m ↦ E m i)

end TTPerturbationBounds

/-- Overall rank-truncation and inexact tensor-train linear-combination error bound on
$\rho = X X^\dagger$: for $\tilde{X} = \tilde{X}^{\mathrm{exact}} + E$ where
$\tilde{X}^{\mathrm{exact}} = X V_r$ comes from a full unitary SVD $X = U \Sigma V^\dagger$ with
$r \le \min(N, R)$,
$\|X X^\dagger - \tilde{X}\tilde{X}^\dagger\|_F \le \sum_{i \ge r} \sigma_i^2 +
\sum_{i < r} (\|e_i\|_2^2 + 2 \|e_i\|_2 \sigma_i)$. -/
theorem frobenius_norm_svd_and_tt_truncation_le {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R)
    (E : Matrix (Fin N) (Fin r) ℂ) :
    let X_ex := exactSVDFactor X (V : Matrix (Fin R) (Fin R) ℂ) (hr.trans (Nat.min_le_right N R))
    let X_tilde := X_ex + E
    ‖X * Xᴴ - X_tilde * X_tildeᴴ‖ ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1), σ i ^ 2) +
        ∑ i : Fin r,
          (colNorm2 E i ^ 2 + 2 * colNorm2 E i * σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) := by
  intro X_ex X_tilde
  have hsplit : X * Xᴴ - X_tilde * X_tildeᴴ =
      (X * Xᴴ - X_ex * X_exᴴ) - (X_tilde * X_tildeᴴ - X_ex * X_exᴴ) := by abel
  calc ‖X * Xᴴ - X_tilde * X_tildeᴴ‖
      = ‖(X * Xᴴ - X_ex * X_exᴴ) - (X_tilde * X_tildeᴴ - X_ex * X_exᴴ)‖ := by rw [hsplit]
    _ ≤ ‖X * Xᴴ - X_ex * X_exᴴ‖ + ‖X_tilde * X_tildeᴴ - X_ex * X_exᴴ‖ := norm_sub_le _ _
    _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1), σ i ^ 2) +
          ∑ i : Fin r, (colNorm2 E i ^ 2 + 2 * colNorm2 E i * colNorm2 X_ex i) :=
        add_le_add (frobenius_norm_sub_exactSVDFactor_le_sum_sq hSVD hr)
          (frobenius_norm_tt_perturbation_le X_ex E)
    _ = (∑ i ∈ Finset.univ.filter (fun i : Fin (min N R) ↦ r ≤ i.1), σ i ^ 2) +
          ∑ i : Fin r,
            (colNorm2 E i ^ 2 + 2 * colNorm2 E i * σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [colNorm2_exactSVDFactor hSVD hr i]
        rfl

/-! ### 4. Truncation as a Completely Positive Map and SVD Pseudoinverse Theory -/

section CompletelyPositiveTruncation

/-- Rectangular $r \times R$ leading-coordinate selection matrix $D = [I_r, 0_{r \times (R - r)}]$
with entries $D_{i, j} = \delta_{i, j}$. -/
def truncSelectMatrix (r R : ℕ) : Matrix (Fin r) (Fin R) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `truncSelectMatrix`. -/
theorem truncSelectMatrix_def (r R : ℕ) :
    truncSelectMatrix r R = Matrix.of fun (i : Fin r) (j : Fin R) ↦
      if i.1 = j.1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem truncSelectMatrix_apply (r R : ℕ) (i : Fin r) (j : Fin R) :
    truncSelectMatrix r R i j = if i.1 = j.1 then 1 else 0 :=
  rfl

/-- Right-normality $D D^\dagger = I_r$ of `truncSelectMatrix r R` whenever $r \le R$. -/
theorem truncSelectMatrix_mul_conjTranspose {r R : ℕ} (hr : r ≤ R) :
    truncSelectMatrix r R * (truncSelectMatrix r R)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.conjTranspose_apply, truncSelectMatrix_apply]
    rw [Finset.sum_eq_single (Fin.castLE hr a)]
    · simp
    · intro j _ hj
      have haj : a.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [haj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hab, ↓reduceIte, Matrix.conjTranspose_apply, truncSelectMatrix_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases haj : a.1 = j.1
    · have hbj : b.1 ≠ j.1 := fun h ↦ hab (Fin.ext (haj.trans h.symm))
      simp [hbj]
    · simp [haj]

/-- Appending $R - r$ zero columns via $\tilde{X} D = [\tilde{X}, 0_{N \times (R - r)}]$ preserves
the Gram product $(\tilde{X} D)(\tilde{X} D)^\dagger = \tilde{X}\tilde{X}^\dagger$. -/
theorem mul_truncSelectMatrix_mul_conjTranspose {N R r : ℕ} (X_tilde : Matrix (Fin N) (Fin r) ℂ)
    (hr : r ≤ R) :
    (X_tilde * truncSelectMatrix r R) * (X_tilde * truncSelectMatrix r R)ᴴ =
      X_tilde * X_tildeᴴ := by
  calc (X_tilde * truncSelectMatrix r R) * (X_tilde * truncSelectMatrix r R)ᴴ
      = X_tilde * (truncSelectMatrix r R * (truncSelectMatrix r R)ᴴ) * X_tildeᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = X_tilde * X_tildeᴴ := by
          rw [truncSelectMatrix_mul_conjTranspose hr, Matrix.mul_one]

/-- Single-Kraus matrix superoperator $\Phi_G(\rho) = G \rho G^\dagger$ on $M_n(\mathbb{C})$. -/
def singleKrausMap {n : Type*} [Fintype n] (G : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := G * ρ * Gᴴ
  map_add' ρ₁ ρ₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional expansion of `singleKrausMap`. -/
theorem singleKrausMap_def {n : Type*} [Fintype n] (G : Matrix n n ℂ) :
    ⇑(singleKrausMap G) = fun ρ ↦ G * ρ * Gᴴ :=
  rfl

@[simp, grind =]
theorem singleKrausMap_apply {n : Type*} [Fintype n] (G ρ : Matrix n n ℂ) :
    singleKrausMap G ρ = G * ρ * Gᴴ :=
  rfl

/-- Every single-Kraus superoperator $\rho \mapsto G \rho G^\dagger$ is completely positive. -/
theorem isCompletelyPositive_singleKrausMap {n : Type*} [Fintype n] (G : Matrix n n ℂ) :
    Matrix.IsCompletelyPositive (singleKrausMap G) :=
  Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose (fun _ : Unit ↦ G) fun ρ ↦ by simp

/-- Coordinate-frame Kraus operator $G = \tilde{X} D X^+$ constructed directly from the
Moore–Penrose pseudoinverse $X^+$. -/
def rawTruncKrausOp {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X_tilde * truncSelectMatrix r R * X.pinv

/-- Definitional expansion of `rawTruncKrausOp`. -/
theorem rawTruncKrausOp_def {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) :
    rawTruncKrausOp X X_tilde = X_tilde * truncSelectMatrix r R * X.pinv :=
  rfl

/-- `rawTruncKrausOp` always defines a completely positive superoperator. -/
theorem isCompletelyPositive_rawTruncKrausOp {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) :
    Matrix.IsCompletelyPositive (singleKrausMap (rawTruncKrausOp X X_tilde)) :=
  isCompletelyPositive_singleKrausMap _

/-- When $X$ has full column rank (`Function.Injective X.mulVec`), $X^+ X = I_R$. -/
theorem pinv_mul_self_of_mulVec_injective {N R : ℕ} {X : Matrix (Fin N) (Fin R) ℂ}
    (hX : Function.Injective X.mulVec) :
    X.pinv * X = 1 := by
  have hunit : IsUnit (Xᴴ * X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mpr hX)
  rw [Matrix.pinv_eq_of_mulVec_injective hX, Matrix.mul_assoc]
  exact (Xᴴ * X).nonsing_inv_mul hunit

/-- Under full column rank (`Function.Injective X.mulVec`) and $r \le R$, the coordinate-frame
Kraus operator $G = \tilde{X} D X^+$ satisfies $G X = \tilde{X} D$ and maps $X X^\dagger$ to
$\tilde{X}\tilde{X}^\dagger$ for any approximate factor $\tilde{X}$. -/
theorem singleKrausMap_rawTruncKrausOp {N R r : ℕ} {X : Matrix (Fin N) (Fin R) ℂ}
    (hX : Function.Injective X.mulVec) (X_tilde : Matrix (Fin N) (Fin r) ℂ) (hr : r ≤ R) :
    rawTruncKrausOp X X_tilde * X = X_tilde * truncSelectMatrix r R ∧
      singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ) = X_tilde * X_tildeᴴ := by
  have hGX : rawTruncKrausOp X X_tilde * X = X_tilde * truncSelectMatrix r R := by
    rw [rawTruncKrausOp_def, Matrix.mul_assoc, pinv_mul_self_of_mulVec_injective hX,
      Matrix.mul_one]
  refine ⟨hGX, ?_⟩
  calc singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ)
      = (rawTruncKrausOp X X_tilde * X) * (rawTruncKrausOp X X_tilde * X)ᴴ := by
          simp only [singleKrausMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = X_tilde * X_tildeᴴ := by
          rw [hGX, mul_truncSelectMatrix_mul_conjTranspose X_tilde hr]

/-- Closed-form Moore–Penrose pseudoinverse $X^+ = V \Sigma^+ U^\dagger$ for any full unitary
singular value decomposition $X = U \Sigma V^\dagger$. -/
theorem pinv_eq_of_isUnitaryFullSVD {N R : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) :
    X.pinv =
      (V : Matrix (Fin R) (Fin R) ℂ) *
        (Matrix.rectDiagMatrix (fun i : Fin (min N R) ↦
          ((if σ i = 0 then 0 else (σ i)⁻¹ : ℝ) : ℂ)))ᴴ *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  obtain ⟨_, _, hX⟩ := (Matrix.isUnitaryFullSVD_def X U σ V).mp hSVD
  let S : Matrix (Fin N) (Fin R) ℂ := Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))
  let Splus : Matrix (Fin R) (Fin N) ℂ :=
    (Matrix.rectDiagMatrix (fun i : Fin (min N R) ↦
      ((if σ i = 0 then 0 else (σ i)⁻¹ : ℝ) : ℂ)))ᴴ
  let Umat : Matrix (Fin N) (Fin N) ℂ := U
  let Vmat : Matrix (Fin R) (Fin R) ℂ := V
  have hX' : X = Umat * S * Vmatᴴ := hX
  have hUU' : Umatᴴ * Umat = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hVV' : Vmatᴴ * Vmat = 1 := by
    simpa only [Vmat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have hSSplus : S * Splus =
      Matrix.diagonal (fun i : Fin N ↦
        if h : i.1 < min N R then (if σ ⟨i.1, h⟩ = 0 then 0 else 1) else 0) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, S, Splus, Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply]
      by_cases hmin : a.1 < min N R
      · have haR : a.1 < R := (Nat.lt_min.mp hmin).2
        rw [dite_eq_left hmin, Finset.sum_eq_single ⟨a.1, haR⟩]
        · simp only [↓reduceDIte, RCLike.star_def, Complex.conj_ofReal]
          split_ifs with h0
          · simp [h0]
          · rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one]
        · intro j _ hj
          have haj : a.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [haj]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hmin]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have haj : a.1 ≠ j.1 := fun h ↦ hmin (Nat.lt_min.2 ⟨a.2, h ▸ j.2⟩)
        simp [haj]
    · simp only [hab, ↓reduceIte, S, Splus, Matrix.conjTranspose_apply,
        Matrix.rectDiagMatrix_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases haj : a.1 = j.1
      · have hbj : b.1 ≠ j.1 := fun h ↦ hab (Fin.ext (haj.trans h.symm))
        simp [hbj]
      · simp [haj]
  have hSplusS : Splus * S =
      Matrix.diagonal (fun j : Fin R ↦
        if h : j.1 < min N R then (if σ ⟨j.1, h⟩ = 0 then 0 else 1) else 0) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, S, Splus, Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply]
      by_cases hmin : a.1 < min N R
      · have haN : a.1 < N := (Nat.lt_min.mp hmin).1
        rw [dite_eq_left hmin, Finset.sum_eq_single ⟨a.1, haN⟩]
        · simp only [↓reduceDIte, RCLike.star_def, Complex.conj_ofReal]
          split_ifs with h0
          · simp [h0]
          · rw [← Complex.ofReal_mul, inv_mul_cancel₀ h0, Complex.ofReal_one]
        · intro i _ hi
          have hai : i.1 ≠ a.1 := fun h ↦ hi (Fin.ext h)
          simp [hai]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hmin]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hai : i.1 ≠ a.1 := fun h ↦ hmin (Nat.lt_min.2 ⟨h ▸ i.2, a.2⟩)
        simp [hai]
    · simp only [hab, ↓reduceIte, S, Splus, Matrix.conjTranspose_apply,
        Matrix.rectDiagMatrix_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hai : i.1 = a.1
      · have hbi : i.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hai.symm.trans h))
        simp [hbi]
      · simp [hai]
  have hS1 : S * Splus * S = S := by
    rw [hSSplus]
    ext a b
    rw [Matrix.diagonal_mul]
    simp only [S, Matrix.rectDiagMatrix_apply]
    by_cases hab : a.1 = b.1
    · have hmin : a.1 < min N R := Nat.lt_min.2 ⟨a.2, hab ▸ b.2⟩
      rw [dite_eq_left hmin, dite_eq_left hab]
      split_ifs with h0
      · simp [h0]
      · simp
    · simp [hab]
  have hS2 : Splus * S * Splus = Splus := by
    rw [hSplusS]
    ext a b
    rw [Matrix.diagonal_mul]
    simp only [Splus, Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply]
    by_cases hab : b.1 = a.1
    · have hmin : a.1 < min N R := Nat.lt_min.2 ⟨hab ▸ b.2, a.2⟩
      rw [dite_eq_left hmin, dite_eq_left hab]
      have hidx : (⟨b.1, Nat.lt_min.2 ⟨b.2, hab ▸ a.2⟩⟩ : Fin (min N R)) = ⟨a.1, hmin⟩ :=
        Fin.ext hab
      rw [hidx]
      split_ifs <;> simp
    · simp [hab]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  let G : Matrix (Fin R) (Fin N) ℂ := Vmat * Splus * Umatᴴ
  have hXG : X * G = Umat * (S * Splus) * Umatᴴ := by
    calc X * G = (Umat * S * Vmatᴴ) * (Vmat * Splus * Umatᴴ) := by rw [hX']
      _ = Umat * S * (Vmatᴴ * Vmat) * Splus * Umatᴴ := by simp only [Matrix.mul_assoc]
      _ = Umat * (S * Splus) * Umatᴴ := by
          rw [hVV', Matrix.mul_one, Matrix.mul_assoc Umat S Splus]
  have hGX : G * X = Vmat * (Splus * S) * Vmatᴴ := by
    calc G * X = (Vmat * Splus * Umatᴴ) * (Umat * S * Vmatᴴ) := by rw [hX']
      _ = Vmat * Splus * (Umatᴴ * Umat) * S * Vmatᴴ := by simp only [Matrix.mul_assoc]
      _ = Vmat * (Splus * S) * Vmatᴴ := by
          rw [hUU', Matrix.mul_one, Matrix.mul_assoc Vmat Splus S]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc X * G * X = (Umat * (S * Splus) * Umatᴴ) * (Umat * S * Vmatᴴ) := by rw [hXG, hX']
      _ = Umat * (S * Splus) * (Umatᴴ * Umat) * S * Vmatᴴ := by simp only [Matrix.mul_assoc]
      _ = Umat * (S * Splus * S) * Vmatᴴ := by
          rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hS1, ← hX']
  · calc G * X * G = (Vmat * (Splus * S) * Vmatᴴ) * (Vmat * Splus * Umatᴴ) := by rw [hGX]
      _ = Vmat * (Splus * S) * (Vmatᴴ * Vmat) * Splus * Umatᴴ := by simp only [Matrix.mul_assoc]
      _ = Vmat * (Splus * S * Splus) * Umatᴴ := by
          rw [hVV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G := by rw [hS2]
  · rw [hXG]
    refine Matrix.isHermitian_mul_mul_conjTranspose _ ?_
    rw [hSSplus, Matrix.isHermitian_diagonal_iff]
    intro i; split_ifs <;> simp [IsSelfAdjoint]
  · rw [hGX]
    refine Matrix.isHermitian_mul_mul_conjTranspose _ ?_
    rw [hSplusS, Matrix.isHermitian_diagonal_iff]
    intro j; split_ifs <;> simp [IsSelfAdjoint]

/-- Right-singular-frame Kraus operator $G = \tilde{X} D V^\dagger X^+$, which inserts the
conjugate transpose of the right-singular matrix $V$ before selecting the leading $r$ modes. -/
def svdTruncKrausOp {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) (V : Matrix (Fin R) (Fin R) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  X_tilde * truncSelectMatrix r R * Vᴴ * X.pinv

/-- Definitional expansion of `svdTruncKrausOp`. -/
theorem svdTruncKrausOp_def {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) (V : Matrix (Fin R) (Fin R) ℂ) :
    svdTruncKrausOp X X_tilde V = X_tilde * truncSelectMatrix r R * Vᴴ * X.pinv :=
  rfl

/-- `svdTruncKrausOp` defines a completely positive superoperator for all arguments. -/
theorem isCompletelyPositive_svdTruncKrausOp {N R r : ℕ} (X : Matrix (Fin N) (Fin R) ℂ)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) (V : Matrix (Fin R) (Fin R) ℂ) :
    Matrix.IsCompletelyPositive (singleKrausMap (svdTruncKrausOp X X_tilde V)) :=
  isCompletelyPositive_singleKrausMap _

/-- Sharp universal completely positive truncation theorem: for *every* factor $X \in
\mathbb{C}^{N \times R}$ (including rank-deficient factors and $R > N$), any full unitary SVD
$X = U \Sigma V^\dagger$, any truncation rank $r \le \min(N, R)$ whose retained singular values
$\sigma_0, \dots, \sigma_{r-1}$ are strictly positive, and *any* compressed factor $\tilde{X} \in
\mathbb{C}^{N \times r}$ (including arbitrary tensor-train rounding errors), the Kraus operator
$G = \tilde{X} D V^\dagger X^+$ is completely positive and satisfies
$G (X X^\dagger) G^\dagger = \tilde{X}\tilde{X}^\dagger$. -/
theorem singleKrausMap_svdTruncKrausOp {N R r : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) (hr : r ≤ min N R)
    (hpos : ∀ i : Fin r, 0 < σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)
    (X_tilde : Matrix (Fin N) (Fin r) ℂ) :
    Matrix.IsCompletelyPositive
        (singleKrausMap (svdTruncKrausOp X X_tilde (V : Matrix (Fin R) (Fin R) ℂ))) ∧
      singleKrausMap (svdTruncKrausOp X X_tilde (V : Matrix (Fin R) (Fin R) ℂ)) (X * Xᴴ) =
        X_tilde * X_tildeᴴ := by
  refine ⟨isCompletelyPositive_svdTruncKrausOp X X_tilde V, ?_⟩
  obtain ⟨_, _, hX⟩ := (Matrix.isUnitaryFullSVD_def X U σ V).mp hSVD
  let Umat : Matrix (Fin N) (Fin N) ℂ := U
  let Vmat : Matrix (Fin R) (Fin R) ℂ := V
  let S : Matrix (Fin N) (Fin R) ℂ := Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))
  let Splus : Matrix (Fin R) (Fin N) ℂ :=
    (Matrix.rectDiagMatrix (fun i : Fin (min N R) ↦
      ((if σ i = 0 then 0 else (σ i)⁻¹ : ℝ) : ℂ)))ᴴ
  have hX' : X = Umat * S * Vmatᴴ := hX
  have hUU' : Umatᴴ * Umat = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hVV' : Vmatᴴ * Vmat = 1 := by
    simpa only [Vmat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have hVpX : Vmatᴴ * X.pinv * X = Splus * S * Vmatᴴ := by
    rw [pinv_eq_of_isUnitaryFullSVD hSVD]
    calc Vmatᴴ * (Vmat * Splus * Umatᴴ) * X
        = (Vmatᴴ * Vmat) * Splus * (Umatᴴ * (Umat * S * Vmatᴴ)) := by
            rw [hX']; simp only [Matrix.mul_assoc]
      _ = Splus * ((Umatᴴ * Umat) * S * Vmatᴴ) := by
            rw [hVV', Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Splus * S * Vmatᴴ := by
            rw [hUU', Matrix.one_mul, Matrix.mul_assoc]
  have hrN : r ≤ N := hr.trans (Nat.min_le_left N R)
  have hrR : r ≤ R := hr.trans (Nat.min_le_right N R)
  have hDS : truncSelectMatrix r R * (Splus * S) = truncSelectMatrix r R := by
    ext i j
    rw [Matrix.mul_apply, truncSelectMatrix_apply]
    by_cases hij : i.1 = j.1
    · have hj_eq : j = Fin.castLE hrR i := Fin.ext hij.symm
      subst hj_eq
      simp only [Fin.val_castLE, ↓reduceIte]
      rw [Finset.sum_eq_single (Fin.castLE hrR i)]
      · simp only [truncSelectMatrix_apply, Fin.val_castLE, ↓reduceIte, one_mul, Matrix.mul_apply,
          Splus, S, Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply]
        rw [Finset.sum_eq_single (Fin.castLE hrN i)]
        · let idx : Fin (min N R) := ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
          have hne : σ idx ≠ 0 := (hpos i).ne'
          simp only [Fin.val_castLE, ↓reduceDIte, RCLike.star_def, Complex.conj_ofReal]
          change ((if σ idx = 0 then 0 else (σ idx)⁻¹ : ℝ) : ℂ) * (σ idx : ℂ) = 1
          simp only [hne, ↓reduceIte, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
        · intro k _ hk
          have hki : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
          simp [hki]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        have hil : i.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
        simp [hil]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i.1 = l.1
      · simp only [truncSelectMatrix_apply, hil, ↓reduceIte, one_mul, Matrix.mul_apply, Splus, S,
          Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkl : k.1 = l.1
        · have hkj : k.1 ≠ j.1 := fun h ↦ hij (hil.trans (hkl.symm.trans h))
          simp [hkj]
        · simp [hkl]
      · simp [hil]
  have hGX : svdTruncKrausOp X X_tilde Vmat * X = X_tilde * truncSelectMatrix r R * Vmatᴴ := by
    calc svdTruncKrausOp X X_tilde Vmat * X
        = X_tilde * truncSelectMatrix r R * (Vmatᴴ * X.pinv * X) := by
            rw [svdTruncKrausOp_def]; simp only [Matrix.mul_assoc]
      _ = X_tilde * (truncSelectMatrix r R * (Splus * S)) * Vmatᴴ := by
            rw [hVpX]; simp only [Matrix.mul_assoc]
      _ = X_tilde * truncSelectMatrix r R * Vmatᴴ := by rw [hDS]
  calc singleKrausMap (svdTruncKrausOp X X_tilde Vmat) (X * Xᴴ)
      = (svdTruncKrausOp X X_tilde Vmat * X) * (svdTruncKrausOp X X_tilde Vmat * X)ᴴ := by
          simp only [singleKrausMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (X_tilde * truncSelectMatrix r R) * (Vmatᴴ * Vmat) *
          (X_tilde * truncSelectMatrix r R)ᴴ := by
          rw [hGX]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
    _ = X_tilde * X_tildeᴴ := by
          rw [hVV', Matrix.mul_one,
            mul_truncSelectMatrix_mul_conjTranspose X_tilde hrR]

/-- Standing-assumption counterexample showing that the raw Kraus operator $G = \tilde{X} D X^+$
fails to map $X X^\dagger$ to $\tilde{X}\tilde{X}^\dagger$ when $X$ is rank-deficient: for the
pure unit-trace $2 \times 2$ density matrix $\rho = \mathrm{diag}(1, 0) = X X^\dagger$ with
$X = \begin{bmatrix} 2^{-1/2} & 2^{-1/2} \\ 0 & 0 \end{bmatrix}$ and its exact rank-$1$ SVD
factor $\tilde{X} = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ ($\tilde{X}\tilde{X}^\dagger = \rho$),
one has $G (X X^\dagger) G^\dagger = \mathrm{diag}(1/2, 0) \ne \tilde{X}\tilde{X}^\dagger$. -/
theorem singleKrausMap_rawTruncKrausOp_ne_fin_two :
    let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![s, s], ![0, 0]]
    let X_tilde : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    (X * Xᴴ).PosSemidef ∧ (X * Xᴴ).IsHermitian ∧ (X * Xᴴ).trace = 1 ∧
      X_tilde * X_tildeᴴ = X * Xᴴ ∧
      singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ) =
        Matrix.diagonal ![(1 / 2 : ℂ), 0] ∧
      singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ) ≠ X_tilde * X_tildeᴴ := by
  intro s X X_tilde
  have hs2 : s * s = (1 / 2 : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by positivity), one_div]
    norm_num
  have hs_conj : star s = s := by
    dsimp [s]; simp
  have hXX : X * Xᴴ = Matrix.diagonal ![(1 : ℂ), 0] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [X, hs_conj, hs2]; ring
  have hXtXt : X_tilde * X_tildeᴴ = Matrix.diagonal ![(1 : ℂ), 0] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [X_tilde]
  have hXHX : Xᴴ * X = Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [X, hs_conj, hs2]
  have hpinv : X.pinv = Xᴴ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, Matrix.isHermitian_mul_conjTranspose_self X,
      Matrix.isHermitian_conjTranspose_mul_self X⟩
    · rw [hXX]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [X]
    · rw [hXHX]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [X, hs_conj] <;> ring
  have hraw : singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ) =
      Matrix.diagonal ![(1 / 2 : ℂ), 0] := by
    have hGX : rawTruncKrausOp X X_tilde * X = Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![0, 0]] := by
      rw [rawTruncKrausOp_def, hpinv, Matrix.mul_assoc, hXHX]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> simp [X_tilde, truncSelectMatrix]
    calc singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ)
        = (rawTruncKrausOp X X_tilde * X) * (rawTruncKrausOp X X_tilde * X)ᴴ := by
            simp only [singleKrausMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal ![(1 / 2 : ℂ), 0] := by
            rw [hGX]
            ext i j
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            fin_cases i <;> fin_cases j <;> simp; norm_num
  have htr : (X * Xᴴ).trace = 1 := by
    rw [hXX, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp
  have hne : singleKrausMap (rawTruncKrausOp X X_tilde) (X * Xᴴ) ≠ X_tilde * X_tildeᴴ := by
    rw [hraw, hXtXt]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    norm_num at h00
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
    Matrix.isHermitian_mul_conjTranspose_self X, htr, hXtXt.trans hXX.symm, hraw, hne⟩

/-- Minimal SVD truncation rank selector: smallest $k \le m$ whose trailing squared singular-value
sum satisfies $\sum_{i \ge k} \sigma_i^2 \le \tau_{\mathrm{SVD}}$. -/
def svdTruncRank {m : ℕ} (σ : Fin m → ℝ) (τ_svd : ℝ) : ℕ :=
  sInf {k : ℕ | k ≤ m ∧ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), σ i ^ 2) ≤ τ_svd}

/-- Definitional expansion of `svdTruncRank`. -/
theorem svdTruncRank_def {m : ℕ} (σ : Fin m → ℝ) (τ_svd : ℝ) :
    svdTruncRank σ τ_svd =
      sInf {k : ℕ | k ≤ m ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), σ i ^ 2) ≤ τ_svd} :=
  rfl

/-- For $\tau_{\mathrm{SVD}} \ge 0$, `svdTruncRank σ τ_svd` satisfies `svdTruncRank σ τ_svd ≤ m`
and meets the tail budget $\sum_{i \ge r} \sigma_i^2 \le \tau_{\mathrm{SVD}}$. -/
theorem svdTruncRank_le_and_tail_le {m : ℕ} (σ : Fin m → ℝ) {τ_svd : ℝ} (hτ : 0 ≤ τ_svd) :
    svdTruncRank σ τ_svd ≤ m ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ svdTruncRank σ τ_svd ≤ i.1), σ i ^ 2) ≤ τ_svd := by
  let S : Set ℕ :=
    {k : ℕ | k ≤ m ∧ (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), σ i ^ 2) ≤ τ_svd}
  have hm : m ∈ S := by
    refine ⟨le_rfl, ?_⟩
    have hempty : Finset.univ.filter (fun i : Fin m ↦ m ≤ i.1) = ∅ := by
      ext i; simp [Nat.not_le_of_gt i.2]
    rw [hempty, Finset.sum_empty]
    exact hτ
  exact Nat.sInf_mem ⟨m, hm⟩

/-- Minimality of `svdTruncRank`: any index $k \le m$ meeting the tail threshold satisfies
`svdTruncRank σ τ_svd ≤ k`. -/
theorem svdTruncRank_le_of_tail_le {m : ℕ} (σ : Fin m → ℝ) {τ_svd : ℝ} {k : ℕ}
    (hk : k ≤ m)
    (htail : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k ≤ i.1), σ i ^ 2) ≤ τ_svd) :
    svdTruncRank σ τ_svd ≤ k :=
  Nat.sInf_le ⟨hk, htail⟩

/-- Every singular value retained by `svdTruncRank` (for nonnegative nonincreasing $\sigma$ and
$\tau_{\mathrm{SVD}} \ge 0$) is strictly positive, so minimal rank selection automatically
satisfies the positivity hypothesis of `singleKrausMap_svdTruncKrausOp`. -/
theorem sigma_pos_of_lt_svdTruncRank {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    (hanti : Antitone σ) {τ_svd : ℝ} (hτ : 0 ≤ τ_svd)
    (i : Fin (svdTruncRank σ τ_svd)) :
    0 < σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (svdTruncRank_le_and_tail_le σ hτ).1⟩ := by
  have hrle : svdTruncRank σ τ_svd ≤ m := (svdTruncRank_le_and_tail_le σ hτ).1
  let idx : Fin m := ⟨i.1, Nat.lt_of_lt_of_le i.2 hrle⟩
  rcases eq_or_lt_of_le (hσ idx) with hzero | hpos
  · exfalso
    have htail0 : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1), σ j ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : idx ≤ j := Finset.mem_filter.mp hj |>.2
      have hle0 : σ j ≤ 0 := hzero ▸ hanti hij
      have h0 : σ j = 0 := le_antisymm hle0 (hσ j)
      simp [h0]
    have hmin := svdTruncRank_le_of_tail_le σ (le_of_lt idx.2) (htail0.symm ▸ hτ)
    exact Nat.not_lt_of_ge hmin i.2
  · exact hpos

/-- End-to-end completely positive truncation at the minimal SVD rank `r = svdTruncRank σ τ_svd`:
for *any* factor $X \in \mathbb{C}^{N \times R}$ (without any rank assumption on $X$),
$\tau_{\mathrm{SVD}} \ge 0$, and *any* compressed factor $\tilde{X} \in \mathbb{C}^{N \times r}$,
`svdTruncKrausOp` maps $X X^\dagger$ to $\tilde{X}\tilde{X}^\dagger$. -/
theorem singleKrausMap_svdTruncKrausOp_at_svdTruncRank {N R : ℕ}
    {X : Matrix (Fin N) (Fin R) ℂ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {σ : Fin (min N R) → ℝ} {V : Matrix.unitaryGroup (Fin R) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD X U σ V) {τ_svd : ℝ} (hτ : 0 ≤ τ_svd)
    (X_tilde : Matrix (Fin N) (Fin (svdTruncRank σ τ_svd)) ℂ) :
    Matrix.IsCompletelyPositive
        (singleKrausMap (svdTruncKrausOp X X_tilde (V : Matrix (Fin R) (Fin R) ℂ))) ∧
      singleKrausMap (svdTruncKrausOp X X_tilde (V : Matrix (Fin R) (Fin R) ℂ)) (X * Xᴴ) =
        X_tilde * X_tildeᴴ := by
  obtain ⟨hσ, hanti, _⟩ := (Matrix.isUnitaryFullSVD_def X U σ V).mp hSVD
  exact singleKrausMap_svdTruncKrausOp hSVD (svdTruncRank_le_and_tail_le σ hτ).1
    (sigma_pos_of_lt_svdTruncRank hσ hanti hτ) X_tilde

end CompletelyPositiveTruncation

end Papers.arxiv_2605_01494

end
