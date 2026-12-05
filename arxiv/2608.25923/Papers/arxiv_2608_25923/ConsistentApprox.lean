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

public import Papers.arxiv_2608_25923.TensorAlgebra
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-!
# Consistent Approximation, Weighted Frobenius Geometry, and Logarithmic PC Projection

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
weighted Frobenius inner-product geometry and two-sided diagonal scaling, best consistent
approximation in arbitrary matrix norms, the Collatz–Wielandt variational characterization and
uniqueness of the Perron priority vector, additive consistent approximation and uniqueness under
strict convexity, the orthogonal projection $\mathcal{P}_{\mathcal{A}} : \mathcal{S}_n \to
\mathcal{A}_n$ and orthogonal direct-sum decomposition of $\mathcal{S}_n$, the generalized
geometric-mean solution of the logarithmic least-squares problem, and the multiplicative pairwise
comparison (PC) projection $\mathcal{P}_{\mathcal{C}}$ from Sections 4, 5, and 7 of Konrad
Kułakowski and Ryszard Smarzewski, *"Efficient tensor bases for pairwise comparisons"*,
`arXiv:2608.25923v1` (2026).

## Main declarations

- Weighted Frobenius geometry, scaling, and `Matrix.frobeniusNormedAddCommGroup` bridge:
  `weightSum`, `weightedFrobInner`, `weightedFrobNormSq`, `weightedFrobNorm`, `frobInner`,
  `frobNormSq`, `frobNorm`, `frobNorm_eq_frobenius_norm`, `scalingMatrix`, `scalingDiag`,
  `hadamardMul_scalingMatrix_eq_mul_diagonal`, `weightedFrobNormSq_eq_frobNormSq_scalingMatrix`,
  `weightedFrobNorm_eq_frobNorm_scalingMatrix`, `weightedFrobSeminorm`,
  `weightedFrobSeminorm_strictConvex`.
- Best consistent approximation in arbitrary matrix norms: `distToConsistent`,
  `distToConsistent_eq_sInf_isPosVec`, `nonempty_setOf_isConsistentMatrix`,
  `isClosed_setOf_isConsistentMatrix`, `exists_best_consistent_approx_of_seminorm`,
  `exists_best_consistent_approx_of_normedSpace`, `exists_best_consistent_approx`,
  `exists_best_consistent_approx_frobNorm`.
- Collatz–Wielandt variational characterization and uniqueness: `collatzWielandtRatio`,
  `isPosVec_perronVec`, `collatzWielandtRatio_perronVec`, `collatzWielandtRatio_perronVec_le`,
  `collatzWielandtRatio_eq_sInf`, `exists_pos_smul_of_collatzWielandtRatio_eq_perronRoot`,
  `tensorQuot_eq_perronVec_of_collatzWielandtRatio_eq`.
- Additive consistent approximation and strict convexity: `distToAddConsistent`,
  `distToAddConsistent_eq_sInf_isAddConsistentMatrix`, `isClosed_setOf_isAddConsistentMatrix`,
  `exists_best_addConsistent_approx_of_seminorm`,
  `unique_best_addConsistent_approx_of_strictConvex`.
- Orthogonal projection $\mathcal{P}_{\mathcal{A}}$ and direct-sum decomposition:
  `weightedRowMean`, `addConsistentProj`, `rowMean`, `unweightedAddConsistentProj`,
  `addConsistentProj_add`, `addConsistentProj_smul`,
  `weightedFrobInner_sub_addConsistentProj_tensorDiff_eq_zero`,
  `weightedFrobNormSq_sub_tensorDiff_eq`, `addConsistentProj_unique_minimizer`,
  `isAddConsistentMatrix_iff_addConsistentProj_eq_self`, `skewSymm_orthogonal_decomp`,
  `errata_lem_4_1_arbitrary_yn_counterexample`.
- Logarithmic consistent approximation and multiplicative PC projection: `logPriorityVec`,
  `isPosVec_logPriorityVec`, `log_logPriorityVec_eq_weightedRowMean`,
  `tensorQuot_logPriorityVec_unique_minimizer`, `errata_thm_3_2_non_reciprocal_counterexample`,
  `pcProj`, `unweightedPcProj`, `isPosMatrix_pcProj`,
  `matrixLog_pcProj_eq_addConsistentProj_matrixLog`,
  `pcProj_eq_matrixExp_addConsistentProj_matrixLog`, `pcProj_eq_tensorQuot_logPriorityVec`,
  `isConsistentMatrix_pcProj`.

## Source correspondence

Corresponds to `smarzewski_tensor_art_v1.1_arxiv.tex`:
- Section 4: Problem 4.1
  (`\label{prob:Given-a-PC-3-1}`, Equations `\label{eq:matrix-distance}`),
  Theorem 4.1, Remark 4.1 (Collatz–Wielandt variational
  characterization and uniqueness), Problem 4.2, weighted Frobenius inner
  product and two-sided diagonal scaling, and
  Theorem 4.2 (`\label{the:theorem-3-2}`, Equation `\label{eq:eq-3-5}`).
- Section 5: Lemma 5.1 (`\label{lem:lem-4-1}`,
  Equations `\label{eq:eq-4-2}`–`\label{eq:eq-4-5}`) and the weighted orthogonal projection
  $\mathcal{P}_{\mathcal{A}} : \mathcal{S}_n \to \mathcal{A}_n$.
- Section 7: Definition 7.1 (`\label{def:def-6-1}`,
  Equation `\label{eq:eq-6-1}`) and Lemma 7.2.

## Formalization Notes

- In Theorem 4.2, the hypothesis is printed as "positive matrix"
  rather than "PC matrix $M \in \mathcal{M}_n$"; mere positivity (even with unit diagonal) does
  not suffice, as verified by `errata_thm_3_2_non_reciprocal_counterexample`.
- In Lemma 5.1, the statement asserts that $y_n$ may be chosen
  arbitrarily in $\mathbb{R}$ while fixing $y_i = \frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j
  s_{ij}$ for $i = 1, \dots, n - 1$; an arbitrary $y_n$ shifts the last row/column unless an
  additive offset $+ y_n$ is applied uniformly, as verified by
  `errata_lem_4_1_arbitrary_yn_counterexample`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_25923

/-! ### Section 1: Weighted Frobenius Geometry, Scaling, and Canonical Frobenius Bridge -/

/-- The total weight $|\varrho| = \sum_{i=1}^n \varrho_i$ of a weight vector $\varrho$. -/
def weightSum {n : ℕ} (ρ : Fin n → ℝ) : ℝ := ∑ i, ρ i
/-- Unfolded definition of `weightSum`. -/
theorem weightSum_def {n : ℕ} (ρ : Fin n → ℝ) : weightSum ρ = ∑ i, ρ i := by rfl
/-- For a strictly positive weight vector $\varrho$ in a nonempty dimension $n$, $|\varrho| > 0$. -/
theorem weightSum_pos {n : ℕ} [NeZero n] {ρ : Fin n → ℝ} (hρ : IsPosVec ρ) :
    0 < weightSum ρ := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [weightSum_def]
  exact Finset.sum_pos (fun i _ ↦ isPosVec_iff.mp hρ i) Finset.univ_nonempty
/-- The total weight of the all-ones vector $e \in \mathbb{R}^n$ is $n$. -/
@[simp] theorem weightSum_onesVec (n : ℕ) : weightSum (onesVec n) = (n : ℝ) := by
  simp [weightSum_def]

/-- The weighted Frobenius inner product
$\langle X, Y \rangle_{F(\varrho)} = \sum_{i,j=1}^n \varrho_i \varrho_j x_{ij} y_{ij}$. -/
def weightedFrobInner {n : ℕ} (ρ : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, ρ i * ρ j * X i j * Y i j
/-- Unfolded definition of `weightedFrobInner`. -/
theorem weightedFrobInner_def {n : ℕ} (ρ : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobInner ρ X Y = ∑ i, ∑ j, ρ i * ρ j * X i j * Y i j := by rfl
/-- Symmetry of the weighted Frobenius inner product. -/
theorem weightedFrobInner_comm {n : ℕ} (ρ : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobInner ρ X Y = weightedFrobInner ρ Y X := by
  simp only [weightedFrobInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- The squared weighted Frobenius norm
$\|X\|_{F(\varrho)}^2 = \langle X, X \rangle_{F(\varrho)}$. -/
def weightedFrobNormSq {n : ℕ} (ρ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  weightedFrobInner ρ X X
/-- Unfolded definition of `weightedFrobNormSq`. -/
theorem weightedFrobNormSq_def {n : ℕ} (ρ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq ρ X = weightedFrobInner ρ X X := by rfl
/-- The weighted Frobenius norm $\|X\|_{F(\varrho)} = \sqrt{\langle X, X \rangle_{F(\varrho)}}$. -/
noncomputable def weightedFrobNorm {n : ℕ} (ρ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (weightedFrobNormSq ρ X)
/-- Unfolded definition of `weightedFrobNorm`. -/
theorem weightedFrobNorm_def {n : ℕ} (ρ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNorm ρ X = Real.sqrt (weightedFrobNormSq ρ X) := by rfl

/-- The standard unweighted Frobenius inner product
$\langle X, Y \rangle_F = \sum_{i,j=1}^n x_{ij} y_{ij}$. -/
def frobInner {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j
/-- Unfolded definition of `frobInner`. -/
theorem frobInner_def {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    frobInner X Y = ∑ i, ∑ j, X i j * Y i j := by rfl
/-- The squared unweighted Frobenius norm $\|X\|_F^2 = \sum_{i,j=1}^n x_{ij}^2$. -/
def frobNormSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := frobInner X X
/-- Unfolded definition of `frobNormSq`. -/
theorem frobNormSq_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq X = frobInner X X := by rfl
/-- The standard unweighted Frobenius norm $\|X\|_F = \sqrt{\sum_{i,j=1}^n x_{ij}^2}$. -/
noncomputable def frobNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobNormSq X)
/-- Unfolded definition of `frobNorm`. -/
theorem frobNorm_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm X = Real.sqrt (frobNormSq X) := by rfl

/-- For unit weights $\varrho = e$, `weightedFrobInner` reduces to `frobInner`. -/
@[simp] theorem weightedFrobInner_onesVec {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobInner (onesVec n) X Y = frobInner X Y := by
  simp [weightedFrobInner_def, frobInner_def]
/-- For unit weights $\varrho = e$, `weightedFrobNormSq` reduces to `frobNormSq`. -/
@[simp] theorem weightedFrobNormSq_onesVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq (onesVec n) X = frobNormSq X := by
  simp [weightedFrobNormSq_def, frobNormSq_def]
/-- For unit weights $\varrho = e$, `weightedFrobNorm` reduces to `frobNorm`. -/
@[simp] theorem weightedFrobNorm_onesVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNorm (onesVec n) X = frobNorm X := by
  simp [weightedFrobNorm_def, frobNorm_def]

/-- Nonnegativity of `weightedFrobNormSq` for positive weights $\varrho$. -/
theorem weightedFrobNormSq_nonneg {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ weightedFrobNormSq ρ X := by
  have hρ' := isPosVec_iff.mp hρ
  rw [weightedFrobNormSq_def, weightedFrobInner_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have heq : ρ i * ρ j * X i j * X i j = (ρ i * ρ j) * (X i j * X i j) := by ring
  rw [heq]; exact mul_nonneg (mul_nonneg (hρ' i).le (hρ' j).le) (mul_self_nonneg (X i j))
/-- Nonnegativity of `weightedFrobNorm`. -/
theorem weightedFrobNorm_nonneg {n : ℕ} (ρ : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ weightedFrobNorm ρ X := by rw [weightedFrobNorm_def]; exact Real.sqrt_nonneg _
/-- Squaring `weightedFrobNorm` recovers `weightedFrobNormSq` when $\varrho > 0$. -/
theorem sq_weightedFrobNorm {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (weightedFrobNorm ρ X) ^ 2 = weightedFrobNormSq ρ X := by
  rw [weightedFrobNorm_def]; exact Real.sq_sqrt (weightedFrobNormSq_nonneg hρ X)

/-- For strictly positive weights $\varrho$, `weightedFrobNormSq ρ X = 0` if and only if $X = 0$. -/
theorem weightedFrobNormSq_eq_zero_iff {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    {X : Matrix (Fin n) (Fin n) ℝ} :
    weightedFrobNormSq ρ X = 0 ↔ X = 0 := by
  have hρ' := isPosVec_iff.mp hρ
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [weightedFrobNormSq_def, weightedFrobInner_def]⟩
  rw [weightedFrobNormSq_def, weightedFrobInner_def] at h
  have hterm_nn (i j : Fin n) : 0 ≤ ρ i * ρ j * X i j * X i j := by
    have : ρ i * ρ j * X i j * X i j = (ρ i * ρ j) * (X i j * X i j) := by ring
    rw [this]; exact mul_nonneg (mul_nonneg (hρ' i).le (hρ' j).le) (mul_self_nonneg _)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp h
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hsq : X i j * X i j = 0 :=
    (mul_eq_zero.mp (by linarith : (ρ i * ρ j) * (X i j * X i j) = 0)).resolve_left
      (mul_ne_zero (hρ' i).ne' (hρ' j).ne')
  exact mul_self_eq_zero.mp hsq

/-- For strictly positive weights $\varrho$, `weightedFrobNorm ρ X = 0` if and only if $X = 0$. -/
theorem weightedFrobNorm_eq_zero_iff {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    {X : Matrix (Fin n) (Fin n) ℝ} :
    weightedFrobNorm ρ X = 0 ↔ X = 0 := by
  rw [weightedFrobNorm_def, Real.sqrt_eq_zero (weightedFrobNormSq_nonneg hρ X),
    weightedFrobNormSq_eq_zero_iff hρ]

/-- Canonical bridge identifying `frobNorm` with Mathlib's `Matrix.frobeniusNormedAddCommGroup`
norm. -/
theorem frobNorm_eq_frobenius_norm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm X = @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm X := by
  rw [frobNorm_def, frobNormSq_def, frobInner_def, Real.sqrt_eq_rpow,
    @Matrix.frobenius_norm_def (Fin n) (Fin n) ℝ _ _ _ X]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]

/-- The scaling matrix $S = \sqrt{\varrho \otimes \varrho} = [\sqrt{\varrho_i \varrho_j}]$. -/
noncomputable def scalingMatrix {n : ℕ} (ρ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (ρ i * ρ j)
/-- Unfolded definition of `scalingMatrix`. -/
theorem scalingMatrix_def {n : ℕ} (ρ : Fin n → ℝ) :
    scalingMatrix ρ = Matrix.of fun i j ↦ Real.sqrt (ρ i * ρ j) := by rfl
/-- Entrywise evaluation of `scalingMatrix`. -/
@[simp, grind =] theorem scalingMatrix_apply {n : ℕ} (ρ : Fin n → ℝ) (i j : Fin n) :
    scalingMatrix ρ i j = Real.sqrt (ρ i * ρ j) := by rfl

/-- The diagonal scaling matrix $D = \mathrm{diag}(\sqrt{\varrho_1}, \dots, \sqrt{\varrho_n})$. -/
noncomputable def scalingDiag {n : ℕ} (ρ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (ρ i)
/-- Unfolded definition of `scalingDiag`. -/
theorem scalingDiag_def {n : ℕ} (ρ : Fin n → ℝ) :
    scalingDiag ρ = Matrix.diagonal fun i ↦ Real.sqrt (ρ i) := by rfl
/-- Entrywise evaluation of `scalingDiag`. -/
@[simp, grind =] theorem scalingDiag_apply {n : ℕ} (ρ : Fin n → ℝ) (i j : Fin n) :
    scalingDiag ρ i j = Matrix.diagonal (fun k ↦ Real.sqrt (ρ k)) i j := by rfl

/-- Two-sided diagonal scaling identity $S \cdot M = D M D$ for positive weights $\varrho$. -/
theorem hadamardMul_scalingMatrix_eq_mul_diagonal {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    hadamardMul (scalingMatrix ρ) M = scalingDiag ρ * M * scalingDiag ρ := by
  have hρ' := isPosVec_iff.mp hρ
  ext i j
  simp only [hadamardMul_apply, scalingMatrix_apply, scalingDiag_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rw [Real.sqrt_mul (hρ' i).le]; ring

/-- The squared weighted Frobenius norm of $M$ equals the squared unweighted Frobenius norm of
$S \cdot M$. -/
theorem weightedFrobNormSq_eq_frobNormSq_scalingMatrix {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq ρ M = frobNormSq (hadamardMul (scalingMatrix ρ) M) := by
  have hρ' := isPosVec_iff.mp hρ
  simp only [weightedFrobNormSq_def, weightedFrobInner_def, frobNormSq_def, frobInner_def,
    hadamardMul_apply, scalingMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : Real.sqrt (ρ i * ρ j) * Real.sqrt (ρ i * ρ j) = ρ i * ρ j :=
    Real.mul_self_sqrt (mul_nonneg (hρ' i).le (hρ' j).le)
  calc ρ i * ρ j * M i j * M i j =
        (Real.sqrt (ρ i * ρ j) * Real.sqrt (ρ i * ρ j)) * M i j * M i j := by rw [hsq]
    _ = Real.sqrt (ρ i * ρ j) * M i j * (Real.sqrt (ρ i * ρ j) * M i j) := by ring

/-- The weighted Frobenius norm of $M$ coincides with the standard Frobenius norm of $S \cdot M$. -/
theorem weightedFrobNorm_eq_frobNorm_scalingMatrix {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNorm ρ M = frobNorm (hadamardMul (scalingMatrix ρ) M) := by
  rw [weightedFrobNorm_def, frobNorm_def, weightedFrobNormSq_eq_frobNormSq_scalingMatrix hρ]

/-- The weighted Frobenius norm $\|\cdot\|_{F(\varrho)}$ packaged as an $\mathbb{R}$-seminorm on
$\mathbb{R}^{n \times n}$ for any strictly positive weight vector $\varrho > 0$. -/
noncomputable def weightedFrobSeminorm {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ) :
    Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun := weightedFrobNorm ρ
  map_zero' := (weightedFrobNorm_eq_zero_iff hρ).mpr rfl
  add_le' X Y := by
    have hadd : hadamardMul (scalingMatrix ρ) (X + Y) =
        hadamardMul (scalingMatrix ρ) X + hadamardMul (scalingMatrix ρ) Y := by
      ext i j; simp only [hadamardMul_apply, Matrix.add_apply]; ring
    rw [weightedFrobNorm_eq_frobNorm_scalingMatrix hρ,
      weightedFrobNorm_eq_frobNorm_scalingMatrix hρ,
      weightedFrobNorm_eq_frobNorm_scalingMatrix hρ, hadd,
      frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
    let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
    exact norm_add_le _ _
  neg' X := by
    rw [weightedFrobNorm_def, weightedFrobNorm_def]; congr 1
    simp only [weightedFrobNormSq_def, weightedFrobInner_def, Matrix.neg_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  smul' c X := by
    rw [weightedFrobNorm_def, weightedFrobNorm_def, Real.norm_eq_abs]
    have hsq : weightedFrobNormSq ρ (c • X) = c ^ 2 * weightedFrobNormSq ρ X := by
      simp only [weightedFrobNormSq_def, weightedFrobInner_def, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- Evaluation of `weightedFrobSeminorm` agrees with `weightedFrobNorm`. -/
@[simp, grind =] theorem weightedFrobSeminorm_apply {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobSeminorm hρ X = weightedFrobNorm ρ X := by rfl

/-- Strict convexity of the weighted Frobenius norm $\|\cdot\|_{F(\varrho)}$ on its unit sphere. -/
theorem weightedFrobSeminorm_strictConvex {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : weightedFrobSeminorm hρ X = 1) (hY : weightedFrobSeminorm hρ Y = 1) (hne : X ≠ Y) :
    weightedFrobSeminorm hρ ((1 / 2 : ℝ) • (X + Y)) < 1 := by
  simp only [weightedFrobSeminorm_apply] at hX hY ⊢
  have hXsq : weightedFrobNormSq ρ X = 1 := by rw [← sq_weightedFrobNorm hρ X, hX, one_pow]
  have hYsq : weightedFrobNormSq ρ Y = 1 := by rw [← sq_weightedFrobNorm hρ Y, hY, one_pow]
  have hpar : weightedFrobNormSq ρ (X + Y) + weightedFrobNormSq ρ (X - Y) =
      2 * weightedFrobNormSq ρ X + 2 * weightedFrobNormSq ρ Y := by
    simp only [weightedFrobNormSq_def, weightedFrobInner_def, Matrix.add_apply, Matrix.sub_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff_pos : 0 < weightedFrobNormSq ρ (X - Y) :=
    (weightedFrobNormSq_nonneg hρ (X - Y)).lt_of_ne' fun h0 ↦
      hne (sub_eq_zero.mp ((weightedFrobNormSq_eq_zero_iff hρ).mp h0))
  have hmid_sq : weightedFrobNormSq ρ ((1 / 2 : ℝ) • (X + Y)) =
      (1 / 4 : ℝ) * weightedFrobNormSq ρ (X + Y) := by
    simp only [weightedFrobNormSq_def, weightedFrobInner_def, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [weightedFrobNorm_def, hmid_sq]
  calc Real.sqrt ((1 / 4 : ℝ) * weightedFrobNormSq ρ (X + Y))
      < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (weightedFrobNormSq_nonneg hρ (X + Y)))
          (by linarith)
    _ = 1 := Real.sqrt_one

/-! ### Section 2: Best Consistent Approximation in Arbitrary Matrix Norms -/

/-- The distance $\mathrm{dist}(M, \mathcal{C}_n) = \inf_{C \in \mathcal{C}_n} \|M - C\|$ from a
matrix $M$ to the consistent subgroup $\mathcal{C}_n$ with respect to a matrix norm functional
`norm`. -/
noncomputable def distToConsistent {n : ℕ} (norm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun C ↦ norm (M - C)) '' {C | IsConsistentMatrix C})
/-- Unfolded definition of `distToConsistent`. -/
theorem distToConsistent_def {n : ℕ} (norm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    distToConsistent norm M =
      sInf ((fun C ↦ norm (M - C)) '' {C | IsConsistentMatrix C}) := by rfl

/-- Equivalence between the infimum over $C \in \mathcal{C}_n$ and the infimum over positive
priority vectors $x > 0$ of $\|M - x \oslash x\|$. -/
theorem distToConsistent_eq_sInf_isPosVec {n : ℕ} (norm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    distToConsistent norm M =
      sInf ((fun x ↦ norm (M - tensorQuot x)) '' {x : Fin n → ℝ | IsPosVec x}) := by
  rw [distToConsistent_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, isConsistentMatrix_iff_exists_tensorQuot]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨tensorQuot x, ⟨x, hx, rfl⟩, h⟩⟩

/-- The set $\mathcal{C}_n$ of consistent matrices is nonempty for every $n$. -/
theorem nonempty_setOf_isConsistentMatrix (n : ℕ) :
    {C : Matrix (Fin n) (Fin n) ℝ | IsConsistentMatrix C}.Nonempty :=
  ⟨tensorQuot (onesVec n), isConsistentMatrix_tensorQuot_onesVec n⟩

/-- The set $\mathcal{C}_n$ of consistent matrices is closed in $\mathbb{R}^{n \times n}$, because
positivity together with $c_{ij} c_{ji} = 1$ is equivalent to the closed conditions $c_{ij} \ge 0$
and $c_{ij} c_{ji} = 1$. -/
theorem isClosed_setOf_isConsistentMatrix (n : ℕ) :
    IsClosed {C : Matrix (Fin n) (Fin n) ℝ | IsConsistentMatrix C} := by
  have heq : {C : Matrix (Fin n) (Fin n) ℝ | IsConsistentMatrix C} =
      (⋂ (i : Fin n) (j : Fin n), {C : Matrix (Fin n) (Fin n) ℝ | 0 ≤ C i j}) ∩
      (⋂ (i : Fin n) (j : Fin n), {C : Matrix (Fin n) (Fin n) ℝ | C i j * C j i = 1}) ∩
      (⋂ (i : Fin n) (j : Fin n) (k : Fin n),
        {C : Matrix (Fin n) (Fin n) ℝ | C i k = C i j * C j k}) := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isConsistentMatrix_iff]
    refine ⟨fun hC ↦ ⟨⟨fun i j ↦ (hC.pos i j).le,
      fun i j ↦ hC.isPositiveReciprocal.mul_swap_eq_one i j⟩, fun i j k ↦ hC.2 i j k⟩, ?_⟩
    rintro ⟨⟨hnn, hrec⟩, hmul⟩
    refine ⟨fun i j ↦ (hnn i j).lt_of_ne' fun h0 ↦ ?_, hmul⟩
    have h1 := hrec i j; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  rw [heq]
  have hcont (a b : Fin n) : Continuous fun C : Matrix (Fin n) (Fin n) ℝ ↦ C a b :=
    (continuous_apply b).comp (continuous_apply a)
  refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hcont i j)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((hcont i j).mul (hcont j i)) continuous_const)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_eq (hcont i k) ((hcont i j).mul (hcont j k)))

private lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)

private lemma matrix_eq_sum_single {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ) := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [Matrix.single]
  · intro j _ hj; simp [Matrix.single, hj]
  · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hi]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma abs_entry_le_frobNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |X i j| ≤ frobNorm X := by
  have hsq : (X i j) ^ 2 ≤ frobNormSq X := by
    rw [frobNormSq_def, frobInner_def]
    calc (X i j) ^ 2 = X i j * X i j := sq (X i j)
      _ ≤ ∑ b, X i b * X i b :=
          Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (X i b)) (Finset.mem_univ j)
      _ ≤ ∑ a, ∑ b, X a b * X a b :=
          Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (X a b))
            (Finset.mem_univ i)
  rw [frobNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

private lemma continuous_frobNorm (n : ℕ) :
    Continuous (frobNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have hsq : Continuous (frobNormSq : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    have heq : (frobNormSq : Matrix (Fin n) (Fin n) ℝ → ℝ) =
        fun X ↦ ∑ i : Fin n, ∑ j : Fin n, X i j * X i j := by
      ext X; rw [frobNormSq_def, frobInner_def]
    rw [heq]; fun_prop
  have heq : (frobNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun X ↦ Real.sqrt (frobNormSq X) := by
    ext X; rw [frobNorm_def]
  rw [heq]; exact Real.continuous_sqrt.comp hsq

private lemma seminorm_le_const_mul_frobNorm {n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    N X ≤ (∑ i : Fin n, ∑ j : Fin n, N (Matrix.single i j (1 : ℝ))) * frobNorm X := by
  calc N X = N (∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ)) := by
        rw [← matrix_eq_sum_single X]
    _ ≤ ∑ i : Fin n, N (∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ)) :=
        seminorm_sum_le N _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, N (X i j • Matrix.single i j (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ seminorm_sum_le N _ _
    _ = ∑ i : Fin n, ∑ j : Fin n, |X i j| * N (Matrix.single i j (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, frobNorm X * N (Matrix.single i j (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_entry_le_frobNorm X i j) (apply_nonneg N _)
    _ = (∑ i : Fin n, ∑ j : Fin n, N (Matrix.single i j (1 : ℝ))) * frobNorm X := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma continuous_of_seminorm {n : ℕ} (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ N X) := by
  let L : ℝ := ∑ i : Fin n, ∑ j : Fin n, N (Matrix.single i j (1 : ℝ))
  have hL : 0 ≤ L :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg N _
  rw [continuous_iff_continuousAt]; intro X; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hsub_cont : Continuous (fun Y : Matrix (Fin n) (Fin n) ℝ ↦ frobNorm (Y - X)) :=
    (continuous_frobNorm n).comp (continuous_id.sub continuous_const)
  have hsub_zero : frobNorm (X - X) = 0 := by
    rw [sub_self, ← weightedFrobNorm_onesVec,
      (weightedFrobNorm_eq_zero_iff (isPosVec_onesVec n)).mpr rfl]
  have htend := (Metric.tendsto_nhds.mp (hsub_cont.tendsto X)) (ε / (L + 1))
    (div_pos hε (by linarith))
  filter_upwards [htend] with Y hY
  have hnn : 0 ≤ frobNorm (Y - X) := by
    rw [← weightedFrobNorm_onesVec]; exact weightedFrobNorm_nonneg _ _
  rw [Real.dist_eq, hsub_zero, sub_zero, abs_of_nonneg hnn] at hY
  rw [Real.dist_eq]
  have h1 : |N Y - N X| ≤ N (Y - X) := by
    rw [abs_le]
    have hYX : N Y ≤ N (Y - X) + N X := by
      have h := map_add_le_add N (Y - X) X; rwa [sub_add_cancel] at h
    have hXY : N X ≤ N (Y - X) + N Y := by
      have h := map_add_le_add N (X - Y) Y
      rw [sub_add_cancel, ← neg_sub Y X, map_neg_eq_map] at h; exact h
    exact ⟨by linarith, by linarith⟩
  have h2 : N (Y - X) ≤ L * frobNorm (Y - X) := seminorm_le_const_mul_frobNorm N (Y - X)
  have h3 : L * frobNorm (Y - X) < (L + 1) * (ε / (L + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith) hnn).trans_lt
      (mul_lt_mul_of_pos_left hY (by linarith))
  rw [mul_div_cancel₀ _ (by linarith : L + 1 ≠ 0)] at h3
  exact lt_of_le_of_lt (h1.trans h2) h3

private lemma frobNorm_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (c • X) = |c| * frobNorm X := by
  rw [← weightedFrobNorm_onesVec, ← weightedFrobNorm_onesVec,
    ← weightedFrobSeminorm_apply (isPosVec_onesVec n),
    ← weightedFrobSeminorm_apply (isPosVec_onesVec n), map_smul_eq_mul, Real.norm_eq_abs]

private lemma exists_coercive_of_seminorm {n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) (hN : ∀ X, N X = 0 → X = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : Matrix (Fin n) (Fin n) ℝ, c * frobNorm X ≤ N X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun X ↦ ?_⟩
    have hX : X = 0 := by ext i; exact Fin.elim0 i
    subst hX
    rw [← weightedFrobNorm_onesVec, (weightedFrobNorm_eq_zero_iff (isPosVec_onesVec 0)).mpr rfl]
    simp
  · let S : Set (Matrix (Fin n) (Fin n) ℝ) := {X | frobNorm X = 1}
    have hS_compact : IsCompact S :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        (isClosed_eq (continuous_frobNorm n) continuous_const)
        fun X hX i _ j _ ↦ abs_le.mp (hX ▸ abs_entry_le_frobNorm X i j)
    let i₀ : Fin n := ⟨0, hn⟩
    let E₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ (1 : ℝ)
    have hE₀_mem : E₀ ∈ S := by
      classical
      change frobNorm E₀ = 1
      rw [frobNorm_def, frobNormSq_def, frobInner_def]
      have hsum : ∑ i : Fin n, ∑ j : Fin n, E₀ i j * E₀ i j = 1 := by
        rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
        · simp [E₀, Matrix.single]
        · intro j _ hj; simp [E₀, Matrix.single, hj.symm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [E₀, Matrix.single, hi.symm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum, Real.sqrt_one]
    obtain ⟨X₀, hX₀_mem, hX₀_min⟩ :=
      hS_compact.exists_isMinOn ⟨E₀, hE₀_mem⟩ (continuous_of_seminorm N).continuousOn
    have hX₀_ne : X₀ ≠ 0 := by
      intro h0
      have h1 : frobNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := h0 ▸ hX₀_mem
      rw [← weightedFrobNorm_onesVec,
        (weightedFrobNorm_eq_zero_iff (isPosVec_onesVec n)).mpr rfl] at h1
      exact zero_ne_one h1
    have hc_pos : 0 < N X₀ :=
      (apply_nonneg N X₀).lt_of_ne' fun h0 ↦ hX₀_ne (hN X₀ h0)
    refine ⟨N X₀, hc_pos, fun X ↦ ?_⟩
    by_cases hX : X = 0
    · subst hX
      rw [← weightedFrobNorm_onesVec,
        (weightedFrobNorm_eq_zero_iff (isPosVec_onesVec n)).mpr rfl]; simp
    · have hfn_pos : 0 < frobNorm X := by
        rw [← weightedFrobNorm_onesVec]
        exact (weightedFrobNorm_nonneg _ X).lt_of_ne' fun h0 ↦
          hX ((weightedFrobNorm_eq_zero_iff (isPosVec_onesVec n)).mp h0)
      let U : Matrix (Fin n) (Fin n) ℝ := (frobNorm X)⁻¹ • X
      have hU_mem : U ∈ S := by
        change frobNorm ((frobNorm X)⁻¹ • X) = 1
        rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hfn_pos), inv_mul_cancel₀ hfn_pos.ne']
      have hle0 : N X₀ ≤ N U := hX₀_min hU_mem
      have hle : N X₀ ≤ (frobNorm X)⁻¹ * N X := by
        simpa only [U, map_smul_eq_mul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hfn_pos)] using hle0
      have hmul := mul_le_mul_of_nonneg_left hle hfn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hfn_pos.ne', one_mul, mul_comm] at hmul
      exact hmul

private lemma exists_min_on_closed_of_seminorm {n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) (hN : ∀ X, N X = 0 → X = 0)
    {F : Set (Matrix (Fin n) (Fin n) ℝ)} (hF_closed : IsClosed F) (hF_ne : F.Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C_hat ∈ F,
      N (M - C_hat) = sInf ((fun C ↦ N (M - C)) '' F) ∧
      ∀ C ∈ F, N (M - C_hat) ≤ N (M - C) := by
  obtain ⟨C₀, hC₀⟩ := hF_ne
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_coercive_of_seminorm N hN
  let R₀ : ℝ := N (M - C₀)
  let B : ℝ := max R₀ 0 / c
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := F ∩ {C | N (M - C) ≤ R₀}
  have hcont_obj : Continuous (fun C : Matrix (Fin n) (Fin n) ℝ ↦ N (M - C)) :=
    (continuous_of_seminorm N).comp (continuous_const.sub continuous_id)
  have hC₀_mem : C₀ ∈ K := ⟨hC₀, le_refl R₀⟩
  let Box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Set.Icc (M i j - B) (M i j + B)
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦
      isCompact_Icc (a := M i j - B) (b := M i j + B) : IsCompact Box).of_isClosed_subset
        (hF_closed.inter (isClosed_le hcont_obj continuous_const))
        fun (C : Matrix (Fin n) (Fin n) ℝ) hC i _ j _ ↦ ?_
    have h1 : c * |M i j - C i j| ≤ N (M - C) :=
      (mul_le_mul_of_nonneg_left (abs_entry_le_frobNorm (M - C) i j) hc_pos.le).trans
        (hcoerc (M - C))
    have hMC : |M i j - C i j| ≤ B := by
      rw [le_div_iff₀ hc_pos, mul_comm]; exact h1.trans (hC.2.trans (le_max_left R₀ 0))
    rw [abs_le] at hMC; exact ⟨by linarith, by linarith⟩
  obtain ⟨C_hat, hC_hat_mem, hC_hat_min⟩ :=
    hK_compact.exists_isMinOn ⟨C₀, hC₀_mem⟩ hcont_obj.continuousOn
  have hle_all : ∀ C ∈ F, N (M - C_hat) ≤ N (M - C) := by
    intro C hC
    by_cases hle : N (M - C) ≤ R₀
    · exact hC_hat_min ⟨hC, hle⟩
    · push Not at hle; exact (hC_hat_min hC₀_mem).trans hle.le
  refine ⟨C_hat, hC_hat_mem.1, le_antisymm ?_ ?_, hle_all⟩
  · refine le_csInf ⟨N (M - C₀), C₀, hC₀, rfl⟩ ?_
    rintro _ ⟨C, hC, rfl⟩; exact hle_all C hC
  · refine csInf_le ⟨0, ?_⟩ ⟨C_hat, hC_hat_mem.1, rfl⟩
    rintro _ ⟨C, _, rfl⟩; exact apply_nonneg N (M - C)

/-- Existence of a best consistent approximation $C = \hat{x} \oslash \hat{x} \in \mathcal{C}_n$ to
any matrix $M \in \mathbb{R}^{n \times n}$ with respect to an arbitrary positive-definite matrix
seminorm (norm) $N$. -/
theorem exists_best_consistent_approx_of_seminorm {n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) (hN : ∀ X, N X = 0 → X = 0)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x_hat : Fin n → ℝ, IsPosVec x_hat ∧
      N (M - tensorQuot x_hat) = distToConsistent N M ∧
      ∀ C : Matrix (Fin n) (Fin n) ℝ, IsConsistentMatrix C →
        N (M - tensorQuot x_hat) ≤ N (M - C) := by
  obtain ⟨C_hat, hC_hat, hdist, hmin⟩ :=
    exists_min_on_closed_of_seminorm N hN (isClosed_setOf_isConsistentMatrix n)
      (nonempty_setOf_isConsistentMatrix n) M
  obtain ⟨x_hat, hx_hat, rfl⟩ := isConsistentMatrix_iff_exists_tensorQuot.mp hC_hat
  exact ⟨x_hat, hx_hat, hdist.trans (distToConsistent_def N M).symm, hmin⟩

/-- Existence of a best consistent approximation $C = \hat{x} \oslash \hat{x} \in \mathcal{C}_n$ to
any matrix $M \in \mathbb{R}^{n \times n}$ with respect to any `NormedAddCommGroup` and
`NormedSpace ℝ` structure linearly equivalent to $\mathbb{R}^{n \times n}$. -/
theorem exists_best_consistent_approx_of_normedSpace {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] E)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x_hat : Fin n → ℝ, IsPosVec x_hat ∧
      ‖e (M - tensorQuot x_hat)‖ = distToConsistent (fun X ↦ ‖e X‖) M ∧
      ∀ C : Matrix (Fin n) (Fin n) ℝ, IsConsistentMatrix C →
        ‖e (M - tensorQuot x_hat)‖ ≤ ‖e (M - C)‖ := by
  let N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ) := (normSeminorm ℝ E).comp e.toLinearMap
  have hN : ∀ X, N X = 0 → X = 0 := fun X hX ↦ by simpa [N] using hX
  have hfn : (N : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun X ↦ ‖e X‖ := by ext X; simp [N]
  simpa only [hfn] using exists_best_consistent_approx_of_seminorm N hN M

/-- Existence of a best consistent approximation $C = \hat{x} \oslash \hat{x} \in \mathcal{C}_n$ to
any matrix $M \in \mathbb{R}^{n \times n}$ with respect to the weighted Frobenius norm
$\|\cdot\|_{F(\varrho)}$. -/
theorem exists_best_consistent_approx {n : ℕ} {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x_hat : Fin n → ℝ, IsPosVec x_hat ∧
      weightedFrobNorm ρ (M - tensorQuot x_hat) = distToConsistent (weightedFrobNorm ρ) M ∧
      ∀ C : Matrix (Fin n) (Fin n) ℝ, IsConsistentMatrix C →
        weightedFrobNorm ρ (M - tensorQuot x_hat) ≤ weightedFrobNorm ρ (M - C) := by
  have hfn : (weightedFrobSeminorm hρ : Matrix (Fin n) (Fin n) ℝ → ℝ) = weightedFrobNorm ρ :=
    funext (weightedFrobSeminorm_apply hρ)
  simpa only [hfn] using exists_best_consistent_approx_of_seminorm (weightedFrobSeminorm hρ)
    (fun X hX ↦ (weightedFrobNorm_eq_zero_iff hρ).mp hX) M

/-- Existence of a best consistent approximation $C = \hat{x} \oslash \hat{x} \in \mathcal{C}_n$ to
any matrix $M \in \mathbb{R}^{n \times n}$ with respect to the unweighted Frobenius norm
$\|\cdot\|_F$. -/
theorem exists_best_consistent_approx_frobNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x_hat : Fin n → ℝ, IsPosVec x_hat ∧
      frobNorm (M - tensorQuot x_hat) = distToConsistent frobNorm M ∧
      ∀ C : Matrix (Fin n) (Fin n) ℝ, IsConsistentMatrix C →
        frobNorm (M - tensorQuot x_hat) ≤ frobNorm (M - C) := by
  have hfn : weightedFrobNorm (onesVec n) = frobNorm := funext weightedFrobNorm_onesVec
  rw [← hfn]; exact exists_best_consistent_approx (isPosVec_onesVec n) M

/-! ### Section 3: Collatz–Wielandt Variational Characterization and Uniqueness -/

/-- The Collatz–Wielandt functional $r_A(x) = \max_{1 \le i \le n} (A x)_i / x_i$ on positive
vectors $x \in \mathbb{R}_+^n$. -/
noncomputable def collatzWielandtRatio {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A *ᵥ x) i / x i
/-- Unfolded definition of `collatzWielandtRatio`. -/
theorem collatzWielandtRatio_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    collatzWielandtRatio A x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A *ᵥ x) i / x i := by rfl

private lemma isIrreducible_of_isPosMatrix' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosMatrix A) : A.IsIrreducible := by
  have hA' := isPosMatrix_iff.mp hA
  have hprim : A.IsPrimitive :=
    ⟨fun i j ↦ (hA' i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hA' i j⟩
  exact hprim.isIrreducible

/-- For a strictly positive matrix $A$, its canonical Perron eigenvector `Matrix.perronVec A` is
strictly positive. -/
theorem isPosVec_perronVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPosMatrix A) :
    IsPosVec (Matrix.perronVec A) :=
  isPosVec_iff.mpr fun i ↦ Matrix.perronVec_pos (isIrreducible_of_isPosMatrix' hA) i

/-- At the Perron eigenvector $\hat{x} = \mathrm{perronVec}\ A$ of a strictly positive matrix $A$,
the Collatz–Wielandt ratio equals the Perron root $\lambda_{\max} = \mathrm{perronRoot}\ A$. -/
theorem collatzWielandtRatio_perronVec {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosMatrix A) :
    collatzWielandtRatio A (Matrix.perronVec A) = Matrix.perronRoot A := by
  have hirr := isIrreducible_of_isPosMatrix' hA
  have heig := Matrix.mulVec_perronVec hirr
  have hpos := isPosVec_iff.mp (isPosVec_perronVec hA)
  rw [collatzWielandtRatio_def]
  have hconst : ∀ i : Fin n,
      (A *ᵥ Matrix.perronVec A) i / Matrix.perronVec A i = Matrix.perronRoot A := fun i ↦ by
    rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hpos i).ne']
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hconst i).le) ?_
  have i₀ : Fin n := ⟨0, NeZero.pos n⟩
  exact (hconst i₀).symm.le.trans
    (Finset.le_sup' (fun i ↦ (A *ᵥ Matrix.perronVec A) i / Matrix.perronVec A i)
      (Finset.mem_univ i₀))

/-- Variational lower bound for the Collatz–Wielandt functional: for any strictly positive matrix
$A$ and strictly positive vector $x > 0$, $\mathrm{perronRoot}\ A \le r_A(x)$. -/
theorem collatzWielandtRatio_perronVec_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosMatrix A) {x : Fin n → ℝ} (hx : IsPosVec x) :
    Matrix.perronRoot A ≤ collatzWielandtRatio A x := by
  have hA' := isPosMatrix_iff.mp hA
  have hx' := isPosVec_iff.mp hx
  have hirr := isIrreducible_of_isPosMatrix' hA
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hAx : A *ᵥ x ≤ collatzWielandtRatio A x • x := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, ← div_le_iff₀ (hx' i), collatzWielandtRatio_def]
    exact Finset.le_sup' (fun j ↦ (A *ᵥ x) j / x j) (Finset.mem_univ i)
  exact Matrix.le_of_smul_le_mulVec (fun i j ↦ (hA' i j).le) hx' hAx
    (Matrix.perronVec_nonneg A) (Matrix.perronVec_ne_zero hirr)
    (Matrix.mulVec_perronVec hirr).ge

/-- Collatz–Wielandt variational characterization of the Perron root:
$\lambda_{\max}(A) = \inf_{x > 0} r_A(x)$ for every strictly positive matrix $A$. -/
theorem collatzWielandtRatio_eq_sInf {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosMatrix A) :
    Matrix.perronRoot A =
      sInf {r : ℝ | ∃ x : Fin n → ℝ, IsPosVec x ∧ r = collatzWielandtRatio A x} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf
      ⟨collatzWielandtRatio A (Matrix.perronVec A), Matrix.perronVec A, isPosVec_perronVec hA, rfl⟩
      ?_
    rintro _ ⟨x, hx, rfl⟩; exact collatzWielandtRatio_perronVec_le hA hx
  · refine csInf_le ⟨Matrix.perronRoot A, ?_⟩
      ⟨Matrix.perronVec A, isPosVec_perronVec hA, (collatzWielandtRatio_perronVec hA).symm⟩
    rintro _ ⟨x, hx, rfl⟩; exact collatzWielandtRatio_perronVec_le hA hx

private lemma perronRoot_transpose_eq' {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPosMatrix A) : Matrix.perronRoot Aᵀ = Matrix.perronRoot A := by
  have hAt : IsPosMatrix Aᵀ := isPosMatrix_iff.mpr fun i j ↦ isPosMatrix_iff.mp hA j i
  let v := Matrix.perronVec A; let z := Matrix.perronVec Aᵀ
  have hv : A *ᵥ v = Matrix.perronRoot A • v :=
    Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix' hA)
  have hz : Aᵀ *ᵥ z = Matrix.perronRoot Aᵀ • z :=
    Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix' hAt)
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hdot_pos : 0 < v ⬝ᵥ z :=
    Finset.sum_pos (fun i _ ↦ mul_pos (isPosVec_iff.mp (isPosVec_perronVec hA) i)
      (isPosVec_iff.mp (isPosVec_perronVec hAt) i)) Finset.univ_nonempty
  have hbilin : v ⬝ᵥ (Aᵀ *ᵥ z) = (A *ᵥ v) ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hz, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hbilin
  exact mul_right_cancel₀ hdot_pos.ne' hbilin

/-- Uniqueness of the Collatz–Wielandt minimizer up to positive scaling: if $A > 0$, $x > 0$, and
$r_A(x) = \mathrm{perronRoot}\ A$, then $x$ is a Perron eigenvector of $A$ and a positive scalar
multiple of `Matrix.perronVec A`. -/
theorem exists_pos_smul_of_collatzWielandtRatio_eq_perronRoot {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPosMatrix A) {x : Fin n → ℝ} (hx : IsPosVec x)
    (hmin : collatzWielandtRatio A x = Matrix.perronRoot A) :
    A *ᵥ x = Matrix.perronRoot A • x ∧
      ∃ c : ℝ, 0 < c ∧ x = c • Matrix.perronVec A := by
  have hx' := isPosVec_iff.mp hx
  have hAt : IsPosMatrix Aᵀ := isPosMatrix_iff.mpr fun i j ↦ isPosMatrix_iff.mp hA j i
  have hirr := isIrreducible_of_isPosMatrix' hA
  let z := Matrix.perronVec Aᵀ
  have hz_pos := isPosVec_iff.mp (isPosVec_perronVec hAt)
  have hz_eig : Aᵀ *ᵥ z = Matrix.perronRoot A • z := by
    rw [← perronRoot_transpose_eq' hA]
    exact Matrix.mulVec_perronVec (isIrreducible_of_isPosMatrix' hAt)
  have hle : ∀ i : Fin n, 0 ≤ Matrix.perronRoot A * x i - (A *ᵥ x) i := fun i ↦ by
    have hi : (A *ᵥ x) i / x i ≤ Matrix.perronRoot A := by
      rw [← hmin, collatzWielandtRatio_def]
      exact Finset.le_sup' (fun j ↦ (A *ᵥ x) j / x j) (Finset.mem_univ i)
    rw [div_le_iff₀ (hx' i)] at hi; linarith
  have hsum_zero : ∑ i : Fin n, z i * (Matrix.perronRoot A * x i - (A *ᵥ x) i) = 0 := by
    have hsplit : ∑ i : Fin n, z i * (Matrix.perronRoot A * x i - (A *ᵥ x) i) =
        Matrix.perronRoot A * (x ⬝ᵥ z) - (A *ᵥ x) ⬝ᵥ z := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hbilin : (A *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Aᵀ *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hsplit, hbilin, hz_eig, dotProduct_smul, smul_eq_mul, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hz_pos i).le (hle i)).mp hsum_zero
  have heig : A *ᵥ x = Matrix.perronRoot A • x := by
    ext i
    have hi := (mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i))).resolve_left (hz_pos i).ne'
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  refine ⟨heig, ?_⟩
  obtain ⟨c, hc⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hirr heig
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hci₀ : 0 < c * Matrix.perronVec A i₀ := by
    have hxi₀ : x i₀ = c * Matrix.perronVec A i₀ := by simpa [Pi.smul_apply] using congr_fun hc i₀
    rw [← hxi₀]; exact hx' i₀
  exact ⟨c, pos_of_mul_pos_left hci₀ (isPosVec_iff.mp (isPosVec_perronVec hA) i₀).le, hc⟩

/-- Any positive vector $x > 0$ attaining the Collatz–Wielandt minimum defines the same consistent
matrix $x \oslash x = \mathrm{perronVec}\ A \oslash \mathrm{perronVec}\ A$. -/
theorem tensorQuot_eq_perronVec_of_collatzWielandtRatio_eq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPosMatrix A) {x : Fin n → ℝ} (hx : IsPosVec x)
    (hmin : collatzWielandtRatio A x = Matrix.perronRoot A) :
    tensorQuot x = tensorQuot (Matrix.perronVec A) := by
  obtain ⟨_, c, hc_pos, rfl⟩ :=
    exists_pos_smul_of_collatzWielandtRatio_eq_perronRoot hA hx hmin
  exact tensorQuot_smul hc_pos.ne' (Matrix.perronVec A)

/-! ### Section 4: Additive Consistent Approximation in Arbitrary Matrix Norms -/

/-- The distance $\mathrm{dist}(S, \mathcal{A}_n) = \inf_{y \in \mathbb{R}^n} \|S - y \ominus y\|$
from a matrix $S$ to the additively consistent subspace $\mathcal{A}_n$ with respect to a matrix
norm functional `norm`. -/
noncomputable def distToAddConsistent {n : ℕ} (norm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (Set.range fun y : Fin n → ℝ ↦ norm (S - tensorDiff y))
/-- Unfolded definition of `distToAddConsistent`. -/
theorem distToAddConsistent_def {n : ℕ} (norm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    distToAddConsistent norm S =
      sInf (Set.range fun y : Fin n → ℝ ↦ norm (S - tensorDiff y)) := by rfl

/-- Equivalence between the infimum over $y \in \mathbb{R}^n$ of $\|S - y \ominus y\|$ and the
infimum over $A \in \mathcal{A}_n$ of $\|S - A\|$. -/
theorem distToAddConsistent_eq_sInf_isAddConsistentMatrix {n : ℕ}
    (norm : Matrix (Fin n) (Fin n) ℝ → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    distToAddConsistent norm S =
      sInf ((fun A ↦ norm (S - A)) '' {A | IsAddConsistentMatrix A}) := by
  rw [distToAddConsistent_def]; congr 1; ext r
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq,
    isAddConsistentMatrix_iff_exists_tensorDiff]
  exact ⟨fun ⟨y, h⟩ ↦ ⟨tensorDiff y, ⟨y, rfl⟩, h⟩, fun ⟨_, ⟨y, rfl⟩, h⟩ ↦ ⟨y, h⟩⟩

/-- The additively consistent subspace $\mathcal{A}_n$ is closed in $\mathbb{R}^{n \times n}$. -/
theorem isClosed_setOf_isAddConsistentMatrix (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | IsAddConsistentMatrix A} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | IsAddConsistentMatrix A} =
      (⋂ (i : Fin n) (j : Fin n), {A : Matrix (Fin n) (Fin n) ℝ | A i j = -A j i}) ∩
      (⋂ (i : Fin n) (j : Fin n) (k : Fin n),
        {A : Matrix (Fin n) (Fin n) ℝ | A i j = A i k + A k j}) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isAddConsistentMatrix_iff,
      isSkewSymmMatrix_iff]
  rw [heq]
  have hcont (a b : Fin n) : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A a b :=
    (continuous_apply b).comp (continuous_apply a)
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hcont i j) (hcont j i).neg).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_eq (hcont i j) ((hcont i k).add (hcont k j)))

/-- Existence of a best additively consistent approximation $\hat{y} \ominus \hat{y} \in
\mathcal{A}_n$ to any matrix $S \in \mathbb{R}^{n \times n}$ with respect to an arbitrary
positive-definite matrix seminorm (norm) $N$. -/
theorem exists_best_addConsistent_approx_of_seminorm {n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) (hN : ∀ X, N X = 0 → X = 0)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ∃ y_hat : Fin n → ℝ,
      N (S - tensorDiff y_hat) = distToAddConsistent N S ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, IsAddConsistentMatrix A →
        N (S - tensorDiff y_hat) ≤ N (S - A) := by
  obtain ⟨A_hat, hA_hat, hdist, hmin⟩ :=
    exists_min_on_closed_of_seminorm N hN (isClosed_setOf_isAddConsistentMatrix n)
      ⟨0, isAddConsistentMatrix_zero n⟩ S
  obtain ⟨y_hat, rfl⟩ := isAddConsistentMatrix_iff_exists_tensorDiff.mp hA_hat
  exact ⟨y_hat, hdist.trans (distToAddConsistent_eq_sInf_isAddConsistentMatrix N S).symm, hmin⟩

/-- Uniqueness of the best additively consistent approximation under strict convexity: if a
positive-definite matrix seminorm $N$ is strictly convex on its unit sphere, then any two
minimizers $A_1, A_2 \in \mathcal{A}_n$ attaining $\mathrm{dist}(S, \mathcal{A}_n)$ coincide. -/
theorem unique_best_addConsistent_approx_of_strictConvex {n : ℕ}
    (N : Seminorm ℝ (Matrix (Fin n) (Fin n) ℝ)) (hN : ∀ X, N X = 0 → X = 0)
    (hSC : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      N X = 1 → N Y = 1 → X ≠ Y → N ((1 / 2 : ℝ) • (X + Y)) < 1)
    {S A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : IsAddConsistentMatrix A₁) (hA₂ : IsAddConsistentMatrix A₂)
    (hmin₁ : N (S - A₁) = distToAddConsistent N S)
    (hmin₂ : N (S - A₂) = distToAddConsistent N S) :
    A₁ = A₂ := by
  set d := distToAddConsistent N S
  rcases (hmin₁ ▸ apply_nonneg N (S - A₁) : 0 ≤ d).eq_or_lt with hd0 | hd_pos
  · exact (sub_eq_zero.mp (hN _ (hmin₁.trans hd0.symm))).symm.trans
      (sub_eq_zero.mp (hN _ (hmin₂.trans hd0.symm)))
  · by_contra hne
    let X : Matrix (Fin n) (Fin n) ℝ := d⁻¹ • (S - A₁)
    let Y : Matrix (Fin n) (Fin n) ℝ := d⁻¹ • (S - A₂)
    have hNX : N X = 1 := by
      simp only [X, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), hmin₁,
        inv_mul_cancel₀ hd_pos.ne']
    have hNY : N Y = 1 := by
      simp only [Y, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), hmin₂,
        inv_mul_cancel₀ hd_pos.ne']
    have hXY : X ≠ Y := fun hEq ↦ by
      have hsub : S - A₁ = S - A₂ := by
        simpa [X, Y, smul_smul, mul_inv_cancel₀ hd_pos.ne'] using congr_arg (fun Z ↦ d • Z) hEq
      exact hne (by ext i j; have := congr_fun (congr_fun hsub i) j; simp at this; linarith)
    have hmid_lt : N ((1 / 2 : ℝ) • (X + Y)) < 1 := hSC X Y hNX hNY hXY
    let M_mid : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A₁ + A₂)
    have hM_mid : IsAddConsistentMatrix M_mid := (hA₁.add hA₂).smul (1 / 2 : ℝ)
    have hmid_eq : (1 / 2 : ℝ) • (X + Y) = d⁻¹ • (S - M_mid) := by
      ext i j
      simp only [X, Y, M_mid, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hmid_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)] at hmid_lt
    have hlt_d : N (S - M_mid) < d := by
      have := mul_lt_mul_of_pos_left hmid_lt hd_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul, mul_one] at this
    have hd_le : d ≤ N (S - M_mid) := by
      rw [show d = distToAddConsistent N S from rfl,
        distToAddConsistent_eq_sInf_isAddConsistentMatrix]
      refine csInf_le ⟨0, ?_⟩ ⟨M_mid, hM_mid, rfl⟩
      rintro _ ⟨A, _, rfl⟩; exact apply_nonneg N (S - A)
    exact (lt_of_lt_of_le hlt_d hd_le).false

/-! ### Section 5: Orthogonal Projection $\mathcal{P}_{\mathcal{A}}$ and Direct Sum Decomposition -/

/-- The weighted row mean $y_i = \frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j s_{ij}$ of a matrix
$S \in \mathbb{R}^{n \times n}$. -/
noncomputable def weightedRowMean {n : ℕ} (ρ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  (weightSum ρ)⁻¹ * ∑ j, ρ j * S i j
/-- Unfolded definition of `weightedRowMean`. -/
theorem weightedRowMean_def {n : ℕ} (ρ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    weightedRowMean ρ S = fun i ↦ (weightSum ρ)⁻¹ * ∑ j, ρ j * S i j := by rfl
/-- Coordinate evaluation of `weightedRowMean`. -/
@[simp, grind =] theorem weightedRowMean_apply {n : ℕ} (ρ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    weightedRowMean ρ S i = (weightSum ρ)⁻¹ * ∑ j, ρ j * S i j := by rfl

/-- The orthogonal projection $\mathcal{P}_{\mathcal{A}} S = y \ominus y$ of a matrix $S$ onto the
additively consistent subspace $\mathcal{A}_n$ with respect to the weighted Frobenius inner product,
where $y$ is the vector of weighted row means of $S$. -/
noncomputable def addConsistentProj {n : ℕ} (ρ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  tensorDiff (weightedRowMean ρ S)
/-- Unfolded definition of `addConsistentProj`. -/
theorem addConsistentProj_def {n : ℕ} (ρ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    addConsistentProj ρ S = tensorDiff (weightedRowMean ρ S) := by rfl
/-- Entrywise evaluation of `addConsistentProj`. -/
@[simp, grind =] theorem addConsistentProj_apply {n : ℕ} (ρ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    addConsistentProj ρ S i j = weightedRowMean ρ S i - weightedRowMean ρ S j := by
  rw [addConsistentProj_def, tensorDiff_apply]

/-- The unweighted arithmetic row mean $\frac{1}{n} \sum_{j=1}^n s_{ij}$ of a matrix $S$. -/
noncomputable def rowMean {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j, S i j
/-- Unfolded definition of `rowMean`. -/
theorem rowMean_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    rowMean S = fun i ↦ (n : ℝ)⁻¹ * ∑ j, S i j := by rfl
/-- Coordinate evaluation of `rowMean`. -/
@[simp, grind =] theorem rowMean_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowMean S i = (n : ℝ)⁻¹ * ∑ j, S i j := by rfl
/-- For unit weights $\varrho = e$, `weightedRowMean` coincides with `rowMean`. -/
@[simp] theorem weightedRowMean_onesVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    weightedRowMean (onesVec n) S = rowMean S := by
  ext i; simp [weightedRowMean_apply, rowMean_apply]

/-- The unweighted orthogonal projection onto $\mathcal{A}_n$ with respect to the standard
Frobenius inner product ($\varrho = e$). -/
noncomputable def unweightedAddConsistentProj {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  addConsistentProj (onesVec n) S
/-- Unfolded definition of `unweightedAddConsistentProj`. -/
theorem unweightedAddConsistentProj_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    unweightedAddConsistentProj S = addConsistentProj (onesVec n) S := by rfl
/-- Entrywise evaluation of `unweightedAddConsistentProj`. -/
@[simp, grind =] theorem unweightedAddConsistentProj_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    unweightedAddConsistentProj S i j = rowMean S i - rowMean S j := by
  simp [unweightedAddConsistentProj_def]
/-- The projection $\mathcal{P}_{\mathcal{A}} S$ is always additively consistent. -/
theorem isAddConsistentMatrix_addConsistentProj {n : ℕ} (ρ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    IsAddConsistentMatrix (addConsistentProj ρ S) :=
  isAddConsistentMatrix_tensorDiff (weightedRowMean ρ S)
/-- The projection $\mathcal{P}_{\mathcal{A}} S$ is always skew-symmetric. -/
theorem isSkewSymmMatrix_addConsistentProj {n : ℕ} (ρ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewSymmMatrix (addConsistentProj ρ S) :=
  (isAddConsistentMatrix_addConsistentProj ρ S).isSkewSymmMatrix

/-- Additivity of the projection operator $\mathcal{P}_{\mathcal{A}}$. -/
theorem addConsistentProj_add {n : ℕ} (ρ : Fin n → ℝ) (S T : Matrix (Fin n) (Fin n) ℝ) :
    addConsistentProj ρ (S + T) = addConsistentProj ρ S + addConsistentProj ρ T := by
  ext i j
  simp only [addConsistentProj_apply, Matrix.add_apply, weightedRowMean_apply]
  have hrow (a : Fin n) :
      (weightSum ρ)⁻¹ * ∑ k, ρ k * (S a k + T a k) =
        (weightSum ρ)⁻¹ * ∑ k, ρ k * S a k + (weightSum ρ)⁻¹ * ∑ k, ρ k * T a k := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hrow i, hrow j]; ring

/-- Homogeneity of the projection operator $\mathcal{P}_{\mathcal{A}}$. -/
theorem addConsistentProj_smul {n : ℕ} (ρ : Fin n → ℝ) (c : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    addConsistentProj ρ (c • S) = c • addConsistentProj ρ S := by
  ext i j
  simp only [addConsistentProj_apply, Matrix.smul_apply, smul_eq_mul, weightedRowMean_apply]
  have hrow (a : Fin n) :
      (weightSum ρ)⁻¹ * ∑ k, ρ k * (c * S a k) = c * ((weightSum ρ)⁻¹ * ∑ k, ρ k * S a k) := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrow i, hrow j]; ring

private lemma sum_weighted_skewSymm_eq_zero {n : ℕ} (ρ : Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSkewSymmMatrix S) :
    ∑ i, ∑ j, ρ i * ρ j * S i j = 0 := by
  have hS' := isSkewSymmMatrix_iff.mp hS
  have hswap : ∑ i, ∑ j, ρ i * ρ j * S i j = -(∑ i, ∑ j, ρ i * ρ j * S i j) := by
    calc ∑ i, ∑ j, ρ i * ρ j * S i j = ∑ j, ∑ i, ρ i * ρ j * S i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(ρ j * ρ i * S j i) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hS' i j]; ring
      _ = -(∑ i, ∑ j, ρ i * ρ j * S i j) := by simp only [Finset.sum_neg_distrib]
  linarith

private lemma sum_mul_weightedRowMean_eq_zero {n : ℕ} (ρ : Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSkewSymmMatrix S) :
    ∑ j, ρ j * weightedRowMean ρ S j = 0 := by
  have h1 : ∑ j, ρ j * weightedRowMean ρ S j =
      (weightSum ρ)⁻¹ * ∑ j, ∑ k, ρ j * ρ k * S j k := by
    simp only [weightedRowMean_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, sum_weighted_skewSymm_eq_zero ρ hS, mul_zero]

private lemma sum_weighted_sub_addConsistentProj_eq_zero {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSkewSymmMatrix S) (i : Fin n) :
    ∑ j, ρ j * (S - addConsistentProj ρ S) i j = 0 := by
  have hW : weightSum ρ ≠ 0 := (weightSum_pos hρ).ne'
  have h1 : ∑ j, ρ j * (S - addConsistentProj ρ S) i j =
      (∑ j, ρ j * S i j) - weightedRowMean ρ S i * weightSum ρ +
        ∑ j, ρ j * weightedRowMean ρ S j := by
    simp only [Matrix.sub_apply, addConsistentProj_apply, weightSum_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_mul_weightedRowMean_eq_zero ρ hS, add_zero, weightedRowMean_apply,
    mul_right_comm, inv_mul_cancel₀ hW, one_mul, sub_self]

/-- Orthogonality of the projection residual: for $S \in \mathcal{S}_n$ and $\varrho > 0$,
$\langle S - \mathcal{P}_{\mathcal{A}} S, z \ominus z \rangle_{F(\varrho)} = 0$ for every
$z \in \mathbb{R}^n$. -/
theorem weightedFrobInner_sub_addConsistentProj_tensorDiff_eq_zero {n : ℕ} [NeZero n]
    {ρ : Fin n → ℝ} (hρ : IsPosVec ρ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSkewSymmMatrix S) (z : Fin n → ℝ) :
    weightedFrobInner ρ (S - addConsistentProj ρ S) (tensorDiff z) = 0 := by
  let R : Matrix (Fin n) (Fin n) ℝ := S - addConsistentProj ρ S
  have hR_skew : ∀ i j : Fin n, R i j = -R j i :=
    isSkewSymmMatrix_iff.mp (hS.sub (isSkewSymmMatrix_addConsistentProj ρ S))
  have hR_row (i : Fin n) : ∑ j, ρ j * R i j = 0 :=
    sum_weighted_sub_addConsistentProj_eq_zero hρ hS i
  have hR_col (j : Fin n) : ∑ i, ρ i * R i j = 0 := by
    have hneg : ∑ i, ρ i * R i j = -(∑ i, ρ i * R j i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hR_skew i j, mul_neg]
    rw [hneg, hR_row j, neg_zero]
  change weightedFrobInner ρ R (tensorDiff z) = 0
  have hsplit : weightedFrobInner ρ R (tensorDiff z) =
      (∑ i, ρ i * z i * (∑ j, ρ j * R i j)) - (∑ j, ρ j * z j * (∑ i, ρ i * R i j)) := by
    rw [weightedFrobInner_def]; simp only [tensorDiff_apply, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ ρ j * z j * (ρ i * R i j)), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]; simp only [hR_row, hR_col, mul_zero, Finset.sum_const_zero, sub_self]

/-- Pythagorean decomposition for the projection $\mathcal{P}_{\mathcal{A}}$: for every
$S \in \mathcal{S}_n$ and every $A \in \mathcal{A}_n$,
$\|S - A\|_{F(\varrho)}^2 = \|S - \mathcal{P}_{\mathcal{A}} S\|_{F(\varrho)}^2 +
\|\mathcal{P}_{\mathcal{A}} S - A\|_{F(\varrho)}^2$. -/
theorem weightedFrobNormSq_sub_tensorDiff_eq {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSkewSymmMatrix S)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsAddConsistentMatrix A) :
    weightedFrobNormSq ρ (S - A) =
      weightedFrobNormSq ρ (S - addConsistentProj ρ S) +
        weightedFrobNormSq ρ (addConsistentProj ρ S - A) := by
  obtain ⟨z, hz⟩ := isAddConsistentMatrix_iff_exists_tensorDiff.mp
    ((isAddConsistentMatrix_addConsistentProj ρ S).sub hA)
  have horth :
      weightedFrobInner ρ (S - addConsistentProj ρ S) (addConsistentProj ρ S - A) = 0 := by
    rw [hz]; exact weightedFrobInner_sub_addConsistentProj_tensorDiff_eq_zero hρ hS z
  have hexpand : weightedFrobNormSq ρ (S - A) =
      weightedFrobNormSq ρ (S - addConsistentProj ρ S) +
        2 * weightedFrobInner ρ (S - addConsistentProj ρ S) (addConsistentProj ρ S - A) +
        weightedFrobNormSq ρ (addConsistentProj ρ S - A) := by
    simp only [weightedFrobNormSq_def, weightedFrobInner_def, Matrix.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, horth, mul_zero, add_zero]

/-- For every skew-symmetric matrix $S \in \mathcal{S}_n$ and positive weight vector $\varrho$,
$\mathcal{P}_{\mathcal{A}} S \in \mathcal{A}_n$ is the unique additively consistent matrix
minimizing $\|S - A\|_{F(\varrho)}$ over $A \in \mathcal{A}_n$. -/
theorem addConsistentProj_unique_minimizer {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSkewSymmMatrix S)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsAddConsistentMatrix A) :
    weightedFrobNorm ρ (S - addConsistentProj ρ S) ≤ weightedFrobNorm ρ (S - A) ∧
      (weightedFrobNorm ρ (S - A) = weightedFrobNorm ρ (S - addConsistentProj ρ S) ↔
        A = addConsistentProj ρ S) := by
  have hpyth := weightedFrobNormSq_sub_tensorDiff_eq hρ hS hA
  have hnn2 := weightedFrobNormSq_nonneg hρ (addConsistentProj ρ S - A)
  refine ⟨Real.sqrt_le_sqrt (by linarith), ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hsq_eq : weightedFrobNormSq ρ (S - A) =
      weightedFrobNormSq ρ (S - addConsistentProj ρ S) := by
    rw [← sq_weightedFrobNorm hρ (S - A),
      ← sq_weightedFrobNorm hρ (S - addConsistentProj ρ S), heq]
  exact (sub_eq_zero.mp ((weightedFrobNormSq_eq_zero_iff hρ).mp (by linarith))).symm

/-- A skew-symmetric matrix $S \in \mathcal{S}_n$ belongs to the additively consistent subspace
$\mathcal{A}_n$ if and only if $\mathcal{P}_{\mathcal{A}} S = S$. -/
theorem isAddConsistentMatrix_iff_addConsistentProj_eq_self {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSkewSymmMatrix S) :
    IsAddConsistentMatrix S ↔ addConsistentProj ρ S = S := by
  refine ⟨fun hA ↦ ?_, fun hEq ↦ hEq ▸ isAddConsistentMatrix_addConsistentProj ρ S⟩
  have hmin := (addConsistentProj_unique_minimizer hρ hS hA).1
  have hzero : weightedFrobNorm ρ (S - S) = 0 := by
    rw [sub_self, (weightedFrobNorm_eq_zero_iff hρ).mpr rfl]
  exact (sub_eq_zero.mp ((weightedFrobNorm_eq_zero_iff hρ).mp
    (le_antisymm (hzero ▸ hmin) (weightedFrobNorm_nonneg ρ _)))).symm

/-- Orthogonal direct-sum decomposition of the skew-symmetric subspace $\mathcal{S}_n$: every
$S \in \mathcal{S}_n$ decomposes uniquely as $S = A + B$ with $A \in \mathcal{A}_n$ and
$B \in \mathcal{S}_n$ orthogonal to $\mathcal{A}_n$ under
$\langle \cdot, \cdot \rangle_{F(\varrho)}$, given by $A = \mathcal{P}_{\mathcal{A}} S$ and
$B = S - \mathcal{P}_{\mathcal{A}} S$. -/
theorem skewSymm_orthogonal_decomp {n : ℕ} [NeZero n] {ρ : Fin n → ℝ} (hρ : IsPosVec ρ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ skewSymmSubmodule n) :
    S = addConsistentProj ρ S + (S - addConsistentProj ρ S) ∧
    addConsistentProj ρ S ∈ addConsistentSubmodule n ∧
    (S - addConsistentProj ρ S) ∈ skewSymmSubmodule n ∧
    (∀ A ∈ addConsistentSubmodule n,
      weightedFrobInner ρ (S - addConsistentProj ρ S) A = 0) ∧
    ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      S = A + B → A ∈ addConsistentSubmodule n →
      (∀ C ∈ addConsistentSubmodule n, weightedFrobInner ρ B C = 0) →
      A = addConsistentProj ρ S ∧ B = S - addConsistentProj ρ S := by
  have hS' : IsSkewSymmMatrix S := mem_skewSymmSubmodule_iff.mp hS
  have horth : ∀ A ∈ addConsistentSubmodule n,
      weightedFrobInner ρ (S - addConsistentProj ρ S) A = 0 := by
    intro A hA
    obtain ⟨z, rfl⟩ := isAddConsistentMatrix_iff_exists_tensorDiff.mp
      (mem_addConsistentSubmodule_iff.mp hA)
    exact weightedFrobInner_sub_addConsistentProj_tensorDiff_eq_zero hρ hS' z
  refine ⟨(add_sub_cancel _ _).symm,
    mem_addConsistentSubmodule_iff.mpr (isAddConsistentMatrix_addConsistentProj ρ S),
    mem_skewSymmSubmodule_iff.mpr (hS'.sub (isSkewSymmMatrix_addConsistentProj ρ S)),
    horth, fun A B hAB hA hB_orth ↦ ?_⟩
  have hB_eq : B = S - A := eq_sub_of_add_eq' hAB.symm
  let D : Matrix (Fin n) (Fin n) ℝ := addConsistentProj ρ S - A
  have hD_mem : D ∈ addConsistentSubmodule n :=
    mem_addConsistentSubmodule_iff.mpr
      ((isAddConsistentMatrix_addConsistentProj ρ S).sub (mem_addConsistentSubmodule_iff.mp hA))
  have hD_eq : D = B - (S - addConsistentProj ρ S) := by
    ext i j; simp only [D, hB_eq, Matrix.sub_apply]; ring
  have hD_norm : weightedFrobNormSq ρ D = 0 := by
    have hsub : weightedFrobInner ρ (B - (S - addConsistentProj ρ S)) D =
        weightedFrobInner ρ B D - weightedFrobInner ρ (S - addConsistentProj ρ S) D := by
      simp only [weightedFrobInner_def, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc weightedFrobNormSq ρ D = weightedFrobInner ρ D D := weightedFrobNormSq_def ρ D
      _ = weightedFrobInner ρ (B - (S - addConsistentProj ρ S)) D := by rw [hD_eq]
      _ = weightedFrobInner ρ B D - weightedFrobInner ρ (S - addConsistentProj ρ S) D := hsub
      _ = 0 := by rw [hB_orth D hD_mem, horth D hD_mem, sub_self]
  have hA_eq : A = addConsistentProj ρ S :=
    (sub_eq_zero.mp ((weightedFrobNormSq_eq_zero_iff hρ).mp hD_norm)).symm
  exact ⟨hA_eq, by rw [hB_eq, hA_eq]⟩

/-- Counterexample demonstrating that if $y_0, \dots, y_{n-2}$ are fixed by the weighted row mean
formula $y_i = \frac{1}{|\varrho|} \sum_j \varrho_j s_{ij}$ without an additive offset $+ y_{n-1}$,
then $y_{n-1}$ cannot be chosen arbitrarily in $\mathbb{R}$: for an explicit $S \in \mathcal{S}_3$
with $\varrho = (1, 1, 1)$, setting $y_2 = 0$ yields $y \ominus y \ne \mathcal{P}_{\mathcal{A}} S$
and strictly larger Frobenius approximation error. -/
theorem errata_lem_4_1_arbitrary_yn_counterexample :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ),
      IsSkewSymmMatrix S ∧
      (∀ i : Fin 3, i < Fin.last 2 → y i = weightedRowMean (onesVec 3) S i) ∧
      y (Fin.last 2) = 0 ∧
      tensorDiff y ≠ addConsistentProj (onesVec 3) S ∧
      weightedFrobNorm (onesVec 3) (S - addConsistentProj (onesVec 3) S) <
        weightedFrobNorm (onesVec 3) (S - tensorDiff y) := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 3; 0, 0, 0; -3, 0, 0]
  let y : Fin 3 → ℝ := ![1, 0, 0]
  have hS : IsSkewSymmMatrix S := by
    rw [isSkewSymmMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> norm_num [S]
  have hy_lt : ∀ i : Fin 3, i < Fin.last 2 → y i = weightedRowMean (onesVec 3) S i := by
    intro i hi
    fin_cases i
    · simp only [weightedRowMean_apply, weightSum_onesVec, onesVec_apply, Fin.sum_univ_three]
      norm_num [y, S]
    · simp only [weightedRowMean_apply, weightSum_onesVec, onesVec_apply, Fin.sum_univ_three]
      norm_num [y, S]
    · exact absurd hi (lt_irrefl _)
  have hne : tensorDiff y ≠ addConsistentProj (onesVec 3) S := by
    intro hEq; have h02 := congr_fun (congr_fun hEq 0) 2
    simp only [tensorDiff_apply, addConsistentProj_apply, weightedRowMean_apply,
      weightSum_onesVec, onesVec_apply, Fin.sum_univ_three] at h02
    norm_num [y, S] at h02
  have hmin := addConsistentProj_unique_minimizer (isPosVec_onesVec 3) hS
    (isAddConsistentMatrix_tensorDiff y)
  exact ⟨S, y, hS, hy_lt, rfl, hne,
    lt_of_le_of_ne hmin.1 fun heq ↦ hne (hmin.2.mp heq.symm)⟩

/-! ### Section 6: Logarithmic Consistent Approximation -/

/-- The logarithmic consistent (generalized geometric mean) priority vector
$w_i = \left(\prod_{k=1}^n m_{ik}^{\varrho_k}\right)^{1/|\varrho|}$. -/
noncomputable def logPriorityVec {n : ℕ} (ρ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  (∏ k, (M i k) ^ (ρ k)) ^ (weightSum ρ)⁻¹
/-- Unfolded definition of `logPriorityVec`. -/
theorem logPriorityVec_def {n : ℕ} (ρ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    logPriorityVec ρ M = fun i ↦ (∏ k, (M i k) ^ (ρ k)) ^ (weightSum ρ)⁻¹ := by rfl
/-- Coordinate evaluation of `logPriorityVec`. -/
@[simp, grind =] theorem logPriorityVec_apply {n : ℕ} (ρ : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    logPriorityVec ρ M i = (∏ k, (M i k) ^ (ρ k)) ^ (weightSum ρ)⁻¹ := by rfl

/-- For any strictly positive matrix $M$, the logarithmic priority vector
$w = \mathrm{logPriorityVec}\ \varrho\ M$ is strictly positive. -/
theorem isPosVec_logPriorityVec {n : ℕ} (ρ : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosVec (logPriorityVec ρ M) := by
  have hM' := isPosMatrix_iff.mp hM
  rw [isPosVec_iff]; intro i; rw [logPriorityVec_apply]
  exact Real.rpow_pos_of_pos
    (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hM' i k) (ρ k)) _

/-- The logarithm of the generalized geometric mean priority vector equals the weighted row mean of
$\ln M$: $\ln w_i = \frac{1}{|\varrho|} \sum_{k=1}^n \varrho_k \ln m_{ik}$. -/
theorem log_logPriorityVec_eq_weightedRowMean {n : ℕ} (ρ : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) (i : Fin n) :
    Real.log (logPriorityVec ρ M i) = weightedRowMean ρ (matrixLog M) i := by
  have hM' := isPosMatrix_iff.mp hM
  have hprod_pos : 0 < ∏ k, (M i k) ^ (ρ k) :=
    Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hM' i k) (ρ k)
  rw [logPriorityVec_apply, Real.log_rpow hprod_pos,
    Real.log_prod (fun k _ ↦ (Real.rpow_pos_of_pos (hM' i k) (ρ k)).ne'), weightedRowMean_apply]
  exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [Real.log_rpow (hM' i k), matrixLog_apply])

/-- For every PC matrix $M \in \mathcal{M}_n$ and positive weight vector $\varrho > 0$,
$C = w \oslash w$ with $w = \mathrm{logPriorityVec}\ \varrho\ M$ is a consistent matrix in
$\mathcal{C}_n$ and is the unique consistent matrix minimizing $\|\ln M - \ln C'\|_{F(\varrho)}$
over $C' \in \mathcal{C}_n$. -/
theorem tensorQuot_logPriorityVec_unique_minimizer {n : ℕ} [NeZero n] {ρ : Fin n → ℝ}
    (hρ : IsPosVec ρ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPCMatrix M) :
    let C := tensorQuot (logPriorityVec ρ M)
    IsConsistentMatrix C ∧
      ∀ C' : Matrix (Fin n) (Fin n) ℝ, IsConsistentMatrix C' →
        weightedFrobNorm ρ (matrixLog M - matrixLog C) ≤
          weightedFrobNorm ρ (matrixLog M - matrixLog C') ∧
        (weightedFrobNorm ρ (matrixLog M - matrixLog C') =
            weightedFrobNorm ρ (matrixLog M - matrixLog C) ↔ C' = C) := by
  intro C
  have hw_pos : IsPosVec (logPriorityVec ρ M) := isPosVec_logPriorityVec ρ hM.isPosMatrix
  have hC_cons : IsConsistentMatrix C := isConsistentMatrix_tensorQuot hw_pos
  have hlogC : matrixLog C = addConsistentProj ρ (matrixLog M) := by
    change matrixLog (tensorQuot (logPriorityVec ρ M)) = addConsistentProj ρ (matrixLog M)
    rw [matrixLog_tensorQuot hw_pos, addConsistentProj_def]
    exact congr_arg _ (funext fun i ↦ log_logPriorityVec_eq_weightedRowMean ρ hM.isPosMatrix i)
  have hS : IsSkewSymmMatrix (matrixLog M) :=
    (isSkewSymmMatrix_matrixLog_iff hM.isPosMatrix).mpr hM
  refine ⟨hC_cons, fun C' hC' ↦ ?_⟩
  have hmin := addConsistentProj_unique_minimizer hρ hS
    ((isAddConsistentMatrix_matrixLog_iff hC'.isPosMatrix).mpr hC')
  rw [hlogC]; refine ⟨hmin.1, ?_⟩
  rw [hmin.2, ← hlogC]
  refine ⟨fun hlog_eq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  rw [← matrixExp_matrixLog hC'.isPosMatrix, ← matrixExp_matrixLog hC_cons.isPosMatrix, hlog_eq]

/-- Counterexample showing that the reciprocity hypothesis $M \in \mathcal{M}_n$ cannot be weakened
to mere entrywise positivity $M > 0$ (even with unit diagonal $m_{ii} = 1$) in the logarithmic
consistent minimization theorem: for an explicit strictly positive unit-diagonal matrix
$M \in \mathbb{R}^{3 \times 3}$ and $\varrho = (1, 1, 1)$, the consistent matrix
$C' = e \oslash e \in \mathcal{C}_3$ achieves strictly smaller logarithmic Frobenius distance than
$C = w \oslash w$ with $w = \mathrm{logPriorityVec}\ \varrho\ M$. -/
theorem errata_thm_3_2_non_reciprocal_counterexample :
    ∃ (M C' : Matrix (Fin 3) (Fin 3) ℝ),
      IsPosMatrix M ∧ (∀ i : Fin 3, M i i = 1) ∧ IsConsistentMatrix C' ∧
      weightedFrobNorm (onesVec 3) (matrixLog M - matrixLog C') <
        weightedFrobNorm (onesVec 3)
          (matrixLog M - matrixLog (tensorQuot (logPriorityVec (onesVec 3) M))) := by
  let S₀ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 3, 3; 3, 0, 0; 3, 0, 0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := matrixExp S₀
  let C' : Matrix (Fin 3) (Fin 3) ℝ := tensorQuot (onesVec 3)
  have hM_pos : IsPosMatrix M := isPosMatrix_matrixExp S₀
  have hM_diag : ∀ i : Fin 3, M i i = 1 := fun i ↦ by fin_cases i <;> simp [M, S₀, matrixExp_apply]
  have hlogM : matrixLog M = S₀ := matrixLog_matrixExp S₀
  have hlogC' : matrixLog C' = 0 := by ext i j; simp [C']
  have hlogC : matrixLog (tensorQuot (logPriorityVec (onesVec 3) M)) =
      addConsistentProj (onesVec 3) S₀ := by
    rw [matrixLog_tensorQuot (isPosVec_logPriorityVec (onesVec 3) hM_pos), addConsistentProj_def]
    exact congr_arg _ (funext fun i ↦ by
      rw [log_logPriorityVec_eq_weightedRowMean (onesVec 3) hM_pos i, hlogM])
  refine ⟨M, C', hM_pos, hM_diag, isConsistentMatrix_tensorQuot_onesVec 3, ?_⟩
  rw [hlogM, hlogC', hlogC, weightedFrobNorm_onesVec, weightedFrobNorm_onesVec,
    frobNorm_def, frobNorm_def]
  refine Real.sqrt_lt_sqrt ?_ ?_
  · simp only [frobNormSq_def, frobInner_def, Matrix.sub_apply, Matrix.zero_apply,
      Fin.sum_univ_three]; norm_num [S₀]
  · simp only [frobNormSq_def, frobInner_def, Matrix.sub_apply, Matrix.zero_apply,
      addConsistentProj_apply, weightedRowMean_apply, weightSum_onesVec, onesVec_apply,
      Fin.sum_univ_three]; norm_num [S₀]

/-! ### Section 7: Multiplicative PC Projection $\mathcal{P}_{\mathcal{C}}$ -/

/-- The PC projection operator $\mathcal{P}_{\mathcal{C}} M = [r_{ij}]$ onto the consistent subgroup
$\mathcal{C}_n$, defined entrywise by
$r_{ij} = \left[\prod_{k=1}^n (m_{ik} / m_{jk})^{\varrho_k}\right]^{1/|\varrho|}$. -/
noncomputable def pcProj {n : ℕ} (ρ : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (∏ k, (M i k / M j k) ^ (ρ k)) ^ (weightSum ρ)⁻¹
/-- Unfolded definition of `pcProj`. -/
theorem pcProj_def {n : ℕ} (ρ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    pcProj ρ M = Matrix.of fun i j ↦ (∏ k, (M i k / M j k) ^ (ρ k)) ^ (weightSum ρ)⁻¹ := by rfl
/-- Entrywise evaluation of `pcProj`. -/
@[simp, grind =] theorem pcProj_apply {n : ℕ} (ρ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    pcProj ρ M i j = (∏ k, (M i k / M j k) ^ (ρ k)) ^ (weightSum ρ)⁻¹ := by rfl

/-- The unweighted PC projection operator $\mathcal{P}_{\mathcal{C}} M$ with unit weights
$\varrho = e$. -/
noncomputable def unweightedPcProj {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  pcProj (onesVec n) M
/-- Unfolded definition of `unweightedPcProj`. -/
theorem unweightedPcProj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    unweightedPcProj M = pcProj (onesVec n) M := by rfl
/-- Entrywise evaluation of `unweightedPcProj`. -/
@[simp, grind =] theorem unweightedPcProj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    unweightedPcProj M i j = (∏ k, (M i k / M j k) ^ (1 : ℝ)) ^ (n : ℝ)⁻¹ := by
  simp [unweightedPcProj_def]

/-- Every entry of the PC projection $\mathcal{P}_{\mathcal{C}} M$ of a strictly positive matrix $M$
is strictly positive. -/
theorem isPosMatrix_pcProj {n : ℕ} (ρ : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosMatrix M) : IsPosMatrix (pcProj ρ M) := by
  have hM' := isPosMatrix_iff.mp hM
  rw [isPosMatrix_iff]; intro i j; rw [pcProj_apply]
  exact Real.rpow_pos_of_pos
    (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos (hM' i k) (hM' j k)) (ρ k)) _

/-- The entrywise logarithm of $\mathcal{P}_{\mathcal{C}} M$ equals
$\mathcal{P}_{\mathcal{A}}(\ln M)$ for any strictly positive matrix $M$. -/
theorem matrixLog_pcProj_eq_addConsistentProj_matrixLog {n : ℕ} (ρ : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    matrixLog (pcProj ρ M) = addConsistentProj ρ (matrixLog M) := by
  have hM' := isPosMatrix_iff.mp hM
  ext i j
  have hprod_pos : 0 < ∏ k, (M i k / M j k) ^ (ρ k) :=
    Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos (hM' i k) (hM' j k)) (ρ k)
  rw [matrixLog_apply, pcProj_apply, Real.log_rpow hprod_pos,
    Real.log_prod (fun k _ ↦ (Real.rpow_pos_of_pos (div_pos (hM' i k) (hM' j k)) (ρ k)).ne'),
    addConsistentProj_apply, weightedRowMean_apply, weightedRowMean_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [Real.log_rpow (div_pos (hM' i k) (hM' j k)), Real.log_div (hM' i k).ne' (hM' j k).ne',
      matrixLog_apply, matrixLog_apply, mul_sub])

/-- Intertwining identity between the multiplicative PC projection $\mathcal{P}_{\mathcal{C}}$ and
the additive orthogonal projection $\mathcal{P}_{\mathcal{A}}$:
$\mathcal{P}_{\mathcal{C}} M = \exp(\mathcal{P}_{\mathcal{A}}(\ln M))$ for every strictly positive
matrix $M$ (and in particular every $M \in \mathcal{M}_n$). -/
theorem pcProj_eq_matrixExp_addConsistentProj_matrixLog {n : ℕ} (ρ : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    pcProj ρ M = matrixExp (addConsistentProj ρ (matrixLog M)) := by
  rw [← matrixLog_pcProj_eq_addConsistentProj_matrixLog ρ hM,
    matrixExp_matrixLog (isPosMatrix_pcProj ρ hM)]

/-- The PC projection $\mathcal{P}_{\mathcal{C}} M$ equals the tensor quotient $w \oslash w$ of the
logarithmic priority vector $w = \mathrm{logPriorityVec}\ \varrho\ M$. -/
theorem pcProj_eq_tensorQuot_logPriorityVec {n : ℕ} (ρ : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    pcProj ρ M = tensorQuot (logPriorityVec ρ M) := by
  rw [pcProj_eq_matrixExp_addConsistentProj_matrixLog ρ hM, addConsistentProj_def,
    matrixExp_tensorDiff]
  exact congr_arg _ (funext fun i ↦ by
    rw [← log_logPriorityVec_eq_weightedRowMean ρ hM i,
      Real.exp_log (isPosVec_iff.mp (isPosVec_logPriorityVec ρ hM) i)])

/-- For any strictly positive matrix $M$, its PC projection $\mathcal{P}_{\mathcal{C}} M$ is a
consistent matrix in $\mathcal{C}_n$. -/
theorem isConsistentMatrix_pcProj {n : ℕ} (ρ : Fin n → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M) :
    IsConsistentMatrix (pcProj ρ M) := by
  rw [pcProj_eq_tensorQuot_logPriorityVec ρ hM]
  exact isConsistentMatrix_tensorQuot (isPosVec_logPriorityVec ρ hM)

end Papers.arxiv_2608_25923
