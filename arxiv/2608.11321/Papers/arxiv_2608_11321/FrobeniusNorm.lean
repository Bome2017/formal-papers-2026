module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Frobenius Norm and Orthogonal Procrustes Alignment

Deterministic Frobenius-norm and orthogonal-group utilities for Avrachenkov, Sibemberg, and
Van Werde, *Spectral graph clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`),
Section 3 and Section 5:

* `frobeniusNormSq` and `frobeniusNorm`: entrywise Euclidean norm `‖A‖_F`, orthogonal invariance,
  submultiplicative bounds with the `ℓ²` operator norm `‖·‖`, and compactness of Procrustes
  minimization over `Matrix.orthogonalGroup`.
* `matOfCols` and `exists_orthogonal_mul_eq_of_span_eq`: column-matrix representation of
  orthonormal frames and exact orthogonal relation between same-span frames.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_11321

/-! ### 1. Frobenius Norm and `ℓ²` Operator Norm Bounds -/

section Frobenius

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Squared Frobenius norm `∑_{i, j} A_{ij}^2` of a real matrix. -/
def frobeniusNormSq (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, A i j ^ 2

lemma frobeniusNormSq_def (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by rfl

@[simp]
lemma frobeniusNormSq_apply (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by rfl

/-- Frobenius norm `‖A‖_F = √(∑_{i, j} A_{ij}^2)` of a real matrix. -/
noncomputable def frobeniusNorm (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

lemma frobeniusNorm_def (A : Matrix ι κ ℝ) :
    frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := by rfl

lemma frobeniusNormSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma frobeniusNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

lemma frobeniusNorm_sq (A : Matrix ι κ ℝ) :
    frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

@[simp]
lemma frobeniusNorm_zero : frobeniusNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobeniusNorm, frobeniusNormSq]

lemma frobeniusNormSq_transpose (A : Matrix ι κ ℝ) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  simp only [frobeniusNormSq_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

@[simp]
lemma frobeniusNorm_transpose (A : Matrix ι κ ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNormSq_transpose]

private lemma frobeniusNorm_eq_piLp_norm (A : Matrix ι κ ℝ) :
    frobeniusNorm A =
      ‖(WithLp.toLp 2 (fun p : ι × κ ↦ A p.1 p.2) : EuclideanSpace ℝ (ι × κ))‖ := by
  let v : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 (fun p : ι × κ ↦ A p.1 p.2)
  have hsq : ‖v‖ ^ 2 = frobeniusNormSq A := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, v, Fintype.sum_prod_type, frobeniusNormSq_apply]
  rw [frobeniusNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg v)]

lemma frobeniusNorm_neg (A : Matrix ι κ ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  simp [frobeniusNorm, frobeniusNormSq]

lemma frobeniusNorm_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  rw [frobeniusNorm_eq_piLp_norm, frobeniusNorm_eq_piLp_norm]
  have hvec : (WithLp.toLp 2 (fun p : ι × κ ↦ (c • A) p.1 p.2) : EuclideanSpace ℝ (ι × κ)) =
      c • WithLp.toLp 2 (fun p : ι × κ ↦ A p.1 p.2) := by
    ext p; simp
  rw [hvec, norm_smul, Real.norm_eq_abs]

lemma frobeniusNorm_add_le (A B : Matrix ι κ ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frobeniusNorm_eq_piLp_norm, frobeniusNorm_eq_piLp_norm, frobeniusNorm_eq_piLp_norm]
  have hvec : (WithLp.toLp 2 (fun p : ι × κ ↦ (A + B) p.1 p.2) : EuclideanSpace ℝ (ι × κ)) =
      WithLp.toLp 2 (fun p : ι × κ ↦ A p.1 p.2) +
        WithLp.toLp 2 (fun p : ι × κ ↦ B p.1 p.2) := by
    ext p; simp
  rw [hvec]
  exact norm_add_le _ _

lemma frobeniusNorm_sub_le (A B : Matrix ι κ ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [sub_eq_add_neg]
  exact (frobeniusNorm_add_le A (-B)).trans_eq (by rw [frobeniusNorm_neg])

lemma frobeniusNorm_sub_comm (A B : Matrix ι κ ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  rw [← frobeniusNorm_neg, neg_sub]

lemma frobeniusNormSq_eq_trace_mul_transpose (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = (A * Aᵀ).trace := by
  simp only [frobeniusNormSq_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sq]

lemma frobeniusNormSq_eq_trace_transpose_mul (A : Matrix ι κ ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [← frobeniusNormSq_transpose, frobeniusNormSq_eq_trace_mul_transpose,
    Matrix.transpose_transpose]

lemma frobeniusNormSq_mul_orthogonal_right [DecidableEq κ] (A : Matrix ι κ ℝ)
    {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    frobeniusNormSq (A * O) = frobeniusNormSq A := by
  have hOO : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff κ ℝ).mp hO
  rw [frobeniusNormSq_eq_trace_mul_transpose, frobeniusNormSq_eq_trace_mul_transpose,
    Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A O Oᵀ, hOO, Matrix.mul_one]

lemma frobeniusNorm_mul_orthogonal_right [DecidableEq κ] (A : Matrix ι κ ℝ)
    {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    frobeniusNorm (A * O) = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNormSq_mul_orthogonal_right A hO]

lemma frobeniusNormSq_mul_orthogonal_left [DecidableEq ι] (A : Matrix ι κ ℝ)
    {O : Matrix ι ι ℝ} (hO : O ∈ Matrix.orthogonalGroup ι ℝ) :
    frobeniusNormSq (O * A) = frobeniusNormSq A := by
  rw [← frobeniusNormSq_transpose, Matrix.transpose_mul, frobeniusNormSq_mul_orthogonal_right]
  · exact frobeniusNormSq_transpose A
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hO

lemma frobeniusNorm_mul_orthogonal_left [DecidableEq ι] (A : Matrix ι κ ℝ)
    {O : Matrix ι ι ℝ} (hO : O ∈ Matrix.orthogonalGroup ι ℝ) :
    frobeniusNorm (O * A) = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNormSq_mul_orthogonal_left A hO]

lemma frobeniusNorm_submatrix_col_le {κ' : Type*} [Fintype κ'] (A : Matrix ι κ ℝ)
    (f : κ' ↪ κ) :
    frobeniusNorm (A.submatrix id f) ≤ frobeniusNorm A := by
  refine Real.sqrt_le_sqrt ?_
  simp only [frobeniusNormSq_apply, Matrix.submatrix_apply, id_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ j : κ', A i (f j) ^ 2
      = ∑ k ∈ Finset.univ.map f, A i k ^ 2 := by rw [Finset.sum_map]
    _ ≤ ∑ k : κ, A i k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

lemma l2_opNorm_le_frobeniusNorm [DecidableEq κ] (A : Matrix ι κ ℝ) :
    ‖A‖ ≤ frobeniusNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (frobeniusNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq]
    change ‖A.toEuclideanLin x‖ ^ 2 ≤ frobeniusNormSq A * ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobeniusNormSq_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j ↦ x j)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))).mp hsq

private lemma l2_opNorm_transpose [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

lemma frobeniusNorm_le_sqrt_card_mul_l2_opNorm [DecidableEq κ] (A : Matrix ι κ ℝ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card κ) * ‖A‖ := by
  have hsq : frobeniusNormSq A ≤ (Fintype.card κ : ℝ) * ‖A‖ ^ 2 := by
    rw [frobeniusNormSq_apply, Finset.sum_comm]
    calc ∑ j : κ, ∑ i : ι, A i j ^ 2
        = ∑ j : κ, ‖A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hj : (A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i = A i j := by
            simp [Matrix.toLpLin_apply, EuclideanSpace.single]
          rw [hj, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : κ, ‖A‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
            have hsq1 : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [EuclideanSpace.single]
            nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]
          have hle : ‖A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖A‖ := by
            simpa [Matrix.toLpLin_apply, hnorm] using
              A.l2_opNorm_mulVec (EuclideanSpace.single j (1 : ℝ))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (Fintype.card κ : ℝ) * ‖A‖ ^ 2 := by simp
  rw [frobeniusNorm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg A)])

lemma frobeniusNorm_mul_le_l2_opNorm_mul_frobeniusNorm [DecidableEq κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobeniusNorm (A * B) ≤ ‖A‖ * frobeniusNorm B := by
  have hsq : frobeniusNormSq (A * B) ≤ (‖A‖ * frobeniusNorm B) ^ 2 := by
    rw [mul_pow, frobeniusNorm_sq, frobeniusNormSq_apply, frobeniusNormSq_apply,
      Finset.sum_comm]
    have hRHS : ‖A‖ ^ 2 * ∑ i : κ, ∑ j : μ, B i j ^ 2 =
        ∑ k : μ, ‖A‖ ^ 2 * ∑ j : κ, B j k ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hRHS]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let v : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j ↦ B j k)
    have hnorm_v : ‖v‖ ^ 2 = ∑ j : κ, B j k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v]
    have hcol : ∑ i : ι, (A * B) i k ^ 2 = ‖A.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (A.toEuclideanLin v) i = (A * B) i k := by
        simp [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hi, Real.norm_eq_abs, sq_abs]
    rw [hcol, ← hnorm_v, ← mul_pow]
    have hle : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
      simpa [Matrix.toLpLin_apply] using A.l2_opNorm_mulVec v
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [frobeniusNorm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (norm_nonneg A) (frobeniusNorm_nonneg B)))

lemma frobeniusNorm_mul_le_frobeniusNorm_mul_l2_opNorm [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * ‖B‖ := by
  classical
  calc frobeniusNorm (A * B)
      = frobeniusNorm (Bᵀ * Aᵀ) := by
        rw [← frobeniusNorm_transpose (A * B), Matrix.transpose_mul]
    _ ≤ ‖Bᵀ‖ * frobeniusNorm Aᵀ :=
        frobeniusNorm_mul_le_l2_opNorm_mul_frobeniusNorm Bᵀ Aᵀ
    _ = frobeniusNorm A * ‖B‖ := by
        rw [l2_opNorm_transpose, frobeniusNorm_transpose, mul_comm]

lemma continuous_frobeniusNorm :
    Continuous (frobeniusNorm : Matrix ι κ ℝ → ℝ) := by
  classical
  rw [Metric.continuous_iff]
  intro A ε hε
  let C : ℝ := Real.sqrt (Fintype.card κ) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun B hB ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hB
  have htri1 : frobeniusNorm B ≤ frobeniusNorm (B - A) + frobeniusNorm A := by
    simpa [sub_add_cancel] using frobeniusNorm_add_le (B - A) A
  have htri2 : frobeniusNorm A ≤ frobeniusNorm (B - A) + frobeniusNorm B := by
    calc frobeniusNorm A = frobeniusNorm ((A - B) + B) := by simp [sub_add_cancel]
      _ ≤ frobeniusNorm (A - B) + frobeniusNorm B := frobeniusNorm_add_le _ _
      _ = frobeniusNorm (B - A) + frobeniusNorm B := by rw [frobeniusNorm_sub_comm]
  have habs : |frobeniusNorm B - frobeniusNorm A| ≤ frobeniusNorm (B - A) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc |frobeniusNorm B - frobeniusNorm A|
      ≤ frobeniusNorm (B - A) := habs
    _ ≤ Real.sqrt (Fintype.card κ) * ‖B - A‖ := frobeniusNorm_le_sqrt_card_mul_l2_opNorm (B - A)
    _ ≤ C * ‖B - A‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hB hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma isCompact_orthogonalGroup (m : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) :=
  TauCeti.Matrix.isCompact_unitaryGroup

lemma exists_isMinOn_frobeniusNorm_orthogonalGroup (n m : ℕ)
    (A B : Matrix (Fin n) (Fin m) ℝ) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      ∀ O' ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        frobeniusNorm (A * O - B) ≤ frobeniusNorm (A * O' - B) := by
  have hmul : Continuous fun O : Matrix (Fin m) (Fin m) ℝ ↦ A * O :=
    Continuous.matrix_mul continuous_const continuous_id
  have hcont : Continuous fun O : Matrix (Fin m) (Fin m) ℝ ↦ frobeniusNorm (A * O - B) :=
    continuous_frobeniusNorm.comp (hmul.sub continuous_const)
  obtain ⟨O, hO_mem, hmin⟩ := (isCompact_orthogonalGroup m).exists_isMinOn
    ⟨1, (Matrix.orthogonalGroup (Fin m) ℝ).one_mem⟩ hcont.continuousOn
  exact ⟨O, hO_mem, fun O' hO' ↦ hmin hO'⟩

end Frobenius

/-! ### 2. Column Matrices and Subspace-to-Orthogonal Procrustes Bridge -/

section ColMat

/-- Matrix whose columns are `u i : EuclideanSpace ℝ (Fin n)`. -/
def matOfCols {n : ℕ} {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) ι ℝ :=
  Matrix.of fun x i ↦ u i x

lemma matOfCols_def {n : ℕ} {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin n)) :
    matOfCols u = Matrix.of fun x i ↦ u i x := by rfl

@[simp]
lemma matOfCols_apply {n : ℕ} {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin n))
    (x : Fin n) (i : ι) : matOfCols u x i = u i x := by rfl

lemma orthonormal_iff_transpose_matOfCols_mul_self {n : ℕ} {ι : Type*}
    [DecidableEq ι] (u : ι → EuclideanSpace ℝ (Fin n)) :
    Orthonormal ℝ u ↔ (matOfCols u)ᵀ * matOfCols u = 1 := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h i j, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  · intro h i j
    have hij := congrFun (congrFun h i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [PiLp.inner_apply, ← hij]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]

lemma frobeniusNormSq_matOfCols_sub {n : ℕ} {ι : Type*} [Fintype ι]
    (w u : ι → EuclideanSpace ℝ (Fin n)) :
    frobeniusNormSq (matOfCols w - matOfCols u) = ∑ i : ι, ‖w i - u i‖ ^ 2 := by
  rw [frobeniusNormSq_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma frobeniusNorm_matOfCols_sub {n : ℕ} {ι : Type*} [Fintype ι]
    (w u : ι → EuclideanSpace ℝ (Fin n)) :
    frobeniusNorm (matOfCols w - matOfCols u) = Real.sqrt (∑ i : ι, ‖w i - u i‖ ^ 2) := by
  rw [frobeniusNorm_def, frobeniusNormSq_matOfCols_sub]

/-- Any two orthonormal `m`-frames with the same span are related by right multiplication by an
`m × m` orthogonal matrix `O ∈ Matrix.orthogonalGroup (Fin m) ℝ`. -/
theorem exists_orthogonal_mul_eq_of_span_eq {n m : ℕ}
    {u w : Fin m → EuclideanSpace ℝ (Fin n)}
    (hu : Orthonormal ℝ u) (hw : Orthonormal ℝ w)
    (hspan : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range u)) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ, matOfCols u * O = matOfCols w := by
  have hexpand : ∀ {f : Fin m → EuclideanSpace ℝ (Fin n)}, Orthonormal ℝ f →
      ∀ y ∈ Submodule.span ℝ (Set.range f), y = ∑ j : Fin m, ⟪f j, y⟫_ℝ • f j := by
    intro f hf y hy
    let r : EuclideanSpace ℝ (Fin n) := y - ∑ j : Fin m, ⟪f j, y⟫_ℝ • f j
    have hr_mem : r ∈ Submodule.span ℝ (Set.range f) :=
      Submodule.sub_mem _ hy (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hr_orth : ∀ k : Fin m, ⟪f k, r⟫_ℝ = 0 := fun k ↦ by
      simp only [r, inner_sub_right, inner_sum, inner_smul_right,
        orthonormal_iff_ite.mp hf k]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hr_span_orth : ∀ z ∈ Submodule.span ℝ (Set.range f), ⟪z, r⟫_ℝ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h => rcases h with ⟨k, rfl⟩; exact hr_orth k
      | zero => simp
      | add _ _ _ _ ih1 ih2 => simp [inner_add_left, ih1, ih2]
      | smul a _ _ ih => simp [inner_smul_left, ih]
    have hrr : ⟪r, r⟫_ℝ = 0 := hr_span_orth r hr_mem
    have hr0 : r = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq, hrr]))
    exact sub_eq_zero.mp hr0
  let O : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ ⟪u j, w i⟫_ℝ
  have hmul : matOfCols u * O = matOfCols w := by
    ext x i
    rw [Matrix.mul_apply, matOfCols_apply]
    have hw_exp : w i = ∑ j : Fin m, ⟪u j, w i⟫_ℝ • u j :=
      hexpand hu (w i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
    have hx := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z x) hw_exp
    change w i x = (∑ j : Fin m, ⟪u j, w i⟫_ℝ • u j).ofLp x at hx
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hx
    rw [hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, matOfCols_apply, O, Matrix.of_apply,
      mul_comm]
  have hOOT : O * Oᵀ = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hu1 : u j₁ = ∑ i : Fin m, ⟪w i, u j₁⟫_ℝ • w i :=
      hexpand hw (u j₁) (hspan.symm ▸ Submodule.subset_span ⟨j₁, rfl⟩)
    have hinner : ⟪u j₁, u j₂⟫_ℝ = ∑ i : Fin m, O j₁ i * Oᵀ i j₂ := by
      conv_lhs => rw [hu1]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      simp only [O, Matrix.transpose_apply, Matrix.of_apply]
      congr 1 <;> exact real_inner_comm _ _
    rw [← hinner]
    exact orthonormal_iff_ite.mp hu j₁ j₂
  exact ⟨O, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mpr hOOT, hmul⟩

end ColMat

end Papers.arxiv_2608_11321
