module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dereziński, Xiaoyu Dong, "How AI
   settled the complexity of the oldest SGD algorithm", arXiv:2606.29593 (v1),
   https://arxiv.org/abs/2606.29593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29593.MainResult
public import Papers.arxiv_2606_29593.SummationBound

/-!
# Last-Iterate Convergence of Randomized Kaczmarz for Rectangular and Square Systems

This module formalizes the randomized Kaczmarz algorithm (with both importance sampling and
uniform row sampling) for general rectangular `m × n` and square invertible `n × n` linear systems
from `arXiv:2606.29593v1`, together with its optimal `O(1 / T)` (`O(1 / ε)`) last-iterate
expected error bounds deduced from the symmetric Markov operator bound
`‖Φ^T - Φ^{T+1}‖_{op → op} ≤ 3 / (T + 1)`. (Noiseless least squares regression SGD is formalized
in `Papers.arxiv_2606_29593.NoiselessSgd`.)

## Main declarations

* `Papers.arxiv_2606_29593.vecOuter`, `Papers.arxiv_2606_29593.norm_vecOuter_eq_norm_sq`,
  `Papers.arxiv_2606_29593.rowNormSq`, `Papers.arxiv_2606_29593.frobNormSq`,
  `Papers.arxiv_2606_29593.rowProjMatrix`, and
  `Papers.arxiv_2606_29593.dotProduct_transpose_mul_self_mulVec`:
  Rank-1 outer product matrix `v vᵀ`, its spectral norm `‖v vᵀ‖ = ‖v‖^2`, squared Euclidean row
  norm `‖a_i‖^2`, squared Frobenius norm `‖A‖_F^2`, Kaczmarz orthogonal row projection matrix
  `B_i = I_n - a_i a_iᵀ / ‖a_i‖^2`, and the quadratic-form identity
  `v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ‖A v‖^2` for `A : Matrix m n ℝ`.
* `Papers.arxiv_2606_29593.kaczmarzStep`, `Papers.arxiv_2606_29593.kaczmarzIterateFrom`, and
  `Papers.arxiv_2606_29593.kaczmarzLastIterate`: Single-step Kaczmarz update and `T`-step
  iterates starting from `x₀` or `0` for `m × n` linear systems `A x = b`.
* `Papers.arxiv_2606_29593.kaczmarzRowMeasure` and
  `Papers.arxiv_2606_29593.kaczmarzMarkovOp`: Strohmer–Vershynin importance-sampling row
  distribution `Pr[i] = ‖a_i‖^2 / ‖A‖_F^2` and associated symmetric Markov operator `Φ`.
* `Papers.arxiv_2606_29593.kaczmarz_expected_sq_error_eq` and
  `Papers.arxiv_2606_29593.kaczmarzLastIterate_expected_sq_error_eq`: Exact representation of
  the expected squared error `𝔼 ‖A(x^{(T)} - x^*)‖^2 = (x₀ - x^*)ᵀ Φ^T(Aᵀ A) (x₀ - x^*)`.
* `Papers.arxiv_2606_29593.kaczmarz_expected_error_le`,
  `Papers.arxiv_2606_29593.kaczmarz_expected_error_le_eps`,
  `Papers.arxiv_2606_29593.kaczmarz_expected_error_le_of_isUnit`, and
  `Papers.arxiv_2606_29593.exists_universal_kaczmarz_constant`: Optimal `3 / (T + 1)` and `ε`
  last-iterate convergence bounds for rectangular and invertible randomized Kaczmarz and
  affirmative resolution of the universal-constant question.
* `Papers.arxiv_2606_29593.initial_human_reduction_kaczmarz_bound`,
  `Papers.arxiv_2606_29593.exists_kaczmarz_rate_of_satisfiesSummationBound`, and
  `Papers.arxiv_2606_29593.initial_ai_three_quarters_kaczmarz_bound`: Kaczmarz `O(1 / T^α)`
  and `O(1 / T^{3/4})` rate bounds under `SatisfiesSummationBound α K`.
* `Papers.arxiv_2606_29593.uniformRowMeasure`,
  `Papers.arxiv_2606_29593.uniform_kaczmarz_expected_error_le`, and
  `Papers.arxiv_2606_29593.uniform_kaczmarz_expected_error_le_div_T`: Last-iterate convergence
  bounds `𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ (3 m / (T + 1)) ‖A‖_{op}^2 ‖x^*‖^2` for uniform-sampling
  Kaczmarz on `m × n` matrices.
* `Papers.arxiv_2606_29593.exampleMatrix2x2`,
  `Papers.arxiv_2606_29593.exampleMatrix2x2_opToOpNorm_le`,
  `Papers.arxiv_2606_29593.exampleMatrix2x2_kaczmarz_error_le`, and
  `Papers.arxiv_2606_29593.exampleMatrix3x2_kaczmarz_error_le`: Concrete non-degenerate `2 × 2`
  invertible and `3 × 2` overdetermined consistent systems instantiating the operator-norm and
  Kaczmarz convergence theorems.

## Source correspondence

* Section 1 (`ai-intro.tex`, lines 7–29): Theorem 1.1 (optimal `O(1 / ε)` last-iterate
  complexity of randomized Kaczmarz for `m × n` linear systems).
* Section 2 (`ai-case-study.tex`, lines 20–62, 68–119): Definition 2.1,
  stochastic gradient calculation, Question 2.2, Proposition 2.3, Proposition 2.4, Prompt 2.5,
  and Equations (2)–(3).
* Section 3.1 (`ai-result.tex`, lines 19–36): Equation (4) and Corollary 3.2
  (importance-sampling and uniform-sampling Kaczmarz bounds).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Matrix ProbabilityTheory Set Topology WithLp
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace ENNReal

namespace Papers.arxiv_2606_29593

variable {m n Ω : Type*}

/-! ### 1. Rank-1 Outer Product Matrix, Row Norms, and Row Orthogonal Projections -/

/-- The rank-1 outer product matrix `v vᵀ` of a vector `v : n → ℝ`, with `(i, j)`-entry
`v i * v j`. -/
def vecOuter (v : n → ℝ) : Matrix n n ℝ := Matrix.of fun i j ↦ v i * v j

theorem vecOuter_def (v : n → ℝ) : vecOuter v = Matrix.of fun i j ↦ v i * v j := rfl

@[simp, grind =]
theorem vecOuter_apply (v : n → ℝ) (i j : n) : vecOuter v i j = v i * v j := rfl

/-- Every rank-1 outer product matrix `vecOuter v` is symmetric. -/
theorem vecOuter_isSymm (v : n → ℝ) : (vecOuter v).IsSymm := by
  ext i j; simp [vecOuter, mul_comm]

/-- Action of `vecOuter v` on a vector `x`: `(v vᵀ) x = (v ⬝ᵥ x) • v`. -/
theorem vecOuter_mulVec [Fintype n] (v x : n → ℝ) : vecOuter v *ᵥ x = (v ⬝ᵥ x) • v := by
  ext i
  simp only [mulVec, dotProduct, vecOuter_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of `vecOuter v`: `x ⬝ᵥ ((v vᵀ) *ᵥ x) = (v ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_vecOuter_mulVec [Fintype n] (v x : n → ℝ) :
    x ⬝ᵥ (vecOuter v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
  rw [vecOuter_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x v, sq]

/-- Every rank-1 outer product matrix `vecOuter v` is positive semidefinite (`0 ≤ vecOuter v`). -/
theorem vecOuter_posSemidef [Finite n] (v : n → ℝ) : 0 ≤ vecOuter v := by
  have := Fintype.ofFinite n
  rw [nonneg_iff_posSemidef]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (vecOuter_isSymm v)) fun x ↦ ?_
  simpa [dotProduct_vecOuter_mulVec] using sq_nonneg (v ⬝ᵥ x)

/-- Square of a rank-1 outer product matrix: `(v vᵀ) (v vᵀ) = (v ⬝ᵥ v) • (v vᵀ)`. -/
theorem vecOuter_mul_self [Fintype n] (v : n → ℝ) :
    vecOuter v * vecOuter v = (v ⬝ᵥ v) • vecOuter v := by
  ext i j
  simp only [Matrix.mul_apply, vecOuter_apply, Matrix.smul_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem one_sub_smul_sq [Fintype n] [DecidableEq n] (c d : ℝ) (M : Matrix n n ℝ)
    (hM : M * M = d • M) :
    (1 - c • M) * (1 - c • M) = 1 - (2 * c - c ^ 2 * d) • M := by
  have h1 : (c • M) * (c • M) = (c ^ 2 * d) • M := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hM, smul_smul, sq]
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, h1]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Loewner upper bound for a rank-1 outer product: `vecOuter v ≤ (v ⬝ᵥ v) • 1`. -/
theorem vecOuter_le_dotProduct_smul_one [Fintype n] [DecidableEq n] (v : n → ℝ) :
    vecOuter v ≤ (v ⬝ᵥ v) • (1 : Matrix n n ℝ) := by
  rw [← sub_nonneg, nonneg_iff_posSemidef]
  have hsymm : ((v ⬝ᵥ v) • (1 : Matrix n n ℝ) - vecOuter v).IsSymm :=
    (isSymm_one.smul (v ⬝ᵥ v)).sub (vecOuter_isSymm v)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_vecOuter_mulVec, sub_nonneg]
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) v x

/-- The dot product of a vector `v : n → ℝ` with itself equals its squared Euclidean (`L²`) norm
`‖toLp 2 v‖ ^ 2`. -/
theorem dotProduct_self_eq_norm_toLp_sq [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = ‖toLp 2 v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (toLp 2 v), EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- For any real matrix `M` and vector `v : n → ℝ`,
`v ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ * ‖toLp 2 v‖ ^ 2`. -/
theorem dotProduct_mulVec_le_norm_mul_norm_sq [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) : v ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ * ‖toLp 2 v‖ ^ 2 := by
  have hinner : v ⬝ᵥ (M *ᵥ v) = ⟪toLp 2 v, toEuclideanCLM (𝕜 := ℝ) M (toLp 2 v)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hinner]; exact (le_abs_self _).trans (abs_inner_toEuclideanCLM_le M (toLp 2 v))

/-- Spectral operator norm of a rank-1 outer product matrix: `‖vecOuter v‖ = ‖toLp 2 v‖ ^ 2`. -/
theorem norm_vecOuter_eq_norm_sq [Fintype n] [DecidableEq n] (v : n → ℝ) :
    ‖vecOuter v‖ = ‖toLp 2 v‖ ^ 2 := by
  have hle : ‖vecOuter v‖ ≤ ‖toLp 2 v‖ ^ 2 := by
    rw [norm_le_iff_le_smul_one_of_nonneg (vecOuter_posSemidef v) (sq_nonneg _),
      ← dotProduct_self_eq_norm_toLp_sq]
    exact vecOuter_le_dotProduct_smul_one v
  have hge : ‖toLp 2 v‖ ^ 2 ≤ ‖vecOuter v‖ := by
    have hquad : (‖toLp 2 v‖ ^ 2) ^ 2 ≤ ‖vecOuter v‖ * ‖toLp 2 v‖ ^ 2 := by
      calc
        (‖toLp 2 v‖ ^ 2) ^ 2 = (v ⬝ᵥ v) ^ 2 := by rw [dotProduct_self_eq_norm_toLp_sq]
        _ = v ⬝ᵥ (vecOuter v *ᵥ v) := (dotProduct_vecOuter_mulVec v v).symm
        _ ≤ ‖vecOuter v‖ * ‖toLp 2 v‖ ^ 2 := dotProduct_mulVec_le_norm_mul_norm_sq _ v
    by_cases hv : ‖toLp 2 v‖ ^ 2 = 0
    · rw [hv]; exact norm_nonneg _
    · have hv_pos : 0 < ‖toLp 2 v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hv)
      rw [sq] at hquad
      exact le_of_mul_le_mul_right hquad hv_pos
  exact le_antisymm hle hge

/-- Squared Euclidean norm `‖a_i‖^2 = A i ⬝ᵥ A i` of the `i`-th row of `A : Matrix m n ℝ`. -/
def rowNormSq [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ := A i ⬝ᵥ A i

theorem rowNormSq_def [Fintype n] (A : Matrix m n ℝ) (i : m) : rowNormSq A i = A i ⬝ᵥ A i := rfl

/-- The squared row norm `rowNormSq A i` equals `‖toLp 2 (A i)‖ ^ 2`. -/
theorem rowNormSq_eq_norm_sq [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowNormSq A i = ‖toLp 2 (A i)‖ ^ 2 :=
  dotProduct_self_eq_norm_toLp_sq (A i)

/-- Every squared row norm `rowNormSq A i` is nonnegative. -/
theorem rowNormSq_nonneg [Fintype n] (A : Matrix m n ℝ) (i : m) : 0 ≤ rowNormSq A i := by
  rw [rowNormSq_eq_norm_sq]; positivity

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i, ‖a_i‖^2` of a matrix `A : Matrix m n ℝ`. -/
def frobNormSq [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ∑ i : m, rowNormSq A i

theorem frobNormSq_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i : m, rowNormSq A i := rfl

/-- The squared Frobenius norm `frobNormSq A` is nonnegative. -/
theorem frobNormSq_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun i _ ↦ rowNormSq_nonneg A i

/-- If every row of `A : Matrix m n ℝ` has nonzero norm and `m` is nonempty, then
`0 < frobNormSq A`. -/
theorem frobNormSq_pos_of_forall_rowNormSq_ne_zero [Fintype m] [Fintype n] [Nonempty m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0) : 0 < frobNormSq A :=
  Finset.sum_pos (fun i _ ↦ lt_of_le_of_ne (rowNormSq_nonneg A i) (hA i).symm)
    Finset.univ_nonempty

/-- Every row of an invertible square matrix `A` has nonzero squared Euclidean norm. -/
theorem rowNormSq_ne_zero_of_isUnit [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) (i : n) : rowNormSq A i ≠ 0 := by
  intro h0
  rw [rowNormSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  have hrow : A i = 0 := congr_arg ofLp h0
  obtain ⟨u, rfl⟩ := hA
  have hmul : (u : Matrix n n ℝ) * (↑u⁻¹ : Matrix n n ℝ) = 1 := Units.mul_inv u
  have hii : ((u : Matrix n n ℝ) * (↑u⁻¹ : Matrix n n ℝ)) i i = 1 := by
    rw [hmul, Matrix.one_apply_eq]
  have hzero : ((u : Matrix n n ℝ) * (↑u⁻¹ : Matrix n n ℝ)) i i = 0 := by
    simp [Matrix.mul_apply, hrow]
  linarith

/-- Any invertible square matrix `A` on a nonempty index type `n` has strictly positive squared
Frobenius norm `0 < frobNormSq A`. -/
theorem frobNormSq_pos_of_isUnit [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : IsUnit A) : 0 < frobNormSq A :=
  frobNormSq_pos_of_forall_rowNormSq_ne_zero (rowNormSq_ne_zero_of_isUnit hA)

/-- Decomposition of `Aᵀ * A` as the sum of rank-1 row outer products:
`Aᵀ * A = ∑ i : m, vecOuter (A i)`. -/
theorem transpose_mul_self_eq_sum_vecOuter [Fintype m] (A : Matrix m n ℝ) :
    Aᵀ * A = ∑ i : m, vecOuter (A i) := by
  ext j k; simp [Matrix.mul_apply, Matrix.sum_apply, vecOuter_apply]

/-- For any matrix `A : Matrix m n ℝ` and vector `v : n → ℝ`,
`v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ‖toLp 2 (A *ᵥ v)‖ ^ 2`. -/
theorem dotProduct_transpose_mul_self_mulVec [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ‖toLp 2 (A *ᵥ v)‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_self_eq_norm_toLp_sq]

/-- The Kaczmarz row orthogonal projection matrix
`B_i = I_n - (1 / ‖a_i‖^2) • (a_i a_iᵀ)` for the `i`-th row of `A : Matrix m n ℝ`. -/
noncomputable def rowProjMatrix [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) : Matrix n n ℝ :=
  1 - (1 / rowNormSq A i) • vecOuter (A i)

theorem rowProjMatrix_def [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (i : m) :
    rowProjMatrix A i = 1 - (1 / rowNormSq A i) • vecOuter (A i) := rfl

/-- Every Kaczmarz row projection matrix `rowProjMatrix A i` is symmetric. -/
theorem rowProjMatrix_isSymm [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (i : m) :
    (rowProjMatrix A i).IsSymm :=
  isSymm_one.sub ((vecOuter_isSymm (A i)).smul (1 / rowNormSq A i))

/-- Every Kaczmarz row projection matrix `rowProjMatrix A i` is idempotent (`B_i * B_i = B_i`). -/
theorem rowProjMatrix_mul_self [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (i : m) :
    rowProjMatrix A i * rowProjMatrix A i = rowProjMatrix A i := by
  rw [rowProjMatrix_def,
    one_sub_smul_sq (1 / rowNormSq A i) (rowNormSq A i) (vecOuter (A i))
      (vecOuter_mul_self (A i))]
  congr 2
  by_cases h0 : rowNormSq A i = 0
  · simp [h0]
  · field_simp [h0]; ring

/-- Every Kaczmarz row projection matrix `rowProjMatrix A i` is a positive contraction
(`0 ≤ rowProjMatrix A i ≤ 1`). -/
theorem isPositiveContraction_rowProjMatrix [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) : IsPositiveContraction (rowProjMatrix A i) := by
  refine ⟨rowProjMatrix_isSymm A i, ?_, ?_⟩
  · have hpos : 0 ≤ rowProjMatrix A i * (rowProjMatrix A i)ᵀ :=
      (posSemidef_self_mul_conjTranspose (rowProjMatrix A i)).nonneg
    simpa [(rowProjMatrix_isSymm A i).eq, rowProjMatrix_mul_self] using hpos
  · rw [rowProjMatrix_def, sub_le_self_iff]
    exact smul_nonneg (div_nonneg zero_le_one (rowNormSq_nonneg A i)) (vecOuter_posSemidef (A i))

/-! ### 2. General Quadratic-Form Expectation and Markov Operator Norm Decay Lemmas -/

private noncomputable def vecQuadFormCLM [Fintype n] (v : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ v ⬝ᵥ (X *ᵥ v)
      map_add' := fun X Y ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by simp [smul_mulVec, dotProduct_smul] }

@[simp]
private theorem vecQuadFormCLM_apply [Fintype n] (v : n → ℝ) (X : Matrix n n ℝ) :
    vecQuadFormCLM v X = v ⬝ᵥ (X *ᵥ v) := rfl

private noncomputable def sandwichCLM [Fintype n] (A B : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ A * Y * B
      map_add' := fun Y Z ↦ by noncomm_ring
      map_smul' := fun c Y ↦ by simp }

@[simp]
private theorem sandwichCLM_apply [Fintype n] (A B Y : Matrix n n ℝ) :
    sandwichCLM A B Y = A * Y * B := rfl

private theorem removeNth_last {α : Type*} (T : ℕ) (ω : Fin (T + 1) → α) :
    (Fin.last T).removeNth ω = Fin.init ω := by
  ext j; simp [Fin.removeNth, Fin.init]

private theorem norm_transpose_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose A

private theorem dotProduct_mulVec_conj [Fintype n] (W X : Matrix n n ℝ) (v : n → ℝ) :
    (W *ᵥ v) ⬝ᵥ (X *ᵥ (W *ᵥ v)) = v ⬝ᵥ ((Wᵀ * X * W) *ᵥ v) := by
  calc
    (W *ᵥ v) ⬝ᵥ (X *ᵥ (W *ᵥ v))
      = (v ᵥ* Wᵀ) ⬝ᵥ (X *ᵥ (W *ᵥ v)) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ (Wᵀ *ᵥ (X *ᵥ (W *ᵥ v))) := (dotProduct_mulVec v Wᵀ _).symm
    _ = v ⬝ᵥ ((Wᵀ * X * W) *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec]

private theorem integrable_transpose_mul_conj [Fintype n] [DecidableEq n]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → Matrix n n ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (X : Matrix n n ℝ) : Integrable (fun x ↦ (f x)ᵀ * X * f x) ν := by
  have hmeas : Measurable (fun x ↦ (f x)ᵀ * X * f x) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact (Finset.measurable_sum Finset.univ fun l _ ↦ hf.eval_matrix.mul measurable_const).mul
      hf.eval_matrix
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖X‖ (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx : ‖f x‖ ≤ 1 := hb x
  calc
    ‖(f x)ᵀ * X * f x‖ ≤ ‖(f x)ᵀ * X‖ * ‖f x‖ := norm_mul_le _ _
    _ ≤ ‖(f x)ᵀ‖ * ‖X‖ * ‖f x‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖f x‖ * ‖X‖ * ‖f x‖ := by rw [norm_transpose_eq]
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

private theorem le_smul_one_sub_of_le_one_sub_inv_smul [Finite n] [DecidableEq n]
    {Φ1 M : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (h : Φ1 ≤ 1 - (1 / c) • M) :
    M ≤ c • (1 - Φ1) := by
  have := Fintype.ofFinite n
  have h2 : (1 / c) • M ≤ 1 - Φ1 := by rw [← sub_nonneg] at h ⊢; convert h using 1; abel
  rw [← sub_nonneg]
  have h3 := smul_nonneg hc.le (sub_nonneg.mpr h2)
  rw [smul_sub, smul_smul, mul_one_div_cancel hc.ne', one_smul] at h3; exact h3

/-- Dual transpose product representation of `Φ^T`:
`(markovOp μ B)^[T] X = ∫ ω, (iidProdMatrix B T ω)ᵀ * X * iidProdMatrix B T ω ∂(iidMeasure μ T)`. -/
theorem iterate_markovOp_eq_integral_transpose_iidProdMatrix
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X : Matrix n n ℝ) :
    (markovOp μ B)^[T] X =
      ∫ ω, (iidProdMatrix B T ω)ᵀ * X * iidProdMatrix B T ω ∂(iidMeasure μ T) := by
  induction T generalizing X with
  | zero => simp
  | succ T ih =>
    rw [iterate_markovOp_succ', ih (markovOp μ B X)]
    have hint1 : Integrable (fun a ↦ B a * X * B a) μ :=
      integrable_markovOp_integrand hB_meas hB X
    have hstep1 :
        (∫ ω', (iidProdMatrix B T ω')ᵀ * (markovOp μ B X) * iidProdMatrix B T ω'
          ∂(iidMeasure μ T)) =
        ∫ ω', (∫ a, (B a * iidProdMatrix B T ω')ᵀ * X * (B a * iidProdMatrix B T ω') ∂μ)
          ∂(iidMeasure μ T) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
      dsimp; rw [markovOp_def]
      have hcomm :=
        (sandwichCLM (iidProdMatrix B T ω')ᵀ (iidProdMatrix B T ω')).integral_comp_comm hint1
      rw [sandwichCLM_apply] at hcomm; rw [← hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      simp [sandwichCLM_apply, Matrix.transpose_mul, (hB a).isSymm.eq, Matrix.mul_assoc]
    rw [hstep1]
    have hm1 : Measurable (fun p : Ω × (Fin T → Ω) ↦ B p.1 * iidProdMatrix B T p.2) := by
      rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact ((hB_meas.comp measurable_fst).eval_matrix).mul
        (((measurable_iidProdMatrix hB_meas T).comp measurable_snd).eval_matrix)
    have hg_int : Integrable
        (fun p : Ω × (Fin T → Ω) ↦
          (B p.1 * iidProdMatrix B T p.2)ᵀ * X * (B p.1 * iidProdMatrix B T p.2))
        (μ.prod (iidMeasure μ T)) := by
      refine integrable_transpose_mul_conj hm1 (fun p ↦ ?_) X
      calc
        ‖B p.1 * iidProdMatrix B T p.2‖ ≤ ‖B p.1‖ * ‖iidProdMatrix B T p.2‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hB p.1).norm_le_one (norm_iidProdMatrix_le_one hB T p.2)
          (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    rw [← MeasureTheory.integral_prod_symm _ hg_int]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Ω) (Fin.last T)
    have hmp : MeasurePreserving e (iidMeasure μ (T + 1)) (μ.prod (iidMeasure μ T)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ μ) (Fin.last T)
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω))ᵀ * X *
        (B (ω (Fin.last T)) * iidProdMatrix B T ((Fin.last T).removeNth ω)) =
      (iidProdMatrix B (T + 1) ω)ᵀ * X * iidProdMatrix B (T + 1) ω
    rw [← iidProdMatrix_succ]

/-- Expectation of a quadratic form along an i.i.d. product of positive contractions:
`∫ ω, (W_T(ω) *ᵥ v) ⬝ᵥ (X *ᵥ (W_T(ω) *ᵥ v)) ∂(iidMeasure μ T) = v ⬝ᵥ ((Φ^T X) *ᵥ v)`. -/
theorem integral_dotProduct_iidProdMatrix_mulVec
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω)) (T : ℕ) (X : Matrix n n ℝ) (v : n → ℝ) :
    ∫ ω, (iidProdMatrix B T ω *ᵥ v) ⬝ᵥ (X *ᵥ (iidProdMatrix B T ω *ᵥ v))
      ∂(iidMeasure μ T) =
      v ⬝ᵥ (((markovOp μ B)^[T] X) *ᵥ v) := by
  have hint := integrable_transpose_mul_conj (ν := iidMeasure μ T)
    (measurable_iidProdMatrix hB_meas T) (norm_iidProdMatrix_le_one hB T) X
  rw [iterate_markovOp_eq_integral_transpose_iidProdMatrix hB_meas hB T X]
  change (∫ ω, (iidProdMatrix B T ω *ᵥ v) ⬝ᵥ (X *ᵥ (iidProdMatrix B T ω *ᵥ v))
      ∂(iidMeasure μ T)) =
    vecQuadFormCLM v (∫ ω, (iidProdMatrix B T ω)ᵀ * X * iidProdMatrix B T ω ∂(iidMeasure μ T))
  rw [← (vecQuadFormCLM v).integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact dotProduct_mulVec_conj (iidProdMatrix B T ω) X v

/-- If `0 ≤ M` and `M ≤ c • (1 - markovOp μ B 1)` with `0 ≤ c`, then
`‖(markovOp μ B)^[T] M‖ ≤ (3 / (T + 1)) * c`. -/
theorem norm_iterate_markovOp_le_of_le_smul_one_sub
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix n n ℝ} (hB_meas : Measurable B)
    (hB : ∀ ω, IsPositiveContraction (B ω))
    {M : Matrix n n ℝ} (hM_pos : 0 ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hM_le : M ≤ c • (1 - markovOp μ B 1)) (T : ℕ) :
    ‖(markovOp μ B)^[T] M‖ ≤ (3 / (T + 1 : ℝ)) * c := by
  have hB_symm : ∀ ω, (B ω).IsSymm := fun ω ↦ (hB ω).isSymm
  have hMT_pos : 0 ≤ (markovOp μ B)^[T] M := iterate_markovOp_nonneg μ hB_symm T hM_pos
  have hMT_symm : ((markovOp μ B)^[T] M).IsSymm := hMT_pos.posSemidef.isHermitian.isSymm
  have hMT_le : (markovOp μ B)^[T] M ≤
      c • ((markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1) := by
    have hdiff_eq : (markovOp μ B)^[T] (c • (1 - markovOp μ B 1)) =
        c • ((markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1) := by
      rw [iterate_markovOp_smul, iterate_markovOp_sub hB_meas hB, ← iterate_markovOp_succ']
    rw [← hdiff_eq]
    exact iterate_markovOp_mono hB_meas hB T hM_le
  have hdiff_symm : (c • ((markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1)).IsSymm :=
    ((iterate_markovOp_isSymm μ hB_symm T isSymm_one).sub
      (iterate_markovOp_isSymm μ hB_symm (T + 1) isSymm_one)).smul c
  have hneg_le : -(c • ((markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1)) ≤
      (markovOp μ B)^[T] M :=
    (neg_nonpos.mpr (hMT_pos.trans hMT_le)).trans hMT_pos
  calc
    ‖(markovOp μ B)^[T] M‖
      ≤ ‖c • ((markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1)‖ :=
        norm_le_of_neg_le_of_le hMT_symm hdiff_symm hneg_le hMT_le
    _ = c * ‖(markovOp μ B)^[T] 1 - (markovOp μ B)^[T + 1] 1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ c * ((3 / (T + 1 : ℝ)) * ‖(1 : Matrix n n ℝ)‖) := by
      gcongr; exact norm_iterate_markovOp_sub_succ_le hB_meas hB T isSymm_one
    _ ≤ c * ((3 / (T + 1 : ℝ)) * 1) := by
      gcongr; exact (isPositiveContraction_one (n := n)).norm_le_one
    _ = (3 / (T + 1 : ℝ)) * c := by ring

/-! ### 3. Finite Discrete Weighted Dirac Probability Measures -/

private theorem sum_smul_dirac_apply_univ [MeasurableSpace n] (s : Finset n) (w : n → ℝ) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) Set.univ =
      ∑ i ∈ s, ENNReal.ofReal (w i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ih]

/-- If `w : n → ℝ` consists of nonnegative weights summing to `1`, then
`∑ i : n, ENNReal.ofReal (w i) • Measure.dirac i` is a probability measure on `n`. -/
theorem isProbabilityMeasure_sum_smul_dirac [Fintype n] [MeasurableSpace n]
    {w : n → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : n, w i = 1) :
    IsProbabilityMeasure (∑ i : n, ENNReal.ofReal (w i) • Measure.dirac i) := by
  refine ⟨?_⟩
  rw [sum_smul_dirac_apply_univ, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nonneg i),
    hw_sum, ENNReal.ofReal_one]

private theorem integrable_and_integral_finset_sum_smul_dirac
    [MeasurableSpace n] [MeasurableSingletonClass n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset n) {w : n → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (f : n → E) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) ∧
      ∫ i, f i ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) =
        ∑ i ∈ s, w i • f i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [integrable_zero_measure]
  | cons a s ha ih =>
    obtain ⟨h_int_s, h_eq_s⟩ := ih (fun i hi ↦ hw i (Finset.mem_cons_of_mem hi))
    have h_int_a : Integrable f (ENNReal.ofReal (w a) • Measure.dirac a) :=
      (integrable_dirac (a := a) (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_cons, Finset.sum_cons]
    refine ⟨h_int_a.add_measure h_int_s, ?_⟩
    rw [integral_add_measure h_int_a h_int_s, integral_smul_measure,
      integral_dirac f a, ENNReal.toReal_ofReal (hw a (Finset.mem_cons_self a s)), h_eq_s]

/-- Bochner integration against a finite weighted sum of Dirac measures on a discrete measurable
space:
`∫ i, f i ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) = ∑ i ∈ s, w i • f i`. -/
theorem integral_finset_sum_smul_dirac [MeasurableSpace n] [MeasurableSingletonClass n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset n) {w : n → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (f : n → E) :
    ∫ i, f i ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) =
      ∑ i ∈ s, w i • f i :=
  (integrable_and_integral_finset_sum_smul_dirac s hw f).2

/-- Bochner integration against `∑ i : n, ENNReal.ofReal (w i) • Measure.dirac i` on a finite
discrete measurable space. -/
theorem integral_sum_smul_dirac [Fintype n] [MeasurableSpace n] [MeasurableSingletonClass n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (f : n → E) :
    ∫ i, f i ∂(∑ i : n, ENNReal.ofReal (w i) • Measure.dirac i) =
      ∑ i : n, w i • f i :=
  integral_finset_sum_smul_dirac Finset.univ (fun i _ ↦ hw i) f

/-! ### 4. Randomized Kaczmarz Algorithm and Error Recursion -/

/-- Single-step Kaczmarz update along row `i : m` for a matrix `A : Matrix m n ℝ` and
right-hand side `b : m → ℝ`:
`x ↦ x - ((a_iᵀ x - b_i) / ‖a_i‖^2) • a_i`. -/
noncomputable def kaczmarzStep [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (i : m) (x : n → ℝ) : n → ℝ :=
  x - ((A i ⬝ᵥ x - b i) / rowNormSq A i) • A i

theorem kaczmarzStep_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (x : n → ℝ) :
    kaczmarzStep A b i x = x - ((A i ⬝ᵥ x - b i) / rowNormSq A i) • A i := rfl

/-- The `T`-step Kaczmarz iterate starting from initial vector `x₀ : n → ℝ` along a sequence of
sampled row indices `ω : Fin T → m`. -/
noncomputable def kaczmarzIterateFrom [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x₀ : n → ℝ) : (T : ℕ) → (Fin T → m) → (n → ℝ)
  | 0, _ => x₀
  | T + 1, ω => kaczmarzStep A b (ω (Fin.last T))
      (kaczmarzIterateFrom A b x₀ T (Fin.init ω))

@[simp]
theorem kaczmarzIterateFrom_zero [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ)
    (ω : Fin 0 → m) : kaczmarzIterateFrom A b x₀ 0 ω = x₀ := rfl

@[simp]
theorem kaczmarzIterateFrom_succ [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x₀ : n → ℝ)
    (T : ℕ) (ω : Fin (T + 1) → m) :
    kaczmarzIterateFrom A b x₀ (T + 1) ω =
      kaczmarzStep A b (ω (Fin.last T)) (kaczmarzIterateFrom A b x₀ T (Fin.init ω)) := rfl

/-- The `T`-step Kaczmarz last iterate starting from the all-zeros initial vector `x^{(0)} = 0`. -/
noncomputable def kaczmarzLastIterate [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (T : ℕ) (ω : Fin T → m) : n → ℝ :=
  kaczmarzIterateFrom A b 0 T ω

theorem kaczmarzLastIterate_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (T : ℕ)
    (ω : Fin T → m) : kaczmarzLastIterate A b T ω = kaczmarzIterateFrom A b 0 T ω := rfl

/-- Single-step Kaczmarz error recursion: if `A *ᵥ xStar = b`, then
`kaczmarzStep A b i x - xStar = rowProjMatrix A i *ᵥ (x - xStar)`. -/
theorem kaczmarzStep_sub_sol [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (i : m) (x : n → ℝ) :
    kaczmarzStep A b i x - xStar = rowProjMatrix A i *ᵥ (x - xStar) := by
  have hbi : A i ⬝ᵥ xStar = b i := by rw [← hx]; rfl
  rw [kaczmarzStep_def, rowProjMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
    vecOuter_mulVec, dotProduct_sub, hbi, smul_smul, div_eq_inv_mul, one_div]
  abel

/-- `T`-step Kaczmarz error product formula: if `A *ᵥ xStar = b`, then
`kaczmarzIterateFrom A b x₀ T ω - xStar = iidProdMatrix (rowProjMatrix A) T ω *ᵥ (x₀ - xStar)`. -/
theorem kaczmarzIterateFrom_sub_sol [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (x₀ : n → ℝ) (T : ℕ)
    (ω : Fin T → m) :
    kaczmarzIterateFrom A b x₀ T ω - xStar =
      iidProdMatrix (rowProjMatrix A) T ω *ᵥ (x₀ - xStar) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [kaczmarzIterateFrom_succ, kaczmarzStep_sub_sol hx, ih (Fin.init ω),
      mulVec_mulVec, iidProdMatrix_succ, removeNth_last]

/-- `T`-step Kaczmarz last-iterate error product formula (starting from `x^{(0)} = 0`): if
`A *ᵥ xStar = b`, then
`kaczmarzLastIterate A b T ω - xStar = -(iidProdMatrix (rowProjMatrix A) T ω *ᵥ xStar)`. -/
theorem kaczmarzLastIterate_sub_sol [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (T : ℕ) (ω : Fin T → m) :
    kaczmarzLastIterate A b T ω - xStar =
      -(iidProdMatrix (rowProjMatrix A) T ω *ᵥ xStar) := by
  rw [kaczmarzLastIterate_def, kaczmarzIterateFrom_sub_sol hx, zero_sub, mulVec_neg]

/-- The Strohmer–Vershynin importance-sampling row probability measure on `m`, selecting row `i`
with probability `‖a_i‖^2 / ‖A‖_F^2 = rowNormSq A i / frobNormSq A`. -/
noncomputable def kaczmarzRowMeasure [Fintype m] [Fintype n] [MeasurableSpace m]
    (A : Matrix m n ℝ) : Measure m :=
  ∑ i : m, ENNReal.ofReal (rowNormSq A i / frobNormSq A) • Measure.dirac i

theorem kaczmarzRowMeasure_def [Fintype m] [Fintype n] [MeasurableSpace m]
    (A : Matrix m n ℝ) :
    kaczmarzRowMeasure A =
      ∑ i : m, ENNReal.ofReal (rowNormSq A i / frobNormSq A) • Measure.dirac i := rfl

/-- When `0 < frobNormSq A`, `kaczmarzRowMeasure A` is a probability measure on `m`. -/
theorem isProbabilityMeasure_kaczmarzRowMeasure [Fintype m] [Fintype n] [MeasurableSpace m]
    {A : Matrix m n ℝ} (hA : 0 < frobNormSq A) :
    IsProbabilityMeasure (kaczmarzRowMeasure A) := by
  refine isProbabilityMeasure_sum_smul_dirac
    (fun i ↦ div_nonneg (rowNormSq_nonneg A i) hA.le) ?_
  rw [← Finset.sum_div, ← frobNormSq_def, div_self hA.ne']

/-- Integration formula for `kaczmarzRowMeasure A`:
`∫ i, f i ∂(kaczmarzRowMeasure A) = ∑ i : m, (rowNormSq A i / frobNormSq A) • f i`. -/
theorem integral_kaczmarzRowMeasure [Fintype m] [Fintype n] [MeasurableSpace m]
    [MeasurableSingletonClass m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Matrix m n ℝ) (f : m → E) :
    ∫ i, f i ∂(kaczmarzRowMeasure A) =
      ∑ i : m, (rowNormSq A i / frobNormSq A) • f i :=
  integral_sum_smul_dirac
    (fun i ↦ div_nonneg (rowNormSq_nonneg A i) (frobNormSq_nonneg A)) f

/-- **Stochastic gradient property of randomized Kaczmarz**: under the importance-sampling measure
`kaczmarzRowMeasure A`, the expected Kaczmarz step direction equals
`(1 / ‖A‖_F^2) • Aᵀ A (x - x^*)`, which is proportional to the gradient `∇f(x) = Aᵀ A (x - x^*)`
of `f(x) = (1/2) ‖A(x - x^*)‖^2`. -/
theorem kaczmarz_stochastic_gradient_eq [Fintype m] [Fintype n] [MeasurableSpace m]
    [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (x : n → ℝ) :
    ∫ i, ((A i ⬝ᵥ x - b i) / rowNormSq A i) • A i ∂(kaczmarzRowMeasure A) =
      (1 / frobNormSq A) • (Aᵀ *ᵥ (A *ᵥ (x - xStar))) := by
  rw [integral_kaczmarzRowMeasure]
  have hsum :
      (∑ i : m, (rowNormSq A i / frobNormSq A) • (((A i ⬝ᵥ x - b i) / rowNormSq A i) • A i)) =
        (1 / frobNormSq A) • ∑ i : m, (A i ⬝ᵥ (x - xStar)) • A i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : A i ⬝ᵥ xStar = b i := by rw [← hx]; rfl
    rw [smul_smul, smul_smul, dotProduct_sub, hbi]
    congr 1; have hi := hA i; field_simp [hi]
  rw [hsum, mulVec_mulVec, transpose_mul_self_eq_sum_vecOuter]
  congr 1; ext j; simp [Matrix.sum_mulVec, vecOuter_mulVec]

/-- The symmetric Markov operator `Φ(X) = 𝔼_{i ~ kaczmarzRowMeasure A}[B_i X B_i]` governing the
evolution of the expected Kaczmarz error covariance. -/
noncomputable def kaczmarzMarkovOp [Fintype m] [Fintype n] [DecidableEq n] [MeasurableSpace m]
    (A : Matrix m n ℝ) : Matrix n n ℝ → Matrix n n ℝ :=
  markovOp (kaczmarzRowMeasure A) (rowProjMatrix A)

theorem kaczmarzMarkovOp_def [Fintype m] [Fintype n] [DecidableEq n] [MeasurableSpace m]
    (A : Matrix m n ℝ) :
    kaczmarzMarkovOp A = markovOp (kaczmarzRowMeasure A) (rowProjMatrix A) := rfl

/-- Exact matrix-operator representation of the expected squared Kaczmarz error from initial vector
`x₀`: `𝔼 ‖A(x^{(T)} - x^*)‖^2 = (x₀ - x^*)ᵀ ((kaczmarzMarkovOp A)^[T] (Aᵀ A)) (x₀ - x^*)`. -/
theorem kaczmarz_expected_sq_error_eq [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : 0 < frobNormSq A)
    {b : m → ℝ} {x₀ xStar : n → ℝ} (hx : A *ᵥ xStar = b) (T : ℕ) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzIterateFrom A b x₀ T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) =
      (x₀ - xStar) ⬝ᵥ (((kaczmarzMarkovOp A)^[T] (Aᵀ * A)) *ᵥ (x₀ - xStar)) := by
  have := isProbabilityMeasure_kaczmarzRowMeasure hA
  have hpoint : ∀ ω : Fin T → m,
      ‖toLp 2 (A *ᵥ (kaczmarzIterateFrom A b x₀ T ω - xStar))‖ ^ 2 =
        (iidProdMatrix (rowProjMatrix A) T ω *ᵥ (x₀ - xStar)) ⬝ᵥ
          ((Aᵀ * A) *ᵥ (iidProdMatrix (rowProjMatrix A) T ω *ᵥ (x₀ - xStar))) := fun ω ↦ by
    rw [← dotProduct_transpose_mul_self_mulVec, kaczmarzIterateFrom_sub_sol hx]
  simp_rw [hpoint]; rw [kaczmarzMarkovOp_def]
  exact integral_dotProduct_iidProdMatrix_mulVec Measurable.of_discrete
    (isPositiveContraction_rowProjMatrix A) T (Aᵀ * A) (x₀ - xStar)

/-- Exact matrix-operator representation of the expected squared error of the Kaczmarz last iterate
`x^{(T)}` (starting from `x^{(0)} = 0`):
`𝔼 ‖A(x^{(T)} - x^*)‖^2 = (x^*)ᵀ ((kaczmarzMarkovOp A)^[T] (Aᵀ A)) x^*`. -/
theorem kaczmarzLastIterate_expected_sq_error_eq [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : 0 < frobNormSq A)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (T : ℕ) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) =
      xStar ⬝ᵥ (((kaczmarzMarkovOp A)^[T] (Aᵀ * A)) *ᵥ xStar) := by
  simp_rw [kaczmarzLastIterate_def]
  rw [kaczmarz_expected_sq_error_eq hA hx T, zero_sub,
    mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Operator-norm upper bound on the expected squared error of the Kaczmarz last iterate:
`𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ ‖(kaczmarzMarkovOp A)^[T] (Aᵀ * A)‖ * ‖toLp 2 xStar‖ ^ 2`. -/
theorem kaczmarzLastIterate_expected_sq_error_le_opNorm [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : 0 < frobNormSq A)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (T : ℕ) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
      ‖(kaczmarzMarkovOp A)^[T] (Aᵀ * A)‖ * ‖toLp 2 xStar‖ ^ 2 := by
  rw [kaczmarzLastIterate_expected_sq_error_eq hA hx T]
  exact dotProduct_mulVec_le_norm_mul_norm_sq _ xStar

/-- Action of `kaczmarzMarkovOp A` on the identity matrix `1`: when `m` is nonempty and every row
of `A` is nonzero, `kaczmarzMarkovOp A 1 = 1 - (1 / frobNormSq A) • (Aᵀ * A)`. -/
theorem kaczmarzMarkovOp_one [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0) :
    kaczmarzMarkovOp A 1 = 1 - (1 / frobNormSq A) • (Aᵀ * A) := by
  have hpos : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowNormSq_ne_zero hA
  rw [kaczmarzMarkovOp_def, markovOp_def, integral_kaczmarzRowMeasure]
  have hsimp :
      (∑ i : m, (rowNormSq A i / frobNormSq A) •
        (rowProjMatrix A i * 1 * rowProjMatrix A i)) =
      (∑ i : m, (rowNormSq A i / frobNormSq A) • (1 : Matrix n n ℝ)) -
        (1 / frobNormSq A) • ∑ i : m, vecOuter (A i) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_one, rowProjMatrix_mul_self, rowProjMatrix_def, smul_sub, smul_smul]
    congr 2; have hi := hA i; field_simp [hi]
  rw [hsimp, ← Finset.sum_smul, ← Finset.sum_div, ← frobNormSq_def,
    div_self hpos.ne', one_smul, transpose_mul_self_eq_sum_vecOuter]

/-- Identity expressing `Aᵀ * A` in terms of `1 - kaczmarzMarkovOp A 1`:
`Aᵀ * A = frobNormSq A • (1 - kaczmarzMarkovOp A 1)`. -/
theorem transpose_mul_self_eq_frobNormSq_smul_one_sub [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0) :
    Aᵀ * A = frobNormSq A • (1 - kaczmarzMarkovOp A 1) := by
  have hpos : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowNormSq_ne_zero hA
  rw [kaczmarzMarkovOp_one hA, sub_sub_cancel, smul_smul, mul_one_div_cancel hpos.ne', one_smul]

/-- Telescoping representation of `(kaczmarzMarkovOp A)^[T] (Aᵀ * A)`:
`(kaczmarzMarkovOp A)^[T] (Aᵀ * A) =
  frobNormSq A • ((kaczmarzMarkovOp A)^[T] 1 - (kaczmarzMarkovOp A)^[T + 1] 1)`. -/
theorem iterate_kaczmarzMarkovOp_transpose_mul_self [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0) (T : ℕ) :
    (kaczmarzMarkovOp A)^[T] (Aᵀ * A) =
      frobNormSq A • ((kaczmarzMarkovOp A)^[T] 1 - (kaczmarzMarkovOp A)^[T + 1] 1) := by
  have hpos : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowNormSq_ne_zero hA
  have := isProbabilityMeasure_kaczmarzRowMeasure hpos
  conv_lhs => rw [transpose_mul_self_eq_frobNormSq_smul_one_sub hA]
  rw [kaczmarzMarkovOp_def, iterate_markovOp_smul,
    iterate_markovOp_sub Measurable.of_discrete (isPositiveContraction_rowProjMatrix A),
    ← iterate_markovOp_succ']

/-! ### 5. Main Last-Iterate Convergence Bounds for Randomized Kaczmarz -/

/-- **Last-iterate expected error bound for randomized Kaczmarz**: for any rectangular matrix
`A : Matrix m n ℝ` with nonzero rows, any `b : m → ℝ` and `xStar : n → ℝ` with `A *ᵥ xStar = b`,
and any `T : ℕ`,
`𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ (3 / (T + 1)) * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem kaczmarz_expected_error_le [Fintype m] [Fintype n] [MeasurableSpace m]
    [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (T : ℕ) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
      (3 / (T + 1 : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
  classical
  by_cases hne : Nonempty m
  · have hpos : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowNormSq_ne_zero hA
    have := isProbabilityMeasure_kaczmarzRowMeasure hpos
    have hAtA : 0 ≤ Aᵀ * A := by
      rw [transpose_mul_self_eq_sum_vecOuter]
      exact Finset.sum_nonneg fun i _ ↦ vecOuter_posSemidef (A i)
    have hnorm : ‖(kaczmarzMarkovOp A)^[T] (Aᵀ * A)‖ ≤ (3 / (T + 1 : ℝ)) * frobNormSq A := by
      rw [kaczmarzMarkovOp_def]
      exact norm_iterate_markovOp_le_of_le_smul_one_sub Measurable.of_discrete
        (isPositiveContraction_rowProjMatrix A) hAtA (frobNormSq_nonneg A)
        (le_of_eq (transpose_mul_self_eq_frobNormSq_smul_one_sub hA)) T
    calc
      ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
          ∂(iidMeasure (kaczmarzRowMeasure A) T)
        ≤ ‖(kaczmarzMarkovOp A)^[T] (Aᵀ * A)‖ * ‖toLp 2 xStar‖ ^ 2 :=
          kaczmarzLastIterate_expected_sq_error_le_opNorm hpos hx T
      _ ≤ ((3 / (T + 1 : ℝ)) * frobNormSq A) * ‖toLp 2 xStar‖ ^ 2 := by gcongr
      _ = (3 / (T + 1 : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by ring
  · have := not_nonempty_iff.mp hne
    have h1 : (∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
        ∂(iidMeasure (kaczmarzRowMeasure A) T)) = 0 := by
      simp [Subsingleton.elim (toLp 2 (A *ᵥ (kaczmarzLastIterate A b T _ - xStar))) 0]
    have h2 : frobNormSq A = 0 := by simp [frobNormSq]
    simp [h1, h2]

/-- **`O(1 / ε)` last-iterate complexity of randomized Kaczmarz (Theorem 1.1 & Corollary 3.2)**:
for any rectangular matrix `A : Matrix m n ℝ` with nonzero rows, `A *ᵥ xStar = b`, any `ε > 0`, and
any iteration count `T ≥ 3 / ε`,
`𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ ε * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem kaczmarz_expected_error_le_eps [Fintype m] [Fintype n] [MeasurableSpace m]
    [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : 3 / ε ≤ (T : ℝ)) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
      ε * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
  have hT1 : 0 < (T + 1 : ℝ) := by positivity
  have hrate : 3 / (T + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hT1]; have h3 : 3 ≤ ε * (T : ℝ) := (div_le_iff₀' hε).mp hT; linarith
  calc
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
        ∂(iidMeasure (kaczmarzRowMeasure A) T)
      ≤ (3 / (T + 1 : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 :=
        kaczmarz_expected_error_le hA hx T
    _ ≤ ε * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
      have hfrob : 0 ≤ frobNormSq A := frobNormSq_nonneg A; gcongr

/-- Invertible-matrix specialization of `kaczmarz_expected_error_le`: for any invertible square
matrix `A` (`IsUnit A`), `A *ᵥ xStar = b`, and `T > 0`,
`𝔼 ‖A x^{(T)} - b‖^2 ≤ (3 / T) * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem kaczmarz_expected_error_le_of_isUnit [Fintype n] [DecidableEq n]
    [MeasurableSpace n] [MeasurableSingletonClass n] {A : Matrix n n ℝ} (hA : IsUnit A)
    {b xStar : n → ℝ} (hx : A *ᵥ xStar = b) {T : ℕ} (hT : 0 < T) :
    ∫ ω, ‖toLp 2 (A *ᵥ kaczmarzLastIterate A b T ω - b)‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
      (3 / (T : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
  have hsub : ∀ ω : Fin T → n,
      A *ᵥ kaczmarzLastIterate A b T ω - b =
        A *ᵥ (kaczmarzLastIterate A b T ω - xStar) := fun ω ↦ by rw [mulVec_sub, hx]
  simp_rw [hsub]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrate : 3 / (T + 1 : ℝ) ≤ 3 / (T : ℝ) := by gcongr; linarith
  calc
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
        ∂(iidMeasure (kaczmarzRowMeasure A) T)
      ≤ (3 / (T + 1 : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 :=
        kaczmarz_expected_error_le (rowNormSq_ne_zero_of_isUnit hA) hx T
    _ ≤ (3 / (T : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
      have hfrob : 0 ≤ frobNormSq A := frobNormSq_nonneg A; gcongr

/-- **Affirmative resolution of the universal Kaczmarz constant question**: there exists a
universal absolute constant `C > 0` (namely `C = 3`), independent of the dimension `n`, the
invertible matrix `A`, the target vector `b`, and the iteration count `T > 0`, such that
`𝔼 ‖A x^{(T)} - b‖^2 ≤ (C / T) * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem exists_universal_kaczmarz_constant :
    ∃ C > (0 : ℝ), ∀ (n : Type*) [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [MeasurableSingletonClass n]
      (A : Matrix n n ℝ), IsUnit A → ∀ (b xStar : n → ℝ), A *ᵥ xStar = b →
      ∀ T : ℕ, 0 < T →
        ∫ ω, ‖toLp 2 (A *ᵥ kaczmarzLastIterate A b T ω - b)‖ ^ 2
          ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
          (C / (T : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 :=
  ⟨3, by norm_num, fun _ _ _ _ _ _ hA _ _ hx _ hT ↦
    kaczmarz_expected_error_le_of_isUnit hA hx hT⟩

/-- **Kaczmarz `O(1 / T^α)` convergence rate from the discrete summation bound**: if `α, K > 0`
satisfy `SatisfiesSummationBound α K`, then for any matrix `A : Matrix m n ℝ` with nonzero rows,
`A *ᵥ xStar = b`, and `T > 0`,
`𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ (3 / T^α) * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem initial_human_reduction_kaczmarz_bound [Fintype m] [Fintype n] [MeasurableSpace m]
    [MeasurableSingletonClass m] {α K : ℝ} (hα : 0 < α) (hK : 0 < K)
    (h_sum : SatisfiesSummationBound α K) {A : Matrix m n ℝ}
    (hA : ∀ i, rowNormSq A i ≠ 0) {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b)
    {T : ℕ} (hT : 0 < T) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
      (3 / (T : ℝ) ^ α) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
  have hα1 : α ≤ 1 := alpha_le_one_of_satisfiesSummationBound hα hK h_sum
  have h1T : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hTα_pos : 0 < (T : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hTα_le : (T : ℝ) ^ α ≤ (T + 1 : ℝ) := by
    calc
      (T : ℝ) ^ α ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1T hα1
      _ = (T : ℝ) := Real.rpow_one (T : ℝ)
      _ ≤ (T + 1 : ℝ) := by linarith
  have hrate : 3 / (T + 1 : ℝ) ≤ 3 / (T : ℝ) ^ α :=
    div_le_div_of_nonneg_left (by norm_num) hTα_pos hTα_le
  calc
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
        ∂(iidMeasure (kaczmarzRowMeasure A) T)
      ≤ (3 / (T + 1 : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 :=
        kaczmarz_expected_error_le hA hx T
    _ ≤ (3 / (T : ℝ) ^ α) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 := by
      have hfrob : 0 ≤ frobNormSq A := frobNormSq_nonneg A; gcongr

/-- Existential form of `initial_human_reduction_kaczmarz_bound`: if `α, K > 0` satisfy
`SatisfiesSummationBound α K`, then there exists an absolute constant `C > 0` such that the
Kaczmarz last iterate satisfies `𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ (C / T^α) * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem exists_kaczmarz_rate_of_satisfiesSummationBound {α K : ℝ}
    (hα : 0 < α) (hK : 0 < K) (h_sum : SatisfiesSummationBound α K) :
    ∃ C > (0 : ℝ), ∀ (m n : Type*) [Fintype m] [Fintype n]
      [MeasurableSpace m] [MeasurableSingletonClass m]
      (A : Matrix m n ℝ), (∀ i, rowNormSq A i ≠ 0) →
      ∀ (b : m → ℝ) (xStar : n → ℝ), A *ᵥ xStar = b →
      ∀ T : ℕ, 0 < T →
        ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
          ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
          (C / (T : ℝ) ^ α) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 :=
  ⟨3, by norm_num, fun _ _ _ _ _ _ _ hA _ _ hx _ hT ↦
    initial_human_reduction_kaczmarz_bound hα hK h_sum hA hx hT⟩

/-- Specialization of `initial_human_reduction_kaczmarz_bound` with
`satisfiesSummationBound_three_quarters_300` (`α = 3 / 4`, `K = 300`):
`𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ (3 / T^{3/4}) * ‖A‖_F^2 * ‖x^*‖^2`. -/
theorem initial_ai_three_quarters_kaczmarz_bound [Fintype m] [Fintype n] [MeasurableSpace m]
    [MeasurableSingletonClass m] {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) {T : ℕ} (hT : 0 < T) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure A) T) ≤
      (3 / (T : ℝ) ^ (3 / 4 : ℝ)) * frobNormSq A * ‖toLp 2 xStar‖ ^ 2 :=
  initial_human_reduction_kaczmarz_bound (by norm_num) (by norm_num)
    satisfiesSummationBound_three_quarters_300 hA hx hT

/-! ### 6. Uniform-Sampling Randomized Kaczmarz -/

/-- The uniform probability measure on `m`, selecting each row `i : m` with probability
`1 / Fintype.card m`. -/
noncomputable def uniformRowMeasure (m : Type*) [Fintype m] [MeasurableSpace m] : Measure m :=
  ∑ i : m, ((1 : ℝ≥0∞) / (Fintype.card m : ℝ≥0∞)) • Measure.dirac i

theorem uniformRowMeasure_def (m : Type*) [Fintype m] [MeasurableSpace m] :
    uniformRowMeasure m =
      ∑ i : m, ((1 : ℝ≥0∞) / (Fintype.card m : ℝ≥0∞)) • Measure.dirac i := rfl

private theorem uniformRowMeasure_eq_ofReal (m : Type*) [Fintype m] [MeasurableSpace m] :
    uniformRowMeasure m =
      ∑ i : m, ENNReal.ofReal (1 / (Fintype.card m : ℝ)) • Measure.dirac i := by
  unfold uniformRowMeasure
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : Nonempty m := ⟨i⟩
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/-- When `m` is nonempty, `uniformRowMeasure m` is a probability measure. -/
theorem isProbabilityMeasure_uniformRowMeasure [Fintype m] [MeasurableSpace m] [Nonempty m] :
    IsProbabilityMeasure (uniformRowMeasure m) := by
  rw [uniformRowMeasure_eq_ofReal]
  have hpos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine isProbabilityMeasure_sum_smul_dirac (fun _ ↦ by positivity) ?_
  simp [hpos.ne']

/-- Integration formula for `uniformRowMeasure m`:
`∫ i, f i ∂(uniformRowMeasure m) = ∑ i : m, (1 / Fintype.card m) • f i`. -/
theorem integral_uniformRowMeasure [Fintype m] [MeasurableSpace m] [MeasurableSingletonClass m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : m → E) :
    ∫ i, f i ∂(uniformRowMeasure m) = ∑ i : m, (1 / (Fintype.card m : ℝ)) • f i := by
  rw [uniformRowMeasure_eq_ofReal]
  exact integral_sum_smul_dirac (fun _ ↦ by positivity) f

/-- Every squared row norm of a rectangular matrix `A : Matrix m n ℝ` is bounded by the squared
L2 operator norm `‖A‖ ^ 2`. -/
theorem rowNormSq_le_opNorm_sq [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) : rowNormSq A i ≤ ‖A‖ ^ 2 := by
  classical
  have hrow : Aᵀ *ᵥ Pi.single i (1 : ℝ) = A i := by
    ext j; simp [mulVec, dotProduct, Pi.single_apply]
  have hnorm_single : ‖toLp 2 (Pi.single i (1 : ℝ) : m → ℝ)‖ ^ 2 = 1 := by
    rw [← dotProduct_self_eq_norm_toLp_sq]; simp [dotProduct, Pi.single_apply]
  have hle : ‖toLp 2 (A i)‖ ≤ ‖A‖ * ‖toLp 2 (Pi.single i (1 : ℝ) : m → ℝ)‖ := by
    calc
      ‖toLp 2 (A i)‖
        = ‖(EuclideanSpace.equiv n ℝ).symm (Aᵀ *ᵥ toLp 2 (Pi.single i (1 : ℝ)))‖ := by
          rw [hrow]; rfl
      _ ≤ ‖Aᵀ‖ * ‖toLp 2 (Pi.single i (1 : ℝ) : m → ℝ)‖ :=
          Matrix.l2_opNorm_mulVec Aᵀ (toLp 2 (Pi.single i (1 : ℝ)))
      _ = ‖A‖ * ‖toLp 2 (Pi.single i (1 : ℝ) : m → ℝ)‖ := by
          rw [norm_transpose_eq]
  calc
    rowNormSq A i = ‖toLp 2 (A i)‖ ^ 2 := rowNormSq_eq_norm_sq A i
    _ ≤ (‖A‖ * ‖toLp 2 (Pi.single i (1 : ℝ) : m → ℝ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖A‖ ^ 2 * ‖toLp 2 (Pi.single i (1 : ℝ) : m → ℝ)‖ ^ 2 := mul_pow _ _ 2
    _ = ‖A‖ ^ 2 := by rw [hnorm_single, mul_one]

/-- Loewner upper bound for the uniform-sampling Kaczmarz Markov operator at the identity matrix:
`markovOp (uniformRowMeasure m) (rowProjMatrix A) 1 ≤
  1 - (1 / (Fintype.card m * ‖A‖ ^ 2)) • (Aᵀ * A)`. -/
theorem uniform_kaczmarz_markovOp_one_le [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m] [Nonempty m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0) :
    markovOp (uniformRowMeasure m) (rowProjMatrix A) 1 ≤
      1 - (1 / ((Fintype.card m : ℝ) * ‖A‖ ^ 2)) • (Aᵀ * A) := by
  have hcard : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [markovOp_def, integral_uniformRowMeasure]
  have h1 : (1 : Matrix n n ℝ) =
      ∑ _i : m, (1 / (Fintype.card m : ℝ)) • (1 : Matrix n n ℝ) := by
    rw [← Finset.sum_smul]; simp [hcard.ne']
  have h2 : (1 / ((Fintype.card m : ℝ) * ‖A‖ ^ 2)) • (Aᵀ * A) =
      ∑ i : m, (1 / (Fintype.card m : ℝ)) • ((1 / ‖A‖ ^ 2) • vecOuter (A i)) := by
    rw [transpose_mul_self_eq_sum_vecOuter, ← Finset.smul_sum, ← Finset.smul_sum, smul_smul]
    congr 1; ring
  conv_rhs => rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_one, rowProjMatrix_mul_self, rowProjMatrix_def, ← smul_sub]
  have hi_pos : 0 < rowNormSq A i := lt_of_le_of_ne (rowNormSq_nonneg A i) (hA i).symm
  have h_inv : 1 / ‖A‖ ^ 2 ≤ 1 / rowNormSq A i :=
    one_div_le_one_div_of_le hi_pos (rowNormSq_le_opNorm_sq A i)
  have h_outer : (1 / ‖A‖ ^ 2) • vecOuter (A i) ≤ (1 / rowNormSq A i) • vecOuter (A i) := by
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr h_inv) (vecOuter_posSemidef (A i))
  have h_sub : 1 - (1 / rowNormSq A i) • vecOuter (A i) ≤
      1 - (1 / ‖A‖ ^ 2) • vecOuter (A i) := sub_le_sub_left h_outer 1
  rw [← sub_nonneg, ← smul_sub]
  exact smul_nonneg (by positivity) (sub_nonneg.mpr h_sub)

/-- **Uniform-sampling Kaczmarz last-iterate expected error bound**: when rows are sampled
uniformly at random (`Pr[i] = 1 / m`), for any rectangular matrix `A : Matrix m n ℝ` with nonzero
rows and `A *ᵥ xStar = b`,
`𝔼 ‖A(x^{(T)} - x^*)‖^2 ≤ (3 * m / (T + 1)) * ‖A‖^2 * ‖x^*‖^2`. -/
theorem uniform_kaczmarz_expected_error_le [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) (T : ℕ) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (uniformRowMeasure m) T) ≤
      (3 * (Fintype.card m : ℝ) / (T + 1 : ℝ)) * ‖A‖ ^ 2 * ‖toLp 2 xStar‖ ^ 2 := by
  by_cases hne : Nonempty m
  · have := isProbabilityMeasure_uniformRowMeasure (m := m)
    have hcard_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 := uniform_kaczmarz_markovOp_one_le hA
    have hM_le : Aᵀ * A ≤
        ((Fintype.card m : ℝ) * ‖A‖ ^ 2) •
          (1 - markovOp (uniformRowMeasure m) (rowProjMatrix A) 1) := by
      obtain ⟨i₀⟩ := hne
      have hi₀ : 0 < rowNormSq A i₀ := lt_of_le_of_ne (rowNormSq_nonneg A i₀) (hA i₀).symm
      have hA_sq_pos : 0 < ‖A‖ ^ 2 := lt_of_lt_of_le hi₀ (rowNormSq_le_opNorm_sq A i₀)
      exact le_smul_one_sub_of_le_one_sub_inv_smul (mul_pos hcard_pos hA_sq_pos) h1
    have hpoint : ∀ ω : Fin T → m,
        ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2 =
          (iidProdMatrix (rowProjMatrix A) T ω *ᵥ xStar) ⬝ᵥ
            ((Aᵀ * A) *ᵥ (iidProdMatrix (rowProjMatrix A) T ω *ᵥ xStar)) := fun ω ↦ by
      rw [← dotProduct_transpose_mul_self_mulVec, kaczmarzLastIterate_sub_sol hx,
        mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    simp_rw [hpoint]
    rw [integral_dotProduct_iidProdMatrix_mulVec Measurable.of_discrete
      (isPositiveContraction_rowProjMatrix A) T (Aᵀ * A) xStar]
    have hAtA : 0 ≤ Aᵀ * A := by
      rw [transpose_mul_self_eq_sum_vecOuter]
      exact Finset.sum_nonneg fun i _ ↦ vecOuter_posSemidef (A i)
    have hnorm := norm_iterate_markovOp_le_of_le_smul_one_sub Measurable.of_discrete
      (isPositiveContraction_rowProjMatrix A) hAtA (by positivity) hM_le T
    calc
      xStar ⬝ᵥ (((markovOp (uniformRowMeasure m) (rowProjMatrix A))^[T] (Aᵀ * A)) *ᵥ xStar)
        ≤ ‖(markovOp (uniformRowMeasure m) (rowProjMatrix A))^[T] (Aᵀ * A)‖ *
            ‖toLp 2 xStar‖ ^ 2 := dotProduct_mulVec_le_norm_mul_norm_sq _ xStar
      _ ≤ ((3 / (T + 1 : ℝ)) * ((Fintype.card m : ℝ) * ‖A‖ ^ 2)) * ‖toLp 2 xStar‖ ^ 2 := by
        gcongr
      _ = (3 * (Fintype.card m : ℝ) / (T + 1 : ℝ)) * ‖A‖ ^ 2 * ‖toLp 2 xStar‖ ^ 2 := by ring
  · have := not_nonempty_iff.mp hne
    have h1 : (∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
        ∂(iidMeasure (uniformRowMeasure m) T)) = 0 := by
      simp [Subsingleton.elim (toLp 2 (A *ᵥ (kaczmarzLastIterate A b T _ - xStar))) 0]
    simp [h1]

/-- Uniform-sampling Kaczmarz bound in `3 * m / T` form for `T > 0`. -/
theorem uniform_kaczmarz_expected_error_le_div_T [Fintype m] [Fintype n] [DecidableEq n]
    [MeasurableSpace m] [MeasurableSingletonClass m]
    {A : Matrix m n ℝ} (hA : ∀ i, rowNormSq A i ≠ 0)
    {b : m → ℝ} {xStar : n → ℝ} (hx : A *ᵥ xStar = b) {T : ℕ} (hT : 0 < T) :
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
      ∂(iidMeasure (uniformRowMeasure m) T) ≤
      (3 * (Fintype.card m : ℝ) / (T : ℝ)) * ‖A‖ ^ 2 * ‖toLp 2 xStar‖ ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrate : 3 * (Fintype.card m : ℝ) / (T + 1 : ℝ) ≤
      3 * (Fintype.card m : ℝ) / (T : ℝ) := by gcongr; linarith
  calc
    ∫ ω, ‖toLp 2 (A *ᵥ (kaczmarzLastIterate A b T ω - xStar))‖ ^ 2
        ∂(iidMeasure (uniformRowMeasure m) T)
      ≤ (3 * (Fintype.card m : ℝ) / (T + 1 : ℝ)) * ‖A‖ ^ 2 * ‖toLp 2 xStar‖ ^ 2 :=
        uniform_kaczmarz_expected_error_le hA hx T
    _ ≤ (3 * (Fintype.card m : ℝ) / (T : ℝ)) * ‖A‖ ^ 2 * ‖toLp 2 xStar‖ ^ 2 := by gcongr

/-! ### 7. Concrete Intended-Domain Non-Vacuity Witnesses (`2 × 2` and `3 × 2` Linear Systems) -/

/-- Concrete non-degenerate `2 × 2` invertible matrix `A = [[2, 1], [1, 2]]`. -/
def exampleMatrix2x2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

/-- Right-hand side vector `b = [5, 4]ᵀ` for the concrete `2 × 2` linear system. -/
def exampleTarget2 : Fin 2 → ℝ := ![5, 4]

/-- Exact solution vector `x^* = [2, 1]ᵀ` satisfying `exampleMatrix2x2 *ᵥ exampleSol2 = ![5, 4]`. -/
def exampleSol2 : Fin 2 → ℝ := ![2, 1]

/-- The determinant of `exampleMatrix2x2` is `3`. -/
theorem det_exampleMatrix2x2 : exampleMatrix2x2.det = 3 := by
  rw [Matrix.det_fin_two]; simp [exampleMatrix2x2]; norm_num

/-- `exampleMatrix2x2` is an invertible matrix (`IsUnit exampleMatrix2x2`). -/
theorem isUnit_exampleMatrix2x2 : IsUnit exampleMatrix2x2 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleMatrix2x2]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- `exampleSol2 = ![2, 1]` solves `exampleMatrix2x2 *ᵥ exampleSol2 = exampleTarget2`. -/
theorem exampleMatrix2x2_mulVec_sol : exampleMatrix2x2 *ᵥ exampleSol2 = exampleTarget2 := by
  ext i; fin_cases i <;>
    simp [exampleMatrix2x2, exampleSol2, exampleTarget2, mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- Each row of `exampleMatrix2x2` has squared Euclidean norm `5`. -/
theorem rowNormSq_exampleMatrix2x2 (i : Fin 2) : rowNormSq exampleMatrix2x2 i = 5 := by
  fin_cases i <;>
    simp [rowNormSq, exampleMatrix2x2, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The squared Frobenius norm of `exampleMatrix2x2` is `10`. -/
theorem frobNormSq_exampleMatrix2x2 : frobNormSq exampleMatrix2x2 = 10 := by
  simp [frobNormSq, rowNormSq_exampleMatrix2x2]; norm_num

/-- Direct non-vacuity witness of Theorem 3.1 on `kaczmarzMarkovOp exampleMatrix2x2`:
`‖Φ^T - Φ^{T+1}‖_{op → op} ≤ 3 / (T + 1)` for every `T : ℕ`. -/
theorem exampleMatrix2x2_opToOpNorm_le (T : ℕ) :
    opToOpNorm (fun X ↦ (kaczmarzMarkovOp exampleMatrix2x2)^[T] X -
      (kaczmarzMarkovOp exampleMatrix2x2)^[T + 1] X) ≤ 3 / (T + 1 : ℝ) := by
  have : IsProbabilityMeasure (kaczmarzRowMeasure exampleMatrix2x2) :=
    isProbabilityMeasure_kaczmarzRowMeasure (frobNormSq_pos_of_isUnit isUnit_exampleMatrix2x2)
  exact opToOpNorm_iterate_markovOp_sub_succ_le Measurable.of_discrete
    (isPositiveContraction_rowProjMatrix exampleMatrix2x2) T

/-- Concrete non-vacuity instantiation of `kaczmarz_expected_error_le` on the invertible `2 × 2`
system `exampleMatrix2x2 *ᵥ exampleSol2 = exampleTarget2`. -/
theorem exampleMatrix2x2_kaczmarz_error_le (T : ℕ) :
    ∫ ω, ‖toLp 2 (exampleMatrix2x2 *ᵥ
        (kaczmarzLastIterate exampleMatrix2x2 exampleTarget2 T ω - exampleSol2))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure exampleMatrix2x2) T) ≤
      (3 / (T + 1 : ℝ)) * frobNormSq exampleMatrix2x2 * ‖toLp 2 exampleSol2‖ ^ 2 :=
  kaczmarz_expected_error_le (rowNormSq_ne_zero_of_isUnit isUnit_exampleMatrix2x2)
    exampleMatrix2x2_mulVec_sol T

/-- Concrete non-degenerate `3 × 2` overdetermined matrix `[[1, 0], [0, 1], [1, 1]]`. -/
def exampleMatrix3x2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

/-- Right-hand side vector `b = [1, 2, 3]ᵀ` for the consistent `3 × 2` linear system. -/
def exampleTarget3 : Fin 3 → ℝ := ![1, 2, 3]

/-- Exact solution vector `x^* = [1, 2]ᵀ` satisfying
`exampleMatrix3x2 *ᵥ exampleSol3 = exampleTarget3`. -/
def exampleSol3 : Fin 2 → ℝ := ![1, 2]

/-- `exampleSol3 = ![1, 2]` solves the consistent `3 × 2` system
`exampleMatrix3x2 *ᵥ exampleSol3 = exampleTarget3`. -/
theorem exampleMatrix3x2_mulVec_sol : exampleMatrix3x2 *ᵥ exampleSol3 = exampleTarget3 := by
  ext i
  fin_cases i <;>
    simp [exampleMatrix3x2, exampleSol3, exampleTarget3, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Every row of `exampleMatrix3x2` has nonzero squared Euclidean norm. -/
theorem rowNormSq_exampleMatrix3x2_ne_zero (i : Fin 3) : rowNormSq exampleMatrix3x2 i ≠ 0 := by
  fin_cases i <;>
    simp [rowNormSq, exampleMatrix3x2, dotProduct, Fin.sum_univ_two]

/-- Concrete non-vacuity instantiation of rectangular `kaczmarz_expected_error_le` on the
non-degenerate `3 × 2` overdetermined consistent system
`exampleMatrix3x2 *ᵥ exampleSol3 = exampleTarget3`. -/
theorem exampleMatrix3x2_kaczmarz_error_le (T : ℕ) :
    ∫ ω, ‖toLp 2 (exampleMatrix3x2 *ᵥ
        (kaczmarzLastIterate exampleMatrix3x2 exampleTarget3 T ω - exampleSol3))‖ ^ 2
      ∂(iidMeasure (kaczmarzRowMeasure exampleMatrix3x2) T) ≤
      (3 / (T + 1 : ℝ)) * frobNormSq exampleMatrix3x2 * ‖toLp 2 exampleSol3‖ ^ 2 :=
  kaczmarz_expected_error_le rowNormSq_exampleMatrix3x2_ne_zero
    exampleMatrix3x2_mulVec_sol T

end Papers.arxiv_2606_29593
