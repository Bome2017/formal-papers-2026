module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Koike, Benjamin Peherstorfer,
   Elizabeth Qian, "Greedy Orthogonal Polynomial Manifolds with Lipschitz Control for
   Dimensionality Reduction and Reduced Modeling", arXiv:2610.33784 (v1),
   https://arxiv.org/abs/2610.33784. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33784.PolynomialDecomp

/-!
# Decoupled Orthogonal Least Squares and Feature Importance

Formalizes the closed-form solution of the orthogonal polynomial manifold least-squares problem,
completing-the-square decoupling, additive feature-importance decomposition, active feature
subset optimality, and encoder-column orthogonality (`arXiv:2610.33784v1`).

## Main declarations

- **Empirical feature orthonormality & optimal lifting**:
  `Papers.«arxiv-2610.33784».IsEmpiricalOrthonormalFeatures`,
  `Papers.«arxiv-2610.33784».colVec`, `Papers.«arxiv-2610.33784».optimalCoeffs`,
  `Papers.«arxiv-2610.33784».frobenius_obj_expansion`,
  `Papers.«arxiv-2610.33784».frobenius_obj_complete_square`,
  `Papers.«arxiv-2610.33784».optimalCoeffs_obj_le`,
  `Papers.«arxiv-2610.33784».optimalCoeffs_unique_minimizer`,
  `Papers.«arxiv-2610.33784».stationary_eq_iff_optimalCoeffs`,
  `Papers.«arxiv-2610.33784».optimalCoeffs_obj_eq`.
- **Feature importance & active feature selection**:
  `Papers.«arxiv-2610.33784».featureImportance`, `Papers.«arxiv-2610.33784».activeFeatureSet`,
  `Papers.«arxiv-2610.33784».restrictFeatures`, `Papers.«arxiv-2610.33784».restrictCoeffs`,
  `Papers.«arxiv-2610.33784».norm_colVec_eq_sqrt_featureImportance`,
  `Papers.«arxiv-2610.33784».half_mul_frobenius_sq_eq_sum_featureImportance`,
  `Papers.«arxiv-2610.33784».optimalCoeffs_obj_eq_sub_sum_featureImportance`,
  `Papers.«arxiv-2610.33784».isEmpiricalOrthonormalFeatures_restrictFeatures`,
  `Papers.«arxiv-2610.33784».optimalCoeffs_restrictFeatures_eq`,
  `Papers.«arxiv-2610.33784».optimalCoeffs_restrictFeatures_obj_le`,
  `Papers.«arxiv-2610.33784».restricted_obj_eq_sub_sum_featureImportance`.
- **Encoder-column orthogonality**:
  `Papers.«arxiv-2610.33784».projectionResidual`,
  `Papers.«arxiv-2610.33784».transpose_mul_projectionResidual_eq_zero`,
  `Papers.«arxiv-2610.33784».transpose_mul_optimalCoeffs_eq_zero`,
  `Papers.«arxiv-2610.33784».transpose_mul_optimalCoeffs_projectionResidual_eq_zero`.

## Source correspondence

- `sections/method.tex` (`\label{sec:opm:greedy}`, `\label{sec:opm:feature_selection}`,
  `\label{sec:opm:greedy_feature_selection}`, `\label{sec:opm:greedy_lipschitz}`):
  - `\label{eq:candidate_Q_orthogonality}`: `IsEmpiricalOrthonormalFeatures`
  - `\label{eq:greedy_objective_perp}`: `frobenius_obj_expansion`
  - `\label{eq:constrained_square_completion}`: `frobenius_obj_complete_square`
  - `\label{eq:candidate_Bbar_solution}`, `\label{eq:orthogonal_lifting}`: `optimalCoeffs`,
    `optimalCoeffs_obj_le`, `optimalCoeffs_unique_minimizer`, `stationary_eq_iff_optimalCoeffs`
  - `\label{eq:greedy_objective_perp_closed}`: `optimalCoeffs_obj_eq`
  - `\label{eq:feature_full_objective}`, `\label{eq:feature_importance}`: `featureImportance`,
    `norm_colVec_eq_sqrt_featureImportance`, `half_mul_frobenius_sq_eq_sum_featureImportance`,
    `optimalCoeffs_obj_eq_sub_sum_featureImportance`
  - `\label{eq:candidate_feature_importance}`, `\label{eq:restricted_lifting}`,
    `\label{eq:greedy_objective_feature_selection_closed}`: `activeFeatureSet`,
    `restrictFeatures`, `restrictCoeffs`, `optimalCoeffs_restrictFeatures_eq`,
    `optimalCoeffs_restrictFeatures_obj_le`, `restricted_obj_eq_sub_sum_featureImportance`

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_33784

/-! ### 1. Column vectors, feature importance, and empirical orthonormality -/

section Definitions

variable {N M m : ℕ} {ι : Type*}

/-- A feature evaluation matrix `Q ∈ ℝ^{ι × M}` has empirically orthonormal rows if
`(1 / M) Q Qᵀ = I`. -/
def IsEmpiricalOrthonormalFeatures [DecidableEq ι]
    (M : ℕ) (Q : Matrix ι (Fin M) ℝ) : Prop :=
  (1 / (M : ℝ)) • (Q * Qᵀ) = 1

theorem isEmpiricalOrthonormalFeatures_iff [DecidableEq ι]
    (M : ℕ) (Q : Matrix ι (Fin M) ℝ) :
    IsEmpiricalOrthonormalFeatures M Q ↔ (1 / (M : ℝ)) • (Q * Qᵀ) = 1 := by
  exact Iff.rfl

/-- Extract the `k`-th column of a matrix `B ∈ ℝ^{N × ι}` as an element of
`EuclideanSpace ℝ (Fin N)`. -/
def colVec (B : Matrix (Fin N) ι ℝ) (k : ι) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ B i k)

@[simp]
theorem colVec_ofLp (B : Matrix (Fin N) ι ℝ) (k : ι) (i : Fin N) :
    (colVec B k).ofLp i = B i k := by
  rfl

@[simp]
theorem colVec_zero (k : ι) : colVec (0 : Matrix (Fin N) ι ℝ) k = 0 := by
  ext i
  rfl

@[simp]
theorem colVec_smul (c : ℝ) (B : Matrix (Fin N) ι ℝ) (k : ι) :
    colVec (c • B) k = c • colVec B k := by
  ext i
  rfl

/-- The closed-form orthogonal least-squares coefficient matrix `B̄ = (1 / M) E Qᵀ`. -/
def optimalCoeffs (M : ℕ) (E : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix ι (Fin M) ℝ) : Matrix (Fin N) ι ℝ :=
  (1 / (M : ℝ)) • (E * Qᵀ)

theorem optimalCoeffs_def (M : ℕ) (E : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix ι (Fin M) ℝ) :
    optimalCoeffs M E Q = (1 / (M : ℝ)) • (E * Qᵀ) := by
  rfl

@[simp]
theorem optimalCoeffs_apply (M : ℕ) (E : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix ι (Fin M) ℝ) (i : Fin N) (k : ι) :
    optimalCoeffs M E Q i k = (1 / (M : ℝ)) * (E * Qᵀ) i k := by
  rfl

/-- The feature importance `a_k(B) = (M / 2) ‖b_k‖_2^2` measuring the reduction in the
squared Frobenius reconstruction objective contributed by the `k`-th feature. -/
def featureImportance (M : ℕ) (B : Matrix (Fin N) ι ℝ) (k : ι) : ℝ :=
  ((M : ℝ) / 2) * ‖colVec B k‖ ^ 2

theorem featureImportance_def (M : ℕ) (B : Matrix (Fin N) ι ℝ) (k : ι) :
    featureImportance M B k = ((M : ℝ) / 2) * ‖colVec B k‖ ^ 2 := by
  rfl

@[simp]
theorem featureImportance_nonneg (M : ℕ) (B : Matrix (Fin N) ι ℝ) (k : ι) :
    0 ≤ featureImportance M B k := by
  rw [featureImportance_def]
  positivity

/-- Column Euclidean norm recovered from feature importance: `‖b_k‖_2 = √((2 / M) a_k(B))`
for `M > 0`. -/
theorem norm_colVec_eq_sqrt_featureImportance (hM : 0 < M)
    (B : Matrix (Fin N) ι ℝ) (k : ι) :
    ‖colVec B k‖ = Real.sqrt ((2 / (M : ℝ)) * featureImportance M B k) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [featureImportance_def, ← Real.sqrt_sq (norm_nonneg (colVec B k))]
  congr 1
  field_simp
  exact (Real.sq_sqrt (sq_nonneg _)).symm

/-- The active nonlinear feature index set `𝒜 = { k | a_k(B̄) > γ }` for threshold `γ`. -/
def activeFeatureSet (M : ℕ) (B : Matrix (Fin N) (Fin m) ℝ) (γ : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ γ < featureImportance M B k

theorem activeFeatureSet_def (M : ℕ) (B : Matrix (Fin N) (Fin m) ℝ) (γ : ℝ) :
    activeFeatureSet M B γ = Finset.univ.filter fun k ↦ γ < featureImportance M B k := by
  rfl

@[simp]
theorem mem_activeFeatureSet_iff (M : ℕ) (B : Matrix (Fin N) (Fin m) ℝ) (γ : ℝ) (k : Fin m) :
    k ∈ activeFeatureSet M B γ ↔ γ < featureImportance M B k := by
  simp [activeFeatureSet_def]

/-- Restrict a feature evaluation matrix `Q ∈ ℝ^{m × M}` to the rows indexed by `A`. -/
def restrictFeatures (Q : Matrix (Fin m) (Fin M) ℝ) (A : Finset (Fin m)) :
    Matrix A (Fin M) ℝ :=
  Q.submatrix Subtype.val id

theorem restrictFeatures_def (Q : Matrix (Fin m) (Fin M) ℝ) (A : Finset (Fin m)) :
    restrictFeatures Q A = Q.submatrix Subtype.val id := by
  rfl

/-- Restrict a coefficient matrix `B ∈ ℝ^{N × m}` to the columns indexed by `A`. -/
def restrictCoeffs (B : Matrix (Fin N) (Fin m) ℝ) (A : Finset (Fin m)) :
    Matrix (Fin N) A ℝ :=
  B.submatrix id Subtype.val

theorem restrictCoeffs_def (B : Matrix (Fin N) (Fin m) ℝ) (A : Finset (Fin m)) :
    restrictCoeffs B A = B.submatrix id Subtype.val := by
  rfl

end Definitions

/-! ### 2. Frobenius identities and completing the square -/

section LeastSquares

variable {N M : ℕ} {ι : Type*}

/-- The squared Frobenius norm of a real matrix equals the sum of its squared entries. -/
theorem frobenius_norm_sq_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The squared Frobenius norm of `B ∈ ℝ^{N × ι}` is the sum of squared Euclidean norms of its
columns. -/
theorem frobenius_norm_sq_eq_sum_colVec [Fintype ι] (B : Matrix (Fin N) ι ℝ) :
    ‖B‖ ^ 2 = ∑ k : ι, ‖colVec B k‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [colVec_ofLp, sq]

/-- `(M / 2) ‖B‖_F^2 = ∑_{k} a_k(B)`. -/
theorem half_mul_frobenius_sq_eq_sum_featureImportance [Fintype ι]
    (M : ℕ) (B : Matrix (Fin N) ι ℝ) :
    ((M : ℝ) / 2) * ‖B‖ ^ 2 = ∑ k : ι, featureImportance M B k := by
  rw [frobenius_norm_sq_eq_sum_colVec, Finset.mul_sum]
  simp only [featureImportance_def]

/-- First-order optimality equation `M B - E Qᵀ = 0` holds if and only if `B = (1/M) E Qᵀ`
when `M > 0`. -/
theorem stationary_eq_iff_optimalCoeffs (hM : 0 < M)
    (E : Matrix (Fin N) (Fin M) ℝ) (Q : Matrix ι (Fin M) ℝ) (B : Matrix (Fin N) ι ℝ) :
    (M : ℝ) • B - E * Qᵀ = 0 ↔ B = optimalCoeffs M E Q := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [sub_eq_zero, optimalCoeffs_def]
  constructor
  · intro h
    calc B = ((1 / (M : ℝ)) * (M : ℝ)) • B := by rw [one_div_mul_cancel hMne, one_smul]
      _ = (1 / (M : ℝ)) • ((M : ℝ) • B) := mul_smul _ _ _
      _ = (1 / (M : ℝ)) • (E * Qᵀ) := by rw [h]
  · rintro rfl
    rw [smul_smul, mul_one_div_cancel hMne, one_smul]

variable [Fintype ι] [DecidableEq ι]

/-- Expansion of the reconstruction objective `(1/2) ‖E - B Q‖_F^2` when `(1/M) Q Qᵀ = I`
and `M > 0`. -/
theorem frobenius_obj_expansion (hM : 0 < M) {Q : Matrix ι (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) (B : Matrix (Fin N) ι ℝ) :
    (1 / 2 : ℝ) * ‖E - B * Q‖ ^ 2 =
      (1 / 2 : ℝ) * ‖E‖ ^ 2 - (B * Q * Eᵀ).trace + ((M : ℝ) / 2) * ‖B‖ ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hQQt : Q * Qᵀ = (M : ℝ) • (1 : Matrix ι ι ℝ) := by
    have h1 := congr_arg ((M : ℝ) • ·) ((isEmpiricalOrthonormalFeatures_iff M Q).mp hQ)
    rwa [smul_smul, mul_one_div_cancel hMne, one_smul] at h1
  have hinner : ⟪E, B * Q⟫_ℝ = (B * Q * Eᵀ).trace := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hBQ_sq : ‖B * Q‖ ^ 2 = (M : ℝ) * ‖B‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have htr1 : ⟪B * Q, B * Q⟫_ℝ = ((B * Q)ᵀ * (B * Q)).trace := by
      simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ) (B * Q) (B * Q)
    have htr2 : ⟪B, B⟫_ℝ = (Bᵀ * B).trace := by
      simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ) B B
    rw [htr1, htr2, Matrix.transpose_mul, Matrix.trace_mul_comm (Qᵀ * Bᵀ) (B * Q),
      ← Matrix.mul_assoc (B * Q) Qᵀ Bᵀ, Matrix.mul_assoc B Q Qᵀ, hQQt,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm B Bᵀ]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm E (B * Q), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hinner, hBQ_sq]
  ring

/-- Exact completing-the-square decomposition of the reconstruction objective around
`B̄ = (1 / M) E Qᵀ`. -/
theorem frobenius_obj_complete_square (hM : 0 < M) {Q : Matrix ι (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) (B : Matrix (Fin N) ι ℝ) :
    (1 / 2 : ℝ) * ‖E - B * Q‖ ^ 2 =
      (1 / 2 : ℝ) * ‖E - optimalCoeffs M E Q * Q‖ ^ 2 +
        ((M : ℝ) / 2) * ‖B - optimalCoeffs M E Q‖ ^ 2 := by
  let Bbar := optimalCoeffs M E Q
  have hBbar_eq : (M : ℝ) • Bbar = E * Qᵀ :=
    sub_eq_zero.mp ((stationary_eq_iff_optimalCoeffs hM E Q Bbar).mpr rfl)
  have hBbar_tr : (Bbar * Q * Eᵀ).trace = (M : ℝ) * ‖Bbar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have htr : ⟪Bbar, Bbar⟫_ℝ = (Bbarᵀ * Bbar).trace := by
      simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ) Bbar Bbar
    rw [htr]
    calc (Bbar * Q * Eᵀ).trace
        = ((Bbar * Q * Eᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (E * Qᵀ * Bbarᵀ).trace := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((M : ℝ) • Bbar * Bbarᵀ).trace := by rw [← hBbar_eq]
      _ = (M : ℝ) * (Bbar * Bbarᵀ).trace := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (M : ℝ) * (Bbarᵀ * Bbar).trace := by rw [Matrix.trace_mul_comm]
  have hB_tr : (B * Q * Eᵀ).trace = (M : ℝ) * ⟪B, Bbar⟫_ℝ := by
    have htr : ⟪B, Bbar⟫_ℝ = (Bᵀ * Bbar).trace := by
      simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ) B Bbar
    rw [htr]
    calc (B * Q * Eᵀ).trace
        = ((B * Q * Eᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (E * Qᵀ * Bᵀ).trace := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((M : ℝ) • Bbar * Bᵀ).trace := by rw [← hBbar_eq]
      _ = (M : ℝ) * (Bbar * Bᵀ).trace := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (M : ℝ) * (Bᵀ * Bbar).trace := by rw [Matrix.trace_mul_comm]
  have hdiff_sq : ‖B - Bbar‖ ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, Bbar⟫_ℝ + ‖Bbar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm Bbar B, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [frobenius_obj_expansion hM hQ E B, frobenius_obj_expansion hM hQ E Bbar,
    hBbar_tr, hB_tr, hdiff_sq]
  ring

/-- Global optimality of `B̄ = (1 / M) E Qᵀ` for the orthogonal polynomial manifold least-squares
problem. -/
theorem optimalCoeffs_obj_le (hM : 0 < M) {Q : Matrix ι (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) (B : Matrix (Fin N) ι ℝ) :
    (1 / 2 : ℝ) * ‖E - optimalCoeffs M E Q * Q‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖E - B * Q‖ ^ 2 := by
  rw [frobenius_obj_complete_square hM hQ E B]
  have hnonneg : 0 ≤ ((M : ℝ) / 2) * ‖B - optimalCoeffs M E Q‖ ^ 2 := by positivity
  linarith

/-- Strict uniqueness of `B̄ = (1 / M) E Qᵀ` as the global minimizer when `M > 0`. -/
theorem optimalCoeffs_unique_minimizer (hM : 0 < M) {Q : Matrix ι (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) (B : Matrix (Fin N) ι ℝ) :
    (1 / 2 : ℝ) * ‖E - B * Q‖ ^ 2 = (1 / 2 : ℝ) * ‖E - optimalCoeffs M E Q * Q‖ ^ 2 ↔
      B = optimalCoeffs M E Q := by
  rw [frobenius_obj_complete_square hM hQ E B]
  have hMpos : (0 : ℝ) < (M : ℝ) / 2 := by positivity
  constructor
  · intro h
    have h0 : ((M : ℝ) / 2) * ‖B - optimalCoeffs M E Q‖ ^ 2 = 0 := by linarith
    have hnorm : ‖B - optimalCoeffs M E Q‖ = 0 := by
      have hsq : ‖B - optimalCoeffs M E Q‖ ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt hMpos)
      exact sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    simp

/-- Closed-form optimal residual `(1/2) ‖E‖_F^2 - (1 / (2M)) ‖E Qᵀ‖_F^2` at `B̄ = (1/M) E Qᵀ`. -/
theorem optimalCoeffs_obj_eq (hM : 0 < M) {Q : Matrix ι (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q) (E : Matrix (Fin N) (Fin M) ℝ) :
    (1 / 2 : ℝ) * ‖E - optimalCoeffs M E Q * Q‖ ^ 2 =
      (1 / 2 : ℝ) * ‖E‖ ^ 2 - (1 / (2 * (M : ℝ))) * ‖E * Qᵀ‖ ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hself := frobenius_obj_complete_square hM hQ E 0
  rw [Matrix.zero_mul, sub_zero, zero_sub, norm_neg] at hself
  have hnorm : ‖optimalCoeffs M E Q‖ ^ 2 = (1 / (M : ℝ) ^ 2) * ‖E * Qᵀ‖ ^ 2 := by
    simp only [optimalCoeffs_def, norm_smul, Real.norm_eq_abs, abs_div, abs_one, Nat.abs_cast]
    ring
  rw [hnorm] at hself
  have hcancel : ((M : ℝ) / 2) * ((1 / (M : ℝ) ^ 2) * ‖E * Qᵀ‖ ^ 2) =
      (1 / (2 * (M : ℝ))) * ‖E * Qᵀ‖ ^ 2 := by
    field_simp
  linarith

/-- Additive feature-importance decomposition of the optimal reconstruction error:
`(1/2) ‖E - B̄ Q‖_F^2 = (1/2) ‖E‖_F^2 - ∑_{k=1}^m a_k(B̄)`. -/
theorem optimalCoeffs_obj_eq_sub_sum_featureImportance (hM : 0 < M)
    {Q : Matrix ι (Fin M) ℝ} (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) :
    (1 / 2 : ℝ) * ‖E - optimalCoeffs M E Q * Q‖ ^ 2 =
      (1 / 2 : ℝ) * ‖E‖ ^ 2 - ∑ k : ι, featureImportance M (optimalCoeffs M E Q) k := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [optimalCoeffs_obj_eq hM hQ E, ← half_mul_frobenius_sq_eq_sum_featureImportance]
  have hnorm : ‖optimalCoeffs M E Q‖ ^ 2 = (1 / (M : ℝ) ^ 2) * ‖E * Qᵀ‖ ^ 2 := by
    simp only [optimalCoeffs_def, norm_smul, Real.norm_eq_abs, abs_div, abs_one, Nat.abs_cast]
    ring
  rw [hnorm]
  field_simp

end LeastSquares

/-! ### 3. Active feature subset restriction and encoder-column orthogonality -/

section FeatureSelection

variable {N n M m : ℕ}

/-- Restricting empirically orthonormal features `Q` to any row subset `A` preserves
`(1 / M) Q_A Q_Aᵀ = I_{|A|}`. -/
theorem isEmpiricalOrthonormalFeatures_restrictFeatures {Q : Matrix (Fin m) (Fin M) ℝ}
    (hQ : IsEmpiricalOrthonormalFeatures M Q) (A : Finset (Fin m)) :
    IsEmpiricalOrthonormalFeatures M (restrictFeatures Q A) := by
  ext ⟨k, hk⟩ ⟨k', hk'⟩
  have hkk := congr_fun (congr_fun ((isEmpiricalOrthonormalFeatures_iff M Q).mp hQ) k) k'
  simpa [isEmpiricalOrthonormalFeatures_iff, restrictFeatures_def, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply] using hkk

/-- Because the rows of `Q` are empirically orthogonal, the optimal coefficient matrix on any
active subset `A` equals the column submatrix `B̄_A` of the full optimal coefficient matrix `B̄`. -/
theorem optimalCoeffs_restrictFeatures_eq (M : ℕ) (E : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix (Fin m) (Fin M) ℝ) (A : Finset (Fin m)) :
    optimalCoeffs M E (restrictFeatures Q A) = restrictCoeffs (optimalCoeffs M E Q) A := by
  ext i ⟨k, hk⟩
  simp [optimalCoeffs_def, restrictFeatures_def, restrictCoeffs_def, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply]

/-- Optimality of the column-restricted lifting `B̄_A` among all `N × |A|` coefficient matrices
on the restricted feature set `Q_A`. -/
theorem optimalCoeffs_restrictFeatures_obj_le (hM : 0 < M)
    {Q : Matrix (Fin m) (Fin M) ℝ} (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) (A : Finset (Fin m)) (B_A : Matrix (Fin N) A ℝ) :
    (1 / 2 : ℝ) * ‖E - restrictCoeffs (optimalCoeffs M E Q) A * restrictFeatures Q A‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖E - B_A * restrictFeatures Q A‖ ^ 2 := by
  rw [← optimalCoeffs_restrictFeatures_eq]
  exact optimalCoeffs_obj_le hM (isEmpiricalOrthonormalFeatures_restrictFeatures hQ A) E B_A

/-- Reconstruction objective when retaining only features in an active set `A`:
`(1/2) ‖E - B̄_A Q_A‖_F^2 = (1/2) ‖E‖_F^2 - ∑_{k ∈ A} a_k(B̄)`. -/
theorem restricted_obj_eq_sub_sum_featureImportance (hM : 0 < M)
    {Q : Matrix (Fin m) (Fin M) ℝ} (hQ : IsEmpiricalOrthonormalFeatures M Q)
    (E : Matrix (Fin N) (Fin M) ℝ) (A : Finset (Fin m)) :
    (1 / 2 : ℝ) * ‖E - restrictCoeffs (optimalCoeffs M E Q) A * restrictFeatures Q A‖ ^ 2 =
      (1 / 2 : ℝ) * ‖E‖ ^ 2 - ∑ k ∈ A, featureImportance M (optimalCoeffs M E Q) k := by
  rw [← optimalCoeffs_restrictFeatures_eq,
    optimalCoeffs_obj_eq_sub_sum_featureImportance hM
      (isEmpiricalOrthonormalFeatures_restrictFeatures hQ A) E]
  congr 1
  rw [← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
  simp [featureImportance_def, restrictFeatures_def, colVec, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply]

/-- The linear projection residual `E = S - V Vᵀ S` associated with an encoder basis `V`. -/
def projectionResidual (V : Matrix (Fin N) (Fin n) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  S - V * (Vᵀ * S)

theorem projectionResidual_def (V : Matrix (Fin N) (Fin n) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    projectionResidual V S = S - V * (Vᵀ * S) := by
  rfl

/-- When `V` has orthonormal columns (`Vᵀ * V = 1`), the projection residual `E = S - V Vᵀ S`
satisfies `Vᵀ * E = 0`. -/
theorem transpose_mul_projectionResidual_eq_zero {V : Matrix (Fin N) (Fin n) ℝ}
    (hV : V.IsOrthonormalCols) (S : Matrix (Fin N) (Fin M) ℝ) :
    Vᵀ * projectionResidual V S = 0 := by
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  rw [projectionResidual_def, Matrix.mul_sub, ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul,
    sub_self]

/-- Whenever `Vᵀ * E = 0`, the optimal nonlinear coefficient matrix `B̄ = (1 / M) E Qᵀ` satisfies
`Vᵀ * B̄ = 0`, so every column of `B̄` is orthogonal to every column of `V`. -/
theorem transpose_mul_optimalCoeffs_eq_zero {ι : Type*}
    (M : ℕ) {V : Matrix (Fin N) (Fin n) ℝ}
    {E : Matrix (Fin N) (Fin M) ℝ} (hVE : Vᵀ * E = 0)
    (Q : Matrix ι (Fin M) ℝ) :
    Vᵀ * optimalCoeffs M E Q = 0 := by
  rw [optimalCoeffs_def, Matrix.mul_smul, ← Matrix.mul_assoc, hVE, Matrix.zero_mul, smul_zero]

/-- End-to-end encoder-column orthogonality: when `V` has orthonormal columns, the optimal
nonlinear coefficient matrix `B̄ = (1 / M) (S - V Vᵀ S) Qᵀ` satisfies `Vᵀ * B̄ = 0`. -/
theorem transpose_mul_optimalCoeffs_projectionResidual_eq_zero {ι : Type*}
    (M : ℕ) {V : Matrix (Fin N) (Fin n) ℝ} (hV : V.IsOrthonormalCols)
    (S : Matrix (Fin N) (Fin M) ℝ) (Q : Matrix ι (Fin M) ℝ) :
    Vᵀ * optimalCoeffs M (projectionResidual V S) Q = 0 :=
  transpose_mul_optimalCoeffs_eq_zero M (transpose_mul_projectionResidual_eq_zero hV S) Q

end FeatureSelection

end Papers.arxiv_2610_33784
