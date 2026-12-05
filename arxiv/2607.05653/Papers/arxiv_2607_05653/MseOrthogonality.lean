module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanie Schreiber, Tyrus Berry, Zeeshan
   Ahmed, "Orthogonal Dendritic Intrinsic Networks: An Architecture for Significance-Ordered,
   Orthogonal Latent Spaces", arXiv:2607.05653 (v1), https://arxiv.org/abs/2607.05653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05653.ProjectorEquivalence
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Plain MSE Reconstruction with Latent Orthogonality Regularization

Formalizes the linear baseline combining plain MSE reconstruction with the latent-correlation
orthogonality penalty (`mseOrthLoss X W = mseLoss X W + orthPenalty (X * W)`) in
`arXiv:2607.05653v1`:
1. Algebraic closure of signed permutation matrices (`IsSignedPermMatrix`) under transposition
   and multiplication, equivalence with nonnegative `{0, 1}` permutation matrices
   (`Matrix.IsPermutationMatrix`), and column/quadratic-form actions.
2. Right-orthogonal invariance of `mseLoss`, spectral diagonalization rotation annihilating
   `orthPenalty (X * (W * Q))`, global minimum `‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2`
   of `mseOrthLoss`, and orthogonal-projector / column-orthonormality properties under
   `k ≤ X.rank`.
3. Characterization of orthogonal matrices conjugating a diagonal matrix with distinct entries
   to a diagonal matrix as signed permutation matrices.
4. Complete characterization of global minimizers of `mseOrthLoss X` as `W = V_{[k]} * A` for
   signed permutation matrices `A` under distinct positive top-`k` singular values and a
   boundary singular-value gap at `k`.

## Main declarations

* `IsSignedPermMatrix.transpose`, `IsSignedPermMatrix.mul`,
  `isPermutationMatrix_iff_isSignedPermMatrix_and_nonneg`, `mul_permMatrix_mul_diagonal_apply`,
  `signedPerm_transpose_mul_diagonal_mul`: signed permutation algebra.
* `mseLoss_mul_orthogonal`, `exists_orthogonal_mseLoss_eq_and_orthPenalty_eq_zero`,
  `mseOrthLoss_minimizer_iff_mseLoss_minimizer_and_orthPenalty_eq_zero`: spectral decoupling.
* `mseOrthLoss_ge_tail_sum_sq_singularValues`, `mseOrthLoss_prefixCols_mul_signedPerm`,
  `isLeast_mseOrthLoss`, `mseOrthLoss_minimizer_isProjector_and_isOrthonormalCols`: global
  minimum and orthogonal-projector theorem.
* `exists_signedPerm_of_orthogonal_conj_diagonal`,
  `isSignedPermMatrix_of_orthogonal_conj_diagonal`: orthogonal conjugation of diagonal matrices.
* `mseOrthLoss_eq_min_iff_exists_signedPerm`,
  `mseOrthLoss_eq_tail_sum_sq_iff_exists_signedPerm`,
  `mseOrthLoss_eq_min_iff_of_distinct_pos_singularValues`: minimizer characterizations.

## Source correspondence

* `ODIN_JMLR.tex` (`arXiv:2607.05653v1`), Table 1 (lines
  714–726) and Appendix B.1 (`\label{subsec:no_dend}`, lines 729–789): Lemma
  `\label{lem:projection_orth}` (lines 741–763), Lemma `\label{lem:diagonals}` (lines 766–777),
  and the Appendix B.1 Theorem (lines 780–788).

## Formalization notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for `k ≤ X.rank` in
Lemma 10, signed permutations (`±1`) in Lemma 11 and Theorem 12, the optimal value
`‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2`, and the gap `s_k > s_{k+1}` when `1 ≤ k < n`.
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Signed Permutation Matrix Algebra -/

section SignedPermutations

private lemma permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    (σ.permMatrix ℝ) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_mul_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ε : ι → ℝ) (i j : ι) :
    (σ.permMatrix ℝ * Matrix.diagonal ε) i j = if σ i = j then ε j else 0 := by
  rw [Matrix.mul_diagonal, permMatrix_apply]
  split_ifs <;> simp

/-- The identity matrix is a sign-diagonal matrix. -/
theorem isSignDiagonal_one {ι : Type*} [DecidableEq ι] :
    IsSignDiagonal (1 : Matrix ι ι ℝ) :=
  (isSignDiagonal_iff _).mpr ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, Matrix.diagonal_one.symm⟩

/-- The identity matrix is a signed permutation matrix. -/
theorem isSignedPermMatrix_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsSignedPermMatrix (1 : Matrix ι ι ℝ) :=
  isSignDiagonal_one.isSignedPermMatrix

/-- The transpose of a signed permutation matrix is a signed permutation matrix. -/
theorem IsSignedPermMatrix.transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsSignedPermMatrix A) :
    IsSignedPermMatrix Aᵀ := by
  rw [isSignedPermMatrix_iff] at hA ⊢
  rcases hA with ⟨σ, ε, hε, rfl⟩
  refine ⟨σ⁻¹, fun j ↦ ε (σ j), fun j ↦ hε (σ j), ?_⟩
  ext i j
  rw [Matrix.transpose_apply, permMatrix_mul_diagonal_apply, permMatrix_mul_diagonal_apply]
  by_cases h : σ j = i
  · subst h; simp
  · have h' : σ.symm i ≠ j := fun heq ↦ h (by simp [← heq])
    simp [h, h']

/-- The product of two signed permutation matrices is a signed permutation matrix. -/
theorem IsSignedPermMatrix.mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsSignedPermMatrix A) (hB : IsSignedPermMatrix B) :
    IsSignedPermMatrix (A * B) := by
  rw [isSignedPermMatrix_iff] at hA hB ⊢
  rcases hA with ⟨σ₁, ε₁, hε₁, rfl⟩
  rcases hB with ⟨σ₂, ε₂, hε₂, rfl⟩
  refine ⟨σ₁.trans σ₂, fun j ↦ ε₁ (σ₂⁻¹ j) * ε₂ j, ?_, ?_⟩
  · intro j; dsimp only
    rcases hε₁ (σ₂⁻¹ j) with h1 | h1 <;> rcases hε₂ j with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · ext i j
    rw [Matrix.mul_apply, permMatrix_mul_diagonal_apply, Finset.sum_eq_single (σ₁ i)]
    · rw [permMatrix_mul_diagonal_apply, permMatrix_mul_diagonal_apply]; simp only [↓reduceIte]
      by_cases h : σ₂ (σ₁ i) = j
      · have htr : (σ₁.trans σ₂) i = j := h
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd htr hn), show σ₁ i = σ₂⁻¹ j by simp [← h]]
      · have htr : (σ₁.trans σ₂) i ≠ j := h
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn htr), mul_zero]
    · intro k _ hk; rw [permMatrix_mul_diagonal_apply]; simp [Ne.symm hk]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- A matrix over `ℝ` is a `{0, 1}` permutation matrix if and only if it is an entrywise
nonnegative signed permutation matrix. -/
theorem isPermutationMatrix_iff_isSignedPermMatrix_and_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.IsPermutationMatrix A ↔ IsSignedPermMatrix A ∧ ∀ i j, 0 ≤ A i j := by
  constructor
  · intro hA
    refine ⟨isSignedPermMatrix_of_isPermutationMatrix hA, ?_⟩
    rcases (Matrix.isPermutationMatrix_def A).mp hA with ⟨σ, rfl⟩
    intro i j; rw [permMatrix_apply]; split_ifs <;> norm_num
  · rintro ⟨hA, hnonneg⟩
    rcases (isSignedPermMatrix_iff A).mp hA with ⟨σ, ε, hε, rfl⟩
    have hε_one : ε = fun _ ↦ 1 := by
      ext j
      have hge := hnonneg (σ⁻¹ j) j
      have hσ : σ (σ⁻¹ j) = j := by simp
      rw [permMatrix_mul_diagonal_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hσ hn)] at hge
      exact (hε j).elim id fun hm1 ↦ by linarith
    rw [hε_one, Matrix.diagonal_one, Matrix.mul_one]
    exact (Matrix.isPermutationMatrix_def (σ.permMatrix ℝ)).mpr ⟨σ, rfl⟩

/-- Right-multiplying `M` by a signed permutation matrix `σ.permMatrix ℝ * Matrix.diagonal ε`
permutes column `j` from column `σ⁻¹ j` and scales it by the sign `ε j`. -/
theorem mul_permMatrix_mul_diagonal_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (σ : Equiv.Perm ι) (ε : ι → ℝ) (r : κ) (j : ι) :
    (M * (σ.permMatrix ℝ * Matrix.diagonal ε)) r j = ε j * M r (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · rw [permMatrix_mul_diagonal_apply]; simp [mul_comm]
  · intro i _ hi; rw [permMatrix_mul_diagonal_apply]
    simp [show σ i ≠ j from fun h ↦ hi (by simp [← h])]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Conjugating `Matrix.diagonal d` by a signed permutation matrix
`σ.permMatrix ℝ * Matrix.diagonal ε` permutes the diagonal entries to `fun j ↦ d (σ⁻¹ j)`. -/
theorem signedPerm_transpose_mul_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (σ : Equiv.Perm ι) {ε : ι → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (σ.permMatrix ℝ * Matrix.diagonal ε)ᵀ * Matrix.diagonal d *
        (σ.permMatrix ℝ * Matrix.diagonal ε) =
      Matrix.diagonal (fun j ↦ d (σ⁻¹ j)) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_diagonal, permMatrix_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single (σ⁻¹ a)]
    · have hσ : σ (σ⁻¹ a) = a := by simp
      have hsq : ε a * ε a = 1 := by rcases hε a with h | h <;> simp [h]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hσ hn), one_mul]
      calc
        ε a * d (σ⁻¹ a) * ε a = d (σ⁻¹ a) * (ε a * ε a) := by ring
        _ = d (σ⁻¹ a) := by rw [hsq, mul_one]
    · intro i _ hi
      have hne : σ i ≠ a := fun h ↦ hi (by simp [← h])
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : σ i = a
    · simp [hia, hab]
    · simp [hia]

end SignedPermutations

/-! ### 2. Orthogonal Rotation, Spectral Decoupling, and Orthogonal-Projector Property -/

section ProjectionOrth

/-- Right-multiplying `W` by an orthogonal matrix `Q ∈ O(k)` leaves `mseLoss X W` invariant. -/
theorem mseLoss_mul_orthogonal {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    mseLoss X (W * Q) = mseLoss X W := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hQ
  have hproj : (W * Q) * (W * Q)ᵀ = W * Wᵀ := by
    calc
      (W * Q) * (W * Q)ᵀ = W * (Q * Qᵀ) * Wᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hQQ, Matrix.mul_one]
  rw [mseLoss_def, mseLoss_def, hproj]

/-- For every data matrix `X` and weight matrix `W`, there exists an orthogonal rotation
`Q ∈ O(k)` diagonalizing `(X * W)ᵀ * (X * W)` such that `mseLoss X (W * Q) = mseLoss X W` and
`orthPenalty (X * (W * Q)) = 0`. -/
theorem exists_orthogonal_mseLoss_eq_and_orthPenalty_eq_zero {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin k) ℝ,
      mseLoss X (W * Q) = mseLoss X W ∧ orthPenalty (X * (W * Q)) = 0 := by
  let B : Matrix (Fin k) (Fin k) ℝ := (X * W)ᵀ * (X * W)
  have hSymm : B.IsSymm := by rw [Matrix.IsSymm]; simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
  have hHerm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let Q : Matrix (Fin k) (Fin k) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let d : Fin k → ℝ := hHerm.eigenvalues
  have hQmem : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ := hHerm.eigenvectorUnitary.2
  have hB_eq : B = Q * Matrix.diagonal d * Qᵀ := by
    simpa only [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hHerm.spectral_theorem
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQmem
  have hdiag : (X * (W * Q))ᵀ * (X * (W * Q)) = Matrix.diagonal d := by
    calc
      (X * (W * Q))ᵀ * (X * (W * Q)) = Qᵀ * B * Q := by
        simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by rw [hB_eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  refine ⟨Q, hQmem, mseLoss_mul_orthogonal X W hQmem, ?_⟩
  rw [orthPenalty_eq_zero_iff, hdiag]
  exact fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij

/-- Spectral decoupling equivalence: `W` globally minimizes `mseOrthLoss X` if and only if `W`
globally minimizes `mseLoss X` and simultaneously achieves `orthPenalty (X * W) = 0`. -/
theorem mseOrthLoss_minimizer_iff_mseLoss_minimizer_and_orthPenalty_eq_zero {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ↔
      (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') ∧
        orthPenalty (X * W) = 0 := by
  constructor
  · intro hmin
    have hbound : ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        mseLoss X W + orthPenalty (X * W) ≤ mseLoss X W' := fun W' ↦ by
      obtain ⟨Q, _, hmseQ, horthQ⟩ := exists_orthogonal_mseLoss_eq_and_orthPenalty_eq_zero X W'
      have hle := hmin (W' * Q)
      rwa [mseOrthLoss_def, mseOrthLoss_def, hmseQ, horthQ, add_zero] at hle
    have hnn := orthPenalty_nonneg (X * W)
    exact ⟨fun W' ↦ by linarith [hbound W'], by linarith [hbound W]⟩
  · rintro ⟨hmin_mse, horth⟩ W'
    rw [mseOrthLoss_def, mseOrthLoss_def, horth, add_zero]
    exact (hmin_mse W').trans (le_add_of_nonneg_right (orthPenalty_nonneg (X * W')))

/-- Universal lower bound on `mseOrthLoss`: for every `X` and `W`,
`‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 ≤ mseOrthLoss X W`. -/
theorem mseOrthLoss_ge_tail_sum_sq_singularValues {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 ≤ mseOrthLoss X W := by
  rw [mseOrthLoss_def]
  linarith [mseLoss_ge_tail_sum_sq_singularValues X W, orthPenalty_nonneg (X * W)]

/-- Latent Gram matrix of the leading `k` right singular vectors: for `hk : k ≤ n` and any full
SVD `D.IsFullSVD X`, `(X * prefixCols D.V hk)ᵀ * (X * prefixCols D.V hk)` is the diagonal matrix
of the top `k` squared singular values. -/
theorem gram_mul_prefixCols_eq_diagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X) :
    (X * prefixCols D.V hk)ᵀ * (X * prefixCols D.V hk) =
      Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) := by
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hDV : D.Vᵀ * prefixCols D.V hk = truncEye n k := by
    rw [prefixCols_eq_mul_truncEye D.V hk, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem, Matrix.one_mul]
  have hDV_t : (prefixCols D.V hk)ᵀ * D.V = (truncEye n k)ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hDV
  have hcomm : Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * truncEye n k =
      truncEye n k * Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, truncEye_apply]
    split_ifs with hij <;> simp [hij]
  have htrunc_id : (truncEye n k)ᵀ * truncEye n k = 1 := by
    rw [transpose_truncEye_mul_truncEye hk]; ext a b; simp [Matrix.one_apply, Fin.ext_iff]
  calc
    (X * prefixCols D.V hk)ᵀ * (X * prefixCols D.V hk)
        = (prefixCols D.V hk)ᵀ * (Xᵀ * X) * prefixCols D.V hk := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((prefixCols D.V hk)ᵀ * D.V) *
          Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) *
          (D.Vᵀ * prefixCols D.V hk) := by
          rw [fullSVD_transpose_mul_self_eq hD]; simp only [Matrix.mul_assoc]
    _ = ((truncEye n k)ᵀ * truncEye n k) *
          Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) := by
          rw [hDV_t, hDV, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) := by
          rw [htrunc_id, Matrix.one_mul]

/-- Evaluating at `W = prefixCols D.V hk * A` for any signed permutation matrix `A` yields zero
orthogonality penalty and attains the global minimum value
`‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2` of `mseOrthLoss X`. -/
theorem mseOrthLoss_prefixCols_mul_signedPerm {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsSignedPermMatrix A) :
    orthPenalty (X * (prefixCols D.V hk * A)) = 0 ∧
      mseOrthLoss X (prefixCols D.V hk * A) =
        ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 := by
  have hmse := mseLoss_prefixCols_mul_orthogonal hk hD hA.mem_orthogonalGroup
  have horth : orthPenalty (X * (prefixCols D.V hk * A)) = 0 := by
    rcases (isSignedPermMatrix_iff A).mp hA with ⟨σ, ε, hε, rfl⟩
    let B : Matrix (Fin k) (Fin k) ℝ := σ.permMatrix ℝ * Matrix.diagonal ε
    have hgram : (X * (prefixCols D.V hk * B))ᵀ * (X * (prefixCols D.V hk * B)) =
        Matrix.diagonal (fun j : Fin k ↦ X.singularValue (σ⁻¹ j) ^ 2) := by
      calc
        (X * (prefixCols D.V hk * B))ᵀ * (X * (prefixCols D.V hk * B))
            = Bᵀ * ((X * prefixCols D.V hk)ᵀ * (X * prefixCols D.V hk)) * B := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j : Fin k ↦ X.singularValue (σ⁻¹ j) ^ 2) := by
              rw [gram_mul_prefixCols_eq_diagonal hk hD,
                signedPerm_transpose_mul_diagonal_mul _ σ hε]
    rw [orthPenalty_eq_zero_iff]
    change ∀ i j : Fin k, i ≠ j →
      ((X * (prefixCols D.V hk * B))ᵀ * (X * (prefixCols D.V hk * B))) i j = 0
    rw [hgram]
    exact fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij
  refine ⟨horth, ?_⟩
  rw [mseOrthLoss_def, hmse, horth, add_zero]

/-- Global minimum of `mseOrthLoss X` over `Matrix (Fin n) (Fin k) ℝ` (for `k ≤ n`). -/
theorem isLeast_mseOrthLoss {N n k : ℕ} (hk : k ≤ n) (X : Matrix (Fin N) (Fin n) ℝ) :
    IsLeast (Set.range (mseOrthLoss X : Matrix (Fin n) (Fin k) ℝ → ℝ))
      (‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  refine ⟨⟨prefixCols D.V hk * 1,
    (mseOrthLoss_prefixCols_mul_signedPerm hk hD isSignedPermMatrix_one).2⟩, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact mseOrthLoss_ge_tail_sum_sq_singularValues X W

/-- Under `k ≤ X.rank`, every global minimizer `W` of `mseOrthLoss X` simultaneously minimizes
`mseLoss X` and has `orthPenalty (X * W) = 0`; consequently `W * Wᵀ` acts as the orthogonal
projector onto `LinearMap.range W.toEuclideanLin`, `W.rank = k`, and `W.IsOrthonormalCols`. -/
theorem mseOrthLoss_minimizer_isProjector_and_isOrthonormalCols {N n k : ℕ}
    {X : Matrix (Fin N) (Fin n) ℝ} (hrank : k ≤ X.rank)
    {W : Matrix (Fin n) (Fin k) ℝ}
    (hmin : ∀ W' : Matrix (Fin n) (Fin k) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseLoss X W ≤ mseLoss X W') ∧
      orthPenalty (X * W) = 0 ∧
      LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin =
        (LinearMap.range W.toEuclideanLin).starProjection ∧
      W.rank = k ∧ W.IsOrthonormalCols := by
  obtain ⟨hmin_mse, horth⟩ :=
    (mseOrthLoss_minimizer_iff_mseLoss_minimizer_and_orthPenalty_eq_zero X W).mp hmin
  obtain ⟨hproj, hrankW, horthCols⟩ :=
    mseLoss_minimizer_isProjector_and_isOrthonormalCols hrank hmin_mse
  exact ⟨hmin_mse, horth, hproj, hrankW, horthCols⟩

end ProjectionOrth

/-! ### 3. Orthogonal Conjugation Between Diagonal Matrices -/

section OrthogonalConjDiagonal

/-- If `s : ι → ℝ` is injective (all diagonal entries of `Matrix.diagonal s` are distinct) and
`Q ∈ Matrix.orthogonalGroup ι ℝ` conjugates `Matrix.diagonal s` to `Matrix.diagonal d`, then `Q`
factors as a signed permutation matrix `σ.permMatrix ℝ * Matrix.diagonal ε` with `ε i ∈ {1, -1}`
and `d j = s (σ⁻¹ j)` for every `j`. -/
theorem exists_signedPerm_of_orthogonal_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s d : ι → ℝ} (hs : Function.Injective s)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hconj : Qᵀ * Matrix.diagonal s * Q = Matrix.diagonal d) :
    ∃ (σ : Equiv.Perm ι) (ε : ι → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
        Q = σ.permMatrix ℝ * Matrix.diagonal ε ∧ ∀ j, d j = s (σ⁻¹ j) := by
  classical
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hQ
  have hintertwine : Matrix.diagonal s * Q = Q * Matrix.diagonal d := by
    calc
      Matrix.diagonal s * Q = (Q * Qᵀ) * Matrix.diagonal s * Q := by rw [hQQt, Matrix.one_mul]
      _ = Q * (Qᵀ * Matrix.diagonal s * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d := by rw [hconj]
  have hentry : ∀ i j : ι, Q i j ≠ 0 → s i = d j := fun i j hne ↦ by
    have hij := congrFun (congrFun hintertwine i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsub : (s i - d j) * Q i j = 0 := by linear_combination hij
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
  have hcol_unique : ∀ {i₁ i₂ j : ι}, Q i₁ j ≠ 0 → Q i₂ j ≠ 0 → i₁ = i₂ :=
    fun h1 h2 ↦ hs ((hentry _ _ h1).trans (hentry _ _ h2).symm)
  have hcol_norm : ∀ j : ι, ∑ i : ι, Q i j ^ 2 = 1 := fun j ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using
      congrFun (congrFun hQtQ j) j
  have hrow_norm : ∀ i : ι, ∑ j : ι, Q i j ^ 2 = 1 := fun i ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using
      congrFun (congrFun hQQt i) i
  have hex_col : ∀ j : ι, ∃ i : ι, Q i j ≠ 0 := fun j ↦ by
    by_contra! hall
    have h0 : ∑ i : ι, Q i j ^ 2 = 0 := by simp [hall]
    linarith [hcol_norm j]
  let τ : ι → ι := fun j ↦ Classical.choose (hex_col j)
  have hτ_ne : ∀ j : ι, Q (τ j) j ≠ 0 := fun j ↦ Classical.choose_spec (hex_col j)
  have hQ_zero_of_ne : ∀ i j : ι, i ≠ τ j → Q i j = 0 := fun i j hne ↦ by
    by_contra hQij; exact hne (hcol_unique hQij (hτ_ne j))
  have hτ_surj : Function.Surjective τ := fun i ↦ by
    have hex_row : ∃ j : ι, Q i j ≠ 0 := by
      by_contra! hall
      have h0 : ∑ j : ι, Q i j ^ 2 = 0 := by simp [hall]
      linarith [hrow_norm i]
    obtain ⟨j, hj⟩ := hex_row
    exact ⟨j, (hcol_unique hj (hτ_ne j)).symm⟩
  let e : Equiv.Perm ι := Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hτ_surj)
  let σ : Equiv.Perm ι := e.symm
  let ε : ι → ℝ := fun j ↦ Q (τ j) j
  have hε_sign : ∀ j : ι, ε j = 1 ∨ ε j = -1 := fun j ↦ by
    have h1 := hcol_norm j
    rw [Finset.sum_eq_single (τ j)] at h1
    · exact sq_eq_one_iff.mp h1
    · intro i _ hi; simp [hQ_zero_of_ne i j hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hσ_inv : ∀ j : ι, σ⁻¹ j = τ j := fun _ ↦ rfl
  refine ⟨σ, ε, hε_sign, ?_, fun j ↦ (hentry (τ j) j (hτ_ne j)).symm.trans (by rw [hσ_inv])⟩
  ext i j
  rw [permMatrix_mul_diagonal_apply]
  by_cases hi : i = τ j
  · subst hi; have hσ : σ (τ j) = j := e.symm_apply_apply j; simp [hσ, ε]
  · have hσ : σ i ≠ j := fun h ↦ hi (by simpa [σ, e] using congrArg e h)
    simp [hσ, hQ_zero_of_ne i j hi]

/-- Any orthogonal matrix `Q ∈ O(ι)` conjugating a diagonal matrix `Matrix.diagonal s` with
distinct diagonal entries (`Function.Injective s`) into a diagonal matrix `Matrix.diagonal d` is
a signed permutation matrix (`IsSignedPermMatrix Q`). -/
theorem isSignedPermMatrix_of_orthogonal_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s d : ι → ℝ} (hs : Function.Injective s)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hconj : Qᵀ * Matrix.diagonal s * Q = Matrix.diagonal d) :
    IsSignedPermMatrix Q := by
  obtain ⟨σ, ε, hε, hQ_eq, _⟩ := exists_signedPerm_of_orthogonal_conj_diagonal hs hQ hconj
  exact (isSignedPermMatrix_iff Q).mpr ⟨σ, ε, hε, hQ_eq⟩

end OrthogonalConjDiagonal

/-! ### 4. Complete Characterization of Global Minimizers of `mseOrthLoss` -/

section MinimizerCharacterization

/-- Complete characterization of global minimizers of `mseOrthLoss X`: under `k ≤ n`, full SVD
`D.IsFullSVD X`, strictly decreasing positive top-`k` singular values, and the boundary
singular-value gap `X.singularValue k < X.singularValue (k - 1)` when `1 ≤ k < n`, a matrix `W`
globally minimizes `mseOrthLoss X` if and only if `W = prefixCols D.V hk * A` for some signed
permutation matrix `A`. -/
theorem mseOrthLoss_eq_min_iff_exists_signedPerm {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ↔
      ∃ A : Matrix (Fin k) (Fin k) ℝ, IsSignedPermMatrix A ∧ W = prefixCols D.V hk * A := by
  constructor
  · intro hmin
    have hrank : k ≤ X.rank := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Nat.zero_le _
      · have hlt := (Matrix.singularValue_pos_iff X (k - 1)).mp (hpos ⟨k - 1, by omega⟩)
        omega
    obtain ⟨hmin_mse, horth⟩ :=
      (mseOrthLoss_minimizer_iff_mseLoss_minimizer_and_orthPenalty_eq_zero X W).mp hmin
    obtain ⟨hW_orth, hW_max⟩ :=
      (mseLoss_minimizer_iff_pcaVariance_maximizer hrank W).mp hmin_mse
    have hvar : pcaVariance X W = ∑ i : Fin k, X.singularValue i ^ 2 := by
      refine le_antisymm (pcaVariance_le_sum_sq_singularValues X hW_orth) ?_
      obtain ⟨W₀, hW₀, hW₀_val⟩ := (isGreatest_pcaVariance_of_isOrthonormalCols hk X).1
      exact hW₀_val ▸ hW_max W₀ hW₀
    have hgap_disj :
        k = 0 ∨ k = n ∨ (1 ≤ k ∧ X.singularValue k < X.singularValue (k - 1)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Or.inl rfl
      · exact (eq_or_lt_of_le hk).elim (Or.inr ∘ Or.inl) fun hkn ↦
          Or.inr (Or.inr ⟨hkpos, hgap hkn hkpos⟩)
    obtain ⟨A, hA_orth, rfl⟩ :=
      (pcaVariance_eq_max_iff_exists_orthogonal hk hD hgap_disj).mp ⟨hW_orth, hvar⟩
    let G : Matrix (Fin k) (Fin k) ℝ :=
      (X * (prefixCols D.V hk * A))ᵀ * (X * (prefixCols D.V hk * A))
    have hG_off : ∀ i j : Fin k, i ≠ j → G i j = 0 :=
      (orthPenalty_eq_zero_iff (X * (prefixCols D.V hk * A))).mp horth
    have hG_diag : G = Matrix.diagonal (Matrix.diag G) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij]; exact hG_off i j hij
    have hG_conj : Aᵀ * Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) * A =
        Matrix.diagonal (Matrix.diag G) := by
      rw [← hG_diag, ← gram_mul_prefixCols_eq_diagonal hk hD]
      simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]
    have hs_inj : Function.Injective (fun i : Fin k ↦ X.singularValue i ^ 2) := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd hij (pow_lt_pow_left₀ (hstrict i j hlt)
          (Matrix.singularValue_nonneg X j) two_ne_zero).ne'
      · exact heq
      · exact absurd hij (pow_lt_pow_left₀ (hstrict j i hgt)
          (Matrix.singularValue_nonneg X i) two_ne_zero).ne
    exact ⟨A, isSignedPermMatrix_of_orthogonal_conj_diagonal hs_inj hA_orth hG_conj, rfl⟩
  · rintro ⟨A, hA, rfl⟩ W'
    rw [(mseOrthLoss_prefixCols_mul_signedPerm hk hD hA).2]
    exact mseOrthLoss_ge_tail_sum_sq_singularValues X W'

/-- Optimal-value form of the `mseOrthLoss` minimizer characterization: under the same spectral
hypotheses, `mseOrthLoss X W = ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2` holds if and only
if `W = prefixCols D.V hk * A` for some signed permutation matrix `A`. -/
theorem mseOrthLoss_eq_tail_sum_sq_iff_exists_signedPerm {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    mseOrthLoss X W = ‖X‖ ^ 2 - ∑ i : Fin k, X.singularValue i ^ 2 ↔
      ∃ A : Matrix (Fin k) (Fin k) ℝ, IsSignedPermMatrix A ∧ W = prefixCols D.V hk * A := by
  rw [← mseOrthLoss_eq_min_iff_exists_signedPerm hk hD hstrict hpos hgap]
  have hval := (mseOrthLoss_prefixCols_mul_signedPerm hk hD isSignedPermMatrix_one).2
  exact ⟨fun heq W' ↦ heq ▸ mseOrthLoss_ge_tail_sum_sq_singularValues X W',
    fun hmin ↦ le_antisymm (hval ▸ hmin _) (mseOrthLoss_ge_tail_sum_sq_singularValues X W)⟩

/-- Specialization of `mseOrthLoss_eq_min_iff_exists_signedPerm` when all positive singular
values of `X` are pairwise distinct across `Fin n` and the top `k` singular values are strictly
positive. -/
theorem mseOrthLoss_eq_min_iff_of_distinct_pos_singularValues {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hdist : ∀ i j : Fin n, i < j → 0 < X.singularValue i →
      X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ↔
      ∃ A : Matrix (Fin k) (Fin k) ℝ, IsSignedPermMatrix A ∧ W = prefixCols D.V hk * A := by
  refine mseOrthLoss_eq_min_iff_exists_signedPerm hk hD ?_ hpos ?_
  · exact fun i j hij ↦ hdist (Fin.castLE hk i) (Fin.castLE hk j) hij (hpos i)
  · intro hkn hk1
    have hlt : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hkn⟩ := by simp only [Fin.lt_def]; omega
    exact hdist ⟨k - 1, by omega⟩ ⟨k, hkn⟩ hlt (hpos ⟨k - 1, by omega⟩)

end MinimizerCharacterization

end Papers.arxiv_2607_05653
