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

public import Papers.arxiv_2607_05653.Defs
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Standard PCA Variational Characterization and Lagrangian Stationarity

Formalizes the standard (unordered) PCA variational and Lagrangian results of
`arXiv:2607.05653v1`:
1. Symmetry and right-orthogonal transformation properties of the PCA Lagrangian
   (Appendix A.1 Lemma, lines 537–553).
2. Spectral diagonalization of `Xᵀ * X` via `Matrix.FullSVD`, Ky Fan trace maximization of
   `pcaVariance` over orthonormal-column matrices `Wᵀ * W = 1`, Lagrangian stationarity
   `Xᵀ * X * W = W * Λ`, and uniqueness up to right multiplication by `O(k)` under a spectral
   gap at `k` (Theorem `\label{PCA1}`, lines 189–191; Appendix A.1 Theorem, lines 556–574).

## Main declarations

* `pcaLagrangian_symmPart`, `pcaVariance_mul_orthogonal`, `pcaLagrangian_mul_orthogonal`,
  `pcaLagrangian_mul_orthogonal_of_isOrthonormalCols`: symmetry and orthogonal invariance.
* `fullSVD_transpose_mul_self_eq`, `frobenius_norm_sq_eq_sum_sq_singularValues`: SVD
  diagonalization of `Xᵀ * X` and squared Frobenius trace identity.
* `pcaVariance_le_sum_sq_singularValues`, `pcaVariance_prefixCols_mul_orthogonal`,
  `isGreatest_pcaVariance_of_isOrthonormalCols`: global maximum of `pcaVariance`.
* `pcaLagrangian_stationarity_eigenproblem`,
  `pcaLagrangian_stationarity_prefixCols_mul_orthogonal`,
  `pcaVariance_eq_max_iff_exists_orthogonal`: Lagrangian eigenproblem reduction, critical-point
  attainment, and complete characterization of standard PCA maximizers.

## Source correspondence

* `ODIN_JMLR.tex` (`arXiv:2607.05653v1`), lines 183–192
  (`\label{PCA1}`) and Appendix A.1 lines 528–575.

## Formalization notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for statement adjustments
regarding feasible-set restriction of Lagrangian orthogonal invariance (Lemma 5), unconstrained
unboundedness of the Lagrangian quadratic form (Theorem 6), and the spectral-gap requirement
`s_k > s_{k+1}` for subspace uniqueness when `1 ≤ k < n` (Theorem 1).
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. PCA Lagrangian Symmetries and Orthogonal Invariance (Appendix A.1) -/

section LagrangianSymmetries

/-- Appendix A.1 Lemma (symmetric part): only the symmetric part `(1 / 2) • (Λ + Λᵀ)` of the
Lagrange multiplier matrix `Λ` affects `pcaLagrangian X W Λ`. -/
theorem pcaLagrangian_symmPart {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ) :
    pcaLagrangian X W Λ = pcaLagrangian X W ((1 / 2 : ℝ) • (Λ + Λᵀ)) := by
  rw [pcaLagrangian_def, pcaLagrangian_def]
  set S : Matrix (Fin k) (Fin k) ℝ := Wᵀ * W - 1
  set Λs : Matrix (Fin k) (Fin k) ℝ := (1 / 2 : ℝ) • (Λ + Λᵀ)
  set Λa : Matrix (Fin k) (Fin k) ℝ := (1 / 2 : ℝ) • (Λ - Λᵀ)
  have hS : Sᵀ = S := by
    simp [S, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one]
  have hΛa : Λaᵀ = -Λa := by
    ext i j
    simp [Λa]
    ring
  have hdecomp : Λ = Λs + Λa := by
    ext i j
    simp [Λs, Λa]
    ring
  have htr : (Λa * S).trace = 0 := by
    have h1 : (Λa * S).trace = -(Λa * S).trace := by
      calc
        (Λa * S).trace = ((Λa * S)ᵀ).trace := (Matrix.trace_transpose (Λa * S)).symm
        _ = (Sᵀ * Λaᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (S * (-Λa)).trace := by rw [hS, hΛa]
        _ = -(S * Λa).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
        _ = -(Λa * S).trace := by rw [Matrix.trace_mul_comm]
    linarith
  rw [hdecomp, Matrix.add_mul, Matrix.trace_add, htr, add_zero]

/-- Right-multiplying `W` by an orthogonal matrix `Q` leaves `pcaVariance X W` invariant. -/
theorem pcaVariance_mul_orthogonal {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    pcaVariance X (W * Q) = pcaVariance X W := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hQ
  rw [pcaVariance_def, pcaVariance_def, Matrix.transpose_mul]
  calc
    (Qᵀ * Wᵀ * (Xᵀ * X) * (W * Q)).trace
        = (Qᵀ * ((Wᵀ * (Xᵀ * X) * W) * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Wᵀ * (Xᵀ * X) * W) * (Q * Qᵀ)).trace := by
          rw [Matrix.trace_mul_comm Qᵀ]
          simp only [Matrix.mul_assoc]
    _ = (Wᵀ * (Xᵀ * X) * W).trace := by rw [hQQ, Matrix.mul_one]

/-- Right-multiplying `W` by an orthogonal matrix `Q` transforms `pcaLagrangian X (W * Q) Λ` by
orthogonal conjugation of `Λ` to `Q * Λ * Qᵀ`. -/
theorem pcaLagrangian_mul_orthogonal {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    pcaLagrangian X (W * Q) Λ = pcaLagrangian X W (Q * Λ * Qᵀ) := by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQ
  rw [pcaLagrangian_def, pcaLagrangian_def]
  have hvar : ((W * Q)ᵀ * (Xᵀ * X) * (W * Q)).trace = (Wᵀ * (Xᵀ * X) * W).trace := by
    simpa only [pcaVariance_def] using pcaVariance_mul_orthogonal X W hQ
  have hpen : (Λ * ((W * Q)ᵀ * (W * Q) - 1)).trace = (Q * Λ * Qᵀ * (Wᵀ * W - 1)).trace := by
    have hsub : (W * Q)ᵀ * (W * Q) - 1 = Qᵀ * (Wᵀ * W - 1) * Q := by
      calc
        (W * Q)ᵀ * (W * Q) - 1 = Qᵀ * (Wᵀ * W) * Q - Qᵀ * 1 * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_one, hQQ]
        _ = Qᵀ * (Wᵀ * W - 1) * Q := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    calc
      (Λ * (Qᵀ * (Wᵀ * W - 1) * Q)).trace
          = ((Λ * Qᵀ * (Wᵀ * W - 1)) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (Λ * Qᵀ * (Wᵀ * W - 1))).trace := by
            rw [Matrix.trace_mul_comm _ Q]
      _ = (Q * Λ * Qᵀ * (Wᵀ * W - 1)).trace := by simp only [Matrix.mul_assoc]
  rw [hvar, hpen]

/-- Appendix A.1 Lemma (right-orthogonal invariance on the feasible set): when
`W.IsOrthonormalCols`, `W * Q` also has orthonormal columns and
`pcaLagrangian X (W * Q) Λ = pcaLagrangian X W Λ`. -/
theorem pcaLagrangian_mul_orthogonal_of_isOrthonormalCols {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ}
    (hW : W.IsOrthonormalCols) (Λ : Matrix (Fin k) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    (W * Q).IsOrthonormalCols ∧ pcaLagrangian X (W * Q) Λ = pcaLagrangian X W Λ := by
  have hQcols : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQ
  have hWQ : (W * Q).IsOrthonormalCols := hW.mul hQcols
  refine ⟨hWQ, ?_⟩
  rw [pcaLagrangian_eq_pcaVariance_of_isOrthonormalCols X hWQ Λ,
    pcaLagrangian_eq_pcaVariance_of_isOrthonormalCols X hW Λ,
    pcaVariance_mul_orthogonal X W hQ]

end LagrangianSymmetries

/-! ### 2. Spectral Decomposition of `Xᵀ * X` and Standard PCA Variance Maximization -/

section StandardPCA

private lemma isOrthonormalCols_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

private lemma transpose_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.transpose_transpose] using
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

/-- Singular-value diagonalization of `Xᵀ * X` from any full SVD `D.IsFullSVD X`. -/
theorem fullSVD_transpose_mul_self_eq {N n : ℕ} {D : Matrix.FullSVD N n}
    {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X) :
    Xᵀ * X = D.V * Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * D.Vᵀ := by
  obtain ⟨hU, _, _, _, hX⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  have hdiag : D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : i.1 < min N n
      · have hiN : i.1 < N := lt_of_lt_of_le hi (min_le_left N n)
        rw [Finset.sum_eq_single ⟨i.1, hiN⟩]
        · have hs : D.s ⟨i.1, hi⟩ = X.singularValue i := by
            simpa only [Matrix.singularValue_def] using hD.singularValues_eq ⟨i.1, hi⟩
          simp [Matrix.FullSVD.sigmaMatrix_apply, hs, sq]
        · intro r _ hne
          have hr : r.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hr]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hrank : X.rank ≤ i.1 := by
          have hr : X.rank ≤ min N n :=
            le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
              (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
          exact hr.trans (not_lt.mp hi)
        rw [Matrix.singularValue_eq_zero_of_rank_le hrank, zero_pow two_ne_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hri : r.1 ≠ i.1 := fun h ↦ hi (lt_min (h ▸ r.2) i.2)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hri]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r.1 = i.1
      · have hrj : r.1 ≠ j.1 := fun h ↦ hij (Fin.ext (hri.symm.trans h))
        rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply D r j,
          dite_eq_right_iff.mpr (fun h ↦ absurd h hrj), mul_zero]
      · rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply D r i,
          dite_eq_right_iff.mpr (fun h ↦ absurd h hri), zero_mul]
  calc
    Xᵀ * X = (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) := by
          rw [hX, Matrix.FullSVD.eval_def]
    _ = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
          rw [hUtU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * D.Vᵀ := by rw [hdiag]

/-- Squared Frobenius norm of `X` equals the sum of all `n` squared singular values
`X.singularValue i ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues {N n : ℕ} (X : Matrix (Fin N) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin n, X.singularValue i ^ 2 := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  have hF : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem
  rw [hF, fullSVD_transpose_mul_self_eq hD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- Algebraic expansion of `pcaVariance X W` in the right singular basis `D.V`:
`pcaVariance X W = ∑ i, X.singularValue i ^ 2 * ∑ j, (D.Vᵀ * W) i j ^ 2`. -/
theorem pcaVariance_eq_sum_singularValue_sq_mul {N n k : ℕ}
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    pcaVariance X W =
      ∑ i : Fin n, X.singularValue i ^ 2 * ∑ j : Fin k, (D.Vᵀ * W) i j ^ 2 := by
  let B : Matrix (Fin n) (Fin k) ℝ := D.Vᵀ * W
  have htr : pcaVariance X W =
      (Bᵀ * Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * B).trace := by
    rw [pcaVariance_def, fullSVD_transpose_mul_self_eq hD]
    congr 1
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∑ x : Fin n,
      (∑ j : Fin k, B i j * B x j) * (if x = i then X.singularValue x ^ 2 else 0) =
      (∑ j : Fin k, B i j * B i j) * X.singularValue i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hcol, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ (sq (B i j)).symm

/-- Each row of a matrix with orthonormal columns has squared Euclidean norm at most `1`. -/
theorem row_sum_sq_le_one_of_isOrthonormalCols {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    (hB : B.IsOrthonormalCols) (i : Fin n) :
    ∑ j : Fin k, B i j ^ 2 ≤ 1 := by
  obtain ⟨U_perp, _, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl hB
  have hii := congrFun (congrFun hsum i) i
  have hBB : (B * Bᵀ) i i = ∑ j : Fin k, B i j ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  have hUU : 0 ≤ (U_perp * U_perpᵀ) i i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.add_apply, Matrix.one_apply_eq, hBB] at hii
  linarith

private lemma pcaVariance_gap_identity {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    (∑ i : Fin k, X.singularValue i ^ 2) - pcaVariance X W =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
          X.singularValue i ^ 2 * (1 - ∑ j : Fin k, (D.Vᵀ * W) i j ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1),
          X.singularValue i ^ 2 * ∑ j : Fin k, (D.Vᵀ * W) i j ^ 2) := by
  let B : Matrix (Fin n) (Fin k) ℝ := D.Vᵀ * W
  let c : Fin n → ℝ := fun i ↦ ∑ j : Fin k, B i j ^ 2
  have hsplit : ∑ i : Fin n, X.singularValue i ^ 2 * c i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2 * c i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), X.singularValue i ^ 2 * c i) := by
    have hnot : Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k) := by
      ext i
      simp
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  have hhead :
      ∑ i : Fin k, X.singularValue i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2 := by
    symm
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (by simpa only using congrArg Fin.val h)
    · intro j _
      exact ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    · intro _ _
      rfl
  rw [pcaVariance_eq_sum_singularValue_sq_mul hD W]
  change (∑ i : Fin k, X.singularValue i ^ 2) - ∑ i : Fin n, X.singularValue i ^ 2 * c i =
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
        X.singularValue i ^ 2 * (1 - c i)) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), X.singularValue i ^ 2 * c i)
  rw [hhead, hsplit]
  have hsub :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2 * (1 - c i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2 * c i := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hsub]
  ring

/-- Ky Fan trace upper bound for PCA: for any matrix `W` with orthonormal columns,
`pcaVariance X W ≤ ∑ i : Fin k, X.singularValue i ^ 2`. -/
theorem pcaVariance_le_sum_sq_singularValues {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin k) ℝ} (hW : W.IsOrthonormalCols) :
    pcaVariance X W ≤ ∑ i : Fin k, X.singularValue i ^ 2 := by
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using hW.card_le
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [pcaVariance_def]
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  let B : Matrix (Fin n) (Fin k) ℝ := D.Vᵀ * W
  let c : Fin n → ℝ := fun i ↦ ∑ j : Fin k, B i j ^ 2
  have hB : B.IsOrthonormalCols :=
    (isOrthonormalCols_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hVmem)).mul hW
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc1 : ∀ i, c i ≤ 1 := row_sum_sq_le_one_of_isOrthonormalCols hB
  have hcsum : ∑ i : Fin n, c i = (k : ℝ) := by
    dsimp only [c]
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin k, ∑ i : Fin n, B i j ^ 2 = 1 := fun j ↦ by
      have hj := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hB) j) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq]
        using hj
    simp [hcol]
  have hsplit_c :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (1 - c i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i := by
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)).card = k := by
      rw [Fin.card_filter_val_lt, min_eq_right hk]
    have hpart :
        ∑ i : Fin n, c i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), c i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i := by
      have hnot : Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1) =
          Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k) := by
        ext i; simp
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith [hcsum, hpart]
  have hgap :
      (∑ i : Fin k, X.singularValue i ^ 2) - pcaVariance X W =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2 * (1 - c i)) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), X.singularValue i ^ 2 * c i :=
    pcaVariance_gap_identity hk hD W
  let thr : ℝ := X.singularValue (k - 1) ^ 2
  have hlow : thr * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (1 - c i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), X.singularValue i ^ 2 * (1 - c i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i.1 < k := (Finset.mem_filter.mp hi).2
    have hanti := pow_le_pow_left₀ (Matrix.singularValue_nonneg X _)
      (Matrix.singularValue_antitone X (by omega : i.1 ≤ k - 1)) 2
    exact mul_le_mul_of_nonneg_right hanti (sub_nonneg.mpr (hc1 i))
  have hup : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), X.singularValue i ^ 2 * c i ≤
      thr * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hanti := pow_le_pow_left₀ (Matrix.singularValue_nonneg X _)
      (Matrix.singularValue_antitone X (by omega : k - 1 ≤ i.1)) 2
    exact mul_le_mul_of_nonneg_right hanti (hc0 i)
  have heq_thr :
      thr * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (1 - c i) =
        thr * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i :=
    congrArg (thr * ·) hsplit_c
  linarith [hgap, heq_thr, hlow, hup]

/-- Evaluating `pcaVariance` at `W = V_{[k]} * Q` for `Q ∈ O(k)` attains the exact upper bound
`∑ i : Fin k, X.singularValue i ^ 2`. -/
theorem pcaVariance_prefixCols_mul_orthogonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    (prefixCols D.V hk * Q).IsOrthonormalCols ∧
      pcaVariance X (prefixCols D.V hk * Q) = ∑ i : Fin k, X.singularValue i ^ 2 := by
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hV : (prefixCols D.V hk).IsOrthonormalCols :=
    isOrthonormalCols_prefixCols_of_mem_orthogonalGroup hVmem hk
  have hQcols : Q.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hQ
  refine ⟨hV.mul hQcols, ?_⟩
  rw [pcaVariance_mul_orthogonal X (prefixCols D.V hk) hQ,
    pcaVariance_eq_sum_singularValue_sq_mul hD (prefixCols D.V hk)]
  have hVtV : D.Vᵀ * prefixCols D.V hk = truncEye n k := by
    rw [prefixCols_eq_mul_truncEye D.V hk, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem, Matrix.one_mul]
  rw [hVtV]
  have hterm : ∀ i : Fin n,
      X.singularValue i ^ 2 * ∑ j : Fin k, truncEye n k i j ^ 2 =
        if i.1 < k then X.singularValue i ^ 2 else 0 := fun i ↦ by
    by_cases hi : i.1 < k
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hi hn)]
      have hsum1 : ∑ j : Fin k, truncEye n k i j ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp
        · intro j _ hne
          have hji : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [hji]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum1, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      have hsum0 : ∑ j : Fin k, truncEye n k i j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : i.1 ≠ j.1 := fun h ↦ hi (h ▸ j.2)
        simp [hne]
      rw [hsum0, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a _ b _ h
    exact Fin.ext (by simpa only using congrArg Fin.val h)
  · intro j _
    exact ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
  · intro _ _
    rfl

/-- Global maximum value of standard PCA over orthonormal-column matrices `Wᵀ * W = 1`
(assuming feasibility `k ≤ n`). -/
theorem isGreatest_pcaVariance_of_isOrthonormalCols {N n k : ℕ} (hk : k ≤ n)
    (X : Matrix (Fin N) (Fin n) ℝ) :
    IsGreatest
      (pcaVariance X '' {W : Matrix (Fin n) (Fin k) ℝ | W.IsOrthonormalCols})
      (∑ i : Fin k, X.singularValue i ^ 2) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  obtain ⟨hW1, hval⟩ := pcaVariance_prefixCols_mul_orthogonal hk hD
    (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin k) ℝ))
  refine ⟨⟨prefixCols D.V hk * 1, hW1, hval⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact pcaVariance_le_sum_sq_singularValues X hW

/-- Appendix A.1 eigenproblem reduction (lines 561–572): if `W` has orthonormal columns and
satisfies the Lagrangian stationarity equation `Xᵀ * X * W = W * Λ`, then `Λ` is symmetric
(`Λ.IsSymm`), and there exists an orthogonal matrix `Q ∈ O(k)` and eigenvalues `d : Fin k → ℝ`
such that `Λ = Q * diagonal d * Qᵀ`, `Xᵀ * X * (W * Q) = (W * Q) * diagonal d`, and
`pcaLagrangian X W Λ = ∑ i, d i`. -/
theorem pcaLagrangian_stationarity_eigenproblem {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {Λ : Matrix (Fin k) (Fin k) ℝ} (hstat : Xᵀ * X * W = W * Λ) :
    Λ.IsSymm ∧ ∃ (Q : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      Λ = Q * Matrix.diagonal d * Qᵀ ∧
      Xᵀ * X * (W * Q) = (W * Q) * Matrix.diagonal d ∧
      pcaLagrangian X W Λ = ∑ i : Fin k, d i := by
  have hWW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hΛ_eq : Λ = Wᵀ * (Xᵀ * X) * W := by
    calc
      Λ = 1 * Λ := by rw [Matrix.one_mul]
      _ = Wᵀ * (W * Λ) := by rw [← hWW, Matrix.mul_assoc]
      _ = Wᵀ * (Xᵀ * X * W) := by rw [← hstat]
      _ = Wᵀ * (Xᵀ * X) * W := by simp only [Matrix.mul_assoc]
  have hSymm : Λ.IsSymm := by
    rw [Matrix.IsSymm, hΛ_eq]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hHerm : Λ.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let Q : Matrix (Fin k) (Fin k) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let d : Fin k → ℝ := hHerm.eigenvalues
  have hQmem : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ := hHerm.eigenvectorUnitary.2
  have hQdiag : Λ = Q * Matrix.diagonal d * Qᵀ := by
    have hspec := hHerm.spectral_theorem
    simpa only [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hspec
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQmem
  refine ⟨hSymm, Q, d, hQmem, hQdiag, ?_, ?_⟩
  · calc
      Xᵀ * X * (W * Q) = (Xᵀ * X * W) * Q := by simp only [Matrix.mul_assoc]
      _ = W * Λ * Q := by rw [hstat]
      _ = W * (Q * Matrix.diagonal d * Qᵀ) * Q := by rw [hQdiag]
      _ = (W * Q) * Matrix.diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = (W * Q) * Matrix.diagonal d := by rw [hQQ, Matrix.mul_one]
  · rw [pcaLagrangian_eq_pcaVariance_of_isOrthonormalCols X hW Λ, pcaVariance_def, ← hΛ_eq,
      hQdiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul,
      Matrix.trace_diagonal]

/-- Appendix A.1 Lagrangian stationarity attainment (lines 562–574): for `k ≤ n`,
`D.IsFullSVD X`, `Q ∈ O(k)`, `W = V_{[k]} * Q`, and
`Λ = Qᵀ * diagonal (fun i ↦ X.singularValue i ^ 2) * Q`, `W` satisfies both `Wᵀ * W = 1`
and `Xᵀ * X * W = W * Λ`, with `pcaLagrangian X W Λ = ∑ i : Fin k, X.singularValue i ^ 2`. -/
theorem pcaLagrangian_stationarity_prefixCols_mul_orthogonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    let W := prefixCols D.V hk * Q
    let Λ := Qᵀ * Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) * Q
    W.IsOrthonormalCols ∧ Xᵀ * X * W = W * Λ ∧
      pcaLagrangian X W Λ = ∑ i : Fin k, X.singularValue i ^ 2 := by
  intro W Λ
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  obtain ⟨hW, hvar⟩ := pcaVariance_prefixCols_mul_orthogonal hk hD hQ
  refine ⟨hW, ?_, ?_⟩
  · have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hQ
    have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem
    have hDV : D.Vᵀ * prefixCols D.V hk = truncEye n k := by
      rw [prefixCols_eq_mul_truncEye D.V hk, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    have hdiag :
        Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * truncEye n k =
          truncEye n k * Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, truncEye_apply]
      split_ifs with hij
      · simp [hij]
      · simp
    calc
      Xᵀ * X * W
          = D.V * Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) *
              (D.Vᵀ * prefixCols D.V hk) * Q := by
            rw [fullSVD_transpose_mul_self_eq hD]
            simp only [W, Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal (fun i : Fin n ↦ X.singularValue i ^ 2) * truncEye n k) * Q := by
            rw [hDV]
            simp only [Matrix.mul_assoc]
      _ = D.V * truncEye n k * Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) * Q := by
            rw [hdiag]
            simp only [Matrix.mul_assoc]
      _ = prefixCols D.V hk * (Q * Qᵀ) *
            Matrix.diagonal (fun i : Fin k ↦ X.singularValue i ^ 2) * Q := by
            rw [← prefixCols_eq_mul_truncEye D.V hk, hQQ, Matrix.mul_one]
      _ = W * Λ := by simp only [W, Λ, Matrix.mul_assoc]
  · rw [pcaLagrangian_eq_pcaVariance_of_isOrthonormalCols X hW Λ, hvar]

/-- Theorem (`PCA1`, lines 189–191) uniqueness and characterization: under the spectral-gap
condition at `k` (`k = 0 ∨ k = n ∨ (1 ≤ k ∧ X.singularValue k < X.singularValue (k - 1))`),
an orthonormal-column matrix `W` maximizes `pcaVariance X` iff `W = V_{[k]} * Q` for some
orthogonal matrix `Q ∈ O(k)`. -/
theorem pcaVariance_eq_max_iff_exists_orthogonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hgap : k = 0 ∨ k = n ∨ (1 ≤ k ∧ X.singularValue k < X.singularValue (k - 1)))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (W.IsOrthonormalCols ∧ pcaVariance X W = ∑ i : Fin k, X.singularValue i ^ 2) ↔
      ∃ Q ∈ Matrix.orthogonalGroup (Fin k) ℝ, W = prefixCols D.V hk * Q := by
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  constructor
  · rintro ⟨hW, hval⟩
    rcases hgap with rfl | hkn | ⟨hkpos, hlt⟩
    · refine ⟨1, OneMemClass.one_mem _, ?_⟩
      ext i j
      exact Fin.elim0 j
    · subst hkn
      refine ⟨D.Vᵀ * W, ?_, ?_⟩
      · have hVt : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin k) ℝ := transpose_mem_orthogonalGroup hVmem
        have hWmem : W ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
          (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hW)
        exact Submonoid.mul_mem _ hVt hWmem
      · rw [prefixCols_self, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hVmem, Matrix.one_mul]
    · let B : Matrix (Fin n) (Fin k) ℝ := D.Vᵀ * W
      let c : Fin n → ℝ := fun i ↦ ∑ j : Fin k, B i j ^ 2
      have hB : B.IsOrthonormalCols :=
        (isOrthonormalCols_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hVmem)).mul hW
      have hc0 : ∀ i, 0 ≤ c i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hc1 : ∀ i, c i ≤ 1 := row_sum_sq_le_one_of_isOrthonormalCols hB
      have hcsum : ∑ i : Fin n, c i = (k : ℝ) := by
        dsimp only [c]
        rw [Finset.sum_comm]
        have hcol : ∀ j : Fin k, ∑ i : Fin n, B i j ^ 2 = 1 := fun j ↦ by
          have hj := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hB) j) j
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
            ← sq] using hj
        simp [hcol]
      have hsplit_c :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (1 - c i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i := by
        have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)).card = k := by
          rw [Fin.card_filter_val_lt, min_eq_right hk]
        have hpart :
            ∑ i : Fin n, c i =
              (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), c i) +
                ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i := by
          have hnot : Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1) =
              Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k) := by
            ext i; simp
          rw [hnot, Finset.sum_filter_add_sum_filter_not]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        linarith [hcsum, hpart]
      have hgap_id :
          (∑ i : Fin k, X.singularValue i ^ 2) - pcaVariance X W =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
                X.singularValue i ^ 2 * (1 - c i)) -
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1),
                X.singularValue i ^ 2 * c i :=
        pcaVariance_gap_identity hk hD W
      have hlow : X.singularValue (k - 1) ^ 2 *
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (1 - c i) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
            X.singularValue i ^ 2 * (1 - c i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i.1 < k := (Finset.mem_filter.mp hi).2
        have hanti := pow_le_pow_left₀ (Matrix.singularValue_nonneg X _)
          (Matrix.singularValue_antitone X (by omega : i.1 ≤ k - 1)) 2
        exact mul_le_mul_of_nonneg_right hanti (sub_nonneg.mpr (hc1 i))
      have hup : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1),
            X.singularValue i ^ 2 * c i ≤
          X.singularValue k ^ 2 *
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : k ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hanti := pow_le_pow_left₀ (Matrix.singularValue_nonneg X _)
          (Matrix.singularValue_antitone X hik) 2
        exact mul_le_mul_of_nonneg_right hanti (hc0 i)
      have hsq_lt : X.singularValue k ^ 2 < X.singularValue (k - 1) ^ 2 :=
        pow_lt_pow_left₀ hlt (Matrix.singularValue_nonneg X k) two_ne_zero
      have htail_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i :=
        Finset.sum_nonneg fun i _ ↦ hc0 i
      have hzero_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), c i = 0 := by
        nlinarith [hgap_id, hval, hsplit_c, hlow, hup, hsq_lt, htail_nonneg]
      have hBzero : ∀ i : Fin n, k ≤ i.1 → ∀ j : Fin k, B i j = 0 := by
        intro i hi j
        have hci : c i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hc0 a).mp hzero_sum i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hsq : B i j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (B i b)).mp hci j
            (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp hsq
      let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ B (Fin.castLE hk i) j
      have hQmem : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff']
        ext a b
        have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hB) a) b
        rw [Matrix.mul_apply] at hab ⊢
        have hsumB :
            ∑ x : Fin n, Bᵀ a x * B x b =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < k), B x a * B x b := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.1 < k)]
          have htail0 :
              ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.1 < k), Bᵀ a x * B x b = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hkx : k ≤ x.1 := not_lt.mp (Finset.mem_filter.mp hx).2
            simp [hBzero x hkx a]
          rw [htail0, add_zero]
          rfl
        rw [hsumB] at hab
        have hsumQ :
            ∑ x : Fin k, Qᵀ a x * Q x b =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < k), B x a * B x b := by
          refine Finset.sum_bij (fun x _ ↦ Fin.castLE hk x) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
          · intro x₁ _ x₂ _ h; exact Fin.castLE_injective hk h
          · intro x hx
            exact ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro x _; simp [Q]
        rw [hsumQ]
        exact hab
      refine ⟨Q, hQmem, ?_⟩
      have hW_eq_VB : W = D.V * B := by
        rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVmem,
          Matrix.one_mul]
      rw [hW_eq_VB]
      ext r c'
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.1 < k)]
      have htail0 :
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.1 < k), D.V r x * B x c' = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hkx : k ≤ x.1 := not_lt.mp (Finset.mem_filter.mp hx).2
        simp [hBzero x hkx c']
      rw [htail0, add_zero]
      symm
      refine Finset.sum_bij (fun x _ ↦ Fin.castLE hk x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro x₁ _ x₂ _ h; exact Fin.castLE_injective hk h
      · intro x hx
        exact ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro x _; simp [Q]
  · rintro ⟨Q, hQ, rfl⟩
    exact pcaVariance_prefixCols_mul_orthogonal hk hD hQ

end StandardPCA

end Papers.arxiv_2607_05653
