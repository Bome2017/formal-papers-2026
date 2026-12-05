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

/-!
# Counterexamples for Source Statement Discrepancies and Joint Domain Witness

Provides explicit finite-dimensional counterexamples on `Matrix (Fin N) (Fin n) ℝ` demonstrating
every mathematical discrepancy in the compiled statements of `arXiv:2607.05653v1`, together with
a non-diagonal `4 × 3` data matrix jointly satisfying all standing and repaired hypotheses.

## Main declarations

* `counterexample_pca1_degenerate_spectrum`: degenerate singular spectrum (`s_1 = s_2 = 1`)
  refuting subspace uniqueness in unordered PCA when `1 ≤ k < n` without `s_k > s_{k+1}`.
* `counterexample_dendritic_odin_boundary_tie`: boundary singular-value tie (`s_1 = 3 > s_2 =
  s_3 = 2 > 0` with `k = 2 < 3`) refuting prefix-subspace uniqueness for `dendriticLoss`,
  `odinLoss`, and `mseOrthLoss` without `s_k > s_{k+1}`.
* `counterexample_orth_projector_rank_deficient`: rank-deficient data (`X.rank = 1 < 2 = k`)
  producing a full-column-rank global minimizer of `mseLoss` and `mseOrthLoss` for which
  `W * Wᵀ` is not idempotent, not the orthogonal projector onto `range(W)`, and `W` does not
  have orthonormal columns.
* `counterexample_optimal_values_discrepancy`: explicit `2 × 2` full-rank anisotropic matrix
  demonstrating the optimal-value discrepancies between `∑ s_i^2` (or `∑ (k - i) s_i^2`) and
  the actual minimum values of `mseLoss`, `mseOrthLoss`, `dendriticLoss`, and `odinLoss`.
* `counterexample_lem_diagonals_signed_not_perm` and `counterexample_mseOrth_signed_not_perm`:
  orthogonal sign-diagonal matrix `Q = -1` commuting with a distinct-entry nonzero diagonal
  matrix and globally minimizing `mseOrthLoss` without being a `{0, 1}` permutation matrix.
* `counterexample_lagrangian_off_feasible_and_unbounded`: off-feasible failure of right
  orthogonal invariance of `pcaLagrangian` and unconstrained supremum `+∞` of both `-` and `+`
  sign conventions of the Lagrangian quadratic form.
* `intended_domain_anisotropic_3x3_witness`: explicit non-diagonal `4 × 3` matrix with nontrivial
  left and right orthogonal singular factors and strictly decreasing positive singular values
  `5 > 3 > 1 > 0` witnessing joint satisfiability of all repaired theorem hypotheses for `k = 2`.

## Source correspondence

* `ODIN_JMLR.tex` (`arXiv:2607.05653v1`), lines 189–198,
  222–227, 257–263, 537–559, 582–589, 662–664, 682–687, 741–747, 766–784, and 822–826.

## Formalization notes

Accompanies `README.md#formalization-notes` with machine-checked counterexamples on canonical
`Matrix (Fin N) (Fin n) ℝ` carriers.
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Internal Evaluation Helpers -/

section Helpers

private lemma frobenius_norm_sq_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma rank_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d).rank = n := by
  have hsurj : Function.Surjective (Matrix.diagonal d).toEuclideanLin := fun y ↦
    ⟨WithLp.toLp 2 (fun i ↦ y.ofLp i / d i), by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        mul_div_cancel₀ _ (hd i)]⟩
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    finrank_euclideanSpace_fin]

private lemma isFullSVD_diagonal_two {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (⟨1, ![a, b], 1⟩ : Matrix.FullSVD 2 2).IsFullSVD (Matrix.diagonal ![a, b]) ∧
      (Matrix.diagonal ![a, b]).singularValue 0 = a ∧
      (Matrix.diagonal ![a, b]).singularValue 1 = b := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  let D : Matrix.FullSVD 2 2 := ⟨1, ![a, b], 1⟩
  have hD : D.IsFullSVD X := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [D] <;> linarith
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [D, Fin.le_def] at hij ⊢; linarith
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, D, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]
  have hs0 : X.singularValue 0 = a := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨0, by decide⟩]
    simp [D]
  have hs1 : X.singularValue 1 = b := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨1, by decide⟩]
    simp [D]
  exact ⟨hD, hs0, hs1⟩

end Helpers

/-! ### 1. Spectral Gap Necessity at Boundary `k < n` -/

section SpectralGapCounterexamples

/-- Degenerate-spectrum counterexample on `2 × 2` matrices with `k = 1`: when `X = 1` has
repeated singular values `s_1 = s_2 = 1` and full SVD `D = ⟨1, ![1, 1], 1⟩`, the second standard
basis column `W = e_2` has orthonormal columns and globally maximizes `pcaVariance X` over
orthonormal-column matrices, yet is not of the form `V_{[1]} * Q` for any `Q ∈ O(1)`. -/
theorem counterexample_pca1_degenerate_spectrum :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix.FullSVD 2 2 := ⟨1, ![1, 1], 1⟩
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    D.IsFullSVD X ∧
      W.IsOrthonormalCols ∧
      (∀ W' : Matrix (Fin 2) (Fin 1) ℝ,
        W'.IsOrthonormalCols → pcaVariance X W' ≤ pcaVariance X W) ∧
      ¬ ∃ Q ∈ Matrix.orthogonalGroup (Fin 1) ℝ,
        W = prefixCols D.V (by decide) * Q := by
  intro X D W
  have hXeq : Matrix.diagonal (![1, 1] : Fin 2 → ℝ) = X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hD : D.IsFullSVD X := hXeq ▸ (isFullSVD_diagonal_two zero_le_one le_rfl).1
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b; simp [W, Matrix.mul_apply]
  have hWvar : pcaVariance X W = 1 := by
    rw [pcaVariance_def]
    have hXX : Xᵀ * X = 1 := by simp [X]
    rw [hXX, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hW]; simp
  have hmax : ∀ W' : Matrix (Fin 2) (Fin 1) ℝ,
      W'.IsOrthonormalCols → pcaVariance X W' ≤ pcaVariance X W := by
    intro W' hW'
    rw [hWvar, pcaVariance_def]
    have hXX : Xᵀ * X = 1 := by simp [X]
    rw [hXX, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hW']; simp
  have hnot : ¬ ∃ Q ∈ Matrix.orthogonalGroup (Fin 1) ℝ,
      W = prefixCols D.V (by decide) * Q := by
    rintro ⟨Q, _, hWQ⟩
    have h10 := congrFun (congrFun hWQ 1) 0; simp [W, D, Matrix.mul_apply] at h10
  exact ⟨hD, hW, hmax, hnot⟩

/-- Boundary singular-value tie counterexample on `3 × 3` matrices with `k = 2`: for
`X = diagonal ![3, 2, 2]` with full SVD `D = ⟨1, ![3, 2, 2], 1⟩`, the top `k = 2` singular values
are strictly decreasing and positive (`s_1 = 3 > s_2 = 2 > 0`), yet `s_2 = s_3 = 2` allows
`W = [e_1, e_3]` to globally minimize `dendriticLoss X`, `odinLoss X · 1`, and `mseOrthLoss X`
without lying in the column span of `V_{[2]}` (`W ≠ V_{[2]} * A` for every `2 × 2` matrix `A`). -/
theorem counterexample_dendritic_odin_boundary_tie :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 2]
    let D : Matrix.FullSVD 3 3 := ⟨1, ![3, 2, 2], 1⟩
    let W : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
    D.IsFullSVD X ∧
      (∀ i j : Fin 2, i < j → X.singularValue j < X.singularValue i) ∧
      (∀ i : Fin 2, 0 < X.singularValue i) ∧
      (∀ W' : Matrix (Fin 3) (Fin 2) ℝ, dendriticLoss X W ≤ dendriticLoss X W') ∧
      (∀ W' : Matrix (Fin 3) (Fin 2) ℝ, odinLoss X W 1 ≤ odinLoss X W' 1) ∧
      (∀ W' : Matrix (Fin 3) (Fin 2) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, W = prefixCols D.V (by decide) * A := by
  intro X D W
  have hD : D.IsFullSVD X := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [D, Fin.le_def] at hij ⊢ <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, D, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]
  have hs0 : X.singularValue 0 = 3 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨0, by decide⟩]; simp [D]
  have hs1 : X.singularValue 1 = 2 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨1, by decide⟩]; simp [D]
  have hs2 : X.singularValue 2 = 2 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨2, by decide⟩]; simp [D]
  have hs_strict : ∀ i j : Fin 2, i < j → X.singularValue j < X.singularValue i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith [hs0, hs1]
  have hs_pos : ∀ i : Fin 2, 0 < X.singularValue i := by
    intro i; fin_cases i <;> simp <;> linarith [hs0, hs1]
  have hXnorm : ‖X‖ ^ 2 = 17 := by
    rw [frobenius_norm_sq_eq_sum_sq_singularValues]; simp [Fin.sum_univ_three, hs0, hs1, hs2]
    norm_num
  have hmse1 : mseLoss X (prefixCols W (by decide : 1 ≤ 2)) = 8 := by
    rw [mseLoss_def, frobenius_norm_sq_eq_sum]; simp [Fin.sum_univ_three, X, W, Matrix.mul_apply]
    norm_num
  have hmse2 : mseLoss X W = 4 := by
    rw [mseLoss_def, frobenius_norm_sq_eq_sum]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, X, W, Matrix.mul_apply]; norm_num
  have hdendW : dendriticLoss X W = 12 := by
    rw [dendriticLoss_def, Fin.sum_univ_two]
    change mseLoss X (prefixCols W (by decide : 1 ≤ 2)) + mseLoss X (prefixCols W le_rfl) = 12
    rw [hmse1, prefixCols_self, hmse2]; norm_num
  have hdend_min : ∀ W' : Matrix (Fin 3) (Fin 2) ℝ, dendriticLoss X W ≤ dendriticLoss X W' := by
    intro W'
    rw [hdendW, dendriticLoss_def, Fin.sum_univ_two]
    have hb1 := mseLoss_ge_tail_sum_sq_singularValues X (prefixCols W' (by decide : 1 ≤ 2))
    have hb2 := mseLoss_ge_tail_sum_sq_singularValues X W'
    simp [hXnorm, hs0] at hb1
    simp [hXnorm, Fin.sum_univ_two, hs0, hs1] at hb2
    change (12 : ℝ) ≤ mseLoss X (prefixCols W' (by decide : 1 ≤ 2)) +
      mseLoss X (prefixCols W' le_rfl)
    rw [prefixCols_self]
    linarith
  have horthW : orthPenalty (X * W) = 0 := by
    rw [orthPenalty_eq_zero_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X, W, Matrix.mul_apply, Fin.sum_univ_three]
  have hodin_min : ∀ W' : Matrix (Fin 3) (Fin 2) ℝ, odinLoss X W 1 ≤ odinLoss X W' 1 := by
    intro W'
    rw [odinLoss_def, odinLoss_def, horthW, mul_zero, add_zero, one_mul]
    linarith [hdend_min W', orthPenalty_nonneg (X * W')]
  have hmseOrth_min : ∀ W' : Matrix (Fin 3) (Fin 2) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W' := by
    intro W'
    rw [mseOrthLoss_def, mseOrthLoss_def, hmse2, horthW, add_zero]
    have hb2 := mseLoss_ge_tail_sum_sq_singularValues X W'
    simp [hXnorm, Fin.sum_univ_two, hs0, hs1] at hb2
    linarith [hb2, orthPenalty_nonneg (X * W')]
  have hnot_span : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, W = prefixCols D.V (by decide) * A := by
    rintro ⟨A, hWA⟩
    have h21 := congrFun (congrFun hWA 2) 1
    simp [W, D, Matrix.mul_apply, Fin.sum_univ_two] at h21
  exact ⟨hD, hs_strict, hs_pos, hdend_min, hodin_min, hmseOrth_min, hnot_span⟩

end SpectralGapCounterexamples

/-! ### 2. Rank Deficiency `X.rank < k` Refuting Orthogonal-Projector Necessity -/

section RankDeficientCounterexample

/-- Rank-deficient counterexample (`N = n = k = 2`, `X = diagonal ![1, 0]`, `W = diagonal ![1, 2]`):
when `X.rank = 1 < 2 = k`, `W` has full column rank `2` and achieves exact zero loss on both
`mseLoss X` and `mseOrthLoss X` (hence is a global minimizer of both), yet `W * Wᵀ` is not
idempotent, does not represent the orthogonal projector onto `range(W)`, and `W` does not have
orthonormal columns. -/
theorem counterexample_orth_projector_rank_deficient :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    X.rank = 1 ∧ W.rank = 2 ∧
      mseLoss X W = 0 ∧ (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseLoss X W ≤ mseLoss X W') ∧
      orthPenalty (X * W) = 0 ∧
      (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ∧
      (W * Wᵀ) * (W * Wᵀ) ≠ W * Wᵀ ∧
      LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin ≠
        (LinearMap.range W.toEuclideanLin).starProjection ∧
      ¬ W.IsOrthonormalCols := by
  intro X W
  obtain ⟨_, hs0, hs1⟩ := isFullSVD_diagonal_two (le_refl (0 : ℝ)) zero_le_one
  change X.singularValue 0 = 1 at hs0
  change X.singularValue 1 = 0 at hs1
  have hXrank : X.rank = 1 := by
    have hpos : 0 < X.rank := (Matrix.singularValue_pos_iff X 0).mp (by linarith)
    have hle : X.rank ≤ 1 := (Matrix.singularValue_eq_zero_iff X 1).mp hs1
    omega
  have hWrank : W.rank = 2 := rank_diagonal_of_ne_zero fun i ↦ by fin_cases i <;> simp
  have hres0 : Xᵀ - W * Wᵀ * Xᵀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X, W]
  have hmse0 : mseLoss X W = 0 := by rw [mseLoss_def, hres0, norm_zero, zero_pow two_ne_zero]
  have hmse_min : ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseLoss X W ≤ mseLoss X W' :=
    fun W' ↦ hmse0 ▸ mseLoss_nonneg X W'
  have horth0 : orthPenalty (X * W) = 0 := by
    rw [orthPenalty_eq_zero_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hmseOrth_min : ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W' := by
    intro W'
    rw [mseOrthLoss_def, mseOrthLoss_def, hmse0, horth0, add_zero]
    linarith [mseLoss_nonneg X W', orthPenalty_nonneg (X * W')]
  have hnot_idem : (W * Wᵀ) * (W * Wᵀ) ≠ W * Wᵀ := by
    intro hidem
    have h11 := congrFun (congrFun hidem 1) 1; simp [W] at h11; norm_num at h11
  have hnot_orth : ¬ W.IsOrthonormalCols := by
    intro horth
    have h11 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp horth) 1) 1
    simp [W] at h11; norm_num at h11
  have hnot_proj : LinearMap.toContinuousLinearMap (W * Wᵀ).toEuclideanLin ≠
      (LinearMap.range W.toEuclideanLin).starProjection :=
    fun hproj ↦ hnot_orth (isOrthonormalCols_of_projector_of_rank_eq hproj hWrank)
  exact ⟨hXrank, hWrank, hmse0, hmse_min, horth0, hmseOrth_min, hnot_idem, hnot_proj, hnot_orth⟩

end RankDeficientCounterexample

/-! ### 3. Optimal Value Discrepancies -/

section OptimalValueDiscrepancies

/-- Optimal-value discrepancy witness (`N = n = k = 2`, `X = diagonal ![3, 2]`): with strictly
decreasing positive singular values `s_1 = 3 > s_2 = 2 > 0`, the variance sum is
`s_1^2 + s_2^2 = 13` whereas the global minimum of `mseLoss X`, `mseOrthLoss X`, and the
unsquared-norm variant `‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W)` (all attained at `W = 1`) is
`0 ≠ 13`; likewise the weighted singular-value sum `2 * s_1^2 + 1 * s_2^2 = 22` differs from the
global minimum `4` of `dendriticLoss X` and `odinLoss X · 1` (attained at `W = 1`). -/
theorem counterexample_optimal_values_discrepancy :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![3, 2], 1⟩
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    D.IsFullSVD X ∧ X.singularValue 0 = 3 ∧ X.singularValue 1 = 2 ∧
      ∑ i : Fin 2, X.singularValue i ^ 2 = 13 ∧
      mseLoss X W = 0 ∧ (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseLoss X W ≤ mseLoss X W') ∧
      mseLoss X W ≠ ∑ i : Fin 2, X.singularValue i ^ 2 ∧
      mseOrthLoss X W = 0 ∧ (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ∧
      mseOrthLoss X W ≠ ∑ i : Fin 2, X.singularValue i ^ 2 ∧
      ‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W) = 0 ∧
      ‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W) ≠ ∑ i : Fin 2, X.singularValue i ^ 2 ∧
      (2 : ℝ) * X.singularValue 0 ^ 2 + 1 * X.singularValue 1 ^ 2 = 22 ∧
      dendriticLoss X W = 4 ∧
      (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, dendriticLoss X W ≤ dendriticLoss X W') ∧
      dendriticLoss X W ≠ (2 : ℝ) * X.singularValue 0 ^ 2 + 1 * X.singularValue 1 ^ 2 ∧
      odinLoss X W 1 = 4 ∧ (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, odinLoss X W 1 ≤ odinLoss X W' 1) ∧
      odinLoss X W 1 ≠ (2 : ℝ) * X.singularValue 0 ^ 2 + 1 * X.singularValue 1 ^ 2 := by
  intro X D W
  obtain ⟨hD, hs0, hs1⟩ :=
    isFullSVD_diagonal_two (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  change D.IsFullSVD X at hD
  change X.singularValue 0 = 3 at hs0
  change X.singularValue 1 = 2 at hs1
  have hsum_sq : ∑ i : Fin 2, X.singularValue i ^ 2 = 13 := by
    simp [Fin.sum_univ_two, hs0, hs1]; norm_num
  have hXnorm : ‖X‖ ^ 2 = 13 := by rw [frobenius_norm_sq_eq_sum_sq_singularValues, hsum_sq]
  have hres0 : Xᵀ - W * Wᵀ * Xᵀ = 0 := by simp [W]
  have hmse0 : mseLoss X W = 0 := by rw [mseLoss_def, hres0, norm_zero, zero_pow two_ne_zero]
  have horth0 : orthPenalty (X * W) = 0 := by
    rw [orthPenalty_eq_zero_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X, W]
  have hmseOrth0 : mseOrthLoss X W = 0 := by rw [mseOrthLoss_def, hmse0, horth0, add_zero]
  have hunsquared0 : ‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W) = 0 := by
    rw [hres0, norm_zero, horth0, add_zero]
  have hwsum : (2 : ℝ) * X.singularValue 0 ^ 2 + 1 * X.singularValue 1 ^ 2 = 22 := by
    rw [hs0, hs1]; norm_num
  have hmse1 : mseLoss X (prefixCols W (by decide : 1 ≤ 2)) = 4 := by
    rw [mseLoss_def, frobenius_norm_sq_eq_sum]
    simp [Fin.sum_univ_two, X, W, Matrix.mul_apply, Matrix.one_apply]
    norm_num
  have hdendW : dendriticLoss X W = 4 := by
    rw [dendriticLoss_def, Fin.sum_univ_two]
    change mseLoss X (prefixCols W (by decide : 1 ≤ 2)) + mseLoss X (prefixCols W le_rfl) = 4
    rw [hmse1, prefixCols_self, hmse0, add_zero]
  have hdend_min : ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, dendriticLoss X W ≤ dendriticLoss X W' := by
    intro W'
    rw [hdendW, dendriticLoss_def, Fin.sum_univ_two]
    have hb1 := mseLoss_ge_tail_sum_sq_singularValues X (prefixCols W' (by decide : 1 ≤ 2))
    simp [hXnorm, hs0] at hb1
    have hb2 := mseLoss_nonneg X (prefixCols W' le_rfl)
    change (4 : ℝ) ≤ mseLoss X (prefixCols W' (by decide : 1 ≤ 2)) +
      mseLoss X (prefixCols W' le_rfl)
    linarith
  have hodinW : odinLoss X W 1 = 4 := by rw [odinLoss_def, hdendW, horth0, mul_zero, add_zero]
  have hodin_min : ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, odinLoss X W 1 ≤ odinLoss X W' 1 := by
    intro W'
    rw [hodinW, odinLoss_def, one_mul]
    linarith [hdend_min W', orthPenalty_nonneg (X * W')]
  refine ⟨hD, hs0, hs1, hsum_sq, hmse0, fun W' ↦ hmse0 ▸ mseLoss_nonneg X W', by linarith,
    hmseOrth0, fun W' ↦ ?_, by linarith, hunsquared0, by linarith, hwsum, hdendW, hdend_min,
    by linarith, hodinW, hodin_min, by linarith⟩
  rw [hmseOrth0, mseOrthLoss_def]
  linarith [mseLoss_nonneg X W', orthPenalty_nonneg (X * W')]

end OptimalValueDiscrepancies

/-! ### 4. Signed Permutation vs `{0, 1}` Permutation Matrices -/

section SignedPermCounterexamples

/-- Diagonal-conjugation sign counterexample: for `s = ![9, 4]` (distinct and nonzero) and
`Q = -1 = diagonal ![-1, -1]`, `Q` is orthogonal, conjugates `diagonal s` to the full-rank
diagonal matrix `diagonal s`, and is a signed permutation matrix (`IsSignedPermMatrix Q`), yet is
not a `{0, 1}` permutation matrix (`¬ Matrix.IsPermutationMatrix Q`). -/
theorem counterexample_lem_diagonals_signed_not_perm :
    let s : Fin 2 → ℝ := ![9, 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    Function.Injective s ∧ (∀ i : Fin 2, s i ≠ 0) ∧
      Q = Matrix.diagonal ![-1, -1] ∧ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Qᵀ * Matrix.diagonal s * Q = Matrix.diagonal s ∧ (Matrix.diagonal s).rank = 2 ∧
      IsSignedPermMatrix Q ∧ ¬ Matrix.IsPermutationMatrix Q := by
  intro s Q
  have hinj : Function.Injective s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have hne0 : ∀ i : Fin 2, s i ≠ 0 := fun i ↦ by fin_cases i <;> simp [s]
  have hQdiag : Q = Matrix.diagonal ![-1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQsign : IsSignDiagonal Q :=
    (isSignDiagonal_iff Q).mpr ⟨![-1, -1], fun i ↦ by fin_cases i <;> simp, hQdiag⟩
  have hconj : Qᵀ * Matrix.diagonal s * Q = Matrix.diagonal s := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, s]
  have hnot_perm : ¬ Matrix.IsPermutationMatrix Q := by
    intro hperm
    obtain ⟨σ, hσ⟩ := (Matrix.isPermutationMatrix_def Q).mp hperm
    have h0 := congrFun (congrFun hσ 0) (σ 0)
    rw [show (σ.permMatrix ℝ) 0 (σ 0) = 1 by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]]
      at h0
    have hsigma : σ 0 = 0 ∨ σ 0 = 1 := by rcases σ 0 with ⟨val, hlt⟩; interval_cases val <;> simp
    rcases hsigma with h | h
    · rw [h] at h0; simp [Q] at h0; norm_num at h0
    · rw [h] at h0; simp [Q] at h0
  exact ⟨hinj, hne0, hQdiag, hQsign.mem_orthogonalGroup, hconj, rank_diagonal_of_ne_zero hne0,
    hQsign.isSignedPermMatrix, hnot_perm⟩

/-- Plain MSE + orthogonality sign counterexample: for `X = diagonal ![3, 2]` with full SVD
`D = ⟨1, ![3, 2], 1⟩` (`s_1 = 3 > s_2 = 2 > 0`), `W = -1` globally minimizes both `mseOrthLoss X`
and the unsquared-norm objective `‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W)`, yet `W` cannot be
written as `V_{[2]} * P` for any `{0, 1}` permutation matrix `P`. -/
theorem counterexample_mseOrth_signed_not_perm :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let D : Matrix.FullSVD 2 2 := ⟨1, ![3, 2], 1⟩
    let W : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    D.IsFullSVD X ∧ X.singularValue 0 = 3 ∧ X.singularValue 1 = 2 ∧
      mseOrthLoss X W = 0 ∧ (∀ W' : Matrix (Fin 2) (Fin 2) ℝ, mseOrthLoss X W ≤ mseOrthLoss X W') ∧
      ‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W) = 0 ∧
      (∀ W' : Matrix (Fin 2) (Fin 2) ℝ,
        ‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W) ≤
          ‖Xᵀ - W' * W'ᵀ * Xᵀ‖ + orthPenalty (X * W')) ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.IsPermutationMatrix P ∧ W = prefixCols D.V le_rfl * P := by
  intro X D W
  obtain ⟨hD, hs0, hs1⟩ :=
    isFullSVD_diagonal_two (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  change D.IsFullSVD X at hD
  change X.singularValue 0 = 3 at hs0
  change X.singularValue 1 = 2 at hs1
  have hres0 : Xᵀ - W * Wᵀ * Xᵀ = 0 := by simp [W]
  have hmse0 : mseLoss X W = 0 := by rw [mseLoss_def, hres0, norm_zero, zero_pow two_ne_zero]
  have horth0 : orthPenalty (X * W) = 0 := by
    rw [orthPenalty_eq_zero_iff]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [X, W]
  have hmseOrth0 : mseOrthLoss X W = 0 := by rw [mseOrthLoss_def, hmse0, horth0, add_zero]
  have hunsquared0 : ‖Xᵀ - W * Wᵀ * Xᵀ‖ + orthPenalty (X * W) = 0 := by
    rw [hres0, norm_zero, horth0, add_zero]
  have hnot_perm : ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.IsPermutationMatrix P ∧ W = prefixCols D.V le_rfl * P := by
    rintro ⟨P, hP, hWP⟩
    rw [prefixCols_self] at hWP
    have hD1 : D.V = 1 := rfl
    rw [hD1, Matrix.one_mul] at hWP
    subst hWP
    exact counterexample_lem_diagonals_signed_not_perm.2.2.2.2.2.2.2 hP
  refine ⟨hD, hs0, hs1, hmseOrth0, fun W' ↦ ?_, hunsquared0, fun W' ↦ ?_, hnot_perm⟩
  · rw [hmseOrth0, mseOrthLoss_def]
    linarith [mseLoss_nonneg X W', orthPenalty_nonneg (X * W')]
  · rw [hunsquared0]
    linarith [norm_nonneg (Xᵀ - W' * W'ᵀ * Xᵀ), orthPenalty_nonneg (X * W')]

end SignedPermCounterexamples

/-! ### 5. PCA Lagrangian Off-Feasible Non-Invariance and Unconstrained Unboundedness -/

section LagrangianCounterexample

/-- PCA Lagrangian off-feasible non-invariance and unconstrained unboundedness:
1. Off the orthonormal-column feasible set (`W_0 = diagonal ![2, 0]`, symmetric multiplier
   `Λ_0 = diagonal ![1, 0]`, swap permutation `Q_0 ∈ O(2)`), `pcaLagrangian 0 (W_0 * Q_0) Λ_0 ≠
   pcaLagrangian 0 W_0 Λ_0`.
2. For `X_1 = diagonal ![3, 2]` and its exact stationary multiplier `Λ_1 = diagonal ![9, 4]` at
   `W = 1`, both `pcaLagrangian X_1 W Λ_1` (`-` sign) and `Tr(Wᵀ X_1ᵀ X_1 W) + Tr(Λ_1 (Wᵀ W - 1))`
   (`+` sign) are unbounded above over unconstrained `W : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem counterexample_lagrangian_off_feasible_and_unbounded :
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let Λ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let Λ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 4]
    Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Λ₀.IsSymm ∧
      pcaLagrangian (0 : Matrix (Fin 2) (Fin 2) ℝ) (W₀ * Q₀) Λ₀ ≠
        pcaLagrangian (0 : Matrix (Fin 2) (Fin 2) ℝ) W₀ Λ₀ ∧
      X₁ᵀ * X₁ * (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Λ₁ ∧
      (∀ B : ℝ, ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
        B < pcaLagrangian X₁ W Λ₁ ∧
          B < (Wᵀ * (X₁ᵀ * X₁) * W).trace + (Λ₁ * (Wᵀ * W - 1)).trace) := by
  intro W₀ Λ₀ Q₀ X₁ Λ₁
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (isSignedPermMatrix_of_isPermutationMatrix
      ((Matrix.isPermutationMatrix_def Q₀).mpr ⟨Equiv.swap 0 1, rfl⟩)).mem_orthogonalGroup
  have hΛ₀ : Λ₀.IsSymm := by
    rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [Λ₀]
  have hval_right : pcaLagrangian (0 : Matrix (Fin 2) (Fin 2) ℝ) W₀ Λ₀ = -3 := by
    rw [pcaLagrangian_def]; simp [W₀, Λ₀, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hval_left : pcaLagrangian (0 : Matrix (Fin 2) (Fin 2) ℝ) (W₀ * Q₀) Λ₀ = 1 := by
    rw [pcaLagrangian_def]
    simp [W₀, Λ₀, Q₀, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply,
      Matrix.trace, Fin.sum_univ_two]
  have hstat : X₁ᵀ * X₁ * (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * Λ₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₁, Λ₁] <;> norm_num
  refine ⟨hQ₀, hΛ₀, by linarith, hstat, ?_⟩
  intro B
  let t : ℝ := max B 0 + 2
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then t else 0
  have htr1 : (Wᵀ * (X₁ᵀ * X₁) * W).trace = 9 * t ^ 2 := by
    simp [W, X₁, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]; ring
  have htr2 : (Λ₁ * (Wᵀ * W - 1)).trace = 4 * t ^ 2 - 13 := by
    simp [W, Λ₁, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]; ring
  refine ⟨W, ?_, ?_⟩
  · rw [pcaLagrangian_def, htr1, htr2]
    nlinarith [le_max_left B 0, le_max_right B 0, sq_nonneg (max B 0)]
  · rw [htr1, htr2]
    nlinarith [le_max_left B 0, le_max_right B 0, sq_nonneg (max B 0)]

end LagrangianCounterexample

/-! ### 6. Intended-Domain Non-Diagonal `4 × 3` Joint Satisfiability Witness -/

section JointDomainWitness

/-- Non-degenerate `4 × 3` intended-domain witness with nontrivial orthogonal singular factors
`U ∈ O(4)` and `V ∈ O(3)` (carrying `3/5, -4/5; 4/5, 3/5` rotation blocks) and strictly
decreasing positive singular values `5 > 3 > 1 > 0`, confirming that all hypotheses of unordered
PCA, the orthogonal-projector lemma, dendritic ordered PCA, MSE + orthogonality, and combined
linear ODIN are jointly satisfied on a genuine non-diagonal `4 × 3` data matrix at `k = 2 < 3`. -/
theorem intended_domain_anisotropic_3x3_witness :
    let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 3 / 5
      else if i = 0 ∧ j = 1 then -4 / 5
      else if i = 1 ∧ j = 0 then 4 / 5
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 3 / 5
      else if i = 0 ∧ j = 1 then -4 / 5
      else if i = 1 ∧ j = 0 then 4 / 5
      else if i = 2 ∧ j = 2 then 1 else 0
    let D : Matrix.FullSVD 4 3 := ⟨U, ![5, 3, 1], V⟩
    let X : Matrix (Fin 4) (Fin 3) ℝ := D.eval
    D.IsFullSVD X ∧ X 0 1 = 24 / 25 ∧
      X.singularValue 0 = 5 ∧ X.singularValue 1 = 3 ∧ X.singularValue 2 = 1 ∧
      X.rank = 3 ∧ 2 ≤ X.rank ∧ X.singularValue 2 < X.singularValue 1 ∧
      (∀ i j : Fin 2, i < j → X.singularValue j < X.singularValue i) ∧
      (∀ i : Fin 2, 0 < X.singularValue i) := by
  intro U V D X
  have hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hV : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hD : D.IsFullSVD X := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨hU, hV, ?_, ?_, rfl⟩
    · intro i; fin_cases i <;> simp [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [D, Fin.le_def] at hij ⊢; norm_num
  have hX01 : X 0 1 = 24 / 25 := by
    have heval : X 0 1 = D.toThin.eval 0 1 := by rw [D.toThin_eval]
    rw [heval, Matrix.CompactSVD.eval_apply, D.toThin_U, D.toThin_s, D.toThin_V]
    change (∑ k : Fin 3,
      U.submatrix id (Fin.castLE (min_le_left 4 3)) 0 k * (![5, 3, 1] : Fin 3 → ℝ) k *
        V.submatrix id (Fin.castLE (min_le_right 4 3)) 1 k) = 24 / 25
    rw [Fin.sum_univ_three]; simp [U, V]; norm_num
  have hs0 : X.singularValue 0 = 5 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨0, by decide⟩]; simp [D]
  have hs1 : X.singularValue 1 = 3 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨1, by decide⟩]; simp [D]
  have hs2 : X.singularValue 2 = 1 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨2, by decide⟩]; simp [D]
  have hrank : X.rank = 3 := by
    have hgt : 2 < X.rank := (Matrix.singularValue_pos_iff X 2).mp (by linarith)
    have hle : X.rank ≤ 3 := by simpa only [Fintype.card_fin] using X.rank_le_card_width
    omega
  have hstrict : ∀ i j : Fin 2, i < j → X.singularValue j < X.singularValue i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith [hs0, hs1]
  have hpos : ∀ i : Fin 2, 0 < X.singularValue i := by
    intro i; fin_cases i <;> simp <;> linarith [hs0, hs1]
  refine ⟨hD, hX01, hs0, hs1, hs2, hrank, by omega, by linarith, hstrict, hpos⟩

end JointDomainWitness

end Papers.arxiv_2607_05653
