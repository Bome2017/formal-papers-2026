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
# Ordered PCA, Affine Autoencoder Reduction, and Dendritic Residual Bounds

Formalizes the ordered PCA theory, mean-centered affine autoencoder bias elimination, and
dendritic residual lower bounds of `arXiv:2607.05653v1`:
1. Nested projected variance `nestedPcaVariance`, its weighted diagonal formula, complementarity
   with `dendriticLoss` on `W.IsOrthonormalCols`, global maximum, and solution-set equivalence.
2. Universal lower bound, optimal value formulas, sign-diagonal attainment, inductive
   orthogonal-upper-triangular rigidity, and characterization of `dendriticLoss` minimizers.
3. Mean-centered affine autoencoder Pythagorean bias decomposition and linear dendritic reduction.
4. Eckart–Young residual eigenvalue lower bounds, rank/subspace strict positivity equivalences,
   and the full `k = n` dendritic lower bound alongside zero error of the final decoding.

## Main declarations

* `nestedPcaVariance`, `nestedPcaVariance_eq_weighted_sum_diag`,
  `dendriticLoss_eq_sub_nestedPcaVariance_of_isOrthonormalCols`,
  `isGreatest_nestedPcaVariance_of_isOrthonormalCols`,
  `dendriticLoss_minimizer_iff_nestedPcaVariance_maximizer`.
* `dendriticLoss_ge_opt`, `dendriticLoss_opt_eq_sub_weighted_sum`,
  `dendriticLoss_opt_eq_sum_tail_singularValues`, `isLeast_dendriticLoss`,
  `isSignDiagonal_of_mem_orthogonalGroup_of_upperTriangular`,
  `dendriticLoss_eq_min_iff_exists_signDiagonal`,
  `dendriticLoss_eq_min_iff_of_distinct_pos_singularValues`.
* `affineAutoencoder_mse_eq_mseLoss_add_bias`, `mseLoss_le_affineAutoencoder_mse`,
  `linearAutoencoder_dendritic_eq_min_iff_exists_signDiagonal`.
* `tail_sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le`,
  `tail_sum_sq_singularValues_pos_iff_lt_rank`,
  `lt_rank_iff_not_exists_subspace_finrank_le_rows`,
  `dendriticLoss_full_ge_double_sum_singularValues`, `linearDendriticRecon_full_eq_self`.

## Source correspondence

* `ODIN_JMLR.tex` (`arXiv:2607.05653v1`), lines 150–157,
  lines 205–248 (`\label{thm:dend_loss}`), Appendix A.2 lines 680–702, and Appendix B.2.1
  lines 790–817.

## Formalization notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for the complementary
value identity between nested projected variance and `dendriticLoss` (Theorems 3 and 9), the
rank condition `k ≤ X.rank` for solution-set equivalence, and the boundary singular-value gap
`s_{k+1} < s_k` when `1 ≤ k < n`.
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Nested Projected Variance Objective and Solution-Set Equivalence -/

section NestedVariance

private lemma sum_fin_sum_prefix_eq_weighted_sum {k : ℕ} (f : Fin k → ℝ) :
    (∑ i : Fin k, ∑ s : Fin (i.1 + 1), f (Fin.castLE (Nat.succ_le_of_lt i.2) s)) =
      ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * f j := by
  have hinner : ∀ i : Fin k, ∑ s : Fin (i.1 + 1), f (Fin.castLE (Nat.succ_le_of_lt i.2) s) =
      ∑ j : Fin k, if j.1 ≤ i.1 then f j else 0 := fun i ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun s _ ↦ Fin.castLE (Nat.succ_le_of_lt i.2) s)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp s.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective (Nat.succ_le_of_lt i.2) h)
      (fun j hj ↦ ⟨⟨j.1, Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hadd : (∑ _ ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), (1 : ℕ)) +
      (∑ _ ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < j.1), (1 : ℕ)) = ∑ _ : Fin k, 1 :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < j.1) (fun _ ↦ 1)
  simp only [not_lt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt, min_eq_right j.2.le] at hadd
  exact congrArg (· * f j) (congrArg Nat.cast (by omega))

private lemma mseLoss_eq_sub_pcaVariance_of_isOrthonormalCols {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ} (hW : W.IsOrthonormalCols) :
    mseLoss X W = ‖X‖ ^ 2 - pcaVariance X W := by
  have hsplit := mseLoss_eq_trace_one_sub_proj_add X W hW rfl
  dsimp only at hsplit
  rw [sub_self, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, add_zero, Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub] at hsplit
  have hX : (Xᵀ * X).trace = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hWtr : (W * Wᵀ * (Xᵀ * X)).trace = pcaVariance X W := by
    rw [pcaVariance_def, Matrix.mul_assoc, Matrix.trace_mul_comm W]
  rwa [hX, hWtr] at hsplit

private lemma isSignDiagonal_one (k : ℕ) : IsSignDiagonal (1 : Matrix (Fin k) (Fin k) ℝ) :=
  (isSignDiagonal_iff _).mpr ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, Matrix.diagonal_one.symm⟩

private lemma prefixCols_mul_right {m k j : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (hj : j ≤ k) :
    prefixCols (M * C) hj = M * prefixCols C hj := by ext r c; simp [Matrix.mul_apply]

private lemma exists_signDiagonal_prefixCols_mul {m k j : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiagonal S) (hj : j ≤ k) :
    ∃ S' : Matrix (Fin j) (Fin j) ℝ,
      IsSignDiagonal S' ∧ prefixCols (M * S) hj = prefixCols M hj * S' := by
  rcases (isSignDiagonal_iff S).mp hS with ⟨ε, hε, rfl⟩
  exact ⟨Matrix.diagonal (ε ∘ Fin.castLE hj),
    (isSignDiagonal_iff _).mpr ⟨ε ∘ Fin.castLE hj, fun i ↦ hε (Fin.castLE hj i), rfl⟩,
    prefixCols_mul_diagonal M ε hj⟩

/-- Summed projected variance across all leading column prefixes `W_{[1]}, …, W_{[k]}`. -/
def nestedPcaVariance {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    ℝ :=
  ∑ i : Fin k, pcaVariance X (prefixCols W (Nat.succ_le_of_lt i.2))

/-- Definitional expansion of `nestedPcaVariance`. -/
theorem nestedPcaVariance_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    nestedPcaVariance X W = ∑ i : Fin k, pcaVariance X (prefixCols W (Nat.succ_le_of_lt i.2)) := by
  rfl

/-- Nonnegativity of `nestedPcaVariance`. -/
theorem nestedPcaVariance_nonneg {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ nestedPcaVariance X W := by
  rw [nestedPcaVariance_def]; exact Finset.sum_nonneg fun i _ ↦ pcaVariance_nonneg X _

/-- Squared Frobenius-norm expansion `nestedPcaVariance X W = ∑ i, ‖X * W_{[i + 1]}‖ ^ 2`. -/
theorem nestedPcaVariance_eq_sum_frobenius_norm_sq {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    nestedPcaVariance X W = ∑ i : Fin k, ‖X * prefixCols W (Nat.succ_le_of_lt i.2)‖ ^ 2 := by
  rw [nestedPcaVariance_def]
  exact Finset.sum_congr rfl fun i _ ↦ pcaVariance_eq_frobenius_norm_sq X _

/-- Weighted diagonal formula: `nestedPcaVariance X W` weights the `j`-th latent variance
`(Wᵀ * (Xᵀ * X) * W) j j` by `(k - j)`. -/
theorem nestedPcaVariance_eq_weighted_sum_diag {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    nestedPcaVariance X W = ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * (Wᵀ * (Xᵀ * X) * W) j j := by
  rw [nestedPcaVariance_def]
  have hterm : ∀ i : Fin k, pcaVariance X (prefixCols W (Nat.succ_le_of_lt i.2)) =
      ∑ s : Fin (i.1 + 1), (Wᵀ * (Xᵀ * X) * W) (Fin.castLE (Nat.succ_le_of_lt i.2) s)
        (Fin.castLE (Nat.succ_le_of_lt i.2) s) := fun i ↦ by
    rw [pcaVariance_def, Matrix.trace]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [hterm]
  exact sum_fin_sum_prefix_eq_weighted_sum fun j ↦ (Wᵀ * (Xᵀ * X) * W) j j

/-- On the feasible set `W.IsOrthonormalCols`, `dendriticLoss` and `nestedPcaVariance` satisfy
`dendriticLoss X W = k * ‖X‖ ^ 2 - nestedPcaVariance X W`. -/
theorem dendriticLoss_eq_sub_nestedPcaVariance_of_isOrthonormalCols {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ} (hW : W.IsOrthonormalCols) :
    dendriticLoss X W = (k : ℝ) * ‖X‖ ^ 2 - nestedPcaVariance X W := by
  rw [dendriticLoss_def, nestedPcaVariance_def]
  have hterm : ∀ i : Fin k, mseLoss X (prefixCols W (Nat.succ_le_of_lt i.2)) =
      ‖X‖ ^ 2 - pcaVariance X (prefixCols W (Nat.succ_le_of_lt i.2)) := fun i ↦
    mseLoss_eq_sub_pcaVariance_of_isOrthonormalCols X
      (isOrthonormalCols_prefixCols hW (Nat.succ_le_of_lt i.2))
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Global upper bound of `nestedPcaVariance` over matrices with orthonormal columns:
`nestedPcaVariance X W ≤ ∑ j : Fin k, (k - j) * X.singularValue j ^ 2`. -/
theorem nestedPcaVariance_le_weighted_sum_sq_singularValues {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ} (hW : W.IsOrthonormalCols) :
    nestedPcaVariance X W ≤ ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2 := by
  rw [nestedPcaVariance_def]
  refine (Finset.sum_le_sum fun i _ ↦ pcaVariance_le_sum_sq_singularValues X
    (isOrthonormalCols_prefixCols hW (Nat.succ_le_of_lt i.2))).trans_eq ?_
  simpa only [Fin.val_castLE] using
    sum_fin_sum_prefix_eq_weighted_sum (fun j : Fin k ↦ X.singularValue j ^ 2)

/-- Attainment of the maximum nested projected variance at `prefixCols D.V hk * S` for any
sign-diagonal matrix `S`. -/
theorem nestedPcaVariance_prefixCols_mul_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiagonal S) :
    (prefixCols D.V hk * S).IsOrthonormalCols ∧
      nestedPcaVariance X (prefixCols D.V hk * S) =
        ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2 := by
  obtain ⟨hW, _⟩ := pcaVariance_prefixCols_mul_orthogonal hk hD hS.mem_orthogonalGroup
  refine ⟨hW, ?_⟩
  rw [nestedPcaVariance_def]
  have hterm : ∀ i : Fin k,
      pcaVariance X (prefixCols (prefixCols D.V hk * S) (Nat.succ_le_of_lt i.2)) =
        ∑ s : Fin (i.1 + 1), X.singularValue s ^ 2 := fun i ↦ by
    obtain ⟨S', hS', heq⟩ :=
      exists_signDiagonal_prefixCols_mul (prefixCols D.V hk) hS (Nat.succ_le_of_lt i.2)
    rw [heq, prefixCols_prefixCols]
    exact (pcaVariance_prefixCols_mul_orthogonal
      ((Nat.succ_le_of_lt i.2).trans hk) hD hS'.mem_orthogonalGroup).2
  simp_rw [hterm]
  simpa only [Fin.val_castLE] using
    sum_fin_sum_prefix_eq_weighted_sum (fun j : Fin k ↦ X.singularValue j ^ 2)

/-- Global maximum value of `nestedPcaVariance X` over `{W | W.IsOrthonormalCols}` when `k ≤ n`. -/
theorem isGreatest_nestedPcaVariance_of_isOrthonormalCols {N n k : ℕ} (hk : k ≤ n)
    (X : Matrix (Fin N) (Fin n) ℝ) :
    IsGreatest (nestedPcaVariance X '' {W : Matrix (Fin n) (Fin k) ℝ | W.IsOrthonormalCols})
      (∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  obtain ⟨hW, hval⟩ := nestedPcaVariance_prefixCols_mul_signDiagonal hk hD (isSignDiagonal_one k)
  exact ⟨⟨prefixCols D.V hk * 1, hW, hval⟩,
    by rintro _ ⟨W, hW', rfl⟩; exact nestedPcaVariance_le_weighted_sum_sq_singularValues X hW'⟩

end NestedVariance

/-! ### 2. Ordered PCA Main Theorem and Sign-Diagonal Uniqueness -/

section OrderedPCA

private lemma frobenius_norm_sq_sub_sum_sq_singularValues {N n m : ℕ} (hm : m ≤ n)
    (X : Matrix (Fin N) (Fin n) ℝ) :
    ‖X‖ ^ 2 - ∑ j : Fin m, X.singularValue j ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ j.1), X.singularValue j ^ 2 := by
  have hsplit : ∑ j : Fin n, X.singularValue j ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), X.singularValue j ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ j.1), X.singularValue j ^ 2 := by
    have hnot : Finset.univ.filter (fun j : Fin n ↦ m ≤ j.1) =
        Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m) := by ext j; simp
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  have hhead : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), X.singularValue j ^ 2 =
      ∑ j : Fin m, X.singularValue j ^ 2 :=
    Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa only using congrArg Fin.val h))
      (fun j _ ↦ ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [frobenius_norm_sq_eq_sum_sq_singularValues X, hsplit, hhead, add_sub_cancel_left]

/-- Universal lower bound for `dendriticLoss` over all unconstrained weight matrices
`W : Matrix (Fin n) (Fin k) ℝ`. -/
theorem dendriticLoss_ge_opt {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    ∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2) ≤ dendriticLoss X W := by
  rw [dendriticLoss_def]
  exact Finset.sum_le_sum fun i _ ↦ mseLoss_ge_tail_sum_sq_singularValues X _

/-- Algebraic identity relating the minimum dendritic loss to the weighted singular-value sum
`∑ j : Fin k, (k - j) * X.singularValue j ^ 2`. -/
theorem dendriticLoss_opt_eq_sub_weighted_sum {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ) :
    (∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) =
      (k : ℝ) * ‖X‖ ^ 2 - ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  simpa only [Fin.val_castLE] using
    sum_fin_sum_prefix_eq_weighted_sum (fun j : Fin k ↦ X.singularValue j ^ 2)

/-- Residual tail-sum representation of the minimum dendritic loss when `k ≤ n`. -/
theorem dendriticLoss_opt_eq_sum_tail_singularValues {N n k : ℕ} (hk : k ≤ n)
    (X : Matrix (Fin N) (Fin n) ℝ) :
    (∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1),
        X.singularValue j ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦
    frobenius_norm_sq_sub_sum_sq_singularValues ((Nat.succ_le_of_lt i.2).trans hk) X

/-- Exact attainment of the global minimum of `dendriticLoss` at `prefixCols D.V hk * S` for
every sign-diagonal matrix `S`. -/
theorem dendriticLoss_prefixCols_mul_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiagonal S) :
    dendriticLoss X (prefixCols D.V hk * S) =
      ∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2) := by
  obtain ⟨hW, hvar⟩ := nestedPcaVariance_prefixCols_mul_signDiagonal hk hD hS
  rw [dendriticLoss_eq_sub_nestedPcaVariance_of_isOrthonormalCols X hW, hvar,
    dendriticLoss_opt_eq_sub_weighted_sum]

/-- Global minimum of `dendriticLoss X` over `Matrix (Fin n) (Fin k) ℝ` when `k ≤ n`. -/
theorem isLeast_dendriticLoss {N n k : ℕ} (hk : k ≤ n) (X : Matrix (Fin N) (Fin n) ℝ) :
    IsLeast (Set.range (dendriticLoss X : Matrix (Fin n) (Fin k) ℝ → ℝ))
      (∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  exact ⟨⟨prefixCols D.V hk * 1,
    dendriticLoss_prefixCols_mul_signDiagonal hk hD (isSignDiagonal_one k)⟩,
    by rintro _ ⟨W, rfl⟩; exact dendriticLoss_ge_opt X W⟩

private lemma prefix_mseLoss_eq_opt_of_dendriticLoss_eq_opt {N n k : ℕ}
    {X : Matrix (Fin N) (Fin n) ℝ} {W : Matrix (Fin n) (Fin k) ℝ}
    (hopt : dendriticLoss X W =
      ∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2)) (i : Fin k) :
    mseLoss X (prefixCols W (Nat.succ_le_of_lt i.2)) =
      ‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2 := by
  rw [dendriticLoss_def] at hopt
  have hsub : ∑ m : Fin k, (mseLoss X (prefixCols W (Nat.succ_le_of_lt m.2)) -
      (‖X‖ ^ 2 - ∑ j : Fin (m.1 + 1), X.singularValue j ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, hopt, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    sub_nonneg.mpr (mseLoss_ge_tail_sum_sq_singularValues X _)).mp hsub i (Finset.mem_univ i)
  linarith

/-- Solution-set equivalence between unconstrained minimization of `dendriticLoss X` and
orthonormal-column maximization of `nestedPcaVariance X` under the rank condition `k ≤ X.rank`. -/
theorem dendriticLoss_minimizer_iff_nestedPcaVariance_maximizer {N n k : ℕ}
    {X : Matrix (Fin N) (Fin n) ℝ} (hrank : k ≤ X.rank) (W : Matrix (Fin n) (Fin k) ℝ) :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, dendriticLoss X W ≤ dendriticLoss X W') ↔
      (W.IsOrthonormalCols ∧ ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        W'.IsOrthonormalCols → nestedPcaVariance X W' ≤ nestedPcaVariance X W) := by
  have hk_n : k ≤ n := hrank.trans (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  obtain ⟨⟨W₀, hW₀⟩, _⟩ := isLeast_dendriticLoss hk_n X
  obtain ⟨⟨W₁, hW₁_orth, hW₁_val⟩, _⟩ := isGreatest_nestedPcaVariance_of_isOrthonormalCols hk_n X
  have hmin_iff : (∀ W' : Matrix (Fin n) (Fin k) ℝ, dendriticLoss X W ≤ dendriticLoss X W') ↔
      dendriticLoss X W = ∑ i : Fin k, (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2) :=
    ⟨fun h ↦ le_antisymm (hW₀ ▸ h W₀) (dendriticLoss_ge_opt X W),
      fun h W' ↦ h.symm ▸ dendriticLoss_ge_opt X W'⟩
  have hmax_iff : (W.IsOrthonormalCols ∧ ∀ W' : Matrix (Fin n) (Fin k) ℝ,
        W'.IsOrthonormalCols → nestedPcaVariance X W' ≤ nestedPcaVariance X W) ↔
      (W.IsOrthonormalCols ∧ nestedPcaVariance X W =
        ∑ j : Fin k, ((k - j.1 : ℕ) : ℝ) * X.singularValue j ^ 2) :=
    ⟨fun ⟨hW, h⟩ ↦ ⟨hW, le_antisymm (nestedPcaVariance_le_weighted_sum_sq_singularValues X hW)
      (hW₁_val ▸ h W₁ hW₁_orth)⟩,
      fun ⟨hW, h⟩ ↦ ⟨hW, fun W' hW' ↦
        h ▸ nestedPcaVariance_le_weighted_sum_sq_singularValues X hW'⟩⟩
  rw [hmin_iff, hmax_iff]
  constructor
  · intro hopt
    have hW_orth : W.IsOrthonormalCols := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [Matrix.isOrthonormalCols_iff]; ext a _; exact Fin.elim0 a
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hlast := prefix_mseLoss_eq_opt_of_dendriticLoss_eq_opt hopt ⟨k', Nat.lt_succ_self k'⟩
        rw [prefixCols_self W] at hlast
        exact (mseLoss_minimizer_isProjector_and_isOrthonormalCols hrank
          (fun W' ↦ hlast.symm ▸ mseLoss_ge_tail_sum_sq_singularValues X W')).2.2
    refine ⟨hW_orth, ?_⟩
    linarith [dendriticLoss_eq_sub_nestedPcaVariance_of_isOrthonormalCols X hW_orth,
      dendriticLoss_opt_eq_sub_weighted_sum X (k := k)]
  · rintro ⟨hW_orth, hvar⟩
    rw [dendriticLoss_eq_sub_nestedPcaVariance_of_isOrthonormalCols X hW_orth, hvar,
      dendriticLoss_opt_eq_sub_weighted_sum]

/-- Every upper-triangular orthogonal matrix is a sign-diagonal matrix (`±1` on the main diagonal
and `0` off the diagonal). -/
theorem isSignDiagonal_of_mem_orthogonalGroup_of_upperTriangular {k : ℕ}
    {C : Matrix (Fin k) (Fin k) ℝ} (hC : C ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hup : ∀ i j : Fin k, j < i → C i j = 0) : IsSignDiagonal C := by
  have hcol : ∀ j : Fin k, ∑ i : Fin k, C i j ^ 2 = 1 := fun j ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hC) j) j
  have hrow : ∀ i : Fin k, ∑ j : Fin k, C i j ^ 2 = 1 := fun i ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, ← sq] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hC) i) i
  have hdiag : ∀ m : ℕ, ∀ hm : m < k,
      let a : Fin k := ⟨m, hm⟩
      (C a a = 1 ∨ C a a = -1) ∧ ∀ b : Fin k, b ≠ a → C a b = 0 := by
    intro m; induction m using Nat.strong_induction_on with | _ m ih =>
    intro hm
    let a : Fin k := ⟨m, hm⟩
    have hcol_off : ∀ i : Fin k, i ≠ a → C i a = 0 := fun i hia ↦ by
      rcases lt_trichotomy i a with hlt | heq | hgt
      · exact (ih i.1 hlt i.2).2 a hia.symm
      · exact absurd heq hia
      · exact hup i a hgt
    have hCaa_sq : C a a ^ 2 = 1 := by
      have h1 := hcol a
      rwa [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hcol_off i hia])
        (fun h ↦ absurd (Finset.mem_univ a) h)] at h1
    refine ⟨sq_eq_one_iff.mp hCaa_sq, fun b hba ↦ ?_⟩
    have hrow_a := hrow a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hCaa_sq] at hrow_a
    have herase : ∑ j ∈ Finset.univ.erase a, C a j ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (C a j)).mp herase b
        (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩))
  rw [isSignDiagonal_iff]
  refine ⟨fun i ↦ C i i, fun i ↦ (hdiag i.1 i.2).1, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]; exact (hdiag i.1 i.2).2 j (Ne.symm hij)

/-- Complete characterization of global minimizers of `dendriticLoss`: under `k ≤ n`, strict
ordering and positivity of the top `k` singular values, and the boundary gap `s_{k+1} < s_k`
(when `1 ≤ k < n`), a matrix `W` globally minimizes `dendriticLoss X` iff `W = V_{[k]} * S` for
some sign-diagonal matrix `S`. -/
theorem dendriticLoss_eq_min_iff_exists_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, dendriticLoss X W ≤ dendriticLoss X W') ↔
      ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiagonal S ∧ W = prefixCols D.V hk * S := by
  constructor
  · intro hmin
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨1, isSignDiagonal_one 0, by ext _ j; exact Fin.elim0 j⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hV_val := dendriticLoss_prefixCols_mul_signDiagonal hk hD (isSignDiagonal_one (k' + 1))
    have hopt : dendriticLoss X W =
        ∑ i : Fin (k' + 1), (‖X‖ ^ 2 - ∑ j : Fin (i.1 + 1), X.singularValue j ^ 2) :=
      le_antisymm (hV_val ▸ hmin _) (dendriticLoss_ge_opt X W)
    have hstep_gap : ∀ m : Fin (k' + 1),
        X.singularValue (m.1 + 1) < X.singularValue ((m.1 + 1) - 1) := fun m ↦ by
      simp only [Nat.add_sub_cancel]
      by_cases hmk : m.1 + 1 < k' + 1
      · exact hstrict m ⟨m.1 + 1, hmk⟩ (Nat.lt_succ_self m.1)
      · have hm_eq : m.1 + 1 = k' + 1 := by omega
        have hm_val : m.1 = k' := by omega
        rcases lt_or_eq_of_le hk with hkn | hkn
        · simpa only [hm_eq, hm_val, Nat.add_sub_cancel] using hgap hkn (by omega)
        · have hr : X.rank ≤ n := by simpa only [Fintype.card_fin] using X.rank_le_card_width
          rw [Matrix.singularValue_eq_zero_of_rank_le (by omega : X.rank ≤ m.1 + 1)]
          exact hpos m
    have hprefix_orth : ∀ m : Fin (k' + 1),
        ∃ Q ∈ Matrix.orthogonalGroup (Fin (m.1 + 1)) ℝ,
          prefixCols W (Nat.succ_le_of_lt m.2) =
            prefixCols D.V ((Nat.succ_le_of_lt m.2).trans hk) * Q := fun m ↦ by
      have hm_val := prefix_mseLoss_eq_opt_of_dendriticLoss_eq_opt hopt m
      exact (mseLoss_eq_min_iff_exists_orthogonal ((Nat.succ_le_of_lt m.2).trans hk)
        (Nat.succ_pos m.1) hD (hstep_gap m)).mp
        (fun W' ↦ hm_val.symm ▸ mseLoss_ge_tail_sum_sq_singularValues X W')
    let m_last : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
    obtain ⟨C, hC_orth, hC_eq⟩ := hprefix_orth m_last
    have hW_eq : W = prefixCols D.V hk * C := by
      have h1 : prefixCols W (Nat.succ_le_of_lt m_last.2) = W := prefixCols_self W
      rwa [h1] at hC_eq
    obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
    have hV_orth : D.V.IsOrthonormalCols :=
      Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVmem)
    have hVk_orth : (prefixCols D.V hk).IsOrthonormalCols :=
      isOrthonormalCols_prefixCols hV_orth hk
    have hC_up : ∀ i j : Fin (k' + 1), j < i → C i j = 0 := by
      intro i j hjlt
      obtain ⟨Qj, _, hQj_eq⟩ := hprefix_orth j
      have hj_le : j.1 + 1 ≤ k' + 1 := Nat.succ_le_of_lt j.2
      have hmul := congrArg ((prefixCols D.V hk)ᵀ * ·) hQj_eq
      rw [hW_eq, prefixCols_mul_right (prefixCols D.V hk) C hj_le, ← Matrix.mul_assoc,
        Matrix.isOrthonormalCols_iff.mp hVk_orth, Matrix.one_mul, ← Matrix.mul_assoc,
        transpose_prefixCols_mul_prefixCols hV_orth hk (hj_le.trans hk)] at hmul
      have hentry := congrFun (congrFun hmul i) ⟨j.1, Nat.lt_succ_self j.1⟩
      have hlhs : prefixCols C hj_le i ⟨j.1, Nat.lt_succ_self j.1⟩ = C i j := by simp
      rw [hlhs, Matrix.mul_apply] at hentry
      refine hentry.trans (Finset.sum_eq_zero fun b _ ↦ ?_)
      have hne : i.1 ≠ b.1 := by
        have : b.1 ≤ j.1 := Nat.lt_succ_iff.mp b.2
        have : j.1 < i.1 := hjlt
        omega
      simp [hne]
    exact ⟨C, isSignDiagonal_of_mem_orthogonalGroup_of_upperTriangular hC_orth hC_up, hW_eq⟩
  · rintro ⟨S, hS, rfl⟩ W'
    rw [dendriticLoss_prefixCols_mul_signDiagonal hk hD hS]; exact dendriticLoss_ge_opt X W'

/-- Ordered PCA minimizer characterization under the distinct-nonzero-singular-values hypothesis
(`∀ i < j, 0 < s_i → s_j < s_i`) and positivity of the top `k` singular values. -/
theorem dendriticLoss_eq_min_iff_of_distinct_pos_singularValues {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hdist : ∀ i j : Fin n, i < j → 0 < X.singularValue i → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i) {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ, dendriticLoss X W ≤ dendriticLoss X W') ↔
      ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiagonal S ∧ W = prefixCols D.V hk * S := by
  refine dendriticLoss_eq_min_iff_exists_signDiagonal hk hD
    (fun i j hij ↦ hdist (Fin.castLE hk i) (Fin.castLE hk j) hij (hpos i)) hpos fun hkn hk1 ↦ ?_
  have hlt : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hkn⟩ := by simp only [Fin.lt_def]; omega
  exact hdist ⟨k - 1, by omega⟩ ⟨k, hkn⟩ hlt (hpos ⟨k - 1, by omega⟩)

end OrderedPCA

/-! ### 3. Mean-Centered Affine Autoencoder and Linear Dendritic Equivalence -/

section AffineAutoencoder

/-- Exact Pythagorean bias decomposition for a linear autoencoder with encoder bias `bEnc` and
decoder bias `bDec` on mean-centered data (`∀ c, ∑ r, X r c = 0`). -/
theorem affineAutoencoder_mse_eq_mseLoss_add_bias {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (hmean : ∀ c : Fin n, ∑ r : Fin N, X r c = 0)
    (W : Matrix (Fin n) (Fin k) ℝ) (bEnc : Fin k → ℝ) (bDec : Fin n → ℝ) :
    ‖X - ((X * W + Matrix.of fun _ j ↦ bEnc j) * Wᵀ + Matrix.of fun _ c ↦ bDec c)‖ ^ 2 =
      mseLoss X W + (N : ℝ) * ∑ c : Fin n, ((W *ᵥ bEnc) c + bDec c) ^ 2 := by
  set B : Matrix (Fin N) (Fin n) ℝ :=
    (X * W + Matrix.of fun (_ : Fin N) j ↦ bEnc j) * Wᵀ + Matrix.of fun (_ : Fin N) c ↦ bDec c
  let R : Matrix (Fin N) (Fin n) ℝ := X - X * W * Wᵀ
  let v : Fin n → ℝ := fun c ↦ (W *ᵥ bEnc) c + bDec c
  have hentry : ∀ (r : Fin N) (c : Fin n), (X - B) r c = R r c - v c := fun r c ↦ by
    have hbias : ((Matrix.of fun (_ : Fin N) j ↦ bEnc j) * Wᵀ) r c = (W *ᵥ bEnc) c := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hB : B r c = (X * W * Wᵀ) r c + (W *ᵥ bEnc) c + bDec c := by
      simp only [B, Matrix.add_mul, Matrix.add_apply, hbias, Matrix.of_apply]
    simp only [R, v, Matrix.sub_apply, hB]; ring
  have hR_mean : ∀ c : Fin n, ∑ r : Fin N, R r c = 0 := fun c ↦ by
    have hXWW : ∑ r : Fin N, (X * W * Wᵀ) r c = 0 := by
      simp_rw [Matrix.mul_assoc X W Wᵀ, Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [← Finset.sum_mul, hmean s, zero_mul]
    simp only [R, Matrix.sub_apply, Finset.sum_sub_distrib, hmean c, hXWW, sub_self]
  rw [mseLoss_eq_transpose, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [hentry]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin N))), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hexp : ∑ r : Fin N, (R r c - v c) * (R r c - v c) =
      (∑ r : Fin N, R r c * R r c) - 2 * v c * (∑ r : Fin N, R r c) + ∑ _r : Fin N, v c ^ 2 := by
    rw [Finset.mul_sum]
    have hlin : ∀ r : Fin N, (R r c - v c) * (R r c - v c) =
        R r c * R r c - 2 * v c * R r c + v c ^ 2 := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hR_mean c, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- For mean-centered data, omitting encoder and decoder biases never increases reconstruction
MSE, and zero biases achieve equality. -/
theorem mseLoss_le_affineAutoencoder_mse {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (hmean : ∀ c : Fin n, ∑ r : Fin N, X r c = 0)
    (W : Matrix (Fin n) (Fin k) ℝ) (bEnc : Fin k → ℝ) (bDec : Fin n → ℝ) :
    mseLoss X W ≤
      ‖X - ((X * W + Matrix.of fun _ j ↦ bEnc j) * Wᵀ + Matrix.of fun _ c ↦ bDec c)‖ ^ 2 ∧
    ‖X - ((X * W + Matrix.of fun _ _ ↦ (0 : ℝ)) * Wᵀ + Matrix.of fun _ _ ↦ (0 : ℝ))‖ ^ 2 =
      mseLoss X W := by
  refine ⟨?_, ?_⟩
  · rw [affineAutoencoder_mse_eq_mseLoss_add_bias X hmean W bEnc bDec]
    linarith [mul_nonneg (Nat.cast_nonneg N)
      (Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) ↦ sq_nonneg ((W *ᵥ bEnc) c + bDec c))]
  · rw [mseLoss_eq_transpose]; congr 2; ext r c; simp [Matrix.mul_apply]

/-- Minimizing the linear dendritic autoencoder objective `∑ i, ‖X - linearDendriticRecon …‖ ^ 2`
characterizes the ordered principal components `prefixCols D.V hk * S` (`IsSignDiagonal S`). -/
theorem linearAutoencoder_dendritic_eq_min_iff_exists_signDiagonal {N n k : ℕ} (hk : k ≤ n)
    {D : Matrix.FullSVD N n} {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X)
    (hstrict : ∀ i j : Fin k, i < j → X.singularValue j < X.singularValue i)
    (hpos : ∀ i : Fin k, 0 < X.singularValue i)
    (hgap : k < n → 1 ≤ k → X.singularValue k < X.singularValue (k - 1))
    {W : Matrix (Fin n) (Fin k) ℝ} :
    (∀ W' : Matrix (Fin n) (Fin k) ℝ,
        (∑ i : Fin k, ‖X - linearDendriticRecon X W (i.1 + 1)‖ ^ 2) ≤
          ∑ i : Fin k, ‖X - linearDendriticRecon X W' (i.1 + 1)‖ ^ 2) ↔
      ∃ S : Matrix (Fin k) (Fin k) ℝ, IsSignDiagonal S ∧ W = prefixCols D.V hk * S := by
  simp_rw [← dendriticLoss_eq_linearAutoencoder]
  exact dendriticLoss_eq_min_iff_exists_signDiagonal hk hD hstrict hpos hgap

end AffineAutoencoder

/-! ### 4. Eckart–Young Covariance Eigenvalue Lower Bounds and Full Dendritic Residual -/

section DendriticLowerBounds

/-- Eckart–Young residual variance lower bound: for any matrix `Xhat : Matrix (Fin N) (Fin n) ℝ`
of rank at most `k`, the squared Frobenius error `‖X - Xhat‖ ^ 2` is bounded below by the tail sum
of covariance eigenvalues `∑_{j ≥ k} X.singularValue j ^ 2`. -/
theorem tail_sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {Xhat : Matrix (Fin N) (Fin n) ℝ} (hXhat : Xhat.rank ≤ k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), X.singularValue j ^ 2 ≤ ‖X - Xhat‖ ^ 2 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Xhatᵀ.toEuclideanLin
  have hr_eq : Module.finrank ℝ S = Xhat.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin Xhatᵀ).symm.trans (Matrix.rank_transpose Xhat)
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormalBasisMatrix_submodule S
  let P : Matrix (Fin n) (Fin n) ℝ := Q * Qᵀ
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP_idem : P * P = P := by
    calc
      P * P = Q * (Qᵀ * Q) * Qᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
  have hP_XhatT : P * Xhatᵀ = Xhatᵀ := by
    have hPQ : P * Q = Q := by
      calc
        P * Q = Q * (Qᵀ * Q) := by simp only [P, Matrix.mul_assoc]
        _ = Q := by rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hmem : Xhatᵀ.toEuclideanLin x ∈ LinearMap.range Q.toEuclideanLin := by
      rw [hrange]
      exact ⟨x, rfl⟩
    rcases hmem with ⟨y, hy⟩
    have hcomp1 : (P * Xhatᵀ).toEuclideanLin x = P.toEuclideanLin (Xhatᵀ.toEuclideanLin x) := by
      ext i
      exact (congrFun (Matrix.mulVec_mulVec x.ofLp P Xhatᵀ) i).symm
    have hcomp2 : (P * Q).toEuclideanLin y = P.toEuclideanLin (Q.toEuclideanLin y) := by
      ext i
      exact (congrFun (Matrix.mulVec_mulVec y.ofLp P Q) i).symm
    rw [hcomp1, ← hy, ← hcomp2, hPQ]
  have hXhat_P : Xhat * P = Xhat := by
    have ht := congrArg Matrix.transpose hP_XhatT
    simpa only [Matrix.transpose_mul, hP_symm, Matrix.transpose_transpose] using ht
  have hP_1P : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  let A : Matrix (Fin N) (Fin n) ℝ := X * (1 - P)
  let B : Matrix (Fin N) (Fin n) ℝ := (X - Xhat) * P
  have hsplit_X : X - Xhat = A + B := by
    simp only [A, B, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hXhat_P]
    abel
  have hnorm_eq_tr : ∀ M : Matrix (Fin N) (Fin n) ℝ, ‖M‖ ^ 2 = (Mᵀ * M).trace := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hAB : (Aᵀ * B).trace = 0 := by
    have h1P_symm : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
    calc
      (Aᵀ * B).trace = (((1 - P) * Xᵀ * (X - Xhat)) * P).trace := by
        simp only [A, B, Matrix.transpose_mul, h1P_symm, Matrix.mul_assoc]
      _ = (P * ((1 - P) * Xᵀ * (X - Xhat))).trace := Matrix.trace_mul_comm _ P
      _ = ((P * (1 - P)) * (Xᵀ * (X - Xhat))).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP_1P, Matrix.zero_mul, Matrix.trace_zero]
  have hBA : (Bᵀ * A).trace = 0 := by
    have htr : (Bᵀ * A).trace = ((Aᵀ * B)ᵀ).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, Matrix.trace_transpose, hAB]
  have hpyth : ‖X - Xhat‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [hsplit_X, hnorm_eq_tr (A + B), hnorm_eq_tr A, hnorm_eq_tr B,
      Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hAB, hBA]
    ring
  have hmse_eq : mseLoss X Q = ‖A‖ ^ 2 := by
    rw [mseLoss_eq_transpose]
    congr 2
    simp only [A, P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hr_le_k : Module.finrank ℝ S ≤ k := hr_eq ▸ hXhat
  have hr_le_n : Module.finrank ℝ S ≤ n :=
    hr_eq ▸ (by simpa only [Fintype.card_fin] using Xhat.rank_le_card_width)
  have hsub_filter :
      Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1) ⊆
        Finset.univ.filter (fun j : Fin n ↦ Module.finrank ℝ S ≤ j.1) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr_le_k.trans (Finset.mem_filter.mp hj).2⟩
  have htail_le :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), X.singularValue j ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Module.finrank ℝ S ≤ j.1),
          X.singularValue j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_filter fun _ _ _ ↦ sq_nonneg _
  have hmse_ge := mseLoss_ge_tail_sum_sq_singularValues X Q
  rw [frobenius_norm_sq_sub_sum_sq_singularValues hr_le_n X] at hmse_ge
  linarith [htail_le, hmse_ge, hmse_eq, hpyth, sq_nonneg ‖B‖]

/-- The tail sum `∑_{j ≥ k} X.singularValue j ^ 2` is strictly positive iff `k < X.rank`. -/
theorem tail_sum_sq_singularValues_pos_iff_lt_rank {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ) :
    (0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), X.singularValue j ^ 2) ↔
      k < X.rank := by
  constructor
  · intro hpos
    by_contra hnot
    have hle : X.rank ≤ k := not_lt.mp hnot
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), X.singularValue j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [Matrix.singularValue_eq_zero_of_rank_le (hle.trans (Finset.mem_filter.mp hj).2)]
    linarith
  · intro hlt
    have hkn : k < n :=
      lt_of_lt_of_le hlt (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
    exact lt_of_lt_of_le (sq_pos_of_pos (Matrix.singularValue_pos_of_lt_rank hlt))
      (Finset.single_le_sum (f := fun j : Fin n ↦ X.singularValue j ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨k, hkn⟩ : Fin n), le_rfl⟩))

/-- `k < X.rank` holds iff the rows of `X` do not lie in any subspace
`S : Submodule ℝ (EuclideanSpace ℝ (Fin n))` of dimension at most `k`. -/
theorem lt_rank_iff_not_exists_subspace_finrank_le_rows {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) :
    k < X.rank ↔ ¬ ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ S ≤ k ∧ ∀ r : Fin N, WithLp.toLp 2 (X r) ∈ S := by
  rw [← not_le]
  refine not_congr ?_
  have hrow_eq : ∀ r : Fin N,
      Xᵀ.toEuclideanLin (EuclideanSpace.single r 1) = WithLp.toLp 2 (X r) := fun r ↦ by
    ext c; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
  constructor
  · intro hle
    refine ⟨LinearMap.range Xᵀ.toEuclideanLin, ?_, fun r ↦ ⟨EuclideanSpace.single r 1, hrow_eq r⟩⟩
    rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose]
  · rintro ⟨S, hS_dim, hrows⟩
    have hrange_le : LinearMap.range Xᵀ.toEuclideanLin ≤ S := by
      rintro _ ⟨y, rfl⟩
      have hy : y = ∑ r : Fin N, y.ofLp r • EuclideanSpace.single r (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      exact Submodule.sum_mem _ fun r _ ↦ by
        rw [map_smul, hrow_eq r]; exact Submodule.smul_mem _ _ (hrows r)
    calc
      X.rank = Xᵀ.rank := (Matrix.rank_transpose X).symm
      _ = Module.finrank ℝ (LinearMap.range Xᵀ.toEuclideanLin) :=
            Matrix.rank_eq_finrank_range_toEuclideanLin Xᵀ
      _ ≤ Module.finrank ℝ S := Submodule.finrank_mono hrange_le
      _ ≤ k := hS_dim

/-- Combined strict-positivity equivalence for the residual variance bound: the tail eigenvalue
sum `∑_{j ≥ k} X.singularValue j ^ 2` is strictly positive iff `k < X.rank` iff the rows of `X`
do not lie inside any subspace of dimension at most `k`. -/
theorem tail_sum_sq_singularValues_pos_iff_rows_not_in_subspace {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) :
    (0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), X.singularValue j ^ 2) ↔
      ¬ ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ S ≤ k ∧ ∀ r : Fin N, WithLp.toLp 2 (X r) ∈ S :=
  (tail_sum_sq_singularValues_pos_iff_lt_rank X).trans
    (lt_rank_iff_not_exists_subspace_finrank_le_rows X)

/-- Stage-wise dendritic reconstruction lower bound via Eckart–Young: for `i ≤ k`, the `i`-th
dendritic reconstruction error satisfies `∑_{j ≥ i} s_j ^ 2 ≤ ‖X - linearDendriticRecon X W i‖^2`.
-/
theorem tail_sum_sq_singularValues_le_linearDendriticRecon_sq {N n k i : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ) (hi : i ≤ k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j.1), X.singularValue j ^ 2 ≤
      ‖X - linearDendriticRecon X W i‖ ^ 2 := by
  refine tail_sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X ?_
  rw [linearDendriticRecon_eq_prefixCols X W hi]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa only [Fintype.card_fin] using (X * prefixCols W hi).rank_le_card_width)

/-- Full `k = n` dendritic lower bound: for any `W : Matrix (Fin n) (Fin n) ℝ`, `dendriticLoss X W`
is bounded below by `∑ i : Fin n, ∑_{j ≥ i + 1} X.singularValue j ^ 2`, which is strictly positive
iff `1 < X.rank`. -/
theorem dendriticLoss_full_ge_double_sum_singularValues {N n : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1),
        X.singularValue j ^ 2) ≤ dendriticLoss X W ∧
    ((0 < ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1),
        X.singularValue j ^ 2) ↔ 1 < X.rank) := by
  refine ⟨?_, ?_⟩
  · rw [dendriticLoss_eq_linearAutoencoder]
    exact Finset.sum_le_sum fun i _ ↦
      tail_sum_sq_singularValues_le_linearDendriticRecon_sq X W (Nat.succ_le_of_lt i.2)
  · constructor
    · intro hpos
      by_contra hnot
      have hle : X.rank ≤ 1 := not_lt.mp hnot
      have hzero : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1),
          X.singularValue j ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
          have : i.1 + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
          simp [Matrix.singularValue_eq_zero_of_rank_le (by omega : X.rank ≤ j.1)]
      linarith
    · intro hlt
      have hn : 1 < n :=
        lt_of_lt_of_le hlt (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
      let i₀ : Fin n := ⟨0, by omega⟩
      exact lt_of_lt_of_le ((tail_sum_sq_singularValues_pos_iff_lt_rank X).mpr hlt)
        (Finset.single_le_sum
          (f := fun i : Fin n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1),
            X.singularValue j ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

/-- Although `dendriticLoss X D.V` is strictly positive whenever `1 < X.rank`, the final (`n`-th)
dendritic reconstruction `linearDendriticRecon X D.V n` equals `X` with zero reconstruction
error. -/
theorem linearDendriticRecon_full_eq_self {N n : ℕ} {D : Matrix.FullSVD N n}
    {X : Matrix (Fin N) (Fin n) ℝ} (hD : D.IsFullSVD X) :
    linearDendriticRecon X D.V n = X ∧ ‖X - linearDendriticRecon X D.V n‖ ^ 2 = 0 := by
  obtain ⟨_, hVmem, _, _, _⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVmem
  have hrec : linearDendriticRecon X D.V n = X := by
    rw [linearDendriticRecon_eq_prefixCols X D.V le_rfl, prefixCols_self, Matrix.mul_assoc, hVVt,
      Matrix.mul_one]
  refine ⟨hrec, ?_⟩
  rw [hrec, sub_self, norm_zero, zero_pow two_ne_zero]

end DendriticLowerBounds

end Papers.arxiv_2607_05653
