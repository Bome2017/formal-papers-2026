module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.Concentration.MatrixBernstein.Rectangular
public import Papers.arxiv_2610_13951.MinimalCompletion

import Mathlib.Probability.Moments.SubGaussian

/-!
# Robust Closure-Rank and Finite-Sample Concentration Certificates

Formalization under standard Lean axioms of the noise-stable minimal-completion certificate,
the entrywise Hoeffding–Frobenius sampling certificate, and the rectangular Matrix-Bernstein
structured sampling certificate of Maxim V. Churilov, *Predictive Holonomy and Minimal Completion
of Coarse Dynamics* (`arXiv:2610.13951v1`).

## Main declarations

* Deterministic Weyl perturbation and blockwise operator-norm bounds:
  `singularValue_gt_implies_le_closureRank`,
  `singularValue_gt_implies_le_card_of_linearCompletion`,
  `threshold_rank_eq_closureRank_of_singularGap`,
  `spectralNorm_blockHankel_sub_le_sqrt_mul`,
  `depthZeroChain_robust_rank_witness`.
* Scalar channel Hankel submatrices and entrywise Hoeffding–Frobenius concentration:
  `CoarseMarkovChain.scalarHankel`,
  `CoarseMarkovChain.rank_scalarHankel_le_blockHankel`,
  `CoarseMarkovChain.rank_scalarHankel_le_closureRank`,
  `CoarseMarkovChain.rank_scalarHankel_le_card_of_linearCompletion`,
  `entrywise_hoeffding_frobenius_probReal_le`,
  `entrywise_closureRank_lower_bound`,
  `entrywise_sampling_certificate`.
* Structured rectangular Matrix-Bernstein sampling certificates:
  `matrix_bernstein_probReal_spectralNorm_le`,
  `matrix_bernstein_closure_certificate`,
  `blockHankel_matrix_bernstein_certificate`.

## Source correspondence

* `additional_results.tex` (`arXiv:2610.13951v1`):
  - `\label{thm:robust-closure-rank}`: `singularValue_gt_implies_le_closureRank`,
    `singularValue_gt_implies_le_card_of_linearCompletion`,
    `threshold_rank_eq_closureRank_of_singularGap`.
  - Lines 38–44 (blockwise Cauchy–Schwarz bound `ε ≤ √(pq) δ`):
    `spectralNorm_blockHankel_sub_le_sqrt_mul`.
* `frontier_results.tex` (`arXiv:2610.13951v1`):
  - `\label{thm:frontier-holonomy-samples}`: `entrywise_hoeffding_frobenius_probReal_le`,
    `entrywise_closureRank_lower_bound`, `entrywise_sampling_certificate`.
* `final_results.tex` (`arXiv:2610.13951v1`):
  - `\label{thm:final-holonomy-matrix-bernstein}`: `matrix_bernstein_probReal_spectralNorm_le`,
    `matrix_bernstein_closure_certificate`, `blockHankel_matrix_bernstein_certificate`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2610_13951

noncomputable section

/-! ### 1. Noise-stable minimal-completion certificate and blockwise Cauchy–Schwarz -/

section WeylHelpers

private lemma rank_ge_of_singularValue_gt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {H Hhat : Matrix m n ℝ} {ε : ℝ} (hpert : Matrix.spectralNorm (Hhat - H) ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) (hσ : ε < Hhat.singularValue (k - 1)) : k ≤ H.rank := by
  have hweyl := (abs_le.mp (Matrix.abs_singularValue_sub_le Hhat H (k - 1))).2
  have hlt : k - 1 < H.rank := (Matrix.singularValue_pos_iff H (k - 1)).mp (by linarith)
  omega

private lemma threshold_singularValue_recovery {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {H Hhat : Matrix m n ℝ} {r : ℕ} (hrk : H.rank = r) (hr : 0 < r)
    {ε τ : ℝ} (hpert : Matrix.spectralNorm (Hhat - H) ≤ ε)
    (hτ : τ ∈ Set.Ioo ε (H.singularValue (r - 1) - ε)) {d : ℕ} (hrd : r ≤ d) :
    τ < Hhat.singularValue (r - 1) ∧ Hhat.singularValue r ≤ τ ∧
      (Finset.univ.filter fun j : Fin d ↦ τ < Hhat.singularValue j).card = r := by
  rcases hτ with ⟨hετ, hτ_upper⟩
  have hlower : ∀ j : ℕ, j < r → τ < Hhat.singularValue j := fun j hj ↦ by
    have hant : H.singularValue (r - 1) ≤ H.singularValue j := H.singularValue_antitone (by omega)
    have hweyl := (abs_le.mp (Matrix.abs_singularValue_sub_le Hhat H j)).1
    linarith
  have hupper : ∀ j : ℕ, r ≤ j → Hhat.singularValue j ≤ ε := fun j hj ↦ by
    have hzero : H.singularValue j = 0 := Matrix.singularValue_eq_zero_of_rank_le (hrk ▸ hj)
    have hweyl := (abs_le.mp (Matrix.abs_singularValue_sub_le Hhat H j)).2
    linarith
  have hiff : ∀ j : Fin d, τ < Hhat.singularValue j ↔ (j : ℕ) < r := fun j ↦
    ⟨fun hj ↦ by by_contra hge; linarith [hupper j (Nat.not_lt.mp hge)], hlower j⟩
  have himg : (Finset.univ.filter fun j : Fin d ↦ τ < Hhat.singularValue j).image Fin.val =
      Finset.range r := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, hiff]
    exact ⟨fun ⟨j, hj, hval⟩ ↦ hval ▸ hj, fun hx ↦ ⟨⟨x, hx.trans_le hrd⟩, hx, rfl⟩⟩
  refine ⟨hlower (r - 1) (by omega), (hupper r le_rfl).trans hετ.le, ?_⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma spectralNorm_blockMatrix_le_sqrt_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {p q : ℕ} (E : Fin p → Fin q → Matrix α β ℝ) {δ : ℝ}
    (herr : ∀ (i : Fin p) (j : Fin q), Matrix.spectralNorm (E i j) ≤ δ) :
    Matrix.spectralNorm
        (Matrix.of fun (ia : Fin p × α) (jb : Fin q × β) ↦ E ia.1 jb.1 ia.2 jb.2) ≤
      Real.sqrt ((p * q : ℕ) : ℝ) * δ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : IsEmpty (Fin 0 × α) := inferInstance
    rw [show (Matrix.of fun (ia : Fin 0 × α) (jb : Fin q × β) ↦ E ia.1 jb.1 ia.2 jb.2) = 0 from
      Subsingleton.elim _ _]; simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : IsEmpty (Fin 0 × β) := inferInstance
    rw [show (Matrix.of fun (ia : Fin p × α) (jb : Fin 0 × β) ↦ E ia.1 jb.1 ia.2 jb.2) = 0 from
      Subsingleton.elim _ _]; simp
  let B : Matrix (Fin p × α) (Fin q × β) ℝ := Matrix.of fun ia jb ↦ E ia.1 jb.1 ia.2 jb.2
  have hδ : 0 ≤ δ := (Matrix.spectralNorm_nonneg (E ⟨0, hp⟩ ⟨0, hq⟩)).trans (herr ⟨0, hp⟩ ⟨0, hq⟩)
  have hrhs_nn : 0 ≤ Real.sqrt ((p * q : ℕ) : ℝ) * δ := by positivity
  refine (Matrix.spectralNorm_le_iff hrhs_nn).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrhs_nn (norm_nonneg x))).mp ?_
  let xBlk : Fin q → EuclideanSpace ℝ β := fun j ↦ WithLp.toLp 2 (fun b ↦ x.ofLp (j, b))
  have hx_sq : ∑ j : Fin q, ‖xBlk j‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  have hcoord : ∀ (i : Fin p) (a : α), (B.toEuclideanLin x).ofLp (i, a) =
      (∑ j : Fin q, (E i j).toEuclideanLin (xBlk j)).ofLp a := fun i a ↦ by
    change (B *ᵥ x.ofLp) (i, a) = _
    simp only [B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
      WithLp.ofLp_sum, Finset.sum_apply]; rfl
  have hrow_le : ∀ i : Fin p,
      ‖∑ j : Fin q, (E i j).toEuclideanLin (xBlk j)‖ ^ 2 ≤ δ ^ 2 * ((q : ℝ) * ‖x‖ ^ 2) := fun i ↦ by
    have hsum_norm : ‖∑ j : Fin q, (E i j).toEuclideanLin (xBlk j)‖ ≤ δ * ∑ j : Fin q, ‖xBlk j‖ :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦
        (Matrix.norm_toEuclideanLin_le_spectralNorm (E i j) (xBlk j)).trans
          (mul_le_mul_of_nonneg_right (herr i j) (norm_nonneg _))).trans_eq
        (Finset.mul_sum _ _ _).symm
    have hsq1 : ‖∑ j : Fin q, (E i j).toEuclideanLin (xBlk j)‖ ^ 2 ≤
        δ ^ 2 * (∑ j : Fin q, 1 * ‖xBlk j‖) ^ 2 := by
      simpa only [mul_pow, one_mul] using (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).mpr hsum_norm
    have hcs : (∑ j : Fin q, 1 * ‖xBlk j‖) ^ 2 ≤ (q : ℝ) * ‖x‖ ^ 2 := by
      simpa [hx_sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q ↦ (1 : ℝ)) (fun j ↦ ‖xBlk j‖)
    exact hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg δ))
  calc ‖B.toEuclideanLin x‖ ^ 2
      = ∑ i : Fin p, ∑ a : α, ‖(B.toEuclideanLin x).ofLp (i, a)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    _ = ∑ i : Fin p, ‖∑ j : Fin q, (E i j).toEuclideanLin (xBlk j)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hcoord i a]
    _ ≤ ∑ _ : Fin p, δ ^ 2 * ((q : ℝ) * ‖x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow_le i
    _ = (Real.sqrt ((p * q : ℕ) : ℝ) * δ * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
          rw [Real.sq_sqrt (Nat.cast_nonneg (p * q)), Nat.cast_mul]; ring

end WeylHelpers

/-- **Robust closure-rank lower bound**: if an empirical `p × q` block Hankel matrix `Hhat` is
within spectral norm `ε` of `M.blockHankel p q` and its `k`-th singular value (`1 ≤ k`, 0-indexed
at `k - 1`) strictly exceeds `ε`, then the closure rank `M.closureRank` is at least `k`. -/
theorem singularValue_gt_implies_le_closureRank {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) {p q : ℕ}
    {Hhat : Matrix (Fin p × α) (Fin q × α) ℝ} {ε : ℝ}
    (hpert : Matrix.spectralNorm (Hhat - M.blockHankel p q) ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hσ : ε < Hhat.singularValue (k - 1)) : k ≤ M.closureRank :=
  (rank_ge_of_singularValue_gt hpert hk hσ).trans (M.rank_blockHankel_le_closureRank p q)

/-- **Robust completion-dimension lower bound**: under the hypotheses of
`singularValue_gt_implies_le_closureRank`, every exact autonomous linear completion `S` of `M`
over `κ` has auxiliary dimension `Fintype.card κ ≥ k`. -/
theorem singularValue_gt_implies_le_card_of_linearCompletion {ι α κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (M : CoarseMarkovChain ι α) (S : LinearCompletion M κ) {p q : ℕ}
    {Hhat : Matrix (Fin p × α) (Fin q × α) ℝ} {ε : ℝ}
    (hpert : Matrix.spectralNorm (Hhat - M.blockHankel p q) ≤ ε) {k : ℕ} (hk : 1 ≤ k)
    (hσ : ε < Hhat.singularValue (k - 1)) : k ≤ Fintype.card κ :=
  (singularValue_gt_implies_le_closureRank M hpert hk hσ).trans
    (M.closureRank_le_card_of_linearCompletion S)

/-- **Exact closure-rank recovery under a resolved singular gap**: if `M.closureRank = r`,
`(M.blockHankel p q).rank = r` (`0 < r`), `spectralNorm (Hhat - M.blockHankel p q) ≤ ε`, and
`2 * ε < (M.blockHankel p q).singularValue (r - 1)`, then the admissible threshold interval
`(ε, (M.blockHankel p q).singularValue (r - 1) - ε)` is nonempty and every threshold `τ` in it
separates the `r`-th and `(r + 1)`-st empirical singular values and recovers `M.closureRank`. -/
theorem threshold_rank_eq_closureRank_of_singularGap {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) {p q r : ℕ}
    (hcl : M.closureRank = r) (hrk : (M.blockHankel p q).rank = r) (hr : 0 < r)
    {Hhat : Matrix (Fin p × α) (Fin q × α) ℝ} {ε : ℝ}
    (hpert : Matrix.spectralNorm (Hhat - M.blockHankel p q) ≤ ε)
    (hgap : 2 * ε < (M.blockHankel p q).singularValue (r - 1)) :
    (Set.Ioo ε ((M.blockHankel p q).singularValue (r - 1) - ε)).Nonempty ∧
      ∀ τ ∈ Set.Ioo ε ((M.blockHankel p q).singularValue (r - 1) - ε),
        τ < Hhat.singularValue (r - 1) ∧ Hhat.singularValue r ≤ τ ∧
          (Finset.univ.filter fun j : Fin (min (p * Fintype.card α) (q * Fintype.card α)) ↦
            τ < Hhat.singularValue j).card = M.closureRank := by
  have hrd : r ≤ min (p * Fintype.card α) (q * Fintype.card α) := by
    have hm : r ≤ Fintype.card (Fin p × α) := hrk ▸ (M.blockHankel p q).rank_le_card_height
    have hn : r ≤ Fintype.card (Fin q × α) := hrk ▸ (M.blockHankel p q).rank_le_card_width
    rw [Fintype.card_prod, Fintype.card_fin] at hm hn; exact le_min hm hn
  refine ⟨⟨(M.blockHankel p q).singularValue (r - 1) / 2, by linarith, by linarith⟩, fun τ hτ ↦ ?_⟩
  obtain ⟨h1, h2, hcard⟩ := threshold_singularValue_recovery hrk hr hpert hτ hrd
  exact ⟨h1, h2, hcard.trans hcl.symm⟩

/-- **Blockwise operator-norm error propagation**: if each estimated moment block `Mhat i j` lies
within spectral norm `δ` of `M.memoryMoment (i + j)`, then the assembled `p × q` block Hankel
estimate lies within spectral norm `√(p * q) * δ` of `M.blockHankel p q`. -/
theorem spectralNorm_blockHankel_sub_le_sqrt_mul {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) {p q : ℕ}
    {Mhat : Fin p → Fin q → Matrix α α ℝ} {δ : ℝ}
    (herr : ∀ (i : Fin p) (j : Fin q),
      Matrix.spectralNorm (Mhat i j - M.memoryMoment ((i : ℕ) + (j : ℕ))) ≤ δ) :
    Matrix.spectralNorm
        (Matrix.of (fun (ia : Fin p × α) (jb : Fin q × α) ↦ Mhat ia.1 jb.1 ia.2 jb.2) -
          M.blockHankel p q) ≤ Real.sqrt ((p * q : ℕ) : ℝ) * δ := by
  have hsub : Matrix.of (fun (ia : Fin p × α) (jb : Fin q × α) ↦ Mhat ia.1 jb.1 ia.2 jb.2) -
      M.blockHankel p q = Matrix.of fun (ia : Fin p × α) (jb : Fin q × α) ↦
        (Mhat ia.1 jb.1 - M.memoryMoment ((ia.1 : ℕ) + (jb.1 : ℕ))) ia.2 jb.2 := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [CoarseMarkovChain.blockHankel_apply]
  rw [hsub]
  exact spectralNorm_blockMatrix_le_sqrt_mul
    (fun i j ↦ Mhat i j - M.memoryMoment ((i : ℕ) + (j : ℕ))) herr

/-- Concrete intended-domain non-vacuity witness on `depthZeroChain`: the `1 × 1` block Hankel
matrix has strictly positive leading singular value, certifying `1 ≤ depthZeroChain.closureRank`
via `singularValue_gt_implies_le_closureRank`. -/
theorem depthZeroChain_robust_rank_witness :
    0 < (CoarseMarkovChain.depthZeroChain.blockHankel 1 1).singularValue 0 ∧
      1 ≤ CoarseMarkovChain.depthZeroChain.closureRank := by
  have hne : CoarseMarkovChain.depthZeroChain.blockHankel 1 1 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun A : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ ↦ A (0, 0) (0, 0)) h0
    simp only [CoarseMarkovChain.blockHankel_apply, Fin.val_zero, add_zero, Matrix.zero_apply,
      CoarseMarkovChain.memoryMoment_zero_depthZeroChain] at hval; norm_num at hval
  have hpos : 0 < (CoarseMarkovChain.depthZeroChain.blockHankel 1 1).singularValue 0 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    exact (Matrix.spectralNorm_nonneg _).lt_of_ne'
      ((Matrix.spectralNorm_eq_zero_iff _).not.mpr hne)
  exact ⟨hpos, singularValue_gt_implies_le_closureRank CoarseMarkovChain.depthZeroChain
    (Hhat := CoarseMarkovChain.depthZeroChain.blockHankel 1 1) (ε := 0) (by simp) le_rfl hpos⟩

/-! ### 2. Entrywise Hoeffding–Frobenius sampling certificate -/

namespace CoarseMarkovChain

section ScalarHankel

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

/-- Scalar `p × q` memory-Hankel matrix `(i, j) ↦ M_{i + j}(u, v)` extracted along coarse
output-input channel `(u, v) : α × α`. -/
def scalarHankel (p q : ℕ) (u v : α) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ M.memoryMoment ((i : ℕ) + (j : ℕ)) u v

/-- Definitional expansion of `CoarseMarkovChain.scalarHankel`. -/
theorem scalarHankel_def (p q : ℕ) (u v : α) : M.scalarHankel p q u v =
    Matrix.of fun (i : Fin p) (j : Fin q) ↦ M.memoryMoment ((i : ℕ) + (j : ℕ)) u v := by rfl

/-- Entrywise formula for `CoarseMarkovChain.scalarHankel`. -/
@[simp, grind =] theorem scalarHankel_apply (p q : ℕ) (u v : α) (i : Fin p) (j : Fin q) :
    M.scalarHankel p q u v i j = M.memoryMoment ((i : ℕ) + (j : ℕ)) u v := by rfl

/-- Every scalar `(u, v)` memory-Hankel submatrix has rank at most `(M.blockHankel p q).rank`. -/
theorem rank_scalarHankel_le_blockHankel (p q : ℕ) (u v : α) :
    (M.scalarHankel p q u v).rank ≤ (M.blockHankel p q).rank := by
  let proj : (Fin p × α → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun y i ↦ y (i, u), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let incl : (Fin q → ℝ) →ₗ[ℝ] (Fin q × α → ℝ) :=
    { toFun := fun w jb ↦ if jb.2 = v then w jb.1 else 0
      map_add' := fun x y ↦ by ext jb; dsimp; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext jb; dsimp; split_ifs <;> simp }
  have hcomp : (M.scalarHankel p q u v).mulVecLin =
      proj.comp ((M.blockHankel p q).mulVecLin.comp incl) :=
    LinearMap.ext fun w ↦ funext fun i ↦ by
      simp [proj, incl, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

/-- Every scalar `(u, v)` memory-Hankel submatrix has rank at most `M.closureRank`. -/
theorem rank_scalarHankel_le_closureRank (p q : ℕ) (u v : α) :
    (M.scalarHankel p q u v).rank ≤ M.closureRank :=
  (M.rank_scalarHankel_le_blockHankel p q u v).trans (M.rank_blockHankel_le_closureRank p q)

/-- Every scalar `(u, v)` memory-Hankel submatrix has rank at most the dimension of any linear
completion `S : LinearCompletion M κ`. -/
theorem rank_scalarHankel_le_card_of_linearCompletion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : LinearCompletion M κ) (p q : ℕ) (u v : α) :
    (M.scalarHankel p q u v).rank ≤ Fintype.card κ :=
  (M.rank_scalarHankel_le_closureRank p q u v).trans (M.closureRank_le_card_of_linearCompletion S)

end ScalarHankel

end CoarseMarkovChain

section EntrywiseSampling

private lemma setOf_and_eq_left {Ω : Type*} {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    {ω | P ω ∧ Q ω} = {ω | P ω} :=
  Set.ext fun ω ↦ and_iff_left_of_imp (h ω)

private lemma spectralNorm_le_sqrt_card_mul_of_entry_abs_le {p q : ℕ}
    (E : Matrix (Fin p) (Fin q) ℝ) {t : ℝ} (hE : ∀ i j, |E i j| ≤ t) :
    Matrix.spectralNorm E ≤ Real.sqrt (((p * q : ℕ) : ℝ) * t ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have hfro_sq : ‖E‖ ^ 2 ≤ ((p * q : ℕ) : ℝ) * t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    calc ∑ i : Fin p, ∑ j : Fin q, E i j * E i j
        ≤ ∑ _ : Fin p, ∑ _ : Fin q, t ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2
      _ = ((p * q : ℕ) : ℝ) * t ^ 2 := by simp [Nat.cast_mul, mul_assoc]
  open scoped Matrix.Norms.Frobenius in
  exact (Matrix.spectralNorm_le_frobenius_norm E).trans (Real.le_sqrt_of_sq_le hfro_sq)

private lemma aemeasurable_entrywise_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q N : ℕ} {H : Matrix (Fin p) (Fin q) ℝ} {X : Fin p → Fin q → Fin N → Ω → ℝ}
    (hX_meas : ∀ i j s, AEMeasurable (X i j s) μ) :
    AEMeasurable
      (fun ω ↦ (Matrix.of fun i j ↦ (1 / (N : ℝ)) * ∑ s : Fin N, X i j s ω) - H) μ := by
  refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_
  have hsum : AEMeasurable (fun ω ↦ ∑ s : Fin N, X i j s ω) μ := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => exact aemeasurable_const
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hX_meas i j a).add ih
  exact (hsum.const_mul (1 / (N : ℝ))).sub_const (H i j)

/-- **Entrywise Hoeffding–Frobenius spectral-norm concentration**: if each entry `(i, j)` of a
`p × q` matrix `H` is estimated by the empirical mean `Hhat ω i j` of `N > 0` independent
`[0, 1]`-valued observations with mean `H i j`, then for every `0 < δ ≤ 1`,
`1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ √((pq / (2N)) log(2pq / δ))}`. -/
theorem entrywise_hoeffding_frobenius_probReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {H : Matrix (Fin p) (Fin q) ℝ}
    {X : Fin p → Fin q → Fin N → Ω → ℝ}
    (hX_ind : ∀ i j, iIndepFun (fun s : Fin N ↦ X i j s) μ)
    (hX_meas : ∀ i j s, AEMeasurable (X i j s) μ)
    (hX_bdd : ∀ i j s, ∀ᵐ ω ∂μ, X i j s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i j s, ∫ ω, X i j s ω ∂μ = H i j) :
    let Hhat : Ω → Matrix (Fin p) (Fin q) ℝ :=
      fun ω ↦ Matrix.of fun i j ↦ (1 / (N : ℝ)) * ∑ s : Fin N, X i j s ω
    let ε_N : ℝ :=
      Real.sqrt (((p * q : ℕ) : ℝ) / (2 * (N : ℝ)) * Real.log (2 * ((p * q : ℕ) : ℝ) / δ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N} := by
  intro Hhat ε_N
  rcases Nat.eq_zero_or_pos (p * q) with hpq0 | hpq_pos
  · have hzero : ∀ ω, Hhat ω - H = 0 := fun ω ↦ by
      rcases Nat.mul_eq_zero.mp hpq0 with rfl | rfl <;> exact Subsingleton.elim _ _
    have hev : {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N} = Set.univ := by
      ext ω; simp [hzero ω, ε_N, hpq0]
    rw [hev, probReal_univ]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set P : ℝ := ((p * q : ℕ) : ℝ)
  have hP_ge1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hpq_pos
  have h2P_div_ge1 : (1 : ℝ) ≤ 2 * P / δ := (one_le_div hδ0).mpr (by linarith)
  have h2P_div_pos : 0 < 2 * P / δ := by positivity
  set L : ℝ := Real.log (2 * P / δ)
  have hL_nn : 0 ≤ L := Real.log_nonneg h2P_div_ge1
  set t : ℝ := Real.sqrt (L / (2 * (N : ℝ)))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = L / (2 * (N : ℝ)) := Real.sq_sqrt (by positivity)
  have hε_eq : ε_N = Real.sqrt (P * t ^ 2) := by dsimp only [ε_N]; rw [ht_sq]; congr 1; ring
  have hmeas_norm : AEMeasurable (fun ω ↦ Matrix.spectralNorm (Hhat ω - H)) μ := by
    simp_rw [Matrix.spectralNorm_eq_l2OpNorm]
    exact continuous_norm.measurable.comp_aemeasurable
      (aemeasurable_entrywise_diff (H := H) hX_meas)
  have hnull : NullMeasurableSet {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N} μ :=
    hmeas_norm.nullMeasurable measurableSet_Iic
  let badUpper : Fin p × Fin q → Set Ω := fun ij ↦ {ω | t ≤ Hhat ω ij.1 ij.2 - H ij.1 ij.2}
  let badLower : Fin p × Fin q → Set Ω := fun ij ↦ {ω | t ≤ H ij.1 ij.2 - Hhat ω ij.1 ij.2}
  have hcompl_sub : {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N}ᶜ ⊆
      ⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin q)), (badUpper ij ∪ badLower ij) := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, badUpper, badLower,
      Set.mem_ofPred_eq, not_le] at hnot
    have habs : ∀ i j, |(Hhat ω - H) i j| ≤ t := fun i j ↦ by
      obtain ⟨h1, h2⟩ := hnot (i, j) (Finset.mem_univ _)
      exact abs_le.mpr ⟨by change -t ≤ Hhat ω i j - H i j; linarith, h1.le⟩
    exact (not_le_of_gt hω) (hε_eq ▸ spectralNorm_le_sqrt_card_mul_of_entry_abs_le _ habs)
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = 1 / 4 := by change ((‖(1 : ℝ) - 0‖ / 2) ^ 2 : ℝ) = 1 / 4; norm_num
  have hexp_eq :
      Real.exp (-((N : ℝ) * t) ^ 2 / (2 * ↑(∑ _ ∈ (Finset.univ : Finset (Fin N)), c))) =
        δ / (2 * P) := by
    have hsum_c : (↑(∑ _ ∈ (Finset.univ : Finset (Fin N)), c) : ℝ) = (N : ℝ) * (1 / 4) := by
      rw [NNReal.coe_sum]; simp [hc_coe]
    have hexponent : -((N : ℝ) * t) ^ 2 / (2 * ((N : ℝ) * (1 / 4))) = -L := by
      calc -((N : ℝ) * t) ^ 2 / (2 * ((N : ℝ) * (1 / 4)))
          = -(2 * (N : ℝ) * t ^ 2) := by field_simp; ring
        _ = -L := by rw [ht_sq]; field_simp
    rw [hsum_c, hexponent, Real.exp_neg, Real.exp_log h2P_div_pos, inv_div]
  have htail_ij : ∀ ij : Fin p × Fin q, μ.real (badUpper ij ∪ badLower ij) ≤ δ / P :=
    fun ⟨i, j⟩ ↦ by
      let Y : Fin N → Ω → ℝ := fun s ω ↦ X i j s ω - H i j
      have hY_ind : iIndepFun Y μ :=
        (hX_ind i j).comp (fun _ x ↦ x - H i j) (fun _ ↦ measurable_sub_const _)
      have hY_subG : ∀ s : Fin N, HasSubgaussianMGF (Y s) c μ := fun s ↦ by
        have hsub := hasSubgaussianMGF_of_mem_Icc (hX_meas i j s) (hX_bdd i j s)
        rwa [hX_mean i j s] at hsub
      have hnegY_ind : iIndepFun (fun s ↦ -Y s) μ :=
        hY_ind.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
      have hsum_Y : ∀ ω, Hhat ω i j - H i j = (∑ s : Fin N, Y s ω) / (N : ℝ) := fun ω ↦ by
        simp only [Hhat, Y, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      have hup_eq : badUpper (i, j) = {ω | (N : ℝ) * t ≤ ∑ s : Fin N, Y s ω} := by
        ext ω; simp only [badUpper, Set.mem_ofPred_eq, hsum_Y ω, le_div_iff₀ hN_pos, mul_comm]
      have hlow_eq : badLower (i, j) = {ω | (N : ℝ) * t ≤ ∑ s : Fin N, (-Y s) ω} := by
        ext ω; simp only [badLower, Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]
        rw [show H i j - Hhat ω i j = -(Hhat ω i j - H i j) by ring, hsum_Y ω, ← neg_div,
          le_div_iff₀ hN_pos, mul_comm]
      have hup_le : μ.real (badUpper (i, j)) ≤ δ / (2 * P) := by
        rw [hup_eq, ← hexp_eq]
        exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_ind
          (fun s _ ↦ hY_subG s) (mul_nonneg hN_pos.le ht_nn)
      have hlow_le : μ.real (badLower (i, j)) ≤ δ / (2 * P) := by
        rw [hlow_eq, ← hexp_eq]
        exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnegY_ind
          (fun s _ ↦ (hY_subG s).neg) (mul_nonneg hN_pos.le ht_nn)
      exact (measureReal_union_le _ _).trans
        ((add_le_add hup_le hlow_le).trans_eq (by field_simp; ring))
  have hcompl_le : μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N}ᶜ ≤ δ := by
    calc μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N}ᶜ
        ≤ μ.real (⋃ ij ∈ (Finset.univ : Finset (Fin p × Fin q)), (badUpper ij ∪ badLower ij)) :=
          measureReal_mono hcompl_sub (measure_ne_top μ _)
      _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin p × Fin q)), μ.real (badUpper ij ∪ badLower ij) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin p × Fin q)), δ / P :=
          Finset.sum_le_sum fun ij _ ↦ htail_ij ij
      _ = δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]; change P * (δ / P) = δ; field_simp
  rw [probReal_compl_eq_one_sub₀ hnull] at hcompl_le; linarith

/-- **Finite-sample lower-bound certificate for scalar Hankel channels**: for any `N > 0` and
`0 < δ ≤ 1`, with probability at least `1 - δ`, the empirical scalar `(u, v)` Hankel matrix `Hhat`
lies within `ε_N` of `M.scalarHankel p q u v`, and every singular value above `ε_N` certifies at
least `k` hidden dimensions in `M.closureRank`. -/
theorem entrywise_closureRank_lower_bound {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) (u v : α)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p q N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {X : Fin p → Fin q → Fin N → Ω → ℝ}
    (hX_ind : ∀ i j, iIndepFun (fun s : Fin N ↦ X i j s) μ)
    (hX_meas : ∀ i j s, AEMeasurable (X i j s) μ)
    (hX_bdd : ∀ i j s, ∀ᵐ ω ∂μ, X i j s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i j s, ∫ ω, X i j s ω ∂μ = M.scalarHankel p q u v i j) :
    let Hhat : Ω → Matrix (Fin p) (Fin q) ℝ :=
      fun ω ↦ Matrix.of fun i j ↦ (1 / (N : ℝ)) * ∑ s : Fin N, X i j s ω
    let ε_N : ℝ :=
      Real.sqrt (((p * q : ℕ) : ℝ) / (2 * (N : ℝ)) * Real.log (2 * ((p * q : ℕ) : ℝ) / δ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - M.scalarHankel p q u v) ≤ ε_N ∧
      ∀ k : ℕ, 1 ≤ k → ε_N < (Hhat ω).singularValue (k - 1) → k ≤ M.closureRank} := by
  intro Hhat ε_N
  rw [setOf_and_eq_left fun ω hpert k hk hσ ↦
    (rank_ge_of_singularValue_gt hpert hk hσ).trans (M.rank_scalarHankel_le_closureRank p q u v)]
  exact entrywise_hoeffding_frobenius_probReal_le hN hδ0 hδ1 hX_ind hX_meas hX_bdd hX_mean

/-- **Entrywise sampling certificate (`thm:frontier-holonomy-samples`)**: if the scalar channel
block `H = M.scalarHankel p q u v` has rank `r > 0` with smallest nonzero singular value
`σ_r = H.singularValue (r - 1)` and sample size
`N > (2 * pq / σ_r ^ 2) * log(2 * pq / δ)`, then `2 * ε_N < σ_r` and with probability at least
`1 - δ`:
1. `Matrix.spectralNorm (Hhat ω - H) ≤ ε_N`,
2. every empirical singular value above `ε_N` certifies `k ≤ M.closureRank`, and
3. the nonempty threshold interval `(ε_N, σ_r - ε_N)` recovers the exact rank `r`. -/
theorem entrywise_sampling_certificate {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) (u v : α)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p q N r : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hrk : (M.scalarHankel p q u v).rank = r) (hr : 0 < r)
    (hN_gt :
      (2 * ((p * q : ℕ) : ℝ) / ((M.scalarHankel p q u v).singularValue (r - 1)) ^ 2) *
        Real.log (2 * ((p * q : ℕ) : ℝ) / δ) < (N : ℝ))
    {X : Fin p → Fin q → Fin N → Ω → ℝ}
    (hX_ind : ∀ i j, iIndepFun (fun s : Fin N ↦ X i j s) μ)
    (hX_meas : ∀ i j s, AEMeasurable (X i j s) μ)
    (hX_bdd : ∀ i j s, ∀ᵐ ω ∂μ, X i j s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ i j s, ∫ ω, X i j s ω ∂μ = M.scalarHankel p q u v i j) :
    let H := M.scalarHankel p q u v
    let σ_r : ℝ := H.singularValue (r - 1)
    let Hhat : Ω → Matrix (Fin p) (Fin q) ℝ :=
      fun ω ↦ Matrix.of fun i j ↦ (1 / (N : ℝ)) * ∑ s : Fin N, X i j s ω
    let ε_N : ℝ :=
      Real.sqrt (((p * q : ℕ) : ℝ) / (2 * (N : ℝ)) * Real.log (2 * ((p * q : ℕ) : ℝ) / δ))
    2 * ε_N < σ_r ∧ (Set.Ioo ε_N (σ_r - ε_N)).Nonempty ∧ r ≤ M.closureRank ∧
      1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_N ∧
        (∀ k : ℕ, 1 ≤ k → ε_N < (Hhat ω).singularValue (k - 1) → k ≤ M.closureRank) ∧
        (∀ τ ∈ Set.Ioo ε_N (σ_r - ε_N),
          τ < (Hhat ω).singularValue (r - 1) ∧ (Hhat ω).singularValue r ≤ τ ∧
            (Finset.univ.filter fun j : Fin (min p q) ↦
              τ < (Hhat ω).singularValue j).card = r)} := by
  intro H σ_r Hhat ε_N
  have hrk' : H.rank = r := hrk
  have hσ_pos : 0 < σ_r := (Matrix.singularValue_pos_iff H (r - 1)).mpr (by omega)
  have hp_ge : r ≤ p := hrk ▸ (H.rank_le_card_height.trans_eq (Fintype.card_fin p))
  have hq_ge : r ≤ q := hrk ▸ (H.rank_le_card_width.trans_eq (Fintype.card_fin q))
  set P : ℝ := ((p * q : ℕ) : ℝ)
  have hP_ge1 : (1 : ℝ) ≤ P :=
    Nat.one_le_cast.mpr (Nat.mul_pos (hr.trans_le hp_ge) (hr.trans_le hq_ge))
  have hL_pos : 0 < Real.log (2 * P / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hN_pos_real : (0 : ℝ) < (N : ℝ) :=
    (by positivity : 0 < (2 * P / σ_r ^ 2) * Real.log (2 * P / δ)).trans hN_gt
  have hN : 0 < N := Nat.cast_pos.mp hN_pos_real
  have h2ε_lt_σ : 2 * ε_N < σ_r := by
    have hsq_lt : P / (2 * (N : ℝ)) * Real.log (2 * P / δ) < (σ_r / 2) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right hN_gt (by positivity : 0 < σ_r ^ 2 / (4 * (N : ℝ)))
      have hlhs_eq : (2 * P / σ_r ^ 2) * Real.log (2 * P / δ) * (σ_r ^ 2 / (4 * (N : ℝ))) =
          P / (2 * (N : ℝ)) * Real.log (2 * P / δ) := by field_simp; ring
      have hrhs_eq : (N : ℝ) * (σ_r ^ 2 / (4 * (N : ℝ))) = (σ_r / 2) ^ 2 := by field_simp; ring
      rwa [hlhs_eq, hrhs_eq] at hmul
    linarith [(Real.sqrt_lt' (by positivity)).mpr hsq_lt]
  refine ⟨h2ε_lt_σ, ⟨σ_r / 2, by linarith, by linarith⟩,
    hrk ▸ M.rank_scalarHankel_le_closureRank p q u v, ?_⟩
  rw [setOf_and_eq_left fun ω hpert ↦ ⟨fun k hk hσk ↦
    (rank_ge_of_singularValue_gt hpert hk hσk).trans (M.rank_scalarHankel_le_closureRank p q u v),
    fun τ hτ ↦ threshold_singularValue_recovery hrk hr hpert hτ (le_min hp_ge hq_ge)⟩]
  exact entrywise_hoeffding_frobenius_probReal_le hN hδ0 hδ1 hX_ind hX_meas hX_bdd hX_mean

end EntrywiseSampling

/-! ### 3. Structured Matrix-Bernstein sampling certificate -/

section MatrixBernsteinCertificate

private lemma matrix_le_smul_of_nonneg {m : Type*} {A B : Matrix m m ℝ}
    (hAB : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢; rw [← smul_sub]; exact hAB.smul hc

private lemma smul_mul_transpose_smul {m n : Type*} [Fintype n] (r : ℝ) (A : Matrix m n ℝ) :
    (r • A) * (r • A)ᵀ = (r ^ 2) • (A * Aᵀ) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

private lemma transpose_smul_mul_smul {m n : Type*} [Fintype m] (r : ℝ) (A : Matrix m n ℝ) :
    (r • A)ᵀ * (r • A) = (r ^ 2) • (Aᵀ * A) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

private lemma matrix_bernstein_probReal_spectralNorm_le_of_proxy {m n Ω : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {H : Matrix m n ℝ} {Z : Fin N → Ω → Matrix m n ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ s, AEMeasurable (Z s) μ)
    (hZ_mean : ∀ s, ∫ ω, Z s ω ∂μ = H) {L : ℝ} (hX_bdd : ∀ s, ∀ᵐ ω ∂μ, ‖Z s ω - H‖ ≤ L)
    {V₁ : Matrix m m ℝ} (hV₁ : ∑ s : Fin N, ∫ ω, (Z s ω - H) * (Z s ω - H)ᵀ ∂μ ≤ V₁)
    {V₂ : Matrix n n ℝ} (hV₂ : ∑ s : Fin N, ∫ ω, (Z s ω - H)ᵀ * (Z s ω - H) ∂μ ≤ V₂)
    {v : ℝ} (hv : max ‖V₁‖ ‖V₂‖ ≤ v) :
    let u : ℝ := Real.log (((Fintype.card m + Fintype.card n : ℕ) : ℝ) / δ)
    let ε_MB : ℝ := Real.sqrt (2 * v * u) / (N : ℝ) + (2 * L * u) / (3 * (N : ℝ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm ((1 / (N : ℝ)) • ∑ s : Fin N, Z s ω - H) ≤ ε_MB} := by
  intro u ε_MB
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hL_nn : 0 ≤ L := by obtain ⟨ω, hω⟩ := (hX_bdd ⟨0, hN⟩).exists; exact (norm_nonneg _).trans hω
  let Y : Fin N → Ω → Matrix m n ℝ := fun s ω ↦ (1 / (N : ℝ)) • (Z s ω - H)
  have hY_ind : iIndepFun Y μ :=
    hZ_ind.comp (fun _ A ↦ (1 / (N : ℝ)) • (A - H)) (fun _ ↦ by fun_prop)
  have hY_meas : ∀ s, AEMeasurable (Y s) μ :=
    fun s ↦ ((hZ_meas s).sub_const H).const_smul (1 / (N : ℝ))
  have hY_mean : ∀ s ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Y s ω ∂μ = 0 := fun s _ ↦ by
    have hZ_int : Integrable (Z s) μ := by
      refine Integrable.of_bound (hZ_meas s).aestronglyMeasurable (L + ‖H‖) ?_
      filter_upwards [hX_bdd s] with ω hω
      exact (sub_add_cancel (Z s ω) H ▸ norm_add_le (Z s ω - H) H).trans (add_le_add_left hω _)
    rw [show Y s = fun ω ↦ (1 / (N : ℝ)) • (Z s ω - H) from rfl, integral_smul,
      integral_sub hZ_int (integrable_const H), hZ_mean s, integral_const, probReal_univ, one_smul,
      sub_self, smul_zero]
  have hY_bdd : ∀ s ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, ‖Y s ω‖ ≤ L / (N : ℝ) := fun s _ ↦ by
    filter_upwards [hX_bdd s] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos)]
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hω (one_div_nonneg.mpr hN_pos.le)
  let c : ℝ := (1 / (N : ℝ)) ^ 2
  have hc_nn : 0 ≤ c := sq_nonneg _
  have hY_V₁ : ∑ s ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Y s ω * (Y s ω)ᵀ ∂μ ≤ c • V₁ := by
    have heq : ∑ s : Fin N, ∫ ω, Y s ω * (Y s ω)ᵀ ∂μ =
        c • ∑ s : Fin N, ∫ ω, (Z s ω - H) * (Z s ω - H)ᵀ ∂μ := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [Y, smul_mul_transpose_smul, integral_smul]; rfl
    exact heq ▸ matrix_le_smul_of_nonneg hV₁ hc_nn
  have hY_V₂ : ∑ s ∈ (Finset.univ : Finset (Fin N)), ∫ ω, (Y s ω)ᵀ * Y s ω ∂μ ≤ c • V₂ := by
    have heq : ∑ s : Fin N, ∫ ω, (Y s ω)ᵀ * Y s ω ∂μ =
        c • ∑ s : Fin N, ∫ ω, (Z s ω - H)ᵀ * (Z s ω - H) ∂μ := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [Y, transpose_smul_mul_smul, integral_smul]; rfl
    exact heq ▸ matrix_le_smul_of_nonneg hV₂ hc_nn
  have hv' : max ‖c • V₁‖ ‖c • V₂‖ ≤ v / (N : ℝ) ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn, ← mul_max_of_nonneg _ _ hc_nn,
      show c = 1 / (N : ℝ) ^ 2 by simp [c, one_div, inv_pow], one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hv (sq_nonneg _)
  have hmb := Matrix.rectangular_matrix_bernstein_probReal_norm_le hY_ind hY_meas
    (div_nonneg hL_nn hN_pos.le) hY_mean hY_bdd hY_V₁ hY_V₂ hv' hδ0 hδ1
  have hsum_eq : ∀ ω, ∑ s : Fin N, Y s ω = (1 / (N : ℝ)) • ∑ s : Fin N, Z s ω - H := fun ω ↦ by
    simp only [Y, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ N H, smul_smul]; field_simp; simp
  have hrad_eq :
      Real.sqrt (2 * (v / (N : ℝ) ^ 2) * u) + 2 / 3 * (L / (N : ℝ)) * u = ε_MB := by
    have hsqrt : Real.sqrt (2 * (v / (N : ℝ) ^ 2) * u) = Real.sqrt (2 * v * u) / (N : ℝ) := by
      rw [show 2 * (v / (N : ℝ) ^ 2) * u = (2 * v * u) / (N : ℝ) ^ 2 by ring]
      rcases le_or_gt 0 (2 * v * u) with hnn | hneg
      · rw [Real.sqrt_div hnn, Real.sqrt_sq hN_pos.le]
      · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)),
          Real.sqrt_eq_zero_of_nonpos hneg.le, zero_div]
    change _ = Real.sqrt (2 * v * u) / (N : ℝ) + (2 * L * u) / (3 * (N : ℝ)); rw [hsqrt]; ring
  dsimp only [u] at hrad_eq; convert hmb using 2; ext ω
  simp only [Set.mem_ofPred_eq, hsum_eq ω, hrad_eq, Matrix.spectralNorm_eq_l2OpNorm]

/-- **High-probability empirical-average operator-norm bound via Rectangular Matrix Bernstein**:
for `N > 0` independent `m × n` random matrices `Z s` with `∫ ω, Z s ω ∂μ = H`, centered
deviations `X s ω = Z s ω - H` bounded almost surely by `‖X s ω‖ ≤ L`, and intrinsic Gram variance
`v = max ‖∑ s, ∫ ω, X s ω * (X s ω)ᵀ ∂μ‖ ‖∑ s, ∫ ω, (X s ω)ᵀ * X s ω ∂μ‖`, the empirical average
`(1 / N) • ∑ s, Z s ω` deviates from `H` in spectral norm by at most `ε_MB` with probability at
least `1 - δ`. -/
theorem matrix_bernstein_probReal_spectralNorm_le {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {H : Matrix m n ℝ} {Z : Fin N → Ω → Matrix m n ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ s, AEMeasurable (Z s) μ)
    (hZ_mean : ∀ s, ∫ ω, Z s ω ∂μ = H) {L : ℝ} (hX_bdd : ∀ s, ∀ᵐ ω ∂μ, ‖Z s ω - H‖ ≤ L) :
    let v : ℝ := max ‖∑ s : Fin N, ∫ ω, (Z s ω - H) * (Z s ω - H)ᵀ ∂μ‖
      ‖∑ s : Fin N, ∫ ω, (Z s ω - H)ᵀ * (Z s ω - H) ∂μ‖
    let u : ℝ := Real.log (((Fintype.card m + Fintype.card n : ℕ) : ℝ) / δ)
    let ε_MB : ℝ := Real.sqrt (2 * v * u) / (N : ℝ) + (2 * L * u) / (3 * (N : ℝ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm ((1 / (N : ℝ)) • ∑ s : Fin N, Z s ω - H) ≤ ε_MB} :=
  matrix_bernstein_probReal_spectralNorm_le_of_proxy hN hδ0 hδ1 hZ_ind hZ_meas hZ_mean hX_bdd
    le_rfl le_rfl le_rfl

/-- **Matrix-Bernstein closure certificate (`thm:final-holonomy-matrix-bernstein`)**: combining
rectangular Matrix Bernstein concentration for the empirical matrix average
`Hhat ω = (1 / N) • ∑ s, Z s ω` with Weyl singular-value perturbation yields simultaneous
spectral-norm concentration, lower bounds on `H.rank` from empirical singular values above `ε_MB`,
and exact rank recovery whenever `2 * ε_MB < H.singularValue (r - 1)`. -/
theorem matrix_bernstein_closure_certificate {m n Ω : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {H : Matrix m n ℝ} {Z : Fin N → Ω → Matrix m n ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ s, AEMeasurable (Z s) μ)
    (hZ_mean : ∀ s, ∫ ω, Z s ω ∂μ = H) {L : ℝ} (hX_bdd : ∀ s, ∀ᵐ ω ∂μ, ‖Z s ω - H‖ ≤ L) :
    let Hhat : Ω → Matrix m n ℝ := fun ω ↦ (1 / (N : ℝ)) • ∑ s : Fin N, Z s ω
    let v : ℝ := max ‖∑ s : Fin N, ∫ ω, (Z s ω - H) * (Z s ω - H)ᵀ ∂μ‖
      ‖∑ s : Fin N, ∫ ω, (Z s ω - H)ᵀ * (Z s ω - H) ∂μ‖
    let u : ℝ := Real.log (((Fintype.card m + Fintype.card n : ℕ) : ℝ) / δ)
    let ε_MB : ℝ := Real.sqrt (2 * v * u) / (N : ℝ) + (2 * L * u) / (3 * (N : ℝ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_MB ∧
      (∀ k : ℕ, 1 ≤ k → ε_MB < (Hhat ω).singularValue (k - 1) → k ≤ H.rank) ∧
      (∀ r : ℕ, H.rank = r → 0 < r → 2 * ε_MB < H.singularValue (r - 1) →
        (Set.Ioo ε_MB (H.singularValue (r - 1) - ε_MB)).Nonempty ∧
          ∀ τ ∈ Set.Ioo ε_MB (H.singularValue (r - 1) - ε_MB),
            τ < (Hhat ω).singularValue (r - 1) ∧ (Hhat ω).singularValue r ≤ τ ∧
              (Finset.univ.filter fun j : Fin (min (Fintype.card m) (Fintype.card n)) ↦
                τ < (Hhat ω).singularValue j).card = r)} := by
  intro Hhat v u ε_MB
  rw [setOf_and_eq_left fun ω hpert ↦ ⟨fun k hk hσ ↦ rank_ge_of_singularValue_gt hpert hk hσ,
    fun r hrk hr hgap ↦ ⟨⟨H.singularValue (r - 1) / 2, by linarith, by linarith⟩, fun τ hτ ↦
      threshold_singularValue_recovery hrk hr hpert hτ
        (le_min (hrk ▸ H.rank_le_card_height) (hrk ▸ H.rank_le_card_width))⟩⟩]
  exact matrix_bernstein_probReal_spectralNorm_le hN hδ0 hδ1 hZ_ind hZ_meas hZ_mean hX_bdd

/-- **Scalar-Hankel specialization of the Matrix-Bernstein closure certificate**: for `N > 0`
independent `p × q` matrix shots `Z s` estimating `H = M.scalarHankel p q u v` with intrinsic
variance `v = max ‖∑ s, E[X_s X_sᵀ]‖ ‖∑ s, E[X_sᵀ X_s]‖` and `u = log ((p + q) / δ)`, empirical
singular values above `ε_MB` certify lower bounds on `M.closureRank`, and
`2 * ε_MB < H.singularValue (r - 1)` guarantees exact recovery of `H.rank = r` with probability at
least `1 - δ`. -/
theorem scalarHankel_matrix_bernstein_certificate {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) (u₀ v₀ : α)
    {p q N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Z : Fin N → Ω → Matrix (Fin p) (Fin q) ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ s, AEMeasurable (Z s) μ)
    (hZ_mean : ∀ s, ∫ ω, Z s ω ∂μ = M.scalarHankel p q u₀ v₀)
    {L : ℝ} (hX_bdd : ∀ s, ∀ᵐ ω ∂μ, ‖Z s ω - M.scalarHankel p q u₀ v₀‖ ≤ L) :
    let H := M.scalarHankel p q u₀ v₀
    let Hhat : Ω → Matrix (Fin p) (Fin q) ℝ := fun ω ↦ (1 / (N : ℝ)) • ∑ s : Fin N, Z s ω
    let v : ℝ := max ‖∑ s : Fin N, ∫ ω, (Z s ω - H) * (Z s ω - H)ᵀ ∂μ‖
      ‖∑ s : Fin N, ∫ ω, (Z s ω - H)ᵀ * (Z s ω - H) ∂μ‖
    let u : ℝ := Real.log (((p + q : ℕ) : ℝ) / δ)
    let ε_MB : ℝ := Real.sqrt (2 * v * u) / (N : ℝ) + (2 * L * u) / (3 * (N : ℝ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_MB ∧
      (∀ k : ℕ, 1 ≤ k → ε_MB < (Hhat ω).singularValue (k - 1) → k ≤ M.closureRank) ∧
      (∀ r : ℕ, H.rank = r → 0 < r → 2 * ε_MB < H.singularValue (r - 1) →
        (Set.Ioo ε_MB (H.singularValue (r - 1) - ε_MB)).Nonempty ∧
          ∀ τ ∈ Set.Ioo ε_MB (H.singularValue (r - 1) - ε_MB),
            τ < (Hhat ω).singularValue (r - 1) ∧ (Hhat ω).singularValue r ≤ τ ∧
              (Finset.univ.filter fun j : Fin (min p q) ↦
                τ < (Hhat ω).singularValue j).card = r)} := by
  intro H Hhat v u ε_MB
  have hprob := matrix_bernstein_probReal_spectralNorm_le hN hδ0 hδ1 hZ_ind hZ_meas hZ_mean hX_bdd
  simp only [Fintype.card_fin] at hprob
  rw [setOf_and_eq_left fun ω hpert ↦
    ⟨fun k hk hσ ↦ (rank_ge_of_singularValue_gt hpert hk hσ).trans
        (M.rank_scalarHankel_le_closureRank p q u₀ v₀),
      fun r hrk hr hgap ↦ ⟨⟨H.singularValue (r - 1) / 2, by linarith, by linarith⟩, fun τ hτ ↦
        threshold_singularValue_recovery hrk hr hpert hτ
          (le_min (hrk ▸ (H.rank_le_card_height.trans_eq (Fintype.card_fin p)))
            (hrk ▸ (H.rank_le_card_width.trans_eq (Fintype.card_fin q))))⟩⟩]
  exact hprob

/-- **Block-Hankel specialization of the Matrix-Bernstein closure certificate**: for structured
matrix-valued shots `Z s : Ω → Matrix (Fin p × α) (Fin q × α) ℝ` estimating `M.blockHankel p q`
with intrinsic variance `v = max ‖∑ s, E[X_s X_sᵀ]‖ ‖∑ s, E[X_sᵀ X_s]‖`, empirical singular values
above `ε_MB` certify lower bounds on `M.closureRank`, and
`2 * ε_MB < (M.blockHankel p q).singularValue (r - 1)` guarantees exact recovery of
`M.closureRank = r` with probability at least `1 - δ`. -/
theorem blockHankel_matrix_bernstein_certificate {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) {p q N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Z : Fin N → Ω → Matrix (Fin p × α) (Fin q × α) ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ s, AEMeasurable (Z s) μ)
    (hZ_mean : ∀ s, ∫ ω, Z s ω ∂μ = M.blockHankel p q)
    {L : ℝ} (hX_bdd : ∀ s, ∀ᵐ ω ∂μ, ‖Z s ω - M.blockHankel p q‖ ≤ L) :
    let H := M.blockHankel p q
    let Hhat : Ω → Matrix (Fin p × α) (Fin q × α) ℝ := fun ω ↦ (1 / (N : ℝ)) • ∑ s : Fin N, Z s ω
    let v : ℝ := max ‖∑ s : Fin N, ∫ ω, (Z s ω - H) * (Z s ω - H)ᵀ ∂μ‖
      ‖∑ s : Fin N, ∫ ω, (Z s ω - H)ᵀ * (Z s ω - H) ∂μ‖
    let u : ℝ := Real.log (((p * Fintype.card α + q * Fintype.card α : ℕ) : ℝ) / δ)
    let ε_MB : ℝ := Real.sqrt (2 * v * u) / (N : ℝ) + (2 * L * u) / (3 * (N : ℝ))
    1 - δ ≤ μ.real {ω | Matrix.spectralNorm (Hhat ω - H) ≤ ε_MB ∧
      (∀ k : ℕ, 1 ≤ k → ε_MB < (Hhat ω).singularValue (k - 1) → k ≤ M.closureRank) ∧
      (∀ r : ℕ, M.closureRank = r → H.rank = r → 0 < r → 2 * ε_MB < H.singularValue (r - 1) →
        (Set.Ioo ε_MB (H.singularValue (r - 1) - ε_MB)).Nonempty ∧
          ∀ τ ∈ Set.Ioo ε_MB (H.singularValue (r - 1) - ε_MB),
            τ < (Hhat ω).singularValue (r - 1) ∧ (Hhat ω).singularValue r ≤ τ ∧
              (Finset.univ.filter fun j : Fin (min (p * Fintype.card α) (q * Fintype.card α)) ↦
                τ < (Hhat ω).singularValue j).card = M.closureRank)} := by
  intro H Hhat v u ε_MB
  have hcard : Fintype.card (Fin p × α) + Fintype.card (Fin q × α) =
      p * Fintype.card α + q * Fintype.card α := by simp [Fintype.card_prod]
  have hprob := matrix_bernstein_probReal_spectralNorm_le hN hδ0 hδ1 hZ_ind hZ_meas hZ_mean hX_bdd
  simp only [hcard] at hprob
  rw [setOf_and_eq_left fun ω hpert ↦
    ⟨fun k hk hσ ↦ singularValue_gt_implies_le_closureRank M hpert hk hσ,
      fun r hcl hrk hr hgap ↦ threshold_rank_eq_closureRank_of_singularGap M hcl hrk hr hpert hgap⟩]
  exact hprob

end MatrixBernsteinCertificate

end

end Papers.arxiv_2610_13951
