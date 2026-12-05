module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Shangyu Zhang, Junwei Pan,
   Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang,
   "Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in
   Recommendation", arXiv:2605.23191 (v1), https://arxiv.org/abs/2605.23191, DOI:
   https://doi.org/10.1145/3770855.3818049. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23191.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block-Transpose Algebraic Rank and Effective-Rank Bounds (`arXiv:2605.23191v1`)

This module formalizes Theorem `thm:erank-bound-blocktranspose` and its full proof from Appendix
`app:thm:erank-bound-blocktranspose` of *Expand More, Shrink Less: Shaping Effective-Rank Dynamics
for Dense Scaling in Recommendation* (`arXiv:2605.23191v1`), using standard Lean axioms.

## Main declarations

* `rank_blockTranspose_vecMulVec_le`: Rank-1 block-transpose bound
  `(blockTranspose (Matrix.vecMulVec u v)).rank ≤ min T d`.
* `rank_blockTranspose_le_mul`: General algebraic rank bound
  `(blockTranspose X).rank ≤ min T (X.rank * d)`.
* `effectiveRank_blockTranspose_le_rank`: Effective-rank upper bound
  `effectiveRank (blockTranspose X) ≤ (blockTranspose X).rank ≤ min T (X.rank * d)`.
* `erank_add_blockTranspose_exact`, `erank_add_blockTranspose_exact_of_one_le`,
  `erank_add_blockTranspose_orth`, `erank_add_blockTranspose_orth_half`: Exact-regime harmonic
  lower bound and upper bound on `effectiveRank (X + blockTranspose X)`.
* `erank_add_blockTranspose_approx`, `erank_add_blockTranspose_approx_le_two_mul`: Quantitative
  `(ε, δ)`-approximation bounds for `thm:erank-bound-blocktranspose`.
* `erank_add_blockTranspose_neg_inner_counterexample`: Skew-symmetric `2 × 2` counterexample
  showing Frobenius non-negativity (`⟪X, blockTranspose X⟫_ℝ ≈ 0`) is necessary for the lower
  bound.
* `erank_add_blockTranspose_witness`: Non-degenerate `4 × 4` witness satisfying all hypotheses
  and strict inequalities of `thm:erank-bound-blocktranspose`.

## Source correspondence

* `sections/preliminaries.tex:165-176` (`thm:erank-bound-blocktranspose`).
* `sections/appendix.tex:5-178` (`app:thm:erank-bound-blocktranspose`).
-/

public section

namespace Papers.arxiv_2605_23191

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Algebraic Rank Properties of `blockTranspose` -/

section RankProperties

/-- Rank-1 block-transpose bound (`appendix.tex:54-87`): every block-column of
`blockTranspose (Matrix.vecMulVec u v)` is a scalar multiple of a column of the stacked matrix
`V_stack i s = v (i, s)`, so `(blockTranspose (Matrix.vecMulVec u v)).rank ≤ min T d`. -/
theorem rank_blockTranspose_vecMulVec_le {T d : ℕ} (u : Fin T → ℝ) (v : Fin T × Fin d → ℝ) :
    (blockTranspose (Matrix.vecMulVec u v)).rank ≤ min T d := by
  let Y : Matrix (Fin T) (Fin T × Fin d) ℝ := blockTranspose (Matrix.vecMulVec u v)
  let V_stack : Matrix (Fin T) (Fin d) ℝ := Matrix.of fun i s ↦ v (i, s)
  have hcol_span :
      Submodule.span ℝ (Set.range Y.col) ≤ Submodule.span ℝ (Set.range V_stack.col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, s⟩, rfl⟩
    have hcol : Y.col (j, s) = u j • V_stack.col s := by
      ext i
      simp [Y, V_stack, Matrix.col_apply, blockTranspose_apply, Matrix.vecMulVec_apply]
    rw [hcol]
    exact Submodule.smul_mem _ (u j) (Submodule.subset_span ⟨s, rfl⟩)
  have hrank_le : Y.rank ≤ V_stack.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono hcol_span
  exact hrank_le.trans
    (le_min (Matrix.rank_le_height V_stack) (Matrix.rank_le_width V_stack))

private lemma blockTranspose_finset_sum {ι τ δ : Type*} (s : Finset ι)
    (f : ι → Matrix τ (τ × δ) ℝ) :
    blockTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, blockTranspose (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockTranspose_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, blockTranspose_add, ih]

private lemma rank_finset_sum_le {ι m n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- General rank bound for `blockTranspose` (`appendix.tex:89-98`): factoring `X` through its
algebraic rank `X.rank` as a sum of rank-1 outer products yields
`(blockTranspose X).rank ≤ min T (X.rank * d)`. -/
theorem rank_blockTranspose_le_mul {T d : ℕ} (X : Matrix (Fin T) (Fin T × Fin d) ℝ) :
    (blockTranspose X).rank ≤ min T (X.rank * d) := by
  refine le_min
    ((Matrix.rank_le_card_height (blockTranspose X)).trans_eq (Fintype.card_fin T)) ?_
  obtain ⟨L, R, hX⟩ := Matrix.exists_eq_mul_fin_rank X
  have hsum : X = ∑ l : Fin X.rank, Matrix.vecMulVec (L.col l) (R.row l) := by
    refine hX.trans ?_
    ext i js
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hbt :
      blockTranspose X =
        ∑ l : Fin X.rank, blockTranspose (Matrix.vecMulVec (L.col l) (R.row l)) :=
    (congrArg blockTranspose hsum).trans (blockTranspose_finset_sum Finset.univ _)
  calc
    (blockTranspose X).rank
        = (∑ l : Fin X.rank, blockTranspose (Matrix.vecMulVec (L.col l) (R.row l))).rank := by
            rw [hbt]
    _ ≤ ∑ l : Fin X.rank, (blockTranspose (Matrix.vecMulVec (L.col l) (R.row l))).rank :=
          rank_finset_sum_le Finset.univ _
    _ ≤ ∑ _l : Fin X.rank, d :=
          Finset.sum_le_sum fun l _ ↦
            (rank_blockTranspose_vecMulVec_le (L.col l) (R.row l)).trans (min_le_right _ _)
    _ = X.rank * d := by simp

/-- Effective rank of `blockTranspose X` is bounded above by its algebraic rank, which is at most
`min T (X.rank * d)` (`thm:erank-bound-blocktranspose`). -/
theorem effectiveRank_blockTranspose_le_rank {T d : ℕ}
    (X : Matrix (Fin T) (Fin T × Fin d) ℝ) :
    effectiveRank (blockTranspose X) ≤ ((blockTranspose X).rank : ℝ) ∧
      (blockTranspose X).rank ≤ min T (X.rank * d) := by
  refine ⟨?_, rank_blockTranspose_le_mul X⟩
  rw [effectiveRank_eq_stableRank]
  exact Matrix.stableRank_le_rank (blockTranspose X)

end RankProperties

/-! ### 2. Exact and Quantitative Effective-Rank Bounds (`thm:erank-bound-blocktranspose`) -/

section EffectiveRankBounds

private lemma frobenius_norm_sq_add_le_two_mul {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) :
    ‖X + Y‖ ^ 2 ≤ 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  have htri : ‖X + Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
  nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]

private lemma frobenius_norm_sq_add_le_of_inner_nonpos {m n : Type*} [Fintype m] [Fintype n]
    {X Y : Matrix m n ℝ} (hinner : ⟪X, Y⟫_ℝ ≤ 0) :
    ‖X + Y‖ ^ 2 ≤ 1 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  rw [norm_add_sq_real]
  linarith

private lemma blockTranspose_ne_zero {T d : ℕ} {X : Matrix (Fin T) (Fin T × Fin d) ℝ}
    (hX : X ≠ 0) : blockTranspose X ≠ 0 := by
  intro hY
  apply hX
  calc
    X = blockTranspose (blockTranspose X) := (blockTranspose_blockTranspose X).symm
    _ = blockTranspose 0 := by rw [hY]
    _ = 0 := blockTranspose_zero

/-- Exact-regime effective-rank bounds under `0 ≤ ⟪X, blockTranspose X⟫_ℝ` and spectral-incoherence
factor `0 < c₂` (`thm:erank-bound-blocktranspose`, `appendix.tex:100-178`). -/
theorem erank_add_blockTranspose_exact {T d : ℕ}
    {X : Matrix (Fin T) (Fin T × Fin d) ℝ} (hX : X ≠ 0)
    (hinner : 0 ≤ ⟪X, blockTranspose X⟫_ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hspec : c₂ * max (Matrix.spectralNorm X ^ 2) (Matrix.spectralNorm (blockTranspose X) ^ 2) ≤
      Matrix.spectralNorm (X + blockTranspose X) ^ 2) :
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 ≤ effectiveRank (X + Y) ∧
      effectiveRank (X + Y) ≤ (2 / c₂) * (k + μ) ∧
      μ ≤ (Y.rank : ℝ) ∧ Y.rank ≤ min T (X.rank * d) := by
  have hY : blockTranspose X ≠ 0 := blockTranspose_ne_zero hX
  have hlow :
      2 * effectiveRank X * effectiveRank (blockTranspose X) /
          (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank (blockTranspose X))) ^ 2 ≤
        effectiveRank (X + blockTranspose X) := by
    simp only [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_harmonic_lower_bound_of_inner_nonneg hX hY
      (frobenius_norm_blockTranspose X) hinner
  have hupp :
      effectiveRank (X + blockTranspose X) ≤
        (2 / c₂) * (effectiveRank X + effectiveRank (blockTranspose X)) := by
    simp only [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_add_le_of_bounds (by norm_num) hc₂
      (frobenius_norm_sq_add_le_two_mul X (blockTranspose X)) hspec
  exact ⟨hlow, hupp, effectiveRank_blockTranspose_le_rank X⟩

private lemma erank_add_mul_le_two_mul {T d : ℕ} {X : Matrix (Fin T) (Fin T × Fin d) ℝ}
    {a : ℝ} (ha : a ≤ 2)
    (h : effectiveRank (X + blockTranspose X) ≤
      a * (effectiveRank X + effectiveRank (blockTranspose X))) :
    effectiveRank (X + blockTranspose X) ≤
      2 * (effectiveRank X + effectiveRank (blockTranspose X)) := by
  have hk_nn : 0 ≤ effectiveRank X := by
    rw [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_nonneg X
  have hmu_nn : 0 ≤ effectiveRank (blockTranspose X) := by
    rw [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_nonneg (blockTranspose X)
  exact h.trans (mul_le_mul_of_nonneg_right ha (add_nonneg hk_nn hmu_nn))

/-- Corollary of `erank_add_blockTranspose_exact` when `1 ≤ c₂` (including exact spectral
incoherence `c₂ = 1`), giving `effectiveRank (X + blockTranspose X) ≤ 2 * (k + μ)`. -/
theorem erank_add_blockTranspose_exact_of_one_le {T d : ℕ}
    {X : Matrix (Fin T) (Fin T × Fin d) ℝ} (hX : X ≠ 0)
    (hinner : 0 ≤ ⟪X, blockTranspose X⟫_ℝ) {c₂ : ℝ} (hc₂ : 1 ≤ c₂)
    (hspec : c₂ * max (Matrix.spectralNorm X ^ 2) (Matrix.spectralNorm (blockTranspose X) ^ 2) ≤
      Matrix.spectralNorm (X + blockTranspose X) ^ 2) :
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 ≤ effectiveRank (X + Y) ∧
      effectiveRank (X + Y) ≤ 2 * (k + μ) ∧
      μ ≤ (Y.rank : ℝ) ∧ Y.rank ≤ min T (X.rank * d) := by
  have hc₂_pos : 0 < c₂ := by linarith
  obtain ⟨hlow, hupp, hr1, hr2⟩ := erank_add_blockTranspose_exact hX hinner hc₂_pos hspec
  exact ⟨hlow, erank_add_mul_le_two_mul (div_le_self (by norm_num) hc₂) hupp, hr1, hr2⟩

/-- Exact Frobenius-orthogonality regime (`⟪X, blockTranspose X⟫_ℝ = 0`), giving the sharpened
upper bound `effectiveRank (X + blockTranspose X) ≤ (1 / c₂) * (k + μ)` for any `0 < c₂`. -/
theorem erank_add_blockTranspose_orth {T d : ℕ}
    {X : Matrix (Fin T) (Fin T × Fin d) ℝ} (hX : X ≠ 0)
    (hinner : ⟪X, blockTranspose X⟫_ℝ = 0) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hspec : c₂ * max (Matrix.spectralNorm X ^ 2) (Matrix.spectralNorm (blockTranspose X) ^ 2) ≤
      Matrix.spectralNorm (X + blockTranspose X) ^ 2) :
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 ≤ effectiveRank (X + Y) ∧
      effectiveRank (X + Y) ≤ (1 / c₂) * (k + μ) ∧
      μ ≤ (Y.rank : ℝ) ∧ Y.rank ≤ min T (X.rank * d) := by
  have hY : blockTranspose X ≠ 0 := blockTranspose_ne_zero hX
  have hlow :
      2 * effectiveRank X * effectiveRank (blockTranspose X) /
          (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank (blockTranspose X))) ^ 2 ≤
        effectiveRank (X + blockTranspose X) := by
    simp only [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_harmonic_lower_bound_of_inner_nonneg hX hY
      (frobenius_norm_blockTranspose X) hinner.ge
  have hupp :
      effectiveRank (X + blockTranspose X) ≤
        (1 / c₂) * (effectiveRank X + effectiveRank (blockTranspose X)) := by
    simp only [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_add_le_of_bounds zero_le_one hc₂
      (frobenius_norm_sq_add_le_of_inner_nonpos hinner.le) hspec
  exact ⟨hlow, hupp, effectiveRank_blockTranspose_le_rank X⟩

/-- Corollary of `erank_add_blockTranspose_orth` for `c₂ = 1 / 2` (more generally `1 / 2 ≤ c₂`),
matching the `2 * (k + μ)` upper bound of `thm:erank-bound-blocktranspose` with factor-`1/2`
spectral-incoherence slack. -/
theorem erank_add_blockTranspose_orth_half {T d : ℕ}
    {X : Matrix (Fin T) (Fin T × Fin d) ℝ} (hX : X ≠ 0)
    (hinner : ⟪X, blockTranspose X⟫_ℝ = 0) {c₂ : ℝ} (hc₂ : 1 / 2 ≤ c₂)
    (hspec : c₂ * max (Matrix.spectralNorm X ^ 2) (Matrix.spectralNorm (blockTranspose X) ^ 2) ≤
      Matrix.spectralNorm (X + blockTranspose X) ^ 2) :
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 ≤ effectiveRank (X + Y) ∧
      effectiveRank (X + Y) ≤ 2 * (k + μ) ∧
      μ ≤ (Y.rank : ℝ) ∧ Y.rank ≤ min T (X.rank * d) := by
  have hc₂_pos : 0 < c₂ := by linarith
  obtain ⟨hlow, hupp, hr1, hr2⟩ := erank_add_blockTranspose_orth hX hinner hc₂_pos hspec
  have hdiv : 1 / c₂ ≤ 2 := (div_le_iff₀ hc₂_pos).mpr (by linarith)
  exact ⟨hlow, erank_add_mul_le_two_mul hdiv hupp, hr1, hr2⟩

/-- Quantitative `(ε, δ)`-approximation version of `thm:erank-bound-blocktranspose`: assuming
`|⟪X, blockTranspose X⟫_ℝ| ≤ ε * ‖X‖ ^ 2` (`0 ≤ ε < 1`) and
`(1 - δ) * max ‖X‖₂^2 ‖blockTranspose X‖₂^2 ≤ ‖X + blockTranspose X‖₂^2` (`δ < 1`). -/
theorem erank_add_blockTranspose_approx {T d : ℕ}
    {X : Matrix (Fin T) (Fin T × Fin d) ℝ} (hX : X ≠ 0)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hinner : |⟪X, blockTranspose X⟫_ℝ| ≤ ε * ‖X‖ ^ 2)
    (hspec : (1 - δ) * max (Matrix.spectralNorm X ^ 2)
        (Matrix.spectralNorm (blockTranspose X) ^ 2) ≤
      Matrix.spectralNorm (X + blockTranspose X) ^ 2) :
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    (1 - ε) * (2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2) ≤ effectiveRank (X + Y) ∧
      effectiveRank (X + Y) ≤ ((1 + ε) / (1 - δ)) * (k + μ) ∧
      μ ≤ (Y.rank : ℝ) ∧ Y.rank ≤ min T (X.rank * d) := by
  let Y := blockTranspose X
  have hY : Y ≠ 0 := blockTranspose_ne_zero hX
  have hfn : ‖Y‖ = ‖X‖ := frobenius_norm_blockTranspose X
  have hfnX : 0 < ‖X‖ := (norm_nonneg X).lt_of_ne' (by simp [hX])
  have hinner_bounds := abs_le.mp hinner
  have hsum_sq : ‖X + Y‖ ^ 2 = 2 * ‖X‖ ^ 2 + 2 * ⟪X, Y⟫_ℝ := by
    rw [norm_add_sq_real, hfn]
    ring
  have hfrob_low : 2 * (1 - ε) * ‖X‖ ^ 2 ≤ ‖X + Y‖ ^ 2 := by
    rw [hsum_sq]
    linarith [hinner_bounds.1]
  have hfrob_upp : ‖X + Y‖ ^ 2 ≤ (1 + ε) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    rw [hsum_sq, hfn]
    linarith [hinner_bounds.2]
  have hXY_ne : X + Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hfrob_low
    have hpos : 0 < 2 * (1 - ε) * ‖X‖ ^ 2 :=
      mul_pos (mul_pos two_pos (sub_pos.mpr hε1)) (sq_pos_of_pos hfnX)
    linarith
  have hlow :
      (1 - ε) * (2 * effectiveRank X * effectiveRank Y /
          (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank Y)) ^ 2) ≤
        effectiveRank (X + Y) := by
    have hk_pos : 0 < effectiveRank X := by
      rw [effectiveRank_eq_stableRank]
      have h1 := Matrix.one_le_stableRank hX
      linarith
    have hmu_pos : 0 < effectiveRank Y := by
      rw [effectiveRank_eq_stableRank]
      have h1 := Matrix.one_le_stableRank hY
      linarith
    have hX_sp : 0 < Matrix.spectralNorm X :=
      (Matrix.spectralNorm_nonneg X).lt_of_ne' (mt (Matrix.spectralNorm_eq_zero_iff X).mp hX)
    have hY_sp : 0 < Matrix.spectralNorm Y :=
      (Matrix.spectralNorm_nonneg Y).lt_of_ne' (mt (Matrix.spectralNorm_eq_zero_iff Y).mp hY)
    have hXY_sp_pos : 0 < Matrix.spectralNorm (X + Y) ^ 2 := by
      have hpos : 0 < Matrix.spectralNorm (X + Y) :=
        (Matrix.spectralNorm_nonneg _).lt_of_ne' (mt (Matrix.spectralNorm_eq_zero_iff _).mp hXY_ne)
      exact sq_pos_of_pos hpos
    have hsp_X_eq : Matrix.spectralNorm X = ‖X‖ / Real.sqrt (effectiveRank X) := by
      rw [effectiveRank_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq hX_sp.le]
      field_simp
    have hsp_Y_eq : Matrix.spectralNorm Y = ‖X‖ / Real.sqrt (effectiveRank Y) := by
      rw [effectiveRank_def, ← hfn, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq hY_sp.le]
      field_simp
    have hsum_sp_sq :
        Matrix.spectralNorm (X + Y) ^ 2 ≤
          (‖X‖ / Real.sqrt (effectiveRank X) + ‖X‖ / Real.sqrt (effectiveRank Y)) ^ 2 := by
      rw [← hsp_X_eq, ← hsp_Y_eq]
      exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_add_le X Y) 2
    have hdiv :
        2 * (1 - ε) * ‖X‖ ^ 2 /
            (‖X‖ / Real.sqrt (effectiveRank X) + ‖X‖ / Real.sqrt (effectiveRank Y)) ^ 2 ≤
          ‖X + Y‖ ^ 2 / Matrix.spectralNorm (X + Y) ^ 2 :=
      div_le_div₀ (sq_nonneg _) hfrob_low hXY_sp_pos hsum_sp_sq
    have halg :
        2 * (1 - ε) * ‖X‖ ^ 2 /
            (‖X‖ / Real.sqrt (effectiveRank X) + ‖X‖ / Real.sqrt (effectiveRank Y)) ^ 2 =
          (1 - ε) * (2 * effectiveRank X * effectiveRank Y /
            (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank Y)) ^ 2) := by
      have hsx : Real.sqrt (effectiveRank X) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hsy : Real.sqrt (effectiveRank Y) ≠ 0 := (Real.sqrt_pos.mpr hmu_pos).ne'
      have hmul_eq :
          ‖X‖ / Real.sqrt (effectiveRank X) + ‖X‖ / Real.sqrt (effectiveRank Y) =
            ‖X‖ * (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank Y)) /
              (Real.sqrt (effectiveRank X) * Real.sqrt (effectiveRank Y)) := by
        field_simp
        ring
      rw [hmul_eq, div_pow, mul_pow, div_div_eq_mul_div, mul_pow,
        Real.sq_sqrt hk_pos.le, Real.sq_sqrt hmu_pos.le]
      have hX2 : ‖X‖ ^ 2 ≠ 0 := (sq_pos_of_pos hfnX).ne'
      field_simp
    rw [← halg]
    exact hdiv.trans_eq (effectiveRank_def (X + Y)).symm
  have hupp :
      effectiveRank (X + Y) ≤ ((1 + ε) / (1 - δ)) * (effectiveRank X + effectiveRank Y) := by
    simp only [effectiveRank_eq_stableRank]
    exact Matrix.stableRank_add_le_of_bounds (by linarith) (sub_pos.mpr hδ1) hfrob_upp hspec
  exact ⟨hlow, hupp, effectiveRank_blockTranspose_le_rank X⟩

/-- Corollary of `erank_add_blockTranspose_approx` when `1 + ε ≤ 2 * (1 - δ)`, yielding the
`2 * (k + μ)` upper bound of `thm:erank-bound-blocktranspose`. -/
theorem erank_add_blockTranspose_approx_le_two_mul {T d : ℕ}
    {X : Matrix (Fin T) (Fin T × Fin d) ℝ} (hX : X ≠ 0)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ1 : δ < 1)
    (hslack : 1 + ε ≤ 2 * (1 - δ))
    (hinner : |⟪X, blockTranspose X⟫_ℝ| ≤ ε * ‖X‖ ^ 2)
    (hspec : (1 - δ) * max (Matrix.spectralNorm X ^ 2)
        (Matrix.spectralNorm (blockTranspose X) ^ 2) ≤
      Matrix.spectralNorm (X + blockTranspose X) ^ 2) :
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    (1 - ε) * (2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2) ≤ effectiveRank (X + Y) ∧
      effectiveRank (X + Y) ≤ 2 * (k + μ) ∧
      μ ≤ (Y.rank : ℝ) ∧ Y.rank ≤ min T (X.rank * d) := by
  obtain ⟨hlow, hupp, hr1, hr2⟩ :=
    erank_add_blockTranspose_approx hX hε0 hε1 hδ1 hinner hspec
  have hdiv : (1 + ε) / (1 - δ) ≤ 2 := (div_le_iff₀ (sub_pos.mpr hδ1)).mpr hslack
  exact ⟨hlow, erank_add_mul_le_two_mul hdiv hupp, hr1, hr2⟩

end EffectiveRankBounds

/-! ### 3. Sharpness Counterexample and Non-Vacuity Witness -/

section CounterexamplesAndWitnesses

/-- Sharpness counterexample on `Fin 2 × (Fin 2 × Fin 1)`: the skew-symmetric matrix
`X = !![0, 1; -1, 0]` satisfies `X ≠ 0`, `k = μ = 2`, `Y = blockTranspose X = -X`,
`⟪X, Y⟫_ℝ < 0`, `X + Y = 0`, and `effectiveRank (X + Y) = 0 < 1 = 2 * k * μ / (√k + √μ) ^ 2`,
demonstrating that approximate Frobenius orthogonality (`⟪X, Y⟫_ℝ ≈ 0`) is essential for the lower
bound of `thm:erank-bound-blocktranspose`. -/
theorem erank_add_blockTranspose_neg_inner_counterexample :
    let X : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ :=
      Matrix.of fun i js ↦ !![(0 : ℝ), 1; -1, 0] i js.1
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    X ≠ 0 ∧ Y = -X ∧ ⟪X, Y⟫_ℝ < 0 ∧ k = 2 ∧ μ = 2 ∧ X + Y = 0 ∧
      effectiveRank (X + Y) = 0 ∧
      2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 = 1 ∧
      effectiveRank (X + Y) < 2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 := by
  let X : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun i js ↦ !![(0 : ℝ), 1; -1, 0] i js.1
  let Y := blockTranspose X
  have hX : X ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ ↦ M 0 (1, 0)) h0
    norm_num [X] at h01
  have hY_neg : Y = -X := by
    ext i ⟨j, s⟩
    fin_cases i <;> fin_cases j <;> fin_cases s <;>
      simp [Y, X, blockTranspose_apply]
  have hfrobX : ‖X‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [X, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hinner_neg : ⟪X, Y⟫_ℝ < 0 := by
    rw [hY_neg, inner_neg_right, real_inner_self_eq_norm_sq, hfrobX]
    norm_num
  have hspecX : Matrix.spectralNorm X = 1 := by
    refine le_antisymm ((Matrix.spectralNorm_le_iff zero_le_one).mpr fun v ↦ ?_) ?_
    · rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h0 : (X.toEuclideanLin v).ofLp 0 = v.ofLp (1, 0) := by
        simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two]
      have h1 : (X.toEuclideanLin v).ofLp 1 = -v.ofLp (0, 0) := by
        simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two]
      rw [Fin.sum_univ_two, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1, neg_sq]
      linarith
    · let e0 : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
        WithLp.toLp 2 (fun js : Fin 2 × Fin 1 ↦ if js = (0, 0) then (1 : ℝ) else 0)
      have he0 : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e0]
      have hXe0 : ‖X.toEuclideanLin e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have h0 : (X.toEuclideanLin e0).ofLp 0 = 0 := by
          simp [X, e0, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
        have h1 : (X.toEuclideanLin e0).ofLp 1 = -1 := by
          simp [X, e0, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        simp [h0, h1]
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm X e0
      rwa [hXe0, he0, mul_one] at hbd
  have hk : effectiveRank X = 2 := by
    rw [effectiveRank_def, hfrobX, hspecX]
    norm_num
  have hmu : effectiveRank Y = 2 := by
    rw [hY_neg, effectiveRank_eq_stableRank, Matrix.stableRank_neg, ← effectiveRank_eq_stableRank,
      hk]
  have hsum0 : X + Y = 0 := by
    rw [hY_neg, add_neg_cancel]
  have herank0 : effectiveRank (X + Y) = 0 := by
    rw [hsum0, effectiveRank_eq_stableRank, Matrix.stableRank_zero]
  have hrhs :
      2 * effectiveRank X * effectiveRank Y /
          (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank Y)) ^ 2 = 1 := by
    rw [hk, hmu, ← two_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hX, hY_neg, hinner_neg, hk, hmu, hsum0, herank0, hrhs, ?_⟩
  rw [herank0, hrhs]
  norm_num

/-- Non-degenerate concrete witness on `Fin 4 × (Fin 4 × Fin 1)` with entries `(0, (1, 0)) ↦ 2` and
`(2, (3, 0)) ↦ 1`: satisfies `X ≠ 0`, `X.rank = 2`, `1 < effectiveRank X < X.rank`, exact
Frobenius orthogonality `⟪X, Y⟫_ℝ = 0`, exact spectral incoherence
`‖X + Y‖₂^2 = max (‖X‖₂^2) (‖Y‖₂^2)`, and all inequalities of `thm:erank-bound-blocktranspose`
with strict effective-rank bounds. -/
theorem erank_add_blockTranspose_witness :
    let X : Matrix (Fin 4) (Fin 4 × Fin 1) ℝ :=
      Matrix.of fun i js ↦
        if i = 0 ∧ js.1 = 1 then 2 else if i = 2 ∧ js.1 = 3 then 1 else 0
    let Y := blockTranspose X
    let k := effectiveRank X
    let μ := effectiveRank Y
    X ≠ 0 ∧ X.rank = 2 ∧ 1 < k ∧ k < (X.rank : ℝ) ∧
      ⟪X, Y⟫_ℝ = 0 ∧
      Matrix.spectralNorm (X + Y) ^ 2 =
        max (Matrix.spectralNorm X ^ 2) (Matrix.spectralNorm Y ^ 2) ∧
      2 * k * μ / (Real.sqrt k + Real.sqrt μ) ^ 2 < effectiveRank (X + Y) ∧
      effectiveRank (X + Y) < 2 * (k + μ) ∧
      μ < (Y.rank : ℝ) ∧ Y.rank ≤ min 4 (X.rank * 1) := by
  let X : Matrix (Fin 4) (Fin 4 × Fin 1) ℝ :=
    Matrix.of fun i js ↦
      if i = 0 ∧ js.1 = 1 then 2 else if i = 2 ∧ js.1 = 3 then 1 else 0
  let Y := blockTranspose X
  have hX : X ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4 × Fin 1) ℝ ↦ M 0 (1, 0)) h0
    norm_num [X] at h01
  have hrankX : X.rank = 2 := by
    refine le_antisymm ?_ ?_
    · have hsupp : Function.support X.row ⊆ ({0, 2} : Finset (Fin 4)) := by
        intro i hi
        rw [Function.mem_support] at hi
        fin_cases i
        · simp
        · exact False.elim (hi (by ext ⟨j, s⟩; simp [X]))
        · simp
        · exact False.elim (hi (by ext ⟨j, s⟩; simp [X]))
      exact (Matrix.rank_le_card_of_support_subset X {0, 2} hsupp).trans (by decide)
    · have hcol :
          LinearIndependent ℝ (fun a : Fin 2 ↦ X.col (if a = 0 then (1, 0) else (3, 0))) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg a
        fin_cases a
        · simpa [X, Matrix.col_apply, Fin.sum_univ_two] using congrFun hg 0
        · simpa [X, Matrix.col_apply, Fin.sum_univ_two] using congrFun hg 2
      rw [Matrix.rank_eq_finrank_span_cols]
      have hsub :
          Submodule.span ℝ (Set.range (fun a : Fin 2 ↦ X.col (if a = 0 then (1, 0) else (3, 0)))) ≤
            Submodule.span ℝ (Set.range X.col) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, rfl⟩
      have hfin := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hcol, Fintype.card_fin] at hfin
  have hrankY : Y.rank = 2 := by
    refine le_antisymm ?_ ?_
    · have hsupp : Function.support Y.row ⊆ ({1, 3} : Finset (Fin 4)) := by
        intro i hi
        rw [Function.mem_support] at hi
        fin_cases i
        · exact False.elim (hi (by ext ⟨j, s⟩; simp [Y, X, blockTranspose_apply]))
        · simp
        · exact False.elim (hi (by ext ⟨j, s⟩; simp [Y, X, blockTranspose_apply]))
        · simp
      exact (Matrix.rank_le_card_of_support_subset Y {1, 3} hsupp).trans (by decide)
    · have hcol :
          LinearIndependent ℝ (fun a : Fin 2 ↦ Y.col (if a = 0 then (0, 0) else (2, 0))) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg a
        fin_cases a
        · simpa [Y, X, blockTranspose_apply, Matrix.col_apply, Fin.sum_univ_two] using
            congrFun hg 1
        · simpa [Y, X, blockTranspose_apply, Matrix.col_apply, Fin.sum_univ_two] using
            congrFun hg 3
      rw [Matrix.rank_eq_finrank_span_cols]
      have hsub :
          Submodule.span ℝ (Set.range (fun a : Fin 2 ↦ Y.col (if a = 0 then (0, 0) else (2, 0)))) ≤
            Submodule.span ℝ (Set.range Y.col) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, rfl⟩
      have hfin := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card hcol, Fintype.card_fin] at hfin
  have hfrobX : ‖X‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [X, Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num
  have hfrobY : ‖Y‖ ^ 2 = 5 := by
    rw [frobenius_norm_blockTranspose]
    exact hfrobX
  have hinner : ⟪X, Y⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Y, X, blockTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
  have hfrobXY : ‖X + Y‖ ^ 2 = 10 := by
    rw [norm_add_sq_real, hfrobX, hfrobY, hinner]
    norm_num
  have hX_lin (v : EuclideanSpace ℝ (Fin 4 × Fin 1)) :
      (X.toEuclideanLin v).ofLp 0 = 2 * v.ofLp (1, 0) ∧
        (X.toEuclideanLin v).ofLp 1 = 0 ∧
        (X.toEuclideanLin v).ofLp 2 = v.ofLp (3, 0) ∧
        (X.toEuclideanLin v).ofLp 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    · simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · simp [X, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hspecX : Matrix.spectralNorm X = 2 := by
    refine le_antisymm ((Matrix.spectralNorm_le_iff (by norm_num)).mpr fun v ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      obtain ⟨h0, h1, h2, h3⟩ := hX_lin v
      rw [Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1, h2, h3]
      nlinarith [sq_nonneg (v.ofLp (0, 0)), sq_nonneg (v.ofLp (2, 0)), sq_nonneg (v.ofLp (3, 0))]
    · let e1 : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
        WithLp.toLp 2 (fun js : Fin 4 × Fin 1 ↦ if js = (1, 0) then (1 : ℝ) else 0)
      have he1 : ‖e1‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e1]
      have hXe1_sq : ‖X.toEuclideanLin e1‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        obtain ⟨h0, h1, h2, h3⟩ := hX_lin e1
        simp only [Real.norm_eq_abs, sq_abs]
        change (X.toEuclideanLin e1).ofLp 0 ^ 2 + (X.toEuclideanLin e1).ofLp 1 ^ 2 +
            (X.toEuclideanLin e1).ofLp 2 ^ 2 + (X.toEuclideanLin e1).ofLp 3 ^ 2 = 4
        rw [h0, h1, h2, h3]
        simp [e1]
        norm_num
      have hXe1 : ‖X.toEuclideanLin e1‖ = 2 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by norm_num [hXe1_sq])
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm X e1
      rwa [hXe1, he1, mul_one] at hbd
  have hY_lin (v : EuclideanSpace ℝ (Fin 4 × Fin 1)) :
      (Y.toEuclideanLin v).ofLp 0 = 0 ∧
        (Y.toEuclideanLin v).ofLp 1 = 2 * v.ofLp (0, 0) ∧
        (Y.toEuclideanLin v).ofLp 2 = 0 ∧
        (Y.toEuclideanLin v).ofLp 3 = v.ofLp (2, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
  have hspecY : Matrix.spectralNorm Y = 2 := by
    refine le_antisymm ((Matrix.spectralNorm_le_iff (by norm_num)).mpr fun v ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      obtain ⟨h0, h1, h2, h3⟩ := hY_lin v
      rw [Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1, h2, h3]
      nlinarith [sq_nonneg (v.ofLp (1, 0)), sq_nonneg (v.ofLp (2, 0)), sq_nonneg (v.ofLp (3, 0))]
    · let e0 : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
        WithLp.toLp 2 (fun js : Fin 4 × Fin 1 ↦ if js = (0, 0) then (1 : ℝ) else 0)
      have he0 : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e0]
      have hYe0_sq : ‖Y.toEuclideanLin e0‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        obtain ⟨h0, h1, h2, h3⟩ := hY_lin e0
        simp only [Real.norm_eq_abs, sq_abs]
        change (Y.toEuclideanLin e0).ofLp 0 ^ 2 + (Y.toEuclideanLin e0).ofLp 1 ^ 2 +
            (Y.toEuclideanLin e0).ofLp 2 ^ 2 + (Y.toEuclideanLin e0).ofLp 3 ^ 2 = 4
        rw [h0, h1, h2, h3]
        simp [e0]
        norm_num
      have hYe0 : ‖Y.toEuclideanLin e0‖ = 2 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by norm_num [hYe0_sq])
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm Y e0
      rwa [hYe0, he0, mul_one] at hbd
  have hXY_lin (v : EuclideanSpace ℝ (Fin 4 × Fin 1)) :
      ((X + Y).toEuclideanLin v).ofLp 0 = 2 * v.ofLp (1, 0) ∧
        ((X + Y).toEuclideanLin v).ofLp 1 = 2 * v.ofLp (0, 0) ∧
        ((X + Y).toEuclideanLin v).ofLp 2 = v.ofLp (3, 0) ∧
        ((X + Y).toEuclideanLin v).ofLp 3 = v.ofLp (2, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    · simp [Y, X, blockTranspose_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
  have hspecXY : Matrix.spectralNorm (X + Y) = 2 := by
    refine le_antisymm ((Matrix.spectralNorm_le_iff (by norm_num)).mpr fun v ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      obtain ⟨h0, h1, h2, h3⟩ := hXY_lin v
      rw [Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs, h0, h1, h2, h3]
      nlinarith [sq_nonneg (v.ofLp (2, 0)), sq_nonneg (v.ofLp (3, 0))]
    · let e1 : EuclideanSpace ℝ (Fin 4 × Fin 1) :=
        WithLp.toLp 2 (fun js : Fin 4 × Fin 1 ↦ if js = (1, 0) then (1 : ℝ) else 0)
      have he1 : ‖e1‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e1]
      have hXYe1_sq : ‖(X + Y).toEuclideanLin e1‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        obtain ⟨h0, h1, h2, h3⟩ := hXY_lin e1
        simp only [Real.norm_eq_abs, sq_abs]
        change ((X + Y).toEuclideanLin e1).ofLp 0 ^ 2 + ((X + Y).toEuclideanLin e1).ofLp 1 ^ 2 +
            ((X + Y).toEuclideanLin e1).ofLp 2 ^ 2 + ((X + Y).toEuclideanLin e1).ofLp 3 ^ 2 = 4
        rw [h0, h1, h2, h3]
        simp [e1]
        norm_num
      have hXYe1 : ‖(X + Y).toEuclideanLin e1‖ = 2 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (hXYe1_sq.trans (by norm_num))
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm (X + Y) e1
      rwa [hXYe1, he1, mul_one] at hbd
  have hk : effectiveRank X = 5 / 4 := by
    rw [effectiveRank_def, hfrobX, hspecX]
    norm_num
  have hmu : effectiveRank Y = 5 / 4 := by
    rw [effectiveRank_def, hfrobY, hspecY]
    norm_num
  have herankXY : effectiveRank (X + Y) = 5 / 2 := by
    rw [effectiveRank_def, hfrobXY, hspecXY]
    norm_num
  have hharm :
      2 * effectiveRank X * effectiveRank Y /
          (Real.sqrt (effectiveRank X) + Real.sqrt (effectiveRank Y)) ^ 2 = 5 / 8 := by
    rw [hk, hmu, ← two_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hX, hrankX, ?_, ?_, hinner, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]; norm_num
  · rw [hk, hrankX]; norm_num
  · rw [hspecX, hspecY, hspecXY]; norm_num
  · rw [hharm, herankXY]; norm_num
  · rw [herankXY, hk, hmu]; norm_num
  · rw [hmu, hrankY]; norm_num
  · rw [hrankX, hrankY]; decide

end CounterexamplesAndWitnesses

end Papers.arxiv_2605_23191
