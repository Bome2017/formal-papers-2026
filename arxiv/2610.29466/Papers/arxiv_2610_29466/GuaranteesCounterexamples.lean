module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29466.ApproximationGuarantees

import PaperLib.Analysis.BanachUniversality.Hadamard
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Witness and Sharpness Counterexamples for Spectral AMM

Non-vacuity witness and sharpness counterexamples for the spectral approximate matrix
multiplication guarantees of Neophytos Charalambides, Mert Pilanci, and Alfred O. Hero,
*Approximate Matrix Multiplication through Joint Leverage Score Sampling* (`arXiv:2610.29466v1`,
`latex_version.tex`, lines 683–814). All results in this module are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29466.general_thm_nonvacuous_witness`: distinct-matrix `4 × 2` witness for
  `general_thm_exact` and `cor_main_thm`.
- `Papers.arxiv_2610_29466.ass_variance_original_counterexample`: `32 × 4` block-Walsh
  counterexample to original `\eqref{ass_variance}` (`latex_version.tex`, line 692).
- `Papers.arxiv_2610_29466.general_thm_unbounded_eps_counterexample`: strictly tall `2d × d`
  unbounded-`ε` counterexample (`d < N`, `r < N`, positive row leverage scores) to
  `\label{general_thm}` (`latex_version.tex`, line 706).
- `Papers.arxiv_2610_29466.lvg_score_sampling_dim_free_counterexample`: strictly tall `2d × d`
  dimension-free sample-size counterexample (`0 < r < d < N`, positive row leverage scores) to
  `\label{lvg_score_sampling_thm}` (`latex_version.tex`, line 812).

## Source correspondence

- `latex_version.tex`, Subsection `\label{guar_sec}`,
  `\eqref{ass_variance}`, and
  `\label{lvg_score_sampling_thm}` (`arXiv:2610.29466v1`, lines 683–814).

## Formalization Notes

1. `ass_variance_original_counterexample`: `32 × 4` orthonormal-column matrices `(U_A, U_B)` satisfy
   original `\eqref{ass_variance}` (`4 / 5 ≤ 10 / 9 = μ / τ`) while `‖E[Xᵀ * X]‖ ≥ 144 / 25 > 5`
   at `β = 1`.
2. `general_thm_unbounded_eps_counterexample`: omitting bounded `ε` (`ε ≤ 1`) in
   `\label{general_thm}` fails for every universal constant `C > 0` on strictly tall `2d × d`
   orthonormal-column matrices (`d < N = 2d`, `r = 1 < N`, row leverage scores `1 / 2 > 0`) at
   `ε = d / 2`.
3. `lvg_score_sampling_dim_free_counterexample`: omitting `d` in `r = Θ(log(2/δ) / (β ε²))` in
   `\label{lvg_score_sampling_thm}` fails for every universal constant `C > 0` on strictly tall
   `2d × d` orthonormal-column matrices (`0 < r < d < N = 2d`, row leverage scores `1 / 2 > 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder

/-! ### Shared Matrix Operator-Norm Helpers -/

private lemma abs_entry_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hcoord : (M.toEuclideanLin ej) i = M i j := by simp [ej, toEuclideanLin, toLpLin_apply]
  have hsq : |M i j| ^ 2 ≤ ‖M.toEuclideanLin ej‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hcoord, ← Real.norm_eq_abs]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(M.toEuclideanLin ej) k‖) (Finset.mem_univ i)
  exact ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq).trans
    ((M.l2_opNorm_mulVec ej).trans_eq (by rw [hej, mul_one]))

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma inv_sqrt_eight_sq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]

/-! ### 1. Distinct-Matrix Non-Vacuity Witness (`general_thm_nonvacuous_witness`) -/

section NonVacuousWitness

private def witnessUA : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 then 1 / Real.sqrt 2 else 0

private def witnessUB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 % 2 = j.1 then 1 / Real.sqrt 2 else 0

private lemma witnessUA_orthonormal : witnessUAᵀ * witnessUA = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [witnessUA, Matrix.mul_apply, Fin.sum_univ_four, inv_sqrt_two_mul_self] <;> norm_num

private lemma witnessUB_orthonormal : witnessUBᵀ * witnessUB = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [witnessUB, Matrix.mul_apply, Fin.sum_univ_four, inv_sqrt_two_mul_self] <;> norm_num

private lemma leverageScore_witnessUA (i : Fin 4) : leverageScore witnessUA i = 1 / 2 := by
  fin_cases i <;>
    simp [leverageScore_def, witnessUA, Fin.sum_univ_two, Real.norm_eq_abs, sq,
      inv_sqrt_two_mul_self]

private lemma leverageScore_witnessUB (i : Fin 4) : leverageScore witnessUB i = 1 / 2 := by
  fin_cases i <;>
    simp [leverageScore_def, witnessUB, Fin.sum_univ_two, Real.norm_eq_abs, sq,
      inv_sqrt_two_mul_self]

private lemma l2_opNorm_diagonal_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    ‖Matrix.diagonal (![a, b] : Fin 2 → ℝ)‖ = a := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha).mpr fun i ↦ ?_) ?_
  · fin_cases i
    · simp [Real.norm_of_nonneg ha]
    · simpa [Real.norm_of_nonneg hb] using hab
  · simpa [Real.norm_of_nonneg ha] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0

private lemma l2_opNorm_and_rank_of_orthonormal_mul_diag {U : Matrix (Fin 4) (Fin 2) ℝ}
    (hU : Uᵀ * U = 1) {s₀ s₁ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₀) :
    let D : CompactSVD 4 2 2 := ⟨U, ![s₀, s₁], 1⟩
    ‖D.eval‖ = s₀ ∧ D.eval.rank = 2 := by
  intro D
  have hs₀ : 0 < s₀ := lt_of_lt_of_le hs₁ hs
  have hgram : D.evalᵀ * D.eval = Matrix.diagonal ![s₀ ^ 2, s₁ ^ 2] := by
    rw [CompactSVD.eval_def, Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ U (Matrix.diagonal D.s), hU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, sq]
  have hnorm_sq : ‖D.eval‖ * ‖D.eval‖ = s₀ ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self D.eval,
      Matrix.conjTranspose_eq_transpose_of_trivial, hgram]
    exact l2_opNorm_diagonal_pair (by positivity) (by positivity) (pow_le_pow_left₀ hs₁.le hs 2)
  have hinv : Matrix.diagonal ![(s₀ ^ 2)⁻¹, (s₁ ^ 2)⁻¹] * (D.evalᵀ * D.eval) = 1 := by
    rw [hgram, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [inv_mul_cancel₀ (sq_pos_of_pos hs₀).ne', inv_mul_cancel₀ (sq_pos_of_pos hs₁).ne']
  have hrank_le : D.eval.rank ≤ 2 := D.eval.rank_le_width.trans_eq (Fintype.card_fin 2)
  have hrank_ge : 2 ≤ D.eval.rank := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ (D.evalᵀ * D.eval).rank :=
      hinv ▸ Matrix.rank_mul_le_right _ _
    rw [Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.trans (Matrix.rank_mul_le_right D.evalᵀ D.eval)
  exact ⟨by nlinarith [norm_nonneg D.eval, hs₀], le_antisymm hrank_le hrank_ge⟩

/-- **Non-vacuity witness for `general_thm_exact` and `cor_main_thm`**: explicit `4 × 2` full-rank
matrices `A ≠ B` with distinct orthonormal left singular bases `D_A.U ≠ D_B.U` and nonzero product
`Aᵀ * B ≠ 0` jointly satisfying `D_A.IsCompactSVD A`, `D_B.IsCompactSVD B`,
`0 < tauJointScore D_A.U D_B.U`, `assVariance D_A.U D_B.U`, and the sample-size condition at
`r = 256`, `ε = 1 / 2`, `δ = 1 / 4`, yielding success probability at least `3 / 4` for both
`spAmmChar` and `jlsEstimator` at error `ε_tilde = 6 = (1 / 2) * (‖A‖ * ‖B‖)`. -/
theorem general_thm_nonvacuous_witness :
    ∃ (A B : Matrix (Fin 4) (Fin 2) ℝ) (D_A D_B : CompactSVD 4 2 2)
      (hτ : 0 < tauJointScore D_A.U D_B.U),
      D_A.U ≠ D_B.U ∧ A ≠ B ∧ Aᵀ * B ≠ 0 ∧ A.rank = 2 ∧ B.rank = 2 ∧
        ‖A‖ = 3 ∧ ‖B‖ = 4 ∧
        D_A.IsCompactSVD A ∧ D_B.IsCompactSVD B ∧ assVariance D_A.U D_B.U ∧
        (16 / 3 : ℝ) * muDimBound 2 2 * Real.log (2 * muDimBound 2 2 / (1 / 4 : ℝ)) /
          (1 / 2 : ℝ) ^ 2 ≤ (256 : ℕ) ∧
        (3 / 4 : ℝ) ≤ (jlsProductMeasure hτ 256).real
          {ω | spAmmChar D_A.U D_B.U
            (jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) ω) (1 / 2 : ℝ)} ∧
        (3 / 4 : ℝ) ≤ (jlsProductMeasure hτ 256).real
          {ω | ‖Aᵀ * B - jlsEstimator A B (fun i ↦ (jointLeveragePMF hτ i).toReal) ω‖ ≤ 6} := by
  let D_A : CompactSVD 4 2 2 := ⟨witnessUA, ![3, 2], 1⟩
  let D_B : CompactSVD 4 2 2 := ⟨witnessUB, ![4, 1], 1⟩
  let A : Matrix (Fin 4) (Fin 2) ℝ := D_A.eval
  let B : Matrix (Fin 4) (Fin 2) ℝ := D_B.eval
  have hUA : D_A.Uᵀ * D_A.U = 1 := witnessUA_orthonormal
  have hUB : D_B.Uᵀ * D_B.U = 1 := witnessUB_orthonormal
  have hUne : D_A.U ≠ D_B.U := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    simp only [D_A, D_B, witnessUA, witnessUB, Matrix.of_apply] at h10; norm_num at h10
  have hjls (i : Fin 4) : jointLeverageScore D_A.U D_B.U i i = 1 / 2 := by
    dsimp only [D_A, D_B]
    rw [jointLeverageScore_def, leverageScore_witnessUA i, leverageScore_witnessUB i, ← sq,
      Real.sqrt_sq (by norm_num)]
  have htau : tauJointScore D_A.U D_B.U = 2 := by
    rw [tauJointScore_def, Fin.sum_univ_four]; simp only [hjls]; norm_num
  have hτ : 0 < tauJointScore D_A.U D_B.U := by linarith
  have hass : assVariance D_A.U D_B.U := by
    rw [assVariance_def]; intro i
    have ha1 : alphaRatio D_A.U D_B.U i = 1 := by
      dsimp only [D_A, D_B]; simp [alphaRatio_def, leverageScore_witnessUA, leverageScore_witnessUB]
    have ha2 : alphaRatio D_B.U D_A.U i = 1 := by
      dsimp only [D_A, D_B]; simp [alphaRatio_def, leverageScore_witnessUA, leverageScore_witnessUB]
    rw [ha1, ha2, muDimBound_self, htau]; norm_num
  have hDA : D_A.IsCompactSVD A := (CompactSVD.isCompactSVD_iff D_A A).mpr
    ⟨hUA, by simp [D_A], fun i ↦ by fin_cases i <;> simp [D_A], rfl⟩
  have hDB : D_B.IsCompactSVD B := (CompactSVD.isCompactSVD_iff D_B B).mpr
    ⟨hUB, by simp [D_B], fun i ↦ by fin_cases i <;> simp [D_B], rfl⟩
  obtain ⟨hnormA, hrankA⟩ := l2_opNorm_and_rank_of_orthonormal_mul_diag witnessUA_orthonormal
    (s₀ := 3) (s₁ := 2) (by norm_num) (by norm_num)
  obtain ⟨hnormB, hrankB⟩ := l2_opNorm_and_rank_of_orthonormal_mul_diag witnessUB_orthonormal
    (s₀ := 4) (s₁ := 1) (by norm_num) (by norm_num)
  have hAneB : A ≠ B := fun h ↦ by linarith [congrArg norm h, hnormA, hnormB]
  have hAB_nz : Aᵀ * B ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp only [A, B, D_A, D_B, CompactSVD.eval_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_four, Fin.sum_univ_two, witnessUA,
      witnessUB, Matrix.of_apply] at h00
    norm_num [inv_sqrt_two_mul_self] at h00
  have hr_sp : (16 / 3 : ℝ) * muDimBound 2 2 * Real.log (2 * muDimBound 2 2 / (1 / 4 : ℝ)) /
      (1 / 2 : ℝ) ^ 2 ≤ (256 : ℕ) := by
    rw [muDimBound_self]
    have h16 : (2 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ)) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hval : (16 / 3 : ℝ) * ((2 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.log 2) / (1 / 2 : ℝ) ^ 2 =
        (512 / 3 : ℝ) * Real.log 2 := by push_cast; ring
    rw [hval]; push_cast; linarith
  have hr_cor : (16 / 3 : ℝ) * muDimBound 2 2 * Real.log (2 * muDimBound 2 2 / (1 / 4 : ℝ)) *
      (‖A‖ * ‖B‖) ^ 2 / (6 : ℝ) ^ 2 ≤ (256 : ℕ) :=
    le_of_eq_of_le (by rw [hnormA, hnormB]; ring) hr_sp
  have hprob_sp := general_thm_exact (r := 256) hUA hUB hτ hass
    (by norm_num) (by norm_num) (by norm_num) hr_sp
  have hprob_cor := cor_main_thm (r := 256) hDA hDB (le_refl 2) hτ hass
    (by norm_num) (by norm_num) (by rw [hnormA, hnormB]; norm_num) hr_cor
  have hsqrt1 : Real.sqrt (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by norm_num
  rw [hsqrt1, max_self, mul_one] at hprob_sp; rw [hsqrt1, mul_one] at hprob_cor
  exact ⟨A, B, D_A, D_B, hτ, hUne, hAneB, hAB_nz, hrankA, hrankB, hnormA, hnormB, hDA, hDB,
    hass, hr_sp, by linarith, by linarith⟩

end NonVacuousWitness

/-! ### 2. Block-Walsh Variance-Envelope Counterexample -/

section AssVarianceCounterexample

open NormedSpace.JohnsonSzankowski

private abbrev blkEquiv : Fin 4 × Fin (2 ^ 3) ≃ Fin 32 := finProdFinEquiv

private def blockWeights : Fin 4 → ℝ := ![4 / 5, 2 / 5, 2 / 5, 1 / 5]

private lemma blockWeights_pos (b : Fin 4) : 0 < blockWeights b := by
  fin_cases b <;> simp [blockWeights]

private lemma sum_blockWeights_sq : ∑ b : Fin 4, blockWeights b ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  simp only [blockWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma walsh3_sq (k c : Fin (2 ^ 3)) : walsh 3 k c ^ 2 = 1 := by
  rw [← sq_abs, abs_walsh 3 k c, one_pow]

private lemma inv_sqrt8_walsh_sq (k c : Fin (2 ^ 3)) :
    ((1 / Real.sqrt 8) * walsh 3 k c) ^ 2 = 1 / 8 := by
  calc ((1 / Real.sqrt 8) * walsh 3 k c) ^ 2
      = ((1 / Real.sqrt 8) * (1 / Real.sqrt 8)) * walsh 3 k c ^ 2 := by ring
    _ = 1 / 8 := by rw [inv_sqrt_eight_sq, walsh3_sq, mul_one]

private def walshUA : Matrix (Fin 32) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    let p := blkEquiv.symm i
    blockWeights p.1 * ((1 / Real.sqrt 8) * walsh 3 p.2 ⟨j.1 + 1, by omega⟩)

private def walshUB : Matrix (Fin 32) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    let p := blkEquiv.symm i
    if j = p.1 then (1 / Real.sqrt 8) * walsh 3 p.2 0 else 0

private lemma walshUA_orthonormal : walshUAᵀ * walshUA = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp blkEquiv, Fintype.sum_prod_type]
  simp only [walshUA, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  have hinner (b : Fin 4) :
      ∑ k : Fin (2 ^ 3),
          (blockWeights b * ((1 / Real.sqrt 8) * walsh 3 k ⟨j₁.1 + 1, by omega⟩)) *
          (blockWeights b * ((1 / Real.sqrt 8) * walsh 3 k ⟨j₂.1 + 1, by omega⟩)) =
        blockWeights b ^ 2 * (1 / 8) * if j₁ = j₂ then (8 : ℝ) else 0 := by
    have hrew (k : Fin (2 ^ 3)) :
        (blockWeights b * ((1 / Real.sqrt 8) * walsh 3 k ⟨j₁.1 + 1, by omega⟩)) *
        (blockWeights b * ((1 / Real.sqrt 8) * walsh 3 k ⟨j₂.1 + 1, by omega⟩)) =
        (blockWeights b ^ 2 * ((1 / Real.sqrt 8) * (1 / Real.sqrt 8))) *
          (walsh 3 k ⟨j₁.1 + 1, by omega⟩ * walsh 3 k ⟨j₂.1 + 1, by omega⟩) := by ring
    simp_rw [hrew, inv_sqrt_eight_sq, ← Finset.mul_sum]
    have hortho := walsh_col_ortho 3 ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1 + 1, by omega⟩
    have hiff : (⟨j₁.1 + 1, by omega⟩ : Fin (2 ^ 3)) = ⟨j₂.1 + 1, by omega⟩ ↔ j₁ = j₂ := by
      simp [Fin.ext_iff]
    simp only [hortho, hiff]; split_ifs <;> norm_num
  simp_rw [hinner]
  by_cases hj : j₁ = j₂ <;> simp [hj, sum_blockWeights_sq]

private lemma walshUB_orthonormal : walshUBᵀ * walshUB = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp blkEquiv, Fintype.sum_prod_type]
  simp only [walshUB, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte]
    rw [Finset.sum_eq_single j₁
      (fun b _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, ← sq, inv_sqrt8_walsh_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases hb : j₁ = b
    · subst hb; simp [Ne.symm hj]
    · simp [hb]

private lemma walshUA_transpose_mul_walshUB : walshUAᵀ * walshUB = 0 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.zero_apply, ← Equiv.sum_comp blkEquiv, Fintype.sum_prod_type]
  simp only [walshUA, walshUB, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : j₂ = b
  · subst hb; simp only [↓reduceIte]
    have hrew (k : Fin (2 ^ 3)) :
        (blockWeights j₂ * ((1 / Real.sqrt 8) * walsh 3 k ⟨j₁.1 + 1, by omega⟩)) *
          ((1 / Real.sqrt 8) * walsh 3 k 0) =
        (blockWeights j₂ * ((1 / Real.sqrt 8) * (1 / Real.sqrt 8))) *
          (walsh 3 k ⟨j₁.1 + 1, by omega⟩ * walsh 3 k 0) := by ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hortho := walsh_col_ortho 3 ⟨j₁.1 + 1, by omega⟩ 0
    have hne : (⟨j₁.1 + 1, by omega⟩ : Fin (2 ^ 3)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    rw [hortho]; simp [hne]
  · simp [hb]

private lemma leverageScore_walshUA (i : Fin 32) :
    leverageScore walshUA i = blockWeights (blkEquiv.symm i).1 ^ 2 / 2 := by
  rw [leverageScore_def]
  have hterm (j : Fin 4) : ‖walshUA i j‖ ^ 2 = blockWeights (blkEquiv.symm i).1 ^ 2 / 8 := by
    dsimp only [walshUA]
    rw [Matrix.of_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_sqrt8_walsh_sq]; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma leverageScore_walshUB (i : Fin 32) : leverageScore walshUB i = 1 / 8 := by
  let p := blkEquiv.symm i
  rw [leverageScore_def, Finset.sum_eq_single p.1
    (fun j _ hne ↦ by simp [walshUB, p, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  dsimp only [walshUB]
  rw [Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  change (if p.1 = p.1 then (1 / Real.sqrt 8) * walsh 3 p.2 0 else 0) ^ 2 = 1 / 8
  simp only [↓reduceIte, inv_sqrt8_walsh_sq]

private lemma jointLeverageScore_walsh (i : Fin 32) :
    jointLeverageScore walshUA walshUB i i = blockWeights (blkEquiv.symm i).1 / 4 := by
  let b := (blkEquiv.symm i).1
  have hb : 0 < blockWeights b := blockWeights_pos b
  rw [jointLeverageScore_def, leverageScore_walshUA i, leverageScore_walshUB i]
  change Real.sqrt (blockWeights b ^ 2 / 2 * (1 / 8)) = blockWeights b / 4
  rw [show blockWeights b ^ 2 / 2 * (1 / 8) = (blockWeights b / 4) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private lemma tauJointScore_walsh : tauJointScore walshUA walshUB = 18 / 5 := by
  rw [tauJointScore_def, ← Equiv.sum_comp blkEquiv, Fintype.sum_prod_type]
  simp only [jointLeverageScore_walsh, Equiv.symm_apply_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_four, blockWeights,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma alphaRatio_walshUA_walshUB (i : Fin 32) :
    alphaRatio walshUA walshUB i = 2 * blockWeights (blkEquiv.symm i).1 := by
  let b := (blkEquiv.symm i).1
  have hb : 0 < blockWeights b := blockWeights_pos b
  rw [alphaRatio_def, leverageScore_walshUA i, leverageScore_walshUB i]
  change Real.sqrt ((blockWeights b ^ 2 / 2) / (1 / 8)) = 2 * blockWeights b
  rw [show (blockWeights b ^ 2 / 2) / (1 / 8) = (2 * blockWeights b) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- **Block-Walsh counterexample to the unscaled product variance bound**: there exist `32 × 4`
orthonormal-column matrices `(U_A, U_B)` with strictly positive row leverage scores
(`1 / alphaRatio U_A U_B l = alphaRatio U_B U_A l`) satisfying the product bound
`max ((max_l α_l)(max_i ℓ̃_i), (max_l (1/α_l))(max_i ℓ̄_i)) ≤
  muDimBound 4 4 / tauJointScore U_A U_B`
(`4 / 5 ≤ 10 / 9`), while at `β = 1` (`pHat = jointLeveragePMF hτ`) the second-moment norm
satisfies `muDimBound 4 4 / 1 + 1 < ‖∫ i, (X i)ᵀ * (X i) ∂(jointLeveragePMF hτ).toMeasure‖`
(`5 < 144 / 25 ≤ ‖E[Xᵀ * X]‖`). -/
theorem ass_variance_original_counterexample :
    ∃ (U_A U_B : Matrix (Fin 32) (Fin 4) ℝ) (hτ : 0 < tauJointScore U_A U_B),
      U_Aᵀ * U_A = 1 ∧ U_Bᵀ * U_B = 1 ∧
        (∀ i : Fin 32, 0 < leverageScore U_A i ∧ 0 < leverageScore U_B i) ∧
        (∀ l : Fin 32, 1 / alphaRatio U_A U_B l = alphaRatio U_B U_A l) ∧
        max (Finset.univ.sup' Finset.univ_nonempty (alphaRatio U_A U_B) *
              Finset.univ.sup' Finset.univ_nonempty (leverageScore U_B))
            (Finset.univ.sup' Finset.univ_nonempty (fun l ↦ 1 / alphaRatio U_A U_B l) *
              Finset.univ.sup' Finset.univ_nonempty (leverageScore U_A)) ≤
          muDimBound 4 4 / tauJointScore U_A U_B ∧
        muDimBound 4 4 / 1 + 1 <
          ‖∫ i, (jlsRandomVar U_A U_B (fun j ↦ (jointLeveragePMF hτ j).toReal) i)ᵀ *
            jlsRandomVar U_A U_B (fun j ↦ (jointLeveragePMF hτ j).toReal) i
            ∂(jointLeveragePMF hτ).toMeasure‖ := by
  have hτ : 0 < tauJointScore walshUA walshUB := by rw [tauJointScore_walsh]; norm_num
  refine ⟨walshUA, walshUB, hτ, walshUA_orthonormal, walshUB_orthonormal, ?_, ?_, ?_, ?_⟩
  · intro i; rw [leverageScore_walshUA i, leverageScore_walshUB i]
    have hb := blockWeights_pos (blkEquiv.symm i).1; exact ⟨by positivity, by norm_num⟩
  · intro l; let b := (blkEquiv.symm l).1; have hb : 0 < blockWeights b := blockWeights_pos b
    rw [alphaRatio_walshUA_walshUB l, alphaRatio_def, leverageScore_walshUA l,
      leverageScore_walshUB l]
    change 1 / (2 * blockWeights b) = Real.sqrt ((1 / 8) / (blockWeights b ^ 2 / 2))
    rw [show (1 / 8) / (blockWeights b ^ 2 / 2) = (1 / (2 * blockWeights b)) ^ 2 by
      field_simp [hb.ne']; ring, Real.sqrt_sq (by positivity)]
  · have hsup_a : Finset.univ.sup' Finset.univ_nonempty (alphaRatio walshUA walshUB) ≤ 8 / 5 := by
      rw [Finset.sup'_le_iff]; intro l _; rw [alphaRatio_walshUA_walshUB l]
      generalize (blkEquiv.symm l).1 = b; fin_cases b <;> simp [blockWeights] <;> norm_num
    have hsup_lb : Finset.univ.sup' Finset.univ_nonempty (leverageScore walshUB) ≤ 1 / 8 := by
      rw [Finset.sup'_le_iff]; intro i _; rw [leverageScore_walshUB i]
    have hsup_ia :
        Finset.univ.sup' Finset.univ_nonempty (fun l ↦ 1 / alphaRatio walshUA walshUB l) ≤
          5 / 2 := by
      rw [Finset.sup'_le_iff]; intro l _; rw [alphaRatio_walshUA_walshUB l]
      generalize (blkEquiv.symm l).1 = b; fin_cases b <;> simp [blockWeights] <;> norm_num
    have hsup_la : Finset.univ.sup' Finset.univ_nonempty (leverageScore walshUA) ≤ 8 / 25 := by
      rw [Finset.sup'_le_iff]; intro i _; rw [leverageScore_walshUA i]
      generalize (blkEquiv.symm i).1 = b; fin_cases b <;> simp [blockWeights] <;> norm_num
    have hnn_lb : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (leverageScore walshUB) :=
      (leverageScore_nonneg walshUB 0).trans (Finset.le_sup' _ (Finset.mem_univ 0))
    have hnn_la : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (leverageScore walshUA) :=
      (leverageScore_nonneg walshUA 0).trans (Finset.le_sup' _ (Finset.mem_univ 0))
    have hprod1 :=
      (mul_le_mul hsup_a hsup_lb hnn_lb (by norm_num)).trans (by norm_num : _ ≤ (4 / 5 : ℝ))
    have hprod2 :=
      (mul_le_mul hsup_ia hsup_la hnn_la (by norm_num)).trans (by norm_num : _ ≤ (4 / 5 : ℝ))
    rw [muDimBound_self, tauJointScore_walsh]
    exact (max_le hprod1 hprod2).trans (by norm_num)
  · let p : Fin 32 → ℝ := fun j ↦ (jointLeveragePMF hτ j).toReal
    let X : Fin 32 → Matrix (Fin 4) (Fin 4) ℝ := jlsRandomVar walshUA walshUB p
    let _ : CompleteSpace (Matrix (Fin 4) (Fin 4) ℝ) := FiniteDimensional.completeSpace ℝ _
    let E : Matrix (Fin 4) (Fin 4) ℝ := ∫ i, (X i)ᵀ * (X i) ∂(jointLeveragePMF hτ).toMeasure
    have hE_eq : E = ∑ i : Fin 32, p i • ((X i)ᵀ * (X i)) :=
      PMF.integral_eq_sum (jointLeveragePMF hτ) _
    have hp_val (i : Fin 32) : p i = (5 / 72) * blockWeights (blkEquiv.symm i).1 := by
      dsimp only [p]; rw [jointLeveragePMF_toReal, jointLeverageScore_walsh i, tauJointScore_walsh]
      ring
    have hp_pos (i : Fin 32) : 0 < p i := by
      rw [hp_val i]; have hb := blockWeights_pos (blkEquiv.symm i).1; positivity
    have hterm00 (i : Fin 32) :
        (p i • ((X i)ᵀ * (X i))) 0 0 = (p i)⁻¹ * walshUB i 0 ^ 2 * leverageScore walshUA i := by
      have hX (a : Fin 4) : X i a 0 = -(p i)⁻¹ * (walshUA i a * walshUB i 0) := by
        dsimp only [X]
        rw [jlsRandomVar_apply, walshUA_transpose_mul_walshUB, Matrix.zero_apply, zero_sub, neg_mul]
      have hXX : ((X i)ᵀ * (X i)) 0 0 =
          (p i)⁻¹ ^ 2 * walshUB i 0 ^ 2 * leverageScore walshUA i := by
        rw [Matrix.mul_apply, leverageScore_def]
        simp only [Matrix.transpose_apply, hX, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Matrix.smul_apply, smul_eq_mul, hXX]; field_simp [(hp_pos i).ne']
    have hE00 : E 0 0 = 144 / 25 := by
      rw [hE_eq, Matrix.sum_apply]; simp_rw [hterm00]
      rw [← Equiv.sum_comp blkEquiv, Fintype.sum_prod_type, Finset.sum_eq_single 0
        (fun b _ hne ↦ Finset.sum_eq_zero fun k _ ↦ by
          have hub0 : walshUB (blkEquiv (b, k)) 0 = 0 := by simp [walshUB, hne.symm]
          simp [hub0]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hk (k : Fin (2 ^ 3)) :
          (p (blkEquiv (0, k)))⁻¹ * walshUB (blkEquiv (0, k)) 0 ^ 2 *
            leverageScore walshUA (blkEquiv (0, k)) = 18 / 25 := by
        have hp0 : p (blkEquiv (0, k)) = 1 / 18 := by
          rw [hp_val, Equiv.symm_apply_apply]; simp [blockWeights]; norm_num
        have hub : walshUB (blkEquiv (0, k)) 0 ^ 2 = 1 / 8 := by
          simp only [walshUB, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
            inv_sqrt8_walsh_sq]
        have hla : leverageScore walshUA (blkEquiv (0, k)) = 8 / 25 := by
          rw [leverageScore_walshUA, Equiv.symm_apply_apply]; simp [blockWeights]; norm_num
        rw [hp0, hub, hla]; norm_num
      simp_rw [hk]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hle_norm : (144 / 25 : ℝ) ≤ ‖E‖ := by
      have habs := abs_entry_le_l2_opNorm E 0 0
      rw [hE00] at habs; exact (by norm_num : (144 / 25 : ℝ) ≤ |144 / 25|).trans habs
    rw [muDimBound_self]; change ((4 : ℕ) : ℝ) / 1 + 1 < ‖E‖; linarith

end AssVarianceCounterexample

/-! ### Shared Tall Orthonormal-Column Matrix (`2d × d`) -/

private def tallOrthonormal (d : ℕ) : Matrix (Fin (2 * d)) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 % d = j.1 then 1 / Real.sqrt 2 else 0

private lemma tallOrthonormal_orthonormal (d : ℕ) :
    (tallOrthonormal d)ᵀ * tallOrthonormal d = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← (finProdFinEquiv (m := 2) (n := d)).sum_comp, Fintype.sum_prod_type]
  have hmod (b : Fin 2) (k : Fin d) : (finProdFinEquiv (b, k)).1 % d = k.1 := by
    have h := finProdFinEquiv_symm_apply (finProdFinEquiv (b, k))
    rw [Equiv.symm_apply_apply] at h
    exact congrArg (fun p ↦ p.2.1) h.symm
  simp only [tallOrthonormal, Matrix.transpose_apply, Matrix.of_apply, hmod, Fin.ext_iff.symm]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, Fin.sum_univ_two, one_div]
    have hsum : (∑ x : Fin d, (if x = j₁ then (Real.sqrt 2)⁻¹ else 0) *
        if x = j₁ then (Real.sqrt 2)⁻¹ else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single j₁ (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ j₁) h)]
      simp only [↓reduceIte, inv_sqrt_two_mul_self]
    rw [hsum]
    norm_num
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = j₁
    · subst hk; simp [hj]
    · simp [hk]

private lemma leverageScore_tallOrthonormal {d : ℕ} (i : Fin (2 * d)) :
    leverageScore (tallOrthonormal d) i = 1 / 2 := by
  have hiff (j : Fin d) : (i.1 % d = j.1) ↔ j = i.modNat := by
    change i.modNat.1 = j.1 ↔ j = i.modNat
    exact Fin.ext_iff.symm.trans eq_comm
  rw [leverageScore_def, Finset.sum_eq_single i.modNat
    (fun j _ hj ↦ by simp [tallOrthonormal, (hiff j).not.mpr hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [tallOrthonormal, Matrix.of_apply, (hiff i.modNat).mpr rfl, ↓reduceIte,
    Real.norm_eq_abs, sq_abs]
  rw [sq, one_div, inv_sqrt_two_mul_self]

/-! ### 3. Unbounded-Tolerance Counterexample -/

section UnboundedEpsCounterexample

/-- **Unbounded-tolerance counterexample for spectral AMM sampling**: for every universal constant
`C > 0` (at `δ = 1 / 2`, `β = 1`), there exist `d > 0`, `N > d`, `0 < r < N`, a strictly tall
orthonormal-column matrix `U : Matrix (Fin N) (Fin d) ℝ` (`Uᵀ * U = 1`) with strictly positive row
leverage scores (`∀ i, 0 < leverageScore U i`), `0 < tauJointScore U U`, `assVariance U U`, and
`ε > 0` satisfying `C * muDimBound d d * Real.log (2 * muDimBound d d / (1 / 2)) / (1 * ε ^ 2) ≤ r`,
yet `spAmmChar` holds under `jlsProductMeasure hτ r` with probability
`0 < 1 - (1 / 2) * max (√(d / d)) (√(d / d))`. -/
theorem general_thm_unbounded_eps_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (N d r : ℕ) (U : Matrix (Fin N) (Fin d) ℝ) (hτ : 0 < tauJointScore U U) (ε : ℝ),
      0 < d ∧ d < N ∧ 0 < r ∧ r < N ∧ 0 < ε ∧ Uᵀ * U = 1 ∧
        (∀ i : Fin N, 0 < leverageScore U i) ∧ assVariance U U ∧
        C * muDimBound d d * Real.log (2 * muDimBound d d / (1 / 2 : ℝ)) / (1 * ε ^ 2) ≤
          (r : ℝ) ∧
        (jlsProductMeasure hτ r).real
          {ω | spAmmChar U U (jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) ω) ε} = 0 ∧
        (jlsProductMeasure hτ r).real
          {ω | spAmmChar U U (jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) ω) ε} <
          1 - (1 / 2 : ℝ) *
            max (Real.sqrt ((d : ℝ) / (d : ℝ))) (Real.sqrt ((d : ℝ) / (d : ℝ))) := by
  let m : ℕ := Nat.ceil (16 * C) + 2
  let d : ℕ := m ^ 2
  have hm_ge : 2 ≤ m := by omega
  have hd_ge : 4 ≤ d := by dsimp only [d]; nlinarith
  have hd_pos : 0 < d := by omega
  have hd_lt_N : d < 2 * d := by omega
  have hr_lt_N : 1 < 2 * d := by omega
  have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let U : Matrix (Fin (2 * d)) (Fin d) ℝ := tallOrthonormal d
  have hU : Uᵀ * U = 1 := tallOrthonormal_orthonormal d
  have hlvg_pos (i : Fin (2 * d)) : 0 < leverageScore U i := by
    dsimp only [U]; rw [leverageScore_tallOrthonormal i]; norm_num
  have hτ : 0 < tauJointScore U U := by rw [tauJointScore_self hU]; exact hdr_pos
  have hass : assVariance U U := assVariance_self hU hd_pos
  let ε : ℝ := (d : ℝ) / 2
  have hε : 0 < ε := by positivity
  have hr_le : C * muDimBound d d * Real.log (2 * muDimBound d d / (1 / 2 : ℝ)) / (1 * ε ^ 2) ≤
      ((1 : ℕ) : ℝ) := by
    rw [muDimBound_self]
    have h4d : 2 * (d : ℝ) / (1 / 2 : ℝ) = (2 * (m : ℝ)) ^ 2 := by dsimp only [d]; push_cast; ring
    have hlog_le : Real.log (2 * (d : ℝ) / (1 / 2 : ℝ)) ≤ 4 * (m : ℝ) := by
      rw [h4d, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (m : ℝ) by positivity)]
    have h16C : 16 * C ≤ (m : ℝ) := by
      have hm_cast : (m : ℝ) = (Nat.ceil (16 * C) : ℝ) + 2 := by dsimp only [m]; push_cast; ring
      linarith [Nat.le_ceil (16 * C)]
    have hd_eq : (d : ℝ) = (m : ℝ) ^ 2 := by dsimp only [d]; push_cast; rfl
    calc C * (d : ℝ) * Real.log (2 * (d : ℝ) / (1 / 2 : ℝ)) / (1 * ε ^ 2)
        ≤ C * (d : ℝ) * (4 * (m : ℝ)) / (1 * ε ^ 2) := by gcongr
      _ = 16 * C / (m : ℝ) := by dsimp only [ε]; rw [hd_eq]; field_simp [hmr_pos.ne']; ring
      _ ≤ ((1 : ℕ) : ℝ) := by simpa using (div_le_one hmr_pos).mpr h16C
  have hempty : {ω : Fin 1 → Fin (2 * d) |
      spAmmChar U U (jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) ω) ε} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, spAmmChar_iff, not_le]
    let p : Fin (2 * d) → ℝ := fun i ↦ (jointLeveragePMF hτ i).toReal
    let S : Matrix (Fin 1) (Fin (2 * d)) ℝ := jlsSketch p ω
    let i₀ : Fin (2 * d) := ω 0
    let j₀ : Fin d := i₀.modNat
    have hp_i₀ : p i₀ = 1 / (2 * (d : ℝ)) := by
      dsimp only [p, U]
      rw [jointLeveragePMF_toReal, jointLeverageScore_def, leverageScore_tallOrthonormal i₀,
        tauJointScore_self hU, ← sq, Real.sqrt_sq (by norm_num)]
      ring
    have hSU : (S * U) 0 j₀ =
        (1 / Real.sqrt (1 / (2 * (d : ℝ)))) * (1 / Real.sqrt 2) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀
        (fun i _ hi ↦ by simp [S, jlsSketch_apply, i₀, hi])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [S, U, tallOrthonormal, jlsSketch_apply, Matrix.of_apply, i₀, j₀, Fin.modNat,
        ↓reduceIte, Nat.cast_one, one_mul, hp_i₀]
    have hdiag : (Uᵀ * U - (S * U)ᵀ * (S * U)) j₀ j₀ = 1 - (d : ℝ) := by
      rw [hU, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.transpose_apply, hSU]
      have hsq1 : (1 / Real.sqrt (1 / (2 * (d : ℝ)))) *
          (1 / Real.sqrt (1 / (2 * (d : ℝ)))) = 2 * (d : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity), one_div_one_div]
      calc 1 - (1 / Real.sqrt (1 / (2 * (d : ℝ))) * (1 / Real.sqrt 2)) *
              (1 / Real.sqrt (1 / (2 * (d : ℝ))) * (1 / Real.sqrt 2))
          = 1 - ((1 / Real.sqrt (1 / (2 * (d : ℝ)))) *
              (1 / Real.sqrt (1 / (2 * (d : ℝ))))) *
              ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by simp only [one_div]; ring
        _ = 1 - (d : ℝ) := by rw [hsq1, inv_sqrt_two_mul_self]; ring
    have habs := abs_entry_le_l2_opNorm (Uᵀ * U - (S * U)ᵀ * (S * U)) j₀ j₀
    rw [hdiag, abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1)] at habs
    dsimp only [ε]; linarith
  have hprob0 : (jlsProductMeasure hτ 1).real
      {ω | spAmmChar U U (jlsSketch (fun i ↦ (jointLeveragePMF hτ i).toReal) ω) ε} = 0 := by
    rw [hempty, measureReal_empty]
  have hrhs : 1 - (1 / 2 : ℝ) *
      max (Real.sqrt ((d : ℝ) / (d : ℝ))) (Real.sqrt ((d : ℝ) / (d : ℝ))) = 1 / 2 := by
    rw [max_self, div_self hdr_pos.ne', Real.sqrt_one]; norm_num
  exact ⟨2 * d, d, 1, U, hτ, ε, hd_pos, hd_lt_N, zero_lt_one, hr_lt_N, hε, hU, hlvg_pos, hass,
    hr_le, hprob0, by rw [hprob0, hrhs]; norm_num⟩

end UnboundedEpsCounterexample

/-! ### 4. Dimension-Free Sample-Size Counterexample -/

section DimFreeLeverageCounterexample

private lemma one_le_norm_gram_diff_of_lt {N d r : ℕ} {U : Matrix (Fin N) (Fin d) ℝ}
    (hrd : r < d) (S : Matrix (Fin r) (Fin N) ℝ) :
    1 ≤ ‖(1 : Matrix (Fin d) (Fin d) ℝ) - (S * U)ᵀ * (S * U)‖ := by
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (S * U).toEuclideanLin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hle := Submodule.finrank_le (LinearMap.range f)
    rw [finrank_euclideanSpace_fin] at hrn hle; omega
  have hker_ne : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  have ⟨v, hv_mem, hv_ne⟩ : ∃ v ∈ LinearMap.ker f, v ≠ 0 := by
    by_contra! h
    exact hker_ne (le_antisymm (fun x hx ↦ by simp [h x hx]) bot_le)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hu_ker : (S * U).toEuclideanLin u = 0 :=
    LinearMap.mem_ker.mp ((LinearMap.ker f).smul_mem ‖v‖⁻¹ hv_mem)
  let M : Matrix (Fin d) (Fin d) ℝ := 1 - (S * U)ᵀ * (S * U)
  have hMu : M.toEuclideanLin u = u := by
    have hcomp : ((S * U)ᵀ * (S * U)).toEuclideanLin u =
        (S * U)ᵀ.toEuclideanLin ((S * U).toEuclideanLin u) := by
      simp [toEuclideanLin, toLpLin_mul_same]
    have hsub : M.toEuclideanLin u = u - ((S * U)ᵀ * (S * U)).toEuclideanLin u := by
      simp [M, toEuclideanLin, map_sub, toLpLin_one]
    rw [hsub, hcomp, hu_ker, map_zero, sub_zero]
  have hbound := M.l2_opNorm_mulVec u
  change ‖M.toEuclideanLin u‖ ≤ ‖M‖ * ‖u‖ at hbound
  rwa [hMu, hu_norm, mul_one] at hbound

/-- **Dimension-free sample-size counterexample for leverage-score subspace embeddings**: for
every universal constant `C > 0` (at `ε = 1 / 2`, `δ = 1 / 2`, `β = 1`), there exist
`0 < r < d < N` and a strictly tall orthonormal-column matrix `U : Matrix (Fin N) (Fin d) ℝ`
(`Uᵀ * U = 1`) with strictly positive row leverage scores (`∀ i, 0 < leverageScore U i`) such
that `C * Real.log (2 / (1 / 2)) / (1 * (1 / 2) ^ 2) ≤ r`, yet every `r × N` sketch `S` satisfies
`1 ≤ ‖1 - (S * U)ᵀ * (S * U)‖`, so `leverageScoreProductMeasure` achieves
`‖1 - (S * U)ᵀ * (S * U)‖ ≤ 1 / 2` (and `IsSubspaceEmbedding`) with probability `0 < 1 - 1 / 2`. -/
theorem lvg_score_sampling_dim_free_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (N d r : ℕ) (hd : 0 < d) (U : Matrix (Fin N) (Fin d) ℝ) (hU : Uᵀ * U = 1),
      let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      let hU' : Uᴴ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
      0 < r ∧ r < d ∧ d < N ∧ (∀ i : Fin N, 0 < leverageScore U i) ∧
        C * Real.log (2 / (1 / 2 : ℝ)) / (1 * (1 / 2 : ℝ) ^ 2) ≤ (r : ℝ) ∧
        (∀ S : Matrix (Fin r) (Fin N) ℝ,
          1 ≤ ‖(1 : Matrix (Fin d) (Fin d) ℝ) - (S * U)ᵀ * (S * U)‖) ∧
        (leverageScoreProductMeasure hU' r).real
          {ω | ‖(1 : Matrix (Fin d) (Fin d) ℝ) -
            (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω * U)ᵀ *
              (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω * U)‖ ≤
            (1 / 2 : ℝ)} = 0 ∧
        (leverageScoreProductMeasure hU' r).real
          {ω | (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω
            ).IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) (1 / 2 : ℝ)} <
          1 - (1 / 2 : ℝ) := by
  let B : ℝ := C * Real.log (2 / (1 / 2 : ℝ)) / (1 * (1 / 2 : ℝ) ^ 2)
  have hB_pos : 0 < B := by
    dsimp only [B]; have hlog4 : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
    positivity
  let r : ℕ := Nat.ceil B
  let d : ℕ := r + 1
  have hr_pos : 0 < r := Nat.ceil_pos.mpr hB_pos
  have hrd : r < d := by omega
  have hd : 0 < d := by omega
  have hd_lt_N : d < 2 * d := by omega
  let U : Matrix (Fin (2 * d)) (Fin d) ℝ := tallOrthonormal d
  have hU : Uᵀ * U = 1 := tallOrthonormal_orthonormal d
  have hlvg_pos (i : Fin (2 * d)) : 0 < leverageScore U i := by
    dsimp only [U]; rw [leverageScore_tallOrthonormal i]; norm_num
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let hU' : Uᴴ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
  have hr_ge : B ≤ (r : ℝ) := Nat.le_ceil B
  have hS_ge (S : Matrix (Fin r) (Fin (2 * d)) ℝ) :
      1 ≤ ‖(1 : Matrix (Fin d) (Fin d) ℝ) - (S * U)ᵀ * (S * U)‖ :=
    one_le_norm_gram_diff_of_lt hrd S
  have hempty_gram : {ω : Fin r → Fin (2 * d) |
      ‖(1 : Matrix (Fin d) (Fin d) ℝ) -
        (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω * U)ᵀ *
          (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω * U)‖ ≤
        (1 / 2 : ℝ)} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    linarith [hS_ge (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω)]
  have hempty_se : {ω : Fin r → Fin (2 * d) |
      (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω
        ).IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) (1 / 2 : ℝ)} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [isSubspaceEmbedding_range_iff_l2_opNorm_gram hU (by norm_num) (by norm_num), not_le]
    linarith [hS_ge (rowSubsampleSketch (𝕜 := ℝ) (fun i ↦ (leverageScorePMF hU' i).toReal) ω)]
  refine ⟨2 * d, d, r, hd, U, hU, hr_pos, hrd, hd_lt_N, hlvg_pos, hr_ge, hS_ge, ?_, ?_⟩
  · rw [hempty_gram, measureReal_empty]
  · rw [hempty_se, measureReal_empty]; norm_num

end DimFreeLeverageCounterexample

end Papers.arxiv_2610_29466

end
