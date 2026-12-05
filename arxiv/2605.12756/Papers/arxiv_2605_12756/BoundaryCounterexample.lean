module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.SimplexETF
public import Papers.arxiv_2605_12756.TwoTransitiveAlpha

/-!
# Realizability Threshold Analysis and Strictly Positive Non-Realizable Witnesses

Concrete `2 × 2` analysis of the two-transitive layer-peeled optimization problem for
`Equiv.Perm (Fin 2)` acting on `Fin 2` with strictly positive nonuniform base distribution
`y₀ = ![(3 : ℝ) / 4, 1 / 4]`:

1. **Exact realizability threshold (`boundary_threshold_counterexample_fin2`)**: at budget
   `E₀ = Real.log 3 = ‖Z₀‖_*`, all standing hypotheses and `HasActiveConstraints` hold
   simultaneously (for single-block and 1-block orbit matrices), while `¬ IsNonRealizable`
   holds, `y₁` uniquely maximizes `phiMulti` on `simplexProd 1 2` with `gammaMulti = 0`, the
   closed optimality system admits no solution (both `IsAlphaSystemSol` and division-free with
   arbitrary `k : ℝ`), and `C = A - Y = 0` at `α* = y₁` has rank `0 ≠ 2 - 1` so no scalar
   multiple `-k • C` or `c • (Cᵀ * C)` matches `W * H` or `Hᵀ * H`.
2. **Strictly positive interior non-realizable regime
   (`strictly_positive_nonrealizable_witness_fin2`)**: at budget `E₁ = (Real.log 3) / 2`, both
   `IsNonRealizable` and `HasActiveConstraints` hold simultaneously for the same strictly
   positive `y₀`, and `IsAlphaSystemSol` admits a unique interior solution `αStar ≠ y₁`.
3. **Explicit negations of the literal un-repaired universal statements**:
   `not_thm_single_block_perm_literal` (Theorem 2),
   `not_thm_embedding_products_structure_literal` (Theorem 3),
   `not_thm_2_transitive_optimal_embeddings_literal` (Theorem 4), and
   `not_thm_2_transitive_multiblock_literal` (Theorem 6).

## Main declarations

- `permFin2Enum`, `permFin2Enum_def`, `permFin2Enum_apply`.
- `boundary_threshold_counterexample_fin2`, `strictly_positive_nonrealizable_witness_fin2`.
- `not_thm_single_block_perm_literal`, `not_thm_embedding_products_structure_literal`,
  `not_thm_2_transitive_optimal_embeddings_literal`, `not_thm_2_transitive_multiblock_literal`.

## Source correspondence

Boundary-regime analysis for `\label{thm:single_block_perm}`,
`\label{thm:embedding_products_structure}`, `\label{thm:2_transitive_optimal_embeddings}`, and
`\label{thm:2_transitive_multiblock}` of `main.tex`
(`arXiv:2605.12756`).

## Formalization notes

Documents the exact realizability threshold $\sqrt{E_W E_H} = \|Z_0\|_*$ for strictly positive
nonuniform targets (`m = 2, d = 2, y₀ = (3/4, 1/4), E_W = E_H = \log 3`), motivating the
explicit `IsNonRealizable` hypothesis in those four theorems.
See `Papers/arxiv-2605.12756/README.md`.
-/

public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

private lemma card_perm_fin2 : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide

/-- Explicit enumeration of `Equiv.Perm (Fin 2)` sending index `0` to `1` and nonzero indices
(`1`) to `Equiv.swap 0 1`. -/
@[expose] def permFin2Enum : Fin (Fintype.card (Equiv.Perm (Fin 2))) ≃ Equiv.Perm (Fin 2) where
  toFun j := if (j : ℕ) = 0 then 1 else Equiv.swap 0 1
  invFun g := if g 0 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv j := by
    have hj : (j : ℕ) < 2 := j.isLt.trans_eq (by decide)
    by_cases h0 : (j : ℕ) = 0
    · simp only [h0, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; exact Fin.ext h0.symm
    · have h1 : (j : ℕ) = 1 := by omega
      have hswap : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
      simp only [h0, ↓reduceIte, hswap]; exact Fin.ext h1.symm
  right_inv g := by
    have h01 : g 0 = 0 ∨ g 0 = 1 := by generalize g 0 = a; fin_cases a <;> simp
    have h11 : g 1 = 0 ∨ g 1 = 1 := by generalize g 1 = b; fin_cases b <;> simp
    have hne : g 0 ≠ g 1 := fun h ↦ absurd (g.injective h) (by decide)
    ext x; rcases h01 with hg0 | hg0
    · fin_cases x <;> simp [hg0, h11.resolve_left fun h ↦ hne (hg0.trans h.symm)]
    · fin_cases x <;> simp [hg0, h11.resolve_right fun h ↦ hne (hg0.trans h.symm)]

/-- Definitional expansion of `permFin2Enum` as a function on `Fin (Fintype.card _)`. -/
theorem permFin2Enum_def :
    (permFin2Enum : Fin (Fintype.card (Equiv.Perm (Fin 2))) → Equiv.Perm (Fin 2)) =
      fun j : Fin (Fintype.card (Equiv.Perm (Fin 2))) ↦
        if (j : ℕ) = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1 := rfl

/-- Pointwise evaluation of `permFin2Enum`. -/
@[simp, grind =] theorem permFin2Enum_apply (j : Fin (Fintype.card (Equiv.Perm (Fin 2)))) :
    permFin2Enum j = if (j : ℕ) = 0 then 1 else Equiv.swap 0 1 := rfl

private noncomputable def y0Fin2 : Fin 2 → ℝ := ![(3 : ℝ) / 4, 1 / 4]
private noncomputable def y1Fin2 : Fin 1 → Fin 2 → ℝ := fun _ ↦ y0Fin2
private def w1Fin2 : Fin 1 → ℝ := fun _ ↦ (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)
private noncomputable def targetMatFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (3 : ℝ) / 4 else 1 / 4
private noncomputable def logitMatFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) * Real.log 3 else -((1 / 2 : ℝ) * Real.log 3)
private def singleColEquiv : Fin (Fintype.card (Equiv.Perm (Fin 2))) ≃ Fin 2 :=
  finCongr card_perm_fin2

private def multiColEquiv :
    Fin (∑ _ : Fin 1, Fintype.card (Equiv.Perm (Fin 2))) ≃
      Fin (Fintype.card (Equiv.Perm (Fin 2))) where
  toFun k := (finSigmaFinEquiv.symm k).2
  invFun j := finSigmaFinEquiv (⟨0, j⟩ : Σ _ : Fin 1, Fin (Fintype.card (Equiv.Perm (Fin 2))))
  left_inv k := by
    obtain ⟨⟨b, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    dsimp only; rw [Fin.eq_zero b, finSigmaFinEquiv.symm_apply_apply]
  right_inv j := by simp

private lemma singleOrbit_eq_submatrix :
    (orbitMatrix (G := Equiv.Perm (Fin 2)) y0Fin2).submatrix id permFin2Enum =
      targetMatFin2.submatrix id singleColEquiv := by
  ext i j; obtain ⟨j', rfl⟩ := singleColEquiv.symm.surjective j
  have hj' : (singleColEquiv.symm j' : ℕ) = (j' : ℕ) := rfl
  simp only [Matrix.submatrix_apply, id_eq, orbitMatrix_apply, permActionVec_apply,
    permFin2Enum_apply, hj', Equiv.apply_symm_apply, targetMatFin2, Matrix.of_apply]
  fin_cases i <;> fin_cases j' <;> simp [y0Fin2]

private lemma multiOrbit_eq_submatrix :
    multiBlockOrbitMatrixFin (fun _ : Fin 1 ↦ Equiv.Perm (Fin 2))
        (fun _ ↦ permFin2Enum) y1Fin2 =
      targetMatFin2.submatrix id (multiColEquiv.trans singleColEquiv) := by
  have h1 : multiBlockOrbitMatrixFin (fun _ : Fin 1 ↦ Equiv.Perm (Fin 2))
      (fun _ ↦ permFin2Enum) y1Fin2 =
      ((orbitMatrix (G := Equiv.Perm (Fin 2)) y0Fin2).submatrix id permFin2Enum).submatrix id
        multiColEquiv := by
    ext i k; obtain ⟨⟨b, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    rw [Fin.eq_zero b]; simp [multiColEquiv, y1Fin2]
  rw [h1, singleOrbit_eq_submatrix]; ext i k; simp

private lemma isNonuniformDist_y0Fin2 : IsNonuniformDist y0Fin2 := isNonuniformDist_fin2_witnesses.1
private lemma y0Fin2_pos (i : Fin 2) : 0 < y0Fin2 i := by fin_cases i <;> norm_num [y0Fin2]
private lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)

private lemma targetMatFin2_col_simplex (j : Fin 2) :
    Finset.univ.IsSimplexWeightOn (fun i : Fin 2 ↦ targetMatFin2 i j) := by
  refine ⟨fun i _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [targetMatFin2], ?_⟩
  fin_cases j <;> simp [targetMatFin2, Fin.sum_univ_two] <;> norm_num

private lemma softmaxCols_logitMatFin2 : softmaxCols logitMatFin2 = targetMatFin2 := by
  let a : ℝ := (1 / 2 : ℝ) * Real.log 3; let r : ℝ := Real.exp a
  have hr_pos : 0 < r := Real.exp_pos a
  have hr_sq : r * r = 3 := by
    rw [← Real.exp_add, show a + a = Real.log 3 by dsimp [a]; ring,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hexp_neg : Real.exp (-a) = r⁻¹ := Real.exp_neg a
  have hsum_pos : 0 < r + r⁻¹ := add_pos hr_pos (inv_pos.mpr hr_pos)
  have hrr : 3 * r⁻¹ = r := by rw [← hr_sq, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
  have h34 : r / (r + r⁻¹) = 3 / 4 := by
    rw [div_eq_div_iff hsum_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]; linarith
  have h14 : r⁻¹ / (r + r⁻¹) = 1 / 4 := by
    rw [div_eq_div_iff hsum_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]; linarith
  ext i j; simp only [softmaxCols_apply, Finset.softmax_apply, Fin.sum_univ_two, logitMatFin2,
    Matrix.of_apply, targetMatFin2]
  fin_cases i <;> fin_cases j <;>
    simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one]
  · simpa only [r, a, hexp_neg] using h34
  · simpa only [r, a, hexp_neg, add_comm r⁻¹ r] using h14
  · simpa only [r, a, hexp_neg] using h14
  · simpa only [r, a, hexp_neg, add_comm r⁻¹ r] using h34

private lemma logitMatFin2_col_sum (j : Fin 2) : ∑ i : Fin 2, logitMatFin2 i j = 0 := by
  fin_cases j <;> simp [logitMatFin2, Fin.sum_univ_two]

private lemma nuclearNorm_logitMatFin2_submatrix {n : ℕ} (e : Fin n ≃ Fin 2) :
    nuclearNorm (logitMatFin2.submatrix id e) = Real.log 3 := by
  let U₀ : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
  let V₀ : Matrix (Fin n) (Fin 1) ℝ := U₀.submatrix e id
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    ext p q; rw [Fin.eq_zero p, Fin.eq_zero q]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, U₀, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq, neg_mul_neg, hsq2]; norm_num
  have hV₀ : V₀ᵀ * V₀ = 1 := by
    ext p q; rw [Fin.eq_zero p, Fin.eq_zero q, Matrix.mul_apply]
    simp only [V₀, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv e _ (fun j ↦ U₀ j 0 * U₀ j 0) (fun _ ↦ rfl)]
    exact congrFun (congrFun hU₀ 0) 0
  have hsvd : logitMatFin2.submatrix id e =
      U₀ * Matrix.diagonal (fun _ : Fin 1 ↦ Real.log 3) * V₀ᵀ := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.diagonal_apply_eq, V₀, U₀, Matrix.of_apply, logitMatFin2,
      Fin.isValue]
    generalize e j = j'; fin_cases i <;> fin_cases j' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
        mul_neg, neg_mul, neg_neg] <;> rw [mul_right_comm, hsq2]
  rw [hsvd, nuclearNorm_of_svd hU₀ hV₀ (fun _ ↦ log_three_pos.le), Fin.sum_univ_one]

private lemma norm_mul_le_of_isFeasiblePair {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    {W : Matrix (Fin 2) (Fin 2) ℝ} {H : Matrix (Fin 2) (Fin n) ℝ}
    (hfeas : IsFeasiblePair E E W H) : ‖W‖ * ‖H‖ ≤ E :=
  (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hE).mp (by
    rw [mul_pow, sq E]; exact mul_le_mul hfeas.1 hfeas.2 (sq_nonneg _) hE)

private lemma threshold_and_half_of_colEquiv {n : ℕ} (e : Fin n ≃ Fin 2)
    {Y : Matrix (Fin 2) (Fin n) ℝ} (hY : Y = targetMatFin2.submatrix id e) :
    (HasActiveConstraints Y (Real.log 3) (Real.log 3) 2 ∧
      ¬ IsNonRealizable Y (Real.log 3) (Real.log 3) 2 ∧
      ∀ (W : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin n) ℝ),
        IsGlobalMinimizer Y (Real.log 3) (Real.log 3) W H → W * H ≠ 0 ∧ Hᵀ * H ≠ 0) ∧
    IsNonRealizable Y (Real.log 3 / 2) (Real.log 3 / 2) 2 ∧
      HasActiveConstraints Y (Real.log 3 / 2) (Real.log 3 / 2) 2 := by
  subst hY
  let Z : Matrix (Fin 2) (Fin n) ℝ := logitMatFin2.submatrix id e
  have hY_simp (j : Fin n) :
      Finset.univ.IsSimplexWeightOn (fun i ↦ (targetMatFin2.submatrix id e) i j) :=
    targetMatFin2_col_simplex (e j)
  have hsmZ : softmaxCols Z = targetMatFin2.submatrix id e := by
    ext i j; simp [Z, ← softmaxCols_logitMatFin2]
  have hZ_sum (j : Fin n) : ∑ i : Fin 2, Z i j = 0 := logitMatFin2_col_sum (e j)
  have hnnZ : nuclearNorm Z = Real.log 3 := nuclearNorm_logitMatFin2_submatrix e
  have hsm_cases {W : Matrix (Fin 2) (Fin 2) ℝ} {H : Matrix (Fin 2) (Fin n) ℝ}
      (hsm : softmaxCols (W * H) = targetMatFin2.submatrix id e) :
      W * H = Z ∨ Real.log 3 < nuclearNorm (W * H) := by
    rw [← hsmZ] at hsm; choose β hβ using softmaxCols_eq_iff.mp hsm
    have hWH : W * H = Z + Matrix.vecMulVec (fun _ : Fin 2 ↦ 1) β := by
      ext i j; simp [Matrix.vecMulVec_apply, hβ j i]
    by_cases hβ0 : β = 0
    · left; ext i j; simp [hWH, hβ0]
    · right; rw [hWH, ← hnnZ]
      exact nuclearNorm_lt_nuclearNorm_add_const_vecMulVec (by decide : 0 < 2) hZ_sum hβ0
  obtain ⟨W₀, H₀, hfeas₀, hWH₀⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows Z le_rfl log_three_pos log_three_pos
      (by rw [hnnZ, ← sq, Real.sqrt_sq log_three_pos.le])
  have hreal : ¬ IsNonRealizable (targetMatFin2.submatrix id e) (Real.log 3) (Real.log 3) 2 := by
    rw [isNonRealizable_iff, not_not]; exact ⟨W₀, H₀, hfeas₀, by rw [hWH₀, hsmZ]⟩
  have hmin_prop (W : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin n) ℝ)
      (hmin : IsGlobalMinimizer (targetMatFin2.submatrix id e) (Real.log 3) (Real.log 3) W H) :
      (‖W‖ ^ 2 = Real.log 3 ∧ ‖H‖ ^ 2 = Real.log 3) ∧ W * H ≠ 0 ∧ Hᵀ * H ≠ 0 := by
    have hobj_le := hmin.2 W₀ H₀ hfeas₀
    have hZ_ent (j : Fin n) :
        crossEntropyLoss (fun i ↦ softmaxCols Z i j) (fun i ↦ targetMatFin2 i (e j)) =
          -∑ i : Fin 2, targetMatFin2 i (e j) * Real.log (targetMatFin2 i (e j)) :=
      (crossEntropyLoss_softmax_eq_entropy_iff (hY_simp j) (fun i ↦ Z i j)).mpr
        (by ext i; exact (congrFun (congrFun hsmZ i) j).symm)
    have hcol_le (j : Fin n) :
        crossEntropyLoss (fun i ↦ softmaxCols Z i j) (fun i ↦ targetMatFin2 i (e j)) ≤
          crossEntropyLoss (fun i ↦ softmaxCols (W * H) i j) (fun i ↦ targetMatFin2 i (e j)) := by
      rw [hZ_ent j]; exact entropy_le_crossEntropyLoss_softmax (hY_simp j) (fun i ↦ (W * H) i j)
    rw [layerPeeledObj_def, layerPeeledObj_def, hWH₀] at hobj_le
    have hsum_eq := le_antisymm (Finset.sum_le_sum fun j _ ↦ hcol_le j) hobj_le
    have hsm : softmaxCols (W * H) = targetMatFin2.submatrix id e := by
      ext i j
      have hj := ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hcol_le k).mp hsum_eq j
        (Finset.mem_univ j)).symm.trans (hZ_ent j)
      exact congrFun (((crossEntropyLoss_softmax_eq_entropy_iff (hY_simp j)
        (fun r ↦ (W * H) r j)).mp hj).symm) i
    have hprod_le := norm_mul_le_of_isFeasiblePair log_three_pos.le hmin.1
    have hWH : W * H = Z := (hsm_cases hsm).resolve_right
      (by linarith [nuclearNorm_mul_le_frobenius W H])
    have hge_sq : Real.log 3 ^ 2 ≤ ‖W‖ ^ 2 * ‖H‖ ^ 2 := by
      have hge : Real.log 3 ≤ ‖W‖ * ‖H‖ := by
        rw [← hnnZ, ← hWH]; exact nuclearNorm_mul_le_frobenius W H
      simpa only [mul_pow] using pow_le_pow_left₀ log_three_pos.le hge 2
    have hWsq : ‖W‖ ^ 2 = Real.log 3 := by
      nlinarith [hmin.1.1, hmin.1.2, sq_nonneg ‖W‖, sq_nonneg ‖H‖, log_three_pos]
    have hHsq : ‖H‖ ^ 2 = Real.log 3 := by
      nlinarith [hmin.1.1, hmin.1.2, sq_nonneg ‖W‖, sq_nonneg ‖H‖, log_three_pos]
    refine ⟨⟨hWsq, hHsq⟩, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h00 : Z 0 (e.symm 0) = 0 := by rw [← hWH, h0]; rfl
      simp only [Z, Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply, logitMatFin2,
        Matrix.of_apply, ↓reduceIte] at h00; linarith [log_three_pos]
    · rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_eq_trace_transpose_mul, h0,
        Matrix.trace_zero] at hHsq; exact log_three_pos.ne' hHsq.symm
  have hE₁ : 0 < Real.log 3 / 2 := div_pos log_three_pos two_pos
  have hnr_half : IsNonRealizable (targetMatFin2.submatrix id e)
      (Real.log 3 / 2) (Real.log 3 / 2) 2 := by
    rintro ⟨W, H, hfeas, hsm⟩
    have hnn_ge : Real.log 3 ≤ nuclearNorm (W * H) :=
      (hsm_cases hsm).elim (fun h ↦ by rw [h, hnnZ]) le_of_lt
    linarith [nuclearNorm_mul_le_frobenius W H, norm_mul_le_of_isFeasiblePair hE₁.le hfeas,
      log_three_pos]
  exact ⟨⟨⟨log_three_pos, log_three_pos, fun W H hm ↦ (hmin_prop W H hm).1⟩, hreal,
    fun W H hm ↦ (hmin_prop W H hm).2⟩, hnr_half,
    hasActiveConstraints_of_isNonRealizable le_rfl hY_simp hE₁ hE₁ hnr_half⟩

private lemma sub_le_mul_log_sub_mul_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have h := mul_le_mul_of_nonneg_left
      (Real.self_sub_one_le_mul_log (div_nonneg hp_pos.le hq.le)) hq.le
    have h1 : q * (p / q - 1) = p - q := by field_simp [hq.ne']
    have h2 : q * (p / q * Real.log (p / q)) = p * Real.log p - p * Real.log q := by
      rw [Real.log_div hp_pos.ne' hq.ne']; field_simp [hq.ne']
    linarith

private lemma isMaxOn_phiMulti_threshold :
    y1Fin2 ∈ simplexProd 1 2 ∧
      IsMaxOn (phiMulti (Real.log 3) (Real.log 3) w1Fin2 y1Fin2) (simplexProd 1 2) y1Fin2 ∧
      (∀ α ∈ simplexProd 1 2,
        IsMaxOn (phiMulti (Real.log 3) (Real.log 3) w1Fin2 y1Fin2) (simplexProd 1 2) α →
          α = y1Fin2) ∧
      gammaMulti w1Fin2 y1Fin2 y1Fin2 = 0 := by
  have hw₁_eq (b : Fin 1) : w1Fin2 b = 2 := by simp [w1Fin2, card_perm_fin2]
  have hw₁_pos : ∀ b : Fin 1, 0 < w1Fin2 b := fun b ↦ by rw [hw₁_eq b]; norm_num
  have hy₁_mem : y1Fin2 ∈ simplexProd 1 2 :=
    mem_simplexProd_of_isSimplexWeightOn fun _ ↦ isNonuniformDist_y0Fin2.1
  have hmax : IsMaxOn (phiMulti (Real.log 3) (Real.log 3) w1Fin2 y1Fin2)
      (simplexProd 1 2) y1Fin2 := by
    intro α hα
    have hα_sum : α 0 0 + α 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hα 0).2
    let δ : ℝ := α 0 0 - 3 / 4
    have hδ1 : α 0 1 - 1 / 4 = -δ := by dsimp [δ]; linarith
    have hy00 : y1Fin2 0 0 = 3 / 4 := rfl
    have hy01 : y1Fin2 0 1 = 1 / 4 := rfl
    have hgam_α : gammaMulti w1Fin2 y1Fin2 α = 2 * |δ| := by
      rw [gammaMulti_def, Fin.sum_univ_one, hw₁_eq 0, Fin.sum_univ_two]
      have hsq : (2 * ((α 0 0 - y1Fin2 0 0) ^ 2 + (α 0 1 - y1Fin2 0 1) ^ 2)) /
          (((2 : ℕ) : ℝ) - 1) = (2 * |δ|) ^ 2 := by
        rw [hy00, hy01, show α 0 0 - 3 / 4 = δ from rfl, hδ1, mul_pow, sq_abs]; norm_num; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hgam_y : gammaMulti w1Fin2 y1Fin2 y1Fin2 = 0 := by simp [gammaMulti_def]
    have hsqrtE : Real.sqrt (Real.log 3 * Real.log 3) = Real.log 3 := by
      rw [← sq, Real.sqrt_sq log_three_pos.le]
    have hkl0 := sub_le_mul_log_sub_mul_log ((hα 0).1 0) (by norm_num : (0 : ℝ) < 3 / 4)
    have hkl1 := sub_le_mul_log_sub_mul_log ((hα 0).1 1) (by norm_num : (0 : ℝ) < 1 / 4)
    have hlog_diff : Real.log (3 / 4) - Real.log (1 / 4) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hlin : α 0 0 * Real.log (3 / 4) + α 0 1 * Real.log (1 / 4) =
        (3 / 4) * Real.log (3 / 4) + (1 / 4) * Real.log (1 / 4) + δ * Real.log 3 := by
      rw [← hlog_diff, show α 0 0 = 3 / 4 + δ by dsimp [δ]; ring,
        show α 0 1 = 1 / 4 - δ by linarith]; ring
    have habs : -Real.log 3 * δ ≤ Real.log 3 * |δ| := by
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs δ) log_three_pos.le]
    simp only [Set.mem_ofPred_eq, phiMulti_def, hsqrtE, hgam_α, hgam_y, Fin.sum_univ_one,
      hw₁_eq 0, Fin.sum_univ_two, mul_zero, hy00, hy01]; linarith
  obtain ⟨_, _, huniq⟩ :=
    exists_unique_isMaxOn_phiMulti (by decide : 0 < 2) (Real.log 3) (Real.log 3) hw₁_pos y1Fin2
  exact ⟨hy₁_mem, hmax,
    fun α hα hmaxα ↦ (huniq α ⟨hα, hmaxα⟩).trans (huniq y1Fin2 ⟨hy₁_mem, hmax⟩).symm,
    by simp [gammaMulti_def]⟩

private lemma not_exists_divfree_alpha_threshold :
    ¬ ∃ (α : Fin 1 → Fin 2 → ℝ) (k : ℝ),
      (∀ b i, 0 < α b i) ∧ (∀ b, ∑ i : Fin 2, α b i = 1) ∧
      (α ≠ y1Fin2 → k = Real.sqrt (Real.log 3 * Real.log 3) /
        (((2 : ℝ) - 1) * gammaMulti w1Fin2 y1Fin2 α)) ∧
      ∀ b i, k * (α b i - y1Fin2 b i) + Real.log (α b i) =
        (2 : ℝ)⁻¹ * ∑ r : Fin 2, Real.log (α b r) := by
  rintro ⟨α, k, hpos, hsum, hk, heq⟩
  by_cases hαy : α = y1Fin2
  · subst hαy
    have h0 := heq 0 0; have h1 := heq 0 1
    have hy00 : y1Fin2 0 0 = 3 / 4 := rfl; have hy01 : y1Fin2 0 1 = 1 / 4 := rfl
    simp only [sub_self, mul_zero, zero_add, hy00, hy01] at h0 h1
    have hexp := congrArg Real.exp (h0.trans h1.symm)
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp; norm_num at hexp
  · have hw₁ : ∀ b : Fin 1, 0 < w1Fin2 b := fun b ↦ by simp [w1Fin2, card_perm_fin2]
    have hsol : IsAlphaSystemSol (Real.log 3) (Real.log 3) w1Fin2 y1Fin2 α :=
      ⟨fun b ↦ ⟨hpos b, hsum b⟩, fun b i ↦ by
        simp only [Nat.cast_ofNat]; rw [← hk hαy]; exact heq b i⟩
    have hmax :=
      isMaxOn_of_isAlphaSystemSol (by decide : 2 ≤ 2) (Real.log 3) (Real.log 3) hw₁ hsol
    exact hαy (isMaxOn_phiMulti_threshold.2.2.1 α (fun b ↦ ⟨fun i ↦ (hpos b i).le, hsum b⟩) hmax)

/-! ### Main Threshold Counterexample and Strictly Positive Non-Realizable Witness -/

/-- **Realizability-threshold counterexample on `Fin 2` (`m = 2, d = 2, G = Equiv.Perm (Fin 2)`)**:
for `y₀ = ![(3 : ℝ) / 4, 1 / 4]` and `E₀ = Real.log 3`, all standing assumptions together with
`HasActiveConstraints` hold simultaneously on both the single-block and 1-block orbit matrices,
yet `y₁` uniquely maximizes `phiMulti E₀ E₀ w₁ y₁` on `simplexProd 1 2` with
`gammaMulti w₁ y₁ y₁ = 0`, `IsAlphaSystemSol` (and its division-free arbitrary-`k` counterpart)
has no solution, and at `α* = y₁` both `C₂ = 0` and `C₁ = 0` have rank `0 ≠ 2 - 1`, with
`W * H ≠ -k • C` and `Hᵀ * H ≠ c • (Cᵀ * C)` for all `k, c : ℝ` on every global minimizer. -/
theorem boundary_threshold_counterexample_fin2 :
    let y₀ : Fin 2 → ℝ := ![(3 : ℝ) / 4, 1 / 4]
    let Y₂ : Matrix (Fin 2) (Fin (Fintype.card (Equiv.Perm (Fin 2)))) ℝ :=
      (orbitMatrix (G := Equiv.Perm (Fin 2)) y₀).submatrix id permFin2Enum
    let G₁ : Fin 1 → Type := fun _ ↦ Equiv.Perm (Fin 2)
    let enum₁ : ∀ b : Fin 1, Fin (Fintype.card (G₁ b)) ≃ G₁ b := fun _ ↦ permFin2Enum
    let y₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ y₀
    let w₁ : Fin 1 → ℝ := fun b ↦ (Fintype.card (G₁ b) : ℝ)
    let Y₁ : Matrix (Fin 2) (Fin (∑ b : Fin 1, Fintype.card (G₁ b))) ℝ :=
      multiBlockOrbitMatrixFin G₁ enum₁ y₁
    let E₀ : ℝ := Real.log 3
    let C₂ := (orbitMatrix (G := Equiv.Perm (Fin 2)) (y₁ 0)).submatrix id permFin2Enum - Y₂
    let C₁ := multiBlockOrbitMatrixFin G₁ enum₁ y₁ - Y₁
    IsNonuniformDist y₀ ∧ (∀ i : Fin 2, 0 < y₀ i) ∧
      MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 2)) (Fin 2) 2 ∧
      IsGroupOrbitBlock (Equiv.Perm (Fin 2)) y₀ Y₂ ∧
      IsMultiBlockGroupOrbit G₁ (fun b ↦ Fintype.card (G₁ b)) y₁ Y₁ ∧
      (2 : ℕ) ≤ 2 ∧ 0 < E₀ ∧
      HasActiveConstraints Y₂ E₀ E₀ 2 ∧ HasActiveConstraints Y₁ E₀ E₀ 2 ∧
      ¬ IsNonRealizable Y₂ E₀ E₀ 2 ∧ ¬ IsNonRealizable Y₁ E₀ E₀ 2 ∧
      y₁ ∈ simplexProd 1 2 ∧
      IsMaxOn (phiMulti E₀ E₀ w₁ y₁) (simplexProd 1 2) y₁ ∧
      (∀ α ∈ simplexProd 1 2, IsMaxOn (phiMulti E₀ E₀ w₁ y₁) (simplexProd 1 2) α → α = y₁) ∧
      gammaMulti w₁ y₁ y₁ = 0 ∧
      (¬ ∃ α : Fin 1 → Fin 2 → ℝ, IsAlphaSystemSol E₀ E₀ w₁ y₁ α) ∧
      (¬ ∃ (α : Fin 1 → Fin 2 → ℝ) (k : ℝ),
        (∀ b i, 0 < α b i) ∧ (∀ b, ∑ i : Fin 2, α b i = 1) ∧
        (α ≠ y₁ → k = Real.sqrt (E₀ * E₀) / (((2 : ℝ) - 1) * gammaMulti w₁ y₁ α)) ∧
        ∀ b i, k * (α b i - y₁ b i) + Real.log (α b i) =
          (2 : ℝ)⁻¹ * ∑ r : Fin 2, Real.log (α b r)) ∧
      C₂ = 0 ∧ C₂.rank ≠ 2 - 1 ∧ C₁ = 0 ∧ C₁.rank ≠ 2 - 1 ∧
      (∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (H : _), IsGlobalMinimizer Y₂ E₀ E₀ W H) ∧
      (∀ (W : Matrix (Fin 2) (Fin 2) ℝ)
          (H : Matrix (Fin 2) (Fin (Fintype.card (Equiv.Perm (Fin 2)))) ℝ),
        IsGlobalMinimizer Y₂ E₀ E₀ W H →
          (∀ k : ℝ, W * H ≠ -k • C₂) ∧ ∀ c : ℝ, Hᵀ * H ≠ c • (C₂ᵀ * C₂)) ∧
      (∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (H : _), IsGlobalMinimizer Y₁ E₀ E₀ W H) ∧
      (∀ (W : Matrix (Fin 2) (Fin 2) ℝ)
          (H : Matrix (Fin 2) (Fin (∑ b : Fin 1, Fintype.card (G₁ b))) ℝ),
        IsGlobalMinimizer Y₁ E₀ E₀ W H →
          (∀ k : ℝ, W * H ≠ -k • C₁) ∧ ∀ c : ℝ, Hᵀ * H ≠ c • (C₁ᵀ * C₁)) := by
  intro y₀ Y₂ G₁ enum₁ y₁ w₁ Y₁ E₀ C₂ C₁
  obtain ⟨⟨hact₂, hreal₂, hne₂⟩, _⟩ :=
    threshold_and_half_of_colEquiv singleColEquiv singleOrbit_eq_submatrix
  obtain ⟨⟨hact₁, hreal₁, hne₁⟩, _⟩ :=
    threshold_and_half_of_colEquiv (multiColEquiv.trans singleColEquiv) multiOrbit_eq_submatrix
  have hphi := isMaxOn_phiMulti_threshold
  have hC₂ : C₂ = 0 := sub_self Y₂; have hC₁ : C₁ = 0 := sub_self Y₁
  have hy1_eq : y₁ = y1Fin2 := rfl; have hw1_eq : w₁ = w1Fin2 := rfl
  refine ⟨isNonuniformDist_y0Fin2, y0Fin2_pos, Equiv.Perm.isMultiplyPretransitive (Fin 2) 2,
    (isGroupOrbitBlock_submatrix_equiv permFin2Enum).mpr
      (isGroupOrbitBlock_orbitMatrix (Equiv.Perm (Fin 2)) isNonuniformDist_y0Fin2.1),
    isMultiBlockGroupOrbit_multiBlockOrbitMatrixFin G₁ enum₁ (fun _ ↦ isNonuniformDist_y0Fin2.1),
    le_rfl, log_three_pos, hact₂, hact₁, hreal₂, hreal₁, hphi.1, hphi.2.1, hphi.2.2.1, hphi.2.2.2,
    fun ⟨α, hsol⟩ ↦ not_exists_divfree_alpha_threshold ⟨α,
      Real.sqrt (E₀ * E₀) / (((2 : ℝ) - 1) * gammaMulti w1Fin2 y1Fin2 α), fun b i ↦ (hsol.1 b).1 i,
      fun b ↦ (hsol.1 b).2, fun _ ↦ rfl,
      fun b i ↦ by simpa only [Nat.cast_ofNat, ← hy1_eq, ← hw1_eq] using hsol.2 b i⟩,
    not_exists_divfree_alpha_threshold, hC₂, by rw [hC₂, Matrix.rank_zero]; decide,
    hC₁, by rw [hC₁, Matrix.rank_zero]; decide,
    exists_isGlobalMinimizer 2 Y₂ log_three_pos.le log_three_pos.le, fun W H hmin ↦ ?_,
    exists_isGlobalMinimizer 2 Y₁ log_three_pos.le log_three_pos.le, fun W H hmin ↦ ?_⟩
  · obtain ⟨hWH, hHH⟩ := hne₂ W H hmin
    exact ⟨fun k ↦ by simpa [hC₂] using hWH, fun c ↦ by simpa [hC₂] using hHH⟩
  · obtain ⟨hWH, hHH⟩ := hne₁ W H hmin
    exact ⟨fun k ↦ by simpa [hC₁] using hWH, fun c ↦ by simpa [hC₁] using hHH⟩

/-- **Strictly positive interior non-realizable witness on `Fin 2`**: for the same strictly
positive nonuniform distribution `y₀ = ![(3 : ℝ) / 4, 1 / 4]` at budget
`E₁ = (Real.log 3) / 2 > 0` (`√(E₁ * E₁) = (log 3) / 2 < log 3 = ‖Z₀‖_*`), both
`IsNonRealizable` and `HasActiveConstraints` hold simultaneously for the single-block and
1-block orbit matrices, and `IsAlphaSystemSol` admits a unique solution `αStar ≠ y₁` maximizing
`phiMulti E₁ E₁ w₁ y₁` on `simplexProd 1 2`. -/
theorem strictly_positive_nonrealizable_witness_fin2 :
    let y₀ : Fin 2 → ℝ := ![(3 : ℝ) / 4, 1 / 4]
    let Y₂ : Matrix (Fin 2) (Fin (Fintype.card (Equiv.Perm (Fin 2)))) ℝ :=
      (orbitMatrix (G := Equiv.Perm (Fin 2)) y₀).submatrix id permFin2Enum
    let G₁ : Fin 1 → Type := fun _ ↦ Equiv.Perm (Fin 2)
    let enum₁ : ∀ b : Fin 1, Fin (Fintype.card (G₁ b)) ≃ G₁ b := fun _ ↦ permFin2Enum
    let y₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ y₀
    let w₁ : Fin 1 → ℝ := fun b ↦ (Fintype.card (G₁ b) : ℝ)
    let Y₁ : Matrix (Fin 2) (Fin (∑ b : Fin 1, Fintype.card (G₁ b))) ℝ :=
      multiBlockOrbitMatrixFin G₁ enum₁ y₁
    let E₁ : ℝ := Real.log 3 / 2
    IsNonuniformDist y₀ ∧ (∀ i : Fin 2, 0 < y₀ i) ∧ 0 < E₁ ∧
      IsNonRealizable Y₂ E₁ E₁ 2 ∧ IsNonRealizable Y₁ E₁ E₁ 2 ∧
      HasActiveConstraints Y₂ E₁ E₁ 2 ∧ HasActiveConstraints Y₁ E₁ E₁ 2 ∧
      ∃! αStar : Fin 1 → Fin 2 → ℝ,
        IsAlphaSystemSol E₁ E₁ w₁ y₁ αStar ∧
          IsMaxOn (phiMulti E₁ E₁ w₁ y₁) (simplexProd 1 2) αStar ∧
          αStar ≠ y₁ := by
  intro y₀ Y₂ G₁ enum₁ y₁ w₁ Y₁ E₁
  have hy₀ : IsNonuniformDist y₀ := isNonuniformDist_y0Fin2
  have hE₁_pos : 0 < E₁ := div_pos log_three_pos two_pos
  obtain ⟨_, hnr₂, hact₂⟩ :=
    threshold_and_half_of_colEquiv singleColEquiv singleOrbit_eq_submatrix
  obtain ⟨_, hnr₁, hact₁⟩ :=
    threshold_and_half_of_colEquiv (multiColEquiv.trans singleColEquiv) multiOrbit_eq_submatrix
  obtain ⟨αStar, ⟨hsol, hmax⟩, huniq⟩ :=
    @exists_unique_isAlphaSystemSol_of_isNonRealizable 1 2 2 G₁ _ _ _
      (fun _ ↦ Equiv.Perm.isMultiplyPretransitive (Fin 2) 2) enum₁
      (by decide) (by decide) le_rfl E₁ E₁ hE₁_pos hE₁_pos y₁ (fun _ ↦ hy₀.1) hnr₁
  have hne : αStar ≠ y₁ :=
    (ne_of_isNonuniformDist_of_isAlphaSystemSol hsol (b := 0) hy₀).2
  exact ⟨hy₀, y0Fin2_pos, hE₁_pos, hnr₂, hnr₁, hact₂, hact₁,
    ⟨αStar, ⟨hsol, hmax, hne⟩, fun α ⟨hsol', hmax', _⟩ ↦ huniq α ⟨hsol', hmax'⟩⟩⟩

/-! ### Explicit Negations of the Literal Un-Repaired Universal Statements -/

private lemma not_exists_single_alpha_fin2 {n : ℝ} (hn : n = 2) :
    ¬ ∃ α : Fin 2 → ℝ,
      ((∀ i : Fin 2, 0 < α i) ∧ ∑ i : Fin 2, α i = 1) ∧
        let k := Real.sqrt (Real.log 3 * Real.log 3 /
          (n * ((2 : ℝ) - 1) * ∑ i : Fin 2, (α i - y0Fin2 i) ^ 2))
        ∀ i : Fin 2, k * (α i - y0Fin2 i) + Real.log (α i) =
          (2 : ℝ)⁻¹ * ∑ r : Fin 2, Real.log (α r) := by
  subst hn
  rintro ⟨α, hsol⟩
  have hsol1 : IsAlphaSystemSol (Real.log 3) (Real.log 3) w1Fin2 y1Fin2 (fun _ ↦ α) := by
    refine ⟨fun _ ↦ hsol.1, fun b i ↦ ?_⟩
    rw [Fin.eq_zero b]
    simp only [Nat.cast_ofNat]
    set S : ℝ := ∑ r : Fin 2, (α r - y0Fin2 r) ^ 2
    have hw₀ : w1Fin2 0 = 2 := by simp [w1Fin2, card_perm_fin2]
    have hgam : gammaMulti w1Fin2 y1Fin2 (fun _ ↦ α) = Real.sqrt (2 * S) := by
      rw [gammaMulti_def, Fin.sum_univ_one, hw₀]; dsimp only [y1Fin2, S]; norm_num
    have hk : Real.sqrt (Real.log 3 * Real.log 3) /
        (((2 : ℝ) - 1) * gammaMulti w1Fin2 y1Fin2 (fun _ ↦ α)) =
        Real.sqrt (Real.log 3 * Real.log 3 / ((2 : ℝ) * ((2 : ℝ) - 1) * S)) := by
      rw [hgam, show ((2 : ℝ) - 1) * Real.sqrt (2 * S) = Real.sqrt (2 * S) by ring,
        show (2 : ℝ) * ((2 : ℝ) - 1) * S = 2 * S by ring,
        Real.sqrt_div (mul_nonneg log_three_pos.le log_three_pos.le)]
    rw [hk]; exact hsol.2 i
  exact boundary_threshold_counterexample_fin2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨fun _ ↦ α, hsol1⟩

private lemma isMultiplyPretransitive_ulift_perm_fin2.{u} :
    MulAction.IsMultiplyPretransitive (ULift.{u} (Equiv.Perm (Fin 2))) (Fin 2) 2 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨g, hg⟩ :=
    (MulAction.isMultiplyPretransitive_iff.mp (Equiv.Perm.isMultiplyPretransitive (Fin 2) 2)) x y
  exact ⟨Equiv.ulift.symm g, hg⟩

private def permFin2FactEnum : Fin (2 : ℕ).factorial ≃ Equiv.Perm (Fin 2) :=
  (finCongr (by decide : (2 : ℕ).factorial = Fintype.card (Equiv.Perm (Fin 2)))).trans
    permFin2Enum

private lemma hasActiveConstraints_permFin2Fact :
    HasActiveConstraints
      ((orbitMatrix (G := Equiv.Perm (Fin 2)) y0Fin2).submatrix id permFin2FactEnum)
      (Real.log 3) (Real.log 3) 2 := by
  have hsub : (orbitMatrix (G := Equiv.Perm (Fin 2)) y0Fin2).submatrix id permFin2FactEnum =
      targetMatFin2.submatrix id
        ((finCongr (by decide : (2 : ℕ).factorial = Fintype.card (Equiv.Perm (Fin 2)))).trans
          singleColEquiv) := by
    ext i j
    exact congrFun (congrFun singleOrbit_eq_submatrix i)
      (finCongr (by decide : (2 : ℕ).factorial = Fintype.card (Equiv.Perm (Fin 2))) j)
  exact (threshold_and_half_of_colEquiv _ hsub).1.1

/-- **Disproof of literal Theorem 2 (`\label{thm:single_block_perm}`, `main.tex:465-487`)**:
assuming only `HasActiveConstraints` without `IsNonRealizable`, the universal statement of
Theorem 2 fails at `m = 2, d = 2, y = ![(3 : ℝ) / 4, 1 / 4], E_W = E_H = Real.log 3` because
`HasActiveConstraints` holds yet the closed `α`-system admits no solution. -/
theorem not_thm_single_block_perm_literal :
    ¬ ∀ {m d : ℕ} (enum : Fin m.factorial ≃ Equiv.Perm (Fin m)) {y : Fin m → ℝ},
      IsNonuniformDist y → m ≤ d → ∀ {E_W E_H : ℝ}, 0 < E_W → 0 < E_H →
      HasActiveConstraints ((orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum)
        E_W E_H d →
      let Y : Matrix (Fin m) (Fin m.factorial) ℝ :=
        (orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum
      (∃! α : Fin m → ℝ,
        ((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
          let k := Real.sqrt (E_W * E_H /
            ((m.factorial : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
          ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
            (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)) ∧
      ∀ α : Fin m → ℝ,
        (((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
          let k := Real.sqrt (E_W * E_H /
            ((m.factorial : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
          ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
            (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)) →
        let C : Matrix (Fin m) (Fin m.factorial) ℝ :=
          (orbitMatrix (G := Equiv.Perm (Fin m)) α).submatrix id enum - Y
        let γ : ℝ :=
          Real.sqrt ((m.factorial : ℝ) / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 (α - y)‖
        let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
        0 < γ ∧ C.rank = m - 1 ∧
        k = Real.sqrt (E_W * E_H /
          ((m.factorial : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2)) ∧
        (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ)
            (V : Matrix (Fin m.factorial) (Fin (m - 1)) ℝ),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
          C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
        (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ)
            (V : Matrix (Fin m.factorial) (Fin (m - 1)) ℝ),
          Uᵀ * U = 1 → Vᵀ * V = 1 →
          C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
          ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin m.factorial) ℝ),
            IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
              Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
                HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) := by
  intro h
  obtain ⟨⟨α, hsol, _⟩, _⟩ := @h 2 2 permFin2FactEnum y0Fin2 isNonuniformDist_y0Fin2 le_rfl
    (Real.log 3) (Real.log 3) log_three_pos log_three_pos hasActiveConstraints_permFin2Fact
  exact not_exists_single_alpha_fin2 (by norm_num : ((2 : ℕ).factorial : ℝ) = 2) ⟨α, hsol⟩

/-- **Disproof of literal Theorem 3 (`\label{thm:embedding_products_structure}`,
`main.tex:923-932`)**: assuming only the conditions of Theorem 2 (`HasActiveConstraints` without
`IsNonRealizable`), there is no solution `α` to the closed system yielding the stated product
identities at `m = 2, d = 2, y = ![(3 : ℝ) / 4, 1 / 4], E_W = E_H = Real.log 3`. -/
theorem not_thm_embedding_products_structure_literal :
    ¬ ∀ {m d : ℕ} (enum : Fin m.factorial ≃ Equiv.Perm (Fin m)) {y : Fin m → ℝ},
      IsNonuniformDist y → m ≤ d → ∀ {E_W E_H : ℝ}, 0 < E_W → 0 < E_H →
      HasActiveConstraints ((orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum)
        E_W E_H d →
      ∃ α : Fin m → ℝ,
        (((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
          let k := Real.sqrt (E_W * E_H /
            ((m.factorial : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
          ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
            (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)) ∧
        ∀ {WStar : Matrix (Fin m) (Fin d) ℝ} {HStar : Matrix (Fin d) (Fin m.factorial) ℝ},
          IsGlobalMinimizer ((orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum)
            E_W E_H WStar HStar →
          let Y := (orbitMatrix (G := Equiv.Perm (Fin m)) y).submatrix id enum
          let C := (orbitMatrix (G := Equiv.Perm (Fin m)) α).submatrix id enum - Y
          let γ :=
            Real.sqrt ((m.factorial : ℝ) / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 (α - y)‖
          let k := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
          WStar * WStarᵀ =
              (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
            HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
            WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar := by
  intro h
  obtain ⟨α, hsol, _⟩ := @h 2 2 permFin2FactEnum y0Fin2 isNonuniformDist_y0Fin2 le_rfl
    (Real.log 3) (Real.log 3) log_three_pos log_three_pos hasActiveConstraints_permFin2Fact
  exact not_exists_single_alpha_fin2 (by norm_num : ((2 : ℕ).factorial : ℝ) = 2) ⟨α, hsol⟩

/-- **Disproof of literal Theorem 4 (`\label{thm:2_transitive_optimal_embeddings}`,
`main.tex:981-1012`)**: assuming only `HasActiveConstraints` without `IsNonRealizable`, the
universal statement of Theorem 4 fails on `G = ULift (Equiv.Perm (Fin 2))` acting on `Fin 2`
at `d = 2, y = ![(3 : ℝ) / 4, 1 / 4], E_W = E_H = Real.log 3`. -/
theorem not_thm_2_transitive_optimal_embeddings_literal.{u} :
    ¬ ∀ {G : Type u} {m d : ℕ} [Group G] [Fintype G]
      [MulAction G (Fin m)] [MulAction.IsMultiplyPretransitive G (Fin m) 2]
      (enum : Fin (Fintype.card G) ≃ G) {y : Fin m → ℝ},
      IsNonuniformDist y → m ≤ d → ∀ {E_W E_H : ℝ}, 0 < E_W → 0 < E_H →
      HasActiveConstraints ((orbitMatrix (G := G) y).submatrix id enum) E_W E_H d →
      let n : ℕ := Fintype.card G
      let Y : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) y).submatrix id enum
      (∃! α : Fin m → ℝ,
        ((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
          let k := Real.sqrt (E_W * E_H /
            ((n : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
          ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
            (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)) ∧
      ∀ α : Fin m → ℝ,
        (((∀ i : Fin m, 0 < α i) ∧ ∑ i : Fin m, α i = 1) ∧
          let k := Real.sqrt (E_W * E_H /
            ((n : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2))
          ∀ i : Fin m, k * (α i - y i) + Real.log (α i) =
            (m : ℝ)⁻¹ * ∑ r : Fin m, Real.log (α r)) →
        let C : Matrix (Fin m) (Fin n) ℝ := (orbitMatrix (G := G) α).submatrix id enum - Y
        let γ : ℝ := Real.sqrt ((n : ℝ) / ((m : ℝ) - 1)) * ‖WithLp.toLp 2 (α - y)‖
        let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
        0 < γ ∧ C.rank = m - 1 ∧
        k = Real.sqrt (E_W * E_H / ((n : ℝ) * ((m : ℝ) - 1) * ∑ i : Fin m, (α i - y i) ^ 2)) ∧
        (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
          C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
        (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
          Uᵀ * U = 1 → Vᵀ * V = 1 →
          C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
          ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
            IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
              Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
                HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) ∧
        (∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
          IsGlobalMinimizer Y E_W E_H WStar HStar →
            WStar * WStarᵀ =
              (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
            HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
            WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar) := by
  intro h
  let G₀ := ULift.{u} (Equiv.Perm (Fin 2))
  let enum₀ : Fin (Fintype.card G₀) ≃ G₀ :=
    ((finCongr (Fintype.card_ulift (Equiv.Perm (Fin 2)))).trans permFin2Enum).trans Equiv.ulift.symm
  have hY_eq : (orbitMatrix (G := G₀) y0Fin2).submatrix id enum₀ =
      (orbitMatrix (G := Equiv.Perm (Fin 2)) y0Fin2).submatrix id permFin2Enum := by
    ext i j; rfl
  have hc := boundary_threshold_counterexample_fin2
  have hact₀ : HasActiveConstraints
      ((orbitMatrix (G := G₀) y0Fin2).submatrix id enum₀) (Real.log 3) (Real.log 3) 2 := by
    rw [hY_eq]; exact hc.2.2.2.2.2.2.2.1
  obtain ⟨⟨α, hsol, _⟩, _⟩ := @h G₀ 2 2 _ _ _ isMultiplyPretransitive_ulift_perm_fin2.{u} enum₀
    y0Fin2 isNonuniformDist_y0Fin2 le_rfl (Real.log 3) (Real.log 3)
    log_three_pos log_three_pos hact₀
  exact not_exists_single_alpha_fin2 (by simp [G₀, Fintype.card_ulift, card_perm_fin2]) ⟨α, hsol⟩

/-- **Disproof of literal Theorem 6 (`\label{thm:2_transitive_multiblock}`,
`main.tex:1075-1121`)**: without `HasActiveConstraints` and `IsNonRealizable`, the universal
statement of Theorem 6 fails on `nBlk = 1, m = 2, d = 2, G _ = ULift (Equiv.Perm (Fin 2)),
y _ = ![(3 : ℝ) / 4, 1 / 4], E_W = E_H = Real.log 3`. -/
theorem not_thm_2_transitive_multiblock_literal.{u} :
    ¬ ∀ {nBlk m d : ℕ}
      (G : Fin nBlk → Type u) [∀ b, Group (G b)] [∀ b, Fintype (G b)]
      [∀ b, MulAction (G b) (Fin m)] [∀ b, MulAction.IsMultiplyPretransitive (G b) (Fin m) 2]
      (enum : ∀ b : Fin nBlk, Fin (Fintype.card (G b)) ≃ G b)
      {y : Fin nBlk → Fin m → ℝ},
      (∀ b, Finset.univ.IsSimplexWeightOn (y b)) →
      (∃ b, IsNonuniformDist (y b)) → m ≤ d → ∀ {E_W E_H : ℝ}, 0 < E_W → 0 < E_H →
      let w : Fin nBlk → ℝ := fun b ↦ (Fintype.card (G b) : ℝ)
      let n : ℕ := ∑ b : Fin nBlk, Fintype.card (G b)
      let Y := multiBlockOrbitMatrixFin G enum y
      (∃! α : Fin nBlk → Fin m → ℝ, IsAlphaSystemSol E_W E_H w y α) ∧
      ∀ α : Fin nBlk → Fin m → ℝ, IsAlphaSystemSol E_W E_H w y α →
        let C : Matrix (Fin m) (Fin n) ℝ := multiBlockOrbitMatrixFin G enum α - Y
        let γ : ℝ := gammaMulti w y α
        let k : ℝ := Real.sqrt (E_W * E_H) / (((m : ℝ) - 1) * γ)
        0 < γ ∧ C.rank = m - 1 ∧
        (∃ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
          C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ) ∧
        (∀ (U : Matrix (Fin m) (Fin (m - 1)) ℝ) (V : Matrix (Fin n) (Fin (m - 1)) ℝ),
          Uᵀ * U = 1 → Vᵀ * V = 1 →
          C = U * (γ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * Vᵀ →
          ∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
            IsGlobalMinimizer Y E_W E_H WStar HStar ↔ ∃ Q : Matrix (Fin d) (Fin (m - 1)) ℝ,
              Qᵀ * Q = 1 ∧ WStar = Real.sqrt (E_W / ((m : ℝ) - 1)) • (U * Qᵀ) ∧
                HStar = -Real.sqrt (E_H / ((m : ℝ) - 1)) • (Q * Vᵀ)) ∧
        (∀ (WStar : Matrix (Fin m) (Fin d) ℝ) (HStar : Matrix (Fin d) (Fin n) ℝ),
          IsGlobalMinimizer Y E_W E_H WStar HStar →
            WStar * WStarᵀ =
              (E_W / ((m : ℝ) - 1)) • (1 - (m : ℝ)⁻¹ • allOnesMatrix (Fin m) (Fin m)) ∧
            HStarᵀ * HStar = (E_H / (((m : ℝ) - 1) * γ ^ 2)) • (Cᵀ * C) ∧
            WStar * HStar = -k • C ∧ IsGeneralSimplexETF WStar) := by
  intro h
  let G₁ : Fin 1 → Type u := fun _ ↦ ULift.{u} (Equiv.Perm (Fin 2))
  let enum₁ : ∀ b : Fin 1, Fin (Fintype.card (G₁ b)) ≃ G₁ b := fun _ ↦
    ((finCongr (Fintype.card_ulift (Equiv.Perm (Fin 2)))).trans permFin2Enum).trans Equiv.ulift.symm
  obtain ⟨⟨α, hsol, _⟩, _⟩ := @h 1 2 2 G₁ _ _ _
    (fun _ ↦ isMultiplyPretransitive_ulift_perm_fin2.{u}) enum₁ y1Fin2
    (fun _ ↦ isNonuniformDist_y0Fin2.1) ⟨0, isNonuniformDist_y0Fin2⟩ le_rfl
    (Real.log 3) (Real.log 3) log_three_pos log_three_pos
  have hw_eq : (fun b : Fin 1 ↦ (Fintype.card (G₁ b) : ℝ)) = w1Fin2 := by
    ext b; simp [G₁, w1Fin2, Fintype.card_ulift]
  rw [hw_eq] at hsol
  exact boundary_threshold_counterexample_fin2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨α, hsol⟩

end Papers.arxiv_2605_12756
