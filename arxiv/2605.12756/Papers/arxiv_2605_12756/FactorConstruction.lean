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

public import Papers.arxiv_2605_12756.Defs
public import Papers.arxiv_2605_12756.NuclearAndWeyl
public import Papers.arxiv_2605_12756.SoftmaxConvexity

/-!
# Low-Rank Factor Construction and Active Constraints from Non-Realizability

This module constructs norm-balanced matrix factorizations realizing a target logit matrix from its
compact SVD and derives Assumption 1 (`HasActiveConstraints`) whenever the target distribution
matrix is non-realizable within the budget:

1. **Balanced SVD factor construction**: `exists_balanced_factors_of_rank_le` constructs `(W, H)`
   with `W * H = Z`, `‖W‖ ^ 2 = √(E_W / E_H) * nuclearNorm Z`, and
   `‖H‖ ^ 2 = √(E_H / E_W) * nuclearNorm Z`; `exists_feasiblePair_of_nuclearNorm_le` and
   `exists_feasiblePair_of_nuclearNorm_lt` specialize to `nuclearNorm Z ≤ √(E_W * E_H)` and `<`.
2. **Active constraints from non-realizability**: `hasActiveConstraints_of_isNonRealizable` proves
   that for `m ≤ d`, `0 < E_W`, `0 < E_H`, and simplex-column `Y`, `IsNonRealizable Y E_W E_H d`
   implies `HasActiveConstraints Y E_W E_H d` by moving in the negative gradient direction
   `-(softmaxCols (W * H) - Y)` when either Frobenius budget is slack.
3. **Cross-entropy convexity helper**: `convexOn_crossEntropyLoss_softmax` exposes convexity of
   `z ↦ crossEntropyLoss (Finset.univ.softmax z) p`.

## Main declarations

- `convexOn_crossEntropyLoss_softmax`, `exists_balanced_factors_of_rank_le`,
  `exists_feasiblePair_of_nuclearNorm_le`, `exists_feasiblePair_of_nuclearNorm_le_of_le_rows`,
  `exists_feasiblePair_of_nuclearNorm_lt`, `hasActiveConstraints_of_isNonRealizable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.12756`):
- Step 2 and Step 3 of `\label{thm:single_block_cyclic}` (`\label{eq:wh_construction}`,
  `\label{eq:budget_frobenius_W}`, `\label{eq:budget_frobenius_H}`):
  `exists_balanced_factors_of_rank_le`, `exists_feasiblePair_of_nuclearNorm_le`,
  `exists_feasiblePair_of_nuclearNorm_lt`.
- Assumption 1 (`\label{ass:active_constraint}`) sufficiency from non-realizability:
  `hasActiveConstraints_of_isNonRealizable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Cross-Entropy Convexity Helper -/

section Helpers

/-- For any simplex weight `p : Fin m → ℝ`, `z ↦ crossEntropyLoss (Finset.univ.softmax z) p` is
convex on `Set.univ`. -/
theorem convexOn_crossEntropyLoss_softmax {m : ℕ} {p : Fin m → ℝ}
    (hp : Finset.univ.IsSimplexWeightOn p) :
    ConvexOn ℝ Set.univ (fun z : Fin m → ℝ ↦ crossEntropyLoss (Finset.univ.softmax z) p) := by
  obtain ⟨i, _⟩ := hp.nonempty
  have hm : 0 < m := i.pos
  have hfun : (fun z : Fin m → ℝ ↦ crossEntropyLoss (Finset.univ.softmax z) p) = ceSoftmaxFun p :=
    rfl
  rw [hfun]
  exact convexOn_ceSoftmaxFun hm hp.2

end Helpers

/-! ### 2. Balanced SVD Factor Construction -/

section FactorConstruction

/-- Given `Z : Matrix (Fin m) (Fin n) ℝ` with `Z.rank ≤ d` and `0 < E_W`, `0 < E_H`, there exist
factors `W : Matrix (Fin m) (Fin d) ℝ` and `H : Matrix (Fin d) (Fin n) ℝ` with `W * H = Z`,
`‖W‖ ^ 2 = Real.sqrt (E_W / E_H) * nuclearNorm Z`, and
`‖H‖ ^ 2 = Real.sqrt (E_H / E_W) * nuclearNorm Z`. -/
theorem exists_balanced_factors_of_rank_le {m d n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (hrd : Z.rank ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      W * H = Z ∧
      ‖W‖ ^ 2 = Real.sqrt (E_W / E_H) * nuclearNorm Z ∧
      ‖H‖ ^ 2 = Real.sqrt (E_H / E_W) * nuclearNorm Z := by
  obtain ⟨U, V, σ, hU, hV, hσ, hZ⟩ := exists_compactSVD_pos Z
  let Q : Matrix (Fin d) (Fin Z.rank) ℝ :=
    (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE hrd)
  have hQ : Qᵀ * Q = 1 := submatrix_one_transpose_mul_self hrd
  let rWH : ℝ := Real.sqrt (E_W / E_H)
  let rHW : ℝ := Real.sqrt (E_H / E_W)
  let cW : ℝ := Real.sqrt rWH
  let cH : ℝ := Real.sqrt rHW
  let s : Fin Z.rank → ℝ := fun i ↦ Real.sqrt (σ i)
  let W : Matrix (Fin m) (Fin d) ℝ := cW • (U * Matrix.diagonal s * Qᵀ)
  let H : Matrix (Fin d) (Fin n) ℝ := cH • (Q * Matrix.diagonal s * Vᵀ)
  have hrWH_nn : 0 ≤ rWH := Real.sqrt_nonneg _
  have hrHW_nn : 0 ≤ rHW := Real.sqrt_nonneg _
  have hcW_sq : cW ^ 2 = rWH := Real.sq_sqrt hrWH_nn
  have hcH_sq : cH ^ 2 = rHW := Real.sq_sqrt hrHW_nn
  have hr_prod : rWH * rHW = 1 := by
    rw [← Real.sqrt_mul (div_pos hEW hEH).le,
      (by field_simp [hEW.ne', hEH.ne'] : (E_W / E_H) * (E_H / E_W) = 1),
      Real.sqrt_one]
  have hc_prod : cW * cH = 1 := by
    rw [← Real.sqrt_mul hrWH_nn, hr_prod, Real.sqrt_one]
  have hs_sq : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal σ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hσ i).le
  have hnn_Z : nuclearNorm Z = ∑ i : Fin Z.rank, σ i := by
    calc
      nuclearNorm Z = nuclearNorm (U * Matrix.diagonal σ * Vᵀ) := congrArg nuclearNorm hZ
      _ = ∑ i : Fin Z.rank, σ i := nuclearNorm_of_svd hU hV fun i ↦ (hσ i).le
  refine ⟨W, H, ?_, ?_, ?_⟩
  · calc
      W * H
          = (cW * cH) • (U * (Matrix.diagonal s * (Qᵀ * Q) * Matrix.diagonal s) * Vᵀ) := by
            simp only [W, H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm cH cW,
              Matrix.mul_assoc]
      _ = U * Matrix.diagonal σ * Vᵀ := by
            rw [hc_prod, one_smul, hQ, Matrix.mul_one, hs_sq]
      _ = Z := hZ.symm
  · rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
    have htr : (Wᵀ * W).trace = cW ^ 2 * ∑ i : Fin Z.rank, σ i := by
      calc
        (Wᵀ * W).trace
            = (cW * cW) *
                ((Q * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s) * Qᵀ).trace := by
              simp only [W, transpose_smul, transpose_mul, transpose_transpose,
                diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
                smul_eq_mul, Matrix.mul_assoc]
        _ = cW ^ 2 * (Qᵀ * (Q * (Matrix.diagonal s * Matrix.diagonal s))).trace := by
              rw [hU, Matrix.mul_one, ← sq, trace_mul_comm _ Qᵀ, Matrix.mul_assoc]
        _ = cW ^ 2 * (Matrix.diagonal σ).trace := by
              rw [← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, hs_sq]
        _ = cW ^ 2 * ∑ i : Fin Z.rank, σ i := by rw [Matrix.trace_diagonal]
    rw [htr, hcW_sq, hnn_Z]
  · rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
    have htr : (Hᵀ * H).trace = cH ^ 2 * ∑ i : Fin Z.rank, σ i := by
      calc
        (Hᵀ * H).trace
            = (cH * cH) *
                ((V * Matrix.diagonal s * (Qᵀ * Q) * Matrix.diagonal s) * Vᵀ).trace := by
              simp only [H, transpose_smul, transpose_mul, transpose_transpose,
                diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
                smul_eq_mul, Matrix.mul_assoc]
        _ = cH ^ 2 * (Vᵀ * (V * (Matrix.diagonal s * Matrix.diagonal s))).trace := by
              rw [hQ, Matrix.mul_one, ← sq, trace_mul_comm _ Vᵀ, Matrix.mul_assoc]
        _ = cH ^ 2 * (Matrix.diagonal σ).trace := by
              rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, hs_sq]
        _ = cH ^ 2 * ∑ i : Fin Z.rank, σ i := by rw [Matrix.trace_diagonal]
    rw [htr, hcH_sq, hnn_Z]

private lemma sqrt_div_mul_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (a * b) = a := by
  have hmul : (a / b) * (a * b) = a ^ 2 := by field_simp [hb.ne']
  rw [← Real.sqrt_mul (div_pos ha hb).le, hmul, Real.sqrt_sq ha.le]

/-- If `Z.rank ≤ d`, `0 < E_W`, `0 < E_H`, and `nuclearNorm Z ≤ √(E_W * E_H)`, then there exists
a feasible pair `(W, H)` with `W * H = Z`. -/
theorem exists_feasiblePair_of_nuclearNorm_le {m d n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (hrd : Z.rank ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnn : nuclearNorm Z ≤ Real.sqrt (E_W * E_H)) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      IsFeasiblePair E_W E_H W H ∧ W * H = Z := by
  obtain ⟨W, H, hWH, hWsq, hHsq⟩ := exists_balanced_factors_of_rank_le Z hrd hEW hEH
  refine ⟨W, H, ⟨?_, ?_⟩, hWH⟩
  · rw [hWsq]
    exact (mul_le_mul_of_nonneg_left hnn (Real.sqrt_nonneg _)).trans_eq
      (sqrt_div_mul_sqrt_mul hEW hEH)
  · rw [hHsq]
    exact (mul_le_mul_of_nonneg_left hnn (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_comm E_W E_H]; exact sqrt_div_mul_sqrt_mul hEH hEW)

/-- Row-dimension variant: whenever `m ≤ d`, `0 < E_W`, `0 < E_H`, and
`nuclearNorm Z ≤ √(E_W * E_H)`, there exists a feasible pair `(W, H)` with `W * H = Z`. -/
theorem exists_feasiblePair_of_nuclearNorm_le_of_le_rows {m d n : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℝ) (hmd : m ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnn : nuclearNorm Z ≤ Real.sqrt (E_W * E_H)) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      IsFeasiblePair E_W E_H W H ∧ W * H = Z := by
  have hrank : Z.rank ≤ d := le_trans (by simpa using Z.rank_le_card_height) hmd
  exact exists_feasiblePair_of_nuclearNorm_le Z hrank hEW hEH hnn

/-- Strict nuclear-norm variant: whenever `Z.rank ≤ d`, `0 < E_W`, `0 < E_H`, and
`nuclearNorm Z < √(E_W * E_H)`, there exist `(W, H)` realizing `Z` with strictly slack budgets
`‖W‖ ^ 2 < E_W` and `‖H‖ ^ 2 < E_H`. -/
theorem exists_feasiblePair_of_nuclearNorm_lt {m d n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (hrd : Z.rank ≤ d) {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnn : nuclearNorm Z < Real.sqrt (E_W * E_H)) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      W * H = Z ∧ ‖W‖ ^ 2 < E_W ∧ ‖H‖ ^ 2 < E_H := by
  obtain ⟨W, H, hWH, hWsq, hHsq⟩ := exists_balanced_factors_of_rank_le Z hrd hEW hEH
  refine ⟨W, H, hWH, ?_, ?_⟩
  · rw [hWsq]
    exact (mul_lt_mul_of_pos_left hnn (Real.sqrt_pos.mpr (div_pos hEW hEH))).trans_eq
      (sqrt_div_mul_sqrt_mul hEW hEH)
  · rw [hHsq]
    exact (mul_lt_mul_of_pos_left hnn (Real.sqrt_pos.mpr (div_pos hEH hEW))).trans_eq
      (by rw [mul_comm E_W E_H]; exact sqrt_div_mul_sqrt_mul hEH hEW)

end FactorConstruction

/-! ### 3. Active Constraints from Non-Realizability -/

section ActiveFromNonRealizable

private lemma pos_rows_and_cols_of_isNonRealizable {m d n : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H) (hnr : IsNonRealizable Y E_W E_H d) :
    0 < m ∧ 0 < n := by
  refine ⟨Nat.pos_of_ne_zero fun hm0 ↦ hnr ⟨0, 0, ?_, ?_⟩,
      Nat.pos_of_ne_zero fun hn0 ↦ hnr ⟨0, 0, ?_, ?_⟩⟩
  · simp [hEW.le, hEH.le]
  · subst hm0; exact Subsingleton.elim _ _
  · simp [hEW.le, hEH.le]
  · subst hn0; exact Subsingleton.elim _ _

/-- **Active constraints from non-realizability**: if `m ≤ d`, `0 < E_W`, `0 < E_H`, every column
of `Y` is a simplex weight, and `Y` is non-realizable at budgets `(E_W, E_H)` and dimension `d`,
then every global minimizer `(W, H)` saturates both Frobenius budgets (`HasActiveConstraints`). -/
theorem hasActiveConstraints_of_isNonRealizable {m d n : ℕ} (hmd : m ≤ d)
    {Y : Matrix (Fin m) (Fin n) ℝ}
    (hY : ∀ j : Fin n, Finset.univ.IsSimplexWeightOn (fun i ↦ Y i j))
    {E_W E_H : ℝ} (hEW : 0 < E_W) (hEH : 0 < E_H)
    (hnr : IsNonRealizable Y E_W E_H d) :
    HasActiveConstraints Y E_W E_H d := by
  obtain ⟨hm, hn⟩ := pos_rows_and_cols_of_isNonRealizable hEW hEH hnr
  refine ⟨hEW, hEH, fun W H hmin ↦ ?_⟩
  by_contra hnot
  have hlt_prod : ‖W‖ * ‖H‖ < Real.sqrt (E_W * E_H) := by
    have hsq_lt : ‖W‖ ^ 2 * ‖H‖ ^ 2 < E_W * E_H := by
      rcases lt_or_eq_of_le hmin.1.1 with hWlt | hWeq
      · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hWlt hmin.1.2 (sq_nonneg _) hEH
      · rcases lt_or_eq_of_le hmin.1.2 with hHlt | hHeq
        · rw [← hWeq]
          exact mul_lt_mul_of_pos_left hHlt (hWeq ▸ hEW)
        · exact absurd ⟨hWeq, hHeq⟩ hnot
    have hlt := Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsq_lt
    rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hlt
  let Z : Matrix (Fin m) (Fin n) ℝ := W * H
  have hnn_lt : nuclearNorm Z < Real.sqrt (E_W * E_H) :=
    (nuclearNorm_mul_le_frobenius W H).trans_lt hlt_prod
  let G : Matrix (Fin m) (Fin n) ℝ := softmaxCols Z - Y
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hsm : softmaxCols Z = Y := sub_eq_zero.mp hG0
    obtain ⟨W', H', hfeas', hWH'⟩ :=
      exists_feasiblePair_of_nuclearNorm_le_of_le_rows Z hmd hEW hEH hnn_lt.le
    exact hnr ⟨W', H', hfeas', by rwa [hWH']⟩
  let gNormSq : ℝ := ∑ j : Fin n, ∑ i : Fin m, G i j ^ 2
  have hgNormSq_pos : 0 < gNormSq := by
    have hne : ∃ j i, G i j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hG_ne (Matrix.ext fun i j ↦ hnone j i)
    obtain ⟨j₀, i₀, hij⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hij)
      ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (G i j₀)) (Finset.mem_univ i₀)).trans
        (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (G i j))
          (Finset.mem_univ j₀)))
  let F : ℝ → ℝ := fun t ↦
    ∑ j : Fin n, ceSoftmaxFun (fun i ↦ Y i j) ((fun i ↦ Z i j) + t • (fun i ↦ -G i j))
  have hF_deriv : HasDerivAt F (-gNormSq) 0 := by
    have hcol (j : Fin n) :
        HasDerivAt (fun t : ℝ ↦
          ceSoftmaxFun (fun i ↦ Y i j) ((fun i ↦ Z i j) + t • (fun i ↦ -G i j)))
          (-(∑ i : Fin m, G i j ^ 2)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ (fun i ↦ Z i j) + t • (fun i ↦ -G i j))
          (fun i ↦ -G i j) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun i ↦ -G i j)).const_add
          (fun i ↦ Z i j)
      have hce := (hasFDerivAt_ceSoftmaxFun hm (hY j).2
        ((fun i ↦ Z i j) + (0 : ℝ) • (fun i ↦ -G i j))).comp_hasDerivAt (0 : ℝ) hline
      refine hce.congr_deriv ?_
      simp only [LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, dotProduct,
        gradCeSoftmax_apply, zero_smul, add_zero, ← softmaxCols_apply]
      calc
        ∑ i : Fin m, (softmaxCols Z i j - Y i j) * -G i j
            = ∑ i : Fin m, -(G i j ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change G i j * -G i j = -(G i j ^ 2)
              ring
        _ = -(∑ i : Fin m, G i j ^ 2) := by rw [Finset.sum_neg_distrib]
    simpa only [gNormSq, Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun j _ ↦ hcol j
  have hslope := hF_deriv.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t⁻¹ * (F t - F 0) < 0 := by
    simpa only [zero_add, smul_eq_mul] using
      hslope.eventually (gt_mem_nhds (neg_lt_zero.mpr hgNormSq_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_neg
  let gap : ℝ := Real.sqrt (E_W * E_H) - nuclearNorm Z
  have hgap_pos : 0 < gap := sub_pos.mpr hnn_lt
  let t : ℝ := min (δ / 2) (gap / (2 * (nuclearNorm G + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos)
    (div_pos hgap_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos (nuclearNorm_nonneg G) one_pos)))
  have ht_delta : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hF_lt : F t < F 0 := by
    have hmul_neg : t⁻¹ * (F t - F 0) < 0 := hδ ht_delta ht_pos
    have hsub_neg : F t - F 0 < 0 := by
      nlinarith [inv_pos.mpr ht_pos]
    linarith
  let Zt : Matrix (Fin m) (Fin n) ℝ := Z - t • G
  have hZt_nn : nuclearNorm Zt ≤ Real.sqrt (E_W * E_H) := by
    have hle : nuclearNorm Zt ≤ nuclearNorm Z + t * nuclearNorm G := by
      calc
        nuclearNorm (Z - t • G)
            = nuclearNorm (Z + (-t) • G) := by rw [sub_eq_add_neg, neg_smul]
        _ ≤ nuclearNorm Z + nuclearNorm ((-t) • G) := nuclearNorm_add_le _ _
        _ = nuclearNorm Z + t * nuclearNorm G := by
              rw [nuclearNorm_smul, abs_neg, abs_of_pos ht_pos]
    have htG_le : t * nuclearNorm G ≤ gap := by
      have h1 : t ≤ gap / (2 * (nuclearNorm G + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (nuclearNorm G + 1) :=
        mul_pos two_pos (add_pos_of_nonneg_of_pos (nuclearNorm_nonneg G) one_pos)
      calc
        t * nuclearNorm G
            ≤ (gap / (2 * (nuclearNorm G + 1))) * nuclearNorm G :=
              mul_le_mul_of_nonneg_right h1 (nuclearNorm_nonneg G)
        _ ≤ (gap / (2 * (nuclearNorm G + 1))) * (2 * (nuclearNorm G + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith [nuclearNorm_nonneg G])
                (div_nonneg hgap_pos.le hden_pos.le)
        _ = gap := div_mul_cancel₀ _ hden_pos.ne'
    linarith
  obtain ⟨Wt, Ht, hfeas_t, hWtHt⟩ :=
    exists_feasiblePair_of_nuclearNorm_le_of_le_rows Zt hmd hEW hEH hZt_nn
  have hobj_t : layerPeeledObj Y Wt Ht = F t := by
    rw [layerPeeledObj_def, hWtHt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hz : (fun k ↦ Zt k j) = (fun i ↦ Z i j) + t • (fun i ↦ -G i j) := by
      ext k; simp [Zt, sub_eq_add_neg]
    simp only [ceSoftmaxFun_def, crossEntropyLoss_def, softmaxCols_apply]
    rw [hz]
  have hobj_0 : layerPeeledObj Y W H = F 0 := by
    rw [layerPeeledObj_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ceSoftmaxFun_def, crossEntropyLoss_def, softmaxCols_apply, zero_smul, add_zero, Z]
  have hle_min := hmin.2 Wt Ht hfeas_t
  linarith

end ActiveFromNonRealizable

end Papers.arxiv_2605_12756
