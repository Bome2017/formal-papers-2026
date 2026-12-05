module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Przemysław Rola,
"An equality condition for the Dobrushin bound on attention rollout and how
often it holds in trained transformers", arXiv:2610.05558 (v1),
https://arxiv.org/abs/2610.05558v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2610_05558/README.md. -/

public import Papers.arxiv_2610_05558.Setup

/-!
# The Residual Dobrushin Bound, Exactness Characterization, and Failure Size

Formalization of Section 3 of Przemysław Rola, *"An equality condition for
the Dobrushin bound on attention rollout and how often it holds in trained transformers"*
(`arXiv:2610.05558v1`):

1. **Identity Dobrushin coefficient, Lemma 1, depth certificate, and unconditional floor**:
   `dobrushinCoeff_one` on nontrivial token spaces, the residual bound
   `dobrushinCoeff (residualFactor A α) ≤ (1 - α) + α * dobrushinCoeff A` (both direct and via
   `convexOn_dobrushinCoeff`), the `α = 1 / 2` specialization, depth-composed rollout certificates
   and column oscillation contraction on `rolloutPropagate`, and the unconditional lower bound
   `((N - 2) / (2 * (N - 1))) ≤ dobrushinCoeff (residualFactor A (1 / 2))` tending to `1 / 2`.
2. **Proposition 2 (Exactness characterization) and Remark 1**: pairwise residual TV expansion,
   pairwise tightness equivalence, reduction of `HasExactResidualBound A` to distinct pairs
   `i ≠ j` under `[Nontrivial ι]` (`hasExactResidualBound_iff_exists_ne`),
   `dobrushinCoeff (residualFactor A α) = (1 - α) + α * dobrushinCoeff A ↔ HasExactResidualBound A`,
   sharpness of the `[Nontrivial ι]` hypothesis on singleton spaces
   (`dobrushinCoeff_residualFactor_ne_of_subsingleton`, where `HasExactResidualBound A` holds),
   and a `Fin 3` witness showing non-uniqueness of attaining pairs (Remark 1).
3. **Example 3, Remark 2, and Corollary 1**: complete two-token swap collapse
   `dobrushinCoeff (residualFactor swapMatrixFinTwo (1 / 2)) = 0`, the failure-size upper bound
   `residualBoundGap A α ≤ α * (max (A j i - A i i) 0 + max (A i j - A j j) 0)` and sharpness,
   factorwise tightness of the depth product certificate, and a strict rollout-product witness
   under layerwise exactness.

## Main declarations

* `Papers.arxiv_2610_05558.dobrushinCoeff_one`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_le`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_le_via_convexity`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_half_le`
* `Papers.arxiv_2610_05558.prod_dobrushinCoeff_residualFactor_le`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_attentionRollout_le_prod_linear`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_attentionRollout_le_prod_chain`,
  `Papers.arxiv_2610_05558.prod_dobrushinCoeff_residualFactor_half_le`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_attentionRollout_half_le`,
  `Papers.arxiv_2610_05558.spanSeminorm_rolloutPropagate_col_le`
* `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_ge`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_half_ge`,
  `Papers.arxiv_2610_05558.tendsto_unconditional_floor`
* `Papers.arxiv_2610_05558.tvDist_residualFactor_eq`,
  `Papers.arxiv_2610_05558.tvDist_residualFactor_le`,
  `Papers.arxiv_2610_05558.tvDist_residualFactor_eq_iff_isMutuallySelfDominant`,
  `Papers.arxiv_2610_05558.tvDist_residualFactor_eq_bound_iff`,
  `Papers.arxiv_2610_05558.hasExactResidualBound_iff_exists_ne`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_half_eq_iff_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_ne_of_subsingleton`,
  `Papers.arxiv_2610_05558.exists_attainsDobrushin_selfDom_and_not_selfDom`
* `Papers.arxiv_2610_05558.dobrushinCoeff_swapMatrixFinTwo`,
  `Papers.arxiv_2610_05558.residualFactor_swapMatrixFinTwo_half`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_residualFactor_swapMatrixFinTwo_half`,
  `Papers.arxiv_2610_05558.not_hasExactResidualBound_swapMatrixFinTwo`
* `Papers.arxiv_2610_05558.residualBoundGap`,
  `Papers.arxiv_2610_05558.residualBoundGap_nonneg`,
  `Papers.arxiv_2610_05558.residualBoundGap_le_of_attainsDobrushin`,
  `Papers.arxiv_2610_05558.residualBoundGap_swapMatrixFinTwo_half`
* `Papers.arxiv_2610_05558.prod_dobrushinCoeff_residualFactor_eq_of_forall_hasExactResidualBound`,
  `prod_dobrushinCoeff_residualFactor_half_eq_of_forall_hasExactResidualBound`,
  `prod_dobrushinCoeff_residualFactor_eq_iff_forall_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.exists_attentionRollout_lt_prod_of_forall_hasExactResidualBound`

## Source correspondence

`tau_residual.tex`:
* `\label{prop:bound}` (Section 3, Lemma 1, eq. (5), lines 265–277): `dobrushinCoeff_one`,
  `dobrushinCoeff_residualFactor_le`, `dobrushinCoeff_residualFactor_le_via_convexity`,
  `dobrushinCoeff_residualFactor_half_le`.
* `\label{eq:their-product}` (Section 3, eq. (6), lines 279–288; Section 6, line 877):
  `prod_dobrushinCoeff_residualFactor_le`, `dobrushinCoeff_attentionRollout_le_prod_linear`,
  `dobrushinCoeff_attentionRollout_le_prod_chain`, `prod_dobrushinCoeff_residualFactor_half_le`,
  `dobrushinCoeff_attentionRollout_half_le`, `spanSeminorm_rolloutPropagate_col_le`,
  `dobrushinCoeff_residualFactor_ge`, `dobrushinCoeff_residualFactor_half_ge`,
  `tendsto_unconditional_floor`.
* `\label{prop:exact}`, and Remark 1 (Section 3, Proposition 2, eqs. (7)–(8),
  lines 296–365): `tvDist_residualFactor_eq`, `tvDist_residualFactor_le`,
  `tvDist_residualFactor_eq_iff_isMutuallySelfDominant`,
  `tvDist_residualFactor_eq_bound_iff`, `hasExactResidualBound_iff_exists_ne`,
  `dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound`,
  `dobrushinCoeff_residualFactor_half_eq_iff_hasExactResidualBound`,
  `dobrushinCoeff_residualFactor_ne_of_subsingleton`,
  `exists_attainsDobrushin_selfDom_and_not_selfDom`.
* `\label{ex:swap}` (Section 3, Example 3, lines 342–350): `swapMatrixFinTwo_mem_rowStochastic`,
  `dobrushinCoeff_swapMatrixFinTwo`, `residualFactor_swapMatrixFinTwo_half`,
  `dobrushinCoeff_residualFactor_swapMatrixFinTwo_half`,
  `not_hasExactResidualBound_swapMatrixFinTwo`.
* `\label{rem:size}` (Section 3, Remark 2, lines 367–380): `residualBoundGap`,
  `residualBoundGap_def`, `residualBoundGap_nonneg`, `residualBoundGap_le_of_attainsDobrushin`,
  `max_sub_diag_le_entry`, `max_sub_diag_le_one`, `residualBoundGap_swapMatrixFinTwo_half`.
* `\label{cor:floor}` (Section 3, Corollary 1, lines 382–400):
  `prod_dobrushinCoeff_residualFactor_eq_of_forall_hasExactResidualBound`,
  `prod_dobrushinCoeff_residualFactor_half_eq_of_forall_hasExactResidualBound`,
  `prod_dobrushinCoeff_residualFactor_eq_iff_forall_hasExactResidualBound`,
  `exists_attentionRollout_lt_prod_of_forall_hasExactResidualBound`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_05558

open Matrix

/-! ### 1. Pairwise residual TV kernel, Lemma 1, depth product bound, and unconditional floor -/

private def resDiagTerm (α d : ℝ) : ℝ :=
  |(1 - α) + α * d| - α * |d|

private lemma resDiagTerm_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (d : ℝ) :
    resDiagTerm α d ≤ 1 - α := by
  dsimp [resDiagTerm]
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h2 : |(1 - α) + α * d| ≤ |1 - α| + |α * d| := abs_add_le _ _
  rw [abs_of_nonneg h1, abs_mul, abs_of_nonneg hα.1] at h2
  linarith

private lemma resDiagTerm_eq_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (d : ℝ) :
    resDiagTerm α d = 1 - α ↔ 0 ≤ d := by
  dsimp [resDiagTerm]
  have h1 : 0 < 1 - α := sub_pos.mpr hα.2
  constructor
  · intro h
    by_contra hd
    push Not at hd
    rw [abs_of_neg hd] at h
    rcases le_total 0 ((1 - α) + α * d) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h
      have : α * d = 0 := by linarith
      have : d = 0 := (mul_eq_zero.mp this).resolve_left hα.1.ne'
      linarith
    · rw [abs_of_nonpos hneg] at h
      linarith
  · intro hd
    have hpos : 0 ≤ (1 - α) + α * d := add_nonneg h1.le (mul_nonneg hα.1.le hd)
    rw [abs_of_nonneg hpos, abs_of_nonneg hd]
    ring

private lemma resDiagTerm_ge (α d : ℝ) :
    (1 - α) - 2 * α * max (-d) 0 ≤ resDiagTerm α d := by
  dsimp [resDiagTerm]
  have h1 : (1 - α) + α * d ≤ |(1 - α) + α * d| := le_abs_self _
  have h2 : |d| - d = 2 * max (-d) 0 := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd, max_eq_right (neg_nonpos.mpr hd)]; ring
    · rw [abs_of_nonpos hd, max_eq_left (neg_nonneg.mpr hd)]; ring
  linarith [congrArg (α * ·) h2]

private lemma tvDist_residualFactor_sub_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {α : ℝ} (hα0 : 0 ≤ α) {i j : ι} (hij : i ≠ j) :
    tvDist (residualFactor A α i) (residualFactor A α j) - α * tvDist (A i) (A j) =
      (1 / 2 : ℝ) * (resDiagTerm α (A i i - A j i) + resDiagTerm α (A j j - A i j)) := by
  rw [tvDist_apply, tvDist_apply]
  have hsum :
      (∑ k : ι, |residualFactor A α i k - residualFactor A α j k|) -
        α * ∑ k : ι, |A i k - A j k| =
      ∑ k : ι, (|residualFactor A α i k - residualFactor A α j k| - α * |A i k - A j k|) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsub :
      ∑ k : ι, (|residualFactor A α i k - residualFactor A α j k| - α * |A i k - A j k|) =
        ∑ k ∈ ({i, j} : Finset ι),
          (|residualFactor A α i k - residualFactor A α j k| - α * |A i k - A j k|) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hik : i ≠ k := Ne.symm hk.1
    have hjk : j ≠ k := Ne.symm hk.2
    simp only [residualFactor_apply, hik, hjk, ↓reduceIte, mul_zero, zero_add]
    rw [← mul_sub, abs_mul, abs_of_nonneg hα0, sub_self]
  have hpair :
      ∑ k ∈ ({i, j} : Finset ι),
          (|residualFactor A α i k - residualFactor A α j k| - α * |A i k - A j k|) =
        resDiagTerm α (A i i - A j i) + resDiagTerm α (A j j - A i j) := by
    rw [Finset.sum_pair hij]
    congr 1
    · simp only [residualFactor_apply, ↓reduceIte, hij.symm, mul_one, mul_zero, zero_add,
        resDiagTerm]
      congr 2; ring
    · simp only [residualFactor_apply, hij, ↓reduceIte, mul_zero, zero_add, mul_one, resDiagTerm]
      rw [show α * A i j - (1 - α + α * A j j) = -((1 - α) + α * (A j j - A i j)) by ring,
        abs_neg, abs_sub_comm (A i j) (A j j)]
  linarith [hsum, hsub, hpair]

/-- On a nontrivial finite token space (`[Nontrivial ι]`), the Dobrushin ergodicity coefficient of
the identity matrix `1` equals `1`. -/
theorem dobrushinCoeff_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    dobrushinCoeff (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.dobrushinCoeff_one

/-- Pairwise row total-variation decomposition for `residualFactor A α`: for any matrix
`A : Matrix ι ι ℝ`, `i ≠ j`, and `0 ≤ α`,
`tvDist (residualFactor A α i) (residualFactor A α j)` splits into the diagonal coordinates
`i, j` and `α` times the remaining off-diagonal `ℓ¹` differences. -/
theorem tvDist_residualFactor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {α : ℝ} (hα0 : 0 ≤ α) {i j : ι} (hij : i ≠ j) :
    tvDist (residualFactor A α i) (residualFactor A α j) =
      (1 / 2 : ℝ) * (|(1 - α) + α * (A i i - A j i)| + |(1 - α) - α * (A i j - A j j)| +
        α * ∑ k ∈ (Finset.univ.erase i).erase j, |A i k - A j k|) := by
  have hsplit :
      ∑ k : ι, |A i k - A j k| =
        |A i i - A j i| + |A j j - A i j| +
          ∑ k ∈ (Finset.univ.erase i).erase j, |A i k - A j k| := by
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj,
      abs_sub_comm (A i j) (A j j), add_assoc]
  have hmain := tvDist_residualFactor_sub_smul_eq A hα0 hij
  rw [tvDist_apply (A i) (A j), hsplit] at hmain
  dsimp [resDiagTerm] at hmain
  rw [show (1 - α) - α * (A i j - A j j) = (1 - α) + α * (A j j - A i j) by ring]
  linarith

/-- Pairwise residual upper bound: for any matrix `A : Matrix ι ι ℝ`, indices `i, j`, and
`α ∈ [0, 1]`,
`tvDist (residualFactor A α i) (residualFactor A α j) ≤ (1 - α) + α * tvDist (A i) (A j)`.
-/
theorem tvDist_residualFactor_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i j : ι) :
    tvDist (residualFactor A α i) (residualFactor A α j) ≤
      (1 - α) + α * tvDist (A i) (A j) := by
  by_cases hij : i = j
  · subst hij
    simp only [tvDist_self, mul_zero, add_zero]
    exact sub_nonneg.mpr hα.2
  · have h := tvDist_residualFactor_sub_smul_eq A hα.1 hij
    have hi := resDiagTerm_le hα (A i i - A j i)
    have hj := resDiagTerm_le hα (A j j - A i j)
    linarith

/-- Residual Dobrushin upper bound: for any row-stochastic matrix `A` on a nonempty finite token
space and residual weight `α ∈ [0, 1]`,
`dobrushinCoeff (residualFactor A α) ≤ (1 - α) + α * dobrushinCoeff A`. -/
theorem dobrushinCoeff_residualFactor_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dobrushinCoeff (residualFactor A α) ≤ (1 - α) + α * dobrushinCoeff A := by
  rw [dobrushinCoeff_le_iff_forall_tvDist_le (residualFactor_mem_rowStochastic hA hα)]
  intro i j
  exact (tvDist_residualFactor_le A hα i j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tvDist_row_le_dobrushinCoeff hA i j) hα.1))

/-- Convexity proof of the residual Dobrushin upper bound: for any row-stochastic matrix `A` on a
nontrivial finite token space (`[Nontrivial ι]`) and `α ∈ [0, 1]`, applying
`convexOn_dobrushinCoeff` and `dobrushinCoeff_one` to `residualFactor A α = (1 - α) • 1 + α • A`
yields `dobrushinCoeff (residualFactor A α) ≤ (1 - α) + α * dobrushinCoeff A`. -/
theorem dobrushinCoeff_residualFactor_le_via_convexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dobrushinCoeff (residualFactor A α) ≤ (1 - α) + α * dobrushinCoeff A := by
  have hconv := convexOn_dobrushinCoeff.2 (Submonoid.one_mem _) hA (sub_nonneg.mpr hα.2) hα.1
    (sub_add_cancel 1 α)
  simpa [residualFactor_def, smul_eq_mul, dobrushinCoeff_one] using hconv

/-- Residual Dobrushin upper bound at `α = 1 / 2`: for any row-stochastic matrix `A` on a nonempty
finite token space,
`dobrushinCoeff (residualFactor A (1 / 2)) ≤ (1 / 2) * (1 + dobrushinCoeff A)`. -/
theorem dobrushinCoeff_residualFactor_half_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (residualFactor A (1 / 2)) ≤ (1 / 2 : ℝ) * (1 + dobrushinCoeff A) := by
  have h := dobrushinCoeff_residualFactor_le hA (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- Factorwise upper bound on the product of residual Dobrushin coefficients across a list of
row-stochastic matrices on a nonempty finite token space for `α ∈ [0, 1]`. -/
theorem prod_dobrushinCoeff_residualFactor_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (layers.map fun A ↦ dobrushinCoeff (residualFactor A α)).prod ≤
      (layers.map fun A ↦ (1 - α) + α * dobrushinCoeff A).prod := by
  induction layers with
  | nil => simp
  | cons A rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hA : A ∈ rowStochastic ℝ ι := hl A List.mem_cons_self
    have hrest : ∀ B ∈ rest, B ∈ rowStochastic ℝ ι :=
      fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    exact mul_le_mul (dobrushinCoeff_residualFactor_le hA hα) (ih hrest)
      (List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
        exact dobrushinCoeff_nonneg (residualFactor_mem_rowStochastic (hrest B hB) hα))
      (add_nonneg (sub_nonneg.mpr hα.2) (mul_nonneg hα.1 (dobrushinCoeff_nonneg hA)))

/-- Depth-composed rollout Dobrushin certificate for a list of row-stochastic matrices `layers`
on a nonempty finite token space and `α ∈ [0, 1]`:
`dobrushinCoeff (attentionRollout layers α) ≤ ∏_{A ∈ layers} ((1 - α) + α * dobrushinCoeff A)`.
-/
theorem dobrushinCoeff_attentionRollout_le_prod_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dobrushinCoeff (attentionRollout layers α) ≤
      (layers.map fun A ↦ (1 - α) + α * dobrushinCoeff A).prod :=
  (dobrushinCoeff_attentionRollout_le_prod hl hα).trans
    (prod_dobrushinCoeff_residualFactor_le hl hα)

/-- At `α = 1 / 2`, the product of residual-factor Dobrushin coefficients across a list of
row-stochastic matrices `layers` on a nonempty finite token space is bounded above by
`(1 / 2) ^ layers.length * ∏_{A ∈ layers} (1 + dobrushinCoeff A)`. -/
theorem prod_dobrushinCoeff_residualFactor_half_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι) :
    (layers.map fun A ↦ dobrushinCoeff (residualFactor A (1 / 2))).prod ≤
      (1 / 2 : ℝ) ^ layers.length * (layers.map fun A ↦ 1 + dobrushinCoeff A).prod := by
  induction layers with
  | nil => simp
  | cons A rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hA : A ∈ rowStochastic ℝ ι := hl A List.mem_cons_self
    have hrest : ∀ B ∈ rest, B ∈ rowStochastic ℝ ι :=
      fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    calc dobrushinCoeff (residualFactor A (1 / 2)) *
          (rest.map fun B ↦ dobrushinCoeff (residualFactor B (1 / 2))).prod
      _ ≤ ((1 / 2 : ℝ) * (1 + dobrushinCoeff A)) *
            ((1 / 2 : ℝ) ^ rest.length * (rest.map fun B ↦ 1 + dobrushinCoeff B).prod) :=
          mul_le_mul (dobrushinCoeff_residualFactor_half_le hA) (ih hrest)
            (List.prod_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
              exact dobrushinCoeff_nonneg
                (residualFactor_mem_rowStochastic (hrest B hB) ⟨by norm_num, by norm_num⟩))
            (mul_nonneg (by norm_num) (by linarith [dobrushinCoeff_nonneg hA]))
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ rest.length *
            ((1 + dobrushinCoeff A) * (rest.map fun B ↦ 1 + dobrushinCoeff B).prod) := by ring

/-- Depth-composed rollout Dobrushin certificate at `α = 1 / 2` for a list of row-stochastic
matrices `layers` on a nonempty finite token space:
`dobrushinCoeff (attentionRollout layers (1 / 2)) ≤`
`(1 / 2) ^ layers.length * ∏_{A ∈ layers} (1 + dobrushinCoeff A)`. -/
theorem dobrushinCoeff_attentionRollout_half_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (attentionRollout layers (1 / 2)) ≤
      (1 / 2 : ℝ) ^ layers.length * (layers.map fun A ↦ 1 + dobrushinCoeff A).prod :=
  (dobrushinCoeff_attentionRollout_le_prod hl ⟨by norm_num, by norm_num⟩).trans
    (prod_dobrushinCoeff_residualFactor_half_le hl)

/-- Explicit two-step inequality chain at `α = 1 / 2` for row-stochastic `layers` on a nonempty
finite token space: `dobrushinCoeff (attentionRollout layers (1 / 2))` is at most the product
of `dobrushinCoeff (residualFactor A (1 / 2))`, which in turn is at most
`(1 / 2) ^ layers.length * ∏_{A ∈ layers} (1 + dobrushinCoeff A)`. -/
theorem dobrushinCoeff_attentionRollout_le_prod_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (attentionRollout layers (1 / 2)) ≤
        (layers.map fun A ↦ dobrushinCoeff (residualFactor A (1 / 2))).prod ∧
      (layers.map fun A ↦ dobrushinCoeff (residualFactor A (1 / 2))).prod ≤
        (1 / 2 : ℝ) ^ layers.length * (layers.map fun A ↦ 1 + dobrushinCoeff A).prod :=
  ⟨dobrushinCoeff_attentionRollout_le_prod hl ⟨by norm_num, by norm_num⟩,
    prod_dobrushinCoeff_residualFactor_half_le hl⟩

/-- Column-wise oscillation contraction along `rolloutPropagate`: for row-stochastic `layers` on
a nonempty finite token space and `α ∈ [0, 1]`, propagating `X₀ : Matrix ι D ℝ` contracts the
`spanSeminorm` of each feature coordinate `d` by
`∏_{A ∈ layers} ((1 - α) + α * dobrushinCoeff A)`. -/
theorem spanSeminorm_rolloutPropagate_col_le {ι D : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (X₀ : Matrix ι D ℝ) (d : D) :
    spanSeminorm (fun i ↦ rolloutPropagate layers α X₀ i d) ≤
      (layers.map fun A ↦ (1 - α) + α * dobrushinCoeff A).prod *
        spanSeminorm (fun i ↦ X₀ i d) := by
  have hcol : (fun i ↦ rolloutPropagate layers α X₀ i d) =
      attentionRollout layers α *ᵥ (fun i ↦ X₀ i d) := by
    ext i
    rw [rolloutPropagate_eq_attentionRollout_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact (spanSeminorm_attentionRollout_mulVec_le hl hα _).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_attentionRollout_le_prod_linear hl hα)
      (Matrix.spanSeminorm_nonneg _))

/-- Unconditional lower bound on a single residual factor: for any row-stochastic matrix `A` on a
nontrivial finite token space (`[Nontrivial ι]`, so `N = Fintype.card ι ≥ 2`) and `α ∈ [0, 1]`,
`1 - α - α / (N - 1) ≤ dobrushinCoeff (residualFactor A α)`. -/
theorem dobrushinCoeff_residualFactor_ge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α - α / ((Fintype.card ι : ℝ) - 1) ≤ dobrushinCoeff (residualFactor A α) := by
  have hstoch : residualFactor A α ∈ rowStochastic ℝ ι := residualFactor_mem_rowStochastic hA hα
  have hN_pos : (0 : ℝ) < Fintype.card ι := by positivity
  have hN1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hpair_ineq (i j : ι) (hij : j ≠ i) :
      (1 - α) + (α / 2) * (A i i + A j j - A j i - A i j) ≤
        dobrushinCoeff (residualFactor A α) := by
    have htv := tvDist_row_le_dobrushinCoeff hstoch i j
    have hsub : ∑ k ∈ ({i, j} : Finset ι), |residualFactor A α i k - residualFactor A α j k| ≤
        ∑ k : ι, |residualFactor A α i k - residualFactor A α j k| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    rw [Finset.sum_pair hij.symm] at hsub
    have hi : (1 - α) + α * (A i i - A j i) ≤
        |residualFactor A α i i - residualFactor A α j i| := by
      refine (le_abs_self _).trans_eq (congrArg abs ?_); simp [residualFactor_apply, hij]; ring
    have hj : (1 - α) + α * (A j j - A i j) ≤
        |residualFactor A α i j - residualFactor A α j j| := by
      refine (le_abs_self _).trans_eq ?_
      rw [← abs_neg]; refine congrArg abs ?_; simp [residualFactor_apply, hij.symm]; ring
    rw [tvDist_apply] at htv; linarith
  have hinner (i : ι) : ∑ j ∈ Finset.univ.erase i, (A i i + A j j - A j i - A i j) =
      (Fintype.card ι : ℝ) * A i i + (∑ j : ι, A j j) - (∑ j : ι, A j i) - 1 := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun j ↦ A i i + A j j - A j i - A i j) (Finset.mem_univ i)
    have h1 : ∑ j : ι, (A i i + A j j - A j i - A i j) =
        (Fintype.card ι : ℝ) * A i i + (∑ j : ι, A j j) - (∑ j : ι, A j i) - 1 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_row_of_mem_rowStochastic hA i]
    linarith
  have houter : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (A i i + A j j - A j i - A i j) =
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, A i i) - 2 * (Fintype.card ι : ℝ) := by
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm (f := fun i j ↦ A j i)]
    simp only [sum_row_of_mem_rowStochastic hA, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]; ring
  have hcard_er (i : ι) : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card), Nat.cast_one]
  have hconst (c : ℝ) : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, c =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * c := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_er, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have htot : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((1 - α) + (α / 2) * (A i i + A j j - A j i - A i j)) ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, dobrushinCoeff (residualFactor A α) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
      hpair_ineq i j (Finset.mem_erase.mp hj).1
  have hlhs : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ((1 - α) + (α / 2) * (A i i + A j j - A j i - A i j)) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (1 - α) +
        (α / 2) * (2 * (Fintype.card ι : ℝ) * (∑ i : ι, A i i) -
          2 * (Fintype.card ι : ℝ)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hconst (1 - α), houter]
  have htr_term : 0 ≤ α * ((Fintype.card ι : ℝ) * ∑ i : ι, A i i) :=
    mul_nonneg hα.1 (mul_nonneg hN_pos.le
      (Finset.sum_nonneg fun i _ ↦ nonneg_of_mem_rowStochastic hA))
  have hdiv : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        (1 - α - α / ((Fintype.card ι : ℝ) - 1)) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (1 - α) -
        α * (Fintype.card ι : ℝ) := by
    calc (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
          (1 - α - α / ((Fintype.card ι : ℝ) - 1))
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (1 - α) -
            (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ) - 1) *
              (α / ((Fintype.card ι : ℝ) - 1))) := by ring
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (1 - α) -
            α * (Fintype.card ι : ℝ) := by rw [mul_div_cancel₀ _ hN1_pos.ne']; ring
  have hmul_ineq : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        (1 - α - α / ((Fintype.card ι : ℝ) - 1)) ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        dobrushinCoeff (residualFactor A α) := by
    linarith [htot, hconst (dobrushinCoeff (residualFactor A α)), hlhs, hdiv, htr_term]
  exact le_of_mul_le_mul_left hmul_ineq (mul_pos hN_pos hN1_pos)

/-- Unconditional lower bound on a residual factor at `α = 1 / 2`: for any row-stochastic matrix
`A` on a nontrivial finite token space (`[Nontrivial ι]`, with `N = Fintype.card ι ≥ 2`),
`(N - 2) / (2 * (N - 1)) ≤ dobrushinCoeff (residualFactor A (1 / 2))`. -/
theorem dobrushinCoeff_residualFactor_half_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    ((Fintype.card ι : ℝ) - 2) / (2 * ((Fintype.card ι : ℝ) - 1)) ≤
      dobrushinCoeff (residualFactor A (1 / 2)) := by
  have hN1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    linarith
  refine (le_of_eq ?_).trans
    (dobrushinCoeff_residualFactor_ge hA (α := 1 / 2) ⟨by norm_num, by norm_num⟩)
  field_simp [hN1_pos.ne']; ring

/-- Asymptotic limit of the unconditional residual-factor lower bound:
`((N - 2) / (2 * (N - 1))) → 1 / 2` as `N → ∞`. -/
theorem tendsto_unconditional_floor :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - 2) / (2 * ((N : ℝ) - 1)))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hsub : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * ((N : ℝ) - 1)))
      Filter.atTop (nhds ((1 / 2 : ℝ) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp [hN1]
  ring

/-! ### 2. Proposition 2 (Exactness characterization) and Remark 1 -/

/-- Pairwise equality criterion: for any matrix `A : Matrix ι ι ℝ`, `i ≠ j`, and `0 < α < 1`,
`tvDist (residualFactor A α i) (residualFactor A α j) = (1 - α) + α * tvDist (A i) (A j)`
if and only if `(i, j)` is mutually self-dominant (`A j i ≤ A i i ∧ A i j ≤ A j j`). -/
theorem tvDist_residualFactor_eq_iff_isMutuallySelfDominant {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {i j : ι}
    (hij : i ≠ j) :
    tvDist (residualFactor A α i) (residualFactor A α j) =
        (1 - α) + α * tvDist (A i) (A j) ↔
      IsMutuallySelfDominant A i j := by
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  have hmain := tvDist_residualFactor_sub_smul_eq A hα.1.le hij
  have hi_le := resDiagTerm_le hα_icc (A i i - A j i)
  have hj_le := resDiagTerm_le hα_icc (A j j - A i j)
  rw [isMutuallySelfDominant_iff, ← sub_nonneg (a := A i i), ← sub_nonneg (a := A j j),
    ← resDiagTerm_eq_iff hα (A i i - A j i), ← resDiagTerm_eq_iff hα (A j j - A i j)]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1, h.2]⟩

/-- Pairwise full bound attainment: for a row-stochastic matrix `A` on a nonempty finite token
space, `0 < α < 1`, and `i ≠ j`,
`tvDist (residualFactor A α i) (residualFactor A α j) = (1 - α) + α * dobrushinCoeff A`
if and only if `(i, j)` both attains `dobrushinCoeff A` and is mutually self-dominant. -/
theorem tvDist_residualFactor_eq_bound_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {i j : ι} (hij : i ≠ j) :
    tvDist (residualFactor A α i) (residualFactor A α j) =
        (1 - α) + α * dobrushinCoeff A ↔
      AttainsDobrushin A i j ∧ IsMutuallySelfDominant A i j := by
  have h1 := tvDist_residualFactor_le A ⟨hα.1.le, hα.2.le⟩ i j
  have h2_mul : α * tvDist (A i) (A j) ≤ α * dobrushinCoeff A :=
    mul_le_mul_of_nonneg_left (tvDist_row_le_dobrushinCoeff hA i j) hα.1.le
  rw [attainsDobrushin_iff, ← tvDist_residualFactor_eq_iff_isMutuallySelfDominant A hα hij]
  constructor
  · intro heq
    have htv_eq : tvDist (A i) (A j) = dobrushinCoeff A :=
      mul_left_cancel₀ hα.1.ne' (by linarith)
    exact ⟨htv_eq, by rw [htv_eq, heq]⟩
  · rintro ⟨htv_eq, hres_eq⟩; rw [hres_eq, htv_eq]

/-- On a nontrivial finite token space (`[Nontrivial ι]`), a row-stochastic matrix `A` satisfies
`HasExactResidualBound A` if and only if there exists a distinct pair `i ≠ j` that attains
`dobrushinCoeff A` and is mutually self-dominant. -/
theorem hasExactResidualBound_iff_exists_ne {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    HasExactResidualBound A ↔
      ∃ i j : ι, i ≠ j ∧ AttainsDobrushin A i j ∧ IsMutuallySelfDominant A i j := by
  rw [hasExactResidualBound_iff]
  constructor
  · rintro ⟨i, j, hatt, hdom⟩
    by_cases hij : i = j
    · subst hij
      rw [attainsDobrushin_iff, tvDist_self] at hatt
      have hrows : ∀ x y : ι, A x = A y :=
        (dobrushinCoeff_eq_zero_iff_rows_eq hA).mp hatt.symm
      obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
      have hatt_xy : AttainsDobrushin A x y := by
        rw [attainsDobrushin_iff, hrows x y, tvDist_self, hatt]
      have hdom_xy : IsMutuallySelfDominant A x y := by
        rw [isMutuallySelfDominant_iff, congrFun (hrows y x) x, congrFun (hrows x y) y]
        exact ⟨le_rfl, le_rfl⟩
      exact ⟨x, y, hxy, hatt_xy, hdom_xy⟩
    · exact ⟨i, j, hij, hatt, hdom⟩
  · rintro ⟨i, j, _, hatt, hdom⟩
    exact ⟨i, j, hatt, hdom⟩

/-- Residual Dobrushin bound exactness characterization: for any row-stochastic matrix `A` on a
nontrivial finite token space (`[Nontrivial ι]`) and `0 < α < 1`,
`dobrushinCoeff (residualFactor A α) = (1 - α) + α * dobrushinCoeff A` holds if and only if
`HasExactResidualBound A`. -/
theorem dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    dobrushinCoeff (residualFactor A α) = (1 - α) + α * dobrushinCoeff A ↔
      HasExactResidualBound A := by
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  have hstoch : residualFactor A α ∈ rowStochastic ℝ ι :=
    residualFactor_mem_rowStochastic hA hα_icc
  rw [hasExactResidualBound_iff_exists_ne hA]
  constructor
  · intro heq
    obtain ⟨i, j, hij_att⟩ := exists_attainsDobrushin hstoch
    rw [attainsDobrushin_iff] at hij_att
    have hpos : 0 < dobrushinCoeff (residualFactor A α) := by
      have h1 : 0 < 1 - α := sub_pos.mpr hα.2
      have h2 : 0 ≤ α * dobrushinCoeff A := mul_nonneg hα.1.le (dobrushinCoeff_nonneg hA)
      linarith
    have hij_ne : i ≠ j := by rintro rfl; rw [tvDist_self] at hij_att; linarith
    exact ⟨i, j, hij_ne,
      (tvDist_residualFactor_eq_bound_iff hA hα hij_ne).mp (hij_att.trans heq)⟩
  · rintro ⟨i, j, hij, hatt, hdom⟩
    refine le_antisymm (dobrushinCoeff_residualFactor_le hA hα_icc) ?_
    have hij_eq := (tvDist_residualFactor_eq_bound_iff hA hα hij).mpr ⟨hatt, hdom⟩
    exact hij_eq ▸ tvDist_row_le_dobrushinCoeff hstoch i j

/-- Residual Dobrushin bound exactness characterization at `α = 1 / 2`: for any row-stochastic
matrix `A` on a nontrivial finite token space (`[Nontrivial ι]`),
`dobrushinCoeff (residualFactor A (1 / 2)) = (1 / 2) * (1 + dobrushinCoeff A)` holds if and only
if `HasExactResidualBound A`. -/
theorem dobrushinCoeff_residualFactor_half_eq_iff_hasExactResidualBound {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (residualFactor A (1 / 2)) = (1 / 2 : ℝ) * (1 + dobrushinCoeff A) ↔
      HasExactResidualBound A := by
  rw [show (1 / 2 : ℝ) * (1 + dobrushinCoeff A) =
      (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * dobrushinCoeff A by ring]
  exact dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound hA ⟨by norm_num, by norm_num⟩

/-- On a nonempty subsingleton token space (`[Nonempty ι] [Subsingleton ι]`), any row-stochastic
matrix `A` and `0 < α < 1` satisfy `dobrushinCoeff (residualFactor A α) = 0`,
`(1 - α) + α * dobrushinCoeff A = 1 - α`, and
`dobrushinCoeff (residualFactor A α) ≠ (1 - α) + α * dobrushinCoeff A`. -/
theorem dobrushinCoeff_residualFactor_ne_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Subsingleton ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    dobrushinCoeff (residualFactor A α) = 0 ∧
      (1 - α) + α * dobrushinCoeff A = 1 - α ∧
      dobrushinCoeff (residualFactor A α) ≠ (1 - α) + α * dobrushinCoeff A := by
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  have hres : dobrushinCoeff (residualFactor A α) = 0 :=
    dobrushinCoeff_eq_zero_of_subsingleton (residualFactor_mem_rowStochastic hA hα_icc)
  have hA0 : dobrushinCoeff A = 0 := dobrushinCoeff_eq_zero_of_subsingleton hA
  have hrhs : (1 - α) + α * dobrushinCoeff A = 1 - α := by rw [hA0, mul_zero, add_zero]
  have hne : dobrushinCoeff (residualFactor A α) ≠ (1 - α) + α * dobrushinCoeff A := by
    rw [hres, hrhs]
    exact ne_of_lt (sub_pos.mpr hα.2)
  exact ⟨hres, hrhs, hne⟩

/-- Non-uniqueness of attaining pairs: there exists a row-stochastic matrix `A` on `Fin 3`
satisfying `HasExactResidualBound A` that admits both a `dobrushinCoeff A`-attaining pair `p₁`
that is mutually self-dominant and a `dobrushinCoeff A`-attaining pair `p₂` that is not mutually
self-dominant. -/
theorem exists_attainsDobrushin_selfDom_and_not_selfDom :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧
      HasExactResidualBound A ∧
      ∃ p₁ p₂ : Fin 3 × Fin 3,
        AttainsDobrushin A p₁.1 p₁.2 ∧ IsMutuallySelfDominant A p₁.1 p₁.2 ∧
        AttainsDobrushin A p₂.1 p₂.2 ∧ ¬ IsMutuallySelfDominant A p₂.1 p₂.2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 else 0)
    else if i = 1 then (if k = 2 then 1 else 0)
    else (if k = 1 then 1 else 0)
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have htv02 : tvDist (A 0) (A 2) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have htv12 : tvDist (A 1) (A 2) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdob : dobrushinCoeff A = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA) (htv02 ▸ tvDist_row_le_dobrushinCoeff hA 0 2)
  have hatt02 : AttainsDobrushin A 0 2 := by rw [attainsDobrushin_iff, htv02, hdob]
  have hdom02 : IsMutuallySelfDominant A 0 2 := by
    rw [isMutuallySelfDominant_iff]; norm_num [A]
  have hatt12 : AttainsDobrushin A 1 2 := by rw [attainsDobrushin_iff, htv12, hdob]
  have hnot12 : ¬ IsMutuallySelfDominant A 1 2 := by
    rw [isMutuallySelfDominant_iff]; norm_num [A]
  exact ⟨A, hA, (hasExactResidualBound_iff A).mpr ⟨0, 2, hatt02, hdom02⟩,
    (0, 2), (1, 2), hatt02, hdom02, hatt12, hnot12⟩

/-! ### 3. Example 3 (two-token swap), Remark 2 (failure-size bound), and Corollary 1 -/

/-- The two-token swap matrix `swapMatrixFinTwo` is row-stochastic on `Fin 2`. -/
theorem swapMatrixFinTwo_mem_rowStochastic :
    swapMatrixFinTwo ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [swapMatrixFinTwo_apply],
    fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [swapMatrixFinTwo_apply]⟩

/-- The two-token swap matrix `swapMatrixFinTwo` has Dobrushin coefficient `1`. -/
theorem dobrushinCoeff_swapMatrixFinTwo :
    dobrushinCoeff swapMatrixFinTwo = 1 := by
  refine le_antisymm (dobrushinCoeff_le_one swapMatrixFinTwo_mem_rowStochastic) ?_
  refine (le_of_eq ?_).trans
    (tvDist_row_le_dobrushinCoeff swapMatrixFinTwo_mem_rowStochastic 0 1)
  rw [tvDist_apply, Fin.sum_univ_two]; norm_num [swapMatrixFinTwo_apply]

/-- At `α = 1 / 2`, the residual factor of `swapMatrixFinTwo` has every entry equal to
`1 / 2`. -/
theorem residualFactor_swapMatrixFinTwo_half :
    residualFactor swapMatrixFinTwo (1 / 2) = Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  ext i k; fin_cases i <;> fin_cases k <;> norm_num [residualFactor_apply, swapMatrixFinTwo_apply]

/-- At `α = 1 / 2`, the residual factor of `swapMatrixFinTwo` has Dobrushin coefficient `0`. -/
theorem dobrushinCoeff_residualFactor_swapMatrixFinTwo_half :
    dobrushinCoeff (residualFactor swapMatrixFinTwo (1 / 2)) = 0 := by
  have hstoch := residualFactor_mem_rowStochastic swapMatrixFinTwo_mem_rowStochastic
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dobrushinCoeff_eq_zero_iff_rows_eq hstoch]
  intro i j; ext k; rw [residualFactor_swapMatrixFinTwo_half]; rfl

/-- The two-token swap matrix `swapMatrixFinTwo` does not satisfy `HasExactResidualBound`. -/
theorem not_hasExactResidualBound_swapMatrixFinTwo :
    ¬ HasExactResidualBound swapMatrixFinTwo := by
  rw [← dobrushinCoeff_residualFactor_half_eq_iff_hasExactResidualBound
    swapMatrixFinTwo_mem_rowStochastic,
    dobrushinCoeff_residualFactor_swapMatrixFinTwo_half, dobrushinCoeff_swapMatrixFinTwo]
  norm_num

/-- The residual bound gap `(1 - α) + α * dobrushinCoeff A - dobrushinCoeff (residualFactor A α)`
by which the single-layer residual upper bound exceeds `dobrushinCoeff (residualFactor A α)`. -/
def residualBoundGap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (α : ℝ) : ℝ :=
  (1 - α) + α * dobrushinCoeff A - dobrushinCoeff (residualFactor A α)

/-- Definitional equation for `Papers.arxiv_2610_05558.residualBoundGap`. -/
theorem residualBoundGap_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (α : ℝ) :
    residualBoundGap A α =
      (1 - α) + α * dobrushinCoeff A - dobrushinCoeff (residualFactor A α) := by
  rfl

/-- For a row-stochastic matrix `A` on a nonempty finite token space and `α ∈ [0, 1]`,
`0 ≤ residualBoundGap A α`. -/
theorem residualBoundGap_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ residualBoundGap A α :=
  sub_nonneg.mpr (dobrushinCoeff_residualFactor_le hA hα)

/-- Upper bound on the residual failure gap: for any row-stochastic matrix `A` on a nontrivial
finite token space (`[Nontrivial ι]`), `α ∈ [0, 1]`, and pair `(i, j)` attaining
`dobrushinCoeff A`,
`residualBoundGap A α ≤ α * (max (A j i - A i i) 0 + max (A i j - A j j) 0)`. -/
theorem residualBoundGap_le_of_attainsDobrushin {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {i j : ι} (hatt : AttainsDobrushin A i j) :
    residualBoundGap A α ≤ α * (max (A j i - A i i) 0 + max (A i j - A j j) 0) := by
  have hstoch : residualFactor A α ∈ rowStochastic ℝ ι := residualFactor_mem_rowStochastic hA hα
  rw [residualBoundGap_def]
  by_cases hij : i = j
  · subst hij
    rw [attainsDobrushin_iff, tvDist_self] at hatt
    have hrows : ∀ x y : ι, A x = A y :=
      (dobrushinCoeff_eq_zero_iff_rows_eq hA).mp hatt.symm
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
    have htv_res : tvDist (residualFactor A α x) (residualFactor A α y) = 1 - α := by
      have h := tvDist_residualFactor_sub_smul_eq A hα.1 hxy
      rw [hrows x y, tvDist_self, mul_zero, sub_zero, sub_self, sub_self] at h
      have h0 : resDiagTerm α 0 = 1 - α := by
        dsimp [resDiagTerm]
        rw [mul_zero, add_zero, abs_zero, mul_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hα.2)]
      linarith
    have hle : 1 - α ≤ dobrushinCoeff (residualFactor A α) :=
      htv_res ▸ tvDist_row_le_dobrushinCoeff hstoch x y
    simp only [sub_self, max_self, add_zero, mul_zero, ← hatt]; linarith
  · have htv_le := tvDist_row_le_dobrushinCoeff hstoch i j
    have hmain := tvDist_residualFactor_sub_smul_eq A hα.1 hij
    rw [(attainsDobrushin_iff A i j).mp hatt] at hmain
    have hi := resDiagTerm_ge α (A i i - A j i)
    have hj := resDiagTerm_ge α (A j j - A i j)
    rw [neg_sub] at hi hj; linarith

/-- Each positive-part self-dominance violation `max (A j i - A i i) 0` in a row-stochastic
matrix `A` is bounded above by the single entry `A j i`. -/
theorem max_sub_diag_le_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i j : ι) :
    max (A j i - A i i) 0 ≤ A j i :=
  max_le (sub_le_self _ (nonneg_of_mem_rowStochastic hA)) (nonneg_of_mem_rowStochastic hA)

/-- Each positive-part self-dominance violation `max (A j i - A i i) 0` in a row-stochastic
matrix `A` is at most `1`. -/
theorem max_sub_diag_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i j : ι) :
    max (A j i - A i i) 0 ≤ 1 := by
  refine (max_sub_diag_le_entry hA i j).trans ?_
  rw [← sum_row_of_mem_rowStochastic hA j]
  exact Finset.single_le_sum (f := A j) (fun _ _ ↦ nonneg_of_mem_rowStochastic hA)
    (Finset.mem_univ i)

/-- Sharpness of the residual failure-size bound on `swapMatrixFinTwo` at `α = 1 / 2`: both
`residualBoundGap swapMatrixFinTwo (1 / 2)` and the violation upper bound equal `1`. -/
theorem residualBoundGap_swapMatrixFinTwo_half :
    residualBoundGap swapMatrixFinTwo (1 / 2) = 1 ∧
      (1 / 2 : ℝ) * (max (swapMatrixFinTwo 1 0 - swapMatrixFinTwo 0 0) 0 +
        max (swapMatrixFinTwo 0 1 - swapMatrixFinTwo 1 1) 0) = 1 :=
  ⟨by rw [residualBoundGap_def, dobrushinCoeff_swapMatrixFinTwo,
        dobrushinCoeff_residualFactor_swapMatrixFinTwo_half]; norm_num,
   by norm_num [swapMatrixFinTwo_apply]⟩

/-- Factorwise tightness of the residual product bound: on a nontrivial finite token space
(`[Nontrivial ι]`), if `0 < α < 1` and every row-stochastic matrix `A ∈ layers` satisfies
`HasExactResidualBound A`, then the product of residual-factor Dobrushin coefficients equals
`∏_{A ∈ layers} ((1 - α) + α * dobrushinCoeff A)`. -/
theorem prod_dobrushinCoeff_residualFactor_eq_of_forall_hasExactResidualBound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hexact : ∀ A ∈ layers, HasExactResidualBound A) :
    (layers.map fun A ↦ dobrushinCoeff (residualFactor A α)).prod =
      (layers.map fun A ↦ (1 - α) + α * dobrushinCoeff A).prod := by
  congr 1; refine List.map_congr_left fun A hA ↦ ?_
  exact (dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound (hl A hA) hα).mpr (hexact A hA)

/-- Factorwise tightness at `α = 1 / 2`: on a nontrivial finite token space (`[Nontrivial ι]`),
if every row-stochastic matrix `A ∈ layers` satisfies `HasExactResidualBound A`, then
`∏_{A ∈ layers} dobrushinCoeff (residualFactor A (1 / 2)) =`
`(1 / 2) ^ layers.length * ∏_{A ∈ layers} (1 + dobrushinCoeff A)`. -/
theorem prod_dobrushinCoeff_residualFactor_half_eq_of_forall_hasExactResidualBound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    (hexact : ∀ A ∈ layers, HasExactResidualBound A) :
    (layers.map fun A ↦ dobrushinCoeff (residualFactor A (1 / 2))).prod =
      (1 / 2 : ℝ) ^ layers.length * (layers.map fun A ↦ 1 + dobrushinCoeff A).prod := by
  induction layers with
  | nil => simp
  | cons A rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [(dobrushinCoeff_residualFactor_half_eq_iff_hasExactResidualBound
        (hl A List.mem_cons_self)).mpr (hexact A List.mem_cons_self),
      ih (fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
        (fun B hB ↦ hexact B (List.mem_cons_of_mem A hB))]; ring

/-- Equivalence for factorwise tightness of the residual product certificate: on a nontrivial
finite token space (`[Nontrivial ι]`) with `0 < α < 1` and row-stochastic `layers`,
`∏_{A ∈ layers} dobrushinCoeff (residualFactor A α) =`
`∏_{A ∈ layers} ((1 - α) + α * dobrushinCoeff A)` holds if and only if `HasExactResidualBound A`
holds for every `A ∈ layers`. -/
theorem prod_dobrushinCoeff_residualFactor_eq_iff_forall_hasExactResidualBound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (layers.map fun A ↦ dobrushinCoeff (residualFactor A α)).prod =
        (layers.map fun A ↦ (1 - α) + α * dobrushinCoeff A).prod ↔
      ∀ A ∈ layers, HasExactResidualBound A := by
  have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
  refine ⟨?_, prod_dobrushinCoeff_residualFactor_eq_of_forall_hasExactResidualBound hl hα⟩
  induction layers with
  | nil => intro _ A hA; cases hA
  | cons A rest ih =>
    simp only [List.map_cons, List.prod_cons]
    intro hprod
    have hA_stoch : A ∈ rowStochastic ℝ ι := hl A List.mem_cons_self
    have hrest_stoch : ∀ B ∈ rest, B ∈ rowStochastic ℝ ι :=
      fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    have hA_le := dobrushinCoeff_residualFactor_le hA_stoch hα_icc
    have hrest_le := prod_dobrushinCoeff_residualFactor_le hrest_stoch hα_icc
    have hA_bound_pos : 0 < (1 - α) + α * dobrushinCoeff A :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hα.2)
        (mul_nonneg hα.1.le (dobrushinCoeff_nonneg hA_stoch))
    have hrest_bound_pos : 0 < (rest.map fun B ↦ (1 - α) + α * dobrushinCoeff B).prod :=
      List.prod_pos fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
        exact add_pos_of_pos_of_nonneg (sub_pos.mpr hα.2)
          (mul_nonneg hα.1.le (dobrushinCoeff_nonneg (hrest_stoch B hB)))
    have hA_eq : dobrushinCoeff (residualFactor A α) = (1 - α) + α * dobrushinCoeff A := by
      by_contra hne
      have h1 : dobrushinCoeff (residualFactor A α) *
            (rest.map fun B ↦ dobrushinCoeff (residualFactor B α)).prod ≤
          dobrushinCoeff (residualFactor A α) *
            (rest.map fun B ↦ (1 - α) + α * dobrushinCoeff B).prod :=
        mul_le_mul_of_nonneg_left hrest_le
          (dobrushinCoeff_nonneg (residualFactor_mem_rowStochastic hA_stoch hα_icc))
      have h2 := mul_lt_mul_of_pos_right (lt_of_le_of_ne hA_le hne) hrest_bound_pos
      linarith
    have hrest_eq : (rest.map fun B ↦ dobrushinCoeff (residualFactor B α)).prod =
        (rest.map fun B ↦ (1 - α) + α * dobrushinCoeff B).prod := by
      rw [hA_eq] at hprod; exact mul_left_cancel₀ hA_bound_pos.ne' hprod
    intro B hB; rcases List.mem_cons.mp hB with rfl | hB
    · exact (dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound hA_stoch hα).mp hA_eq
    · exact ih hrest_stoch hrest_eq B hB

/-- Strict submultiplicativity gap under layerwise exactness: there exists a two-layer list
`layers` of row-stochastic matrices on `Fin 3` such that every `A ∈ layers` satisfies
`HasExactResidualBound A`, yet `dobrushinCoeff (attentionRollout layers (1 / 2))` is strictly
smaller than `(1 / 2) ^ layers.length * ∏_{A ∈ layers} (1 + dobrushinCoeff A)`. -/
theorem exists_attentionRollout_lt_prod_of_forall_hasExactResidualBound :
    ∃ layers : List (Matrix (Fin 3) (Fin 3) ℝ),
      layers.length = 2 ∧
      (∀ A ∈ layers, A ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ A ∈ layers, HasExactResidualBound A) ∧
      dobrushinCoeff (attentionRollout layers (1 / 2)) <
        (1 / 2 : ℝ) ^ layers.length * (layers.map fun A ↦ 1 + dobrushinCoeff A).prod := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 else 0) else (if k = 1 then 1 else 0)
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 / 2 else if k = 1 then 1 / 2 else 0)
    else (if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0)
  have hA₁ : A₁ ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A₁],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A₁]⟩
  have hA₂ : A₂ ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A₂],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A₂]⟩
  have htv₁ : tvDist (A₁ 0) (A₁ 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A₁]
  have hdob₁ : dobrushinCoeff A₁ = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA₁) (htv₁ ▸ tvDist_row_le_dobrushinCoeff hA₁ 0 1)
  have hex₁ : HasExactResidualBound A₁ := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 1, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htv₁, hdob₁]
    · rw [isMutuallySelfDominant_iff]; norm_num [A₁]
  have htv₂ : tvDist (A₂ 0) (A₂ 2) = 1 / 2 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A₂]
  have hdob₂ : dobrushinCoeff A₂ = 1 / 2 := by
    refine le_antisymm ?_ (htv₂ ▸ tvDist_row_le_dobrushinCoeff hA₂ 0 2)
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hA₂]
    intro i j; rw [tvDist_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [A₂]
  have hex₂ : HasExactResidualBound A₂ := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 2, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htv₂, hdob₂]
    · rw [isMutuallySelfDominant_iff]; norm_num [A₂]
  let layers : List (Matrix (Fin 3) (Fin 3) ℝ) := [A₁, A₂]
  have hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ (Fin 3) := fun A hA ↦ by
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hA₁
    · rcases List.mem_singleton.mp hA with rfl; exact hA₂
  have hex : ∀ A ∈ layers, HasExactResidualBound A := fun A hA ↦ by
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hex₁
    · rcases List.mem_singleton.mp hA with rfl; exact hex₂
  have hroll : attentionRollout layers (1 / 2) =
      residualFactor A₂ (1 / 2) * residualFactor A₁ (1 / 2) := by
    simp [layers]
  have hroll_stoch : attentionRollout layers (1 / 2) ∈ rowStochastic ℝ (Fin 3) :=
    attentionRollout_mem_rowStochastic hl ⟨by norm_num, by norm_num⟩
  have hdob_roll : dobrushinCoeff (attentionRollout layers (1 / 2)) ≤ 1 / 2 := by
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hroll_stoch]
    intro i j
    rw [hroll, tvDist_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, residualFactor_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A₁, A₂]
  refine ⟨layers, rfl, hl, hex, ?_⟩
  have hprod : (1 / 2 : ℝ) ^ layers.length * (layers.map fun A ↦ 1 + dobrushinCoeff A).prod =
      3 / 4 := by
    simp [layers, hdob₁, hdob₂]; norm_num
  linarith

end Papers.arxiv_2610_05558
