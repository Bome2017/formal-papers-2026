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

public import Papers.arxiv_2610_05558.Exactness

/-!
# Sink-and-Self Model, Dataset-Averaged Rollout, Matrix Averaging, and Column Dominance

Formalization of the sink-and-self model of Section 3 (lines 412–429), the multi-head exactness
note of Section 2 (M2) (lines 233–235), the per-input / dataset-averaged rollout certificate of
Section 4.1, and the matrix-averaging and column-dominance results of
Section 4.2 of Przemysław Rola, *"An equality condition for the
Dobrushin bound on attention rollout and how often it holds in trained transformers"*
(`arXiv:2610.05558v1`):

1. **Sink-and-self attention matrix model** (`sinkSelfMatrix`): convex decomposition
   `(1 - a - b) U + a e_s + b I`, stochasticity, Dobrushin upper bound
   `(1 - a - b) κ(U) + b`, and witnesses showing both satisfaction and failure of
   `HasExactResidualBound` when `a, b ∈ (0, 1 / 2]`.
2. **Dataset-averaged rollout certificate** (Section 4.1): bounds on
   `dobrushinCoeff (datasetAvg (fun x ↦ attentionRollout (layers x) (1 / 2)))` in terms of
   average rollout coefficients and average per-input layerwise certificates `B(x)`, both for
   general row-stochastic layers and head-averaged layers `(heads x).map headAvgAttention`,
   together with the full head-convexity bound via
   `prod_one_add_dobrushinCoeff_headAvgAttention_le` and
   `dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le_heads`.
3. **Non-preservation of exactness under averaging and coefficient reduction** (Section 2 (M2) and
   Section 4.2): witnesses showing convex / dataset averaging can destroy or create
   `HasExactResidualBound`, `headAvgAttention` can be exact while every individual head fails, and
   averaging can strictly reduce `dobrushinCoeff`.
4. **Column diagonal dominance** (Section 4.2, lines 682–696): `IsColumnDiagDominant` implies
   `HasExactResidualBound` and residual exactness, yet is strictly stronger (`Fin 3` witness and
   `Fin 4` witness failing column dominance in every column).

## Main declarations

* `Papers.arxiv_2610_05558.sinkSelfMatrix`,
  `Papers.arxiv_2610_05558.sinkSelfMatrix_eq_convex_comb`,
  `Papers.arxiv_2610_05558.sinkSelfMatrix_mem_rowStochastic`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_sinkSelfMatrix_le`,
  `Papers.arxiv_2610_05558.exists_sinkSelfMatrix_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.exists_sinkSelfMatrix_not_hasExactResidualBound`
* `Papers.arxiv_2610_05558.dobrushinCoeff_datasetAvg_attentionRollout_half_le`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le`,
  `Papers.arxiv_2610_05558.prod_one_add_dobrushinCoeff_headAvgAttention_le`,
  `Papers.arxiv_2610_05558.dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le_heads`
* `Papers.arxiv_2610_05558.exists_avg_destroys_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.exists_datasetAvg_destroys_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.exists_avg_creates_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.exists_datasetAvg_creates_hasExactResidualBound`,
  `Papers.arxiv_2610_05558.exists_headAvgAttention_hasExactResidualBound_forall_heads_not`,
  `Papers.arxiv_2610_05558.exists_datasetAvg_dobrushinCoeff_strictly_lt`
* `Papers.arxiv_2610_05558.IsColumnDiagDominant`,
  `Papers.arxiv_2610_05558.IsColumnDiagDominant.isMutuallySelfDominant`,
  `Papers.arxiv_2610_05558.IsColumnDiagDominant.hasExactResidualBound`,
  `Papers.arxiv_2610_05558.IsColumnDiagDominant.dobrushinCoeff_residualFactor_eq`,
  `Papers.arxiv_2610_05558.exists_hasExactResidualBound_not_isColumnDiagDominant`,
  `Papers.arxiv_2610_05558.exists_hasExactResidualBound_forall_col_not_diagDominant`,
  `Papers.arxiv_2610_05558.exists_isColumnDiagDominant_fin2_witness`

## Source correspondence

`tau_residual.tex`:
* Section 3, sink-and-self model (lines 412–429): `sinkSelfMatrix`,
  `sinkSelfMatrix_eq_convex_comb`, `sinkSelfMatrix_mem_rowStochastic`,
  `dobrushinCoeff_sinkSelfMatrix_le`, `exists_sinkSelfMatrix_hasExactResidualBound`,
  `exists_sinkSelfMatrix_not_hasExactResidualBound`.
* `\label{sec:perinput}` (Section 4.1, lines 440–448 and 609–631; together with Section 2 (M2),
  lines 232–233): `dobrushinCoeff_datasetAvg_attentionRollout_half_le`,
  `dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le`,
  `prod_one_add_dobrushinCoeff_headAvgAttention_le`,
  `dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le_heads`.
* Section 2 (M2) (lines 233–235) and `\label{sec:averaged}` (Section 4.2, lines 662–674):
  `exists_avg_destroys_hasExactResidualBound`, `exists_datasetAvg_destroys_hasExactResidualBound`,
  `exists_avg_creates_hasExactResidualBound`, `exists_datasetAvg_creates_hasExactResidualBound`,
  `exists_headAvgAttention_hasExactResidualBound_forall_heads_not`,
  `exists_datasetAvg_dobrushinCoeff_strictly_lt`.
* `\label{sec:averaged}` (Section 4.2, lines 682–696): `IsColumnDiagDominant`,
  `IsColumnDiagDominant.isMutuallySelfDominant`, `IsColumnDiagDominant.hasExactResidualBound`,
  `IsColumnDiagDominant.dobrushinCoeff_residualFactor_eq`,
  `exists_hasExactResidualBound_not_isColumnDiagDominant`,
  `exists_hasExactResidualBound_forall_col_not_diagDominant`,
  `exists_isColumnDiagDominant_fin2_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_05558

open Matrix

/-! ### 1. Sink-and-self attention matrix model (Section 3, lines 412–429) -/

/-- The sink-and-self matrix constructed from a base matrix `U : Matrix ι ι ℝ`, a distinguished
sink index `s : ι`, and scalar weights `a, b : ℝ`: its `(i, k)` entry is
`(1 - a - b) * U i k + a * (if k = s then 1 else 0) + b * (if i = k then 1 else 0)`. -/
def sinkSelfMatrix {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℝ) (s : ι) (a b : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i k ↦
    (1 - a - b) * U i k + a * (if k = s then 1 else 0) + b * (if i = k then 1 else 0)

/-- Definitional equation for `Papers.arxiv_2610_05558.sinkSelfMatrix`. -/
theorem sinkSelfMatrix_def {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℝ) (s : ι) (a b : ℝ) :
    sinkSelfMatrix U s a b = Matrix.of fun i k ↦
      (1 - a - b) * U i k + a * (if k = s then 1 else 0) + b * (if i = k then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.sinkSelfMatrix`. -/
@[simp, grind =]
theorem sinkSelfMatrix_apply {ι : Type*} [DecidableEq ι]
    (U : Matrix ι ι ℝ) (s : ι) (a b : ℝ) (i k : ι) :
    sinkSelfMatrix U s a b i k =
      (1 - a - b) * U i k + a * (if k = s then 1 else 0) + b * (if i = k then 1 else 0) := by
  rfl

/-- Affine combination decomposition of `sinkSelfMatrix U s a b` into `U`, the rank-one matrix
supported on column `s`, and the identity matrix `1`, with scalar coefficients `1 - a - b`, `a`,
and `b`. -/
theorem sinkSelfMatrix_eq_convex_comb {ι : Type*} [DecidableEq ι]
    (U : Matrix ι ι ℝ) (s : ι) (a b : ℝ) :
    sinkSelfMatrix U s a b =
      (1 - a - b) • U + a • Matrix.of (fun _ k ↦ if k = s then (1 : ℝ) else 0) +
        b • (1 : Matrix ι ι ℝ) := by
  ext i k
  simp [sinkSelfMatrix_apply, Matrix.one_apply]

/-- For a finite token space `ι`, row-stochastic matrix `U ∈ rowStochastic ℝ ι`, sink index
`s : ι`, and weights `a, b : ℝ` satisfying `0 ≤ a`, `0 ≤ b`, and `a + b ≤ 1`,
`sinkSelfMatrix U s a b` is row-stochastic. -/
theorem sinkSelfMatrix_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ rowStochastic ℝ ι) (s : ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    sinkSelfMatrix U s a b ∈ rowStochastic ℝ ι := by
  have h1ab : 0 ≤ 1 - a - b := by linarith
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [sinkSelfMatrix_apply]
    have hUik := nonneg_of_mem_rowStochastic hU (i := i) (j := k)
    split_ifs <;> nlinarith
  · simp only [sinkSelfMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_row_of_mem_rowStochastic hU i, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring

/-- Dobrushin upper bound for `sinkSelfMatrix U s a b`: on a nonempty finite token space `ι`,
for row-stochastic `U`, sink index `s : ι`, and weights `0 ≤ a`, `0 ≤ b` with `a + b ≤ 1`, the
rank-one sink term drops out and
`dobrushinCoeff (sinkSelfMatrix U s a b) ≤ (1 - a - b) * dobrushinCoeff U + b`. -/
theorem dobrushinCoeff_sinkSelfMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ rowStochastic ℝ ι) (s : ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    dobrushinCoeff (sinkSelfMatrix U s a b) ≤ (1 - a - b) * dobrushinCoeff U + b := by
  let S : Matrix ι ι ℝ := Matrix.of fun _ k ↦ if k = s then (1 : ℝ) else 0
  have hS : S ∈ rowStochastic ℝ ι := mem_rowStochastic_iff_sum.mpr
    ⟨fun _ k ↦ by dsimp [S]; split_ifs <;> norm_num,
     fun _ ↦ by dsimp [S]; simp [Finset.sum_ite_eq']⟩
  have hS_dob : dobrushinCoeff S = 0 :=
    (dobrushinCoeff_eq_zero_iff_rows_eq hS).mpr fun _ _ ↦ rfl
  let w : Fin 3 → ℝ := ![1 - a - b, a, b]
  let Ms : Fin 3 → Matrix ι ι ℝ := ![U, S, (1 : Matrix ι ι ℝ)]
  have hw : ∀ m ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w m := fun m _ ↦ by
    fin_cases m <;> dsimp [w] <;> linarith
  have hsum : ∑ m : Fin 3, w m = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w]; ring
  have hMs : ∀ m ∈ (Finset.univ : Finset (Fin 3)), Ms m ∈ rowStochastic ℝ ι := fun m _ ↦ by
    fin_cases m <;> dsimp [Ms]
    · exact hU
    · exact hS
    · exact Submonoid.one_mem _
  have hcomb : sinkSelfMatrix U s a b = ∑ m : Fin 3, w m • Ms m := by
    rw [sinkSelfMatrix_eq_convex_comb, Fin.sum_univ_three]
    simp [w, Ms, S]
  rw [hcomb]
  refine (dobrushinCoeff_sum_smul_le hw hsum hMs).trans ?_
  rw [Fin.sum_univ_three]
  dsimp [w, Ms]
  have h1_le : dobrushinCoeff (1 : Matrix ι ι ℝ) ≤ 1 := dobrushinCoeff_le_one (Submonoid.one_mem _)
  rw [hS_dob, mul_zero, add_zero]
  exact add_le_add le_rfl (mul_le_of_le_one_right hb h1_le)

/-- Existence of an exact sink-and-self matrix on `Fin 2`: there exist a row-stochastic matrix
`U` on `Fin 2`, a sink index `s : Fin 2`, and weights `a, b ∈ (0, 1 / 2]` such that
`sinkSelfMatrix U s a b` satisfies `HasExactResidualBound`. -/
theorem exists_sinkSelfMatrix_hasExactResidualBound :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2) (a b : ℝ),
      U ∈ rowStochastic ℝ (Fin 2) ∧
      0 < a ∧ a ≤ 1 / 2 ∧ 0 < b ∧ b ≤ 1 / 2 ∧
      HasExactResidualBound (sinkSelfMatrix U s a b) := by
  let M := sinkSelfMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 / 4) (1 / 4)
  have hM : M ∈ rowStochastic ℝ (Fin 2) :=
    sinkSelfMatrix_mem_rowStochastic (Submonoid.one_mem _) 0
      (by norm_num) (by norm_num) (by norm_num)
  have htv : tvDist (M 0) (M 1) = 3 / 4 := by
    rw [tvDist_apply, Fin.sum_univ_two]
    norm_num [M, sinkSelfMatrix_apply, Matrix.one_apply]
  have hdob : dobrushinCoeff M = 3 / 4 := by
    refine le_antisymm ?_ (htv ▸ tvDist_row_le_dobrushinCoeff hM 0 1)
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hM]
    intro i j; rw [tvDist_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [M, sinkSelfMatrix_apply, Matrix.one_apply]
  refine ⟨1, 0, 1 / 4, 1 / 4, Submonoid.one_mem _, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  rw [hasExactResidualBound_iff]; refine ⟨0, 1, ?_, ?_⟩
  · rw [attainsDobrushin_iff, htv, hdob]
  · rw [isMutuallySelfDominant_iff]; norm_num [M, sinkSelfMatrix_apply, Matrix.one_apply]

/-- Existence of a non-exact sink-and-self matrix on `Fin 2`: there exist a row-stochastic
matrix `U` on `Fin 2`, a sink index `s : Fin 2`, and weights `a, b ∈ (0, 1 / 2]` such that
`sinkSelfMatrix U s a b` fails `HasExactResidualBound`. -/
theorem exists_sinkSelfMatrix_not_hasExactResidualBound :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2) (a b : ℝ),
      U ∈ rowStochastic ℝ (Fin 2) ∧
      0 < a ∧ a ≤ 1 / 2 ∧ 0 < b ∧ b ≤ 1 / 2 ∧
      ¬ HasExactResidualBound (sinkSelfMatrix U s a b) := by
  let M := sinkSelfMatrix swapMatrixFinTwo 0 (1 / 4) (1 / 4)
  have hM : M ∈ rowStochastic ℝ (Fin 2) :=
    sinkSelfMatrix_mem_rowStochastic swapMatrixFinTwo_mem_rowStochastic 0
      (by norm_num) (by norm_num) (by norm_num)
  have htv : tvDist (M 0) (M 1) = 1 / 4 := by
    rw [tvDist_apply, Fin.sum_univ_two]
    norm_num [M, sinkSelfMatrix_apply, swapMatrixFinTwo_apply]
  have hdob : dobrushinCoeff M = 1 / 4 := by
    refine le_antisymm ?_ (htv ▸ tvDist_row_le_dobrushinCoeff hM 0 1)
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hM]
    intro i j; rw [tvDist_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [M, sinkSelfMatrix_apply, swapMatrixFinTwo_apply]
  refine ⟨swapMatrixFinTwo, 0, 1 / 4, 1 / 4, swapMatrixFinTwo_mem_rowStochastic,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hasExactResidualBound_iff]; rintro ⟨i, j, hatt, hdom⟩
  rw [attainsDobrushin_iff, hdob, tvDist_apply, Fin.sum_univ_two] at hatt
  rw [isMutuallySelfDominant_iff] at hdom
  fin_cases i <;> fin_cases j <;> revert hatt hdom <;>
    norm_num [M, sinkSelfMatrix_apply, swapMatrixFinTwo_apply]

/-! ### 2. Dataset-averaged rollout certificate (Section 4.1) -/

/-- Dataset-averaged rollout certificate at residual weight `1 / 2`: for nonempty finite types
`ι` and `χ` and a family `layers : χ → List (Matrix ι ι ℝ)` of lists of row-stochastic matrices,
`dobrushinCoeff (datasetAvg (fun x ↦ attentionRollout (layers x) (1 / 2)))` is bounded above by
`(Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, dobrushinCoeff (attentionRollout (layers x) (1 / 2))`, which
in turn is bounded above by
`(Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, (1 / 2 : ℝ) ^ (layers x).length *`
`((layers x).map fun A ↦ 1 + dobrushinCoeff A).prod`. -/
theorem dobrushinCoeff_datasetAvg_attentionRollout_half_le
    {ι χ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype χ] [Nonempty χ]
    {layers : χ → List (Matrix ι ι ℝ)}
    (hl : ∀ x : χ, ∀ A ∈ layers x, A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (datasetAvg (fun x : χ ↦ attentionRollout (layers x) (1 / 2))) ≤
      (Fintype.card χ : ℝ)⁻¹ *
        ∑ x : χ, dobrushinCoeff (attentionRollout (layers x) (1 / 2)) ∧
    (Fintype.card χ : ℝ)⁻¹ *
        ∑ x : χ, dobrushinCoeff (attentionRollout (layers x) (1 / 2)) ≤
      (Fintype.card χ : ℝ)⁻¹ *
        ∑ x : χ, (1 / 2 : ℝ) ^ (layers x).length *
          ((layers x).map fun A ↦ 1 + dobrushinCoeff A).prod := by
  refine ⟨dobrushinCoeff_datasetAvg_le fun x ↦
    attentionRollout_mem_rowStochastic (hl x) ⟨by norm_num, by norm_num⟩, ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ dobrushinCoeff_attentionRollout_half_le (hl x))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Dataset-averaged rollout certificate for head-averaged layers at residual weight `1 / 2`:
for nonempty finite types `ι`, `η`, `χ` and per-input layer lists
`heads : χ → List (η → Matrix ι ι ℝ)` of row-stochastic matrices, setting
`layers x = (heads x).map headAvgAttention`,
`dobrushinCoeff (datasetAvg (fun x ↦ attentionRollout (layers x) (1 / 2)))` is bounded above by
`(Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, (1 / 2 : ℝ) ^ (layers x).length *`
`((layers x).map fun A ↦ 1 + dobrushinCoeff A).prod`. -/
theorem dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le
    {ι η χ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype η] [Nonempty η] [Fintype χ] [Nonempty χ]
    {heads : χ → List (η → Matrix ι ι ℝ)}
    (hheads : ∀ x : χ, ∀ hs ∈ heads x, ∀ h : η, hs h ∈ rowStochastic ℝ ι) :
    let layers : χ → List (Matrix ι ι ℝ) := fun x ↦ (heads x).map headAvgAttention
    dobrushinCoeff (datasetAvg (fun x : χ ↦ attentionRollout (layers x) (1 / 2))) ≤
      (Fintype.card χ : ℝ)⁻¹ *
        ∑ x : χ, (1 / 2 : ℝ) ^ (layers x).length *
          ((layers x).map fun A ↦ 1 + dobrushinCoeff A).prod := by
  intro layers
  have hl : ∀ x : χ, ∀ A ∈ layers x, A ∈ rowStochastic ℝ ι := by
    intro x A hA
    rcases List.mem_map.mp hA with ⟨hs, hhs, rfl⟩
    exact headAvgAttention_mem_rowStochastic (hheads x hs hhs)
  have h := dobrushinCoeff_datasetAvg_attentionRollout_half_le hl
  exact h.1.trans h.2

/-- Head-convexity product bound for per-layer head averages: for nonempty finite types `ι` and
`η` and a list `heads : List (η → Matrix ι ι ℝ)` of row-stochastic multi-head families,
`((heads.map headAvgAttention).map fun A ↦ 1 + dobrushinCoeff A).prod` is bounded above by
`(heads.map fun hs ↦ 1 + (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (hs h)).prod`. -/
theorem prod_one_add_dobrushinCoeff_headAvgAttention_le
    {ι η : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype η] [Nonempty η]
    {heads : List (η → Matrix ι ι ℝ)}
    (hheads : ∀ hs ∈ heads, ∀ h : η, hs h ∈ rowStochastic ℝ ι) :
    ((heads.map headAvgAttention).map fun A ↦ 1 + dobrushinCoeff A).prod ≤
      (heads.map fun hs ↦
        1 + (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (hs h)).prod := by
  induction heads with
  | nil => simp
  | cons hs rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhs : ∀ h : η, hs h ∈ rowStochastic ℝ ι := hheads hs List.mem_cons_self
    have hrest : ∀ gs ∈ rest, ∀ h : η, gs h ∈ rowStochastic ℝ ι :=
      fun gs hgs ↦ hheads gs (List.mem_cons_of_mem hs hgs)
    have hhead : 1 + dobrushinCoeff (headAvgAttention hs) ≤
        1 + (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (hs h) :=
      add_le_add le_rfl (dobrushinCoeff_headAvgAttention_le hhs)
    have hhead_nonneg : 0 ≤ 1 + dobrushinCoeff (headAvgAttention hs) :=
      add_nonneg zero_le_one (dobrushinCoeff_nonneg (headAvgAttention_mem_rowStochastic hhs))
    have hrest_nonneg : 0 ≤ ((rest.map headAvgAttention).map fun A ↦ 1 + dobrushinCoeff A).prod :=
      List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨A, hA, rfl⟩
        rcases List.mem_map.mp hA with ⟨gs, hgs, rfl⟩
        exact add_nonneg zero_le_one
          (dobrushinCoeff_nonneg (headAvgAttention_mem_rowStochastic (hrest gs hgs)))
    exact mul_le_mul hhead (ih hrest) hrest_nonneg (hhead_nonneg.trans hhead)

/-- Full head-convexity dataset-averaged rollout certificate at residual weight `1 / 2`: for
nonempty finite types `ι`, `η`, `χ` and per-input layer lists
`heads : χ → List (η → Matrix ι ι ℝ)` of row-stochastic matrices, combining the head-averaged
rollout bound with convexity of `dobrushinCoeff` across heads bounds
`dobrushinCoeff (datasetAvg (fun x ↦ attentionRollout ((heads x).map headAvgAttention) (1 / 2)))`
above by
`(Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, (1 / 2 : ℝ) ^ (heads x).length *`
`((heads x).map fun hs ↦ 1 + (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (hs h)).prod`. -/
theorem dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le_heads
    {ι η χ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype η] [Nonempty η] [Fintype χ] [Nonempty χ]
    {heads : χ → List (η → Matrix ι ι ℝ)}
    (hheads : ∀ x : χ, ∀ hs ∈ heads x, ∀ h : η, hs h ∈ rowStochastic ℝ ι) :
    dobrushinCoeff
        (datasetAvg (fun x : χ ↦ attentionRollout ((heads x).map headAvgAttention) (1 / 2))) ≤
      (Fintype.card χ : ℝ)⁻¹ *
        ∑ x : χ, (1 / 2 : ℝ) ^ (heads x).length *
          ((heads x).map fun hs ↦
            1 + (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (hs h)).prod := by
  calc
    dobrushinCoeff
        (datasetAvg (fun x : χ ↦ attentionRollout ((heads x).map headAvgAttention) (1 / 2)))
    _ ≤ (Fintype.card χ : ℝ)⁻¹ *
          ∑ x : χ, (1 / 2 : ℝ) ^ ((heads x).map headAvgAttention).length *
            (((heads x).map headAvgAttention).map fun A ↦ 1 + dobrushinCoeff A).prod :=
        dobrushinCoeff_datasetAvg_headAvg_attentionRollout_half_le hheads
    _ ≤ (Fintype.card χ : ℝ)⁻¹ *
          ∑ x : χ, (1 / 2 : ℝ) ^ (heads x).length *
            ((heads x).map fun hs ↦
              1 + (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (hs h)).prod := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [List.length_map]
        exact mul_le_mul_of_nonneg_left
          (prod_one_add_dobrushinCoeff_headAvgAttention_le (hheads x))
          (pow_nonneg (by norm_num) _)

/-! ### 3. Matrix averaging vs. exactness and coefficient reduction (M2 & Section 4.2) -/

/-- Matrix averaging can destroy exactness: there exist row-stochastic matrices `A₁, A₂` on
`Fin 3` such that both `HasExactResidualBound A₁` and `HasExactResidualBound A₂` hold, yet their
midpoint `(1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂` fails `HasExactResidualBound`. -/
theorem exists_avg_destroys_hasExactResidualBound :
    ∃ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ,
      A₁ ∈ rowStochastic ℝ (Fin 3) ∧ A₂ ∈ rowStochastic ℝ (Fin 3) ∧
      HasExactResidualBound A₁ ∧ HasExactResidualBound A₂ ∧
      ¬ HasExactResidualBound ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0)
    else (if k = 1 then 1 else 0)
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 else 0)
    else if i = 1 then (if k = 1 then 1 / 2 else if k = 2 then 1 / 2 else 0)
    else (if k = 1 then 1 else 0)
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
  have htv₂ : tvDist (A₂ 0) (A₂ 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A₂]
  have hdob₂ : dobrushinCoeff A₂ = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA₂) (htv₂ ▸ tvDist_row_le_dobrushinCoeff hA₂ 0 1)
  have hex₂ : HasExactResidualBound A₂ := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 1, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htv₂, hdob₂]
    · rw [isMutuallySelfDominant_iff]; norm_num [A₂]
  let M : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂
  have hM : M ∈ rowStochastic ℝ (Fin 3) :=
    convex_rowStochastic hA₁ hA₂ (by norm_num) (by norm_num) (by norm_num)
  have htvM02 : tvDist (M 0) (M 2) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [M, A₁, A₂]
  have hdobM : dobrushinCoeff M = 1 :=
    le_antisymm (dobrushinCoeff_le_one hM) (htvM02 ▸ tvDist_row_le_dobrushinCoeff hM 0 2)
  have hnotM : ¬ HasExactResidualBound M := by
    rw [hasExactResidualBound_iff]; rintro ⟨i, j, hatt, hdom⟩
    rw [attainsDobrushin_iff, hdobM, tvDist_apply, Fin.sum_univ_three] at hatt
    rw [isMutuallySelfDominant_iff] at hdom
    fin_cases i <;> fin_cases j <;> revert hatt hdom <;> norm_num [M, A₁, A₂]
  exact ⟨A₁, A₂, hA₁, hA₂, hex₁, hex₂, hnotM⟩

/-- Dataset-averaging form of exactness destruction: there exists a family
`M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` of row-stochastic matrices such that every `M x` satisfies
`HasExactResidualBound` while `datasetAvg M` fails `HasExactResidualBound`. -/
theorem exists_datasetAvg_destroys_hasExactResidualBound :
    ∃ M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ x, M x ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ x, HasExactResidualBound (M x)) ∧
      ¬ HasExactResidualBound (datasetAvg M) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hex₁, hex₂, hnot⟩ := exists_avg_destroys_hasExactResidualBound
  let M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ if x = 0 then A₁ else A₂
  have havg : datasetAvg M = (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂ := by
    ext i k
    rw [datasetAvg_apply, Fin.sum_univ_two]
    simp [M]
    ring
  refine ⟨M, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · fin_cases x <;> assumption
  · fin_cases x <;> assumption
  · rwa [havg]

/-- Matrix averaging can create exactness: there exist row-stochastic matrices `B₁, B₂` on
`Fin 3` such that both `B₁` and `B₂` fail `HasExactResidualBound`, yet their midpoint
`(1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂` satisfies `HasExactResidualBound`. -/
theorem exists_avg_creates_hasExactResidualBound :
    ∃ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ,
      B₁ ∈ rowStochastic ℝ (Fin 3) ∧ B₂ ∈ rowStochastic ℝ (Fin 3) ∧
      ¬ HasExactResidualBound B₁ ∧ ¬ HasExactResidualBound B₂ ∧
      HasExactResidualBound ((1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂) := by
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 2 then 1 else 0)
    else if i = 1 then (if k = 0 then 1 / 4 else if k = 1 then 3 / 4 else 0)
    else (if k = 1 then 1 / 2 else if k = 2 then 1 / 2 else 0)
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 3 / 4 else if k = 1 then 1 / 4 else 0)
    else if i = 1 then (if k = 2 then 1 else 0)
    else (if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0)
  have hB₁ : B₁ ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [B₁],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [B₁]⟩
  have hB₂ : B₂ ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [B₂],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [B₂]⟩
  have htv₁ : tvDist (B₁ 0) (B₁ 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [B₁]
  have hdob₁ : dobrushinCoeff B₁ = 1 :=
    le_antisymm (dobrushinCoeff_le_one hB₁) (htv₁ ▸ tvDist_row_le_dobrushinCoeff hB₁ 0 1)
  have hnot₁ : ¬ HasExactResidualBound B₁ := by
    rw [hasExactResidualBound_iff]; rintro ⟨i, j, hatt, hdom⟩
    rw [attainsDobrushin_iff, hdob₁, tvDist_apply, Fin.sum_univ_three] at hatt
    rw [isMutuallySelfDominant_iff] at hdom
    fin_cases i <;> fin_cases j <;> revert hatt hdom <;> norm_num [B₁]
  have htv₂ : tvDist (B₂ 0) (B₂ 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [B₂]
  have hdob₂ : dobrushinCoeff B₂ = 1 :=
    le_antisymm (dobrushinCoeff_le_one hB₂) (htv₂ ▸ tvDist_row_le_dobrushinCoeff hB₂ 0 1)
  have hnot₂ : ¬ HasExactResidualBound B₂ := by
    rw [hasExactResidualBound_iff]; rintro ⟨i, j, hatt, hdom⟩
    rw [attainsDobrushin_iff, hdob₂, tvDist_apply, Fin.sum_univ_three] at hatt
    rw [isMutuallySelfDominant_iff] at hdom
    fin_cases i <;> fin_cases j <;> revert hatt hdom <;> norm_num [B₂]
  let M : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂
  have hM : M ∈ rowStochastic ℝ (Fin 3) :=
    convex_rowStochastic hB₁ hB₂ (by norm_num) (by norm_num) (by norm_num)
  have htvM01 : tvDist (M 0) (M 1) = 1 / 4 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [M, B₁, B₂]
  have hdobM : dobrushinCoeff M = 1 / 4 := by
    refine le_antisymm ?_ (htvM01 ▸ tvDist_row_le_dobrushinCoeff hM 0 1)
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hM]
    intro i j; rw [tvDist_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [M, B₁, B₂]
  have hexM : HasExactResidualBound M := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 1, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htvM01, hdobM]
    · rw [isMutuallySelfDominant_iff]; norm_num [M, B₁, B₂]
  exact ⟨B₁, B₂, hB₁, hB₂, hnot₁, hnot₂, hexM⟩

/-- Dataset-averaging form of exactness creation: there exists a family
`M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` of row-stochastic matrices such that every `M x` fails
`HasExactResidualBound` while `datasetAvg M` satisfies `HasExactResidualBound`. -/
theorem exists_datasetAvg_creates_hasExactResidualBound :
    ∃ M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ x, M x ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ x, ¬ HasExactResidualBound (M x)) ∧
      HasExactResidualBound (datasetAvg M) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hnot₁, hnot₂, hex⟩ := exists_avg_creates_hasExactResidualBound
  let M : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ if x = 0 then B₁ else B₂
  have havg : datasetAvg M = (1 / 2 : ℝ) • B₁ + (1 / 2 : ℝ) • B₂ := by
    ext i k
    rw [datasetAvg_apply, Fin.sum_univ_two]
    simp [M]
    ring
  refine ⟨M, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · fin_cases x <;> assumption
  · fin_cases x <;> assumption
  · rwa [havg]

/-- Multi-head averaging can create exactness: there exists a family
`A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` of row-stochastic matrices such that every individual head
`A h` fails `HasExactResidualBound` while the head average `headAvgAttention A` satisfies
`HasExactResidualBound`. -/
theorem exists_headAvgAttention_hasExactResidualBound_forall_heads_not :
    ∃ A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ h, A h ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ h, ¬ HasExactResidualBound (A h)) ∧
      HasExactResidualBound (headAvgAttention A) := by
  obtain ⟨A, hA, hnot, hex⟩ := exists_datasetAvg_creates_hasExactResidualBound
  refine ⟨A, hA, hnot, ?_⟩
  rwa [headAvgAttention_def, ← datasetAvg_def]

/-- Matrix averaging can strictly lower the Dobrushin coefficient: there exists a family
`M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` of row-stochastic matrices such that
`dobrushinCoeff (datasetAvg M) < (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ x : Fin 2, dobrushinCoeff (M x)`.
-/
theorem exists_datasetAvg_dobrushinCoeff_strictly_lt :
    ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ x, M x ∈ rowStochastic ℝ (Fin 2)) ∧
      dobrushinCoeff (datasetAvg M) <
        (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ x : Fin 2, dobrushinCoeff (M x) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    if x = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else swapMatrixFinTwo
  have hM : ∀ x, M x ∈ rowStochastic ℝ (Fin 2) := fun x ↦ by
    fin_cases x
    · exact Submonoid.one_mem _
    · exact swapMatrixFinTwo_mem_rowStochastic
  have hM0 : M 0 = 1 := by simp [M]
  have hM1 : M 1 = swapMatrixFinTwo := by simp [M]
  have havg : datasetAvg M = residualFactor swapMatrixFinTwo (1 / 2) := by
    ext i k
    rw [datasetAvg_apply, Fin.sum_univ_two, hM0, hM1, Fintype.card_fin, residualFactor_apply,
      Matrix.one_apply, swapMatrixFinTwo_apply]
    split_ifs <;> norm_num
  refine ⟨M, hM, ?_⟩
  rw [havg, dobrushinCoeff_residualFactor_swapMatrixFinTwo_half, Fin.sum_univ_two, hM0, hM1,
    Fintype.card_fin, dobrushinCoeff_one, dobrushinCoeff_swapMatrixFinTwo]
  norm_num

/-! ### 4. Column diagonal dominance (Section 4.2, lines 682–696) -/

/-- A real matrix `A : Matrix ι ι ℝ` is column-diagonally dominant (`IsColumnDiagDominant A`) if
every diagonal entry is at least every entry in its column (`A k i ≤ A i i` for all `i, k : ι`).
-/
def IsColumnDiagDominant {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∀ i k : ι, A k i ≤ A i i

/-- Definitional equation for `Papers.arxiv_2610_05558.IsColumnDiagDominant`. -/
theorem isColumnDiagDominant_def {ι : Type*} (A : Matrix ι ι ℝ) :
    IsColumnDiagDominant A = ∀ i k : ι, A k i ≤ A i i := by
  rfl

/-- Characterization of `Papers.arxiv_2610_05558.IsColumnDiagDominant`. -/
@[simp, grind =]
theorem isColumnDiagDominant_iff {ι : Type*} (A : Matrix ι ι ℝ) :
    IsColumnDiagDominant A ↔ ∀ i k : ι, A k i ≤ A i i := by
  exact Iff.rfl

/-- Under `IsColumnDiagDominant A`, every pair `(i, j)` is mutually self-dominant. -/
theorem IsColumnDiagDominant.isMutuallySelfDominant {ι : Type*} {A : Matrix ι ι ℝ}
    (hcol : IsColumnDiagDominant A) (i j : ι) :
    IsMutuallySelfDominant A i j :=
  (isMutuallySelfDominant_iff A i j).mpr ⟨hcol i j, hcol j i⟩

/-- Sufficiency of column diagonal dominance: every column-diagonally dominant row-stochastic
matrix on a nonempty finite token space `ι` satisfies `HasExactResidualBound`. -/
theorem IsColumnDiagDominant.hasExactResidualBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    (hcol : IsColumnDiagDominant A) :
    HasExactResidualBound A := by
  obtain ⟨i, j, hatt⟩ := exists_attainsDobrushin hA
  exact (hasExactResidualBound_iff A).mpr ⟨i, j, hatt, hcol.isMutuallySelfDominant i j⟩

/-- For any column-diagonally dominant row-stochastic matrix `A` on a nontrivial finite token space
and `α ∈ [0, 1]`, `dobrushinCoeff (residualFactor A α) = (1 - α) + α * dobrushinCoeff A`. -/
theorem IsColumnDiagDominant.dobrushinCoeff_residualFactor_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    (hcol : IsColumnDiagDominant A) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dobrushinCoeff (residualFactor A α) = (1 - α) + α * dobrushinCoeff A := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · simp
    · exact (dobrushinCoeff_residualFactor_eq_iff_hasExactResidualBound hA ⟨hα0, hα1⟩).mpr
        (hcol.hasExactResidualBound hA)

/-- Non-necessity of column diagonal dominance: there exists a row-stochastic matrix on `Fin 3`
satisfying `HasExactResidualBound` that is not column-diagonally dominant. -/
theorem exists_hasExactResidualBound_not_isColumnDiagDominant :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ rowStochastic ℝ (Fin 3) ∧ HasExactResidualBound A ∧ ¬ IsColumnDiagDominant A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0)
    else (if k = 1 then 1 else 0)
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have htv : tvDist (A 0) (A 1) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdob : dobrushinCoeff A = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA) (htv ▸ tvDist_row_le_dobrushinCoeff hA 0 1)
  have hex : HasExactResidualBound A := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 1, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htv, hdob]
    · rw [isMutuallySelfDominant_iff]; norm_num [A]
  have hnot : ¬ IsColumnDiagDominant A := by
    rw [isColumnDiagDominant_iff]; intro hcol; have h20 := hcol 2 0; norm_num [A] at h20
  exact ⟨A, hA, hex, hnot⟩

/-- Exactness without column diagonal dominance in any column: there exists a row-stochastic
matrix `A` on `Fin 4` satisfying `HasExactResidualBound A` such that every column `i` contains an
entry `A k i` strictly exceeding the diagonal entry `A i i`. -/
theorem exists_hasExactResidualBound_forall_col_not_diagDominant :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A ∈ rowStochastic ℝ (Fin 4) ∧ HasExactResidualBound A ∧
      ∀ i : Fin 4, ∃ k : Fin 4, A i i < A k i := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 / 3 else if k = 2 then 2 / 3 else 0)
    else if i = 1 then (if k = 1 then 1 / 3 else if k = 3 then 2 / 3 else 0)
    else if i = 2 then (if k = 0 then 2 / 3 else if k = 3 then 1 / 3 else 0)
    else (if k = 1 then 2 / 3 else if k = 2 then 1 / 3 else 0)
  have hsum4 (f : Fin 4 → ℝ) : ∑ k : Fin 4, f k = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  have hA : A ∈ rowStochastic ℝ (Fin 4) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [hsum4] <;> norm_num [A]⟩
  have htv : tvDist (A 0) (A 1) = 1 := by rw [tvDist_apply, hsum4]; norm_num [A]
  have hdob : dobrushinCoeff A = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA) (htv ▸ tvDist_row_le_dobrushinCoeff hA 0 1)
  have hex : HasExactResidualBound A := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 1, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htv, hdob]
    · rw [isMutuallySelfDominant_iff]; norm_num [A]
  refine ⟨A, hA, hex, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨2, by norm_num [A]⟩
  · exact ⟨3, by norm_num [A]⟩
  · exact ⟨0, by norm_num [A]⟩
  · exact ⟨1, by norm_num [A]⟩

/-- Non-degenerate witness for `IsColumnDiagDominant`: there exists a strictly positive
row-stochastic matrix `F` on `Fin 2` that is column-diagonally dominant and satisfies
`dobrushinCoeff F = 1 / 2` (hence `0 < dobrushinCoeff F < 1`). -/
theorem exists_isColumnDiagDominant_fin2_witness :
    ∃ F : Matrix (Fin 2) (Fin 2) ℝ,
      F ∈ rowStochastic ℝ (Fin 2) ∧
      IsColumnDiagDominant F ∧
      dobrushinCoeff F = 1 / 2 := by
  let F : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
  have hw := Matrix.subdominant_eigenvalue_eq_dobrushinCoeff_fin_two_witness
  dsimp only at hw
  have hcol : IsColumnDiagDominant F := by
    rw [isColumnDiagDominant_iff]
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [F]
  exact ⟨F, hw.1, hcol, hw.2.2⟩

end Papers.arxiv_2610_05558
