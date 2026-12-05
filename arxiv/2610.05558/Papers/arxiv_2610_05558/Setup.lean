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

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpectral

/-!
# Transformer Attention Rollout, Dobrushin Contraction, and Content Subchains

Formalization of Sections 1 and 2 (and the attainment/self-dominance predicates of Section 3,
eq. (8)) of Przemysław Rola, *"An equality condition for the Dobrushin bound on attention rollout
and how often it holds in trained transformers"* (`arXiv:2610.05558v1`).

## Main declarations

* **Scaled dot-product softmax attention and multi-head block** (Section 1 Footnote 1, Section 2
  eq. (1)):
  * `Papers.arxiv_2610_05558.softmaxAttention`,
    `Papers.arxiv_2610_05558.softmaxAttention_def`,
    `Papers.arxiv_2610_05558.softmaxAttention_apply`
  * `Papers.arxiv_2610_05558.softmaxAttention_pos`,
    `Papers.arxiv_2610_05558.softmaxAttention_nonneg`,
    `Papers.arxiv_2610_05558.softmaxAttention_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.softmaxAttention_mulVec_one`
  * `Papers.arxiv_2610_05558.attentionHeadOutput`,
    `Papers.arxiv_2610_05558.concatHeads`,
    `Papers.arxiv_2610_05558.concatHeads_mul_outputProj`,
    `Papers.arxiv_2610_05558.multiHeadAttention_eq_sum`,
    `Papers.arxiv_2610_05558.mul_add_constRow_of_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.mul_add_constRow_mul_add_constRow_of_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.spanSeminorm_col_add_constRow`,
    `Papers.arxiv_2610_05558.spanSeminorm_col_mul_add_bias_of_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.multiHeadAttention_add_bias_eq`,
    `Papers.arxiv_2610_05558.spanSeminorm_col_multiHeadAttention_add_bias`,
    `Papers.arxiv_2610_05558.spanSeminorm_col_softmaxMultiHead_add_bias`
* **Head-averaged and dataset-averaged attention** (Section 2 (M2), Section 4.1):
  * `Papers.arxiv_2610_05558.headAvgAttention`,
    `Papers.arxiv_2610_05558.headAvgAttention_pos`,
    `Papers.arxiv_2610_05558.headAvgAttention_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.datasetAvg`,
    `Papers.arxiv_2610_05558.datasetAvg_mem_rowStochastic`
* **Residual skip-connection factor, swap matrix, and depth-ordered rollout** (Section 2 (M3),
  eq. (2); Section 3 Example 3):
  * `Papers.arxiv_2610_05558.residualFactor`,
    `Papers.arxiv_2610_05558.residualFactor_half`,
    `Papers.arxiv_2610_05558.residualFactor_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.swapMatrixFinTwo`,
    `Papers.arxiv_2610_05558.swapMatrixFinTwo_def`,
    `Papers.arxiv_2610_05558.swapMatrixFinTwo_apply`
  * `Papers.arxiv_2610_05558.attentionRollout`,
    `Papers.arxiv_2610_05558.attentionRollout_one`,
    `Papers.arxiv_2610_05558.attentionRollout_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.rolloutPropagate`,
    `Papers.arxiv_2610_05558.rolloutPropagate_eq_attentionRollout_mul`
* **Row total-variation distance, Dobrushin coefficient API, oscillation contraction,
  submultiplicativity, convexity, and spectral comparison** (Section 2, eqs. (3)–(4), Footnote 2,
  Footnote 3):
  * `Papers.arxiv_2610_05558.tvDist`,
    `Papers.arxiv_2610_05558.tvDist_def`,
    `Papers.arxiv_2610_05558.tvDist_apply`,
    `Papers.arxiv_2610_05558.tvDist_nonneg`,
    `Papers.arxiv_2610_05558.tvDist_self`,
    `Papers.arxiv_2610_05558.tvDist_comm`,
    `Papers.arxiv_2610_05558.tvDist_eq_zero_iff`,
    `Papers.arxiv_2610_05558.tvDist_row_eq_one_sub_sum_min`,
    `Papers.arxiv_2610_05558.tvDist_row_eq_sup'_set`,
    `Papers.arxiv_2610_05558.dobrushinCoeff_eq_sup'_tvDist`,
    `Papers.arxiv_2610_05558.tvDist_row_le_dobrushinCoeff`,
    `Papers.arxiv_2610_05558.dobrushinCoeff_le_iff_forall_tvDist_le`,
    `Papers.arxiv_2610_05558.exists_rankOne_rowStochastic_tvDist_le`,
    `Papers.arxiv_2610_05558.spanSeminorm_residualFactor_mulVec_le`,
    `Papers.arxiv_2610_05558.spanSeminorm_attentionRollout_mulVec_le`
  * `Papers.arxiv_2610_05558.dobrushinCoeff_mul_le`,
    `Papers.arxiv_2610_05558.dobrushinCoeff_foldr_mul_le`,
    `Papers.arxiv_2610_05558.dobrushinCoeff_attentionRollout_le_prod`,
    `Papers.arxiv_2610_05558.convexOn_dobrushinCoeff`,
    `Papers.arxiv_2610_05558.dobrushinCoeff_headAvgAttention_le`,
    `Papers.arxiv_2610_05558.dobrushinCoeff_datasetAvg_le`,
    `Papers.arxiv_2610_05558.one_le_dobrushinCoeff_of_two_le_rootMultiplicity`,
    `Papers.arxiv_2610_05558.norm_le_dobrushinCoeff_of_subdominant_root`,
    `Papers.arxiv_2610_05558.sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff`,
    `Papers.arxiv_2610_05558.one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm`
* **Attaining pairs, mutual self-dominance, and content-token subchain** (Section 2 (M4),
  Section 3 eq. (8)):
  * `Papers.arxiv_2610_05558.AttainsDobrushin`,
    `Papers.arxiv_2610_05558.IsMutuallySelfDominant`,
    `Papers.arxiv_2610_05558.HasExactResidualBound`
  * `Papers.arxiv_2610_05558.contentSubchain`,
    `Papers.arxiv_2610_05558.contentSubchain_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.contentSubchain_mem_rowStochastic_of_pos`,
    `Papers.arxiv_2610_05558.contentSubchain_softmaxAttention_mem_rowStochastic`,
    `Papers.arxiv_2610_05558.exists_contentSubchain_avg_ne_avg_contentSubchain`,
    `Papers.arxiv_2610_05558.exists_hasExactResidualBound_not_contentSubchain`,
    `Papers.arxiv_2610_05558.exists_contentSubchain_hasExactResidualBound_not_full`

## Source correspondence

`tau_residual.tex`:
* Section 1, Footnote 1 (lines 102–110): `attentionHeadOutput`, `concatHeads`,
  `concatHeads_mul_outputProj`, `multiHeadAttention_eq_sum`,
  `mul_add_constRow_of_mem_rowStochastic`,
  `mul_add_constRow_mul_add_constRow_of_mem_rowStochastic`,
  `spanSeminorm_col_add_constRow`,
  `spanSeminorm_col_mul_add_bias_of_mem_rowStochastic`,
  `multiHeadAttention_add_bias_eq`, `spanSeminorm_col_multiHeadAttention_add_bias`,
  `spanSeminorm_col_softmaxMultiHead_add_bias`.
* Section 2, eq. (1) (lines 144–152): `softmaxAttention`, `softmaxAttention_mem_rowStochastic`,
  `softmaxAttention_mulVec_one`.
* Section 2, eq. (2), `\label{eq:rollout}` (lines 158–170): `residualFactor`,
  `residualFactor_half`, `attentionRollout`, `attentionRollout_one`,
  `rolloutPropagate`, `rolloutPropagate_eq_attentionRollout_mul`.
* Section 2, eq. (3), Footnote 2, Footnote 3 (lines 172–197):
  `tvDist`, `tvDist_row_eq_one_sub_sum_min`, `tvDist_row_eq_sup'_set`,
  `dobrushinCoeff_eq_sup'_tvDist`, `dobrushinCoeff_eq_zero_iff_rows_eq`,
  `dobrushinCoeff_eq_zero_iff_rank_eq_one`, `exists_rankOne_rowStochastic_tvDist_le`.
* Section 2, eq. (4), `\label{eq:submult}` (lines 179–191):
  `spanSeminorm_mulVec_le_dobrushinCoeff_mul`, `spanSeminorm_residualFactor_mulVec_le`,
  `spanSeminorm_attentionRollout_mulVec_le`, `dobrushinCoeff_mul_le`,
  `dobrushinCoeff_foldr_mul_le`, `dobrushinCoeff_attentionRollout_le_prod`,
  `dobrushinCoeff_convex_comb_le`, `convexOn_dobrushinCoeff`, `dobrushinCoeff_sum_smul_le`.
* Section 2, Terminology (lines 200–216): `AttainsDobrushin`, `exists_attainsDobrushin`,
  `norm_le_dobrushinCoeff_of_mulVec_eq_smul`, `norm_le_dobrushinCoeff_of_mem_spectrum_ne_one`,
  `one_le_dobrushinCoeff_of_two_le_rootMultiplicity`,
  `norm_le_dobrushinCoeff_of_subdominant_root`,
  `sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff`,
  `one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm`.
* Section 2, (M2)–(M4) (lines 229–259): `headAvgAttention`, `headAvgAttention_pos`,
  `datasetAvg`, `residualFactor`, `contentSubchain`, `contentSubchain_mem_rowStochastic`,
  `contentSubchain_mem_rowStochastic_of_pos`, `contentSubchain_softmaxAttention_mem_rowStochastic`,
  `exists_contentSubchain_avg_ne_avg_contentSubchain`,
  `exists_hasExactResidualBound_not_contentSubchain`,
  `exists_contentSubchain_hasExactResidualBound_not_full`.
* Section 3, eq. (8), `\label{eq:cond}` & Example 3 (lines 296–325):
  `IsMutuallySelfDominant`, `HasExactResidualBound`, `swapMatrixFinTwo`.

## Formalization Notes

None in the scope of this file.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_05558

open Matrix

/-! ### 1. Scaled dot-product softmax attention, multi-head block, and bias shift -/

/-- Row-wise scaled dot-product softmax attention matrix `softmax(Q Kᵀ / √d_h)` on `ι × ι` for
queries and keys `Q, K : Matrix ι δ ℝ` over a nonempty finite head dimension `δ`
(`d_h = Fintype.card δ`). -/
@[nolint unusedArguments]
noncomputable def softmaxAttention {ι δ : Type*} [Fintype ι] [Fintype δ] [Nonempty δ]
    (Q K : Matrix ι δ ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦
    PaperLib.InformationTheory.softmax (fun m ↦ (Q * Kᵀ) i m / √(Fintype.card δ : ℝ)) k

/-- Definitional equation for `Papers.arxiv_2610_05558.softmaxAttention`. -/
theorem softmaxAttention_def {ι δ : Type*} [Fintype ι] [Fintype δ] [Nonempty δ]
    (Q K : Matrix ι δ ℝ) :
    softmaxAttention Q K = Matrix.of fun i k ↦
      PaperLib.InformationTheory.softmax (fun m ↦ (Q * Kᵀ) i m / √(Fintype.card δ : ℝ)) k := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.softmaxAttention`. -/
@[simp, grind =]
theorem softmaxAttention_apply {ι δ : Type*} [Fintype ι] [Fintype δ] [Nonempty δ]
    (Q K : Matrix ι δ ℝ) (i k : ι) :
    softmaxAttention Q K i k =
      PaperLib.InformationTheory.softmax (fun m ↦ (Q * Kᵀ) i m / √(Fintype.card δ : ℝ)) k := by
  rfl

/-- Every entry of `Papers.arxiv_2610_05558.softmaxAttention` is strictly positive. -/
theorem softmaxAttention_pos {ι δ : Type*} [Fintype ι] [Fintype δ] [Nonempty δ]
    (Q K : Matrix ι δ ℝ) (i k : ι) :
    0 < softmaxAttention Q K i k := by
  have : Nonempty ι := ⟨i⟩
  rw [softmaxAttention_apply]
  exact PaperLib.InformationTheory.softmax_pos _ k

/-- Every entry of `Papers.arxiv_2610_05558.softmaxAttention` is nonnegative. -/
theorem softmaxAttention_nonneg {ι δ : Type*} [Fintype ι] [Fintype δ] [Nonempty δ]
    (Q K : Matrix ι δ ℝ) (i k : ι) :
    0 ≤ softmaxAttention Q K i k := by
  rw [softmaxAttention_apply]
  exact PaperLib.InformationTheory.softmax_nonneg _ k

/-- The scaled dot-product softmax attention matrix `softmaxAttention Q K` is row-stochastic: its
entries are nonnegative and each row sums to `1`. -/
theorem softmaxAttention_mem_rowStochastic {ι δ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype δ] [Nonempty δ] (Q K : Matrix ι δ ℝ) :
    softmaxAttention Q K ∈ rowStochastic ℝ ι := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨softmaxAttention_nonneg Q K, fun i ↦ ?_⟩
  have : Nonempty ι := ⟨i⟩
  simp only [softmaxAttention_apply]
  exact PaperLib.InformationTheory.sum_softmax _

/-- Every row of `softmaxAttention Q K` sums to `1`, i.e.,
`softmaxAttention Q K *ᵥ 1 = 1`. -/
theorem softmaxAttention_mulVec_one {ι δ : Type*} [Fintype ι]
    [Fintype δ] [Nonempty δ] (Q K : Matrix ι δ ℝ) :
    softmaxAttention Q K *ᵥ (1 : ι → ℝ) = 1 := by
  classical
  exact (mem_rowStochastic.mp (softmaxAttention_mem_rowStochastic Q K)).2

/-- Single self-attention head output `softmaxAttention (X * WQ) (X * WK) * (X * WV)` for token
representations `X : Matrix ι D ℝ`, query/key projections `WQ, WK : Matrix D δ ℝ` over nonempty
finite head dimension `δ`, and value projection `WV : Matrix D dv ℝ`. -/
noncomputable def attentionHeadOutput {ι D δ dv : Type*} [Fintype ι] [Fintype D]
    [Fintype δ] [Nonempty δ] (X : Matrix ι D ℝ) (WQ WK : Matrix D δ ℝ) (WV : Matrix D dv ℝ) :
    Matrix ι dv ℝ :=
  softmaxAttention (X * WQ) (X * WK) * (X * WV)

/-- Definitional equation for `Papers.arxiv_2610_05558.attentionHeadOutput`. -/
theorem attentionHeadOutput_def {ι D δ dv : Type*} [Fintype ι] [Fintype D]
    [Fintype δ] [Nonempty δ] (X : Matrix ι D ℝ) (WQ WK : Matrix D δ ℝ) (WV : Matrix D dv ℝ) :
    attentionHeadOutput X WQ WK WV = softmaxAttention (X * WQ) (X * WK) * (X * WV) := by
  rfl

/-- Column-wise concatenation of an `η`-indexed family of token-feature matrices
`heads : η → Matrix ι dv ℝ` into `Matrix ι (η × dv) ℝ`. -/
def concatHeads {ι η dv : Type*} (heads : η → Matrix ι dv ℝ) : Matrix ι (η × dv) ℝ :=
  Matrix.of fun i hk ↦ heads hk.1 i hk.2

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.concatHeads`. -/
@[simp, grind =]
theorem concatHeads_apply {ι η dv : Type*} (heads : η → Matrix ι dv ℝ)
    (i : ι) (hk : η × dv) :
    concatHeads heads i hk = heads hk.1 i hk.2 := by
  rfl

/-- Splitting an output projection `WO : Matrix (η × dv) D ℝ` into per-head row blocks expresses
`concatHeads heads * WO` as the sum `∑ h : η, heads h * Matrix.of (fun k d ↦ WO (h, k) d)`. -/
theorem concatHeads_mul_outputProj {ι η dv D : Type*} [Fintype η] [Fintype dv]
    (heads : η → Matrix ι dv ℝ) (WO : Matrix (η × dv) D ℝ) :
    concatHeads heads * WO = ∑ h : η, heads h * Matrix.of (fun k d ↦ WO (h, k) d) := by
  ext i d
  simp only [Matrix.mul_apply, concatHeads_apply, Matrix.sum_apply, Matrix.of_apply]
  exact Fintype.sum_prod_type _

/-- Multi-head self-attention block identity: multiplying concatenated attention head outputs by
`WO` equals the sum over heads `h : η` of `softmaxAttention (X * WQ h) (X * WK h) * (X * WV h)`
right-multiplied by the `h`-th row block of `WO`. -/
theorem multiHeadAttention_eq_sum {ι D D' δ dv η : Type*}
    [Fintype ι] [Fintype D] [Fintype δ] [Nonempty δ] [Fintype dv] [Fintype η]
    (X : Matrix ι D ℝ) (WQ WK : η → Matrix D δ ℝ) (WV : η → Matrix D dv ℝ)
    (WO : Matrix (η × dv) D' ℝ) :
    concatHeads (fun h ↦ attentionHeadOutput X (WQ h) (WK h) (WV h)) * WO =
      ∑ h : η, softmaxAttention (X * WQ h) (X * WK h) * (X * WV h) *
        Matrix.of (fun k d ↦ WO (h, k) d) := by
  rw [concatHeads_mul_outputProj]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [attentionHeadOutput_def]

/-- Adding a constant bias vector `b` to every token row of `X` shifts `A * X` by the same
constant row vector whenever `A` is row-stochastic. -/
theorem mul_add_constRow_of_mem_rowStochastic {ι D : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (X : Matrix ι D ℝ) (b : D → ℝ) :
    A * (X + Matrix.of fun _ d ↦ b d) = A * X + Matrix.of fun _ d ↦ b d := by
  rw [Matrix.mul_add]
  congr 1
  ext i d
  simp [Matrix.mul_apply, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hA i]

/-- Adding a constant pre-output bias `bV` to every token row of `V` and a constant post-output
bias `bO` after right multiplication by `W` shifts `A * V * W` by a constant row vector whenever
`A` is row-stochastic. -/
theorem mul_add_constRow_mul_add_constRow_of_mem_rowStochastic
    {ι dv D : Type*} [Fintype ι] [DecidableEq ι] [Fintype dv]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    (V : Matrix ι dv ℝ) (W : Matrix dv D ℝ) (bV : dv → ℝ) (bO : D → ℝ) :
    A * (V + Matrix.of fun _ k ↦ bV k) * W + Matrix.of (fun _ d ↦ bO d) =
      A * V * W + Matrix.of fun _ d ↦ (∑ k : dv, bV k * W k d) + bO d := by
  rw [mul_add_constRow_of_mem_rowStochastic hA V bV, Matrix.add_mul, add_assoc]
  ext i d
  simp [Matrix.add_apply, Matrix.mul_apply]

/-- Adding a constant row vector `b` to a matrix `M : Matrix ι D ℝ` leaves the column oscillation
`spanSeminorm` unchanged for every column `d : D`. -/
theorem spanSeminorm_col_add_constRow {ι D : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι D ℝ) (b : D → ℝ) (d : D) :
    spanSeminorm (fun i ↦ ((M + Matrix.of fun _ k ↦ b k) : Matrix ι D ℝ) i d) =
      spanSeminorm (fun i ↦ M i d) := by
  simp only [Matrix.add_apply, Matrix.of_apply]
  exact Matrix.spanSeminorm_add_const (fun i ↦ M i d) (b d)

/-- Adding constant pre-output and post-output bias vectors through a row-stochastic mixing
matrix `A` and right factor `W` preserves the column oscillation `spanSeminorm` in every output
coordinate `d : D`. -/
theorem spanSeminorm_col_mul_add_bias_of_mem_rowStochastic
    {ι dv D : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype dv]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    (V : Matrix ι dv ℝ) (W : Matrix dv D ℝ) (bV : dv → ℝ) (bO : D → ℝ) (d : D) :
    spanSeminorm (fun i ↦
        ((A * (V + Matrix.of fun _ k ↦ bV k) * W +
          Matrix.of fun _ d' ↦ bO d') : Matrix ι D ℝ) i d) =
      spanSeminorm (fun i ↦ (A * V * W) i d) := by
  rw [mul_add_constRow_mul_add_constRow_of_mem_rowStochastic hA V W bV bO]
  exact spanSeminorm_col_add_constRow (A * V * W) _ d

/-- Adding per-head pre-output value biases `bV` and a post-output bias `bO` to a multi-head
block of row-stochastic attention matrices shifts the output by a constant vector across all token
rows. -/
theorem multiHeadAttention_add_bias_eq {ι η dv D : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype η] [Fintype dv]
    {A : η → Matrix ι ι ℝ} (hA : ∀ h, A h ∈ rowStochastic ℝ ι)
    (V : η → Matrix ι dv ℝ) (WO : Matrix (η × dv) D ℝ)
    (bV : η → dv → ℝ) (bO : D → ℝ) :
    concatHeads (fun h ↦ A h * (V h + Matrix.of fun _ k ↦ bV h k)) * WO +
        Matrix.of (fun _ d ↦ bO d) =
      concatHeads (fun h ↦ A h * V h) * WO +
        Matrix.of fun _ d ↦ (∑ h : η, ∑ k : dv, bV h k * WO (h, k) d) + bO d := by
  rw [concatHeads_mul_outputProj, concatHeads_mul_outputProj]
  ext i d
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply]
  have hterm : ∀ h : η,
      ((A h * (V h + Matrix.of fun _ k ↦ bV h k) *
          Matrix.of fun k d' ↦ WO (h, k) d') : Matrix ι D ℝ) i d =
        (A h * V h * Matrix.of (fun k d' ↦ WO (h, k) d')) i d +
          ∑ k : dv, bV h k * WO (h, k) d := by
    intro h
    rw [mul_add_constRow_of_mem_rowStochastic (hA h) (V h) (bV h), Matrix.add_mul]
    simp [Matrix.add_apply, Matrix.mul_apply]
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- Multi-head bias invariance of tokenwise column oscillation: adding per-head pre-output biases
`bV` and an output projection bias `bO` leaves `spanSeminorm` of every output coordinate
unchanged whenever each head matrix `A h` is row-stochastic. -/
theorem spanSeminorm_col_multiHeadAttention_add_bias {ι η dv D : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype η] [Fintype dv]
    {A : η → Matrix ι ι ℝ} (hA : ∀ h, A h ∈ rowStochastic ℝ ι)
    (V : η → Matrix ι dv ℝ) (WO : Matrix (η × dv) D ℝ)
    (bV : η → dv → ℝ) (bO : D → ℝ) (d : D) :
    spanSeminorm (fun i ↦
        ((concatHeads (fun h ↦ A h * (V h + Matrix.of fun _ k ↦ bV h k)) * WO +
          Matrix.of fun _ d' ↦ bO d') : Matrix ι D ℝ) i d) =
      spanSeminorm (fun i ↦ (concatHeads (fun h ↦ A h * V h) * WO) i d) := by
  rw [multiHeadAttention_add_bias_eq hA V WO bV bO]
  exact spanSeminorm_col_add_constRow (concatHeads (fun h ↦ A h * V h) * WO) _ d

/-- Multi-head scaled dot-product softmax attention preserves tokenwise column oscillation
`spanSeminorm` under arbitrary per-head value biases `bV` and output bias `bO`. -/
theorem spanSeminorm_col_softmaxMultiHead_add_bias {ι D D' δ dv η : Type*}
    [Fintype ι] [Nonempty ι] [Fintype D] [Fintype δ] [Nonempty δ]
    [Fintype dv] [Fintype η]
    (X : Matrix ι D ℝ) (WQ WK : η → Matrix D δ ℝ) (WV : η → Matrix D dv ℝ)
    (WO : Matrix (η × dv) D' ℝ) (bV : η → dv → ℝ) (bO : D' → ℝ) (d : D') :
    spanSeminorm (fun i ↦
        ((concatHeads (fun h ↦
            softmaxAttention (X * WQ h) (X * WK h) *
              (X * WV h + Matrix.of fun _ k ↦ bV h k)) * WO +
          Matrix.of fun _ d' ↦ bO d') : Matrix ι D' ℝ) i d) =
      spanSeminorm (fun i ↦
        (concatHeads (fun h ↦ attentionHeadOutput X (WQ h) (WK h) (WV h)) * WO) i d) := by
  classical
  exact spanSeminorm_col_multiHeadAttention_add_bias
    (fun h ↦ softmaxAttention_mem_rowStochastic (X * WQ h) (X * WK h))
    (fun h ↦ X * WV h) WO bV bO d

/-! ### 2. Head-averaged and dataset-averaged attention -/

/-- Arithmetic mean `(Fintype.card η : ℝ)⁻¹ • ∑ h : η, A h` of a family of attention matrices
indexed by a finite head type `η`. -/
noncomputable def headAvgAttention {ι η : Type*} [Fintype η]
    (A : η → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (Fintype.card η : ℝ)⁻¹ • ∑ h : η, A h

/-- Definitional equation for `Papers.arxiv_2610_05558.headAvgAttention`. -/
theorem headAvgAttention_def {ι η : Type*} [Fintype η] (A : η → Matrix ι ι ℝ) :
    headAvgAttention A = (Fintype.card η : ℝ)⁻¹ • ∑ h : η, A h := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.headAvgAttention`. -/
@[simp, grind =]
theorem headAvgAttention_apply {ι η : Type*} [Fintype η]
    (A : η → Matrix ι ι ℝ) (i k : ι) :
    headAvgAttention A i k = (Fintype.card η : ℝ)⁻¹ * ∑ h : η, A h i k := by
  simp [headAvgAttention_def, Matrix.sum_apply]

/-- Every entry of the head average of strictly positive attention matrices over a nonempty finite
index type `η` is strictly positive. -/
theorem headAvgAttention_pos {ι η : Type*} [Fintype η] [Nonempty η]
    {A : η → Matrix ι ι ℝ} (hA : ∀ h i k, 0 < A h i k) (i k : ι) :
    0 < headAvgAttention A i k := by
  rw [headAvgAttention_apply]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun h _ ↦ hA h i k) Finset.univ_nonempty)

/-- The head average of row-stochastic matrices over a nonempty finite index type `η` is
row-stochastic. -/
theorem headAvgAttention_mem_rowStochastic {ι η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype η] [Nonempty η] {A : η → Matrix ι ι ℝ} (hA : ∀ h, A h ∈ rowStochastic ℝ ι) :
    headAvgAttention A ∈ rowStochastic ℝ ι := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [headAvgAttention_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun h _ ↦ nonneg_of_mem_rowStochastic (hA h))
  · simp only [headAvgAttention_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [sum_row_of_mem_rowStochastic (hA _), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Empirical mean `(Fintype.card χ : ℝ)⁻¹ • ∑ x : χ, M x` of a family of matrices indexed by a
finite sample type `χ`. -/
noncomputable def datasetAvg {ι χ : Type*} [Fintype χ] (M : χ → Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (Fintype.card χ : ℝ)⁻¹ • ∑ x : χ, M x

/-- Definitional equation for `Papers.arxiv_2610_05558.datasetAvg`. -/
theorem datasetAvg_def {ι χ : Type*} [Fintype χ] (M : χ → Matrix ι ι ℝ) :
    datasetAvg M = (Fintype.card χ : ℝ)⁻¹ • ∑ x : χ, M x := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.datasetAvg`. -/
@[simp, grind =]
theorem datasetAvg_apply {ι χ : Type*} [Fintype χ]
    (M : χ → Matrix ι ι ℝ) (i k : ι) :
    datasetAvg M i k = (Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, M x i k := by
  simp [datasetAvg_def, Matrix.sum_apply]

/-- The empirical average of row-stochastic matrices over a nonempty finite sample type `χ` is
row-stochastic. -/
theorem datasetAvg_mem_rowStochastic {ι χ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype χ] [Nonempty χ] {M : χ → Matrix ι ι ℝ} (hM : ∀ x, M x ∈ rowStochastic ℝ ι) :
    datasetAvg M ∈ rowStochastic ℝ ι := by
  rw [datasetAvg_def, ← headAvgAttention_def]
  exact headAvgAttention_mem_rowStochastic hM

/-! ### 3. Residual skip-connection factor and depth-ordered attention rollout -/

/-- Residual skip-connection convex combination `(1 - α) • 1 + α • A` for scalar weight `α : ℝ`. -/
def residualFactor {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  (1 - α) • (1 : Matrix ι ι ℝ) + α • A

/-- Definitional equation for `Papers.arxiv_2610_05558.residualFactor`. -/
theorem residualFactor_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ) :
    residualFactor A α = (1 - α) • (1 : Matrix ι ι ℝ) + α • A := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.residualFactor`. -/
@[simp, grind =]
theorem residualFactor_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ) (i k : ι) :
    residualFactor A α i k = (1 - α) * (if i = k then 1 else 0) + α * A i k := by
  simp [residualFactor_def, Matrix.one_apply]

/-- At residual weight `α = 0`, `residualFactor` reduces to the identity matrix `1`. -/
@[simp, grind =]
theorem residualFactor_zero {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    residualFactor A 0 = 1 := by
  simp [residualFactor_def]

/-- At residual weight `α = 1`, `residualFactor` reduces to `A`. -/
@[simp, grind =]
theorem residualFactor_one {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    residualFactor A 1 = A := by
  simp [residualFactor_def]

/-- At residual weight `α = 1 / 2`, `residualFactor` equals `(1 / 2) • (1 + A)`. -/
theorem residualFactor_half {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    residualFactor A (1 / 2) = (1 / 2 : ℝ) • (1 + A) := by
  ext i k
  simp only [residualFactor_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul]
  ring

/-- Two-state off-diagonal swap matrix `![![0, 1], ![1, 0]]` on `Fin 2`. -/
def swapMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k : Fin 2 ↦ if i = k then (0 : ℝ) else 1

/-- Definitional equation for `Papers.arxiv_2610_05558.swapMatrixFinTwo`. -/
theorem swapMatrixFinTwo_def :
    swapMatrixFinTwo = Matrix.of fun i k : Fin 2 ↦ if i = k then (0 : ℝ) else 1 := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.swapMatrixFinTwo`. -/
@[simp, grind =]
theorem swapMatrixFinTwo_apply (i k : Fin 2) :
    swapMatrixFinTwo i k = if i = k then (0 : ℝ) else 1 := by
  rfl

/-- For row-stochastic `A` and `α ∈ [0, 1]`, `residualFactor A α` is row-stochastic. -/
theorem residualFactor_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    residualFactor A α ∈ rowStochastic ℝ ι := by
  rw [residualFactor_def]
  exact convex_rowStochastic (Submonoid.one_mem _) hA (sub_nonneg.mpr hα.2) hα.1
    (sub_add_cancel 1 α)

/-- Depth-ordered attention rollout `layers.foldr (fun A acc ↦ acc * residualFactor A α) 1`,
multiplying residual factors from right to left so the first list element acts first. -/
def attentionRollout {ι : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℝ)) (α : ℝ) : Matrix ι ι ℝ :=
  layers.foldr (fun A acc ↦ acc * residualFactor A α) 1

/-- Definitional equation for `Papers.arxiv_2610_05558.attentionRollout`. -/
theorem attentionRollout_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℝ)) (α : ℝ) :
    attentionRollout layers α = layers.foldr (fun A acc ↦ acc * residualFactor A α) 1 := by
  rfl

/-- Attention rollout over an empty list of layers is the identity matrix `1`. -/
@[simp, grind =]
theorem attentionRollout_nil {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ) :
    attentionRollout ([] : List (Matrix ι ι ℝ)) α = 1 := by
  rfl

/-- Prepending an earlier layer `A` multiplies the rollout of subsequent layers on the right
by `residualFactor A α`. -/
@[simp, grind =]
theorem attentionRollout_cons {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (layers : List (Matrix ι ι ℝ)) (α : ℝ) :
    attentionRollout (A :: layers) α = attentionRollout layers α * residualFactor A α := by
  rfl

/-- Attention rollout over concatenated layer lists reverses the multiplication order so that
later layers act on the left of earlier layers. -/
theorem attentionRollout_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (layers₁ layers₂ : List (Matrix ι ι ℝ)) (α : ℝ) :
    attentionRollout (layers₁ ++ layers₂) α =
      attentionRollout layers₂ α * attentionRollout layers₁ α := by
  induction layers₁ with
  | nil => simp
  | cons A rest ih => simp [ih, Matrix.mul_assoc]

/-- Attention rollout of a single layer `[A]` is `residualFactor A α`. -/
theorem attentionRollout_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (α : ℝ) :
    attentionRollout [A] α = residualFactor A α := by
  simp

/-- At `α = 1`, `attentionRollout layers 1` reduces to the right-to-left matrix product
`layers.foldr (fun A acc ↦ acc * A) 1`. -/
theorem attentionRollout_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℝ)) :
    attentionRollout layers 1 = layers.foldr (fun A acc ↦ acc * A) 1 := by
  induction layers with
  | nil => rfl
  | cons A rest ih => simp [ih]

/-- If every matrix in `layers` is row-stochastic and `α ∈ [0, 1]`, then
`attentionRollout layers α` is row-stochastic. -/
theorem attentionRollout_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    attentionRollout layers α ∈ rowStochastic ℝ ι := by
  induction layers with
  | nil =>
    rw [attentionRollout_nil]
    exact Submonoid.one_mem _
  | cons A rest ih =>
    rw [attentionRollout_cons]
    exact Submonoid.mul_mem _
      (ih fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
      (residualFactor_mem_rowStochastic (hl A List.mem_cons_self) hα)

/-- Sequential layerwise token-representation propagation starting from `X₀ : Matrix ι D ℝ` by
left-multiplying successively by `residualFactor A α` along `layers`. -/
def rolloutPropagate {ι D : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℝ)) (α : ℝ) (X₀ : Matrix ι D ℝ) : Matrix ι D ℝ :=
  layers.foldl (fun X A ↦ residualFactor A α * X) X₀

/-- Definitional equation for `Papers.arxiv_2610_05558.rolloutPropagate`. -/
theorem rolloutPropagate_def {ι D : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℝ)) (α : ℝ) (X₀ : Matrix ι D ℝ) :
    rolloutPropagate layers α X₀ = layers.foldl (fun X A ↦ residualFactor A α * X) X₀ := by
  rfl

/-- Token-representation propagation across zero layers leaves `X₀` unchanged. -/
@[simp, grind =]
theorem rolloutPropagate_nil {ι D : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (X₀ : Matrix ι D ℝ) :
    rolloutPropagate ([] : List (Matrix ι ι ℝ)) α X₀ = X₀ := by
  rfl

/-- Token-representation propagation across `A :: layers` first applies `residualFactor A α` to
`X₀` and then propagates through `layers`. -/
@[simp, grind =]
theorem rolloutPropagate_cons {ι D : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (layers : List (Matrix ι ι ℝ)) (α : ℝ) (X₀ : Matrix ι D ℝ) :
    rolloutPropagate (A :: layers) α X₀ =
      rolloutPropagate layers α (residualFactor A α * X₀) := by
  rfl

/-- Sequential layerwise propagation `rolloutPropagate layers α X₀` equals left multiplication
`attentionRollout layers α * X₀`. -/
theorem rolloutPropagate_eq_attentionRollout_mul {ι D : Type*} [Fintype ι] [DecidableEq ι]
    (layers : List (Matrix ι ι ℝ)) (α : ℝ) (X₀ : Matrix ι D ℝ) :
    rolloutPropagate layers α X₀ = attentionRollout layers α * X₀ := by
  induction layers generalizing X₀ with
  | nil => simp
  | cons A rest ih =>
    rw [rolloutPropagate_cons, ih, attentionRollout_cons, Matrix.mul_assoc]

/-! ### 4. Total-variation distance, Dobrushin coefficient API, and spectral comparison -/

/-- Row total-variation distance `(1 / 2 : ℝ) * ∑ k, |p k - q k|` on `ι → ℝ`. -/
noncomputable def tvDist {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : ι, |p k - q k|

/-- Definitional equation for `Papers.arxiv_2610_05558.tvDist`. -/
theorem tvDist_def {ι : Type*} [Fintype ι] :
    (tvDist : (ι → ℝ) → (ι → ℝ) → ℝ) = fun p q ↦ (1 / 2 : ℝ) * ∑ k : ι, |p k - q k| := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2610_05558.tvDist`. -/
@[grind =]
theorem tvDist_apply {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    tvDist p q = (1 / 2 : ℝ) * ∑ k : ι, |p k - q k| := by
  rfl

/-- Total-variation distance is nonnegative. -/
theorem tvDist_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Total-variation distance from a vector to itself is zero. -/
@[simp, grind =]
theorem tvDist_self {ι : Type*} [Fintype ι] (p : ι → ℝ) : tvDist p p = 0 := by
  simp [tvDist_apply]

/-- Total-variation distance is symmetric. -/
theorem tvDist_comm {ι : Type*} [Fintype ι] (p q : ι → ℝ) : tvDist p q = tvDist q p :=
  congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)

/-- Total-variation distance vanishes if and only if the two vectors coincide. -/
theorem tvDist_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ} : tvDist p q = 0 ↔ p = q := by
  rw [tvDist_apply, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun k ↦ sub_eq_zero.mp (abs_eq_zero.mp (h k (Finset.mem_univ k))),
    fun h _ _ ↦ by simp [h]⟩

/-- For a row-stochastic matrix `A`, `dobrushinCoeff A` lies in `[0, 1]`. -/
theorem dobrushinCoeff_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff A ∈ Set.Icc (0 : ℝ) 1 :=
  Matrix.dobrushinCoeff_mem_Icc hA

/-- Overlap formula for row total-variation distance:
`tvDist (A i) (A j) = 1 - ∑ k, min (A i k) (A j k)` for row-stochastic `A`. -/
theorem tvDist_row_eq_one_sub_sum_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i j : ι) :
    tvDist (A i) (A j) = 1 - ∑ k : ι, min (A i k) (A j k) := by
  rw [tvDist_apply]
  exact Matrix.half_sum_abs_sub_eq_one_sub_sum_min hA i j

/-- Set-event characterization of row total-variation distance for row-stochastic `A`:
`tvDist (A i) (A j) = max_S |∑ k ∈ S, (A i k - A j k)|`. -/
theorem tvDist_row_eq_sup'_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i j : ι) :
    tvDist (A i) (A j) =
      Finset.univ.sup' Finset.univ_nonempty (fun S : Finset ι ↦ |∑ k ∈ S, (A i k - A j k)|) := by
  rw [tvDist_apply]
  exact Matrix.half_sum_abs_sub_eq_sup'_set
    ((sum_row_of_mem_rowStochastic hA i).trans (sum_row_of_mem_rowStochastic hA j).symm)

/-- Maximum pairwise row total-variation distance formula for `dobrushinCoeff` when `A` is
row-stochastic. -/
theorem dobrushinCoeff_eq_sup'_tvDist {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff A = Finset.univ.sup' Finset.univ_nonempty
      (fun ij : ι × ι ↦ tvDist (A ij.1) (A ij.2)) := by
  simp_rw [tvDist_apply]
  exact Matrix.dobrushinCoeff_eq_sup'_half_sum_abs_sub hA

/-- Any pair of rows of a row-stochastic matrix `A` has total-variation distance at most
`dobrushinCoeff A`. -/
theorem tvDist_row_le_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (i j : ι) :
    tvDist (A i) (A j) ≤ dobrushinCoeff A := by
  rw [tvDist_apply]
  exact Matrix.half_sum_abs_sub_le_dobrushinCoeff hA i j

/-- For a row-stochastic matrix `A`, `dobrushinCoeff A ≤ c` if and only if
`tvDist (A i) (A j) ≤ c` for all `i, j`. -/
theorem dobrushinCoeff_le_iff_forall_tvDist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {c : ℝ} :
    dobrushinCoeff A ≤ c ↔ ∀ i j : ι, tvDist (A i) (A j) ≤ c := by
  simp_rw [tvDist_apply]
  exact Matrix.dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le hA

/-- A row-stochastic matrix `A` has `dobrushinCoeff A = 0` if and only if all rows of `A`
coincide. -/
theorem dobrushinCoeff_eq_zero_iff_rows_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff A = 0 ↔ ∀ i j : ι, A i = A j :=
  Matrix.dobrushinCoeff_eq_zero_iff_rows_eq hA

/-- A row-stochastic matrix `A` on a nonempty finite state space satisfies `dobrushinCoeff A = 0`
if and only if `A.rank = 1`. -/
theorem dobrushinCoeff_eq_zero_iff_rank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff A = 0 ↔ A.rank = 1 :=
  Matrix.dobrushinCoeff_eq_zero_iff_rank_eq_one hA

/-- Quantitative rank-one proximity: any row-stochastic matrix `A` on a nonempty finite state space
lies within row total-variation distance `dobrushinCoeff A` of a rank-one row-stochastic matrix
`Matrix.of (fun _ j ↦ v j)`. -/
theorem exists_rankOne_rowStochastic_tvDist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    ∃ v : ι → ℝ,
      let R : Matrix ι ι ℝ := Matrix.of fun _ j ↦ v j
      R ∈ rowStochastic ℝ ι ∧ R.rank = 1 ∧ ∀ i : ι, tvDist (A i) (R i) ≤ dobrushinCoeff A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let R : Matrix ι ι ℝ := Matrix.of fun _ j ↦ A i₀ j
  have hR : R ∈ rowStochastic ℝ ι := mem_rowStochastic_iff_sum.mpr
    ⟨fun _ j ↦ nonneg_of_mem_rowStochastic hA, fun _ ↦ sum_row_of_mem_rowStochastic hA i₀⟩
  have hdob0 : dobrushinCoeff R = 0 :=
    (Matrix.dobrushinCoeff_eq_zero_iff_rows_eq hR).mpr fun _ _ ↦ rfl
  exact ⟨A i₀, hR, (Matrix.dobrushinCoeff_eq_zero_iff_rank_eq_one hR).mp hdob0,
    fun i ↦ tvDist_row_le_dobrushinCoeff hA i i₀⟩

/-- Oscillation contraction `spanSeminorm (A *ᵥ x) ≤ dobrushinCoeff A * spanSeminorm x` for a
row-stochastic matrix `A`. -/
theorem spanSeminorm_mulVec_le_dobrushinCoeff_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (x : ι → ℝ) :
    spanSeminorm (A *ᵥ x) ≤ dobrushinCoeff A * spanSeminorm x :=
  Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hA x

/-- Residual factor oscillation contraction:
`spanSeminorm (residualFactor A α *ᵥ x) ≤ dobrushinCoeff (residualFactor A α) * spanSeminorm x`
for `A ∈ rowStochastic ℝ ι` and `α ∈ [0, 1]`. -/
theorem spanSeminorm_residualFactor_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : ι → ℝ) :
    spanSeminorm (residualFactor A α *ᵥ x) ≤
      dobrushinCoeff (residualFactor A α) * spanSeminorm x :=
  Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul (residualFactor_mem_rowStochastic hA hα) x

/-- Rollout oscillation contraction:
`spanSeminorm (attentionRollout layers α *ᵥ x) ≤`
`dobrushinCoeff (attentionRollout layers α) * spanSeminorm x` for `α ∈ [0, 1]` and row-stochastic
layers. -/
theorem spanSeminorm_attentionRollout_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : ι → ℝ) :
    spanSeminorm (attentionRollout layers α *ᵥ x) ≤
      dobrushinCoeff (attentionRollout layers α) * spanSeminorm x :=
  Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul (attentionRollout_mem_rowStochastic hl hα) x

/-- Submultiplicativity `dobrushinCoeff (B * A) ≤ dobrushinCoeff B * dobrushinCoeff A` on
row-stochastic matrices. -/
theorem dobrushinCoeff_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B A : Matrix ι ι ℝ} (hB : B ∈ rowStochastic ℝ ι) (hA : A ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (B * A) ≤ dobrushinCoeff B * dobrushinCoeff A := by
  rw [dobrushinCoeff_le_iff_forall_tvDist_le (Submonoid.mul_mem _ hB hA)]
  intro i j
  let p : ι → ℝ := fun m ↦ B i m - min (B i m) (B j m)
  let q : ι → ℝ := fun n ↦ B j n - min (B i n) (B j n)
  set s : ℝ := tvDist (B i) (B j)
  have hp_nonneg (m : ι) : 0 ≤ p m := sub_nonneg.mpr (min_le_left _ _)
  have hq_nonneg (n : ι) : 0 ≤ q n := sub_nonneg.mpr (min_le_right _ _)
  have hp_sum : ∑ m : ι, p m = s := by
    simp only [p, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hB i, s,
      tvDist_row_eq_one_sub_sum_min hB i j]
  have hq_sum : ∑ n : ι, q n = s := by
    simp only [q, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hB j, s,
      tvDist_row_eq_one_sub_sum_min hB i j]
  have hpq_sub (m : ι) : p m - q m = B i m - B j m :=
    sub_sub_sub_cancel_right (B i m) (B j m) (min (B i m) (B j m))
  have hs_le : s ≤ dobrushinCoeff B := tvDist_row_le_dobrushinCoeff hB i j
  by_cases hs0 : s = 0
  · have hBij : B i = B j := tvDist_eq_zero_iff.mp hs0
    have hBA : (B * A) i = (B * A) j := by
      ext k
      simp [Matrix.mul_apply, congrFun hBij _]
    rw [hBA, tvDist_self]
    exact mul_nonneg (dobrushinCoeff_nonneg hB) (dobrushinCoeff_nonneg hA)
  · have hs_pos : 0 < s := lt_of_le_of_ne (tvDist_nonneg (B i) (B j)) (Ne.symm hs0)
    have hident (k : ι) :
        s * ((B * A) i k - (B * A) j k) = ∑ m : ι, ∑ n : ι, p m * q n * (A m k - A n k) := by
      have hdiff : (B * A) i k - (B * A) j k = ∑ m : ι, (p m - q m) * A m k := by
        simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hpq_sub m, sub_mul]
      have h1 : (∑ m : ι, ∑ n : ι, p m * q n * A m k) = s * ∑ m : ι, p m * A m k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        calc ∑ n : ι, p m * q n * A m k
          _ = (∑ n : ι, q n) * (p m * A m k) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
          _ = s * (p m * A m k) := by rw [hq_sum]
      have h2 : (∑ m : ι, ∑ n : ι, p m * q n * A n k) = s * ∑ n : ι, q n * A n k := by
        calc ∑ m : ι, ∑ n : ι, p m * q n * A n k
          _ = ∑ m : ι, p m * ∑ n : ι, q n * A n k :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
          _ = (∑ m : ι, p m) * ∑ n : ι, q n * A n k := (Finset.sum_mul ..).symm
          _ = s * ∑ n : ι, q n * A n k := by rw [hp_sum]
      calc s * ((B * A) i k - (B * A) j k)
        _ = s * ∑ m : ι, (p m * A m k - q m * A m k) := by
            rw [hdiff]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ sub_mul _ _ _
        _ = (∑ m : ι, ∑ n : ι, p m * q n * A m k) -
              (∑ m : ι, ∑ n : ι, p m * q n * A n k) := by
            rw [Finset.sum_sub_distrib, mul_sub, h1, h2]
        _ = ∑ m : ι, ∑ n : ι, p m * q n * (A m k - A n k) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hmul : (2 * s) * tvDist ((B * A) i) ((B * A) j) ≤
        (2 * s) * (dobrushinCoeff B * dobrushinCoeff A) := by
      calc (2 * s) * tvDist ((B * A) i) ((B * A) j)
        _ = ∑ k : ι, s * |(B * A) i k - (B * A) j k| := by
            simp_rw [tvDist_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : ι, |s * ((B * A) i k - (B * A) j k)| :=
            Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg hs_pos.le]
        _ ≤ ∑ k : ι, ∑ m : ι, ∑ n : ι, p m * q n * |A m k - A n k| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [hident k]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hp_nonneg m) (hq_nonneg n))]
        _ = ∑ m : ι, ∑ n : ι, p m * q n * (2 * tvDist (A m) (A n)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp_rw [tvDist_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ m : ι, ∑ n : ι, p m * q n * (2 * dobrushinCoeff A) := by
            refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (tvDist_row_le_dobrushinCoeff hA m n) (by norm_num))
              (mul_nonneg (hp_nonneg m) (hq_nonneg n))
        _ = (2 * s) * (s * dobrushinCoeff A) := by
            have hprod : ∑ m : ι, ∑ n : ι, p m * q n = s * s := by
              simp_rw [← Finset.mul_sum, hq_sum, ← Finset.sum_mul, hp_sum]
            simp_rw [← Finset.sum_mul]
            rw [hprod]; ring
        _ ≤ (2 * s) * (dobrushinCoeff B * dobrushinCoeff A) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hs_le (dobrushinCoeff_nonneg hA)) (by linarith)
    exact le_of_mul_le_mul_left hmul (by linarith)

private lemma foldr_mul_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ms : List (Matrix ι ι ℝ)} (hMs : ∀ M ∈ Ms, M ∈ rowStochastic ℝ ι) :
    Ms.foldr (fun M acc ↦ acc * M) 1 ∈ rowStochastic ℝ ι := by
  induction Ms with
  | nil => exact Submonoid.one_mem _
  | cons M rest ih =>
    exact Submonoid.mul_mem _ (ih fun N hN ↦ hMs N (List.mem_cons_of_mem M hN))
      (hMs M List.mem_cons_self)

/-- Submultiplicativity of `dobrushinCoeff` over an arbitrary finite list product
`Ms.foldr (fun M acc ↦ acc * M) 1` of row-stochastic matrices. -/
theorem dobrushinCoeff_foldr_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ms : List (Matrix ι ι ℝ)} (hMs : ∀ M ∈ Ms, M ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (Ms.foldr (fun M acc ↦ acc * M) 1) ≤ (Ms.map dobrushinCoeff).prod := by
  induction Ms with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.prod_nil]
    exact dobrushinCoeff_le_one (Submonoid.one_mem _)
  | cons M rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    have hrest_stoch : rest.foldr (fun N acc ↦ acc * N) 1 ∈ rowStochastic ℝ ι :=
      foldr_mul_mem_rowStochastic fun N hN ↦ hMs N (List.mem_cons_of_mem M hN)
    have hM : M ∈ rowStochastic ℝ ι := hMs M List.mem_cons_self
    calc dobrushinCoeff (rest.foldr (fun N acc ↦ acc * N) 1 * M)
      _ ≤ dobrushinCoeff (rest.foldr (fun N acc ↦ acc * N) 1) * dobrushinCoeff M :=
          dobrushinCoeff_mul_le hrest_stoch hM
      _ ≤ (rest.map dobrushinCoeff).prod * dobrushinCoeff M :=
          mul_le_mul_of_nonneg_right
            (ih fun N hN ↦ hMs N (List.mem_cons_of_mem M hN))
            (dobrushinCoeff_nonneg hM)
      _ = dobrushinCoeff M * (rest.map dobrushinCoeff).prod := mul_comm _ _

/-- Layerwise Dobrushin submultiplicativity bound for `attentionRollout`:
`dobrushinCoeff (attentionRollout layers α) ≤`
`(layers.map fun A ↦ dobrushinCoeff (residualFactor A α)).prod` for row-stochastic layers and
`α ∈ [0, 1]`. -/
theorem dobrushinCoeff_attentionRollout_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {layers : List (Matrix ι ι ℝ)} (hl : ∀ A ∈ layers, A ∈ rowStochastic ℝ ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    dobrushinCoeff (attentionRollout layers α) ≤
      (layers.map fun A ↦ dobrushinCoeff (residualFactor A α)).prod := by
  induction layers with
  | nil => simpa using dobrushinCoeff_le_one (Submonoid.one_mem _)
  | cons A rest ih =>
    rw [attentionRollout_cons, List.map_cons, List.prod_cons]
    have hA := residualFactor_mem_rowStochastic (hl A List.mem_cons_self) hα
    have hrest : ∀ B ∈ rest, B ∈ rowStochastic ℝ ι :=
      fun B hB ↦ hl B (List.mem_cons_of_mem A hB)
    calc dobrushinCoeff (attentionRollout rest α * residualFactor A α)
      _ ≤ dobrushinCoeff (attentionRollout rest α) * dobrushinCoeff (residualFactor A α) :=
          dobrushinCoeff_mul_le (attentionRollout_mem_rowStochastic hrest hα) hA
      _ ≤ (rest.map fun B ↦ dobrushinCoeff (residualFactor B α)).prod *
            dobrushinCoeff (residualFactor A α) :=
          mul_le_mul_of_nonneg_right (ih hrest) (dobrushinCoeff_nonneg hA)
      _ = dobrushinCoeff (residualFactor A α) *
            (rest.map fun B ↦ dobrushinCoeff (residualFactor B α)).prod := mul_comm _ _

/-- Binary convexity of `dobrushinCoeff` on `rowStochastic ℝ ι`. -/
theorem dobrushinCoeff_convex_comb_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (hB : B ∈ rowStochastic ℝ ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dobrushinCoeff (a • A + b • B) ≤ a * dobrushinCoeff A + b * dobrushinCoeff B :=
  Matrix.dobrushinCoeff_convex_comb_le hA hB ha hb hab

/-- Convexity of `dobrushinCoeff` on the convex set `rowStochastic ℝ ι`. -/
theorem convexOn_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ConvexOn ℝ (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) dobrushinCoeff :=
  Matrix.convexOn_dobrushinCoeff

/-- Finite-sum convexity of `dobrushinCoeff` on `rowStochastic ℝ ι`. -/
theorem dobrushinCoeff_sum_smul_le {ι η : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : Finset η} {w : η → ℝ} (hw : ∀ h ∈ s, 0 ≤ w h) (hsum : ∑ h ∈ s, w h = 1)
    {A : η → Matrix ι ι ℝ} (hA : ∀ h ∈ s, A h ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (∑ h ∈ s, w h • A h) ≤ ∑ h ∈ s, w h * dobrushinCoeff (A h) :=
  Matrix.dobrushinCoeff_sum_smul_le hw hsum hA

/-- Convexity bound for head-averaged attention:
`dobrushinCoeff (headAvgAttention A) ≤ (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (A h)`.
-/
theorem dobrushinCoeff_headAvgAttention_le {ι η : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype η] [Nonempty η] {A : η → Matrix ι ι ℝ} (hA : ∀ h, A h ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (headAvgAttention A) ≤
      (Fintype.card η : ℝ)⁻¹ * ∑ h : η, dobrushinCoeff (A h) := by
  rw [headAvgAttention_def, Finset.smul_sum, Finset.mul_sum]
  refine dobrushinCoeff_sum_smul_le (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    (fun h _ ↦ hA h)
  simp

/-- Convexity bound for dataset-averaged matrices:
`dobrushinCoeff (datasetAvg M) ≤ (Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, dobrushinCoeff (M x)`. -/
theorem dobrushinCoeff_datasetAvg_le {ι χ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype χ] [Nonempty χ] {M : χ → Matrix ι ι ℝ} (hM : ∀ x, M x ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (datasetAvg M) ≤ (Fintype.card χ : ℝ)⁻¹ * ∑ x : χ, dobrushinCoeff (M x) :=
  dobrushinCoeff_headAvgAttention_le hM

/-- Seneta's spectral bound (eigenvector form): any eigenvalue `μ : ℂ` of `A.map Complex.ofReal`
admitting a non-constant eigenvector `z` satisfies `‖μ‖ ≤ dobrushinCoeff A`. -/
theorem norm_le_dobrushinCoeff_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {μ : ℂ} {z : ι → ℂ}
    (hz : ∃ i j : ι, z i ≠ z j) (heig : (A.map Complex.ofReal) *ᵥ z = μ • z) :
    ‖μ‖ ≤ dobrushinCoeff A :=
  Matrix.norm_le_dobrushinCoeff_of_mulVec_eq_smul hA hz heig

/-- Seneta's spectral bound (`μ ≠ 1` spectrum form): every eigenvalue `μ ≠ 1` in
`spectrum ℂ (A.map Complex.ofReal)` satisfies `‖μ‖ ≤ dobrushinCoeff A`. -/
theorem norm_le_dobrushinCoeff_of_mem_spectrum_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ ≤ dobrushinCoeff A :=
  Matrix.norm_le_dobrushinCoeff_of_mem_spectrum_ne_one hA hμ hne

/-- If `1` has algebraic multiplicity at least `2` in `(A.map Complex.ofReal).charpoly`, then
`1 ≤ dobrushinCoeff A`. -/
theorem one_le_dobrushinCoeff_of_two_le_rootMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι)
    (hm : 2 ≤ (A.map Complex.ofReal).charpoly.rootMultiplicity 1) :
    1 ≤ dobrushinCoeff A :=
  Matrix.one_le_dobrushinCoeff_of_two_le_rootMultiplicity hA hm

/-- Seneta's spectral bound (pointwise subdominant-root form): any subdominant root `μ` of
`(A.map Complex.ofReal).charpoly` satisfies `‖μ‖ ≤ dobrushinCoeff A`. -/
theorem norm_le_dobrushinCoeff_of_subdominant_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) {μ : ℂ}
    (hμ : (μ ≠ 1 ∧ (A.map Complex.ofReal).charpoly.IsRoot μ) ∨
      (μ = 1 ∧ 2 ≤ (A.map Complex.ofReal).charpoly.rootMultiplicity 1)) :
    ‖μ‖ ≤ dobrushinCoeff A :=
  Matrix.norm_le_dobrushinCoeff_of_subdominant_root hA hμ

/-- Seneta's spectral bound (supremum form): the supremum of subdominant eigenvalue moduli of
`A` is at most `dobrushinCoeff A`. -/
theorem sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    sSup {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (A.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (A.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} ≤ dobrushinCoeff A :=
  Matrix.sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff hA

/-- Spectral-gap lower bound: `1 - dobrushinCoeff A` is at most `1` minus the supremum of
subdominant eigenvalue moduli of `A`. -/
theorem one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) :
    1 - dobrushinCoeff A ≤
      1 - sSup {r : ℝ | ∃ μ : ℂ,
        ((μ ≠ 1 ∧ (A.map Complex.ofReal).charpoly.IsRoot μ) ∨
          (μ = 1 ∧ 2 ≤ (A.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
        r = ‖μ‖} :=
  Matrix.one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm hA

/-! ### 5. Attaining pairs, mutual self-dominance, and content-token subchain -/

/-- A token pair `(i, j)` attains the Dobrushin coefficient of `A` if
`tvDist (A i) (A j) = dobrushinCoeff A`. -/
def AttainsDobrushin {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) (i j : ι) : Prop :=
  tvDist (A i) (A j) = dobrushinCoeff A

/-- Definitional equation for `Papers.arxiv_2610_05558.AttainsDobrushin`. -/
theorem attainsDobrushin_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    AttainsDobrushin A i j = (tvDist (A i) (A j) = dobrushinCoeff A) := by
  rfl

/-- Characterization of `Papers.arxiv_2610_05558.AttainsDobrushin`. -/
@[simp, grind =]
theorem attainsDobrushin_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    AttainsDobrushin A i j ↔ tvDist (A i) (A j) = dobrushinCoeff A := by
  exact Iff.rfl

/-- Symmetry of `AttainsDobrushin`. -/
theorem AttainsDobrushin.symm {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ} {i j : ι}
    (h : AttainsDobrushin A i j) : AttainsDobrushin A j i := by
  rw [attainsDobrushin_iff] at h ⊢
  rwa [tvDist_comm]

/-- Every row-stochastic matrix on a nonempty finite state space admits a pair of rows `(i, j)`
attaining `dobrushinCoeff A`. -/
theorem exists_attainsDobrushin {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) :
    ∃ i j : ι, AttainsDobrushin A i j := by
  obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ij : ι × ι ↦ tvDist (A ij.1) (A ij.2))
  exact ⟨i, j, by rw [attainsDobrushin_iff, dobrushinCoeff_eq_sup'_tvDist hA, hij]⟩

/-- Any pair `(i, j)` attaining a strictly positive Dobrushin coefficient satisfies `i ≠ j`. -/
theorem AttainsDobrushin.ne_of_dobrushinCoeff_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {i j : ι} (h : AttainsDobrushin A i j) (hpos : 0 < dobrushinCoeff A) :
    i ≠ j := by
  rintro rfl
  rw [attainsDobrushin_iff, tvDist_self] at h
  linarith

/-- A token pair `(i, j)` is *mutually self-dominant* in `A` if each token attends to itself at
least as strongly as the other token attends to it: `A j i ≤ A i i ∧ A i j ≤ A j j`. -/
def IsMutuallySelfDominant {ι : Type*} (A : Matrix ι ι ℝ) (i j : ι) : Prop :=
  A j i ≤ A i i ∧ A i j ≤ A j j

/-- Definitional equation for `Papers.arxiv_2610_05558.IsMutuallySelfDominant`. -/
theorem isMutuallySelfDominant_def {ι : Type*} (A : Matrix ι ι ℝ) (i j : ι) :
    IsMutuallySelfDominant A i j = (A j i ≤ A i i ∧ A i j ≤ A j j) := by
  rfl

/-- Characterization of `Papers.arxiv_2610_05558.IsMutuallySelfDominant`. -/
@[simp, grind =]
theorem isMutuallySelfDominant_iff {ι : Type*} (A : Matrix ι ι ℝ) (i j : ι) :
    IsMutuallySelfDominant A i j ↔ A j i ≤ A i i ∧ A i j ≤ A j j := by
  exact Iff.rfl

/-- Symmetry of `IsMutuallySelfDominant`. -/
theorem IsMutuallySelfDominant.symm {ι : Type*} {A : Matrix ι ι ℝ} {i j : ι}
    (h : IsMutuallySelfDominant A i j) : IsMutuallySelfDominant A j i := by
  rw [isMutuallySelfDominant_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Every diagonal pair `(i, i)` is trivially mutually self-dominant. -/
theorem isMutuallySelfDominant_self {ι : Type*} (A : Matrix ι ι ℝ) (i : ι) :
    IsMutuallySelfDominant A i i := by
  rw [isMutuallySelfDominant_iff]
  exact ⟨le_rfl, le_rfl⟩

/-- Matrix `A` satisfies the exact residual Dobrushin bound condition if some token pair `(i, j)`
simultaneously attains `dobrushinCoeff A` and is mutually self-dominant. -/
def HasExactResidualBound {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ i j : ι, AttainsDobrushin A i j ∧ IsMutuallySelfDominant A i j

/-- Definitional equation for `Papers.arxiv_2610_05558.HasExactResidualBound`. -/
theorem hasExactResidualBound_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    HasExactResidualBound A = ∃ i j : ι, AttainsDobrushin A i j ∧ IsMutuallySelfDominant A i j := by
  rfl

/-- Characterization of `Papers.arxiv_2610_05558.HasExactResidualBound`. -/
@[simp, grind =]
theorem hasExactResidualBound_iff {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    HasExactResidualBound A ↔ ∃ i j : ι, AttainsDobrushin A i j ∧ IsMutuallySelfDominant A i j := by
  exact Iff.rfl

/-- Content-token subchain obtained by restricting `A` to a subset `C : Finset ι` and dividing
each row by its total mass over `C`. -/
noncomputable def contentSubchain {ι : Type*} (A : Matrix ι ι ℝ) (C : Finset ι) :
    Matrix C C ℝ :=
  Matrix.of fun i k ↦ A i.1 k.1 / ∑ m : C, A i.1 m.1

/-- Definitional equation for `Papers.arxiv_2610_05558.contentSubchain`. -/
theorem contentSubchain_def {ι : Type*} (A : Matrix ι ι ℝ) (C : Finset ι) :
    contentSubchain A C = Matrix.of fun i k ↦ A i.1 k.1 / ∑ m : C, A i.1 m.1 := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_05558.contentSubchain`. -/
@[simp, grind =]
theorem contentSubchain_apply {ι : Type*} (A : Matrix ι ι ℝ) (C : Finset ι) (i k : C) :
    contentSubchain A C i k = A i.1 k.1 / ∑ m : C, A i.1 m.1 := by
  rfl

/-- If `A` has nonnegative entries and every token `i ∈ C` assigns strictly positive total mass
to `C`, then `contentSubchain A C` is row-stochastic on `C`. -/
theorem contentSubchain_mem_rowStochastic {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA_nonneg : ∀ i k, 0 ≤ A i k)
    {C : Finset ι} (hC_pos : ∀ i : C, 0 < ∑ m : C, A i.1 m.1) :
    contentSubchain A C ∈ rowStochastic ℝ C := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i k ↦ div_nonneg (hA_nonneg i.1 k.1) (hC_pos i).le, fun i ↦ ?_⟩
  simp only [contentSubchain_apply, ← Finset.sum_div]
  exact div_self (hC_pos i).ne'

/-- If `A` has strictly positive entries and `C` is nonempty, then `contentSubchain A C` is
row-stochastic on `C`. -/
theorem contentSubchain_mem_rowStochastic_of_pos {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA_pos : ∀ i k, 0 < A i k)
    {C : Finset ι} (hC : C.Nonempty) :
    contentSubchain A C ∈ rowStochastic ℝ C := by
  obtain ⟨c₀, hc₀⟩ := hC
  exact contentSubchain_mem_rowStochastic (fun i k ↦ (hA_pos i k).le) fun i ↦
    Finset.sum_pos (fun m _ ↦ hA_pos i.1 m.1) ⟨⟨c₀, hc₀⟩, Finset.mem_univ _⟩

/-- For any nonempty subset `C : Finset ι` and nonempty finite query/key dimension `δ`,
`contentSubchain (softmaxAttention Q K) C` is row-stochastic on `C`. -/
theorem contentSubchain_softmaxAttention_mem_rowStochastic {ι δ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype δ] [Nonempty δ]
    (Q K : Matrix ι δ ℝ) {C : Finset ι} (hC : C.Nonempty) :
    contentSubchain (softmaxAttention Q K) C ∈ rowStochastic ℝ C :=
  contentSubchain_mem_rowStochastic_of_pos (softmaxAttention_pos Q K) hC

private lemma sum_pair01 (f : ({0, 1} : Finset (Fin 3)) → ℝ) :
    ∑ m : ({0, 1} : Finset (Fin 3)), f m =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases Finset.mem_singleton.mp hx with rfl; exact Or.inr rfl
  rw [huniv, Finset.sum_pair (by decide)]

private lemma eq_pair01 (x : ({0, 1} : Finset (Fin 3))) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl rfl
  · rcases Finset.mem_singleton.mp hv with rfl; exact Or.inr rfl

/-- Row rescaling on a content-token subset `C` does not commute with convex matrix averaging:
there exist row-stochastic matrices `A₁, A₂` on `Fin 3` and a subset `C` with strictly positive
row masses on `C` such that `contentSubchain` of their midpoint differs from the midpoint of
their `contentSubchain` matrices. -/
theorem exists_contentSubchain_avg_ne_avg_contentSubchain :
    ∃ (C : Finset (Fin 3)) (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ),
      A₁ ∈ rowStochastic ℝ (Fin 3) ∧
      A₂ ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ i : C, 0 < ∑ m : C, A₁ i.1 m.1) ∧
      (∀ i : C, 0 < ∑ m : C, A₂ i.1 m.1) ∧
      contentSubchain ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) C ≠
        (1 / 2 : ℝ) • contentSubchain A₁ C + (1 / 2 : ℝ) • contentSubchain A₂ C := by
  let C : Finset (Fin 3) := {0, 1}
  let c0 : C := ⟨0, by decide⟩
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then (1 / 2 : ℝ) else if k = 2 then (1 / 2 : ℝ) else 0)
    else (if k = 0 then 1 else 0)
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 1 then (1 : ℝ) else 0) else (if k = 0 then 1 else 0)
  refine ⟨C, A₁, A₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_rowStochastic_iff_sum]
    exact ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A₁],
      fun i ↦ by fin_cases i <;> norm_num [A₁, Fin.sum_univ_three]⟩
  · rw [mem_rowStochastic_iff_sum]
    exact ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A₂],
      fun i ↦ by fin_cases i <;> norm_num [A₂, Fin.sum_univ_three]⟩
  · intro i; rw [sum_pair01]; rcases eq_pair01 i with rfl | rfl <;> norm_num [A₁]
  · intro i; rw [sum_pair01]; rcases eq_pair01 i with rfl | rfl <;> norm_num [A₂]
  · intro hEq
    have h00 := congrFun (congrFun hEq c0) c0
    simp only [contentSubchain_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h00
    rw [sum_pair01 (fun m ↦ (1 / 2 : ℝ) * A₁ c0.1 m.1 + (1 / 2 : ℝ) * A₂ c0.1 m.1),
      sum_pair01 (fun m ↦ A₁ c0.1 m.1), sum_pair01 (fun m ↦ A₂ c0.1 m.1)] at h00
    norm_num [c0, A₁, A₂] at h00

/-- Non-transferability from the full token set to a content subchain: there exist a nontrivial
subset `C : Finset (Fin 3)` (`|C| ≥ 2`) and a row-stochastic matrix `A` on `Fin 3` with positive
row masses on `C` such that `HasExactResidualBound A` holds while `contentSubchain A C` fails
`HasExactResidualBound`. -/
theorem exists_hasExactResidualBound_not_contentSubchain :
    ∃ (C : Finset (Fin 3)) (hC : Nontrivial C) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ i : C, 0 < ∑ m : C, A i.1 m.1) ∧
      HasExactResidualBound A ∧
      ¬ @HasExactResidualBound C _ hC.to_nonempty (contentSubchain A C) := by
  let C : Finset (Fin 3) := {0, 1}
  let c0 : C := ⟨0, by decide⟩
  let c1 : C := ⟨1, by decide⟩
  have hC : Nontrivial C := ⟨⟨c0, c1, by decide⟩⟩
  have : Nonempty C := hC.to_nonempty
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 0 else 1 / 2)
    else if i = 1 then (if k = 1 then 0 else 1 / 2)
    else (if k = 2 then 1 else 0)
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have hCpos : ∀ i : C, 0 < ∑ m : C, A i.1 m.1 := fun i ↦ by
    rw [sum_pair01]; rcases eq_pair01 i with rfl | rfl <;> norm_num [A]
  have htv02 : tvDist (A 0) (A 2) = 1 / 2 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdobA : dobrushinCoeff A = 1 / 2 := by
    refine le_antisymm ?_ (htv02 ▸ tvDist_row_le_dobrushinCoeff hA 0 2)
    rw [dobrushinCoeff_le_iff_forall_tvDist_le hA]
    intro i j; rw [tvDist_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hexA : HasExactResidualBound A := by
    rw [hasExactResidualBound_iff]; refine ⟨0, 2, ?_, ?_⟩
    · rw [attainsDobrushin_iff, htv02, hdobA]
    · rw [isMutuallySelfDominant_iff]; norm_num [A]
  let S := contentSubchain A C
  have hS : S ∈ rowStochastic ℝ C :=
    contentSubchain_mem_rowStochastic (fun _ _ ↦ nonneg_of_mem_rowStochastic hA) hCpos
  have hS_00 : S c0 c0 = 0 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have hS_01 : S c0 c1 = 1 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have hS_10 : S c1 c0 = 1 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have hS_11 : S c1 c1 = 0 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have htvS : tvDist (S c0) (S c1) = 1 := by
    rw [tvDist_apply, sum_pair01, hS_00, hS_01, hS_10, hS_11]; norm_num
  have hdobS : dobrushinCoeff S = 1 :=
    le_antisymm (dobrushinCoeff_le_one hS) (htvS ▸ tvDist_row_le_dobrushinCoeff hS c0 c1)
  refine ⟨C, hC, A, hA, hCpos, hexA, ?_⟩
  rw [@hasExactResidualBound_iff C _ hC.to_nonempty]
  rintro ⟨i, j, hatt, hdom⟩
  rw [@attainsDobrushin_iff C _ hC.to_nonempty, hdobS, tvDist_apply, sum_pair01] at hatt
  rw [isMutuallySelfDominant_iff] at hdom
  rcases eq_pair01 i with rfl | rfl <;> rcases eq_pair01 j with rfl | rfl
  · norm_num [hS_00] at hatt
  · have h := hdom.1; change S c1 c0 ≤ S c0 c0 at h; linarith
  · have h := hdom.2; change S c1 c0 ≤ S c0 c0 at h; linarith
  · norm_num [hS_11] at hatt

/-- Non-transferability from a content subchain to the full token set: there exist a nontrivial
subset `C : Finset (Fin 3)` (`|C| ≥ 2`) and a row-stochastic matrix `A` on `Fin 3` with positive
row masses on `C` such that `contentSubchain A C` satisfies `HasExactResidualBound` while `A` fails
`HasExactResidualBound`. -/
theorem exists_contentSubchain_hasExactResidualBound_not_full :
    ∃ (C : Finset (Fin 3)) (hC : Nontrivial C) (A : Matrix (Fin 3) (Fin 3) ℝ),
      A ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ i : C, 0 < ∑ m : C, A i.1 m.1) ∧
      @HasExactResidualBound C _ hC.to_nonempty (contentSubchain A C) ∧
      ¬ HasExactResidualBound A := by
  let C : Finset (Fin 3) := {0, 1}
  let c0 : C := ⟨0, by decide⟩
  let c1 : C := ⟨1, by decide⟩
  have hC : Nontrivial C := ⟨⟨c0, c1, by decide⟩⟩
  have : Nonempty C := hC.to_nonempty
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0)
    else if i = 1 then (if k = 1 then 1 / 2 else if k = 2 then 1 / 2 else 0)
    else (if k = 0 then 1 else 0)
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have hCpos : ∀ i : C, 0 < ∑ m : C, A i.1 m.1 := fun i ↦ by
    rw [sum_pair01]; rcases eq_pair01 i with rfl | rfl <;> norm_num [A]
  let S := contentSubchain A C
  have hS : S ∈ rowStochastic ℝ C :=
    contentSubchain_mem_rowStochastic (fun _ _ ↦ nonneg_of_mem_rowStochastic hA) hCpos
  have hS_00 : S c0 c0 = 1 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have hS_01 : S c0 c1 = 0 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have hS_10 : S c1 c0 = 0 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have hS_11 : S c1 c1 = 1 := by
    dsimp [S]; rw [contentSubchain_apply, sum_pair01]; norm_num [c0, c1, A]
  have htvS : tvDist (S c0) (S c1) = 1 := by
    rw [tvDist_apply, sum_pair01, hS_00, hS_01, hS_10, hS_11]; norm_num
  have hdobS : dobrushinCoeff S = 1 :=
    le_antisymm (dobrushinCoeff_le_one hS) (htvS ▸ tvDist_row_le_dobrushinCoeff hS c0 c1)
  have hexS : @HasExactResidualBound C _ hC.to_nonempty S := by
    rw [@hasExactResidualBound_iff C _ hC.to_nonempty]
    refine ⟨c0, c1, ?_, ?_⟩
    · rw [@attainsDobrushin_iff C _ hC.to_nonempty, htvS, hdobS]
    · rw [isMutuallySelfDominant_iff, hS_00, hS_01, hS_10, hS_11]; constructor <;> norm_num
  have htvA : tvDist (A 1) (A 2) = 1 := by
    rw [tvDist_apply, Fin.sum_univ_three]; norm_num [A]
  have hdobA : dobrushinCoeff A = 1 :=
    le_antisymm (dobrushinCoeff_le_one hA) (htvA ▸ tvDist_row_le_dobrushinCoeff hA 1 2)
  have hnotA : ¬ HasExactResidualBound A := by
    rw [hasExactResidualBound_iff]; rintro ⟨i, j, hatt, hdom⟩
    rw [attainsDobrushin_iff, hdobA, tvDist_apply, Fin.sum_univ_three] at hatt
    rw [isMutuallySelfDominant_iff] at hdom
    fin_cases i <;> fin_cases j <;> revert hatt hdom <;> norm_num [A]
  exact ⟨C, hC, A, hA, hCpos, hexS, hnotA⟩

end Papers.arxiv_2610_05558
