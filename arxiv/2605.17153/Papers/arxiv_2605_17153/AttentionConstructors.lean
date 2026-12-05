module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Troxell, Yulia Alexandr, Sofia Hunt,
   Stephanie Lei, Guido Montúfar, "Stress-Testing Neural Network Verifiers with Provably Robust
   Instances", arXiv:2605.17153 (v1), https://arxiv.org/abs/2605.17153v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17153.Basic
public import PaperLib.Analysis.Convex.SoftmaxLipschitz
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Attention Module Robustness Constructors

Formalizes the attention robustness constructors (`arXiv:2605.17153v1`, Sec. 2.3, App. A.6–A.7):
fixed-pattern softmax attention (`attentionScorePattern_stable`, `l1Norm_attnWeights_sub_le`,
`softmaxAttn_twoInfty_sub_le`, `softmaxAttn_frobenius_sub_le`, `fixedPatternAttention_robust`),
dominant-key linear attention (`dominantKey_closeness`, `dominantKeyAttention_perturbation`,
`dominantKeyAttention_robust`), and joint witness `attentionConstructors_joint_witness`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2605_17153

open scoped BigOperators NNReal
open Matrix

section MatrixEntryNorm

/-- Entrywise $\ell_\infty$ norm $\|X\|_\infty = \max_{i,j} |X_{ij}|$ on `Matrix m n ℝ`. -/
noncomputable def matrixEntryLinftyNorm {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ℝ := ‖fun i j ↦ X i j‖
lemma matrixEntryLinftyNorm_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    matrixEntryLinftyNorm X = ‖fun i j ↦ X i j‖ := by rfl
lemma matrixEntryLinftyNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ matrixEntryLinftyNorm X := by rw [matrixEntryLinftyNorm_def]; exact norm_nonneg _

/-- Entrywise characterization of `matrixEntryLinftyNorm` for `0 ≤ ε`. -/
theorem matrixEntryLinftyNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    matrixEntryLinftyNorm X ≤ ε ↔ ∀ i j, |X i j| ≤ ε := by
  rw [matrixEntryLinftyNorm_def, pi_norm_le_iff_of_nonneg hε]
  exact forall_congr' fun i ↦ by rw [pi_norm_le_iff_of_nonneg hε]; simp [Real.norm_eq_abs]

private lemma l2Norm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  simpa [l2Norm_def] using norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
private lemma l2Norm_sub_triangle_four {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    l2Norm (a - b) ≤ l2Norm (a - c) + l2Norm (c - d) + l2Norm (b - d) := by
  have h : a - b = (a - c) + ((c - d) - (b - d)) := by ext k; simp
  rw [h]; linarith [l2Norm_add_le (a - c) ((c - d) - (b - d)), l2Norm_sub_le (c - d) (b - d)]

/-- Row-wise Euclidean drift bound from entrywise matrix $\ell_\infty$ perturbation. -/
theorem l2Norm_row_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {X X₀ : Matrix m n ℝ} {ε : ℝ} (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε)
    (hε : 0 ≤ ε) (i : m) : l2Norm (X i - X₀ i) ≤ ε * √(Fintype.card n : ℝ) := by
  have hrow : ‖X i - X₀ i‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).2 fun j ↦ by
    simpa [Real.norm_eq_abs] using (matrixEntryLinftyNorm_le_iff (X - X₀) hε).mp hX i j
  exact (l2Norm_le_sqrt_mul_linfty _).trans
    ((mul_le_mul_of_nonneg_left hrow (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

private lemma l2Norm_row_sub_fin {n d_tok : ℕ} {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} {ε : ℝ}
    (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) (r : Fin n) :
    l2Norm (X r - X₀ r) ≤ ε * √(d_tok : ℝ) := by
  simpa [Fintype.card_fin] using l2Norm_row_sub_le hX hε r

private lemma l2Norm_mul_row_le {n d_tok d_v : ℕ} (ΔX : Matrix (Fin n) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (i : Fin n) :
    l2Norm ((ΔX * W_V) i) ≤ matrixL2OpNorm W_V * l2Norm (ΔX i) := by
  rw [show (ΔX * W_V) i = W_Vᵀ *ᵥ ΔX i from funext fun k ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
  exact l2Norm_transpose_mulVec_le_l2OpNorm W_V (ΔX i)

private lemma matrixTwoInftyNorm_sub_mul_le {n d_tok d_v : ℕ}
    {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ)
    {ε : ℝ} (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) :
    matrixTwoInftyNorm ((X - X₀) * W_V) ≤ ε * √(d_tok : ℝ) * matrixL2OpNorm W_V := by
  have hW := matrixL2OpNorm_nonneg W_V
  refine matrixTwoInftyNorm_le_of_forall _ (by positivity) fun i ↦
    ((l2Norm_mul_row_le (X - X₀) W_V i).trans (mul_le_mul_of_nonneg_left
      (l2Norm_row_sub_fin hX hε i) hW)).trans_eq (by ring)

end MatrixEntryNorm

section FixedSoftmaxAttention

variable {n d_tok d_v : ℕ}

/-- Scaled dot-product attention score kernel $M = W_Q W_K^\top / \sqrt{d_k}$. -/
noncomputable def scoreKernel (d_k : ℕ) (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) :
    Matrix (Fin d_tok) (Fin d_tok) ℝ := (1 / √(d_k : ℝ)) • (W_Q * W_Kᵀ)
lemma scoreKernel_def (d_k : ℕ) (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) :
    scoreKernel d_k W_Q W_K = (1 / √(d_k : ℝ)) • (W_Q * W_Kᵀ) := by rfl

/-- Attention score matrix $S(X) = X M X^\top$. -/
def scoreMatrix (M : Matrix (Fin d_tok) (Fin d_tok) ℝ) (X : Matrix (Fin n) (Fin d_tok) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := X * M * Xᵀ
lemma scoreMatrix_def (M : Matrix (Fin d_tok) (Fin d_tok) ℝ) (X : Matrix (Fin n) (Fin d_tok) ℝ) :
    scoreMatrix M X = X * M * Xᵀ := by rfl
@[simp] lemma scoreMatrix_apply (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (i j : Fin n) :
    scoreMatrix M X i j = dotProduct (X i) (M *ᵥ X j) := by
  rw [scoreMatrix_def, Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_assoc]

/-- Row-wise softmax attention weight matrix $A(X) = \mathrm{softmax}(S(X))$. -/
noncomputable def attnWeights (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X : Matrix (Fin n) (Fin d_tok) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i ↦ Finset.univ.softmax (scoreMatrix M X i)
lemma attnWeights_def (M : Matrix (Fin d_tok) (Fin d_tok) ℝ) (X : Matrix (Fin n) (Fin d_tok) ℝ) :
    attnWeights M X = fun i ↦ Finset.univ.softmax (scoreMatrix M X i) := by rfl
@[simp] lemma attnWeights_apply (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (i j : Fin n) :
    attnWeights M X i j = Finset.univ.softmax (scoreMatrix M X i) j := by rfl

private lemma l1Norm_attnWeights_row [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (i : Fin n) : l1Norm (attnWeights M X i) = 1 := by
  rw [l1Norm_def]; simp_rw [attnWeights_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (Finset.softmax_nonneg _ _ j)]
  exact Finset.sum_softmax Finset.univ_nonempty _

/-- Single-head softmax attention output $\mathrm{Attn}(X) = A(X) (X W_V)$. -/
noncomputable def softmaxAttn (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (X : Matrix (Fin n) (Fin d_tok) ℝ) :
    Matrix (Fin n) (Fin d_v) ℝ := attnWeights M X * (X * W_V)
lemma softmaxAttn_def (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (X : Matrix (Fin n) (Fin d_tok) ℝ) :
    softmaxAttn M W_V X = attnWeights M X * (X * W_V) := by rfl

/-- Score-gap perturbation coefficient $C_{ipj}(\epsilon)$ for softmax attention. -/
noncomputable def scoreGapC (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (i p j : Fin n) (ε : ℝ) : ℝ :=
  √(d_tok : ℝ) * matrixL2OpNorm M * (l2Norm (X₀ p - X₀ j) + 2 * l2Norm (X₀ i)) +
    2 * ε * (d_tok : ℝ) * matrixL2OpNorm M
lemma scoreGapC_def (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (i p j : Fin n) (ε : ℝ) : scoreGapC M X₀ i p j ε =
      √(d_tok : ℝ) * matrixL2OpNorm M * (l2Norm (X₀ p - X₀ j) + 2 * l2Norm (X₀ i)) +
        2 * ε * (d_tok : ℝ) * matrixL2OpNorm M := by rfl

private lemma abs_bilinear_perturbation_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u u₀ v v₀ : Fin d → ℝ) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : l2Norm (u - u₀) ≤ a) (hb : l2Norm (v - v₀) ≤ b) :
    |dotProduct u (M *ᵥ v) - dotProduct u₀ (M *ᵥ v₀)| ≤
      matrixL2OpNorm M * (a * l2Norm v₀ + l2Norm u₀ * b + a * b) := by
  have hsp : dotProduct u (M *ᵥ v) - dotProduct u₀ (M *ᵥ v₀) = dotProduct (u - u₀) (M *ᵥ v₀) +
      dotProduct u₀ (M *ᵥ (v - v₀)) + dotProduct (u - u₀) (M *ᵥ (v - v₀)) := by
    simp only [sub_dotProduct, dotProduct_sub, mulVec_sub]; ring
  have hm := matrixL2OpNorm_nonneg M
  have hb1 := (abs_dotProduct_mulVec_le_l2OpNorm M (u - u₀) v₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hm) (l2Norm_nonneg _))
  have hb2 := (abs_dotProduct_mulVec_le_l2OpNorm M u₀ (v - v₀)).trans
    (mul_le_mul_of_nonneg_left hb (mul_nonneg hm (l2Norm_nonneg _)))
  have hb3 := (abs_dotProduct_mulVec_le_l2OpNorm M (u - u₀) (v - v₀)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ha hm) hb (l2Norm_nonneg _) (mul_nonneg hm ha0))
  rw [hsp]; exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith)

/-- Bilinear score-gap perturbation bound. -/
theorem abs_scoreGap_sub_le (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} {ε : ℝ}
    (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) (i p j : Fin n) :
    |(scoreMatrix M X i p - scoreMatrix M X i j) -
        (scoreMatrix M X₀ i p - scoreMatrix M X₀ i j)| ≤ ε * scoreGapC M X₀ i p j ε := by
  simp only [scoreMatrix_apply, ← mulVec_sub, ← dotProduct_sub]
  have hdpj : l2Norm ((X p - X j) - (X₀ p - X₀ j)) ≤ 2 * ε * √(d_tok : ℝ) := by
    rw [show (X p - X j) - (X₀ p - X₀ j) = (X p - X₀ p) - (X j - X₀ j) by ext k; simp; ring]
    linarith [l2Norm_sub_le (X p - X₀ p) (X j - X₀ j),
      l2Norm_row_sub_fin hX hε p, l2Norm_row_sub_fin hX hε j]
  refine (abs_bilinear_perturbation_le M (X i) (X₀ i) (X p - X j) (X₀ p - X₀ j) (by positivity)
    (l2Norm_row_sub_fin hX hε i) hdpj).trans_eq ?_
  rw [scoreGapC_def, show 2 * ε * (d_tok : ℝ) = 2 * ε * (√(d_tok : ℝ) * √(d_tok : ℝ)) by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]]; ring

/-- **Attention score-pattern stability** under strict nominal score margins. -/
theorem attentionScorePattern_stable (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (piStar : Fin n → Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hStab : ∀ i, ∀ j ≠ piStar i, ε * scoreGapC M X₀ i (piStar i) j ε <
      scoreMatrix M X₀ i (piStar i) - scoreMatrix M X₀ i j) :
    ∀ X, matrixEntryLinftyNorm (X - X₀) ≤ ε → ∀ i, ∀ j ≠ piStar i,
      scoreMatrix M X i j < scoreMatrix M X i (piStar i) := fun X hX i j hj ↦ by
  linarith [(abs_sub_le_iff.mp (abs_scoreGap_sub_le M hX hε i (piStar i) j)).2, hStab i j hj]

/-- Entrywise score perturbation constant $\bar B_S(\epsilon)$. -/
noncomputable def scoreEntryBound [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (ε : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty fun p ↦ √(d_tok : ℝ) *
    matrixL2OpNorm M * (l2Norm (X₀ p.1) + l2Norm (X₀ p.2)) + ε * (d_tok : ℝ) * matrixL2OpNorm M
lemma scoreEntryBound_def [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (ε : ℝ) :
    scoreEntryBound M X₀ ε = (Finset.univ : Finset (Fin n × Fin n)).sup'
      Finset.univ_nonempty fun p ↦ √(d_tok : ℝ) * matrixL2OpNorm M *
        (l2Norm (X₀ p.1) + l2Norm (X₀ p.2)) + ε * (d_tok : ℝ) * matrixL2OpNorm M := by rfl
lemma scoreEntryBound_nonneg [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ scoreEntryBound M X₀ ε := by
  rw [scoreEntryBound_def]; have := matrixL2OpNorm_nonneg M; have := l2Norm_nonneg (X₀ 0)
  exact le_trans (by positivity) (Finset.le_sup' _ (Finset.mem_univ (0, 0)))

/-- Uniform entrywise score perturbation bound. -/
theorem linftyNorm_scoreMatrix_row_sub_le [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} {ε : ℝ}
    (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) (i : Fin n) :
    ‖scoreMatrix M X i - scoreMatrix M X₀ i‖ ≤ ε * scoreEntryBound M X₀ ε := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε (scoreEntryBound_nonneg M X₀ hε))]
  intro j; simp only [Pi.sub_apply, Real.norm_eq_abs, scoreMatrix_apply]
  calc |dotProduct (X i) (M *ᵥ X j) - dotProduct (X₀ i) (M *ᵥ X₀ j)|
      ≤ ε * (√(d_tok : ℝ) * matrixL2OpNorm M * (l2Norm (X₀ i) + l2Norm (X₀ j)) +
          ε * (√(d_tok : ℝ) * √(d_tok : ℝ)) * matrixL2OpNorm M) :=
        (abs_bilinear_perturbation_le M (X i) (X₀ i) (X j) (X₀ j) (by positivity)
          (l2Norm_row_sub_fin hX hε i) (l2Norm_row_sub_fin hX hε j)).trans_eq (by ring)
    _ ≤ ε * scoreEntryBound M X₀ ε := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), scoreEntryBound_def]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p : Fin n × Fin n ↦
          √(d_tok : ℝ) * matrixL2OpNorm M * (l2Norm (X₀ p.1) + l2Norm (X₀ p.2)) +
            ε * (d_tok : ℝ) * matrixL2OpNorm M) (Finset.mem_univ (i, j))) hε

/-- Row-wise $\ell_1$ bound for softmax weights via `Convexity.sum_abs_softmax_sub_le`. -/
theorem l1Norm_attnWeights_sub_le [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} {ε : ℝ}
    (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) (i : Fin n) :
    l1Norm (attnWeights M X i - attnWeights M X₀ i) ≤
      (n : ℝ) / 2 * ε * scoreEntryBound M X₀ ε := by
  rw [l1Norm_def]
  refine (Convexity.sum_abs_softmax_sub_le (scoreMatrix M X i) (scoreMatrix M X₀ i)).trans ?_
  rw [Fintype.card_fin, mul_assoc]
  exact mul_le_mul_of_nonneg_left (linftyNorm_scoreMatrix_row_sub_le M hX hε i) (by positivity)

/-- Attention output Lipschitz-type constant $L_{\mathrm{attn}}(\epsilon)$. -/
noncomputable def lAttn [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (ε : ℝ) : ℝ :=
  (n : ℝ) / 2 * scoreEntryBound M X₀ ε * matrixTwoInftyNorm (X₀ * W_V) + √(d_tok : ℝ) *
    matrixL2OpNorm W_V + (n : ℝ) / 2 * ε * scoreEntryBound M X₀ ε * √(d_tok : ℝ) *
    matrixL2OpNorm W_V
lemma lAttn_def [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ) (W_V : Matrix (Fin d_tok)
    (Fin d_v) ℝ) (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (ε : ℝ) : lAttn M W_V X₀ ε =
      (n : ℝ) / 2 * scoreEntryBound M X₀ ε * matrixTwoInftyNorm (X₀ * W_V) + √(d_tok : ℝ) *
        matrixL2OpNorm W_V + (n : ℝ) / 2 * ε * scoreEntryBound M X₀ ε * √(d_tok : ℝ) *
        matrixL2OpNorm W_V := by rfl
lemma lAttn_nonneg [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (X₀ : Matrix (Fin n) (Fin d_tok) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ lAttn M W_V X₀ ε := by
  rw [lAttn_def]; have := scoreEntryBound_nonneg M X₀ hε
  have := matrixTwoInftyNorm_nonneg (X₀ * W_V); have := matrixL2OpNorm_nonneg W_V; positivity

private lemma l2Norm_mul_row_le_l1Norm_mul_twoInfty
    (W : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin d_v) ℝ) (i : Fin n) :
    l2Norm ((W * Z) i) ≤ l1Norm (W i) * matrixTwoInftyNorm Z := by
  rw [l2Norm_def, show WithLp.toLp 2 ((W * Z) i) = ∑ j : Fin n, W i j • WithLp.toLp 2 (Z j) from
    by ext k; simp [Matrix.mul_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul], l1Norm_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, ← l2Norm_def]
  exact mul_le_mul_of_nonneg_left (l2Norm_row_le_matrixTwoInftyNorm Z j) (abs_nonneg _)

private lemma softmaxAttn_sub_eq (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (X X₀ : Matrix (Fin n) (Fin d_tok) ℝ) :
    softmaxAttn M W_V X - softmaxAttn M W_V X₀ = (attnWeights M X - attnWeights M X₀) *
      (X₀ * W_V) + attnWeights M X₀ * ((X - X₀) * W_V) +
        (attnWeights M X - attnWeights M X₀) * ((X - X₀) * W_V) := by
  have hXV : X * W_V = (X - X₀) * W_V + X₀ * W_V := by rw [← Matrix.add_mul, sub_add_cancel]
  rw [softmaxAttn_def, softmaxAttn_def, hXV, Matrix.mul_add]; simp only [Matrix.sub_mul]; abel

/-- $(2,\infty)$-norm perturbation bound for softmax attention. -/
theorem softmaxAttn_twoInfty_sub_le [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} {ε : ℝ}
    (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) :
    matrixTwoInftyNorm (softmaxAttn M W_V X - softmaxAttn M W_V X₀) ≤ ε * lAttn M W_V X₀ ε := by
  refine matrixTwoInftyNorm_le_of_forall _ (mul_nonneg hε (lAttn_nonneg M W_V X₀ hε)) fun i ↦ ?_
  rw [softmaxAttn_sub_eq]
  set dA := attnWeights M X - attnWeights M X₀; set V₀ := X₀ * W_V; set dV := (X - X₀) * W_V
  have hdA := l1Norm_attnWeights_sub_le M hX hε i
  have hdV := matrixTwoInftyNorm_sub_mul_le W_V hX hε
  have h1 := (l2Norm_mul_row_le_l1Norm_mul_twoInfty dA V₀ i).trans
    (mul_le_mul_of_nonneg_right hdA (matrixTwoInftyNorm_nonneg V₀))
  have h2 := ((l2Norm_mul_row_le_l1Norm_mul_twoInfty (attnWeights M X₀) dV i).trans
    (by rw [l1Norm_attnWeights_row M X₀ i, one_mul])).trans hdV
  have h3 := (l2Norm_mul_row_le_l1Norm_mul_twoInfty dA dV i).trans (mul_le_mul hdA hdV
    (matrixTwoInftyNorm_nonneg dV) (by have := scoreEntryBound_nonneg M X₀ hε; positivity))
  have htri : l2Norm ((dA * V₀ + attnWeights M X₀ * dV + dA * dV) i) ≤
      l2Norm ((dA * V₀) i) + l2Norm ((attnWeights M X₀ * dV) i) + l2Norm ((dA * dV) i) :=
    (l2Norm_add_le ((dA * V₀ + attnWeights M X₀ * dV) i) ((dA * dV) i)).trans
      (add_le_add (l2Norm_add_le ((dA * V₀) i) ((attnWeights M X₀ * dV) i)) le_rfl)
  rw [lAttn_def]; linarith

/-- Frobenius-norm perturbation bound for softmax attention. -/
theorem softmaxAttn_frobenius_sub_le [NeZero n] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} {ε : ℝ}
    (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε) (hε : 0 ≤ ε) :
    matrixFrobeniusNorm (softmaxAttn M W_V X - softmaxAttn M W_V X₀) ≤
      √(n : ℝ) * lAttn M W_V X₀ ε * ε :=
  (((matrixFrobeniusNorm_le_sqrt_mul_twoInfty _).trans_eq (by rw [Fintype.card_fin])).trans
    (mul_le_mul_of_nonneg_left (softmaxAttn_twoInfty_sub_le M W_V hX hε)
      (Real.sqrt_nonneg _))).trans_eq (by ring)

private lemma robust_of_frobenius_bound {C : Type*} [Fintype C] [DecidableEq C] [Nontrivial C]
    (G : Matrix (Fin n) (Fin d_tok) ℝ → Matrix (Fin n) (Fin d_v) ℝ)
    (h : Matrix (Fin n) (Fin d_v) ℝ → C → ℝ) (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (y : C)
    {ε Lh B : ℝ} (hLh : 0 ≤ Lh) (hLip : ∀ r : C, ∀ Z₁ Z₂ : Matrix (Fin n) (Fin d_v) ℝ,
      |h Z₁ r - h Z₂ r| ≤ Lh * matrixFrobeniusNorm (Z₁ - Z₂))
    (hFrob : ∀ X, matrixEntryLinftyNorm (X - X₀) ≤ ε → matrixFrobeniusNorm (G X - G X₀) ≤ B)
    (hMargin : 2 * Lh * B < margin (fun X ↦ h (G X)) y X₀) :
    IsRobustOn (fun X ↦ h (G X)) y {X | matrixEntryLinftyNorm (X - X₀) ≤ ε} := by
  have hne : (Finset.univ.erase y).Nonempty :=
    let ⟨k₀, hk₀⟩ := exists_ne y; ⟨k₀, Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ _⟩⟩
  rw [isRobustOn_iff_margin_pos _ _ _ hne]; intro X hX; rw [lt_margin_iff _ _ _ hne]; intro k hk
  have hdiff : ∀ r : C, |h (G X) r - h (G X₀) r| ≤ Lh * B := fun r ↦
    (hLip r (G X) (G X₀)).trans (mul_le_mul_of_nonneg_left (hFrob X hX) hLh)
  have hnom := margin_le_perClassMargin (fun Z ↦ h (G Z)) y X₀ hk
  rw [perClassMargin_apply] at hnom ⊢
  linarith [(abs_sub_le_iff.mp (hdiff y)).2, (abs_sub_le_iff.mp (hdiff k)).1]

/-- **Fixed-pattern attention robustness**: certifies fixed row maximizers and `IsRobustOn`. -/
theorem fixedPatternAttention_robust [NeZero n] {C : Type*} [Fintype C] [DecidableEq C]
    [Nontrivial C] (M : Matrix (Fin d_tok) (Fin d_tok) ℝ) (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ)
    (h : Matrix (Fin n) (Fin d_v) ℝ → C → ℝ) (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (y : C)
    (piStar : Fin n → Fin n) {ε Lh : ℝ} (hε : 0 ≤ ε) (hLh : 0 ≤ Lh)
    (hLip : ∀ r : C, ∀ Z₁ Z₂ : Matrix (Fin n) (Fin d_v) ℝ,
      |h Z₁ r - h Z₂ r| ≤ Lh * matrixFrobeniusNorm (Z₁ - Z₂))
    (hStab : ∀ i, ∀ j ≠ piStar i, ε * scoreGapC M X₀ i (piStar i) j ε <
      scoreMatrix M X₀ i (piStar i) - scoreMatrix M X₀ i j)
    (hMargin : 2 * Lh * √(n : ℝ) * lAttn M W_V X₀ ε * ε <
      margin (fun X ↦ h (softmaxAttn M W_V X)) y X₀) :
    (∀ X, matrixEntryLinftyNorm (X - X₀) ≤ ε →
        ∀ i, ∀ j ≠ piStar i, scoreMatrix M X i j < scoreMatrix M X i (piStar i)) ∧
      IsRobustOn (fun X ↦ h (softmaxAttn M W_V X)) y {X | matrixEntryLinftyNorm (X - X₀) ≤ ε} :=
  ⟨attentionScorePattern_stable M X₀ piStar hε hStab,
    robust_of_frobenius_bound (softmaxAttn M W_V) h X₀ y hLh hLip
      (fun _ hX ↦ softmaxAttn_frobenius_sub_le M W_V hX hε) (by linarith)⟩

end FixedSoftmaxAttention

section DominantKeyLinearAttention

variable {n d_tok d_k d_v d_φ : ℕ}

/-- Unnormalized linear-attention weight $\langle \phi(q^{(i)}), \phi(k^{(j)}) \rangle$. -/
def linWeight (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)) (X : Matrix (Fin n) (Fin d_tok) ℝ) (i j : Fin n) : ℝ :=
  dotProduct (φ ((X * W_Q) i)) (φ ((X * W_K) j))
lemma linWeight_def (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (i j : Fin n) :
    linWeight W_Q W_K φ X i j = dotProduct (φ ((X * W_Q) i)) (φ ((X * W_K) j)) := by rfl
lemma linWeight_nonneg (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    {φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)} (hφ : ∀ v m, 0 ≤ φ v m) (X : Matrix (Fin n) (Fin d_tok) ℝ)
    (i j : Fin n) : 0 ≤ linWeight W_Q W_K φ X i j := by
  rw [linWeight_def, dotProduct]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hφ _ m) (hφ _ m)

/-- Normalized linear-attention weight $\alpha_{ij}(X) = w_{ij}(X) / \sum_\ell w_{i\ell}(X)$. -/
noncomputable def linAlpha (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)) (X : Matrix (Fin n) (Fin d_tok) ℝ) (i j : Fin n) : ℝ :=
  linWeight W_Q W_K φ X i j / ∑ ℓ, linWeight W_Q W_K φ X i ℓ
lemma linAlpha_def (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (i j : Fin n) : linAlpha W_Q W_K φ X i j =
      linWeight W_Q W_K φ X i j / ∑ ℓ, linWeight W_Q W_K φ X i ℓ := by rfl
lemma linAlpha_nonneg (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    {φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)} (hφ : ∀ v m, 0 ≤ φ v m) (X : Matrix (Fin n) (Fin d_tok) ℝ)
    (i j : Fin n) : 0 ≤ linAlpha W_Q W_K φ X i j :=
  div_nonneg (linWeight_nonneg W_Q W_K hφ X i j)
    (Finset.sum_nonneg fun ℓ _ ↦ linWeight_nonneg W_Q W_K hφ X i ℓ)
lemma sum_linAlpha (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) {i : Fin n} (hpos : 0 < ∑ ℓ, linWeight W_Q W_K φ X i ℓ) :
    ∑ j, linAlpha W_Q W_K φ X i j = 1 := by
  simp_rw [linAlpha_def, ← Finset.sum_div]; exact div_self hpos.ne'

/-- Dominant-key linear attention output: row `i` equals `∑ j, α_{ij}(X) • (X * W_V) j`. -/
noncomputable def linAttn (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) : Matrix (Fin n) (Fin d_v) ℝ :=
  fun i ↦ ∑ j : Fin n, linAlpha W_Q W_K φ X i j • ((X * W_V) j)
lemma linAttn_def (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) : linAttn W_Q W_K W_V φ X =
      fun i ↦ ∑ j : Fin n, linAlpha W_Q W_K φ X i j • ((X * W_V) j) := by rfl
@[simp] lemma linAttn_apply (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (i : Fin n) :
    linAttn W_Q W_K W_V φ X i = ∑ j : Fin n, linAlpha W_Q W_K φ X i j • ((X * W_V) j) := by rfl

/-- Row-wise dominant-key condition for linear attention. -/
def rowDominant (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ))
    (X : Matrix (Fin n) (Fin d_tok) ℝ) (jStar : Fin n → Fin n) (rho_row : Fin n → ℝ)
    (i : Fin n) : Prop :=
  (0 < ∑ ℓ, linWeight W_Q W_K φ X i ℓ) ∧
    rho_row i * ∑ j ∈ Finset.univ.erase (jStar i), linWeight W_Q W_K φ X i j ≤
      linWeight W_Q W_K φ X i (jStar i)
lemma rowDominant_def (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)) (X : Matrix (Fin n) (Fin d_tok) ℝ)
    (jStar : Fin n → Fin n) (rho_row : Fin n → ℝ) (i : Fin n) :
    rowDominant W_Q W_K φ X jStar rho_row i = ((0 < ∑ ℓ, linWeight W_Q W_K φ X i ℓ) ∧
      rho_row i * ∑ j ∈ Finset.univ.erase (jStar i), linWeight W_Q W_K φ X i j ≤
        linWeight W_Q W_K φ X i (jStar i)) := by rfl

/-- Maximum Euclidean distance from `V k` to any other value row `V j` (`j ≠ k`). -/
noncomputable def rowValueSpread (V : Matrix (Fin n) (Fin d_v) ℝ) (k : Fin n) : ℝ :=
  (((Finset.univ.erase k).sup fun j ↦ ‖WithLp.toLp 2 (V j - V k)‖₊ : ℝ≥0) : ℝ)
lemma rowValueSpread_def (V : Matrix (Fin n) (Fin d_v) ℝ) (k : Fin n) : rowValueSpread V k =
    (((Finset.univ.erase k).sup fun j ↦ ‖WithLp.toLp 2 (V j - V k)‖₊ : ℝ≥0) : ℝ) := by rfl
lemma rowValueSpread_nonneg (V : Matrix (Fin n) (Fin d_v) ℝ) (k : Fin n) :
    0 ≤ rowValueSpread V k := NNReal.coe_nonneg _
lemma l2Norm_sub_le_rowValueSpread (V : Matrix (Fin n) (Fin d_v) ℝ) {j k : Fin n} (hjk : j ≠ k) :
    l2Norm (V j - V k) ≤ rowValueSpread V k := by
  rw [l2Norm_def, rowValueSpread_def]; exact_mod_cast Finset.le_sup
    (f := fun r ↦ ‖WithLp.toLp 2 (V r - V k)‖₊) (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
lemma rowValueSpread_le_of_forall (V : Matrix (Fin n) (Fin d_v) ℝ) (k : Fin n) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ j ≠ k, l2Norm (V j - V k) ≤ B) : rowValueSpread V k ≤ B := by
  rw [rowValueSpread_def]; refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun j hj ↦ ?_)).trans_eq
    (Real.coe_toNNReal B hB)
  rw [Real.le_toNNReal_iff_coe_le hB]; simpa [l2Norm_def] using h j (Finset.mem_erase.mp hj).1

/-- Maximum nominal value spread $D_V(X_0)$. -/
noncomputable def maxValueSpread [NeZero n] (V : Matrix (Fin n) (Fin d_v) ℝ)
    (jStar : Fin n → Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ rowValueSpread V (jStar i)
lemma maxValueSpread_def [NeZero n] (V : Matrix (Fin n) (Fin d_v) ℝ) (jStar : Fin n → Fin n) :
    maxValueSpread V jStar =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ rowValueSpread V (jStar i) := by rfl
lemma maxValueSpread_nonneg [NeZero n] (V : Matrix (Fin n) (Fin d_v) ℝ) (jStar : Fin n → Fin n) :
    0 ≤ maxValueSpread V jStar := (rowValueSpread_nonneg V (jStar 0)).trans
  (Finset.le_sup' (fun i ↦ rowValueSpread V (jStar i)) (Finset.mem_univ 0))
lemma rowValueSpread_le_maxValueSpread [NeZero n] (V : Matrix (Fin n) (Fin d_v) ℝ)
    (jStar : Fin n → Fin n) (i : Fin n) : rowValueSpread V (jStar i) ≤ maxValueSpread V jStar :=
  Finset.le_sup' (fun r ↦ rowValueSpread V (jStar r)) (Finset.mem_univ i)

/-- **Closeness to the dominant value**: bounds row `i` deviation from `(X * W_V) (jStar i)`. -/
theorem dominantKey_closeness (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) {φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)}
    (hφ : ∀ v m, 0 ≤ φ v m) (X : Matrix (Fin n) (Fin d_tok) ℝ) (jStar : Fin n → Fin n)
    (rho_row : Fin n → ℝ) (i : Fin n) (hrho : 0 ≤ rho_row i)
    (hDom : rowDominant W_Q W_K φ X jStar rho_row i) :
    l2Norm (linAttn W_Q W_K W_V φ X i - (X * W_V) (jStar i)) ≤
      (1 / (1 + rho_row i)) * rowValueSpread (X * W_V) (jStar i) := by
  rw [rowDominant_def] at hDom; rcases hDom with ⟨hpos, hdom⟩
  set k := jStar i; set V := X * W_V
  have hS0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase k) ↦
    linWeight_nonneg W_Q W_K hφ X i j
  have hmass : ∑ j ∈ Finset.univ.erase k, linAlpha W_Q W_K φ X i j ≤ 1 / (1 + rho_row i) := by
    have hsplit := Finset.add_sum_erase Finset.univ (linWeight W_Q W_K φ X i) (Finset.mem_univ k)
    simp_rw [linAlpha_def, ← Finset.sum_div]; rw [div_le_div_iff₀ hpos (by linarith)]; nlinarith
  have hdev : WithLp.toLp 2 (linAttn W_Q W_K W_V φ X i - V k) =
      ∑ j ∈ Finset.univ.erase k, linAlpha W_Q W_K φ X i j • WithLp.toLp 2 (V j - V k) := by
    ext m; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply]
    have h1 : (∑ j : Fin n, linAlpha W_Q W_K φ X i j • V j) m - V k m =
        ∑ j : Fin n, linAlpha W_Q W_K φ X i j * (V j m - V k m) := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, sum_linAlpha W_Q W_K φ X hpos, one_mul]
    change linAttn W_Q W_K W_V φ X i m - V k m = _
    rw [linAttn_apply, h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; simp
  have hα := linAlpha_nonneg W_Q W_K hφ X i
  rw [l2Norm_def, hdev]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass (rowValueSpread_nonneg V k))
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα j), ← l2Norm_def]
  exact mul_le_mul_of_nonneg_left (l2Norm_sub_le_rowValueSpread V (Finset.mem_erase.mp hj).1)
    (hα j)

/-- Output perturbation bound $\Delta_{\mathrm{lin}}$ for dominant-key linear attention. -/
noncomputable def linAttnDelta [NeZero n] (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (jStar : Fin n → Fin n) (rho_row : Fin n → ℝ)
    (ε : ℝ) : ℝ :=
  (2 / (1 + Finset.univ.inf' Finset.univ_nonempty rho_row)) * maxValueSpread (X₀ * W_V) jStar +
    (1 + 2 / (1 + Finset.univ.inf' Finset.univ_nonempty rho_row)) * ε *
      (√(d_tok : ℝ) * matrixL2OpNorm W_V)
lemma linAttnDelta_def [NeZero n] (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (jStar : Fin n → Fin n) (rho_row : Fin n → ℝ) (ε : ℝ) :
    linAttnDelta W_V X₀ jStar rho_row ε = (2 / (1 + Finset.univ.inf' Finset.univ_nonempty
      rho_row)) * maxValueSpread (X₀ * W_V) jStar + (1 + 2 / (1 + Finset.univ.inf'
      Finset.univ_nonempty rho_row)) * ε * (√(d_tok : ℝ) * matrixL2OpNorm W_V) := by rfl
lemma linAttnDelta_nonneg [NeZero n] (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (jStar : Fin n → Fin n) {rho_row : Fin n → ℝ}
    (hrho : ∀ i, 0 ≤ rho_row i) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ linAttnDelta W_V X₀ jStar rho_row ε := by
  rw [linAttnDelta_def]; have := Finset.le_inf' Finset.univ_nonempty rho_row fun i _ ↦ hrho i
  have := maxValueSpread_nonneg (X₀ * W_V) jStar; have := matrixL2OpNorm_nonneg W_V; positivity

/-- **Dominant-key attention-output perturbation** in the $(2,\infty)$ norm. -/
theorem dominantKeyAttention_perturbation [NeZero n]
    (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ) (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ)
    {φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)} (hφ : ∀ v m, 0 ≤ φ v m)
    {X X₀ : Matrix (Fin n) (Fin d_tok) ℝ} (jStar : Fin n → Fin n) (rho_row : Fin n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hrho : ∀ i, 0 ≤ rho_row i) (hX : matrixEntryLinftyNorm (X - X₀) ≤ ε)
    (hDom : ∀ Z, matrixEntryLinftyNorm (Z - X₀) ≤ ε →
      ∀ i, rowDominant W_Q W_K φ Z jStar rho_row i) :
    matrixTwoInftyNorm (linAttn W_Q W_K W_V φ X - linAttn W_Q W_K W_V φ X₀) ≤
      linAttnDelta W_V X₀ jStar rho_row ε := by
  set rho := Finset.univ.inf' Finset.univ_nonempty rho_row
  set D_V := maxValueSpread (X₀ * W_V) jStar; set L_V := √(d_tok : ℝ) * matrixL2OpNorm W_V
  have hrho_min : 0 ≤ rho := Finset.le_inf' _ _ fun i _ ↦ hrho i
  have hX₀ : matrixEntryLinftyNorm (X₀ - X₀) ≤ ε := by
    rw [sub_self, matrixEntryLinftyNorm_le_iff _ hε]; intro _ _; simp [hε]
  have hVdrift : ∀ r : Fin n, l2Norm ((X * W_V) r - (X₀ * W_V) r) ≤ ε * L_V := fun r ↦ by
    change l2Norm ((X * W_V - X₀ * W_V) r) ≤ ε * L_V; rw [← Matrix.sub_mul]
    exact ((l2Norm_row_le_matrixTwoInftyNorm _ r).trans
      (matrixTwoInftyNorm_sub_mul_le W_V hX hε)).trans_eq (by dsimp only [L_V]; ring)
  refine matrixTwoInftyNorm_le_of_forall _ (linAttnDelta_nonneg W_V X₀ jStar hrho hε) fun i ↦ ?_
  have hDV := maxValueSpread_nonneg (X₀ * W_V) jStar
  have hLV : 0 ≤ L_V := mul_nonneg (Real.sqrt_nonneg _) (matrixL2OpNorm_nonneg W_V)
  have hspreadX : rowValueSpread (X * W_V) (jStar i) ≤ D_V + 2 * (ε * L_V) :=
    rowValueSpread_le_of_forall _ _ (by positivity) fun j hj ↦ by
      have htri := l2Norm_sub_triangle_four ((X * W_V) j) ((X * W_V) (jStar i))
        ((X₀ * W_V) j) ((X₀ * W_V) (jStar i))
      linarith [(l2Norm_sub_le_rowValueSpread (X₀ * W_V) hj).trans
        (rowValueSpread_le_maxValueSpread (X₀ * W_V) jStar i), hVdrift j, hVdrift (jStar i)]
  have hrho_le : 1 / (1 + rho_row i) ≤ 1 / (1 + rho) :=
    one_div_le_one_div_of_le (by linarith) (by gcongr; exact Finset.inf'_le _ (Finset.mem_univ i))
  have hcloseX := (dominantKey_closeness W_Q W_K W_V hφ X jStar rho_row i (hrho i)
    (hDom X hX i)).trans (mul_le_mul hrho_le hspreadX (rowValueSpread_nonneg _ _) (by positivity))
  have hcloseX₀ := (dominantKey_closeness W_Q W_K W_V hφ X₀ jStar rho_row i (hrho i)
    (hDom X₀ hX₀ i)).trans (mul_le_mul hrho_le (rowValueSpread_le_maxValueSpread _ jStar i)
      (rowValueSpread_nonneg _ _) (by positivity))
  have htri3 := l2Norm_sub_triangle_four (linAttn W_Q W_K W_V φ X i) (linAttn W_Q W_K W_V φ X₀ i)
    ((X * W_V) (jStar i)) ((X₀ * W_V) (jStar i))
  change l2Norm (linAttn W_Q W_K W_V φ X i - linAttn W_Q W_K W_V φ X₀ i) ≤ _
  rw [linAttnDelta_def]; linarith [hVdrift (jStar i),
    show (1 / (1 + rho)) * (D_V + 2 * (ε * L_V)) + ε * L_V + (1 / (1 + rho)) * D_V =
      2 / (1 + rho) * D_V + (1 + 2 / (1 + rho)) * ε * L_V by ring]

/-- **Dominant-key linear attention robustness**. -/
theorem dominantKeyAttention_robust [NeZero n] {C : Type*} [Fintype C] [DecidableEq C]
    [Nontrivial C] (W_Q W_K : Matrix (Fin d_tok) (Fin d_k) ℝ)
    (W_V : Matrix (Fin d_tok) (Fin d_v) ℝ) {φ : (Fin d_k → ℝ) → (Fin d_φ → ℝ)}
    (hφ : ∀ v m, 0 ≤ φ v m) (h : Matrix (Fin n) (Fin d_v) ℝ → C → ℝ)
    (X₀ : Matrix (Fin n) (Fin d_tok) ℝ) (y : C) (jStar : Fin n → Fin n) (rho_row : Fin n → ℝ)
    {ε Lh : ℝ} (hε : 0 ≤ ε) (hLh : 0 ≤ Lh) (hrho : ∀ i, 0 ≤ rho_row i)
    (hDom : ∀ Z, matrixEntryLinftyNorm (Z - X₀) ≤ ε →
      ∀ i, rowDominant W_Q W_K φ Z jStar rho_row i)
    (hLip : ∀ r : C, ∀ Z₁ Z₂ : Matrix (Fin n) (Fin d_v) ℝ,
      |h Z₁ r - h Z₂ r| ≤ Lh * matrixFrobeniusNorm (Z₁ - Z₂))
    (hMargin : 2 * Lh * √(n : ℝ) * linAttnDelta W_V X₀ jStar rho_row ε <
      margin (fun X ↦ h (linAttn W_Q W_K W_V φ X)) y X₀) :
    IsRobustOn (fun X ↦ h (linAttn W_Q W_K W_V φ X)) y
      {X | matrixEntryLinftyNorm (X - X₀) ≤ ε} :=
  robust_of_frobenius_bound (linAttn W_Q W_K W_V φ) h X₀ y hLh hLip (fun X hX ↦
    ((matrixFrobeniusNorm_le_sqrt_mul_twoInfty _).trans_eq (by rw [Fintype.card_fin])).trans
      (mul_le_mul_of_nonneg_left (dominantKeyAttention_perturbation W_Q W_K W_V hφ jStar rho_row
        hε hrho hX hDom) (Real.sqrt_nonneg _))) (by linarith)

end DominantKeyLinearAttention

section NonVacuityWitness

private lemma l2OpNorm_smul_one_le {n : ℕ} (c : ℝ) :
    matrixL2OpNorm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ |c| := by
  rw [matrixL2OpNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v ↦ ?_
  rw [show Matrix.piLpCLM ℝ 2 2 (c • (1 : Matrix (Fin n) (Fin n) ℝ)) v = c • v from by
    ext i; change ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ WithLp.ofLp v) i = c * v i
    simp [Matrix.smul_mulVec], norm_smul, Real.norm_eq_abs]
private lemma sqrt_two_lt_two : √(2 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma margin_finTwo_zero {α : Type*} (f : α → Fin 2 → ℝ) (x : α) :
    margin f 0 x = f x 0 - f x 1 := by
  simp [margin_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide]

/-- Non-vacuity joint witness (`n = 2, d_tok = 2, d_k = 2, d_v = 2, C = 2`) with `0 < ε`
satisfying both `fixedPatternAttention_robust` and `dominantKeyAttention_robust`. -/
theorem attentionConstructors_joint_witness :
    ∃ (X₀ W_Q W_K W_V : Matrix (Fin 2) (Fin 2) ℝ) (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → ℝ) (y : Fin 2) (piStar jStar : Fin 2 → Fin 2)
      (rho_row : Fin 2 → ℝ) (ε Lh : ℝ), 0 < ε ∧ 0 ≤ Lh ∧ (∀ v m, 0 ≤ φ v m) ∧
      (∀ i, 0 ≤ rho_row i) ∧ (∀ r : Fin 2, ∀ Z₁ Z₂ : Matrix (Fin 2) (Fin 2) ℝ,
        |h Z₁ r - h Z₂ r| ≤ Lh * matrixFrobeniusNorm (Z₁ - Z₂)) ∧
      (∀ i, ∀ j ≠ piStar i, ε * scoreGapC (scoreKernel 2 W_Q W_K) X₀ i (piStar i) j ε <
        scoreMatrix (scoreKernel 2 W_Q W_K) X₀ i (piStar i) -
          scoreMatrix (scoreKernel 2 W_Q W_K) X₀ i j) ∧
      2 * Lh * √(2 : ℝ) * lAttn (scoreKernel 2 W_Q W_K) W_V X₀ ε * ε <
        margin (fun X ↦ h (softmaxAttn (scoreKernel 2 W_Q W_K) W_V X)) y X₀ ∧
      (∀ Z, matrixEntryLinftyNorm (Z - X₀) ≤ ε → ∀ i, rowDominant W_Q W_K φ Z jStar rho_row i) ∧
      2 * Lh * √(2 : ℝ) * linAttnDelta W_V X₀ jStar rho_row ε <
        margin (fun X ↦ h (linAttn W_Q W_K W_V φ X)) y X₀ ∧
      (∀ X, matrixEntryLinftyNorm (X - X₀) ≤ ε → ∀ i, ∀ j ≠ piStar i,
        scoreMatrix (scoreKernel 2 W_Q W_K) X i j <
          scoreMatrix (scoreKernel 2 W_Q W_K) X i (piStar i)) ∧
      IsRobustOn (fun X ↦ h (softmaxAttn (scoreKernel 2 W_Q W_K) W_V X)) y
        {X | matrixEntryLinftyNorm (X - X₀) ≤ ε} ∧
      IsRobustOn (fun X ↦ h (linAttn W_Q W_K W_V φ X)) y
        {X | matrixEntryLinftyNorm (X - X₀) ≤ ε} := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1; set X₀ : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • I2
  set φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v m ↦ max (v m) 0; set M := scoreKernel 2 I2 I2
  set h : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → ℝ := fun Z r ↦ if r = 0 then Z 0 0 else 0
  refine ⟨X₀, I2, I2, I2, φ, h, 0, id, id, fun _ ↦ 100, 1 / 1000, 1, ?_⟩
  have hφ : ∀ v m, 0 ≤ φ v m := fun _ _ ↦ le_max_right _ _
  have hM_eq : M = (1 / √(2 : ℝ)) • I2 := by simp [M, scoreKernel_def, I2]
  have hM_op : matrixL2OpNorm M ≤ 1 / √(2 : ℝ) :=
    hM_eq ▸ (l2OpNorm_smul_one_le _).trans_eq (abs_of_pos (by positivity))
  have hm2_le : matrixL2OpNorm M ≤ 1 := hM_op.trans
    (div_le_one_of_le₀ (by rw [Real.le_sqrt' (by norm_num)]; norm_num) (Real.sqrt_nonneg _))
  have hm_le : √(2 : ℝ) * matrixL2OpNorm M ≤ 1 := (mul_le_mul_of_nonneg_left hM_op
    (Real.sqrt_nonneg _)).trans_eq (mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hBW : √(2 : ℝ) * matrixL2OpNorm I2 ≤ 2 := by
    have hI2 : matrixL2OpNorm I2 ≤ 1 := by simpa [I2] using l2OpNorm_smul_one_le (n := 2) 1
    nlinarith [sqrt_two_lt_two, hI2, matrixL2OpNorm_nonneg I2, Real.sqrt_nonneg (2 : ℝ)]
  have hLip : ∀ r : Fin 2, ∀ Z₁ Z₂ : Matrix (Fin 2) (Fin 2) ℝ,
      |h Z₁ r - h Z₂ r| ≤ 1 * matrixFrobeniusNorm (Z₁ - Z₂) := fun r Z₁ Z₂ ↦ by
    rcases fin2_cases r with rfl | rfl
    · simp only [h, ↓reduceIte, one_mul, matrixFrobeniusNorm_def, Fin.sum_univ_two,
        Matrix.sub_apply]
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, add_assoc]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    · simp [h, matrixFrobeniusNorm_nonneg]
  have hX₀_norm : ∀ i, l2Norm (X₀ i) = 4 := fun i ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp [X₀, I2, l2Norm_eq_sqrt, Fin.sum_univ_two]
  have hX₀_diff : ∀ i j, l2Norm (X₀ i - X₀ j) ≤ 8 := fun i j ↦
    (l2Norm_sub_le (X₀ i) (X₀ j)).trans (by rw [hX₀_norm i, hX₀_norm j]; norm_num)
  have hS : ∀ i j : Fin 2, scoreMatrix M X₀ i j = if i = j then 16 / √(2 : ℝ) else 0 :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [scoreMatrix_apply, hM_eq, X₀, I2, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two] <;> ring
  have hStab : ∀ i, ∀ j ≠ id i, (1 / 1000 : ℝ) * scoreGapC M X₀ i (id i) j (1 / 1000) <
      scoreMatrix M X₀ i (id i) - scoreMatrix M X₀ i j := fun i j hj ↦ by
    have hC : scoreGapC M X₀ i (id i) j (1 / 1000) ≤ 17 := by
      rw [scoreGapC_def, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      nlinarith [hm_le, hm2_le, hX₀_diff (id i) j, hX₀_norm i, matrixL2OpNorm_nonneg M,
        l2Norm_nonneg (X₀ (id i) - X₀ j), Real.sqrt_nonneg (2 : ℝ)]
    dsimp only [id_eq] at hC ⊢
    have h16 : (8 : ℝ) < 16 / √(2 : ℝ) :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).2 (by linarith [sqrt_two_lt_two])
    rw [hS, hS, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]; linarith
  have hB_le : scoreEntryBound M X₀ (1 / 1000) ≤ 9 := by
    rw [scoreEntryBound_def, Finset.sup'_le_iff]; rintro ⟨a, b⟩ _
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hX₀_norm a, hX₀_norm b]
    linarith [mul_le_mul hm_le (by norm_num : (4 : ℝ) + 4 ≤ 8) (by norm_num) zero_le_one]
  have hlAttn_le : lAttn M I2 X₀ (1 / 1000) ≤ 39 := by
    rw [lAttn_def, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    nlinarith [hBW, hB_le, scoreEntryBound_nonneg M X₀ (by norm_num : (0 : ℝ) ≤ 1 / 1000),
      matrixTwoInftyNorm_nonneg (X₀ * I2), matrixTwoInftyNorm_le_of_forall (X₀ * I2)
        (by norm_num : (0 : ℝ) ≤ 4) fun i ↦ by rw [Matrix.mul_one, hX₀_norm i]]
  have hSoftMargin : 2 * (1 : ℝ) * √(2 : ℝ) * lAttn M I2 X₀ (1 / 1000) * (1 / 1000) <
      margin (fun X ↦ h (softmaxAttn M I2 X)) 0 X₀ := by
    have hrow0 : softmaxAttn M I2 X₀ 0 0 = 4 * attnWeights M X₀ 0 0 := by
      simp [softmaxAttn_def, Matrix.mul_apply, Fin.sum_univ_two, X₀, I2]; ring
    have hwt : 1 / 2 < attnWeights M X₀ 0 0 := by
      rw [attnWeights_apply, Finset.softmax_apply, Fin.sum_univ_two, hS 0 0, hS 0 1]
      simp only [↓reduceIte, zero_ne_one, Real.exp_zero]
      rw [lt_div_iff₀ (by positivity)]
      linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 16 / √(2 : ℝ))]
    rw [margin_finTwo_zero]; simp only [h, ↓reduceIte, one_ne_zero, hrow0]
    nlinarith [sqrt_two_lt_two, hlAttn_le, Real.sqrt_nonneg (2 : ℝ),
      lAttn_nonneg M I2 X₀ (by norm_num : (0 : ℝ) ≤ 1 / 1000), hwt]
  have hDom : ∀ Z, matrixEntryLinftyNorm (Z - X₀) ≤ 1 / 1000 →
      ∀ i, rowDominant I2 I2 φ Z id (fun _ ↦ 100) i := fun Z hZ i ↦ by
    have hZb := (matrixEntryLinftyNorm_le_iff (Z - X₀) (by norm_num)).mp hZ
    have hzd : ∀ r, 3 ≤ Z r r ∧ Z r r ≤ 5 := fun r ↦ by
      have := abs_sub_le_iff.mp (hZb r r); simp [X₀, I2] at this; constructor <;> linarith
    have hzo : ∀ r s, r ≠ s → max (Z r s) 0 ≤ 1 / 1000 := fun r s hrs ↦ by
      have := abs_sub_le_iff.mp (hZb r s); simp [X₀, I2, hrs] at this
      exact max_le (by linarith) (by norm_num)
    have hw : ∀ r, 9 ≤ linWeight I2 I2 φ Z r r := fun r ↦
      (by nlinarith [(hzd r).1, le_max_left (Z r r) 0] : 9 ≤ max (Z r r) 0 * max (Z r r) 0).trans
        (by simp only [linWeight_def, I2, Matrix.mul_one, dotProduct, φ]
            exact Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (max (Z r m) 0))
              (Finset.mem_univ r))
    have h01 : linWeight I2 I2 φ Z 0 1 ≤ 1 / 100 := by
      simp only [linWeight_def, I2, Matrix.mul_one, dotProduct, Fin.sum_univ_two, φ,
        max_eq_left (by linarith [(hzd 0).1] : 0 ≤ Z 0 0),
        max_eq_left (by linarith [(hzd 1).1] : 0 ≤ Z 1 1)]
      nlinarith [(hzd 0).2, (hzd 1).2, hzo 0 1 zero_ne_one, hzo 1 0 one_ne_zero,
        le_max_right (Z 0 1) 0, le_max_right (Z 1 0) 0]
    have hw0 := linWeight_nonneg I2 I2 hφ Z; rw [rowDominant_def]
    rcases fin2_cases i with rfl | rfl <;> dsimp only [id_eq] <;>
      refine ⟨by rw [Fin.sum_univ_two]; linarith [hw 0, hw 1, hw0 0 1, hw0 1 0], ?_⟩
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
      linarith [hw 0, h01]
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
        show linWeight I2 I2 φ Z 1 0 = linWeight I2 I2 φ Z 0 1 by
          simp only [linWeight_def, I2, Matrix.mul_one, dotProduct_comm]]
      linarith [hw 1, h01]
  have hLinMargin : 2 * (1 : ℝ) * √(2 : ℝ) * linAttnDelta I2 X₀ id (fun _ ↦ 100) (1 / 1000) <
      margin (fun X ↦ h (linAttn I2 I2 I2 φ X)) 0 X₀ := by
    have hDV_le : maxValueSpread (X₀ * I2) id ≤ 8 := by
      rw [Matrix.mul_one, maxValueSpread_def, Finset.sup'_le_iff]
      exact fun i _ ↦ rowValueSpread_le_of_forall _ _ (by norm_num) fun j _ ↦ hX₀_diff j (id i)
    have hDelta_le : linAttnDelta I2 X₀ id (fun _ ↦ 100) (1 / 1000) ≤ 1 / 5 := by
      rw [linAttnDelta_def, Finset.inf'_const, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      linarith [hDV_le, hBW]
    rw [show margin (fun X ↦ h (linAttn I2 I2 I2 φ X)) 0 X₀ = 4 by
      rw [margin_finTwo_zero]; simp [h, linAttn_apply, linAlpha_def, linWeight_def, X₀, I2, φ,
        dotProduct, Fin.sum_univ_two]]
    nlinarith [sqrt_two_lt_two, hDelta_le, Real.sqrt_nonneg (2 : ℝ),
      linAttnDelta_nonneg I2 X₀ id (rho_row := fun _ ↦ 100)
        (fun _ ↦ by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
  have hFix := fixedPatternAttention_robust M I2 h X₀ 0 id (by norm_num) (by norm_num)
    hLip hStab hSoftMargin
  exact ⟨by norm_num, by norm_num, hφ, fun _ ↦ by norm_num, hLip, hStab, hSoftMargin, hDom,
    hLinMargin, hFix.1, hFix.2, dominantKeyAttention_robust I2 I2 I2 hφ h X₀ 0 id (fun _ ↦ 100)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num) hDom hLip hLinMargin⟩

end NonVacuityWitness
end Papers.arxiv_2605_17153
