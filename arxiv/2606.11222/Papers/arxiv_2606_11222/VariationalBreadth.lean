module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitriy Kompaneets,
"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and a
Trade-Off Triangle for Scalar Summaries", arXiv:2606.11222 (v1),
https://arxiv.org/abs/2606.11222.
Original paper copyright (c) 2026 Dmitriy Kompaneets, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_11222.SemanticProfile
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Variational Characterization of Semantic Breadth via Determinantal Point Processes

Formalization of **Section 9** ("Variational Characterization of Breadth", Setup and Theorem 3
`\label{thm:dpp-breadth}` parts (i)–(iii),
lines 318–358) of Dmitriy Kompaneets, *"A Geometric Profile of Semantic Information in Text:
Frame-Conditional Uniqueness and a Trade-Off Triangle for Scalar Summaries"*
(`arXiv:2606.11222v1`), proved under standard Lean axioms. Theorem 3(iv), Corollary 4, and the
corresponding refutations appear in
`Papers.arxiv_2606_11222.VariationalBreadthRefutation`.

Given unit-normalized segment embeddings $x_1, \dots, x_m \in S^{n-1} \subset \mathbb{R}^n$,
baseline mean $\mu_0$, precision matrix $P = \Sigma_0^{-1}$, empirical Mahalanobis standard
deviation $\sigma = \mathrm{std}_j(\|x_j - \mu_0\|_M)$, and segment qualities
$q_i = \exp(\|x_i - \mu_0\|_M / \sigma) > 0$, we define the cosine Gram matrix
$G_S = [\langle x_i, x_j \rangle]$, the quality-weighted cosine kernel
$L_S = [q_i q_j \langle x_i, x_j \rangle] = \mathrm{diag}(q)\, G_S\, \mathrm{diag}(q)$, and the
truncated kernel $[q_i q_j \max(0, \langle x_i, x_j \rangle)]$.

## Main declarations

- **Setup (lines 322–337)**: `dppMahalanobisMean`, `dppMahalanobisStd`, `dppQuality`,
  `dppGramMatrix`, `dppQualityKernel`, `dppTruncatedKernel`, `dppGramMatrix_posSemidef`,
  `dppQualityKernel_posSemidef`, `dppTruncatedKernel_eq_dppQualityKernel_of_nonneg`,
  `dppMarginalLogGain`.
- **Log-determinant decomposition (lines 338–342, 353–356)**:
  `det_diagonal_mul_matrix_mul_diagonal`, `log_det_diagonal_mul_matrix_mul_diagonal`,
  `det_dppQualityKernel`, `log_det_dppQualityKernel`.
- **Theorem 3(i) — Hermitian eigenvalues, equicorrelation spectrum, and Weyl concentration
  (lines 345, 356–358)**: `log_det_eq_sum_log_eigenvalues`,
  `log_det_dppGramMatrix_eq_sum_log_eigenvalues`, `equicorrGram`, `equicorrEigenvalues`,
  `det_equicorrGram`, `log_det_equicorrGram`, `eigenvalues₀_equicorrGram`,
  `weyl_nearIsotropic_eigenvalues₀`, `abs_dotProduct_mulVec_sub_equicorrGram_le`,
  `abs_dotProduct_mulVec_sub_equicorrGram_le_card_mul_sum_sq`.
- **Theorem 3(ii) — Near-isotropic effective rank (line 346)**: `isoEffectiveRank`,
  `matrixEffectiveRank_equicorrGram`, `card_sub_matrixEffectiveRank_dppGramMatrix_le`,
  `abs_log_card_sub_spectralEntropy_equicorr_le`, `card_sub_isoEffectiveRank_le`,
  `isoEffectiveRank_strictAnti_corr`, `isoEffectiveRank_strictMono_size`.
- **Theorem 3(iii) — Radial cosine spread and Case-1 erratum repair (line 347)**:
  `radialCosineSpread_unit_eq_one_sub_norm`, `radialCosineSpread_unit_eq`, `isoRadialSpread`,
  `radialCosineSpread_of_equicorr`, `printedIsoRadialSpread`, `finTwoOrthonormalPair`,
  `radialCosineSpread_fin_two_orth_ne_printed`, `abs_norm_sq_centroidMean_sub_le`,
  `abs_radialCosineSpread_sub_isoRadialSpread_le`, `isoRadialSpread_strictMono_size`,
  `isoRadialSpread_strictAnti_corr`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_11222

private lemma sum_erase_const {m : ℕ} [NeZero m] (i : Fin m) {g : Fin m → ℝ} {a : ℝ}
    (hg : ∀ j ≠ i, g j = a) :
    ∑ j ∈ Finset.univ.erase i, g j = ((m : ℝ) - 1) * a := by
  have hm : 1 ≤ m := NeZero.pos m
  have hcongr : ∑ j ∈ Finset.univ.erase i, g j = ∑ _j ∈ Finset.univ.erase i, a :=
    Finset.sum_congr rfl fun j hj ↦ hg j (Finset.ne_of_mem_erase hj)
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]

/-!
### Section 9.1: DPP Quality, Mahalanobis Scale, Cosine Gram Matrix, and Kernels
-/

/-- Mean Mahalanobis displacement $\bar{m} = \frac{1}{m} \sum_{j=1}^m \|x_j - \mu_0\|_M$
of a segment cloud from baseline $\mu_0$ with precision matrix $P$. -/
def dppMahalanobisMean {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, mahalanobisShift (x j) μ₀ P

/-- Definitional expansion of `dppMahalanobisMean`. -/
theorem dppMahalanobisMean_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    dppMahalanobisMean x μ₀ P = (m : ℝ)⁻¹ * ∑ j : Fin m, mahalanobisShift (x j) μ₀ P := by
  rfl

/-- Empirical standard deviation
$\sigma = \sqrt{\frac{1}{m} \sum_{j=1}^m (\|x_j - \mu_0\|_M - \bar{m})^2}$ of segment
Mahalanobis displacements from baseline $\mu_0$ with precision matrix $P$ (Section 9, line 324). -/
def dppMahalanobisStd {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((m : ℝ)⁻¹ *
    ∑ j : Fin m, (mahalanobisShift (x j) μ₀ P - dppMahalanobisMean x μ₀ P) ^ 2)

/-- Definitional expansion of `dppMahalanobisStd`. -/
theorem dppMahalanobisStd_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    dppMahalanobisStd x μ₀ P =
      Real.sqrt ((m : ℝ)⁻¹ *
        ∑ j : Fin m, (mahalanobisShift (x j) μ₀ P - dppMahalanobisMean x μ₀ P) ^ 2) := by
  rfl

/-- Empirical Mahalanobis standard deviation is always nonnegative. -/
theorem dppMahalanobisStd_nonneg {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ dppMahalanobisStd x μ₀ P :=
  Real.sqrt_nonneg _

/-- If two segments have distinct Mahalanobis displacements from $\mu_0$, then their empirical
standard deviation `dppMahalanobisStd x μ₀ P` is strictly positive. -/
theorem dppMahalanobisStd_pos_of_ne {m n : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {μ₀ : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ} {i j : Fin m}
    (hne : mahalanobisShift (x i) μ₀ P ≠ mahalanobisShift (x j) μ₀ P) :
    0 < dppMahalanobisStd x μ₀ P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have hne_mean : ∃ k : Fin m, mahalanobisShift (x k) μ₀ P - dppMahalanobisMean x μ₀ P ≠ 0 := by
    by_cases hi : mahalanobisShift (x i) μ₀ P = dppMahalanobisMean x μ₀ P
    · refine ⟨j, fun hj ↦ hne ?_⟩
      linarith [sub_eq_zero.mp hj]
    · exact ⟨i, sub_ne_zero.mpr hi⟩
  rcases hne_mean with ⟨k, hk⟩
  rw [dppMahalanobisStd_def]
  refine Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hm_pos) ?_)
  exact Finset.sum_pos' (fun l _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

/-- If every segment's Mahalanobis displacement lies in $[a, b]$, then
`dppMahalanobisStd x μ₀ P ≤ b - a`. -/
theorem dppMahalanobisStd_le_of_mem_Icc {m n : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {μ₀ : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hmem : ∀ j, a ≤ mahalanobisShift (x j) μ₀ P ∧ mahalanobisShift (x j) μ₀ P ≤ b) :
    dppMahalanobisStd x μ₀ P ≤ b - a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [dppMahalanobisStd_def]; simp; linarith
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmean_ge : a ≤ dppMahalanobisMean x μ₀ P := by
      rw [dppMahalanobisMean_def]
      calc a = (m : ℝ)⁻¹ * ∑ _j : Fin m, a := by
            simp [inv_mul_cancel_left₀ hm_pos.ne']
        _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, mahalanobisShift (x j) μ₀ P :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hmem j).1)
              (inv_nonneg.mpr hm_pos.le)
    have hmean_le : dppMahalanobisMean x μ₀ P ≤ b := by
      rw [dppMahalanobisMean_def]
      calc (m : ℝ)⁻¹ * ∑ j : Fin m, mahalanobisShift (x j) μ₀ P
          ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, b :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hmem j).2)
              (inv_nonneg.mpr hm_pos.le)
        _ = b := by simp [inv_mul_cancel_left₀ hm_pos.ne']
    have hvar : (m : ℝ)⁻¹ *
        ∑ j : Fin m, (mahalanobisShift (x j) μ₀ P - dppMahalanobisMean x μ₀ P) ^ 2 ≤
          (b - a) ^ 2 := by
      calc (m : ℝ)⁻¹ *
            ∑ j : Fin m, (mahalanobisShift (x j) μ₀ P - dppMahalanobisMean x μ₀ P) ^ 2
          ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (b - a) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.mpr hm_pos.le)
            have h1 : -(b - a) ≤ mahalanobisShift (x j) μ₀ P - dppMahalanobisMean x μ₀ P := by
              linarith [(hmem j).1]
            have h2 : mahalanobisShift (x j) μ₀ P - dppMahalanobisMean x μ₀ P ≤ b - a := by
              linarith [(hmem j).2]
            nlinarith
        _ = (b - a) ^ 2 := by simp [inv_mul_cancel_left₀ hm_pos.ne']
    rw [dppMahalanobisStd_def]
    exact (Real.sqrt_le_sqrt hvar).trans (by rw [Real.sqrt_sq (sub_nonneg.mpr hab)])

/-- DPP segment quality $q_i = \exp(\|x_i - \mu_0\|_M / \sigma)$ for segment embedding $x_i$,
baseline mean $\mu_0$, precision matrix $P = \Sigma_0^{-1}$, and scale $\sigma$ (Section 9,
line 324). When $\sigma = 0$, totalized division returns `0` and quality evaluates to `1`. -/
def dppQuality {n : ℕ} (x μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) : ℝ :=
  Real.exp (mahalanobisShift x μ₀ P / σ)

/-- Definitional expansion of `dppQuality`. -/
theorem dppQuality_def {n : ℕ} (x μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) :
    dppQuality x μ₀ P σ = Real.exp (mahalanobisShift x μ₀ P / σ) := by
  rfl

/-- DPP segment quality is always strictly positive: $0 < q_i$. -/
theorem dppQuality_pos {n : ℕ} (x μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) :
    0 < dppQuality x μ₀ P σ := by
  rw [dppQuality_def]
  exact Real.exp_pos _

/-- Logarithm of DPP segment quality: $\log q_i = \|x_i - \mu_0\|_M / \sigma$. -/
theorem log_dppQuality {n : ℕ} (x μ₀ : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) :
    Real.log (dppQuality x μ₀ P σ) = mahalanobisShift x μ₀ P / σ := by
  rw [dppQuality_def, Real.log_exp]

/-- Cosine Gram matrix $G_S = [\langle x_i, x_j \rangle]_{i,j}$ of a tuple of embeddings
$x : \mathrm{Fin}\, m \to \mathbb{R}^n$ (Section 9, Theorem 3, line 339). -/
def dppGramMatrix {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (x i) (x j)

/-- Definitional expansion of `dppGramMatrix`. -/
theorem dppGramMatrix_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dppGramMatrix x = Matrix.of fun i j ↦ inner ℝ (x i) (x j) := by
  rfl

@[simp, grind =]
theorem dppGramMatrix_apply {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    dppGramMatrix x i j = inner ℝ (x i) (x j) := by
  rfl

/-- Quality-weighted cosine Gram kernel $L_S = [q_i q_j \langle x_i, x_j \rangle]_{i,j}$
(Section 9, line 355). -/
def dppQualityKernel {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ q i * q j * inner ℝ (x i) (x j)

/-- Definitional expansion of `dppQualityKernel`. -/
theorem dppQualityKernel_def {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dppQualityKernel q x = Matrix.of fun i j ↦ q i * q j * inner ℝ (x i) (x j) := by
  rfl

@[simp, grind =]
theorem dppQualityKernel_apply {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    dppQualityKernel q x i j = q i * q j * inner ℝ (x i) (x j) := by
  rfl

/-- Nonnegatively truncated quality-weighted cosine kernel
$L_{ij} = q_i q_j \max(0, \langle x_i, x_j \rangle)$ (Section 9, line 328). -/
def dppTruncatedKernel {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ q i * q j * max 0 (inner ℝ (x i) (x j))

/-- Definitional expansion of `dppTruncatedKernel`. -/
theorem dppTruncatedKernel_def {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dppTruncatedKernel q x = Matrix.of fun i j ↦ q i * q j * max 0 (inner ℝ (x i) (x j)) := by
  rfl

@[simp, grind =]
theorem dppTruncatedKernel_apply {m n : ℕ} (q : Fin m → ℝ) (x : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) :
    dppTruncatedKernel q x i j = q i * q j * max 0 (inner ℝ (x i) (x j)) := by
  rfl

/-- The Gram matrix `dppGramMatrix x` is symmetric. -/
theorem isSymm_dppGramMatrix {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (dppGramMatrix x).IsSymm := by
  ext i j; simp [real_inner_comm]

/-- The quality-weighted kernel `dppQualityKernel q x` is symmetric. -/
theorem isSymm_dppQualityKernel {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (dppQualityKernel q x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dppQualityKernel_apply, real_inner_comm]; ring

/-- The truncated kernel `dppTruncatedKernel q x` is symmetric. -/
theorem isSymm_dppTruncatedKernel {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (dppTruncatedKernel q x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dppTruncatedKernel_apply, real_inner_comm]; ring

/-- When all pairwise inner products $\langle x_i, x_j \rangle \ge 0$ (e.g., embeddings lying in a
common orthant), the truncated kernel agrees identically with `dppQualityKernel` (Section 9,
line 330). -/
theorem dppTruncatedKernel_eq_dppQualityKernel_of_nonneg {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (h : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) :
    dppTruncatedKernel q x = dppQualityKernel q x := by
  ext i j; simp only [dppTruncatedKernel_apply, dppQualityKernel_apply, max_eq_right (h i j)]

/-- Matrix congruence factorization $L_S = \mathrm{diag}(q)\, G_S\, \mathrm{diag}(q)$
(Section 9, line 355). -/
theorem dppQualityKernel_eq_diagonal_mul {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dppQualityKernel q x = Matrix.diagonal q * dppGramMatrix x * Matrix.diagonal q := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, dppQualityKernel_apply, dppGramMatrix_apply]
  ring

/-- Quadratic form identity $v^\top G_S v = \left\|\sum_i v_i x_i\right\|^2$ for the cosine Gram
matrix. -/
theorem dotProduct_mulVec_dppGramMatrix_eq_norm_sq {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (v : Fin m → ℝ) :
    dotProduct v ((dppGramMatrix x).mulVec v) = ‖∑ i : Fin m, v i • x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, dppGramMatrix_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The cosine Gram matrix is positive semidefinite as a quadratic form: $v^\top G_S v \ge 0$. -/
theorem dotProduct_mulVec_dppGramMatrix_nonneg {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (v : Fin m → ℝ) :
    0 ≤ dotProduct v ((dppGramMatrix x).mulVec v) := by
  rw [dotProduct_mulVec_dppGramMatrix_eq_norm_sq]
  exact sq_nonneg _

/-- The cosine Gram matrix `dppGramMatrix x` is positive semidefinite (`Matrix.PosSemidef`). -/
theorem dppGramMatrix_posSemidef {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (dppGramMatrix x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_dppGramMatrix x, fun v ↦ ?_⟩
  simpa using dotProduct_mulVec_dppGramMatrix_nonneg x v

/-- Quadratic form identity $v^\top L_S v = \left\|\sum_i (q_i v_i) x_i\right\|^2$ for the
quality-weighted kernel. -/
theorem dotProduct_mulVec_dppQualityKernel_eq_norm_sq {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (v : Fin m → ℝ) :
    dotProduct v ((dppQualityKernel q x).mulVec v) = ‖∑ i : Fin m, (q i * v i) • x i‖ ^ 2 := by
  rw [← dotProduct_mulVec_dppGramMatrix_eq_norm_sq x (fun i ↦ q i * v i)]
  simp only [dotProduct, Matrix.mulVec, dppQualityKernel_apply, dppGramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The quality-weighted kernel is positive semidefinite as a quadratic form:
$v^\top L_S v \ge 0$. -/
theorem dotProduct_mulVec_dppQualityKernel_nonneg {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (v : Fin m → ℝ) :
    0 ≤ dotProduct v ((dppQualityKernel q x).mulVec v) := by
  rw [dotProduct_mulVec_dppQualityKernel_eq_norm_sq]
  exact sq_nonneg _

/-- The quality-weighted kernel `dppQualityKernel q x` is positive semidefinite
(`Matrix.PosSemidef`). -/
theorem dppQualityKernel_posSemidef {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (dppQualityKernel q x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_dppQualityKernel q x, fun v ↦ ?_⟩
  simpa using dotProduct_mulVec_dppQualityKernel_nonneg q x v

/-!
### Section 9.2: Theorem 3 — Log-Determinant Structural Decomposition
-/

/-- Multiplicative determinant identity for diagonal congruence $\mathrm{diag}(q)\, G\,
\mathrm{diag}(q)$ on any square matrix $G$. -/
theorem det_diagonal_mul_matrix_mul_diagonal {m : ℕ} (q : Fin m → ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.diagonal q * G * Matrix.diagonal q).det = (∏ i : Fin m, q i ^ 2) * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ (sq (q i)).symm

/-- Log-determinant structural decomposition for any matrix $G$ with $\det G \neq 0$ and
strictly positive weights $q_i > 0$:
$\log \det(\mathrm{diag}(q)\, G\, \mathrm{diag}(q)) = 2 \sum_i \log q_i + \log \det G$. -/
theorem log_det_diagonal_mul_matrix_mul_diagonal {m : ℕ} (q : Fin m → ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (hq : ∀ i, 0 < q i) (hG : G.det ≠ 0) :
    Real.log (Matrix.diagonal q * G * Matrix.diagonal q).det =
      2 * ∑ i : Fin m, Real.log (q i) + Real.log G.det := by
  have hprod_ne : (∏ i : Fin m, q i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (hq i).ne'
  rw [det_diagonal_mul_matrix_mul_diagonal, Real.log_mul hprod_ne hG,
    Real.log_prod fun i _ ↦ pow_ne_zero 2 (hq i).ne', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_pow]; norm_num

/-- Determinant factorization $\det L_S = (\prod_{i} q_i^2) \det G_S$
(Section 9, Theorem 3, line 355). -/
theorem det_dppQualityKernel {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (dppQualityKernel q x).det = (∏ i : Fin m, q i ^ 2) * (dppGramMatrix x).det := by
  rw [dppQualityKernel_eq_diagonal_mul, det_diagonal_mul_matrix_mul_diagonal]

/-- Structural log-determinant decomposition
$\log \det L_S = 2 \sum_{i} \log q_i + \log \det G_S$ whenever $q_i > 0$ and $\det G_S \neq 0$
(Section 9, Theorem 3, line 341). -/
theorem log_det_dppQualityKernel {m n : ℕ} (q : Fin m → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (hq : ∀ i, 0 < q i)
    (hG : (dppGramMatrix x).det ≠ 0) :
    Real.log (dppQualityKernel q x).det =
      2 * ∑ i : Fin m, Real.log (q i) + Real.log (dppGramMatrix x).det := by
  rw [dppQualityKernel_eq_diagonal_mul,
    log_det_diagonal_mul_matrix_mul_diagonal q (dppGramMatrix x) hq hG]

/-- Greedy marginal log-gain $\log \det L_{S \cup \{i^*\}} - \log \det L_S$ in DPP-MAP selection
(Section 9, line 336). -/
def dppMarginalLogGain (detS detS' : ℝ) : ℝ :=
  Real.log detS' - Real.log detS

/-- Definitional expansion of `dppMarginalLogGain`. -/
theorem dppMarginalLogGain_def (detS detS' : ℝ) :
    dppMarginalLogGain detS detS' = Real.log detS' - Real.log detS := by
  rfl

/-- Greedy DPP selection terminates ($\mathrm{gain} \le 0$) when
$\det L_{S'} \le \det L_S$ for positive determinants $\det L_S, \det L_{S'} > 0$
(Section 9, line 336). -/
theorem dppMarginalLogGain_nonpos_iff {detS detS' : ℝ} (hS : 0 < detS) (hS' : 0 < detS') :
    dppMarginalLogGain detS detS' ≤ 0 ↔ detS' ≤ detS := by
  rw [dppMarginalLogGain_def, sub_nonpos, Real.log_le_log_iff hS' hS]

/-!
### Section 9.3: Theorem 3(i) — Hermitian Log-Det, Equicorrelation Spectrum, and Weyl Concentration
-/

/-- Log-determinant identity $\log \det G = \sum_k \log \lambda_k$ for any real positive definite
matrix $G$ in terms of its genuine Hermitian eigenvalues `hG.1.eigenvalues`
(Section 9, Theorem 3(i), line 345). -/
theorem log_det_eq_sum_log_eigenvalues {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    Real.log G.det = ∑ k : Fin m, Real.log (hG.1.eigenvalues k) := by
  rw [hG.1.det_eq_prod_eigenvalues]
  exact Real.log_prod fun k _ ↦ (hG.eigenvalues_pos k).ne'

/-- Specialization of $\log \det G_S = \sum_k \log \lambda_k$ to a positive definite cosine Gram
matrix `dppGramMatrix x` (Section 9, Theorem 3(i), line 345). -/
theorem log_det_dppGramMatrix_eq_sum_log_eigenvalues {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hG : (dppGramMatrix x).PosDef) :
    Real.log (dppGramMatrix x).det = ∑ k : Fin m, Real.log (hG.1.eigenvalues k) :=
  log_det_eq_sum_log_eigenvalues hG

/-- Uniform-correlation (equicorrelation) Gram matrix $G^{\mathrm{iso}}_m(c) = (1 - c) I_m + c J_m$
with unit diagonal and constant off-diagonal entry $c$ (Section 9, line 357). -/
def equicorrGram (m : ℕ) (c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else c

/-- Definitional expansion of `equicorrGram`. -/
theorem equicorrGram_def (m : ℕ) (c : ℝ) :
    equicorrGram m c = Matrix.of fun i j ↦ if i = j then 1 else c := by
  rfl

@[simp, grind =]
theorem equicorrGram_apply (m : ℕ) (c : ℝ) (i j : Fin m) :
    equicorrGram m c i j = if i = j then 1 else c := by
  rfl

@[grind =]
theorem equicorrGram_diag (m : ℕ) (c : ℝ) (i : Fin m) :
    equicorrGram m c i i = 1 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- Off-diagonal entries of `equicorrGram m c` equal `c`. -/
theorem equicorrGram_offDiag {m : ℕ} (c : ℝ) {i j : Fin m} (hij : i ≠ j) :
    equicorrGram m c i j = c :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)

/-- The equicorrelation Gram matrix `equicorrGram m c` is symmetric. -/
theorem isSymm_equicorrGram (m : ℕ) (c : ℝ) : (equicorrGram m c).IsSymm := by
  ext i j; simp [eq_comm]

/-- The equicorrelation Gram matrix `equicorrGram m c` is Hermitian. -/
theorem isHermitian_equicorrGram (m : ℕ) (c : ℝ) : (equicorrGram m c).IsHermitian :=
  isSymm_equicorrGram m c

/-- Algebraic decomposition $G^{\mathrm{iso}}_m(c) = (1 - c) I_m + c J_m$ where $J_m$ is the
all-ones matrix (Section 9, line 357). -/
theorem equicorrGram_eq_smul_one_add_ones (m : ℕ) (c : ℝ) :
    equicorrGram m c =
      (1 - c) • (1 : Matrix (Fin m) (Fin m) ℝ) + c • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- The all-ones vector $\mathbf{1}$ is an eigenvector of $G^{\mathrm{iso}}_m(c)$ with eigenvalue
$1 + (m - 1) c$ (Section 9, lines 345 and 357). -/
theorem equicorrGram_mulVec_ones (m : ℕ) (c : ℝ) :
    (equicorrGram m c).mulVec (fun _ ↦ 1) = (1 + ((m : ℝ) - 1) * c) • (fun _ ↦ 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), equicorrGram_diag,
      sum_erase_const i fun j hj ↦ equicorrGram_offDiag c hj.symm]

/-- Every vector $v$ orthogonal to $\mathbf{1}$ ($\sum_i v_i = 0$) is an eigenvector of
$G^{\mathrm{iso}}_m(c)$ with eigenvalue $1 - c$ (Section 9, lines 345 and 357). -/
theorem equicorrGram_mulVec_of_sum_eq_zero {m : ℕ} (c : ℝ) {v : Fin m → ℝ}
    (hv : ∑ i : Fin m, v i = 0) :
    (equicorrGram m c).mulVec v = (1 - c) • v := by
  rw [equicorrGram_eq_smul_one_add_ones, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i; simp [Matrix.mulVec, dotProduct, hv]

/-- Exact eigenvalue tuple of the $m \times m$ equicorrelation matrix $G^{\mathrm{iso}}_m(c)$:
$\lambda_0 = 1 + (m - 1)c$ and $\lambda_k = 1 - c$ for $k > 0$ (Section 9, lines 345 and 357). -/
def equicorrEigenvalues (m : ℕ) (c : ℝ) (k : Fin m) : ℝ :=
  if k.val = 0 then 1 + ((m : ℝ) - 1) * c else 1 - c

/-- Definitional expansion of `equicorrEigenvalues`. -/
theorem equicorrEigenvalues_def (m : ℕ) (c : ℝ) (k : Fin m) :
    equicorrEigenvalues m c k = if k.val = 0 then 1 + ((m : ℝ) - 1) * c else 1 - c := by
  rfl

@[simp, grind =]
theorem equicorrEigenvalues_zero {m : ℕ} [NeZero m] (c : ℝ) :
    equicorrEigenvalues m c 0 = 1 + ((m : ℝ) - 1) * c :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- All non-principal eigenvalues ($k.\mathrm{val} \neq 0$) equal $1 - c$. -/
theorem equicorrEigenvalues_of_val_ne_zero {m : ℕ} (c : ℝ) {k : Fin m} (hk : k.val ≠ 0) :
    equicorrEigenvalues m c k = 1 - c :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)

/-- All non-principal eigenvalues ($k \neq 0$) of `equicorrGram m c` equal $1 - c$. -/
theorem equicorrEigenvalues_of_ne_zero {m : ℕ} [NeZero m] (c : ℝ) {k : Fin m} (hk : k ≠ 0) :
    equicorrEigenvalues m c k = 1 - c :=
  equicorrEigenvalues_of_val_ne_zero c fun h ↦ hk (Fin.ext h)

/-- For $c \in [0, 1)$, all eigenvalues of `equicorrGram m c` are strictly positive. -/
theorem equicorrEigenvalues_pos {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (k : Fin m) :
    0 < equicorrEigenvalues m c k := by
  have hm : 1 ≤ m := Fin.pos k
  rw [equicorrEigenvalues_def]
  split_ifs
  · have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; nlinarith
  · linarith

/-- Trace identity for the equicorrelation spectrum: $\sum_{k=0}^{m-1} \lambda_k = m$
(valid for $m \ge 1$). -/
theorem sum_equicorrEigenvalues {m : ℕ} [NeZero m] (c : ℝ) :
    ∑ k : Fin m, equicorrEigenvalues m c k = (m : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), equicorrEigenvalues_zero,
    sum_erase_const (0 : Fin m) fun k hk ↦ equicorrEigenvalues_of_ne_zero c hk]
  ring

/-- Product of the equicorrelation eigenvalues:
$\prod_{k=0}^{m-1} \lambda_k = (1 + (m - 1) c)(1 - c)^{m - 1}$. -/
theorem prod_equicorrEigenvalues {m : ℕ} [NeZero m] (c : ℝ) :
    ∏ k : Fin m, equicorrEigenvalues m c k = (1 + ((m : ℝ) - 1) * c) * (1 - c) ^ (m - 1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin m)), equicorrEigenvalues_zero]
  have hcongr : ∏ k ∈ Finset.univ.erase (0 : Fin m), equicorrEigenvalues m c k =
      ∏ _k ∈ Finset.univ.erase (0 : Fin m), (1 - c) :=
    Finset.prod_congr rfl fun k hk ↦ equicorrEigenvalues_of_ne_zero c (Finset.ne_of_mem_erase hk)
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin m)),
    Finset.card_univ, Fintype.card_fin]

/-- Exact determinant of the $m \times m$ equicorrelation Gram matrix:
$\det G^{\mathrm{iso}}_m(c) = (1 + (m - 1) c)(1 - c)^{m - 1}$ for every $m \ge 1$ and
$c \in \mathbb{R}$ (Section 9, Theorem 3(i) and line 361). -/
theorem det_equicorrGram {m : ℕ} [NeZero m] (c : ℝ) :
    (equicorrGram m c).det = (1 + ((m : ℝ) - 1) * c) * (1 - c) ^ (m - 1) := by
  have hm : 1 ≤ m := NeZero.pos m
  by_cases hc : c = 1
  · subst hc
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp [Matrix.det_unique]
    · have h01 : (0 : Fin m) ≠ ⟨1, hm2⟩ := fun h ↦ by simpa using congrArg Fin.val h
      have hrow : equicorrGram m 1 0 = equicorrGram m 1 ⟨1, hm2⟩ := by
        ext j
        by_cases h0 : (0 : Fin m) = j <;> by_cases h1 : (⟨1, hm2⟩ : Fin m) = j <;> simp [h0, h1]
      simp [Matrix.det_zero_of_row_eq h01 hrow, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hm2)]
  · have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have hfac : equicorrGram m c =
        (1 - c) • (1 - Matrix.vecMulVec (fun _ ↦ -(c / (1 - c))) (fun _ ↦ 1)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]
      · field_simp; ring
      · field_simp
    have hdot : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ -(c / (1 - c))) =
        -((m : ℝ) * (c / (1 - c))) := by simp [dotProduct]
    have hpow : (1 - c) ^ m = (1 - c) ^ (m - 1) * (1 - c) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hfac, Matrix.det_smul, Fintype.card_fin, TauCeti.det_one_sub_vecMulVec, hdot, hpow]
    field_simp; ring

/-- For $m \ge 1$ and $c \in [0, 1)$, the equicorrelation Gram matrix has strictly positive
determinant $\det G^{\mathrm{iso}}_m(c) > 0$. -/
theorem det_equicorrGram_pos {m : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 < (equicorrGram m c).det := by
  rw [det_equicorrGram, ← prod_equicorrEigenvalues]
  exact Finset.prod_pos fun k _ ↦ equicorrEigenvalues_pos hc0 hc1 k

/-- Log-determinant identity for the equicorrelation Gram matrix:
$\log \det G^{\mathrm{iso}}_m(c) = \log(1 + (m - 1)c) + (m - 1)\log(1 - c) =
\sum_k \log \lambda_k$ for $m \ge 1$ and $c \in [0, 1)$ (Section 9, Theorem 3(i) and
line 361). -/
theorem log_det_equicorrGram {m : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Real.log (equicorrGram m c).det =
        Real.log (1 + ((m : ℝ) - 1) * c) + ((m : ℝ) - 1) * Real.log (1 - c) ∧
      Real.log (equicorrGram m c).det = ∑ k : Fin m, Real.log (equicorrEigenvalues m c k) := by
  have hm : 1 ≤ m := NeZero.pos m
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  have h1 : 0 < 1 + ((m : ℝ) - 1) * c := by linarith [mul_nonneg hm1_nn hc0]
  have h2 : 0 < 1 - c := sub_pos.mpr hc1
  have hlog : Real.log (equicorrGram m c).det =
      Real.log (1 + ((m : ℝ) - 1) * c) + ((m : ℝ) - 1) * Real.log (1 - c) := by
    rw [det_equicorrGram, Real.log_mul h1.ne' (pow_ne_zero _ h2.ne'), Real.log_pow,
      Nat.cast_sub hm, Nat.cast_one]
  refine ⟨hlog, ?_⟩
  rw [hlog, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), equicorrEigenvalues_zero,
    sum_erase_const (0 : Fin m) fun k hk ↦ by rw [equicorrEigenvalues_of_ne_zero c hk]]

private lemma isHermitian_smul_one (m : ℕ) (a : ℝ) :
    (a • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma eigenvalues₀_smul_one (m : ℕ) (a : ℝ) (k : Fin (Fintype.card (Fin m))) :
    (isHermitian_smul_one m a).eigenvalues₀ k = a := by
  set hB := isHermitian_smul_one m a
  have heig : ∀ i : Fin m, hB.eigenvalues i = a := by
    intro i
    have hmul := hB.mulVec_eigenvectorBasis i
    have hmul' : (a • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (hB.eigenvectorBasis i).ofLp =
        a • (hB.eigenvectorBasis i).ofLp := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hne : (hB.eigenvectorBasis i).ofLp ≠ 0 := by
      intro hz
      have hnorm : ‖hB.eigenvectorBasis i‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
      have hzero : hB.eigenvectorBasis i = 0 := by
        ext j; exact congrFun hz j
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact smul_left_injective ℝ hne (hmul.symm.trans hmul')
  rw [← hB.eigenvalues_apply_equivOfCardEq k]
  exact heig _

private lemma eigenvalues₀_add_smul_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (a : ℝ) (k : Fin (Fintype.card (Fin m))) :
    (hA.add (isHermitian_smul_one m a)).eigenvalues₀ k = hA.eigenvalues₀ k + a := by
  have hm_pos : 0 < Fintype.card (Fin m) := Nat.zero_lt_of_lt k.isLt
  have hle : (hA.add (isHermitian_smul_one m a)).eigenvalues₀ k ≤ hA.eigenvalues₀ k + a := by
    have h := hA.eigenvalues₀_add_le (isHermitian_smul_one m a)
      (i := k) (j := ⟨0, hm_pos⟩) (k := k) (by simp)
    rwa [eigenvalues₀_smul_one] at h
  have hge : hA.eigenvalues₀ k + a ≤ (hA.add (isHermitian_smul_one m a)).eigenvalues₀ k := by
    have h := hA.le_eigenvalues₀_add (isHermitian_smul_one m a)
      (i := k) (j := ⟨Fintype.card (Fin m) - 1, Nat.sub_lt hm_pos zero_lt_one⟩) (k := k)
      (by dsimp; omega)
    rwa [eigenvalues₀_smul_one] at h
  exact le_antisymm hle hge

private lemma eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (k : Fin (Fintype.card (Fin m))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

/-- Exact identification of the sorted Hermitian eigenvalues `eigenvalues₀` of the
equicorrelation matrix `equicorrGram m c` for $c \ge 0$: the largest eigenvalue is
$1 + (m - 1) c$ and all remaining $m - 1$ eigenvalues equal $1 - c$
(Section 9, Theorem 3(i), lines 345 and 357). -/
theorem eigenvalues₀_equicorrGram {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (k : Fin (Fintype.card (Fin m))) :
    (isHermitian_equicorrGram m c).eigenvalues₀ k =
      equicorrEigenvalues m c (k.cast (Fintype.card_fin m)) := by
  let A : Matrix (Fin m) (Fin m) ℝ := c • Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hA_vec : A = Matrix.vecMulVec (fun _ ↦ c) (fun _ ↦ (1 : ℝ)) := by
    ext i j; simp [A, Matrix.vecMulVec_apply]
  have hA_psd : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [A], fun v ↦ ?_⟩
    have hquad : star v ⬝ᵥ A *ᵥ v = c * (∑ i : Fin m, v i) ^ 2 := by
      simp only [A, dotProduct, Matrix.mulVec, star_trivial, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    rw [hquad]
    exact mul_nonneg hc0 (sq_nonneg _)
  have hA_rank : A.rank ≤ 1 := by
    rw [hA_vec]; exact Matrix.rank_vecMulVec_le _ _
  have hA_zero : ∀ j : Fin (Fintype.card (Fin m)), j.val ≠ 0 → hA_psd.1.eigenvalues₀ j = 0 :=
    fun j hj ↦ hA_psd.eigenvalues₀_eq_zero_of_rank_le hA_rank j (Nat.one_le_iff_ne_zero.mpr hj)
  have hA_sum : ∑ j : Fin (Fintype.card (Fin m)), hA_psd.1.eigenvalues₀ j = (m : ℝ) * c := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    calc ∑ j : Fin (Fintype.card (Fin m)), hA_psd.1.eigenvalues₀ j
        = ∑ j : Fin (Fintype.card (Fin m)), hA_psd.1.eigenvalues (e j) :=
          Finset.sum_congr rfl fun j _ ↦ (hA_psd.1.eigenvalues_apply_equivOfCardEq j).symm
      _ = ∑ i : Fin m, hA_psd.1.eigenvalues i := Equiv.sum_comp e _
      _ = A.trace := hA_psd.1.trace_eq_sum_eigenvalues.symm
      _ = (m : ℝ) * c := by simp [A, Matrix.trace, Matrix.diag]
  have hEq : equicorrGram m c = A + (1 - c) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [equicorrGram_eq_smul_one_add_ones, add_comm]
  rw [eigenvalues₀_congr (isHermitian_equicorrGram m c)
    (hA_psd.1.add (isHermitian_smul_one m (1 - c))) hEq k,
    eigenvalues₀_add_smul_one hA_psd.1 (1 - c) k, equicorrEigenvalues_def]
  dsimp only [Fin.val_cast]
  split_ifs with hk
  · have hA_k : hA_psd.1.eigenvalues₀ k = (m : ℝ) * c := by
      have hsingle : ∑ j : Fin (Fintype.card (Fin m)), hA_psd.1.eigenvalues₀ j =
          hA_psd.1.eigenvalues₀ k :=
        Finset.sum_eq_single k
          (fun j _ hjk ↦ hA_zero j fun hj0 ↦ hjk (Fin.ext (hj0.trans hk.symm)))
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ k)))
      linarith
    rw [hA_k]; ring
  · rw [hA_zero k hk, zero_add]

/-- **Theorem 3(i) — Weyl spectral concentration** (Section 9, lines 345 and 357): for any real
Hermitian matrix $G \in \mathbb{R}^{m \times m}$ ($m \ge 1$) with unit diagonal $G_{ii} = 1$ and
off-diagonal entries satisfying $|G_{ij} - c| \le \varepsilon$ ($c \ge 0$, $\varepsilon \ge 0$),
the largest sorted eigenvalue of $G$ lies within $m \varepsilon$ of $1 + (m - 1) c$, and every
other sorted eigenvalue lies within $m \varepsilon$ of $1 - c$. -/
theorem weyl_nearIsotropic_eigenvalues₀ {m : ℕ} [NeZero m]
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian) {c ε : ℝ}
    (hc0 : 0 ≤ c) (hε : 0 ≤ ε) (hdiag : ∀ i, G i i = 1)
    (hoff : ∀ i j, i ≠ j → |G i j - c| ≤ ε) :
    |hG.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm 0) - (1 + ((m : ℝ) - 1) * c)| ≤
        (m : ℝ) * ε ∧
      ∀ k : Fin m, k ≠ 0 →
        |hG.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k) - (1 - c)| ≤ (m : ℝ) * ε := by
  have hentry : ∀ i j : Fin m, ‖G i j - equicorrGram m c i j‖ ≤ ε := by
    intro i j
    rw [Real.norm_eq_abs]
    by_cases hij : i = j
    · subst hij; simpa [hdiag i] using hε
    · rw [equicorrGram_offDiag c hij]; exact hoff i j hij
  have hweyl : ∀ j : Fin (Fintype.card (Fin m)),
      |hG.eigenvalues₀ j - (isHermitian_equicorrGram m c).eigenvalues₀ j| ≤ (m : ℝ) * ε := by
    intro j
    simpa [Fintype.card_fin] using
      hG.abs_eigenvalues₀_sub_le_of_entry_le (isHermitian_equicorrGram m c) hentry j
  refine ⟨?_, ?_⟩
  · have h0 := hweyl (Fin.cast (Fintype.card_fin m).symm 0)
    rw [eigenvalues₀_equicorrGram hc0] at h0
    simpa [equicorrEigenvalues_zero] using h0
  · intro k hk
    have hk' := hweyl (Fin.cast (Fintype.card_fin m).symm k)
    rw [eigenvalues₀_equicorrGram hc0] at hk'
    simpa [equicorrEigenvalues_of_ne_zero c hk] using hk'

/-- Near-isotropic Rayleigh-quotient perturbation bound: if $G$ has unit diagonal and off-diagonal
entries within $\varepsilon \ge 0$ of $c$, then
$|v^\top G v - v^\top G^{\mathrm{iso}}_m(c) v| \le \varepsilon \bigl(\sum_i |v_i|\bigr)^2$. -/
theorem abs_dotProduct_mulVec_sub_equicorrGram_le {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (c ε : ℝ) (hdiag : ∀ i, G i i = 1) (hoff : ∀ i j, i ≠ j → |G i j - c| ≤ ε)
    (hε : 0 ≤ ε) (v : Fin m → ℝ) :
    |dotProduct v (G.mulVec v) - dotProduct v ((equicorrGram m c).mulVec v)| ≤
      ε * (∑ i : Fin m, |v i|) ^ 2 := by
  have hdiff : dotProduct v (G.mulVec v) - dotProduct v ((equicorrGram m c).mulVec v) =
      ∑ i : Fin m, ∑ j : Fin m, v i * (G i j - equicorrGram m c i j) * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc |∑ i : Fin m, ∑ j : Fin m, v i * (G i j - equicorrGram m c i j) * v j|
      ≤ ∑ i : Fin m, ∑ j : Fin m, |v i * (G i j - equicorrGram m c i j) * v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |v i| * ε * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hentry : |G i j - equicorrGram m c i j| ≤ ε := by
          by_cases hij : i = j
          · subst hij; simpa [hdiag i] using hε
          · rw [equicorrGram_offDiag c hij]; exact hoff i j hij
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hentry (abs_nonneg _)) (abs_nonneg _)
    _ = ε * (∑ i : Fin m, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- $\ell_2$ near-isotropic Rayleigh-quotient perturbation bound (Section 9, line 357):
$|v^\top G v - v^\top G^{\mathrm{iso}}_m(c) v| \le m \varepsilon \sum_i v_i^2$. -/
theorem abs_dotProduct_mulVec_sub_equicorrGram_le_card_mul_sum_sq {m : ℕ}
    (G : Matrix (Fin m) (Fin m) ℝ) (c ε : ℝ) (hdiag : ∀ i, G i i = 1)
    (hoff : ∀ i j, i ≠ j → |G i j - c| ≤ ε) (hε : 0 ≤ ε) (v : Fin m → ℝ) :
    |dotProduct v (G.mulVec v) - dotProduct v ((equicorrGram m c).mulVec v)| ≤
      (m : ℝ) * ε * ∑ i : Fin m, v i ^ 2 := by
  have hcs : (∑ i : Fin m, |v i|) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, v i ^ 2 := by
    simpa [Fintype.card_fin, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun i ↦ |v i|)
  calc |dotProduct v (G.mulVec v) - dotProduct v ((equicorrGram m c).mulVec v)|
      ≤ ε * (∑ i : Fin m, |v i|) ^ 2 :=
        abs_dotProduct_mulVec_sub_equicorrGram_le G c ε hdiag hoff hε v
    _ ≤ ε * ((m : ℝ) * ∑ i : Fin m, v i ^ 2) := mul_le_mul_of_nonneg_left hcs hε
    _ = (m : ℝ) * ε * ∑ i : Fin m, v i ^ 2 := by ring

/-!
### Section 9.4: Theorem 3(ii) — Effective Rank in the Near-Isotropic Regime
-/

/-- Effective rank $D_{\mathrm{eff}}(G^{\mathrm{iso}}_m(c))$ of the $m \times m$ equicorrelation
spectrum (Section 9, Theorem 3(ii), line 346). -/
def isoEffectiveRank (m : ℕ) (c : ℝ) : ℝ :=
  effectiveRank (equicorrEigenvalues m c)

/-- Definitional expansion of `isoEffectiveRank`. -/
theorem isoEffectiveRank_def (m : ℕ) (c : ℝ) :
    isoEffectiveRank m c = effectiveRank (equicorrEigenvalues m c) := by
  rfl

/-- Genuine matrix effective rank of `equicorrGram m c` coincides with `isoEffectiveRank m c` for
every $c \ge 0$. -/
theorem matrixEffectiveRank_equicorrGram {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) :
    matrixEffectiveRank (equicorrGram m c) (isHermitian_equicorrGram m c) =
      isoEffectiveRank m c := by
  let e : Equiv.Perm (Fin m) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm.trans
      (finCongr (Fintype.card_fin m))
  have he : ∀ i : Fin m, (isHermitian_equicorrGram m c).eigenvalues i =
      equicorrEigenvalues m c (e i) := by
    intro i
    set j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i
    have hi : Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) j = i :=
      Equiv.apply_symm_apply _ i
    rw [← hi, (isHermitian_equicorrGram m c).eigenvalues_apply_equivOfCardEq j,
      eigenvalues₀_equicorrGram hc0 j]
    simp [e, j]
  rw [matrixEffectiveRank_of_eigenvalues_equiv (isHermitian_equicorrGram m c) e he,
    isoEffectiveRank_def]

/-- **Theorem 3(ii) — Perturbed genuine `matrixEffectiveRank` bound** (Section 9, line 346):
for any near-isotropic unit-vector cloud $x : \mathrm{Fin}\, m \to \mathbb{R}^n$ ($m \ge 1$) with
$|\langle x_i, x_j \rangle - c| \le \varepsilon$ ($c \ge 0$),
$0 \le m - D_{\mathrm{eff}}(G_S) \le m(m - 1)(c + \varepsilon)^2$. -/
theorem card_sub_matrixEffectiveRank_dppGramMatrix_le {m n : ℕ} [NeZero m] {c ε : ℝ}
    (hc0 : 0 ≤ c) {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hunit : ∀ i, ‖x i‖ = 1) (hoff : ∀ i j, i ≠ j → |inner ℝ (x i) (x j) - c| ≤ ε) :
    0 ≤ (m : ℝ) - matrixEffectiveRank (dppGramMatrix x) (isSymm_dppGramMatrix x) ∧
      (m : ℝ) - matrixEffectiveRank (dppGramMatrix x) (isSymm_dppGramMatrix x) ≤
        (m : ℝ) * ((m : ℝ) - 1) * (c + ε) ^ 2 := by
  have hdiag : ∀ i : Fin m, dppGramMatrix x i i = 1 := fun i ↦ by
    rw [dppGramMatrix_apply, real_inner_self_eq_norm_sq, hunit i, one_pow]
  have htr : 0 < (dppGramMatrix x).trace := by
    have htr_eq : (dppGramMatrix x).trace = (m : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [htr_eq]
    exact Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨sub_nonneg.mpr (matrixEffectiveRank_le_dim (dppGramMatrix_posSemidef x) htr), ?_⟩
  have hkl := dim_sub_matrixEffectiveRank_le (dppGramMatrix_posSemidef x) hdiag
  refine hkl.trans ?_
  calc ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (dppGramMatrix x i j) ^ 2
      ≤ ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, (c + ε) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have habs : |inner ℝ (x i) (x j)| ≤ c + ε := by
          have htri := abs_sub_abs_le_abs_sub (inner ℝ (x i) (x j)) c
          rw [abs_of_nonneg hc0] at htri
          linarith [hoff i j hij]
        rw [dppGramMatrix_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ∑ _i : Fin m, ((m : ℝ) - 1) * (c + ε) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos m), Nat.cast_one]
    _ = (m : ℝ) * ((m : ℝ) - 1) * (c + ε) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For $m \ge 1$, `isoEffectiveRank m c` equals $\exp(H(\hat{\lambda}))$. -/
theorem isoEffectiveRank_eq_exp_spectralEntropy {m : ℕ} [NeZero m] (c : ℝ) :
    isoEffectiveRank m c = Real.exp (spectralEntropy (equicorrEigenvalues m c)) := by
  have hsum : 0 < ∑ k : Fin m, equicorrEigenvalues m c k := by
    rw [sum_equicorrEigenvalues]
    exact Nat.cast_pos.mpr (NeZero.pos m)
  rw [isoEffectiveRank_def, effectiveRank_of_sum_pos hsum]

/-- At zero correlation ($c = 0$), the equicorrelation matrix is the identity $I_m$ and its
effective rank attains the full cardinality $m$ (Section 9, line 346). -/
theorem isoEffectiveRank_zero {m : ℕ} [NeZero m] :
    isoEffectiveRank m 0 = (m : ℝ) := by
  have heq : equicorrEigenvalues m 0 = fun _ : Fin m ↦ 1 := by
    ext k; rw [equicorrEigenvalues_def]; split_ifs <;> ring
  rw [isoEffectiveRank_def, heq, effectiveRank_const_pos zero_lt_one]

/-- For $m \ge 1$ and $c \in [0, 1)$, `isoEffectiveRank m c` is at least $1$. -/
theorem one_le_isoEffectiveRank {m : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    1 ≤ isoEffectiveRank m c := by
  have hsum : 0 < ∑ k : Fin m, equicorrEigenvalues m c k := by
    rw [sum_equicorrEigenvalues]
    exact Nat.cast_pos.mpr (NeZero.pos m)
  rw [isoEffectiveRank_def]
  exact one_le_effectiveRank (fun k ↦ (equicorrEigenvalues_pos hc0 hc1 k).le) hsum

/-- For $m \ge 1$ and $c \in [0, 1)$, `isoEffectiveRank m c` is bounded above by $m$. -/
theorem isoEffectiveRank_le_card {m : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    isoEffectiveRank m c ≤ (m : ℝ) := by
  have hsum : 0 < ∑ k : Fin m, equicorrEigenvalues m c k := by
    rw [sum_equicorrEigenvalues]
    exact Nat.cast_pos.mpr (NeZero.pos m)
  rw [isoEffectiveRank_def]
  exact effectiveRank_le_dim (fun k ↦ (equicorrEigenvalues_pos hc0 hc1 k).le) hsum

/-- Principal normalized spectral weight $\hat{\lambda}_0 = \frac{1}{m} + \frac{m - 1}{m} c$ of
$G^{\mathrm{iso}}_m(c)$. -/
theorem normalizedSpectrum_equicorr_zero {m : ℕ} [NeZero m] (c : ℝ) :
    normalizedSpectrum (equicorrEigenvalues m c) 0 =
      (m : ℝ)⁻¹ + (((m : ℝ) - 1) / (m : ℝ)) * c := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [normalizedSpectrum_def, sum_equicorrEigenvalues, equicorrEigenvalues_zero]
  field_simp

/-- Non-principal normalized spectral weights $\hat{\lambda}_k = \frac{1 - c}{m}$ ($k \neq 0$)
of $G^{\mathrm{iso}}_m(c)$. -/
theorem normalizedSpectrum_equicorr_ne_zero {m : ℕ} [NeZero m] (c : ℝ) {k : Fin m}
    (hk : k ≠ 0) :
    normalizedSpectrum (equicorrEigenvalues m c) k = (1 - c) / (m : ℝ) := by
  rw [normalizedSpectrum_def, sum_equicorrEigenvalues, equicorrEigenvalues_of_ne_zero c hk]

/-- Exact $\ell_2$ deviation of the normalized equicorrelation spectrum from the uniform
distribution: $\sum_{k=0}^{m-1} (\hat{\lambda}_k - \frac{1}{m})^2 = \frac{m - 1}{m} c^2$. -/
theorem sum_sq_normalizedSpectrum_equicorr_sub_inv {m : ℕ} [NeZero m] (c : ℝ) :
    ∑ k : Fin m, (normalizedSpectrum (equicorrEigenvalues m c) k - (m : ℝ)⁻¹) ^ 2 =
      (((m : ℝ) - 1) / (m : ℝ)) * c ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), normalizedSpectrum_equicorr_zero,
    sum_erase_const (0 : Fin m) fun k hk ↦ by
      rw [normalizedSpectrum_equicorr_ne_zero c hk,
        show (1 - c) / (m : ℝ) - (m : ℝ)⁻¹ = -(c / (m : ℝ)) by field_simp; ring]]
  field_simp; ring

/-- Exact $\ell_1$ deviation of the normalized equicorrelation spectrum from the uniform
distribution for $c \ge 0$:
$\sum_{k=0}^{m-1} |\hat{\lambda}_k - \frac{1}{m}| = 2 \frac{m - 1}{m} c$. -/
theorem sum_abs_normalizedSpectrum_equicorr_sub_inv {m : ℕ} [NeZero m] {c : ℝ} (hc : 0 ≤ c) :
    ∑ k : Fin m, |normalizedSpectrum (equicorrEigenvalues m c) k - (m : ℝ)⁻¹| =
      2 * (((m : ℝ) - 1) / (m : ℝ)) * c := by
  have hm : 1 ≤ m := NeZero.pos m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), normalizedSpectrum_equicorr_zero,
    add_sub_cancel_left, abs_of_nonneg (mul_nonneg (div_nonneg hm1_nn hm_pos.le) hc),
    sum_erase_const (0 : Fin m) fun k hk ↦ by
      rw [normalizedSpectrum_equicorr_ne_zero c hk,
        show (1 - c) / (m : ℝ) - (m : ℝ)⁻¹ = -(c / (m : ℝ)) by field_simp; ring,
        abs_neg, abs_of_nonneg (div_nonneg hc hm_pos.le)]]
  ring

/-- Sharp KL-divergence bound for the equicorrelation spectral entropy:
$0 \le \log m - H(\hat{\lambda}) \le (m - 1) c^2$ for $m \ge 1$ and $c \in [0, 1)$. -/
theorem log_card_sub_spectralEntropy_equicorr_le {m : ℕ} [NeZero m] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Real.log (m : ℝ) - spectralEntropy (equicorrEigenvalues m c) ≤ ((m : ℝ) - 1) * c ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum_pos : 0 < ∑ k : Fin m, equicorrEigenvalues m c k := by
    rw [sum_equicorrEigenvalues]; exact hm_pos
  have hsum_hat : ∑ k : Fin m, normalizedSpectrum (equicorrEigenvalues m c) k = 1 :=
    sum_normalizedSpectrum hsum_pos.ne'
  have hdiff : Real.log (m : ℝ) - spectralEntropy (equicorrEigenvalues m c) =
      ∑ k : Fin m, normalizedSpectrum (equicorrEigenvalues m c) k *
        Real.log (equicorrEigenvalues m c k) := by
    rw [← one_mul (Real.log (m : ℝ)), ← hsum_hat, Finset.sum_mul, spectralEntropy_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_pos : 0 < equicorrEigenvalues m c k := equicorrEigenvalues_pos hc0 hc1 k
    have hhat : normalizedSpectrum (equicorrEigenvalues m c) k =
        equicorrEigenvalues m c k / (m : ℝ) := by
      rw [normalizedSpectrum_def, sum_equicorrEigenvalues]
    rw [Real.negMulLog, neg_mul, sub_neg_eq_add, ← mul_add, hhat,
      Real.log_div hk_pos.ne' hm_pos.ne']
    ring
  rw [hdiff]
  have hpt : ∀ k : Fin m,
      normalizedSpectrum (equicorrEigenvalues m c) k * Real.log (equicorrEigenvalues m c k) ≤
        (m : ℝ)⁻¹ * (equicorrEigenvalues m c k * (equicorrEigenvalues m c k - 1)) := by
    intro k
    have hk_pos : 0 < equicorrEigenvalues m c k := equicorrEigenvalues_pos hc0 hc1 k
    have hhat_nn : 0 ≤ normalizedSpectrum (equicorrEigenvalues m c) k := by
      rw [normalizedSpectrum_def, sum_equicorrEigenvalues]; exact div_nonneg hk_pos.le hm_pos.le
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk_pos) hhat_nn
    rw [normalizedSpectrum_def, sum_equicorrEigenvalues] at hmul ⊢
    linarith [show equicorrEigenvalues m c k / (m : ℝ) * (equicorrEigenvalues m c k - 1) =
      (m : ℝ)⁻¹ * (equicorrEigenvalues m c k * (equicorrEigenvalues m c k - 1)) by ring]
  calc ∑ k : Fin m, normalizedSpectrum (equicorrEigenvalues m c) k *
        Real.log (equicorrEigenvalues m c k)
      ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, equicorrEigenvalues m c k * (equicorrEigenvalues m c k - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hpt k
    _ = ((m : ℝ) - 1) * c ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), equicorrEigenvalues_zero,
          sum_erase_const (0 : Fin m) fun k hk ↦ by rw [equicorrEigenvalues_of_ne_zero c hk]]
        field_simp; ring

/-- Near-isotropy bound on spectral entropy (Section 9, Theorem 3(ii)):
$|\log m - H(\hat{\lambda})| \le \frac{m c^2}{1 - c}$ for $m \ge 1$ and $c \in [0, 1)$. -/
theorem abs_log_card_sub_spectralEntropy_equicorr_le {m : ℕ} [NeZero m] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    |Real.log (m : ℝ) - spectralEntropy (equicorrEigenvalues m c)| ≤
      (m : ℝ) * c ^ 2 / (1 - c) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum_pos : 0 < ∑ k : Fin m, equicorrEigenvalues m c k := by
    rw [sum_equicorrEigenvalues]; exact hm_pos
  have hle : spectralEntropy (equicorrEigenvalues m c) ≤ Real.log (m : ℝ) := by
    simpa [Fintype.card_fin] using
      spectralEntropy_le_log_dim (fun k ↦ (equicorrEigenvalues_pos hc0 hc1 k).le) hsum_pos
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hmc : ((m : ℝ) - 1) * c ^ 2 ≤ (m : ℝ) * c ^ 2 := by nlinarith [sq_nonneg c]
  have hdiv : (m : ℝ) * c ^ 2 ≤ (m : ℝ) * c ^ 2 / (1 - c) := by
    rw [le_div_iff₀ h1c_pos]
    exact mul_le_of_le_one_right (mul_nonneg hm_pos.le (sq_nonneg c)) (by linarith)
  exact (log_card_sub_spectralEntropy_equicorr_le hc0 hc1).trans (hmc.trans hdiv)

/-- Nonnegativity of $m - D_{\mathrm{eff}}(G^{\mathrm{iso}}_m(c))$ for $m \ge 1$ and
$c \in [0, 1)$. -/
theorem card_sub_isoEffectiveRank_nonneg {m : ℕ} [NeZero m] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 ≤ (m : ℝ) - isoEffectiveRank m c :=
  sub_nonneg.mpr (isoEffectiveRank_le_card hc0 hc1)

/-- Near-isotropy $O(m^2 c^2)$ effective-rank estimate (Section 9, Theorem 3(ii), line 346):
$m - D_{\mathrm{eff}}(G^{\mathrm{iso}}_m(c)) \le \frac{m^2 c^2}{1 - c}$ for $m \ge 1$ and
$c \in [0, 1)$. -/
theorem card_sub_isoEffectiveRank_le {m : ℕ} [NeZero m] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (m : ℝ) - isoEffectiveRank m c ≤ (m : ℝ) ^ 2 * c ^ 2 / (1 - c) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum_pos : 0 < ∑ k : Fin m, equicorrEigenvalues m c k := by
    rw [sum_equicorrEigenvalues]; exact hm_pos
  have hle : spectralEntropy (equicorrEigenvalues m c) ≤ Real.log (m : ℝ) := by
    simpa [Fintype.card_fin] using
      spectralEntropy_le_log_dim (fun k ↦ (equicorrEigenvalues_pos hc0 hc1 k).le) hsum_pos
  set Δ : ℝ := Real.log (m : ℝ) - spectralEntropy (equicorrEigenvalues m c)
  have hexp : Real.exp (spectralEntropy (equicorrEigenvalues m c)) = (m : ℝ) * Real.exp (-Δ) := by
    rw [show spectralEntropy (equicorrEigenvalues m c) = Real.log (m : ℝ) - Δ by simp [Δ],
      sub_eq_add_neg, Real.exp_add, Real.exp_log hm_pos]
  have hΔ_le : Δ ≤ (m : ℝ) * c ^ 2 / (1 - c) := by
    have habs := abs_log_card_sub_spectralEntropy_equicorr_le (m := m) hc0 hc1
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at habs
  rw [isoEffectiveRank_eq_exp_spectralEntropy, hexp]
  calc (m : ℝ) - (m : ℝ) * Real.exp (-Δ) = (m : ℝ) * (1 - Real.exp (-Δ)) := by ring
    _ ≤ (m : ℝ) * Δ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-Δ)]) hm_pos.le
    _ ≤ (m : ℝ) * ((m : ℝ) * c ^ 2 / (1 - c)) := mul_le_mul_of_nonneg_left hΔ_le hm_pos.le
    _ = (m : ℝ) ^ 2 * c ^ 2 / (1 - c) := by ring

private def isoEntropyReal (m c : ℝ) : ℝ :=
  -((c + (1 - c) / m) * Real.log (c + (1 - c) / m)) -
    (1 - c) * (1 - 1 / m) * Real.log (1 - c) + (1 - c) * (1 - 1 / m) * Real.log m

private lemma spectralEntropy_equicorr_eq_isoEntropyReal {m : ℕ} [NeZero m] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    spectralEntropy (equicorrEigenvalues m c) = isoEntropyReal (m : ℝ) c := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hp0_eq : normalizedSpectrum (equicorrEigenvalues m c) 0 = c + (1 - c) / (m : ℝ) := by
    rw [normalizedSpectrum_equicorr_zero]; field_simp; ring
  have harg : (0 : ℝ) < c + (1 - c) / (m : ℝ) := by linarith [div_pos h1c_pos hm_pos]
  rw [spectralEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)), hp0_eq,
    sum_erase_const (0 : Fin m) fun k hk ↦ by rw [normalizedSpectrum_equicorr_ne_zero c hk],
    Real.negMulLog, Real.negMulLog, Real.log_div h1c_pos.ne' hm_pos.ne', isoEntropyReal]
  field_simp; ring

/-- For fixed $m \ge 2$, the equicorrelation effective rank `isoEffectiveRank m c` is strictly
decreasing in $c \in [0, 1)$. -/
theorem isoEffectiveRank_strictAnti_corr {m : ℕ} (hm : 2 ≤ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ < c₂) (hc₂ : c₂ < 1) :
    isoEffectiveRank m c₂ < isoEffectiveRank m c₁ := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  let f : ℝ → ℝ := fun c ↦
    Real.negMulLog ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) +
      ((m : ℝ) - 1) * Real.negMulLog ((1 - c) / (m : ℝ))
  have hf_eq : ∀ c : ℝ, spectralEntropy (equicorrEigenvalues m c) = f c := fun c ↦ by
    rw [spectralEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)),
      sum_erase_const (0 : Fin m) fun k hk ↦ by rw [normalizedSpectrum_equicorr_ne_zero c hk],
      normalizedSpectrum_def, sum_equicorrEigenvalues, equicorrEigenvalues_zero]
  have hcont : ContinuousOn f (Set.Ico 0 1) :=
    ((Real.continuous_negMulLog.comp (by fun_prop)).add
      (continuous_const.mul (Real.continuous_negMulLog.comp (by fun_prop)))).continuousOn
  have hanti : StrictAntiOn f (Set.Ico 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1) hcont
      (f' := fun c ↦ (((m : ℝ) - 1) / (m : ℝ)) *
        Real.log ((1 - c) / (1 + ((m : ℝ) - 1) * c))) ?_ ?_
    · intro c hc_int
      rw [interior_Ico] at hc_int
      have ha_pos : 0 < (1 + ((m : ℝ) - 1) * c) / (m : ℝ) :=
        div_pos (by nlinarith [hc_int.1]) hm_pos
      have hb_pos : 0 < (1 - c) / (m : ℝ) := div_pos (sub_pos.mpr hc_int.2) hm_pos
      have h1 : HasDerivAt (fun x ↦ (1 + ((m : ℝ) - 1) * x) / (m : ℝ))
          (((m : ℝ) - 1) / (m : ℝ)) c := by
        simpa using (((hasDerivAt_id' c).const_mul ((m : ℝ) - 1)).const_add 1).div_const (m : ℝ)
      have h2 : HasDerivAt (fun x ↦ (1 - x) / (m : ℝ)) (-(1 / (m : ℝ))) c := by
        convert ((hasDerivAt_id' c).const_sub 1).div_const (m : ℝ) using 1; ring
      have hd1 := (Real.hasDerivAt_negMulLog ha_pos.ne').comp c h1
      have hd2 := ((Real.hasDerivAt_negMulLog hb_pos.ne').comp c h2).const_mul ((m : ℝ) - 1)
      refine (hd1.add hd2).congr_deriv ?_ |>.hasDerivWithinAt
      have hratio : ((1 - c) / (m : ℝ)) / ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) =
          (1 - c) / (1 + ((m : ℝ) - 1) * c) := by field_simp
      rw [← hratio, Real.log_div hb_pos.ne' ha_pos.ne']; ring
    · intro c hc_int
      rw [interior_Ico] at hc_int
      have hnum : 0 < 1 - c := sub_pos.mpr hc_int.2
      have hden : 0 < 1 + ((m : ℝ) - 1) * c := by nlinarith [hc_int.1]
      exact mul_neg_of_pos_of_neg (div_pos hm1_pos hm_pos)
        (Real.log_neg (div_pos hnum hden) ((div_lt_one hden).mpr (by nlinarith [hc_int.1])))
  rw [isoEffectiveRank_eq_exp_spectralEntropy, isoEffectiveRank_eq_exp_spectralEntropy,
    Real.exp_lt_exp, hf_eq, hf_eq]
  exact hanti ⟨hc₁, hc.trans hc₂⟩ ⟨hc₁.trans hc.le, hc₂⟩ hc

/-- For fixed $c \in [0, 1)$, the equicorrelation effective rank `isoEffectiveRank m c` is strictly
increasing in the subset size $m \ge 1$. -/
theorem isoEffectiveRank_strictMono_size {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    isoEffectiveRank m₁ c < isoEffectiveRank m₂ c := by
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hcont : ContinuousOn (fun x ↦ isoEntropyReal x c) (Set.Ici 1) := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have harg_pos : 0 < c + (1 - c) / x := by linarith [div_pos h1c_pos hx_pos]
    have h1 : ContinuousAt (fun t ↦ c + (1 - c) / t) x :=
      continuousAt_const.add (continuousAt_const.div continuousAt_id hx_pos.ne')
    have h1x : ContinuousAt (fun t ↦ (1 - c) * (1 - 1 / t)) x :=
      continuousAt_const.mul
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id hx_pos.ne'))
    exact (((h1.mul (h1.log harg_pos.ne')).neg.sub (h1x.mul continuousAt_const)).add
      (h1x.mul (Real.continuousAt_log hx_pos.ne'))).continuousWithinAt
  have hmono : StrictMonoOn (fun x ↦ isoEntropyReal x c) (Set.Ici 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1) hcont
      (f' := fun x ↦ ((1 - c) / x ^ 2) * (x + Real.log ((1 + (x - 1) * c) / (1 - c)))) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have harg_pos : 0 < c + (1 - c) / x := by linarith [div_pos h1c_pos hx_pos]
      have hd_arg : HasDerivAt (fun t ↦ c + (1 - c) / t) (-((1 - c) / x ^ 2)) x := by
        have h := (((hasDerivAt_id' x).inv hx_pos.ne').const_mul (1 - c)).const_add c
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · simp [div_eq_mul_inv]
        · ring
      have hd1 : HasDerivAt (fun t ↦ -((c + (1 - c) / t) * Real.log (c + (1 - c) / t)))
          (((1 - c) / x ^ 2) * (1 + Real.log (c + (1 - c) / x))) x := by
        have h := (Real.hasDerivAt_negMulLog harg_pos.ne').comp x hd_arg
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · simp [Real.negMulLog]; ring
        · ring
      have hd_one_sub : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t) (1 / x ^ 2) x := by
        have h := ((hasDerivAt_id' x).inv hx_pos.ne').const_sub 1
        exact (h.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [one_div])).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t ↦ (1 - c) * (1 - 1 / t) * Real.log (1 - c))
          (((1 - c) / x ^ 2) * Real.log (1 - c)) x := by
        convert ((hd_one_sub.const_mul (1 - c)).mul_const (Real.log (1 - c))) using 1; ring
      have hd3 : HasDerivAt (fun t ↦ (1 - c) * (1 - 1 / t) * Real.log t)
          (((1 - c) / x ^ 2) * (Real.log x + x - 1)) x := by
        convert ((hd_one_sub.const_mul (1 - c)).mul (Real.hasDerivAt_log hx_pos.ne')) using 1
        field_simp; ring
      refine ((hd1.sub hd2).add hd3).congr_deriv ?_ |>.hasDerivWithinAt
      have hfrac : (c + (1 - c) / x) * x / (1 - c) = (1 + (x - 1) * c) / (1 - c) := by
        field_simp; ring
      rw [← hfrac, Real.log_div (mul_pos harg_pos hx_pos).ne' h1c_pos.ne',
        Real.log_mul harg_pos.ne' hx_pos.ne']; ring
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have hge : 1 ≤ (1 + (x - 1) * c) / (1 - c) := (le_div_iff₀ h1c_pos).mpr (by nlinarith)
      exact mul_pos (div_pos h1c_pos (sq_pos_of_pos hx_pos)) (by linarith [Real.log_nonneg hge])
  rw [isoEffectiveRank_eq_exp_spectralEntropy, isoEffectiveRank_eq_exp_spectralEntropy,
    Real.exp_lt_exp, spectralEntropy_equicorr_eq_isoEntropyReal hc0 hc1,
    spectralEntropy_equicorr_eq_isoEntropyReal hc0 hc1]
  exact hmono (Nat.one_le_cast.mpr hm₁) (Nat.one_le_cast.mpr (hm₁.trans hm.le))
    (Nat.cast_lt.mpr hm)

/-!
### Section 9.5: Theorem 3(iii) — Radial Cosine Spread in the Near-Isotropic Regime & Erratum
-/

/-- Exact norm-reduction for unit-norm embeddings ($m > 1$):
$R(S) = 1 - \|\mu_S\|$, holding even when $\mu_S = 0$. -/
theorem radialCosineSpread_unit_eq_one_sub_norm {m n : ℕ} (hm : 1 < m)
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1) :
    radialCosineSpread x = 1 - ‖centroidMean x‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases hμ : centroidMean x = 0
  · rw [radialCosineSpread_of_gt_one hm]
    simp only [hμ, cosineSim_zero_right, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, norm_zero]
    rw [inv_mul_cancel₀ hm_pos.ne']
  · have hmean : ∑ i : Fin m, x i = (m : ℝ) • centroidMean x := by
      rw [centroidMean_def, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    rw [radialCosineSpread_of_gt_one hm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ hm_pos.ne']
    have hsum : (m : ℝ)⁻¹ * ∑ i : Fin m, cosineSim (x i) (centroidMean x) = ‖centroidMean x‖ := by
      have hterm : ∀ i : Fin m, cosineSim (x i) (centroidMean x) =
          inner ℝ (x i) (centroidMean x) / ‖centroidMean x‖ := fun i ↦ by
        rw [cosineSim_def, hunit i, one_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div, ← sum_inner, hmean,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hnorm_ne : ‖centroidMean x‖ ≠ 0 := norm_ne_zero_iff.mpr hμ
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
    rw [hsum]

/-- For unit-norm embeddings $\|x_i\| = 1$ with $m > 1$ and nonzero centroid mean $\mu_S \neq 0$,
`radialCosineSpread x` takes the form
$R(S) = 1 - m^{-1} \sum_{i=1}^m \langle x_i, \mu_S \rangle / \|\mu_S\|$
(Section 9, Theorem 3, line 343). -/
theorem radialCosineSpread_unit_eq {m n : ℕ} (hm : 1 < m)
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hμ : centroidMean x ≠ 0) :
    radialCosineSpread x =
      1 - (m : ℝ)⁻¹ * ∑ i : Fin m, inner ℝ (x i) (centroidMean x) / ‖centroidMean x‖ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_ne : ‖centroidMean x‖ ≠ 0 := norm_ne_zero_iff.mpr hμ
  have hmean : ∑ i : Fin m, x i = (m : ℝ) • centroidMean x := by
    rw [centroidMean_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  rw [radialCosineSpread_unit_eq_one_sub_norm hm hunit, ← Finset.sum_div, ← sum_inner, hmean,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  field_simp

/-- Squared norm of the centroid mean under equicorrelation ($\|x_i\| = 1$,
$\langle x_i, x_j \rangle = c$ for $i \neq j$):
$\|\mu_S\|^2 = (1 + (m - 1) c) / m$. -/
theorem norm_sq_centroidMean_of_equicorr {m n : ℕ} [NeZero m] {c : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hinner : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = c) :
    ‖centroidMean x‖ ^ 2 = (1 + ((m : ℝ) - 1) * c) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [centroidMean_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), mul_pow, ← real_inner_self_eq_norm_sq,
    sum_inner]
  have hrow : ∀ i : Fin m, inner ℝ (x i) (∑ j : Fin m, x j) = 1 + ((m : ℝ) - 1) * c := by
    intro i
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq,
      hunit i, one_pow, sum_erase_const i fun j hj ↦ hinner i j hj.symm]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Norm of the centroid mean under equicorrelation:
$\|\mu_S\| = \sqrt{(1 + (m - 1) c) / m}$. -/
theorem norm_centroidMean_of_equicorr {m n : ℕ} [NeZero m] {c : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hinner : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = c) :
    ‖centroidMean x‖ = Real.sqrt ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) := by
  rw [← Real.sqrt_sq (norm_nonneg (centroidMean x)),
    norm_sq_centroidMean_of_equicorr hunit hinner]

/-- Inner product of each unit vector with the centroid mean under equicorrelation:
$\langle x_i, \mu_S \rangle = (1 + (m - 1) c) / m$. -/
theorem inner_centroidMean_of_equicorr {m n : ℕ} [NeZero m] {c : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hinner : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = c) (i : Fin m) :
    inner ℝ (x i) (centroidMean x) = (1 + ((m : ℝ) - 1) * c) / (m : ℝ) := by
  rw [centroidMean_def, inner_smul_right, inner_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hunit i, one_pow,
    sum_erase_const i fun j hj ↦ hinner i j hj.symm, inv_mul_eq_div]

/-- Repaired Theorem 3(iii) radial cosine spread in the equicorrelated limit:
$R^{\mathrm{iso}}(m, c) = 1 - \sqrt{(1 + (m - 1) c) / m}$ (without the spurious trailing
factor of $m^{-1}$ printed on line 347). -/
def isoRadialSpread (m : ℕ) (c : ℝ) : ℝ :=
  1 - Real.sqrt ((1 + ((m : ℝ) - 1) * c) / (m : ℝ))

/-- Definitional expansion of `isoRadialSpread`. -/
theorem isoRadialSpread_def (m : ℕ) (c : ℝ) :
    isoRadialSpread m c = 1 - Real.sqrt ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) := by
  rfl

@[simp, grind =]
theorem isoRadialSpread_one (c : ℝ) : isoRadialSpread 1 c = 0 := by
  simp [isoRadialSpread_def]

/-- For $m \ge 1$ and $c \le 1$, `isoRadialSpread m c` is nonnegative. -/
theorem isoRadialSpread_nonneg {m : ℕ} [NeZero m] {c : ℝ} (hc1 : c ≤ 1) :
    0 ≤ isoRadialSpread m c := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m); linarith
  have hle1 : (1 + ((m : ℝ) - 1) * c) / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; nlinarith
  rw [isoRadialSpread_def]
  linarith [Real.sqrt_le_one.mpr hle1]

/-- For $m \ge 2$ and $c < 1$, `isoRadialSpread m c` is strictly positive. -/
theorem isoRadialSpread_pos {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc1 : c < 1) :
    0 < isoRadialSpread m c := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hlt1 : (1 + ((m : ℝ) - 1) * c) / (m : ℝ) < 1 := by rw [div_lt_one hm_pos]; nlinarith
  rw [isoRadialSpread_def]
  linarith [(Real.sqrt_lt' one_pos).mpr (by linarith)]

/-- Exact realization of repaired Theorem 3(iii): for equicorrelated unit vectors ($m \ge 1$),
`radialCosineSpread x = isoRadialSpread m c`. -/
theorem radialCosineSpread_of_equicorr {m n : ℕ} [NeZero m] {c : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hinner : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = c) :
    radialCosineSpread x = isoRadialSpread m c := by
  rcases Nat.eq_or_lt_of_le (NeZero.pos m) with hm1 | hm1
  · subst hm1
    rw [radialCosineSpread_subsingleton le_rfl, isoRadialSpread_one]
  · rw [radialCosineSpread_unit_eq_one_sub_norm hm1 hunit,
      norm_centroidMean_of_equicorr hunit hinner, isoRadialSpread_def]

/-- The literal formula printed on line 347 with the spurious extra factor $|S|^{-1}$:
$1 - \sqrt{(1 + (m - 1)c)/m} \cdot m^{-1}$. -/
def printedIsoRadialSpread (m : ℕ) (c : ℝ) : ℝ :=
  1 - Real.sqrt ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) * (m : ℝ)⁻¹

/-- Definitional expansion of `printedIsoRadialSpread`. -/
theorem printedIsoRadialSpread_def (m : ℕ) (c : ℝ) :
    printedIsoRadialSpread m c =
      1 - Real.sqrt ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) * (m : ℝ)⁻¹ := by
  rfl

/-- Concrete orthonormal pair $x_0 = e_0, x_1 = e_1 \in \mathbb{R}^2$ ($m = 2, c = 0$) satisfying
all hypotheses of Theorem 3. -/
def finTwoOrthonormalPair : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- Definitional expansion of `finTwoOrthonormalPair`. -/
theorem finTwoOrthonormalPair_def :
    finTwoOrthonormalPair = ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
  rfl

/-- Compiling counterexample to the printed extra $|S|^{-1}$ factor on line 347: on the
orthonormal pair `finTwoOrthonormalPair` ($m = 2, c = 0$), the embeddings have unit norm and
vanishing pairwise inner product, $R(S) = 1 - \sqrt{1/2}$, and
$R(S) \neq \mathrm{printedIsoRadialSpread}\, 2\, 0$. -/
theorem radialCosineSpread_fin_two_orth_ne_printed :
    (∀ i, ‖finTwoOrthonormalPair i‖ = 1) ∧
      inner ℝ (finTwoOrthonormalPair 0) (finTwoOrthonormalPair 1) = 0 ∧
      radialCosineSpread finTwoOrthonormalPair = 1 - Real.sqrt (1 / 2) ∧
      radialCosineSpread finTwoOrthonormalPair ≠ printedIsoRadialSpread 2 0 := by
  have hunit : ∀ i : Fin 2, ‖finTwoOrthonormalPair i‖ = 1 := by
    intro i; fin_cases i <;> simp [finTwoOrthonormalPair_def]
  have hinner01 : inner ℝ (finTwoOrthonormalPair 0) (finTwoOrthonormalPair 1) = 0 := by
    rw [finTwoOrthonormalPair_def]
    simpa [PiLp.single_apply] using EuclideanSpace.inner_single_left (𝕜 := ℝ) 0 1
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hinner : ∀ i j : Fin 2, i ≠ j →
      inner ℝ (finTwoOrthonormalPair i) (finTwoOrthonormalPair j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hinner01
    · rw [real_inner_comm]; exact hinner01
    · exact False.elim (hij rfl)
  have hval : radialCosineSpread finTwoOrthonormalPair = 1 - Real.sqrt (1 / 2) := by
    rw [radialCosineSpread_of_equicorr hunit hinner, isoRadialSpread_def]; norm_num
  have hne : radialCosineSpread finTwoOrthonormalPair ≠ printedIsoRadialSpread 2 0 := by
    rw [hval, printedIsoRadialSpread_def]; norm_num
  exact ⟨hunit, hinner01, hval, hne⟩

/-- Near-isotropic $O(\varepsilon)$ perturbation bound for the squared centroid mean norm:
if $\|x_i\| = 1$ and $|\langle x_i, x_j \rangle - c| \le \varepsilon$ for all $i \neq j$, then
$\left|\|\mu_S\|^2 - (1 + (m - 1)c)/m\right| \le \frac{m - 1}{m} \varepsilon$. -/
theorem abs_norm_sq_centroidMean_sub_le {m n : ℕ} (c ε : ℝ)
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hunit : ∀ i, ‖x i‖ = 1)
    (hoff : ∀ i j, i ≠ j → |inner ℝ (x i) (x j) - c| ≤ ε) :
    |‖centroidMean x‖ ^ 2 - (1 + ((m : ℝ) - 1) * c) / (m : ℝ)| ≤
      (((m : ℝ) - 1) / (m : ℝ)) * ε := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm0
    simp [centroidMean_def]
  · simp [centroidMean_def, hunit 0]
  · have : NeZero m := ⟨by omega⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hexpand : ‖centroidMean x‖ ^ 2 =
        (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, inner ℝ (x i) (x j) := by
      rw [centroidMean_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
      exact congrArg ((m : ℝ)⁻¹ ^ 2 * ·)
        (Finset.sum_congr rfl fun i _ ↦ inner_sum Finset.univ x (x i))
    have hiso : (1 + ((m : ℝ) - 1) * c) / (m : ℝ) =
        (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, equicorrGram m c i j := by
      have hrow : ∀ i : Fin m, ∑ j : Fin m, equicorrGram m c i j = 1 + ((m : ℝ) - 1) * c :=
        fun i ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), equicorrGram_diag,
            sum_erase_const i fun j hj ↦ equicorrGram_offDiag c hj.symm]
      rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hexpand, hiso, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ)⁻¹)]
    simp_rw [← Finset.sum_sub_distrib]
    have hrow_abs : ∀ i : Fin m,
        |∑ j : Fin m, (inner ℝ (x i) (x j) - equicorrGram m c i j)| ≤ ((m : ℝ) - 1) * ε := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq,
        hunit i, one_pow, equicorrGram_diag, sub_self, zero_add]
      calc |∑ j ∈ Finset.univ.erase i, (inner ℝ (x i) (x j) - equicorrGram m c i j)|
          ≤ ∑ j ∈ Finset.univ.erase i, |inner ℝ (x i) (x j) - equicorrGram m c i j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, |inner ℝ (x i) (x j) - c| := Finset.sum_congr rfl
            fun j hj ↦ by rw [equicorrGram_offDiag c (Finset.ne_of_mem_erase hj).symm]
        _ ≤ ∑ _j ∈ Finset.univ.erase i, ε :=
            Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
        _ = ((m : ℝ) - 1) * ε := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hbound : |∑ i : Fin m, ∑ j : Fin m, (inner ℝ (x i) (x j) - equicorrGram m c i j)| ≤
        (m : ℝ) * ((m : ℝ) - 1) * ε := by
      calc |∑ i : Fin m, ∑ j : Fin m, (inner ℝ (x i) (x j) - equicorrGram m c i j)|
          ≤ ∑ i : Fin m, |∑ j : Fin m, (inner ℝ (x i) (x j) - equicorrGram m c i j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, ((m : ℝ) - 1) * ε := Finset.sum_le_sum fun i _ ↦ hrow_abs i
        _ = (m : ℝ) * ((m : ℝ) - 1) * ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (m : ℝ)⁻¹ ^ 2 * |∑ i : Fin m, ∑ j : Fin m, (inner ℝ (x i) (x j) - equicorrGram m c i j)|
        ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) * ε) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = (((m : ℝ) - 1) / (m : ℝ)) * ε := by field_simp

/-- Near-isotropic $O(\varepsilon)$ perturbation bound for radial cosine spread $R(S)$ itself
(Section 9, Theorem 3(iii), line 347): if $m \ge 2$, $c \in [0, 1)$, $\|x_i\| = 1$, and
$|\langle x_i, x_j \rangle - c| \le \varepsilon$ for all $i \neq j$, then
$|R(S) - R^{\mathrm{iso}}(m, c)| \le
  \frac{m - 1}{m} \varepsilon / \sqrt{(1 + (m - 1)c)/m}$. -/
theorem abs_radialCosineSpread_sub_isoRadialSpread_le {m n : ℕ} (hm : 2 ≤ m) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (ε : ℝ) {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hunit : ∀ i, ‖x i‖ = 1) (hoff : ∀ i j, i ≠ j → |inner ℝ (x i) (x j) - c| ≤ ε) :
    |radialCosineSpread x - isoRadialSpread m c| ≤
      (((m : ℝ) - 1) / (m : ℝ)) * ε / Real.sqrt ((1 + ((m : ℝ) - 1) * c) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  set b : ℝ := (1 + ((m : ℝ) - 1) * c) / (m : ℝ)
  have hb_pos : 0 < b := div_pos (by nlinarith) hm_pos
  have hsqrt_b_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsum_pos : 0 < Real.sqrt b + ‖centroidMean x‖ := by
    linarith [norm_nonneg (centroidMean x)]
  have hdiff_eq : radialCosineSpread x - isoRadialSpread m c =
      Real.sqrt b - ‖centroidMean x‖ := by
    rw [radialCosineSpread_unit_eq_one_sub_norm hm hunit, isoRadialSpread_def]; ring
  have hmul : (Real.sqrt b + ‖centroidMean x‖) * |Real.sqrt b - ‖centroidMean x‖| =
      |b - ‖centroidMean x‖ ^ 2| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1; nlinarith [Real.sq_sqrt hb_pos.le]
  have hle_prod : Real.sqrt b * |Real.sqrt b - ‖centroidMean x‖| ≤
      |‖centroidMean x‖ ^ 2 - b| := by
    rw [abs_sub_comm (‖centroidMean x‖ ^ 2) b, ← hmul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)
  rw [hdiff_eq, le_div_iff₀ hsqrt_b_pos, mul_comm]
  exact hle_prod.trans (abs_norm_sq_centroidMean_sub_le c ε hunit hoff)

/-- Monotonicity of `isoRadialSpread m c` in size $m$ (Section 9, Theorem 3(iii)): for
$c \in [0, 1)$, `isoRadialSpread m₁ c < isoRadialSpread m₂ c` whenever $1 \le m_1 < m_2$. -/
theorem isoRadialSpread_strictMono_size {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    isoRadialSpread m₁ c < isoRadialSpread m₂ c := by
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr (hm₁.trans hm.le)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hrewrite : ∀ m : ℕ, m ≠ 0 → (1 + ((m : ℝ) - 1) * c) / (m : ℝ) = c + (1 - c) / (m : ℝ) := by
    intro m hm_ne
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    field_simp; ring
  rw [isoRadialSpread_def, isoRadialSpread_def, hrewrite m₁ (by omega), hrewrite m₂ (by omega)]
  have hpos₂ : 0 < c + (1 - c) / (m₂ : ℝ) := by linarith [div_pos h1c_pos hm₂_pos]
  have hlt : c + (1 - c) / (m₂ : ℝ) < c + (1 - c) / (m₁ : ℝ) := by gcongr
  linarith [Real.sqrt_lt_sqrt hpos₂.le hlt]

/-- Antitonicity of `isoRadialSpread m c` in correlation $c$ (Section 9, Theorem 3(iii)): for
$m \ge 2$ and $0 \le c_1 < c_2$, `isoRadialSpread m c₂ < isoRadialSpread m c₁`. -/
theorem isoRadialSpread_strictAnti_corr {m : ℕ} (hm : 2 ≤ m) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ < c₂) :
    isoRadialSpread m c₂ < isoRadialSpread m c₁ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hpos₁ : 0 < (1 + ((m : ℝ) - 1) * c₁) / (m : ℝ) := div_pos (by nlinarith) hm_pos
  have hlt : (1 + ((m : ℝ) - 1) * c₁) / (m : ℝ) < (1 + ((m : ℝ) - 1) * c₂) / (m : ℝ) := by gcongr
  rw [isoRadialSpread_def, isoRadialSpread_def]
  linarith [Real.sqrt_lt_sqrt hpos₁.le hlt]

end Papers.arxiv_2606_11222

end
