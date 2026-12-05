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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2606_11222.SemanticInformationLaw

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# The Three-Coordinate Semantic Profile (`arXiv:2606.11222`, §4)

Formalization of **Section 4** ("The Semantic Profile") of Dmitriy
Kompaneets, *"A Geometric Profile of Semantic Information in Text: Frame-Conditional Uniqueness and
a Trade-Off Triangle for Scalar Summaries"* (`arXiv:2606.11222v1`), proved under standard Lean
axioms.

Given a sentence-embedding cloud $X_T = \{e_1, \dots, e_k\} \subset \mathbb{R}^n$ with mean $\mu_T$,
neutral baseline mean $\mu_0$, baseline covariance $\Sigma_0$ (regularized via Ledoit–Wolf
shrinkage), and deduplicated quantum centroids $\tilde{T} = \{c_1, \dots, c_m\}$ with covariance
matrix $C_{\tilde{T}}$ and spectrum $\lambda = (\lambda_1, \dots, \lambda_d)$, the semantic profile
$P_E(T) = (N(T), B(T), I(T))$ consists of three geometric coordinates:

1. **Novelty** (Section 4.1):
   $S_M(T) = \sqrt{(\mu_T - \mu_0)^\top \Sigma_0^{-1} (\mu_T - \mu_0)}$,
   $N(T) = \log(1 + S_M(T))$.
2. **Breadth** (Section 4.2):
   $D_{\mathrm{eff}}(M) = \exp(H(p))$ for the normalized eigenvalue spectrum
   $p_i = \lambda_i / \sum_j \lambda_j$, radial cosine spread
   $R(\tilde{T}) = \frac{1}{m} \sum_{j=1}^m (1 - \cos(c_j, \mu_{\tilde{T}}))$, and
   $B(T) = D_{\mathrm{eff}}(C_{\tilde{T}}) \cdot R(\tilde{T})$.
3. **Integration** (Section 4.3):
   $I_{1\text{-NN}}(T) = \frac{1}{m} \sum_{j=1}^m \max_{l \neq j} \cos(c_j, c_l)$ and
   $I_{2\text{-NN}}(T) = \frac{1}{m} \sum_{j=1}^m \mathrm{secondmax}_{l \neq j} \cos(c_j, c_l)$.

Includes cosine geometry on `EuclideanSpace ℝ (Fin n)`, Ledoit–Wolf shrinkage (`ledoitWolfCov`,
`ledoitWolfCov_posDef`), `mahalanobisShift`, `semanticNovelty`, `normalizedSpectrum`,
`spectralEntropy`, `effectiveRank`, genuine Hermitian `matrixEffectiveRank`, eigenvalue trace and
trace-square identities (`sum_eigenvalues_eq_trace`, `sum_sq_eigenvalues_eq_sum_sq_entries`),
the general trace-square KL bound (`log_dim_sub_spectralEntropy_eigenvalues_le`,
`dim_sub_matrixEffectiveRank_le`), permutation invariance (`spectralEntropy_comp_equiv`,
`effectiveRank_comp_equiv`, `matrixEffectiveRank_of_eigenvalues_equiv`), `radialCosineSpread`,
`semanticBreadth`, `cloudBreadth`, `firstNNIntegration`, `secondNNIntegration`, and the
three-coordinate profiles `SemanticProfileCoord`, `semanticProfile1NN`, `semanticProfile2NN`,
`cloudSemanticProfile1NN`, and `cloudSemanticProfile2NN`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_11222

/-! ### Cosine Similarity and Cosine Distance on Euclidean Embedding Spaces -/

/-- Cosine similarity $\cos(u, v) = \langle u, v \rangle / (\|u\| \, \|v\|)$ on
`EuclideanSpace ℝ (Fin n)`. When either vector vanishes, totalized division yields `0`. -/
def cosineSim {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ u v / (‖u‖ * ‖v‖)

/-- Definitional expansion of `cosineSim`. -/
theorem cosineSim_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineSim u v = inner ℝ u v / (‖u‖ * ‖v‖) := by rfl

/-- Cosine distance $1 - \cos(u, v)$ on `EuclideanSpace ℝ (Fin n)`. -/
def cosineDist {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - cosineSim u v

/-- Definitional expansion of `cosineDist`. -/
theorem cosineDist_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineDist u v = 1 - cosineSim u v := by rfl

/-- Cosine similarity is symmetric: $\cos(u, v) = \cos(v, u)$. -/
theorem cosineSim_comm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineSim u v = cosineSim v u := by
  rw [cosineSim_def, cosineSim_def, real_inner_comm v u, mul_comm ‖u‖ ‖v‖]

/-- Cosine distance is symmetric: $1 - \cos(u, v) = 1 - \cos(v, u)$. -/
theorem cosineDist_comm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineDist u v = cosineDist v u := by
  rw [cosineDist_def, cosineDist_def, cosineSim_comm]

@[simp, grind =]
theorem cosineSim_zero_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : cosineSim 0 v = 0 := by
  simp [cosineSim_def]

@[simp, grind =]
theorem cosineSim_zero_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : cosineSim u 0 = 0 := by
  simp [cosineSim_def]

@[simp, grind =]
theorem cosineDist_zero_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : cosineDist 0 v = 1 := by
  simp [cosineDist_def]

@[simp, grind =]
theorem cosineDist_zero_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : cosineDist u 0 = 1 := by
  simp [cosineDist_def]

/-- A nonzero vector has unit cosine similarity with itself: $\cos(u, u) = 1$. -/
theorem cosineSim_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    cosineSim u u = 1 := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [cosineSim_def, real_inner_self_eq_norm_mul_norm]
  exact div_self (mul_ne_zero hnorm hnorm)

/-- A nonzero vector has zero cosine distance from itself. -/
theorem cosineDist_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    cosineDist u u = 0 := by
  rw [cosineDist_def, cosineSim_self hu, sub_self]

/-- For unit-norm embeddings $\|u\| = \|v\| = 1$, cosine similarity equals the inner product. -/
theorem cosineSim_of_norm_eq_one {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : cosineSim u v = inner ℝ u v := by
  rw [cosineSim_def, hu, hv, mul_one, div_one]

/-- For unit-norm embeddings $\|u\| = \|v\| = 1$, cosine distance equals $1 - \langle u, v \rangle$.
-/
theorem cosineDist_of_norm_eq_one {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : cosineDist u v = 1 - inner ℝ u v := by
  rw [cosineDist_def, cosineSim_of_norm_eq_one hu hv]

/-- By the Cauchy–Schwarz inequality, $|\cos(u, v)| \le 1$ for all $u, v$. -/
theorem abs_cosineSim_le_one {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : |cosineSim u v| ≤ 1 := by
  rw [cosineSim_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  by_cases h : ‖u‖ * ‖v‖ = 0
  · rw [h, div_zero]; exact zero_le_one
  · have hpos : 0 < ‖u‖ * ‖v‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
    rw [div_le_one hpos]
    exact abs_real_inner_le_norm u v

/-- Cosine similarity is bounded above by $1$: $\cos(u, v) \le 1$. -/
theorem cosineSim_le_one {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : cosineSim u v ≤ 1 :=
  (abs_le.mp (abs_cosineSim_le_one u v)).2

/-- Cosine similarity is bounded below by $-1$: $-1 \le \cos(u, v)$. -/
theorem neg_one_le_cosineSim {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : -1 ≤ cosineSim u v :=
  (abs_le.mp (abs_cosineSim_le_one u v)).1

/-- Cosine distance is nonnegative: $0 \le 1 - \cos(u, v)$. -/
theorem cosineDist_nonneg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ cosineDist u v := by
  rw [cosineDist_def]; linarith [cosineSim_le_one u v]

/-- Cosine distance is at most $2$: $1 - \cos(u, v) \le 2$. -/
theorem cosineDist_le_two {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : cosineDist u v ≤ 2 := by
  rw [cosineDist_def]; linarith [neg_one_le_cosineSim u v]

/-- Cosine similarity is invariant under positive scalar rescaling in the left argument. -/
theorem cosineSim_smul_left {n : ℕ} {a : ℝ} (ha : 0 < a) (u v : EuclideanSpace ℝ (Fin n)) :
    cosineSim (a • u) v = cosineSim u v := by
  rw [cosineSim_def, cosineSim_def, inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, RCLike.conj_to_real, mul_assoc]
  exact mul_div_mul_left (inner ℝ u v) (‖u‖ * ‖v‖) ha.ne'

/-- Cosine similarity is invariant under positive scalar rescaling in the right argument. -/
theorem cosineSim_smul_right {n : ℕ} {a : ℝ} (ha : 0 < a) (u v : EuclideanSpace ℝ (Fin n)) :
    cosineSim u (a • v) = cosineSim u v := by
  rw [cosineSim_comm, cosineSim_smul_left ha, cosineSim_comm]

@[simp, grind =]
theorem cosineSim_neg_left {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineSim (-u) v = -cosineSim u v := by
  rw [cosineSim_def, cosineSim_def, inner_neg_left, norm_neg, neg_div]

@[simp, grind =]
theorem cosineSim_neg_right {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineSim u (-v) = -cosineSim u v := by
  rw [cosineSim_def, cosineSim_def, inner_neg_right, norm_neg, neg_div]

/-- A nonzero vector has cosine similarity $-1$ with its negation. -/
theorem cosineSim_neg_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    cosineSim u (-u) = -1 := by
  rw [cosineSim_neg_right, cosineSim_self hu]

/-- A nonzero vector has cosine distance $2$ from its negation. -/
theorem cosineDist_neg_self {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    cosineDist u (-u) = 2 := by
  rw [cosineDist_def, cosineSim_neg_self hu]; ring

/-! ### Section 4.1: Mahalanobis Displacement, Ledoit–Wolf Shrinkage, and Compressed Novelty -/

/-- Ledoit–Wolf linear shrinkage covariance estimator
$\Sigma_{\mathrm{LW}} = (1 - \alpha) \Sigma_0 + \alpha \nu I_n$ with shrinkage intensity $\alpha$
and target variance scale $\nu$. -/
def ledoitWolfCov {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (α ν : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - α) • S₀ + (α * ν) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `ledoitWolfCov`. -/
theorem ledoitWolfCov_def {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (α ν : ℝ) :
    ledoitWolfCov S₀ α ν = (1 - α) • S₀ + (α * ν) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp, grind =]
theorem ledoitWolfCov_zero_alpha {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ) :
    ledoitWolfCov S₀ 0 ν = S₀ := by
  simp [ledoitWolfCov_def]

@[simp, grind =]
theorem ledoitWolfCov_one_alpha {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ) :
    ledoitWolfCov S₀ 1 ν = ν • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [ledoitWolfCov_def]

/-- Ledoit–Wolf shrinkage preserves matrix symmetry. -/
theorem isSymm_ledoitWolfCov {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS : S₀.IsSymm)
    (α ν : ℝ) : (ledoitWolfCov S₀ α ν).IsSymm := by
  rw [ledoitWolfCov_def]
  exact (hS.smul (1 - α)).add (Matrix.isSymm_one.smul (α * ν))

/-- If the baseline covariance $\Sigma_0$ is positive semidefinite, then for any shrinkage
intensity $\alpha \in (0, 1]$ and target scale $\nu > 0$, the Ledoit–Wolf shrunk covariance is
strictly positive definite, ensuring conditioning for precision-matrix estimation. -/
theorem ledoitWolfCov_posDef {n : ℕ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {α ν : ℝ}
    {v : Fin n → ℝ} (hS : ∀ w : Fin n → ℝ, 0 ≤ dotProduct w (S₀.mulVec w))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 < ν) (hv : v ≠ 0) :
    0 < dotProduct v ((ledoitWolfCov S₀ α ν).mulVec v) := by
  have hv_exists : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  rcases hv_exists with ⟨i₀, hi₀⟩
  have hv_dot : 0 < dotProduct v v :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hmul :
      dotProduct v ((ledoitWolfCov S₀ α ν).mulVec v) =
        (1 - α) * dotProduct v (S₀.mulVec v) + (α * ν) * dotProduct v v := by
    simp [ledoitWolfCov_def, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hmul]
  linarith [mul_nonneg (sub_nonneg.mpr hα1) (hS v), mul_pos (mul_pos hα0 hν) hv_dot]

/-- Mahalanobis displacement $S_M(T) = \sqrt{(\mu_T - \mu_0)^\top P (\mu_T - \mu_0)}$ of the
document mean embedding $\mu$ from the neutral baseline mean $\mu_0$ with precision matrix $P$. -/
def mahalanobisShift {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (dotProduct (fun i ↦ (μ - μ₀) i) (P.mulVec (fun i ↦ (μ - μ₀) i)))

/-- Definitional expansion of `mahalanobisShift`. -/
theorem mahalanobisShift_def {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    mahalanobisShift μ μ₀ P =
      Real.sqrt (dotProduct (fun i ↦ (μ - μ₀) i) (P.mulVec (fun i ↦ (μ - μ₀) i))) := by rfl

/-- Logarithmically compressed novelty coordinate $N(T) = \log(1 + S_M(T))$ of the semantic
profile. -/
def semanticNovelty {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.log (1 + mahalanobisShift μ μ₀ P)

/-- Definitional expansion of `semanticNovelty`. -/
theorem semanticNovelty_def {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    semanticNovelty μ μ₀ P = Real.log (1 + mahalanobisShift μ μ₀ P) := by rfl

/-- The Mahalanobis displacement $S_M(T)$ is always nonnegative. -/
theorem mahalanobisShift_nonneg {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mahalanobisShift μ μ₀ P :=
  Real.sqrt_nonneg _

/-- The semantic novelty coordinate $N(T) = \log(1 + S_M(T))$ is always nonnegative. -/
theorem semanticNovelty_nonneg {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ semanticNovelty μ μ₀ P := by
  rw [semanticNovelty_def]
  exact Real.log_nonneg (by linarith [mahalanobisShift_nonneg μ μ₀ P])

@[simp, grind =]
theorem mahalanobisShift_self {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : mahalanobisShift μ μ P = 0 := by
  simp [mahalanobisShift_def]

@[simp, grind =]
theorem semanticNovelty_self {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : semanticNovelty μ μ P = 0 := by
  simp [semanticNovelty_def]

/-- Mahalanobis displacement is symmetric between $\mu$ and $\mu_0$. -/
theorem mahalanobisShift_comm {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : mahalanobisShift μ μ₀ P = mahalanobisShift μ₀ μ P := by
  rw [mahalanobisShift_def, mahalanobisShift_def]
  have hneg : (fun i ↦ (μ₀ - μ) i) = -(fun i ↦ (μ - μ₀) i) := by
    ext i; simp [sub_eq_neg_add, add_comm]
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Semantic novelty is symmetric between $\mu$ and $\mu_0$. -/
theorem semanticNovelty_comm {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : semanticNovelty μ μ₀ P = semanticNovelty μ₀ μ P := by
  rw [semanticNovelty_def, semanticNovelty_def, mahalanobisShift_comm]

/-- When the precision matrix is the identity $P = I_n$, Mahalanobis displacement reduces to the
Euclidean distance $\|\mu - \mu_0\|$. -/
theorem mahalanobisShift_one {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n)) :
    mahalanobisShift μ μ₀ (1 : Matrix (Fin n) (Fin n) ℝ) = ‖μ - μ₀‖ := by
  rw [mahalanobisShift_def, Matrix.one_mulVec, EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Logarithmic compression bounds novelty by the raw Mahalanobis displacement:
$N(T) = \log(1 + S_M(T)) \le S_M(T)$. -/
theorem semanticNovelty_le_mahalanobisShift {n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : semanticNovelty μ μ₀ P ≤ mahalanobisShift μ μ₀ P := by
  rw [semanticNovelty_def]
  have hpos : 0 < 1 + mahalanobisShift μ μ₀ P := by linarith [mahalanobisShift_nonneg μ μ₀ P]
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Semantic novelty is strictly monotone in the Mahalanobis displacement $S_M(T)$. -/
theorem semanticNovelty_strictMono_of_mahalanobisShift {n : ℕ}
    {μ₁ μ₂ μ₀ : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : mahalanobisShift μ₁ μ₀ P < mahalanobisShift μ₂ μ₀ P) :
    semanticNovelty μ₁ μ₀ P < semanticNovelty μ₂ μ₀ P := by
  rw [semanticNovelty_def, semanticNovelty_def]
  exact Real.log_lt_log (by linarith [mahalanobisShift_nonneg μ₁ μ₀ P]) (by linarith)

/-- Semantic novelty is monotone in the Mahalanobis displacement $S_M(T)$. -/
theorem semanticNovelty_mono_of_mahalanobisShift {n : ℕ}
    {μ₁ μ₂ μ₀ : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : mahalanobisShift μ₁ μ₀ P ≤ mahalanobisShift μ₂ μ₀ P) :
    semanticNovelty μ₁ μ₀ P ≤ semanticNovelty μ₂ μ₀ P := by
  rcases h.eq_or_lt with heq | hlt
  · rw [semanticNovelty_def, semanticNovelty_def, heq]
  · exact (semanticNovelty_strictMono_of_mahalanobisShift hlt).le

/-- Under a positive-definite precision matrix $P$, Mahalanobis displacement vanishes iff
$\mu = \mu_0$. -/
theorem mahalanobisShift_eq_zero_iff {n : ℕ} {μ μ₀ : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) :
    mahalanobisShift μ μ₀ P = 0 ↔ μ = μ₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mahalanobisShift_self μ₀ P⟩
  by_contra hne
  have hv : (fun i ↦ (μ - μ₀) i) ≠ 0 := fun hzero ↦ hne <| by
    ext i; simpa [sub_eq_zero] using congrFun hzero i
  rw [mahalanobisShift_def] at h
  linarith [Real.sqrt_pos.mpr (hP (fun i ↦ (μ - μ₀) i) hv)]

/-- Under a positive-definite precision matrix $P$, semantic novelty vanishes iff $\mu = \mu_0$. -/
theorem semanticNovelty_eq_zero_iff {n : ℕ} {μ μ₀ : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) :
    semanticNovelty μ μ₀ P = 0 ↔ μ = μ₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ semanticNovelty_self μ₀ P⟩
  rw [semanticNovelty_def, Real.log_eq_zero] at h
  have hnn := mahalanobisShift_nonneg μ μ₀ P
  exact (mahalanobisShift_eq_zero_iff hP).mp (by rcases h with h0 | h1 | hm1 <;> linarith)

/-! ### Section 4.2: Effective Rank, Matrix Spectrum Bounds, Radial Spread, and Breadth -/

/-- Normalized eigenvalue weight $p_i = \lambda_i / \sum_j \lambda_j$ of a covariance spectrum
$\lambda : \mathrm{Fin}\, d \to \mathbb{R}$. -/
def normalizedSpectrum {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) : ℝ :=
  lam i / ∑ j : Fin d, lam j

/-- Definitional expansion of `normalizedSpectrum`. -/
theorem normalizedSpectrum_def {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) :
    normalizedSpectrum lam i = lam i / ∑ j : Fin d, lam j := by rfl

/-- Shannon spectral entropy $H(p) = -\sum_{i=1}^d p_i \log p_i$ of the normalized covariance
spectrum $p_i = \lambda_i / \sum_j \lambda_j$. -/
def spectralEntropy {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, Real.negMulLog (normalizedSpectrum lam i)

/-- Definitional expansion of `spectralEntropy`. -/
theorem spectralEntropy_def {d : ℕ} (lam : Fin d → ℝ) :
    spectralEntropy lam = ∑ i : Fin d, Real.negMulLog (normalizedSpectrum lam i) := by rfl

/-- Roy–Vetterli effective rank $D_{\mathrm{eff}} = \exp(H(p))$ of a spectrum
$\lambda : \mathrm{Fin}\, d \to \mathbb{R}$, guarded to return `0` when $\sum_j \lambda_j \le 0$.
-/
def effectiveRank {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  if ∑ j : Fin d, lam j ≤ 0 then 0 else Real.exp (spectralEntropy lam)

/-- Definitional expansion of `effectiveRank`. -/
theorem effectiveRank_def {d : ℕ} (lam : Fin d → ℝ) :
    effectiveRank lam =
      if ∑ j : Fin d, lam j ≤ 0 then 0 else Real.exp (spectralEntropy lam) := by rfl

/-- For a spectrum with strictly positive trace $\sum_j \lambda_j > 0$, effective rank equals
$\exp(H(p))$. -/
theorem effectiveRank_of_sum_pos {d : ℕ} {lam : Fin d → ℝ} (h : 0 < ∑ j : Fin d, lam j) :
    effectiveRank lam = Real.exp (spectralEntropy lam) := by
  rw [effectiveRank_def, ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr h) hle)]

/-- When the total trace $\sum_j \lambda_j \le 0$ is nonpositive, the effective rank is `0`. -/
theorem effectiveRank_of_sum_nonpos {d : ℕ} {lam : Fin d → ℝ} (h : ∑ j : Fin d, lam j ≤ 0) :
    effectiveRank lam = 0 := by
  rw [effectiveRank_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]

@[simp, grind =]
theorem effectiveRank_zero {d : ℕ} : effectiveRank (0 : Fin d → ℝ) = 0 := by
  simp [effectiveRank_def]

/-- Nonnegative eigenvalues have nonnegative normalized spectral weights. -/
theorem normalizedSpectrum_nonneg {d : ℕ} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (i : Fin d) : 0 ≤ normalizedSpectrum lam i := by
  rw [normalizedSpectrum_def]
  exact div_nonneg (hnonneg i) (Finset.sum_nonneg fun j _ ↦ hnonneg j)

/-- Nonnegative eigenvalues have normalized spectral weights bounded above by $1$. -/
theorem normalizedSpectrum_le_one {d : ℕ} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (i : Fin d) : normalizedSpectrum lam i ≤ 1 := by
  rw [normalizedSpectrum_def]
  by_cases hsum : ∑ j : Fin d, lam j ≤ 0
  · have hzero : ∑ j : Fin d, lam j = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    rw [hzero, div_zero]; exact zero_le_one
  · push Not at hsum
    rw [div_le_one hsum]
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)

/-- When $\sum_j \lambda_j \neq 0$, the normalized spectral weights sum to $1$. -/
theorem sum_normalizedSpectrum {d : ℕ} {lam : Fin d → ℝ} (h : ∑ j : Fin d, lam j ≠ 0) :
    ∑ i : Fin d, normalizedSpectrum lam i = 1 := by
  simp only [normalizedSpectrum_def, ← Finset.sum_div]
  exact div_self h

/-- Normalized spectral weights are scale-invariant under positive scalar multiplication. -/
theorem normalizedSpectrum_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin d → ℝ) (i : Fin d) :
    normalizedSpectrum (fun j ↦ c * lam j) i = normalizedSpectrum lam i := by
  rw [normalizedSpectrum_def, normalizedSpectrum_def, ← Finset.mul_sum]
  exact mul_div_mul_left (lam i) (∑ j : Fin d, lam j) hc.ne'

/-- Spectral entropy is scale-invariant under positive scalar multiplication of the spectrum. -/
theorem spectralEntropy_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin d → ℝ) :
    spectralEntropy (fun j ↦ c * lam j) = spectralEntropy lam := by
  simp only [spectralEntropy_def, normalizedSpectrum_smul_pos hc]

/-- Effective rank is scale-invariant under positive scalar multiplication:
$D_{\mathrm{eff}}(c \lambda) = D_{\mathrm{eff}}(\lambda)$ for all $c > 0$. -/
theorem effectiveRank_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin d → ℝ) :
    effectiveRank (fun i ↦ c * lam i) = effectiveRank lam := by
  by_cases hsum : ∑ j : Fin d, lam j ≤ 0
  · have hcsum : ∑ j : Fin d, c * lam j ≤ 0 := by
      rw [← Finset.mul_sum]; exact mul_nonpos_of_nonneg_of_nonpos hc.le hsum
    rw [effectiveRank_of_sum_nonpos hcsum, effectiveRank_of_sum_nonpos hsum]
  · push Not at hsum
    have hcsum : 0 < ∑ j : Fin d, c * lam j := by
      rw [← Finset.mul_sum]; exact mul_pos hc hsum
    rw [effectiveRank_of_sum_pos hcsum, effectiveRank_of_sum_pos hsum,
      spectralEntropy_smul_pos hc]

/-- Spectral entropy is invariant under reindexing a spectrum by an equivalence. -/
theorem spectralEntropy_comp_equiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (lam : Fin d₂ → ℝ) :
    spectralEntropy (lam ∘ e) = spectralEntropy lam := by
  have hsum : ∑ j : Fin d₁, (lam ∘ e) j = ∑ j : Fin d₂, lam j := Equiv.sum_comp e lam
  have hnorm : ∀ i : Fin d₁, normalizedSpectrum (lam ∘ e) i = normalizedSpectrum lam (e i) := by
    intro i; rw [normalizedSpectrum_def, normalizedSpectrum_def, hsum, Function.comp_apply]
  rw [spectralEntropy_def, spectralEntropy_def]
  simp_rw [hnorm]
  exact Equiv.sum_comp e fun j ↦ Real.negMulLog (normalizedSpectrum lam j)

/-- Effective rank is invariant under reindexing a spectrum by an equivalence. -/
theorem effectiveRank_comp_equiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (lam : Fin d₂ → ℝ) :
    effectiveRank (lam ∘ e) = effectiveRank lam := by
  have hsum : ∑ j : Fin d₁, (lam ∘ e) j = ∑ j : Fin d₂, lam j := Equiv.sum_comp e lam
  rw [effectiveRank_def, effectiveRank_def, hsum, spectralEntropy_comp_equiv]

/-- For a nonnegative spectrum $\lambda \ge 0$, the spectral entropy $H(p)$ is nonnegative. -/
theorem spectralEntropy_nonneg {d : ℕ} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    0 ≤ spectralEntropy lam := by
  rw [spectralEntropy_def]
  exact Finset.sum_nonneg fun i _ ↦
    Real.negMulLog_nonneg (normalizedSpectrum_nonneg hnonneg i)
      (normalizedSpectrum_le_one hnonneg i)

/-- The effective rank $D_{\mathrm{eff}}(\lambda)$ is always nonnegative. -/
theorem effectiveRank_nonneg {d : ℕ} (lam : Fin d → ℝ) : 0 ≤ effectiveRank lam := by
  rw [effectiveRank_def]; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- Any nonnegative spectrum with positive trace has effective rank at least $1$. -/
theorem one_le_effectiveRank {d : ℕ} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ j : Fin d, lam j) : 1 ≤ effectiveRank lam := by
  rw [effectiveRank_of_sum_pos hpos, Real.one_le_exp_iff]
  exact spectralEntropy_nonneg hnonneg

/-- A rank-one spectrum concentrated at a single positive eigenvalue $\lambda_{i_0} > 0$ has
effective rank $D_{\mathrm{eff}}(\lambda) = 1$. -/
theorem effectiveRank_eq_one_of_single {d : ℕ} {lam : Fin d → ℝ} (i₀ : Fin d)
    (hi₀ : 0 < lam i₀) (hzero : ∀ i ≠ i₀, lam i = 0) : effectiveRank lam = 1 := by
  have hsum : ∑ j : Fin d, lam j = lam i₀ :=
    Finset.sum_eq_single i₀ (fun j _ hj ↦ hzero j hj)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀)))
  rw [effectiveRank_of_sum_pos (hsum.symm ▸ hi₀)]
  have hent : spectralEntropy lam = 0 := by
    rw [spectralEntropy_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; rw [normalizedSpectrum_def, hsum, div_self hi₀.ne', Real.negMulLog_one]
    · rw [normalizedSpectrum_def, hzero i hi, zero_div, Real.negMulLog_zero]
  rw [hent, Real.exp_zero]

/-- A uniform positive spectrum $\lambda_i = c > 0$ on $\mathrm{Fin}\, d$ ($d \ge 1$) achieves the
maximum effective rank $D_{\mathrm{eff}}(\lambda) = d$. -/
theorem effectiveRank_const_pos {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c) :
    effectiveRank (fun _ : Fin d ↦ c) = (d : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsum : ∑ _ : Fin d, c = (d : ℝ) * c := by simp
  rw [effectiveRank_of_sum_pos (hsum ▸ mul_pos hd_pos hc)]
  have hnorm : ∀ i : Fin d, normalizedSpectrum (fun _ : Fin d ↦ c) i = (d : ℝ)⁻¹ := fun i ↦ by
    rw [normalizedSpectrum_def, hsum, ← inv_mul_eq_div, mul_inv, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  have hent : spectralEntropy (fun _ : Fin d ↦ c) = Real.log (d : ℝ) := by
    simp only [spectralEntropy_def, hnorm, Real.negMulLog, Real.log_inv, neg_mul, mul_neg,
      neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
  rw [hent, Real.exp_log hd_pos]

/-- By Gibbs' / Klein's inequality, the spectral entropy of any nonnegative spectrum with positive
trace on $\mathrm{Fin}\, d$ is at most $\log d$. -/
theorem spectralEntropy_le_log_dim {d : ℕ} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ j : Fin d, lam j) : spectralEntropy lam ≤ Real.log (d : ℝ) := by
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hpos
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
  have hd_inv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hpt : ∀ i : Fin d,
      Real.negMulLog (normalizedSpectrum lam i) ≤
        normalizedSpectrum lam i * Real.log (d : ℝ) + (d : ℝ)⁻¹ - normalizedSpectrum lam i := by
    intro i
    have hklein :=
      Real.sub_le_mul_log_sub_mul_log (normalizedSpectrum_nonneg hnonneg i) hd_inv_pos.le
        (fun h ↦ False.elim (hd_inv_pos.ne' h))
    rw [Real.log_inv, mul_neg] at hklein
    rw [Real.negMulLog]; linarith
  calc spectralEntropy lam
      = ∑ i : Fin d, Real.negMulLog (normalizedSpectrum lam i) := rfl
    _ ≤ ∑ i : Fin d,
          (normalizedSpectrum lam i * Real.log (d : ℝ) + (d : ℝ)⁻¹ - normalizedSpectrum lam i) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i : Fin d, normalizedSpectrum lam i) * Real.log (d : ℝ) +
          (∑ _ : Fin d, (d : ℝ)⁻¹) - ∑ i : Fin d, normalizedSpectrum lam i := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = Real.log (d : ℝ) := by
        rw [sum_normalizedSpectrum hpos.ne', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne', one_mul, add_sub_cancel_right]

/-- The effective rank of any nonnegative spectrum with positive trace on $\mathrm{Fin}\, d$ is
bounded above by the ambient dimension $d$. -/
theorem effectiveRank_le_dim {d : ℕ} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ j : Fin d, lam j) : effectiveRank lam ≤ (d : ℝ) := by
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hpos
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
  rw [effectiveRank_of_sum_pos hpos, ← Real.exp_log hd_pos, Real.exp_le_exp]
  exact spectralEntropy_le_log_dim hnonneg hpos

/-- Roy–Vetterli effective rank $D_{\mathrm{eff}}(M) = \exp(H(p))$ of a real symmetric (Hermitian)
matrix $M$, evaluated directly on its genuine eigenvalue spectrum `hM.eigenvalues`. -/
def matrixEffectiveRank {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) : ℝ :=
  effectiveRank hM.eigenvalues

/-- Definitional expansion of `matrixEffectiveRank`. -/
theorem matrixEffectiveRank_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    matrixEffectiveRank M hM = effectiveRank hM.eigenvalues := by rfl

/-- The matrix effective rank $D_{\mathrm{eff}}(M)$ is always nonnegative. -/
theorem matrixEffectiveRank_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    0 ≤ matrixEffectiveRank M hM :=
  effectiveRank_nonneg hM.eigenvalues

/-- If the eigenvalues of a Hermitian matrix $M$ are a permutation of a known spectrum $\lambda$,
then `matrixEffectiveRank M hM = effectiveRank lam`. -/
theorem matrixEffectiveRank_of_eigenvalues_equiv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {lam : Fin d → ℝ} (e : Equiv.Perm (Fin d))
    (he : ∀ i, hM.eigenvalues i = lam (e i)) :
    matrixEffectiveRank M hM = effectiveRank lam := by
  have hfun : hM.eigenvalues = lam ∘ e := funext he
  rw [matrixEffectiveRank_def, hfun, effectiveRank_comp_equiv]

/-- The sum of eigenvalues of a real Hermitian matrix equals its trace. -/
theorem sum_eigenvalues_eq_trace {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    ∑ i : Fin d, hM.eigenvalues i = M.trace :=
  hM.trace_eq_sum_eigenvalues.symm

/-- The sum of squared eigenvalues of a real Hermitian matrix equals the squared Frobenius norm
$\sum_{i,j} M_{ij}^2$. -/
theorem sum_sq_eigenvalues_eq_sum_sq_entries {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) :
    ∑ i : Fin d, (hM.eigenvalues i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hM.eigenvalues
  have hspec : M = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hU_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hsq : M * M = U * (D * D) * star U := by
    calc M * M = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_eig : (M * M).trace = ∑ i : Fin d, (hM.eigenvalues i) ^ 2 := by
    rw [hsq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  have htr_ent : (M * M).trace = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : M j i = M i j := by
      have h := congrFun (congrFun hM.eq i) j
      simpa [Matrix.conjTranspose_apply] using h
    rw [hji]
  exact htr_eig.symm.trans htr_ent

/-- Any real positive semidefinite matrix with strictly positive trace has matrix effective rank
at least $1$. -/
theorem one_le_matrixEffectiveRank {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (htr : 0 < M.trace) : 1 ≤ matrixEffectiveRank M hM.1 := by
  rw [matrixEffectiveRank_def]
  exact one_le_effectiveRank (fun i ↦ hM.eigenvalues_nonneg i)
    (by rw [sum_eigenvalues_eq_trace]; exact htr)

/-- Any real positive semidefinite matrix with strictly positive trace has matrix effective rank
at most the ambient dimension $d$. -/
theorem matrixEffectiveRank_le_dim {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (htr : 0 < M.trace) : matrixEffectiveRank M hM.1 ≤ (d : ℝ) := by
  rw [matrixEffectiveRank_def]
  exact effectiveRank_le_dim (fun i ↦ hM.eigenvalues_nonneg i)
    (by rw [sum_eigenvalues_eq_trace]; exact htr)

/-- Trace-square KL bound on spectral entropy: for any real positive semidefinite matrix $M$ with
unit diagonal $M_{ii} = 1$,
$\log d - H(p) \le d^{-1} \sum_{i} \sum_{j \neq i} M_{ij}^2$. -/
theorem log_dim_sub_spectralEntropy_eigenvalues_le {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 1) :
    Real.log (d : ℝ) - spectralEntropy hM.1.eigenvalues ≤
      (d : ℝ)⁻¹ * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have htr : M.trace = (d : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hsum : ∑ i : Fin d, hM.1.eigenvalues i = (d : ℝ) :=
    (sum_eigenvalues_eq_trace hM.1).trans htr
  have hent_eq :
      spectralEntropy hM.1.eigenvalues =
        Real.log (d : ℝ) - (d : ℝ)⁻¹ * ∑ k : Fin d,
          hM.1.eigenvalues k * Real.log (hM.1.eigenvalues k) := by
    have hterm : ∀ k : Fin d,
        Real.negMulLog (normalizedSpectrum hM.1.eigenvalues k) =
          (hM.1.eigenvalues k / (d : ℝ)) * Real.log (d : ℝ) -
            (d : ℝ)⁻¹ * (hM.1.eigenvalues k * Real.log (hM.1.eigenvalues k)) := by
      intro k
      rw [normalizedSpectrum_def, hsum, Real.negMulLog]
      rcases eq_or_lt_of_le (hM.eigenvalues_nonneg k) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hd_pos.ne']
        ring
    rw [spectralEntropy_def]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum,
      div_self hd_pos.ne', one_mul, ← Finset.mul_sum]
  have hlog_le :
      ∑ k : Fin d, hM.1.eigenvalues k * Real.log (hM.1.eigenvalues k) ≤
        ∑ k : Fin d, ((hM.1.eigenvalues k) ^ 2 - hM.1.eigenvalues k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_lt_of_le (hM.eigenvalues_nonneg k) with h0 | hpos
    · simp [← h0]
    · have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      nlinarith
  have hoff :
      ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 =
        (d : ℝ) + ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
    have hsplit : ∀ i : Fin d,
        ∑ j : Fin d, (M i j) ^ 2 = 1 + ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, one_pow]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdiff :
      Real.log (d : ℝ) - spectralEntropy hM.1.eigenvalues =
        (d : ℝ)⁻¹ * ∑ k : Fin d, hM.1.eigenvalues k * Real.log (hM.1.eigenvalues k) := by
    linarith [hent_eq]
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd_pos.le)
  calc ∑ k : Fin d, hM.1.eigenvalues k * Real.log (hM.1.eigenvalues k)
      ≤ ∑ k : Fin d, ((hM.1.eigenvalues k) ^ 2 - hM.1.eigenvalues k) := hlog_le
    _ = (∑ k : Fin d, (hM.1.eigenvalues k) ^ 2) - ∑ k : Fin d, hM.1.eigenvalues k :=
        Finset.sum_sub_distrib _ _
    _ = ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
        rw [sum_sq_eigenvalues_eq_sum_sq_entries hM.1, hsum, hoff, add_sub_cancel_left]

/-- General trace-square KL bound on `matrixEffectiveRank`: for any real positive semidefinite
matrix $M$ with unit diagonal $M_{ii} = 1$,
$d - D_{\mathrm{eff}}(M) \le \sum_{i} \sum_{j \neq i} M_{ij}^2$. -/
theorem dim_sub_matrixEffectiveRank_le {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 1) :
    (d : ℝ) - matrixEffectiveRank M hM.1 ≤
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hsum : ∑ i : Fin d, hM.1.eigenvalues i = (d : ℝ) := by
    rw [sum_eigenvalues_eq_trace hM.1]; simp [Matrix.trace, Matrix.diag, hdiag]
  have hmer : matrixEffectiveRank M hM.1 = Real.exp (spectralEntropy hM.1.eigenvalues) := by
    rw [matrixEffectiveRank_def, effectiveRank_of_sum_pos (hsum.symm ▸ hd_pos)]
  set Δ : ℝ := Real.log (d : ℝ) - spectralEntropy hM.1.eigenvalues
  have hexp_eq : matrixEffectiveRank M hM.1 = (d : ℝ) * Real.exp (-Δ) := by
    rw [hmer, show spectralEntropy hM.1.eigenvalues = Real.log (d : ℝ) + (-Δ) by simp [Δ],
      Real.exp_add, Real.exp_log hd_pos]
  have h1 : 1 - Real.exp (-Δ) ≤ Δ := by linarith [Real.add_one_le_exp (-Δ)]
  have h2 : (d : ℝ) - matrixEffectiveRank M hM.1 ≤ (d : ℝ) * Δ := by
    rw [hexp_eq]
    have hmul := mul_le_mul_of_nonneg_left h1 hd_pos.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left
    (log_dim_sub_spectralEntropy_eigenvalues_le hM hdiag) hd_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at h3
  exact h2.trans h3

/-- Centroid mean $\mu_{\tilde{T}} = \frac{1}{m} \sum_{j=1}^m c_j$ of the deduplicated quantum
centroids $\tilde{T} = \{c_1, \dots, c_m\}$. -/
def centroidMean {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, c j

/-- Definitional expansion of `centroidMean`. -/
theorem centroidMean_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    centroidMean c = (m : ℝ)⁻¹ • ∑ j : Fin m, c j := by rfl

/-- `centroidMean` coincides with `embeddingMean`. -/
theorem centroidMean_eq_embeddingMean {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    centroidMean c = embeddingMean c := by
  rw [centroidMean_def, embeddingMean_def]

/-- Mean radial cosine distance
$R(\tilde{T}) = \frac{1}{m} \sum_{j=1}^m (1 - \cos(c_j, \mu_{\tilde{T}}))$ of the quantum
centroids from their centroid mean, taking the sub-quantum value `0` when $m \le 1$. -/
def radialCosineSpread {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if m ≤ 1 then 0 else (m : ℝ)⁻¹ * ∑ j : Fin m, cosineDist (c j) (centroidMean c)

/-- Definitional expansion of `radialCosineSpread`. -/
theorem radialCosineSpread_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    radialCosineSpread c =
      if m ≤ 1 then 0 else (m : ℝ)⁻¹ * ∑ j : Fin m, cosineDist (c j) (centroidMean c) := by rfl

/-- For $m > 1$ quantum centroids, `radialCosineSpread` expands to the average radial cosine
distance $\frac{1}{m} \sum_{j=1}^m (1 - \cos(c_j, \mu_{\tilde{T}}))$. -/
theorem radialCosineSpread_of_gt_one {m n : ℕ} (hm : 1 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    radialCosineSpread c =
      (m : ℝ)⁻¹ * ∑ j : Fin m, (1 - cosineSim (c j) (centroidMean c)) := by
  rw [radialCosineSpread_def, ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hm) hle)]
  rfl

@[simp, grind =]
theorem radialCosineSpread_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : radialCosineSpread c = 0 := by
  rw [radialCosineSpread_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hm)]

/-- Radial cosine spread is nonnegative: $0 \le R(\tilde{T})$. -/
theorem radialCosineSpread_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialCosineSpread c := by
  rw [radialCosineSpread_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun j _ ↦ cosineDist_nonneg (c j) (centroidMean c))

/-- Radial cosine spread is bounded above by $2$: $R(\tilde{T}) \le 2$. -/
theorem radialCosineSpread_le_two {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    radialCosineSpread c ≤ 2 := by
  rw [radialCosineSpread_def]; split_ifs with hm
  · norm_num
  · push Not at hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, cosineDist (c j) (centroidMean c)
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ cosineDist_le_two (c j) (centroidMean c))
            (inv_nonneg.mpr hm_pos.le)
      _ = 2 := by simp [inv_mul_cancel_left₀ hm_pos.ne']

/-- Semantic breadth coordinate $B(T) = D_{\mathrm{eff}}(\lambda) \cdot R(\tilde{T})$ for a given
spectrum $\lambda$ and quantum centroids $c$. -/
def semanticBreadth {d m n : ℕ} (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  effectiveRank lam * radialCosineSpread c

/-- Definitional expansion of `semanticBreadth`. -/
theorem semanticBreadth_def {d m n : ℕ} (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    semanticBreadth lam c = effectiveRank lam * radialCosineSpread c := by rfl

@[simp, grind =]
theorem semanticBreadth_subsingleton {d m n : ℕ} (hm : m ≤ 1) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : semanticBreadth lam c = 0 := by
  rw [semanticBreadth_def, radialCosineSpread_subsingleton hm, mul_zero]

/-- Semantic breadth is always nonnegative: $0 \le B(T)$. -/
theorem semanticBreadth_nonneg {d m n : ℕ} (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : 0 ≤ semanticBreadth lam c :=
  mul_nonneg (effectiveRank_nonneg lam) (radialCosineSpread_nonneg c)

/-- For a nonnegative spectrum with positive trace on $\mathrm{Fin}\, d$, semantic breadth is at
most $2 d$. -/
theorem semanticBreadth_le_two_mul_dim {d m n : ℕ} {lam : Fin d → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ j : Fin d, lam j)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : semanticBreadth lam c ≤ 2 * (d : ℝ) := by
  rw [semanticBreadth_def, mul_comm 2 (d : ℝ)]
  exact mul_le_mul (effectiveRank_le_dim hnonneg hpos) (radialCosineSpread_le_two c)
    (radialCosineSpread_nonneg c) (Nat.cast_nonneg d)

/-- End-to-end semantic breadth $B(\tilde{T}) = D_{\mathrm{eff}}(C_{\tilde{T}}) \cdot R(\tilde{T})$
computed directly from the empirical covariance matrix `embeddingCov c` of the deduplicated
centroids $c$. -/
def cloudBreadth {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixEffectiveRank (embeddingCov c) (isHermitian_embeddingCov c) * radialCosineSpread c

/-- Definitional expansion of `cloudBreadth`. -/
theorem cloudBreadth_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    cloudBreadth c =
      matrixEffectiveRank (embeddingCov c) (isHermitian_embeddingCov c) *
        radialCosineSpread c := by rfl

/-- End-to-end semantic breadth `cloudBreadth c` is always nonnegative. -/
theorem cloudBreadth_nonneg {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ cloudBreadth c :=
  mul_nonneg (matrixEffectiveRank_nonneg _ _) (radialCosineSpread_nonneg c)

@[simp, grind =]
theorem cloudBreadth_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : cloudBreadth c = 0 := by
  rw [cloudBreadth_def, radialCosineSpread_subsingleton hm, mul_zero]

/-! ### Section 4.3: 1-NN and 2-NN Integration and the Three-Coordinate Profile -/

/-- Nearest-neighbor (1-NN) cosine similarity $\max_{l \neq j} \cos(c_j, c_l)$ of quantum centroid
$c_j$ to all other centroids, conventionally `1` when $m \le 1$. -/
def firstNNCosine {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) : ℝ :=
  if h : (Finset.univ.erase j).Nonempty then
    (Finset.univ.erase j).sup' h (fun l ↦ cosineSim (c j) (c l))
  else
    1

/-- Definitional expansion of `firstNNCosine`. -/
theorem firstNNCosine_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    firstNNCosine c j =
      if h : (Finset.univ.erase j).Nonempty then
        (Finset.univ.erase j).sup' h (fun l ↦ cosineSim (c j) (c l))
      else
        1 := by rfl

/-- Second-nearest-neighbor (2-NN) cosine similarity
$\mathrm{secondmax}_{l \neq j} \cos(c_j, c_l)$ of quantum centroid $c_j$ to all other centroids,
falling back to `firstNNCosine c j` when $m \le 2$. -/
def secondNNCosine {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) : ℝ :=
  if h : (Finset.univ.erase j).offDiag.Nonempty then
    (Finset.univ.erase j).offDiag.sup' h
      (fun p ↦ min (cosineSim (c j) (c p.1)) (cosineSim (c j) (c p.2)))
  else
    firstNNCosine c j

/-- Definitional expansion of `secondNNCosine`. -/
theorem secondNNCosine_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    secondNNCosine c j =
      if h : (Finset.univ.erase j).offDiag.Nonempty then
        (Finset.univ.erase j).offDiag.sup' h
          (fun p ↦ min (cosineSim (c j) (c p.1)) (cosineSim (c j) (c p.2)))
      else
        firstNNCosine c j := by rfl

/-- At every centroid $c_j$, 2-NN cosine similarity is bounded above by 1-NN cosine similarity. -/
theorem secondNNCosine_le_firstNNCosine {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin m) : secondNNCosine c j ≤ firstNNCosine c j := by
  rw [secondNNCosine_def]; split_ifs with h
  · rcases h with ⟨p₀, hp₀⟩
    have hne : (Finset.univ.erase j).Nonempty := ⟨p₀.1, (Finset.mem_offDiag.mp hp₀).1⟩
    rw [firstNNCosine_def]; split_ifs
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    exact le_trans (min_le_left _ _)
      (Finset.le_sup' (fun l ↦ cosineSim (c j) (c l)) (Finset.mem_offDiag.mp hp).1)
  · exact le_rfl

/-- The 1-NN cosine similarity at each centroid is bounded above by $1$. -/
theorem firstNNCosine_le_one {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    firstNNCosine c j ≤ 1 := by
  rw [firstNNCosine_def]; split_ifs with h
  · exact Finset.sup'_le h _ fun l _ ↦ cosineSim_le_one (c j) (c l)
  · exact le_rfl

/-- The 1-NN cosine similarity at each centroid is bounded below by $-1$. -/
theorem neg_one_le_firstNNCosine {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    -1 ≤ firstNNCosine c j := by
  rw [firstNNCosine_def]; split_ifs with h
  · rcases h with ⟨l₀, hl₀⟩
    exact le_trans (neg_one_le_cosineSim (c j) (c l₀))
      (Finset.le_sup' (fun l ↦ cosineSim (c j) (c l)) hl₀)
  · norm_num

/-- The 2-NN cosine similarity at each centroid is bounded above by $1$. -/
theorem secondNNCosine_le_one {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    secondNNCosine c j ≤ 1 :=
  le_trans (secondNNCosine_le_firstNNCosine c j) (firstNNCosine_le_one c j)

/-- The 2-NN cosine similarity at each centroid is bounded below by $-1$. -/
theorem neg_one_le_secondNNCosine {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    -1 ≤ secondNNCosine c j := by
  rw [secondNNCosine_def]; split_ifs with h
  · rcases h with ⟨p₀, hp₀⟩
    exact le_trans (le_min (neg_one_le_cosineSim (c j) (c p₀.1))
      (neg_one_le_cosineSim (c j) (c p₀.2)))
      (Finset.le_sup' (fun p ↦ min (cosineSim (c j) (c p.1)) (cosineSim (c j) (c p.2))) hp₀)
  · exact neg_one_le_firstNNCosine c j

/-- 1-NN integration coordinate
$I_{1\text{-NN}}(T) = \frac{1}{m} \sum_{j=1}^m \max_{l \neq j} \cos(c_j, c_l)$, taking the
sub-quantum value `1` when $m \le 1$. -/
def firstNNIntegration {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if m ≤ 1 then 1 else (m : ℝ)⁻¹ * ∑ j : Fin m, firstNNCosine c j

/-- Definitional expansion of `firstNNIntegration`. -/
theorem firstNNIntegration_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    firstNNIntegration c =
      if m ≤ 1 then 1 else (m : ℝ)⁻¹ * ∑ j : Fin m, firstNNCosine c j := by rfl

/-- 2-NN integration coordinate
$I_{2\text{-NN}}(T) = \frac{1}{m} \sum_{j=1}^m \mathrm{secondmax}_{l \neq j} \cos(c_j, c_l)$,
taking the sub-quantum value `1` when $m \le 1$. -/
def secondNNIntegration {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if m ≤ 1 then 1 else (m : ℝ)⁻¹ * ∑ j : Fin m, secondNNCosine c j

/-- Definitional expansion of `secondNNIntegration`. -/
theorem secondNNIntegration_def {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    secondNNIntegration c =
      if m ≤ 1 then 1 else (m : ℝ)⁻¹ * ∑ j : Fin m, secondNNCosine c j := by rfl

@[simp, grind =]
theorem firstNNIntegration_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : firstNNIntegration c = 1 := by
  rw [firstNNIntegration_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hm)]

@[simp, grind =]
theorem secondNNIntegration_subsingleton {m n : ℕ} (hm : m ≤ 1)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : secondNNIntegration c = 1 := by
  rw [secondNNIntegration_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hm)]

/-- 2-NN integration is never larger than 1-NN integration:
$I_{2\text{-NN}}(T) \le I_{1\text{-NN}}(T)$. -/
theorem secondNNIntegration_le_firstNNIntegration {m n : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : secondNNIntegration c ≤ firstNNIntegration c := by
  rw [secondNNIntegration_def, firstNNIntegration_def]; split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ secondNNCosine_le_firstNNCosine c j)
      (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- 1-NN integration is bounded above by $1$. -/
theorem firstNNIntegration_le_one {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    firstNNIntegration c ≤ 1 := by
  rw [firstNNIntegration_def]; split_ifs with hm
  · exact le_rfl
  · push Not at hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, firstNNCosine c j
        ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ firstNNCosine_le_one c j)
            (inv_nonneg.mpr hm_pos.le)
      _ = 1 := by simp [hm_pos.ne']

/-- 1-NN integration is bounded below by $-1$. -/
theorem neg_one_le_firstNNIntegration {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    -1 ≤ firstNNIntegration c := by
  rw [firstNNIntegration_def]; split_ifs with hm
  · norm_num
  · push Not at hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    calc (-1 : ℝ) = (m : ℝ)⁻¹ * ∑ _ : Fin m, (-1 : ℝ) := by simp [inv_mul_cancel₀ hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, firstNNCosine c j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ neg_one_le_firstNNCosine c j)
            (inv_nonneg.mpr hm_pos.le)

/-- 2-NN integration is bounded above by $1$. -/
theorem secondNNIntegration_le_one {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    secondNNIntegration c ≤ 1 :=
  le_trans (secondNNIntegration_le_firstNNIntegration c) (firstNNIntegration_le_one c)

/-- 2-NN integration is bounded below by $-1$. -/
theorem neg_one_le_secondNNIntegration {m n : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    -1 ≤ secondNNIntegration c := by
  rw [secondNNIntegration_def]; split_ifs with hm
  · norm_num
  · push Not at hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    calc (-1 : ℝ) = (m : ℝ)⁻¹ * ∑ _ : Fin m, (-1 : ℝ) := by simp [inv_mul_cancel₀ hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, secondNNCosine c j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ neg_one_le_secondNNCosine c j)
            (inv_nonneg.mpr hm_pos.le)

/-- In the two-centroid regime, the 1-NN cosine at index `0` is $\cos(c_0, c_1)$. -/
theorem firstNNCosine_fin_two_zero {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    firstNNCosine c 0 = cosineSim (c 0) (c 1) := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hne : (Finset.univ.erase (0 : Fin 2)).Nonempty := ⟨1, by decide⟩
  rw [firstNNCosine_def]; split_ifs; simp_rw [herase]; rw [Finset.sup'_singleton]

/-- In the two-centroid regime, the 1-NN cosine at index `1` is $\cos(c_0, c_1)$. -/
theorem firstNNCosine_fin_two_one {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    firstNNCosine c 1 = cosineSim (c 0) (c 1) := by
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hne : (Finset.univ.erase (1 : Fin 2)).Nonempty := ⟨0, by decide⟩
  rw [firstNNCosine_def]; split_ifs; simp_rw [herase]; rw [Finset.sup'_singleton, cosineSim_comm]

/-- In the two-centroid regime, 1-NN integration equals $\cos(c_0, c_1)$. -/
theorem firstNNIntegration_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    firstNNIntegration c = cosineSim (c 0) (c 1) := by
  have hnot : ¬(2 ≤ 1) := by decide
  rw [firstNNIntegration_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
    Fin.sum_univ_two, firstNNCosine_fin_two_zero, firstNNCosine_fin_two_one]
  ring

/-- In the two-centroid regime, 2-NN integration coincides with 1-NN integration. -/
theorem secondNNIntegration_fin_two {n : ℕ} (c : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    secondNNIntegration c = cosineSim (c 0) (c 1) := by
  have hnot : ¬(2 ≤ 1) := by decide
  have h0 : ¬(Finset.univ.erase (0 : Fin 2)).offDiag.Nonempty := by decide
  have h1 : ¬(Finset.univ.erase (1 : Fin 2)).offDiag.Nonempty := by decide
  have hs0 : secondNNCosine c 0 = firstNNCosine c 0 := by rw [secondNNCosine_def]; split_ifs; rfl
  have hs1 : secondNNCosine c 1 = firstNNCosine c 1 := by rw [secondNNCosine_def]; split_ifs; rfl
  rw [secondNNIntegration_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
    Fin.sum_univ_two, hs0, hs1, firstNNCosine_fin_two_zero, firstNNCosine_fin_two_one]
  ring

private lemma sup'_pair {α : Type*} [DecidableEq α] {a b : α}
    (s : Finset α) (hs : s = {a, b}) (hne : s.Nonempty) (f : α → ℝ) :
    s.sup' hne f = max (f a) (f b) := by
  subst hs; rw [Finset.sup'_insert (Finset.singleton_nonempty b), Finset.sup'_singleton]

/-- On three quantum centroids, 1-NN cosine at index `0` is $\max(\cos(c_0, c_1), \cos(c_0, c_2))$.
-/
theorem firstNNCosine_fin_three_zero {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    firstNNCosine c 0 = max (cosineSim (c 0) (c 1)) (cosineSim (c 0) (c 2)) := by
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hne : (Finset.univ.erase (0 : Fin 3)).Nonempty := ⟨1, by decide⟩
  rw [firstNNCosine_def]; split_ifs; exact sup'_pair _ herase hne _

/-- On three quantum centroids, 1-NN cosine at index `1` is $\max(\cos(c_0, c_1), \cos(c_1, c_2))$.
-/
theorem firstNNCosine_fin_three_one {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    firstNNCosine c 1 = max (cosineSim (c 0) (c 1)) (cosineSim (c 1) (c 2)) := by
  have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have hne : (Finset.univ.erase (1 : Fin 3)).Nonempty := ⟨0, by decide⟩
  rw [firstNNCosine_def]; split_ifs
  rw [sup'_pair _ herase hne _, cosineSim_comm (c 1) (c 0)]

/-- On three quantum centroids, 1-NN cosine at index `2` is $\max(\cos(c_0, c_2), \cos(c_1, c_2))$.
-/
theorem firstNNCosine_fin_three_two {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    firstNNCosine c 2 = max (cosineSim (c 0) (c 2)) (cosineSim (c 1) (c 2)) := by
  have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have hne : (Finset.univ.erase (2 : Fin 3)).Nonempty := ⟨0, by decide⟩
  rw [firstNNCosine_def]; split_ifs
  rw [sup'_pair _ herase hne _, cosineSim_comm (c 2) (c 0), cosineSim_comm (c 2) (c 1)]

/-- On three quantum centroids, 2-NN cosine at index `0` is $\min(\cos(c_0, c_1), \cos(c_0, c_2))$.
-/
theorem secondNNCosine_fin_three_zero {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    secondNNCosine c 0 = min (cosineSim (c 0) (c 1)) (cosineSim (c 0) (c 2)) := by
  have hoff : (Finset.univ.erase (0 : Fin 3)).offDiag = {(1, 2), (2, 1)} := by decide
  have hne : (Finset.univ.erase (0 : Fin 3)).offDiag.Nonempty := ⟨(1, 2), by decide⟩
  rw [secondNNCosine_def]; split_ifs
  rw [sup'_pair _ hoff hne _, min_comm (cosineSim (c 0) (c 2)) (cosineSim (c 0) (c 1)), max_self]

/-- On three quantum centroids, 2-NN cosine at index `1` is $\min(\cos(c_0, c_1), \cos(c_1, c_2))$.
-/
theorem secondNNCosine_fin_three_one {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    secondNNCosine c 1 = min (cosineSim (c 0) (c 1)) (cosineSim (c 1) (c 2)) := by
  have hoff : (Finset.univ.erase (1 : Fin 3)).offDiag = {(0, 2), (2, 0)} := by decide
  have hne : (Finset.univ.erase (1 : Fin 3)).offDiag.Nonempty := ⟨(0, 2), by decide⟩
  rw [secondNNCosine_def]; split_ifs
  rw [sup'_pair _ hoff hne _, min_comm (cosineSim (c 1) (c 2)) (cosineSim (c 1) (c 0)),
    max_self, cosineSim_comm (c 1) (c 0)]

/-- On three quantum centroids, 2-NN cosine at index `2` is $\min(\cos(c_0, c_2), \cos(c_1, c_2))$.
-/
theorem secondNNCosine_fin_three_two {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    secondNNCosine c 2 = min (cosineSim (c 0) (c 2)) (cosineSim (c 1) (c 2)) := by
  have hoff : (Finset.univ.erase (2 : Fin 3)).offDiag = {(0, 1), (1, 0)} := by decide
  have hne : (Finset.univ.erase (2 : Fin 3)).offDiag.Nonempty := ⟨(0, 1), by decide⟩
  rw [secondNNCosine_def]; split_ifs
  rw [sup'_pair _ hoff hne _, min_comm (cosineSim (c 2) (c 1)) (cosineSim (c 2) (c 0)),
    max_self, cosineSim_comm (c 2) (c 0), cosineSim_comm (c 2) (c 1)]

/-- Explicit formula for 1-NN integration on three quantum centroids. -/
theorem firstNNIntegration_fin_three {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    firstNNIntegration c =
      (3 : ℝ)⁻¹ *
        (max (cosineSim (c 0) (c 1)) (cosineSim (c 0) (c 2)) +
          max (cosineSim (c 0) (c 1)) (cosineSim (c 1) (c 2)) +
          max (cosineSim (c 0) (c 2)) (cosineSim (c 1) (c 2))) := by
  have hnot : ¬(3 ≤ 1) := by decide
  rw [firstNNIntegration_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
    Fin.sum_univ_three, firstNNCosine_fin_three_zero, firstNNCosine_fin_three_one,
    firstNNCosine_fin_three_two]
  norm_num

/-- Explicit formula for 2-NN integration on three quantum centroids. -/
theorem secondNNIntegration_fin_three {n : ℕ} (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    secondNNIntegration c =
      (3 : ℝ)⁻¹ *
        (min (cosineSim (c 0) (c 1)) (cosineSim (c 0) (c 2)) +
          min (cosineSim (c 0) (c 1)) (cosineSim (c 1) (c 2)) +
          min (cosineSim (c 0) (c 2)) (cosineSim (c 1) (c 2))) := by
  have hnot : ¬(3 ≤ 1) := by decide
  rw [secondNNIntegration_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
    Fin.sum_univ_three, secondNNCosine_fin_three_zero, secondNNCosine_fin_three_one,
    secondNNCosine_fin_three_two]
  norm_num

/-- On three quantum centroids, the sum of 1-NN and 2-NN integration equals twice the mean pairwise
cosine similarity. -/
theorem firstNNIntegration_add_secondNNIntegration_fin_three {n : ℕ}
    (c : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    firstNNIntegration c + secondNNIntegration c =
      (2 / 3 : ℝ) *
        (cosineSim (c 0) (c 1) + cosineSim (c 0) (c 2) + cosineSim (c 1) (c 2)) := by
  rw [firstNNIntegration_fin_three, secondNNIntegration_fin_three]
  linarith [max_add_min (cosineSim (c 0) (c 1)) (cosineSim (c 0) (c 2)),
    max_add_min (cosineSim (c 0) (c 1)) (cosineSim (c 1) (c 2)),
    max_add_min (cosineSim (c 0) (c 2)) (cosineSim (c 1) (c 2))]

/-- The three-coordinate semantic profile $P_E(T) = (N, B, I)$ of a text within a representational
frame, capturing novelty $N$, breadth $B$, and integration $I$. -/
@[ext]
structure SemanticProfileCoord where
  /-- Novelty coordinate $N(T) = \log(1 + S_M(T))$ (displacement from generic discourse). -/
  novelty : ℝ
  /-- Breadth coordinate $B(T) = D_{\mathrm{eff}}(\tilde{T}) \cdot R(\tilde{T})$. -/
  breadth : ℝ
  /-- Integration coordinate $I(T)$ (connectedness among quantum centroids). -/
  integration : ℝ

/-- Construct the three-coordinate semantic profile $(N(T), B(T), I_{1\text{-NN}}(T))$ using 1-NN
integration and an explicit spectrum $\lambda$. -/
def semanticProfile1NN {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : SemanticProfileCoord where
  novelty := semanticNovelty μ μ₀ P
  breadth := semanticBreadth lam c
  integration := firstNNIntegration c

/-- Definitional expansion of `semanticProfile1NN`. -/
theorem semanticProfile1NN_def {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    semanticProfile1NN μ μ₀ P lam c =
      ⟨semanticNovelty μ μ₀ P, semanticBreadth lam c, firstNNIntegration c⟩ := by rfl

@[simp, grind =]
theorem semanticProfile1NN_novelty {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (semanticProfile1NN μ μ₀ P lam c).novelty = semanticNovelty μ μ₀ P := by rfl

@[simp, grind =]
theorem semanticProfile1NN_breadth {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (semanticProfile1NN μ μ₀ P lam c).breadth = semanticBreadth lam c := by rfl

@[simp, grind =]
theorem semanticProfile1NN_integration {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (semanticProfile1NN μ μ₀ P lam c).integration = firstNNIntegration c := by rfl

/-- Construct the three-coordinate semantic profile $(N(T), B(T), I_{2\text{-NN}}(T))$ using 2-NN
integration and an explicit spectrum $\lambda$. -/
def semanticProfile2NN {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) : SemanticProfileCoord where
  novelty := semanticNovelty μ μ₀ P
  breadth := semanticBreadth lam c
  integration := secondNNIntegration c

/-- Definitional expansion of `semanticProfile2NN`. -/
theorem semanticProfile2NN_def {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    semanticProfile2NN μ μ₀ P lam c =
      ⟨semanticNovelty μ μ₀ P, semanticBreadth lam c, secondNNIntegration c⟩ := by rfl

@[simp, grind =]
theorem semanticProfile2NN_novelty {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (semanticProfile2NN μ μ₀ P lam c).novelty = semanticNovelty μ μ₀ P := by rfl

@[simp, grind =]
theorem semanticProfile2NN_breadth {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (semanticProfile2NN μ μ₀ P lam c).breadth = semanticBreadth lam c := by rfl

@[simp, grind =]
theorem semanticProfile2NN_integration {d m n : ℕ} (μ μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin d → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    (semanticProfile2NN μ μ₀ P lam c).integration = secondNNIntegration c := by rfl

/-- End-to-end 1-NN semantic profile computed directly from a raw sentence-embedding cloud $X$ and
deduplicated quantum centroids $c$. -/
def cloudSemanticProfile1NN {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : SemanticProfileCoord where
  novelty := semanticNovelty (embeddingMean X) μ₀ P
  breadth := cloudBreadth c
  integration := firstNNIntegration c

/-- Definitional expansion of `cloudSemanticProfile1NN`. -/
theorem cloudSemanticProfile1NN_def {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    cloudSemanticProfile1NN X c μ₀ P =
      ⟨semanticNovelty (embeddingMean X) μ₀ P, cloudBreadth c, firstNNIntegration c⟩ := by rfl

@[simp, grind =]
theorem cloudSemanticProfile1NN_novelty {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (cloudSemanticProfile1NN X c μ₀ P).novelty = semanticNovelty (embeddingMean X) μ₀ P := by rfl

@[simp, grind =]
theorem cloudSemanticProfile1NN_breadth {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (cloudSemanticProfile1NN X c μ₀ P).breadth = cloudBreadth c := by rfl

@[simp, grind =]
theorem cloudSemanticProfile1NN_integration {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (cloudSemanticProfile1NN X c μ₀ P).integration = firstNNIntegration c := by rfl

/-- End-to-end 2-NN semantic profile computed directly from a raw sentence-embedding cloud $X$ and
deduplicated quantum centroids $c$. -/
def cloudSemanticProfile2NN {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : SemanticProfileCoord where
  novelty := semanticNovelty (embeddingMean X) μ₀ P
  breadth := cloudBreadth c
  integration := secondNNIntegration c

/-- Definitional expansion of `cloudSemanticProfile2NN`. -/
theorem cloudSemanticProfile2NN_def {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    cloudSemanticProfile2NN X c μ₀ P =
      ⟨semanticNovelty (embeddingMean X) μ₀ P, cloudBreadth c, secondNNIntegration c⟩ := by rfl

@[simp, grind =]
theorem cloudSemanticProfile2NN_novelty {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (cloudSemanticProfile2NN X c μ₀ P).novelty = semanticNovelty (embeddingMean X) μ₀ P := by rfl

@[simp, grind =]
theorem cloudSemanticProfile2NN_breadth {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (cloudSemanticProfile2NN X c μ₀ P).breadth = cloudBreadth c := by rfl

@[simp, grind =]
theorem cloudSemanticProfile2NN_integration {k m n : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin n))
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (μ₀ : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (cloudSemanticProfile2NN X c μ₀ P).integration = secondNNIntegration c := by rfl

end Papers.arxiv_2606_11222

end
