module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Gao, Gang Quan, Scott Piersall, Qian
   Lou, Dongdong Wang, Liqiang Wang, "GoldenRetriever: Non-Interactive Homomorphic Encrypted
   Retrieval for Privacy-Preserving RAG", arXiv:2607.29019, https://arxiv.org/abs/2607.29019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# GoldenRetriever: Core Mathematical Definitions

Core definitions for the GoldenRetriever non-interactive homomorphic encrypted retrieval framework
for privacy-preserving Retrieval-Augmented Generation (RAG), formalizing Sections 4 and 5.1 of
Yang Gao, Gang Quan, Scott Piersall, Qian Lou, Dongdong Wang, and Liqiang Wang,
*"GoldenRetriever: Non-Interactive Homomorphic Encrypted Retrieval for Privacy-Preserving RAG"*
(`arXiv:2607.29019`, `main.tex`).

## Main definitions

- `Papers.arxiv_2607_29019.cosineSimilarity`, `cosineScores`: cosine similarity and corpus
  similarity score vector `s ∈ ℝ^B` (Section 4.2, Eqs. (1)–(3)).
- `Papers.arxiv_2607_29019.thresholdMask`, `selectedDocs`, `retrievalRecall`: threshold-based
  binary selection mask `m_i = 1(s_i > τ)`, selected document set, and recall metric
  (Section 4.3, Eq. (4); Section 6.1).
- `Papers.arxiv_2607_29019.polarizationPoly`: the minimal degree-7 Hermite mask polarization
  polynomial `f(x) = 35 x^4 - 84 x^5 + 70 x^6 - 20 x^7` (Section 4.4, Eq. (14)).
- `Papers.arxiv_2607_29019.smoothstepPoly`: the general order-`r` Hermite polarization polynomial
  family of degree `2r - 1` (Section 4.4, lines 297–306).
- `Papers.arxiv_2607_29019.maskedColumn`, `maskedTokenMatrix`, `reconstructTokenMatrix`,
  `expectedMaskedTokenMatrix`: column-wise encrypted token masking and rounding reconstruction
  (Section 4.5, Eq. (19)).
- `Papers.arxiv_2607_29019.GoldenRetrieverCost`, `pairwiseRankingOps`: stage-by-stage operation
  counts of threshold-based retrieval versus pairwise top-`k` ranking (Section 5.1).
-/

public section

namespace Papers.arxiv_2607_29019

open Polynomial

/-! ### Section 4.2: Cosine Similarity and Score Vector -/

/-- Cosine similarity `⟨q, d⟩ / (‖q‖ · ‖d‖)` between two `D`-dimensional real embedding vectors
(`main.tex`, Section 4.2). -/
noncomputable def cosineSimilarity {D : ℕ} (q d : EuclideanSpace ℝ (Fin D)) : ℝ :=
  inner ℝ q d / (‖q‖ * ‖d‖)

/-- The corpus similarity score vector `s ∈ ℝ^B` given a query embedding `q` and a corpus of `B`
document embeddings `D_mat` (`main.tex`, Section 4.2, Eqs. (2)–(3)). -/
noncomputable def cosineScores {B D : ℕ} (q : EuclideanSpace ℝ (Fin D))
    (docs : Fin B → EuclideanSpace ℝ (Fin D)) : Fin B → ℝ :=
  fun i => cosineSimilarity q (docs i)

/-- Evaluation formula for `cosineSimilarity`. -/
theorem cosineSimilarity_eq {D : ℕ} (q d : EuclideanSpace ℝ (Fin D)) :
    cosineSimilarity q d = inner ℝ q d / (‖q‖ * ‖d‖) := by
  rfl

/-- Evaluation of `cosineScores` at document index `i`. -/
theorem cosineScores_apply {B D : ℕ} (q : EuclideanSpace ℝ (Fin D))
    (docs : Fin B → EuclideanSpace ℝ (Fin D)) (i : Fin B) :
    cosineScores q docs i = cosineSimilarity q (docs i) := by
  rfl

/-! ### Section 4.3: Threshold-Based Selection -/

/-- Ideal binary threshold selection mask `m_i = 1(s_i > τ)` (`main.tex`, Section 4.3, Eq. (4)). -/
noncomputable def thresholdMask {B : ℕ} (s : Fin B → ℝ) (τ : ℝ) : Fin B → ℝ :=
  fun i => by
    classical
    exact if τ < s i then 1 else 0

/-- The set of document indices whose similarity score strictly exceeds the threshold `τ`
(`main.tex`, Section 4.3). -/
noncomputable def selectedDocs {B : ℕ} (s : Fin B → ℝ) (τ : ℝ) : Finset (Fin B) := by
  classical
  exact Finset.univ.filter fun i => τ < s i

/-- Retrieval recall: fraction of relevant documents `relevant` included in the selected set
`selected` (`main.tex`, Section 6.1). -/
noncomputable def retrievalRecall {B : ℕ} (relevant selected : Finset (Fin B)) : ℝ :=
  ((relevant ∩ selected).card : ℝ) / (relevant.card : ℝ)

/-- `thresholdMask` evaluates to `1` when `s i > τ`. -/
theorem thresholdMask_of_gt {B : ℕ} (s : Fin B → ℝ) (τ : ℝ) {i : Fin B} (h : τ < s i) :
    thresholdMask s τ i = 1 := by
  classical
  simp [thresholdMask, h]

/-- `thresholdMask` evaluates to `0` when `s i ≤ τ`. -/
theorem thresholdMask_of_le {B : ℕ} (s : Fin B → ℝ) (τ : ℝ) {i : Fin B} (h : s i ≤ τ) :
    thresholdMask s τ i = 0 := by
  classical
  simp [thresholdMask, not_lt.mpr h]

/-- Membership characterization for `selectedDocs`. -/
@[simp]
theorem mem_selectedDocs {B : ℕ} (s : Fin B → ℝ) (τ : ℝ) (i : Fin B) :
    i ∈ selectedDocs s τ ↔ τ < s i := by
  classical
  simp [selectedDocs]

/-- Evaluation formula for `retrievalRecall`. -/
theorem retrievalRecall_eq {B : ℕ} (relevant selected : Finset (Fin B)) :
    retrievalRecall relevant selected =
      ((relevant ∩ selected).card : ℝ) / (relevant.card : ℝ) := by
  rfl

/-! ### Section 4.4: Mask Polarization Polynomials -/

/-- The minimal degree-7 Hermite mask polarization polynomial
`f(x) = 35 x^4 - 84 x^5 + 70 x^6 - 20 x^7` (`main.tex`, Section 4.4, Eq. (14)). -/
noncomputable def polarizationPoly : ℝ[X] :=
  C 35 * X ^ 4 - C 84 * X ^ 5 + C 70 * X ^ 6 - C 20 * X ^ 7

/-- Explicit formula for `polarizationPoly`. -/
theorem polarizationPoly_eq :
    polarizationPoly = C 35 * X ^ 4 - C 84 * X ^ 5 + C 70 * X ^ 6 - C 20 * X ^ 7 := by
  rfl

/-- Pointwise evaluation of `polarizationPoly`. -/
theorem eval_polarizationPoly (x : ℝ) :
    polarizationPoly.eval x = 35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7 := by
  simp [polarizationPoly]

/-- General order-`r` Hermite polarization polynomial `S_r(x)` of degree `2r - 1` satisfying
`S_r(0) = 0`, `S_r(1) = 1`, and vanishing derivatives of orders `1, …, r - 1` at `0` and `1`
(`main.tex`, Section 4.4, lines 297–306). -/
noncomputable def smoothstepPoly (r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc r (2 * r - 1),
    C ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * X ^ k * (1 - X) ^ (2 * r - 1 - k)

/-- Explicit Bernstein-sum formula for `smoothstepPoly`. -/
theorem smoothstepPoly_eq (r : ℕ) :
    smoothstepPoly r =
      ∑ k ∈ Finset.Icc r (2 * r - 1),
        C ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * X ^ k * (1 - X) ^ (2 * r - 1 - k) := by
  rfl

/-- Pointwise evaluation of `smoothstepPoly r`. -/
theorem eval_smoothstepPoly (r : ℕ) (x : ℝ) :
    (smoothstepPoly r).eval x =
      ∑ k ∈ Finset.Icc r (2 * r - 1),
        ((Nat.choose (2 * r - 1) k : ℕ) : ℝ) * x ^ k * (1 - x) ^ (2 * r - 1 - k) := by
  simp [smoothstepPoly, eval_finsetSum]

/-! ### Section 4.5: Secure Token Extraction and Reconstruction -/

/-- Column-wise masked token vector `x̃_j = m ⊙ X_{:, j}` (`main.tex`, Section 4.5, Eq. (19)). -/
def maskedColumn {B T : ℕ} (m : Fin B → ℝ) (tokens : Matrix (Fin B) (Fin T) ℤ) (j : Fin T) :
    Fin B → ℝ :=
  fun i => m i * (tokens i j : ℝ)

/-- Full-structure `B × T` masked token matrix assembling all masked columns
`{x̃_1, …, x̃_T}` (`main.tex`, Section 4.5). -/
def maskedTokenMatrix {B T : ℕ} (m : Fin B → ℝ) (tokens : Matrix (Fin B) (Fin T) ℤ) :
    Matrix (Fin B) (Fin T) ℝ :=
  Matrix.of fun i j => maskedColumn m tokens j i

/-- Integer token matrix recovered by rounding every decrypted entry of a real masked matrix
(`main.tex`, Section 4.5, Decryption and Reconstruction). -/
noncomputable def reconstructTokenMatrix {B T : ℕ} (masked : Matrix (Fin B) (Fin T) ℝ) :
    Matrix (Fin B) (Fin T) ℤ :=
  Matrix.of fun i j => round (masked i j)

/-- Ideal expected masked token matrix under threshold `τ`: selected rows (`s_i > τ`) preserve
their original integer token IDs while non-selected rows are masked to `0` (`main.tex`,
Sections 3 and 4.5). -/
noncomputable def expectedMaskedTokenMatrix {B T : ℕ} (s : Fin B → ℝ)
    (tokens : Matrix (Fin B) (Fin T) ℤ) (τ : ℝ) : Matrix (Fin B) (Fin T) ℤ :=
  Matrix.of fun i j => by
    classical
    exact if τ < s i then tokens i j else 0

/-- Entry evaluation of `maskedColumn`. -/
theorem maskedColumn_apply {B T : ℕ} (m : Fin B → ℝ) (tokens : Matrix (Fin B) (Fin T) ℤ)
    (j : Fin T) (i : Fin B) :
    maskedColumn m tokens j i = m i * (tokens i j : ℝ) := by
  rfl

/-- Entry evaluation of `maskedTokenMatrix`. -/
theorem maskedTokenMatrix_apply {B T : ℕ} (m : Fin B → ℝ) (tokens : Matrix (Fin B) (Fin T) ℤ)
    (i : Fin B) (j : Fin T) :
    maskedTokenMatrix m tokens i j = m i * (tokens i j : ℝ) := by
  rfl

/-- Entry evaluation of `reconstructTokenMatrix`. -/
theorem reconstructTokenMatrix_apply {B T : ℕ} (masked : Matrix (Fin B) (Fin T) ℝ)
    (i : Fin B) (j : Fin T) :
    reconstructTokenMatrix masked i j = round (masked i j) := by
  rfl

/-- Entry evaluation of `expectedMaskedTokenMatrix` for a selected document (`s i > τ`). -/
theorem expectedMaskedTokenMatrix_of_gt {B T : ℕ} (s : Fin B → ℝ)
    (tokens : Matrix (Fin B) (Fin T) ℤ) (τ : ℝ) {i : Fin B} (j : Fin T) (h : τ < s i) :
    expectedMaskedTokenMatrix s tokens τ i j = tokens i j := by
  classical
  simp [expectedMaskedTokenMatrix, h]

/-- Entry evaluation of `expectedMaskedTokenMatrix` for a non-selected document (`s i ≤ τ`). -/
theorem expectedMaskedTokenMatrix_of_le {B T : ℕ} (s : Fin B → ℝ)
    (tokens : Matrix (Fin B) (Fin T) ℤ) (τ : ℝ) {i : Fin B} (j : Fin T) (h : s i ≤ τ) :
    expectedMaskedTokenMatrix s tokens τ i j = 0 := by
  classical
  simp [expectedMaskedTokenMatrix, not_lt.mpr h]

/-! ### Section 5.1: Operation Count Parameters -/

/-- Stage-by-stage homomorphic operation cost model for GoldenRetriever (`main.tex`,
Section 5.1): `cInd` homomorphic operations per document for threshold selection and `cPol`
homomorphic operations per document for fixed-degree mask polarization. -/
@[ext]
structure GoldenRetrieverCost where
  /-- Fixed per-document operation count of the homomorphic threshold indicator evaluation. -/
  cInd : ℕ
  /-- Fixed per-document operation count of the fixed-degree mask polarization polynomial. -/
  cPol : ℕ

/-- Homomorphic operations for encrypted cosine similarity over `B` documents of dimension `D`:
`B * D` ciphertext–plaintext multiplications plus `B * (D - 1)` additions (`main.tex`,
Section 5.1). -/
def similarityOps (B D : ℕ) : ℕ :=
  B * D + B * (D - 1)

/-- Homomorphic operations for pointwise threshold selection over `B` documents (`main.tex`,
Section 5.1). -/
def thresholdOps (cost : GoldenRetrieverCost) (B : ℕ) : ℕ :=
  cost.cInd * B

/-- Homomorphic operations for pointwise mask polarization over `B` documents (`main.tex`,
Section 5.1). -/
def polarizationOps (cost : GoldenRetrieverCost) (B : ℕ) : ℕ :=
  cost.cPol * B

/-- Homomorphic operations for column-wise masked token extraction over a `B × T` token matrix:
`B * T` ciphertext–plaintext multiplications (`main.tex`, Section 5.1). -/
def extractionOps (B T : ℕ) : ℕ :=
  B * T

/-- Total homomorphic operation count of GoldenRetriever across all four stages (`main.tex`,
Section 5.1). -/
def totalOps (cost : GoldenRetrieverCost) (B D T : ℕ) : ℕ :=
  similarityOps B D + thresholdOps cost B + polarizationOps cost B + extractionOps B T

/-- Number of unordered pairwise comparisons `C(B, 2)` required by pairwise ranking-based
encrypted top-`k` selection over `B` documents (`main.tex`, Sections 1 and 5.1). -/
def pairwiseRankingOps (B : ℕ) : ℕ :=
  Nat.choose B 2

/-- Evaluation formula for `similarityOps`. -/
theorem similarityOps_eq (B D : ℕ) : similarityOps B D = B * D + B * (D - 1) := by
  rfl

/-- Evaluation formula for `thresholdOps`. -/
theorem thresholdOps_eq (cost : GoldenRetrieverCost) (B : ℕ) :
    thresholdOps cost B = cost.cInd * B := by
  rfl

/-- Evaluation formula for `polarizationOps`. -/
theorem polarizationOps_eq (cost : GoldenRetrieverCost) (B : ℕ) :
    polarizationOps cost B = cost.cPol * B := by
  rfl

/-- Evaluation formula for `extractionOps`. -/
theorem extractionOps_eq (B T : ℕ) : extractionOps B T = B * T := by
  rfl

/-- Decomposition of `totalOps` into its four pipeline stages. -/
theorem totalOps_eq (cost : GoldenRetrieverCost) (B D T : ℕ) :
    totalOps cost B D T =
      similarityOps B D + thresholdOps cost B + polarizationOps cost B + extractionOps B T := by
  rfl

/-- Evaluation formula for `pairwiseRankingOps`. -/
theorem pairwiseRankingOps_eq (B : ℕ) : pairwiseRankingOps B = Nat.choose B 2 := by
  rfl

end Papers.arxiv_2607_29019
