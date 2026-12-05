module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.StochasticSequences
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.QuantizerMoments

/-!
# Consensus Error Matrices, Lyapunov Functionals, and Algebraic Identities

Formalizes the compact consensus-error matrices, projection matrices, eigenvector-tracker diagonal
matrices, weighted-average update identities `(6)`, Euclidean-to-Lyapunov norm comparisons,
Lyapunov quadratic forms, and one-step matrix recursions for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `psiConsensusMat`, `thetaConsensusMat`, `psiLyapError`, `thetaLyapError`: consensus error
  matrices and Lyapunov weighted-norm functionals.
- `matrixOfRows`, `quantNoiseMat`, `gradMat`, `projRightPerron`, `projLeftPerron`,
  `trackerInvDiag`, `perronInvDiag`, `trackerErrDiag`, `matLyapSq`, `noiseCoeff`: matrix
  building blocks for Steps I–II.
- `agentAvgPsi_succ`, `agentAvgTheta_succ`: weighted-average state update identities `(6)`.
- `sum_psi_sub_sq_le_delta2C_sq_mul_psiLyapError`,
  `sum_theta_sub_sq_le_delta2R_sq_mul_thetaLyapError`,
  `psiLyapError_le_deltaC2_sq_mul_sum_sq`, `thetaLyapError_le_deltaR2_sq_mul_sum_sq`:
  Euclidean-to-Lyapunov norm comparisons.
- `psiConsensusMat_succ_eq`, `thetaConsensusMat_succ_eq`, `trackerInvDiag_eq_add`: exact matrix
  consensus error recursions and tracker inverse decomposition.

## Source correspondence

- `...tex`: Section 3.1 Eqs. `(5)`–`(8)` (`vector_form`,
  `average_state_1`), Appendix Steps I–II.
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal
open scoped Matrix.Norms.L2Operator

noncomputable section

section ConsensusMatricesAndErrors

variable {m d : ℕ}

/-- Matrix in $\mathbb{R}^{m \times d}$ formed by stacking `m` vectors in $\mathbb{R}^d$ as rows. -/
def matrixOfRows (v : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i ℓ ↦ (v i).ofLp ℓ

lemma matrixOfRows_def (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    matrixOfRows v = Matrix.of fun i ℓ ↦ (v i).ofLp ℓ := by rfl

@[simp]
lemma matrixOfRows_apply (v : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ℓ : Fin d) :
    matrixOfRows v i ℓ = (v i).ofLp ℓ := by rfl

/-- Quantization noise matrix with rows $\sum_{j \ne i} B_{ij} (q_j - y_j)$. -/
def quantNoiseMat (B : Matrix (Fin m) (Fin m) ℝ)
    (q y : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  matrixOfRows fun i ↦ ∑ j ∈ Finset.univ.erase i, B i j • (q j - y j)

lemma quantNoiseMat_def (B : Matrix (Fin m) (Fin m) ℝ)
    (q y : Fin m → EuclideanSpace ℝ (Fin d)) :
    quantNoiseMat B q y =
      matrixOfRows fun i ↦ ∑ j ∈ Finset.univ.erase i, B i j • (q j - y j) := by rfl

@[simp]
lemma quantNoiseMat_apply (B : Matrix (Fin m) (Fin m) ℝ)
    (q y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ℓ : Fin d) :
    quantNoiseMat B q y i ℓ =
      ∑ j ∈ Finset.univ.erase i, B i j * (q j - y j).ofLp ℓ := by
  simp [quantNoiseMat_def, matrixOfRows_apply, WithLp.ofLp_sum]

/-- Stacked empirical gradient matrix $g_t \in \mathbb{R}^{m \times d}$ at step `t`. -/
def gradMat {Data : Type*}
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ :=
  matrixOfRows fun i ↦ onlineLocalGrad gradL x i t (θ i)

lemma gradMat_def {Data : Type*}
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    gradMat gradL x t θ = matrixOfRows fun i ↦ onlineLocalGrad gradL x i t (θ i) := by rfl

@[simp]
lemma gradMat_apply {Data : Type*}
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (ℓ : Fin d) :
    gradMat gradL x t θ i ℓ = (onlineLocalGrad gradL x i t (θ i)).ofLp ℓ := by rfl

/-- Right-Perron consensus projection $\Pi_v = I - \frac{v \mathbf{1}^\top}{m}$. -/
def projRightPerron (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  1 - Matrix.vecMulVec (rightPerronVec R C hRC) (fun _ ↦ (m : ℝ)⁻¹)

lemma projRightPerron_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    projRightPerron R C hRC =
      1 - Matrix.vecMulVec (rightPerronVec R C hRC) (fun _ ↦ (m : ℝ)⁻¹) := by rfl

@[simp]
lemma projRightPerron_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (i j : Fin m) :
    projRightPerron R C hRC i j =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j - rightPerronVec R C hRC i * (m : ℝ)⁻¹ := by
  simp [projRightPerron_def, Matrix.vecMulVec_apply]

/-- Left-Perron consensus projection $\Pi_u = I - \frac{\mathbf{1} u^\top}{m}$. -/
def projLeftPerron (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  1 - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • leftPerronVec R C hRC)

lemma projLeftPerron_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    projLeftPerron R C hRC =
      1 - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • leftPerronVec R C hRC) := by rfl

@[simp]
lemma projLeftPerron_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (i j : Fin m) :
    projLeftPerron R C hRC i j =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j - (m : ℝ)⁻¹ * leftPerronVec R C hRC j := by
  simp [projLeftPerron_def, Matrix.vecMulVec_apply]

/-- Inverse diagonal eigenvector-tracker matrix $\tilde{z}_{t,m}^{-1}$. -/
def trackerInvDiag (R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ ((m : ℝ) * eigenvectorTracker R t i i)⁻¹

lemma trackerInvDiag_def (R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) :
    trackerInvDiag R t =
      Matrix.diagonal fun i ↦ ((m : ℝ) * eigenvectorTracker R t i i)⁻¹ := by rfl

@[simp]
lemma trackerInvDiag_apply (R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) (i j : Fin m) :
    trackerInvDiag R t i j =
      if i = j then ((m : ℝ) * eigenvectorTracker R t i i)⁻¹ else 0 := by
  simp [trackerInvDiag_def, Matrix.diagonal_apply]

/-- Inverse diagonal asymptotic Perron-eigenvector matrix
$\tilde{U}^{-1} = \mathrm{diag}(u)^{-1}$. -/
def perronInvDiag (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ (leftPerronVec R C hRC i)⁻¹

lemma perronInvDiag_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    perronInvDiag R C hRC = Matrix.diagonal fun i ↦ (leftPerronVec R C hRC i)⁻¹ := by rfl

@[simp]
lemma perronInvDiag_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (i j : Fin m) :
    perronInvDiag R C hRC i j =
      if i = j then (leftPerronVec R C hRC i)⁻¹ else 0 := by
  simp [perronInvDiag_def, Matrix.diagonal_apply]

/-- Diagonal eigenvector-tracker discrepancy matrix
$\tilde{z}_{t,m}^{-1} - \tilde{U}^{-1}$. -/
def trackerErrDiag (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦
    ((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹

lemma trackerErrDiag_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) :
    trackerErrDiag R C hRC t =
      Matrix.diagonal fun i ↦
        ((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹ := by rfl

@[simp]
lemma trackerErrDiag_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) (i j : Fin m) :
    trackerErrDiag R C hRC t i j =
      if i = j then ((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹
      else 0 := by
  simp [trackerErrDiag_def, Matrix.diagonal_apply]

/-- Decomposition
$\tilde{z}_{t,m}^{-1} = \tilde{U}^{-1} + (\tilde{z}_{t,m}^{-1} - \tilde{U}^{-1})$. -/
lemma trackerInvDiag_eq_add (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) :
    trackerInvDiag R t = perronInvDiag R C hRC + trackerErrDiag R C hRC t := by
  ext i j
  simp only [trackerInvDiag_apply, Matrix.add_apply, perronInvDiag_apply, trackerErrDiag_apply]
  split_ifs <;> ring

/-- Effective linear-combination coefficient of agent `j`'s quantization noise in row `i` of
`A * quantNoiseMat B q y`. -/
def noiseCoeff (A B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, A i k * B k j

lemma noiseCoeff_def (A B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    noiseCoeff A B i j = ∑ k ∈ Finset.univ.erase j, A i k * B k j := by rfl

@[simp]
lemma noiseCoeff_apply (A B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    noiseCoeff A B i j = ∑ k ∈ Finset.univ.erase j, A i k * B k j := by rfl

/-- Squared columnwise $M$-weighted Lyapunov norm of a matrix $W \in \mathbb{R}^{m \times d}$. -/
def matLyapSq (M : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W ^ 2

lemma matLyapSq_def (M : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M W =
      matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W ^ 2 := by rfl

@[simp]
lemma matLyapSq_apply (M : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M W =
      matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W ^ 2 := by rfl

lemma matLyapSq_of_posSemidef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M W =
      ∑ ℓ : Fin d, ∑ i : Fin m, ∑ r : Fin m, W i ℓ * (M i r * W r ℓ) := by
  simp only [matLyapSq_apply, matrixVecNorm_sq, Matrix.weightedNorm_sq_of_posSemidef hM]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Consensus error matrix $\psi - v \bar{\psi}^\top \in \mathbb{R}^{m \times d}$ for the
gradient-tracking variables. -/
def psiConsensusMat (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i ℓ ↦ (ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ).ofLp ℓ

lemma psiConsensusMat_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    psiConsensusMat R C hRC ψ =
      Matrix.of fun i ℓ ↦ (ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ).ofLp ℓ := by rfl

@[simp]
lemma psiConsensusMat_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (ℓ : Fin d) :
    psiConsensusMat R C hRC ψ i ℓ =
      (ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ).ofLp ℓ := by rfl

/-- Consensus error matrix $\theta - \mathbf{1} \bar{\theta}^\top \in \mathbb{R}^{m \times d}$
for the primal decision variables. -/
def thetaConsensusMat (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i ℓ ↦ (θ i - agentAvgTheta u θ).ofLp ℓ

lemma thetaConsensusMat_def (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    thetaConsensusMat u θ =
      Matrix.of fun i ℓ ↦ (θ i - agentAvgTheta u θ).ofLp ℓ := by rfl

@[simp]
lemma thetaConsensusMat_apply (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (ℓ : Fin d) :
    thetaConsensusMat u θ i ℓ = (θ i - agentAvgTheta u θ).ofLp ℓ := by rfl

/-- Squared $C$-Lyapunov consensus error $\|\psi - \mathrm{diag}(\mathbf{v})\bar{\psi}\|_C^2$. -/
def psiLyapError (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapC R C hRC) (WithLp.toLp 2 v))
    (psiConsensusMat R C hRC ψ) ^ 2

lemma psiLyapError_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    psiLyapError R C hRC ψ =
      matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapC R C hRC) (WithLp.toLp 2 v))
        (psiConsensusMat R C hRC ψ) ^ 2 := by rfl

@[simp]
lemma psiLyapError_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    psiLyapError R C hRC ψ =
      matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapC R C hRC) (WithLp.toLp 2 v))
        (psiConsensusMat R C hRC ψ) ^ 2 := by rfl

lemma psiLyapError_nonneg (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ psiLyapError R C hRC ψ :=
  sq_nonneg _

lemma psiLyapError_eq_matLyapSq (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    psiLyapError R C hRC ψ = matLyapSq (lyapC R C hRC) (psiConsensusMat R C hRC ψ) := by
  rw [psiLyapError_def, matLyapSq_def]

/-- Squared $R$-Lyapunov consensus error $\|\theta - \bar{\theta}\|_R^2$. -/
def thetaLyapError (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (u : Fin m → ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapR R C hRC) (WithLp.toLp 2 v))
    (thetaConsensusMat u θ) ^ 2

lemma thetaLyapError_def (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (u : Fin m → ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    thetaLyapError R C hRC u θ =
      matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapR R C hRC) (WithLp.toLp 2 v))
        (thetaConsensusMat u θ) ^ 2 := by rfl

@[simp]
lemma thetaLyapError_apply (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (u : Fin m → ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    thetaLyapError R C hRC u θ =
      matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapR R C hRC) (WithLp.toLp 2 v))
        (thetaConsensusMat u θ) ^ 2 := by rfl

lemma thetaLyapError_nonneg (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (u : Fin m → ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    0 ≤ thetaLyapError R C hRC u θ :=
  sq_nonneg _

lemma thetaLyapError_eq_matLyapSq (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (u : Fin m → ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    thetaLyapError R C hRC u θ = matLyapSq (lyapR R C hRC) (thetaConsensusMat u θ) := by
  rw [thetaLyapError_def, matLyapSq_def]

end ConsensusMatricesAndErrors

section AveragesAndNormComparisons

variable {m d : ℕ}

private lemma sum_erase_smul_add_noise {m d : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (y q : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (1 + B i i) • y i + ∑ j ∈ Finset.univ.erase i, B i j • q j =
      (∑ j : Fin m, (1 + B) i j • y j) +
        ∑ j ∈ Finset.univ.erase i, B i j • (q j - y j) := by
  have hsplit : ∑ j ∈ Finset.univ.erase i, B i j • q j =
      (∑ j ∈ Finset.univ.erase i, B i j • y j) +
        ∑ j ∈ Finset.univ.erase i, B i j • (q j - y j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
  have hfull : ∑ j : Fin m, (1 + B) i j • y j =
      (1 + B i i) • y i + ∑ j ∈ Finset.univ.erase i, B i j • y j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (1 + B) i j • y j) (Finset.mem_univ i)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  rw [hsplit, hfull]; abel

private lemma psi_succ_eq_full {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) (i : Fin m) :
    ψ (t + 1) i =
      (∑ j : Fin m, (1 + C) i j • ψ t j) +
        ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j - ψ t j) +
        algoStepSize lam0 nu t • onlineLocalGrad gradL x i t (θ t i) := by
  rw [(isAlgoTrajectory_iff.mp hTraj t i).1, sum_erase_smul_add_noise]

private lemma theta_succ_eq_full {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) (i : Fin m) :
    θ (t + 1) i =
      (∑ j : Fin m, (1 + R) i j • θ t j) +
        ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j - θ t j) -
        ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i) := by
  rw [(isAlgoTrajectory_iff.mp hTraj t i).2, sum_erase_smul_add_noise]

/-- **Average gradient-tracker update `(6)`**:
$\bar{\psi}_{t+1} = \bar{\psi}_t + \bar{\xi}_{t,C} + \lambda_t \bar{g}_t$. -/
theorem agentAvgPsi_succ {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C)
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) :
    agentAvgPsi (ψ (t + 1)) =
      agentAvgPsi (ψ t) +
        ((1 / (m : ℝ)) : ℝ) •
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j - ψ t j) +
        algoStepSize lam0 nu t •
          (((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, onlineLocalGrad gradL x i t (θ t i)) := by
  have hcol_sum : ∀ j : Fin m, ∑ i : Fin m, C i j = 0 :=
    (hasSpanningTreeWeights_iff.mp hRC).2.2.2.2.2.1
  have hrow_eq : ∀ i : Fin m,
      ψ (t + 1) i =
        (ψ t i + ∑ j : Fin m, C i j • ψ t j) +
          ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j - ψ t j) +
          algoStepSize lam0 nu t • onlineLocalGrad gradL x i t (θ t i) := by
    intro i
    rw [psi_succ_eq_full hTraj t i]
    have h1C : ∑ j : Fin m, (1 + C) i j • ψ t j = ψ t i + ∑ j : Fin m, C i j • ψ t j := by
      simp only [Matrix.add_apply, Matrix.one_apply, add_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1C]
  have hsum_zero : ∑ i : Fin m, ∑ j : Fin m, C i j • ψ t j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_smul, hcol_sum j, zero_smul]
  rw [agentAvgPsi_apply, agentAvgPsi_apply]
  simp_rw [hrow_eq, Finset.sum_add_distrib, hsum_zero, add_zero, smul_add]
  rw [← Finset.smul_sum, smul_comm]

/-- **Weighted average iterate update `(6)`**:
$\bar{\theta}_{t+1} = \bar{\theta}_t + \bar{\zeta}_{t,R} -
\frac{1}{m}\sum_i u_i (m [z_t^i]_i)^{-1}(\psi_{t+1}^i - \psi_t^i)$. -/
theorem agentAvgTheta_succ {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C)
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) :
    agentAvgTheta (leftPerronVec R C hRC) (θ (t + 1)) =
      agentAvgTheta (leftPerronVec R C hRC) (θ t) +
        ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, leftPerronVec R C hRC i •
          ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j - θ t j) -
        ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, leftPerronVec R C hRC i •
          (((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i)) := by
  let u := leftPerronVec R C hRC
  have hu_stat : ∀ j : Fin m, ∑ i : Fin m, u i * (1 + R) i j = u j :=
    fun j ↦ congrFun (leftPerronVec_vecMul hRC) j
  have hsum_stat : ∑ i : Fin m, u i • ∑ j : Fin m, (1 + R) i j • θ t j =
      ∑ j : Fin m, u j • θ t j := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, hu_stat j]
  rw [agentAvgTheta_apply, agentAvgTheta_apply]
  change ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i • θ (t + 1) i = _
  simp_rw [theta_succ_eq_full hTraj t, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hsum_stat, smul_sub, smul_add]
  rfl

/-- Euclidean-to-Lyapunov norm bound for gradient-tracker consensus errors. -/
theorem sum_psi_sub_sq_le_delta2C_sq_mul_psiLyapError
    (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C)
    (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ‖ ^ 2 ≤
      delta2C R C hRC ^ 2 * psiLyapError R C hRC ψ := by
  rw [psiLyapError_apply, psiConsensusMat_def]
  exact sum_sq_le_sq_mul_matrixVecNorm_weightedNorm_sq (norm_le_weightedNorm_lyapC hRC)
    (fun i ↦ ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ)

/-- Euclidean-to-Lyapunov norm bound for iterate consensus errors. -/
theorem sum_theta_sub_sq_le_delta2R_sq_mul_thetaLyapError
    (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C)
    (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖θ i - agentAvgTheta u θ‖ ^ 2 ≤
      delta2R R C hRC ^ 2 * thetaLyapError R C hRC u θ := by
  rw [thetaLyapError_apply, thetaConsensusMat_def]
  exact sum_sq_le_sq_mul_matrixVecNorm_weightedNorm_sq (norm_le_weightedNorm_lyapR hRC)
    (fun i ↦ θ i - agentAvgTheta u θ)

/-- Lyapunov-to-Euclidean norm bound for gradient-tracker consensus errors. -/
theorem psiLyapError_le_deltaC2_sq_mul_sum_sq
    (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C)
    (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    psiLyapError R C hRC ψ ≤
      deltaC2 R C hRC ^ 2 *
        ∑ i : Fin m, ‖ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ‖ ^ 2 := by
  rw [psiLyapError_apply, psiConsensusMat_def]
  exact matrixVecNorm_weightedNorm_sq_le_sq_mul_sum_sq (weightedNorm_lyapC_le hRC)
    (fun i ↦ ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ)

/-- Lyapunov-to-Euclidean norm bound for iterate consensus errors. -/
theorem thetaLyapError_le_deltaR2_sq_mul_sum_sq
    (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C)
    (u : Fin m → ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    thetaLyapError R C hRC u θ ≤
      deltaR2 R C hRC ^ 2 * ∑ i : Fin m, ‖θ i - agentAvgTheta u θ‖ ^ 2 := by
  rw [thetaLyapError_apply, thetaConsensusMat_def]
  exact matrixVecNorm_weightedNorm_sq_le_sq_mul_sum_sq (weightedNorm_lyapR_le hRC)
    (fun i ↦ θ i - agentAvgTheta u θ)

/-- Squared Frobenius norm bound on `psiConsensusMat` via `psiLyapError`. -/
lemma frob_psiConsensusMat_le (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (ψ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ∑ ℓ : Fin d, psiConsensusMat R C hRC ψ i ℓ ^ 2 ≤
      delta2C R C hRC ^ 2 * psiLyapError R C hRC ψ := by
  have heq : ∑ i : Fin m, ∑ ℓ : Fin d, psiConsensusMat R C hRC ψ i ℓ ^ 2 =
      ∑ i : Fin m, ‖ψ i - rightPerronVec R C hRC i • agentAvgPsi ψ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [Real.norm_eq_abs]
  rw [heq]
  exact sum_psi_sub_sq_le_delta2C_sq_mul_psiLyapError R C hRC ψ

/-- Squared Frobenius norm bound on `thetaConsensusMat` via `thetaLyapError`. -/
lemma frob_thetaConsensusMat_le (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (u : Fin m → ℝ)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ∑ ℓ : Fin d, thetaConsensusMat u θ i ℓ ^ 2 ≤
      delta2R R C hRC ^ 2 * thetaLyapError R C hRC u θ := by
  have heq : ∑ i : Fin m, ∑ ℓ : Fin d, thetaConsensusMat u θ i ℓ ^ 2 =
      ∑ i : Fin m, ‖θ i - agentAvgTheta u θ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [Real.norm_eq_abs]
  rw [heq]
  exact sum_theta_sub_sq_le_delta2R_sq_mul_thetaLyapError R C hRC u θ

end AveragesAndNormComparisons

section LyapunovAndMatrixNormBounds

variable {m d : ℕ}

lemma matLyapSq_nonneg (M : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ matLyapSq M W :=
  sq_nonneg _

lemma matLyapSq_neg (M : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (-W) = matLyapSq M W := by
  have heq : -W = (-1 : ℝ) • W := by ext i ℓ; simp
  rw [heq, matLyapSq_apply, matrixVecNorm_weightedNorm_smul]
  simp [matLyapSq_apply]

lemma matLyapSq_smul (M : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (c • W) = c ^ 2 * matLyapSq M W := by
  simp only [matLyapSq_apply, matrixVecNorm_weightedNorm_smul, mul_pow, sq_abs]

private lemma real_add_sq_le_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    (a + b) ^ 2 ≤ a ^ 2 / r + b ^ 2 / (1 - r) := by
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  field_simp [hr0.ne', hr1.ne']
  nlinarith [sq_nonneg ((1 - r) * a - r * b)]

lemma matLyapSq_add_le_of_mem_Ioo {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (W₁ W₂ : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (W₁ + W₂) ≤ matLyapSq M W₁ / r + matLyapSq M W₂ / (1 - r) := by
  rw [matLyapSq_apply, matLyapSq_apply, matLyapSq_apply,
    matrixVecNorm_sq, matrixVecNorm_sq, matrixVecNorm_sq,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hadd : (WithLp.toLp 2 fun i ↦ (W₁ + W₂) i ℓ) =
      (WithLp.toLp 2 fun i ↦ W₁ i ℓ) + (WithLp.toLp 2 fun i ↦ W₂ i ℓ) := by ext i; simp
  have htri := hadd ▸ Matrix.weightedNorm_add_le_of_posSemidef hM
    (WithLp.toLp 2 fun i ↦ W₁ i ℓ) (WithLp.toLp 2 fun i ↦ W₂ i ℓ)
  exact (pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) htri 2).trans
    (real_add_sq_le_of_mem_Ioo hr _ _)

lemma matLyapSq_add_two_le {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (W₁ W₂ : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (W₁ + W₂) ≤ 2 * matLyapSq M W₁ + 2 * matLyapSq M W₂ := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := matLyapSq_add_le_of_mem_Ioo hM h12 W₁ W₂
  have hring : matLyapSq M W₁ / (1 / 2) + matLyapSq M W₂ / (1 - 1 / 2) =
      2 * matLyapSq M W₁ + 2 * matLyapSq M W₂ := by ring
  linarith

lemma matLyapSq_add_three_le {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (W₁ W₂ W₃ : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (W₁ + W₂ + W₃) ≤
      3 * matLyapSq M W₁ + 3 * matLyapSq M W₂ + 3 * matLyapSq M W₃ := by
  have h23 : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := matLyapSq_add_le_of_mem_Ioo hM h23 (W₁ + W₂) W₃
  have h2 := matLyapSq_add_two_le hM W₁ W₂
  have hring : matLyapSq M (W₁ + W₂) / (2 / 3) + matLyapSq M W₃ / (1 - 2 / 3) =
      (3 / 2) * matLyapSq M (W₁ + W₂) + 3 * matLyapSq M W₃ := by ring
  linarith

lemma matLyapSq_add_eq_cross {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (W₁ W₂ : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (W₁ + W₂) =
      matLyapSq M W₁ +
        2 * ∑ ℓ : Fin d, ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W₁ i ℓ),
          WithLp.toLp 2 fun i ↦ W₂ i ℓ⟫_ℝ +
        matLyapSq M W₂ := by
  simp only [matLyapSq_apply, matrixVecNorm_sq]
  have hcol : ∀ ℓ : Fin d,
      Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ (W₁ + W₂) i ℓ) ^ 2 =
        Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W₁ i ℓ) ^ 2 +
          2 * ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W₁ i ℓ),
            WithLp.toLp 2 fun i ↦ W₂ i ℓ⟫_ℝ +
          Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W₂ i ℓ) ^ 2 := by
    intro ℓ
    have hadd : (WithLp.toLp 2 fun i ↦ (W₁ + W₂) i ℓ) =
        (WithLp.toLp 2 fun i ↦ W₁ i ℓ) + (WithLp.toLp 2 fun i ↦ W₂ i ℓ) := by ext i; simp
    rw [hadd, Matrix.weightedNorm_add_sq_of_posSemidef hM]
  simp_rw [hcol, Finset.sum_add_distrib, Finset.mul_sum]

lemma matLyapSq_le_l2_opNorm_mul_frob {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M W ≤ ‖M‖ * ∑ i : Fin m, ∑ ℓ : Fin d, W i ℓ ^ 2 := by
  simp only [matLyapSq_apply, matrixVecNorm_sq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  calc Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W i ℓ) ^ 2
      ≤ ‖M‖ * ‖(WithLp.toLp 2 fun i ↦ W i ℓ : EuclideanSpace ℝ (Fin m))‖ ^ 2 :=
        Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM _
    _ = ‖M‖ * ∑ i : Fin m, W i ℓ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

lemma frob_mul_le (A : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    ∑ i : Fin m, ∑ ℓ : Fin d, (A * W) i ℓ ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) * ∑ j : Fin m, ∑ ℓ : Fin d, W j ℓ ^ 2 := by
  have hentry : ∀ (i : Fin m) (ℓ : Fin d),
      (A * W) i ℓ ^ 2 ≤ (∑ j : Fin m, A i j ^ 2) * ∑ j : Fin m, W j ℓ ^ 2 := by
    intro i ℓ
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ W j ℓ)
  calc ∑ i : Fin m, ∑ ℓ : Fin d, (A * W) i ℓ ^ 2
      ≤ ∑ i : Fin m, ∑ ℓ : Fin d, (∑ j : Fin m, A i j ^ 2) * ∑ j : Fin m, W j ℓ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ℓ _ ↦ hentry i ℓ
    _ = (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) * ∑ ℓ : Fin d, ∑ j : Fin m, W j ℓ ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) * ∑ j : Fin m, ∑ ℓ : Fin d, W j ℓ ^ 2 := by
        congr 1; exact Finset.sum_comm

lemma matLyapSq_mul_le {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (A : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matLyapSq M (A * W) ≤
      ‖M‖ * (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) * ∑ j : Fin m, ∑ ℓ : Fin d, W j ℓ ^ 2 := by
  calc matLyapSq M (A * W)
      ≤ ‖M‖ * ∑ i : Fin m, ∑ ℓ : Fin d, (A * W) i ℓ ^ 2 :=
        matLyapSq_le_l2_opNorm_mul_frob hM _
    _ ≤ ‖M‖ * ((∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) *
          ∑ j : Fin m, ∑ ℓ : Fin d, W j ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left (frob_mul_le A W) (norm_nonneg M)
    _ = ‖M‖ * (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) *
          ∑ j : Fin m, ∑ ℓ : Fin d, W j ℓ ^ 2 := by ring

lemma norm_onlineLocalGrad_le {Data : Type*}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hAssump3 : HasBoundedGradL1 gradL d_l)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖onlineLocalGrad gradL x i t z‖ ≤ d_l := by
  obtain ⟨_, hdl_bound⟩ := hasBoundedGradL1_iff.mp hAssump3
  rw [onlineLocalGrad_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / ((t : ℝ) + 1)) * ‖∑ k ∈ Finset.range (t + 1), gradL i z (x i k)‖
      ≤ (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), ‖gradL i z (x i k)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / ((t : ℝ) + 1)) * ∑ _k ∈ Finset.range (t + 1), d_l :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          (norm_le_vecL1Norm _).trans (hdl_bound i (x i k) z)) (by positivity)
    _ = d_l := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]

lemma frob_gradMat_le {Data : Type*}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hAssump3 : HasBoundedGradL1 gradL d_l)
    (x : Fin m → ℕ → Data) (t : ℕ) (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ∑ ℓ : Fin d, gradMat gradL x t θ i ℓ ^ 2 ≤ (m : ℝ) * d_l ^ 2 := by
  have hi : ∀ i : Fin m, ∑ ℓ : Fin d, gradMat gradL x t θ i ℓ ^ 2 ≤ d_l ^ 2 := by
    intro i
    have hsum_eq : ∑ ℓ : Fin d, gradMat gradL x t θ i ℓ ^ 2 =
        ‖onlineLocalGrad gradL x i t (θ i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [gradMat_apply, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_onlineLocalGrad_le hAssump3 x i t (θ i)) 2
  calc ∑ i : Fin m, ∑ ℓ : Fin d, gradMat gradL x t θ i ℓ ^ 2
      ≤ ∑ _i : Fin m, d_l ^ 2 := Finset.sum_le_sum fun i _ ↦ hi i
    _ = (m : ℝ) * d_l ^ 2 := by simp

lemma mul_quantNoiseMat_entry (A B : Matrix (Fin m) (Fin m) ℝ)
    (q y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ℓ : Fin d) :
    (A * quantNoiseMat B q y) i ℓ =
      ∑ j : Fin m, noiseCoeff A B i j * (q j - y j).ofLp ℓ := by
  have hrow : ∀ k : Fin m,
      quantNoiseMat B q y k ℓ =
        ∑ j : Fin m, (if j = k then 0 else B k j * (q j - y j).ofLp ℓ) := by
    intro k
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ if j = k then (0 : ℝ) else B k j * (q j - y j).ofLp ℓ)
      (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add, quantNoiseMat_apply]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjk : j = k
    · exact absurd hjk (Finset.ne_of_mem_erase hj)
    · simp [hjk]
  simp_rw [Matrix.mul_apply, hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hcol : ∑ k : Fin m, A i k * (if j = k then 0 else B k j * (q j - y j).ofLp ℓ) =
      (∑ k : Fin m, (if k = j then 0 else A i k * B k j)) * (q j - y j).ofLp ℓ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj, mul_assoc]
  rw [hcol]
  congr 1
  rw [noiseCoeff_apply, ← Finset.add_sum_erase Finset.univ
    (fun k : Fin m ↦ if k = j then (0 : ℝ) else A i k * B k j) (Finset.mem_univ j)]
  simp only [↓reduceIte, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkj : k = j
  · exact absurd hkj (Finset.ne_of_mem_erase hk)
  · simp [hkj]

lemma mul_quantNoiseMat_row_vec (A B : Matrix (Fin m) (Fin m) ℝ)
    (q y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (WithLp.toLp 2 fun ℓ : Fin d ↦ (A * quantNoiseMat B q y) i ℓ) =
      ∑ j : Fin m, noiseCoeff A B i j • (q j - y j) := by
  ext ℓ
  simp [mul_quantNoiseMat_entry, WithLp.ofLp_sum]

lemma norm_sub_le_sqrt_dim_mul_quantStepsize {d0 sigma : ℝ} (hd0 : 0 ≤ d0)
    (t : ℕ) {q y : EuclideanSpace ℝ (Fin d)}
    (hcoord : ∀ ℓ : Fin d, |(q - y).ofLp ℓ| ≤ quantStepsize d0 sigma t) :
    ‖q - y‖ ≤ Real.sqrt (d : ℝ) * quantStepsize d0 sigma t := by
  have hdt_nn : 0 ≤ quantStepsize d0 sigma t := by
    rw [quantStepsize_apply]; exact div_nonneg hd0 (by positivity)
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ ℓ : Fin d, ‖(q - y).ofLp ℓ‖ ^ 2 ≤ (d : ℝ) * quantStepsize d0 sigma t ^ 2 := by
    calc ∑ ℓ : Fin d, ‖(q - y).ofLp ℓ‖ ^ 2
        = ∑ ℓ : Fin d, |(q - y).ofLp ℓ| ^ 2 :=
          Finset.sum_congr rfl fun ℓ _ ↦ by simp [Real.norm_eq_abs]
      _ ≤ ∑ _ℓ : Fin d, quantStepsize d0 sigma t ^ 2 :=
          Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr
            (by rw [abs_of_nonneg hdt_nn, abs_abs]; exact hcoord ℓ)
      _ = (d : ℝ) * quantStepsize d0 sigma t ^ 2 := by simp
  calc Real.sqrt (∑ ℓ : Fin d, ‖(q - y).ofLp ℓ‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * quantStepsize d0 sigma t ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt (d : ℝ) * quantStepsize d0 sigma t := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hdt_nn]

/-- One-step matrix recursion for `psiConsensusMat`. -/
theorem psiConsensusMat_succ_eq {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) :
    psiConsensusMat R C hRC (ψ (t + 1)) =
      deflatedC R C hRC * psiConsensusMat R C hRC (ψ t) +
        projRightPerron R C hRC * quantNoiseMat C (qψ t) (ψ t) +
        algoStepSize lam0 nu t • (projRightPerron R C hRC * gradMat gradL x t (θ t)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hRC.pos_card
  let v := rightPerronVec R C hRC
  have hv_sum : ∑ i : Fin m, v i = (m : ℝ) := sum_rightPerronVec hRC
  have hv_stat : ∀ i : Fin m, ∑ j : Fin m, (1 + C) i j * v j = v i :=
    fun i ↦ congrFun (mulVec_rightPerronVec hRC) i
  have hcol_sum : ∀ j : Fin m, ∑ i : Fin m, (1 + C) i j = 1 := by
    intro j
    have hc := (hasSpanningTreeWeights_iff.mp hRC).2.2.2.2.2.1 j
    simp [Matrix.add_apply, Matrix.one_apply, Finset.sum_add_distrib, hc]
  have hPsi_eq : ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
      psiConsensusMat R C hRC y = projRightPerron R C hRC * matrixOfRows y := by
    intro y
    ext i ℓ
    simp only [psiConsensusMat_apply, projRightPerron_apply, matrixOfRows_apply, Matrix.mul_apply,
      WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      agentAvgPsi_apply, WithLp.ofLp_sum, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib,
      one_div]
    congr 1
    · simp [Matrix.one_apply]
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hRaw_succ : matrixOfRows (ψ (t + 1)) =
      (1 + C) * matrixOfRows (ψ t) + quantNoiseMat C (qψ t) (ψ t) +
        algoStepSize lam0 nu t • gradMat gradL x t (θ t) := by
    ext i ℓ
    simp only [matrixOfRows_apply, quantNoiseMat_apply, gradMat_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, psi_succ_eq_full hTraj t i,
      WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply]
  have hcomm : projRightPerron R C hRC * (1 + C) =
      deflatedC R C hRC * projRightPerron R C hRC := by
    ext i j
    simp only [projRightPerron_apply, deflatedC_apply, Matrix.mul_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    have hL1 : ∑ k : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i k * (1 + C) k j = (1 + C) i j :=
      congrFun (congrFun (Matrix.one_mul (1 + C)) i) j
    have hR1 : ∑ k : Fin m, (1 + C) i k * (1 : Matrix (Fin m) (Fin m) ℝ) k j = (1 + C) i j :=
      congrFun (congrFun (Matrix.mul_one (1 + C)) i) j
    have hR3 : ∑ k : Fin m, (rightPerronVec R C hRC i * (m : ℝ)⁻¹) *
        (1 : Matrix (Fin m) (Fin m) ℝ) k j = rightPerronVec R C hRC i * (m : ℝ)⁻¹ := by
      have hm := congrFun (congrFun (Matrix.mul_one
        (Matrix.vecMulVec (rightPerronVec R C hRC) (fun _ ↦ (m : ℝ)⁻¹))) i) j
      simpa [Matrix.mul_apply, Matrix.vecMulVec_apply] using hm
    have h1 : ∑ k : Fin m, (rightPerronVec R C hRC i * (m : ℝ)⁻¹) * (1 + C) k j =
        rightPerronVec R C hRC i * (m : ℝ)⁻¹ := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hcol_sum j, mul_one]
    have h2 : ∑ k : Fin m, (1 + C) i k * (rightPerronVec R C hRC k * (m : ℝ)⁻¹) =
        rightPerronVec R C hRC i * (m : ℝ)⁻¹ := by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hv_stat i]
    have h3 : ∑ k : Fin m, (rightPerronVec R C hRC i * (m : ℝ)⁻¹) *
        (rightPerronVec R C hRC k * (m : ℝ)⁻¹) = rightPerronVec R C hRC i * (m : ℝ)⁻¹ := by
      have h3' : ∑ k : Fin m, (rightPerronVec R C hRC i * (m : ℝ)⁻¹) *
          (rightPerronVec R C hRC k * (m : ℝ)⁻¹) =
          rightPerronVec R C hRC i * (m : ℝ)⁻¹ * (∑ k : Fin m, rightPerronVec R C hRC k) *
            (m : ℝ)⁻¹ := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h3', hv_sum, mul_assoc (rightPerronVec R C hRC i), inv_mul_cancel₀ hm_pos.ne', mul_one]
    rw [hL1, hR1, hR3, h1, h2, h3]; ring
  rw [hPsi_eq (ψ (t + 1)), hRaw_succ, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc,
    hcomm, Matrix.mul_assoc, ← hPsi_eq (ψ t), Matrix.mul_smul]

/-- One-step matrix recursion for `thetaConsensusMat`. -/
theorem thetaConsensusMat_succ_eq {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) :
    thetaConsensusMat (leftPerronVec R C hRC) (θ (t + 1)) =
      deflatedR R C hRC * thetaConsensusMat (leftPerronVec R C hRC) (θ t) +
        projLeftPerron R C hRC * quantNoiseMat R (qθ t) (θ t) -
        projLeftPerron R C hRC * trackerInvDiag R t *
          (C * psiConsensusMat R C hRC (ψ t) + quantNoiseMat C (qψ t) (ψ t) +
            algoStepSize lam0 nu t • gradMat gradL x t (θ t)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hRC.pos_card
  let u := leftPerronVec R C hRC
  let v := rightPerronVec R C hRC
  have hu_sum : ∑ i : Fin m, u i = (m : ℝ) := sum_leftPerronVec hRC
  have hu_stat : ∀ j : Fin m, ∑ i : Fin m, u i * (1 + R) i j = u j :=
    fun j ↦ congrFun (leftPerronVec_vecMul hRC) j
  have hrow_sum : ∀ i : Fin m, ∑ j : Fin m, (1 + R) i j = 1 :=
    fun i ↦ hRC.isStochasticMatrix_one_add_R.row_sum i
  have hCv : ∀ i : Fin m, ∑ j : Fin m, C i j * v j = 0 := by
    intro i
    have hv := congrFun (mulVec_rightPerronVec hRC) i
    simp [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, add_mul,
      Finset.sum_add_distrib] at hv
    linarith
  have hTheta_eq : ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
      thetaConsensusMat u y = projLeftPerron R C hRC * matrixOfRows y := by
    intro y
    ext i ℓ
    simp only [thetaConsensusMat_apply, projLeftPerron_apply, matrixOfRows_apply, Matrix.mul_apply,
      WithLp.ofLp_sub, Pi.sub_apply, agentAvgTheta_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib, one_div]
    congr 1
    · simp [Matrix.one_apply]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomm : projLeftPerron R C hRC * (1 + R) =
      deflatedR R C hRC * projLeftPerron R C hRC := by
    ext i j
    simp only [projLeftPerron_apply, deflatedR_apply, Matrix.mul_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    have hL1 : ∑ k : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i k * (1 + R) k j = (1 + R) i j :=
      congrFun (congrFun (Matrix.one_mul (1 + R)) i) j
    have hR1 : ∑ k : Fin m, (1 + R) i k * (1 : Matrix (Fin m) (Fin m) ℝ) k j = (1 + R) i j :=
      congrFun (congrFun (Matrix.mul_one (1 + R)) i) j
    have hR3 : ∑ k : Fin m, ((m : ℝ)⁻¹ * leftPerronVec R C hRC k) *
        (1 : Matrix (Fin m) (Fin m) ℝ) k j = (m : ℝ)⁻¹ * leftPerronVec R C hRC j := by
      have hm := congrFun (congrFun (Matrix.mul_one
        (Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • leftPerronVec R C hRC))) i) j
      simpa [Matrix.mul_apply, Matrix.vecMulVec_apply] using hm
    have h1 : ∑ k : Fin m, ((m : ℝ)⁻¹ * leftPerronVec R C hRC k) * (1 + R) k j =
        (m : ℝ)⁻¹ * leftPerronVec R C hRC j := by
      simp_rw [mul_assoc]; rw [← Finset.mul_sum, hu_stat j]
    have h2 : ∑ k : Fin m, (1 + R) i k * ((m : ℝ)⁻¹ * leftPerronVec R C hRC j) =
        (m : ℝ)⁻¹ * leftPerronVec R C hRC j := by
      rw [← Finset.sum_mul, hrow_sum i, one_mul]
    have h3 : ∑ k : Fin m, ((m : ℝ)⁻¹ * leftPerronVec R C hRC k) *
        ((m : ℝ)⁻¹ * leftPerronVec R C hRC j) = (m : ℝ)⁻¹ * leftPerronVec R C hRC j := by
      have h3' : ∑ k : Fin m, ((m : ℝ)⁻¹ * leftPerronVec R C hRC k) *
          ((m : ℝ)⁻¹ * leftPerronVec R C hRC j) =
          (m : ℝ)⁻¹ * (∑ k : Fin m, leftPerronVec R C hRC k) *
            ((m : ℝ)⁻¹ * leftPerronVec R C hRC j) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h3', hu_sum, inv_mul_cancel₀ hm_pos.ne', one_mul]
    rw [hL1, hR1, hR3, h1, h2, h3]; ring
  have hpsi_diff : matrixOfRows (ψ (t + 1)) - matrixOfRows (ψ t) =
      C * psiConsensusMat R C hRC (ψ t) + quantNoiseMat C (qψ t) (ψ t) +
        algoStepSize lam0 nu t • gradMat gradL x t (θ t) := by
    ext i ℓ
    have h1C : ∑ j : Fin m, (1 + C) i j * (ψ t j).ofLp ℓ =
        (ψ t i).ofLp ℓ + ∑ j : Fin m, C i j * (ψ t j).ofLp ℓ := by
      simp only [Matrix.add_apply, Matrix.one_apply, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hC_psi : (C * psiConsensusMat R C hRC (ψ t)) i ℓ =
        ∑ j : Fin m, C i j * (ψ t j).ofLp ℓ := by
      simp only [Matrix.mul_apply, psiConsensusMat_apply, WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have hzero : ∑ j : Fin m, C i j * (v j * (agentAvgPsi (ψ t)).ofLp ℓ) = 0 := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, hCv i, zero_mul]
      rw [hzero, sub_zero]
    rw [Matrix.sub_apply, matrixOfRows_apply, matrixOfRows_apply, psi_succ_eq_full hTraj t i,
      Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, hC_psi, quantNoiseMat_apply,
      gradMat_apply]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [h1C]; ring
  have hRawθ_succ : matrixOfRows (θ (t + 1)) =
      (1 + R) * matrixOfRows (θ t) + quantNoiseMat R (qθ t) (θ t) -
        trackerInvDiag R t * (matrixOfRows (ψ (t + 1)) - matrixOfRows (ψ t)) := by
    ext i ℓ
    simp only [matrixOfRows_apply, quantNoiseMat_apply, trackerInvDiag_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, theta_succ_eq_full hTraj t i, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add,
      Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul, one_div]
  rw [hTheta_eq (θ (t + 1)), hRawθ_succ, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc,
    hcomm, Matrix.mul_assoc, ← hTheta_eq (θ t), hpsi_diff, ← Matrix.mul_assoc]

/-- Decomposed Step II matrix recursion separating the `R`-contraction term, the two
quantization-noise terms, and the three deterministic/tracker/gradient remainder terms. -/
theorem thetaConsensusMat_succ_decomp {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) :
    thetaConsensusMat (leftPerronVec R C hRC) (θ (t + 1)) =
      deflatedR R C hRC * thetaConsensusMat (leftPerronVec R C hRC) (θ t) +
        (projLeftPerron R C hRC * quantNoiseMat R (qθ t) (θ t) +
          (-(projLeftPerron R C hRC * trackerInvDiag R t)) * quantNoiseMat C (qψ t) (ψ t)) +
        (-(projLeftPerron R C hRC * perronInvDiag R C hRC * C *
            psiConsensusMat R C hRC (ψ t)) +
          -(projLeftPerron R C hRC * trackerErrDiag R C hRC t * C *
            psiConsensusMat R C hRC (ψ t)) +
          -(algoStepSize lam0 nu t • (projLeftPerron R C hRC * trackerInvDiag R t *
            gradMat gradL x t (θ t)))) := by
  have hZ : projLeftPerron R C hRC * trackerInvDiag R t * (C * psiConsensusMat R C hRC (ψ t)) =
      projLeftPerron R C hRC * perronInvDiag R C hRC * C * psiConsensusMat R C hRC (ψ t) +
        projLeftPerron R C hRC * trackerErrDiag R C hRC t * C *
          psiConsensusMat R C hRC (ψ t) := by
    rw [trackerInvDiag_eq_add R C hRC t, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc (projLeftPerron R C hRC * perronInvDiag R C hRC) C,
      Matrix.mul_assoc (projLeftPerron R C hRC * trackerErrDiag R C hRC t) C]
  rw [thetaConsensusMat_succ_eq hRC hTraj t, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, hZ,
    Matrix.neg_mul]
  abel

lemma frob_mul_diagonal_le (A : Matrix (Fin m) (Fin m) ℝ)
    (diag : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ j, |diag j| ≤ c) :
    ∑ i : Fin m, ∑ j : Fin m, (A * Matrix.diagonal diag) i j ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, mul_pow, mul_comm (A i j ^ 2) (diag j ^ 2)]
  have hsq : diag j ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hc]; exact hdiag j)
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

lemma frob_mul_trackerErrDiag_le (A R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i : Fin m,
      |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤ c) :
    ∑ i : Fin m, ∑ j : Fin m, (A * trackerErrDiag R C hRC t) i j ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 := by
  rw [trackerErrDiag_def]
  exact frob_mul_diagonal_le A _ hc hbound

lemma frob_mul_trackerInvDiag_le (A R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i : Fin m, |((m : ℝ) * eigenvectorTracker R t i i)⁻¹| ≤ c) :
    ∑ i : Fin m, ∑ j : Fin m, (A * trackerInvDiag R t) i j ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 := by
  rw [trackerInvDiag_def]
  exact frob_mul_diagonal_le A _ hc hbound

lemma frob_mul_perronInvDiag_le (A R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i : Fin m, |(leftPerronVec R C hRC i)⁻¹| ≤ c) :
    ∑ i : Fin m, ∑ j : Fin m, (A * perronInvDiag R C hRC) i j ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 := by
  rw [perronInvDiag_def]
  exact frob_mul_diagonal_le A _ hc hbound

lemma noiseCoeff_neg (A B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    noiseCoeff (-A) B i j = -noiseCoeff A B i j := by
  simp only [noiseCoeff_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma noiseCoeff_mul_diagonal_sq_le (A B : Matrix (Fin m) (Fin m) ℝ)
    (diag : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) (hdiag : ∀ k, |diag k| ≤ c) (i j : Fin m) :
    noiseCoeff (A * Matrix.diagonal diag) B i j ^ 2 ≤
      c ^ 2 * (∑ k : Fin m, |A i k| * |B k j|) ^ 2 := by
  have habs : |noiseCoeff (A * Matrix.diagonal diag) B i j| ≤
      c * ∑ k : Fin m, |A i k| * |B k j| := by
    rw [noiseCoeff_apply]
    calc |∑ k ∈ Finset.univ.erase j, (A * Matrix.diagonal diag) i k * B k j|
        ≤ ∑ k ∈ Finset.univ.erase j, |(A * Matrix.diagonal diag) i k * B k j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.univ.erase j, |diag k| * (|A i k| * |B k j|) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Matrix.mul_diagonal, abs_mul, abs_mul]; ring
      _ ≤ ∑ k ∈ Finset.univ.erase j, c * (|A i k| * |B k j|) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hdiag k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = c * ∑ k ∈ Finset.univ.erase j, |A i k| * |B k j| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ c * ∑ k : Fin m, |A i k| * |B k j| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc
  have hsq : noiseCoeff (A * Matrix.diagonal diag) B i j ^ 2 ≤
      (c * ∑ k : Fin m, |A i k| * |B k j|) ^ 2 := by
    rw [← sq_abs (noiseCoeff (A * Matrix.diagonal diag) B i j)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [mul_pow] using hsq

lemma noiseCoeff_neg_mul_trackerInvDiag_sq_le (A B R : Matrix (Fin m) (Fin m) ℝ) (t : ℕ)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k : Fin m, |((m : ℝ) * eigenvectorTracker R t k k)⁻¹| ≤ c)
    (i j : Fin m) :
    noiseCoeff (-(A * trackerInvDiag R t)) B i j ^ 2 ≤
      c ^ 2 * (∑ k : Fin m, |A i k| * |B k j|) ^ 2 := by
  rw [noiseCoeff_neg, neg_sq, trackerInvDiag_def]
  exact noiseCoeff_mul_diagonal_sq_le A B _ hc hbound i j

/-- Uniform inverse-tracker bound combining Lemma 4 geometric decay with positivity of `u`. -/
lemma exists_tracker_inv_uniform_bound {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) :
    ∃ M_inv ≥ 0, ∃ C_z > 0, ∃ P_z ∈ Set.Ioo (0 : ℝ) 1,
      (∀ (i : Fin m) (t : ℕ),
        |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤
          C_z * P_z ^ t) ∧
      (∀ (i : Fin m) (t : ℕ), |((m : ℝ) * eigenvectorTracker R t i i)⁻¹| ≤ M_inv) := by
  obtain ⟨hu_pos, C_z, hCz_pos, P_z, hPz_mem, hdiff⟩ :=
    lemma4_eigenvectorTracker_inv_bound hRC hPos
  have : Nonempty (Fin m) := ⟨⟨0, hRC.pos_card⟩⟩
  let u_inv_max : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ (leftPerronVec R C hRC i)⁻¹
  have hu_inv_nn : 0 ≤ u_inv_max :=
    le_trans (inv_nonneg.mpr (leftPerronVec_nonneg hRC ⟨0, hRC.pos_card⟩))
      (Finset.le_sup' (fun i ↦ (leftPerronVec R C hRC i)⁻¹) (Finset.mem_univ _))
  refine ⟨u_inv_max + C_z, add_nonneg hu_inv_nn hCz_pos.le, C_z, hCz_pos, P_z, hPz_mem,
    hdiff, fun i t ↦ ?_⟩
  have h1 : |(leftPerronVec R C hRC i)⁻¹| ≤ u_inv_max := by
    rw [abs_of_pos (inv_pos.mpr (hu_pos i))]
    exact Finset.le_sup' (fun j ↦ (leftPerronVec R C hRC j)⁻¹) (Finset.mem_univ i)
  have h2 : |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤ C_z :=
    (hdiff i t).trans (by
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_one₀ hPz_mem.1.le hPz_mem.2.le) hCz_pos.le)
  have htri : |((m : ℝ) * eigenvectorTracker R t i i)⁻¹| ≤
      |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| +
        |(leftPerronVec R C hRC i)⁻¹| := by
    simpa using abs_sub_le ((m : ℝ) * eigenvectorTracker R t i i)⁻¹
      (leftPerronVec R C hRC i)⁻¹ 0
  linarith

end LyapunovAndMatrixNormBounds

end

end Papers.arxiv_2605_29845
