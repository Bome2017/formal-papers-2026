module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2604_24037.CoveringNumbers.Core
public import Papers.arxiv_2604_24037.SpectralCalculus

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lip Numbers of Linear, MLP, LayerNorm, and Residual Functional Blocks

This module formalizes Section 4.4 (Examples 1, 2, and 5) and Appendix A.2.2 and A.2.4 (LayerNorm
Jacobian, uniform Euclidean output bounds, and Lemma A.2 on contractive residual steps) of
`arXiv:2604.24037v1` in Lean with standard Lean axioms, together with sharp counterexamples for
non-normal linear maps, two-layer ReLU MLPs with nilpotent weights, and weakly accretive residual
operators.

## Main declarations

- `Papers.«arxiv-2604.24037».linearBlockCLM`,
  `Papers.«arxiv-2604.24037».lubLip_univ_linearBlock`,
  `Papers.«arxiv-2604.24037».lipNumber_univ_linearBlock`,
  `Papers.«arxiv-2604.24037».lipNumber_univ_linearBlock_of_isSymm`,
  `Papers.«arxiv-2604.24037».counterexample_ex1_nonnormal_lipNumber`: continuous linear map
  representation, exact global `lubLip`, spectral-radius `lipNumber`, symmetric spectral-norm
  identity, and nilpotent non-normal counterexample for Example 1 (`\label{ex2}`).
- `Papers.«arxiv-2604.24037».lubLip_univ_mlpBlock_le`,
  `Papers.«arxiv-2604.24037».lipNumber_univ_mlpBlock_le`,
  `Papers.«arxiv-2604.24037».lubLip_univ_deepMlpBlock_le`,
  `Papers.«arxiv-2604.24037».lipNumber_univ_deepMlpBlock_le`,
  `Papers.«arxiv-2604.24037».counterexample_ex2_spectral_radius_product`: spectral-norm product
  bounds for two-layer and depth-`L` MLPs and nilpotent ReLU counterexample to replacing spectral
  norms by spectral radii in Example 2 (`\label{ex1}`).
- `Papers.«arxiv-2604.24037».vecInfNorm`,
  `Papers.«arxiv-2604.24037».norm_layerNorm_le`,
  `Papers.«arxiv-2604.24037».norm_rowLayerNorm_le`,
  `Papers.«arxiv-2604.24037».layerNorm0Jacobian`,
  `Papers.«arxiv-2604.24037».hasFDerivAt_layerNorm0`,
  `Papers.«arxiv-2604.24037».norm_fderiv_layerNorm0_le`,
  `Papers.«arxiv-2604.24037».lubLip_univ_layerNorm_le`,
  `Papers.«arxiv-2604.24037».lipNumber_univ_rowLayerNorm_le`: LayerNorm uniform sphere bounds,
  exact Fréchet Jacobian, and `‖γ‖_∞ / √ε` Lipschitz and Lip-number bounds (`\label{ex6}`,
  `\label{layernorm}`).
- `Papers.«arxiv-2604.24037».exists_residual_lubLip_lt_one_of_dahlquistNumber_pos`,
  `Papers.«arxiv-2604.24037».counterexample_lemma_ssss_weak_accretivity`: contractive residual
  steps under strict accretivity `0 < m_D(-F)` and the 2D skew-symmetric rotation counterexample
  under weak accretivity `m(-F) = 0` (`\label{ssss}`).

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- Section 4.4 (`\label{eqmodel}`, lines 859–960): Examples 1 (`\label{ex2}`), 2 (`\label{ex1}`),
  and 5 (`\label{ex6}`).
- Appendix A.2.2 (`\label{layernorm}`, lines 2194–2260) and Appendix A.2.4 (`\label{prelayernorm}`,
  `\label{ssss}`, lines 2337–2378).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Example 1 (`\label{ex2}`): Linear Functional Blocks -/

section LinearBlock

/-- Continuous linear map representation of `linearBlock W` on Euclidean spaces. -/
def linearBlockCLM {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin W).toContinuousLinearMap

lemma linearBlockCLM_def {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    linearBlockCLM W = (Matrix.toEuclideanLin W).toContinuousLinearMap :=
  rfl

/-- `linearBlockCLM W` agrees pointwise with `linearBlock W`. -/
@[simp, grind =]
theorem linearBlockCLM_apply {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearBlockCLM W x = linearBlock W x :=
  rfl

/-- Function coercion of `linearBlockCLM W` equals `linearBlock W`. -/
theorem coe_linearBlockCLM {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    (linearBlockCLM W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) = linearBlock W :=
  funext (linearBlockCLM_apply W)

/-- Operator norm of `linearBlockCLM W` equals `matrixSpectralNorm W`. -/
@[simp]
theorem norm_linearBlockCLM {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    ‖linearBlockCLM W‖ = matrixSpectralNorm W :=
  rfl

/-- `linearBlock W` is globally Lipschitz with constant `matrixSpectralNorm W`. -/
theorem lipschitzWith_linearBlock {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    LipschitzWith (Real.toNNReal (matrixSpectralNorm W)) (linearBlock W) := by
  have hnn : Real.toNNReal (matrixSpectralNorm W) = ‖linearBlockCLM W‖₊ := by
    ext
    simp [Real.coe_toNNReal _ (matrixSpectralNorm_nonneg W)]
  rw [hnn, ← coe_linearBlockCLM W]
  exact (linearBlockCLM W).lipschitzWith

/-- `linearBlock W` is Lipschitz on every subset `D`. -/
theorem isLipschitzOn_linearBlock {d m : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (W : Matrix (Fin m) (Fin d) ℝ) :
    IsLipschitzOn D (linearBlock W) :=
  ⟨Real.toNNReal (matrixSpectralNorm W), (lipschitzWith_linearBlock W).lipschitzOnWith⟩

/-- Exact global LUB Lipschitz constant: `L_{ℝ^d}(linearBlock W) = ‖W‖₂`. -/
@[simp]
theorem lubLip_univ_linearBlock {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    lubLip univ (linearBlock W) = matrixSpectralNorm W := by
  rw [← coe_linearBlockCLM W, lubLip_univ_clm, norm_linearBlockCLM]

/-- On square matrices, `linearBlockCLM W` coincides with `Matrix.toEuclideanCLM`. -/
theorem linearBlockCLM_eq_toEuclideanCLM {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    linearBlockCLM W = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) W := by
  ext x i
  simp [linearBlockCLM_apply]

/-- Multiplicativity of `linearBlockCLM` on square matrices. -/
theorem linearBlockCLM_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    linearBlockCLM (A * B) = (linearBlockCLM A).comp (linearBlockCLM B) := by
  ext x i
  simp [linearBlockCLM_apply]

/-- Power compatibility `linearBlockCLM (W ^ n) = (linearBlockCLM W) ^ n`. -/
theorem linearBlockCLM_pow {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    linearBlockCLM (W ^ n) = (linearBlockCLM W) ^ n := by
  rw [linearBlockCLM_eq_toEuclideanCLM, map_pow, ← linearBlockCLM_eq_toEuclideanCLM]

/-- Exact Lip number of a square linear block: `Lip(linearBlock W) = ρ(linearBlockCLM W)`. -/
theorem lipNumber_univ_linearBlock {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    lipNumber univ (linearBlock W) = opSpectralRadius (linearBlockCLM W) := by
  rw [← coe_linearBlockCLM W, opSpectralRadius_eq_lipNumber_univ]

/-- Upper bound `Lip(linearBlock W) ≤ ‖W‖₂` for any square matrix `W`. -/
theorem lipNumber_univ_linearBlock_le_spectralNorm {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    lipNumber univ (linearBlock W) ≤ matrixSpectralNorm W :=
  (lipNumber_le_lubLip univ (linearBlock W)).trans_eq (lubLip_univ_linearBlock W)

section SymmetricLinearBlock

open scoped Matrix.Norms.L2Operator

private lemma isSymm_pow_two_pow {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) :
    ∀ k : ℕ, (W ^ (2 ^ k)).IsSymm ∧
      matrixSpectralNorm (W ^ (2 ^ k)) = matrixSpectralNorm W ^ (2 ^ k)
  | 0 => by simpa [pow_zero, pow_one] using hW
  | k + 1 => by
    obtain ⟨hsym, hnorm⟩ := isSymm_pow_two_pow hW k
    set M := W ^ (2 ^ k)
    have hpow_eq : W ^ (2 ^ (k + 1)) = M * M := by rw [pow_succ, pow_mul, sq]
    have hsym' : (M * M).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, hsym.eq]
    have hconj : Mᴴ = M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
    have hnorm' : matrixSpectralNorm (M * M) = matrixSpectralNorm M ^ 2 := by
      have hcstar := Matrix.l2_opNorm_conjTranspose_mul_self M
      rw [hconj] at hcstar
      simpa [Matrix.l2_opNorm_def, matrixSpectralNorm_def, sq] using hcstar
    refine ⟨hpow_eq ▸ hsym', ?_⟩
    rw [hpow_eq, hnorm', hnorm, ← pow_mul, ← pow_succ]

/-- For a symmetric real matrix `W`, the operator spectral radius equals `matrixSpectralNorm W`. -/
theorem opSpectralRadius_linearBlockCLM_of_isSymm {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsSymm) :
    opSpectralRadius (linearBlockCLM W) = matrixSpectralNorm W := by
  have hsub : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_right one_lt_two hab
  have htend1 :=
    (tendsto_norm_pow_rpow_opSpectralRadius (linearBlockCLM W)).comp hsub.tendsto_atTop
  have htend2 : Tendsto
      ((fun n : ℕ ↦ ‖(linearBlockCLM W) ^ n‖ ^ (1 / (n : ℝ))) ∘ fun k : ℕ ↦ 2 ^ k)
      atTop (𝓝 (matrixSpectralNorm W)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk_ne : (2 ^ k : ℕ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    rw [← linearBlockCLM_pow, norm_linearBlockCLM, (isSymm_pow_two_pow hW k).2, one_div,
      Real.pow_rpow_inv_natCast (matrixSpectralNorm_nonneg W) hk_ne]
  exact tendsto_nhds_unique htend1 htend2

/-- **Example 1 (`\label{ex2}`) for symmetric matrices**: `Lip(linearBlock W) = ‖W‖₂`. -/
theorem lipNumber_univ_linearBlock_of_isSymm {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsSymm) :
    lipNumber univ (linearBlock W) = matrixSpectralNorm W := by
  rw [lipNumber_univ_linearBlock, opSpectralRadius_linearBlockCLM_of_isSymm hW]

end SymmetricLinearBlock

/-- Nilpotent $2 \times 2$ matrix $W = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}
\bigr)$ used in Examples 1 and 2 counterexamples. -/
def ex1NilpotentMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

private lemma ex1NilpotentMatrix_mul_self :
    ex1NilpotentMatrix * ex1NilpotentMatrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1NilpotentMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrixSpectralNorm_ex1NilpotentMatrix :
    matrixSpectralNorm ex1NilpotentMatrix = 1 := by
  rw [← norm_linearBlockCLM]
  refine le_antisymm ?_ ?_
  · refine (linearBlockCLM ex1NilpotentMatrix).opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul, linearBlockCLM_apply]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
    rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (linearBlock ex1NilpotentMatrix x).ofLp 0 = x.ofLp 1 := by
      simp [ex1NilpotentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (linearBlock ex1NilpotentMatrix x).ofLp 1 = 0 := by
      simp [ex1NilpotentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    nlinarith [sq_nonneg (x.ofLp 0)]
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁ : ‖e₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [euclideanSpace_norm_sq, Fin.sum_univ_two]
      norm_num [e₁]
    have hTe₁ : ‖linearBlockCLM ex1NilpotentMatrix e₁‖ = 1 := by
      rw [linearBlockCLM_apply]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [euclideanSpace_norm_sq, Fin.sum_univ_two]
      have h0 : (linearBlock ex1NilpotentMatrix e₁).ofLp 0 = 1 := by
        simp [e₁, ex1NilpotentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (linearBlock ex1NilpotentMatrix e₁).ofLp 1 = 0 := by
        simp [e₁, ex1NilpotentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
      norm_num
    have hle := (linearBlockCLM ex1NilpotentMatrix).le_opNorm e₁
    rwa [he₁, mul_one, hTe₁] at hle

/-- **Counterexample to Example 1 (`\label{ex2}`) for non-normal matrices**:
`ex1NilpotentMatrix` satisfies `(linearBlock W)^[2] = 0` and `Lip(linearBlock W) = ρ(W) = 0`,
whereas `‖W‖₂ = L(linearBlock W) = 1`. -/
theorem counterexample_ex1_nonnormal_lipNumber :
    (linearBlock ex1NilpotentMatrix)^[2] = 0 ∧
    opSpectralRadius (linearBlockCLM ex1NilpotentMatrix) = 0 ∧
    lipNumber univ (linearBlock ex1NilpotentMatrix) = 0 ∧
    matrixSpectralNorm ex1NilpotentMatrix = 1 ∧
    lubLip univ (linearBlock ex1NilpotentMatrix) = 1 := by
  have hiter2 : (linearBlock ex1NilpotentMatrix)^[2] = 0 := by
    funext x
    change linearBlock ex1NilpotentMatrix (linearBlock ex1NilpotentMatrix x) = 0
    rw [linearBlock_comp, ex1NilpotentMatrix_mul_self, linearBlock_zero_left]
  have hlip0 : lipNumber univ (linearBlock ex1NilpotentMatrix) = 0 := by
    refine le_antisymm ?_ (lipNumber_nonneg univ _)
    have hle := lipNumber_le_rpow univ (linearBlock ex1NilpotentMatrix) (n := 2) (by norm_num)
    have hlub0 : lubLip univ ((linearBlock ex1NilpotentMatrix)^[2]) = 0 := by
      rw [hiter2]
      exact le_antisymm (lubLip_le_of_forall le_rfl fun _ _ _ _ ↦ by simp) (lubLip_nonneg _ _)
    rw [hlub0] at hle
    exact hle.trans_eq (Real.zero_rpow (by positivity))
  have hρ0 : opSpectralRadius (linearBlockCLM ex1NilpotentMatrix) = 0 := by
    rw [← lipNumber_univ_linearBlock, hlip0]
  refine ⟨hiter2, hρ0, hlip0, matrixSpectralNorm_ex1NilpotentMatrix, ?_⟩
  rw [lubLip_univ_linearBlock, matrixSpectralNorm_ex1NilpotentMatrix]

end LinearBlock

/-! ### 2. Example 2 (`\label{ex1}`): Two-Layer and Deep MLP Functional Blocks -/

section MlpBlock

/-- Global Lipschitz bound for a two-layer MLP `mlpBlock σ W₁ W₂` with `K`-Lipschitz `σ`. -/
theorem lipschitzWith_mlpBlock {d n₁ n₂ : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (W₁ : Matrix (Fin n₁) (Fin d) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    LipschitzWith
      (Real.toNNReal (matrixSpectralNorm W₂) * K * Real.toNNReal (matrixSpectralNorm W₁))
      (mlpBlock σ W₁ W₂) := by
  change LipschitzWith _ (linearBlock W₂ ∘ elemAct σ ∘ linearBlock W₁)
  rw [mul_assoc]
  exact (lipschitzWith_linearBlock W₂).comp
    ((lipschitzWith_elemAct hσ).comp (lipschitzWith_linearBlock W₁))

/-- `mlpBlock σ W₁ W₂` is Lipschitz on any subset `D` whenever `σ` is Lipschitz. -/
theorem isLipschitzOn_mlpBlock {d n₁ n₂ : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    IsLipschitzOn D (mlpBlock σ W₁ W₂) :=
  ⟨_, (lipschitzWith_mlpBlock hσ W₁ W₂).lipschitzOnWith⟩

/-- Global LUB Lipschitz bound `L(mlpBlock σ W₁ W₂) ≤ K ‖W₂‖₂ ‖W₁‖₂`. -/
theorem lubLip_univ_mlpBlock_le {d n₁ n₂ : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (W₁ : Matrix (Fin n₁) (Fin d) ℝ) (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    lubLip univ (mlpBlock σ W₁ W₂) ≤
      (K : ℝ) * matrixSpectralNorm W₂ * matrixSpectralNorm W₁ := by
  refine lubLip_le_of_forall
    (mul_nonneg (mul_nonneg K.coe_nonneg (matrixSpectralNorm_nonneg W₂))
      (matrixSpectralNorm_nonneg W₁)) fun x _ y _ ↦ ?_
  have h := (lipschitzWith_mlpBlock hσ W₁ W₂).dist_le_mul x y
  rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (matrixSpectralNorm_nonneg W₂),
    Real.coe_toNNReal _ (matrixSpectralNorm_nonneg W₁)] at h
  exact h.trans_eq (by ring)

/-- Global LUB Lipschitz bound `L(mlpBlock σ W₁ W₂) ≤ ‖W₂‖₂ ‖W₁‖₂` for `1`-Lipschitz `σ`. -/
theorem lubLip_univ_mlpBlock_le_of_lipschitzWith_one {d n₁ n₂ : ℕ} {σ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) :
    lubLip univ (mlpBlock σ W₁ W₂) ≤ matrixSpectralNorm W₂ * matrixSpectralNorm W₁ := by
  simpa using lubLip_univ_mlpBlock_le hσ W₁ W₂

/-- **Example 2 (`\label{ex1}`) Lip-number bound**: for a square-output two-layer MLP (`n₂ = d`)
with `1`-Lipschitz activation `σ`, `Lip(mlpBlock σ W₁ W₂) ≤ ‖W₂‖₂ ‖W₁‖₂`. -/
theorem lipNumber_univ_mlpBlock_le {d n₁ : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (W₁ : Matrix (Fin n₁) (Fin d) ℝ) (W₂ : Matrix (Fin d) (Fin n₁) ℝ) :
    lipNumber univ (mlpBlock σ W₁ W₂) ≤ matrixSpectralNorm W₂ * matrixSpectralNorm W₁ :=
  (lipNumber_le_lubLip univ _).trans (lubLip_univ_mlpBlock_le_of_lipschitzWith_one hσ W₁ W₂)

/-- Global `LipschitzWith` bound for `deepMlpBlock d σ W L` with `K`-Lipschitz activation `σ`. -/
theorem lipschitzWith_deepMlpBlock {d : ℕ → ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    ∀ L : ℕ, LipschitzWith
      (K ^ (L - 1) * ∏ k ∈ Finset.range L, Real.toNNReal (matrixSpectralNorm (W k)))
      (deepMlpBlock d σ W L)
  | 0 => by
    rw [show deepMlpBlock d σ W 0 = id from funext (deepMlpBlock_zero d σ W)]
    simpa using LipschitzWith.id
  | 1 => by
    rw [show deepMlpBlock d σ W 1 = linearBlock (W 0) from funext (deepMlpBlock_one d σ W)]
    simpa [Finset.prod_range_one] using lipschitzWith_linearBlock (W 0)
  | L + 2 => by
    have ih := lipschitzWith_deepMlpBlock hσ W (L + 1)
    rw [show deepMlpBlock d σ W (L + 2) =
      linearBlock (W (L + 1)) ∘ elemAct σ ∘ deepMlpBlock d σ W (L + 1) from
        funext (deepMlpBlock_succ_succ d σ W L)]
    have hcomp := (lipschitzWith_linearBlock (W (L + 1))).comp
      ((lipschitzWith_elemAct hσ).comp ih)
    refine hcomp.weaken ?_
    have hsub1 : L + 1 - 1 = L := Nat.add_sub_cancel L 1
    have hsub2 : L + 2 - 1 = L + 1 := rfl
    rw [hsub1, hsub2, pow_succ, Finset.prod_range_succ _ (L + 1)]
    exact le_of_eq (by ring)

/-- Global LUB Lipschitz bound for a depth-`L` MLP with `K`-Lipschitz activation `σ`. -/
theorem lubLip_univ_deepMlpBlock_le_of_lipschitzWith {d : ℕ → ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (L : ℕ) :
    lubLip univ (deepMlpBlock d σ W L) ≤
      (K : ℝ) ^ (L - 1) * ∏ k ∈ Finset.range L, matrixSpectralNorm (W k) := by
  have hnn : 0 ≤ (K : ℝ) ^ (L - 1) * ∏ k ∈ Finset.range L, matrixSpectralNorm (W k) :=
    mul_nonneg (pow_nonneg K.coe_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ matrixSpectralNorm_nonneg (W k))
  refine lubLip_le_of_forall hnn fun x _ y _ ↦ ?_
  have h := (lipschitzWith_deepMlpBlock hσ W L).dist_le_mul x y
  have hprod : ((∏ k ∈ Finset.range L, Real.toNNReal (matrixSpectralNorm (W k)) : ℝ≥0) : ℝ) =
      ∏ k ∈ Finset.range L, matrixSpectralNorm (W k) := by
    rw [NNReal.coe_prod]
    exact Finset.prod_congr rfl fun k _ ↦ Real.coe_toNNReal _ (matrixSpectralNorm_nonneg (W k))
  rw [NNReal.coe_mul, NNReal.coe_pow, hprod] at h
  exact h

/-- **Example 2 (`\label{ex1}`) depth-`L` MLP bound**: for `1`-Lipschitz `σ`,
`L(deepMlpBlock d σ W L) ≤ ∏_{k < L} ‖W_k‖₂`. -/
theorem lubLip_univ_deepMlpBlock_le {d : ℕ → ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (L : ℕ) :
    lubLip univ (deepMlpBlock d σ W L) ≤ ∏ k ∈ Finset.range L, matrixSpectralNorm (W k) := by
  simpa using lubLip_univ_deepMlpBlock_le_of_lipschitzWith hσ W L

/-- Lip-number product bound for a constant-width depth-`L` MLP self-mapping (`1`-Lipschitz `σ`). -/
theorem lipNumber_univ_deepMlpBlock_le {m : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (W : ℕ → Matrix (Fin m) (Fin m) ℝ) (L : ℕ) :
    lipNumber univ (deepMlpBlock (fun _ ↦ m) σ W L) ≤
      ∏ k ∈ Finset.range L, matrixSpectralNorm (W k) :=
  (lipNumber_le_lubLip univ _).trans
    (lubLip_univ_deepMlpBlock_le (d := fun _ ↦ m) hσ W L)

/-- Transpose nilpotent $2 \times 2$ matrix $W_2 = \bigl(\begin{smallmatrix} 0 & 0 \\ 1 & 0
\end{smallmatrix}\bigr)$ paired with `ex1NilpotentMatrix` in the Example 2 counterexample. -/
def ex2NilpotentTranspose : Matrix (Fin 2) (Fin 2) ℝ :=
  ex1NilpotentMatrixᵀ

private lemma mlpBlock_ex2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    mlpBlock relu ex1NilpotentMatrix ex2NilpotentTranspose x =
      WithLp.toLp 2 ![0, relu (x.ofLp 1)] := by
  ext i
  fin_cases i <;>
    simp [mlpBlock_apply, ex1NilpotentMatrix, ex2NilpotentTranspose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

private lemma mlpBlock_ex2_iterate {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin 2)) :
    (mlpBlock relu ex1NilpotentMatrix ex2NilpotentTranspose)^[n] x =
      WithLp.toLp 2 ![0, relu (x.ofLp 1)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => exact mlpBlock_ex2_apply x
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_pos k), mlpBlock_ex2_apply]
    ext i
    fin_cases i
    · rfl
    · simp [relu_of_nonneg (relu_nonneg (x.ofLp 1))]

/-- **Counterexample to spectral-radius product bound in Example 2 (`\label{ex1}`)**:
for `W₁ = ex1NilpotentMatrix` and `W₂ = ex2NilpotentTranspose`, both operator spectral radii
vanish (`ρ(W₁) = ρ(W₂) = 0`), yet `Lip(mlpBlock relu W₁ W₂) = 1 > 0 = ρ(W₂) ρ(W₁)`. -/
theorem counterexample_ex2_spectral_radius_product :
    opSpectralRadius (linearBlockCLM ex1NilpotentMatrix) = 0 ∧
    opSpectralRadius (linearBlockCLM ex2NilpotentTranspose) = 0 ∧
    lipNumber univ (mlpBlock relu ex1NilpotentMatrix ex2NilpotentTranspose) = 1 := by
  have hρ₁ : opSpectralRadius (linearBlockCLM ex1NilpotentMatrix) = 0 :=
    counterexample_ex1_nonnormal_lipNumber.2.1
  have hρ₂ : opSpectralRadius (linearBlockCLM ex2NilpotentTranspose) = 0 := by
    have hsq : ex2NilpotentTranspose * ex2NilpotentTranspose = 0 := by
      rw [ex2NilpotentTranspose, ← Matrix.transpose_mul, ex1NilpotentMatrix_mul_self,
        Matrix.transpose_zero]
    refine le_antisymm ?_ (opSpectralRadius_nonneg _)
    have hle := opSpectralRadius_le_rpow (linearBlockCLM ex2NilpotentTranspose)
      (n := 2) (by norm_num)
    have hpow2 : (linearBlockCLM ex2NilpotentTranspose) ^ 2 = 0 := by
      rw [← linearBlockCLM_pow, sq, hsq]
      ext x i
      simp
    rw [hpow2, norm_zero] at hle
    exact hle.trans_eq (Real.zero_rpow (by positivity))
  set T := mlpBlock relu ex1NilpotentMatrix ex2NilpotentTranspose
  have hW₂_norm : matrixSpectralNorm ex2NilpotentTranspose = 1 := by
    rw [ex2NilpotentTranspose, matrixSpectralNorm_transpose,
      matrixSpectralNorm_ex1NilpotentMatrix]
  have hlip_le : lipNumber univ T ≤ 1 := by
    calc lipNumber univ T
        ≤ matrixSpectralNorm ex2NilpotentTranspose * matrixSpectralNorm ex1NilpotentMatrix :=
          lipNumber_univ_mlpBlock_le lipschitzWith_one_relu _ _
      _ = 1 := by rw [hW₂_norm, matrixSpectralNorm_ex1NilpotentMatrix, mul_one]
  have hlip_ge : 1 ≤ lipNumber univ T := by
    refine le_ciInf fun n ↦ ?_
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_norm : ‖e₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [euclideanSpace_norm_sq, Fin.sum_univ_two]
      norm_num [e₁]
    have hTe₁ : T^[(n : ℕ)] e₁ = e₁ := by
      rw [mlpBlock_ex2_iterate n.pos e₁]
      ext i
      fin_cases i <;> simp [e₁, relu_of_nonneg]
    have hT0 : T^[(n : ℕ)] 0 = 0 := by
      rw [mlpBlock_ex2_iterate n.pos 0]
      ext i
      fin_cases i <;> simp
    have hself : IsLipschitzSelfMap univ T :=
      ⟨mapsTo_univ _ _, isLipschitzOn_mlpBlock lipschitzWith_one_relu univ _ _⟩
    have h1_le_lub : 1 ≤ lubLip univ (T^[(n : ℕ)]) := by
      refine le_lubLip_of_mul_dist_le (hself.iterate n).2 (mem_univ e₁) (mem_univ 0)
        (by simp [he₁_norm]) ?_
      rw [hTe₁, hT0, one_mul]
    calc (1 : ℝ) = 1 ^ (1 / ((n : ℕ) : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (lubLip univ (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ)) :=
          Real.rpow_le_rpow zero_le_one h1_le_lub (by positivity)
  exact ⟨hρ₁, hρ₂, le_antisymm hlip_le hlip_ge⟩

end MlpBlock

/-! ### 3. Example 5 & Appendix A.2.2 (`\label{ex6}`, `\label{layernorm}`): LayerNorm -/

section LayerNorm

/-- Coordinatewise supremum norm `‖γ‖_∞ = max_i |γ_i|` on `EuclideanSpace ℝ (Fin d)` (`0` when
`d = 0`). -/
def vecInfNorm {d : ℕ} (γ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((Finset.univ : Finset (Fin d)).sup fun i ↦ ‖γ.ofLp i‖₊) : ℝ≥0)

lemma vecInfNorm_def {d : ℕ} (γ : EuclideanSpace ℝ (Fin d)) :
    vecInfNorm γ = (((Finset.univ : Finset (Fin d)).sup fun i ↦ ‖γ.ofLp i‖₊) : ℝ≥0) :=
  rfl

/-- `vecInfNorm γ` is always nonnegative. -/
theorem vecInfNorm_nonneg {d : ℕ} (γ : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecInfNorm γ :=
  NNReal.coe_nonneg _

/-- `@[simp]` evaluation `vecInfNorm 0 = 0`. -/
@[simp]
theorem vecInfNorm_zero {d : ℕ} : vecInfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [vecInfNorm_def]

/-- Every coordinate satisfies `|γ_i| ≤ vecInfNorm γ`. -/
theorem abs_ofLp_le_vecInfNorm {d : ℕ} (γ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |γ.ofLp i| ≤ vecInfNorm γ := by
  have hle : ‖γ.ofLp i‖₊ ≤ (Finset.univ : Finset (Fin d)).sup fun j ↦ ‖γ.ofLp j‖₊ :=
    Finset.le_sup (f := fun j : Fin d ↦ ‖γ.ofLp j‖₊) (Finset.mem_univ i)
  have hle_real : ((‖γ.ofLp i‖₊ : ℝ≥0) : ℝ) ≤ vecInfNorm γ := by
    rw [vecInfNorm_def]
    exact_mod_cast hle
  simpa only [coe_nnNorm, Real.norm_eq_abs] using hle_real

/-- Coordinatewise Hadamard multiplication bound `‖γ ⊙ u‖₂ ≤ ‖γ‖_∞ ‖u‖₂`. -/
theorem norm_hadamard_le_vecInfNorm_mul {d : ℕ} (γ u : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 fun i ↦ γ.ofLp i * u.ofLp i : EuclideanSpace ℝ (Fin d))‖ ≤
      vecInfNorm γ * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (vecInfNorm_nonneg γ) (norm_nonneg u))).mp ?_
  rw [euclideanSpace_norm_sq, mul_pow, euclideanSpace_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := abs_ofLp_le_vecInfNorm γ i
  have hsq : (γ.ofLp i) ^ 2 ≤ (vecInfNorm γ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  exact (mul_pow (γ.ofLp i) (u.ofLp i) 2).trans_le
    (mul_le_mul_of_nonneg_right hsq (sq_nonneg (u.ofLp i)))

/-- **Uniform Euclidean output bound for `layerNorm`** (`\label{prelayernorm}`, line 2375):
for all `x ∈ ℝ^d` and `ε > 0`, `‖LN(x)‖₂ ≤ ‖γ‖_∞ √d + ‖β‖₂`. -/
theorem norm_layerNorm_le {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖layerNorm γ β ε x‖ ≤ vecInfNorm γ * Real.sqrt (d : ℝ) + ‖β‖ := by
  have hsplit : layerNorm γ β ε x =
      (WithLp.toLp 2 fun i ↦ γ.ofLp i * (layerNorm0 ε x).ofLp i) + β := by
    ext i
    simp [layerNorm_ofLp_apply]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ ‖β‖)
  exact (norm_hadamard_le_vecInfNorm_mul γ (layerNorm0 ε x)).trans
    (mul_le_mul_of_nonneg_left (norm_layerNorm0_le_sqrt hε x) (vecInfNorm_nonneg γ))

/-- **Uniform Frobenius output bound for `rowLayerNorm`** on `TokenMatrix N d`:
for all `X ∈ ℝ^{N × d}` and `ε > 0`, `‖rowLayerNorm γ β ε X‖_F ≤ √N (‖γ‖_∞ √d + ‖β‖₂)`. -/
theorem norm_rowLayerNorm_le {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (X : TokenMatrix N d) :
    ‖rowLayerNorm (N := N) γ β ε X‖ ≤
      Real.sqrt (N : ℝ) * (vecInfNorm γ * Real.sqrt (d : ℝ) + ‖β‖) := by
  set R := vecInfNorm γ * Real.sqrt (d : ℝ) + ‖β‖
  have hR_nn : 0 ≤ R :=
    add_nonneg (mul_nonneg (vecInfNorm_nonneg γ) (Real.sqrt_nonneg _)) (norm_nonneg β)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR_nn)).mp ?_
  rw [tokenMatrix_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc ∑ i : Fin N, ‖(rowLayerNorm (N := N) γ β ε X).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin N, R ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_layerNorm_le γ β hε (X.ofLp i)) 2
    _ = (N : ℝ) * R ^ 2 := by simp

/-- `rowLayerNorm` maps all of `TokenMatrix N d` into a fixed closed Frobenius ball. -/
theorem mapsTo_rowLayerNorm_closedBall {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    MapsTo (rowLayerNorm (N := N) γ β ε) univ
      (closedBall 0 (Real.sqrt (N : ℝ) * (vecInfNorm γ * Real.sqrt (d : ℝ) + ‖β‖))) :=
  fun X _ ↦ by simpa [mem_closedBall_zero_iff] using norm_rowLayerNorm_le γ β hε X

private lemma layerNormMean_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    layerNormMean x = (d : ℝ)⁻¹ * ∑ i : Fin d, x.ofLp i :=
  rfl

private lemma layerNormVar_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    layerNormVar x = (d : ℝ)⁻¹ * ∑ i : Fin d, (x.ofLp i - layerNormMean x) ^ 2 :=
  rfl

/-- Zero-mean centering projection `P(x) = x - μ(x) 1` as a continuous linear endomorphism. -/
def layerNormCenterCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i ↦ x.ofLp i - layerNormMean x
      map_add' x y := by
        ext i
        simp only [PiLp.add_apply, layerNormMean_def, Finset.sum_add_distrib]
        ring
      map_smul' c x := by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, layerNormMean_def,
          ← Finset.mul_sum]
        ring }

@[simp]
theorem layerNormCenterCLM_ofLp_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (layerNormCenterCLM d x).ofLp i = x.ofLp i - layerNormMean x :=
  rfl

private lemma sum_layerNormCenterCLM_eq_zero {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (layerNormCenterCLM d x).ofLp i = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [layerNormCenterCLM_ofLp_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, layerNormMean_def]
  rw [mul_inv_cancel_left₀ hd_ne, sub_self]

private lemma inner_layerNormCenterCLM_right {d : ℕ} (hd : 0 < d)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪layerNormCenterCLM d x, layerNormCenterCLM d v⟫_ℝ = ⟪layerNormCenterCLM d x, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, layerNormCenterCLM_ofLp_apply]
  have hsplit : ∑ i : Fin d, (v.ofLp i - layerNormMean v) * (x.ofLp i - layerNormMean x) =
      (∑ i : Fin d, v.ofLp i * (x.ofLp i - layerNormMean x)) -
        layerNormMean v * ∑ i : Fin d, (layerNormCenterCLM d x).ofLp i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [layerNormCenterCLM_ofLp_apply]; ring
  rw [hsplit, sum_layerNormCenterCLM_eq_zero hd x, mul_zero, sub_zero]

private lemma norm_layerNormCenterCLM_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖layerNormCenterCLM d x‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim x 0]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
  have hsum_x : ∑ i : Fin d, x.ofLp i = (d : ℝ) * layerNormMean x := by
    rw [layerNormMean_def, mul_inv_cancel_left₀ hd_ne]
  have hid : ‖layerNormCenterCLM d x‖ ^ 2 + (d : ℝ) * (layerNormMean x) ^ 2 = ‖x‖ ^ 2 := by
    rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq]
    have hexp : ∑ i : Fin d, ((layerNormCenterCLM d x).ofLp i) ^ 2 =
        (∑ i : Fin d, (x.ofLp i) ^ 2) - 2 * layerNormMean x * (∑ i : Fin d, x.ofLp i) +
          (d : ℝ) * (layerNormMean x) ^ 2 := by
      have hcongr : ∑ i : Fin d, ((layerNormCenterCLM d x).ofLp i) ^ 2 =
          ∑ i : Fin d, ((x.ofLp i) ^ 2 - 2 * layerNormMean x * x.ofLp i +
            (layerNormMean x) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [layerNormCenterCLM_ofLp_apply]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsum_x]
    ring
  nlinarith [sq_nonneg (layerNormMean x), show (0 : ℝ) ≤ d from Nat.cast_nonneg d]

/-- Exact Fréchet Jacobian of `layerNorm0 ε` at `x ∈ ℝ^d` (`\label{layernorm}`, line 2221):
$J(x) v = \sigma_\varepsilon(x)^{-1}\bigl(P v - (d\,\sigma_\varepsilon(x)^2)^{-1}
\langle x_c, v\rangle x_c\bigr)$. -/
def layerNorm0Jacobian {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let P := layerNormCenterCLM d
  let xc := P x
  let s := layerNormStd ε x
  s⁻¹ • (P - ((d : ℝ) * s ^ 2)⁻¹ • (innerSL ℝ xc).smulRight xc)

@[simp]
theorem layerNorm0Jacobian_apply {d : ℕ} (ε : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    layerNorm0Jacobian ε x v =
      (layerNormStd ε x)⁻¹ • (layerNormCenterCLM d v -
        (((d : ℝ) * (layerNormStd ε x) ^ 2)⁻¹ * ⟪layerNormCenterCLM d x, v⟫_ℝ) •
          layerNormCenterCLM d x) := by
  simp [layerNorm0Jacobian, smul_apply, sub_eq_add_neg, add_apply, smul_smul, mul_assoc]

/-- **Exact Fréchet derivative of `layerNorm0 ε`** (`\label{layernorm}`, lines 2219–2225). -/
theorem hasFDerivAt_layerNorm0 {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (layerNorm0 ε) (layerNorm0Jacobian ε x) x := by
  set P := layerNormCenterCLM d
  set s := layerNormStd ε x
  have hs_pos : 0 < s := layerNormStd_pos hε x
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hvar_pos : 0 < layerNormVar x + ε :=
    add_pos_of_nonneg_of_pos (layerNormVar_nonneg x) hε
  have hvar_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ layerNormVar y + ε) =
      fun y ↦ (d : ℝ)⁻¹ * ⟪P y, P y⟫_ℝ + ε := by
    funext y
    rw [real_inner_self_eq_norm_sq, euclideanSpace_norm_sq, layerNormVar_def]
    rfl
  have hinner_fd : HasFDerivAt (fun y ↦ ⟪P y, P y⟫_ℝ) ((2 : ℝ) • innerSL ℝ (P x)) x := by
    refine (P.hasFDerivAt.inner ℝ P.hasFDerivAt).congr_fderiv ?_
    ext v
    have hPv' : ⟪P x, P v⟫_ℝ = ⟪P x, v⟫_ℝ := inner_layerNormCenterCLM_right hd x v
    have hPv : ⟪P v, P x⟫_ℝ = ⟪P x, v⟫_ℝ := (real_inner_comm (P x) (P v)).trans hPv'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]
    rw [hPv', hPv]
    ring
  have hvar_fd : HasFDerivAt (fun y ↦ layerNormVar y + ε)
      ((2 * (d : ℝ)⁻¹) • innerSL ℝ (P x)) x := by
    rw [hvar_eq]
    simpa [smul_smul, mul_comm] using (hinner_fd.const_mul (d : ℝ)⁻¹).add_const ε
  have hstd_fd : HasFDerivAt (layerNormStd ε) (((d : ℝ) * s)⁻¹ • innerSL ℝ (P x)) x := by
    refine ((Real.hasDerivAt_sqrt hvar_pos.ne').comp_hasFDerivAt x hvar_fd).congr_fderiv ?_
    ext v
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul]
    rw [← show s = Real.sqrt (layerNormVar x + ε) from rfl]
    field_simp [hs_pos.ne', hd_ne]
  have hinv_fd : HasFDerivAt (fun y ↦ (layerNormStd ε y)⁻¹)
      (-(((d : ℝ) * s ^ 3)⁻¹) • innerSL ℝ (P x)) x := by
    refine ((hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt x hstd_fd).congr_fderiv ?_
    ext v
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul]
    field_simp [hs_pos.ne', hd_ne]
  have hln0_eq : layerNorm0 ε = fun y ↦ (layerNormStd ε y)⁻¹ • P y := by
    funext y
    ext i
    simp [P, layerNorm0_ofLp_apply, div_eq_inv_mul]
  rw [hln0_eq]
  refine (hinv_fd.smul P.hasFDerivAt).congr_fderiv ?_
  ext v i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    coe_innerSL_apply, layerNorm0Jacobian_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  rw [← show s = layerNormStd ε x from rfl, ← show P = layerNormCenterCLM d from rfl]
  field_simp [hs_pos.ne', hd_ne]
  ring

/-- Operator norm bound `‖layerNorm0Jacobian ε x‖ ≤ (√ε)⁻¹` (`\label{layernorm}`, line 2252). -/
theorem norm_layerNorm0Jacobian_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖layerNorm0Jacobian ε x‖ ≤ (Real.sqrt ε)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (layerNorm0Jacobian ε x).opNorm_le_bound (inv_nonneg.mpr hsqrt_pos.le) fun v ↦ ?_
    simp [Subsingleton.elim v 0]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set P := layerNormCenterCLM d
  set xc := P x
  set s := layerNormStd ε x
  have hs_pos : 0 < s := layerNormStd_pos hε x
  have hds_pos : 0 < (d : ℝ) * s ^ 2 := mul_pos hd_pos (sq_pos_of_pos hs_pos)
  have hds_eq : (d : ℝ) * s ^ 2 = ‖xc‖ ^ 2 + (d : ℝ) * ε := by
    have hvar_pos : 0 ≤ layerNormVar x + ε := add_nonneg (layerNormVar_nonneg x) hε.le
    rw [show s = Real.sqrt (layerNormVar x + ε) from rfl, Real.sq_sqrt hvar_pos, mul_add,
      layerNormVar_def, mul_inv_cancel_left₀ hd_pos.ne', euclideanSpace_norm_sq]
    rfl
  refine (layerNorm0Jacobian ε x).opNorm_le_bound (inv_nonneg.mpr hsqrt_pos.le) fun v ↦ ?_
  set w := P v
  set c := ((d : ℝ) * s ^ 2)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr hds_pos.le
  have hc_norm : c * ‖xc‖ ^ 2 ≤ 1 := by
    rw [le_iff_exists_nonneg_add]
    refine ⟨((d : ℝ) * ε) / ((d : ℝ) * s ^ 2), div_nonneg (mul_pos hd_pos hε).le hds_pos.le, ?_⟩
    dsimp only [c]
    rw [inv_mul_eq_div, ← add_div, ← hds_eq, div_self hds_pos.ne']
  have hM_sq : ‖w - (c * ⟪xc, v⟫_ℝ) • xc‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hw_inner : ⟪xc, v⟫_ℝ = ⟪xc, w⟫_ℝ := (inner_layerNormCenterCLM_right hd x v).symm
    rw [hw_inner, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm w xc]
    have hnonneg : 0 ≤ c * (2 - c * ‖xc‖ ^ 2) * ⟪w, xc⟫_ℝ ^ 2 :=
      mul_nonneg (mul_nonneg hc_nn (by linarith)) (sq_nonneg _)
    nlinarith [sq_nonneg ⟪w, xc⟫_ℝ]
  have hM_le_v : ‖w - (c * ⟪xc, v⟫_ℝ) • xc‖ ≤ ‖v‖ :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).mp hM_sq).trans (norm_layerNormCenterCLM_le v)
  have hsinv_le : s⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
    inv_anti₀ hsqrt_pos (sqrt_le_layerNormStd x)
  rw [layerNorm0Jacobian_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  exact mul_le_mul hsinv_le hM_le_v (norm_nonneg _) (inv_nonneg.mpr hsqrt_pos.le)

/-- Operator norm bound `‖fderiv ℝ (layerNorm0 ε) x‖ ≤ (√ε)⁻¹` for all `x ∈ ℝ^d` (`ε > 0`). -/
theorem norm_fderiv_layerNorm0_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (layerNorm0 ε) x‖ ≤ (Real.sqrt ε)⁻¹ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (fderiv ℝ (layerNorm0 ε) x).opNorm_le_bound
      (inv_nonneg.mpr (Real.sqrt_nonneg ε)) fun v ↦ ?_
    simp [Subsingleton.elim v 0]
  rw [(hasFDerivAt_layerNorm0 hd hε x).fderiv]
  exact norm_layerNorm0Jacobian_le hε x

/-- `layerNorm0 ε` is globally Lipschitz with constant `(√ε)⁻¹` whenever `0 < ε`. -/
theorem lipschitzWith_layerNorm0 {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (Real.sqrt ε)⁻¹) (layerNorm0 (d := d) ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim x y]
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr (Real.sqrt_nonneg ε))]
  simpa only [norm_sub_rev] using
    (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hasFDerivAt_layerNorm0 hd hε z).differentiableAt)
      (fun z _ ↦ norm_fderiv_layerNorm0_le hε z) (mem_univ x) (mem_univ y)

/-- Global LUB Lipschitz bound `L(layerNorm0 ε) ≤ (√ε)⁻¹` (`ε > 0`). -/
theorem lubLip_univ_layerNorm0_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    lubLip univ (layerNorm0 (d := d) ε) ≤ (Real.sqrt ε)⁻¹ := by
  have hnn : 0 ≤ (Real.sqrt ε)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg ε)
  refine lubLip_le_of_forall hnn fun x _ y _ ↦ ?_
  simpa [Real.coe_toNNReal _ hnn] using (lipschitzWith_layerNorm0 hε).dist_le_mul x y

/-- `layerNorm γ β ε` is globally Lipschitz with constant `‖γ‖_∞ / √ε` whenever `0 < ε`. -/
theorem lipschitzWith_layerNorm {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (vecInfNorm γ / Real.sqrt ε)) (layerNorm γ β ε) := by
  have hnn : 0 ≤ vecInfNorm γ / Real.sqrt ε :=
    div_nonneg (vecInfNorm_nonneg γ) (Real.sqrt_nonneg ε)
  have hnn_inv : 0 ≤ (Real.sqrt ε)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg ε)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hnn]
  have hdiff : layerNorm γ β ε x - layerNorm γ β ε y =
      WithLp.toLp 2 fun i ↦ γ.ofLp i * (layerNorm0 ε x - layerNorm0 ε y).ofLp i := by
    ext i
    simp only [PiLp.sub_apply, layerNorm_ofLp_apply]
    ring
  rw [hdiff]
  calc ‖(WithLp.toLp 2 fun i ↦ γ.ofLp i * (layerNorm0 ε x - layerNorm0 ε y).ofLp i :
          EuclideanSpace ℝ (Fin d))‖
      ≤ vecInfNorm γ * ‖layerNorm0 ε x - layerNorm0 ε y‖ :=
        norm_hadamard_le_vecInfNorm_mul γ _
    _ ≤ vecInfNorm γ * ((Real.sqrt ε)⁻¹ * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (vecInfNorm_nonneg γ)
        simpa [dist_eq_norm, Real.coe_toNNReal _ hnn_inv] using
          (lipschitzWith_layerNorm0 hε).dist_le_mul x y
    _ = (vecInfNorm γ / Real.sqrt ε) * ‖x - y‖ := by rw [div_eq_mul_inv, mul_assoc]

/-- **Example 5 (`\label{ex6}`) LUB Lipschitz bound**: `L(layerNorm γ β ε) ≤ ‖γ‖_∞ / √ε`. -/
theorem lubLip_univ_layerNorm_le {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    lubLip univ (layerNorm γ β ε) ≤ vecInfNorm γ / Real.sqrt ε := by
  have hnn : 0 ≤ vecInfNorm γ / Real.sqrt ε :=
    div_nonneg (vecInfNorm_nonneg γ) (Real.sqrt_nonneg ε)
  refine lubLip_le_of_forall hnn fun x _ y _ ↦ ?_
  simpa [Real.coe_toNNReal _ hnn] using (lipschitzWith_layerNorm γ β hε).dist_le_mul x y

/-- **Example 5 (`\label{ex6}`) Lip-number bound**: `Lip(layerNorm γ β ε) ≤ ‖γ‖_∞ / √ε`. -/
theorem lipNumber_univ_layerNorm_le {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    lipNumber univ (layerNorm γ β ε) ≤ vecInfNorm γ / Real.sqrt ε :=
  (lipNumber_le_lubLip univ _).trans (lubLip_univ_layerNorm_le γ β hε)

/-- `rowLayerNorm γ β ε` on `TokenMatrix N d` is globally Lipschitz with constant `‖γ‖_∞ / √ε`. -/
theorem lipschitzWith_rowLayerNorm {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (vecInfNorm γ / Real.sqrt ε))
      (rowLayerNorm (N := N) γ β ε) :=
  lipschitzWith_rowMap (lipschitzWith_layerNorm γ β hε)

/-- Global LUB Lipschitz bound `L(rowLayerNorm γ β ε) ≤ ‖γ‖_∞ / √ε` on `TokenMatrix N d`. -/
theorem lubLip_univ_rowLayerNorm_le {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    lubLip univ (rowLayerNorm (N := N) γ β ε) ≤ vecInfNorm γ / Real.sqrt ε := by
  have hnn : 0 ≤ vecInfNorm γ / Real.sqrt ε :=
    div_nonneg (vecInfNorm_nonneg γ) (Real.sqrt_nonneg ε)
  refine lubLip_le_of_forall hnn fun X _ Y _ ↦ ?_
  simpa [Real.coe_toNNReal _ hnn] using (lipschitzWith_rowLayerNorm γ β hε).dist_le_mul X Y

/-- Global Lip-number bound `Lip(rowLayerNorm γ β ε) ≤ ‖γ‖_∞ / √ε` on `TokenMatrix N d`. -/
theorem lipNumber_univ_rowLayerNorm_le {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    lipNumber univ (rowLayerNorm (N := N) γ β ε) ≤ vecInfNorm γ / Real.sqrt ε :=
  (lipNumber_le_lubLip univ _).trans (lubLip_univ_rowLayerNorm_le γ β hε)

end LayerNorm

/-! ### 4. Lemma A.2 (`\label{ssss}`): Strict Accretivity vs. Weak Accretivity for Residuals -/

section ResidualAccretivity

/-- Scaling identity `m_D(I - (I + α F)) = α m_D(-F)` for `α ≥ 0` on nontrivial `D`. -/
theorem dahlquistNumber_id_sub_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : D.Nontrivial) {F : E → E} (hF : IsLipschitzOn D F) {α : ℝ} (hα : 0 ≤ α) :
    dahlquistNumber D (fun x ↦ x - (x + α • F x)) = α * dahlquistNumber D (-F) := by
  have hneg : IsLipschitzOn D (-F) := by
    rcases hF with ⟨K, hK⟩
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simpa [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] using hK.dist_le_mul x hx y hy
  have hfn : (fun x : E ↦ x - (x + α • F x)) = α • (-F) := by
    ext x
    simp
  rw [hfn, dahlquistNumber_smul_nonneg hD hneg hα]

/-- **Sharp Lemma A.2 (`\label{ssss}`)**: if `D` is nontrivial, `F : E → E` is Lipschitz on `D`,
and `-F` is strictly accretive on `D` (`0 < dahlquistNumber D (-F)`), then there exists `δ > 0`
such that for all `α ∈ (0, δ)`, `lubLip D (fun x ↦ x + α • F x) < 1` (and whenever `I + α F` maps
`D` into `D`, `lipNumber D (fun x ↦ x + α • F x) < 1`). -/
theorem exists_residual_lubLip_lt_one_of_dahlquistNumber_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD : D.Nontrivial) {F : E → E} (hF : IsLipschitzOn D F)
    (hm : 0 < dahlquistNumber D (-F)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Ioo (0 : ℝ) δ,
      lubLip D (fun x ↦ x + α • F x) < 1 ∧
        (MapsTo (fun x ↦ x + α • F x) D D → lipNumber D (fun x ↦ x + α • F x) < 1) := by
  have hneg : IsLipschitzOn D (-F) := by
    rcases hF with ⟨K, hK⟩
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simpa [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] using hK.dist_le_mul x hx y hy
  have htend := (tendsto_dahlquist_quotient hD hneg).1
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), dahlquistNumber D (-F) / 2 < dahlquistQuotient D (-F) α :=
    htend.eventually (lt_mem_nhds (half_lt_self hm))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun α ⟨hα_pos, hα_lt⟩ ↦ ?_⟩
  have hdist : dist α 0 < δ := by simpa [Real.dist_eq, abs_of_pos hα_pos] using hα_lt
  have hgt : dahlquistNumber D (-F) / 2 < dahlquistQuotient D (-F) α :=
    hδ hdist (mem_Ioi.mpr hα_pos)
  rw [dahlquistQuotient_neg, lt_div_iff₀ hα_pos] at hgt
  have hlub_lt : lubLip D (fun x ↦ x + α • F x) < 1 := by
    have hpos_prod : 0 < dahlquistNumber D (-F) / 2 * α := mul_pos (half_pos hm) hα_pos
    linarith
  exact ⟨hlub_lt, fun _ ↦ (lipNumber_le_lubLip D _).trans_lt hlub_lt⟩

/-- Skew-symmetric $90^\circ$ rotation $F(x_0, x_1) = (-x_1, x_0)$ on $\mathbb{R}^2$. -/
def skewRot2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0]

private lemma dist_residual_skewRot2D (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (x + α • skewRot2D x) (y + α • skewRot2D y) = Real.sqrt (1 + α ^ 2) * dist x y := by
  have hpos : 0 ≤ 1 + α ^ 2 := by positivity
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hpos, euclideanSpace_norm_sq, euclideanSpace_norm_sq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, skewRot2D,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma dist_iterate_residual_skewRot2D (α : ℝ) :
    ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin 2)),
      dist ((fun z ↦ z + α • skewRot2D z)^[n] x) ((fun z ↦ z + α • skewRot2D z)^[n] y) =
        Real.sqrt (1 + α ^ 2) ^ n * dist x y
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      dist_residual_skewRot2D α, dist_iterate_residual_skewRot2D α n x y, ← mul_assoc,
      ← pow_succ']

private lemma lubLip_univ_residual_skewRot2D (α : ℝ) :
    lubLip univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + α • skewRot2D x) =
      Real.sqrt (1 + α ^ 2) := by
  refine le_antisymm
    (lubLip_le_of_forall (Real.sqrt_nonneg _) fun x _ y _ ↦
      (dist_residual_skewRot2D α x y).le) ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : 0 < dist e₀ 0 := by
    rw [dist_zero_right]
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [euclideanSpace_norm_sq, Fin.sum_univ_two]
      norm_num [e₀]
    nlinarith [norm_nonneg e₀]
  have hlip : IsLipschitzOn univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + α • skewRot2D x) := by
    rw [isLipschitzOn_iff_exists_real]
    exact ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _, fun x _ y _ ↦
      (dist_residual_skewRot2D α x y).le⟩
  exact le_lubLip_of_mul_dist_le hlip (mem_univ e₀) (mem_univ 0) he₀
    (dist_residual_skewRot2D α e₀ 0).ge

/-- **Counterexample to Lemma A.2 (`\label{ssss}`) under weak accretivity**:
`skewRot2D` satisfies `dahlquistNumber univ (-skewRot2D) = 0` (so `m(I - T) = 0 ≥ 0`), yet for
every `α > 0`, `lubLip univ (I + α • skewRot2D) = lipNumber univ (I + α • skewRot2D) =
√(1 + α²) > 1`. -/
theorem counterexample_lemma_ssss_weak_accretivity :
    IsLipschitzOn univ skewRot2D ∧
    dahlquistNumber univ (-skewRot2D) = 0 ∧
    ∀ α > 0,
      dahlquistNumber univ (fun x ↦ x - (x + α • skewRot2D x)) = 0 ∧
      lubLip univ (fun x ↦ x + α • skewRot2D x) = Real.sqrt (1 + α ^ 2) ∧
      lipNumber univ (fun x ↦ x + α • skewRot2D x) = Real.sqrt (1 + α ^ 2) ∧
      1 < lipNumber univ (fun x ↦ x + α • skewRot2D x) := by
  have hF_lip : IsLipschitzOn univ skewRot2D := by
    rw [isLipschitzOn_iff_exists_real]
    refine ⟨1, zero_le_one, fun x _ y _ ↦ ?_⟩
    rw [one_mul, dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, skewRot2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact le_of_eq (by ring)
  have hneg_lip : IsLipschitzOn univ (-skewRot2D) := by
    rcases hF_lip with ⟨K, hK⟩
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simpa [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] using hK.dist_le_mul x hx y hy
  have huniv_nt : (univ : Set (EuclideanSpace ℝ (Fin 2))).Nontrivial :=
    ⟨WithLp.toLp 2 ![1, 0], mem_univ _, 0, mem_univ _, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      norm_num at h0⟩
  have hm0 : dahlquistNumber univ (-skewRot2D) = 0 := by
    have ht1 := (tendsto_dahlquist_quotient huniv_nt hneg_lip).1
    have hcont : ContinuousAt (fun h : ℝ ↦ -h / (1 + Real.sqrt (1 + h ^ 2))) 0 := by
      refine ContinuousAt.div continuous_id.neg.continuousAt ?_ (by norm_num)
      exact continuousAt_const.add
        ((continuous_const.add (continuous_pow 2)).sqrt.continuousAt)
    have ht2 : Tendsto (fun h : ℝ ↦ -h / (1 + Real.sqrt (1 + h ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : dahlquistQuotient univ (-skewRot2D) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ -h / (1 + Real.sqrt (1 + h ^ 2)) := by
      refine eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_
      rw [dahlquistQuotient_neg, lubLip_univ_residual_skewRot2D h]
      have hden_pos : 0 < 1 + Real.sqrt (1 + h ^ 2) := by positivity
      rw [div_eq_div_iff hh.ne' hden_pos.ne']
      have hsq : Real.sqrt (1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  refine ⟨hF_lip, hm0, fun α hα ↦ ?_⟩
  have hm_res : dahlquistNumber univ (fun x ↦ x - (x + α • skewRot2D x)) = 0 := by
    rw [dahlquistNumber_id_sub_residual huniv_nt hF_lip hα.le, hm0, mul_zero]
  set Tα := fun x : EuclideanSpace ℝ (Fin 2) ↦ x + α • skewRot2D x
  have hTα_self : IsLipschitzSelfMap univ Tα :=
    ⟨mapsTo_univ _ _, by
      rw [isLipschitzOn_iff_exists_real]
      exact ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _, fun x _ y _ ↦
        (dist_residual_skewRot2D α x y).le⟩⟩
  have hlub_n : ∀ n : ℕ, 0 < n → lubLip univ (Tα^[n]) = Real.sqrt (1 + α ^ 2) ^ n := fun n _ ↦ by
    refine le_antisymm
      (lubLip_le_of_forall (by positivity) fun x _ y _ ↦
        (dist_iterate_residual_skewRot2D α n x y).le) ?_
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : 0 < dist e₀ 0 := by
      rw [dist_zero_right]
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [euclideanSpace_norm_sq, Fin.sum_univ_two]
        norm_num [e₀]
      nlinarith [norm_nonneg e₀]
    exact le_lubLip_of_mul_dist_le (hTα_self.iterate n).2 (mem_univ e₀) (mem_univ 0) he₀
      (dist_iterate_residual_skewRot2D α n e₀ 0).ge
  have hlip_eq : lipNumber univ Tα = Real.sqrt (1 + α ^ 2) := by
    have ht1 := tendsto_lubLip_iterate_rpow hTα_self
    have hev : (fun n : ℕ ↦ (lubLip univ (Tα^[n])) ^ (1 / (n : ℝ))) =ᶠ[atTop]
        fun _ ↦ Real.sqrt (1 + α ^ 2) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hlub_n n hn, one_div, Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) hn.ne']
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev.symm)
  have hgt1 : 1 < Real.sqrt (1 + α ^ 2) := calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + α ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  exact ⟨hm_res, lubLip_univ_residual_skewRot2D α, hlip_eq, hlip_eq ▸ hgt1⟩

end ResidualAccretivity

end Papers.arxiv_2604_24037
