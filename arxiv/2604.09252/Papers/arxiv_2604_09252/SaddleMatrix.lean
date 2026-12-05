module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit,
Efe C. Balta, and John Lygeros, "A Unified Control-Theoretic Framework for Saddle-Point
Dynamics in Constrained Optimization", arXiv:2604.09252 (v2),
https://arxiv.org/abs/2604.09252. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Contraction

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Scaled Saddle Matrices, Block Lyapunov Metrics, and Contractivity LMIs

This module formalizes the block saddle-point matrix analysis from the appendix of Veronica
Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros, *"A Unified Control-Theoretic Framework
for Saddle-Point Dynamics in Constrained Optimization"* (`arXiv:2604.09252v2`), together with a
subspace-refined metric reduction handling derivative-gain metrics $M = I_n + k_d A^\top A$ even
when $m < n$:

1. **Definitions and block algebraic identities**: `Papers.arxiv_2604_09252.scaledSaddleMatrix`,
   `Papers.arxiv_2604_09252.saddleLyapunovMatrix`, `Papers.arxiv_2604_09252.saddleAlpha`,
   `Papers.arxiv_2604_09252.saddleRate`, symmetry of the Lyapunov matrix, and the block
   quadratic-form expansion `Papers.arxiv_2604_09252.dotProduct_saddleLyapunovMatrix_mulVec`.
2. **Loewner and rank helpers**: Gram transposition bound
   `Papers.arxiv_2604_09252.transpose_mul_self_le_of_mul_transpose_le`, full-row-rank dimension
   inequality `Papers.arxiv_2604_09252.row_le_col_of_pos_le_mul_transpose`, and the quadratic
   Loewner bound `Papers.arxiv_2604_09252.sq_le_smul_of_posSemidef_le_smul`.
3. **General saddle contractivity LMI**: positive definiteness of the block Lyapunov matrix
   `Papers.arxiv_2604_09252.posDef_saddleLyapunovMatrix`, the contractivity LMI
   `Papers.arxiv_2604_09252.saddle_contractivity_lmi`, and the $P$-weighted logarithmic norm bound
   `Papers.arxiv_2604_09252.weightedLogNorm_scaledSaddleMatrix_le`.
4. **Subspace-refined metric theorem ($M = I_n + k_d A^\top A$, $0 \le k_d$)**: when $m < n$ and
   $k_d > 0$, the eigenvalues of $M$ on $\ker A$ stay at $1 < 1 + k_d a_{\min}$; using the
   orthogonal projection $P_A = A^\top (A A^\top)^{-1} A$ and modified metric
   $\tilde{M} = m_{\min}(I_n - P_A) + P_A + k_d A^\top A$ (which preserves $P S$ and satisfies
   $P \preceq \tilde{P}$), we establish
   `Papers.arxiv_2604_09252.posDef_saddleLyapunovMatrix_one_add_smul`,
   `Papers.arxiv_2604_09252.saddle_contractivity_lmi_one_add_smul`, and
   `Papers.arxiv_2604_09252.weightedLogNorm_scaledSaddleMatrix_one_add_smul_le`, tightening
   $m_{\min} = 1$ in `arXiv:2604.09252v2` to $1 + k_d a_{\min}$ for all $m \le n$.

## Main declarations

- `Papers.arxiv_2604_09252.scaledSaddleMatrix`, `Papers.arxiv_2604_09252.saddleLyapunovMatrix`,
  `Papers.arxiv_2604_09252.saddleAlpha`, `Papers.arxiv_2604_09252.saddleRate`.
- `Papers.arxiv_2604_09252.isSymm_saddleLyapunovMatrix`,
  `Papers.arxiv_2604_09252.dotProduct_saddleLyapunovMatrix_mulVec`.
- `Papers.arxiv_2604_09252.transpose_mul_self_le_of_mul_transpose_le`,
  `Papers.arxiv_2604_09252.row_le_col_of_pos_le_mul_transpose`,
  `Papers.arxiv_2604_09252.sq_le_smul_of_posSemidef_le_smul`.
- `Papers.arxiv_2604_09252.posDef_saddleLyapunovMatrix`,
  `Papers.arxiv_2604_09252.saddle_contractivity_lmi`,
  `Papers.arxiv_2604_09252.saddle_contractivity_lmi_iff_weightedLogNorm`,
  `Papers.arxiv_2604_09252.weightedLogNorm_scaledSaddleMatrix_le`.
- `Papers.arxiv_2604_09252.posDef_saddleLyapunovMatrix_one_add_smul`,
  `Papers.arxiv_2604_09252.saddle_contractivity_lmi_one_add_smul`,
  `Papers.arxiv_2604_09252.weightedLogNorm_scaledSaddleMatrix_one_add_smul_le`.

## Source correspondence

- `\label{apx:log_norm_of_saddle_matrix}`, `\label{lemma:saddle-matrices_general}`:
  `Papers.arxiv_2604_09252.scaledSaddleMatrix`, `Papers.arxiv_2604_09252.saddleLyapunovMatrix`,
  `Papers.arxiv_2604_09252.saddleAlpha`, `Papers.arxiv_2604_09252.saddleRate`,
  `Papers.arxiv_2604_09252.posDef_saddleLyapunovMatrix`,
  `Papers.arxiv_2604_09252.saddle_contractivity_lmi`,
  `Papers.arxiv_2604_09252.saddle_contractivity_lmi_iff_weightedLogNorm`,
  `Papers.arxiv_2604_09252.weightedLogNorm_scaledSaddleMatrix_le`.
- `\label{thm:riemannian_saddle_affine-contractivity}`, `\label{thm:def:P}`,
  `\label{thm:def:alpha}`, `\label{thm:def:c}` (matrix LMI kernel for $M = I_n + k_d A^\top A$):
  `Papers.arxiv_2604_09252.posDef_saddleLyapunovMatrix_one_add_smul`,
  `Papers.arxiv_2604_09252.saddle_contractivity_lmi_one_add_smul`,
  `Papers.arxiv_2604_09252.weightedLogNorm_scaledSaddleMatrix_one_add_smul_le`.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2604_09252

section Definitions

variable {n m : ℕ}

/-- The scaled saddle matrix
$\begin{bmatrix} -M^{-1} B & -M^{-1} A^\top \\ \tau^{-1} A & 0 \end{bmatrix}$
associated with primal metric `M`, primal Hessian/damping `B`, constraint matrix `A`, and dual
time constant `τ`. -/
def scaledSaddleMatrix (M B : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (τ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-(M⁻¹ * B)) (-(M⁻¹ * Aᵀ)) (τ⁻¹ • A) 0

/-- Definitional expansion of `Papers.arxiv_2604_09252.scaledSaddleMatrix`. -/
lemma scaledSaddleMatrix_def (M B : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (τ : ℝ) :
    scaledSaddleMatrix M B A τ =
      Matrix.fromBlocks (-(M⁻¹ * B)) (-(M⁻¹ * Aᵀ)) (τ⁻¹ • A) 0 := by
  rfl

/-- Upper-left block of `Papers.arxiv_2604_09252.scaledSaddleMatrix`. -/
@[simp, grind =]
lemma scaledSaddleMatrix_toBlocks₁₁ (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    (scaledSaddleMatrix M B A τ).toBlocks₁₁ = -(M⁻¹ * B) := by rfl

/-- Upper-right block of `Papers.arxiv_2604_09252.scaledSaddleMatrix`. -/
@[simp, grind =]
lemma scaledSaddleMatrix_toBlocks₁₂ (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    (scaledSaddleMatrix M B A τ).toBlocks₁₂ = -(M⁻¹ * Aᵀ) := by rfl

/-- Lower-left block of `Papers.arxiv_2604_09252.scaledSaddleMatrix`. -/
@[simp, grind =]
lemma scaledSaddleMatrix_toBlocks₂₁ (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    (scaledSaddleMatrix M B A τ).toBlocks₂₁ = τ⁻¹ • A := by rfl

/-- Lower-right block of `Papers.arxiv_2604_09252.scaledSaddleMatrix`. -/
@[simp, grind =]
lemma scaledSaddleMatrix_toBlocks₂₂ (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    (scaledSaddleMatrix M B A τ).toBlocks₂₂ = 0 := by rfl

/-- The symmetric block Lyapunov weight matrix
$P = \begin{bmatrix} M & \alpha A^\top \\ \alpha A & \tau I_m \end{bmatrix}$
associated with primal metric `M`, constraint matrix `A`, cross-coupling weight `α`, and dual
weight `τ`. -/
def saddleLyapunovMatrix (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (α τ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks M (α • Aᵀ) (α • A) (τ • 1)

/-- Definitional expansion of `Papers.arxiv_2604_09252.saddleLyapunovMatrix`. -/
lemma saddleLyapunovMatrix_def (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (α τ : ℝ) :
    saddleLyapunovMatrix M A α τ = Matrix.fromBlocks M (α • Aᵀ) (α • A) (τ • 1) := by
  rfl

/-- Upper-left block of `Papers.arxiv_2604_09252.saddleLyapunovMatrix`. -/
@[simp, grind =]
lemma saddleLyapunovMatrix_toBlocks₁₁ (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (α τ : ℝ) :
    (saddleLyapunovMatrix M A α τ).toBlocks₁₁ = M := by rfl

/-- Upper-right block of `Papers.arxiv_2604_09252.saddleLyapunovMatrix`. -/
@[simp, grind =]
lemma saddleLyapunovMatrix_toBlocks₁₂ (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (α τ : ℝ) :
    (saddleLyapunovMatrix M A α τ).toBlocks₁₂ = α • Aᵀ := by rfl

/-- Lower-left block of `Papers.arxiv_2604_09252.saddleLyapunovMatrix`. -/
@[simp, grind =]
lemma saddleLyapunovMatrix_toBlocks₂₁ (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (α τ : ℝ) :
    (saddleLyapunovMatrix M A α τ).toBlocks₂₁ = α • A := by rfl

/-- Lower-right block of `Papers.arxiv_2604_09252.saddleLyapunovMatrix`. -/
@[simp, grind =]
lemma saddleLyapunovMatrix_toBlocks₂₂ (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (α τ : ℝ) :
    (saddleLyapunovMatrix M A α τ).toBlocks₂₂ = τ • 1 := by rfl

/-- When `M` is symmetric, `saddleLyapunovMatrix M A α τ` is symmetric. -/
theorem isSymm_saddleLyapunovMatrix {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (α τ : ℝ) :
    (saddleLyapunovMatrix M A α τ).IsSymm := by
  rw [Matrix.IsSymm, saddleLyapunovMatrix_def, Matrix.fromBlocks_transpose, hM.eq,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose]
  simp

/-- Quadratic-form expansion of `saddleLyapunovMatrix M A α τ` on a partitioned vector
`Sum.elim dx dxi`. -/
theorem dotProduct_saddleLyapunovMatrix_mulVec (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (α τ : ℝ) (dx : Fin n → ℝ) (dxi : Fin m → ℝ) :
    Sum.elim dx dxi ⬝ᵥ (saddleLyapunovMatrix M A α τ *ᵥ Sum.elim dx dxi) =
      dx ⬝ᵥ (M *ᵥ dx) + 2 * α * (dx ⬝ᵥ (Aᵀ *ᵥ dxi)) + τ * (dxi ⬝ᵥ dxi) := by
  have hcross : dxi ⬝ᵥ (A *ᵥ dx) = dx ⬝ᵥ (Aᵀ *ᵥ dxi) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [saddleLyapunovMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, sumElim_dotProduct_sumElim,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hcross]
  ring

/-- Cross-coupling parameter
$\alpha = \frac{1}{2} \min\left\{\frac{m_{\min}}{b_{\max}}, \tau \frac{b_{\min}}{a_{\max}}\right\}$
for the block Lyapunov metric. -/
def saddleAlpha (mMin bMin bMax aMax τ : ℝ) : ℝ :=
  (1 / 2) * min (mMin / bMax) (τ * (bMin / aMax))

/-- Definitional expansion of `Papers.arxiv_2604_09252.saddleAlpha`. -/
lemma saddleAlpha_def (mMin bMin bMax aMax τ : ℝ) :
    saddleAlpha mMin bMin bMax aMax τ = (1 / 2) * min (mMin / bMax) (τ * (bMin / aMax)) := by
  rfl

/-- Simp expansion of `Papers.arxiv_2604_09252.saddleAlpha`. -/
@[simp, grind =]
lemma saddleAlpha_apply (mMin bMin bMax aMax τ : ℝ) :
    saddleAlpha mMin bMin bMax aMax τ = (1 / 2) * min (mMin / bMax) (τ * (bMin / aMax)) := by
  rfl

/-- Positivity of `saddleAlpha` under positive spectral and gain bounds. -/
theorem saddleAlpha_pos {mMin bMin bMax aMax τ : ℝ} (hmMin : 0 < mMin) (hbMin : 0 < bMin)
    (hbMax : 0 < bMax) (haMax : 0 < aMax) (hτ : 0 < τ) :
    0 < saddleAlpha mMin bMin bMax aMax τ := by
  rw [saddleAlpha_def]
  positivity

/-- Left branch bound `2 * saddleAlpha mMin bMin bMax aMax τ ≤ mMin / bMax`. -/
theorem saddleAlpha_le_left (mMin bMin bMax aMax τ : ℝ) :
    2 * saddleAlpha mMin bMin bMax aMax τ ≤ mMin / bMax := by
  rw [saddleAlpha_def, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact min_le_left _ _

/-- Right branch bound `2 * saddleAlpha mMin bMin bMax aMax τ ≤ τ * (bMin / aMax)`. -/
theorem saddleAlpha_le_right (mMin bMin bMax aMax τ : ℝ) :
    2 * saddleAlpha mMin bMin bMax aMax τ ≤ τ * (bMin / aMax) := by
  rw [saddleAlpha_def, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact min_le_right _ _

/-- Contraction rate
$c = \frac{1}{2} \alpha \tau^{-1} \frac{a_{\min}}{m_{\max}}$
for the scaled saddle matrix. -/
def saddleRate (mMin mMax bMin bMax aMin aMax τ : ℝ) : ℝ :=
  (1 / 2) * saddleAlpha mMin bMin bMax aMax τ * τ⁻¹ * (aMin / mMax)

/-- Definitional expansion of `Papers.arxiv_2604_09252.saddleRate`. -/
lemma saddleRate_def (mMin mMax bMin bMax aMin aMax τ : ℝ) :
    saddleRate mMin mMax bMin bMax aMin aMax τ =
      (1 / 2) * saddleAlpha mMin bMin bMax aMax τ * τ⁻¹ * (aMin / mMax) := by
  rfl

/-- Simp expansion of `Papers.arxiv_2604_09252.saddleRate`. -/
@[simp, grind =]
lemma saddleRate_apply (mMin mMax bMin bMax aMin aMax τ : ℝ) :
    saddleRate mMin mMax bMin bMax aMin aMax τ =
      (1 / 2) * saddleAlpha mMin bMin bMax aMax τ * τ⁻¹ * (aMin / mMax) := by
  rfl

/-- Positivity of `saddleRate` under positive spectral and gain bounds. -/
theorem saddleRate_pos {mMin mMax bMin bMax aMin aMax τ : ℝ} (hmMin : 0 < mMin)
    (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax) (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hτ : 0 < τ) :
    0 < saddleRate mMin mMax bMin bMax aMin aMax τ := by
  rw [saddleRate_def]
  have hα := saddleAlpha_pos hmMin hbMin hbMax haMax hτ
  positivity

end Definitions

section LoewnerHelpers

private lemma isSymm_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_mulVec_le_of_le_smul_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hP : P ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) (x : Fin n → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  have hnn : 0 ≤ x ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ) - P) *ᵥ x) := by
    simpa using (Matrix.le_iff.mp hP).dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hnn
  linarith

private lemma le_smul_one_of_forall_dotProduct_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) {c : ℝ} (hc : ∀ x : Fin n → ℝ, x ⬝ᵥ (P *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    P ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hP.eq]
  · simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hc x

private lemma dotProduct_sq_le_dotProduct_mul_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Gram matrix transposition bound: if `0 ≤ aMax` and `A * Aᵀ ≤ aMax • 1`, then
`Aᵀ * A ≤ aMax • 1`. -/
theorem transpose_mul_self_le_of_mul_transpose_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {aMax : ℝ} (haMax : 0 ≤ aMax) (hA : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    Aᵀ * A ≤ aMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine le_smul_one_of_forall_dotProduct_le (isSymm_transpose_mul_self A) fun x ↦ ?_
  set y : Fin m → ℝ := A *ᵥ x
  have hyy_nonneg : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hquad : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = y ⬝ᵥ y := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  rcases eq_or_lt_of_le hyy_nonneg with hy0 | hy_pos
  · rw [← hy0]
    exact mul_nonneg haMax hxx_nonneg
  · have hAAt : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) ≤ aMax * (y ⬝ᵥ y) := by
      have h1 := dotProduct_mulVec_le_of_le_smul_one hA y
      rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
    have hcs : (y ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) := by
      have hyx : y ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
        dsimp only [y]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [hyx]
      exact dotProduct_sq_le_dotProduct_mul_dotProduct x (Aᵀ *ᵥ y)
    have hmul : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (aMax * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by
      calc (y ⬝ᵥ y) * (y ⬝ᵥ y)
          = (y ⬝ᵥ y) ^ 2 := (sq _).symm
        _ ≤ (x ⬝ᵥ x) * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) := hcs
        _ ≤ (x ⬝ᵥ x) * (aMax * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hAAt hxx_nonneg
        _ = (aMax * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by ring
    exact le_of_mul_le_mul_right hmul hy_pos

/-- Under a positive lower Loewner bound `aMin • 1 ≤ A * Aᵀ` with `0 < aMin`,
`A * Aᵀ` is positive definite, `Aᵀ.mulVecLin` is injective, `A.mulVecLin` is surjective, and
`m ≤ n`. -/
theorem row_le_col_of_pos_le_mul_transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {aMin : ℝ} (haMin : 0 < aMin) (hA : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ) :
    (A * Aᵀ).PosDef ∧ Function.Injective Aᵀ.mulVecLin ∧ Function.Surjective A.mulVecLin ∧
      m ≤ n := by
  have hAAt : (A * Aᵀ).PosDef := Matrix.posDef_of_smul_one_le haMin hA
  have hinj_mv : Function.Injective Aᵀ.mulVec := by
    intro u v huv
    have hsub : Aᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hzero : (u - v) ⬝ᵥ ((A * Aᵀ) *ᵥ (u - v)) = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero]
    by_contra hne
    have hpos : 0 < (u - v) ⬝ᵥ ((A * Aᵀ) *ᵥ (u - v)) := by
      simpa using hAAt.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  have hinj : Function.Injective Aᵀ.mulVecLin := hinj_mv
  have hsurj : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y), ?_⟩
    change A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y)) = y
    have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAAt.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hcard : m ≤ n := by
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using hfin
  exact ⟨hAAt, hinj, hsurj, hcard⟩

/-- Quadratic Loewner bound: if `B` is positive semidefinite and `B ≤ bMax • 1`, then
`B * B ≤ bMax • B`. -/
theorem sq_le_smul_of_posSemidef_le_smul {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {bMax : ℝ} (hBmax : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    B * B ≤ bMax • B := by
  have hS : (CFC.sqrt B).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hSS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSt : (CFC.sqrt B)ᴴ = CFC.sqrt B := hS.isHermitian.eq
  have hcong : ((CFC.sqrt B)ᴴ * (bMax • (1 : Matrix (Fin n) (Fin n) ℝ) - B) *
      CFC.sqrt B).PosSemidef :=
    (Matrix.le_iff.mp hBmax).conjTranspose_mul_mul_same (CFC.sqrt B)
  have heq : (CFC.sqrt B)ᴴ * (bMax • (1 : Matrix (Fin n) (Fin n) ℝ) - B) * CFC.sqrt B =
      bMax • B - B * B := by
    rw [hSt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hSS, Matrix.mul_assoc]
    have hmid : CFC.sqrt B * (B * CFC.sqrt B) = B * B := by
      calc CFC.sqrt B * (B * CFC.sqrt B)
          = CFC.sqrt B * ((CFC.sqrt B * CFC.sqrt B) * CFC.sqrt B) := by rw [hSS]
        _ = (CFC.sqrt B * CFC.sqrt B) * (CFC.sqrt B * CFC.sqrt B) := by
            simp only [Matrix.mul_assoc]
        _ = B * B := by rw [hSS]
    rw [hmid]
  rwa [Matrix.le_iff, ← heq]

end LoewnerHelpers

section GeneralSaddleLMI

private lemma inv_le_smul_one_of_smul_one_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {mMin : ℝ} (hmMin : 0 < mMin) (hM : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) :
    M⁻¹ ≤ mMin⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hinv := (Matrix.PosDef.one.smul hmMin).inv_le_inv hM
  have hdet : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hinv1 : (mMin • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      mMin⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    let _ : Invertible mMin := invertibleOfNonzero hmMin.ne'
    rw [Matrix.inv_smul 1 mMin hdet, invOf_eq_inv, inv_one]
  rwa [hinv1] at hinv

private lemma smul_one_le_inv_of_le_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_pd : M.PosDef) {mMax : ℝ} (hmMax : 0 < mMax)
    (hM : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    mMax⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M⁻¹ := by
  have hinv := hM_pd.inv_le_inv hM
  have hdet : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hinv1 : (mMax • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      mMax⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    let _ : Invertible mMax := invertibleOfNonzero hmMax.ne'
    rw [Matrix.inv_smul 1 mMax hdet, invOf_eq_inv, inv_one]
  rwa [hinv1] at hinv

private lemma posDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  classical
  have := Fintype.ofFinite m
  have hswap : (Matrix.fromBlocks A B Bᴴ D).PosDef ↔
      ((Matrix.fromBlocks A B Bᴴ D).submatrix (Equiv.sumComm n m)
        (Equiv.sumComm n m)).PosDef := by
    refine ⟨fun h ↦ h.submatrix (Equiv.sumComm n m).injective, fun h ↦ ?_⟩
    simpa [Matrix.submatrix_submatrix] using h.submatrix (Equiv.sumComm n m).symm.injective
  have hsub :
      (Matrix.fromBlocks A B Bᴴ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) =
        Matrix.fromBlocks D Bᴴ (Bᴴ)ᴴ A := by
    ext (i | i) (j | j) <;> simp
  rw [hswap, hsub]
  let _ : Invertible D := hD.isUnit.invertible
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective,
    Matrix.posDef_iff_posSemidef_and_mulVec_injective,
    hD.fromBlocks₁₁ Bᴴ A, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]

private lemma saddleAlpha_sq_lt {mMin bMin bMax aMin aMax τ : ℝ} (hmMin : 0 < mMin)
    (hbMin : 0 < bMin) (hbLe : bMin ≤ bMax)
    (haMin : 0 < aMin) (haLe : aMin ≤ aMax) (hτ : 0 < τ) :
    (saddleAlpha mMin bMin bMax aMax τ) ^ 2 < τ * (mMin / aMax) := by
  have hbMax : 0 < bMax := hbMin.trans_le hbLe
  have haMax : 0 < aMax := haMin.trans_le haLe
  have hα_pos : 0 < saddleAlpha mMin bMin bMax aMax τ :=
    saddleAlpha_pos hmMin hbMin hbMax haMax hτ
  have hL := saddleAlpha_le_left mMin bMin bMax aMax τ
  have hR := saddleAlpha_le_right mMin bMin bMax aMax τ
  have hprod : (2 * saddleAlpha mMin bMin bMax aMax τ) ^ 2 ≤
      (mMin / bMax) * (τ * (bMin / aMax)) := by
    rw [sq]
    exact mul_le_mul hL hR (by positivity) (by positivity)
  have hratio : (mMin / bMax) * (τ * (bMin / aMax)) ≤ τ * (mMin / aMax) := by
    have hbb : bMin / bMax ≤ 1 := (div_le_one hbMax).mpr hbLe
    calc (mMin / bMax) * (τ * (bMin / aMax))
        = (τ * (mMin / aMax)) * (bMin / bMax) := by ring
      _ ≤ (τ * (mMin / aMax)) * 1 := mul_le_mul_of_nonneg_left hbb (by positivity)
      _ = τ * (mMin / aMax) := mul_one _
  have h4 : 4 * (saddleAlpha mMin bMin bMax aMax τ) ^ 2 ≤ τ * (mMin / aMax) := by
    calc 4 * (saddleAlpha mMin bMin bMax aMax τ) ^ 2
        = (2 * saddleAlpha mMin bMin bMax aMax τ) ^ 2 := by ring
      _ ≤ (mMin / bMax) * (τ * (bMin / aMax)) := hprod
      _ ≤ τ * (mMin / aMax) := hratio
  nlinarith [sq_pos_iff.mpr hα_pos.ne']

private lemma le_saddle_bounds_ordered {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    {c₁ c₂ : ℝ} (h1 : c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P)
    (h2 : P ≤ c₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    c₁ ≤ c₂ := by
  have h12 : c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    h1.trans h2
  have hnn := (Matrix.le_iff.mp h12).diag_nonneg (i := (0 : Fin n))
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    sub_nonneg] at hnn
  exact hnn

/-- **Positive definiteness of the block Lyapunov weight matrix**: under positive spectral bounds
`mMin • 1 ≤ M`, `bMin • 1 ≤ B ≤ bMax • 1`, and `aMin • 1 ≤ A * Aᵀ ≤ aMax • 1` with `0 < τ` on
nonempty dimensions `[NeZero n] [NeZero m]`, the block Lyapunov weight matrix
`saddleLyapunovMatrix M A (saddleAlpha mMin bMin bMax aMax τ) τ` is positive definite. -/
theorem posDef_saddleLyapunovMatrix {n m : ℕ} [NeZero n] [NeZero m]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {mMin bMin bMax aMin aMax τ : ℝ}
    (hmMin : 0 < mMin) (hbMin : 0 < bMin)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hM_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    (saddleLyapunovMatrix M A (saddleAlpha mMin bMin bMax aMax τ) τ).PosDef := by
  set α := saddleAlpha mMin bMin bMax aMax τ
  have hbLe : bMin ≤ bMax := le_saddle_bounds_ordered hB_low hB_up
  have haLe : aMin ≤ aMax := le_saddle_bounds_ordered hA_low hA_up
  have hα_sq : α ^ 2 < τ * (mMin / aMax) :=
    saddleAlpha_sq_lt hmMin hbMin hbLe haMin haLe hτ
  have hD : (τ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hτ
  have hconj : (α • Aᵀ)ᴴ = α • A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_transpose]
  rw [saddleLyapunovMatrix_def]
  have hfb : Matrix.fromBlocks M (α • Aᵀ) (α • A) (τ • 1) =
      Matrix.fromBlocks M (α • Aᵀ) (α • Aᵀ)ᴴ (τ • 1) := by rw [hconj]
  rw [hfb, posDef_fromBlocks₂₂_iff hD]
  have hdet1 : IsUnit (1 : Matrix (Fin m) (Fin m) ℝ).det := by simp
  have hDinv : (τ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    let _ : Invertible τ := invertibleOfNonzero hτ.ne'
    rw [Matrix.inv_smul 1 τ hdet1, invOf_eq_inv, inv_one]
  have hschur_eq :
      M - (α • Aᵀ) * (τ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * (α • Aᵀ)ᴴ =
        M - (τ⁻¹ * α ^ 2) • (Aᵀ * A) := by
    rw [hDinv, hconj, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    congr 1
    ring
  rw [hschur_eq]
  have hAtA_up : Aᵀ * A ≤ aMax • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    transpose_mul_self_le_of_mul_transpose_le haMax.le hA_up
  have hcoef_nn : 0 ≤ τ⁻¹ * α ^ 2 := by positivity
  have hterm_le : (τ⁻¹ * α ^ 2) • (Aᵀ * A) ≤
      (τ⁻¹ * α ^ 2 * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa only [smul_smul] using smul_le_smul_of_nonneg_left hAtA_up hcoef_nn
  have hgap : 0 < mMin - τ⁻¹ * α ^ 2 * aMax := by
    have hlt : τ⁻¹ * α ^ 2 * aMax < mMin := by
      have h1 : α ^ 2 * aMax < τ * mMin := by
        calc α ^ 2 * aMax
            < (τ * (mMin / aMax)) * aMax := mul_lt_mul_of_pos_right hα_sq haMax
          _ = τ * mMin := by field_simp [haMax.ne']
      calc τ⁻¹ * α ^ 2 * aMax
          = τ⁻¹ * (α ^ 2 * aMax) := by ring
        _ < τ⁻¹ * (τ * mMin) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hτ)
        _ = mMin := by field_simp [hτ.ne']
    linarith
  have hlow : (mMin - τ⁻¹ * α ^ 2 * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      M - (τ⁻¹ * α ^ 2) • (Aᵀ * A) := by
    rw [sub_smul]
    exact sub_le_sub hM_low hterm_le
  exact Matrix.posDef_of_smul_one_le hgap hlow

private lemma saddle_lmi_block_expand {n m : ℕ}
    {M B : Matrix (Fin n) (Fin n) ℝ} (hM_pd : M.PosDef) (hB_symm : B.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) {α τ c : ℝ} (hτ : τ ≠ 0) :
    let S := scaledSaddleMatrix M B A τ
    let P := saddleLyapunovMatrix M A α τ
    (-2 * c) • P - (Sᵀ * P + P * S) =
      Matrix.fromBlocks
        ((2 : ℝ) • B - (2 * τ⁻¹ * α) • (Aᵀ * A) - (2 * c) • M)
        ((α • (B * M⁻¹) - (2 * c * α) • 1) * Aᵀ)
        (A * (α • (M⁻¹ * B) - (2 * c * α) • 1))
        ((2 * α) • (A * M⁻¹ * Aᵀ) - (2 * τ * c) • 1) := by
  intro S P
  let _ : Invertible M := hM_pd.isUnit.invertible
  have hMinvt : M⁻¹ᵀ = M⁻¹ := hM_pd.inv.isHermitian.eq
  have hBt : Bᵀ = B := hB_symm.eq
  have hS_tr : Sᵀ =
      Matrix.fromBlocks (-(B * M⁻¹)) (τ⁻¹ • Aᵀ) (-(A * M⁻¹)) 0 := by
    dsimp only [S, scaledSaddleMatrix]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_mul, hMinvt, hBt, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_zero]
  have hτinv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ
  have hτinv' : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ
  have hSP : Sᵀ * P =
      Matrix.fromBlocks
        (-(B * M⁻¹ * M) + (α * τ⁻¹) • (Aᵀ * A))
        (-(α • (B * M⁻¹ * Aᵀ)) + Aᵀ)
        (-(A * M⁻¹ * M))
        (-(α • (A * M⁻¹ * Aᵀ))) := by
    rw [hS_tr]
    dsimp only [P, saddleLyapunovMatrix]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.neg_mul, Matrix.zero_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Matrix.mul_assoc, smul_zero, add_zero, smul_neg, hτinv, one_smul]
  have hPS : P * S =
      Matrix.fromBlocks
        (-(M * (M⁻¹ * B)) + (τ⁻¹ * α) • (Aᵀ * A))
        (-(M * (M⁻¹ * Aᵀ)))
        (-(α • (A * (M⁻¹ * B))) + A)
        (-(α • (A * (M⁻¹ * Aᵀ)))) := by
    dsimp only [P, S, saddleLyapunovMatrix, scaledSaddleMatrix]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.one_mul, hτinv', one_smul]
  have hMM1 : M⁻¹ * M = 1 := Matrix.inv_mul_of_invertible M
  have hMM2 : M * M⁻¹ = 1 := Matrix.mul_inv_of_invertible M
  dsimp only [P, saddleLyapunovMatrix]
  rw [show Sᵀ * Matrix.fromBlocks M (α • Aᵀ) (α • A) (τ • 1) = Sᵀ * P from rfl,
    show Matrix.fromBlocks M (α • Aᵀ) (α • A) (τ • 1) * S = P * S from rfl,
    hSP, hPS, Matrix.fromBlocks_add, Matrix.fromBlocks_smul, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [Matrix.mul_assoc]
  congr 1
  · simp only [hMM1, Matrix.mul_one, ← Matrix.mul_assoc M M⁻¹ B, hMM2, Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · simp only [← Matrix.mul_assoc M M⁻¹ Aᵀ, hMM2, Matrix.one_mul]
    have hmul :
        (α • (B * M⁻¹) - (2 * c * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ =
          α • (B * M⁻¹ * Aᵀ) - (2 * c * α) • Aᵀ := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hmul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_assoc]
    ring
  · simp only [hMM1, Matrix.mul_one]
    have hmul :
        A * (α • (M⁻¹ * B) - (2 * c * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          α • (A * M⁻¹ * B) - (2 * c * α) • A := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_assoc]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

private lemma saddle_schur_first_le {n m : ℕ} [NeZero m]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {mMin mMax bMin bMax aMin aMax τ : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hM_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hM_up : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    (2 * τ⁻¹ * α) • (Aᵀ * A) + (2 * c) • M ≤ (2 : ℝ) • B - α • (B * M⁻¹ * B) := by
  intro α c
  have hB_pd : B.PosDef := Matrix.posDef_of_smul_one_le hbMin hB_low
  have haLe : aMin ≤ aMax := le_saddle_bounds_ordered hA_low hA_up
  have hα_pos : 0 < α := saddleAlpha_pos hmMin hbMin hbMax haMax hτ
  have hc_pos : 0 < c := saddleRate_pos hmMin hmMax hbMin hbMax haMin haMax hτ
  have hM_inv_up : M⁻¹ ≤ mMin⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    inv_le_smul_one_of_smul_one_le hmMin hM_low
  have h_rhs : (2 * τ⁻¹ * α) • (Aᵀ * A) + (2 * c) • M ≤
      ((3 / 2 : ℝ) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hAtA_up : Aᵀ * A ≤ aMax • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      transpose_mul_self_le_of_mul_transpose_le haMax.le hA_up
    have h1 : (2 * τ⁻¹ * α) • (Aᵀ * A) ≤
        (2 * τ⁻¹ * α * aMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have := smul_le_smul_of_nonneg_left hAtA_up (show (0 : ℝ) ≤ 2 * τ⁻¹ * α by positivity)
      rwa [smul_smul] at this
    have h2 : (2 * c) • M ≤ (2 * c * mMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have := smul_le_smul_of_nonneg_left hM_up (show (0 : ℝ) ≤ 2 * c by positivity)
      rwa [smul_smul] at this
    have hsum : (2 * τ⁻¹ * α) • (Aᵀ * A) + (2 * c) • M ≤
        (2 * τ⁻¹ * α * aMax + 2 * c * mMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [add_smul]
      exact add_le_add h1 h2
    have hscalar : 2 * τ⁻¹ * α * aMax + 2 * c * mMax ≤ (3 / 2 : ℝ) * bMin := by
      have hc_eq : 2 * c * mMax = τ⁻¹ * α * aMin := by
        change 2 * ((1 / 2) * α * τ⁻¹ * (aMin / mMax)) * mMax = τ⁻¹ * α * aMin
        field_simp [hmMax.ne']
      have hα_R : α ≤ (1 / 2) * τ * (bMin / aMax) := by
        have hR := saddleAlpha_le_right mMin bMin bMax aMax τ
        change 2 * α ≤ τ * (bMin / aMax) at hR
        linarith
      have hcomb : 2 * τ⁻¹ * α * aMax + 2 * c * mMax = τ⁻¹ * α * (2 * aMax + aMin) := by
        rw [hc_eq]
        ring
      rw [hcomb]
      calc τ⁻¹ * α * (2 * aMax + aMin)
          ≤ τ⁻¹ * ((1 / 2) * τ * (bMin / aMax)) * (2 * aMax + aMin) := by
            have hcoeff : 0 ≤ τ⁻¹ * (2 * aMax + aMin) := by positivity
            calc τ⁻¹ * α * (2 * aMax + aMin)
                = α * (τ⁻¹ * (2 * aMax + aMin)) := by ring
              _ ≤ ((1 / 2) * τ * (bMin / aMax)) * (τ⁻¹ * (2 * aMax + aMin)) :=
                  mul_le_mul_of_nonneg_right hα_R hcoeff
              _ = τ⁻¹ * ((1 / 2) * τ * (bMin / aMax)) * (2 * aMax + aMin) := by ring
        _ = (1 / 2) * (bMin / aMax) * (2 * aMax + aMin) := by field_simp [hτ.ne']
        _ ≤ (1 / 2) * (bMin / aMax) * (2 * aMax + aMax) := by
            have hpos_coeff : 0 ≤ (1 / 2 : ℝ) * (bMin / aMax) := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith [haLe]) hpos_coeff
        _ = (3 / 2 : ℝ) * bMin := by field_simp [haMax.ne']; ring
    refine hsum.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hscalar)
  have h_lhs : ((3 / 2 : ℝ) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      (2 : ℝ) • B - α • (B * M⁻¹ * B) := by
    have hquad_M : B * M⁻¹ * B ≤ mMin⁻¹ • (B * B) := by
      have hcong := (Matrix.le_iff.mp hM_inv_up).conjTranspose_mul_mul_same B
      have hBt : Bᴴ = B := hB_pd.isHermitian.eq
      rw [hBt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← Matrix.le_iff] at hcong
      exact hcong
    have hBB : B * B ≤ bMax • B := sq_le_smul_of_posSemidef_le_smul hB_pd.posSemidef hB_up
    have hquad_B : B * M⁻¹ * B ≤ (mMin⁻¹ * bMax) • B := by
      refine hquad_M.trans ?_
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hBB (inv_pos.mpr hmMin).le
    have hα_quad : α • (B * M⁻¹ * B) ≤ (α * (mMin⁻¹ * bMax)) • B := by
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hquad_B hα_pos.le
    have hα_half : α * (mMin⁻¹ * bMax) ≤ 1 / 2 := by
      have hL := saddleAlpha_le_left mMin bMin bMax aMax τ
      change 2 * α ≤ mMin / bMax at hL
      have h1 : α * bMax ≤ (1 / 2) * mMin := by
        calc α * bMax
            ≤ ((1 / 2) * (mMin / bMax)) * bMax := by
              have : α ≤ (1 / 2) * (mMin / bMax) := by linarith
              exact mul_le_mul_of_nonneg_right this hbMax.le
          _ = (1 / 2) * mMin := by field_simp [hbMax.ne']
      calc α * (mMin⁻¹ * bMax)
          = (α * bMax) * mMin⁻¹ := by ring
        _ ≤ ((1 / 2) * mMin) * mMin⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hmMin).le
        _ = 1 / 2 := by field_simp [hmMin.ne']
    have hhalf_B : (α * (mMin⁻¹ * bMax)) • B ≤ (1 / 2 : ℝ) • B := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hB_pd.posSemidef.smul (sub_nonneg.mpr hα_half)
    have hstep1 : ((3 / 2 : ℝ) * bMin) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (3 / 2 : ℝ) • B := by
      have := smul_le_smul_of_nonneg_left hB_low (show (0 : ℝ) ≤ 3 / 2 by positivity)
      rwa [smul_smul] at this
    have hstep2 : (3 / 2 : ℝ) • B = (2 : ℝ) • B - (1 / 2 : ℝ) • B := by
      rw [← sub_smul]; norm_num
    refine hstep1.trans (hstep2 ▸ sub_le_sub_left (hα_quad.trans hhalf_B) ((2 : ℝ) • B))
  exact h_rhs.trans h_lhs

private lemma saddle_schur_second_le {n : ℕ}
    {M B : Matrix (Fin n) (Fin n) ℝ}
    {mMin mMax bMin bMax aMin aMax τ : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (haLe : aMin ≤ aMax) (hτ : 0 < τ)
    (hM_up : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B) :
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    (4 * α * c ^ 2) • M ≤ (4 * α * c) • B := by
  intro α c
  have hα_pos : 0 < α := saddleAlpha_pos hmMin hbMin hbMax haMax hτ
  have hc_pos : 0 < c := saddleRate_pos hmMin hmMax hbMin hbMax haMin haMax hτ
  have hc_le : c ≤ bMin / mMax := by
    have hα_R : α ≤ (1 / 2) * τ * (bMin / aMax) := by
      have hR := saddleAlpha_le_right mMin bMin bMax aMax τ
      change 2 * α ≤ τ * (bMin / aMax) at hR
      linarith
    have hle1 : c ≤ (1 / 2) * ((1 / 2) * τ * (bMin / aMax)) * τ⁻¹ * (aMin / mMax) := by
      have hcoeff : 0 ≤ (1 / 2 : ℝ) * τ⁻¹ * (aMin / mMax) := by positivity
      calc c = α * ((1 / 2) * τ⁻¹ * (aMin / mMax)) := by dsimp only [c, saddleRate]; ring
        _ ≤ ((1 / 2) * τ * (bMin / aMax)) * ((1 / 2) * τ⁻¹ * (aMin / mMax)) :=
            mul_le_mul_of_nonneg_right hα_R hcoeff
        _ = (1 / 2) * ((1 / 2) * τ * (bMin / aMax)) * τ⁻¹ * (aMin / mMax) := by ring
    have hle2 : (1 / 2) * ((1 / 2) * τ * (bMin / aMax)) * τ⁻¹ * (aMin / mMax) =
        (1 / 4 : ℝ) * (aMin / aMax) * (bMin / mMax) := by
      field_simp [hτ.ne']
      ring
    have haa : aMin / aMax ≤ 1 := (div_le_one haMax).mpr haLe
    have hbmm : 0 ≤ bMin / mMax := by positivity
    calc c ≤ (1 / 4 : ℝ) * (aMin / aMax) * (bMin / mMax) := hle1.trans_eq hle2
      _ ≤ (1 / 4 : ℝ) * 1 * (bMin / mMax) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haa (by norm_num)) hbmm
      _ ≤ bMin / mMax := by linarith
  have h4c_pos : 0 ≤ 4 * α * c := by positivity
  have hM_le : c • M ≤ bMin • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h1 : c • M ≤ (c * mMax) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hM_up hc_pos.le
    have h2 : c * mMax ≤ bMin := by
      calc c * mMax ≤ (bMin / mMax) * mMax := mul_le_mul_of_nonneg_right hc_le hmMax.le
        _ = bMin := by field_simp [hmMax.ne']
    refine h1.trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h2)
  have hMB : c • M ≤ B := hM_le.trans hB_low
  have hscaled := smul_le_smul_of_nonneg_left hMB h4c_pos
  rw [smul_smul, show (4 * α * c) * c = 4 * α * c ^ 2 by ring] at hscaled
  exact hscaled

private lemma saddle_kernel_posSemidef {n m : ℕ} [NeZero m]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {mMin mMax bMin bMax aMin aMax τ : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hM_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hM_up : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    (Matrix.fromBlocks
      ((2 : ℝ) • B - (2 * τ⁻¹ * α) • (Aᵀ * A) - (2 * c) • M)
      (α • (B * M⁻¹) - (2 * c * α) • 1)
      (α • (M⁻¹ * B) - (2 * c * α) • 1)
      (α • M⁻¹)).PosSemidef := by
  intro α c
  have hM_pd : M.PosDef := Matrix.posDef_of_smul_one_le hmMin hM_low
  have hB_pd : B.PosDef := Matrix.posDef_of_smul_one_le hbMin hB_low
  have haLe : aMin ≤ aMax := le_saddle_bounds_ordered hA_low hA_up
  have hα_pos : 0 < α := saddleAlpha_pos hmMin hbMin hbMax haMax hτ
  let K₁₁ : Matrix (Fin n) (Fin n) ℝ :=
    (2 : ℝ) • B - (2 * τ⁻¹ * α) • (Aᵀ * A) - (2 * c) • M
  let K₁₂ : Matrix (Fin n) (Fin n) ℝ := α • (B * M⁻¹) - (2 * c * α) • 1
  let K₂₁ : Matrix (Fin n) (Fin n) ℝ := α • (M⁻¹ * B) - (2 * c * α) • 1
  let K₂₂ : Matrix (Fin n) (Fin n) ℝ := α • M⁻¹
  change (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).PosSemidef
  have hK₂₁ : K₂₁ = K₁₂ᴴ := by
    dsimp only [K₁₂, K₂₁]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_one, hB_pd.isHermitian.isSymm.eq, hM_pd.inv.isHermitian.isSymm.eq]
  have hK₂₂ : K₂₂.PosDef := hM_pd.inv.smul hα_pos
  let _ : Invertible K₂₂ := hK₂₂.isUnit.invertible
  rw [show Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ = Matrix.fromBlocks K₁₁ K₁₂ K₁₂ᴴ K₂₂ by rw [hK₂₁],
    hK₂₂.fromBlocks₂₂ K₁₁ K₁₂]
  have hK₂₂_inv : K₂₂⁻¹ = α⁻¹ • M := by
    dsimp only [K₂₂]
    let _ : Invertible M⁻¹ := hM_pd.inv.isUnit.invertible
    let _ : Invertible α := invertibleOfNonzero hα_pos.ne'
    rw [Matrix.inv_smul M⁻¹ α ((Matrix.isUnit_iff_isUnit_det _).mp hM_pd.inv.isUnit),
      invOf_eq_inv, Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit)]
  have hschur_K : K₁₁ - K₁₂ * K₂₂⁻¹ * K₁₂ᴴ =
      ((2 : ℝ) • B - α • (B * M⁻¹ * B) - ((2 * τ⁻¹ * α) • (Aᵀ * A) + (2 * c) • M)) +
        ((4 * α * c) • B - (4 * α * c ^ 2) • M) := by
    rw [← hK₂₁, hK₂₂_inv]
    dsimp only [K₁₁, K₁₂, K₂₁]
    let _ : Invertible M := hM_pd.isUnit.invertible
    have hMM' : M * M⁻¹ = 1 := Matrix.mul_inv_of_invertible M
    have hMMinv : M⁻¹ * M = 1 := Matrix.inv_mul_of_invertible M
    have hterm1 : (α • (B * M⁻¹) - (2 * c * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (α⁻¹ • M) = B - (2 * c) • M := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_pos.ne',
        one_smul, Matrix.mul_assoc, hMMinv, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.one_mul]
      congr 1; congr 1
      rw [mul_assoc, mul_inv_cancel₀ hα_pos.ne', mul_one]
    have hterm2 : (B - (2 * c) • M) * (α • (M⁻¹ * B) - (2 * c * α) • 1) =
        α • (B * M⁻¹ * B) - (4 * α * c) • B + (4 * α * c ^ 2) • M := by
      have hB1 : B * ((2 * c * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) = (2 * c * α) • B := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      have hM1 : M * ((2 * c * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) = (2 * c * α) • M := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, hB1, hM1, Matrix.mul_assoc,
        ← Matrix.mul_assoc M M⁻¹ B, hMM', Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hterm1, hterm2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hschur_K]
  exact Matrix.PosSemidef.add
    (Matrix.le_iff.mp (saddle_schur_first_le hmMin hmMax hbMin hbMax haMin haMax hτ
      hM_low hM_up hB_low hB_up hA_low hA_up))
    (Matrix.le_iff.mp (saddle_schur_second_le hmMin hmMax hbMin hbMax haMin haMax haLe hτ
      hM_up hB_low))

/-- **Schur-complement contractivity LMI for scaled saddle matrices**: under positive spectral
bounds `mMin • 1 ≤ M ≤ mMax • 1`, `bMin • 1 ≤ B ≤ bMax • 1`, and `aMin • 1 ≤ A * Aᵀ ≤ aMax • 1`
with `[NeZero m]`, the contractivity LMI `Sᵀ * P + P * S ≤ (-2 * c) • P` holds for
`S = scaledSaddleMatrix M B A τ`, `P = saddleLyapunovMatrix M A α τ`,
`α = saddleAlpha mMin bMin bMax aMax τ`, and `c = saddleRate mMin mMax bMin bMax aMin aMax τ`. -/
theorem saddle_contractivity_lmi {n m : ℕ} [NeZero m]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {mMin mMax bMin bMax aMin aMax τ : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hM_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hM_up : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    let S := scaledSaddleMatrix M B A τ
    let P := saddleLyapunovMatrix M A α τ
    Sᵀ * P + P * S ≤ (-2 * c) • P := by
  intro α c S P
  have hM_pd : M.PosDef := Matrix.posDef_of_smul_one_le hmMin hM_low
  have hB_pd : B.PosDef := Matrix.posDef_of_smul_one_le hbMin hB_low
  have hα_pos : 0 < α := saddleAlpha_pos hmMin hbMin hbMax haMax hτ
  rw [Matrix.le_iff]
  have hexp := saddle_lmi_block_expand hM_pd hB_pd.isHermitian.isSymm A hτ.ne' (α := α) (c := c)
  change ((-2 * c) • P - (Sᵀ * P + P * S)).PosSemidef
  rw [hexp]
  have hM_inv_low : mMax⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M⁻¹ :=
    smul_one_le_inv_of_le_smul_one hM_pd hmMax hM_up
  have hAM_low : (aMin / mMax) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * M⁻¹ * Aᵀ := by
    have h1 : A * (mMax⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ ≤ A * M⁻¹ * Aᵀ := by
      have hdiff := (Matrix.le_iff.mp hM_inv_low).mul_mul_conjTranspose_same A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        ← Matrix.le_iff] at hdiff
    have h2 : (mMax⁻¹ * aMin) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ mMax⁻¹ • (A * Aᵀ) := by
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hA_low (inv_pos.mpr hmMax).le
    have h3 : A * (mMax⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = mMax⁻¹ • (A * Aᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h4 : aMin / mMax = mMax⁻¹ * aMin := by ring
    rw [h4]
    exact h2.trans (h3 ▸ h1)
  have h22_bound : α • (A * M⁻¹ * Aᵀ) ≤
      (2 * α) • (A * M⁻¹ * Aᵀ) - (2 * τ * c) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.le_iff]
    have hdiff_eq :
        (2 * α) • (A * M⁻¹ * Aᵀ) - (2 * τ * c) • (1 : Matrix (Fin m) (Fin m) ℝ) -
          α • (A * M⁻¹ * Aᵀ) =
          α • (A * M⁻¹ * Aᵀ - (aMin / mMax) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      have htauc : 2 * τ * c = α * (aMin / mMax) := by
        change 2 * τ * ((1 / 2) * α * τ⁻¹ * (aMin / mMax)) = α * (aMin / mMax)
        field_simp [hτ.ne']
      rw [htauc, smul_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff_eq]
    exact (Matrix.le_iff.mp hAM_low).smul hα_pos.le
  let J : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 0 A
  let K₁₁ : Matrix (Fin n) (Fin n) ℝ :=
    (2 : ℝ) • B - (2 * τ⁻¹ * α) • (Aᵀ * A) - (2 * c) • M
  let K₁₂ : Matrix (Fin n) (Fin n) ℝ := α • (B * M⁻¹) - (2 * c * α) • 1
  let K₂₁ : Matrix (Fin n) (Fin n) ℝ := α • (M⁻¹ * B) - (2 * c * α) • 1
  let K₂₂ : Matrix (Fin n) (Fin n) ℝ := α • M⁻¹
  let K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂
  let R₂₂ : Matrix (Fin m) (Fin m) ℝ :=
    ((2 * α) • (A * M⁻¹ * Aᵀ) - (2 * τ * c) • 1) - α • (A * M⁻¹ * Aᵀ)
  have hdecomp :
      Matrix.fromBlocks K₁₁ (K₁₂ * Aᵀ) (A * K₂₁)
          ((2 * α) • (A * M⁻¹ * Aᵀ) - (2 * τ * c) • 1) =
        J * K * Jᴴ + Matrix.fromBlocks 0 0 0 R₂₂ := by
    have hJt : Jᴴ = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ)
        (0 : Matrix (Fin n) (Fin m) ℝ) 0 Aᵀ := by
      dsimp only [J]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
        Matrix.transpose_one, Matrix.transpose_zero]
      rfl
    rw [hJt]
    dsimp only [J, K, K₂₂, R₂₂]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    ext (i | i) (j | j)
    · simp
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
  rw [hdecomp]
  refine Matrix.PosSemidef.add ?_ ?_
  · exact (saddle_kernel_posSemidef hmMin hmMax hbMin hbMax haMin haMax hτ
      hM_low hM_up hB_low hB_up hA_low hA_up).mul_mul_conjTranspose_same J
  · have hR₂₂ : R₂₂.PosSemidef := Matrix.le_iff.mp h22_bound
    have hpad_eq :
        Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 R₂₂ =
          (Matrix.fromCols (0 : Matrix (Fin m) (Fin n) ℝ) 1)ᴴ * R₂₂ *
            Matrix.fromCols 0 1 := by
      rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_one, Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul,
        Matrix.mul_fromCols, Matrix.mul_zero]
      ext (i | i) (j | j) <;> simp
    rw [hpad_eq]
    exact hR₂₂.conjTranspose_mul_mul_same _

/-- **LMI–weighted-logarithmic-norm equivalence** for the scaled saddle matrix
`S = scaledSaddleMatrix M B A τ` and symmetric positive-definite Lyapunov weight
`P = saddleLyapunovMatrix M A α τ` on a nonempty block index type:
`Sᵀ * P + P * S ≤ (-2 * c) • P ↔ hP.weightedLogNorm S ≤ -c`. -/
theorem saddle_contractivity_lmi_iff_weightedLogNorm {n m : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {α τ c : ℝ} (hP : (saddleLyapunovMatrix M A α τ).PosDef) :
    let S := scaledSaddleMatrix M B A τ
    let P := saddleLyapunovMatrix M A α τ
    (Sᵀ * P + P * S ≤ (-2 * c) • P) ↔ hP.weightedLogNorm S ≤ -c := by
  intro S P
  rw [hP.weightedLogNorm_le_iff S (-c), add_comm (P * S) (Sᵀ * P)]
  have hc : 2 * (-c) = -2 * c := by ring
  rw [hc]

/-- **$P$-weighted logarithmic norm bound for general scaled saddle matrices**: under positive
spectral bounds `mMin • 1 ≤ M ≤ mMax • 1`, `bMin • 1 ≤ B ≤ bMax • 1`, and
`aMin • 1 ≤ A * Aᵀ ≤ aMax • 1` on nonempty dimensions `[NeZero n] [NeZero m]`,
`hP.weightedLogNorm S ≤ -c` and `0 < c`. -/
theorem weightedLogNorm_scaledSaddleMatrix_le {n m : ℕ} [NeZero n] [NeZero m]
    {M B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {mMin mMax bMin bMax aMin aMax τ : ℝ}
    (hmMin : 0 < mMin) (hmMax : 0 < mMax) (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hM_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hM_up : M ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    let S := scaledSaddleMatrix M B A τ
    let hP : (saddleLyapunovMatrix M A α τ).PosDef :=
      posDef_saddleLyapunovMatrix hmMin hbMin haMin haMax hτ hM_low hB_low hB_up hA_low hA_up
    hP.weightedLogNorm S ≤ -c ∧ 0 < c := by
  intro α c S hP
  have hlmi := saddle_contractivity_lmi hmMin hmMax hbMin hbMax haMin haMax hτ
    hM_low hM_up hB_low hB_up hA_low hA_up
  have heq := (saddle_contractivity_lmi_iff_weightedLogNorm (B := B) (c := c) hP).mp hlmi
  exact ⟨heq, saddleRate_pos hmMin hmMax hbMin hbMax haMin haMax hτ⟩

end GeneralSaddleLMI

section SubspaceRefinedMetric

private lemma orthogonalProj_props {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hAAt : (A * Aᵀ).PosDef) :
    let H := A * Aᵀ
    let P_A := Aᵀ * H⁻¹ * A
    P_Aᵀ = P_A ∧ P_A * P_A = P_A ∧ P_A.PosSemidef ∧ (1 - P_A).PosSemidef ∧
      (1 - P_A) * Aᵀ = 0 ∧ P_A * Aᵀ = Aᵀ := by
  intro H P_A
  let _ : Invertible H := hAAt.isUnit.invertible
  have hHinv_symm : H⁻¹ᵀ = H⁻¹ := hAAt.inv.isHermitian.eq
  have hPA_tr : P_Aᵀ = P_A := by
    dsimp only [P_A]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHinv_symm,
      Matrix.mul_assoc]
  have hPA_idem : P_A * P_A = P_A := by
    dsimp only [P_A]
    calc (Aᵀ * H⁻¹ * A) * (Aᵀ * H⁻¹ * A)
        = Aᵀ * H⁻¹ * ((A * Aᵀ) * H⁻¹) * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * H⁻¹ * (H * H⁻¹) * A := rfl
      _ = Aᵀ * H⁻¹ * (1 : Matrix (Fin m) (Fin m) ℝ) * A := by rw [Matrix.mul_inv_of_invertible]
      _ = Aᵀ * H⁻¹ * A := by rw [Matrix.mul_one]
  have hPA_psd : P_A.PosSemidef := by
    have hconj : (Aᴴ * H⁻¹ * A).PosSemidef := hAAt.inv.posSemidef.conjTranspose_mul_mul_same A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hconj
  have hI_PA_psd : (1 - P_A).PosSemidef := by
    have hidem : (1 - P_A)ᵀ * (1 - P_A) = 1 - P_A := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hPA_tr, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPA_idem]
      have h1P : (1 : Matrix (Fin n) (Fin n) ℝ) * P_A = P_A := Matrix.one_mul P_A
      rw [h1P]
      ext i j
      simp only [Matrix.sub_apply]
      ring
    have heq := Matrix.posSemidef_conjTranspose_mul_self (1 - P_A)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hidem] at heq
  have hPA_At : P_A * Aᵀ = Aᵀ := by
    dsimp only [P_A]
    calc (Aᵀ * H⁻¹ * A) * Aᵀ
        = Aᵀ * (H⁻¹ * H) := by simp only [Matrix.mul_assoc, H]
      _ = Aᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [Matrix.inv_mul_of_invertible]
      _ = Aᵀ := Matrix.mul_one _
  have hI_PA_At : (1 - P_A) * Aᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPA_At, sub_self]
  exact ⟨hPA_tr, hPA_idem, hPA_psd, hI_PA_psd, hI_PA_At, hPA_At⟩

private lemma smul_proj_le_gram_and_gram_le_smul_proj {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {aMin aMax : ℝ}
    (haMin : 0 < aMin) (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let H := A * Aᵀ
    let P_A := Aᵀ * H⁻¹ * A
    aMin • P_A ≤ Aᵀ * A ∧ Aᵀ * A ≤ aMax • P_A := by
  intro H P_A
  have hH_pd : H.PosDef := Matrix.posDef_of_smul_one_le haMin hA_low
  let _ : Invertible H := hH_pd.isUnit.invertible
  have hlow : aMin • P_A ≤ Aᵀ * A := by
    have hHinv_le : H⁻¹ ≤ aMin⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
      inv_le_smul_one_of_smul_one_le haMin hA_low
    have hscaled : aMin • H⁻¹ ≤ (1 : Matrix (Fin m) (Fin m) ℝ) := by
      have h1 := smul_le_smul_of_nonneg_left hHinv_le haMin.le
      rwa [smul_smul, mul_inv_cancel₀ haMin.ne', one_smul] at h1
    have hcong := (Matrix.le_iff.mp hscaled).conjTranspose_mul_mul_same A
    have heq : Aᴴ * ((1 : Matrix (Fin m) (Fin m) ℝ) - aMin • H⁻¹) * A =
        Aᵀ * A - aMin • P_A := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.le_iff, ← heq]
    exact hcong
  have hup : Aᵀ * A ≤ aMax • P_A := by
    have hHH : H * H ≤ aMax • H := sq_le_smul_of_posSemidef_le_smul hH_pd.posSemidef hA_up
    have hcong := (Matrix.le_iff.mp hHH).conjTranspose_mul_mul_same (H⁻¹ * A)
    have hHt : H⁻¹ᴴ = H⁻¹ := hH_pd.inv.isHermitian.eq
    have heq_sub : (H⁻¹ * A)ᴴ * (aMax • H - H * H) * (H⁻¹ * A) = aMax • P_A - Aᵀ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial, hHt,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hterm1 : Aᵀ * H⁻¹ * H * (H⁻¹ * A) = P_A := by
        calc Aᵀ * H⁻¹ * H * (H⁻¹ * A)
            = Aᵀ * (H⁻¹ * (H * H⁻¹)) * A := by simp only [Matrix.mul_assoc]
          _ = Aᵀ * (H⁻¹ * (1 : Matrix (Fin m) (Fin m) ℝ)) * A := by
              rw [Matrix.mul_inv_of_invertible]
          _ = Aᵀ * H⁻¹ * A := by rw [Matrix.mul_one]
      have hterm2 : Aᵀ * H⁻¹ * (H * H) * (H⁻¹ * A) = Aᵀ * A := by
        calc Aᵀ * H⁻¹ * (H * H) * (H⁻¹ * A)
            = Aᵀ * ((H⁻¹ * H) * (H * H⁻¹)) * A := by simp only [Matrix.mul_assoc]
          _ = Aᵀ * ((1 : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ)) * A := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
          _ = Aᵀ * A := by rw [Matrix.mul_one, Matrix.mul_one]
      rw [hterm1, hterm2]
    rw [Matrix.le_iff, ← heq_sub]
    exact hcong
  exact ⟨hlow, hup⟩

private lemma one_add_smul_push_through {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {kd aMin : ℝ}
    (hkd : 0 ≤ kd) (haMin : 0 < aMin)
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ) :
    let H := A * Aᵀ
    let P_A := Aᵀ * H⁻¹ * A
    let mMin := 1 + kd * aMin
    let M := (1 : Matrix (Fin n) (Fin n) ℝ) + kd • (Aᵀ * A)
    let M_tilde := mMin • (1 - P_A) + P_A + kd • (Aᵀ * A)
    let K := (1 : Matrix (Fin m) (Fin m) ℝ) + kd • H
    M.PosDef ∧ M_tilde.PosDef ∧
      M * (Aᵀ * K⁻¹) = Aᵀ ∧ M_tilde * (Aᵀ * K⁻¹) = Aᵀ ∧
      M⁻¹ * Aᵀ = M_tilde⁻¹ * Aᵀ ∧ A * M⁻¹ = A * M_tilde⁻¹ ∧
      A * M⁻¹ * Aᵀ = A * M_tilde⁻¹ * Aᵀ := by
  intro H P_A mMin M M_tilde K
  have hH_pd : H.PosDef := Matrix.posDef_of_smul_one_le haMin hA_low
  have hK_pd : K.PosDef := Matrix.PosDef.one.add_posSemidef (hH_pd.posSemidef.smul hkd)
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.one.add_posSemidef ?_
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self A).smul hkd
  obtain ⟨hPA_tr, hPA_idem, hPA_psd, hI_PA_psd, hI_PA_At, hPA_At⟩ := orthogonalProj_props hH_pd
  have hmMin_pos : 0 < mMin := by positivity
  have hM_le_tilde : M ≤ M_tilde := by
    rw [Matrix.le_iff]
    have hdiff : M_tilde - M = (kd * aMin) • (1 - P_A) := by
      dsimp only [M, M_tilde, mMin]
      rw [add_smul, one_smul, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
    rw [hdiff]
    exact hI_PA_psd.smul (mul_nonneg hkd haMin.le)
  have hM_tilde_pd : M_tilde.PosDef := by
    have hsplit : M_tilde = M + (M_tilde - M) := (add_sub_cancel M M_tilde).symm
    rw [hsplit]
    exact hM_pd.add_posSemidef (Matrix.le_iff.mp hM_le_tilde)
  let _ : Invertible M := hM_pd.isUnit.invertible
  let _ : Invertible M_tilde := hM_tilde_pd.isUnit.invertible
  let _ : Invertible K := hK_pd.isUnit.invertible
  have hMA : M * (Aᵀ * K⁻¹) = Aᵀ := by
    have hleft : M * Aᵀ = Aᵀ * K := by
      dsimp only [M, K, H]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_assoc]
    calc M * (Aᵀ * K⁻¹) = (M * Aᵀ) * K⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (Aᵀ * K) * K⁻¹ := by rw [hleft]
      _ = Aᵀ * (K * K⁻¹) := Matrix.mul_assoc _ _ _
      _ = Aᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [Matrix.mul_inv_of_invertible]
      _ = Aᵀ := Matrix.mul_one _
  have hM_tilde_A : M_tilde * (Aᵀ * K⁻¹) = Aᵀ := by
    have htilde_mul : M_tilde * Aᵀ = M * Aᵀ := by
      dsimp only [M_tilde, M]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, hI_PA_At, smul_zero,
        zero_add, hPA_At, Matrix.one_mul]
    calc M_tilde * (Aᵀ * K⁻¹) = (M_tilde * Aᵀ) * K⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (M * Aᵀ) * K⁻¹ := by rw [htilde_mul]
      _ = M * (Aᵀ * K⁻¹) := Matrix.mul_assoc _ _ _
      _ = Aᵀ := hMA
  have hinv_At : M⁻¹ * Aᵀ = M_tilde⁻¹ * Aᵀ := by
    have h1 : M⁻¹ * (M * (Aᵀ * K⁻¹)) = Aᵀ * K⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h2 : M_tilde⁻¹ * (M_tilde * (Aᵀ * K⁻¹)) = Aᵀ * K⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hMA] at h1
    rw [hM_tilde_A] at h2
    exact h1.trans h2.symm
  have hA_inv : A * M⁻¹ = A * M_tilde⁻¹ := by
    have htr := congrArg Matrix.transpose hinv_At
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    have h1 : M⁻¹ᵀ = M⁻¹ := hM_pd.inv.isHermitian.eq
    have h2 : M_tilde⁻¹ᵀ = M_tilde⁻¹ := hM_tilde_pd.inv.isHermitian.eq
    rwa [h1, h2] at htr
  have hA_inv_At : A * M⁻¹ * Aᵀ = A * M_tilde⁻¹ * Aᵀ := by
    rw [Matrix.mul_assoc, hinv_At, ← Matrix.mul_assoc]
  exact ⟨hM_pd, hM_tilde_pd, hMA, hM_tilde_A, hinv_At, hA_inv, hA_inv_At⟩

/-- **Subspace-refined positive definiteness of `saddleLyapunovMatrix`**: for
`M = 1 + kd • (Aᵀ * A)` with `0 ≤ kd` (even when `m < n`), the block Lyapunov matrix
`saddleLyapunovMatrix M A (saddleAlpha (1 + kd * aMin) bMin bMax aMax τ) τ` is positive
definite. -/
theorem posDef_saddleLyapunovMatrix_one_add_smul {n m : ℕ} [NeZero n] [NeZero m]
    {B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {kd bMin bMax aMin aMax τ : ℝ} (hkd : 0 ≤ kd)
    (hbMin : 0 < bMin)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let M := (1 : Matrix (Fin n) (Fin n) ℝ) + kd • (Aᵀ * A)
    let mMin := 1 + kd * aMin
    let α := saddleAlpha mMin bMin bMax aMax τ
    (saddleLyapunovMatrix M A α τ).PosDef := by
  intro M mMin α
  set H := A * Aᵀ
  set P_A := Aᵀ * H⁻¹ * A
  set M_tilde := mMin • (1 - P_A) + P_A + kd • (Aᵀ * A)
  have hmMin_pos : 0 < mMin := by positivity
  have hbLe : bMin ≤ bMax := le_saddle_bounds_ordered hB_low hB_up
  have haLe : aMin ≤ aMax := le_saddle_bounds_ordered hA_low hA_up
  obtain ⟨hlow_proj, _⟩ := smul_proj_le_gram_and_gram_le_smul_proj haMin hA_low hA_up
  obtain ⟨hM_pd, _, _, _, _, _, hA_inv_At⟩ :=
    one_add_smul_push_through hkd haMin hA_low
  have hM_tilde_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M_tilde := by
    rw [Matrix.le_iff]
    have hdiff : M_tilde - mMin • (1 : Matrix (Fin n) (Fin n) ℝ) =
        kd • (Aᵀ * A - aMin • P_A) := by
      dsimp only [M_tilde, mMin]
      rw [smul_sub, add_smul, one_smul, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact (Matrix.le_iff.mp hlow_proj).smul hkd
  have hM_tilde_inv_up : M_tilde⁻¹ ≤ mMin⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    inv_le_smul_one_of_smul_one_le hmMin_pos hM_tilde_low
  have hAM_up : A * M⁻¹ * Aᵀ ≤ (aMax / mMin) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hA_inv_At]
    have h1 : A * M_tilde⁻¹ * Aᵀ ≤ A * (mMin⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ := by
      have hdiff := (Matrix.le_iff.mp hM_tilde_inv_up).mul_mul_conjTranspose_same A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        ← Matrix.le_iff] at hdiff
    have h2 : A * (mMin⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = mMin⁻¹ • (A * Aᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h3 : mMin⁻¹ • (A * Aᵀ) ≤ (mMin⁻¹ * aMax) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hA_up (inv_pos.mpr hmMin_pos).le
    rw [show aMax / mMin = mMin⁻¹ * aMax by ring]
    exact h1.trans (h2 ▸ h3)
  let _ : Invertible M := hM_pd.isUnit.invertible
  have hswap :
      (saddleLyapunovMatrix M A α τ).PosDef ↔
        (Matrix.fromBlocks M (α • Aᵀ) (α • Aᵀ)ᴴ (τ • 1)).PosDef := by
    rw [saddleLyapunovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [hswap]
  have hschur_pos : (τ • (1 : Matrix (Fin m) (Fin m) ℝ) -
      (α • Aᵀ)ᴴ * M⁻¹ * (α • Aᵀ)).PosDef := by
    have hconj : (α • Aᵀ)ᴴ = α • A := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_transpose]
    have heq : τ • (1 : Matrix (Fin m) (Fin m) ℝ) - (α • Aᵀ)ᴴ * M⁻¹ * (α • Aᵀ) =
        τ • (1 : Matrix (Fin m) (Fin m) ℝ) - α ^ 2 • (A * M⁻¹ * Aᵀ) := by
      rw [hconj, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
        Matrix.mul_assoc]
    rw [heq]
    have hα_sq : α ^ 2 < τ * (mMin / aMax) :=
      saddleAlpha_sq_lt hmMin_pos hbMin hbLe haMin haLe hτ
    have hgap : 0 < τ - α ^ 2 * (aMax / mMin) := by
      have hlt : α ^ 2 * (aMax / mMin) < τ := by
        calc α ^ 2 * (aMax / mMin)
            < (τ * (mMin / aMax)) * (aMax / mMin) :=
              mul_lt_mul_of_pos_right hα_sq (div_pos haMax hmMin_pos)
          _ = τ := by field_simp [haMax.ne', hmMin_pos.ne']
      linarith
    have hlow : (τ - α ^ 2 * (aMax / mMin)) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
        τ • (1 : Matrix (Fin m) (Fin m) ℝ) - α ^ 2 • (A * M⁻¹ * Aᵀ) := by
      rw [sub_smul]
      refine sub_le_sub_left ?_ _
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hAM_up (sq_nonneg α)
    exact Matrix.posDef_of_smul_one_le hgap hlow
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective,
    hM_pd.fromBlocks₁₁ (α • Aᵀ) (τ • 1),
    Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv]
  exact ⟨hschur_pos.posSemidef, hschur_pos.isUnit⟩

/-- **Subspace-refined contractivity LMI**: for `M = 1 + kd • (Aᵀ * A)` with `0 ≤ kd`
(even when `m < n`), `Sᵀ * P + P * S ≤ (-2 * c) • P` holds with
`mMin = 1 + kd * aMin` and `mMax = 1 + kd * aMax`. -/
theorem saddle_contractivity_lmi_one_add_smul {n m : ℕ} [NeZero m]
    {B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {kd bMin bMax aMin aMax τ : ℝ} (hkd : 0 ≤ kd)
    (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let M := (1 : Matrix (Fin n) (Fin n) ℝ) + kd • (Aᵀ * A)
    let mMin := 1 + kd * aMin
    let mMax := 1 + kd * aMax
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    let S := scaledSaddleMatrix M B A τ
    let P := saddleLyapunovMatrix M A α τ
    Sᵀ * P + P * S ≤ (-2 * c) • P := by
  intro M mMin mMax α c S P
  set H := A * Aᵀ
  set P_A := Aᵀ * H⁻¹ * A
  set M_tilde := mMin • (1 - P_A) + P_A + kd • (Aᵀ * A)
  set S_tilde := scaledSaddleMatrix M_tilde B A τ
  set P_tilde := saddleLyapunovMatrix M_tilde A α τ
  have hmMin_pos : 0 < mMin := by positivity
  have hmMax_pos : 0 < mMax := by positivity
  have hc_pos : 0 < c := saddleRate_pos hmMin_pos hmMax_pos hbMin hbMax haMin haMax hτ
  have hH_pd : H.PosDef := Matrix.posDef_of_smul_one_le haMin hA_low
  obtain ⟨_, _, _, hI_PA_psd, _, _⟩ := orthogonalProj_props hH_pd
  obtain ⟨hlow_proj, hup_proj⟩ := smul_proj_le_gram_and_gram_le_smul_proj haMin hA_low hA_up
  obtain ⟨hM_pd, hM_tilde_pd, _, _, hinv_At, hA_inv, _⟩ :=
    one_add_smul_push_through hkd haMin hA_low
  have hM_tilde_low : mMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M_tilde := by
    rw [Matrix.le_iff]
    have hdiff : M_tilde - mMin • (1 : Matrix (Fin n) (Fin n) ℝ) =
        kd • (Aᵀ * A - aMin • P_A) := by
      dsimp only [M_tilde, mMin]
      rw [smul_sub, add_smul, one_smul, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact (Matrix.le_iff.mp hlow_proj).smul hkd
  have hM_tilde_up : M_tilde ≤ mMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff]
    have hdiff : mMax • (1 : Matrix (Fin n) (Fin n) ℝ) - M_tilde =
        (kd * (aMax - aMin)) • (1 - P_A) + kd • (aMax • P_A - Aᵀ * A) := by
      dsimp only [M_tilde, mMin, mMax]
      rw [smul_sub, smul_sub, add_smul, one_smul, add_smul, one_smul, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
    rw [hdiff]
    have haLe : aMin ≤ aMax := le_saddle_bounds_ordered hA_low hA_up
    exact (hI_PA_psd.smul (mul_nonneg hkd (sub_nonneg.mpr haLe))).add
      ((Matrix.le_iff.mp hup_proj).smul hkd)
  have hPS_eq : P * S = P_tilde * S_tilde := by
    dsimp only [P, S, P_tilde, S_tilde, saddleLyapunovMatrix, scaledSaddleMatrix]
    let _ : Invertible M := hM_pd.isUnit.invertible
    let _ : Invertible M_tilde := hM_tilde_pd.isUnit.invertible
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h11 : M * -(M⁻¹ * B) + α • Aᵀ * (τ⁻¹ • A) =
        M_tilde * -(M_tilde⁻¹ * B) + α • Aᵀ * (τ⁻¹ • A) := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc M M⁻¹ B, Matrix.mul_inv_of_invertible,
        Matrix.one_mul, Matrix.mul_neg, ← Matrix.mul_assoc M_tilde M_tilde⁻¹ B,
        Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have h12 : M * -(M⁻¹ * Aᵀ) + (α • Aᵀ) * (0 : Matrix (Fin m) (Fin m) ℝ) =
        M_tilde * -(M_tilde⁻¹ * Aᵀ) + (α • Aᵀ) * (0 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc M M⁻¹ Aᵀ, Matrix.mul_inv_of_invertible,
        Matrix.one_mul, Matrix.mul_neg, ← Matrix.mul_assoc M_tilde M_tilde⁻¹ Aᵀ,
        Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have h21 : (α • A) * -(M⁻¹ * B) + (τ • (1 : Matrix (Fin m) (Fin m) ℝ)) * (τ⁻¹ • A) =
        (α • A) * -(M_tilde⁻¹ * B) + (τ • (1 : Matrix (Fin m) (Fin m) ℝ)) * (τ⁻¹ • A) := by
      simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      rw [← Matrix.mul_assoc A M⁻¹ B, ← Matrix.mul_assoc A M_tilde⁻¹ B, hA_inv]
    have h22 : (α • A) * -(M⁻¹ * Aᵀ) + (τ • (1 : Matrix (Fin m) (Fin m) ℝ)) * 0 =
        (α • A) * -(M_tilde⁻¹ * Aᵀ) + (τ • (1 : Matrix (Fin m) (Fin m) ℝ)) * 0 := by
      simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_zero, add_zero]
      rw [← Matrix.mul_assoc A M⁻¹ Aᵀ, ← Matrix.mul_assoc A M_tilde⁻¹ Aᵀ, hA_inv]
    simp only [h11, h12, h21, h22]
  have hSP_eq : Sᵀ * P = S_tildeᵀ * P_tilde := by
    have hPt : Pᵀ = P := by
      refine isSymm_saddleLyapunovMatrix ?_ A α τ
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    have hPt_tilde : P_tildeᵀ = P_tilde :=
      isSymm_saddleLyapunovMatrix hM_tilde_pd.isHermitian.isSymm A α τ
    calc Sᵀ * P = Sᵀ * Pᵀ := by rw [hPt]
      _ = (P * S)ᵀ := (Matrix.transpose_mul P S).symm
      _ = (P_tilde * S_tilde)ᵀ := by rw [hPS_eq]
      _ = S_tildeᵀ * P_tildeᵀ := Matrix.transpose_mul P_tilde S_tilde
      _ = S_tildeᵀ * P_tilde := by rw [hPt_tilde]
  have hlmi_tilde : S_tildeᵀ * P_tilde + P_tilde * S_tilde ≤ (-2 * c) • P_tilde :=
    saddle_contractivity_lmi hmMin_pos hmMax_pos hbMin hbMax haMin haMax hτ
      hM_tilde_low hM_tilde_up hB_low hB_up hA_low hA_up
  have hP_le_tilde : P ≤ P_tilde := by
    have hM_le_tilde : M ≤ M_tilde := by
      rw [Matrix.le_iff]
      have hdiff : M_tilde - M = (kd * aMin) • (1 - P_A) := by
        dsimp only [M, M_tilde, mMin]
        rw [add_smul, one_smul, smul_sub]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        ring
      rw [hdiff]
      exact hI_PA_psd.smul (mul_nonneg hkd haMin.le)
    rw [Matrix.le_iff]
    have hdiff : P_tilde - P = Matrix.fromBlocks (M_tilde - M) 0 0 0 := by
      dsimp only [P, P_tilde, saddleLyapunovMatrix]
      ext (i | i) (j | j) <;> simp
    rw [hdiff]
    have hcol : Matrix.fromBlocks (M_tilde - M) (0 : Matrix (Fin n) (Fin m) ℝ) 0 0 =
        (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ)
          (0 : Matrix (Fin m) (Fin n) ℝ)) * (M_tilde - M) *
          Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) := by
      rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
        Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
      ext (i | i) (j | j) <;> simp
    have hcol' : Matrix.fromBlocks (M_tilde - M) (0 : Matrix (Fin n) (Fin m) ℝ) 0 0 =
        (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ)
          (0 : Matrix (Fin n) (Fin m) ℝ))ᴴ * (M_tilde - M) *
          Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) := by
      rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero]
      exact hcol
    rw [hcol']
    exact (Matrix.le_iff.mp hM_le_tilde).conjTranspose_mul_mul_same _
  have hneg_le : (-2 * c) • P_tilde ≤ (-2 * c) • P := by
    rw [Matrix.le_iff]
    have hdiff : (-2 * c) • P - (-2 * c) • P_tilde = (2 * c) • (P_tilde - P) := by
      ext (i | i) (j | j) <;> simp <;> ring
    rw [hdiff]
    exact (Matrix.le_iff.mp hP_le_tilde).smul (by positivity)
  rw [hSP_eq, hPS_eq]
  exact hlmi_tilde.trans hneg_le

/-- **Subspace-refined $P$-weighted logarithmic norm bound**: for `M = 1 + kd • (Aᵀ * A)` with
`0 ≤ kd` (even when `m < n`), `hP.weightedLogNorm S ≤ -c` and `0 < c`. -/
theorem weightedLogNorm_scaledSaddleMatrix_one_add_smul_le {n m : ℕ} [NeZero n] [NeZero m]
    {B : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {kd bMin bMax aMin aMax τ : ℝ} (hkd : 0 ≤ kd)
    (hbMin : 0 < bMin) (hbMax : 0 < bMax)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hτ : 0 < τ)
    (hB_low : bMin • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B)
    (hB_up : B ≤ bMax • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hA_low : aMin • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ A * Aᵀ)
    (hA_up : A * Aᵀ ≤ aMax • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let M := (1 : Matrix (Fin n) (Fin n) ℝ) + kd • (Aᵀ * A)
    let mMin := 1 + kd * aMin
    let mMax := 1 + kd * aMax
    let α := saddleAlpha mMin bMin bMax aMax τ
    let c := saddleRate mMin mMax bMin bMax aMin aMax τ
    let S := scaledSaddleMatrix M B A τ
    let hP : (saddleLyapunovMatrix M A α τ).PosDef :=
      posDef_saddleLyapunovMatrix_one_add_smul hkd hbMin haMin haMax hτ
        hB_low hB_up hA_low hA_up
    hP.weightedLogNorm S ≤ -c ∧ 0 < c := by
  intro M mMin mMax α c S hP
  have hlmi := saddle_contractivity_lmi_one_add_smul hkd hbMin hbMax haMin haMax hτ
    hB_low hB_up hA_low hA_up
  have heq := (saddle_contractivity_lmi_iff_weightedLogNorm (B := B) (c := c) hP).mp hlmi
  exact ⟨heq, saddleRate_pos (by positivity) (by positivity) hbMin hbMax haMin haMax hτ⟩

end SubspaceRefinedMetric

end Papers.arxiv_2604_09252
