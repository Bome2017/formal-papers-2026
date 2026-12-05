module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Core Model Parameters and Shared Carrier Helpers

Shared parameter structures and auxiliary definitions for `arXiv:2605.11037v1`, including the
jointly estimated propagation parameter vector `Θ_p` (`main.tex:544-549`), the element-wise
complex modulus matrix `|M|`, step displacement `d̂_t`, and the local affine PADP surrogate variance
and observation maps (`main.tex:417`).

## Main declarations

- `Papers.«arxiv-2605.11037».PropagationParams`: propagation parameter vector
  `Θ_p = {β_q, α_q, σ_{s,q}^2, γ_{1,q}, γ_{2,q}}_{q=1}^Q ∪ {σ_θ^2}` (`main.tex:544-549`).
- `Papers.«arxiv-2605.11037».absMatrix`: element-wise complex modulus matrix `|M| ∈ ℝ^{m × n}`.
- `Papers.«arxiv-2605.11037».stepDisplacement`: step displacement `‖x̂_t - x̂_{t-1}‖_2`.
- `Papers.«arxiv-2605.11037».padpSurrogateObservation` / `padpSurrogateVariance`: local affine
  PADP surrogate mean and noise variance `γ_{2,q} d_{i,j} + σ_{0,q}^2` (`main.tex:417`).
-/

public section

namespace Papers.arxiv_2605_11037

/-- Propagation parameter vector `Θ_p = {β_q, α_q, σ_{s,q}^2, γ_{1,q}, γ_{2,q}}_{q=1}^Q ∪ {σ_θ^2}`
jointly estimated with the latent trajectory `𝒳_T` (`main.tex:544-549`). -/
@[ext]
structure PropagationParams (Q : ℕ) where
  /-- Reference RSS power parameters `β_q` for `q ∈ {1, ..., Q}`. -/
  β : Fin Q → ℝ
  /-- Log-distance path-loss exponents `α_q` for `q ∈ {1, ..., Q}`. -/
  α : Fin Q → ℝ
  /-- RSS shadowing and power-fluctuation variances `σ_{s,q}^2` for `q ∈ {1, ..., Q}`. -/
  σsSq : Fin Q → ℝ
  /-- PADP continuity slope parameters `γ_{1,q}` for `q ∈ {1, ..., Q}`. -/
  γ1 : Fin Q → ℝ
  /-- PADP continuity variance growth coefficients `γ_{2,q}` for `q ∈ {1, ..., Q}`. -/
  γ2 : Fin Q → ℝ
  /-- Macroscopic angular noise variance `σ_θ^2`. -/
  σθSq : ℝ

/-- Element-wise complex modulus matrix `|M| ∈ ℝ^{m × n}` with entries `(|M|)_{i,j} = ‖M_{i,j}‖`
(`main.tex:386`). -/
@[expose] noncomputable def absMatrix {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ‖M i j‖

lemma absMatrix_def {m n : Type*} (M : Matrix m n ℂ) :
    absMatrix M = Matrix.of fun i j ↦ ‖M i j‖ :=
  rfl

@[simp]
lemma absMatrix_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    absMatrix M i j = ‖M i j‖ :=
  rfl

/-- Step displacement `d̂_t^{(k-1)} = ‖x̂_t^{(k-1)} - x̂_{t-1}^{(k-1)}‖_2` between adjacent inferred
positions (`main.tex:644`). -/
@[expose] noncomputable def stepDisplacement {m : ℕ}
    (xhat : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (t : Fin m) : ℝ :=
  ‖xhat t.succ - xhat t.castSucc‖

lemma stepDisplacement_def {m : ℕ}
    (xhat : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (t : Fin m) :
    stepDisplacement xhat t = ‖xhat t.succ - xhat t.castSucc‖ :=
  rfl

@[simp]
lemma stepDisplacement_apply {m : ℕ}
    (xhat : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (t : Fin m) :
    stepDisplacement xhat t = ‖xhat t.succ - xhat t.castSucc‖ :=
  rfl

theorem stepDisplacement_nonneg {m : ℕ}
    (xhat : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (t : Fin m) :
    0 ≤ stepDisplacement xhat t :=
  norm_nonneg _

/-- Local affine PADP surrogate observation `g_{i,j,q} = γ_{1,q} d_{i,j} + ν_{i,j,q}` motivated
by Proposition 1 (`main.tex:417`). -/
@[expose] def padpSurrogateObservation (γ1 dij ν : ℝ) : ℝ := γ1 * dij + ν

lemma padpSurrogateObservation_def (γ1 dij ν : ℝ) :
    padpSurrogateObservation γ1 dij ν = γ1 * dij + ν :=
  rfl

@[simp]
lemma padpSurrogateObservation_apply (γ1 dij ν : ℝ) :
    padpSurrogateObservation γ1 dij ν = γ1 * dij + ν :=
  rfl

/-- Surrogate noise variance `Var(ν_{i,j,q}) = γ_{2,q} d_{i,j} + σ_{0,q}^2` (`main.tex:417`). -/
@[expose] def padpSurrogateVariance (γ2 dij σ0Sq : ℝ) : ℝ := γ2 * dij + σ0Sq

lemma padpSurrogateVariance_def (γ2 dij σ0Sq : ℝ) :
    padpSurrogateVariance γ2 dij σ0Sq = γ2 * dij + σ0Sq :=
  rfl

@[simp]
lemma padpSurrogateVariance_apply (γ2 dij σ0Sq : ℝ) :
    padpSurrogateVariance γ2 dij σ0Sq = γ2 * dij + σ0Sq :=
  rfl

/-- For `γ_{2,q} > 0`, `σ_{0,q}^2 > 0`, and physical distance `d_{i,j} ≥ 0`, the PADP surrogate
variance `γ_{2,q} d_{i,j} + σ_{0,q}^2` is strictly positive and bounded below by `σ_{0,q}^2`. -/
theorem padpSurrogateVariance_pos {γ2 dij σ0Sq : ℝ} (hγ2 : 0 < γ2) (hd : 0 ≤ dij)
    (hσ0 : 0 < σ0Sq) :
    0 < padpSurrogateVariance γ2 dij σ0Sq := by
  rw [padpSurrogateVariance_def]
  positivity

end Papers.arxiv_2605_11037
