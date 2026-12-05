module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transformer Encoder Predictor and Two-Tank Benchmark Model

Formalizes the data-driven Model Predictive Control (MPC) benchmark plant and the
transformer-encoder (TFE) multi-step predictor architecture from Sections 4.1–4.2 of Chen and
Cannon, *Successive Convex Optimization for Transformer Encoder Model Predictive Control*
(`arXiv:2605.14846v2`), built on canonical `NeuralNetwork.AffineLayer` and
`NeuralNetwork.AttentionHead` carriers.

## Main declarations

- `Papers.arxiv_2605_14846.Vec`: canonical Euclidean space `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2605_14846.TwoTankPlant`, `Papers.arxiv_2605_14846.paperTwoTankPlant`,
  `Papers.arxiv_2605_14846.TwoTankPlant.step`,
  `Papers.arxiv_2605_14846.TwoTankPlant.rollout`: coupled two-tank discrete-time dynamics and
  Table 1 benchmark parameters.
- `Papers.arxiv_2605_14846.TfeWeights` and projections `wEm1`, `bEm1`, `wEm2`, `bEm2`, `wQ`,
  `bQ`, `wK`, `bK`, `wV`, `bV`, `wL2`, `bL2`: TFE model weights wrapping `AffineLayer` and
  `AttentionHead` carriers.
- `Papers.arxiv_2605_14846.embedZ1`, `Papers.arxiv_2605_14846.embedZ1Affine`,
  `Papers.arxiv_2605_14846.embedZ1_castAdd_eq_eval`,
  `Papers.arxiv_2605_14846.embedZ1_natAdd_eq_eval`: input embedding map and `AffineLayer.eval`
  bridges.
- `Papers.arxiv_2605_14846.queryMat`, `Papers.arxiv_2605_14846.keyMat`,
  `Papers.arxiv_2605_14846.valueMat`, `Papers.arxiv_2605_14846.queryMat_eq_eval`,
  `Papers.arxiv_2605_14846.keyMat_eq_eval`, `Papers.arxiv_2605_14846.valueMat_eq_eval`,
  `Papers.arxiv_2605_14846.attnLogits`, `Papers.arxiv_2605_14846.rowSoftmax`,
  `Papers.arxiv_2605_14846.attnOutput`, `Papers.arxiv_2605_14846.unscaledAttnScore`,
  `Papers.arxiv_2605_14846.scaledAttnScore`,
  `Papers.arxiv_2605_14846.scaledAttnScore_eq_attentionHead_eval`: self-attention stages and
  `AttentionHead.eval` bridge.
- `Papers.arxiv_2605_14846.readoutY`, `Papers.arxiv_2605_14846.readoutY_eq_eval`,
  `Papers.arxiv_2605_14846.readoutYAffine`, `Papers.arxiv_2605_14846.tfePredict`,
  `Papers.arxiv_2605_14846.tfePredictScaled`,
  `Papers.arxiv_2605_14846.tfePredict_eq_unscaled_scaleQK`,
  `Papers.arxiv_2605_14846.bestFitRatio`: linear readout layer, scaled predictor, and Best Fit
  Ratio metric.

## Source correspondence

- `\label{fun:siso}` and `\label{tab:twotank}` (`root.tex` lines 103–220):
  `TwoTankPlant`, `paperTwoTankPlant`, `TwoTankPlant.step`, `TwoTankPlant.rollout`.
- `\label{fun:Z1}` (`root.tex` lines 238–246): `embedZ1`, `embedZ1Affine`,
  `embedZ1_castAdd_eq_eval`, `embedZ1_natAdd_eq_eval`.
- `\label{fun:QKV}` (`root.tex` lines 257–264): `queryMat`, `keyMat`, `valueMat`,
  `queryMat_eq_eval`, `keyMat_eq_eval`, `valueMat_eq_eval`.
- `\label{fun:Z2}` (`root.tex` lines 250–255): `scaledAttnScore`, `unscaledAttnScore`,
  `TfeWeights.scaleQK`, `scaledAttnScore_eq_attentionHead_eval`.
- `\label{fun:Y}` (`root.tex` lines 266–272): `readoutY`, `readoutY_eq_eval`, `readoutYAffine`,
  `tfePredict`, `tfePredict_eq_unscaled_scaleQK`.
- `\label{fun:BFR}` (`root.tex` lines 276–281): `bestFitRatio`.

## Formalization Notes

Equation `\label{fun:Y}` was corrected in `arXiv:2605.14846v2` (`root.tex` line 269:
`Y = W_{L2} ((Z_1 + Z_2) W_{L1} + b_{L1}) + b_{L2}` with `W_{L1} ∈ ℝ^{d_k}`, `b_{L1} ∈ ℝ^{w+p}`,
`W_{L2} ∈ ℝ^{p × (w+p)}`, and `b_{L2} ∈ ℝ^p`). Section 5.4 (`root.tex` line 684) and Algorithm 1
(`root.tex` line 716) retain minor leftover transpose slips (`W_{L1}ᵀ` and `b_{L2}ᵀ`) relative to
line 269, which are read as the column vectors `W_{L1}` and `b_{L2}` of lines 269–272.
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Matrix
open scoped InnerProductSpace

/-- Canonical `n`-dimensional real Euclidean space equipped with the $\ell_2$ inner product. -/
abbrev Vec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical `m × n` real matrix space viewed as a Euclidean space for Frobenius norms. -/
abbrev MatVec (m n : ℕ) : Type := EuclideanSpace ℝ (Fin m × Fin n)

/-- Embeds a `Matrix (Fin m) (Fin n) ℝ` into `MatVec m n` via its entries. -/
def matToVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : MatVec m n :=
  WithLp.toLp 2 (fun p ↦ M p.1 p.2)

/-- Recovers a `Matrix (Fin m) (Fin n) ℝ` from `MatVec m n`. -/
def vecToMat {m n : ℕ} (v : MatVec m n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ v (i, j)

@[simp]
lemma matToVec_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    matToVec M p = M p.1 p.2 := rfl

@[simp]
lemma vecToMat_apply {m n : ℕ} (v : MatVec m n) (i : Fin m) (j : Fin n) :
    vecToMat v i j = v (i, j) := rfl

@[simp]
lemma vecToMat_matToVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    vecToMat (matToVec M) = M := rfl

@[simp]
lemma matToVec_vecToMat {m n : ℕ} (v : MatVec m n) :
    matToVec (vecToMat v) = v := rfl

@[simp]
lemma matToVec_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    matToVec (M + N) = matToVec M + matToVec N := rfl

@[simp]
lemma matToVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    matToVec (M - N) = matToVec M - matToVec N := rfl

@[simp]
lemma matToVec_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    matToVec (c • M) = c • matToVec M := rfl

/-- Linear equivalence between `Matrix (Fin m) (Fin n) ℝ` and `MatVec m n`. -/
def matVecLinearEquiv (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] MatVec m n where
  toFun := matToVec
  invFun := vecToMat
  left_inv := vecToMat_matToVec
  right_inv := matToVec_vecToMat
  map_add' := matToVec_add
  map_smul' := matToVec_smul

@[simp]
lemma vecToMat_add {m n : ℕ} (x y : MatVec m n) :
    vecToMat (x + y) = vecToMat x + vecToMat y := rfl

@[simp]
lemma vecToMat_smul {m n : ℕ} (c : ℝ) (x : MatVec m n) :
    vecToMat (c • x) = c • vecToMat x := rfl

lemma matVec_eq_iff_vecToMat {m n : ℕ} {x y : MatVec m n} :
    x = y ↔ vecToMat x = vecToMat y :=
  (matVecLinearEquiv m n).symm.injective.eq_iff.symm

/-- Extracts the `i`-th row of a matrix as a `Vec n`. -/
def matRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Vec n :=
  WithLp.toLp 2 (M i)

/-- Extracts the `j`-th column of a matrix as a `Vec m`. -/
def matCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Vec m :=
  WithLp.toLp 2 (fun i ↦ M i j)

@[simp]
lemma matRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matRow M i j = M i j := rfl

@[simp]
lemma matCol_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    matCol M j i = M i j := rfl

@[simp]
lemma matRow_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    matRow (M + N) i = matRow M i + matRow N i := rfl

@[simp]
lemma matRow_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    matRow (M - N) i = matRow M i - matRow N i := rfl

@[simp]
lemma matRow_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    matRow (c • M) i = c • matRow M i := rfl

@[simp]
lemma matCol_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    matCol (M + N) j = matCol M j + matCol N j := rfl

@[simp]
lemma matCol_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    matCol (M - N) j = matCol M j - matCol N j := rfl

@[simp]
lemma matCol_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    matCol (c • M) j = c • matCol M j := rfl

/-- Squared Frobenius norm of a row vector is bounded by the squared Frobenius norm of the
matrix. -/
theorem norm_matRow_sq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖matRow M i‖ ^ 2 ≤ ‖matToVec M‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs, matRow_apply, matToVec_apply]
  exact Finset.single_le_sum (f := fun r ↦ ∑ c : Fin n, M r c ^ 2)
    (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Squared norm of a column vector is bounded by the squared Frobenius norm of the matrix. -/
theorem norm_matCol_sq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖matCol M j‖ ^ 2 ≤ ‖matToVec M‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  simp only [Real.norm_eq_abs, sq_abs, matCol_apply, matToVec_apply]
  exact Finset.single_le_sum (f := fun c ↦ ∑ r : Fin m, M r c ^ 2)
    (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-! ### Coupled two-tank SISO benchmark dynamics -/

section TwoTank

/-- Physical parameters of the coupled two-tank nonlinear discrete-time plant. -/
@[ext]
structure TwoTankPlant where
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Sampling time step `δ`. -/
  δ : ℝ
  /-- Pump gain `k_p`. -/
  k_p : ℝ
  /-- Tank cross-sectional area `A`. -/
  A : ℝ
  /-- First tank outflow orifice area `A₁`. -/
  A₁ : ℝ
  /-- Second tank outflow orifice area `A₂`. -/
  A₂ : ℝ

/-- Benchmark parameter values from Table 1 (`tab:twotank`). -/
def paperTwoTankPlant : TwoTankPlant where
  g := 981
  δ := 1
  k_p := 3.3
  A := 15.2
  A₁ := 0.135
  A₂ := 0.140

/-- Physical positivity of the Table 1 parameters. -/
theorem paperTwoTankPlant_pos :
    0 < paperTwoTankPlant.g ∧ 0 < paperTwoTankPlant.δ ∧ 0 < paperTwoTankPlant.k_p ∧
      0 < paperTwoTankPlant.A ∧ 0 < paperTwoTankPlant.A₁ ∧ 0 < paperTwoTankPlant.A₂ := by
  simp only [paperTwoTankPlant]
  norm_num

/-- Deterministic discrete-time state transition `f(x, u)` of the coupled two-tank plant. -/
noncomputable def TwoTankPlant.step (plant : TwoTankPlant) (x : Fin 2 → ℝ) (u : ℝ) :
    Fin 2 → ℝ :=
  ![x 0 + (plant.δ / plant.A) * (plant.k_p * u - plant.A₁ * Real.sqrt (2 * plant.g * x 0)),
    x 1 + (plant.δ / plant.A) *
      (plant.A₁ * Real.sqrt (2 * plant.g * x 0) - plant.A₂ * Real.sqrt (2 * plant.g * x 1))]

/-- Definitional unfolding of `TwoTankPlant.step`. -/
theorem TwoTankPlant.step_def (plant : TwoTankPlant) (x : Fin 2 → ℝ) (u : ℝ) :
    plant.step x u =
      ![x 0 + (plant.δ / plant.A) * (plant.k_p * u - plant.A₁ * Real.sqrt (2 * plant.g * x 0)),
        x 1 + (plant.δ / plant.A) *
          (plant.A₁ * Real.sqrt (2 * plant.g * x 0) - plant.A₂ * Real.sqrt (2 * plant.g * x 1))] :=
  rfl

@[simp]
lemma TwoTankPlant.step_zero (plant : TwoTankPlant) (x : Fin 2 → ℝ) (u : ℝ) :
    plant.step x u 0 =
      x 0 + (plant.δ / plant.A) * (plant.k_p * u - plant.A₁ * Real.sqrt (2 * plant.g * x 0)) :=
  rfl

@[simp]
lemma TwoTankPlant.step_one (plant : TwoTankPlant) (x : Fin 2 → ℝ) (u : ℝ) :
    plant.step x u 1 =
      x 1 + (plant.δ / plant.A) *
        (plant.A₁ * Real.sqrt (2 * plant.g * x 0) - plant.A₂ * Real.sqrt (2 * plant.g * x 1)) :=
  rfl

/-- Additive-disturbance transition `x[k+1] = f(x[k], u[k]) + w[k]`. -/
noncomputable def TwoTankPlant.noisyStep (plant : TwoTankPlant) (w : ℕ → Fin 2 → ℝ) (k : ℕ)
    (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  plant.step x u + w k

/-- Multi-step rollout of the disturbed two-tank state via `Dynamics.stateRollout`. -/
noncomputable def TwoTankPlant.rollout (plant : TwoTankPlant) (w : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) : ℕ → Fin 2 → ℝ :=
  PaperLib.Dynamics.stateRollout (plant.noisyStep w) x₀ u

/-- One-step rollout recurrence `x[k+1] = f(x[k], u[k]) + w[k]`. -/
theorem TwoTankPlant.rollout_succ (plant : TwoTankPlant) (w : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ)
    (u : ℕ → ℝ) (k : ℕ) :
    plant.rollout w x₀ u (k + 1) = plant.step (plant.rollout w x₀ u k) (u k) + w k :=
  rfl

/-- Nonnegative tank levels are preserved under `TwoTankPlant.step` when outflow does not exceed
current volume. -/
theorem TwoTankPlant.step_nonneg {plant : TwoTankPlant} (hA : 0 < plant.A) (hδ : 0 ≤ plant.δ)
    (hkp : 0 ≤ plant.k_p) (hA₁ : 0 ≤ plant.A₁) {x : Fin 2 → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hflow₀ : (plant.δ / plant.A) * plant.A₁ * Real.sqrt (2 * plant.g * x 0) ≤ x 0)
    (hflow₁ : (plant.δ / plant.A) * plant.A₂ * Real.sqrt (2 * plant.g * x 1) ≤ x 1) :
    0 ≤ plant.step x u 0 ∧ 0 ≤ plant.step x u 1 := by
  have hδA : 0 ≤ plant.δ / plant.A := div_nonneg hδ hA.le
  constructor
  · simp only [step_zero]
    have h1 : 0 ≤ (plant.δ / plant.A) * (plant.k_p * u) := mul_nonneg hδA (mul_nonneg hkp hu)
    linarith
  · simp only [step_one]
    have h2 : 0 ≤ (plant.δ / plant.A) * (plant.A₁ * Real.sqrt (2 * plant.g * x 0)) :=
      mul_nonneg hδA (mul_nonneg hA₁ (Real.sqrt_nonneg _))
    linarith

end TwoTank

/-! ### Transformer encoder predictor weights and forward maps -/

section TfePredictor

/-- Weight matrices and bias vectors of the single-head transformer encoder predictor with past
window length `w`, prediction horizon `p`, and key/embedding dimension `d_k`. -/
@[ext]
structure TfeWeights (w p d_k : ℕ) where
  /-- Embedding affine layer `em1 : ℝ² → ℝ^{d_k}` (`W_{EM1}, b_{EM1}`) for past `(u, y)` pairs.
  -/
  em1 : NeuralNetwork.AffineLayer 2 d_k
  /-- Embedding affine layer `em2 : ℝ¹ → ℝ^{d_k}` (`W_{EM2}, b_{EM2}`) for future inputs `U`. -/
  em2 : NeuralNetwork.AffineLayer 1 d_k
  /-- Self-attention head `(W_Q, b_Q, W_K, b_K, W_V, b_V)` on `ℝ^{d_k}`. -/
  attn : NeuralNetwork.AttentionHead d_k d_k d_k
  /-- First feedforward readout weight vector `W_{L1} ∈ ℝ^{d_k}`. -/
  wL1 : Fin d_k → ℝ
  /-- First feedforward readout bias vector `b_{L1} ∈ ℝ^{w + p}`. -/
  bL1 : Fin (w + p) → ℝ
  /-- Second feedforward readout affine layer `readout2 : ℝ^{w + p} → ℝ^p` (`W_{L2}, b_{L2}`).
  -/
  readout2 : NeuralNetwork.AffineLayer (w + p) p

variable {w p d_k : ℕ}

/-- Embedding weight matrix `W_{EM1} ∈ ℝ^{d_k × 2}` from `θ.em1`. -/
abbrev TfeWeights.wEm1 (θ : TfeWeights w p d_k) : Matrix (Fin d_k) (Fin 2) ℝ :=
  θ.em1.weight

/-- Embedding bias vector `b_{EM1} ∈ ℝ^{d_k}` from `θ.em1`. -/
abbrev TfeWeights.bEm1 (θ : TfeWeights w p d_k) : Fin d_k → ℝ :=
  θ.em1.bias

/-- Embedding weight matrix `W_{EM2} ∈ ℝ^{d_k × 1}` from `θ.em2`. -/
abbrev TfeWeights.wEm2 (θ : TfeWeights w p d_k) : Matrix (Fin d_k) (Fin 1) ℝ :=
  θ.em2.weight

/-- Embedding bias vector `b_{EM2} ∈ ℝ^{d_k}` from `θ.em2`. -/
abbrev TfeWeights.bEm2 (θ : TfeWeights w p d_k) : Fin d_k → ℝ :=
  θ.em2.bias

/-- Query projection matrix `W_Q ∈ ℝ^{d_k × d_k}` from `θ.attn.wq`. -/
abbrev TfeWeights.wQ (θ : TfeWeights w p d_k) : Matrix (Fin d_k) (Fin d_k) ℝ :=
  θ.attn.wq.weight

/-- Query bias vector `b_Q ∈ ℝ^{d_k}` from `θ.attn.wq`. -/
abbrev TfeWeights.bQ (θ : TfeWeights w p d_k) : Fin d_k → ℝ :=
  θ.attn.wq.bias

/-- Key projection matrix `W_K ∈ ℝ^{d_k × d_k}` from `θ.attn.wk`. -/
abbrev TfeWeights.wK (θ : TfeWeights w p d_k) : Matrix (Fin d_k) (Fin d_k) ℝ :=
  θ.attn.wk.weight

/-- Key bias vector `b_K ∈ ℝ^{d_k}` from `θ.attn.wk`. -/
abbrev TfeWeights.bK (θ : TfeWeights w p d_k) : Fin d_k → ℝ :=
  θ.attn.wk.bias

/-- Value projection matrix `W_V ∈ ℝ^{d_k × d_k}` from `θ.attn.wv`. -/
abbrev TfeWeights.wV (θ : TfeWeights w p d_k) : Matrix (Fin d_k) (Fin d_k) ℝ :=
  θ.attn.wv.weight

/-- Value bias vector `b_V ∈ ℝ^{d_k}` from `θ.attn.wv`. -/
abbrev TfeWeights.bV (θ : TfeWeights w p d_k) : Fin d_k → ℝ :=
  θ.attn.wv.bias

/-- Second feedforward readout weight matrix `W_{L2} ∈ ℝ^{p × (w + p)}` from `θ.readout2`. -/
abbrev TfeWeights.wL2 (θ : TfeWeights w p d_k) : Matrix (Fin p) (Fin (w + p)) ℝ :=
  θ.readout2.weight

/-- Second feedforward readout bias vector `b_{L2} ∈ ℝ^p` from `θ.readout2`. -/
abbrev TfeWeights.bL2 (θ : TfeWeights w p d_k) : Fin p → ℝ :=
  θ.readout2.bias

/-- Linear embedding map `G(u) : Matrix (Fin (w + p)) (Fin d_k) ℝ` of eq. `\label{fun:Z1}`
stacking past data `Xp * wEm1ᵀ + 1 * bEm1ᵀ` over future inputs `u * wEm2ᵀ + 1 * bEm2ᵀ`. -/
def embedZ1 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  Fin.addCases
    (fun i c ↦ (Xp * θ.wEm1ᵀ) i c + θ.bEm1 c)
    (fun j c ↦ u j * θ.wEm2 c 0 + θ.bEm2 c)

/-- Definitional unfolding of `embedZ1`. -/
theorem embedZ1_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    embedZ1 θ Xp u =
      Fin.addCases
        (fun i c ↦ (Xp * θ.wEm1ᵀ) i c + θ.bEm1 c)
        (fun j c ↦ u j * θ.wEm2 c 0 + θ.bEm2 c) :=
  rfl

@[simp]
lemma embedZ1_castAdd (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p)
    (i : Fin w) (c : Fin d_k) :
    embedZ1 θ Xp u (Fin.castAdd p i) c = (Xp * θ.wEm1ᵀ) i c + θ.bEm1 c := by
  simp [embedZ1]

@[simp]
lemma embedZ1_natAdd (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p)
    (j : Fin p) (c : Fin d_k) :
    embedZ1 θ Xp u (Fin.natAdd w j) c = u j * θ.wEm2 c 0 + θ.bEm2 c := by
  simp [embedZ1]

/-- The past-window rows of `embedZ1` coincide with `θ.em1.eval` on each past row `Xp i`. -/
theorem embedZ1_castAdd_eq_eval (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) (i : Fin w) :
    embedZ1 θ Xp u (Fin.castAdd p i) = θ.em1.eval (Xp i) := by
  ext c
  simp only [embedZ1_castAdd, NeuralNetwork.AffineLayer.eval_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The future-input rows of `embedZ1` coincide with `θ.em2.eval` on each scalar input `u j`. -/
theorem embedZ1_natAdd_eq_eval (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) (j : Fin p) :
    embedZ1 θ Xp u (Fin.natAdd w j) = θ.em2.eval (fun _ ↦ u j) := by
  ext c
  simp only [embedZ1_natAdd, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one]
  ring

/-- Linear part of the embedding map `u ↦ G(u) - G(0)` into `MatVec (w + p) d_k`. -/
def embedZ1Linear (θ : TfeWeights w p d_k) : Vec p →ₗ[ℝ] MatVec (w + p) d_k where
  toFun u := matToVec (Fin.addCases (fun _ _ ↦ 0) (fun j c ↦ u j * θ.wEm2 c 0))
  map_add' u v := by
    ext ⟨i, c⟩
    simp only [matToVec, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply]
    refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right, add_mul]
  map_smul' a u := by
    ext ⟨i, c⟩
    simp only [RingHom.id_apply, matToVec, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply,
      smul_eq_mul]
    refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right, mul_assoc]

/-- Affine embedding map `u ↦ matToVec (embedZ1 θ Xp u)`. -/
def embedZ1Affine (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Vec p →ᵃ[ℝ] MatVec (w + p) d_k where
  toFun u := matToVec (embedZ1 θ Xp u)
  linear := embedZ1Linear θ
  map_vadd' v u := by
    ext ⟨i, c⟩
    simp only [vadd_eq_add, matToVec, embedZ1, embedZ1Linear, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply]
    refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right, add_mul]
      ring

@[simp]
lemma embedZ1Affine_apply (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) :
    embedZ1Affine θ Xp u = matToVec (embedZ1 θ Xp u) := rfl

/-- Query matrix `Q(Z₁) = Z₁ W_Qᵀ + 1 b_Qᵀ`. -/
def queryMat (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  fun i c ↦ (Z₁ * θ.wQᵀ) i c + θ.bQ c

/-- Key matrix `K(Z₁) = Z₁ W_Kᵀ + 1 b_Kᵀ`. -/
def keyMat (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  fun i c ↦ (Z₁ * θ.wKᵀ) i c + θ.bK c

/-- Value matrix `V(Z₁) = Z₁ W_Vᵀ + 1 b_Vᵀ`. -/
def valueMat (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  fun i c ↦ (Z₁ * θ.wVᵀ) i c + θ.bV c

@[simp]
lemma queryMat_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (c : Fin d_k) :
    queryMat θ Z₁ i c = (Z₁ * θ.wQᵀ) i c + θ.bQ c := rfl

@[simp]
lemma keyMat_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (c : Fin d_k) :
    keyMat θ Z₁ i c = (Z₁ * θ.wKᵀ) i c + θ.bK c := rfl

@[simp]
lemma valueMat_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (c : Fin d_k) :
    valueMat θ Z₁ i c = (Z₁ * θ.wVᵀ) i c + θ.bV c := rfl

/-- `queryMat θ Z₁` evaluates `θ.attn.wq.eval` row-wise on `Z₁`. -/
theorem queryMat_eq_eval (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    queryMat θ Z₁ = fun i ↦ θ.attn.wq.eval (Z₁ i) := by
  ext i c
  simp only [queryMat_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- `keyMat θ Z₁` evaluates `θ.attn.wk.eval` row-wise on `Z₁`. -/
theorem keyMat_eq_eval (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    keyMat θ Z₁ = fun i ↦ θ.attn.wk.eval (Z₁ i) := by
  ext i c
  simp only [keyMat_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- `valueMat θ Z₁` evaluates `θ.attn.wv.eval` row-wise on `Z₁`. -/
theorem valueMat_eq_eval (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    valueMat θ Z₁ = fun i ↦ θ.attn.wv.eval (Z₁ i) := by
  ext i c
  simp only [valueMat_apply, NeuralNetwork.AffineLayer.eval_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- `i`-th query row `q_i(Z₁) ∈ Vec d_k`. -/
def queryRow (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) : Vec d_k :=
  matRow (queryMat θ Z₁) i

/-- `j`-th key row `k_j(Z₁) ∈ Vec d_k`. -/
def keyRow (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (j : Fin (w + p)) : Vec d_k :=
  matRow (keyMat θ Z₁) j

/-- `j`-th value column `v_j(Z₁) ∈ Vec (w + p)`. -/
def valueCol (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (j : Fin d_k) : Vec (w + p) :=
  matCol (valueMat θ Z₁) j

@[simp]
lemma queryRow_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (c : Fin d_k) :
    queryRow θ Z₁ i c = (Z₁ * θ.wQᵀ) i c + θ.bQ c := rfl

@[simp]
lemma keyRow_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (j : Fin (w + p)) (c : Fin d_k) :
    keyRow θ Z₁ j c = (Z₁ * θ.wKᵀ) j c + θ.bK c := rfl

@[simp]
lemma valueCol_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (j : Fin d_k) (i : Fin (w + p)) :
    valueCol θ Z₁ j i = (Z₁ * θ.wVᵀ) i j + θ.bV j := rfl

/-- Difference `q_i(Z₁) - q_i(Z₁')` expressed via `[W_Q (Z₁ - Z₁')ᵀ]_i`. -/
theorem queryRow_sub (θ : TfeWeights w p d_k) (Z₁ Z₁' : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (c : Fin d_k) :
    (queryRow θ Z₁ i - queryRow θ Z₁' i) c = (θ.wQ *ᵥ (Z₁ i - Z₁' i)) c := by
  simp only [PiLp.sub_apply, queryRow_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Pi.sub_apply]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Difference `k_j(Z₁) - k_j(Z₁')` expressed via `[W_K (Z₁ - Z₁')ᵀ]_j`. -/
theorem keyRow_sub (θ : TfeWeights w p d_k) (Z₁ Z₁' : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (j : Fin (w + p)) (c : Fin d_k) :
    (keyRow θ Z₁ j - keyRow θ Z₁' j) c = (θ.wK *ᵥ (Z₁ j - Z₁' j)) c := by
  simp only [PiLp.sub_apply, keyRow_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Pi.sub_apply]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Difference `v_j(Z₁) - v_j(Z₁')` expressed via `((Z₁ - Z₁') W_Vᵀ)ᵢⱼ`. -/
theorem valueCol_sub (θ : TfeWeights w p d_k) (Z₁ Z₁' : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (j : Fin d_k) (i : Fin (w + p)) :
    (valueCol θ Z₁ j - valueCol θ Z₁' j) i = (θ.wV * (Z₁ - Z₁')ᵀ) j i := by
  simp only [PiLp.sub_apply, valueCol_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Attention pre-softmax bilinear matrix `P(Z₁) = Q(Z₁) K(Z₁)ᵀ`. -/
def attnLogits (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    Matrix (Fin (w + p)) (Fin (w + p)) ℝ :=
  queryMat θ Z₁ * (keyMat θ Z₁)ᵀ

/-- Entry `(i, j)` of `P(Z₁)` equals the inner product `⟪q_i(Z₁), k_j(Z₁)⟫_ℝ`. -/
theorem attnLogits_apply (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i j : Fin (w + p)) :
    attnLogits θ Z₁ i j = ⟪queryRow θ Z₁ i, keyRow θ Z₁ j⟫_ℝ := by
  simp only [attnLogits, Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, queryRow_apply, keyRow_apply, queryMat_apply, keyMat_apply]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- Row-wise softmax `R = softmax(P)` applying `Finset.softmax Finset.univ` to each row. -/
noncomputable def rowSoftmax {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (Finset.univ : Finset (Fin n)).softmax (P i) j

lemma rowSoftmax_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowSoftmax P i j = (Finset.univ : Finset (Fin n)).softmax (P i) j := rfl

theorem rowSoftmax_pos {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 < rowSoftmax P i j :=
  Finset.softmax_pos (Finset.univ_nonempty_iff.mpr ⟨j⟩) (P i) j

theorem rowSoftmax_le_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowSoftmax P i j ≤ 1 :=
  Finset.softmax_le_one (P i) (Finset.mem_univ j)

theorem sum_rowSoftmax_eq_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, rowSoftmax P i j = 1 :=
  Finset.sum_softmax (Finset.univ_nonempty_iff.mpr ⟨i⟩) (P i)

/-- Stage-3 bilinear product `S(R, Z₁) = R V(Z₁)`. -/
def attnOutput (θ : TfeWeights w p d_k) (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  R * valueMat θ Z₁

/-- Entry `(i, j)` of `S(R, Z₁)` equals `⟪row_i(R), v_j(Z₁)⟫_ℝ`. -/
theorem attnOutput_apply (θ : TfeWeights w p d_k) (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i : Fin (w + p)) (j : Fin d_k) :
    attnOutput θ R Z₁ i j = ⟪matRow R i, valueCol θ Z₁ j⟫_ℝ := by
  simp only [attnOutput, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    matRow_apply, valueCol_apply, valueMat_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Unscaled self-attention output `S(softmax(P(Z₁)), Z₁)`. -/
noncomputable def unscaledAttnScore (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) : Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  attnOutput θ (rowSoftmax (attnLogits θ Z₁)) Z₁

/-- Scaled self-attention output `Z₂ = softmax((√d_k)⁻¹ • Q Kᵀ) V` of eq. `\label{fun:Z2}`. -/
noncomputable def scaledAttnScore (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) : Matrix (Fin (w + p)) (Fin d_k) ℝ :=
  attnOutput θ (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁)) Z₁

/-- Definitional unfolding of `unscaledAttnScore`. -/
theorem unscaledAttnScore_def (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    unscaledAttnScore θ Z₁ = attnOutput θ (rowSoftmax (attnLogits θ Z₁)) Z₁ :=
  rfl

/-- Definitional unfolding of `scaledAttnScore`. -/
theorem scaledAttnScore_def (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    scaledAttnScore θ Z₁ =
      attnOutput θ (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁)) Z₁ :=
  rfl

/-- `scaledAttnScore θ Z₁` agrees with `θ.attn.eval (NeuralNetwork.fullMask (w + p) (w + p))
Z₁ Z₁` for all dimensions `w p d_k : ℕ`. -/
theorem scaledAttnScore_eq_attentionHead_eval (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    scaledAttnScore θ Z₁ = θ.attn.eval (NeuralNetwork.fullMask (w + p) (w + p)) Z₁ Z₁ := by
  refine funext fun i ↦ funext fun a ↦ ?_
  have hL : (scaledAttnScore θ Z₁ : Fin (w + p) → Fin d_k → ℝ) i a =
      ∑ j : Fin (w + p),
        rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁) i j * valueMat θ Z₁ j a := by
    change (attnOutput θ (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁)) Z₁) i a = _
    rw [attnOutput, Matrix.mul_apply]
  have hR : θ.attn.eval (NeuralNetwork.fullMask (w + p) (w + p)) Z₁ Z₁ i a =
      ∑ j : Fin (w + p),
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask (w + p) (w + p))
          (fun r ↦ θ.attn.wq.eval (Z₁ r)) (fun r ↦ θ.attn.wk.eval (Z₁ r)) i j *
          θ.attn.wv.eval (Z₁ j) a := rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hw :
      rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁) i j =
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask (w + p) (w + p))
          (fun r ↦ θ.attn.wq.eval (Z₁ r)) (fun r ↦ θ.attn.wk.eval (Z₁ r)) i j := by
    rw [rowSoftmax_apply,
      NeuralNetwork.attentionWeights_of_mem _ _ _ i (NeuralNetwork.mem_fullMask i j)]
    congr 1
    ext r
    have hq : θ.attn.wq.eval (Z₁ i) = (queryMat θ Z₁ : Fin (w + p) → Fin d_k → ℝ) i :=
      congrFun (queryMat_eq_eval θ Z₁).symm i
    have hk : θ.attn.wk.eval (Z₁ r) = (keyMat θ Z₁ : Fin (w + p) → Fin d_k → ℝ) r :=
      congrFun (keyMat_eq_eval θ Z₁).symm r
    rw [hq, hk]
    simp only [Matrix.smul_apply, smul_eq_mul, NeuralNetwork.attentionScore_def, attnLogits,
      Matrix.mul_apply, Matrix.transpose_apply, div_eq_inv_mul]
  have hv : valueMat θ Z₁ j a = θ.attn.wv.eval (Z₁ j) a :=
    congrFun (congrFun (valueMat_eq_eval θ Z₁) j) a
  rw [hw, hv]

/-- Rescales query weights and biases by `(Real.sqrt d_k)⁻¹` so unscaled `P = Q Kᵀ` reproduces
the scaled attention logits `((Real.sqrt d_k)⁻¹ • Q Kᵀ)` of eq. `\label{fun:Z2}`. -/
noncomputable def TfeWeights.scaleQK (θ : TfeWeights w p d_k) : TfeWeights w p d_k :=
  { θ with
    attn :=
      { θ.attn with
        wq :=
          { weight := (Real.sqrt d_k)⁻¹ • θ.attn.wq.weight
            bias := (Real.sqrt d_k)⁻¹ • θ.attn.wq.bias } } }

@[simp]
lemma TfeWeights.scaleQK_em1 (θ : TfeWeights w p d_k) : θ.scaleQK.em1 = θ.em1 := rfl

@[simp]
lemma TfeWeights.scaleQK_wEm1 (θ : TfeWeights w p d_k) : θ.scaleQK.wEm1 = θ.wEm1 := rfl

@[simp]
lemma TfeWeights.scaleQK_bEm1 (θ : TfeWeights w p d_k) : θ.scaleQK.bEm1 = θ.bEm1 := rfl

@[simp]
lemma TfeWeights.scaleQK_em2 (θ : TfeWeights w p d_k) : θ.scaleQK.em2 = θ.em2 := rfl

@[simp]
lemma TfeWeights.scaleQK_wEm2 (θ : TfeWeights w p d_k) : θ.scaleQK.wEm2 = θ.wEm2 := rfl

@[simp]
lemma TfeWeights.scaleQK_bEm2 (θ : TfeWeights w p d_k) : θ.scaleQK.bEm2 = θ.bEm2 := rfl

@[simp]
lemma TfeWeights.scaleQK_wQ (θ : TfeWeights w p d_k) :
    θ.scaleQK.wQ = (Real.sqrt d_k)⁻¹ • θ.wQ := rfl

@[simp]
lemma TfeWeights.scaleQK_bQ (θ : TfeWeights w p d_k) :
    θ.scaleQK.bQ = (Real.sqrt d_k)⁻¹ • θ.bQ := rfl

@[simp]
lemma TfeWeights.scaleQK_wK (θ : TfeWeights w p d_k) : θ.scaleQK.wK = θ.wK := rfl

@[simp]
lemma TfeWeights.scaleQK_bK (θ : TfeWeights w p d_k) : θ.scaleQK.bK = θ.bK := rfl

@[simp]
lemma TfeWeights.scaleQK_wV (θ : TfeWeights w p d_k) : θ.scaleQK.wV = θ.wV := rfl

@[simp]
lemma TfeWeights.scaleQK_bV (θ : TfeWeights w p d_k) : θ.scaleQK.bV = θ.bV := rfl

@[simp]
lemma TfeWeights.scaleQK_wL1 (θ : TfeWeights w p d_k) : θ.scaleQK.wL1 = θ.wL1 := rfl

@[simp]
lemma TfeWeights.scaleQK_bL1 (θ : TfeWeights w p d_k) : θ.scaleQK.bL1 = θ.bL1 := rfl

@[simp]
lemma TfeWeights.scaleQK_readout2 (θ : TfeWeights w p d_k) :
    θ.scaleQK.readout2 = θ.readout2 := rfl

@[simp]
lemma TfeWeights.scaleQK_wL2 (θ : TfeWeights w p d_k) : θ.scaleQK.wL2 = θ.wL2 := rfl

@[simp]
lemma TfeWeights.scaleQK_bL2 (θ : TfeWeights w p d_k) : θ.scaleQK.bL2 = θ.bL2 := rfl

/-- Rescaling query weights by `(√d_k)⁻¹` identifies `scaledAttnScore θ` with
`unscaledAttnScore θ.scaleQK`. -/
theorem scaledAttnScore_eq_unscaledAttnScore_scaleQK (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    scaledAttnScore θ Z₁ = unscaledAttnScore θ.scaleQK Z₁ := by
  have hQ : queryMat θ.scaleQK Z₁ = (Real.sqrt d_k)⁻¹ • queryMat θ Z₁ := by
    ext i c
    simp only [queryMat_apply, TfeWeights.scaleQK_wQ, TfeWeights.scaleQK_bQ, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.transpose_smul, Matrix.mul_smul]
    ring
  have hP : attnLogits θ.scaleQK Z₁ = (Real.sqrt d_k)⁻¹ • attnLogits θ Z₁ := by
    simp only [attnLogits, hQ, Matrix.smul_mul]
    rfl
  have hV : valueMat θ.scaleQK Z₁ = valueMat θ Z₁ := rfl
  rw [scaledAttnScore_def, unscaledAttnScore_def, attnOutput, attnOutput, hP, hV]

/-- Linear feedforward readout `Y(Z₁, s) = W_{L2} ((Z₁ + s) W_{L1} + b_{L1}) + b_{L2}` of
eq. `\label{fun:Y}` mapping `(Z₁, s)` to `Vec p`. -/
def readoutY (θ : TfeWeights w p d_k) (Z₁ s : Matrix (Fin (w + p)) (Fin d_k) ℝ) : Vec p :=
  WithLp.toLp 2 (θ.readout2.eval ((Z₁ + s) *ᵥ θ.wL1 + θ.bL1))

/-- Definitional unfolding of `readoutY`. -/
theorem readoutY_def (θ : TfeWeights w p d_k) (Z₁ s : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    readoutY θ Z₁ s = WithLp.toLp 2 (θ.wL2 *ᵥ ((Z₁ + s) *ᵥ θ.wL1 + θ.bL1) + θ.bL2) :=
  rfl

/-- Express `readoutY` via `θ.readout2.eval`. -/
theorem readoutY_eq_eval (θ : TfeWeights w p d_k) (Z₁ s : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    readoutY θ Z₁ s = WithLp.toLp 2 (θ.readout2.eval ((Z₁ + s) *ᵥ θ.wL1 + θ.bL1)) :=
  rfl

/-- Linear part of `readoutY` in `(Z₁, s) : MatVec (w + p) d_k × MatVec (w + p) d_k`. -/
def readoutYLinear (θ : TfeWeights w p d_k) :
    MatVec (w + p) d_k × MatVec (w + p) d_k →ₗ[ℝ] Vec p where
  toFun z := WithLp.toLp 2 (θ.wL2 *ᵥ ((vecToMat z.1 + vecToMat z.2) *ᵥ θ.wL1))
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, vecToMat_apply,
      Prod.fst_add, Prod.snd_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  map_smul' a x := by
    ext j
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.add_apply, vecToMat_apply, Prod.smul_fst, Prod.smul_snd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring

@[simp]
lemma readoutYLinear_apply (θ : TfeWeights w p d_k)
    (z : MatVec (w + p) d_k × MatVec (w + p) d_k) :
    readoutYLinear θ z =
      WithLp.toLp 2 (θ.wL2 *ᵥ ((vecToMat z.1 + vecToMat z.2) *ᵥ θ.wL1)) :=
  rfl

/-- Affine readout map `(Z₁, s) ↦ readoutY θ (vecToMat Z₁) (vecToMat s)`. -/
def readoutYAffine (θ : TfeWeights w p d_k) :
    MatVec (w + p) d_k × MatVec (w + p) d_k →ᵃ[ℝ] Vec p where
  toFun z := readoutY θ (vecToMat z.1) (vecToMat z.2)
  linear := readoutYLinear θ
  map_vadd' z dv := by
    ext j
    simp only [vadd_eq_add, readoutY_def, readoutYLinear_apply, PiLp.add_apply, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.add_apply, vecToMat_apply, Prod.fst_add, Prod.snd_add]
    rw [← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_add, Finset.mul_sum]
    rw [← add_assoc, add_left_inj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring

@[simp]
lemma readoutYAffine_apply (θ : TfeWeights w p d_k) (z : MatVec (w + p) d_k × MatVec (w + p) d_k) :
    readoutYAffine θ z = readoutY θ (vecToMat z.1) (vecToMat z.2) := rfl

/-- End-to-end transformer encoder prediction `Y(u)` with `1 / √d_k` attention scaling from
eqs. `\label{fun:Z1}`–`\label{fun:Y}`. -/
noncomputable def tfePredict (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) : Vec p :=
  let Z₁ := embedZ1 θ Xp u
  readoutY θ Z₁ (scaledAttnScore θ Z₁)

/-- Definitional unfolding of `tfePredict`. -/
theorem tfePredict_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    tfePredict θ Xp u = readoutY θ (embedZ1 θ Xp u) (scaledAttnScore θ (embedZ1 θ Xp u)) :=
  rfl

/-- Scaled transformer encoder prediction `Y(u)` matching `tfePredict`. -/
noncomputable abbrev tfePredictScaled (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) : Vec p :=
  tfePredict θ Xp u

/-- Definitional unfolding of `tfePredictScaled`. -/
theorem tfePredictScaled_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) :
    tfePredictScaled θ Xp u =
      readoutY θ (embedZ1 θ Xp u) (scaledAttnScore θ (embedZ1 θ Xp u)) :=
  rfl

/-- Rescaling query weights by `(√d_k)⁻¹` identifies `tfePredict θ` with the unscaled readout
evaluated at `θ.scaleQK`. -/
theorem tfePredict_eq_unscaled_scaleQK (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (u : Vec p) :
    tfePredict θ Xp u =
      readoutY θ.scaleQK (embedZ1 θ.scaleQK Xp u)
        (unscaledAttnScore θ.scaleQK (embedZ1 θ.scaleQK Xp u)) := by
  have hZ : embedZ1 θ.scaleQK Xp u = embedZ1 θ Xp u := rfl
  have hR : ∀ Z₁ s, readoutY θ.scaleQK Z₁ s = readoutY θ Z₁ s := fun _ _ ↦ rfl
  rw [tfePredict_def, hZ, hR, scaledAttnScore_eq_unscaledAttnScore_scaleQK]

/-- End-to-end predictor expressed directly via `θ.attn.eval` and `θ.readout2.eval`. -/
theorem tfePredict_eq_eval (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    tfePredict θ Xp u =
      let Z₁ := embedZ1 θ Xp u
      WithLp.toLp 2
        (θ.readout2.eval
          ((Z₁ + Matrix.of (θ.attn.eval (NeuralNetwork.fullMask (w + p) (w + p)) Z₁ Z₁)) *ᵥ
            θ.wL1 + θ.bL1)) := by
  have hattn :
      scaledAttnScore θ (embedZ1 θ Xp u) =
        Matrix.of (θ.attn.eval (NeuralNetwork.fullMask (w + p) (w + p))
          (embedZ1 θ Xp u) (embedZ1 θ Xp u)) :=
    scaledAttnScore_eq_attentionHead_eval θ (embedZ1 θ Xp u)
  rw [tfePredict_def, hattn, readoutY_eq_eval]

/-- Mean value of a `Vec p` vector. -/
noncomputable def vecMean (y : Vec p) : ℝ :=
  (p : ℝ)⁻¹ * ∑ i : Fin p, y i

/-- Centered vector `y - 1 * mean(y)`. -/
noncomputable def centeredVec (y : Vec p) : Vec p :=
  y - WithLp.toLp 2 (fun _ ↦ vecMean y)

/-- Best Fit Ratio `BFR = max(0, 1 - ‖Y - Y^true‖₂ / ‖Y^true - mean(Y^true)‖₂)` of
eq. `\label{fun:BFR}`. -/
noncomputable def bestFitRatio (yPred yTrue : Vec p) : ℝ :=
  max 0 (1 - ‖yPred - yTrue‖ / ‖centeredVec yTrue‖)

theorem bestFitRatio_nonneg (yPred yTrue : Vec p) : 0 ≤ bestFitRatio yPred yTrue :=
  le_max_left 0 _

theorem bestFitRatio_le_one (yPred yTrue : Vec p) : bestFitRatio yPred yTrue ≤ 1 := by
  refine max_le zero_le_one ?_
  have hdiv : 0 ≤ ‖yPred - yTrue‖ / ‖centeredVec yTrue‖ :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith

theorem bestFitRatio_eq_one_iff {yPred yTrue : Vec p} (hvar : centeredVec yTrue ≠ 0) :
    bestFitRatio yPred yTrue = 1 ↔ yPred = yTrue := by
  have hpos : 0 < ‖centeredVec yTrue‖ := norm_pos_iff.mpr hvar
  simp only [bestFitRatio]
  constructor
  · intro h
    have h1 : 1 - ‖yPred - yTrue‖ / ‖centeredVec yTrue‖ = 1 := by
      rcases max_cases (0 : ℝ) (1 - ‖yPred - yTrue‖ / ‖centeredVec yTrue‖) with
        ⟨hmax, _⟩ | ⟨hmax, _⟩
      · linarith
      · exact hmax.symm.trans h
    have hdiv0 : ‖yPred - yTrue‖ / ‖centeredVec yTrue‖ = 0 := by linarith
    have hn0 : ‖yPred - yTrue‖ = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hpos.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  · rintro rfl
    simp [sub_self]

end TfePredictor

end Papers.arxiv_2605_14846
