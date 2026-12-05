module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Qiaosheng Zhang, Xia Hu,
   Xingcheng Xu, "RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning",
   arXiv:2602.04224 (v1), https://arxiv.org/abs/2602.04224v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# In-Context Learning as Implicit Gradient Descent (`arXiv:2602.04224v1`, Appendix A.2)

Formalizes Proposition 1 (`\label{prop:icl_gd}`, restated from von Oswald et al., 2023) in
Section A.2 of Zeming Wei, Qiaosheng Zhang, Xia Hu, and Xingcheng Xu,
*RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning* (`arXiv:2602.04224v1`).

## Main Results

- `linearRegressionLoss`, `linearRegressionGrad`, `hasGradientAt_linearRegressionLoss`:
  defines the scalar squared-error loss and proves its Fréchet gradient (Eq. (45)).
- `gdStep`, `gdStep_eq_add`, `gdStep_zero`, `gdPrediction`, `gdPrediction_zero`:
  formalizes one gradient descent update and its prediction formula (Eqs. (45), (49), (53)).
- `queryProjMatrix`, `keyProjMatrix`, `valueProjMatrix`, `scalarMatrixSelfAttentionUpdate`,
  `tokenToSumVec_linearSelfAttentionUpdate`,
  `exists_scalarLinearSelfAttention_eq_gdPrediction_zero`:
  connects the `(d + 1) × (d + 1)` block projection matrices to linear self-attention (Eqs.
  (58)–(71)) and proves the scalar equivalence under `β * η = 1`.
- `residualSelfAttention_eq_gdPrediction`: covers nonzero initialization `wOld` (Appendix A.3).
- `matrixLinearRegressionLoss`, `matrixLinearRegressionGrad`,
  `hasFDerivAt_matrixLinearRegressionLoss`, `matrixGdStep_zero_mulVec`:
  verifies the Fréchet derivative and prediction formula for multi-output matrices
  `W : Matrix (Fin m) (Fin d) ℝ`.
- `proposition_1_icl_gd` and `exists_icl_gd_witness`: proves the full multi-output existential
  Proposition 1 for general matrix-parameterized linear self-attention and provides a concrete
  non-degenerate witness (`d = 2, m = 1, t = 2, η = 1 / 2, β = 2`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_04224

open scoped InnerProductSpace Matrix

/-! ### 1. Scalar-Output Linear Regression Objective and Gradient -/

/-- Squared-error linear regression loss `L(w) = (1 / 2) * ∑ i, (⟪w, x i⟫_ℝ - y i) ^ 2`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Proposition 1. -/
noncomputable def linearRegressionLoss {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin t, (⟪w, x i⟫_ℝ - y i) ^ 2

theorem linearRegressionLoss_def {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) :
    linearRegressionLoss x y = fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin t, (⟪w, x i⟫_ℝ - y i) ^ 2 := by
  rfl

@[simp] theorem linearRegressionLoss_apply {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    linearRegressionLoss x y w = (1 / 2 : ℝ) * ∑ i : Fin t, (⟪w, x i⟫_ℝ - y i) ^ 2 := by rfl

/-- Nonnegativity of `linearRegressionLoss`. -/
theorem linearRegressionLoss_nonneg {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ linearRegressionLoss x y w := by
  rw [linearRegressionLoss_apply]; positivity

/-- Exact gradient `∇ L(w) = ∑ i, (⟪w, x i⟫_ℝ - y i) • x i` of `linearRegressionLoss x y`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
noncomputable def linearRegressionGrad {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin t, (⟪w, x i⟫_ℝ - y i) • x i

theorem linearRegressionGrad_def {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) :
    linearRegressionGrad x y = fun w ↦ ∑ i : Fin t, (⟪w, x i⟫_ℝ - y i) • x i := by rfl

@[simp] theorem linearRegressionGrad_apply {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    linearRegressionGrad x y w = ∑ i : Fin t, (⟪w, x i⟫_ℝ - y i) • x i := by rfl

/-- At zero weights `w = 0`, the gradient evaluates to `- ∑ i, y i • x i`. -/
theorem linearRegressionGrad_zero {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) : linearRegressionGrad x y 0 = -∑ i : Fin t, y i • x i := by
  rw [linearRegressionGrad_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [neg_smul]

private theorem hasFDerivAt_sq_inner_sub {d : ℕ} (xi : EuclideanSpace ℝ (Fin d))
    (yi : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ (⟪u, xi⟫_ℝ - yi) ^ 2)
      ((2 * (⟪w, xi⟫_ℝ - yi)) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) xi)) w := by
  have hinner : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, xi⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) xi) w := by
    convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) xi).hasFDerivAt (x := w)
      using 1
    ext u
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hpow := (hinner.sub_const yi).pow 2
  simpa [nsmul_eq_mul, mul_assoc] using hpow

/-- Fréchet gradient of `linearRegressionLoss x y` at `w`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
theorem hasGradientAt_linearRegressionLoss {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (linearRegressionLoss x y) (linearRegressionGrad x y w) w := by
  rw [hasGradientAt_iff_hasFDerivAt, linearRegressionLoss_def, linearRegressionGrad_apply]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin t)),
      HasFDerivAt (fun u ↦ (⟪u, x i⟫_ℝ - y i) ^ 2)
        ((2 * (⟪w, x i⟫_ℝ - y i)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x i)) w :=
    fun i _ ↦ hasFDerivAt_sq_inner_sub (x i) (y i) w
  have hsum : HasFDerivAt (fun u ↦ ∑ i : Fin t, (⟪u, x i⟫_ℝ - y i) ^ 2)
      (∑ i : Fin t, (2 * (⟪w, x i⟫_ℝ - y i)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x i)) w := by
    convert HasFDerivAt.sum hterm using 1
    ext u; simp
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_smul]; ring_nf

/-- Evaluation of `gradient (linearRegressionLoss x y) w`. -/
theorem gradient_linearRegressionLoss {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (linearRegressionLoss x y) w = linearRegressionGrad x y w :=
  (hasGradientAt_linearRegressionLoss x y w).gradient

/-! ### 2. Gradient Descent Update and Prediction -/

/-- One step of gradient descent on `linearRegressionLoss x y` with step size `η`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
noncomputable def gdStep {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  wOld - η • linearRegressionGrad x y wOld

theorem gdStep_def {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ) (η : ℝ) :
    gdStep x y η = fun wOld ↦ wOld - η • linearRegressionGrad x y wOld := by rfl

@[simp] theorem gdStep_apply {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld : EuclideanSpace ℝ (Fin d)) :
    gdStep x y η wOld = wOld - η • linearRegressionGrad x y wOld := by rfl

/-- Expanded additive form `w_new = w_old + η * ∑ i, (y i - ⟪w_old, x i⟫) • x i`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45) and Appendix A.3, Eq. (83). -/
theorem gdStep_eq_add {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld : EuclideanSpace ℝ (Fin d)) :
    gdStep x y η wOld = wOld + η • ∑ i : Fin t, (y i - ⟪wOld, x i⟫_ℝ) • x i := by
  rw [gdStep_apply, linearRegressionGrad_apply, sub_eq_add_neg, ← smul_neg,
    ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul, neg_sub]

/-- Zero-shot gradient descent update from initialization `w_old = 0`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (49). -/
theorem gdStep_zero {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ) (η : ℝ) :
    gdStep x y η 0 = η • ∑ i : Fin t, y i • x i := by
  rw [gdStep_eq_add, zero_add]; simp

/-- Prediction `⟪gdStep x y η wOld, x₀⟫_ℝ` on query `x₀` after one gradient descent step.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (53). -/
noncomputable def gdPrediction {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gdStep x y η wOld, x₀⟫_ℝ

theorem gdPrediction_def {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld : EuclideanSpace ℝ (Fin d)) :
    gdPrediction x y η wOld = fun x₀ ↦ ⟪gdStep x y η wOld, x₀⟫_ℝ := by rfl

@[simp] theorem gdPrediction_apply {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld x₀ : EuclideanSpace ℝ (Fin d)) :
    gdPrediction x y η wOld x₀ = ⟪gdStep x y η wOld, x₀⟫_ℝ := by rfl

/-- Expanded prediction formula for general initialization `wOld`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.3, Eq. (83). -/
theorem gdPrediction_eq_add {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (wOld x₀ : EuclideanSpace ℝ (Fin d)) :
    gdPrediction x y η wOld x₀ =
      ⟪wOld, x₀⟫_ℝ + η * ∑ i : Fin t, (y i - ⟪wOld, x i⟫_ℝ) * ⟪x i, x₀⟫_ℝ := by
  rw [gdPrediction_apply, gdStep_eq_add, inner_add_left, real_inner_smul_left,
    sum_inner, Finset.mul_sum, Finset.mul_sum]
  simp [real_inner_smul_left]

/-- Zero-shot gradient descent prediction `ŷ₀ = η * ∑ i, ⟪x i, x₀⟫_ℝ * y i` from `wOld = 0`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (53). -/
theorem gdPrediction_zero {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gdPrediction x y η 0 x₀ = η * ∑ i : Fin t, ⟪x i, x₀⟫_ℝ * y i := by
  rw [gdPrediction_eq_add]; simp [mul_comm]

/-! ### 3. Scalar Linear Self-Attention Construction and Equivalence -/

/-- Embedded token vector `e = (x, y) ∈ ℝ^d × ℝ` (Appendix A.2, Eqs. (58)–(66)). -/
abbrev TokenVec (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

/-- Standard Euclidean inner product `⟪u.1, v.1⟫_ℝ + u.2 * v.2` on `TokenVec d`. -/
noncomputable def tokenInner {d : ℕ} (u v : TokenVec d) : ℝ :=
  ⟪u.1, v.1⟫_ℝ + u.2 * v.2
theorem tokenInner_def {d : ℕ} : (@tokenInner d) = fun u v ↦ ⟪u.1, v.1⟫_ℝ + u.2 * v.2 := by rfl
@[simp] theorem tokenInner_apply {d : ℕ} (u v : TokenVec d) :
    tokenInner u v = ⟪u.1, v.1⟫_ℝ + u.2 * v.2 := by rfl

/-- Context token `(x, y)` encoding an in-context demonstration pair. -/
def contextToken {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : TokenVec d := (x, y)
theorem contextToken_def {d : ℕ} :
    (contextToken : EuclideanSpace ℝ (Fin d) → ℝ → TokenVec d) = fun x y ↦ (x, y) := by rfl
@[simp] theorem contextToken_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    contextToken x y = (x, y) := by rfl

/-- Query token `(x₀, 0)` with zero label slot (Appendix A.2, Eq. (62)). -/
noncomputable def queryToken {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) : TokenVec d := (x₀, 0)
theorem queryToken_def {d : ℕ} :
    (queryToken : EuclideanSpace ℝ (Fin d) → TokenVec d) = fun x₀ ↦ (x₀, 0) := by rfl
@[simp] theorem queryToken_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    queryToken x₀ = (x₀, 0) := by rfl

/-- Query projection `W_Q e = (e.1, 0)` extracting feature coordinates (Appendix A.2, Eq. (58)). -/
noncomputable def queryProj {d : ℕ} (e : TokenVec d) : TokenVec d := (e.1, 0)
theorem queryProj_def {d : ℕ} :
    (queryProj : TokenVec d → TokenVec d) = fun e ↦ (e.1, 0) := by rfl
@[simp] theorem queryProj_apply {d : ℕ} (e : TokenVec d) : queryProj e = (e.1, 0) := by rfl

/-- Key projection `W_K e = (e.1, 0)` extracting feature coordinates (Appendix A.2, Eq. (59)). -/
noncomputable def keyProj {d : ℕ} (e : TokenVec d) : TokenVec d := (e.1, 0)
theorem keyProj_def {d : ℕ} :
    (keyProj : TokenVec d → TokenVec d) = fun e ↦ (e.1, 0) := by rfl
@[simp] theorem keyProj_apply {d : ℕ} (e : TokenVec d) : keyProj e = (e.1, 0) := by rfl

/-- Value projection `W_V e = (0, e.2)` extracting the target slot (Appendix A.2, Eq. (60)). -/
noncomputable def valueProj {d : ℕ} (e : TokenVec d) : TokenVec d := (0, e.2)
theorem valueProj_def {d : ℕ} :
    (valueProj : TokenVec d → TokenVec d) = fun e ↦ (0, e.2) := by rfl
@[simp] theorem valueProj_apply {d : ℕ} (e : TokenVec d) : valueProj e = (0, e.2) := by rfl

/-- Block matrix `W_Q = blockDiag(I_d, 0)` on `Fin d ⊕ Unit` (Appendix A.2, Eq. (58)). -/
noncomputable def queryProjMatrix (d : ℕ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 0 0 0
theorem queryProjMatrix_def :
    queryProjMatrix = fun d ↦ Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 0 := by rfl
@[simp] theorem queryProjMatrix_apply (d : ℕ) :
    queryProjMatrix d = Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 0 := by rfl

/-- Block matrix `W_K = blockDiag(I_d, 0)` on `Fin d ⊕ Unit` (Appendix A.2, Eq. (59)). -/
noncomputable def keyProjMatrix (d : ℕ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 0 0 0
theorem keyProjMatrix_def :
    keyProjMatrix = fun d ↦ Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 0 := by rfl
@[simp] theorem keyProjMatrix_apply (d : ℕ) :
    keyProjMatrix d = Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 0 := by rfl

/-- Block matrix `W_V = blockDiag(0, 1)` on `Fin d ⊕ Unit` (Appendix A.2, Eq. (60)). -/
noncomputable def valueProjMatrix (d : ℕ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 0 0 1
theorem valueProjMatrix_def :
    valueProjMatrix = fun d ↦ Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 := by rfl
@[simp] theorem valueProjMatrix_apply (d : ℕ) :
    valueProjMatrix d = Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 := by rfl

/-- Coordinate representation of `TokenVec d` as a vector indexed by `Fin d ⊕ Unit`. -/
def tokenToSumVec {d : ℕ} (e : TokenVec d) : Fin d ⊕ Unit → ℝ :=
  Sum.elim e.1.ofLp (fun _ ↦ e.2)
theorem tokenToSumVec_def {d : ℕ} :
    (tokenToSumVec : TokenVec d → (Fin d ⊕ Unit → ℝ)) =
      fun e ↦ Sum.elim e.1.ofLp (fun _ ↦ e.2) := by rfl
@[simp] theorem tokenToSumVec_apply_inl {d : ℕ} (e : TokenVec d) (i : Fin d) :
    tokenToSumVec e (Sum.inl i) = e.1.ofLp i := by rfl
@[simp] theorem tokenToSumVec_apply_inr {d : ℕ} (e : TokenVec d) (u : Unit) :
    tokenToSumVec e (Sum.inr u) = e.2 := by rfl

/-- `queryProjMatrix d` acts on `tokenToSumVec e` identically to `queryProj e`. -/
theorem mulVec_queryProjMatrix {d : ℕ} (e : TokenVec d) :
    (queryProjMatrix d).mulVec (tokenToSumVec e) = tokenToSumVec (queryProj e) := by
  ext (i | u) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- `keyProjMatrix d` acts on `tokenToSumVec e` identically to `keyProj e`. -/
theorem mulVec_keyProjMatrix {d : ℕ} (e : TokenVec d) :
    (keyProjMatrix d).mulVec (tokenToSumVec e) = tokenToSumVec (keyProj e) := by
  ext (i | u) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- `valueProjMatrix d` acts on `tokenToSumVec e` identically to `valueProj e`. -/
theorem mulVec_valueProjMatrix {d : ℕ} (e : TokenVec d) :
    (valueProjMatrix d).mulVec (tokenToSumVec e) = tokenToSumVec (valueProj e) := by
  ext (i | u) <;> simp [Matrix.mulVec, dotProduct]

/-- Linear self-attention update `β⁻¹ • ∑ j, ⟪W_Q q, W_K ctx_j⟫_ℝ • W_V ctx_j` (Eq. (64)). -/
noncomputable def linearSelfAttentionUpdate {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d)
    (q : TokenVec d) : TokenVec d :=
  β⁻¹ • ∑ j : Fin t, tokenInner (queryProj q) (keyProj (ctx j)) • valueProj (ctx j)
theorem linearSelfAttentionUpdate_def {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d) :
    linearSelfAttentionUpdate β ctx =
      fun q ↦ β⁻¹ • ∑ j : Fin t, tokenInner (queryProj q) (keyProj (ctx j)) • valueProj (ctx j) :=
  by rfl
@[simp] theorem linearSelfAttentionUpdate_apply {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d)
    (q : TokenVec d) :
    linearSelfAttentionUpdate β ctx q =
      β⁻¹ • ∑ j : Fin t, tokenInner (queryProj q) (keyProj (ctx j)) • valueProj (ctx j) := by rfl

/-- Matrix-parameterized scalar linear self-attention update on `Fin d ⊕ Unit` (Eq. (64)). -/
noncomputable def scalarMatrixSelfAttentionUpdate {d t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Unit → ℝ)) (q : Fin d ⊕ Unit → ℝ) : Fin d ⊕ Unit → ℝ :=
  β⁻¹ • ∑ j : Fin t, (W_Q.mulVec q ⬝ᵥ W_K.mulVec (ctx j)) • W_V.mulVec (ctx j)
theorem scalarMatrixSelfAttentionUpdate_def {d t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Unit → ℝ)) :
    scalarMatrixSelfAttentionUpdate W_Q W_K W_V β ctx =
      fun q ↦ β⁻¹ • ∑ j : Fin t, (W_Q.mulVec q ⬝ᵥ W_K.mulVec (ctx j)) • W_V.mulVec (ctx j) := by
  rfl
@[simp] theorem scalarMatrixSelfAttentionUpdate_apply {d t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Unit → ℝ)) (q : Fin d ⊕ Unit → ℝ) :
    scalarMatrixSelfAttentionUpdate W_Q W_K W_V β ctx q =
      β⁻¹ • ∑ j : Fin t, (W_Q.mulVec q ⬝ᵥ W_K.mulVec (ctx j)) • W_V.mulVec (ctx j) := by rfl

private theorem dotProduct_tokenToSumVec {d : ℕ} (u v : TokenVec d) :
    tokenToSumVec u ⬝ᵥ tokenToSumVec v = tokenInner u v := by
  rw [dotProduct, Fintype.sum_sum_type, tokenInner_apply, PiLp.inner_apply]
  simp only [tokenToSumVec_apply_inl, tokenToSumVec_apply_inr, Fintype.sum_unique,
    RCLike.inner_apply, conj_trivial]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `tokenToSumVec` intertwines `linearSelfAttentionUpdate` with `scalarMatrixSelfAttentionUpdate`
evaluated at `(queryProjMatrix d, keyProjMatrix d, valueProjMatrix d)`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eqs. (58)–(64). -/
theorem tokenToSumVec_linearSelfAttentionUpdate {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d)
    (q : TokenVec d) :
    tokenToSumVec (linearSelfAttentionUpdate β ctx q) =
      scalarMatrixSelfAttentionUpdate (queryProjMatrix d) (keyProjMatrix d) (valueProjMatrix d) β
        (fun j ↦ tokenToSumVec (ctx j)) (tokenToSumVec q) := by
  ext (i | u)
  · simp only [linearSelfAttentionUpdate_apply, scalarMatrixSelfAttentionUpdate_apply,
      mulVec_queryProjMatrix, mulVec_keyProjMatrix, mulVec_valueProjMatrix,
      dotProduct_tokenToSumVec, tokenToSumVec_apply_inl, Pi.smul_apply, Finset.sum_apply,
      Prod.smul_fst, Prod.fst_sum, PiLp.smul_apply, WithLp.ofLp_sum, smul_eq_mul]
  · simp only [linearSelfAttentionUpdate_apply, scalarMatrixSelfAttentionUpdate_apply,
      mulVec_queryProjMatrix, mulVec_keyProjMatrix, mulVec_valueProjMatrix,
      dotProduct_tokenToSumVec, tokenToSumVec_apply_inr, Pi.smul_apply, Finset.sum_apply,
      Prod.smul_snd, Prod.snd_sum, smul_eq_mul]

/-- Scalar readout `(linearSelfAttentionUpdate β ctx q).2` in the label coordinate (Eqs. 65, 71). -/
noncomputable def linearSelfAttentionReadout {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d)
    (q : TokenVec d) : ℝ :=
  (linearSelfAttentionUpdate β ctx q).2
theorem linearSelfAttentionReadout_def {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d) :
    linearSelfAttentionReadout β ctx = fun q ↦ (linearSelfAttentionUpdate β ctx q).2 := by rfl
@[simp] theorem linearSelfAttentionReadout_apply {d t : ℕ} (β : ℝ) (ctx : Fin t → TokenVec d)
    (q : TokenVec d) :
    linearSelfAttentionReadout β ctx q = (linearSelfAttentionUpdate β ctx q).2 := by rfl

/-- Closed-form evaluation of `linearSelfAttentionUpdate` on context tokens `(x j, y j)` and
query token `(x₀, 0)` (Appendix A.2, Eq. (65)). -/
theorem linearSelfAttentionUpdate_context_query {d t : ℕ} (β : ℝ)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    linearSelfAttentionUpdate β (fun j ↦ contextToken (x j) (y j)) (queryToken x₀) =
      (0, β⁻¹ * ∑ j : Fin t, ⟪x₀, x j⟫_ℝ * y j) := by
  rw [linearSelfAttentionUpdate_apply]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, smul_eq_mul]

/-- **Proposition 1 (`\label{prop:icl_gd}`, scalar readout)**:
Under `β * η = 1` (i.e. `β = 1 / η`), the linear self-attention readout on context tokens
`(x j, y j)` and query token `(x₀, 0)` equals the zero-initialized gradient descent prediction.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Proposition 1 and Eqs. (69)–(71). -/
theorem linearSelfAttentionReadout_eq_gdPrediction_zero {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {β η : ℝ} (hβη : β * η = 1) :
    linearSelfAttentionReadout β (fun j ↦ contextToken (x j) (y j)) (queryToken x₀) =
      gdPrediction x y η 0 x₀ := by
  rw [linearSelfAttentionReadout_apply, linearSelfAttentionUpdate_context_query, gdPrediction_zero,
    inv_eq_of_mul_eq_one_right hβη]
  apply congr_arg (fun s ↦ η * s)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]

/-- Existential scalar-output Proposition 1: for any `d : ℕ` and `β * η = 1`, there exist
projection matrices `W_Q, W_K, W_V` on `Fin d ⊕ Unit` whose linear self-attention readout matches
one gradient descent step from `w₀ = 0` for all contexts and queries.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Proposition 1. -/
theorem exists_scalarLinearSelfAttention_eq_gdPrediction_zero (d : ℕ) {β η : ℝ}
    (hβη : β * η = 1) :
    ∃ W_Q W_K W_V : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ,
      ∀ {t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
        (x₀ : EuclideanSpace ℝ (Fin d)),
        scalarMatrixSelfAttentionUpdate W_Q W_K W_V β
            (fun j ↦ tokenToSumVec (contextToken (x j) (y j))) (tokenToSumVec (queryToken x₀))
            (Sum.inr ()) =
          gdPrediction x y η 0 x₀ := by
  refine ⟨queryProjMatrix d, keyProjMatrix d, valueProjMatrix d, fun x y x₀ ↦ ?_⟩
  rw [← tokenToSumVec_linearSelfAttentionUpdate, tokenToSumVec_apply_inr,
    ← linearSelfAttentionReadout_apply]
  exact linearSelfAttentionReadout_eq_gdPrediction_zero x y x₀ hβη

/-- Residual linear self-attention readout `⟪wOld, q.1⟫_ℝ + linearSelfAttentionReadout β ctx q`
incorporating the skip connection from initial weight `wOld` (Appendix A.3, Eq. (83)). -/
noncomputable def residualSelfAttentionReadout {d t : ℕ} (β : ℝ) (wOld : EuclideanSpace ℝ (Fin d))
    (ctx : Fin t → TokenVec d) (q : TokenVec d) : ℝ :=
  ⟪wOld, q.1⟫_ℝ + linearSelfAttentionReadout β ctx q
theorem residualSelfAttentionReadout_def {d t : ℕ} (β : ℝ)
    (wOld : EuclideanSpace ℝ (Fin d)) (ctx : Fin t → TokenVec d) :
    residualSelfAttentionReadout β wOld ctx =
      fun q ↦ ⟪wOld, q.1⟫_ℝ + linearSelfAttentionReadout β ctx q := by rfl
@[simp] theorem residualSelfAttentionReadout_apply {d t : ℕ} (β : ℝ)
    (wOld : EuclideanSpace ℝ (Fin d)) (ctx : Fin t → TokenVec d) (q : TokenVec d) :
    residualSelfAttentionReadout β wOld ctx q =
      ⟪wOld, q.1⟫_ℝ + linearSelfAttentionReadout β ctx q := by rfl

/-- Residual linear self-attention readout on residual context tokens `(x j, y j - ⟪wOld, x j⟫_ℝ)`
with `β * η = 1` matches one gradient descent step from general initialization `wOld`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.3, Eq. (83). -/
theorem residualSelfAttention_eq_gdPrediction {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (wOld x₀ : EuclideanSpace ℝ (Fin d)) {β η : ℝ} (hβη : β * η = 1) :
    residualSelfAttentionReadout β wOld
        (fun j ↦ contextToken (x j) (y j - ⟪wOld, x j⟫_ℝ)) (queryToken x₀) =
      gdPrediction x y η wOld x₀ := by
  rw [residualSelfAttentionReadout_apply, linearSelfAttentionReadout_apply,
    linearSelfAttentionUpdate_context_query, queryToken_apply, gdPrediction_eq_add,
    inv_eq_of_mul_eq_one_right hβη]
  apply congr_arg (fun s ↦ ⟪wOld, x₀⟫_ℝ + η * s)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, mul_comm]

/-! ### 4. Multi-Output Matrix Generalization and Proposition 1 -/

/-- Action of a weight matrix `W : Matrix (Fin m) (Fin d) ℝ` on a vector in `ℝ^d`. -/
noncomputable def matrixVecMul {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (W.mulVec v.ofLp)
theorem matrixVecMul_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    matrixVecMul W = fun v ↦ WithLp.toLp 2 (W.mulVec v.ofLp) := by rfl
@[simp] theorem matrixVecMul_apply {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : matrixVecMul W v = WithLp.toLp 2 (W.mulVec v.ofLp) := by rfl

/-- Multi-output linear regression objective `L(W) = (1 / 2) * ∑ i, ‖W x_i - y_i‖ ^ 2`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Proposition 1. -/
noncomputable def matrixLinearRegressionLoss {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin t, ‖matrixVecMul W (x i) - y i‖ ^ 2
theorem matrixLinearRegressionLoss_def {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) :
    matrixLinearRegressionLoss x y =
      fun W ↦ (1 / 2 : ℝ) * ∑ i : Fin t, ‖matrixVecMul W (x i) - y i‖ ^ 2 := by rfl
@[simp] theorem matrixLinearRegressionLoss_apply {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin d) ℝ) :
    matrixLinearRegressionLoss x y W =
      (1 / 2 : ℝ) * ∑ i : Fin t, ‖matrixVecMul W (x i) - y i‖ ^ 2 := by rfl

/-- Matrix gradient `∇ L(W) = ∑ i, (W x_i - y_i) x_i^⊤` for multi-output linear regression.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
noncomputable def matrixLinearRegressionGrad {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  ∑ i : Fin t, Matrix.vecMulVec (matrixVecMul W (x i) - y i).ofLp (x i).ofLp
theorem matrixLinearRegressionGrad_def {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) :
    matrixLinearRegressionGrad x y =
      fun W ↦ ∑ i : Fin t, Matrix.vecMulVec (matrixVecMul W (x i) - y i).ofLp (x i).ofLp := by rfl
@[simp] theorem matrixLinearRegressionGrad_apply {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin d) ℝ) :
    matrixLinearRegressionGrad x y W =
      ∑ i : Fin t, Matrix.vecMulVec (matrixVecMul W (x i) - y i).ofLp (x i).ofLp := by rfl

private noncomputable def fnRowEvalLin {m d : ℕ} (r : Fin m)
    (xi : EuclideanSpace ℝ (Fin d)) : (Fin m → Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun H := ∑ c : Fin d, H r c * xi.ofLp c
  map_add' H₁ H₂ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a H := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Fréchet derivative of `matrixLinearRegressionLoss x y` at `W` equals the Frobenius inner
product with `matrixLinearRegressionGrad x y W`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
theorem hasFDerivAt_matrixLinearRegressionLoss {m d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin m) (Fin d) ℝ) :
    HasFDerivAt (matrixLinearRegressionLoss x y)
      (LinearMap.toContinuousLinearMap
        { toFun := fun H ↦
            ∑ r : Fin m, ∑ c : Fin d, matrixLinearRegressionGrad x y W r c * H r c
          map_add' := fun H₁ H₂ ↦ by
            simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun (a : ℝ) H ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring }) W := by
  let g : (Fin m → Fin d → ℝ) → ℝ := fun u ↦
    (1 / 2 : ℝ) * ∑ i : Fin t, ∑ r : Fin m,
      ((∑ c : Fin d, u r c * (x i).ofLp c) - (y i).ofLp r) ^ 2
  have hcoord (i : Fin t) (r : Fin m) :
      HasFDerivAt (fun u : Fin m → Fin d → ℝ ↦
          ((∑ c : Fin d, u r c * (x i).ofLp c) - (y i).ofLp r) ^ 2)
        ((2 * ((∑ c : Fin d, W r c * (x i).ofLp c) - (y i).ofLp r)) •
          (fnRowEvalLin r (x i)).toContinuousLinearMap) (Matrix.of.symm W) := by
    have hsub := ((fnRowEvalLin r (x i)).toContinuousLinearMap.hasFDerivAt
      (x := Matrix.of.symm W)).sub_const ((y i).ofLp r)
    simpa [fnRowEvalLin, Matrix.of_symm_apply, nsmul_eq_mul, mul_assoc] using hsub.pow 2
  have hrow (i : Fin t) :
      HasFDerivAt (fun u : Fin m → Fin d → ℝ ↦
          ∑ r : Fin m, ((∑ c : Fin d, u r c * (x i).ofLp c) - (y i).ofLp r) ^ 2)
        (∑ r : Fin m, (2 * ((∑ c : Fin d, W r c * (x i).ofLp c) - (y i).ofLp r)) •
          (fnRowEvalLin r (x i)).toContinuousLinearMap) (Matrix.of.symm W) := by
    convert HasFDerivAt.sum (fun r (_ : r ∈ Finset.univ) ↦ hcoord i r) using 1
    ext u; simp
  have hsum :
      HasFDerivAt (fun u : Fin m → Fin d → ℝ ↦
          ∑ i : Fin t, ∑ r : Fin m, ((∑ c : Fin d, u r c * (x i).ofLp c) - (y i).ofLp r) ^ 2)
        (∑ i : Fin t, ∑ r : Fin m, (2 * ((∑ c : Fin d, W r c * (x i).ofLp c) - (y i).ofLp r)) •
          (fnRowEvalLin r (x i)).toContinuousLinearMap) (Matrix.of.symm W) := by
    convert HasFDerivAt.sum (fun i (_ : i ∈ Finset.univ) ↦ hrow i) using 1
    ext u; simp
  have hg := hsum.const_mul (1 / 2 : ℝ)
  have hcont : Continuous (Matrix.of.symm : Matrix (Fin m) (Fin d) ℝ → Fin m → Fin d → ℝ) :=
    continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_id.matrix_elem r c)
  have htend : Filter.Tendsto (Prod.map (Matrix.of.symm : Matrix (Fin m) (Fin d) ℝ → _)
        (Matrix.of.symm : Matrix (Fin m) (Fin d) ℝ → _))
      (nhds W ×ˢ pure W) (nhds (Matrix.of.symm W) ×ˢ pure (Matrix.of.symm W)) :=
    (hcont.tendsto W).prodMap (Filter.tendsto_pure_pure _ W)
  have hcomp := ((hasFDerivAtFilter_iff_isLittleOTVS _ _ _).mp hg).comp_tendsto htend
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleOTVS]
  refine hcomp.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    have hloss (U : Matrix (Fin m) (Fin d) ℝ) :
        matrixLinearRegressionLoss x y U = g (Matrix.of.symm U) := by
      rw [matrixLinearRegressionLoss_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, matrixVecMul_apply, Matrix.mulVec, dotProduct]
    rw [hloss p.1, hloss p.2]
    congr 1
    simp only [smul_apply, sum_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, fnRowEvalLin, Pi.sub_apply, Matrix.of_symm_apply,
      Matrix.sub_apply, matrixLinearRegressionGrad_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      PiLp.sub_apply, matrixVecMul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · rfl

/-- One gradient descent step `W_new = W_old - η • ∇ L(W_old)` for multi-output linear regression.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
noncomputable def matrixGdStep {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (η : ℝ) (WOld : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  WOld - η • matrixLinearRegressionGrad x y WOld
theorem matrixGdStep_def {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    matrixGdStep x y η = fun WOld ↦ WOld - η • matrixLinearRegressionGrad x y WOld := by rfl
@[simp] theorem matrixGdStep_apply {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (η : ℝ) (WOld : Matrix (Fin m) (Fin d) ℝ) :
    matrixGdStep x y η WOld = WOld - η • matrixLinearRegressionGrad x y WOld := by rfl

/-- Expanded multi-output gradient descent update `W_old + η • ∑ i, (y_i - W_old x_i) x_i^⊤`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eq. (45). -/
theorem matrixGdStep_eq_add {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (η : ℝ) (WOld : Matrix (Fin m) (Fin d) ℝ) :
    matrixGdStep x y η WOld =
      WOld + η • ∑ i : Fin t, Matrix.vecMulVec (y i - matrixVecMul WOld (x i)).ofLp (x i).ofLp := by
  rw [matrixGdStep_apply, matrixLinearRegressionGrad_apply, sub_eq_add_neg, ← smul_neg,
    ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r c
  simp [Matrix.vecMulVec_apply]; ring

/-- Zero-initialized multi-output gradient descent step `W_new = η • ∑ i, y_i x_i^⊤` (Eq. (49)). -/
theorem matrixGdStep_zero {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    matrixGdStep x y η 0 = η • ∑ i : Fin t, Matrix.vecMulVec (y i).ofLp (x i).ofLp := by
  rw [matrixGdStep_eq_add, zero_add]; simp [matrixVecMul_apply]

/-- Prediction `W_new x₀ = η • ∑ i, ⟪x_i, x₀⟫_ℝ • y_i` of the zero-initialized multi-output
gradient descent update on query `x₀` (Appendix A.2, Eq. (53)). -/
theorem matrixGdStep_zero_mulVec {m d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d))
    (y : Fin t → EuclideanSpace ℝ (Fin m)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    matrixVecMul (matrixGdStep x y η 0) x₀ = η • ∑ i : Fin t, ⟪x i, x₀⟫_ℝ • y i := by
  rw [matrixGdStep_zero]
  ext r
  simp only [matrixVecMul_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.vecMulVec_apply, PiLp.inner_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Multi-output token vector `(x, y)` indexed by `Fin d ⊕ Fin m` (Eqs. (58)–(66)). -/
def matrixTokenVec {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin m)) :
    Fin d ⊕ Fin m → ℝ :=
  Sum.elim x.ofLp y.ofLp
theorem matrixTokenVec_def {d m : ℕ} :
    (@matrixTokenVec d m) = fun x y ↦ Sum.elim x.ofLp y.ofLp := by rfl
@[simp] theorem matrixTokenVec_apply_inl {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    matrixTokenVec x y (Sum.inl i) = x.ofLp i := by rfl
@[simp] theorem matrixTokenVec_apply_inr {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    matrixTokenVec x y (Sum.inr r) = y.ofLp r := by rfl

/-- General matrix-parameterized linear self-attention update
`β⁻¹ • ∑ j, (W_Q q ⬝ᵥ W_K ctx_j) • W_V ctx_j` on `Fin d ⊕ Fin m` (Eq. (64)). -/
noncomputable def matrixLinearSelfAttentionUpdate {d m t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Fin m → ℝ)) (q : Fin d ⊕ Fin m → ℝ) : Fin d ⊕ Fin m → ℝ :=
  β⁻¹ • ∑ j : Fin t, (W_Q.mulVec q ⬝ᵥ W_K.mulVec (ctx j)) • W_V.mulVec (ctx j)
theorem matrixLinearSelfAttentionUpdate_def {d m t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Fin m → ℝ)) :
    matrixLinearSelfAttentionUpdate W_Q W_K W_V β ctx =
      fun q ↦ β⁻¹ • ∑ j : Fin t, (W_Q.mulVec q ⬝ᵥ W_K.mulVec (ctx j)) • W_V.mulVec (ctx j) := by
  rfl
@[simp] theorem matrixLinearSelfAttentionUpdate_apply {d m t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Fin m → ℝ)) (q : Fin d ⊕ Fin m → ℝ) :
    matrixLinearSelfAttentionUpdate W_Q W_K W_V β ctx q =
      β⁻¹ • ∑ j : Fin t, (W_Q.mulVec q ⬝ᵥ W_K.mulVec (ctx j)) • W_V.mulVec (ctx j) := by rfl

/-- Multi-output readout extracting the `Fin m` target block of `matrixLinearSelfAttentionUpdate`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Eqs. (65) and (71). -/
noncomputable def matrixLinearSelfAttentionReadout {d m t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Fin m → ℝ)) (q : Fin d ⊕ Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r ↦ matrixLinearSelfAttentionUpdate W_Q W_K W_V β ctx q (Sum.inr r))
theorem matrixLinearSelfAttentionReadout_def {d m t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Fin m → ℝ)) :
    matrixLinearSelfAttentionReadout W_Q W_K W_V β ctx =
      fun q ↦ WithLp.toLp 2
        (fun r ↦ matrixLinearSelfAttentionUpdate W_Q W_K W_V β ctx q (Sum.inr r)) := by rfl
@[simp] theorem matrixLinearSelfAttentionReadout_apply {d m t : ℕ}
    (W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) (β : ℝ)
    (ctx : Fin t → (Fin d ⊕ Fin m → ℝ)) (q : Fin d ⊕ Fin m → ℝ) :
    matrixLinearSelfAttentionReadout W_Q W_K W_V β ctx q =
      WithLp.toLp 2 (fun r ↦ matrixLinearSelfAttentionUpdate W_Q W_K W_V β ctx q (Sum.inr r)) := by
  rfl

/-- Multi-output block query projection matrix `W_Q = blockDiag(I_d, 0)` (Eq. (58)). -/
noncomputable def blockQueryMatrix (d m : ℕ) : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 0 0
theorem blockQueryMatrix_def :
    blockQueryMatrix = fun d m ↦
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (0 : Matrix (Fin m) (Fin m) ℝ) := by rfl
@[simp] theorem blockQueryMatrix_apply (d m : ℕ) :
    blockQueryMatrix d m =
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (0 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Multi-output block key projection matrix `W_K = blockDiag(I_d, 0)` (Eq. (59)). -/
noncomputable def blockKeyMatrix (d m : ℕ) : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 0 0
theorem blockKeyMatrix_def :
    blockKeyMatrix = fun d m ↦
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (0 : Matrix (Fin m) (Fin m) ℝ) := by rfl
@[simp] theorem blockKeyMatrix_apply (d m : ℕ) :
    blockKeyMatrix d m =
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (0 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Multi-output block value projection matrix `W_V = blockDiag(0, I_m)` (Eq. (60)). -/
noncomputable def blockValueMatrix (d m : ℕ) : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 0 0 1
theorem blockValueMatrix_def :
    blockValueMatrix = fun d m ↦
      Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl
@[simp] theorem blockValueMatrix_apply (d m : ℕ) :
    blockValueMatrix d m =
      Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

private theorem mulVec_blockQueryMatrix {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    (blockQueryMatrix d m).mulVec (matrixTokenVec x y) = matrixTokenVec x 0 := by
  ext (i | r) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private theorem mulVec_blockKeyMatrix {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    (blockKeyMatrix d m).mulVec (matrixTokenVec x y) = matrixTokenVec x 0 := by
  ext (i | r) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private theorem mulVec_blockValueMatrix {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin m)) :
    (blockValueMatrix d m).mulVec (matrixTokenVec x y) = matrixTokenVec 0 y := by
  ext (i | r) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- **Proposition 1 (`\label{prop:icl_gd}`, multi-output existential form)**:
For any dimensions `d, m : ℕ` and scaling/step-size pair `β * η = 1`, there exist weight matrices
`W_Q, W_K, W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ` such that for every context length `t`,
training pairs `(x, y)`, and query `x₀`, the linear self-attention readout equals the prediction
of one gradient descent step from `W₀ = 0` on `matrixLinearRegressionLoss`.
Source correspondence: `arXiv:2602.04224v1`, Appendix A.2, Proposition 1. -/
theorem proposition_1_icl_gd (d m : ℕ) {β η : ℝ} (hβη : β * η = 1) :
    ∃ W_Q W_K W_V : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ,
      ∀ {t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → EuclideanSpace ℝ (Fin m))
        (x₀ : EuclideanSpace ℝ (Fin d)),
        matrixLinearSelfAttentionReadout W_Q W_K W_V β
            (fun j ↦ matrixTokenVec (x j) (y j)) (matrixTokenVec x₀ 0) =
          matrixVecMul (matrixGdStep x y η 0) x₀ := by
  refine ⟨blockQueryMatrix d m, blockKeyMatrix d m, blockValueMatrix d m, fun x y x₀ ↦ ?_⟩
  rw [matrixGdStep_zero_mulVec]
  ext r
  simp only [matrixLinearSelfAttentionReadout_apply, matrixLinearSelfAttentionUpdate_apply,
    mulVec_blockQueryMatrix, mulVec_blockKeyMatrix, mulVec_blockValueMatrix, Pi.smul_apply,
    Finset.sum_apply, matrixTokenVec_apply_inr, PiLp.smul_apply, WithLp.ofLp_sum, smul_eq_mul,
    inv_eq_of_mul_eq_one_right hβη]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [dotProduct, Fintype.sum_sum_type, PiLp.inner_apply]
  simp only [matrixTokenVec_apply_inl, matrixTokenVec_apply_inr, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, RCLike.inner_apply, conj_trivial]

/-- Concrete non-degenerate witness for Proposition 1 with `d = 2, m = 1, t = 2, η = 1 / 2, β = 2`:
nonzero inputs/labels/query, nonzero initial gradient, nonzero GD prediction, and exact equality
between linear self-attention readout and one-step gradient descent prediction. -/
theorem exists_icl_gd_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (y : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 2))
      (W_Q W_K W_V : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ),
      (∀ j, x j ≠ 0) ∧ (∀ j, y j ≠ 0) ∧ x₀ ≠ 0 ∧
      matrixLinearRegressionGrad x y 0 ≠ 0 ∧
      matrixVecMul (matrixGdStep x y (1 / 2) 0) x₀ ≠ 0 ∧
      matrixLinearSelfAttentionReadout W_Q W_K W_V 2
          (fun j ↦ matrixTokenVec (x j) (y j)) (matrixTokenVec x₀ 0) =
        matrixVecMul (matrixGdStep x y (1 / 2) 0) x₀ := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![2], WithLp.toLp 2 ![4]]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  obtain ⟨W_Q, W_K, W_V, hprop⟩ :=
    proposition_1_icl_gd 2 1 (β := 2) (η := 1 / 2) (by norm_num)
  refine ⟨x, y, x₀, W_Q, W_K, W_V, ?_, ?_, ?_, ?_, ?_, hprop x y x₀⟩
  · intro j h
    fin_cases j
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [x] at this
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h; simp [x] at this
  · intro j h
    fin_cases j
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; simp [y] at this
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h; simp [y] at this
  · intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [x₀] at this
  · intro h
    have h00 : matrixLinearRegressionGrad x y 0 0 0 = 0 := congr_fun (congr_fun h 0) 0
    simp [x, y, Fin.sum_univ_two] at h00
  · intro h
    have h0 : (matrixVecMul (matrixGdStep x y (1 / 2) 0) x₀).ofLp 0 = 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    rw [matrixGdStep_zero_mulVec] at h0
    simp [x, y, x₀, Fin.sum_univ_two, PiLp.inner_apply] at h0
    norm_num at h0

end Papers.arxiv_2602_04224

