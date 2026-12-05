module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2606_02925.ClarkePosPart
public import Papers.arxiv_2606_02925.Lagrangian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Packing, One-Shot Step, and Calculus Bridge for Inequality-Constrained Optimization

Block vector packing, $4 \times 4$ block matrices, the coupled one-shot step $s = (\Delta y,
\Delta u, \Delta\lambda, \Delta\mu)$, and finite-dimensional Jacobian/Hessian symmetry tools
supporting Section 4.2 of Lea Fischer, Nicolas R. Gauger, and Lisa Kusch, "One-Shot
Optimization with Additional Inequality Constraints" (`arXiv:2606.02925`).

## Main declarations

- **Block packing & $4 \times 4$ blocks**: `BlockIdx`, `packState`, `unpack{Y,U,Lam,Mu}`,
  `blockDotProductCLM`, `unpack{Y,U,Lam,Mu}CLM`, `fromBlocks4`, `fromBlocks4_mulVec_packState`.
- **One-shot step**: `oneShotStep`, `oneShotStep_eq_zero_iff_shifted`,
  `oneShotStep_eq_zero_iff_kkt`, `oneShotStep_mu_eq_zero_iff_complementarity`.
- **Calculus bridge**: `coordGrad`, `mulVecCLM`, `jacobianMatrix`,
  `grad{Y,U}Lag_eq_matrix_mulVec`, `grad{Y,U}Shifted_eq_matrix_mulVec`,
  `hasFDerivAt_gradYLag_{lam,mu,y_of_contDiffAt,u_of_contDiffAt}`,
  `shiftedHessian_{yy_transpose,uy_eq_transpose_yu}_of_contDiffAt`,
  `differentiableAt_gradYLag_block_of_contDiffAt`.
-/

@[expose] public section

namespace Papers.arxiv_2606_02925

open Filter
open scoped Topology Matrix Matrix.Norms.L2Operator

/-! ### Block Vector Packing and $4 \times 4$ Block Matrices -/

section BlockPacking

/-- Block index type `Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin r` for coupled $(y, u, \lambda, \mu)$ vectors. -/
abbrev BlockIdx (m n r : ℕ) : Type := Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin r

/-- Pack $(y, u, \lambda, \mu)$ into a vector on `BlockIdx m n r`. -/
def packState {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) : BlockIdx m n r → ℝ := Sum.elim y (Sum.elim u (Sum.elim lam mu))
lemma packState_def {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) : packState y u lam mu = Sum.elim y (Sum.elim u (Sum.elim lam mu)) := rfl

/-- Extract state $y$ from a block vector. -/
def unpackY {m n r : ℕ} (s : BlockIdx m n r → ℝ) : Fin m → ℝ := fun i ↦ s (Sum.inl i)
/-- Extract design $u$ from a block vector. -/
def unpackU {m n r : ℕ} (s : BlockIdx m n r → ℝ) : Fin n → ℝ := fun i ↦ s (Sum.inr (Sum.inl i))
/-- Extract adjoint $\lambda$ from a block vector. -/
def unpackLam {m n r : ℕ} (s : BlockIdx m n r → ℝ) : Fin m → ℝ :=
  fun i ↦ s (Sum.inr (Sum.inr (Sum.inl i)))
/-- Extract multiplier $\mu$ from a block vector. -/
def unpackMu {m n r : ℕ} (s : BlockIdx m n r → ℝ) : Fin r → ℝ :=
  fun i ↦ s (Sum.inr (Sum.inr (Sum.inr i)))

lemma unpackY_def {m n r : ℕ} (s : BlockIdx m n r → ℝ) : unpackY s = fun i ↦ s (Sum.inl i) := rfl
lemma unpackU_def {m n r : ℕ} (s : BlockIdx m n r → ℝ) :
    unpackU s = fun i ↦ s (Sum.inr (Sum.inl i)) := rfl
lemma unpackLam_def {m n r : ℕ} (s : BlockIdx m n r → ℝ) :
    unpackLam s = fun i ↦ s (Sum.inr (Sum.inr (Sum.inl i))) := rfl
lemma unpackMu_def {m n r : ℕ} (s : BlockIdx m n r → ℝ) :
    unpackMu s = fun i ↦ s (Sum.inr (Sum.inr (Sum.inr i))) := rfl

@[simp, grind =] lemma unpackY_packState {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ)
    (lam : Fin m → ℝ) (mu : Fin r → ℝ) : unpackY (packState y u lam mu) = y := rfl
@[simp, grind =] lemma unpackU_packState {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ)
    (lam : Fin m → ℝ) (mu : Fin r → ℝ) : unpackU (packState y u lam mu) = u := rfl
@[simp, grind =] lemma unpackLam_packState {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ)
    (lam : Fin m → ℝ) (mu : Fin r → ℝ) : unpackLam (packState y u lam mu) = lam := rfl
@[simp, grind =] lemma unpackMu_packState {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ)
    (lam : Fin m → ℝ) (mu : Fin r → ℝ) : unpackMu (packState y u lam mu) = mu := rfl

@[simp] lemma packState_unpack {m n r : ℕ} (s : BlockIdx m n r → ℝ) :
    packState (unpackY s) (unpackU s) (unpackLam s) (unpackMu s) = s := by
  ext x; rcases x with i | (i | (i | i)) <;> rfl

lemma packState_inj {m n r : ℕ} {y₁ y₂ : Fin m → ℝ} {u₁ u₂ : Fin n → ℝ}
    {lam₁ lam₂ : Fin m → ℝ} {mu₁ mu₂ : Fin r → ℝ} :
    packState y₁ u₁ lam₁ mu₁ = packState y₂ u₂ lam₂ mu₂ ↔
      y₁ = y₂ ∧ u₁ = u₂ ∧ lam₁ = lam₂ ∧ mu₁ = mu₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg unpackY h, by simpa using congrArg unpackU h,
    by simpa using congrArg unpackLam h, by simpa using congrArg unpackMu h⟩,
   by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

@[simp] lemma packState_zero {m n r : ℕ} :
    packState (0 : Fin m → ℝ) (0 : Fin n → ℝ) (0 : Fin m → ℝ) (0 : Fin r → ℝ) = 0 := by
  ext x; rcases x with i | (i | (i | i)) <;> rfl
lemma packState_eq_zero_iff {m n r : ℕ} {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ}
    {mu : Fin r → ℝ} : packState y u lam mu = 0 ↔ y = 0 ∧ u = 0 ∧ lam = 0 ∧ mu = 0 := by
  rw [← packState_zero, packState_inj]
@[simp] lemma packState_neg {m n r : ℕ} (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) : -packState y u lam mu = packState (-y) (-u) (-lam) (-mu) := by
  ext x; rcases x with i | (i | (i | i)) <;> rfl
@[simp] lemma packState_add {m n r : ℕ} (y₁ y₂ : Fin m → ℝ) (u₁ u₂ : Fin n → ℝ)
    (lam₁ lam₂ : Fin m → ℝ) (mu₁ mu₂ : Fin r → ℝ) :
    packState y₁ u₁ lam₁ mu₁ + packState y₂ u₂ lam₂ mu₂ =
      packState (y₁ + y₂) (u₁ + u₂) (lam₁ + lam₂) (mu₁ + mu₂) := by
  ext x; rcases x with i | (i | (i | i)) <;> rfl
@[simp] lemma packState_sub {m n r : ℕ} (y₁ y₂ : Fin m → ℝ) (u₁ u₂ : Fin n → ℝ)
    (lam₁ lam₂ : Fin m → ℝ) (mu₁ mu₂ : Fin r → ℝ) :
    packState y₁ u₁ lam₁ mu₁ - packState y₂ u₂ lam₂ mu₂ =
      packState (y₁ - y₂) (u₁ - u₂) (lam₁ - lam₂) (mu₁ - mu₂) := by
  ext x; rcases x with i | (i | (i | i)) <;> rfl
@[simp] lemma packState_smul {m n r : ℕ} (c : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ)
    (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    c • packState y u lam mu = packState (c • y) (c • u) (c • lam) (c • mu) := by
  ext x; rcases x with i | (i | (i | i)) <;> rfl

theorem packState_dotProduct_packState {m n r : ℕ} (y₁ y₂ : Fin m → ℝ) (u₁ u₂ : Fin n → ℝ)
    (lam₁ lam₂ : Fin m → ℝ) (mu₁ mu₂ : Fin r → ℝ) :
    packState y₁ u₁ lam₁ mu₁ ⬝ᵥ packState y₂ u₂ lam₂ mu₂ =
      y₁ ⬝ᵥ y₂ + u₁ ⬝ᵥ u₂ + lam₁ ⬝ᵥ lam₂ + mu₁ ⬝ᵥ mu₂ := by
  simp only [packState_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; ring

/-- Continuous linear functional $v \mapsto w \cdot v$ on `BlockIdx m n r → ℝ`. -/
def blockDotProductCLM {m n r : ℕ} (w : BlockIdx m n r → ℝ) : (BlockIdx m n r → ℝ) →L[ℝ] ℝ :=
  ∑ i : BlockIdx m n r, w i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx m n r ↦ ℝ) i
@[simp, grind =] lemma blockDotProductCLM_apply {m n r : ℕ} (w v : BlockIdx m n r → ℝ) :
    blockDotProductCLM w v = w ⬝ᵥ v := by simp [blockDotProductCLM, dotProduct]
lemma blockDotProductCLM_single {m n r : ℕ} (w : BlockIdx m n r → ℝ)
    (i : BlockIdx m n r) : blockDotProductCLM w (Pi.single i (1 : ℝ)) = w i := by
  simp [blockDotProductCLM_apply]

/-- Continuous linear projection extracting the $y$-block. -/
def unpackYCLM (m n r : ℕ) : (BlockIdx m n r → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi
  fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx m n r ↦ ℝ) (Sum.inl i)
/-- Continuous linear projection extracting the $u$-block. -/
def unpackUCLM (m n r : ℕ) : (BlockIdx m n r → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi
  fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx m n r ↦ ℝ) (Sum.inr (Sum.inl i))
/-- Continuous linear projection extracting the $\lambda$-block. -/
def unpackLamCLM (m n r : ℕ) : (BlockIdx m n r → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi
  fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr (Sum.inl i)))
/-- Continuous linear projection extracting the $\mu$-block. -/
def unpackMuCLM (m n r : ℕ) : (BlockIdx m n r → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi
  fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr (Sum.inr i)))
@[simp] lemma unpackYCLM_apply (m n r : ℕ) (s : BlockIdx m n r → ℝ) :
    unpackYCLM m n r s = unpackY s := rfl
@[simp] lemma unpackUCLM_apply (m n r : ℕ) (s : BlockIdx m n r → ℝ) :
    unpackUCLM m n r s = unpackU s := rfl
@[simp] lemma unpackLamCLM_apply (m n r : ℕ) (s : BlockIdx m n r → ℝ) :
    unpackLamCLM m n r s = unpackLam s := rfl
@[simp] lemma unpackMuCLM_apply (m n r : ℕ) (s : BlockIdx m n r → ℝ) :
    unpackMuCLM m n r s = unpackMu s := rfl

section FromBlocks4
variable {m n r : ℕ}
  (A₁₁ : Matrix (Fin m) (Fin m) ℝ) (A₁₂ : Matrix (Fin m) (Fin n) ℝ)
  (A₁₃ : Matrix (Fin m) (Fin m) ℝ) (A₁₄ : Matrix (Fin m) (Fin r) ℝ)
  (A₂₁ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin n) (Fin n) ℝ)
  (A₂₃ : Matrix (Fin n) (Fin m) ℝ) (A₂₄ : Matrix (Fin n) (Fin r) ℝ)
  (A₃₁ : Matrix (Fin m) (Fin m) ℝ) (A₃₂ : Matrix (Fin m) (Fin n) ℝ)
  (A₃₃ : Matrix (Fin m) (Fin m) ℝ) (A₃₄ : Matrix (Fin m) (Fin r) ℝ)
  (A₄₁ : Matrix (Fin r) (Fin m) ℝ) (A₄₂ : Matrix (Fin r) (Fin n) ℝ)
  (A₄₃ : Matrix (Fin r) (Fin m) ℝ) (A₄₄ : Matrix (Fin r) (Fin r) ℝ)

/-- Assemble a $4 \times 4$ block matrix on `Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin r`. -/
def fromBlocks4 : Matrix (BlockIdx m n r) (BlockIdx m n r) ℝ :=
  Matrix.of <| Sum.elim (fun i ↦ packState (A₁₁ i) (A₁₂ i) (A₁₃ i) (A₁₄ i))
    (Sum.elim (fun i ↦ packState (A₂₁ i) (A₂₂ i) (A₂₃ i) (A₂₄ i))
      (Sum.elim (fun i ↦ packState (A₃₁ i) (A₃₂ i) (A₃₃ i) (A₃₄ i))
        (fun i ↦ packState (A₄₁ i) (A₄₂ i) (A₄₃ i) (A₄₄ i))))

lemma fromBlocks4_def :
    fromBlocks4 A₁₁ A₁₂ A₁₃ A₁₄ A₂₁ A₂₂ A₂₃ A₂₄ A₃₁ A₃₂ A₃₃ A₃₄ A₄₁ A₄₂ A₄₃ A₄₄ =
      Matrix.of (Sum.elim (fun i ↦ packState (A₁₁ i) (A₁₂ i) (A₁₃ i) (A₁₄ i))
        (Sum.elim (fun i ↦ packState (A₂₁ i) (A₂₂ i) (A₂₃ i) (A₂₄ i))
          (Sum.elim (fun i ↦ packState (A₃₁ i) (A₃₂ i) (A₃₃ i) (A₃₄ i))
            (fun i ↦ packState (A₄₁ i) (A₄₂ i) (A₄₃ i) (A₄₄ i))))) := rfl

theorem fromBlocks4_mulVec_packState
    (v₁ : Fin m → ℝ) (v₂ : Fin n → ℝ) (v₃ : Fin m → ℝ) (v₄ : Fin r → ℝ) :
    fromBlocks4 A₁₁ A₁₂ A₁₃ A₁₄ A₂₁ A₂₂ A₂₃ A₂₄ A₃₁ A₃₂ A₃₃ A₃₄ A₄₁ A₄₂ A₄₃ A₄₄ *ᵥ
        packState v₁ v₂ v₃ v₄ =
      packState (A₁₁ *ᵥ v₁ + A₁₂ *ᵥ v₂ + A₁₃ *ᵥ v₃ + A₁₄ *ᵥ v₄)
        (A₂₁ *ᵥ v₁ + A₂₂ *ᵥ v₂ + A₂₃ *ᵥ v₃ + A₂₄ *ᵥ v₄)
        (A₃₁ *ᵥ v₁ + A₃₂ *ᵥ v₂ + A₃₃ *ᵥ v₃ + A₃₄ *ᵥ v₄)
        (A₄₁ *ᵥ v₁ + A₄₂ *ᵥ v₂ + A₄₃ *ᵥ v₃ + A₄₄ *ᵥ v₄) := by
  ext x; rcases x with i | (i | (i | i)) <;>
    simp only [fromBlocks4_def, Matrix.mulVec, Matrix.of_apply, packState_def, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply] <;> ring

theorem fromBlocks4_eq_fromBlocks :
    fromBlocks4 A₁₁ A₁₂ A₁₃ A₁₄ A₂₁ A₂₂ A₂₃ A₂₄ A₃₁ A₃₂ A₃₃ A₃₄ A₄₁ A₄₂ A₄₃ A₄₄ =
      Matrix.fromBlocks A₁₁ (Matrix.of fun i ↦ Sum.elim (A₁₂ i) (Sum.elim (A₁₃ i) (A₁₄ i)))
        (Matrix.of (Sum.elim A₂₁ (Sum.elim A₃₁ A₄₁)))
        (Matrix.fromBlocks A₂₂ (Matrix.of fun i ↦ Sum.elim (A₂₃ i) (A₂₄ i))
          (Matrix.of (Sum.elim A₃₂ A₄₂)) (Matrix.fromBlocks A₃₃ A₃₄ A₄₃ A₄₄)) := by
  ext x y; rcases x with i | (i | (i | i)) <;> rcases y with j | (j | (j | j)) <;> rfl
end FromBlocks4

end BlockPacking

/-! ### One-Shot Update Step -/

section OneShotStep

/-- Coupled one-shot step $s = (\Delta y, \Delta u, \Delta\lambda, \Delta\mu)$. -/
noncomputable def oneShotStep {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    BlockIdx m n r → ℝ :=
  packState (G y u - y) (gradUShifted f G k y u lam mu) (gradYShifted f G k y u lam mu - lam)
    (fun i ↦ (1 / alpha) * (max 0 (alpha * k y u i + mu i) - mu i))

lemma oneShotStep_def {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    oneShotStep f G k alpha y u lam mu = packState (G y u - y) (gradUShifted f G k y u lam mu)
      (gradYShifted f G k y u lam mu - lam)
      (fun i ↦ (1 / alpha) * (max 0 (alpha * k y u i + mu i) - mu i)) := rfl

@[simp, grind =] lemma unpackY_oneShotStep {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    unpackY (oneShotStep f G k alpha y u lam mu) = G y u - y := rfl
@[simp, grind =] lemma unpackU_oneShotStep {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    unpackU (oneShotStep f G k alpha y u lam mu) = gradUShifted f G k y u lam mu := rfl
@[simp, grind =] lemma unpackLam_oneShotStep {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    unpackLam (oneShotStep f G k alpha y u lam mu) = gradYShifted f G k y u lam mu - lam := rfl
@[simp, grind =] lemma unpackMu_oneShotStep {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    unpackMu (oneShotStep f G k alpha y u lam mu) =
      fun i ↦ (1 / alpha) * (max 0 (alpha * k y u i + mu i) - mu i) := rfl

theorem unpackU_oneShotStep_eq_gradULag {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    unpackU (oneShotStep f G k alpha y u lam mu) = gradULag f G k y u lam mu :=
  (gradULag_eq_gradUShifted f G k y u lam mu).symm

theorem unpackLam_oneShotStep_eq_gradYLag {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    (alpha : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu : Fin r → ℝ}
    (hdN : DifferentiableAt ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y) :
    unpackLam (oneShotStep f G k alpha y u lam mu) = gradYLag f G k y u lam mu :=
  (gradYLag_eq_gradYShifted_sub hdN).symm

theorem unpackMu_oneShotStep_eq_add_optimalSlack {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) :
    unpackMu (oneShotStep f G k alpha y u lam mu) = k y u + optimalSlack (k y u) alpha mu :=
  (add_optimalSlack_eq (k y u) halpha mu).symm

theorem unpackMu_oneShotStep_eq_posPartVec {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    unpackMu (oneShotStep f G k alpha y u lam mu) =
      alpha⁻¹ • (posPartVec (alpha • k y u + mu) - mu) := by ext i; simp [one_div, posPartVec_apply]

theorem oneShotStep_eq_zero_iff_shifted {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha : ℝ) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    oneShotStep f G k alpha y u lam mu = 0 ↔ G y u - y = 0 ∧ gradUShifted f G k y u lam mu = 0 ∧
      gradYShifted f G k y u lam mu - lam = 0 ∧
      (fun i ↦ (1 / alpha) * (max 0 (alpha * k y u i + mu i) - mu i)) = 0 := by
  rw [oneShotStep_def, packState_eq_zero_iff]

/-- Equivalence between $s = 0$ and the slack-eliminated KKT first-order system. -/
theorem oneShotStep_eq_zero_iff_kkt {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (halpha : 0 < alpha) {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ}
    {mu : Fin r → ℝ} (hdN : DifferentiableAt ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y) :
    oneShotStep f G k alpha y u lam mu = 0 ↔
      IsSlackKKTFirstOrder f G k y u lam mu (optimalSlack (k y u) alpha mu) := by
  rw [oneShotStep_eq_zero_iff_shifted, isSlackKKTFirstOrder_iff_shifted hdN,
    add_optimalSlack_eq (k y u) halpha mu]; tauto

/-- When $\alpha > 0$, $\Delta\mu = 0$ iff $k \le 0$, $\mu \ge 0$, and $\mu_i k_i = 0$. -/
theorem oneShotStep_mu_eq_zero_iff_complementarity {m n r : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) :
    unpackMu (oneShotStep f G k alpha y u lam mu) = 0 ↔
      k y u ≤ 0 ∧ 0 ≤ mu ∧ ∀ i : Fin r, mu i * k y u i = 0 := by
  have hcoord (i : Fin r) : (1 / alpha) * (max 0 (alpha * k y u i + mu i) - mu i) = 0 ↔
      k y u i ≤ 0 ∧ 0 ≤ mu i ∧ mu i * k y u i = 0 := by
    rw [show (1 / alpha) * (max 0 (alpha * k y u i + mu i) - mu i) = 0 ↔
      max 0 (alpha * k y u i + mu i) = mu i by simp [halpha.ne', sub_eq_zero]]
    refine ⟨fun hmax ↦ ?_, fun ⟨hk, h0, hcomp⟩ ↦ ?_⟩
    · have hle : alpha * k y u i + mu i ≤ mu i := (le_max_right 0 _).trans_eq hmax
      refine ⟨by nlinarith, (le_max_left 0 _).trans_eq hmax, ?_⟩
      rcases le_total (alpha * k y u i + mu i) 0 with hneg | hpos
      · simp [show mu i = 0 by linarith [max_eq_left hneg]]
      · simp [(mul_eq_zero.mp (by linarith [max_eq_right hpos] : alpha * k y u i = 0)).resolve_left
          halpha.ne']
    · rcases mul_eq_zero.mp hcomp with hmu0 | hk0
      · rw [max_eq_left (by nlinarith), hmu0]
      · rw [max_eq_right (by nlinarith), hk0, mul_zero, zero_add]
  exact ⟨fun h ↦ ⟨fun i ↦ ((hcoord i).mp (congr_fun h i)).1,
      fun i ↦ ((hcoord i).mp (congr_fun h i)).2.1, fun i ↦ ((hcoord i).mp (congr_fun h i)).2.2⟩,
    fun ⟨hk, hmu, hcomp⟩ ↦ funext fun i ↦ (hcoord i).mpr ⟨hk i, hmu i, hcomp i⟩⟩

end OneShotStep

/-! ### Coordinate Gradients, Jacobian Matrices, and Second-Order Symmetry -/

section CalculusBridge

/-- Coordinate gradient $\nabla g(x) = (\mathrm{D}g(x)e_i)_i$ of $g : (\iota \to \mathbb{R}) \to
\mathbb{R}$. -/
noncomputable def coordGrad {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : ι → ℝ := fun i ↦ fderiv ℝ g x (Pi.single i 1)
lemma coordGrad_def {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordGrad g x = fun i ↦ fderiv ℝ g x (Pi.single i 1) := rfl
@[simp, grind =] lemma coordGrad_apply {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ)
    (x : ι → ℝ) (i : ι) : coordGrad g x i = fderiv ℝ g x (Pi.single i 1) := rfl

theorem hasFDerivAt_dotProductCLM_coordGrad {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x) : HasFDerivAt g (dotProductCLM (coordGrad g x)) x := by
  change HasFDerivAt g (dotProductCLM (fun i ↦ fderiv ℝ g x (Pi.single i 1))) x
  rw [← clm_eq_dotProductCLM (fderiv ℝ g x)]; exact hg.hasFDerivAt

theorem hasFDerivAt_eq_dotProductCLM {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x v : Fin d → ℝ}
    (hg : HasFDerivAt g (dotProductCLM v) x) : coordGrad g x = v := by
  ext i; rw [coordGrad_apply, hg.fderiv, dotProductCLM_single]

theorem hasFDerivAt_eq_blockDotProductCLM {m n r : ℕ} {g : (BlockIdx m n r → ℝ) → ℝ}
    {x v : BlockIdx m n r → ℝ} (hg : HasFDerivAt g (blockDotProductCLM v) x) :
    coordGrad g x = v := by ext i; rw [coordGrad_apply, hg.fderiv, blockDotProductCLM_single]

theorem hasFDerivAt_iff_coordGrad {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x v : Fin d → ℝ} :
    HasFDerivAt g (dotProductCLM v) x ↔ DifferentiableAt ℝ g x ∧ coordGrad g x = v :=
  ⟨fun hg ↦ ⟨hg.differentiableAt, hasFDerivAt_eq_dotProductCLM hg⟩,
    fun ⟨hd, rfl⟩ ↦ hasFDerivAt_dotProductCLM_coordGrad hd⟩

/-- Continuous linear map $v \mapsto M v$ induced by $M \in \mathbb{R}^{p \times d}$. -/
def mulVecCLM {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ) : (Fin d → ℝ) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotProductCLM (M i)
lemma mulVecCLM_def {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ) :
    mulVecCLM M = ContinuousLinearMap.pi fun i ↦ dotProductCLM (M i) := rfl
@[simp, grind =] lemma mulVecCLM_apply {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ)
    (v : Fin d → ℝ) : mulVecCLM M v = M *ᵥ v := by ext i; simp [mulVecCLM_def, Matrix.mulVec]
lemma mulVecCLM_single {p d : ℕ} (M : Matrix (Fin p) (Fin d) ℝ) (j : Fin d) :
    mulVecCLM M (Pi.single j (1 : ℝ)) = fun i ↦ M i j := by
  ext i; rw [mulVecCLM_apply, Matrix.mulVec_single_one]; rfl

theorem dotProductCLM_comp_mulVecCLM {p d : ℕ} (w : Fin p → ℝ) (M : Matrix (Fin p) (Fin d) ℝ) :
    (dotProductCLM w).comp (mulVecCLM M) = dotProductCLM (Mᵀ *ᵥ w) := by
  ext v; simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply, dotProductCLM_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Jacobian matrix $J_F(x)_{ij} = (\mathrm{D} F(x) e_j)_i$. -/
noncomputable def jacobianMatrix {d p : ℕ} (F : (Fin d → ℝ) → (Fin p → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin p) (Fin d) ℝ := Matrix.of fun i j ↦ fderiv ℝ F x (Pi.single j 1) i
lemma jacobianMatrix_def {d p : ℕ} (F : (Fin d → ℝ) → (Fin p → ℝ)) (x : Fin d → ℝ) :
    jacobianMatrix F x = Matrix.of fun i j ↦ fderiv ℝ F x (Pi.single j 1) i := rfl
@[simp, grind =] lemma jacobianMatrix_apply {d p : ℕ} (F : (Fin d → ℝ) → (Fin p → ℝ))
    (x : Fin d → ℝ) (i : Fin p) (j : Fin d) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := rfl

lemma clm_eq_mulVecCLM {d p : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)) :
    L = mulVecCLM (Matrix.of fun i j ↦ L (Pi.single j 1) i) := by
  ext v i; rw [mulVecCLM_apply, Matrix.mulVec, dotProduct]; conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
    mul_comm]

theorem differentiableAt_hasFDerivAt_mulVecCLM {d p : ℕ} {F : (Fin d → ℝ) → (Fin p → ℝ)}
    {x : Fin d → ℝ} (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt F (mulVecCLM (jacobianMatrix F x)) x := by
  change HasFDerivAt F (mulVecCLM (Matrix.of fun i j ↦ fderiv ℝ F x (Pi.single j 1) i)) x
  rw [← clm_eq_mulVecCLM (fderiv ℝ F x)]; exact hF.hasFDerivAt

theorem hasFDerivAt_eq_jacobianMatrix {d p : ℕ} {F : (Fin d → ℝ) → (Fin p → ℝ)}
    {M : Matrix (Fin p) (Fin d) ℝ} {x : Fin d → ℝ} (hF : HasFDerivAt F (mulVecCLM M) x) :
    jacobianMatrix F x = M := by ext i j; rw [jacobianMatrix_apply, hF.fderiv, mulVecCLM_single]

theorem hasFDerivAt_dotProduct_mulVecCLM {d p : ℕ} {F : (Fin d → ℝ) → (Fin p → ℝ)}
    {M : Matrix (Fin p) (Fin d) ℝ} {x : Fin d → ℝ} (w : Fin p → ℝ)
    (hF : HasFDerivAt F (mulVecCLM M) x) :
    HasFDerivAt (fun z ↦ w ⬝ᵥ F z) (dotProductCLM (Mᵀ *ᵥ w)) x := by
  have hc := (dotProductCLM w).hasFDerivAt.comp x hF; rw [dotProductCLM_comp_mulVecCLM] at hc
  exact (funext fun z ↦ dotProductCLM_apply w (F z) : (⇑(dotProductCLM w) ∘ F) =
    fun z ↦ w ⬝ᵥ F z) ▸ hc

theorem hasFDerivAt_dotProduct_self {p : ℕ} (z : Fin p → ℝ) :
    HasFDerivAt (fun w : Fin p → ℝ ↦ w ⬝ᵥ w) (dotProductCLM ((2 : ℝ) • z)) z := by
  let projI (i : Fin p) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i
  have hterm (i : Fin p) : HasFDerivAt (fun w : Fin p → ℝ ↦ w i * w i) ((2 * z i) • projI i) z :=
    (by rw [← add_smul, two_mul] : z i • projI i + z i • projI i = (2 * z i) • projI i) ▸
      ((projI i).hasFDerivAt (x := z)).mul ((projI i).hasFDerivAt (x := z))
  simpa only [dotProduct, (by ext v; simp [dotProductCLM_apply, dotProduct, projI] :
    (∑ i : Fin p, (2 * z i) • projI i) = dotProductCLM ((2 : ℝ) • z))] using
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i

theorem hasFDerivAt_half_dotProduct_self_mulVecCLM {d p : ℕ} {F : (Fin d → ℝ) → (Fin p → ℝ)}
    {M : Matrix (Fin p) (Fin d) ℝ} {x : Fin d → ℝ} (c : ℝ)
    (hF : HasFDerivAt F (mulVecCLM M) x) :
    HasFDerivAt (fun z ↦ (c / 2) * (F z ⬝ᵥ F z)) (dotProductCLM (c • (Mᵀ *ᵥ F x))) x :=
  (by rw [dotProductCLM_comp_mulVecCLM]; ext v; simp [Matrix.mulVec_smul]; ring :
    (c / 2) • ((dotProductCLM ((2 : ℝ) • F x)).comp (mulVecCLM M)) =
      dotProductCLM (c • (Mᵀ *ᵥ F x))) ▸
    ((hasFDerivAt_dotProduct_self (F x)).comp x hF).const_mul (c / 2)

theorem hasFDerivAt_halfNormSqPosPart_dotProductCLM {r : ℕ} {alpha : ℝ} (hα : alpha ≠ 0)
    (z : Fin r → ℝ) :
    HasFDerivAt (halfNormSqPosPart alpha) (dotProductCLM (alpha⁻¹ • posPartVec z)) z :=
  (by ext v; simp [dotProductCLM_apply, dotProduct, posPartVec_apply] :
    (∑ i : Fin r, (alpha⁻¹ * max 0 (z i)) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin r ↦ ℝ) i) = dotProductCLM (alpha⁻¹ • posPartVec z)) ▸
    hasFDerivAt_halfNormSqPosPart hα z

theorem hasFDerivAt_halfNormSqPosPart_comp_mulVecCLM {d r : ℕ}
    {k : (Fin d → ℝ) → (Fin r → ℝ)} {K : Matrix (Fin r) (Fin d) ℝ} {x : Fin d → ℝ}
    {alpha : ℝ} (hα : alpha ≠ 0) (mu : Fin r → ℝ) (hk : HasFDerivAt k (mulVecCLM K) x) :
    HasFDerivAt (fun z ↦ halfNormSqPosPart alpha (alpha • k z + mu))
      (dotProductCLM (Kᵀ *ᵥ posPartVec (alpha • k x + mu))) x := by
  have haff : HasFDerivAt (fun z ↦ alpha • k z + mu) (mulVecCLM (alpha • K)) x :=
    (by ext v i; simp [mulVecCLM_apply, Matrix.smul_mulVec] :
      alpha • mulVecCLM K = mulVecCLM (alpha • K)) ▸ (hk.const_smul alpha).add_const mu
  have heq : (dotProductCLM (alpha⁻¹ • posPartVec (alpha • k x + mu))).comp (mulVecCLM (alpha • K))
      = dotProductCLM (Kᵀ *ᵥ posPartVec (alpha • k x + mu)) := by
    rw [dotProductCLM_comp_mulVecCLM, Matrix.transpose_smul]; congr 1; ext i
    simp [Matrix.smul_mulVec, Matrix.mulVec_smul, ← mul_assoc, inv_mul_cancel₀ hα]
  change HasFDerivAt (halfNormSqPosPart alpha ∘ fun z ↦ alpha • k z + mu) _ x
  exact heq ▸ (hasFDerivAt_halfNormSqPosPart_dotProductCLM hα (alpha • k x + mu)).comp x haff

theorem gradYLag_eq_matrix_mulVec {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ) {f_y : Fin m → ℝ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hf : HasFDerivAt (fun y' ↦ f y' u) (dotProductCLM f_y) y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) (mulVecCLM G_y) y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) (mulVecCLM k_y) y) :
    gradYLag f G k y u lam mu = f_y + (deltaJacobian G_y)ᵀ *ᵥ lam + k_yᵀ *ᵥ mu := by
  ext i; rw [gradYLag_eq_of_hasFDerivAt lam mu hf hG hk i]
  simp only [Pi.add_apply, dotProductCLM_single, mulVecCLM_single, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, deltaJacobian_apply, Matrix.one_apply]
  congr 1 <;> [congr 1; skip]
  · exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji, mul_comm]
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem gradYShifted_eq_matrix_mulVec {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ) {f_y : Fin m → ℝ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hf : HasFDerivAt (fun y' ↦ f y' u) (dotProductCLM f_y) y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) (mulVecCLM G_y) y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) (mulVecCLM k_y) y) :
    gradYShifted f G k y u lam mu = f_y + G_yᵀ *ᵥ lam + k_yᵀ *ᵥ mu := by
  have hlag := gradYLag_eq_gradYShifted_sub (differentiableAt_shiftedLagrangian_y lam mu
    hf.differentiableAt hG.differentiableAt hk.differentiableAt)
  have hmat := gradYLag_eq_matrix_mulVec lam mu hf hG hk
  ext i; have h1 := congr_fun hlag i; have h2 := congr_fun hmat i
  simp only [Pi.sub_apply, Pi.add_apply, deltaJacobian_def, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec] at h1 h2 ⊢; linarith

theorem gradULag_eq_matrix_mulVec {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ) {f_u : Fin n → ℝ}
    {G_u : Matrix (Fin m) (Fin n) ℝ} {k_u : Matrix (Fin r) (Fin n) ℝ}
    (hf : HasFDerivAt (fun u' ↦ f y u') (dotProductCLM f_u) u)
    (hG : HasFDerivAt (fun u' ↦ G y u') (mulVecCLM G_u) u)
    (hk : HasFDerivAt (fun u' ↦ k y u') (mulVecCLM k_u) u) :
    gradULag f G k y u lam mu = f_u + G_uᵀ *ᵥ lam + k_uᵀ *ᵥ mu := by
  ext j; rw [gradULag_eq_of_hasFDerivAt lam mu hf hG hk j]
  simp only [Pi.add_apply, dotProductCLM_single, mulVecCLM_single, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  congr 1 <;> [congr 1; skip] <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem gradUShifted_eq_matrix_mulVec {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ) {f_u : Fin n → ℝ}
    {G_u : Matrix (Fin m) (Fin n) ℝ} {k_u : Matrix (Fin r) (Fin n) ℝ}
    (hf : HasFDerivAt (fun u' ↦ f y u') (dotProductCLM f_u) u)
    (hG : HasFDerivAt (fun u' ↦ G y u') (mulVecCLM G_u) u)
    (hk : HasFDerivAt (fun u' ↦ k y u') (mulVecCLM k_u) u) :
    gradUShifted f G k y u lam mu = f_u + G_uᵀ *ᵥ lam + k_uᵀ *ᵥ mu := by
  rw [← gradULag_eq_gradUShifted]; exact gradULag_eq_matrix_mulVec lam mu hf hG hk

theorem hasFDerivAt_gradYLag_lam {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y) (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    HasFDerivAt (fun lam' ↦ gradYLag f G k y u lam' mu)
      (mulVecCLM (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y))ᵀ) lam :=
  (by ext lam' i; rw [gradYLag_eq_matrix_mulVec lam' mu (hasFDerivAt_dotProductCLM_coordGrad hf)
        (differentiableAt_hasFDerivAt_mulVecCLM hG) (differentiableAt_hasFDerivAt_mulVecCLM hk)]
      simp; ring :
    (fun lam' ↦ gradYLag f G k y u lam' mu) =
      fun lam' ↦ mulVecCLM (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y))ᵀ lam' +
        (coordGrad (fun y' ↦ f y' u) y + (jacobianMatrix (fun y' ↦ k y' u) y)ᵀ *ᵥ mu)) ▸
    (mulVecCLM (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y))ᵀ).hasFDerivAt.add_const _

theorem hasFDerivAt_gradYLag_mu {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y) (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    HasFDerivAt (fun mu' ↦ gradYLag f G k y u lam mu')
      (mulVecCLM (jacobianMatrix (fun y' ↦ k y' u) y)ᵀ) mu :=
  (by ext mu' i; rw [gradYLag_eq_matrix_mulVec lam mu' (hasFDerivAt_dotProductCLM_coordGrad hf)
        (differentiableAt_hasFDerivAt_mulVecCLM hG) (differentiableAt_hasFDerivAt_mulVecCLM hk)]
      simp; ring :
    (fun mu' ↦ gradYLag f G k y u lam mu') =
      fun mu' ↦ mulVecCLM (jacobianMatrix (fun y' ↦ k y' u) y)ᵀ mu' +
        (coordGrad (fun y' ↦ f y' u) y +
          (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y))ᵀ *ᵥ lam)) ▸
    (mulVecCLM (jacobianMatrix (fun y' ↦ k y' u) y)ᵀ).hasFDerivAt.add_const _

theorem hasFDerivAt_coordGrad_of_contDiffAt {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (coordGrad g) (mulVecCLM (jacobianMatrix (coordGrad g) x)) x :=
  differentiableAt_hasFDerivAt_mulVecCLM <| differentiableAt_pi.2 fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).differentiableAt.comp x
      (hg.fderiv_right_succ.differentiableAt one_ne_zero)

theorem jacobianMatrix_coordGrad_transpose_of_contDiffAt {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    (jacobianMatrix (coordGrad g) x)ᵀ = jacobianMatrix (coordGrad g) x := by
  have hcomp (i j : Fin d) : fderiv ℝ (coordGrad g) x (Pi.single j (1 : ℝ)) i =
      fderiv ℝ (fderiv ℝ g) x (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)
    have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp
      x (hasFDerivAt_coordGrad_of_contDiffAt hg)
    simpa [ev] using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j (1 : ℝ)))
      (hpi.unique (ev.hasFDerivAt.comp x
        (hg.fderiv_right_succ.differentiableAt one_ne_zero).hasFDerivAt))
  ext i j; rw [Matrix.transpose_apply, jacobianMatrix_apply, jacobianMatrix_apply, hcomp j i,
    hcomp i j]; exact (hg.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma contDiffAt_shiftedLagrangian_prod {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    ContDiffAt ℝ 2
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ shiftedLagrangian f G k p.1 p.2 lam mu) (y, u) := by
  rw [(by ext p; simp [shiftedLagrangian_def] :
    (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ shiftedLagrangian f G k p.1 p.2 lam mu) =
      fun p ↦ f p.1 p.2 + dotProductCLM lam (G p.1 p.2) + dotProductCLM mu (k p.1 p.2))]
  exact (hf.add ((dotProductCLM lam).contDiff.contDiffAt.comp (y, u) hG)).add
    ((dotProductCLM mu).contDiff.contDiffAt.comp (y, u) hk)

private lemma fderiv_y_eq_comp_inl {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {x : E₁} {y : E₂} (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ (fun x' ↦ g (x', y)) x =
      (fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  (hg.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

private lemma fderiv_u_eq_comp_inr {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {x : E₁} {y : E₂} (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ (fun y' ↦ g (x, y')) y =
      (fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) :=
  (hg.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv

theorem shiftedHessian_yy_transpose_of_contDiffAt {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    (jacobianMatrix (fun y' ↦ gradYShifted f G k y' u lam mu) y)ᵀ =
      jacobianMatrix (fun y' ↦ gradYShifted f G k y' u lam mu) y :=
  jacobianMatrix_coordGrad_transpose_of_contDiffAt
    ((contDiffAt_shiftedLagrangian_prod lam mu hf hG hk).comp y
      (contDiffAt_id.prodMk contDiffAt_const))

theorem hasFDerivAt_gradYLag_y_of_contDiffAt {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    HasFDerivAt (fun y' ↦ gradYLag f G k y' u lam mu)
      (mulVecCLM (jacobianMatrix (fun y' ↦ gradYShifted f G k y' u lam mu) y)) y := by
  have hN := (contDiffAt_shiftedLagrangian_prod lam mu hf hG hk).comp y
    (contDiffAt_id.prodMk contDiffAt_const)
  exact ((hasFDerivAt_coordGrad_of_contDiffAt hN).sub_const lam).congr_of_eventuallyEq (by
    filter_upwards [hN.eventually (by norm_num)] with y' hy'
    exact gradYLag_eq_gradYShifted_sub (hy'.differentiableAt (by norm_num)))

private lemma differentiableAt_gradYShifted_u_of_contDiffAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)} {y : Fin m → ℝ} {u : Fin n → ℝ}
    (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    DifferentiableAt ℝ (fun u' ↦ gradYShifted f G k y u' lam mu) u := by
  let N_prod : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ shiftedLagrangian f G k p.1 p.2 lam mu
  have hN := contDiffAt_shiftedLagrangian_prod lam mu hf hG hk
  refine DifferentiableAt.congr_of_eventuallyEq (differentiableAt_pi.2 fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ
      (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1))).differentiableAt.comp u
      ((hN.fderiv_right_succ.differentiableAt one_ne_zero).comp u
        ((differentiableAt_const y).prodMk differentiableAt_id))) (by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto u).eventually
      ((hN.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num))] with u' hu'
    change DifferentiableAt ℝ N_prod (y, u') at hu'
    ext i; rw [gradYShifted_apply, fderiv_y_eq_comp_inl hu', ContinuousLinearMap.comp_apply]; rfl)

theorem shiftedHessian_uy_eq_transpose_yu_of_contDiffAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)} {y : Fin m → ℝ} {u : Fin n → ℝ}
    (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    jacobianMatrix (fun y' ↦ gradUShifted f G k y' u lam mu) y =
      (jacobianMatrix (fun u' ↦ gradYShifted f G k y u' lam mu) u)ᵀ := by
  let N_prod : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ shiftedLagrangian f G k p.1 p.2 lam mu
  have hN := contDiffAt_shiftedLagrangian_prod lam mu hf hG hk
  have hN_ev : ∀ᶠ p in 𝓝 (y, u), DifferentiableAt ℝ N_prod p :=
    (hN.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hfdiff := hN.fderiv_right_succ.differentiableAt one_ne_zero
  have hdiff_u := differentiableAt_gradYShifted_u_of_contDiffAt lam mu hf hG hk
  have hdiff_y : DifferentiableAt ℝ (fun y' ↦ gradUShifted f G k y' u lam mu) y := by
    refine DifferentiableAt.congr_of_eventuallyEq (differentiableAt_pi.2 fun j ↦ ?_) (by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto y).eventually
        hN_ev] with y' hy'
      change DifferentiableAt ℝ N_prod (y', u) at hy'
      ext j; rw [gradUShifted_apply, fderiv_u_eq_comp_inr hy', ContinuousLinearMap.comp_apply])
    change DifferentiableAt ℝ ((ContinuousLinearMap.apply ℝ ℝ
      (ContinuousLinearMap.inr ℝ _ _ (Pi.single j 1)) ∘ fderiv ℝ N_prod) ∘ fun y' ↦ (y', u)) y
    exact ((ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inr ℝ _ _
      (Pi.single j 1))).differentiableAt.comp (y, u) hfdiff).comp y
      (differentiableAt_id.prodMk (differentiableAt_const u))
  have hderiv_yu (i : Fin m) (j : Fin n) :
      fderiv ℝ (fun u' ↦ gradYShifted f G k y u' lam mu) u (Pi.single j 1) i =
        fderiv ℝ (fderiv ℝ N_prod) (y, u) (ContinuousLinearMap.inr ℝ _ _ (Pi.single j 1))
          (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1)) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ
      (ContinuousLinearMap.inl ℝ (Fin m → ℝ) (Fin n → ℝ) (Pi.single i 1))
    have h1 := (ev.hasFDerivAt.comp (y, u) hfdiff.hasFDerivAt).comp u
      ((hasFDerivAt_const y u).prodMk (hasFDerivAt_id u))
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp
      u hdiff_u.hasFDerivAt).congr_of_eventuallyEq (by
        filter_upwards [((continuous_const.prodMk continuous_id).tendsto u).eventually
          hN_ev] with u' hu'
        change DifferentiableAt ℝ N_prod (y, u') at hu'
        simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, gradYShifted_apply]
        rw [fderiv_y_eq_comp_inl hu', ContinuousLinearMap.comp_apply])
    simpa [ev] using congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) (h2.unique h1)
  have hderiv_uy (j : Fin n) (i : Fin m) :
      fderiv ℝ (fun y' ↦ gradUShifted f G k y' u lam mu) y (Pi.single i 1) j =
        fderiv ℝ (fderiv ℝ N_prod) (y, u) (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1))
          (ContinuousLinearMap.inr ℝ _ _ (Pi.single j 1)) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin n → ℝ) (Pi.single j 1))
    have h1 := (ev.hasFDerivAt.comp (y, u) hfdiff.hasFDerivAt).comp y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const u y) :
        HasFDerivAt (fun y' : Fin m → ℝ ↦ (y', u)) (ContinuousLinearMap.inl ℝ _ _) y)
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp
      y hdiff_y.hasFDerivAt).congr_of_eventuallyEq (by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto y).eventually
          hN_ev] with y' hy'
        change DifferentiableAt ℝ N_prod (y', u) at hy'
        simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, gradUShifted_apply]
        rw [fderiv_u_eq_comp_inr hy', ContinuousLinearMap.comp_apply])
    simpa [ev] using congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (h2.unique h1)
  ext j i; rw [jacobianMatrix_apply, Matrix.transpose_apply, jacobianMatrix_apply, hderiv_uy j i,
    hderiv_yu i j]; exact (hN.isSymmSndFDerivAt (by simp)).eq _ _

theorem hasFDerivAt_gradYLag_u_of_contDiffAt {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    HasFDerivAt (fun u' ↦ gradYLag f G k y u' lam mu)
      (mulVecCLM (jacobianMatrix (fun u' ↦ gradYShifted f G k y u' lam mu) u)) u :=
  ((differentiableAt_hasFDerivAt_mulVecCLM
    (differentiableAt_gradYShifted_u_of_contDiffAt lam mu hf hG hk)).sub_const
      lam).congr_of_eventuallyEq (by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto u).eventually
      (((contDiffAt_shiftedLagrangian_prod lam mu hf hG hk).eventually (by norm_num)).mono
        fun p hp ↦ hp.differentiableAt (by norm_num))] with u' hu'
    change DifferentiableAt ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      shiftedLagrangian f G k p.1 p.2 lam mu) (y, u') at hu'
    exact gradYLag_eq_gradYShifted_sub (by
      change DifferentiableAt ℝ ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
        shiftedLagrangian f G k p.1 p.2 lam mu) ∘ fun y' ↦ (y', u')) y
      exact hu'.comp y (differentiableAt_id.prodMk (differentiableAt_const u'))))

private lemma differentiableAt_fderiv_yu_dot {m n r p : ℕ}
    {F : (Fin m → ℝ) × (Fin n → ℝ) → (Fin p → ℝ)}
    {yu : (BlockIdx m n r → ℝ) → (Fin m → ℝ) × (Fin n → ℝ)}
    {w : (BlockIdx m n r → ℝ) → (Fin p → ℝ)} {x₀ : BlockIdx m n r → ℝ}
    (hw : DifferentiableAt ℝ w x₀) (hF : DifferentiableAt ℝ (fderiv ℝ F) (yu x₀))
    (hyu : DifferentiableAt ℝ yu x₀) (v : (Fin m → ℝ) × (Fin n → ℝ)) (c : Fin p → ℝ) :
    DifferentiableAt ℝ (fun x ↦ w x ⬝ᵥ (fderiv ℝ F (yu x) v - c)) x₀ :=
  DifferentiableAt.fun_sum fun j _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).differentiableAt.comp x₀
      hw).mul (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ)
        j).differentiableAt.comp _ ((ContinuousLinearMap.apply ℝ (Fin p → ℝ)
          v).differentiableAt.comp _ hF)).comp x₀ hyu).sub_const _))

theorem differentiableAt_gradYLag_block_of_contDiffAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)} {y : Fin m → ℝ} {u : Fin n → ℝ}
    (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    DifferentiableAt ℝ (fun x : BlockIdx m n r → ℝ ↦
      gradYLag f G k (unpackY x) (unpackU x) (unpackLam x) (unpackMu x))
      (packState y u lam mu) := by
  let x₀ := packState y u lam mu
  let yu : (BlockIdx m n r → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) := fun x ↦ (unpackY x, unpackU x)
  let fP : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ f p.1 p.2
  let GP : (Fin m → ℝ) × (Fin n → ℝ) → (Fin m → ℝ) := fun p ↦ G p.1 p.2
  let kP : (Fin m → ℝ) × (Fin n → ℝ) → (Fin r → ℝ) := fun p ↦ k p.1 p.2
  have ev {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {h : (Fin m → ℝ) × (Fin n → ℝ) → α}
      (hh : ContDiffAt ℝ 2 h (y, u)) :=
    (hh.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have ht : Tendsto yu (𝓝 x₀) (𝓝 (y, u)) := by
    simpa [yu, x₀] using ((unpackYCLM m n r).continuous.prodMk
      (unpackUCLM m n r).continuous).tendsto x₀
  have hyu_diff : DifferentiableAt ℝ yu x₀ :=
    (unpackYCLM m n r).differentiableAt.prodMk (unpackUCLM m n r).differentiableAt
  have hev : (fun x ↦ gradYLag f G k (unpackY x) (unpackU x) (unpackLam x) (unpackMu x)) =ᶠ[
      𝓝 x₀] fun x i ↦ fderiv ℝ fP (yu x) (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1)) +
        unpackLam x ⬝ᵥ (fderiv ℝ GP (yu x) (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1)) -
          Pi.single i 1) + unpackMu x ⬝ᵥ (fderiv ℝ kP (yu x)
            (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1)) - 0) := by
    filter_upwards [ht.eventually ((ev hf).and ((ev hG).and (ev hk)))] with x ⟨hfx, hGx, hkx⟩
    have hmk : HasFDerivAt (fun y' : Fin m → ℝ ↦ (y', unpackU x))
        (ContinuousLinearMap.inl ℝ _ _) (unpackY x) :=
      (hasFDerivAt_id (unpackY x)).prodMk (hasFDerivAt_const (unpackU x) (unpackY x))
    ext i; rw [gradYLag_eq_of_hasFDerivAt (unpackLam x) (unpackMu x)
      (by change HasFDerivAt (fP ∘ fun y' ↦ (y', unpackU x)) _ (unpackY x)
          exact hfx.hasFDerivAt.comp (unpackY x) hmk)
      (by change HasFDerivAt (GP ∘ fun y' ↦ (y', unpackU x)) _ (unpackY x)
          exact hGx.hasFDerivAt.comp (unpackY x) hmk)
      (by change HasFDerivAt (kP ∘ fun y' ↦ (y', unpackU x)) _ (unpackY x)
          exact hkx.hasFDerivAt.comp (unpackY x) hmk) i]; simp [fP, GP, kP, yu]
  refine DifferentiableAt.congr_of_eventuallyEq (differentiableAt_pi.2 fun i ↦ ?_) hev
  have ht1 : DifferentiableAt ℝ
      (fun x ↦ fderiv ℝ fP (yu x) (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1))) x₀ := by
    change DifferentiableAt ℝ ((ContinuousLinearMap.apply ℝ ℝ
      (ContinuousLinearMap.inl ℝ _ _ (Pi.single i 1)) ∘ fderiv ℝ fP) ∘ yu) x₀
    exact ((ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inl ℝ _ _
      (Pi.single i 1))).differentiableAt.comp (yu x₀)
        (hf.fderiv_right_succ.differentiableAt one_ne_zero)).comp x₀ hyu_diff
  exact (ht1.add (differentiableAt_fderiv_yu_dot (unpackLamCLM m n r).differentiableAt
    (hG.fderiv_right_succ.differentiableAt one_ne_zero) hyu_diff _ _)).add
    (differentiableAt_fderiv_yu_dot (unpackMuCLM m n r).differentiableAt
      (hk.fderiv_right_succ.differentiableAt one_ne_zero) hyu_diff _ _)

end CalculusBridge

end Papers.arxiv_2606_02925
