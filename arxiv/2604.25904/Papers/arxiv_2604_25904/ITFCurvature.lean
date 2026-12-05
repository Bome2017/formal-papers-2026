module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Herz, Daniel Durstewitz, Georgia
   Koppe, "Teacher Forcing as Generalized Bayes: Optimization Geometry Mismatch in Switching
   Surrogates for Chaotic Dynamics", arXiv:2604.25904 (v1), https://arxiv.org/abs/2604.25904v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2604_25904.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.Basic

/-! # ITF Sensitivity Recursion and Generalized Gauss–Newton / Fisher Curvature

Row-major drift-parameter vectorization, parameter and piecewise-linear state Fréchet derivatives,
ITF sensitivity resets, inductive sensitivity recursion, and ITF-aligned Gauss–Newton / Fisher
curvature for `arXiv:2604.25904v1` under standard Lean axioms.

## Source correspondence
* `sec:twoposteriors`, `eq:tfgn` (`paper_main.tex`); `sec:s:tf_fim`, `eq:a:tf_loss`,
  `eq:a1:stepjacobian`, `sec:s:complexity` (`paper_appendix.tex`).

## Formalization Notes
None. -/

public section
namespace Papers.arxiv_2604_25904
open Matrix Topology
open scoped Kronecker ComplexOrder

/-! ### 1. Drift parameter vectorization -/
/-- Dimension `p = M + M^2 + M` of the vectorized AL-RNN drift parameter block `(a, W, h)`. -/
abbrev driftParamDim (M : ℕ) : ℕ := M + M * M + M
theorem driftParamDim_eq_sq_add_two_mul (M : ℕ) : driftParamDim M = M ^ 2 + 2 * M := by
  dsimp [driftParamDim]; ring
/-- Vectorized drift parameter space `ℝ^p` with `p = M + M^2 + M`. -/
abbrev DriftParamVec (M : ℕ) : Type := Fin (driftParamDim M) → ℝ
/-- Row-major flat index `r * M + c ∈ Fin (M * M)` of matrix entry `(r, c) ∈ Fin M × Fin M`. -/
def rowMajorIdx {M} (r c : Fin M) : Fin (M * M) := ⟨r.1 * M + c.1, by nlinarith [r.2, c.2]⟩
theorem rowMajorIdx_def {M : ℕ} (r c : Fin M) :
    rowMajorIdx r c = ⟨r.val * M + c.val, by nlinarith [r.isLt, c.isLt]⟩ := by rfl
@[simp, grind =] theorem val_rowMajorIdx {M : ℕ} (r c : Fin M) :
    (rowMajorIdx r c).val = r.val * M + c.val := by rfl
private lemma rowMajorIdx_eq_finProdFinEquiv {M : ℕ} (p : Fin M × Fin M) :
    rowMajorIdx p.1 p.2 = finProdFinEquiv p := Fin.ext (by change _ * M + _ = _ + M * _; ring)
/-- Row-major bijection between `Fin M × Fin M` and flat indices `Fin (M * M)`. -/
def rowMajorEquiv (M : ℕ) : Fin M × Fin M ≃ Fin (M * M) :=
  ⟨fun p ↦ rowMajorIdx p.1 p.2, finProdFinEquiv.symm,
    fun p ↦ by dsimp only; rw [rowMajorIdx_eq_finProdFinEquiv, Equiv.symm_apply_apply],
    fun k ↦ by dsimp only; rw [rowMajorIdx_eq_finProdFinEquiv, Equiv.apply_symm_apply]⟩
theorem rowMajorEquiv_def (M : ℕ) (p : Fin M × Fin M) :
    rowMajorEquiv M p = rowMajorIdx p.1 p.2 := by rfl
@[simp, grind =] theorem val_rowMajorEquiv (M : ℕ) (r c : Fin M) :
    (rowMajorEquiv M (r, c)).val = r.val * M + c.val := by rfl
/-- Vectorization map packing `θ = (a, W, h)` into `[a; vec_rowMajor(W); h] ∈ ℝ^p`. -/
def vecOfParams {M P : ℕ} (θ : ALRNNParams M P) : DriftParamVec M := Fin.addCases
  (Fin.addCases θ.a fun k ↦ θ.W ((rowMajorEquiv M).symm k).1 ((rowMajorEquiv M).symm k).2) θ.h
theorem vecOfParams_def {M P : ℕ} (θ : ALRNNParams M P) : vecOfParams θ = Fin.addCases
    (Fin.addCases θ.a fun k ↦ θ.W ((rowMajorEquiv M).symm k).1 ((rowMajorEquiv M).symm k).2)
    θ.h := by rfl
/-- Unpacking map reconstructing `ALRNNParams M P` from a flat vector `v ∈ DriftParamVec M`. -/
def paramsOfVec (M P : ℕ) (v : DriftParamVec M) : ALRNNParams M P :=
  ⟨fun i ↦ v (Fin.castAdd M (Fin.castAdd (M * M) i)),
    Matrix.of fun r c ↦ v (Fin.castAdd M (Fin.natAdd M (rowMajorEquiv M (r, c)))),
    fun i ↦ v (Fin.natAdd (M + M * M) i)⟩
theorem paramsOfVec_def (M P : ℕ) (v : DriftParamVec M) : paramsOfVec M P v =
    ⟨fun i ↦ v (Fin.castAdd M (Fin.castAdd (M * M) i)),
      Matrix.of fun r c ↦ v (Fin.castAdd M (Fin.natAdd M (rowMajorEquiv M (r, c)))),
      fun i ↦ v (Fin.natAdd (M + M * M) i)⟩ := by rfl
@[simp, grind =] theorem paramsOfVec_a (M P : ℕ) (v : DriftParamVec M) (i : Fin M) :
    (paramsOfVec M P v).a i = v (Fin.castAdd M (Fin.castAdd (M * M) i)) := by rfl
@[simp, grind =] theorem paramsOfVec_W (M P : ℕ) (v : DriftParamVec M) (r c : Fin M) :
    (paramsOfVec M P v).W r c =
      v (Fin.castAdd M (Fin.natAdd M (rowMajorEquiv M (r, c)))) := by rfl
@[simp, grind =] theorem paramsOfVec_h (M P : ℕ) (v : DriftParamVec M) (i : Fin M) :
    (paramsOfVec M P v).h i = v (Fin.natAdd (M + M * M) i) := by rfl
@[simp, grind =] theorem paramsOfVec_vecOfParams {M P : ℕ} (θ : ALRNNParams M P) :
    paramsOfVec M P (vecOfParams θ) = θ := by ext i j <;> simp [vecOfParams_def]
@[simp, grind =] theorem vecOfParams_paramsOfVec (M P : ℕ) (v : DriftParamVec M) :
    vecOfParams (paramsOfVec M P v) = v := by
  ext k; refine k.addCases (fun k' ↦ k'.addCases ?_ ?_) ?_ <;> intro <;> simp [vecOfParams_def]
/-- Bijection between `ALRNNParams M P` and vectorized drift parameters `DriftParamVec M`. -/
def driftParamEquiv (M P : ℕ) : ALRNNParams M P ≃ DriftParamVec M :=
  ⟨vecOfParams, paramsOfVec M P, paramsOfVec_vecOfParams, vecOfParams_paramsOfVec M P⟩
@[simp, grind =] theorem driftParamEquiv_apply {M P : ℕ} (θ : ALRNNParams M P) :
    driftParamEquiv M P θ = vecOfParams θ := by rfl
@[simp, grind =] theorem driftParamEquiv_symm_apply (M P : ℕ) (v : DriftParamVec M) :
    (driftParamEquiv M P).symm v = paramsOfVec M P v := by rfl
theorem paramsOfVec_linear_a (M P : ℕ) (c₁ c₂ : ℝ) (u v : DriftParamVec M) :
    (paramsOfVec M P (c₁ • u + c₂ • v)).a =
      c₁ • (paramsOfVec M P u).a + c₂ • (paramsOfVec M P v).a := by ext; simp
theorem paramsOfVec_linear_W (M P : ℕ) (c₁ c₂ : ℝ) (u v : DriftParamVec M) :
    (paramsOfVec M P (c₁ • u + c₂ • v)).W =
      c₁ • (paramsOfVec M P u).W + c₂ • (paramsOfVec M P v).W := by ext; simp
theorem paramsOfVec_linear_h (M P : ℕ) (c₁ c₂ : ℝ) (u v : DriftParamVec M) :
    (paramsOfVec M P (c₁ • u + c₂ • v)).h =
      c₁ • (paramsOfVec M P u).h + c₂ • (paramsOfVec M P v).h := by ext; simp

/-! ### 2. Direct parameter Jacobian `V_t = [diag(z̄_t)  I_M ⊗ φ*(z̄_t)ᵀ  I_M]` -/

/-- Diagonal-parameter block `V_t^{(a)} = \mathrm{diag}(z̄_t) ∈ ℝ^{M × M}`. -/
def paramJacobianA {M : ℕ} (zBar : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ := diagonal zBar
theorem paramJacobianA_def {M} (zBar : Fin M → ℝ) : paramJacobianA zBar = diagonal zBar := by rfl
@[simp, grind =] theorem paramJacobianA_apply {M : ℕ} (zBar : Fin M → ℝ) (i j : Fin M) :
    paramJacobianA zBar i j = if i = j then zBar i else 0 := by
  rw [paramJacobianA_def, diagonal_apply]
/-- Weight-matrix block `V_t^{(W)} = I_M ⊗ φ*(z̄_t)ᵀ ∈ ℝ^{M × M^2}` in row-major column order. -/
def paramJacobianW {M : ℕ} (P : ℕ) (zBar : Fin M → ℝ) : Matrix (Fin M) (Fin (M * M)) ℝ :=
  ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (partialReLU M P zBar)).submatrix
    (fun i ↦ (i, (0 : Fin 1))) (rowMajorEquiv M).symm
theorem paramJacobianW_def {M : ℕ} (P : ℕ) (zBar : Fin M → ℝ) : paramJacobianW P zBar =
    ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ
      Matrix.replicateRow (Fin 1) (partialReLU M P zBar)).submatrix
      (fun i ↦ (i, (0 : Fin 1))) (rowMajorEquiv M).symm := by rfl
theorem paramJacobianW_rowMajorEquiv_eq_kronecker {M : ℕ} (P : ℕ) (zBar : Fin M → ℝ)
    (i r c : Fin M) : paramJacobianW P zBar i (rowMajorEquiv M (r, c)) =
      ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ
        Matrix.replicateRow (Fin 1) (partialReLU M P zBar)) (i, 0) (r, c) := by
  rw [paramJacobianW_def, submatrix_apply, Equiv.symm_apply_apply]
@[simp, grind =] theorem paramJacobianW_rowMajorEquiv {M : ℕ} (P : ℕ) (zBar : Fin M → ℝ)
    (i r c : Fin M) : paramJacobianW P zBar i (rowMajorEquiv M (r, c)) =
      (if i = r then 1 else 0) * partialReLU M P zBar c := by
  rw [paramJacobianW_rowMajorEquiv_eq_kronecker, kronecker_apply,
    Matrix.one_apply (n := Fin M) (α := ℝ), replicateRow_apply]
/-- Bias-parameter block `V_t^{(h)} = I_M ∈ ℝ^{M × M}`. -/
def paramJacobianH (M : ℕ) : Matrix (Fin M) (Fin M) ℝ := 1
theorem paramJacobianH_def (M : ℕ) : paramJacobianH M = 1 := by rfl
@[simp, grind =] theorem paramJacobianH_apply (M : ℕ) (i j : Fin M) :
    paramJacobianH M i j = if i = j then 1 else 0 := by
  rw [paramJacobianH_def, Matrix.one_apply (n := Fin M) (α := ℝ)]
/-- Direct parameter Jacobian `V_t = [V_t^{(a)}  V_t^{(W)}  V_t^{(h)}] ∈ ℝ^{M × p}`. -/
def paramJacobianV (M P : ℕ) (zBar : Fin M → ℝ) : Matrix (Fin M) (Fin (driftParamDim M)) ℝ :=
  Matrix.of fun i ↦ Fin.addCases (Fin.addCases (paramJacobianA zBar i) (paramJacobianW P zBar i))
    (paramJacobianH M i)
theorem paramJacobianV_def (M P : ℕ) (zBar : Fin M → ℝ) : paramJacobianV M P zBar = Matrix.of
    fun i ↦ Fin.addCases (Fin.addCases (paramJacobianA zBar i) (paramJacobianW P zBar i))
      (paramJacobianH M i) := by rfl
@[simp, grind =] theorem paramJacobianV_apply (M P : ℕ) (zBar : Fin M → ℝ) (i : Fin M)
    (k : Fin (driftParamDim M)) : paramJacobianV M P zBar i k = Fin.addCases
      (Fin.addCases (paramJacobianA zBar i) (paramJacobianW P zBar i))
      (paramJacobianH M i) k := by rfl
theorem paramJacobianV_mulVec (M P : ℕ) (zBar : Fin M → ℝ) (δθ : DriftParamVec M) :
    paramJacobianV M P zBar *ᵥ δθ = alrnnStep (paramsOfVec M P δθ) zBar := by
  ext i; rw [mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add, ← (rowMajorEquiv M).sum_comp,
    Fintype.sum_prod_type, alrnnStep_apply]; refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [Ne.symm hj]]; simp [mul_comm]
  · rw [Fintype.sum_eq_single i fun r hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hr]]
    simp [mulVec, dotProduct, mul_comm]
  · rw [Fintype.sum_eq_single i fun j hj ↦ by simp [Ne.symm hj]]; simp
/-- Exact Fréchet derivative of `alrnnStep` with respect to vectorized drift parameters. -/
theorem hasFDerivAt_alrnnStep_params (M P : ℕ) (zBar : Fin M → ℝ) (θVec : DriftParamVec M) :
    HasFDerivAt (fun v : DriftParamVec M ↦ alrnnStep (paramsOfVec M P v) zBar)
      (Matrix.mulVecLin (paramJacobianV M P zBar)).toContinuousLinearMap θVec := by
  rw [show (fun v : DriftParamVec M ↦ alrnnStep (paramsOfVec M P v) zBar) =
      (Matrix.mulVecLin (paramJacobianV M P zBar)).toContinuousLinearMap by
    ext v i; rw [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, paramJacobianV_mulVec]]
  exact ContinuousLinearMap.hasFDerivAt _

/-! ### 3. Piecewise-linear state Jacobian and ITF sensitivity reset -/

section StateAndReset
variable {N M P : ℕ}
/-- Piecewise-linear state Jacobian `J_t = A + W D(c(z̄_t)) ∈ ℝ^{M × M}` of `alrnnStep`. -/
noncomputable def stepStateJacobian (θ : ALRNNParams M P) (hPM : P ≤ M) (zBar : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ := θ.diagA + θ.W * gateMatrix hPM (switchingCodeOf hPM zBar)
theorem stepStateJacobian_def (θ : ALRNNParams M P) (hPM : P ≤ M) (zBar : Fin M → ℝ) :
    stepStateJacobian θ hPM zBar =
      θ.diagA + θ.W * gateMatrix hPM (switchingCodeOf hPM zBar) := by rfl
theorem stepStateJacobian_eq_regimeMatrix (θ : ALRNNParams M P) (hPM : P ≤ M) (zBar : Fin M → ℝ) :
    stepStateJacobian θ hPM zBar = regimeMatrix θ hPM (switchingCodeOf hPM zBar) := by
  rw [stepStateJacobian_def, regimeMatrix_def]
@[simp, grind =] theorem stepStateJacobian_apply (θ : ALRNNParams M P) (hPM : P ≤ M)
    (zBar : Fin M → ℝ) (i j : Fin M) : stepStateJacobian θ hPM zBar i j =
      (if i = j then θ.a i else 0) +
        θ.W i j * gateDiagEntry hPM (switchingCodeOf hPM zBar) j := by
  rw [stepStateJacobian_eq_regimeMatrix, regimeMatrix_apply]
/-- Predicate asserting that `z ∈ ℝ^M` avoids all `P` ReLU switching hyperplanes. -/
def AvoidsReLUKink (hPM : P ≤ M) (z : Fin M → ℝ) : Prop :=
  ∀ j : Fin P, z ⟨M - P + j.val, by omega⟩ ≠ 0
theorem avoidsReLUKink_def (hPM : P ≤ M) (z : Fin M → ℝ) :
    AvoidsReLUKink hPM z = ∀ j : Fin P, z ⟨M - P + j.val, by omega⟩ ≠ 0 := by rfl
@[simp, grind =] theorem avoidsReLUKink_iff (hPM : P ≤ M) (z : Fin M → ℝ) :
    AvoidsReLUKink hPM z ↔ ∀ j : Fin P, z ⟨M - P + j.val, by omega⟩ ≠ 0 := Iff.rfl
private lemma isOpen_avoidsReLUKink (hPM : P ≤ M) :
    IsOpen {z : Fin M → ℝ | AvoidsReLUKink hPM z} := by
  rw [show {z : Fin M → ℝ | AvoidsReLUKink hPM z} =
    ⋂ j : Fin P, (fun z : Fin M → ℝ ↦ z ⟨M - P + j.val, by omega⟩) ⁻¹' {(0 : ℝ)}ᶜ by ext; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_compl_singleton.preimage (continuous_apply _)
theorem eventually_switchingCodeOf_eq_of_avoidsReLUKink {hPM : P ≤ M} {z : Fin M → ℝ}
    (hz : AvoidsReLUKink hPM z) :
    ∀ᶠ z' in 𝓝 z, switchingCodeOf hPM z' = switchingCodeOf hPM z := by
  refine Filter.eventually_all.mpr (fun j ↦ ?_) |>.mono fun z' hz' ↦ funext hz'
  set idx : Fin M := ⟨M - P + j.val, by omega⟩; rcases lt_or_gt_of_ne (hz j) with hneg | hpos
  · filter_upwards [(isOpen_lt (continuous_apply idx) continuous_const).mem_nhds hneg] with z' hz'
    rw [(switchingCodeOf_apply_eq_false_iff hPM z' j).mpr hz'.le,
      (switchingCodeOf_apply_eq_false_iff hPM z j).mpr hneg.le]
  · filter_upwards [(isOpen_lt continuous_const (continuous_apply idx)).mem_nhds hpos] with z' hz'
    rw [(switchingCodeOf_apply_eq_true_iff hPM z' j).mpr hz',
      (switchingCodeOf_apply_eq_true_iff hPM z j).mpr hpos]
/-- Exact Fréchet derivative of `alrnnStep θ` with respect to `z` away from ReLU kinks. -/
theorem hasFDerivAt_alrnnStep_state (θ : ALRNNParams M P) (hPM : P ≤ M) {z : Fin M → ℝ}
    (hz : AvoidsReLUKink hPM z) : HasFDerivAt (alrnnStep θ)
      (Matrix.mulVecLin (stepStateJacobian θ hPM z)).toContinuousLinearMap z :=
  (((Matrix.mulVecLin (stepStateJacobian θ hPM z)).toContinuousLinearMap.hasFDerivAt
    (x := z)).fun_add (hasFDerivAt_const (𝕜 := ℝ) θ.h z) |>.congr_fderiv (add_zero _)
      ).congr_of_eventuallyEq (eventually_switchingCodeOf_eq_of_avoidsReLUKink hz |>.mono
        fun z' hz' ↦ by rw [alrnnStep_eq_regimeStep θ hPM z', hz', regimeStep_def,
                          ← stepStateJacobian_eq_regimeMatrix]; rfl)
/-- Exact ITF sensitivity reset boundary condition `∂z̃_t / ∂θ = M (∂z_t / ∂θ)`. -/
theorem hasFDerivAt_itfOverwrite {K : ℕ} (hNM : N ≤ M) {zMap : (Fin K → ℝ) → Fin M → ℝ}
    {S : Matrix (Fin M) (Fin K) ℝ} {θVec : Fin K → ℝ}
    (hz : HasFDerivAt zMap (Matrix.mulVecLin S).toContinuousLinearMap θVec) (x : Fin N → ℝ) :
    HasFDerivAt (fun v ↦ itfOverwrite hNM (zMap v) x)
      (Matrix.mulVecLin (unobsProj hNM * S)).toContinuousLinearMap θVec :=
  (((Matrix.mulVecLin (unobsProj hNM)).toContinuousLinearMap.hasFDerivAt.comp θVec hz).fun_add
    (hasFDerivAt_const (𝕜 := ℝ) ((obsProj hNM)ᵀ *ᵥ x) θVec) |>.congr_fderiv (by ext; simp))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
      itfOverwrite_eq_unobsProj_add hNM (zMap v) x)
theorem unobsProj_mul_apply_of_lt {α : Type*} (hNM : N ≤ M) (S : Matrix (Fin M) α ℝ)
    {i : Fin M} (hi : i.val < N) (k : α) : (unobsProj hNM * S) i k = 0 := by
  rw [unobsProj_eq_diagonal, diagonal_mul]; simp [hi]
theorem unobsProj_mul_apply_of_ge {α : Type*} (hNM : N ≤ M) (S : Matrix (Fin M) α ℝ)
    {i : Fin M} (hi : N ≤ i.val) (k : α) : (unobsProj hNM * S) i k = S i k := by
  rw [unobsProj_eq_diagonal, diagonal_mul]; simp [Nat.not_lt.mpr hi]
end StateAndReset

/-! ### 4. Closed-form ITF sensitivity recursion -/

private abbrev RolloutAvoidsKink {N M P : ℕ} (hNM : N ≤ M) (hPM : P ≤ M) (θ : ALRNNParams M P)
    (τ : ℕ) (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) (K : ℕ) : Prop := ∀ s ∈ Finset.Icc 1 K,
  AvoidsReLUKink hPM (itfIntervene hNM τ s (itfRollout hNM θ τ z₁ x s) (x s))
private lemma rolloutAvoidsKink_mono {N M P : ℕ} {hNM : N ≤ M} {hPM : P ≤ M} {θ : ALRNNParams M P}
    {τ : ℕ} {z₁ : Fin M → ℝ} {x : ℕ → Fin N → ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (hk : RolloutAvoidsKink hNM hPM θ τ z₁ x K₂) : RolloutAvoidsKink hNM hPM θ τ z₁ x K₁ :=
  fun s hs ↦ hk s (Finset.Icc_subset_Icc_right hK hs)
section Sensitivity
variable {N M P : ℕ}
/-- Post-intervention sensitivity matrix `S̄_t = M S_t` for `t ∈ 𝒯_τ` and `S_t` otherwise. -/
def itfSensitivityIntervene (hNM : N ≤ M) (τ t : ℕ)
    (S : Matrix (Fin M) (Fin (driftParamDim M)) ℝ) : Matrix (Fin M) (Fin (driftParamDim M)) ℝ :=
  if 0 < t ∧ τ ∣ t then unobsProj hNM * S else S
theorem itfSensitivityIntervene_def (hNM : N ≤ M) (τ t : ℕ)
    (S : Matrix (Fin M) (Fin (driftParamDim M)) ℝ) :
    itfSensitivityIntervene hNM τ t S = if 0 < t ∧ τ ∣ t then unobsProj hNM * S else S := by rfl
@[simp, grind =] theorem itfSensitivityIntervene_apply (hNM : N ≤ M) (τ t : ℕ)
    (S : Matrix (Fin M) (Fin (driftParamDim M)) ℝ) (i : Fin M) (k : Fin (driftParamDim M)) :
    itfSensitivityIntervene hNM τ t S i k =
      if 0 < t ∧ τ ∣ t then (unobsProj hNM * S) i k else S i k := by
  rw [itfSensitivityIntervene_def]; split_ifs <;> rfl
theorem itfSensitivityIntervene_of_mem (hNM : N ≤ M) {τ t : ℕ} (ht : t ∈ forcingTimes τ)
    (S : Matrix (Fin M) (Fin (driftParamDim M)) ℝ) :
    itfSensitivityIntervene hNM τ t S = unobsProj hNM * S :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd ((mem_forcingTimes_iff).mp ht) hnot
theorem itfSensitivityIntervene_of_notMem (hNM : N ≤ M) {τ t : ℕ} (ht : t ∉ forcingTimes τ)
    (S : Matrix (Fin M) (Fin (driftParamDim M)) ℝ) : itfSensitivityIntervene hNM τ t S = S :=
  ite_eq_right_iff.mpr fun hmem ↦ absurd ((mem_forcingTimes_iff).mpr hmem) ht
/-- Closed-form 1-indexed ITF sensitivity matrices `S_t = ∂z_t / ∂θ ∈ ℝ^{M × p}`. -/
noncomputable def itfSensitivity (hNM : N ≤ M) (hPM : P ≤ M) (θ : ALRNNParams M P) (τ : ℕ)
    (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ) : ℕ → Matrix (Fin M) (Fin (driftParamDim M)) ℝ
  | 0 | 1 => 0
  | k + 2 => let zBar := itfIntervene hNM τ (k + 1) (itfRollout hNM θ τ z₁ x (k + 1)) (x (k + 1))
      stepStateJacobian θ hPM zBar * itfSensitivityIntervene hNM τ (k + 1)
        (itfSensitivity hNM hPM θ τ z₁ x (k + 1)) + paramJacobianV M P zBar
private lemma hasFDerivAt_itfIntervene_step (hNM : N ≤ M) (τ t : ℕ) {z : _ → Fin M → ℝ}
    {S : Matrix (Fin M) (Fin (driftParamDim M)) ℝ} {v₀ : DriftParamVec M}
    (hz : HasFDerivAt z (Matrix.mulVecLin S).toContinuousLinearMap v₀) (x : Fin N → ℝ) :
    HasFDerivAt (fun v ↦ itfIntervene hNM τ t (z v) x)
      (Matrix.mulVecLin (itfSensitivityIntervene hNM τ t S)).toContinuousLinearMap v₀ := by
  by_cases ht : t ∈ forcingTimes τ
  · simp_rw [itfIntervene_of_mem hNM ht, itfSensitivityIntervene_of_mem hNM ht]
    exact hasFDerivAt_itfOverwrite hNM hz x
  · simp_rw [itfIntervene_of_notMem hNM ht, itfSensitivityIntervene_of_notMem hNM ht]; exact hz
private lemma hasFDerivAt_alrnnStep_joint (θ : ALRNNParams M P) (hPM : P ≤ M)
    {zBar : DriftParamVec M → Fin M → ℝ} {SBar : Matrix (Fin M) (Fin (driftParamDim M)) ℝ}
    (hzBar : HasFDerivAt zBar (Matrix.mulVecLin SBar).toContinuousLinearMap (vecOfParams θ))
    (hkink : AvoidsReLUKink hPM (zBar (vecOfParams θ))) :
    HasFDerivAt (fun v ↦ alrnnStep (paramsOfVec M P v) (zBar v))
      (Matrix.mulVecLin (stepStateJacobian θ hPM (zBar (vecOfParams θ)) * SBar +
        paramJacobianV M P (zBar (vecOfParams θ)))).toContinuousLinearMap (vecOfParams θ) := by
  set v₀ := vecOfParams θ; set zBar₀ := zBar v₀; set c := switchingCodeOf hPM zBar₀
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  let p (k : Fin (driftParamDim M)) : DriftParamVec M →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let L (j : Fin M) : DriftParamVec M →L[ℝ] ℝ := (if i = j then
    p (Fin.castAdd M (Fin.castAdd (M * M) i)) else 0) +
      gateDiagEntry hPM c j • p (Fin.castAdd M (Fin.natAdd M (rowMajorEquiv M (i, j))))
  have hL (v : DriftParamVec M) (j : Fin M) :
      L j v = regimeMatrix (paramsOfVec M P v) hPM c i j := by
    simp only [L, p, add_apply, smul_apply, ContinuousLinearMap.proj_apply, regimeMatrix_apply,
      paramsOfVec_a, paramsOfVec_W, smul_eq_mul]; split_ifs <;> simp [mul_comm]
  refine (((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    ((L j).hasFDerivAt (x := v₀)).fun_mul (hasFDerivAt_pi'.mp hzBar j)).fun_add
      ((p (Fin.natAdd (M + M * M) i)).hasFDerivAt (x := v₀))).congr_fderiv ?_
        ).congr_of_eventuallyEq ?_
  · ext δθ; have hstep0 := congrFun (alrnnStep_eq_regimeStep (paramsOfVec M P δθ) hPM zBar₀) i
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
      hL, p, v₀, zBar₀, paramsOfVec_vecOfParams, smul_eq_mul, add_mulVec, Pi.add_apply,
      ← mulVec_mulVec, paramJacobianV_mulVec, stepStateJacobian_eq_regimeMatrix, c, hstep0,
      regimeStep_apply, mulVec, dotProduct, paramsOfVec_h, Finset.sum_add_distrib]
    simp_rw [mul_comm (zBar _ _)]; abel
  · filter_upwards [hzBar.continuousAt.tendsto.eventually
      (eventually_switchingCodeOf_eq_of_avoidsReLUKink hkink)] with v hv
    show alrnnStep (paramsOfVec M P v) (zBar v) i = _
    rw [congrFun (alrnnStep_eq_regimeStep (paramsOfVec M P v) hPM (zBar v)) i, hv,
      regimeStep_apply, mulVec, dotProduct]
    simp only [hL, p, ContinuousLinearMap.proj_apply, paramsOfVec_h, c, zBar₀]
section SensitivityRollout
variable (hNM : N ≤ M) (hPM : P ≤ M) (θ : ALRNNParams M P) (τ : ℕ) (z₁ : Fin M → ℝ)
  (x : ℕ → Fin N → ℝ)
@[simp, grind =] theorem itfSensitivity_zero : itfSensitivity hNM hPM θ τ z₁ x 0 = 0 := by rfl
@[simp, grind =] theorem itfSensitivity_one : itfSensitivity hNM hPM θ τ z₁ x 1 = 0 := by rfl
@[simp, grind =] theorem itfSensitivity_succ_of_one_le {t : ℕ} (ht : 1 ≤ t) :
    itfSensitivity hNM hPM θ τ z₁ x (t + 1) =
      stepStateJacobian θ hPM (itfIntervene hNM τ t (itfRollout hNM θ τ z₁ x t) (x t)) *
        itfSensitivityIntervene hNM τ t (itfSensitivity hNM hPM θ τ z₁ x t) +
        paramJacobianV M P (itfIntervene hNM τ t (itfRollout hNM θ τ z₁ x t) (x t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl
/-- Exact Fréchet derivative of `z_{t+1}` wrt drift parameters (`itfSensitivity`). -/
theorem hasFDerivAt_itfRollout (t : ℕ) (hkink : ∀ s ∈ Finset.Icc 1 t,
      AvoidsReLUKink hPM (itfIntervene hNM τ s (itfRollout hNM θ τ z₁ x s) (x s))) :
    HasFDerivAt (fun v : DriftParamVec M ↦ itfRollout hNM (paramsOfVec M P v) τ z₁ x (t + 1))
      (Matrix.mulVecLin (itfSensitivity hNM hPM θ τ z₁ x (t + 1))).toContinuousLinearMap
      (vecOfParams θ) := by
  induction t with
  | zero => rw [Nat.zero_add, show (Matrix.mulVecLin (itfSensitivity hNM hPM θ τ z₁ x 1)
              ).toContinuousLinearMap = 0 by ext; simp]
            exact (hasFDerivAt_const (𝕜 := ℝ) z₁ (vecOfParams θ)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun v ↦ itfRollout_one hNM (paramsOfVec M P v) τ z₁ x)
  | succ t ih =>
    have ht1 : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
    have hstep := hasFDerivAt_alrnnStep_joint θ hPM (hasFDerivAt_itfIntervene_step hNM τ (t + 1)
      (ih (rolloutAvoidsKink_mono (Nat.le_succ t) hkink)) (x (t + 1))) (by
        rw [paramsOfVec_vecOfParams]; exact hkink (t + 1) (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩))
    simp only [paramsOfVec_vecOfParams] at hstep
    rw [itfSensitivity_succ_of_one_le hNM hPM θ τ z₁ x ht1]
    simpa only [itfRollout_succ_of_one_le hNM _ τ z₁ x ht1] using hstep
/-- Exact Fréchet derivative of prediction `x̂_{t+1} = B z_{t+1}` wrt drift parameters. -/
theorem hasFDerivAt_itfPred (t : ℕ) (hkink : ∀ s ∈ Finset.Icc 1 t,
      AvoidsReLUKink hPM (itfIntervene hNM τ s (itfRollout hNM θ τ z₁ x s) (x s))) :
    HasFDerivAt (fun v ↦ obsProj hNM *ᵥ itfRollout hNM (paramsOfVec M P v) τ z₁ x (t + 1))
      (Matrix.mulVecLin (obsProj hNM *
        itfSensitivity hNM hPM θ τ z₁ x (t + 1))).toContinuousLinearMap (vecOfParams θ) :=
  ((Matrix.mulVecLin (obsProj hNM)).toContinuousLinearMap.hasFDerivAt.comp (vecOfParams θ)
    (hasFDerivAt_itfRollout hNM hPM θ τ z₁ x t hkink)).congr_fderiv (by ext; simp)
end SensitivityRollout
end Sensitivity

/-! ### 5. ITF-aligned generalized Gauss–Newton and Fisher curvature matrices -/

private lemma continuous_paramJacobianV_apply (M P : ℕ) (i : Fin M) (k : Fin (driftParamDim M)) :
    Continuous fun z : Fin M → ℝ ↦ paramJacobianV M P z i k := by
  have : ∀ j : Fin M, Continuous fun z : Fin M → ℝ ↦ partialReLU M P z j := fun j ↦ by
    simp only [partialReLU_apply]; split_ifs <;> fun_prop
  rw [show (fun z : Fin M → ℝ ↦ paramJacobianV M P z i k) =
      fun z ↦ alrnnStep (paramsOfVec M P (Pi.single k 1)) z i by
    ext z; rw [← paramJacobianV_mulVec, mulVec_single_one]; rfl]
  simp only [alrnnStep_apply, mulVec, dotProduct]; fun_prop
private lemma hasFDerivAt_smul_of_left_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : E → ℝ} {r' : E →L[ℝ] ℝ}
    {Λ : E → F} {v₀ : E} (hr : HasFDerivAt r r' v₀) (hr₀ : r v₀ = 0) (hΛ : ContinuousAt Λ v₀) :
    HasFDerivAt (fun v ↦ r v • Λ v) (r'.smulRight (Λ v₀)) v₀ := by
  have h1 : HasFDerivAt (fun v ↦ r v • (Λ v - Λ v₀)) (0 : E →L[ℝ] F) v₀ := by
    rw [hasFDerivAt_iff_isLittleO, ← Asymptotics.isLittleO_norm_right]
    have hbig : r =O[𝓝 v₀] fun v ↦ v - v₀ := by
      simpa [hr₀] using hr.isLittleO.isBigO.add (r'.isBigO_sub (𝓝 v₀) v₀)
    have hc : ContinuousAt (fun v ↦ Λ v - Λ v₀) v₀ := hΛ.sub continuousAt_const
    have ho : (fun v ↦ Λ v - Λ v₀) =o[𝓝 v₀] fun _ : E ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]; simpa using hc.tendsto
    simpa [hr₀] using hbig.norm_right.smul_isLittleO ho
  simpa using (h1.fun_add (hr.smul_const (Λ v₀))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by simp [smul_sub])
section Curvature
variable {N M P : ℕ} (hNM : N ≤ M) (hPM : P ≤ M) (θ : ALRNNParams M P) (τ : ℕ)
  (z₁ : Fin M → ℝ) (x : ℕ → Fin N → ℝ)
/-- One-step observation prediction Jacobian `J_t = B S_{t+1} ∈ ℝ^{N × p}`. -/
noncomputable def itfPredJacobian (t : ℕ) : Matrix (Fin N) (Fin (driftParamDim M)) ℝ :=
  obsProj hNM * itfSensitivity hNM hPM θ τ z₁ x (t + 1)
theorem itfPredJacobian_def (t : ℕ) : itfPredJacobian hNM hPM θ τ z₁ x t =
    obsProj hNM * itfSensitivity hNM hPM θ τ z₁ x (t + 1) := by rfl
@[simp, grind =] theorem itfPredJacobian_apply (t : ℕ) (i : Fin N) (k : Fin (driftParamDim M)) :
    itfPredJacobian hNM hPM θ τ z₁ x t i k =
      itfSensitivity hNM hPM θ τ z₁ x (t + 1) ⟨i.val, by omega⟩ k := by
  rw [itfPredJacobian_def, Matrix.mul_apply, Fintype.sum_eq_single ⟨i.val, by omega⟩]; · simp
  intro j hj; simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
/-- Per-step ITF-aligned generalized Gauss–Newton curvature matrix. -/
noncomputable def itfGaussNewtonMatrix (Λ : Matrix (Fin N) (Fin N) ℝ) (T : ℕ) :
    Matrix (Fin (driftParamDim M)) (Fin (driftParamDim M)) ℝ :=
  ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 (T - 1),
    (itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ * Λ⁻¹ * itfPredJacobian hNM hPM θ τ z₁ x t
theorem itfGaussNewtonMatrix_def (Λ : Matrix (Fin N) (Fin N) ℝ) (T : ℕ) :
    itfGaussNewtonMatrix hNM hPM θ τ z₁ x Λ T = ((T - 1 : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 (T - 1),
      (itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ * Λ⁻¹ * itfPredJacobian hNM hPM θ τ z₁ x t := by rfl
@[simp, grind =] theorem itfGaussNewtonMatrix_apply (Λ : Matrix (Fin N) (Fin N) ℝ) (T : ℕ)
    (k₁ k₂ : Fin (driftParamDim M)) : itfGaussNewtonMatrix hNM hPM θ τ z₁ x Λ T k₁ k₂ =
      ((T - 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
        ((itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ * Λ⁻¹ *
          itfPredJacobian hNM hPM θ τ z₁ x t) k₁ k₂ := by
  simp [itfGaussNewtonMatrix_def, Matrix.sum_apply]
/-- Per-step ITF-aligned isotropic Gaussian pseudo-likelihood Fisher matrix. -/
noncomputable def itfFisherMatrix (σ : ℝ) (T : ℕ) :
    Matrix (Fin (driftParamDim M)) (Fin (driftParamDim M)) ℝ :=
  (((T - 1 : ℕ) : ℝ) * σ ^ 2)⁻¹ • ∑ t ∈ Finset.Icc 1 (T - 1),
    (itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ * itfPredJacobian hNM hPM θ τ z₁ x t
theorem itfFisherMatrix_def (σ : ℝ) (T : ℕ) : itfFisherMatrix hNM hPM θ τ z₁ x σ T =
    (((T - 1 : ℕ) : ℝ) * σ ^ 2)⁻¹ • ∑ t ∈ Finset.Icc 1 (T - 1),
      (itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ * itfPredJacobian hNM hPM θ τ z₁ x t := by rfl
@[simp, grind =] theorem itfFisherMatrix_apply (σ : ℝ) (T : ℕ) (k₁ k₂ : Fin (driftParamDim M)) :
    itfFisherMatrix hNM hPM θ τ z₁ x σ T k₁ k₂ =
      (((T - 1 : ℕ) : ℝ) * σ ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 (T - 1),
        ((itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ * itfPredJacobian hNM hPM θ τ z₁ x t) k₁ k₂ := by
  simp [itfFisherMatrix_def, Matrix.sum_apply]
/-- Under isotropic covariance `Λ = σ^2 I_N`, `itfGaussNewtonMatrix` equals `itfFisherMatrix`. -/
theorem itfGaussNewtonMatrix_isotropic {σ : ℝ} (hσ : σ ≠ 0) (T : ℕ) :
    itfGaussNewtonMatrix hNM hPM θ τ z₁ x ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) T =
      itfFisherMatrix hNM hPM θ τ z₁ x σ T := by
  rcases Nat.eq_zero_or_pos N with rfl | _; · ext k₁ k₂; simp [Matrix.mul_apply]
  let _ : Invertible (σ ^ 2) := (pow_ne_zero 2 hσ).isUnit.invertible
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [Matrix.inv_smul] <;> simp [invOf_eq_inv]
  rw [itfGaussNewtonMatrix_def, itfFisherMatrix_def, hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum, smul_smul]
  rw [← _root_.mul_inv_rev, mul_comm (σ ^ 2)]
theorem isSymm_itfGaussNewtonMatrix {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.IsSymm) (T : ℕ) :
    (itfGaussNewtonMatrix hNM hPM θ τ z₁ x Λ T).IsSymm := by
  rw [IsSymm, itfGaussNewtonMatrix_def, transpose_smul, transpose_sum]
  exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hΛ.eq,
      Matrix.mul_assoc])
theorem posSemidef_itfGaussNewtonMatrix {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.PosDef) (T : ℕ) :
    (itfGaussNewtonMatrix hNM hPM θ τ z₁ x Λ T).PosSemidef := by
  rw [itfGaussNewtonMatrix_def]; refine (posSemidef_sum _ fun t _ ↦ ?_).smul (by positivity)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hΛ.posSemidef.inv.conjTranspose_mul_mul_same (itfPredJacobian hNM hPM θ τ z₁ x t)
theorem isSymm_itfFisherMatrix (σ : ℝ) (T : ℕ) :
    (itfFisherMatrix hNM hPM θ τ z₁ x σ T).IsSymm := by
  rw [IsSymm, itfFisherMatrix_def, transpose_smul, transpose_sum]
  exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [transpose_mul, transpose_transpose])
theorem posSemidef_itfFisherMatrix (σ : ℝ) (T : ℕ) :
    (itfFisherMatrix hNM hPM θ τ z₁ x σ T).PosSemidef := by
  rw [itfFisherMatrix_def]; refine (posSemidef_sum _ fun t _ ↦ ?_).smul (by positivity)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (itfPredJacobian hNM hPM θ τ z₁ x t)
theorem trace_itfFisherMatrix_nonneg (σ : ℝ) (T : ℕ) :
    0 ≤ (itfFisherMatrix hNM hPM θ τ z₁ x σ T).trace :=
  (posSemidef_itfFisherMatrix hNM hPM θ τ z₁ x σ T).trace_nonneg

private lemma hasFDerivAt_itfLoss_coord_sum (T : ℕ)
    (hkink : RolloutAvoidsKink hNM hPM θ τ z₁ x (T - 1)) :
    HasFDerivAt (fun v : DriftParamVec M ↦ itfLoss hNM (paramsOfVec M P v) τ z₁ x T)
      (((T - 1 : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 (T - 1), ∑ i : Fin N,
        (2 * ((obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1)) i - x (t + 1) i)) • ∑ k,
          itfPredJacobian hNM hPM θ τ z₁ x t i k •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (driftParamDim M) ↦ ℝ) k)
      (vecOfParams θ) := by
  refine ((HasFDerivAt.fun_sum fun t ht ↦ HasFDerivAt.fun_sum fun i _ ↦ ?_).const_mul
    ((T - 1 : ℕ) : ℝ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ itfLoss_eq_sum_sq hNM (paramsOfVec M P v) τ z₁ x T)
  have hpred := hasFDerivAt_itfPred hNM hPM θ τ z₁ x t
    (rolloutAvoidsKink_mono (Finset.mem_Icc.mp ht).2 hkink); rw [← itfPredJacobian_def] at hpred
  have hi := (hasFDerivAt_pi'.mp hpred i).sub_const (x (t + 1) i)
  refine (hi.fun_mul hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ sq _)
    |>.congr_fderiv (by ext δθ; simp only [add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, paramsOfVec_vecOfParams,
      smul_eq_mul, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Exact Fréchet derivative of `itfLoss` wrt drift parameters away from ReLU kinks. -/
theorem hasFDerivAt_itfLoss (T : ℕ) (hkink : ∀ s ∈ Finset.Icc 1 (T - 1),
      AvoidsReLUKink hPM (itfIntervene hNM τ s (itfRollout hNM θ τ z₁ x s) (x s))) :
    HasFDerivAt (fun v : DriftParamVec M ↦ itfLoss hNM (paramsOfVec M P v) τ z₁ x T)
      (((T - 1 : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 (T - 1),
        (2 : ℝ) • (dotProductBilin ℝ ℝ ((itfPredJacobian hNM hPM θ τ z₁ x t)ᵀ *ᵥ
          (obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1) - x (t + 1)))).toContinuousLinearMap)
      (vecOfParams θ) := by
  refine (hasFDerivAt_itfLoss_coord_sum hNM hPM θ τ z₁ x T hkink).congr_fderiv ?_; ext δθ
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; set J_t := itfPredJacobian hNM hPM θ τ z₁ x t
  set r_t := obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1) - x (t + 1)
  change (∑ i : Fin N, 2 * r_t i * ∑ k, J_t i k * δθ k) = 2 * ((J_tᵀ *ᵥ r_t) ⬝ᵥ δθ)
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuousAt_itfSensitivity_apply (t : ℕ)
    (hkink : RolloutAvoidsKink hNM hPM θ τ z₁ x t) (i : Fin M) (k : Fin (driftParamDim M)) :
    ContinuousAt (fun v ↦ itfSensitivity hNM hPM (paramsOfVec M P v) τ z₁ x (t + 1) i k)
      (vecOfParams θ) := by
  induction t generalizing i k with
  | zero => simpa only [Nat.zero_add, itfSensitivity_one, zero_apply] using continuousAt_const
  | succ t ih =>
    have hsub := rolloutAvoidsKink_mono (Nat.le_succ t) hkink
    have ht1 : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
    let S (v : DriftParamVec M) := itfSensitivity hNM hPM (paramsOfVec M P v) τ z₁ x (t + 1)
    set zBar : DriftParamVec M → Fin M → ℝ := fun v ↦
      itfIntervene hNM τ (t + 1) (itfRollout hNM (paramsOfVec M P v) τ z₁ x (t + 1)) (x (t + 1))
    have hzBar := (hasFDerivAt_itfIntervene_step hNM τ (t + 1)
      (hasFDerivAt_itfRollout hNM hPM θ τ z₁ x t hsub) (x (t + 1))).continuousAt
    have hk1 : AvoidsReLUKink hPM (zBar (vecOfParams θ)) := by
      simpa only [zBar, paramsOfVec_vecOfParams] using
        hkink (t + 1) (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩)
    set c := switchingCodeOf hPM (zBar (vecOfParams θ))
    have hJ (j : Fin M) : ContinuousAt
        (fun v ↦ stepStateJacobian (paramsOfVec M P v) hPM (zBar v) i j) (vecOfParams θ) :=
      (by simp only [regimeMatrix_apply, paramsOfVec_a, paramsOfVec_W]; split_ifs <;> fun_prop :
        Continuous fun v ↦ regimeMatrix (paramsOfVec M P v) hPM c i j).continuousAt.congr <|
          (hzBar.tendsto.eventually (eventually_switchingCodeOf_eq_of_avoidsReLUKink hk1)).mono
            fun v hv ↦ by change regimeMatrix _ hPM c i j = stepStateJacobian _ hPM (zBar v) i j
                          rw [stepStateJacobian_eq_regimeMatrix, hv]
    have hV := (continuous_paramJacobianV_apply M P i k).continuousAt.comp hzBar
    have hSBar (j : Fin M) : ContinuousAt
        (fun v ↦ itfSensitivityIntervene hNM τ (t + 1) (S v) j k) (vecOfParams θ) := by
      have := fun l : Fin M ↦ ih hsub l k
      simp only [S, itfSensitivityIntervene_apply, Matrix.mul_apply]; split_ifs <;> fun_prop
    exact (by fun_prop : ContinuousAt (fun v ↦ (∑ j : Fin M,
        stepStateJacobian (paramsOfVec M P v) hPM (zBar v) i j *
          itfSensitivityIntervene hNM τ (t + 1) (S v) j k) +
      paramJacobianV M P (zBar v) i k) (vecOfParams θ)).congr
      (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [S]; rw [itfSensitivity_succ_of_one_le hNM hPM _ τ z₁ x ht1, Matrix.add_apply,
          Matrix.mul_apply])
private lemma eventually_avoidsReLUKink_rollout (K : ℕ)
    (hkink : RolloutAvoidsKink hNM hPM θ τ z₁ x K) :
    ∀ᶠ v in 𝓝 (vecOfParams θ), RolloutAvoidsKink hNM hPM (paramsOfVec M P v) τ z₁ x K := by
  rw [Filter.eventually_all_finset]; intro s hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hs).1
  exact (hasFDerivAt_itfIntervene_step hNM τ (t + 1) (hasFDerivAt_itfRollout hNM hPM θ τ z₁ x t
    (rolloutAvoidsKink_mono ((Nat.le_succ t).trans (Finset.mem_Icc.mp hs).2) hkink))
    (x (t + 1))).continuousAt.eventually ((isOpen_avoidsReLUKink hPM).mem_nhds
      (by simpa only [Set.mem_ofPred_eq, paramsOfVec_vecOfParams] using hkink (t + 1) hs))

/-- Differentiability of `fderiv ℝ (itfLoss ...)` at zero prediction residual away from ReLU
kinks, and equality of the `(2 σ^2)⁻¹`-scaled second Fréchet derivative with `itfFisherMatrix`. -/
theorem fderiv_fderiv_itfLoss_zero_residual {σ : ℝ} (hσ : σ ≠ 0) (T : ℕ)
    (hkink : ∀ s ∈ Finset.Icc 1 (T - 1),
      AvoidsReLUKink hPM (itfIntervene hNM τ s (itfRollout hNM θ τ z₁ x s) (x s)))
    (hres : ∀ t ∈ Finset.Icc 1 (T - 1),
      obsProj hNM *ᵥ itfRollout hNM θ τ z₁ x (t + 1) = x (t + 1)) :
    DifferentiableAt ℝ
        (fderiv ℝ (fun v : DriftParamVec M ↦ itfLoss hNM (paramsOfVec M P v) τ z₁ x T))
        (vecOfParams θ) ∧ ∀ u w : DriftParamVec M,
      (2 * σ ^ 2)⁻¹ * fderiv ℝ
          (fderiv ℝ (fun v : DriftParamVec M ↦ itfLoss hNM (paramsOfVec M P v) τ z₁ x T))
          (vecOfParams θ) u w = u ⬝ᵥ (itfFisherMatrix hNM hPM θ τ z₁ x σ T *ᵥ w) := by
  set Λ : ℕ → Fin N → DriftParamVec M → (DriftParamVec M →L[ℝ] ℝ) := fun t i v ↦
    ∑ k, itfPredJacobian hNM hPM (paramsOfVec M P v) τ z₁ x t i k • ContinuousLinearMap.proj k
  set r : ℕ → Fin N → DriftParamVec M → ℝ := fun t i v ↦
    (obsProj hNM *ᵥ itfRollout hNM (paramsOfVec M P v) τ z₁ x (t + 1)) i - x (t + 1) i
  have hev : (fderiv ℝ fun v : DriftParamVec M ↦ itfLoss hNM (paramsOfVec M P v) τ z₁ x T)
      =ᶠ[𝓝 (vecOfParams θ)] fun v ↦ ((T - 1 : ℕ) : ℝ)⁻¹ •
        ∑ t ∈ Finset.Icc 1 (T - 1), ∑ i : Fin N, (2 * r t i v) • Λ t i v := by
    filter_upwards [eventually_avoidsReLUKink_rollout hNM hPM θ τ z₁ x (T - 1) hkink] with v hv
    have h := hasFDerivAt_itfLoss_coord_sum hNM hPM (paramsOfVec M P v) τ z₁ x T hv
    rw [vecOfParams_paramsOfVec] at h; exact h.fderiv
  have hterm : ∀ t ∈ Finset.Icc 1 (T - 1), HasFDerivAt (fun v ↦ ∑ i : Fin N, (2 * r t i v) •
      Λ t i v) (∑ i : Fin N, ((2 : ℝ) • Λ t i (vecOfParams θ)).smulRight (Λ t i (vecOfParams θ)))
      (vecOfParams θ) := fun t ht ↦ HasFDerivAt.fun_sum fun i _ ↦ by
    have hsub := rolloutAvoidsKink_mono (Finset.mem_Icc.mp ht).2 hkink
    have hpred := hasFDerivAt_itfPred hNM hPM θ τ z₁ x t hsub; rw [← itfPredJacobian_def] at hpred
    have hr' : HasFDerivAt (fun v ↦ 2 * r t i v) ((2 : ℝ) • Λ t i (vecOfParams θ))
        (vecOfParams θ) := (((hasFDerivAt_pi'.mp hpred i).sub_const (x (t + 1) i)).const_mul
          2).congr_fderiv (by ext δθ; simp [Λ, paramsOfVec_vecOfParams, mulVec, dotProduct])
    have hr₀ : 2 * r t i (vecOfParams θ) = 0 := by
      dsimp only [r]; rw [paramsOfVec_vecOfParams, congrFun (hres t ht) i, sub_self, mul_zero]
    have hJc (k : Fin (driftParamDim M)) : ContinuousAt
        (fun v ↦ itfPredJacobian hNM hPM (paramsOfVec M P v) τ z₁ x t i k) (vecOfParams θ) := by
      simp_rw [itfPredJacobian_apply]
      exact continuousAt_itfSensitivity_apply hNM hPM θ τ z₁ x t hsub ⟨i.val, by omega⟩ k
    exact hasFDerivAt_smul_of_left_eq_zero hr' hr₀ (by dsimp only [Λ]; fun_prop)
  have h2nd := ((HasFDerivAt.fun_sum hterm).const_smul ((T - 1 : ℕ) : ℝ)⁻¹).congr_of_eventuallyEq
    hev; refine ⟨h2nd.differentiableAt, fun u w ↦ ?_⟩; rw [h2nd.fderiv]
  have hscale : (2 * σ ^ 2)⁻¹ * ((T - 1 : ℕ) : ℝ)⁻¹ * 2 = (((T - 1 : ℕ) : ℝ) * σ ^ 2)⁻¹ := by
    have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; field_simp
  let J (t : ℕ) := itfPredJacobian hNM hPM θ τ z₁ x t
  have hsum_eq : (∑ t ∈ Finset.Icc 1 (T - 1), ∑ i : Fin N,
      2 * (∑ k, J t i k * u k) * (∑ k, J t i k * w k)) =
        2 * ∑ t ∈ Finset.Icc 1 (T - 1), u ⬝ᵥ (((J t)ᵀ * J t) *ᵥ w) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change 2 * ((J t *ᵥ u) i) * ((J t *ᵥ w) i) = 2 * (((J t *ᵥ u) i) * ((J t *ᵥ w) i)); ring
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, paramsOfVec_vecOfParams, smul_eq_mul, Λ, itfFisherMatrix_def,
    smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum]
  rw [show (∑ t ∈ Finset.Icc 1 (T - 1), ∑ i : Fin N, 2 * (∑ k, J t i k * u k) *
    (∑ k, J t i k * w k)) = _ from hsum_eq, ← mul_assoc, ← mul_assoc, hscale]
end Curvature
/-- Non-degenerate coupled AL-RNN rollout (`M = 2`, `P = 1`, `N = 1`, `T = 3`, `τ = 1`, `σ = 1`)
satisfying `AvoidsReLUKink` and zero prediction residual at every step with `0 < tr(ℐ_ITF)`. -/
theorem exists_nontrivial_itfFisherMatrix_pos_trace :
    ∃ (θ : ALRNNParams 2 1) (z₁ : Fin 2 → ℝ) (x : ℕ → Fin 1 → ℝ),
      (∀ s ∈ Finset.Icc 1 (3 - 1), AvoidsReLUKink (by decide : 1 ≤ 2) (itfIntervene
        (by decide : 1 ≤ 2) 1 s (itfRollout (by decide : 1 ≤ 2) θ 1 z₁ x s) (x s))) ∧
      (∀ t ∈ Finset.Icc 1 (3 - 1), obsProj (by decide : 1 ≤ 2) *ᵥ
        itfRollout (by decide : 1 ≤ 2) θ 1 z₁ x (t + 1) = x (t + 1)) ∧
      0 < (itfFisherMatrix (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) θ 1 z₁ x 1 3).trace := by
  have hNM : 1 ≤ 2 := by decide
  have hPM : 1 ≤ 2 := by decide
  let θ : ALRNNParams 2 1 := ⟨![0, 1], ![![0, 1], ![0, 0]], ![0, 0]⟩
  let z₁ : Fin 2 → ℝ := ![1, 1]; let x : ℕ → Fin 1 → ℝ := fun _ ↦ ![1]
  have hstep : alrnnStep θ z₁ = z₁ := by
    ext i; fin_cases i <;> simp [θ, z₁, alrnnStep_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hover (t : ℕ) : itfOverwrite hNM z₁ (x t) = z₁ := by ext i; fin_cases i <;> simp [z₁, x]
  have hroll (s : ℕ) : itfRollout hNM θ 1 z₁ x s = z₁ := by
    induction s with
    | zero => exact itfRollout_zero hNM θ 1 z₁ x
    | succ s ih => rcases Nat.eq_zero_or_pos s with rfl | hs
                   · exact itfRollout_one hNM θ 1 z₁ x
                   · rw [itfRollout_succ_of_one_le hNM θ 1 z₁ x hs, ih, itfIntervene_def,
                       ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hs, Nat.one_dvd s⟩ hnot, hover s,
                       hstep]
  refine ⟨θ, z₁, x, ?_, fun t _ ↦ by ext i; fin_cases i; simp [hroll (t + 1), z₁, x], ?_⟩
  · intro s hs j; fin_cases j
    have hs0 : 0 < s := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hs).1
    rw [hroll s, itfIntervene_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hs0, Nat.one_dvd s⟩ hnot, hover s]; simp [z₁]
  · set k₀ : Fin (driftParamDim 2) := Fin.natAdd (2 + 2 * 2) 0
    have hJ1 : itfPredJacobian hNM hPM θ 1 z₁ x 1 0 k₀ = 1 := by
      rw [itfPredJacobian_apply, itfSensitivity_succ_of_one_le hNM hPM θ 1 z₁ x le_rfl,
        itfSensitivity_one, show itfSensitivityIntervene hNM 1 1 0 = 0
          by simp [itfSensitivityIntervene_def], Matrix.mul_zero, zero_add]
      dsimp only [k₀]; rw [paramJacobianV_apply, Fin.addCases_right, paramJacobianH_apply]; simp
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ ↦
      (posSemidef_itfFisherMatrix hNM hPM θ 1 z₁ x 1 3).diag_nonneg) (Finset.mem_univ k₀))
    rw [itfFisherMatrix_apply, show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide)]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, transpose_apply, hJ1]
    nlinarith [mul_self_nonneg (itfPredJacobian hNM hPM θ 1 z₁ x 2 0 k₀)]
end Papers.arxiv_2604_25904
