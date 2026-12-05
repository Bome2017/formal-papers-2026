module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Lin, Laura P. Schaposnik, "TAPS:
   Target-Aware Permanent Sampling for Graph Diffusion", arXiv:2609.37247,
   https://arxiv.org/abs/2609.37247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Regularized Target Risk and Full-State Risk Comparison for TAPS

This module formalizes the Tikhonov-regularized target estimation objective `J_β`, its unique
closed-form ridge minimizer `w_β` (Proposition 2.3), the normalized target risk decomposition
`r_β^2 = b_β^2 + a_β^2` into target mismatch and estimator amplification, the worst-direction
full-state risk bound `r_β ≤ r_{full,β}` (Proposition 2.4), the effective target dimension
`d_{eff}(δ)`, and row-augmentation monotonicity under additional repeated observations.

## Main declarations

- **Regularized objective and positive-definite Gram matrices**:
  - `regTargetObj`, `regTargetObj_def`, `regTargetRiskVal`, `regTargetRiskVal_def`,
    `posDef_mul_transpose_add_smul_one`, `posDef_transpose_mul_add_smul_one`,
    `push_through_inv_mul`.
- **Ridge minimizer and closed-form risk (Proposition 2.3)**:
  - `wBeta`, `wBeta_def`, `regTargetObj_eq_add_quad`, `regTargetObj_ge_wBeta`,
    `regTargetObj_eq_wBeta_iff`, `regTargetRiskVal_eq`.
- **Normalized risk, mismatch, and amplification**:
  - `normTargetRisk`, `normTargetRisk_def`, `targetMismatch`, `targetMismatch_def`,
    `estimatorAmplification`, `estimatorAmplification_def`, `normTargetRisk_nonneg`,
    `normTargetRisk_sq_eq_mismatch_sq_add_amplification_sq`.
- **Smallest singular value and full-state risk comparison (Proposition 2.4)**:
  - `minSingularValue`, `minSingularValue_def`, `minSingularValue_nonneg`,
    `minSingularValue_eq_zero_of_rank_lt`, `minSingularValue_sq_mul_norm_sq_le`,
    `fullStateRisk`, `fullStateRisk_def`, `normTargetRisk_le_fullStateRisk`.
- **Effective target dimension and row-augmentation monotonicity**:
  - `effectiveTargetDim`, `effectiveTargetDim_def`, `effectiveTargetDim_le`,
    `effectiveTargetDim_antitone`, `minSingularValue_le_fromRows`, `normTargetRisk_fromRows_le`,
    `fullStateRisk_fromRows_le`.

## Source correspondence

- Section 2.3 (`\label{sec:stable}` of `arXiv:2609.37247`):
  - `\eqref{jb}`: `regTargetObj`, `regTargetRiskVal`.
  - Proposition 2.3 (`\label{prop:risk}`, `\eqref{wbeta}`): `wBeta`, `regTargetObj_eq_add_quad`,
    `regTargetObj_ge_wBeta`, `regTargetObj_eq_wBeta_iff`, `regTargetRiskVal_eq`.
  - `\eqref{rbeta}`, `\eqref{ab}`: `normTargetRisk`, `targetMismatch`, `estimatorAmplification`,
    `normTargetRisk_sq_eq_mismatch_sq_add_amplification_sq`.
  - `\eqref{rfull}` and Proposition 2.4: `minSingularValue`,
    `fullStateRisk`, `normTargetRisk_le_fullStateRisk`.
  - `\eqref{deff}`: `effectiveTargetDim`, `effectiveTargetDim_le`, `effectiveTargetDim_antitone`.
  - Proposition 2.5 (`\label{prop:time-monotonicity}`, row-augmentation inequalities):
    `normTargetRisk_fromRows_le`, `fullStateRisk_fromRows_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2609_37247

/-! ### 1. Regularized Target Objective and Positive-Definite Gram Matrices -/

section Objective

/-- The Tikhonov-regularized target estimation objective
`J_β(w) = ‖Bᵀ w - g‖_2^2 + β ‖w‖_2^2` for observation matrix `B : Matrix m (Fin K) ℝ`,
regularization parameter `β : ℝ`, target vector `g : Fin K → ℝ`, and weight vector `w : m → ℝ`.
-/
noncomputable def regTargetObj {m : Type*} [Fintype m] {K : ℕ} (B : Matrix m (Fin K) ℝ)
    (β : ℝ) (g : Fin K → ℝ) (w : m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Bᵀ.mulVec w - g)‖ ^ 2 + β * ‖WithLp.toLp 2 w‖ ^ 2

/-- Definitional expansion of `regTargetObj`. -/
theorem regTargetObj_def {m : Type*} [Fintype m] {K : ℕ} (B : Matrix m (Fin K) ℝ) (β : ℝ)
    (g : Fin K → ℝ) (w : m → ℝ) :
    regTargetObj B β g w =
      ‖WithLp.toLp 2 (Bᵀ.mulVec w - g)‖ ^ 2 + β * ‖WithLp.toLp 2 w‖ ^ 2 := rfl

/-- The minimum regularized target risk `J_β = inf_w {‖Bᵀ w - g‖_2^2 + β ‖w‖_2^2}`. -/
noncomputable def regTargetRiskVal {m : Type*} [Fintype m] {K : ℕ} (B : Matrix m (Fin K) ℝ)
    (β : ℝ) (g : Fin K → ℝ) : ℝ :=
  ⨅ w : m → ℝ, regTargetObj B β g w

/-- Definitional expansion of `regTargetRiskVal`. -/
theorem regTargetRiskVal_def {m : Type*} [Fintype m] {K : ℕ} (B : Matrix m (Fin K) ℝ) (β : ℝ)
    (g : Fin K → ℝ) :
    regTargetRiskVal B β g = ⨅ w : m → ℝ, regTargetObj B β g w := rfl

/-- For `β > 0`, the regularized row-Gram matrix `B * Bᵀ + β • 1` is positive definite. -/
theorem posDef_mul_transpose_add_smul_one {m : Type*} [Finite m] [DecidableEq m] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) :
    (B * Bᵀ + β • 1).PosDef := by
  have hgram : (B * Bᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose B
  exact Matrix.PosDef.posSemidef_add hgram (Matrix.PosDef.one.smul hβ)

/-- For `β > 0`, the regularized column-Gram matrix `Bᵀ * B + β • 1` is positive definite. -/
theorem posDef_transpose_mul_add_smul_one {m : Type*} [Fintype m] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) :
    (Bᵀ * B + β • 1).PosDef := by
  have hgram : (Bᵀ * B).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  exact Matrix.PosDef.posSemidef_add hgram (Matrix.PosDef.one.smul hβ)

/-- Matrix push-through identity `(B * Bᵀ + β • 1)⁻¹ * B = B * (Bᵀ * B + β • 1)⁻¹` for `β > 0`.
-/
theorem push_through_inv_mul {m : Type*} [Fintype m] [DecidableEq m] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) :
    (B * Bᵀ + β • 1)⁻¹ * B = B * (Bᵀ * B + β • 1)⁻¹ := by
  set M₁ : Matrix m m ℝ := B * Bᵀ + β • 1
  set M₂ : Matrix (Fin K) (Fin K) ℝ := Bᵀ * B + β • 1
  let _ : Invertible M₁ := (posDef_mul_transpose_add_smul_one B hβ).isUnit.invertible
  let _ : Invertible M₂ := (posDef_transpose_mul_add_smul_one B hβ).isUnit.invertible
  have hinter : M₁ * B = B * M₂ := by
    simp only [M₁, M₂, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc M₁⁻¹ * B
      = M₁⁻¹ * (B * (M₂ * M₂⁻¹)) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = M₁⁻¹ * ((M₁ * B) * M₂⁻¹) := by rw [← Matrix.mul_assoc B M₂ M₂⁻¹, hinter]
    _ = ((M₁⁻¹ * M₁) * B) * M₂⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B * M₂⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]

end Objective

/-! ### 2. Proposition 2.3: Minimizing Ridge Estimator and Closed-Form Risk -/

section Minimizer

private lemma norm_toLp_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ) (w : ι → ℝ) :
    v ⬝ᵥ Aᵀ.mulVec w = w ⬝ᵥ A.mulVec v := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]

private lemma mulVec_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    A.mulVec x ⬝ᵥ A.mulVec x = x ⬝ᵥ (Aᵀ * A).mulVec x := by
  rw [← Matrix.mulVec_mulVec, ← dotProduct_transpose_mulVec]

variable {m : Type*} [Fintype m] {K : ℕ}

/-- The ridge-regularized target estimator `w_β = (B * Bᵀ + β • 1)⁻¹ B g`. -/
noncomputable def wBeta [DecidableEq m] (B : Matrix m (Fin K) ℝ) (β : ℝ) (g : Fin K → ℝ) :
    m → ℝ :=
  (B * Bᵀ + β • 1)⁻¹.mulVec (B.mulVec g)

/-- Definitional expansion of `wBeta`. -/
theorem wBeta_def [DecidableEq m] (B : Matrix m (Fin K) ℝ) (β : ℝ) (g : Fin K → ℝ) :
    wBeta B β g = (B * Bᵀ + β • 1)⁻¹.mulVec (B.mulVec g) := rfl

/-- Completing the square for `regTargetObj` around `wBeta B β g` when `β > 0`. -/
theorem regTargetObj_eq_add_quad [DecidableEq m] (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β)
    (g : Fin K → ℝ) (w : m → ℝ) :
    regTargetObj B β g w =
      (w - wBeta B β g) ⬝ᵥ (B * Bᵀ + β • 1).mulVec (w - wBeta B β g) +
        β * (g ⬝ᵥ (Bᵀ * B + β • 1)⁻¹.mulVec g) := by
  set M₁ : Matrix m m ℝ := B * Bᵀ + β • 1
  set M₂ : Matrix (Fin K) (Fin K) ℝ := Bᵀ * B + β • 1
  set w₀ : m → ℝ := wBeta B β g
  have hM₁_pos : M₁.PosDef := posDef_mul_transpose_add_smul_one B hβ
  have hM₂_pos : M₂.PosDef := posDef_transpose_mul_add_smul_one B hβ
  let _ : Invertible M₁ := hM₁_pos.isUnit.invertible
  let _ : Invertible M₂ := hM₂_pos.isUnit.invertible
  have hM₁_symm : M₁ᵀ = M₁ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.PosDef.isHermitian hM₁_pos).eq
  have hM₁w₀ : M₁.mulVec w₀ = B.mulVec g := by
    rw [show w₀ = M₁⁻¹.mulVec (B.mulVec g) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hobj_expand :
      regTargetObj B β g w =
        w ⬝ᵥ M₁.mulVec w - 2 * (w ⬝ᵥ B.mulVec g) + g ⬝ᵥ g := by
    rw [regTargetObj_def, norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
    have h1 : (Bᵀ.mulVec w - g) ⬝ᵥ (Bᵀ.mulVec w - g) =
        w ⬝ᵥ (B * Bᵀ).mulVec w - 2 * (w ⬝ᵥ B.mulVec g) + g ⬝ᵥ g := by
      have ha : Bᵀ.mulVec w ⬝ᵥ Bᵀ.mulVec w = w ⬝ᵥ (B * Bᵀ).mulVec w := by
        rw [mulVec_dotProduct_mulVec, Matrix.transpose_transpose]
      have hb : Bᵀ.mulVec w ⬝ᵥ g = w ⬝ᵥ B.mulVec g :=
        (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec B g w)
      have hc : g ⬝ᵥ Bᵀ.mulVec w = w ⬝ᵥ B.mulVec g :=
        dotProduct_transpose_mulVec B g w
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, hb, hc]
      ring
    have h2 : β * (w ⬝ᵥ w) = w ⬝ᵥ (β • (1 : Matrix m m ℝ)).mulVec w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h1, h2, show M₁.mulVec w = (B * Bᵀ).mulVec w + (β • (1 : Matrix m m ℝ)).mulVec w from
      Matrix.add_mulVec _ _ _, dotProduct_add]
    ring
  have hquad_expand :
      (w - w₀) ⬝ᵥ M₁.mulVec (w - w₀) =
        w ⬝ᵥ M₁.mulVec w - 2 * (w ⬝ᵥ B.mulVec g) + w₀ ⬝ᵥ B.mulVec g := by
    have hcross : w₀ ⬝ᵥ M₁.mulVec w = w ⬝ᵥ B.mulVec g := by
      calc w₀ ⬝ᵥ M₁.mulVec w
          = w₀ ⬝ᵥ M₁ᵀ.mulVec w := by rw [hM₁_symm]
        _ = w ⬝ᵥ M₁.mulVec w₀ := dotProduct_transpose_mulVec M₁ w₀ w
        _ = w ⬝ᵥ B.mulVec g := by rw [hM₁w₀]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hM₁w₀, hcross]
    ring
  have hw₀_push : w₀ = B.mulVec (M₂⁻¹.mulVec g) := by
    rw [show w₀ = M₁⁻¹.mulVec (B.mulVec g) from rfl, Matrix.mulVec_mulVec,
      push_through_inv_mul B hβ, ← Matrix.mulVec_mulVec]
  have hval_eq : g ⬝ᵥ g - w₀ ⬝ᵥ B.mulVec g = β * (g ⬝ᵥ M₂⁻¹.mulVec g) := by
    have h1 : w₀ ⬝ᵥ B.mulVec g = (M₂⁻¹.mulVec g) ⬝ᵥ (Bᵀ * B).mulVec g := by
      calc w₀ ⬝ᵥ B.mulVec g
          = B.mulVec g ⬝ᵥ B.mulVec (M₂⁻¹.mulVec g) := by rw [hw₀_push, dotProduct_comm]
        _ = (M₂⁻¹.mulVec g) ⬝ᵥ Bᵀ.mulVec (B.mulVec g) :=
            (dotProduct_transpose_mulVec B (M₂⁻¹.mulVec g) (B.mulVec g)).symm
        _ = (M₂⁻¹.mulVec g) ⬝ᵥ (Bᵀ * B).mulVec g := by rw [Matrix.mulVec_mulVec]
    have h2 : (M₂⁻¹.mulVec g) ⬝ᵥ (Bᵀ * B).mulVec g = g ⬝ᵥ ((Bᵀ * B) * M₂⁻¹).mulVec g := by
      have hsym : (Bᵀ * B)ᵀ = Bᵀ * B := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (M₂⁻¹.mulVec g) ⬝ᵥ (Bᵀ * B).mulVec g
          = (M₂⁻¹.mulVec g) ⬝ᵥ (Bᵀ * B)ᵀ.mulVec g := by rw [hsym]
        _ = g ⬝ᵥ (Bᵀ * B).mulVec (M₂⁻¹.mulVec g) :=
            dotProduct_transpose_mulVec (Bᵀ * B) (M₂⁻¹.mulVec g) g
        _ = g ⬝ᵥ ((Bᵀ * B) * M₂⁻¹).mulVec g := by rw [Matrix.mulVec_mulVec]
    have h3 : (Bᵀ * B) * M₂⁻¹ = 1 - β • M₂⁻¹ := by
      have hsub : Bᵀ * B = M₂ - β • 1 := by simp [M₂]
      rw [hsub, Matrix.sub_mul, Matrix.mul_inv_of_invertible, Matrix.smul_mul, Matrix.one_mul]
    rw [h1, h2, h3, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  linarith

/-- For `β > 0`, `wBeta B β g` achieves the global minimum of `regTargetObj B β g`. -/
theorem regTargetObj_ge_wBeta [DecidableEq m] (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β)
    (g : Fin K → ℝ) (w : m → ℝ) :
    regTargetObj B β g (wBeta B β g) ≤ regTargetObj B β g w := by
  have h1 := regTargetObj_eq_add_quad B hβ g (wBeta B β g)
  have h2 := regTargetObj_eq_add_quad B hβ g w
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add] at h1
  have hnonneg :
      0 ≤ (w - wBeta B β g) ⬝ᵥ (B * Bᵀ + β • 1).mulVec (w - wBeta B β g) := by
    simpa using
      (posDef_mul_transpose_add_smul_one B hβ).posSemidef.dotProduct_mulVec_nonneg (w - wBeta B β g)
  linarith

/-- For `β > 0`, `w` minimizes `regTargetObj B β g` if and only if `w = wBeta B β g`. -/
theorem regTargetObj_eq_wBeta_iff [DecidableEq m] (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β)
    (g : Fin K → ℝ) (w : m → ℝ) :
    regTargetObj B β g w = regTargetObj B β g (wBeta B β g) ↔ w = wBeta B β g := by
  constructor
  · intro heq
    have h1 := regTargetObj_eq_add_quad B hβ g (wBeta B β g)
    have h2 := regTargetObj_eq_add_quad B hβ g w
    simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add] at h1
    have hquad0 :
        (w - wBeta B β g) ⬝ᵥ (B * Bᵀ + β • 1).mulVec (w - wBeta B β g) = 0 := by linarith
    by_contra hne
    have hdiff : w - wBeta B β g ≠ 0 := sub_ne_zero.mpr hne
    have hpos :
        0 < (w - wBeta B β g) ⬝ᵥ (B * Bᵀ + β • 1).mulVec (w - wBeta B β g) := by
      simpa using (posDef_mul_transpose_add_smul_one B hβ).dotProduct_mulVec_pos hdiff
    linarith
  · rintro rfl; rfl

/-- Closed-form regularized target risk `J_β = β gᵀ (Bᵀ B + β I)⁻¹ g` for `β > 0`. -/
theorem regTargetRiskVal_eq (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) (g : Fin K → ℝ) :
    regTargetRiskVal B β g = β * (g ⬝ᵥ (Bᵀ * B + β • 1)⁻¹.mulVec g) := by
  classical
  have hbdd : BddBelow (Set.range (regTargetObj B β g)) :=
    ⟨regTargetObj B β g (wBeta B β g), by
      rintro _ ⟨w, rfl⟩
      exact regTargetObj_ge_wBeta B hβ g w⟩
  have hinf : regTargetRiskVal B β g = regTargetObj B β g (wBeta B β g) :=
    le_antisymm (ciInf_le hbdd (wBeta B β g))
      (le_ciInf fun w ↦ regTargetObj_ge_wBeta B hβ g w)
  have hval := regTargetObj_eq_add_quad B hβ g (wBeta B β g)
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hval
  exact hinf.trans hval

end Minimizer

/-! ### 3. Normalized Risk, Target Mismatch, and Estimator Amplification -/

section NormalizedRisk

variable {m : Type*} [Fintype m] {K : ℕ}

/-- Normalized target risk `r_β(S; g) = √(J_β / ‖g‖_2^2)`. -/
noncomputable def normTargetRisk (B : Matrix m (Fin K) ℝ) (β : ℝ) (g : Fin K → ℝ) : ℝ :=
  Real.sqrt (regTargetRiskVal B β g / ‖WithLp.toLp 2 g‖ ^ 2)

/-- Definitional expansion of `normTargetRisk`. -/
theorem normTargetRisk_def (B : Matrix m (Fin K) ℝ) (β : ℝ) (g : Fin K → ℝ) :
    normTargetRisk B β g = Real.sqrt (regTargetRiskVal B β g / ‖WithLp.toLp 2 g‖ ^ 2) := rfl

/-- Normalized target mismatch `b_β = ‖Bᵀ w_β - g‖_2 / ‖g‖_2`. -/
noncomputable def targetMismatch [DecidableEq m] (B : Matrix m (Fin K) ℝ) (β : ℝ)
    (g : Fin K → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Bᵀ.mulVec (wBeta B β g) - g)‖ / ‖WithLp.toLp 2 g‖

/-- Definitional expansion of `targetMismatch`. -/
theorem targetMismatch_def [DecidableEq m] (B : Matrix m (Fin K) ℝ) (β : ℝ) (g : Fin K → ℝ) :
    targetMismatch B β g =
      ‖WithLp.toLp 2 (Bᵀ.mulVec (wBeta B β g) - g)‖ / ‖WithLp.toLp 2 g‖ := rfl

/-- Normalized estimator amplification `a_β = √β ‖w_β‖_2 / ‖g‖_2`. -/
noncomputable def estimatorAmplification [DecidableEq m] (B : Matrix m (Fin K) ℝ) (β : ℝ)
    (g : Fin K → ℝ) : ℝ :=
  Real.sqrt β * ‖WithLp.toLp 2 (wBeta B β g)‖ / ‖WithLp.toLp 2 g‖

/-- Definitional expansion of `estimatorAmplification`. -/
theorem estimatorAmplification_def [DecidableEq m] (B : Matrix m (Fin K) ℝ) (β : ℝ)
    (g : Fin K → ℝ) :
    estimatorAmplification B β g =
      Real.sqrt β * ‖WithLp.toLp 2 (wBeta B β g)‖ / ‖WithLp.toLp 2 g‖ := rfl

/-- `normTargetRisk B β g` is nonnegative. -/
theorem normTargetRisk_nonneg (B : Matrix m (Fin K) ℝ) (β : ℝ) (g : Fin K → ℝ) :
    0 ≤ normTargetRisk B β g :=
  Real.sqrt_nonneg _

/-- Mismatch–amplification decomposition `r_β^2 = b_β^2 + a_β^2` for `β > 0` and `g ≠ 0`. -/
theorem normTargetRisk_sq_eq_mismatch_sq_add_amplification_sq [DecidableEq m]
    (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) {g : Fin K → ℝ} (_hg : g ≠ 0) :
    normTargetRisk B β g ^ 2 = targetMismatch B β g ^ 2 + estimatorAmplification B β g ^ 2 := by
  have hJ_eq : regTargetRiskVal B β g = regTargetObj B β g (wBeta B β g) := by
    have h1 := regTargetRiskVal_eq B hβ g
    have h2 := regTargetObj_eq_add_quad B hβ g (wBeta B β g)
    simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add] at h2
    exact h1.trans h2.symm
  have hJ_nonneg : 0 ≤ regTargetRiskVal B β g := by
    rw [hJ_eq, regTargetObj_def]
    positivity
  rw [normTargetRisk_def, Real.sq_sqrt (div_nonneg hJ_nonneg (sq_nonneg _)), hJ_eq,
    regTargetObj_def, targetMismatch_def, estimatorAmplification_def]
  calc (‖WithLp.toLp 2 (Bᵀ.mulVec (wBeta B β g) - g)‖ ^ 2 +
          β * ‖WithLp.toLp 2 (wBeta B β g)‖ ^ 2) / ‖WithLp.toLp 2 g‖ ^ 2
      = (‖WithLp.toLp 2 (Bᵀ.mulVec (wBeta B β g) - g)‖ ^ 2 +
          Real.sqrt β ^ 2 * ‖WithLp.toLp 2 (wBeta B β g)‖ ^ 2) / ‖WithLp.toLp 2 g‖ ^ 2 := by
        rw [Real.sq_sqrt hβ.le]
    _ = (‖WithLp.toLp 2 (Bᵀ.mulVec (wBeta B β g) - g)‖ / ‖WithLp.toLp 2 g‖) ^ 2 +
          (Real.sqrt β * ‖WithLp.toLp 2 (wBeta B β g)‖ / ‖WithLp.toLp 2 g‖) ^ 2 := by ring

end NormalizedRisk

/-! ### 4. Smallest Singular Value and Proposition 2.4: Target vs. Full-State Risk -/

section FullStateComparison

variable {m : Type*} [Fintype m] {K : ℕ}

/-- The smallest singular value `σ_{min}(B)` of `B : Matrix m (Fin K) ℝ` (returning `0` when
`K = 0` or `B` is rank deficient). -/
noncomputable def minSingularValue (B : Matrix m (Fin K) ℝ) : ℝ :=
  if 0 < K then B.toEuclideanLin.singularValues (K - 1) else 0

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def (B : Matrix m (Fin K) ℝ) :
    minSingularValue B = if 0 < K then B.toEuclideanLin.singularValues (K - 1) else 0 := rfl

/-- `minSingularValue B` is nonnegative. -/
theorem minSingularValue_nonneg (B : Matrix m (Fin K) ℝ) : 0 ≤ minSingularValue B := by
  rw [minSingularValue_def]
  split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact le_rfl

/-- If `0 < K` and `Matrix.rank B < K`, then `minSingularValue B = 0`. -/
theorem minSingularValue_eq_zero_of_rank_lt (B : Matrix m (Fin K) ℝ) (hK : 0 < K)
    (hrank : Matrix.rank B < K) :
    minSingularValue B = 0 := by
  rw [minSingularValue_def, ite_eq_left_iff.mpr fun h ↦ absurd hK h,
    LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  omega

/-- Lower bound `σ_{min}(B)^2 ‖x‖_2^2 ≤ ‖B x‖_2^2` for every state vector `x : Fin K → ℝ`. -/
theorem minSingularValue_sq_mul_norm_sq_le (B : Matrix m (Fin K) ℝ) (x : Fin K → ℝ) :
    minSingularValue B ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (B.mulVec x)‖ ^ 2 := by
  by_cases hK : 0 < K
  · let T := B.toEuclideanLin
    let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 x
    by_cases hu : u = 0
    · simp [u] at hu
      simp [hu]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let e : Fin 1 → EuclideanSpace ℝ (Fin K) := fun _ ↦ ‖u‖⁻¹ • u
      have he : Orthonormal ℝ e := by
        rw [orthonormal_iff_ite]
        intro i j
        have hij : i = j := Subsingleton.elim i j
        subst hij
        simp [e, norm_smul, inv_mul_cancel₀ hunorm.ne']
      let S := LinearMap.adjoint T ∘ₗ T
      have hS : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
      have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
      have hky := hS.sum_eigenvaluesAsc_le_sum_inner_apply_self hn he
      have hidx : K - 1 < K := Nat.sub_lt hK zero_lt_one
      have hrev : (⟨0, hK⟩ : Fin K).rev = ⟨K - 1, hidx⟩ := by
        ext
        simp [Fin.rev]
      have hlhs :
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < Fintype.card (Fin 1)),
              hS.eigenvaluesAsc hn j = minSingularValue B ^ 2 := by
        have hfilt :
            Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < Fintype.card (Fin 1)) =
              {⟨0, hK⟩} := by
          ext j
          simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton, hS.eigenvaluesAsc_def, hrev,
          ← LinearMap.sq_singularValues_of_lt (T := T) hn hidx, minSingularValue_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hK h]
      have hrhs :
          ∑ i : Fin 1, ⟪S (e i), e i⟫_ℝ = ‖u‖⁻¹ ^ 2 * ‖T u‖ ^ 2 := by
        rw [Fin.sum_univ_one]
        dsimp only [S, e, LinearMap.comp_apply]
        rw [LinearMap.adjoint_inner_left, map_smul, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      rw [hlhs, hrhs] at hky
      have hmul := mul_le_mul_of_nonneg_right hky (sq_nonneg ‖u‖)
      have hcancel : ‖u‖⁻¹ ^ 2 * ‖T u‖ ^ 2 * ‖u‖ ^ 2 = ‖T u‖ ^ 2 := by
        calc ‖u‖⁻¹ ^ 2 * ‖T u‖ ^ 2 * ‖u‖ ^ 2
            = (‖u‖⁻¹ * ‖u‖) ^ 2 * ‖T u‖ ^ 2 := by ring
          _ = ‖T u‖ ^ 2 := by rw [inv_mul_cancel₀ hunorm.ne', one_pow, one_mul]
      rw [hcancel] at hmul
      simpa only [T, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hmul
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
    subst hK0
    have hx0 : x = 0 := funext fun i ↦ Fin.elim0 i
    simp [hx0, minSingularValue_def]

/-- Worst-direction full-state estimation risk
`r_{full,β}(S) = √(β / (σ_{min}(B)^2 + β))`. -/
noncomputable def fullStateRisk (B : Matrix m (Fin K) ℝ) (β : ℝ) : ℝ :=
  Real.sqrt (β / (minSingularValue B ^ 2 + β))

/-- Definitional expansion of `fullStateRisk`. -/
theorem fullStateRisk_def (B : Matrix m (Fin K) ℝ) (β : ℝ) :
    fullStateRisk B β = Real.sqrt (β / (minSingularValue B ^ 2 + β)) := rfl

/-- **Proposition 2.4**: for every `β > 0` and every nonzero target
`g : Fin K → ℝ`, `r_β(S; g) ≤ r_{full,β}(S)`. -/
theorem normTargetRisk_le_fullStateRisk (B : Matrix m (Fin K) ℝ) {β : ℝ} (hβ : 0 < β)
    {g : Fin K → ℝ} (hg : g ≠ 0) :
    normTargetRisk B β g ≤ fullStateRisk B β := by
  rw [normTargetRisk_def, fullStateRisk_def]
  apply Real.sqrt_le_sqrt
  set M₂ : Matrix (Fin K) (Fin K) ℝ := Bᵀ * B + β • 1
  have hM₂_pos : M₂.PosDef := posDef_transpose_mul_add_smul_one B hβ
  let _ : Invertible M₂ := hM₂_pos.isUnit.invertible
  set y : Fin K → ℝ := M₂⁻¹.mulVec g
  have hMy : M₂.mulVec y = g := by
    rw [show y = M₂⁻¹.mulVec g from rfl, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
  have hquad_ge :
      (minSingularValue B ^ 2 + β) * ‖WithLp.toLp 2 y‖ ^ 2 ≤ g ⬝ᵥ y := by
    have hdot : y ⬝ᵥ M₂.mulVec y =
        ‖WithLp.toLp 2 (B.mulVec y)‖ ^ 2 + β * ‖WithLp.toLp 2 y‖ ^ 2 := by
      rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct,
        show M₂.mulVec y = (Bᵀ * B).mulVec y + (β • (1 : Matrix (Fin K) (Fin K) ℝ)).mulVec y from
          Matrix.add_mulVec _ _ _,
        dotProduct_add, mulVec_dotProduct_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hMy, dotProduct_comm] at hdot
    have hsv := minSingularValue_sq_mul_norm_sq_le B y
    linarith
  have hcs : g ⬝ᵥ y ≤ ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 y‖ := by
    have hinner : ⟪WithLp.toLp 2 g, WithLp.toLp 2 y⟫_ℝ = g ⬝ᵥ y := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← hinner]
    exact real_inner_le_norm _ _
  have hden_pos : 0 < minSingularValue B ^ 2 + β := by positivity
  have hg_pos : 0 < ‖WithLp.toLp 2 g‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hg
    funext i
    exact congrFun (congrArg WithLp.ofLp h0) i
  have hynorm_le : (minSingularValue B ^ 2 + β) * ‖WithLp.toLp 2 y‖ ≤ ‖WithLp.toLp 2 g‖ := by
    by_cases hy0 : ‖WithLp.toLp 2 y‖ = 0
    · simp [hy0, hg_pos.le]
    · have hypos : 0 < ‖WithLp.toLp 2 y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      nlinarith
  have hgy_bound : (minSingularValue B ^ 2 + β) * (g ⬝ᵥ y) ≤ ‖WithLp.toLp 2 g‖ ^ 2 := by
    calc (minSingularValue B ^ 2 + β) * (g ⬝ᵥ y)
        ≤ (minSingularValue B ^ 2 + β) * (‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 y‖) :=
          mul_le_mul_of_nonneg_left hcs hden_pos.le
      _ = ‖WithLp.toLp 2 g‖ * ((minSingularValue B ^ 2 + β) * ‖WithLp.toLp 2 y‖) := by ring
      _ ≤ ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 g‖ :=
          mul_le_mul_of_nonneg_left hynorm_le hg_pos.le
      _ = ‖WithLp.toLp 2 g‖ ^ 2 := by ring
  rw [regTargetRiskVal_eq B hβ g, div_le_div_iff₀ (sq_pos_of_pos hg_pos) hden_pos]
  calc β * (g ⬝ᵥ y) * (minSingularValue B ^ 2 + β)
      = β * ((minSingularValue B ^ 2 + β) * (g ⬝ᵥ y)) := by ring
    _ ≤ β * ‖WithLp.toLp 2 g‖ ^ 2 := mul_le_mul_of_nonneg_left hgy_bound hβ.le

end FullStateComparison

/-! ### 5. Effective Target Dimension and Row-Augmentation Monotonicity -/

section EffectiveDimAndMonotonicity

/-- Effective target dimension
`d_{eff}(δ) = min { |J| : ∑_{ℓ ∈ J} g(ℓ)^2 ≥ (1 - δ^2) ‖g‖_2^2 }`. -/
noncomputable def effectiveTargetDim {K : ℕ} (g : Fin K → ℝ) (δ : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ J : Finset (Fin K), J.card = k ∧
    (1 - δ ^ 2) * ‖WithLp.toLp 2 g‖ ^ 2 ≤ ∑ ℓ ∈ J, (g ℓ) ^ 2}

/-- Definitional expansion of `effectiveTargetDim`. -/
theorem effectiveTargetDim_def {K : ℕ} (g : Fin K → ℝ) (δ : ℝ) :
    effectiveTargetDim g δ =
      sInf {k : ℕ | ∃ J : Finset (Fin K), J.card = k ∧
        (1 - δ ^ 2) * ‖WithLp.toLp 2 g‖ ^ 2 ≤ ∑ ℓ ∈ J, (g ℓ) ^ 2} := rfl

private lemma effectiveTargetDim_mem_self {K : ℕ} (g : Fin K → ℝ) (δ : ℝ) :
    K ∈ {k : ℕ | ∃ J : Finset (Fin K), J.card = k ∧
      (1 - δ ^ 2) * ‖WithLp.toLp 2 g‖ ^ 2 ≤ ∑ ℓ ∈ J, (g ℓ) ^ 2} := by
  refine ⟨Finset.univ, Finset.card_fin K, ?_⟩
  have hsum : ∑ ℓ : Fin K, (g ℓ) ^ 2 = ‖WithLp.toLp 2 g‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [hsum]
  nlinarith [sq_nonneg δ, sq_nonneg ‖WithLp.toLp 2 g‖]

/-- The effective target dimension never exceeds the retained spectral bandwidth `K`. -/
theorem effectiveTargetDim_le {K : ℕ} (g : Fin K → ℝ) (δ : ℝ) :
    effectiveTargetDim g δ ≤ K :=
  Nat.sInf_le (effectiveTargetDim_mem_self g δ)

/-- Larger tolerance `δ` yields a smaller or equal effective target dimension. -/
theorem effectiveTargetDim_antitone {K : ℕ} (g : Fin K → ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδ : δ₁ ≤ δ₂) :
    effectiveTargetDim g δ₂ ≤ effectiveTargetDim g δ₁ := by
  rw [effectiveTargetDim_def, effectiveTargetDim_def]
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨K, effectiveTargetDim_mem_self g δ₁⟩ ?_
  rintro k ⟨J, hcard, hsum⟩
  refine ⟨J, hcard, le_trans ?_ hsum⟩
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hδ₁, abs_of_nonneg (hδ₁.trans hδ)]
    exact hδ)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hsq 1) (sq_nonneg _)

private lemma fromRows_transpose_mul_self {m p : Type*} [Fintype m] [Fintype p] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) (E : Matrix p (Fin K) ℝ) :
    (Matrix.fromRows B E)ᵀ * Matrix.fromRows B E = Bᵀ * B + Eᵀ * E := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

/-- Augmenting `B` with additional measurement rows `E` cannot decrease `minSingularValue`. -/
theorem minSingularValue_le_fromRows {m p : Type*} [Fintype m] [Fintype p] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) (E : Matrix p (Fin K) ℝ) :
    minSingularValue B ≤ minSingularValue (Matrix.fromRows B E) := by
  by_cases hK : 0 < K
  · let B' := Matrix.fromRows B E
    let T' := B'.toEuclideanLin
    let S' := LinearMap.adjoint T' ∘ₗ T'
    have hidx : K - 1 < K := Nat.sub_lt hK zero_lt_one
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
    have heig : Module.End.HasEigenvalue S' (minSingularValue B' ^ 2) := by
      rw [minSingularValue_def, ite_eq_left_iff.mpr fun h ↦ absurd hK h]
      exact T'.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := K - 1)
        (by rw [hn]; exact hidx)
    obtain ⟨u, hu_mem, hu0⟩ := heig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hu_mem
    let x : Fin K → ℝ := u.ofLp
    have hT'u : ‖T' u‖ ^ 2 = minSingularValue B' ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
      have h1 : ‖T' u‖ ^ 2 = ⟪S' u, u⟫_ℝ := by
        dsimp only [S', LinearMap.comp_apply]
        rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [h1, hu_mem, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm_le : ‖WithLp.toLp 2 (B.mulVec x)‖ ^ 2 ≤ ‖WithLp.toLp 2 (B'.mulVec x)‖ ^ 2 := by
      rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, mulVec_dotProduct_mulVec,
        mulVec_dotProduct_mulVec, fromRows_transpose_mul_self B E, Matrix.add_mulVec,
        dotProduct_add]
      have hE : 0 ≤ x ⬝ᵥ (Eᵀ * E).mulVec x := by
        have hpsd : (Eᵀ * E).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Matrix.posSemidef_conjTranspose_mul_self E
        simpa using hpsd.dotProduct_mulVec_nonneg x
      linarith
    have hlow := minSingularValue_sq_mul_norm_sq_le B x
    have hx_pos : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hsq_le : minSingularValue B ^ 2 ≤ minSingularValue B' ^ 2 := by
      have hT'_eq : ‖T' u‖ ^ 2 = ‖WithLp.toLp 2 (B'.mulVec x)‖ ^ 2 := rfl
      nlinarith
    nlinarith [minSingularValue_nonneg B, minSingularValue_nonneg B']
  · simp [minSingularValue_def, hK]

/-- Row-augmentation monotonicity of normalized target risk (Proposition 2.5):
augmenting `B` with extra rows `E` cannot increase `normTargetRisk`. -/
theorem normTargetRisk_fromRows_le {m p : Type*} [Fintype m] [Fintype p] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) (E : Matrix p (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) (g : Fin K → ℝ) :
    normTargetRisk (Matrix.fromRows B E) β g ≤ normTargetRisk B β g := by
  rw [normTargetRisk_def, normTargetRisk_def]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [regTargetRiskVal_eq (Matrix.fromRows B E) hβ g, regTargetRiskVal_eq B hβ g]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  set M := Bᵀ * B + β • (1 : Matrix (Fin K) (Fin K) ℝ)
  set M' := (Matrix.fromRows B E)ᵀ * Matrix.fromRows B E + β • (1 : Matrix (Fin K) (Fin K) ℝ)
  have hM : M.PosDef := posDef_transpose_mul_add_smul_one B hβ
  have hle : M ≤ M' := by
    rw [Matrix.le_iff]
    have hdiff : M' - M = Eᵀ * E := by
      simp only [M, M', fromRows_transpose_mul_self]
      abel
    rw [hdiff, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  have hinv : M'⁻¹ ≤ M⁻¹ := hM.inv_le_inv hle
  have hquad : 0 ≤ g ⬝ᵥ (M⁻¹ - M'⁻¹).mulVec g := by
    simpa using (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg g
  rw [Matrix.sub_mulVec, dotProduct_sub] at hquad
  linarith

/-- Row-augmentation monotonicity of worst-direction full-state risk (Proposition 2.5):
augmenting `B` with extra rows `E` cannot increase `fullStateRisk`. -/
theorem fullStateRisk_fromRows_le {m p : Type*} [Fintype m] [Fintype p] {K : ℕ}
    (B : Matrix m (Fin K) ℝ) (E : Matrix p (Fin K) ℝ) {β : ℝ} (hβ : 0 < β) :
    fullStateRisk (Matrix.fromRows B E) β ≤ fullStateRisk B β := by
  rw [fullStateRisk_def, fullStateRisk_def]
  apply Real.sqrt_le_sqrt
  have hsv := minSingularValue_le_fromRows B E
  have hsq : minSingularValue B ^ 2 ≤ minSingularValue (Matrix.fromRows B E) ^ 2 := by
    nlinarith [minSingularValue_nonneg B, minSingularValue_nonneg (Matrix.fromRows B E)]
  exact div_le_div_of_nonneg_left hβ.le (by positivity) (by linarith)

end EffectiveDimAndMonotonicity

end Papers.arxiv_2609_37247

end
