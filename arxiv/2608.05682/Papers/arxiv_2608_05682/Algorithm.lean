module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.ConstraintQualification
public import Papers.arxiv_2608_05682.EigengapCurvature
public import Papers.arxiv_2608_05682.Models

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Damped Subspace Splitting Algorithm (DASSP)

Formalization in Lean 4 under standard Lean axioms of the damped augmented Lagrangian, spectral
$X$-subproblem, projected-gradient $Y$-update, damped dual ascent, single-loop DASSP iteration,
and practical stepsize and stopping criteria from `arXiv:2608.05682`.

## Main declarations

- **Damped augmented Lagrangian & residual**: `alignmentResidual`, `dampedAugLagrangian`,
  `dampedAugLagrangian_zero_damping`, `dampedAugLagrangian_mul_orthogonal`,
  `dampedAugLagrangian_sub_dual`.
- **$X$-subproblem**: `spectralTargetMatrix`, `dampedAugLagrangian_sub_x`,
  `isMinOn_dampedAugLagrangian_iff_isRayleighStiefelMax`, `exists_isMinOn_dampedAugLagrangian_x`,
  `orthonormalComplProjMat_mul_xStep_residual_eq_zero`, `dampedAugLagrangian_xStep_sub_le`.
- **$Y$-subproblem, dual step & DASSP**: `augLagrangianGradY`, `projectedGrad`, `yStep`,
  `dualStep`, `IsDASSPSequence`, `exists_isDASSPSequence`, `IsArmijoStep`,
  `uncappedABBStepsize`, `clippedABBStepsize`, `dampedMultiplierVec`, `IsDASSPStopping`,
  `exists_nontrivial_dassp_witness`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`): `\label{eqn:augmented Lagrangian}`,
`\label{eqn:X subproblem}`, `\label{eqn:tmp matrix}`, `\label{eqn:Y subproblem}`,
`\label{eqn:Y update}`, `\label{eqn:projection linear system}`, `\label{eqn:damped dual update}`,
`\label{algn:DP-SSA}`, `\label{eqn:subspace alignment violation}`,
`\label{lemma:decrease in X step}`, `\label{eqn:projected gradient}`,
`\label{eqn:primal residual in dual}`, `\label{sec:numerical experiments}`,
`\label{subsec:default settings}`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2608_05682

/-! ### 1. Damped Augmented Lagrangian and Subspace Alignment Residual -/

section AugmentedLagrangian

variable {n p : ℕ}

/-- Subspace alignment residual $R(X, Y) = Y - X X^\top \in \mathbb{S}^n$. -/
def alignmentResidual (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) := Y - symmProjector X

/-- Definitional expansion of `alignmentResidual`. -/
theorem alignmentResidual_def (X : Matrix (Fin n) (Fin p) ℝ) :
    alignmentResidual X = fun Y ↦ Y - symmProjector X := rfl

/-- Evaluation formula for `alignmentResidual`. -/
@[simp, grind =] theorem alignmentResidual_apply (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix.SymmFrobenius (Fin n)) : alignmentResidual X Y = Y - symmProjector X := rfl

/-- Orthogonal right-rotation invariance of `alignmentResidual`. -/
theorem alignmentResidual_mul_orthogonal (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix.SymmFrobenius (Fin n)) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    alignmentResidual (X * Q) Y = alignmentResidual X Y := by
  simp [alignmentResidual_apply, symmProjector_mul_orthogonal X hQ]

/-- Damped augmented Lagrangian
$\mathcal{L}_{\beta, \delta}(X, Y, \Lambda) = f(Y) +
\langle (1 - \delta)\Lambda, Y - X X^\top \rangle +
\frac{\beta}{2} \|Y - X X^\top\|_{\mathrm{F}}^2$. -/
def dampedAugLagrangian (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  f Y + inner ℝ ((1 - δ) • Λ) (Y - symmProjector X) + (β / 2) * ‖Y - symmProjector X‖ ^ 2

/-- Definitional expansion of `dampedAugLagrangian`. -/
theorem dampedAugLagrangian_def (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    dampedAugLagrangian f β δ X Y Λ = f Y + inner ℝ ((1 - δ) • Λ) (Y - symmProjector X) +
      (β / 2) * ‖Y - symmProjector X‖ ^ 2 := rfl

/-- Evaluation formula for `dampedAugLagrangian`. -/
@[simp, grind =] theorem dampedAugLagrangian_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (β δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    dampedAugLagrangian f β δ X Y Λ = f Y + inner ℝ ((1 - δ) • Λ) (Y - symmProjector X) +
      (β / 2) * ‖Y - symmProjector X‖ ^ 2 := rfl

/-- When $\delta = 0$, `dampedAugLagrangian` reduces to the standard augmented Lagrangian. -/
theorem dampedAugLagrangian_zero_damping (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    dampedAugLagrangian f β 0 X Y Λ =
      f Y + inner ℝ Λ (Y - symmProjector X) + (β / 2) * ‖Y - symmProjector X‖ ^ 2 := by
  simp [dampedAugLagrangian_apply]

/-- Orthogonal right-rotation invariance of `dampedAugLagrangian`. -/
theorem dampedAugLagrangian_mul_orthogonal (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n))
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    dampedAugLagrangian f β δ (X * Q) Y Λ = dampedAugLagrangian f β δ X Y Λ := by
  simp [dampedAugLagrangian_apply, symmProjector_mul_orthogonal X hQ]

/-- Difference of `dampedAugLagrangian` across a dual variable update. -/
theorem dampedAugLagrangian_sub_dual (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ₁ Λ₂ : Matrix.SymmFrobenius (Fin n)) :
    dampedAugLagrangian f β δ X Y Λ₁ - dampedAugLagrangian f β δ X Y Λ₂ =
      (1 - δ) * inner ℝ (Λ₁ - Λ₂) (alignmentResidual X Y) := by
  simp only [dampedAugLagrangian_apply, alignmentResidual_apply, real_inner_smul_left]
  rw [inner_sub_left]; ring

end AugmentedLagrangian

/-! ### 2. Spectral Target Matrix and X-Subproblem -/

section XSubproblem

variable {n p : ℕ}

/-- Spectral target matrix $A = Y + \frac{1 - \delta}{\beta} \Lambda \in \mathbb{S}^n$. -/
def spectralTargetMatrix (β δ : ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) := Y + ((1 - δ) / β) • Λ

/-- Definitional expansion of `spectralTargetMatrix`. -/
theorem spectralTargetMatrix_def (β δ : ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    spectralTargetMatrix β δ Y Λ = Y + ((1 - δ) / β) • Λ := rfl

/-- Evaluation formula for `spectralTargetMatrix`. -/
@[simp, grind =] theorem spectralTargetMatrix_apply (β δ : ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    spectralTargetMatrix β δ Y Λ = Y + ((1 - δ) / β) • Λ := rfl

/-- Exact reduction of `dampedAugLagrangian` differences on `stiefelMatrixSet (Fin n) (Fin p)`
to `-β * ((X₁ᵀ * A * X₁).trace - (X₂ᵀ * A * X₂).trace)` when `β ≠ 0`. -/
theorem dampedAugLagrangian_sub_x (f : Matrix.SymmFrobenius (Fin n) → ℝ) {β : ℝ} (hβ : β ≠ 0)
    (δ : ℝ) {X₁ X₂ : Matrix (Fin n) (Fin p) ℝ}
    (hX₁ : X₁ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (hX₂ : X₂ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    dampedAugLagrangian f β δ X₁ Y Λ - dampedAugLagrangian f β δ X₂ Y Λ =
      -β * ((X₁ᵀ * (spectralTargetMatrix β δ Y Λ).toMatrix * X₁).trace -
        (X₂ᵀ * (spectralTargetMatrix β δ Y Λ).toMatrix * X₂).trace) := by
  have hexp : ∀ {U : Matrix (Fin n) (Fin p) ℝ}, U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) →
      dampedAugLagrangian f β δ U Y Λ = f Y + inner ℝ ((1 - δ) • Λ) Y + (β / 2) * ‖Y‖ ^ 2 +
        (β / 2) * (p : ℝ) - β * (Uᵀ * (spectralTargetMatrix β δ Y Λ).toMatrix * U).trace := by
    intro U hU
    rw [dampedAugLagrangian_apply, inner_sub_right, norm_sub_sq_real,
      norm_sq_symmProjector_of_mem_stiefel hU, real_inner_smul_left, real_inner_smul_left,
      show (Uᵀ * (spectralTargetMatrix β δ Y Λ).toMatrix * U).trace =
          inner ℝ (spectralTargetMatrix β δ Y Λ) (symmProjector U) from
        (inner_symmProjector _ U).symm,
      spectralTargetMatrix_apply, inner_add_left, real_inner_smul_left]
    field_simp [hβ]; ring
  rw [hexp hX₁, hexp hX₂]; ring

/-- Equivalence between the $X$-subproblem of `dampedAugLagrangian` (`0 < β`) and
`Matrix.IsRayleighStiefelMax`. -/
theorem isMinOn_dampedAugLagrangian_iff_isRayleighStiefelMax
    (f : Matrix.SymmFrobenius (Fin n) → ℝ) {β : ℝ} (hβ : 0 < β) (δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    (X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
        IsMinOn (fun U ↦ dampedAugLagrangian f β δ U Y Λ)
          (Matrix.stiefelMatrixSet (Fin n) (Fin p)) X) ↔
      Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ Y Λ).toMatrix X := by
  rw [Matrix.isRayleighStiefelMax_iff]
  refine and_congr_right fun hX ↦ ⟨fun hmin U hU ↦ ?_, fun hmax U hU ↦ ?_⟩
  · have hsub := dampedAugLagrangian_sub_x f hβ.ne' δ hX hU Y Λ
    have hle : dampedAugLagrangian f β δ X Y Λ - dampedAugLagrangian f β δ U Y Λ ≤ 0 :=
      sub_nonpos.mpr (hmin hU)
    rw [hsub] at hle
    exact sub_nonneg.mp (nonneg_of_mul_nonpos_right hle (neg_lt_zero.mpr hβ))
  · have hsub := dampedAugLagrangian_sub_x f hβ.ne' δ hX hU Y Λ
    have hneg : -β * ((Xᵀ * (spectralTargetMatrix β δ Y Λ).toMatrix * X).trace -
        (Uᵀ * (spectralTargetMatrix β δ Y Λ).toMatrix * U).trace) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (hmax hU))
    exact sub_nonpos.mp (hsub.symm ▸ hneg)

/-- Existence of a global minimizer for the $X$-subproblem whenever `p ≤ n` and `0 < β`. -/
theorem exists_isMinOn_dampedAugLagrangian_x (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (δ : ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) (hpn : p ≤ n) :
    ∃ X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p),
      IsMinOn (fun U ↦ dampedAugLagrangian f β δ U Y Λ)
        (Matrix.stiefelMatrixSet (Fin n) (Fin p)) X := by
  obtain ⟨X, hX⟩ := Matrix.exists_isRayleighStiefelMax_of_card_le (n := Fin n) (p := Fin p)
    (by simp [hpn]) (spectralTargetMatrix β δ Y Λ).toMatrix
  exact ⟨X, hX.mem_stiefelMatrixSet,
    ((isMinOn_dampedAugLagrangian_iff_isRayleighStiefelMax f hβ δ X Y Λ).mpr hX).2⟩

/-- First-order Riemannian optimality for a maximizer of `spectralTargetMatrix`:
`(I_n - X Xᵀ) A X = 0`. -/
theorem orthonormalComplProjMat_mul_spectralTargetMatrix_mul_eq_zero (β δ : ℝ)
    {Y Λ : Matrix.SymmFrobenius (Fin n)} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ Y Λ).toMatrix X) :
    Matrix.orthonormalComplProjMat X * (spectralTargetMatrix β δ Y Λ).toMatrix * X = 0 :=
  Matrix.orthonormalComplProjMat_mul_mul_eq_zero_of_isRayleighStiefelMax
    (spectralTargetMatrix β δ Y Λ).isSymm_toMatrix hX

/-- First-order optimality identity used in the convergence proof:
`(I_n - X Xᵀ) (β (Y - X Xᵀ) + (1 - δ) Λ) X = 0`. -/
theorem orthonormalComplProjMat_mul_xStep_residual_eq_zero {β : ℝ} (hβ : β ≠ 0) (δ : ℝ)
    {Y Λ : Matrix.SymmFrobenius (Fin n)} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ Y Λ).toMatrix X) :
    Matrix.orthonormalComplProjMat X *
        (β • (Y - symmProjector X) + (1 - δ) • Λ).toMatrix * X = 0 := by
  have h1 := orthonormalComplProjMat_mul_spectralTargetMatrix_mul_eq_zero β δ hX
  have hmat : (β • (Y - symmProjector X) + (1 - δ) • Λ).toMatrix =
      β • (spectralTargetMatrix β δ Y Λ).toMatrix - β • (symmProjector X).toMatrix := by
    have hs : β • (Y - symmProjector X) + (1 - δ) • Λ =
        β • spectralTargetMatrix β δ Y Λ - β • symmProjector X := by
      rw [spectralTargetMatrix_apply, smul_add, smul_smul, mul_div_cancel₀ _ hβ, smul_sub]
      abel
    rw [hs, map_sub, map_smul, map_smul]
  rw [hmat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, h1, smul_zero, zero_sub, toMatrix_symmProjector,
    ← Matrix.orthonormalProjMat_def,
    Matrix.orthonormalComplProjMat_mul_proj hX.mem_stiefelMatrixSet, Matrix.zero_mul, smul_zero,
    neg_zero]

/-- Descent of `dampedAugLagrangian` on the $X$-update under an eigengap lower bound
(both spectral-norm and Frobenius forms) when `0 < β`. -/
theorem dampedAugLagrangian_xStep_sub_le (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (δ : ℝ) {X' X : Matrix (Fin n) (Fin p) ℝ}
    (Y Λ : Matrix.SymmFrobenius (Fin n))
    (hX' : Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ Y Λ).toMatrix X')
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : γ ≤ eigengap p (spectralTargetMatrix β δ Y Λ)) :
    dampedAugLagrangian f β δ X' Y Λ - dampedAugLagrangian f β δ X Y Λ ≤
      -(β * γ) * Matrix.spectralNorm (symmProjector X' - symmProjector X).toMatrix ^ 2 ∧
    dampedAugLagrangian f β δ X' Y Λ - dampedAugLagrangian f β δ X Y Λ ≤
      -(β * γ / (n : ℝ)) * ‖symmProjector X' - symmProjector X‖ ^ 2 := by
  rw [dampedAugLagrangian_sub_x f hβ.ne' δ hX'.mem_stiefelMatrixSet hX Y Λ]
  have h1 := spectralNorm_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax
    (spectralTargetMatrix β δ Y Λ) hX' hX hγ hgap
  have h2 := div_card_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax
    (spectralTargetMatrix β δ Y Λ) hX' hX hγ hgap
  have hm1 := mul_le_mul_of_nonneg_left h1 hβ.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hβ.le
  constructor
  · linarith
  · have heq : β * (γ / (n : ℝ) * ‖symmProjector X' - symmProjector X‖ ^ 2) =
        (β * γ / (n : ℝ)) * ‖symmProjector X' - symmProjector X‖ ^ 2 := by ring
    linarith [heq]

end XSubproblem

/-! ### 3. Y-Subproblem Gradient, Projected Gradient, and Damped Dual Update -/

section YSubproblemAndDual

variable {n p m : ℕ}

/-- Ambient Frobenius gradient of `dampedAugLagrangian` with respect to `Y`:
`∇_Y L_{β,δ}(X, Y, Λ) = ∇f(Y) + (1 - δ) Λ + β (Y - X Xᵀ)`. -/
def augLagrangianGradY (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) :=
  gradient f Y + (1 - δ) • Λ + β • (Y - symmProjector X)

/-- Definitional expansion of `augLagrangianGradY`. -/
theorem augLagrangianGradY_def (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    augLagrangianGradY f β δ X Y Λ =
      gradient f Y + (1 - δ) • Λ + β • (Y - symmProjector X) := rfl

/-- Evaluation formula for `augLagrangianGradY`. -/
@[simp, grind =] theorem augLagrangianGradY_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    augLagrangianGradY f β δ X Y Λ =
      gradient f Y + (1 - δ) • Λ + β • (Y - symmProjector X) := rfl

/-- Orthogonal right-rotation invariance of `augLagrangianGradY`. -/
theorem augLagrangianGradY_mul_orthogonal (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n))
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    augLagrangianGradY f β δ (X * Q) Y Λ = augLagrangianGradY f β δ X Y Λ := by
  simp [augLagrangianGradY_apply, symmProjector_mul_orthogonal X hQ]

/-- Exact Fréchet gradient of `Z ↦ dampedAugLagrangian f β δ X Z Λ` at `Y`. -/
theorem hasGradientAt_dampedAugLagrangian_y {f : Matrix.SymmFrobenius (Fin n) → ℝ} (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {Y Λ : Matrix.SymmFrobenius (Fin n)}
    (hf : DifferentiableAt ℝ f Y) :
    HasGradientAt (fun Z ↦ dampedAugLagrangian f β δ X Z Λ)
      (augLagrangianGradY f β δ X Y Λ) Y := by
  let toD := InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n))
  have h1 : HasFDerivAt (fun Z ↦ inner ℝ ((1 - δ) • Λ) (Z - symmProjector X))
      (toD ((1 - δ) • Λ)) Y := by
    have heq : (fun Z ↦ inner ℝ ((1 - δ) • Λ) (Z - symmProjector X)) =
        fun Z ↦ toD ((1 - δ) • Λ) Z - inner ℝ ((1 - δ) • Λ) (symmProjector X) := by
      ext Z; simp [toD, inner_sub_right, real_inner_smul_left]
    rw [heq]
    exact (toD ((1 - δ) • Λ)).hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (fun Z ↦ (β / 2) * ‖Z - symmProjector X‖ ^ 2)
      (toD (β • (Y - symmProjector X))) Y := by
    rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    rcases (eq_or_ne β 0) with rfl | hβ
    · simp only [zero_div, zero_mul, zero_smul, map_zero, zero_apply, sub_self, norm_zero]
      exact Eventually.of_forall fun _ ↦ mul_nonneg hc.le (norm_nonneg _)
    · have hrad : 0 < c / |β / 2| := div_pos hc (abs_pos.mpr (div_ne_zero hβ two_ne_zero))
      filter_upwards [Metric.ball_mem_nhds Y hrad] with Z hZ
      have hdist : ‖Z - Y‖ < c / |β / 2| := by simpa [Metric.mem_ball, dist_eq_norm] using hZ
      have hexp : ‖Z - symmProjector X‖ ^ 2 - ‖Y - symmProjector X‖ ^ 2 -
          2 * inner ℝ (Y - symmProjector X) (Z - Y) = ‖Z - Y‖ ^ 2 := by
        rw [show Z - symmProjector X = (Y - symmProjector X) + (Z - Y) by abel,
          norm_add_sq_real]; ring
      have hdiff : (β / 2) * ‖Z - symmProjector X‖ ^ 2 - (β / 2) * ‖Y - symmProjector X‖ ^ 2 -
          toD (β • (Y - symmProjector X)) (Z - Y) = (β / 2) * ‖Z - Y‖ ^ 2 := by
        simp only [toD, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
        linarith [congrArg ((β / 2) * ·) hexp]
      rw [hdiff, norm_mul, Real.norm_eq_abs, norm_pow, sq, norm_norm, ← mul_assoc,
        mul_comm |β / 2| ‖Z - Y‖]
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (abs_pos.mpr (div_ne_zero hβ two_ne_zero))).mp hdist.le) (norm_nonneg _)
  have hs := (hf.hasGradientAt.hasFDerivAt.add h1).add h2
  rw [show toD (gradient f Y) + toD ((1 - δ) • Λ) + toD (β • (Y - symmProjector X)) =
      toD (augLagrangianGradY f β δ X Y Λ) from ContinuousLinearMap.ext fun D ↦ by simp [toD]] at hs
  exact hasGradientAt_iff_hasFDerivAt.mpr hs

/-- Gradient formula for `Z ↦ dampedAugLagrangian f β δ X Z Λ` at `Y`. -/
theorem gradient_dampedAugLagrangian_y {f : Matrix.SymmFrobenius (Fin n) → ℝ} (β δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {Y Λ : Matrix.SymmFrobenius (Fin n)}
    (hf : DifferentiableAt ℝ f Y) :
    gradient (fun Z ↦ dampedAugLagrangian f β δ X Z Λ) Y = augLagrangianGradY f β δ X Y Λ :=
  (hasGradientAt_dampedAugLagrangian_y β δ X hf).gradient

/-- Global `(β + L)`-smoothness of `Z ↦ dampedAugLagrangian f β δ X Z Λ` when `0 ≤ β` and
`f` has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_dampedAugLagrangian_y {f : Matrix.SymmFrobenius (Fin n) → ℝ} {L β : ℝ}
    (hβ : 0 ≤ β) (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Λ : Matrix.SymmFrobenius (Fin n))
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    TauCeti.HasLipschitzGrad (β + L) (fun Z ↦ dampedAugLagrangian f β δ X Z Λ)
      (fun Z ↦ augLagrangianGradY f β δ X Z Λ) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨add_nonneg hβ hf.nonneg, fun Y ↦ ?_, fun Y₁ Y₂ ↦ ?_⟩
  · have hg := (hasGradientAt_dampedAugLagrangian_y (Λ := Λ) β δ X
      (hf.hasFDerivAt Y).differentiableAt).hasFDerivAt
    convert hg using 1; ext D
    simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  · have hsub : augLagrangianGradY f β δ X Y₁ Λ - augLagrangianGradY f β δ X Y₂ Λ =
        β • (Y₁ - Y₂) + (gradient f Y₁ - gradient f Y₂) := by
      simp only [augLagrangianGradY_apply, smul_sub]; abel
    rw [hsub]
    calc ‖β • (Y₁ - Y₂) + (gradient f Y₁ - gradient f Y₂)‖
        ≤ ‖β • (Y₁ - Y₂)‖ + ‖gradient f Y₁ - gradient f Y₂‖ := norm_add_le _ _
      _ ≤ (β + L) * ‖Y₁ - Y₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβ]; linarith [hf.lipschitz Y₁ Y₂]

/-- Projected gradient $G = \Pi_{\mathcal{T}}(\nabla_Y \mathcal{L}_{\beta,\delta})$ in the
$Y$-update of the DASSP method. -/
def projectedGrad (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  projConstraintTangent W (augLagrangianGradY f β δ X_next Y Λ)

/-- Definitional expansion of `projectedGrad`. -/
theorem projectedGrad_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) : projectedGrad f W β δ X_next Y Λ =
      projConstraintTangent W (augLagrangianGradY f β δ X_next Y Λ) := rfl

/-- Evaluation formula for `projectedGrad`. -/
@[simp, grind =] theorem projectedGrad_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) : projectedGrad f W β δ X_next Y Λ =
      projConstraintTangent W (augLagrangianGradY f β δ X_next Y Λ) := rfl

/-- `projectedGrad` belongs to `constraintTangentSubspace W`. -/
theorem projectedGrad_mem_constraintTangentSubspace (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    projectedGrad f W β δ X_next Y Λ ∈ constraintTangentSubspace W :=
  projConstraintTangent_mem W _

/-- Orthogonality identity `⟪∇_Y L, G⟫ = ‖G‖²` for the projected gradient `G`. -/
theorem inner_augLagrangianGradY_projectedGrad (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (augLagrangianGradY f β δ X_next Y Λ) (projectedGrad f W β δ X_next Y Λ) =
      ‖projectedGrad f W β δ X_next Y Λ‖ ^ 2 := by
  let g := augLagrangianGradY f β δ X_next Y Λ; let G := projectedGrad f W β δ X_next Y Λ
  have hN : g - G ∈ (constraintTangentSubspace W)ᗮ :=
    orthogonal_constraintTangentSubspace_eq W ▸ sub_projConstraintTangent_mem_normal W g
  have horth : inner ℝ (g - G) G = 0 := (real_inner_comm _ _).trans
    (hN G (projectedGrad_mem_constraintTangentSubspace f W β δ X_next Y Λ))
  change inner ℝ g G = ‖G‖ ^ 2
  rw [show g = (g - G) + G by abel, inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]

/-- Existence and uniqueness of the normal correction `N ∈ constraintNormalSubspace W`
such that `∇_Y L + N = projectedGrad`. -/
theorem existsUnique_normal_add_eq_projectedGrad (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) : ∃! N : Matrix.SymmFrobenius (Fin n),
      N ∈ constraintNormalSubspace W ∧
      augLagrangianGradY f β δ X_next Y Λ + N = projectedGrad f W β δ X_next Y Λ := by
  refine ⟨projectedGrad f W β δ X_next Y Λ - augLagrangianGradY f β δ X_next Y Λ,
    ⟨?_, by abel⟩, fun N ⟨_, hN⟩ ↦ by rw [← hN]; abel⟩
  rw [← neg_sub (augLagrangianGradY f β δ X_next Y Λ)]
  exact (constraintNormalSubspace W).neg_mem (sub_projConstraintTangent_mem_normal W _)

/-- Closed-form multiplier decomposition of `projectedGrad` when `W` is linearly independent. -/
theorem projectedGrad_eq_add_sum_projMultiplierVec (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} (hW : LinearIndependent ℝ W) (β δ : ℝ)
    (X_next : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    projectedGrad f W β δ X_next Y Λ = augLagrangianGradY f β δ X_next Y Λ +
      ∑ j, projMultiplierVec W (augLagrangianGradY f β δ X_next Y Λ) j • W j :=
  projConstraintTangent_eq_add_sum_projMultiplierVec hW _

/-- $Y$-update of the DASSP method: $Y^{(k+1)} = Y^{(k)} - \eta_k G^{(k)}$. -/
def yStep (f : Matrix.SymmFrobenius (Fin n) → ℝ) (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (β δ η : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) := Y - η • projectedGrad f W β δ X_next Y Λ

/-- Definitional expansion of `yStep`. -/
theorem yStep_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ η : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    yStep f W β δ η X_next Y Λ = Y - η • projectedGrad f W β δ X_next Y Λ := rfl

/-- Evaluation formula for `yStep`. -/
@[simp, grind =] theorem yStep_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ η : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    yStep f W β δ η X_next Y Λ = Y - η • projectedGrad f W β δ X_next Y Λ := rfl

/-- Displacement identity `yStep - Y = -(η • G)`. -/
theorem yStep_sub_eq (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ η : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    yStep f W β δ η X_next Y Λ - Y = -(η • projectedGrad f W β δ X_next Y Λ) := by
  rw [yStep_apply]; abel

/-- Displacement `yStep - Y` lies in `constraintTangentSubspace W`. -/
theorem yStep_sub_mem_constraintTangentSubspace (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ η : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    yStep f W β δ η X_next Y Λ - Y ∈ constraintTangentSubspace W :=
  yStep_sub_eq f W β δ η X_next Y Λ ▸ (constraintTangentSubspace W).neg_mem
    ((constraintTangentSubspace W).smul_mem η
      (projectedGrad_mem_constraintTangentSubspace _ _ _ _ _ _ _))

/-- Affine feasibility preservation: if `Y ∈ constraintAffineSet W b`, then `yStep ... ∈
constraintAffineSet W b`. -/
theorem yStep_mem_constraintAffineSet (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (β δ η : ℝ)
    (X_next : Matrix (Fin n) (Fin p) ℝ) {Y : Matrix.SymmFrobenius (Fin n)}
    (hY : Y ∈ constraintAffineSet W b) (Λ : Matrix.SymmFrobenius (Fin n)) :
    yStep f W β δ η X_next Y Λ ∈ constraintAffineSet W b := by
  rw [yStep_apply, sub_eq_add_neg, add_mem_constraintAffineSet_iff W b hY]
  exact (constraintTangentSubspace W).neg_mem ((constraintTangentSubspace W).smul_mem η
    (projectedGrad_mem_constraintTangentSubspace _ _ _ _ _ _ _))

/-- Damped dual update of the DASSP method:
$\Lambda^{(k+1)} = (1 - \delta)\Lambda^{(k)} + \tau \beta (Y^{(k+1)} - X^{(k+1)}(X^{(k+1)})^\top)$.
-/
def dualStep (τ β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y_next Λ : Matrix.SymmFrobenius (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  (1 - δ) • Λ + (τ * β) • alignmentResidual X_next Y_next

/-- Definitional expansion of `dualStep`. -/
theorem dualStep_def (τ β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y_next Λ : Matrix.SymmFrobenius (Fin n)) : dualStep τ β δ X_next Y_next Λ =
      (1 - δ) • Λ + (τ * β) • alignmentResidual X_next Y_next := rfl

/-- Evaluation formula for `dualStep`. -/
@[simp, grind =] theorem dualStep_apply (τ β δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y_next Λ : Matrix.SymmFrobenius (Fin n)) : dualStep τ β δ X_next Y_next Λ =
      (1 - δ) • Λ + (τ * β) • alignmentResidual X_next Y_next := rfl

/-- At $\delta = 0$, `dualStep` reduces to the standard ALM dual update. -/
theorem dualStep_zero_damping (τ β : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y_next Λ : Matrix.SymmFrobenius (Fin n)) :
    dualStep τ β 0 X_next Y_next Λ = Λ + (τ * β) • alignmentResidual X_next Y_next := by
  simp [dualStep_apply]

/-- Recovering the alignment residual from the damped dual step when `τ ≠ 0` and `β ≠ 0`. -/
theorem alignmentResidual_eq_of_dualStep {τ β : ℝ} (hτ : τ ≠ 0) (hβ : β ≠ 0) (δ : ℝ)
    (X_next : Matrix (Fin n) (Fin p) ℝ) (Y_next Λ : Matrix.SymmFrobenius (Fin n)) :
    alignmentResidual X_next Y_next =
      (τ * β)⁻¹ • (dualStep τ β δ X_next Y_next Λ - (1 - δ) • Λ) := by
  rw [dualStep_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (mul_ne_zero hτ hβ),
    one_smul]

/-- Residual difference identity across consecutive damped dual updates:
$R^{(k+1)} - R^{(k)} = \frac{1}{\tau\beta}\big((\Lambda^{(k+1)} - \Lambda^{(k)})
- (1 - \delta)(\Lambda^{(k)} - \Lambda^{(k-1)})\big)$. -/
theorem alignmentResidual_sub_eq_of_dualStep {τ β : ℝ} (hτ : τ ≠ 0) (hβ : β ≠ 0) (δ : ℝ)
    (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ) (Y₁ Y₂ Λ₀ : Matrix.SymmFrobenius (Fin n)) :
    alignmentResidual X₂ Y₂ - alignmentResidual X₁ Y₁ = (τ * β)⁻¹ •
      ((dualStep τ β δ X₂ Y₂ (dualStep τ β δ X₁ Y₁ Λ₀) - dualStep τ β δ X₁ Y₁ Λ₀) -
        (1 - δ) • (dualStep τ β δ X₁ Y₁ Λ₀ - Λ₀)) := by
  let Λ₁ := dualStep τ β δ X₁ Y₁ Λ₀
  let Λ₂ := dualStep τ β δ X₂ Y₂ Λ₁
  rw [alignmentResidual_eq_of_dualStep hτ hβ δ X₂ Y₂ Λ₁,
    alignmentResidual_eq_of_dualStep hτ hβ δ X₁ Y₁ Λ₀, ← smul_sub]
  congr 1; change (Λ₂ - (1 - δ) • Λ₁) - (Λ₁ - (1 - δ) • Λ₀) = (Λ₂ - Λ₁) - (1 - δ) • (Λ₁ - Λ₀)
  rw [smul_sub]; abel

end YSubproblemAndDual

/-! ### 4. DASSP Iteration, Stepsize Strategies, Stopping Criterion, and Witness -/

section DASSPAndStepsizes

variable {n p m : ℕ}

/-- Relational specification of the damped alternating subspace splitting (DASSP) iteration for a
trajectory `(X, Y, Λ)` and stepsizes `η : ℕ → ℝ`:
- `Y 0 = projConstraintAffine W b Y_init`, `X 0 ∈ stiefelMatrixSet`, `Λ 0 = Λ₀`;
- `X (k + 1)` solves the Rayleigh–Stiefel subproblem for `spectralTargetMatrix β δ (Y k) (Λ k)`;
- `Y (k + 1) = yStep f W β δ (η k) (X (k + 1)) (Y k) (Λ k)`;
- `Λ (k + 1) = dualStep τ β δ (X (k + 1)) (Y (k + 1)) (Λ k)`. -/
def IsDASSPSequence (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (β τ δ : ℝ) (η : ℕ → ℝ)
    (Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)) (X : ℕ → Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) : Prop :=
  X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
    Y 0 = projConstraintAffine W b Y_init ∧
    Λ 0 = Λ₀ ∧
    (∀ k : ℕ, Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ (Y k) (Λ k)).toMatrix
      (X (k + 1))) ∧
    (∀ k : ℕ, Y (k + 1) = yStep f W β δ (η k) (X (k + 1)) (Y k) (Λ k)) ∧
    (∀ k : ℕ, Λ (k + 1) = dualStep τ β δ (X (k + 1)) (Y (k + 1)) (Λ k))

/-- Definitional expansion of `IsDASSPSequence`. -/
theorem isDASSPSequence_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (β τ δ : ℝ) (η : ℕ → ℝ)
    (Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)) (X : ℕ → Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) :
    IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ = (X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
      Y 0 = projConstraintAffine W b Y_init ∧ Λ 0 = Λ₀ ∧
      (∀ k, Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ (Y k) (Λ k)).toMatrix (X (k + 1)))
      ∧ (∀ k, Y (k + 1) = yStep f W β δ (η k) (X (k + 1)) (Y k) (Λ k)) ∧
      (∀ k, Λ (k + 1) = dualStep τ β δ (X (k + 1)) (Y (k + 1)) (Λ k))) := rfl

/-- Characterization of `IsDASSPSequence`. -/
@[simp, grind =] theorem isDASSPSequence_iff (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (β τ δ : ℝ) (η : ℕ → ℝ)
    (Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)) (X : ℕ → Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) :
    IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ ↔ X 0 ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
      Y 0 = projConstraintAffine W b Y_init ∧ Λ 0 = Λ₀ ∧
      (∀ k, Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ (Y k) (Λ k)).toMatrix (X (k + 1)))
      ∧ (∀ k, Y (k + 1) = yStep f W β δ (η k) (X (k + 1)) (Y k) (Λ k)) ∧
      (∀ k, Λ (k + 1) = dualStep τ β δ (X (k + 1)) (Y (k + 1)) (Λ k)) := Iff.rfl

/-- Every iterate `X k` of a DASSP sequence lies in `Matrix.stiefelMatrixSet (Fin n) (Fin p)`. -/
theorem IsDASSPSequence.x_mem_stiefel {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ) (k : ℕ) :
    X k ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) := by
  cases k with | zero => exact hseq.1 | succ k => exact (hseq.2.2.2.1 k).mem_stiefelMatrixSet

/-- Whenever `constraintAffineSet W b` is nonempty, every `Y k` of a DASSP sequence lies in
`constraintAffineSet W b`. -/
theorem IsDASSPSequence.y_mem_constraintAffineSet {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)} (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ)
    (hne : (constraintAffineSet W b).Nonempty) (k : ℕ) : Y k ∈ constraintAffineSet W b := by
  induction k with
  | zero => rw [hseq.2.1]; exact projConstraintAffine_mem W b hne Y_init
  | succ k ih => exact (hseq.2.2.2.2.1 k).symm ▸ yStep_mem_constraintAffineSet _ _ _ _ _ _ _ ih _

/-- Stepwise affine-tangent feasibility along a DASSP sequence:
`Y (k + 1) - Y k ∈ constraintTangentSubspace W`. -/
theorem IsDASSPSequence.y_succ_sub_mem_tangent {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)} (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ)
    (k : ℕ) : Y (k + 1) - Y k ∈ constraintTangentSubspace W :=
  (hseq.2.2.2.2.1 k).symm ▸ yStep_sub_mem_constraintTangentSubspace f W β δ (η k) (X (k + 1)) _ _

/-- Alignment residual expressed via the dual update along a DASSP sequence. -/
theorem IsDASSPSequence.alignmentResidual_succ_eq {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)} (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ)
    (hτ : τ ≠ 0) (hβ : β ≠ 0) (k : ℕ) : alignmentResidual (X (k + 1)) (Y (k + 1)) =
      (τ * β)⁻¹ • (Λ (k + 1) - (1 - δ) • Λ k) :=
  (hseq.2.2.2.2.2 k).symm ▸ alignmentResidual_eq_of_dualStep hτ hβ δ (X (k + 1)) (Y (k + 1)) (Λ k)

/-- First-order Riemannian optimality at every `X (k + 1)` along a DASSP sequence when `β ≠ 0`. -/
theorem IsDASSPSequence.x_succ_firstOrder {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)} (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ)
    (hβ : β ≠ 0) (k : ℕ) : Matrix.orthonormalComplProjMat (X (k + 1)) *
      (β • (Y k - symmProjector (X (k + 1))) + (1 - δ) • Λ k).toMatrix * X (k + 1) = 0 :=
  orthonormalComplProjMat_mul_xStep_residual_eq_zero hβ δ (hseq.2.2.2.1 k)

/-- Existence of a DASSP trajectory for any `X₀ ∈ stiefelMatrixSet (Fin n) (Fin p)` and arbitrary
problem parameters. -/
theorem exists_isDASSPSequence (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (β τ δ : ℝ) (η : ℕ → ℝ)
    {X₀ : Matrix (Fin n) (Fin p) ℝ} (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)) :
    ∃ (X : ℕ → Matrix (Fin n) (Fin p) ℝ) (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)),
      X 0 = X₀ ∧ IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ := by
  classical
  have hcard : Fintype.card (Fin p) ≤ Fintype.card (Fin n) := by
    simpa [Fintype.card_fin] using hX₀.card_le
  let nextX : Matrix.SymmFrobenius (Fin n) → Matrix.SymmFrobenius (Fin n) →
      Matrix (Fin n) (Fin p) ℝ := fun Yk Λk ↦
    Classical.choose (Matrix.exists_isRayleighStiefelMax_of_card_le hcard
      (spectralTargetMatrix β δ Yk Λk).toMatrix)
  have hnextX : ∀ Yk Λk, Matrix.IsRayleighStiefelMax (spectralTargetMatrix β δ Yk Λk).toMatrix
      (nextX Yk Λk) := fun Yk Λk ↦
    Classical.choose_spec (Matrix.exists_isRayleighStiefelMax_of_card_le hcard
      (spectralTargetMatrix β δ Yk Λk).toMatrix)
  let state : ℕ → Matrix (Fin n) (Fin p) ℝ × Matrix.SymmFrobenius (Fin n) ×
      Matrix.SymmFrobenius (Fin n) :=
    Nat.rec (X₀, projConstraintAffine W b Y_init, Λ₀) fun k s ↦
      let Xk1 := nextX s.2.1 s.2.2
      let Yk1 := yStep f W β δ (η k) Xk1 s.2.1 s.2.2
      let Λk1 := dualStep τ β δ Xk1 Yk1 s.2.2
      (Xk1, Yk1, Λk1)
  refine ⟨fun k ↦ (state k).1, fun k ↦ (state k).2.1, fun k ↦ (state k).2.2, rfl,
    hX₀, rfl, rfl, fun k ↦ hnextX _ _, fun k ↦ rfl, fun k ↦ rfl⟩

/-- Armijo sufficient-decrease condition for the $Y$-step:
$\mathcal{L}_{\beta,\delta}(X^{(k+1)}, Y^{(k)} - \eta G^{(k)}, \Lambda^{(k)}) \le
\mathcal{L}_{\beta,\delta}(X^{(k+1)}, Y^{(k)}, \Lambda^{(k)}) -
10^{-3} \eta \|G^{(k)}\|_{\mathrm{F}}^2$. -/
def IsArmijoStep (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ η : ℝ)
    (X_next : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) : Prop :=
  dampedAugLagrangian f β δ X_next (yStep f W β δ η X_next Y Λ) Λ ≤
    dampedAugLagrangian f β δ X_next Y Λ -
      (10 : ℝ) ^ (-3 : ℤ) * η * ‖projectedGrad f W β δ X_next Y Λ‖ ^ 2

/-- Definitional expansion of `IsArmijoStep`. -/
theorem isArmijoStep_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ η : ℝ)
    (X_next : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    IsArmijoStep f W β δ η X_next Y Λ =
      (dampedAugLagrangian f β δ X_next (yStep f W β δ η X_next Y Λ) Λ ≤
        dampedAugLagrangian f β δ X_next Y Λ -
          (10 : ℝ) ^ (-3 : ℤ) * η * ‖projectedGrad f W β δ X_next Y Λ‖ ^ 2) := rfl

/-- Any nonnegative stepsize `η ≤ 2 * (1 - 10⁻³) / (β + L)` satisfies `IsArmijoStep` whenever
`0 ≤ β`, `0 < β + L`, and `f` has `L`-Lipschitz gradient. -/
theorem isArmijoStep_of_le {f : Matrix.SymmFrobenius (Fin n) → ℝ} {L β : ℝ} (hβ : 0 ≤ β)
    (hβL : 0 < β + L) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (δ : ℝ) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_le : η ≤ 2 * (1 - (10 : ℝ) ^ (-3 : ℤ)) / (β + L))
    (X_next : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    IsArmijoStep f W β δ η X_next Y Λ := by
  rw [isArmijoStep_def]
  have hLip := hasLipschitzGrad_dampedAugLagrangian_y hβ δ X_next Λ hf
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq Y (yStep f W β δ η X_next Y Λ)
  let G := projectedGrad f W β δ X_next Y Λ
  have hsub : yStep f W β δ η X_next Y Λ - Y = -(η • G) := yStep_sub_eq f W β δ η X_next Y Λ
  rw [hsub, inner_neg_right, real_inner_smul_right,
    inner_augLagrangianGradY_projectedGrad f W β δ X_next Y Λ, norm_neg, norm_smul,
    Real.norm_of_nonneg hη0] at hdesc
  have hcoef : ((β + L) / 2) * η ≤ 1 - (10 : ℝ) ^ (-3 : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_left hη_le (div_nonneg hβL.le zero_le_two)
    have hid : ((β + L) / 2) * (2 * (1 - (10 : ℝ) ^ (-3 : ℤ)) / (β + L)) =
        1 - (10 : ℝ) ^ (-3 : ℤ) := by field_simp [hβL.ne']
    exact hmul.trans_eq hid
  have hquad : -(η * ‖projectedGrad f W β δ X_next Y Λ‖ ^ 2) +
      (β + L) / 2 * (η * ‖G‖) ^ 2 ≤
      -((10 : ℝ) ^ (-3 : ℤ) * η * ‖projectedGrad f W β δ X_next Y Λ‖ ^ 2) := by
    dsimp only [G]
    have hle := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hη0 (sq_nonneg ‖G‖))
    linarith [show (β + L) / 2 * η * (η * ‖G‖ ^ 2) = (β + L) / 2 * (η * ‖G‖) ^ 2 by ring,
      show (1 - (10 : ℝ) ^ (-3 : ℤ)) * (η * ‖G‖ ^ 2) =
        η * ‖G‖ ^ 2 - (10 : ℝ) ^ (-3 : ℤ) * η * ‖G‖ ^ 2 by ring]
  exact hdesc.trans (by rw [add_assoc, sub_eq_add_neg]; exact add_le_add le_rfl hquad)

/-- Existence of a positive stepsize `η > 0` satisfying `IsArmijoStep` when `0 ≤ β`, `0 < β + L`,
and `f` has `L`-Lipschitz gradient. -/
theorem exists_isArmijoStep_of_hasLipschitzGrad {f : Matrix.SymmFrobenius (Fin n) → ℝ} {L β : ℝ}
    (hβ : 0 ≤ β) (hβL : 0 < β + L) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (δ : ℝ) (X_next : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    ∃ η > 0, IsArmijoStep f W β δ η X_next Y Λ := by
  refine ⟨2 * (1 - (10 : ℝ) ^ (-3 : ℤ)) / (β + L),
    div_pos (mul_pos two_pos (by norm_num)) hβL, isArmijoStep_of_le hβ hβL hf W δ
      (div_nonneg (mul_nonneg zero_le_two (by norm_num)) hβL.le) le_rfl X_next Y Λ⟩

/-- Uncapped alternating Barzilai–Borwein (ABB) stepsize $\tilde{\eta}_k^{\mathrm{ABB}}$
for the $Y$-subproblem (`10⁻²` at `k = 0`, `‖S‖² / |⟪S, Z⟫|` for odd `k`, and `|⟪S, Z⟫| / ‖Z‖²`
for positive even `k`, evaluating to `0` under real division when the denominator vanishes). -/
def uncappedABBStepsize (Y G : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) : ℝ :=
  if k = 0 then (10 : ℝ) ^ (-2 : ℤ)
  else let S := Y k - Y (k - 1); let Z := G k - G (k - 1)
    if Odd k then ‖S‖ ^ 2 / |inner ℝ S Z| else |inner ℝ S Z| / ‖Z‖ ^ 2

/-- Definitional expansion of `uncappedABBStepsize`. -/
theorem uncappedABBStepsize_def (Y G : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) :
    uncappedABBStepsize Y G k = (if k = 0 then (10 : ℝ) ^ (-2 : ℤ)
      else let S := Y k - Y (k - 1); let Z := G k - G (k - 1)
        if Odd k then ‖S‖ ^ 2 / |inner ℝ S Z| else |inner ℝ S Z| / ‖Z‖ ^ 2) := rfl

/-- Clipped alternating Barzilai–Borwein (ABB) stepsize
$\eta_k^{\mathrm{ABB}} = \min\{10, \max\{10^{-6}, \tilde{\eta}_k^{\mathrm{ABB}}\}\}$. -/
def clippedABBStepsize (Y G : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) : ℝ :=
  min 10 (max ((10 : ℝ) ^ (-6 : ℤ)) (uncappedABBStepsize Y G k))

/-- Definitional expansion of `clippedABBStepsize`. -/
theorem clippedABBStepsize_def (Y G : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) :
    clippedABBStepsize Y G k = min 10 (max ((10 : ℝ) ^ (-6 : ℤ)) (uncappedABBStepsize Y G k)) := rfl

/-- Clipped ABB stepsize always lies in `[10⁻⁶, 10]`. -/
theorem clippedABBStepsize_mem_Icc (Y G : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) :
    (10 : ℝ) ^ (-6 : ℤ) ≤ clippedABBStepsize Y G k ∧ clippedABBStepsize Y G k ≤ 10 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Projection-based multiplier vector $\hat{\mu}^{(k)}$ used in the DASSP stopping criterion. -/
def dampedMultiplierVec (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) : Fin m → ℝ :=
  projMultiplierVec W (augLagrangianGradY f β δ X Y Λ)

/-- Definitional expansion of `dampedMultiplierVec`. -/
theorem dampedMultiplierVec_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (β δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (Y Λ : Matrix.SymmFrobenius (Fin n)) : dampedMultiplierVec f W β δ X Y Λ =
      projMultiplierVec W (augLagrangianGradY f β δ X Y Λ) := rfl

/-- DASSP termination condition (`tol = 10⁻⁸` by default): both
`substationarityResidual f W X μ < tol` and `feasibilityResidual W b X < tol`. -/
def IsDASSPStopping (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ) (tol : ℝ) : Prop :=
  substationarityResidual f W X μ < tol ∧ feasibilityResidual W b X < tol

/-- Definitional expansion of `IsDASSPStopping`. -/
theorem isDASSPStopping_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ) (tol : ℝ) : IsDASSPStopping f W b X μ tol =
      (substationarityResidual f W X μ < tol ∧ feasibilityResidual W b X < tol) := rfl

/-- Concrete `(n = 3, p = 1, m = 1)` charge-transfer example of a full `IsDASSPSequence` with
affine feasibility preservation, verified Armijo stepsize at every step, and clipped ABB stepsize
bounds. -/
theorem exists_nontrivial_dassp_witness :
    let W₀ := fragmentPopulationMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) {0}
    let W : Fin 1 → Matrix.SymmFrobenius (Fin 3) := fun _ ↦ W₀; let b : Fin 1 → ℝ := fun _ ↦ 1 / 3
    let f : Matrix.SymmFrobenius (Fin 3) → ℝ := fun Y ↦ ‖Y‖ ^ 2 / 2
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    ∃ (X : ℕ → Matrix (Fin 3) (Fin 1) ℝ) (Y Λ : ℕ → Matrix.SymmFrobenius (Fin 3)),
      IsDASSPSequence f W b 20 0.2 ((10 : ℝ) ^ (-10 : ℤ))
        (fun _ ↦ (10 : ℝ) ^ (-2 : ℤ)) (symmProjector X₀) 0 X Y Λ ∧
        (∀ k : ℕ, Y k ∈ constraintAffineSet W b) ∧
        (∀ k : ℕ, IsArmijoStep f W 20 ((10 : ℝ) ^ (-10 : ℤ)) ((10 : ℝ) ^ (-2 : ℤ))
          (X (k + 1)) (Y k) (Λ k)) ∧
        (∀ k, (10 : ℝ) ^ (-6 : ℤ) ≤ clippedABBStepsize Y
          (fun j ↦ projectedGrad f W 20 ((10 : ℝ) ^ (-10 : ℤ)) (X (j + 1)) (Y j) (Λ j)) k ∧
          clippedABBStepsize Y (fun j ↦ projectedGrad f W 20 ((10 : ℝ) ^ (-10 : ℤ)) (X (j + 1))
            (Y j) (Λ j)) k ≤ 10) := by
  classical
  let W₀ := fragmentPopulationMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) {0}
  let W : Fin 1 → Matrix.SymmFrobenius (Fin 3) := fun _ ↦ W₀; let b : Fin 1 → ℝ := fun _ ↦ 1 / 3
  let f : Matrix.SymmFrobenius (Fin 3) → ℝ := fun Y ↦ ‖Y‖ ^ 2 / 2
  let X₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hW₀ : W₀.toMatrix = Matrix.diagonal ![(1 : ℝ), 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₀, Matrix.one_apply]
  have hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [X₀, Matrix.mul_apply]
  have hne : (constraintAffineSet W b).Nonempty := ⟨(1 / 3 : ℝ) • W₀, fun j ↦ by
    fin_cases j; change (W₀.toMatrix * ((1 / 3 : ℝ) • W₀).toMatrix).trace = 1 / 3
    rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hW₀]
    simp [Matrix.trace, Fin.sum_univ_three]⟩
  have hLip : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    have h1 := TauCeti.hasLipschitzGrad_half_norm_sq (E := Matrix.SymmFrobenius (Fin 3))
    have hgrad : gradient f = id := funext fun Y ↦ HasGradientAt.gradient
      (hasGradientAt_iff_hasFDerivAt.mpr (by convert h1.hasFDerivAt Y using 1; ext D; simp))
    rw [hgrad]; exact h1
  obtain ⟨X, Y, Λ, _, hseq⟩ := exists_isDASSPSequence f W b 20 0.2 ((10 : ℝ) ^ (-10 : ℤ))
    (fun _ ↦ (10 : ℝ) ^ (-2 : ℤ)) hX₀ (symmProjector X₀) 0
  exact ⟨X, Y, Λ, hseq, fun k ↦ hseq.y_mem_constraintAffineSet hne k, fun k ↦
    isArmijoStep_of_le (by norm_num) (by norm_num) hLip W _ (by norm_num) (by norm_num)
      (X (k + 1)) (Y k) (Λ k), fun k ↦ clippedABBStepsize_mem_Icc _ _ k⟩

end DASSPAndStepsizes

end Papers.arxiv_2608_05682
