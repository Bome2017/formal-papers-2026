module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, and Jesse Thaler, "Sven: Singular Value
Descent as a Computationally Efficient Natural Gradient Method", arXiv:2604.01279 (v2),
https://arxiv.org/abs/2604.01279. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_01279.TruncatedSVD

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sven Loss Decomposition, Taylor Expansion, Linearized Update, and Descent

Formalization of Section 2.1–2.2 and Algorithm 1 of Bright-Thonney, Harvey, Lukas, and Thaler,
*Sven: Singular Value Descent as a Computationally Efficient Natural Gradient Method*
(`iclr2027_conference.tex`, `arXiv:2604.01279v2`):

1. **Decomposed losses, $L_2$ residuals, and Jacobian**: `totalLoss`, `regResidual`,
   `regLoss`, and `lossJacobian`, with nonnegativity, zero-loss characterization,
   Euclidean squared-norm identity, and target-shift invariance of the Jacobian.
2. **First-order Taylor expansion and exact loss gradient**: `linearizedRegLoss`,
   `fderiv_apply_eq_mulVec`, `hasFDerivAt_lossJacobian`,
   `residual_taylor_isLittleO`, `residual_taylor_isBigO`,
   `sq_residual_taylor_isBigO`, `sum_sq_taylor_isBigO`, `regLoss_taylor_isBigO`,
   `sum_sq_fderiv_apply`, `sum_sq_fderiv_eq`, `regLoss_fderiv_apply`, and
   `regLoss_fderiv_eq` establishing $\nabla L(\theta_0) = 2 M^\top \mathcal{R}(\theta_0)$.
3. **Sven update step, minimum-norm linearized optimality, and guaranteed descent**:
   `svenStepVec`, `svenNextParams`, `toLp_svenNextParams_eq_svenUpdate`,
   `linearized_leastSquares_of_full_trunc`,
   `linearized_leastSquares_of_full_trunc_of_nonpos`,
   `existsUnique_linearized_leastSquares_of_full_trunc`,
   `exact_linear_annihilation_of_mem_range`, `svenStepVec_dotProduct_grad`,
   `directionalDeriv_svenStepVec_eq`, `directionalDeriv_svenStepVec_nonpos`,
   `directionalDeriv_svenStepVec_neg`, and their `regLoss` specializations.
4. **Generalized $\kappa$-effective residuals and concrete witness**: `effResidual`,
   `effResidual_one_sq`, `sum_effResidual_one_sq`, `effResidual_two`,
   `effResidual_rpow_inv`, `totalLoss_eq_sum_effResidual_rpow`, `effJacobian`,
   `effJacobian_apply_of_ne_zero`, and the non-degenerate `Fin 3 × Fin 2` witness
   `svenUpdate_witness_fin_three_two`.

## Main declarations

- `totalLoss`, `regResidual`, `regLoss`, `lossJacobian`
- `linearizedRegLoss`, `fderiv_apply_eq_mulVec`, `hasFDerivAt_lossJacobian`,
  `residual_taylor_isLittleO`, `residual_taylor_isBigO`,
  `sq_residual_taylor_isBigO`, `sum_sq_taylor_isBigO`, `regLoss_taylor_isBigO`
- `sum_sq_fderiv_apply`, `sum_sq_fderiv_eq`, `regLoss_fderiv_apply`,
  `regLoss_fderiv_eq`
- `svenStepVec`, `svenNextParams`, `toLp_svenNextParams_eq_svenUpdate`
- `linearized_leastSquares_of_full_trunc`,
  `linearized_leastSquares_of_full_trunc_of_nonpos`,
  `existsUnique_linearized_leastSquares_of_full_trunc`,
  `exact_linear_annihilation_of_mem_range`
- `svenStepVec_dotProduct_grad`, `directionalDeriv_svenStepVec_eq`,
  `directionalDeriv_svenStepVec_nonpos`, `directionalDeriv_svenStepVec_neg`,
  `regLoss_directionalDeriv_svenStepVec_eq`,
  `regLoss_directionalDeriv_svenStepVec_nonpos`,
  `regLoss_directionalDeriv_svenStepVec_neg`
- `effResidual`, `effResidual_one_sq`, `sum_effResidual_one_sq`,
  `effResidual_two`, `effResidual_rpow_inv`, `totalLoss_eq_sum_effResidual_rpow`,
  `effJacobian`, `effJacobian_apply_of_ne_zero`,
  `svenUpdate_witness_fin_three_two`

## Source correspondence

- `\label{eqn:loss_split}` (Section 2): `totalLoss`, `totalLoss_nonneg`.
- `\label{eqn:reg_loss}` & `\label{eqn:jacobian}` (Section 2.1): `regResidual`,
  `regLoss`, `regLoss_eq_sq_norm`, `lossJacobian`,
  `lossJacobian_regResidual_eq`.
- Section 2.1 Taylor expansion and gradient identity (lines 170–176): `linearizedRegLoss`,
  `residual_taylor_isLittleO`, `sq_residual_taylor_isBigO`, `regLoss_taylor_isBigO`,
  `sum_sq_fderiv_eq`, `regLoss_fderiv_eq`.
- `\label{eqn:linear}`, `\label{eqn:lin_sol_reg}`, `\label{eqn:update}`, and `\label{alg:update}`:
  `svenStepVec`, `svenNextParams`, `toLp_svenNextParams_eq_svenUpdate`,
  `linearized_leastSquares_of_full_trunc`, `exact_linear_annihilation_of_mem_range`,
  `directionalDeriv_svenStepVec_eq`, `directionalDeriv_svenStepVec_nonpos`,
  `directionalDeriv_svenStepVec_neg`.
- `\label{eqn:kappa_generalization}` and effective residuals (Section 2.2): `effResidual`,
  `effResidual_one_sq`, `effResidual_two`, `effResidual_rpow_inv`,
  `totalLoss_eq_sum_effResidual_rpow`, `effJacobian`,
  `effJacobian_apply_of_ne_zero`.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2604_01279

/-! ### 1. Decomposed losses, $L_2$ residuals, and Jacobian -/

section LossAndJacobian

/-- Total decomposed loss `∑ a, ℓ a θ` aggregated over a finite index set `α`. -/
def totalLoss {α : Type*} [Fintype α] {N : ℕ} (ℓ : α → (Fin N → ℝ) → ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  ∑ a, ℓ a θ

/-- Definitional formula for `totalLoss`. -/
theorem totalLoss_def {α : Type*} [Fintype α] {N : ℕ} (ℓ : α → (Fin N → ℝ) → ℝ)
    (θ : Fin N → ℝ) :
    totalLoss ℓ θ = ∑ a, ℓ a θ := rfl

/-- Nonnegativity of `totalLoss` when each component loss `ℓ a θ` is nonnegative. -/
theorem totalLoss_nonneg {α : Type*} [Fintype α] {N : ℕ} {ℓ : α → (Fin N → ℝ) → ℝ}
    {θ : Fin N → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a θ) :
    0 ≤ totalLoss ℓ θ :=
  Finset.sum_nonneg fun a _ ↦ hℓ a

/-- Pointwise regression residual `f θ a - g a` between model predictions `f θ` and targets
`g`. -/
def regResidual {α : Type*} {N : ℕ} (f : (Fin N → ℝ) → α → ℝ) (g : α → ℝ)
    (θ : Fin N → ℝ) (a : α) : ℝ :=
  f θ a - g a

/-- Definitional formula for `regResidual`. -/
theorem regResidual_def {α : Type*} {N : ℕ} (f : (Fin N → ℝ) → α → ℝ) (g : α → ℝ)
    (θ : Fin N → ℝ) (a : α) :
    regResidual f g θ a = f θ a - g a := rfl

/-- Pointwise evaluation of `regResidual`. -/
@[simp, grind =]
theorem regResidual_apply {α : Type*} {N : ℕ} (f : (Fin N → ℝ) → α → ℝ) (g : α → ℝ)
    (θ : Fin N → ℝ) (a : α) :
    regResidual f g θ a = f θ a - g a := rfl

/-- Sum-of-squares $L_2$ regression loss `∑ a, (regResidual f g θ a) ^ 2`. -/
def regLoss {α : Type*} [Fintype α] {N : ℕ} (f : (Fin N → ℝ) → α → ℝ) (g : α → ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  ∑ a, (regResidual f g θ a) ^ 2

/-- Definitional formula for `regLoss`. -/
theorem regLoss_def {α : Type*} [Fintype α] {N : ℕ} (f : (Fin N → ℝ) → α → ℝ) (g : α → ℝ)
    (θ : Fin N → ℝ) :
    regLoss f g θ = ∑ a, (regResidual f g θ a) ^ 2 := rfl

/-- Nonnegativity of `regLoss`. -/
theorem regLoss_nonneg {α : Type*} [Fintype α] {N : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (g : α → ℝ) (θ : Fin N → ℝ) :
    0 ≤ regLoss f g θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-loss characterization: `regLoss f g θ = 0` if and only if `f θ a = g a` for every
`a : α`. -/
theorem regLoss_eq_zero_iff {α : Type*} [Fintype α] {N : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (g : α → ℝ) (θ : Fin N → ℝ) :
    regLoss f g θ = 0 ↔ ∀ a, f θ a = g a := by
  rw [regLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Squared Euclidean norm characterization: `regLoss f g θ` equals the squared $L_2$ norm
`‖WithLp.toLp 2 (regResidual f g θ)‖ ^ 2` in `EuclideanSpace ℝ α`. -/
theorem regLoss_eq_sq_norm {α : Type*} [Fintype α] {N : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (g : α → ℝ) (θ : Fin N → ℝ) :
    regLoss f g θ = ‖WithLp.toLp 2 (regResidual f g θ)‖ ^ 2 := by
  rw [regLoss_def, EuclideanSpace.real_norm_sq_eq]

/-- Residual Jacobian matrix `M` at `θ₀` with entries
`M a i = fderiv ℝ (fun θ ↦ R θ a) θ₀ (Pi.single i 1)`. -/
noncomputable def lossJacobian {α : Type*} {N : ℕ} (R : (Fin N → ℝ) → α → ℝ)
    (θ₀ : Fin N → ℝ) : Matrix α (Fin N) ℝ :=
  Matrix.of fun a i ↦ fderiv ℝ (fun θ ↦ R θ a) θ₀ (Pi.single i 1)

/-- Definitional formula for `lossJacobian`. -/
theorem lossJacobian_def {α : Type*} {N : ℕ} (R : (Fin N → ℝ) → α → ℝ)
    (θ₀ : Fin N → ℝ) :
    lossJacobian R θ₀ = Matrix.of fun a i ↦ fderiv ℝ (fun θ ↦ R θ a) θ₀ (Pi.single i 1) := rfl

/-- Entrywise evaluation of `lossJacobian`. -/
@[simp, grind =]
theorem lossJacobian_apply {α : Type*} {N : ℕ} (R : (Fin N → ℝ) → α → ℝ)
    (θ₀ : Fin N → ℝ) (a : α) (i : Fin N) :
    lossJacobian R θ₀ a i = fderiv ℝ (fun θ ↦ R θ a) θ₀ (Pi.single i 1) := rfl

/-- Target-shift invariance of the Jacobian: `lossJacobian (regResidual f g) θ₀` coincides with
`lossJacobian f θ₀`. -/
theorem lossJacobian_regResidual_eq {α : Type*} {N : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (g : α → ℝ) (θ₀ : Fin N → ℝ) :
    lossJacobian (regResidual f g) θ₀ = lossJacobian f θ₀ := by
  ext a i
  simp only [lossJacobian_apply, regResidual_apply]
  rw [fderiv_sub_const]

end LossAndJacobian

/-! ### 2. First-order Taylor expansion and exact gradient identity -/

section TaylorAndGradient

/-- First-order linearized sum-of-squares objective
`∑ a, (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a) ^ 2` around `θ₀`. -/
noncomputable def linearizedRegLoss {α : Type*} [Fintype α] {N : ℕ}
    (R : (Fin N → ℝ) → α → ℝ) (θ₀ δθ : Fin N → ℝ) : ℝ :=
  ∑ a, (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a) ^ 2

/-- Definitional formula for `linearizedRegLoss`. -/
theorem linearizedRegLoss_def {α : Type*} [Fintype α] {N : ℕ}
    (R : (Fin N → ℝ) → α → ℝ) (θ₀ δθ : Fin N → ℝ) :
    linearizedRegLoss R θ₀ δθ = ∑ a, (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a) ^ 2 := rfl

/-- Nonnegativity of `linearizedRegLoss`. -/
theorem linearizedRegLoss_nonneg {α : Type*} [Fintype α] {N : ℕ}
    (R : (Fin N → ℝ) → α → ℝ) (θ₀ δθ : Fin N → ℝ) :
    0 ≤ linearizedRegLoss R θ₀ δθ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Directional derivative representation via the Jacobian:
`fderiv ℝ (fun θ ↦ R θ a) θ₀ δθ = (lossJacobian R θ₀ *ᵥ δθ) a`. -/
theorem fderiv_apply_eq_mulVec {α : Type*} {N : ℕ} (R : (Fin N → ℝ) → α → ℝ)
    (θ₀ δθ : Fin N → ℝ) (a : α) :
    fderiv ℝ (fun θ ↦ R θ a) θ₀ δθ = (lossJacobian R θ₀ *ᵥ δθ) a := by
  have hdecomp : δθ = ∑ i : Fin N, δθ i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, lossJacobian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Explicit Fréchet derivative of `fun θ ↦ R θ a` at `θ₀` in terms of row `a` of
`lossJacobian R θ₀`. -/
theorem hasFDerivAt_lossJacobian {α : Type*} {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} {a : α} (hR : DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) :
    HasFDerivAt (fun θ ↦ R θ a)
      (∑ i : Fin N, lossJacobian R θ₀ a i •
        (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ)) θ₀ := by
  convert hR.hasFDerivAt using 1
  ext δθ
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [fderiv_apply_eq_mulVec]
  rfl

/-- First-order little-$o$ Taylor expansion of an individual differentiable residual `R · a` around
`θ₀`. -/
theorem residual_taylor_isLittleO {α : Type*} {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} {a : α} (hR : DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) :
    (fun δθ ↦ R (θ₀ + δθ) a - (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a)) =o[𝓝 0] id := by
  have hlo := hR.hasFDerivAt.isLittleO
  have htend : Tendsto (fun δθ : Fin N → ℝ ↦ θ₀ + δθ) (𝓝 0) (𝓝 θ₀) := by
    simpa using tendsto_const_nhds.add (tendsto_id : Tendsto id (𝓝 (0 : Fin N → ℝ)) (𝓝 0))
  have hcomp := hlo.comp_tendsto htend
  refine hcomp.congr' (Eventually.of_forall fun δθ ↦ ?_) (Eventually.of_forall fun δθ ↦ ?_)
  · simp only [Function.comp_apply, add_sub_cancel_left, fderiv_apply_eq_mulVec]
    ring
  · simp

/-- Second-order $O(\|\delta\theta\|^2)$ Taylor remainder bound for a twice continuously
differentiable residual `R · a` around `θ₀`. -/
theorem residual_taylor_isBigO {α : Type*} {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} {a : α} (hR : ContDiffAt ℝ 2 (fun θ ↦ R θ a) θ₀) :
    (fun δθ ↦ R (θ₀ + δθ) a - (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a)) =O[𝓝 0]
      (fun δθ ↦ ‖δθ‖ ^ 2) := by
  let f : (Fin N → ℝ) → ℝ := fun θ ↦ R θ a
  have hdiff_ev : ∀ᶠ y in 𝓝 θ₀, DifferentiableAt ℝ f y :=
    (hR.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hlip : (fun y ↦ fderiv ℝ f y - fderiv ℝ f θ₀) =O[𝓝 θ₀] (fun y ↦ y - θ₀) :=
    ((hR.fderiv_right_succ).differentiableAt one_ne_zero).isBigO_sub
  obtain ⟨C, hC⟩ := hlip.bound
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp (hdiff_ev.and hC)
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun δθ hδθ ↦ ?_⟩
  rw [dist_zero_right] at hδθ
  let g : (Fin N → ℝ) → ℝ :=
    fun y ↦ f y - f θ₀ - (fderiv ℝ f θ₀ y - fderiv ℝ f θ₀ θ₀)
  have hg_deriv : ∀ y ∈ segment ℝ θ₀ (θ₀ + δθ),
      HasFDerivWithinAt g (fderiv ℝ f y - fderiv ℝ f θ₀) (segment ℝ θ₀ (θ₀ + δθ)) y := by
    intro y hy
    have hy_ball : dist y θ₀ < r := by
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hy).trans_lt (by simpa using hδθ)
    have hf_y : HasFDerivWithinAt f (fderiv ℝ f y) (segment ℝ θ₀ (θ₀ + δθ)) y :=
      (hr_ball hy_ball).1.hasFDerivAt.hasFDerivWithinAt
    have hconst : HasFDerivWithinAt (fun _ : Fin N → ℝ ↦ f θ₀)
        (0 : (Fin N → ℝ) →L[ℝ] ℝ) (segment ℝ θ₀ (θ₀ + δθ)) y :=
      hasFDerivWithinAt_const _ _ _
    have hlin : HasFDerivWithinAt (fun y' ↦ fderiv ℝ f θ₀ y' - fderiv ℝ f θ₀ θ₀)
        (fderiv ℝ f θ₀) (segment ℝ θ₀ (θ₀ + δθ)) y :=
      (fderiv ℝ f θ₀).hasFDerivWithinAt.sub_const ((fderiv ℝ f θ₀) θ₀)
    simpa only [sub_zero] using (hf_y.fun_sub hconst).fun_sub hlin
  have hg_bound : ∀ y ∈ segment ℝ θ₀ (θ₀ + δθ),
      ‖fderiv ℝ f y - fderiv ℝ f θ₀‖ ≤ max C 0 * ‖δθ‖ := by
    intro y hy
    have hy_ball : dist y θ₀ < r := by
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hy).trans_lt (by simpa using hδθ)
    have hnorm := (hr_ball hy_ball).2
    calc ‖fderiv ℝ f y - fderiv ℝ f θ₀‖
        ≤ C * ‖y - θ₀‖ := hnorm
      _ ≤ max C 0 * ‖δθ‖ := mul_le_mul (le_max_left C 0)
          (by simpa using norm_sub_le_of_mem_segment hy) (norm_nonneg _) (le_max_right C 0)
  have hmvt := (convex_segment θ₀ (θ₀ + δθ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hg_bound (left_mem_segment ℝ θ₀ (θ₀ + δθ)) (right_mem_segment ℝ θ₀ (θ₀ + δθ))
  have hg0 : g θ₀ = 0 := by simp [g]
  rw [hg0, sub_zero, add_sub_cancel_left] at hmvt
  have hterm : R (θ₀ + δθ) a - (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a) = g (θ₀ + δθ) := by
    simp only [g, f, fderiv_apply_eq_mulVec, Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left]
    ring
  rw [hterm, Real.norm_of_nonneg (sq_nonneg ‖δθ‖)]
  calc ‖g (θ₀ + δθ)‖
      ≤ max C 0 * ‖δθ‖ * ‖δθ‖ := hmvt
    _ = max C 0 * ‖δθ‖ ^ 2 := by ring

/-- Second-order $O(\|\delta\theta\|^2)$ Taylor remainder bound for a single squared residual
`(R (θ₀ + δθ) a) ^ 2` around `θ₀`. -/
theorem sq_residual_taylor_isBigO {α : Type*} {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} {a : α} (hR : ContDiffAt ℝ 2 (fun θ ↦ R θ a) θ₀) :
    (fun δθ ↦ (R (θ₀ + δθ) a) ^ 2 - (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a) ^ 2) =O[𝓝 0]
      (fun δθ ↦ ‖δθ‖ ^ 2) := by
  have h1 := residual_taylor_isBigO hR
  have hcont : ContinuousAt
      (fun δθ : Fin N → ℝ ↦ R (θ₀ + δθ) a + (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a)) 0 := by
    have hRcont : ContinuousAt (fun δθ : Fin N → ℝ ↦ R (θ₀ + δθ) a) 0 :=
      hR.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero θ₀)
    have hlincont : Continuous (fun δθ : Fin N → ℝ ↦ (lossJacobian R θ₀ *ᵥ δθ) a) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact hRcont.add (continuousAt_const.add hlincont.continuousAt)
  have h2 : (fun δθ : Fin N → ℝ ↦
      R (θ₀ + δθ) a + (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    hcont.isBigO_one ℝ
  have hmul : (fun δθ ↦
      (R (θ₀ + δθ) a - (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a)) *
        (R (θ₀ + δθ) a + (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a))) =O[𝓝 0]
      (fun δθ ↦ ‖δθ‖ ^ 2 * (1 : ℝ)) := h1.mul h2
  refine hmul.congr' (Eventually.of_forall fun δθ ↦ ?_) (Eventually.of_forall fun δθ ↦ ?_)
  · ring
  · simp

/-- Second-order $O(\|\delta\theta\|^2)$ Taylor remainder bound for a finite sum of squared
residuals around `θ₀`. -/
theorem sum_sq_taylor_isBigO {α : Type*} [Fintype α] {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} (hR : ∀ a, ContDiffAt ℝ 2 (fun θ ↦ R θ a) θ₀) :
    (fun δθ ↦ (∑ a, (R (θ₀ + δθ) a) ^ 2) - linearizedRegLoss R θ₀ δθ) =O[𝓝 0]
      (fun δθ ↦ ‖δθ‖ ^ 2) := by
  have hsum : (fun δθ ↦ ∑ a : α,
      ((R (θ₀ + δθ) a) ^ 2 - (R θ₀ a + (lossJacobian R θ₀ *ᵥ δθ) a) ^ 2)) =O[𝓝 0]
      (fun δθ ↦ ‖δθ‖ ^ 2) :=
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun a _ ↦
      sq_residual_taylor_isBigO (hR a)).congr_left
      fun δθ ↦ Finset.sum_apply δθ Finset.univ _
  exact hsum.congr_left fun δθ ↦ by rw [linearizedRegLoss_def, Finset.sum_sub_distrib]

/-- Second-order $O(\|\delta\theta\|^2)$ Taylor remainder bound for the regression loss
`regLoss f g (θ₀ + δθ)` around `θ₀`. -/
theorem regLoss_taylor_isBigO {α : Type*} [Fintype α] {N : ℕ} {f : (Fin N → ℝ) → α → ℝ}
    (g : α → ℝ) {θ₀ : Fin N → ℝ} (hf : ∀ a, ContDiffAt ℝ 2 (fun θ ↦ f θ a) θ₀) :
    (fun δθ ↦ regLoss f g (θ₀ + δθ) - linearizedRegLoss (regResidual f g) θ₀ δθ) =O[𝓝 0]
      (fun δθ ↦ ‖δθ‖ ^ 2) := by
  have hres : ∀ a, ContDiffAt ℝ 2 (fun θ ↦ regResidual f g θ a) θ₀ := fun a ↦
    (hf a).sub contDiffAt_const
  simpa only [regLoss_def] using sum_sq_taylor_isBigO hres

/-- Directional derivative of a sum of squared residuals:
`fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀ v = 2 * (v ⬝ᵥ ((lossJacobian R θ₀)ᵀ *ᵥ R θ₀))`. -/
theorem sum_sq_fderiv_apply {α : Type*} [Fintype α] {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) (v : Fin N → ℝ) :
    fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀ v =
      2 * (v ⬝ᵥ ((lossJacobian R θ₀)ᵀ *ᵥ R θ₀)) := by
  have hfderiv : HasFDerivAt (fun θ ↦ ∑ a, (R θ a) ^ 2)
      (∑ a : α, (2 * R θ₀ a) • fderiv ℝ (fun θ ↦ R θ a) θ₀) θ₀ := by
    refine HasFDerivAt.fun_sum fun a _ ↦ ?_
    convert (hR a).hasFDerivAt.pow 2 using 1
    simp
  rw [hfderiv.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, fderiv_apply_eq_mulVec, dotProduct,
    Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coordinate gradient of a sum of squared residuals:
`fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀ (Pi.single i 1) = 2 * ((lossJacobian R θ₀)ᵀ *ᵥ R θ₀) i`. -/
theorem sum_sq_fderiv_eq {α : Type*} [Fintype α] {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    {θ₀ : Fin N → ℝ} (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) (i : Fin N) :
    fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀ (Pi.single i 1) =
      2 * ((lossJacobian R θ₀)ᵀ *ᵥ R θ₀) i := by
  rw [sum_sq_fderiv_apply hR, single_dotProduct, one_mul]

/-- Directional derivative of `regLoss`:
`fderiv ℝ (regLoss f g) θ₀ v = 2 * (v ⬝ᵥ ((lossJacobian f θ₀)ᵀ *ᵥ regResidual f g θ₀))`. -/
theorem regLoss_fderiv_apply {α : Type*} [Fintype α] {N : ℕ} {f : (Fin N → ℝ) → α → ℝ}
    (g : α → ℝ) {θ₀ : Fin N → ℝ} (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀)
    (v : Fin N → ℝ) :
    fderiv ℝ (regLoss f g) θ₀ v =
      2 * (v ⬝ᵥ ((lossJacobian f θ₀)ᵀ *ᵥ regResidual f g θ₀)) := by
  have hres : ∀ a, DifferentiableAt ℝ (fun θ ↦ regResidual f g θ a) θ₀ := fun a ↦
    (hf a).sub_const (g a)
  have hfn : regLoss f g = fun θ ↦ ∑ a, regResidual f g θ a ^ 2 := funext fun _ ↦ regLoss_def f g _
  rw [hfn, sum_sq_fderiv_apply hres v, lossJacobian_regResidual_eq]

/-- Exact gradient formula $\nabla L(\theta_0) = 2 M^\top \mathcal{R}(\theta_0)$ for
`regLoss`:
`fderiv ℝ (regLoss f g) θ₀ (Pi.single i 1) = 2 * ((lossJacobian f θ₀)ᵀ *ᵥ regResidual f g θ₀) i`. -/
theorem regLoss_fderiv_eq {α : Type*} [Fintype α] {N : ℕ} {f : (Fin N → ℝ) → α → ℝ}
    (g : α → ℝ) {θ₀ : Fin N → ℝ} (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀)
    (i : Fin N) :
    fderiv ℝ (regLoss f g) θ₀ (Pi.single i 1) =
      2 * ((lossJacobian f θ₀)ᵀ *ᵥ regResidual f g θ₀) i := by
  rw [regLoss_fderiv_apply g hf, single_dotProduct, one_mul]

end TaylorAndGradient

/-! ### 3. Sven update step, minimum-norm linearized optimality, and descent -/

section SvenUpdateAndDescent

/-- Sven parameter increment `(-η) • (svenTruncPinv M k rtol *ᵥ r)` computed from Jacobian `M`,
residual vector `r`, rank cap `k`, relative tolerance `rtol`, and learning rate `η`. -/
noncomputable def svenStepVec {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol η : ℝ) : Fin N → ℝ :=
  (-η) • (svenTruncPinv M k rtol *ᵥ r)

/-- Definitional formula for `svenStepVec`. -/
theorem svenStepVec_def {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol η : ℝ) :
    svenStepVec M r k rtol η = (-η) • (svenTruncPinv M k rtol *ᵥ r) := rfl

/-- At zero learning rate `η = 0`, `svenStepVec` vanishes. -/
@[simp, grind =]
theorem svenStepVec_zero_lr {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol : ℝ) :
    svenStepVec M r k rtol 0 = 0 := by
  rw [svenStepVec_def, neg_zero, zero_smul]

/-- For zero residual vector `r = 0`, `svenStepVec` vanishes. -/
@[simp, grind =]
theorem svenStepVec_zero_res {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (k : ℕ) (rtol η : ℝ) :
    svenStepVec M 0 k rtol η = 0 := by
  rw [svenStepVec_def, Matrix.mulVec_zero, smul_zero]

/-- At rank cap `k = 0`, `svenStepVec` vanishes. -/
@[simp, grind =]
theorem svenStepVec_zero_rank {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (rtol η : ℝ) :
    svenStepVec M r 0 rtol η = 0 := by
  rw [svenStepVec_def, svenTruncPinv_zero_rank, Matrix.zero_mulVec, smul_zero]

/-- For the zero Jacobian `M = 0`, `svenStepVec` vanishes. -/
@[simp, grind =]
theorem svenStepVec_zero_matrix {α : Type*} [Fintype α] {N : ℕ}
    (r : α → ℝ) (k : ℕ) (rtol η : ℝ) :
    svenStepVec (0 : Matrix α (Fin N) ℝ) r k rtol η = 0 := by
  rw [svenStepVec_def, svenTruncPinv_zero_matrix, Matrix.zero_mulVec, smul_zero]

/-- Updated parameter vector `θ₀ + svenStepVec M r k rtol η` after one Sven step. -/
noncomputable def svenNextParams {α : Type*} [Fintype α] {N : ℕ}
    (θ₀ : Fin N → ℝ) (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol η : ℝ) :
    Fin N → ℝ :=
  θ₀ + svenStepVec M r k rtol η

/-- Definitional formula for `svenNextParams`. -/
theorem svenNextParams_def {α : Type*} [Fintype α] {N : ℕ}
    (θ₀ : Fin N → ℝ) (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol η : ℝ) :
    svenNextParams θ₀ M r k rtol η = θ₀ + svenStepVec M r k rtol η := rfl

/-- Euclidean space bridge identifying `WithLp.toLp 2 (svenNextParams θ₀ M r k rtol η)` with
`svenUpdate M k rtol η (WithLp.toLp 2 θ₀) (WithLp.toLp 2 r)`. -/
theorem toLp_svenNextParams_eq_svenUpdate {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (θ₀ : Fin N → ℝ) (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol η : ℝ) :
    WithLp.toLp 2 (svenNextParams θ₀ M r k rtol η) =
      svenUpdate M k rtol η (WithLp.toLp 2 θ₀) (WithLp.toLp 2 r) := by
  rw [svenNextParams_def, svenStepVec_def, svenUpdate_def]
  ext i
  simp [Matrix.toLpLin_apply, sub_eq_add_neg]

private lemma sum_sq_add_mulVec_eq_norm_sq {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (δθ : Fin N → ℝ) :
    ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 =
      ‖M.toEuclideanLin (WithLp.toLp 2 δθ) - (-WithLp.toLp 2 r)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.toLpLin_apply]
  ring

private lemma linearized_leastSquares_of_pinv {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) :
    (∀ δθ : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ (-(M.pinv *ᵥ r))) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ) a) ^ 2) ∧
    (∀ δθ : Fin N → ℝ,
      (∀ δθ' : Fin N → ℝ,
        ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ') a) ^ 2) →
      ‖WithLp.toLp 2 (-(M.pinv *ᵥ r))‖ ≤ ‖WithLp.toLp 2 δθ‖ ∧
        (‖WithLp.toLp 2 δθ‖ = ‖WithLp.toLp 2 (-(M.pinv *ᵥ r))‖ → δθ = -(M.pinv *ᵥ r))) := by
  classical
  let δθStar : Fin N → ℝ := -(M.pinv *ᵥ r)
  let b : EuclideanSpace ℝ α := -WithLp.toLp 2 r
  let xStar : EuclideanSpace ℝ (Fin N) := M.pinv.toEuclideanLin b
  have hxStar_eq : xStar = WithLp.toLp 2 δθStar := by
    ext i
    simp [xStar, δθStar, b, Matrix.toLpLin_apply, Matrix.mulVec_neg]
  have hmin : ∀ δθ : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ δθStar) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 := by
    intro δθ
    rw [sum_sq_add_mulVec_eq_norm_sq, sum_sq_add_mulVec_eq_norm_sq, ← hxStar_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.isLeastSquaresSol_pinv M b (WithLp.toLp 2 δθ)) 2
  refine ⟨hmin, fun δθ hδθ ↦ ?_⟩
  have hls : M.IsLeastSquaresSol b (WithLp.toLp 2 δθ) := by
    intro y
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy := hδθ y.ofLp
    rwa [sum_sq_add_mulVec_eq_norm_sq, sum_sq_add_mulVec_eq_norm_sq, WithLp.toLp_ofLp] at hy
  have hnorm : ‖WithLp.toLp 2 δθStar‖ ≤ ‖WithLp.toLp 2 δθ‖ := by
    rw [← hxStar_eq]
    exact Matrix.norm_pinv_toEuclideanLin_le hls
  refine ⟨hnorm, fun heq ↦ ?_⟩
  rw [← hxStar_eq] at heq
  have huniq : WithLp.toLp 2 δθ = xStar := (Matrix.norm_eq_norm_pinv_iff_eq hls).mp heq
  rw [hxStar_eq] at huniq
  exact congrArg WithLp.ofLp huniq

/-- **Minimum-norm least-squares optimality of the un-truncated Sven step.** When `M.rank ≤ k`
and `rtol * (Matrix.toEuclideanLin M).singularValues 0` lies at or below every positive singular
value of `M`, `-(svenTruncPinv M k rtol *ᵥ r)` minimizes `∑ a, (r a + (M *ᵥ δθ) a) ^ 2` over all
`δθ : Fin N → ℝ` and is the unique minimizer of minimum Euclidean norm. -/
theorem linearized_leastSquares_of_full_trunc {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (r : α → ℝ) {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k)
    (hrtol : ∀ s ∈ M.posSingularValueSet,
      rtol * (Matrix.toEuclideanLin M).singularValues 0 ≤ s) :
    (∀ δθ : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ (-(svenTruncPinv M k rtol *ᵥ r))) a) ^ 2 ≤
        ∑ a, (r a + (M *ᵥ δθ) a) ^ 2) ∧
    (∀ δθ : Fin N → ℝ,
      (∀ δθ' : Fin N → ℝ,
        ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ') a) ^ 2) →
      ‖WithLp.toLp 2 (-(svenTruncPinv M k rtol *ᵥ r))‖ ≤ ‖WithLp.toLp 2 δθ‖ ∧
        (‖WithLp.toLp 2 δθ‖ = ‖WithLp.toLp 2 (-(svenTruncPinv M k rtol *ᵥ r))‖ →
          δθ = -(svenTruncPinv M k rtol *ᵥ r))) := by
  rw [svenTruncPinv_eq_pinv_of_rank_le hk hrtol]
  exact linearized_leastSquares_of_pinv M r

/-- Minimum-norm least-squares optimality of `-(svenTruncPinv M k rtol *ᵥ r)` for `M.rank ≤ k`
and nonpositive relative tolerance `rtol ≤ 0`. -/
theorem linearized_leastSquares_of_full_trunc_of_nonpos {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (r : α → ℝ) {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) :
    (∀ δθ : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ (-(svenTruncPinv M k rtol *ᵥ r))) a) ^ 2 ≤
        ∑ a, (r a + (M *ᵥ δθ) a) ^ 2) ∧
    (∀ δθ : Fin N → ℝ,
      (∀ δθ' : Fin N → ℝ,
        ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ') a) ^ 2) →
      ‖WithLp.toLp 2 (-(svenTruncPinv M k rtol *ᵥ r))‖ ≤ ‖WithLp.toLp 2 δθ‖ ∧
        (‖WithLp.toLp 2 δθ‖ = ‖WithLp.toLp 2 (-(svenTruncPinv M k rtol *ᵥ r))‖ →
          δθ = -(svenTruncPinv M k rtol *ᵥ r))) := by
  rw [svenTruncPinv_eq_pinv_of_rank_le_of_nonpos hk hrtol]
  exact linearized_leastSquares_of_pinv M r

/-- Unique existence of the minimum-norm linearized least-squares solution in `Fin N → ℝ`. -/
theorem existsUnique_linearized_leastSquares_of_full_trunc {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) :
    ∃! δθ : Fin N → ℝ,
      (∀ δθ' : Fin N → ℝ,
        ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ') a) ^ 2) ∧
      (∀ δθ' : Fin N → ℝ,
        (∀ δθ'' : Fin N → ℝ,
          ∑ a, (r a + (M *ᵥ δθ') a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ'') a) ^ 2) →
        ‖WithLp.toLp 2 δθ‖ ≤ ‖WithLp.toLp 2 δθ'‖) := by
  obtain ⟨hmin, hnorm⟩ := linearized_leastSquares_of_pinv M r
  refine ⟨-(M.pinv *ᵥ r), ⟨hmin, fun δθ' hδθ' ↦ (hnorm δθ' hδθ').1⟩, ?_⟩
  rintro δθ ⟨hδθ, hmin_norm⟩
  exact (hnorm δθ hδθ).2 (le_antisymm (hmin_norm _ hmin) (hnorm δθ hδθ).1)

/-- **Exact linearized residual annihilation in the over-parametrized / consistent regime.**
When `M.rank ≤ k`, `rtol ≤ 0`, and `r ∈ LinearMap.range M.mulVecLin`, the unit-step update
`-(svenTruncPinv M k rtol *ᵥ r)` solves `r + M *ᵥ δθ = 0` exactly. -/
theorem exact_linear_annihilation_of_mem_range {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} {r : α → ℝ} {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) (hr : r ∈ LinearMap.range M.mulVecLin) :
    r + M *ᵥ (-(svenTruncPinv M k rtol *ᵥ r)) = 0 := by
  obtain ⟨θ, rfl⟩ := hr
  rw [svenTruncPinv_eq_pinv_of_rank_le_of_nonpos hk hrtol]
  change M *ᵥ θ + M *ᵥ (-(M.pinv *ᵥ (M *ᵥ θ))) = 0
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self,
    add_neg_cancel]

/-- **Algebraic inner-product identity for the Sven step.** For any matrix
`M : Matrix α (Fin N) ℝ`, vector `r : α → ℝ`, rank cap `k`, relative tolerance `rtol`, and
learning rate `η`, `svenStepVec M r k rtol η ⬝ᵥ (2 • (Mᵀ *ᵥ r))` equals
`-2 * η * ∑ a, ((M * svenTruncPinv M k rtol) *ᵥ r) a ^ 2`. -/
theorem svenStepVec_dotProduct_grad {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (k : ℕ) (rtol η : ℝ) :
    svenStepVec M r k rtol η ⬝ᵥ (2 • (Mᵀ *ᵥ r)) =
      -2 * η * ∑ a, ((M * svenTruncPinv M k rtol) *ᵥ r) a ^ 2 := by
  let Q := svenTruncPinv M k rtol
  let P := M * Q
  have houter : Q * M * Q = Q := svenTruncPinv_mul_self_mul_svenTruncPinv M k rtol
  have hsymm : Pᵀ = P := (isSymm_mul_svenTruncPinv M k rtol).eq
  have hidem : P * P = P := by
    dsimp [P]
    calc (M * Q) * (M * Q) = M * (Q * M * Q) := by simp only [Matrix.mul_assoc]
      _ = M * Q := by rw [houter]
  have hquad : (Q *ᵥ r) ⬝ᵥ (Mᵀ *ᵥ r) = ∑ a, (P *ᵥ r) a ^ 2 := by
    calc (Q *ᵥ r) ⬝ᵥ (Mᵀ *ᵥ r)
        = ((Q *ᵥ r) ᵥ* Mᵀ) ⬝ᵥ r := Matrix.dotProduct_mulVec _ _ _
      _ = (M *ᵥ (Q *ᵥ r)) ⬝ᵥ r := by rw [Matrix.vecMul_transpose]
      _ = (P *ᵥ r) ⬝ᵥ r := by rw [Matrix.mulVec_mulVec]
      _ = ((P * P) *ᵥ r) ⬝ᵥ r := by rw [hidem]
      _ = (P *ᵥ (P *ᵥ r)) ⬝ᵥ r := by rw [Matrix.mulVec_mulVec]
      _ = ((P *ᵥ r) ᵥ* Pᵀ) ⬝ᵥ r := by rw [Matrix.vecMul_transpose]
      _ = (P *ᵥ r) ⬝ᵥ (Pᵀ *ᵥ r) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (P *ᵥ r) ⬝ᵥ (P *ᵥ r) := by rw [hsymm]
      _ = ∑ a, (P *ᵥ r) a ^ 2 := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun a _ ↦ (sq _).symm
  rw [svenStepVec_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  change (-η) * (2 * ((Q *ᵥ r) ⬝ᵥ (Mᵀ *ᵥ r))) = -2 * η * ∑ a, (P *ᵥ r) a ^ 2
  rw [hquad]
  ring

/-- **Exact directional derivative along the Sven update step.** Under pointwise differentiability
of `R`, the directional derivative of `θ ↦ ∑ a, (R θ a) ^ 2` along
`svenStepVec (lossJacobian R θ₀) (R θ₀) k rtol η` equals
`-2 * η * ∑ a, (((lossJacobian R θ₀) * svenTruncPinv (lossJacobian R θ₀) k rtol) *ᵥ R θ₀) a ^ 2`. -/
theorem directionalDeriv_svenStepVec_eq {α : Type*} [Fintype α] {N : ℕ}
    {R : (Fin N → ℝ) → α → ℝ} {θ₀ : Fin N → ℝ}
    (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) (k : ℕ) (rtol η : ℝ) :
    fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀
        (svenStepVec (lossJacobian R θ₀) (R θ₀) k rtol η) =
      -2 * η * ∑ a, (((lossJacobian R θ₀) *
        svenTruncPinv (lossJacobian R θ₀) k rtol) *ᵥ R θ₀) a ^ 2 := by
  rw [sum_sq_fderiv_apply hR,
    ← svenStepVec_dotProduct_grad (lossJacobian R θ₀) (R θ₀) k rtol η,
    dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]

/-- **Monotonic first-order descent for arbitrary truncation rank `k` and tolerance `rtol`.**
For any `0 ≤ η`, the directional derivative of `θ ↦ ∑ a, (R θ a) ^ 2` along the Sven step is
nonpositive (`≤ 0`). -/
theorem directionalDeriv_svenStepVec_nonpos {α : Type*} [Fintype α] {N : ℕ}
    {R : (Fin N → ℝ) → α → ℝ} {θ₀ : Fin N → ℝ}
    (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀)
    (k : ℕ) (rtol : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀
        (svenStepVec (lossJacobian R θ₀) (R θ₀) k rtol η) ≤ 0 := by
  rw [directionalDeriv_svenStepVec_eq hR k rtol η]
  have hsum : 0 ≤ ∑ a, (((lossJacobian R θ₀) *
      svenTruncPinv (lossJacobian R θ₀) k rtol) *ᵥ R θ₀) a ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- **Strict first-order descent for nonzero Sven updates.** When `0 < η` and the truncated
pseudoinverse update `svenTruncPinv (lossJacobian R θ₀) k rtol *ᵥ R θ₀` is nonzero, the
directional derivative of `θ ↦ ∑ a, (R θ a) ^ 2` along the Sven step is strictly negative
(`< 0`). -/
theorem directionalDeriv_svenStepVec_neg {α : Type*} [Fintype α] {N : ℕ}
    {R : (Fin N → ℝ) → α → ℝ} {θ₀ : Fin N → ℝ}
    (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀)
    (k : ℕ) (rtol : ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : svenTruncPinv (lossJacobian R θ₀) k rtol *ᵥ R θ₀ ≠ 0) :
    fderiv ℝ (fun θ ↦ ∑ a, (R θ a) ^ 2) θ₀
        (svenStepVec (lossJacobian R θ₀) (R θ₀) k rtol η) < 0 := by
  rw [directionalDeriv_svenStepVec_eq hR k rtol η]
  let M := lossJacobian R θ₀
  let r := R θ₀
  have hPr : (M * svenTruncPinv M k rtol) *ᵥ r ≠ 0 := by
    intro hzero
    apply hstep
    calc svenTruncPinv M k rtol *ᵥ r
        = (svenTruncPinv M k rtol * M * svenTruncPinv M k rtol) *ᵥ r := by
          rw [svenTruncPinv_mul_self_mul_svenTruncPinv]
      _ = svenTruncPinv M k rtol *ᵥ ((M * svenTruncPinv M k rtol) *ᵥ r) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hPr
  have hterm_pos : 0 < ((M * svenTruncPinv M k rtol) *ᵥ r) a₀ ^ 2 := sq_pos_of_ne_zero ha₀
  have hsum_pos : 0 < ∑ a, ((M * svenTruncPinv M k rtol) *ᵥ r) a ^ 2 :=
    Finset.sum_pos' (fun a _ ↦ sq_nonneg _) ⟨a₀, Finset.mem_univ a₀, hterm_pos⟩
  nlinarith

/-- Exact directional derivative of `regLoss` along the Sven update step. -/
theorem regLoss_directionalDeriv_svenStepVec_eq {α : Type*} [Fintype α] {N : ℕ}
    {f : (Fin N → ℝ) → α → ℝ} (g : α → ℝ) {θ₀ : Fin N → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀) (k : ℕ) (rtol η : ℝ) :
    fderiv ℝ (regLoss f g) θ₀
        (svenStepVec (lossJacobian f θ₀) (regResidual f g θ₀) k rtol η) =
      -2 * η * ∑ a, (((lossJacobian f θ₀) *
        svenTruncPinv (lossJacobian f θ₀) k rtol) *ᵥ regResidual f g θ₀) a ^ 2 := by
  have hres : ∀ a, DifferentiableAt ℝ (fun θ ↦ regResidual f g θ a) θ₀ := fun a ↦
    (hf a).sub_const (g a)
  have hfn : regLoss f g = fun θ ↦ ∑ a, regResidual f g θ a ^ 2 := funext fun _ ↦ regLoss_def f g _
  rw [hfn, ← lossJacobian_regResidual_eq f g θ₀, directionalDeriv_svenStepVec_eq hres k rtol η,
    lossJacobian_regResidual_eq]

/-- Monotonic first-order descent of `regLoss` along the Sven update step for `0 ≤ η`. -/
theorem regLoss_directionalDeriv_svenStepVec_nonpos {α : Type*} [Fintype α] {N : ℕ}
    {f : (Fin N → ℝ) → α → ℝ} (g : α → ℝ) {θ₀ : Fin N → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀)
    (k : ℕ) (rtol : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    fderiv ℝ (regLoss f g) θ₀
        (svenStepVec (lossJacobian f θ₀) (regResidual f g θ₀) k rtol η) ≤ 0 := by
  have hres : ∀ a, DifferentiableAt ℝ (fun θ ↦ regResidual f g θ a) θ₀ := fun a ↦
    (hf a).sub_const (g a)
  have hfn : regLoss f g = fun θ ↦ ∑ a, regResidual f g θ a ^ 2 := funext fun _ ↦ regLoss_def f g _
  rw [hfn, ← lossJacobian_regResidual_eq f g θ₀]
  exact directionalDeriv_svenStepVec_nonpos hres k rtol hη

/-- Strict first-order descent of `regLoss` along the Sven update step for `0 < η` and
nonzero truncated pseudoinverse step. -/
theorem regLoss_directionalDeriv_svenStepVec_neg {α : Type*} [Fintype α] {N : ℕ}
    {f : (Fin N → ℝ) → α → ℝ} (g : α → ℝ) {θ₀ : Fin N → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀)
    (k : ℕ) (rtol : ℝ) {η : ℝ} (hη : 0 < η)
    (hstep : svenTruncPinv (lossJacobian f θ₀) k rtol *ᵥ regResidual f g θ₀ ≠ 0) :
    fderiv ℝ (regLoss f g) θ₀
        (svenStepVec (lossJacobian f θ₀) (regResidual f g θ₀) k rtol η) < 0 := by
  have hres : ∀ a, DifferentiableAt ℝ (fun θ ↦ regResidual f g θ a) θ₀ := fun a ↦
    (hf a).sub_const (g a)
  have hstep' : svenTruncPinv (lossJacobian (regResidual f g) θ₀) k rtol *ᵥ
      regResidual f g θ₀ ≠ 0 := by
    rwa [lossJacobian_regResidual_eq]
  have hfn : regLoss f g = fun θ ↦ ∑ a, regResidual f g θ a ^ 2 := funext fun _ ↦ regLoss_def f g _
  rw [hfn, ← lossJacobian_regResidual_eq f g θ₀]
  exact directionalDeriv_svenStepVec_neg hres k rtol hη hstep'

end SvenUpdateAndDescent

/-! ### 4. Generalized $\kappa$-effective residuals and non-degenerate witness -/

section KappaEffectiveResiduals

/-- Generalized $\kappa$-effective residual `(ℓ a θ) ^ (κ / 2)` for a component loss `ℓ` and
exponent `κ : ℝ`. -/
noncomputable def effResidual {α : Type*} {N : ℕ} (ℓ : α → (Fin N → ℝ) → ℝ)
    (κ : ℝ) (θ : Fin N → ℝ) (a : α) : ℝ :=
  (ℓ a θ) ^ (κ / 2)

/-- Definitional formula for `effResidual`. -/
theorem effResidual_def {α : Type*} {N : ℕ} (ℓ : α → (Fin N → ℝ) → ℝ)
    (κ : ℝ) (θ : Fin N → ℝ) (a : α) :
    effResidual ℓ κ θ a = (ℓ a θ) ^ (κ / 2) := rfl

/-- Pointwise evaluation of `effResidual`. -/
@[simp, grind =]
theorem effResidual_apply {α : Type*} {N : ℕ} (ℓ : α → (Fin N → ℝ) → ℝ)
    (κ : ℝ) (θ : Fin N → ℝ) (a : α) :
    effResidual ℓ κ θ a = (ℓ a θ) ^ (κ / 2) := rfl

/-- At `κ = 1`, the squared effective residual `(effResidual ℓ 1 θ a) ^ 2` recovers `ℓ a θ`
whenever `0 ≤ ℓ a θ`. -/
theorem effResidual_one_sq {α : Type*} {N : ℕ} {ℓ : α → (Fin N → ℝ) → ℝ}
    {θ : Fin N → ℝ} {a : α} (hℓ : 0 ≤ ℓ a θ) :
    (effResidual ℓ 1 θ a) ^ 2 = ℓ a θ := by
  rw [effResidual_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hℓ]

/-- At `κ = 1`, summing `(effResidual ℓ 1 θ a) ^ 2` over `a` recovers `totalLoss ℓ θ` when every
component loss is nonnegative. -/
theorem sum_effResidual_one_sq {α : Type*} [Fintype α] {N : ℕ}
    {ℓ : α → (Fin N → ℝ) → ℝ} {θ : Fin N → ℝ} (hℓ : ∀ a, 0 ≤ ℓ a θ) :
    ∑ a, (effResidual ℓ 1 θ a) ^ 2 = totalLoss ℓ θ := by
  rw [totalLoss_def]
  exact Finset.sum_congr rfl fun a _ ↦ effResidual_one_sq (hℓ a)

/-- At `κ = 2`, the effective residual `effResidual ℓ 2 θ a` equals `ℓ a θ` directly. -/
theorem effResidual_two {α : Type*} {N : ℕ} (ℓ : α → (Fin N → ℝ) → ℝ)
    (θ : Fin N → ℝ) (a : α) :
    effResidual ℓ 2 θ a = ℓ a θ := by
  rw [effResidual_def, div_self two_ne_zero, Real.rpow_one]

/-- Power-inversion identity: for `0 ≤ ℓ a θ` and `κ ≠ 0`,
`(effResidual ℓ κ θ a) ^ (2 / κ) = ℓ a θ`. -/
theorem effResidual_rpow_inv {α : Type*} {N : ℕ} {ℓ : α → (Fin N → ℝ) → ℝ}
    {κ : ℝ} {θ : Fin N → ℝ} {a : α} (hℓ : 0 ≤ ℓ a θ) (hκ : κ ≠ 0) :
    (effResidual ℓ κ θ a) ^ (2 / κ) = ℓ a θ := by
  have hexp : κ / 2 * (2 / κ) = 1 := by field_simp
  rw [effResidual_def, ← Real.rpow_mul hℓ, hexp, Real.rpow_one]

/-- Generalized $L_{2/\kappa}$ loss decomposition: for `0 ≤ ℓ a θ` and `κ ≠ 0`,
`totalLoss ℓ θ = ∑ a, (effResidual ℓ κ θ a) ^ (2 / κ)`. -/
theorem totalLoss_eq_sum_effResidual_rpow {α : Type*} [Fintype α] {N : ℕ}
    {ℓ : α → (Fin N → ℝ) → ℝ} {κ : ℝ} {θ : Fin N → ℝ}
    (hℓ : ∀ a, 0 ≤ ℓ a θ) (hκ : κ ≠ 0) :
    totalLoss ℓ θ = ∑ a, (effResidual ℓ κ θ a) ^ (2 / κ) := by
  rw [totalLoss_def]
  exact Finset.sum_congr rfl fun a _ ↦ (effResidual_rpow_inv (hℓ a) hκ).symm

/-- Jacobian of the $\kappa$-effective residual `fun θ a ↦ |R θ a| ^ κ` associated with
signed residuals `R`. -/
noncomputable def effJacobian {α : Type*} {N : ℕ} (R : (Fin N → ℝ) → α → ℝ)
    (κ : ℝ) (θ₀ : Fin N → ℝ) : Matrix α (Fin N) ℝ :=
  lossJacobian (fun θ a ↦ |R θ a| ^ κ) θ₀

/-- Definitional formula for `effJacobian`. -/
theorem effJacobian_def {α : Type*} {N : ℕ} (R : (Fin N → ℝ) → α → ℝ)
    (κ : ℝ) (θ₀ : Fin N → ℝ) :
    effJacobian R κ θ₀ = lossJacobian (fun θ a ↦ |R θ a| ^ κ) θ₀ := rfl

/-- Chain-rule entrywise formula for `effJacobian` at any nonzero residual `R θ₀ a ≠ 0`:
`effJacobian R κ θ₀ a i =`
`κ * |R θ₀ a| ^ (κ - 1) * (if 0 ≤ R θ₀ a then 1 else -1) * lossJacobian R θ₀ a i`. -/
theorem effJacobian_apply_of_ne_zero {α : Type*} {N : ℕ} {R : (Fin N → ℝ) → α → ℝ}
    (κ : ℝ) {θ₀ : Fin N → ℝ} {a : α}
    (hR : DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) (hne : R θ₀ a ≠ 0) (i : Fin N) :
    effJacobian R κ θ₀ a i =
      κ * |R θ₀ a| ^ (κ - 1) * (if 0 ≤ R θ₀ a then 1 else -1) * lossJacobian R θ₀ a i := by
  rw [effJacobian_def, lossJacobian_apply, lossJacobian_apply]
  rcases hne.lt_or_gt with hneg | hpos
  · have hnotle : ¬ (0 ≤ R θ₀ a) := not_le.mpr hneg
    have habs_eq : |R θ₀ a| = -R θ₀ a := abs_of_neg hneg
    have hev : (fun θ ↦ |R θ a| ^ κ) =ᶠ[𝓝 θ₀] (fun θ ↦ (-R θ a) ^ κ) := by
      filter_upwards [hR.continuousAt.eventually (Iio_mem_nhds hneg)] with θ hθ
      rw [abs_of_neg hθ]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ κ) (κ * (-R θ₀ a) ^ (κ - 1)) (-R θ₀ a) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hne))
    have hfderiv : HasFDerivAt (fun θ ↦ |R θ a| ^ κ)
        ((κ * (-R θ₀ a) ^ (κ - 1)) • (-fderiv ℝ (fun θ ↦ R θ a) θ₀)) θ₀ :=
      (hpow.comp_hasFDerivAt (h₂ := fun u : ℝ ↦ u ^ κ) θ₀ hR.hasFDerivAt.neg).congr_of_eventuallyEq
        hev
    rw [hfderiv.fderiv, habs_eq]
    simp only [smul_apply, neg_apply, smul_eq_mul, hnotle, ↓reduceIte]
    ring
  · have hle : 0 ≤ R θ₀ a := hpos.le
    have habs_eq : |R θ₀ a| = R θ₀ a := abs_of_pos hpos
    have hev : (fun θ ↦ |R θ a| ^ κ) =ᶠ[𝓝 θ₀] (fun θ ↦ (R θ a) ^ κ) := by
      filter_upwards [hR.continuousAt.eventually (Ioi_mem_nhds hpos)] with θ hθ
      rw [abs_of_pos hθ]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ κ) (κ * (R θ₀ a) ^ (κ - 1)) (R θ₀ a) :=
      Real.hasDerivAt_rpow_const (Or.inl hne)
    have hfderiv : HasFDerivAt (fun θ ↦ |R θ a| ^ κ)
        ((κ * (R θ₀ a) ^ (κ - 1)) • fderiv ℝ (fun θ ↦ R θ a) θ₀) θ₀ :=
      (hpow.comp_hasFDerivAt (h₂ := fun u : ℝ ↦ u ^ κ) θ₀ hR.hasFDerivAt).congr_of_eventuallyEq hev
    rw [hfderiv.fderiv, habs_eq]
    simp only [smul_apply, smul_eq_mul, hle, ↓reduceIte]
    ring

/-- Non-degenerate rectangular `Fin 3 × Fin 2` witness jointly verifying the exact loss gradient
`regLoss_fderiv_eq`, strict first-order descent `directionalDeriv_svenStepVec_neg`
under rank-`1` truncation (`k = 1`, `rtol = 1 / 4`), $\kappa$-effective residual inversion
`effResidual_rpow_inv`, and signed chain-rule entry `effJacobian_apply_of_ne_zero`. -/
theorem svenUpdate_witness_fin_three_two :
    let f : (Fin 2 → ℝ) → Fin 3 → ℝ := fun θ ↦ ![2 * θ 0, θ 1, 1]
    let g : Fin 3 → ℝ := ![0, 4, 0]
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
    let ℓ : Fin 3 → (Fin 2 → ℝ) → ℝ := fun a θ ↦ (regResidual f g θ a) ^ 2
    lossJacobian f θ₀ = M ∧
      regLoss f g θ₀ = 14 ∧
      fderiv ℝ (regLoss f g) θ₀ (Pi.single 0 1) = 8 ∧
      fderiv ℝ (regLoss f g) θ₀ (Pi.single 1 1) = -6 ∧
      fderiv ℝ (fun θ ↦ ∑ a, (regResidual f g θ a) ^ 2) θ₀
          (svenStepVec (lossJacobian (regResidual f g) θ₀) (regResidual f g θ₀) 1 (1 / 4) (1 / 2)) =
        -4 ∧
      fderiv ℝ (fun θ ↦ ∑ a, (regResidual f g θ a) ^ 2) θ₀
          (svenStepVec (lossJacobian (regResidual f g) θ₀) (regResidual f g θ₀) 1 (1 / 4) (1 / 2)) <
        0 ∧
      (∀ (a : Fin 3) {κ : ℝ}, κ ≠ 0 → (effResidual ℓ κ θ₀ a) ^ (2 / κ) = ℓ a θ₀) ∧
      effJacobian (regResidual f g) 3 θ₀ 1 1 = -27 ∧
      (M *ᵥ ![2, -3]) + M *ᵥ (-(svenTruncPinv M 2 0 *ᵥ (M *ᵥ ![2, -3]))) = 0 := by
  intro f g θ₀ M ℓ
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hf0 : HasFDerivAt (fun θ ↦ f θ 0) ((2 : ℝ) • p₀) θ₀ := by
    have h0 : (fun θ : Fin 2 → ℝ ↦ f θ 0) = fun θ ↦ 2 * p₀ θ := rfl
    rw [h0]
    exact p₀.hasFDerivAt.const_mul (2 : ℝ)
  have hf1 : HasFDerivAt (fun θ ↦ f θ 1) p₁ θ₀ := by
    have h1 : (fun θ : Fin 2 → ℝ ↦ f θ 1) = p₁ := rfl
    rw [h1]
    exact p₁.hasFDerivAt
  have hf2 : HasFDerivAt (fun θ ↦ f θ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) θ₀ := by
    have h2 : (fun θ : Fin 2 → ℝ ↦ f θ 2) = fun _ ↦ 1 := rfl
    rw [h2]
    exact hasFDerivAt_const (1 : ℝ) θ₀
  have hfdiff : ∀ a : Fin 3, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀ := fun a ↦ by
    fin_cases a
    · exact hf0.differentiableAt
    · exact hf1.differentiableAt
    · exact hf2.differentiableAt
  have hjac : lossJacobian f θ₀ = M := by
    ext a i
    fin_cases a <;> fin_cases i <;>
      simp [lossJacobian_apply, M, hf0.fderiv, hf1.fderiv, hf2.fderiv, p₀, p₁]
  have hres0 : regResidual f g θ₀ 0 = 2 := by simp [regResidual_apply, f, g, θ₀]
  have hres1 : regResidual f g θ₀ 1 = -3 := by simp [regResidual_apply, f, g, θ₀]; norm_num
  have hres2 : regResidual f g θ₀ 2 = 1 := by simp [regResidual_apply, f, g, θ₀]
  have hloss : regLoss f g θ₀ = 14 := by
    rw [regLoss_def, Fin.sum_univ_three, hres0, hres1, hres2]
    norm_num
  have hg0 : fderiv ℝ (regLoss f g) θ₀ (Pi.single 0 1) = 8 := by
    rw [regLoss_fderiv_eq g hfdiff 0, hjac]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f, g, θ₀]
    norm_num
  have hg1 : fderiv ℝ (regLoss f g) θ₀ (Pi.single 1 1) = -6 := by
    rw [regLoss_fderiv_eq g hfdiff 1, hjac]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f, g, θ₀]
    norm_num
  obtain ⟨_, _, hpinv1, _, _, _, _, _⟩ := svenTrunc_witness_fin_three_two
  have hres_diff : ∀ a : Fin 3, DifferentiableAt ℝ (fun θ ↦ regResidual f g θ a) θ₀ := fun a ↦
    (hfdiff a).sub_const (g a)
  have hstep_val :
      svenTruncPinv (lossJacobian (regResidual f g) θ₀) 1 (1 / 4) *ᵥ regResidual f g θ₀ =
        ![(1 : ℝ), 0] := by
    rw [lossJacobian_regResidual_eq, hjac, hpinv1]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, f, g, θ₀]
  have hstep_ne :
      svenTruncPinv (lossJacobian (regResidual f g) θ₀) 1 (1 / 4) *ᵥ regResidual f g θ₀ ≠ 0 := by
    rw [hstep_val]
    intro h0
    have h00 := congr_fun h0 0
    simp at h00
  have hdir_val :
      fderiv ℝ (fun θ ↦ ∑ a, (regResidual f g θ a) ^ 2) θ₀
          (svenStepVec (lossJacobian (regResidual f g) θ₀) (regResidual f g θ₀) 1 (1 / 4) (1 / 2)) =
        -4 := by
    rw [directionalDeriv_svenStepVec_eq hres_diff 1 (1 / 4) (1 / 2), lossJacobian_regResidual_eq,
      hjac, ← Matrix.mulVec_mulVec, hpinv1]
    have hproj :
        (Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]] *
          Matrix.of ![![(2 : ℝ)⁻¹, 0, 0], ![0, 0, 0]]) *ᵥ regResidual f g θ₀ = ![2, 0, 0] := by
      ext a
      fin_cases a <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
          f, g, θ₀]
    rw [show M = Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]] from rfl, Matrix.mulVec_mulVec,
      hproj, Fin.sum_univ_three]
    norm_num
  have hdir_neg :
      fderiv ℝ (fun θ ↦ ∑ a, (regResidual f g θ a) ^ 2) θ₀
          (svenStepVec (lossJacobian (regResidual f g) θ₀) (regResidual f g θ₀) 1 (1 / 4) (1 / 2)) <
        0 :=
    directionalDeriv_svenStepVec_neg hres_diff 1 (1 / 4) (by norm_num) hstep_ne
  have heff_inv : ∀ (a : Fin 3) {κ : ℝ}, κ ≠ 0 → (effResidual ℓ κ θ₀ a) ^ (2 / κ) = ℓ a θ₀ :=
    fun a _ hκ ↦ effResidual_rpow_inv (sq_nonneg _) hκ
  have heff_jac : effJacobian (regResidual f g) 3 θ₀ 1 1 = -27 := by
    have hne1 : regResidual f g θ₀ 1 ≠ 0 := by rw [hres1]; norm_num
    rw [effJacobian_apply_of_ne_zero 3 (hres_diff 1) hne1 1, lossJacobian_regResidual_eq, hjac,
      hres1]
    simp [M]
    norm_num
  have hann : (M *ᵥ ![2, -3]) + M *ᵥ (-(svenTruncPinv M 2 0 *ᵥ (M *ᵥ ![2, -3]))) = 0 :=
    exact_linear_annihilation_of_mem_range (by simpa using M.rank_le_card_width) (le_refl 0)
      ⟨![2, -3], rfl⟩
  exact ⟨hjac, hloss, hg0, hg1, hdir_val, hdir_neg, heff_inv, heff_jac, hann⟩

end KappaEffectiveResiduals

end Papers.arxiv_2604_01279
