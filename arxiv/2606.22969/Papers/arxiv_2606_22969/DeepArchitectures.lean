module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Trede, Charlotte Ricarda Doll, Elias
   Weber, Daniel Durstewitz, "Topological Out-of-Domain Generalization in Dynamical Systems
   Reconstruction", arXiv:2606.22969 (v1), https://arxiv.org/abs/2606.22969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_22969.ScalingEntanglement
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Deeper Hidden-Layer Architectures, shPLRNN, and Feature Splitting

This module formalizes Appendices B, C, and D of `arXiv:2606.22969v1`:

1. **Single-hidden-layer DSR models**: `hiddenDsrLayer`, `affineHiddenDsrLayer`,
   `hiddenDsrJacobian`, `affineHiddenDsrJacobian`, and exact chain-rule spatial Fréchet
   derivative (`hasFDerivAt_hiddenDsrLayer`, `hasFDerivAt_affineHiddenDsrLayer`).
2. **Piecewise-linear linear-subregion analysis (`\label{appx:feature_scalings}`,
   lines 349–366)**: closed-form fixed point and equilibrium formulas (`linearSubregionRnnFP`,
   `linearSubregionNodeEq`), quadratic `Θ(l^2)` Jacobian scaling
   (`affineLinearSubregionJacobian_eq_quad`, `norm_affineLinearSubregionJacobian_isTheta_sq`),
   and `O(1)` asymptotic fixed-point saturation.
3. **Smooth bounded hidden-layer Neural ODEs (`\label{eq:appxD_smooth_dzstardl}`,
   lines 367–392)**: feature partial derivative `hiddenDsrFeatureDeriv` (also Appendix C Eq.
   (18)), implicit equilibrium derivative
   `hasDerivAt_hiddenNode_equilibrium`, quadratic coercivity bound `‖dz*/dl‖ ≤ C / l^2`, and
   `O(1)` integral bound `hiddenNode_equilibrium_isBigO_one`, together with `Real.tanh` bounds.
4. **Shallow piecewise-linear RNN (`shPLRNN`, lines 420–452) and
   feature splitting**: `shPlrnnLayer`, `shPlrnnJacobian`, `hasFDerivAt_shPlrnnLayer`,
   `splitHiddenDsrLayer`, `splitShPlrnnLayer`, proof that `h₁ ∈ P_pos` (`∂J/∂h₁ = 0`) while
   `h₂ ∉ P_pos` across the ReLU switching threshold (`shPlrnnJacobian_h2_sensitivity`,
   documenting the `h₂(l_pos)` subscript typo in `main.tex:447` in `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2606_22969.hiddenDsrLayer`, `Papers.arxiv_2606_22969.affineHiddenDsrLayer`,
  `Papers.arxiv_2606_22969.hiddenDsrJacobian`,
  `Papers.arxiv_2606_22969.affineHiddenDsrJacobian`,
  `Papers.arxiv_2606_22969.hasFDerivAt_hiddenDsrLayer`
* `Papers.arxiv_2606_22969.linearSubregionRnnFP`,
  `Papers.arxiv_2606_22969.linearSubregionNodeEq`,
  `Papers.arxiv_2606_22969.norm_affineLinearSubregionJacobian_isTheta_sq`
* `Papers.arxiv_2606_22969.hiddenDsrFeatureDeriv`,
  `Papers.arxiv_2606_22969.hasDerivAt_hiddenNode_equilibrium`,
  `Papers.arxiv_2606_22969.hiddenNode_equilibrium_isBigO_one`
* `Papers.arxiv_2606_22969.shPlrnnLayer`, `Papers.arxiv_2606_22969.shPlrnnJacobian`,
  `Papers.arxiv_2606_22969.hasFDerivAt_shPlrnnLayer`,
  `Papers.arxiv_2606_22969.splitHiddenDsrLayer`,
  `Papers.arxiv_2606_22969.splitShPlrnnLayer`,
  `Papers.arxiv_2606_22969.shPlrnnJacobian_h2_sensitivity`

## Source correspondence

* `main.tex` (`arXiv:2606.22969v1`):
  * `\label{appx:feature_scalings}` (lines 340–393): `hiddenDsrLayer`, `linearSubregionRnnFP`,
    `linearSubregionNodeEq`, `affineLinearSubregionJacobian_eq_quad`,
    `norm_affineLinearSubregionJacobian_isTheta_sq`, `hasDerivAt_hiddenNode_equilibrium`,
    `hiddenNode_equilibrium_isBigO_one`.
  * `\label{appx:flow_map_dependence}` (lines 404–416): `hiddenDsrFeatureDeriv`,
    `hasDerivAt_affineHiddenDsrLayer_feature`.
  * `\label{appx:used_models}`, `\label{appx:used_models_cont}`
    (lines 417–462): `shPlrnnLayer`, `shPlrnnJacobian`, `hasFDerivAt_shPlrnnLayer`,
    `splitHiddenDsrLayer`, `splitShPlrnnLayer`, `shPlrnnJacobian_h2_sensitivity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_22969

open Asymptotics Filter Function Matrix Set Topology WithLp
open scoped Matrix Matrix.Norms.L2Operator

section InternalHelpers

private def rectCLM {ι κ : Type*} [Fintype κ] (W : Matrix ι κ ℝ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.mulVecLin W).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ).toContinuousLinearMap))

private lemma rectCLM_apply {ι κ : Type*} [Fintype κ] (W : Matrix ι κ ℝ)
    (v : EuclideanSpace ℝ κ) : rectCLM W v = toLp 2 (W *ᵥ v.ofLp) := rfl

private lemma ofLp_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : WithLp 2 (ι → ℝ)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M z).ofLp = M *ᵥ z.ofLp := rfl

open scoped Matrix.Norms.Frobenius in
private lemma norm_toLp_mulVec_le_frobenius {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    ‖toLp 2 (W *ᵥ v.ofLp)‖ ≤ ‖W‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg W) (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : κ ↦ W i j) (fun j : κ ↦ v.ofLp j)

private lemma norm_diagonal_le_of_forall_abs_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : κ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ j : κ, |d j| ≤ B) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ) (Matrix.diagonal d)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ) (Matrix.diagonal d) v).ofLp j =
      d j * v.ofLp j := by
    simp [Matrix.mulVec_diagonal]
  rw [hj, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hd j)) (sq_nonneg _)

private lemma deriv_relu_of_neg {u : ℝ} (hu : u < 0) : deriv (fun v : ℝ ↦ max 0 v) u = 0 := by
  have hev : (fun v : ℝ ↦ max 0 v) =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℝ)) :=
    (eventually_lt_nhds hu).mono fun _ hv ↦ max_eq_left hv.le
  rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]

private lemma deriv_relu_of_pos' {u : ℝ} (hu : 0 < u) : deriv (fun v : ℝ ↦ max 0 v) u = 1 := by
  have hev : (fun v : ℝ ↦ max 0 v) =ᶠ[𝓝 u] id :=
    (eventually_gt_nhds hu).mono fun _ hv ↦ max_eq_right hv.le
  rw [Filter.EventuallyEq.deriv_eq hev, deriv_id]

private lemma isBigO_one_of_norm_deriv_le_div_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {zStar : ℝ → E} {l₁ K : ℝ} (hl₁ : 0 < l₁) (hK : 0 ≤ K)
    (hderiv : ∀ s ≥ l₁, DifferentiableAt ℝ zStar s ∧ ‖deriv zStar s‖ ≤ K / s ^ 2) :
    (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hbound : ∀ l ≥ l₁, ‖zStar l - zStar l₁‖ ≤ K / l₁ := by
    intro l hl
    have hl_pos : 0 < l := hl₁.trans_le hl
    have hinv_le : l⁻¹ ≤ l₁⁻¹ := inv_anti₀ hl₁ hl
    have hγ_d : ∀ u ∈ Icc l⁻¹ l₁⁻¹,
        HasDerivWithinAt (fun v : ℝ ↦ zStar v⁻¹) ((-u ^ (-2 : ℤ)) • deriv zStar u⁻¹)
          (Icc l⁻¹ l₁⁻¹) u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (inv_pos.mpr hl_pos) hu.1
      have hu_inv_ge : l₁ ≤ u⁻¹ := (le_inv_comm₀ hu_pos hl₁).mp hu.2
      exact ((hderiv u⁻¹ hu_inv_ge).1.hasDerivAt.scomp u
        (hasDerivAt_inv hu_pos.ne')).hasDerivWithinAt
    have hγ_n : ∀ u ∈ Ico l⁻¹ l₁⁻¹, ‖(-u ^ (-2 : ℤ)) • deriv zStar u⁻¹‖ ≤ K := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (inv_pos.mpr hl_pos) hu.1
      have hu_inv_ge : l₁ ≤ u⁻¹ := (le_inv_comm₀ hu_pos hl₁).mp hu.2.le
      have hpow_eq : |-u ^ (-2 : ℤ)| = (u⁻¹) ^ 2 := by
        rw [abs_neg, _root_.zpow_neg, zpow_two, ← sq, inv_pow,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]
      rw [norm_smul, Real.norm_eq_abs, hpow_eq]
      exact (mul_le_mul_of_nonneg_left (hderiv u⁻¹ hu_inv_ge).2 (sq_nonneg u⁻¹)).trans_eq
        (mul_div_cancel₀ K (sq_pos_of_pos (inv_pos.mpr hu_pos)).ne')
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hγ_d hγ_n l₁⁻¹ ⟨hinv_le, le_rfl⟩
    rw [inv_inv, inv_inv, norm_sub_rev] at hseg
    have hsub_le : l₁⁻¹ - l⁻¹ ≤ l₁⁻¹ := sub_le_self _ (inv_nonneg.mpr hl_pos.le)
    exact hseg.trans ((mul_le_mul_of_nonneg_left hsub_le hK).trans_eq (div_eq_mul_inv K l₁).symm)
  refine isBigO_iff.mpr ⟨‖zStar l₁‖ + K / l₁, ?_⟩
  filter_upwards [eventually_ge_atTop l₁] with l hl
  have htri : ‖zStar l‖ ≤ ‖zStar l - zStar l₁‖ + ‖zStar l₁‖ := by
    simpa only [sub_add_cancel] using norm_add_le (zStar l - zStar l₁) (zStar l₁)
  rw [norm_norm, Real.norm_of_nonneg zero_le_one, mul_one]
  linarith [hbound l hl]

end InternalHelpers

/-! ### 1. Single-Hidden-Layer DSR Architecture and Chain-Rule Jacobian -/

section HiddenLayerDSR

/-- Single-hidden-layer DSR map `W₁ φ(W₂ z + h₂) + h₁`. -/
def hiddenDsrLayer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₁ : EuclideanSpace ℝ ι)
    (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  toLp 2 (W₁ *ᵥ (elemAct φ (toLp 2 (W₂ *ᵥ z.ofLp) + h₂)).ofLp) + h₁

theorem hiddenDsrLayer_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₁ : EuclideanSpace ℝ ι)
    (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    hiddenDsrLayer W₁ W₂ h₁ h₂ φ z =
      toLp 2 (W₁ *ᵥ (elemAct φ (toLp 2 (W₂ *ᵥ z.ofLp) + h₂)).ofLp) + h₁ := by
  rfl

@[simp, grind =]
theorem hiddenDsrLayer_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₁ : EuclideanSpace ℝ ι)
    (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    hiddenDsrLayer W₁ W₂ h₁ h₂ φ z =
      toLp 2 (W₁ *ᵥ (elemAct φ (toLp 2 (W₂ *ᵥ z.ofLp) + h₂)).ofLp) + h₁ := by
  rfl

/-- Affinely parameterized single-hidden-layer DSR map. -/
def affineHiddenDsrLayer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  hiddenDsrLayer (scalarAffineMap W₁c W₁v l) (scalarAffineMap W₂c W₂v l)
    (scalarAffineMap h₁c h₁v l) (scalarAffineMap h₂c h₂v l) φ z

theorem affineHiddenDsrLayer_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ l z =
      hiddenDsrLayer (scalarAffineMap W₁c W₁v l) (scalarAffineMap W₂c W₂v l)
        (scalarAffineMap h₁c h₁v l) (scalarAffineMap h₂c h₂v l) φ z := by
  rfl

@[simp, grind =]
theorem affineHiddenDsrLayer_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ l z =
      hiddenDsrLayer (scalarAffineMap W₁c W₁v l) (scalarAffineMap W₂c W₂v l)
        (scalarAffineMap h₁c h₁v l) (scalarAffineMap h₂c h₂v l) φ z := by
  rfl

/-- State-space Jacobian `W₁ * diagonal(φ'(W₂ z + h₂)) * W₂` of `hiddenDsrLayer`
(`\label{appx:feature_scalings}`, Eq. (14)). -/
def hiddenDsrJacobian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  W₁ * (Matrix.diagonal fun j : κ ↦ deriv φ ((toLp 2 (W₂ *ᵥ z.ofLp) + h₂).ofLp j)) * W₂

theorem hiddenDsrJacobian_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) :
    hiddenDsrJacobian W₁ W₂ h₂ φ z =
      W₁ * (Matrix.diagonal fun j : κ ↦ deriv φ ((toLp 2 (W₂ *ᵥ z.ofLp) + h₂).ofLp j)) * W₂ := by
  rfl

@[simp, grind =]
theorem hiddenDsrJacobian_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) :
    hiddenDsrJacobian W₁ W₂ h₂ φ z =
      W₁ * (Matrix.diagonal fun j : κ ↦ deriv φ ((toLp 2 (W₂ *ᵥ z.ofLp) + h₂).ofLp j)) * W₂ := by
  rfl

/-- Affinely parameterized hidden-layer Jacobian `J_model(l, z)`. -/
def affineHiddenDsrJacobian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  hiddenDsrJacobian (scalarAffineMap W₁c W₁v l) (scalarAffineMap W₂c W₂v l)
    (scalarAffineMap h₂c h₂v l) φ z

theorem affineHiddenDsrJacobian_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l z =
      hiddenDsrJacobian (scalarAffineMap W₁c W₁v l) (scalarAffineMap W₂c W₂v l)
        (scalarAffineMap h₂c h₂v l) φ z := by
  rfl

@[simp, grind =]
theorem affineHiddenDsrJacobian_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l z =
      hiddenDsrJacobian (scalarAffineMap W₁c W₁v l) (scalarAffineMap W₂c W₂v l)
        (scalarAffineMap h₂c h₂v l) φ z := by
  rfl

/-- Exact chain-rule spatial Fréchet derivative of `hiddenDsrLayer W₁ W₂ h₁ h₂ φ` at `z`
(`\label{appx:feature_scalings}`, Eq. (14)). -/
theorem hasFDerivAt_hiddenDsrLayer {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) {φ : ℝ → ℝ}
    {z : EuclideanSpace ℝ ι}
    (hφ : ∀ j : κ, DifferentiableAt ℝ φ ((toLp 2 (W₂ *ᵥ z.ofLp) + h₂).ofLp j)) :
    HasFDerivAt (hiddenDsrLayer W₁ W₂ h₁ h₂ φ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (hiddenDsrJacobian W₁ W₂ h₂ φ z)) z := by
  have haff : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ rectCLM W₂ y + h₂) (rectCLM W₂) z :=
    (rectCLM W₂).hasFDerivAt.add_const h₂
  have hcomp1 := HasFDerivAt.comp z (hasFDerivAt_elemAct hφ) haff
  have hcomp2 := (HasFDerivAt.comp z (rectCLM W₁).hasFDerivAt hcomp1).add_const h₁
  refine hcomp2.congr_fderiv ?_
  ext v i
  simp only [hiddenDsrJacobian_apply, ContinuousLinearMap.comp_apply, rectCLM_apply,
    ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, ofLp_toLp, ← Matrix.mul_assoc]

/-- Exact spatial Fréchet derivative of `affineHiddenDsrLayer` at `z`. -/
theorem hasFDerivAt_affineHiddenDsrLayer {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    {φ : ℝ → ℝ} (l : ℝ) {z : EuclideanSpace ℝ ι}
    (hφ : ∀ j : κ, DifferentiableAt ℝ φ
      ((toLp 2 ((scalarAffineMap W₂c W₂v l) *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v l).ofLp j)) :
    HasFDerivAt (affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ l)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l z)) z :=
  hasFDerivAt_hiddenDsrLayer _ _ _ _ hφ

end HiddenLayerDSR

/-! ### 2. Piecewise-Linear Subregion Closed-Form Fixed Points and `Θ(l²)` Jacobian -/

section LinearSubregionAnalysis

/-- Closed-form discrete-time RNN fixed point `(I - W₁ D W₂)⁻¹ (W₁ (D h₂ + c) + h₁)` on a
piecewise-linear activation subregion `φ(u) = D u + c` (`\label{appx:feature_scalings}`,
line 351). -/
def linearSubregionRnnFP {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₁ : EuclideanSpace ℝ ι)
    (h₂ : EuclideanSpace ℝ κ) (d : κ → ℝ) (c : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  let J := W₁ * Matrix.diagonal d * W₂
  let rhs := toLp 2 (W₁ *ᵥ ((Matrix.diagonal d) *ᵥ h₂.ofLp + c.ofLp)) + h₁
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J)⁻¹ rhs

/-- Closed-form continuous-time Neural ODE equilibrium `-(W₁ D W₂)⁻¹ (W₁ (D h₂ + c) + h₁)` on
a piecewise-linear activation subregion `φ(u) = D u + c` (`\label{appx:feature_scalings}`,
line 363). -/
def linearSubregionNodeEq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ) (h₁ : EuclideanSpace ℝ ι)
    (h₂ : EuclideanSpace ℝ κ) (d : κ → ℝ) (c : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  let J := W₁ * Matrix.diagonal d * W₂;
  let rhs := toLp 2 (W₁ *ᵥ ((Matrix.diagonal d) *ᵥ h₂.ofLp + c.ofLp)) + h₁;
  -(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹ rhs)

/-- When `φ` is affine `φ(u_j) = d_j u_j + c_j` on the hidden pre-activation and `I - W₁ D W₂` is
invertible, `linearSubregionRnnFP` is an exact fixed point of `hiddenDsrLayer`
(`\label{appx:feature_scalings}`, line 351). -/
theorem hiddenDsrLayer_linearSubregionRnnFP_eq_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) (d : κ → ℝ) (c : EuclideanSpace ℝ κ)
    (hinv : IsUnit (1 - W₁ * Matrix.diagonal d * W₂)) (φ : ℝ → ℝ)
    (hφ : ∀ j : κ,
      φ ((toLp 2 (W₂ *ᵥ (linearSubregionRnnFP W₁ W₂ h₁ h₂ d c).ofLp) + h₂).ofLp j) =
        d j * (toLp 2 (W₂ *ᵥ (linearSubregionRnnFP W₁ W₂ h₁ h₂ d c).ofLp) + h₂).ofLp j +
          c.ofLp j) :
    hiddenDsrLayer W₁ W₂ h₁ h₂ φ (linearSubregionRnnFP W₁ W₂ h₁ h₂ d c) =
      linearSubregionRnnFP W₁ W₂ h₁ h₂ d c := by
  dsimp only [linearSubregionRnnFP] at hφ ⊢
  set J := W₁ * Matrix.diagonal d * W₂
  set rhs := toLp 2 (W₁ *ᵥ ((Matrix.diagonal d) *ᵥ h₂.ofLp + c.ofLp)) + h₁
  set zStar := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J)⁻¹ rhs
  have hact :
      (elemAct φ (toLp 2 (W₂ *ᵥ zStar.ofLp) + h₂)).ofLp =
        (Matrix.diagonal d) *ᵥ (W₂ *ᵥ zStar.ofLp + h₂.ofLp) + c.ofLp := by
    ext j
    rw [ofLp_elemAct_apply, hφ j]
    simp [Matrix.mulVec_diagonal]
  have hlin : hiddenDsrLayer W₁ W₂ h₁ h₂ φ zStar =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J zStar + rhs := by
    ext i
    simp only [hiddenDsrLayer_apply, hact, rhs, ofLp_toEuclideanCLM, PiLp.add_apply, Pi.add_apply,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    dsimp only [J]
    abel
  have hJz : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J) zStar = rhs := by
    dsimp only [zStar]
    calc
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (1 - J)⁻¹ rhs) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) ((1 - J) * (1 - J)⁻¹) rhs := by
          rw [map_mul, mul_apply_eq_comp]
      _ = rhs := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), map_one,
            one_apply_eq_self]
  have hsub : zStar - Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J zStar = rhs := by
    simpa [map_sub, map_one] using hJz
  rw [hlin, ← hsub]
  abel

/-- When `φ` is affine `φ(u_j) = d_j u_j + c_j` on the hidden pre-activation and `W₁ D W₂` is
invertible, `linearSubregionNodeEq` is an exact equilibrium of `hiddenDsrLayer`
(`\label{appx:feature_scalings}`, line 363). -/
theorem hiddenDsrLayer_linearSubregionNodeEq_eq_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) (d : κ → ℝ) (c : EuclideanSpace ℝ κ)
    (hinv : IsUnit (W₁ * Matrix.diagonal d * W₂)) (φ : ℝ → ℝ)
    (hφ : ∀ j : κ,
      φ ((toLp 2 (W₂ *ᵥ (linearSubregionNodeEq W₁ W₂ h₁ h₂ d c).ofLp) + h₂).ofLp j) =
        d j * (toLp 2 (W₂ *ᵥ (linearSubregionNodeEq W₁ W₂ h₁ h₂ d c).ofLp) + h₂).ofLp j +
          c.ofLp j) :
    hiddenDsrLayer W₁ W₂ h₁ h₂ φ (linearSubregionNodeEq W₁ W₂ h₁ h₂ d c) = 0 := by
  dsimp only [linearSubregionNodeEq] at hφ ⊢
  set J := W₁ * Matrix.diagonal d * W₂
  set rhs := toLp 2 (W₁ *ᵥ ((Matrix.diagonal d) *ᵥ h₂.ofLp + c.ofLp)) + h₁
  set zStar := -(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹ rhs)
  have hact :
      (elemAct φ (toLp 2 (W₂ *ᵥ zStar.ofLp) + h₂)).ofLp =
        (Matrix.diagonal d) *ᵥ (W₂ *ᵥ zStar.ofLp + h₂.ofLp) + c.ofLp := by
    ext j
    rw [ofLp_elemAct_apply, hφ j]
    simp [Matrix.mulVec_diagonal]
  have hJz : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J zStar = -rhs := by
    dsimp only [zStar]
    rw [map_neg]
    congr 1
    calc
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹ rhs) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J * J⁻¹) rhs := by
          rw [map_mul, mul_apply_eq_comp]
      _ = rhs := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), map_one,
            one_apply_eq_self]
  have hlin : hiddenDsrLayer W₁ W₂ h₁ h₂ φ zStar =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J zStar + rhs := by
    ext i
    simp only [hiddenDsrLayer_apply, hact, rhs, ofLp_toEuclideanCLM, PiLp.add_apply, Pi.add_apply,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    dsimp only [J]
    abel
  rw [hlin, hJz, neg_add_cancel]

/-- Quadratic expansion of the linear-subregion Jacobian `W₁(l) D W₂(l)` in `l`
(`\label{appx:feature_scalings}`, lines 356–359). -/
theorem affineLinearSubregionJacobian_eq_quad {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ) (d : κ → ℝ) (l : ℝ) :
    scalarAffineMap W₁c W₁v l * Matrix.diagonal d * scalarAffineMap W₂c W₂v l =
      W₁c * Matrix.diagonal d * W₂c +
        l • (W₁c * Matrix.diagonal d * W₂v + W₁v * Matrix.diagonal d * W₂c) +
        (l ^ 2) • (W₁v * Matrix.diagonal d * W₂v) := by
  ext i j
  simp only [scalarAffineMap_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Whenever the leading quadratic coupling `W₁v D W₂v ≠ 0`, the linear-subregion Jacobian grows
quadratically `‖W₁(l) D W₂(l)‖₂ = Θ(l²)` (`\label{appx:feature_scalings}`, line 359). -/
theorem norm_affineLinearSubregionJacobian_isTheta_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (d : κ → ℝ) (hlead : W₁v * Matrix.diagonal d * W₂v ≠ 0) :
    (fun l : ℝ ↦
      ‖scalarAffineMap W₁c W₁v l * Matrix.diagonal d * scalarAffineMap W₂c W₂v l‖) =Θ[atTop]
      (fun l : ℝ ↦ l ^ 2) := by
  set C₀ := W₁c * Matrix.diagonal d * W₂c
  set C₁ := W₁c * Matrix.diagonal d * W₂v + W₁v * Matrix.diagonal d * W₂c
  set C₂ := W₁v * Matrix.diagonal d * W₂v
  have hc : 0 < ‖C₂‖ := norm_pos_iff.mpr hlead
  set T : ℝ := max 1 (2 * (‖C₀‖ + ‖C₁‖) / ‖C₂‖)
  have hbd : ∀ l ≥ T,
      ‖C₂‖ / 2 * l ^ 2 ≤ ‖C₀ + l • C₁ + (l ^ 2) • C₂‖ ∧
        ‖C₀ + l • C₁ + (l ^ 2) • C₂‖ ≤ (3 * ‖C₂‖ / 2) * l ^ 2 := by
    intro l hl
    have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hl
    have hlM : 2 * (‖C₀‖ + ‖C₁‖) / ‖C₂‖ ≤ l := le_trans (le_max_right _ _) hl
    have h2M : 2 * (‖C₀‖ + ‖C₁‖) ≤ l * ‖C₂‖ := (div_le_iff₀ hc).mp hlM
    have hlin : ‖C₀ + l • C₁‖ ≤ (‖C₂‖ / 2) * l ^ 2 := by
      have h1 : ‖C₀ + l • C₁‖ ≤ ‖C₀‖ + l * ‖C₁‖ := by
        simpa [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hl1)] using
          norm_add_le C₀ (l • C₁)
      nlinarith [norm_nonneg C₀]
    have hq : ‖(l ^ 2) • C₂‖ = ‖C₂‖ * l ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]; ring
    have htri := norm_sub_norm_le ((l ^ 2) • C₂) (-(C₀ + l • C₁))
    rw [sub_neg_eq_add, norm_neg, add_comm ((l ^ 2) • C₂)] at htri
    exact ⟨by linarith, by linarith [norm_add_le (C₀ + l • C₁) ((l ^ 2) • C₂)]⟩
  simp_rw [affineLinearSubregionJacobian_eq_quad]
  refine ⟨isBigO_iff.mpr ⟨3 * ‖C₂‖ / 2, ?_⟩, isBigO_iff.mpr ⟨2 / ‖C₂‖, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop T] with l hl
    rw [norm_norm, Real.norm_of_nonneg (sq_nonneg l)]
    exact (hbd l hl).2
  · filter_upwards [eventually_ge_atTop T] with l hl
    rw [Real.norm_of_nonneg (sq_nonneg l), norm_norm]
    calc l ^ 2 = (2 / ‖C₂‖) * (‖C₂‖ / 2 * l ^ 2) := by field_simp [hc.ne']
      _ ≤ (2 / ‖C₂‖) * ‖C₀ + l • C₁ + (l ^ 2) • C₂‖ :=
        mul_le_mul_of_nonneg_left (hbd l hl).1 (by positivity)

end LinearSubregionAnalysis

/-! ### 3. Smooth Bounded Hidden-Layer Neural ODEs and `O(1)` Equilibrium Bound -/

section SmoothHiddenNode

/-- Partial derivative `∂F_θ/∂l` of `affineHiddenDsrLayer` with respect to the scalar feature `l`
(`\label{appx:flow_map_dependence}`, Eq. (18); `\label{appx:feature_scalings}`, line 382). -/
def hiddenDsrFeatureDeriv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ) (h₁v : EuclideanSpace ℝ ι)
    (h₂c h₂v : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  let pre := toLp 2 ((scalarAffineMap W₂c W₂v l) *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v l
  let dpre := W₂v *ᵥ z.ofLp + h₂v.ofLp
  toLp 2 (W₁v *ᵥ (elemAct φ pre).ofLp) +
    toLp 2
      ((scalarAffineMap W₁c W₁v l * Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) *ᵥ dpre) +
    h₁v

private lemma rectCLM_add_smul {ι κ : Type*} [Fintype κ]
    (A B : Matrix ι κ ℝ) (l : ℝ) (y : EuclideanSpace ℝ κ) :
    rectCLM (A + l • B) y = rectCLM A y + l • rectCLM B y := by
  ext i
  simp [rectCLM_apply, Matrix.add_mulVec, Matrix.smul_mulVec]

private lemma hasDerivAt_affineHiddenDsrLayer_along_curve {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ)
    (W₂c W₂v : Matrix κ ι ℝ) (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    {φ : ℝ → ℝ} {zStar : ℝ → EuclideanSpace ℝ ι} {dz : EuclideanSpace ℝ ι} {l : ℝ}
    (hz : HasDerivAt zStar dz l)
    (hφ : ∀ j : κ, DifferentiableAt ℝ φ
      ((toLp 2 ((scalarAffineMap W₂c W₂v l) *ᵥ (zStar l).ofLp) +
        scalarAffineMap h₂c h₂v l).ofLp j)) :
    HasDerivAt
      (fun s : ℝ ↦ affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ s (zStar s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l (zStar l)) dz +
        hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ l (zStar l)) l := by
  set pre : ℝ → EuclideanSpace ℝ κ := fun s ↦
    rectCLM (scalarAffineMap W₂c W₂v s) (zStar s) + scalarAffineMap h₂c h₂v s
  set dpre : EuclideanSpace ℝ κ :=
    rectCLM (scalarAffineMap W₂c W₂v l) dz + (rectCLM W₂v (zStar l) + h₂v)
  have hpre_eq : ∀ s : ℝ, pre s =
      (rectCLM W₂c (zStar s) + h₂c) + s • (rectCLM W₂v (zStar s) + h₂v) := fun s ↦ by
    dsimp only [pre]
    ext j
    simp only [rectCLM_apply, scalarAffineMap_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpre1 : HasDerivAt (fun s : ℝ ↦ rectCLM W₂c (zStar s) + h₂c) (rectCLM W₂c dz) l :=
    ((rectCLM W₂c).hasFDerivAt.comp_hasDerivAt l hz).add_const h₂c
  have hpre2_in : HasDerivAt (fun s : ℝ ↦ rectCLM W₂v (zStar s) + h₂v) (rectCLM W₂v dz) l :=
    ((rectCLM W₂v).hasFDerivAt.comp_hasDerivAt l hz).add_const h₂v
  have hpre_d : HasDerivAt pre dpre l := by
    rw [funext hpre_eq]
    refine (hpre1.add ((hasDerivAt_id l).smul hpre2_in)).congr_deriv ?_
    dsimp only [dpre]
    ext j
    simp only [rectCLM_apply, scalarAffineMap_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, id_eq, one_smul,
      smul_eq_mul]
    ring
  have hact_d : HasDerivAt (fun s : ℝ ↦ elemAct φ (pre s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
        (Matrix.diagonal fun j : κ ↦ deriv φ ((pre l).ofLp j)) dpre) l :=
    HasFDerivAt.comp_hasDerivAt l (hasFDerivAt_elemAct hφ) hpre_d
  have hc_d : HasDerivAt (fun s : ℝ ↦ rectCLM W₁c (elemAct φ (pre s)))
      (rectCLM W₁c (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
        (Matrix.diagonal fun j : κ ↦ deriv φ ((pre l).ofLp j)) dpre)) l :=
    (rectCLM W₁c).hasFDerivAt.comp_hasDerivAt l hact_d
  have hv_d : HasDerivAt (fun s : ℝ ↦ rectCLM W₁v (elemAct φ (pre s)))
      (rectCLM W₁v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
        (Matrix.diagonal fun j : κ ↦ deriv φ ((pre l).ofLp j)) dpre)) l :=
    (rectCLM W₁v).hasFDerivAt.comp_hasDerivAt l hact_d
  have hh₁_d : HasDerivAt (fun s : ℝ ↦ scalarAffineMap h₁c h₁v s) h₁v l := by
    simp_rw [scalarAffineMap_apply]
    simpa using ((hasDerivAt_id l).smul_const h₁v).const_add h₁c
  have hfun :
      (fun s : ℝ ↦ affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ s (zStar s)) =
        fun s : ℝ ↦ (rectCLM W₁c (elemAct φ (pre s)) +
          s • rectCLM W₁v (elemAct φ (pre s))) + scalarAffineMap h₁c h₁v s := by
    ext s i
    simp only [affineHiddenDsrLayer_apply, hiddenDsrLayer_apply, scalarAffineMap_apply,
      rectCLM_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pre]
  rw [hfun]
  refine ((hc_d.add ((hasDerivAt_id l).smul hv_d)).add hh₁_d).congr_deriv ?_
  set Dφ := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
    (Matrix.diagonal fun j : κ ↦ deriv φ ((pre l).ofLp j))
  have h_id_smul : (1 : ℝ) • rectCLM W₁v (elemAct φ (pre l)) =
      rectCLM W₁v (elemAct φ (pre l)) := one_smul _ _
  rw [h_id_smul]
  have h_combine : rectCLM W₁c (Dφ dpre) +
      (l • rectCLM W₁v (Dφ dpre) + rectCLM W₁v (elemAct φ (pre l))) + h₁v =
      rectCLM (scalarAffineMap W₁c W₁v l) (Dφ (rectCLM (scalarAffineMap W₂c W₂v l) dz)) +
        (rectCLM W₁v (elemAct φ (pre l)) +
          rectCLM (scalarAffineMap W₁c W₁v l) (Dφ (rectCLM W₂v (zStar l) + h₂v)) + h₁v) := by
    rw [scalarAffineMap_apply, rectCLM_add_smul, rectCLM_add_smul]
    dsimp only [dpre]
    rw [map_add Dφ, map_add (rectCLM W₁c), map_add (rectCLM W₁v), smul_add]
    abel
  dsimp only [id_eq]
  rw [h_combine]
  congr 1
  · ext i
    simp only [affineHiddenDsrJacobian_apply, hiddenDsrJacobian_apply, rectCLM_apply,
      ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Dφ, pre]
  · dsimp only [hiddenDsrFeatureDeriv]
    congr 1
    congr 1
    ext i
    simp only [rectCLM_apply, ofLp_toEuclideanCLM, WithLp.ofLp_add, Matrix.mulVec_mulVec,
      Dφ, pre]

/-- Exact partial derivative `∂/∂l (affineHiddenDsrLayer ... l z)` at fixed `z`
(`\label{appx:flow_map_dependence}`, Eq. (18)). -/
theorem hasDerivAt_affineHiddenDsrLayer_feature {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ) {φ : ℝ → ℝ} (l : ℝ)
    (z : EuclideanSpace ℝ ι)
    (hφ : ∀ j : κ, DifferentiableAt ℝ φ
      ((toLp 2 ((scalarAffineMap W₂c W₂v l) *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v l).ofLp j)) :
    HasDerivAt (fun s : ℝ ↦ affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ s z)
      (hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ l z) l := by
  classical
  have h := hasDerivAt_affineHiddenDsrLayer_along_curve W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v
    (hasDerivAt_const l z) hφ
  simpa using h

open scoped Matrix.Norms.Frobenius in
/-- Uniform bound on `‖hiddenDsrFeatureDeriv‖` when `|φ u| ≤ B₀` and `|deriv φ u| ≤ B₁` globally
(`\label{appx:feature_scalings}`, lines 386–389). -/
theorem norm_hiddenDsrFeatureDeriv_le_of_bounded {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ) {φ : ℝ → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hφ₀ : ∀ u : ℝ, |φ u| ≤ B₀) (hφ₁ : ∀ u : ℝ, |deriv φ u| ≤ B₁)
    (l : ℝ) (z : EuclideanSpace ℝ ι) :
    ‖hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ l z‖ ≤
      ‖W₁v‖ * (Real.sqrt (Fintype.card κ : ℝ) * B₀) +
        ‖scalarAffineMap W₁c W₁v l‖ * B₁ * (‖W₂v‖ * ‖z‖ + ‖h₂v‖) + ‖h₁v‖ := by
  dsimp only [hiddenDsrFeatureDeriv]
  set pre := toLp 2 ((scalarAffineMap W₂c W₂v l) *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v l
  set dpre : EuclideanSpace ℝ κ := toLp 2 (W₂v *ᵥ z.ofLp) + h₂v
  have h1 : ‖toLp 2 (W₁v *ᵥ (elemAct φ pre).ofLp)‖ ≤
      ‖W₁v‖ * (Real.sqrt (Fintype.card κ : ℝ) * B₀) :=
    (norm_toLp_mulVec_le_frobenius W₁v (elemAct φ pre)).trans
      (mul_le_mul_of_nonneg_left (norm_elemAct_le_of_forall_abs_le hB₀ hφ₀ pre) (norm_nonneg _))
  have hdiag : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
      (Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j))‖ ≤ B₁ :=
    norm_diagonal_le_of_forall_abs_le hB₁ fun j ↦ hφ₁ (pre.ofLp j)
  have hdpre : ‖dpre‖ ≤ ‖W₂v‖ * ‖z‖ + ‖h₂v‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_toLp_mulVec_le_frobenius W₂v z) _)
  have hstep1 :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
        (Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) dpre‖ ≤ B₁ * ‖dpre‖ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
      (Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j))).le_opNorm dpre).trans
      (mul_le_mul_of_nonneg_right hdiag (norm_nonneg dpre))
  have h2_eq :
      toLp 2 ((scalarAffineMap W₁c W₁v l * Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) *ᵥ
        (W₂v *ᵥ z.ofLp + h₂v.ofLp)) =
      toLp 2 ((scalarAffineMap W₁c W₁v l) *ᵥ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
          (Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) dpre).ofLp) := by
    ext i
    simp only [dpre, ofLp_toEuclideanCLM, WithLp.ofLp_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  have h2 :
      ‖toLp 2 ((scalarAffineMap W₁c W₁v l * Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) *ᵥ
        (W₂v *ᵥ z.ofLp + h₂v.ofLp))‖ ≤
        ‖scalarAffineMap W₁c W₁v l‖ * B₁ * (‖W₂v‖ * ‖z‖ + ‖h₂v‖) := by
    rw [h2_eq]
    refine (norm_toLp_mulVec_le_frobenius _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hstep1 (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hdpre (mul_nonneg (norm_nonneg _) hB₁)
  linarith [norm_add_le
    (toLp 2 (W₁v *ᵥ (elemAct φ pre).ofLp) +
      toLp 2 ((scalarAffineMap W₁c W₁v l * Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) *ᵥ
        (W₂v *ᵥ z.ofLp + h₂v.ofLp))) h₁v,
    norm_add_le (toLp 2 (W₁v *ᵥ (elemAct φ pre).ofLp))
      (toLp 2 ((scalarAffineMap W₁c W₁v l * Matrix.diagonal fun j : κ ↦ deriv φ (pre.ofLp j)) *ᵥ
        (W₂v *ᵥ z.ofLp + h₂v.ofLp)))]

/-- Implicit derivative `dz*/dl = -J_model(l)⁻¹ (∂f_θ/∂l)` for a hidden-layer Neural ODE
equilibrium curve (`\label{eq:appxD_smooth_dzstardl}`, line 380). -/
theorem hasDerivAt_hiddenNode_equilibrium {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ) {φ : ℝ → ℝ}
    {zStar : ℝ → EuclideanSpace ℝ ι} {dz : EuclideanSpace ℝ ι} {l : ℝ}
    (heq0 : ∀ᶠ s in 𝓝 l,
      affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ s (zStar s) = 0)
    (hz : HasDerivAt zStar dz l) (hφ_diff : Differentiable ℝ φ)
    (hinv : IsUnit (affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l (zStar l))) :
    dz = -Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
      (affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l (zStar l))⁻¹
      (hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ l (zStar l)) := by
  set J := affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l (zStar l)
  set fDeriv := hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ l (zStar l)
  have heq0' : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ ι)) =ᶠ[𝓝 l]
      fun s ↦ affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ s (zStar s) :=
    heq0.mono fun _ hs ↦ hs.symm
  have hlhs := (hasDerivAt_affineHiddenDsrLayer_along_curve W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v
    hz fun _ ↦ hφ_diff _).congr_of_eventuallyEq heq0'
  have hzero : 0 = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz + fDeriv :=
    (hasDerivAt_const l (0 : EuclideanSpace ℝ ι)).unique hlhs
  have hJdz : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz = -fDeriv :=
    eq_neg_of_add_eq_zero_left hzero.symm
  calc
    dz = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (J⁻¹ * J) dz := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv), map_one,
        one_apply_eq_self]
    _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J dz) := by
      rw [map_mul, mul_apply_eq_comp]
    _ = -Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) J⁻¹ fDeriv := by
      rw [hJdz, map_neg]

/-- **Appendix B `O(1)` Equilibrium Bound (`\label{appx:feature_scalings}`, lines 387–391)**:
when `σ_min(J_model(l)) ≥ c l²` (`c > 0`) and `‖∂f_θ/∂l‖ ≤ M`, the differential inequality
`‖dz*/dl‖ ≤ (M / c) l⁻²` integrates to `‖z*(l)‖ = O(1)` as `l → ∞`. -/
theorem hiddenNode_equilibrium_isBigO_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ) {φ : ℝ → ℝ}
    {zStar : ℝ → EuclideanSpace ℝ ι} {l₀ c M : ℝ}
    (hl₀ : 0 < l₀) (hc_pos : 0 < c) (hM : 0 ≤ M) (hφ_diff : Differentiable ℝ φ)
    (hz : ∀ l ≥ l₀, DifferentiableAt ℝ zStar l)
    (heq : ∀ l ≥ l₀,
      affineHiddenDsrLayer W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v φ l (zStar l) = 0)
    (hcoerc : ∀ l ≥ l₀, ∀ v : EuclideanSpace ℝ ι, c * l ^ 2 * ‖v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ l (zStar l)) v‖)
    (hfDeriv_le : ∀ l ≥ l₀,
      ‖hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ l (zStar l)‖ ≤ M) :
    (fun l : ℝ ↦ ‖zStar l‖) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine isBigO_one_of_norm_deriv_le_div_sq (l₁ := l₀ + 1) (K := M / c) (by linarith)
    (div_nonneg hM hc_pos.le) fun s hs ↦ ⟨hz s (by linarith), ?_⟩
  have hs_pos : 0 < s := by linarith
  have hcs2 : 0 < c * s ^ 2 := mul_pos hc_pos (sq_pos_of_pos hs_pos)
  obtain ⟨hinv, hnorm_inv⟩ :=
    isUnit_and_l2_opNorm_inv_le_of_coercive hcs2 (hcoerc s (by linarith))
  rw [hasDerivAt_hiddenNode_equilibrium W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v
    ((eventually_gt_nhds (by linarith : l₀ < s)).mono fun r hr ↦ heq r hr.le)
    (hz s (by linarith)).hasDerivAt hφ_diff hinv, norm_neg]
  have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
    (affineHiddenDsrJacobian W₁c W₁v W₂c W₂v h₂c h₂v φ s (zStar s))⁻¹).le_opNorm
    (hiddenDsrFeatureDeriv W₁c W₁v W₂c W₂v h₁v h₂c h₂v φ s (zStar s))
  exact (hop.trans (mul_le_mul hnorm_inv
    (hfDeriv_le s (by linarith)) (norm_nonneg _) (inv_nonneg.mpr hcs2.le))).trans_eq
    (by field_simp [hc_pos.ne', hs_pos.ne'])

/-- Global uniform bounds `|tanh u| ≤ 1` and `|deriv tanh u| ≤ 1` verifying the hypotheses for
the `tanh` hidden-layer Neural ODE (`\label{appx:used_models_cont}`, line 457). -/
theorem abs_tanh_and_deriv_le_one (u : ℝ) :
    |Real.tanh u| ≤ 1 ∧ |deriv Real.tanh u| ≤ 1 := by
  have hge : -1 ≤ Real.tanh u := (Real.neg_one_lt_tanh u).le
  have hle : Real.tanh u ≤ 1 := (Real.tanh_lt_one u).le
  have h1 : |Real.tanh u| ≤ 1 := abs_le.mpr ⟨hge, hle⟩
  have hd_at : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
    have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    refine ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne').congr_deriv
      ?_
    dsimp only
    rw [div_pow, one_sub_div (sq_pos_of_pos (Real.cosh_pos u)).ne', ← sq, ← sq,
      Real.cosh_sq_sub_sinh_sq]
  have hd : deriv Real.tanh u = 1 - Real.tanh u ^ 2 := hd_at.deriv
  have hsq : 0 ≤ Real.tanh u ^ 2 := sq_nonneg _
  have hsq1 : Real.tanh u ^ 2 ≤ 1 := by nlinarith
  rw [hd, abs_of_nonneg (sub_nonneg.mpr hsq1)]
  exact ⟨h1, sub_le_self 1 hsq⟩

end SmoothHiddenNode

/-! ### 4. Shallow Piecewise-Linear RNN (`shPLRNN`) and Feature Splitting -/

section ShPLRNNAndSplitting

/-- Shallow piecewise-linear RNN (`shPLRNN`) state transition
`z_{t+1} = diag(a) z_t + W₁ φ(W₂ z_t + h₂) + h₁` (`\label{appx:disc_model}`, line 424). -/
def shPlrnnLayer {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal a.ofLp) z +
    hiddenDsrLayer W₁ W₂ h₁ h₂ φ z

theorem shPlrnnLayer_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) :
    shPlrnnLayer a W₁ W₂ h₁ h₂ φ z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal a.ofLp) z +
        hiddenDsrLayer W₁ W₂ h₁ h₂ φ z := by
  rfl

@[simp, grind =]
theorem shPlrnnLayer_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ)
    (z : EuclideanSpace ℝ ι) :
    shPlrnnLayer a W₁ W₂ h₁ h₂ φ z =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal a.ofLp) z +
        hiddenDsrLayer W₁ W₂ h₁ h₂ φ z := by
  rfl

/-- State-space Jacobian `diag(a) + W₁ * diagonal(φ'(W₂ z + h₂)) * W₂` of `shPlrnnLayer`. -/
def shPlrnnJacobian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.diagonal a.ofLp + hiddenDsrJacobian W₁ W₂ h₂ φ z

theorem shPlrnnJacobian_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    shPlrnnJacobian a W₁ W₂ h₂ φ z =
      Matrix.diagonal a.ofLp + hiddenDsrJacobian W₁ W₂ h₂ φ z := by
  rfl

@[simp, grind =]
theorem shPlrnnJacobian_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ) (W₂ : Matrix κ ι ℝ)
    (h₂ : EuclideanSpace ℝ κ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    shPlrnnJacobian a W₁ W₂ h₂ φ z =
      Matrix.diagonal a.ofLp + hiddenDsrJacobian W₁ W₂ h₂ φ z := by
  rfl

/-- Exact spatial Fréchet derivative of `shPlrnnLayer` at `z`. -/
theorem hasFDerivAt_shPlrnnLayer {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : EuclideanSpace ℝ ι) (W₁ : Matrix ι κ ℝ)
    (W₂ : Matrix κ ι ℝ) (h₁ : EuclideanSpace ℝ ι) (h₂ : EuclideanSpace ℝ κ) {φ : ℝ → ℝ}
    {z : EuclideanSpace ℝ ι}
    (hφ : ∀ j : κ, DifferentiableAt ℝ φ ((toLp 2 (W₂ *ᵥ z.ofLp) + h₂).ofLp j)) :
    HasFDerivAt (shPlrnnLayer a W₁ W₂ h₁ h₂ φ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (shPlrnnJacobian a W₁ W₂ h₂ φ z)) z := by
  have hsum := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (Matrix.diagonal a.ofLp)).hasFDerivAt.add
    (hasFDerivAt_hiddenDsrLayer W₁ W₂ h₁ h₂ hφ)
  refine hsum.congr_fderiv ?_
  rw [shPlrnnJacobian_apply, map_add]

/-- Single-hidden-layer DSR model with orthogonal feature splitting: `lDyn` modulates `W₁, W₂, h₂`
and `lPos` modulates the output bias `h₁`. -/
def splitHiddenDsrLayer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (lDyn lPos : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  hiddenDsrLayer (scalarAffineMap W₁c W₁v lDyn) (scalarAffineMap W₂c W₂v lDyn)
    (scalarAffineMap h₁c h₁v lPos) (scalarAffineMap h₂c h₂v lDyn) φ z

/-- `shPLRNN` with orthogonal feature splitting: `lDyn` modulates `(a, W₁, W₂, h₂)` while `lPos`
modulates the first bias `h₁` (`\label{appx:disc_model}`, line 445). -/
def splitShPlrnnLayer {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ac av : EuclideanSpace ℝ ι) (W₁c W₁v : Matrix ι κ ℝ) (W₂c W₂v : Matrix κ ι ℝ)
    (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    (φ : ℝ → ℝ) (lDyn lPos : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  shPlrnnLayer (scalarAffineMap ac av lDyn) (scalarAffineMap W₁c W₁v lDyn)
    (scalarAffineMap W₂c W₂v lDyn) (scalarAffineMap h₁c h₁v lPos)
    (scalarAffineMap h₂c h₂v lDyn) φ z

/-- Certification that `h₁ ∈ P_pos` (`∂J_shPLRNN/∂lPos = 0`) when `lPos` modulates `h₁`
(`\label{appx:disc_model}`, line 445). -/
theorem hasDerivAt_splitShPlrnnJacobian_h1_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ac av : EuclideanSpace ℝ ι) (W₁c W₁v : Matrix ι κ ℝ)
    (W₂c W₂v : Matrix κ ι ℝ) (h₁c h₁v : EuclideanSpace ℝ ι) (h₂c h₂v : EuclideanSpace ℝ κ)
    {φ : ℝ → ℝ} (lDyn lPos : ℝ) {z : EuclideanSpace ℝ ι}
    (hφ : ∀ j : κ, DifferentiableAt ℝ φ
      ((toLp 2 ((scalarAffineMap W₂c W₂v lDyn) *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v lDyn).ofLp j)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (splitShPlrnnLayer ac av W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v
      φ lDyn s) z) 0 lPos := by
  classical
  have heq :
      (fun s : ℝ ↦ fderiv ℝ (splitShPlrnnLayer ac av W₁c W₁v W₂c W₂v h₁c h₁v h₂c h₂v
        φ lDyn s) z) =
      fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
        (shPlrnnJacobian (scalarAffineMap ac av lDyn) (scalarAffineMap W₁c W₁v lDyn)
          (scalarAffineMap W₂c W₂v lDyn) (scalarAffineMap h₂c h₂v lDyn) φ z) := by
    ext s : 1
    exact (hasFDerivAt_shPlrnnLayer _ _ _ _ _ hφ).fderiv
  rw [heq]
  exact hasDerivAt_const lPos _

/-- **Errata Note on `main.tex:445–447` (`README.md#formalization-notes`)**: unlike `h₁`,
varying the hidden-layer bias `h₂(lPos) = h₂c + lPos • h₂v` shifts the ReLU switching hyperplane
`W₂ z + h₂ = 0` and changes the `shPLRNN` Jacobian `J(z)` whenever `W₁, W₂ ≠ 0`, confirming that
line 447's `h₂(l_pos)` is a subscript typo for line 445's `h₁`. -/
theorem shPlrnnJacobian_h2_sensitivity :
    let a : EuclideanSpace ℝ (Fin 1) := 0
    let W₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h₂c : EuclideanSpace ℝ (Fin 1) := 0
    let h₂v : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ 1
    let z : EuclideanSpace ℝ (Fin 1) := 0
    let relu : ℝ → ℝ := fun u ↦ max 0 u
    shPlrnnJacobian a W₁ W₂ (scalarAffineMap h₂c h₂v (-1)) relu z = 0 ∧
      shPlrnnJacobian a W₁ W₂ (scalarAffineMap h₂c h₂v 1) relu z = 1 ∧
      shPlrnnJacobian a W₁ W₂ (scalarAffineMap h₂c h₂v (-1)) relu z ≠
        shPlrnnJacobian a W₁ W₂ (scalarAffineMap h₂c h₂v 1) relu z := by
  intro a W₁ W₂ h₂c h₂v z relu
  have hneg : shPlrnnJacobian a W₁ W₂ (scalarAffineMap h₂c h₂v (-1)) relu z = 0 := by
    ext i j
    fin_cases i; fin_cases j
    have harg : (toLp 2 (W₂ *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v (-1)).ofLp (0 : Fin 1) = -1 := by
      simp [z, h₂c, h₂v, scalarAffineMap_apply]
    simp only [shPlrnnJacobian_apply, hiddenDsrJacobian_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply, ↓reduceIte, harg, a, W₁, W₂,
      relu]
    norm_num [deriv_relu_of_neg (by norm_num : (-1 : ℝ) < 0)]
  have hpos : shPlrnnJacobian a W₁ W₂ (scalarAffineMap h₂c h₂v 1) relu z = 1 := by
    ext i j
    fin_cases i; fin_cases j
    have harg : (toLp 2 (W₂ *ᵥ z.ofLp) + scalarAffineMap h₂c h₂v 1).ofLp (0 : Fin 1) = 1 := by
      simp [z, h₂c, h₂v, scalarAffineMap_apply]
    simp only [shPlrnnJacobian_apply, hiddenDsrJacobian_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_one, Matrix.diagonal_apply, ↓reduceIte,
      harg, a, W₁, W₂, relu]
    norm_num [deriv_relu_of_pos' (by norm_num : (0 : ℝ) < 1)]
  refine ⟨hneg, hpos, ?_⟩
  rw [hneg, hpos]
  exact zero_ne_one

end ShPLRNNAndSplitting

end Papers.arxiv_2606_22969
