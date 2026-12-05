module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2606_22514.Architecture

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Error Decomposition, Translational Equivariance, and Finite-Difference Taylor Bounds

This module formalizes the error splitting `ε₁ + ε₂`, translationally equivariant operators,
discrete convolution stencil representations of finite-difference Laplacians, and the explicit
`O(dt^3 + dt h^2)` space-time approximation bound for the 1D heat equation from Section 3.4
(lines 406–438) and Section 4.3 (line 685) of Jizu Huang, Yue Qian, and Tao Zhou, *"PI-DOSnet:
A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential Equations"*
(`arXiv:2606.22514v1`). The Hilbert-space spectral Taylor bound (Theorem 3.1) is formalized in
`Papers.arxiv_2606_22514.SpectralTaylorError`.

## Main declarations

- **Error decomposition into `ε₁` and `ε₂`**:
  `taylorTruncationError`, `operatorApproxError`,
  `taylorLinearLayer_sub_taylorLinearLayer`,
  `norm_taylorLinearLayer_sub_eq_operatorApproxError`,
  `norm_exp_sub_taylorLinearLayer_le_add_errors`,
  `norm_eval_sub_taylor_le_add_errors`,
  `abs_eval_sub_taylor_le_add_errors`.
- **Translationally equivariant operators and discrete convolution stencils**:
  `shiftFun`, `IsTranslationEquivariant`, `isTranslationEquivariant_iff`,
  `isTranslationEquivariant_id`, `isTranslationEquivariant_zero`,
  `IsTranslationEquivariant.add`, `IsTranslationEquivariant.smul`,
  `IsTranslationEquivariant.comp`, `IsTranslationEquivariant.pow`,
  `IsTranslationEquivariant.quadraticTaylor`,
  `discreteStencilOp`, `isTranslationEquivariant_discreteStencilOp`,
  `fdLaplacian1D`, `fdLaplacianFourthOrder1D`,
  `fdLaplacian1D_eq_discreteStencilOp`, `fdLaplacianFourthOrder1D_eq_discreteStencilOp`,
  `isTranslationEquivariant_fdLaplacian1D`,
  `isTranslationEquivariant_fdLaplacianFourthOrder1D`,
  `deriv_shiftFun`, `iteratedDeriv_shiftFun`, `iteratedDeriv_two_shiftFun`,
  `coordMulOp`, `not_isTranslationEquivariant_coordMulOp`.
- **Finite-difference + Taylor 1D heat propagator bound**:
  `taylorFdLaplacian1D`, `fdLaplacian1D_sq_apply`,
  `abs_fdLaplacian1D_sub_iteratedDeriv_two_le`,
  `abs_fdLaplacian1D_sq_sub_iteratedDeriv_four_le`,
  `abs_heat_sub_taylorFdLaplacian1D_le_of_iteratedDeriv`,
  `abs_heat_sub_taylorFdLaplacian1D_le`,
  `abs_exp_neg_mul_sin_sub_taylorFdLaplacian1D_le`.

## Source correspondence

From `pidosnet.tex` (`arXiv:2606.22514v1`), Section 3.4
(lines 406–438) and Section 4.3 (line 685):

- Pointwise and norm splitting into Taylor truncation error `ε₁` and operator approximation error
  `ε₂` (Eq. (23), lines 408–416): `taylorTruncationError`, `operatorApproxError`,
  `norm_exp_sub_taylorLinearLayer_le_add_errors`, `norm_eval_sub_taylor_le_add_errors`,
  `abs_eval_sub_taylor_le_add_errors`.
- Definition 3.1 (`\label{translation equivariant}`, Eq. (24), lines 419–424) and convolution
  stencil realizations of the second- and fourth-order central-difference 1D Laplacians
  (lines 427–432, 685, 810): `shiftFun`, `IsTranslationEquivariant`, `discreteStencilOp`,
  `fdLaplacian1D`, `fdLaplacianFourthOrder1D`, `isTranslationEquivariant_fdLaplacian1D`,
  `isTranslationEquivariant_fdLaplacianFourthOrder1D`, `deriv_shiftFun`,
  `iteratedDeriv_two_shiftFun`, `not_isTranslationEquivariant_coordMulOp`.
- Combined `O(dt^3 + dt h^2)` error bound for the 1D heat equation under three-point finite
  differences (`\label{approximation error}`, Eq. (25), lines 428–437): `taylorFdLaplacian1D`,
  `abs_fdLaplacian1D_sub_iteratedDeriv_two_le`,
  `abs_fdLaplacian1D_sq_sub_iteratedDeriv_four_le`,
  `abs_heat_sub_taylorFdLaplacian1D_le_of_iteratedDeriv`,
  `abs_heat_sub_taylorFdLaplacian1D_le`,
  `abs_exp_neg_mul_sin_sub_taylorFdLaplacian1D_le`.

## Formalization Notes

None for the results in this module; see `Papers/arxiv_2606_22514/SpectralTaylorError.lean` and
`README.md#formalization-notes` regarding Theorem 3.1 (line 470).
-/

@[expose] public section

namespace Papers.arxiv_2606_22514

/-! ### 1. Error Decomposition into `ε₁` and `ε₂` -/

section ErrorDecomposition

section NormDecomposition

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Norm of the quadratic Taylor truncation error `ε₁`:
`‖exp(dt • L) u - taylorLinearLayer L dt u‖`. -/
noncomputable def taylorTruncationError (L : X →L[𝕜] X) (dt : 𝕜) (u : X) : ℝ :=
  ‖NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u‖

lemma taylorTruncationError_def (L : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    taylorTruncationError L dt u =
      ‖NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u‖ := rfl

theorem taylorTruncationError_nonneg (L : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    0 ≤ taylorTruncationError L dt u :=
  norm_nonneg _

@[simp, grind =]
theorem taylorTruncationError_zero_dt (L : X →L[𝕜] X) (u : X) :
    taylorTruncationError L 0 u = 0 := by
  rw [taylorTruncationError_def, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    taylorLinearLayer_zero, sub_self, norm_zero]

/-- Norm of the linear-layer operator approximation error `ε₂`:
`‖dt • (L u - Lθ u) + (dt ^ 2 / 2) • ((L.comp L) u - (Lθ.comp Lθ) u)‖`. -/
noncomputable def operatorApproxError (L Lθ : X →L[𝕜] X) (dt : 𝕜) (u : X) : ℝ :=
  ‖dt • (L u - Lθ u) + (dt ^ 2 / 2) • ((L.comp L) u - (Lθ.comp Lθ) u)‖

lemma operatorApproxError_def (L Lθ : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    operatorApproxError L Lθ dt u =
      ‖dt • (L u - Lθ u) + (dt ^ 2 / 2) • ((L.comp L) u - (Lθ.comp Lθ) u)‖ := rfl

theorem operatorApproxError_nonneg (L Lθ : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    0 ≤ operatorApproxError L Lθ dt u :=
  norm_nonneg _

@[simp, grind =]
theorem operatorApproxError_self (L : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    operatorApproxError L L dt u = 0 := by
  simp [operatorApproxError_def]

@[simp, grind =]
theorem operatorApproxError_zero_dt (L Lθ : X →L[𝕜] X) (u : X) :
    operatorApproxError L Lθ 0 u = 0 := by
  simp [operatorApproxError_def]

/-- Algebraic difference between the exact and learned quadratic Taylor layers applied to `u`. -/
theorem taylorLinearLayer_sub_taylorLinearLayer (L Lθ : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    taylorLinearLayer L dt u - taylorLinearLayer Lθ dt u =
      dt • (L u - Lθ u) + (dt ^ 2 / 2) • ((L.comp L) u - (Lθ.comp Lθ) u) := by
  rw [taylorLinearLayer_apply, taylorLinearLayer_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, smul_sub, smul_sub]
  abel

/-- The norm difference between `taylorLinearLayer L dt u` and `taylorLinearLayer Lθ dt u` equals
`operatorApproxError L Lθ dt u`. -/
theorem norm_taylorLinearLayer_sub_eq_operatorApproxError (L Lθ : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    ‖taylorLinearLayer L dt u - taylorLinearLayer Lθ dt u‖ = operatorApproxError L Lθ dt u := by
  rw [taylorLinearLayer_sub_taylorLinearLayer, operatorApproxError_def]

/-- Norm decomposition of the total PI-DOSnet linear-step approximation error into the Taylor
truncation error `taylorTruncationError L dt u` (`ε₁`) plus the operator approximation error
`operatorApproxError L Lθ dt u` (`ε₂`). -/
theorem norm_exp_sub_taylorLinearLayer_le_add_errors (L Lθ : X →L[𝕜] X) (dt : 𝕜) (u : X) :
    ‖NormedSpace.exp (dt • L) u - taylorLinearLayer Lθ dt u‖ ≤
      taylorTruncationError L dt u + operatorApproxError L Lθ dt u := by
  calc ‖NormedSpace.exp (dt • L) u - taylorLinearLayer Lθ dt u‖
      = ‖(NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u) +
          (taylorLinearLayer L dt u - taylorLinearLayer Lθ dt u)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u‖ +
          ‖taylorLinearLayer L dt u - taylorLinearLayer Lθ dt u‖ :=
        norm_add_le _ _
    _ = taylorTruncationError L dt u + operatorApproxError L Lθ dt u := by
        rw [taylorTruncationError_def, norm_taylorLinearLayer_sub_eq_operatorApproxError]

end NormDecomposition

section PointwiseDecomposition

/-- Pointwise function-space decomposition of the error between a reference evolved field `expLu`
and the learned quadratic Taylor layer at a spatial point `xj : Ω` into the Taylor truncation term
and the operator discrepancy term. -/
theorem norm_eval_sub_taylor_le_add_errors {Ω 𝕜 : Type*} [NormedField 𝕜]
    (expLu : Ω → 𝕜) (L Lθ : (Ω → 𝕜) →ₗ[𝕜] (Ω → 𝕜)) (dt : 𝕜) (u : Ω → 𝕜) (xj : Ω) :
    ‖expLu xj - (u xj + dt * Lθ u xj + (dt ^ 2 / 2) * Lθ (Lθ u) xj)‖ ≤
      ‖expLu xj - (u xj + dt * L u xj + (dt ^ 2 / 2) * L (L u) xj)‖ +
        ‖dt * (L u xj - Lθ u xj) + (dt ^ 2 / 2) * (L (L u) xj - Lθ (Lθ u) xj)‖ := by
  have hsplit :
      expLu xj - (u xj + dt * Lθ u xj + (dt ^ 2 / 2) * Lθ (Lθ u) xj) =
        (expLu xj - (u xj + dt * L u xj + (dt ^ 2 / 2) * L (L u) xj)) +
          (dt * (L u xj - Lθ u xj) + (dt ^ 2 / 2) * (L (L u) xj - Lθ (Lθ u) xj)) := by
    ring
  rw [hsplit]
  exact norm_add_le _ _

/-- Real-valued pointwise function-space error decomposition at a spatial evaluation point `xj`. -/
theorem abs_eval_sub_taylor_le_add_errors {Ω : Type*}
    (expLu : Ω → ℝ) (L Lθ : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (dt : ℝ) (u : Ω → ℝ) (xj : Ω) :
    |expLu xj - (u xj + dt * Lθ u xj + (dt ^ 2 / 2) * Lθ (Lθ u) xj)| ≤
      |expLu xj - (u xj + dt * L u xj + (dt ^ 2 / 2) * L (L u) xj)| +
        |dt * (L u xj - Lθ u xj) + (dt ^ 2 / 2) * (L (L u) xj - Lθ (Lθ u) xj)| := by
  simpa only [Real.norm_eq_abs] using norm_eval_sub_taylor_le_add_errors expLu L Lθ dt u xj

end PointwiseDecomposition

end ErrorDecomposition

/-! ### 2. Translationally Equivariant Operators and Convolution Stencils -/

section TranslationEquivariance

/-- Right spatial translation `(shiftFun a f) x = f (x - a)` of `f : G → α` by `a : G`. -/
def shiftFun {G α : Type*} [Sub G] (a : G) (f : G → α) : G → α :=
  fun x ↦ f (x - a)

lemma shiftFun_def {G α : Type*} [Sub G] (a : G) (f : G → α) :
    shiftFun a f = fun x ↦ f (x - a) := rfl

@[simp, grind =]
lemma shiftFun_apply {G α : Type*} [Sub G] (a : G) (f : G → α) (x : G) :
    shiftFun a f x = f (x - a) := rfl

@[simp, grind =]
lemma shiftFun_zero {G α : Type*} [AddGroup G] (f : G → α) :
    shiftFun 0 f = f := by
  ext x
  simp

@[simp, grind =]
lemma shiftFun_add {G α : Type*} [AddGroup G] (a b : G) (f : G → α) :
    shiftFun (a + b) f = shiftFun b (shiftFun a f) := by
  ext x
  simp [sub_eq_add_neg, add_assoc]

/-- A linear operator `L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)` is translationally equivariant if it commutes
with all right translations `shiftFun a`. -/
def IsTranslationEquivariant {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜]
    (L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)) : Prop :=
  ∀ (f : G → 𝕜) (a : G), L (shiftFun a f) = shiftFun a (L f)

lemma isTranslationEquivariant_def {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜]
    (L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)) :
    IsTranslationEquivariant L ↔
      ∀ (f : G → 𝕜) (a : G), L (shiftFun a f) = shiftFun a (L f) := Iff.rfl

@[simp, grind =]
lemma isTranslationEquivariant_iff {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜]
    (L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)) :
    IsTranslationEquivariant L ↔
      ∀ (f : G → 𝕜) (a x : G), L (fun y ↦ f (y - a)) x = L f (x - a) := by
  rw [isTranslationEquivariant_def]
  constructor
  · intro h f a x
    exact congrFun (h f a) x
  · intro h f a
    ext x
    exact h f a x

/-- The identity linear map on `G → 𝕜` is translationally equivariant. -/
theorem isTranslationEquivariant_id {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜] :
    IsTranslationEquivariant (LinearMap.id : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)) := by
  intro _ _
  rfl

/-- The zero linear map on `G → 𝕜` is translationally equivariant. -/
theorem isTranslationEquivariant_zero {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜] :
    IsTranslationEquivariant (0 : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)) := by
  intro _ _
  rfl

/-- Sum closure of `IsTranslationEquivariant`. -/
theorem IsTranslationEquivariant.add {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜]
    {L₁ L₂ : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (h₁ : IsTranslationEquivariant L₁)
    (h₂ : IsTranslationEquivariant L₂) :
    IsTranslationEquivariant (L₁ + L₂) := by
  rw [isTranslationEquivariant_iff] at h₁ h₂ ⊢
  intro f a x
  simp only [LinearMap.add_apply, Pi.add_apply, h₁, h₂]

/-- Negation closure of `IsTranslationEquivariant`. -/
theorem IsTranslationEquivariant.neg {G 𝕜 : Type*} [AddGroup G] [Ring 𝕜]
    {L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (h : IsTranslationEquivariant L) :
    IsTranslationEquivariant (-L) := by
  rw [isTranslationEquivariant_iff] at h ⊢
  intro f a x
  simp only [LinearMap.neg_apply, Pi.neg_apply, h]

/-- Difference closure of `IsTranslationEquivariant`. -/
theorem IsTranslationEquivariant.sub {G 𝕜 : Type*} [AddGroup G] [Ring 𝕜]
    {L₁ L₂ : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (h₁ : IsTranslationEquivariant L₁)
    (h₂ : IsTranslationEquivariant L₂) :
    IsTranslationEquivariant (L₁ - L₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Scalar-multiple closure of `IsTranslationEquivariant`. -/
theorem IsTranslationEquivariant.smul {G 𝕜 : Type*} [AddGroup G] [CommSemiring 𝕜]
    {L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (c : 𝕜) (h : IsTranslationEquivariant L) :
    IsTranslationEquivariant (c • L) := by
  rw [isTranslationEquivariant_iff] at h ⊢
  intro f a x
  simp only [LinearMap.smul_apply, Pi.smul_apply, h]

/-- Composition closure of `IsTranslationEquivariant`. -/
theorem IsTranslationEquivariant.comp {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜]
    {L₁ L₂ : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (h₁ : IsTranslationEquivariant L₁)
    (h₂ : IsTranslationEquivariant L₂) :
    IsTranslationEquivariant (L₁.comp L₂) := by
  intro f a
  rw [LinearMap.comp_apply, h₂ f a, h₁ (L₂ f) a, LinearMap.comp_apply]

/-- Arbitrary power closure of `IsTranslationEquivariant` in `Module.End 𝕜 (G → 𝕜)`. -/
theorem IsTranslationEquivariant.pow {G 𝕜 : Type*} [AddGroup G] [Semiring 𝕜]
    {L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (h : IsTranslationEquivariant L) (n : ℕ) :
    IsTranslationEquivariant (L ^ n) := by
  induction n with
  | zero => exact isTranslationEquivariant_id
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp]
    exact ih.comp h

/-- Whenever `L` is translationally equivariant, its quadratic Taylor linear operator
`1 + dt • L + (dt ^ 2 / 2) • (L.comp L)` is also translationally equivariant. -/
theorem IsTranslationEquivariant.quadraticTaylor {G 𝕜 : Type*} [AddGroup G] [Field 𝕜]
    {L : (G → 𝕜) →ₗ[𝕜] (G → 𝕜)} (dt : 𝕜) (h : IsTranslationEquivariant L) :
    IsTranslationEquivariant (1 + dt • L + (dt ^ 2 / 2) • (L.comp L)) :=
  (isTranslationEquivariant_id.add (h.smul dt)).add ((h.comp h).smul (dt ^ 2 / 2))

/-- Discrete convolution / finite-difference stencil operator on `G → 𝕜` with offsets
`offsets : ι → G` and weights `weights : ι → 𝕜`, mapping `u` to
`fun x ↦ ∑ i : ι, weights i * u (x + offsets i)`. -/
def discreteStencilOp {G 𝕜 ι : Type*} [AddCommGroup G] [CommSemiring 𝕜] [Fintype ι]
    (offsets : ι → G) (weights : ι → 𝕜) : (G → 𝕜) →ₗ[𝕜] (G → 𝕜) where
  toFun u x := ∑ i : ι, weights i * u (x + offsets i)
  map_add' u v := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

lemma discreteStencilOp_def {G 𝕜 ι : Type*} [AddCommGroup G] [CommSemiring 𝕜] [Fintype ι]
    (offsets : ι → G) (weights : ι → 𝕜) (u : G → 𝕜) (x : G) :
    discreteStencilOp offsets weights u x = ∑ i : ι, weights i * u (x + offsets i) := rfl

@[simp, grind =]
lemma discreteStencilOp_apply {G 𝕜 ι : Type*} [AddCommGroup G] [CommSemiring 𝕜] [Fintype ι]
    (offsets : ι → G) (weights : ι → 𝕜) (u : G → 𝕜) (x : G) :
    discreteStencilOp offsets weights u x = ∑ i : ι, weights i * u (x + offsets i) := rfl

/-- Every discrete convolution stencil operator `discreteStencilOp` on an abelian group `G` is
translationally equivariant. -/
theorem isTranslationEquivariant_discreteStencilOp {G 𝕜 ι : Type*} [AddCommGroup G]
    [CommSemiring 𝕜] [Fintype ι] (offsets : ι → G) (weights : ι → 𝕜) :
    IsTranslationEquivariant (discreteStencilOp offsets weights) := by
  rw [isTranslationEquivariant_iff]
  intro f a x
  simp only [discreteStencilOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_sub_right_comm]

/-- Three-point second-order centered finite-difference 1D Laplacian
`u ↦ fun x ↦ (u (x + h) + u (x - h) - 2 * u x) / h ^ 2` with spatial mesh spacing `h : ℝ`.
When `h = 0`, real division totalizes the output to `0`; accuracy bounds assume `h ≠ 0`. -/
noncomputable def fdLaplacian1D (h : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun u x := (u (x + h) + u (x - h) - 2 * u x) / h ^ 2
  map_add' u v := by
    ext x
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma fdLaplacian1D_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fdLaplacian1D h u x = (u (x + h) + u (x - h) - 2 * u x) / h ^ 2 := rfl

@[simp, grind =]
lemma fdLaplacian1D_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fdLaplacian1D h u x = (u (x + h) + u (x - h) - 2 * u x) / h ^ 2 := rfl

/-- Five-point fourth-order central-difference 1D Laplacian with spatial mesh spacing `h : ℝ`,
mapping `u` to
`fun x ↦ (-u(x + 2h) + 16 u(x + h) - 30 u(x) + 16 u(x - h) - u(x - 2h)) / (12 h^2)`. -/
noncomputable def fdLaplacianFourthOrder1D (h : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun u x :=
    (-u (x + 2 * h) + 16 * u (x + h) - 30 * u x + 16 * u (x - h) - u (x - 2 * h)) / (12 * h ^ 2)
  map_add' u v := by
    ext x
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma fdLaplacianFourthOrder1D_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fdLaplacianFourthOrder1D h u x =
      (-u (x + 2 * h) + 16 * u (x + h) - 30 * u x + 16 * u (x - h) - u (x - 2 * h)) /
        (12 * h ^ 2) := rfl

@[simp, grind =]
lemma fdLaplacianFourthOrder1D_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fdLaplacianFourthOrder1D h u x =
      (-u (x + 2 * h) + 16 * u (x + h) - 30 * u x + 16 * u (x - h) - u (x - 2 * h)) /
        (12 * h ^ 2) := rfl

/-- Realization of `fdLaplacian1D h` as a length-3 discrete convolution stencil with kernel
`(1 / h ^ 2) • ![1, -2, 1]` and offsets `![-h, 0, h]`. -/
theorem fdLaplacian1D_eq_discreteStencilOp (h : ℝ) :
    fdLaplacian1D h =
      discreteStencilOp ![-h, 0, h] ((1 / h ^ 2) • ![(1 : ℝ), -2, 1]) := by
  ext u x
  simp only [fdLaplacian1D_apply, discreteStencilOp_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul,
    add_zero, ← sub_eq_add_neg]
  ring

/-- Realization of `fdLaplacianFourthOrder1D h` as a length-5 discrete convolution stencil with
kernel `(1 / (12 * h ^ 2)) • ![-1, 16, -30, 16, -1]` and offsets `![-2 * h, -h, 0, h, 2 * h]`. -/
theorem fdLaplacianFourthOrder1D_eq_discreteStencilOp (h : ℝ) :
    fdLaplacianFourthOrder1D h =
      discreteStencilOp ![-2 * h, -h, 0, h, 2 * h]
        ((1 / (12 * h ^ 2)) • ![(-1 : ℝ), 16, -30, 16, -1]) := by
  ext u x
  simp only [fdLaplacianFourthOrder1D_apply, discreteStencilOp_apply, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul,
    add_zero]
  rw [show x + -2 * h = x - 2 * h by ring, show x + -h = x - h by ring]
  ring

/-- The three-point finite-difference 1D Laplacian `fdLaplacian1D h` is translationally
equivariant. -/
theorem isTranslationEquivariant_fdLaplacian1D (h : ℝ) :
    IsTranslationEquivariant (fdLaplacian1D h) := by
  rw [fdLaplacian1D_eq_discreteStencilOp]
  exact isTranslationEquivariant_discreteStencilOp _ _

/-- The five-point fourth-order central-difference 1D Laplacian `fdLaplacianFourthOrder1D h` is
translationally equivariant. -/
theorem isTranslationEquivariant_fdLaplacianFourthOrder1D (h : ℝ) :
    IsTranslationEquivariant (fdLaplacianFourthOrder1D h) := by
  rw [fdLaplacianFourthOrder1D_eq_discreteStencilOp]
  exact isTranslationEquivariant_discreteStencilOp _ _

/-- Continuous spatial differentiation commutes with right translations `y ↦ f (y - a)`. -/
theorem deriv_shiftFun (f : ℝ → ℝ) (a x : ℝ) :
    deriv (fun y ↦ f (y - a)) x = deriv f (x - a) :=
  deriv_comp_sub_const f a x

/-- Arbitrary-order continuous spatial differentiation `iteratedDeriv n` commutes with right
translations `y ↦ f (y - a)`. -/
theorem iteratedDeriv_shiftFun (n : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    iteratedDeriv n (fun y ↦ f (y - a)) x = iteratedDeriv n f (x - a) := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun y ↦ f (y - a)) = fun y ↦ iteratedDeriv k f (y - a) :=
      funext (ih ·)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun, deriv_comp_sub_const]

/-- The continuous 1D Laplace operator `iteratedDeriv 2` commutes with all spatial translations. -/
theorem iteratedDeriv_two_shiftFun (f : ℝ → ℝ) (a x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (y - a)) x = iteratedDeriv 2 f (x - a) :=
  iteratedDeriv_shiftFun 2 f a x

/-- Coordinate multiplication linear operator `f ↦ (x ↦ x * f x)` on `ℝ → ℝ`, serving as a
negative sharpness witness for `IsTranslationEquivariant`. -/
def coordMulOp : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := x * f x
  map_add' f g := by
    ext x
    simp [mul_add]
  map_smul' c f := by
    ext x
    simp [mul_left_comm]

@[simp, grind =]
lemma coordMulOp_apply (f : ℝ → ℝ) (x : ℝ) :
    coordMulOp f x = x * f x := rfl

/-- Spatially varying coordinate multiplication `f ↦ (x ↦ x * f x)` is not translationally
equivariant. -/
theorem not_isTranslationEquivariant_coordMulOp :
    ¬ IsTranslationEquivariant coordMulOp := by
  rw [isTranslationEquivariant_iff]
  intro h
  have h1 := h (fun _ ↦ 1) 1 1
  norm_num [coordMulOp_apply] at h1

end TranslationEquivariance

/-! ### 3. Finite-Difference + Taylor Heat Propagator Bound -/

section HeatPropagatorBound

/-- Explicit second-order-in-time, three-point centered-difference-in-space 1D heat propagator step
`u(x) + dt * Δ_h u(x) + (dt^2 / 2) * Δ_h^2 u(x)`. -/
noncomputable def taylorFdLaplacian1D (h dt : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x + dt * fdLaplacian1D h u x + (dt ^ 2 / 2) * fdLaplacian1D h (fdLaplacian1D h u) x

lemma taylorFdLaplacian1D_def (h dt : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorFdLaplacian1D h dt u x =
      u x + dt * fdLaplacian1D h u x + (dt ^ 2 / 2) * fdLaplacian1D h (fdLaplacian1D h u) x := rfl

@[simp, grind =]
lemma taylorFdLaplacian1D_zero_dt (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorFdLaplacian1D h 0 u x = u x := by
  simp [taylorFdLaplacian1D_def]

/-- Explicit 5-point formula for the iterated three-point discrete Laplacian
`fdLaplacian1D h (fdLaplacian1D h u) x`. -/
theorem fdLaplacian1D_sq_apply (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fdLaplacian1D h (fdLaplacian1D h u) x =
      (u (x + 2 * h) - 4 * u (x + h) + 6 * u x - 4 * u (x - h) + u (x - 2 * h)) / h ^ 4 := by
  simp only [fdLaplacian1D_apply]
  rw [show x + h + h = x + 2 * h by ring, show x + h - h = x by ring,
    show x - h + h = x by ring, show x - h - h = x - 2 * h by ring]
  by_cases hh : h = 0
  · subst hh
    simp
  · field_simp [pow_ne_zero 2 hh, pow_ne_zero 4 hh]
    ring

private lemma abs_eval_add_sub_taylor_sum_le {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) {x₀ δ M : ℝ}
    (hM : ∀ y ∈ Set.uIcc x₀ (x₀ + δ), |iteratedDeriv (n + 1) f y| ≤ M) :
    |f (x₀ + δ) - ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x₀ * δ ^ k / (k.factorial : ℝ)| ≤
      M * |δ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ Set.left_mem_uIcc)
  by_cases hδ : δ = 0
  · subst hδ
    rw [add_zero, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one, iteratedDeriv_zero, Finset.sum_eq_zero fun k _ ↦ by simp, zero_add, sub_self,
      abs_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div]
  · have hne : x₀ ≠ x₀ + δ := fun h ↦ hδ (by linarith)
    have huniq : UniqueDiffOn ℝ (Set.uIcc x₀ (x₀ + δ)) := uniqueDiffOn_uIcc hne
    obtain ⟨ξ, hξ, hlag⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne hf.contDiffOn
    have htay : taylorWithinEval f n (Set.uIcc x₀ (x₀ + δ)) x₀ (x₀ + δ) =
        ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ * δ ^ k / (k.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hcd : ContDiffAt ℝ k f x₀ := (hf.of_le (by norm_cast; omega)).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd Set.left_mem_uIcc,
        add_sub_cancel_left, smul_eq_mul, div_eq_mul_inv]
      ring
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    rw [← htay, hlag, add_sub_cancel_left, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ (Set.uIoo_subset_uIcc_self hξ)) (by positivity))
      hfac_pos.le

/-- Quantitative second-order consistency of the 3-point finite-difference 1D Laplacian:
for `u ∈ C^4(ℝ)` with `|u^(4)(y)| ≤ M₄` everywhere and `h ≠ 0`,
`|fdLaplacian1D h u x - u''(x)| ≤ (M₄ / 12) * h ^ 2`. -/
theorem abs_fdLaplacian1D_sub_iteratedDeriv_two_le {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {M₄ : ℝ} (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 u y| ≤ M₄) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    |fdLaplacian1D h u x - iteratedDeriv 2 u x| ≤ (M₄ / 12) * h ^ 2 := by
  have hu' : ContDiff ℝ ((3 : ℕ) + 1 : ℕ) u := hu
  have hp := abs_eval_add_sub_taylor_sum_le (n := 3) hu' (x₀ := x) (δ := h) (fun y _ ↦ hM₄ y)
  have hm := abs_eval_add_sub_taylor_sum_le (n := 3) hu' (x₀ := x) (δ := -h) (fun y _ ↦ hM₄ y)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, Nat.factorial, Nat.cast_one, pow_zero, pow_one, abs_neg] at hp hm
  rw [show x + -h = x - h by ring] at hm
  have hnum : |(u (x + h) + u (x - h) - 2 * u x) - iteratedDeriv 2 u x * h ^ 2| ≤
      (M₄ / 12) * h ^ 4 := by
    have hsplit : (u (x + h) + u (x - h) - 2 * u x) - iteratedDeriv 2 u x * h ^ 2 =
        (u (x + h) - (u x * 1 / 1 + iteratedDeriv 1 u x * h / 1 +
          iteratedDeriv 2 u x * h ^ 2 / 2 + iteratedDeriv 3 u x * h ^ 3 / 6)) +
        (u (x - h) - (u x * 1 / 1 + iteratedDeriv 1 u x * (-h) / 1 +
          iteratedDeriv 2 u x * (-h) ^ 2 / 2 + iteratedDeriv 3 u x * (-h) ^ 3 / 6)) := by
      ring
    have habs4 : |h| ^ 4 = h ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [habs4] at hp hm
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hdiv : fdLaplacian1D h u x - iteratedDeriv 2 u x =
      ((u (x + h) + u (x - h) - 2 * u x) - iteratedDeriv 2 u x * h ^ 2) / h ^ 2 := by
    rw [fdLaplacian1D_apply]
    field_simp [hh2_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hh2_pos, div_le_iff₀ hh2_pos]
  linarith

/-- Quantitative second-order consistency of the iterated 3-point finite-difference biharmonic
operator `fdLaplacian1D h (fdLaplacian1D h u)`: for `u ∈ C^6(ℝ)` with `|u^(6)(y)| ≤ M₆` everywhere
and `h ≠ 0`, `|fdLaplacian1D h (fdLaplacian1D h u) x - u^(4)(x)| ≤ (17 / 90 * M₆) * h ^ 2`. -/
theorem abs_fdLaplacian1D_sq_sub_iteratedDeriv_four_le {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    {M₆ : ℝ} (hM₆ : ∀ y : ℝ, |iteratedDeriv 6 u y| ≤ M₆) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    |fdLaplacian1D h (fdLaplacian1D h u) x - iteratedDeriv 4 u x| ≤
      (17 / 90 * M₆) * h ^ 2 := by
  have hu' : ContDiff ℝ ((5 : ℕ) + 1 : ℕ) u := hu
  let P : ℝ → ℝ := fun δ ↦
    ∑ k ∈ Finset.range 6, iteratedDeriv k u x * δ ^ k / (k.factorial : ℝ)
  have hP2 := abs_eval_add_sub_taylor_sum_le (n := 5) hu' (x₀ := x) (δ := 2 * h) (fun y _ ↦ hM₆ y)
  have hPm2 :=
    abs_eval_add_sub_taylor_sum_le (n := 5) hu' (x₀ := x) (δ := -(2 * h)) (fun y _ ↦ hM₆ y)
  have hP1 := abs_eval_add_sub_taylor_sum_le (n := 5) hu' (x₀ := x) (δ := h) (fun y _ ↦ hM₆ y)
  have hPm1 := abs_eval_add_sub_taylor_sum_le (n := 5) hu' (x₀ := x) (δ := -h) (fun y _ ↦ hM₆ y)
  change |u (x + 2 * h) - P (2 * h)| ≤ M₆ * |2 * h| ^ 6 / ((6 : ℕ).factorial : ℝ) at hP2
  change |u (x + -(2 * h)) - P (-(2 * h))| ≤ M₆ * |-(2 * h)| ^ 6 / ((6 : ℕ).factorial : ℝ) at hPm2
  change |u (x + h) - P h| ≤ M₆ * |h| ^ 6 / ((6 : ℕ).factorial : ℝ) at hP1
  change |u (x + -h) - P (-h)| ≤ M₆ * |-h| ^ 6 / ((6 : ℕ).factorial : ℝ) at hPm1
  rw [show x + -(2 * h) = x - 2 * h by ring, abs_neg] at hPm2
  rw [show x + -h = x - h by ring, abs_neg] at hPm1
  have habs6 : |h| ^ 6 = h ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  have habs2h6 : |2 * h| ^ 6 = 64 * h ^ 6 := by
    rw [abs_mul, mul_pow, habs6]
    norm_num
  have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [habs2h6, hfac6] at hP2 hPm2
  rw [habs6, hfac6] at hP1 hPm1
  have hP_cancel : P (2 * h) - 4 * P h + 6 * u x - 4 * P (-h) + P (-(2 * h)) =
      iteratedDeriv 4 u x * h ^ 4 := by
    simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, Nat.factorial]
    norm_num
    ring
  have hnum :
      |(u (x + 2 * h) - 4 * u (x + h) + 6 * u x - 4 * u (x - h) + u (x - 2 * h)) -
          iteratedDeriv 4 u x * h ^ 4| ≤ (17 / 90 * M₆) * h ^ 6 := by
    have hsplit :
        (u (x + 2 * h) - 4 * u (x + h) + 6 * u x - 4 * u (x - h) + u (x - 2 * h)) -
            iteratedDeriv 4 u x * h ^ 4 =
          ((u (x + 2 * h) - P (2 * h)) + (u (x - 2 * h) - P (-(2 * h)))) +
            ((-4 * (u (x + h) - P h)) + (-4 * (u (x - h) - P (-h)))) := by
      rw [← hP_cancel]
      ring
    have hm1 : |-4 * (u (x + h) - P h)| = 4 * |u (x + h) - P h| := by
      rw [abs_mul]
      norm_num
    have hm2 : |-4 * (u (x - h) - P (-h))| = 4 * |u (x - h) - P (-h)| := by
      rw [abs_mul]
      norm_num
    rw [hsplit]
    calc |((u (x + 2 * h) - P (2 * h)) + (u (x - 2 * h) - P (-(2 * h)))) +
            ((-4 * (u (x + h) - P h)) + (-4 * (u (x - h) - P (-h))))|
        ≤ |(u (x + 2 * h) - P (2 * h)) + (u (x - 2 * h) - P (-(2 * h)))| +
            |(-4 * (u (x + h) - P h)) + (-4 * (u (x - h) - P (-h)))| := abs_add_le _ _
      _ ≤ (|u (x + 2 * h) - P (2 * h)| + |u (x - 2 * h) - P (-(2 * h))|) +
            (|-4 * (u (x + h) - P h)| + |-4 * (u (x - h) - P (-h))|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (17 / 90 * M₆) * h ^ 6 := by
          rw [hm1, hm2]
          linarith
  have hh4_pos : 0 < h ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hh) 2
  have hdiv : fdLaplacian1D h (fdLaplacian1D h u) x - iteratedDeriv 4 u x =
      ((u (x + 2 * h) - 4 * u (x + h) + 6 * u x - 4 * u (x - h) + u (x - 2 * h)) -
        iteratedDeriv 4 u x * h ^ 4) / h ^ 4 := by
    rw [fdLaplacian1D_sq_apply]
    field_simp [hh4_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hh4_pos, div_le_iff₀ hh4_pos]
  linarith

/-- Space-time `O(dt^3 + dt h^2)` approximation bound for the 1D heat equation under three-point
finite differences and second-order Taylor time stepping at a spatial evaluation point `xj`, stated
under trajectory regularity at `xj`. -/
theorem abs_heat_sub_taylorFdLaplacian1D_le_of_iteratedDeriv {U : ℝ → ℝ → ℝ} {dtMax M₄ M₆ Mₜ : ℝ}
    (hheat : ∀ t ∈ Set.Icc 0 dtMax, ∀ x : ℝ, deriv (fun s ↦ U s x) t = iteratedDeriv 2 (U t) x)
    (hu_reg : ContDiff ℝ 6 (U 0))
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 (U 0) y| ≤ M₄)
    (hM₆ : ∀ y : ℝ, |iteratedDeriv 6 (U 0) y| ≤ M₆)
    {xj : ℝ} (ht_reg : ContDiff ℝ 3 (fun s ↦ U s xj))
    (htt : iteratedDeriv 2 (fun s ↦ U s xj) 0 = iteratedDeriv 4 (U 0) xj)
    (hMₜ : ∀ s ∈ Set.Icc 0 dtMax, |iteratedDeriv 3 (fun τ ↦ U τ xj) s| ≤ Mₜ)
    {dt : ℝ} (hdt : dt ∈ Set.Icc 0 dtMax) {h : ℝ} (hh : h ≠ 0) :
    |U dt xj - taylorFdLaplacian1D h dt (U 0) xj| ≤
      (Mₜ / 6) * dt ^ 3 + (M₄ / 12 + (dtMax / 2) * (17 / 90 * M₆)) * dt * h ^ 2 := by
  have hdt0 : 0 ≤ dt := hdt.1
  have hdt_le : dt ≤ dtMax := hdt.2
  have hdtMax0 : 0 ≤ dtMax := hdt0.trans hdt_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 dtMax := ⟨le_rfl, hdtMax0⟩
  have hM₆0 : 0 ≤ M₆ := (abs_nonneg _).trans (hM₆ 0)
  have ht_reg' : ContDiff ℝ ((2 : ℕ) + 1 : ℕ) (fun s ↦ U s xj) := ht_reg
  have hε₁_raw := abs_eval_add_sub_taylor_sum_le (n := 2) ht_reg' (x₀ := 0) (δ := dt)
    (M := Mₜ) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 0 + dt), zero_add] at hs
      exact hMₜ s ⟨hs.1, hs.2.trans hdt_le⟩
  have hU_t0 : iteratedDeriv 1 (fun s ↦ U s xj) 0 = iteratedDeriv 2 (U 0) xj := by
    rw [iteratedDeriv_one, hheat 0 h0_mem xj]
  have hε₁ :
      |U dt xj - (U 0 xj + dt * iteratedDeriv 2 (U 0) xj +
          (dt ^ 2 / 2) * iteratedDeriv 4 (U 0) xj)| ≤ (Mₜ / 6) * dt ^ 3 := by
    simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDeriv_zero, hU_t0, htt, Nat.factorial, Nat.cast_one, pow_zero,
      pow_one, abs_of_nonneg hdt0] at hε₁_raw
    exact (le_of_eq (congrArg abs (by ring))).trans (hε₁_raw.trans_eq (by ring))
  have hfd1 := abs_fdLaplacian1D_sub_iteratedDeriv_two_le (hu_reg.of_le (by norm_num)) hM₄ hh xj
  have hfd2 := abs_fdLaplacian1D_sq_sub_iteratedDeriv_four_le hu_reg hM₆ hh xj
  have hε₂ :
      |dt * (iteratedDeriv 2 (U 0) xj - fdLaplacian1D h (U 0) xj) +
          (dt ^ 2 / 2) *
            (iteratedDeriv 4 (U 0) xj - fdLaplacian1D h (fdLaplacian1D h (U 0)) xj)| ≤
        (M₄ / 12 + (dtMax / 2) * (17 / 90 * M₆)) * dt * h ^ 2 := by
    have htri := abs_add_le (dt * (iteratedDeriv 2 (U 0) xj - fdLaplacian1D h (U 0) xj))
      ((dt ^ 2 / 2) * (iteratedDeriv 4 (U 0) xj - fdLaplacian1D h (fdLaplacian1D h (U 0)) xj))
    rw [abs_mul, abs_mul, abs_of_nonneg hdt0, abs_of_nonneg (by positivity : 0 ≤ dt ^ 2 / 2),
      abs_sub_comm (iteratedDeriv 2 (U 0) xj),
      abs_sub_comm (iteratedDeriv 4 (U 0) xj)] at htri
    have h1 : dt * |fdLaplacian1D h (U 0) xj - iteratedDeriv 2 (U 0) xj| ≤
        dt * ((M₄ / 12) * h ^ 2) :=
      mul_le_mul_of_nonneg_left hfd1 hdt0
    have h2 : (dt ^ 2 / 2) *
          |fdLaplacian1D h (fdLaplacian1D h (U 0)) xj - iteratedDeriv 4 (U 0) xj| ≤
        (dtMax * dt / 2) * ((17 / 90 * M₆) * h ^ 2) := by
      have hsq : dt ^ 2 / 2 ≤ dtMax * dt / 2 := by nlinarith
      exact mul_le_mul hsq hfd2 (abs_nonneg _) (by positivity)
    exact htri.trans (by linarith)
  have hsplit : U dt xj - taylorFdLaplacian1D h dt (U 0) xj =
      (U dt xj - (U 0 xj + dt * iteratedDeriv 2 (U 0) xj +
        (dt ^ 2 / 2) * iteratedDeriv 4 (U 0) xj)) +
      (dt * (iteratedDeriv 2 (U 0) xj - fdLaplacian1D h (U 0) xj) +
        (dt ^ 2 / 2) *
          (iteratedDeriv 4 (U 0) xj - fdLaplacian1D h (fdLaplacian1D h (U 0)) xj)) := by
    rw [taylorFdLaplacian1D_def]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hε₁ hε₂)

private lemma schwarz_swap_prod {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ G (s, y)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ G (s, y)) t) x := by
  have hG1 : Differentiable ℝ G := hG.differentiable two_ne_zero
  have hG_fd : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h_dt : ∀ s y : ℝ, deriv (fun τ ↦ G (τ, y)) s = fderiv ℝ G (s, y) (1, 0) := fun s y ↦
    ((hG1 (s, y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))).deriv
  have h_dx : ∀ s y : ℝ, deriv (fun ξ ↦ G (s, ξ)) y = fderiv ℝ G (s, y) (0, 1) := fun s y ↦
    ((hG1 (s, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))).deriv
  simp_rw [h_dx, h_dt]
  have hd1 : HasDerivAt (fun s ↦ fderiv ℝ G (s, x) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, 1)) t := by
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ G (s, x)) (fderiv ℝ (fderiv ℝ G) (t, x) (1, 0)) t :=
      (hG_fd (t, x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hcomp
  have hd2 : HasDerivAt (fun y ↦ fderiv ℝ G (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (t, x) (0, 1) (1, 0)) x := by
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ G (t, y)) (fderiv ℝ (fderiv ℝ G) (t, x) (0, 1)) x :=
      (hG_fd (t, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x hcomp
  rw [hd1.deriv, hd2.deriv]
  exact hG.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Space-time `O(dt^3 + dt h^2)` approximation bound for a smooth `C^3` solution `U` of the 1D
heat equation `∂_t U = ∂_x^2 U` on `[0, dtMax] × ℝ` (`0 < dtMax`) with `C^6` initial condition
`U 0`: for every `dt ∈ [0, dtMax]`, mesh size `h ≠ 0`, and point `xj : ℝ`, the error
`|U dt xj - taylorFdLaplacian1D h dt (U 0) xj|` is bounded by
`(Mₜ / 6) * dt^3 + (M₄ / 12 + (dtMax / 2) * (17 / 90 * M₆)) * dt * h^2`. -/
theorem abs_heat_sub_taylorFdLaplacian1D_le {U : ℝ → ℝ → ℝ} {dtMax M₄ M₆ Mₜ : ℝ}
    (hdtMax : 0 < dtMax)
    (hU_smooth : ContDiff ℝ 3 (Function.uncurry U))
    (hheat : ∀ t ∈ Set.Icc 0 dtMax, ∀ x : ℝ, deriv (fun s ↦ U s x) t = iteratedDeriv 2 (U t) x)
    (hu_reg : ContDiff ℝ 6 (U 0))
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 (U 0) y| ≤ M₄)
    (hM₆ : ∀ y : ℝ, |iteratedDeriv 6 (U 0) y| ≤ M₆)
    {xj : ℝ} (hMₜ : ∀ s ∈ Set.Icc 0 dtMax, |iteratedDeriv 3 (fun τ ↦ U τ xj) s| ≤ Mₜ)
    {dt : ℝ} (hdt : dt ∈ Set.Icc 0 dtMax) {h : ℝ} (hh : h ≠ 0) :
    |U dt xj - taylorFdLaplacian1D h dt (U 0) xj| ≤
      (Mₜ / 6) * dt ^ 3 + (M₄ / 12 + (dtMax / 2) * (17 / 90 * M₆)) * dt * h ^ 2 := by
  have ht_reg : ContDiff ℝ 3 (fun s ↦ U s xj) :=
    hU_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hdx_eq : (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry U) p (0, 1) :=
    funext fun p ↦ by
      have hp_diff : HasFDerivAt (Function.uncurry U) (fderiv ℝ (Function.uncurry U) p) p :=
        (hU_smooth.differentiable (by decide) p).hasFDerivAt
      exact (hp_diff.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hG2_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2) := by
    have hfd_cd : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry U)) :=
      hU_smooth.fderiv_right (m := 2) (by norm_num)
    rw [hdx_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_cd
  have hdxx_cd : ContDiff ℝ 1 (fun t : ℝ ↦ iteratedDeriv 2 (U t) xj) := by
    have hfd2_cd : ContDiff ℝ 1 (fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2)) :=
      hG2_cd.fderiv_right (m := 1) (by norm_num)
    have heq : (fun t : ℝ ↦ iteratedDeriv 2 (U t) xj) =
        fun t ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2) (t, xj) (0, 1) :=
      funext fun t ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hG2_cd.differentiable two_ne_zero (t, xj)).hasFDerivAt.comp_hasDerivAt xj
          ((hasDerivAt_const xj t).prodMk (hasDerivAt_id xj))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hfd2_cd.comp (contDiff_id.prodMk contDiff_const))
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 dtMax) := uniqueDiffOn_Icc hdtMax
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 dtMax := ⟨le_rfl, hdtMax.le⟩
  have htt : iteratedDeriv 2 (fun s ↦ U s xj) 0 = iteratedDeriv 4 (U 0) xj := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_diff : Differentiable ℝ (deriv (fun s ↦ U s xj)) := by
      rw [← iteratedDeriv_one]
      exact ht_reg.differentiable_iteratedDeriv 1 (by norm_num)
    have h1 : deriv (deriv (fun s ↦ U s xj)) 0 =
        derivWithin (deriv (fun s ↦ U s xj)) (Set.Icc 0 dtMax) 0 :=
      ((hderiv_diff 0).hasDerivAt.hasDerivWithinAt.derivWithin (huniq 0 h0_mem)).symm
    have h2 : derivWithin (deriv (fun s ↦ U s xj)) (Set.Icc 0 dtMax) 0 =
        derivWithin (fun t ↦ iteratedDeriv 2 (U t) xj) (Set.Icc 0 dtMax) 0 :=
      derivWithin_congr (fun t ht ↦ hheat t ht xj) (hheat 0 h0_mem xj)
    have h3 : derivWithin (fun t ↦ iteratedDeriv 2 (U t) xj) (Set.Icc 0 dtMax) 0 =
        deriv (fun t ↦ iteratedDeriv 2 (U t) xj) 0 :=
      (hdxx_cd.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt.derivWithin
        (huniq 0 h0_mem)
    rw [h1, h2, h3]
    have hswap1 : deriv (fun t ↦ iteratedDeriv 2 (U t) xj) 0 =
        deriv (fun y ↦ deriv (fun t ↦ deriv (U t) y) 0) xj := by
      have heq : (fun t ↦ iteratedDeriv 2 (U t) xj) =
          fun t ↦ deriv (fun y ↦ deriv (U t) y) xj :=
        funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]
      exact schwarz_swap_prod hG2_cd 0 xj
    have hswap2 : ∀ y : ℝ,
        deriv (fun t ↦ deriv (U t) y) 0 = deriv (fun x ↦ deriv (fun t ↦ U t x) 0) y := fun y ↦
      schwarz_swap_prod (hU_smooth.of_le (by norm_num)) 0 y
    rw [hswap1, funext hswap2, show (fun x ↦ deriv (fun t ↦ U t x) 0) = iteratedDeriv 2 (U 0) from
      funext fun x ↦ hheat 0 h0_mem x]
    simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply']
  exact abs_heat_sub_taylorFdLaplacian1D_le_of_iteratedDeriv hheat hu_reg hM₄ hM₆ ht_reg htt hMₜ
    hdt hh

/-- Concrete non-vacuity instantiation of `abs_heat_sub_taylorFdLaplacian1D_le` on the smooth
exact 1D heat solution `U t x = exp(-t) * sin(x)` (`U 0 = sin`): for every `0 < dtMax`,
`dt ∈ [0, dtMax]`, mesh size `h ≠ 0`, and point `xj : ℝ`,
`|exp(-dt) * sin(xj) - taylorFdLaplacian1D h dt Real.sin xj| ≤
  dt^3 / 6 + (1 / 12 + 17 / 180 * dtMax) * dt * h^2`. -/
theorem abs_exp_neg_mul_sin_sub_taylorFdLaplacian1D_le {dtMax : ℝ} (hdtMax : 0 < dtMax)
    {dt : ℝ} (hdt : dt ∈ Set.Icc 0 dtMax) {h : ℝ} (hh : h ≠ 0) (xj : ℝ) :
    |Real.exp (-dt) * Real.sin xj - taylorFdLaplacian1D h dt Real.sin xj| ≤
      dt ^ 3 / 6 + (1 / 12 + 17 / 180 * dtMax) * dt * h ^ 2 := by
  let U : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * Real.sin x
  have hU0 : U 0 = Real.sin := by
    ext x
    simp [U]
  have hU_smooth : ContDiff ℝ 3 (Function.uncurry U) := by
    change ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Real.exp (-p.1) * Real.sin p.2)
    fun_prop
  have hsin2 : ∀ x : ℝ, iteratedDeriv 2 Real.sin x = -Real.sin x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  have hsin4 : iteratedDeriv 4 Real.sin = Real.sin := by
    ext x
    rw [show (4 : ℕ) = 2 + 2 by rfl, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate (n := 2), ← iteratedDeriv_eq_iterate (n := 2),
      show iteratedDeriv 2 Real.sin = -Real.sin from funext hsin2,
      iteratedDeriv_neg, hsin2, neg_neg]
  have hsin6 : iteratedDeriv 6 Real.sin = -Real.sin := by
    ext x
    rw [show (6 : ℕ) = 2 + 4 by rfl, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate (n := 2), ← iteratedDeriv_eq_iterate (n := 4),
      hsin4, hsin2, Pi.neg_apply]
  have hexp_d1 : ∀ s : ℝ, deriv (fun τ : ℝ ↦ Real.exp (-τ)) s = -Real.exp (-s) := fun s ↦ by
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).fun_neg.exp
    exact hd.deriv
  have hexp_d2 : ∀ s : ℝ, deriv (fun τ : ℝ ↦ -Real.exp (-τ)) s = Real.exp (-s) := fun s ↦ by
    have hd : HasDerivAt (fun τ : ℝ ↦ -Real.exp (-τ)) (Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).fun_neg.exp.fun_neg
    exact hd.deriv
  have hheat : ∀ t ∈ Set.Icc 0 dtMax, ∀ x : ℝ,
      deriv (fun s ↦ U s x) t = iteratedDeriv 2 (U t) x := fun t _ x ↦ by
    have hdt_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Real.sin x)
        (-Real.exp (-t) * Real.sin x) t := by
      simpa [neg_mul] using ((hasDerivAt_id t).fun_neg.exp.mul_const (Real.sin x))
    rw [hdt_exp.deriv, show U t = fun y ↦ Real.exp (-t) * Real.sin y from rfl,
      iteratedDeriv_const_mul_field, hsin2]
    ring
  have hM₄ : ∀ y : ℝ, |iteratedDeriv 4 (U 0) y| ≤ 1 := fun y ↦ by
    rw [hU0, hsin4]
    exact Real.abs_sin_le_one y
  have hM₆ : ∀ y : ℝ, |iteratedDeriv 6 (U 0) y| ≤ 1 := fun y ↦ by
    rw [hU0, hsin6, Pi.neg_apply, abs_neg]
    exact Real.abs_sin_le_one y
  have hexp_d3 : ∀ s : ℝ, iteratedDeriv 3 (fun τ : ℝ ↦ Real.exp (-τ)) s = -Real.exp (-s) :=
    fun s ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, funext hexp_d1,
        funext hexp_d2, hexp_d1]
  have hMₜ : ∀ s ∈ Set.Icc 0 dtMax, |iteratedDeriv 3 (fun τ ↦ U τ xj) s| ≤ 1 := fun s hs ↦ by
    have heq : (fun τ : ℝ ↦ U τ xj) = fun τ ↦ Real.sin xj * Real.exp (-τ) :=
      funext fun τ ↦ mul_comm _ _
    rw [heq, iteratedDeriv_const_mul_field, hexp_d3, mul_neg, abs_neg, abs_mul,
      abs_of_pos (Real.exp_pos (-s))]
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le).trans (Real.abs_sin_le_one xj)
  have hmain := abs_heat_sub_taylorFdLaplacian1D_le hdtMax hU_smooth hheat
    (hU0.symm ▸ Real.contDiff_sin) hM₄ hM₆ hMₜ hdt hh
  rw [hU0] at hmain
  exact hmain.trans_eq (by ring)

end HeatPropagatorBound

end Papers.arxiv_2606_22514
end
