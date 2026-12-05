module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Jon Cockayne, Chris. J. Oates,
   "Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in
   Machine Learning", arXiv:2606.30328 (v1), https://arxiv.org/abs/2606.30328. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Parametric Linear-System Differentiation and Kernel / Spectral Matrix Models

For `arXiv:2606.30328v1` (*Extrapolating from Regularised Solutions for Solving Ill-Conditioned
Linear Systems in Machine Learning* by Disha Hegde, Jon Cockayne, and Chris. J. Oates), this
module formalizes:

1. **Custom forward-mode linear-solve differentiation** (`\eqref{eq: calculus}`): Fréchet,
   directional/partial-coordinate, and univariate `HasDerivAt` formulas for
   `\theta \mapsto A_\theta^{-1} b_\theta`, an entrywise differentiability bridge for parametric
   matrices under `Matrix.Norms.L2Operator`, and the Section 4.3 linear-scaling gold standard
   `x_\theta = (\theta \tilde{A})^{-1} \tilde{b}`.
2. **Positive definiteness and smoothness of squared-exponential Gram matrices**: kernel Gram
   matrices `k(u, v) = \exp(-\|u - v\|^2 / \ell^2)` over any finite-dimensional real inner product
   space (specializing to 1D nodes in `ℝ` and multidimensional grids in `EuclideanSpace ℝ (Fin m)`),
   proved positive definite via `RadialBasis.isStrictlyCPD_bot_gaussianKernel` and smooth with
   respect to the length-scale parameter `\ell > 0`.
3. **Orthogonal eigendecomposition matrix families**: positive definiteness and exact condition
   numbers of matrices of the form `U * diagonal d_eig * Uᵀ` for orthogonal `U` and positive
   eigenvalues `d_eig`.

## Main declarations

- **Parametric solve calculus**: `mulVecCLM`, `hasFDerivAt_matrix_of_entries`,
  `hasFDerivAt_matrix_inv`, `hasFDerivAt_inv_mulVec`, `hasFDerivAt_inv_mulVec_apply`,
  `hasDerivAt_inv_mulVec`, `hasDerivAt_partial_inv_mulVec`,
  `hasDerivAt_smul_inv_const`.
- **Squared-exponential kernel Gram matrices**: `sqExpKernel`, `sqExpKernel_def`,
  `sqExpGramMatrix`, `sqExpGramMatrix_def`, `posDef_sqExpGramMatrix`,
  `posDef_sqExpGramMatrix_euclidean`, `hasDerivAt_sqExpGramMatrix`,
  `hasDerivAt_inv_mulVec_sqExpGramMatrix`.
- **Orthogonal eigendecomposition matrices**: `posDef_orthogonal_mul_diagonal_mul_transpose`,
  `l2CondNumber_orthogonal_mul_diagonal_mul_transpose`.

## Source correspondence

- `03_package.tex`:
  - Eq. `\eqref{eq: calculus}` (lines 18–21): `hasFDerivAt_inv_mulVec`,
    `hasFDerivAt_inv_mulVec_apply`, `hasDerivAt_inv_mulVec`, `hasDerivAt_partial_inv_mulVec`.
- `04_experiments.tex`:
  - Lines 29–30 (`\ref{sec: baselines}`): `sqExpKernel`, `sqExpGramMatrix`,
    `posDef_sqExpGramMatrix`.
  - Line 68 (`\ref{sec: der acc}`): `hasDerivAt_smul_inv_const`.
  - Lines 90–93 (`\ref{sec: appl}`): `posDef_sqExpGramMatrix_euclidean`,
    `hasDerivAt_sqExpGramMatrix`, `hasDerivAt_inv_mulVec_sqExpGramMatrix`.
- `A1_moreplots.tex`:
  - Lines 63–64 (`\ref{fig: error_nk}`): `posDef_orthogonal_mul_diagonal_mul_transpose`,
    `l2CondNumber_orthogonal_mul_diagonal_mul_transpose`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology
open Filter Set

namespace Papers.arxiv_2606_30328

/-! ### 1. Parametric Differentiation of Linear System Solutions -/

section ParametricCalculus

/-- Bilinear `ContinuousLinearMap` sending `(M, v)` to `M *ᵥ v`. -/
noncomputable def mulVecCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
       map_add' := fun M N ↦ by
         ext v i
         simp
       map_smul' := fun c M ↦ by
         ext v i
         simp } :
      Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))

/-- Definitional formula for `mulVecCLM`. -/
theorem mulVecCLM_def (d : ℕ) :
    mulVecCLM d = LinearMap.toContinuousLinearMap
      ({ toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
         map_add' := fun M N ↦ by
           ext v i
           simp
         map_smul' := fun c M ↦ by
           ext v i
           simp } :
        Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  rfl

/-- Applying `mulVecCLM d M v` evaluates to `M *ᵥ v`. -/
@[simp, grind =]
theorem mulVecCLM_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    mulVecCLM d M v = M *ᵥ v :=
  rfl

/-- Entrywise `HasFDerivAt` implies `HasFDerivAt` into `Matrix (Fin d) (Fin d) ℝ` equipped with
the `Matrix.Norms.L2Operator` norm. -/
theorem hasFDerivAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {A : E → Matrix (Fin d) (Fin d) ℝ} {A' : Fin d → Fin d → E →L[ℝ] ℝ} {θ₀ : E}
    (hA : ∀ i j : Fin d, HasFDerivAt (fun θ ↦ A θ i j) (A' i j) θ₀) :
    ∃ D : E →L[ℝ] Matrix (Fin d) (Fin d) ℝ,
      (∀ v i j, D v i j = A' i j v) ∧ HasFDerivAt A D θ₀ := by
  let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M i j ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Lc : Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] (Fin d → Fin d → ℝ) :=
    { toLinearEquiv :=
        { toLinearMap := L
          invFun := Matrix.of
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      continuous_toFun := L.continuous_of_finiteDimensional
      continuous_invFun := LinearMap.continuous_of_finiteDimensional
        ({ toFun := Matrix.of
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : (Fin d → Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ) }
  let F : E →L[ℝ] (Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ A' i j
  have hpi : HasFDerivAt (fun θ i j ↦ A θ i j) F θ₀ :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hA i j
  refine ⟨(Lc.symm : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ).comp F,
    fun _ _ _ ↦ rfl, ?_⟩
  exact (Lc.symm : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ).hasFDerivAt.comp θ₀ hpi

/-- Fréchet derivative of matrix inversion `θ ↦ (A θ)⁻¹` at a point `θ₀` where `IsUnit (A θ₀)`:
`D (A⁻¹)(θ₀)(v) = -(A θ₀)⁻¹ * A'(v) * (A θ₀)⁻¹`. -/
theorem hasFDerivAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {A : E → Matrix (Fin d) (Fin d) ℝ} {A' : E →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {θ₀ : E}
    (hA₀ : IsUnit (A θ₀)) (hA : HasFDerivAt A A' θ₀) :
    HasFDerivAt (fun θ ↦ (A θ)⁻¹)
      ((-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ) (A θ₀)⁻¹
        (A θ₀)⁻¹)).comp A') θ₀ := by
  let u₀ : (Matrix (Fin d) (Fin d) ℝ)ˣ := hA₀.unit
  have hu₀_inv : ((u₀⁻¹ : (Matrix (Fin d) (Fin d) ℝ)ˣ) : Matrix (Fin d) (Fin d) ℝ) = (A θ₀)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (Ring.inverse_unit u₀).symm
  have hring : HasFDerivAt (@Ring.inverse (Matrix (Fin d) (Fin d) ℝ) _)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ) (A θ₀)⁻¹ (A θ₀)⁻¹))
      (A θ₀) := by
    simpa only [u₀, IsUnit.unit_spec, hu₀_inv] using
      hasFDerivAt_ringInverse (𝕜 := ℝ) hA₀.unit
  have hcomp := hring.comp θ₀ hA
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun θ ↦ Matrix.nonsing_inv_eq_ringInverse (A θ))

/-- Custom forward-differentiation identity (`\eqref{eq: calculus}`): for smoothly varying `A θ`
with `IsUnit (A θ₀)` and `b θ`, the Fréchet derivative of `x θ = (A θ)⁻¹ *ᵥ b θ` at `θ₀` in
direction `v` is `-(A θ₀)⁻¹ *ᵥ ((A' v) *ᵥ x θ₀) + (A θ₀)⁻¹ *ᵥ (b' v)`. -/
theorem hasFDerivAt_inv_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {A : E → Matrix (Fin d) (Fin d) ℝ} {b : E → Fin d → ℝ}
    {A' : E →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {b' : E →L[ℝ] (Fin d → ℝ)} {θ₀ : E}
    (hA₀ : IsUnit (A θ₀)) (hA : HasFDerivAt A A' θ₀) (hb : HasFDerivAt b b' θ₀) :
    HasFDerivAt (fun θ ↦ (A θ)⁻¹ *ᵥ b θ)
      ((mulVecCLM d (-(A θ₀)⁻¹)).comp
          ((ContinuousLinearMap.apply ℝ (Fin d → ℝ) ((A θ₀)⁻¹ *ᵥ b θ₀)).comp
            ((mulVecCLM d).comp A')) +
        (mulVecCLM d (A θ₀)⁻¹).comp b') θ₀ := by
  have hinv : HasFDerivAt (fun θ ↦ mulVecCLM d (A θ)⁻¹)
      ((mulVecCLM d).comp
        ((-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ) (A θ₀)⁻¹
          (A θ₀)⁻¹)).comp A')) θ₀ :=
    (mulVecCLM d).hasFDerivAt.comp θ₀ (hasFDerivAt_matrix_inv hA₀ hA)
  have hprod := hinv.clm_apply hb
  refine hprod.congr_fderiv ?_
  ext v i
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.apply_apply, mulVecCLM_apply, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply,
    Matrix.mulVec_mulVec, neg_mul, mul_assoc]
  ring

/-- Evaluation form of the Fréchet derivative of `θ ↦ (A θ)⁻¹ *ᵥ b θ`: if `hA₀ : IsUnit (A θ₀)`,
then `fderiv ℝ (fun θ ↦ (A θ)⁻¹ *ᵥ b θ) θ₀ v` equals
`-(A θ₀)⁻¹ *ᵥ ((A' v) *ᵥ ((A θ₀)⁻¹ *ᵥ b θ₀)) + (A θ₀)⁻¹ *ᵥ (b' v)`. -/
theorem hasFDerivAt_inv_mulVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {A : E → Matrix (Fin d) (Fin d) ℝ} {b : E → Fin d → ℝ}
    {A' : E →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {b' : E →L[ℝ] (Fin d → ℝ)} {θ₀ : E}
    (hA₀ : IsUnit (A θ₀)) (hA : HasFDerivAt A A' θ₀) (hb : HasFDerivAt b b' θ₀) (v : E) :
    fderiv ℝ (fun θ ↦ (A θ)⁻¹ *ᵥ b θ) θ₀ v =
      -(A θ₀)⁻¹ *ᵥ ((A' v) *ᵥ ((A θ₀)⁻¹ *ᵥ b θ₀)) + (A θ₀)⁻¹ *ᵥ (b' v) := by
  rw [(hasFDerivAt_inv_mulVec hA₀ hA hb).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, mulVecCLM_apply, Matrix.neg_mulVec]

/-- Univariate `HasDerivAt` version of `\eqref{eq: calculus}`: for `θ : ℝ`,
`d/dθ [(A θ)⁻¹ *ᵥ b θ]|_{θ₀} = -(A θ₀)⁻¹ *ᵥ (A' *ᵥ ((A θ₀)⁻¹ *ᵥ b θ₀)) + (A θ₀)⁻¹ *ᵥ b'`. -/
theorem hasDerivAt_inv_mulVec {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {b : ℝ → Fin d → ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {b' : Fin d → ℝ} {θ₀ : ℝ}
    (hA₀ : IsUnit (A θ₀)) (hA : HasDerivAt A A' θ₀) (hb : HasDerivAt b b' θ₀) :
    HasDerivAt (fun θ ↦ (A θ)⁻¹ *ᵥ b θ)
      (-(A θ₀)⁻¹ *ᵥ (A' *ᵥ ((A θ₀)⁻¹ *ᵥ b θ₀)) + (A θ₀)⁻¹ *ᵥ b') θ₀ := by
  have hf := hasFDerivAt_inv_mulVec hA₀ hA.hasFDerivAt hb.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.toSpanSingleton_apply, Matrix.neg_mulVec]

/-- Coordinate partial-derivative form of `\eqref{eq: calculus}` for parameter vectors
`θ : Fin p → ℝ`:
`∂/∂θ_k [(A θ)⁻¹ *ᵥ b θ]|_{θ₀} = -(A θ₀)⁻¹ *ᵥ ((A' (single k 1)) *ᵥ x₀) +`
`(A θ₀)⁻¹ *ᵥ (b' (single k 1))`. -/
theorem hasDerivAt_partial_inv_mulVec {p d : ℕ}
    {A : (Fin p → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin p → ℝ) → Fin d → ℝ}
    {A' : (Fin p → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {b' : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)}
    {θ₀ : Fin p → ℝ} (k : Fin p)
    (hA₀ : IsUnit (A θ₀)) (hA : HasFDerivAt A A' θ₀) (hb : HasFDerivAt b b' θ₀) :
    HasDerivAt (fun t : ℝ ↦ (A (Function.update θ₀ k (θ₀ k + t)))⁻¹ *ᵥ
        b (Function.update θ₀ k (θ₀ k + t)))
      (-(A θ₀)⁻¹ *ᵥ ((A' (Pi.single k 1)) *ᵥ ((A θ₀)⁻¹ *ᵥ b θ₀)) +
        (A θ₀)⁻¹ *ᵥ (b' (Pi.single k 1))) 0 := by
  let lineCLM : ℝ →L[ℝ] (Fin p → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single k 1)
  have hline_one : lineCLM 1 = Pi.single k 1 := by
    simp [lineCLM]
  have hupd : (fun t : ℝ ↦ Function.update θ₀ k (θ₀ k + t)) =
      fun t : ℝ ↦ θ₀ + lineCLM t := by
    ext t j
    simp only [lineCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id',
      id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  have hlineF : HasFDerivAt (fun t : ℝ ↦ θ₀ + lineCLM t) lineCLM 0 :=
    lineCLM.hasFDerivAt.const_add θ₀
  have h0 : θ₀ + lineCLM 0 = θ₀ := by simp
  have hA₀' : IsUnit (A (θ₀ + lineCLM 0)) := by simpa only [h0] using hA₀
  have hfA : HasDerivAt (fun t : ℝ ↦ A (θ₀ + lineCLM t)) (A' (Pi.single k 1)) 0 := by
    have hcomp := (h0 ▸ hA).comp (0 : ℝ) hlineF
    have hderiv := hcomp.hasDerivAt
    rwa [ContinuousLinearMap.comp_apply, hline_one] at hderiv
  have hfb : HasDerivAt (fun t : ℝ ↦ b (θ₀ + lineCLM t)) (b' (Pi.single k 1)) 0 := by
    have hcomp := (h0 ▸ hb).comp (0 : ℝ) hlineF
    have hderiv := hcomp.hasDerivAt
    rwa [ContinuousLinearMap.comp_apply, hline_one] at hderiv
  have h := hasDerivAt_inv_mulVec hA₀' hfA hfb
  rw [h0] at h
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp only [congr_fun hupd t])

/-- Section 4.3 linear-scaling gold standard: for `A θ = θ • A_tilde` and constant `b_tilde`,
the exact derivative of `x θ = (θ • A_tilde)⁻¹ *ᵥ b_tilde` at `θ₀ ≠ 0` (with `IsUnit A_tilde`)
equals `-(θ₀⁻¹) • ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde)`. -/
theorem hasDerivAt_smul_inv_const {d : ℕ} {A_tilde : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A_tilde) (b_tilde : Fin d → ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    HasDerivAt (fun θ : ℝ ↦ (θ • A_tilde)⁻¹ *ᵥ b_tilde)
      (-(θ₀⁻¹) • ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde)) θ₀ := by
  have hAθ₀ : IsUnit (θ₀ • A_tilde) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
    exact ((Ne.isUnit hθ₀).pow d).mul ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hderA : HasDerivAt (fun θ : ℝ ↦ θ • A_tilde) A_tilde θ₀ :=
    ((hasDerivAt_id θ₀).smul_const A_tilde).congr_deriv (one_smul ℝ A_tilde)
  have hderb : HasDerivAt (fun _ : ℝ ↦ b_tilde) 0 θ₀ := hasDerivAt_const θ₀ b_tilde
  have h := hasDerivAt_inv_mulVec hAθ₀ hderA hderb
  refine h.congr_deriv ?_
  have hdet : IsUnit (θ₀ • A_tilde).det := (Matrix.isUnit_iff_isUnit_det _).mp hAθ₀
  have hid : (θ₀ • A_tilde)⁻¹ *ᵥ (A_tilde *ᵥ ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde)) =
      θ₀⁻¹ • ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde) := by
    have hmul : (θ₀ • A_tilde)⁻¹ *ᵥ ((θ₀ • A_tilde) *ᵥ ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde)) =
        (θ₀ • A_tilde)⁻¹ *ᵥ b_tilde := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hsm : (θ₀ • A_tilde)⁻¹ *ᵥ (A_tilde *ᵥ ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde)) =
        θ₀⁻¹ • ((θ₀ • A_tilde)⁻¹ *ᵥ ((θ₀ • A_tilde) *ᵥ ((θ₀ • A_tilde)⁻¹ *ᵥ b_tilde))) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hθ₀, one_smul]
    rw [hsm, hmul]
  rw [Matrix.mulVec_zero, add_zero, Matrix.neg_mulVec, hid, neg_smul]

end ParametricCalculus

/-! ### 2. Squared-Exponential Kernel Gram Matrices -/

section SquaredExponentialKernel

/-- The squared-exponential (Gaussian RBF) kernel `k(u, v) = exp(-‖u - v‖^2 / ℓ^2)` on a normed
additive commutative group. -/
noncomputable def sqExpKernel {V : Type*} [NormedAddCommGroup V]
    (ℓ : ℝ) (u v : V) : ℝ :=
  Real.exp (-‖u - v‖ ^ 2 / ℓ ^ 2)

/-- Definitional formula for `sqExpKernel`. -/
theorem sqExpKernel_def {V : Type*} [NormedAddCommGroup V]
    (ℓ : ℝ) (u v : V) :
    sqExpKernel ℓ u v = Real.exp (-‖u - v‖ ^ 2 / ℓ ^ 2) :=
  rfl

/-- Symmetry of the squared-exponential kernel: `sqExpKernel ℓ u v = sqExpKernel ℓ v u`. -/
theorem sqExpKernel_symm {V : Type*} [NormedAddCommGroup V]
    (ℓ : ℝ) (u v : V) :
    sqExpKernel ℓ u v = sqExpKernel ℓ v u := by
  simp [sqExpKernel_def, norm_sub_rev]

/-- On the diagonal, `sqExpKernel ℓ u u = 1`. -/
@[simp]
theorem sqExpKernel_self {V : Type*} [NormedAddCommGroup V]
    (ℓ : ℝ) (u : V) :
    sqExpKernel ℓ u u = 1 := by
  simp [sqExpKernel_def]

/-- Squared-exponential Gram matrix `A_{i,j} = sqExpKernel ℓ (z i) (z j)`. -/
noncomputable def sqExpGramMatrix {V : Type*} [NormedAddCommGroup V]
    {d : ℕ} (z : Fin d → V) (ℓ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ sqExpKernel ℓ (z i) (z j)

/-- Definitional formula for `sqExpGramMatrix`. -/
theorem sqExpGramMatrix_def {V : Type*} [NormedAddCommGroup V]
    {d : ℕ} (z : Fin d → V) (ℓ : ℝ) :
    sqExpGramMatrix z ℓ = Matrix.of fun i j ↦ sqExpKernel ℓ (z i) (z j) :=
  rfl

/-- Entrywise evaluation of `sqExpGramMatrix`. -/
@[simp]
theorem sqExpGramMatrix_apply {V : Type*} [NormedAddCommGroup V]
    {d : ℕ} (z : Fin d → V) (ℓ : ℝ) (i j : Fin d) :
    sqExpGramMatrix z ℓ i j = sqExpKernel ℓ (z i) (z j) :=
  rfl

/-- Any squared-exponential Gram matrix is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_sqExpGramMatrix {V : Type*} [NormedAddCommGroup V]
    {d : ℕ} (z : Fin d → V) (ℓ : ℝ) :
    (sqExpGramMatrix z ℓ).IsHermitian := by
  ext i j
  simp [sqExpGramMatrix_apply, sqExpKernel_symm]

/-- Any squared-exponential Gram matrix over a finite-dimensional real inner product space with
pairwise distinct nodes `z : Fin d → V` and nonzero length-scale `ℓ ≠ 0` is strictly positive
definite. -/
theorem posDef_sqExpGramMatrix_of_finiteDimensional {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {z : Fin d → V}
    (hz : Function.Injective z) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (sqExpGramMatrix z ℓ).PosDef := by
  have ht : 0 < ℓ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hℓ)
  have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := V) ht
  refine ⟨isHermitian_sqExpGramMatrix z ℓ, fun x hx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    exact hx (Finsupp.ext fun i ↦ Fin.elim0 i)
  · obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    subst hN
    have hx_coe : (x : Fin (N + 1) → ℝ) ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ congrFun h i)
    have hpos := (Matrix.isStrictlyCPD_iff.mp hcpd).2 N z hz (x : Fin (N + 1) → ℝ) hx_coe (by simp)
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * sqExpGramMatrix z ℓ i j * xj) =
          ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
            x a * x b * RadialBasis.gaussianKernel (ℓ⁻¹ ^ 2) (z a) (z b) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [star_trivial, sqExpGramMatrix_apply, sqExpKernel_def,
        RadialBasis.gaussianKernel_def]
      have harg : -(ℓ⁻¹ ^ 2) * ‖z a - z b‖ ^ 2 = -‖z a - z b‖ ^ 2 / ℓ ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]
        ring
      rw [harg]
      ring
    rwa [hquad]

/-- Unconditional strict positive definiteness for 1D squared-exponential kernel Gram matrices
(`z : Fin d → ℝ`, `ℓ ≠ 0`). -/
theorem posDef_sqExpGramMatrix {d : ℕ} {z : Fin d → ℝ} (hz : Function.Injective z) {ℓ : ℝ}
    (hℓ : ℓ ≠ 0) :
    (sqExpGramMatrix z ℓ).PosDef :=
  posDef_sqExpGramMatrix_of_finiteDimensional hz hℓ

/-- Unconditional strict positive definiteness for multivariate squared-exponential kernel Gram
matrices on `EuclideanSpace ℝ (Fin m)` (`ℓ ≠ 0`, pairwise distinct nodes `z`). -/
theorem posDef_sqExpGramMatrix_euclidean {m d : ℕ} {z : Fin d → EuclideanSpace ℝ (Fin m)}
    (hz : Function.Injective z) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (sqExpGramMatrix z ℓ).PosDef :=
  posDef_sqExpGramMatrix_of_finiteDimensional hz hℓ

/-- Entrywise derivative formula of the squared-exponential Gram matrix with respect to the
length-scale `ℓ`: `d/dℓ [A(ℓ)]_{i,j} = 2 * ‖z i - z j‖^2 / ℓ^3 * A(ℓ)_{i,j}` for `ℓ ≠ 0`. -/
theorem hasDerivAt_sqExpGramMatrix_entry {V : Type*} [NormedAddCommGroup V]
    (u v : V) {ℓ₀ : ℝ} (hℓ₀ : ℓ₀ ≠ 0) :
    HasDerivAt (fun ℓ : ℝ ↦ sqExpKernel ℓ u v)
      ((2 * ‖u - v‖ ^ 2 / ℓ₀ ^ 3) * sqExpKernel ℓ₀ u v) ℓ₀ := by
  have hpow : HasDerivAt (fun ℓ : ℝ ↦ (ℓ ^ 2)⁻¹) (-((2 * ℓ₀) / (ℓ₀ ^ 2) ^ 2)) ℓ₀ := by
    have h1 : HasDerivAt (fun ℓ : ℝ ↦ ℓ ^ 2) (2 * ℓ₀) ℓ₀ := by
      simpa using hasDerivAt_pow 2 ℓ₀
    exact (h1.inv (pow_ne_zero 2 hℓ₀)).congr_deriv (by ring)
  have harg : HasDerivAt (fun ℓ : ℝ ↦ -‖u - v‖ ^ 2 / ℓ ^ 2)
      ((-‖u - v‖ ^ 2) * (-((2 * ℓ₀) / (ℓ₀ ^ 2) ^ 2))) ℓ₀ := by
    simpa only [div_eq_mul_inv] using hpow.const_mul (-‖u - v‖ ^ 2)
  have hexp := harg.exp
  refine hexp.congr_deriv ?_
  simp only [sqExpKernel_def]
  have hpow4 : (ℓ₀ ^ 2) ^ 2 = ℓ₀ * ℓ₀ ^ 3 := by ring
  rw [hpow4]
  field_simp [hℓ₀]

/-- `HasDerivAt` for the length-scale-parametrized squared-exponential Gram matrix `ℓ ↦ A(ℓ)` at
`ℓ₀ ≠ 0` under `Matrix.Norms.L2Operator`. -/
theorem hasDerivAt_sqExpGramMatrix {V : Type*} [NormedAddCommGroup V]
    {d : ℕ} (z : Fin d → V) {ℓ₀ : ℝ} (hℓ₀ : ℓ₀ ≠ 0) :
    HasDerivAt (sqExpGramMatrix z)
      (Matrix.of fun i j ↦ (2 * ‖z i - z j‖ ^ 2 / ℓ₀ ^ 3) * sqExpKernel ℓ₀ (z i) (z j)) ℓ₀ := by
  rw [hasDerivAt_iff_hasFDerivAt]
  obtain ⟨D, hD, hf⟩ := hasFDerivAt_matrix_of_entries (E := ℝ) (A := sqExpGramMatrix z)
    (A' := fun i j ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((2 * ‖z i - z j‖ ^ 2 / ℓ₀ ^ 3) * sqExpKernel ℓ₀ (z i) (z j)))
    (θ₀ := ℓ₀) fun i j ↦ (hasDerivAt_sqExpGramMatrix_entry (z i) (z j) hℓ₀).hasFDerivAt
  refine hf.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ Matrix.ext fun i j ↦ ?_
  rw [hD]
  simp

/-- Derivative with respect to length-scale `ℓ ≠ 0` of the exact squared-exponential kernel linear
solve `x(ℓ) = A(ℓ)⁻¹ b` (`\eqref{eq: calculus}` applied to Section 4.4). -/
theorem hasDerivAt_inv_mulVec_sqExpGramMatrix {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {z : Fin d → V}
    (hz : Function.Injective z) (b : Fin d → ℝ) {ℓ₀ : ℝ} (hℓ₀ : ℓ₀ ≠ 0) :
    HasDerivAt (fun ℓ : ℝ ↦ (sqExpGramMatrix z ℓ)⁻¹ *ᵥ b)
      (-(sqExpGramMatrix z ℓ₀)⁻¹ *ᵥ
        ((Matrix.of fun i j ↦ (2 * ‖z i - z j‖ ^ 2 / ℓ₀ ^ 3) * sqExpKernel ℓ₀ (z i) (z j)) *ᵥ
          ((sqExpGramMatrix z ℓ₀)⁻¹ *ᵥ b))) ℓ₀ := by
  have hunit := (posDef_sqExpGramMatrix_of_finiteDimensional hz hℓ₀).isUnit
  have hd := hasDerivAt_inv_mulVec hunit (hasDerivAt_sqExpGramMatrix z hℓ₀)
    (hasDerivAt_const ℓ₀ b)
  simpa only [Matrix.mulVec_zero, add_zero] using hd

end SquaredExponentialKernel

/-! ### 3. Orthogonal Eigendecomposition Matrix Models -/

section OrthogonalSpectralModels

/-- A matrix `U * diagonal d_eig * Uᵀ` built from an orthogonal matrix `U` (`U ∈ unitaryGroup`)
and strictly positive eigenvalues `d_eig : Fin d → ℝ` is positive definite. -/
theorem posDef_orthogonal_mul_diagonal_mul_transpose {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) {d_eig : Fin d → ℝ} (hd : ∀ i, 0 < d_eig i) :
    (U * Matrix.diagonal d_eig * Uᵀ).PosDef := by
  have hdiag : (Matrix.diagonal d_eig).PosDef := Matrix.posDef_diagonal_iff.mpr hd
  refine ⟨?_, fun x hx ↦ ?_⟩
  · change (U * Matrix.diagonal d_eig * Uᵀ)ᵀ = U * Matrix.diagonal d_eig * Uᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hx_coe : (x : Fin d → ℝ) ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ congrFun h i)
    have hUx : Uᵀ *ᵥ (x : Fin d → ℝ) ≠ 0 := by
      intro h0
      apply hx_coe
      calc
        (x : Fin d → ℝ) = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x : Fin d → ℝ) :=
          (Matrix.one_mulVec _).symm
        _ = (U * Uᵀ) *ᵥ (x : Fin d → ℝ) := by
              have hUU : U * Uᵀ = 1 := by
                simpa only [Matrix.star_eq_conjTranspose,
                  Matrix.conjTranspose_eq_transpose_of_trivial] using
                  (Matrix.mem_unitaryGroup_iff.mp hU)
              rw [hUU]
        _ = U *ᵥ (Uᵀ *ᵥ (x : Fin d → ℝ)) := (Matrix.mulVec_mulVec _ U Uᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    let y : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm (Uᵀ *ᵥ (x : Fin d → ℝ))
    have hy_ne : y ≠ 0 := fun h ↦ hUx (by
      ext i
      have := DFunLike.congr_fun h i
      simpa [y] using this)
    have hpos := hdiag.2 hy_ne
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (U * Matrix.diagonal d_eig * Uᵀ) i j * xj) =
          y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * Matrix.diagonal d_eig i j * yj := by
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp [zero_mul]),
        Finsupp.sum_fintype y _ (fun _ ↦ by simp [zero_mul])]
      have hL :
          (∑ i : Fin d, x.sum fun j xj ↦ star (x i) * (U * Matrix.diagonal d_eig * Uᵀ) i j * xj) =
            ∑ i : Fin d, ∑ j : Fin d,
              star (x i) * (U * Matrix.diagonal d_eig * Uᵀ) i j * x j :=
        Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype x _ (fun _ ↦ by simp only [mul_zero])
      have hR :
          (∑ i : Fin d, y.sum fun j yj ↦ star (y i) * Matrix.diagonal d_eig i j * yj) =
            ∑ i : Fin d, ∑ j : Fin d, star (y i) * Matrix.diagonal d_eig i j * y j :=
        Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype y _ (fun _ ↦ by simp only [mul_zero])
      rw [hL, hR]
      simp only [y, Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs =>
        rw [Finset.sum_comm]
        enter [2, _]
        rw [Finset.sum_comm]
        enter [2, _]
        rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rwa [hquad]

/-- The `ℓ₂` condition number of `U * diagonal d_eig * Uᵀ` (`U ∈ unitaryGroup`) equals that of
`diagonal d_eig`. -/
theorem l2CondNumber_orthogonal_mul_diagonal_mul_transpose {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ)
    (d_eig : Fin d → ℝ) :
    (U * Matrix.diagonal d_eig * Uᵀ).l2CondNumber = (Matrix.diagonal d_eig).l2CondNumber := by
  have hUt : Uᵀ ∈ Matrix.unitaryGroup (Fin d) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hU
  exact Matrix.l2CondNumber_unitary_mul_mul (Matrix.diagonal d_eig) hU hUt

end OrthogonalSpectralModels

end Papers.arxiv_2606_30328
