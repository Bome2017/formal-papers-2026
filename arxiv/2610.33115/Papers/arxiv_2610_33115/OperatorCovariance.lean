module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of three-dimensional Navier-Stokes turbulence", arXiv:2610.33115 (v1),
   https://arxiv.org/abs/2610.33115, DOI: https://doi.org/10.1017/jfm.2026.12128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33115.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Operator Covariance and Periodic Poisson Uniqueness

Formalizes Lemma A (Operator Covariance) and periodic Poisson symmetry uniqueness from Section 2
of Liao (`arXiv:2610.33115v1`) under standard Lean axioms:

1. **Coordinate partial derivative transformation**: transforms first and second partial
   derivatives under `AxisIsometry3` ($\sigma_i \in \{+1, -1\}$) without extraneous regularity
   hypotheses via `deriv_comp_mul_left` and `deriv_comp_sub_const`.
2. **Lemma A (`Operator Covariance`)**: proves covariance of the spatial gradient
   $\nabla' = \nabla$, scalar and vector Laplacians $\Delta' = \Delta$, spatial divergence
   $\nabla' \cdot = \nabla \cdot$, and convective derivative
   $(\mathbf{v}' \cdot \nabla')\mathbf{w}'$, along with their translation, reflection, and
   invariance-preservation corollaries.
3. **Periodicity preservation and periodic harmonic constancy**: proves that `AxisIsometry3`
   preserves $L$-periodicity and proves
   `eq_const_of_isPeriodicScalar_of_scalarLaplacian_eq_zero` via 1D integration by parts and
   iterated box energy integrals over $[0, L]^3$.
4. **Unconditional periodic Poisson symmetry**: proves that $L$-periodic continuous functions have
   `AxisIsometry3`-invariant box integrals over $[0, L]^3$, yielding
   `isScalarInvariant_of_scalarLaplacian_invariant` whenever $p \in C^\infty$ is $L$-periodic and
   $\Delta p$ is invariant.

## Main declarations

- `AxisIsometry3.sign_eq_one_or_neg_one`: sign dichotomy $\sigma_i \in \{+1, -1\}$.
- `partialDeriv_transformScalar`, `partialDeriv2_transformScalar`: partial derivative chain rules.
- `lemmaA_gradient_covariance`, `lemmaA_scalarLaplacian_covariance`,
  `lemmaA_vectorLaplacian_covariance`, `spatialDiv_transformVector`,
  `convectiveDeriv_transformVector`: Lemma A operator covariance statements.
- `IsScalarInvariant.spatialGrad`, `IsScalarInvariant.scalarLaplacian`,
  `IsVectorInvariant.vectorLaplacian`, `IsVectorInvariant.spatialDiv`,
  `IsVectorInvariant.convectiveDeriv`: symmetry preservation corollaries.
- `IsPeriodicScalar.transformScalar`, `IsPeriodicVector.transformVector`: periodicity under
  axis isometries.
- `eq_const_of_isPeriodicScalar_of_scalarLaplacian_eq_zero`: periodic harmonic functions are
  constant.
- `isScalarInvariant_of_scalarLaplacian_invariant`: invariance of $\Delta p$ implies invariance
  of $p$ for smooth periodic scalar fields.

## Source correspondence

- `3D-SSIT.tex`, Section 2 (`Lemma:A`, lines 171–199, and pressure
  uniqueness in Lemma B, lines 215–216, 236).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2610_33115

open MeasureTheory Set

/-! ### 1. Axis Isometry Signs and Partial Derivative Chain Rules -/

/-- Each axis orientation sign of an `AxisIsometry3` is either `1` or `-1`. -/
theorem AxisIsometry3.sign_eq_one_or_neg_one (τ : AxisIsometry3) (i : Fin 3) :
    τ.sign i = 1 ∨ τ.sign i = -1 := by
  have hsq : ((τ.sign i : ℝ) - 1) * ((τ.sign i : ℝ) + 1) = 0 := by
    have hs := τ.sign_sq i
    linarith
  rcases mul_eq_zero.mp hsq with h1 | h2
  · left
    exact_mod_cast (sub_eq_zero.mp h1)
  · right
    exact_mod_cast (eq_neg_of_add_eq_zero_left h2)

/-- Casting the axis orientation sign to `ℝ` yields `1` or `-1`. -/
theorem AxisIsometry3.sign_cast_eq_one_or_neg_one (τ : AxisIsometry3) (i : Fin 3) :
    (τ.sign i : ℝ) = 1 ∨ (τ.sign i : ℝ) = -1 := by
  rcases τ.sign_eq_one_or_neg_one i with h | h <;> simp [h]

@[simp]
theorem AxisIsometry3.translation_sign_cast (α : Fin 3 → ℝ) (i : Fin 3) :
    ((AxisIsometry3.translation α).sign i : ℝ) = 1 := by
  have h0 := AxisIsometry3.translation_apply α 0 i
  have h1 := AxisIsometry3.translation_apply α (fun _ ↦ 1) i
  rw [AxisIsometry3.apply_coord] at h0 h1
  simp only [Pi.zero_apply, mul_zero, zero_add, mul_one] at h0 h1
  linarith

@[simp]
theorem AxisIsometry3.reflection_sign_cast (β : Fin 3 → ℝ) (i : Fin 3) :
    ((AxisIsometry3.reflection β).sign i : ℝ) = -1 := by
  have h0 := AxisIsometry3.reflection_apply β 0 i
  have h1 := AxisIsometry3.reflection_apply β (fun _ ↦ 1) i
  rw [AxisIsometry3.apply_coord] at h0 h1
  simp only [Pi.zero_apply, mul_zero, zero_add, sub_zero, mul_one] at h0 h1
  linarith

private theorem invApply_update (τ : AxisIsometry3) (y : Vec3) (i : Fin 3) (s : ℝ) :
    τ.invApply (Function.update y i s) =
      Function.update (τ.invApply y) i ((τ.sign i : ℝ) * (s - τ.shift i)) := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp [AxisIsometry3.invApply_coord]
  · simp [AxisIsometry3.invApply_coord, Function.update_of_ne hji]

private theorem deriv_const_mul_uncond (c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    deriv (fun t ↦ c * g t) s = c * deriv g s := by
  simp

/-- First coordinate partial derivative under `AxisIsometry3` scalar pull-back:
$\partial_{y_i}(\phi(\tau^{-1}\mathbf{y})) = \sigma_i (\partial_{x_i}\phi)(\tau^{-1}\mathbf{y})$. -/
theorem partialDeriv_transformScalar (τ : AxisIsometry3) (i : Fin 3) (φ : ScalarField3)
    (y : Vec3) :
    partialDeriv i (τ.transformScalar φ) y =
      (τ.sign i : ℝ) * partialDeriv i φ (τ.invApply y) := by
  rw [partialDeriv_def, partialDeriv_def]
  have hfun : (fun s : ℝ ↦ τ.transformScalar φ (Function.update y i s)) =
      fun s ↦ (fun t ↦ φ (Function.update (τ.invApply y) i ((τ.sign i : ℝ) * t)))
        (s - τ.shift i) := by
    ext s
    rw [AxisIsometry3.transformScalar_apply, invApply_update]
  rw [hfun, deriv_comp_sub_const (f := fun t ↦ φ (Function.update (τ.invApply y) i
    ((τ.sign i : ℝ) * t))) (τ.shift i) (y i)]
  have hmul := deriv_comp_mul_left (τ.sign i : ℝ)
    (fun u ↦ φ (Function.update (τ.invApply y) i u)) (y i - τ.shift i)
  simpa [smul_eq_mul, AxisIsometry3.invApply_coord] using hmul

/-- Second coordinate partial derivative under `AxisIsometry3` scalar pull-back:
$\partial^2_{y_i}(\phi(\tau^{-1}\mathbf{y})) = (\partial^2_{x_i}\phi)(\tau^{-1}\mathbf{y})$. -/
theorem partialDeriv2_transformScalar (τ : AxisIsometry3) (i : Fin 3) (φ : ScalarField3)
    (y : Vec3) :
    partialDeriv2 i (τ.transformScalar φ) y = partialDeriv2 i φ (τ.invApply y) := by
  rw [partialDeriv2_def, partialDeriv2_def]
  have hfirst : partialDeriv i (τ.transformScalar φ) =
      fun z ↦ (τ.sign i : ℝ) * τ.transformScalar (partialDeriv i φ) z := by
    ext z
    rw [partialDeriv_transformScalar, AxisIsometry3.transformScalar_apply]
  rw [hfirst, partialDeriv_def]
  have hcmul : (fun s : ℝ ↦
      (τ.sign i : ℝ) * τ.transformScalar (partialDeriv i φ) (Function.update y i s)) =
      fun s ↦ (τ.sign i : ℝ) *
        (fun t ↦ τ.transformScalar (partialDeriv i φ) (Function.update y i t)) s := rfl
  rw [hcmul, deriv_const_mul_uncond, ← partialDeriv_def, partialDeriv_transformScalar]
  calc
    (τ.sign i : ℝ) * ((τ.sign i : ℝ) * partialDeriv i (partialDeriv i φ) (τ.invApply y))
      = ((τ.sign i : ℝ) ^ 2) * partialDeriv i (partialDeriv i φ) (τ.invApply y) := by ring
    _ = 1 * partialDeriv i (partialDeriv i φ) (τ.invApply y) := by rw [τ.sign_sq i]
    _ = partialDeriv i (partialDeriv i φ) (τ.invApply y) := one_mul _

/-! ### 2. Linearity Helpers and Smoothness of Coordinate Operators -/

private theorem partialDeriv_eq_fderiv {i : Fin 3} {φ : ScalarField3} {x : Vec3}
    (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv i φ x = fderiv ℝ φ x (Pi.single i 1) := by
  rw [partialDeriv_def]
  have hf : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hφ.hasFDerivAt
  exact (hf.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

private theorem hasDerivAt_update_partialDeriv {i : Fin 3} {φ : ScalarField3} {x : Vec3}
    (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun s : ℝ ↦ φ (Function.update x i s)) (partialDeriv i φ x) (x i) := by
  rw [partialDeriv_eq_fderiv hφ]
  have hf : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hφ.hasFDerivAt
  exact hf.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

private theorem partialDeriv_update_contDiff {n : WithTop ℕ∞} {φ : ScalarField3}
    (hφ : ContDiff ℝ n φ) (x : Vec3) (i : Fin 3) :
    ContDiff ℝ n (fun s : ℝ ↦ φ (Function.update x i s)) := by
  refine hφ.comp (contDiff_pi.2 fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hji
  · simp only [Function.update_self]
    exact contDiff_id
  · simp only [Function.update_of_ne hji]
    exact contDiff_const

/-- If `φ` is `C^{m+1}`, then `partialDeriv i φ` is `C^m`. -/
theorem contDiff_partialDeriv {m : ℕ} {φ : ScalarField3}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) (i : Fin 3) :
    ContDiff ℝ m (partialDeriv i φ) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have hfun : partialDeriv i φ = fun x ↦ fderiv ℝ φ x (Pi.single i 1) :=
    funext fun x ↦ partialDeriv_eq_fderiv (hd x)
  rw [hfun]
  exact (hφ.fderiv_right (m := (m : ℕ)) (by norm_cast)).clm_apply contDiff_const

/-- If `φ` is smooth ($C^\infty$), then `partialDeriv i φ` is smooth ($C^\infty$). -/
theorem contDiff_infty_partialDeriv {φ : ScalarField3}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ) := by
  rw [contDiff_infty] at hφ ⊢
  intro m
  exact contDiff_partialDeriv (hφ (m + 1)) i

/-- If `φ` is smooth ($C^\infty$), then `partialDeriv2 i φ` is smooth ($C^\infty$). -/
theorem contDiff_infty_partialDeriv2 {φ : ScalarField3}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv2 i φ) := by
  have hfun : partialDeriv2 i φ = partialDeriv i (partialDeriv i φ) := by
    ext x; rw [partialDeriv2_def]
  rw [hfun]
  exact contDiff_infty_partialDeriv (contDiff_infty_partialDeriv hφ i) i

/-- If `φ` is smooth ($C^\infty$), then `scalarLaplacian φ` is smooth ($C^\infty$). -/
theorem contDiff_infty_scalarLaplacian {φ : ScalarField3}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarLaplacian φ) := by
  have hfun : scalarLaplacian φ = fun x ↦ ∑ i : Fin 3, partialDeriv2 i φ x := by
    ext x; rw [scalarLaplacian_def]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_infty_partialDeriv2 hφ i

/-- Smoothness ($C^\infty$) is preserved by `AxisIsometry3.transformScalar`. -/
theorem contDiff_infty_transformScalar (τ : AxisIsometry3) {φ : ScalarField3}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (τ.transformScalar φ) := by
  have hfun : τ.transformScalar φ = φ ∘ τ.invApply := by
    ext y; rw [Function.comp_apply, AxisIsometry3.transformScalar_apply]
  rw [hfun]
  refine hφ.comp (contDiff_pi.2 fun i ↦ ?_)
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 ↦ y i) := contDiff_apply ℝ (fun _ ↦ ℝ) i
  simpa [AxisIsometry3.invApply_coord] using
    contDiff_const.mul (hi.sub contDiff_const)

/-- Constant scalar multiplication pulls out of `partialDeriv` even without differentiability. -/
theorem partialDeriv_const_mul (c : ℝ) (φ : ScalarField3) (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ c * φ y) x = c * partialDeriv i φ x := by
  rw [partialDeriv_def, partialDeriv_def]
  exact deriv_const_mul_uncond c (fun s ↦ φ (Function.update x i s)) (x i)

/-- First partial derivative of a sum of `C^1` functions. -/
theorem partialDeriv_add {φ ψ : ScalarField3} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ φ y + ψ y) x = partialDeriv i φ x + partialDeriv i ψ x := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have hd1 : DifferentiableAt ℝ (fun s ↦ φ (Function.update x i s)) (x i) :=
    (hasDerivAt_update_partialDeriv (hφ.differentiable (by norm_num) x)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun s ↦ ψ (Function.update x i s)) (x i) :=
    (hasDerivAt_update_partialDeriv (hψ.differentiable (by norm_num) x)).differentiableAt
  exact deriv_fun_add hd1 hd2

/-- First partial derivative of a difference of `C^1` functions. -/
theorem partialDeriv_sub {φ ψ : ScalarField3} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ φ y - ψ y) x = partialDeriv i φ x - partialDeriv i ψ x := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
  have hd1 : DifferentiableAt ℝ (fun s ↦ φ (Function.update x i s)) (x i) :=
    (hasDerivAt_update_partialDeriv (hφ.differentiable (by norm_num) x)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun s ↦ ψ (Function.update x i s)) (x i) :=
    (hasDerivAt_update_partialDeriv (hψ.differentiable (by norm_num) x)).differentiableAt
  exact deriv_fun_sub hd1 hd2

/-- Second partial derivative of a difference of `C^2` functions. -/
theorem partialDeriv2_sub {φ ψ : ScalarField3} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (i : Fin 3) (x : Vec3) :
    partialDeriv2 i (fun y ↦ φ y - ψ y) x = partialDeriv2 i φ x - partialDeriv2 i ψ x := by
  rw [partialDeriv2_def, partialDeriv2_def, partialDeriv2_def]
  have hfun :
      partialDeriv i (fun y ↦ φ y - ψ y) = fun y ↦ partialDeriv i φ y - partialDeriv i ψ y :=
    funext fun y ↦ partialDeriv_sub (hφ.of_le (by norm_num)) (hψ.of_le (by norm_num)) i y
  rw [hfun]
  have h1 : ContDiff ℝ 1 (partialDeriv i φ) := contDiff_partialDeriv (m := 1) hφ i
  have h2 : ContDiff ℝ 1 (partialDeriv i ψ) := contDiff_partialDeriv (m := 1) hψ i
  exact partialDeriv_sub h1 h2 i x

/-- Scalar Laplacian is subtractive on `C^2` functions. -/
theorem scalarLaplacian_sub {φ ψ : ScalarField3} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (x : Vec3) :
    scalarLaplacian (fun y ↦ φ y - ψ y) x = scalarLaplacian φ x - scalarLaplacian ψ x := by
  rw [scalarLaplacian_def, scalarLaplacian_def, scalarLaplacian_def]
  simp_rw [partialDeriv2_sub hφ hψ, Finset.sum_sub_distrib]

/-- Spatial divergence of a sum of `C^1` vector fields. -/
theorem spatialDiv_add {v w : VectorField3} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (x : Vec3) :
    spatialDiv (fun y ↦ v y + w y) x = spatialDiv v x + spatialDiv w x := by
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def]
  have hvc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y ↦ v y i) := fun i ↦ (contDiff_pi.1 hv) i
  have hwc : ∀ i : Fin 3, ContDiff ℝ 1 (fun y ↦ w y i) := fun i ↦ (contDiff_pi.1 hw) i
  simp_rw [Pi.add_apply, fun i ↦ partialDeriv_add (hvc i) (hwc i) i x, Finset.sum_add_distrib]

/-- Spatial divergence of a constant scalar multiple of a vector field. -/
theorem spatialDiv_const_mul (c : ℝ) (v : VectorField3) (x : Vec3) :
    spatialDiv (fun y ↦ c • v y) x = c * spatialDiv v x := by
  rw [spatialDiv_def, spatialDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Pi.smul_apply, smul_eq_mul] using partialDeriv_const_mul c (fun y ↦ v y i) i x

/-- Vector Laplacian of a sum of `C^2` vector fields. -/
theorem vectorLaplacian_add {v w : VectorField3} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (x : Vec3) :
    vectorLaplacian (fun y ↦ v y + w y) x = vectorLaplacian v x + vectorLaplacian w x := by
  ext j
  rw [vectorLaplacian_apply, Pi.add_apply, vectorLaplacian_apply, vectorLaplacian_apply,
    scalarLaplacian_def, scalarLaplacian_def, scalarLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvc : ContDiff ℝ 2 (fun y ↦ v y j) := (contDiff_pi.1 hv) j
  have hwc : ContDiff ℝ 2 (fun y ↦ w y j) := (contDiff_pi.1 hw) j
  have hfun : partialDeriv i (fun y ↦ (v y + w y) j) =
      fun y ↦ partialDeriv i (fun z ↦ v z j) y + partialDeriv i (fun z ↦ w z j) y := by
    ext y
    simpa [Pi.add_apply] using
      partialDeriv_add (hvc.of_le (by norm_num)) (hwc.of_le (by norm_num)) i y
  rw [partialDeriv2_def, partialDeriv2_def, partialDeriv2_def, hfun]
  exact partialDeriv_add (contDiff_partialDeriv (m := 1) hvc i)
    (contDiff_partialDeriv (m := 1) hwc i) i x

/-! ### 3. Lemma A: Operator Covariance and Invariance Preservation -/

/-- **Lemma A (Gradient covariance, Eq. (15) & Eq. (17))**:
$\nabla'(\phi')(\mathbf{y}) = (\nabla \phi)'(\mathbf{y})$ in the transformed coordinate system
$O'$. -/
theorem lemmaA_gradient_covariance (τ : AxisIsometry3) (φ : ScalarField3) (y : Vec3) :
    spatialGrad (τ.transformScalar φ) y = τ.transformVector (spatialGrad φ) y := by
  ext j
  rw [spatialGrad_apply, AxisIsometry3.transformVector_apply, spatialGrad_apply,
    partialDeriv_transformScalar]

/-- Explicit gradient covariance for a pure coordinate translation $x'_i = x_i + \alpha_i$
(Eqs. (14)–(15)). -/
theorem lemmaA_gradient_translation (α : Fin 3 → ℝ) (φ : ScalarField3) (x : Vec3) :
    spatialGrad ((AxisIsometry3.translation α).transformScalar φ)
        ((AxisIsometry3.translation α).apply x) =
      spatialGrad φ x := by
  ext j
  rw [lemmaA_gradient_covariance, AxisIsometry3.transformVector_apply_forward,
    AxisIsometry3.translation_sign_cast, one_mul]

/-- Explicit componentwise gradient relation for a pure coordinate reflection
$x'_i = \beta_i - x_i$ (Eqs. (16)–(17)). -/
theorem lemmaA_gradient_reflection (β : Fin 3 → ℝ) (φ : ScalarField3) (x : Vec3) (j : Fin 3) :
    partialDeriv j ((AxisIsometry3.reflection β).transformScalar φ)
        ((AxisIsometry3.reflection β).apply x) =
      -partialDeriv j φ x := by
  rw [partialDeriv_transformScalar, AxisIsometry3.invApply_apply,
    AxisIsometry3.reflection_sign_cast, neg_one_mul]

/-- **Lemma A (Scalar Laplacian covariance, Eq. (18))**:
$\Delta'(\phi')(\mathbf{y}) = (\Delta \phi)(\tau^{-1}(\mathbf{y})) = (\Delta \phi)'(\mathbf{y})$. -/
theorem lemmaA_scalarLaplacian_covariance (τ : AxisIsometry3) (φ : ScalarField3) (y : Vec3) :
    scalarLaplacian (τ.transformScalar φ) y = τ.transformScalar (scalarLaplacian φ) y := by
  rw [scalarLaplacian_def, AxisIsometry3.transformScalar_apply, scalarLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact partialDeriv2_transformScalar τ i φ y

/-- **Lemma A (Vector Laplacian covariance, Eq. (18))**:
$\Delta'(\mathbf{v}')(\mathbf{y}) = (\Delta \mathbf{v})'(\mathbf{y})$. -/
theorem lemmaA_vectorLaplacian_covariance (τ : AxisIsometry3) (v : VectorField3) (y : Vec3) :
    vectorLaplacian (τ.transformVector v) y = τ.transformVector (vectorLaplacian v) y := by
  ext j
  rw [vectorLaplacian_apply, AxisIsometry3.transformVector_apply, vectorLaplacian_apply]
  have hcomp : (fun z ↦ τ.transformVector v z j) =
      fun z ↦ (τ.sign j : ℝ) * τ.transformScalar (fun w ↦ v w j) z := by
    ext z
    rw [AxisIsometry3.transformVector_apply, AxisIsometry3.transformScalar_apply]
  rw [hcomp, scalarLaplacian_def, scalarLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv2_def, partialDeriv2_def]
  have hp1 : partialDeriv i (fun z ↦ (τ.sign j : ℝ) * τ.transformScalar (fun w ↦ v w j) z) =
      fun z ↦ (τ.sign j : ℝ) * partialDeriv i (τ.transformScalar (fun w ↦ v w j)) z :=
    funext fun z ↦ partialDeriv_const_mul _ _ i z
  rw [hp1, partialDeriv_const_mul, ← partialDeriv2_def, ← partialDeriv2_def,
    partialDeriv2_transformScalar]

/-- **Divergence covariance**:
$\nabla' \cdot \mathbf{v}'(\mathbf{y}) = (\nabla \cdot \mathbf{v})'(\mathbf{y})$. -/
theorem spatialDiv_transformVector (τ : AxisIsometry3) (v : VectorField3) (y : Vec3) :
    spatialDiv (τ.transformVector v) y = τ.transformScalar (spatialDiv v) y := by
  rw [spatialDiv_def, AxisIsometry3.transformScalar_apply, spatialDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun z ↦ τ.transformVector v z i) =
      fun z ↦ (τ.sign i : ℝ) * τ.transformScalar (fun w ↦ v w i) z := by
    ext z
    rw [AxisIsometry3.transformVector_apply, AxisIsometry3.transformScalar_apply]
  rw [hcomp, partialDeriv_const_mul, partialDeriv_transformScalar]
  calc
    (τ.sign i : ℝ) * ((τ.sign i : ℝ) * partialDeriv i (fun w ↦ v w i) (τ.invApply y))
      = ((τ.sign i : ℝ) ^ 2) * partialDeriv i (fun w ↦ v w i) (τ.invApply y) := by ring
    _ = 1 * partialDeriv i (fun w ↦ v w i) (τ.invApply y) := by rw [τ.sign_sq i]
    _ = partialDeriv i (fun w ↦ v w i) (τ.invApply y) := one_mul _

/-- **Convective derivative covariance**:
$((\mathbf{v}' \cdot \nabla') \mathbf{w}')(\mathbf{y}) =
((\mathbf{v} \cdot \nabla) \mathbf{w})'(\mathbf{y})$. -/
theorem convectiveDeriv_transformVector (τ : AxisIsometry3) (v w : VectorField3) (y : Vec3) :
    convectiveDeriv (τ.transformVector v) (τ.transformVector w) y =
      τ.transformVector (convectiveDeriv v w) y := by
  ext j
  rw [convectiveDeriv_apply, AxisIsometry3.transformVector_apply, convectiveDeriv_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun z ↦ τ.transformVector w z j) =
      fun z ↦ (τ.sign j : ℝ) * τ.transformScalar (fun u ↦ w u j) z := by
    ext z
    rw [AxisIsometry3.transformVector_apply, AxisIsometry3.transformScalar_apply]
  rw [AxisIsometry3.transformVector_apply, hcomp, partialDeriv_const_mul,
    partialDeriv_transformScalar]
  calc
    (τ.sign i : ℝ) * v (τ.invApply y) i *
        ((τ.sign j : ℝ) * ((τ.sign i : ℝ) * partialDeriv i (fun u ↦ w u j) (τ.invApply y)))
      = (τ.sign j : ℝ) * (((τ.sign i : ℝ) ^ 2) *
          (v (τ.invApply y) i * partialDeriv i (fun u ↦ w u j) (τ.invApply y))) := by ring
    _ = (τ.sign j : ℝ) * (1 *
          (v (τ.invApply y) i * partialDeriv i (fun u ↦ w u j) (τ.invApply y))) := by
        rw [τ.sign_sq i]
    _ = (τ.sign j : ℝ) * (v (τ.invApply y) i * partialDeriv i (fun u ↦ w u j) (τ.invApply y)) :=
        by rw [one_mul]

/-- Spatial gradient preserves scalar symmetry under `AxisIsometry3`. -/
theorem IsScalarInvariant.spatialGrad {τ : AxisIsometry3} {φ : ScalarField3}
    (h : IsScalarInvariant τ φ) :
    IsVectorInvariant τ (spatialGrad φ) := by
  rw [isVectorInvariant_def]
  intro y
  have hfun : τ.transformScalar φ = φ := by
    ext x
    rw [isScalarInvariant_def] at h
    exact h x
  rw [← lemmaA_gradient_covariance, hfun]

/-- Scalar Laplacian preserves scalar symmetry under `AxisIsometry3`. -/
theorem IsScalarInvariant.scalarLaplacian {τ : AxisIsometry3} {φ : ScalarField3}
    (h : IsScalarInvariant τ φ) :
    IsScalarInvariant τ (scalarLaplacian φ) := by
  rw [isScalarInvariant_def]
  intro y
  have hfun : τ.transformScalar φ = φ := by
    ext x
    rw [isScalarInvariant_def] at h
    exact h x
  rw [← lemmaA_scalarLaplacian_covariance, hfun]

/-- Vector Laplacian preserves vector symmetry under `AxisIsometry3`. -/
theorem IsVectorInvariant.vectorLaplacian {τ : AxisIsometry3} {v : VectorField3}
    (h : IsVectorInvariant τ v) :
    IsVectorInvariant τ (vectorLaplacian v) := by
  rw [isVectorInvariant_def]
  intro y
  have hfun : τ.transformVector v = v := by
    ext x j
    rw [isVectorInvariant_def] at h
    exact congr_fun (h x) j
  rw [← lemmaA_vectorLaplacian_covariance, hfun]

/-- Spatial divergence maps a $\tau$-invariant vector field to a $\tau$-invariant scalar field. -/
theorem IsVectorInvariant.spatialDiv {τ : AxisIsometry3} {v : VectorField3}
    (h : IsVectorInvariant τ v) :
    IsScalarInvariant τ (spatialDiv v) := by
  rw [isScalarInvariant_def]
  intro y
  have hfun : τ.transformVector v = v := by
    ext x j
    rw [isVectorInvariant_def] at h
    exact congr_fun (h x) j
  rw [← spatialDiv_transformVector, hfun]

/-- Convective derivative preserves vector symmetry under `AxisIsometry3`. -/
theorem IsVectorInvariant.convectiveDeriv {τ : AxisIsometry3} {v w : VectorField3}
    (hv : IsVectorInvariant τ v) (hw : IsVectorInvariant τ w) :
    IsVectorInvariant τ (convectiveDeriv v w) := by
  rw [isVectorInvariant_def]
  intro y
  have hfv : τ.transformVector v = v := by
    ext x j; rw [isVectorInvariant_def] at hv; exact congr_fun (hv x) j
  have hfw : τ.transformVector w = w := by
    ext x j; rw [isVectorInvariant_def] at hw; exact congr_fun (hw x) j
  rw [← convectiveDeriv_transformVector, hfv, hfw]

/-! ### 4. Periodicity Preservation and Periodic Harmonic Constancy -/

private theorem isPeriodicScalar_sub_period {L : ℝ} {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) (x : Vec3) (i : Fin 3) :
    φ (Function.update x i (x i - L)) = φ x := by
  rw [isPeriodicScalar_def] at hper
  have h := hper (Function.update x i (x i - L)) i
  have hu : Function.update (Function.update x i (x i - L)) i
      (Function.update x i (x i - L) i + L) = x := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [Function.update_of_ne hji]
  rw [hu] at h
  exact h.symm

/-- Every `AxisIsometry3` preserves spatial $L$-periodicity of scalar fields. -/
theorem IsPeriodicScalar.transformScalar {L : ℝ} (τ : AxisIsometry3) {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) :
    IsPeriodicScalar L (τ.transformScalar φ) := by
  rw [isPeriodicScalar_def]
  intro y i
  rw [AxisIsometry3.transformScalar_apply, AxisIsometry3.transformScalar_apply, invApply_update]
  rcases τ.sign_cast_eq_one_or_neg_one i with hpos | hneg
  · have hcoord : (τ.sign i : ℝ) * (y i + L - τ.shift i) = τ.invApply y i + L := by
      rw [AxisIsometry3.invApply_coord, hpos]; ring
    rw [hcoord]
    rw [isPeriodicScalar_def] at hper
    simpa [Function.update_eq_self] using hper (τ.invApply y) i
  · have hcoord : (τ.sign i : ℝ) * (y i + L - τ.shift i) = τ.invApply y i - L := by
      rw [AxisIsometry3.invApply_coord, hneg]; ring
    rw [hcoord]
    exact isPeriodicScalar_sub_period hper (τ.invApply y) i

/-- Every `AxisIsometry3` preserves spatial $L$-periodicity of vector fields. -/
theorem IsPeriodicVector.transformVector {L : ℝ} (τ : AxisIsometry3) {v : VectorField3}
    (hper : IsPeriodicVector L v) :
    IsPeriodicVector L (τ.transformVector v) := by
  rw [isPeriodicVector_def]
  intro y i
  ext j
  rw [AxisIsometry3.transformVector_apply, AxisIsometry3.transformVector_apply]
  have hper_j : IsPeriodicScalar L (fun z ↦ v z j) := by
    rw [isPeriodicScalar_def]
    intro x k
    rw [isPeriodicVector_def] at hper
    exact congr_fun (hper x k) j
  have htr := (IsPeriodicScalar.transformScalar τ hper_j)
  rw [isPeriodicScalar_def] at htr
  simpa [AxisIsometry3.transformScalar_apply] using congrArg (fun r ↦ (τ.sign j : ℝ) * r)
    (htr y i)

/-- Spatial $L$-periodicity of a difference of scalar fields. -/
theorem IsPeriodicScalar.sub {L : ℝ} {φ ψ : ScalarField3}
    (hφ : IsPeriodicScalar L φ) (hψ : IsPeriodicScalar L ψ) :
    IsPeriodicScalar L (fun x ↦ φ x - ψ x) := by
  rw [isPeriodicScalar_def] at hφ hψ ⊢
  intro x i
  rw [hφ x i, hψ x i]

private theorem isPeriodicScalar_coord_periodic {L : ℝ} {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) (x : Vec3) (i : Fin 3) :
    Function.Periodic (fun s ↦ φ (Function.update x i s)) L := by
  intro s
  dsimp only
  have hu : Function.update x i (s + L) =
      Function.update (Function.update x i s) i (Function.update x i s i + L) := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [Function.update_of_ne hji]
  rw [hu]
  rw [isPeriodicScalar_def] at hper
  exact hper (Function.update x i s) i

private theorem isPeriodicScalar_partialDeriv {L : ℝ} {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) (i : Fin 3) :
    IsPeriodicScalar L (partialDeriv i φ) := by
  rw [isPeriodicScalar_def]
  intro x k
  rcases eq_or_ne k i with rfl | hki
  · rw [partialDeriv_def, partialDeriv_def, Function.update_self]
    have hfun : (fun s ↦ φ (Function.update (Function.update x k (x k + L)) k s)) =
        fun s ↦ φ (Function.update x k s) := by
      ext s
      rw [Function.update_idem]
    rw [hfun]
    have hp := isPeriodicScalar_coord_periodic hper x k
    have hshift : (fun s ↦ φ (Function.update x k (s + L))) =
        fun s ↦ φ (Function.update x k s) := funext hp
    have hderiv := deriv_comp_add_const (fun s ↦ φ (Function.update x k s)) L (x k)
    rw [← hderiv]
    exact congrArg (fun f ↦ deriv f (x k)) hshift
  · rw [partialDeriv_def, partialDeriv_def, Function.update_of_ne hki.symm]
    have hfun : (fun s ↦ φ (Function.update (Function.update x k (x k + L)) i s)) =
        fun s ↦ φ (Function.update x i s) := by
      ext s
      rw [Function.update_comm hki]
      have hxk : Function.update x i s k = x k := Function.update_of_ne hki s x
      rw [← hxk]
      rw [isPeriodicScalar_def] at hper
      exact hper (Function.update x i s) k
    rw [hfun]

private noncomputable def boxInt3 (L : ℝ) (F : ScalarField3) : ℝ :=
  ∫ x₀ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂]

private theorem boxInt3_nonneg {L : ℝ} (hL : 0 ≤ L) {F : ScalarField3} (hF : ∀ x, 0 ≤ F x) :
    0 ≤ boxInt3 L F := by
  refine intervalIntegral.integral_nonneg hL fun x₀ _ ↦ ?_
  refine intervalIntegral.integral_nonneg hL fun x₁ _ ↦ ?_
  exact intervalIntegral.integral_nonneg hL fun x₂ _ ↦ hF ![x₀, x₁, x₂]

private theorem continuous_boxInt3_inner1 {F : ScalarField3} (hF : Continuous F) (L x₀ : ℝ) :
    Continuous (fun x₁ ↦ ∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂]) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
  have hvec : Continuous (fun p : ℝ × ℝ ↦ ![x₀, p.1, p.2]) := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j
    · simpa using continuous_const
    · simpa using continuous_fst
    · simpa using continuous_snd
  exact hF.comp hvec

private theorem continuous_boxInt3_inner0 {F : ScalarField3} (hF : Continuous F) (L : ℝ) :
    Continuous (fun x₀ ↦ ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂]) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
  change Continuous (fun p : ℝ × ℝ ↦ ∫ x₂ in (0 : ℝ)..L, F ![p.1, p.2, x₂])
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
  have hvec : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ![p.1.1, p.1.2, p.2]) := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  exact hF.comp hvec

private theorem boxInt3_add {L : ℝ} {F G : ScalarField3} (hF : Continuous F) (hG : Continuous G) :
    boxInt3 L (fun x ↦ F x + G x) = boxInt3 L F + boxInt3 L G := by
  unfold boxInt3
  have hc : ∀ (x₀ x₁ : ℝ),
      Continuous (fun x₂ ↦ F ![x₀, x₁, x₂]) ∧ Continuous (fun x₂ ↦ G ![x₀, x₁, x₂]) := by
    intro x₀ x₁
    have hvec : Continuous (fun x₂ : ℝ ↦ ![x₀, x₁, x₂]) := by
      rw [continuous_pi_iff]
      intro j
      fin_cases j
      · simpa using continuous_const
      · simpa using continuous_const
      · exact continuous_id
    exact ⟨hF.comp hvec, hG.comp hvec⟩
  have h2 : ∀ x₀ x₁ : ℝ,
      (∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂] + G ![x₀, x₁, x₂]) =
        (∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂]) + ∫ x₂ in (0 : ℝ)..L, G ![x₀, x₁, x₂] := by
    intro x₀ x₁
    exact intervalIntegral.integral_add ((hc x₀ x₁).1.intervalIntegrable 0 L)
      ((hc x₀ x₁).2.intervalIntegrable 0 L)
  simp_rw [h2]
  have h1 : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..L,
          (∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂]) + ∫ x₂ in (0 : ℝ)..L, G ![x₀, x₁, x₂]) =
        (∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂]) +
          ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, G ![x₀, x₁, x₂] := by
    intro x₀
    exact intervalIntegral.integral_add ((continuous_boxInt3_inner1 hF L x₀).intervalIntegrable 0 L)
      ((continuous_boxInt3_inner1 hG L x₀).intervalIntegrable 0 L)
  simp_rw [h1]
  exact intervalIntegral.integral_add ((continuous_boxInt3_inner0 hF L).intervalIntegrable 0 L)
    ((continuous_boxInt3_inner0 hG L).intervalIntegrable 0 L)

private theorem boxInt3_eq_zero_of_nonneg_of_continuous {L : ℝ} (hL : 0 < L) {F : ScalarField3}
    (hFc : Continuous F) (hFnn : ∀ x, 0 ≤ F x) (hzero : boxInt3 L F = 0)
    {x₀ x₁ x₂ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) (hx₁ : x₁ ∈ Icc 0 L) (hx₂ : x₂ ∈ Icc 0 L) :
    F ![x₀, x₁, x₂] = 0 := by
  have h0cont := continuous_boxInt3_inner0 hFc L
  have h0_nn : ∀ t : ℝ, 0 ≤ ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![t, x₁, x₂] := by
    intro t
    refine intervalIntegral.integral_nonneg hL.le fun s _ ↦ ?_
    exact intervalIntegral.integral_nonneg hL.le fun u _ ↦ hFnn ![t, s, u]
  have h0_ae : (fun t ↦ ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![t, x₁, x₂]) =ᵐ[
      volume.restrict (Ioc 0 L ∪ Ioc L 0)] 0 := by
    rw [← intervalIntegral.integral_eq_zero_iff_of_nonneg_ae]
    · exact hzero
    · exact Filter.Eventually.of_forall h0_nn
    · exact h0cont.intervalIntegrable 0 L
  have h0_res : (fun t ↦ ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![t, x₁, x₂]) =ᵐ[
      volume.restrict (Icc 0 L)] 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    simpa [Ioc_eq_empty (not_lt.mpr hL.le), union_empty] using h0_ae
  have h0_eq : ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂] = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume hL.ne h0_res h0cont.continuousOn continuousOn_const hx₀
  have h1cont := continuous_boxInt3_inner1 hFc L x₀
  have h1_nn : ∀ s : ℝ, 0 ≤ ∫ x₂ in (0 : ℝ)..L, F ![x₀, s, x₂] := fun s ↦
    intervalIntegral.integral_nonneg hL.le fun u _ ↦ hFnn ![x₀, s, u]
  have h1_ae : (fun s ↦ ∫ x₂ in (0 : ℝ)..L, F ![x₀, s, x₂]) =ᵐ[
      volume.restrict (Ioc 0 L ∪ Ioc L 0)] 0 := by
    rw [← intervalIntegral.integral_eq_zero_iff_of_nonneg_ae]
    · exact h0_eq
    · exact Filter.Eventually.of_forall h1_nn
    · exact h1cont.intervalIntegrable 0 L
  have h1_res : (fun s ↦ ∫ x₂ in (0 : ℝ)..L, F ![x₀, s, x₂]) =ᵐ[
      volume.restrict (Icc 0 L)] 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    simpa [Ioc_eq_empty (not_lt.mpr hL.le), union_empty] using h1_ae
  have h1_eq : ∫ x₂ in (0 : ℝ)..L, F ![x₀, x₁, x₂] = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume hL.ne h1_res h1cont.continuousOn continuousOn_const hx₁
  have h2cont : Continuous (fun u ↦ F ![x₀, x₁, u]) := by
    have hvec : Continuous (fun u : ℝ ↦ ![x₀, x₁, u]) := by
      rw [continuous_pi_iff]
      intro j
      fin_cases j
      · simpa using continuous_const
      · simpa using continuous_const
      · exact continuous_id
    exact hFc.comp hvec
  have h2_ae : (fun u ↦ F ![x₀, x₁, u]) =ᵐ[volume.restrict (Ioc 0 L ∪ Ioc L 0)] 0 := by
    rw [← intervalIntegral.integral_eq_zero_iff_of_nonneg_ae]
    · exact h1_eq
    · exact Filter.Eventually.of_forall fun u ↦ hFnn ![x₀, x₁, u]
    · exact h2cont.intervalIntegrable 0 L
  have h2_res : (fun u ↦ F ![x₀, x₁, u]) =ᵐ[volume.restrict (Icc 0 L)] 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    simpa [Ioc_eq_empty (not_lt.mpr hL.le), union_empty] using h2_ae
  exact Measure.eqOn_Icc_of_ae_eq volume hL.ne h2_res h2cont.continuousOn continuousOn_const hx₂

private theorem integral_mul_second_deriv_periodic {L : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hper : Function.Periodic g L) :
    ∫ s in (0 : ℝ)..L, g s * deriv (deriv g) s = -∫ s in (0 : ℝ)..L, (deriv g s) ^ 2 := by
  have h1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hd : Differentiable ℝ g := h1.differentiable (by positivity)
  have hd' : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hc' : Continuous (deriv g) := hd'.continuous
  have hc'' : Continuous (deriv (deriv g)) :=
    (ContDiff.deriv' (n := (0 : WithTop ℕ∞))
      (ContDiff.deriv' (n := (1 : WithTop ℕ∞)) hg)).continuous
  have hper' : Function.Periodic (deriv g) L := by
    intro s
    have hshift : (fun t ↦ g (t + L)) = g := funext hper
    have hderiv := deriv_comp_add_const g L s
    rw [← hderiv]
    exact congrArg (fun f ↦ deriv f s) hshift
  have hcont_prod : Continuous (fun s ↦ deriv g s * deriv g s + g s * deriv (deriv g) s) :=
    (hc'.mul hc').add (hg.continuous.mul hc'')
  have hftc := intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ)) (b := L)
    (fun t ↦ g t * deriv g t)
    (f' := fun s ↦ deriv g s * deriv g s + g s * deriv (deriv g) s)
    (funext fun s ↦ ((hd s).hasDerivAt.mul (hd' s).hasDerivAt).deriv)
    (fun s _ ↦ (hd s).mul (hd' s)) hcont_prod.continuousOn
  have hbd : g L * deriv g L - g 0 * deriv g 0 = 0 := by
    have hgL : g L = g 0 := by simpa using hper 0
    have hdgL : deriv g L = deriv g 0 := by simpa using hper' 0
    rw [hgL, hdgL, sub_self]
  rw [hbd] at hftc
  have hadd :
      (∫ s in (0 : ℝ)..L, deriv g s * deriv g s + g s * deriv (deriv g) s) =
        (∫ s in (0 : ℝ)..L, (deriv g s) ^ 2) + ∫ s in (0 : ℝ)..L, g s * deriv (deriv g) s := by
    have hsq : (fun s ↦ deriv g s * deriv g s) = fun s ↦ (deriv g s) ^ 2 := by
      ext s; rw [sq]
    rw [intervalIntegral.integral_add (f := fun s ↦ deriv g s * deriv g s)
      (g := fun s ↦ g s * deriv (deriv g) s) ((hc'.mul hc').intervalIntegrable 0 L)
      ((hg.continuous.mul hc'').intervalIntegrable 0 L), hsq]
  linarith

private theorem partialDeriv2_eq_deriv_deriv (i : Fin 3) (φ : ScalarField3) (x : Vec3) :
    partialDeriv2 i φ x = deriv (deriv (fun s ↦ φ (Function.update x i s))) (x i) := by
  rw [partialDeriv2_def, partialDeriv_def]
  congr 1
  ext s
  rw [partialDeriv_def, Function.update_self]
  have hfun : (fun t ↦ φ (Function.update (Function.update x i s) i t)) =
      fun t ↦ φ (Function.update x i t) := by
    ext t; rw [Function.update_idem]
  rw [hfun]

private theorem intervalIntegral_swap_of_continuous {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F x y) =
      ∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  have hIcc : IntegrableOn (Function.uncurry F) (Icc 0 L ×ˢ Icc 0 L) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hIcc.mono_set ?_
  rw [uIoc_of_le hL.le]
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private theorem boxInt3_mul_partialDeriv2_two {L : ℝ} {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) (hφ : ContDiff ℝ 2 φ) :
    boxInt3 L (fun x ↦ φ x * partialDeriv2 2 φ x) =
      -boxInt3 L (fun x ↦ (partialDeriv 2 φ x) ^ 2) := by
  unfold boxInt3
  have hinner : ∀ x₀ x₁ : ℝ,
      (∫ x₂ in (0 : ℝ)..L, φ ![x₀, x₁, x₂] * partialDeriv2 2 φ ![x₀, x₁, x₂]) =
        -∫ x₂ in (0 : ℝ)..L, (partialDeriv 2 φ ![x₀, x₁, x₂]) ^ 2 := by
    intro x₀ x₁
    let g : ℝ → ℝ := fun s ↦ φ (Function.update ![x₀, x₁, 0] 2 s)
    have hg_eq : ∀ s : ℝ, ![x₀, x₁, s] = Function.update ![x₀, x₁, 0] 2 s := by
      intro s; ext j; fin_cases j <;> simp
    have hg2 : ContDiff ℝ 2 g := partialDeriv_update_contDiff hφ ![x₀, x₁, 0] 2
    have hgper : Function.Periodic g L := isPeriodicScalar_coord_periodic hper ![x₀, x₁, 0] 2
    have hibp := integral_mul_second_deriv_periodic hg2 hgper
    have hLhs : (fun s ↦ φ ![x₀, x₁, s] * partialDeriv2 2 φ ![x₀, x₁, s]) =
        fun s ↦ g s * deriv (deriv g) s := by
      ext s
      rw [hg_eq s, partialDeriv2_eq_deriv_deriv 2 φ]
      have hupd : (fun t ↦ φ (Function.update (Function.update ![x₀, x₁, 0] 2 s) 2 t)) = g := by
        ext t; rw [Function.update_idem]
      simp only [Function.update_self]
      rw [hupd]
    have hRhs : (fun s ↦ (partialDeriv 2 φ ![x₀, x₁, s]) ^ 2) = fun s ↦ (deriv g s) ^ 2 := by
      ext s
      rw [hg_eq s, partialDeriv_def]
      have hupd : (fun t ↦ φ (Function.update (Function.update ![x₀, x₁, 0] 2 s) 2 t)) = g := by
        ext t; rw [Function.update_idem]
      simp only [Function.update_self]
      rw [hupd]
    rw [hLhs, hRhs, hibp]
  simp_rw [hinner, intervalIntegral.integral_neg]

private theorem boxInt3_mul_partialDeriv2_one {L : ℝ} (hL : 0 < L) {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) (hφ : ContDiff ℝ 2 φ) :
    boxInt3 L (fun x ↦ φ x * partialDeriv2 1 φ x) =
      -boxInt3 L (fun x ↦ (partialDeriv 1 φ x) ^ 2) := by
  unfold boxInt3
  have hp2 : Continuous (partialDeriv2 1 φ) := by
    have h1 : ContDiff ℝ 1 (partialDeriv 1 φ) := contDiff_partialDeriv (m := 1) hφ 1
    have hfun : partialDeriv2 1 φ = partialDeriv 1 (partialDeriv 1 φ) := by
      ext z; rw [partialDeriv2_def]
    rw [hfun]
    exact (contDiff_partialDeriv (m := 0) h1 1).continuous
  have hp1 : Continuous (partialDeriv 1 φ) := (contDiff_partialDeriv (m := 1) hφ 1).continuous
  have hswap1 : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          φ ![x₀, x₁, x₂] * partialDeriv2 1 φ ![x₀, x₁, x₂]) =
        ∫ x₂ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..L,
          φ ![x₀, x₁, x₂] * partialDeriv2 1 φ ![x₀, x₁, x₂] := by
    intro x₀
    refine intervalIntegral_swap_of_continuous hL ?_
    have hvec : Continuous (fun p : ℝ × ℝ ↦ ![x₀, p.1, p.2]) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · simpa using continuous_const
      · exact continuous_fst
      · exact continuous_snd
    exact (hφ.continuous.comp hvec).mul (hp2.comp hvec)
  have hinner : ∀ x₀ x₂ : ℝ,
      (∫ x₁ in (0 : ℝ)..L, φ ![x₀, x₁, x₂] * partialDeriv2 1 φ ![x₀, x₁, x₂]) =
        -∫ x₁ in (0 : ℝ)..L, (partialDeriv 1 φ ![x₀, x₁, x₂]) ^ 2 := by
    intro x₀ x₂
    let g : ℝ → ℝ := fun s ↦ φ (Function.update ![x₀, 0, x₂] 1 s)
    have hg_eq : ∀ s : ℝ, ![x₀, s, x₂] = Function.update ![x₀, 0, x₂] 1 s := by
      intro s; ext j; fin_cases j <;> simp
    have hg2 : ContDiff ℝ 2 g := partialDeriv_update_contDiff hφ ![x₀, 0, x₂] 1
    have hgper : Function.Periodic g L := isPeriodicScalar_coord_periodic hper ![x₀, 0, x₂] 1
    have hibp := integral_mul_second_deriv_periodic hg2 hgper
    have hLhs : (fun s ↦ φ ![x₀, s, x₂] * partialDeriv2 1 φ ![x₀, s, x₂]) =
        fun s ↦ g s * deriv (deriv g) s := by
      ext s
      rw [hg_eq s, partialDeriv2_eq_deriv_deriv 1 φ]
      have hupd : (fun t ↦ φ (Function.update (Function.update ![x₀, 0, x₂] 1 s) 1 t)) = g := by
        ext t; rw [Function.update_idem]
      simp only [Function.update_self]
      rw [hupd]
    have hRhs : (fun s ↦ (partialDeriv 1 φ ![x₀, s, x₂]) ^ 2) = fun s ↦ (deriv g s) ^ 2 := by
      ext s
      rw [hg_eq s, partialDeriv_def]
      have hupd : (fun t ↦ φ (Function.update (Function.update ![x₀, 0, x₂] 1 s) 1 t)) = g := by
        ext t; rw [Function.update_idem]
      simp only [Function.update_self]
      rw [hupd]
    rw [hLhs, hRhs, hibp]
  have hswap2 : ∀ x₀ : ℝ,
      (∫ x₂ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..L, (partialDeriv 1 φ ![x₀, x₁, x₂]) ^ 2) =
        ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, (partialDeriv 1 φ ![x₀, x₁, x₂]) ^ 2 := by
    intro x₀
    refine (intervalIntegral_swap_of_continuous hL ?_).symm
    have hvec : Continuous (fun p : ℝ × ℝ ↦ ![x₀, p.1, p.2]) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · simpa using continuous_const
      · exact continuous_fst
      · exact continuous_snd
    exact (hp1.comp hvec).pow 2
  simp_rw [hswap1, hinner, intervalIntegral.integral_neg, hswap2]

private theorem boxInt3_mul_partialDeriv2_zero {L : ℝ} (hL : 0 < L) {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) (hφ : ContDiff ℝ 2 φ) :
    boxInt3 L (fun x ↦ φ x * partialDeriv2 0 φ x) =
      -boxInt3 L (fun x ↦ (partialDeriv 0 φ x) ^ 2) := by
  unfold boxInt3
  have hp2 : Continuous (partialDeriv2 0 φ) := by
    have h1 : ContDiff ℝ 1 (partialDeriv 0 φ) := contDiff_partialDeriv (m := 1) hφ 0
    have hfun : partialDeriv2 0 φ = partialDeriv 0 (partialDeriv 0 φ) := by
      ext z; rw [partialDeriv2_def]
    rw [hfun]
    exact (contDiff_partialDeriv (m := 0) h1 0).continuous
  have hp1 : Continuous (partialDeriv 0 φ) := (contDiff_partialDeriv (m := 1) hφ 0).continuous
  have hF_lhs : Continuous (fun x : Vec3 ↦ φ x * partialDeriv2 0 φ x) :=
    hφ.continuous.mul hp2
  have hF_rhs : Continuous (fun x : Vec3 ↦ (partialDeriv 0 φ x) ^ 2) :=
    hp1.pow 2
  have hswap_outer_lhs :
      (∫ x₀ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          φ ![x₀, x₁, x₂] * partialDeriv2 0 φ ![x₀, x₁, x₂]) =
        ∫ x₁ in (0 : ℝ)..L, ∫ x₀ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          φ ![x₀, x₁, x₂] * partialDeriv2 0 φ ![x₀, x₁, x₂] := by
    refine intervalIntegral_swap_of_continuous hL ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
    have hvec : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2]) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    exact hF_lhs.comp hvec
  have hswap_inner_lhs : ∀ x₁ : ℝ,
      (∫ x₀ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          φ ![x₀, x₁, x₂] * partialDeriv2 0 φ ![x₀, x₁, x₂]) =
        ∫ x₂ in (0 : ℝ)..L, ∫ x₀ in (0 : ℝ)..L,
          φ ![x₀, x₁, x₂] * partialDeriv2 0 φ ![x₀, x₁, x₂] := by
    intro x₁
    refine intervalIntegral_swap_of_continuous hL ?_
    have hvec : Continuous (fun p : ℝ × ℝ ↦ ![p.1, x₁, p.2]) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · exact continuous_fst
      · simpa using continuous_const
      · exact continuous_snd
    exact hF_lhs.comp hvec
  have hinner : ∀ x₁ x₂ : ℝ,
      (∫ x₀ in (0 : ℝ)..L, φ ![x₀, x₁, x₂] * partialDeriv2 0 φ ![x₀, x₁, x₂]) =
        -∫ x₀ in (0 : ℝ)..L, (partialDeriv 0 φ ![x₀, x₁, x₂]) ^ 2 := by
    intro x₁ x₂
    let g : ℝ → ℝ := fun s ↦ φ (Function.update ![0, x₁, x₂] 0 s)
    have hg_eq : ∀ s : ℝ, ![s, x₁, x₂] = Function.update ![0, x₁, x₂] 0 s := by
      intro s; ext j; fin_cases j <;> simp
    have hg2 : ContDiff ℝ 2 g := partialDeriv_update_contDiff hφ ![0, x₁, x₂] 0
    have hgper : Function.Periodic g L := isPeriodicScalar_coord_periodic hper ![0, x₁, x₂] 0
    have hibp := integral_mul_second_deriv_periodic hg2 hgper
    have hLhs : (fun s ↦ φ ![s, x₁, x₂] * partialDeriv2 0 φ ![s, x₁, x₂]) =
        fun s ↦ g s * deriv (deriv g) s := by
      ext s
      rw [hg_eq s, partialDeriv2_eq_deriv_deriv 0 φ]
      have hupd : (fun t ↦ φ (Function.update (Function.update ![0, x₁, x₂] 0 s) 0 t)) = g := by
        ext t; rw [Function.update_idem]
      simp only [Function.update_self]
      rw [hupd]
    have hRhs : (fun s ↦ (partialDeriv 0 φ ![s, x₁, x₂]) ^ 2) = fun s ↦ (deriv g s) ^ 2 := by
      ext s
      rw [hg_eq s, partialDeriv_def]
      have hupd : (fun t ↦ φ (Function.update (Function.update ![0, x₁, x₂] 0 s) 0 t)) = g := by
        ext t; rw [Function.update_idem]
      simp only [Function.update_self]
      rw [hupd]
    rw [hLhs, hRhs, hibp]
  have hswap_inner_rhs : ∀ x₁ : ℝ,
      (∫ x₂ in (0 : ℝ)..L, ∫ x₀ in (0 : ℝ)..L, (partialDeriv 0 φ ![x₀, x₁, x₂]) ^ 2) =
        ∫ x₀ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, (partialDeriv 0 φ ![x₀, x₁, x₂]) ^ 2 := by
    intro x₁
    refine (intervalIntegral_swap_of_continuous hL ?_).symm
    have hvec : Continuous (fun p : ℝ × ℝ ↦ ![p.1, x₁, p.2]) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · exact continuous_fst
      · simpa using continuous_const
      · exact continuous_snd
    exact hF_rhs.comp hvec
  have hswap_outer_rhs :
      (∫ x₁ in (0 : ℝ)..L, ∫ x₀ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          (partialDeriv 0 φ ![x₀, x₁, x₂]) ^ 2) =
        ∫ x₀ in (0 : ℝ)..L, ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          (partialDeriv 0 φ ![x₀, x₁, x₂]) ^ 2 := by
    refine (intervalIntegral_swap_of_continuous hL ?_).symm
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
    have hvec : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2]) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    exact hF_rhs.comp hvec
  rw [hswap_outer_lhs]
  simp_rw [hswap_inner_lhs, hinner, intervalIntegral.integral_neg, hswap_inner_rhs,
    hswap_outer_rhs]

private theorem isPeriodicScalar_eq_shift_int {L : ℝ} (hL : 0 < L) {ψ : ScalarField3}
    (hper : IsPeriodicScalar L ψ) (x : Vec3) :
    ∃ y : Vec3, (∀ i : Fin 3, y i ∈ Icc 0 L) ∧ ψ x = ψ y := by
  have shift_coord : ∀ (k : Fin 3) (n : ℤ) (z : Vec3),
      ψ (Function.update z k (z k + (n : ℝ) * L)) = ψ z := by
    intro k n z
    have hadd : ∀ (m : ℕ) (w : Vec3), ψ (Function.update w k (w k + (m : ℝ) * L)) = ψ w := by
      intro m
      induction m with
      | zero => intro w; simp [Function.update_eq_self]
      | succ m ih =>
        intro w
        have hstep : Function.update w k (w k + ((m + 1 : ℕ) : ℝ) * L) =
            Function.update (Function.update w k (w k + (m : ℝ) * L)) k
              (Function.update w k (w k + (m : ℝ) * L) k + L) := by
          ext j
          rcases eq_or_ne j k with rfl | hjk
          · simp; ring
          · simp [Function.update_of_ne hjk]
        rw [hstep]
        rw [isPeriodicScalar_def] at hper
        rw [hper (Function.update w k (w k + (m : ℝ) * L)) k, ih w]
    have hsub : ∀ (m : ℕ) (w : Vec3), ψ (Function.update w k (w k - (m : ℝ) * L)) = ψ w := by
      intro m
      induction m with
      | zero => intro w; simp [Function.update_eq_self]
      | succ m ih =>
        intro w
        have hstep : Function.update w k (w k - ((m + 1 : ℕ) : ℝ) * L) =
            Function.update (Function.update w k (w k - (m : ℝ) * L)) k
              (Function.update w k (w k - (m : ℝ) * L) k - L) := by
          ext j
          rcases eq_or_ne j k with rfl | hjk
          · simp; ring
          · simp [Function.update_of_ne hjk]
        rw [hstep, isPeriodicScalar_sub_period hper, ih w]
    cases n with
    | ofNat m => simpa using hadd m z
    | negSucc m =>
      have heq : z k + (Int.negSucc m : ℝ) * L = z k - ((m + 1 : ℕ) : ℝ) * L := by
        simp [Int.negSucc_eq]; ring
      rw [heq]
      exact hsub (m + 1) z
  let n : Fin 3 → ℤ := fun i ↦ -⌊x i / L⌋
  let y : Vec3 := fun i ↦ x i + (n i : ℝ) * L
  have hy_mem : ∀ i : Fin 3, y i ∈ Icc 0 L := by
    intro i
    have hfl := Int.floor_le (x i / L)
    have hlt := Int.lt_floor_add_one (x i / L)
    have hyd : y i = (x i / L - (⌊x i / L⌋ : ℝ)) * L := by
      dsimp [y, n]
      push_cast
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ hL.ne']
      ring
    rw [hyd]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hfl) hL.le
    · have hlt1 : x i / L - (⌊x i / L⌋ : ℝ) ≤ 1 := by linarith
      calc
        (x i / L - (⌊x i / L⌋ : ℝ)) * L ≤ 1 * L := mul_le_mul_of_nonneg_right hlt1 hL.le
        _ = L := one_mul L
  have hy_eq : ψ y = ψ x := by
    let z0 := Function.update y 0 (x 0)
    let z1 := Function.update z0 1 (x 1)
    have h0 : ψ y = ψ z0 := by
      have hu : y = Function.update z0 0 (z0 0 + (n 0 : ℝ) * L) := by
        ext j; fin_cases j <;> simp [z0, y]
      rw [hu, shift_coord]
    have h1 : ψ z0 = ψ z1 := by
      have hu : z0 = Function.update z1 1 (z1 1 + (n 1 : ℝ) * L) := by
        ext j; fin_cases j <;> simp [z1, z0, y]
      rw [hu, shift_coord]
    have h2 : ψ z1 = ψ x := by
      have hu : z1 = Function.update x 2 (x 2 + (n 2 : ℝ) * L) := by
        ext j; fin_cases j <;> simp [z1, z0, y]
      rw [hu, shift_coord]
    rw [h0, h1, h2]
  exact ⟨y, hy_mem, hy_eq.symm⟩

/-- **Periodic harmonic constancy**: any smooth $L$-periodic harmonic function on $\mathbb{R}^3$
($L > 0$, $\Delta \phi = 0$) is identically constant. -/
theorem eq_const_of_isPeriodicScalar_of_scalarLaplacian_eq_zero {L : ℝ} (hL : 0 < L)
    {φ : ScalarField3} (hφ : ContDiff ℝ 2 φ) (hper : IsPeriodicScalar L φ)
    (hharm : ∀ x : Vec3, scalarLaplacian φ x = 0) :
    ∀ x : Vec3, φ x = φ 0 := by
  have hc0 : Continuous (partialDeriv 0 φ) := (contDiff_partialDeriv (m := 1) hφ 0).continuous
  have hc1 : Continuous (partialDeriv 1 φ) := (contDiff_partialDeriv (m := 1) hφ 1).continuous
  have hc2 : Continuous (partialDeriv 2 φ) := (contDiff_partialDeriv (m := 1) hφ 2).continuous
  have hp2_0 : Continuous (partialDeriv2 0 φ) := by
    have hfun : partialDeriv2 0 φ = partialDeriv 0 (partialDeriv 0 φ) := by
      ext z; rw [partialDeriv2_def]
    rw [hfun]
    exact (contDiff_partialDeriv (m := 0) (contDiff_partialDeriv (m := 1) hφ 0) 0).continuous
  have hp2_1 : Continuous (partialDeriv2 1 φ) := by
    have hfun : partialDeriv2 1 φ = partialDeriv 1 (partialDeriv 1 φ) := by
      ext z; rw [partialDeriv2_def]
    rw [hfun]
    exact (contDiff_partialDeriv (m := 0) (contDiff_partialDeriv (m := 1) hφ 1) 1).continuous
  have hp2_2 : Continuous (partialDeriv2 2 φ) := by
    have hfun : partialDeriv2 2 φ = partialDeriv 2 (partialDeriv 2 φ) := by
      ext z; rw [partialDeriv2_def]
    rw [hfun]
    exact (contDiff_partialDeriv (m := 0) (contDiff_partialDeriv (m := 1) hφ 2) 2).continuous
  have hsum_lap :
      (fun x ↦ φ x * partialDeriv2 0 φ x +
          (φ x * partialDeriv2 1 φ x + φ x * partialDeriv2 2 φ x)) =
        fun _ ↦ (0 : ℝ) := by
    ext x
    have hl := hharm x
    rw [scalarLaplacian_def, Fin.sum_univ_three] at hl
    calc
      φ x * partialDeriv2 0 φ x + (φ x * partialDeriv2 1 φ x + φ x * partialDeriv2 2 φ x)
        = φ x * (partialDeriv2 0 φ x + partialDeriv2 1 φ x + partialDeriv2 2 φ x) := by ring
      _ = φ x * 0 := by rw [hl]
      _ = 0 := mul_zero _
  have hzero_lhs :
      boxInt3 L (fun x ↦ φ x * partialDeriv2 0 φ x) +
          (boxInt3 L (fun x ↦ φ x * partialDeriv2 1 φ x) +
            boxInt3 L (fun x ↦ φ x * partialDeriv2 2 φ x)) = 0 := by
    have h12 := boxInt3_add (L := L)
      (F := fun x ↦ φ x * partialDeriv2 1 φ x)
      (G := fun x ↦ φ x * partialDeriv2 2 φ x)
      (hφ.continuous.mul hp2_1) (hφ.continuous.mul hp2_2)
    have h012 := boxInt3_add (L := L)
      (F := fun x ↦ φ x * partialDeriv2 0 φ x)
      (G := fun x ↦ φ x * partialDeriv2 1 φ x + φ x * partialDeriv2 2 φ x)
      (hφ.continuous.mul hp2_0)
      ((hφ.continuous.mul hp2_1).add (hφ.continuous.mul hp2_2))
    rw [← h12, ← h012, hsum_lap]
    simp [boxInt3]
  rw [boxInt3_mul_partialDeriv2_zero hL hper hφ,
    boxInt3_mul_partialDeriv2_one hL hper hφ,
    boxInt3_mul_partialDeriv2_two hper hφ] at hzero_lhs
  have hnn0 : 0 ≤ boxInt3 L (fun x ↦ (partialDeriv 0 φ x) ^ 2) :=
    boxInt3_nonneg hL.le fun x ↦ sq_nonneg _
  have hnn1 : 0 ≤ boxInt3 L (fun x ↦ (partialDeriv 1 φ x) ^ 2) :=
    boxInt3_nonneg hL.le fun x ↦ sq_nonneg _
  have hnn2 : 0 ≤ boxInt3 L (fun x ↦ (partialDeriv 2 φ x) ^ 2) :=
    boxInt3_nonneg hL.le fun x ↦ sq_nonneg _
  have hz0 : boxInt3 L (fun x ↦ (partialDeriv 0 φ x) ^ 2) = 0 := by linarith
  have hz1 : boxInt3 L (fun x ↦ (partialDeriv 1 φ x) ^ 2) = 0 := by linarith
  have hz2 : boxInt3 L (fun x ↦ (partialDeriv 2 φ x) ^ 2) = 0 := by linarith
  have hpd_zero : ∀ (i : Fin 3) (x : Vec3), partialDeriv i φ x = 0 := by
    intro i x
    have hperi : IsPeriodicScalar L (fun z ↦ (partialDeriv i φ z) ^ 2) := by
      rw [isPeriodicScalar_def]
      intro z k
      have hp := isPeriodicScalar_partialDeriv hper i
      rw [isPeriodicScalar_def] at hp
      rw [hp z k]
    rcases isPeriodicScalar_eq_shift_int hL hperi x with ⟨y, hy_mem, hy_eq⟩
    have hy_vec : y = ![y 0, y 1, y 2] := by ext j; fin_cases j <;> rfl
    have hsq_zero : (partialDeriv i φ y) ^ 2 = 0 := by
      rw [hy_vec]
      fin_cases i
      · exact boxInt3_eq_zero_of_nonneg_of_continuous hL (hc0.pow 2) (fun z ↦ sq_nonneg _) hz0
          (hy_mem 0) (hy_mem 1) (hy_mem 2)
      · exact boxInt3_eq_zero_of_nonneg_of_continuous hL (hc1.pow 2) (fun z ↦ sq_nonneg _) hz1
          (hy_mem 0) (hy_mem 1) (hy_mem 2)
      · exact boxInt3_eq_zero_of_nonneg_of_continuous hL (hc2.pow 2) (fun z ↦ sq_nonneg _) hz2
          (hy_mem 0) (hy_mem 1) (hy_mem 2)
    have hxsq : (partialDeriv i φ x) ^ 2 = 0 := hy_eq.trans hsq_zero
    exact sq_eq_zero_iff.mp hxsq
  have hstep0 : ∀ a b c : ℝ, φ ![a, b, c] = φ ![0, b, c] := by
    intro a b c
    let g : ℝ → ℝ := fun s ↦ φ (Function.update ![0, b, c] 0 s)
    have hg_eq : ∀ s : ℝ, ![s, b, c] = Function.update ![0, b, c] 0 s := by
      intro s; ext j; fin_cases j <;> simp
    have hgd : Differentiable ℝ g :=
      (partialDeriv_update_contDiff hφ ![0, b, c] 0).differentiable (by norm_num)
    have hg0 : ∀ s : ℝ, deriv g s = 0 := by
      intro s
      have hupd : (fun t ↦ φ (Function.update (Function.update ![0, b, c] 0 s) 0 t)) = g := by
        ext t; rw [Function.update_idem]
      have hp := hpd_zero 0 (Function.update ![0, b, c] 0 s)
      rw [partialDeriv_def, Function.update_self, hupd] at hp
      exact hp
    have hc := _root_.is_const_of_deriv_eq_zero hgd hg0 a 0
    dsimp [g] at hc
    rwa [← hg_eq a, ← hg_eq 0] at hc
  have hstep1 : ∀ b c : ℝ, φ ![0, b, c] = φ ![0, 0, c] := by
    intro b c
    let g : ℝ → ℝ := fun s ↦ φ (Function.update ![0, 0, c] 1 s)
    have hg_eq : ∀ s : ℝ, ![0, s, c] = Function.update ![0, 0, c] 1 s := by
      intro s; ext j; fin_cases j <;> simp
    have hgd : Differentiable ℝ g :=
      (partialDeriv_update_contDiff hφ ![0, 0, c] 1).differentiable (by norm_num)
    have hg0 : ∀ s : ℝ, deriv g s = 0 := by
      intro s
      have hupd : (fun t ↦ φ (Function.update (Function.update ![0, 0, c] 1 s) 1 t)) = g := by
        ext t; rw [Function.update_idem]
      have hp := hpd_zero 1 (Function.update ![0, 0, c] 1 s)
      rw [partialDeriv_def, Function.update_self, hupd] at hp
      exact hp
    have hc := _root_.is_const_of_deriv_eq_zero hgd hg0 b 0
    dsimp [g] at hc
    rwa [← hg_eq b, ← hg_eq 0] at hc
  have hstep2 : ∀ c : ℝ, φ ![0, 0, c] = φ ![0, 0, 0] := by
    intro c
    let g : ℝ → ℝ := fun s ↦ φ (Function.update ![0, 0, 0] 2 s)
    have hg_eq : ∀ s : ℝ, ![0, 0, s] = Function.update ![0, 0, 0] 2 s := by
      intro s; ext j; fin_cases j <;> simp
    have hgd : Differentiable ℝ g :=
      (partialDeriv_update_contDiff hφ ![0, 0, 0] 2).differentiable (by norm_num)
    have hg0 : ∀ s : ℝ, deriv g s = 0 := by
      intro s
      have hupd : (fun t ↦ φ (Function.update (Function.update ![0, 0, 0] 2 s) 2 t)) = g := by
        ext t; rw [Function.update_idem]
      have hp := hpd_zero 2 (Function.update ![0, 0, 0] 2 s)
      rw [partialDeriv_def, Function.update_self, hupd] at hp
      exact hp
    have hc := _root_.is_const_of_deriv_eq_zero hgd hg0 c 0
    dsimp [g] at hc
    rwa [← hg_eq c, ← hg_eq 0] at hc
  intro x
  have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
  have h0 : (0 : Vec3) = ![0, 0, 0] := by ext j; fin_cases j <;> rfl
  rw [hx, h0, hstep0, hstep1, hstep2]

/-! ### 5. Unconditional Periodic Poisson Symmetry -/

private theorem intervalIntegral_periodic_isometry_1d {L : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (σ : ℤ) (hsq : (σ : ℝ) ^ 2 = 1) (c : ℝ) :
    ∫ s in (0 : ℝ)..L, f ((σ : ℝ) * (s - c)) = ∫ s in (0 : ℝ)..L, f s := by
  have hdic : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    have hmul : ((σ : ℝ) - 1) * ((σ : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; linarith
    · right; linarith
  rcases hdic with hpos | hneg
  · simp_rw [hpos, one_mul]
    rw [intervalIntegral.integral_comp_sub_right (f := f) c]
    have hper := hf.intervalIntegral_add_eq (-c) 0
    simpa [sub_eq_add_neg, add_comm, zero_add] using hper
  · have harg : ∀ s : ℝ, (σ : ℝ) * (s - c) = c - s := by
      intro s; rw [hneg]; ring
    simp_rw [harg]
    rw [intervalIntegral.integral_comp_sub_left (f := f) c]
    have hper := hf.intervalIntegral_add_eq (c - L) 0
    simpa [sub_add_cancel, zero_add] using hper

private theorem boxInt3_transformScalar {L : ℝ} (τ : AxisIsometry3) {φ : ScalarField3}
    (hper : IsPeriodicScalar L φ) :
    boxInt3 L (τ.transformScalar φ) = boxInt3 L φ := by
  unfold boxInt3
  have hinv : ∀ x₀ x₁ x₂ : ℝ,
      τ.transformScalar φ ![x₀, x₁, x₂] =
        φ ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0),
            (τ.sign 1 : ℝ) * (x₁ - τ.shift 1),
            (τ.sign 2 : ℝ) * (x₂ - τ.shift 2)] := by
    intro x₀ x₁ x₂
    rw [AxisIsometry3.transformScalar_apply]
    congr 1
    ext j
    fin_cases j <;> simp [AxisIsometry3.invApply_coord]
  simp_rw [hinv]
  have step2 : ∀ x₀ x₁ : ℝ,
      (∫ x₂ in (0 : ℝ)..L,
          φ ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0),
              (τ.sign 1 : ℝ) * (x₁ - τ.shift 1),
              (τ.sign 2 : ℝ) * (x₂ - τ.shift 2)]) =
        ∫ x₂ in (0 : ℝ)..L,
          φ ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0),
              (τ.sign 1 : ℝ) * (x₁ - τ.shift 1),
              x₂] := by
    intro x₀ x₁
    let a0 : ℝ := (τ.sign 0 : ℝ) * (x₀ - τ.shift 0)
    let a1 : ℝ := (τ.sign 1 : ℝ) * (x₁ - τ.shift 1)
    let f : ℝ → ℝ := fun s ↦ φ (Function.update ![a0, a1, 0] 2 s)
    have heq : ∀ s : ℝ, ![a0, a1, s] = Function.update ![a0, a1, 0] 2 s := by
      intro s; ext j; fin_cases j <;> rfl
    have hf : Function.Periodic f L := isPeriodicScalar_coord_periodic hper ![a0, a1, 0] 2
    have hres := intervalIntegral_periodic_isometry_1d hf (τ.sign 2) (τ.sign_sq 2) (τ.shift 2)
    simpa only [f, ← heq] using hres
  simp_rw [step2]
  have step1 : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          φ ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0),
              (τ.sign 1 : ℝ) * (x₁ - τ.shift 1), x₂]) =
        ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L,
          φ ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), x₁, x₂] := by
    intro x₀
    let f : ℝ → ℝ :=
      fun s ↦ ∫ x₂ in (0 : ℝ)..L, φ ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), s, x₂]
    have hf : Function.Periodic f L := by
      intro s
      dsimp only [f]
      refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
      have hp := isPeriodicScalar_coord_periodic hper
        ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), 0, x₂] 1 s
      have hupd1 : Function.update ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), 0, x₂] 1 s =
          ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), s, x₂] := by
        ext j; fin_cases j <;> simp
      have hupd2 : Function.update ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), 0, x₂] 1 (s + L) =
          ![(τ.sign 0 : ℝ) * (x₀ - τ.shift 0), s + L, x₂] := by
        ext j; fin_cases j <;> simp
      dsimp only at hp
      rwa [hupd1, hupd2] at hp
    exact intervalIntegral_periodic_isometry_1d hf (τ.sign 1) (τ.sign_sq 1) (τ.shift 1)
  simp_rw [step1]
  let f : ℝ → ℝ := fun s ↦ ∫ x₁ in (0 : ℝ)..L, ∫ x₂ in (0 : ℝ)..L, φ ![s, x₁, x₂]
  have hf : Function.Periodic f L := by
    intro s
    dsimp only [f]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
    have hp := isPeriodicScalar_coord_periodic hper ![0, x₁, x₂] 0 s
    have hupd1 : Function.update ![0, x₁, x₂] 0 s = ![s, x₁, x₂] := by
      ext j; fin_cases j <;> simp
    have hupd2 : Function.update ![0, x₁, x₂] 0 (s + L) = ![s + L, x₁, x₂] := by
      ext j; fin_cases j <;> simp
    dsimp only at hp
    rwa [hupd1, hupd2] at hp
  exact intervalIntegral_periodic_isometry_1d hf (τ.sign 0) (τ.sign_sq 0) (τ.shift 0)

/-- If $\varphi$ is smooth and $L$-periodic and $\Delta \varphi$ is invariant under $\tau$,
then $\tau.\mathrm{transformScalar}\,\varphi - \varphi$ is constant. -/
theorem transformScalar_sub_eq_const_of_scalarLaplacian_invariant {L : ℝ} (hL : 0 < L)
    (τ : AxisIsometry3) {φ : ScalarField3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hper : IsPeriodicScalar L φ) (hlap : IsScalarInvariant τ (scalarLaplacian φ)) :
    ∀ x : Vec3, τ.transformScalar φ x - φ x = φ (τ.invApply 0) - φ 0 := by
  let q : ScalarField3 := fun x ↦ τ.transformScalar φ x - φ x
  have htr_smooth : ContDiff ℝ (⊤ : ℕ∞) (τ.transformScalar φ) :=
    contDiff_infty_transformScalar τ hφ
  have hq_c2 : ContDiff ℝ 2 q := (htr_smooth.sub hφ).of_le (by simp)
  have hq_per : IsPeriodicScalar L q :=
    IsPeriodicScalar.sub (IsPeriodicScalar.transformScalar τ hper) hper
  have hq_harm : ∀ x : Vec3, scalarLaplacian q x = 0 := by
    intro x
    dsimp only [q]
    rw [scalarLaplacian_sub (htr_smooth.of_le (by simp)) (hφ.of_le (by simp)) x,
      lemmaA_scalarLaplacian_covariance]
    rw [isScalarInvariant_def] at hlap
    rw [hlap x, sub_self]
  intro x
  have hconst := eq_const_of_isPeriodicScalar_of_scalarLaplacian_eq_zero hL hq_c2 hq_per hq_harm x
  simpa [q, AxisIsometry3.transformScalar_apply] using hconst

/-- **Unconditional periodic Poisson symmetry**: if $\varphi \in C^\infty(\mathbb{R}^3)$ is
$L$-periodic ($L > 0$) and $\Delta \varphi$ is $\tau$-invariant, then $\varphi$ itself is
$\tau$-invariant (no separate pressure gauge condition is needed because $\tau$ preserves the
spatial mean over $[0, L]^3$). -/
theorem isScalarInvariant_of_scalarLaplacian_invariant {L : ℝ} (hL : 0 < L)
    (τ : AxisIsometry3) {φ : ScalarField3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hper : IsPeriodicScalar L φ) (hlap : IsScalarInvariant τ (scalarLaplacian φ)) :
    IsScalarInvariant τ φ := by
  let c : ℝ := φ (τ.invApply 0) - φ 0
  have hdiff : ∀ x : Vec3, τ.transformScalar φ x - φ x = c :=
    transformScalar_sub_eq_const_of_scalarLaplacian_invariant hL τ hφ hper hlap
  have hfun : τ.transformScalar φ = fun x ↦ φ x + c := by
    ext x
    linarith [hdiff x]
  have hbox_lhs : boxInt3 L (τ.transformScalar φ) = boxInt3 L φ :=
    boxInt3_transformScalar τ hper
  have hbox_rhs : boxInt3 L (fun x ↦ φ x + c) = boxInt3 L φ + L ^ 3 * c := by
    rw [boxInt3_add hφ.continuous continuous_const]
    congr 1
    simp [boxInt3, intervalIntegral.integral_const]
    ring
  have hc0 : L ^ 3 * c = 0 := by
    have heq := hbox_lhs
    rw [hfun, hbox_rhs] at heq
    linarith
  have hL3 : (L ^ 3 : ℝ) ≠ 0 := pow_ne_zero 3 hL.ne'
  have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_left hL3
  rw [isScalarInvariant_def]
  intro x
  linarith [hdiff x, hc]

end Papers.arxiv_2610_33115
