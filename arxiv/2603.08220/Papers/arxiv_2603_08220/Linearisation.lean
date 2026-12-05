module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Pretti, Robert E. Bird, William M.
   Coombs, Charles E. Augarde, "Caveats on formulating finite elasto-plasticity in curvilinear
   coordinates", arXiv:2603.08220 (v1), https://arxiv.org/abs/2603.08220. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Papers.arxiv_2603_08220.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearisation of Internal Force and Constitutive Systems (`arXiv:2603.08220v1`)

Formalization of Appendix B of `arXiv:2603.08220v1` under standard
Lean axioms: covariant vs. partial derivatives in axisymmetric kinematics (Eq. (3016));
`fourthOrderB`, directional derivative of `b^{e,tr}`, plastic Jacobian derivative `J^p = J / J^e`,
spatial tangent `spatialTangentA`, Cauchy-stress rewrite, and isochoric reduction
(Eqs. (3202)–(3293)); and Eshelby-zeta increments with coupled constitutive block systems `[A]`
and `[Ǎ]` (Eqs. (3341)–(3790)).

## Formalization Notes

* In `MainArxiv.tex`, line 3286 (Cauchy-stress rewrite of `${^t_0}a_{ac}^{bd}`), `\sigma_a^{\ b}`
  appears inside `\frac{1}{2 J^e} (...)` instead of `\zeta_a^{\ b} = J^e \sigma_a^{\ b}`
  (missing a factor of `J^e` when `J^e ≠ 1`). `spatialTangentA_eq_cauchy_form` proves the
  corrected identity and `spatialTangentA_cauchy_erratum_counterexample` refutes line 3286 on
  `3 × 3` matrices.
-/

public section

namespace Papers.arxiv_2603_08220

open Matrix PaperLib

section OperatorDetBridge
open scoped Matrix.Norms.Operator

private theorem hasDerivAt_det_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ (A + t • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  have h := (Matrix.hasFDerivAt_det hA).comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A) (by simp)
  rwa [one_smul, _root_.smul_apply, smul_eq_mul] at h

end OperatorDetBridge

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Double Contraction and Tensor Trace Operators -/

section TensorContractions
variable {ι : Type*} [Fintype ι]

/-- Explicit matrix double contraction `M : N = ∑ k l, M_{kl} N_{kl}`. -/
def doubleContract (M N : Matrix ι ι ℝ) : ℝ := ∑ k : ι, ∑ l : ι, M k l * N k l

theorem doubleContract_def (M N : Matrix ι ι ℝ) :
    doubleContract M N = ∑ k : ι, ∑ l : ι, M k l * N k l := by rfl
@[simp, grind =] theorem doubleContract_apply (M N : Matrix ι ι ℝ) :
    doubleContract M N = ∑ k : ι, ∑ l : ι, M k l * N k l := by rfl

private theorem doubleContract_eq_inner (M N : Matrix ι ι ℝ) : doubleContract M N = ⟪M, N⟫_ℝ := by
  rw [doubleContract_def, Matrix.frobenius_real_inner_eq_sum_mul]

private theorem doubleContract_add_left (M₁ M₂ N : Matrix ι ι ℝ) :
    doubleContract (M₁ + M₂) N = doubleContract M₁ N + doubleContract M₂ N := by
  simp only [doubleContract_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem doubleContract_add_right (M N₁ N₂ : Matrix ι ι ℝ) :
    doubleContract M (N₁ + N₂) = doubleContract M N₁ + doubleContract M N₂ := by
  simp only [doubleContract_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem doubleContract_smul_left (c : ℝ) (M N : Matrix ι ι ℝ) :
    doubleContract (c • M) N = c * doubleContract M N := by
  simp only [doubleContract_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem doubleContract_smul_right (M : Matrix ι ι ℝ) (c : ℝ) (N : Matrix ι ι ℝ) :
    doubleContract M (c • N) = c * doubleContract M N := by
  simp only [doubleContract_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem doubleContract_one_left [DecidableEq ι] (M : Matrix ι ι ℝ) :
    doubleContract (1 : Matrix ι ι ℝ) M = M.trace := by
  rw [doubleContract_def, Matrix.trace]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun _ _ hlk ↦ by simp [Ne.symm hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.one_apply_eq, one_mul, Matrix.diag_apply]

private theorem doubleContract_transpose_inv_eq_trace [DecidableEq ι] (X H : Matrix ι ι ℝ) :
    doubleContract X⁻¹ᵀ H = (X⁻¹ * H).trace := by
  rw [doubleContract_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Left double contraction `(M : T)_{kl} = ∑ p q, M_{pq} T_{pqkl}`. -/
def leftDoubleContract (M : Matrix ι ι ℝ) (T : Elasticity.FourthOrderTensor ι) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ ∑ p : ι, ∑ q : ι, M p q * T p q k l

theorem leftDoubleContract_def (M : Matrix ι ι ℝ) (T : Elasticity.FourthOrderTensor ι) :
    leftDoubleContract M T = Matrix.of fun k l ↦ ∑ p : ι, ∑ q : ι, M p q * T p q k l := by rfl
@[simp, grind =] theorem leftDoubleContract_apply (M : Matrix ι ι ℝ)
    (T : Elasticity.FourthOrderTensor ι) (k l : ι) :
    leftDoubleContract M T k l = ∑ p : ι, ∑ q : ι, M p q * T p q k l := by rfl

private theorem doubleContract_leftDoubleContract (M N : Matrix ι ι ℝ)
    (T : Elasticity.FourthOrderTensor ι) :
    doubleContract (leftDoubleContract M T) N =
      doubleContract M (Elasticity.applyMatrix T N) := by
  simp only [doubleContract_def, leftDoubleContract_apply, Elasticity.applyMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; simp_rw [mul_assoc]

/-- Front-pair trace contraction `tr₁₂(T)_{cd} = ∑ m, T_{mmcd}`. -/
def trace12 (T : Elasticity.FourthOrderTensor ι) : Matrix ι ι ℝ :=
  Matrix.of fun c d ↦ ∑ m : ι, T m m c d

theorem trace12_def (T : Elasticity.FourthOrderTensor ι) :
    trace12 T = Matrix.of fun c d ↦ ∑ m : ι, T m m c d := by rfl
@[simp, grind =] theorem trace12_apply (T : Elasticity.FourthOrderTensor ι) (c d : ι) :
    trace12 T c d = ∑ m : ι, T m m c d := by rfl

private theorem trace12_eq_leftDoubleContract_one [DecidableEq ι]
    (T : Elasticity.FourthOrderTensor ι) :
    trace12 T = leftDoubleContract (1 : Matrix ι ι ℝ) T := by
  ext c d; rw [trace12_apply, leftDoubleContract_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m (fun _ _ hnm ↦ by simp [Ne.symm hnm])
    (fun hm ↦ absurd (Finset.mem_univ m) hm), Matrix.one_apply_eq, one_mul]

end TensorContractions

/-! ### Axisymmetric Deformation Gradient: Partial vs. Covariant Derivatives (Appendix B.1) -/

section AxisymmetricDerivativeDistinction

/-- Axisymmetric deformation gradient matrix in cylindrical coordinates `(r, θ, z)` with unit
hoop component `X^θ_Θ = 1`. -/
def axisymmetricDefGrad (dRr dZr dRz dZz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 + dRr, 0, dZr], ![0, 1, 0], ![dRz, 0, 1 + dZz]]

theorem axisymmetricDefGrad_def (dRr dZr dRz dZz : ℝ) :
    axisymmetricDefGrad dRr dZr dRz dZz =
      ![![1 + dRr, 0, dZr], ![0, 1, 0], ![dRz, 0, 1 + dZz]] := by rfl
@[simp, grind =] theorem axisymmetricDefGrad_apply (dRr dZr dRz dZz : ℝ) (i j : Fin 3) :
    axisymmetricDefGrad dRr dZr dRz dZz i j =
      (![![1 + dRr, 0, dZr], ![0, 1, 0], ![dRz, 0, 1 + dZz]] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rfl

/-- The `(1, 1)` (hoop) entry of `axisymmetricDefGrad` is identically `1`, so its coordinate
partial derivative with respect to any nodal displacement parameter vanishes. -/
theorem axisymmetricDefGrad_partial_deriv_11 (dRr dZr dRz dZz : ℝ → ℝ) (u : ℝ) :
    deriv (fun v ↦ axisymmetricDefGrad (dRr v) (dZr v) (dRz v) (dZz v) 1 1) u = 0 := by
  rw [show (fun v ↦ axisymmetricDefGrad (dRr v) (dZr v) (dRz v) (dZz v) 1 1) = fun _ ↦ (1 : ℝ)
    from funext fun _ ↦ by simp [axisymmetricDefGrad_apply], deriv_const]

private noncomputable abbrev coordProj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem partialDeriv_r_cos (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    Curvilinear.partialDeriv j (fun z ↦ z 0 * Real.cos (z 1)) y =
      if j = 0 then Real.cos (y 1) else if j = 1 then -(y 0 * Real.sin (y 1)) else 0 := by
  rw [Curvilinear.partialDeriv_eq_fderiv]
  have h := (coordProj3 0).hasFDerivAt.mul
    ((Real.hasDerivAt_cos (y 1)).comp_hasFDerivAt y (coordProj3 1).hasFDerivAt)
  change fderiv ℝ (⇑(coordProj3 0) * (Real.cos ∘ ⇑(coordProj3 1))) y _ = _
  rw [h.fderiv]; fin_cases j <;> simp [coordProj3]

private theorem partialDeriv_r_sin (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    Curvilinear.partialDeriv j (fun z ↦ z 0 * Real.sin (z 1)) y =
      if j = 0 then Real.sin (y 1) else if j = 1 then y 0 * Real.cos (y 1) else 0 := by
  rw [Curvilinear.partialDeriv_eq_fderiv]
  have h := (coordProj3 0).hasFDerivAt.mul
    ((Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y (coordProj3 1).hasFDerivAt)
  change fderiv ℝ (⇑(coordProj3 0) * (Real.sin ∘ ⇑(coordProj3 1))) y _ = _
  rw [h.fderiv]; fin_cases j <;> simp [coordProj3]

private theorem jacobianMatrix_cylindrical (y : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianMatrix cylindricalToCartesian y =
      ![![Real.cos (y 1), -(y 0 * Real.sin (y 1)), 0],
        ![Real.sin (y 1), y 0 * Real.cos (y 1), 0], ![0, 0, 1]] := by
  ext i j; rw [Curvilinear.jacobianMatrix_apply]; fin_cases i <;> dsimp
  · rw [show (fun z ↦ cylindricalToCartesian z 0) = fun z ↦ z 0 * Real.cos (z 1) from
      funext cylindricalToCartesian_zero, partialDeriv_r_cos]; fin_cases j <;> simp
  · rw [show (fun z ↦ cylindricalToCartesian z 1) = fun z ↦ z 0 * Real.sin (z 1) from
      funext cylindricalToCartesian_one, partialDeriv_r_sin]; fin_cases j <;> simp
  · rw [show (fun z ↦ cylindricalToCartesian z 2) = fun z ↦ z 2 from
      funext cylindricalToCartesian_two, Curvilinear.partialDeriv_coord]; fin_cases j <;> simp

private theorem jacobianMatrix_cylindrical_inv {x : EuclideanSpace ℝ (Fin 3)} (hr : x 0 ≠ 0) :
    (Curvilinear.jacobianMatrix cylindricalToCartesian x)⁻¹ =
      ![![Real.cos (x 1), Real.sin (x 1), 0],
        ![-(Real.sin (x 1)) / x 0, Real.cos (x 1) / x 0, 0], ![0, 0, 1]] := by
  let Jinv : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![Real.cos (x 1), Real.sin (x 1), 0],
      ![-(Real.sin (x 1)) / x 0, Real.cos (x 1) / x 0, 0], ![0, 0, 1]]
  change (Curvilinear.jacobianMatrix cylindricalToCartesian x)⁻¹ = Jinv
  refine Matrix.inv_eq_right_inv ?_; ext i j
  rw [Matrix.mul_apply, jacobianMatrix_cylindrical, Fin.sum_univ_three]
  have htrig : Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 1)
  fin_cases i <;> fin_cases j <;> simp [Jinv] <;> field_simp [hr] <;> nlinarith

private theorem christoffelSymbol_cylindrical_110 {x : EuclideanSpace ℝ (Fin 3)} (hr : x 0 ≠ 0) :
    christoffelSymbol cylindricalToCartesian x 1 1 0 = (x 0)⁻¹ := by
  rw [christoffelSymbol_def, jacobianMatrix_cylindrical_inv hr, Fin.sum_univ_three]
  simp only [jacobianMatrix_cylindrical, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Curvilinear.partialDeriv_neg,
    Curvilinear.partialDeriv_const, partialDeriv_r_sin, partialDeriv_r_cos, ↓reduceIte]
  have htrig : Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 1)
  field_simp [hr]; nlinarith

/-- Despite `axisymmetricDefGrad_partial_deriv_11` being zero, the covariant directional
derivative `(δ^c_{\tilde{g}} ψ_M)|_a X_ax^a_A` at `(c = 1, A = 1, \tilde{g} = 0)` equals
`ψ_M(xₜ) / r` due to the cylindrical Christoffel symbol `^tγ^θ_{θr} = 1 / r`. -/
theorem axisymmetric_covariant_directional_deriv_11
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) {xₜ : EuclideanSpace ℝ (Fin 3)} (hr : xₜ 0 ≠ 0)
    (dRr dZr dRz dZz : ℝ) :
    (covariantDerivVec cylindricalToCartesian
      (fun c y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) c 0 * ψ y) xₜ *
        axisymmetricDefGrad dRr dZr dRz dZz) 1 1 = ψ xₜ / xₜ 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [axisymmetricDefGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_zero, zero_add, mul_one, covariantDerivVec_apply]
  rw [show (fun y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 * ψ y) = fun _ ↦ (0 : ℝ) from
    funext fun _ ↦ by simp, Curvilinear.partialDeriv_const, zero_add, Fin.sum_univ_three]
  simp [christoffelSymbol_cylindrical_110 hr, div_eq_mul_inv, mul_comm]

end AxisymmetricDerivativeDistinction

/-!
### Fourth-Order Tensor `B`, Plastic Jacobian Derivative, and Spatial Tangent (Appendix B.1)
-/

section SpatialTangent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourth-order kinematic tensor `${^t}\mathcal{B}^{g\ d}_{hc} = \delta^g_c (b^{tr})^d_h +
(b^{tr})^{gd} g_{hc}` arising from linearising `b^{e,tr}` with respect to `X`. -/
noncomputable def fourthOrderB (b_tr g_t : Matrix ι ι ℝ) : Elasticity.FourthOrderTensor ι :=
  fun g h c d ↦ (1 : Matrix ι ι ℝ) g c * b_tr d h + (∑ e : ι, b_tr g e * g_t⁻¹ e d) * g_t h c

theorem fourthOrderB_def (b_tr g_t : Matrix ι ι ℝ) :
    fourthOrderB b_tr g_t = fun g h c d ↦
      (1 : Matrix ι ι ℝ) g c * b_tr d h + (∑ e : ι, b_tr g e * g_t⁻¹ e d) * g_t h c := by rfl
@[simp, grind =] theorem fourthOrderB_apply (b_tr g_t : Matrix ι ι ℝ) (g h c d : ι) :
    fourthOrderB b_tr g_t g h c d =
      (1 : Matrix ι ι ℝ) g c * b_tr d h + (∑ e : ι, b_tr g e * g_t⁻¹ e d) * g_t h c := by rfl

omit [DecidableEq ι] in
private theorem fderiv_bOf_apply (G_int_inv g_t X δX : Matrix ι ι ℝ) :
    fderiv ℝ (fun Y : Matrix ι ι ℝ ↦ Y * G_int_inv * Yᵀ * g_t) X δX =
      δX * G_int_inv * Xᵀ * g_t + X * G_int_inv * δXᵀ * g_t := by
  let L₁ := LinearMap.mkContinuous
    ({ toFun := fun Y : Matrix ι ι ℝ ↦ Y * G_int_inv, map_add' := fun A B ↦ Matrix.add_mul A B _,
       map_smul' := fun (c : ℝ) A ↦ Matrix.smul_mul c A _ } : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    ‖G_int_inv‖ fun A ↦ (Matrix.frobenius_norm_mul A G_int_inv).trans (le_of_eq (mul_comm _ _))
  let L₂ := LinearMap.mkContinuous
    ({ toFun := fun Y : Matrix ι ι ℝ ↦ Yᵀ * g_t,
       map_add' := fun A B ↦ by rw [Matrix.transpose_add, Matrix.add_mul],
       map_smul' := fun (c : ℝ) A ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul]; rfl } :
      Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) ‖g_t‖ fun A ↦ by
    calc ‖Aᵀ * g_t‖ ≤ ‖Aᵀ‖ * ‖g_t‖ := Matrix.frobenius_norm_mul Aᵀ g_t
      _ = ‖g_t‖ * ‖A‖ := by rw [Matrix.frobenius_norm_transpose, mul_comm]
  have hbilin : IsBoundedBilinearMap ℝ (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) :=
    { add_left := Matrix.add_mul, smul_left := fun c A B ↦ Matrix.smul_mul c A B,
      add_right := Matrix.mul_add, smul_right := fun c A B ↦ Matrix.mul_smul A c B,
      bound := ⟨1, zero_lt_one, fun A B ↦ by
        simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩ }
  have hcomp := (hbilin.hasFDerivAt (L₁ X, L₂ X)).comp X (L₁.hasFDerivAt.prodMk L₂.hasFDerivAt)
  rw [show (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) ∘ (fun Y ↦ (L₁ Y, L₂ Y)) =
      fun Y ↦ Y * G_int_inv * Yᵀ * g_t from funext fun Y ↦ by simp [L₁, L₂, Matrix.mul_assoc]]
    at hcomp
  have h := DFunLike.congr_fun hcomp.fderiv δX
  change fderiv ℝ (fun Y : Matrix ι ι ℝ ↦ Y * G_int_inv * Yᵀ * g_t) X δX =
    (hbilin.deriv (L₁ X, L₂ X) ∘SL L₁.prod L₂) δX at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hbilin.deriv_apply]
  simp [L₁, L₂, Matrix.mul_assoc, add_comm]

/-- Directional derivative of `bOf(X) = X * G_int_inv * Xᵀ * g_t` along `H * X` equals the double
contraction with `fourthOrderB (bOf X) g_t`. -/
theorem fourthOrderB_directional_deriv
    (G_int_inv g_t X H : Matrix ι ι ℝ) (hg_symm : g_t.IsSymm) (hg_det : IsUnit g_t.det)
    (g h : ι) :
    fderiv ℝ (fun Y : Matrix ι ι ℝ ↦ Y * G_int_inv * Yᵀ * g_t) X (H * X) g h =
      ∑ c : ι, ∑ d : ι, fourthOrderB (X * G_int_inv * Xᵀ * g_t) g_t g h c d * H c d := by
  let b := X * G_int_inv * Xᵀ * g_t
  have ht1 : (H * X * G_int_inv * Xᵀ * g_t) g h =
      ∑ c : ι, ∑ d : ι, (1 : Matrix ι ι ℝ) g c * b d h * H c d := by
    rw [show H * X * G_int_inv * Xᵀ * g_t = H * b by simp only [b, Matrix.mul_assoc],
      Matrix.mul_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single g (fun c _ hcg ↦ by simp [Ne.symm hcg])
      (fun hg ↦ absurd (Finset.mem_univ g) hg), Matrix.one_apply_eq, one_mul, mul_comm]
  have ht2 : (X * G_int_inv * (H * X)ᵀ * g_t) g h =
      ∑ c : ι, ∑ d : ι, (∑ e : ι, b g e * g_t⁻¹ e d) * g_t h c * H c d := by
    rw [show X * G_int_inv * (H * X)ᵀ * g_t = b * g_t⁻¹ * Hᵀ * g_t by
      simp only [b, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv g_t hg_det,
        Matrix.mul_one]]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hg_symm.apply h c]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [fderiv_bOf_apply, Matrix.add_apply, ht1, ht2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [fourthOrderB_apply]; ring

private theorem differentiableAt_det_frobenius (A : Matrix ι ι ℝ) :
    DifferentiableAt ℝ (Matrix.det : Matrix ι ι ℝ → ℝ) A := by
  have hentry : ∀ i j : ι, DifferentiableAt ℝ (fun M : Matrix ι ι ℝ ↦ M i j) A := fun i j ↦
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun M : Matrix ι ι ℝ ↦ M i j, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ)).differentiableAt
  rw [show (Matrix.det : Matrix ι ι ℝ → ℝ) =
      fun M ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i from
      funext fun M ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (HasFDerivAt.finsetProd fun i _ ↦ (hentry (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private theorem fderiv_det_apply_frobenius {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (H : Matrix ι ι ℝ) :
    fderiv ℝ (Matrix.det : Matrix ι ι ℝ → ℝ) A H = A.det * (A⁻¹ * H).trace := by
  have h := (differentiableAt_det_frobenius A).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id (0 : ℝ)).smul_const H).const_add A) (by simp)
  rw [one_smul] at h; exact h.unique (hasDerivAt_det_add_smul hA H)

/-- Chain-rule derivative of the plastic Jacobian `J^p = J * exp(-ε_v^e)` with respect to the
deformation gradient `X`, matching Eq. (3214)–(3249). -/
theorem plasticJacobian_deriv_identity
    (G₀ Gₜ : Matrix ι ι ℝ) (b_of log_b ε_of_tr : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (dB L deps_depsTr : Elasticity.FourthOrderTensor ι)
    (X H : Matrix ι ι ℝ) (hX : IsUnit X.det)
    (hb : DifferentiableAt ℝ b_of X) (hlog : DifferentiableAt ℝ log_b (b_of X))
    (hε : DifferentiableAt ℝ ε_of_tr ((1 / 2 : ℝ) • log_b (b_of X)))
    (hdB : ∀ M, fderiv ℝ b_of X M = Elasticity.applyMatrix dB M)
    (hL : ∀ M, fderiv ℝ log_b (b_of X) M = Elasticity.applyMatrix L M)
    (hdeps : ∀ M,
      fderiv ℝ ε_of_tr ((1 / 2 : ℝ) • log_b (b_of X)) M = Elasticity.applyMatrix deps_depsTr M) :
    fderiv ℝ
      (fun Y ↦ curvilinearJacobian G₀ Gₜ Y *
        Real.exp (-(ε_of_tr ((1 / 2 : ℝ) • log_b (b_of Y))).trace)) X H =
      (curvilinearJacobian G₀ Gₜ X *
        Real.exp (-(ε_of_tr ((1 / 2 : ℝ) • log_b (b_of X))).trace)) *
        doubleContract
          ((X⁻¹)ᵀ - (1 / 2 : ℝ) •
            trace12 (Elasticity.tensorComp (Elasticity.tensorComp deps_depsTr L) dB)) H := by
  let c : ℝ := Real.sqrt Gₜ.det / Real.sqrt G₀.det
  let ε_e : Matrix ι ι ℝ → Matrix ι ι ℝ := fun Y ↦ ε_of_tr ((1 / 2 : ℝ) • log_b (b_of Y))
  let trCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℝ)
  let Db := fderiv ℝ b_of X; let DL := fderiv ℝ log_b (b_of X)
  let Dε := fderiv ℝ ε_of_tr ((1 / 2 : ℝ) • log_b (b_of X))
  let Ddet := fderiv ℝ (Matrix.det : Matrix ι ι ℝ → ℝ) X
  have hJ : HasFDerivAt (fun Y ↦ curvilinearJacobian G₀ Gₜ Y) (c • Ddet) X := by
    rw [show (fun Y ↦ curvilinearJacobian G₀ Gₜ Y) = fun Y ↦ c • Y.det from
      funext fun Y ↦ by rw [curvilinearJacobian_def, smul_eq_mul, mul_comm]]
    exact (differentiableAt_det_frobenius X).hasFDerivAt.const_smul c
  have hlogb := (hlog.hasFDerivAt.comp X hb.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hfull := hJ.mul (trCLM.hasFDerivAt.comp X (hε.hasFDerivAt.comp X hlogb)).neg.exp
  have hf := DFunLike.congr_fun hfull.fderiv H
  change fderiv ℝ (fun Y ↦ curvilinearJacobian G₀ Gₜ Y * Real.exp (-(ε_e Y).trace)) X H =
    (curvilinearJacobian G₀ Gₜ X •
      (Real.exp (-(ε_e X).trace) • -(trCLM.comp (Dε.comp ((1 / 2 : ℝ) • DL.comp Db)))) +
      Real.exp (-(ε_e X).trace) • (c • Ddet)) H at hf
  have hcomp : Dε (((1 / 2 : ℝ) • DL.comp Db) H) = (1 / 2 : ℝ) • Elasticity.applyMatrix
      (Elasticity.tensorComp (Elasticity.tensorComp deps_depsTr L) dB) H := by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, Db, DL, Dε, hdB, hL, hdeps,
      Elasticity.applyMatrix_smul_right, Elasticity.applyMatrix_tensorComp]
  have htr : (Elasticity.applyMatrix
      (Elasticity.tensorComp (Elasticity.tensorComp deps_depsTr L) dB) H).trace = doubleContract
        (trace12 (Elasticity.tensorComp (Elasticity.tensorComp deps_depsTr L) dB)) H := by
    rw [trace12_eq_leftDoubleContract_one, doubleContract_leftDoubleContract,
      doubleContract_one_left]
  change fderiv ℝ (fun Y ↦ curvilinearJacobian G₀ Gₜ Y * Real.exp (-(ε_e Y).trace)) X H = _
  rw [hf, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hcomp]
  simp only [trCLM, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Ddet,
    fderiv_det_apply_frobenius hX H, Matrix.trace_smul, smul_eq_mul, htr,
    ← doubleContract_transpose_inv_eq_trace X H, curvilinearJacobian_def, c, ε_e,
    doubleContract_def, Matrix.sub_apply, Matrix.smul_apply, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]; ring

/-- Spatial tangent modulus `${^t_0}a_{ac}^{bd}` of Eq. (3254)–(3272). -/
noncomputable def spatialTangentA (Jp : ℝ) (ζ : Matrix ι ι ℝ)
    (Dalg deps_depsTr L B : Elasticity.FourthOrderTensor ι) : Elasticity.FourthOrderTensor ι :=
  fun a b c d ↦ Jp * (-ζ a d * (1 : Matrix ι ι ℝ) c b + ζ a b * (1 : Matrix ι ι ℝ) c d +
    (1 / 2 : ℝ) * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
      (Dalg a b e f - ζ a b * ∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d)

theorem spatialTangentA_def (Jp : ℝ) (ζ : Matrix ι ι ℝ)
    (Dalg deps_depsTr L B : Elasticity.FourthOrderTensor ι) :
    spatialTangentA Jp ζ Dalg deps_depsTr L B = fun a b c d ↦
      Jp * (-ζ a d * (1 : Matrix ι ι ℝ) c b + ζ a b * (1 : Matrix ι ι ℝ) c d +
        (1 / 2 : ℝ) * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
          (Dalg a b e f - ζ a b * ∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d) := by
  rfl
@[simp, grind =] theorem spatialTangentA_apply (Jp : ℝ) (ζ : Matrix ι ι ℝ)
    (Dalg deps_depsTr L B : Elasticity.FourthOrderTensor ι) (a b c d : ι) :
    spatialTangentA Jp ζ Dalg deps_depsTr L B a b c d =
      Jp * (-ζ a d * (1 : Matrix ι ι ℝ) c b + ζ a b * (1 : Matrix ι ι ℝ) c d +
        (1 / 2 : ℝ) * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
          (Dalg a b e f - ζ a b * ∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d) := by
  rfl

/-- Cauchy-stress form of `spatialTangentA` (correcting the factor on `\sigma_a^b` in Eq. (3275) /
line 3286 when `ζ = semiKirchhoffStress Je σ` and `J = Je * Jp`). -/
theorem spatialTangentA_eq_cauchy_form {J Je Jp : ℝ} {σ ζ : Matrix ι ι ℝ}
    {Dalg deps_depsTr L B : Elasticity.FourthOrderTensor ι}
    (hζ : ζ = semiKirchhoffStress Je σ) (hJ : J = Je * Jp) (hJe : Je ≠ 0) (a b c d : ι) :
    spatialTangentA Jp ζ Dalg deps_depsTr L B a b c d =
      J * (-σ a d * (1 : Matrix ι ι ℝ) c b + σ a b * (1 : Matrix ι ι ℝ) c d +
        (1 / (2 * Je)) * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
          (Dalg a b e f - Je * σ a b * ∑ m : ι, deps_depsTr m m e f) *
            L e f g h * B g h c d) := by
  rw [spatialTangentA_apply, hζ, semiKirchhoffStress_apply, semiKirchhoffStress_apply, hJ]
  field_simp [hJe]

/-- Counterexample showing that the verbatim formula of `MainArxiv.tex` line 3286 (using `σ_a^b`
instead of `ζ_a^b = Je * σ_a^b` inside the `(1 / (2 * Je))` factor) fails for `Je = 2 ≠ 1`. -/
theorem spatialTangentA_cauchy_erratum_counterexample :
    ∃ (Je Jp : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ)
      (Dalg deps_depsTr L B : Elasticity.FourthOrderTensor (Fin 3)), Je ≠ 0 ∧
      spatialTangentA Jp (semiKirchhoffStress Je σ) Dalg deps_depsTr L B 0 0 0 0 ≠
        (Je * Jp) * (-σ 0 0 * (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 +
          σ 0 0 * (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 +
          (1 / (2 * Je)) * ∑ e : Fin 3, ∑ f : Fin 3, ∑ g : Fin 3, ∑ h : Fin 3,
            (Dalg 0 0 e f - σ 0 0 * ∑ m : Fin 3, deps_depsTr m m e f) *
              L e f g h * B g h 0 0) := by
  refine ⟨2, 1, 1, 0, Elasticity.symmIdentity, Elasticity.symmIdentity, Elasticity.symmIdentity,
    by norm_num, ?_⟩
  simp [spatialTangentA_apply, semiKirchhoffStress_apply, Elasticity.symmIdentity_apply,
    Fin.sum_univ_three]; norm_num

/-- Isochoric-plasticity reduction (line 3293): when `δ_c^d = (1/2) * (tr₁₂(∂ε^e/∂ε^{e,tr}) : L :
B)_{cd}`, the second and fourth terms in `spatialTangentA` cancel identically. -/
theorem spatialTangentA_isochoric_reduction (Jp : ℝ) (ζ : Matrix ι ι ℝ)
    (Dalg deps_depsTr L B : Elasticity.FourthOrderTensor ι) (a b c d : ι)
    (hiso : (1 : Matrix ι ι ℝ) c d = (1 / 2 : ℝ) * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
      (∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d) :
    spatialTangentA Jp ζ Dalg deps_depsTr L B a b c d =
      Jp * (-ζ a d * (1 : Matrix ι ι ℝ) c b + (1 / 2 : ℝ) *
        ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, Dalg a b e f * L e f g h * B g h c d) := by
  rw [spatialTangentA_apply, show ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
      (Dalg a b e f - ζ a b * ∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d =
      (∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι, Dalg a b e f * L e f g h * B g h c d) -
        ζ a b * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
          (∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]]
  rw [mul_sub, show (1 / 2 : ℝ) * (ζ a b * ∑ e : ι, ∑ f : ι, ∑ g : ι, ∑ h : ι,
      (∑ m : ι, deps_depsTr m m e f) * L e f g h * B g h c d) = ζ a b * (1 : Matrix ι ι ℝ) c d
    from by rw [hiso]; ring]; ring

end SpatialTangent

/-! ### Coupled Constitutive Linearisation Systems `[A]` and `[Ǎ]` (Appendix B.2) -/

section StiffnessEshelbyHelpers
variable {ι : Type*} [DecidableEq ι]

/-- Stiffness-form Eshelby-zeta modulus `\stigma = D_{ee} - 1 ⊗ ζ` (Eq. (3761)). -/
def stigma (D_ee : Elasticity.FourthOrderTensor ι) (ζ : Matrix ι ι ℝ) :
    Elasticity.FourthOrderTensor ι := D_ee - Elasticity.outerProd (1 : Matrix ι ι ℝ) ζ

theorem stigma_def (D_ee : Elasticity.FourthOrderTensor ι) (ζ : Matrix ι ι ℝ) :
    stigma D_ee ζ = D_ee - Elasticity.outerProd (1 : Matrix ι ι ℝ) ζ := by rfl
@[simp, grind =] theorem stigma_apply (D_ee : Elasticity.FourthOrderTensor ι) (ζ : Matrix ι ι ℝ)
    (i j k l : ι) : stigma D_ee ζ i j k l = D_ee i j k l - (1 : Matrix ι ι ℝ) i j * ζ k l := by
  simp [stigma_def]

/-- Stiffness-form Eshelby-zeta coupling matrix `Ξ = D_{ez} - β^ζ 1` (Eq. (3768)). -/
def xiMat (D_ez : Matrix ι ι ℝ) (βζ : ℝ) : Matrix ι ι ℝ := D_ez - βζ • (1 : Matrix ι ι ℝ)

theorem xiMat_def (D_ez : Matrix ι ι ℝ) (βζ : ℝ) :
    xiMat D_ez βζ = D_ez - βζ • (1 : Matrix ι ι ℝ) := by rfl
@[simp, grind =] theorem xiMat_apply (D_ez : Matrix ι ι ℝ) (βζ : ℝ) (i j : ι) :
    xiMat D_ez βζ i j = D_ez i j - βζ * (1 : Matrix ι ι ℝ) i j := by simp [xiMat_def]

end StiffnessEshelbyHelpers

section ConstitutiveSystems
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coupled unknown/residual triple `(dζ, dβ^ζ, dΔγ)` or `(dε^e, dz, dΔγ)` for the
return-mapping linearisation systems `[A]` and `[Ǎ]`. -/
abbrev ConstitutiveLinState (ι : Type*) := Matrix ι ι ℝ × ℝ × ℝ

/-- Compliance-form Eshelby-zeta linearisation tensor `\varstigma = I^{4,sym} - 1 ⊗ (ζ : C) -
β^ζ 1 ⊗ A` (Eq. (3482)). -/
noncomputable def varstigma (ζ A_comp : Matrix ι ι ℝ) (βζ : ℝ)
    (C_comp : Elasticity.FourthOrderTensor ι) : Elasticity.FourthOrderTensor ι :=
  Elasticity.symmIdentity -
      Elasticity.outerProd (1 : Matrix ι ι ℝ) (leftDoubleContract ζ C_comp) -
    βζ • Elasticity.outerProd (1 : Matrix ι ι ℝ) A_comp

theorem varstigma_def (ζ A_comp : Matrix ι ι ℝ) (βζ : ℝ)
    (C_comp : Elasticity.FourthOrderTensor ι) :
    varstigma ζ A_comp βζ C_comp = Elasticity.symmIdentity -
      Elasticity.outerProd (1 : Matrix ι ι ℝ) (leftDoubleContract ζ C_comp) -
      βζ • Elasticity.outerProd (1 : Matrix ι ι ℝ) A_comp := by rfl
@[simp, grind =] theorem varstigma_apply (ζ A_comp : Matrix ι ι ℝ) (βζ : ℝ)
    (C_comp : Elasticity.FourthOrderTensor ι) (i j k l : ι) :
    varstigma ζ A_comp βζ C_comp i j k l = Elasticity.symmIdentity i j k l -
      (1 : Matrix ι ι ℝ) i j * leftDoubleContract ζ C_comp k l -
      βζ * ((1 : Matrix ι ι ℝ) i j * A_comp k l) := by simp [varstigma_def]

/-- Compliance-form Eshelby-zeta scalar-coupling matrix `\sampi = -(ζ : B + β^ζ J) • 1`
(Eq. (3498)). -/
def sampi (ζ B_comp : Matrix ι ι ℝ) (βζ J_comp : ℝ) : Matrix ι ι ℝ :=
  -(doubleContract ζ B_comp + βζ * J_comp) • (1 : Matrix ι ι ℝ)

theorem sampi_def (ζ B_comp : Matrix ι ι ℝ) (βζ J_comp : ℝ) :
    sampi ζ B_comp βζ J_comp = -(doubleContract ζ B_comp + βζ * J_comp) • (1 : Matrix ι ι ℝ) := by
  rfl
@[simp, grind =] theorem sampi_apply (ζ B_comp : Matrix ι ι ℝ) (βζ J_comp : ℝ) (i j : ι) :
    sampi ζ B_comp βζ J_comp i j =
      -(doubleContract ζ B_comp + βζ * J_comp) * (1 : Matrix ι ι ℝ) i j := by simp [sampi_def]

/-- Compliance-form Eshelby-zeta increment identity (Eq. (3467)–(3500)): when `dζ` is symmetric
and `(dε^e, dz)` follow Eq. (3400), `dξ^ζ = \varstigma : dζ + \sampi dβ^ζ`. -/
theorem eshelby_increment_compliance_eq
    {ζ A_comp B_comp dζ dε : Matrix ι ι ℝ} {βζ J_comp dβζ dz : ℝ}
    {C_comp : Elasticity.FourthOrderTensor ι} (hdζ : dζ.IsSymm)
    (hdε : dε = Elasticity.applyMatrix C_comp dζ + dβζ • B_comp)
    (hdz : dz = doubleContract A_comp dζ + J_comp * dβζ) :
    dζ - (doubleContract ζ dε + βζ * dz) • (1 : Matrix ι ι ℝ) =
      Elasticity.applyMatrix (varstigma ζ A_comp βζ C_comp) dζ +
        dβζ • sampi ζ B_comp βζ J_comp := by
  rw [varstigma_def, Elasticity.applyMatrix_sub_left, Elasticity.applyMatrix_sub_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_symmIdentity_of_isSymm hdζ,
    Elasticity.applyMatrix_outerProd, Elasticity.applyMatrix_outerProd, ← doubleContract_eq_inner,
    ← doubleContract_eq_inner, doubleContract_leftDoubleContract, sampi_def, hdε, hdz,
    doubleContract_add_right, doubleContract_smul_right]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Stiffness-form Eshelby-zeta increment identity (Eq. (3778)–(3785)): when `dζ = D_{ee} : dε^e +
D_{ez} dz`, `dξ^ζ = \stigma : dε^e + Ξ dz`. -/
theorem eshelby_increment_stiffness_eq
    {ζ D_ez dζ dε : Matrix ι ι ℝ} {βζ dz : ℝ} {D_ee : Elasticity.FourthOrderTensor ι}
    (hdζ : dζ = Elasticity.applyMatrix D_ee dε + dz • D_ez) :
    dζ - (doubleContract ζ dε + βζ * dz) • (1 : Matrix ι ι ℝ) =
      Elasticity.applyMatrix (stigma D_ee ζ) dε + dz • xiMat D_ez βζ := by
  rw [stigma_def, xiMat_def, Elasticity.applyMatrix_sub_left, Elasticity.applyMatrix_outerProd,
    ← doubleContract_eq_inner, hdζ]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma eq_iff_sub_add_add {α : Type*} [AddCommGroup α] {lhs a b c d : α}
    (h : lhs = a + b + c) : lhs = d ↔ a - d + b + c = 0 := by
  rw [h, ← sub_eq_zero]; constructor <;> intro p <;> (convert p using 1; abel)

section StressSolve

variable (C_comp : Elasticity.FourthOrderTensor ι) (B_comp A_comp : Matrix ι ι ℝ)
  (J_comp : ℝ) (ζ : Matrix ι ι ℝ) (βζ Δγ : ℝ) (Φ_ξ Φ_ξβ Φ_βξ : Matrix ι ι ℝ) (Φ_β Φ_ββ : ℝ)
  (Φ_ξξ : Elasticity.FourthOrderTensor ι)

/-- Stress-solve block operator `[A]` acting on `(dζ, dβ^ζ, dΔγ)` (Eq. (3506)–(3628)). -/
noncomputable def stressSolveBlockOp (x : ConstitutiveLinState ι) : ConstitutiveLinState ι :=
  let vs := varstigma ζ A_comp βζ C_comp; let sp := sampi ζ B_comp βζ J_comp
  (Elasticity.applyMatrix (C_comp + Δγ • Elasticity.tensorComp Φ_ξξ vs) x.1 +
    x.2.1 • (B_comp + Δγ • (Elasticity.applyMatrix Φ_ξξ sp + Φ_ξβ)) + x.2.2 • Φ_ξ,
   doubleContract (A_comp + Δγ • leftDoubleContract Φ_βξ vs) x.1 +
    (J_comp + Δγ * (doubleContract Φ_βξ sp + Φ_ββ)) * x.2.1 + Φ_β * x.2.2,
   doubleContract (leftDoubleContract Φ_ξ vs) x.1 + (doubleContract Φ_ξ sp + Φ_β) * x.2.1)

theorem stressSolveBlockOp_def (x : ConstitutiveLinState ι) :
    stressSolveBlockOp C_comp B_comp A_comp J_comp ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ Φ_ξξ x =
      (Elasticity.applyMatrix
          (C_comp + Δγ • Elasticity.tensorComp Φ_ξξ (varstigma ζ A_comp βζ C_comp)) x.1 +
        x.2.1 • (B_comp + Δγ •
          (Elasticity.applyMatrix Φ_ξξ (sampi ζ B_comp βζ J_comp) + Φ_ξβ)) + x.2.2 • Φ_ξ,
       doubleContract (A_comp + Δγ • leftDoubleContract Φ_βξ (varstigma ζ A_comp βζ C_comp)) x.1 +
        (J_comp + Δγ * (doubleContract Φ_βξ (sampi ζ B_comp βζ J_comp) + Φ_ββ)) * x.2.1 +
        Φ_β * x.2.2,
       doubleContract (leftDoubleContract Φ_ξ (varstigma ζ A_comp βζ C_comp)) x.1 +
        (doubleContract Φ_ξ (sampi ζ B_comp βζ J_comp) + Φ_β) * x.2.1) := by rfl

/-- Equivalence between `[A] (dζ, dβ^ζ, dΔγ) = (dε_tr, 0, 0)` and the linearised return-mapping
equations `eq:linear_system_0` under compliance substitution `eq:linear_system_2`. -/
theorem stressSolveBlockOp_iff_returnMap_lin
    {dζ dε_tr : Matrix ι ι ℝ} {dβζ dΔγ : ℝ} (hdζ : dζ.IsSymm) :
    let dε := Elasticity.applyMatrix C_comp dζ + dβζ • B_comp
    let dz := doubleContract A_comp dζ + J_comp * dβζ
    let dξ := dζ - (doubleContract ζ dε + βζ * dz) • (1 : Matrix ι ι ℝ)
    stressSolveBlockOp C_comp B_comp A_comp J_comp ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ Φ_ξξ
        (dζ, dβζ, dΔγ) = (dε_tr, 0, 0) ↔
      dε - dε_tr + dΔγ • Φ_ξ + Δγ • (Elasticity.applyMatrix Φ_ξξ dξ + dβζ • Φ_ξβ) = 0 ∧
      dz + dΔγ * Φ_β + Δγ * (doubleContract Φ_βξ dξ + Φ_ββ * dβζ) = 0 ∧
      doubleContract Φ_ξ dξ + Φ_β * dβζ = 0 := by
  intro dε dz dξ
  have hdξ : dξ = Elasticity.applyMatrix (varstigma ζ A_comp βζ C_comp) dζ +
      dβζ • sampi ζ B_comp βζ J_comp := eshelby_increment_compliance_eq hdζ rfl rfl
  rw [stressSolveBlockOp_def]; simp only [Prod.mk.injEq]
  refine and_congr (eq_iff_sub_add_add ?_) (and_congr (Eq.congr_left ?_) (Eq.congr_left ?_))
  · rw [Elasticity.applyMatrix_add_left, Elasticity.applyMatrix_smul_left,
      Elasticity.applyMatrix_tensorComp, hdξ, Elasticity.applyMatrix_add_right,
      Elasticity.applyMatrix_smul_right]
    ext i j; simp only [dε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [doubleContract_add_left, doubleContract_smul_left, doubleContract_leftDoubleContract, hdξ,
      doubleContract_add_right, doubleContract_smul_right]; simp only [dz]; ring
  · rw [doubleContract_leftDoubleContract, hdξ, doubleContract_add_right,
      doubleContract_smul_right]; ring

/-- If `A_inv` is a right inverse of `stressSolveBlockOp`, then `x := A_inv (dε_tr, 0, 0)` solves
the linearised return-mapping equations and `x.1` provides `D^{alg}(dε_tr)` (Eq. (3629)). -/
theorem stressSolve_inv_first_block
    (A_inv : ConstitutiveLinState ι → ConstitutiveLinState ι)
    (h_inv : ∀ b,
      stressSolveBlockOp C_comp B_comp A_comp J_comp ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ Φ_ξξ
        (A_inv b) = b)
    (dε_tr : Matrix ι ι ℝ) (hdζ : (A_inv (dε_tr, 0, 0)).1.IsSymm) :
    let dζ := (A_inv (dε_tr, 0, 0)).1; let dβζ := (A_inv (dε_tr, 0, 0)).2.1
    let dΔγ := (A_inv (dε_tr, 0, 0)).2.2
    let dε := Elasticity.applyMatrix C_comp dζ + dβζ • B_comp
    let dz := doubleContract A_comp dζ + J_comp * dβζ
    let dξ := dζ - (doubleContract ζ dε + βζ * dz) • (1 : Matrix ι ι ℝ)
    dε - dε_tr + dΔγ • Φ_ξ + Δγ • (Elasticity.applyMatrix Φ_ξξ dξ + dβζ • Φ_ξβ) = 0 ∧
    dz + dΔγ * Φ_β + Δγ * (doubleContract Φ_βξ dξ + Φ_ββ * dβζ) = 0 ∧
    doubleContract Φ_ξ dξ + Φ_β * dβζ = 0 :=
  (stressSolveBlockOp_iff_returnMap_lin C_comp B_comp A_comp J_comp ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ
    Φ_β Φ_ββ Φ_ξξ hdζ).mp (h_inv (dε_tr, 0, 0))

end StressSolve

section StrainSolve

variable (D_ee : Elasticity.FourthOrderTensor ι) (D_ez D_ze : Matrix ι ι ℝ) (D_zz : ℝ)
  (ζ : Matrix ι ι ℝ) (βζ Δγ : ℝ) (Φ_ξ Φ_ξβ Φ_βξ : Matrix ι ι ℝ) (Φ_β Φ_ββ : ℝ)
  (Φ_ξξ : Elasticity.FourthOrderTensor ι)

/-- Strain-solve block operator `[Ǎ]` acting on `(dε^e, dz, dΔγ)` (Eq. (3633)–(3758)). -/
noncomputable def strainSolveBlockOp (x : ConstitutiveLinState ι) : ConstitutiveLinState ι :=
  let st := stigma D_ee ζ; let xm := xiMat D_ez βζ
  (Elasticity.applyMatrix (Elasticity.symmIdentity +
      Δγ • (Elasticity.tensorComp Φ_ξξ st + Elasticity.outerProd Φ_ξβ D_ze)) x.1 +
    x.2.1 • (Δγ • (Elasticity.applyMatrix Φ_ξξ xm + D_zz • Φ_ξβ)) + x.2.2 • Φ_ξ,
   doubleContract (Δγ • (leftDoubleContract Φ_βξ st + Φ_ββ • D_ze)) x.1 +
    (1 + Δγ * (doubleContract Φ_βξ xm + Φ_ββ * D_zz)) * x.2.1 + Φ_β * x.2.2,
   doubleContract (leftDoubleContract Φ_ξ st + Φ_β • D_ze) x.1 +
    (doubleContract Φ_ξ xm + Φ_β * D_zz) * x.2.1)

theorem strainSolveBlockOp_def (x : ConstitutiveLinState ι) :
    strainSolveBlockOp D_ee D_ez D_ze D_zz ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ Φ_ξξ x =
      (Elasticity.applyMatrix
          (Elasticity.symmIdentity + Δγ • (Elasticity.tensorComp Φ_ξξ (stigma D_ee ζ) +
            Elasticity.outerProd Φ_ξβ D_ze)) x.1 +
        x.2.1 • (Δγ • (Elasticity.applyMatrix Φ_ξξ (xiMat D_ez βζ) + D_zz • Φ_ξβ)) +
        x.2.2 • Φ_ξ,
       doubleContract (Δγ • (leftDoubleContract Φ_βξ (stigma D_ee ζ) + Φ_ββ • D_ze)) x.1 +
        (1 + Δγ * (doubleContract Φ_βξ (xiMat D_ez βζ) + Φ_ββ * D_zz)) * x.2.1 +
        Φ_β * x.2.2,
       doubleContract (leftDoubleContract Φ_ξ (stigma D_ee ζ) + Φ_β • D_ze) x.1 +
        (doubleContract Φ_ξ (xiMat D_ez βζ) + Φ_β * D_zz) * x.2.1) := by rfl

/-- Equivalence between `[Ǎ] (dε^e, dz, dΔγ) = (dε_tr, 0, 0)` and the linearised return-mapping
equations `eq:linear_system_0` under stiffness substitution `eq:linear_system_1`. -/
theorem strainSolveBlockOp_iff_returnMap_lin
    {dε dε_tr : Matrix ι ι ℝ} {dz dΔγ : ℝ} (hdε : dε.IsSymm) :
    let dζ := Elasticity.applyMatrix D_ee dε + dz • D_ez
    let dβζ := doubleContract D_ze dε + D_zz * dz
    let dξ := dζ - (doubleContract ζ dε + βζ * dz) • (1 : Matrix ι ι ℝ)
    strainSolveBlockOp D_ee D_ez D_ze D_zz ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ Φ_ξξ
        (dε, dz, dΔγ) = (dε_tr, 0, 0) ↔
      dε - dε_tr + dΔγ • Φ_ξ + Δγ • (Elasticity.applyMatrix Φ_ξξ dξ + dβζ • Φ_ξβ) = 0 ∧
      dz + dΔγ * Φ_β + Δγ * (doubleContract Φ_βξ dξ + Φ_ββ * dβζ) = 0 ∧
      doubleContract Φ_ξ dξ + Φ_β * dβζ = 0 := by
  intro dζ dβζ dξ
  have hdξ : dξ = Elasticity.applyMatrix (stigma D_ee ζ) dε + dz • xiMat D_ez βζ :=
    eshelby_increment_stiffness_eq rfl
  rw [strainSolveBlockOp_def]; simp only [Prod.mk.injEq]
  refine and_congr (eq_iff_sub_add_add ?_) (and_congr (Eq.congr_left ?_) (Eq.congr_left ?_))
  · rw [Elasticity.applyMatrix_add_left, Elasticity.applyMatrix_symmIdentity_of_isSymm hdε,
      Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_add_left,
      Elasticity.applyMatrix_tensorComp, Elasticity.applyMatrix_outerProd,
      ← doubleContract_eq_inner, hdξ, Elasticity.applyMatrix_add_right,
      Elasticity.applyMatrix_smul_right]
    ext i j; simp only [dβζ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [doubleContract_smul_left, doubleContract_add_left, doubleContract_leftDoubleContract,
      doubleContract_smul_left, hdξ, doubleContract_add_right, doubleContract_smul_right]
    simp only [dβζ]; ring
  · rw [doubleContract_add_left, doubleContract_leftDoubleContract, doubleContract_smul_left,
      hdξ, doubleContract_add_right, doubleContract_smul_right]; simp only [dβζ]; ring

/-- If `A_check_inv` is a right inverse of `strainSolveBlockOp`, then
`x_check := A_check_inv (dε_tr, 0, 0)` solves the linearised return-mapping equations and
`x_check.1` gives `dε^e = (∂ε^e / ∂ε^{e,tr}) : dε^{e,tr}` (Eq. (3789)). -/
theorem strainSolve_inv_first_block
    (A_check_inv : ConstitutiveLinState ι → ConstitutiveLinState ι)
    (h_inv : ∀ b,
      strainSolveBlockOp D_ee D_ez D_ze D_zz ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ Φ_ξξ
        (A_check_inv b) = b)
    (dε_tr : Matrix ι ι ℝ) (hdε : (A_check_inv (dε_tr, 0, 0)).1.IsSymm) :
    let dε := (A_check_inv (dε_tr, 0, 0)).1; let dz := (A_check_inv (dε_tr, 0, 0)).2.1
    let dΔγ := (A_check_inv (dε_tr, 0, 0)).2.2
    let dζ := Elasticity.applyMatrix D_ee dε + dz • D_ez
    let dβζ := doubleContract D_ze dε + D_zz * dz
    let dξ := dζ - (doubleContract ζ dε + βζ * dz) • (1 : Matrix ι ι ℝ)
    dε - dε_tr + dΔγ • Φ_ξ + Δγ • (Elasticity.applyMatrix Φ_ξξ dξ + dβζ • Φ_ξβ) = 0 ∧
    dz + dΔγ * Φ_β + Δγ * (doubleContract Φ_βξ dξ + Φ_ββ * dβζ) = 0 ∧
    doubleContract Φ_ξ dξ + Φ_β * dβζ = 0 :=
  (strainSolveBlockOp_iff_returnMap_lin D_ee D_ez D_ze D_zz ζ βζ Δγ Φ_ξ Φ_ξβ Φ_βξ Φ_β Φ_ββ
    Φ_ξξ hdε).mp (h_inv (dε_tr, 0, 0))

end StrainSolve

end ConstitutiveSystems

end Papers.arxiv_2603_08220
