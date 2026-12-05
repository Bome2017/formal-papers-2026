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

public import Papers.arxiv_2603_08220.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cylindrical Coordinates and the Cavity Expansion Example (`arXiv:2603.08220v1`)

Formalization of Section 2 ("A cavity expansion problem") and Appendix C (cylindrical metrics,
shifter, and Christoffel symbols) of Pretti, Bird, Coombs, and Augarde, using standard Lean
axioms.

## Main declarations

* `cylindricalToCartesian_cartesianToCylindrical`,
  `cartesianToCylindrical_cylindricalToCartesian`, `contDiff_cylindricalToCartesian`: local chart
  inverses and smoothness on `EuclideanSpace ℝ (Fin 3)`.
* `cylindrical_jacobianMatrix_eq`, `cylindrical_jacobianDet_eq`,
  `cartesianToCylindrical_jacobianMatrix_eq`,
  `cartesianToCylindrical_jacobianMatrix_cylindricalToCartesian`, `cylindrical_metricMatrix_eq`,
  `cylindrical_contravariantMetric_eq`, `cylindrical_shifterMatrix_eq`,
  `cylindrical_christoffel_eq`: cylindrical Jacobians, metric, shifter, and Christoffel symbols.
* `cavityExpansionCartesian`, `cavityExpansionCylindrical`,
  `cavityExpansionCartesian_displacement`, `cavityExpansionCartesian_jacobianMatrix`,
  `cavityExpansion_curvilinearDefGrad`, `cavityExpansion_det_discrepancy`,
  `cavityExpansion_curvilinearJacobian`, `cavityExpansion_physicalDefGrad`: cavity expansion
  kinematics and Section 2 determinant/component caveats.

## Source correspondence

* `MainArxiv.tex` (`arXiv:2603.08220v1`):
  - `\label{sec:cavity_expansion}` through `\label{eq:example_curvilinear_def_gradient}`
    (lines 231–555).
  - `\label{eq:metric_coefficient_components}`,
    `\label{eq:Christoffel_symbol_original_non-zero_components}` (lines 3796–3855).
-/

public section

namespace Papers.arxiv_2603_08220

open Matrix PaperLib

/-! ### Private Helpers -/

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i <;> assumption

private theorem lp3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i <;> assumption

private theorem mat3_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem mat3_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

private noncomputable abbrev coordProj (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private theorem differentiableAt_coord (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j) x :=
  (coordProj j).differentiableAt

private theorem partialDeriv_cos {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    Curvilinear.partialDeriv i (fun y ↦ Real.cos (f y)) x =
      -Real.sin (f x) * Curvilinear.partialDeriv i f x := by
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_cos hf, smul_apply, smul_eq_mul]

private theorem partialDeriv_sin {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    Curvilinear.partialDeriv i (fun y ↦ Real.sin (f y)) x =
      Real.cos (f x) * Curvilinear.partialDeriv i f x := by
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_sin hf, smul_apply, smul_eq_mul]

private theorem partialDeriv_arctan {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    Curvilinear.partialDeriv i (fun y ↦ Real.arctan (f y)) x =
      (1 / (1 + f x ^ 2)) * Curvilinear.partialDeriv i f x := by
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_arctan hf, smul_apply, smul_eq_mul]

private theorem partialDeriv_sqrt {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (i : Fin 3) :
    Curvilinear.partialDeriv i (fun y ↦ Real.sqrt (f y)) x =
      (1 / (2 * Real.sqrt (f x))) * Curvilinear.partialDeriv i f x := by
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_sqrt hf hfx, smul_apply, smul_eq_mul]

private theorem partialDeriv_sq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    Curvilinear.partialDeriv i (fun y ↦ f y ^ 2) x =
      2 * f x * Curvilinear.partialDeriv i f x := by
  simp_rw [sq]
  rw [Curvilinear.partialDeriv_mul hf hf i]
  ring

/-! ### Cylindrical Chart Inverse and Smoothness -/

section CylindricalCharts

/-- The forward cylindrical chart is a right inverse of `cartesianToCylindrical` when
`0 < z 0`. -/
theorem cylindricalToCartesian_cartesianToCylindrical {z : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 < z 0) :
    cylindricalToCartesian (cartesianToCylindrical z) = z := by
  have hr2 : 0 < z 0 ^ 2 + z 1 ^ 2 := by positivity
  have hr : 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := Real.sqrt_pos.mpr hr2
  have hden : Real.sqrt (1 + (z 1 / z 0) ^ 2) = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) / z 0 := by
    have h1 : 1 + (z 1 / z 0) ^ 2 = (z 0 ^ 2 + z 1 ^ 2) / z 0 ^ 2 := by field_simp [hz.ne']
    rw [h1, Real.sqrt_div hr2.le, Real.sqrt_sq hz.le]
  apply lp3_ext
  · rw [cylindricalToCartesian_zero, cartesianToCylindrical_zero, cartesianToCylindrical_one,
      Real.cos_arctan, hden]
    field_simp [hr.ne', hz.ne']
  · rw [cylindricalToCartesian_one, cartesianToCylindrical_zero, cartesianToCylindrical_one,
      Real.sin_arctan, hden]
    field_simp [hr.ne', hz.ne']
  · rw [cylindricalToCartesian_two, cartesianToCylindrical_two]

/-- `cartesianToCylindrical` is a left inverse of `cylindricalToCartesian` for `0 < x 0` and
`x 1 ∈ (-π / 2, π / 2)`. -/
theorem cartesianToCylindrical_cylindricalToCartesian {x : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < x 0) (hΘ : x 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    cartesianToCylindrical (cylindricalToCartesian x) = x := by
  have hcos : 0 < Real.cos (x 1) := Real.cos_pos_of_mem_Ioo hΘ
  apply lp3_ext
  · rw [cartesianToCylindrical_zero, cylindricalToCartesian_zero, cylindricalToCartesian_one]
    have hsq : (x 0 * Real.cos (x 1)) ^ 2 + (x 0 * Real.sin (x 1)) ^ 2 = x 0 ^ 2 := by
      linear_combination x 0 ^ 2 * Real.cos_sq_add_sin_sq (x 1)
    rw [hsq, Real.sqrt_sq hR.le]
  · rw [cartesianToCylindrical_one, cylindricalToCartesian_one, cylindricalToCartesian_zero]
    have hrat : x 0 * Real.sin (x 1) / (x 0 * Real.cos (x 1)) = Real.tan (x 1) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hR.ne', hcos.ne']
    rw [hrat, Real.arctan_tan hΘ.1 hΘ.2]
  · rw [cartesianToCylindrical_two, cylindricalToCartesian_two]

private theorem cylindricalToCartesian_eq_sum :
    cylindricalToCartesian = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (x 0 * Real.cos (x 1)) • EuclideanSpace.single 0 1 +
        (x 0 * Real.sin (x 1)) • EuclideanSpace.single 1 1 +
        x 2 • EuclideanSpace.single 2 1 := by
  funext x
  apply lp3_ext <;> simp

/-- The forward cylindrical coordinate transformation is smooth (analytic) everywhere. -/
theorem contDiff_cylindricalToCartesian : ContDiff ℝ ⊤ cylindricalToCartesian := by
  rw [cylindricalToCartesian_eq_sum]
  have h0 : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := (coordProj 0).contDiff
  have h1 : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 := (coordProj 1).contDiff
  have h2 : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 := (coordProj 2).contDiff
  exact (((h0.mul h1.cos).smul contDiff_const).add
    ((h0.mul h1.sin).smul contDiff_const)).add (h2.smul contDiff_const)

/-- The forward cylindrical coordinate transformation is differentiable at every point. -/
theorem differentiableAt_cylindricalToCartesian (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ cylindricalToCartesian x :=
  contDiff_cylindricalToCartesian.contDiffAt.differentiableAt (by simp)

/-- The inverse cylindrical transformation is differentiable at every point with `0 < z 0`. -/
theorem differentiableAt_cartesianToCylindrical {z : EuclideanSpace ℝ (Fin 3)} (hz : 0 < z 0) :
    DifferentiableAt ℝ cartesianToCylindrical z := by
  have heq : cartesianToCylindrical = fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2) • EuclideanSpace.single 0 1 +
        Real.arctan (y 1 / y 0) • EuclideanSpace.single 1 1 +
        y 2 • EuclideanSpace.single 2 1 := by
    funext y
    apply lp3_ext <;> simp
  rw [heq]
  have d0 := differentiableAt_coord 0 z
  have d1 := differentiableAt_coord 1 z
  have d2 := differentiableAt_coord 2 z
  have hr2 : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by positivity
  have dR : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) z := ((d0.fun_pow 2).add (d1.fun_pow 2)).sqrt hr2
  have dΘ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.arctan (y 1 / y 0)) z :=
    ((d1.fun_mul (d0.fun_inv hz.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv (y 1) (y 0)).symm)).arctan
  exact ((dR.smul_const _).add (dΘ.smul_const _)).add (d2.smul_const _)

end CylindricalCharts

/-! ### Cylindrical Jacobian, Metric, Shifter, and Christoffel Symbols -/

section CylindricalCalculus

private theorem cylindrical_jacobianMatrix_of (x : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianMatrix cylindricalToCartesian x =
      Matrix.of ![![Real.cos (x 1), -x 0 * Real.sin (x 1), 0],
        ![Real.sin (x 1), x 0 * Real.cos (x 1), 0],
        ![0, 0, 1]] := by
  have d0 := differentiableAt_coord 0 x
  have d1 := differentiableAt_coord 1 x
  have hr0 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun y ↦ cylindricalToCartesian y 0) x =
      ![Real.cos (x 1), -x 0 * Real.sin (x 1), 0] j := by
    refine fin3_forall ?_ ?_ ?_ <;>
      (simp_rw [cylindricalToCartesian_zero]
       rw [Curvilinear.partialDeriv_mul d0 d1.cos, partialDeriv_cos d1]
       simp_rw [Curvilinear.partialDeriv_coord]; simp)
  have hr1 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun y ↦ cylindricalToCartesian y 1) x =
      ![Real.sin (x 1), x 0 * Real.cos (x 1), 0] j := by
    refine fin3_forall ?_ ?_ ?_ <;>
      (simp_rw [cylindricalToCartesian_one]
       rw [Curvilinear.partialDeriv_mul d0 d1.sin, partialDeriv_sin d1]
       simp_rw [Curvilinear.partialDeriv_coord]; simp)
  have hr2 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun y ↦ cylindricalToCartesian y 2) x =
      ![0, 0, 1] j := by
    refine fin3_forall ?_ ?_ ?_ <;>
      (simp_rw [cylindricalToCartesian_two, Curvilinear.partialDeriv_coord]; simp)
  ext i j
  rw [Curvilinear.jacobianMatrix_apply, Matrix.of_apply]
  revert i
  exact fin3_forall (hr0 j) (hr1 j) (hr2 j)

/-- Jacobian matrix `∂z^J / ∂x^A` of the forward cylindrical transformation. -/
theorem cylindrical_jacobianMatrix_eq (x : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianMatrix cylindricalToCartesian x =
      ![![Real.cos (x 1), -x 0 * Real.sin (x 1), 0],
        ![Real.sin (x 1), x 0 * Real.cos (x 1), 0],
        ![0, 0, 1]] :=
  cylindrical_jacobianMatrix_of x

/-- Jacobian determinant of the forward cylindrical transformation equals the radius `x 0`. -/
theorem cylindrical_jacobianDet_eq (x : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianDet cylindricalToCartesian x = x 0 := by
  rw [Curvilinear.jacobianDet_eq_det, cylindrical_jacobianMatrix_of, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination x 0 * Real.cos_sq_add_sin_sq (x 1)

private theorem cylindrical_jacobianMatrix_inv_of {x : EuclideanSpace ℝ (Fin 3)} (hR : x 0 ≠ 0) :
    (Curvilinear.jacobianMatrix cylindricalToCartesian x)⁻¹ =
      Matrix.of ![![Real.cos (x 1), Real.sin (x 1), 0],
        ![-Real.sin (x 1) / x 0, Real.cos (x 1) / x 0, 0],
        ![0, 0, 1]] := by
  rw [cylindrical_jacobianMatrix_of]
  apply Matrix.inv_eq_right_inv
  apply mat3_ext <;>
    simp only [mat3_mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  all_goals (field_simp [hR]; nlinarith [Real.cos_sq_add_sin_sq (x 1)])

/-- Inverse of the forward cylindrical Jacobian matrix when `x 0 ≠ 0`. -/
theorem cylindrical_jacobianMatrix_inv {x : EuclideanSpace ℝ (Fin 3)} (hR : x 0 ≠ 0) :
    (Curvilinear.jacobianMatrix cylindricalToCartesian x)⁻¹ =
      ![![Real.cos (x 1), Real.sin (x 1), 0],
        ![-Real.sin (x 1) / x 0, Real.cos (x 1) / x 0, 0],
        ![0, 0, 1]] :=
  cylindrical_jacobianMatrix_inv_of hR

private theorem cartesianToCylindrical_jacobianMatrix_of {z : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 < z 0) :
    Curvilinear.jacobianMatrix cartesianToCylindrical z =
      Matrix.of ![![z 0 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2), z 1 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2), 0],
        ![-z 1 / (z 0 ^ 2 + z 1 ^ 2), z 0 / (z 0 ^ 2 + z 1 ^ 2), 0],
        ![0, 0, 1]] := by
  have d0 := differentiableAt_coord 0 z
  have d1 := differentiableAt_coord 1 z
  have hr2 : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by positivity
  have dsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2 + y 1 ^ 2) z :=
    (d0.fun_pow 2).add (d1.fun_pow 2)
  have ddiv : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 / y 0) z :=
    (d1.fun_mul (d0.fun_inv hz.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv (y 1) (y 0)).symm)
  have hr0 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun y ↦ cartesianToCylindrical y 0) z =
      ![z 0 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2), z 1 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2), 0] j := by
    refine fin3_forall ?_ ?_ ?_ <;>
      (simp_rw [cartesianToCylindrical_zero]
       rw [partialDeriv_sqrt dsq hr2, Curvilinear.partialDeriv_add (d0.fun_pow 2) (d1.fun_pow 2),
         partialDeriv_sq d0, partialDeriv_sq d1]
       simp_rw [Curvilinear.partialDeriv_coord]; simp)
    all_goals ring
  have hr1 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun y ↦ cartesianToCylindrical y 1) z =
      ![-z 1 / (z 0 ^ 2 + z 1 ^ 2), z 0 / (z 0 ^ 2 + z 1 ^ 2), 0] j := by
    refine fin3_forall ?_ ?_ ?_ <;>
      (simp_rw [cartesianToCylindrical_one]
       rw [partialDeriv_arctan ddiv, Curvilinear.partialDeriv_div d1 d0 hz.ne']
       simp_rw [Curvilinear.partialDeriv_coord]; simp)
    all_goals field_simp [hz.ne', hr2]
  have hr2' : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun y ↦ cartesianToCylindrical y 2) z =
      ![0, 0, 1] j := by
    refine fin3_forall ?_ ?_ ?_ <;>
      (simp_rw [cartesianToCylindrical_two, Curvilinear.partialDeriv_coord]; simp)
  ext i j
  rw [Curvilinear.jacobianMatrix_apply, Matrix.of_apply]
  revert i
  exact fin3_forall (hr0 j) (hr1 j) (hr2' j)

/-- Jacobian matrix `∂x^a / ∂z^j` of `cartesianToCylindrical` at any point `z` with `0 < z 0`. -/
theorem cartesianToCylindrical_jacobianMatrix_eq {z : EuclideanSpace ℝ (Fin 3)} (hz : 0 < z 0) :
    Curvilinear.jacobianMatrix cartesianToCylindrical z =
      ![![z 0 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2), z 1 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2), 0],
        ![-z 1 / (z 0 ^ 2 + z 1 ^ 2), z 0 / (z 0 ^ 2 + z 1 ^ 2), 0],
        ![0, 0, 1]] :=
  cartesianToCylindrical_jacobianMatrix_of hz

private theorem cartesianToCylindrical_jacobianMatrix_cylindricalToCartesian_of
    {x : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x 0)
    (hΘ : x 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Curvilinear.jacobianMatrix cartesianToCylindrical (cylindricalToCartesian x) =
      Matrix.of ![![Real.cos (x 1), Real.sin (x 1), 0],
        ![-Real.sin (x 1) / x 0, Real.cos (x 1) / x 0, 0],
        ![0, 0, 1]] := by
  have hz : 0 < cylindricalToCartesian x 0 := by
    rw [cylindricalToCartesian_zero]
    exact mul_pos hR (Real.cos_pos_of_mem_Ioo hΘ)
  rw [cartesianToCylindrical_jacobianMatrix_of hz]
  have hsq : cylindricalToCartesian x 0 ^ 2 + cylindricalToCartesian x 1 ^ 2 = x 0 ^ 2 := by
    rw [cylindricalToCartesian_zero, cylindricalToCartesian_one]
    linear_combination x 0 ^ 2 * Real.cos_sq_add_sin_sq (x 1)
  have hr :
      Real.sqrt (cylindricalToCartesian x 0 ^ 2 + cylindricalToCartesian x 1 ^ 2) = x 0 := by
    rw [hsq, Real.sqrt_sq hR.le]
  rw [hr, hsq]
  apply mat3_ext <;>
    simp only [Matrix.of_apply, cylindricalToCartesian_zero, cylindricalToCartesian_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  all_goals field_simp [hR.ne']

/-- Inverse Jacobian matrix `∂x^a / ∂z^j` evaluated at `cylindricalToCartesian x`. -/
theorem cartesianToCylindrical_jacobianMatrix_cylindricalToCartesian
    {x : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x 0)
    (hΘ : x 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Curvilinear.jacobianMatrix cartesianToCylindrical (cylindricalToCartesian x) =
      ![![Real.cos (x 1), Real.sin (x 1), 0],
        ![-Real.sin (x 1) / x 0, Real.cos (x 1) / x 0, 0],
        ![0, 0, 1]] :=
  cartesianToCylindrical_jacobianMatrix_cylindricalToCartesian_of hR hΘ

/-- Covariant metric matrix `g_{AB} = diag(1, R², 1)` in cylindrical coordinates (Appendix C). -/
theorem cylindrical_metricMatrix_eq (x : EuclideanSpace ℝ (Fin 3)) :
    metricMatrix cylindricalToCartesian x = Matrix.diagonal ![1, x 0 ^ 2, 1] := by
  rw [metricMatrix_def, cylindrical_jacobianMatrix_of]
  apply mat3_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq (x 1)
  · ring
  · ring
  · linear_combination x 0 ^ 2 * Real.cos_sq_add_sin_sq (x 1)

/-- Determinant of the cylindrical covariant metric matrix equals `R²`. -/
theorem cylindrical_metricMatrix_det (x : EuclideanSpace ℝ (Fin 3)) :
    (metricMatrix cylindricalToCartesian x).det = x 0 ^ 2 := by
  rw [cylindrical_metricMatrix_eq, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- Contravariant metric matrix `g^{AB} = diag(1, (R²)⁻¹, 1)` when `x 0 ≠ 0`. -/
theorem cylindrical_contravariantMetric_eq {x : EuclideanSpace ℝ (Fin 3)} (hR : x 0 ≠ 0) :
    contravariantMetric cylindricalToCartesian x = Matrix.diagonal ![1, (x 0 ^ 2)⁻¹, 1] := by
  rw [contravariantMetric_def, cylindrical_metricMatrix_eq]
  apply Matrix.inv_eq_right_inv
  apply mat3_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hR]

/-- Axisymmetric cylindrical shifter `S = diag(1, R / r, 1)` when `xₜ 1 = x₀ 1` and `xₜ 0 ≠ 0`
(Appendix C). -/
theorem cylindrical_shifterMatrix_eq {xₜ x₀ : EuclideanSpace ℝ (Fin 3)}
    (hRt : xₜ 0 ≠ 0) (hθ : xₜ 1 = x₀ 1) :
    shifterMatrix cylindricalToCartesian cylindricalToCartesian xₜ x₀ =
      Matrix.diagonal ![1, x₀ 0 / xₜ 0, 1] := by
  rw [shifterMatrix_def, cylindrical_jacobianMatrix_inv_of hRt, cylindrical_jacobianMatrix_of, hθ]
  apply mat3_ext <;>
    simp only [mat3_mul_apply, Matrix.of_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  · linear_combination Real.cos_sq_add_sin_sq (x₀ 1)
  · ring
  · field_simp [hRt]; ring
  · field_simp [hRt]; linear_combination x₀ 0 * Real.cos_sq_add_sin_sq (x₀ 1)

private theorem partialDeriv_cylindrical_jacobianMatrix
    (x : EuclideanSpace ℝ (Fin 3)) (J A B : Fin 3) :
    Curvilinear.partialDeriv B
        (fun y ↦ Curvilinear.jacobianMatrix cylindricalToCartesian y J A) x =
      if J = 0 ∧ A = 0 ∧ B = 1 then -Real.sin (x 1)
      else if J = 0 ∧ A = 1 ∧ B = 0 then -Real.sin (x 1)
      else if J = 0 ∧ A = 1 ∧ B = 1 then -x 0 * Real.cos (x 1)
      else if J = 1 ∧ A = 0 ∧ B = 1 then Real.cos (x 1)
      else if J = 1 ∧ A = 1 ∧ B = 0 then Real.cos (x 1)
      else if J = 1 ∧ A = 1 ∧ B = 1 then -x 0 * Real.sin (x 1)
      else 0 := by
  have d0 := differentiableAt_coord 0 x
  have d1 := differentiableAt_coord 1 x
  simp_rw [cylindrical_jacobianMatrix_of]
  revert J A B
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · refine fin3_forall ?_ ?_ ?_ <;>
      (simp only [Matrix.of_apply, Matrix.cons_val_zero]
       rw [partialDeriv_cos d1]; simp_rw [Curvilinear.partialDeriv_coord]; simp)
  · refine fin3_forall ?_ ?_ ?_ <;>
      (simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
       rw [Curvilinear.partialDeriv_mul d0.fun_neg d1.sin, Curvilinear.partialDeriv_neg,
         partialDeriv_sin d1]
       simp_rw [Curvilinear.partialDeriv_coord]; simp)
  · intro B; simp
  · refine fin3_forall ?_ ?_ ?_ <;>
      (simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
       rw [partialDeriv_sin d1]; simp_rw [Curvilinear.partialDeriv_coord]; simp)
  · refine fin3_forall ?_ ?_ ?_ <;>
      (simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
       rw [Curvilinear.partialDeriv_mul d0 d1.cos, partialDeriv_cos d1]
       simp_rw [Curvilinear.partialDeriv_coord]; simp)
  · intro B; simp
  · intro B; simp
  · intro B; simp
  · intro B; simp

/-- Exact 27-component formula for the cylindrical Christoffel symbols of the second kind
(Appendix C). -/
theorem cylindrical_christoffel_eq {x : EuclideanSpace ℝ (Fin 3)} (hR : x 0 ≠ 0)
    (C A B : Fin 3) :
    christoffelSymbol cylindricalToCartesian x C A B =
      if C = 1 ∧ ((A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0)) then (x 0)⁻¹
      else if C = 0 ∧ A = 1 ∧ B = 1 then -x 0
      else 0 := by
  rw [christoffelSymbol_def, cylindrical_jacobianMatrix_inv_of hR, Fin.sum_univ_three]
  simp_rw [partialDeriv_cylindrical_jacobianMatrix]
  revert C A B
  refine fin3_forall (fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
      (fin3_forall ?_ ?_ ?_))
    (fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_))
    (fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)) <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_ne_one, one_ne_zero, Fin.reduceEq,
      and_false, and_true, false_or, or_false, ↓reduceIte,
      mul_zero, add_zero, mul_neg, neg_mul]
  all_goals (field_simp [hR]; nlinarith [Real.cos_sq_add_sin_sq (x 1)])

end CylindricalCalculus

/-! ### Cavity Expansion Kinematics and Section 2 Caveats -/

section CavityExpansion

/-- Radial cavity expansion map `z ↦ (α X, α Y, Z)` in Cartesian coordinates on
`EuclideanSpace ℝ (Fin 3)`. -/
def cavityExpansionCartesian (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![α * z 0, α * z 1, z 2]

theorem cavityExpansionCartesian_def (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCartesian α z = WithLp.toLp 2 ![α * z 0, α * z 1, z 2] := by rfl

theorem cavityExpansionCartesian_apply (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cavityExpansionCartesian α z i = ![α * z 0, α * z 1, z 2] i := by rfl

@[simp, grind =]
theorem cavityExpansionCartesian_zero (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCartesian α z 0 = α * z 0 := by rfl

@[simp, grind =]
theorem cavityExpansionCartesian_one (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCartesian α z 1 = α * z 1 := by rfl

@[simp, grind =]
theorem cavityExpansionCartesian_two (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCartesian α z 2 = z 2 := by rfl

/-- Radial cavity expansion map `(R, Θ, Z) ↦ (α R, Θ, Z)` in cylindrical coordinates on
`EuclideanSpace ℝ (Fin 3)`. -/
def cavityExpansionCylindrical (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![α * x 0, x 1, x 2]

theorem cavityExpansionCylindrical_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCylindrical α x = WithLp.toLp 2 ![α * x 0, x 1, x 2] := by rfl

theorem cavityExpansionCylindrical_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cavityExpansionCylindrical α x i = ![α * x 0, x 1, x 2] i := by rfl

@[simp, grind =]
theorem cavityExpansionCylindrical_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCylindrical α x 0 = α * x 0 := by rfl

@[simp, grind =]
theorem cavityExpansionCylindrical_one (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCylindrical α x 1 = x 1 := by rfl

@[simp, grind =]
theorem cavityExpansionCylindrical_two (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCylindrical α x 2 = x 2 := by rfl

/-- Equivariance of the radial cavity expansion under the cylindrical-to-Cartesian chart. -/
theorem cavityExpansionCartesian_cylindricalToCartesian (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cavityExpansionCartesian α (cylindricalToCartesian x) =
      cylindricalToCartesian (cavityExpansionCylindrical α x) := by
  apply lp3_ext <;> simp <;> ring

/-- Cylindrical displacement components `U = ((α - 1) R, 0, 0)` of the cavity expansion. -/
theorem cavityExpansionCylindrical_displacement (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Continuum.displacement (cavityExpansionCylindrical α) x =
      WithLp.toLp 2 ![(α - 1) * x 0, 0, 0] := by
  rw [Continuum.displacement_apply]
  apply lp3_ext <;> simp
  ring

/-- Cartesian displacement components `U = ((α - 1) X, (α - 1) Y, 0)` of the cavity expansion. -/
theorem cavityExpansionCartesian_displacement (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    Continuum.displacement (cavityExpansionCartesian α) z =
      WithLp.toLp 2 ![(α - 1) * z 0, (α - 1) * z 1, 0] := by
  rw [Continuum.displacement_apply]
  apply lp3_ext <;> simp <;> ring

/-- The Cartesian cavity expansion map is differentiable everywhere. -/
theorem differentiableAt_cavityExpansionCartesian (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (cavityExpansionCartesian α) z := by
  have heq : cavityExpansionCartesian α = fun y : EuclideanSpace ℝ (Fin 3) ↦
      (α * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (α * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        y 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext y
    apply lp3_ext <;> simp
  rw [heq]
  exact ((((differentiableAt_coord 0 z).const_mul α).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
    (((differentiableAt_coord 1 z).const_mul α).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fun_add
    ((differentiableAt_coord 2 z).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

/-- Cartesian deformation gradient `diag(α, α, 1)` of the cavity expansion problem. -/
theorem cavityExpansionCartesian_jacobianMatrix (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianMatrix (cavityExpansionCartesian α) z = Matrix.diagonal ![α, α, 1] := by
  have dc (k j : Fin 3) (c : ℝ) :
      Curvilinear.partialDeriv j (fun y : EuclideanSpace ℝ (Fin 3) ↦ c * y k) z =
        if k = j then c else 0 := by
    rw [Curvilinear.partialDeriv_const_mul, Curvilinear.partialDeriv_coord]
    split_ifs <;> simp
  apply mat3_ext <;>
    (rw [Curvilinear.jacobianMatrix_apply]
     first
     | (simp_rw [cavityExpansionCartesian_zero]; rw [dc]; simp)
     | (simp_rw [cavityExpansionCartesian_one]; rw [dc]; simp)
     | (simp_rw [cavityExpansionCartesian_two]; rw [Curvilinear.partialDeriv_coord]; simp))

/-- Cartesian Jacobian determinant `α²` of the cavity expansion problem. -/
theorem cavityExpansionCartesian_jacobianDet (α : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    Curvilinear.jacobianDet (cavityExpansionCartesian α) z = α ^ 2 := by
  rw [Curvilinear.jacobianDet_eq_det, cavityExpansionCartesian_jacobianMatrix,
    Matrix.det_diagonal, Fin.prod_univ_three]
  simp [sq]

/-- General chain-rule factorization of `curvilinearDefGrad` via `J_{Ψₜ} * J_φ * J_{Φ₀}`. -/
theorem curvilinearDefGrad_eq_mul {D : ℕ}
    {Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x₀ : EuclideanSpace ℝ (Fin D)}
    (hΨ : DifferentiableAt ℝ Ψₜ (φ (Φ₀ x₀)))
    (hφ : DifferentiableAt ℝ φ (Φ₀ x₀))
    (hΦ : DifferentiableAt ℝ Φ₀ x₀) :
    curvilinearDefGrad Ψₜ Φ₀ φ x₀ =
      Curvilinear.jacobianMatrix Ψₜ (φ (Φ₀ x₀)) *
        Curvilinear.jacobianMatrix φ (Φ₀ x₀) *
        Curvilinear.jacobianMatrix Φ₀ x₀ := by
  rw [curvilinearDefGrad_def, show Ψₜ ∘ φ ∘ Φ₀ = Ψₜ ∘ (φ ∘ Φ₀) from rfl,
    Curvilinear.jacobianMatrix_comp (Ψ := Ψₜ) (Φ := φ ∘ Φ₀) hΨ (hφ.comp x₀ hΦ),
    Curvilinear.jacobianMatrix_comp hφ hΦ, ← Matrix.mul_assoc]
  rfl

/-- Curvilinear deformation gradient `X^a_A = diag(α, 1, 1)` of the cavity expansion problem for
`0 < α`, `0 < x₀ 0`, and `x₀ 1 ∈ (-π / 2, π / 2)`. -/
theorem cavityExpansion_curvilinearDefGrad {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0)
    (hΘ : x₀ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    curvilinearDefGrad cartesianToCylindrical cylindricalToCartesian
        (cavityExpansionCartesian α) x₀ =
      Matrix.diagonal ![α, 1, 1] := by
  have hz : 0 < cavityExpansionCartesian α (cylindricalToCartesian x₀) 0 := by
    rw [cavityExpansionCartesian_zero, cylindricalToCartesian_zero]
    exact mul_pos hα (mul_pos hR (Real.cos_pos_of_mem_Ioo hΘ))
  rw [curvilinearDefGrad_eq_mul (differentiableAt_cartesianToCylindrical hz)
      (differentiableAt_cavityExpansionCartesian α _)
      (differentiableAt_cylindricalToCartesian x₀),
    cavityExpansionCartesian_cylindricalToCartesian,
    cartesianToCylindrical_jacobianMatrix_cylindricalToCartesian_of
      (by simpa using mul_pos hα hR) (by simpa using hΘ),
    cavityExpansionCartesian_jacobianMatrix, cylindrical_jacobianMatrix_of]
  apply mat3_ext <;>
    simp only [mat3_mul_apply, Matrix.mul_diagonal, Matrix.of_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, cavityExpansionCylindrical_zero, cavityExpansionCylindrical_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  all_goals (field_simp [hα.ne', hR.ne']; nlinarith [Real.cos_sq_add_sin_sq (x₀ 1)])

/-- Determinant of the curvilinear deformation gradient equals `α`. -/
theorem cavityExpansion_curvilinearDefGrad_det {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0)
    (hΘ : x₀ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (curvilinearDefGrad cartesianToCylindrical cylindricalToCartesian
      (cavityExpansionCartesian α) x₀).det = α := by
  rw [cavityExpansion_curvilinearDefGrad hα hR hΘ, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- The out-of-plane coordinate component `X^{ii}_{II}` of the curvilinear deformation gradient
equals `1`. -/
theorem cavityExpansion_curvilinearDefGrad_one_one {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0)
    (hΘ : x₀ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    curvilinearDefGrad cartesianToCylindrical cylindricalToCartesian
      (cavityExpansionCartesian α) x₀ 1 1 = 1 := by
  rw [cavityExpansion_curvilinearDefGrad hα hR hΘ]
  simp

/-- Section 2 first caveat: for `0 < α` with `α ≠ 1`, the naive curvilinear determinant `α`
differs from the Cartesian volume Jacobian `α²`. -/
theorem cavityExpansion_det_discrepancy {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (z : EuclideanSpace ℝ (Fin 3)) {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0)
    (hΘ : x₀ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (Curvilinear.jacobianMatrix (cavityExpansionCartesian α) z).det ≠
      (curvilinearDefGrad cartesianToCylindrical cylindricalToCartesian
        (cavityExpansionCartesian α) x₀).det := by
  rw [← Curvilinear.jacobianDet_eq_det, cavityExpansionCartesian_jacobianDet,
    cavityExpansion_curvilinearDefGrad_det hα hR hΘ]
  intro heq
  have hfac : α * (α - 1) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact hα.ne' h0
  · exact hα1 (sub_eq_zero.mp h1)

/-- Coordinate-invariant volume Jacobian `J = det(X) * √(det g_t) / √(det g_0)` restores the
true volume ratio `α²` in cylindrical coordinates. -/
theorem cavityExpansion_curvilinearJacobian {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0) :
    curvilinearJacobian (metricMatrix cylindricalToCartesian x₀)
        (metricMatrix cylindricalToCartesian (cavityExpansionCylindrical α x₀))
        (Matrix.diagonal ![α, 1, 1]) =
      α ^ 2 := by
  rw [curvilinearJacobian_def, cylindrical_metricMatrix_det, cylindrical_metricMatrix_det,
    cavityExpansionCylindrical_zero, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one]
  rw [Real.sqrt_sq (mul_pos hα hR).le, Real.sqrt_sq hR.le]
  field_simp [hR.ne']

/-- Coordinate-invariant Jacobian applied directly to `curvilinearDefGrad` equals `α²`. -/
theorem cavityExpansion_curvilinearJacobian_defGrad {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0)
    (hΘ : x₀ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    curvilinearJacobian (metricMatrix cylindricalToCartesian x₀)
        (metricMatrix cylindricalToCartesian (cavityExpansionCylindrical α x₀))
        (curvilinearDefGrad cartesianToCylindrical cylindricalToCartesian
          (cavityExpansionCartesian α) x₀) =
      α ^ 2 := by
  rw [cavityExpansion_curvilinearDefGrad hα hR hΘ]
  exact cavityExpansion_curvilinearJacobian hα hR

/-- Section 2 second caveat: converting the curvilinear deformation gradient `diag(α, 1, 1)` to
physical components yields `diag(α, α, 1)` with hoop component `X^{<ii II>} = α`. -/
theorem cavityExpansion_physicalDefGrad {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0) :
    physicalDefGrad (metricMatrix cylindricalToCartesian x₀)
        (metricMatrix cylindricalToCartesian (cavityExpansionCylindrical α x₀))
        (Matrix.diagonal ![α, 1, 1]) =
      Matrix.diagonal ![α, α, 1] := by
  rw [physicalDefGrad_def, cylindrical_metricMatrix_eq, cylindrical_metricMatrix_eq,
    cavityExpansionCylindrical_zero]
  apply mat3_ext <;> simp only [Matrix.of_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.sqrt_one, mul_one, div_one, zero_mul, zero_div, one_mul]
  rw [Real.sqrt_sq (mul_pos hα hR).le, Real.sqrt_sq hR.le]
  field_simp [hR.ne']

/-- Physical components of `curvilinearDefGrad` in the cavity expansion problem equal
`diag(α, α, 1)`. -/
theorem cavityExpansion_physicalDefGrad_defGrad {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0)
    (hΘ : x₀ 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    physicalDefGrad (metricMatrix cylindricalToCartesian x₀)
        (metricMatrix cylindricalToCartesian (cavityExpansionCylindrical α x₀))
        (curvilinearDefGrad cartesianToCylindrical cylindricalToCartesian
          (cavityExpansionCartesian α) x₀) =
      Matrix.diagonal ![α, α, 1] := by
  rw [cavityExpansion_curvilinearDefGrad hα hR hΘ]
  exact cavityExpansion_physicalDefGrad hα hR

/-- Physical out-of-plane hoop component `X^{<ii II>}` equals `α` whereas the coordinate component
`X^{ii}_{II}` equals `1`. -/
theorem cavityExpansion_physicalDefGrad_one_one {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hR : 0 < x₀ 0) :
    physicalDefGrad (metricMatrix cylindricalToCartesian x₀)
        (metricMatrix cylindricalToCartesian (cavityExpansionCylindrical α x₀))
        (Matrix.diagonal ![α, 1, 1]) 1 1 =
      α := by
  rw [cavityExpansion_physicalDefGrad hα hR]
  simp

end CavityExpansion

end Papers.arxiv_2603_08220
