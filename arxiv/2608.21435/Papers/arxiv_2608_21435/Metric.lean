module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia-Maria Daia, "Complex-Time
   Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian Scattering",
   arXiv:2608.21435 (v1), https://arxiv.org/abs/2608.21435v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Complex-Time Parametrization and Extended 5D Metric (`arXiv:2608.21435v1`)

This module formalizes Sections 2, 3, and 4.1–4.3 of Iulia-Maria Daia,
*Complex-Time Parametrization of Evanescent Tunneling and Transmission Delay in non-Hermitian
Scattering* (`arXiv:2608.21435v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `complexTime`, `complexTime_polar`, `complexTime_norm`, `fourthQuadrant_time_nonneg`,
  `fourthQuadrant_kappa_nonpos`: complex-time coordinate `τ = t + i κ = |τ| e^{i θ}`,
  modulus identity, and fourth-quadrant sign bounds.
* `minkowskiMetric4`, `minkowskiMetric4_isSymm`, `minkowskiMetric4_mul_self`,
  `minkowskiMetric4_inv`, `minkowskiMetric4_det`, `minkowskiMetric4_nondegenerate`,
  `minkowskiMetric4_interval`, `minkowskiMetric4_null_example`,
  `mtwImaginaryTime_euclidean_contrast`: the standard `(3+1)` Minkowski metric tensor
  `diag(-1, 1, 1, 1)`, its nondegenerate symmetric bilinear form, and the Misner–Thorne–Wheeler
  imaginary-time contrast.
* `uncoupledMetric5`, `uncoupledMetric5_det`, `uncoupledMetric5_nondegenerate`,
  `uncoupledMetric5_interval`, `uncoupledMetric5_interval_im`: the uncoupled 5D diagonal metric
  `diag(-1, 1, 1, 1, 1)` and its vanishing imaginary cross-term.
* `complexTimeInterval`, `complexTimeInterval_eq`, `complexTimeInterval_re`,
  `complexTimeInterval_im`, `complexTimeInterval_im_ne_zero`, `complexTimeInterval_zero_dκ`:
  algebraic expansion of `ds^2 = -c^2 (dt + i dκ)^2 + dx^2 + dy^2 + dz^2` into real and
  imaginary components, plus reduction to the 4D interval when `dκ = 0`.
* `extendedMetric5`, `extendedMetric5_isSymm`, `extendedMetric5_time_aux_nonperpendicular`,
  `extendedMetric5_submatrix_castSucc`, `extendedMetric5_interval`,
  `extendedMetric5_offDiag_unique`, `extendedMetric5_unique_of_interval`: the coupled `5 × 5`
  complex-time metric tensor with `g_{04} = g_{40} = -i`, non-perpendicularity of the time and
  auxiliary axes, `(3+1)` restriction, and uniqueness.
* `extendedTimeBlock`, `extendedTimeBlock_det`, `extendedTimeBlock_adjugate`, `extendedMetric5_det`,
  `not_extendedMetric5_nondegenerate`, `not_isUnit_extendedMetric5`, `extendedMetric5_rank`,
  `extendedTimeBlock_mulVec_eq_zero_iff`, `extendedMetric5_mulVec_eq_zero_iff`,
  `extendedMetric5_ker_mem`, `extendedMetric5_ker_eq_span`, `extendedMetric5_ker_real_trivial`:
  strict degeneracy (`det = 0`), non-vanishing adjugate, rank `4`, and nullspace `v₀ + i v₄ = 0`.
* `extendedTimeBlock_conjTranspose_mul_self`, `extendedTimeBlock_gram_charpoly`,
  `extendedTimeBlock_eigenvalues₀`, `extendedTimeBlock_singularValues`:
  singular values `σ₁ = 2` and `σ₂ = 0` of the `2 × 2` complex-time metric block, together with
  `extendedTimeBlock_gram_sub_two_det_ne_zero` verifying the characteristic-equation slip noted
  in `README.md#formalization-notes`.

## Source correspondence

* Section 2 (`\label{Sec:twotime}`, Eqs. `\eqref{tau-eq}`, `\eqref{real_imaginary_part}`,
  `\eqref{polar_form}`): `complexTime` through `fourthQuadrant_kappa_neg`.
* Section 3:
  `minkowskiMetric4` through `mtwImaginaryTime_euclidean_contrast`, plus
  `complexTimeInterval_zero_dκ` and `extendedMetric5_submatrix_castSucc`.
* Section 4.1 (`\label{Sec:extendedmetric}`, Eq. `\eqref{uncoupled}`): `uncoupledMetric5`
  through `uncoupledMetric5_interval_im`.
* Section 4.2 (`\label{Sec:invariant}`, Methods 1–2, Eqs. `\eqref{method1}`, `\eqref{real_ds}`,
  `\eqref{imag_ds}`, `\eqref{method2}`, `\eqref{coupled}`): `complexTimeInterval` through
  `extendedMetric5_unique_of_interval`.
* Section 4.3 (`\label{Sec:properties}`, Eq. `\eqref{SVD}`):
  `extendedMetric5_time_aux_nonperpendicular` and `extendedTimeBlock` through
  `extendedTimeBlock_gram_sub_two_det_ne_zero`.

## Formalization Notes

* Eq. `\eqref{SVD}` area writes `det(g* g - σ I) = 0` instead of `det(g* g - σ^2 I) = 0`; see
  `extendedTimeBlock_gram_sub_two_det_ne_zero` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_21435

open Complex Matrix LinearMap

/-! ### Complex-Time Coordinate and Polar Decomposition -/

/-- Complex-time parameter `τ = t + i κ` formed from real thermodynamical time `t` and
auxiliary evanescence coordinate `κ`. -/
def complexTime (t κ : ℝ) : ℂ := ⟨t, κ⟩

theorem complexTime_def (t κ : ℝ) : complexTime t κ = ⟨t, κ⟩ := by rfl

@[simp]
theorem complexTime_re (t κ : ℝ) : (complexTime t κ).re = t := by rfl

@[simp]
theorem complexTime_im (t κ : ℝ) : (complexTime t κ).im = κ := by rfl

theorem complexTime_eq_add_mul_I (t κ : ℝ) :
    complexTime t κ = (t : ℂ) + (κ : ℂ) * I := by
  apply Complex.ext <;> simp

/-- Squared modulus `‖τ‖^2 = t^2 + κ^2` of the complex-time parameter. -/
theorem complexTime_norm_sq (t κ : ℝ) :
    ‖complexTime t κ‖ ^ 2 = t ^ 2 + κ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- Modulus `|τ| = √(t^2 + κ^2)` of the complex-time parameter. -/
theorem complexTime_norm (t κ : ℝ) :
    ‖complexTime t κ‖ = Real.sqrt (t ^ 2 + κ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), complexTime_norm_sq]

/-- Polar form `τ = |τ| e^{i θ} = |τ| (cos θ + i sin θ)` of the complex-time parameter. -/
theorem complexTime_polar (r θ : ℝ) :
    complexTime (r * Real.cos θ) (r * Real.sin θ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
  rw [complexTime_eq_add_mul_I, Complex.exp_mul_I]
  push_cast
  ring

/-- For nonnegative radius `r ≥ 0`, the polar form has modulus `r`. -/
theorem complexTime_polar_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖complexTime (r * Real.cos θ) (r * Real.sin θ)‖ = r := by
  rw [complexTime_polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- In the fourth quadrant `-π / 2 ≤ θ ≤ 0` with `r ≥ 0`, real thermodynamical time `t = r cos θ`
is nonnegative. -/
theorem fourthQuadrant_time_nonneg {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) 0) :
    0 ≤ r * Real.cos θ :=
  mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by positivity)⟩)

/-- In the fourth quadrant `-π / 2 ≤ θ ≤ 0` with `r ≥ 0`, the auxiliary coordinate `κ = r sin θ`
is nonpositive. -/
theorem fourthQuadrant_kappa_nonpos {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) 0) :
    r * Real.sin θ ≤ 0 := by
  have hsin : Real.sin θ ≤ 0 := by
    rw [← neg_nonneg, ← Real.sin_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
      (by linarith [hθ.1, Real.pi_pos])
  exact mul_nonpos_of_nonneg_of_nonpos hr hsin

/-- Strictly inside the fourth quadrant `-π / 2 < θ < 0` with `r > 0`, real thermodynamical
time `t = r cos θ` is strictly positive. -/
theorem fourthQuadrant_time_pos {r θ : ℝ} (hr : 0 < r)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) :
    0 < r * Real.cos θ :=
  mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨hθ₁, hθ₂.trans (by positivity)⟩)

/-- Strictly inside the fourth quadrant `-π / 2 < θ < 0` with `r > 0`, the auxiliary coordinate
`κ = r sin θ` is strictly negative. -/
theorem fourthQuadrant_kappa_neg {r θ : ℝ} (hr : 0 < r)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < 0) :
    r * Real.sin θ < 0 := by
  have hsin : Real.sin θ < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  exact mul_neg_of_pos_of_neg hr hsin

/-! ### Standard (3+1) Minkowski Metric Tensor -/

/-- Standard `(3+1)` Minkowski metric tensor `diag(-1, 1, 1, 1)` in mostly-plus signature. -/
def minkowskiMetric4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]

theorem minkowskiMetric4_def :
    minkowskiMetric4 = Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] := by rfl

@[simp]
theorem minkowskiMetric4_apply (i j : Fin 4) :
    minkowskiMetric4 i j = Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] i j := by rfl

/-- The standard 4D Minkowski bilinear form is symmetric. -/
theorem minkowskiMetric4_isSymm : (Matrix.toBilin' minkowskiMetric4).IsSymm := by
  rw [BilinForm.isSymm_iff_flip]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The contravariant 4D Minkowski metric coincides with the covariant form (`g * g = 1`). -/
theorem minkowskiMetric4_mul_self : minkowskiMetric4 * minkowskiMetric4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The inverse (contravariant) 4D Minkowski metric equals the covariant metric (`g⁻¹ = g`). -/
theorem minkowskiMetric4_inv : minkowskiMetric4⁻¹ = minkowskiMetric4 :=
  Matrix.inv_eq_right_inv minkowskiMetric4_mul_self

/-- Determinant of the standard 4D Minkowski metric (`det g = -1`). -/
@[simp]
theorem minkowskiMetric4_det : minkowskiMetric4.det = -1 := by
  simp [minkowskiMetric4, Fin.prod_univ_four]

/-- The standard 4D Minkowski metric is nondegenerate. -/
theorem minkowskiMetric4_nondegenerate : (Matrix.toBilin' minkowskiMetric4).Nondegenerate :=
  BilinForm.nondegenerate_toBilin'_of_det_ne_zero' minkowskiMetric4 (by simp)

/-- Standard 4D Minkowski line element `ds^2 = -c^2 dt^2 + dx^2 + dy^2 + dz^2`. -/
theorem minkowskiMetric4_interval (c dt dx dy dz : ℝ) :
    Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] =
      -(c ^ 2 * dt ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 := by
  simp [Matrix.toBilin'_apply, Fin.sum_univ_four]
  ring

/-- Standard 4D Minkowski spacetime admits nonzero real null vectors, unlike 4D Euclidean space
where vanishing squared norm implies the zero vector. -/
theorem minkowskiMetric4_null_example :
    Matrix.toBilin' minkowskiMetric4 ![1, 1, 0, 0] ![1, 1, 0, 0] = 0 ∧
      (![1, 1, 0, 0] : Fin 4 → ℝ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have h := minkowskiMetric4_interval 1 1 1 0 0
    simpa using h
  · intro h0
    have h1 : (![1, 1, 0, 0] : Fin 4 → ℝ) 0 = 0 := congrFun h0 0
    norm_num at h1

/-- Under the Misner–Thorne–Wheeler imaginary-time substitution `x⁴ = i c dt`, a formal Euclidean
sum of squares reproduces the Minkowski interval while concealing the `(-, +, +, +)` signature,
whereas on `ℝ⁴` a vanishing Euclidean sum of squares forces every coordinate to vanish. -/
theorem mtwImaginaryTime_euclidean_contrast (c dt dx dy dz : ℝ) :
    ((dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 + (dz : ℂ) ^ 2 + (I * (c : ℂ) * (dt : ℂ)) ^ 2 =
      (Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] : ℂ)) ∧
    (∀ v : Fin 4 → ℝ, (∑ i, v i ^ 2 = 0) ↔ v = 0) := by
  refine ⟨?_, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩⟩
  · rw [minkowskiMetric4_interval]
    push_cast
    calc
      (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 + (dz : ℂ) ^ 2 + (I * (c : ℂ) * (dt : ℂ)) ^ 2
        = (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 + (dz : ℂ) ^ 2 + I ^ 2 * (c : ℂ) ^ 2 * (dt : ℂ) ^ 2 := by
            ring
      _ = -((c : ℂ) ^ 2 * (dt : ℂ) ^ 2) + (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 + (dz : ℂ) ^ 2 := by
            rw [I_sq]; ring
  · have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hv
    have h0 : v 0 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h1 : v 1 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    ext i
    fin_cases i <;> assumption

/-! ### Uncoupled and Coupled 5D Extended Metric Tensors -/

/-- Uncoupled 5D diagonal metric tensor `diag(-1, 1, 1, 1, 1)`. -/
def uncoupledMetric5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![(-1 : ℂ), 1, 1, 1, 1]

theorem uncoupledMetric5_def :
    uncoupledMetric5 = Matrix.diagonal ![(-1 : ℂ), 1, 1, 1, 1] := by rfl

@[simp]
theorem uncoupledMetric5_apply (i j : Fin 5) :
    uncoupledMetric5 i j = Matrix.diagonal ![(-1 : ℂ), 1, 1, 1, 1] i j := by rfl

/-- Determinant of the uncoupled 5D diagonal metric (`det = -1`). -/
@[simp]
theorem uncoupledMetric5_det : uncoupledMetric5.det = -1 := by
  simp [uncoupledMetric5, Fin.prod_univ_five]

/-- The uncoupled 5D diagonal metric is nondegenerate. -/
theorem uncoupledMetric5_nondegenerate : (Matrix.toBilin' uncoupledMetric5).Nondegenerate :=
  BilinForm.nondegenerate_toBilin'_of_det_ne_zero' uncoupledMetric5 (by simp)

/-- Line element of the uncoupled 5D metric has vanishing imaginary cross-term. -/
theorem uncoupledMetric5_interval (c dt dx dy dz dκ : ℝ) :
    Matrix.toBilin' uncoupledMetric5
        ![(c * dt : ℂ), dx, dy, dz, c * dκ] ![(c * dt : ℂ), dx, dy, dz, c * dκ] =
      ((-(c ^ 2 * dt ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 + c ^ 2 * dκ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.toBilin'_apply, Fin.sum_univ_five]
  ring

/-- The imaginary part of the uncoupled 5D line element vanishes identically. -/
@[simp]
theorem uncoupledMetric5_interval_im (c dt dx dy dz dκ : ℝ) :
    (Matrix.toBilin' uncoupledMetric5
        ![(c * dt : ℂ), dx, dy, dz, c * dκ] ![(c * dt : ℂ), dx, dy, dz, c * dκ]).im = 0 := by
  rw [uncoupledMetric5_interval]
  exact Complex.ofReal_im _

/-- Complexified Minkowski invariant interval `ds^2 = -c^2 (dt + i dκ)^2 + dx^2 + dy^2 + dz^2`. -/
def complexTimeInterval (c dt dx dy dz dκ : ℝ) : ℂ :=
  -((c : ℂ) ^ 2) * ((dt : ℂ) + (dκ : ℂ) * I) ^ 2 +
    (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 + (dz : ℂ) ^ 2

theorem complexTimeInterval_def (c dt dx dy dz dκ : ℝ) :
    complexTimeInterval c dt dx dy dz dκ =
      -((c : ℂ) ^ 2) * ((dt : ℂ) + (dκ : ℂ) * I) ^ 2 +
        (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 + (dz : ℂ) ^ 2 := by rfl

/-- Algebraic expansion of the complexified invariant interval into real and imaginary parts. -/
theorem complexTimeInterval_eq (c dt dx dy dz dκ : ℝ) :
    complexTimeInterval c dt dx dy dz dκ =
      ((-(c ^ 2 * dt ^ 2) + c ^ 2 * dκ ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) +
        ((-2 * c ^ 2 * dt * dκ : ℝ) : ℂ) * I := by
  rw [complexTimeInterval_def]
  have hsq : ((dt : ℂ) + (dκ : ℂ) * I) ^ 2 =
      (dt : ℂ) ^ 2 - (dκ : ℂ) ^ 2 + 2 * (dt : ℂ) * (dκ : ℂ) * I := by
    calc
      ((dt : ℂ) + (dκ : ℂ) * I) ^ 2
        = (dt : ℂ) ^ 2 + (dκ : ℂ) ^ 2 * I ^ 2 + 2 * (dt : ℂ) * (dκ : ℂ) * I := by ring
      _ = (dt : ℂ) ^ 2 - (dκ : ℂ) ^ 2 + 2 * (dt : ℂ) * (dκ : ℂ) * I := by rw [I_sq]; ring
  rw [hsq]
  push_cast
  ring

/-- Real part `Re(ds^2) = -c^2 dt^2 + c^2 dκ^2 + dx^2 + dy^2 + dz^2` of the extended interval. -/
@[simp]
theorem complexTimeInterval_re (c dt dx dy dz dκ : ℝ) :
    (complexTimeInterval c dt dx dy dz dκ).re =
      -(c ^ 2 * dt ^ 2) + c ^ 2 * dκ ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2 := by
  rw [complexTimeInterval_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

/-- Imaginary coupling part `Im(ds^2) = -2 c^2 dt dκ` of the extended interval. -/
@[simp]
theorem complexTimeInterval_im (c dt dx dy dz dκ : ℝ) :
    (complexTimeInterval c dt dx dy dz dκ).im = -(2 * c ^ 2 * dt * dκ) := by
  rw [complexTimeInterval_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- Non-vanishing of the imaginary coupling term when `c`, `dt`, and `dκ` are nonzero. -/
theorem complexTimeInterval_im_ne_zero {c dt dκ : ℝ} (hc : c ≠ 0) (hdt : dt ≠ 0) (hdκ : dκ ≠ 0)
    (dx dy dz : ℝ) :
    (complexTimeInterval c dt dx dy dz dκ).im ≠ 0 := by
  rw [complexTimeInterval_im, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)) hdt) hdκ

/-- Setting `dκ = 0` recovers the standard `(3+1)` Minkowski line element. -/
theorem complexTimeInterval_zero_dκ (c dt dx dy dz : ℝ) :
    complexTimeInterval c dt dx dy dz 0 =
      (Matrix.toBilin' minkowskiMetric4 ![c * dt, dx, dy, dz] ![c * dt, dx, dy, dz] : ℂ) := by
  rw [minkowskiMetric4_interval, complexTimeInterval_eq]
  push_cast
  ring

/-- Coupled `5 × 5` extended complex-time metric tensor with `g_{04} = g_{40} = -i`. -/
def extendedMetric5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of ![![-1, 0, 0, 0, -I],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![-I, 0, 0, 0, 1]]

theorem extendedMetric5_def :
    extendedMetric5 =
      Matrix.of ![![-1, 0, 0, 0, -I],
        ![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0],
        ![-I, 0, 0, 0, 1]] := by rfl

@[simp]
theorem extendedMetric5_apply (i j : Fin 5) :
    extendedMetric5 i j =
      ![![-1, 0, 0, 0, -I],
        ![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0],
        ![-I, 0, 0, 0, 1]] i j := by rfl

/-- The coupled 5D metric tensor is symmetric (`gᵀ = g`). -/
@[simp]
theorem extendedMetric5_transpose : extendedMetric5ᵀ = extendedMetric5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The bilinear form induced by `extendedMetric5` is symmetric. -/
theorem extendedMetric5_isSymm : (Matrix.toBilin' extendedMetric5).IsSymm := by
  rw [BilinForm.isSymm_iff_flip]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Dynamic non-perpendicularity of the real-time (`0`) and auxiliary (`4`) coordinate axes under
`extendedMetric5`, in contrast to their orthogonality under `uncoupledMetric5`. -/
theorem extendedMetric5_time_aux_nonperpendicular :
    Matrix.toBilin' extendedMetric5 (Pi.single 0 1) (Pi.single 4 1) = -I ∧
      Matrix.toBilin' uncoupledMetric5 (Pi.single 0 1) (Pi.single 4 1) = 0 := by
  simp [Matrix.toBilin'_apply, Fin.sum_univ_five]

/-- Restricting `extendedMetric5` to the standard spacetime indices `0..3` yields the `(3+1)`
Minkowski metric tensor `diag(-1, 1, 1, 1)`. -/
theorem extendedMetric5_submatrix_castSucc :
    extendedMetric5.submatrix Fin.castSucc Fin.castSucc =
      minkowskiMetric4.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Tensor evaluation of `extendedMetric5` matches the algebraic complexified interval. -/
theorem extendedMetric5_interval (c dt dx dy dz dκ : ℝ) :
    Matrix.toBilin' extendedMetric5
        ![(c * dt : ℂ), dx, dy, dz, c * dκ] ![(c * dt : ℂ), dx, dy, dz, c * dκ] =
      complexTimeInterval c dt dx dy dz dκ := by
  rw [complexTimeInterval_eq]
  simp [Matrix.toBilin'_apply, Fin.sum_univ_five]
  ring

/-- Uniqueness of the off-diagonal metric components `g_{04} = g_{40} = -i`: any symmetric
extension of the diagonal `(-1, 1, 1, 1, 1)` metric reproducing the complexified interval for
nonzero speed `c` must have `g_{04} = g_{40} = -i`. -/
theorem extendedMetric5_offDiag_unique {g₀₄ g₄₀ : ℂ} (hsymm : g₀₄ = g₄₀)
    {c : ℝ} (hc : c ≠ 0)
    (hmatch : ∀ dt dκ : ℝ,
      -(2 : ℂ) * I * (c : ℂ) ^ 2 * (dt : ℂ) * (dκ : ℂ) =
        g₀₄ * ((c : ℂ) * (dt : ℂ)) * ((c : ℂ) * (dκ : ℂ)) +
          g₄₀ * ((c : ℂ) * (dκ : ℂ)) * ((c : ℂ) * (dt : ℂ))) :
    g₀₄ = -I ∧ g₄₀ = -I := by
  have h1 := hmatch 1 1
  simp only [Complex.ofReal_one, mul_one] at h1
  have hc2 : (2 : ℂ) * (c : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc))
  have hg04 : g₀₄ = -I := by
    apply mul_right_cancel₀ hc2
    rw [← hsymm] at h1
    linear_combination -h1
  exact ⟨hg04, hsymm ▸ hg04⟩

/-- Full matrix uniqueness: any symmetric `5 × 5` complex matrix reproducing
`complexTimeInterval` on all coordinate differentials with `c ≠ 0` equals `extendedMetric5`. -/
theorem extendedMetric5_unique_of_interval {G : Matrix (Fin 5) (Fin 5) ℂ}
    (hsymm : Gᵀ = G) {c : ℝ} (hc : c ≠ 0)
    (hmatch : ∀ dt dx dy dz dκ : ℝ,
      Matrix.toBilin' G ![(c * dt : ℂ), dx, dy, dz, c * dκ]
          ![(c * dt : ℂ), dx, dy, dz, c * dκ] =
        complexTimeInterval c dt dx dy dz dκ) :
    G = extendedMetric5 := by
  have hquad : ∀ a : Fin 5 → ℝ,
      (∑ p : Fin 5, ∑ q : Fin 5, (a p : ℂ) * G p q * (a q : ℂ)) =
        (∑ p : Fin 5, ∑ q : Fin 5, (a p : ℂ) * extendedMetric5 p q * (a q : ℂ)) := by
    intro a
    have h := hmatch (a 0 / c) (a 1) (a 2) (a 3) (a 4 / c)
    have hE := extendedMetric5_interval c (a 0 / c) (a 1) (a 2) (a 3) (a 4 / c)
    have hEq := h.trans hE.symm
    have hc0 : (c : ℂ) * ((a 0 / c : ℝ) : ℂ) = (a 0 : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hc]
    have hc4 : (c : ℂ) * ((a 4 / c : ℝ) : ℂ) = (a 4 : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hc]
    rw [hc0, hc4] at hEq
    have hv : ![(a 0 : ℂ), a 1, a 2, a 3, a 4] = fun k ↦ (a k : ℂ) := by
      ext k; fin_cases k <;> simp
    rw [hv] at hEq
    simpa [Matrix.toBilin'_apply, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hEq
  let δ (m n : Fin 5) : ℝ := if m = n then 1 else 0
  have hpol : ∀ (H : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5), Hᵀ = H →
      (∑ p, ∑ q, ((δ p i + δ p j : ℝ) : ℂ) * H p q * ((δ q i + δ q j : ℝ) : ℂ)) -
        (∑ p, ∑ q, (δ p i : ℂ) * H p q * (δ q i : ℂ)) -
        (∑ p, ∑ q, (δ p j : ℂ) * H p q * (δ q j : ℂ)) = 2 * H i j := by
    intro H i j hH
    have hji : H j i = H i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hH i) j
    have hring : ∀ p q : Fin 5,
        ((δ p i + δ p j : ℝ) : ℂ) * H p q * ((δ q i + δ q j : ℝ) : ℂ) =
          (δ p i : ℂ) * H p q * (δ q i : ℂ) + (δ p j : ℂ) * H p q * (δ q j : ℂ) +
            ((δ p i : ℂ) * H p q * (δ q j : ℂ) + (δ p j : ℂ) * H p q * (δ q i : ℂ)) := by
      intro p q; push_cast; ring
    simp_rw [hring, Finset.sum_add_distrib]
    have hij1 : (∑ p, ∑ q, (δ p i : ℂ) * H p q * (δ q j : ℂ)) = H i j := by
      simp [δ, apply_ite Complex.ofReal]
    have hij2 : (∑ p, ∑ q, (δ p j : ℂ) * H p q * (δ q i : ℂ)) = H j i := by
      simp [δ, apply_ite Complex.ofReal]
    rw [hij1, hij2, hji]; ring
  rw [← Matrix.ext_iff]
  intro i j
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [← hpol G i j hsymm, ← hpol extendedMetric5 i j extendedMetric5_transpose,
    hquad (fun k ↦ δ k i + δ k j), hquad (fun k ↦ δ k i), hquad (fun k ↦ δ k j)]

/-! ### Degeneracy, Nullspace, and Singular Values -/

/-- Isolated `2 × 2` complex-time block of the extended metric tensor. -/
def extendedTimeBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-1, -I], ![-I, 1]]

theorem extendedTimeBlock_def :
    extendedTimeBlock = Matrix.of ![![-1, -I], ![-I, 1]] := by rfl

@[simp]
theorem extendedTimeBlock_apply (i j : Fin 2) :
    extendedTimeBlock i j = ![![-1, -I], ![-I, 1]] i j := by rfl

/-- The `2 × 2` complex-time metric block has vanishing determinant. -/
@[simp]
theorem extendedTimeBlock_det : extendedTimeBlock.det = 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- Nullspace of the `2 × 2` complex-time block: `g_{ct} v = 0` iff `v₀ + i v₁ = 0`. -/
theorem extendedTimeBlock_mulVec_eq_zero_iff (v₀ v₁ : ℂ) :
    extendedTimeBlock *ᵥ ![v₀, v₁] = 0 ↔ v₀ + I * v₁ = 0 := by
  constructor
  · intro h
    have h0 : (extendedTimeBlock *ᵥ ![v₀, v₁]) 0 = 0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, extendedTimeBlock_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linear_combination -h0
  · intro h
    ext i
    fin_cases i
    · change (extendedTimeBlock *ᵥ ![v₀, v₁]) 0 = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, extendedTimeBlock_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -h
    · change (extendedTimeBlock *ᵥ ![v₀, v₁]) 1 = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, extendedTimeBlock_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hi : -I * v₀ + 1 * v₁ = (-I) * (v₀ + I * v₁) := by
        calc
          -I * v₀ + 1 * v₁ = -I * v₀ - I ^ 2 * v₁ := by rw [I_sq]; ring
          _ = (-I) * (v₀ + I * v₁) := by ring
      rw [hi, h, mul_zero]

/-- Characterization of the kernel of `extendedMetric5`. -/
theorem extendedMetric5_mulVec_eq_zero_iff (v : Fin 5 → ℂ) :
    extendedMetric5 *ᵥ v = 0 ↔ v 0 + I * v 4 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  constructor
  · intro h
    have h0 : -v 0 + -(I * v 4) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun h 0
    have h1 : v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun h 1
    have h2 : v 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun h 2
    have h3 : v 3 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun h 3
    exact ⟨by linear_combination -h0, h1, h2, h3⟩
  · rintro ⟨h04, h1, h2, h3⟩
    have hv0 : v 0 = -I * v 4 := by linear_combination h04
    ext i
    fin_cases i
    · change (extendedMetric5 *ᵥ v) 0 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv0]
    · change (extendedMetric5 *ᵥ v) 1 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, h1]
    · change (extendedMetric5 *ᵥ v) 2 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, h2]
    · change (extendedMetric5 *ᵥ v) 3 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, h3]
    · change (extendedMetric5 *ᵥ v) 4 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv0, ← mul_assoc]

/-- Explicit nonzero null vector `(1, 0, 0, 0, i)` in the kernel of `extendedMetric5`. -/
theorem extendedMetric5_ker_mem :
    extendedMetric5 *ᵥ ![(1 : ℂ), 0, 0, 0, I] = 0 := by
  rw [extendedMetric5_mulVec_eq_zero_iff]
  simp

/-- Every vector in the kernel of `extendedMetric5` is a scalar multiple of `(1, 0, 0, 0, i)`. -/
theorem extendedMetric5_ker_eq_span (v : Fin 5 → ℂ) :
    extendedMetric5 *ᵥ v = 0 ↔ v = (-I * v 4) • ![(1 : ℂ), 0, 0, 0, I] := by
  rw [extendedMetric5_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨h04, h1, h2, h3⟩
    have hv0 : v 0 = -I * v 4 := by linear_combination h04
    ext i
    fin_cases i
    · simp [hv0]
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · change v 4 = ((-I * v 4) • ![(1 : ℂ), 0, 0, 0, I]) 4
      simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul]
      have hc : (![(1 : ℂ), 0, 0, 0, I] : Fin 5 → ℂ) 4 = I := by simp
      rw [hc]
      calc
        v 4 = -I ^ 2 * v 4 := by rw [I_sq]; ring
        _ = -I * v 4 * I := by ring
  · intro hv
    rw [hv]
    refine ⟨?_, by simp, by simp, by simp⟩
    have hc0 : ((-I * v 4) • ![(1 : ℂ), 0, 0, 0, I]) 0 = -I * v 4 := by simp
    have hc4 : ((-I * v 4) • ![(1 : ℂ), 0, 0, 0, I]) 4 = -I * v 4 * I := by simp
    rw [hc0, hc4]
    calc
      -I * v 4 + I * (-I * v 4 * I) = -I * v 4 * (1 + I ^ 2) := by ring
      _ = 0 := by rw [I_sq]; ring

/-- No nonzero real vector lies in the kernel of `extendedMetric5`. -/
theorem extendedMetric5_ker_real_trivial (v : Fin 5 → ℝ) :
    extendedMetric5 *ᵥ (fun i ↦ (v i : ℂ)) = 0 ↔ v = 0 := by
  rw [extendedMetric5_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨h04, h1, h2, h3⟩
    have hre : v 0 = 0 := by simpa using congrArg Complex.re h04
    have him : v 4 = 0 := by simpa using congrArg Complex.im h04
    ext i
    fin_cases i <;> simp_all
  · intro h
    subst h
    simp

/-- The `5 × 5` extended metric tensor has vanishing determinant (`det g = 0`). -/
@[simp]
theorem extendedMetric5_det : extendedMetric5.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![(1 : ℂ), 0, 0, 0, I], ?_, extendedMetric5_ker_mem⟩
  intro h
  have h0 : (![(1 : ℂ), 0, 0, 0, I] : Fin 5 → ℂ) 0 = 0 := congrFun h 0
  simp at h0

/-- The coupled 5D extended metric bilinear form is strictly degenerate. -/
theorem not_extendedMetric5_nondegenerate :
    ¬ (Matrix.toBilin' extendedMetric5).Nondegenerate := by
  rw [BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
  simp

/-- The coupled 5D extended metric matrix is non-invertible. -/
theorem not_isUnit_extendedMetric5 : ¬ IsUnit extendedMetric5 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp

/-- The adjugate of `extendedTimeBlock` is `[[1, i], [i, -1]] ≠ 0`, confirming that the formal
adjugate inverse formula `(det g)⁻¹ • adj(g)` has a nonzero numerator divided by zero. -/
theorem extendedTimeBlock_adjugate :
    extendedTimeBlock.adjugate = Matrix.of ![![1, I], ![I, -1]] ∧
      extendedTimeBlock.adjugate ≠ 0 := by
  have hadj : extendedTimeBlock.adjugate = Matrix.of ![![1, I], ![I, -1]] := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hadj, fun h0 ↦ ?_⟩
  rw [hadj] at h0
  have h00 : (Matrix.of ![![(1 : ℂ), I], ![I, -1]]) 0 0 = 0 :=
    congrFun (congrFun h0 0) 0
  simp at h00

/-- Rank of `extendedMetric5` equals `4`, confirming that the 5-coordinate metric carries exactly
four linearly independent degrees of freedom. -/
theorem extendedMetric5_rank : extendedMetric5.rank = 4 := by
  rw [Matrix.rank]
  have hnull : Module.finrank ℂ (LinearMap.ker extendedMetric5.mulVecLin) = 1 := by
    have hspan : LinearMap.ker extendedMetric5.mulVecLin =
        Submodule.span ℂ {![(1 : ℂ), 0, 0, 0, I]} := by
      ext v
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, extendedMetric5_ker_eq_span,
        Submodule.mem_span_singleton]
      refine ⟨fun hv ↦ ⟨-I * v 4, hv.symm⟩, fun ⟨a, ha⟩ ↦ ?_⟩
      rw [← ha]
      have ha4 : (a • ![(1 : ℂ), 0, 0, 0, I]) 4 = a * I := by simp
      rw [ha4, show -I * (a * I) = a by calc
        -I * (a * I) = -I ^ 2 * a := by ring
        _ = a := by rw [I_sq]; ring]
    rw [hspan, finrank_span_singleton]
    intro h0
    have h00 : (![(1 : ℂ), 0, 0, 0, I] : Fin 5 → ℂ) 0 = 0 := congrFun h0 0
    simp at h00
  have hrn := LinearMap.finrank_range_add_finrank_ker extendedMetric5.mulVecLin
  have hdom : Module.finrank ℂ (Fin 5 → ℂ) = 5 := by simp
  omega

/-- Gram matrix `g* g` of the `2 × 2` complex-time block equals `[[2, 2i], [-2i, 2]]`. -/
theorem extendedTimeBlock_conjTranspose_mul_self :
    extendedTimeBlockᴴ * extendedTimeBlock = Matrix.of ![![2, 2 * I], ![-2 * I, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Characteristic polynomial `det(g* g - λ I) = λ (λ - 4)` of the `2 × 2` Gram matrix. -/
theorem extendedTimeBlock_gram_charpoly (lam : ℂ) :
    (extendedTimeBlockᴴ * extendedTimeBlock - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      lam * (lam - 4) := by
  rw [extendedTimeBlock_conjTranspose_mul_self, Matrix.det_fin_two]
  have h00 : (Matrix.of ![![2, 2 * I], ![-2 * I, 2]] - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
      2 - lam := by simp
  have h01 : (Matrix.of ![![2, 2 * I], ![-2 * I, 2]] - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
      2 * I := by simp
  have h10 : (Matrix.of ![![2, 2 * I], ![-2 * I, 2]] - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 =
      -2 * I := by simp
  have h11 : (Matrix.of ![![2, 2 * I], ![-2 * I, 2]] - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 =
      2 - lam := by simp
  rw [h00, h01, h10, h11]
  calc
    (2 - lam) * (2 - lam) - 2 * I * (-2 * I)
      = (2 - lam) * (2 - lam) + 4 * I ^ 2 := by ring
    _ = (2 - lam) * (2 - lam) - 4 := by rw [I_sq]; ring
    _ = lam * (lam - 4) := by ring

/-- Ordered eigenvalues of `g* g` for the `2 × 2` complex-time block are `4` and `0`. -/
theorem extendedTimeBlock_eigenvalues₀ :
    let hG := Matrix.isHermitian_conjTranspose_mul_self extendedTimeBlock
    hG.eigenvalues₀ ⟨0, by simp⟩ = 4 ∧ hG.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
  intro hG
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have htrace_eq : ∑ i : Fin 2, hG.eigenvalues i = ∑ j, hG.eigenvalues₀ j :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hprod_eq : ∏ i : Fin 2, hG.eigenvalues i = ∏ j, hG.eigenvalues₀ j :=
    Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hG_eq := extendedTimeBlock_conjTranspose_mul_self
  have htrace_val : (extendedTimeBlockᴴ * extendedTimeBlock).trace = 4 := by
    rw [hG_eq, Matrix.trace_fin_two]
    norm_num
  have hdet_val : (extendedTimeBlockᴴ * extendedTimeBlock).det = 0 := by
    rw [hG_eq, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (2 : ℂ) * 2 - 2 * I * (-2 * I) = 4 + 4 * I ^ 2 := by ring
      _ = 0 := by rw [I_sq]; ring
  set i0 : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩
  set i1 : Fin (Fintype.card (Fin 2)) := ⟨1, by simp⟩
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {i0, i1} := by
    ext j
    rcases j with ⟨j, hj⟩
    simp only [Fintype.card_fin] at hj
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1,
      true_iff]
    omega
  have hne : i0 ≠ i1 := by decide
  have hsum_j : (∑ j, hG.eigenvalues₀ j) = hG.eigenvalues₀ i0 + hG.eigenvalues₀ i1 := by
    rw [huniv, Finset.sum_pair hne]
  have hprod_j : (∏ j, hG.eigenvalues₀ j) = hG.eigenvalues₀ i0 * hG.eigenvalues₀ i1 := by
    rw [huniv, Finset.prod_pair hne]
  have hsum_c : ((hG.eigenvalues₀ i0 + hG.eigenvalues₀ i1 : ℝ) : ℂ) = 4 := by
    push_cast
    rw [← Complex.ofReal_add, ← hsum_j, ← htrace_eq]
    simpa using hG.trace_eq_sum_eigenvalues.symm.trans htrace_val
  have hprod_c : ((hG.eigenvalues₀ i0 * hG.eigenvalues₀ i1 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [← Complex.ofReal_mul, ← hprod_j, ← hprod_eq]
    simpa using hG.det_eq_prod_eigenvalues.symm.trans hdet_val
  have hsum : hG.eigenvalues₀ i0 + hG.eigenvalues₀ i1 = 4 := by exact_mod_cast hsum_c
  have hprod : hG.eigenvalues₀ i0 * hG.eigenvalues₀ i1 = 0 := by exact_mod_cast hprod_c
  have hanti : hG.eigenvalues₀ i1 ≤ hG.eigenvalues₀ i0 :=
    hG.eigenvalues₀_antitone (by decide : i0 ≤ i1)
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exfalso
    linarith
  · exact ⟨by linarith, h1⟩

/-- Singular values `σ₁ = 2` and `σ₂ = 0` (and `0` for all indices `≥ 2`) of the `2 × 2`
complex-time metric block. -/
theorem extendedTimeBlock_singularValues :
    let T := Matrix.toEuclideanLin extendedTimeBlock
    T.singularValues 0 = 2 ∧ T.singularValues 1 = 0 ∧ ∀ i ≥ 2, T.singularValues i = 0 := by
  intro T
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  have hspec := extendedTimeBlock_eigenvalues₀
  set hG := Matrix.isHermitian_conjTranspose_mul_self extendedTimeBlock
  have hsymm := T.isSymmetric_adjoint_comp_self
  have hadj : T.adjoint ∘ₗ T = (extendedTimeBlockᴴ * extendedTimeBlock).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext x i
    simp [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hfinG : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = Fintype.card (Fin 2) :=
    finrank_euclideanSpace
  have heig : hsymm.eigenvalues hfinG = hG.eigenvalues₀ :=
    (hsymm.eigenvalues_eq_eigenvalues_iff hfinG
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG) hfinG).mpr
      (congrArg LinearMap.charpoly hadj)
  have h0 : T.singularValues 0 = 2 := by
    rw [T.singularValues_of_lt hfinG (by simp : 0 < Fintype.card (Fin 2)), heig, hspec.1,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : T.singularValues 1 = 0 := by
    rw [T.singularValues_of_lt hfinG (by simp : 1 < Fintype.card (Fin 2)), heig, hspec.2,
      Real.sqrt_zero]
  refine ⟨h0, h1, fun i hi ↦ T.singularValues_of_finrank_le (hfin.trans_le hi)⟩

/-- Counterexample for the characteristic-equation notation slip (`det(g* g - σ I) = 0` vs
`det(g* g - σ^2 I) = 0`): substituting `σ = 2` into `det(g* g - σ I)` yields `-4 ≠ 0`,
whereas substituting `σ^2 = 4` yields `0`. -/
theorem extendedTimeBlock_gram_sub_two_det_ne_zero :
    (extendedTimeBlockᴴ * extendedTimeBlock - (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        -4 ∧
      (extendedTimeBlockᴴ * extendedTimeBlock -
        ((2 : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  rw [extendedTimeBlock_gram_charpoly 2, extendedTimeBlock_gram_charpoly ((2 : ℂ) ^ 2)]
  norm_num

end Papers.arxiv_2608_21435
