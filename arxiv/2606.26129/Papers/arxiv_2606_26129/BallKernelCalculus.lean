module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Papers.arxiv_2606_26129.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normalized Ball Kernel Calculus and Differential Kernel Algebra

Formalizes Sections 18–19 (`Normalized ball kernel calculus` and `Differential kernel algebra`)
on `B² ⊂ ℂ²`: kernel split, origin overlap, radial divergence and asymptotics, automorphy laws,
boundary limits and Siegel readout compatibility, Schur decoupling, signed two-plane Hessian
blocks, and the radial pole-order scaling tower.

## Main declarations

- `ballInner`, `ballBase`, `ballDiag`, `powerKernel`, `leftNormOverlap`, `leftNormOverlap_split`
- `symNormOverlapOrigin`, `symNormOverlapOrigin_eq`, `logOverlapDiv`, `logOverlapDiv_eq`
- `bergmanLeviForm`, `radialDist`, `integral_two_div_one_sub_sq`, `tendsto_log_cosh_half_sub`
- `leftNormOverlap_int_automorphy`, `leftNormOverlap_automorphy`, `tendsto_ballBase_boundary_siegel`
- `schurOp`, `adjoint_comp_self_apply_mem_ker`, `finrank_range_adjoint_comp_self_eq_one`,
  `ker_orthogonal_eq_range_adjoint`, `schurOp_apply_mem_ker`, `schurOp_isSymmetric`
- `hessianBlock`, `hessianBlock_charpoly`, `exists_mixingAngle_diagonalize`,
  `iteratedDeriv_kernelPotential`
-/

namespace Papers.arxiv_2606_26129

open scoped InnerProductSpace Matrix

public section

private theorem cpow_mul_ofReal_pos (z : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (z * (r : ℂ)) ^ w = z ^ w * (r : ℂ) ^ w := by
  by_cases hz : z = 0
  · subst hz; by_cases hw : w = 0 <;> simp [hw, Complex.zero_cpow]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hr_ne), Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hr_ne, mul_comm z (r : ℂ), Complex.log_ofReal_mul hr hz,
    Complex.ofReal_log hr.le, add_mul, Complex.exp_add, mul_comm]

private theorem mul_star_self_eq_normSq (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star a = starRingEnd ℂ a from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section BallKernelSplit

/-- Euclidean Hermitian pairing `⟨z, w⟩ = z₀ w₀* + z₁ w₁*` on `ℂ²`. -/
noncomputable def ballInner (z w : EuclideanSpace ℂ (Fin 2)) : ℂ := ⟪w, z⟫_ℂ
theorem ballInner_def (z w : EuclideanSpace ℂ (Fin 2)) : ballInner z w = ⟪w, z⟫_ℂ := by rfl
theorem ballInner_eq_coords (z w : EuclideanSpace ℂ (Fin 2)) :
    ballInner z w = z 0 * star (w 0) + z 1 * star (w 1) := by
  rw [ballInner_def, PiLp.inner_apply, Fin.sum_univ_two]; simp
@[simp] theorem ballInner_zero_left (w : EuclideanSpace ℂ (Fin 2)) :
    ballInner 0 w = 0 := by simp [ballInner_def]
@[simp] theorem ballInner_zero_right (z : EuclideanSpace ℂ (Fin 2)) :
    ballInner z 0 = 0 := by simp [ballInner_def]
theorem ballInner_self (z : EuclideanSpace ℂ (Fin 2)) :
    ballInner z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [ballInner_def, inner_self_eq_norm_sq_to_K]; simp
theorem ballInner_conj (z w : EuclideanSpace ℂ (Fin 2)) :
    star (ballInner z w) = ballInner w z := by
  rw [ballInner_def, ballInner_def]; exact inner_conj_symm z w
theorem norm_ballInner_le (z w : EuclideanSpace ℂ (Fin 2)) :
    ‖ballInner z w‖ ≤ ‖z‖ * ‖w‖ := by
  rw [ballInner_def, mul_comm]; exact norm_inner_le_norm w z

/-- Ball pair base `B(z, w) = 1 - ⟨z, w⟩`. -/
noncomputable def ballBase (z w : EuclideanSpace ℂ (Fin 2)) : ℂ := 1 - ballInner z w
theorem ballBase_def (z w : EuclideanSpace ℂ (Fin 2)) :
    ballBase z w = 1 - ballInner z w := by rfl
@[simp] theorem ballBase_zero_left (w : EuclideanSpace ℂ (Fin 2)) :
    ballBase 0 w = 1 := by simp [ballBase_def]
@[simp] theorem ballBase_zero_right (z : EuclideanSpace ℂ (Fin 2)) :
    ballBase z 0 = 1 := by simp [ballBase_def]
theorem ballBase_conj (z w : EuclideanSpace ℂ (Fin 2)) :
    star (ballBase z w) = ballBase w z := by simp [ballBase_def, ballInner_conj]

/-- Ball diagonal `D(z) = 1 - ‖z‖²`. -/
noncomputable def ballDiag (z : EuclideanSpace ℂ (Fin 2)) : ℝ := 1 - ‖z‖ ^ 2
theorem ballDiag_def (z : EuclideanSpace ℂ (Fin 2)) : ballDiag z = 1 - ‖z‖ ^ 2 := by rfl
@[simp] theorem ballDiag_zero : ballDiag 0 = 1 := by simp [ballDiag_def]
theorem ballBase_self (z : EuclideanSpace ℂ (Fin 2)) : ballBase z z = (ballDiag z : ℂ) := by
  simp [ballBase_def, ballDiag_def, ballInner_self]

/-- Power-law kernel `K_γ(z, w) = (1 - ⟨z, w⟩)^(-γ)` on `ℂ²`. -/
noncomputable def powerKernel (γ : ℝ) (z w : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (ballBase z w) ^ (-(γ : ℂ))
theorem powerKernel_def (γ : ℝ) (z w : EuclideanSpace ℂ (Fin 2)) :
    powerKernel γ z w = (ballBase z w) ^ (-(γ : ℂ)) := by rfl
@[simp] theorem powerKernel_zero_left (γ : ℝ) (w : EuclideanSpace ℂ (Fin 2)) :
    powerKernel γ 0 w = 1 := by simp [powerKernel_def]
@[simp] theorem powerKernel_zero_right (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    powerKernel γ z 0 = 1 := by simp [powerKernel_def]

/-- Left-normalized kernel overlap `Ω_γ(z, w) = K_γ(z, w) / K_γ(z, z)`. -/
noncomputable def leftNormOverlap (γ : ℝ) (z w : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  powerKernel γ z w / powerKernel γ z z
theorem leftNormOverlap_def (γ : ℝ) (z w : EuclideanSpace ℂ (Fin 2)) :
    leftNormOverlap γ z w = powerKernel γ z w / powerKernel γ z z := by rfl
/-- Left-normalized base ratio `A_L(z, w) = B(z, w) / D(z)`. -/
noncomputable def leftBaseRatio (z w : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ballBase z w / (ballDiag z : ℂ)
theorem leftBaseRatio_def (z w : EuclideanSpace ℂ (Fin 2)) :
    leftBaseRatio z w = ballBase z w / (ballDiag z : ℂ) := by rfl
/-- Pair base modulus `M(z, w) = ‖B(z, w)‖`. -/
noncomputable def ballModulus (z w : EuclideanSpace ℂ (Fin 2)) : ℝ := ‖ballBase z w‖
theorem ballModulus_def (z w : EuclideanSpace ℂ (Fin 2)) :
    ballModulus z w = ‖ballBase z w‖ := by rfl
/-- Left-normalized contrast factor `R_L(z, w) = ‖B(z, w)‖ / D(z)`. -/
noncomputable def ballContrast (z w : EuclideanSpace ℂ (Fin 2)) : ℝ := ballModulus z w / ballDiag z
theorem ballContrast_def (z w : EuclideanSpace ℂ (Fin 2)) :
    ballContrast z w = ‖ballBase z w‖ / ballDiag z := by rfl
/-- Phase factor `U(z, w) = B(z, w) / ‖B(z, w)‖`. -/
noncomputable def ballPhase (z w : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ballBase z w / (ballModulus z w : ℂ)
theorem ballPhase_def (z w : EuclideanSpace ℂ (Fin 2)) :
    ballPhase z w = ballBase z w / (‖ballBase z w‖ : ℂ) := by rfl

theorem ballBase_ne_zero_of_mem_ball {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) : ballBase z w ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz hw
  have h : ‖ballInner z w‖ < 1 :=
    (norm_ballInner_le z w).trans_lt (by nlinarith [norm_nonneg z, norm_nonneg w])
  intro h0; rw [ballBase_def, sub_eq_zero] at h0; rw [← h0, norm_one] at h; exact lt_irrefl 1 h
theorem ballDiag_pos_of_mem_ball {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : 0 < ballDiag z := by
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [ballDiag_def]; nlinarith [norm_nonneg z]
theorem ballDiag_ne_zero_of_mem_ball {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : ballDiag z ≠ 0 := (ballDiag_pos_of_mem_ball hz).ne'
theorem norm_ballPhase_of_mem_ball {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) : ‖ballPhase z w‖ = 1 := by
  rw [ballPhase_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (ballBase_ne_zero_of_mem_ball hz hw))]
theorem ballContrast_pos_of_mem_ball {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) : 0 < ballContrast z w :=
  div_pos (norm_pos_iff.mpr (ballBase_ne_zero_of_mem_ball hz hw)) (ballDiag_pos_of_mem_ball hz)
theorem leftNormOverlap_eq_leftBaseRatio_cpow (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : leftNormOverlap γ z w = (leftBaseRatio z w) ^ (-(γ : ℂ)) := by
  have hDz := ballDiag_pos_of_mem_ball hz
  have hDz_ne : (ballDiag z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDz.ne'
  rw [leftNormOverlap_def, powerKernel_def, powerKernel_def, ballBase_self,
    show ballBase z w = leftBaseRatio z w * (ballDiag z : ℂ) by
      rw [leftBaseRatio_def, div_mul_cancel₀ _ hDz_ne], cpow_mul_ofReal_pos _ hDz _]
  exact mul_div_cancel_right₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hDz_ne))
theorem leftNormOverlap_split (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) : leftNormOverlap γ z w =
      (ballPhase z w) ^ (-(γ : ℂ)) * ((ballContrast z w : ℂ)) ^ (-(γ : ℂ)) := by
  have hDz_ne := Complex.ofReal_ne_zero.mpr (ballDiag_ne_zero_of_mem_ball hz)
  have hM_ne : (‖ballBase z w‖ : ℂ) ≠ 0 := by simpa using ballBase_ne_zero_of_mem_ball hz hw
  rw [leftNormOverlap_eq_leftBaseRatio_cpow γ hz,
    show leftBaseRatio z w = ballPhase z w * (ballContrast z w : ℂ) by
      rw [leftBaseRatio_def, ballPhase_def, ballContrast_def, Complex.ofReal_div]; field_simp]
  exact cpow_mul_ofReal_pos _ (ballContrast_pos_of_mem_ball hz hw) _

end BallKernelSplit

section OriginOverlap

/-- Symmetric normalized kernel overlap with the origin `Φ_γ(z, 0)` on `B²`. -/
noncomputable def symNormOverlapOrigin (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  1 / Real.sqrt ((ballDiag z) ^ (-γ))
theorem symNormOverlapOrigin_def (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    symNormOverlapOrigin γ z = 1 / Real.sqrt ((ballDiag z) ^ (-γ)) := by rfl
/-- Complex symmetric normalized kernel overlap `K_γ(z, 0) / (K_γ(z, z) K_γ(0, 0))^(1/2)`. -/
noncomputable def symNormOverlapOriginC (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  powerKernel γ z 0 / (powerKernel γ z z * powerKernel γ 0 0) ^ (1 / 2 : ℂ)
theorem symNormOverlapOriginC_def (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    symNormOverlapOriginC γ z =
      powerKernel γ z 0 / (powerKernel γ z z * powerKernel γ 0 0) ^ (1 / 2 : ℂ) := by rfl
/-- Logarithmic overlap divergence `E_γ(z) = -log |Φ_γ(z, 0)|`. -/
noncomputable def logOverlapDiv (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  -Real.log |symNormOverlapOrigin γ z|
theorem logOverlapDiv_def (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    logOverlapDiv γ z = -Real.log |symNormOverlapOrigin γ z| := by rfl
/-- Complex norm form of the logarithmic overlap divergence `-log ‖Φ_γ(z, 0)‖`. -/
noncomputable def logOverlapDivC (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  -Real.log ‖symNormOverlapOriginC γ z‖
theorem logOverlapDivC_def (γ : ℝ) (z : EuclideanSpace ℂ (Fin 2)) :
    logOverlapDivC γ z = -Real.log ‖symNormOverlapOriginC γ z‖ := by rfl
theorem symNormOverlapOrigin_eq (γ : ℝ) {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : symNormOverlapOrigin γ z = (1 - ‖z‖ ^ 2) ^ (γ / 2) := by
  have hDz := ballDiag_pos_of_mem_ball hz
  rw [symNormOverlapOrigin_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hDz.le, one_div,
    ← Real.rpow_neg hDz.le, ballDiag_def]; ring_nf
theorem symNormOverlapOriginC_eq_ofReal (γ : ℝ) {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : symNormOverlapOriginC γ z = (symNormOverlapOrigin γ z : ℂ) := by
  have hDz := ballDiag_pos_of_mem_ball hz
  rw [symNormOverlapOriginC_def, powerKernel_zero_right, powerKernel_zero_left, mul_one,
    powerKernel_def, ballBase_self, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hDz.le,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (Real.rpow_nonneg hDz.le _), symNormOverlapOrigin_def,
    Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_one]
theorem symNormOverlapOriginC_eq (γ : ℝ) {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) :
    symNormOverlapOriginC γ z = (((1 - ‖z‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ) := by
  rw [symNormOverlapOriginC_eq_ofReal γ hz, symNormOverlapOrigin_eq γ hz]
theorem logOverlapDiv_eq (γ : ℝ) {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    logOverlapDiv γ z = -(γ / 2) * Real.log (1 - ‖z‖ ^ 2) := by
  have hDz : 0 < 1 - ‖z‖ ^ 2 := by simpa [ballDiag_def] using ballDiag_pos_of_mem_ball hz
  rw [logOverlapDiv_def, symNormOverlapOrigin_eq γ hz,
    abs_of_pos (Real.rpow_pos_of_pos hDz _), Real.log_rpow hDz]; ring
theorem logOverlapDivC_eq (γ : ℝ) {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    logOverlapDivC γ z = -(γ / 2) * Real.log (1 - ‖z‖ ^ 2) := by
  rw [logOverlapDivC_def, symNormOverlapOriginC_eq_ofReal γ hz, Complex.norm_real,
    Real.norm_eq_abs, ← logOverlapDiv_def, logOverlapDiv_eq γ hz]
theorem bergmanOverlapOrigin_eq {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    symNormOverlapOrigin 3 z = (1 - ‖z‖ ^ 2) ^ (3 / 2 : ℝ) := symNormOverlapOrigin_eq 3 hz
theorem bergmanLogOverlapDiv_eq {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    logOverlapDiv 3 z = -(3 / 2 : ℝ) * Real.log (1 - ‖z‖ ^ 2) := logOverlapDiv_eq 3 hz
theorem bergmanOverlap_const_cancel {c : ℝ} (hc : 0 < c) {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : ((c : ℂ) * powerKernel 3 z 0) /
      (((c : ℂ) * powerKernel 3 z z) * ((c : ℂ) * powerKernel 3 0 0)) ^ (1 / 2 : ℂ) =
      symNormOverlapOriginC 3 z := by
  have hDz := ballDiag_pos_of_mem_ball hz
  have hKzz : powerKernel 3 z z = (((ballDiag z) ^ (-(3 : ℝ)) : ℝ) : ℂ) := by
    rw [powerKernel_def, ballBase_self, ← Complex.ofReal_neg, Complex.ofReal_cpow hDz.le]
  have hden : ((c : ℂ) * (((ballDiag z) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (c : ℂ)) ^ (1 / 2 : ℂ) =
      (c : ℂ) * ((Real.sqrt ((ballDiag z) ^ (-(3 : ℝ))) : ℝ) : ℂ) := by
    rw [show (c : ℂ) * (((ballDiag z) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (c : ℂ) =
        ((c ^ 2 * (ballDiag z) ^ (-(3 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Complex.ofReal_mul]
  rw [powerKernel_zero_right, powerKernel_zero_right, mul_one, hKzz, hden, div_mul_eq_div_div,
    div_self (Complex.ofReal_ne_zero.mpr hc.ne'), ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← symNormOverlapOrigin_def 3 z, symNormOverlapOriginC_eq_ofReal 3 hz]

end OriginOverlap

section RadialDivergence

/-- Radial Kähler potential `φ(ρ) = -log(1 - ρ²)`. -/
noncomputable def radialPotential (ρ : ℝ) : ℝ := -Real.log (1 - ρ ^ 2)
theorem radialPotential_def (ρ : ℝ) : radialPotential ρ = -Real.log (1 - ρ ^ 2) := by rfl
/-- Ball Kähler potential `φ(z) = -log(1 - ‖z‖²)`. -/
noncomputable def ballPotential (z : EuclideanSpace ℂ (Fin 2)) : ℝ := -Real.log (1 - ‖z‖ ^ 2)
theorem ballPotential_def (z : EuclideanSpace ℂ (Fin 2)) :
    ballPotential z = -Real.log (1 - ‖z‖ ^ 2) := by rfl
/-- Complex Bergman Levi form `(∂∂̄ φ)(z)(v, v) = ‖v‖²/(1 - ‖z‖²) + |⟨v, z⟩|²/(1 - ‖z‖²)²`. -/
noncomputable def bergmanLeviForm (z v : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖v‖ ^ 2 / (1 - ‖z‖ ^ 2) + ‖ballInner v z‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2
theorem bergmanLeviForm_def (z v : EuclideanSpace ℂ (Fin 2)) : bergmanLeviForm z v =
    ‖v‖ ^ 2 / (1 - ‖z‖ ^ 2) + ‖ballInner v z‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by rfl
/-- Exact radial distance `r(ρ) = log((1 + ρ)/(1 - ρ))` for the normalized Bergman metric. -/
noncomputable def radialDist (ρ : ℝ) : ℝ := Real.log ((1 + ρ) / (1 - ρ))
theorem radialDist_def (ρ : ℝ) : radialDist ρ = Real.log ((1 + ρ) / (1 - ρ)) := by rfl
theorem hasDerivAt_radialPotential {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    HasDerivAt radialPotential (2 * ρ / (1 - ρ ^ 2)) ρ := by
  have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * ρ)) ρ := by
    simpa using ((hasDerivAt_id ρ).pow 2).const_sub 1
  convert (hsub.log (by linarith)).neg using 1 <;> [ext t; simp [neg_div]]; rfl
private theorem norm_add_smul_real_sq (z v : EuclideanSpace ℂ (Fin 2)) (t : ℝ) :
    ‖z + (t : ℂ) • v‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * (ballInner v z).re + t ^ 2 * ‖v‖ ^ 2 := by
  rw [← Complex.ofReal_re (‖z + (t : ℂ) • v‖ ^ 2), ← ballInner_self]
  have hexp : ballInner (z + (t : ℂ) • v) (z + (t : ℂ) • v) = ballInner z z +
      (t : ℂ) * (ballInner v z + ballInner z v) + ((t ^ 2 : ℝ) : ℂ) * ballInner v v := by
    rw [ballInner_def, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_left]
    simp only [Complex.conj_ofReal, ballInner_def, Complex.ofReal_pow]; ring
  have hconj : (ballInner v z + ballInner z v).re = 2 * (ballInner v z).re := by
    rw [Complex.add_re, ← ballInner_conj v z, Complex.star_def, Complex.conj_re]; ring
  rw [hexp, ballInner_self, ballInner_self]; simp only [Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, hconj]; ring
private theorem hasDerivAt_one_sub_norm_sq (z v : EuclideanSpace ℂ (Fin 2)) :
    HasDerivAt (fun t : ℝ => 1 - ‖z + (t : ℂ) • v‖ ^ 2) (-(2 * (ballInner v z).re)) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (ballInner v z).re).const_add
    (‖z‖ ^ 2)
  convert ((h1.add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2))).const_sub 1) using 1
  · ext t; dsimp [Pi.add_apply]; change 1 - ‖z + (t : ℂ) • v‖ ^ 2 = _; rw [norm_add_smul_real_sq]
  · simp
theorem hasDerivAt_directional_ballPotential {z v : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : HasDerivAt (fun t : ℝ => ballPotential (z + (t : ℂ) • v))
      (2 * (ballInner v z).re / (1 - ‖z‖ ^ 2)) 0 := by
  have hDz : 0 < 1 - ‖z‖ ^ 2 := by simpa [ballDiag_def] using ballDiag_pos_of_mem_ball hz
  convert ((hasDerivAt_one_sub_norm_sq z v).log (by simpa using hDz.ne')).neg using 1
  · ext t; simp [ballPotential_def]
  · simp [neg_div]
theorem hasDerivAt_directional_ballPotential_second {z v : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) :
    HasDerivAt (fun t : ℝ =>
        2 * ((ballInner v z).re + t * ‖v‖ ^ 2) / (1 - ‖z + (t : ℂ) • v‖ ^ 2))
      (2 * ‖v‖ ^ 2 / (1 - ‖z‖ ^ 2) + 4 * ((ballInner v z).re) ^ 2 / (1 - ‖z‖ ^ 2) ^ 2) 0 := by
  have hDz : 0 < 1 - ‖z‖ ^ 2 := by simpa [ballDiag_def] using ballDiag_pos_of_mem_ball hz
  have hnum : HasDerivAt (fun t : ℝ => 2 * ((ballInner v z).re + t * ‖v‖ ^ 2)) (2 * ‖v‖ ^ 2) 0 := by
    simpa using
      (((hasDerivAt_id (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add (ballInner v z).re).const_mul 2
  convert hnum.div (hasDerivAt_one_sub_norm_sq z v) (by simpa using hDz.ne') using 1
  simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul]; field_simp [hDz.ne']; ring
theorem bergmanLeviForm_eq_directional_average {z v : EuclideanSpace ℂ (Fin 2)} :
    bergmanLeviForm z v = (1 / 4 : ℝ) *
      ((2 * ‖v‖ ^ 2 / (1 - ‖z‖ ^ 2) + 4 * ((ballInner v z).re) ^ 2 / (1 - ‖z‖ ^ 2) ^ 2) +
        (2 * ‖Complex.I • v‖ ^ 2 / (1 - ‖z‖ ^ 2) +
          4 * ((ballInner (Complex.I • v) z).re) ^ 2 / (1 - ‖z‖ ^ 2) ^ 2)) := by
  have hIre : (ballInner (Complex.I • v) z).re = -(ballInner v z).im := by
    rw [ballInner_def, inner_smul_right]; simp [ballInner_def]
  have hnsq : ‖ballInner v z‖ ^ 2 = ((ballInner v z).re) ^ 2 + ((ballInner v z).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [bergmanLeviForm_def, norm_smul, Complex.norm_I, one_mul, hIre, neg_sq, hnsq]; ring
theorem bergmanLeviForm_radial {ρ : ℝ} {ξ : EuclideanSpace ℂ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    bergmanLeviForm ((ρ : ℂ) • ξ) ξ = 1 / (1 - ρ ^ 2) + ρ ^ 2 / (1 - ρ ^ 2) ^ 2 := by
  have hinner : ballInner ξ ((ρ : ℂ) • ξ) = (ρ : ℂ) := by
    rw [ballInner_def, inner_smul_left, inner_self_eq_norm_sq_to_K, hξ]; simp
  rw [bergmanLeviForm_def, hinner, norm_smul, hξ]; simp
theorem bergmanLeviForm_radial_eq {ρ : ℝ} {ξ : EuclideanSpace ℂ (Fin 2)}
    (hξ : ‖ξ‖ = 1) (hρ : ρ ^ 2 < 1) :
    bergmanLeviForm ((ρ : ℂ) • ξ) ξ = 1 / (1 - ρ ^ 2) ^ 2 := by
  have hne : 1 - ρ ^ 2 ≠ 0 := by linarith
  rw [bergmanLeviForm_radial hξ]; field_simp [hne]; ring
theorem radialMetric_sq_eq {ρ : ℝ} {ξ : EuclideanSpace ℂ (Fin 2)}
    (hξ : ‖ξ‖ = 1) (hρ : ρ ^ 2 < 1) :
    4 * bergmanLeviForm ((ρ : ℂ) • ξ) ξ = (2 / (1 - ρ ^ 2)) ^ 2 := by
  rw [bergmanLeviForm_radial_eq hξ hρ, div_pow, mul_one_div]; norm_num
theorem integral_two_div_one_sub_sq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ u in (0 : ℝ)..ρ, 2 / (1 - u ^ 2) = radialDist ρ := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
    intro u hu; rw [Set.uIcc_of_le hρ0] at hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    convert ((((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_sub 1) h2.ne').log
      (div_pos h1 h2).ne') using 1
    · ext t; rfl
    · dsimp only [id_eq, Pi.div_apply]; rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]
      field_simp [h1.ne', h2.ne']; ring
  have hint : IntervalIntegrable (fun u : ℝ => 2 / (1 - u ^ 2)) MeasureTheory.volume 0 ρ :=
    (continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun u hu a => by
      rw [Set.uIcc_of_le hρ0] at hu; dsimp at a; nlinarith [hu.1, hu.2]).intervalIntegrable
  simpa [radialDist_def] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
theorem radialDist_eq_two_artanh {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    radialDist ρ = 2 * Real.artanh ρ := by
  rw [radialDist_def, Real.artanh_eq_half_log ⟨hρ0.le, hρ1.le⟩]; ring
theorem tanh_half_radialDist {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    Real.tanh (radialDist ρ / 2) = ρ := by
  set x := radialDist ρ / 2
  have hexp : Real.exp (2 * x) = (1 + ρ) / (1 - ρ) := by
    rw [show 2 * x = radialDist ρ by ring, radialDist_def,
      Real.exp_log (div_pos (by linarith) (by linarith))]
  have h1m : 1 - ρ ≠ 0 := by linarith
  rw [Real.tanh_eq, ← mul_div_mul_right _ _ (Real.exp_pos x).ne', sub_mul, add_mul]
  simp_rw [← Real.exp_add]; rw [neg_add_cancel, Real.exp_zero, ← two_mul, hexp]
  field_simp [h1m]; ring
theorem one_sub_sq_eq_inv_cosh_sq {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    1 - ρ ^ 2 = (Real.cosh (radialDist ρ / 2))⁻¹ ^ 2 := by
  have hcosh_ne := (Real.cosh_pos (radialDist ρ / 2)).ne'
  conv_lhs => rw [← tanh_half_radialDist hρ0 hρ1, Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]; linarith [Real.cosh_sq_sub_sinh_sq (radialDist ρ / 2)]
theorem logOverlapDiv_of_radialDist (γ : ℝ) {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    -(γ / 2) * Real.log (1 - ρ ^ 2) = γ * Real.log (Real.cosh (radialDist ρ / 2)) := by
  rw [one_sub_sq_eq_inv_cosh_sq hρ0 hρ1, Real.log_pow, Real.log_inv]; ring
theorem tendsto_log_cosh_half_sub (γ : ℝ) : Filter.Tendsto
    (fun r : ℝ => γ * Real.log (Real.cosh (r / 2)) - (γ / 2 * r - γ * Real.log 2))
    Filter.atTop (nhds 0) := by
  have hident : ∀ r : ℝ, γ * Real.log (Real.cosh (r / 2)) - (γ / 2 * r - γ * Real.log 2) =
      γ * Real.log (1 + Real.exp (-r)) := fun r => by
    have hcosh : Real.cosh (r / 2) = Real.exp (r / 2) / 2 * (1 + Real.exp (-r)) := by
      rw [Real.cosh_eq, show Real.exp (-(r / 2)) = Real.exp (r / 2) * Real.exp (-r) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hcosh, Real.log_mul (div_pos (Real.exp_pos _) two_pos).ne' (by positivity),
      Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]; ring
  simp_rw [hident]
  simpa only [Function.comp_def, Real.log_one, mul_zero] using (tendsto_const_nhds (x := γ)).mul
    ((Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero))
theorem isBigO_log_cosh_half_sub (γ : ℝ) : Asymptotics.IsBigO Filter.atTop
    (fun r : ℝ => γ * Real.log (Real.cosh (r / 2)) - γ / 2 * r) (fun _ => (1 : ℝ)) := by
  have h := (tendsto_log_cosh_half_sub γ).add_const (-(γ * Real.log 2)); rw [zero_add] at h
  exact (h.congr fun r => by ring).isBigO_one ℝ
theorem bergman_logOverlapDiv_of_radialDist {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) :
    -(3 / 2 : ℝ) * Real.log (1 - ρ ^ 2) = 3 * Real.log (Real.cosh (radialDist ρ / 2)) :=
  logOverlapDiv_of_radialDist 3 hρ0 hρ1
theorem bergman_tendsto_log_cosh_half_sub : Filter.Tendsto
    (fun r : ℝ => 3 * Real.log (Real.cosh (r / 2)) - (3 / 2 * r - 3 * Real.log 2))
    Filter.atTop (nhds 0) := tendsto_log_cosh_half_sub 3
theorem bergman_isBigO_log_cosh_half_sub : Asymptotics.IsBigO Filter.atTop
    (fun r : ℝ => 3 * Real.log (Real.cosh (r / 2)) - 3 / 2 * r) (fun _ => (1 : ℝ)) :=
  isBigO_log_cosh_half_sub 3

end RadialDivergence

section AutomorphyAndBoundary

variable {g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
variable {J : EuclideanSpace ℂ (Fin 2) → ℂ}

theorem ballDiag_automorphy {z : EuclideanSpace ℂ (Fin 2)} (hJz : J z ≠ 0)
    (hBase_diag : ballBase (g z) (g z) = ballBase z z / (J z * star (J z))) :
    ballDiag (g z) = ballDiag z / ‖J z‖ ^ 2 := by
  have hmul : ballBase (g z) (g z) * (J z * star (J z)) = ballBase z z := by
    rw [hBase_diag, div_mul_cancel₀ _ (mul_ne_zero hJz (star_ne_zero.mpr hJz))]
  rw [ballBase_self, ballBase_self, mul_star_self_eq_normSq, ← Complex.ofReal_mul] at hmul
  exact eq_div_of_mul_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hJz)) (Complex.ofReal_injective hmul)
theorem leftBaseRatio_automorphy {z w : EuclideanSpace ℂ (Fin 2)} (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w)))
    (hBase_diag : ballBase (g z) (g z) = ballBase z z / (J z * star (J z))) :
    leftBaseRatio (g z) (g w) = (star (J z) / star (J w)) * leftBaseRatio z w := by
  have hsz := star_ne_zero.mpr hJz; have hsw := star_ne_zero.mpr hJw
  rw [leftBaseRatio_def, leftBaseRatio_def, ← ballBase_self, ← ballBase_self, hBase, hBase_diag]
  field_simp
theorem ballContrast_automorphy {z w : EuclideanSpace ℂ (Fin 2)} (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w)))
    (hBase_diag : ballBase (g z) (g z) = ballBase z z / (J z * star (J z))) :
    ballContrast (g z) (g w) = (‖J z‖ / ‖J w‖) * ballContrast z w := by
  rw [ballContrast_def, ballContrast_def, ballDiag_automorphy hJz hBase_diag, hBase, norm_div,
    norm_mul, norm_star]; field_simp [norm_ne_zero_iff.mpr hJz, norm_ne_zero_iff.mpr hJw]
theorem ballPhase_automorphy {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w))) : ballPhase (g z) (g w) =
      (((‖J z‖ * ‖J w‖ : ℝ) : ℂ) / (J z * star (J w))) * ballPhase z w := by
  have hMne : (‖ballBase z w‖ : ℂ) ≠ 0 := by simpa using ballBase_ne_zero_of_mem_ball hz hw
  have hnJz : (‖J z‖ : ℂ) ≠ 0 := by simpa using hJz
  have hnJw : (‖J w‖ : ℂ) ≠ 0 := by simpa using hJw
  have hsw := star_ne_zero.mpr hJw
  rw [ballPhase_def, ballPhase_def, hBase, norm_div, norm_mul, norm_star, Complex.ofReal_div,
    Complex.ofReal_mul]; field_simp
theorem powerKernel_int_automorphy (k : ℤ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w))) :
    powerKernel (k : ℝ) (g z) (g w) = (J z * star (J w)) ^ k * powerKernel (k : ℝ) z w := by
  have hBk := zpow_ne_zero k (ballBase_ne_zero_of_mem_ball hz hw)
  have hJk := zpow_ne_zero k (mul_ne_zero hJz (star_ne_zero.mpr hJw))
  rw [powerKernel_def, powerKernel_def, hBase, show (-((k : ℝ) : ℂ)) = ((-k : ℤ) : ℂ) by
    push_cast; ring, Complex.cpow_intCast, Complex.cpow_intCast, div_zpow, zpow_neg, zpow_neg]
  field_simp
theorem leftNormOverlap_int_automorphy (k : ℤ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w)))
    (hBase_diag : ballBase (g z) (g z) = ballBase z z / (J z * star (J z))) :
    leftNormOverlap (k : ℝ) (g z) (g w) =
      (star (J w) / star (J z)) ^ k * leftNormOverlap (k : ℝ) z w := by
  rw [leftNormOverlap_def, leftNormOverlap_def, powerKernel_int_automorphy k hz hw hJz hJw hBase,
    powerKernel_int_automorphy k hz hz hJz hJz hBase_diag, mul_div_mul_comm, ← div_zpow,
    mul_div_mul_left _ _ hJz]
theorem ballBase_re_pos_of_mem_ball {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) : 0 < (ballBase z w).re := by
  rw [Metric.mem_ball, dist_zero_right] at hz hw
  have hnorm : ‖ballInner z w‖ < 1 :=
    (norm_ballInner_le z w).trans_lt (by nlinarith [norm_nonneg z, norm_nonneg w])
  have hre : (ballInner z w).re ≤ ‖ballInner z w‖ := Complex.re_le_norm _
  rw [ballBase_def, Complex.sub_re, Complex.one_re]; linarith
theorem powerKernel_automorphy (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1)
    (hgz : g z ∈ Metric.ball 0 1) (hgw : g w ∈ Metric.ball 0 1)
    (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w))) :
    powerKernel γ (g z) (g w) = (J z * star (J w)) ^ (γ : ℂ) * powerKernel γ z w := by
  have ha : 0 < (ballBase z w).re := ballBase_re_pos_of_mem_ball hz hw
  have hb : 0 < (ballBase (g z) (g w)).re := ballBase_re_pos_of_mem_ball hgz hgw
  have ha0 : ballBase z w ≠ 0 := ballBase_ne_zero_of_mem_ball hz hw
  have hb0 : ballBase (g z) (g w) ≠ 0 := ballBase_ne_zero_of_mem_ball hgz hgw
  have hc0 : J z * star (J w) ≠ 0 := mul_ne_zero hJz (star_ne_zero.mpr hJw)
  have harg_a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have harg_b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have hlog : Complex.log (J z * star (J w)) =
      Complex.log (ballBase z w) - Complex.log (ballBase (g z) (g w)) := by
    have hexp : Complex.exp (Complex.log (ballBase z w) - Complex.log (ballBase (g z) (g w))) =
        J z * star (J w) := by
      rw [Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hb0, hBase, div_div_cancel₀ ha0]
    rw [← hexp]
    exact Complex.log_exp (by simp only [Complex.sub_im, Complex.log_im]; linarith)
      (by simp only [Complex.sub_im, Complex.log_im]; linarith)
  rw [powerKernel_def, powerKernel_def, Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero hc0, Complex.cpow_def_of_ne_zero ha0, ← Complex.exp_add, hlog]
  congr 1; ring
theorem leftNormOverlap_automorphy (γ : ℝ) {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1)
    (hgz : g z ∈ Metric.ball 0 1) (hgw : g w ∈ Metric.ball 0 1)
    (hJz : J z ≠ 0) (hJw : J w ≠ 0)
    (hBase : ballBase (g z) (g w) = ballBase z w / (J z * star (J w)))
    (hBase_diag : ballBase (g z) (g z) = ballBase z z / (J z * star (J z))) :
    leftNormOverlap γ (g z) (g w) =
      (star (J w) / star (J z)) ^ (γ : ℂ) * leftNormOverlap γ z w := by
  have hDz := ballDiag_pos_of_mem_ball hz; have hnJz_sq : 0 < ‖J z‖ ^ 2 := by positivity
  have hden : powerKernel γ (g z) (g z) =
      ((‖J z‖ ^ 2 : ℝ) : ℂ) ^ (γ : ℂ) * powerKernel γ z z := by
    rw [powerKernel_def, powerKernel_def, hBase_diag, ballBase_self, mul_star_self_eq_normSq,
      ← Complex.ofReal_div, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (div_nonneg hDz.le hnJz_sq.le), Real.div_rpow hDz.le hnJz_sq.le,
      Real.rpow_neg hnJz_sq.le, div_inv_eq_mul, mul_comm, Complex.ofReal_mul,
      Complex.ofReal_cpow hnJz_sq.le, Complex.ofReal_cpow hDz.le]
  have hcpow : (J z * star (J w)) ^ (γ : ℂ) =
      (star (J w) / star (J z)) ^ (γ : ℂ) * ((‖J z‖ ^ 2 : ℝ) : ℂ) ^ (γ : ℂ) := by
    rw [show J z * star (J w) = (star (J w) / star (J z)) * ((‖J z‖ ^ 2 : ℝ) : ℂ) by
      have hsz := star_ne_zero.mpr hJz; rw [← mul_star_self_eq_normSq (J z)]; field_simp]
    exact cpow_mul_ofReal_pos _ hnJz_sq _
  rw [leftNormOverlap_def, leftNormOverlap_def,
    powerKernel_automorphy γ hz hw hgz hgw hJz hJw hBase, hden,
    hcpow, mul_div_mul_comm, mul_div_cancel_right₀ _ (by simp [hJz])]

/-- Ball lift `z̃ = (z₀, z₁, 1) ∈ ℂ³`. -/
def ballLift (z : EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℂ := ![z 0, z 1, 1]
theorem ballLift_def (z : EuclideanSpace ℂ (Fin 2)) : ballLift z = ![z 0, z 1, 1] := by rfl
@[simp] theorem ballLift_zero (z : EuclideanSpace ℂ (Fin 2)) : ballLift z 0 = z 0 := by rfl
@[simp] theorem ballLift_one (z : EuclideanSpace ℂ (Fin 2)) : ballLift z 1 = z 1 := by rfl
@[simp] theorem ballLift_two (z : EuclideanSpace ℂ (Fin 2)) : ballLift z 2 = 1 := by rfl
theorem ballLift_ne_zero (z : EuclideanSpace ℂ (Fin 2)) : ballLift z ≠ 0 :=
  fun h0 => by simpa using congrFun h0 2
theorem ballBase_eq_neg_ballForm (z w : EuclideanSpace ℂ (Fin 2)) :
    ballBase z w = -ballForm (ballLift z) (ballLift w) := by
  rw [ballBase_def, ballInner_eq_coords, ballForm_apply]
  simp only [ballLift_zero, ballLift_one, ballLift_two, star_one, mul_one]; ring
theorem ballBase_smul_smul (r s : ℝ) (ζ η : EuclideanSpace ℂ (Fin 2)) :
    ballBase ((r : ℂ) • ζ) ((s : ℂ) • η) = 1 - (r : ℂ) * (s : ℂ) * ballInner ζ η := by
  rw [ballBase_def, ballInner_def, ballInner_def, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]; ring
theorem tendsto_ballBase_boundary (ζ η : EuclideanSpace ℂ (Fin 2)) :
    Filter.Tendsto (fun p : ℝ × ℝ => ballBase ((p.1 : ℂ) • ζ) ((p.2 : ℂ) • η))
      (nhds (1, 1)) (nhds (1 - ballInner ζ η)) := by
  simp_rw [ballBase_smul_smul]
  simpa using (by fun_prop : Continuous
    fun p : ℝ × ℝ => 1 - (p.1 : ℂ) * (p.2 : ℂ) * ballInner ζ η).tendsto (1, 1)
theorem tendsto_ballBase_boundary_ballForm (ζ η : EuclideanSpace ℂ (Fin 2)) :
    Filter.Tendsto (fun p : ℝ × ℝ => ballBase ((p.1 : ℂ) • ζ) ((p.2 : ℂ) • η))
      (nhds (1, 1)) (nhds (-ballForm (ballLift ζ) (ballLift η))) := by
  rw [← ballBase_eq_neg_ballForm, ballBase_def]; exact tendsto_ballBase_boundary ζ η

section BoundaryCayley

variable {C : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
  (hC : ∀ Z W, siegelForm (C Z) (C W) = ballForm Z W)
include hC

theorem ballBase_cayley_eq {ζ η : EuclideanSpace ℂ (Fin 2)} {lam_ζ lam_η : ℂ} {p q : ℂ × ℝ}
    (hζ : C (ballLift ζ) = lam_ζ • siegelNullLift p.1 p.2)
    (hη : C (ballLift η) = lam_η • siegelNullLift q.1 q.2) : ballBase ζ η =
      -(lam_ζ * star lam_η) * siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2) := by
  rw [ballBase_eq_neg_ballForm, ← hC, hζ, hη, LinearMap.map_smul, LinearMap.smul_apply,
    map_smulₛₗ, smul_eq_mul, smul_eq_mul]; simp only [Complex.star_def]; ring
theorem tendsto_ballBase_boundary_siegel {ζ η : EuclideanSpace ℂ (Fin 2)}
    {lam_ζ lam_η : ℂ} {p q : ℂ × ℝ} (hζ : C (ballLift ζ) = lam_ζ • siegelNullLift p.1 p.2)
    (hη : C (ballLift η) = lam_η • siegelNullLift q.1 q.2) :
    Filter.Tendsto (fun t : ℝ × ℝ => ballBase ((t.1 : ℂ) • ζ) ((t.2 : ℂ) • η)) (nhds (1, 1))
      (nhds (-(lam_ζ * star lam_η) *
        siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2))) := by
  rw [← ballBase_cayley_eq hC hζ hη, ballBase_def]; exact tendsto_ballBase_boundary ζ η
theorem tendsto_ballBase_boundary_siegel_normalized {ζ η : EuclideanSpace ℂ (Fin 2)}
    {lam_ζ lam_η : ℂ} (hlamζ : lam_ζ ≠ 0) (hlamη : lam_η ≠ 0) {p q : ℂ × ℝ}
    (hζ : C (ballLift ζ) = lam_ζ • siegelNullLift p.1 p.2)
    (hη : C (ballLift η) = lam_η • siegelNullLift q.1 q.2) :
    Filter.Tendsto (fun t : ℝ × ℝ =>
        -(lam_ζ⁻¹ * (star lam_η)⁻¹) * ballBase ((t.1 : ℂ) • ζ) ((t.2 : ℂ) • η))
      (nhds (1, 1)) (nhds (siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2))) := by
  have hlim := (tendsto_const_nhds (x := -(lam_ζ⁻¹ * (star lam_η)⁻¹))).mul
    (tendsto_ballBase_boundary_siegel hC hζ hη)
  rwa [show -(lam_ζ⁻¹ * (star lam_η)⁻¹) * (-(lam_ζ * star lam_η) *
      siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2)) =
    siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2) by
    have hsη := star_ne_zero.mpr hlamη; field_simp] at hlim
theorem boundary_crossRatio_compat {ζ₁ ζ₂ ζ₃ ζ₄ : EuclideanSpace ℂ (Fin 2)}
    {lam₁ lam₂ lam₃ lam₄ : ℂ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hlam₃ : lam₃ ≠ 0)
    (hlam₄ : lam₄ ≠ 0) {p₁ p₂ p₃ p₄ : ℂ × ℝ}
    (h₁ : C (ballLift ζ₁) = lam₁ • siegelNullLift p₁.1 p₁.2)
    (h₂ : C (ballLift ζ₂) = lam₂ • siegelNullLift p₂.1 p₂.2)
    (h₃ : C (ballLift ζ₃) = lam₃ • siegelNullLift p₃.1 p₃.2)
    (h₄ : C (ballLift ζ₄) = lam₄ • siegelNullLift p₄.1 p₄.2) :
    (ballBase ζ₃ ζ₁ * ballBase ζ₄ ζ₂) / (ballBase ζ₄ ζ₁ * ballBase ζ₃ ζ₂) =
      crossRatio siegelForm (siegelNullLift p₁.1 p₁.2) (siegelNullLift p₂.1 p₂.2)
        (siegelNullLift p₃.1 p₃.2) (siegelNullLift p₄.1 p₄.2) := by
  rw [ballBase_cayley_eq hC h₃ h₁, ballBase_cayley_eq hC h₄ h₂,
    ballBase_cayley_eq hC h₄ h₁, ballBase_cayley_eq hC h₃ h₂, crossRatio_def]
  have hs₁ := star_ne_zero.mpr hlam₁; have hs₂ := star_ne_zero.mpr hlam₂; field_simp
theorem boundary_tripleProduct_ballBase_compat {ζ₁ ζ₂ ζ₃ : EuclideanSpace ℂ (Fin 2)}
    {lam₁ lam₂ lam₃ : ℂ} {p₁ p₂ p₃ : ℂ × ℝ}
    (h₁ : C (ballLift ζ₁) = lam₁ • siegelNullLift p₁.1 p₁.2)
    (h₂ : C (ballLift ζ₂) = lam₂ • siegelNullLift p₂.1 p₂.2)
    (h₃ : C (ballLift ζ₃) = lam₃ • siegelNullLift p₃.1 p₃.2) :
    -(ballBase ζ₁ ζ₂ * ballBase ζ₂ ζ₃ * ballBase ζ₃ ζ₁) =
      -(((‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2 * ‖lam₃‖ ^ 2 : ℝ) : ℂ) *
        tripleProduct siegelForm (siegelNullLift p₁.1 p₁.2)
          (siegelNullLift p₂.1 p₂.2) (siegelNullLift p₃.1 p₃.2)) := by
  rw [ballBase_cayley_eq hC h₁ h₂, ballBase_cayley_eq hC h₂ h₃, ballBase_cayley_eq hC h₃ h₁,
    tripleProduct_def]; simp only [Complex.ofReal_mul, ← mul_star_self_eq_normSq]; ring
theorem boundary_cartanPhase_compat {ζ₁ ζ₂ ζ₃ : EuclideanSpace ℂ (Fin 2)} {lam₁ lam₂ lam₃ : ℂ}
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hlam₃ : lam₃ ≠ 0) {p₁ p₂ p₃ : ℂ × ℝ}
    (h₁ : C (ballLift ζ₁) = lam₁ • siegelNullLift p₁.1 p₁.2)
    (h₂ : C (ballLift ζ₂) = lam₂ • siegelNullLift p₂.1 p₂.2)
    (h₃ : C (ballLift ζ₃) = lam₃ • siegelNullLift p₃.1 p₃.2) :
    let T_B := ballBase ζ₁ ζ₂ * ballBase ζ₂ ζ₃ * ballBase ζ₃ ζ₁
    let T_H := tripleProduct siegelForm (siegelNullLift p₁.1 p₁.2)
      (siegelNullLift p₂.1 p₂.2) (siegelNullLift p₃.1 p₃.2)
    T_B / (‖T_B‖ : ℂ) = T_H / (‖T_H‖ : ℂ) := by
  intro T_B T_H; set r : ℝ := ‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2 * ‖lam₃‖ ^ 2
  have hTB : T_B = (r : ℂ) * T_H := by
    simpa [T_B, T_H, r] using congrArg Neg.neg (boundary_tripleProduct_ballBase_compat hC h₁ h₂ h₃)
  have hr_pos : 0 < r := by positivity
  rw [show ‖T_B‖ = r * ‖T_H‖ by
    rw [hTB, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le], hTB,
    Complex.ofReal_mul r ‖T_H‖, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]

end BoundaryCayley

end AutomorphyAndBoundary

section SchurDecoupling

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]

/-- Rank-one Schur operator `S(λ) = A - (m - λ)⁻¹ • (B* ∘ B)`. -/
noncomputable def schurOp (A : N →ₗ[ℂ] N) (B : N →ₗ[ℂ] ℂ) (m : ℝ) (lam : ℂ) : N →ₗ[ℂ] N :=
  A - ((m : ℂ) - lam)⁻¹ • (B.adjoint.comp B)
theorem schurOp_def (A : N →ₗ[ℂ] N) (B : N →ₗ[ℂ] ℂ) (m : ℝ) (lam : ℂ) :
    schurOp A B m lam = A - ((m : ℂ) - lam)⁻¹ • (B.adjoint.comp B) := by rfl
theorem adjoint_comp_self_apply_mem_ker (B : N →ₗ[ℂ] ℂ) {v : N} (hv : v ∈ LinearMap.ker B) :
    (B.adjoint.comp B) v = 0 := by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero]
theorem finrank_range_adjoint_comp_self_eq_one {B : N →ₗ[ℂ] ℂ} (hB : B ≠ 0) :
    Module.finrank ℂ (LinearMap.range (B.adjoint.comp B)) = 1 := by
  rw [LinearMap.range_adjoint_comp_self, LinearMap.finrank_range_adjoint]
  have hle : Module.finrank ℂ (LinearMap.range B) ≤ 1 := by
    simpa [Module.finrank_self] using (LinearMap.range B).finrank_le
  have hpos : 0 < Module.finrank ℂ (LinearMap.range B) := Nat.pos_of_ne_zero fun h0 =>
    hB <| LinearMap.ext fun v => (Submodule.mem_bot ℂ).mp
      ((Submodule.finrank_eq_zero.mp h0) ▸ LinearMap.mem_range_self B v)
  omega
theorem ker_orthogonal_eq_range_adjoint (B : N →ₗ[ℂ] ℂ) :
    (LinearMap.ker B)ᗮ = LinearMap.range B.adjoint := LinearMap.orthogonal_ker B
theorem schurOp_apply_mem_ker (A : N →ₗ[ℂ] N) (B : N →ₗ[ℂ] ℂ) (m : ℝ) (lam : ℂ)
    {v : N} (hv : v ∈ LinearMap.ker B) : schurOp A B m lam v = A v := by
  rw [schurOp_def, LinearMap.sub_apply, LinearMap.smul_apply,
    adjoint_comp_self_apply_mem_ker B hv, smul_zero, sub_zero]
theorem schurOp_isSymmetric {A : N →ₗ[ℂ] N} (hA : A.IsSymmetric) (B : N →ₗ[ℂ] ℂ) (m lam : ℝ) :
    (schurOp A B m (lam : ℂ)).IsSymmetric := by
  intro x y
  rw [schurOp_def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_sub_left, inner_sub_right, hA x y, inner_smul_left,
    inner_smul_right, show starRingEnd ℂ (((m : ℂ) - (lam : ℂ))⁻¹) = ((m : ℂ) - (lam : ℂ))⁻¹ by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.conj_ofReal]]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

end SchurDecoupling

section HessianBlock

/-- Signed two-plane Hermitian Hessian block `M = !![-ω², c; star c, μ²]`. -/
def hessianBlock (ω μ : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(ω ^ 2 : ℝ) : ℂ), c; star c, ((μ ^ 2 : ℝ) : ℂ)]
theorem hessianBlock_def (ω μ : ℝ) (c : ℂ) :
    hessianBlock ω μ c = !![(-(ω ^ 2 : ℝ) : ℂ), c; star c, ((μ ^ 2 : ℝ) : ℂ)] := by rfl
/-- Real symmetric two-plane Hessian block `!![-ω², b; b, μ²]`. -/
def hessianBlockReal (ω μ b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-(ω ^ 2), b; b, μ ^ 2]
theorem hessianBlockReal_def (ω μ b : ℝ) :
    hessianBlockReal ω μ b = !![-(ω ^ 2), b; b, μ ^ 2] := by rfl
/-- Larger eigenvalue `λ_+` of the signed two-plane Hessian block. -/
noncomputable def hessianEigPlus (ω μ : ℝ) (c : ℂ) : ℝ :=
  (μ ^ 2 - ω ^ 2) / 2 + Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) / 2
theorem hessianEigPlus_def (ω μ : ℝ) (c : ℂ) : hessianEigPlus ω μ c =
    (μ ^ 2 - ω ^ 2) / 2 + Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) / 2 := by rfl
/-- Smaller eigenvalue `λ_-` of the signed two-plane Hessian block. -/
noncomputable def hessianEigMinus (ω μ : ℝ) (c : ℂ) : ℝ :=
  (μ ^ 2 - ω ^ 2) / 2 - Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) / 2
theorem hessianEigMinus_def (ω μ : ℝ) (c : ℂ) : hessianEigMinus ω μ c =
    (μ ^ 2 - ω ^ 2) / 2 - Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) / 2 := by rfl
private theorem hessianEigMinus_eq_neg_plus (ω μ : ℝ) (c : ℂ) :
    hessianEigMinus ω μ c = -hessianEigPlus μ ω c := by
  rw [hessianEigMinus_def, hessianEigPlus_def, add_comm (μ ^ 2) (ω ^ 2)]; ring
theorem hessianBlock_isHermitian (ω μ : ℝ) (c : ℂ) : (hessianBlock ω μ c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hessianBlock_def]
theorem hessianBlock_charpoly (ω μ : ℝ) (c : ℂ) : (hessianBlock ω μ c).charpoly =
    (Polynomial.X - Polynomial.C (hessianEigPlus ω μ c : ℂ)) *
      (Polynomial.X - Polynomial.C (hessianEigMinus ω μ c : ℂ)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [hessianBlock_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsq : ((Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) : ℝ) : ℂ) ^ 2 =
      (((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2)
  have hsum : (-(ω ^ 2 : ℝ) : ℂ) + (μ ^ 2 : ℝ) =
      (hessianEigPlus ω μ c : ℂ) + (hessianEigMinus ω μ c : ℂ) := by
    rw [hessianEigPlus_def, hessianEigMinus_def]; push_cast; ring
  have hprod : (-(ω ^ 2 : ℝ) : ℂ) * (μ ^ 2 : ℝ) - c * star c =
      (hessianEigPlus ω μ c : ℂ) * (hessianEigMinus ω μ c : ℂ) := by
    rw [hessianEigPlus_def, hessianEigMinus_def, mul_star_self_eq_normSq]
    push_cast at hsq ⊢; linear_combination hsq / 4
  rw [hsum, hprod, Polynomial.C_add, Polynomial.C_mul]; ring
theorem hessianEigPlus_isRoot (ω μ : ℝ) (c : ℂ) :
    (hessianBlock ω μ c).charpoly.IsRoot (hessianEigPlus ω μ c : ℂ) := by
  simp [Polynomial.IsRoot, hessianBlock_charpoly]
theorem hessianEigMinus_isRoot (ω μ : ℝ) (c : ℂ) :
    (hessianBlock ω μ c).charpoly.IsRoot (hessianEigMinus ω μ c : ℂ) := by
  simp [Polynomial.IsRoot, hessianBlock_charpoly]
theorem hessianEigPlus_nonneg (ω μ : ℝ) (c : ℂ) : 0 ≤ hessianEigPlus ω μ c := by
  have habs : |μ ^ 2 - ω ^ 2| ≤ Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖c‖])
  have h := le_trans (neg_le_abs _) habs; rw [hessianEigPlus_def]; linarith
theorem hessianEigMinus_nonpos (ω μ : ℝ) (c : ℂ) : hessianEigMinus ω μ c ≤ 0 := by
  rw [hessianEigMinus_eq_neg_plus]; exact neg_nonpos.mpr (hessianEigPlus_nonneg μ ω c)
theorem hessianEigPlus_pos_iff {ω μ : ℝ} (hμ : 0 ≤ μ) (c : ℂ) :
    0 < hessianEigPlus ω μ c ↔ 0 < μ ∨ c ≠ 0 := by
  rw [hessianEigPlus_def]; constructor
  · intro hpos; by_contra hno; push Not at hno
    have hs : Real.sqrt ((ω ^ 2 + 0 ^ 2) ^ 2 + 4 * 0 ^ 2) = ω ^ 2 := by
      simpa using Real.sqrt_sq (sq_nonneg ω)
    rw [le_antisymm hno.1 hμ, hno.2, norm_zero, hs] at hpos; linarith
  · by_cases hsign : ω ^ 2 - μ ^ 2 < 0
    · rintro (_ | _) <;> linarith [Real.sqrt_nonneg ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2)]
    · intro h; suffices ω ^ 2 - μ ^ 2 < Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) by linarith
      rw [← Real.sqrt_sq (not_lt.mp hsign)]; rcases h with hμp | hcne
      · have hω2 : 0 < ω ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hμp) (by linarith)
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hω2 (sq_pos_of_pos hμp)])
      · exact Real.sqrt_lt_sqrt (sq_nonneg _)
          (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hcne), sq_nonneg ω, sq_nonneg μ])
theorem hessianEigMinus_neg_iff {ω μ : ℝ} (hω : 0 ≤ ω) (c : ℂ) :
    hessianEigMinus ω μ c < 0 ↔ 0 < ω ∨ c ≠ 0 := by
  rw [hessianEigMinus_eq_neg_plus, neg_lt_zero]; exact hessianEigPlus_pos_iff hω c

/-- Diagonal unitary phase matrix `P = diag(e^{iφ}, 1)`. -/
noncomputable def hessianPhaseUnitary (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (φ : ℂ)), 1]
theorem hessianPhaseUnitary_def (φ : ℝ) :
    hessianPhaseUnitary φ = Matrix.diagonal ![Complex.exp (Complex.I * (φ : ℂ)), 1] := by rfl
private theorem exp_I_mul_conj_eq_one (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
theorem hessianPhaseUnitary_mem_unitaryGroup (φ : ℝ) :
    hessianPhaseUnitary φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [hessianPhaseUnitary_def, Matrix.mul_apply, Fin.sum_univ_two, exp_I_mul_conj_eq_one φ]
theorem hessianPhaseUnitary_conj_hessianBlock (ω μ : ℝ) {c : ℂ} {φ : ℝ}
    (hc : c = (‖c‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) :
    (hessianPhaseUnitary φ)ᴴ * hessianBlock ω μ c * hessianPhaseUnitary φ =
      (hessianBlockReal ω μ ‖c‖).map Complex.ofReal := by
  have hprod : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ)) = 1 := by rw [mul_comm, exp_I_mul_conj_eq_one]
  have h1 : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) * c = (‖c‖ : ℂ) := by
    (conv_lhs => rw [hc]); rw [mul_left_comm, hprod, mul_one]
  have h2 : starRingEnd ℂ c * Complex.exp (Complex.I * (φ : ℂ)) = (‖c‖ : ℂ) := by
    simpa [map_mul, Complex.conj_ofReal, mul_comm] using congrArg (starRingEnd ℂ) h1
  have h00 : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) * ((ω : ℂ) ^ 2) *
      Complex.exp (Complex.I * (φ : ℂ)) = ((ω : ℂ) ^ 2) := by
    linear_combination ((ω : ℂ) ^ 2) * hprod
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hessianPhaseUnitary_def, hessianBlock_def, hessianBlockReal_def, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h1, h2]
theorem exists_phase_polar (c : ℂ) :
    ∃ φ : ℝ, c = (‖c‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) :=
  ⟨c.arg, by rw [mul_comm Complex.I _]; exact (Complex.norm_mul_exp_arg_mul_I c).symm⟩

/-- Two-by-two real rotation matrix `R(θ) = !![cos θ, -sin θ; sin θ, cos θ]`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
theorem rot2_def (θ : ℝ) :
    rot2 θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by rfl
theorem rot2_mem_orthogonalGroup (θ : ℝ) : rot2 θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rot2_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq,
      ↓reduceIte] <;>
    first | ring1 | linear_combination Real.sin_sq_add_cos_sq θ
theorem exists_mixingAngle_diagonalize {ω μ : ℝ} (c : ℂ) (hpos : 0 < ω ^ 2 + μ ^ 2) :
    ∃ θ : ℝ, Real.tan (2 * θ) = -(2 * ‖c‖) / (ω ^ 2 + μ ^ 2) ∧
        (rot2 θ)ᵀ * hessianBlockReal ω μ ‖c‖ * rot2 θ =
          Matrix.diagonal ![hessianEigMinus ω μ c, hessianEigPlus ω μ c] := by
  set t := -(2 * ‖c‖) / (ω ^ 2 + μ ^ 2); set θ := Real.arctan t / 2
  set S := Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2)
  have h2θ : 2 * θ = Real.arctan t := by ring
  refine ⟨θ, by rw [h2θ, Real.tan_arctan], ?_⟩
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = (ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqrt1t : Real.sqrt (1 + t ^ 2) = S / (ω ^ 2 + μ ^ 2) := by
    rw [show 1 + t ^ 2 = S ^ 2 / (ω ^ 2 + μ ^ 2) ^ 2 by
      dsimp [t]; rw [hS_sq]; field_simp [hpos.ne']; ring]
    rw [Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hS_pos.le, Real.sqrt_sq hpos.le]
  have hcos2 : Real.cos (2 * θ) = (ω ^ 2 + μ ^ 2) / S := by
    rw [h2θ, Real.cos_arctan, hsqrt1t]; field_simp [hS_pos.ne', hpos.ne']
  have hsin2 : Real.sin (2 * θ) = -(2 * ‖c‖) / S := by
    rw [h2θ, Real.sin_arctan, hsqrt1t]; dsimp [t]; field_simp [hS_pos.ne', hpos.ne']
  have hc2 : 2 * S * Real.cos θ ^ 2 = S + (ω ^ 2 + μ ^ 2) := by
    rw [show Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 by rw [Real.cos_two_mul]; ring, hcos2]
    field_simp [hS_pos.ne']
  have hs2 : 2 * S * Real.sin θ ^ 2 = S - (ω ^ 2 + μ ^ 2) := by
    rw [show Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 by
      rw [Real.sin_sq, Real.cos_two_mul]; ring, hcos2]; field_simp [hS_pos.ne']
  have hsc : S * (Real.sin θ * Real.cos θ) = -‖c‖ := by
    rw [show Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 by rw [Real.sin_two_mul]; ring, hsin2]
    field_simp [hS_pos.ne']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [rot2_def, hessianBlockReal_def, hessianEigMinus_def, hessianEigPlus_def,
      show Real.sqrt ((ω ^ 2 + μ ^ 2) ^ 2 + 4 * ‖c‖ ^ 2) = S from rfl, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_fin_one] <;> apply mul_left_cancel₀ (by positivity : 2 * S ≠ 0)
  · linear_combination -ω ^ 2 * hc2 + μ ^ 2 * hs2 + 4 * ‖c‖ * hsc + hS_sq
  · linear_combination 2 * (ω ^ 2 + μ ^ 2) * hsc + ‖c‖ * (hc2 - hs2)
  · linear_combination 2 * (ω ^ 2 + μ ^ 2) * hsc + ‖c‖ * (hc2 - hs2)
  · linear_combination -ω ^ 2 * hs2 + μ ^ 2 * hc2 - 4 * ‖c‖ * hsc - hS_sq

end HessianBlock

section PoleOrderTower

/-- Logarithmic radial contrast `Θ_γ(s) = -(γ / 2) * log(1 - s)`. -/
noncomputable def logRadialContrast (γ s : ℝ) : ℝ := -(γ / 2) * Real.log (1 - s)
theorem logRadialContrast_def (γ s : ℝ) :
    logRadialContrast γ s = -(γ / 2) * Real.log (1 - s) := by rfl
/-- Kernel potential `L_γ(s) = -γ * log(1 - s)`. -/
noncomputable def kernelPotential (γ s : ℝ) : ℝ := -γ * Real.log (1 - s)
theorem kernelPotential_def (γ s : ℝ) : kernelPotential γ s = -γ * Real.log (1 - s) := by rfl
theorem inv_one_sub_pow_eq_exp (γ : ℝ) (hγ : γ ≠ 0) {s : ℝ} (hs : s < 1) (n : ℕ) :
    ((1 - s) ^ n)⁻¹ = Real.exp ((2 * (n : ℝ) / γ) * logRadialContrast γ s) := by
  have hexp : (2 * (n : ℝ) / γ) * logRadialContrast γ s = -(n : ℝ) * Real.log (1 - s) := by
    rw [logRadialContrast_def]; field_simp [hγ]
  rw [hexp, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hs)]
private theorem iteratedDeriv_succ_kernelPotential (γ : ℝ) :
    ∀ k : ℕ, ∀ s < 1,
      iteratedDeriv (k + 1) (kernelPotential γ) s = γ * (k.factorial : ℝ) * ((1 - s) ^ (k + 1))⁻¹
  | 0, s, hs => by
    have hpos := sub_pos.mpr hs
    have hder : HasDerivAt (kernelPotential γ) (γ * ((1 - s) ^ 1)⁻¹) s := by
      convert ((((hasDerivAt_id s).const_sub 1).log hpos.ne').const_mul (-γ)) using 1
      · ext t; rfl
      · dsimp only [id_eq]; field_simp [hpos.ne']
    rw [iteratedDeriv_one, hder.deriv]; simp
  | k + 1, s, hs => by
    have heq : iteratedDeriv (k + 1) (kernelPotential γ) =ᶠ[nhds s]
        fun t : ℝ => γ * (k.factorial : ℝ) * ((1 - t) ^ (k + 1))⁻¹ := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
      exact iteratedDeriv_succ_kernelPotential γ k t ht
    have hpos := sub_pos.mpr hs
    have hder : HasDerivAt (fun t : ℝ => γ * (k.factorial : ℝ) * ((1 - t) ^ (k + 1))⁻¹)
        (γ * ((k + 1).factorial : ℝ) * ((1 - s) ^ (k + 2))⁻¹) s := by
      convert ((((hasDerivAt_id s).const_sub 1).pow (k + 1)).inv
        (pow_ne_zero (k + 1) hpos.ne')).const_mul (γ * (k.factorial : ℝ)) using 1
      · ext t; rfl
      · rw [Nat.factorial_succ, pow_succ, pow_succ]; push_cast
        dsimp only [id_eq, Pi.pow_apply]; field_simp [hpos.ne']; ring
    rw [iteratedDeriv_succ, heq.deriv_eq, hder.deriv]
theorem iteratedDeriv_kernelPotential (γ : ℝ) {s : ℝ} (hs : s < 1) :
    ∀ n : ℕ, 1 ≤ n →
      iteratedDeriv n (kernelPotential γ) s = γ * ((n - 1).factorial : ℝ) * ((1 - s) ^ n)⁻¹ := by
  rintro (_ | k) hn
  · exact absurd hn (by decide)
  · simpa using iteratedDeriv_succ_kernelPotential γ k s hs
theorem bergman_inv_one_sub_pow_eq_exp {s : ℝ} (hs : s < 1) (n : ℕ) :
    ((1 - s) ^ n)⁻¹ = Real.exp ((2 * (n : ℝ) / 3) * logRadialContrast 3 s) :=
  inv_one_sub_pow_eq_exp 3 three_ne_zero hs n
theorem bergman_iteratedDeriv_kernelPotential {s : ℝ} (hs : s < 1) :
    ∀ n : ℕ, 1 ≤ n →
      iteratedDeriv n (kernelPotential 3) s = 3 * ((n - 1).factorial : ℝ) * ((1 - s) ^ n)⁻¹ :=
  iteratedDeriv_kernelPotential 3 hs

end PoleOrderTower

end

end Papers.arxiv_2606_26129
