module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Boundary Layer Analysis of the Weak-Control Regime

Formalization of Section 5 (`\label{sec:boundary_layer}`) of Pearson W. Miller,
"Optimal control of symmetry-breaking dynamics near criticality" (`arXiv:2607.16188`).

## Main declarations

* Potential splitting (`V0`, `V1`, `V`, `V0Deriv`, `V0SecondDeriv`, `rescaledBoundaryCondition`)
  and saddle/curvature lemmas (`V0_eq_zero_iff`, `decayRate_zero`, `decayRate_one`,
  `decayRate_neg_one`).
* Inner heteroclinic profiles (`heteroclinicProfile`, `heteroclinicMomentum`,
  `heteroclinicReverseProfile`, `heteroclinicReverseMomentum`), ODE/energy identities, and
  asymptotic tail-amplitude limits and `[V_1]` values for all 12 Table 2 rows.
* Front interaction projection identity (`intervalIntegral_projection_eq_sub`,
  `tendsto_projectionBoundaryTerm_mul_exp`) and tridiagonal force balance (`internalForceBalance`,
  `truncatedTerminalBalance`), Section 5 erratum (`erratum_sign_flip_counterexample`), and
  repaired backward recursion (`backwardGaps`, `forwardPositions`, `twoLayer_concrete_benchmark`).
* Effective Lagrangian and Maupertuis action (`reducedCost`, `restrictedAction`,
  `hasDerivAt_restrictedAction_update`, `maupertuis_quadrature_*`, `effectiveLagrangian`,
  `effectiveLagrangian_eq_restrictedAction`, `reducedCost_eq_effectiveLagrangian`).

## Source correspondence

* Eqs. (37)–(66) (potentials, saddles, profiles), Eqs. (93)–(132) & Table 2 (projection, overlap,
  force balance), Eqs. (185)–(207) (backward recursion), Eqs. (227)–(314) (effective Lagrangian).
-/

@[expose] public section

namespace Papers.arxiv_2607_16188

noncomputable section

open Filter MeasureTheory

/-! ## Potential splitting and saddle structure -/

/-- Untilted double-well potential `V_0(X) = (1 / 2) * (X - X^3)^2`. -/
def V0 (X : ℝ) : ℝ := (1 / 2) * (X - X ^ 3) ^ 2

/-- Quadratic tracking tilt `V_1(X; X_c) = (1 / 2) * (X - X_c)^2`. -/
def V1 (Xc X : ℝ) : ℝ := (1 / 2) * (X - Xc) ^ 2

/-- Split effective potential `V(X; κ, X_c) = V_0(X) + κ * V_1(X; X_c)`. -/
def V (κ Xc X : ℝ) : ℝ := V0 X + κ * V1 Xc X

/-- First derivative of `V_0`: `V_0'(X) = (X - X^3) * (1 - 3 * X^2)`. -/
def V0Deriv (X : ℝ) : ℝ := (X - X ^ 3) * (1 - 3 * X ^ 2)

/-- Second derivative of `V_0`: `V_0''(X) = (1 - 3 * X^2)^2 - 6 * X * (X - X^3)`. -/
def V0SecondDeriv (X : ℝ) : ℝ := (1 - 3 * X ^ 2) ^ 2 - 6 * X * (X - X ^ 3)

/-- First derivative of `V_1` with respect to `X`: `V_1'(X; X_c) = X - X_c`. -/
def V1Deriv (Xc X : ℝ) : ℝ := X - Xc

/-- First derivative of `V` with respect to `X`. -/
def VDeriv (κ Xc X : ℝ) : ℝ := V0Deriv X + κ * V1Deriv Xc X

/-- Second derivative of `V` with respect to `X`. -/
def VSecondDeriv (κ X : ℝ) : ℝ := V0SecondDeriv X + κ

/-- Rescaled terminal boundary condition `-S⁻¹ X'(1) = μ_b (X(1) - X_c) - sgn_μ X(1)(1 -
X(1)^2)`. -/
def rescaledBoundaryCondition (S μb sgnμ Xc X1 dX1 : ℝ) : Prop :=
  -(1 / S) * dX1 = μb * (X1 - Xc) - sgnμ * X1 * (1 - X1 ^ 2)

/-- Equivalence between `rescaledBoundaryCondition` at `dX1 = -S * P1` and terminal momentum. -/
theorem rescaledBoundaryCondition_iff_momentum {S μb sgnμ Xc X1 P1 : ℝ} (hS : S ≠ 0) :
    rescaledBoundaryCondition S μb sgnμ Xc X1 (-S * P1) ↔
      P1 = μb * (X1 - Xc) - sgnμ * X1 * (1 - X1 ^ 2) := by
  unfold rescaledBoundaryCondition
  rw [show -(1 / S) * (-S * P1) = P1 by field_simp]

theorem hasDerivAt_V0 (X : ℝ) : HasDerivAt V0 (V0Deriv X) X := by
  have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3) (1 - 3 * X ^ 2) X :=
    ((hasDerivAt_id X).fun_sub (hasDerivAt_pow 3 X)).congr_deriv (by norm_num)
  exact ((h1.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by unfold V0Deriv; ring)

theorem hasDerivAt_V0Deriv (X : ℝ) : HasDerivAt V0Deriv (V0SecondDeriv X) X := by
  have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3) (1 - 3 * X ^ 2) X :=
    ((hasDerivAt_id X).fun_sub (hasDerivAt_pow 3 X)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => 1 - 3 * x ^ 2) (-6 * X) X :=
    ((hasDerivAt_const X (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 X).const_mul (3 : ℝ))).congr_deriv
      (by norm_num; ring)
  exact (h1.fun_mul h2).congr_deriv (by unfold V0SecondDeriv; ring)

theorem hasDerivAt_V1 (Xc X : ℝ) : HasDerivAt (V1 Xc) (V1Deriv Xc X) X :=
  ((((hasDerivAt_id' X).sub_const Xc).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
    (by unfold V1Deriv; ring)

theorem hasDerivAt_V (κ Xc X : ℝ) : HasDerivAt (V κ Xc) (VDeriv κ Xc X) X :=
  (hasDerivAt_V0 X).fun_add ((hasDerivAt_V1 Xc X).const_mul κ)

theorem hasDerivAt_VDeriv (κ Xc X : ℝ) : HasDerivAt (VDeriv κ Xc) (VSecondDeriv κ X) X :=
  ((hasDerivAt_V0Deriv X).fun_add (((hasDerivAt_id' X).sub_const Xc).const_mul κ)).congr_deriv
    (by unfold VSecondDeriv; ring)

theorem V0_nonneg (X : ℝ) : 0 ≤ V0 X := by unfold V0; positivity

private lemma sub_cube_eq_zero_iff (X : ℝ) : X - X ^ 3 = 0 ↔ X = -1 ∨ X = 0 ∨ X = 1 := by
  rw [show X - X ^ 3 = X * (1 - X) * (1 + X) by ring]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | h1b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl | rfl) <;> ring

theorem V0_eq_zero_iff (X : ℝ) : V0 X = 0 ↔ X = -1 ∨ X = 0 ∨ X = 1 := by
  unfold V0; rw [← sub_cube_eq_zero_iff X, mul_eq_zero]; norm_num

theorem V0_at_neg_one : V0 (-1) = 0 := by norm_num [V0]
theorem V0_at_zero : V0 0 = 0 := by norm_num [V0]
theorem V0_at_one : V0 1 = 0 := by norm_num [V0]
theorem V0Deriv_at_neg_one : V0Deriv (-1) = 0 := by norm_num [V0Deriv]
theorem V0Deriv_at_zero : V0Deriv 0 = 0 := by norm_num [V0Deriv]
theorem V0Deriv_at_one : V0Deriv 1 = 0 := by norm_num [V0Deriv]

theorem V0Deriv_eq_zero_iff (X : ℝ) :
    V0Deriv X = 0 ↔ X = -1 ∨ X = 0 ∨ X = 1 ∨ 3 * X ^ 2 = 1 := by
  unfold V0Deriv; rw [mul_eq_zero, sub_cube_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : ℝ))]; tauto

theorem V0SecondDeriv_at_zero : V0SecondDeriv 0 = 1 := by norm_num [V0SecondDeriv]
theorem V0SecondDeriv_at_one : V0SecondDeriv 1 = 4 := by norm_num [V0SecondDeriv]
theorem V0SecondDeriv_at_neg_one : V0SecondDeriv (-1) = 4 := by norm_num [V0SecondDeriv]

/-- Exponential decay rate `m_0 = √(V_0''(0)) = 1` at the saddle `X = 0`. -/
theorem decayRate_zero : Real.sqrt (V0SecondDeriv 0) = 1 := by
  rw [V0SecondDeriv_at_zero, Real.sqrt_one]

/-- Exponential decay rate `m_1 = √(V_0''(1)) = 2` at the saddle `X = 1`. -/
theorem decayRate_one : Real.sqrt (V0SecondDeriv 1) = 2 := by rw [V0SecondDeriv_at_one]; norm_num

/-- Exponential decay rate `m_{-1} = √(V_0''(-1)) = 2` at the saddle `X = -1`. -/
theorem decayRate_neg_one : Real.sqrt (V0SecondDeriv (-1)) = 2 := by
  rw [V0SecondDeriv_at_neg_one]; norm_num

/-! ## Exact inner heteroclinic profiles and tail asymptotics -/

/-- Exact forward heteroclinic profile `X(σ) = sgn / √(1 + C exp(-2σ))` connecting `0` to `sgn`. -/
def heteroclinicProfile (sgn C σ : ℝ) : ℝ := sgn / Real.sqrt (1 + C * Real.exp (-2 * σ))

/-- Conjugate momentum `P(σ) = -sgn * C exp(-2σ) / (1 + C exp(-2σ))^(3/2)` of
`heteroclinicProfile`. -/
def heteroclinicMomentum (sgn C σ : ℝ) : ℝ :=
  -sgn * C * Real.exp (-2 * σ) /
    ((1 + C * Real.exp (-2 * σ)) * Real.sqrt (1 + C * Real.exp (-2 * σ)))

/-- Reversed heteroclinic profile `X_rev(σ) = sgn / √(1 + C exp(2σ))` connecting `sgn` to `0`. -/
def heteroclinicReverseProfile (sgn C σ : ℝ) : ℝ := sgn / Real.sqrt (1 + C * Real.exp (2 * σ))

/-- Conjugate momentum of the reversed heteroclinic profile. -/
def heteroclinicReverseMomentum (sgn C σ : ℝ) : ℝ :=
  sgn * C * Real.exp (2 * σ) /
    ((1 + C * Real.exp (2 * σ)) * Real.sqrt (1 + C * Real.exp (2 * σ)))

theorem heteroclinicReverseProfile_eq (sgn C σ : ℝ) :
    heteroclinicReverseProfile sgn C σ = heteroclinicProfile sgn C (-σ) := by
  simp [heteroclinicReverseProfile, heteroclinicProfile]

theorem heteroclinicReverseMomentum_eq (sgn C σ : ℝ) :
    heteroclinicReverseMomentum sgn C σ = -heteroclinicMomentum sgn C (-σ) := by
  simp [heteroclinicReverseMomentum, heteroclinicMomentum]; ring

theorem heteroclinicMomentum_eq_rpow {sgn C σ : ℝ} (hu : 0 < 1 + C * Real.exp (-2 * σ)) :
    heteroclinicMomentum sgn C σ =
      -sgn * C * Real.exp (-2 * σ) / (1 + C * Real.exp (-2 * σ)) ^ (3 / 2 : ℝ) := by
  unfold heteroclinicMomentum
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one, Real.sqrt_eq_rpow]

theorem heteroclinicProfile_sq_eq_tanh {sgn C σ : ℝ} (hs : sgn ^ 2 = 1) (hC : 0 < C) :
    heteroclinicProfile sgn C σ ^ 2 = (1 + Real.tanh (σ - Real.log C / 2)) / 2 := by
  unfold heteroclinicProfile
  have hpos : 0 < 1 + C * Real.exp (-2 * σ) := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le, hs]
  set a := σ - Real.log C / 2
  have he : Real.exp (2 * a) = Real.exp (2 * σ) / C := by
    rw [show 2 * a = 2 * σ - Real.log C by ring, Real.exp_sub, Real.exp_log hC]
  have hth : Real.tanh a = (Real.exp (2 * σ) - C) / (Real.exp (2 * σ) + C) := by
    rw [Real.tanh_eq]
    have ha0 : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hmul : Real.exp a * Real.exp a = Real.exp (2 * a) := by rw [← Real.exp_add]; ring_nf
    have hinv : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have hC0 : C ≠ 0 := hC.ne'
    calc
      (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a))
        = ((Real.exp a - Real.exp (-a)) * Real.exp a) /
            ((Real.exp a + Real.exp (-a)) * Real.exp a) := (mul_div_mul_right _ _ ha0).symm
      _ = (Real.exp (2 * a) - 1) / (Real.exp (2 * a) + 1) := by
          rw [sub_mul, add_mul, hmul, hinv]
      _ = (Real.exp (2 * σ) - C) / (Real.exp (2 * σ) + C) := by rw [he]; field_simp
  rw [hth]
  have he2 : Real.exp (2 * σ) * Real.exp (-2 * σ) = 1 := by rw [← Real.exp_add]; simp
  have hd1 : Real.exp (2 * σ) + C ≠ 0 := by positivity
  have hd2 : 1 + C * Real.exp (-2 * σ) ≠ 0 := hpos.ne'
  rw [show (-2 * σ) = -(2 * σ) by ring, Real.exp_neg] at hd2 ⊢
  have he0 : Real.exp (2 * σ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp; ring

private lemma one_add_pos_of_pos {C σ : ℝ} (hC : 0 < C) : 0 < 1 + C * Real.exp (-2 * σ) := by
  positivity

private lemma one_add_reverse_pos_of_pos {C σ : ℝ} (hC : 0 < C) :
    0 < 1 + C * Real.exp (2 * σ) := by positivity

theorem one_add_initial_pos {X0 σ : ℝ} (hX0 : X0 ≠ 0) (hσ : 0 ≤ σ) :
    0 < 1 + (X0⁻¹ ^ 2 - 1) * Real.exp (-2 * σ) := by
  have hle : Real.exp (-2 * σ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < X0⁻¹ ^ 2 * Real.exp (-2 * σ) :=
    mul_pos (sq_pos_of_ne_zero (inv_ne_zero hX0)) (Real.exp_pos _)
  linarith

theorem one_add_terminal_pos {Xf σ : ℝ} (hXf : Xf ≠ 0) (hσ : σ ≤ 0) :
    0 < 1 + (Xf⁻¹ ^ 2 - 1) * Real.exp (2 * σ) := by
  simpa using one_add_initial_pos hXf (neg_nonneg.mpr hσ)

theorem heteroclinicProfile_at_zero_midpoint (sgn : ℝ) :
    heteroclinicProfile sgn 3 0 = sgn / 2 := by simp [heteroclinicProfile]; norm_num

theorem heteroclinicReverseProfile_at_zero_midpoint (sgn : ℝ) :
    heteroclinicReverseProfile sgn 3 0 = sgn / 2 := by simp [heteroclinicReverseProfile]; norm_num

theorem heteroclinicProfile_at_zero_of_C (sgn X0 : ℝ) :
    heteroclinicProfile sgn (X0⁻¹ ^ 2 - 1) 0 = sgn * |X0| := by
  unfold heteroclinicProfile
  simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
  rw [Real.sqrt_sq_eq_abs, abs_inv, div_inv_eq_mul]

theorem heteroclinicReverseProfile_at_zero_of_C (sgn Xf : ℝ) :
    heteroclinicReverseProfile sgn (Xf⁻¹ ^ 2 - 1) 0 = sgn * |Xf| := by
  rw [heteroclinicReverseProfile_eq, neg_zero]
  exact heteroclinicProfile_at_zero_of_C sgn Xf

theorem hasDerivAt_heteroclinicProfile {sgn C σ : ℝ}
    (hu : 0 < 1 + C * Real.exp (-2 * σ)) :
    HasDerivAt (heteroclinicProfile sgn C) (-heteroclinicMomentum sgn C σ) σ := by
  have hlin : HasDerivAt (fun x : ℝ => -2 * x) (-2) σ :=
    ((hasDerivAt_id σ).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hu_exp : HasDerivAt (fun x : ℝ => 1 + C * Real.exp (-2 * x))
      (-2 * C * Real.exp (-2 * σ)) σ :=
    ((hasDerivAt_const σ (1 : ℝ)).fun_add (((Real.hasDerivAt_exp (-2 * σ)).comp σ hlin).const_mul
      C)).congr_deriv (by ring)
  have hres := ((HasDerivAt.sqrt hu_exp hu.ne').inv (Real.sqrt_ne_zero'.mpr hu)).const_mul sgn
  refine (hres.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    simp [heteroclinicProfile, div_eq_mul_inv])).congr_deriv ?_
  unfold heteroclinicMomentum
  have hsqrt0 : Real.sqrt (1 + C * Real.exp (-2 * σ)) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq2 : Real.sqrt (1 + C * Real.exp (-2 * σ)) ^ 2 = 1 + C * Real.exp (-2 * σ) :=
    Real.sq_sqrt hu.le
  rw [hsq2]; field_simp

theorem neg_heteroclinicMomentum_eq_drift {sgn C σ : ℝ} (hs : sgn ^ 2 = 1)
    (hu : 0 < 1 + C * Real.exp (-2 * σ)) :
    -heteroclinicMomentum sgn C σ =
      heteroclinicProfile sgn C σ * (1 - heteroclinicProfile sgn C σ ^ 2) := by
  unfold heteroclinicMomentum heteroclinicProfile
  rw [div_pow, Real.sq_sqrt hu.le, hs, one_sub_div hu.ne', add_sub_cancel_left,
    div_mul_div_comm, mul_comm (Real.sqrt _)]
  ring

theorem hasDerivAt_heteroclinicProfile_deriv {sgn C σ : ℝ} (hs : sgn ^ 2 = 1)
    (hu : 0 < 1 + C * Real.exp (-2 * σ)) :
    HasDerivAt (fun x => -heteroclinicMomentum sgn C x)
      (V0Deriv (heteroclinicProfile sgn C σ)) σ := by
  have hev : ∀ᶠ x in nhds σ, 0 < 1 + C * Real.exp (-2 * x) :=
    (by fun_prop : Continuous fun x : ℝ => 1 + C * Real.exp (-2 * x)).continuousAt.eventually
      (Ioi_mem_nhds hu)
  have heq : (fun x => -heteroclinicMomentum sgn C x) =ᶠ[nhds σ]
      (fun x => heteroclinicProfile sgn C x * (1 - heteroclinicProfile sgn C x ^ 2)) :=
    hev.mono fun x hx => neg_heteroclinicMomentum_eq_drift hs hx
  have hX := hasDerivAt_heteroclinicProfile (sgn := sgn) (C := C) hu
  have hp : HasDerivAt (fun x => 1 - heteroclinicProfile sgn C x ^ 2)
      (-2 * heteroclinicProfile sgn C σ * (-heteroclinicMomentum sgn C σ)) σ :=
    ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hX.fun_pow 2)).congr_deriv (by ring)
  refine (hX.fun_mul hp).congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [neg_heteroclinicMomentum_eq_drift hs hu]; unfold V0Deriv; ring

theorem heteroclinicProfile_energy_eq_V0 {sgn C σ : ℝ} (hs : sgn ^ 2 = 1)
    (hu : 0 < 1 + C * Real.exp (-2 * σ)) :
    (-heteroclinicMomentum sgn C σ) ^ 2 / 2 = V0 (heteroclinicProfile sgn C σ) := by
  rw [neg_heteroclinicMomentum_eq_drift hs hu, V0]; ring

theorem hasDerivAt_heteroclinicReverseProfile {sgn C σ : ℝ}
    (hu : 0 < 1 + C * Real.exp (2 * σ)) :
    HasDerivAt (heteroclinicReverseProfile sgn C) (-heteroclinicReverseMomentum sgn C σ) σ := by
  have hu' : 0 < 1 + C * Real.exp (-2 * (-σ)) := by simpa using hu
  have hcomp := (hasDerivAt_heteroclinicProfile (sgn := sgn) (C := C) hu').comp σ
    (hasDerivAt_neg σ)
  change HasDerivAt (fun x => heteroclinicProfile sgn C (-x)) _ σ at hcomp
  rw [show (fun x => heteroclinicProfile sgn C (-x)) = heteroclinicReverseProfile sgn C from by
    funext x; exact (heteroclinicReverseProfile_eq sgn C x).symm] at hcomp
  refine hcomp.congr_deriv ?_; rw [heteroclinicReverseMomentum_eq]; ring

theorem neg_heteroclinicReverseMomentum_eq_drift {sgn C σ : ℝ} (hs : sgn ^ 2 = 1)
    (hu : 0 < 1 + C * Real.exp (2 * σ)) :
    -heteroclinicReverseMomentum sgn C σ =
      -(heteroclinicReverseProfile sgn C σ * (1 - heteroclinicReverseProfile sgn C σ ^ 2)) := by
  have hu' : 0 < 1 + C * Real.exp (-2 * (-σ)) := by simpa using hu
  rw [heteroclinicReverseMomentum_eq, neg_neg, heteroclinicReverseProfile_eq]
  linarith [neg_heteroclinicMomentum_eq_drift hs hu']

theorem hasDerivAt_heteroclinicReverseProfile_deriv {sgn C σ : ℝ} (hs : sgn ^ 2 = 1)
    (hu : 0 < 1 + C * Real.exp (2 * σ)) :
    HasDerivAt (fun x => -heteroclinicReverseMomentum sgn C x)
      (V0Deriv (heteroclinicReverseProfile sgn C σ)) σ := by
  have hu' : 0 < 1 + C * Real.exp (-2 * (-σ)) := by simpa using hu
  have hcomp := ((hasDerivAt_heteroclinicProfile_deriv (sgn := sgn) (C := C) hs hu').comp σ
    (hasDerivAt_neg σ)).neg
  change HasDerivAt (fun x => -(-heteroclinicMomentum sgn C (-x))) _ σ at hcomp
  rw [show (fun x => -(-heteroclinicMomentum sgn C (-x))) =
      fun x => -heteroclinicReverseMomentum sgn C x from by
    funext x; rw [heteroclinicReverseMomentum_eq, neg_neg]] at hcomp
  refine hcomp.congr_deriv ?_; rw [heteroclinicReverseProfile_eq]; ring

theorem heteroclinicReverseProfile_energy_eq_V0 {sgn C σ : ℝ} (hs : sgn ^ 2 = 1)
    (hu : 0 < 1 + C * Real.exp (2 * σ)) :
    (-heteroclinicReverseMomentum sgn C σ) ^ 2 / 2 =
      V0 (heteroclinicReverseProfile sgn C σ) := by
  rw [neg_heteroclinicReverseMomentum_eq_drift hs hu, V0]; ring

/-! ### `[V_1]` jump terms and asymptotic tail limits -/

/-- Jump `[V_1] = V_1(X^+) - V_1(X^-)` across a heteroclinic transition from `X^-` to `X^+`. -/
def bracketV1 (Xc Xminus Xplus : ℝ) : ℝ := V1 Xc Xplus - V1 Xc Xminus

theorem bracketV1_negOneToZero (Xc : ℝ) : bracketV1 Xc (-1) 0 = -Xc - 1 / 2 := by
  unfold bracketV1 V1; ring
theorem bracketV1_zeroToOne (Xc : ℝ) : bracketV1 Xc 0 1 = -Xc + 1 / 2 := by
  unfold bracketV1 V1; ring
theorem bracketV1_zeroToNegOne (Xc : ℝ) : bracketV1 Xc 0 (-1) = Xc + 1 / 2 := by
  unfold bracketV1 V1; ring
theorem bracketV1_oneToZero (Xc : ℝ) : bracketV1 Xc 1 0 = Xc - 1 / 2 := by unfold bracketV1 V1; ring

private theorem tendsto_exp_neg_two_atTop :
    Tendsto (fun σ : ℝ => Real.exp (-2 * σ)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))

private theorem tendsto_exp_two_atBot : Tendsto (fun σ : ℝ => Real.exp (2 * σ)) atBot (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))

private theorem tendsto_exp_two_mul_one_sub_inv_sqrt (C : ℝ) :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * (1 - 1 / Real.sqrt (1 + C * Real.exp (-2 * σ))))
      atTop (nhds (C / 2)) := by
  have hu : Tendsto (fun σ : ℝ => 1 + C * Real.exp (-2 * σ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_exp_neg_two_atTop.const_mul C)
  have hev : ∀ᶠ σ in atTop, 0 < 1 + C * Real.exp (-2 * σ) := hu.eventually (Ioi_mem_nhds one_pos)
  have hs : Tendsto (fun σ : ℝ => Real.sqrt (1 + C * Real.exp (-2 * σ))) atTop (nhds 1) := by
    simpa using hu.sqrt
  have hden : Tendsto (fun σ : ℝ => Real.sqrt (1 + C * Real.exp (-2 * σ)) *
      (Real.sqrt (1 + C * Real.exp (-2 * σ)) + 1)) atTop (nhds 2) := by
    convert hs.mul (hs.add (tendsto_const_nhds (x := (1 : ℝ)))) using 2; norm_num
  have hlim : Tendsto (fun σ : ℝ => C / (Real.sqrt (1 + C * Real.exp (-2 * σ)) *
      (Real.sqrt (1 + C * Real.exp (-2 * σ)) + 1))) atTop (nhds (C / 2)) :=
    tendsto_const_nhds.div hden two_ne_zero
  refine hlim.congr' (hev.mono fun σ hσ => ?_)
  set r := Real.sqrt (1 + C * Real.exp (-2 * σ))
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hrsq : r ^ 2 = 1 + C * Real.exp (-2 * σ) := Real.sq_sqrt hσ.le
  have hr1 : r + 1 ≠ 0 := by linarith [Real.sqrt_pos.mpr hσ]
  have he2 : Real.exp (2 * σ) * Real.exp (-2 * σ) = 1 := by rw [← Real.exp_add]; simp
  rw [show C / (r * (r + 1)) = (C * (Real.exp (2 * σ) * Real.exp (-2 * σ))) / (r * (r + 1)) by
      rw [he2, mul_one],
    show (C * (Real.exp (2 * σ) * Real.exp (-2 * σ))) / (r * (r + 1)) =
      Real.exp (2 * σ) * ((r ^ 2 - 1) / (r * (r + 1))) by rw [hrsq]; ring,
    show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, mul_div_mul_right _ _ hr1, sub_div, div_self hr0]

private theorem tendsto_exp_neg_div_sqrt {C : ℝ} (hC : 0 < C) :
    Tendsto (fun σ : ℝ => Real.exp (-σ) / Real.sqrt (1 + C * Real.exp (-2 * σ)))
      atBot (nhds (1 / Real.sqrt C)) := by
  have heq : (fun σ : ℝ => Real.exp (-σ) / Real.sqrt (1 + C * Real.exp (-2 * σ))) =
      (fun σ : ℝ => 1 / Real.sqrt (Real.exp (2 * σ) + C)) := by
    funext σ
    have h1 : 1 + C * Real.exp (-2 * σ) = Real.exp (-σ) ^ 2 * (Real.exp (2 * σ) + C) := by
      have ha : Real.exp (-σ) ^ 2 = Real.exp (-2 * σ) := by rw [← Real.exp_nat_mul]; ring_nf
      have hb : Real.exp (-2 * σ) * Real.exp (2 * σ) = 1 := by rw [← Real.exp_add]; simp
      rw [ha, mul_add, hb, mul_comm C]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    have he0 : Real.exp (-σ) ≠ 0 := (Real.exp_pos (-σ)).ne'
    have hs0 : Real.sqrt (Real.exp (2 * σ) + C) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [heq]
  exact tendsto_const_nhds.div (by simpa using (tendsto_exp_two_atBot.add tendsto_const_nhds).sqrt)
    (Real.sqrt_pos.mpr hC).ne'

private theorem tendsto_heteroclinicProfile_atTop (sgn C : ℝ) :
    Tendsto (heteroclinicProfile sgn C) atTop (nhds sgn) := by
  have hu : Tendsto (fun σ : ℝ => 1 + C * Real.exp (-2 * σ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_exp_neg_two_atTop.const_mul C)
  have hlim : Tendsto (fun σ : ℝ => sgn / Real.sqrt (1 + C * Real.exp (-2 * σ))) atTop
      (nhds (sgn / Real.sqrt 1)) := (tendsto_const_nhds (x := sgn)).div hu.sqrt (by norm_num)
  rw [Real.sqrt_one, div_one] at hlim
  exact hlim

private theorem tendsto_heteroclinicProfile_atBot {sgn C : ℝ} (hC : 0 < C) :
    Tendsto (heteroclinicProfile sgn C) atBot (nhds 0) := by
  have heq : heteroclinicProfile sgn C =
      fun σ => sgn * Real.exp σ * (Real.exp (-σ) / Real.sqrt (1 + C * Real.exp (-2 * σ))) := by
    funext σ
    have hmul : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
    calc
      heteroclinicProfile sgn C σ = sgn * 1 / Real.sqrt (1 + C * Real.exp (-2 * σ)) := by
        simp [heteroclinicProfile]
      _ = sgn * (Real.exp σ * Real.exp (-σ)) / Real.sqrt (1 + C * Real.exp (-2 * σ)) := by
        rw [hmul]
      _ = sgn * Real.exp σ * (Real.exp (-σ) / Real.sqrt (1 + C * Real.exp (-2 * σ))) := by ring
  rw [heq]; simpa using (Real.tendsto_exp_atBot.const_mul sgn).mul (tendsto_exp_neg_div_sqrt hC)

/-- Internal layer `-1 → 0`: left tail amplitude `γ^L = 3 / 2`. -/
theorem tendsto_negOneToZero_left :
    Tendsto (fun σ : ℝ => Real.exp (-2 * σ) * (heteroclinicReverseProfile (-1) 3 σ - (-1)))
      atBot (nhds (3 / 2 : ℝ)) := by
  refine ((tendsto_exp_two_mul_one_sub_inv_sqrt 3).comp tendsto_neg_atBot_atTop).congr fun σ => ?_
  simp [heteroclinicReverseProfile]; ring

/-- Internal layer `-1 → 0`: right tail amplitude `γ^R = 1 / √3`. -/
theorem tendsto_negOneToZero_right :
    Tendsto (fun σ : ℝ => Real.exp (1 * σ) * (0 - heteroclinicReverseProfile (-1) 3 σ))
      atTop (nhds (1 / Real.sqrt 3)) := by
  refine ((tendsto_exp_neg_div_sqrt (by norm_num : (0 : ℝ) < 3)).comp
    tendsto_neg_atTop_atBot).congr fun σ => ?_
  simp [heteroclinicReverseProfile]; ring

/-- Internal layer `0 → +1`: left tail amplitude `γ^L = 1 / √3`. -/
theorem tendsto_zeroToOne_left :
    Tendsto (fun σ : ℝ => Real.exp (-1 * σ) * (heteroclinicProfile 1 3 σ - 0))
      atBot (nhds (1 / Real.sqrt 3)) := by
  refine (tendsto_exp_neg_div_sqrt (by norm_num : (0 : ℝ) < 3)).congr fun σ => ?_
  simp [heteroclinicProfile, div_eq_mul_inv]

/-- Internal layer `0 → +1`: right tail amplitude `γ^R = 3 / 2`. -/
theorem tendsto_zeroToOne_right :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * (1 - heteroclinicProfile 1 3 σ))
      atTop (nhds (3 / 2 : ℝ)) := by
  simpa [heteroclinicProfile] using tendsto_exp_two_mul_one_sub_inv_sqrt 3

/-- Internal layer `0 → -1`: left tail amplitude `γ^L = -1 / √3`. -/
theorem tendsto_zeroToNegOne_left :
    Tendsto (fun σ : ℝ => Real.exp (-1 * σ) * (heteroclinicProfile (-1) 3 σ - 0))
      atBot (nhds (-(1 / Real.sqrt 3))) := by
  refine tendsto_zeroToOne_left.neg.congr fun σ => ?_; simp [heteroclinicProfile]; ring

/-- Internal layer `0 → -1`: right tail amplitude `γ^R = -3 / 2`. -/
theorem tendsto_zeroToNegOne_right :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * (-1 - heteroclinicProfile (-1) 3 σ))
      atTop (nhds (-(3 / 2 : ℝ))) := by
  refine tendsto_zeroToOne_right.neg.congr fun σ => ?_; simp [heteroclinicProfile]; ring

/-- Internal layer `+1 → 0`: left tail amplitude `γ^L = -3 / 2`. -/
theorem tendsto_oneToZero_left :
    Tendsto (fun σ : ℝ => Real.exp (-2 * σ) * (heteroclinicReverseProfile 1 3 σ - 1))
      atBot (nhds (-(3 / 2 : ℝ))) := by
  refine tendsto_negOneToZero_left.neg.congr fun σ => ?_; simp [heteroclinicReverseProfile]; ring

/-- Internal layer `+1 → 0`: right tail amplitude `γ^R = -1 / √3`. -/
theorem tendsto_oneToZero_right :
    Tendsto (fun σ : ℝ => Real.exp (1 * σ) * (0 - heteroclinicReverseProfile 1 3 σ))
      atTop (nhds (-(1 / Real.sqrt 3))) := by
  refine tendsto_negOneToZero_right.neg.congr fun σ => ?_; simp [heteroclinicReverseProfile]; ring

private lemma tendsto_negOneToZero_atTop :
    Tendsto (fun σ : ℝ => heteroclinicReverseProfile (-1) 3 σ) atTop (nhds 0) :=
  ((tendsto_heteroclinicProfile_atBot (sgn := (-1 : ℝ)) (by norm_num : (0 : ℝ) < 3)).comp
    tendsto_neg_atTop_atBot).congr fun σ => by simp [heteroclinicReverseProfile_eq]

/-- Derivative tail of `-1 → 0` as `σ → +∞`: `e^σ X'(σ) → 1 / √3`. -/
theorem tendsto_negOneToZero_deriv_right :
    Tendsto (fun σ : ℝ => Real.exp (1 * σ) * (-heteroclinicReverseMomentum (-1) 3 σ))
      atTop (nhds (1 * (1 / Real.sqrt 3))) := by
  have hfac : Tendsto (fun σ : ℝ =>
      1 - heteroclinicReverseProfile (-1) 3 σ ^ 2) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_negOneToZero_atTop.pow 2)
  have hmul : Tendsto (fun σ : ℝ =>
      (Real.exp (1 * σ) * (0 - heteroclinicReverseProfile (-1) 3 σ)) *
        (1 - heteroclinicReverseProfile (-1) 3 σ ^ 2)) atTop (nhds (1 * (1 / Real.sqrt 3))) := by
    simpa [mul_comm] using tendsto_negOneToZero_right.mul hfac
  refine hmul.congr fun σ => ?_
  rw [neg_heteroclinicReverseMomentum_eq_drift (by norm_num)
    (one_add_reverse_pos_of_pos (by norm_num))]
  ring

/-- Second-derivative tail of `-1 → 0` as `σ → +∞`: `e^σ X''(σ) → -1 / √3`. -/
theorem tendsto_negOneToZero_secondDeriv_right :
    Tendsto (fun σ : ℝ => Real.exp (1 * σ) * V0Deriv (heteroclinicReverseProfile (-1) 3 σ))
      atTop (nhds (-(1 ^ 2) * (1 / Real.sqrt 3))) := by
  have hfac : Tendsto (fun σ : ℝ => (1 - heteroclinicReverseProfile (-1) 3 σ ^ 2) *
      (1 - 3 * heteroclinicReverseProfile (-1) 3 σ ^ 2)) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_negOneToZero_atTop.pow 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_negOneToZero_atTop.pow 2).const_mul 3))
  have hmul : Tendsto (fun σ : ℝ =>
      -(Real.exp (1 * σ) * (0 - heteroclinicReverseProfile (-1) 3 σ)) *
        ((1 - heteroclinicReverseProfile (-1) 3 σ ^ 2) *
          (1 - 3 * heteroclinicReverseProfile (-1) 3 σ ^ 2)))
      atTop (nhds (-(1 ^ 2) * (1 / Real.sqrt 3))) := by
    simpa using (tendsto_negOneToZero_right.neg).mul hfac
  refine hmul.congr fun σ => ?_; unfold V0Deriv; ring

/-- Derivative tail of `0 → +1` as `σ → -∞`: `e^{-σ} X'(σ) → 1 / √3`. -/
theorem tendsto_zeroToOne_deriv_left :
    Tendsto (fun σ : ℝ => Real.exp (-1 * σ) * (-heteroclinicMomentum 1 3 σ))
      atBot (nhds (1 * (1 / Real.sqrt 3))) := by
  have hX := tendsto_heteroclinicProfile_atBot (sgn := (1 : ℝ)) (by norm_num : (0 : ℝ) < 3)
  have hfac : Tendsto (fun σ : ℝ => 1 - heteroclinicProfile 1 3 σ ^ 2) atBot (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hX.pow 2)
  have hmul : Tendsto (fun σ : ℝ => (Real.exp (-1 * σ) * (heteroclinicProfile 1 3 σ - 0)) *
      (1 - heteroclinicProfile 1 3 σ ^ 2)) atBot (nhds (1 * (1 / Real.sqrt 3))) := by
    simpa using tendsto_zeroToOne_left.mul hfac
  refine hmul.congr fun σ => ?_
  rw [neg_heteroclinicMomentum_eq_drift (by norm_num) (one_add_pos_of_pos (by norm_num))]; ring

/-- Derivative tail of `0 → +1` as `σ → +∞`: `e^{2σ} X'(σ) → 2 * (3 / 2) = 3`. -/
theorem tendsto_zeroToOne_deriv_right :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * (-heteroclinicMomentum 1 3 σ))
      atTop (nhds (2 * (3 / 2 : ℝ))) := by
  have hX := tendsto_heteroclinicProfile_atTop 1 3
  have hfac : Tendsto (fun σ : ℝ =>
      heteroclinicProfile 1 3 σ * (1 + heteroclinicProfile 1 3 σ)) atTop (nhds 2) := by
    convert hX.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hX) using 2; norm_num
  have hmul : Tendsto (fun σ : ℝ => (Real.exp (2 * σ) * (1 - heteroclinicProfile 1 3 σ)) *
      (heteroclinicProfile 1 3 σ * (1 + heteroclinicProfile 1 3 σ)))
      atTop (nhds (2 * (3 / 2 : ℝ))) := by
    simpa [mul_comm] using tendsto_zeroToOne_right.mul hfac
  refine hmul.congr fun σ => ?_
  rw [neg_heteroclinicMomentum_eq_drift (by norm_num) (one_add_pos_of_pos (by norm_num))]; ring

/-- Second-derivative tail of `0 → +1` as `σ → +∞`: `e^{2σ} X''(σ) → -2^2 * (3 / 2) = -6`. -/
theorem tendsto_zeroToOne_secondDeriv_right :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * V0Deriv (heteroclinicProfile 1 3 σ))
      atTop (nhds (-(2 ^ 2) * (3 / 2 : ℝ))) := by
  have hX := tendsto_heteroclinicProfile_atTop 1 3
  have hfac : Tendsto (fun σ : ℝ => heteroclinicProfile 1 3 σ * (1 + heteroclinicProfile 1 3 σ) *
      (1 - 3 * heteroclinicProfile 1 3 σ ^ 2)) atTop (nhds (-4)) := by
    convert (hX.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hX)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hX.pow 2).const_mul 3)) using 2; norm_num
  have hlim : Tendsto (fun σ : ℝ => (Real.exp (2 * σ) * (1 - heteroclinicProfile 1 3 σ)) *
      (heteroclinicProfile 1 3 σ * (1 + heteroclinicProfile 1 3 σ) *
        (1 - 3 * heteroclinicProfile 1 3 σ ^ 2))) atTop (nhds (-(2 ^ 2) * (3 / 2 : ℝ))) := by
    convert tendsto_zeroToOne_right.mul hfac using 2; ring
  refine hlim.congr fun σ => ?_; unfold V0Deriv; ring

/-! ### Initial and terminal layer matching and tail amplitudes -/

theorem initial_toOne_at_zero {X0 : ℝ} (hX0 : 0 < X0) :
    heteroclinicProfile 1 (X0⁻¹ ^ 2 - 1) 0 = X0 := by
  rw [heteroclinicProfile_at_zero_of_C 1 X0, abs_of_pos hX0, one_mul]

/-- Initial layer `X_0 → +1` (`X_0 ≠ 0`): right tail amplitude `(1 - X_0^2) / (2 * X_0^2)`. -/
theorem tendsto_initial_toOne_right {X0 : ℝ} (hX0 : X0 ≠ 0) :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * (1 - heteroclinicProfile 1 (X0⁻¹ ^ 2 - 1) σ))
      atTop (nhds ((1 - X0 ^ 2) / (2 * X0 ^ 2))) := by
  rw [← show (X0⁻¹ ^ 2 - 1) / 2 = (1 - X0 ^ 2) / (2 * X0 ^ 2) by field_simp]
  simpa only [heteroclinicProfile, one_div] using
    tendsto_exp_two_mul_one_sub_inv_sqrt (X0⁻¹ ^ 2 - 1)

theorem initial_toNegOne_at_zero {X0 : ℝ} (hX0 : X0 < 0) :
    heteroclinicProfile (-1) (X0⁻¹ ^ 2 - 1) 0 = X0 := by
  rw [heteroclinicProfile_at_zero_of_C (-1) X0, abs_of_neg hX0]; ring

/-- Initial layer `X_0 → -1` (`X_0 ≠ 0`): right tail amplitude `-(1 - X_0^2) / (2 * X_0^2)`. -/
theorem tendsto_initial_toNegOne_right {X0 : ℝ} (hX0 : X0 ≠ 0) :
    Tendsto (fun σ : ℝ => Real.exp (2 * σ) * (-1 - heteroclinicProfile (-1) (X0⁻¹ ^ 2 - 1) σ))
      atTop (nhds (-((1 - X0 ^ 2) / (2 * X0 ^ 2)))) := by
  refine (tendsto_initial_toOne_right hX0).neg.congr fun σ => ?_; simp [heteroclinicProfile]; ring

private lemma inv_sqrt_C_eq {X0 : ℝ} (hpos : 0 < |X0|) (hlt : |X0| < 1) :
    1 / Real.sqrt (X0⁻¹ ^ 2 - 1) = |X0| / Real.sqrt (1 - X0 ^ 2) := by
  have hX0 : X0 ≠ 0 := abs_pos.mp hpos
  have hsq : X0 ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg X0]
  have hC : X0⁻¹ ^ 2 - 1 = (1 - X0 ^ 2) / |X0| ^ 2 := by rw [sq_abs]; field_simp
  rw [hC, Real.sqrt_div (sub_nonneg.mpr hsq.le), Real.sqrt_sq hpos.le]; field_simp

private lemma C_pos_of_abs_lt_one {X0 : ℝ} (hpos : 0 < |X0|) (hlt : |X0| < 1) :
    0 < X0⁻¹ ^ 2 - 1 := by
  have hX0 : X0 ≠ 0 := abs_pos.mp hpos
  have hsq : X0 ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg X0]
  have h1 : 1 < X0⁻¹ ^ 2 := by rw [inv_pow]; exact (one_lt_inv₀ (sq_pos_of_ne_zero hX0)).mpr hsq
  linarith

theorem initial_toZeroPos_at_zero {X0 : ℝ} (hX0 : 0 < X0) :
    heteroclinicReverseProfile 1 (X0⁻¹ ^ 2 - 1) 0 = X0 := by
  rw [heteroclinicReverseProfile_at_zero_of_C 1 X0, abs_of_pos hX0, one_mul]

/-- Initial layer `X_0 → 0^+` (`0 < X_0 < 1`): right tail amplitude `-X_0 / √(1 - X_0^2)`. -/
theorem tendsto_initial_toZeroPos_right {X0 : ℝ} (h0 : 0 < X0) (h1 : X0 < 1) :
    Tendsto (fun σ : ℝ =>
      Real.exp (1 * σ) * (0 - heteroclinicReverseProfile 1 (X0⁻¹ ^ 2 - 1) σ))
      atTop (nhds (-X0 / Real.sqrt (1 - X0 ^ 2))) := by
  have hpos : 0 < |X0| := abs_pos.mpr h0.ne'
  have hlt : |X0| < 1 := by rwa [abs_of_pos h0]
  have hcomp := (tendsto_exp_neg_div_sqrt (C_pos_of_abs_lt_one hpos hlt)).neg.comp
    tendsto_neg_atTop_atBot
  rw [inv_sqrt_C_eq hpos hlt, abs_of_pos h0, ← neg_div] at hcomp
  refine hcomp.congr fun σ => ?_; simp [heteroclinicReverseProfile]; ring

theorem initial_toZeroNeg_at_zero {X0 : ℝ} (hX0 : X0 < 0) :
    heteroclinicReverseProfile (-1) (X0⁻¹ ^ 2 - 1) 0 = X0 := by
  rw [heteroclinicReverseProfile_at_zero_of_C (-1) X0, abs_of_neg hX0]; ring

/-- Initial layer `X_0 → 0^-` (`-1 < X_0 < 0`): right tail amplitude `|X_0| / √(1 - X_0^2)`. -/
theorem tendsto_initial_toZeroNeg_right {X0 : ℝ} (hneg1 : -1 < X0) (h0 : X0 < 0) :
    Tendsto (fun σ : ℝ =>
      Real.exp (1 * σ) * (0 - heteroclinicReverseProfile (-1) (X0⁻¹ ^ 2 - 1) σ))
      atTop (nhds (|X0| / Real.sqrt (1 - X0 ^ 2))) := by
  have hpos : 0 < |X0| := abs_pos.mpr h0.ne
  have hlt : |X0| < 1 := abs_lt.mpr ⟨hneg1, by linarith⟩
  have hcomp := (tendsto_exp_neg_div_sqrt (C_pos_of_abs_lt_one hpos hlt)).comp
    tendsto_neg_atTop_atBot
  rw [inv_sqrt_C_eq hpos hlt] at hcomp
  refine hcomp.congr fun σ => ?_; simp [heteroclinicReverseProfile]; ring

theorem terminal_fromOne_at_zero {Xf : ℝ} (hXf : 0 < Xf) :
    heteroclinicReverseProfile 1 (Xf⁻¹ ^ 2 - 1) 0 = Xf := initial_toZeroPos_at_zero hXf

/-- Terminal layer `+1 → X_f` (`X_f ≠ 0`): left tail amplitude `-(1 - X_f^2) / (2 * X_f^2)`. -/
theorem tendsto_terminal_fromOne_left {Xf : ℝ} (hXf : Xf ≠ 0) :
    Tendsto (fun σ : ℝ =>
      Real.exp (-2 * σ) * (heteroclinicReverseProfile 1 (Xf⁻¹ ^ 2 - 1) σ - 1))
      atBot (nhds (-((1 - Xf ^ 2) / (2 * Xf ^ 2)))) := by
  refine ((tendsto_initial_toOne_right hXf).neg.comp tendsto_neg_atBot_atTop).congr fun σ => ?_
  simp [heteroclinicReverseProfile, heteroclinicProfile]; ring

theorem terminal_fromNegOne_at_zero {Xf : ℝ} (hXf : Xf < 0) :
    heteroclinicReverseProfile (-1) (Xf⁻¹ ^ 2 - 1) 0 = Xf := initial_toZeroNeg_at_zero hXf

/-- Terminal layer `-1 → X_f` (`X_f ≠ 0`): left tail amplitude `(1 - X_f^2) / (2 * X_f^2)`. -/
theorem tendsto_terminal_fromNegOne_left {Xf : ℝ} (hXf : Xf ≠ 0) :
    Tendsto (fun σ : ℝ =>
      Real.exp (-2 * σ) * (heteroclinicReverseProfile (-1) (Xf⁻¹ ^ 2 - 1) σ - (-1)))
      atBot (nhds ((1 - Xf ^ 2) / (2 * Xf ^ 2))) := by
  have h := (tendsto_initial_toNegOne_right hXf).neg.comp tendsto_neg_atBot_atTop
  rw [neg_neg] at h
  refine h.congr fun σ => ?_; simp [heteroclinicReverseProfile, heteroclinicProfile]; ring

theorem terminal_fromZeroPos_at_zero {Xf : ℝ} (hXf : 0 < Xf) :
    heteroclinicProfile 1 (Xf⁻¹ ^ 2 - 1) 0 = Xf := initial_toOne_at_zero hXf

/-- Terminal layer `0 → X_f^+` (`0 < X_f < 1`): left tail amplitude `X_f / √(1 - X_f^2)`. -/
theorem tendsto_terminal_fromZeroPos_left {Xf : ℝ} (h0 : 0 < Xf) (h1 : Xf < 1) :
    Tendsto (fun σ : ℝ => Real.exp (-1 * σ) * (heteroclinicProfile 1 (Xf⁻¹ ^ 2 - 1) σ - 0))
      atBot (nhds (Xf / Real.sqrt (1 - Xf ^ 2))) := by
  have hpos : 0 < |Xf| := abs_pos.mpr h0.ne'
  have hlt : |Xf| < 1 := by rwa [abs_of_pos h0]
  have h := tendsto_exp_neg_div_sqrt (C_pos_of_abs_lt_one hpos hlt)
  rw [inv_sqrt_C_eq hpos hlt, abs_of_pos h0] at h
  refine h.congr fun σ => ?_; simp [heteroclinicProfile, div_eq_mul_inv]

theorem terminal_fromZeroNeg_at_zero {Xf : ℝ} (hXf : Xf < 0) :
    heteroclinicProfile (-1) (Xf⁻¹ ^ 2 - 1) 0 = Xf := initial_toNegOne_at_zero hXf

/-- Terminal layer `0 → X_f^-` (`-1 < X_f < 0`): left tail amplitude `-|X_f| / √(1 - X_f^2)`. -/
theorem tendsto_terminal_fromZeroNeg_left {Xf : ℝ} (hneg1 : -1 < Xf) (h0 : Xf < 0) :
    Tendsto (fun σ : ℝ => Real.exp (-1 * σ) * (heteroclinicProfile (-1) (Xf⁻¹ ^ 2 - 1) σ - 0))
      atBot (nhds (-|Xf| / Real.sqrt (1 - Xf ^ 2))) := by
  have hpos : 0 < |Xf| := abs_pos.mpr h0.ne
  have hlt : |Xf| < 1 := abs_lt.mpr ⟨hneg1, by linarith⟩
  have h := (tendsto_exp_neg_div_sqrt (C_pos_of_abs_lt_one hpos hlt)).neg
  rw [inv_sqrt_C_eq hpos hlt, ← neg_div] at h
  refine h.congr fun σ => ?_; simp [heteroclinicProfile, div_eq_mul_inv]

/-! ## Front interaction projection identity -/

/-- Projection integrand `[X_{i+1}'' - V_0''(X_i)(X_{i+1} - X^*)] X_i'`. -/
def projectionIntegrand (X_i dX_i X_next ddX_next : ℝ → ℝ) (X_star σ : ℝ) : ℝ :=
  (ddX_next σ - V0SecondDeriv (X_i σ) * (X_next σ - X_star)) * dX_i σ

/-- Exact antiderivative / boundary evaluation term
`X_i' X_{i+1}' - X_i'' (X_{i+1} - X^*)`. -/
def projectionBoundaryTerm (dX_i ddX_i X_next dX_next : ℝ → ℝ) (X_star σ : ℝ) : ℝ :=
  dX_i σ * dX_next σ - ddX_i σ * (X_next σ - X_star)

theorem hasDerivAt_projectionBoundaryTerm
    {X_i dX_i ddX_i X_next dX_next ddX_next : ℝ → ℝ} {X_star σ : ℝ}
    (hddX_i : HasDerivAt dX_i (ddX_i σ) σ)
    (hdddX_i : HasDerivAt ddX_i (V0SecondDeriv (X_i σ) * dX_i σ) σ)
    (hdX_next : HasDerivAt X_next (dX_next σ) σ)
    (hddX_next : HasDerivAt dX_next (ddX_next σ) σ) :
    HasDerivAt (projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star)
      (projectionIntegrand X_i dX_i X_next ddX_next X_star σ) σ :=
  ((hddX_i.fun_mul hddX_next).fun_sub (hdddX_i.fun_mul (hdX_next.sub_const X_star))).congr_deriv
    (by unfold projectionIntegrand; ring)

theorem intervalIntegral_projection_eq_sub
    {X_i dX_i ddX_i X_next dX_next ddX_next : ℝ → ℝ} {X_star L σ0 : ℝ}
    (hX_i : Continuous X_i) (hdX_i_cont : Continuous dX_i)
    (hX_next_cont : Continuous X_next) (hddX_next_cont : Continuous ddX_next)
    (hdX_i : ∀ σ, HasDerivAt X_i (dX_i σ) σ) (hddX_i : ∀ σ, HasDerivAt dX_i (ddX_i σ) σ)
    (hode_i : ∀ σ, ddX_i σ = V0Deriv (X_i σ))
    (hdX_next : ∀ σ, HasDerivAt X_next (dX_next σ) σ)
    (hddX_next : ∀ σ, HasDerivAt dX_next (ddX_next σ) σ) :
    ∫ σ in L..σ0, projectionIntegrand X_i dX_i X_next ddX_next X_star σ =
      projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star σ0 -
        projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star L := by
  have hdddX_i : ∀ σ, HasDerivAt ddX_i (V0SecondDeriv (X_i σ) * dX_i σ) σ := fun σ =>
    ((hasDerivAt_V0Deriv (X_i σ)).comp σ (hdX_i σ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => hode_i x)
  have hint : IntervalIntegrable
      (projectionIntegrand X_i dX_i X_next ddX_next X_star) volume L σ0 := by
    refine Continuous.intervalIntegrable ?_ L σ0; unfold projectionIntegrand V0SecondDeriv; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => hasDerivAt_projectionBoundaryTerm (hddX_i σ) (hdddX_i σ)
      (hdX_next σ) (hddX_next σ)) hint

theorem tendsto_intervalIntegral_projection_atBot
    {X_i dX_i ddX_i X_next dX_next ddX_next : ℝ → ℝ} {X_star σ0 : ℝ}
    (hX_i : Continuous X_i) (hdX_i_cont : Continuous dX_i)
    (hX_next_cont : Continuous X_next) (hddX_next_cont : Continuous ddX_next)
    (hdX_i : ∀ σ, HasDerivAt X_i (dX_i σ) σ) (hddX_i : ∀ σ, HasDerivAt dX_i (ddX_i σ) σ)
    (hode_i : ∀ σ, ddX_i σ = V0Deriv (X_i σ))
    (hdX_next : ∀ σ, HasDerivAt X_next (dX_next σ) σ)
    (hddX_next : ∀ σ, HasDerivAt dX_next (ddX_next σ) σ)
    (hleft : Tendsto (projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star) atBot (nhds 0)) :
    Tendsto (fun L => ∫ σ in L..σ0, projectionIntegrand X_i dX_i X_next ddX_next X_star σ)
      atBot (nhds (projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star σ0)) := by
  have hsub : ∀ L, ∫ σ in L..σ0, projectionIntegrand X_i dX_i X_next ddX_next X_star σ =
      projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star σ0 -
        projectionBoundaryTerm dX_i ddX_i X_next dX_next X_star L := fun L =>
    intervalIntegral_projection_eq_sub hX_i hdX_i_cont hX_next_cont hddX_next_cont
      hdX_i hddX_i hode_i hdX_next hddX_next
  simp_rw [hsub]; simpa using (tendsto_const_nhds.sub hleft)

theorem intervalIntegral_V1_rhs {X_i dX_i : ℝ → ℝ} (κ Xc L σ0 : ℝ)
    (hX_i : Continuous X_i) (hdX_i_cont : Continuous dX_i)
    (hdX_i : ∀ σ, HasDerivAt X_i (dX_i σ) σ) :
    κ * ∫ σ in L..σ0, V1Deriv Xc (X_i σ) * dX_i σ =
      κ * (V1 Xc (X_i σ0) - V1 Xc (X_i L)) := by
  have hint : IntervalIntegrable (fun σ => V1Deriv Xc (X_i σ) * dX_i σ) volume L σ0 := by
    refine Continuous.intervalIntegrable ?_ L σ0; unfold V1Deriv; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => (hasDerivAt_V1 Xc (X_i σ)).comp σ (hdX_i σ)) hint]
  simp only [Function.comp_apply]

theorem tendsto_intervalIntegral_V1_rhs_atBot {X_i dX_i : ℝ → ℝ}
    (κ Xc Xminus σ0 : ℝ) (hX_i : Continuous X_i) (hdX_i_cont : Continuous dX_i)
    (hdX_i : ∀ σ, HasDerivAt X_i (dX_i σ) σ)
    (hX_left : Tendsto X_i atBot (nhds Xminus)) :
    Tendsto (fun L => κ * ∫ σ in L..σ0, V1Deriv Xc (X_i σ) * dX_i σ)
      atBot (nhds (κ * (V1 Xc (X_i σ0) - V1 Xc Xminus))) := by
  have hsub : ∀ L, κ * ∫ σ in L..σ0, V1Deriv Xc (X_i σ) * dX_i σ =
      κ * (V1 Xc (X_i σ0) - V1 Xc (X_i L)) := fun L =>
    intervalIntegral_V1_rhs κ Xc L σ0 hX_i hdX_i_cont hdX_i
  simp_rw [hsub]
  have hc : Continuous (V1 Xc) := by unfold V1; fun_prop
  exact (tendsto_const_nhds.sub ((hc.tendsto Xminus).comp hX_left)).const_mul κ

theorem tendsto_V1_rhs_atTop {X_i : ℝ → ℝ} (κ Xc Xminus Xstar : ℝ)
    (hX_right : Tendsto X_i atTop (nhds Xstar)) :
    Tendsto (fun σ0 => κ * (V1 Xc (X_i σ0) - V1 Xc Xminus))
      atTop (nhds (κ * bracketV1 Xc Xminus Xstar)) := by
  have hc : Continuous (V1 Xc) := by unfold V1; fun_prop
  simpa [bracketV1] using (((hc.tendsto Xstar).comp hX_right).sub tendsto_const_nhds).const_mul κ

/-- Joint asymptotic limit `(σ_0, τ) → (+∞, -∞)` of the rescaled overlap boundary term. -/
theorem tendsto_projectionBoundaryTerm_mul_exp
    {dX_i ddX_i X_next dX_next : ℝ → ℝ} {X_star m_star γ_R γ_L : ℝ}
    (hdX_i : Tendsto (fun σ => Real.exp (m_star * σ) * dX_i σ) atTop (nhds (m_star * γ_R)))
    (hddX_i : Tendsto (fun σ => Real.exp (m_star * σ) * ddX_i σ)
      atTop (nhds (-(m_star ^ 2) * γ_R)))
    (hX_next : Tendsto (fun τ => Real.exp (-m_star * τ) * (X_next τ - X_star))
      atBot (nhds γ_L))
    (hdX_next : Tendsto (fun τ => Real.exp (-m_star * τ) * dX_next τ)
      atBot (nhds (m_star * γ_L))) :
    Tendsto (fun p : ℝ × ℝ => Real.exp (m_star * (p.1 - p.2)) *
      (dX_i p.1 * dX_next p.2 - ddX_i p.1 * (X_next p.2 - X_star)))
      (atTop ×ˢ atBot) (nhds (2 * m_star ^ 2 * γ_R * γ_L)) := by
  have heq : (fun p : ℝ × ℝ => Real.exp (m_star * (p.1 - p.2)) *
      (dX_i p.1 * dX_next p.2 - ddX_i p.1 * (X_next p.2 - X_star))) =
      fun p : ℝ × ℝ =>
        (Real.exp (m_star * p.1) * dX_i p.1) * (Real.exp (-m_star * p.2) * dX_next p.2) -
        (Real.exp (m_star * p.1) * ddX_i p.1) *
          (Real.exp (-m_star * p.2) * (X_next p.2 - X_star)) := by
    funext p
    rw [show Real.exp (m_star * (p.1 - p.2)) =
      Real.exp (m_star * p.1) * Real.exp (-m_star * p.2) by rw [← Real.exp_add]; ring_nf]; ring
  rw [heq]
  have hlim := ((hdX_i.comp tendsto_fst).mul (hdX_next.comp tendsto_snd)).sub
    ((hddX_i.comp tendsto_fst).mul (hX_next.comp tendsto_snd))
  convert hlim using 2
  · simp only [Function.comp_apply, neg_mul]
  · ring

/-- Along any separation scaling `D(σ_0)` with `σ_0 - D(σ_0) → -∞` as `σ_0 → +∞` (for instance
`D(σ_0) = 2 σ_0`), the boundary overlap scales as `2 (m^*)^2 γ_R γ_L exp(-m^* D(σ_0))`. -/
theorem tendsto_projectionBoundaryTerm_along_separation
    {dX_i ddX_i X_next dX_next D : ℝ → ℝ} {X_star m_star γ_R γ_L : ℝ}
    (hdX_i : Tendsto (fun σ => Real.exp (m_star * σ) * dX_i σ) atTop (nhds (m_star * γ_R)))
    (hddX_i : Tendsto (fun σ => Real.exp (m_star * σ) * ddX_i σ)
      atTop (nhds (-(m_star ^ 2) * γ_R)))
    (hX_next : Tendsto (fun τ => Real.exp (-m_star * τ) * (X_next τ - X_star))
      atBot (nhds γ_L))
    (hdX_next : Tendsto (fun τ => Real.exp (-m_star * τ) * dX_next τ)
      atBot (nhds (m_star * γ_L)))
    (hsep : Tendsto (fun σ0 => σ0 - D σ0) atTop atBot) :
    Tendsto (fun σ0 => Real.exp (m_star * D σ0) *
      (dX_i σ0 * dX_next (σ0 - D σ0) - ddX_i σ0 * (X_next (σ0 - D σ0) - X_star)))
      atTop (nhds (2 * m_star ^ 2 * γ_R * γ_L)) := by
  have h := (tendsto_projectionBoundaryTerm_mul_exp hdX_i hddX_i hX_next hdX_next).comp
    (tendsto_id.prodMk hsep)
  refine h.congr fun σ0 => ?_; dsimp only [Function.comp_apply, id_eq]
  rw [show σ0 - (σ0 - D σ0) = D σ0 by ring]

/-- Concrete adjacent-layer overlap limit for `-1 → 0` followed by `0 → +1` (`m^* = 1`,
`γ_i^R = 1 / √3`, `γ_{i+1}^L = 1 / √3`, limit `2 / 3`). -/
theorem tendsto_overlap_negOneToZero_zeroToOne :
    Tendsto (fun p : ℝ × ℝ => Real.exp (1 * (p.1 - p.2)) *
      ((-heteroclinicReverseMomentum (-1) 3 p.1) * (-heteroclinicMomentum 1 3 p.2) -
        V0Deriv (heteroclinicReverseProfile (-1) 3 p.1) * (heteroclinicProfile 1 3 p.2 - 0)))
      (atTop ×ˢ atBot) (nhds (2 / 3 : ℝ)) := by
  have h := tendsto_projectionBoundaryTerm_mul_exp tendsto_negOneToZero_deriv_right
    tendsto_negOneToZero_secondDeriv_right tendsto_zeroToOne_left tendsto_zeroToOne_deriv_left
  convert h using 2
  have hsq : Real.sqrt 3 ^ 2 = 3 := by norm_num
  field_simp; linarith [hsq]

/-! ## Tridiagonal force balance, Section 5 errata, and backward recursion -/

/-- Exact tridiagonal force balance residual for internal layer `i`:
`κ [V_1]_i + 2 (m_{L,i}^2 γ_i^L γ_{i-1}^R e^{-m_{L,i} S Δ_L} -
  m_{R,i}^2 γ_i^R γ_{i+1}^L e^{-m_{R,i} S Δ_R})`. -/
def internalForceBalance (κ S mL mR γL γR γPrevR γNextL dV1 ΔL ΔR : ℝ) : ℝ :=
  κ * dV1 + 2 * (mL ^ 2 * γL * γPrevR * Real.exp (-mL * S * ΔL) -
    mR ^ 2 * γR * γNextL * Real.exp (-mR * S * ΔR))

/-- Repaired truncated force balance residual for the rightmost internal layer `i = n`
obtained by dropping the terminal-layer exponential. -/
def truncatedTerminalBalance (κ S mL γL γPrevR dV1 Δ : ℝ) : ℝ :=
  κ * dV1 + 2 * mL ^ 2 * γL * γPrevR * Real.exp (-mL * S * Δ)

/-- Unrepaired truncated balance residual written in the source paper with flipped interaction
sign `-2 m_{L,n}^2 γ_n^L γ_{n-1}^R e^{-m_{L,n} S Δ_n}`. -/
def paperSignFlippedBalance (κ S mL γL γPrevR dV1 Δ : ℝ) : ℝ :=
  κ * dV1 - 2 * mL ^ 2 * γL * γPrevR * Real.exp (-mL * S * Δ)

/-- Unrepaired logarithm argument `2 m_{L,n}^2 γ_n^L γ_{n-1}^R / (κ [V_1]_n)` written in the
source paper's explicit formula for `Δ_n`. -/
def paperSignFlippedLogArg (κ mL γL γPrevR dV1 : ℝ) : ℝ := (2 * mL ^ 2 * γL * γPrevR) / (κ * dV1)

theorem paperSignFlippedLogArg_neg_of_truncatedTerminalBalance {κ S mL γL γPrevR dV1 Δ : ℝ}
    (hbal : truncatedTerminalBalance κ S mL γL γPrevR dV1 Δ = 0)
    (hm : mL ≠ 0) (hL : γL ≠ 0) (hR : γPrevR ≠ 0) :
    paperSignFlippedLogArg κ mL γL γPrevR dV1 < 0 := by
  unfold truncatedTerminalBalance at hbal; unfold paperSignFlippedLogArg
  have hkd : κ * dV1 = -(2 * mL ^ 2 * γL * γPrevR * Real.exp (-mL * S * Δ)) := by linarith
  have hnum : 2 * mL ^ 2 * γL * γPrevR ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm)) hL) hR
  rw [hkd, show (2 * mL ^ 2 * γL * γPrevR) /
    (-(2 * mL ^ 2 * γL * γPrevR * Real.exp (-mL * S * Δ))) = -(Real.exp (-mL * S * Δ))⁻¹ by
    field_simp]
  linarith [inv_pos.mpr (Real.exp_pos (-mL * S * Δ))]

/-- Counterexample for the sign flip in the truncated rightmost-layer balance on `0 → +1`
(`X_0 = -1/2`, `X_c = 1`, `κ = 1/10`): the source's log argument is `-40/3 < 0` while
`Δ = (1/S) ln(40/3)` solves the repaired truncated balance. -/
theorem erratum_sign_flip_counterexample (S : ℝ) (hS : 0 < S) :
    let X0 : ℝ := -1 / 2; let Xc : ℝ := 1; let κ : ℝ := 1 / 10
    let mL : ℝ := Real.sqrt (V0SecondDeriv 0)
    let γ0R : ℝ := |X0| / Real.sqrt (1 - X0 ^ 2); let γ1L : ℝ := 1 / Real.sqrt 3
    let dV1 : ℝ := bracketV1 Xc 0 1
    dV1 = -1 / 2 ∧ γ0R = 1 / Real.sqrt 3 ∧
    paperSignFlippedLogArg κ mL γ1L γ0R dV1 = -40 / 3 ∧
    paperSignFlippedLogArg κ mL γ1L γ0R dV1 < 0 ∧
    (∀ Δ : ℝ, paperSignFlippedBalance κ S mL γ1L γ0R dV1 Δ < 0) ∧
    (∀ Δ : ℝ, truncatedTerminalBalance κ S mL γ1L γ0R dV1 Δ -
      paperSignFlippedBalance κ S mL γ1L γ0R dV1 Δ = (4 / 3) * Real.exp (-S * Δ)) ∧
    truncatedTerminalBalance κ S mL γ1L γ0R dV1 ((1 / S) * Real.log (40 / 3)) = 0 := by
  intro X0 Xc κ mL γ0R γ1L dV1
  have hmL : mL = 1 := decayRate_zero
  have hdV1 : dV1 = -1 / 2 := by simp only [dV1, Xc, bracketV1_zeroToOne]; norm_num
  have hγ0R : γ0R = 1 / Real.sqrt 3 := by
    have hs : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    simp only [γ0R, X0, show (1 - (-1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, hs]; norm_num; ring
  have hprod : γ1L * γ0R = 1 / 3 := by
    rw [hγ0R]; simp only [γ1L]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  have harg : paperSignFlippedLogArg κ mL γ1L γ0R dV1 = -40 / 3 := by
    unfold paperSignFlippedLogArg; rw [hmL, hdV1, mul_assoc (2 * 1 ^ 2), hprod]; norm_num [κ]
  refine ⟨hdV1, hγ0R, harg, by linarith, ?_, ?_, ?_⟩
  · intro Δ; unfold paperSignFlippedBalance; rw [hmL, hdV1, mul_assoc (2 * 1 ^ 2), hprod]
    norm_num [κ]; linarith [Real.exp_pos (-(S * Δ))]
  · intro Δ; unfold truncatedTerminalBalance paperSignFlippedBalance
    rw [hmL, mul_assoc (2 * 1 ^ 2), hprod]; norm_num; ring_nf
  · unfold truncatedTerminalBalance; rw [hmL, hdV1, mul_assoc (2 * 1 ^ 2), hprod]
    have hS0 : S ≠ 0 := hS.ne'
    rw [show -1 * S * ((1 / S) * Real.log (40 / 3)) = -Real.log (40 / 3) by field_simp,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num [κ]

/-- Auxiliary well-founded backward recursion on `k < n` computing inter-layer gaps `Δ_k`. -/
def backwardGapAux (n : ℕ) (κ S : ℝ) (mL mR γL γR γPrevR dV1 : Fin n → ℝ) : ℕ → ℝ :=
  fun k =>
    if hk : k < n then
      if hlast : k + 1 = n then
        (1 / (mL ⟨k, hk⟩ * S)) * Real.log
          ((2 * mL ⟨k, hk⟩ ^ 2 * γL ⟨k, hk⟩ * γPrevR ⟨k, hk⟩) / (-κ * dV1 ⟨k, hk⟩))
      else
        (1 / (mL ⟨k, hk⟩ * S)) * Real.log ((2 * mL ⟨k, hk⟩ ^ 2 * γL ⟨k, hk⟩ * γPrevR ⟨k, hk⟩) /
          (-κ * dV1 ⟨k, hk⟩ + 2 * mR ⟨k, hk⟩ ^ 2 * γR ⟨k, hk⟩ * γL ⟨k + 1, by omega⟩ *
            Real.exp (-mR ⟨k, hk⟩ * S * backwardGapAux n κ S mL mR γL γR γPrevR dV1 (k + 1))))
    else 0
termination_by k => n - k

/-- Repaired backward recursion for the inter-layer gaps `Δ_i`. -/
def backwardGaps (n : ℕ) (κ S : ℝ) (mL mR γL γR γPrevR dV1 : Fin n → ℝ) (i : Fin n) : ℝ :=
  backwardGapAux n κ S mL mR γL γR γPrevR dV1 i.1

/-- Forward-summed layer positions `s_i = ∑_{j ≤ i} Δ_j`. -/
def forwardPositions (n : ℕ) (Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if j ≤ i then Δ j else 0

/-- Denominator expression in step `i` of the repaired backward gap recursion. -/
def backwardDenomAux (n : ℕ) (κ S : ℝ) (mL mR γL γR γPrevR dV1 : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then -κ * dV1 i + 2 * mR i ^ 2 * γR i * γL ⟨i.1 + 1, h⟩ *
    Real.exp (-mR i * S * backwardGaps n κ S mL mR γL γR γPrevR dV1 ⟨i.1 + 1, h⟩)
  else -κ * dV1 i

theorem backwardGaps_last {n : ℕ} (hn : 0 < n) (κ S : ℝ)
    (mL mR γL γR γPrevR dV1 : Fin n → ℝ) :
    backwardGaps n κ S mL mR γL γR γPrevR dV1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      (1 / (mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * S)) * Real.log
        ((2 * mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2 *
          γL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * γPrevR ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) /
          (-κ * dV1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) := by
  unfold backwardGaps
  rw [backwardGapAux, dite_eq_left (Nat.sub_lt hn zero_lt_one)]
  dsimp only
  split_ifs with hlast
  · rfl
  · exact absurd (Nat.sub_add_cancel hn) hlast

theorem backwardGaps_step {n : ℕ} (κ S : ℝ) (mL mR γL γR γPrevR dV1 : Fin n → ℝ)
    {i : Fin n} (h : i.1 + 1 < n) :
    backwardGaps n κ S mL mR γL γR γPrevR dV1 i =
      (1 / (mL i * S)) * Real.log ((2 * mL i ^ 2 * γL i * γPrevR i) /
        (-κ * dV1 i + 2 * mR i ^ 2 * γR i * γL ⟨i.1 + 1, h⟩ *
          Real.exp (-mR i * S * backwardGaps n κ S mL mR γL γR γPrevR dV1 ⟨i.1 + 1, h⟩))) := by
  unfold backwardGaps; conv_lhs => rw [backwardGapAux]
  simp [i.isLt, Nat.ne_of_lt h]

theorem forwardPositions_zero {n : ℕ} (hn : 0 < n) (Δ : Fin n → ℝ) :
    forwardPositions n Δ ⟨0, hn⟩ = Δ ⟨0, hn⟩ := by
  unfold forwardPositions; rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro j _ hj; simp [show ¬ j ≤ ⟨0, hn⟩ from fun h => hj (Fin.ext (Nat.eq_zero_of_le_zero h))]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem forwardPositions_succ_sub {n : ℕ} (Δ : Fin n → ℝ) {i : Fin n} (h : i.1 + 1 < n) :
    forwardPositions n Δ ⟨i.1 + 1, h⟩ - forwardPositions n Δ i = Δ ⟨i.1 + 1, h⟩ := by
  unfold forwardPositions; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨i.1 + 1, h⟩]
  · simp [show ¬ (⟨i.1 + 1, h⟩ : Fin n) ≤ i from fun hle => by
      change i.1 + 1 ≤ i.1 at hle; omega]
  · intro j _ hj
    by_cases hle : j ≤ i
    · have hle' : j ≤ (⟨i.1 + 1, h⟩ : Fin n) := Fin.le_def.mpr (Nat.le_trans hle (Nat.le_succ i.1))
      simp [hle, hle']
    · have hle' : ¬ j ≤ (⟨i.1 + 1, h⟩ : Fin n) := fun hle2 => hle (Fin.le_def.mpr (by
        have hj1 : j.1 ≤ i.1 + 1 := hle2
        have hjne : j.1 ≠ i.1 + 1 := fun heq => hj (Fin.ext heq); omega))
      simp [hle, hle']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem forwardPositions_last_eq_sum {n : ℕ} (hn : 0 < n) (Δ : Fin n → ℝ) :
    forwardPositions n Δ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = ∑ j : Fin n, Δ j := by
  unfold forwardPositions; refine Finset.sum_congr rfl fun j _ => ?_
  simp [show j ≤ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) from
    Fin.le_def.mpr (by change j.1 ≤ n - 1; omega)]

theorem backwardGaps_satisfies_truncated_terminal {n : ℕ} (hn : 0 < n)
    {κ S : ℝ} (hS : 0 < S) (mL mR γL γR γPrevR dV1 : Fin n → ℝ)
    (hm : mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ 0)
    (hnum : 0 < 2 * mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2 *
      γL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * γPrevR ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (hden : 0 < -κ * dV1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    truncatedTerminalBalance κ S (mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (γL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (γPrevR ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (dV1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (backwardGaps n κ S mL mR γL γR γPrevR dV1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = 0 := by
  set idx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  unfold truncatedTerminalBalance; rw [backwardGaps_last hn]
  have hmS : mL idx * S ≠ 0 := mul_ne_zero hm hS.ne'
  rw [show -mL idx * S * ((1 / (mL idx * S)) *
      Real.log ((2 * mL idx ^ 2 * γL idx * γPrevR idx) / (-κ * dV1 idx))) =
      -Real.log ((2 * mL idx ^ 2 * γL idx * γPrevR idx) / (-κ * dV1 idx)) by field_simp,
    Real.exp_neg, Real.exp_log (div_pos hnum hden), inv_div, mul_div_cancel₀ _ hnum.ne']
  ring

theorem backwardGaps_satisfies_forceBalance {n : ℕ}
    {κ S : ℝ} (hS : 0 < S) (mL mR γL γR γPrevR dV1 : Fin n → ℝ)
    {i : Fin n} (h : i.1 + 1 < n) (hm : mL i ≠ 0)
    (hnum : 0 < 2 * mL i ^ 2 * γL i * γPrevR i)
    (hden : 0 < -κ * dV1 i + 2 * mR i ^ 2 * γR i * γL ⟨i.1 + 1, h⟩ *
      Real.exp (-mR i * S * backwardGaps n κ S mL mR γL γR γPrevR dV1 ⟨i.1 + 1, h⟩)) :
    let Δ := backwardGaps n κ S mL mR γL γR γPrevR dV1
    let s := forwardPositions n Δ
    internalForceBalance κ S (mL i) (mR i) (γL i) (γR i) (γPrevR i) (γL ⟨i.1 + 1, h⟩)
      (dV1 i) (Δ i) (s ⟨i.1 + 1, h⟩ - s i) = 0 := by
  intro Δ s; rw [forwardPositions_succ_sub Δ h]; unfold internalForceBalance
  have hstep := backwardGaps_step κ S mL mR γL γR γPrevR dV1 h
  change Δ i = _ at hstep; rw [hstep]
  set den := -κ * dV1 i + 2 * mR i ^ 2 * γR i * γL ⟨i.1 + 1, h⟩ *
    Real.exp (-mR i * S * Δ ⟨i.1 + 1, h⟩)
  have hmS : mL i * S ≠ 0 := mul_ne_zero hm hS.ne'
  rw [show -mL i * S * ((1 / (mL i * S)) * Real.log ((2 * mL i ^ 2 * γL i * γPrevR i) / den)) =
      -Real.log ((2 * mL i ^ 2 * γL i * γPrevR i) / den) by field_simp,
    Real.exp_neg, Real.exp_log (div_pos hnum hden), inv_div]
  rw [show 2 * (mL i ^ 2 * γL i * γPrevR i * (den / (2 * mL i ^ 2 * γL i * γPrevR i)) -
      mR i ^ 2 * γR i * γL ⟨i.1 + 1, h⟩ * Real.exp (-mR i * S * Δ ⟨i.1 + 1, h⟩)) =
      (2 * mL i ^ 2 * γL i * γPrevR i) * (den / (2 * mL i ^ 2 * γL i * γPrevR i)) -
      2 * mR i ^ 2 * γR i * γL ⟨i.1 + 1, h⟩ * Real.exp (-mR i * S * Δ ⟨i.1 + 1, h⟩) by ring,
    mul_div_cancel₀ _ hnum.ne']
  dsimp only [den]; ring

theorem backwardGaps_pos_and_positions_ordered {n : ℕ} (hn : 0 < n)
    {κ S : ℝ} (hS : 0 < S) (mL mR γL γR γPrevR dV1 : Fin n → ℝ)
    (hm : ∀ i, 0 < mL i)
    (hden_pos : ∀ i, 0 < backwardDenomAux n κ S mL mR γL γR γPrevR dV1 i)
    (hden_lt : ∀ i, backwardDenomAux n κ S mL mR γL γR γPrevR dV1 i <
      2 * mL i ^ 2 * γL i * γPrevR i)
    (hsum : ∑ i : Fin n, backwardGaps n κ S mL mR γL γR γPrevR dV1 i < 1) :
    let Δ := backwardGaps n κ S mL mR γL γR γPrevR dV1
    let s := forwardPositions n Δ
    (∀ i, 0 < Δ i) ∧ 0 < s ⟨0, hn⟩ ∧ (∀ {i j : Fin n}, i < j → s i < s j) ∧
    s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < 1 := by
  intro Δ s
  have hΔ_pos : ∀ i : Fin n, 0 < Δ i := by
    intro i
    have hlog : 0 < Real.log ((2 * mL i ^ 2 * γL i * γPrevR i) /
        backwardDenomAux n κ S mL mR γL γR γPrevR dV1 i) :=
      Real.log_pos ((one_lt_div (hden_pos i)).mpr (hden_lt i))
    have hcoef : 0 < 1 / (mL i * S) := one_div_pos.mpr (mul_pos (hm i) hS)
    by_cases hstep : i.1 + 1 < n
    · rw [show Δ i = (1 / (mL i * S)) * Real.log ((2 * mL i ^ 2 * γL i * γPrevR i) /
          backwardDenomAux n κ S mL mR γL γR γPrevR dV1 i) by
        dsimp only [Δ, backwardDenomAux]; rw [dite_eq_left hstep]
        exact backwardGaps_step κ S mL mR γL γR γPrevR dV1 hstep]
      exact mul_pos hcoef hlog
    · have hlast : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext <| by
        have hi1 : i.1 < n := i.isLt
        have hi2 : ¬ i.1 + 1 < n := hstep
        dsimp; omega
      subst hlast
      have hstep' : ¬ n - 1 + 1 < n := hstep
      rw [show Δ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
          (1 / (mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * S)) * Real.log
            ((2 * mL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2 *
              γL ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * γPrevR ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) /
              backwardDenomAux n κ S mL mR γL γR γPrevR dV1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) by
        dsimp only [Δ, backwardDenomAux]; rw [dite_eq_right hstep']
        exact backwardGaps_last hn κ S mL mR γL γR γPrevR dV1]
      exact mul_pos hcoef hlog
  have hs0 : 0 < s ⟨0, hn⟩ := by
    dsimp only [s]; rw [forwardPositions_zero hn]; exact hΔ_pos ⟨0, hn⟩
  have hmono : ∀ {i j : Fin n}, i < j → s i < s j := fun {i j} hij =>
    Finset.sum_lt_sum (fun k _ => by
      by_cases hki : k ≤ i
      · simp [hki, le_trans hki hij.le]
      · by_cases hkj : k ≤ j <;> simp [hki, hkj, (hΔ_pos k).le])
      ⟨j, Finset.mem_univ j, by simp [not_le.mpr hij, hΔ_pos j]⟩
  exact ⟨hΔ_pos, hs0, hmono, by dsimp only [s]; rwa [forwardPositions_last_eq_sum hn]⟩

/-- Non-vacuity benchmark for `n = 2` internal layers (`-1 → 0`, `0 → +1`) with initial state
`X_0 = -2`, target `X_c = 1`, `κ = 1/10`, and `S = 100`: the repaired backward recursion
produces strictly ordered layer positions `0 < s_0 < s_1 < 1` satisfying both the exact
first-layer force balance and the truncated second-layer balance. -/
theorem twoLayer_concrete_benchmark :
    let mL : Fin 2 → ℝ := ![2, 1]
    let mR : Fin 2 → ℝ := ![1, 2]
    let γL : Fin 2 → ℝ := ![3 / 2, 1 / Real.sqrt 3]
    let γR : Fin 2 → ℝ := ![1 / Real.sqrt 3, 3 / 2]
    let γPrevR : Fin 2 → ℝ := ![3 / 8, 1 / Real.sqrt 3]
    let dV1 : Fin 2 → ℝ := ![-3 / 2, -1 / 2]
    let Δ := backwardGaps 2 (1 / 10) 100 mL mR γL γR γPrevR dV1
    let s := forwardPositions 2 Δ
    Δ 1 = (1 / 100) * Real.log (40 / 3) ∧ Δ 0 = (1 / 200) * Real.log (45 / 2) ∧
    0 < s 0 ∧ s 0 < s 1 ∧ s 1 < 1 ∧
    internalForceBalance (1 / 10) 100 (mL 0) (mR 0) (γL 0) (γR 0) (γPrevR 0) (γL 1)
      (dV1 0) (Δ 0) (s 1 - s 0) = 0 ∧
    truncatedTerminalBalance (1 / 10) 100 (mL 1) (γL 1) (γPrevR 1) (dV1 1) (Δ 1) = 0 := by
  intro mL mR γL γR γPrevR dV1 Δ s
  have hsq : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have hΔ1 : Δ 1 = (1 / 100) * Real.log (40 / 3) := by
    have h := backwardGaps_last (by norm_num : 0 < 2) (1 / 10) 100 mL mR γL γR γPrevR dV1
    change Δ 1 = (1 / (mL 1 * 100)) *
      Real.log ((2 * mL 1 ^ 2 * γL 1 * γPrevR 1) / (-(1 / 10) * dV1 1)) at h
    rw [h, show (2 * mL 1 ^ 2 * γL 1 * γPrevR 1) / (-(1 / 10) * dV1 1) = 40 / 3 by
      simp only [mL, γL, γPrevR, dV1, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp; linarith [hsq]]
    simp [mL]
  have hterm1 : 2 * mR 0 ^ 2 * γR 0 * γL 1 * Real.exp (-mR 0 * 100 * Δ 1) = 1 / 20 := by
    rw [hΔ1, show mR 0 = 1 by simp [mR], show -(1 : ℝ) * 100 * ((1 / 100) * Real.log (40 / 3)) =
      -Real.log (40 / 3) by ring, Real.exp_neg, Real.exp_log (by norm_num)]
    simp only [γR, γL, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; linarith [hsq]
  have hΔ0 : Δ 0 = (1 / 200) * Real.log (45 / 2) := by
    have h := backwardGaps_step (1 / 10) 100 mL mR γL γR γPrevR dV1 (i := 0) (by norm_num)
    change Δ 0 = _ at h; rw [h, show (⟨(0 : Fin 2).1 + 1, by norm_num⟩ : Fin 2) = 1 from rfl,
      hterm1, show (2 * mL 0 ^ 2 * γL 0 * γPrevR 0) / (-(1 / 10) * dV1 0 + 1 / 20) = 45 / 2 by
      simp [mL, γL, γPrevR, dV1]; norm_num]
    simp [mL]; norm_num
  have hΔ1_pos : 0 < Δ 1 := by rw [hΔ1]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hΔ0_pos : 0 < Δ 0 := by rw [hΔ0]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hs0 : s 0 = Δ 0 := forwardPositions_zero (by norm_num) Δ
  have hs10 : s 1 - s 0 = Δ 1 := forwardPositions_succ_sub Δ (i := 0) (by norm_num)
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hlog40 : Real.log (40 / 3) < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    have h16 : (2 : ℝ) ^ 4 < Real.exp 4 := by
      simpa [← Real.exp_nat_mul] using pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  have hlog45 : Real.log (45 / 2) < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    have h32 : (2 : ℝ) ^ 5 < Real.exp 5 := by
      simpa [← Real.exp_nat_mul] using pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 5 ≠ 0)
    linarith
  have hs1_lt : s 1 < 1 := by
    rw [show s 1 = Δ 0 + Δ 1 by linarith [hs0, hs10], hΔ0, hΔ1]; linarith
  have hbal0 : internalForceBalance (1 / 10) 100 (mL 0) (mR 0) (γL 0) (γR 0) (γPrevR 0)
      (γL 1) (dV1 0) (Δ 0) (s 1 - s 0) = 0 := by
    refine backwardGaps_satisfies_forceBalance (by norm_num) mL mR γL γR γPrevR dV1
      (i := 0) (by norm_num) (by simp [mL]) (by simp [mL, γL, γPrevR]) ?_
    rw [show (⟨(0 : Fin 2).1 + 1, by norm_num⟩ : Fin 2) = 1 from rfl, hterm1]; simp [dV1]; norm_num
  have hbal1 : truncatedTerminalBalance (1 / 10) 100 (mL 1) (γL 1) (γPrevR 1) (dV1 1)
      (Δ 1) = 0 :=
    backwardGaps_satisfies_truncated_terminal (by norm_num) (by norm_num) mL mR γL γR γPrevR dV1
      (by simp [mL]) (by simp [mL, γL, γPrevR]) (by simp [dV1]; norm_num)
  exact ⟨hΔ1, hΔ0, by linarith, by linarith, hs1_lt, hbal0, hbal1⟩

/-! ## Effective Lagrangian and Maupertuis action -/

/-- Positive rescaling factor `Λ = -μ^3 T_τ / (ν β_c)` multiplying the canonical cost. -/
def lambdaParam (μ ν Tτ βc : ℝ) : ℝ := -μ ^ 3 * Tτ / (ν * βc)

theorem lambdaParam_pos {μ ν Tτ βc : ℝ} (hμν : μ * ν < 0) (hT : 0 < Tτ) (hβ : 0 < βc) :
    0 < lambdaParam μ ν Tτ βc := by
  unfold lambdaParam
  have hnum_den : 0 < -μ ^ 3 / ν := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hμν.ne) with hμ | hμ
    · exact div_pos (by nlinarith [sq_pos_of_neg hμ]) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hμ]) (by nlinarith)
  rw [show -μ ^ 3 * Tτ / (ν * βc) = (-μ ^ 3 / ν) * (Tτ / βc) by ring]
  exact mul_pos hnum_den (div_pos hT hβ)

/-- Quartic boundary primitive `h(X) = (1/2) X^2 - (1/4) X^4`. -/
def hQuartic (X : ℝ) : ℝ := (1 / 2) * X ^ 2 - (1 / 4) * X ^ 4

theorem hasDerivAt_hQuartic (X : ℝ) : HasDerivAt hQuartic (X - X ^ 3) X :=
  (((hasDerivAt_pow 2 X).const_mul (1 / 2 : ℝ)).fun_sub
    ((hasDerivAt_pow 4 X).const_mul (1 / 4 : ℝ))).congr_deriv (by norm_num; ring)

/-- Canonical reduced cost functional `L[X]` on `s ∈ [0, 1]`. -/
def reducedCost (Λ S κ Xc μb sgnμ X0 : ℝ) (X : ℝ → ℝ) : ℝ :=
  Λ * ((∫ s in (0 : ℝ)..1, (deriv X s ^ 2 / (2 * S ^ 2) + V κ Xc (X s))) -
    (sgnμ / S) * (hQuartic (X 1) - hQuartic X0) + (μb / (2 * S)) * (X 1 - Xc) ^ 2)

/-- Extended layer positions `(s_0 = 0, s_1, ..., s_n, s_{n+1} = 1)`. -/
def extendedPositions (n : ℕ) (s : Fin n → ℝ) (j : Fin (n + 2)) : ℝ :=
  if h0 : j.1 = 0 then 0 else if h1 : j.1 = n + 1 then 1 else s ⟨j.1 - 1, by omega⟩

/-- Gap `Δ_j = s_j - s_{j-1}` for plateau `j : Fin (n + 1)`. -/
def layerGap (n : ℕ) (s : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  extendedPositions n s j.succ - extendedPositions n s j.castSucc

/-- Reconstructed restricted action `W({s_i})` over `n` internal layers (`n + 1` plateaus). -/
def restrictedAction (n : ℕ) (W0 κ S Xc : ℝ) (saddle m γL γR : Fin (n + 1) → ℝ)
    (s : Fin n → ℝ) : ℝ :=
  W0 + κ * ∑ j : Fin (n + 1), V1 Xc (saddle j) * layerGap n s j +
    (2 / S) * ∑ j : Fin (n + 1), m j * γL j * γR j * Real.exp (-m j * S * layerGap n s j)

private lemma extendedPositions_update (n : ℕ) (s : Fin n → ℝ) (k : Fin n) (t : ℝ)
    (j : Fin (n + 2)) :
    extendedPositions n (Function.update s k t) j =
      if j = k.succ.castSucc then t else extendedPositions n s j := by
  unfold extendedPositions
  by_cases hjk : j = k.succ.castSucc
  · subst hjk
    have h0 : k.succ.castSucc.1 ≠ 0 := by simp
    have h1 : k.succ.castSucc.1 ≠ n + 1 := by simp; omega
    have hk : (⟨k.succ.castSucc.1 - 1, by omega⟩ : Fin n) = k :=
      Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
    rw [ite_eq_left rfl, dite_eq_right h0, dite_eq_right h1, hk, Function.update_self]
  · rw [ite_eq_right hjk]
    by_cases h0 : j.1 = 0
    · rw [dite_eq_left h0, dite_eq_left h0]
    · rw [dite_eq_right h0, dite_eq_right h0]
      by_cases h1 : j.1 = n + 1
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1, Function.update_of_ne (fun heq => hjk (Fin.ext (by
          have := congrArg Fin.val heq; dsimp at this
          simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)))]

private lemma hasDerivAt_layerGap_update (n : ℕ) (s : Fin n → ℝ) (k : Fin n) (j : Fin (n + 1)) :
    HasDerivAt (fun t => layerGap n (Function.update s k t) j)
      ((if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then (1 : ℝ) else 0)) (s k) := by
  have heq : (fun t => layerGap n (Function.update s k t) j) =
      (fun t => (if j = k.castSucc then t else extendedPositions n s j.succ) -
        (if j = k.succ then t else extendedPositions n s j.castSucc)) := by
    funext t; unfold layerGap; rw [extendedPositions_update, extendedPositions_update]
    simp only [show (j.succ = k.succ.castSucc) ↔ j = k.castSucc by simp [Fin.ext_iff],
      show (j.castSucc = k.succ.castSucc) ↔ j = k.succ by simp [Fin.ext_iff]]
  rw [heq]
  have hd1 : HasDerivAt (fun t => if j = k.castSucc then t else extendedPositions n s j.succ)
      (if j = k.castSucc then 1 else 0) (s k) := by
    by_cases h : j = k.castSucc <;> simp only [h, ↓reduceIte]
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
  have hd2 : HasDerivAt (fun t => if j = k.succ then t else extendedPositions n s j.castSucc)
      (if j = k.succ then 1 else 0) (s k) := by
    by_cases h : j = k.succ <;> simp only [h, ↓reduceIte]
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
  exact hd1.fun_sub hd2

/-- Gradient identity `∂W/∂s_k = -(force balance_k)` for the restricted action `W({s_i})`. -/
theorem hasDerivAt_restrictedAction_update {n : ℕ} (W0 κ : ℝ) {S : ℝ} (hS : S ≠ 0)
    (Xc : ℝ) (saddle m γL γR : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (k : Fin n) :
    HasDerivAt
      (fun t => restrictedAction n W0 κ S Xc saddle m γL γR (Function.update s k t))
      (-internalForceBalance κ S (m k.castSucc) (m k.succ) (γL k.castSucc) (γR k.succ)
        (γR k.castSucc) (γL k.succ) (bracketV1 Xc (saddle k.castSucc) (saddle k.succ))
        (layerGap n s k.castSucc) (layerGap n s k.succ))
      (s k) := by
  have hj1 : ∀ j : Fin (n + 1), HasDerivAt
      (fun t => V1 Xc (saddle j) * layerGap n (Function.update s k t) j)
      (V1 Xc (saddle j) *
        ((if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then (1 : ℝ) else 0)))
      (s k) := fun j => (hasDerivAt_layerGap_update n s k j).const_mul (V1 Xc (saddle j))
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hj1 j).const_mul κ
  have hj2 : ∀ j : Fin (n + 1), HasDerivAt
      (fun t => m j * γL j * γR j * Real.exp (-m j * S * layerGap n (Function.update s k t) j))
      (m j * γL j * γR j * (Real.exp (-m j * S * layerGap n s j) * (-m j * S *
        ((if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then (1 : ℝ) else 0)))))
      (s k) := by
    intro j; have hup : Function.update s k (s k) = s := Function.update_eq_self k s
    have hexp := (Real.hasDerivAt_exp (-m j * S * layerGap n (Function.update s k (s k)) j)).comp
      (s k) ((hasDerivAt_layerGap_update n s k j).const_mul (-m j * S))
    rw [hup] at hexp
    change HasDerivAt (fun t => Real.exp (-m j * S * layerGap n (Function.update s k t) j))
      _ (s k) at hexp
    exact hexp.const_mul (m j * γL j * γR j)
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hj2 j).const_mul (2 / S)
  refine (((hasDerivAt_const (s k) W0).fun_add h1).fun_add h2).congr_deriv ?_
  have hne : k.castSucc ≠ k.succ := fun h => by
    have := congrArg Fin.val h; simp [Fin.val_castSucc, Fin.val_succ] at this
  have hs1 : ∑ j : Fin (n + 1), V1 Xc (saddle j) *
      ((if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then (1 : ℝ) else 0)) =
      V1 Xc (saddle k.castSucc) - V1 Xc (saddle k.succ) := by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hsplit : ∀ j : Fin (n + 1),
      m j * γL j * γR j * (Real.exp (-m j * S * layerGap n s j) * (-m j * S *
        ((if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then (1 : ℝ) else 0)))) =
      (if j = k.castSucc then
        -(m j ^ 2 * S * γL j * γR j * Real.exp (-m j * S * layerGap n s j)) else 0) +
      (if j = k.succ then
        (m j ^ 2 * S * γL j * γR j * Real.exp (-m j * S * layerGap n s j)) else 0) := by
    intro j; by_cases hA : j = k.castSucc <;> by_cases hB : j = k.succ
    · exact False.elim (hne (hA.symm.trans hB))
    · subst hA; simp only [ite_true, ite_eq_right hne]; ring
    · subst hB; simp only [ite_true, ite_eq_right hne.symm]; ring
    · simp only [ite_eq_right hA, ite_eq_right hB]; ring
  have hs2 : ∑ j : Fin (n + 1),
      m j * γL j * γR j * (Real.exp (-m j * S * layerGap n s j) * (-m j * S *
        ((if j = k.castSucc then (1 : ℝ) else 0) - (if j = k.succ then (1 : ℝ) else 0)))) =
      m k.succ ^ 2 * S * γL k.succ * γR k.succ * Real.exp (-m k.succ * S * layerGap n s k.succ) -
      m k.castSucc ^ 2 * S * γL k.castSucc * γR k.castSucc *
        Real.exp (-m k.castSucc * S * layerGap n s k.castSucc) := by
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  rw [zero_add, hs1, hs2]; unfold internalForceBalance bracketV1; field_simp; ring

theorem deriv_restrictedAction_update_eq_zero_iff {n : ℕ} (W0 κ : ℝ) {S : ℝ} (hS : S ≠ 0)
    (Xc : ℝ) (saddle m γL γR : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (k : Fin n) :
    deriv (fun t => restrictedAction n W0 κ S Xc saddle m γL γR (Function.update s k t))
      (s k) = 0 ↔
      internalForceBalance κ S (m k.castSucc) (m k.succ) (γL k.castSucc) (γR k.succ)
        (γR k.castSucc) (γL k.succ) (bracketV1 Xc (saddle k.castSucc) (saddle k.succ))
        (layerGap n s k.castSucc) (layerGap n s k.succ) = 0 := by
  rw [(hasDerivAt_restrictedAction_update W0 κ hS Xc saddle m γL γR s k).deriv, neg_eq_zero]

/-! ### Maupertuis integrals and layer actions -/

private lemma integral_abs_sub_cube_of_nonneg {a b : ℝ} (hab : a ≤ b)
    (h : ∀ X ∈ Set.Icc a b, 0 ≤ X - X ^ 3) :
    ∫ X in a..b, |X - X ^ 3| = hQuartic b - hQuartic a := by
  rw [intervalIntegral.integral_congr fun X hX => abs_of_nonneg (h X (Set.uIcc_of_le hab ▸ hX))]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ => hasDerivAt_hQuartic X)
    ((by fun_prop : Continuous fun X : ℝ => X - X ^ 3).intervalIntegrable a b)

private lemma integral_abs_sub_cube_of_nonpos {a b : ℝ} (hab : a ≤ b)
    (h : ∀ X ∈ Set.Icc a b, X - X ^ 3 ≤ 0) :
    ∫ X in a..b, |X - X ^ 3| = hQuartic a - hQuartic b := by
  rw [intervalIntegral.integral_congr fun X hX => abs_of_nonpos (h X (Set.uIcc_of_le hab ▸ hX))]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun X _ => (hasDerivAt_hQuartic X).neg)
    ((by fun_prop : Continuous fun X : ℝ => -(X - X ^ 3)).intervalIntegrable a b)
  dsimp at hsub; linarith

theorem integral_abs_sub_cube_zero_to {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ X in (0 : ℝ)..a, |X - X ^ 3| = hQuartic a := by
  rw [integral_abs_sub_cube_of_nonneg ha0 fun X hX => by nlinarith [hX.1, hX.2, sq_nonneg X]]
  simp [hQuartic]

theorem integral_abs_sub_cube_to_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ X in a..1, |X - X ^ 3| = 1 / 4 - hQuartic a := by
  rw [integral_abs_sub_cube_of_nonneg ha1 fun X hX => by
    have h0 : 0 ≤ X := le_trans ha0 hX.1
    rw [show X - X ^ 3 = X * (1 - X ^ 2) by ring]
    exact mul_nonneg h0 (by nlinarith [hX.1, hX.2])]
  unfold hQuartic; ring

theorem integral_abs_sub_cube_zero_one : ∫ X in (0 : ℝ)..1, |X - X ^ 3| = 1 / 4 := by
  rw [integral_abs_sub_cube_zero_to zero_le_one le_rfl]; norm_num [hQuartic]

theorem integral_abs_sub_cube_to_zero_neg {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a ≤ 0) :
    ∫ X in a..0, |X - X ^ 3| = hQuartic a := by
  rw [integral_abs_sub_cube_of_nonpos ha0 fun X hX => by
    rw [show X - X ^ 3 = X * (1 - X ^ 2) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hX.2 (by nlinarith [ha1, hX.1, hX.2])]
  simp [hQuartic]

theorem integral_abs_sub_cube_neg_one_to {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a ≤ 0) :
    ∫ X in (-1 : ℝ)..a, |X - X ^ 3| = 1 / 4 - hQuartic a := by
  rw [integral_abs_sub_cube_of_nonpos ha1 fun X hX => by
    rw [show X - X ^ 3 = X * (1 - X ^ 2) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (le_trans hX.2 ha0) (by nlinarith [hX.1, hX.2, ha0])]
  unfold hQuartic; ring

theorem integral_abs_sub_cube_neg_one_zero : ∫ X in (-1 : ℝ)..0, |X - X ^ 3| = 1 / 4 := by
  rw [integral_abs_sub_cube_to_zero_neg le_rfl (by norm_num)]; norm_num [hQuartic]

theorem integral_abs_sub_cube_one_to {a : ℝ} (ha : 1 ≤ a) :
    ∫ X in (1 : ℝ)..a, |X - X ^ 3| = 1 / 4 - hQuartic a := by
  rw [integral_abs_sub_cube_of_nonpos ha fun X hX => by
    have hX1 : 1 ≤ X := hX.1
    nlinarith [mul_nonneg (by linarith : 0 ≤ X) (by nlinarith : 0 ≤ X ^ 2 - 1)]]
  unfold hQuartic; ring

theorem integral_abs_sub_cube_to_neg_one {a : ℝ} (ha : a ≤ -1) :
    ∫ X in a..(-1 : ℝ), |X - X ^ 3| = 1 / 4 - hQuartic a := by
  rw [integral_abs_sub_cube_of_nonneg ha fun X hX => by
    have hX1 : X ≤ -1 := hX.2
    nlinarith [mul_nonneg (by linarith : 0 ≤ -X) (by nlinarith : 0 ≤ X ^ 2 - 1)]]
  unfold hQuartic; ring

private lemma maupertuis_quadrature_aux {X dX : ℝ → ℝ} {S a b ε : ℝ} (hS : 0 < S)
    (hε : ε ^ 2 = 1) (hX : Continuous X) (hdX_cont : Continuous dX)
    (hdX : ∀ s, HasDerivAt X (dX s) s) (hsgn : ∀ s, 0 ≤ ε * dX s)
    (henergy : ∀ s, dX s ^ 2 / (2 * S ^ 2) = V0 (X s)) :
    ∫ s in a..b, (dX s ^ 2 / (2 * S ^ 2) + V0 (X s)) =
      (ε / S) * ∫ u in (X a)..(X b), |u - u ^ 3| := by
  let G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, |v - v ^ 3|
  have hG : ∀ u, HasDerivAt G |u - u ^ 3| u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun v : ℝ => |v - v ^ 3|).intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun v : ℝ => |v - v ^ 3|).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun v : ℝ => |v - v ^ 3|).continuousAt
  have hcomp : ∀ s, HasDerivAt (fun t => ε * G (X t) / S)
      (dX s ^ 2 / (2 * S ^ 2) + V0 (X s)) s := by
    intro s
    have hderiv : HasDerivAt (fun t => ε * G (X t) / S) (ε * (|X s - X s ^ 3| * dX s) / S) s :=
      (((hG (X s)).comp s (hdX s)).const_mul ε).div_const S
    convert hderiv using 1
    have hS0 : S ≠ 0 := hS.ne'
    have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS0
    have hE := henergy s; unfold V0 at hE
    have hdx2 : dX s ^ 2 = S ^ 2 * (X s - X s ^ 3) ^ 2 := by field_simp at hE; linarith
    have hd_abs : |X s - X s ^ 3| = ε * dX s / S := by
      have hsq : (ε * dX s / S) ^ 2 = (X s - X s ^ 3) ^ 2 := by
        rw [show (ε * dX s / S) ^ 2 = ε ^ 2 * (dX s ^ 2 / S ^ 2) by ring, hε, one_mul, hdx2]
        field_simp
      have h1 := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (div_nonneg (hsgn s) hS.le), Real.sqrt_sq_eq_abs] at h1; exact h1.symm
    rw [hd_abs, henergy s, V0]; symm
    calc
      ε * (ε * dX s / S * dX s) / S = ε ^ 2 * (dX s ^ 2 / S ^ 2) := by ring
      _ = (X s - X s ^ 3) ^ 2 := by rw [hε, one_mul, hdx2]; field_simp
      _ = (1 / 2) * (X s - X s ^ 3) ^ 2 + (1 / 2) * (X s - X s ^ 3) ^ 2 := by ring
  have hint : IntervalIntegrable (fun s => dX s ^ 2 / (2 * S ^ 2) + V0 (X s)) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b; unfold V0; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hcomp s) hint]
  have hsub : G (X b) - G (X a) = ∫ u in (X a)..(X b), |u - u ^ 3| := by
    dsimp only [G]
    exact intervalIntegral.integral_interval_sub_left (μ := volume)
      ((by fun_prop : Continuous fun v : ℝ => |v - v ^ 3|).intervalIntegrable 0 (X b))
      ((by fun_prop : Continuous fun v : ℝ => |v - v ^ 3|).intervalIntegrable 0 (X a))
  rw [← hsub]; ring

/-- Maupertuis quadrature identity along a nondecreasing zero-energy arc
`dX^2 / (2 S^2) = V_0(X)`: `∫_a^b [dX^2/(2 S^2) + V_0(X)] ds = (1/S) ∫_{X(a)}^{X(b)} |X - X^3| dX`.
-/
theorem maupertuis_quadrature_nonneg {X dX : ℝ → ℝ} {S a b : ℝ} (hS : 0 < S)
    (hX : Continuous X) (hdX_cont : Continuous dX) (hdX : ∀ s, HasDerivAt X (dX s) s)
    (hnonneg : ∀ s, 0 ≤ dX s) (henergy : ∀ s, dX s ^ 2 / (2 * S ^ 2) = V0 (X s)) :
    ∫ s in a..b, (dX s ^ 2 / (2 * S ^ 2) + V0 (X s)) =
      (1 / S) * ∫ u in (X a)..(X b), |u - u ^ 3| :=
  maupertuis_quadrature_aux hS (by norm_num) hX hdX_cont hdX (fun s => by simpa using hnonneg s)
    henergy

/-- Maupertuis quadrature identity along a nonincreasing zero-energy arc
`dX^2 / (2 S^2) = V_0(X)`: `∫_a^b [dX^2/(2 S^2) + V_0(X)] ds = (1/S) ∫_{X(b)}^{X(a)} |X - X^3| dX`.
-/
theorem maupertuis_quadrature_nonpos {X dX : ℝ → ℝ} {S a b : ℝ} (hS : 0 < S)
    (hX : Continuous X) (hdX_cont : Continuous dX) (hdX : ∀ s, HasDerivAt X (dX s) s)
    (hnonpos : ∀ s, dX s ≤ 0) (henergy : ∀ s, dX s ^ 2 / (2 * S ^ 2) = V0 (X s)) :
    ∫ s in a..b, (dX s ^ 2 / (2 * S ^ 2) + V0 (X s)) =
      (1 / S) * ∫ u in (X b)..(X a), |u - u ^ 3| := by
  have h := maupertuis_quadrature_aux (a := a) (b := b) hS (by norm_num : (-1 : ℝ) ^ 2 = 1)
    hX hdX_cont hdX (fun s => by linarith [hnonpos s]) henergy
  rw [h, intervalIntegral.integral_symm (X a) (X b)]; ring

/-- Endpoint layer action `h(X)` for a boundary layer joining `X` to the saddle `0`. -/
def layerActionToZero (X : ℝ) : ℝ := hQuartic X

/-- Endpoint layer action `1/4 - h(X)` for a boundary layer joining `X` to `±1`. -/
def layerActionToUnit (X : ℝ) : ℝ := 1 / 4 - hQuartic X

theorem layerActionToUnit_eq_sq (X : ℝ) : layerActionToUnit X = (1 / 4) * (X ^ 2 - 1) ^ 2 := by
  unfold layerActionToUnit hQuartic; ring

theorem layerAction_complementarity (X : ℝ) :
    layerActionToZero X + layerActionToUnit X = 1 / 4 := by
  unfold layerActionToZero layerActionToUnit; ring

/-- Leading-order action constant `W_0 = (1/S) (A(X_0) + n/4 + A(X_f))`. -/
def leadingActionConst (n : ℕ) (S A0 Af : ℝ) : ℝ := (1 / S) * (A0 + (n : ℝ) / 4 + Af)

/-- Closed-form effective Lagrangian `L({s_i}; X_f)` of the `n`-layer matched-asymptotic
solution. -/
def effectiveLagrangian (n : ℕ) (Λ S κ Xc μb sgnμ X0 Xf A0 Af : ℝ)
    (saddle m γL γR : Fin (n + 1) → ℝ) (s : Fin n → ℝ) : ℝ :=
  Λ * (leadingActionConst n S A0 Af - (sgnμ / S) * (hQuartic Xf - hQuartic X0) +
    (μb / (2 * S)) * (Xf - Xc) ^ 2 +
    κ * ∑ j : Fin (n + 1), V1 Xc (saddle j) * layerGap n s j +
    (2 / S) * ∑ j : Fin (n + 1), m j * γL j * γR j * Real.exp (-m j * S * layerGap n s j))

theorem effectiveLagrangian_eq_restrictedAction (n : ℕ) (Λ S κ Xc μb sgnμ X0 Xf A0 Af : ℝ)
    (saddle m γL γR : Fin (n + 1) → ℝ) (s : Fin n → ℝ) :
    Λ * (restrictedAction n (leadingActionConst n S A0 Af) κ S Xc saddle m γL γR s -
      (sgnμ / S) * (hQuartic Xf - hQuartic X0) + (μb / (2 * S)) * (Xf - Xc) ^ 2) =
    effectiveLagrangian n Λ S κ Xc μb sgnμ X0 Xf A0 Af saddle m γL γR s := by
  unfold restrictedAction effectiveLagrangian; ring

/-- Connection between `reducedCost` and `effectiveLagrangian` when the action equals
`restrictedAction`. -/
theorem reducedCost_eq_effectiveLagrangian {n : ℕ} {Λ S κ Xc μb sgnμ X0 Xf A0 Af : ℝ}
    {saddle m γL γR : Fin (n + 1) → ℝ} {s : Fin n → ℝ} {X : ℝ → ℝ}
    (hX1 : X 1 = Xf)
    (hW : ∫ t in (0 : ℝ)..1, (deriv X t ^ 2 / (2 * S ^ 2) + V κ Xc (X t)) =
      restrictedAction n (leadingActionConst n S A0 Af) κ S Xc saddle m γL γR s) :
    reducedCost Λ S κ Xc μb sgnμ X0 X =
      effectiveLagrangian n Λ S κ Xc μb sgnμ X0 Xf A0 Af saddle m γL γR s := by
  unfold reducedCost
  rw [hX1, hW]
  exact effectiveLagrangian_eq_restrictedAction n Λ S κ Xc μb sgnμ X0 Xf A0 Af saddle m γL γR s

end
end Papers.arxiv_2607_16188
