module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Anindya Ghose-Choudhury,
   "Accessing Levinson-Smith and Liénard equations in a nonlinear framework of quantum
   mechanics", arXiv:2602.04747 (v4), https://arxiv.org/abs/2602.04747v4. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04747/README.md.
-/

public import Papers.arxiv_2602_04747.QuantumSystem
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Levinson-Smith Form, PDM First Integral, and Solitonic Solutions

This module formalizes the Levinson-Smith differential equation form (eqs. `(18)` and
`(20)`–`(21)`), Jacobi Last Multiplier (JLM) logarithmic derivative (eq. `(22)`),
position-dependent mass (PDM) first integrals on both `0 < x` and `x < 0` branches
(eqs. `(23)`–`(25)`), quadrature reduction including the explicit interval-integral form
(eqs. `(27)`–`(28)`), logarithmic-derivative `y` recovery for `b = 0` (eq. `(31)`), and
the exact `sech^2` solitonic solutions (eqs. `(29)`–`(30)` and `(32)`–`(33)`), including
negative derivative branches on `t > 0`, coupled ODE verification, asymptotic decay, and
the Figure 1 parameter boundary check. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04747

section LevinsonSmithAndPDM

/-- General second-order Levinson-Smith ODE (eq. (20)) at `t`:
`s'' + J(s) * (s')^2 + F(s) * s' + G(s) = 0`. -/
def IsLevinsonSmithODE (J F G : ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt s (deriv s t) t ∧
    HasDerivAt (deriv s) (-(J (s t) * deriv s t ^ 2 + F (s t) * deriv s t + G (s t))) t

/-- Definitional formula for `IsLevinsonSmithODE`. -/
theorem isLevinsonSmithODE_def (J F G : ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    IsLevinsonSmithODE J F G s t =
      (HasDerivAt s (deriv s t) t ∧
        HasDerivAt (deriv s)
          (-(J (s t) * deriv s t ^ 2 + F (s t) * deriv s t + G (s t))) t) := by rfl

@[simp]
theorem isLevinsonSmithODE_iff (J F G : ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    IsLevinsonSmithODE J F G s t ↔
      HasDerivAt s (deriv s t) t ∧
        HasDerivAt (deriv s)
          (-(J (s t) * deriv s t ^ 2 + F (s t) * deriv s t + G (s t))) t := by rfl

/-- Extract the first-derivative relation from `IsLevinsonSmithODE`. -/
theorem IsLevinsonSmithODE.hasDerivAt {J F G s : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE J F G s t) : HasDerivAt s (deriv s t) t := by exact h.1

/-- Extract the second-derivative relation from `IsLevinsonSmithODE`. -/
theorem IsLevinsonSmithODE.hasDerivAt_deriv {J F G s : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE J F G s t) :
    HasDerivAt (deriv s) (-(J (s t) * deriv s t ^ 2 + F (s t) * deriv s t + G (s t))) t := by
  exact h.2

/-- Scalar residual identity `s'' + J(s)*(s')^2 + F(s)*s' + G(s) = 0`. -/
theorem IsLevinsonSmithODE.eq_zero {J F G s : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE J F G s t) :
    deriv (deriv s) t + J (s t) * deriv s t ^ 2 + F (s t) * deriv s t + G (s t) = 0 := by
  rw [h.hasDerivAt_deriv.deriv]; ring

/-- Jacobi Last Multiplier exponent `Λ = (2 * b + 3 * μ) / (2 * (b + μ))`
(eq. (22), `main.tex:231`). -/
def jlmLambda (μ b : ℝ) : ℝ := (2 * b + 3 * μ) / (2 * (b + μ))

/-- Definitional formula for `jlmLambda`. -/
theorem jlmLambda_def (μ : ℝ) : jlmLambda μ = fun b ↦ (2 * b + 3 * μ) / (2 * (b + μ)) := by rfl

@[simp]
theorem jlmLambda_apply (μ b : ℝ) : jlmLambda μ b = (2 * b + 3 * μ) / (2 * (b + μ)) := by rfl

/-- `IsLevinsonSmithODE12At` (eq. (18)) with `x' = deriv x` is the `F = 0`
Levinson-Smith equation (eq. (20)) with `J(x) = -Λ / x` and
`G(x) = (μ + b) * (2 * μ * N^2 * x + 8 * b * x^2)` (eq. (21)). -/
theorem isLevinsonSmithODE12At_iff_general (μ b N : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    IsLevinsonSmithODE12At μ b N x (deriv x) t ↔
      b + μ ≠ 0 ∧ x t ≠ 0 ∧
        IsLevinsonSmithODE (fun y ↦ -jlmLambda μ b / y) 0
          (fun y ↦ (μ + b) * (2 * μ * N ^ 2 * y + 8 * b * y ^ 2)) x t := by
  rw [isLevinsonSmithODE12At_iff, isLevinsonSmithODE_iff]
  simp only [Pi.zero_apply, zero_mul, add_zero, jlmLambda_apply]
  have hrhs :
      (2 * b + 3 * μ) / (2 * (b + μ)) * (deriv x t ^ 2 / x t) -
        (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2) =
      -(-((2 * b + 3 * μ) / (2 * (b + μ))) / x t * deriv x t ^ 2 +
        (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2)) := by ring
  rw [hrhs]

/-- Global equivalence between `IsLevinsonSmithODE12` (eq. (18)) and
`IsLevinsonSmithODE` (eq. (20)). -/
theorem isLevinsonSmithODE12_iff_general (μ b N : ℝ) (x : ℝ → ℝ) :
    IsLevinsonSmithODE12 μ b N x ↔
      ∀ t : ℝ, b + μ ≠ 0 ∧ x t ≠ 0 ∧
        IsLevinsonSmithODE (fun y ↦ -jlmLambda μ b / y) 0
          (fun y ↦ (μ + b) * (2 * μ * N ^ 2 * y + 8 * b * y ^ 2)) x t := by
  rw [isLevinsonSmithODE12_iff]
  exact forall_congr' fun t ↦ isLevinsonSmithODE12At_iff_general μ b N x t

/-- Position-dependent mass `ℳ(x) = x ^ (-2 * Λ)` (eq. (24)). -/
def pdmMass (μ b x : ℝ) : ℝ := x ^ (-2 * jlmLambda μ b)

/-- Definitional formula for `pdmMass`. -/
theorem pdmMass_def (μ b : ℝ) : pdmMass μ b = fun x ↦ x ^ (-2 * jlmLambda μ b) := by rfl

@[simp]
theorem pdmMass_apply (μ b x : ℝ) : pdmMass μ b x = x ^ (-2 * jlmLambda μ b) := by rfl

/-- Exponential-integral representation `exp(-2 * Λ * log x) = pdmMass μ b x` for `0 < x`. -/
theorem pdmMass_eq_exp_mul_log (μ b : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * jlmLambda μ b * Real.log x) = pdmMass μ b x := by
  rw [pdmMass_apply, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]

/-- Position-dependent potential
`V(x) = -2*(μ + b)^2*(N^2*x^(-μ/(μ+b)) - 4*x^(b/(μ+b)))` (eq. (25)). -/
def pdmPotential (μ b N x : ℝ) : ℝ :=
  -2 * (μ + b) ^ 2 * (N ^ 2 * x ^ (-μ / (μ + b)) - 4 * x ^ (b / (μ + b)))

/-- Definitional formula for `pdmPotential`. -/
theorem pdmPotential_def (μ b N : ℝ) :
    pdmPotential μ b N =
      fun x ↦ -2 * (μ + b) ^ 2 * (N ^ 2 * x ^ (-μ / (μ + b)) - 4 * x ^ (b / (μ + b))) := by rfl

@[simp]
theorem pdmPotential_apply (μ b N x : ℝ) :
    pdmPotential μ b N x =
      -2 * (μ + b) ^ 2 * (N ^ 2 * x ^ (-μ / (μ + b)) - 4 * x ^ (b / (μ + b))) := by rfl

/-- First integral `ℰ(x, v) = (1/2) * ℳ(x) * v^2 + V(x)` for the PDM system
(eq. (23)). -/
def pdmEnergy (μ b N x v : ℝ) : ℝ :=
  (1 / 2) * pdmMass μ b x * v ^ 2 + pdmPotential μ b N x

/-- Definitional formula for `pdmEnergy`. -/
theorem pdmEnergy_def (μ b N : ℝ) :
    pdmEnergy μ b N = fun x v ↦ (1 / 2) * pdmMass μ b x * v ^ 2 + pdmPotential μ b N x := by rfl

@[simp]
theorem pdmEnergy_apply (μ b N x v : ℝ) :
    pdmEnergy μ b N x v = (1 / 2) * pdmMass μ b x * v ^ 2 + pdmPotential μ b N x := by rfl

/-- Logarithmic derivative `d/dx log(x ^ (-Λ)) = -Λ / x` (eq. (22), `main.tex:231`) for
`0 < x` and `b + μ ≠ 0`. -/
theorem hasDerivAt_log_jlm (μ b : ℝ) {x : ℝ} (hx : 0 < x) (hμb : b + μ ≠ 0) :
    HasDerivAt (fun y ↦ Real.log (y ^ (-jlmLambda μ b))) (-jlmLambda μ b / x) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ (-jlmLambda μ b))
      (-jlmLambda μ b * x ^ (-jlmLambda μ b - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hpos : x ^ (-jlmLambda μ b) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hlog := hp.log hpos
  have hr : (-jlmLambda μ b * x ^ (-jlmLambda μ b - 1)) / x ^ (-jlmLambda μ b) =
      -jlmLambda μ b / x := by
    rw [Real.rpow_sub_one hx.ne', jlmLambda_apply]
    have hpow : x ^ (-((2 * b + 3 * μ) / (2 * (b + μ)))) ≠ 0 :=
      (Real.rpow_pos_of_pos hx _).ne'
    field_simp [hμb, hx.ne', hpow]
  rwa [hr] at hlog

/-- Literal derivative of `(Real.log y) ^ (-jlmLambda μ b)` for `1 < x` (eq. (22),
`main.tex:231` writes `d(ln(x)^{-Λ})/dx`, placing the exponent outside `ln(x)`). -/
theorem hasDerivAt_literalJLM (μ b : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y ↦ Real.log y ^ (-jlmLambda μ b))
      (-jlmLambda μ b * Real.log x ^ (-jlmLambda μ b - 1) / x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ (-jlmLambda μ b))
      (-jlmLambda μ b * Real.log x ^ (-jlmLambda μ b - 1)) (Real.log x) :=
    Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')
  exact (hd.comp x (Real.hasDerivAt_log hx0.ne')).congr_deriv (by ring)

/-- Counterexample showing the literal eq. (22) (`main.tex:231`) formula
`(Real.log y) ^ (-jlmLambda μ b)` does not differentiate to `-jlmLambda μ b / x` at
`μ = 1, b = 0, x = Real.exp 2`. -/
theorem literalJLM_deriv_ne :
    deriv (fun y : ℝ ↦ Real.log y ^ (-jlmLambda 1 0)) (Real.exp 2) ≠
      -jlmLambda 1 0 / Real.exp 2 := by
  have hx : (1 : ℝ) < Real.exp 2 := by simp
  rw [(hasDerivAt_literalJLM 1 0 hx).deriv]
  have hlam : jlmLambda 1 0 = 3 / 2 := by rw [jlmLambda_apply]; norm_num
  have hlog : Real.log (Real.exp 2) = 2 := Real.log_exp 2
  rw [hlam, hlog]
  have hrpow_lt : (2 : ℝ) ^ ((-3 - 2) / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  intro heq
  have hmul := congrArg (· * Real.exp 2) heq
  field_simp [hexp_ne] at hmul
  linarith

/-- Derivative of `pdmPotential` (eq. (25)):
`V'(x) = ℳ(x) * (μ + b) * (2 * μ * N^2 * x + 8 * b * x^2)` for `0 < x` and `μ + b ≠ 0`
(holding even when `b = 0` or `μ = 0`). -/
theorem hasDerivAt_pdmPotential (μ b N : ℝ) {x : ℝ} (hx : 0 < x) (hμb : μ + b ≠ 0) :
    HasDerivAt (pdmPotential μ b N)
      (pdmMass μ b x * ((μ + b) * (2 * μ * N ^ 2 * x + 8 * b * x ^ 2))) x := by
  have hbm : b + μ ≠ 0 := by rwa [add_comm]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (-μ / (μ + b)))
      ((-μ / (μ + b)) * x ^ (-μ / (μ + b) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (b / (μ + b)))
      ((b / (μ + b)) * x ^ (b / (μ + b) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd : HasDerivAt (pdmPotential μ b N)
      (-2 * (μ + b) ^ 2 *
        (N ^ 2 * ((-μ / (μ + b)) * x ^ (-μ / (μ + b) - 1)) -
         4 * ((b / (μ + b)) * x ^ (b / (μ + b) - 1)))) x := by
    rw [pdmPotential_def]
    exact ((h1.const_mul (N ^ 2)).sub (h2.const_mul 4)).const_mul (-2 * (μ + b) ^ 2)
  have hexp1 : -2 * jlmLambda μ b + 1 = -μ / (μ + b) - 1 := by
    rw [jlmLambda_apply]; field_simp [hμb, hbm]; ring
  have hexp2 : -2 * jlmLambda μ b + 2 = b / (μ + b) - 1 := by
    rw [jlmLambda_apply]; field_simp [hμb, hbm]; ring
  have hx1 : x ^ (-μ / (μ + b) - 1) = x ^ (-2 * jlmLambda μ b) * x := by
    rw [← hexp1, Real.rpow_add_one hx.ne']
  have hx2 : x ^ (b / (μ + b) - 1) = x ^ (-2 * jlmLambda μ b) * x ^ 2 := by
    rw [← hexp2, Real.rpow_add hx, Real.rpow_two]
  convert hd using 1
  rw [hx1, hx2, pdmMass_apply]
  field_simp [hμb]; ring

/-- Conservation of the PDM first integral (eq. (23)) along any positive
pointwise solution of eq. (18). -/
theorem hasDerivAt_pdmEnergy_zero {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) (hx : 0 < x t) :
    HasDerivAt (fun s ↦ pdmEnergy μ b N (x s) (x' s)) 0 t := by
  have hμb : μ + b ≠ 0 := by rw [add_comm]; exact h.add_ne_zero
  have hmass_pt : HasDerivAt (pdmMass μ b)
      ((-2 * jlmLambda μ b) * x t ^ (-2 * jlmLambda μ b - 1)) (x t) := by
    rw [pdmMass_def]; exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hmass := hmass_pt.comp t h.hasDerivAt
  have hvsq := h.hasDerivAt_deriv.pow 2
  have hkin := (hmass.const_mul (1 / 2)).fun_mul hvsq
  have hpot := (hasDerivAt_pdmPotential μ b N hx hμb).comp t h.hasDerivAt
  have htot := hkin.fun_add hpot
  simp only [pdmEnergy_apply]
  refine htot.congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne', ← pdmMass_apply, jlmLambda_apply]
  have hxne : x t ≠ 0 := hx.ne'
  have hbm : b + μ ≠ 0 := h.add_ne_zero
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat]
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  field_simp [hxne, hbm]; ring

/-- Global conservation of `pdmEnergy` (eq. (23)) along any positive
global solution of eq. (18). -/
theorem pdmEnergy_eq_const_of_sol {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (hx : ∀ t : ℝ, 0 < x t) (t : ℝ) :
    pdmEnergy μ b N (x t) (deriv x t) = pdmEnergy μ b N (x 0) (deriv x 0) := by
  have hd : Differentiable ℝ (fun s ↦ pdmEnergy μ b N (x s) (deriv x s)) :=
    fun s ↦ (hasDerivAt_pdmEnergy_zero (h.at s) (hx s)).differentiableAt
  have h0 : ∀ s : ℝ, deriv (fun u ↦ pdmEnergy μ b N (x u) (deriv x u)) s = 0 :=
    fun s ↦ (hasDerivAt_pdmEnergy_zero (h.at s) (hx s)).deriv
  exact is_const_of_deriv_eq_zero hd h0 t 0

/-- Sign-adjusted position-dependent potential on the `x < 0` branch (`main.tex:256`, cf.
eq. (25)):
`V₋(x) = -2 * (μ + b)^2 * (N^2 * |x|^(-μ/(μ+b)) + 4 * |x|^(b/(μ+b)))`. -/
def pdmPotentialNeg (μ b N x : ℝ) : ℝ :=
  -2 * (μ + b) ^ 2 * (N ^ 2 * |x| ^ (-μ / (μ + b)) + 4 * |x| ^ (b / (μ + b)))

/-- Definitional formula for `pdmPotentialNeg`. -/
theorem pdmPotentialNeg_def (μ b N : ℝ) :
    pdmPotentialNeg μ b N =
      fun x ↦ -2 * (μ + b) ^ 2 * (N ^ 2 * |x| ^ (-μ / (μ + b)) + 4 * |x| ^ (b / (μ + b))) := by
  rfl

@[simp]
theorem pdmPotentialNeg_apply (μ b N x : ℝ) :
    pdmPotentialNeg μ b N x =
      -2 * (μ + b) ^ 2 * (N ^ 2 * |x| ^ (-μ / (μ + b)) + 4 * |x| ^ (b / (μ + b))) := by rfl

/-- First integral `ℰ₋(x, v) = (1/2) * |x|^(-2*Λ) * v^2 + V₋(x)` on the `x < 0` branch
(`main.tex:256`, cf. eq. (23)). -/
def pdmEnergyNeg (μ b N x v : ℝ) : ℝ :=
  (1 / 2) * |x| ^ (-2 * jlmLambda μ b) * v ^ 2 + pdmPotentialNeg μ b N x

/-- Definitional formula for `pdmEnergyNeg`. -/
theorem pdmEnergyNeg_def (μ b N : ℝ) :
    pdmEnergyNeg μ b N =
      fun x v ↦ (1 / 2) * |x| ^ (-2 * jlmLambda μ b) * v ^ 2 + pdmPotentialNeg μ b N x := by rfl

@[simp]
theorem pdmEnergyNeg_apply (μ b N x v : ℝ) :
    pdmEnergyNeg μ b N x v =
      (1 / 2) * |x| ^ (-2 * jlmLambda μ b) * v ^ 2 + pdmPotentialNeg μ b N x := by rfl

private lemma hasDerivAt_abs_rpow_of_neg (p : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 1) * (-1)) x := by
  have hev : (abs : ℝ → ℝ) =ᶠ[nhds x] fun y ↦ -y :=
    (eventually_lt_nhds hx).mono fun y hy ↦ abs_of_neg hy
  have habs : HasDerivAt abs (-1) x := ((hasDerivAt_id x).neg).congr_of_eventuallyEq hev
  have hr : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * |x| ^ (p - 1)) |x| :=
    Real.hasDerivAt_rpow_const (Or.inl (abs_pos.mpr hx.ne).ne')
  exact hr.comp x habs

private lemma hasDerivAt_pdmPotentialNeg (μ b N : ℝ) {x : ℝ} (hx : x < 0) (hμb : μ + b ≠ 0) :
    HasDerivAt (pdmPotentialNeg μ b N)
      (-(|x| ^ (-2 * jlmLambda μ b) *
        ((μ + b) * (2 * μ * N ^ 2 * |x| - 8 * b * |x| ^ 2)))) x := by
  have hbm : b + μ ≠ 0 := by rwa [add_comm]
  have habs_pos : 0 < |x| := abs_pos.mpr hx.ne
  have h1 := hasDerivAt_abs_rpow_of_neg (-μ / (μ + b)) hx
  have h2 := hasDerivAt_abs_rpow_of_neg (b / (μ + b)) hx
  have hd : HasDerivAt (pdmPotentialNeg μ b N)
      (-2 * (μ + b) ^ 2 *
        (N ^ 2 * ((-μ / (μ + b)) * |x| ^ (-μ / (μ + b) - 1) * (-1)) +
         4 * ((b / (μ + b)) * |x| ^ (b / (μ + b) - 1) * (-1)))) x := by
    rw [pdmPotentialNeg_def]
    exact ((h1.const_mul (N ^ 2)).add (h2.const_mul 4)).const_mul (-2 * (μ + b) ^ 2)
  have hexp1 : -2 * jlmLambda μ b + 1 = -μ / (μ + b) - 1 := by
    rw [jlmLambda_apply]; field_simp [hμb, hbm]; ring
  have hexp2 : -2 * jlmLambda μ b + 2 = b / (μ + b) - 1 := by
    rw [jlmLambda_apply]; field_simp [hμb, hbm]; ring
  have hx1 : |x| ^ (-μ / (μ + b) - 1) = |x| ^ (-2 * jlmLambda μ b) * |x| := by
    rw [← hexp1, Real.rpow_add_one habs_pos.ne']
  have hx2 : |x| ^ (b / (μ + b) - 1) = |x| ^ (-2 * jlmLambda μ b) * |x| ^ 2 := by
    rw [← hexp2, Real.rpow_add habs_pos, Real.rpow_two]
  convert hd using 1
  rw [hx1, hx2]
  field_simp [hμb]; ring

/-- Conservation of the sign-adjusted PDM first integral along any negative pointwise solution
`x t < 0` of eq. (18) (`\label{nlqm11}`, `main.tex:256`). -/
theorem hasDerivAt_pdmEnergyNeg_zero {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) (hx : x t < 0) :
    HasDerivAt (fun s ↦ pdmEnergyNeg μ b N (x s) (x' s)) 0 t := by
  have hμb : μ + b ≠ 0 := by rw [add_comm]; exact h.add_ne_zero
  have habs_pos : 0 < |x t| := abs_pos.mpr hx.ne
  have habs_neg : |x t| = -x t := abs_of_neg hx
  have hmass_pt : HasDerivAt (fun y : ℝ ↦ |y| ^ (-2 * jlmLambda μ b))
      ((-2 * jlmLambda μ b) * |x t| ^ (-2 * jlmLambda μ b - 1) * (-1)) (x t) :=
    hasDerivAt_abs_rpow_of_neg (-2 * jlmLambda μ b) hx
  have hmass := hmass_pt.comp t h.hasDerivAt
  have hvsq := h.hasDerivAt_deriv.pow 2
  have hkin := (hmass.const_mul (1 / 2)).fun_mul hvsq
  have hpot := (hasDerivAt_pdmPotentialNeg μ b N hx hμb).comp t h.hasDerivAt
  have htot := hkin.fun_add hpot
  simp only [pdmEnergyNeg_apply]
  refine htot.congr_deriv ?_
  rw [Real.rpow_sub_one habs_pos.ne', jlmLambda_apply]
  have hxne : x t ≠ 0 := hx.ne
  have hbm : b + μ ≠ 0 := h.add_ne_zero
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat]
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, habs_neg]
  field_simp [hxne, hbm]; ring

/-- Global conservation of `pdmEnergyNeg` along any negative global solution of eq. (18)
(`\label{nlqm11}`, `main.tex:256`). -/
theorem pdmEnergyNeg_eq_const_of_sol {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (hx : ∀ t : ℝ, x t < 0) (t : ℝ) :
    pdmEnergyNeg μ b N (x t) (deriv x t) = pdmEnergyNeg μ b N (x 0) (deriv x 0) := by
  have hd : Differentiable ℝ (fun s ↦ pdmEnergyNeg μ b N (x s) (deriv x s)) :=
    fun s ↦ (hasDerivAt_pdmEnergyNeg_zero (h.at s) (hx s)).differentiableAt
  have h0 : ∀ s : ℝ, deriv (fun u ↦ pdmEnergyNeg μ b N (x u) (deriv x u)) s = 0 :=
    fun s ↦ (hasDerivAt_pdmEnergyNeg_zero (h.at s) (hx s)).deriv
  exact is_const_of_deriv_eq_zero hd h0 t 0

/-- Equivalence between `pdmEnergy μ b N x v = E` (eq. (23)) and the
separated level-surface quadrature equation (eq. (27)). -/
theorem pdmEnergy_eq_iff (μ b N x v E : ℝ) (hx : 0 < x) (hμb : μ + b ≠ 0) :
    pdmEnergy μ b N x v = E ↔
      v ^ 2 = 2 * E * x ^ ((3 * μ + 2 * b) / (μ + b)) +
        4 * (μ + b) ^ 2 * N ^ 2 * x ^ 2 - 16 * (μ + b) ^ 2 * x ^ 3 := by
  have hbm : b + μ ≠ 0 := by rwa [add_comm]
  have hfac_pos : 0 < 2 * x ^ ((3 * μ + 2 * b) / (μ + b)) :=
    mul_pos two_pos (Real.rpow_pos_of_pos hx _)
  have hexp0 : -2 * jlmLambda μ b + (3 * μ + 2 * b) / (μ + b) = 0 := by
    rw [jlmLambda_apply]; field_simp [hμb, hbm]; ring
  have hexp2 : -μ / (μ + b) + (3 * μ + 2 * b) / (μ + b) = 2 := by
    field_simp [hμb]; ring
  have hexp3 : b / (μ + b) + (3 * μ + 2 * b) / (μ + b) = 3 := by
    field_simp [hμb]; ring
  have hp0 : x ^ (-2 * jlmLambda μ b) * x ^ ((3 * μ + 2 * b) / (μ + b)) = 1 := by
    rw [← Real.rpow_add hx, hexp0, Real.rpow_zero]
  have hp2 : x ^ (-μ / (μ + b)) * x ^ ((3 * μ + 2 * b) / (μ + b)) = x ^ 2 := by
    rw [← Real.rpow_add hx, hexp2, Real.rpow_two]
  have hp3 : x ^ (b / (μ + b)) * x ^ ((3 * μ + 2 * b) / (μ + b)) = x ^ 3 := by
    rw [← Real.rpow_add hx, hexp3]; norm_cast
  have hmul_eq :
      pdmEnergy μ b N x v * (2 * x ^ ((3 * μ + 2 * b) / (μ + b))) =
        v ^ 2 - 4 * (μ + b) ^ 2 * N ^ 2 * x ^ 2 + 16 * (μ + b) ^ 2 * x ^ 3 := by
    rw [pdmEnergy_apply, pdmMass_apply, pdmPotential_apply]
    calc
      ((1 / 2) * x ^ (-2 * jlmLambda μ b) * v ^ 2 +
          -2 * (μ + b) ^ 2 * (N ^ 2 * x ^ (-μ / (μ + b)) - 4 * x ^ (b / (μ + b)))) *
          (2 * x ^ ((3 * μ + 2 * b) / (μ + b)))
        = v ^ 2 * (x ^ (-2 * jlmLambda μ b) * x ^ ((3 * μ + 2 * b) / (μ + b))) -
            4 * (μ + b) ^ 2 * N ^ 2 *
              (x ^ (-μ / (μ + b)) * x ^ ((3 * μ + 2 * b) / (μ + b))) +
            16 * (μ + b) ^ 2 *
              (x ^ (b / (μ + b)) * x ^ ((3 * μ + 2 * b) / (μ + b))) := by ring
      _ = v ^ 2 - 4 * (μ + b) ^ 2 * N ^ 2 * x ^ 2 + 16 * (μ + b) ^ 2 * x ^ 3 := by
          rw [hp0, hp2, hp3]; ring
  constructor
  · intro hE
    have hscaled : pdmEnergy μ b N x v * (2 * x ^ ((3 * μ + 2 * b) / (μ + b))) =
        E * (2 * x ^ ((3 * μ + 2 * b) / (μ + b))) := congrArg (· * _) hE
    rw [hmul_eq] at hscaled; linarith
  · intro hv
    apply mul_right_cancel₀ hfac_pos.ne'
    rw [hmul_eq, hv]; ring

/-- Quadrature inverse-derivative relation for eq. (28) (`\label{nlqm28}`, `main.tex:265`):
`(dt/dx)^2 = (2*E*x^((3*μ+2*b)/(μ+b)) + 4*(μ+b)^2*N^2*x^2 - 16*(μ+b)^2*x^3)⁻¹`. -/
theorem quadrature28_deriv_inv {μ b N E : ℝ} {x x' tInv : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hμb : μ + b ≠ 0) (hdx : HasDerivAt x (x' t) t) (hx' : x' t ≠ 0)
    (hE : pdmEnergy μ b N (x t) (x' t) = E) (htInv : HasDerivAt tInv (x' t)⁻¹ (x t)) :
    deriv tInv (x t) ^ 2 =
      (2 * E * x t ^ ((3 * μ + 2 * b) / (μ + b)) +
        4 * (μ + b) ^ 2 * N ^ 2 * x t ^ 2 - 16 * (μ + b) ^ 2 * x t ^ 3)⁻¹ ∧
      (deriv x t)⁻¹ ^ 2 =
        (2 * E * x t ^ ((3 * μ + 2 * b) / (μ + b)) +
          4 * (μ + b) ^ 2 * N ^ 2 * x t ^ 2 - 16 * (μ + b) ^ 2 * x t ^ 3)⁻¹ ∧
      0 < 2 * E * x t ^ ((3 * μ + 2 * b) / (μ + b)) +
        4 * (μ + b) ^ 2 * N ^ 2 * x t ^ 2 - 16 * (μ + b) ^ 2 * x t ^ 3 := by
  have hsq := (pdmEnergy_eq_iff μ b N (x t) (x' t) E hx hμb).mp hE
  have hrhs_pos :
      0 < 2 * E * x t ^ ((3 * μ + 2 * b) / (μ + b)) +
        4 * (μ + b) ^ 2 * N ^ 2 * x t ^ 2 - 16 * (μ + b) ^ 2 * x t ^ 3 := by
    rw [← hsq]; exact sq_pos_of_ne_zero hx'
  have hinv_eq :
      (x' t)⁻¹ ^ 2 =
        (2 * E * x t ^ ((3 * μ + 2 * b) / (μ + b)) +
          4 * (μ + b) ^ 2 * N ^ 2 * x t ^ 2 - 16 * (μ + b) ^ 2 * x t ^ 3)⁻¹ := by
    rw [← hsq, inv_pow]
  refine ⟨?_, ?_, hrhs_pos⟩ <;> [rwa [htInv.deriv]; rwa [hdx.deriv]]

/-- Local-inverse quadrature derivation for eq. (28) (`\label{nlqm28}`, `main.tex:265`) from
`HasDerivAt.of_local_left_inverse`. -/
theorem quadrature28_of_local_left_inverse {μ b N E : ℝ} {x x' tInv : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hμb : μ + b ≠ 0) (hdx : HasDerivAt x (x' t) t) (hx' : x' t ≠ 0)
    (hE : pdmEnergy μ b N (x t) (x' t) = E) (hcont : ContinuousAt tInv (x t))
    (ht0 : tInv (x t) = t) (hleft : ∀ᶠ y in nhds (x t), x (tInv y) = y) :
    HasDerivAt tInv (x' t)⁻¹ (x t) ∧
      deriv tInv (x t) ^ 2 =
        (2 * E * x t ^ ((3 * μ + 2 * b) / (μ + b)) +
          4 * (μ + b) ^ 2 * N ^ 2 * x t ^ 2 - 16 * (μ + b) ^ 2 * x t ^ 3)⁻¹ := by
  have hdx_at : HasDerivAt x (x' t) (tInv (x t)) := by rwa [ht0]
  have htInv := HasDerivAt.of_local_left_inverse hcont hdx_at hx' hleft
  exact ⟨htInv, (quadrature28_deriv_inv hx hμb hdx hx' hE htInv).1⟩

/-- Explicit interval-integral / FTC form of eq. (28) (`\label{nlqm28}`, `main.tex:265`). -/
theorem quadrature28_intervalIntegral {μ b N E s t₀ t : ℝ} {x x' : ℝ → ℝ}
    (hμb : μ + b ≠ 0) (hs : s = 1 ∨ s = -1)
    (hx : ∀ τ ∈ Set.uIcc t₀ t, 0 < x τ)
    (hdx : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt x (x' τ) τ)
    (hsign : ∀ τ ∈ Set.uIcc t₀ t, 0 < s * x' τ)
    (hE : ∀ τ ∈ Set.uIcc t₀ t, pdmEnergy μ b N (x τ) (x' τ) = E) :
    ∫ u in x t₀..x t,
      (Real.sqrt (2 * E * u ^ ((3 * μ + 2 * b) / (μ + b)) +
        4 * (μ + b) ^ 2 * N ^ 2 * u ^ 2 - 16 * (μ + b) ^ 2 * u ^ 3))⁻¹ =
      s * (t - t₀) := by
  let P : ℝ → ℝ := fun u ↦
    2 * E * u ^ ((3 * μ + 2 * b) / (μ + b)) +
      4 * (μ + b) ^ 2 * N ^ 2 * u ^ 2 - 16 * (μ + b) ^ 2 * u ^ 3
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (P u))⁻¹
  have hx_cont : ContinuousOn x (Set.uIcc t₀ t) :=
    fun τ hτ ↦ (hdx τ hτ).continuousAt.continuousWithinAt
  have hP_eq : ∀ τ ∈ Set.uIcc t₀ t, P (x τ) = x' τ ^ 2 := fun τ hτ ↦
    ((pdmEnergy_eq_iff μ b N (x τ) (x' τ) E (hx τ hτ) hμb).mp (hE τ hτ)).symm
  have hx'_ne : ∀ τ ∈ Set.uIcc t₀ t, x' τ ≠ 0 := by
    intro τ hτ h0
    have hlt := hsign τ hτ
    rw [h0, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have hP_pos_τ : ∀ τ ∈ Set.uIcc t₀ t, 0 < P (x τ) := by
    intro τ hτ
    rw [hP_eq τ hτ]
    exact sq_pos_of_ne_zero (hx'_ne τ hτ)
  have hP_cont : ContinuousOn P (Set.Ioi 0) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine continuousOn_const.mul ?_
      intro u hu
      exact (Real.continuousAt_rpow_const u _ (Or.inl (Set.mem_Ioi.mp hu).ne')).continuousWithinAt
    · exact (continuous_const.mul (continuous_pow 2)).continuousOn
    · exact (continuous_const.mul (continuous_pow 3)).continuousOn
  let U : Set ℝ := Set.Ioi 0 ∩ P ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U := hP_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hg_contU : ContinuousOn g U := by
    refine ContinuousOn.inv₀
      (Real.continuous_sqrt.comp_continuousOn (hP_cont.mono Set.inter_subset_left)) ?_
    intro u hu
    exact (Real.sqrt_pos.mpr (Set.mem_Ioi.mp hu.2)).ne'
  have huIcc_sub_U : Set.uIcc (x t₀) (x t) ⊆ U := by
    intro u hu
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_uIcc hx_cont hu
    exact ⟨hx τ hτ, hP_pos_τ τ hτ⟩
  have hx_mem_uIcc : ∀ τ ∈ Set.uIcc t₀ t, x τ ∈ Set.uIcc (x t₀) (x t) := by
    have hdiff : DifferentiableOn ℝ x (interior (Set.uIcc t₀ t)) := fun τ hτ ↦
      (hdx τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    have himg : x '' Set.uIcc t₀ t ⊆ Set.uIcc (x t₀) (x t) := by
      rcases hs with rfl | rfl
      · refine MonotoneOn.image_uIcc_subset ?_
        refine monotoneOn_of_deriv_nonneg (convex_uIcc t₀ t) hx_cont hdiff ?_
        intro τ hτ
        have hτ' := interior_subset hτ
        rw [(hdx τ hτ').deriv]
        have hpos := hsign τ hτ'
        rw [one_mul] at hpos
        exact hpos.le
      · refine AntitoneOn.image_uIcc_subset ?_
        refine antitoneOn_of_deriv_nonpos (convex_uIcc t₀ t) hx_cont hdiff ?_
        intro τ hτ
        have hτ' := interior_subset hτ
        rw [(hdx τ hτ').deriv]
        have hpos := hsign τ hτ'
        linarith
    intro τ hτ
    exact himg (Set.mem_image_of_mem x hτ)
  have hF_deriv :
      ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt (fun σ ↦ ∫ u in x t₀..x σ, g u) s τ := by
    intro τ hτ
    have hxτ_U : x τ ∈ U := huIcc_sub_U (hx_mem_uIcc τ hτ)
    have hsub : Set.uIcc (x t₀) (x τ) ⊆ U :=
      (Set.uIcc_subset_uIcc_left (hx_mem_uIcc τ hτ)).trans huIcc_sub_U
    have hint : IntervalIntegrable g MeasureTheory.volume (x t₀) (x τ) :=
      (hg_contU.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (nhds (x τ)) MeasureTheory.volume :=
      hg_contU.stronglyMeasurableAtFilter hU_open (x τ) hxτ_U
    have hcontAt : ContinuousAt g (x τ) := hg_contU.continuousAt (hU_open.mem_nhds hxτ_U)
    have hI := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
    refine (hI.comp τ (hdx τ hτ)).congr_deriv ?_
    change g (x τ) * x' τ = s
    change (Real.sqrt (P (x τ)))⁻¹ * x' τ = s
    rw [hP_eq τ hτ]
    have hpos := hsign τ hτ
    rcases hs with rfl | rfl
    · rw [one_mul] at hpos
      rw [Real.sqrt_sq hpos.le, inv_mul_cancel₀ hpos.ne']
    · have hneg : x' τ < 0 := by linarith
      rw [← neg_sq (x' τ), Real.sqrt_sq (neg_nonneg.mpr hneg.le)]
      field_simp [hneg.ne]
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_same, sub_zero] at hFTC
  change ∫ u in x t₀..x t, g u = s * (t - t₀)
  rw [← hFTC, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end LevinsonSmithAndPDM

section HyperbolicCalculus

private lemma hasDerivAt_mul_inv_cosh_sq (A ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2)
      (-2 * ω * (A * (Real.cosh (ω * t))⁻¹ ^ 2) * Real.tanh (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hinv := (Real.hasDerivAt_inv_cosh (ω * t)).comp t hlin
  have hm := (hinv.pow 2).const_mul A
  refine hm.congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.pow_apply]
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  push_cast
  ring

private lemma mul_inv_cosh_sq_first_order {A : ℝ} (hA : A ≠ 0) (ω t : ℝ) :
    deriv (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) t ^ 2 =
      4 * ω ^ 2 * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 2 -
        (4 * ω ^ 2 / A) * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 3 := by
  rw [(hasDerivAt_mul_inv_cosh_sq A ω t).deriv]
  have htanh : Real.tanh (ω * t) ^ 2 = 1 - (Real.cosh (ω * t))⁻¹ ^ 2 := by
    have h := Real.one_sub_tanh_sq (ω * t); rw [one_div, ← inv_pow] at h; linarith
  calc
    (-2 * ω * (A * (Real.cosh (ω * t))⁻¹ ^ 2) * Real.tanh (ω * t)) ^ 2
      = 4 * ω ^ 2 * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 2 * Real.tanh (ω * t) ^ 2 := by ring
    _ = 4 * ω ^ 2 * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 2 *
          (1 - (Real.cosh (ω * t))⁻¹ ^ 2) := by rw [htanh]
    _ = 4 * ω ^ 2 * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 2 -
          (4 * ω ^ 2 / A) * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 3 := by field_simp [hA]

private lemma hasDerivAt_deriv_mul_inv_cosh_sq {A : ℝ} (hA : A ≠ 0) (ω t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2)
      (4 * ω ^ 2 * (A * (Real.cosh (ω * t))⁻¹ ^ 2) -
        (6 * ω ^ 2 / A) * (A * (Real.cosh (ω * t))⁻¹ ^ 2) ^ 2) t := by
  let f : ℝ → ℝ := fun s ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2
  have hderiv_eq : deriv f = fun s ↦ -2 * ω * f s * Real.tanh (ω * s) :=
    funext fun s ↦ (hasDerivAt_mul_inv_cosh_sq A ω s).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have htanh_d := (Real.hasDerivAt_tanh (ω * t)).comp t hlin
  have hprod := ((hasDerivAt_mul_inv_cosh_sq A ω t).const_mul (-2 * ω)).fun_mul htanh_d
  have htanh_sq : Real.tanh (ω * t) ^ 2 = 1 - (Real.cosh (ω * t))⁻¹ ^ 2 := by
    have h := Real.one_sub_tanh_sq (ω * t); rw [one_div, ← inv_pow] at h; linarith
  have hcosh_inv : (Real.cosh (ω * t))⁻¹ ^ 2 = f t / A := by simp only [f]; field_simp [hA]
  have hr :
      (-2 * ω * (-2 * ω * f t * Real.tanh (ω * t))) * Real.tanh (ω * t) +
        (-2 * ω * f t) * ((1 / Real.cosh (ω * t) ^ 2) * ω) =
      4 * ω ^ 2 * f t - (6 * ω ^ 2 / A) * f t ^ 2 := by
    have h1 : 1 / Real.cosh (ω * t) ^ 2 = (Real.cosh (ω * t))⁻¹ ^ 2 := by rw [one_div, inv_pow]
    rw [h1]
    calc
      (-2 * ω * (-2 * ω * f t * Real.tanh (ω * t))) * Real.tanh (ω * t) +
          (-2 * ω * f t) * ((Real.cosh (ω * t))⁻¹ ^ 2 * ω)
        = 4 * ω ^ 2 * f t * Real.tanh (ω * t) ^ 2 -
            2 * ω ^ 2 * f t * (Real.cosh (ω * t))⁻¹ ^ 2 := by ring
      _ = 4 * ω ^ 2 * f t * (1 - f t / A) - 2 * ω ^ 2 * f t * (f t / A) := by
          rw [htanh_sq, hcosh_inv]
      _ = 4 * ω ^ 2 * f t - (6 * ω ^ 2 / A) * f t ^ 2 := by field_simp [hA]; ring
  rw [hderiv_eq]
  refine hprod.congr_deriv ?_
  dsimp only [Function.comp_apply]
  exact hr

private lemma mul_inv_cosh_sq_solves_nlqm12 {μ b N A ω : ℝ}
    (hμb : b + μ ≠ 0) (hA : A ≠ 0)
    (hc1 : 4 * jlmLambda μ b * ω ^ 2 - 2 * μ * (μ + b) * N ^ 2 = 4 * ω ^ 2)
    (hc2 : 4 * jlmLambda μ b * ω ^ 2 / A + 8 * b * (μ + b) = 6 * ω ^ 2 / A) :
    IsLevinsonSmithODE12 μ b N (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) := by
  let f : ℝ → ℝ := fun s ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2
  rw [isLevinsonSmithODE12_iff]; intro t; rw [isLevinsonSmithODE12At_iff]
  have hf_ne : f t ≠ 0 := mul_ne_zero hA (pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos _).ne'))
  have h1 := hasDerivAt_mul_inv_cosh_sq A ω t
  have h1_deriv : HasDerivAt f (deriv f t) t := by rw [h1.deriv]; exact h1
  have h2 := hasDerivAt_deriv_mul_inv_cosh_sq hA ω t
  have hsq := mul_inv_cosh_sq_first_order hA ω t
  have hode_rhs :
      (2 * b + 3 * μ) / (2 * (b + μ)) * (deriv f t ^ 2 / f t) -
        (μ + b) * (2 * μ * N ^ 2 * f t + 8 * b * f t ^ 2) =
      4 * ω ^ 2 * f t - (6 * ω ^ 2 / A) * f t ^ 2 := by
    rw [← jlmLambda_apply, hsq]
    have hdiv :
        (4 * ω ^ 2 * f t ^ 2 - (4 * ω ^ 2 / A) * f t ^ 3) / f t =
          4 * ω ^ 2 * f t - (4 * ω ^ 2 / A) * f t ^ 2 := by field_simp [hf_ne]
    rw [hdiv]
    calc
      jlmLambda μ b * (4 * ω ^ 2 * f t - (4 * ω ^ 2 / A) * f t ^ 2) -
          (μ + b) * (2 * μ * N ^ 2 * f t + 8 * b * f t ^ 2)
        = (4 * jlmLambda μ b * ω ^ 2 - 2 * μ * (μ + b) * N ^ 2) * f t -
            (4 * jlmLambda μ b * ω ^ 2 / A + 8 * b * (μ + b)) * f t ^ 2 := by ring
      _ = 4 * ω ^ 2 * f t - (6 * ω ^ 2 / A) * f t ^ 2 := by rw [hc1, hc2]
  rw [hode_rhs]; exact ⟨hμb, hf_ne, h1_deriv, h2⟩

private lemma mul_inv_cosh_sq_neg_deriv_of_pos {A ω t : ℝ}
    (hA : 0 < A) (hω : 0 ≤ ω) (ht : 0 ≤ t) {R : ℝ}
    (hsq : deriv (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) t ^ 2 = R) :
    deriv (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) t = -Real.sqrt R := by
  have hderiv_nonpos : deriv (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) t ≤ 0 := by
    rw [(hasDerivAt_mul_inv_cosh_sq A ω t).deriv]
    have htanh : 0 ≤ Real.tanh (ω * t) := Real.tanh_nonneg (mul_nonneg hω ht)
    have hmul : 0 ≤ 2 * ω * (A * (Real.cosh (ω * t))⁻¹ ^ 2) * Real.tanh (ω * t) := by positivity
    linarith
  have hneg : 0 ≤ -deriv (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) t :=
    neg_nonneg.mpr hderiv_nonpos
  rw [← neg_sq (deriv (fun s : ℝ ↦ A * (Real.cosh (ω * s))⁻¹ ^ 2) t)] at hsq
  have hrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq hneg] at hrt
  linarith

private lemma mul_inv_cosh_sq_tendsto_zero_atTop (A : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ A * (Real.cosh (ω * t))⁻¹ ^ 2) Filter.atTop (nhds 0) := by
  have hcosh : Filter.Tendsto (fun t : ℝ ↦ Real.cosh (ω * t)) Filter.atTop Filter.atTop := by
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · exact Real.tendsto_cosh_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hlt)
    · exact Real.tendsto_cosh_atTop.comp (Filter.tendsto_id.const_mul_atTop hgt)
  simpa only [Pi.inv_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
    (hcosh.inv_tendsto_atTop.pow 2).const_mul A

private lemma mul_inv_cosh_sq_tendsto_zero_atBot (A : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ A * (Real.cosh (ω * t))⁻¹ ^ 2) Filter.atBot (nhds 0) := by
  have hcosh : Filter.Tendsto (fun t : ℝ ↦ Real.cosh (ω * t)) Filter.atBot Filter.atTop := by
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · exact Real.tendsto_cosh_atTop.comp (Filter.tendsto_id.const_mul_atBot_of_neg hlt)
    · exact Real.tendsto_cosh_atBot.comp (Filter.tendsto_id.const_mul_atBot hgt)
  simpa only [Pi.inv_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
    (hcosh.inv_tendsto_atTop.pow 2).const_mul A

end HyperbolicCalculus

section SolitonicSolutions

/-- Solitonic solution (eq. (30), from eq. (29)) for `b = 0`:
`x(t) = (2 * μ^2 * N^2 / (8 * μ^2 - E)) * sech^2(N * μ * t)`. -/
def xSol30 (μ N E t : ℝ) : ℝ :=
  (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) * (Real.cosh (N * μ * t))⁻¹ ^ 2

/-- Definitional formula for `xSol30`. -/
theorem xSol30_def (μ N E : ℝ) :
    xSol30 μ N E =
      fun t ↦ (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) * (Real.cosh (N * μ * t))⁻¹ ^ 2 := by rfl

@[simp]
theorem xSol30_apply (μ N E t : ℝ) :
    xSol30 μ N E t =
      (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) * (Real.cosh (N * μ * t))⁻¹ ^ 2 := by rfl

/-- Positivity of `xSol30` when `μ ≠ 0`, `N ≠ 0`, and `E < 8 * μ ^ 2`. -/
theorem xSol30_pos {μ N E : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hE : E < 8 * μ ^ 2) (t : ℝ) :
    0 < xSol30 μ N E t := by
  rw [xSol30_apply]
  have hnum : 0 < 2 * μ ^ 2 * N ^ 2 := by positivity
  have hden : 0 < 8 * μ ^ 2 - E := sub_pos.mpr hE
  have hsech : 0 < (Real.cosh (N * μ * t))⁻¹ ^ 2 := by positivity
  exact mul_pos (div_pos hnum hden) hsech

/-- Negativity of `xSol30` when `μ ≠ 0`, `N ≠ 0`, and `8 * μ ^ 2 < E`. -/
theorem xSol30_neg_of_gt {μ N E : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hE : 8 * μ ^ 2 < E)
    (t : ℝ) : xSol30 μ N E t < 0 := by
  rw [xSol30_apply]
  have hnum : 0 < 2 * μ ^ 2 * N ^ 2 := by positivity
  have hden : 8 * μ ^ 2 - E < 0 := sub_neg.mpr hE
  have hsech : 0 < (Real.cosh (N * μ * t))⁻¹ ^ 2 := by positivity
  exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hnum hden) hsech

/-- Derivative formula for `xSol30`. -/
theorem xSol30_hasDerivAt (μ N E t : ℝ) :
    HasDerivAt (xSol30 μ N E) (-2 * (N * μ) * xSol30 μ N E t * Real.tanh (N * μ * t)) t := by
  rw [xSol30_def]
  exact hasDerivAt_mul_inv_cosh_sq (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) (N * μ) t

/-- First-order squared equation for `xSol30` (from eq. (29)). -/
theorem xSol30_first_order {μ N E : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hE : E < 8 * μ ^ 2) (t : ℝ) :
    deriv (xSol30 μ N E) t ^ 2 =
      4 * μ ^ 2 * N ^ 2 * xSol30 μ N E t ^ 2 + (2 * E - 16 * μ ^ 2) * xSol30 μ N E t ^ 3 := by
  have hsub : 8 * μ ^ 2 - E ≠ 0 := (sub_pos.mpr hE).ne'
  have hA : 2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hμ))
      (pow_ne_zero 2 hN)) hsub
  have hc2 : 4 * (N * μ) ^ 2 / (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) = 16 * μ ^ 2 - 2 * E := by
    field_simp [hμ, hN, hsub]; ring
  rw [xSol30_def, mul_inv_cosh_sq_first_order hA (N * μ) t, hc2]; ring

/-- `xSol30` has constant PDM energy `E` (eq. (23)) when `μ ≠ 0`, `N ≠ 0`,
`E < 8 * μ ^ 2`. -/
theorem xSol30_energy {μ N E : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hE : E < 8 * μ ^ 2) (t : ℝ) :
    pdmEnergy μ 0 N (xSol30 μ N E t) (deriv (xSol30 μ N E) t) = E := by
  have hxpos := xSol30_pos hμ hN hE t
  have hμ0 : μ + 0 ≠ 0 := by simpa using hμ
  rw [pdmEnergy_eq_iff μ 0 N (xSol30 μ N E t) (deriv (xSol30 μ N E) t) E hxpos hμ0]
  have hexp : (3 * μ + 2 * 0) / (μ + 0) = (3 : ℝ) := by field_simp [hμ]; ring
  rw [hexp, show (xSol30 μ N E t) ^ (3 : ℝ) = xSol30 μ N E t ^ 3 by norm_cast]
  rw [xSol30_first_order hμ hN hE t]; ring

/-- `xSol30` solves the second-order Levinson-Smith ODE (eq. (18)) with
`b = 0`. -/
theorem xSol30_solves_nlqm12 {μ N E : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hE : E < 8 * μ ^ 2) :
    IsLevinsonSmithODE12 μ 0 N (xSol30 μ N E) := by
  have hμ0 : 0 + μ ≠ 0 := by simpa using hμ
  have hsub : 8 * μ ^ 2 - E ≠ 0 := (sub_pos.mpr hE).ne'
  have hA : 2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hμ))
      (pow_ne_zero 2 hN)) hsub
  have hc1 : 4 * jlmLambda μ 0 * (N * μ) ^ 2 - 2 * μ * (μ + 0) * N ^ 2 = 4 * (N * μ) ^ 2 := by
    rw [jlmLambda_apply]; field_simp [hμ]; ring
  have hc2 :
      4 * jlmLambda μ 0 * (N * μ) ^ 2 / (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) +
        8 * 0 * (μ + 0) =
      6 * (N * μ) ^ 2 / (2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E)) := by
    rw [jlmLambda_apply]; field_simp [hμ, hN, hsub]; ring
  rw [xSol30_def]; exact mul_inv_cosh_sq_solves_nlqm12 hμ0 hA hc1 hc2

/-- Negative derivative branch of `xSol30` for `0 < N * μ` and `0 < t`
(eq. (29)). -/
theorem xSol30_neg_deriv_of_pos {μ N E : ℝ} (hNμ : 0 < N * μ) (hE : E < 8 * μ ^ 2)
    {t : ℝ} (ht : 0 < t) :
    deriv (xSol30 μ N E) t =
      -Real.sqrt (4 * μ ^ 2 * N ^ 2 * xSol30 μ N E t ^ 2 +
        (2 * E - 16 * μ ^ 2) * xSol30 μ N E t ^ 3) := by
  have hN : N ≠ 0 := (mul_ne_zero_iff.mp hNμ.ne').1
  have hμ : μ ≠ 0 := (mul_ne_zero_iff.mp hNμ.ne').2
  have hA : 0 < 2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E) :=
    div_pos (by positivity) (sub_pos.mpr hE)
  rw [xSol30_def]
  exact mul_inv_cosh_sq_neg_deriv_of_pos hA hNμ.le ht.le (xSol30_first_order hμ hN hE t)

/-- Asymptotic decay `xSol30 μ N E t → 0` as `t → +∞`. -/
theorem xSol30_tendsto_zero_atTop {μ N : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (E : ℝ) :
    Filter.Tendsto (xSol30 μ N E) Filter.atTop (nhds 0) := by
  rw [xSol30_def]; exact mul_inv_cosh_sq_tendsto_zero_atTop _ (mul_ne_zero hN hμ)

/-- Asymptotic decay `xSol30 μ N E t → 0` as `t → -∞`. -/
theorem xSol30_tendsto_zero_atBot {μ N : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (E : ℝ) :
    Filter.Tendsto (xSol30 μ N E) Filter.atBot (nhds 0) := by
  rw [xSol30_def]; exact mul_inv_cosh_sq_tendsto_zero_atBot _ (mul_ne_zero hN hμ)

/-- Figure 1 caption parameter check (`sech_plots.pdf`, `main.tex:328–333`): `E = 10`, `N = 1`,
`μ = 1` violates `E < 8 * μ^2` and evaluates `xSol30 1 1 10 0 = -1 < 0`. -/
theorem xSol30_fig1_neg_at_E10 : xSol30 1 1 10 0 = -1 := by
  rw [xSol30_apply]; norm_num

/-- Logarithmic-derivative recovery of `y` for `b = 0` (eq. (31), `main.tex:292–294`):
`d/dt log(x t) = -2 * μ * y t` and `y t = -(1 / (2 * μ)) * d/dt log(x t)`. -/
theorem coupledNLQM_b_zero_y_eq_log_deriv {μ N : ℝ} {y x : ℝ → ℝ} {t : ℝ}
    (hμ : μ ≠ 0) (hx : 0 < x t) (hsol : IsCoupledNLQMSolAt μ 0 N y x t) :
    HasDerivAt (fun s ↦ Real.log (x s)) (-2 * μ * y t) t ∧
      y t = -(1 / (2 * μ)) * deriv (fun s ↦ Real.log (x s)) t := by
  have hx_d : HasDerivAt x (-2 * μ * y t * x t) t := by
    simpa [zero_add] using hsol.hasDerivAt_x
  have hlog : HasDerivAt (fun s ↦ Real.log (x s)) (-2 * μ * y t) t := by
    refine (hx_d.log hx.ne').congr_deriv ?_
    exact mul_div_cancel_right₀ (-2 * μ * y t) hx.ne'
  refine ⟨hlog, ?_⟩
  rw [hlog.deriv]
  field_simp [hμ]

/-- Derivative of `log (A * sech^2 (Ω * s))`: `-2 * Ω * tanh (Ω * t)`
(cf. `main.tex:295–299`). -/
theorem hasDerivAt_log_mul_inv_cosh_sq {A : ℝ} (hA : 0 < A) (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (A * (Real.cosh (Ω * s))⁻¹ ^ 2))
      (-2 * Ω * Real.tanh (Ω * t)) t := by
  have hpos : A * (Real.cosh (Ω * t))⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero hA.ne' (pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos _).ne'))
  refine ((hasDerivAt_mul_inv_cosh_sq A Ω t).log hpos).congr_deriv ?_
  calc
    (-2 * Ω * (A * (Real.cosh (Ω * t))⁻¹ ^ 2) * Real.tanh (Ω * t)) /
        (A * (Real.cosh (Ω * t))⁻¹ ^ 2)
      = (-2 * Ω * Real.tanh (Ω * t) * (A * (Real.cosh (Ω * t))⁻¹ ^ 2)) /
          (A * (Real.cosh (Ω * t))⁻¹ ^ 2) := by ring
    _ = -2 * Ω * Real.tanh (Ω * t) := mul_div_cancel_right₀ _ hpos

/-- Eq. (31) (`main.tex:292–299`) applied to `x(s) = A * sech^2 (Ω * s)` yields
`(Ω / μ) * tanh (Ω * t)`. -/
theorem log_deriv_mul_inv_cosh_sq {A μ : ℝ} (hA : 0 < A) (hμ : μ ≠ 0) (Ω t : ℝ) :
    -(1 / (2 * μ)) * deriv (fun s ↦ Real.log (A * (Real.cosh (Ω * s))⁻¹ ^ 2)) t =
      (Ω / μ) * Real.tanh (Ω * t) := by
  rw [(hasDerivAt_log_mul_inv_cosh_sq hA Ω t).deriv]
  field_simp [hμ]

/-- Properties of the recovered `y` profile `(Ω / μ) * tanh (Ω * t)` (`main.tex:295–300`):
antisymmetry, differentiability, uniform boundedness by `|Ω / μ|` (strict when `Ω ≠ 0`, `μ ≠ 0`),
and asymptotic limits `±(Ω / μ)` as `t → ±∞`. -/
theorem solitonY31_properties (Ω μ : ℝ) :
    (∀ t : ℝ, (Ω / μ) * Real.tanh (Ω * (-t)) = -((Ω / μ) * Real.tanh (Ω * t))) ∧
    Differentiable ℝ (fun t : ℝ ↦ (Ω / μ) * Real.tanh (Ω * t)) ∧
    (∀ t : ℝ, |(Ω / μ) * Real.tanh (Ω * t)| ≤ |Ω / μ|) ∧
    (Ω ≠ 0 → μ ≠ 0 → ∀ t : ℝ, |(Ω / μ) * Real.tanh (Ω * t)| < |Ω / μ|) ∧
    (0 < Ω → Filter.Tendsto (fun t : ℝ ↦ (Ω / μ) * Real.tanh (Ω * t))
      Filter.atTop (nhds (Ω / μ)) ∧
      Filter.Tendsto (fun t : ℝ ↦ (Ω / μ) * Real.tanh (Ω * t))
        Filter.atBot (nhds (-(Ω / μ)))) ∧
    (Ω < 0 → Filter.Tendsto (fun t : ℝ ↦ (Ω / μ) * Real.tanh (Ω * t))
      Filter.atTop (nhds (-(Ω / μ))) ∧
      Filter.Tendsto (fun t : ℝ ↦ (Ω / μ) * Real.tanh (Ω * t))
        Filter.atBot (nhds (Ω / μ))) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun hΩ hμ t ↦ ?_, fun hΩ ↦ ?_, fun hΩ ↦ ?_⟩
  · rw [mul_neg, Real.tanh_neg, mul_neg]
  · have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    exact (((Real.hasDerivAt_tanh (Ω * t)).comp t hlin).const_mul (Ω / μ)).differentiableAt
  · rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    exact abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  · rw [abs_mul]
    refine mul_lt_of_lt_one_right (abs_pos.mpr (div_ne_zero hΩ hμ)) ?_
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  · refine ⟨?_, ?_⟩
    · simpa using
        (Real.tendsto_tanh_atTop.comp (Filter.tendsto_id.const_mul_atTop hΩ)).const_mul (Ω / μ)
    · simpa [mul_neg_one] using
        (Real.tendsto_tanh_atBot.comp (Filter.tendsto_id.const_mul_atBot hΩ)).const_mul (Ω / μ)
  · refine ⟨?_, ?_⟩
    · simpa [mul_neg_one] using
        (Real.tendsto_tanh_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg hΩ)).const_mul (Ω / μ)
    · simpa using
        (Real.tendsto_tanh_atTop.comp
          (Filter.tendsto_id.const_mul_atBot_of_neg hΩ)).const_mul (Ω / μ)

/-- Recovery of `y(t) = N * tanh (N * μ * t)` from `xSol30` via eq. (31) (`main.tex:292–299`)
and verification that `(y, xSol30)` solves the coupled NLQM system (eqs. (9)–(10)) with
`b = 0`. -/
theorem xSol30_log_deriv_recovery {μ N E : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hE : E < 8 * μ ^ 2) :
    (∀ t : ℝ, -(1 / (2 * μ)) * deriv (fun s ↦ Real.log (xSol30 μ N E s)) t =
      N * Real.tanh (N * μ * t)) ∧
    IsCoupledNLQMSol μ 0 N (fun t ↦ N * Real.tanh (N * μ * t)) (xSol30 μ N E) := by
  constructor
  · intro t
    have hA : 0 < 2 * μ ^ 2 * N ^ 2 / (8 * μ ^ 2 - E) :=
      div_pos (by positivity) (sub_pos.mpr hE)
    rw [xSol30_def, log_deriv_mul_inv_cosh_sq hA hμ (N * μ) t, mul_div_cancel_right₀ N hμ]
  · rw [isCoupledNLQMSol_iff]
    intro t
    rw [isCoupledNLQMSolAt_iff]
    constructor
    · have hlin : HasDerivAt (fun s : ℝ ↦ N * μ * s) (N * μ) t := by
        simpa using (hasDerivAt_id t).const_mul (N * μ)
      have hy := ((Real.hasDerivAt_tanh (N * μ * t)).comp t hlin).const_mul N
      refine hy.congr_deriv ?_
      have hsech : 1 / Real.cosh (N * μ * t) ^ 2 = 1 - Real.tanh (N * μ * t) ^ 2 :=
        (Real.one_sub_tanh_sq (N * μ * t)).symm
      rw [hsech]
      ring
    · refine (xSol30_hasDerivAt μ N E t).congr_deriv ?_
      ring

/-- Solitonic solution (eq. (32)) for `μ = 0`:
`x(t) = (1 / (8 * b^2)) * (E + 2 * b^2 * N^2) * sech^2(sqrt(E/2 + b^2 * N^2) * t)`. -/
def xSol32 (b N E t : ℝ) : ℝ :=
  (1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2) *
    (Real.cosh (Real.sqrt (E / 2 + b ^ 2 * N ^ 2) * t))⁻¹ ^ 2

/-- Definitional formula for `xSol32`. -/
theorem xSol32_def (b N E : ℝ) :
    xSol32 b N E =
      fun t ↦ (1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2) *
        (Real.cosh (Real.sqrt (E / 2 + b ^ 2 * N ^ 2) * t))⁻¹ ^ 2 := by rfl

@[simp]
theorem xSol32_apply (b N E t : ℝ) :
    xSol32 b N E t =
      (1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2) *
        (Real.cosh (Real.sqrt (E / 2 + b ^ 2 * N ^ 2) * t))⁻¹ ^ 2 := by rfl

/-- Positivity of `xSol32` when `b ≠ 0` and `0 < E + 2 * b ^ 2 * N ^ 2`. -/
theorem xSol32_pos {b N E : ℝ} (hb : b ≠ 0) (hE : 0 < E + 2 * b ^ 2 * N ^ 2) (t : ℝ) :
    0 < xSol32 b N E t := by
  rw [xSol32_apply]
  have hb2 : 0 < 8 * b ^ 2 := by positivity
  have hsech : 0 < (Real.cosh (Real.sqrt (E / 2 + b ^ 2 * N ^ 2) * t))⁻¹ ^ 2 := by positivity
  exact mul_pos (mul_pos (one_div_pos.mpr hb2) hE) hsech

/-- Derivative formula for `xSol32`. -/
theorem xSol32_hasDerivAt (b N E t : ℝ) :
    HasDerivAt (xSol32 b N E)
      (-2 * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) * xSol32 b N E t *
        Real.tanh (Real.sqrt (E / 2 + b ^ 2 * N ^ 2) * t)) t := by
  rw [xSol32_def]
  exact hasDerivAt_mul_inv_cosh_sq ((1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2))
    (Real.sqrt (E / 2 + b ^ 2 * N ^ 2)) t

/-- First-order squared equation for `xSol32` (`main.tex:306`). -/
theorem xSol32_first_order {b N E : ℝ} (hb : b ≠ 0) (hE : 0 < E + 2 * b ^ 2 * N ^ 2)
    (t : ℝ) :
    deriv (xSol32 b N E) t ^ 2 =
      (2 * E + 4 * b ^ 2 * N ^ 2) * xSol32 b N E t ^ 2 - 16 * b ^ 2 * xSol32 b N E t ^ 3 := by
  have hA : (1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))) hE.ne'
  have hωsq : Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 = E / 2 + b ^ 2 * N ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hc1 : 4 * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 = 2 * E + 4 * b ^ 2 * N ^ 2 := by
    rw [hωsq]; ring
  have hc2 :
      4 * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 /
          ((1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2)) =
        16 * b ^ 2 := by
    rw [hωsq]; have hE' := hE.ne'; field_simp [hb, hE']; ring
  rw [xSol32_def, mul_inv_cosh_sq_first_order hA (Real.sqrt (E / 2 + b ^ 2 * N ^ 2)) t, hc2, hc1]

/-- `xSol32` has constant PDM energy `E` (eq. (23)) when `b ≠ 0` and
`0 < E + 2 * b ^ 2 * N ^ 2`. -/
theorem xSol32_energy {b N E : ℝ} (hb : b ≠ 0) (hE : 0 < E + 2 * b ^ 2 * N ^ 2) (t : ℝ) :
    pdmEnergy 0 b N (xSol32 b N E t) (deriv (xSol32 b N E) t) = E := by
  have hxpos := xSol32_pos hb hE t
  have hb0 : 0 + b ≠ 0 := by simpa using hb
  rw [pdmEnergy_eq_iff 0 b N (xSol32 b N E t) (deriv (xSol32 b N E) t) E hxpos hb0]
  have hexp : (3 * 0 + 2 * b) / (0 + b) = (2 : ℝ) := by field_simp [hb]; ring
  rw [hexp, Real.rpow_two, xSol32_first_order hb hE t]; ring

/-- `xSol32` solves the second-order Levinson-Smith ODE (eq. (18)) with
`μ = 0`. -/
theorem xSol32_solves_nlqm12 {b N E : ℝ} (hb : b ≠ 0) (hE : 0 < E + 2 * b ^ 2 * N ^ 2) :
    IsLevinsonSmithODE12 0 b N (xSol32 b N E) := by
  have hb0 : b + 0 ≠ 0 := by simpa using hb
  have hA : (1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))) hE.ne'
  have hωsq : Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 = E / 2 + b ^ 2 * N ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hjlm : jlmLambda 0 b = 1 := by rw [jlmLambda_apply]; field_simp [hb]; ring
  have hc1 :
      4 * jlmLambda 0 b * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 -
          2 * 0 * (0 + b) * N ^ 2 =
        4 * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 := by rw [hjlm]; ring
  have hc2 :
      4 * jlmLambda 0 b * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 /
          ((1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2)) + 8 * b * (0 + b) =
        6 * Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ^ 2 /
          ((1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2)) := by
    rw [hjlm, hωsq]; have hE' := hE.ne'; field_simp [hb, hE']; ring
  rw [xSol32_def]; exact mul_inv_cosh_sq_solves_nlqm12 hb0 hA hc1 hc2

/-- Negative derivative branch of `xSol32` for `0 < t` (`main.tex:306`). -/
theorem xSol32_neg_deriv_of_pos {b N E : ℝ} (hb : b ≠ 0) (hE : 0 < E + 2 * b ^ 2 * N ^ 2)
    {t : ℝ} (ht : 0 < t) :
    deriv (xSol32 b N E) t =
      -Real.sqrt ((2 * E + 4 * b ^ 2 * N ^ 2) * xSol32 b N E t ^ 2 -
        16 * b ^ 2 * xSol32 b N E t ^ 3) := by
  have hb2 : 0 < 8 * b ^ 2 := by positivity
  have hA : 0 < (1 / (8 * b ^ 2)) * (E + 2 * b ^ 2 * N ^ 2) :=
    mul_pos (one_div_pos.mpr hb2) hE
  rw [xSol32_def]
  exact mul_inv_cosh_sq_neg_deriv_of_pos hA (Real.sqrt_nonneg _) ht.le
    (xSol32_first_order hb hE t)

/-- Asymptotic decay `xSol32 b N E t → 0` as `t → +∞`. -/
theorem xSol32_tendsto_zero_atTop (b N E : ℝ) (hE : 0 < E + 2 * b ^ 2 * N ^ 2) :
    Filter.Tendsto (xSol32 b N E) Filter.atTop (nhds 0) := by
  have hω : Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [xSol32_def]; exact mul_inv_cosh_sq_tendsto_zero_atTop _ hω

/-- Asymptotic decay `xSol32 b N E t → 0` as `t → -∞`. -/
theorem xSol32_tendsto_zero_atBot (b N E : ℝ) (hE : 0 < E + 2 * b ^ 2 * N ^ 2) :
    Filter.Tendsto (xSol32 b N E) Filter.atBot (nhds 0) := by
  have hω : Real.sqrt (E / 2 + b ^ 2 * N ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [xSol32_def]; exact mul_inv_cosh_sq_tendsto_zero_atBot _ hω

/-- Exact zero-energy solitonic `x`-profile (eq. (33)) for general `(μ, b)`:
`x(t) = (N^2 / 4) * sech^2((μ + b) * N * t)`. -/
def xSol33 (μ b N t : ℝ) : ℝ :=
  (N ^ 2 / 4) * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2

/-- Definitional formula for `xSol33`. -/
theorem xSol33_def (μ b N : ℝ) :
    xSol33 μ b N = fun t ↦ (N ^ 2 / 4) * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2 := by rfl

@[simp]
theorem xSol33_apply (μ b N t : ℝ) :
    xSol33 μ b N t = (N ^ 2 / 4) * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2 := by rfl

/-- Partner `y`-profile accompanying `xSol33`: `y(t) = N * tanh((μ + b) * N * t)`. -/
def ySol33 (μ b N t : ℝ) : ℝ :=
  N * Real.tanh ((μ + b) * N * t)

/-- Definitional formula for `ySol33`. -/
theorem ySol33_def (μ b N : ℝ) :
    ySol33 μ b N = fun t ↦ N * Real.tanh ((μ + b) * N * t) := by rfl

@[simp]
theorem ySol33_apply (μ b N t : ℝ) :
    ySol33 μ b N t = N * Real.tanh ((μ + b) * N * t) := by rfl

/-- Positivity of `xSol33` when `N ≠ 0`. -/
theorem xSol33_pos (μ b : ℝ) {N : ℝ} (hN : N ≠ 0) (t : ℝ) : 0 < xSol33 μ b N t := by
  rw [xSol33_apply]; positivity

/-- Derivative formula for `xSol33`. -/
theorem xSol33_hasDerivAt (μ b N t : ℝ) :
    HasDerivAt (xSol33 μ b N)
      (-2 * ((μ + b) * N) * xSol33 μ b N t * Real.tanh ((μ + b) * N * t)) t := by
  rw [xSol33_def]; exact hasDerivAt_mul_inv_cosh_sq (N ^ 2 / 4) ((μ + b) * N) t

/-- Derivative formula for `ySol33`. -/
theorem ySol33_hasDerivAt (μ b N t : ℝ) :
    HasDerivAt (ySol33 μ b N)
      ((μ + b) * N ^ 2 * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (μ + b) * N * s) ((μ + b) * N) t := by
    simpa using (hasDerivAt_id t).const_mul ((μ + b) * N)
  have hm := ((Real.hasDerivAt_tanh ((μ + b) * N * t)).comp t hlin).const_mul N
  rw [ySol33_def]
  refine hm.congr_deriv ?_
  rw [one_div, inv_pow]; ring

/-- `(ySol33 μ b N, xSol33 μ b N)` solves the coupled NLQM system
(eqs. (9)–(10), `\label{nlqm8}`–`\label{nlqm9}`). -/
theorem xySol33_solves_coupled (μ b N : ℝ) :
    IsCoupledNLQMSol μ b N (ySol33 μ b N) (xSol33 μ b N) := by
  rw [isCoupledNLQMSol_iff]; intro t; rw [isCoupledNLQMSolAt_iff]; constructor
  · have hy := ySol33_hasDerivAt μ b N t
    have hsech : 1 - Real.tanh ((μ + b) * N * t) ^ 2 =
        (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2 := by
      have h := Real.one_sub_tanh_sq ((μ + b) * N * t); rw [one_div, ← inv_pow] at h; exact h
    have hr :
        (μ + b) * N ^ 2 * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2 =
          μ * (N ^ 2 - ySol33 μ b N t ^ 2) + 4 * b * xSol33 μ b N t := by
      rw [ySol33_apply, xSol33_apply]
      calc
        (μ + b) * N ^ 2 * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2
          = μ * N ^ 2 * (1 - Real.tanh ((μ + b) * N * t) ^ 2) +
              b * N ^ 2 * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2 := by rw [hsech]; ring
        _ = μ * (N ^ 2 - (N * Real.tanh ((μ + b) * N * t)) ^ 2) +
              4 * b * ((N ^ 2 / 4) * (Real.cosh ((μ + b) * N * t))⁻¹ ^ 2) := by ring
    rwa [hr] at hy
  · have hx := xSol33_hasDerivAt μ b N t
    have hr :
        -2 * ((μ + b) * N) * xSol33 μ b N t * Real.tanh ((μ + b) * N * t) =
          -2 * (b + μ) * ySol33 μ b N t * xSol33 μ b N t := by rw [ySol33_apply]; ring
    rwa [hr] at hx

/-- `xSol33` solves the second-order Levinson-Smith ODE (eq. (18)) for
general `(μ, b)`. -/
theorem xSol33_solves_nlqm12 {μ b N : ℝ} (hμb : b + μ ≠ 0) (hN : N ≠ 0) :
    IsLevinsonSmithODE12 μ b N (xSol33 μ b N) := by
  have hA : N ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 hN) (by norm_num)
  have hμb' : μ + b ≠ 0 := by rwa [add_comm]
  have hc1 :
      4 * jlmLambda μ b * ((μ + b) * N) ^ 2 - 2 * μ * (μ + b) * N ^ 2 =
        4 * ((μ + b) * N) ^ 2 := by
    rw [jlmLambda_apply]; field_simp [hμb, hμb']; ring
  have hc2 :
      4 * jlmLambda μ b * ((μ + b) * N) ^ 2 / (N ^ 2 / 4) + 8 * b * (μ + b) =
        6 * ((μ + b) * N) ^ 2 / (N ^ 2 / 4) := by
    rw [jlmLambda_apply]; field_simp [hμb, hμb', hN]; ring
  rw [xSol33_def]; exact mul_inv_cosh_sq_solves_nlqm12 hμb hA hc1 hc2

/-- `xSol33` lies on the zero PDM energy surface `ℰ = 0` (eq. (23)). -/
theorem xSol33_energy_zero {μ b N : ℝ} (hμb : b + μ ≠ 0) (hN : N ≠ 0) (t : ℝ) :
    pdmEnergy μ b N (xSol33 μ b N t) (deriv (xSol33 μ b N) t) = 0 := by
  have hxpos := xSol33_pos μ b hN t
  have hμb' : μ + b ≠ 0 := by rwa [add_comm]
  rw [pdmEnergy_eq_iff μ b N (xSol33 μ b N t) (deriv (xSol33 μ b N) t) 0 hxpos hμb']
  have hA : N ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 hN) (by norm_num)
  rw [xSol33_def, mul_inv_cosh_sq_first_order hA ((μ + b) * N) t]
  field_simp [hN]; ring

/-- Asymptotic decay `xSol33 μ b N t → 0` as `t → +∞`
(matching Figure 1, `sech_plots.pdf`, `main.tex:326–333`). -/
theorem xSol33_tendsto_zero_atTop {μ b N : ℝ} (hμb : b + μ ≠ 0) (hN : N ≠ 0) :
    Filter.Tendsto (xSol33 μ b N) Filter.atTop (nhds 0) := by
  have hω : (μ + b) * N ≠ 0 := mul_ne_zero (by rwa [add_comm]) hN
  rw [xSol33_def]; exact mul_inv_cosh_sq_tendsto_zero_atTop _ hω

/-- Asymptotic decay `xSol33 μ b N t → 0` as `t → -∞`. -/
theorem xSol33_tendsto_zero_atBot {μ b N : ℝ} (hμb : b + μ ≠ 0) (hN : N ≠ 0) :
    Filter.Tendsto (xSol33 μ b N) Filter.atBot (nhds 0) := by
  have hω : (μ + b) * N ≠ 0 := mul_ne_zero (by rwa [add_comm]) hN
  rw [xSol33_def]; exact mul_inv_cosh_sq_tendsto_zero_atBot _ hω

/-- Figure 1 caption parameter check (`sech_plots.pdf`, `main.tex:328–333`) for eq. (32): at `E
= 10`, `N = 1`, `b = -2`, `xSol32 (-2) 1 10 0 = 9 / 16` (`0.5625`). -/
theorem xSol32_fig1_at_E10 : xSol32 (-2) 1 10 0 = 9 / 16 := by
  rw [xSol32_apply]; norm_num

/-- Figure 1 caption parameter check (`sech_plots.pdf`, `main.tex:328–333`) for eq. (33): at `N
= 1`, `μ = 1`, `b = -2`, `xSol33 1 (-2) 1 0 = 1 / 4` (`0.25`). -/
theorem xSol33_fig1_at_E10 : xSol33 1 (-2) 1 0 = 1 / 4 := by
  rw [xSol33_apply]; norm_num

end SolitonicSolutions

end Papers.arxiv_2602_04747
