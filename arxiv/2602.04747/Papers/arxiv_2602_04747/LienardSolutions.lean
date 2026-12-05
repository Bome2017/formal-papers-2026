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
public import Papers.arxiv_2602_04747.DynamicalSystem
public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field

/-!
# Liénard-Type Reductions and Exact Solutions for Two-State NLQM

This module formalizes the Liénard-type ODE analysis of the two-state nonlinear quantum
mechanics (NLQM) system: the odd-odd damping and restoring coefficients, equivalence with
`ODE.IsLienardSol` (`PaperLib.Analysis.ODE.LienardCenter.Basic`) and time-reversal symmetry,
the undamped `b = -2 * μ` reduction (eqs. (11)–(13), `\label{nlqm13}`–`\label{nlqm15}`) and its
Jacobi elliptic `sn` solution together with the accompanying coupled `(y, x)` and Levinson-Smith
solutions (eqs. (18)–(19), `\label{nlqm11}`–`\label{nlqm12}`), the Abel and Bernoulli
transformations for `b = -μ / 2` and `b = μ` (eqs. (34)–(38), `\label{nlqm16}`–`\label{nlqm20}`),
and the explicit algebraic-radical solution (eq. (39)) with cusps at `ξ = ±1`
and asymptotic behavior (Fig. 2). All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04747

open Filter ODE
open scoped Topology

section LienardSymmetry

/-- Liénard damping coefficient `f(u) = 2 * (2 * μ + b) * u`. -/
def lienardF (μ b u : ℝ) : ℝ :=
  2 * (2 * μ + b) * u

/-- Definitional formula for `lienardF`. -/
theorem lienardF_def (μ b : ℝ) :
    lienardF μ b = fun u ↦ 2 * (2 * μ + b) * u := by rfl

@[simp]
theorem lienardF_apply (μ b u : ℝ) :
    lienardF μ b u = 2 * (2 * μ + b) * u := by rfl

/-- Liénard restoring coefficient `g(u) = 2 * μ * (μ + b) * u * (u ^ 2 - N ^ 2)`. -/
def lienardG (μ b N u : ℝ) : ℝ :=
  2 * μ * (μ + b) * u * (u ^ 2 - N ^ 2)

/-- Definitional formula for `lienardG`. -/
theorem lienardG_def (μ b N : ℝ) :
    lienardG μ b N = fun u ↦ 2 * μ * (μ + b) * u * (u ^ 2 - N ^ 2) := by rfl

@[simp]
theorem lienardG_apply (μ b N u : ℝ) :
    lienardG μ b N u = 2 * μ * (μ + b) * u * (u ^ 2 - N ^ 2) := by rfl

/-- Odd symmetry of the Liénard damping coefficient `lienardF`. -/
theorem lienardF_odd (μ b u : ℝ) : lienardF μ b (-u) = -lienardF μ b u := by
  simp only [lienardF_apply]
  ring

/-- Odd symmetry of the Liénard restoring coefficient `lienardG`. -/
theorem lienardG_odd (μ b N u : ℝ) : lienardG μ b N (-u) = -lienardG μ b N u := by
  simp only [lienardG_apply]
  ring

/-- Equivalence between `IsLienardODE11` and the canonical Liénard predicate
`ODE.IsLienardSol` (`PaperLib.Analysis.ODE.LienardCenter.Basic`). -/
theorem isLienardODE11_iff_general (μ b N : ℝ) (y : ℝ → ℝ) :
    IsLienardODE11 μ b N y ↔ ODE.IsLienardSol (lienardF μ b) (lienardG μ b N) y := by
  rw [isLienardODE11_iff]
  constructor
  · intro h
    refine ⟨deriv y, fun t ↦ (h t).hasDerivAt, fun t ↦ ?_⟩
    simpa [lienardF_apply, lienardG_apply] using (h t).hasDerivAt_deriv
  · intro h t
    rw [isLienardODE11At_iff]
    refine ⟨h.hasDerivAt_deriv t, ?_⟩
    simpa [lienardF_apply, lienardG_apply] using h.hasDerivAt_second t

/-- Time-reversal odd reflection symmetry of `IsLienardODE11`: since `lienardF` and `lienardG`
are odd, any solution `y` yields another solution `t ↦ -y (-t)` via
`ODE.IsLienardSol.neg_comp_neg_of_odd`. -/
theorem isLienardODE11_neg_comp_neg {μ b N : ℝ} {y : ℝ → ℝ}
    (h : IsLienardODE11 μ b N y) :
    IsLienardODE11 μ b N (fun t ↦ -y (-t)) := by
  rw [isLienardODE11_iff_general] at h ⊢
  exact h.neg_comp_neg_of_odd (fun t ↦ lienardF_odd μ b (y t))
    (fun t ↦ lienardG_odd μ b N (y t))

/-- Canonical `ODE.IsLienardSol` instantiation on the hyperbolic witness `coupledWitnessY`. -/
theorem coupledWitnessY_isLienardSol :
    ODE.IsLienardSol (lienardF (1 / 2) (1 / 2)) (lienardG (1 / 2) (1 / 2) 1) coupledWitnessY :=
  (isLienardODE11_iff_general (1 / 2) (1 / 2) 1 coupledWitnessY).mp
    coupledNLQM_witness.2.2.1

/-- Residual characterization of `IsLienardODE11` in terms of `lienardF` and `lienardG`. -/
theorem isLienardODE11_iff_general_eq_zero (μ b N : ℝ) (y : ℝ → ℝ) :
    IsLienardODE11 μ b N y ↔
      ∀ t : ℝ,
        DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ (deriv y) t ∧
          deriv (deriv y) t + lienardF μ b (y t) * deriv y t + lienardG μ b N (y t) = 0 := by
  rw [isLienardODE11_iff_general]
  constructor
  · intro h t
    have h1 := h.hasDerivAt_deriv t
    have h2 := h.hasDerivAt_second t
    refine ⟨h1.differentiableAt, h2.differentiableAt, ?_⟩
    rw [h2.deriv]
    ring
  · intro h
    refine ⟨deriv y, fun t ↦ (h t).1.hasDerivAt, fun t ↦ ?_⟩
    rcases h t with ⟨_, h2, heq⟩
    have hderiv :
        deriv (deriv y) t = -(lienardF μ b (y t) * deriv y t + lienardG μ b N (y t)) := by
      linarith
    simpa only [hderiv] using h2.hasDerivAt

/-- Undamped specialization `b = -2 * μ` of `IsLienardODE11`, eliminating the damping term. -/
theorem isLienardODE11_undamped_iff (μ N : ℝ) (y : ℝ → ℝ) :
    IsLienardODE11 μ (-2 * μ) N y ↔
      ∀ t : ℝ,
        HasDerivAt y (deriv y t) t ∧
          HasDerivAt (deriv y) (-2 * μ ^ 2 * N ^ 2 * y t + 2 * μ ^ 2 * y t ^ 3) t := by
  rw [isLienardODE11_iff_general]
  have hval : ∀ t : ℝ,
      -(lienardF μ (-2 * μ) (y t) * deriv y t + lienardG μ (-2 * μ) N (y t)) =
        -2 * μ ^ 2 * N ^ 2 * y t + 2 * μ ^ 2 * y t ^ 3 := fun t ↦ by
    simp only [lienardF_apply, lienardG_apply]
    ring
  constructor
  · intro h t
    refine ⟨h.hasDerivAt_deriv t, ?_⟩
    simpa only [hval t] using h.hasDerivAt_second t
  · intro h
    exact ⟨deriv y, fun t ↦ (h t).1, fun t ↦ by simpa only [← hval t] using (h t).2⟩

/-- Residual identity for the undamped specialization `b = -2 * μ` of `IsLienardODE11`. -/
theorem isLienardODE11_undamped_eq_zero_iff (μ N : ℝ) (y : ℝ → ℝ) :
    IsLienardODE11 μ (-2 * μ) N y ↔
      ∀ t : ℝ,
        DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ (deriv y) t ∧
          deriv (deriv y) t + 2 * μ ^ 2 * N ^ 2 * y t - 2 * μ ^ 2 * y t ^ 3 = 0 := by
  rw [isLienardODE11_iff_general_eq_zero]
  refine forall_congr' fun t ↦ ?_
  have hval :
      deriv (deriv y) t + lienardF μ (-2 * μ) (y t) * deriv y t +
          lienardG μ (-2 * μ) N (y t) =
        deriv (deriv y) t + 2 * μ ^ 2 * N ^ 2 * y t - 2 * μ ^ 2 * y t ^ 3 := by
    simp only [lienardF_apply, lienardG_apply]
    ring
  rw [hval]

end LienardSymmetry

section JacobiEllipticSolution

/-- Second-order differential equation satisfied by `TauCeti.Real.jacobiSn k` when `k ^ 2 < 1`. -/
theorem jacobiSn_second_order_ode {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (TauCeti.Real.jacobiSn k))
      (-(1 + k ^ 2) * TauCeti.Real.jacobiSn k u +
        2 * k ^ 2 * TauCeti.Real.jacobiSn k u ^ 3) u := by
  have hderiv :
      deriv (TauCeti.Real.jacobiSn k) =
        fun v ↦ TauCeti.Real.jacobiCn k v * TauCeti.Real.jacobiDn k v :=
    funext fun v ↦ (TauCeti.Real.hasDerivAt_jacobiSn hk v).deriv
  have hmul :=
    (TauCeti.Real.hasDerivAt_jacobiCn hk u).fun_mul (TauCeti.Real.hasDerivAt_jacobiDn hk u)
  have hcn : TauCeti.Real.jacobiCn k u ^ 2 = 1 - TauCeti.Real.jacobiSn k u ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u]
  have hdn : TauCeti.Real.jacobiDn k u ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k u ^ 2 :=
    TauCeti.Real.jacobiDn_sq hk.le u
  have hrhs :
      -TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiDn k u * TauCeti.Real.jacobiDn k u +
          TauCeti.Real.jacobiCn k u *
            (-k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u) =
        -(1 + k ^ 2) * TauCeti.Real.jacobiSn k u +
          2 * k ^ 2 * TauCeti.Real.jacobiSn k u ^ 3 := by
    linear_combination
      -(TauCeti.Real.jacobiSn k u) * hdn - k ^ 2 * TauCeti.Real.jacobiSn k u * hcn
  rw [hderiv]
  rwa [hrhs] at hmul

/-- Residual form of the second-order ODE for `TauCeti.Real.jacobiSn k`. -/
theorem jacobiSn_second_order_ode_eq_zero {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (deriv (TauCeti.Real.jacobiSn k)) u + (1 + k ^ 2) * TauCeti.Real.jacobiSn k u -
      2 * k ^ 2 * TauCeti.Real.jacobiSn k u ^ 3 = 0 := by
  rw [(jacobiSn_second_order_ode hk u).deriv]
  ring

/-- Jacobi elliptic solution `y(t) = sn(t, μ)` for the undamped Liénard ODE. -/
def ySn15 (μ t : ℝ) : ℝ :=
  TauCeti.Real.jacobiSn μ t

/-- Definitional formula for `ySn15`. -/
theorem ySn15_def (μ : ℝ) :
    ySn15 μ = fun t ↦ TauCeti.Real.jacobiSn μ t := by rfl

@[simp]
theorem ySn15_apply (μ t : ℝ) :
    ySn15 μ t = TauCeti.Real.jacobiSn μ t := by rfl

/-- Accompanying Jacobi elliptic solution `x(t)` in the coupled `(y, x)` system. -/
def xSn15 (μ t : ℝ) : ℝ :=
  (μ ^ 2 + 1) / (16 * μ ^ 2) - (1 / 8) * TauCeti.Real.jacobiSn μ t ^ 2 -
    (1 / (8 * μ)) * TauCeti.Real.jacobiCn μ t * TauCeti.Real.jacobiDn μ t

/-- Definitional formula for `xSn15`. -/
theorem xSn15_def (μ : ℝ) :
    xSn15 μ = fun t ↦
      (μ ^ 2 + 1) / (16 * μ ^ 2) - (1 / 8) * TauCeti.Real.jacobiSn μ t ^ 2 -
        (1 / (8 * μ)) * TauCeti.Real.jacobiCn μ t * TauCeti.Real.jacobiDn μ t := by rfl

@[simp]
theorem xSn15_apply (μ t : ℝ) :
    xSn15 μ t =
      (μ ^ 2 + 1) / (16 * μ ^ 2) - (1 / 8) * TauCeti.Real.jacobiSn μ t ^ 2 -
        (1 / (8 * μ)) * TauCeti.Real.jacobiCn μ t * TauCeti.Real.jacobiDn μ t := by rfl

/-- `ySn15 μ` solves the undamped Liénard ODE `IsLienardODE11 μ (-2 * μ) N` (eq. (11)) when `0 <
μ < 1` and `N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)`. -/
theorem ySn15_solves_nlqm13 {μ N : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hN : N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)) :
    IsLienardODE11 μ (-2 * μ) N (ySn15 μ) := by
  have hμ_sq : μ ^ 2 < 1 := by nlinarith
  have hμ_ne : μ ≠ 0 := hμ0.ne'
  rw [isLienardODE11_undamped_iff]
  intro t
  have h1 : HasDerivAt (TauCeti.Real.jacobiSn μ) (deriv (TauCeti.Real.jacobiSn μ) t) t :=
    (TauCeti.Real.hasDerivAt_jacobiSn hμ_sq t).differentiableAt.hasDerivAt
  have h2 := jacobiSn_second_order_ode hμ_sq t
  have hcoeff : -2 * μ ^ 2 * N ^ 2 = -(1 + μ ^ 2) := by
    rw [hN]
    field_simp [hμ_ne]
    ring
  rw [ySn15_def]
  refine ⟨h1, ?_⟩
  rwa [← hcoeff] at h2

/-- Strict positivity of `xSn15 μ t` for `0 < μ < 1`. -/
theorem xSn15_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℝ) : 0 < xSn15 μ t := by
  have hμ_sq : μ ^ 2 < 1 := by nlinarith
  have hμ_ne : μ ≠ 0 := hμ0.ne'
  set sn := TauCeti.Real.jacobiSn μ t
  set cn := TauCeti.Real.jacobiCn μ t
  set dn := TauCeti.Real.jacobiDn μ t
  have hcn : sn ^ 2 + cn ^ 2 = 1 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq μ t
  have hcn' : cn ^ 2 = 1 - sn ^ 2 := by linarith
  have hdn : dn ^ 2 = 1 - μ ^ 2 * sn ^ 2 := TauCeti.Real.jacobiDn_sq hμ_sq.le t
  have hdiff : dn ^ 2 - (μ * cn) ^ 2 = 1 - μ ^ 2 := by
    rw [hdn, mul_pow, hcn']
    ring
  have hne : μ * cn - dn ≠ 0 := by
    intro hzero
    have heq : dn = μ * cn := by linarith
    rw [heq, sub_self] at hdiff
    nlinarith
  have hsq_pos : 0 < (μ * cn - dn) ^ 2 := sq_pos_iff.mpr hne
  have hid : 16 * μ ^ 2 * xSn15 μ t = (μ * cn - dn) ^ 2 := by
    rw [xSn15_apply]
    have hmul :
        16 * μ ^ 2 *
            ((μ ^ 2 + 1) / (16 * μ ^ 2) - 1 / 8 * sn ^ 2 - 1 / (8 * μ) * cn * dn) =
          μ ^ 2 + 1 - 2 * μ ^ 2 * sn ^ 2 - 2 * μ * cn * dn := by
      field_simp [hμ_ne]
      ring
    rw [hmul, sub_sq, mul_pow, hdn, hcn']
    ring
  nlinarith [sq_pos_of_pos hμ0]

/-- Nonvanishing of `xSn15 μ t` for `0 < μ < 1`. -/
theorem xSn15_ne_zero {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℝ) : xSn15 μ t ≠ 0 :=
  (xSn15_pos hμ0 hμ1 t).ne'

/-- The pair `(ySn15 μ, xSn15 μ)` solves the coupled NLQM system for `b = -2 * μ`,
`0 < μ < 1`, and `N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)`. -/
theorem sn15_solves_coupled {μ N : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hN : N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)) :
    IsCoupledNLQMSol μ (-2 * μ) N (ySn15 μ) (xSn15 μ) := by
  have hμ_sq : μ ^ 2 < 1 := by nlinarith
  have hμ_ne : μ ≠ 0 := hμ0.ne'
  rw [isCoupledNLQMSol_iff]
  intro t
  rw [isCoupledNLQMSolAt_iff]
  set sn := TauCeti.Real.jacobiSn μ t
  set cn := TauCeti.Real.jacobiCn μ t
  set dn := TauCeti.Real.jacobiDn μ t
  have hsn_d := TauCeti.Real.hasDerivAt_jacobiSn hμ_sq t
  have hcn_d := TauCeti.Real.hasDerivAt_jacobiCn hμ_sq t
  have hdn_d := TauCeti.Real.hasDerivAt_jacobiDn hμ_sq t
  constructor
  · have hy_rhs : cn * dn = μ * (N ^ 2 - ySn15 μ t ^ 2) + 4 * (-2 * μ) * xSn15 μ t := by
      rw [ySn15_apply, xSn15_apply, hN]
      field_simp [hμ_ne]
      ring
    rw [← hy_rhs, ySn15_def]
    exact hsn_d
  · have hsn_sq :
        HasDerivAt (fun s ↦ TauCeti.Real.jacobiSn μ s ^ 2) (2 * sn * (cn * dn)) t := by
      convert hsn_d.fun_pow 2 using 1
      ring
    have hcn_dn :
        HasDerivAt (fun s ↦ TauCeti.Real.jacobiCn μ s * TauCeti.Real.jacobiDn μ s)
          (-sn * dn * dn + cn * (-μ ^ 2 * sn * cn)) t :=
      hcn_d.fun_mul hdn_d
    have hx_d :=
      ((hasDerivAt_const t ((μ ^ 2 + 1) / (16 * μ ^ 2))).fun_sub
        (hsn_sq.const_mul (1 / 8))).fun_sub (hcn_dn.const_mul (1 / (8 * μ)))
    have hcn : sn ^ 2 + cn ^ 2 = 1 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq μ t
    have hcn' : cn ^ 2 = 1 - sn ^ 2 := by linarith
    have hdn : dn ^ 2 = 1 - μ ^ 2 * sn ^ 2 := TauCeti.Real.jacobiDn_sq hμ_sq.le t
    have hderiv_eq :
        0 - 1 / 8 * (2 * sn * (cn * dn)) -
            1 / (8 * μ) * (-sn * dn * dn + cn * (-μ ^ 2 * sn * cn)) =
          -2 * (-2 * μ + μ) * ySn15 μ t * xSn15 μ t := by
      rw [ySn15_apply, xSn15_apply]
      field_simp [hμ_ne]
      rw [hdn, hcn']
      ring
    have hx_fn :
        (fun s ↦ (μ ^ 2 + 1) / (16 * μ ^ 2) - 1 / 8 * TauCeti.Real.jacobiSn μ s ^ 2 -
            1 / (8 * μ) * (TauCeti.Real.jacobiCn μ s * TauCeti.Real.jacobiDn μ s)) =
          xSn15 μ := by
      ext s
      simp only [xSn15_apply]
      ring
    rw [hderiv_eq, hx_fn] at hx_d
    exact hx_d

/-- Canonical `ODE.IsLienardSol` instantiation on the Jacobi elliptic solution `ySn15 μ`. -/
theorem ySn15_isLienardSol {μ N : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hN : N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)) :
    ODE.IsLienardSol (lienardF μ (-2 * μ)) (lienardG μ (-2 * μ) N) (ySn15 μ) :=
  (isLienardODE11_iff_general μ (-2 * μ) N (ySn15 μ)).mp (ySn15_solves_nlqm13 hμ0 hμ1 hN)

/-- `xSn15 μ` solves the second-order Levinson-Smith ODE `IsLevinsonSmithODE12 μ (-2 * μ) N`
(eq. (18)) when `0 < μ < 1` and `N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)`. -/
theorem xSn15_solves_nlqm12 {μ N : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hN : N ^ 2 = (μ ^ 2 + 1) / (2 * μ ^ 2)) :
    IsLevinsonSmithODE12 μ (-2 * μ) N (xSn15 μ) :=
  isLevinsonSmithODE12_of_isCoupledNLQMSol (by linarith) (xSn15_ne_zero hμ0 hμ1)
    (sn15_solves_coupled hμ0 hμ1 hN)

end JacobiEllipticSolution

section AbelAndBernoulli

/-- Conversion of the Liénard ODE (eq. (19)) to the Abel equation (eq. (34)) via `w(y(t)) =
dy/dt`. -/
theorem abelODE16_of_lienard {μ b N : ℝ} {y w : ℝ → ℝ} {w' y'' t : ℝ}
    (hy : HasDerivAt y (w (y t)) t) (hmatch : deriv y =ᶠ[𝓝 t] fun s ↦ w (y s))
    (hw : HasDerivAt w w' (y t)) (hy'' : HasDerivAt (deriv y) y'' t) :
    y'' + 2 * (2 * μ + b) * y t * w (y t) + 2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2) = 0 ↔
      w (y t) * w' =
        -2 * (2 * μ + b) * y t * w (y t) - 2 * μ * (μ + b) * y t ^ 3 +
          2 * μ * (μ + b) * N ^ 2 * y t := by
  have hcomp : HasDerivAt (fun s ↦ w (y s)) (w' * w (y t)) t := hw.comp t hy
  have hd : HasDerivAt (deriv y) (w' * w (y t)) t := hcomp.congr_of_eventuallyEq hmatch
  have hy''_eq : y'' = w (y t) * w' := by
    rw [hy''.unique hd, mul_comm]
  rw [hy''_eq]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsLienardODE11At` and the Abel ODE under `w(y(s)) = dy/ds` near `t`. -/
theorem abelODE16_iff_lienardODE11At {μ b N : ℝ} {y w : ℝ → ℝ} {w' t : ℝ}
    (hy : ∀ᶠ s in 𝓝 t, HasDerivAt y (w (y s)) s) (hw : HasDerivAt w w' (y t)) :
    IsLienardODE11At μ b N y (deriv y) t ↔
      w (y t) * w' =
        -2 * (2 * μ + b) * y t * w (y t) - 2 * μ * (μ + b) * y t ^ 3 +
          2 * μ * (μ + b) * N ^ 2 * y t := by
  have hy0 : HasDerivAt y (w (y t)) t := hy.self_of_nhds
  have hmatch : deriv y =ᶠ[𝓝 t] fun s ↦ w (y s) := hy.mono fun s hs ↦ hs.deriv
  have hcomp : HasDerivAt (fun s ↦ w (y s)) (w' * w (y t)) t := hw.comp t hy0
  have hd : HasDerivAt (deriv y) (w' * w (y t)) t := hcomp.congr_of_eventuallyEq hmatch
  rw [isLienardODE11At_iff]
  constructor
  · intro h
    have hval := h.2.unique hd
    rw [hmatch.self_of_nhds] at hval
    linarith
  · intro h
    refine ⟨hy0.differentiableAt.hasDerivAt, ?_⟩
    have hval :
        w' * w (y t) =
          -(2 * (2 * μ + b) * y t * deriv y t +
            2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2)) := by
      rw [hmatch.self_of_nhds]
      linarith
    rwa [← hval]

/-- Derivative formula for the substitution `w(u) = u * z(u) + a * u ^ 2`. -/
theorem hasDerivAt_abelTransform {z : ℝ → ℝ} {a z' y : ℝ} (hz : HasDerivAt z z' y) :
    HasDerivAt (fun u ↦ u * z u + a * u ^ 2) (z y + y * z' + 2 * a * y) y := by
  have hd1 := (hasDerivAt_id' y).fun_mul hz
  have hd2 := ((hasDerivAt_id' y).fun_pow 2).const_mul a
  convert hd1.fun_add hd2 using 1
  ring

/-- Transformation of the Abel ODE under `w(u) = u * z(u) + a * u ^ 2` for `y ≠ 0`. -/
theorem abelTransform17 {μ b N a : ℝ} {w z : ℝ → ℝ} {w' z' y : ℝ}
    (hy : y ≠ 0) (hw_eq : ∀ᶠ u in 𝓝 y, w u = u * z u + a * u ^ 2)
    (hz : HasDerivAt z z' y) (hw : HasDerivAt w w' y) :
    w y * w' =
        -2 * (2 * μ + b) * y * w y - 2 * μ * (μ + b) * y ^ 3 +
          2 * μ * (μ + b) * N ^ 2 * y ↔
      (y * z y + a * y ^ 2) * z' + (3 * a + 2 * (2 * μ + b)) * y * z y +
          z y ^ 2 + 2 * a ^ 2 * y ^ 2 =
        -2 * (2 * μ + b) * a * y ^ 2 - 2 * μ * (μ + b) * y ^ 2 +
          2 * μ * (μ + b) * N ^ 2 := by
  have hwy : w y = y * z y + a * y ^ 2 := hw_eq.self_of_nhds
  have hw_d := (hasDerivAt_abelTransform (a := a) hz).congr_of_eventuallyEq hw_eq
  have hw' : w' = z y + y * z' + 2 * a * y := hw.unique hw_d
  rw [hwy, hw']
  have hid :
      ((y * z y + a * y ^ 2) * (z y + y * z' + 2 * a * y)) -
          (-2 * (2 * μ + b) * y * (y * z y + a * y ^ 2) - 2 * μ * (μ + b) * y ^ 3 +
            2 * μ * (μ + b) * N ^ 2 * y) =
        y *
          (((y * z y + a * y ^ 2) * z' + (3 * a + 2 * (2 * μ + b)) * y * z y +
              z y ^ 2 + 2 * a ^ 2 * y ^ 2) -
            (-2 * (2 * μ + b) * a * y ^ 2 - 2 * μ * (μ + b) * y ^ 2 +
              2 * μ * (μ + b) * N ^ 2)) := by
    ring
  constructor <;> intro h
  · have hzero :
        y *
            (((y * z y + a * y ^ 2) * z' + (3 * a + 2 * (2 * μ + b)) * y * z y +
                z y ^ 2 + 2 * a ^ 2 * y ^ 2) -
              (-2 * (2 * μ + b) * a * y ^ 2 - 2 * μ * (μ + b) * y ^ 2 +
                2 * μ * (μ + b) * N ^ 2)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hzero with hy0 | hr
    · exact False.elim (hy hy0)
    · linarith
  · rw [h, sub_self, mul_zero] at hid
    linarith

/-- Algebraic inversion step eliminating the cross term via `a = -(2 / 3) * (2 * μ + b)` and
inverting `z' * y' = 1`. -/
theorem bernoulliInv18_of_abel17 {μ b N : ℝ} {y z : ℝ → ℝ} {y' z' z₀ : ℝ}
    (hz_eq : z (y z₀) = z₀) (hinv : z' * y' = 1) :
    (y z₀ * z (y z₀) + -(2 / 3) * (2 * μ + b) * y z₀ ^ 2) * z' +
        (3 * (-(2 / 3) * (2 * μ + b)) + 2 * (2 * μ + b)) * y z₀ * z (y z₀) +
        z (y z₀) ^ 2 + 2 * (-(2 / 3) * (2 * μ + b)) ^ 2 * y z₀ ^ 2 =
      -2 * (2 * μ + b) * (-(2 / 3) * (2 * μ + b)) * y z₀ ^ 2 -
        2 * μ * (μ + b) * y z₀ ^ 2 + 2 * μ * (μ + b) * N ^ 2 ↔
      (-z₀ ^ 2 + 2 * μ * (μ + b) * N ^ 2 +
          4 / 9 * (b + μ / 2) * (b - μ) * y z₀ ^ 2) * y' =
        y z₀ * z₀ - 2 / 3 * (2 * μ + b) * y z₀ ^ 2 := by
  rw [hz_eq]
  constructor <;> intro h
  · have hm := congrArg (· * y') h
    calc
      (-z₀ ^ 2 + 2 * μ * (μ + b) * N ^ 2 +
            4 / 9 * (b + μ / 2) * (b - μ) * y z₀ ^ 2) * y'
        = (-2 * (2 * μ + b) * (-(2 / 3) * (2 * μ + b)) * y z₀ ^ 2 -
              2 * μ * (μ + b) * y z₀ ^ 2 + 2 * μ * (μ + b) * N ^ 2 - z₀ ^ 2 -
              2 * (-(2 / 3) * (2 * μ + b)) ^ 2 * y z₀ ^ 2) * y' := by
            ring
      _ = ((y z₀ * z₀ + -(2 / 3) * (2 * μ + b) * y z₀ ^ 2) * z' +
              (3 * (-(2 / 3) * (2 * μ + b)) + 2 * (2 * μ + b)) * y z₀ * z₀) * y' := by
            linarith
      _ = (y z₀ * z₀ - 2 / 3 * (2 * μ + b) * y z₀ ^ 2) * (z' * y') := by ring
      _ = y z₀ * z₀ - 2 / 3 * (2 * μ + b) * y z₀ ^ 2 := by rw [hinv, mul_one]
  · have hm := congrArg (· * z') h
    have hmul :
        (-z₀ ^ 2 + 2 * μ * (μ + b) * N ^ 2 +
              4 / 9 * (b + μ / 2) * (b - μ) * y z₀ ^ 2) * (z' * y') =
          (y z₀ * z₀ - 2 / 3 * (2 * μ + b) * y z₀ ^ 2) * z' := by
      linarith
    rw [hinv, mul_one] at hmul
    linarith

/-- Full reduction from the Abel ODE to the Bernoulli-type inverse equation under local
inversion `z (y u) = u` near `z₀` and `a = -(2 / 3) * (2 * μ + b)`. -/
theorem bernoulliInv18 {μ b N : ℝ} {w y z : ℝ → ℝ} {w' y' z' z₀ : ℝ}
    (hy0 : y z₀ ≠ 0)
    (hw_eq : ∀ᶠ u in 𝓝 (y z₀), w u = u * z u + -(2 / 3) * (2 * μ + b) * u ^ 2)
    (hz : HasDerivAt z z' (y z₀)) (hw : HasDerivAt w w' (y z₀))
    (hy : HasDerivAt y y' z₀) (hcomp : ∀ᶠ u in 𝓝 z₀, z (y u) = u) :
    w (y z₀) * w' =
        -2 * (2 * μ + b) * y z₀ * w (y z₀) - 2 * μ * (μ + b) * y z₀ ^ 3 +
          2 * μ * (μ + b) * N ^ 2 * y z₀ ↔
      (-z₀ ^ 2 + 2 * μ * (μ + b) * N ^ 2 +
          4 / 9 * (b + μ / 2) * (b - μ) * y z₀ ^ 2) * y' =
        y z₀ * z₀ - 2 / 3 * (2 * μ + b) * y z₀ ^ 2 := by
  have hz_eq : z (y z₀) = z₀ := hcomp.self_of_nhds
  have hid : HasDerivAt (fun u ↦ z (y u)) 1 z₀ :=
    (hasDerivAt_id z₀).congr_of_eventuallyEq hcomp
  have hinv : z' * y' = 1 := (hz.comp z₀ hy).unique hid
  exact (abelTransform17 hy0 hw_eq hz hw).trans (bernoulliInv18_of_abel17 hz_eq hinv)

/-- Specialization of the inverted equation to the Bernoulli ODE for `b = -μ / 2`. -/
theorem bernoulliODE19 {μ N yz y' z₀ : ℝ} (hden : -z₀ ^ 2 + μ ^ 2 * N ^ 2 ≠ 0) :
    (-z₀ ^ 2 + 2 * μ * (μ + (-μ / 2)) * N ^ 2 +
          4 / 9 * (-μ / 2 + μ / 2) * (-μ / 2 - μ) * yz ^ 2) * y' =
        yz * z₀ - 2 / 3 * (2 * μ + (-μ / 2)) * yz ^ 2 ↔
      y' = (yz * z₀ - μ * yz ^ 2) / (-z₀ ^ 2 + μ ^ 2 * N ^ 2) := by
  have hlhs :
      -z₀ ^ 2 + 2 * μ * (μ + (-μ / 2)) * N ^ 2 +
          4 / 9 * (-μ / 2 + μ / 2) * (-μ / 2 - μ) * yz ^ 2 =
        -z₀ ^ 2 + μ ^ 2 * N ^ 2 := by ring
  have hrhs : yz * z₀ - 2 / 3 * (2 * μ + (-μ / 2)) * yz ^ 2 = yz * z₀ - μ * yz ^ 2 := by ring
  rw [hlhs, hrhs, mul_comm]
  exact (eq_div_iff_mul_eq hden).symm

/-- Specialization of the inverted equation to the Bernoulli ODE for `b = μ`. -/
theorem bernoulliODE20 {μ N yz y' z₀ : ℝ} (hden : -z₀ ^ 2 + 4 * μ ^ 2 * N ^ 2 ≠ 0) :
    (-z₀ ^ 2 + 2 * μ * (μ + μ) * N ^ 2 +
          4 / 9 * (μ + μ / 2) * (μ - μ) * yz ^ 2) * y' =
        yz * z₀ - 2 / 3 * (2 * μ + μ) * yz ^ 2 ↔
      y' = (yz * z₀ - 2 * μ * yz ^ 2) / (-z₀ ^ 2 + 4 * μ ^ 2 * N ^ 2) := by
  have hlhs :
      -z₀ ^ 2 + 2 * μ * (μ + μ) * N ^ 2 +
          4 / 9 * (μ + μ / 2) * (μ - μ) * yz ^ 2 =
        -z₀ ^ 2 + 4 * μ ^ 2 * N ^ 2 := by ring
  have hrhs : yz * z₀ - 2 / 3 * (2 * μ + μ) * yz ^ 2 = yz * z₀ - 2 * μ * yz ^ 2 := by ring
  rw [hlhs, hrhs, mul_comm]
  exact (eq_div_iff_mul_eq hden).symm

end AbelAndBernoulli

section BernoulliExplicitSolution

/-- Explicit Bernoulli-equation solution `y(ξ) = N / (ξ + B * √|ξ ^ 2 - 1|)`. -/
def ySol21 (N B ξ : ℝ) : ℝ :=
  N / (ξ + B * Real.sqrt |ξ ^ 2 - 1|)

/-- Definitional formula for `ySol21`. -/
theorem ySol21_def (N B : ℝ) :
    ySol21 N B = fun ξ ↦ N / (ξ + B * Real.sqrt |ξ ^ 2 - 1|) := by rfl

@[simp]
theorem ySol21_apply (N B ξ : ℝ) :
    ySol21 N B ξ = N / (ξ + B * Real.sqrt |ξ ^ 2 - 1|) := by rfl

/-- Reflection symmetry `ySol21 N B (-ξ) = -ySol21 N (-B) ξ`. -/
theorem ySol21_neg (N B ξ : ℝ) : ySol21 N B (-ξ) = -ySol21 N (-B) ξ := by
  simp only [ySol21_apply, neg_sq]
  rw [← div_neg]
  congr 1
  ring

private lemma hasDerivAt_sqrt_abs_sq_sub_one_of_gt {ξ : ℝ} (hξ : 1 < |ξ|) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt |u ^ 2 - 1|) (ξ / Real.sqrt |ξ ^ 2 - 1|) ξ := by
  have hpos : 0 < ξ ^ 2 - 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ 2 - 1) ξ := by fun_prop
  have hev : ∀ᶠ u in 𝓝 ξ, Real.sqrt |u ^ 2 - 1| = Real.sqrt (u ^ 2 - 1) := by
    filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with u hu
    rw [abs_of_pos hu]
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * ξ) ξ := by
    simpa using (((hasDerivAt_id ξ).fun_pow 2).sub_const 1)
  have hdr := hsq.sqrt hpos.ne'
  have hval : (2 * ξ) / (2 * Real.sqrt (ξ ^ 2 - 1)) = ξ / Real.sqrt |ξ ^ 2 - 1| := by
    rw [abs_of_pos hpos]
    ring
  rw [hval] at hdr
  exact hdr.congr_of_eventuallyEq hev

private lemma hasDerivAt_sqrt_abs_sq_sub_one_of_lt {ξ : ℝ} (hξ : |ξ| < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt |u ^ 2 - 1|) (-ξ / Real.sqrt |ξ ^ 2 - 1|) ξ := by
  have hpos : 0 < 1 - ξ ^ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
  have hcont : ContinuousAt (fun u : ℝ ↦ 1 - u ^ 2) ξ := by fun_prop
  have hev : ∀ᶠ u in 𝓝 ξ, Real.sqrt |u ^ 2 - 1| = Real.sqrt (1 - u ^ 2) := by
    filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with u hu
    rw [← neg_sub 1 (u ^ 2), abs_neg, abs_of_pos hu]
  have hsq : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * ξ) ξ := by
    simpa [neg_mul] using ((hasDerivAt_const ξ 1).fun_sub ((hasDerivAt_id ξ).fun_pow 2))
  have hdr := hsq.sqrt hpos.ne'
  have hval : (-2 * ξ) / (2 * Real.sqrt (1 - ξ ^ 2)) = -ξ / Real.sqrt |ξ ^ 2 - 1| := by
    rw [← neg_sub 1 (ξ ^ 2), abs_neg, abs_of_pos hpos]
    ring
  rw [hval] at hdr
  exact hdr.congr_of_eventuallyEq hev

private lemma ySol21_solves_bernoulli19_of_branch {μ N B ξ σ : ℝ}
    (hμ : μ ≠ 0) (hN : N ≠ 0) (hξ_sq : ξ ^ 2 - 1 ≠ 0)
    (hden : ξ + B * Real.sqrt |ξ ^ 2 - 1| ≠ 0)
    (hS_sq : Real.sqrt |ξ ^ 2 - 1| ^ 2 = -σ * (1 - ξ ^ 2))
    (hd : HasDerivAt (fun u : ℝ ↦ Real.sqrt |u ^ 2 - 1|)
      (σ * ξ / Real.sqrt |ξ ^ 2 - 1|) ξ) :
    HasDerivAt (fun z ↦ ySol21 N B (z / (μ * N)))
      ((ySol21 N B ξ * (μ * N * ξ) - μ * ySol21 N B ξ ^ 2) /
        (-(μ * N * ξ) ^ 2 + μ ^ 2 * N ^ 2)) (μ * N * ξ) := by
  set D := ξ + B * Real.sqrt |ξ ^ 2 - 1|
  set S := Real.sqrt |ξ ^ 2 - 1|
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hξ_sq)).ne'
  have h1_ne : 1 - ξ ^ 2 ≠ 0 := fun h ↦ hξ_sq (by linarith)
  have hD_d :
      HasDerivAt (fun u : ℝ ↦ u + B * Real.sqrt |u ^ 2 - 1|) (1 + B * (σ * ξ / S)) ξ :=
    (hasDerivAt_id ξ).fun_add (hd.const_mul B)
  have hy_d : HasDerivAt (ySol21 N B) (N * (-(1 + B * (σ * ξ / S)) / D ^ 2)) ξ := by
    have hinv := hD_d.fun_inv hden
    have hcm := hinv.const_mul N
    simpa only [ySol21_def, div_eq_mul_inv] using hcm
  have hlin : HasDerivAt (fun z : ℝ ↦ z / (μ * N)) (1 / (μ * N)) (μ * N * ξ) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (μ * N * ξ)).mul_const (μ * N)⁻¹
  have harg : (μ * N * ξ) / (μ * N) = ξ := by field_simp [hμ, hN]
  have hcomp := hy_d.comp_of_eq (μ * N * ξ) hlin harg.symm
  have hval :
      N * (-(1 + B * (σ * ξ / S)) / D ^ 2) * (1 / (μ * N)) =
        (ySol21 N B ξ * (μ * N * ξ) - μ * ySol21 N B ξ ^ 2) /
          (-(μ * N * ξ) ^ 2 + μ ^ 2 * N ^ 2) := by
    rw [ySol21_apply]
    change N * (-(1 + B * (σ * ξ / S)) / D ^ 2) * (1 / (μ * N)) =
      (N / D * (μ * N * ξ) - μ * (N / D) ^ 2) / (-(μ * N * ξ) ^ 2 + μ ^ 2 * N ^ 2)
    have hstep1 :
        N * (-(1 + B * (σ * ξ / S)) / D ^ 2) * (1 / (μ * N)) =
          -(S + B * σ * ξ) / (μ * S * D ^ 2) := by
      field_simp [hμ, hN, hS_ne, hden]
    have hstep2 :
        (N / D * (μ * N * ξ) - μ * (N / D) ^ 2) / (-(μ * N * ξ) ^ 2 + μ ^ 2 * N ^ 2) =
          (ξ * D - 1) / (μ * (1 - ξ ^ 2) * D ^ 2) := by
      have hden_fac : -(μ * N * ξ) ^ 2 + μ ^ 2 * N ^ 2 = μ ^ 2 * N ^ 2 * (1 - ξ ^ 2) := by ring
      rw [hden_fac]
      field_simp [hμ, hN, hden, h1_ne]
    rw [hstep1, hstep2]
    have hnum : -(S + B * σ * ξ) * (1 - ξ ^ 2) = (ξ * D - 1) * S := by
      have hD_def : D = ξ + B * S := rfl
      rw [hD_def]
      calc
        -(S + B * σ * ξ) * (1 - ξ ^ 2)
          = -S * (1 - ξ ^ 2) - B * σ * ξ * (1 - ξ ^ 2) := by ring
        _ = (ξ ^ 2 - 1) * S + B * ξ * (-σ * (1 - ξ ^ 2)) := by ring
        _ = (ξ ^ 2 - 1) * S + B * ξ * S ^ 2 := by rw [hS_sq]
        _ = (ξ * (ξ + B * S) - 1) * S := by ring
    have hnum' :
        -(S + B * σ * ξ) * (μ * (1 - ξ ^ 2) * D ^ 2) =
          (ξ * D - 1) * (μ * S * D ^ 2) := by
      linear_combination (μ * D ^ 2) * hnum
    have hne1 : μ * S * D ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hμ hS_ne) (pow_ne_zero 2 hden)
    have hne2 : μ * (1 - ξ ^ 2) * D ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hμ h1_ne) (pow_ne_zero 2 hden)
    exact (div_eq_div_iff hne1 hne2).mpr hnum'
  rwa [hval] at hcomp

/-- Explicit solution `ySol21` solves the `b = -μ / 2` Bernoulli ODE on both `|ξ| < 1` and
`|ξ| > 1` whenever `μ ≠ 0`, `N ≠ 0`, and `ξ + B * √|ξ ^ 2 - 1| ≠ 0`. -/
theorem ySol21_solves_bernoulli19 {μ N B ξ : ℝ}
    (hμ : μ ≠ 0) (hN : N ≠ 0) (hξ : |ξ| ≠ 1)
    (hden : ξ + B * Real.sqrt |ξ ^ 2 - 1| ≠ 0) :
    HasDerivAt (fun z ↦ ySol21 N B (z / (μ * N)))
      ((ySol21 N B ξ * (μ * N * ξ) - μ * ySol21 N B ξ ^ 2) /
        (-(μ * N * ξ) ^ 2 + μ ^ 2 * N ^ 2)) (μ * N * ξ) := by
  have hξ_sq : ξ ^ 2 - 1 ≠ 0 := by
    intro h
    apply hξ
    nlinarith [sq_abs ξ, abs_nonneg ξ]
  rcases ne_iff_lt_or_gt.mp hξ with hlt | hgt
  · have hpos : 0 < 1 - ξ ^ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hS_sq : Real.sqrt |ξ ^ 2 - 1| ^ 2 = -(-1 : ℝ) * (1 - ξ ^ 2) := by
      rw [← neg_sub 1 (ξ ^ 2), abs_neg, abs_of_pos hpos, Real.sq_sqrt hpos.le]
      ring
    have hd := hasDerivAt_sqrt_abs_sq_sub_one_of_lt hlt
    have hd' :
        HasDerivAt (fun u : ℝ ↦ Real.sqrt |u ^ 2 - 1|)
          ((-1 : ℝ) * ξ / Real.sqrt |ξ ^ 2 - 1|) ξ := by
      simpa only [neg_one_mul] using hd
    exact ySol21_solves_bernoulli19_of_branch hμ hN hξ_sq hden hS_sq hd'
  · have hpos : 0 < ξ ^ 2 - 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hS_sq : Real.sqrt |ξ ^ 2 - 1| ^ 2 = -(1 : ℝ) * (1 - ξ ^ 2) := by
      rw [abs_of_pos hpos, Real.sq_sqrt hpos.le]
      ring
    have hd := hasDerivAt_sqrt_abs_sq_sub_one_of_gt hgt
    have hd' :
        HasDerivAt (fun u : ℝ ↦ Real.sqrt |u ^ 2 - 1|)
          ((1 : ℝ) * ξ / Real.sqrt |ξ ^ 2 - 1|) ξ := by
      simpa only [one_mul] using hd
    exact ySol21_solves_bernoulli19_of_branch hμ hN hξ_sq hden hS_sq hd'

/-- Scaling `μ ↦ 2 * μ` turns `ySol21` into an exact solution of the `b = μ` Bernoulli ODE. -/
theorem ySol21_scaled_solves_bernoulli20 {μ N B ξ : ℝ}
    (hμ : μ ≠ 0) (hN : N ≠ 0) (hξ : |ξ| ≠ 1)
    (hden : ξ + B * Real.sqrt |ξ ^ 2 - 1| ≠ 0) :
    HasDerivAt (fun z ↦ ySol21 N B (z / (2 * μ * N)))
      ((ySol21 N B ξ * (2 * μ * N * ξ) - 2 * μ * ySol21 N B ξ ^ 2) /
        (-(2 * μ * N * ξ) ^ 2 + 4 * μ ^ 2 * N ^ 2)) (2 * μ * N * ξ) := by
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  have hsol := ySol21_solves_bernoulli19 h2μ hN hξ hden
  have hsq : (2 * μ) ^ 2 * N ^ 2 = 4 * μ ^ 2 * N ^ 2 := by ring
  simpa only [mul_assoc, hsq] using hsol

/-- Value of `ySol21` at `ξ = 1`. -/
theorem ySol21_at_one (N B : ℝ) : ySol21 N B 1 = N := by
  simp [ySol21_apply]

/-- Value of `ySol21` at `ξ = -1`. -/
theorem ySol21_at_neg_one (N B : ℝ) : ySol21 N B (-1) = -N := by
  simp [ySol21_apply, div_neg]

/-- Continuity of `ySol21` at the cusp point `ξ = 1`. -/
theorem ySol21_continuousAt_one (N B : ℝ) : ContinuousAt (ySol21 N B) 1 := by
  rw [ySol21_def]
  refine ContinuousAt.div continuousAt_const ?_ ?_
  · fun_prop
  · norm_num

/-- Continuity of `ySol21` at the second cusp point `ξ = -1`. -/
theorem ySol21_continuousAt_neg_one (N B : ℝ) : ContinuousAt (ySol21 N B) (-1) := by
  have hneg : ContinuousAt (fun ξ : ℝ ↦ -ξ) (-1) := continuousAt_id.neg
  have h1 : ContinuousAt (ySol21 N (-B)) (-(-1 : ℝ)) := by
    simpa only [neg_neg] using ySol21_continuousAt_one N (-B)
  have hcomp : ContinuousAt (fun ξ : ℝ ↦ -ySol21 N (-B) (-ξ)) (-1) := (h1.comp hneg).neg
  have hfun : (fun ξ : ℝ ↦ -ySol21 N (-B) (-ξ)) = ySol21 N B := by
    ext ξ
    rw [ySol21_neg, neg_neg, neg_neg]
  rwa [hfun] at hcomp

/-- Non-differentiability (cusp) of `ySol21` at `ξ = 1` when `N ≠ 0` and `B ≠ 0`. -/
theorem ySol21_not_differentiableAt_one {N B : ℝ} (hN : N ≠ 0) (hB : B ≠ 0) :
    ¬ DifferentiableAt ℝ (ySol21 N B) 1 := by
  intro hd
  let D : ℝ → ℝ := fun ξ ↦ ξ + B * Real.sqrt |ξ ^ 2 - 1|
  have hD_cont : ContinuousAt D 1 := by fun_prop
  have hD_one : D 1 = 1 := by simp [D]
  have hD_ne : ∀ᶠ ξ in 𝓝 1, D ξ ≠ 0 :=
    hD_cont.eventually_ne (by rw [hD_one]; exact one_ne_zero)
  have hinv_diff : DifferentiableAt ℝ (fun ξ ↦ N / ySol21 N B ξ) 1 :=
    (differentiableAt_const N).fun_div hd (by simp [hN])
  have heq : (fun ξ ↦ N / ySol21 N B ξ) =ᶠ[𝓝 1] D := by
    filter_upwards [hD_ne] with ξ hξ
    rw [ySol21_apply]
    change N / (N / D ξ) = D ξ
    field_simp [hN, hξ]
  have hD_diff : DifferentiableAt ℝ D 1 := hinv_diff.congr_of_eventuallyEq heq.symm
  have hsqrt_diff : DifferentiableAt ℝ (fun ξ ↦ Real.sqrt |ξ ^ 2 - 1|) 1 := by
    have hsub := ((hD_diff.fun_sub differentiableAt_fun_id).div_const B)
    have hfn : (fun ξ ↦ (D ξ - ξ) / B) = fun ξ ↦ Real.sqrt |ξ ^ 2 - 1| := by
      ext ξ
      simp only [D]
      field_simp [hB]
      ring
    rwa [hfn] at hsub
  let g : ℝ → ℝ := fun ξ ↦ Real.sqrt |ξ ^ 2 - 1|
  have hg : HasDerivAt g (deriv g 1) 1 := hsqrt_diff.hasDerivAt
  have hslope : Tendsto (fun h ↦ (g (1 + h) - g 1) / h) (𝓝[≠] 0) (𝓝 (deriv g 1)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hg1 : g 1 = 0 := by simp [g]
  simp only [hg1, sub_zero] at hslope
  have hbound : ∀ᶠ h in 𝓝[≠] 0, |g (1 + h) / h| < |deriv g 1| + 1 :=
    hslope.abs.eventually (gt_mem_nhds (by linarith [abs_nonneg (deriv g 1)]))
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hbound) with ⟨δ, hδ, hball⟩
  let C : ℝ := |deriv g 1| + 1
  let h : ℝ := min (δ / 2) (1 / (C ^ 2 + 1))
  have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
  have hh_lt_δ : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt : |g (1 + h) / h| < C := by
    refine hball ?_ hh_pos.ne'
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact hh_lt_δ
  have hsq_lt : g (1 + h) ^ 2 < C ^ 2 * h ^ 2 := by
    have hsq1 : (g (1 + h) / h) ^ 2 < C ^ 2 := by
      rw [← sq_abs (g (1 + h) / h)]
      exact sq_lt_sq' (by linarith [abs_nonneg (g (1 + h) / h)]) hlt
    have hh_sq_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
    calc
      g (1 + h) ^ 2 = (g (1 + h) / h) ^ 2 * h ^ 2 := by field_simp [hh_pos.ne']
      _ < C ^ 2 * h ^ 2 := mul_lt_mul_of_pos_right hsq1 hh_sq_pos
  have hg_sq : g (1 + h) ^ 2 = 2 * h + h ^ 2 := by
    have hpos : 0 < (1 + h) ^ 2 - 1 := by nlinarith
    simp only [g]
    rw [abs_of_pos hpos, Real.sq_sqrt hpos.le]
    ring
  have hC_bound : C ^ 2 * h ≤ 1 := by
    have hle : h ≤ 1 / (C ^ 2 + 1) := min_le_right _ _
    have hden : 0 < C ^ 2 + 1 := by positivity
    have hmul : (C ^ 2 + 1) * h ≤ 1 := (le_div_iff₀' hden).mp hle
    nlinarith [sq_nonneg C, hh_pos]
  nlinarith

/-- Non-differentiability (cusp) of `ySol21` at `ξ = -1` when `N ≠ 0` and `B ≠ 0`. -/
theorem ySol21_not_differentiableAt_neg_one {N B : ℝ} (hN : N ≠ 0) (hB : B ≠ 0) :
    ¬ DifferentiableAt ℝ (ySol21 N B) (-1) := by
  intro hd
  have hcomp : DifferentiableAt ℝ (fun ξ : ℝ ↦ -ySol21 N B (-ξ)) 1 :=
    (hd.comp 1 differentiableAt_id.neg).neg
  have hfun : (fun ξ : ℝ ↦ -ySol21 N B (-ξ)) = ySol21 N (-B) := by
    ext ξ
    rw [ySol21_neg, neg_neg]
  rw [hfun] at hcomp
  exact ySol21_not_differentiableAt_one hN (neg_ne_zero.mpr hB) hcomp

private lemma tendsto_sqrt_one_sub_inv_sq_atTop :
    Tendsto (fun ξ : ℝ ↦ Real.sqrt (1 - (ξ ^ 2)⁻¹)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun ξ : ℝ ↦ ξ ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hinv : Tendsto (fun ξ : ℝ ↦ (ξ ^ 2)⁻¹) atTop (𝓝 0) :=
    hpow.inv_tendsto_atTop
  have hsub : Tendsto (fun ξ : ℝ ↦ 1 - (ξ ^ 2)⁻¹) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  simpa using hsub.sqrt

/-- Asymptotic decay `ySol21 N B ξ → 0` as `ξ → +∞` whenever `B ≠ -1`. -/
theorem ySol21_tendsto_zero_atTop {N B : ℝ} (hB : B ≠ -1) :
    Tendsto (ySol21 N B) atTop (𝓝 0) := by
  have hlim : Tendsto (fun ξ : ℝ ↦ ‖1 + B * Real.sqrt (1 - (ξ ^ 2)⁻¹)‖) atTop (𝓝 ‖1 + B‖) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_sqrt_one_sub_inv_sq_atTop.const_mul B)
    simpa only [mul_one] using h1.norm
  have hpos : 0 < ‖1 + B‖ := norm_pos_iff.mpr (by intro h; apply hB; linarith)
  have hmul :
      Tendsto (fun ξ : ℝ ↦ ‖ξ‖ * ‖1 + B * Real.sqrt (1 - (ξ ^ 2)⁻¹)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.atTop_mul_pos hpos hlim
  have hev :
      (fun ξ : ℝ ↦ ‖ξ + B * Real.sqrt |ξ ^ 2 - 1|‖) =ᶠ[atTop]
        fun ξ : ℝ ↦ ‖ξ‖ * ‖1 + B * Real.sqrt (1 - (ξ ^ 2)⁻¹)‖ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ξ hξ
    have hξ0 : 0 < ξ := by linarith
    have hpos_sq : 0 < ξ ^ 2 - 1 := by nlinarith
    have hfac : ξ ^ 2 - 1 = ξ ^ 2 * (1 - (ξ ^ 2)⁻¹) := by field_simp [hξ0.ne']
    have hsqrt : Real.sqrt |ξ ^ 2 - 1| = ξ * Real.sqrt (1 - (ξ ^ 2)⁻¹) := by
      rw [abs_of_pos hpos_sq, hfac, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0.le]
    rw [hsqrt, ← norm_mul]
    congr 1
    ring
  have hden_norm : Tendsto (fun ξ : ℝ ↦ ‖ξ + B * Real.sqrt |ξ ^ 2 - 1|‖) atTop atTop :=
    hmul.congr' hev.symm
  have hinv_norm :
      Tendsto (fun ξ : ℝ ↦ ‖(ξ + B * Real.sqrt |ξ ^ 2 - 1|)⁻¹‖) atTop (𝓝 0) := by
    convert hden_norm.inv_tendsto_atTop using 1
    ext ξ
    simp
  have hinv : Tendsto (fun ξ : ℝ ↦ (ξ + B * Real.sqrt |ξ ^ 2 - 1|)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm
  have hsol : Tendsto (fun ξ : ℝ ↦ N * (ξ + B * Real.sqrt |ξ ^ 2 - 1|)⁻¹) atTop (𝓝 (N * 0)) :=
    hinv.const_mul N
  simpa only [ySol21_def, div_eq_mul_inv, mul_zero] using hsol

/-- Asymptotic decay `ySol21 N B ξ → 0` as `ξ → -∞` whenever `B ≠ 1`. -/
theorem ySol21_tendsto_zero_atBot {N B : ℝ} (hB : B ≠ 1) :
    Tendsto (ySol21 N B) atBot (𝓝 0) := by
  have hmB : -B ≠ -1 := by intro h; apply hB; linarith
  have hcomp : Tendsto (fun ξ : ℝ ↦ -ySol21 N (-B) (-ξ)) atBot (𝓝 (-0)) :=
    ((ySol21_tendsto_zero_atTop (N := N) hmB).comp tendsto_neg_atBot_atTop).neg
  have hfun : (fun ξ : ℝ ↦ -ySol21 N (-B) (-ξ)) = ySol21 N B := by
    ext ξ
    rw [ySol21_neg, neg_neg, neg_neg]
  rw [neg_zero] at hcomp
  rwa [hfun] at hcomp

/-- Slant asymptote `ySol21 N (-1) ξ / ξ → 2 * N` as `ξ → +∞`. -/
theorem ySol21_B_neg_one_atTop (N : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ySol21 N (-1) ξ / ξ) atTop (𝓝 (2 * N)) := by
  have hlim :
      Tendsto (fun ξ : ℝ ↦ N * (1 + Real.sqrt (1 - (ξ ^ 2)⁻¹))) atTop (𝓝 (N * (1 + 1))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_sqrt_one_sub_inv_sq_atTop).const_mul N
  have htwo : N * (1 + 1) = 2 * N := by ring
  rw [htwo] at hlim
  have hev :
      (fun ξ : ℝ ↦ ySol21 N (-1) ξ / ξ) =ᶠ[atTop]
        fun ξ : ℝ ↦ N * (1 + Real.sqrt (1 - (ξ ^ 2)⁻¹)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ξ hξ
    have hξ0 : 0 < ξ := by linarith
    have hpos_sq : 0 < ξ ^ 2 - 1 := by nlinarith
    have hconj : (ξ - Real.sqrt (ξ ^ 2 - 1)) * (ξ + Real.sqrt (ξ ^ 2 - 1)) = 1 := by
      calc
        (ξ - Real.sqrt (ξ ^ 2 - 1)) * (ξ + Real.sqrt (ξ ^ 2 - 1))
          = ξ ^ 2 - Real.sqrt (ξ ^ 2 - 1) ^ 2 := by ring
        _ = ξ ^ 2 - (ξ ^ 2 - 1) := by rw [Real.sq_sqrt hpos_sq.le]
        _ = 1 := by ring
    have hfac : ξ ^ 2 - 1 = ξ ^ 2 * (1 - (ξ ^ 2)⁻¹) := by field_simp [hξ0.ne']
    have hsqrt : Real.sqrt (ξ ^ 2 - 1) = ξ * Real.sqrt (1 - (ξ ^ 2)⁻¹) := by
      rw [hfac, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0.le]
    rw [ySol21_apply, abs_of_pos hpos_sq]
    have hdiv :
        N / (ξ + -1 * Real.sqrt (ξ ^ 2 - 1)) = N * (ξ + Real.sqrt (ξ ^ 2 - 1)) := by
      calc
        N / (ξ + -1 * Real.sqrt (ξ ^ 2 - 1))
          = N / (ξ - Real.sqrt (ξ ^ 2 - 1)) := by ring_nf
        _ = (N * (ξ + Real.sqrt (ξ ^ 2 - 1))) /
              ((ξ - Real.sqrt (ξ ^ 2 - 1)) * (ξ + Real.sqrt (ξ ^ 2 - 1))) := by
            have hne : ξ + Real.sqrt (ξ ^ 2 - 1) ≠ 0 := by positivity
            field_simp [hne]
        _ = N * (ξ + Real.sqrt (ξ ^ 2 - 1)) := by rw [hconj, div_one]
    rw [hdiv, hsqrt]
    field_simp [hξ0.ne']
  exact hlim.congr' hev.symm

/-- Slant asymptote `ySol21 N 1 ξ / ξ → 2 * N` as `ξ → -∞`, matching Fig. 2(a) (`main.tex:376`). -/
theorem ySol21_B_one_atBot (N : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ySol21 N 1 ξ / ξ) atBot (𝓝 (2 * N)) := by
  have hcomp : Tendsto (fun ξ : ℝ ↦ ySol21 N (-1) (-ξ) / (-ξ)) atBot (𝓝 (2 * N)) :=
    (ySol21_B_neg_one_atTop N).comp tendsto_neg_atBot_atTop
  have hfun : (fun ξ : ℝ ↦ ySol21 N (-1) (-ξ) / (-ξ)) = fun ξ : ℝ ↦ ySol21 N 1 ξ / ξ := by
    ext ξ
    rw [ySol21_neg, neg_neg, neg_div_neg_eq]
  rwa [hfun] at hcomp

/-- Counterexample to the horizontal-axis asymptote remark in `main.tex:376` / Fig. 2(a): when
`B = 1` and `N ≠ 0`, `ySol21 N 1` diverges linearly (`y(ξ) / ξ → 2 * N`) and does not tend to
`0` as `ξ → -∞`. -/
theorem ySol21_not_tendsto_zero_atBot_B_one {N : ℝ} (hN : N ≠ 0) :
    ¬ Tendsto (ySol21 N 1) atBot (𝓝 0) := by
  intro htend
  have hquot : Tendsto (fun ξ : ℝ ↦ ySol21 N 1 ξ / ξ) atBot (𝓝 (0 * 0)) := by
    simpa only [div_eq_mul_inv] using htend.mul tendsto_inv_atBot_zero
  rw [mul_zero] at hquot
  have heq := tendsto_nhds_unique (ySol21_B_one_atBot N) hquot
  exact hN (by linarith)

/-- Companion disproof for `B = -1` as `ξ → +∞`: `ySol21 N (-1)` does not tend to `0` when
`N ≠ 0`. -/
theorem ySol21_not_tendsto_zero_atTop_B_neg_one {N : ℝ} (hN : N ≠ 0) :
    ¬ Tendsto (ySol21 N (-1)) atTop (𝓝 0) := by
  intro htend
  have hquot : Tendsto (fun ξ : ℝ ↦ ySol21 N (-1) ξ / ξ) atTop (𝓝 (0 * 0)) := by
    simpa only [div_eq_mul_inv] using htend.mul tendsto_inv_atTop_zero
  rw [mul_zero] at hquot
  have heq := tendsto_nhds_unique (ySol21_B_neg_one_atTop N) hquot
  exact hN (by linarith)

end BernoulliExplicitSolution

end Papers.arxiv_2602_04747
