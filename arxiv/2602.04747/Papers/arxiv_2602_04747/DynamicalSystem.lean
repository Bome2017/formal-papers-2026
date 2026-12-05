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
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Coupled Dynamical System, Jacobians, Stability, and ODE Reductions

This module formalizes the coupled planar dynamical system (eqs. `(9)`–`(10)`,
`\label{nlqm8}`–`\label{nlqm9}`) derived from the two-state nonlinear quantum mechanics model,
its equilibrium classification, Jacobian matrices (including the exact comparison and trace-sign
disproofs for equation `(14)`, `main.tex:164`, and trace equation `(16)`,
`main.tex:174`), Routh–Hurwitz and nonlinear Lyapunov stability/instability analysis at the
equilibria (including the purely imaginary center regime at `b = -2 * μ`), forward and
converse reductions to the Levinson–Smith (eq. `(18)`) and Liénard
(eq. `(19)`) second-order equations, and explicit hyperbolic witnesses. All
results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04747

open Matrix ODE Polynomial

section VectorFieldAndEquilibria

/-- Coupled NLQM planar vector field `(dy/dt, dx/dt)` at `(y, x) = (p.1, p.2)`. -/
def nlqmVecField (μ b N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (μ * (N ^ 2 - p.1 ^ 2) + 4 * b * p.2, -2 * (b + μ) * p.1 * p.2)

/-- Definitional formula for `nlqmVecField`. -/
theorem nlqmVecField_def (μ b N : ℝ) :
    nlqmVecField μ b N =
      fun p : ℝ × ℝ ↦ (μ * (N ^ 2 - p.1 ^ 2) + 4 * b * p.2, -2 * (b + μ) * p.1 * p.2) := by
  rfl

@[simp]
theorem nlqmVecField_apply (μ b N : ℝ) (p : ℝ × ℝ) :
    nlqmVecField μ b N p =
      (μ * (N ^ 2 - p.1 ^ 2) + 4 * b * p.2, -2 * (b + μ) * p.1 * p.2) := by
  rfl

/-- Equivalence between `IsCoupledNLQMSolAt` and the vector-field derivative on `ℝ × ℝ`. -/
theorem isCoupledNLQMSolAt_iff_vecField (μ b N : ℝ) (y x : ℝ → ℝ) (t : ℝ) :
    IsCoupledNLQMSolAt μ b N y x t ↔
      HasDerivAt (fun s ↦ (y s, x s)) (nlqmVecField μ b N (y t, x t)) t := by
  rw [isCoupledNLQMSolAt_iff, nlqmVecField_apply]
  exact ⟨fun ⟨hy, hx⟩ ↦ hy.prodMk hx, fun h ↦ ⟨h.fst, h.snd⟩⟩

/-- `(N, 0)` is an equilibrium of `nlqmVecField μ b N`. -/
theorem nlqmVecField_eq_pos_N (μ b N : ℝ) :
    nlqmVecField μ b N (N, 0) = (0, 0) := by
  simp [nlqmVecField_apply]

/-- `(-N, 0)` is an equilibrium of `nlqmVecField μ b N`. -/
theorem nlqmVecField_eq_neg_N (μ b N : ℝ) :
    nlqmVecField μ b N (-N, 0) = (0, 0) := by
  simp [nlqmVecField_apply]

/-- `(0, -μ * N ^ 2 / (4 * b))` is an equilibrium of `nlqmVecField μ b N` when `b ≠ 0`. -/
theorem nlqmVecField_eq_saddle {μ b N : ℝ} (hb : b ≠ 0) :
    nlqmVecField μ b N (0, -μ * N ^ 2 / (4 * b)) = (0, 0) := by
  simp only [nlqmVecField_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, mul_zero, zero_mul, Prod.mk.injEq, and_true]
  field_simp [hb]
  ring

/-- Complete classification of equilibria of `nlqmVecField` when `μ ≠ 0`, `b ≠ 0`, and
`b + μ ≠ 0`. -/
theorem nlqmVecField_eq_zero_iff {μ b N : ℝ} (hμ : μ ≠ 0) (hb : b ≠ 0) (hbm : b + μ ≠ 0)
    (p : ℝ × ℝ) :
    nlqmVecField μ b N p = (0, 0) ↔
      p = (N, 0) ∨ p = (-N, 0) ∨ p = (0, -μ * N ^ 2 / (4 * b)) := by
  constructor
  · intro hp
    rw [nlqmVecField_apply, Prod.mk.injEq] at hp
    rcases hp with ⟨h1, h2⟩
    have hprod : p.1 * p.2 = 0 := by
      have hne : (-2 * (b + μ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hbm
      have hmul : (-2 * (b + μ)) * (p.1 * p.2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
    rcases mul_eq_zero.mp hprod with hy0 | hx0
    · right; right
      rw [hy0] at h1
      have hx : p.2 = -μ * N ^ 2 / (4 * b) := by field_simp [hb]; linarith
      exact Prod.ext hy0 hx
    · rw [hx0] at h1
      have hsq : p.1 ^ 2 = N ^ 2 := by
        have hnz : μ * (N ^ 2 - p.1 ^ 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp hnz).resolve_left hμ]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hy
      · left; exact Prod.ext hy hx0
      · right; left; exact Prod.ext hy hx0
  · rintro (rfl | rfl | rfl)
    · exact nlqmVecField_eq_pos_N μ b N
    · exact nlqmVecField_eq_neg_N μ b N
    · exact nlqmVecField_eq_saddle hb

end VectorFieldAndEquilibria

section JacobiansAndStability

/-- Jacobian matrix of `nlqmVecField` in `(y, x)` coordinates. -/
def jacobianYX (μ b y x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 * μ * y else 4 * b)
    else (if j = 0 then -2 * (b + μ) * x else -2 * (b + μ) * y)

/-- Definitional formula for `jacobianYX`. -/
theorem jacobianYX_def (μ b y x : ℝ) :
    jacobianYX μ b y x =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -2 * μ * y else 4 * b)
        else (if j = 0 then -2 * (b + μ) * x else -2 * (b + μ) * y) := by rfl

@[simp]
theorem jacobianYX_apply (μ b y x : ℝ) (i j : Fin 2) :
    jacobianYX μ b y x i j =
      if i = 0 then (if j = 0 then -2 * μ * y else 4 * b)
      else (if j = 0 then -2 * (b + μ) * x else -2 * (b + μ) * y) := by rfl

/-- Continuous linear map on `ℝ × ℝ` representing `jacobianYX μ b y x`, defined via
`ODE.prodMatrixCLM`. -/
def jacobianYXCLM (μ b y x : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ODE.prodMatrixCLM (jacobianYX μ b y x)

/-- Definitional formula for `jacobianYXCLM`. -/
theorem jacobianYXCLM_def (μ b y x : ℝ) :
    jacobianYXCLM μ b y x = ODE.prodMatrixCLM (jacobianYX μ b y x) := by rfl

@[simp]
theorem jacobianYXCLM_apply (μ b y x : ℝ) (d : ℝ × ℝ) :
    jacobianYXCLM μ b y x d =
      (-2 * μ * y * d.1 + 4 * b * d.2, -2 * (b + μ) * x * d.1 - 2 * (b + μ) * y * d.2) := by
  rw [jacobianYXCLM_def, ODE.prodMatrixCLM_apply]
  apply Prod.ext
  · simp [jacobianYX_apply]
  · simp [jacobianYX_apply]; ring

/-- `jacobianYXCLM` agrees with `(jacobianYX μ b y x).mulVecLin` via `(d.1, d.2) ↔ Fin 2 → ℝ`. -/
theorem jacobianYXCLM_eq_mulVecLin (μ b y x : ℝ) (d : ℝ × ℝ) :
    jacobianYXCLM μ b y x d =
      ((jacobianYX μ b y x).mulVecLin (fun i : Fin 2 ↦ if i = 0 then d.1 else d.2) 0,
       (jacobianYX μ b y x).mulVecLin (fun i : Fin 2 ↦ if i = 0 then d.1 else d.2) 1) := by
  rw [jacobianYXCLM_apply]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    jacobianYX_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  apply Prod.ext
  · simp
  · simp; ring

/-- Fréchet derivative of `nlqmVecField μ b N` on `ℝ × ℝ`, given by `jacobianYXCLM`. -/
theorem hasFDerivAt_nlqmVecField (μ b N : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (nlqmVecField μ b N) (jacobianYXCLM μ b p.1 p.2) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hf1 :
      HasFDerivAt (fun q : ℝ × ℝ ↦ μ * (N ^ 2 - q.1 ^ 2) + 4 * b * q.2)
        ((-2 * μ * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (4 * b) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsq :
        HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa only [sq] using h1.fun_mul h1
    have hdiff :=
      (((hasFDerivAt_const (N ^ 2) p).fun_sub hsq).const_mul μ).fun_add (h2.const_mul (4 * b))
    convert hdiff using 1
    apply ContinuousLinearMap.ext; intro d; simp; ring
  have hf2 :
      HasFDerivAt (fun q : ℝ × ℝ ↦ -2 * (b + μ) * q.1 * q.2)
        ((-2 * (b + μ) * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-2 * (b + μ) * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hmul :
        HasFDerivAt (fun q : ℝ × ℝ ↦ -2 * (b + μ) * q.1 * q.2)
          ((-2 * (b + μ) * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            p.2 • ((-2 * (b + μ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      simpa only [mul_assoc] using (h1.const_mul (-2 * (b + μ))).fun_mul h2
    convert hmul using 1
    apply ContinuousLinearMap.ext; intro d; simp; ring
  rw [nlqmVecField_def, jacobianYXCLM_def, ODE.prodMatrixCLM_def]
  simp only [jacobianYX_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  exact hf1.prodMk hf2

/-- Fréchet derivative of `nlqmVecField` on `Fin 2 → ℝ`, directly via
`(jacobianYX μ b (v 0) (v 1)).mulVecLin`. -/
theorem hasFDerivAt_nlqmVecField_pi (μ b N : ℝ) (v : Fin 2 → ℝ) :
    HasFDerivAt
      (fun u : Fin 2 → ℝ ↦
        fun i : Fin 2 ↦
          if i = 0 then (nlqmVecField μ b N (u 0, u 1)).1
          else (nlqmVecField μ b N (u 0, u 1)).2)
      (LinearMap.toContinuousLinearMap (jacobianYX μ b (v 0) (v 1)).mulVecLin) v := by
  have hp :
      HasFDerivAt (fun u : Fin 2 → ℝ ↦ (u 0, u 1))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) v :=
    (hasFDerivAt_apply 0 v).prodMk (hasFDerivAt_apply 1 v)
  have hcomp := (hasFDerivAt_nlqmVecField μ b N (v 0, v 1)).comp v hp
  rw [hasFDerivAt_pi', Fin.forall_fin_two]
  constructor
  · simp only [Fin.isValue, ↓reduceIte]
    convert hcomp.fst using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro d
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    convert hcomp.snd using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro d
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

/-- Jacobian matrix of `nlqmVecField` written in `(x, y)` coordinate ordering. -/
def jacobianXY (μ b x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 * (b + μ) * y else -2 * (b + μ) * x)
    else (if j = 0 then 4 * b else -2 * μ * y)

/-- Definitional formula for `jacobianXY`. -/
theorem jacobianXY_def (μ b x y : ℝ) :
    jacobianXY μ b x y =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -2 * (b + μ) * y else -2 * (b + μ) * x)
        else (if j = 0 then 4 * b else -2 * μ * y) := by rfl

@[simp]
theorem jacobianXY_apply (μ b x y : ℝ) (i j : Fin 2) :
    jacobianXY μ b x y i j =
      if i = 0 then (if j = 0 then -2 * (b + μ) * y else -2 * (b + μ) * x)
      else (if j = 0 then 4 * b else -2 * μ * y) := by rfl

/-- `jacobianXY μ b x y` is the coordinate swap reindex of `jacobianYX μ b y x`. -/
theorem jacobianXY_eq_reindex (μ b x y : ℝ) :
    jacobianXY μ b x y =
      Matrix.reindex (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        (jacobianYX μ b y x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobianXY_apply, jacobianYX_apply]

/-- Literal matrix `J` printed at equation `(14)` (`\label{nlqm10}`, `main.tex:164`) for
`y = s * N, x = 0` (`s = ±1`). -/
def literalJacobianAtEq (μ b N s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 * (b + μ) * s * N else 4 * b)
    else (if j = 0 then 0 else -2 * μ * s * N)

/-- Definitional formula for `literalJacobianAtEq`. -/
theorem literalJacobianAtEq_def (μ b N s : ℝ) :
    literalJacobianAtEq μ b N s =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -2 * (b + μ) * s * N else 4 * b)
        else (if j = 0 then 0 else -2 * μ * s * N) := by rfl

@[simp]
theorem literalJacobianAtEq_apply (μ b N s : ℝ) (i j : Fin 2) :
    literalJacobianAtEq μ b N s i j =
      if i = 0 then (if j = 0 then -2 * (b + μ) * s * N else 4 * b)
      else (if j = 0 then 0 else -2 * μ * s * N) := by rfl

/-- Disproof of equation `(14)` (`\label{nlqm10}`, `main.tex:164`): when `b ≠ 0` and `N ≠ 0`,
`literalJacobianAtEq` at `y = N, x = 0` agrees with neither `jacobianYX μ b N 0` nor
`jacobianXY μ b 0 N`. -/
theorem literalJacobian_ne_jacobianYX {μ b N : ℝ} (hb : b ≠ 0) (hN : N ≠ 0) :
    literalJacobianAtEq μ b N 1 ≠ jacobianYX μ b N 0 ∧
      literalJacobianAtEq μ b N 1 ≠ jacobianXY μ b 0 N := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp only [literalJacobianAtEq_apply, jacobianYX_apply, ↓reduceIte, mul_one] at h00
    have hzero : (-2 : ℝ) * (b * N) = 0 := by linarith
    exact mul_ne_zero (by norm_num) (mul_ne_zero hb hN) hzero
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp only [literalJacobianAtEq_apply, jacobianXY_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, mul_zero] at h01
    exact hb (by linarith)

/-- Concrete witness disproving equation `(14)` (`\label{nlqm10}`, `main.tex:164`) and the
literal trace sign `+2*N*(b + 2*μ)` in trace equation `(16)` (`main.tex:174`) at `y = +N`
(`μ = 1, b = 1, N = 1`). -/
theorem literalTraceClaim_false :
    literalJacobianAtEq 1 1 1 1 ≠ jacobianYX 1 1 1 0 ∧
      literalJacobianAtEq 1 1 1 1 ≠ jacobianXY 1 1 0 1 ∧
      (jacobianYX 1 1 1 0).trace = -6 ∧
      (literalJacobianAtEq 1 1 1 1).trace = -6 ∧
      (jacobianYX 1 1 1 0).trace ≠ 2 * 1 * (1 + 2 * 1) ∧
      (literalJacobianAtEq 1 1 1 1).trace ≠ 2 * 1 * (1 + 2 * 1) := by
  have hne := literalJacobian_ne_jacobianYX (μ := 1) one_ne_zero one_ne_zero
  have htr1 : (jacobianYX 1 1 1 0).trace = -6 := by
    rw [Matrix.trace_fin_two]; simp [jacobianYX_apply]; norm_num
  have htr2 : (literalJacobianAtEq 1 1 1 1).trace = -6 := by
    rw [Matrix.trace_fin_two]; simp [literalJacobianAtEq_apply]; norm_num
  exact ⟨hne.1, hne.2, htr1, htr2, by rw [htr1]; norm_num, by rw [htr2]; norm_num⟩

/-- Exact trace and determinant at `(y, x) = (s * N, 0)` (`s = ±1`) for `jacobianYX`,
`jacobianXY`, and `literalJacobianAtEq`. -/
theorem jacobian_at_pm_N_invariants {μ b N s : ℝ} (hs : s = 1 ∨ s = -1) :
    (jacobianYX μ b (s * N) 0).trace = -2 * s * N * (b + 2 * μ) ∧
      (jacobianYX μ b (s * N) 0).det = 4 * N ^ 2 * μ * (b + μ) ∧
      (jacobianXY μ b 0 (s * N)).trace = -2 * s * N * (b + 2 * μ) ∧
      (jacobianXY μ b 0 (s * N)).det = 4 * N ^ 2 * μ * (b + μ) ∧
      (literalJacobianAtEq μ b N s).trace = -2 * s * N * (b + 2 * μ) ∧
      (literalJacobianAtEq μ b N s).det = 4 * N ^ 2 * μ * (b + μ) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_fin_two]; simp [jacobianYX_apply]; ring
  · rw [Matrix.det_fin_two]
    simp only [Fin.isValue, jacobianYX_apply, ↓reduceIte, neg_mul, one_ne_zero, mul_neg, neg_neg,
      mul_zero, sub_zero]
    calc
      2 * μ * (s * N) * (2 * (b + μ) * (s * N))
        = 4 * s ^ 2 * N ^ 2 * μ * (b + μ) := by ring
      _ = 4 * N ^ 2 * μ * (b + μ) := by rw [hs2]; ring
  · rw [Matrix.trace_fin_two]; simp [jacobianXY_apply]; ring
  · rw [Matrix.det_fin_two]
    simp only [Fin.isValue, jacobianXY_apply, ↓reduceIte, neg_mul, one_ne_zero, mul_neg, neg_neg,
      mul_zero, zero_mul, sub_zero]
    calc
      2 * (b + μ) * (s * N) * (2 * μ * (s * N))
        = 4 * s ^ 2 * N ^ 2 * μ * (b + μ) := by ring
      _ = 4 * N ^ 2 * μ * (b + μ) := by rw [hs2]; ring
  · rw [Matrix.trace_fin_two]; simp [literalJacobianAtEq_apply]; ring
  · rw [Matrix.det_fin_two]
    simp only [Fin.isValue, literalJacobianAtEq_apply, ↓reduceIte, neg_mul, one_ne_zero, mul_neg,
      neg_neg, mul_zero, sub_zero]
    calc
      2 * (b + μ) * s * N * (2 * μ * s * N)
        = 4 * s ^ 2 * N ^ 2 * μ * (b + μ) := by ring
      _ = 4 * N ^ 2 * μ * (b + μ) := by rw [hs2]; ring

/-- Planar characteristic root characterization at `(s * N, 0)` (`s = ±1`) for `jacobianYX`,
`jacobianXY`, and `literalJacobianAtEq`. -/
theorem isPlanarCharRoot_at_pm_N_iff {μ b N s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℂ) :
    (IsPlanarCharRoot (jacobianYX μ b (s * N) 0 0 0) (jacobianYX μ b (s * N) 0 0 1)
        (jacobianYX μ b (s * N) 0 1 0) (jacobianYX μ b (s * N) 0 1 1) lam ↔
      lam ^ 2 - ((-2 * s * N * (b + 2 * μ) : ℝ) : ℂ) * lam +
        ((4 * N ^ 2 * μ * (b + μ) : ℝ) : ℂ) = 0) ∧
    (IsPlanarCharRoot (jacobianXY μ b 0 (s * N) 0 0) (jacobianXY μ b 0 (s * N) 0 1)
        (jacobianXY μ b 0 (s * N) 1 0) (jacobianXY μ b 0 (s * N) 1 1) lam ↔
      lam ^ 2 - ((-2 * s * N * (b + 2 * μ) : ℝ) : ℂ) * lam +
        ((4 * N ^ 2 * μ * (b + μ) : ℝ) : ℂ) = 0) ∧
    (IsPlanarCharRoot (literalJacobianAtEq μ b N s 0 0) (literalJacobianAtEq μ b N s 0 1)
        (literalJacobianAtEq μ b N s 1 0) (literalJacobianAtEq μ b N s 1 1) lam ↔
      lam ^ 2 - ((-2 * s * N * (b + 2 * μ) : ℝ) : ℂ) * lam +
        ((4 * N ^ 2 * μ * (b + μ) : ℝ) : ℂ) = 0) := by
  obtain ⟨htr1, hdet1, htr2, hdet2, htr3, hdet3⟩ :=
    jacobian_at_pm_N_invariants (μ := μ) (b := b) (N := N) hs
  rw [Matrix.trace_fin_two] at htr1 htr2 htr3
  rw [Matrix.det_fin_two] at hdet1 hdet2 hdet3
  simp only [isPlanarCharRoot_iff, htr1, hdet1, htr2, hdet2, htr3, hdet3, iff_self, and_self]

/-- Stability of `(N, 0)` (`x = 0, y = N`) under `0 < μ`, `0 < b + μ`, `0 < N`. -/
theorem equilibrium_pos_N_isHurwitzStable {μ b N : ℝ}
    (hμ : 0 < μ) (hbm : 0 < b + μ) (hN : 0 < N) :
    (jacobianYX μ b N 0).IsHurwitzStable ∧
      (jacobianXY μ b 0 N).IsHurwitzStable ∧
      (∀ lam : ℂ, IsPlanarCharRoot (jacobianYX μ b N 0 0 0) (jacobianYX μ b N 0 0 1)
        (jacobianYX μ b N 0 1 0) (jacobianYX μ b N 0 1 1) lam → lam.re < 0) := by
  obtain ⟨htr, hdet, _⟩ := jacobian_at_pm_N_invariants (μ := μ) (b := b) (N := N)
    (s := 1) (Or.inl rfl)
  simp only [one_mul] at htr hdet
  have htr_neg : (jacobianYX μ b N 0).trace < 0 := by
    rw [htr]
    have hb2 : 0 < b + 2 * μ := by linarith
    nlinarith
  have hdet_pos : 0 < (jacobianYX μ b N 0).det := by rw [hdet]; positivity
  have hyx_stab : (jacobianYX μ b N 0).IsHurwitzStable :=
    (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr_neg, hdet_pos⟩
  have hxy_stab : (jacobianXY μ b 0 N).IsHurwitzStable := by
    rw [jacobianXY_eq_reindex, Matrix.isHurwitzStable_reindex_iff]
    exact hyx_stab
  have hroots :
      ∀ lam : ℂ, IsPlanarCharRoot (jacobianYX μ b N 0 0 0) (jacobianYX μ b N 0 0 1)
        (jacobianYX μ b N 0 1 0) (jacobianYX μ b N 0 1 1) lam → lam.re < 0 := by
    rw [ODE.forall_re_neg_of_isPlanarCharRoot_iff]
    rw [Matrix.trace_fin_two] at htr_neg
    rw [Matrix.det_fin_two] at hdet_pos
    exact ⟨htr_neg, hdet_pos⟩
  exact ⟨hyx_stab, hxy_stab, hroots⟩

/-- Instability of `(-N, 0)` (`x = 0, y = -N`) under `0 < μ`, `0 < b + μ`, `0 < N`, exhibiting
its two positive real characteristic roots `2 * μ * N` and `2 * (b + μ) * N`. -/
theorem equilibrium_neg_N_unstable {μ b N : ℝ}
    (hμ : 0 < μ) (hbm : 0 < b + μ) (hN : 0 < N) :
    ¬ (jacobianYX μ b (-N) 0).IsHurwitzStable ∧
      ¬ (jacobianXY μ b 0 (-N)).IsHurwitzStable ∧
      0 < 2 * μ * N ∧ 0 < 2 * (b + μ) * N ∧
      aeval ((2 * μ * N : ℝ) : ℂ) (jacobianYX μ b (-N) 0).charpoly = 0 ∧
      aeval ((2 * (b + μ) * N : ℝ) : ℂ) (jacobianYX μ b (-N) 0).charpoly = 0 := by
  obtain ⟨htr, _, _⟩ := jacobian_at_pm_N_invariants (μ := μ) (b := b) (N := N)
    (s := -1) (Or.inr rfl)
  simp only [neg_one_mul] at htr
  have htr_pos : 0 < (jacobianYX μ b (-N) 0).trace := by
    rw [htr]
    have hb2 : 0 < b + 2 * μ := by linarith
    nlinarith
  have hnot_yx : ¬ (jacobianYX μ b (-N) 0).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    intro ⟨hneg, _⟩; linarith
  have hnot_xy : ¬ (jacobianXY μ b 0 (-N)).IsHurwitzStable := by
    rw [jacobianXY_eq_reindex, Matrix.isHurwitzStable_reindex_iff]
    exact hnot_yx
  have hmap : ∀ z : ℂ, aeval z (jacobianYX μ b (-N) 0).charpoly =
      ((jacobianYX μ b (-N) 0).map Complex.ofReal).charpoly.eval z := fun z ↦ by
    have hm : (jacobianYX μ b (-N) 0).map Complex.ofReal =
        (jacobianYX μ b (-N) 0).map (algebraMap ℝ ℂ) := rfl
    rw [hm, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  have hr1 : aeval ((2 * μ * N : ℝ) : ℂ) (jacobianYX μ b (-N) 0).charpoly = 0 := by
    rw [hmap, ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    simp only [jacobianYX_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    push_cast; ring
  have hr2 : aeval ((2 * (b + μ) * N : ℝ) : ℂ) (jacobianYX μ b (-N) 0).charpoly = 0 := by
    rw [hmap, ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    simp only [jacobianYX_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    push_cast; ring
  exact ⟨hnot_yx, hnot_xy, by positivity, by positivity, hr1, hr2⟩

/-- Saddle instability of `(0, -μ * N ^ 2 / (4 * b))` under `0 < μ`, `0 < b + μ`, `0 < N`,
`b ≠ 0`, exhibiting a strictly positive real characteristic root. -/
theorem equilibrium_saddle_unstable {μ b N : ℝ}
    (hμ : 0 < μ) (hbm : 0 < b + μ) (hN : 0 < N) (hb : b ≠ 0) :
    (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).trace = 0 ∧
      (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).det = -2 * μ * (b + μ) * N ^ 2 ∧
      (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).det < 0 ∧
      ¬ (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).IsHurwitzStable ∧
      ¬ (jacobianXY μ b (-μ * N ^ 2 / (4 * b)) 0).IsHurwitzStable ∧
      ∃ lam : ℝ, 0 < lam ∧
        IsPlanarCharRoot
          (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 0 0)
          (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 0 1)
          (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 1 0)
          (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 1 1) lam := by
  have htr : (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).trace = 0 := by
    rw [Matrix.trace_fin_two]; simp [jacobianYX_apply]
  have hdet :
      (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).det = -2 * μ * (b + μ) * N ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [jacobianYX_apply, Fin.isValue, ↓reduceIte, mul_zero, one_ne_zero, zero_sub]
    field_simp [hb]
  have hdet_neg : (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).det < 0 := by
    rw [hdet]
    have hpos : 0 < 2 * μ * (b + μ) * N ^ 2 := by positivity
    linarith
  have hnot_yx : ¬ (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    intro ⟨_, hpos⟩; linarith
  have hnot_xy : ¬ (jacobianXY μ b (-μ * N ^ 2 / (4 * b)) 0).IsHurwitzStable := by
    rw [jacobianXY_eq_reindex, Matrix.isHurwitzStable_reindex_iff]
    exact hnot_yx
  have hdet_entries :
      jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 0 0 *
          jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 1 1 -
        jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 0 1 *
          jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b)) 1 0 < 0 := by
    rwa [← Matrix.det_fin_two]
  exact ⟨htr, hdet, hdet_neg, hnot_yx, hnot_xy,
    ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_entries⟩

/-- Nonlinear local asymptotic stability of `(N, 0)` (`x = 0, y = N`) via the planar indirect
Lyapunov theorem (`ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`). -/
theorem equilibrium_pos_N_isLocallyAsymptoticallyStable {μ b N : ℝ}
    (hμ : 0 < μ) (hbm : 0 < b + μ) (hN : 0 < N) :
    ODE.IsLocallyAsymptoticallyStable (nlqmVecField μ b N) (N, 0) := by
  obtain ⟨htr, hdet, _⟩ := jacobian_at_pm_N_invariants (μ := μ) (b := b) (N := N)
    (s := 1) (Or.inl rfl)
  simp only [one_mul] at htr hdet
  have htr_neg : (jacobianYX μ b N 0).trace < 0 := by
    rw [htr]
    have hb2 : 0 < b + 2 * μ := by linarith
    nlinarith
  have hdet_pos : 0 < (jacobianYX μ b N 0).det := by rw [hdet]; positivity
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (nlqmVecField_eq_pos_N μ b N) (hasFDerivAt_nlqmVecField μ b N (N, 0)) htr_neg hdet_pos

/-- Nonlinear Lyapunov instability of the saddle `(0, -μ * N ^ 2 / (4 * b))` via
`ODE.not_isLyapunovStable_of_contDiffAt_det_neg`. -/
theorem equilibrium_saddle_not_isLyapunovStable {μ b N : ℝ}
    (hμ : 0 < μ) (hbm : 0 < b + μ) (hN : 0 < N) (hb : b ≠ 0) :
    ¬ ODE.IsLyapunovStable (nlqmVecField μ b N) (0, -μ * N ^ 2 / (4 * b)) := by
  have hC1 : ContDiffAt ℝ 1 (nlqmVecField μ b N) (0, -μ * N ^ 2 / (4 * b)) := by
    rw [nlqmVecField_def]; fun_prop
  have hdet_neg : (jacobianYX μ b 0 (-μ * N ^ 2 / (4 * b))).det < 0 :=
    (equilibrium_saddle_unstable hμ hbm hN hb).2.2.1
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (nlqmVecField_eq_saddle hb) hC1
    (hasFDerivAt_nlqmVecField μ b N (0, -μ * N ^ 2 / (4 * b))) hdet_neg

/-- Nonlinear Lyapunov instability of `(-N, 0)` (`x = 0, y = -N`) under `0 < μ` and `0 < N`,
witnessed by the invariant-axis trajectory `(N * tanh (μ * N * t - a), 0)`. -/
theorem equilibrium_neg_N_not_isLyapunovStable {μ b N : ℝ} (hμ : 0 < μ) (hN : 0 < N) :
    ¬ ODE.IsLyapunovStable (nlqmVecField μ b N) (-N, 0) := by
  rw [ODE.isLyapunovStable_iff]
  rintro ⟨_, hstab⟩
  obtain ⟨δ, hδ, hspec⟩ := hstab (N / 2) (half_pos hN)
  have htend : Filter.Tendsto (fun a : ℝ ↦ N * (1 - Real.tanh a)) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun a : ℝ ↦ 1 - Real.tanh a) Filter.atTop (nhds (1 - 1)) :=
      tendsto_const_nhds.sub Real.tendsto_tanh_atTop
    have hmul := hsub.const_mul N
    rwa [sub_self, mul_zero] at hmul
  have hev : ∀ᶠ a : ℝ in Filter.atTop, 0 < a ∧ N * (1 - Real.tanh a) < δ :=
    (Filter.eventually_gt_atTop (0 : ℝ)).and (htend.eventually (Iio_mem_nhds hδ))
  obtain ⟨a, ha_pos, ha_lt⟩ := hev.exists
  let T : ℝ := a / (μ * N)
  have hT_nonneg : 0 ≤ T := div_nonneg ha_pos.le (by positivity)
  let c : ℝ → ℝ × ℝ := fun t ↦ (N * Real.tanh (μ * N * t - a), 0)
  have hc_sol : ODE.IsLocalForwardODESol (nlqmVecField μ b N) Set.univ (c 0) T c := by
    rw [ODE.isLocalForwardODESol_iff]
    refine ⟨hT_nonneg, rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * N * s - a) (μ * N) t :=
      (((hasDerivAt_id t).const_mul (μ * N)).sub_const a).congr_deriv (by ring)
    have hy :
        HasDerivAt (fun s : ℝ ↦ N * Real.tanh (μ * N * s - a))
          (μ * (N ^ 2 - (N * Real.tanh (μ * N * t - a)) ^ 2) + 4 * b * 0) t := by
      have hcomp := ((Real.hasDerivAt_tanh (μ * N * t - a)).comp t hlin).const_mul N
      refine hcomp.congr_deriv ?_
      rw [← Real.one_sub_tanh_sq (μ * N * t - a)]
      ring
    have hx :
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
          (-2 * (b + μ) * (N * Real.tanh (μ * N * t - a)) * 0) t :=
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
    have hprod : HasDerivAt c (nlqmVecField μ b N (c t)) t := by
      rw [nlqmVecField_apply]
      exact hy.prodMk hx
    exact hprod.hasDerivWithinAt
  have hinit : ‖c 0 - (-N, 0)‖ < δ := by
    have hsub : c 0 - (-N, 0) = (N * (1 - Real.tanh a), (0 : ℝ)) := by
      apply Prod.ext
      · change N * Real.tanh (μ * N * 0 - a) - (-N) = N * (1 - Real.tanh a)
        rw [mul_zero, zero_sub, Real.tanh_neg]
        ring
      · change (0 : ℝ) - 0 = 0
        ring
    have hpos_val : 0 < N * (1 - Real.tanh a) :=
      mul_pos hN (sub_pos.mpr (Real.tanh_lt_one a))
    have hnorm : ‖(N * (1 - Real.tanh a), (0 : ℝ))‖ = N * (1 - Real.tanh a) := by
      rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _),
        abs_of_pos hpos_val]
    rwa [hsub, hnorm]
  have hbound : ‖c T - (-N, 0)‖ < N / 2 :=
    hspec T hT_nonneg c hc_sol hinit T ⟨hT_nonneg, le_rfl⟩
  have hcT : c T = (0, 0) := by
    have harg : μ * N * T - a = 0 := by
      dsimp [T]
      field_simp [hμ.ne', hN.ne']
      ring
    apply Prod.ext
    · change N * Real.tanh (μ * N * T - a) = 0
      rw [harg, Real.tanh_zero, mul_zero]
    · rfl
  have hnormT : ‖c T - (-N, 0)‖ = N := by
    have hsub : c T - (-N, 0) = (N, (0 : ℝ)) := by
      rw [hcT]
      apply Prod.ext
      · change (0 : ℝ) - (-N) = N
        ring
      · change (0 : ℝ) - 0 = 0
        ring
    rw [hsub, Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _),
      abs_of_pos hN]
  linarith

/-- At `b = -2 * μ` with `0 < μ` and `0 < N`, the equilibrium `(0, -μ * N ^ 2 / (4 * b))`
referenced in `main.tex:181` has zero trace, strictly positive determinant `2 * μ ^ 2 * N ^ 2`,
and purely imaginary characteristic roots (`lam.re = 0`), with no positive real eigenvalue. -/
theorem equilibrium_saddle_purely_imaginary_at_neg_two_mu {μ N : ℝ}
    (hμ : 0 < μ) (hN : 0 < N) :
    (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ)))).trace = 0 ∧
      0 < (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ)))).det ∧
      (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ)))).det = 2 * μ ^ 2 * N ^ 2 ∧
      (∀ lam : ℂ, IsPlanarCharRoot
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 1)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 1) lam → lam.re = 0) ∧
      ¬ ∃ lam : ℝ, 0 < lam ∧ IsPlanarCharRoot
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 1)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 1) lam := by
  have htr : (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ)))).trace = 0 := by
    rw [Matrix.trace_fin_two]
    simp [jacobianYX_apply]
  have hdet :
      (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ)))).det = 2 * μ ^ 2 * N ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [jacobianYX_apply, Fin.isValue, ↓reduceIte, mul_zero, one_ne_zero, zero_sub]
    field_simp [hμ.ne']
    ring
  have hdet_pos : 0 < (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ)))).det := by
    rw [hdet]
    positivity
  have hroots :
      ∀ lam : ℂ, IsPlanarCharRoot
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 1)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 1) lam → lam.re = 0 := by
    intro lam hlam
    rw [ODE.isPlanarCharRoot_iff] at hlam
    have htr_e :
        jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 0 +
          jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 1 = 0 := by
      rwa [← Matrix.trace_fin_two]
    have hdet_e :
        jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 0 *
            jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 1 -
          jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 1 *
            jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 0 = 2 * μ ^ 2 * N ^ 2 := by
      rwa [← Matrix.det_fin_two]
    rw [htr_e, hdet_e] at hlam
    have hre : lam.re ^ 2 - lam.im ^ 2 + 2 * μ ^ 2 * N ^ 2 = 0 := by
      have h0 := congrArg Complex.re hlam
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at h0
      linarith
    have him : 2 * lam.re * lam.im = 0 := by
      have h0 := congrArg Complex.im hlam
      simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, sub_zero] at h0
      linarith
    rcases mul_eq_zero.mp him with h2re | him0
    · linarith
    · rw [him0] at hre
      have hpos : 0 < 2 * μ ^ 2 * N ^ 2 := by positivity
      nlinarith [sq_nonneg lam.re]
  have hno_pos :
      ¬ ∃ lam : ℝ, 0 < lam ∧ IsPlanarCharRoot
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 0 1)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 0)
        (jacobianYX μ (-2 * μ) 0 (-μ * N ^ 2 / (4 * (-2 * μ))) 1 1) lam := by
    rintro ⟨lam, hlam_pos, hlam_root⟩
    have hre0 := hroots (lam : ℂ) hlam_root
    simp only [Complex.ofReal_re] at hre0
    linarith
  exact ⟨htr, hdet_pos, hdet, hroots, hno_pos⟩

end JacobiansAndStability

section SecondOrderODEs

/-- Forward derivation of the second-order Liénard ODE `IsLienardODE11` (eq. `(19)`) from the
coupled system (eqs. `(9)`–`(10)`, `\label{nlqm8}`–`\label{nlqm9}`),
requiring zero extra smoothness assumptions beyond `IsCoupledNLQMSol`. -/
theorem isLienardODE11_of_isCoupledNLQMSol {μ b N : ℝ} {y x : ℝ → ℝ}
    (h : IsCoupledNLQMSol μ b N y x) : IsLienardODE11 μ b N y := by
  rw [isLienardODE11_iff]
  have hdy : deriv y = fun s ↦ μ * (N ^ 2 - y s ^ 2) + 4 * b * x s := by
    ext s; exact (h.hasDerivAt_y s).deriv
  intro t
  rw [isLienardODE11At_iff]
  have hy_t := h.hasDerivAt_y t
  have hx_t := h.hasDerivAt_x t
  refine ⟨hy_t.differentiableAt.hasDerivAt, ?_⟩
  have hsq : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * (μ * (N ^ 2 - y t ^ 2) + 4 * b * x t)) t :=
    (hy_t.fun_pow 2).congr_deriv (by ring)
  have hsub := (hasDerivAt_const t (N ^ 2)).fun_sub hsq
  have hd_rhs := (hsub.const_mul μ).fun_add (hx_t.const_mul (4 * b))
  have hdt : deriv y t = μ * (N ^ 2 - y t ^ 2) + 4 * b * x t := (h.hasDerivAt_y t).deriv
  rw [hdt, hdy]
  exact hd_rhs.congr_deriv (by ring)

/-- Forward derivation of the second-order Levinson–Smith ODE `IsLevinsonSmithODE12`
(eq. `(18)`) from the coupled system (eqs. `(9)`–`(10)`,
`\label{nlqm8}`–`\label{nlqm9}`) under `b + μ ≠ 0` and `∀ t, x t ≠ 0`. -/
theorem isLevinsonSmithODE12_of_isCoupledNLQMSol {μ b N : ℝ} {y x : ℝ → ℝ}
    (hbm : b + μ ≠ 0) (hx0 : ∀ t : ℝ, x t ≠ 0) (h : IsCoupledNLQMSol μ b N y x) :
    IsLevinsonSmithODE12 μ b N x := by
  rw [isLevinsonSmithODE12_iff]
  have hdx : deriv x = fun s ↦ -2 * (b + μ) * y s * x s := by
    ext s; exact (h.hasDerivAt_x s).deriv
  intro t
  rw [isLevinsonSmithODE12At_iff]
  have hy_t := h.hasDerivAt_y t
  have hx_t := h.hasDerivAt_x t
  refine ⟨hbm, hx0 t, hx_t.differentiableAt.hasDerivAt, ?_⟩
  have hd_rhs := (hy_t.const_mul (-2 * (b + μ))).fun_mul hx_t
  have hdt : deriv x t = -2 * (b + μ) * y t * x t := (h.hasDerivAt_x t).deriv
  rw [hdt, hdx]
  refine hd_rhs.congr_deriv ?_
  have hxt : x t ≠ 0 := hx0 t
  field_simp [hbm, hxt]
  ring

/-- Converse reconstruction from `IsLienardODE11 μ b N y` (eq. `(19)`) to
`IsCoupledNLQMSol` (eqs. `(9)`–`(10)`, `\label{nlqm8}`–`\label{nlqm9}`) when `b ≠ 0`, with
`x(t) = (deriv y t - μ * (N ^ 2 - y t ^ 2)) / (4 * b)`. -/
theorem isCoupledNLQMSol_of_isLienardODE11 {μ b N : ℝ} {y : ℝ → ℝ}
    (hb : b ≠ 0) (hy : IsLienardODE11 μ b N y) :
    IsCoupledNLQMSol μ b N y (fun t ↦ (deriv y t - μ * (N ^ 2 - y t ^ 2)) / (4 * b)) := by
  rw [isCoupledNLQMSol_iff]
  intro t
  rw [isCoupledNLQMSolAt_iff]
  have hy1 := hy.hasDerivAt t
  have hy2 := hy.hasDerivAt_deriv t
  refine ⟨?_, ?_⟩
  · refine hy1.congr_deriv ?_
    field_simp [hb]; ring
  · have hsq : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * deriv y t) t :=
      (hy1.fun_pow 2).congr_deriv (by ring)
    have hnum := hy2.fun_sub (((hasDerivAt_const t (N ^ 2)).fun_sub hsq).const_mul μ)
    exact (hnum.div_const (4 * b)).congr_deriv (by ring)

/-- Converse reconstruction from `IsLevinsonSmithODE12 μ b N x` (eq. `(18)`)
to `IsCoupledNLQMSol` (eqs. `(9)`–`(10)`, `\label{nlqm8}`–`\label{nlqm9}`), with
`y(t) = -deriv x t / (2 * (b + μ) * x t)`. -/
theorem isCoupledNLQMSol_of_isLevinsonSmithODE12 {μ b N : ℝ} {x : ℝ → ℝ}
    (hx : IsLevinsonSmithODE12 μ b N x) :
    IsCoupledNLQMSol μ b N (fun t ↦ -deriv x t / (2 * (b + μ) * x t)) x := by
  have hbm : b + μ ≠ 0 := hx.add_ne_zero
  rw [isCoupledNLQMSol_iff]
  intro t
  rw [isCoupledNLQMSolAt_iff]
  have hx0 : x t ≠ 0 := hx.x_ne_zero t
  have hx1 := hx.hasDerivAt t
  have hx2 := hx.hasDerivAt_deriv t
  refine ⟨?_, ?_⟩
  · have hden : 2 * (b + μ) * x t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hbm) hx0
    have hquot := (hx2.fun_neg).fun_div (hx1.const_mul (2 * (b + μ))) hden
    refine hquot.congr_deriv ?_
    field_simp [hbm, hx0]; ring
  · refine hx1.congr_deriv ?_
    field_simp [hbm, hx0]

end SecondOrderODEs

section Witness

/-- First component `y(t) = tanh t` of the non-degenerate hyperbolic coupled NLQM witness. -/
def coupledWitnessY (t : ℝ) : ℝ := Real.tanh t

/-- Definitional formula for `coupledWitnessY`. -/
theorem coupledWitnessY_def : coupledWitnessY = Real.tanh := by rfl

@[simp]
theorem coupledWitnessY_apply (t : ℝ) : coupledWitnessY t = Real.tanh t := by rfl

/-- Second component `x(t) = (cosh t)⁻¹ ^ 2 / 4` of the non-degenerate hyperbolic coupled NLQM
witness. -/
def coupledWitnessX (t : ℝ) : ℝ := (Real.cosh t)⁻¹ ^ 2 / 4

/-- Definitional formula for `coupledWitnessX`. -/
theorem coupledWitnessX_def :
    coupledWitnessX = fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2 / 4 := by rfl

@[simp]
theorem coupledWitnessX_apply (t : ℝ) :
    coupledWitnessX t = (Real.cosh t)⁻¹ ^ 2 / 4 := by rfl

/-- Non-degenerate hyperbolic witness at `μ = 1/2, b = 1/2, N = 1` with `0 < x t` satisfying
`IsCoupledNLQMSol`, `IsLienardODE11`, and `IsLevinsonSmithODE12` simultaneously on `ℝ`. -/
theorem coupledNLQM_witness :
    (∀ t : ℝ, 0 < coupledWitnessX t) ∧
      IsCoupledNLQMSol (1 / 2) (1 / 2) 1 coupledWitnessY coupledWitnessX ∧
      IsLienardODE11 (1 / 2) (1 / 2) 1 coupledWitnessY ∧
      IsLevinsonSmithODE12 (1 / 2) (1 / 2) 1 coupledWitnessX := by
  have hx_pos : ∀ t : ℝ, 0 < coupledWitnessX t := fun t ↦ by
    rw [coupledWitnessX_apply]
    have hc : 0 < Real.cosh t := Real.cosh_pos t
    positivity
  have hsol : IsCoupledNLQMSol (1 / 2) (1 / 2) 1 coupledWitnessY coupledWitnessX := by
    rw [isCoupledNLQMSol_iff]
    intro t
    rw [isCoupledNLQMSolAt_iff]
    constructor
    · rw [coupledWitnessY_def]
      refine (Real.hasDerivAt_tanh t).congr_deriv ?_
      rw [coupledWitnessX_apply]
      have hsq : (Real.cosh t)⁻¹ ^ 2 = 1 / Real.cosh t ^ 2 := by
        have hc0 : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
        field_simp [hc0]
      rw [hsq, ← Real.one_sub_tanh_sq t]
      ring
    · rw [coupledWitnessX_def]
      have hsq :
          HasDerivAt (fun s : ℝ ↦ (Real.cosh s)⁻¹ ^ 2)
            (2 * (Real.cosh t)⁻¹ * (-Real.tanh t * (Real.cosh t)⁻¹)) t :=
        ((Real.hasDerivAt_inv_cosh t).fun_pow 2).congr_deriv (by ring)
      refine (hsq.div_const 4).congr_deriv ?_
      dsimp only
      rw [coupledWitnessY_apply]
      ring
  exact ⟨hx_pos, hsol, isLienardODE11_of_isCoupledNLQMSol hsol,
    isLevinsonSmithODE12_of_isCoupledNLQMSol (by norm_num) (fun t ↦ (hx_pos t).ne') hsol⟩

/-- Disproof of the literal `y = 0` remark in `main.tex:142`: whenever `b ≠ 0`, setting
`y ≡ 0` in the coupled system (eqs. `(9)`–`(10)`, `\label{nlqm8}`–`\label{nlqm9}`) forces
`x` to be the constant `-μ * N ^ 2 / (4 * b)` everywhere on `ℝ`. -/
theorem coupledNLQM_y_zero_forces_const_x {μ b N : ℝ} {x : ℝ → ℝ}
    (hb : b ≠ 0) (h : IsCoupledNLQMSol μ b N (fun _ ↦ 0) x) :
    (∀ t : ℝ, x t = -μ * N ^ 2 / (4 * b)) ∧ ¬ ∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂ := by
  have hx : ∀ t : ℝ, x t = -μ * N ^ 2 / (4 * b) := by
    intro t
    have hy := (h.hasDerivAt_y t).deriv
    rw [deriv_const] at hy
    field_simp [hb]
    linarith
  exact ⟨hx, fun ⟨t₁, t₂, hne⟩ ↦ hne ((hx t₁).trans (hx t₂).symm)⟩

/-- Concrete counterexample for `main.tex:142`: no non-zero `A * sech^2(t)` profile can solve
`IsCoupledNLQMSol μ b N (fun _ ↦ 0) x` (eqs. `(9)`–`(10)`, `\label{nlqm8}`–`\label{nlqm9}`)
when `b ≠ 0`. -/
theorem literalYZero_sech_sq_not_sol {μ b N A : ℝ} (hb : b ≠ 0) (hA : A ≠ 0) :
    ¬ IsCoupledNLQMSol μ b N (fun _ ↦ 0) (fun t ↦ A * (Real.cosh t)⁻¹ ^ 2) := by
  intro hsol
  have hconst := (coupledNLQM_y_zero_forces_const_x hb hsol).2
  apply hconst
  refine ⟨0, 1, fun heq ↦ ?_⟩
  have hinv_eq : (Real.cosh 0)⁻¹ ^ 2 = (Real.cosh 1)⁻¹ ^ 2 := mul_left_cancel₀ hA heq
  rw [Real.cosh_zero, inv_one, one_pow] at hinv_eq
  have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hsq : Real.cosh 1 ^ 2 = 1 := by
    have hc0 : Real.cosh 1 ≠ 0 := hcosh_pos.ne'
    field_simp [hc0] at hinv_eq
    exact hinv_eq
  have hcosh_one : Real.cosh 1 = 1 := by nlinarith
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.cosh_eq, Real.exp_neg] at hcosh_one
  have hsq_exp : (Real.exp 1 - 1) ^ 2 = 0 := by
    field_simp [hexp_pos.ne'] at hcosh_one
    linarith
  nlinarith

/-- Corrected `μ = 0` hyperbolic family intended by `main.tex:142`: `(N * tanh(b * N * t),
(N ^ 2 / 4) * sech^2(b * N * t))` solves `IsCoupledNLQMSol 0 b N` (eqs. `(9)`–`(10)`,
`\label{nlqm8}`–`\label{nlqm9}`) for all `b, N : ℝ`. -/
theorem coupledNLQM_mu_zero_tanh_sech (b N : ℝ) :
    IsCoupledNLQMSol 0 b N
      (fun t ↦ N * Real.tanh (b * N * t))
      (fun t ↦ (N ^ 2 / 4) * (Real.cosh (b * N * t))⁻¹ ^ 2) := by
  rw [isCoupledNLQMSol_iff]
  intro t
  rw [isCoupledNLQMSolAt_iff]
  have hlin : HasDerivAt (fun s : ℝ ↦ b * N * s) (b * N) t := by
    simpa using (hasDerivAt_id t).const_mul (b * N)
  constructor
  · have hy := ((Real.hasDerivAt_tanh (b * N * t)).comp t hlin).const_mul N
    refine hy.congr_deriv ?_
    have h1 : 1 / Real.cosh (b * N * t) ^ 2 = (Real.cosh (b * N * t))⁻¹ ^ 2 := by
      rw [one_div, inv_pow]
    rw [h1]; ring
  · have hinv := (Real.hasDerivAt_inv_cosh (b * N * t)).comp t hlin
    have hx := ((hinv.pow 2).const_mul (N ^ 2 / 4))
    refine hx.congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.pow_apply]
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    push_cast
    ring

/-- Exact `b = 0` hyperbolic family noted in `main.tex:142`: `(N * tanh(μ * N * t),
C * sech^2(μ * N * t))` solves `IsCoupledNLQMSol μ 0 N` (eqs. `(9)`–`(10)`,
`\label{nlqm8}`–`\label{nlqm9}`) for all `μ, N, C : ℝ`. -/
theorem coupledNLQM_b_zero_tanh_sech (μ N C : ℝ) :
    IsCoupledNLQMSol μ 0 N
      (fun t ↦ N * Real.tanh (μ * N * t))
      (fun t ↦ C * (Real.cosh (μ * N * t))⁻¹ ^ 2) := by
  rw [isCoupledNLQMSol_iff]
  intro t
  rw [isCoupledNLQMSolAt_iff]
  have hlin : HasDerivAt (fun s : ℝ ↦ μ * N * s) (μ * N) t := by
    simpa using (hasDerivAt_id t).const_mul (μ * N)
  constructor
  · have hy := ((Real.hasDerivAt_tanh (μ * N * t)).comp t hlin).const_mul N
    refine hy.congr_deriv ?_
    rw [← Real.one_sub_tanh_sq (μ * N * t)]
    ring
  · have hinv := (Real.hasDerivAt_inv_cosh (μ * N * t)).comp t hlin
    have hx := (hinv.pow 2).const_mul C
    refine hx.congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.pow_apply]
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    push_cast
    ring

end Witness

end Papers.arxiv_2602_04747

end
