module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Usman Ali, Torsten Meier, Sina
   Ober-Blöbaum, "Cayley Commutator-free Methods for Krotov-Type Algorithms in Quantum Optimal
   Control", arXiv:2603.11697, https://arxiv.org/abs/2603.11697. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2603_11697.CayleyLieGroup
public import Papers.arxiv_2603_11697.KrotovOptimalControl

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Commutator-Free Cayley (CaylPol) Integrator and Gross–Pitaevskii Equation

This module formalizes Section 3.2 (`\label{sec:CFC-nonlinear}`, eqs. (12)–(15), Algorithm 2
`\label{alg:CaylPol}`) and Section 4.3 (`\label{sec:nonlinear-example}`, Example 2, eq. (13)) of
Boris Wembe, Usman Ali, Torsten Meier, and Sina Ober-Blöbaum, *Cayley Commutator-free Methods for
Krotov-Type Algorithms in Quantum Optimal Control* (`arXiv:2603.11697`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Entrywise matrix and vector Lagrange interpolation**:
  Lagrange basis weights at real quadrature/grid nodes (`lagrangeWeight`), entrywise matrix
  interpolating polynomials (`matrixLagrangePoly`, `matrixLagrangeEval`), vector interpolating
  polynomials on `EuclideanSpace ℂ n` (`vecLagrangePoly`, `vecLagrangeEval`), exact nodal
  reproduction (`matrixLagrangeEval_at_node`, `vecLagrangeEval_at_node`), quadratic Lie algebra
  closure (`isInQuadraticLieAlgebra_matrixLagrangeEval`), skew-Hermitian closure
  (`isSkewHermitian_matrixLagrangeEval`), and Lebesgue norm bounds (`norm_vecLagrangeEval_le`).
- **One-step nonlinear CaylPol propagator and `k`-step startup algorithm**
  (`\label{sec:CFC-nonlinear}`, eqs. (14)–(15), Algorithm 2 `\label{alg:CaylPol}`):
  nonlinear stage operators (`caylPolStageOp1`, `caylPolStageOp2`, `caylPolStageOp3`), the
  3-stage Cayley composition (`caylPolPropagator`, `caylPolFreeStep`), quadratic Lie group
  invariance (`caylPolFreeStep_mem_quadraticLieGroup`), unitarity
  (`caylPolFreeStep_mem_unitaryGroup`), sliding-window `k`-step startup iteration
  (`caylPolWindow`, `caylPolRun`), and inductive preservation of quadratic Lie group and
  unitary group membership across all steps (`caylPolRun_mem_quadraticLieGroup`,
  `caylPolRun_mem_unitaryGroup`).
- **Discrete Gross–Pitaevskii equation (GPE) and exact discrete norm conservation**
  (`\label{sec:nonlinear-example}`, Example 2, eq. (13)):
  the trapping potential `V(x) = x⁴ - 10 x²`, control potential `W(x) = 5 x²`, driving field
  `u(t) = u_c sin(t)`, state-dependent Gross–Pitaevskii Hamiltonian `gpeHamiltonian`,
  skew-Hermiticity of `(-i) • gpeHamiltonian` (`isSkewHermitian_neg_I_smul_gpeHamiltonian`),
  vector CaylPol propagation (`gpeCaylPolStep`, `gpeCaylPolTrajectory`), and unconditional
  discrete probability norm conservation (`norm_gpeCaylPolStep_eq`,
  `norm_gpeCaylPolTrajectory_eq`).

## Main declarations

- `lagrangeWeight`, `matrixLagrangePoly`, `matrixLagrangeEval`, `matrixLagrangeEval_at_node`,
  `isInQuadraticLieAlgebra_matrixLagrangeEval`, `isSkewHermitian_matrixLagrangeEval`:
  entrywise matrix Lagrange interpolation and Lie-algebra / skew-Hermitian invariance.
- `vecLagrangePoly`, `vecLagrangeEval`, `vecLagrangeEval_at_node`, `norm_vecLagrangeEval_le`:
  vector Lagrange interpolation on `EuclideanSpace ℂ n` and norm bounds.
- `caylPolStageOp1`, `caylPolStageOp2`, `caylPolStageOp3`, `caylPolPropagator`,
  `caylPolFreeStep`, `caylPolFreeStep_mem_quadraticLieGroup`, `caylPolFreeStep_mem_unitaryGroup`:
  one-step CaylPol update and structure preservation.
- `slidingWindowUpdate`, `caylPolWindow`, `caylPolRun`, `caylPolRun_mem_quadraticLieGroup`,
  `caylPolRun_mem_unitaryGroup`: Algorithm 2 with `k`-step startup.
- `gpeTrapPotential`, `gpeControlPotential`, `gpeControlField`, `gpeHamiltonian`,
  `isHermitian_gpeHamiltonian`, `isSkewHermitian_neg_I_smul_gpeHamiltonian`,
  `gpeCaylPolStep`, `gpeCaylPolTrajectory`, `norm_gpeCaylPolStep_eq`,
  `norm_gpeCaylPolTrajectory_eq`: Gross–Pitaevskii Hamiltonian and discrete norm conservation.
-/

@[expose] public section

open Complex Matrix
open scoped BigOperators

namespace Papers.arxiv_2603_11697

/-! ### Section 3.2 (Part I): Entrywise Matrix and Vector Lagrange Interpolation -/

section LagrangeInterpolation

section RealWeights

variable {k : ℕ}

/-- Real Lagrange basis weight `L_r(t) = ∏_{s ≠ r} (t - t_s) / (t_r - t_s)` evaluated at a real
time `t : ℝ` for time nodes `times : Fin k → ℝ`. -/
noncomputable def lagrangeWeight (times : Fin k → ℝ) (r : Fin k) (t : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ times r).eval t

/-- Definitional unfolding of `lagrangeWeight`. -/
lemma lagrangeWeight_def (times : Fin k → ℝ) (r : Fin k) (t : ℝ) :
    lagrangeWeight times r t = (Lagrange.basis Finset.univ times r).eval t :=
  rfl

/-- Product formula for the real Lagrange basis weight `lagrangeWeight`. -/
theorem lagrangeWeight_eq_prod (times : Fin k → ℝ) (r : Fin k) (t : ℝ) :
    lagrangeWeight times r t =
      ∏ s ∈ Finset.univ.erase r, ((times r - times s)⁻¹ * (t - times s)) := by
  rw [lagrangeWeight_def, Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp [Lagrange.basisDivisor]

/-- Kronecker-delta property at nodes: `lagrangeWeight times r (times r) = 1` when `times` is
injective. -/
theorem lagrangeWeight_self {times : Fin k → ℝ} (htimes : Function.Injective times) (r : Fin k) :
    lagrangeWeight times r (times r) = 1 :=
  Lagrange.eval_basis_self htimes.injOn (Finset.mem_univ r)

/-- Off-diagonal vanishing at nodes: `lagrangeWeight times r (times s) = 0` for `r ≠ s`. -/
theorem lagrangeWeight_of_ne (times : Fin k → ℝ) {r s : Fin k} (hrs : r ≠ s) :
    lagrangeWeight times r (times s) = 0 :=
  Lagrange.eval_basis_of_ne hrs (Finset.mem_univ s)

/-- Partition of unity for Lagrange weights when `1 ≤ k` and `times` is injective. -/
theorem sum_lagrangeWeight (hk : 1 ≤ k) {times : Fin k → ℝ}
    (htimes : Function.Injective times) (t : ℝ) :
    ∑ r : Fin k, lagrangeWeight times r t = 1 := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le zero_lt_one hk⟩, Finset.mem_univ _⟩
  have hsum := congrArg (Polynomial.eval t) (Lagrange.sum_basis htimes.injOn hne)
  rw [Polynomial.eval_one] at hsum
  change (Polynomial.evalRingHom t) (∑ j : Fin k, Lagrange.basis Finset.univ times j) = 1 at hsum
  rw [map_sum] at hsum
  exact hsum

private lemma complex_lagrange_eval_eq_sum {k : ℕ} (times : Fin k → ℝ) (vals : Fin k → ℂ)
    (t : ℝ) :
    (Lagrange.interpolate Finset.univ (fun r ↦ (times r : ℂ)) vals).eval (t : ℂ) =
      ∑ r : Fin k, (lagrangeWeight times r t : ℂ) * vals r := by
  rw [Lagrange.interpolate_eq_sum]
  change (Polynomial.evalRingHom (t : ℂ)) (∑ r : Fin k, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, lagrangeWeight_eq_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  ring

end RealWeights

section MatrixLagrange

variable {k : ℕ} {n : Type*}

/-- Entrywise complex Lagrange interpolating polynomial `p_{k-1}(t)_{i,j}` through nodal matrices
`states : Fin k → Matrix n n ℂ` at real time nodes `times : Fin k → ℝ`. -/
noncomputable def matrixLagrangePoly (times : Fin k → ℝ)
    (states : Fin k → Matrix n n ℂ) (i j : n) : Polynomial ℂ :=
  Lagrange.interpolate Finset.univ (fun r ↦ (times r : ℂ)) (fun r ↦ states r i j)

/-- Evaluation `p_{k-1}(t) ∈ Mat_{n×n}(ℂ)` of the entrywise matrix Lagrange interpolating
polynomial at a real time `t : ℝ`. -/
noncomputable def matrixLagrangeEval (times : Fin k → ℝ)
    (states : Fin k → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (matrixLagrangePoly times states i j).eval (t : ℂ)

/-- Entrywise evaluation of `matrixLagrangeEval`. -/
@[simp, grind =]
lemma matrixLagrangeEval_apply (times : Fin k → ℝ)
    (states : Fin k → Matrix n n ℂ) (t : ℝ) (i j : n) :
    matrixLagrangeEval times states t i j = (matrixLagrangePoly times states i j).eval (t : ℂ) :=
  rfl

/-- Real-weighted linear combination representation:
`matrixLagrangeEval times states t = ∑ r, (lagrangeWeight times r t : ℂ) • states r`. -/
theorem matrixLagrangeEval_eq_sum (times : Fin k → ℝ)
    (states : Fin k → Matrix n n ℂ) (t : ℝ) :
    matrixLagrangeEval times states t =
      ∑ r : Fin k, (lagrangeWeight times r t : ℂ) • states r := by
  ext i j
  rw [matrixLagrangeEval_apply, matrixLagrangePoly, complex_lagrange_eval_eq_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

/-- **Nodal exactness of matrix Lagrange interpolation**:
when `times` is injective, `p_{k-1}(t_r) = Y_r` for every `r : Fin k`. -/
theorem matrixLagrangeEval_at_node {times : Fin k → ℝ} (htimes : Function.Injective times)
    (states : Fin k → Matrix n n ℂ) (r : Fin k) :
    matrixLagrangeEval times states (times r) = states r := by
  ext i j
  rw [matrixLagrangeEval_apply, matrixLagrangePoly]
  exact Lagrange.eval_interpolate_at_node (fun s ↦ states s i j)
    (Complex.ofReal_injective.comp htimes).injOn (Finset.mem_univ r)

private lemma isInQuadraticLieAlgebra_finset_sum [Fintype n] {ι : Type*} (s : Finset ι)
    {J : Matrix n n ℂ} {f : ι → Matrix n n ℂ} (hf : ∀ r ∈ s, IsInQuadraticLieAlgebra J (f r)) :
    IsInQuadraticLieAlgebra J (∑ r ∈ s, f r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isInQuadraticLieAlgebra_zero J
  | insert r s hr ih =>
    rw [Finset.sum_insert hr]
    exact (hf r (Finset.mem_insert_self r s)).add
      (ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq))

private lemma isSkewHermitian_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → Matrix n n ℂ} (hf : ∀ r ∈ s, IsSkewHermitian (f r)) :
    IsSkewHermitian (∑ r ∈ s, f r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isSkewHermitian_zero
  | insert r s hr ih =>
    rw [Finset.sum_insert hr]
    exact (hf r (Finset.mem_insert_self r s)).add
      (ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq))

/-- **Quadratic Lie algebra closure of matrix Lagrange interpolation**: because real time nodes
and real evaluation points yield real Lagrange weights `lagrangeWeight times r t ∈ ℝ`, if every
nodal state lies in `𝔤(J)`, then `matrixLagrangeEval times states t ∈ 𝔤(J)` for every `t : ℝ`. -/
theorem isInQuadraticLieAlgebra_matrixLagrangeEval [Fintype n] {J : Matrix n n ℂ}
    (times : Fin k → ℝ) {states : Fin k → Matrix n n ℂ}
    (hstates : ∀ r : Fin k, IsInQuadraticLieAlgebra J (states r)) (t : ℝ) :
    IsInQuadraticLieAlgebra J (matrixLagrangeEval times states t) := by
  rw [matrixLagrangeEval_eq_sum]
  exact isInQuadraticLieAlgebra_finset_sum Finset.univ fun r _ ↦
    (hstates r).smul_real (lagrangeWeight times r t)

/-- **Skew-Hermitian closure of matrix Lagrange interpolation**: if every nodal matrix is
skew-Hermitian, then `matrixLagrangeEval times states t` is skew-Hermitian for every `t : ℝ`. -/
theorem isSkewHermitian_matrixLagrangeEval (times : Fin k → ℝ)
    {states : Fin k → Matrix n n ℂ}
    (hstates : ∀ r : Fin k, IsSkewHermitian (states r)) (t : ℝ) :
    IsSkewHermitian (matrixLagrangeEval times states t) := by
  rw [matrixLagrangeEval_eq_sum]
  exact isSkewHermitian_finset_sum Finset.univ fun r _ ↦
    (hstates r).smul_real (lagrangeWeight times r t)

end MatrixLagrange

section VectorLagrange

variable {k : ℕ} {n : Type*}

/-- Componentwise complex Lagrange interpolating polynomial through nodal state vectors
`states : Fin k → EuclideanSpace ℂ n` at real time nodes `times : Fin k → ℝ`. -/
noncomputable def vecLagrangePoly (times : Fin k → ℝ)
    (states : Fin k → EuclideanSpace ℂ n) (i : n) : Polynomial ℂ :=
  Lagrange.interpolate Finset.univ (fun r ↦ (times r : ℂ)) (fun r ↦ states r i)

/-- Evaluation `p_{k-1}(t) ∈ EuclideanSpace ℂ n` of the vector Lagrange interpolating polynomial
at a real time `t : ℝ`. -/
noncomputable def vecLagrangeEval (times : Fin k → ℝ)
    (states : Fin k → EuclideanSpace ℂ n) (t : ℝ) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ (vecLagrangePoly times states i).eval (t : ℂ)

/-- Coordinate evaluation of `vecLagrangeEval`. -/
@[simp, grind =]
lemma vecLagrangeEval_apply (times : Fin k → ℝ)
    (states : Fin k → EuclideanSpace ℂ n) (t : ℝ) (i : n) :
    vecLagrangeEval times states t i = (vecLagrangePoly times states i).eval (t : ℂ) :=
  rfl

/-- Real-weighted linear combination representation:
`vecLagrangeEval times states t = ∑ r, (lagrangeWeight times r t : ℂ) • states r`. -/
theorem vecLagrangeEval_eq_sum (times : Fin k → ℝ)
    (states : Fin k → EuclideanSpace ℂ n) (t : ℝ) :
    vecLagrangeEval times states t =
      ∑ r : Fin k, (lagrangeWeight times r t : ℂ) • states r := by
  ext i
  rw [vecLagrangeEval_apply, vecLagrangePoly, complex_lagrange_eval_eq_sum]
  simp

/-- **Nodal exactness of vector Lagrange interpolation**: when `times` is injective,
`vecLagrangeEval times states (times r) = states r` for every `r : Fin k`. -/
theorem vecLagrangeEval_at_node {times : Fin k → ℝ} (htimes : Function.Injective times)
    (states : Fin k → EuclideanSpace ℂ n) (r : Fin k) :
    vecLagrangeEval times states (times r) = states r := by
  ext i
  rw [vecLagrangeEval_apply, vecLagrangePoly]
  exact Lagrange.eval_interpolate_at_node (fun s ↦ states s i)
    (Complex.ofReal_injective.comp htimes).injOn (Finset.mem_univ r)

/-- Triangle-inequality norm bound for vector Lagrange interpolation at time `t`. -/
theorem norm_vecLagrangeEval_le [Fintype n] (times : Fin k → ℝ)
    (states : Fin k → EuclideanSpace ℂ n) (t : ℝ) :
    ‖vecLagrangeEval times states t‖ ≤
      ∑ r : Fin k, |lagrangeWeight times r t| * ‖states r‖ := by
  rw [vecLagrangeEval_eq_sum]
  calc ‖∑ r : Fin k, (lagrangeWeight times r t : ℂ) • states r‖
      ≤ ∑ r : Fin k, ‖(lagrangeWeight times r t : ℂ) • states r‖ := norm_sum_le _ _
    _ = ∑ r : Fin k, |lagrangeWeight times r t| * ‖states r‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Lebesgue-constant uniform norm bound for vector Lagrange interpolation: if `‖states r‖ ≤ M`
for all `r : Fin k`, then
`‖vecLagrangeEval times states t‖ ≤ (∑ r, |lagrangeWeight times r t|) * M`. -/
theorem norm_vecLagrangeEval_le_lebesgue [Fintype n] (times : Fin k → ℝ)
    (states : Fin k → EuclideanSpace ℂ n) {M : ℝ}
    (hstates : ∀ r : Fin k, ‖states r‖ ≤ M) (t : ℝ) :
    ‖vecLagrangeEval times states t‖ ≤
      (∑ r : Fin k, |lagrangeWeight times r t|) * M := by
  calc ‖vecLagrangeEval times states t‖
      ≤ ∑ r : Fin k, |lagrangeWeight times r t| * ‖states r‖ :=
        norm_vecLagrangeEval_le times states t
    _ ≤ ∑ r : Fin k, |lagrangeWeight times r t| * M := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hstates r) (abs_nonneg _)
    _ = (∑ r : Fin k, |lagrangeWeight times r t|) * M := by
        rw [Finset.sum_mul]

end VectorLagrange

end LagrangeInterpolation

/-! ### Section 3.2 (Part II): CaylPol One-Step Update and `k`-Step Startup Algorithm
(`\label{sec:CFC-nonlinear}`, eqs. (14)–(15), Algorithm 2 `\label{alg:CaylPol}`) -/

section CaylPolMatrixIntegrator

section OneStep

variable {n : Type*}

/-- First nonlinear CaylPol stage operator
`h (α₁₁ A(t + h c₁, P₁) + α₁₂ A(t + h c₂, P₂))` (`\label{sec:CFC-nonlinear}`, eqs. (14)–(15)). -/
noncomputable def caylPolStageOp1 (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (P₁ P₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((h * cfcAlpha11 : ℝ) : ℂ) • A (t + h * cfcNode1) P₁ +
    ((h * cfcAlpha12 : ℝ) : ℂ) • A (t + h * cfcNode2) P₂

/-- Second nonlinear CaylPol stage operator
`h α₂₁ A(t + h c₁, P₁)` (`\label{sec:CFC-nonlinear}`, eqs. (14)–(15), since `α₂₂ = 0`). -/
noncomputable def caylPolStageOp2 (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (P₁ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((h * cfcAlpha21 : ℝ) : ℂ) • A (t + h * cfcNode1) P₁

/-- Third nonlinear CaylPol stage operator
`h (α₃₁ A(t + h c₁, P₁) + α₃₂ A(t + h c₂, P₂))` (`\label{sec:CFC-nonlinear}`, eqs. (14)–(15)). -/
noncomputable def caylPolStageOp3 (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (P₁ P₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((h * cfcAlpha31 : ℝ) : ℂ) • A (t + h * cfcNode1) P₁ +
    ((h * cfcAlpha32 : ℝ) : ℂ) • A (t + h * cfcNode2) P₂

/-- The three CaylPol stage operators remain in the quadratic Lie algebra `𝔤(J)` whenever the
stage evaluations `A(t + h c₁, P₁)` and `A(t + h c₂, P₂)` lie in `𝔤(J)`. -/
theorem caylPolStageOps_mem_quadraticLieAlgebra [Fintype n] {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ} {t h : ℝ} {P₁ P₂ : Matrix n n ℂ}
    (hA₁ : IsInQuadraticLieAlgebra J (A (t + h * cfcNode1) P₁))
    (hA₂ : IsInQuadraticLieAlgebra J (A (t + h * cfcNode2) P₂)) :
    IsInQuadraticLieAlgebra J (caylPolStageOp1 A t h P₁ P₂) ∧
      IsInQuadraticLieAlgebra J (caylPolStageOp2 A t h P₁) ∧
      IsInQuadraticLieAlgebra J (caylPolStageOp3 A t h P₁ P₂) :=
  ⟨(hA₁.smul_real _).add (hA₂.smul_real _),
    hA₁.smul_real _,
    (hA₁.smul_real _).add (hA₂.smul_real _)⟩

variable [Fintype n] [DecidableEq n]

/-- Three-stage CaylPol propagator matrix
`Cay(Ω₁) Cay(Ω₂) Cay(Ω₃)` (`\label{sec:CFC-nonlinear}`, eq. (14)). -/
noncomputable def caylPolPropagator (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (P₁ P₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyNeg (caylPolStageOp1 A t h P₁ P₂) *
    cayleyNeg (caylPolStageOp2 A t h P₁) *
    cayleyNeg (caylPolStageOp3 A t h P₁ P₂)

/-- Definitional unfolding of `caylPolPropagator`. -/
lemma caylPolPropagator_def (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (P₁ P₂ : Matrix n n ℂ) :
    caylPolPropagator A t h P₁ P₂ =
      cayleyNeg (caylPolStageOp1 A t h P₁ P₂) *
        cayleyNeg (caylPolStageOp2 A t h P₁) *
        cayleyNeg (caylPolStageOp3 A t h P₁ P₂) :=
  rfl

/-- One-step nonlinear **CaylPol update** (`\label{sec:CFC-nonlinear}`, eq. (14),
`CayleyFreeStep` in Algorithm 2 `\label{alg:CaylPol}`):
`Y_next = Cay(Ω₁) Cay(Ω₂) Cay(Ω₃) Y`. -/
noncomputable def caylPolFreeStep (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (Y P₁ P₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyNeg (caylPolStageOp1 A t h P₁ P₂) *
    cayleyNeg (caylPolStageOp2 A t h P₁) *
    cayleyNeg (caylPolStageOp3 A t h P₁ P₂) * Y

/-- Factorization `caylPolFreeStep A t h Y P₁ P₂ = caylPolPropagator A t h P₁ P₂ * Y`. -/
theorem caylPolFreeStep_eq_propagator_mul (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t h : ℝ) (Y P₁ P₂ : Matrix n n ℂ) :
    caylPolFreeStep A t h Y P₁ P₂ = caylPolPropagator A t h P₁ P₂ * Y :=
  rfl

/-- **Quadratic Lie group invariance of the CaylPol propagator** (`\label{sec:CFC-nonlinear}`,
eqs. (12), (14)): if `A(t + h c₁, P₁) ∈ 𝔤(J)`, `A(t + h c₂, P₂) ∈ 𝔤(J)`, and the three Cayley
denominators are invertible, then `caylPolPropagator A t h P₁ P₂ ∈ quadraticLieGroup J`. -/
theorem caylPolPropagator_mem_quadraticLieGroup {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ} {t h : ℝ} {P₁ P₂ : Matrix n n ℂ}
    (hA₁ : IsInQuadraticLieAlgebra J (A (t + h * cfcNode1) P₁))
    (hA₂ : IsInQuadraticLieAlgebra J (A (t + h * cfcNode2) P₂))
    (hUnit₁ : IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp1 A t h P₁ P₂).det)
    (hUnit₂ : IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp2 A t h P₁).det)
    (hUnit₃ : IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp3 A t h P₁ P₂).det) :
    caylPolPropagator A t h P₁ P₂ ∈ quadraticLieGroup J := by
  obtain ⟨hΩ₁, hΩ₂, hΩ₃⟩ := caylPolStageOps_mem_quadraticLieAlgebra hA₁ hA₂
  rw [caylPolPropagator_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (cayleyNeg_mem_quadraticLieGroup hΩ₁ hUnit₁)
      (cayleyNeg_mem_quadraticLieGroup hΩ₂ hUnit₂))
    (cayleyNeg_mem_quadraticLieGroup hΩ₃ hUnit₃)

/-- **Quadratic Lie group invariance of the one-step CaylPol update** (`\label{sec:CFC-nonlinear}`,
eq. (14)): if `Y ∈ quadraticLieGroup J` and the stage generators lie in `𝔤(J)` with invertible
Cayley denominators, then `caylPolFreeStep A t h Y P₁ P₂ ∈ quadraticLieGroup J`. -/
theorem caylPolFreeStep_mem_quadraticLieGroup {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ} {t h : ℝ} {Y P₁ P₂ : Matrix n n ℂ}
    (hY : Y ∈ quadraticLieGroup J)
    (hA₁ : IsInQuadraticLieAlgebra J (A (t + h * cfcNode1) P₁))
    (hA₂ : IsInQuadraticLieAlgebra J (A (t + h * cfcNode2) P₂))
    (hUnit₁ : IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp1 A t h P₁ P₂).det)
    (hUnit₂ : IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp2 A t h P₁).det)
    (hUnit₃ : IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp3 A t h P₁ P₂).det) :
    caylPolFreeStep A t h Y P₁ P₂ ∈ quadraticLieGroup J := by
  rw [caylPolFreeStep_eq_propagator_mul]
  exact Submonoid.mul_mem _
    (caylPolPropagator_mem_quadraticLieGroup hA₁ hA₂ hUnit₁ hUnit₂ hUnit₃) hY

/-- **Unitarity of the CaylPol propagator**: whenever the two
stage generators `A(t + h c₁, P₁)` and `A(t + h c₂, P₂)` are skew-Hermitian,
`caylPolPropagator A t h P₁ P₂ ∈ Matrix.unitaryGroup n ℂ` unconditionally. -/
theorem caylPolPropagator_mem_unitaryGroup
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ} {t h : ℝ} {P₁ P₂ : Matrix n n ℂ}
    (hA₁ : IsSkewHermitian (A (t + h * cfcNode1) P₁))
    (hA₂ : IsSkewHermitian (A (t + h * cfcNode2) P₂)) :
    caylPolPropagator A t h P₁ P₂ ∈ Matrix.unitaryGroup n ℂ := by
  have hΩ₁ : IsSkewHermitian (caylPolStageOp1 A t h P₁ P₂) :=
    (hA₁.smul_real _).add (hA₂.smul_real _)
  have hΩ₂ : IsSkewHermitian (caylPolStageOp2 A t h P₁) :=
    hA₁.smul_real _
  have hΩ₃ : IsSkewHermitian (caylPolStageOp3 A t h P₁ P₂) :=
    (hA₁.smul_real _).add (hA₂.smul_real _)
  rw [caylPolPropagator_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hΩ₁.cayleyNeg_mem_unitaryGroup hΩ₂.cayleyNeg_mem_unitaryGroup)
    hΩ₃.cayleyNeg_mem_unitaryGroup

/-- **Unitarity of the one-step CaylPol matrix update**: if `Y ∈ Matrix.unitaryGroup n ℂ` and the
stage generators are skew-Hermitian, then
`caylPolFreeStep A t h Y P₁ P₂ ∈ Matrix.unitaryGroup n ℂ`. -/
theorem caylPolFreeStep_mem_unitaryGroup
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ} {t h : ℝ} {Y P₁ P₂ : Matrix n n ℂ}
    (hY : Y ∈ Matrix.unitaryGroup n ℂ)
    (hA₁ : IsSkewHermitian (A (t + h * cfcNode1) P₁))
    (hA₂ : IsSkewHermitian (A (t + h * cfcNode2) P₂)) :
    caylPolFreeStep A t h Y P₁ P₂ ∈ Matrix.unitaryGroup n ℂ := by
  rw [caylPolFreeStep_eq_propagator_mul]
  exact Submonoid.mul_mem _ (caylPolPropagator_mem_unitaryGroup hA₁ hA₂) hY

/-- **Euclidean norm preservation of the CaylPol propagator acting on state vectors**:
`‖Matrix.toEuclideanLin (caylPolPropagator A t h P₁ P₂) ψ‖ = ‖ψ‖`. -/
theorem norm_caylPolFreeStep_vec
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ} {t h : ℝ} {P₁ P₂ : Matrix n n ℂ}
    (hA₁ : IsSkewHermitian (A (t + h * cfcNode1) P₁))
    (hA₂ : IsSkewHermitian (A (t + h * cfcNode2) P₂))
    (ψ : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin (caylPolPropagator A t h P₁ P₂) ψ‖ = ‖ψ‖ :=
  norm_toEuclideanLin_eq_of_mem_unitaryGroup (caylPolPropagator_mem_unitaryGroup hA₁ hA₂) ψ

end OneStep

section SlidingWindowAndAlgorithm2

/-- Shift a `k`-element sliding window `[w₀, w₁, ..., w_{k-1}]` by dropping the oldest entry `w₀`
and appending `x` at the end (`\label{alg:CaylPol}`, line 9). -/
def slidingWindowUpdate {k : ℕ} {α : Type*} (w : Fin k → α) (x : α) : Fin k → α :=
  fun r ↦ if hr : (r : ℕ) + 1 < k then w ⟨(r : ℕ) + 1, hr⟩ else x

/-- When `1 ≤ k`, the last entry of `slidingWindowUpdate w x` is `x`. -/
@[simp]
lemma slidingWindowUpdate_last {k : ℕ} (hk : 1 ≤ k) {α : Type*} (w : Fin k → α) (x : α) :
    slidingWindowUpdate w x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = x := by
  dsimp [slidingWindowUpdate]
  split_ifs with h
  · omega
  · rfl

/-- Sliding-window state `(times, states)` after `m` post-startup steps of the **`k`-step startup
CaylPol algorithm** (`\label{alg:CaylPol}`, Algorithm 2) starting from `k ≥ 2` startup matrices
`startup : Fin k → Matrix n n ℂ` at times `t₀ + r * h` (`r = 0, ..., k - 1`). -/
noncomputable def caylPolWindow {k : ℕ} (hk : 2 ≤ k) {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t₀ h : ℝ) (startup : Fin k → Matrix n n ℂ) :
    ℕ → (Fin k → ℝ) × (Fin k → Matrix n n ℂ)
  | 0 => (fun r : Fin k ↦ t₀ + (r : ℝ) * h, startup)
  | m + 1 =>
    let prev := caylPolWindow hk A t₀ h startup m
    let idxLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩
    let tStar := prev.1 idxLast
    let Y := prev.2 idxLast
    let P₁ := matrixLagrangeEval prev.1 prev.2 (tStar + h * cfcNode1)
    let P₂ := matrixLagrangeEval prev.1 prev.2 (tStar + h * cfcNode2)
    let YNext := caylPolFreeStep A tStar h Y P₁ P₂
    (slidingWindowUpdate prev.1 (tStar + h), slidingWindowUpdate prev.2 YNext)

/-- Full approximation sequence `{Y_i}_{i ≥ 0}` generated by the **`k`-step startup CaylPol
integrator** (`\label{alg:CaylPol}`, Algorithm 2): returns `startup[i]` for `0 ≤ i < k` and the
propagated state `Y_i` for `i ≥ k`. -/
noncomputable def caylPolRun {k : ℕ} (hk : 2 ≤ k) {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ → Matrix n n ℂ)
    (t₀ h : ℝ) (startup : Fin k → Matrix n n ℂ) (i : ℕ) : Matrix n n ℂ :=
  if hi : i < k then
    startup ⟨i, hi⟩
  else
    let idxLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩
    (caylPolWindow hk A t₀ h startup (i - (k - 1))).2 idxLast

/-- At `i = k - 1`, `caylPolRun` matches the last startup state. -/
theorem caylPolRun_sub_one {k : ℕ} (hk : 2 ≤ k) {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ → Matrix n n ℂ) (t₀ h : ℝ) (startup : Fin k → Matrix n n ℂ) :
    caylPolRun hk A t₀ h startup (k - 1) =
      startup ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩ := by
  have hlt : k - 1 < k := Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one
  simp [caylPolRun, hlt]

/-- Explicit time grid formula for the `m`-th CaylPol sliding window:
`(caylPolWindow hk A t₀ h startup m).1 r = t₀ + ((m + r : ℕ) : ℝ) * h`. -/
theorem caylPolWindow_times {k : ℕ} (hk : 2 ≤ k) {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ → Matrix n n ℂ) (t₀ h : ℝ) (startup : Fin k → Matrix n n ℂ)
    (m : ℕ) (r : Fin k) :
    (caylPolWindow hk A t₀ h startup m).1 r = t₀ + ((m + (r : ℕ) : ℕ) : ℝ) * h := by
  induction m generalizing r with
  | zero => simp [caylPolWindow]
  | succ m ih =>
    simp only [caylPolWindow, slidingWindowUpdate]
    split_ifs with hr
    · rw [ih ⟨(r : ℕ) + 1, hr⟩]
      have hidx : m + ((r : ℕ) + 1) = m + 1 + (r : ℕ) := by omega
      rw [hidx]
    · rw [ih ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩]
      have hidx : m + (k - 1) + 1 = m + 1 + (r : ℕ) := by omega
      push_cast [← hidx]
      ring

/-- For nonzero step size `h ≠ 0`, the time nodes in every CaylPol sliding window are pairwise
distinct (`Function.Injective`). -/
theorem caylPolWindow_times_injective {k : ℕ} (hk : 2 ≤ k) {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℂ → Matrix n n ℂ) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (startup : Fin k → Matrix n n ℂ) (m : ℕ) :
    Function.Injective (caylPolWindow hk A t₀ h startup m).1 := by
  intro r₁ r₂ heq
  rw [caylPolWindow_times, caylPolWindow_times] at heq
  have h1 : (((m + (r₁ : ℕ) : ℕ) : ℝ)) = ((m + (r₂ : ℕ) : ℕ) : ℝ) :=
    mul_right_cancel₀ hh (add_left_cancel heq)
  have h2 : m + (r₁ : ℕ) = m + (r₂ : ℕ) := Nat.cast_injective h1
  exact Fin.ext (Nat.add_left_cancel h2)

/-- **Inductive quadratic Lie group invariance of the CaylPol sliding window**
(`\label{alg:CaylPol}`, Algorithm 2): if the `k` startup matrices lie in `quadraticLieGroup J`,
`A` takes values in `𝔤(J)`, and every step's Cayley denominators are invertible, then every matrix
in `(caylPolWindow hk A t₀ h startup m).2` belongs to `quadraticLieGroup J`. -/
theorem caylPolWindow_mem_quadraticLieGroup {k : ℕ} (hk : 2 ≤ k)
    {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ}
    (hA : ∀ t P, IsInQuadraticLieAlgebra J (A t P))
    (t₀ h : ℝ) {startup : Fin k → Matrix n n ℂ}
    (hstart : ∀ r : Fin k, startup r ∈ quadraticLieGroup J)
    (hUnits : ∀ m : ℕ,
      let prev := caylPolWindow hk A t₀ h startup m
      let idxLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩
      let tStar := prev.1 idxLast
      let P₁ := matrixLagrangeEval prev.1 prev.2 (tStar + h * cfcNode1)
      let P₂ := matrixLagrangeEval prev.1 prev.2 (tStar + h * cfcNode2)
      IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp1 A tStar h P₁ P₂).det ∧
        IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp2 A tStar h P₁).det ∧
        IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp3 A tStar h P₁ P₂).det)
    (m : ℕ) (r : Fin k) :
    (caylPolWindow hk A t₀ h startup m).2 r ∈ quadraticLieGroup J := by
  induction m generalizing r with
  | zero => exact hstart r
  | succ m ih =>
    obtain ⟨hU₁, hU₂, hU₃⟩ := hUnits m
    simp only [caylPolWindow, slidingWindowUpdate]
    split_ifs with hr
    · exact ih ⟨(r : ℕ) + 1, hr⟩
    · exact caylPolFreeStep_mem_quadraticLieGroup (ih _) (hA _ _) (hA _ _) hU₁ hU₂ hU₃

/-- **Quadratic Lie group invariance of the full `k`-step startup CaylPol trajectory**
(`\label{alg:CaylPol}`, Algorithm 2): `caylPolRun hk A t₀ h startup i ∈ quadraticLieGroup J`
for every step `i : ℕ`. -/
theorem caylPolRun_mem_quadraticLieGroup {k : ℕ} (hk : 2 ≤ k)
    {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ}
    (hA : ∀ t P, IsInQuadraticLieAlgebra J (A t P))
    (t₀ h : ℝ) {startup : Fin k → Matrix n n ℂ}
    (hstart : ∀ r : Fin k, startup r ∈ quadraticLieGroup J)
    (hUnits : ∀ m : ℕ,
      let prev := caylPolWindow hk A t₀ h startup m
      let idxLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩
      let tStar := prev.1 idxLast
      let P₁ := matrixLagrangeEval prev.1 prev.2 (tStar + h * cfcNode1)
      let P₂ := matrixLagrangeEval prev.1 prev.2 (tStar + h * cfcNode2)
      IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp1 A tStar h P₁ P₂).det ∧
        IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp2 A tStar h P₁).det ∧
        IsUnit (1 + (1 / 2 : ℂ) • caylPolStageOp3 A tStar h P₁ P₂).det)
    (i : ℕ) :
    caylPolRun hk A t₀ h startup i ∈ quadraticLieGroup J := by
  dsimp [caylPolRun]
  split_ifs with hi
  · exact hstart ⟨i, hi⟩
  · exact caylPolWindow_mem_quadraticLieGroup hk hA t₀ h hstart hUnits _ _

/-- **Inductive unitarity of the CaylPol sliding window** (`\label{alg:CaylPol}`, Algorithm 2):
whenever the `k` startup matrices are unitary and `A(t, P)` is skew-Hermitian for all `(t, P)`,
every matrix in `(caylPolWindow hk A t₀ h startup m).2` belongs to `Matrix.unitaryGroup n ℂ`
unconditionally. -/
theorem caylPolWindow_mem_unitaryGroup {k : ℕ} (hk : 2 ≤ k)
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ}
    (hA : ∀ t P, IsSkewHermitian (A t P))
    (t₀ h : ℝ) {startup : Fin k → Matrix n n ℂ}
    (hstart : ∀ r : Fin k, startup r ∈ Matrix.unitaryGroup n ℂ)
    (m : ℕ) (r : Fin k) :
    (caylPolWindow hk A t₀ h startup m).2 r ∈ Matrix.unitaryGroup n ℂ := by
  induction m generalizing r with
  | zero => exact hstart r
  | succ m ih =>
    simp only [caylPolWindow, slidingWindowUpdate]
    split_ifs with hr
    · exact ih ⟨(r : ℕ) + 1, hr⟩
    · exact caylPolFreeStep_mem_unitaryGroup (ih _) (hA _ _) (hA _ _)

/-- **Unitarity of the full `k`-step startup CaylPol trajectory** (`\label{alg:CaylPol}`,
Algorithm 2): `caylPolRun hk A t₀ h startup i ∈ Matrix.unitaryGroup n ℂ` for every step `i : ℕ`. -/
theorem caylPolRun_mem_unitaryGroup {k : ℕ} (hk : 2 ≤ k)
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ → Matrix n n ℂ}
    (hA : ∀ t P, IsSkewHermitian (A t P))
    (t₀ h : ℝ) {startup : Fin k → Matrix n n ℂ}
    (hstart : ∀ r : Fin k, startup r ∈ Matrix.unitaryGroup n ℂ)
    (i : ℕ) :
    caylPolRun hk A t₀ h startup i ∈ Matrix.unitaryGroup n ℂ := by
  dsimp [caylPolRun]
  split_ifs with hi
  · exact hstart ⟨i, hi⟩
  · exact caylPolWindow_mem_unitaryGroup hk hA t₀ h hstart _ _

end SlidingWindowAndAlgorithm2

end CaylPolMatrixIntegrator

/-! ### Section 4.3: Example 2 — Discrete Gross–Pitaevskii Equation and Discrete Norm Conservation
(`\label{sec:nonlinear-example}`, eq. (13)) -/

section GrossPitaevskiiExample

section BenchmarkPotentials

/-- Quartic double-well trapping potential `V(x) = x⁴ - 10 x²` used in the Gross–Pitaevskii
numerical benchmark (`\label{sec:nonlinear-example}`, eq. (13)). -/
def gpeTrapPotential (x : ℝ) : ℝ :=
  x ^ 4 - 10 * x ^ 2

/-- Quadratic spatial control potential `W(x) = 5 x²` used in the Gross–Pitaevskii numerical
benchmark (`\label{sec:nonlinear-example}`, eq. (13)). -/
def gpeControlPotential (x : ℝ) : ℝ :=
  5 * x ^ 2

/-- Time-periodic driving control field `u(t) = u_c sin(t)` used in the Gross–Pitaevskii
propagation benchmark (`\label{sec:nonlinear-example}`, Fig. 2). -/
noncomputable def gpeControlField (u_c t : ℝ) : ℝ :=
  u_c * Real.sin t

/-- Definitional unfolding of `gpeTrapPotential`. -/
lemma gpeTrapPotential_def (x : ℝ) : gpeTrapPotential x = x ^ 4 - 10 * x ^ 2 :=
  rfl

/-- Definitional unfolding of `gpeControlPotential`. -/
lemma gpeControlPotential_def (x : ℝ) : gpeControlPotential x = 5 * x ^ 2 :=
  rfl

/-- Definitional unfolding of `gpeControlField`. -/
lemma gpeControlField_def (u_c t : ℝ) : gpeControlField u_c t = u_c * Real.sin t :=
  rfl

end BenchmarkPotentials

section GpeHamiltonianAndPropagation

variable {n : Type*} [DecidableEq n]

/-- **Discrete Gross–Pitaevskii Hamiltonian**
`H_GPE(u, ψ) = T_kin + diag(V_i + g |ψ_i|² + u W_i)` (`\label{sec:nonlinear-example}`, eq. (13)). -/
noncomputable def gpeHamiltonian (T_kin : Matrix n n ℂ) (V W : n → ℝ)
    (g u : ℝ) (ψ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  T_kin + Matrix.diagonal (fun i ↦ ((V i + g * Complex.normSq (ψ i) + u * W i : ℝ) : ℂ))

/-- Pointwise evaluation of `gpeHamiltonian`. -/
@[simp, grind =]
lemma gpeHamiltonian_apply (T_kin : Matrix n n ℂ) (V W : n → ℝ)
    (g u : ℝ) (ψ : EuclideanSpace ℂ n) :
    gpeHamiltonian T_kin V W g u ψ =
      T_kin + Matrix.diagonal (fun i ↦ ((V i + g * Complex.normSq (ψ i) + u * W i : ℝ) : ℂ)) :=
  rfl

/-- Specialization of `gpeHamiltonian` to the paper's benchmark potentials `V(x) = x⁴ - 10 x²`,
`W(x) = 5 x²`, and `u(t) = u_c sin(t)` on a discrete spatial grid `x : n → ℝ`
(`\label{sec:nonlinear-example}`, eq. (13)). -/
noncomputable def gpeBenchmarkHamiltonian (T_kin : Matrix n n ℂ) (x : n → ℝ)
    (g u_c t : ℝ) (ψ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  gpeHamiltonian T_kin (fun i ↦ gpeTrapPotential (x i))
    (fun i ↦ gpeControlPotential (x i)) g (gpeControlField u_c t) ψ

/-- **Hermiticity of the discrete Gross–Pitaevskii Hamiltonian** (`\label{sec:nonlinear-example}`,
eq. (13)): because `V i + g |ψ_i|² + u W i` is real for every site `i`, `gpeHamiltonian` is
Hermitian for every real `g, u : ℝ` and every state `ψ : EuclideanSpace ℂ n` whenever `T_kin` is
Hermitian. -/
theorem isHermitian_gpeHamiltonian {T_kin : Matrix n n ℂ} (hT : T_kin.IsHermitian)
    (V W : n → ℝ) (g u : ℝ) (ψ : EuclideanSpace ℂ n) :
    (gpeHamiltonian T_kin V W g u ψ).IsHermitian := by
  rw [gpeHamiltonian_apply]
  refine hT.add ?_
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  simp

/-- **Skew-Hermiticity of the discrete Gross–Pitaevskii generator** `(-i) • H_GPE(u, ψ)`:
holds for all real coupling constants `g : ℝ` (including `g ≥ 0`), all real controls `u : ℝ`, and
all discrete wave functions `ψ : EuclideanSpace ℂ n` whenever `T_kin` is Hermitian. -/
theorem isSkewHermitian_neg_I_smul_gpeHamiltonian {T_kin : Matrix n n ℂ} (hT : T_kin.IsHermitian)
    (V W : n → ℝ) (g u : ℝ) (ψ : EuclideanSpace ℂ n) :
    IsSkewHermitian ((-Complex.I) • gpeHamiltonian T_kin V W g u ψ) :=
  (isSkewHermitian_neg_I_smul_iff _).mpr (isHermitian_gpeHamiltonian hT V W g u ψ)

variable [Fintype n]

/-- First stage operator for state-vector CaylPol propagation (`\label{sec:CFC-nonlinear}`,
eqs. (14)–(15)). -/
noncomputable def vecCaylPolStageOp1 (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t h : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  ((h * cfcAlpha11 : ℝ) : ℂ) • A (t + h * cfcNode1) ψ₁ +
    ((h * cfcAlpha12 : ℝ) : ℂ) • A (t + h * cfcNode2) ψ₂

/-- Second stage operator for state-vector CaylPol propagation (`\label{sec:CFC-nonlinear}`,
eqs. (14)–(15)). -/
noncomputable def vecCaylPolStageOp2 (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t h : ℝ) (ψ₁ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  ((h * cfcAlpha21 : ℝ) : ℂ) • A (t + h * cfcNode1) ψ₁

/-- Third stage operator for state-vector CaylPol propagation (`\label{sec:CFC-nonlinear}`,
eqs. (14)–(15)). -/
noncomputable def vecCaylPolStageOp3 (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t h : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  ((h * cfcAlpha31 : ℝ) : ℂ) • A (t + h * cfcNode1) ψ₁ +
    ((h * cfcAlpha32 : ℝ) : ℂ) • A (t + h * cfcNode2) ψ₂

/-- Three-stage unitary CaylPol propagator matrix for nonlinear state-vector equations
`ψ'(t) = A(t, ψ(t)) ψ(t)` (`\label{sec:CFC-nonlinear}`, eq. (14)). -/
noncomputable def vecCaylPolPropagator (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t h : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  cayleyNeg (vecCaylPolStageOp1 A t h ψ₁ ψ₂) *
    cayleyNeg (vecCaylPolStageOp2 A t h ψ₁) *
    cayleyNeg (vecCaylPolStageOp3 A t h ψ₁ ψ₂)

/-- One-step state-vector CaylPol update `ψ_next = vecCaylPolPropagator A t h ψ₁ ψ₂ ψ`
(`\label{sec:CFC-nonlinear}`, eq. (14)). -/
noncomputable def vecCaylPolStep (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t h : ℝ) (ψ ψ₁ ψ₂ : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  Matrix.toEuclideanLin (vecCaylPolPropagator A t h ψ₁ ψ₂) ψ

/-- Whenever `A(s, φ)` is skew-Hermitian for all `(s, φ)`, `vecCaylPolPropagator A t h ψ₁ ψ₂` is
unitary (`∈ Matrix.unitaryGroup n ℂ`). -/
theorem vecCaylPolPropagator_mem_unitaryGroup
    {A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ}
    (hA : ∀ s φ, IsSkewHermitian (A s φ)) (t h : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℂ n) :
    vecCaylPolPropagator A t h ψ₁ ψ₂ ∈ Matrix.unitaryGroup n ℂ := by
  have hΩ₁ : IsSkewHermitian (vecCaylPolStageOp1 A t h ψ₁ ψ₂) :=
    ((hA _ _).smul_real _).add ((hA _ _).smul_real _)
  have hΩ₂ : IsSkewHermitian (vecCaylPolStageOp2 A t h ψ₁) :=
    (hA _ _).smul_real _
  have hΩ₃ : IsSkewHermitian (vecCaylPolStageOp3 A t h ψ₁ ψ₂) :=
    ((hA _ _).smul_real _).add ((hA _ _).smul_real _)
  rw [vecCaylPolPropagator]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hΩ₁.cayleyNeg_mem_unitaryGroup hΩ₂.cayleyNeg_mem_unitaryGroup)
    hΩ₃.cayleyNeg_mem_unitaryGroup

/-- **Exact Euclidean norm preservation of one state-vector CaylPol step**:
`‖vecCaylPolStep A t h ψ ψ₁ ψ₂‖ = ‖ψ‖`. -/
theorem norm_vecCaylPolStep_eq
    {A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ}
    (hA : ∀ s φ, IsSkewHermitian (A s φ)) (t h : ℝ) (ψ ψ₁ ψ₂ : EuclideanSpace ℂ n) :
    ‖vecCaylPolStep A t h ψ ψ₁ ψ₂‖ = ‖ψ‖ :=
  norm_toEuclideanLin_eq_of_mem_unitaryGroup
    (vecCaylPolPropagator_mem_unitaryGroup hA t h ψ₁ ψ₂) ψ

/-- Sliding-window state `(times, states)` after `m` post-startup steps of the `k`-step startup
vector CaylPol integrator (`\label{alg:CaylPol}`, Algorithm 2) on `EuclideanSpace ℂ n`. -/
noncomputable def vecCaylPolWindow {k : ℕ} (hk : 2 ≤ k)
    (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t₀ h : ℝ) (startup : Fin k → EuclideanSpace ℂ n) :
    ℕ → (Fin k → ℝ) × (Fin k → EuclideanSpace ℂ n)
  | 0 => (fun r : Fin k ↦ t₀ + (r : ℝ) * h, startup)
  | m + 1 =>
    let prev := vecCaylPolWindow hk A t₀ h startup m
    let idxLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩
    let tStar := prev.1 idxLast
    let ψ := prev.2 idxLast
    let ψ₁ := vecLagrangeEval prev.1 prev.2 (tStar + h * cfcNode1)
    let ψ₂ := vecLagrangeEval prev.1 prev.2 (tStar + h * cfcNode2)
    let ψNext := vecCaylPolStep A tStar h ψ ψ₁ ψ₂
    (slidingWindowUpdate prev.1 (tStar + h), slidingWindowUpdate prev.2 ψNext)

/-- Full discrete trajectory `{ψ_i}_{i ≥ 0}` produced by the `k`-step startup vector CaylPol
integrator (`\label{alg:CaylPol}`, Algorithm 2). -/
noncomputable def vecCaylPolRun {k : ℕ} (hk : 2 ≤ k)
    (A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ)
    (t₀ h : ℝ) (startup : Fin k → EuclideanSpace ℂ n) (i : ℕ) : EuclideanSpace ℂ n :=
  if hi : i < k then
    startup ⟨i, hi⟩
  else
    let idxLast : Fin k := ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le zero_lt_two hk) zero_lt_one⟩
    (vecCaylPolWindow hk A t₀ h startup (i - (k - 1))).2 idxLast

/-- Inductive Euclidean norm conservation across every vector in the `m`-th CaylPol sliding
window whenever all `k` startup vectors share norm `norm₀` and `A` is skew-Hermitian-valued. -/
theorem norm_vecCaylPolWindow_eq {k : ℕ} (hk : 2 ≤ k)
    {A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ}
    (hA : ∀ s φ, IsSkewHermitian (A s φ))
    (t₀ h : ℝ) {startup : Fin k → EuclideanSpace ℂ n} {norm₀ : ℝ}
    (hstart : ∀ r : Fin k, ‖startup r‖ = norm₀)
    (m : ℕ) (r : Fin k) :
    ‖(vecCaylPolWindow hk A t₀ h startup m).2 r‖ = norm₀ := by
  induction m generalizing r with
  | zero => exact hstart r
  | succ m ih =>
    simp only [vecCaylPolWindow, slidingWindowUpdate]
    split_ifs with hr
    · exact ih ⟨(r : ℕ) + 1, hr⟩
    · rw [norm_vecCaylPolStep_eq hA]
      exact ih _

/-- **Exact Euclidean norm conservation along the `k`-step startup vector CaylPol trajectory**:
`‖vecCaylPolRun hk A t₀ h startup i‖ = norm₀` for all `i : ℕ`. -/
theorem norm_vecCaylPolRun_eq {k : ℕ} (hk : 2 ≤ k)
    {A : ℝ → EuclideanSpace ℂ n → Matrix n n ℂ}
    (hA : ∀ s φ, IsSkewHermitian (A s φ))
    (t₀ h : ℝ) {startup : Fin k → EuclideanSpace ℂ n} {norm₀ : ℝ}
    (hstart : ∀ r : Fin k, ‖startup r‖ = norm₀)
    (i : ℕ) :
    ‖vecCaylPolRun hk A t₀ h startup i‖ = norm₀ := by
  dsimp [vecCaylPolRun]
  split_ifs with hi
  · exact hstart ⟨i, hi⟩
  · exact norm_vecCaylPolWindow_eq hk hA t₀ h hstart _ _

/-- One-step CaylPol propagator update `gpeCaylPolStep` for the discrete Gross–Pitaevskii
equation (`\label{sec:nonlinear-example}`, eq. (13)). -/
noncomputable def gpeCaylPolStep (T_kin : Matrix n n ℂ) (V W : n → ℝ)
    (g : ℝ) (u : ℝ → ℝ) (t h : ℝ) (ψ ψ₁ ψ₂ : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  vecCaylPolStep (fun s φ ↦ (-Complex.I) • gpeHamiltonian T_kin V W g (u s) φ) t h ψ ψ₁ ψ₂

/-- Full `k`-step startup CaylPol discrete trajectory `gpeCaylPolTrajectory` for the
Gross–Pitaevskii equation (`\label{sec:nonlinear-example}`, eq. (13), Algorithm 2
`\label{alg:CaylPol}`). -/
noncomputable def gpeCaylPolTrajectory {k : ℕ} (hk : 2 ≤ k)
    (T_kin : Matrix n n ℂ) (V W : n → ℝ) (g : ℝ) (u : ℝ → ℝ)
    (t₀ h : ℝ) (startup : Fin k → EuclideanSpace ℂ n) (i : ℕ) : EuclideanSpace ℂ n :=
  vecCaylPolRun hk (fun s φ ↦ (-Complex.I) • gpeHamiltonian T_kin V W g (u s) φ) t₀ h startup i

/-- **Exact discrete probability norm conservation for one Gross–Pitaevskii CaylPol step**
(`\label{sec:nonlinear-example}`, eq. (13)): when `T_kin` is Hermitian,
`‖gpeCaylPolStep T_kin V W g u t h ψ ψ₁ ψ₂‖ = ‖ψ‖` holds unconditionally for every nonlinear
coupling constant `g : ℝ` (including all `g ≥ 0`) and every step size `h : ℝ`. -/
theorem norm_gpeCaylPolStep_eq {T_kin : Matrix n n ℂ} (hT : T_kin.IsHermitian)
    (V W : n → ℝ) (g : ℝ) (u : ℝ → ℝ) (t h : ℝ) (ψ ψ₁ ψ₂ : EuclideanSpace ℂ n) :
    ‖gpeCaylPolStep T_kin V W g u t h ψ ψ₁ ψ₂‖ = ‖ψ‖ :=
  norm_vecCaylPolStep_eq
    (fun s φ ↦ isSkewHermitian_neg_I_smul_gpeHamiltonian hT V W g (u s) φ) t h ψ ψ₁ ψ₂

/-- **Exact discrete probability norm conservation along the Gross–Pitaevskii CaylPol
trajectory** (`\label{sec:nonlinear-example}`, eq. (13), Algorithm 2 `\label{alg:CaylPol}`):
whenever `T_kin` is Hermitian and all `k` startup states have Euclidean norm `norm₀`,
`‖gpeCaylPolTrajectory hk T_kin V W g u t₀ h startup i‖ = norm₀` for every step `i : ℕ`,
every nonlinear interaction strength `g : ℝ` (including `g ≥ 0`), and every step size `h : ℝ`. -/
theorem norm_gpeCaylPolTrajectory_eq {k : ℕ} (hk : 2 ≤ k)
    {T_kin : Matrix n n ℂ} (hT : T_kin.IsHermitian)
    (V W : n → ℝ) (g : ℝ) (u : ℝ → ℝ)
    (t₀ h : ℝ) {startup : Fin k → EuclideanSpace ℂ n} {norm₀ : ℝ}
    (hstart : ∀ r : Fin k, ‖startup r‖ = norm₀) (i : ℕ) :
    ‖gpeCaylPolTrajectory hk T_kin V W g u t₀ h startup i‖ = norm₀ :=
  norm_vecCaylPolRun_eq hk
    (fun s φ ↦ isSkewHermitian_neg_I_smul_gpeHamiltonian hT V W g (u s) φ) t₀ h hstart i

end GpeHamiltonianAndPropagation

end GrossPitaevskiiExample

end Papers.arxiv_2603_11697
