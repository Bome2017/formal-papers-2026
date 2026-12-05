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

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_11697.CayleyLieGroup
public import Papers.arxiv_2603_11697.CommutatorFreeCayley
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantum Optimal Control, Pontryagin Conditions, Krotov Descent, and CF–Cayley Propagation

This module formalizes the quantum optimal control formulation, Pontryagin optimality conditions,
exact Krotov monotonic descent theorem, commutator-free Cayley (CF–Cayley) Krotov algorithm,
driven optical-lattice benchmark, and `H¹`-regularized alternative cost analysis of Boris Wembe,
Usman Ali, Torsten Meier, and Sina Ober-Blöbaum, *Cayley Commutator-free Methods for Krotov-Type
Algorithms in Quantum Optimal Control* (`arXiv:2603.11697`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Quantum optimal control problem** (`\label{sec:QOCP}`, eqs. (1)–(2)): bilinear/nonlinear
  Schrödinger dynamics on `EuclideanSpace ℂ n`, Hermiticity of the total Hamiltonian, probability
  norm conservation `‖ψ(t)‖ = ‖ψ₀‖`, terminal state infidelity, and Bolza-form cost functional.
- **Pontryagin Maximum Principle** (`\label{sec:PMP}`, eqs. (3)–(4c)): the QOCP Pontryagin
  Hamiltonian bridged directly to `Dynamics.pontryaginHamiltonian`, strict concavity and global
  pointwise control maximization, terminal adjoint gradient `-∇_ψ Φ(ψ(T))`, and the coupled
  forward-backward optimality system.
- **Krotov's iterative method and monotonic descent** (`\label{sec:Krotov}`, Algorithm 1
  `\label{alg:Krotov}`, eq. (5)): the Krotov pointwise control update, exact quadratic cost
  difference identity `krotov_cost_diff_eq`, and guaranteed monotonic cost decrease
  `krotov_monotone_descent`.
- **Commutator-free Cayley (CF–Cayley) Krotov scheme and Example 1** (`\label{sec:Krotov-CFC}`,
  Algorithm 3 `\label{alg:Krotov-CFC}`, and `\label{sec:linear_example}`, eq. (14)): 3-stage
  4th-order CF–Cayley forward and backward propagators, exact discrete Euclidean norm conservation
  via unitarity of Cayley products, and the driven optical-lattice cold-atom Hamiltonian.
- **Derivative-regularized cost functional** (`\label{app:alt-cost}`, eqs. (25)–(26)): `H¹`
  control-velocity penalty, 2nd-order Euler–Lagrange stationarity condition, and control
  positivity preservation.

## Main declarations

- `qocpTotalHamiltonian`, `schrodingerRhs`, `IsSchrodingerTrajectory`,
  `isSchrodingerTrajectory_norm_eq`: total controlled Hamiltonian, Schrödinger evolution, and
  probability norm conservation.
- `qocpTerminalInfidelity`, `qocpCost`, `qocpCost_eq_bolzaCost`, `qocpCost_nonneg`: terminal
  infidelity and QOCP cost functional.
- `qocpPontryaginHamiltonian`, `qocpPontryaginHamiltonian_eq_pontryaginHamiltonian`,
  `qocpStationaryControl`, `qocpPontryaginHamiltonian_le_stationary`, `IsQocpPontryaginExtremal`:
  Pontryagin Hamiltonian, strict concavity in control, and two-point boundary value optimality
  system.
- `krotovControlUpdate`, `krotov_cost_diff_eq`, `krotov_step_cost_descent`,
  `krotov_monotone_descent`: Krotov update rule, exact cost decrease identity, and monotonic
  descent theorems.
- `cfcPropagator3`, `krotovCfcForwardStep`, `krotovCfcBackwardStep`, `krotovCfcIterStep`,
  `krotovCfcIterStep_norm_preserved`, `krotovCfcIterStep_control_eq`: 3-stage CF–Cayley
  propagators, sequential Algorithm 3 update, and discrete norm conservation.
- `opticalLatticeHamiltonian`, `isHermitian_opticalLatticeHamiltonian`: driven optical lattice
  and harmonic trap Hamiltonian (`Example 1`).
- `h1RegularizedCost`, `h1RegularizedCost_eulerLagrange_suff`,
  `h1RegularizedCost_eulerLagrange_nec`, `h1RegularizedCost_eulerLagrange_nec_nondegenerate`,
  `control_nonneg_of_hasDerivAt_nonneg`: `H¹`-regularized cost functional, Euler–Lagrange
  optimality equation, non-degenerate witness, and control positivity preservation.

## Formalization Notes

In Section 2 (`\label{sec:QOCP}`–`\label{sec:Krotov}`), eq. (2) writes the zero-reference control
penalty `∑_j (α_j / 2) ∫_0^T |u_j(t)|² dt` while Algorithm 1 (`\label{alg:Krotov}`, eq. (5))
updates `u_j^{(k+1)}(t) = u_j^{(k)}(t) + (1 / α_j) Im ⟪λ^{(k)}(t), H_j ψ^{(k+1)}(t)⟫`. For
eq. (2), the exact cost difference (`krotov_cost_diff_eq`) includes the reference-shift cross term
`+ ∑_j α_j ∫_0^T u_old,j(t) (u_new,j(t) - u_old,j(t)) dt`, yielding exact unconditional descent
both for the incremental Krotov cost (`krotov_step_cost_descent`, i.e. eq. (2) with reference
field `u_old` as in Reich–Palao–Koch 2012) and for eq. (2) whenever the cross term is bounded by
the quadratic descent terms (`krotov_monotone_descent`).
-/

@[expose] public section

open Complex Matrix Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_11697

section InnerProductHelpers

private lemma re_neg_I_mul (z : ℂ) : ((-Complex.I) * z).re = z.im := by
  simp [Complex.mul_re]

private lemma real_inner_eq_re_complex_inner {n : Type*} [Fintype n]
    (x y : EuclideanSpace ℂ n) :
    inner ℝ x y = (inner ℂ x y).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, Complex.mul_re, mul_comm]

private lemma re_inner_neg_I_smul_right {n : Type*} [Fintype n]
    (x y : EuclideanSpace ℂ n) :
    (inner ℂ x ((-Complex.I) • y)).re = (inner ℂ x y).im := by
  rw [inner_smul_right, re_neg_I_mul]

private lemma re_inner_neg_I_smul_left {n : Type*} [Fintype n]
    (x y : EuclideanSpace ℂ n) :
    (inner ℂ ((-Complex.I) • x) y).re = -(inner ℂ x y).im := by
  rw [inner_smul_left]
  simp [Complex.mul_re]

private lemma inner_toEuclideanLin_left {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    inner ℂ (Matrix.toEuclideanLin A x) y = inner ℂ x (Matrix.toEuclideanLin Aᴴ y) := by
  have hadj : (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin Aᴴ :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [← hadj]
  exact (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A) x y).symm

private lemma inner_toEuclideanLin_self_im_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : EuclideanSpace ℂ n) :
    (inner ℂ x (Matrix.toEuclideanLin A x)).im = 0 := by
  have h1 : inner ℂ (Matrix.toEuclideanLin A x) x = inner ℂ x (Matrix.toEuclideanLin A x) := by
    rw [inner_toEuclideanLin_left, hA]
  rw [← inner_conj_symm] at h1
  exact Complex.conj_eq_iff_im.mp h1

private lemma inner_toEuclideanLin_hermitian_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : EuclideanSpace ℂ n) :
    inner ℂ (Matrix.toEuclideanLin A x) y = inner ℂ x (Matrix.toEuclideanLin A y) := by
  rw [inner_toEuclideanLin_left, hA]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

end InnerProductHelpers

/-! ### Section 2.1: Quantum Optimal Control Problem (`\label{sec:QOCP}`, eqs. (1)–(2)) -/

section QuantumOptimalControlProblem

section TotalHamiltonian

variable {n : Type*} {m : ℕ}

/-- The **total time-dependent Hamiltonian** `H(u) = H₀ + ∑_{j=1}^m u_j H_j` for drift
Hamiltonian `H₀`, control Hamiltonians `H_j`, and real control vector `u ∈ ℝ^m`
(`\label{sec:QOCP}`, eq. (1)). -/
def qocpTotalHamiltonian (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (u : Fin m → ℝ) : Matrix n n ℂ :=
  H₀ + ∑ j, (u j : ℂ) • H j

/-- Pointwise evaluation of `qocpTotalHamiltonian`. -/
@[simp, grind =]
lemma qocpTotalHamiltonian_apply (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (u : Fin m → ℝ) :
    qocpTotalHamiltonian H₀ H u = H₀ + ∑ j, (u j : ℂ) • H j :=
  rfl

/-- If the drift Hamiltonian `H₀` and all control Hamiltonians `H j` are Hermitian, then
`qocpTotalHamiltonian H₀ H u` is Hermitian for every real control vector `u`. -/
theorem isHermitian_qocpTotalHamiltonian {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian) (u : Fin m → ℝ) :
    (qocpTotalHamiltonian H₀ H u).IsHermitian := by
  rw [Matrix.IsHermitian, qocpTotalHamiltonian_apply, conjTranspose_add, conjTranspose_sum, hH₀]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH j]

/-- Under Hermitian drift and control Hamiltonians, `(-i) • qocpTotalHamiltonian H₀ H u` is
skew-Hermitian (`\label{sec:CFC-linear}`, eq. (6)). -/
theorem isSkewHermitian_neg_I_smul_qocpTotalHamiltonian {H₀ : Matrix n n ℂ}
    {H : Fin m → Matrix n n ℂ} (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (u : Fin m → ℝ) :
    IsSkewHermitian ((-Complex.I) • qocpTotalHamiltonian H₀ H u) :=
  (isSkewHermitian_neg_I_smul_iff _).mpr (isHermitian_qocpTotalHamiltonian hH₀ hH u)

end TotalHamiltonian

section SchrodingerDynamics

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- Right-hand side `(-i) ((H₀ + ∑_j u_j H_j) ψ + F(ψ))` of the controlled nonlinear Schrödinger
equation (`\label{sec:QOCP}`, eq. (1)). -/
noncomputable def schrodingerRhs (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (u : Fin m → ℝ)
    (ψ : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  (-Complex.I) • (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H u) ψ + F ψ)

/-- Pointwise evaluation of `schrodingerRhs`. -/
@[simp, grind =]
lemma schrodingerRhs_apply (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (u : Fin m → ℝ)
    (ψ : EuclideanSpace ℂ n) :
    schrodingerRhs H₀ H F u ψ =
      (-Complex.I) • (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H u) ψ + F ψ) :=
  rfl

/-- A trajectory `ψ : ℝ → EuclideanSpace ℂ n` solves the **controlled Schrödinger equation**
`i dψ/dt = (H₀ + ∑_j u_j(t) H_j) ψ(t) + F(ψ(t))` with initial condition `ψ(0) = ψ₀` on `[0, T]`
(`\label{sec:QOCP}`, eq. (1)). -/
def IsSchrodingerTrajectory (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (u : ℝ → Fin m → ℝ)
    (ψ₀ : EuclideanSpace ℂ n) (T : ℝ) (ψ : ℝ → EuclideanSpace ℂ n) : Prop :=
  ψ 0 = ψ₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (schrodingerRhs H₀ H F (u t) (ψ t)) t

/-- Characterization of `IsSchrodingerTrajectory`. -/
@[simp, grind =]
lemma isSchrodingerTrajectory_iff {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    {F : EuclideanSpace ℂ n → EuclideanSpace ℂ n} {u : ℝ → Fin m → ℝ}
    {ψ₀ : EuclideanSpace ℂ n} {T : ℝ} {ψ : ℝ → EuclideanSpace ℂ n} :
    IsSchrodingerTrajectory H₀ H F u ψ₀ T ψ ↔
      ψ 0 = ψ₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (schrodingerRhs H₀ H F (u t) (ψ t)) t :=
  Iff.rfl

end SchrodingerDynamics

section IActionEquiv

/-- Equivalence between `i dψ/dt = v` and `dψ/dt = (-i) • v` in a complex normed space. -/
theorem hasDerivAt_I_smul_iff_hasDerivAt_neg_I_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ψ : ℝ → E} {v : E} {t : ℝ} :
    HasDerivAt (fun s ↦ Complex.I • ψ s) v t ↔ HasDerivAt ψ ((-Complex.I) • v) t := by
  constructor
  · intro h
    have h1 := h.const_smul (-Complex.I)
    have hfn : (-Complex.I • fun s ↦ Complex.I • ψ s) = ψ := by
      ext s; simp [smul_smul, Complex.I_mul_I]
    rwa [hfn] at h1
  · intro h
    have h1 := h.const_smul Complex.I
    have hv : Complex.I • ((-Complex.I) • v) = v := by simp [smul_smul, Complex.I_mul_I]
    rwa [hv] at h1

end IActionEquiv

section SchrodingerNormConservation

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- **Probability norm-squared conservation** (`\label{sec:QOCP}`, eq. (1)): along any solution
`ψ` of the controlled Schrödinger equation on `[0, T]` with Hermitian `H₀, H j` and
phase-invariant nonlinearity (`Im ⟪ψ(t), F(ψ(t))⟫_ℂ = 0`), `‖ψ(t)‖ ^ 2 = ‖ψ₀‖ ^ 2` for all
`t ∈ [0, T]`. -/
theorem isSchrodingerTrajectory_norm_sq_eq {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    {F : EuclideanSpace ℂ n → EuclideanSpace ℂ n} {u : ℝ → Fin m → ℝ}
    {ψ₀ : EuclideanSpace ℂ n} {T : ℝ} {ψ : ℝ → EuclideanSpace ℂ n}
    (hψ : IsSchrodingerTrajectory H₀ H F u ψ₀ T ψ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) T, (inner ℂ (ψ t) (F (ψ t))).im = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖ψ t‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
  have hderiv_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ‖ψ s‖ ^ 2) 0 t := by
    intro t ht
    have hdt := hψ.2 t ht
    have hinner_dt : HasDerivAt (fun s ↦ inner ℝ (ψ s) (ψ s))
        (inner ℝ (ψ t) (schrodingerRhs H₀ H F (u t) (ψ t)) +
          inner ℝ (schrodingerRhs H₀ H F (u t) (ψ t)) (ψ t)) t :=
      hdt.inner ℝ hdt
    have hnorm_eq : (fun s ↦ ‖ψ s‖ ^ 2) = (fun s ↦ inner ℝ (ψ s) (ψ s)) := by
      ext s; exact (real_inner_self_eq_norm_sq (ψ s)).symm
    have hcomm : inner ℝ (schrodingerRhs H₀ H F (u t) (ψ t)) (ψ t) =
        inner ℝ (ψ t) (schrodingerRhs H₀ H F (u t) (ψ t)) :=
      real_inner_comm _ _
    have hval : inner ℝ (ψ t) (schrodingerRhs H₀ H F (u t) (ψ t)) +
        inner ℝ (schrodingerRhs H₀ H F (u t) (ψ t)) (ψ t) = 0 := by
      rw [hcomm, ← two_mul, real_inner_eq_re_complex_inner, schrodingerRhs_apply,
        re_inner_neg_I_smul_right, inner_add_right, Complex.add_im,
        inner_toEuclideanLin_self_im_eq_zero (isHermitian_qocpTotalHamiltonian hH₀ hH (u t)),
        hF t ht]
      ring
    rw [hnorm_eq, ← hval]
    exact hinner_dt
  intro t ht
  have hsub : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ ‖ψ r‖ ^ 2) 0 s := by
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs ↦ hderiv_zero s ⟨hs.1, hs.2.trans ht.2⟩
  have hint : ∫ _ in (0 : ℝ)..t, (0 : ℝ) = ‖ψ t‖ ^ 2 - ‖ψ 0‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hsub intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  rw [← hψ.1]
  linarith

/-- **Probability norm conservation** (`\label{sec:QOCP}`, eq. (1)): `‖ψ(t)‖ = ‖ψ₀‖` for all
`t ∈ [0, T]`, and in particular `‖ψ(t)‖ = 1` when `‖ψ₀‖ = 1`. -/
theorem isSchrodingerTrajectory_norm_eq {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    {F : EuclideanSpace ℂ n → EuclideanSpace ℂ n} {u : ℝ → Fin m → ℝ}
    {ψ₀ : EuclideanSpace ℂ n} {T : ℝ} {ψ : ℝ → EuclideanSpace ℂ n}
    (hψ : IsSchrodingerTrajectory H₀ H F u ψ₀ T ψ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) T, (inner ℂ (ψ t) (F (ψ t))).im = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖ψ t‖ = ‖ψ₀‖ := by
  intro t ht
  have hsq := isSchrodingerTrajectory_norm_sq_eq hH₀ hH hψ hF t ht
  nlinarith [norm_nonneg (ψ t), norm_nonneg ψ₀]

omit [DecidableEq n] in
/-- For the Gross–Pitaevskii cubic nonlinearity `F(ψ)_i = g |ψ_i|^2 ψ_i` (`g : ℝ`, eq. (13)),
`⟪ψ, F(ψ)⟫_ℂ` is real (`Im ⟪ψ, F(ψ)⟫_ℂ = 0`), ensuring probability norm conservation. -/
theorem im_inner_grossPitaevskii_eq_zero (g : ℝ) (ψ : EuclideanSpace ℂ n) :
    (inner ℂ ψ (WithLp.toLp 2 (fun i ↦ (g : ℂ) * (Complex.normSq (ψ i) : ℂ) * ψ i))).im = 0 := by
  rw [PiLp.inner_apply]
  have hsum : ∑ i, inner ℂ (ψ i) ((g : ℂ) * (Complex.normSq (ψ i) : ℂ) * ψ i) =
      ((∑ i, g * Complex.normSq (ψ i) ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply]
    have hmul : (g : ℂ) * (Complex.normSq (ψ i) : ℂ) * ψ.ofLp i * (starRingEnd ℂ) (ψ.ofLp i) =
        (g : ℂ) * (Complex.normSq (ψ i) : ℂ) * (ψ.ofLp i * (starRingEnd ℂ) (ψ.ofLp i)) := by
      ring
    rw [hmul, Complex.mul_conj]
    ring
  rw [hsum, Complex.ofReal_im]

end SchrodingerNormConservation

section InfidelityAndCost

variable {n : Type*} [Fintype n] {m : ℕ}

/-- The **terminal state infidelity** `J_T(ψ(T)) = (1 / 2) (1 - |⟪ψ_T, ψ(T)⟫|²)` between a
propagated terminal state `ψT` and target state `ψ_T` (`\label{sec:QOCP}`, eq. (2)). -/
noncomputable def qocpTerminalInfidelity (ψ_T ψT : EuclideanSpace ℂ n) : ℝ :=
  (1 / 2 : ℝ) * (1 - Complex.normSq (inner ℂ ψ_T ψT))

/-- Pointwise evaluation of `qocpTerminalInfidelity`. -/
@[simp, grind =]
lemma qocpTerminalInfidelity_apply (ψ_T ψT : EuclideanSpace ℂ n) :
    qocpTerminalInfidelity ψ_T ψT = (1 / 2 : ℝ) * (1 - Complex.normSq (inner ℂ ψ_T ψT)) :=
  rfl

/-- Terminal infidelity is nonnegative whenever `‖ψ_T‖ ≤ 1` and `‖ψT‖ ≤ 1`. -/
theorem qocpTerminalInfidelity_nonneg {ψ_T ψT : EuclideanSpace ℂ n}
    (hT : ‖ψ_T‖ ≤ 1) (hψ : ‖ψT‖ ≤ 1) :
    0 ≤ qocpTerminalInfidelity ψ_T ψT := by
  rw [qocpTerminalInfidelity_apply]
  have hprod : ‖ψ_T‖ * ‖ψT‖ ≤ 1 := by
    calc ‖ψ_T‖ * ‖ψT‖ ≤ 1 * 1 := mul_le_mul hT hψ (norm_nonneg ψT) zero_le_one
      _ = 1 := mul_one 1
  have hcs : ‖inner ℂ ψ_T ψT‖ ≤ 1 := (norm_inner_le_norm ψ_T ψT).trans hprod
  have hnsq : Complex.normSq (inner ℂ ψ_T ψT) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (inner ℂ ψ_T ψT)]
  linarith

/-- The **QOCP objective functional**
`J[u] = (1 / 2)(1 - |⟪ψ_T, ψ(T)⟫|²) + ∑_{j=1}^m (α_j / 2) ∫_0^T |u_j(t)|² dt`
(`\label{sec:QOCP}`, eq. (2)). -/
noncomputable def qocpCost (ψ_T : EuclideanSpace ℂ n) (α : Fin m → ℝ) (T : ℝ)
    (ψ : ℝ → EuclideanSpace ℂ n) (u : ℝ → Fin m → ℝ) : ℝ :=
  qocpTerminalInfidelity ψ_T (ψ T) + ∑ j, (α j / 2) * ∫ t in (0 : ℝ)..T, (u t j) ^ 2

/-- Pointwise evaluation of `qocpCost`. -/
@[simp, grind =]
lemma qocpCost_apply (ψ_T : EuclideanSpace ℂ n) (α : Fin m → ℝ) (T : ℝ)
    (ψ : ℝ → EuclideanSpace ℂ n) (u : ℝ → Fin m → ℝ) :
    qocpCost ψ_T α T ψ u =
      qocpTerminalInfidelity ψ_T (ψ T) + ∑ j, (α j / 2) * ∫ t in (0 : ℝ)..T, (u t j) ^ 2 :=
  rfl

/-- Exact bridge between `qocpCost` and `Dynamics.bolzaCost` from
`PaperLib.Optimization.Control.MaximumPrinciple.Basic`. -/
theorem qocpCost_eq_bolzaCost (ψ_T : EuclideanSpace ℂ n) (α : Fin m → ℝ) (T : ℝ)
    (ψ : ℝ → EuclideanSpace ℂ n) (u : ℝ → Fin m → ℝ)
    (hint : ∀ j, IntervalIntegrable (fun t ↦ (u t j) ^ 2) volume 0 T) :
    qocpCost ψ_T α T ψ u =
      Dynamics.bolzaCost (fun _ _ v ↦ ∑ j, (α j / 2) * (v j) ^ 2)
        (qocpTerminalInfidelity ψ_T) 0 T ψ u := by
  rw [qocpCost_apply, Dynamics.bolzaCost_apply, add_comm]
  congr 1
  rw [intervalIntegral_finset_sum Finset.univ (fun j _ ↦ (hint j).const_mul (α j / 2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

/-- Nonnegativity of `qocpCost` when `0 ≤ T`, `‖ψ_T‖ ≤ 1`, `‖ψ T‖ ≤ 1`, and `∀ j, 0 ≤ α j`. -/
theorem qocpCost_nonneg {ψ_T : EuclideanSpace ℂ n} {α : Fin m → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {ψ : ℝ → EuclideanSpace ℂ n} (hψT : ‖ψ_T‖ ≤ 1) (hψ : ‖ψ T‖ ≤ 1)
    (hα : ∀ j, 0 ≤ α j) (u : ℝ → Fin m → ℝ) :
    0 ≤ qocpCost ψ_T α T ψ u := by
  rw [qocpCost_apply]
  have h1 := qocpTerminalInfidelity_nonneg hψT hψ
  have h2 : 0 ≤ ∑ j, (α j / 2) * ∫ t in (0 : ℝ)..T, (u t j) ^ 2 := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hα j) zero_le_two) ?_
    exact intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (u t j)
  linarith

end InfidelityAndCost

end QuantumOptimalControlProblem

/-! ### Section 2.2: Pontryagin Framework and Necessary Conditions
(`\label{sec:PMP}`, eqs. (3)–(4c)) -/

section PontryaginFramework

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- The **QOCP Pontryagin Hamiltonian**
`ℋ(ψ, λ, u) = Im ⟪λ, (H₀ + ∑_j u_j H_j) ψ + F(ψ)⟫ - ∑_j (α_j / 2) u_j²`
(`\label{sec:PMP}`, eq. (3)). -/
noncomputable def qocpPontryaginHamiltonian (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (α : Fin m → ℝ)
    (ψ lam : EuclideanSpace ℂ n) (u : Fin m → ℝ) : ℝ :=
  (inner ℂ lam (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H u) ψ + F ψ)).im -
    ∑ j, (α j / 2) * (u j) ^ 2

/-- Pointwise evaluation of `qocpPontryaginHamiltonian`. -/
@[simp, grind =]
lemma qocpPontryaginHamiltonian_apply (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (α : Fin m → ℝ)
    (ψ lam : EuclideanSpace ℂ n) (u : Fin m → ℝ) :
    qocpPontryaginHamiltonian H₀ H F α ψ lam u =
      (inner ℂ lam (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H u) ψ + F ψ)).im -
        ∑ j, (α j / 2) * (u j) ^ 2 :=
  rfl

/-- **Explicit bridge to `Dynamics.pontryaginHamiltonian`**: under the real inner product
`inner ℝ λ v = Re ⟪λ, v⟫_ℂ`, the QOCP Pontryagin Hamiltonian (eq. (3)) coincides identically with
`Dynamics.pontryaginHamiltonian` for `schrodingerRhs` and running Lagrangian `-∑_j (α_j / 2) u_j²`.
-/
theorem qocpPontryaginHamiltonian_eq_pontryaginHamiltonian (H₀ : Matrix n n ℂ)
    (H : Fin m → Matrix n n ℂ) (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (α : Fin m → ℝ)
    (t : ℝ) (ψ lam : EuclideanSpace ℂ n) (u : Fin m → ℝ) :
    qocpPontryaginHamiltonian H₀ H F α ψ lam u =
      Dynamics.pontryaginHamiltonian (fun _ ψ' u' ↦ schrodingerRhs H₀ H F u' ψ')
        (fun _ _ u' ↦ -∑ j, (α j / 2) * (u' j) ^ 2) t ψ lam u := by
  rw [qocpPontryaginHamiltonian_apply, Dynamics.pontryaginHamiltonian_apply,
    real_inner_eq_re_complex_inner, schrodingerRhs_apply, re_inner_neg_I_smul_right,
    sub_eq_add_neg, add_comm]

/-- Pontryagin stationary control `u*_j = (1 / α_j) Im ⟪λ, H_j ψ⟫` solving `∂ℋ / ∂u_j = 0`
(`\label{sec:PMP}`, eq. (4c)). -/
noncomputable def qocpStationaryControl (α : Fin m → ℝ) (H : Fin m → Matrix n n ℂ)
    (lam ψ : EuclideanSpace ℂ n) (j : Fin m) : ℝ :=
  (1 / α j) * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im

/-- Pointwise evaluation of `qocpStationaryControl`. -/
@[simp, grind =]
lemma qocpStationaryControl_apply (α : Fin m → ℝ) (H : Fin m → Matrix n n ℂ)
    (lam ψ : EuclideanSpace ℂ n) (j : Fin m) :
    qocpStationaryControl α H lam ψ j =
      (1 / α j) * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im :=
  rfl

/-- Characterization of Pontryagin control stationarity `α_j u_j = Im ⟪λ, H_j ψ⟫`
(`\label{sec:PMP}`, eq. (4c)). -/
theorem qocpStationaryControl_iff {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0)
    (H : Fin m → Matrix n n ℂ) (lam ψ : EuclideanSpace ℂ n) (u : Fin m → ℝ) :
    u = qocpStationaryControl α H lam ψ ↔
      ∀ j, α j * u j = (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im := by
  constructor
  · intro hu j
    rw [hu, qocpStationaryControl_apply]
    field_simp [hα j]
  · intro h
    ext j
    rw [qocpStationaryControl_apply, ← h j]
    field_simp [hα j]

private lemma im_inner_qocpTotalHamiltonian (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) (ψ lam : EuclideanSpace ℂ n) (u : Fin m → ℝ) :
    (inner ℂ lam (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H u) ψ + F ψ)).im =
      (inner ℂ lam (Matrix.toEuclideanLin H₀ ψ + F ψ)).im +
        ∑ j, u j * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im := by
  have hlin : Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H u) ψ + F ψ =
      (Matrix.toEuclideanLin H₀ ψ + F ψ) +
        ∑ j, (u j : ℂ) • Matrix.toEuclideanLin (H j) ψ := by
    rw [qocpTotalHamiltonian_apply, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
    have hsmul : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Matrix.toEuclideanLin ((u j : ℂ) • H j) ψ = (u j : ℂ) • Matrix.toEuclideanLin (H j) ψ := by
      intro j _
      rw [map_smul, LinearMap.smul_apply]
    rw [Finset.sum_congr rfl hsmul]
    abel
  rw [hlin, inner_add_right, Complex.add_im, inner_sum, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- **Exact quadratic completion identity for the Pontryagin Hamiltonian**: around the stationary
control `u* = qocpStationaryControl α H lam ψ`,
`ℋ(ψ, λ, u) - ℋ(ψ, λ, u*) = -∑_j (α_j / 2) (u_j - u*_j)²`. -/
theorem qocpPontryaginHamiltonian_sub_stationary_eq (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0)
    (ψ lam : EuclideanSpace ℂ n) (u : Fin m → ℝ) :
    qocpPontryaginHamiltonian H₀ H F α ψ lam u -
        qocpPontryaginHamiltonian H₀ H F α ψ lam (qocpStationaryControl α H lam ψ) =
      -∑ j, (α j / 2) * (u j - qocpStationaryControl α H lam ψ j) ^ 2 := by
  rw [qocpPontryaginHamiltonian_apply, qocpPontryaginHamiltonian_apply,
    im_inner_qocpTotalHamiltonian, im_inner_qocpTotalHamiltonian]
  set uStar := qocpStationaryControl α H lam ψ
  have hg : ∀ j, (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im = α j * uStar j := by
    intro j
    rw [show uStar j = qocpStationaryControl α H lam ψ j from rfl, qocpStationaryControl_apply]
    field_simp [hα j]
  calc ((inner ℂ lam (Matrix.toEuclideanLin H₀ ψ + F ψ)).im +
          ∑ j, u j * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im -
          ∑ j, (α j / 2) * (u j) ^ 2) -
        ((inner ℂ lam (Matrix.toEuclideanLin H₀ ψ + F ψ)).im +
          ∑ j, uStar j * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im -
          ∑ j, (α j / 2) * (uStar j) ^ 2)
      = ∑ j, ((u j * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im - (α j / 2) * (u j) ^ 2) -
          (uStar j * (inner ℂ lam (Matrix.toEuclideanLin (H j) ψ)).im -
            (α j / 2) * (uStar j) ^ 2)) := by
        simp only [Finset.sum_sub_distrib]
        ring
    _ = ∑ j, -((α j / 2) * (u j - uStar j) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hg j]
        ring
    _ = -∑ j, (α j / 2) * (u j - uStar j) ^ 2 :=
        Finset.sum_neg_distrib (f := fun j ↦ (α j / 2) * (u j - uStar j) ^ 2)

/-- **Pontryagin Maximum Principle control maximization**: when `α_j > 0` for all `j`,
`qocpPontryaginHamiltonian` attains its global maximum over `u ∈ ℝ^m` at
`qocpStationaryControl α H lam ψ`. -/
theorem qocpPontryaginHamiltonian_le_stationary (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) {α : Fin m → ℝ} (hα : ∀ j, 0 < α j)
    (ψ lam : EuclideanSpace ℂ n) (u : Fin m → ℝ) :
    qocpPontryaginHamiltonian H₀ H F α ψ lam u ≤
      qocpPontryaginHamiltonian H₀ H F α ψ lam (qocpStationaryControl α H lam ψ) := by
  have hne : ∀ j, α j ≠ 0 := fun j ↦ (hα j).ne'
  have hdiff := qocpPontryaginHamiltonian_sub_stationary_eq H₀ H F hne ψ lam u
  have hnonneg : 0 ≤ ∑ j, (α j / 2) * (u j - qocpStationaryControl α H lam ψ j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hα j).le zero_le_two) (sq_nonneg _)
  linarith

/-- **Strict concavity / uniqueness of maximizer**: for `α_j > 0`, any control `u ≠ u*` yields
strictly smaller Pontryagin Hamiltonian value than `u* = qocpStationaryControl α H lam ψ`. -/
theorem qocpPontryaginHamiltonian_lt_stationary (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n) {α : Fin m → ℝ} (hα : ∀ j, 0 < α j)
    (ψ lam : EuclideanSpace ℂ n) {u : Fin m → ℝ} (hu : u ≠ qocpStationaryControl α H lam ψ) :
    qocpPontryaginHamiltonian H₀ H F α ψ lam u <
      qocpPontryaginHamiltonian H₀ H F α ψ lam (qocpStationaryControl α H lam ψ) := by
  have hne : ∀ j, α j ≠ 0 := fun j ↦ (hα j).ne'
  have hdiff := qocpPontryaginHamiltonian_sub_stationary_eq H₀ H F hne ψ lam u
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, u j₀ ≠ qocpStationaryControl α H lam ψ j₀ := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hpos_j₀ : 0 < (α j₀ / 2) * (u j₀ - qocpStationaryControl α H lam ψ j₀) ^ 2 :=
    mul_pos (div_pos (hα j₀) zero_lt_two) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))
  have hsum_pos : 0 < ∑ j, (α j / 2) * (u j - qocpStationaryControl α H lam ψ j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (div_nonneg (hα j).le zero_le_two) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, hpos_j₀⟩
  linarith

omit [DecidableEq n] in
/-- Directional derivative of the terminal infidelity `Φ(ψ) = (1 / 2)(1 - |⟪ψ_T, ψ⟫|²)` along a
differentiable curve `γ`, confirming the terminal adjoint condition
`λ(T) = -∇_ψ Φ(ψ(T)) = ⟪ψ_T, ψ(T)⟫ • ψ_T` (`\label{sec:PMP}`, eq. (4b)). -/
theorem hasDerivAt_qocpTerminalInfidelity (ψ_T : EuclideanSpace ℂ n)
    {γ : ℝ → EuclideanSpace ℂ n} {v : EuclideanSpace ℂ n} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ qocpTerminalInfidelity ψ_T (γ s))
      (-((inner ℂ (inner ℂ ψ_T (γ t) • ψ_T) v).re)) t := by
  have hinner : HasDerivAt (fun s ↦ inner ℂ ψ_T (γ s)) (inner ℂ ψ_T v) t := by
    simpa using (hasDerivAt_const t ψ_T).inner ℂ hγ
  have hnsq_fn : (fun s ↦ Complex.normSq (inner ℂ ψ_T (γ s))) =
      (fun s ↦ inner ℝ (inner ℂ ψ_T (γ s)) (inner ℂ ψ_T (γ s))) := by
    ext s
    rw [real_inner_self_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hnsq : HasDerivAt (fun s ↦ Complex.normSq (inner ℂ ψ_T (γ s)))
      (inner ℝ (inner ℂ ψ_T (γ t)) (inner ℂ ψ_T v) +
        inner ℝ (inner ℂ ψ_T v) (inner ℂ ψ_T (γ t))) t := by
    rw [hnsq_fn]
    exact hinner.inner ℝ hinner
  have hscaled := (hnsq.const_sub 1).const_mul (1 / 2 : ℝ)
  have hcomm : inner ℝ (inner ℂ ψ_T v) (inner ℂ ψ_T (γ t)) =
      inner ℝ (inner ℂ ψ_T (γ t)) (inner ℂ ψ_T v) :=
    real_inner_comm _ _
  have hval : (1 / 2 : ℝ) * -(inner ℝ (inner ℂ ψ_T (γ t)) (inner ℂ ψ_T v) +
        inner ℝ (inner ℂ ψ_T v) (inner ℂ ψ_T (γ t))) =
      -((inner ℂ (inner ℂ ψ_T (γ t) • ψ_T) v).re) := by
    rw [hcomm, ← two_mul, inner_smul_left]
    change (1 / 2 : ℝ) * -(2 * (inner ℂ ψ_T v * star (inner ℂ ψ_T (γ t))).re) =
      -((star (inner ℂ ψ_T (γ t)) * inner ℂ ψ_T v).re)
    simp [Complex.mul_re, mul_comm]
  rw [← hval]
  exact hscaled

/-- A trajectory `lam : ℝ → EuclideanSpace ℂ n` solves the **adjoint Schrödinger equation**
`i dλ/dt = (H₀ + ∑_j u_j(t) H_j) λ(t) + DF(ψ(t))ᴴ λ(t)` with terminal condition
`λ(T) = -∇_ψ Φ(ψ(T)) = ⟪ψ_T, ψ(T)⟫ • ψ_T` (`\label{sec:PMP}`, eq. (4b)). -/
def IsAdjointSchrodingerTrajectory (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (dF_adj : ℝ → EuclideanSpace ℂ n → EuclideanSpace ℂ n) (u : ℝ → Fin m → ℝ)
    (ψ_T : EuclideanSpace ℂ n) (T : ℝ) (ψ lam : ℝ → EuclideanSpace ℂ n) : Prop :=
  lam T = inner ℂ ψ_T (ψ T) • ψ_T ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt lam
        ((-Complex.I) • (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H (u t)) (lam t) +
          dF_adj t (lam t))) t

/-- Characterization of `IsAdjointSchrodingerTrajectory`. -/
@[simp, grind =]
lemma isAdjointSchrodingerTrajectory_iff {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    {dF_adj : ℝ → EuclideanSpace ℂ n → EuclideanSpace ℂ n} {u : ℝ → Fin m → ℝ}
    {ψ_T : EuclideanSpace ℂ n} {T : ℝ} {ψ lam : ℝ → EuclideanSpace ℂ n} :
    IsAdjointSchrodingerTrajectory H₀ H dF_adj u ψ_T T ψ lam ↔
      lam T = inner ℂ ψ_T (ψ T) • ψ_T ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivAt lam
            ((-Complex.I) • (Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H (u t)) (lam t) +
              dF_adj t (lam t))) t :=
  Iff.rfl

/-- A triple `(ψ, λ, u)` is a **Pontryagin extremal** of the QOCP on `[0, T]` if it satisfies the
coupled two-point boundary value optimality system (`\label{sec:PMP}`, eqs. (4a)–(4c)). -/
def IsQocpPontryaginExtremal (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (F : EuclideanSpace ℂ n → EuclideanSpace ℂ n)
    (dF_adj : ℝ → EuclideanSpace ℂ n → EuclideanSpace ℂ n)
    (α : Fin m → ℝ) (ψ₀ ψ_T : EuclideanSpace ℂ n) (T : ℝ)
    (ψ lam : ℝ → EuclideanSpace ℂ n) (u : ℝ → Fin m → ℝ) : Prop :=
  IsSchrodingerTrajectory H₀ H F u ψ₀ T ψ ∧
    IsAdjointSchrodingerTrajectory H₀ H dF_adj u ψ_T T ψ lam ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j,
      α j * u t j = (inner ℂ (lam t) (Matrix.toEuclideanLin (H j) (ψ t))).im

/-- Characterization of `IsQocpPontryaginExtremal`. -/
@[simp, grind =]
lemma isQocpPontryaginExtremal_iff {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    {F : EuclideanSpace ℂ n → EuclideanSpace ℂ n}
    {dF_adj : ℝ → EuclideanSpace ℂ n → EuclideanSpace ℂ n}
    {α : Fin m → ℝ} {ψ₀ ψ_T : EuclideanSpace ℂ n} {T : ℝ}
    {ψ lam : ℝ → EuclideanSpace ℂ n} {u : ℝ → Fin m → ℝ} :
    IsQocpPontryaginExtremal H₀ H F dF_adj α ψ₀ ψ_T T ψ lam u ↔
      IsSchrodingerTrajectory H₀ H F u ψ₀ T ψ ∧
        IsAdjointSchrodingerTrajectory H₀ H dF_adj u ψ_T T ψ lam ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j,
          α j * u t j = (inner ℂ (lam t) (Matrix.toEuclideanLin (H j) (ψ t))).im :=
  Iff.rfl

end PontryaginFramework

/-! ### Section 2.3: Krotov's Iterative Method and Exact Monotonic Descent
(`\label{sec:Krotov}`, eq. (5)) -/

section KrotovMonotoneDescent

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- **Krotov's pointwise control update** (`\label{sec:Krotov}`, Algorithm 1 `\label{alg:Krotov}`,
eq. (5)):
`u_j^{(k+1)}(t) = u_j^{(k)}(t) + (1 / α_j) Im ⟪λ^{(k)}(t), H_j ψ^{(k+1)}(t)⟫`. -/
noncomputable def krotovControlUpdate (α : Fin m → ℝ) (H : Fin m → Matrix n n ℂ)
    (u_old : ℝ → Fin m → ℝ) (lam_old ψ_new : ℝ → EuclideanSpace ℂ n)
    (t : ℝ) (j : Fin m) : ℝ :=
  u_old t j + (1 / α j) * (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im

/-- Pointwise evaluation of `krotovControlUpdate`. -/
@[simp, grind =]
lemma krotovControlUpdate_apply (α : Fin m → ℝ) (H : Fin m → Matrix n n ℂ)
    (u_old : ℝ → Fin m → ℝ) (lam_old ψ_new : ℝ → EuclideanSpace ℂ n)
    (t : ℝ) (j : Fin m) :
    krotovControlUpdate α H u_old lam_old ψ_new t j =
      u_old t j + (1 / α j) * (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im :=
  rfl

/-- A control `u` is a fixed point of `krotovControlUpdate` if and only if the Krotov step
`Im ⟪λ(t), H_j ψ(t)⟫` vanishes identically (`qocpStationaryControl α H lam ψ = 0`). -/
theorem krotovControlUpdate_eq_self_iff {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0)
    (H : Fin m → Matrix n n ℂ) (u : ℝ → Fin m → ℝ) (lam ψ : ℝ → EuclideanSpace ℂ n) :
    krotovControlUpdate α H u lam ψ = u ↔
      ∀ t j, (inner ℂ (lam t) (Matrix.toEuclideanLin (H j) (ψ t))).im = 0 := by
  constructor
  · intro h t j
    have htj := congrFun (congrFun h t) j
    rw [krotovControlUpdate_apply] at htj
    have hzero : (1 / α j) * (inner ℂ (lam t) (Matrix.toEuclideanLin (H j) (ψ t))).im = 0 := by
      linarith
    rcases mul_eq_zero.mp hzero with hinv | him
    · exact absurd hinv (one_div_ne_zero (hα j))
    · exact him
  · intro h
    ext t j
    rw [krotovControlUpdate_apply, h t j, mul_zero, add_zero]

omit [DecidableEq n] in
/-- **Terminal infidelity quadratic identity**: for `λ_T = ⟪ψ_T, ψ₁⟫ • ψ_T`,
`J_T(ψ₂) - J_T(ψ₁) = -Re ⟪λ_T, ψ₂ - ψ₁⟫ - (1 / 2) |⟪ψ_T, ψ₂ - ψ₁⟫|²`. -/
theorem qocpTerminalInfidelity_sub_eq (ψ_T ψ₁ ψ₂ : EuclideanSpace ℂ n) :
    qocpTerminalInfidelity ψ_T ψ₂ - qocpTerminalInfidelity ψ_T ψ₁ =
      -((inner ℂ (inner ℂ ψ_T ψ₁ • ψ_T) (ψ₂ - ψ₁)).re) -
        (1 / 2 : ℝ) * Complex.normSq (inner ℂ ψ_T (ψ₂ - ψ₁)) := by
  rw [qocpTerminalInfidelity_apply, qocpTerminalInfidelity_apply]
  set a := inner ℂ ψ_T ψ₁
  set b := inner ℂ ψ_T (ψ₂ - ψ₁)
  have hab : inner ℂ ψ_T ψ₂ = a + b := by
    have hsplit : ψ₂ = ψ₁ + (ψ₂ - ψ₁) := (add_sub_cancel ψ₁ ψ₂).symm
    conv_lhs => rw [hsplit]
    rw [inner_add_right]
  rw [hab, Complex.normSq_add, inner_smul_left]
  change (1 / 2 : ℝ) * (1 - (Complex.normSq a + Complex.normSq b + 2 * (a * star b).re)) -
      (1 / 2 : ℝ) * (1 - Complex.normSq a) =
    -((star a * b).re) - (1 / 2 : ℝ) * Complex.normSq b
  have hre : (a * star b).re = (star a * b).re := by
    rw [← Complex.conj_re]
    simp [mul_comm]
  rw [hre]
  ring

omit [Fintype n] [DecidableEq n] in
/-- **Pointwise running quadratic identity for Krotov's update**: when
`u_new = u_old + (1 / α) g`,
`(α / 2)(u_new² - u_old²) - (u_new - u_old) g = -(α / 2)(u_new - u_old)² + α u_old (u_new - u_old)`.
-/
theorem krotov_running_quad_identity {α u_old g : ℝ} (hα : α ≠ 0) :
    let u_new := u_old + (1 / α) * g
    (α / 2) * (u_new ^ 2 - u_old ^ 2) - (u_new - u_old) * g =
      -(α / 2) * (u_new - u_old) ^ 2 + α * u_old * (u_new - u_old) := by
  dsimp only
  field_simp [hα]
  ring

/-- **Pointwise derivative of the adjoint-state overlap** `t ↦ Re ⟪λ_old(t), ψ_new(t) - ψ_old(t)⟫_ℂ`
along linear Hermitian forward and adjoint Schrödinger solutions. -/
theorem hasDerivAt_re_inner_adjoint_diff {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    {u_old u_new : ℝ → Fin m → ℝ} {ψ_old lam_old ψ_new : ℝ → EuclideanSpace ℂ n} {t : ℝ}
    (hψ_old : HasDerivAt ψ_old (schrodingerRhs H₀ H 0 (u_old t) (ψ_old t)) t)
    (hlam_old : HasDerivAt lam_old
      ((-Complex.I) • Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H (u_old t)) (lam_old t)) t)
    (hψ_new : HasDerivAt ψ_new (schrodingerRhs H₀ H 0 (u_new t) (ψ_new t)) t) :
    HasDerivAt (fun s ↦ (inner ℂ (lam_old s) (ψ_new s - ψ_old s)).re)
      (∑ j, (u_new t j - u_old t j) *
        (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) t := by
  have hfn : (fun s ↦ (inner ℂ (lam_old s) (ψ_new s - ψ_old s)).re) =
      (fun s ↦ inner ℝ (lam_old s) (ψ_new s - ψ_old s)) := by
    ext s; exact (real_inner_eq_re_complex_inner _ _).symm
  rw [hfn]
  have hdiff_dt := hψ_new.sub hψ_old
  have hinner_dt := hlam_old.inner ℝ hdiff_dt
  have hval : inner ℝ (lam_old t)
        (schrodingerRhs H₀ H 0 (u_new t) (ψ_new t) - schrodingerRhs H₀ H 0 (u_old t) (ψ_old t)) +
      inner ℝ ((-Complex.I) •
        Matrix.toEuclideanLin (qocpTotalHamiltonian H₀ H (u_old t)) (lam_old t))
        (ψ_new t - ψ_old t) =
      ∑ j, (u_new t j - u_old t j) *
        (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im := by
    rw [real_inner_eq_re_complex_inner, real_inner_eq_re_complex_inner,
      schrodingerRhs_apply, schrodingerRhs_apply]
    simp only [Pi.zero_apply, add_zero]
    rw [← smul_sub, re_inner_neg_I_smul_right, re_inner_neg_I_smul_left]
    set Hold := qocpTotalHamiltonian H₀ H (u_old t)
    set Hnew := qocpTotalHamiltonian H₀ H (u_new t)
    have hHold_herm : Hold.IsHermitian := isHermitian_qocpTotalHamiltonian hH₀ hH (u_old t)
    have hsplit : Matrix.toEuclideanLin Hnew (ψ_new t) - Matrix.toEuclideanLin Hold (ψ_old t) =
        Matrix.toEuclideanLin (Hnew - Hold) (ψ_new t) +
          Matrix.toEuclideanLin Hold (ψ_new t - ψ_old t) := by
      rw [map_sub, LinearMap.sub_apply, map_sub]
      abel
    rw [hsplit, inner_add_right, Complex.add_im,
      inner_toEuclideanLin_hermitian_symm hHold_herm (lam_old t) (ψ_new t - ψ_old t)]
    have hHdiff : Hnew - Hold = ∑ j, ((u_new t j - u_old t j : ℝ) : ℂ) • H j := by
      dsimp [Hnew, Hold, qocpTotalHamiltonian]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul]
    rw [hHdiff, map_sum, LinearMap.sum_apply, inner_sum, Complex.im_sum]
    have hsum_eq : ∑ j, (inner ℂ (lam_old t)
          (Matrix.toEuclideanLin (((u_new t j - u_old t j : ℝ) : ℂ) • H j) (ψ_new t))).im =
        ∑ j, (u_new t j - u_old t j) *
          (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hsum_eq]
    ring
  rw [← hval]
  exact hinner_dt

/-- **Exact Krotov cost difference identity** (`\label{sec:Krotov}`, eq. (5)): in the linear
Hermitian setting (`F = 0`), updating `u_new = krotovControlUpdate α H u_old lam_old ψ_new` yields
`J[u_new] - J[u_old] = -(1 / 2) |⟪ψ_T, ψ_new(T) - ψ_old(T)⟫|²`
`- ∑_j (α_j / 2) ∫_0^T |u_new,j - u_old,j|² dt + ∑_j α_j ∫_0^T u_old,j (u_new,j - u_old,j) dt`. -/
theorem krotov_cost_diff_eq {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) {ψ₀ ψ_T : EuclideanSpace ℂ n} {T : ℝ} (hT : 0 ≤ T)
    {u_old u_new : ℝ → Fin m → ℝ} {ψ_old lam_old ψ_new : ℝ → EuclideanSpace ℂ n}
    (hψ_old : IsSchrodingerTrajectory H₀ H 0 u_old ψ₀ T ψ_old)
    (hlam_old : IsAdjointSchrodingerTrajectory H₀ H (fun _ _ ↦ 0) u_old ψ_T T ψ_old lam_old)
    (hψ_new : IsSchrodingerTrajectory H₀ H 0 u_new ψ₀ T ψ_new)
    (hu_new : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j,
      u_new t j = krotovControlUpdate α H u_old lam_old ψ_new t j)
    (hint_u_old : ∀ j, IntervalIntegrable (fun t ↦ (u_old t j) ^ 2) volume 0 T)
    (hint_u_new : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j) ^ 2) volume 0 T)
    (hint_du : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j - u_old t j) ^ 2) volume 0 T)
    (hint_shift : ∀ j, IntervalIntegrable (fun t ↦ u_old t j * (u_new t j - u_old t j)) volume 0 T)
    (hint_cross : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j - u_old t j) *
      (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) volume 0 T) :
    qocpCost ψ_T α T ψ_new u_new - qocpCost ψ_T α T ψ_old u_old =
      -(1 / 2 : ℝ) * Complex.normSq (inner ℂ ψ_T (ψ_new T - ψ_old T)) -
        (∑ j, (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2)) +
        ∑ j, α j * (∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j)) := by
  have hftc : (∫ t in (0 : ℝ)..T, ∑ j, (u_new t j - u_old t j) *
        (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) =
      (inner ℂ (lam_old T) (ψ_new T - ψ_old T)).re -
        (inner ℂ (lam_old 0) (ψ_new 0 - ψ_old 0)).re := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (inner ℂ (lam_old s) (ψ_new s - ψ_old s)).re) ?_ ?_
    · rw [Set.uIcc_of_le hT]
      intro t ht
      have hlam_t := hlam_old.2 t ht
      simp only [add_zero] at hlam_t
      exact hasDerivAt_re_inner_adjoint_diff hH₀ hH (hψ_old.2 t ht) hlam_t (hψ_new.2 t ht)
    · exact intervalIntegrable_finset_sum Finset.univ fun j _ ↦ hint_cross j
  have hzero0 : (inner ℂ (lam_old 0) (ψ_new 0 - ψ_old 0)).re = 0 := by
    rw [hψ_new.1, hψ_old.1, sub_self, inner_zero_right, Complex.zero_re]
  rw [hzero0, sub_zero, hlam_old.1,
    intervalIntegral_finset_sum Finset.univ fun j _ ↦ hint_cross j] at hftc
  have hterm := qocpTerminalInfidelity_sub_eq ψ_T (ψ_old T) (ψ_new T)
  have hrun : ∀ j,
      (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j) ^ 2) -
        (α j / 2) * (∫ t in (0 : ℝ)..T, (u_old t j) ^ 2) -
        (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) *
          (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) =
      -(α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) +
        α j * (∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j)) := by
    intro j
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        (α j / 2) * ((u_new t j) ^ 2 - (u_old t j) ^ 2) -
          (u_new t j - u_old t j) *
            (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im =
        -(α j / 2) * (u_new t j - u_old t j) ^ 2 +
          α j * (u_old t j * (u_new t j - u_old t j)) := by
      intro t ht
      rw [hu_new t ht j]
      have hq := krotov_running_quad_identity (u_old := u_old t j)
        (g := (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) (hα j)
      dsimp [krotovControlUpdate] at hq ⊢
      linarith
    have hint_lhs : (∫ t in (0 : ℝ)..T,
          ((α j / 2) * ((u_new t j) ^ 2 - (u_old t j) ^ 2) -
            (u_new t j - u_old t j) *
              (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im)) =
        ∫ t in (0 : ℝ)..T, (-(α j / 2) * (u_new t j - u_old t j) ^ 2 +
          α j * (u_old t j * (u_new t j - u_old t j))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      exact hpt t ht
    rw [intervalIntegral.integral_sub
        (((hint_u_new j).sub (hint_u_old j)).const_mul (α j / 2)) (hint_cross j),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_u_new j) (hint_u_old j),
      mul_sub,
      intervalIntegral.integral_add
        ((hint_du j).const_mul (-(α j / 2))) ((hint_shift j).const_mul (α j)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_lhs
    exact hint_lhs
  rw [qocpCost_apply, qocpCost_apply]
  have hsum_run : ∑ j, ((α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j) ^ 2) -
        (α j / 2) * (∫ t in (0 : ℝ)..T, (u_old t j) ^ 2) -
        (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) *
          (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im)) =
      ∑ j, (-(α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) +
        α j * (∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j))) :=
    Finset.sum_congr rfl fun j _ ↦ hrun j
  simp_rw [neg_mul] at hsum_run
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hsum_run
  linarith

/-- **Incremental Krotov Monotonic Descent** (`\label{sec:Krotov}`, eq. (5)): for the Krotov
step-regularized functional `J_T(ψ_new(T)) + ∑_j (α_j / 2) ∫_0^T |u_new,j - u_old,j|² dt`
(i.e. eq. (2) with reference control `u_old`), updating `u_new = krotovControlUpdate ...`
unconditionally decreases the objective by
`-(1 / 2) |⟪ψ_T, ψ_new(T) - ψ_old(T)⟫|² - ∑_j (α_j / 2) ∫_0^T |u_new,j - u_old,j|² dt ≤ 0`. -/
theorem krotov_step_cost_descent {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    {α : Fin m → ℝ} (hα : ∀ j, 0 < α j) {ψ₀ ψ_T : EuclideanSpace ℂ n} {T : ℝ} (hT : 0 ≤ T)
    {u_old u_new : ℝ → Fin m → ℝ} {ψ_old lam_old ψ_new : ℝ → EuclideanSpace ℂ n}
    (hψ_old : IsSchrodingerTrajectory H₀ H 0 u_old ψ₀ T ψ_old)
    (hlam_old : IsAdjointSchrodingerTrajectory H₀ H (fun _ _ ↦ 0) u_old ψ_T T ψ_old lam_old)
    (hψ_new : IsSchrodingerTrajectory H₀ H 0 u_new ψ₀ T ψ_new)
    (hu_new : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j,
      u_new t j = krotovControlUpdate α H u_old lam_old ψ_new t j)
    (hint_u_old : ∀ j, IntervalIntegrable (fun t ↦ (u_old t j) ^ 2) volume 0 T)
    (hint_u_new : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j) ^ 2) volume 0 T)
    (hint_du : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j - u_old t j) ^ 2) volume 0 T)
    (hint_shift : ∀ j, IntervalIntegrable (fun t ↦ u_old t j * (u_new t j - u_old t j)) volume 0 T)
    (hint_cross : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j - u_old t j) *
      (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) volume 0 T) :
    qocpTerminalInfidelity ψ_T (ψ_new T) +
        ∑ j, (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) ≤
      qocpTerminalInfidelity ψ_T (ψ_old T) := by
  have hdiff := krotov_cost_diff_eq hH₀ hH (fun j ↦ (hα j).ne') hT hψ_old hlam_old hψ_new hu_new
    hint_u_old hint_u_new hint_du hint_shift hint_cross
  rw [qocpCost_apply, qocpCost_apply] at hdiff
  have hid : ∀ j,
      (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j) ^ 2) -
        (α j / 2) * (∫ t in (0 : ℝ)..T, (u_old t j) ^ 2) -
        α j * (∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j)) =
      (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) := by
    intro j
    have hsq : (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) =
        ((∫ t in (0 : ℝ)..T, (u_new t j) ^ 2) -
          2 * (∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j))) -
          (∫ t in (0 : ℝ)..T, (u_old t j) ^ 2) := by
      have hpt : (fun t ↦ (u_new t j - u_old t j) ^ 2) = fun t ↦
          (u_new t j) ^ 2 - 2 * (u_old t j * (u_new t j - u_old t j)) - (u_old t j) ^ 2 := by
        ext t; ring
      rw [hpt, intervalIntegral.integral_sub
          ((hint_u_new j).sub ((hint_shift j).const_mul 2)) (hint_u_old j),
        intervalIntegral.integral_sub (hint_u_new j) ((hint_shift j).const_mul 2),
        intervalIntegral.integral_const_mul]
    rw [hsq]
    ring
  have h1 : 0 ≤ (1 / 2 : ℝ) * Complex.normSq (inner ℂ ψ_T (ψ_new T - ψ_old T)) :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have h2 : 0 ≤ ∑ j, (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hα j).le zero_le_two)
      (intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _)
  have hsum_id : (∑ j, (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j) ^ 2)) -
        (∑ j, (α j / 2) * (∫ t in (0 : ℝ)..T, (u_old t j) ^ 2)) -
        (∑ j, α j * (∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j))) =
      ∑ j, (α j / 2) * (∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hid j
  linarith

/-- **Krotov Monotonic Descent for `qocpCost`** (`\label{sec:Krotov}`, eq. (5)): when `u_old = 0`
(or more generally when the reference-shift cross term is bounded by the quadratic descent terms),
`qocpCost ψ_T α T ψ_new u_new ≤ qocpCost ψ_T α T ψ_old u_old`. -/
theorem krotov_monotone_descent {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    {α : Fin m → ℝ} (hα : ∀ j, 0 < α j) {ψ₀ ψ_T : EuclideanSpace ℂ n} {T : ℝ} (hT : 0 ≤ T)
    {u_old u_new : ℝ → Fin m → ℝ} {ψ_old lam_old ψ_new : ℝ → EuclideanSpace ℂ n}
    (hψ_old : IsSchrodingerTrajectory H₀ H 0 u_old ψ₀ T ψ_old)
    (hlam_old : IsAdjointSchrodingerTrajectory H₀ H (fun _ _ ↦ 0) u_old ψ_T T ψ_old lam_old)
    (hψ_new : IsSchrodingerTrajectory H₀ H 0 u_new ψ₀ T ψ_new)
    (hu_new : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j,
      u_new t j = krotovControlUpdate α H u_old lam_old ψ_new t j)
    (hint_u_old : ∀ j, IntervalIntegrable (fun t ↦ (u_old t j) ^ 2) volume 0 T)
    (hint_u_new : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j) ^ 2) volume 0 T)
    (hint_du : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j - u_old t j) ^ 2) volume 0 T)
    (hint_shift : ∀ j, IntervalIntegrable (fun t ↦ u_old t j * (u_new t j - u_old t j)) volume 0 T)
    (hint_cross : ∀ j, IntervalIntegrable (fun t ↦ (u_new t j - u_old t j) *
      (inner ℂ (lam_old t) (Matrix.toEuclideanLin (H j) (ψ_new t))).im) volume 0 T)
    (hbound : ∑ j, α j * ∫ t in (0 : ℝ)..T, u_old t j * (u_new t j - u_old t j) ≤
      (1 / 2 : ℝ) * Complex.normSq (inner ℂ ψ_T (ψ_new T - ψ_old T)) +
        ∑ j, (α j / 2) * ∫ t in (0 : ℝ)..T, (u_new t j - u_old t j) ^ 2) :
    qocpCost ψ_T α T ψ_new u_new ≤ qocpCost ψ_T α T ψ_old u_old := by
  have hdiff := krotov_cost_diff_eq hH₀ hH (fun j ↦ (hα j).ne') hT hψ_old hlam_old hψ_new hu_new
    hint_u_old hint_u_new hint_du hint_shift hint_cross
  linarith

end KrotovMonotoneDescent

/-! ### Section 4.1 & 4.2: CF–Cayley Krotov Algorithm and Driven Optical Lattice -/
section CfcKrotovAndExample1
/-- First 2-point Gauss–Legendre node `c₁ = 1 / 2 - √3 / 6` on `[0, 1]`. -/
noncomputable def cfcNode1 : ℝ := 1 / 2 - Real.sqrt 3 / 6
/-- Second 2-point Gauss–Legendre node `c₂ = 1 / 2 + √3 / 6` on `[0, 1]`. -/
noncomputable def cfcNode2 : ℝ := 1 / 2 + Real.sqrt 3 / 6
/-- Symmetry of the two Gauss–Legendre nodes: `c₁ + c₂ = 1`. -/
theorem cfcNode1_add_cfcNode2 : cfcNode1 + cfcNode2 = 1 := by dsimp [cfcNode1, cfcNode2]; ring
/-- Primary stage weight `α₁₁ = 2^(1/3) / 3 + 2^(2/3) / 6 + 2 / 3`. -/
noncomputable def cfcAlpha11 : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 3) / 3 + (2 : ℝ) ^ ((2 : ℝ) / 3) / 6 + 2 / 3
/-- Stage weight `α₁₂ = α₁₁ - α₁₁²`. -/
noncomputable def cfcAlpha12 : ℝ := cfcAlpha11 - cfcAlpha11 ^ 2
/-- Stage weight `α₂₁ = 1 - 2 α₁₁`. -/
noncomputable def cfcAlpha21 : ℝ := 1 - 2 * cfcAlpha11
/-- Stage weight `α₂₂ = 0`. -/
noncomputable def cfcAlpha22 : ℝ := 0
/-- Stage weight `α₃₁ = α₁₁`. -/
noncomputable def cfcAlpha31 : ℝ := cfcAlpha11
/-- Stage weight `α₃₂ = -α₁₂`. -/
noncomputable def cfcAlpha32 : ℝ := -cfcAlpha12
/-- Consistency condition: first-node stage weights sum to `1`. -/
theorem cfcAlpha_col1_sum : cfcAlpha11 + cfcAlpha21 + cfcAlpha31 = 1 := by
  dsimp [cfcAlpha21, cfcAlpha31]; ring
/-- Consistency condition: second-node stage weights sum to `0`. -/
theorem cfcAlpha_col2_sum : cfcAlpha12 + cfcAlpha22 + cfcAlpha32 = 0 := by
  dsimp [cfcAlpha22, cfcAlpha32]; ring

section CfcPropagator
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- First raw-node stage generator `δt (α₁₁ A(t + c₁ δt) + α₁₂ A(t + c₂ δt))`. -/
noncomputable def cfcStageOp1 (A : ℝ → Matrix n n ℂ) (t dt : ℝ) : Matrix n n ℂ :=
  ((dt * cfcAlpha11 : ℝ) : ℂ) • A (t + cfcNode1 * dt) +
    ((dt * cfcAlpha12 : ℝ) : ℂ) • A (t + cfcNode2 * dt)
/-- Second raw-node stage generator `δt (α₂₁ A(t + c₁ δt) + α₂₂ A(t + c₂ δt))`. -/
noncomputable def cfcStageOp2 (A : ℝ → Matrix n n ℂ) (t dt : ℝ) : Matrix n n ℂ :=
  ((dt * cfcAlpha21 : ℝ) : ℂ) • A (t + cfcNode1 * dt) +
    ((dt * cfcAlpha22 : ℝ) : ℂ) • A (t + cfcNode2 * dt)
/-- Third raw-node stage generator `δt (α₃₁ A(t + c₁ δt) + α₃₂ A(t + c₂ δt))`. -/
noncomputable def cfcStageOp3 (A : ℝ → Matrix n n ℂ) (t dt : ℝ) : Matrix n n ℂ :=
  ((dt * cfcAlpha31 : ℝ) : ℂ) • A (t + cfcNode1 * dt) +
    ((dt * cfcAlpha32 : ℝ) : ℂ) • A (t + cfcNode2 * dt)
/-- Raw-node 3-stage CF–Cayley propagator (raw-node variant in `## Formalization Notes` Item 2). -/
noncomputable def cfcPropagator3 (A : ℝ → Matrix n n ℂ) (t dt : ℝ) : Matrix n n ℂ :=
  cayleyNeg (cfcStageOp1 A t dt) * cayleyNeg (cfcStageOp2 A t dt) * cayleyNeg (cfcStageOp3 A t dt)
/-- Definitional unfolding of `cfcPropagator3`. -/
lemma cfcPropagator3_def (A : ℝ → Matrix n n ℂ) (t dt : ℝ) :
    cfcPropagator3 A t dt = cayleyNeg (cfcStageOp1 A t dt) * cayleyNeg (cfcStageOp2 A t dt) *
      cayleyNeg (cfcStageOp3 A t dt) := rfl
/-- Exact unitarity of `cfcPropagator3` when `A(s)` is skew-Hermitian for all `s`. -/
theorem IsSkewHermitian.cfcPropagator3_mem_unitaryGroup {A : ℝ → Matrix n n ℂ}
    (hA : ∀ s, IsSkewHermitian (A s)) (t dt : ℝ) :
    cfcPropagator3 A t dt ∈ Matrix.unitaryGroup n ℂ := by
  have h1 : IsSkewHermitian (cfcStageOp1 A t dt) := ((hA _).smul_real _).add ((hA _).smul_real _)
  have h2 : IsSkewHermitian (cfcStageOp2 A t dt) := ((hA _).smul_real _).add ((hA _).smul_real _)
  have h3 : IsSkewHermitian (cfcStageOp3 A t dt) := ((hA _).smul_real _).add ((hA _).smul_real _)
  rw [cfcPropagator3_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1.cayleyNeg_mem_unitaryGroup
    h2.cayleyNeg_mem_unitaryGroup) h3.cayleyNeg_mem_unitaryGroup
/-- Any unitary matrix acting on `EuclideanSpace ℂ n` preserves the Euclidean norm exactly. -/
theorem norm_toEuclideanLin_eq_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have h := (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩).norm_map ψ
  rwa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] at h

variable {m : ℕ}
/-- Forward propagation step using the 4th-order Legendre-moment CF–Cayley propagator. -/
noncomputable def krotovCfcForwardStep (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (u : ℝ → Fin m → ℝ) (t dt : ℝ) (ψ : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  let A : ℝ → Matrix n n ℂ := fun s ↦ (-Complex.I) • qocpTotalHamiltonian H₀ H (u s)
  Matrix.toEuclideanLin (cfcPropagator3Pos (glMoment1 A t dt) (glMoment2 A t dt)) ψ
/-- Backward propagation step using the 4th-order Legendre-moment CF–Cayley propagator. -/
noncomputable def krotovCfcBackwardStep (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (u : ℝ → Fin m → ℝ) (t dt : ℝ) (lam : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  let A : ℝ → Matrix n n ℂ := fun s ↦ (-Complex.I) • qocpTotalHamiltonian H₀ H (u s)
  Matrix.toEuclideanLin
    (cfcPropagator3Pos (glMoment1 A (t + dt) (-dt)) (glMoment2 A (t + dt) (-dt))) lam
/-- Exact discrete norm conservation for a CF–Cayley forward step when `H₀, H j` are Hermitian. -/
theorem norm_krotovCfcForwardStep {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (u : ℝ → Fin m → ℝ) (t dt : ℝ) (ψ : EuclideanSpace ℂ n) :
    ‖krotovCfcForwardStep H₀ H u t dt ψ‖ = ‖ψ‖ := by
  have hA := fun s ↦ isSkewHermitian_neg_I_smul_qocpTotalHamiltonian hH₀ hH (u s)
  exact norm_toEuclideanLin_eq_of_mem_unitaryGroup (cfcPropagator3Pos_mem_unitaryGroup
    (glMoment1_isSkewHermitian (hA _) (hA _)) (glMoment2_isSkewHermitian (hA _) (hA _))) ψ
/-- Exact discrete norm conservation for a CF–Cayley backward step when `H₀, H j` are Hermitian. -/
theorem norm_krotovCfcBackwardStep {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (u : ℝ → Fin m → ℝ) (t dt : ℝ) (lam : EuclideanSpace ℂ n) :
    ‖krotovCfcBackwardStep H₀ H u t dt lam‖ = ‖lam‖ := by
  have hA := fun s ↦ isSkewHermitian_neg_I_smul_qocpTotalHamiltonian hH₀ hH (u s)
  exact norm_toEuclideanLin_eq_of_mem_unitaryGroup (cfcPropagator3Pos_mem_unitaryGroup
    (glMoment1_isSkewHermitian (hA _) (hA _)) (glMoment2_isSkewHermitian (hA _) (hA _))) lam
/-- Discrete forward CF–Cayley trajectory `{ψ_k}_{k ≥ 0}` on a uniform time grid `t_k = k δt`. -/
noncomputable def cfcForwardGrid (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (u : ℝ → Fin m → ℝ) (dt : ℝ) (ψ₀ : EuclideanSpace ℂ n) : ℕ → EuclideanSpace ℂ n
  | 0 => ψ₀
  | k + 1 => krotovCfcForwardStep H₀ H u ((k : ℝ) * dt) dt (cfcForwardGrid H₀ H u dt ψ₀ k)
/-- Discrete backward CF–Cayley trajectory `{λ_k}_{k ≤ N}` on `N` steps of size `dt`. -/
noncomputable def cfcBackwardGrid (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (u : ℝ → Fin m → ℝ) (dt : ℝ) (lamT : EuclideanSpace ℂ n) (N : ℕ) : ℕ → EuclideanSpace ℂ n
  | 0 => lamT
  | r + 1 => krotovCfcBackwardStep H₀ H u (((N : ℝ) - ((r + 1 : ℕ) : ℝ)) * dt) dt
      (cfcBackwardGrid H₀ H u dt lamT N r)
/-- Exact discrete norm conservation along the forward CF–Cayley trajectory. -/
theorem norm_cfcForwardGrid {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (u : ℝ → Fin m → ℝ) (dt : ℝ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    ‖cfcForwardGrid H₀ H u dt ψ₀ k‖ = ‖ψ₀‖ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cfcForwardGrid]; rw [norm_krotovCfcForwardStep hH₀ hH, ih]
/-- Exact discrete norm conservation along the backward CF–Cayley trajectory. -/
theorem norm_cfcBackwardGrid {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (u : ℝ → Fin m → ℝ) (dt : ℝ) (lamT : EuclideanSpace ℂ n) (N r : ℕ) :
    ‖cfcBackwardGrid H₀ H u dt lamT N r‖ = ‖lamT‖ := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [cfcBackwardGrid]; rw [norm_krotovCfcBackwardStep hH₀ hH, ih]
/-- Sequential forward state propagation for one Krotov–CFC iteration (`Algorithm 3`). -/
noncomputable def krotovCfcSeqState (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (α : Fin m → ℝ) (u_old : ℝ → Fin m → ℝ) (dt : ℝ) (ψ₀ : EuclideanSpace ℂ n) {N : ℕ}
    (lam_old : Fin (N + 1) → EuclideanSpace ℂ n) : (k : ℕ) → k ≤ N → EuclideanSpace ℂ n
  | 0, _ => ψ₀
  | k + 1, hk =>
    let ψ_k := krotovCfcSeqState H₀ H α u_old dt ψ₀ lam_old k (Nat.le_of_succ_le hk)
    let lam_k := lam_old ⟨k, Nat.lt_succ_of_lt hk⟩
    let u_step : ℝ → Fin m → ℝ := fun s j ↦
      u_old s j + (1 / α j) * (inner ℂ lam_k (Matrix.toEuclideanLin (H j) ψ_k)).im
    krotovCfcForwardStep H₀ H u_step ((k : ℝ) * dt) dt ψ_k
/-- Exact discrete norm conservation along the sequential Krotov–CFC forward pass. -/
theorem norm_krotovCfcSeqState {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (α : Fin m → ℝ) (u_old : ℝ → Fin m → ℝ) (dt : ℝ) (ψ₀ : EuclideanSpace ℂ n) {N : ℕ}
    (lam_old : Fin (N + 1) → EuclideanSpace ℂ n) (k : ℕ) (hk : k ≤ N) :
    ‖krotovCfcSeqState H₀ H α u_old dt ψ₀ lam_old k hk‖ = ‖ψ₀‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [krotovCfcSeqState]; rw [norm_krotovCfcForwardStep hH₀ hH, ih (Nat.le_of_succ_le hk)]
/-- One complete iteration of Krotov's algorithm with CF–Cayley propagation (`Algorithm 3`) on
`Fin (N + 1)`: returns `(ψ_old, lam_old, ψ_new, u_new)` with sequential forward update. -/
noncomputable def krotovCfcIterStep (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (α : Fin m → ℝ) (ψ₀ ψ_T : EuclideanSpace ℂ n) (N : ℕ) (dt : ℝ) (u_old : ℝ → Fin m → ℝ) :
    (Fin (N + 1) → EuclideanSpace ℂ n) × (Fin (N + 1) → EuclideanSpace ℂ n) ×
      (Fin (N + 1) → EuclideanSpace ℂ n) × (Fin (N + 1) → Fin m → ℝ) :=
  let ψ_old : Fin (N + 1) → EuclideanSpace ℂ n := fun k ↦ cfcForwardGrid H₀ H u_old dt ψ₀ k.1
  let lamT := inner ℂ ψ_T (ψ_old (Fin.last N)) • ψ_T
  let lam_old : Fin (N + 1) → EuclideanSpace ℂ n :=
    fun k ↦ cfcBackwardGrid H₀ H u_old dt lamT N (N - k.1)
  let ψ_new : Fin (N + 1) → EuclideanSpace ℂ n :=
    fun k ↦ krotovCfcSeqState H₀ H α u_old dt ψ₀ lam_old k.1 (Nat.le_of_lt_succ k.2)
  let u_new : Fin (N + 1) → Fin m → ℝ := fun k j ↦
    u_old ((k.1 : ℝ) * dt) j +
      (1 / α j) * (inner ℂ (lam_old k) (Matrix.toEuclideanLin (H j) (ψ_new k))).im
  (ψ_old, lam_old, ψ_new, u_new)
/-- Discrete unitarity and norm preservation of Krotov–CFC iterations (`Algorithm 3`). -/
theorem krotovCfcIterStep_norm_preserved {H₀ : Matrix n n ℂ} {H : Fin m → Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ j, (H j).IsHermitian)
    (α : Fin m → ℝ) (ψ₀ ψ_T : EuclideanSpace ℂ n) (N : ℕ) (dt : ℝ)
    (u_old : ℝ → Fin m → ℝ) (k : Fin (N + 1)) :
    let res := krotovCfcIterStep H₀ H α ψ₀ ψ_T N dt u_old
    ‖res.1 k‖ = ‖ψ₀‖ ∧ ‖res.2.2.1 k‖ = ‖ψ₀‖ ∧
      ‖res.2.1 k‖ = ‖inner ℂ ψ_T (res.1 (Fin.last N)) • ψ_T‖ := by
  dsimp only [krotovCfcIterStep]
  exact ⟨norm_cfcForwardGrid hH₀ hH u_old dt ψ₀ k.1,
    norm_krotovCfcSeqState hH₀ hH α u_old dt ψ₀ _ k.1 (Nat.le_of_lt_succ k.2),
    norm_cfcBackwardGrid hH₀ hH u_old dt _ N (N - k.1)⟩
/-- Sequential control update identity for `krotovCfcIterStep` at grid point `k` and channel `j`. -/
theorem krotovCfcIterStep_control_eq (H₀ : Matrix n n ℂ) (H : Fin m → Matrix n n ℂ)
    (α : Fin m → ℝ) (ψ₀ ψ_T : EuclideanSpace ℂ n) (N : ℕ) (dt : ℝ)
    (u_old : ℝ → Fin m → ℝ) (k : Fin (N + 1)) (j : Fin m) :
    let res := krotovCfcIterStep H₀ H α ψ₀ ψ_T N dt u_old
    res.2.2.2 k j = u_old ((k.1 : ℝ) * dt) j +
      (1 / α j) * (inner ℂ (res.2.1 k) (Matrix.toEuclideanLin (H j) (res.2.2.1 k))).im := rfl
end CfcPropagator

/-! #### Example 1: Trapped Cold Atoms in a Driven Optical Lattice -/
section OpticalLatticeExample
/-- Combined optical-lattice and harmonic-trapping potential `V(x)`. -/
noncomputable def opticalLatticePotential (V₀ d mass ω_T x : ℝ) : ℝ :=
  V₀ * (Real.sin (Real.pi * x / d)) ^ 2 + mass * ω_T ^ 2 * x ^ 2 / 2
/-- Harmonic trapping control potential `W(x) = (1 / 2) m ω_T² x²`. -/
noncomputable def harmonicTrapPotential (mass ω_T x : ℝ) : ℝ := mass * ω_T ^ 2 * x ^ 2 / 2
section OpticalLatticeMatrices
variable {n : Type*} [DecidableEq n]
/-- Spatial drift Hamiltonian `-Δ + V(x)` on a discrete grid `x : n → ℝ`. -/
noncomputable def opticalLatticeDriftHamiltonian (T_kin : Matrix n n ℂ) (x : n → ℝ)
    (V₀ d mass ω_T : ℝ) : Matrix n n ℂ :=
  T_kin + Matrix.diagonal (fun i ↦ (opticalLatticePotential V₀ d mass ω_T (x i) : ℂ))
/-- Spatial control Hamiltonian `W(x)` on a discrete grid `x : n → ℝ`. -/
noncomputable def harmonicTrapControlHamiltonian (x : n → ℝ) (mass ω_T : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i ↦ (harmonicTrapPotential mass ω_T (x i) : ℂ))
/-- Full driven optical-lattice Hamiltonian `H(u) = -Δ + V(x) + u W(x)`. -/
noncomputable def opticalLatticeHamiltonian (T_kin : Matrix n n ℂ) (x : n → ℝ)
    (V₀ d mass ω_T u : ℝ) : Matrix n n ℂ :=
  opticalLatticeDriftHamiltonian T_kin x V₀ d mass ω_T +
    (u : ℂ) • harmonicTrapControlHamiltonian x mass ω_T
/-- `opticalLatticeHamiltonian` is a 1-channel instance (`m = 1`) of `qocpTotalHamiltonian`. -/
theorem opticalLatticeHamiltonian_eq_qocpTotalHamiltonian (T_kin : Matrix n n ℂ) (x : n → ℝ)
    (V₀ d mass ω_T u : ℝ) :
    opticalLatticeHamiltonian T_kin x V₀ d mass ω_T u =
      qocpTotalHamiltonian (opticalLatticeDriftHamiltonian T_kin x V₀ d mass ω_T)
        (fun _ : Fin 1 ↦ harmonicTrapControlHamiltonian x mass ω_T) (fun _ ↦ u) := by
  simp [opticalLatticeHamiltonian, qocpTotalHamiltonian]
private lemma isHermitian_diagonal_ofReal (f : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (f i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
/-- The optical-lattice drift Hamiltonian `-Δ + V(x)` is Hermitian whenever `T_kin` is Hermitian. -/
theorem isHermitian_opticalLatticeDriftHamiltonian {T_kin : Matrix n n ℂ}
    (hT : T_kin.IsHermitian) (x : n → ℝ) (V₀ d mass ω_T : ℝ) :
    (opticalLatticeDriftHamiltonian T_kin x V₀ d mass ω_T).IsHermitian :=
  hT.add (isHermitian_diagonal_ofReal _)
/-- The harmonic-trap control Hamiltonian `W(x)` is Hermitian. -/
theorem isHermitian_harmonicTrapControlHamiltonian (x : n → ℝ) (mass ω_T : ℝ) :
    (harmonicTrapControlHamiltonian x mass ω_T).IsHermitian := isHermitian_diagonal_ofReal _
/-- The full driven optical-lattice Hamiltonian `-Δ + V(x) + u W(x)` is Hermitian. -/
theorem isHermitian_opticalLatticeHamiltonian {T_kin : Matrix n n ℂ}
    (hT : T_kin.IsHermitian) (x : n → ℝ) (V₀ d mass ω_T u : ℝ) :
    (opticalLatticeHamiltonian T_kin x V₀ d mass ω_T u).IsHermitian := by
  rw [opticalLatticeHamiltonian_eq_qocpTotalHamiltonian]
  exact isHermitian_qocpTotalHamiltonian
    (isHermitian_opticalLatticeDriftHamiltonian hT x V₀ d mass ω_T)
    (fun _ ↦ isHermitian_harmonicTrapControlHamiltonian x mass ω_T) _
/-- The 3-stage CF–Cayley propagator preserves `‖ψ‖` for the driven optical-lattice system. -/
theorem norm_krotovCfcForwardStep_opticalLattice [Fintype n] {T_kin : Matrix n n ℂ}
    (hT : T_kin.IsHermitian) (x : n → ℝ) (V₀ d mass ω_T : ℝ)
    (u : ℝ → ℝ) (t dt : ℝ) (ψ : EuclideanSpace ℂ n) :
    ‖krotovCfcForwardStep (opticalLatticeDriftHamiltonian T_kin x V₀ d mass ω_T)
      (fun _ : Fin 1 ↦ harmonicTrapControlHamiltonian x mass ω_T)
      (fun s _ ↦ u s) t dt ψ‖ = ‖ψ‖ :=
  norm_krotovCfcForwardStep (isHermitian_opticalLatticeDriftHamiltonian hT x V₀ d mass ω_T)
    (fun _ ↦ isHermitian_harmonicTrapControlHamiltonian x mass ω_T) (fun s _ ↦ u s) t dt ψ
end OpticalLatticeMatrices
end OpticalLatticeExample
end CfcKrotovAndExample1

/-! ### Appendix A.3: Derivative-Regularized Cost Functional -/
section AlternativeCostFunctional
section H1Cost
variable {n : Type*} [Fintype n]
/-- The `H¹`-regularized QOCP cost functional `J_T(ψ(T)) + (α / 2) ∫_0^T |u̇(t)|² dt`. -/
noncomputable def h1RegularizedCost (ψ_T : EuclideanSpace ℂ n) (α T : ℝ)
    (ψT : EuclideanSpace ℂ n) (du : ℝ → ℝ) : ℝ :=
  qocpTerminalInfidelity ψ_T ψT + (α / 2) * ∫ t in (0 : ℝ)..T, (du t) ^ 2
/-- Pointwise evaluation of `h1RegularizedCost`. -/
@[simp, grind =]
lemma h1RegularizedCost_apply (ψ_T : EuclideanSpace ℂ n) (α T : ℝ)
    (ψT : EuclideanSpace ℂ n) (du : ℝ → ℝ) :
    h1RegularizedCost ψ_T α T ψT du =
      qocpTerminalInfidelity ψ_T ψT + (α / 2) * ∫ t in (0 : ℝ)..T, (du t) ^ 2 := rfl
/-- Nonnegativity of `h1RegularizedCost` when `0 ≤ T`, `0 ≤ α`, `‖ψ_T‖ ≤ 1`, and `‖ψT‖ ≤ 1`. -/
theorem h1RegularizedCost_nonneg {ψ_T ψT : EuclideanSpace ℂ n} {α T : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hψT : ‖ψ_T‖ ≤ 1) (hψ : ‖ψT‖ ≤ 1) (du : ℝ → ℝ) :
    0 ≤ h1RegularizedCost ψ_T α T ψT du := by
  rw [h1RegularizedCost_apply]
  have h1 := qocpTerminalInfidelity_nonneg hψT hψ
  have h2 : 0 ≤ (α / 2) * ∫ t in (0 : ℝ)..T, (du t) ^ 2 :=
    mul_nonneg (div_nonneg hα zero_le_two)
      (intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (du t))
  linarith
end H1Cost
/-- Integration by parts for the `H¹` control-derivative penalty with `δu(0) = δu(T) = 0`. -/
theorem h1_penalty_ibp {α T : ℝ} (hT : 0 ≤ T) {du ddu δu dδu : ℝ → ℝ}
    (hdu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt du (ddu t) t)
    (hδu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δu (dδu t) t)
    (hδu0 : δu 0 = 0) (hδuT : δu T = 0)
    (hint1 : IntervalIntegrable (fun t ↦ ddu t * δu t) volume 0 T)
    (hint2 : IntervalIntegrable (fun t ↦ du t * dδu t) volume 0 T) :
    α * ∫ t in (0 : ℝ)..T, du t * dδu t = -α * ∫ t in (0 : ℝ)..T, ddu t * δu t := by
  have hprod : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ du s * δu s) (ddu t * δu t + du t * dδu t) t := by
    rw [Set.uIcc_of_le hT]; exact fun t ht ↦ (hdu t ht).mul (hδu t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [hδu0, hδuT, mul_zero, mul_zero, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  have heq : ∫ t in (0 : ℝ)..T, du t * dδu t = -(∫ t in (0 : ℝ)..T, ddu t * δu t) := by linarith
  rw [heq]; ring
section EulerLagrangeH1
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Euler–Lagrange stationarity sufficiency: if `-u''(t) = (1 / α) Im ⟪λ(t), ∂_u H ψ(t)⟫` on
`[0, T]`, then the first variation vanishes for every admissible `δu` with `δu(0) = δu(T) = 0`. -/
theorem h1RegularizedCost_eulerLagrange_suff {α T : ℝ} (hT : 0 ≤ T) (hα : α ≠ 0)
    {du ddu δu dδu : ℝ → ℝ} {dH : ℝ → Matrix n n ℂ} {ψ lam : ℝ → EuclideanSpace ℂ n}
    (hdu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt du (ddu t) t)
    (hδu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δu (dδu t) t)
    (hδu0 : δu 0 = 0) (hδuT : δu T = 0)
    (hint1 : IntervalIntegrable (fun t ↦ ddu t * δu t) volume 0 T)
    (hint2 : IntervalIntegrable (fun t ↦ du t * dδu t) volume 0 T)
    (hint3 : IntervalIntegrable (fun t ↦
      (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im * δu t) volume 0 T)
    (hel : ∀ t ∈ Set.Icc (0 : ℝ) T,
      -ddu t = (1 / α) * (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im) :
    α * (∫ t in (0 : ℝ)..T, du t * dδu t) -
      (∫ t in (0 : ℝ)..T,
        (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im * δu t) = 0 := by
  have hibp := h1_penalty_ibp (α := α) hT hdu hδu hδu0 hδuT hint1 hint2
  rw [hibp, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint1.const_mul (-α)) hint3]
  have hzero : ∫ t in (0 : ℝ)..T,
      ((-α) * (ddu t * δu t) -
        (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im * δu t) =
      ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have hpt : (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im = -α * ddu t := by
      have h1 := hel t ht; field_simp [hα] at h1; linarith
    rw [hpt]; ring
  rw [hzero, intervalIntegral.integral_zero]
private lemma not_mem_Icc_of_mem_union {a b s : ℝ} (hs : s ∈ Set.Iio a ∪ Set.Ioi b) :
    s ∉ Set.Icc a b := fun h ↦ hs.elim (fun hlt ↦ not_le.mpr hlt h.1) (fun hgt ↦ not_le.mpr hgt h.2)
private lemma eq_endpoints_of_not_Ioo_not_out {a b t : ℝ} (h1 : ¬(a < t ∧ t < b))
    (h2 : ¬(t < a ∨ b < t)) : t = a ∨ t = b :=
  (eq_or_ne t a).imp_right fun hta ↦ le_antisymm (le_of_not_gt fun h ↦ h2 (Or.inr h))
    (le_of_not_gt fun h ↦ h1 ⟨lt_of_le_of_ne (le_of_not_gt fun h' ↦ h2 (Or.inl h')) hta.symm, h⟩)
private lemma continuous_ite_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a = 0) (hb : f b = 0) :
    Continuous (fun t ↦ if t ∈ Set.Icc a b then f t else 0) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases h1 : a < t ∧ t < b
  · exact hf.continuousAt.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h1.1 h1.2)
      fun s hs ↦ by simp [Set.mem_Icc, hs.1.le, hs.2.le])
  · by_cases h2 : t < a ∨ b < t
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventuallyEq_of_mem
        ((isOpen_Iio.union isOpen_Ioi).mem_nhds h2)
        fun s hs ↦ by simp [not_mem_Icc_of_mem_union hs])
    · have ht0 : f t = 0 := (eq_endpoints_of_not_Ioo_not_out h1 h2).elim (· ▸ ha) (· ▸ hb)
      have hval : (if t ∈ Set.Icc a b then f t else 0) = 0 := by split_ifs <;> simp [ht0]
      rw [ContinuousAt, hval, tendsto_zero_iff_norm_tendsto_zero]
      have htn := (hf.continuousAt (x := t)).norm.tendsto
      exact squeeze_zero (g := fun s ↦ ‖f s‖) (fun _ ↦ norm_nonneg _)
        (fun s ↦ by split_ifs <;> simp) (by simpa [ht0] using htn)
private lemma hasDerivAt_polyBump {a b : ℝ} (t : ℝ) :
    HasDerivAt (fun s ↦ if s ∈ Set.Icc a b then ((s - a) * (b - s)) ^ 2 else 0)
      (if t ∈ Set.Icc a b then 2 * ((t - a) * (b - t)) * ((b - t) - (t - a)) else 0) t := by
  let p : ℝ → ℝ := fun s ↦ ((s - a) * (b - s)) ^ 2
  let dp : ℝ → ℝ := fun s ↦ 2 * ((s - a) * (b - s)) * ((b - s) - (s - a))
  have hp : ∀ s, HasDerivAt p (dp s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ (u - a) * (b - u)) (1 * (b - s) + (s - a) * (0 - 1)) s :=
      ((hasDerivAt_id s).sub_const a).mul ((hasDerivAt_const s b).sub (hasDerivAt_id s))
    convert h1.pow 2 using 1; simp only [dp]; ring
  by_cases h1 : a < t ∧ t < b
  · have heq : (fun s ↦ if s ∈ Set.Icc a b then p s else 0) =ᶠ[𝓝 t] p :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds h1.1 h1.2)
        fun s hs ↦ by simp [Set.mem_Icc, hs.1.le, hs.2.le]
    simpa [Set.mem_Icc, h1.1.le, h1.2.le] using (hp t).congr_of_eventuallyEq heq
  · by_cases h2 : t < a ∨ b < t
    · have heq : (fun s ↦ if s ∈ Set.Icc a b then p s else 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem ((isOpen_Iio.union isOpen_Ioi).mem_nhds h2)
          fun s hs ↦ by simp [not_mem_Icc_of_mem_union hs]
      simpa [not_mem_Icc_of_mem_union h2] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have htb := eq_endpoints_of_not_Ioo_not_out h1 h2
      have hpt : p t = 0 := by rcases htb with rfl | rfl <;> simp [p]
      have hdpt : dp t = 0 := by rcases htb with rfl | rfl <;> simp [dp]
      have hdt : (if t ∈ Set.Icc a b then dp t else 0) = 0 := by split_ifs <;> simp [hdpt]
      have hft : (if t ∈ Set.Icc a b then p t else 0) = 0 := by split_ifs <;> simp [hpt]
      rw [hdt, hasDerivAt_iff_isLittleO]
      have ho : (fun s ↦ p s) =o[𝓝 t] fun s ↦ s - t := by
        simpa [hpt, hdpt] using hasDerivAt_iff_isLittleO.mp (hp t)
      have hO : (fun s ↦ (if s ∈ Set.Icc a b then p s else 0) -
          (if t ∈ Set.Icc a b then p t else 0) - (s - t) • (0 : ℝ)) =O[𝓝 t] p :=
        Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun s ↦ by
          rw [hft, smul_zero, sub_zero, sub_zero, one_mul]; split_ifs <;> simp)
      exact hO.trans_isLittleO ho

/-- Euler–Lagrange stationarity necessity: if `0 < T`, `α ≠ 0`, `du` has continuous derivative
`ddu` on `[0, T]`, `Im ⟪λ(t), ∂_u H(u(t)) ψ(t)⟫` is continuous on `[0, T]`, and the first variation
vanishes for every `C¹` variation `δu` with `δu(0) = δu(T) = 0`, then
`-u''(t) = (1 / α) Im ⟪λ(t), ∂_u H(u(t)) ψ(t)⟫` holds on `[0, T]`. -/
theorem h1RegularizedCost_eulerLagrange_nec {α T : ℝ} (hT : 0 < T) (hα : α ≠ 0)
    {du ddu : ℝ → ℝ} {dH : ℝ → Matrix n n ℂ} {ψ lam : ℝ → EuclideanSpace ℂ n}
    (hdu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt du (ddu t) t)
    (hddu_cont : ContinuousOn ddu (Set.Icc (0 : ℝ) T))
    (hg_cont : ContinuousOn
      (fun t ↦ (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im) (Set.Icc (0 : ℝ) T))
    (hstat : ∀ δu dδu : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δu (dδu t) t) →
      ContinuousOn dδu (Set.Icc (0 : ℝ) T) → δu 0 = 0 → δu T = 0 →
      α * (∫ t in (0 : ℝ)..T, du t * dδu t) -
        (∫ t in (0 : ℝ)..T,
          (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im * δu t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      -ddu t = (1 / α) * (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im := by
  set g : ℝ → ℝ := fun s ↦ (inner ℂ (lam s) (Matrix.toEuclideanLin (dH s) (ψ s))).im
  set r : ℝ → ℝ := fun s ↦ -α * ddu s - g s
  have hdu_cont : ContinuousOn du (Set.Icc 0 T) :=
    fun t ht ↦ (hdu t ht).continuousAt.continuousWithinAt
  have hr_cont : ContinuousOn r (Set.Icc 0 T) := (continuousOn_const.mul hddu_cont).sub hg_cont
  have hr_Ioo : ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, r t₀ = 0 := by
    intro t₀ ht₀; by_contra hne
    set σ : ℝ := if 0 < r t₀ then 1 else -1
    have hσr_pos : 0 < σ * r t₀ := by
      dsimp [σ]; split_ifs with h
      · linarith
      · have hlt : r t₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hne; linarith
    have hca : ContinuousAt (fun s ↦ σ * r s) t₀ := continuousAt_const.mul
      ((hr_cont t₀ ⟨ht₀.1.le, ht₀.2.le⟩).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (Filter.Eventually.and (Ioo_mem_nhds ht₀.1 ht₀.2) (hca.eventually (Ioi_mem_nhds hσr_pos)))
    set a : ℝ := t₀ - ε / 2; set b : ℝ := t₀ + ε / 2
    have hae : a = t₀ - ε / 2 := rfl
    have hbe : b = t₀ + ε / 2 := rfl
    have hsub : ∀ s ∈ Set.Icc a b, s ∈ Set.Ioo (0 : ℝ) T ∧ 0 < σ * r s := fun s hs ↦
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have ha_pos : 0 < a := (hsub a ⟨le_rfl, by linarith⟩).1.1
    have hb_lt : b < T := (hsub b ⟨by linarith, le_rfl⟩).1.2
    set δu : ℝ → ℝ := fun s ↦ if s ∈ Set.Icc a b then ((s - a) * (b - s)) ^ 2 else 0
    set dδu : ℝ → ℝ := fun s ↦
      if s ∈ Set.Icc a b then 2 * ((s - a) * (b - s)) * ((b - s) - (s - a)) else 0
    have hδu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δu (dδu t) t := fun t _ ↦ hasDerivAt_polyBump t
    have hδu_cont : Continuous δu :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_polyBump t).continuousAt
    have hdδu_cont : Continuous dδu := continuous_ite_Icc (by fun_prop) (by simp) (by simp)
    have hδu0 : δu 0 = 0 := by simp [δu, Set.mem_Icc, not_le.mpr ha_pos]
    have hδuT : δu T = 0 := by simp [δu, Set.mem_Icc, not_le.mpr hb_lt]
    have hi1 : IntervalIntegrable (fun t ↦ ddu t * δu t) volume 0 T :=
      (hddu_cont.mul hδu_cont.continuousOn).intervalIntegrable_of_Icc hT.le
    have hi2 : IntervalIntegrable (fun t ↦ du t * dδu t) volume 0 T :=
      (hdu_cont.mul hdδu_cont.continuousOn).intervalIntegrable_of_Icc hT.le
    have hi3 : IntervalIntegrable (fun t ↦ g t * δu t) volume 0 T :=
      (hg_cont.mul hδu_cont.continuousOn).intervalIntegrable_of_Icc hT.le
    have hvar : α * (∫ t in (0 : ℝ)..T, du t * dδu t) - (∫ t in (0 : ℝ)..T, g t * δu t) = 0 :=
      hstat δu dδu hδu hdδu_cont.continuousOn hδu0 hδuT
    rw [h1_penalty_ibp (α := α) hT.le hdu hδu hδu0 hδuT hi1 hi2,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1.const_mul (-α)) hi3] at hvar
    have hzero : ∫ t in (0 : ℝ)..T, (σ * r t) * δu t = 0 := by
      have heq : (fun t ↦ (σ * r t) * δu t) =
          fun t ↦ σ * ((-α) * (ddu t * δu t) - g t * δu t) := by ext t; dsimp [r]; ring
      rw [heq, intervalIntegral.integral_const_mul, hvar, mul_zero]
    have hpos : 0 < ∫ t in (0 : ℝ)..T, (σ * r t) * δu t := by
      refine intervalIntegral.integral_pos hT ((continuousOn_const.mul hr_cont).mul
        hδu_cont.continuousOn) (fun t _ ↦ ?_) ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, ?_⟩
      · dsimp [δu]; split_ifs with ht
        · exact mul_nonneg (hsub t ht).2.le (sq_nonneg _)
        · simp
      · have hta : 0 < t₀ - a := by linarith
        have hbt : 0 < b - t₀ := by linarith
        have ht₀ab : t₀ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
        exact mul_pos hσr_pos (by simp only [δu, ht₀ab, ↓reduceIte]; positivity)
    exact hpos.ne' hzero
  have hr_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, r t = 0 := fun t ht ↦ by
    have hne : (𝓝[Set.Ioo (0 : ℝ) T] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hT.ne]; exact ht)
    exact tendsto_nhds_unique ((hr_cont t ht).mono Set.Ioo_subset_Icc_self)
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun s hs ↦ (hr_Ioo s hs).symm))
  intro t ht; have hrt := hr_Icc t ht; dsimp [r] at hrt; field_simp [hα]; linarith

/-- Non-degenerate witness for `h1RegularizedCost_eulerLagrange_nec`: `T = 1`, `α = 1`, `du t = t`,
`ddu t = 1`, and concrete `Fin 2` states with `Im ⟪lam t, dH t ψ t⟫ =
  -1`, `du 1 ≠ 0`, `ddu 0 ≠ 0`. -/
theorem h1RegularizedCost_eulerLagrange_nec_nondegenerate :
    ∃ (T α : ℝ) (du ddu : ℝ → ℝ) (dH : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (ψ lam : ℝ → EuclideanSpace ℂ (Fin 2)),
      0 < T ∧ α ≠ 0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt du (ddu t) t) ∧
      ContinuousOn ddu (Set.Icc (0 : ℝ) T) ∧
      ContinuousOn (fun t ↦ (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im)
        (Set.Icc (0 : ℝ) T) ∧
      (∀ δu dδu : ℝ → ℝ, (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt δu (dδu t) t) →
        ContinuousOn dδu (Set.Icc (0 : ℝ) T) → δu 0 = 0 → δu T = 0 →
        α * (∫ t in (0 : ℝ)..T, du t * dδu t) -
          (∫ t in (0 : ℝ)..T,
            (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im * δu t) = 0) ∧
      du 1 ≠ 0 ∧ ddu 0 ≠ 0 := by
  let ψ : ℝ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℂ)
  let lam : ℝ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 Complex.I
  let dH : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  have him : ∀ t, (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im = -1 := fun t ↦ by
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ) (ψ t) = ψ t := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl
    rw [show dH t = 1 from rfl, h1]; simp [lam, ψ, EuclideanSpace.inner_single_left]
  have hg : ContinuousOn (fun t ↦ (inner ℂ (lam t) (Matrix.toEuclideanLin (dH t) (ψ t))).im)
      (Set.Icc (0 : ℝ) 1) := by
    simpa [him] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Icc 0 1))
  refine ⟨1, 1, id, fun _ ↦ 1, dH, ψ, lam, zero_lt_one, one_ne_zero,
    fun t _ ↦ hasDerivAt_id t, continuousOn_const, hg, ?_, one_ne_zero, one_ne_zero⟩
  intro δu dδu hδu hdδu_cont h0 h1
  have hδu_cont : ContinuousOn δu (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hδu t ht).continuousAt.continuousWithinAt
  exact h1RegularizedCost_eulerLagrange_suff (n := Fin 2) zero_le_one one_ne_zero
    (fun t _ ↦ hasDerivAt_id t) hδu h0 h1
    (((continuousOn_const (c := (1 : ℝ))).mul hδu_cont).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_id.mul hdδu_cont).intervalIntegrable_of_Icc zero_le_one)
    ((hg.mul hδu_cont).intervalIntegrable_of_Icc zero_le_one) (fun t _ ↦ by rw [him t]; norm_num)
end EulerLagrangeH1
/-- Control positivity preservation: `u(0) ≥ 0` and `u̇(t) ≥ 0` on `[0, T]` imply `u(t) ≥ 0`. -/
theorem control_nonneg_of_hasDerivAt_nonneg {T : ℝ} {u du : ℝ → ℝ}
    (hu0 : 0 ≤ u 0) (hdu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (du t) t)
    (hdu_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ du t)
    (hint : ∀ t ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable du volume 0 t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u t := by
  intro t ht
  have hsub : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt u (du s) s := by
    rw [Set.uIcc_of_le ht.1]; exact fun s hs ↦ hdu s ⟨hs.1, hs.2.trans ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub (hint t ht)
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, du s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hdu_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
  linarith
end AlternativeCostFunctional
end Papers.arxiv_2603_11697
