module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Gerster, Giuseppe Visconti,
   "Micro-to-macro derivation and stability analysis of an Aw-Rascle-Zhang-type model with
   driver-dependent acceleration", arXiv:2609.15934, https://arxiv.org/abs/2609.15934.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2609_15934.Microscopic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Macroscopic Lagrangian and Eulerian Formulations of the PIU Model

This module formalizes Section 3.1–3.2 (`\label{SecMacroDescription}` through
`\label{LemmaConservative}`) of Gerster and Visconti (`arXiv:2609.15934`):

1. **Lagrangian PIU PDE system** (`IsLagrangianPiuSolution`, `\eqref{PiuLagrange}`) in
   coordinates $(T, X)$ with specific volume $\tau = 1 / \rho$, together with Lagrangian
   transport of the Riemann invariant $\omega = v + a(h) P(1/\tau)$
   (`isLagrangianPiuSolution_riemannInvariant`).
2. **Eulerian non-conservative PIU system** (`IsEulerianPiuNonConsSolution`, `\eqref{PiuS1}`,
   $(\mathcal{P}1)$) for $(\rho, v, h)$ and **Eulerian conservative PIU system**
   (`IsEulerianPiuConsSolution`, `\eqref{PiuS3}`, $(\mathcal{P}2)$) for $(\rho, z, w)$ with
   $z = \rho \omega$, $w = \rho h$, and recovered velocity `piuVelocity`
   $v(\rho, z, w) = z / \rho - a(w / \rho) P(\rho)$.
3. **Quasilinear eigenstructure**: characteristic speeds `piuLambda1`
   $\lambda_1(\rho, v, h) = v - a(h) P'(\rho) \rho$ and `piuLambdaV` $\lambda_2 = \lambda_3 = v$,
   quasilinear Jacobian matrix `piuQuasilinearMatrix` $Q(\mathbf{u})$, right eigenvector matrix
   `piuRightEigenvectors` $R(\mathbf{u})$, left eigenvector matrix `piuLeftEigenvectors`
   $L(\mathbf{u})$, diagonal matrix `piuEigenvalueMatrix` $D(\mathbf{u})$, and exact
   diagonalization identities `piuQuasilinearMatrix_mul_rightEigenvectors`,
   `piuLeftEigenvectors_mul_rightEigenvectors`, and
   `piuLeftEigenvectors_mul_quasilinear_mul_right`.
4. **Equivalence of $(\mathcal{P}1)$ and $(\mathcal{P}2)$** (`lemmaConservative`, Lemma 3.1 /
   `\label{LemmaConservative}`): classical smooth solutions of $(\mathcal{P}1)$ and
   $(\mathcal{P}2)$ with $\rho(t, x) > 0$ are equivalent and satisfy the transport equation
   $\partial_t \omega + v \partial_x \omega = 0$.

## Main declarations

* `Papers.arxiv_2609_15934.IsLagrangianPiuSolution`,
  `Papers.arxiv_2609_15934.isLagrangianPiuSolution_riemannInvariant`: Lagrangian PIU PDE
  system and invariant transport.
* `Papers.arxiv_2609_15934.piuOmega`, `Papers.arxiv_2609_15934.piuVelocity`,
  `Papers.arxiv_2609_15934.piuConsFlux`: Riemann invariant $\omega$, primitive velocity
  recovery $v(\rho, z, w)$, and conservative flux $f(\rho, z, w)$.
* `Papers.arxiv_2609_15934.piuLambda1`, `Papers.arxiv_2609_15934.piuLambdaV`,
  `Papers.arxiv_2609_15934.piuQuasilinearMatrix`,
  `Papers.arxiv_2609_15934.piuRightEigenvectors`,
  `Papers.arxiv_2609_15934.piuLeftEigenvectors`,
  `Papers.arxiv_2609_15934.piuEigenvalueMatrix`: quasilinear eigenstructure and diagonalization.
* `Papers.arxiv_2609_15934.IsEulerianPiuNonConsSolution`,
  `Papers.arxiv_2609_15934.IsEulerianPiuConsSolution`,
  `Papers.arxiv_2609_15934.lemmaConservative`: equivalence of non-conservative and
  conservative Eulerian formulations.

## Source correspondence

* `main.tex`, Section 3,
  equations `\eqref{PiuLagrange}`, `\eqref{PiuS1}` ($(\mathcal{P}1)$), `\eqref{PiuS3}`
  ($(\mathcal{P}2)$), and Lemma `\label{LemmaConservative}`.

## Formalization Notes

None in Section 3.1–3.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15934

open Set Filter Topology Matrix

/-! ### 1. Lagrangian PIU formulation (`\eqref{PiuLagrange}`) -/

section Lagrangian

/-- Classical solution of the Lagrangian PIU PDE system (`\eqref{PiuLagrange}`) on $I \times \Omega$
in Lagrangian coordinates $(T, X)$ for specific volume $\tau$, velocity $v$, and driver state $h$:
$\partial_T \tau - \partial_X v = 0$, $\partial_T v - (a(h)/\tau^\gamma)(\partial_X v / \tau) = 0$,
and $\partial_T h = 0$. -/
def IsLagrangianPiuSolution (γ : ℝ) (a : ℝ → ℝ) (I Ω : Set ℝ)
    (τ v h : ℝ × ℝ → ℝ) : Prop :=
  ∀ T ∈ I, ∀ X ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ τ (s, X)) T ∧
      DifferentiableAt ℝ (fun Y ↦ v (T, Y)) X ∧
      DifferentiableAt ℝ (fun s ↦ v (s, X)) T ∧
      DifferentiableAt ℝ (fun s ↦ h (s, X)) T ∧
      deriv (fun s ↦ τ (s, X)) T - deriv (fun Y ↦ v (T, Y)) X = 0 ∧
      deriv (fun s ↦ v (s, X)) T -
        (a (h (T, X)) / τ (T, X) ^ γ) * (deriv (fun Y ↦ v (T, Y)) X / τ (T, X)) = 0 ∧
      deriv (fun s ↦ h (s, X)) T = 0

/-- Along any classical solution of the Lagrangian PIU system (`\eqref{PiuLagrange}`) with
$\tau(T, X) > 0$ and differentiable $a$, the Lagrangian Riemann invariant
$\omega(T, X) = v(T, X) + a(h(T, X)) P(1 / \tau(T, X))$ is conserved in Lagrangian time:
$\partial_T \omega(T, X) = 0$. -/
theorem isLagrangianPiuSolution_riemannInvariant {γ : ℝ} {a : ℝ → ℝ} {I Ω : Set ℝ}
    {τ v h : ℝ × ℝ → ℝ}
    (ha : Differentiable ℝ a) (hτpos : ∀ T ∈ I, ∀ X ∈ Ω, 0 < τ (T, X))
    (hsol : IsLagrangianPiuSolution γ a I Ω τ v h) :
    ∀ T ∈ I, ∀ X ∈ Ω,
      HasDerivAt (fun s ↦ v (s, X) + a (h (s, X)) * piuPressure γ (τ (s, X))⁻¹) 0 T := by
  intro T hT X hX
  obtain ⟨hτT, hvX, hvT, hhT, heq1, heq2, heq3⟩ := hsol T hT X hX
  have hτp : 0 < τ (T, X) := hτpos T hT X hX
  have hτne : τ (T, X) ≠ 0 := hτp.ne'
  have hinv : HasDerivAt (fun s ↦ (τ (s, X))⁻¹)
      (-(deriv (fun s ↦ τ (s, X)) T) / τ (T, X) ^ 2) T :=
    hτT.hasDerivAt.inv hτne
  have hP : HasDerivAt (fun s ↦ piuPressure γ (τ (s, X))⁻¹)
      (((τ (T, X))⁻¹) ^ (γ - 1) * (-(deriv (fun s ↦ τ (s, X)) T) / τ (T, X) ^ 2)) T :=
    HasDerivAt.comp (h₂ := piuPressure γ) T
      (@hasDerivAt_piuPressure γ (τ (T, X))⁻¹ (inv_pos.mpr hτp)) hinv
  have ha_d : HasDerivAt (fun s ↦ a (h (s, X)))
      (deriv a (h (T, X)) * deriv (fun s ↦ h (s, X)) T) T :=
    (ha.differentiableAt.hasDerivAt).comp T hhT.hasDerivAt
  have hprod := ha_d.mul hP
  have hsum := hvT.hasDerivAt.add hprod
  refine hsum.congr_deriv ?_
  have hτX : deriv (fun s ↦ τ (s, X)) T = deriv (fun Y ↦ v (T, Y)) X := sub_eq_zero.mp heq1
  have hvT_eq : deriv (fun s ↦ v (s, X)) T =
      (a (h (T, X)) / τ (T, X) ^ γ) * (deriv (fun Y ↦ v (T, Y)) X / τ (T, X)) :=
    sub_eq_zero.mp heq2
  rw [heq3, mul_zero, zero_mul, zero_add, hτX, hvT_eq, Real.inv_rpow hτp.le]
  have hpow : τ (T, X) * τ (T, X) ^ (γ - 1) = τ (T, X) ^ γ := by
    rw [mul_comm, ← Real.rpow_add_one hτne]
    ring_nf
  have hγne : τ (T, X) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hτp γ).ne'
  have hγ1ne : τ (T, X) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hτp _).ne'
  field_simp [hτne, hγne, hγ1ne]
  simp [hpow]

end Lagrangian

/-! ### 2. Eulerian variables, conservative flux, and quasilinear eigenstructure -/

section EulerianVariables

/-- Generalized velocity / first Riemann invariant $\omega = v + a(h) P(\rho)$. -/
def piuOmega (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) : ℝ :=
  v + a h * piuPressure γ ρ

/-- Definitional unfolding of `piuOmega`. -/
theorem piuOmega_def (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) :
    piuOmega γ a ρ v h = v + a h * piuPressure γ ρ := rfl

/-- Evaluation of `piuOmega`. -/
@[simp, grind =]
theorem piuOmega_apply (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) :
    piuOmega γ a ρ v h = v + a h * piuPressure γ ρ := rfl

/-- Velocity recovered from conservative variables $(\rho, z, w)$:
$v(\rho, z, w) = z / \rho - a(w / \rho) P(\rho)$. -/
def piuVelocity (γ : ℝ) (a : ℝ → ℝ) (ρ z w : ℝ) : ℝ :=
  z / ρ - a (w / ρ) * piuPressure γ ρ

/-- Definitional unfolding of `piuVelocity`. -/
theorem piuVelocity_def (γ : ℝ) (a : ℝ → ℝ) (ρ z w : ℝ) :
    piuVelocity γ a ρ z w = z / ρ - a (w / ρ) * piuPressure γ ρ := rfl

/-- Evaluation of `piuVelocity`. -/
@[simp, grind =]
theorem piuVelocity_apply (γ : ℝ) (a : ℝ → ℝ) (ρ z w : ℝ) :
    piuVelocity γ a ρ z w = z / ρ - a (w / ρ) * piuPressure γ ρ := rfl

/-- Primitive-to-conservative velocity consistency: for $\rho \ne 0$,
$v(\rho, \rho \omega, \rho h) = v$ where $\omega = v + a(h) P(\rho)$. -/
theorem piuVelocity_cons_of_prim {γ : ℝ} {a : ℝ → ℝ} {ρ v h : ℝ} (hρ : ρ ≠ 0) :
    piuVelocity γ a ρ (ρ * piuOmega γ a ρ v h) (ρ * h) = v := by
  rw [piuVelocity_apply, piuOmega_apply, mul_div_cancel_left₀ _ hρ, mul_div_cancel_left₀ _ hρ]
  ring

/-- Conservative-to-primitive invariant consistency:
$\omega(\rho, v(\rho, z, w), w / \rho) = z / \rho$. -/
theorem piuOmega_prim_of_cons (γ : ℝ) (a : ℝ → ℝ) (ρ z w : ℝ) :
    piuOmega γ a ρ (piuVelocity γ a ρ z w) (w / ρ) = z / ρ := by
  rw [piuOmega_apply, piuVelocity_apply]
  ring

/-- Conservative flux vector $f(\rho, z, w) = (\rho v, z v, w v)^T$ of the PIU system
(`\eqref{PiuS3}`). -/
def piuConsFlux (γ : ℝ) (a : ℝ → ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let v := piuVelocity γ a (U 0) (U 1) (U 2)
  ![U 0 * v, U 1 * v, U 2 * v]

/-- Definitional unfolding of `piuConsFlux`. -/
theorem piuConsFlux_def (γ : ℝ) (a : ℝ → ℝ) (U : Fin 3 → ℝ) :
    piuConsFlux γ a U =
      ![U 0 * piuVelocity γ a (U 0) (U 1) (U 2),
        U 1 * piuVelocity γ a (U 0) (U 1) (U 2),
        U 2 * piuVelocity γ a (U 0) (U 1) (U 2)] := rfl

/-- Component evaluation of `piuConsFlux`. -/
@[simp, grind =]
theorem piuConsFlux_zero (γ : ℝ) (a : ℝ → ℝ) (U : Fin 3 → ℝ) :
    piuConsFlux γ a U 0 = U 0 * piuVelocity γ a (U 0) (U 1) (U 2) := rfl

/-- Component evaluation of `piuConsFlux`. -/
@[simp, grind =]
theorem piuConsFlux_one (γ : ℝ) (a : ℝ → ℝ) (U : Fin 3 → ℝ) :
    piuConsFlux γ a U 1 = U 1 * piuVelocity γ a (U 0) (U 1) (U 2) := rfl

/-- Component evaluation of `piuConsFlux`. -/
@[simp, grind =]
theorem piuConsFlux_two (γ : ℝ) (a : ℝ → ℝ) (U : Fin 3 → ℝ) :
    piuConsFlux γ a U 2 = U 2 * piuVelocity γ a (U 0) (U 1) (U 2) := rfl

/-- First characteristic speed $\lambda_1(\rho, v, h) = v - a(h) P'(\rho) \rho$. -/
def piuLambda1 (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) : ℝ :=
  v - a h * deriv (piuPressure γ) ρ * ρ

/-- Definitional unfolding of `piuLambda1`. -/
theorem piuLambda1_def (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) :
    piuLambda1 γ a ρ v h = v - a h * deriv (piuPressure γ) ρ * ρ := rfl

/-- Evaluation of `piuLambda1`. -/
@[simp, grind =]
theorem piuLambda1_apply (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) :
    piuLambda1 γ a ρ v h = v - a h * deriv (piuPressure γ) ρ * ρ := rfl

/-- Contact characteristic speed $\lambda_2 = \lambda_3 = \lambda_v(v) = v$. -/
def piuLambdaV (v : ℝ) : ℝ := v

/-- Evaluation of `piuLambdaV`. -/
@[simp, grind =]
theorem piuLambdaV_apply (v : ℝ) : piuLambdaV v = v := rfl

/-- Quasilinear system matrix $Q(\mathbf{u})$ of $(\mathcal{P}1)$ at
$\mathbf{u} = (\rho, v, h)^T$. -/
def piuQuasilinearMatrix (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![v, ρ, 0;
     0, piuLambda1 γ a ρ v h, 0;
     0, 0, v]

/-- Right eigenvector matrix $R(\mathbf{u})$ of $Q(\mathbf{u})$ for eigenvalues
$(v, v, \lambda_1(\rho, v, h))$. -/
def piuRightEigenvectors (γ : ℝ) (a : ℝ → ℝ) (ρ h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, ρ;
     0, 0, -(a h * deriv (piuPressure γ) ρ * ρ);
     0, 1, 0]

/-- Left eigenvector matrix $L(\mathbf{u})$ of $Q(\mathbf{u})$ when
$c = a(h) P'(\rho) \rho \ne 0$. -/
def piuLeftEigenvectors (γ : ℝ) (a : ℝ → ℝ) (ρ h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := a h * deriv (piuPressure γ) ρ * ρ
  !![1, ρ / c, 0;
     0, 0, 1;
     0, -1 / c, 0]

/-- Diagonal eigenvalue matrix $D(\mathbf{u}) = \mathrm{diag}(v, v, \lambda_1(\rho, v, h))$. -/
def piuEigenvalueMatrix (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![v, 0, 0;
     0, v, 0;
     0, 0, piuLambda1 γ a ρ v h]

/-- Right eigenvector relation $Q(\mathbf{u}) R(\mathbf{u}) = R(\mathbf{u}) D(\mathbf{u})$. -/
theorem piuQuasilinearMatrix_mul_rightEigenvectors (γ : ℝ) (a : ℝ → ℝ) (ρ v h : ℝ) :
    piuQuasilinearMatrix γ a ρ v h * piuRightEigenvectors γ a ρ h =
      piuRightEigenvectors γ a ρ h * piuEigenvalueMatrix γ a ρ v h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piuQuasilinearMatrix, piuRightEigenvectors, piuEigenvalueMatrix, piuLambda1_apply,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Left-right biorthogonality $L(\mathbf{u}) R(\mathbf{u}) = I_3$ whenever
$a(h) P'(\rho) \rho \ne 0$. -/
theorem piuLeftEigenvectors_mul_rightEigenvectors {γ : ℝ} {a : ℝ → ℝ} {ρ h : ℝ}
    (hc : a h * deriv (piuPressure γ) ρ * ρ ≠ 0) :
    piuLeftEigenvectors γ a ρ h * piuRightEigenvectors γ a ρ h = 1 := by
  have hc1 : a h * deriv (piuPressure γ) ρ ≠ 0 := left_ne_zero_of_mul hc
  have ha0 : a h ≠ 0 := left_ne_zero_of_mul hc1
  have hd0 : deriv (piuPressure γ) ρ ≠ 0 := right_ne_zero_of_mul hc1
  have hρ0 : ρ ≠ 0 := right_ne_zero_of_mul hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [piuLeftEigenvectors, piuRightEigenvectors, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [ha0, hd0, hρ0]; ring

/-- Complete diagonalization $L(\mathbf{u}) Q(\mathbf{u}) R(\mathbf{u}) = D(\mathbf{u})$ whenever
$a(h) P'(\rho) \rho \ne 0$. -/
theorem piuLeftEigenvectors_mul_quasilinear_mul_right {γ : ℝ} {a : ℝ → ℝ} {ρ v h : ℝ}
    (hc : a h * deriv (piuPressure γ) ρ * ρ ≠ 0) :
    piuLeftEigenvectors γ a ρ h * piuQuasilinearMatrix γ a ρ v h *
        piuRightEigenvectors γ a ρ h =
      piuEigenvalueMatrix γ a ρ v h := by
  rw [Matrix.mul_assoc, piuQuasilinearMatrix_mul_rightEigenvectors, ← Matrix.mul_assoc,
    piuLeftEigenvectors_mul_rightEigenvectors hc, Matrix.one_mul]

end EulerianVariables

/-! ### 3. Equivalence of $(\mathcal{P}1)$ and $(\mathcal{P}2)$ -/

section ConservativeEquivalence

/-- Classical smooth solution of the non-conservative Eulerian PIU system (`\eqref{PiuS1}`,
$(\mathcal{P}1)$) on $I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}$:
$\partial_t \rho + \partial_x(\rho v) = 0$,
$\partial_t v + (v - a(h) P'(\rho) \rho) \partial_x v = 0$, and
$\partial_t h + v \partial_x h = 0$. -/
def IsEulerianPiuNonConsSolution (γ : ℝ) (a : ℝ → ℝ) (I Ω : Set ℝ)
    (ρ v h : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x ∧
      DifferentiableAt ℝ (fun s ↦ v (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ v (t, y)) x ∧
      DifferentiableAt ℝ (fun s ↦ h (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ h (t, y)) x ∧
      deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 ∧
      deriv (fun s ↦ v (s, x)) t +
        piuLambda1 γ a (ρ (t, x)) (v (t, x)) (h (t, x)) * deriv (fun y ↦ v (t, y)) x = 0 ∧
      deriv (fun s ↦ h (s, x)) t + v (t, x) * deriv (fun y ↦ h (t, y)) x = 0

/-- Classical smooth solution of the conservative Eulerian PIU system (`\eqref{PiuS3}`,
$(\mathcal{P}2)$) on $I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}$ for
$(\rho, z, w)$ with $v = v(\rho, z, w)$:
$\partial_t \rho + \partial_x(\rho v) = 0$, $\partial_t z + \partial_x(z v) = 0$, and
$\partial_t w + \partial_x(w v) = 0$. -/
def IsEulerianPiuConsSolution (γ : ℝ) (a : ℝ → ℝ) (I Ω : Set ℝ)
    (ρ z w : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x ∧
      DifferentiableAt ℝ (fun s ↦ z (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ z (t, y)) x ∧
      DifferentiableAt ℝ (fun s ↦ w (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ w (t, y)) x ∧
      deriv (fun s ↦ ρ (s, x)) t +
        deriv (fun y ↦ ρ (t, y) * piuVelocity γ a (ρ (t, y)) (z (t, y)) (w (t, y))) x = 0 ∧
      deriv (fun s ↦ z (s, x)) t +
        deriv (fun y ↦ z (t, y) * piuVelocity γ a (ρ (t, y)) (z (t, y)) (w (t, y))) x = 0 ∧
      deriv (fun s ↦ w (s, x)) t +
        deriv (fun y ↦ w (t, y) * piuVelocity γ a (ρ (t, y)) (z (t, y)) (w (t, y))) x = 0

/-- Product-rule advection decomposition: if $\rho$ and $\zeta$ are differentiable in $t$ and $x$
and $v$ is differentiable in $x$, then
$\partial_t(\rho \zeta) + \partial_x(\rho \zeta v) =
  \zeta(\partial_t \rho + \partial_x(\rho v)) + \rho(\partial_t \zeta + v \partial_x \zeta)$. -/
theorem deriv_mul_advection_identity {ρ ζ v : ℝ × ℝ → ℝ} {t x : ℝ}
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hζt : DifferentiableAt ℝ (fun s ↦ ζ (s, x)) t)
    (hζx : DifferentiableAt ℝ (fun y ↦ ζ (t, y)) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v (t, y)) x) :
    deriv (fun s ↦ ρ (s, x) * ζ (s, x)) t +
        deriv (fun y ↦ ρ (t, y) * ζ (t, y) * v (t, y)) x =
      ζ (t, x) * (deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x) +
        ρ (t, x) * (deriv (fun s ↦ ζ (s, x)) t + v (t, x) * deriv (fun y ↦ ζ (t, y)) x) := by
  have hd1 : HasDerivAt (fun s ↦ ρ (s, x) * ζ (s, x))
      (deriv (fun s ↦ ρ (s, x)) t * ζ (t, x) + ρ (t, x) * deriv (fun s ↦ ζ (s, x)) t) t :=
    hρt.hasDerivAt.mul hζt.hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ (ρ (t, y) * ζ (t, y)) * v (t, y))
      ((deriv (fun y ↦ ρ (t, y)) x * ζ (t, x) + ρ (t, x) * deriv (fun y ↦ ζ (t, y)) x) * v (t, x) +
        (ρ (t, x) * ζ (t, x)) * deriv (fun y ↦ v (t, y)) x) x :=
    (hρx.hasDerivAt.mul hζx.hasDerivAt).mul hvx.hasDerivAt
  have hd3 : HasDerivAt (fun y ↦ ρ (t, y) * v (t, y))
      (deriv (fun y ↦ ρ (t, y)) x * v (t, x) + ρ (t, x) * deriv (fun y ↦ v (t, y)) x) x :=
    hρx.hasDerivAt.mul hvx.hasDerivAt
  rw [hd1.deriv, hd2.deriv, hd3.deriv]
  ring

/-- **Lemma 3.1 (`\label{LemmaConservative}`, Conservative form)**:
For smooth solutions with $\rho(t, x) > 0$, the non-conservative PIU system $(\mathcal{P}1)$ is
equivalent to the conservative formulation $(\mathcal{P}2)$ with $z = \rho \omega$, $w = \rho h$,
and $\omega = v + a(h) P(\rho)$, and every solution satisfies the transport equation
$\partial_t \omega + v \partial_x \omega = 0$. -/
theorem lemmaConservative {γ : ℝ} {a : ℝ → ℝ} {I Ω : Set ℝ} {ρ v h : ℝ × ℝ → ℝ}
    (ha : Differentiable ℝ a) (hρpos : ∀ t ∈ I, ∀ x ∈ Ω, 0 < ρ (t, x)) :
    (IsEulerianPiuNonConsSolution γ a I Ω ρ v h ↔
      IsEulerianPiuConsSolution γ a I Ω ρ
        (fun p ↦ ρ p * piuOmega γ a (ρ p) (v p) (h p))
        (fun p ↦ ρ p * h p)) ∧
    (IsEulerianPiuNonConsSolution γ a I Ω ρ v h →
      ∀ t ∈ I, ∀ x ∈ Ω,
        deriv (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t +
          v (t, x) * deriv (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x = 0) := by
  have omega_identity : ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t →
      DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x →
      DifferentiableAt ℝ (fun s ↦ v (s, x)) t →
      DifferentiableAt ℝ (fun y ↦ v (t, y)) x →
      DifferentiableAt ℝ (fun s ↦ h (s, x)) t →
      DifferentiableAt ℝ (fun y ↦ h (t, y)) x →
      deriv (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t +
          v (t, x) * deriv (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x =
        (deriv (fun s ↦ v (s, x)) t +
          piuLambda1 γ a (ρ (t, x)) (v (t, x)) (h (t, x)) * deriv (fun y ↦ v (t, y)) x) +
        deriv a (h (t, x)) * piuPressure γ (ρ (t, x)) *
          (deriv (fun s ↦ h (s, x)) t + v (t, x) * deriv (fun y ↦ h (t, y)) x) +
        a (h (t, x)) * deriv (piuPressure γ) (ρ (t, x)) *
          (deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x) := by
    intro t ht x hx hρt hρx hvt hvx hht hhx
    have hρp : 0 < ρ (t, x) := hρpos t ht x hx
    have hPt : HasDerivAt (fun s ↦ piuPressure γ (ρ (s, x)))
        (deriv (piuPressure γ) (ρ (t, x)) * deriv (fun s ↦ ρ (s, x)) t) t :=
      HasDerivAt.comp (h₂ := piuPressure γ) t
        ((@hasDerivAt_piuPressure γ (ρ (t, x)) hρp).congr_deriv (deriv_piuPressure hρp).symm)
        hρt.hasDerivAt
    have hPx : HasDerivAt (fun y ↦ piuPressure γ (ρ (t, y)))
        (deriv (piuPressure γ) (ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x) x :=
      HasDerivAt.comp (h₂ := piuPressure γ) x
        ((@hasDerivAt_piuPressure γ (ρ (t, x)) hρp).congr_deriv (deriv_piuPressure hρp).symm)
        hρx.hasDerivAt
    have hat : HasDerivAt (fun s ↦ a (h (s, x)))
        (deriv a (h (t, x)) * deriv (fun s ↦ h (s, x)) t) t :=
      (ha.differentiableAt.hasDerivAt).comp t hht.hasDerivAt
    have hax : HasDerivAt (fun y ↦ a (h (t, y)))
        (deriv a (h (t, x)) * deriv (fun y ↦ h (t, y)) x) x :=
      (ha.differentiableAt.hasDerivAt).comp x hhx.hasDerivAt
    have hωt := hvt.hasDerivAt.add (hat.mul hPt)
    have hωx := hvx.hasDerivAt.add (hax.mul hPx)
    have hρvx : HasDerivAt (fun y ↦ ρ (t, y) * v (t, y))
        (deriv (fun y ↦ ρ (t, y)) x * v (t, x) + ρ (t, x) * deriv (fun y ↦ v (t, y)) x) x :=
      hρx.hasDerivAt.mul hvx.hasDerivAt
    change deriv ((fun s ↦ v (s, x)) +
        (fun s ↦ a (h (s, x))) * fun s ↦ piuPressure γ (ρ (s, x))) t +
        v (t, x) * deriv ((fun y ↦ v (t, y)) +
          (fun y ↦ a (h (t, y))) * fun y ↦ piuPressure γ (ρ (t, y))) x = _
    rw [hωt.deriv, hωx.deriv, hρvx.deriv, piuLambda1_apply]
    ring
  have omega_diff : ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t →
      DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x →
      DifferentiableAt ℝ (fun s ↦ v (s, x)) t →
      DifferentiableAt ℝ (fun y ↦ v (t, y)) x →
      DifferentiableAt ℝ (fun s ↦ h (s, x)) t →
      DifferentiableAt ℝ (fun y ↦ h (t, y)) x →
      DifferentiableAt ℝ (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t ∧
      DifferentiableAt ℝ (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x := by
    intro t ht x hx hρt hρx hvt hvx hht hhx
    have hρp : 0 < ρ (t, x) := hρpos t ht x hx
    have hPd := (hasDerivAt_piuPressure (γ := γ) hρp).differentiableAt
    have hPt : DifferentiableAt ℝ (fun s ↦ piuPressure γ (ρ (s, x))) t :=
      DifferentiableAt.comp (g := piuPressure γ) t hPd hρt
    have hPx : DifferentiableAt ℝ (fun y ↦ piuPressure γ (ρ (t, y))) x :=
      DifferentiableAt.comp (g := piuPressure γ) x hPd hρx
    have hat : DifferentiableAt ℝ (fun s ↦ a (h (s, x))) t := ha.differentiableAt.comp t hht
    have hax : DifferentiableAt ℝ (fun y ↦ a (h (t, y))) x := ha.differentiableAt.comp x hhx
    exact ⟨hvt.add (hat.mul hPt), hvx.add (hax.mul hPx)⟩
  have h_equiv : IsEulerianPiuNonConsSolution γ a I Ω ρ v h ↔
      IsEulerianPiuConsSolution γ a I Ω ρ
        (fun p ↦ ρ p * piuOmega γ a (ρ p) (v p) (h p))
        (fun p ↦ ρ p * h p) := by
    constructor
    · intro hsol t ht x hx
      obtain ⟨hρt, hρx, hvt, hvx, hht, hhx, heqρ, heqv, heqh⟩ := hsol t ht x hx
      obtain ⟨hωt, hωx⟩ := omega_diff t ht x hx hρt hρx hvt hvx hht hhx
      have heqω : deriv (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t +
          v (t, x) * deriv (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x = 0 := by
        rw [omega_identity t ht x hx hρt hρx hvt hvx hht hhx, heqρ, heqv, heqh]
        ring
      have hv_rec_ev : (fun y ↦ piuVelocity γ a (ρ (t, y))
          (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) =ᶠ[𝓝 x]
          fun y ↦ v (t, y) := by
        filter_upwards [hρx.continuousAt.eventually (Ioi_mem_nhds (hρpos t ht x hx))] with y hy
        exact piuVelocity_cons_of_prim hy.ne'
      refine ⟨hρt, hρx, hρt.mul hωt, hρx.mul hωx, hρt.mul hht, hρx.mul hhx, ?_, ?_, ?_⟩
      · have hcongr : deriv (fun y ↦ ρ (t, y) * piuVelocity γ a (ρ (t, y))
            (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) x =
            deriv (fun y ↦ ρ (t, y) * v (t, y)) x :=
          Filter.EventuallyEq.deriv_eq (hv_rec_ev.mono fun y hy ↦ by simp only [hy])
        rw [hcongr]
        exact heqρ
      · have hcongr : deriv (fun y ↦ (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) *
            piuVelocity γ a (ρ (t, y))
              (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) x =
            deriv (fun y ↦ ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y)) * v (t, y)) x :=
          Filter.EventuallyEq.deriv_eq (hv_rec_ev.mono fun y hy ↦ by simp only [hy])
        rw [hcongr,
          deriv_mul_advection_identity (ζ := fun p ↦ piuOmega γ a (ρ p) (v p) (h p))
            hρt hρx hωt hωx hvx,
          heqρ, heqω]
        ring
      · have hcongr : deriv (fun y ↦ (ρ (t, y) * h (t, y)) *
            piuVelocity γ a (ρ (t, y))
              (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) x =
            deriv (fun y ↦ ρ (t, y) * h (t, y) * v (t, y)) x :=
          Filter.EventuallyEq.deriv_eq (hv_rec_ev.mono fun y hy ↦ by simp only [hy])
        rw [hcongr, deriv_mul_advection_identity hρt hρx hht hhx hvx, heqρ, heqh]
        ring
    · intro hsol t ht x hx
      obtain ⟨hρt, hρx, hzt, hzx, hwt, hwx, heqρ, heqz, heqw⟩ := hsol t ht x hx
      have hρp : 0 < ρ (t, x) := hρpos t ht x hx
      have hρne : ρ (t, x) ≠ 0 := hρp.ne'
      have hρ_ev : ∀ᶠ y in 𝓝 x, ρ (t, y) ≠ 0 :=
        (hρx.continuousAt.eventually (Ioi_mem_nhds hρp)).mono fun y hy ↦ hy.ne'
      have hρt_ev : ∀ᶠ s in 𝓝 t, ρ (s, x) ≠ 0 :=
        (hρt.continuousAt.eventually (Ioi_mem_nhds hρp)).mono fun s hs ↦ hs.ne'
      have hh_eq_x : (fun y ↦ (ρ (t, y) * h (t, y)) / ρ (t, y)) =ᶠ[𝓝 x] fun y ↦ h (t, y) :=
        hρ_ev.mono fun y hy ↦ mul_div_cancel_left₀ _ hy
      have hh_eq_t : (fun s ↦ (ρ (s, x) * h (s, x)) / ρ (s, x)) =ᶠ[𝓝 t] fun s ↦ h (s, x) :=
        hρt_ev.mono fun s hs ↦ mul_div_cancel_left₀ _ hs
      have hht : DifferentiableAt ℝ (fun s ↦ h (s, x)) t :=
        (hwt.div hρt hρne).congr_of_eventuallyEq hh_eq_t.symm
      have hhx : DifferentiableAt ℝ (fun y ↦ h (t, y)) x :=
        (hwx.div hρx hρne).congr_of_eventuallyEq hh_eq_x.symm
      have hω_eq_x :
          (fun y ↦ ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y)) / ρ (t, y)) =ᶠ[𝓝 x]
            fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y)) :=
        hρ_ev.mono fun y hy ↦ mul_div_cancel_left₀ _ hy
      have hω_eq_t :
          (fun s ↦ ρ (s, x) * piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x)) / ρ (s, x)) =ᶠ[𝓝 t]
            fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x)) :=
        hρt_ev.mono fun s hs ↦ mul_div_cancel_left₀ _ hs
      have hωt : DifferentiableAt ℝ (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t :=
        (hzt.div hρt hρne).congr_of_eventuallyEq hω_eq_t.symm
      have hωx : DifferentiableAt ℝ (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x :=
        (hzx.div hρx hρne).congr_of_eventuallyEq hω_eq_x.symm
      have hPd := (hasDerivAt_piuPressure (γ := γ) hρp).differentiableAt
      have hPt : DifferentiableAt ℝ (fun s ↦ piuPressure γ (ρ (s, x))) t :=
        DifferentiableAt.comp (g := piuPressure γ) t hPd hρt
      have hPx : DifferentiableAt ℝ (fun y ↦ piuPressure γ (ρ (t, y))) x :=
        DifferentiableAt.comp (g := piuPressure γ) x hPd hρx
      have hat : DifferentiableAt ℝ (fun s ↦ a (h (s, x))) t := ha.differentiableAt.comp t hht
      have hax : DifferentiableAt ℝ (fun y ↦ a (h (t, y))) x := ha.differentiableAt.comp x hhx
      have hvt : DifferentiableAt ℝ (fun s ↦ v (s, x)) t := by
        have hsub := hωt.sub (hat.mul hPt)
        exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply, piuOmega_apply]; ring)
      have hvx : DifferentiableAt ℝ (fun y ↦ v (t, y)) x := by
        have hsub := hωx.sub (hax.mul hPx)
        exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply, piuOmega_apply]; ring)
      have hv_rec_ev : (fun y ↦ piuVelocity γ a (ρ (t, y))
          (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) =ᶠ[𝓝 x]
          fun y ↦ v (t, y) :=
        hρ_ev.mono fun y hy ↦ piuVelocity_cons_of_prim hy
      have heqρ' : deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 := by
        have hcongr : deriv (fun y ↦ ρ (t, y) * piuVelocity γ a (ρ (t, y))
            (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) x =
            deriv (fun y ↦ ρ (t, y) * v (t, y)) x :=
          Filter.EventuallyEq.deriv_eq (hv_rec_ev.mono fun y hy ↦ by simp only [hy])
        rwa [hcongr] at heqρ
      have heqw' : deriv (fun s ↦ ρ (s, x) * h (s, x)) t +
          deriv (fun y ↦ ρ (t, y) * h (t, y) * v (t, y)) x = 0 := by
        have hcongr : deriv (fun y ↦ (ρ (t, y) * h (t, y)) *
            piuVelocity γ a (ρ (t, y))
              (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) x =
            deriv (fun y ↦ ρ (t, y) * h (t, y) * v (t, y)) x :=
          Filter.EventuallyEq.deriv_eq (hv_rec_ev.mono fun y hy ↦ by simp only [hy])
        rwa [hcongr] at heqw
      have heqz' : deriv (fun s ↦ ρ (s, x) * piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t +
          deriv (fun y ↦ ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y)) * v (t, y)) x =
            0 := by
        have hcongr : deriv (fun y ↦ (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) *
            piuVelocity γ a (ρ (t, y))
              (ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) (ρ (t, y) * h (t, y))) x =
            deriv (fun y ↦ ρ (t, y) * piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y)) * v (t, y)) x :=
          Filter.EventuallyEq.deriv_eq (hv_rec_ev.mono fun y hy ↦ by simp only [hy])
        rwa [hcongr] at heqz
      rw [deriv_mul_advection_identity hρt hρx hht hhx hvx, heqρ', mul_zero, zero_add] at heqw'
      rw [deriv_mul_advection_identity (ζ := fun p ↦ piuOmega γ a (ρ p) (v p) (h p))
        hρt hρx hωt hωx hvx, heqρ', mul_zero, zero_add] at heqz'
      have heqh : deriv (fun s ↦ h (s, x)) t + v (t, x) * deriv (fun y ↦ h (t, y)) x = 0 :=
        (mul_eq_zero.mp heqw').resolve_left hρne
      have heqω : deriv (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t +
          v (t, x) * deriv (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x = 0 :=
        (mul_eq_zero.mp heqz').resolve_left hρne
      have heqv : deriv (fun s ↦ v (s, x)) t +
          piuLambda1 γ a (ρ (t, x)) (v (t, x)) (h (t, x)) * deriv (fun y ↦ v (t, y)) x = 0 := by
        have hid := omega_identity t ht x hx hρt hρx hvt hvx hht hhx
        rw [heqω, heqh, heqρ'] at hid
        linarith
      exact ⟨hρt, hρx, hvt, hvx, hht, hhx, heqρ', heqv, heqh⟩
  refine ⟨h_equiv, fun hsol t ht x hx ↦ ?_⟩
  obtain ⟨hρt, hρx, hvt, hvx, hht, hhx, heqρ, heqv, heqh⟩ := hsol t ht x hx
  rw [omega_identity t ht x hx hρt hρx hvt hvx hht hhx, heqρ, heqv, heqh]
  ring

end ConservativeEquivalence

end Papers.arxiv_2609_15934

end

end
