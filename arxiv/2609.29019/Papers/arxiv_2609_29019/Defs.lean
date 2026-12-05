module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Hyperbolic,
   Trigonometric and Periodic Solutions of Local and Nonlocal Fokas-Lennels Equations",
   arXiv:2609.29019 (v1), https://arxiv.org/abs/2609.29019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Core Definitions and Master ODE Reduction Lemmas (`arXiv:2609.29019v1`)

Defines the local Fokas–Lennels equation (FLE), the integrable nonlocal FLE, the one-parameter
generalized FLE family, the traveling-wave ansatz, the reduced ordinary differential equations,
parameter-form Jacobi elliptic functions `jSn`, `jCn`, `jDn`, and master second-derivative
verification bridges for exact solutions in:

* Avinash Khare and Avadh Saxena, *"Hyperbolic, Trigonometric and Periodic Solutions of Local and
  Nonlocal Fokas-Lennels Equations"*, `arXiv:2609.29019v1` (2026).

## Main declarations

* `Papers.arxiv_2609_29019.IsLocalFLESolution`: classical solution predicate for
  $u_{xt} = u - i\sigma |u|^2 u_x$.
* `Papers.arxiv_2609_29019.IsNonlocalFLESolution`: classical solution predicate for
  $u_{xt}(x,t) = u(x,t) - i\sigma u(-x,-t) u(x,t) u_x(x,t)$.
* `Papers.arxiv_2609_29019.IsGenFLESolution`: classical solution predicate for
  $u_{xt} = u - i\sigma |u|^{2n} u_x$.
* `Papers.arxiv_2609_29019.travelingWaveAnsatz`: the traveling-wave ansatz
  $u(x,t) = \phi(x - vt) e^{i(kx - \omega t + \theta(x - vt))}$.
* `Papers.arxiv_2609_29019.IsPhi6ODESolution`, `Papers.arxiv_2609_29019.IsPhi6ZeroAODESolution`,
  `Papers.arxiv_2609_29019.IsGenPhiODESolution`,
  `Papers.arxiv_2609_29019.IsGenPhiZeroAODESolution`,
  `Papers.arxiv_2609_29019.IsCubicPhiODESolution`,
  `Papers.arxiv_2609_29019.IsSymmetricCubicODESolution`: reduced amplitude ODE predicates.
* `Papers.arxiv_2609_29019.jSn`, `Papers.arxiv_2609_29019.jCn`,
  `Papers.arxiv_2609_29019.jDn`, `Papers.arxiv_2609_29019.sech`: parameter-form Jacobi
  elliptic functions (`m = k^2`) and hyperbolic secant.
* `Papers.arxiv_2609_29019.isPhi6ODESolution_of_sqrt_div`,
  `Papers.arxiv_2609_29019.isPhi6ZeroAODESolution_of_mul_sqrt_div`,
  `Papers.arxiv_2609_29019.isPhi6ZeroAODESolution_of_div`,
  `Papers.arxiv_2609_29019.isCubicPhiODESolution_of_div`,
  `Papers.arxiv_2609_29019.isSymmetricCubicODESolution_of_div`: master ODE verification bridges.

## Source correspondence

* `esfle2.tex`:
  - Eq. (`\ref{1}`): `IsLocalFLESolution`.
  - Eq. (`\ref{1a}`): `IsNonlocalFLESolution`.
  - Eq. (`\ref{1b}`), (`\ref{6.1}`): `IsGenFLESolution`.
  - Eqs. (`\ref{2}`), (`\ref{7}`), (`\ref{8}`): `IsPhi6ODESolution`, `fleCoeff₁`–`fleCoeff₄`.
  - Eq. (`\ref{2.1}`): `IsPhi6ZeroAODESolution`.
  - Eqs. (`\ref{3}`), (`\ref{5.1}`), (`\ref{6.2}`): `travelingWaveAnsatz`.
  - Eqs. (`\ref{5.10}`), (`\ref{5.11}`): `nonlocalCoeff₂`, `nonlocalCoeff₃`.
  - Eqs. (`\ref{6.6}`), (`\ref{6.7}`), (`\ref{6.8}`): `IsGenPhiODESolution`,
    `IsGenPhiZeroAODESolution`, `genFleCoeff₁`–`genFleCoeff₅`.
  - Eqs. (`\ref{A1}`), (`\ref{A2}`), (`\ref{A78}`), (`\ref{A79}`): `IsCubicPhiODESolution`,
    `IsSymmetricCubicODESolution`, `halfGenCoeff₁`–`halfGenCoeff₃`,
    `symHalfGenCoeff₁`, `symHalfGenCoeff₃`.

## Formalization Notes

* In Eq. (`\ref{6.1}`), `esfle2.tex` prints $u_{xt} + u - i\sigma |u|^{2n} u_x = 0$, whereas
  Eq. (`\ref{1b}`) and the derived ODE coefficients (`\ref{6.3}`), (`\ref{6.7}`) use
  $u_{xt} = u - i\sigma |u|^{2n} u_x$. `IsGenFLESolution` uses the consistent sign from
  Eq. (`\ref{1b}`).
-/

@[expose] public section

namespace Papers.arxiv_2609_29019

/-! ### Partial Differential Equations and Traveling-Wave Ansatz -/

/-- Classical solution predicate for the local Fokas–Lennels equation
`u_{xt}(x, t) = u(x, t) - i σ |u(x, t)|^2 u_x(x, t)`. -/
def IsLocalFLESolution (σ : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∃ ux uxt : ℝ → ℝ → ℂ,
    (∀ x t : ℝ, HasDerivAt (fun x' ↦ u x' t) (ux x t) x) ∧
    (∀ x t : ℝ, HasDerivAt (fun t' ↦ ux x t') (uxt x t) t) ∧
    (∀ x t : ℝ, uxt x t =
      u x t - Complex.I * (σ : ℂ) * ((Complex.normSq (u x t) : ℝ) : ℂ) * ux x t)

/-- Unfolding identity for `IsLocalFLESolution`. -/
theorem isLocalFLESolution_def (σ : ℝ) (u : ℝ → ℝ → ℂ) :
    IsLocalFLESolution σ u ↔
      ∃ ux uxt : ℝ → ℝ → ℂ,
        (∀ x t : ℝ, HasDerivAt (fun x' ↦ u x' t) (ux x t) x) ∧
        (∀ x t : ℝ, HasDerivAt (fun t' ↦ ux x t') (uxt x t) t) ∧
        (∀ x t : ℝ, uxt x t =
          u x t - Complex.I * (σ : ℂ) * ((Complex.normSq (u x t) : ℝ) : ℂ) * ux x t) :=
  Iff.rfl

/-- Classical solution predicate for the integrable nonlocal Fokas–Lennels equation
`u_{xt}(x, t) = u(x, t) - i σ u(-x, -t) u(x, t) u_x(x, t)`. -/
def IsNonlocalFLESolution (σ : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∃ ux uxt : ℝ → ℝ → ℂ,
    (∀ x t : ℝ, HasDerivAt (fun x' ↦ u x' t) (ux x t) x) ∧
    (∀ x t : ℝ, HasDerivAt (fun t' ↦ ux x t') (uxt x t) t) ∧
    (∀ x t : ℝ, uxt x t =
      u x t - Complex.I * (σ : ℂ) * u (-x) (-t) * u x t * ux x t)

/-- Unfolding identity for `IsNonlocalFLESolution`. -/
theorem isNonlocalFLESolution_def (σ : ℝ) (u : ℝ → ℝ → ℂ) :
    IsNonlocalFLESolution σ u ↔
      ∃ ux uxt : ℝ → ℝ → ℂ,
        (∀ x t : ℝ, HasDerivAt (fun x' ↦ u x' t) (ux x t) x) ∧
        (∀ x t : ℝ, HasDerivAt (fun t' ↦ ux x t') (uxt x t) t) ∧
        (∀ x t : ℝ, uxt x t =
          u x t - Complex.I * (σ : ℂ) * u (-x) (-t) * u x t * ux x t) :=
  Iff.rfl

/-- Classical solution predicate for the one-parameter generalized Fokas–Lennels equation
`u_{xt}(x, t) = u(x, t) - i σ |u(x, t)|^{2n} u_x(x, t)`. -/
def IsGenFLESolution (n σ : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∃ ux uxt : ℝ → ℝ → ℂ,
    (∀ x t : ℝ, HasDerivAt (fun x' ↦ u x' t) (ux x t) x) ∧
    (∀ x t : ℝ, HasDerivAt (fun t' ↦ ux x t') (uxt x t) t) ∧
    (∀ x t : ℝ, uxt x t =
      u x t - Complex.I * (σ : ℂ) * (((Complex.normSq (u x t)) ^ n : ℝ) : ℂ) * ux x t)

/-- Unfolding identity for `IsGenFLESolution`. -/
theorem isGenFLESolution_def (n σ : ℝ) (u : ℝ → ℝ → ℂ) :
    IsGenFLESolution n σ u ↔
      ∃ ux uxt : ℝ → ℝ → ℂ,
        (∀ x t : ℝ, HasDerivAt (fun x' ↦ u x' t) (ux x t) x) ∧
        (∀ x t : ℝ, HasDerivAt (fun t' ↦ ux x t') (uxt x t) t) ∧
        (∀ x t : ℝ, uxt x t =
          u x t - Complex.I * (σ : ℂ) * (((Complex.normSq (u x t)) ^ n : ℝ) : ℂ) * ux x t) :=
  Iff.rfl

/-- The traveling-wave ansatz `u(x, t) = ϕ(x - v t) exp(i (k x - ω t + θ(x - v t)))`. -/
noncomputable def travelingWaveAnsatz (k ω v : ℝ) (ϕ θ : ℝ → ℝ) (x t : ℝ) : ℂ :=
  (ϕ (x - v * t) : ℂ) *
    Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ))

/-- Pointwise evaluation lemma for `travelingWaveAnsatz`. -/
@[simp]
theorem travelingWaveAnsatz_apply (k ω v : ℝ) (ϕ θ : ℝ → ℝ) (x t : ℝ) :
    travelingWaveAnsatz k ω v ϕ θ x t =
      (ϕ (x - v * t) : ℂ) *
        Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ)) :=
  rfl

/-- Squared modulus of `travelingWaveAnsatz` equals `ϕ(x - v * t) ^ 2`. -/
theorem normSq_travelingWaveAnsatz (k ω v : ℝ) (ϕ θ : ℝ → ℝ) (x t : ℝ) :
    Complex.normSq (travelingWaveAnsatz k ω v ϕ θ x t) = ϕ (x - v * t) ^ 2 := by
  rw [travelingWaveAnsatz_apply, Complex.normSq_mul, Complex.normSq_ofReal]
  have hexp : Complex.normSq
      (Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hexp, mul_one, sq]

/-! ### Reduced Amplitude ODE Predicates and Coefficient Formulas -/

/-- Twice-differentiable solution predicate for the `ϕ^6`-type amplitude ODE
`ϕ''(y) = c₁ ϕ(y)^5 + c₂ ϕ(y)^3 + c₃ ϕ(y) + c₄ / ϕ(y)^3`. -/
def IsPhi6ODESolution (c₁ c₂ c₃ c₄ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y : ℝ, ϕ'' y =
      c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y + c₄ * (ϕ y ^ 3)⁻¹)

/-- Unfolding identity for `IsPhi6ODESolution`. -/
theorem isPhi6ODESolution_def (c₁ c₂ c₃ c₄ : ℝ) (ϕ : ℝ → ℝ) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y : ℝ, ϕ'' y =
          c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y + c₄ * (ϕ y ^ 3)⁻¹) :=
  Iff.rfl

/-- Twice-differentiable solution predicate for the `A = 0` quintic amplitude ODE
`ϕ''(y) = c₁ ϕ(y)^5 + c₂ ϕ(y)^3 + c₃ ϕ(y)`. -/
def IsPhi6ZeroAODESolution (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y : ℝ, ϕ'' y = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y)

/-- Unfolding identity for `IsPhi6ZeroAODESolution`. -/
theorem isPhi6ZeroAODESolution_def (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y : ℝ, ϕ'' y = c₁ * ϕ y ^ 5 + c₂ * ϕ y ^ 3 + c₃ * ϕ y) :=
  Iff.rfl

/-- Every solution of `IsPhi6ZeroAODESolution c₁ c₂ c₃` is a solution of
`IsPhi6ODESolution c₁ c₂ c₃ 0`. -/
theorem isPhi6ODESolution_zero_iff (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsPhi6ODESolution c₁ c₂ c₃ 0 ϕ ↔ IsPhi6ZeroAODESolution c₁ c₂ c₃ ϕ := by
  simp [isPhi6ODESolution_def, isPhi6ZeroAODESolution_def]

/-- Twice-differentiable solution predicate for the generalized FLE amplitude ODE
`ϕ''(y) = c₁ ϕ(y)^{4n+1} + c₂ ϕ(y)^{2n+1} + c₃ ϕ(y) + c₄ / ϕ(y)^3 + c₅ ϕ(y)^{2n-1}`. -/
def IsGenPhiODESolution (n c₁ c₂ c₃ c₄ c₅ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y : ℝ, ϕ'' y =
      c₁ * ϕ y ^ (4 * n + 1) + c₂ * ϕ y ^ (2 * n + 1) + c₃ * ϕ y +
        c₄ * (ϕ y ^ 3)⁻¹ + c₅ * ϕ y ^ (2 * n - 1))

/-- Unfolding identity for `IsGenPhiODESolution`. -/
theorem isGenPhiODESolution_def (n c₁ c₂ c₃ c₄ c₅ : ℝ) (ϕ : ℝ → ℝ) :
    IsGenPhiODESolution n c₁ c₂ c₃ c₄ c₅ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y : ℝ, ϕ'' y =
          c₁ * ϕ y ^ (4 * n + 1) + c₂ * ϕ y ^ (2 * n + 1) + c₃ * ϕ y +
            c₄ * (ϕ y ^ 3)⁻¹ + c₅ * ϕ y ^ (2 * n - 1)) :=
  Iff.rfl

/-- Twice-differentiable solution predicate for the `A = 0` generalized FLE amplitude ODE
`ϕ''(y) = c₁ ϕ(y)^{4n+1} + c₂ ϕ(y)^{2n+1} + c₃ ϕ(y)`. -/
def IsGenPhiZeroAODESolution (n c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y : ℝ, ϕ'' y =
      c₁ * ϕ y ^ (4 * n + 1) + c₂ * ϕ y ^ (2 * n + 1) + c₃ * ϕ y)

/-- Unfolding identity for `IsGenPhiZeroAODESolution`. -/
theorem isGenPhiZeroAODESolution_def (n c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsGenPhiZeroAODESolution n c₁ c₂ c₃ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y : ℝ, ϕ'' y =
          c₁ * ϕ y ^ (4 * n + 1) + c₂ * ϕ y ^ (2 * n + 1) + c₃ * ϕ y) :=
  Iff.rfl

/-- Twice-differentiable solution predicate for the `n = 1/2, A = 0` asymmetric cubic ODE
`ϕ''(y) = c₁ ϕ(y)^3 + c₂ ϕ(y)^2 + c₃ ϕ(y)`. -/
def IsCubicPhiODESolution (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y : ℝ, ϕ'' y = c₁ * ϕ y ^ 3 + c₂ * ϕ y ^ 2 + c₃ * ϕ y)

/-- Unfolding identity for `IsCubicPhiODESolution`. -/
theorem isCubicPhiODESolution_def (c₁ c₂ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsCubicPhiODESolution c₁ c₂ c₃ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y : ℝ, ϕ'' y = c₁ * ϕ y ^ 3 + c₂ * ϕ y ^ 2 + c₃ * ϕ y) :=
  Iff.rfl

/-- Twice-differentiable solution predicate for the `n = 1/2, c₂ = 0, A = 0` symmetric cubic ODE
`ϕ''(y) = c₁ ϕ(y)^3 + c₃ ϕ(y)`. -/
def IsSymmetricCubicODESolution (c₁ c₃ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∃ ϕ' ϕ'' : ℝ → ℝ,
    (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
    (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
    (∀ y : ℝ, ϕ'' y = c₁ * ϕ y ^ 3 + c₃ * ϕ y)

/-- Unfolding identity for `IsSymmetricCubicODESolution`. -/
theorem isSymmetricCubicODESolution_def (c₁ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsSymmetricCubicODESolution c₁ c₃ ϕ ↔
      ∃ ϕ' ϕ'' : ℝ → ℝ,
        (∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) ∧
        (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
        (∀ y : ℝ, ϕ'' y = c₁ * ϕ y ^ 3 + c₃ * ϕ y) :=
  Iff.rfl

/-- Every solution of `IsSymmetricCubicODESolution c₁ c₃` solves
`IsCubicPhiODESolution c₁ 0 c₃`. -/
theorem isCubicPhiODESolution_zero_iff (c₁ c₃ : ℝ) (ϕ : ℝ → ℝ) :
    IsCubicPhiODESolution c₁ 0 c₃ ϕ ↔ IsSymmetricCubicODESolution c₁ c₃ ϕ := by
  simp [isCubicPhiODESolution_def, isSymmetricCubicODESolution_def]

/-! ### Explicit ODE Coefficient Formulas in Terms of PDE Parameters -/

/-- Coefficient `c₁ = -3 / (16 v^2)` of `ϕ^5` in the reduced FLE ODE. -/
noncomputable def fleCoeff₁ (v : ℝ) : ℝ := -(3 / (16 * v ^ 2))

/-- Coefficient `c₂ = σ (ω - v k) / (2 v^2)` of `ϕ^3` in the reduced local FLE ODE. -/
noncomputable def fleCoeff₂ (σ k ω v : ℝ) : ℝ := σ * (ω - v * k) / (2 * v ^ 2)

/-- Coefficient `c₃ = -((v k - ω)^2 + 2 A σ + 4 v) / (4 v^2)` of `ϕ` in the reduced
local FLE ODE. -/
noncomputable def fleCoeff₃ (σ k ω v A : ℝ) : ℝ :=
  -(((v * k - ω) ^ 2 + 2 * A * σ + 4 * v) / (4 * v ^ 2))

/-- Coefficient `c₄ = A^2 / v^2` of `ϕ^{-3}` in the reduced FLE ODE. -/
noncomputable def fleCoeff₄ (v A : ℝ) : ℝ := A ^ 2 / v ^ 2

/-- Modified `ϕ^3` coefficient `d₂ = -σ (ω - v k) / (2 v^2)` in the odd-amplitude nonlocal FLE
reduction. -/
noncomputable def nonlocalCoeff₂ (σ k ω v : ℝ) : ℝ := -(σ * (ω - v * k) / (2 * v ^ 2))

/-- Modified `ϕ` coefficient `d₃ = -((v k - ω)^2 - 2 A σ + 4 v) / (4 v^2)` in the
odd-amplitude nonlocal FLE reduction. -/
noncomputable def nonlocalCoeff₃ (σ k ω v A : ℝ) : ℝ :=
  -(((v * k - ω) ^ 2 - 2 * A * σ + 4 * v) / (4 * v ^ 2))

/-- Coefficient `c₁ = -(2n + 1) / (4 v^2 (n + 1)^2)` of `ϕ^{4n+1}` in the generalized FLE ODE. -/
noncomputable def genFleCoeff₁ (n v : ℝ) : ℝ := -((2 * n + 1) / (4 * v ^ 2 * (n + 1) ^ 2))

/-- Coefficient `c₂ = σ (ω - v k) / (2 v^2)` of `ϕ^{2n+1}` in the generalized FLE ODE. -/
noncomputable def genFleCoeff₂ (σ k ω v : ℝ) : ℝ := σ * (ω - v * k) / (2 * v ^ 2)

/-- Coefficient `c₃ = -((v k - ω)^2 + 4 v) / (4 v^2)` of `ϕ` in the generalized FLE ODE. -/
noncomputable def genFleCoeff₃ (k ω v : ℝ) : ℝ := -(((v * k - ω) ^ 2 + 4 * v) / (4 * v ^ 2))

/-- Coefficient `c₄ = A^2 / v^2` of `ϕ^{-3}` in the generalized FLE ODE. -/
noncomputable def genFleCoeff₄ (v A : ℝ) : ℝ := A ^ 2 / v ^ 2

/-- Coefficient `c₅ = -n σ A / (v^2 (n + 1))` of `ϕ^{2n-1}` in the generalized FLE ODE. -/
noncomputable def genFleCoeff₅ (n σ v A : ℝ) : ℝ := -(n * σ * A / (v ^ 2 * (n + 1)))

/-- Coefficient `c₁ = -2 / (9 v^2)` for the `n = 1/2` specialization. -/
noncomputable def halfGenCoeff₁ (v : ℝ) : ℝ := -(2 / (9 * v ^ 2))

/-- Coefficient `c₂ = σ (ω - v k) / (2 v^2)` for the `n = 1/2` specialization. -/
noncomputable def halfGenCoeff₂ (σ k ω v : ℝ) : ℝ := σ * (ω - v * k) / (2 * v ^ 2)

/-- Coefficient `c₃ = -((v k - ω)^2 + 4 v) / (4 v^2)` for the `n = 1/2` specialization. -/
noncomputable def halfGenCoeff₃ (k ω v : ℝ) : ℝ := -(((v * k - ω) ^ 2 + 4 * v) / (4 * v ^ 2))

/-- Coefficient `c₁ = -2 / (9 v^2)` for the `n = 1/2, c₂ = 0` specialization. -/
noncomputable def symHalfGenCoeff₁ (v : ℝ) : ℝ := -(2 / (9 * v ^ 2))

/-- Coefficient `c₃ = -1 / v` for the `n = 1/2, c₂ = 0` specialization (`ω = v k`). -/
noncomputable def symHalfGenCoeff₃ (v : ℝ) : ℝ := -(1 / v)

@[simp]
theorem fleCoeff₁_def (v : ℝ) : fleCoeff₁ v = -(3 / (16 * v ^ 2)) := rfl

@[simp]
theorem fleCoeff₂_def (σ k ω v : ℝ) : fleCoeff₂ σ k ω v = σ * (ω - v * k) / (2 * v ^ 2) := rfl

@[simp]
theorem fleCoeff₃_def (σ k ω v A : ℝ) :
    fleCoeff₃ σ k ω v A = -(((v * k - ω) ^ 2 + 2 * A * σ + 4 * v) / (4 * v ^ 2)) := rfl

@[simp]
theorem fleCoeff₄_def (v A : ℝ) : fleCoeff₄ v A = A ^ 2 / v ^ 2 := rfl

@[simp]
theorem nonlocalCoeff₂_def (σ k ω v : ℝ) :
    nonlocalCoeff₂ σ k ω v = -(σ * (ω - v * k) / (2 * v ^ 2)) := rfl

@[simp]
theorem nonlocalCoeff₃_def (σ k ω v A : ℝ) :
    nonlocalCoeff₃ σ k ω v A = -(((v * k - ω) ^ 2 - 2 * A * σ + 4 * v) / (4 * v ^ 2)) := rfl

@[simp]
theorem genFleCoeff₁_def (n v : ℝ) :
    genFleCoeff₁ n v = -((2 * n + 1) / (4 * v ^ 2 * (n + 1) ^ 2)) := rfl

@[simp]
theorem genFleCoeff₂_def (σ k ω v : ℝ) :
    genFleCoeff₂ σ k ω v = σ * (ω - v * k) / (2 * v ^ 2) := rfl

@[simp]
theorem genFleCoeff₃_def (k ω v : ℝ) :
    genFleCoeff₃ k ω v = -(((v * k - ω) ^ 2 + 4 * v) / (4 * v ^ 2)) := rfl

@[simp]
theorem genFleCoeff₄_def (v A : ℝ) : genFleCoeff₄ v A = A ^ 2 / v ^ 2 := rfl

@[simp]
theorem genFleCoeff₅_def (n σ v A : ℝ) :
    genFleCoeff₅ n σ v A = -(n * σ * A / (v ^ 2 * (n + 1))) := rfl

@[simp]
theorem halfGenCoeff₁_def (v : ℝ) : halfGenCoeff₁ v = -(2 / (9 * v ^ 2)) := rfl

@[simp]
theorem halfGenCoeff₂_def (σ k ω v : ℝ) :
    halfGenCoeff₂ σ k ω v = σ * (ω - v * k) / (2 * v ^ 2) := rfl

@[simp]
theorem halfGenCoeff₃_def (k ω v : ℝ) :
    halfGenCoeff₃ k ω v = -(((v * k - ω) ^ 2 + 4 * v) / (4 * v ^ 2)) := rfl

@[simp]
theorem symHalfGenCoeff₁_def (v : ℝ) : symHalfGenCoeff₁ v = -(2 / (9 * v ^ 2)) := rfl

@[simp]
theorem symHalfGenCoeff₃_def (v : ℝ) : symHalfGenCoeff₃ v = -(1 / v) := rfl

/-! ### Parameter-Form Jacobi Elliptic Functions (`m = k^2`) and `sech` -/

/-- Jacobi elliptic sine `sn(u, m)` parameterized by `m = k^2` (`0 ≤ m ≤ 1`). -/
noncomputable def jSn (m u : ℝ) : ℝ := TauCeti.Real.jacobiSnExt (Real.sqrt m) u

/-- Jacobi elliptic cosine `cn(u, m)` parameterized by `m = k^2` (`0 ≤ m ≤ 1`). -/
noncomputable def jCn (m u : ℝ) : ℝ := TauCeti.Real.jacobiCnExt (Real.sqrt m) u

/-- Jacobi elliptic delta amplitude `dn(u, m)` parameterized by `m = k^2` (`0 ≤ m ≤ 1`). -/
noncomputable def jDn (m u : ℝ) : ℝ := TauCeti.Real.jacobiDnExt (Real.sqrt m) u

/-- Hyperbolic secant `sech(u) = (cosh u)⁻¹`. -/
noncomputable def sech (u : ℝ) : ℝ := (Real.cosh u)⁻¹

@[simp]
theorem jSn_zero (m : ℝ) : jSn m 0 = 0 := TauCeti.Real.jacobiSnExt_zero (Real.sqrt m)

@[simp]
theorem jCn_zero (m : ℝ) : jCn m 0 = 1 := TauCeti.Real.jacobiCnExt_zero (Real.sqrt m)

@[simp]
theorem jDn_zero (m : ℝ) : jDn m 0 = 1 := TauCeti.Real.jacobiDnExt_zero (Real.sqrt m)

@[simp]
theorem jSn_neg (m u : ℝ) : jSn m (-u) = -jSn m u := TauCeti.Real.jacobiSnExt_neg (Real.sqrt m) u

@[simp]
theorem jCn_neg (m u : ℝ) : jCn m (-u) = jCn m u := TauCeti.Real.jacobiCnExt_neg (Real.sqrt m) u

@[simp]
theorem jDn_neg (m u : ℝ) : jDn m (-u) = jDn m u := TauCeti.Real.jacobiDnExt_neg (Real.sqrt m) u

@[simp]
theorem jSn_zero_param : jSn 0 = Real.sin := by
  ext u
  simp [jSn]

@[simp]
theorem jCn_zero_param : jCn 0 = Real.cos := by
  ext u
  simp [jCn]

@[simp]
theorem jDn_zero_param : jDn 0 = fun _ ↦ 1 := by
  ext u
  simp [jDn]

@[simp]
theorem jSn_one_param : jSn 1 = Real.tanh := by
  ext u
  simp [jSn]

@[simp]
theorem jCn_one_param : jCn 1 = sech := by
  ext u
  simp [jCn, sech]

@[simp]
theorem jDn_one_param : jDn 1 = sech := by
  ext u
  simp [jDn, sech]

/-- Pythagorean identity `sn(u, m)^2 + cn(u, m)^2 = 1`. -/
@[simp]
theorem jSn_sq_add_jCn_sq (m u : ℝ) : jSn m u ^ 2 + jCn m u ^ 2 = 1 :=
  TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq (Real.sqrt m) u

/-- Elliptic energy identity `dn(u, m)^2 + m * sn(u, m)^2 = 1` for `0 ≤ m`. -/
theorem jDn_sq_add_mul_jSn_sq {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    jDn m u ^ 2 + m * jSn m u ^ 2 = 1 := by
  have h := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq (Real.sqrt m) u
  rwa [Real.sq_sqrt hm] at h

/-- Strict positivity `0 < dn(u, m)` for `0 ≤ m ≤ 1`. -/
theorem jDn_pos_of_mem_Icc {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (u : ℝ) :
    0 < jDn m u := by
  have hk : (Real.sqrt m) ^ 2 ≤ 1 := by rwa [Real.sq_sqrt hm0]
  exact TauCeti.Real.jacobiDnExt_pos_of_sq_le_one hk u

/-- Universal bound `|sn(u, m)| ≤ 1`. -/
theorem abs_jSn_le_one (m u : ℝ) : |jSn m u| ≤ 1 :=
  TauCeti.Real.abs_jacobiSnExt_le_one (Real.sqrt m) u

/-- Universal bound `|cn(u, m)| ≤ 1`. -/
theorem abs_jCn_le_one (m u : ℝ) : |jCn m u| ≤ 1 :=
  TauCeti.Real.abs_jacobiCnExt_le_one (Real.sqrt m) u

/-- Universal bound `|dn(u, m)| ≤ 1`. -/
theorem abs_jDn_le_one (m u : ℝ) : |jDn m u| ≤ 1 :=
  TauCeti.Real.abs_jacobiDnExt_le_one (Real.sqrt m) u

/-- Derivative of `sn(·, m)`: `d/du sn(u, m) = cn(u, m) * dn(u, m)`. -/
theorem hasDerivAt_jSn (m u : ℝ) : HasDerivAt (jSn m) (jCn m u * jDn m u) u :=
  TauCeti.Real.hasDerivAt_jacobiSnExt (Real.sqrt m) u

/-- Derivative of `cn(·, m)`: `d/du cn(u, m) = -sn(u, m) * dn(u, m)`. -/
theorem hasDerivAt_jCn (m u : ℝ) : HasDerivAt (jCn m) (-jSn m u * jDn m u) u :=
  TauCeti.Real.hasDerivAt_jacobiCnExt (Real.sqrt m) u

/-- Derivative of `dn(·, m)` for `0 ≤ m`: `d/du dn(u, m) = -m * sn(u, m) * cn(u, m)`. -/
theorem hasDerivAt_jDn {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    HasDerivAt (jDn m) (-m * jSn m u * jCn m u) u := by
  have h := TauCeti.Real.hasDerivAt_jacobiDnExt (Real.sqrt m) u
  have hsq : -(Real.sqrt m) ^ 2 = -m := by rw [Real.sq_sqrt hm]
  rwa [hsq] at h

@[simp]
theorem sech_zero : sech 0 = 1 := by simp [sech]

@[simp]
theorem sech_neg (u : ℝ) : sech (-u) = sech u := by simp [sech]

theorem sech_pos (u : ℝ) : 0 < sech u := inv_pos.mpr (Real.cosh_pos u)

theorem sech_ne_zero (u : ℝ) : sech u ≠ 0 := (sech_pos u).ne'

theorem sech_le_one (u : ℝ) : sech u ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_cosh u)

theorem sech_sq_add_tanh_sq (u : ℝ) : sech u ^ 2 + Real.tanh u ^ 2 = 1 := by
  have h := _root_.Real.one_sub_tanh_sq u
  simp only [sech, one_div, ← inv_pow] at h ⊢
  linarith

theorem hasDerivAt_sech (u : ℝ) : HasDerivAt sech (-Real.tanh u * sech u) u :=
  _root_.Real.hasDerivAt_inv_cosh u

/-! ### Master ODE Differentiation Bridges -/

/-- Master verification bridge for square-root quotient ansätze `ϕ(y) = A * √(P(y) / Q(y))`
with `A ≠ 0`, `P(y) > 0`, and `Q(y) > 0` solving `ϕ'' = c₁ ϕ^5 + c₂ ϕ^3 + c₃ ϕ + c₄ / ϕ^3`. -/
theorem isPhi6ODESolution_of_sqrt_div
    {A c₁ c₂ c₃ c₄ : ℝ} (hA : A ≠ 0) {P P' P'' Q Q' Q'' : ℝ → ℝ}
    (hP_pos : ∀ y : ℝ, 0 < P y) (hQ_pos : ∀ y : ℝ, 0 < Q y)
    (hP' : ∀ y : ℝ, HasDerivAt P (P' y) y)
    (hP'' : ∀ y : ℝ, HasDerivAt P' (P'' y) y)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y : ℝ,
      A ^ 4 * (2 * P y * ((P'' y * Q y - P y * Q'' y) * Q y -
        2 * Q' y * (P' y * Q y - P y * Q' y)) - (P' y * Q y - P y * Q' y) ^ 2) =
      4 * (c₁ * A ^ 8 * P y ^ 4 + c₂ * A ^ 6 * P y ^ 3 * Q y +
        c₃ * A ^ 4 * P y ^ 2 * Q y ^ 2 + c₄ * Q y ^ 4)) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ A * Real.sqrt (P y / Q y)) := by
  let R : ℝ → ℝ := fun y ↦ P y / Q y
  let R' : ℝ → ℝ := fun y ↦ (P' y * Q y - P y * Q' y) / Q y ^ 2
  let R'' : ℝ → ℝ := fun y ↦
    ((P'' y * Q y - P y * Q'' y) * Q y - 2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3
  have hR_pos : ∀ y : ℝ, 0 < R y := fun y ↦ div_pos (hP_pos y) (hQ_pos y)
  have hR' : ∀ y : ℝ, HasDerivAt R (R' y) y := fun y ↦
    (hP' y).div (hQ' y) (hQ_pos y).ne'
  have hR'' : ∀ y : ℝ, HasDerivAt R' (R'' y) y := by
    intro y
    have hnum : HasDerivAt (fun t ↦ P' t * Q t - P t * Q' t)
        (P'' y * Q y + P' y * Q' y - (P' y * Q' y + P y * Q'' y)) y :=
      ((hP'' y).mul (hQ' y)).sub ((hP' y).mul (hQ'' y))
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q y ^ 1 * Q' y) y :=
      (hQ' y).pow 2
    have hq := hnum.div hden (pow_ne_zero 2 (hQ_pos y).ne')
    refine hq.congr_deriv ?_
    have hQ0 : Q y ≠ 0 := (hQ_pos y).ne'
    dsimp [R'']
    field_simp [hQ0]
    ring
  let ϕ' : ℝ → ℝ := fun y ↦ A * (R' y / (2 * Real.sqrt (R y)))
  let ϕ'' : ℝ → ℝ := fun y ↦
    A * ((2 * R'' y * R y - R' y ^ 2) / (4 * (Real.sqrt (R y)) ^ 3))
  refine ⟨ϕ', ϕ'', ?_, ?_, ?_⟩
  · intro y
    exact ((hR' y).sqrt (hR_pos y).ne').const_mul A
  · intro y
    have hsqR : ∀ t : ℝ, Real.sqrt (R t) ≠ 0 := fun t ↦ (Real.sqrt_pos.mpr (hR_pos t)).ne'
    have hden : HasDerivAt (fun t ↦ 2 * Real.sqrt (R t))
        (2 * (R' y / (2 * Real.sqrt (R y)))) y :=
      ((hR' y).sqrt (hR_pos y).ne').const_mul 2
    have hq := ((hR'' y).div hden (mul_ne_zero two_ne_zero (hsqR y))).const_mul A
    refine hq.congr_deriv ?_
    have hs0 : Real.sqrt (R y) ≠ 0 := hsqR y
    have hs_sq : Real.sqrt (R y) ^ 2 = R y := Real.sq_sqrt (hR_pos y).le
    dsimp [ϕ'']
    have hrel :
        A * ((R'' y * (2 * Real.sqrt (R y)) - R' y * (2 * (R' y / (2 * Real.sqrt (R y))))) /
          (2 * Real.sqrt (R y)) ^ 2) * (4 * Real.sqrt (R y) ^ 3) =
        A * ((2 * R'' y * R y - R' y ^ 2) / (4 * Real.sqrt (R y) ^ 3)) *
          (4 * Real.sqrt (R y) ^ 3) := by
      field_simp [hs0]
      rw [hs_sq]
      ring
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs0)) hrel
  · intro y
    have hQ0 : Q y ≠ 0 := (hQ_pos y).ne'
    have hs_pos : 0 < Real.sqrt (R y) := Real.sqrt_pos.mpr (hR_pos y)
    have hs0 : Real.sqrt (R y) ≠ 0 := hs_pos.ne'
    have hs_sq : Real.sqrt (R y) ^ 2 = P y / Q y := Real.sq_sqrt (hR_pos y).le
    have hsr4 : Real.sqrt (R y) ^ 4 = (P y / Q y) ^ 2 := by
      calc
        Real.sqrt (R y) ^ 4 = (Real.sqrt (R y) ^ 2) ^ 2 := by ring
        _ = (P y / Q y) ^ 2 := by rw [hs_sq]
    have halg_y := hAlg y
    dsimp [ϕ'', R'', R']
    change A * ((2 * (((P'' y * Q y - P y * Q'' y) * Q y -
        2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3) * (P y / Q y) -
        ((P' y * Q y - P y * Q' y) / Q y ^ 2) ^ 2) / (4 * Real.sqrt (R y) ^ 3)) =
      c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
        c₃ * (A * Real.sqrt (R y)) + c₄ * ((A * Real.sqrt (R y)) ^ 3)⁻¹
    have hmul :
        A * ((2 * (((P'' y * Q y - P y * Q'' y) * Q y -
          2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3) * (P y / Q y) -
          ((P' y * Q y - P y * Q' y) / Q y ^ 2) ^ 2) / (4 * Real.sqrt (R y) ^ 3)) *
          (4 * A ^ 3 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
        (c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
          c₃ * (A * Real.sqrt (R y)) + c₄ * ((A * Real.sqrt (R y)) ^ 3)⁻¹) *
          (4 * A ^ 3 * Q y ^ 4 * Real.sqrt (R y) ^ 3) := by
      have hsub4 : Real.sqrt (R y) ^ 4 = (P y / Q y) ^ 2 := hsr4
      have hsub6 : Real.sqrt (R y) ^ 6 = (P y / Q y) ^ 3 := by
        calc
          Real.sqrt (R y) ^ 6 = (Real.sqrt (R y) ^ 2) ^ 3 := by ring
          _ = (P y / Q y) ^ 3 := by rw [hs_sq]
      have hsub8 : Real.sqrt (R y) ^ 8 = (P y / Q y) ^ 4 := by
        calc
          Real.sqrt (R y) ^ 8 = (Real.sqrt (R y) ^ 2) ^ 4 := by ring
          _ = (P y / Q y) ^ 4 := by rw [hs_sq]
      have hlhs :
          A * ((2 * (((P'' y * Q y - P y * Q'' y) * Q y -
            2 * Q' y * (P' y * Q y - P y * Q' y)) / Q y ^ 3) * (P y / Q y) -
            ((P' y * Q y - P y * Q' y) / Q y ^ 2) ^ 2) / (4 * Real.sqrt (R y) ^ 3)) *
            (4 * A ^ 3 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
          A ^ 4 * (2 * P y * ((P'' y * Q y - P y * Q'' y) * Q y -
            2 * Q' y * (P' y * Q y - P y * Q' y)) - (P' y * Q y - P y * Q' y) ^ 2) := by
        field_simp [hs0, hQ0]
      have hrhs :
          (c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
            c₃ * (A * Real.sqrt (R y)) + c₄ * ((A * Real.sqrt (R y)) ^ 3)⁻¹) *
            (4 * A ^ 3 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
          4 * (c₁ * A ^ 8 * P y ^ 4 + c₂ * A ^ 6 * P y ^ 3 * Q y +
            c₃ * A ^ 4 * P y ^ 2 * Q y ^ 2 + c₄ * Q y ^ 4) := by
        calc
          (c₁ * (A * Real.sqrt (R y)) ^ 5 + c₂ * (A * Real.sqrt (R y)) ^ 3 +
              c₃ * (A * Real.sqrt (R y)) + c₄ * ((A * Real.sqrt (R y)) ^ 3)⁻¹) *
              (4 * A ^ 3 * Q y ^ 4 * Real.sqrt (R y) ^ 3) =
            4 * c₁ * A ^ 8 * Q y ^ 4 * Real.sqrt (R y) ^ 8 +
              4 * c₂ * A ^ 6 * Q y ^ 4 * Real.sqrt (R y) ^ 6 +
              4 * c₃ * A ^ 4 * Q y ^ 4 * Real.sqrt (R y) ^ 4 +
              4 * c₄ * Q y ^ 4 * ((A ^ 3 * Real.sqrt (R y) ^ 3) *
                ((A * Real.sqrt (R y)) ^ 3)⁻¹) := by ring
          _ = 4 * c₁ * A ^ 8 * Q y ^ 4 * (P y / Q y) ^ 4 +
              4 * c₂ * A ^ 6 * Q y ^ 4 * (P y / Q y) ^ 3 +
              4 * c₃ * A ^ 4 * Q y ^ 4 * (P y / Q y) ^ 2 +
              4 * c₄ * Q y ^ 4 * 1 := by
            rw [hsub8, hsub6, hsub4,
              show A ^ 3 * Real.sqrt (R y) ^ 3 = (A * Real.sqrt (R y)) ^ 3 by ring,
              mul_inv_cancel₀ (pow_ne_zero 3 (mul_ne_zero hA hs0))]
          _ = 4 * (c₁ * A ^ 8 * P y ^ 4 + c₂ * A ^ 6 * P y ^ 3 * Q y +
              c₃ * A ^ 4 * P y ^ 2 * Q y ^ 2 + c₄ * Q y ^ 4) := by
            field_simp [hQ0]
      rw [hlhs, hrhs]
      exact halg_y
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hA))
        (pow_ne_zero 4 hQ0)) (pow_ne_zero 3 hs0)) hmul

/-- Master verification bridge for signed-numerator ansätze `ϕ(y) = A * N(y) / √(Q(y))`
with `Q(y) > 0` solving `ϕ'' = c₁ ϕ^5 + c₂ ϕ^3 + c₃ ϕ`. -/
theorem isPhi6ZeroAODESolution_of_mul_sqrt_div
    {A c₁ c₂ c₃ : ℝ} {N N' N'' Q Q' Q'' : ℝ → ℝ}
    (hQ_pos : ∀ y : ℝ, 0 < Q y)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y : ℝ,
      4 * N'' y * Q y ^ 2 - 4 * N' y * Q' y * Q y -
        2 * N y * Q'' y * Q y + 3 * N y * Q' y ^ 2 =
      4 * N y * (c₁ * A ^ 4 * N y ^ 4 + c₂ * A ^ 2 * N y ^ 2 * Q y +
        c₃ * Q y ^ 2)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * N y / Real.sqrt (Q y)) := by
  let S : ℝ → ℝ := fun y ↦ Real.sqrt (Q y)
  have hS_pos : ∀ y : ℝ, 0 < S y := fun y ↦ Real.sqrt_pos.mpr (hQ_pos y)
  have hS' : ∀ y : ℝ, HasDerivAt S (Q' y / (2 * S y)) y := fun y ↦
    (hQ' y).sqrt (hQ_pos y).ne'
  let ϕ' : ℝ → ℝ := fun y ↦
    A * ((2 * N' y * Q y - N y * Q' y) / (2 * Q y * S y))
  let ϕ'' : ℝ → ℝ := fun y ↦
    A * ((4 * N'' y * Q y ^ 2 - 4 * N' y * Q' y * Q y -
      2 * N y * Q'' y * Q y + 3 * N y * Q' y ^ 2) / (4 * Q y ^ 2 * S y))
  refine ⟨ϕ', ϕ'', ?_, ?_, ?_⟩
  · intro y
    have hq := ((hN' y).div (hS' y) (hS_pos y).ne').const_mul A
    have hq' : HasDerivAt (fun t ↦ A * N t / Real.sqrt (Q t))
        (A * ((N' y * S y - N y * (Q' y / (2 * S y))) / S y ^ 2)) y := by
      convert hq using 1
      ext t
      dsimp [S]
      ring
    refine hq'.congr_deriv ?_
    have hQ0 : Q y ≠ 0 := (hQ_pos y).ne'
    have hS0 : S y ≠ 0 := (hS_pos y).ne'
    have hS2 : S y ^ 2 = Q y := Real.sq_sqrt (hQ_pos y).le
    dsimp [ϕ']
    have hrel :
        A * ((N' y * S y - N y * (Q' y / (2 * S y))) / S y ^ 2) * (2 * Q y * S y) =
        A * ((2 * N' y * Q y - N y * Q' y) / (2 * Q y * S y)) * (2 * Q y * S y) := by
      field_simp [hQ0, hS0]
      rw [hS2]
      ring
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hQ0) hS0) hrel
  · intro y
    have hQ0 : Q y ≠ 0 := (hQ_pos y).ne'
    have hS0 : S y ≠ 0 := (hS_pos y).ne'
    have hS2 : S y ^ 2 = Q y := Real.sq_sqrt (hQ_pos y).le
    have hnum : HasDerivAt (fun t ↦ 2 * N' t * Q t - N t * Q' t)
        (2 * N'' y * Q y + 2 * N' y * Q' y - (N' y * Q' y + N y * Q'' y)) y :=
      (((hN'' y).const_mul 2).mul (hQ' y)).sub ((hN' y).mul (hQ'' y))
    have hden : HasDerivAt (fun t ↦ 2 * Q t * S t)
        (2 * Q' y * S y + 2 * Q y * (Q' y / (2 * S y))) y :=
      (((hQ' y).const_mul 2).mul (hS' y))
    have hq := (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hQ0) hS0)).const_mul A
    refine hq.congr_deriv ?_
    dsimp [ϕ'']
    have hrel :
        A * (((2 * N'' y * Q y + 2 * N' y * Q' y - (N' y * Q' y + N y * Q'' y)) *
          (2 * Q y * S y) - (2 * N' y * Q y - N y * Q' y) *
          (2 * Q' y * S y + 2 * Q y * (Q' y / (2 * S y)))) / (2 * Q y * S y) ^ 2) *
          (4 * Q y ^ 2 * S y ^ 3) =
        A * ((4 * N'' y * Q y ^ 2 - 4 * N' y * Q' y * Q y -
          2 * N y * Q'' y * Q y + 3 * N y * Q' y ^ 2) / (4 * Q y ^ 2 * S y)) *
          (4 * Q y ^ 2 * S y ^ 3) := by
      field_simp [hQ0, hS0]
      rw [hS2]
      ring
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hQ0)) (pow_ne_zero 3 hS0)) hrel
  · intro y
    have hQ0 : Q y ≠ 0 := (hQ_pos y).ne'
    have hS0 : S y ≠ 0 := (hS_pos y).ne'
    have hS2 : S y ^ 2 = Q y := Real.sq_sqrt (hQ_pos y).le
    have hS4 : S y ^ 4 = Q y ^ 2 := by
      calc
        S y ^ 4 = (S y ^ 2) ^ 2 := by ring
        _ = Q y ^ 2 := by rw [hS2]
    dsimp [ϕ'']
    change A * ((4 * N'' y * Q y ^ 2 - 4 * N' y * Q' y * Q y -
        2 * N y * Q'' y * Q y + 3 * N y * Q' y ^ 2) / (4 * Q y ^ 2 * S y)) =
      c₁ * (A * N y / S y) ^ 5 + c₂ * (A * N y / S y) ^ 3 + c₃ * (A * N y / S y)
    have h5 : (A * N y / S y) ^ 5 = A ^ 5 * N y ^ 5 / (Q y ^ 2 * S y) := by
      calc
        (A * N y / S y) ^ 5 = A ^ 5 * N y ^ 5 / (S y ^ 4 * S y) := by ring
        _ = A ^ 5 * N y ^ 5 / (Q y ^ 2 * S y) := by rw [hS4]
    have h3 : (A * N y / S y) ^ 3 = A ^ 3 * N y ^ 3 / (Q y * S y) := by
      calc
        (A * N y / S y) ^ 3 = A ^ 3 * N y ^ 3 / (S y ^ 2 * S y) := by ring
        _ = A ^ 3 * N y ^ 3 / (Q y * S y) := by rw [hS2]
    rw [h5, h3]
    have halg_y := hAlg y
    have hrel :
        A * ((4 * N'' y * Q y ^ 2 - 4 * N' y * Q' y * Q y -
          2 * N y * Q'' y * Q y + 3 * N y * Q' y ^ 2) / (4 * Q y ^ 2 * S y)) *
          (4 * Q y ^ 2 * S y) =
        (c₁ * (A ^ 5 * N y ^ 5 / (Q y ^ 2 * S y)) +
          c₂ * (A ^ 3 * N y ^ 3 / (Q y * S y)) +
          c₃ * (A * N y / S y)) * (4 * Q y ^ 2 * S y) := by
      field_simp [hQ0, hS0]
      linear_combination A * halg_y
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hQ0)) hS0) hrel

/-- Master verification bridge for rational ansätze `ϕ(y) = N(y) / Q(y)` with `Q(y) ≠ 0`
solving `ϕ'' = c₁ ϕ^5 + c₂ ϕ^3 + c₃ ϕ`. -/
theorem isPhi6ZeroAODESolution_of_div
    {c₁ c₂ c₃ : ℝ} {N N' N'' Q Q' Q'' : ℝ → ℝ}
    (hQ_ne : ∀ y : ℝ, Q y ≠ 0)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y : ℝ,
      ((N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y)) * Q y ^ 2 =
      c₁ * N y ^ 5 + c₂ * N y ^ 3 * Q y ^ 2 + c₃ * N y * Q y ^ 4) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ N y / Q y) := by
  let ϕ' : ℝ → ℝ := fun y ↦ (N' y * Q y - N y * Q' y) / Q y ^ 2
  let ϕ'' : ℝ → ℝ := fun y ↦
    ((N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y)) / Q y ^ 3
  refine ⟨ϕ', ϕ'', ?_, ?_, ?_⟩
  · intro y
    exact (hN' y).div (hQ' y) (hQ_ne y)
  · intro y
    have hnum : HasDerivAt (fun t ↦ N' t * Q t - N t * Q' t)
        (N'' y * Q y + N' y * Q' y - (N' y * Q' y + N y * Q'' y)) y :=
      ((hN'' y).mul (hQ' y)).sub ((hN' y).mul (hQ'' y))
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q y ^ 1 * Q' y) y :=
      (hQ' y).pow 2
    have hq := hnum.div hden (pow_ne_zero 2 (hQ_ne y))
    refine hq.congr_deriv ?_
    have hQ0 := hQ_ne y
    dsimp [ϕ'']
    field_simp [hQ0]
    ring
  · intro y
    have hQ0 := hQ_ne y
    dsimp [ϕ'']
    have halg_y := hAlg y
    have hrel :
        ((N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y)) / Q y ^ 3 *
          Q y ^ 5 =
        (c₁ * (N y / Q y) ^ 5 + c₂ * (N y / Q y) ^ 3 + c₃ * (N y / Q y)) * Q y ^ 5 := by
      field_simp [hQ0]
      linear_combination halg_y
    exact mul_right_cancel₀ (pow_ne_zero 5 hQ0) hrel

/-- Master verification bridge for rational ansätze `ϕ(y) = N(y) / Q(y)` with `Q(y) ≠ 0`
solving the asymmetric cubic ODE `ϕ'' = c₁ ϕ^3 + c₂ ϕ^2 + c₃ ϕ`. -/
theorem isCubicPhiODESolution_of_div
    {c₁ c₂ c₃ : ℝ} {N N' N'' Q Q' Q'' : ℝ → ℝ}
    (hQ_ne : ∀ y : ℝ, Q y ≠ 0)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y : ℝ,
      (N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y) =
      c₁ * N y ^ 3 + c₂ * N y ^ 2 * Q y + c₃ * N y * Q y ^ 2) :
    IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ N y / Q y) := by
  let ϕ' : ℝ → ℝ := fun y ↦ (N' y * Q y - N y * Q' y) / Q y ^ 2
  let ϕ'' : ℝ → ℝ := fun y ↦
    ((N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y)) / Q y ^ 3
  refine ⟨ϕ', ϕ'', ?_, ?_, ?_⟩
  · intro y
    exact (hN' y).div (hQ' y) (hQ_ne y)
  · intro y
    have hnum : HasDerivAt (fun t ↦ N' t * Q t - N t * Q' t)
        (N'' y * Q y + N' y * Q' y - (N' y * Q' y + N y * Q'' y)) y :=
      ((hN'' y).mul (hQ' y)).sub ((hN' y).mul (hQ'' y))
    have hden : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q y ^ 1 * Q' y) y :=
      (hQ' y).pow 2
    have hq := hnum.div hden (pow_ne_zero 2 (hQ_ne y))
    refine hq.congr_deriv ?_
    have hQ0 := hQ_ne y
    dsimp [ϕ'']
    field_simp [hQ0]
    ring
  · intro y
    have hQ0 := hQ_ne y
    dsimp [ϕ'']
    have halg_y := hAlg y
    have hrel :
        ((N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y)) / Q y ^ 3 *
          Q y ^ 3 =
        (c₁ * (N y / Q y) ^ 3 + c₂ * (N y / Q y) ^ 2 + c₃ * (N y / Q y)) * Q y ^ 3 := by
      field_simp [hQ0]
      linear_combination halg_y
    exact mul_right_cancel₀ (pow_ne_zero 3 hQ0) hrel

/-- Master verification bridge for rational ansätze `ϕ(y) = N(y) / Q(y)` with `Q(y) ≠ 0`
solving the symmetric cubic ODE `ϕ'' = c₁ ϕ^3 + c₃ ϕ`. -/
theorem isSymmetricCubicODESolution_of_div
    {c₁ c₃ : ℝ} {N N' N'' Q Q' Q'' : ℝ → ℝ}
    (hQ_ne : ∀ y : ℝ, Q y ≠ 0)
    (hN' : ∀ y : ℝ, HasDerivAt N (N' y) y)
    (hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y : ℝ,
      (N'' y * Q y - N y * Q'' y) * Q y - 2 * Q' y * (N' y * Q y - N y * Q' y) =
      c₁ * N y ^ 3 + c₃ * N y * Q y ^ 2) :
    IsSymmetricCubicODESolution c₁ c₃ (fun y ↦ N y / Q y) := by
  rw [← isCubicPhiODESolution_zero_iff]
  refine isCubicPhiODESolution_of_div hQ_ne hN' hN'' hQ' hQ'' ?_
  intro y
  simpa using hAlg y

end Papers.arxiv_2609_29019
