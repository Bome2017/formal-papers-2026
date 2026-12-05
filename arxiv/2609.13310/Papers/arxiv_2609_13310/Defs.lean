module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Polymerase-Mediated Quasispecies Dynamics: Core Definitions

This module formalizes the state spaces, biologically feasible bounded domains $\mathcal{D}$ and
$\tilde{\mathcal{D}}$, invariant hyperplane $\mathcal{A}$, six-dimensional open parameter domain
$\Omega \subseteq \mathbb{R}^6$, auxiliary parameter functions $\alpha, \beta, \kappa, \delta$,
the delayed and non-delayed dynamical systems for both the four-variable full polymerase-mediated
quasispecies model and the three-variable defective viral genome (DVG) complementation model, and
the canonical subspace embedding $(x_0, x_1, p) \mapsto (x_0, x_1, p, 0)$ under standard Lean
axioms, from Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, and Josep
Sardanyés, *Polymerase-mediated quasispecies dynamics: bifurcations, complementation, and
robustness of $\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.mkState4`, `Papers.arxiv_2609_13310.fullDomain`,
  `Papers.arxiv_2609_13310.invariantLinearForm`, `Papers.arxiv_2609_13310.invariantSetA`:
  four-dimensional state constructor $(x_0, x_1, p_0, p_1) \in \mathbb{R}^4$, biologically
  feasible domain $\mathcal{D}$, linear form
  $\Lambda(\mathbf{x}) = \gamma\mu x_0 + (1 + \gamma(\mu - 2)) x_1$, and invariant subset
  $\mathcal{A} = \{\mathbf{x} \in \mathcal{D} : \Lambda(\mathbf{x}) = 0\}$.
- `Papers.arxiv_2609_13310.fullModelRHS`, `Papers.arxiv_2609_13310.fullVectorField`,
  `Papers.arxiv_2609_13310.IsFullDDESolution`, `Papers.arxiv_2609_13310.IsFullODESolution`:
  delayed and non-delayed four-variable polymerase-mediated quasispecies systems.
- `Papers.arxiv_2609_13310.mkParam6`, `Papers.arxiv_2609_13310.paramDomainOmega`,
  `Papers.arxiv_2609_13310.paramAlpha`, `Papers.arxiv_2609_13310.paramBeta`,
  `Papers.arxiv_2609_13310.paramKappa`, `Papers.arxiv_2609_13310.paramDelta`:
  six-dimensional parameter vector $\omega = (k_0, k_1, \gamma, \mu, r_1, \varepsilon) \in
  \mathbb{R}^6$, open parameter space $\Omega$, and auxiliary functions $\alpha, \beta, \kappa,
  \delta$.
- `Papers.arxiv_2609_13310.mkState3`, `Papers.arxiv_2609_13310.compDomain`,
  `Papers.arxiv_2609_13310.compModelRHS`, `Papers.arxiv_2609_13310.compVectorField`,
  `Papers.arxiv_2609_13310.IsCompDDESolution`, `Papers.arxiv_2609_13310.IsCompODESolution`,
  `Papers.arxiv_2609_13310.embedCompToFull`: three-dimensional state constructor
  $(x_0, x_1, p) \in \mathbb{R}^3$, biologically feasible domain $\tilde{\mathcal{D}}$,
  delayed and non-delayed DVG complementation systems, and subspace embedding into
  $\mathbb{R}^4$.

## Source correspondence

- Section 2.1 (`\label{eq:fullmodel}`, `Turner_et_al_JMB.tex` lines 144–158):
  `Papers.arxiv_2609_13310.fullModelRHS`, `Papers.arxiv_2609_13310.fullVectorField`,
  `Papers.arxiv_2609_13310.IsFullDDESolution`, `Papers.arxiv_2609_13310.IsFullODESolution`.
- Section 2.2 (`\label{eq:DIviruses}`, `Turner_et_al_JMB.tex` lines 159–169) and Section 3.3
  (`\label{sec:complementation}`, lines 800–809): `Papers.arxiv_2609_13310.compModelRHS`,
  `Papers.arxiv_2609_13310.compVectorField`, `Papers.arxiv_2609_13310.compDomain`,
  `Papers.arxiv_2609_13310.IsCompDDESolution`, `Papers.arxiv_2609_13310.IsCompODESolution`,
  `Papers.arxiv_2609_13310.embedCompToFull`.
- Section 3.1.1 (`\label{sec:3.1.1}`,
  `Turner_et_al_JMB.tex` lines 176–200): `Papers.arxiv_2609_13310.fullDomain`,
  `Papers.arxiv_2609_13310.invariantLinearForm`, `Papers.arxiv_2609_13310.invariantSetA`,
  `Papers.arxiv_2609_13310.mkParam6`, `Papers.arxiv_2609_13310.paramDomainOmega`,
  `Papers.arxiv_2609_13310.paramAlpha`, `Papers.arxiv_2609_13310.paramBeta`,
  `Papers.arxiv_2609_13310.paramKappa`, `Papers.arxiv_2609_13310.paramDelta`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

/-! ### Four-dimensional state space and biologically feasible domain $\mathcal{D}$ -/

/-- Constructor for a four-dimensional state vector $\mathbf{x} = (x_0, x_1, p_0, p_1) \in
\mathbb{R}^4$, representing master sequence abundance $x_0$, mutant sequence abundance $x_1$,
master RdRp abundance $p_0$, and mutant RdRp abundance $p_1$. -/
def mkState4 (x₀ x₁ p₀ p₁ : ℝ) : Fin 4 → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => p₀
  | 3 => p₁

theorem mkState4_def (x₀ x₁ p₀ p₁ : ℝ) :
    mkState4 x₀ x₁ p₀ p₁ = fun i : Fin 4 ↦
      match i with
      | 0 => x₀
      | 1 => x₁
      | 2 => p₀
      | 3 => p₁ :=
  by rfl

@[simp, grind =]
lemma mkState4_zero (x₀ x₁ p₀ p₁ : ℝ) : mkState4 x₀ x₁ p₀ p₁ 0 = x₀ := by rfl

@[simp, grind =]
lemma mkState4_one (x₀ x₁ p₀ p₁ : ℝ) : mkState4 x₀ x₁ p₀ p₁ 1 = x₁ := by rfl

@[simp, grind =]
lemma mkState4_two (x₀ x₁ p₀ p₁ : ℝ) : mkState4 x₀ x₁ p₀ p₁ 2 = p₀ := by rfl

@[simp, grind =]
lemma mkState4_three (x₀ x₁ p₀ p₁ : ℝ) : mkState4 x₀ x₁ p₀ p₁ 3 = p₁ := by rfl

/-- Componentwise extensionality for four-dimensional state vectors $\mathbf{x}, \mathbf{y} \in
\mathbb{R}^4$. -/
theorem ext_state4 {x y : Fin 4 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Decomposition of any four-dimensional state vector $\mathbf{x} \in \mathbb{R}^4$ into its four
coordinates $(x_0, x_1, p_0, p_1)$. -/
theorem eq_mkState4 (x : Fin 4 → ℝ) :
    x = mkState4 (x 0) (x 1) (x 2) (x 3) := by
  exact ext_state4 rfl rfl rfl rfl

/-- The biologically feasible bounded domain
$\mathcal{D} = \{\mathbf{x} = (x_0, x_1, p_0, p_1) \in \mathbb{R}^4 :
x_0, x_1, p_0, p_1 \ge 0 \wedge x_0 + x_1 \le 1 \wedge p_0 + p_1 \le 1\}$. -/
def fullDomain : Set (Fin 4 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 ≤ 1 ∧ x 2 + x 3 ≤ 1}

theorem fullDomain_def :
    fullDomain =
      {x : Fin 4 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧
        x 0 + x 1 ≤ 1 ∧ x 2 + x 3 ≤ 1} :=
  by rfl

@[simp, grind =]
lemma mem_fullDomain_iff (x : Fin 4 → ℝ) :
    x ∈ fullDomain ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 ≤ 1 ∧ x 2 + x 3 ≤ 1 :=
  by rfl

lemma mkState4_mem_fullDomain_iff (x₀ x₁ p₀ p₁ : ℝ) :
    mkState4 x₀ x₁ p₀ p₁ ∈ fullDomain ↔
      0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ x₀ + x₁ ≤ 1 ∧ p₀ + p₁ ≤ 1 :=
  by rfl

/-- The linear form $\Lambda(\mathbf{x}) = \gamma\mu x_0 + (1 + \gamma(\mu - 2)) x_1$ defining the
invariant hyperplane $\mathcal{A}$. -/
def invariantLinearForm (γ μ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  γ * μ * x 0 + (1 + γ * (μ - 2)) * x 1

theorem invariantLinearForm_def (γ μ : ℝ) (x : Fin 4 → ℝ) :
    invariantLinearForm γ μ x = γ * μ * x 0 + (1 + γ * (μ - 2)) * x 1 :=
  by rfl

@[simp, grind =]
lemma invariantLinearForm_mkState4 (γ μ x₀ x₁ p₀ p₁ : ℝ) :
    invariantLinearForm γ μ (mkState4 x₀ x₁ p₀ p₁) =
      γ * μ * x₀ + (1 + γ * (μ - 2)) * x₁ :=
  by rfl

/-- The invariant subset
$\mathcal{A} = \{\mathbf{x} \in \mathcal{D} : \gamma\mu x_0 + (1 + \gamma(\mu - 2)) x_1 = 0\}$. -/
def invariantSetA (γ μ : ℝ) : Set (Fin 4 → ℝ) :=
  {x ∈ fullDomain | invariantLinearForm γ μ x = 0}

theorem invariantSetA_def (γ μ : ℝ) :
    invariantSetA γ μ = {x ∈ fullDomain | invariantLinearForm γ μ x = 0} :=
  by rfl

@[simp, grind =]
lemma mem_invariantSetA_iff (γ μ : ℝ) (x : Fin 4 → ℝ) :
    x ∈ invariantSetA γ μ ↔ x ∈ fullDomain ∧ invariantLinearForm γ μ x = 0 :=
  by rfl

/-- Every state in $\mathcal{A}$ belongs to the biologically feasible region $\mathcal{D}$. -/
theorem invariantSetA_subset_fullDomain (γ μ : ℝ) :
    invariantSetA γ μ ⊆ fullDomain := by
  exact fun _ hx ↦ hx.1

/-! ### Full four-variable delay differential system -/

/-- Right-hand side of the four-variable polymerase-mediated quasispecies delay differential
system evaluated at current state $\mathbf{x}(t) = (x_0(t), x_1(t), p_0(t), p_1(t))$ and delayed
polymerase abundances $p_{0,\mathrm{lag}} = p_0(t - \tau_0)$ and
$p_{1,\mathrm{lag}} = p_1(t - \tau_1)$. -/
def fullModelRHS (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ)
    (p₀_lag p₁_lag : ℝ) : Fin 4 → ℝ :=
  mkState4
    ((1 - μ) * γ * x 0 * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) - ε * x 0)
    ((μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) - ε * x 1)
    (k₀ * x 0 * (1 - x 2 - x 3) - εₚ * x 2)
    (k₁ * x 1 * (1 - x 2 - x 3) - εₚ * x 3)

theorem fullModelRHS_def (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ)
    (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag =
      mkState4
        ((1 - μ) * γ * x 0 * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) - ε * x 0)
        ((μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) -
          ε * x 1)
        (k₀ * x 0 * (1 - x 2 - x 3) - εₚ * x 2)
        (k₁ * x 1 * (1 - x 2 - x 3) - εₚ * x 3) :=
  by rfl

@[simp, grind =]
lemma fullModelRHS_zero (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 0 =
      (1 - μ) * γ * x 0 * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) - ε * x 0 :=
  by rfl

@[simp, grind =]
lemma fullModelRHS_one (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 1 =
      (μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀_lag + r₁ * p₁_lag) * (1 - x 0 - x 1) -
        ε * x 1 :=
  by rfl

@[simp, grind =]
lemma fullModelRHS_two (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 2 =
      k₀ * x 0 * (1 - x 2 - x 3) - εₚ * x 2 :=
  by rfl

@[simp, grind =]
lemma fullModelRHS_three (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀_lag p₁_lag 3 =
      k₁ * x 1 * (1 - x 2 - x 3) - εₚ * x 3 :=
  by rfl

/-- Non-delayed vector field ($\tau_0 = \tau_1 = 0$) of the four-variable polymerase-mediated
quasispecies system. -/
def fullVectorField (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x (x 2) (x 3)

theorem fullVectorField_def (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x =
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x (x 2) (x 3) :=
  by rfl

@[simp, grind =]
lemma fullVectorField_zero (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x 0 =
      (1 - μ) * γ * x 0 * (r₀ * x 2 + r₁ * x 3) * (1 - x 0 - x 1) - ε * x 0 :=
  by rfl

@[simp, grind =]
lemma fullVectorField_one (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x 1 =
      (μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * x 2 + r₁ * x 3) * (1 - x 0 - x 1) - ε * x 1 :=
  by rfl

@[simp, grind =]
lemma fullVectorField_two (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x 2 =
      k₀ * x 0 * (1 - x 2 - x 3) - εₚ * x 2 :=
  by rfl

@[simp, grind =]
lemma fullVectorField_three (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) (x : Fin 4 → ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x 3 =
      k₁ * x 1 * (1 - x 2 - x 3) - εₚ * x 3 :=
  by rfl

/-- Predicate asserting that a trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^4$ is a classical
solution of the four-variable delayed quasispecies system with delays $\tau_0, \tau_1$ on a time
domain $S \subseteq \mathbb{R}$ (interpreted via `HasDerivWithinAt` on $S$, i.e., right-hand
derivative at boundary endpoints such as $t = 0$ on $[0, \infty)$). -/
def IsFullDDESolution (r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ)
    (x : ℝ → Fin 4 → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin 4,
    HasDerivWithinAt (fun s ↦ x s i)
      (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (x (t - τ₀) 2) (x (t - τ₁) 3) i) S t

theorem isFullDDESolution_def (r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ : ℝ)
    (x : ℝ → Fin 4 → ℝ) (S : Set ℝ) :
    IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ τ₀ τ₁ x S ↔
      ∀ t ∈ S, ∀ i : Fin 4,
        HasDerivWithinAt (fun s ↦ x s i)
          (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (x (t - τ₀) 2) (x (t - τ₁) 3) i) S t :=
  by rfl

/-- Predicate asserting that a trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^4$ is a classical
solution of the non-delayed ($\tau_0 = \tau_1 = 0$) four-variable quasispecies ODE system on
$S \subseteq \mathbb{R}$ (interpreted via `HasDerivWithinAt` on $S$). -/
def IsFullODESolution (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    (x : ℝ → Fin 4 → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin 4,
    HasDerivWithinAt (fun s ↦ x s i) (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) S t

theorem isFullODESolution_def (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    (x : ℝ → Fin 4 → ℝ) (S : Set ℝ) :
    IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S ↔
      ∀ t ∈ S, ∀ i : Fin 4,
        HasDerivWithinAt (fun s ↦ x s i) (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) S t :=
  by rfl

@[simp, grind =]
lemma isFullDDESolution_zero_zero_iff (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ)
    (x : ℝ → Fin 4 → ℝ) (S : Set ℝ) :
    IsFullDDESolution r₀ r₁ μ γ k₀ k₁ ε εₚ 0 0 x S ↔
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x S := by
  simp [isFullDDESolution_def, isFullODESolution_def, fullVectorField_def]

/-! ### Six-dimensional parameter space $\Omega \subseteq \mathbb{R}^6$ and auxiliary functions -/

/-- Constructor for a six-dimensional parameter vector
$\omega = (k_0, k_1, \gamma, \mu, r_1, \varepsilon) \in \mathbb{R}^6$ of the normalized full
quasispecies model ($r_0 = 1$, $\varepsilon_p = \varepsilon$). -/
def mkParam6 (k₀ k₁ γ μ r₁ ε : ℝ) : Fin 6 → ℝ
  | 0 => k₀
  | 1 => k₁
  | 2 => γ
  | 3 => μ
  | 4 => r₁
  | 5 => ε

theorem mkParam6_def (k₀ k₁ γ μ r₁ ε : ℝ) :
    mkParam6 k₀ k₁ γ μ r₁ ε = fun i : Fin 6 ↦
      match i with
      | 0 => k₀
      | 1 => k₁
      | 2 => γ
      | 3 => μ
      | 4 => r₁
      | 5 => ε :=
  by rfl

@[simp, grind =] lemma mkParam6_zero (k₀ k₁ γ μ r₁ ε : ℝ) : mkParam6 k₀ k₁ γ μ r₁ ε 0 = k₀ := by rfl
@[simp, grind =] lemma mkParam6_one (k₀ k₁ γ μ r₁ ε : ℝ) : mkParam6 k₀ k₁ γ μ r₁ ε 1 = k₁ := by rfl
@[simp, grind =] lemma mkParam6_two (k₀ k₁ γ μ r₁ ε : ℝ) : mkParam6 k₀ k₁ γ μ r₁ ε 2 = γ := by rfl
@[simp, grind =] lemma mkParam6_three (k₀ k₁ γ μ r₁ ε : ℝ) : mkParam6 k₀ k₁ γ μ r₁ ε 3 = μ := by rfl
@[simp, grind =] lemma mkParam6_four (k₀ k₁ γ μ r₁ ε : ℝ) : mkParam6 k₀ k₁ γ μ r₁ ε 4 = r₁ := by rfl
@[simp, grind =] lemma mkParam6_five (k₀ k₁ γ μ r₁ ε : ℝ) : mkParam6 k₀ k₁ γ μ r₁ ε 5 = ε := by rfl

/-- Componentwise extensionality for six-dimensional parameter vectors $\omega, \eta \in
\mathbb{R}^6$. -/
theorem ext_param6 {ω η : Fin 6 → ℝ}
    (h0 : ω 0 = η 0) (h1 : ω 1 = η 1) (h2 : ω 2 = η 2)
    (h3 : ω 3 = η 3) (h4 : ω 4 = η 4) (h5 : ω 5 = η 5) : ω = η := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- Decomposition of any six-dimensional parameter vector $\omega \in \mathbb{R}^6$ into its six
coordinates $(k_0, k_1, \gamma, \mu, r_1, \varepsilon)$. -/
theorem eq_mkParam6 (ω : Fin 6 → ℝ) :
    ω = mkParam6 (ω 0) (ω 1) (ω 2) (ω 3) (ω 4) (ω 5) := by
  exact ext_param6 rfl rfl rfl rfl rfl rfl

/-- The biologically admissible open parameter domain
$\Omega = \{\omega = (k_0, k_1, \gamma, \mu, r_1, \varepsilon) \in \mathbb{R}^6 :
k_0, k_1, \gamma, \mu, r_1 \in (0, 1) \wedge \varepsilon > 0\}$. -/
def paramDomainOmega : Set (Fin 6 → ℝ) :=
  {ω | 0 < ω 0 ∧ ω 0 < 1 ∧ 0 < ω 1 ∧ ω 1 < 1 ∧ 0 < ω 2 ∧ ω 2 < 1 ∧
    0 < ω 3 ∧ ω 3 < 1 ∧ 0 < ω 4 ∧ ω 4 < 1 ∧ 0 < ω 5}

theorem paramDomainOmega_def :
    paramDomainOmega =
      {ω : Fin 6 → ℝ | 0 < ω 0 ∧ ω 0 < 1 ∧ 0 < ω 1 ∧ ω 1 < 1 ∧ 0 < ω 2 ∧ ω 2 < 1 ∧
        0 < ω 3 ∧ ω 3 < 1 ∧ 0 < ω 4 ∧ ω 4 < 1 ∧ 0 < ω 5} :=
  by rfl

@[simp, grind =]
lemma mem_paramDomainOmega_iff (ω : Fin 6 → ℝ) :
    ω ∈ paramDomainOmega ↔
      0 < ω 0 ∧ ω 0 < 1 ∧ 0 < ω 1 ∧ ω 1 < 1 ∧ 0 < ω 2 ∧ ω 2 < 1 ∧
        0 < ω 3 ∧ ω 3 < 1 ∧ 0 < ω 4 ∧ ω 4 < 1 ∧ 0 < ω 5 :=
  by rfl

lemma mkParam6_mem_paramDomainOmega_iff (k₀ k₁ γ μ r₁ ε : ℝ) :
    mkParam6 k₀ k₁ γ μ r₁ ε ∈ paramDomainOmega ↔
      0 < k₀ ∧ k₀ < 1 ∧ 0 < k₁ ∧ k₁ < 1 ∧ 0 < γ ∧ γ < 1 ∧
        0 < μ ∧ μ < 1 ∧ 0 < r₁ ∧ r₁ < 1 ∧ 0 < ε :=
  by rfl

/-- Auxiliary parameter function $\alpha(\omega) = k_0 (1 + \gamma(\mu - 2))$ on $\mathbb{R}^6$. -/
def paramAlpha (ω : Fin 6 → ℝ) : ℝ :=
  ω 0 * (1 + ω 2 * (ω 3 - 2))

theorem paramAlpha_def (ω : Fin 6 → ℝ) :
    paramAlpha ω = ω 0 * (1 + ω 2 * (ω 3 - 2)) :=
  by rfl

@[simp, grind =]
lemma paramAlpha_mkParam6 (k₀ k₁ γ μ r₁ ε : ℝ) :
    paramAlpha (mkParam6 k₀ k₁ γ μ r₁ ε) = k₀ * (1 + γ * (μ - 2)) :=
  by rfl

/-- Auxiliary parameter function $\beta(\omega) = k_1 r_1 \gamma \mu$ on $\mathbb{R}^6$. -/
def paramBeta (ω : Fin 6 → ℝ) : ℝ :=
  ω 1 * ω 4 * ω 2 * ω 3

theorem paramBeta_def (ω : Fin 6 → ℝ) :
    paramBeta ω = ω 1 * ω 4 * ω 2 * ω 3 :=
  by rfl

@[simp, grind =]
lemma paramBeta_mkParam6 (k₀ k₁ γ μ r₁ ε : ℝ) :
    paramBeta (mkParam6 k₀ k₁ γ μ r₁ ε) = k₁ * r₁ * γ * μ :=
  by rfl

/-- Auxiliary parameter function $\kappa(\omega) = k_1 r_1 (\gamma - 1)$ on $\mathbb{R}^6$. -/
def paramKappa (ω : Fin 6 → ℝ) : ℝ :=
  ω 1 * ω 4 * (ω 2 - 1)

theorem paramKappa_def (ω : Fin 6 → ℝ) :
    paramKappa ω = ω 1 * ω 4 * (ω 2 - 1) :=
  by rfl

@[simp, grind =]
lemma paramKappa_mkParam6 (k₀ k₁ γ μ r₁ ε : ℝ) :
    paramKappa (mkParam6 k₀ k₁ γ μ r₁ ε) = k₁ * r₁ * (γ - 1) :=
  by rfl

/-- Auxiliary parameter function $\delta(\omega) = \gamma (\mu - 1)$ on $\mathbb{R}^6$. -/
def paramDelta (ω : Fin 6 → ℝ) : ℝ :=
  ω 2 * (ω 3 - 1)

theorem paramDelta_def (ω : Fin 6 → ℝ) :
    paramDelta ω = ω 2 * (ω 3 - 1) :=
  by rfl

@[simp, grind =]
lemma paramDelta_mkParam6 (k₀ k₁ γ μ r₁ ε : ℝ) :
    paramDelta (mkParam6 k₀ k₁ γ μ r₁ ε) = γ * (μ - 1) :=
  by rfl

/-! ### Three-variable reduced complementation model for defective viral genomes -/

/-- Constructor for a three-dimensional state vector $\mathbf{x} = (x_0, x_1, p) \in \mathbb{R}^3$
of the reduced complementation model, representing master sequence abundance $x_0$, defective
mutant sequence abundance $x_1$, and master-encoded RdRp abundance $p = p_0$. -/
def mkState3 (x₀ x₁ p : ℝ) : Fin 3 → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => p

theorem mkState3_def (x₀ x₁ p : ℝ) :
    mkState3 x₀ x₁ p = fun i : Fin 3 ↦
      match i with
      | 0 => x₀
      | 1 => x₁
      | 2 => p :=
  by rfl

@[simp, grind =]
lemma mkState3_zero (x₀ x₁ p : ℝ) : mkState3 x₀ x₁ p 0 = x₀ := by rfl

@[simp, grind =]
lemma mkState3_one (x₀ x₁ p : ℝ) : mkState3 x₀ x₁ p 1 = x₁ := by rfl

@[simp, grind =]
lemma mkState3_two (x₀ x₁ p : ℝ) : mkState3 x₀ x₁ p 2 = p := by rfl

/-- Componentwise extensionality for three-dimensional state vectors $\mathbf{x}, \mathbf{y} \in
\mathbb{R}^3$. -/
theorem ext_state3 {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Decomposition of any three-dimensional state vector $\mathbf{x} \in \mathbb{R}^3$ into its three
coordinates $(x_0, x_1, p)$. -/
theorem eq_mkState3 (x : Fin 3 → ℝ) :
    x = mkState3 (x 0) (x 1) (x 2) := by
  exact ext_state3 rfl rfl rfl

/-- The biologically feasible bounded domain
$\tilde{\mathcal{D}} = \{(x_0, x_1, p) \in \mathbb{R}^3 :
x_0 \ge 0 \wedge x_1 \ge 0 \wedge 0 \le p \le 1 \wedge x_0 + x_1 \le 1\}$
of the reduced complementation model. -/
def compDomain : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 + x 1 ≤ 1}

theorem compDomain_def :
    compDomain = {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 + x 1 ≤ 1} :=
  by rfl

@[simp, grind =]
lemma mem_compDomain_iff (x : Fin 3 → ℝ) :
    x ∈ compDomain ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 + x 1 ≤ 1 :=
  by rfl

lemma mkState3_mem_compDomain_iff (x₀ x₁ p : ℝ) :
    mkState3 x₀ x₁ p ∈ compDomain ↔ 0 ≤ x₀ ∧ 0 ≤ x₁ ∧ 0 ≤ p ∧ p ≤ 1 ∧ x₀ + x₁ ≤ 1 :=
  by rfl

/-- Right-hand side of the three-variable defective viral genome (complementation) delay
differential system evaluated at current state $\mathbf{x}(t) = (x_0(t), x_1(t), p_0(t))$ and
delayed polymerase abundance $p_{\mathrm{lag}} = p_0(t - \tau)$. -/
def compModelRHS (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p_lag : ℝ) : Fin 3 → ℝ :=
  mkState3
    (r₀ * p_lag * (1 - μ) * γ * x 0 * (1 - x 0 - x 1) - ε * x 0)
    (r₀ * p_lag * (μ * γ * x 0 + (1 - γ) * x 1) * (1 - x 0 - x 1) - ε * x 1)
    (k₀ * x 0 * (1 - x 2) - εₚ * x 2)

theorem compModelRHS_def (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag =
      mkState3
        (r₀ * p_lag * (1 - μ) * γ * x 0 * (1 - x 0 - x 1) - ε * x 0)
        (r₀ * p_lag * (μ * γ * x 0 + (1 - γ) * x 1) * (1 - x 0 - x 1) - ε * x 1)
        (k₀ * x 0 * (1 - x 2) - εₚ * x 2) :=
  by rfl

@[simp, grind =]
lemma compModelRHS_zero (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 0 =
      r₀ * p_lag * (1 - μ) * γ * x 0 * (1 - x 0 - x 1) - ε * x 0 :=
  by rfl

@[simp, grind =]
lemma compModelRHS_one (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 1 =
      r₀ * p_lag * (μ * γ * x 0 + (1 - γ) * x 1) * (1 - x 0 - x 1) - ε * x 1 :=
  by rfl

@[simp, grind =]
lemma compModelRHS_two (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p_lag : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ x p_lag 2 =
      k₀ * x 0 * (1 - x 2) - εₚ * x 2 :=
  by rfl

/-- Non-delayed vector field ($\tau = 0$) of the three-variable complementation model. -/
def compVectorField (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  compModelRHS r₀ μ γ k₀ ε εₚ x (x 2)

theorem compVectorField_def (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) :
    compVectorField r₀ μ γ k₀ ε εₚ x = compModelRHS r₀ μ γ k₀ ε εₚ x (x 2) :=
  by rfl

@[simp, grind =]
lemma compVectorField_zero (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) :
    compVectorField r₀ μ γ k₀ ε εₚ x 0 =
      r₀ * x 2 * (1 - μ) * γ * x 0 * (1 - x 0 - x 1) - ε * x 0 :=
  by rfl

@[simp, grind =]
lemma compVectorField_one (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) :
    compVectorField r₀ μ γ k₀ ε εₚ x 1 =
      r₀ * x 2 * (μ * γ * x 0 + (1 - γ) * x 1) * (1 - x 0 - x 1) - ε * x 1 :=
  by rfl

@[simp, grind =]
lemma compVectorField_two (r₀ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) :
    compVectorField r₀ μ γ k₀ ε εₚ x 2 =
      k₀ * x 0 * (1 - x 2) - εₚ * x 2 :=
  by rfl

/-- Predicate asserting that a trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^3$ is a classical
solution of the three-variable delayed complementation system with delay $\tau$ on a time domain
$S \subseteq \mathbb{R}$ (interpreted via `HasDerivWithinAt` on $S$, i.e., right-hand derivative at
boundary endpoints such as $t = 0$ on $[0, \infty)$). -/
def IsCompDDESolution (r₀ μ γ k₀ ε εₚ τ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin 3,
    HasDerivWithinAt (fun s ↦ x s i)
      (compModelRHS r₀ μ γ k₀ ε εₚ (x t) (x (t - τ) 2) i) S t

theorem isCompDDESolution_def (r₀ μ γ k₀ ε εₚ τ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) :
    IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x S ↔
      ∀ t ∈ S, ∀ i : Fin 3,
        HasDerivWithinAt (fun s ↦ x s i)
          (compModelRHS r₀ μ γ k₀ ε εₚ (x t) (x (t - τ) 2) i) S t :=
  by rfl

/-- Predicate asserting that a trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^3$ is a classical
solution of the non-delayed ($\tau = 0$) three-variable complementation ODE system on
$S \subseteq \mathbb{R}$ (interpreted via `HasDerivWithinAt` on $S$). -/
def IsCompODESolution (r₀ μ γ k₀ ε εₚ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : Fin 3,
    HasDerivWithinAt (fun s ↦ x s i) (compVectorField r₀ μ γ k₀ ε εₚ (x t) i) S t

theorem isCompODESolution_def (r₀ μ γ k₀ ε εₚ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) :
    IsCompODESolution r₀ μ γ k₀ ε εₚ x S ↔
      ∀ t ∈ S, ∀ i : Fin 3,
        HasDerivWithinAt (fun s ↦ x s i) (compVectorField r₀ μ γ k₀ ε εₚ (x t) i) S t :=
  by rfl

@[simp, grind =]
lemma isCompDDESolution_zero_iff (r₀ μ γ k₀ ε εₚ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) :
    IsCompDDESolution r₀ μ γ k₀ ε εₚ 0 x S ↔
      IsCompODESolution r₀ μ γ k₀ ε εₚ x S := by
  simp [isCompDDESolution_def, isCompODESolution_def, compVectorField_def]

/-- Embedding $(x_0, x_1, p) \mapsto (x_0, x_1, p, 0)$ of a three-dimensional complementation state
vector into the four-dimensional full model state space with mutant RdRp abundance $p_1 = 0$. -/
def embedCompToFull (x : Fin 3 → ℝ) : Fin 4 → ℝ := mkState4 (x 0) (x 1) (x 2) 0

theorem embedCompToFull_def (x : Fin 3 → ℝ) :
    embedCompToFull x = mkState4 (x 0) (x 1) (x 2) 0 := by rfl

@[simp, grind =] lemma embedCompToFull_zero (x : Fin 3 → ℝ) : embedCompToFull x 0 = x 0 := by rfl
@[simp, grind =] lemma embedCompToFull_one (x : Fin 3 → ℝ) : embedCompToFull x 1 = x 1 := by rfl
@[simp, grind =] lemma embedCompToFull_two (x : Fin 3 → ℝ) : embedCompToFull x 2 = x 2 := by rfl
@[simp, grind =] lemma embedCompToFull_three (x : Fin 3 → ℝ) : embedCompToFull x 3 = 0 := by rfl

/-- Injectivity of the state-space embedding `embedCompToFull`. -/
theorem embedCompToFull_injective : Function.Injective embedCompToFull := by
  refine fun _ _ hxy ↦
  ext_state3 (by simpa using congrArg (fun z : Fin 4 → ℝ ↦ z 0) hxy)
    (by simpa using congrArg (fun z : Fin 4 → ℝ ↦ z 1) hxy)
    (by simpa using congrArg (fun z : Fin 4 → ℝ ↦ z 2) hxy)

@[simp, grind =]
lemma embedCompToFull_inj {x y : Fin 3 → ℝ} :
    embedCompToFull x = embedCompToFull y ↔ x = y := by
  exact embedCompToFull_injective.eq_iff

/-- Characterization of $\tilde{\mathcal{D}}$ as the slice of $\mathcal{D}$ on the subspace
$p_1 = 0$. -/
theorem embedCompToFull_mem_fullDomain_iff (x : Fin 3 → ℝ) :
    embedCompToFull x ∈ fullDomain ↔ x ∈ compDomain := by
  simp only [mem_fullDomain_iff, mem_compDomain_iff, embedCompToFull_zero, embedCompToFull_one,
    embedCompToFull_two, embedCompToFull_three]
  exact ⟨fun ⟨h0, h1, h2, _, hsum, hp⟩ ↦ ⟨h0, h1, h2, by linarith, hsum⟩,
    fun ⟨h0, h1, h2, hp, hsum⟩ ↦ ⟨h0, h1, h2, le_rfl, hsum, by linarith⟩⟩

end Papers.arxiv_2609_13310

end
