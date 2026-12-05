module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Fractional Optimal Control Lagrangian, Hamiltonian, Derivatives, and Errata

Formalizes the optimal control functional, Pontryagin Hamiltonian, exact state/co-state/control
Fréchet derivatives, pointwise control projection characterization, right-sided ABC-to-Volterra
bridge, and counterexamples for the three compiled-source Section 6 display discrepancies under
standard Lean axioms; the Volterra Bilecki fixed-point contraction and first-principles Theorem 8
proof live in `BileckiContraction.lean` and `PontryaginOptimality.lean`.

## Main declarations

- `Papers.«arxiv-2602.13208».controlLagrangian`,
  `Papers.«arxiv-2602.13208».objectiveFunctional`,
  `Papers.«arxiv-2602.13208».pontryaginHamiltonian`,
  `Papers.«arxiv-2602.13208».pontryaginHamiltonian_expanded`:
  quadratic prevention cost integrand, integral objective functional, and 8-compartment
  Pontryagin Hamiltonian.
- `Papers.«arxiv-2602.13208».hasFDerivAt_pontryaginHamiltonian_costate`,
  `Papers.«arxiv-2602.13208».costateRHS`,
  `Papers.«arxiv-2602.13208».hasFDerivAt_pontryaginHamiltonian_state`:
  exact Fréchet derivatives with respect to the co-state and state variables.
- `Papers.«arxiv-2602.13208».controlBox`,
  `Papers.«arxiv-2602.13208».optimalControlProjection`,
  `Papers.«arxiv-2602.13208».hamiltonianControlGrad`,
  `Papers.«arxiv-2602.13208».hasFDerivAt_pontryaginHamiltonian_control`,
  `Papers.«arxiv-2602.13208».isMinOn_pontryaginHamiltonian_control_iff`:
  pointwise control box $[0, 9/10]^3$, repaired projected optimal control formula, and exact
  equivalence with Hamiltonian minimization and the first-order variational inequality.
- `Papers.«arxiv-2602.13208».costate_abIntegralRight_of_abcDerivRight`,
  `Papers.«arxiv-2602.13208».driftControlBilin`,
  `Papers.«arxiv-2602.13208».contDiffAt_controlledDrift_zero`,
  `Papers.«arxiv-2602.13208».differentiableAt_controlledDrift`,
  `Papers.«arxiv-2602.13208».inner_costateRHS_eq`:
  right-sided ABC-to-Volterra bridge and exact control-affine / $C^2$ drift infrastructure.
- `Papers.«arxiv-2602.13208».literalCostateEhRHS`,
  `Papers.«arxiv-2602.13208».literal_costate_eh_ne_true_partial`,
  `Papers.«arxiv-2602.13208».literalBbie3Projection`,
  `Papers.«arxiv-2602.13208».literal_bbie3_not_minimizer`,
  `Papers.«arxiv-2602.13208».no_c1_costate_with_zero_terminal_value`,
  `Papers.«arxiv-2602.13208».volterra_costate_terminal_ne_zero`:
  compiled-source Section 6 errata counterexamples.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 6
  (`\label{sec:6}`, lines 1442–1702):
  - Objective functional `\label{eq33}` (lines 1458–1462) and Lagrangian `\label{eq34}`
    (lines 1467–1472).
  - Pontryagin Hamiltonian `\label{eq35}` (lines 1486–1520).
  - Pontryagin optimality theorem `\label{Theorem8}` (lines 1525–1643), co-state equations
    (lines 1532–1620), transversality condition (lines 1621–1624), optimal control projection
    `\label{bbie3}` (lines 1627–1642), and optimality system `\label{eq36}`, `\label{eq37}`,
    `\label{eq38}` (lines 1645–1702).

## Formalization notes

- In `\label{Theorem8}` (line 1545), the $\lambda_2$ co-state equation prints $-\lambda_1(t)
  ((\beta_1^\alpha I_r^* + \beta_2^\alpha I_h^*) S_h^* / (N_h^*)^2)$, whereas differentiating
  $-\lambda_1 (\dots) S_h / N_h$ with respect to $E_h$ yields $+\lambda_1(t) ((\beta_1^\alpha
  I_r^* + \beta_2^\alpha I_h^*) S_h^* / (N_h^*)^2)$; see `literal_costate_eh_ne_true_partial`
  and `hasFDerivAt_pontryaginHamiltonian_state`.
- In `\label{bbie3}` (lines 1630–1638), the numerators print $\lambda_1 + \lambda_5$,
  $\lambda_3 + \lambda_5$, and $\lambda_3 + \lambda_4$ instead of $\lambda_1 - \lambda_5$,
  $\lambda_3 - \lambda_5$, and $\lambda_3 - \lambda_4$; see `literal_bbie3_not_minimizer` and
  `isMinOn_pontryaginHamiltonian_control_iff`.
- In `\label{Theorem8}` (lines 1545, 1623), $\lambda(t_f) = 0$ is incompatible with both the
  classical $C^1([0, t_f])$ ABC co-state system at $t = t_f$ (where `abcDerivRight` vanishes
  while `eh (costateRHS ... 0) = 1`; see `no_c1_costate_with_zero_terminal_value`) and the
  repaired right-sided AB Volterra co-state system whenever $\alpha < 1$ and $B > 0$ (where
  instead $\lambda(t_f) = \frac{1-\alpha}{B} \nabla_x \mathcal{H}(x^*(t_f), u^*(t_f),
  \lambda(t_f)) \ne 0$, because `eh (costateRHS ... 0) = 1`; see
  `volterra_costate_terminal_ne_zero` and `PontryaginOptimality.lean`).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Control Lagrangian, Objective Cost Functional, and Pontryagin Hamiltonian -/

/-- Quadratic prevention control Lagrangian
$\mathscr{L}(x, u) = I_h + E_h + \frac{w_1}{2} u_1^2 + \frac{w_2}{2} u_2^2 +
\frac{w_3}{2} u_3^2$. -/
noncomputable def controlLagrangian (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) : ℝ :=
  ih x + eh x + w 0 / 2 * (u 0) ^ 2 + w 1 / 2 * (u 1) ^ 2 + w 2 / 2 * (u 2) ^ 2

/-- Unapplied definitional equality for `controlLagrangian`. -/
theorem controlLagrangian_def :
    controlLagrangian = fun (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) ↦
      ih x + eh x + w 0 / 2 * (u 0) ^ 2 + w 1 / 2 * (u 1) ^ 2 + w 2 / 2 * (u 2) ^ 2 := by rfl

/-- Pointwise evaluation of `controlLagrangian`. -/
@[simp] theorem controlLagrangian_apply (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) :
    controlLagrangian w x u =
      ih x + eh x + w 0 / 2 * (u 0) ^ 2 + w 1 / 2 * (u 1) ^ 2 + w 2 / 2 * (u 2) ^ 2 := by rfl

/-- Nonnegativity of `controlLagrangian` for nonnegative weights and nonnegative $E_h, I_h$. -/
theorem controlLagrangian_nonneg {w : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 8)} {u : Fin 3 → ℝ}
    (hw : ∀ k : Fin 3, 0 ≤ w k) (heh : 0 ≤ eh x) (hih : 0 ≤ ih x) :
    0 ≤ controlLagrangian w x u := by
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
  rw [controlLagrangian_apply]; positivity

/-- Total prevention cost objective functional
$J(x, u) = \int_0^{t_f} \mathscr{L}(x(t), u(t))\,\mathrm{d}t$. -/
noncomputable def objectiveFunctional (tf : ℝ) (w : Fin 3 → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 8)) (u : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, controlLagrangian w (x t) (u t)

/-- Unapplied definitional equality for `objectiveFunctional`. -/
theorem objectiveFunctional_def :
    objectiveFunctional = fun (tf : ℝ) (w : Fin 3 → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 8)) (u : ℝ → Fin 3 → ℝ) ↦
        ∫ t in (0 : ℝ)..tf, controlLagrangian w (x t) (u t) := by rfl

/-- Pointwise evaluation of `objectiveFunctional`. -/
@[simp] theorem objectiveFunctional_apply (tf : ℝ) (w : Fin 3 → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 8)) (u : ℝ → Fin 3 → ℝ) :
    objectiveFunctional tf w x u = ∫ t in (0 : ℝ)..tf, controlLagrangian w (x t) (u t) := by rfl

/-- Nonnegativity of `objectiveFunctional` on $[0, t_f]$ for $t_f \ge 0$, nonnegative weights,
and trajectories with nonnegative $E_h$ and $I_h$ components. -/
theorem objectiveFunctional_nonneg {tf : ℝ} {w : Fin 3 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → Fin 3 → ℝ}
    (htf : 0 ≤ tf) (hw : ∀ k : Fin 3, 0 ≤ w k)
    (hx : ∀ t ∈ Set.Icc 0 tf, 0 ≤ eh (x t) ∧ 0 ≤ ih (x t)) :
    0 ≤ objectiveFunctional tf w x u := by
  rw [objectiveFunctional_apply]
  exact intervalIntegral.integral_nonneg htf fun t ht ↦
    controlLagrangian_nonneg hw (hx t ht).1 (hx t ht).2

/-- Pontryagin Hamiltonian $\mathcal{H}(x, u, \lambda) = \mathscr{L}(x, u) +
\langle \lambda, f(x, u) \rangle_{\mathbb{R}}$ for the controlled fractional monkeypox model. -/
noncomputable def pontryaginHamiltonian (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  controlLagrangian w x u + inner ℝ lam (controlledDrift p α u x)

/-- Unapplied definitional equality for `pontryaginHamiltonian`. -/
theorem pontryaginHamiltonian_def :
    pontryaginHamiltonian = fun (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
      (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) ↦
        controlLagrangian w x u + inner ℝ lam (controlledDrift p α u x) := by rfl

/-- Pointwise evaluation of `pontryaginHamiltonian`. -/
@[simp] theorem pontryaginHamiltonian_apply (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    pontryaginHamiltonian p α w x u lam =
      controlLagrangian w x u + inner ℝ lam (controlledDrift p α u x) := by rfl

/-- Coordinate expansion of the real inner product on `EuclideanSpace ℝ (Fin 8)` in terms of the
compartment projections. -/
theorem inner_euclidean8_eq (a b : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ a b = sh a * sh b + eh a * eh b + ih a * ih b + qh a * qh b +
      rh a * rh b + sr a * sr b + er a * er b + ir a * ir b := by
  rw [PiLp.inner_apply, Fin.sum_univ_eight]
  simp only [RCLike.inner_apply, conj_trivial, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply,
    sr_apply, er_apply, ir_apply]
  ring

/-- Complete eight-compartment expansion of `pontryaginHamiltonian`. -/
theorem pontryaginHamiltonian_expanded (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    pontryaginHamiltonian p α w x u lam =
      ih x + eh x + w 0 / 2 * (u 0) ^ 2 + w 1 / 2 * (u 1) ^ 2 + w 2 / 2 * (u 2) ^ 2 +
        sh lam * (p.θh ^ α - (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
          p.μh ^ α * sh x + p.φ ^ α * qh x - u 0 * sh x) +
        eh lam * ((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x -
          (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * eh x) +
        ih lam * (p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih x -
          u 1 * ih x - u 2 * ih x) +
        qh lam * (p.α2 ^ α * eh x - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh x +
          u 2 * ih x) +
        rh lam * (p.γ ^ α * ih x + p.τ ^ α * qh x - p.μh ^ α * rh x +
          u 0 * sh x + u 1 * ih x) +
        sr lam * (p.θr ^ α - p.β3 ^ α * sr x * ir x / totalRodent x - p.μr ^ α * sr x) +
        er lam * (p.β3 ^ α * sr x * ir x / totalRodent x - (p.μr ^ α + p.α3 ^ α) * er x) +
        ir lam * (p.α3 ^ α * er x - (p.μr ^ α + p.δr ^ α) * ir x) := by
  rw [pontryaginHamiltonian_apply, controlLagrangian_apply, inner_euclidean8_eq]
  simp only [sh_controlledDrift, eh_controlledDrift, ih_controlledDrift, qh_controlledDrift,
    rh_controlledDrift, sr_controlledDrift, er_controlledDrift, ir_controlledDrift]
  ring

/-! ### Part 2: Exact Calculus Identities for State, Repaired Co-State, and Control -/

/-- Exact Fréchet derivative of `pontryaginHamiltonian` with respect to the co-state vector
$\lambda$, recovering the controlled state drift $\partial \mathcal{H} / \partial \lambda =
f(x, u)$. -/
theorem hasFDerivAt_pontryaginHamiltonian_costate (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    HasFDerivAt (fun l ↦ pontryaginHamiltonian p α w x u l)
      (innerSL ℝ (controlledDrift p α u x)) lam := by
  have heq : (fun l ↦ pontryaginHamiltonian p α w x u l) =
      fun l ↦ controlLagrangian w x u + innerSL ℝ (controlledDrift p α u x) l := by
    ext l
    rw [pontryaginHamiltonian_apply, innerSL_apply_apply, real_inner_comm]
  rw [heq]
  exact ((hasFDerivAt_const (controlLagrangian w x u) lam).add
    (innerSL ℝ (controlledDrift p α u x)).hasFDerivAt).congr_fderiv (zero_add _)

/-- Repaired eight-component co-state right-hand side vector $\nabla_x \mathcal{H}(x, u, \lambda)$
in `EuclideanSpace ℝ (Fin 8)`, restoring the $+\lambda_1 ((\beta_1^\alpha I_r + \beta_2^\alpha
I_h) S_h / N_h^2)$ sign in the second ($E_h$) component. -/
noncomputable def costateRHS (p : MonkeypoxRates) (α : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments
    (-sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) *
          (eh x + ih x + qh x + rh x)) / (totalHuman x) ^ 2 + p.μh ^ α + u 0) +
      eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) *
          (eh x + ih x + qh x + rh x)) / (totalHuman x) ^ 2) +
      rh lam * u 0)
    (1 + sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
      eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2 +
        p.α1 ^ α + p.α2 ^ α + p.μh ^ α) +
      ih lam * p.α1 ^ α + qh lam * p.α2 ^ α)
    (1 - sh lam * ((sh x * (p.β2 ^ α * (sh x + eh x + qh x + rh x) - p.β1 ^ α * ir x)) /
          (totalHuman x) ^ 2) +
      eh lam * ((sh x * (p.β2 ^ α * (sh x + eh x + qh x + rh x) - p.β1 ^ α * ir x)) /
          (totalHuman x) ^ 2) -
      ih lam * (p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2) +
      qh lam * u 2 + rh lam * (p.γ ^ α + u 1))
    (sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2 + p.φ ^ α) -
      eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
      qh lam * (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) + rh lam * p.τ ^ α)
    (sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
      eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
      rh lam * p.μh ^ α)
    (-sr lam * ((p.β3 ^ α * ir x * (er x + ir x)) / (totalRodent x) ^ 2 + p.μr ^ α) +
      er lam * ((p.β3 ^ α * ir x * (er x + ir x)) / (totalRodent x) ^ 2))
    (sr lam * ((p.β3 ^ α * sr x * ir x) / (totalRodent x) ^ 2) -
      er lam * ((p.β3 ^ α * sr x * ir x) / (totalRodent x) ^ 2 + p.μr ^ α + p.α3 ^ α) +
      ir lam * p.α3 ^ α)
    (-sh lam * ((p.β1 ^ α * sh x) / totalHuman x) +
      eh lam * ((p.β1 ^ α * sh x) / totalHuman x) -
      sr lam * ((p.β3 ^ α * sr x * (sr x + er x)) / (totalRodent x) ^ 2) +
      er lam * ((p.β3 ^ α * sr x * (sr x + er x)) / (totalRodent x) ^ 2) -
      ir lam * (p.μr ^ α + p.δr ^ α))

/-- Definitional unfolding of `costateRHS`. -/
theorem costateRHS_def (p : MonkeypoxRates) (α : ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    costateRHS p α x u lam =
      mkCompartments
        (-sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) *
              (eh x + ih x + qh x + rh x)) / (totalHuman x) ^ 2 + p.μh ^ α + u 0) +
          eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) *
              (eh x + ih x + qh x + rh x)) / (totalHuman x) ^ 2) +
          rh lam * u 0)
        (1 + sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
          eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2 +
            p.α1 ^ α + p.α2 ^ α + p.μh ^ α) +
          ih lam * p.α1 ^ α + qh lam * p.α2 ^ α)
        (1 - sh lam * ((sh x * (p.β2 ^ α * (sh x + eh x + qh x + rh x) - p.β1 ^ α * ir x)) /
              (totalHuman x) ^ 2) +
          eh lam * ((sh x * (p.β2 ^ α * (sh x + eh x + qh x + rh x) - p.β1 ^ α * ir x)) /
              (totalHuman x) ^ 2) -
          ih lam * (p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2) +
          qh lam * u 2 + rh lam * (p.γ ^ α + u 1))
        (sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2 +
            p.φ ^ α) -
          eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
          qh lam * (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) + rh lam * p.τ ^ α)
        (sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
          eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
          rh lam * p.μh ^ α)
        (-sr lam * ((p.β3 ^ α * ir x * (er x + ir x)) / (totalRodent x) ^ 2 + p.μr ^ α) +
          er lam * ((p.β3 ^ α * ir x * (er x + ir x)) / (totalRodent x) ^ 2))
        (sr lam * ((p.β3 ^ α * sr x * ir x) / (totalRodent x) ^ 2) -
          er lam * ((p.β3 ^ α * sr x * ir x) / (totalRodent x) ^ 2 + p.μr ^ α + p.α3 ^ α) +
          ir lam * p.α3 ^ α)
        (-sh lam * ((p.β1 ^ α * sh x) / totalHuman x) +
          eh lam * ((p.β1 ^ α * sh x) / totalHuman x) -
          sr lam * ((p.β3 ^ α * sr x * (sr x + er x)) / (totalRodent x) ^ 2) +
          er lam * ((p.β3 ^ α * sr x * (sr x + er x)) / (totalRodent x) ^ 2) -
          ir lam * (p.μr ^ α + p.δr ^ α)) := by rfl

private lemma hasFDerivAt_proj_eq {f : EuclideanSpace ℝ (Fin 8) → ℝ}
    {L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ} (h : ∀ y, L y = f y) (x) : HasFDerivAt f L x :=
  (show f = ⇑L from funext fun y ↦ (h y).symm) ▸ L.hasFDerivAt

private lemma hasFDerivAt_div_clm {n d : EuclideanSpace ℝ (Fin 8) → ℝ}
    {dn dd : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hn : HasFDerivAt n dn x) (hd : HasFDerivAt d dd x) (hdx : d x ≠ 0) :
    HasFDerivAt (fun y ↦ n y / d y) (((d x) ^ 2)⁻¹ • (d x • dn - n x • dd)) x := by
  have hinv := (hasFDerivAt_inv hdx).comp x hd
  rw [show (fun y ↦ n y / d y) = fun y ↦ n y * (d y)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
  refine (hn.mul hinv).congr_fderiv ?_; ext z
  simp only [Function.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp [hdx]; ring

/-- Exact Fréchet derivative of `pontryaginHamiltonian` with respect to the 8-compartment state
vector $x$ whenever $N_h(x) \ne 0$ and $N_r(x) \ne 0$, proving all eight quotient-rule partial
derivatives $\partial \mathcal{H} / \partial x_i = (\mathrm{costateRHS})_i$ simultaneously. -/
theorem hasFDerivAt_pontryaginHamiltonian_state (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8))
    (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0) :
    HasFDerivAt (fun y ↦ pontryaginHamiltonian p α w y u lam)
      (innerSL ℝ (costateRHS p α x u lam)) x := by
  let cU : ℝ := w 0 / 2 * (u 0) ^ 2 + w 1 / 2 * (u 1) ^ 2 + w 2 / 2 * (u 2) ^ 2 +
    sh lam * p.θh ^ α + sr lam * p.θr ^ α
  let Llin : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ :=
    ihCLM + ehCLM +
      (sh lam * (-p.μh ^ α - u 0) + rh lam * u 0) • shCLM +
      (-eh lam * (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) + ih lam * p.α1 ^ α +
        qh lam * p.α2 ^ α) • ehCLM +
      (-ih lam * (p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2) + qh lam * u 2 +
        rh lam * (p.γ ^ α + u 1)) • ihCLM +
      (sh lam * p.φ ^ α - qh lam * (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) +
        rh lam * p.τ ^ α) • qhCLM +
      (-rh lam * p.μh ^ α) • rhCLM +
      (-sr lam * p.μr ^ α) • srCLM +
      (-er lam * (p.μr ^ α + p.α3 ^ α) + ir lam * p.α3 ^ α) • erCLM +
      (-ir lam * (p.μr ^ α + p.δr ^ α)) • irCLM
  have heq : (fun y ↦ pontryaginHamiltonian p α w y u lam) =
      fun y ↦ cU + Llin y +
        (eh lam - sh lam) * ((p.β1 ^ α * ir y + p.β2 ^ α * ih y) * sh y / totalHuman y) +
        (er lam - sr lam) * (p.β3 ^ α * sr y * ir y / totalRodent y) := by
    ext y
    rw [pontryaginHamiltonian_expanded]
    simp only [cU, Llin, add_apply, smul_apply, shCLM_apply, ehCLM_apply, ihCLM_apply,
      qhCLM_apply, rhCLM_apply, srCLM_apply, erCLM_apply, irCLM_apply, smul_eq_mul]
    ring
  rw [heq]
  have hf := (((hasFDerivAt_const cU x).add Llin.hasFDerivAt).add
    ((hasFDerivAt_div_clm
      ((((hasFDerivAt_proj_eq irCLM_apply x).const_mul (p.β1 ^ α)).add
        ((hasFDerivAt_proj_eq ihCLM_apply x).const_mul (p.β2 ^ α))).mul
        (hasFDerivAt_proj_eq shCLM_apply x))
      (hasFDerivAt_proj_eq totalHumanCLM_apply x) hNh).const_mul (eh lam - sh lam))).add
    ((hasFDerivAt_div_clm
      (((hasFDerivAt_proj_eq srCLM_apply x).const_mul (p.β3 ^ α)).mul
        (hasFDerivAt_proj_eq irCLM_apply x))
      (hasFDerivAt_proj_eq totalRodentCLM_apply x) hNr).const_mul (er lam - sr lam))
  refine hf.congr_fderiv ?_
  ext dx
  simp only [Llin, add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, Pi.mul_apply,
    innerSL_apply_apply, inner_euclidean8_eq, costateRHS_def, sh_mkCompartments,
    eh_mkCompartments, ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sr_mkCompartments,
    er_mkCompartments, ir_mkCompartments, shCLM_apply, ehCLM_apply, ihCLM_apply, qhCLM_apply,
    rhCLM_apply, srCLM_apply, erCLM_apply, irCLM_apply, totalHumanCLM_apply, totalRodentCLM_apply,
    smul_eq_mul]
  have hNh' : sh x + eh x + ih x + qh x + rh x ≠ 0 := by rwa [← totalHuman_apply]
  have hNr' : sr x + er x + ir x ≠ 0 := by rwa [← totalRodent_apply]
  rw [totalHuman_apply x, totalHuman_apply dx, totalRodent_apply x, totalRodent_apply dx]
  field_simp [hNh', hNr']
  ring

/-- Pointwise admissible control box $[0, 9/10]^3 \subseteq \mathrm{Fin}\,3 \to \mathbb{R}$. -/
def controlBox : Set (Fin 3 → ℝ) :=
  {v | ∀ k : Fin 3, v k ∈ Set.Icc 0 (9 / 10)}

/-- Unapplied definitional equality for `controlBox`. -/
theorem controlBox_def :
    controlBox = {v : Fin 3 → ℝ | ∀ k : Fin 3, v k ∈ Set.Icc 0 (9 / 10)} := by rfl

/-- Membership characterization for `controlBox`. -/
@[simp] theorem mem_controlBox_iff {v : Fin 3 → ℝ} :
    v ∈ controlBox ↔ ∀ k : Fin 3, v k ∈ Set.Icc 0 (9 / 10) := by rfl

/-- Convexity of `controlBox`. -/
theorem convex_controlBox : Convex ℝ controlBox :=
  fun _ hu _ hv _ _ ha hb hab k ↦ convex_Icc (0 : ℝ) (9 / 10) (hu k) (hv k) ha hb hab

/-- Repaired pointwise optimal control projection onto $[0, 9/10]^3$, using the differences
$\lambda_1 - \lambda_5$, $\lambda_3 - \lambda_5$, and $\lambda_3 - \lambda_4$. -/
noncomputable def optimalControlProjection (w : Fin 3 → ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) : Fin 3 → ℝ
  | 0 => max (min (((sh lam - rh lam) * sh x) / w 0) (9 / 10)) 0
  | 1 => max (min (((ih lam - rh lam) * ih x) / w 1) (9 / 10)) 0
  | 2 => max (min (((ih lam - qh lam) * ih x) / w 2) (9 / 10)) 0

/-- Unapplied definitional equality for `optimalControlProjection`. -/
theorem optimalControlProjection_def (w : Fin 3 → ℝ) (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControlProjection w x lam = fun k : Fin 3 ↦ match k with
      | 0 => max (min (((sh lam - rh lam) * sh x) / w 0) (9 / 10)) 0
      | 1 => max (min (((ih lam - rh lam) * ih x) / w 1) (9 / 10)) 0
      | 2 => max (min (((ih lam - qh lam) * ih x) / w 2) (9 / 10)) 0 := by rfl

/-- First coordinate ($u_1^*$) of `optimalControlProjection`. -/
@[simp] theorem optimalControlProjection_zero (w : Fin 3 → ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControlProjection w x lam 0 =
      max (min (((sh lam - rh lam) * sh x) / w 0) (9 / 10)) 0 := by rfl

/-- Second coordinate ($u_2^*$) of `optimalControlProjection`. -/
@[simp] theorem optimalControlProjection_one (w : Fin 3 → ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControlProjection w x lam 1 =
      max (min (((ih lam - rh lam) * ih x) / w 1) (9 / 10)) 0 := by rfl

/-- Third coordinate ($u_3^*$) of `optimalControlProjection`. -/
@[simp] theorem optimalControlProjection_two (w : Fin 3 → ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControlProjection w x lam 2 =
      max (min (((ih lam - qh lam) * ih x) / w 2) (9 / 10)) 0 := by rfl

/-- Every projected control vector lies in `controlBox`. -/
theorem optimalControlProjection_mem_controlBox (w : Fin 3 → ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) :
    optimalControlProjection w x lam ∈ controlBox := by
  intro k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, optimalControlProjection_zero,
      optimalControlProjection_one, optimalControlProjection_two, Set.mem_Icc, le_max_right,
      true_and, max_le_iff] <;>
    exact ⟨min_le_right _ _, by norm_num⟩

/-- Partial derivatives $\partial \mathcal{H} / \partial u_k$ of `pontryaginHamiltonian` with
respect to the control vector $u = (u_1, u_2, u_3)$. -/
noncomputable def hamiltonianControlGrad (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) : Fin 3 → ℝ
  | 0 => w 0 * u 0 - (sh lam - rh lam) * sh x
  | 1 => w 1 * u 1 - (ih lam - rh lam) * ih x
  | 2 => w 2 * u 2 - (ih lam - qh lam) * ih x

/-- Coordinate `0` of `hamiltonianControlGrad`. -/
@[simp] theorem hamiltonianControlGrad_zero (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    hamiltonianControlGrad w x u lam 0 = w 0 * u 0 - (sh lam - rh lam) * sh x := by rfl

/-- Coordinate `1` of `hamiltonianControlGrad`. -/
@[simp] theorem hamiltonianControlGrad_one (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    hamiltonianControlGrad w x u lam 1 = w 1 * u 1 - (ih lam - rh lam) * ih x := by rfl

/-- Coordinate `2` of `hamiltonianControlGrad`. -/
@[simp] theorem hamiltonianControlGrad_two (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8))
    (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    hamiltonianControlGrad w x u lam 2 = w 2 * u 2 - (ih lam - qh lam) * ih x := by rfl

/-- Exact Fréchet derivative of `pontryaginHamiltonian` with respect to the control vector
$u \in \mathrm{Fin}\,3 \to \mathbb{R}$. -/
theorem hasFDerivAt_pontryaginHamiltonian_control (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ pontryaginHamiltonian p α w x v lam)
      (∑ k : Fin 3, hamiltonianControlGrad w x u lam k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) u := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let c0 : ℝ := pontryaginHamiltonian p α w x 0 lam
  have heq : (fun v : Fin 3 → ℝ ↦ pontryaginHamiltonian p α w x v lam) =
      fun v ↦ c0 + (w 0 / 2 * (p0 v * p0 v) - (sh lam - rh lam) * sh x * p0 v) +
        (w 1 / 2 * (p1 v * p1 v) - (ih lam - rh lam) * ih x * p1 v) +
        (w 2 / 2 * (p2 v * p2 v) - (ih lam - qh lam) * ih x * p2 v) := by
    ext v
    simp only [c0, p0, p1, p2, ContinuousLinearMap.proj_apply, pontryaginHamiltonian_expanded,
      Pi.zero_apply]
    ring
  rw [heq]
  have hp0 : HasFDerivAt p0 p0 u := p0.hasFDerivAt
  have hp1 : HasFDerivAt p1 p1 u := p1.hasFDerivAt
  have hp2 : HasFDerivAt p2 p2 u := p2.hasFDerivAt
  have hd0 := ((hp0.mul hp0).const_mul (w 0 / 2)).sub (hp0.const_mul ((sh lam - rh lam) * sh x))
  have hd1 := ((hp1.mul hp1).const_mul (w 1 / 2)).sub (hp1.const_mul ((ih lam - rh lam) * ih x))
  have hd2 := ((hp2.mul hp2).const_mul (w 2 / 2)).sub (hp2.const_mul ((ih lam - qh lam) * ih x))
  refine (((hasFDerivAt_const c0 u).add hd0).add hd1 |>.add hd2).congr_fderiv ?_
  ext dv; rw [Fin.sum_univ_three]
  simp only [p0, p1, p2, add_apply, sub_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, hamiltonianControlGrad_zero, hamiltonianControlGrad_one,
    hamiltonianControlGrad_two, smul_eq_mul]
  ring

/-- Quadratic control difference identity for `pontryaginHamiltonian`. -/
theorem pontryaginHamiltonian_sub_control_eq (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u v : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    pontryaginHamiltonian p α w x v lam - pontryaginHamiltonian p α w x u lam =
      (∑ k : Fin 3, hamiltonianControlGrad w x u lam k * (v k - u k)) +
        ∑ k : Fin 3, w k / 2 * (v k - u k) ^ 2 := by
  rw [pontryaginHamiltonian_expanded, pontryaginHamiltonian_expanded, Fin.sum_univ_three,
    Fin.sum_univ_three, hamiltonianControlGrad_zero, hamiltonianControlGrad_one,
    hamiltonianControlGrad_two]
  ring

private lemma scalar_proj_vi {w c z y : ℝ} (hw : 0 < w)
    (hz : z = max (min (c / w) (9 / 10)) 0) (hy : y ∈ Set.Icc (0 : ℝ) (9 / 10)) :
    0 ≤ (w * z - c) * (y - z) := by
  subst hz; rcases hy with ⟨hy0, hy9⟩
  by_cases h1 : c / w ≤ 0
  · rw [max_eq_right (le_trans (min_le_left _ _) h1)]
    have hc : c ≤ 0 * w := (div_le_iff₀ hw).mp h1; nlinarith
  · push Not at h1
    by_cases h2 : c / w ≤ 9 / 10
    · rw [min_eq_left h2, max_eq_left h1.le]
      have hcz : w * (c / w) - c = 0 := by field_simp [hw.ne']; ring
      rw [hcz, zero_mul]
    · push Not at h2; rw [min_eq_right h2.le, max_eq_left (by norm_num)]
      have hc : 9 / 10 * w < c := (lt_div_iff₀ hw).mp h2; nlinarith

/-- Pointwise Hamiltonian minimization and first-order variational inequality equivalence on
`controlBox`: for strictly positive weights $w_k > 0$, a control $u^* \in [0, 9/10]^3$ minimizes
$v \mapsto \mathcal{H}(x, v, \lambda)$ on `controlBox` if and only if it satisfies the
variational inequality $\sum_k (\partial \mathcal{H} / \partial u_k)(v_k - u_k^*) \ge 0$ for all
$v \in \mathrm{controlBox}$, if and only if
$u^* = \mathrm{optimalControlProjection}\,w\,x\,\lambda$. -/
theorem isMinOn_pontryaginHamiltonian_control_iff (p : MonkeypoxRates) (α : ℝ) {w : Fin 3 → ℝ}
    (hw : ∀ k : Fin 3, 0 < w k) (x lam : EuclideanSpace ℝ (Fin 8))
    {uStar : Fin 3 → ℝ} (hu : uStar ∈ controlBox) :
    (IsMinOn (fun v ↦ pontryaginHamiltonian p α w x v lam) controlBox uStar ↔
        uStar = optimalControlProjection w x lam) ∧
      ((∀ v ∈ controlBox, 0 ≤ ∑ k : Fin 3, hamiltonianControlGrad w x uStar lam k *
          (v k - uStar k)) ↔
        uStar = optimalControlProjection w x lam) := by
  let uProj := optimalControlProjection w x lam
  have huProj_mem : uProj ∈ controlBox := optimalControlProjection_mem_controlBox w x lam
  have hProj_vi : ∀ v ∈ controlBox,
      0 ≤ ∑ k : Fin 3, hamiltonianControlGrad w x uProj lam k * (v k - uProj k) := fun v hv ↦ by
    rw [Fin.sum_univ_three]
    have h0 := scalar_proj_vi (hw 0) (optimalControlProjection_zero w x lam) (hv 0)
    have h1 := scalar_proj_vi (hw 1) (optimalControlProjection_one w x lam) (hv 1)
    have h2 := scalar_proj_vi (hw 2) (optimalControlProjection_two w x lam) (hv 2)
    simpa only [uProj, hamiltonianControlGrad_zero, hamiltonianControlGrad_one,
      hamiltonianControlGrad_two] using add_nonneg (add_nonneg h0 h1) h2
  have hquad_pos : ∀ u v : Fin 3 → ℝ, 0 ≤ ∑ k : Fin 3, w k / 2 * (v k - u k) ^ 2 := fun u v ↦ by
    rw [Fin.sum_univ_three]; have := hw 0; have := hw 1; have := hw 2; positivity
  have hmin_of_eq : uStar = uProj →
      IsMinOn (fun v ↦ pontryaginHamiltonian p α w x v lam) controlBox uStar := by
    rintro rfl; rw [isMinOn_iff]; intro v hv
    linarith [pontryaginHamiltonian_sub_control_eq p α w x uProj v lam, hProj_vi v hv,
      hquad_pos uProj v]
  have heq_of_min : IsMinOn (fun v ↦ pontryaginHamiltonian p α w x v lam) controlBox uStar →
      uStar = uProj := fun hmin ↦ by
    rw [isMinOn_iff] at hmin
    have hle := hmin uProj huProj_mem
    have hsub := pontryaginHamiltonian_sub_control_eq p α w x uProj uStar lam
    have hvi := hProj_vi uStar hu
    have hsq_le : ∑ k : Fin 3, w k / 2 * (uStar k - uProj k) ^ 2 ≤ 0 := by linarith
    rw [Fin.sum_univ_three] at hsq_le
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hq0 : 0 ≤ w 0 / 2 * (uStar 0 - uProj 0) ^ 2 := by positivity
    have hq1 : 0 ≤ w 1 / 2 * (uStar 1 - uProj 1) ^ 2 := by positivity
    have hq2 : 0 ≤ w 2 / 2 * (uStar 2 - uProj 2) ^ 2 := by positivity
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have : (uStar 0 - uProj 0) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (uStar 0 - uProj 0)]
    · have : (uStar 1 - uProj 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (uStar 1 - uProj 1)]
    · have : (uStar 2 - uProj 2) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (uStar 2 - uProj 2)]
  have hvi_imp_min :
      (∀ v ∈ controlBox, 0 ≤ ∑ k : Fin 3, hamiltonianControlGrad w x uStar lam k *
        (v k - uStar k)) →
      IsMinOn (fun v ↦ pontryaginHamiltonian p α w x v lam) controlBox uStar := fun hvi ↦ by
    rw [isMinOn_iff]; intro v hv
    linarith [pontryaginHamiltonian_sub_control_eq p α w x uStar v lam, hvi v hv,
      hquad_pos uStar v]
  refine ⟨⟨heq_of_min, hmin_of_eq⟩, ⟨fun hvi ↦ heq_of_min (hvi_imp_min hvi), ?_⟩⟩
  rintro rfl; exact hProj_vi

/-! ### Part 3: Co-State Bridge, Controlled-Drift Calculus, and Section 6 Errata -/

/-- Right-sided ABC-to-Volterra co-state bridge: any classical $C^1([0, t_f])$ co-state
$\lambda$ satisfying $\lambda(t_f) = 0$ and $(\prescript{\mathrm{ABC}}{t}D_{t_f}^\alpha
\lambda)(t) = g(t)$ on $[0, t_f]$ satisfies the right-sided Atangana–Baleanu Volterra equation
$\lambda(t) = (\prescript{\mathrm{AB}}{}I_{t_f^-}^\alpha g)(t)$ on $[0, t_f]$. -/
theorem costate_abIntegralRight_of_abcDerivRight {α B tf : ℝ}
    {lam g : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0)
    (hlam_cont : ContinuousOn lam (Set.Icc 0 tf))
    (hlam_diff : ∀ s ∈ Set.Ioo 0 tf, DifferentiableAt ℝ lam s)
    (hlam_deriv : ContinuousOn (deriv lam) (Set.Icc 0 tf))
    (hlam_tf : lam tf = 0)
    (heq : ∀ t ∈ Set.Icc 0 tf, MeasureTheory.abcDerivRight α B tf lam t = g t) :
    ∀ t ∈ Set.Icc 0 tf, lam t = MeasureTheory.abIntegralRight α B tf g t := by
  intro t ht
  have hinv := MeasureTheory.abIntegralRight_abcDerivRight hα0 hα1 hB hlam_cont hlam_diff
    hlam_deriv ht
  rw [hlam_tf, sub_zero] at hinv; rw [← hinv]
  exact MeasureTheory.abIntegralRight_congr (heq t ht) fun s hs ↦
    heq s ⟨ht.1.trans hs.1.le, hs.2.le⟩

/-- Continuous bilinear operator capturing the control-affine part of `controlledDrift`. -/
noncomputable def driftControlBilin :
    (Fin 3 → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8)) :=
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  (-p0).smulRight (shCLM.smulRight (mkCompartments 1 0 0 0 0 0 0 0)) +
    (-p1 - p2).smulRight (ihCLM.smulRight (mkCompartments 0 0 1 0 0 0 0 0)) +
    p2.smulRight (ihCLM.smulRight (mkCompartments 0 0 0 1 0 0 0 0)) +
    p0.smulRight (shCLM.smulRight (mkCompartments 0 0 0 0 1 0 0 0)) +
    p1.smulRight (ihCLM.smulRight (mkCompartments 0 0 0 0 1 0 0 0))

/-- Control-affine decomposition of `controlledDrift`. -/
theorem controlledDrift_eq_zero_add_bilin (p : MonkeypoxRates) (α : ℝ) (v : Fin 3 → ℝ)
    (y : EuclideanSpace ℝ (Fin 8)) :
    controlledDrift p α v y = controlledDrift p α 0 y + driftControlBilin v y := by
  apply compartments_ext <;>
    simp only [driftControlBilin, sh_add, eh_add, ih_add, qh_add, rh_add, sr_add, er_add,
      ir_add, sh_controlledDrift, eh_controlledDrift, ih_controlledDrift, qh_controlledDrift,
      rh_controlledDrift, sr_controlledDrift, er_controlledDrift, ir_controlledDrift,
      add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, shCLM_apply, ihCLM_apply, sh_smul, eh_smul, ih_smul,
      qh_smul, rh_smul, sr_smul, er_smul, ir_smul, sh_mkCompartments, eh_mkCompartments,
      ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sr_mkCompartments,
      er_mkCompartments, ir_mkCompartments, Pi.zero_apply] <;>
    ring

/-- Control-variation inner-product identity linking `driftControlBilin` and
`hamiltonianControlGrad`. -/
theorem inner_driftControlBilin_add_quad (p : MonkeypoxRates) (α : ℝ) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (u dv : Fin 3 → ℝ) (lam : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ lam (driftControlBilin dv x) + ∑ k : Fin 3, w k * u k * dv k =
      ∑ k : Fin 3, hamiltonianControlGrad w x u lam k * dv k := by
  have hb : driftControlBilin dv x = controlledDrift p α dv x - controlledDrift p α 0 x :=
    eq_sub_of_add_eq' (controlledDrift_eq_zero_add_bilin p α dv x).symm
  rw [hb, inner_euclidean8_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [sh_sub, eh_sub, ih_sub, qh_sub, rh_sub, sr_sub, er_sub, ir_sub,
    sh_controlledDrift, eh_controlledDrift, ih_controlledDrift, qh_controlledDrift,
    rh_controlledDrift, sr_controlledDrift, er_controlledDrift, ir_controlledDrift,
    Pi.zero_apply, hamiltonianControlGrad_zero, hamiltonianControlGrad_one,
    hamiltonianControlGrad_two]
  ring

/-- The uncontrolled drift `controlledDrift p α 0` is $C^2$ at every state with nonzero
human and rodent total populations. -/
theorem contDiffAt_controlledDrift_zero (p : MonkeypoxRates) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0) :
    ContDiffAt ℝ (2 : ℕ) (controlledDrift p α 0) x := by
  let L0 : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    (-p.μh ^ α) • shCLM.smulRight (mkCompartments 1 0 0 0 0 0 0 0) +
      p.φ ^ α • qhCLM.smulRight (mkCompartments 1 0 0 0 0 0 0 0) +
      (-(p.α1 ^ α + p.α2 ^ α + p.μh ^ α)) • ehCLM.smulRight (mkCompartments 0 1 0 0 0 0 0 0) +
      p.α1 ^ α • ehCLM.smulRight (mkCompartments 0 0 1 0 0 0 0 0) +
      (-(p.μh ^ α + p.δh ^ α + p.γ ^ α)) • ihCLM.smulRight (mkCompartments 0 0 1 0 0 0 0 0) +
      p.α2 ^ α • ehCLM.smulRight (mkCompartments 0 0 0 1 0 0 0 0) +
      (-(p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α)) •
        qhCLM.smulRight (mkCompartments 0 0 0 1 0 0 0 0) +
      p.γ ^ α • ihCLM.smulRight (mkCompartments 0 0 0 0 1 0 0 0) +
      p.τ ^ α • qhCLM.smulRight (mkCompartments 0 0 0 0 1 0 0 0) +
      (-p.μh ^ α) • rhCLM.smulRight (mkCompartments 0 0 0 0 1 0 0 0) +
      (-p.μr ^ α) • srCLM.smulRight (mkCompartments 0 0 0 0 0 1 0 0) +
      (-(p.μr ^ α + p.α3 ^ α)) • erCLM.smulRight (mkCompartments 0 0 0 0 0 0 1 0) +
      p.α3 ^ α • erCLM.smulRight (mkCompartments 0 0 0 0 0 0 0 1) +
      (-(p.μr ^ α + p.δr ^ α)) • irCLM.smulRight (mkCompartments 0 0 0 0 0 0 0 1)
  have heq : controlledDrift p α 0 = fun y ↦
      mkCompartments (p.θh ^ α) 0 0 0 0 (p.θr ^ α) 0 0 + L0 y +
        (((p.β1 ^ α * irCLM y + p.β2 ^ α * ihCLM y) * shCLM y) * (totalHumanCLM y)⁻¹) •
          mkCompartments (-1) 1 0 0 0 0 0 0 +
        ((p.β3 ^ α * srCLM y * irCLM y) * (totalRodentCLM y)⁻¹) •
          mkCompartments 0 0 0 0 0 (-1) 1 0 := by
    ext y i; refine congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) ?_
    apply compartments_ext <;>
      simp only [L0, sh_controlledDrift, eh_controlledDrift, ih_controlledDrift,
        qh_controlledDrift, rh_controlledDrift, sr_controlledDrift, er_controlledDrift,
        ir_controlledDrift, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        shCLM_apply, ehCLM_apply, ihCLM_apply, qhCLM_apply, rhCLM_apply, srCLM_apply,
        erCLM_apply, irCLM_apply, totalHumanCLM_apply, totalRodentCLM_apply, sh_add, eh_add,
        ih_add, qh_add, rh_add, sr_add, er_add, ir_add, sh_smul, eh_smul, ih_smul, qh_smul,
        rh_smul, sr_smul, er_smul, ir_smul, sh_mkCompartments, eh_mkCompartments,
        ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sr_mkCompartments,
        er_mkCompartments, ir_mkCompartments, Pi.zero_apply, div_eq_mul_inv] <;> ring
  rw [heq]
  have h1 : ContDiffAt ℝ (2 : ℕ)
      (fun y ↦ ((p.β1 ^ α * irCLM y + p.β2 ^ α * ihCLM y) * shCLM y) *
        (totalHumanCLM y)⁻¹) x :=
    (((contDiffAt_const.mul irCLM.contDiff.contDiffAt).add
      (contDiffAt_const.mul ihCLM.contDiff.contDiffAt)).mul shCLM.contDiff.contDiffAt).mul
      (totalHumanCLM.contDiff.contDiffAt.inv (by rwa [totalHumanCLM_apply]))
  have h2 : ContDiffAt ℝ (2 : ℕ)
      (fun y ↦ (p.β3 ^ α * srCLM y * irCLM y) * (totalRodentCLM y)⁻¹) x :=
    ((contDiffAt_const.mul srCLM.contDiff.contDiffAt).mul irCLM.contDiff.contDiffAt).mul
      (totalRodentCLM.contDiff.contDiffAt.inv (by rwa [totalRodentCLM_apply]))
  exact ((contDiffAt_const.add L0.contDiff.contDiffAt).add (h1.smul contDiffAt_const)).add
    (h2.smul contDiffAt_const)

/-- Differentiability and exact Jacobian decomposition of `controlledDrift p α v`. -/
theorem differentiableAt_controlledDrift (p : MonkeypoxRates) (α : ℝ) (v : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0) :
    DifferentiableAt ℝ (controlledDrift p α v) x ∧
      fderiv ℝ (controlledDrift p α v) x =
        fderiv ℝ (controlledDrift p α 0) x + driftControlBilin v := by
  have h0 := (contDiffAt_controlledDrift_zero p α hNh hNr).differentiableAt (by norm_num)
  rw [show controlledDrift p α v = fun y ↦ controlledDrift p α 0 y + driftControlBilin v y from
    funext (controlledDrift_eq_zero_add_bilin p α v)]
  exact ⟨h0.add (driftControlBilin v).differentiableAt,
    (h0.hasFDerivAt.add (driftControlBilin v).hasFDerivAt).fderiv⟩

/-- Exact directional-derivative duality between `costateRHS` and the state Jacobian of
`controlledDrift`. -/
theorem inner_costateRHS_eq (p : MonkeypoxRates) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (v : Fin 3 → ℝ) (lam dx : EuclideanSpace ℝ (Fin 8))
    (hNh : totalHuman x ≠ 0) (hNr : totalRodent x ≠ 0) :
    inner ℝ (costateRHS p α x v lam) dx =
      ih dx + eh dx + inner ℝ lam (fderiv ℝ (controlledDrift p α v) x dx) := by
  have h1 := hasFDerivAt_pontryaginHamiltonian_state p α 0 v lam hNh hNr
  have heq : (fun y ↦ pontryaginHamiltonian p α 0 y v lam) =
      fun y ↦ ih y + eh y + innerSL ℝ lam (controlledDrift p α v y) := by
    ext y; simp [pontryaginHamiltonian_apply, controlLagrangian_apply, innerSL_apply_apply]
  rw [heq] at h1
  have h2 := ((hasFDerivAt_proj_eq ihCLM_apply x).add (hasFDerivAt_proj_eq ehCLM_apply x)).add
    ((innerSL ℝ lam).hasFDerivAt.comp x
      (differentiableAt_controlledDrift p α v hNh hNr).1.hasFDerivAt)
  simpa only [innerSL_apply_apply, add_apply, ContinuousLinearMap.comp_apply, ihCLM_apply,
    ehCLM_apply] using congrArg (fun L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ ↦ L dx) (h1.unique h2)

/-- Literal printed second ($E_h$) co-state right-hand side expression with $-\lambda_1$ in place
of $+\lambda_1$ on the quotient-derivative term. -/
noncomputable def literalCostateEhRHS (p : MonkeypoxRates) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (lam : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  1 - sh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2) -
    eh lam * (((p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x) / (totalHuman x) ^ 2 +
      p.α1 ^ α + p.α2 ^ α + p.μh ^ α) +
    ih lam * p.α1 ^ α + qh lam * p.α2 ^ α

/-- Counterexample on `section7Rates` at $\alpha = 1/2$, $x = (1, \dots, 1)$, and
$\lambda = (1, 0, \dots, 0)$ showing that `literalCostateEhRHS` disagrees with the true partial
derivative $\partial \mathcal{H} / \partial E_h = \mathrm{eh}(\mathrm{costateRHS})$. -/
theorem literal_costate_eh_ne_true_partial :
    let x := mkCompartments 1 1 1 1 1 1 1 1
    let lam := mkCompartments 1 0 0 0 0 0 0 0
    literalCostateEhRHS section7Rates (1 / 2) x lam ≠
      eh (costateRHS section7Rates (1 / 2) x 0 lam) := by
  dsimp only; rw [literalCostateEhRHS, costateRHS_def, eh_mkCompartments]
  simp only [sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
    ir_mkCompartments, totalHuman_mkCompartments]
  have h1 := section7Rates_isPositive.β1_rpow_pos (1 / 2)
  have h2 := section7Rates_isPositive.β2_rpow_pos (1 / 2)
  intro heq; linarith

/-- Literal printed control projection formula using sums $\lambda_1 + \lambda_5$,
$\lambda_3 + \lambda_5$, and $\lambda_3 + \lambda_4$ in the numerators. -/
noncomputable def literalBbie3Projection (w : Fin 3 → ℝ)
    (x lam : EuclideanSpace ℝ (Fin 8)) : Fin 3 → ℝ
  | 0 => max (min (((sh lam + rh lam) * sh x) / w 0) (9 / 10)) 0
  | 1 => max (min (((ih lam + rh lam) * ih x) / w 1) (9 / 10)) 0
  | 2 => max (min (((ih lam + qh lam) * ih x) / w 2) (9 / 10)) 0

/-- Counterexample on `section7Rates` showing that `literalBbie3Projection` belongs to
`controlBox` yet achieves a strictly larger Pontryagin Hamiltonian value than
`optimalControlProjection`, and therefore fails to minimize $\mathcal{H}$ on `controlBox`. -/
theorem literal_bbie3_not_minimizer :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let x := mkCompartments 1 1 1 1 1 1 1 1
    let lam := mkCompartments (1 / 5) 0 (1 / 5) (1 / 5) (1 / 5) 0 0 0
    pontryaginHamiltonian section7Rates (1 / 2) w x (optimalControlProjection w x lam) lam <
        pontryaginHamiltonian section7Rates (1 / 2) w x (literalBbie3Projection w x lam) lam ∧
      ¬ IsMinOn (fun v ↦ pontryaginHamiltonian section7Rates (1 / 2) w x v lam) controlBox
        (literalBbie3Projection w x lam) := by
  dsimp only; set w : Fin 3 → ℝ := ![1, 1, 1]; set x := mkCompartments 1 1 1 1 1 1 1 1
  set lam := mkCompartments (1 / 5) 0 (1 / 5) (1 / 5) (1 / 5) 0 0 0
  have hu0 : optimalControlProjection w x lam 0 = 0 := by simp [w, x, lam]
  have hu1 : optimalControlProjection w x lam 1 = 0 := by simp [w, x, lam]
  have hu2 : optimalControlProjection w x lam 2 = 0 := by simp [w, x, lam]
  have hl0 : literalBbie3Projection w x lam 0 = 2 / 5 := by
    simp [w, x, lam, literalBbie3Projection]; norm_num
  have hl1 : literalBbie3Projection w x lam 1 = 2 / 5 := by
    simp [w, x, lam, literalBbie3Projection]; norm_num
  have hl2 : literalBbie3Projection w x lam 2 = 2 / 5 := by
    simp [w, x, lam, literalBbie3Projection]; norm_num
  have hdiff := pontryaginHamiltonian_sub_control_eq section7Rates (1 / 2) w x
    (optimalControlProjection w x lam) (literalBbie3Projection w x lam) lam
  have hpos : 0 < pontryaginHamiltonian section7Rates (1 / 2) w x
      (literalBbie3Projection w x lam) lam -
      pontryaginHamiltonian section7Rates (1 / 2) w x (optimalControlProjection w x lam) lam := by
    rw [hdiff, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hamiltonianControlGrad_zero, hamiltonianControlGrad_one,
      hamiltonianControlGrad_two, hu0, hu1, hu2, hl0, hl1, hl2, w, x, lam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, sh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments]
    norm_num
  have hlt := sub_pos.mp hpos
  exact ⟨hlt, fun hmin ↦ hlt.not_ge (hmin (optimalControlProjection_mem_controlBox w x lam))⟩

/-- Terminal-time incompatibility for classical $C^1$ co-state equations: whenever
$\lambda(t_f) = 0$, the second component of `abcDerivRight` at $t_f$ equals $0$, whereas the
second component of `costateRHS` at $t_f$ equals $1$. -/
theorem no_c1_costate_with_zero_terminal_value (p : MonkeypoxRates) (α B tf : ℝ)
    (xStar : ℝ → EuclideanSpace ℝ (Fin 8)) (uStar : ℝ → Fin 3 → ℝ)
    {lam : ℝ → EuclideanSpace ℝ (Fin 8)} (hlam_tf : lam tf = 0) :
    eh (MeasureTheory.abcDerivRight α B tf lam tf) = 0 ∧
      eh (costateRHS p α (xStar tf) (uStar tf) (lam tf)) = 1 ∧
      MeasureTheory.abcDerivRight α B tf lam tf ≠
        costateRHS p α (xStar tf) (uStar tf) (lam tf) := by
  have h1 : eh (MeasureTheory.abcDerivRight α B tf lam tf) = 0 := by
    rw [MeasureTheory.abcDerivRight_same, eh_zero]
  have h2 : eh (costateRHS p α (xStar tf) (uStar tf) (lam tf)) = 1 := by
    rw [hlam_tf, costateRHS_def, eh_mkCompartments]
    simp
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have := congrArg eh heq
  linarith

/-- Terminal-time non-vanishing for any right-sided AB Volterra co-state trajectory when
$\alpha < 1$ and $B \ne 0$: evaluating the integral equation at $t = t_f$ annihilates the
Riemann–Liouville memory tail and leaves $\lambda(t_f) = \frac{1-\alpha}{B} \nabla_x \mathcal{H}
(x^*(t_f), u^*(t_f), \lambda(t_f))$, which cannot vanish because the second component at
$\lambda(t_f) = 0$ equals $(1-\alpha)/B \ne 0$. -/
theorem volterra_costate_terminal_ne_zero (p : MonkeypoxRates) {α B tf : ℝ} (hα1 : α < 1)
    (hB : B ≠ 0) (xStar : ℝ → EuclideanSpace ℝ (Fin 8)) (uStar : ℝ → Fin 3 → ℝ)
    {lam : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hlam_tf : lam tf = MeasureTheory.abIntegralRight α B tf
      (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) tf) :
    lam tf = ((1 - α) / B) • costateRHS p α (xStar tf) (uStar tf) (lam tf) ∧
      lam tf ≠ 0 := by
  have hterm : lam tf = ((1 - α) / B) • costateRHS p α (xStar tf) (uStar tf) (lam tf) := by
    simpa only [MeasureTheory.abIntegralRight_same] using hlam_tf
  refine ⟨hterm, fun h0 ↦ ?_⟩
  have heh : eh (lam tf) = eh (((1 - α) / B) • costateRHS p α (xStar tf) (uStar tf) (lam tf)) :=
    congrArg eh hterm
  rw [h0, eh_zero, eh_smul, costateRHS_def, eh_mkCompartments] at heh
  simp only [sh_zero, eh_zero, ih_zero, qh_zero, zero_mul, add_zero, sub_zero, mul_one] at heh
  exact div_ne_zero (sub_pos.mpr hα1).ne' hB heh.symm

end Papers.arxiv_2602_13208
