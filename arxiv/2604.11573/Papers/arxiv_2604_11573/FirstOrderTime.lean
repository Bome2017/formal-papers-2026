module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.Equations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# First-Order Time Semi-Discrete Scheme and Weak Asymptotic Consistency

This module formalizes Section 2.3 and Section 2.4 of Artiano, Ranocha, and Samantaray,
*Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the Anelastic Limit
of the Isentropic Euler Equations with Gravity* (`arXiv:2604.11573v1`):

- `momentumFluxDivergence`: divergence $\nabla \cdot (\mathbf{q} \otimes \mathbf{q} / \rho)$ of
  the conservative momentum convective tensor;
- `IsFirstOrderTimeSemiDiscrete`: first-order semi-implicit time
  discretization updating $(\rho^n, \mathbf{q}^n)$ to $(\rho^{n+1}, \mathbf{q}^{n+1})$;
- `firstOrderExplicitMomentum` and
  `IsFirstOrderReformulatedTimeSemiDiscrete`: elliptic reformulation
  eliminating $\mathbf{q}^{n+1}$ into a scalar Helmholtz-type elliptic problem for $\rho^{n+1}$;
- `isFirstOrderTimeSemiDiscrete_iff_reformulated`: equivalence between the original and
  elliptic-reformulated first-order time semi-discrete schemes;
- `firstOrder_weak_asymptotic_consistency`: preservation of
  well-preparedness and weak asymptotic consistency with the variable-density anelastic limit
  system as $\varepsilon \to 0$;
- `firstOrder_not_strongly_asymptotic_preserving`: explicit counterexample showing that the
  first-order scheme fails to project ill-prepared initial data onto the well-prepared subspace.
-/

open MeasureTheory
open scoped Gradient Laplacian

namespace Papers.arxiv_2604_11573

public section

section MomentumFlux

variable {d : ℕ}

/-- Divergence of the conservative convective momentum tensor
$\nabla \cdot \left(\frac{\mathbf{q} \otimes \mathbf{q}}{\rho}\right)(x)$ whose $i$-th component
is $\sum_{j=1}^d \partial_{x_j}\left(\frac{q_i q_j}{\rho}\right)(x)$. -/
@[expose] noncomputable def momentumFluxDivergence
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    divergence (fun y ↦ WithLp.toLp 2 fun j ↦
      ((q y).ofLp i * (q y).ofLp j) / ρ y) x

lemma momentumFluxDivergence_def
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    momentumFluxDivergence ρ q x =
      WithLp.toLp 2 fun i ↦
        divergence (fun y ↦ WithLp.toLp 2 fun j ↦
          ((q y).ofLp i * (q y).ofLp j) / ρ y) x := rfl

@[simp, grind =]
lemma momentumFluxDivergence_apply
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (momentumFluxDivergence ρ q x).ofLp i =
      divergence (fun y ↦ WithLp.toLp 2 fun j ↦
        ((q y).ofLp i * (q y).ofLp j) / ρ y) x := rfl

/-- When $\mathbf{q} = \rho \mathbf{u}$ and $\rho$ is nonvanishing,
$\nabla \cdot (\mathbf{q} \otimes \mathbf{q} / \rho) = \nabla \cdot (\rho \mathbf{u} \otimes
\mathbf{u})$. -/
theorem momentumFluxDivergence_eq_tensorDivergence
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ y, ρ y ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    momentumFluxDivergence ρ (fun y ↦ ρ y • u y) x = tensorDivergence ρ u x := by
  ext i
  simp only [momentumFluxDivergence_apply, tensorDivergence_apply]
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 fun j ↦
        (((ρ y • u y).ofLp i * (ρ y • u y).ofLp j) / ρ y)) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (ρ y * (u y).ofLp i) • u y) := by
    ext y j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hy := hρ y
    field_simp [hy]
  rw [hfun]

end MomentumFlux

section FirstOrderSchemes

variable {d : ℕ}

/-- First-order time semi-discrete scheme (`\label{def:1st_TSD}`, equations
`\label{eq:mass_fo}`–`\label{eq:mom_fo}`) updating $(\rho^n, \mathbf{q}^n)$ to
$(\rho^{n+1}, \mathbf{q}^{n+1})$ over time step $\Delta t$ at scaled Mach number $\varepsilon$. -/
@[expose] def IsFirstOrderTimeSemiDiscrete
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (ρₙ₁ x - ρₙ x) / dt + divergence qₙ₁ x = 0 ∧
  (1 / dt) • (qₙ₁ x - qₙ x) + momentumFluxDivergence ρₙ qₙ x +
    (1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x + ρₙ x • ∇ φ x) -
    (1 / ε ^ 2) • (∇ ρₙ x - (ρₙ x / ρeq x) • ∇ ρeq x) +
    (1 / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x) = 0

lemma isFirstOrderTimeSemiDiscrete_def
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderTimeSemiDiscrete γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x =
      ((ρₙ₁ x - ρₙ x) / dt + divergence qₙ₁ x = 0 ∧
      (1 / dt) • (qₙ₁ x - qₙ x) + momentumFluxDivergence ρₙ qₙ x +
        (1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x + ρₙ x • ∇ φ x) -
        (1 / ε ^ 2) • (∇ ρₙ x - (ρₙ x / ρeq x) • ∇ ρeq x) +
        (1 / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x) = 0) := rfl

@[simp, grind =]
lemma isFirstOrderTimeSemiDiscrete_iff
    {γ ε dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderTimeSemiDiscrete γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x ↔
      (ρₙ₁ x - ρₙ x) / dt + divergence qₙ₁ x = 0 ∧
      (1 / dt) • (qₙ₁ x - qₙ x) + momentumFluxDivergence ρₙ qₙ x +
        (1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x + ρₙ x • ∇ φ x) -
        (1 / ε ^ 2) • (∇ ρₙ x - (ρₙ x / ρeq x) • ∇ ρeq x) +
        (1 / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x) = 0 := Iff.rfl

/-- Explicit momentum predictor $\hat{\mathbf{q}}^{n+1}$. -/
@[expose] noncomputable def firstOrderExplicitMomentum
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  qₙ x - dt • momentumFluxDivergence ρₙ qₙ x -
    (dt / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x + ρₙ x • ∇ φ x) +
    (dt / ε ^ 2) • (∇ ρₙ x - (ρₙ x / ρeq x) • ∇ ρeq x)

lemma firstOrderExplicitMomentum_def
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ x =
      qₙ x - dt • momentumFluxDivergence ρₙ qₙ x -
        (dt / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x + ρₙ x • ∇ φ x) +
        (dt / ε ^ 2) • (∇ ρₙ x - (ρₙ x / ρeq x) • ∇ ρeq x) := rfl

/-- Reformulated first-order time semi-discrete scheme (`\label{def:1st_TSD_rf}`, equations
`\label{eq:elliptic_fo}` and `\label{eq:mom_fo_wh}`): first solves the linear elliptic equation
for $\rho^{n+1}$, then updates $\mathbf{q}^{n+1}$ explicitly from $\hat{\mathbf{q}}^{n+1}$. -/
@[expose] def IsFirstOrderReformulatedTimeSemiDiscrete
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  -(dt ^ 2 / ε ^ 2) * Δ ρₙ₁ x +
    (dt ^ 2 / ε ^ 2) * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x +
    ρₙ₁ x =
      ρₙ x - dt * divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x ∧
  qₙ₁ x =
    firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ x -
      (dt / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x)

lemma isFirstOrderReformulatedTimeSemiDiscrete_def
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderReformulatedTimeSemiDiscrete γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x =
      (-(dt ^ 2 / ε ^ 2) * Δ ρₙ₁ x +
        (dt ^ 2 / ε ^ 2) * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x +
        ρₙ₁ x =
          ρₙ x - dt * divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x ∧
      qₙ₁ x =
        firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ x -
          (dt / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x)) := rfl

@[simp, grind =]
lemma isFirstOrderReformulatedTimeSemiDiscrete_iff
    {γ ε dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderReformulatedTimeSemiDiscrete γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x ↔
      -(dt ^ 2 / ε ^ 2) * Δ ρₙ₁ x +
        (dt ^ 2 / ε ^ 2) * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x +
        ρₙ₁ x =
          ρₙ x - dt * divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x ∧
      qₙ₁ x =
        firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ x -
          (dt / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x) := Iff.rfl

/-- Algebraic equivalence between the first-order momentum equation and
the explicit momentum recovery formula when $\Delta t \neq 0$. -/
theorem firstOrder_momentum_iff_explicit_recovery
    {γ ε dt : ℝ} (hdt : dt ≠ 0)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 / dt) • (qₙ₁ x - qₙ x) + momentumFluxDivergence ρₙ qₙ x +
      (1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x + ρₙ x • ∇ φ x) -
      (1 / ε ^ 2) • (∇ ρₙ x - (ρₙ x / ρeq x) • ∇ ρeq x) +
      (1 / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x) = 0 ↔
    qₙ₁ x =
      firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ x -
        (dt / ε ^ 2) • (∇ ρₙ₁ x - (ρₙ₁ x / ρeq x) • ∇ ρeq x) := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h
    simp only [firstOrderExplicitMomentum_def, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
    have hmul := congrArg (dt * ·) hi
    simp only [mul_zero] at hmul
    have h1 : dt * (1 / dt * ((qₙ₁ x).ofLp i - (qₙ x).ofLp i)) =
        (qₙ₁ x).ofLp i - (qₙ x).ofLp i := by
      field_simp [hdt]
    linear_combination hmul - h1
  · intro h
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h
    simp only [firstOrderExplicitMomentum_def, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
    have hsub : (qₙ₁ x).ofLp i - (qₙ x).ofLp i =
        -(dt * (momentumFluxDivergence ρₙ qₙ x).ofLp i) -
        dt / ε ^ 2 * ((∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x).ofLp i +
          ρₙ x * (∇ φ x).ofLp i) +
        dt / ε ^ 2 * ((∇ ρₙ x).ofLp i - ρₙ x / ρeq x * (∇ ρeq x).ofLp i) -
        dt / ε ^ 2 * ((∇ ρₙ₁ x).ofLp i - ρₙ₁ x / ρeq x * (∇ ρeq x).ofLp i) := by
      linarith
    calc
      1 / dt * ((qₙ₁ x).ofLp i - (qₙ x).ofLp i) + (momentumFluxDivergence ρₙ qₙ x).ofLp i +
        1 / ε ^ 2 * ((∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x).ofLp i +
          ρₙ x * (∇ φ x).ofLp i) -
        1 / ε ^ 2 * ((∇ ρₙ x).ofLp i - ρₙ x / ρeq x * (∇ ρeq x).ofLp i) +
        1 / ε ^ 2 * ((∇ ρₙ₁ x).ofLp i - ρₙ₁ x / ρeq x * (∇ ρeq x).ofLp i)
      _ = (1 / dt) * (((qₙ₁ x).ofLp i - (qₙ x).ofLp i) +
          dt * (momentumFluxDivergence ρₙ qₙ x).ofLp i +
          dt / ε ^ 2 * ((∇ (fun y ↦ isentropicPressure γ (ρₙ y)) x).ofLp i +
            ρₙ x * (∇ φ x).ofLp i) -
          dt / ε ^ 2 * ((∇ ρₙ x).ofLp i - ρₙ x / ρeq x * (∇ ρeq x).ofLp i) +
          dt / ε ^ 2 * ((∇ ρₙ₁ x).ofLp i - ρₙ₁ x / ρeq x * (∇ ρeq x).ofLp i)) := by
        field_simp [hdt]
      _ = 0 := by
        rw [hsub]
        ring

/-- Proposition in Section 2.3 (`\label{def:1st_TSD}` $\iff$ `\label{def:1st_TSD_rf}`):
on any open neighborhood $U$ where $\rho^{n+1}$ is $C^2$, $\hat{\mathbf{q}}^{n+1}$ and
$\frac{\rho^{n+1}}{\rho_{\mathrm{eq}}}\nabla\rho_{\mathrm{eq}}$ are differentiable, and
$\Delta t \neq 0$, the original first-order time semi-discrete scheme and the elliptic-reformulated
scheme are equivalent. -/
theorem isFirstOrderTimeSemiDiscrete_iff_reformulated
    {γ ε dt : ℝ} (hdt : dt ≠ 0)
    {φ ρeq ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hρ_c2 : ∀ x ∈ U, ContDiffAt ℝ 2 ρₙ₁ x)
    (hqhat_diff : ∀ x ∈ U,
      DifferentiableAt ℝ (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x)
    (hlin_diff : ∀ x ∈ U,
      DifferentiableAt ℝ (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x) :
    (∀ x ∈ U, IsFirstOrderTimeSemiDiscrete γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x) ↔
    (∀ x ∈ U, IsFirstOrderReformulatedTimeSemiDiscrete γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x) := by
  have hdiv_rec : ∀ x ∈ U,
      divergence (fun y ↦ firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
        (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y)) x =
      divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x -
        (dt / ε ^ 2) * Δ ρₙ₁ x +
        (dt / ε ^ 2) * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x := by
    intro x hx
    have hgrad_diff : DifferentiableAt ℝ (∇ ρₙ₁) x := by
      have hf : DifferentiableAt ℝ (fderiv ℝ ρₙ₁) x :=
        ((hρ_c2 x hx).fderiv_right (by norm_num)).differentiableAt one_ne_zero
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiableAt.comp x hf
    have hsub_diff : DifferentiableAt ℝ
        (fun y ↦ ∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y) x :=
      hgrad_diff.sub (hlin_diff x hx)
    have hsmul_diff : DifferentiableAt ℝ
        (fun y ↦ (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y)) x :=
      hsub_diff.const_smul (dt / ε ^ 2)
    rw [divergence_sub (hqhat_diff x hx) hsmul_diff,
      divergence_const_smul (dt / ε ^ 2) hsub_diff,
      divergence_sub hgrad_diff (hlin_diff x hx),
      divergence_gradient_eq_laplacian (hρ_c2 x hx)]
    ring
  have hdiv_eq : ∀ x ∈ U,
      (∀ y ∈ U, qₙ₁ y = firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
        (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y)) →
      divergence qₙ₁ x =
        divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x -
          (dt / ε ^ 2) * Δ ρₙ₁ x +
          (dt / ε ^ 2) * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x := by
    intro x hx hq_eq
    have hev : qₙ₁ =ᶠ[nhds x] fun y ↦ firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
        (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hq_eq
    have hdiv_congr : divergence qₙ₁ x = divergence
        (fun y ↦ firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
          (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y)) x := by
      simp only [divergence_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun y ↦ (qₙ₁ y).ofLp i) =ᶠ[nhds x]
          (fun y ↦ (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
            (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y)).ofLp i) :=
        hev.fun_comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      rw [hev_i.fderiv_eq]
    rw [hdiv_congr, hdiv_rec x hx]
  constructor
  · intro h x hx
    have hmom : ∀ y ∈ U, qₙ₁ y = firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
        (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y) :=
      fun y hy ↦ (firstOrder_momentum_iff_explicit_recovery hdt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ y).mp
        (h y hy).2
    refine ⟨?_, hmom x hx⟩
    have hmass := (h x hx).1
    rw [hdiv_eq x hx hmom] at hmass
    have hmul := congrArg (dt * ·) hmass
    simp only [mul_zero] at hmul
    have h1 : dt * ((ρₙ₁ x - ρₙ x) / dt) = ρₙ₁ x - ρₙ x := by
      field_simp [hdt]
    linear_combination hmul - h1
  · intro h x hx
    have hmom : ∀ y ∈ U, qₙ₁ y = firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ y -
        (dt / ε ^ 2) • (∇ ρₙ₁ y - (ρₙ₁ y / ρeq y) • ∇ ρeq y) :=
      fun y hy ↦ (h y hy).2
    refine ⟨?_, (firstOrder_momentum_iff_explicit_recovery hdt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ x).mpr
      (hmom x hx)⟩
    rw [hdiv_eq x hx hmom]
    have hell := (h x hx).1
    calc
      (ρₙ₁ x - ρₙ x) / dt +
        (divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x -
          dt / ε ^ 2 * Δ ρₙ₁ x +
          dt / ε ^ 2 * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x)
      _ = (1 / dt) * (-(dt ^ 2 / ε ^ 2) * Δ ρₙ₁ x +
          (dt ^ 2 / ε ^ 2) * divergence (fun y ↦ (ρₙ₁ y / ρeq y) • ∇ ρeq y) x +
          ρₙ₁ x - (ρₙ x - dt * divergence (firstOrderExplicitMomentum γ ε dt φ ρeq ρₙ qₙ) x)) := by
        field_simp [hdt]
        ring
      _ = 0 := by
        rw [hell, sub_self, mul_zero]

end FirstOrderSchemes

section AsymptoticConsistency

variable {d : ℕ}

/-- Asymptotic $\mathcal{O}(\varepsilon^{-2})$ and $\mathcal{O}(\varepsilon^0)$ equations
(`eq:oepsm2_den`–`eq:ane_lim_mom`) extracted from the first-order time semi-discrete scheme
(`def:1st_TSD`) under the multi-scale decompositions $\rho^m = \rho^m_{(0)} + \varepsilon^2
\rho^m_{(2)}$ and $\mathbf{u}^m = \mathbf{u}^m_{(0)} + \varepsilon \mathbf{u}^m_{(1)}$. -/
@[expose] def IsFirstOrderAsymptoticLimit
    (γ dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x + ρ₀ₙ x • ∇ φ x) -
    (∇ ρ₀ₙ x - (ρ₀ₙ x / ρeq x) • ∇ ρeq x) +
    (∇ ρ₀ₙ₁ x - (ρ₀ₙ₁ x / ρeq x) • ∇ ρeq x) = 0 ∧
  (ρ₀ₙ₁ x - ρ₀ₙ x) / dt + divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
  (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) +
    tensorDivergence ρ₀ₙ u₀ₙ x +
    (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
    ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x +
    ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x = 0

lemma isFirstOrderAsymptoticLimit_def
    (γ dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAsymptoticLimit γ dt φ ρeq ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁ x =
      ((∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x + ρ₀ₙ x • ∇ φ x) -
        (∇ ρ₀ₙ x - (ρ₀ₙ x / ρeq x) • ∇ ρeq x) +
        (∇ ρ₀ₙ₁ x - (ρ₀ₙ₁ x / ρeq x) • ∇ ρeq x) = 0 ∧
      (ρ₀ₙ₁ x - ρ₀ₙ x) / dt + divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) +
        tensorDivergence ρ₀ₙ u₀ₙ x +
        (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
        ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x +
        ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x = 0) := rfl

@[simp, grind =]
lemma isFirstOrderAsymptoticLimit_iff
    {γ dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderAsymptoticLimit γ dt φ ρeq ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁ x ↔
      (∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x + ρ₀ₙ x • ∇ φ x) -
        (∇ ρ₀ₙ x - (ρ₀ₙ x / ρeq x) • ∇ ρeq x) +
        (∇ ρ₀ₙ₁ x - (ρ₀ₙ₁ x / ρeq x) • ∇ ρeq x) = 0 ∧
      (ρ₀ₙ₁ x - ρ₀ₙ x) / dt + divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 ∧
      (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) +
        tensorDivergence ρ₀ₙ u₀ₙ x +
        (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
        ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x +
        ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x = 0 := Iff.rfl

/-- Proposition `\label{prop:ap_1st}` (Weak asymptotic consistency of the first-order scheme):
suppose $(\rho^n, \mathbf{u}^n)$ is well-prepared on an open neighborhood $U$ of the
non-degenerate box $\Omega = \prod_{i=1}^d [a_i, b_i]$ ($a_i < b_i$), where
$\rho_{\mathrm{eq}} > 0$ satisfies both nonlinear and linear hydrostatic balance.
If $(\rho^{n+1}, \mathbf{u}^{n+1})$ admits the multi-scale decomposition
`\label{eq:rho_md}`–`\label{eq:u_md}` satisfying the asymptotic equations
`IsFirstOrderAsymptoticLimit` on $\Omega$ with no-flux boundary conditions on $\partial\Omega$,
then:
1. $\rho^{n+1}_{(0)} = \rho_{\mathrm{eq}}$ on $\Omega$;
2. $\nabla \cdot (\rho^{n+1}_{(0)} \mathbf{u}^{n+1}_{(0)}) = 0$ on $\Omega$, so
   $(\rho^{n+1}, \mathbf{u}^{n+1})$ is well-prepared on $\Omega$;
3. $(\rho^{n+1}_{(0)}, \mathbf{u}^{n+1}_{(0)})$ satisfies the consistent discrete anelastic limit
   momentum equation. -/
theorem firstOrder_weak_asymptotic_consistency
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {a b : Fin (d + 1) → ℝ} (hlt : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U)
    (hΩU : WithLp.toLp 2 '' Set.Icc a b ⊆ U)
    {φ ρeq : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hwp_n : IsWellPrepared U ρeq ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ)
    (hdec_rho : ∀ ε x, ρₙ₁ ε x = ρ₀ₙ₁ x + ε ^ 2 * ρ₂ₙ₁ x)
    (hdec_u : ∀ ε x, uₙ₁ ε x = u₀ₙ₁ x + ε • u₁ₙ₁ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, 0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq (WithLp.toLp 2 '' Set.Icc a b))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀ₙ₁_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρ₀ₙ₁ x)
    (hq_c1 : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      ContDiffAt ℝ 1 (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x)
    (hbc :
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀ₙ₁ (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      IsFirstOrderAsymptoticLimit γ dt φ ρeq ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁ x) :
    (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ρ₀ₙ₁ x = ρeq x) ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0) ∧
    IsWellPrepared (WithLp.toLp 2 '' Set.Icc a b) ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      (1 / dt) • (ρ₀ₙ₁ x • u₀ₙ₁ x - ρ₀ₙ x • u₀ₙ x) +
        tensorDivergence ρ₀ₙ u₀ₙ x +
        (∇ (fun y ↦ ρ₂ₙ y * isentropicPressureDeriv γ (ρ₀ₙ y)) x + ρ₂ₙ x • ∇ φ x) -
        ∇ (fun y ↦ ρ₂ₙ y - ρ₂ₙ₁ y) x +
        ((ρ₂ₙ x - ρ₂ₙ₁ x) / ρeq x) • ∇ ρeq x = 0) := by
  let Ω := WithLp.toLp 2 '' Set.Icc a b
  -- Step 1: O(ε⁻²) momentum balance forces linear hydrostatic balance for ρ₀ₙ₁ on Ω
  have hlhb_n1 : ∀ x ∈ Ω, IsLinearHydrostaticBalance ρeq ρ₀ₙ₁ x := by
    intro x hx
    have hxU : x ∈ U := hΩU hx
    have hev_rho : ρ₀ₙ =ᶠ[nhds x] ρeq :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) hwp_n.2.2.1
    have hgrad_rho : ∇ ρ₀ₙ x = ∇ ρeq x := by
      simp only [gradient, hev_rho.fderiv_eq]
    have hev_p : (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) =ᶠ[nhds x]
        (fun y ↦ isentropicPressure γ (ρeq y)) :=
      hev_rho.fun_comp (isentropicPressure γ)
    have hgrad_p : ∇ (fun y ↦ isentropicPressure γ (ρ₀ₙ y)) x =
        ∇ (fun y ↦ isentropicPressure γ (ρeq y)) x := by
      simp only [gradient, hev_p.fderiv_eq]
    have h1 := (hlim x hx).1
    rw [hgrad_p, hgrad_rho, hwp_n.2.2.1 x hxU] at h1
    have hhb_x : ∇ (fun y ↦ isentropicPressure γ (ρeq y)) x + ρeq x • ∇ φ x = 0 :=
      add_eq_zero_iff_eq_neg.mpr (isHydrostaticBalance_iff.mp (hρeq_hb x hx))
    have hlhb_x : ∇ ρeq x - (ρeq x / ρeq x) • ∇ ρeq x = 0 :=
      isLinearHydrostaticBalance_iff.mp (hρeq_lhb x hx)
    rw [hhb_x, hlhb_x, sub_zero, zero_add] at h1
    exact h1
  -- Step 2: Unique constant multiple K * ρeq on the box Ω
  obtain ⟨K, hK⟩ := eq_const_mul_of_isLinearHydrostaticBalance
    hρeq_diff hρ₀ₙ₁_diff hρeq_pos hlhb_n1
  -- Step 3: Integrate O(ε⁰) mass balance over Ω to prove K = 1
  have hdiv_int : ∫ x in Set.Icc a b,
      divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) (WithLp.toLp 2 x) = 0 :=
    integral_divergence_box_eq_zero (fun i ↦ (hlt i).le) hq_c1 hbc
  let eL : (Fin (d + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hρeq_box_cont : ContinuousOn
      (fun x : Fin (d + 1) → ℝ ↦ ρeq (WithLp.toLp 2 x)) (Set.Icc a b) :=
    hρeq_cont.comp eL.continuous.continuousOn fun x hx ↦ ⟨x, hx, rfl⟩
  have hρeq_int_pos : 0 < ∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x) :=
    integral_pos_of_pos_on_box hlt hρeq_cont hρeq_pos
  have hρeq_int_eq :
      (∫ x in Set.Icc a b, (ρ₀ₙ₁ (WithLp.toLp 2 x) - ρ₀ₙ (WithLp.toLp 2 x)) / dt) =
      ((K - 1) / dt) * ∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x) := by
    have hcongr : Set.EqOn
        (fun x : Fin (d + 1) → ℝ ↦ (ρ₀ₙ₁ (WithLp.toLp 2 x) - ρ₀ₙ (WithLp.toLp 2 x)) / dt)
        (fun x : Fin (d + 1) → ℝ ↦ ((K - 1) / dt) * ρeq (WithLp.toLp 2 x)) (Set.Icc a b) := by
      intro x hx
      dsimp only
      have hxΩ : WithLp.toLp 2 x ∈ Ω := ⟨x, hx, rfl⟩
      rw [hK _ hxΩ, hwp_n.2.2.1 _ (hΩU hxΩ)]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
  have hmass_int :
      (∫ x in Set.Icc a b, (ρ₀ₙ₁ (WithLp.toLp 2 x) - ρ₀ₙ (WithLp.toLp 2 x)) / dt) +
      (∫ x in Set.Icc a b, divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) (WithLp.toLp 2 x)) = 0 := by
    have hint1 : IntegrableOn
        (fun x : Fin (d + 1) → ℝ ↦ (ρ₀ₙ₁ (WithLp.toLp 2 x) - ρ₀ₙ (WithLp.toLp 2 x)) / dt)
        (Set.Icc a b) := by
      have h1 : IntegrableOn
          (fun x : Fin (d + 1) → ℝ ↦ ((K - 1) / dt) * ρeq (WithLp.toLp 2 x))
          (Set.Icc a b) :=
        (hρeq_box_cont.integrableOn_Icc).const_mul ((K - 1) / dt)
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
      have hxΩ : WithLp.toLp 2 x ∈ Ω := ⟨x, hx, rfl⟩
      rw [hK _ hxΩ, hwp_n.2.2.1 _ (hΩU hxΩ)]
      ring
    have hint2 : IntegrableOn
        (fun x : Fin (d + 1) → ℝ ↦ divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) (WithLp.toLp 2 x))
        (Set.Icc a b) := by
      have hcont_div : ContinuousOn
          (fun x : Fin (d + 1) → ℝ ↦ divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) (WithLp.toLp 2 x))
          (Set.Icc a b) := by
        have hdiv_eq_sum :
            (fun x : Fin (d + 1) → ℝ ↦ divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) (WithLp.toLp 2 x)) =
            fun x ↦ ∑ i : Fin (d + 1),
              (fderiv ℝ (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i) (WithLp.toLp 2 x))
                (EuclideanSpace.single i 1) := by
          ext x
          exact divergence_def _ _
        rw [hdiv_eq_sum]
        have hterm : ∀ i : Fin (d + 1), ContinuousOn
            (fun x : Fin (d + 1) → ℝ ↦
              (fderiv ℝ (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i) (WithLp.toLp 2 x))
                (EuclideanSpace.single i 1)) (Set.Icc a b) := by
          intro i x hx
          have hxΩ : WithLp.toLp 2 x ∈ Ω := ⟨x, hx, rfl⟩
          have hproj : ContDiffAt ℝ 1 (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i) (WithLp.toLp 2 x) :=
            (((ContinuousLinearMap.proj i).comp
              (WithLp.linearEquiv 2 ℝ
                (Fin (d + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
              ).contDiff.contDiffAt).comp (WithLp.toLp 2 x) (hq_c1 _ hxΩ)
          have hfd_cont : ContinuousAt (fderiv ℝ (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i))
              (WithLp.toLp 2 x) :=
            hproj.continuousAt_fderiv one_ne_zero
          have h1 : ContinuousAt (fun y ↦ (fderiv ℝ (fun z ↦ (ρ₀ₙ₁ z • u₀ₙ₁ z).ofLp i) y)
              (EuclideanSpace.single i 1)) (WithLp.toLp 2 x) :=
            (ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single i 1)).continuous.continuousAt.comp hfd_cont
          exact (h1.comp eL.continuous.continuousAt).continuousWithinAt
        induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert i s hi ih =>
          have hsum :
              (fun x : Fin (d + 1) → ℝ ↦ ∑ j ∈ insert i s,
                (fderiv ℝ (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp j) (WithLp.toLp 2 x))
                  (EuclideanSpace.single j 1)) =
              (fun x : Fin (d + 1) → ℝ ↦
                (fderiv ℝ (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i) (WithLp.toLp 2 x))
                  (EuclideanSpace.single i 1) +
                ∑ j ∈ s,
                  (fderiv ℝ (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp j) (WithLp.toLp 2 x))
                    (EuclideanSpace.single j 1)) := by
            ext x
            exact Finset.sum_insert hi
          rw [hsum]
          exact (hterm i).add ih
      exact hcont_div.integrableOn_Icc
    rw [← integral_add hint1 hint2]
    have hzero : Set.EqOn
        (fun x : Fin (d + 1) → ℝ ↦
          (ρ₀ₙ₁ (WithLp.toLp 2 x) - ρ₀ₙ (WithLp.toLp 2 x)) / dt +
          divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) (WithLp.toLp 2 x))
        (fun _ ↦ 0) (Set.Icc a b) := by
      intro x hx
      exact (hlim (WithLp.toLp 2 x) ⟨x, hx, rfl⟩).2.1
    rw [setIntegral_congr_fun measurableSet_Icc hzero, integral_zero]
  rw [hρeq_int_eq, hdiv_int, add_zero] at hmass_int
  have hK1 : K = 1 := by
    rcases mul_eq_zero.mp hmass_int with hfrac | hpos
    · have hsub : K - 1 = 0 := (div_eq_zero_iff.mp hfrac).resolve_right hdt
      linarith
    · linarith
  -- Step 4: Conclude ρ₀ₙ₁ = ρeq, divergence-free mass flux, and well-preparedness on Ω
  have hρ₀ₙ₁_eq : ∀ x ∈ Ω, ρ₀ₙ₁ x = ρeq x := by
    intro x hx
    rw [hK x hx, hK1, one_mul]
  have hdiv_zero : ∀ x ∈ Ω, divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0 := by
    intro x hx
    have hm := (hlim x hx).2.1
    rw [hρ₀ₙ₁_eq x hx, hwp_n.2.2.1 x (hΩU hx), sub_self, zero_div, zero_add] at hm
    exact hm
  exact ⟨hρ₀ₙ₁_eq, hdiv_zero, ⟨hdec_rho, hdec_u, hρ₀ₙ₁_eq, hdiv_zero⟩,
    fun x hx ↦ (hlim x hx).2.2⟩

/-- Remark in Section 2.4 (Failure of strong asymptotic consistency for ill-prepared data):
when the initial datum $(\rho^n, \mathbf{u}^n)$ is merely ill-prepared
with $\rho^n_{(0)} \neq \rho_{\mathrm{eq}}$, satisfying the $\varepsilon$-dependent first-order
scheme (`IsFirstOrderTimeSemiDiscrete` for all $\varepsilon \neq 0$) and the asymptotic limit
equations (`IsFirstOrderAsymptoticLimit`) does **not** project
$(\rho^{n+1}, \mathbf{u}^{n+1})$ onto the well-prepared subspace (`IsWellPrepared`) nor force
$\rho^{n+1}_{(0)} = \rho_{\mathrm{eq}}$. -/
theorem firstOrder_not_strongly_asymptotic_preserving :
    ∃ (a b : Fin 1 → ℝ) (φ ρeq : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ρₙ ρₙ₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (uₙ uₙ₁ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ₙ u₁ₙ u₀ₙ₁ u₁ₙ₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ i, a i < b i) ∧
      (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
        0 < ρeq x ∧ IsHydrostaticBalance 2 φ ρeq x ∧
          IsLinearHydrostaticBalance ρeq ρeq x) ∧
      IsIllPrepared a b ρₙ uₙ ρ₀ₙ ρ₂ₙ u₀ₙ u₁ₙ ∧
      IsIllPrepared a b ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
      (∀ ε : ℝ, ε ≠ 0 → ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
        IsFirstOrderTimeSemiDiscrete 2 ε 1 φ ρeq (ρₙ ε) (ρₙ₁ ε)
          (fun y ↦ ρₙ ε y • uₙ ε y) (fun y ↦ ρₙ₁ ε y • uₙ₁ ε y) x) ∧
      (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
        IsFirstOrderAsymptoticLimit 2 1 φ ρeq ρ₀ₙ ρ₂ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁ x) ∧
      ¬ IsWellPrepared (WithLp.toLp 2 '' Set.Icc a b)
        ρeq ρₙ₁ uₙ₁ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ₁ u₁ₙ₁ ∧
      ¬ (∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ρ₀ₙ₁ x = ρeq x) := by
  have hill : IsIllPrepared (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ _ ↦ (2 : ℝ)) (fun _ _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    have : IsFiniteMeasure
        (volume.restrict (Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    refine ⟨fun _ _ ↦ by ring, fun _ _ ↦ by simp, memLp_const (2 : ℝ), ?_⟩
    have hdiv0 : (fun _ : Fin 1 → ℝ ↦ divergence (fun _ : EuclideanSpace ℝ (Fin 1) ↦
        (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))) (WithLp.toLp 2 ‹_›)) = fun _ ↦ 0 := by
      ext x
      simp
    rw [hdiv0]
    exact memLp_const (0 : ℝ)
  have hg0 : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) x = 0 := fun c x ↦ by
    simp [gradient]
  have hmflux0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      momentumFluxDivergence (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x = 0 := by
    intro x
    ext i
    have h0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext j; simp
    simp [momentumFluxDivergence_apply, h0]
  have hnot_eq : ¬ (∀ x ∈ WithLp.toLp 2 '' Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1),
      (2 : ℝ) = 1) := by
    intro h
    have h0 := h (WithLp.toLp 2 (fun _ ↦ 0))
      ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
    norm_num at h0
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1,
    fun _ _ ↦ 2, fun _ _ ↦ 2, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ ↦ 2, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ zero_lt_one, ?_, hill, hill, ?_, ?_, ?_, hnot_eq⟩
  · intro x _
    exact ⟨zero_lt_one, by simp [isHydrostaticBalance_iff],
      by simp [isLinearHydrostaticBalance_iff]⟩
  · intro ε _ x _
    rw [isFirstOrderTimeSemiDiscrete_iff]
    refine ⟨by simp, ?_⟩
    simp [hmflux0, hg0]
  · intro x _
    have hdiv0 : divergence (fun _ : EuclideanSpace ℝ (Fin 1) ↦
        (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))) x = 0 := by
      simp
    have htdiv0 : tensorDivergence (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ))
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) x = 0 := by
      ext i
      simp [tensorDivergence_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [isentropicPressure_def, hg0, smul_zero, sub_zero, add_zero]
    · simp only [sub_self, zero_div, zero_add, hdiv0]
    · simp [htdiv0, hg0]
  · intro hwp
    exact hnot_eq hwp.2.2.1

end AsymptoticConsistency

end

end Papers.arxiv_2604_11573
