module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial-Rational Parameter Schedule and Exact Lyapunov Weight Identities

This module formalizes under standard Lean axioms the explicit polynomial and rational parameter
schedule of `arXiv:2609.02479` (Remark 4.1) together with its $C^1$ regularity on $[t_0, +\infty)$
and exact closed-form derivative and Lyapunov weight identities on the open positivity domain
$\{t \in \mathbb{R} \mid t > 0,\; (1 - k_\psi) - \theta_0 (k_\phi - k_\psi) / t > 0\}$.

## Main declarations

- `Papers.«arxiv-2609.02479».remarkExponentQ`, `Papers.«arxiv-2609.02479».remarkPhi`,
  `Papers.«arxiv-2609.02479».remarkPsi`, `Papers.«arxiv-2609.02479».remarkM`,
  `Papers.«arxiv-2609.02479».remarkA`, `Papers.«arxiv-2609.02479».remarkGamma`,
  `Papers.«arxiv-2609.02479».remarkLam`, `Papers.«arxiv-2609.02479».remarkTheta`,
  `Papers.«arxiv-2609.02479».remarkDelta`, `Papers.«arxiv-2609.02479».remarkC`,
  `Papers.«arxiv-2609.02479».IsAdmissibleRemarkParams`
- `Papers.«arxiv-2609.02479».remarkDomain`, `Papers.«arxiv-2609.02479».isOpen_remarkDomain`,
  `Papers.«arxiv-2609.02479».Ici_subset_remarkDomain`,
  `Papers.«arxiv-2609.02479».contDiffOn_remarkLam`,
  `Papers.«arxiv-2609.02479».contDiffOn_remarkTheta`,
  `Papers.«arxiv-2609.02479».contDiffOn_remarkDelta`,
  `Papers.«arxiv-2609.02479».contDiffOn_remarkC`
- Exact closed-form derivative and weight identities (`remark_auxAlpha_eq`,
  `mul_remark_auxAlpha_eq`, `remark_shdsWeightV_eq`, `remark_conditionC1_pointwise`,
  `remark_auxBeta_eq`, `deriv_remark_auxBeta`, `remark_auxB_eq`,
  `remark_shdsAuxH_cancellation`, `remark_shdsAuxQ1_eq`, `remark_shdsAuxQ2_eq`,
  `hasDerivAt_remarkC`, `remark_deriv_remarkC_le_zero`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Remark 4.1 (`\label{sec:Analysis of Parameter Conditions}`, lines 938–951):
  `remarkExponentQ`, `remarkPhi`, `remarkPsi`, `remarkM`, `remarkA`, `remarkGamma`, `remarkLam`,
  `remarkTheta`, `remarkDelta`, `remarkC`, `IsAdmissibleRemarkParams`, and the closed-form
  identities verifying `(C1)`, `(C3)`, and the leading asymptotics of $\mathcal{W}_v(t)$ and
  $\mathcal{W}_T(t)$.

## Formalization notes

See `Papers/arxiv_2609_02479/Parameters.lean` and `README.md#formalization-notes` for the
initial-time threshold $t_0 \ge T_0$ required for positivity of $\mathcal{W}_T(t)$ in `(C2)`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Parameter configuration definitions and admissibility predicate -/

section RemarkDefinitions

/-- Exponent $q = a + 1 + c_0 / a$ in the decaying regularizer $\delta(t) = \delta_0 / t^q$. -/
noncomputable def remarkExponentQ (a c₀ : ℝ) : ℝ := a + 1 + c₀ / a

/-- Definitional unfolding of `remarkExponentQ`. -/
theorem remarkExponentQ_def (a c₀ : ℝ) : remarkExponentQ a c₀ = a + 1 + c₀ / a := rfl

/-- Evaluation formula for `remarkExponentQ`. -/
@[simp, grind =] theorem remarkExponentQ_apply (a c₀ : ℝ) :
    remarkExponentQ a c₀ = a + 1 + c₀ / a := rfl

/-- Constant first inertial parameter $\phi(t) \equiv k_\phi$. -/
def remarkPhi (kφ : ℝ) (_ : ℝ) : ℝ := kφ

/-- Definitional unfolding of `remarkPhi`. -/
theorem remarkPhi_def (kφ : ℝ) : remarkPhi kφ = fun _ ↦ kφ := rfl

/-- Pointwise evaluation formula for `remarkPhi`. -/
@[simp, grind =] theorem remarkPhi_apply (kφ t : ℝ) : remarkPhi kφ t = kφ := rfl

/-- Constant second inertial parameter $\psi(t) \equiv k_\psi$. -/
def remarkPsi (kψ : ℝ) (_ : ℝ) : ℝ := kψ

/-- Definitional unfolding of `remarkPsi`. -/
theorem remarkPsi_def (kψ : ℝ) : remarkPsi kψ = fun _ ↦ kψ := rfl

/-- Pointwise evaluation formula for `remarkPsi`. -/
@[simp, grind =] theorem remarkPsi_apply (kψ t : ℝ) : remarkPsi kψ t = kψ := rfl

/-- Linear inertial time-scaling function $m(t) = t$. -/
def remarkM (t : ℝ) : ℝ := t

/-- Definitional unfolding of `remarkM`. -/
theorem remarkM_def : remarkM = fun t ↦ t := rfl

/-- Pointwise evaluation formula for `remarkM`. -/
@[simp, grind =] theorem remarkM_apply (t : ℝ) : remarkM t = t := rfl

/-- Constant Lyapunov weight $a(t) \equiv a$. -/
def remarkA (a : ℝ) (_ : ℝ) : ℝ := a

/-- Definitional unfolding of `remarkA`. -/
theorem remarkA_def (a : ℝ) : remarkA a = fun _ ↦ a := rfl

/-- Pointwise evaluation formula for `remarkA`. -/
@[simp, grind =] theorem remarkA_apply (a t : ℝ) : remarkA a t = a := rfl

/-- Constant forward-backward step size $\gamma(t) \equiv \gamma_0$. -/
def remarkGamma (γ₀ : ℝ) (_ : ℝ) : ℝ := γ₀

/-- Definitional unfolding of `remarkGamma`. -/
theorem remarkGamma_def (γ₀ : ℝ) : remarkGamma γ₀ = fun _ ↦ γ₀ := rfl

/-- Pointwise evaluation formula for `remarkGamma`. -/
@[simp, grind =] theorem remarkGamma_apply (γ₀ t : ℝ) : remarkGamma γ₀ t = γ₀ := rfl

/-- Quadratic scaling function $\lambda(t) = \lambda_0 t^2$. -/
def remarkLam (lam₀ : ℝ) (t : ℝ) : ℝ := lam₀ * t ^ 2

/-- Definitional unfolding of `remarkLam`. -/
theorem remarkLam_def (lam₀ : ℝ) : remarkLam lam₀ = fun t ↦ lam₀ * t ^ 2 := rfl

/-- Pointwise evaluation formula for `remarkLam`. -/
@[simp, grind =] theorem remarkLam_apply (lam₀ t : ℝ) : remarkLam lam₀ t = lam₀ * t ^ 2 := rfl

/-- Reciprocal mixing parameter $\theta(t) = \theta_0 / t$. -/
noncomputable def remarkTheta (θ₀ : ℝ) (t : ℝ) : ℝ := θ₀ / t

/-- Definitional unfolding of `remarkTheta`. -/
theorem remarkTheta_def (θ₀ : ℝ) : remarkTheta θ₀ = fun t ↦ θ₀ / t := rfl

/-- Pointwise evaluation formula for `remarkTheta`. -/
@[simp, grind =] theorem remarkTheta_apply (θ₀ t : ℝ) : remarkTheta θ₀ t = θ₀ / t := rfl

/-- Power-law Tikhonov/Halpern parameter $\delta(t) = \delta_0 / t^q$ with $q = a + 1 + c_0 / a$.
-/
noncomputable def remarkDelta (a c₀ δ₀ : ℝ) (t : ℝ) : ℝ :=
  δ₀ / t ^ remarkExponentQ a c₀

/-- Definitional unfolding of `remarkDelta`. -/
theorem remarkDelta_def (a c₀ δ₀ : ℝ) :
    remarkDelta a c₀ δ₀ = fun t ↦ δ₀ / t ^ remarkExponentQ a c₀ := rfl

/-- Pointwise evaluation formula for `remarkDelta`. -/
@[simp, grind =] theorem remarkDelta_apply (a c₀ δ₀ t : ℝ) :
    remarkDelta a c₀ δ₀ t = δ₀ / t ^ remarkExponentQ a c₀ := rfl

/-- Time-varying Lyapunov coefficient
$c(t) = a \frac{\delta_0 / t^{q - 1} + \theta_0 (k_\phi - k_\psi) / t}
{(1 - k_\psi) - \theta_0 (k_\phi - k_\psi) / t} + c_0$. -/
noncomputable def remarkC (kφ kψ a c₀ θ₀ δ₀ : ℝ) (t : ℝ) : ℝ :=
  a * ((δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) /
    ((1 - kψ) - θ₀ * (kφ - kψ) / t)) + c₀

/-- Definitional unfolding of `remarkC`. -/
theorem remarkC_def (kφ kψ a c₀ θ₀ δ₀ : ℝ) :
    remarkC kφ kψ a c₀ θ₀ δ₀ = fun t ↦
      a * ((δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t)) + c₀ := rfl

/-- Pointwise evaluation formula for `remarkC`. -/
@[simp, grind =] theorem remarkC_apply (kφ kψ a c₀ θ₀ δ₀ t : ℝ) :
    remarkC kφ kψ a c₀ θ₀ δ₀ t =
      a * ((δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t)) + c₀ := rfl

/-- Admissibility conditions on the scalar parameter tuple
$(\rho, \nu, k_\phi, k_\psi, a, c_0, \gamma_0, \lambda_0, \theta_0, \delta_0)$:
$\nu > 0$, $0 \le k_\psi \le k_\phi < 1$, $a > 1$, $c_0 > 0$,
$\gamma_0 \in (\max(0, -2\rho), 2\nu)$, $\lambda_0 > 0$, $\delta_0 > 0$, and
$0 < \theta_0 < \frac{2 c_0 (1 - k_\psi)(a^2 + c_0)\Omega(\rho, \nu, \gamma_0)}{a^3}$. -/
def IsAdmissibleRemarkParams (ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ : ℝ) : Prop :=
  0 < ν ∧ 0 ≤ kψ ∧ kψ ≤ kφ ∧ kφ < 1 ∧ 1 < a ∧ 0 < c₀ ∧
    γ₀ ∈ Ioo (max 0 (-2 * ρ)) (2 * ν) ∧ 0 < lam₀ ∧ 0 < δ₀ ∧ 0 < θ₀ ∧
    θ₀ < 2 * c₀ * (1 - kψ) * (a ^ 2 + c₀) * omegaConst ρ ν γ₀ / a ^ 3

/-- Definitional unfolding of `IsAdmissibleRemarkParams`. -/
theorem isAdmissibleRemarkParams_def (ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ : ℝ) :
    IsAdmissibleRemarkParams ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ =
      (0 < ν ∧ 0 ≤ kψ ∧ kψ ≤ kφ ∧ kφ < 1 ∧ 1 < a ∧ 0 < c₀ ∧
        γ₀ ∈ Ioo (max 0 (-2 * ρ)) (2 * ν) ∧ 0 < lam₀ ∧ 0 < δ₀ ∧ 0 < θ₀ ∧
        θ₀ < 2 * c₀ * (1 - kψ) * (a ^ 2 + c₀) * omegaConst ρ ν γ₀ / a ^ 3) := rfl

/-- Equivalence characterization of `IsAdmissibleRemarkParams`. -/
@[simp, grind =] theorem isAdmissibleRemarkParams_iff
    {ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ : ℝ} :
    IsAdmissibleRemarkParams ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ ↔
      0 < ν ∧ 0 ≤ kψ ∧ kψ ≤ kφ ∧ kφ < 1 ∧ 1 < a ∧ 0 < c₀ ∧
        γ₀ ∈ Ioo (max 0 (-2 * ρ)) (2 * ν) ∧ 0 < lam₀ ∧ 0 < δ₀ ∧ 0 < θ₀ ∧
        θ₀ < 2 * c₀ * (1 - kψ) * (a ^ 2 + c₀) * omegaConst ρ ν γ₀ / a ^ 3 := Iff.rfl

/-- When $a > 1$ and $c_0 > 0$, the decay exponent $q = a + 1 + c_0 / a$ satisfies $q > 2$. -/
theorem remarkExponentQ_gt_two {a c₀ : ℝ} (ha : 1 < a) (hc₀ : 0 < c₀) :
    2 < remarkExponentQ a c₀ := by
  rw [remarkExponentQ_apply]
  have : 0 < c₀ / a := div_pos hc₀ (by linarith)
  linarith

end RemarkDefinitions

/-! ### 2. Positivity domain, $C^1$ regularity, and closed-form weight identities -/

section RemarkIdentities

/-- Open positivity domain $\{t \in \mathbb{R} \mid t > 0,\; (1 - k_\psi) -
\theta_0(k_\phi - k_\psi)/t > 0\}$ for the parameter schedule. -/
def remarkDomain (kφ kψ θ₀ : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t}

/-- Openness of `remarkDomain kφ kψ θ₀`. -/
theorem isOpen_remarkDomain (kφ kψ θ₀ : ℝ) : IsOpen (remarkDomain kφ kψ θ₀) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - kψ) - θ₀ * (kφ - kψ) / t) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht)
  exact hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi

/-- Neighborhood membership of `remarkDomain kφ kψ θ₀` at any point $t > 0$ with positive
denominator. -/
theorem remarkDomain_mem_nhds {kφ kψ θ₀ t : ℝ} (ht : 0 < t)
    (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    remarkDomain kφ kψ θ₀ ∈ 𝓝 t :=
  (isOpen_remarkDomain kφ kψ θ₀).mem_nhds ⟨ht, hD⟩

/-- Monotonicity containment $[t_0, +\infty) \subseteq \mathrm{remarkDomain}$ when
$\theta_0(k_\phi - k_\psi) \ge 0$ and the denominator is positive at $t_0 > 0$. -/
theorem Ici_subset_remarkDomain {kφ kψ θ₀ t₀ : ℝ} (ht₀ : 0 < t₀)
    (hD₀ : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t₀) (hθΔ : 0 ≤ θ₀ * (kφ - kψ)) :
    Ici t₀ ⊆ remarkDomain kφ kψ θ₀ := fun t ht ↦ by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hdiv : θ₀ * (kφ - kψ) / t ≤ θ₀ * (kφ - kψ) / t₀ :=
    div_le_div_of_nonneg_left hθΔ ht₀ ht
  exact ⟨ht_pos, by linarith⟩

/-- $C^1$ regularity of `remarkLam lam₀` on any set $s \subseteq \mathbb{R}$. -/
theorem contDiffOn_remarkLam (lam₀ : ℝ) (s : Set ℝ) :
    ContDiffOn ℝ 1 (remarkLam lam₀) s := by
  rw [remarkLam_def]
  exact contDiffOn_const.mul (contDiffOn_id.pow 2)

/-- $C^1$ regularity of `remarkTheta θ₀` on $[t_0, +\infty)$ for $t_0 > 0$. -/
theorem contDiffOn_remarkTheta {θ₀ t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContDiffOn ℝ 1 (remarkTheta θ₀) (Ici t₀) :=
  contDiffOn_const.div contDiffOn_id fun _ ht ↦ (lt_of_lt_of_le ht₀ ht).ne'

/-- $C^1$ regularity of `remarkDelta a c₀ δ₀` on $[t_0, +\infty)$ for $t_0 > 0$. -/
theorem contDiffOn_remarkDelta {a c₀ δ₀ t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContDiffOn ℝ 1 (remarkDelta a c₀ δ₀) (Ici t₀) := by
  have hpow : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ remarkExponentQ a c₀) (Ici t₀) :=
    fun t ht ↦ (Real.contDiffAt_rpow_const_of_ne (x := t) (n := 1)
      (lt_of_lt_of_le ht₀ ht).ne').contDiffWithinAt
  exact contDiffOn_const.div hpow fun t ht ↦
    (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) _).ne'

/-- $C^1$ regularity of `remarkC kφ kψ a c₀ θ₀ δ₀` on $[t_0, +\infty)$ when $t_0 > 0$,
$(1 - k_\psi) - \theta_0(k_\phi - k_\psi)/t_0 > 0$, and $\theta_0(k_\phi - k_\psi) \ge 0$. -/
theorem contDiffOn_remarkC {kφ kψ a c₀ θ₀ δ₀ t₀ : ℝ} (ht₀ : 0 < t₀)
    (hD₀ : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t₀) (hθΔ : 0 ≤ θ₀ * (kφ - kψ)) :
    ContDiffOn ℝ 1 (remarkC kφ kψ a c₀ θ₀ δ₀) (Ici t₀) := by
  have hsub := Ici_subset_remarkDomain ht₀ hD₀ hθΔ
  have hp1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ (remarkExponentQ a c₀ - 1)) (Ici t₀) :=
    fun t ht ↦ (Real.contDiffAt_rpow_const_of_ne (x := t) (n := 1)
      (lt_of_lt_of_le ht₀ ht).ne').contDiffWithinAt
  have hnum : ContDiffOn ℝ 1 (fun t : ℝ ↦
      δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) (Ici t₀) :=
    (contDiffOn_const.div hp1 fun t ht ↦
      (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) _).ne').add
      (contDiffOn_const.div contDiffOn_id fun t ht ↦ (lt_of_lt_of_le ht₀ ht).ne')
  have hden : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - kψ) - θ₀ * (kφ - kψ) / t) (Ici t₀) :=
    contDiffOn_const.sub
      (contDiffOn_const.div contDiffOn_id fun t ht ↦ (lt_of_lt_of_le ht₀ ht).ne')
  exact (contDiffOn_const.mul (hnum.div hden fun t ht ↦ (hsub ht).2.ne')).add contDiffOn_const

/-- Closed-form evaluation of $\Gamma(t) = k_\psi + \theta_0 (k_\phi - k_\psi) / t$. -/
theorem remark_auxGamma_apply (kφ kψ θ₀ t : ℝ) :
    auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ) t =
      kψ + θ₀ * (kφ - kψ) / t := by
  simp only [auxGamma_apply, remarkTheta_apply, remarkPhi_apply, remarkPsi_apply]
  ring

/-- Closed-form evaluation of $1 - \Gamma(t) = (1 - k_\psi) - \theta_0 (k_\phi - k_\psi) / t$. -/
theorem remark_one_sub_auxGamma (kφ kψ θ₀ t : ℝ) :
    1 - auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ) t =
      (1 - kψ) - θ₀ * (kφ - kψ) / t := by
  rw [remark_auxGamma_apply]; ring

/-- Derivative of `remarkTheta θ₀` at $t \ne 0$. -/
theorem hasDerivAt_remarkTheta {θ₀ t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (remarkTheta θ₀) (-θ₀ / t ^ 2) t := by
  simpa [remarkTheta_def, div_eq_mul_inv, neg_div] using
    (hasDerivAt_inv ht).const_mul θ₀

/-- Derivative of $\Gamma(t) = \mathrm{auxGamma}(\theta, \phi, \psi)(t)$ at $t \ne 0$. -/
theorem hasDerivAt_remark_auxGamma {kφ kψ θ₀ t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ))
      (-θ₀ * (kφ - kψ) / t ^ 2) t := by
  have heq : auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ) =
      fun s ↦ kψ + (θ₀ * (kφ - kψ)) * s⁻¹ := by
    funext s; rw [remark_auxGamma_apply, div_eq_mul_inv]
  rw [heq]
  simpa [neg_mul, div_eq_mul_inv] using
    ((hasDerivAt_inv ht).const_mul (θ₀ * (kφ - kψ))).const_add kψ

/-- Pointwise `deriv` formula for $\Gamma(t)$ at $t \ne 0$. -/
theorem deriv_remark_auxGamma {kφ kψ θ₀ t : ℝ} (ht : t ≠ 0) :
    deriv (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      -θ₀ * (kφ - kψ) / t ^ 2 :=
  (hasDerivAt_remark_auxGamma ht).deriv

/-- Derivative of `remarkDelta a c₀ δ₀` at $t > 0$. -/
theorem hasDerivAt_remarkDelta {a c₀ δ₀ t : ℝ} (ht : 0 < t) :
    HasDerivAt (remarkDelta a c₀ δ₀)
      (-remarkExponentQ a c₀ * δ₀ / t ^ (remarkExponentQ a c₀ + 1)) t := by
  set q := remarkExponentQ a c₀
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hne : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht q).ne'
  have hinv : HasDerivAt (fun s : ℝ ↦ δ₀ / s ^ q)
      (δ₀ * (-(q * t ^ (q - 1)) / (t ^ q) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using (hpow.fun_inv hne).const_mul δ₀
  refine hinv.congr_deriv ?_
  have hrpow_sub : t ^ (q - 1) = t ^ q / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hrpow_add : t ^ (q + 1) = t ^ q * t := by
    rw [Real.rpow_add ht, Real.rpow_one]
  rw [hrpow_sub, hrpow_add]
  field_simp [ht.ne', hne]

/-- Pointwise `deriv` formula for `remarkDelta a c₀ δ₀` at $t > 0$. -/
theorem deriv_remarkDelta {a c₀ δ₀ t : ℝ} (ht : 0 < t) :
    deriv (remarkDelta a c₀ δ₀) t =
      -remarkExponentQ a c₀ * δ₀ / t ^ (remarkExponentQ a c₀ + 1) :=
  (hasDerivAt_remarkDelta ht).deriv

/-- Logarithmic derivative identity $\dot{\delta}(t) / \delta(t) = -q / t$ for $t > 0$ and
$\delta_0 \ne 0$. -/
theorem deriv_remarkDelta_div {a c₀ δ₀ t : ℝ} (ht : 0 < t) (hδ₀ : δ₀ ≠ 0) :
    deriv (remarkDelta a c₀ δ₀) t / remarkDelta a c₀ δ₀ t = -remarkExponentQ a c₀ / t := by
  rw [deriv_remarkDelta ht, remarkDelta_apply]
  have hq : t ^ remarkExponentQ a c₀ ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hq1 : t ^ (remarkExponentQ a c₀ + 1) = t ^ remarkExponentQ a c₀ * t := by
    rw [Real.rpow_add ht, Real.rpow_one]
  rw [hq1]
  field_simp [ht.ne', hδ₀, hq]

/-- Closed-form identity for $\alpha(t)$ at $t > 0$ when $\delta_0 \ne 0$. -/
theorem remark_auxAlpha_eq {kφ kψ a c₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (hδ₀ : δ₀ ≠ 0) :
    auxAlpha (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      (δ₀ / t ^ remarkExponentQ a c₀ + θ₀ * (kφ - kψ) / t ^ 2) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t) + remarkExponentQ a c₀ / t := by
  rw [auxAlpha_apply, remark_one_sub_auxGamma, deriv_remark_auxGamma ht.ne',
    deriv_remarkDelta_div ht hδ₀, remarkDelta_apply]
  ring

/-- Exact scaling relation $t \alpha(t) = a + 1 + c(t) / a$ for $t > 0$, $a \ne 0$, and
$\delta_0 \ne 0$. -/
theorem mul_remark_auxAlpha_eq {kφ kψ a c₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (ha : a ≠ 0)
    (hδ₀ : δ₀ ≠ 0) :
    t * auxAlpha (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      a + 1 + remarkC kφ kψ a c₀ θ₀ δ₀ t / a := by
  rw [remark_auxAlpha_eq ht hδ₀, remarkC_apply, remarkExponentQ_apply]
  have hpow : t ^ (a + 1 + c₀ / a - 1) = t ^ (a + 1 + c₀ / a) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hne : t ^ (a + 1 + c₀ / a) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [hpow]
  field_simp [ht.ne', ha, hne]
  ring

/-- Closed-form velocity dissipation weight $\mathcal{W}_v(t) = (c(t) / a) t$. -/
theorem remark_shdsWeightV_eq {kφ kψ a c₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (ha : a ≠ 0)
    (hδ₀ : δ₀ ≠ 0) :
    shdsWeightV (auxAlpha (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (remarkA a) remarkM t =
      (remarkC kφ kψ a c₀ θ₀ δ₀ t / a) * t := by
  have hdm : deriv remarkM t = 1 := by
    rw [remarkM_def]
    exact (hasDerivAt_id t).deriv
  rw [shdsWeightV_apply, remarkA_apply, remarkM_apply, hdm]
  have hα := mul_remark_auxAlpha_eq (kφ := kφ) (kψ := kψ) (c₀ := c₀) (θ₀ := θ₀) ht ha hδ₀
  have hsub : a + 1 - t * auxAlpha (remarkDelta a c₀ δ₀)
      (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      -(remarkC kφ kψ a c₀ θ₀ δ₀ t / a) := by linarith
  rw [hsub]
  ring

/-- Exact pointwise algebraic identity $m(t)\dot{a}(t) + a(t)(a(t) + \dot{m}(t) - m(t)\alpha(t)) +
c(t) = 0$ verifying `(C1)` with equality. -/
theorem remark_conditionC1_pointwise {kφ kψ a c₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (ha : a ≠ 0)
    (hδ₀ : δ₀ ≠ 0) :
    remarkM t * deriv (remarkA a) t +
      remarkA a t * (remarkA a t + deriv remarkM t - remarkM t *
        auxAlpha (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t) +
      remarkC kφ kψ a c₀ θ₀ δ₀ t = 0 := by
  have hda : deriv (remarkA a) t = 0 := by
    rw [remarkA_def]
    exact (hasDerivAt_const t a).deriv
  have hdm : deriv remarkM t = 1 := by
    rw [remarkM_def]
    exact (hasDerivAt_id t).deriv
  rw [remarkM_apply, remarkA_apply, hda, hdm]
  have hα := mul_remark_auxAlpha_eq (kφ := kφ) (kψ := kψ) (c₀ := c₀) (θ₀ := θ₀) ht ha hδ₀
  have h1 : a + 1 - t * auxAlpha (remarkDelta a c₀ δ₀)
      (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      -(remarkC kφ kψ a c₀ θ₀ δ₀ t / a) := by linarith
  calc t * 0 + a * (a + 1 - t * auxAlpha (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t) +
        remarkC kφ kψ a c₀ θ₀ δ₀ t
      = a * (-(remarkC kφ kψ a c₀ θ₀ δ₀ t / a)) + remarkC kφ kψ a c₀ θ₀ δ₀ t := by
          rw [h1, mul_zero, zero_add]
    _ = 0 := by field_simp [ha]; ring

/-- Closed-form identity $\beta(t) = \frac{\lambda_0 \theta_0 t}{(1 - k_\psi) -
\theta_0(k_\phi - k_\psi)/t}$ for $t \ne 0$. -/
theorem remark_auxBeta_eq {kφ kψ lam₀ θ₀ t : ℝ} (ht : t ≠ 0) :
    auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      lam₀ * θ₀ * t / ((1 - kψ) - θ₀ * (kφ - kψ) / t) := by
  rw [auxBeta_apply, remarkLam_apply, remarkTheta_apply, remark_one_sub_auxGamma]
  field_simp [ht]

/-- Derivative of $\beta(t)$ on `remarkDomain kφ kψ θ₀`. -/
theorem hasDerivAt_remark_auxBeta {kφ kψ lam₀ θ₀ t : ℝ} (ht : 0 < t)
    (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    HasDerivAt
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t) ^ 2) t := by
  set D : ℝ → ℝ := fun s ↦ (1 - kψ) - θ₀ * (kφ - kψ) / s
  have hD_deriv : HasDerivAt D (θ₀ * (kφ - kψ) / t ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ (θ₀ * (kφ - kψ)) * s⁻¹)
        ((θ₀ * (kφ - kψ)) * (-((t ^ 2)⁻¹))) t :=
      (hasDerivAt_inv ht.ne').const_mul (θ₀ * (kφ - kψ))
    have hsub : HasDerivAt (fun s : ℝ ↦ (1 - kψ) - (θ₀ * (kφ - kψ)) * s⁻¹)
        (θ₀ * (kφ - kψ) / t ^ 2) t :=
      ((hasDerivAt_const t (1 - kψ)).fun_sub hinv).congr_deriv (by ring)
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [D, div_eq_mul_inv])
  have hnum : HasDerivAt (fun s : ℝ ↦ lam₀ * θ₀ * s) (lam₀ * θ₀) t := by
    simpa using (hasDerivAt_id t).const_mul (lam₀ * θ₀)
  have hq : HasDerivAt (fun s : ℝ ↦ lam₀ * θ₀ * s / D s)
      ((lam₀ * θ₀ * D t - lam₀ * θ₀ * t * (θ₀ * (kφ - kψ) / t ^ 2)) / D t ^ 2) t :=
    hnum.fun_div hD_deriv hD.ne'
  have hev : (fun s : ℝ ↦ lam₀ * θ₀ * s / D s) =ᶠ[𝓝 t]
      auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) := by
    filter_upwards [remarkDomain_mem_nhds ht hD] with s hs
    exact (remark_auxBeta_eq hs.1.ne').symm
  refine (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp only [D]
  field_simp [ht.ne', hD.ne']
  ring

/-- Pointwise `deriv` formula for $\beta(t)$ on `remarkDomain kφ kψ θ₀`. -/
theorem deriv_remark_auxBeta {kφ kψ lam₀ θ₀ t : ℝ} (ht : 0 < t)
    (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    deriv (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ))) t =
      lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t) ^ 2 :=
  (hasDerivAt_remark_auxBeta ht hD).deriv

/-- Scaling relation $t \dot{\beta}(t) = \beta(t) \bigl(1 - \frac{\theta_0(k_\phi - k_\psi)/t}
{(1 - k_\psi) - \theta_0(k_\phi - k_\psi)/t}\bigr)$. -/
theorem mul_deriv_remark_auxBeta {kφ kψ lam₀ θ₀ t : ℝ} (ht : 0 < t)
    (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    t * deriv (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ))) t =
      auxBeta (remarkLam lam₀) (remarkTheta θ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t *
        (1 - (θ₀ * (kφ - kψ) / t) / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) := by
  rw [deriv_remark_auxBeta ht hD, remark_auxBeta_eq ht.ne']
  set D : ℝ := (1 - kψ) - θ₀ * (kφ - kψ) / t
  set Δ : ℝ := kφ - kψ
  have hD_ne : D ≠ 0 := hD.ne'
  have h1 : (1 - kψ) - 2 * θ₀ * Δ / t = D - θ₀ * Δ / t := by dsimp only [D]; ring
  rw [h1]
  field_simp [ht.ne', hD_ne]

/-- Closed-form identity $b(t) = \frac{\lambda_0 \theta_0 (1 + q)}{(1 - k_\psi) -
\theta_0(k_\phi - k_\psi)/t}$ for $t > 0$ and $\delta_0 \ne 0$. -/
theorem remark_auxB_eq {kφ kψ a c₀ lam₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (hδ₀ : δ₀ ≠ 0) :
    auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      lam₀ * θ₀ * (1 + remarkExponentQ a c₀) / ((1 - kψ) - θ₀ * (kφ - kψ) / t) := by
  have hev : (fun s : ℝ ↦ remarkLam lam₀ s * remarkTheta θ₀ s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ lam₀ * θ₀ * s := by
    filter_upwards [eventually_ne_nhds ht.ne'] with s hs
    simp only [remarkLam_apply, remarkTheta_apply]
    field_simp [hs]
  have hd_prod : deriv (fun s : ℝ ↦ remarkLam lam₀ s * remarkTheta θ₀ s) t = lam₀ * θ₀ := by
    rw [hev.deriv_eq]
    simp
  rw [auxB_apply, hd_prod, remarkLam_apply, remarkTheta_apply, deriv_remarkDelta_div ht hδ₀,
    remark_one_sub_auxGamma]
  field_simp [ht.ne']
  ring

/-- Exact proportionality $t b(t) = (1 + q) \beta(t)$ for $t > 0$ and $\delta_0 \ne 0$. -/
theorem mul_remark_auxB_eq {kφ kψ a c₀ lam₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (hδ₀ : δ₀ ≠ 0) :
    t * auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t =
      (1 + remarkExponentQ a c₀) *
        auxBeta (remarkLam lam₀) (remarkTheta θ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t := by
  rw [remark_auxB_eq ht hδ₀, remark_auxBeta_eq ht.ne']
  ring

/-- Cancellation identity for $a \beta(t) + t \mathcal{H}(t)$ under the Remark 4.1 schedule. -/
theorem remark_shdsAuxH_cancellation {kφ kψ a c₀ lam₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (ha : a ≠ 0)
    (hδ₀ : δ₀ ≠ 0) (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    let Γ := auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)
    let α := auxAlpha (remarkDelta a c₀ δ₀) Γ
    let β := auxBeta (remarkLam lam₀) (remarkTheta θ₀) Γ
    let b := auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀) Γ
    a * β t + t * shdsAuxH α β b t =
      (a - (δ₀ / t ^ (remarkExponentQ a c₀ - 1)) / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) * β t := by
  dsimp only
  set Γ := auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)
  set α := auxAlpha (remarkDelta a c₀ δ₀) Γ
  set β := auxBeta (remarkLam lam₀) (remarkTheta θ₀) Γ
  set b := auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀) Γ
  set q := remarkExponentQ a c₀
  set D := (1 - kψ) - θ₀ * (kφ - kψ) / t
  have h1 : t * b t = (1 + q) * β t := mul_remark_auxB_eq ht hδ₀
  have h2 : t * deriv β t = β t * (1 - (θ₀ * (kφ - kψ) / t) / D) :=
    mul_deriv_remark_auxBeta ht hD
  have h3 : t * α t = ((δ₀ / t ^ (q - 1) + θ₀ * (kφ - kψ) / t) / D) + q := by
    rw [mul_remark_auxAlpha_eq ht ha hδ₀, remarkC_apply, remarkExponentQ_apply]
    change a + 1 + (a * ((δ₀ / t ^ (q - 1) + θ₀ * (kφ - kψ) / t) / D) + c₀) / a =
      (δ₀ / t ^ (q - 1) + θ₀ * (kφ - kψ) / t) / D + (a + 1 + c₀ / a)
    field_simp [ha]
    ring
  rw [shdsAuxH_apply]
  calc a * β t + t * (b t - deriv β t - α t * β t)
      = a * β t + (t * b t - t * deriv β t - (t * α t) * β t) := by ring
    _ = (a + (1 + q) - (1 - (θ₀ * (kφ - kψ) / t) / D) -
          ((δ₀ / t ^ (q - 1) + θ₀ * (kφ - kψ) / t) / D + q)) * β t := by
          rw [h1, h2, h3]; ring
    _ = (a - (δ₀ / t ^ (q - 1)) / D) * β t := by
          field_simp [hD.ne']; ring

/-- Closed-form identity for $\mathcal{Q}_1(t)$ under the Remark 4.1 schedule. -/
theorem remark_shdsAuxQ1_eq {kφ kψ a c₀ lam₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (ha : a ≠ 0)
    (hδ₀ : δ₀ ≠ 0) (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    let Γ := auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)
    let α := auxAlpha (remarkDelta a c₀ δ₀) Γ
    let β := auxBeta (remarkLam lam₀) (remarkTheta θ₀) Γ
    let b := auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀) Γ
    shdsAuxQ1 α β b (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t =
      (a ^ 2 + c₀ + a * (θ₀ * (kφ - kψ) / t) / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) * β t := by
  dsimp only
  rw [shdsAuxQ1_apply, remarkA_apply, remarkM_apply,
    remark_shdsAuxH_cancellation ht ha hδ₀ hD, remarkC_apply]
  field_simp [hD.ne']
  ring

/-- Closed-form identity for $\mathcal{Q}_2(t)$ under the Remark 4.1 schedule. -/
theorem remark_shdsAuxQ2_eq {kφ kψ a c₀ lam₀ θ₀ δ₀ t : ℝ} (ht : 0 < t) (ha : a ≠ 0)
    (hδ₀ : δ₀ ≠ 0) (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    let Γ := auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)
    let α := auxAlpha (remarkDelta a c₀ δ₀) Γ
    let β := auxBeta (remarkLam lam₀) (remarkTheta θ₀) Γ
    let b := auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀) Γ
    shdsAuxQ2 α β b (remarkA a) remarkM t =
      t * (a - (δ₀ / t ^ (remarkExponentQ a c₀ - 1)) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t)) *
        β t := by
  dsimp only
  rw [shdsAuxQ2_apply, remarkA_apply, remarkM_apply, remark_shdsAuxH_cancellation ht ha hδ₀ hD]
  ring

/-- Derivative of `remarkC kφ kψ a c₀ θ₀ δ₀` on `remarkDomain kφ kψ θ₀`. -/
theorem hasDerivAt_remarkC {kφ kψ a c₀ θ₀ δ₀ t : ℝ} (ht : 0 < t)
    (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    let q := remarkExponentQ a c₀
    let N := δ₀ / t ^ (q - 1) + θ₀ * (kφ - kψ) / t
    let N' := -((q - 1) * δ₀ / t ^ q + θ₀ * (kφ - kψ) / t ^ 2)
    let D := (1 - kψ) - θ₀ * (kφ - kψ) / t
    let D' := θ₀ * (kφ - kψ) / t ^ 2
    HasDerivAt (remarkC kφ kψ a c₀ θ₀ δ₀) (a * ((N' * D - N * D') / D ^ 2)) t := by
  dsimp only
  set q := remarkExponentQ a c₀
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (q - 1)) ((q - 1) * t ^ (q - 2)) t := by
    simpa only [show q - 1 - 1 = q - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne')
  have hpow_ne : t ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht (q - 1)).ne'
  have hδ_term : HasDerivAt (fun s : ℝ ↦ δ₀ / s ^ (q - 1))
      (-((q - 1) * δ₀ / t ^ q)) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ δ₀ / s ^ (q - 1))
        (δ₀ * (-((q - 1) * t ^ (q - 2)) / (t ^ (q - 1)) ^ 2)) t := by
      simpa only [div_eq_mul_inv] using (hpow.fun_inv hpow_ne).const_mul δ₀
    refine hinv.congr_deriv ?_
    have h1 : t ^ (q - 2) = t ^ (q - 1) / t := by
      rw [show q - 2 = (q - 1) - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
    have h2 : t ^ q = t ^ (q - 1) * t := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add ht, Real.rpow_one]
    rw [h1, h2]
    field_simp [ht.ne', hpow_ne]
  have hθ_term : HasDerivAt (fun s : ℝ ↦ (θ₀ * (kφ - kψ)) / s)
      (-(θ₀ * (kφ - kψ) / t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul (θ₀ * (kφ - kψ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [div_eq_mul_inv])).congr_deriv (by ring)
  have hN : HasDerivAt (fun s : ℝ ↦ δ₀ / s ^ (q - 1) + θ₀ * (kφ - kψ) / s)
      (-((q - 1) * δ₀ / t ^ q + θ₀ * (kφ - kψ) / t ^ 2)) t :=
    (hδ_term.fun_add hθ_term).congr_deriv (by ring)
  have hD_deriv : HasDerivAt (fun s : ℝ ↦ (1 - kψ) - θ₀ * (kφ - kψ) / s)
      (θ₀ * (kφ - kψ) / t ^ 2) t :=
    ((hasDerivAt_const t (1 - kψ)).fun_sub hθ_term).congr_deriv (by ring)
  have htot := ((hN.fun_div hD_deriv hD.ne').const_mul a).add_const c₀
  simpa [remarkC_def, q] using htot

/-- Nonpositivity $\dot{c}(t) \le 0$ on `remarkDomain kφ kψ θ₀`, verifying `(C3)`. -/
theorem remark_deriv_remarkC_le_zero {kφ kψ a c₀ θ₀ δ₀ t : ℝ} (ht : 0 < t)
    (ha : 1 < a) (hc₀ : 0 < c₀) (hδ₀ : 0 ≤ δ₀) (hθ₀ : 0 ≤ θ₀) (hk : kψ ≤ kφ)
    (hD : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t) :
    deriv (remarkC kφ kψ a c₀ θ₀ δ₀) t ≤ 0 := by
  rw [(hasDerivAt_remarkC ht hD).deriv]
  have hq : 1 < remarkExponentQ a c₀ := lt_trans one_lt_two (remarkExponentQ_gt_two ha hc₀)
  have hΔ : 0 ≤ kφ - kψ := sub_nonneg.mpr hk
  have hN : 0 ≤ δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t := by
    have hp := Real.rpow_pos_of_pos ht (remarkExponentQ a c₀ - 1)
    positivity
  have hN' : -((remarkExponentQ a c₀ - 1) * δ₀ / t ^ remarkExponentQ a c₀ +
      θ₀ * (kφ - kψ) / t ^ 2) ≤ 0 := by
    have hq1 : 0 < remarkExponentQ a c₀ - 1 := sub_pos.mpr hq
    have hp := Real.rpow_pos_of_pos ht (remarkExponentQ a c₀)
    have hpos : 0 ≤ (remarkExponentQ a c₀ - 1) * δ₀ / t ^ remarkExponentQ a c₀ +
        θ₀ * (kφ - kψ) / t ^ 2 := by positivity
    linarith
  have hD' : 0 ≤ θ₀ * (kφ - kψ) / t ^ 2 := by positivity
  have hnum : -((remarkExponentQ a c₀ - 1) * δ₀ / t ^ remarkExponentQ a c₀ +
      θ₀ * (kφ - kψ) / t ^ 2) * ((1 - kψ) - θ₀ * (kφ - kψ) / t) -
      (δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) *
        (θ₀ * (kφ - kψ) / t ^ 2) ≤ 0 := by
    have h1 : -((remarkExponentQ a c₀ - 1) * δ₀ / t ^ remarkExponentQ a c₀ +
        θ₀ * (kφ - kψ) / t ^ 2) * ((1 - kψ) - θ₀ * (kφ - kψ) / t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hN' hD.le
    have h2 : 0 ≤ (δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) *
        (θ₀ * (kφ - kψ) / t ^ 2) := mul_nonneg hN hD'
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _))

end RemarkIdentities

end Papers.arxiv_2609_02479
