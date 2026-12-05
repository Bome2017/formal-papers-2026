module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_08798.LyapunovCertificates
public import Papers.arxiv_2606_08798.Model

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# State-Feedback Control Strategies for Logistic Gene Regulatory Networks

Formalization of Sections 3.0–3.2 of Ismail Belgacem, *"State-Feedback Control of Logistic-Based
Gene
Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization, and Delay-Uniform
Stability"* (`arXiv:2606.08798`), covering:

1. **Feedforward-plus-proportional control, closed-loop Jacobians, and global well-posedness**:
   steady-state feedforward cancellation, linear proportional restoring control, closed-loop vector
   field, global Lipschitz continuity and existence/uniqueness of global ODE trajectories, open-loop
   and closed-loop Jacobians, and bridges to the two-gene activator-repressor benchmark and
   `LogisticGRN.signStructMatrix`.
2. **Local exponential stability via Gershgorin gain bounds**: exact equilibrium at any setpoint
   `xd`, Fréchet linearization at `xd`, Hurwitz stability under the Gershgorin gain condition,
   nonlinear Poincaré–Lyapunov local exponential decay, and the two-gene specialization without
   self-regulation.
3. **Global exponential stability, global settling time, and time-varying reference tracking**:
   explicit global decay rate `LogisticGRN.globalRate`, pointwise and trajectorywise quadratic
   Lyapunov dissipation/decay of `structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4)`, equilibrium
   uniqueness, global nonlinear exponential convergence of the two-gene closed loop, global relative
   settling-time bound, and global input-to-state tracking bounds for bounded-velocity time-varying
   references.

The `n`-gene Metzler comparison principle, the logistic structural
advantage over Hill models, and the Section 4 state-feedback and
parametric robustness remarks are formalized
in the companion module `Papers.arxiv_2606_08798.LogisticAdvantage`.

## Main declarations

- **Feedforward-plus-proportional control, closed-loop Jacobians, and global flows**:
  `LogisticGRN.feedforward`, `LogisticGRN.feedforward_def`, `LogisticGRN.feedforward_apply`,
  `LogisticGRN.stateFeedbackControl`, `LogisticGRN.stateFeedbackControl_def`,
  `LogisticGRN.stateFeedbackControl_apply`, `LogisticGRN.stateFeedbackControl_self`,
  `LogisticGRN.closedLoopField`, `LogisticGRN.closedLoopField_def`,
  `LogisticGRN.closedLoopField_apply`, `LogisticGRN.closedLoopField_eq`,
  `LogisticGRN.regulatoryJacobian`, `LogisticGRN.regulatoryJacobian_def`,
  `LogisticGRN.regulatoryJacobian_apply`, `LogisticGRN.regulatoryJacobian_diag_eq_zero`,
  `LogisticGRN.closedLoopJacobian`, `LogisticGRN.closedLoopJacobian_def`,
  `LogisticGRN.closedLoopJacobian_apply`, `LogisticGRN.twoGeneClosedLoopField`,
  `LogisticGRN.twoGeneClosedLoopField_eq_closedLoopField`,
  `LogisticGRN.twoGeneClosedLoopJacobian`,
  `LogisticGRN.twoGeneClosedLoopJacobian_eq_closedLoopJacobian`,
  `LogisticGRN.twoGeneClosedLoopJacobian_eq_signStructMatrix`,
  `LogisticGRN.lipschitzWith_closedLoopField`,
  `LogisticGRN.existsUnique_closedLoopField_globalSol`,
  `LogisticGRN.lipschitzWith_twoGeneClosedLoopField`,
  `LogisticGRN.existsUnique_twoGeneClosedLoopField_globalSol`.
- **Local exponential stability and Gershgorin gain bounds**:
  `LogisticGRN.closedLoopField_at_setpoint`, `LogisticGRN.twoGeneClosedLoopField_at_setpoint`,
  `LogisticGRN.hasFDerivAt_closedLoopField`, `LogisticGRN.hasFDerivAt_twoGeneClosedLoopField`,
  `LogisticGRN.closedLoopJacobian_isHurwitzStable_of_gershgorin`,
  `LogisticGRN.closedLoopField_localExpDecay_of_gershgorin`,
  `LogisticGRN.closedLoopJacobian_finTwo_isHurwitzStable_of_noSelfReg`,
  `LogisticGRN.twoGeneClosedLoopJacobian_isHurwitzStable_of_gershgorin`,
  `LogisticGRN.exists_gains_twoGene_gershgorin`.
- **Global exponential stability, settling time, and reference tracking**:
  `LogisticGRN.globalRate`, `LogisticGRN.globalRate_def`, `LogisticGRN.globalRate_pos`,
  `LogisticGRN.globalRate_le_min`, `LogisticGRN.globalRate_mono`,
  `LogisticGRN.twoGeneClosedLoopField_lyapunov_dissipation`,
  `LogisticGRN.twoGeneClosedLoopField_eq_zero_iff`,
  `LogisticGRN.twoGeneClosedLoopField_structLyapFun_decay`,
  `LogisticGRN.twoGeneClosedLoopField_globalExpStability`,
  `LogisticGRN.twoGeneClosedLoopField_norm_le_of_ge_settlingBound`,
  `LogisticGRN.twoGeneClosedLoopField_settlingTime_le`,
  `LogisticGRN.twoGeneClosedLoopField_perturbed_norm_le`,
  `LogisticGRN.twoGeneClosedLoopField_perturbed_limsup_le`,
  `LogisticGRN.twoGeneClosedLoopField_tracking_norm_le`,
  `LogisticGRN.twoGeneClosedLoopField_tracking_limsup_le`,
  `LogisticGRN.twoGeneClosedLoopField_tracking_zero_vel`.

## Source correspondence

- `Paper_StateFeedback_arxiv.tex` (`arXiv:2606.08798`):
  - Section 3:
    `LogisticGRN.feedforward`, `LogisticGRN.stateFeedbackControl`, `LogisticGRN.closedLoopField`,
    `LogisticGRN.closedLoopField_eq`, `LogisticGRN.regulatoryJacobian`,
    `LogisticGRN.closedLoopJacobian`, `LogisticGRN.twoGeneClosedLoopField`,
    `LogisticGRN.twoGeneClosedLoopField_eq_closedLoopField`,
    `LogisticGRN.twoGeneClosedLoopJacobian`,
    `LogisticGRN.twoGeneClosedLoopJacobian_eq_closedLoopJacobian`,
    `LogisticGRN.twoGeneClosedLoopJacobian_eq_signStructMatrix`,
    `LogisticGRN.existsUnique_closedLoopField_globalSol`,
    `LogisticGRN.existsUnique_twoGeneClosedLoopField_globalSol`.
  - Section 3.1:
    `LogisticGRN.closedLoopField_at_setpoint`, `LogisticGRN.hasFDerivAt_closedLoopField`,
    `LogisticGRN.hasFDerivAt_twoGeneClosedLoopField`,
    `LogisticGRN.closedLoopJacobian_isHurwitzStable_of_gershgorin`,
    `LogisticGRN.closedLoopField_localExpDecay_of_gershgorin`,
    `LogisticGRN.closedLoopJacobian_finTwo_isHurwitzStable_of_noSelfReg`,
    `LogisticGRN.twoGeneClosedLoopJacobian_isHurwitzStable_of_gershgorin`,
    `LogisticGRN.exists_gains_twoGene_gershgorin`.
  - Section 3.2:
    `LogisticGRN.globalRate`, `LogisticGRN.globalRate_pos`, `LogisticGRN.globalRate_mono`,
    `LogisticGRN.twoGeneClosedLoopField_lyapunov_dissipation`,
    `LogisticGRN.twoGeneClosedLoopField_eq_zero_iff`,
    `LogisticGRN.twoGeneClosedLoopField_structLyapFun_decay`,
    `LogisticGRN.twoGeneClosedLoopField_globalExpStability`,
    `LogisticGRN.twoGeneClosedLoopField_norm_le_of_ge_settlingBound`,
    `LogisticGRN.twoGeneClosedLoopField_settlingTime_le`,
    `LogisticGRN.twoGeneClosedLoopField_perturbed_norm_le`,
    `LogisticGRN.twoGeneClosedLoopField_perturbed_limsup_le`,
    `LogisticGRN.twoGeneClosedLoopField_tracking_norm_le`,
    `LogisticGRN.twoGeneClosedLoopField_tracking_limsup_le`,
    `LogisticGRN.twoGeneClosedLoopField_tracking_zero_vel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Matrix Real Set
open scoped NNReal Topology

/-! ### 1. Feedforward-Plus-Proportional Control Law and Closed-Loop Jacobians -/

section ControlLaw

variable {ι : Type*}

/-- Steady-state feedforward vector $u_i^{\mathrm{ff}} = \gamma_i x_{d,i} - \kappa_i f_i(x_d)$
for additive Architecture B. -/
noncomputable def feedforward (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (xd : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ γ i * xd i - κ i * logisticProd A R θ lam i xd

/-- Unfolding identity for `LogisticGRN.feedforward`. -/
theorem feedforward_def (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (xd : EuclideanSpace ℝ ι) :
    feedforward A R κ γ θ lam xd =
      WithLp.toLp 2 fun i ↦ γ i * xd i - κ i * logisticProd A R θ lam i xd :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.feedforward`. -/
@[simp, grind =] theorem feedforward_apply (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (xd : EuclideanSpace ℝ ι) (i : ι) :
    feedforward A R κ γ θ lam xd i = γ i * xd i - κ i * logisticProd A R θ lam i xd := rfl

/-- Feedforward-plus-proportional state-feedback law
$u_i = \gamma_i x_{d,i} - \kappa_i f_i(x_d) - K_i (x_i - x_{d,i})$. -/
noncomputable def stateFeedbackControl (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ feedforward A R κ γ θ lam xd i - K i * (x i - xd i)

/-- Unfolding identity for `LogisticGRN.stateFeedbackControl`. -/
theorem stateFeedbackControl_def (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) :
    stateFeedbackControl A R κ γ θ lam K xd x =
      WithLp.toLp 2 fun i ↦ feedforward A R κ γ θ lam xd i - K i * (x i - xd i) :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.stateFeedbackControl`. -/
@[simp, grind =] theorem stateFeedbackControl_apply (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) (i : ι) :
    stateFeedbackControl A R κ γ θ lam K xd x i =
      γ i * xd i - κ i * logisticProd A R θ lam i xd - K i * (x i - xd i) := rfl

/-- At `x = xd`, `LogisticGRN.stateFeedbackControl` reduces to `LogisticGRN.feedforward`. -/
@[simp, grind =] theorem stateFeedbackControl_self (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd : EuclideanSpace ℝ ι) :
    stateFeedbackControl A R κ γ θ lam K xd xd = feedforward A R κ γ θ lam xd := by
  ext i; simp

/-- Closed-loop Architecture B vector field obtained by substituting
`LogisticGRN.stateFeedbackControl` into `LogisticGRN.additiveOpenLoopField`. -/
noncomputable def closedLoopField (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  additiveOpenLoopField A R κ γ θ lam (stateFeedbackControl A R κ γ θ lam K xd x) x

/-- Unfolding identity for `LogisticGRN.closedLoopField`. -/
theorem closedLoopField_def (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) :
    closedLoopField A R κ γ θ lam K xd x =
      additiveOpenLoopField A R κ γ θ lam (stateFeedbackControl A R κ γ θ lam K xd x) x :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.closedLoopField`. -/
@[simp, grind =] theorem closedLoopField_apply (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) (i : ι) :
    closedLoopField A R κ γ θ lam K xd x i =
      κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i xd) -
        (γ i + K i) * (x i - xd i) := by
  rw [closedLoopField_def, additiveOpenLoopField_apply, stateFeedbackControl_apply]; ring

/-- Error-form representation of `LogisticGRN.closedLoopField`. -/
theorem closedLoopField_eq (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) :
    closedLoopField A R κ γ θ lam K xd x =
      WithLp.toLp 2 fun i ↦
        κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i xd) -
          (γ i + K i) * (x i - xd i) := by
  ext i
  exact closedLoopField_apply A R κ γ θ lam K xd x i

/-- Every setpoint `xd` is an exact equilibrium of `LogisticGRN.closedLoopField` for any feedback
gain vector `K`. -/
@[simp, grind =]
theorem closedLoopField_at_setpoint (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd : EuclideanSpace ℝ ι) :
    closedLoopField A R κ γ θ lam K xd xd = 0 := by
  ext i
  simp

/-- Open-loop regulatory Jacobian matrix $[J_f]_{ij} = \kappa_i (\partial f_i / \partial x_j)(x_d)$
at setpoint `xd`. -/
noncomputable def regulatoryJacobian [DecidableEq ι] (A R : ι → Finset ι) (κ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (xd : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ κ i * logisticProdPartial A R θ lam i j xd

/-- Unfolding identity for `LogisticGRN.regulatoryJacobian`. -/
theorem regulatoryJacobian_def [DecidableEq ι] (A R : ι → Finset ι) (κ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (xd : EuclideanSpace ℝ ι) :
    regulatoryJacobian A R κ θ lam xd =
      Matrix.of fun i j ↦ κ i * logisticProdPartial A R θ lam i j xd :=
  rfl

/-- Entrywise evaluation of `LogisticGRN.regulatoryJacobian`. -/
@[simp, grind =] theorem regulatoryJacobian_apply [DecidableEq ι] (A R : ι → Finset ι) (κ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (xd : EuclideanSpace ℝ ι) (i j : ι) :
    regulatoryJacobian A R κ θ lam xd i j = κ i * logisticProdPartial A R θ lam i j xd := rfl

/-- Diagonal entry of `LogisticGRN.regulatoryJacobian` vanishes whenever gene `i` has no
self-regulation (`i ∉ A i ∪ R i`). -/
theorem regulatoryJacobian_diag_eq_zero [DecidableEq ι] (A R : ι → Finset ι) (κ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (xd : EuclideanSpace ℝ ι) {i : ι} (hi : i ∉ A i ∪ R i) :
    regulatoryJacobian A R κ θ lam xd i i = 0 := by
  rw [regulatoryJacobian_apply, logisticProdPartial_eq_zero A R θ lam hi, mul_zero]

/-- Closed-loop Jacobian matrix $J_f - \Gamma - K$ at setpoint `xd`. -/
noncomputable def closedLoopJacobian [DecidableEq ι] (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  regulatoryJacobian A R κ θ lam xd - Matrix.diagonal γ - Matrix.diagonal K

/-- Unfolding identity for `LogisticGRN.closedLoopJacobian`. -/
theorem closedLoopJacobian_def [DecidableEq ι] (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd : EuclideanSpace ℝ ι) :
    closedLoopJacobian A R κ γ θ lam K xd =
      regulatoryJacobian A R κ θ lam xd - Matrix.diagonal γ - Matrix.diagonal K :=
  rfl

/-- Entrywise evaluation of `LogisticGRN.closedLoopJacobian`. -/
@[simp, grind =] theorem closedLoopJacobian_apply [DecidableEq ι] (A R : ι → Finset ι)
    (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd : EuclideanSpace ℝ ι) (i j : ι) :
    closedLoopJacobian A R κ γ θ lam K xd i j =
      regulatoryJacobian A R κ θ lam xd i j - if i = j then γ i + K i else 0 := by
  rw [closedLoopJacobian_def, Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Closed-loop two-gene activator-repressor benchmark under feedforward-plus-proportional
state-feedback on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoGeneClosedLoopField (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam
    !₂[γ₁ * xd 0 - κ₁ * logisticRep θ₂ lam (xd 1) - K₁ * (x 0 - xd 0),
       γ₂ * xd 1 - κ₂ * logisticAct θ₁ lam (xd 0) - K₂ * (x 1 - xd 1)] x

/-- Unfolding identity for `LogisticGRN.twoGeneClosedLoopField`. -/
theorem twoGeneClosedLoopField_def (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x =
      twoGeneOpenLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam
        !₂[γ₁ * xd 0 - κ₁ * logisticRep θ₂ lam (xd 1) - K₁ * (x 0 - xd 0),
           γ₂ * xd 1 - κ₂ * logisticAct θ₁ lam (xd 0) - K₂ * (x 1 - xd 1)] x :=
  rfl

/-- First coordinate of `LogisticGRN.twoGeneClosedLoopField`. -/
@[simp, grind =] theorem twoGeneClosedLoopField_apply_zero (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x 0 =
      κ₁ * (logisticRep θ₂ lam (x 1) - logisticRep θ₂ lam (xd 1)) -
        (γ₁ + K₁) * (x 0 - xd 0) := by
  rw [twoGeneClosedLoopField_def, twoGeneOpenLoopField_apply_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero]; ring

/-- Second coordinate of `LogisticGRN.twoGeneClosedLoopField`. -/
@[simp, grind =] theorem twoGeneClosedLoopField_apply_one (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x 1 =
      κ₂ * (logisticAct θ₁ lam (x 0) - logisticAct θ₁ lam (xd 0)) -
        (γ₂ + K₂) * (x 1 - xd 1) := by
  rw [twoGeneClosedLoopField_def, twoGeneOpenLoopField_apply_one]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Bridge identifying `LogisticGRN.twoGeneClosedLoopField` as an explicit instance of
`LogisticGRN.closedLoopField` on `Fin 2`. -/
theorem twoGeneClosedLoopField_eq_closedLoopField (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x =
      closedLoopField ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂]
        (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) lam ![K₁, K₂] xd x := by
  ext i; fin_cases i <;> simp [logisticProd_def]

/-- Every setpoint `xd` is an exact equilibrium of `LogisticGRN.twoGeneClosedLoopField`. -/
@[simp, grind =] theorem twoGeneClosedLoopField_at_setpoint (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd xd = 0 := by
  rw [twoGeneClosedLoopField_eq_closedLoopField, closedLoopField_at_setpoint]

/-- Closed-loop Jacobian matrix of the two-gene activator-repressor benchmark at setpoint `xd`. -/
noncomputable def twoGeneClosedLoopJacobian (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -(γ₁ + K₁)
      else -κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))
    else
      if j = 0 then κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))
      else -(γ₂ + K₂)

/-- Unfolding identity for `LogisticGRN.twoGeneClosedLoopJacobian`. -/
theorem twoGeneClosedLoopJacobian_def (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -(γ₁ + K₁)
          else -κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))
        else
          if j = 0 then κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))
          else -(γ₂ + K₂) :=
  rfl

/-- Entrywise evaluation of `LogisticGRN.twoGeneClosedLoopJacobian`. -/
@[simp, grind =] theorem twoGeneClosedLoopJacobian_apply (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd i j =
      if i = 0 then
        if j = 0 then -(γ₁ + K₁)
        else -κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))
      else
        if j = 0 then κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))
        else -(γ₂ + K₂) := rfl

/-- Bridge identifying `LogisticGRN.twoGeneClosedLoopJacobian` with the general
`LogisticGRN.closedLoopJacobian` of the two-gene benchmark. -/
theorem twoGeneClosedLoopJacobian_eq_closedLoopJacobian (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      closedLoopJacobian ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂]
        (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) lam ![K₁, K₂] xd := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    twoGeneClosedLoopJacobian_apply, closedLoopJacobian_apply, regulatoryJacobian_apply,
    logisticProdPartial_def, logisticProd_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero, Finset.notMem_empty,
    Finset.mem_singleton, Finset.prod_empty, Finset.prod_singleton, and_self] <;> ring

/-- Exact structural identification of `LogisticGRN.twoGeneClosedLoopJacobian` with
`LogisticGRN.signStructMatrix`. -/
theorem twoGeneClosedLoopJacobian_eq_signStructMatrix (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      signStructMatrix (γ₁ + K₁) (γ₂ + K₂)
        (κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1)))
        (κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, twoGeneClosedLoopJacobian_apply,
      signStructMatrix_apply, ↓reduceIte, one_ne_zero]; ring

/-- Global Lipschitz continuity of the `n`-gene additive state-feedback vector field
`LogisticGRN.closedLoopField` on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_closedLoopField {ι : Type*} [Fintype ι]
    (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hdisj : ∀ i, Disjoint (A i) (R i)) (hlam : 0 ≤ lam) (xd : EuclideanSpace ℝ ι) :
    ∃ L : ℝ≥0, LipschitzWith L (closedLoopField A R κ γ θ lam K xd) := by
  classical
  let c : ι → ℝ := fun i ↦ |κ i| * (lam / 4) * ((A i ∪ R i).card : ℝ) + |γ i + K i|
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by dsimp [c]; positivity
  let L : ℝ≥0 := ⟨Real.sqrt (∑ i : ι, c i ^ 2), Real.sqrt_nonneg _⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ i : ι,
      |closedLoopField A R κ γ θ lam K xd x i - closedLoopField A R κ γ θ lam K xd y i| ≤
        c i * ‖x - y‖ := fun i ↦ by
    have hdiff : closedLoopField A R κ γ θ lam K xd x i - closedLoopField A R κ γ θ lam K xd y i =
        κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i y) -
          (γ i + K i) * (x i - y i) := by
      simp only [closedLoopField_apply]; ring
    rw [hdiff]
    have hsum : ∑ j ∈ A i ∪ R i, |x j - y j| ≤ ((A i ∪ R i).card : ℝ) * ‖x - y‖ := by
      calc ∑ j ∈ A i ∪ R i, |x j - y j|
          ≤ ∑ _j ∈ A i ∪ R i, ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
        _ = ((A i ∪ R i).card : ℝ) * ‖x - y‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : |κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i y)| ≤
        |κ i| * (lam / 4) * ((A i ∪ R i).card : ℝ) * ‖x - y‖ := by
      rw [abs_mul]
      calc |κ i| * |logisticProd A R θ lam i x - logisticProd A R θ lam i y|
          ≤ |κ i| * ((lam / 4) * ∑ j ∈ A i ∪ R i, |x j - y j|) :=
            mul_le_mul_of_nonneg_left
              (logisticProd_sub_abs_le_union A R θ hlam (hdisj i) x y) (abs_nonneg _)
        _ ≤ |κ i| * ((lam / 4) * (((A i ∪ R i).card : ℝ) * ‖x - y‖)) := by gcongr
        _ = |κ i| * (lam / 4) * ((A i ∪ R i).card : ℝ) * ‖x - y‖ := by ring
    have h2 : |(γ i + K i) * (x i - y i)| ≤ |γ i + K i| * ‖x - y‖ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    calc |κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i y) -
            (γ i + K i) * (x i - y i)|
        ≤ |κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i y)| +
            |(γ i + K i) * (x i - y i)| := abs_sub _ _
      _ ≤ |κ i| * (lam / 4) * ((A i ∪ R i).card : ℝ) * ‖x - y‖ + |γ i + K i| * ‖x - y‖ :=
            add_le_add h1 h2
      _ = c i * ‖x - y‖ := by dsimp [c]; ring
  have hsq : ‖closedLoopField A R κ γ θ lam K xd x - closedLoopField A R κ γ θ lam K xd y‖ ^ 2 ≤
      ((L : ℝ) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
      show (L : ℝ) ^ 2 = ∑ i : ι, c i ^ 2 from
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i))]
    calc ∑ i : ι,
            (closedLoopField A R κ γ θ lam K xd x - closedLoopField A R κ γ θ lam K xd y) i ^ 2
        = ∑ i : ι,
            |closedLoopField A R κ γ θ lam K xd x i -
              closedLoopField A R κ γ θ lam K xd y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.sub_apply, sq_abs]
      _ ≤ ∑ i : ι, (c i * ‖x - y‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (∑ i : ι, c i ^ 2) * ‖x - y‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg L.coe_nonneg (norm_nonneg _))

/-- Global Lipschitz continuity and global existence/uniqueness of solutions to the `n`-gene
additive state-feedback ODE `x'(t) = closedLoopField A R κ γ θ lam K xd (x t)` from every
initial state `x₀`. -/
theorem existsUnique_closedLoopField_globalSol {ι : Type*} [Fintype ι]
    (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (K : ι → ℝ)
    (hdisj : ∀ i, Disjoint (A i) (R i)) (hlam : 0 ≤ lam) (xd : EuclideanSpace ℝ ι) :
    ∃ L : ℝ≥0, LipschitzWith L (closedLoopField A R κ γ θ lam K xd) ∧
      ∀ x₀ : EuclideanSpace ℝ ι,
        ∃! x : ℝ → EuclideanSpace ℝ ι, x 0 = x₀ ∧
          ∀ t : ℝ, HasDerivAt x (closedLoopField A R κ γ θ lam K xd (x t)) t := by
  obtain ⟨L, hlip⟩ := lipschitzWith_closedLoopField A R κ γ θ K hdisj hlam xd
  refine ⟨L, hlip, fun x₀ ↦ ⟨fun t ↦ TauCeti.flowOfLipschitz _ hlip t x₀,
    ⟨Flow.map_zero_apply _ x₀, fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ t⟩,
    fun y ⟨hy0, hyd⟩ ↦ funext fun t ↦ ?_⟩⟩
  have heq := TauCeti.eq_flowOfLipschitz hlip hyd t
  rwa [hy0] at heq

/-- Global Lipschitz continuity of `LogisticGRN.twoGeneClosedLoopField` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_twoGeneClosedLoopField (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ : ℝ) {lam : ℝ} (K₁ K₂ : ℝ)
    (hlam : 0 ≤ lam) (xd : EuclideanSpace ℝ (Fin 2)) :
    ∃ L : ℝ≥0, LipschitzWith L (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd) := by
  have hfun : twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      closedLoopField ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂]
        (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) lam ![K₁, K₂] xd :=
    funext fun x ↦ twoGeneClosedLoopField_eq_closedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x
  rw [hfun]
  exact lipschitzWith_closedLoopField ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂]
    (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) ![K₁, K₂]
    (fun i ↦ by fin_cases i <;> simp) hlam xd

/-- Global existence and uniqueness of solutions to the two-gene benchmark state-feedback ODE
`x'(t) = twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t)` from any initial state
`x₀ ∈ ℝ²`. -/
theorem existsUnique_twoGeneClosedLoopField_globalSol (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ : ℝ) {lam : ℝ}
    (K₁ K₂ : ℝ) (hlam : 0 ≤ lam) (xd x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin 2), x 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t)) t := by
  obtain ⟨L, hlip⟩ := lipschitzWith_twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ K₁ K₂ hlam xd
  refine ⟨fun t ↦ TauCeti.flowOfLipschitz _ hlip t x₀,
    ⟨Flow.map_zero_apply _ x₀, fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hlip x₀ t⟩,
    fun y ⟨hy0, hyd⟩ ↦ funext fun t ↦ ?_⟩
  have heq := TauCeti.eq_flowOfLipschitz hlip hyd t
  rwa [hy0] at heq

end ControlLaw

/-! ### 2. Local Exponential Stability: Linearization and Gershgorin Gain Bounds -/

section LocalStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fréchet derivative of `LogisticGRN.closedLoopField` at `xd` equals the Euclidean continuous
linear map induced by `LogisticGRN.closedLoopJacobian` whenever activating and repressing regulator
sets are disjoint. -/
theorem hasFDerivAt_closedLoopField (A R : ι → Finset ι) (κ γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) (K : ι → ℝ) (hdisj : ∀ i, Disjoint (A i) (R i)) (xd : EuclideanSpace ℝ ι) :
    HasFDerivAt (closedLoopField A R κ γ θ lam K xd)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopJacobian A R κ γ θ lam K xd)) xd := by
  let eLp : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  let g : EuclideanSpace ℝ ι → (ι → ℝ) := fun x i ↦
    κ i * (logisticProd A R θ lam i x - logisticProd A R θ lam i xd) -
      (γ i + K i) * (x i - xd i)
  let Lcoord : ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun i ↦
    κ i • (∑ j ∈ A i ∪ R i,
      logisticProdPartial A R θ lam i j xd • EuclideanSpace.proj (𝕜 := ℝ) j) -
      (γ i + K i) • EuclideanSpace.proj (𝕜 := ℝ) i
  have hg_coord : ∀ i : ι, HasFDerivAt (fun x ↦ g x i) (Lcoord i) xd := fun i ↦ by
    have hprod := ((hasFDerivAt_logisticProd A R θ lam (hdisj i) xd).sub_const
      (logisticProd A R θ lam i xd)).const_smul (κ i)
    have hlin := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 xd i).sub_const (xd i)).const_smul
      (γ i + K i)
    exact hprod.sub hlin
  have hg : HasFDerivAt g (ContinuousLinearMap.pi Lcoord) xd := hasFDerivAt_pi.mpr hg_coord
  have hcomp := (eLp : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt.comp xd hg
  have hfun : (eLp : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) ∘ g =
      closedLoopField A R κ γ θ lam K xd := by
    ext x i
    exact (closedLoopField_apply A R κ γ θ lam K xd x i).symm
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  rw [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply]
  change Lcoord i v = ∑ j : ι, closedLoopJacobian A R κ γ θ lam K xd i j * v j
  simp only [Lcoord, sub_apply, smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul]
  have hsum_eq : ∑ j ∈ A i ∪ R i, logisticProdPartial A R θ lam i j xd * v j =
      ∑ j : ι, logisticProdPartial A R θ lam i j xd * v j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [logisticProdPartial_eq_zero A R θ lam hj, zero_mul]
  rw [hsum_eq, Finset.mul_sum]
  have hrhs : ∑ j : ι, closedLoopJacobian A R κ γ θ lam K xd i j * v j =
      (∑ j : ι, κ i * (logisticProdPartial A R θ lam i j xd * v j)) - (γ i + K i) * v i := by
    simp only [closedLoopJacobian_apply, regulatoryJacobian_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
  rw [hrhs]

/-- Fréchet derivative of `LogisticGRN.twoGeneClosedLoopField` at `xd` equals the Euclidean
continuous linear map induced by `LogisticGRN.twoGeneClosedLoopJacobian`. -/
theorem hasFDerivAt_twoGeneClosedLoopField (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd)) xd := by
  have hfun : twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      closedLoopField ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂]
        (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) lam ![K₁, K₂] xd :=
    funext (twoGeneClosedLoopField_eq_closedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd)
  have hdisj : ∀ i : Fin 2,
      Disjoint ((![∅, {0}] : Fin 2 → Finset (Fin 2)) i) (![{1}, ∅] i) := by decide
  rw [hfun, twoGeneClosedLoopJacobian_eq_closedLoopJacobian]
  exact hasFDerivAt_closedLoopField _ _ _ _ _ _ _ hdisj xd

/-- **State-feedback Gershgorin Hurwitz stability**: if every proportional gain satisfies
`K i > [J_f]_{ii} + ∑_{j ≠ i} |[J_f]_{ij}| - γ i`, then `LogisticGRN.closedLoopJacobian` is
Hurwitz stable. -/
theorem closedLoopJacobian_isHurwitzStable_of_gershgorin (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (xd : EuclideanSpace ℝ ι)
    (hK : ∀ i, regulatoryJacobian A R κ θ lam xd i i +
      (∑ j ∈ Finset.univ.erase i, |regulatoryJacobian A R κ θ lam xd i j|) - γ i < K i) :
    (closedLoopJacobian A R κ γ θ lam K xd).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
  rw [Matrix.offDiagRowSum_def, closedLoopJacobian_apply]
  simp only [↓reduceIte]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖closedLoopJacobian A R κ γ θ lam K xd i j‖ =
      ∑ j ∈ Finset.univ.erase i, |regulatoryJacobian A R κ θ lam xd i j| := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [closedLoopJacobian_apply]
    simp only [hij, ↓reduceIte, sub_zero, Real.norm_eq_abs]
  rw [hoff]
  linarith [hK i]

/-- **Nonlinear local exponential stability under Gershgorin state-feedback gains**: under disjoint
regulator sets and the Gershgorin gain bound, for every prescribed ball radius `r > 0` around `xd`,
trajectories starting sufficiently close to `xd` remain inside the `r`-ball and converge
exponentially to `xd`. -/
theorem closedLoopField_localExpDecay_of_gershgorin (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (K : ι → ℝ) (hdisj : ∀ i, Disjoint (A i) (R i))
    (xd : EuclideanSpace ℝ ι)
    (hK : ∀ i, regulatoryJacobian A R κ θ lam xd i i +
      (∑ j ∈ Finset.univ.erase i, |regulatoryJacobian A R κ θ lam xd i j|) - γ i < K i)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ C ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ ι, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (closedLoopField A R κ γ θ lam K xd (x t)) (Set.Ici 0) t) →
        ‖x 0 - xd‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - xd‖ < r ∧ ‖x t - xd‖ ≤ C * Real.exp (-α * t) * ‖x 0 - xd‖ := by
  have hHurwitz : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (closedLoopJacobian A R κ γ θ lam K xd)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      (closedLoopJacobian_isHurwitzStable_of_gershgorin A R κ γ θ lam K xd hK)
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (closedLoopField_at_setpoint A R κ γ θ lam K xd)
    (hasFDerivAt_closedLoopField A R κ γ θ lam K hdisj xd) hHurwitz

/-- Reduced Gershgorin Hurwitz criterion on `Fin 2` without self-regulation (`i ∉ A i ∪ R i`):
`K 0 > |[J_f]_{01}| - γ 0` and `K 1 > |[J_f]_{10}| - γ 1` suffice for Hurwitz stability. -/
theorem closedLoopJacobian_finTwo_isHurwitzStable_of_noSelfReg
    (A R : Fin 2 → Finset (Fin 2)) (κ γ : Fin 2 → ℝ) (θ : Fin 2 → Fin 2 → ℝ)
    (lam : ℝ) (K : Fin 2 → ℝ) (xd : EuclideanSpace ℝ (Fin 2))
    (hno0 : (0 : Fin 2) ∉ A 0 ∪ R 0) (hno1 : (1 : Fin 2) ∉ A 1 ∪ R 1)
    (hK0 : |regulatoryJacobian A R κ θ lam xd 0 1| - γ 0 < K 0)
    (hK1 : |regulatoryJacobian A R κ θ lam xd 1 0| - γ 1 < K 1) :
    (closedLoopJacobian A R κ γ θ lam K xd).IsHurwitzStable := by
  refine closedLoopJacobian_isHurwitzStable_of_gershgorin A R κ γ θ lam K xd fun i ↦ ?_
  fin_cases i
  · change regulatoryJacobian A R κ θ lam xd 0 0 +
      (∑ j ∈ Finset.univ.erase (0 : Fin 2), |regulatoryJacobian A R κ θ lam xd 0 j|) -
      γ 0 < K 0
    rw [regulatoryJacobian_diag_eq_zero A R κ θ lam xd hno0, zero_add]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    exact hK0
  · change regulatoryJacobian A R κ θ lam xd 1 1 +
      (∑ j ∈ Finset.univ.erase (1 : Fin 2), |regulatoryJacobian A R κ θ lam xd 1 j|) -
      γ 1 < K 1
    rw [regulatoryJacobian_diag_eq_zero A R κ θ lam xd hno1, zero_add]
    have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [herase, Finset.sum_singleton]
    exact hK1

/-- Reduced Gershgorin Hurwitz criterion for `LogisticGRN.twoGeneClosedLoopJacobian`. -/
theorem twoGeneClosedLoopJacobian_isHurwitzStable_of_gershgorin
    (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ) (xd : EuclideanSpace ℝ (Fin 2))
    (hK₁ : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| - γ₁ < K₁)
    (hK₂ : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| - γ₂ < K₂) :
    (twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd).IsHurwitzStable := by
  rw [twoGeneClosedLoopJacobian_eq_closedLoopJacobian] at hK₁ hK₂ ⊢
  refine closedLoopJacobian_finTwo_isHurwitzStable_of_noSelfReg _ _ _ _ _ _ _ xd
    (by simp) (by simp) ?_ ?_
  · simpa [closedLoopJacobian_apply] using hK₁
  · simpa [closedLoopJacobian_apply] using hK₂

/-- Positive proportional gains satisfying the two-gene Gershgorin Hurwitz condition always exist
for every parameter tuple and setpoint `xd`. -/
theorem exists_gains_twoGene_gershgorin (κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam : ℝ)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ),
      |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| - γ₁ < K₁ ∧
      |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| - γ₂ < K₂ ∧
      (twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd).IsHurwitzStable := by
  let J01 : ℝ := |-κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))|
  let J10 : ℝ := |κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))|
  let K₁ : ℝ := max 1 (J01 - γ₁ + 1)
  let K₂ : ℝ := max 1 (J10 - γ₂ + 1)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| - γ₁ < K₁ := by
    have heq : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| = J01 := by
      simp [J01]
    rw [heq]
    linarith [le_max_right 1 (J01 - γ₁ + 1)]
  have h2 : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| - γ₂ < K₂ := by
    have heq : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| = J10 := by
      simp [J10]
    rw [heq]
    linarith [le_max_right 1 (J10 - γ₂ + 1)]
  exact ⟨K₁, hK₁_pos, K₂, hK₂_pos, h1, h2,
    twoGeneClosedLoopJacobian_isHurwitzStable_of_gershgorin κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd h1 h2⟩

end LocalStability

/-! ### 3. Global Exponential Stability via a Common Quadratic Lyapunov Function -/

section GlobalTwoGeneStability

/-- Explicit global nonlinear exponential convergence rate
$\rho_{\mathrm{glob}} = \frac{1}{2}
[(\alpha_1 + \alpha_2) - \sqrt{(\alpha_1 - \alpha_2)^2 + c_1 c_2}]$. -/
noncomputable def globalRate (α₁ α₂ c₁ c₂ : ℝ) : ℝ :=
  ((α₁ + α₂) - Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂)) / 2

/-- Unfolding identity for `LogisticGRN.globalRate`. -/
theorem globalRate_def (α₁ α₂ c₁ c₂ : ℝ) :
    globalRate α₁ α₂ c₁ c₂ = ((α₁ + α₂) - Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂)) / 2 :=
  rfl

/-- Strict positivity of `LogisticGRN.globalRate` whenever `0 < α₁`, `0 < α₂`, and
`c₁ * c₂ < 4 * α₁ * α₂`. -/
theorem globalRate_pos {α₁ α₂ c₁ c₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hcond : c₁ * c₂ < 4 * α₁ * α₂) : 0 < globalRate α₁ α₂ c₁ c₂ := by
  rw [globalRate_def]
  have hsum : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hsq : (α₁ - α₂) ^ 2 + c₁ * c₂ < (α₁ + α₂) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂) < α₁ + α₂ := by
    rcases le_or_gt ((α₁ - α₂) ^ 2 + c₁ * c₂) 0 with hle | hgt
    · rw [Real.sqrt_eq_zero_of_nonpos hle]
      exact hsum
    · calc Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂)
          < Real.sqrt ((α₁ + α₂) ^ 2) := Real.sqrt_lt_sqrt hgt.le hsq
        _ = α₁ + α₂ := Real.sqrt_sq hsum.le
  linarith

/-- Upper bound `globalRate α₁ α₂ c₁ c₂ ≤ min α₁ α₂` when `0 ≤ c₁ * c₂`. -/
theorem globalRate_le_min {α₁ α₂ c₁ c₂ : ℝ} (hc : 0 ≤ c₁ * c₂) :
    globalRate α₁ α₂ c₁ c₂ ≤ min α₁ α₂ := by
  rw [globalRate_def]
  have habs : |α₁ - α₂| ≤ Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hc)
  rcases le_total α₁ α₂ with h | h
  · rw [min_eq_left h]
    have hneg : α₂ - α₁ ≤ Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂) := by
      rwa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at habs
    linarith
  · rw [min_eq_right h]
    have hpos : α₁ - α₂ ≤ Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂) := by
      rwa [abs_of_nonneg (sub_nonneg.mpr h)] at habs
    linarith

private lemma globalRate_mono_left {α₁ α₁' α₂ c₁ c₂ : ℝ} (h₁ : α₁ ≤ α₁') (hc : 0 ≤ c₁ * c₂) :
    globalRate α₁ α₂ c₁ c₂ ≤ globalRate α₁' α₂ c₁ c₂ := by
  rw [globalRate_def, globalRate_def]
  let d : ℝ := α₁' - α₁
  have hd : 0 ≤ d := sub_nonneg.mpr h₁
  let S : ℝ := Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have habs_le : |α₁ - α₂| ≤ S := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hc)
  have hS_sq : S ^ 2 = (α₁ - α₂) ^ 2 + c₁ * c₂ := Real.sq_sqrt (by positivity)
  have hprod : (α₁ - α₂) * d ≤ S * d :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans habs_le) hd
  have hsq_le : (α₁' - α₂) ^ 2 + c₁ * c₂ ≤ (S + d) ^ 2 := by
    have hexp : (α₁' - α₂) ^ 2 = (α₁ - α₂) ^ 2 + 2 * ((α₁ - α₂) * d) + d ^ 2 := by
      dsimp [d]; ring
    have h1 : (S + d) ^ 2 = S ^ 2 + 2 * (S * d) + d ^ 2 := by ring
    linarith [hexp, h1, hS_sq, hprod]
  have hsqrt_le : Real.sqrt ((α₁' - α₂) ^ 2 + c₁ * c₂) ≤ S + d :=
    (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (add_nonneg hS_nn hd))
  dsimp [S, d] at hsqrt_le
  linarith

/-- Monotonicity of `LogisticGRN.globalRate` in `(α₁, α₂)` when `0 ≤ c₁ * c₂`, certifying gain
attenuation: raising `K₁, K₂` increases `globalRate`. -/
theorem globalRate_mono {α₁ α₁' α₂ α₂' c₁ c₂ : ℝ} (h₁ : α₁ ≤ α₁') (h₂ : α₂ ≤ α₂')
    (hc : 0 ≤ c₁ * c₂) :
    globalRate α₁ α₂ c₁ c₂ ≤ globalRate α₁' α₂' c₁ c₂ := by
  have hsymm : ∀ a b, globalRate a b c₁ c₂ = globalRate b a c₁ c₂ := fun a b ↦ by
    rw [globalRate_def, globalRate_def, add_comm a b,
      show (a - b) ^ 2 = (b - a) ^ 2 by ring]
  refine (globalRate_mono_left h₁ hc).trans ?_
  rw [hsymm α₁' α₂, hsymm α₁' α₂']
  exact globalRate_mono_left h₂ hc

private lemma sub_globalRate_identities {α₁ α₂ c₁ c₂ : ℝ} (hc : 0 ≤ c₁ * c₂) :
    0 ≤ α₁ - globalRate α₁ α₂ c₁ c₂ ∧
      0 ≤ α₂ - globalRate α₁ α₂ c₁ c₂ ∧
      4 * (α₁ - globalRate α₁ α₂ c₁ c₂) * (α₂ - globalRate α₁ α₂ c₁ c₂) = c₁ * c₂ := by
  have hle := globalRate_le_min (α₁ := α₁) (α₂ := α₂) hc
  refine ⟨sub_nonneg.mpr (hle.trans (min_le_left _ _)),
    sub_nonneg.mpr (hle.trans (min_le_right _ _)), ?_⟩
  rw [globalRate_def]
  have hsq : (Real.sqrt ((α₁ - α₂) ^ 2 + c₁ * c₂)) ^ 2 = (α₁ - α₂) ^ 2 + c₁ * c₂ :=
    Real.sq_sqrt (by positivity)
  linear_combination hsq

private lemma sector_logisticRep {θ lam x xd : ℝ} (hlam : 0 < lam) :
    ∃ σ ∈ Set.Icc 0 (lam / 4),
      logisticRep θ lam x - logisticRep θ lam xd = -σ * (x - xd) := by
  by_cases h : x = xd
  · subst h
    exact ⟨0, ⟨le_rfl, by positivity⟩, by ring⟩
  · let σ : ℝ := -(logisticRep θ lam x - logisticRep θ lam xd) / (x - xd)
    have hsub_ne : x - xd ≠ 0 := sub_ne_zero.mpr h
    have h0 : 0 ≤ σ := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hf : logisticRep θ lam xd < logisticRep θ lam x :=
          logisticRep_strictAnti θ hlam hlt
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · have hf : logisticRep θ lam x < logisticRep θ lam xd :=
          logisticRep_strictAnti θ hlam hgt
        exact div_nonneg (by linarith) (by linarith)
    have hup : σ ≤ lam / 4 := by
      have habs : |σ| ≤ lam / 4 := by
        dsimp [σ]
        rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hsub_ne)]
        exact abs_logisticRep_sub_le θ hlam.le x xd
      exact (le_abs_self σ).trans habs
    refine ⟨σ, ⟨h0, hup⟩, ?_⟩
    dsimp [σ]
    field_simp [hsub_ne]

private lemma sector_logisticAct {θ lam x xd : ℝ} (hlam : 0 < lam) :
    ∃ σ ∈ Set.Icc 0 (lam / 4),
      logisticAct θ lam x - logisticAct θ lam xd = σ * (x - xd) := by
  by_cases h : x = xd
  · subst h
    exact ⟨0, ⟨le_rfl, by positivity⟩, by ring⟩
  · let σ : ℝ := (logisticAct θ lam x - logisticAct θ lam xd) / (x - xd)
    have hsub_ne : x - xd ≠ 0 := sub_ne_zero.mpr h
    have h0 : 0 ≤ σ := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hf : logisticAct θ lam x < logisticAct θ lam xd :=
          logisticAct_strictMono θ hlam hlt
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · have hf : logisticAct θ lam xd < logisticAct θ lam x :=
          logisticAct_strictMono θ hlam hgt
        exact div_nonneg (by linarith) (by linarith)
    have hup : σ ≤ lam / 4 := by
      have habs : |σ| ≤ lam / 4 := by
        dsimp [σ]
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hsub_ne)]
        exact abs_logisticAct_sub_le θ hlam.le x xd
      exact (le_abs_self σ).trans habs
    refine ⟨σ, ⟨h0, hup⟩, ?_⟩
    dsimp [σ]
    field_simp [hsub_ne]

/-- Pointwise quadratic Lyapunov dissipation inequality `∇V(x - xd) · f_cl(x) ≤ -2 ρ_glob V(x - xd)`
for `V(e) = structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) e` along
`LogisticGRN.twoGeneClosedLoopField`. -/
theorem twoGeneClosedLoopField_lyapunov_dissipation {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hlam : 0 < lam)
    (xd x : EuclideanSpace ℝ (Fin 2)) :
    let c₁ := κ₁ * lam / 4
    let c₂ := κ₂ * lam / 4
    let ρ := globalRate (γ₁ + K₁) (γ₂ + K₂) c₁ c₂
    let v := twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x
    2 * (c₂ * (x 0 - xd 0) * v 0 + c₁ * (x 1 - xd 1) * v 1) ≤
      -2 * ρ * structLyapFun c₁ c₂ (x - xd) := by
  intro c₁ c₂ ρ v
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  obtain ⟨σ₁, ⟨hσ₁0, hσ₁1⟩, hrep⟩ :=
    sector_logisticRep (θ := θ₂) (x := x 1) (xd := xd 1) hlam
  obtain ⟨σ₂, ⟨hσ₂0, hσ₂1⟩, hact⟩ :=
    sector_logisticAct (θ := θ₁) (x := x 0) (xd := xd 0) hlam
  set e0 : ℝ := x 0 - xd 0
  set e1 : ℝ := x 1 - xd 1
  have hv0 : v 0 = -(γ₁ + K₁) * e0 - κ₁ * σ₁ * e1 := by
    dsimp [v, e0, e1]
    rw [twoGeneClosedLoopField_apply_zero, hrep]
    ring
  have hv1 : v 1 = -(γ₂ + K₂) * e1 + κ₂ * σ₂ * e0 := by
    dsimp [v, e0, e1]
    rw [twoGeneClosedLoopField_apply_one, hact]
    ring
  have hcross_coeff : |c₁ * κ₂ * σ₂ - c₂ * κ₁ * σ₁| ≤ c₁ * c₂ := by
    have hb1 : 0 ≤ c₁ * κ₂ * σ₂ := by positivity
    have hb2 : 0 ≤ c₂ * κ₁ * σ₁ := by positivity
    have hu1 : c₁ * κ₂ * σ₂ ≤ c₁ * c₂ := by
      have hκσ : κ₂ * σ₂ ≤ c₂ := by
        calc κ₂ * σ₂ ≤ κ₂ * (lam / 4) := mul_le_mul_of_nonneg_left hσ₂1 hκ₂
          _ = c₂ := by dsimp [c₂]; ring
      calc c₁ * κ₂ * σ₂ = c₁ * (κ₂ * σ₂) := by ring
        _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_left hκσ hc₁
    have hu2 : c₂ * κ₁ * σ₁ ≤ c₁ * c₂ := by
      have hκσ : κ₁ * σ₁ ≤ c₁ := by
        calc κ₁ * σ₁ ≤ κ₁ * (lam / 4) := mul_le_mul_of_nonneg_left hσ₁1 hκ₁
          _ = c₁ := by dsimp [c₁]; ring
      calc c₂ * κ₁ * σ₁ = c₂ * (κ₁ * σ₁) := by ring
        _ ≤ c₂ * c₁ := mul_le_mul_of_nonneg_left hκσ hc₂
        _ = c₁ * c₂ := mul_comm c₂ c₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcross : (c₁ * κ₂ * σ₂ - c₂ * κ₁ * σ₁) * (e0 * e1) ≤ c₁ * c₂ * (|e0| * |e1|) := by
    calc (c₁ * κ₂ * σ₂ - c₂ * κ₁ * σ₁) * (e0 * e1)
        ≤ |(c₁ * κ₂ * σ₂ - c₂ * κ₁ * σ₁) * (e0 * e1)| := le_abs_self _
      _ = |c₁ * κ₂ * σ₂ - c₂ * κ₁ * σ₁| * (|e0| * |e1|) := by rw [abs_mul, abs_mul]
      _ ≤ (c₁ * c₂) * (|e0| * |e1|) := by gcongr
  obtain ⟨hd1, hd2, hprod⟩ :=
    sub_globalRate_identities (α₁ := γ₁ + K₁) (α₂ := γ₂ + K₂) (mul_nonneg hc₁ hc₂)
  have hquad : 2 * c₁ * c₂ * (|e0| * |e1|) ≤
      2 * c₂ * (γ₁ + K₁ - ρ) * e0 ^ 2 + 2 * c₁ * (γ₂ + K₂ - ρ) * e1 ^ 2 := by
    let u1 : ℝ := Real.sqrt (2 * c₂ * (γ₁ + K₁ - ρ))
    let u2 : ℝ := Real.sqrt (2 * c₁ * (γ₂ + K₂ - ρ))
    have hu1_sq : u1 ^ 2 = 2 * c₂ * (γ₁ + K₁ - ρ) := Real.sq_sqrt (by positivity)
    have hu2_sq : u2 ^ 2 = 2 * c₁ * (γ₂ + K₂ - ρ) := Real.sq_sqrt (by positivity)
    have hu12 : u1 * u2 = c₁ * c₂ := by
      dsimp [u1, u2]
      rw [← Real.sqrt_mul (by positivity),
        show (2 * c₂ * (γ₁ + K₁ - ρ)) * (2 * c₁ * (γ₂ + K₂ - ρ)) =
          (c₁ * c₂) * (4 * (γ₁ + K₁ - ρ) * (γ₂ + K₂ - ρ)) by ring,
        hprod, ← sq, Real.sqrt_sq (mul_nonneg hc₁ hc₂)]
    have hexp_sq : (u1 * |e0| - u2 * |e1|) ^ 2 =
        u1 ^ 2 * |e0| ^ 2 + u2 ^ 2 * |e1| ^ 2 - 2 * (u1 * u2) * (|e0| * |e1|) := by ring
    rw [hu1_sq, hu2_sq, hu12, sq_abs, sq_abs] at hexp_sq
    linarith [sq_nonneg (u1 * |e0| - u2 * |e1|), hexp_sq]
  have hV : structLyapFun c₁ c₂ (x - xd) = c₂ * e0 ^ 2 + c₁ * e1 ^ 2 := by
    rw [structLyapFun_def]
    simp [e0, e1]
  rw [hv0, hv1, hV]
  have hexp : 2 * (c₂ * e0 * (-(γ₁ + K₁) * e0 - κ₁ * σ₁ * e1) +
      c₁ * e1 * (-(γ₂ + K₂) * e1 + κ₂ * σ₂ * e0)) =
      -2 * c₂ * (γ₁ + K₁) * e0 ^ 2 - 2 * c₁ * (γ₂ + K₂) * e1 ^ 2 +
        2 * ((c₁ * κ₂ * σ₂ - c₂ * κ₁ * σ₁) * (e0 * e1)) := by ring
  rw [hexp]
  linarith

private lemma hasDerivWithinAt_coord_fin2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v s t) (i : Fin 2) :
    HasDerivWithinAt (fun u ↦ f u i) (v i) s t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
    t hf

private lemma hasDerivWithinAt_structLyapFun_curve (A B : ℝ)
    {e : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (he : HasDerivWithinAt e v s t) :
    HasDerivWithinAt (fun u ↦ structLyapFun A B (e u))
      (2 * (B * e t 0 * v 0 + A * e t 1 * v 1)) s t := by
  have hadd := (((hasDerivWithinAt_coord_fin2 he 0).pow 2).const_mul B).add
    (((hasDerivWithinAt_coord_fin2 he 1).pow 2).const_mul A)
  have hfun : (fun u ↦ structLyapFun A B (e u)) = fun u ↦ B * e u 0 ^ 2 + A * e u 1 ^ 2 :=
    funext fun u ↦ structLyapFun_def A B (e u)
  rw [hfun]
  refine hadd.congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

private lemma ratio_coupling_eq_ratio_kappa (κ₁ κ₂ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    max (κ₁ * lam / 4) (κ₂ * lam / 4) / min (κ₁ * lam / 4) (κ₂ * lam / 4) =
      max κ₁ κ₂ / min κ₁ κ₂ := by
  have hc : 0 < lam / 4 := by positivity
  have hmax : max (κ₁ * lam / 4) (κ₂ * lam / 4) = (lam / 4) * max κ₁ κ₂ := by
    rw [show κ₁ * lam / 4 = (lam / 4) * κ₁ by ring,
      show κ₂ * lam / 4 = (lam / 4) * κ₂ by ring, mul_max_of_nonneg _ _ hc.le]
  have hmin : min (κ₁ * lam / 4) (κ₂ * lam / 4) = (lam / 4) * min κ₁ κ₂ := by
    rw [show κ₁ * lam / 4 = (lam / 4) * κ₁ by ring,
      show κ₂ * lam / 4 = (lam / 4) * κ₂ by ring, mul_min_of_nonneg _ _ hc.le]
  rw [hmax, hmin, mul_div_mul_left _ _ hc.ne']

private lemma globalRate_pos_twoGene {κ₁ κ₂ γ₁ γ₂ lam K₁ K₂ : ℝ}
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂)) :
    0 < globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) :=
  globalRate_pos hα₁ hα₂ (by linarith)

/-- Under the global quadratic stability condition
`(κ₁ * κ₂ * lam ^ 2) / 64 < (γ₁ + K₁) * (γ₂ + K₂)`, the setpoint `xd` is the unique equilibrium of
`LogisticGRN.twoGeneClosedLoopField` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem twoGeneClosedLoopField_eq_zero_iff
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (xd x : EuclideanSpace ℝ (Fin 2)) :
    twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd x = 0 ↔ x = xd := by
  constructor
  · intro hzero
    have hρ : 0 < globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) :=
      globalRate_pos_twoGene hα₁ hα₂ hglob
    have hdiss := twoGeneClosedLoopField_lyapunov_dissipation (γ₁ := γ₁) (γ₂ := γ₂)
      (θ₁ := θ₁) (θ₂ := θ₂) (K₁ := K₁) (K₂ := K₂) hκ₁.le hκ₂.le hlam xd x
    dsimp only at hdiss
    rw [hzero] at hdiss
    simp only [PiLp.zero_apply, mul_zero, add_zero] at hdiss
    have hV_nonpos : structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) (x - xd) ≤ 0 := by nlinarith
    have hlow := min_mul_norm_sq_le_structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) (x - xd)
    have hmin : 0 < min (κ₁ * lam / 4) (κ₂ * lam / 4) := lt_min (by positivity) (by positivity)
    have hnorm_sq : ‖x - xd‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖x - xd‖ = 0 := by nlinarith [sq_nonneg ‖x - xd‖, norm_nonneg (x - xd)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    exact twoGeneClosedLoopField_at_setpoint κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ x

/-- **Quadratic Lyapunov dissipation and decay along trajectories** of
`LogisticGRN.twoGeneClosedLoopField`: along any solution `x` on `[0, ∞)`,
`V(t) = structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) (x t - xd)` satisfies
`V'(t) ≤ -2 ρ_glob V(t)` and `V(t) ≤ V(0) exp(-2 ρ_glob t)`. -/
theorem twoGeneClosedLoopField_structLyapFun_decay
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (xd : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t)) (Ici 0) t) :
    let c₁ := κ₁ * lam / 4
    let c₂ := κ₂ * lam / 4
    let ρ := globalRate (γ₁ + K₁) (γ₂ + K₂) c₁ c₂
    (∀ s ∈ Ici (0 : ℝ),
      ∃ V' : ℝ,
        HasDerivWithinAt (fun u ↦ structLyapFun c₁ c₂ (x u - xd)) V' (Ici 0) s ∧
          V' ≤ -2 * ρ * structLyapFun c₁ c₂ (x s - xd)) ∧
      ∀ t ≥ (0 : ℝ),
        structLyapFun c₁ c₂ (x t - xd) ≤
          structLyapFun c₁ c₂ (x 0 - xd) * Real.exp (-2 * ρ * t) := by
  intro c₁ c₂ ρ
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x s - xd
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x s)
  let V : ℝ → ℝ := fun s ↦ structLyapFun c₁ c₂ (e s)
  let V' : ℝ → ℝ := fun s ↦ 2 * (c₂ * e s 0 * v s 0 + c₁ * e s 1 * v s 1)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_structLyapFun_curve c₁ c₂ ((hx s hs).sub_const xd)
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hVd s hs).continuousWithinAt
  have hle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(2 * ρ) * V s := fun s _ ↦ by
    have hdiss := twoGeneClosedLoopField_lyapunov_dissipation (γ₁ := γ₁) (γ₂ := γ₂)
      (θ₁ := θ₁) (θ₂ := θ₂) (K₁ := K₁) (K₂ := K₂) hκ₁.le hκ₂.le hlam xd (x s)
    dsimp only [V', V, e, v, c₁, c₂, ρ]
    simpa only [PiLp.sub_apply, neg_mul] using hdiss
  refine ⟨fun s hs ↦ ⟨V' s, hVd s hs, by simpa only [neg_mul] using hle s hs⟩, fun t ht ↦ ?_⟩
  simpa [V, mul_assoc] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    hV_cont (fun s hs ↦ (hVd s hs).mono (Ici_subset_Ici.mpr hs)) hle ht

/-- **Global exponential stability of the two-gene closed-loop benchmark via a common quadratic
Lyapunov function**: when `(κ₁ * κ₂ * lam ^ 2) / 64 < (γ₁ + K₁) * (γ₂ + K₂)`, the quadratic
form `structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) (x - xd)` decays exponentially along every
global solution `x` on `[0, ∞)` and certifies global Euclidean exponential convergence to `xd`. -/
theorem twoGeneClosedLoopField_globalExpStability
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (xd : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t)) (Ici 0) t) :
    0 < globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) ∧
      (∀ t ≥ (0 : ℝ),
        structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) (x t - xd) ≤
          structLyapFun (κ₁ * lam / 4) (κ₂ * lam / 4) (x 0 - xd) *
            Real.exp (-2 * globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t)) ∧
      ∀ t ≥ (0 : ℝ),
        ‖x t - xd‖ ≤
          Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd‖ *
            Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t) := by
  have hρ := globalRate_pos_twoGene hα₁ hα₂ hglob
  have hVdec := (twoGeneClosedLoopField_structLyapFun_decay hκ₁ hκ₂ hlam xd hx).2
  refine ⟨hρ, hVdec, fun t ht ↦ ?_⟩
  let c₁ : ℝ := κ₁ * lam / 4
  let c₂ : ℝ := κ₂ * lam / 4
  let ρ : ℝ := globalRate (γ₁ + K₁) (γ₂ + K₂) c₁ c₂
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x s - xd
  have hVt : structLyapFun c₁ c₂ (e t) ≤ structLyapFun c₁ c₂ (e 0) * Real.exp (-2 * ρ * t) :=
    hVdec t ht
  have hmin : 0 < min c₁ c₂ := lt_min (by dsimp [c₁]; positivity) (by dsimp [c₂]; positivity)
  have hlow := min_mul_norm_sq_le_structLyapFun c₁ c₂ (e t)
  have hup := structLyapFun_le_max_mul_norm_sq c₁ c₂ (e 0)
  have hratio := ratio_coupling_eq_ratio_kappa κ₁ κ₂ hlam
  have hmin_κ : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  have hmax_κ : 0 < max κ₁ κ₂ := lt_max_of_lt_left hκ₁
  have hsq : ‖e t‖ ^ 2 ≤
      (Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖e 0‖ * Real.exp (-ρ * t)) ^ 2 := by
    have h1 : min c₁ c₂ * ‖e t‖ ^ 2 ≤ max c₁ c₂ * ‖e 0‖ ^ 2 * Real.exp (-2 * ρ * t) :=
      hlow.trans (hVt.trans (mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le))
    have h2 : ‖e t‖ ^ 2 ≤ (max c₁ c₂ / min c₁ c₂) * ‖e 0‖ ^ 2 * Real.exp (-2 * ρ * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin]
      linarith
    rw [hratio] at h2
    have hexp : (Real.exp (-ρ * t)) ^ 2 = Real.exp (-2 * ρ * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc ‖e t‖ ^ 2 ≤ (max κ₁ κ₂ / min κ₁ κ₂) * ‖e 0‖ ^ 2 * Real.exp (-2 * ρ * t) := h2
      _ = (Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖e 0‖ * Real.exp (-ρ * t)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hmax_κ hmin_κ).le, hexp]
  exact le_of_sq_le_sq hsq (by positivity)

end GlobalTwoGeneStability

/-! ### 4. Global Settling-Time Bound -/

section GlobalSettling

/-- For any global trajectory `x` of `LogisticGRN.twoGeneClosedLoopField` satisfying the global
quadratic stability condition and any tolerance `δ ∈ (0, 1)`, every time `t` past the explicit
global settling-time bound obeys `‖x t - xd‖ ≤ δ * ‖x 0 - xd‖`. -/
theorem twoGeneClosedLoopField_norm_le_of_ge_settlingBound
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ δ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (xd : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t)) (Ici 0) t) :
    ∀ t ≥ (globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4))⁻¹ *
        (Real.log (1 / δ) + (1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂)),
      ‖x t - xd‖ ≤ δ * ‖x 0 - xd‖ := by
  obtain ⟨hρ, _, hdecay⟩ :=
    twoGeneClosedLoopField_globalExpStability hκ₁ hκ₂ hlam hα₁ hα₂ hglob xd hx
  set ρ : ℝ := globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)
  have hmin : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  have hmax : 0 < max κ₁ κ₂ := lt_max_of_lt_left hκ₁
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog_cond : 0 ≤ Real.log (max κ₁ κ₂ / min κ₁ κ₂) :=
    Real.log_nonneg ((one_le_div hmin).mpr min_le_max)
  have hT_nn : 0 ≤ ρ⁻¹ * (Real.log (1 / δ) + (1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂)) := by
    positivity
  intro t ht
  have ht0 : 0 ≤ t := hT_nn.trans ht
  have hmul : Real.log (1 / δ) + (1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂) ≤ ρ * t := by
    have h := mul_le_mul_of_nonneg_left ht hρ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h
  have hexp_le : Real.exp (-ρ * t) ≤
      Real.exp (-(Real.log (1 / δ) + (1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsqrt_eq : Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) =
      Real.exp ((1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hmax hmin), mul_comm]
  have hexp_rhs :
      Real.exp (-(Real.log (1 / δ) + (1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂))) =
        δ / Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos one_pos hδ0),
      one_div, inv_inv, ← hsqrt_eq, div_eq_mul_inv]
    ring
  have hsq_pos : 0 < Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) := Real.sqrt_pos.mpr (div_pos hmax hmin)
  have hfactor : Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * Real.exp (-ρ * t) ≤ δ := by
    calc Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * Real.exp (-ρ * t)
        ≤ Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * (δ / Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂)) := by
          rw [← hexp_rhs]; exact mul_le_mul_of_nonneg_left hexp_le hsq_pos.le
      _ = δ := mul_div_cancel₀ δ hsq_pos.ne'
  calc ‖x t - xd‖
      ≤ Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd‖ * Real.exp (-ρ * t) := hdecay t ht0
    _ = (Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * Real.exp (-ρ * t)) * ‖x 0 - xd‖ := by ring
    _ ≤ δ * ‖x 0 - xd‖ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

/-- **Global nonlinear settling-time bound** for `LogisticGRN.twoGeneClosedLoopField` on all of
`EuclideanSpace ℝ (Fin 2)` for tolerance `δ ∈ (0, 1)`. -/
theorem twoGeneClosedLoopField_settlingTime_le
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ δ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (xd : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t)) (Ici 0) t) :
    0 ≤ settlingTime (fun t ↦ x t - xd) δ ∧
      settlingTime (fun t ↦ x t - xd) δ ≤
        (globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4))⁻¹ *
          (Real.log (1 / δ) + (1 / 2) * Real.log (max κ₁ κ₂ / min κ₁ κ₂)) := by
  have hρ : 0 < globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) :=
    (twoGeneClosedLoopField_globalExpStability hκ₁ hκ₂ hlam hα₁ hα₂ hglob xd hx).1
  have hmin : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog_cond : 0 ≤ Real.log (max κ₁ κ₂ / min κ₁ κ₂) :=
    Real.log_nonneg ((one_le_div hmin).mpr min_le_max)
  refine ⟨settlingTime_nonneg _ δ, ?_⟩
  rw [settlingTime_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨by positivity,
    twoGeneClosedLoopField_norm_le_of_ge_settlingBound hκ₁ hκ₂ hlam hα₁ hα₂ hglob hδ0 hδ1 xd hx⟩

end GlobalSettling

/-! ### 5. Tracking of Time-Varying References -/

section ReferenceTracking

/-- **Nonlinear input-to-state trajectory bound** for perturbed two-gene error dynamics
`(x - xd)'(t) = twoGeneClosedLoopField(xd(t), x(t)) + η(t)` with `‖η(t)‖ ≤ D` on `[0, ∞)`. -/
theorem twoGeneClosedLoopField_perturbed_norm_le
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ D : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (hD : 0 ≤ D)
    {xd x η : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hη : ∀ t ≥ (0 : ℝ), ‖η t‖ ≤ D)
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s - xd s)
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd t) (x t) + η t) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ),
      ‖x t - xd t‖ ≤
        Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖ *
          Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t) +
        (max κ₁ κ₂ / min κ₁ κ₂) *
          (D / globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)) *
          (1 - Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t)) := by
  let c₁ : ℝ := κ₁ * lam / 4
  let c₂ : ℝ := κ₂ * lam / 4
  let ρ : ℝ := globalRate (γ₁ + K₁) (γ₂ + K₂) c₁ c₂
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hρ : 0 < ρ := globalRate_pos hα₁ hα₂ (by dsimp [c₁, c₂]; linarith)
  have hmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hmax : 0 < max c₁ c₂ := lt_max_of_lt_left hc₁
  have hsqrt_min : 0 < Real.sqrt (min c₁ c₂) := Real.sqrt_pos.mpr hmin
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x s - xd s
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd s) (x s)
  let V : ℝ → ℝ := fun s ↦ structLyapFun c₁ c₂ (e s)
  let V' : ℝ → ℝ :=
    fun s ↦ 2 * (c₂ * e s 0 * (v s 0 + η s 0) + c₁ * e s 1 * (v s 1 + η s 1))
  let c : ℝ := max c₁ c₂ * D / Real.sqrt (min c₁ c₂)
  have hVd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt V (V' s) (Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_structLyapFun_curve c₁ c₂ (he s hs)).congr_deriv rfl
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hVd s hs).continuousWithinAt
  have hV_nn : ∀ s ≥ (0 : ℝ), 0 ≤ V s := fun s _ ↦ structLyapFun_nonneg hc₁.le hc₂.le (e s)
  have hle : ∀ s ≥ (0 : ℝ), V' s ≤ -2 * ρ * V s + 2 * c * Real.sqrt (V s) := fun s hs ↦ by
    have hdiss := twoGeneClosedLoopField_lyapunov_dissipation (γ₁ := γ₁) (γ₂ := γ₂)
      (θ₁ := θ₁) (θ₂ := θ₂) (K₁ := K₁) (K₂ := K₂) hκ₁.le hκ₂.le hlam (xd s) (x s)
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₂ * e s 0, c₁ * e s 1]
    have hw_inner : c₂ * e s 0 * η s 0 + c₁ * e s 1 * η s 1 =
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ w (η s) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [w, star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hw_norm : ‖w‖ ≤ max c₁ c₂ * ‖e s‖ := by
      have hsq : ‖w‖ ^ 2 ≤ (max c₁ c₂ * ‖e s‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hc₂_sq : c₂ ^ 2 ≤ max c₁ c₂ ^ 2 :=
          pow_le_pow_left₀ hc₂.le (le_max_right c₁ c₂) 2
        have hc₁_sq : c₁ ^ 2 ≤ max c₁ c₂ ^ 2 :=
          pow_le_pow_left₀ hc₁.le (le_max_left c₁ c₂) 2
        nlinarith [sq_nonneg (e s 0), sq_nonneg (e s 1)]
      exact le_of_sq_le_sq hsq (by positivity)
    have he_norm : ‖e s‖ ≤ Real.sqrt (V s) / Real.sqrt (min c₁ c₂) := by
      have hlow := min_mul_norm_sq_le_structLyapFun c₁ c₂ (e s)
      have hsq : (Real.sqrt (min c₁ c₂) * ‖e s‖) ^ 2 ≤ V s := by
        rw [mul_pow, Real.sq_sqrt hmin.le]
        exact hlow
      have hmul_le : Real.sqrt (min c₁ c₂) * ‖e s‖ ≤ Real.sqrt (V s) :=
        le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (hV_nn s hs)).symm) (Real.sqrt_nonneg _)
      exact (le_div_iff₀ hsqrt_min).mpr (by linarith)
    have hpert : c₂ * e s 0 * η s 0 + c₁ * e s 1 * η s 1 ≤ c * Real.sqrt (V s) := by
      calc c₂ * e s 0 * η s 0 + c₁ * e s 1 * η s 1
          = @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ w (η s) := hw_inner
        _ ≤ ‖w‖ * ‖η s‖ := real_inner_le_norm w (η s)
        _ ≤ (max c₁ c₂ * ‖e s‖) * D :=
          mul_le_mul hw_norm (hη s hs) (norm_nonneg _) (by positivity)
        _ ≤ (max c₁ c₂ * (Real.sqrt (V s) / Real.sqrt (min c₁ c₂))) * D := by gcongr
        _ = c * Real.sqrt (V s) := by dsimp [c]; ring
    have hsplit : V' s = 2 * (c₂ * e s 0 * v s 0 + c₁ * e s 1 * v s 1) +
        2 * (c₂ * e s 0 * η s 0 + c₁ * e s 1 * η s 1) := by
      dsimp [V']; ring
    have hdiss' : 2 * (c₂ * e s 0 * v s 0 + c₁ * e s 1 * v s 1) ≤ -2 * ρ * V s := by
      dsimp only [e, v, V, c₁, c₂, ρ]
      simpa only [PiLp.sub_apply] using hdiss
    linarith [hsplit, hdiss', hpert]
  have hsqrt_bound :=
    sqrt_le_affine_exp_of_hasDerivWithinAt_le hρ (by positivity) hV_cont hV_nn hVd hle
  have hratio := ratio_coupling_eq_ratio_kappa κ₁ κ₂ hlam
  intro t ht
  have hlow_t : Real.sqrt (min c₁ c₂) * ‖e t‖ ≤ Real.sqrt (V t) := by
    have hsq : (Real.sqrt (min c₁ c₂) * ‖e t‖) ^ 2 ≤ V t := by
      rw [mul_pow, Real.sq_sqrt hmin.le]
      exact min_mul_norm_sq_le_structLyapFun c₁ c₂ (e t)
    exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (hV_nn t ht)).symm) (Real.sqrt_nonneg _)
  have hup_0 : Real.sqrt (V 0) / Real.sqrt (min c₁ c₂) ≤
      Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖e 0‖ := by
    have hsq : V 0 ≤ (Real.sqrt (max c₁ c₂) * ‖e 0‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmax.le]
      exact structLyapFun_le_max_mul_norm_sq c₁ c₂ (e 0)
    have hle0 : Real.sqrt (V 0) ≤ Real.sqrt (max c₁ c₂) * ‖e 0‖ :=
      le_of_sq_le_sq ((Real.sq_sqrt (hV_nn 0 le_rfl)).symm ▸ hsq) (by positivity)
    calc Real.sqrt (V 0) / Real.sqrt (min c₁ c₂)
        ≤ (Real.sqrt (max c₁ c₂) * ‖e 0‖) / Real.sqrt (min c₁ c₂) :=
          div_le_div_of_nonneg_right hle0 hsqrt_min.le
      _ = Real.sqrt (max c₁ c₂ / min c₁ c₂) * ‖e 0‖ := by
          rw [Real.sqrt_div hmax.le]; ring
      _ = Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖e 0‖ := by rw [hratio]
  have hsteady : c / ρ / Real.sqrt (min c₁ c₂) = (max κ₁ κ₂ / min κ₁ κ₂) * (D / ρ) := by
    rw [← hratio]
    dsimp [c]
    rw [div_div, div_div, mul_comm (Real.sqrt (min c₁ c₂)) _, mul_assoc,
      Real.mul_self_sqrt hmin.le]
    ring
  have hexp_nn : 0 ≤ Real.exp (-ρ * t) := (Real.exp_pos _).le
  have h1exp : 0 ≤ 1 - Real.exp (-ρ * t) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) ht))
  have hdiv_t : ‖e t‖ ≤ Real.sqrt (V t) / Real.sqrt (min c₁ c₂) :=
    (le_div_iff₀ hsqrt_min).mpr (by linarith)
  calc ‖e t‖ ≤ Real.sqrt (V t) / Real.sqrt (min c₁ c₂) := hdiv_t
    _ ≤ (Real.sqrt (V 0) * Real.exp (-ρ * t) +
          (c / ρ) * (1 - Real.exp (-ρ * t))) / Real.sqrt (min c₁ c₂) :=
        div_le_div_of_nonneg_right (hsqrt_bound t ht) hsqrt_min.le
    _ = (Real.sqrt (V 0) / Real.sqrt (min c₁ c₂)) * Real.exp (-ρ * t) +
          (c / ρ / Real.sqrt (min c₁ c₂)) * (1 - Real.exp (-ρ * t)) := by ring
    _ ≤ (Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖e 0‖) * Real.exp (-ρ * t) +
          ((max κ₁ κ₂ / min κ₁ κ₂) * (D / ρ)) * (1 - Real.exp (-ρ * t)) := by
        rw [hsteady]; gcongr

/-- **Nonlinear asymptotic ISS ultimate bound** for perturbed two-gene error dynamics
`(x - xd)'(t) = twoGeneClosedLoopField(xd(t), x(t)) + η(t)` with `‖η(t)‖ ≤ D` on `[0, ∞)`. -/
theorem twoGeneClosedLoopField_perturbed_limsup_le
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ D : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (hD : 0 ≤ D)
    {xd x η : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hη : ∀ t ≥ (0 : ℝ), ‖η t‖ ≤ D)
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s - xd s)
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd t) (x t) + η t) (Ici 0) t) :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t - xd t‖) ∧
      limsup (fun t ↦ ‖x t - xd t‖) atTop ≤
        (max κ₁ κ₂ / min κ₁ κ₂) *
          (D / globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)) := by
  let ρ : ℝ := globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)
  have hρ : 0 < ρ := globalRate_pos hα₁ hα₂ (by linarith)
  have hbound := twoGeneClosedLoopField_perturbed_norm_le hκ₁ hκ₂ hlam hα₁ hα₂ hglob hD hη he
  let C₀ : ℝ := Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖
  let Cinf : ℝ := (max κ₁ κ₂ / min κ₁ κ₂) * (D / ρ)
  let g : ℝ → ℝ := fun t ↦ C₀ * Real.exp (-ρ * t) + Cinf * (1 - Real.exp (-ρ * t))
  have hg_ev : ∀ᶠ t in atTop, ‖x t - xd t‖ ≤ g t :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound t ht
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hρ tendsto_id)
  have hg_lim : Tendsto g atTop (𝓝 Cinf) := by
    have h := (hexp_lim.const_mul C₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul Cinf)
    simpa only [g, mul_zero, sub_zero, mul_one, zero_add] using h
  have hbdd_ev : ∀ᶠ t in atTop, ‖x t - xd t‖ ≤ max C₀ Cinf := by
    filter_upwards [hg_ev, eventually_ge_atTop (0 : ℝ)] with t hgt ht
    have hexp_nn : 0 ≤ Real.exp (-ρ * t) := (Real.exp_pos _).le
    have h1exp : 0 ≤ 1 - Real.exp (-ρ * t) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) ht))
    calc ‖x t - xd t‖ ≤ g t := hgt
      _ ≤ max C₀ Cinf * Real.exp (-ρ * t) + max C₀ Cinf * (1 - Real.exp (-ρ * t)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) h1exp)
      _ = max C₀ Cinf := by ring
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t - xd t‖) :=
    isCoboundedUnder_le_of_eventually_le (l := atTop) (x := (0 : ℝ))
      (Eventually.of_forall fun t ↦ norm_nonneg (x t - xd t))
  exact ⟨⟨max C₀ Cinf, hbdd_ev⟩,
    (limsup_le_limsup hg_ev hcobdd hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq⟩

private lemma neg_ref_vel_norm_le {ν : ℝ} (hν0 : 0 ≤ ν) {xd' : EuclideanSpace ℝ (Fin 2)}
    (h : |xd' 0| ≤ ν ∧ |xd' 1| ≤ ν) : ‖-xd'‖ ≤ Real.sqrt 2 * ν := by
  rw [norm_neg]
  have hs0 : (xd' 0) ^ 2 ≤ ν ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hs1 : (xd' 1) ^ 2 ≤ ν ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.2 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
  linarith

/-- **Finite-time global tracking bound for time-varying references**: if `xd` is differentiable
on `[0, ∞)` with coordinate velocities bounded by `ν ≥ 0`, then the tracking error `x t - xd t`
along `LogisticGRN.twoGeneClosedLoopField` obeys an explicit affine-exponential ISS bound. -/
theorem twoGeneClosedLoopField_tracking_norm_le
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ ν : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (hν0 : 0 ≤ ν)
    {xd xd' x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xd (xd' t) (Ici 0) t)
    (hν : ∀ t ∈ Ici (0 : ℝ), |xd' t 0| ≤ ν ∧ |xd' t 1| ≤ ν)
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd t) (x t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ),
      ‖x t - xd t‖ ≤
        Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖ *
          Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t) +
        (Real.sqrt 2 / globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)) *
          (max κ₁ κ₂ / min κ₁ κ₂) * ν *
          (1 - Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t)) := by
  have hη : ∀ s ≥ (0 : ℝ), ‖-xd' s‖ ≤ Real.sqrt 2 * ν := fun s hs ↦
    neg_ref_vel_norm_le hν0 (hν s hs)
  have he : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ x u - xd u)
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd s) (x s) + -xd' s)
        (Ici 0) s := fun s hs ↦
    ((hx s hs).sub (hxd s hs)).congr_deriv (sub_eq_add_neg _ _)
  have hbound := twoGeneClosedLoopField_perturbed_norm_le hκ₁ hκ₂ hlam hα₁ hα₂ hglob
    (by positivity) hη he
  exact fun t ht ↦ (hbound t ht).trans_eq (by ring)

/-- **Global ultimate tracking bound (`limsup`) for time-varying references**: under bounded
reference velocity `‖xd'(t)‖_∞ ≤ ν`, the tracking error is globally bounded at `atTop` and
satisfies `limsup_{t → ∞} ‖x(t) - xd(t)‖ ≤ (√2 / ρ_glob) * (max κ₁ κ₂ / min κ₁ κ₂) * ν`. -/
theorem twoGeneClosedLoopField_tracking_limsup_le
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ ν : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (hν0 : 0 ≤ ν)
    {xd xd' x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xd (xd' t) (Ici 0) t)
    (hν : ∀ t ∈ Ici (0 : ℝ), |xd' t 0| ≤ ν ∧ |xd' t 1| ≤ ν)
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd t) (x t)) (Ici 0) t) :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t - xd t‖) ∧
      limsup (fun t ↦ ‖x t - xd t‖) atTop ≤
        (Real.sqrt 2 / globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)) *
          (max κ₁ κ₂ / min κ₁ κ₂) * ν := by
  have hη : ∀ s ≥ (0 : ℝ), ‖-xd' s‖ ≤ Real.sqrt 2 * ν := fun s hs ↦
    neg_ref_vel_norm_le hν0 (hν s hs)
  have he : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ x u - xd u)
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd s) (x s) + -xd' s)
        (Ici 0) s := fun s hs ↦
    ((hx s hs).sub (hxd s hs)).congr_deriv (sub_eq_add_neg _ _)
  obtain ⟨hbdd, hlim⟩ := twoGeneClosedLoopField_perturbed_limsup_le hκ₁ hκ₂ hlam hα₁ hα₂ hglob
    (by positivity) hη he
  exact ⟨hbdd, hlim.trans_eq (by ring)⟩

/-- Zero-velocity (`ν = 0`) specialization of reference tracking: when `xd' t = 0` on `[0, ∞)`,
the tracking bound recovers exact global exponential decay and `‖x t - xd t‖ → 0` as `t → ∞`. -/
theorem twoGeneClosedLoopField_tracking_zero_vel
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    {xd x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt xd 0 (Ici 0) t)
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ (xd t) (x t)) (Ici 0) t) :
    (∀ t ≥ (0 : ℝ),
      ‖x t - xd t‖ ≤
        Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖ *
          Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t)) ∧
      Tendsto (fun t ↦ ‖x t - xd t‖) atTop (𝓝 0) := by
  have hν : ∀ t ∈ Ici (0 : ℝ), |(0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ 0 ∧
      |(0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ 0 := fun _ _ ↦ by simp
  have hbound := twoGeneClosedLoopField_tracking_norm_le hκ₁ hκ₂ hlam hα₁ hα₂ hglob le_rfl
    (xd' := fun _ ↦ 0) hxd hν hx
  have hdecay : ∀ t ≥ (0 : ℝ),
      ‖x t - xd t‖ ≤
        Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖ *
          Real.exp (-globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4) * t) :=
    fun t ht ↦ by simpa using hbound t ht
  let ρ : ℝ := globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)
  have hρ : 0 < ρ := globalRate_pos hα₁ hα₂ (by linarith)
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hρ tendsto_id)
  have hrhs_lim : Tendsto
      (fun t : ℝ ↦ Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖ * Real.exp (-ρ * t))
      atTop (𝓝 0) := by
    simpa using hexp_lim.const_mul (Real.sqrt (max κ₁ κ₂ / min κ₁ κ₂) * ‖x 0 - xd 0‖)
  refine ⟨hdecay, squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono hdecay) hrhs_lim⟩

end ReferenceTracking

end LogisticGRN

end Papers.arxiv_2606_08798

end
