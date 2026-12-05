module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2603_19872.ClosedFriezeCorrespondence
public import Papers.arxiv_2603_19872.ContinuousFrieze
public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.ProjectiveCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Projective Curvature Reduction from Continuous 2-Friezes to Continuous Friezes

This module formalizes the closing subsection of Section 4 (`\label{sect:1stres}`, lines 556–695)
of Serge Tabachnikov's *On continuous 2-frieze patterns* (`arXiv:2603.19872v1`), establishing the
diffeomorphism-equivariant projective curvature reduction from continuous $\mathrm{SL}_3$-tilings
and continuous 2-friezes to continuous friezes, the bivariate PDE characterization of the reduced
continuous frieze, and the homogeneous power-curve Euler–Cauchy family together with its
Ptolemy–Plücker construction. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* **Projective curvature correspondence and Schwarzian diffeomorphism covariance**:
  `projCurvaturePotential`, `reparamUnimodularLift3`, `isUnimodularLift3_reparamUnimodularLift3`,
  `odeCoeffQ3_reparamUnimodularLift3`, `hillPotential_reparamFriezeLift`,
  `projCurvaturePotential_reparam_comm`,
  `hillPotential_reparamFriezeLift_eq_projCurvaturePotential`,
  `isClosedUnimodularLift3_reparamUnimodularLift3`,
  `closedUnimodularLift3_reparam_projCurvaturePotential`.
* **Differential equation for the reduced continuous frieze**:
  `IsContinuousSL3Tiling.det_col_zero_one_three_eq_zero`, `neg_sl3TilingCoeffQ_mul_det_eq_det`,
  `neg_sl3TilingCoeffQ_eq_det_div`, `hillPotential_liftOfFrieze_mul_eq`,
  `four_mul_partialXX_div_eq_neg_q`, `continuousFrieze_from_sl3Tiling_ode_mul`,
  `continuousFrieze_from_sl3Tiling_ode`, `closedContinuousFrieze_from_positiveTwoFrieze_ode`,
  `exists_joint_closedContinuousFrieze_positiveTwoFrieze`.
* **Euler–Cauchy power-curve example, sign-slip counterexample, sharp repair, and
  Ptolemy–Plücker frieze construction**:
  `eulerFriezeLift`, `eulerPowerFrieze`, `det2_deriv_eulerFriezeLift`, `proj_eulerFriezeLift`,
  `eulerGeneralFrieze_det2_and_ode`, `det2_eulerFriezeLift_eq_eulerPowerFrieze`,
  `eulerPowerFrieze_ode_and_frieze`, `eulerPowerFrieze_boundary`, `powerCurve_euler_ode`,
  `powerCurve_det3_odeCoeffQ3`, `powerCurve_frieze_ode_rhs`,
  `powerCurve_frieze_ode_sign_counterexample`, `powerCurve_discriminant_eq`,
  `powerCurve_discriminant_pos`, `powerCurve_repaired_frieze_ode`.

## Source correspondence

* `Draft5.tex`, Section 4 (`\label{sect:1stres}`, lines 556–695):
  * Projective curvature operator assignment (`\label{eq:difop3to2}`, lines 556–563):
    `projCurvaturePotential`, `reparamUnimodularLift3`, `odeCoeffQ3_reparamUnimodularLift3`,
    `hillPotential_reparamFriezeLift`, `projCurvaturePotential_reparam_comm`,
    `closedUnimodularLift3_reparam_projCurvaturePotential`.
  * Cramer elimination and reduced frieze PDE (`\label{lm:frfrom2fr}`, lines 564–639):
    `IsContinuousSL3Tiling.det_col_zero_one_three_eq_zero`, `neg_sl3TilingCoeffQ_eq_det_div`,
    `hillPotential_liftOfFrieze_mul_eq`, `four_mul_partialXX_div_eq_neg_q`,
    `continuousFrieze_from_sl3Tiling_ode_mul`, `continuousFrieze_from_sl3Tiling_ode`,
    `closedContinuousFrieze_from_positiveTwoFrieze_ode`.
  * Homogeneous power-curve family (`\label{ex:posers2}`, lines 643–694): `eulerFriezeLift`,
    `eulerPowerFrieze`, `det2_deriv_eulerFriezeLift`, `eulerGeneralFrieze_det2_and_ode`,
    `eulerPowerFrieze_boundary`, `powerCurve_euler_ode`, `powerCurve_det3_odeCoeffQ3`,
    `powerCurve_frieze_ode_sign_counterexample`, `powerCurve_discriminant_pos`,
    `powerCurve_repaired_frieze_ode`.

## Formalization Notes

* In `Draft5.tex` (`arXiv:2603.19872v1`), line 575 writes $\det(\Gamma, \Gamma'', \Gamma''') = -q$
  for $\Gamma''' + q \Gamma' + r \Gamma = 0$ with $\det(\Gamma, \Gamma', \Gamma'') = 1$, whereas
  expanding $\Gamma'''$ gives $\det(\Gamma, \Gamma'', \Gamma''') = +q$ (while Cramer's rule in line
  605, line 621, and `\label{lm:frfrom2fr}` itself are sign-exact). In `\label{ex:posers2}` (lines
  654–666), substituting $\det(\Gamma, \Gamma'', \Gamma''') = (ab + bc + ca - 2) / x^2$ as $-q$
  reverses the sign on the right-hand side of $H_{xx} / H$: at $(a, b, c) = (3/2, 1, 1/2)$ and
  $(x, y) = (1, 2)$, the quotient of `\label{lm:frfrom2fr}` equals $-3/16$ whereas the display
  $(ab + bc + ca - 2) / (4 x^2)$ equals $+3/16$ (`powerCurve_frieze_ode_sign_counterexample`).
  With the negated coefficient $(2 - (ab + bc + ca)) / (4 x^2)$, the characteristic discriminant is
  $3 - (ab + bc + ca) = ((a - b)^2 + (b - c)^2 + (c - a)^2) / 6 > 0$ for all pairwise distinct
  $a, b, c$ with $a + b + c = 3$, removing the extra assumption $ab + bc + ca > 1$
  (`powerCurve_discriminant_pos`, `powerCurve_repaired_frieze_ode`).
-/

public section

noncomputable section

open Filter Matrix Set
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. Projective Curvature Correspondence and Diffeomorphism Covariance (`eq:difop3to2`) -/

/-- Hill potential $k(x) = \frac{1}{4} q(x)$ assigned to a third-order differential operator
$d^3 + q(x) d + r(x) \mapsto d^2 + \frac{1}{4} q(x)$. -/
def projCurvaturePotential (q : ℝ → ℝ) (x : ℝ) : ℝ := (1 / 4 : ℝ) * q x

/-- Definitional unfolding of `projCurvaturePotential`. -/
theorem projCurvaturePotential_def (q : ℝ → ℝ) (x : ℝ) :
    projCurvaturePotential q x = (1 / 4 : ℝ) * q x := by rfl

/-- Evaluation of `projCurvaturePotential`. -/
@[simp, grind =]
theorem projCurvaturePotential_apply (q : ℝ → ℝ) (x : ℝ) :
    projCurvaturePotential q x = (1 / 4 : ℝ) * q x := by rfl

/-- Pullback $(\Phi'(x))^{-1} \Gamma(\Phi(x))$ of a unimodular curve lift $\Gamma : \mathbb{R} \to
\mathbb{R}^3$ by an orientation-preserving diffeomorphism $\Phi : \mathbb{R} \to \mathbb{R}$. -/
def reparamUnimodularLift3 (Γ : ℝ → Fin 3 → ℝ) (Φ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  (deriv Φ x)⁻¹ • Γ (Φ x)

/-- Definitional unfolding of `reparamUnimodularLift3`. -/
theorem reparamUnimodularLift3_def (Γ : ℝ → Fin 3 → ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    reparamUnimodularLift3 Γ Φ x = (deriv Φ x)⁻¹ • Γ (Φ x) := by rfl

/-- Evaluation of `reparamUnimodularLift3`. -/
@[simp, grind =]
theorem reparamUnimodularLift3_apply (Γ : ℝ → Fin 3 → ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    reparamUnimodularLift3 Γ Φ x = (deriv Φ x)⁻¹ • Γ (Φ x) := by rfl

private lemma schwarzian_eq_deriv3 (Φ : ℝ → ℝ) (x : ℝ) :
    Dynamics.schwarzian Φ x =
      deriv (deriv (deriv Φ)) x / deriv Φ x -
        (3 / 2 : ℝ) * (deriv (deriv Φ) x / deriv Φ x) ^ 2 := by
  rw [Dynamics.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_comp_vec {n : ℕ} {Γ : ℝ → Fin n → ℝ} {Φ : ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΦ : ContDiff ℝ ∞ Φ) (x : ℝ) :
    HasDerivAt (fun t ↦ Γ (Φ t)) (deriv Φ x • deriv Γ (Φ x)) x :=
  (hΓ.differentiable (by simp) (Φ x)).hasDerivAt.scomp x (hΦ.differentiable (by simp) x).hasDerivAt

private lemma deriv_smul_comp_vec {n : ℕ} {c : ℝ → ℝ} {Γ : ℝ → Fin n → ℝ} {Φ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hΓ : ContDiff ℝ ∞ Γ) (hΦ : ContDiff ℝ ∞ Φ) (x : ℝ) :
    deriv (fun t ↦ c t • Γ (Φ t)) x =
      deriv c x • Γ (Φ x) + (c x * deriv Φ x) • deriv Γ (Φ x) := by
  have hd := ((hc.differentiable (by simp) x).hasDerivAt.fun_smul (deriv_comp_vec hΓ hΦ x)).deriv
  rw [hd, smul_smul, add_comm]

private lemma deriv_inv_deriv {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x)
    (x : ℝ) :
    deriv (fun t ↦ (deriv Φ t)⁻¹) x = -deriv (deriv Φ) x / deriv Φ x ^ 2 := by
  have hΦ1 : HasDerivAt (fun t ↦ deriv Φ t) (deriv (deriv Φ) x) x := by
    simpa using ((hΦ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  exact (hΦ1.fun_inv (hpos x).ne').deriv

private lemma reparam3_first_two_derivs {Γ : ℝ → Fin 3 → ℝ} {Φ : ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x) :
    let w : ℝ → ℝ := fun t ↦ (deriv Φ t)⁻¹
    let α : ℝ → ℝ := fun t ↦ -deriv (deriv Φ) t / deriv Φ t
    (∀ x, deriv (reparamUnimodularLift3 Γ Φ) x = deriv w x • Γ (Φ x) + deriv Γ (Φ x)) ∧
    (∀ x, deriv (deriv (reparamUnimodularLift3 Γ Φ)) x =
      deriv (deriv w) x • Γ (Φ x) + α x • deriv Γ (Φ x) +
        deriv Φ x • deriv (deriv Γ) (Φ x)) := by
  intro w α
  have hw_sm : ContDiff ℝ ∞ w := (hΦ.iterate_deriv 1).inv fun t ↦ (hpos t).ne'
  have hd1 : ∀ x, deriv (reparamUnimodularLift3 Γ Φ) x = deriv w x • Γ (Φ x) + deriv Γ (Φ x) := by
    intro x
    rw [show reparamUnimodularLift3 Γ Φ = fun t ↦ w t • Γ (Φ t) from
      funext (reparamUnimodularLift3_apply Γ Φ), deriv_smul_comp_vec hw_sm hΓ hΦ x]
    have hmul : w x * deriv Φ x = 1 := inv_mul_cancel₀ (hpos x).ne'
    rw [hmul, one_smul]
  refine ⟨hd1, fun x ↦ ?_⟩
  rw [funext hd1]
  have hw1 : HasDerivAt (fun t ↦ deriv w t) (deriv (deriv w) x) x := by
    simpa using ((hw_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have hΓ1 : ContDiff ℝ ∞ (deriv Γ) := by simpa using hΓ.iterate_deriv 1
  have hd_left : HasDerivAt (fun t ↦ deriv w t • Γ (Φ t))
      (deriv w x • (deriv Φ x • deriv Γ (Φ x)) + deriv (deriv w) x • Γ (Φ x)) x :=
    hw1.fun_smul (deriv_comp_vec hΓ hΦ x)
  have hd_right : HasDerivAt (fun t ↦ deriv Γ (Φ t))
      (deriv Φ x • deriv (deriv Γ) (Φ x)) x :=
    deriv_comp_vec hΓ1 hΦ x
  rw [(hd_left.fun_add hd_right).deriv, smul_smul,
    add_comm ((deriv w x * deriv Φ x) • _) (deriv (deriv w) x • _)]
  have hα_eq : deriv w x * deriv Φ x = α x := by
    dsimp [w, α]
    rw [deriv_inv_deriv hΦ hpos x]
    field_simp [(hpos x).ne']
  rw [hα_eq]

/-- Orientation-preserving smooth diffeomorphisms preserve unimodular curve lifts in $\mathbb{R}^3$:
if $\det(\Gamma, \Gamma', \Gamma'') = 1$ and $\Phi' > 0$, then $(\Phi')^{-1} (\Gamma \circ \Phi)$
is a unimodular lift. -/
theorem isUnimodularLift3_reparamUnimodularLift3 {Γ : ℝ → Fin 3 → ℝ} {Φ : ℝ → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x) :
    IsUnimodularLift3 (reparamUnimodularLift3 Γ Φ) := by
  have hw_sm : ContDiff ℝ ∞ (fun t ↦ (deriv Φ t)⁻¹) :=
    (hΦ.iterate_deriv 1).inv fun t ↦ (hpos t).ne'
  obtain ⟨hd1, hd2⟩ := reparam3_first_two_derivs hΓ.contDiff hΦ hpos
  rw [isUnimodularLift3_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show reparamUnimodularLift3 Γ Φ = fun t ↦ (deriv Φ t)⁻¹ • Γ (Φ t) from
      funext (reparamUnimodularLift3_apply Γ Φ)]
    exact hw_sm.smul (hΓ.contDiff.comp hΦ)
  · rw [reparamUnimodularLift3_apply, hd1 x, hd2 x]
    simp only [det3_add_mid, det3_add_right, det3_smul_left, det3_smul_mid, det3_smul_right,
      det3_self_left, det3_self_right, det3_self_outer, mul_zero, add_zero, zero_add]
    rw [hΓ.det3_eq_one (Φ x), mul_one, mul_inv_cancel₀ (hpos x).ne']

private lemma schwarzian_aux_identities {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hpos : ∀ x, 0 < deriv Φ x) (x : ℝ) :
    let w : ℝ → ℝ := fun t ↦ (deriv Φ t)⁻¹
    let α : ℝ → ℝ := fun t ↦ -deriv (deriv Φ) t / deriv Φ t
    deriv α x = -deriv (deriv (deriv Φ)) x / deriv Φ x + α x ^ 2 ∧
      deriv (deriv w) x * deriv Φ x + deriv α x = -2 * Dynamics.schwarzian Φ x := by
  intro w α
  have hα_sm : ContDiff ℝ ∞ α :=
    (hΦ.iterate_deriv 2).neg.div (hΦ.iterate_deriv 1) fun t ↦ (hpos t).ne'
  have hΦ1 : HasDerivAt (fun t ↦ deriv Φ t) (deriv (deriv Φ) x) x := by
    simpa using ((hΦ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have hΦ2 : HasDerivAt (fun t ↦ deriv (deriv Φ) t) (deriv (deriv (deriv Φ)) x) x := by
    simpa using ((hΦ.iterate_deriv 2).differentiable (by simp) x).hasDerivAt
  have hdα : deriv α x = -deriv (deriv (deriv Φ)) x / deriv Φ x + α x ^ 2 := by
    have hd := (hΦ2.fun_neg.fun_div hΦ1 (hpos x).ne').deriv
    change deriv (fun t ↦ -deriv (deriv Φ) t / deriv Φ t) x = _
    rw [hd]; dsimp [α]; field_simp [(hpos x).ne']; ring
  refine ⟨hdα, ?_⟩
  have hdw_eq : deriv w = fun t ↦ α t / deriv Φ t := funext fun t ↦ by
    dsimp [w, α]; rw [deriv_inv_deriv hΦ hpos t]; field_simp [(hpos t).ne']
  have hddw : deriv (deriv w) x =
      (deriv α x * deriv Φ x - α x * deriv (deriv Φ) x) / deriv Φ x ^ 2 := by
    rw [hdw_eq]
    exact (((hα_sm.differentiable (by simp) x).hasDerivAt).fun_div hΦ1 (hpos x).ne').deriv
  rw [hddw, schwarzian_eq_deriv3]
  have hne : deriv Φ x ≠ 0 := (hpos x).ne'
  have hddw_mul : (deriv α x * deriv Φ x - α x * deriv (deriv Φ) x) / deriv Φ x ^ 2 * deriv Φ x =
      deriv α x + α x ^ 2 := by
    dsimp [α]; field_simp [hne]; ring
  rw [hddw_mul, hdα]; dsimp [α]; field_simp [hne]; ring

/-- Schwarzian transformation law for the third-order ODE coefficient `odeCoeffQ3` of a unimodular
lift in $\mathbb{R}^3$: under $x \mapsto \Phi(x)$ with $\Phi' > 0$,
$q_{\tilde{\Gamma}}(x) = (\Phi'(x))^2 q_{\Gamma}(\Phi(x)) + 2 S(\Phi)(x)$. -/
theorem odeCoeffQ3_reparamUnimodularLift3 {Γ : ℝ → Fin 3 → ℝ} {Φ : ℝ → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x) (x : ℝ) :
    odeCoeffQ3 (reparamUnimodularLift3 Γ Φ) x =
      deriv Φ x ^ 2 * odeCoeffQ3 Γ (Φ x) + 2 * Dynamics.schwarzian Φ x := by
  let w : ℝ → ℝ := fun t ↦ (deriv Φ t)⁻¹
  let α : ℝ → ℝ := fun t ↦ -deriv (deriv Φ) t / deriv Φ t
  have hw_sm : ContDiff ℝ ∞ w := (hΦ.iterate_deriv 1).inv fun t ↦ (hpos t).ne'
  have hα_sm : ContDiff ℝ ∞ α :=
    (hΦ.iterate_deriv 2).neg.div (hΦ.iterate_deriv 1) fun t ↦ (hpos t).ne'
  obtain ⟨_, hd2⟩ := reparam3_first_two_derivs hΓ.contDiff hΦ hpos
  have hd3 : deriv (deriv (deriv (reparamUnimodularLift3 Γ Φ))) x =
      (deriv (deriv (deriv w)) x - deriv Φ x ^ 2 * odeCoeffR3 Γ (Φ x)) • Γ (Φ x) +
        (deriv (deriv w) x * deriv Φ x + deriv α x - deriv Φ x ^ 2 * odeCoeffQ3 Γ (Φ x)) •
          deriv Γ (Φ x) := by
    rw [funext hd2]
    have hw2 : HasDerivAt (fun t ↦ deriv (deriv w) t) (deriv (deriv (deriv w)) x) x := by
      simpa using ((hw_sm.iterate_deriv 2).differentiable (by simp) x).hasDerivAt
    have hΓ1 : ContDiff ℝ ∞ (deriv Γ) := by simpa using hΓ.contDiff.iterate_deriv 1
    have hΓ2 : ContDiff ℝ ∞ (deriv (deriv Γ)) := by simpa using hΓ.contDiff.iterate_deriv 2
    have hΦ1 : HasDerivAt (fun t ↦ deriv Φ t) (deriv (deriv Φ) x) x := by
      simpa using ((hΦ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
    have t1 : HasDerivAt (fun t ↦ deriv (deriv w) t • Γ (Φ t))
        (deriv (deriv w) x • (deriv Φ x • deriv Γ (Φ x)) +
          deriv (deriv (deriv w)) x • Γ (Φ x)) x :=
      hw2.fun_smul (deriv_comp_vec hΓ.contDiff hΦ x)
    have t2 : HasDerivAt (fun t ↦ α t • deriv Γ (Φ t))
        (α x • (deriv Φ x • deriv (deriv Γ) (Φ x)) + deriv α x • deriv Γ (Φ x)) x :=
      ((hα_sm.differentiable (by simp) x).hasDerivAt).fun_smul (deriv_comp_vec hΓ1 hΦ x)
    have t3 : HasDerivAt (fun t ↦ deriv Φ t • deriv (deriv Γ) (Φ t))
        (deriv Φ x • (deriv Φ x • deriv (deriv (deriv Γ)) (Φ x)) +
          deriv (deriv Φ) x • deriv (deriv Γ) (Φ x)) x :=
      hΦ1.fun_smul (deriv_comp_vec hΓ2 hΦ x)
    rw [((t1.fun_add t2).fun_add t3).deriv]
    have hode := hΓ.ode_eq_zero (Φ x)
    have hΓ3 : deriv (deriv (deriv Γ)) (Φ x) =
        -(odeCoeffQ3 Γ (Φ x) • deriv Γ (Φ x) + odeCoeffR3 Γ (Φ x) • Γ (Φ x)) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode)
    have hα_cancel : α x * deriv Φ x + deriv (deriv Φ) x = 0 := by
      dsimp [α]; field_simp [(hpos x).ne']; ring
    rw [hΓ3]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (deriv (deriv Γ) (Φ x) i) * hα_cancel
  rw [odeCoeffQ3_def, reparamUnimodularLift3_apply, hd2 x, hd3]
  simp only [det3_add_mid, det3_add_right, det3_smul_left, det3_smul_mid, det3_smul_right,
    det3_self_left, det3_self_right, det3_self_outer, mul_zero, add_zero, zero_add]
  rw [det3_swap_right, hΓ.det3_eq_one (Φ x)]
  have hw_cancel : (deriv Φ x)⁻¹ * deriv Φ x = 1 := inv_mul_cancel₀ (hpos x).ne'
  obtain ⟨_, hsch⟩ := schwarzian_aux_identities hΦ hpos x
  dsimp only [w, α] at hsch ⊢
  linear_combination
    -(deriv (deriv w) x * deriv Φ x + deriv α x - deriv Φ x ^ 2 * odeCoeffQ3 Γ (Φ x)) * hw_cancel -
      hsch

private lemma hill_eq_of_det2_eq_one {Ψ : ℝ → Fin 2 → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hdet : ∀ x, det2 (Ψ x) (deriv Ψ x) = 1) (x : ℝ) :
    deriv (deriv Ψ) x = -(hillPotential Ψ x) • Ψ x := by
  have h1 := (hΨ.differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (deriv Ψ) (deriv (deriv Ψ) x) x :=
    ((hΨ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
  have hc : HasDerivAt (fun t ↦ det2 (Ψ t) (deriv Ψ t)) 0 x := by
    rw [funext hdet]; exact hasDerivAt_const x 1
  have hdet0 : det2 (Ψ x) (deriv (deriv Ψ) x) = 0 := by
    have hu := (hasDerivAt_det2 h1 h2).unique hc; rwa [det2_self, zero_add] at hu
  rw [eq_smul_add_smul_of_det2_eq_one (hdet x) (w := deriv (deriv Ψ) x),
    hdet0, zero_smul, add_zero, det2_swap, hillPotential_apply, neg_smul]

/-- Schwarzian transformation law for the Hill potential of a planar unimodular lift $\Psi :
\mathbb{R} \to \mathbb{R}^2$ ($\det(\Psi, \Psi') = 1$): under `reparamFriezeLift Ψ Φ` with
$\Phi' > 0$, $k_{\tilde{\Psi}}(x) = (\Phi'(x))^2 k_{\Psi}(\Phi(x)) + \frac{1}{2} S(\Phi)(x)$. -/
theorem hillPotential_reparamFriezeLift {Ψ : ℝ → Fin 2 → ℝ} {Φ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hdet : ∀ x, det2 (Ψ x) (deriv Ψ x) = 1)
    (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x) (x : ℝ) :
    hillPotential (reparamFriezeLift Ψ Φ) x =
      deriv Φ x ^ 2 * hillPotential Ψ (Φ x) + (1 / 2 : ℝ) * Dynamics.schwarzian Φ x := by
  let u : ℝ → ℝ := fun t ↦ (deriv Φ t) ^ (-(1 / 2 : ℝ))
  let α : ℝ → ℝ := fun t ↦ -deriv (deriv Φ) t / deriv Φ t
  have hu_sm : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr fun t ↦
    (Real.contDiffAt_rpow_const_of_ne (hpos t).ne').comp t (hΦ.iterate_deriv 1).contDiffAt
  have hα_sm : ContDiff ℝ ∞ α :=
    (hΦ.iterate_deriv 2).neg.div (hΦ.iterate_deriv 1) fun t ↦ (hpos t).ne'
  have hdu_eq : deriv u = fun t ↦ (1 / 2 : ℝ) * α t * u t := funext fun t ↦ by
    have hΦ1 : HasDerivAt (fun s ↦ deriv Φ s) (deriv (deriv Φ) t) t := by
      simpa using ((hΦ.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun s ↦ (deriv Φ s) ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * deriv Φ t ^ (-(1 / 2 : ℝ) - 1) * deriv (deriv Φ) t) t :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hpos t).ne')).comp t hΦ1
    change deriv (fun s ↦ (deriv Φ s) ^ (-(1 / 2 : ℝ))) t = _
    rw [hd.deriv]
    have hrpow : deriv Φ t ^ (-(1 / 2 : ℝ) - 1) = u t / deriv Φ t := by
      rw [Real.rpow_sub (hpos t), Real.rpow_one]
    rw [hrpow]; dsimp [α]; field_simp [(hpos t).ne']
  have hddu : deriv (deriv u) x = (-(1 / 2 : ℝ) * Dynamics.schwarzian Φ x) * u x := by
    rw [hdu_eq]
    have hd := ((((hα_sm.differentiable (by simp) x).hasDerivAt.const_mul (1 / 2 : ℝ)).fun_mul
      ((hu_sm.differentiable (by simp) x).hasDerivAt)).deriv)
    change deriv (fun t ↦ (1 / 2 : ℝ) * α t * u t) x = _
    rw [hd, hdu_eq]
    obtain ⟨hdα, _⟩ := schwarzian_aux_identities hΦ hpos x
    dsimp only [α] at hdα ⊢
    rw [hdα, schwarzian_eq_deriv3]; ring
  have hd1 : ∀ t, deriv (reparamFriezeLift Ψ Φ) t =
      deriv u t • Ψ (Φ t) + (u t * deriv Φ t) • deriv Ψ (Φ t) := fun t ↦ by
    rw [reparamFriezeLift_def]; exact deriv_smul_comp_vec hu_sm hΨ hΦ t
  have hu_sq : u x * u x * deriv Φ x = 1 := by
    have hmul : u x * u x = (deriv Φ x)⁻¹ := by
      dsimp [u]
      rw [← Real.rpow_add (hpos x), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
        Real.rpow_neg_one]
    rw [hmul, inv_mul_cancel₀ (hpos x).ne']
  have hd2 : deriv (deriv (reparamFriezeLift Ψ Φ)) x =
      (-(deriv Φ x ^ 2 * hillPotential Ψ (Φ x) + (1 / 2 : ℝ) * Dynamics.schwarzian Φ x) * u x) •
        Ψ (Φ x) := by
    rw [funext hd1]
    have hu1 : HasDerivAt (fun t ↦ deriv u t) (deriv (deriv u) x) x := by
      simpa using ((hu_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
    have hΨ1 : ContDiff ℝ ∞ (deriv Ψ) := by simpa using hΨ.iterate_deriv 1
    have t1 : HasDerivAt (fun t ↦ deriv u t • Ψ (Φ t))
        (deriv u x • (deriv Φ x • deriv Ψ (Φ x)) + deriv (deriv u) x • Ψ (Φ x)) x :=
      hu1.fun_smul (deriv_comp_vec hΨ hΦ x)
    have hud_sm : ContDiff ℝ ∞ (fun t ↦ u t * deriv Φ t) := hu_sm.mul (hΦ.iterate_deriv 1)
    have t2 : HasDerivAt (fun t ↦ (u t * deriv Φ t) • deriv Ψ (Φ t))
        ((u x * deriv Φ x) • (deriv Φ x • deriv (deriv Ψ) (Φ x)) +
          deriv (fun t ↦ u t * deriv Φ t) x • deriv Ψ (Φ x)) x :=
      ((hud_sm.differentiable (by simp) x).hasDerivAt).fun_smul (deriv_comp_vec hΨ1 hΦ x)
    have hud_der : deriv (fun t ↦ u t * deriv Φ t) x =
        deriv u x * deriv Φ x + u x * deriv (deriv Φ) x :=
      (((hu_sm.differentiable (by simp) x).hasDerivAt).fun_mul
        (((hΦ.iterate_deriv 1).differentiable (by simp) x).hasDerivAt)).deriv
    have hmid_zero : 2 * deriv u x * deriv Φ x + u x * deriv (deriv Φ) x = 0 := by
      rw [hdu_eq]; dsimp only [α]; field_simp [(hpos x).ne']; ring
    rw [(t1.fun_add t2).deriv, hud_der, hill_eq_of_det2_eq_one hΨ hdet (Φ x), hddu]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (deriv Ψ (Φ x) i) * hmid_zero
  rw [hillPotential_apply, hd1 x, hd2]
  simp only [det2_add_left, det2_smul_left, det2_smul_right, det2_self, mul_zero, zero_add]
  rw [det2_swap, hdet (Φ x)]
  linear_combination
    (deriv Φ x ^ 2 * hillPotential Ψ (Φ x) + (1 / 2 : ℝ) * Dynamics.schwarzian Φ x) * hu_sq

/-- **Diffeomorphism covariance of the projective curvature correspondence (`eq:difop3to2`)**:
for a unimodular lift $\Gamma$ in $\mathbb{R}^3$ and smooth $\Phi$ with $\Phi' > 0$,
$\frac{1}{4} q_{\tilde{\Gamma}}(x) = (\Phi'(x))^2 (\frac{1}{4} q_{\Gamma}(\Phi(x))) +
\frac{1}{2} S(\Phi)(x)$. -/
theorem projCurvaturePotential_reparam_comm {Γ : ℝ → Fin 3 → ℝ} {Φ : ℝ → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x) (x : ℝ) :
    projCurvaturePotential (odeCoeffQ3 (reparamUnimodularLift3 Γ Φ)) x =
      deriv Φ x ^ 2 * projCurvaturePotential (odeCoeffQ3 Γ) (Φ x) +
        (1 / 2 : ℝ) * Dynamics.schwarzian Φ x := by
  rw [projCurvaturePotential_apply, projCurvaturePotential_apply,
    odeCoeffQ3_reparamUnimodularLift3 hΓ hΦ hpos x]
  ring

/-- **Diffeomorphism equivariance of `eq:difop3to2` on curve lifts**: if a planar unimodular lift
$\Psi$ corresponds to a spatial unimodular lift $\Gamma$ via
$k_{\Psi} = \frac{1}{4} q_{\Gamma}$, then their reparameterizations by $\Phi$ ($\Phi' > 0$) also
correspond via $k_{\tilde{\Psi}} = \frac{1}{4} q_{\tilde{\Gamma}}$. -/
theorem hillPotential_reparamFriezeLift_eq_projCurvaturePotential
    {Γ : ℝ → Fin 3 → ℝ} {Ψ : ℝ → Fin 2 → ℝ} {Φ : ℝ → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hdet : ∀ x, det2 (Ψ x) (deriv Ψ x) = 1)
    (hcorr : hillPotential Ψ = projCurvaturePotential (odeCoeffQ3 Γ))
    (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ x, 0 < deriv Φ x) :
    hillPotential (reparamFriezeLift Ψ Φ) =
      projCurvaturePotential (odeCoeffQ3 (reparamUnimodularLift3 Γ Φ)) := by
  funext x
  rw [hillPotential_reparamFriezeLift hΨ hdet hΦ hpos x,
    projCurvaturePotential_reparam_comm hΓ hΦ hpos x, hcorr]

/-- Reparameterization by an orientation-preserving circle diffeomorphism lift ($\Phi(x + T) =
\Phi(x) + T$, $\Phi' > 0$) preserves closed unimodular lifts in $\mathbb{R}^3$. -/
theorem isClosedUnimodularLift3_reparamUnimodularLift3 {T : ℝ} {Γ : ℝ → Fin 3 → ℝ} {Φ : ℝ → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hΦ : ContDiff ℝ ∞ Φ)
    (hper : ∀ x, Φ (x + T) = Φ x + T) (hpos : ∀ x, 0 < deriv Φ x) :
    IsClosedUnimodularLift3 T (reparamUnimodularLift3 Γ Φ) := by
  have hd_per : ∀ x, deriv Φ (x + T) = deriv Φ x := fun x ↦ by
    rw [← deriv_comp_add_const Φ T x, funext hper, deriv_add_const]
  rw [isClosedUnimodularLift3_iff]
  exact ⟨hΓ.period_pos, isUnimodularLift3_reparamUnimodularLift3 hΓ.isUnimodularLift3 hΦ hpos,
    fun x ↦ by simp only [reparamUnimodularLift3_apply, hd_per x, hper x, hΓ.periodic (Φ x)]⟩

/-- Closed-curve diffeomorphism equivariance of `eq:difop3to2` on `AddCircle T`: any
orientation-preserving circle diffeomorphism $\varphi \in \mathrm{Diff}_+(S^1_T)$ admits a smooth
lift $\Phi$ pulling back both a closed spatial unimodular lift $\Gamma$ (lifting $\gamma \circ
\varphi$) and any corresponding closed frieze lift $\Psi$ while preserving
$k_{\tilde{\Psi}} = \frac{1}{4} q_{\tilde{\Gamma}}$. -/
theorem closedUnimodularLift3_reparam_projCurvaturePotential {T : ℝ} [Fact (0 < T)]
    {φ : TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞} (hφ : IsOrientationPreservingCircleDiff φ)
    {Γ : ℝ → Fin 3 → ℝ} (hΓ : IsClosedUnimodularLift3 T Γ)
    {Ψ : ℝ → Fin 2 → ℝ} (hΨ : IsFriezeCurveLift T Ψ)
    (hcorr : hillPotential Ψ = projCurvaturePotential (odeCoeffQ3 Γ)) :
    ∃ (Φ : ℝ → ℝ) (hΓ' : IsClosedUnimodularLift3 T (reparamUnimodularLift3 Γ Φ)),
      IsFriezeCurveLift T (reparamFriezeLift Ψ Φ) ∧
      (∀ x : ℝ, projCurve3OfClosedLift T (reparamUnimodularLift3 Γ Φ) hΓ' (x : AddCircle T) =
        projCurve3OfClosedLift T Γ hΓ (φ (x : AddCircle T))) ∧
      hillPotential (reparamFriezeLift Ψ Φ) =
        projCurvaturePotential (odeCoeffQ3 (reparamUnimodularLift3 Γ Φ)) := by
  obtain ⟨Φ, hΦ, hlift, hper, hpos⟩ := (isOrientationPreservingCircleDiff_iff φ).mp hφ
  have hΓ' := isClosedUnimodularLift3_reparamUnimodularLift3 hΓ hΦ hper hpos
  refine ⟨Φ, hΓ', hΨ.reparam hΦ hper hpos, fun x ↦ ?_,
    hillPotential_reparamFriezeLift_eq_projCurvaturePotential hΓ.isUnimodularLift3 hΨ.contDiff
      hΨ.det2_deriv hcorr hΦ hpos⟩
  rw [projCurve3OfClosedLift_coe, hlift x, projCurve3OfClosedLift_coe,
    Projectivization.mk_eq_mk_iff']
  exact ⟨(deriv Φ x)⁻¹, (reparamUnimodularLift3_apply Γ Φ x).symm⟩

/-! ### 2. Reduced Continuous Frieze Differential Equation (`\label{lm:frfrom2fr}`) -/

/-- Vanishing of the third-derivative $3 \times 3$ Wronskian minor
$\det \begin{pmatrix} F & F_x & F_{xxx} \\ F_y & F_{xy} & F_{xxxy} \\
F_{yy} & F_{xyy} & F_{xxxyy} \end{pmatrix} = 0$ for any continuous $\mathrm{SL}_3$-tiling $F$. -/
theorem IsContinuousSL3Tiling.det_col_zero_one_three_eq_zero {F : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) (p : ℝ × ℝ) :
    (Matrix.of ![![F p, partialX F p, iterPartial 3 0 F p],
      ![partialY F p, partialX (partialY F) p, iterPartial 3 1 F p],
      ![partialY (partialY F) p, iterPartial 1 2 F p, iterPartial 3 2 F p]]).det = 0 := by
  have h0 := iterPartial_three_add_sl3TilingCoeff_eq_zero hF 0 p
  have h1 := iterPartial_three_add_sl3TilingCoeff_eq_zero hF 1 p
  have h2 := iterPartial_three_add_sl3TilingCoeff_eq_zero hF 2 p
  simp only [iterPartial_zero_zero, iterPartial_zero_succ, iterPartial_succ_left] at h0 h1 h2 ⊢
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  linear_combination
    (partialY F p * partialX (partialY (partialY F)) p -
        partialX (partialY F) p * partialY (partialY F) p) * h0 -
      (F p * partialX (partialY (partialY F)) p -
        partialX F p * partialY (partialY F) p) * h1 +
      (F p * partialX (partialY F) p - partialX F p * partialY F p) * h2

/-- Division-free Cramer identity for $-q(x)$ on any continuous $\mathrm{SL}_3$-tiling $F$:
$-q(p) \det \begin{pmatrix} F & F_x \\ F_y & F_{xy} \end{pmatrix} =
\det \begin{pmatrix} F & F_{xxx} \\ F_y & F_{xxxy} \end{pmatrix}$. -/
theorem neg_sl3TilingCoeffQ_mul_det_eq_det {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    (p : ℝ × ℝ) :
    -sl3TilingCoeffQ F p *
        (Matrix.of ![![F p, partialX F p], ![partialY F p, partialX (partialY F) p]]).det =
      (Matrix.of ![![F p, iterPartial 3 0 F p], ![partialY F p, iterPartial 3 1 F p]]).det := by
  have hmul := sl3TilingCoeffQ_mul_twoFriezePartner hF p
  rw [twoFriezePartner_def] at hmul
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Cramer quotient formula for $-q(x)$ on a continuous $\mathrm{SL}_3$-tiling $F$ wherever
$\mathcal{P}(F)(p) = F F_{xy} - F_x F_y \ne 0$. -/
theorem neg_sl3TilingCoeffQ_eq_det_div {F : ℝ × ℝ → ℝ} (hF : IsContinuousSL3Tiling F)
    {p : ℝ × ℝ} (hG : twoFriezePartner F p ≠ 0) :
    -sl3TilingCoeffQ F p =
      (Matrix.of ![![F p, iterPartial 3 0 F p], ![partialY F p, iterPartial 3 1 F p]]).det /
        (Matrix.of ![![F p, partialX F p], ![partialY F p, partialX (partialY F) p]]).det := by
  have hdet_eq : (Matrix.of ![![F p, partialX F p],
      ![partialY F p, partialX (partialY F) p]]).det = twoFriezePartner F p := by
    rw [Matrix.det_fin_two_of, twoFriezePartner_def]
  rw [eq_div_iff (hdet_eq ▸ hG)]
  exact neg_sl3TilingCoeffQ_mul_det_eq_det hF p

/-- Every local continuous frieze $H$ satisfies $H_{xx}(x, y) = -k(x) H(x, y)$ where
$k = \mathrm{hillPotential}(\mathrm{liftOfFrieze}\, H)$. -/
theorem hillPotential_liftOfFrieze_mul_eq {H : ℝ × ℝ → ℝ} (hH : IsContinuousFrieze H)
    (x y : ℝ) :
    partialX (partialX H) (x, y) = -hillPotential (liftOfFrieze H) x * H (x, y) := by
  obtain ⟨hsm, hode, _⟩ := (isContinuousFrieze_iff H).mp hH
  have hΨ_sm : ContDiff ℝ ∞ (liftOfFrieze H) := by
    rw [liftOfFrieze_def, contDiff_pi]; intro i; fin_cases i
    · exact hsm.comp (contDiff_id.prodMk contDiff_const)
    · exact (contDiff_partialY hsm).comp (contDiff_id.prodMk contDiff_const)
  have hΨ_det : ∀ t, det2 (liftOfFrieze H t) (deriv (liftOfFrieze H) t) = 1 := fun t ↦ by
    have hd0 : deriv (fun s ↦ liftOfFrieze H s 0) t = deriv (liftOfFrieze H) t 0 :=
      ((hasDerivAt_pi.mp (hΨ_sm.differentiable (by simp) t).hasDerivAt) 0).deriv
    have hd1 : deriv (fun s ↦ liftOfFrieze H s 1) t = deriv (liftOfFrieze H) t 1 :=
      ((hasDerivAt_pi.mp (hΨ_sm.differentiable (by simp) t).hasDerivAt) 1).deriv
    have hX0 : deriv (fun s ↦ H (s, 0)) t = partialX H (t, 0) := (partialX_def H (t, 0)).symm
    have hX1 : deriv (fun s ↦ partialY H (s, 0)) t = partialX (partialY H) (t, 0) :=
      (partialX_def (partialY H) (t, 0)).symm
    rw [det2_apply, ← hd0, ← hd1]
    simp only [liftOfFrieze_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hX0, hX1]
    linarith [hode t 0]
  have hH_slice : ∀ t, H (t, y) = det2 (liftOfFrieze H t) (liftOfFrieze H y) := fun t ↦
    (friezeOfLift_liftOfFrieze hH (t, y)).symm.trans (friezeOfLift_apply (liftOfFrieze H) (t, y))
  have hdX : ∀ t, partialX H (t, y) = det2 (deriv (liftOfFrieze H) t) (liftOfFrieze H y) :=
    fun t ↦ by
      rw [partialX_def, show (fun s ↦ H (s, (t, y).2)) =
        fun s ↦ det2 (liftOfFrieze H s) (liftOfFrieze H y) from funext hH_slice]
      have hd := (hasDerivAt_det2 ((hΨ_sm.differentiable (by simp) t).hasDerivAt)
        (hasDerivAt_const t (liftOfFrieze H y))).deriv
      rw [hd, det2_zero_right, add_zero]
  have hddX : partialX (partialX H) (x, y) =
      det2 (deriv (deriv (liftOfFrieze H)) x) (liftOfFrieze H y) := by
    rw [partialX_def, show (fun t ↦ partialX H (t, (x, y).2)) =
      fun t ↦ det2 (deriv (liftOfFrieze H) t) (liftOfFrieze H y) from funext hdX]
    have hΨ1 : HasDerivAt (deriv (liftOfFrieze H)) (deriv (deriv (liftOfFrieze H)) x) x :=
      ((hΨ_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
    have hd := (hasDerivAt_det2 hΨ1 (hasDerivAt_const x (liftOfFrieze H y))).deriv
    rw [hd, det2_zero_right, add_zero]
  rw [hddX, hill_eq_of_det2_eq_one hΨ_sm hΨ_det x, det2_smul_left,
    ← friezeOfLift_apply (liftOfFrieze H) (x, y), friezeOfLift_liftOfFrieze hH (x, y)]

/-- Quotient relation $q(x) = -4 H_{xx}(x, y) / H(x, y)$ for a continuous frieze $H$ whose Hill
potential corresponds to $q$ via `projCurvaturePotential` wherever $H(x, y) \ne 0$. -/
theorem four_mul_partialXX_div_eq_neg_q {H : ℝ × ℝ → ℝ} (hH : IsContinuousFrieze H)
    {q : ℝ → ℝ} {x y : ℝ}
    (hcorr : hillPotential (liftOfFrieze H) x = projCurvaturePotential q x)
    (hH_ne : H (x, y) ≠ 0) :
    q x = -4 * (partialX (partialX H) (x, y) / H (x, y)) := by
  have hmul := hillPotential_liftOfFrieze_mul_eq hH x y
  rw [hcorr, projCurvaturePotential_apply] at hmul
  field_simp [hH_ne]
  linarith

/-- **Division-free bivariate ODE for the reduced continuous frieze (`\label{lm:frfrom2fr}`)**:
for a continuous $\mathrm{SL}_3$-tiling $F$ and a continuous frieze $H$ linked by
`eq:difop3to2`, $4 H_{xx} \det \begin{pmatrix} F & F_x \\ F_y & F_{xy} \end{pmatrix} =
H \det \begin{pmatrix} F & F_{xxx} \\ F_y & F_{xxxy} \end{pmatrix}$ everywhere on $\mathbb{R}^2$. -/
theorem continuousFrieze_from_sl3Tiling_ode_mul {F H : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) (hH : IsContinuousFrieze H)
    (hcorr : ∀ x, hillPotential (liftOfFrieze H) x =
      projCurvaturePotential (fun t ↦ sl3TilingCoeffQ F (t, 0)) x)
    (x y : ℝ) :
    4 * partialX (partialX H) (x, y) *
        (Matrix.of ![![F (x, y), partialX F (x, y)],
          ![partialY F (x, y), partialX (partialY F) (x, y)]]).det =
      H (x, y) *
        (Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
          ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det := by
  have hH_ode := hillPotential_liftOfFrieze_mul_eq hH x y
  rw [hcorr x, projCurvaturePotential_apply, sl3TilingCoeffQ_eq_of_fst hF x 0 y] at hH_ode
  have hF_ode := neg_sl3TilingCoeffQ_mul_det_eq_det hF (x, y)
  linear_combination
    4 * (Matrix.of ![![F (x, y), partialX F (x, y)],
          ![partialY F (x, y), partialX (partialY F) (x, y)]]).det * hH_ode +
      H (x, y) * hF_ode

/-- **Differential equation for the reduced continuous frieze (`\label{lm:frfrom2fr}`, quotient
form)**: wherever $H(x, y) \ne 0$ and $\mathcal{P}(F)(x, y) \ne 0$,
$\frac{H_{xx}}{H} = \frac{1}{4} \frac{\det \begin{pmatrix} F & F_{xxx} \\ F_y & F_{xxxy}
\end{pmatrix}}{\det \begin{pmatrix} F & F_x \\ F_y & F_{xy} \end{pmatrix}}$. -/
theorem continuousFrieze_from_sl3Tiling_ode {F H : ℝ × ℝ → ℝ}
    (hF : IsContinuousSL3Tiling F) (hH : IsContinuousFrieze H)
    (hcorr : ∀ x, hillPotential (liftOfFrieze H) x =
      projCurvaturePotential (fun t ↦ sl3TilingCoeffQ F (t, 0)) x)
    {x y : ℝ} (hH_ne : H (x, y) ≠ 0) (hG_ne : twoFriezePartner F (x, y) ≠ 0) :
    partialX (partialX H) (x, y) / H (x, y) =
      (1 / 4 : ℝ) *
        ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
            ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
          (Matrix.of ![![F (x, y), partialX F (x, y)],
            ![partialY F (x, y), partialX (partialY F) (x, y)]]).det) := by
  have hdet_eq : (Matrix.of ![![F (x, y), partialX F (x, y)],
      ![partialY F (x, y), partialX (partialY F) (x, y)]]).det = twoFriezePartner F (x, y) := by
    rw [Matrix.det_fin_two_of, twoFriezePartner_def]
  have hdet_ne : (Matrix.of ![![F (x, y), partialX F (x, y)],
      ![partialY F (x, y), partialX (partialY F) (x, y)]]).det ≠ 0 := hdet_eq ▸ hG_ne
  have hmul := continuousFrieze_from_sl3Tiling_ode_mul hF hH hcorr x y
  field_simp [hH_ne, hdet_ne]
  linarith

/-- **Open-band specialization of `\label{lm:frfrom2fr}` for positive closed 2-friezes**:
for a positive closed continuous 2-frieze $(F, G)$ of period $T$ and a closed continuous frieze
$H$ of period $T$ linked by `eq:difop3to2`, the quotient equation holds unconditionally on the
open band $x < y < x + T$ (with both denominators strictly positive). -/
theorem closedContinuousFrieze_from_positiveTwoFrieze_ode {T : ℝ} {F G H : ℝ × ℝ → ℝ}
    (hFG : IsPositiveClosedContinuousTwoFrieze T F G)
    (hH : IsClosedContinuousFrieze T H)
    (hcorr : ∀ x, hillPotential (liftOfFrieze H) x =
      projCurvaturePotential (fun t ↦ sl3TilingCoeffQ F (t, 0)) x)
    {x y : ℝ} (hxy : x < y) (hyT : y < x + T) :
    0 < H (x, y) ∧
      0 < (Matrix.of ![![F (x, y), partialX F (x, y)],
            ![partialY F (x, y), partialX (partialY F) (x, y)]]).det ∧
      partialX (partialX H) (x, y) / H (x, y) =
        (1 / 4 : ℝ) *
          ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
              ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
            (Matrix.of ![![F (x, y), partialX F (x, y)],
              ![partialY F (x, y), partialX (partialY F) (x, y)]]).det) := by
  obtain ⟨-, -, -, -, hH_pos_band, -⟩ := (isClosedContinuousFrieze_iff T H).mp hH
  obtain ⟨hFG_cl, -, hG_pos_band⟩ := (isPositiveClosedContinuousTwoFrieze_iff T F G).mp hFG
  obtain ⟨-, hFG_tf, -, -, -, -⟩ := (isClosedContinuousTwoFrieze_iff T F G).mp hFG_cl
  obtain ⟨-, -, hG_eq_all, -⟩ := (isContinuousTwoFrieze_iff F G).mp hFG_tf
  have hH_pos : 0 < H (x, y) := hH_pos_band x y hxy hyT
  have hG_pos : 0 < G (x, y) := hG_pos_band x y hxy hyT
  have hG_eq : G (x, y) = twoFriezePartner F (x, y) := hG_eq_all (x, y)
  have hdet_eq : (Matrix.of ![![F (x, y), partialX F (x, y)],
      ![partialY F (x, y), partialX (partialY F) (x, y)]]).det = twoFriezePartner F (x, y) := by
    rw [Matrix.det_fin_two_of, twoFriezePartner_def]
  refine ⟨hH_pos, by rwa [hdet_eq, ← hG_eq], ?_⟩
  exact continuousFrieze_from_sl3Tiling_ode hFG.isContinuousSL3Tiling.1 hH.isContinuousFrieze
    hcorr hH_pos.ne' (hG_eq ▸ hG_pos.ne')

/-- Joint non-vacuity witness for `closedContinuousFrieze_from_positiveTwoFrieze_ode`: at period
$T = 2\pi$, `cosineTwoFrieze` ($1 - \cos(x - y)$) and $H(x, y) = 2 \sin((y - x) / 2)$ jointly
satisfy `IsPositiveClosedContinuousTwoFrieze`, `IsClosedContinuousFrieze`, and the projective
curvature correspondence $k_H(x) = \frac{1}{4} q_F(x) = \frac{1}{4}$. -/
theorem exists_joint_closedContinuousFrieze_positiveTwoFrieze :
    ∃ (T : ℝ) (F G H : ℝ × ℝ → ℝ),
      IsPositiveClosedContinuousTwoFrieze T F G ∧
      IsClosedContinuousFrieze T H ∧
      ∀ x, hillPotential (liftOfFrieze H) x =
        projCurvaturePotential (fun t ↦ sl3TilingCoeffQ F (t, 0)) x := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by positivity
  let H : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.sin ((p.2 - p.1) / 2)
  have hH_eq : H = friezeOfLift (trigLift T) := by
    funext ⟨x, y⟩
    rw [friezeOfLift_apply, trigLift_apply, trigLift_apply, det2_smul_left, det2_smul_right,
      det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv : Real.pi / T = 1 / 2 := by dsimp [T]; field_simp [Real.pi_ne_zero]
    have hamp : (T / Real.pi) ^ (1 / 2 : ℝ) * (T / Real.pi) ^ (1 / 2 : ℝ) = 2 := by
      have ht : T / Real.pi = 2 := by dsimp [T]; field_simp [Real.pi_ne_zero]
      rw [ht, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by norm_num)]
    rw [hdiv]
    symm
    calc (T / Real.pi) ^ (1 / 2 : ℝ) * ((T / Real.pi) ^ (1 / 2 : ℝ) *
            (Real.cos (1 / 2 * x) * Real.sin (1 / 2 * y) -
              Real.sin (1 / 2 * x) * Real.cos (1 / 2 * y)))
        = ((T / Real.pi) ^ (1 / 2 : ℝ) * (T / Real.pi) ^ (1 / 2 : ℝ)) *
            Real.sin (1 / 2 * y - 1 / 2 * x) := by rw [Real.sin_sub]; ring
      _ = H (x, y) := by
            dsimp [H]; rw [hamp, show 1 / 2 * y - 1 / 2 * x = (y - x) / 2 by ring]
  have hH_closed : IsClosedContinuousFrieze T H := by
    rw [hH_eq]; exact (isFriezeCurveLift_trigLift hT).isClosedContinuousFrieze
  refine ⟨T, cosineTwoFrieze, cosineTwoFrieze, H,
    isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze, hH_closed, fun x ↦ ?_⟩
  have hq : sl3TilingCoeffQ cosineTwoFrieze (x, 0) = 1 := by
    let y : ℝ := x + Real.pi
    have hmul := sl3TilingCoeffQ_mul_twoFriezePartner isContinuousSL3Tiling_cosineTwoFrieze (x, y)
    rw [sl3TilingCoeffQ_eq_of_fst isContinuousSL3Tiling_cosineTwoFrieze x 0 y]
    rw [twoFriezePartner_cosineTwoFrieze (x, y), cosineTwoFrieze_apply] at hmul
    have hX1 : partialX cosineTwoFrieze = fun p ↦ Real.sin (p.1 - p.2) := funext fun p ↦ by
      rw [partialX_def]
      have hinner : HasDerivAt (fun t ↦ t - p.2) 1 p.1 := by
        simpa using (hasDerivAt_id p.1).sub_const p.2
      have hcos : HasDerivAt (fun t ↦ Real.cos (t - p.2)) (-Real.sin (p.1 - p.2) * 1) p.1 :=
        hinner.cos
      have hd : HasDerivAt (fun t ↦ 1 - Real.cos (t - p.2))
          (0 - (-Real.sin (p.1 - p.2) * 1)) p.1 :=
        (hasDerivAt_const p.1 (1 : ℝ)).fun_sub hcos
      rw [show (fun t ↦ cosineTwoFrieze (t, p.2)) = fun t ↦ 1 - Real.cos (t - p.2) from
        funext fun t ↦ cosineTwoFrieze_apply (t, p.2)]
      exact hd.deriv.trans (by ring)
    have hX2 : iterPartial 2 0 cosineTwoFrieze = fun p ↦ Real.cos (p.1 - p.2) := funext fun p ↦ by
      rw [iterPartial_succ_left, iterPartial_one_zero, hX1, partialX_def]
      have hinner : HasDerivAt (fun t ↦ t - p.2) 1 p.1 := by
        simpa using (hasDerivAt_id p.1).sub_const p.2
      exact hinner.sin.deriv.trans (mul_one _)
    have hX3 : iterPartial 3 0 cosineTwoFrieze = fun p ↦ -Real.sin (p.1 - p.2) := funext fun p ↦ by
      rw [iterPartial_succ_left, hX2, partialX_def]
      have hinner : HasDerivAt (fun t ↦ t - p.2) 1 p.1 := by
        simpa using (hasDerivAt_id p.1).sub_const p.2
      exact hinner.cos.deriv.trans (mul_one _)
    have hY3 : iterPartial 3 1 cosineTwoFrieze = fun p ↦ Real.cos (p.1 - p.2) := funext fun p ↦ by
      rw [← partialY_iterPartial contDiff_cosineTwoFrieze 3 0, hX3, partialY_def]
      have hinner : HasDerivAt (fun t ↦ p.1 - t) (-1) p.2 := by
        simpa using (hasDerivAt_const p.2 p.1).fun_sub (hasDerivAt_id p.2)
      exact hinner.sin.fun_neg.deriv.trans (by ring)
    have hY1 : partialY cosineTwoFrieze (x, y) = -Real.sin (x - y) := by
      rw [partialY_def]
      have hinner : HasDerivAt (fun t ↦ x - t) (-1) y := by
        simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id y)
      have hd : HasDerivAt (fun t ↦ 1 - Real.cos (x - t)) (0 - (-Real.sin (x - y) * (-1))) y :=
        (hasDerivAt_const y (1 : ℝ)).fun_sub hinner.cos
      rw [show (fun t ↦ cosineTwoFrieze ((x, y).1, t)) = fun t ↦ 1 - Real.cos (x - t) from
        funext fun t ↦ cosineTwoFrieze_apply (x, t)]
      exact hd.deriv.trans (by ring)
    rw [hX3, hY3, hY1] at hmul
    have hsub : x - y = -Real.pi := by dsimp [y]; ring
    dsimp only at hmul
    rw [hsub, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi] at hmul
    linarith
  have hk : hillPotential (liftOfFrieze H) x = 1 / 4 := by
    let y : ℝ := x + Real.pi
    have hmul := hillPotential_liftOfFrieze_mul_eq hH_closed.isContinuousFrieze x y
    have hHX1 : partialX H = fun p ↦ -Real.cos ((p.2 - p.1) / 2) := funext fun p ↦ by
      rw [partialX_def]
      have hlin : HasDerivAt (fun t ↦ (p.2 - t) / 2) (-(1 / 2 : ℝ)) p.1 := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_const p.1 p.2).fun_sub (hasDerivAt_id p.1)).mul_const (2 : ℝ)⁻¹
      exact (hlin.sin.const_mul 2).deriv.trans (by ring)
    have hHX2 : partialX (partialX H) (x, y) = -(1 / 2 : ℝ) * Real.sin ((y - x) / 2) := by
      rw [hHX1, partialX_def]
      have hlin : HasDerivAt (fun t ↦ (y - t) / 2) (-(1 / 2 : ℝ)) x := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_const x y).fun_sub (hasDerivAt_id x)).mul_const (2 : ℝ)⁻¹
      exact hlin.cos.fun_neg.deriv.trans (by ring)
    have hyx : (y - x) / 2 = Real.pi / 2 := by dsimp [y]; ring
    have hH_val : H (x, y) = 2 := by dsimp [H]; rw [hyx, Real.sin_pi_div_two]; ring
    rw [hHX2, hyx, Real.sin_pi_div_two, hH_val] at hmul
    linarith
  rw [hk, projCurvaturePotential_apply, hq]; ring

/-! ### 3. Homogeneous Power-Curve Family, Sign-Slip Counterexample, and Ptolemy–Plücker Friezes -/

/-- Unimodular lift $\Psi(x) = (\alpha_2 - \alpha_1)^{-1/2} (x^{\alpha_1}, x^{\alpha_2})$ of the
projective power curve $(x^{\alpha_1} : x^{\alpha_2}) \subset \mathbb{RP}^1$. -/
def eulerFriezeLift (α₁ α₂ : ℝ) (x : ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (α₂ - α₁))⁻¹ • ![x ^ α₁, x ^ α₂]

/-- Definitional unfolding of `eulerFriezeLift`. -/
theorem eulerFriezeLift_def (α₁ α₂ : ℝ) (x : ℝ) :
    eulerFriezeLift α₁ α₂ x = (Real.sqrt (α₂ - α₁))⁻¹ • ![x ^ α₁, x ^ α₂] := by rfl

/-- Pointwise evaluation of `eulerFriezeLift`. -/
@[simp, grind =]
theorem eulerFriezeLift_apply (α₁ α₂ : ℝ) (x : ℝ) :
    eulerFriezeLift α₁ α₂ x = (Real.sqrt (α₂ - α₁))⁻¹ • ![x ^ α₁, x ^ α₂] := by rfl

/-- Homogeneous Euler–Cauchy continuous frieze pattern
$H(x, y) = \frac{x^{\alpha_1} y^{\alpha_2} - x^{\alpha_2} y^{\alpha_1}}{\alpha_2 - \alpha_1}$. -/
def eulerPowerFrieze (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ α₁ * p.2 ^ α₂ - p.1 ^ α₂ * p.2 ^ α₁) / (α₂ - α₁)

/-- Definitional unfolding of `eulerPowerFrieze`. -/
theorem eulerPowerFrieze_def (α₁ α₂ : ℝ) (p : ℝ × ℝ) :
    eulerPowerFrieze α₁ α₂ p =
      (p.1 ^ α₁ * p.2 ^ α₂ - p.1 ^ α₂ * p.2 ^ α₁) / (α₂ - α₁) := by rfl

/-- Pointwise evaluation of `eulerPowerFrieze`. -/
@[simp, grind =]
theorem eulerPowerFrieze_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) :
    eulerPowerFrieze α₁ α₂ p =
      (p.1 ^ α₁ * p.2 ^ α₂ - p.1 ^ α₂ * p.2 ^ α₁) / (α₂ - α₁) := by rfl

private lemma deriv_eulerFriezeLift {α₁ α₂ x : ℝ} (hx : 0 < x) :
    deriv (eulerFriezeLift α₁ α₂) x =
      (Real.sqrt (α₂ - α₁))⁻¹ • ![α₁ * x ^ (α₁ - 1), α₂ * x ^ (α₂ - 1)] := by
  refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  fin_cases i
  · simpa [eulerFriezeLift_apply] using
      (Real.hasDerivAt_rpow_const (p := α₁) (Or.inl hx.ne')).const_mul (Real.sqrt (α₂ - α₁))⁻¹
  · simpa [eulerFriezeLift_apply] using
      (Real.hasDerivAt_rpow_const (p := α₂) (Or.inl hx.ne')).const_mul (Real.sqrt (α₂ - α₁))⁻¹

/-- For $\alpha_1 < \alpha_2$ with $\alpha_1 + \alpha_2 = 1$ and $x > 0$, `eulerFriezeLift α₁ α₂`
has unit planar Wronskian $\det(\Psi(x), \Psi'(x)) = 1$. -/
theorem det2_deriv_eulerFriezeLift {α₁ α₂ x : ℝ} (hα : α₁ < α₂) (hsum : α₁ + α₂ = 1)
    (hx : 0 < x) :
    det2 (eulerFriezeLift α₁ α₂ x) (deriv (eulerFriezeLift α₁ α₂) x) = 1 := by
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hα
  have hsqrt_ne : Real.sqrt (α₂ - α₁) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [deriv_eulerFriezeLift hx, eulerFriezeLift_apply, det2_smul_left, det2_smul_right, det2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp1 : x ^ α₁ * (α₂ * x ^ (α₂ - 1)) = α₂ * (x ^ α₁ * x ^ (α₂ - 1)) := by ring
  have hp2 : x ^ α₂ * (α₁ * x ^ (α₁ - 1)) = α₁ * (x ^ α₂ * x ^ (α₁ - 1)) := by ring
  have hr1 : x ^ α₁ * x ^ (α₂ - 1) = 1 := by
    rw [← Real.rpow_add hx, show α₁ + (α₂ - 1) = 0 by linarith, Real.rpow_zero]
  have hr2 : x ^ α₂ * x ^ (α₁ - 1) = 1 := by
    rw [← Real.rpow_add hx, show α₂ + (α₁ - 1) = 0 by linarith, Real.rpow_zero]
  rw [hp1, hp2, hr1, hr2, mul_one, mul_one]
  calc (Real.sqrt (α₂ - α₁))⁻¹ * ((Real.sqrt (α₂ - α₁))⁻¹ * (α₂ - α₁))
      = (Real.sqrt (α₂ - α₁) * Real.sqrt (α₂ - α₁))⁻¹ * (α₂ - α₁) := by ring
    _ = (α₂ - α₁)⁻¹ * (α₂ - α₁) := by rw [Real.mul_self_sqrt hpos.le]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- For $\alpha_1 < \alpha_2$ and $x > 0$, both $(x^{\alpha_1}, x^{\alpha_2})$ and
`eulerFriezeLift α₁ α₂ x` are nonzero and project to the same point
$(x^{\alpha_1} : x^{\alpha_2}) \in \mathbb{RP}^1$. -/
theorem proj_eulerFriezeLift {α₁ α₂ x : ℝ} (hα : α₁ < α₂) (hx : 0 < x) :
    ∃ (hne₁ : eulerFriezeLift α₁ α₂ x ≠ 0) (hne₂ : (![x ^ α₁, x ^ α₂] : Fin 2 → ℝ) ≠ 0),
      Projectivization.mk ℝ (eulerFriezeLift α₁ α₂ x) hne₁ =
        Projectivization.mk ℝ ![x ^ α₁, x ^ α₂] hne₂ := by
  have hsqrt_ne : (Real.sqrt (α₂ - α₁))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hα)).ne'
  have hne₂ : (![x ^ α₁, x ^ α₂] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
    (Real.rpow_pos_of_pos hx α₁).ne' (by simpa using congrFun h0 0)
  have hne₁ : eulerFriezeLift α₁ α₂ x ≠ 0 := by
    rw [eulerFriezeLift_apply]
    exact smul_ne_zero hsqrt_ne hne₂
  refine ⟨hne₁, hne₂, ?_⟩
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨(Real.sqrt (α₂ - α₁))⁻¹, (eulerFriezeLift_def α₁ α₂ x).symm⟩

private lemma partialX_eulerGeneral {α₁ α₂ : ℝ} (C₁ C₂ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    partialX (fun p : ℝ × ℝ ↦ C₁ p.2 * p.1 ^ α₁ + C₂ p.2 * p.1 ^ α₂) (x, y) =
      C₁ y * (α₁ * x ^ (α₁ - 1)) + C₂ y * (α₂ * x ^ (α₂ - 1)) := by
  rw [partialX_def]
  have d1 := (Real.hasDerivAt_rpow_const (p := α₁) (Or.inl hx.ne')).const_mul (C₁ y)
  have d2 := (Real.hasDerivAt_rpow_const (p := α₂) (Or.inl hx.ne')).const_mul (C₂ y)
  exact (d1.fun_add d2).deriv

private lemma partialXX_eulerGeneral {α₁ α₂ : ℝ} (C₁ C₂ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    partialX (partialX (fun p : ℝ × ℝ ↦ C₁ p.2 * p.1 ^ α₁ + C₂ p.2 * p.1 ^ α₂)) (x, y) =
      C₁ y * (α₁ * (α₁ - 1) * x ^ (α₁ - 2)) + C₂ y * (α₂ * (α₂ - 1) * x ^ (α₂ - 2)) := by
  let H : ℝ × ℝ → ℝ := fun p ↦ C₁ p.2 * p.1 ^ α₁ + C₂ p.2 * p.1 ^ α₂
  have hev : (fun t ↦ partialX H (t, y)) =ᶠ[𝓝 x]
      fun t ↦ C₁ y * (α₁ * t ^ (α₁ - 1)) + C₂ y * (α₂ * t ^ (α₂ - 1)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using partialX_eulerGeneral C₁ C₂ ht y
  rw [partialX_def, hev.deriv_eq]
  have d1 : HasDerivAt (fun t ↦ C₁ y * (α₁ * t ^ (α₁ - 1)))
      (C₁ y * (α₁ * ((α₁ - 1) * x ^ (α₁ - 1 - 1)))) x :=
    ((Real.hasDerivAt_rpow_const (p := α₁ - 1) (Or.inl hx.ne')).const_mul α₁).const_mul (C₁ y)
  have d2 : HasDerivAt (fun t ↦ C₂ y * (α₂ * t ^ (α₂ - 1)))
      (C₂ y * (α₂ * ((α₂ - 1) * x ^ (α₂ - 1 - 1)))) x :=
    ((Real.hasDerivAt_rpow_const (p := α₂ - 1) (Or.inl hx.ne')).const_mul α₂).const_mul (C₂ y)
  rw [(d1.fun_add d2).deriv, show α₁ - 1 - 1 = α₁ - 2 by ring,
    show α₂ - 1 - 1 = α₂ - 2 by ring]; ring

/-- General Euler–Cauchy / Ptolemy–Plücker frieze construction: for $\alpha_1 < \alpha_2$ with
$\alpha_1 + \alpha_2 = 1$, if $C_1, C_2 : \mathbb{R} \to \mathbb{R}$ are differentiable at $y$ and
$\Phi(t) = \sqrt{\alpha_2 - \alpha_1} (-C_2(t), C_1(t))$ satisfies $\det(\Phi(y), \Phi'(y)) = 1$,
then for $H(x, y) = C_1(y) x^{\alpha_1} + C_2(y) x^{\alpha_2}$ and $x > 0$ we have
$H(x, y) = \det(\Psi(x), \Phi(y))$, the Euler–Cauchy equation
$H_{xx}(x, y) = \frac{\alpha_1(\alpha_1 - 1)}{x^2} H(x, y)$, and the unit $2 \times 2$ frieze
determinant $\det \begin{pmatrix} H & H_x \\ H_y & H_{xy} \end{pmatrix}(x, y) = 1$. -/
theorem eulerGeneralFrieze_det2_and_ode {α₁ α₂ : ℝ} (hα : α₁ < α₂) (hsum : α₁ + α₂ = 1)
    {C₁ C₂ : ℝ → ℝ} {x y : ℝ} (hx : 0 < x)
    (hC₁ : DifferentiableAt ℝ C₁ y) (hC₂ : DifferentiableAt ℝ C₂ y)
    (hΦ : det2 (Real.sqrt (α₂ - α₁) • ![-C₂ y, C₁ y])
      (deriv (fun t ↦ Real.sqrt (α₂ - α₁) • ![-C₂ t, C₁ t]) y) = 1) :
    let H : ℝ × ℝ → ℝ := fun p ↦ C₁ p.2 * p.1 ^ α₁ + C₂ p.2 * p.1 ^ α₂
    H (x, y) = det2 (eulerFriezeLift α₁ α₂ x) (Real.sqrt (α₂ - α₁) • ![-C₂ y, C₁ y]) ∧
      partialX (partialX H) (x, y) = (α₁ * (α₁ - 1) / x ^ 2) * H (x, y) ∧
      (Matrix.of ![![H (x, y), partialX H (x, y)],
          ![partialY H (x, y), partialX (partialY H) (x, y)]]).det = 1 := by
  intro H
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hα
  have hsqrt_ne : Real.sqrt (α₂ - α₁) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  let Φ : ℝ → Fin 2 → ℝ := fun t ↦ Real.sqrt (α₂ - α₁) • ![-C₂ t, C₁ t]
  have hdet_eq : H (x, y) = det2 (eulerFriezeLift α₁ α₂ x) (Φ y) := by
    dsimp [H, Φ]
    rw [eulerFriezeLift_apply, det2_smul_left, det2_smul_right, det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsqrt_ne]; ring
  have hode : partialX (partialX H) (x, y) = (α₁ * (α₁ - 1) / x ^ 2) * H (x, y) := by
    have hquad : α₂ * (α₂ - 1) = α₁ * (α₁ - 1) := by
      have : α₂ = 1 - α₁ := by linarith
      rw [this]; ring
    have hrpow : ∀ p : ℝ, x ^ (p - 2) = x ^ p / x ^ 2 := fun p ↦ by
      rw [show p - 2 = p + (-2 : ℝ) by ring, Real.rpow_add hx,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast,
        div_eq_mul_inv]
    dsimp [H]
    rw [partialXX_eulerGeneral C₁ C₂ hx y, hquad, hrpow α₁, hrpow α₂]; ring
  have hΦ_deriv : deriv Φ y = Real.sqrt (α₂ - α₁) • ![-deriv C₂ y, deriv C₁ y] := by
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · simpa [Φ] using hC₂.hasDerivAt.fun_neg.const_mul (Real.sqrt (α₂ - α₁))
    · simpa [Φ] using hC₁.hasDerivAt.const_mul (Real.sqrt (α₂ - α₁))
  have hHx : partialX H (x, y) = det2 (deriv (eulerFriezeLift α₁ α₂) x) (Φ y) := by
    dsimp [H, Φ]
    rw [partialX_eulerGeneral C₁ C₂ hx y, deriv_eulerFriezeLift hx,
      det2_smul_left, det2_smul_right, det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsqrt_ne]; ring
  have hHy_all : ∀ t : ℝ, partialY H (t, y) = deriv C₁ y * t ^ α₁ + deriv C₂ y * t ^ α₂ :=
    fun t ↦ by
      dsimp [H]; rw [partialY_def]
      exact ((hC₁.hasDerivAt.mul_const (t ^ α₁)).fun_add (hC₂.hasDerivAt.mul_const (t ^ α₂))).deriv
  have hHy : partialY H (x, y) = det2 (eulerFriezeLift α₁ α₂ x) (deriv Φ y) := by
    rw [hHy_all x, hΦ_deriv, eulerFriezeLift_apply, det2_smul_left, det2_smul_right, det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsqrt_ne]; ring
  have hHxy : partialX (partialY H) (x, y) =
      det2 (deriv (eulerFriezeLift α₁ α₂) x) (deriv Φ y) := by
    rw [partialX_def, show (fun t ↦ partialY H (t, y)) =
      fun t ↦ deriv C₁ y * t ^ α₁ + deriv C₂ y * t ^ α₂ from funext hHy_all]
    have d1 := (Real.hasDerivAt_rpow_const (p := α₁) (Or.inl hx.ne')).const_mul (deriv C₁ y)
    have d2 := (Real.hasDerivAt_rpow_const (p := α₂) (Or.inl hx.ne')).const_mul (deriv C₂ y)
    rw [(d1.fun_add d2).deriv, hΦ_deriv, deriv_eulerFriezeLift hx,
      det2_smul_left, det2_smul_right, det2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsqrt_ne]; ring
  refine ⟨hdet_eq, hode, ?_⟩
  rw [Matrix.det_fin_two_of, hdet_eq, hHx, hHy, hHxy, det2_plucker,
    det2_deriv_eulerFriezeLift hα hsum hx, hΦ, one_mul]

/-- Pairing `eulerFriezeLift α₁ α₂` with itself via `det2` yields `eulerPowerFrieze α₁ α₂`. -/
theorem det2_eulerFriezeLift_eq_eulerPowerFrieze {α₁ α₂ : ℝ} (hα : α₁ < α₂) (x y : ℝ) :
    det2 (eulerFriezeLift α₁ α₂ x) (eulerFriezeLift α₁ α₂ y) = eulerPowerFrieze α₁ α₂ (x, y) := by
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hα
  rw [eulerFriezeLift_apply, eulerFriezeLift_apply, det2_smul_left, det2_smul_right, det2_apply,
    eulerPowerFrieze_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.sqrt (α₂ - α₁))⁻¹ * ((Real.sqrt (α₂ - α₁))⁻¹ * (x ^ α₁ * y ^ α₂ - x ^ α₂ * y ^ α₁))
      = (Real.sqrt (α₂ - α₁) * Real.sqrt (α₂ - α₁))⁻¹ *
          (x ^ α₁ * y ^ α₂ - x ^ α₂ * y ^ α₁) := by ring
    _ = (α₂ - α₁)⁻¹ * (x ^ α₁ * y ^ α₂ - x ^ α₂ * y ^ α₁) := by rw [Real.mul_self_sqrt hpos.le]
    _ = (x ^ α₁ * y ^ α₂ - x ^ α₂ * y ^ α₁) / (α₂ - α₁) := by ring

/-- For $\alpha_1 < \alpha_2$ with $\alpha_1 + \alpha_2 = 1$ and $x, y > 0$,
`eulerPowerFrieze α₁ α₂` satisfies the Euler–Cauchy differential equation
$H_{xx}(x, y) = \frac{\alpha_1(\alpha_1 - 1)}{x^2} H(x, y)$ and the unit $2 \times 2$ frieze
determinant identity `twoFriezePartner (eulerPowerFrieze α₁ α₂) (x, y) = 1`. -/
theorem eulerPowerFrieze_ode_and_frieze {α₁ α₂ x y : ℝ} (hα : α₁ < α₂) (hsum : α₁ + α₂ = 1)
    (hx : 0 < x) (hy : 0 < y) :
    partialX (partialX (eulerPowerFrieze α₁ α₂)) (x, y) =
        (α₁ * (α₁ - 1) / x ^ 2) * eulerPowerFrieze α₁ α₂ (x, y) ∧
      twoFriezePartner (eulerPowerFrieze α₁ α₂) (x, y) = 1 := by
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hα
  have hsqrt_ne : Real.sqrt (α₂ - α₁) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  let C₁ : ℝ → ℝ := fun t ↦ t ^ α₂ / (α₂ - α₁); let C₂ : ℝ → ℝ := fun t ↦ -t ^ α₁ / (α₂ - α₁)
  have hH_eq : eulerPowerFrieze α₁ α₂ = fun p ↦ C₁ p.2 * p.1 ^ α₁ + C₂ p.2 * p.1 ^ α₂ := by
    funext ⟨u, v⟩; dsimp [C₁, C₂]; rw [eulerPowerFrieze_apply]; ring
  have hΦ_eq : (fun t ↦ Real.sqrt (α₂ - α₁) • ![-C₂ t, C₁ t]) = eulerFriezeLift α₁ α₂ := by
    funext t; ext i
    have hmul : Real.sqrt (α₂ - α₁) / (α₂ - α₁) = (Real.sqrt (α₂ - α₁))⁻¹ := by
      have hsq : α₂ - α₁ = Real.sqrt (α₂ - α₁) * Real.sqrt (α₂ - α₁) :=
        (Real.mul_self_sqrt hpos.le).symm
      nth_rw 2 [hsq]; field_simp [hsqrt_ne]
    match i with
    | 0 =>
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, eulerFriezeLift_apply, C₂]
      rw [← hmul]; ring
    | 1 =>
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        eulerFriezeLift_apply, C₁]; rw [← hmul]; ring
  have hC₁ : DifferentiableAt ℝ C₁ y :=
    ((Real.hasDerivAt_rpow_const (p := α₂) (Or.inl hy.ne')).div_const (α₂ - α₁)).differentiableAt
  have hC₂ : DifferentiableAt ℝ C₂ y :=
    ((Real.hasDerivAt_rpow_const (p := α₁)
      (Or.inl hy.ne')).fun_neg.div_const (α₂ - α₁)).differentiableAt
  have hΦ : det2 (Real.sqrt (α₂ - α₁) • ![-C₂ y, C₁ y])
      (deriv (fun t ↦ Real.sqrt (α₂ - α₁) • ![-C₂ t, C₁ t]) y) = 1 := by
    change det2 ((fun t ↦ Real.sqrt (α₂ - α₁) • ![-C₂ t, C₁ t]) y)
      (deriv (fun t ↦ Real.sqrt (α₂ - α₁) • ![-C₂ t, C₁ t]) y) = 1
    rw [hΦ_eq]; exact det2_deriv_eulerFriezeLift hα hsum hy
  have ⟨_, hode, hdet⟩ := eulerGeneralFrieze_det2_and_ode hα hsum hx hC₁ hC₂ hΦ
  rw [← hH_eq] at hode hdet
  exact ⟨hode, by rw [twoFriezePartner_def, ← Matrix.det_fin_two_of]; exact hdet⟩

/-- Upper diagonal boundary conditions for `eulerPowerFrieze α₁ α₂` on $x > 0$ when
$\alpha_1 < \alpha_2$ and $\alpha_1 + \alpha_2 = 1$: $H(x, x) = 0$, $H_y(x, x) = 1$, and
$H_x(x, x) = -1$. -/
theorem eulerPowerFrieze_boundary {α₁ α₂ x : ℝ} (hα : α₁ < α₂) (hsum : α₁ + α₂ = 1)
    (hx : 0 < x) :
    eulerPowerFrieze α₁ α₂ (x, x) = 0 ∧
      partialY (eulerPowerFrieze α₁ α₂) (x, x) = 1 ∧
      partialX (eulerPowerFrieze α₁ α₂) (x, x) = -1 := by
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hα
  have hr1 : x ^ α₁ * x ^ (α₂ - 1) = 1 := by
    rw [← Real.rpow_add hx, show α₁ + (α₂ - 1) = 0 by linarith, Real.rpow_zero]
  have hr2 : x ^ α₂ * x ^ (α₁ - 1) = 1 := by
    rw [← Real.rpow_add hx, show α₂ + (α₁ - 1) = 0 by linarith, Real.rpow_zero]
  have hHy : partialY (eulerPowerFrieze α₁ α₂) (x, x) = 1 := by
    rw [partialY_def, show (fun t ↦ eulerPowerFrieze α₁ α₂ ((x, x).1, t)) =
      fun t ↦ (x ^ α₁ * t ^ α₂ - x ^ α₂ * t ^ α₁) / (α₂ - α₁) from
      funext fun t ↦ eulerPowerFrieze_apply α₁ α₂ (x, t)]
    have d1 := (Real.hasDerivAt_rpow_const (p := α₂) (Or.inl hx.ne')).const_mul (x ^ α₁)
    have d2 := (Real.hasDerivAt_rpow_const (p := α₁) (Or.inl hx.ne')).const_mul (x ^ α₂)
    rw [((d1.fun_sub d2).div_const (α₂ - α₁)).deriv,
      show x ^ α₁ * (α₂ * x ^ (α₂ - 1)) - x ^ α₂ * (α₁ * x ^ (α₁ - 1)) =
        α₂ * (x ^ α₁ * x ^ (α₂ - 1)) - α₁ * (x ^ α₂ * x ^ (α₁ - 1)) by ring,
      hr1, hr2, mul_one, mul_one, div_self hpos.ne']
  have hHx : partialX (eulerPowerFrieze α₁ α₂) (x, x) = -1 := by
    rw [partialX_def, show (fun t ↦ eulerPowerFrieze α₁ α₂ (t, (x, x).2)) =
      fun t ↦ (t ^ α₁ * x ^ α₂ - t ^ α₂ * x ^ α₁) / (α₂ - α₁) from
      funext fun t ↦ eulerPowerFrieze_apply α₁ α₂ (t, x)]
    have d1 := (Real.hasDerivAt_rpow_const (p := α₁) (Or.inl hx.ne')).mul_const (x ^ α₂)
    have d2 := (Real.hasDerivAt_rpow_const (p := α₂) (Or.inl hx.ne')).mul_const (x ^ α₁)
    rw [((d1.fun_sub d2).div_const (α₂ - α₁)).deriv,
      show α₁ * x ^ (α₁ - 1) * x ^ α₂ - α₂ * x ^ (α₂ - 1) * x ^ α₁ =
        α₁ * (x ^ α₂ * x ^ (α₁ - 1)) - α₂ * (x ^ α₁ * x ^ (α₂ - 1)) by ring,
      hr1, hr2, mul_one, mul_one, ← neg_sub α₂ α₁, neg_div, div_self hpos.ne']
  exact ⟨by rw [eulerPowerFrieze_apply]; ring, hHy, hHx⟩

private def powerLiftAux (a b c : ℝ) (x : ℝ) : Fin 3 → ℝ :=
  ![x ^ a / (b - c), x ^ b / (c - a), x ^ c / (a - b)]

private def powerTilingAux (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
    p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
    p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b))

private lemma deriv1_powerLiftAux {a b c x : ℝ} (hx : 0 < x) :
    deriv (powerLiftAux a b c) x =
      ![a * x ^ (a - 1) / (b - c), b * x ^ (b - 1) / (c - a), c * x ^ (c - 1) / (a - b)] := by
  refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  match i with
  | 0 => exact (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).div_const (b - c)
  | 1 => exact (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).div_const (c - a)
  | 2 => exact (Real.hasDerivAt_rpow_const (p := c) (Or.inl hx.ne')).div_const (a - b)

private lemma deriv2_powerLiftAux {a b c x : ℝ} (hx : 0 < x) :
    deriv (deriv (powerLiftAux a b c)) x =
      ![a * (a - 1) * x ^ (a - 2) / (b - c), b * (b - 1) * x ^ (b - 2) / (c - a),
        c * (c - 1) * x ^ (c - 2) / (a - b)] := by
  have hev : deriv (powerLiftAux a b c) =ᶠ[𝓝 x] fun t ↦
      ![a * t ^ (a - 1) / (b - c), b * t ^ (b - 1) / (c - a), c * t ^ (c - 1) / (a - b)] := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using deriv1_powerLiftAux ht
  rw [hev.deriv_eq]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  have hr : ∀ p d : ℝ, HasDerivAt (fun t ↦ p * t ^ (p - 1) / d)
      (p * (p - 1) * x ^ (p - 2) / d) x := fun p d ↦ by
    convert ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p).div_const d
      using 1
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  match i with
  | 0 => exact hr a (b - c)
  | 1 => exact hr b (c - a)
  | 2 => exact hr c (a - b)

private lemma deriv3_powerLiftAux {a b c x : ℝ} (hx : 0 < x) :
    deriv (deriv (deriv (powerLiftAux a b c))) x =
      ![a * (a - 1) * (a - 2) * x ^ (a - 3) / (b - c),
        b * (b - 1) * (b - 2) * x ^ (b - 3) / (c - a),
        c * (c - 1) * (c - 2) * x ^ (c - 3) / (a - b)] := by
  have hev : deriv (deriv (powerLiftAux a b c)) =ᶠ[𝓝 x] fun t ↦
      ![a * (a - 1) * t ^ (a - 2) / (b - c), b * (b - 1) * t ^ (b - 2) / (c - a),
        c * (c - 1) * t ^ (c - 2) / (a - b)] := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using deriv2_powerLiftAux ht
  rw [hev.deriv_eq]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
  have hr : ∀ p d : ℝ, HasDerivAt (fun t ↦ p * (p - 1) * t ^ (p - 2) / d)
      (p * (p - 1) * (p - 2) * x ^ (p - 3) / d) x := fun p d ↦ by
    convert ((Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul
      (p * (p - 1))).div_const d using 1
    rw [show p - 2 - 1 = p - 3 by ring]; ring
  match i with
  | 0 => exact hr a (b - c)
  | 1 => exact hr b (c - a)
  | 2 => exact hr c (a - b)

private lemma rpow_euler_ode_scalar {a b c r x : ℝ} (hsum : a + b + c = 3)
    (hr : r = a ∨ r = b ∨ r = c) (hx : 0 < x) :
    r * (r - 1) * (r - 2) * x ^ (r - 3) +
        ((a * b + b * c + c * a - 2) / x ^ 2) * (r * x ^ (r - 1)) +
        (-a * b * c / x ^ 3) * x ^ r = 0 := by
  have hchar : r * (r - 1) * (r - 2) + (a * b + b * c + c * a - 2) * r - a * b * c = 0 := by
    rcases hr with rfl | rfl | rfl <;> linear_combination r ^ 2 * hsum - 2 * r * hsum + 2 * r * hsum
  have h1 : x ^ (r - 1) = x ^ r / x := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv]
  have h3 : x ^ (r - 3) = x ^ r / x ^ 3 := by
    rw [show r - 3 = r + (-3 : ℝ) by ring, Real.rpow_add hx,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast,
      div_eq_mul_inv]
  rw [h1, h3]; field_simp [hx.ne']; linear_combination x ^ r * hchar

/-- Exact third-order Euler–Cauchy linear ODE for the homogeneous power curve
$\Gamma(x) = \left(\frac{x^a}{b - c}, \frac{x^b}{c - a}, \frac{x^c}{a - b}\right)$ when
$a + b + c = 3$ and $x > 0$:
$\Gamma'''(x) + \frac{ab + bc + ca - 2}{x^2} \Gamma'(x) + \frac{-abc}{x^3} \Gamma(x) = 0$. -/
theorem powerCurve_euler_ode {a b c x : ℝ} (hsum : a + b + c = 3) (hx : 0 < x) :
    let Γ : ℝ → Fin 3 → ℝ := fun t ↦ ![t ^ a / (b - c), t ^ b / (c - a), t ^ c / (a - b)]
    deriv (deriv (deriv Γ)) x + ((a * b + b * c + c * a - 2) / x ^ 2) • deriv Γ x +
      (-a * b * c / x ^ 3) • Γ x = 0 := by
  change deriv (deriv (deriv (powerLiftAux a b c))) x +
    ((a * b + b * c + c * a - 2) / x ^ 2) • deriv (powerLiftAux a b c) x +
    (-a * b * c / x ^ 3) • powerLiftAux a b c x = 0
  rw [deriv3_powerLiftAux hx, deriv1_powerLiftAux hx]; ext i
  have hdiv : ∀ r d : ℝ, r = a ∨ r = b ∨ r = c →
      r * (r - 1) * (r - 2) * x ^ (r - 3) / d +
        (a * b + b * c + c * a - 2) / x ^ 2 * (r * x ^ (r - 1) / d) +
        -a * b * c / x ^ 3 * (x ^ r / d) = 0 := fun r d hr ↦ by
    rw [show r * (r - 1) * (r - 2) * x ^ (r - 3) / d +
          (a * b + b * c + c * a - 2) / x ^ 2 * (r * x ^ (r - 1) / d) +
          -a * b * c / x ^ 3 * (x ^ r / d) =
        (r * (r - 1) * (r - 2) * x ^ (r - 3) +
          (a * b + b * c + c * a - 2) / x ^ 2 * (r * x ^ (r - 1)) +
          (-a * b * c / x ^ 3) * x ^ r) / d by ring,
      rpow_euler_ode_scalar hsum hr hx, zero_div]
  match i with
  | 0 =>
    simp only [powerLiftAux, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero]; exact hdiv a (b - c) (Or.inl rfl)
  | 1 =>
    simp only [powerLiftAux, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; exact hdiv b (c - a) (Or.inr (Or.inl rfl))
  | 2 =>
    simp only [powerLiftAux, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact hdiv c (a - b) (Or.inr (Or.inr rfl))

/-- For pairwise distinct $a, b, c$ with $a + b + c = 3$ and $x > 0$, the homogeneous power curve
$\Gamma(x) = \left(\frac{x^a}{b - c}, \frac{x^b}{c - a}, \frac{x^c}{a - b}\right)$ satisfies
$\det(\Gamma(x), \Gamma'(x), \Gamma''(x)) = 1$ and
`odeCoeffQ3 Γ x` $= \det(\Gamma(x), \Gamma''(x), \Gamma'''(x)) = \frac{ab + bc + ca - 2}{x^2}$. -/
theorem powerCurve_det3_odeCoeffQ3 {a b c x : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3) (hx : 0 < x) :
    let Γ : ℝ → Fin 3 → ℝ := fun t ↦ ![t ^ a / (b - c), t ^ b / (c - a), t ^ c / (a - b)]
    det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) = 1 ∧
      odeCoeffQ3 Γ x = (a * b + b * c + c * a - 2) / x ^ 2 := by
  intro Γ
  have hΓ_eq : Γ = powerLiftAux a b c := rfl
  have hdet : det3 (Γ x) (deriv Γ x) (deriv (deriv Γ) x) = 1 := by
    have sub1 : ∀ p : ℝ, x ^ (p - 1) = x ^ p * x⁻¹ := fun p ↦ by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
    have sub2 : ∀ p : ℝ, x ^ (p - 2) = x ^ p * (x⁻¹) ^ 2 := fun p ↦ by
      rw [show p - 2 = p + (-2 : ℝ) by ring, Real.rpow_add hx,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow]
    have hprod : x ^ a * x ^ b * x ^ c * (x⁻¹) ^ 3 = 1 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, hsum,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 3 hx.ne')]
    rw [hΓ_eq, deriv1_powerLiftAux hx, deriv2_powerLiftAux hx, powerLiftAux,
      det3_eq_dot_cross, cross_apply, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub1, sub2]
    rw [← hprod]; field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hbc, sub_ne_zero.mpr hca]; ring
  refine ⟨hdet, ?_⟩
  have hode := powerCurve_euler_ode hsum hx
  have h3 : deriv (deriv (deriv Γ)) x =
      (-((a * b + b * c + c * a - 2) / x ^ 2)) • deriv Γ x + (a * b * c / x ^ 3) • Γ x := by
    ext i; have hi : (deriv (deriv (deriv Γ)) x +
        ((a * b + b * c + c * a - 2) / x ^ 2) • deriv Γ x + (-a * b * c / x ^ 3) • Γ x) i = 0 :=
      congrFun hode i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  rw [odeCoeffQ3_def, h3, det3_add_right, det3_smul_right, det3_smul_right, det3_self_outer,
    mul_zero, add_zero, det3_swap_right, hdet]; ring

private lemma linComb3_partialX {a b c : ℝ} (k₁ k₂ k₃ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ k₁ * t ^ a + k₂ * t ^ b + k₃ * t ^ c) x =
      k₁ * (a * x ^ (a - 1)) + k₂ * (b * x ^ (b - 1)) + k₃ * (c * x ^ (c - 1)) := by
  have d1 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).const_mul k₁
  have d2 := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul k₂
  have d3 := (Real.hasDerivAt_rpow_const (p := c) (Or.inl hx.ne')).const_mul k₃
  exact ((d1.fun_add d2).fun_add d3).deriv

private lemma linComb3_partialXX {a b c : ℝ} (k₁ k₂ k₃ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun t ↦ k₁ * t ^ a + k₂ * t ^ b + k₃ * t ^ c)) x =
      k₁ * (a * (a - 1) * x ^ (a - 2)) + k₂ * (b * (b - 1) * x ^ (b - 2)) +
        k₃ * (c * (c - 1) * x ^ (c - 2)) := by
  have hev : deriv (fun t ↦ k₁ * t ^ a + k₂ * t ^ b + k₃ * t ^ c) =ᶠ[𝓝 x]
      fun t ↦ k₁ * (a * t ^ (a - 1)) + k₂ * (b * t ^ (b - 1)) + k₃ * (c * t ^ (c - 1)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using linComb3_partialX k₁ k₂ k₃ ht
  rw [hev.deriv_eq]
  have hr : ∀ k p : ℝ, HasDerivAt (fun t ↦ k * (p * t ^ (p - 1)))
      (k * (p * ((p - 1) * x ^ (p - 1 - 1)))) x := fun k p ↦
    ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p).const_mul k
  rw [(((hr k₁ a).fun_add (hr k₂ b)).fun_add (hr k₃ c)).deriv,
    show a - 1 - 1 = a - 2 by ring, show b - 1 - 1 = b - 2 by ring,
    show c - 1 - 1 = c - 2 by ring]; ring

private lemma linComb3_euler_ode {a b c : ℝ} (hsum : a + b + c = 3) (k₁ k₂ k₃ : ℝ)
    {x : ℝ} (hx : 0 < x) :
    let u : ℝ → ℝ := fun t ↦ k₁ * t ^ a + k₂ * t ^ b + k₃ * t ^ c
    deriv (deriv (deriv u)) x =
      -((a * b + b * c + c * a - 2) / x ^ 2) * deriv u x - (-a * b * c / x ^ 3) * u x := by
  intro u
  have hev : deriv (deriv u) =ᶠ[𝓝 x] fun t ↦ k₁ * (a * (a - 1) * t ^ (a - 2)) +
      k₂ * (b * (b - 1) * t ^ (b - 2)) + k₃ * (c * (c - 1) * t ^ (c - 2)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using linComb3_partialXX k₁ k₂ k₃ ht
  have hr : ∀ k p : ℝ, HasDerivAt (fun t ↦ k * (p * (p - 1) * t ^ (p - 2)))
      (k * (p * (p - 1) * ((p - 2) * x ^ (p - 2 - 1)))) x := fun k p ↦
    ((Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p * (p - 1))).const_mul k
  rw [hev.deriv_eq, (((hr k₁ a).fun_add (hr k₂ b)).fun_add (hr k₃ c)).deriv,
    show a - 2 - 1 = a - 3 by ring, show b - 2 - 1 = b - 3 by ring,
    show c - 2 - 1 = c - 3 by ring]
  dsimp [u]; rw [linComb3_partialX k₁ k₂ k₃ hx]
  linear_combination
    k₁ * rpow_euler_ode_scalar hsum (Or.inl rfl) hx +
      k₂ * rpow_euler_ode_scalar hsum (Or.inr (Or.inl rfl)) hx +
      k₃ * rpow_euler_ode_scalar hsum (Or.inr (Or.inr rfl)) hx

private lemma partialY_powerTilingAux {a b c x y : ℝ} (hy : 0 < y) :
    partialY (powerTilingAux a b c) (x, y) =
      (2 - a) * y ^ (1 - a) / ((a - b) * (a - c)) * x ^ a +
        (2 - b) * y ^ (1 - b) / ((b - c) * (b - a)) * x ^ b +
        (2 - c) * y ^ (1 - c) / ((c - a) * (c - b)) * x ^ c := by
  rw [partialY_def, show (fun t ↦ powerTilingAux a b c ((x, y).1, t)) = fun t ↦
      (x ^ a / ((a - b) * (a - c))) * t ^ (2 - a) +
        (x ^ b / ((b - c) * (b - a))) * t ^ (2 - b) +
        (x ^ c / ((c - a) * (c - b))) * t ^ (2 - c) from
    funext fun t ↦ by simp only [powerTilingAux]; ring]
  rw [linComb3_partialX _ _ _ hy, show 2 - a - 1 = 1 - a by ring,
    show 2 - b - 1 = 1 - b by ring, show 2 - c - 1 = 1 - c by ring]; ring

private lemma iterPartial_x_eq_deriv_slice (F : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX F (x, y) = deriv (fun t ↦ F (t, y)) x ∧
      iterPartial 3 0 F (x, y) = deriv (deriv (deriv (fun t ↦ F (t, y)))) x ∧
      partialX (partialY F) (x, y) = deriv (fun t ↦ partialY F (t, y)) x ∧
      iterPartial 3 1 F (x, y) = deriv (deriv (deriv (fun t ↦ partialY F (t, y)))) x := by
  have h10 : ∀ t, partialX F (t, y) = deriv (fun s ↦ F (s, y)) t := fun _ ↦ partialX_def _ _
  have h20 : ∀ t, iterPartial 2 0 F (t, y) = deriv (deriv (fun s ↦ F (s, y))) t := fun t ↦ by
    rw [iterPartial_succ_left, iterPartial_one_zero, partialX_def, funext h10]
  have h30 : iterPartial 3 0 F (x, y) = deriv (deriv (deriv (fun s ↦ F (s, y)))) x := by
    rw [iterPartial_succ_left, partialX_def, funext h20]
  have h11 : ∀ t, iterPartial 1 1 F (t, y) = deriv (fun s ↦ partialY F (s, y)) t := fun t ↦ by
    rw [iterPartial_succ_left, iterPartial_zero_succ, iterPartial_zero_zero, partialX_def]
  have h21 : ∀ t, iterPartial 2 1 F (t, y) = deriv (deriv (fun s ↦ partialY F (s, y))) t :=
    fun t ↦ by rw [iterPartial_succ_left, partialX_def, funext h11]
  exact ⟨h10 x, h30, partialX_def _ _, by rw [iterPartial_succ_left, partialX_def, funext h21]⟩

private lemma pair_coeff_powerTilingAux {u v w x y : ℝ}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hsum : u + v + w = 3) (hy : 0 < y) :
    ((y ^ (2 - u) / ((u - v) * (u - w))) * ((2 - v) * y ^ (1 - v) / ((v - w) * (v - u))) -
        (y ^ (2 - v) / ((v - w) * (v - u))) * ((2 - u) * y ^ (1 - u) / ((u - v) * (u - w)))) *
      (v - u) * x ^ (2 - w) = y ^ w * x ^ (2 - w) / ((w - u) * (w - v)) := by
  have hyuv : y ^ (2 - u) * y ^ (1 - v) = y ^ w := by
    rw [← Real.rpow_add hy, show (2 - u) + (1 - v) = w by linarith]
  have hyvu : y ^ (2 - v) * y ^ (1 - u) = y ^ w := by
    rw [← Real.rpow_add hy, show (2 - v) + (1 - u) = w by linarith]
  have hw_eq : w = 3 - u - v := by linarith
  rw [div_mul_div_comm (y ^ (2 - u)), div_mul_div_comm (y ^ (2 - v)),
    show y ^ (2 - u) * ((2 - v) * y ^ (1 - v)) = (2 - v) * (y ^ (2 - u) * y ^ (1 - v)) by ring,
    show y ^ (2 - v) * ((2 - u) * y ^ (1 - u)) = (2 - u) * (y ^ (2 - v) * y ^ (1 - u)) by ring,
    hyuv, hyvu]
  have hden1 : u - w ≠ 0 := sub_ne_zero.mpr hwu.symm
  have hden2 : v - w ≠ 0 := sub_ne_zero.mpr hvw
  have hden3 : w - u ≠ 0 := sub_ne_zero.mpr hwu
  have hden4 : w - v ≠ 0 := sub_ne_zero.mpr hvw.symm
  field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr huv.symm, hden1, hden2, hden3, hden4]
  nth_rw 2 [hw_eq]; nth_rw 2 [hw_eq]; nth_rw 2 [hw_eq]; nth_rw 2 [hw_eq]; ring

private lemma det_partner_powerTilingAux {a b c x y : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    (hx : 0 < x) (hy : 0 < y) :
    (Matrix.of ![![powerTilingAux a b c (x, y), partialX (powerTilingAux a b c) (x, y)],
        ![partialY (powerTilingAux a b c) (x, y),
          partialX (partialY (powerTilingAux a b c)) (x, y)]]).det =
      powerTilingAux a b c (y, x) := by
  let F := powerTilingAux a b c
  let k₁ := y ^ (2 - a) / ((a - b) * (a - c)); let k₂ := y ^ (2 - b) / ((b - c) * (b - a))
  let k₃ := y ^ (2 - c) / ((c - a) * (c - b))
  let m₁ := (2 - a) * y ^ (1 - a) / ((a - b) * (a - c))
  let m₂ := (2 - b) * y ^ (1 - b) / ((b - c) * (b - a))
  let m₃ := (2 - c) * y ^ (1 - c) / ((c - a) * (c - b))
  have hF_slice : (fun t ↦ F (t, y)) = fun t ↦ k₁ * t ^ a + k₂ * t ^ b + k₃ * t ^ c :=
    funext fun t ↦ by simp only [F, powerTilingAux, k₁, k₂, k₃]; ring
  have hFy_slice : (fun t ↦ partialY F (t, y)) = fun t ↦ m₁ * t ^ a + m₂ * t ^ b + m₃ * t ^ c :=
    funext fun t ↦ partialY_powerTilingAux hy
  have hF0 : powerTilingAux a b c (x, y) = k₁ * x ^ a + k₂ * x ^ b + k₃ * x ^ c :=
    congrFun hF_slice x
  have hFy0 : partialY (powerTilingAux a b c) (x, y) = m₁ * x ^ a + m₂ * x ^ b + m₃ * x ^ c :=
    congrFun hFy_slice x
  have ⟨hFx, _, hFxy, _⟩ := iterPartial_x_eq_deriv_slice F x y
  rw [Matrix.det_fin_two_of, hFx, hFxy, hF_slice, hFy_slice,
    linComb3_partialX k₁ k₂ k₃ hx, linComb3_partialX m₁ m₂ m₃ hx, hF0, hFy0]
  have hxp : ∀ p q r : ℝ, p + (q - 1) = r → x ^ p * x ^ (q - 1) = x ^ r :=
    fun p q r h ↦ by rw [← Real.rpow_add hx, h]
  calc (k₁ * x ^ a + k₂ * x ^ b + k₃ * x ^ c) *
          (m₁ * (a * x ^ (a - 1)) + m₂ * (b * x ^ (b - 1)) + m₃ * (c * x ^ (c - 1))) -
          (k₁ * (a * x ^ (a - 1)) + k₂ * (b * x ^ (b - 1)) + k₃ * (c * x ^ (c - 1))) *
          (m₁ * x ^ a + m₂ * x ^ b + m₃ * x ^ c)
      = k₂ * m₃ * (c * (x ^ b * x ^ (c - 1)) - b * (x ^ c * x ^ (b - 1))) +
          k₃ * m₂ * (b * (x ^ c * x ^ (b - 1)) - c * (x ^ b * x ^ (c - 1))) +
          k₃ * m₁ * (a * (x ^ c * x ^ (a - 1)) - c * (x ^ a * x ^ (c - 1))) +
          k₁ * m₃ * (c * (x ^ a * x ^ (c - 1)) - a * (x ^ c * x ^ (a - 1))) +
          k₁ * m₂ * (b * (x ^ a * x ^ (b - 1)) - a * (x ^ b * x ^ (a - 1))) +
          k₂ * m₁ * (a * (x ^ b * x ^ (a - 1)) - b * (x ^ a * x ^ (b - 1))) := by ring
    _ = (k₂ * m₃ - k₃ * m₂) * (c - b) * x ^ (2 - a) +
          (k₃ * m₁ - k₁ * m₃) * (a - c) * x ^ (2 - b) +
          (k₁ * m₂ - k₂ * m₁) * (b - a) * x ^ (2 - c) := by
          rw [hxp b c (2 - a) (by linarith), hxp c b (2 - a) (by linarith),
            hxp c a (2 - b) (by linarith), hxp a c (2 - b) (by linarith),
            hxp a b (2 - c) (by linarith), hxp b a (2 - c) (by linarith)]; ring
    _ = powerTilingAux a b c (y, x) := by
          rw [pair_coeff_powerTilingAux hbc hca hab (by linarith) hy,
            pair_coeff_powerTilingAux hca hab hbc (by linarith) hy,
            pair_coeff_powerTilingAux hab hbc hca hsum hy]; simp only [powerTilingAux]

/-- Exact evaluation of the reduced frieze ODE right-hand side for the homogeneous power-law
$\mathrm{SL}_3$-tiling $F(x, y)$ on $x, y > 0$ when $a, b, c$ are pairwise distinct and
$a + b + c = 3$: the $2 \times 2$ partner determinant equals $F(y, x)$, the division-free identity
$\det \begin{pmatrix} F & F_{xxx} \\ F_y & F_{xxxy} \end{pmatrix} =
\frac{2 - (ab + bc + ca)}{x^2} \det \begin{pmatrix} F & F_x \\ F_y & F_{xy} \end{pmatrix}$ holds,
and whenever $F(y, x) \ne 0$ the quotient equals $\frac{2 - (ab + bc + ca)}{4 x^2}$. -/
theorem powerCurve_frieze_ode_rhs {a b c x y : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    (hx : 0 < x) (hy : 0 < y) :
    let F : ℝ × ℝ → ℝ := fun p ↦
      p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
        p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
        p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b))
    (Matrix.of ![![F (x, y), partialX F (x, y)],
        ![partialY F (x, y), partialX (partialY F) (x, y)]]).det = F (y, x) ∧
      (Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
          ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det =
        ((2 - (a * b + b * c + c * a)) / x ^ 2) *
          (Matrix.of ![![F (x, y), partialX F (x, y)],
              ![partialY F (x, y), partialX (partialY F) (x, y)]]).det ∧
      (F (y, x) ≠ 0 →
        (1 / 4 : ℝ) *
            ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
                ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
              (Matrix.of ![![F (x, y), partialX F (x, y)],
                ![partialY F (x, y), partialX (partialY F) (x, y)]]).det) =
          (2 - (a * b + b * c + c * a)) / (4 * x ^ 2)) := by
  intro F
  have hF_eq : F = powerTilingAux a b c := rfl
  have hpartner : (Matrix.of ![![F (x, y), partialX F (x, y)],
      ![partialY F (x, y), partialX (partialY F) (x, y)]]).det = F (y, x) := by
    rw [hF_eq]; exact det_partner_powerTilingAux hab hbc hca hsum hx hy
  have hmul : (Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
        ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det =
      ((2 - (a * b + b * c + c * a)) / x ^ 2) *
        (Matrix.of ![![F (x, y), partialX F (x, y)],
            ![partialY F (x, y), partialX (partialY F) (x, y)]]).det := by
    let k₁ := y ^ (2 - a) / ((a - b) * (a - c)); let k₂ := y ^ (2 - b) / ((b - c) * (b - a))
    let k₃ := y ^ (2 - c) / ((c - a) * (c - b))
    let m₁ := (2 - a) * y ^ (1 - a) / ((a - b) * (a - c))
    let m₂ := (2 - b) * y ^ (1 - b) / ((b - c) * (b - a))
    let m₃ := (2 - c) * y ^ (1 - c) / ((c - a) * (c - b))
    have hF_slice : (fun t ↦ F (t, y)) = fun t ↦ k₁ * t ^ a + k₂ * t ^ b + k₃ * t ^ c :=
      funext fun t ↦ by simp only [F, k₁, k₂, k₃]; ring
    have hFy_slice : (fun t ↦ partialY F (t, y)) =
        fun t ↦ m₁ * t ^ a + m₂ * t ^ b + m₃ * t ^ c := by
      rw [hF_eq]; exact funext fun t ↦ partialY_powerTilingAux hy
    have ⟨hFx, hFxxx, hFxy, hFxxxy⟩ := iterPartial_x_eq_deriv_slice F x y
    have hu := linComb3_euler_ode hsum k₁ k₂ k₃ hx
    have hv := linComb3_euler_ode hsum m₁ m₂ m₃ hx
    dsimp only at hu hv
    rw [← congrFun hF_slice x] at hu; rw [← congrFun hFy_slice x] at hv
    rw [← hF_slice] at hu; rw [← hFy_slice] at hv
    rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, hFxxx, hFxxxy, hu, hv, ← hFx, ← hFxy]; ring
  refine ⟨hpartner, hmul, fun hFyx ↦ ?_⟩
  have hdet_ne : (Matrix.of ![![F (x, y), partialX F (x, y)],
      ![partialY F (x, y), partialX (partialY F) (x, y)]]).det ≠ 0 := by rwa [hpartner]
  rw [hmul, mul_div_cancel_right₀ _ hdet_ne]; ring

/-- Genuine-carrier counterexample to the literal sign in `\label{ex:posers2}` (line 658): at
$(a, b, c) = (3/2, 1, 1/2)$ and $(x, y) = (1, 2)$, all standing assumptions hold ($a, b, c$ are
pairwise distinct, $a + b + c = 3$, $ab + bc + ca = 11/4 > 1$, $x > 0$, $y > 0$, and the
$2 \times 2$ denominator determinant is strictly positive), the exact reduced frieze ODE
right-hand side equals $-3/16$, whereas the display $\frac{ab + bc + ca - 2}{4 x^2}$ equals
$+3/16 \ne -3/16$. -/
theorem powerCurve_frieze_ode_sign_counterexample :
    let a : ℝ := 3 / 2; let b : ℝ := 1; let c : ℝ := 1 / 2
    let x : ℝ := 1; let y : ℝ := 2
    let F : ℝ × ℝ → ℝ := fun p ↦
      p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
        p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
        p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b))
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ a + b + c = 3 ∧ 1 < a * b + b * c + c * a ∧ 0 < x ∧ 0 < y ∧
      0 < (Matrix.of ![![F (x, y), partialX F (x, y)],
            ![partialY F (x, y), partialX (partialY F) (x, y)]]).det ∧
      (1 / 4 : ℝ) *
          ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
              ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
            (Matrix.of ![![F (x, y), partialX F (x, y)],
              ![partialY F (x, y), partialX (partialY F) (x, y)]]).det) = -3 / 16 ∧
      (a * b + b * c + c * a - 2) / (4 * x ^ 2) = 3 / 16 ∧
      (1 / 4 : ℝ) *
          ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
              ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
            (Matrix.of ![![F (x, y), partialX F (x, y)],
              ![partialY F (x, y), partialX (partialY F) (x, y)]]).det) ≠
        (a * b + b * c + c * a - 2) / (4 * x ^ 2) := by
  intro a b c x y F
  have hab : a ≠ b := by norm_num [a, b]
  have hbc : b ≠ c := by norm_num [b, c]
  have hca : c ≠ a := by norm_num [c, a]
  have hsum : a + b + c = 3 := by norm_num [a, b, c]
  have hgt : 1 < a * b + b * c + c * a := by norm_num [a, b, c]
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]
  have ⟨hpartner, _, hquot⟩ := powerCurve_frieze_ode_rhs hab hbc hca hsum hx hy
  dsimp only at hpartner hquot
  have hFyx_pos : 0 < F (y, x) := by
    dsimp [F, a, b, c, x, y]
    rw [Real.one_rpow, Real.one_rpow, Real.one_rpow]
    have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h32, Real.rpow_one, ← Real.sqrt_eq_rpow,
      show 2 * Real.sqrt 2 * 1 / ((3 / 2 - 1) * (3 / 2 - 1 / 2)) +
          2 * 1 / ((1 - 1 / 2) * (1 - 3 / 2)) +
          Real.sqrt 2 * 1 / ((1 / 2 - 3 / 2) * (1 / 2 - 1)) = 6 * Real.sqrt 2 - 8 by ring]
    have h64 : (8 : ℝ) ^ 2 < (6 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hdet_pos : 0 < (Matrix.of ![![F (x, y), partialX F (x, y)],
      ![partialY F (x, y), partialX (partialY F) (x, y)]]).det := by rwa [hpartner]
  have hrhs : (1 / 4 : ℝ) *
      ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
          ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
        (Matrix.of ![![F (x, y), partialX F (x, y)],
          ![partialY F (x, y), partialX (partialY F) (x, y)]]).det) = -3 / 16 := by
    rw [hquot hFyx_pos.ne']; norm_num [a, b, c, x]
  have hdisp : (a * b + b * c + c * a - 2) / (4 * x ^ 2) = 3 / 16 := by norm_num [a, b, c, x]
  exact ⟨hab, hbc, hca, hsum, hgt, hx, hy, hdet_pos, hrhs, hdisp, by rw [hrhs, hdisp]; norm_num⟩

/-- Sum-of-squares identity for the characteristic discriminant of the repaired power-curve
frieze ODE when $a + b + c = 3$:
$3 - (ab + bc + ca) = \frac{(a - b)^2 + (b - c)^2 + (c - a)^2}{6}$. -/
theorem powerCurve_discriminant_eq {a b c : ℝ} (hsum : a + b + c = 3) :
    3 - (a * b + b * c + c * a) = ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 6 := by
  have hsq : (a + b + c) ^ 2 = 9 := by rw [hsum]; norm_num
  linarith

/-- Strict positivity $3 - (ab + bc + ca) > 0$ for any $a, b, c \in \mathbb{R}$ with
$a + b + c = 3$ and $a \ne b$ (in particular, for all pairwise distinct triples without any
extra lower bound on $ab + bc + ca$). -/
theorem powerCurve_discriminant_pos {a b c : ℝ} (hab : a ≠ b) (hsum : a + b + c = 3) :
    0 < 3 - (a * b + b * c + c * a) := by
  rw [powerCurve_discriminant_eq hsum]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Repaired homogeneous Euler–Cauchy frieze for the power-law $\mathrm{SL}_3$-tiling: for any
pairwise distinct $a, b, c \in \mathbb{R}$ with $a + b + c = 3$, the exponents
$\beta_1 = \frac{1 - \sqrt{3 - (ab + bc + ca)}}{2}$ and
$\beta_2 = \frac{1 + \sqrt{3 - (ab + bc + ca)}}{2}$ satisfy $\beta_1 < \beta_2$ and
$\beta_1 + \beta_2 = 1$, and for $x, y > 0$ with $x \ne y$ the frieze
`H = eulerPowerFrieze β₁ β₂` is nonvanishing and satisfies the exact equation of
`continuousFrieze_from_sl3Tiling_ode`:
$\frac{H_{xx}(x, y)}{H(x, y)} = \frac{2 - (ab + bc + ca)}{4 x^2}$ (matching
$\frac{1}{4} \frac{\det[[F, F_{xxx}], [F_y, F_{xxxy}]]}{\det[[F, F_x], [F_y, F_{xy}]]}$ whenever
$F(y, x) \ne 0$). -/
theorem powerCurve_repaired_frieze_ode {a b c x y : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hsum : a + b + c = 3)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    let d : ℝ := 3 - (a * b + b * c + c * a)
    let β₁ : ℝ := (1 - Real.sqrt d) / 2; let β₂ : ℝ := (1 + Real.sqrt d) / 2
    let H : ℝ × ℝ → ℝ := eulerPowerFrieze β₁ β₂
    let F : ℝ × ℝ → ℝ := fun p ↦
      p.1 ^ a * p.2 ^ (2 - a) / ((a - b) * (a - c)) +
        p.1 ^ b * p.2 ^ (2 - b) / ((b - c) * (b - a)) +
        p.1 ^ c * p.2 ^ (2 - c) / ((c - a) * (c - b))
    β₁ < β₂ ∧ β₁ + β₂ = 1 ∧ H (x, y) ≠ 0 ∧
      partialX (partialX H) (x, y) / H (x, y) = (2 - (a * b + b * c + c * a)) / (4 * x ^ 2) ∧
      (F (y, x) ≠ 0 →
        partialX (partialX H) (x, y) / H (x, y) =
          (1 / 4 : ℝ) *
            ((Matrix.of ![![F (x, y), iterPartial 3 0 F (x, y)],
                ![partialY F (x, y), iterPartial 3 1 F (x, y)]]).det /
              (Matrix.of ![![F (x, y), partialX F (x, y)],
                ![partialY F (x, y), partialX (partialY F) (x, y)]]).det)) := by
  intro d β₁ β₂ H F
  have hd_pos : 0 < d := powerCurve_discriminant_pos hab hsum
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hβ_lt : β₁ < β₂ := by dsimp [β₁, β₂]; linarith
  have hβ_sum : β₁ + β₂ = 1 := by dsimp [β₁, β₂]; ring
  have hH_ne : H (x, y) ≠ 0 := by
    change eulerPowerFrieze β₁ β₂ (x, y) ≠ 0
    rw [eulerPowerFrieze_apply]
    refine div_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_) (sub_pos.mpr hβ_lt).ne'
    have hrpow_eq : x ^ (β₂ - β₁) = y ^ (β₂ - β₁) := by
      rw [Real.rpow_sub hx, Real.rpow_sub hy]
      field_simp [(Real.rpow_pos_of_pos hx β₁).ne', (Real.rpow_pos_of_pos hy β₁).ne']
      linarith
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact (Real.rpow_lt_rpow hx.le hlt (sub_pos.mpr hβ_lt)).ne hrpow_eq
    · exact (Real.rpow_lt_rpow hy.le hgt (sub_pos.mpr hβ_lt)).ne' hrpow_eq
  have ⟨hode, _⟩ := eulerPowerFrieze_ode_and_frieze hβ_lt hβ_sum hx hy
  have hprod_β : β₁ * (β₁ - 1) = (2 - (a * b + b * c + c * a)) / 4 := by
    calc β₁ * (β₁ - 1) = (Real.sqrt d ^ 2 - 1) / 4 := by dsimp [β₁]; ring
      _ = (2 - (a * b + b * c + c * a)) / 4 := by rw [Real.sq_sqrt hd_pos.le]; dsimp [d]; ring
  have hquot_H : partialX (partialX H) (x, y) / H (x, y) =
      (2 - (a * b + b * c + c * a)) / (4 * x ^ 2) := by
    dsimp [H]; rw [hode, mul_div_cancel_right₀ _ hH_ne, hprod_β]; ring
  have ⟨_, _, hquot_F⟩ := powerCurve_frieze_ode_rhs hab hbc hca hsum hx hy
  exact ⟨hβ_lt, hβ_sum, hH_ne, hquot_H, fun hFyx ↦ hquot_H.trans (hquot_F hFyx).symm⟩

end Papers.arxiv_2603_19872
