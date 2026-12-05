module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Jingwei Hu, "An explicit,
   energy-conserving particle-in-cell scheme for relativistic plasmas", arXiv:2605.18542 (v1),
   https://arxiv.org/abs/2605.18542v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18542.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relativistic Velocity-Averaging Schemes and Higuera–Cary Analytic Inversion

This module formalizes the three relativistic particle velocity-averaging formulas (Boris, Vay,
and Higuera–Cary) and proves the exact analytic inversion formulas for both the linear Boris
magnetic rotation and the nonlinear Higuera–Cary relativistic half-step push from Ricketson and
Hu (`arXiv:2605.18542v1`).

## Main declarations

- `borisAvgVel`, `vayAvgVel`, `higueraCaryAvgVel`: Velocity-averaging definitions for the
  relativistic Boris, Vay, and Higuera–Cary particle integrators.
- `borisRotationSolve`, `borisRotationSolve_iff`: Exact analytic solution of the linear vector
  equation $\mathbf{v} = \mathbf{a} + \mathbf{v} \times \mathbf{b}$.
- `higueraCaryGammaSq`, `one_le_higueraCaryGammaSq`, `higueraCaryGammaSq_quadratic`,
  `higueraCaryGammaSq_unique`: Closed-form quadratic root for $(\gamma_p^*)^2$, lower bound
  $(\gamma_p^*)^2 \ge 1$, and root uniqueness among $\sigma \ge 1$.
- `higueraCaryHalfStep`, `lorentzFactor_higueraCaryHalfStep`, `higueraCaryHalfStep_iff`,
  `higueraCaryStep_iff`: Closed-form analytic inversion and uniqueness for the nonlinearly
  implicit Higuera–Cary velocity update.

## Source correspondence

- `main.tex`, Section 2.3 (`eq:gen_integrator`,
  `eq:relBoris_vbardef`, `eq:Vay_vbardef`, `eq:HC_vbardef`) and Appendix A (`sec:App_VHCtrick`,
  `eq:vac_init`–`eq:upstar_expr`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_18542

open scoped RealInnerProductSpace

public section

/-! ### Relativistic velocity-averaging choices -/

/-- Relativistic Boris time-centered velocity
$\bar{\mathbf{v}}_p^{\mathrm{Boris}} = \mathbf{u}_p^{n+1/2} / \bar{\gamma}_p^{\mathrm{Boris}}$,
where $\mathbf{u}_p^{n+1/2} = \frac{1}{2}(\mathbf{u}_p^n + \mathbf{u}_p^{n+1})$ and
$\bar{\gamma}_p^{\mathrm{Boris}} = \gamma(c, \mathbf{u}_p^n + \frac{\Delta t}{2}\mathbf{E}_p)$. -/
noncomputable def borisAvgVel (c dt : ℝ) (un unext Ep : Vec3) : Vec3 :=
  (lorentzFactor c (un + (dt / 2) • Ep))⁻¹ • ((1 / 2 : ℝ) • (un + unext))

lemma borisAvgVel_def (c dt : ℝ) (un unext Ep : Vec3) :
    borisAvgVel c dt un unext Ep =
      (lorentzFactor c (un + (dt / 2) • Ep))⁻¹ • ((1 / 2 : ℝ) • (un + unext)) := by
  unfold borisAvgVel; rfl

/-- Vay time-centered velocity
$\bar{\mathbf{v}}_p^{\mathrm{Vay}} = \frac{1}{2}(\mathbf{u}_p^{n+1}/\gamma_p^{n+1} +
\mathbf{u}_p^n/\gamma_p^n)$. -/
noncomputable def vayAvgVel (c : ℝ) (un unext : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (properToVel c unext + properToVel c un)

lemma vayAvgVel_def (c : ℝ) (un unext : Vec3) :
    vayAvgVel c un unext = (1 / 2 : ℝ) • (properToVel c unext + properToVel c un) := by
  unfold vayAvgVel; rfl

/-- Higuera–Cary time-centered velocity
$\bar{\mathbf{v}}_p^{\mathrm{HC}} = \mathbf{u}_p^{n+1/2} / \gamma_p^{n+1/2}$,
where $\mathbf{u}_p^{n+1/2} = \frac{1}{2}(\mathbf{u}_p^n + \mathbf{u}_p^{n+1})$. -/
noncomputable def higueraCaryAvgVel (c : ℝ) (un unext : Vec3) : Vec3 :=
  properToVel c ((1 / 2 : ℝ) • (un + unext))

lemma higueraCaryAvgVel_def (c : ℝ) (un unext : Vec3) :
    higueraCaryAvgVel c un unext = properToVel c ((1 / 2 : ℝ) • (un + unext)) := by
  unfold higueraCaryAvgVel; rfl

/-! ### Analytic inversion of the linear Boris rotation -/

/-- Closed-form solution $\mathbf{v} = \frac{\mathbf{a} + (\mathbf{a} \cdot \mathbf{b})\mathbf{b}
+ \mathbf{a} \times \mathbf{b}}{1 + \|\mathbf{b}\|^2}$ to the linear rotation equation
$\mathbf{v} = \mathbf{a} + \mathbf{v} \times \mathbf{b}$. -/
noncomputable def borisRotationSolve (a b : Vec3) : Vec3 :=
  (1 + ‖b‖ ^ 2)⁻¹ • (a + ⟪a, b⟫ • b + vecCross a b)

lemma borisRotationSolve_def (a b : Vec3) :
    borisRotationSolve a b = (1 + ‖b‖ ^ 2)⁻¹ • (a + ⟪a, b⟫ • b + vecCross a b) := by
  unfold borisRotationSolve; rfl

private lemma one_add_norm_sq_pos (b : Vec3) : 0 < 1 + ‖b‖ ^ 2 := by
  linarith [sq_nonneg ‖b‖]

/-- Analytic inversion of the linear Boris rotation: for any $\mathbf{v}, \mathbf{a}, \mathbf{b}
\in \mathbb{R}^3$, $\mathbf{v} = \mathbf{a} + \mathbf{v} \times \mathbf{b}$ holds if and only
if $\mathbf{v} = \mathrm{borisRotationSolve}(\mathbf{a}, \mathbf{b})$. -/
theorem borisRotationSolve_iff (v a b : Vec3) :
    v = a + vecCross v b ↔ v = borisRotationSolve a b := by
  have hden_pos : 0 < 1 + ‖b‖ ^ 2 := one_add_norm_sq_pos b
  have hden_ne : 1 + ‖b‖ ^ 2 ≠ 0 := ne_of_gt hden_pos
  constructor
  · intro hv
    have hinner : ⟪v, b⟫ = ⟪a, b⟫ := by
      calc
        ⟪v, b⟫ = ⟪a + vecCross v b, b⟫ := congrArg (fun w ↦ ⟪w, b⟫) hv
        _ = ⟪a, b⟫ + ⟪vecCross v b, b⟫ := inner_add_left a (vecCross v b) b
        _ = ⟪a, b⟫ + ⟪b, vecCross v b⟫ := by rw [real_inner_comm (vecCross v b) b]
        _ = ⟪a, b⟫ := by simp
    have hcross : vecCross v b = vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • v := by
      calc
        vecCross v b = vecCross (a + vecCross v b) b := congrArg (fun w ↦ vecCross w b) hv
        _ = vecCross a b + vecCross (vecCross v b) b := vecCross_add_left a (vecCross v b) b
        _ = vecCross a b + (⟪v, b⟫ • b - ⟪b, b⟫ • v) := by rw [vecCross_vecCross]
        _ = vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • v := by
            rw [hinner, real_inner_self_eq_norm_sq, add_sub_assoc]
    have hmul : (1 + ‖b‖ ^ 2) • v = a + ⟪a, b⟫ • b + vecCross a b := by
      calc
        (1 + ‖b‖ ^ 2) • v = v + ‖b‖ ^ 2 • v := by rw [add_smul, one_smul]
        _ = (a + vecCross v b) + ‖b‖ ^ 2 • v := by nth_rw 1 [hv]
        _ = (a + (vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • v)) + ‖b‖ ^ 2 • v := by rw [hcross]
        _ = a + ⟪a, b⟫ • b + vecCross a b := by abel
    rw [borisRotationSolve_def, ← hmul, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  · intro hv
    rw [hv, borisRotationSolve_def]
    have hcross :
        vecCross ((1 + ‖b‖ ^ 2)⁻¹ • (a + ⟪a, b⟫ • b + vecCross a b)) b =
          (1 + ‖b‖ ^ 2)⁻¹ • (vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • a) := by
      rw [vecCross_smul_left, vecCross_add_left, vecCross_add_left, vecCross_smul_left,
        vecCross_self, smul_zero, add_zero, vecCross_vecCross, real_inner_self_eq_norm_sq,
        add_sub_assoc]
    rw [hcross]
    have ha : a = (1 + ‖b‖ ^ 2)⁻¹ • ((1 + ‖b‖ ^ 2) • a) := by
      rw [smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
    calc
      (1 + ‖b‖ ^ 2)⁻¹ • (a + ⟪a, b⟫ • b + vecCross a b)
          = (1 + ‖b‖ ^ 2)⁻¹ •
              ((1 + ‖b‖ ^ 2) • a + (vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • a)) := by
            congr 1
            rw [add_smul, one_smul]
            abel
      _ = (1 + ‖b‖ ^ 2)⁻¹ • ((1 + ‖b‖ ^ 2) • a) +
            (1 + ‖b‖ ^ 2)⁻¹ • (vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • a) := smul_add _ _ _
      _ = a + (1 + ‖b‖ ^ 2)⁻¹ • (vecCross a b + ⟪a, b⟫ • b - ‖b‖ ^ 2 • a) := by rw [← ha]

private lemma norm_borisRotationSolve_sq (a b : Vec3) :
    ‖borisRotationSolve a b‖ ^ 2 = (1 + ‖b‖ ^ 2)⁻¹ * (‖a‖ ^ 2 + ⟪a, b⟫ ^ 2) := by
  have heq : borisRotationSolve a b = a + vecCross (borisRotationSolve a b) b :=
    (borisRotationSolve_iff (borisRotationSolve a b) a b).mpr rfl
  have hnorm_inner : ‖borisRotationSolve a b‖ ^ 2 = ⟪a, borisRotationSolve a b⟫ := by
    calc
      ‖borisRotationSolve a b‖ ^ 2 = ⟪borisRotationSolve a b, borisRotationSolve a b⟫ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ⟪a + vecCross (borisRotationSolve a b) b, borisRotationSolve a b⟫ := by
          nth_rw 1 [heq]
      _ = ⟪a, borisRotationSolve a b⟫ +
            ⟪vecCross (borisRotationSolve a b) b, borisRotationSolve a b⟫ :=
          inner_add_left _ _ _
      _ = ⟪a, borisRotationSolve a b⟫ := by
          rw [real_inner_comm (borisRotationSolve a b) (vecCross (borisRotationSolve a b) b),
            inner_self_vecCross, add_zero]
  rw [hnorm_inner, borisRotationSolve_def, inner_smul_right, inner_add_right, inner_add_right,
    inner_smul_right, inner_self_vecCross, add_zero, real_inner_self_eq_norm_sq]
  ring

/-! ### Analytic inversion of the nonlinear Higuera–Cary half-step push -/

/-- Closed-form squared Lorentz factor $(\gamma_p^*)^2$ solving the Higuera–Cary quartic
consistency equation for effective electric impulse $\bar{\mathbf{a}}$ and magnetic impulse
$\bar{\mathbf{b}}$. -/
noncomputable def higueraCaryGammaSq (c : ℝ) (abar bbar : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2 +
    Real.sqrt ((lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2) ^ 2 +
      4 * (‖bbar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2 / c ^ 2)))

lemma higueraCaryGammaSq_def (c : ℝ) (abar bbar : Vec3) :
    higueraCaryGammaSq c abar bbar =
      (1 / 2 : ℝ) * (lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2 +
        Real.sqrt ((lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2) ^ 2 +
          4 * (‖bbar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2 / c ^ 2))) := by
  unfold higueraCaryGammaSq; rfl

/-- The Higuera–Cary squared Lorentz factor satisfies $(\gamma_p^*)^2 \ge 1$. -/
theorem one_le_higueraCaryGammaSq {c : ℝ} (hc : c ≠ 0) (abar bbar : Vec3) :
    1 ≤ higueraCaryGammaSq c abar bbar := by
  have _ := hc
  rw [higueraCaryGammaSq_def]
  have hγa : lorentzFactor c abar ^ 2 = 1 + ‖abar‖ ^ 2 / c ^ 2 := sq_lorentzFactor c abar
  have ha_nonneg : 0 ≤ ‖abar‖ ^ 2 / c ^ 2 := div_nonneg (sq_nonneg ‖abar‖) (sq_nonneg c)
  have hab_nonneg : 0 ≤ ⟪abar, bbar⟫ ^ 2 / c ^ 2 :=
    div_nonneg (sq_nonneg ⟪abar, bbar⟫) (sq_nonneg c)
  have hsq :
      (2 - (lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2)) ^ 2 ≤
        (lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2) ^ 2 +
          4 * (‖bbar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2 / c ^ 2) := by
    rw [hγa]
    nlinarith
  have hsqrt :
      2 - (lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2) ≤
        Real.sqrt ((lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2) ^ 2 +
          4 * (‖bbar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2 / c ^ 2)) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-- The quantity $\sigma = \mathrm{higueraCaryGammaSq}(c, \bar{\mathbf{a}}, \bar{\mathbf{b}})$
satisfies the Higuera–Cary quadratic equation
$\sigma^2 + (\|\bar{\mathbf{b}}\|^2 - 1 - \|\bar{\mathbf{a}}\|^2 / c^2)\sigma -
\|\bar{\mathbf{b}}\|^2 - \langle\bar{\mathbf{a}}, \bar{\mathbf{b}}\rangle^2 / c^2 = 0$. -/
theorem higueraCaryGammaSq_quadratic {c : ℝ} (hc : c ≠ 0) (abar bbar : Vec3) :
    higueraCaryGammaSq c abar bbar ^ 2 +
      (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2) * higueraCaryGammaSq c abar bbar -
      ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2 = 0 := by
  have _ := hc
  rw [higueraCaryGammaSq_def]
  have hγa : lorentzFactor c abar ^ 2 = 1 + ‖abar‖ ^ 2 / c ^ 2 := sq_lorentzFactor c abar
  set x := lorentzFactor c abar ^ 2 - ‖bbar‖ ^ 2
  set q := ‖bbar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2 / c ^ 2
  have hq_nonneg : 0 ≤ q :=
    add_nonneg (sq_nonneg ‖bbar‖) (div_nonneg (sq_nonneg ⟪abar, bbar⟫) (sq_nonneg c))
  have hrad_nonneg : 0 ≤ x ^ 2 + 4 * q := by linarith [sq_nonneg x]
  have hsqrt_sq : Real.sqrt (x ^ 2 + 4 * q) ^ 2 = x ^ 2 + 4 * q := Real.sq_sqrt hrad_nonneg
  have hcoeff : ‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2 = -x := by
    dsimp [x]
    rw [hγa]
    ring
  rw [hcoeff]
  set s := Real.sqrt (x ^ 2 + 4 * q)
  have hgoal :
      ((1 / 2 : ℝ) * (x + s)) ^ 2 + -x * ((1 / 2 : ℝ) * (x + s)) -
        ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2 =
      (1 / 4 : ℝ) * (s ^ 2 - (x ^ 2 + 4 * q)) := by
    dsimp [q]
    ring
  rw [hgoal, hsqrt_sq]
  ring

/-- Uniqueness of the physical root: any $\sigma \ge 1$ satisfying the Higuera–Cary quadratic
equation equals $\mathrm{higueraCaryGammaSq}(c, \bar{\mathbf{a}}, \bar{\mathbf{b}})$. -/
theorem higueraCaryGammaSq_unique {c : ℝ} (hc : c ≠ 0) (abar bbar : Vec3) {σ : ℝ}
    (hσ1 : 1 ≤ σ)
    (hq : σ ^ 2 + (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2) * σ -
      ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2 = 0) :
    σ = higueraCaryGammaSq c abar bbar := by
  set σ₀ := higueraCaryGammaSq c abar bbar
  have hq₀ :
      σ₀ ^ 2 + (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2) * σ₀ -
        ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2 = 0 :=
    higueraCaryGammaSq_quadratic hc abar bbar
  have hσ₀1 : 1 ≤ σ₀ := one_le_higueraCaryGammaSq hc abar bbar
  have hdiff : (σ - σ₀) * (σ + σ₀ + (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2)) = 0 := by
    linear_combination hq - hq₀
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hvieta : σ * σ₀ + ‖bbar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2 / c ^ 2 = 0 := by
      linear_combination σ * h2 - hq
    have hb_nonneg : 0 ≤ ‖bbar‖ ^ 2 := sq_nonneg ‖bbar‖
    have hab_nonneg : 0 ≤ ⟪abar, bbar⟫ ^ 2 / c ^ 2 :=
      div_nonneg (sq_nonneg ⟪abar, bbar⟫) (sq_nonneg c)
    nlinarith

/-- Explicit analytic half-step proper velocity $\mathbf{u}_p^*$ for the Higuera–Cary update. -/
noncomputable def higueraCaryHalfStep (c dt : ℝ) (un Ep Bp : Vec3) : Vec3 :=
  let abar := un + (dt / 2) • Ep
  let bbar := (dt / 2) • Bp
  let γs := Real.sqrt (higueraCaryGammaSq c abar bbar)
  borisRotationSolve abar (γs⁻¹ • bbar)

lemma higueraCaryHalfStep_def (c dt : ℝ) (un Ep Bp : Vec3) :
    higueraCaryHalfStep c dt un Ep Bp =
      let abar := un + (dt / 2) • Ep
      let bbar := (dt / 2) • Bp
      let γs := Real.sqrt (higueraCaryGammaSq c abar bbar)
      borisRotationSolve abar (γs⁻¹ • bbar) := by
  unfold higueraCaryHalfStep; rfl

/-- The Lorentz factor of the explicit Higuera–Cary half-step proper velocity equals
$\sqrt{\mathrm{higueraCaryGammaSq}(c, \bar{\mathbf{a}}, \bar{\mathbf{b}})}$. -/
theorem lorentzFactor_higueraCaryHalfStep {c : ℝ} (hc : 0 < c) (dt : ℝ) (un Ep Bp : Vec3) :
    lorentzFactor c (higueraCaryHalfStep c dt un Ep Bp) =
      Real.sqrt (higueraCaryGammaSq c (un + (dt / 2) • Ep) ((dt / 2) • Bp)) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt hc2_pos
  set abar := un + (dt / 2) • Ep
  set bbar := (dt / 2) • Bp
  set σ := higueraCaryGammaSq c abar bbar
  set γs := Real.sqrt σ
  have hσ1 : 1 ≤ σ := one_le_higueraCaryGammaSq hc_ne abar bbar
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hγs_sq : γs ^ 2 = σ := Real.sq_sqrt (le_of_lt hσ_pos)
  have hq :
      σ ^ 2 + (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2) * σ -
        ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2 = 0 :=
    higueraCaryGammaSq_quadratic hc_ne abar bbar
  have hden_pos : 0 < σ + ‖bbar‖ ^ 2 := by linarith [sq_nonneg ‖bbar‖]
  have hden_ne : σ + ‖bbar‖ ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hnorm_ustar :
      ‖higueraCaryHalfStep c dt un Ep Bp‖ ^ 2 =
        (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) / (σ + ‖bbar‖ ^ 2) := by
    rw [higueraCaryHalfStep_def]
    dsimp only
    rw [norm_borisRotationSolve_sq, norm_smul, Real.norm_eq_abs, inner_smul_right]
    have hinv_sq : (|γs⁻¹| * ‖bbar‖) ^ 2 = ‖bbar‖ ^ 2 / σ := by
      rw [mul_pow, sq_abs, inv_pow, hγs_sq, div_eq_inv_mul]
    have hinner_sq : (γs⁻¹ * ⟪abar, bbar⟫) ^ 2 = ⟪abar, bbar⟫ ^ 2 / σ := by
      rw [mul_pow, inv_pow, hγs_sq, div_eq_inv_mul]
    rw [hinv_sq, hinner_sq]
    field_simp [hσ_ne, hden_ne]
    rfl
  have hq_cleared :
      c ^ 2 * σ ^ 2 + (‖bbar‖ ^ 2 * c ^ 2 - c ^ 2 - ‖abar‖ ^ 2) * σ -
        ‖bbar‖ ^ 2 * c ^ 2 - ⟪abar, bbar⟫ ^ 2 = 0 := by
    field_simp [hc2_ne] at hq
    linear_combination hq
  have hlorentz_sq : lorentzFactor c (higueraCaryHalfStep c dt un Ep Bp) ^ 2 = σ := by
    have hden_c2 : (σ + ‖bbar‖ ^ 2) * c ^ 2 ≠ 0 := mul_ne_zero hden_ne hc2_ne
    have hfrac :
        1 + ((σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) / (σ + ‖bbar‖ ^ 2)) / c ^ 2 = σ := by
      rw [div_div, one_add_div hden_c2, div_eq_iff hden_c2]
      linear_combination -hq_cleared
    rw [sq_lorentzFactor, hnorm_ustar]
    exact hfrac
  calc
    lorentzFactor c (higueraCaryHalfStep c dt un Ep Bp)
        = Real.sqrt (lorentzFactor c (higueraCaryHalfStep c dt un Ep Bp) ^ 2) :=
          (Real.sqrt_sq (le_of_lt (lorentzFactor_pos c _))).symm
    _ = Real.sqrt σ := by rw [hlorentz_sq]

private lemma halfStep_rhs_eq (c dt : ℝ) (un ustar Ep Bp : Vec3) :
    un + (dt / 2) • (Ep + vecCross (properToVel c ustar) Bp) =
      (un + (dt / 2) • Ep) +
        vecCross ustar ((lorentzFactor c ustar)⁻¹ • ((dt / 2) • Bp)) := by
  rw [smul_add, ← add_assoc, properToVel_def, vecCross_smul_left, smul_smul, mul_comm,
    ← smul_smul, ← vecCross_smul_right, ← vecCross_smul_right]

/-- Exact analytic inversion and uniqueness for the nonlinear Higuera–Cary half-step push:
$\mathbf{u}_p^* = \mathbf{u}_p^n + \frac{\Delta t}{2}(\mathbf{E}_p +
\frac{\mathbf{u}_p^*}{\gamma_p^*} \times \mathbf{B}_p)$ holds if and only if
$\mathbf{u}_p^* = \mathrm{higueraCaryHalfStep}(c, \Delta t, \mathbf{u}_p^n, \mathbf{E}_p,
\mathbf{B}_p)$. -/
theorem higueraCaryHalfStep_iff {c : ℝ} (hc : 0 < c) (dt : ℝ) (un ustar Ep Bp : Vec3) :
    ustar = un + (dt / 2) • (Ep + vecCross (properToVel c ustar) Bp) ↔
      ustar = higueraCaryHalfStep c dt un Ep Bp := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt hc2_pos
  set abar := un + (dt / 2) • Ep
  set bbar := (dt / 2) • Bp
  constructor
  · intro h
    rw [halfStep_rhs_eq] at h
    have hsolve : ustar = borisRotationSolve abar ((lorentzFactor c ustar)⁻¹ • bbar) :=
      (borisRotationSolve_iff ustar abar ((lorentzFactor c ustar)⁻¹ • bbar)).mp h
    set σ := lorentzFactor c ustar ^ 2
    have hγ_pos : 0 < lorentzFactor c ustar := lorentzFactor_pos c ustar
    have hσ1 : 1 ≤ σ := by
      have h1 : 1 ≤ lorentzFactor c ustar := one_le_lorentzFactor c ustar
      nlinarith
    have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
    have hden_pos : 0 < σ + ‖bbar‖ ^ 2 := by linarith [sq_nonneg ‖bbar‖]
    have hden_ne : σ + ‖bbar‖ ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hnorm_ustar :
        ‖ustar‖ ^ 2 = (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) / (σ + ‖bbar‖ ^ 2) := by
      calc
        ‖ustar‖ ^ 2 = ‖borisRotationSolve abar ((lorentzFactor c ustar)⁻¹ • bbar)‖ ^ 2 := by
            rw [← hsolve]
        _ = (1 + ‖(lorentzFactor c ustar)⁻¹ • bbar‖ ^ 2)⁻¹ *
              (‖abar‖ ^ 2 + ⟪abar, (lorentzFactor c ustar)⁻¹ • bbar⟫ ^ 2) :=
            norm_borisRotationSolve_sq abar _
        _ = (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) / (σ + ‖bbar‖ ^ 2) := by
            rw [norm_smul, Real.norm_eq_abs, inner_smul_right]
            have hinv_sq : (|(lorentzFactor c ustar)⁻¹| * ‖bbar‖) ^ 2 = ‖bbar‖ ^ 2 / σ := by
              rw [mul_pow, sq_abs, inv_pow, div_eq_inv_mul]
            have hinner_sq : ((lorentzFactor c ustar)⁻¹ * ⟪abar, bbar⟫) ^ 2 =
                ⟪abar, bbar⟫ ^ 2 / σ := by
              rw [mul_pow, inv_pow, div_eq_inv_mul]
            rw [hinv_sq, hinner_sq]
            field_simp [hσ_ne, hden_ne]
    have hq :
        σ ^ 2 + (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2) * σ -
          ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2 = 0 := by
      have hσ_def : σ = 1 + ‖ustar‖ ^ 2 / c ^ 2 := sq_lorentzFactor c ustar
      rw [hnorm_ustar] at hσ_def
      have hcleared : σ * ((σ + ‖bbar‖ ^ 2) * c ^ 2) =
          (σ + ‖bbar‖ ^ 2) * c ^ 2 + (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) := by
        calc
          σ * ((σ + ‖bbar‖ ^ 2) * c ^ 2)
              = (1 + ((σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) / (σ + ‖bbar‖ ^ 2)) / c ^ 2) *
                  ((σ + ‖bbar‖ ^ 2) * c ^ 2) := by nth_rw 1 [hσ_def]
          _ = (σ + ‖bbar‖ ^ 2) * c ^ 2 + (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2) := by
              field_simp [hc2_ne, hden_ne]
      have hdiv :
          (σ * ((σ + ‖bbar‖ ^ 2) * c ^ 2) -
            ((σ + ‖bbar‖ ^ 2) * c ^ 2 + (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2))) / c ^ 2 = 0 := by
        rw [hcleared, sub_self, zero_div]
      calc
        σ ^ 2 + (‖bbar‖ ^ 2 - 1 - ‖abar‖ ^ 2 / c ^ 2) * σ -
            ‖bbar‖ ^ 2 - ⟪abar, bbar⟫ ^ 2 / c ^ 2
            = (σ * ((σ + ‖bbar‖ ^ 2) * c ^ 2) -
                ((σ + ‖bbar‖ ^ 2) * c ^ 2 + (σ * ‖abar‖ ^ 2 + ⟪abar, bbar⟫ ^ 2))) / c ^ 2 := by
              field_simp [hc2_ne]
              ring
        _ = 0 := hdiv
    have hσ_eq : σ = higueraCaryGammaSq c abar bbar :=
      higueraCaryGammaSq_unique hc_ne abar bbar hσ1 hq
    have hγ_eq : lorentzFactor c ustar = Real.sqrt (higueraCaryGammaSq c abar bbar) := by
      calc
        lorentzFactor c ustar = Real.sqrt σ := (Real.sqrt_sq (le_of_lt hγ_pos)).symm
        _ = Real.sqrt (higueraCaryGammaSq c abar bbar) := by rw [hσ_eq]
    rw [hsolve, hγ_eq, higueraCaryHalfStep_def]
  · intro h
    have hγ_eq : lorentzFactor c ustar = Real.sqrt (higueraCaryGammaSq c abar bbar) := by
      rw [h]
      exact lorentzFactor_higueraCaryHalfStep hc dt un Ep Bp
    have hsolve : ustar = borisRotationSolve abar ((lorentzFactor c ustar)⁻¹ • bbar) := by
      rw [hγ_eq, ← higueraCaryHalfStep_def]
      exact h
    rw [halfStep_rhs_eq]
    exact (borisRotationSolve_iff ustar abar ((lorentzFactor c ustar)⁻¹ • bbar)).mpr hsolve

/-- Full-step analytic inversion for the Higuera–Cary proper-velocity update:
$\mathbf{u}_p^{n+1} = \mathbf{u}_p^n + \Delta t(\mathbf{E}_p +
\bar{\mathbf{v}}_p^{\mathrm{HC}} \times \mathbf{B}_p)$ holds if and only if
$\mathbf{u}_p^{n+1} = 2\mathbf{u}_p^* - \mathbf{u}_p^n$ where
$\mathbf{u}_p^* = \mathrm{higueraCaryHalfStep}(c, \Delta t, \mathbf{u}_p^n, \mathbf{E}_p,
\mathbf{B}_p)$. -/
theorem higueraCaryStep_iff {c : ℝ} (hc : 0 < c) (dt : ℝ) (un unext Ep Bp : Vec3) :
    unext = un + dt • (Ep + vecCross (higueraCaryAvgVel c un unext) Bp) ↔
      unext = (2 : ℝ) • higueraCaryHalfStep c dt un Ep Bp - un := by
  set ustar := (1 / 2 : ℝ) • (un + unext)
  have hunext_iff : unext = (2 : ℝ) • ustar - un := by
    dsimp [ustar]
    rw [two_smul ℝ, ← add_smul]
    norm_num
  have hstep_iff :
      unext = un + dt • (Ep + vecCross (higueraCaryAvgVel c un unext) Bp) ↔
        ustar = un + (dt / 2) • (Ep + vecCross (properToVel c ustar) Bp) := by
    rw [higueraCaryAvgVel_def]
    constructor
    · intro h
      calc
        ustar = (1 / 2 : ℝ) •
            (un + (un + dt • (Ep + vecCross (properToVel c ustar) Bp))) := by
          dsimp [ustar]
          conv_lhs => rw [h]
        _ = (1 / 2 : ℝ) •
            ((2 : ℝ) • un + dt • (Ep + vecCross (properToVel c ustar) Bp)) := by
          rw [← add_assoc, two_smul]
        _ = un + (dt / 2) • (Ep + vecCross (properToVel c ustar) Bp) := by
          rw [smul_add, smul_smul, smul_smul]
          norm_num
          ring_nf
    · intro h
      calc
        unext = (2 : ℝ) • ustar - un := hunext_iff
        _ = (2 : ℝ) • (un + (dt / 2) • (Ep + vecCross (properToVel c ustar) Bp)) - un := by
          conv_lhs => rw [h]
        _ = un + dt • (Ep + vecCross (properToVel c ustar) Bp) := by
          rw [smul_add, smul_smul, two_smul ℝ]
          ring_nf
          rw [add_assoc]
          exact add_sub_cancel_left _ _
  rw [hstep_iff, higueraCaryHalfStep_iff hc dt un ustar Ep Bp]
  constructor
  · intro h
    rw [hunext_iff, h]
  · intro h
    calc
      ustar = (1 / 2 : ℝ) • (un + ((2 : ℝ) • higueraCaryHalfStep c dt un Ep Bp - un)) := by
        dsimp [ustar]
        rw [h]
      _ = higueraCaryHalfStep c dt un Ep Bp := by
        rw [add_sub_cancel, smul_smul]
        norm_num

end

end Papers.arxiv_2605_18542
