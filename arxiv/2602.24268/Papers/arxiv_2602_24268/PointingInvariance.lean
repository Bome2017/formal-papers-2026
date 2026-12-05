module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   Juan Giribet, Efstratios Stratoglou, "Virtual Constraint for a Quadrotor UAV Enforcing a
   Body-Axis Pointing Direction", arXiv:2602.24268 (v1), https://arxiv.org/abs/2602.24268.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24268.PointingController

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.Gronwall

/-!
# Repaired Theorem 1: Uniqueness and Control Invariance of $\mathcal{M}_1$

Formalization of the uniqueness and control-invariance conclusions of Theorem 1 in Section III-C
of `arXiv:2602.24268v1` for the repaired feedback controller `repairedControlLaw`:
- **Pointwise uniqueness for $T\mathcal{M}_1$-invariance**: `repairedControlLaw` is the unique
  reduced input annihilating the time derivatives of all three configuration-tangent covectors
  $\tilde\mu^a$ (`repairedControlLaw_unique_invariant`).
- **Trajectory-level uniqueness on $\mathcal{M}_1$**: for $T > 0$, any reduced control input
  driving a quadrotor solution on $[0, T]$ whose trajectory remains in $\mathcal{M}_1(z_0)$ must
  coincide identically with `repairedControlLaw` on $[0, T]$
  (`control_eq_repairedControlLaw_of_pointingAltitudeSet_invariant`).
- **Control invariance of $\mathcal{M}_1$ and $T\mathcal{M}_1$**: via a coupled Gronwall energy
  estimate on $E(t) = \tilde\mu^2(t)^2 + \tilde\mu^3(t)^2 + \|b_1(t) + \hat p(t)\|^2$, any
  closed-loop quadrotor solution on $[0, T]$ ($T \ge 0$) remaining in $\mathcal{M}_0$ driven by
  `repairedControlLaw` (with $\tau_1 = 0$) from an initial configuration in $\mathcal{M}_1(z_0)$
  with $T\mathcal{M}_1$-compatible initial velocity stays in $\mathcal{M}_1(z_0)$ and
  $T\mathcal{M}_1(z_0)$ for all $t \in [0, T]$
  (`pointingAltitudeSet_invariant_under_repairedControlLaw`).

## Main declarations

- `Papers.arxiv_2602_24268.repairedControlLaw_unique_invariant`
- `Papers.arxiv_2602_24268.pointingAltitudeSet_invariant_under_repairedControlLaw`
- `Papers.arxiv_2602_24268.control_eq_repairedControlLaw_of_pointingAltitudeSet_invariant`

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Section III-C):
- Theorem 1 (lines 602–614, Equation (23)), Equation (24), Equations (25)–(29)
  (`\label{eq:diff-Omega23}`–`\label{eq:Omega23dot-required}`), and Equation (30) (lines 682–687).

## Formalization Notes

- **Source Erratum 3** (Section III-C, Theorem 1 `\label{eq:tau23-laws}`, Equations (23)–(30)):
  because Section III-A reversed the signs in $\Omega_3 = v_2/\rho$ and $\Omega_2 = -v_3/\rho$,
  the printed Theorem 1 formulas omit the radial-velocity coupling terms $2 v_1 \Omega_{2,3}/\rho$
  and reverse signs in Equations (23) and (29)–(30) (note also the proof typos at line 643
  writing $\dot b_i = (R\Omega) \times b_1$ and line 659 substituting $v_2 = \rho\Omega_3,
  v_3 = -\rho\Omega_2$ into Equations (27)–(28), `\label{eq:vdot2-simpl}`–`\label{eq:vdot3-simpl}`).
  Restoring the radial-velocity coupling terms $2 v_1 \Omega_{2,3}/\rho$ and correcting the signs
  yields `repairedControlLaw`, for which both trajectory-level uniqueness
  (`control_eq_repairedControlLaw_of_pointingAltitudeSet_invariant`) and trajectory-level control
  invariance of $\mathcal{M}_1$ and $T\mathcal{M}_1$
  (`pointingAltitudeSet_invariant_under_repairedControlLaw`) hold.
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Pointwise uniqueness, Gronwall invariance,
  and trajectory uniqueness on $\mathcal{M}_1$ -/

section RepairedTheorem1

/-- **Repaired Theorem 1 (pointwise uniqueness for $T\mathcal{M}_1$-invariance)**:
along a point $(R, p) \in \mathcal{M}$ with tangent velocity $(\Omega, v) \in
T_{(R, p)}\mathcal{M}_1$, the reduced input $u \in \mathbb{R}^3$ renders the time derivatives
of all three configuration-tangent covectors $\tilde\mu^a$ zero **if and only if**
$u = \mathrm{repairedControlLaw}\,m\,g\,J\,R\,p\,\Omega\,v$. -/
theorem repairedControlLaw_unique_invariant {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) {R : SO3} {p Ω v : Fin 3 → ℝ}
    (hM : (R, p) ∈ pointingSet)
    (hT : (Ω, v) ∈ constraintFiber tangentPointingCovectors (R, p)) :
    let dC : Fin 3 → Se3Vec := ![0,
      (0, (radialDist p)⁻¹ • ((R.1 *ᵥ Ω) ⨯₃ bodyAxis R 1) -
        ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) • bodyAxis R 1),
      (0, -((radialDist p)⁻¹ • ((R.1 *ᵥ Ω) ⨯₃ bodyAxis R 2)) +
        ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) • bodyAxis R 2)]
    ∀ u : Fin 3 → ℝ,
      (∀ a : Fin 3, se3Dot (dC a) (Ω, v) +
        se3Dot (tangentPointingCovectors a (R, p)) (quadDrift g J (Ω, v)) +
        (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) a = 0) ↔
      u = repairedControlLaw m g J R p Ω v := by
  intro dC u
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis R 2 ≠ 0 := hM.1.1
  have hρ_ne : radialDist p ≠ 0 := (radialDist_pos_iff p).mpr hM.1.2 |>.ne'
  have hμ1 : bodyAxis R 1 ⬝ᵥ v = -(radialDist p * Ω 2) := by
    have h := mem_constraintFiber_iff.mp hT 1
    simp only [constraintForm_tangentPointingCovectors_one] at h
    have h' := congrArg (fun x ↦ radialDist p * x) h
    simp only [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul] at h'
    linarith
  have hμ2 : bodyAxis R 2 ⬝ᵥ v = radialDist p * Ω 1 := by
    have h := mem_constraintFiber_iff.mp hT 2
    simp only [constraintForm_tangentPointingCovectors_two] at h
    have h' := congrArg (fun x ↦ radialDist p * x) h
    simp only [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul] at h'
    linarith
  have hpv : unitRadial p ⬝ᵥ v = -(bodyAxis R 0 ⬝ᵥ v) := by
    have hb0 : unitRadial p = -bodyAxis R 0 := by rw [hM.2, neg_neg]
    rw [hb0, neg_dotProduct]
  have hcd0 : controlDirection m J pointingTorqueIdx R 0 = (0, m⁻¹ • bodyAxis R 2) := rfl
  have hcd1 : controlDirection m J pointingTorqueIdx R 1 = torqueDir J 1 := rfl
  have hcd2 : controlDirection m J pointingTorqueIdx R 2 = torqueDir J 2 := rfl
  have hc0 : (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 0 =
      u 0 * (stdBasis 2 ⬝ᵥ bodyAxis R 2) / m := by
    rw [tangentPointingCovectors_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcd0, hcd1, hcd2, torqueDir_def,
      se3Dot_def, smul_eq_mul, div_eq_mul_inv]
    ring
  have hc1 : (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 1 =
      u 2 / J 2 := by
    have horth : bodyAxis R 1 ⬝ᵥ bodyAxis R 2 = 0 := by simp [bodyAxis_dotProduct_bodyAxis]
    simp [dotProduct, Fin.sum_univ_three] at horth
    rw [tangentPointingCovectors_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcd0, hcd1, hcd2, torqueDir_def,
      se3Dot_def, stdBasis_apply, div_eq_mul_inv]
    linear_combination ((radialDist p)⁻¹ * m⁻¹ * u 0) * horth
  have hc2 : (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 2 =
      u 1 / J 1 - (radialDist p)⁻¹ * (u 0 / m) := by
    have hnorm : bodyAxis R 2 ⬝ᵥ bodyAxis R 2 = 1 := by simp [bodyAxis_dotProduct_bodyAxis]
    simp [dotProduct, Fin.sum_univ_three] at hnorm
    rw [tangentPointingCovectors_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcd0, hcd1, hcd2, torqueDir_def,
      se3Dot_def, stdBasis_apply, div_eq_mul_inv]
    linear_combination -((radialDist p)⁻¹ * m⁻¹ * u 0) * hnorm
  have ha0 : se3Dot (dC 0) (Ω, v) +
      se3Dot (tangentPointingCovectors 0 (R, p)) (quadDrift g J (Ω, v)) +
      (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 0 =
      u 0 * (stdBasis 2 ⬝ᵥ bodyAxis R 2) / m - g := by
    rw [hc0, tangentPointingCovectors_def]
    simp [dC, se3Dot_def, quadDrift_def]
    ring
  have ha1 : se3Dot (dC 1) (Ω, v) +
      se3Dot (tangentPointingCovectors 1 (R, p)) (quadDrift g J (Ω, v)) +
      (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 1 =
      (u 2 - (J 1 - J 0) * (Ω 0 * Ω 1)) / J 2 +
        Ω 0 * Ω 1 - (2 * (bodyAxis R 0 ⬝ᵥ v) * Ω 2) / radialDist p -
        (g / radialDist p) * (stdBasis 2 ⬝ᵥ bodyAxis R 1) := by
    have hdC1 : se3Dot (dC 1) (Ω, v) =
        (radialDist p)⁻¹ * (Ω 0 * (bodyAxis R 2 ⬝ᵥ v) - Ω 2 * (bodyAxis R 0 ⬝ᵥ v)) -
          ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) * (bodyAxis R 1 ⬝ᵥ v) := by
      simp [dC, se3Dot_def, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        mulVec_cross_bodyAxis_one_dotProduct]
    have hq1 : se3Dot (tangentPointingCovectors 1 (R, p)) (quadDrift g J (Ω, v)) =
        -((Ω 0 * (J 1 * Ω 1) - Ω 1 * (J 0 * Ω 0)) / J 2) -
          (radialDist p)⁻¹ * (g * (stdBasis 2 ⬝ᵥ bodyAxis R 1)) := by
      have hbody1 : bodyAxis R 1 ⬝ᵥ stdBasis 2 = stdBasis 2 ⬝ᵥ bodyAxis R 1 := dotProduct_comm _ _
      rw [tangentPointingCovectors_def]
      simp [quadDrift_def, se3Dot_def, stdBasis_dotProduct_vec,
        cross_apply, Matrix.mulVec_diagonal, dotProduct_smul, smul_eq_mul, hbody1]
      ring
    rw [hdC1, hq1, hc1, hpv, hμ1, hμ2]
    field_simp [hm, hJ1, hJ2, hρ_ne]
    ring
  have ha2 : se3Dot (dC 2) (Ω, v) +
      se3Dot (tangentPointingCovectors 2 (R, p)) (quadDrift g J (Ω, v)) +
      (couplingMatrix tangentPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 2 =
      (u 1 - (J 0 - J 2) * (Ω 0 * Ω 2)) / J 1 -
        Ω 0 * Ω 2 - (2 * (bodyAxis R 0 ⬝ᵥ v) * Ω 1) / radialDist p -
        (radialDist p)⁻¹ * (u 0 / m - g * (stdBasis 2 ⬝ᵥ bodyAxis R 2)) := by
    have hdC2 : se3Dot (dC 2) (Ω, v) =
        -(radialDist p)⁻¹ * (Ω 1 * (bodyAxis R 0 ⬝ᵥ v) - Ω 0 * (bodyAxis R 1 ⬝ᵥ v)) +
          ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) * (bodyAxis R 2 ⬝ᵥ v) := by
      simp [dC, se3Dot_def, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
        mulVec_cross_bodyAxis_two_dotProduct]
    have hq2 : se3Dot (tangentPointingCovectors 2 (R, p)) (quadDrift g J (Ω, v)) =
        -((Ω 2 * (J 0 * Ω 0) - Ω 0 * (J 2 * Ω 2)) / J 1) +
          (radialDist p)⁻¹ * (g * (stdBasis 2 ⬝ᵥ bodyAxis R 2)) := by
      have hbody2 : bodyAxis R 2 ⬝ᵥ stdBasis 2 = stdBasis 2 ⬝ᵥ bodyAxis R 2 := dotProduct_comm _ _
      rw [tangentPointingCovectors_def]
      simp [quadDrift_def, se3Dot_def, stdBasis_dotProduct_vec,
        cross_apply, Matrix.mulVec_diagonal, dotProduct_smul, smul_eq_mul, hbody2, div_eq_mul_inv]
      ring
    rw [hdC2, hq2, hc2, hpv, hμ1, hμ2]
    field_simp [hm, hJ1, hJ2, hρ_ne]
    ring
  constructor
  · intro hu
    have h0 : u 0 = pointingThrust m g R := by
      have hh := hu 0; rw [ha0] at hh
      rw [pointingThrust_def]; field_simp [hm, hs3] at hh ⊢; linarith
    have h1 : u 1 = repairedTorque2 m g J R p Ω v := by
      have hh := hu 2; rw [ha2, h0] at hh
      simp only [repairedTorque2_def, pointingThrust_def] at hh ⊢
      field_simp [hm, hJ1, hs3, hρ_ne] at hh ⊢; linarith
    have h2 : u 2 = repairedTorque3 g J R p Ω v := by
      have hh := hu 1; rw [ha1] at hh
      simp only [repairedTorque3_def] at hh ⊢
      field_simp [hJ2, hρ_ne] at hh ⊢; linarith
    ext l; fin_cases l
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [ha0]; simp only [repairedControlLaw_def, Matrix.cons_val_zero, pointingThrust_def]
      field_simp [hm, hs3]; ring
    · rw [ha1]; simp only [repairedControlLaw_def, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, repairedTorque3_def]
      field_simp [hJ2, hρ_ne]; ring
    · rw [ha2]; simp only [repairedControlLaw_def, Matrix.cons_val_one, Matrix.cons_val_zero,
        repairedTorque2_def, pointingThrust_def]
      field_simp [hm, hJ1, hs3, hρ_ne]; ring

private lemma gronwall_energy_deriv_bound {Mρ MΩ Mv ρ Ω₀ Ω₁ Ω₂ μ₁ μ₂ : ℝ}
    {b0 b1 b2 u_rad v err : Fin 3 → ℝ}
    (hρ_pos : 0 < ρ)
    (hb0 : radialDist b0 = 1) (hb1 : radialDist b1 = 1) (hb2 : radialDist b2 = 1)
    (hu_rad : radialDist u_rad = 1)
    (hv_bd : radialDist v ≤ Mv)
    (hΩ1_bd : |Ω₁| ≤ MΩ) (hΩ2_bd : |Ω₂| ≤ MΩ)
    (hρ_bd : ρ⁻¹ ≤ Mρ) :
    ‖2 * μ₁ * (-Ω₀ * μ₂ - ((u_rad ⬝ᵥ v) / ρ) * μ₁ + (Ω₂ / ρ) * (err ⬝ᵥ v)) +
      2 * μ₂ * (Ω₀ * μ₁ - ((u_rad ⬝ᵥ v) / ρ) * μ₂ + (Ω₁ / ρ) * (err ⬝ᵥ v)) +
      2 * (err ⬝ᵥ (μ₁ • b1 - μ₂ • b2 + ((b0 ⬝ᵥ v) / ρ) • err -
        ((err ⬝ᵥ v) / ρ) • u_rad))‖ ≤
      (2 + 6 * Mρ * Mv + 2 * Mρ * MΩ * Mv) * ‖μ₁ ^ 2 + μ₂ ^ 2 + err ⬝ᵥ err‖ := by
  let r : ℝ := radialDist err
  let E : ℝ := μ₁ ^ 2 + μ₂ ^ 2 + err ⬝ᵥ err
  have hr_nonneg : 0 ≤ r := radialDist_nonneg _
  have hr_sq : err ⬝ᵥ err = r ^ 2 := (radialDist_sq err).symm
  have hE_nonneg : 0 ≤ E := by dsimp only [E]; rw [hr_sq]; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hE_nonneg]
  have hMv_nonneg : 0 ≤ Mv := le_trans (radialDist_nonneg v) hv_bd
  have hMΩ_nonneg : 0 ≤ MΩ := le_trans (abs_nonneg Ω₁) hΩ1_bd
  have hMρ_nonneg : 0 ≤ Mρ := le_trans (inv_nonneg.mpr hρ_pos.le) hρ_bd
  have huv_bd : |u_rad ⬝ᵥ v| ≤ Mv := by
    calc |u_rad ⬝ᵥ v|
        ≤ radialDist u_rad * radialDist v := abs_dotProduct_le_radialDist _ _
      _ = 1 * radialDist v := by rw [hu_rad]
      _ ≤ Mv := by linarith
  have hb0v_bd : |b0 ⬝ᵥ v| ≤ Mv := by
    calc |b0 ⬝ᵥ v|
        ≤ radialDist b0 * radialDist v := abs_dotProduct_le_radialDist _ _
      _ = 1 * radialDist v := by rw [hb0]
      _ ≤ Mv := by linarith
  have herrv_bd : |err ⬝ᵥ v| ≤ r * Mv := by
    calc |err ⬝ᵥ v|
        ≤ r * radialDist v := abs_dotProduct_le_radialDist _ _
      _ ≤ r * Mv := mul_le_mul_of_nonneg_left hv_bd hr_nonneg
  have herrb1_bd : |err ⬝ᵥ b1| ≤ r := by
    simpa [hb1] using abs_dotProduct_le_radialDist err b1
  have herrb2_bd : |err ⬝ᵥ b2| ≤ r := by
    simpa [hb2] using abs_dotProduct_le_radialDist err b2
  have herru_bd : |err ⬝ᵥ u_rad| ≤ r := by
    simpa [hu_rad] using abs_dotProduct_le_radialDist err u_rad
  have h1r : 2 * |μ₁| * r ≤ E := by
    have h := two_mul_le_add_sq |μ₁| r
    rw [sq_abs] at h
    dsimp only [E]; rw [hr_sq]
    nlinarith [sq_nonneg μ₂]
  have h2r : 2 * |μ₂| * r ≤ E := by
    have h := two_mul_le_add_sq |μ₂| r
    rw [sq_abs] at h
    dsimp only [E]; rw [hr_sq]
    nlinarith [sq_nonneg μ₁]
  have hμsq : μ₁ ^ 2 + μ₂ ^ 2 ≤ E := by
    dsimp only [E]; rw [hr_sq]; nlinarith [sq_nonneg r]
  have hrsq_le : r ^ 2 ≤ E := by
    dsimp only [E]; rw [hr_sq]; nlinarith [sq_nonneg μ₁, sq_nonneg μ₂]
  have hE'_eq :
      2 * μ₁ * (-Ω₀ * μ₂ - ((u_rad ⬝ᵥ v) / ρ) * μ₁ + (Ω₂ / ρ) * (err ⬝ᵥ v)) +
      2 * μ₂ * (Ω₀ * μ₁ - ((u_rad ⬝ᵥ v) / ρ) * μ₂ + (Ω₁ / ρ) * (err ⬝ᵥ v)) +
      2 * (err ⬝ᵥ (μ₁ • b1 - μ₂ • b2 + ((b0 ⬝ᵥ v) / ρ) • err -
        ((err ⬝ᵥ v) / ρ) • u_rad)) =
      (-2 * ((u_rad ⬝ᵥ v) * ρ⁻¹) * (μ₁ ^ 2 + μ₂ ^ 2) +
        (Ω₂ * ρ⁻¹) * (2 * μ₁ * (err ⬝ᵥ v)) +
        (Ω₁ * ρ⁻¹) * (2 * μ₂ * (err ⬝ᵥ v))) +
      (2 * μ₁ * (err ⬝ᵥ b1) - 2 * μ₂ * (err ⬝ᵥ b2) +
        2 * ((b0 ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ err) -
        2 * ((err ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ u_rad)) := by
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hE'_eq]
  have hρ_inv_pos : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ_pos.le
  have hμsq_nonneg : 0 ≤ μ₁ ^ 2 + μ₂ ^ 2 := add_nonneg (sq_nonneg μ₁) (sq_nonneg μ₂)
  have ht1 : |-2 * ((u_rad ⬝ᵥ v) * ρ⁻¹) * (μ₁ ^ 2 + μ₂ ^ 2)| ≤ 2 * Mρ * Mv * E := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_mul, abs_of_nonneg hρ_inv_pos,
      abs_of_nonneg hμsq_nonneg]
    calc 2 * (|u_rad ⬝ᵥ v| * ρ⁻¹) * (μ₁ ^ 2 + μ₂ ^ 2)
        ≤ 2 * (Mv * Mρ) * E := by gcongr
      _ = 2 * Mρ * Mv * E := by ring
  have ht2 : |(Ω₂ * ρ⁻¹) * (2 * μ₁ * (err ⬝ᵥ v))| ≤ Mρ * MΩ * Mv * E := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ_inv_pos, abs_mul, abs_mul, abs_two]
    calc |Ω₂| * ρ⁻¹ * (2 * |μ₁| * |err ⬝ᵥ v|)
        ≤ MΩ * Mρ * (2 * |μ₁| * (r * Mv)) := by gcongr
      _ = Mρ * MΩ * Mv * (2 * |μ₁| * r) := by ring
      _ ≤ Mρ * MΩ * Mv * E := by gcongr
  have ht3 : |(Ω₁ * ρ⁻¹) * (2 * μ₂ * (err ⬝ᵥ v))| ≤ Mρ * MΩ * Mv * E := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ_inv_pos, abs_mul, abs_mul, abs_two]
    calc |Ω₁| * ρ⁻¹ * (2 * |μ₂| * |err ⬝ᵥ v|)
        ≤ MΩ * Mρ * (2 * |μ₂| * (r * Mv)) := by gcongr
      _ = Mρ * MΩ * Mv * (2 * |μ₂| * r) := by ring
      _ ≤ Mρ * MΩ * Mv * E := by gcongr
  have ht4 : |2 * μ₁ * (err ⬝ᵥ b1)| ≤ E := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |μ₁| * |err ⬝ᵥ b1|
        ≤ 2 * |μ₁| * r := by gcongr
      _ ≤ E := h1r
  have ht5 : |2 * μ₂ * (err ⬝ᵥ b2)| ≤ E := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |μ₂| * |err ⬝ᵥ b2|
        ≤ 2 * |μ₂| * r := by gcongr
      _ ≤ E := h2r
  have ht6 : |2 * ((b0 ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ err)| ≤ 2 * Mρ * Mv * E := by
    rw [abs_mul, abs_mul, abs_two, abs_mul, abs_of_nonneg hρ_inv_pos, hr_sq,
      abs_of_nonneg (sq_nonneg r)]
    calc 2 * (|b0 ⬝ᵥ v| * ρ⁻¹) * r ^ 2
        ≤ 2 * (Mv * Mρ) * E := by gcongr
      _ = 2 * Mρ * Mv * E := by ring
  have ht7 : |2 * ((err ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ u_rad)| ≤ 2 * Mρ * Mv * E := by
    rw [abs_mul, abs_mul, abs_two, abs_mul, abs_of_nonneg hρ_inv_pos]
    calc 2 * (|err ⬝ᵥ v| * ρ⁻¹) * |err ⬝ᵥ u_rad|
        ≤ 2 * ((r * Mv) * Mρ) * r := by gcongr
      _ = 2 * Mρ * Mv * r ^ 2 := by ring
      _ ≤ 2 * Mρ * Mv * E := by gcongr
  have hpart1 : |-2 * ((u_rad ⬝ᵥ v) * ρ⁻¹) * (μ₁ ^ 2 + μ₂ ^ 2) +
      (Ω₂ * ρ⁻¹) * (2 * μ₁ * (err ⬝ᵥ v)) +
      (Ω₁ * ρ⁻¹) * (2 * μ₂ * (err ⬝ᵥ v))| ≤
      (2 * Mρ * Mv + 2 * Mρ * MΩ * Mv) * E := by
    calc _ ≤ |-2 * ((u_rad ⬝ᵥ v) * ρ⁻¹) * (μ₁ ^ 2 + μ₂ ^ 2) +
            (Ω₂ * ρ⁻¹) * (2 * μ₁ * (err ⬝ᵥ v))| +
          |(Ω₁ * ρ⁻¹) * (2 * μ₂ * (err ⬝ᵥ v))| := abs_add_le _ _
      _ ≤ |-2 * ((u_rad ⬝ᵥ v) * ρ⁻¹) * (μ₁ ^ 2 + μ₂ ^ 2)| +
          |(Ω₂ * ρ⁻¹) * (2 * μ₁ * (err ⬝ᵥ v))| +
          |(Ω₁ * ρ⁻¹) * (2 * μ₂ * (err ⬝ᵥ v))| := by
            gcongr; exact abs_add_le _ _
      _ ≤ 2 * Mρ * Mv * E + Mρ * MΩ * Mv * E + Mρ * MΩ * Mv * E := by gcongr
      _ = (2 * Mρ * Mv + 2 * Mρ * MΩ * Mv) * E := by ring
  have hpart2 : |2 * μ₁ * (err ⬝ᵥ b1) - 2 * μ₂ * (err ⬝ᵥ b2) +
      2 * ((b0 ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ err) -
      2 * ((err ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ u_rad)| ≤
      (2 + 4 * Mρ * Mv) * E := by
    calc _ ≤ |2 * μ₁ * (err ⬝ᵥ b1) - 2 * μ₂ * (err ⬝ᵥ b2) +
            2 * ((b0 ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ err)| +
          |2 * ((err ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ u_rad)| := abs_sub _ _
      _ ≤ |2 * μ₁ * (err ⬝ᵥ b1) - 2 * μ₂ * (err ⬝ᵥ b2)| +
          |2 * ((b0 ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ err)| +
          |2 * ((err ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ u_rad)| := by
            gcongr; exact abs_add_le _ _
      _ ≤ (|2 * μ₁ * (err ⬝ᵥ b1)| + |2 * μ₂ * (err ⬝ᵥ b2)|) +
          |2 * ((b0 ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ err)| +
          |2 * ((err ⬝ᵥ v) * ρ⁻¹) * (err ⬝ᵥ u_rad)| := by
            gcongr; exact abs_sub _ _
      _ ≤ (E + E) + 2 * Mρ * Mv * E + 2 * Mρ * Mv * E := by gcongr
      _ = (2 + 4 * Mρ * Mv) * E := by ring
  calc |(_ + _)| ≤ _ + _ := abs_add_le _ _
    _ ≤ (2 * Mρ * Mv + 2 * Mρ * MΩ * Mv) * E + (2 + 4 * Mρ * Mv) * E := by gcongr
    _ = (2 + 6 * Mρ * Mv + 2 * Mρ * MΩ * Mv) * E := by ring

/-- **Control invariance of $\mathcal{M}_1$ and $T\mathcal{M}_1$ under the repaired controller**:
let $(R, p, \Omega, v)$ be any quadrotor solution on $[0, T]$ ($T \ge 0$, $m \neq 0$,
$J_1, J_2, J_3 \neq 0$) remaining in $\mathcal{M}_0$ and driven by `repairedControlLaw` (with
$\tau_1 = 0$). If the initial configuration lies in $\mathcal{M}_1(z_0)$ and the initial velocity
satisfies the tangent compatibility conditions $(\Omega(0), v(0)) \in
T_{(R(0), p(0))}\mathcal{M}_1(z_0)$, then $(R(t), p(t)) \in \mathcal{M}_1(z_0)$ and
$(\Omega(t), v(t)) \in T_{(R(t), p(t))}\mathcal{M}_1(z_0)$ for all $t \in [0, T]$. -/
theorem pointingAltitudeSet_invariant_under_repairedControlLaw {T z₀ m g : ℝ} (hT : 0 ≤ T)
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ0 : J 0 ≠ 0) (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ repairedControlLaw m g J (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (repairedControlLaw m g J (R t) (p t) (Ω t) (v t))))
    (hinitM : (R 0, p 0) ∈ pointingAltitudeSet z₀)
    (hinitT : (Ω 0, v 0) ∈ constraintFiber tangentPointingCovectors (R 0, p 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (R t, p t) ∈ pointingAltitudeSet z₀ ∧
        (Ω t, v t) ∈ constraintFiber tangentPointingCovectors (R t, p t) := by
  have hJ : ∀ k : Fin 3, J k ≠ 0 := fun k ↦ by fin_cases k <;> assumption
  let S := Set.Icc (0 : ℝ) T
  let μ₀ : ℝ → ℝ := fun t ↦ stdBasis 2 ⬝ᵥ v t
  have hμ₀_deriv : ∀ t ∈ S, HasDerivAt μ₀ 0 t := fun t ht ↦ by
    have hv := hasDerivAt_vel_of_isQuadrotorSolutionOn hm hsol ht
    refine (Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis 2)) hv).congr_deriv ?_
    have hs3 : stdBasis 2 ⬝ᵥ bodyAxis (R t) 2 ≠ 0 := (hfeas t ht).1
    simp only [zero_dotProduct, zero_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      stdBasis_dotProduct, ite_true, mul_one, repairedControlLaw_def, Matrix.cons_val_zero,
      pointingThrust_def]
    field_simp [hm, hs3]; ring
  have hμ₀_zero : ∀ t ∈ S, μ₀ t = 0 := fun t ht ↦ by
    have hconst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs ↦ (hμ₀_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht ⟨le_rfl, hT⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
    have hμ₀0 : μ₀ 0 = 0 := by simpa [μ₀] using mem_constraintFiber_iff.mp hinitT 0
    exact hconst.symm.trans hμ₀0
  have halt_eq : ∀ t ∈ S, stdBasis 2 ⬝ᵥ p t = z₀ := fun t ht ↦ by
    have hp_deriv : ∀ s ∈ S, HasDerivWithinAt (fun r ↦ stdBasis 2 ⬝ᵥ p r) 0 S s :=
      fun s hs ↦ by
        have hd := Dynamics.hasDerivAt_dotProduct (hasDerivAt_const s (stdBasis 2))
          (hsol.1 s hs).1
        simp only [zero_dotProduct, zero_add] at hd
        rw [show stdBasis 2 ⬝ᵥ v s = μ₀ s from rfl, hμ₀_zero s hs] at hd
        exact hd.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hp_deriv (fun _ _ ↦ by simp) ht ⟨le_rfl, hT⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
    exact hconst.symm.trans hinitM.2
  let μ₁ : ℝ → ℝ := fun t ↦ Ω t 2 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 1 ⬝ᵥ v t)
  let μ₂ : ℝ → ℝ := fun t ↦ Ω t 1 - (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t)
  let err : ℝ → Fin 3 → ℝ := fun t ↦ bodyAxis (R t) 0 + unitRadial (p t)
  let E : ℝ → ℝ := fun t ↦ μ₁ t ^ 2 + μ₂ t ^ 2 + err t ⬝ᵥ err t
  have hp_cont : ContinuousOn p S := fun t ht ↦ (hsol.1 t ht).1.continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v S :=
    fun t ht ↦ (hasDerivAt_vel_of_isQuadrotorSolutionOn hm hsol ht).continuousAt.continuousWithinAt
  have hΩ_cont : ContinuousOn Ω S := by
    rw [continuousOn_pi]; intro k; fin_cases k
    · exact fun t ht ↦
        (hasDerivAt_omega_of_isQuadrotorSolutionOn hJ hsol ht).1.continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hasDerivAt_omega_of_isQuadrotorSolutionOn hJ hsol ht).2.1.continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hasDerivAt_omega_of_isQuadrotorSolutionOn hJ hsol ht).2.2.continuousAt.continuousWithinAt
  have hρ_cont : ContinuousOn (fun t ↦ radialDist (p t)) S := by
    have hfn : (fun t ↦ radialDist (p t)) = fun t ↦ Real.sqrt (p t ⬝ᵥ p t) :=
      funext fun t ↦ radialDist_eq_sqrt_dotProduct (p t)
    rw [hfn]
    refine ContinuousOn.sqrt ?_
    simp only [dotProduct, Fin.sum_univ_three]
    have hp0 : ContinuousOn (fun t ↦ p t 0) S := (continuous_apply 0).comp_continuousOn hp_cont
    have hp1 : ContinuousOn (fun t ↦ p t 1) S := (continuous_apply 1).comp_continuousOn hp_cont
    have hp2 : ContinuousOn (fun t ↦ p t 2) S := (continuous_apply 2).comp_continuousOn hp_cont
    exact ContinuousOn.add (ContinuousOn.add (hp0.mul hp0) (hp1.mul hp1)) (hp2.mul hp2)
  have hρ_inv_cont : ContinuousOn (fun t ↦ (radialDist (p t))⁻¹) S :=
    hρ_cont.inv₀ fun t ht ↦ (radialDist_pos_iff (p t)).mpr (hfeas t ht).2 |>.ne'
  have hv_norm_cont : ContinuousOn (fun t ↦ radialDist (v t)) S := by
    have hfn : (fun t ↦ radialDist (v t)) = fun t ↦ Real.sqrt (v t ⬝ᵥ v t) :=
      funext fun t ↦ radialDist_eq_sqrt_dotProduct (v t)
    rw [hfn]
    refine ContinuousOn.sqrt ?_
    simp only [dotProduct, Fin.sum_univ_three]
    have hv0 : ContinuousOn (fun t ↦ v t 0) S := (continuous_apply 0).comp_continuousOn hv_cont
    have hv1 : ContinuousOn (fun t ↦ v t 1) S := (continuous_apply 1).comp_continuousOn hv_cont
    have hv2 : ContinuousOn (fun t ↦ v t 2) S := (continuous_apply 2).comp_continuousOn hv_cont
    exact ContinuousOn.add (ContinuousOn.add (hv0.mul hv0) (hv1.mul hv1)) (hv2.mul hv2)
  obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_norm_cont
  obtain ⟨BΩ1, hBΩ1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_apply 1).comp_continuousOn hΩ_cont)
  obtain ⟨BΩ2, hBΩ2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_apply 2).comp_continuousOn hΩ_cont)
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ_inv_cont
  let Mv : ℝ := max Bv 0
  let MΩ : ℝ := max (max BΩ1 BΩ2) 0
  let Mρ : ℝ := max Bρ 0
  let K : ℝ := 2 + 6 * Mρ * Mv + 2 * Mρ * MΩ * Mv
  let E' : ℝ → ℝ := fun t ↦
    2 * μ₁ t * (-Ω t 0 * μ₂ t - ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t)) * μ₁ t +
      (Ω t 2 / radialDist (p t)) * (err t ⬝ᵥ v t)) +
    2 * μ₂ t * (Ω t 0 * μ₁ t - ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t)) * μ₂ t +
      (Ω t 1 / radialDist (p t)) * (err t ⬝ᵥ v t)) +
    2 * (err t ⬝ᵥ (μ₁ t • bodyAxis (R t) 1 - μ₂ t • bodyAxis (R t) 2 +
      ((bodyAxis (R t) 0 ⬝ᵥ v t) / radialDist (p t)) • err t -
      ((err t ⬝ᵥ v t) / radialDist (p t)) • unitRadial (p t)))
  have hE_deriv : ∀ t ∈ S, HasDerivAt E (E' t) t := by
    intro t ht
    have hp_ne : p t ≠ 0 := (hfeas t ht).2
    have hρ_pos : 0 < radialDist (p t) := (radialDist_pos_iff (p t)).mpr hp_ne
    have hρ_ne : radialDist (p t) ≠ 0 := hρ_pos.ne'
    have hω := hasDerivAt_omega_of_isQuadrotorSolutionOn hJ hsol ht
    have hv_comp := hasDerivAt_bodyVel_components hm hsol ht
    have hinv_d : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹)
        (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t :=
      (hasDerivAt_radialDist (hsol.1 t ht).1 hp_ne).inv hρ_ne
    have hμ₁_d : HasDerivAt μ₁
        (-Ω t 0 * μ₂ t - ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t)) * μ₁ t +
          (Ω t 2 / radialDist (p t)) * (err t ⬝ᵥ v t)) t := by
      have hprod := hinv_d.mul hv_comp.1
      refine (hω.2.2.add hprod).congr_deriv ?_
      have hτ2 : embeddedTorque pointingTorqueIdx
          (repairedControlLaw m g J (R t) (p t) (Ω t) (v t)) 2 =
          repairedTorque3 g J (R t) (p t) (Ω t) (v t) := by
        rw [embeddedTorque_def, pointingTorqueIdx_def]
        simp [Fin.sum_univ_two, repairedControlLaw_def]
      have herr_v : err t ⬝ᵥ v t = bodyAxis (R t) 0 ⬝ᵥ v t + unitRadial (p t) ⬝ᵥ v t :=
        add_dotProduct _ _ _
      rw [hτ2]
      simp only [repairedTorque3_def, μ₁, μ₂, herr_v]
      field_simp [hJ2, hρ_ne]
      ring
    have hμ₂_d : HasDerivAt μ₂
        (Ω t 0 * μ₁ t - ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t)) * μ₂ t +
          (Ω t 1 / radialDist (p t)) * (err t ⬝ᵥ v t)) t := by
      have hprod := hinv_d.mul hv_comp.2
      refine (hω.2.1.sub hprod).congr_deriv ?_
      have hτ1 : embeddedTorque pointingTorqueIdx
          (repairedControlLaw m g J (R t) (p t) (Ω t) (v t)) 1 =
          repairedTorque2 m g J (R t) (p t) (Ω t) (v t) := by
        rw [embeddedTorque_def, pointingTorqueIdx_def]
        simp [Fin.sum_univ_two, repairedControlLaw_def]
      have hf0 : repairedControlLaw m g J (R t) (p t) (Ω t) (v t) 0 =
          pointingThrust m g (R t) := rfl
      have herr_v : err t ⬝ᵥ v t = bodyAxis (R t) 0 ⬝ᵥ v t + unitRadial (p t) ⬝ᵥ v t :=
        add_dotProduct _ _ _
      rw [hτ1, hf0]
      simp only [repairedTorque2_def, μ₁, μ₂, herr_v]
      field_simp [hm, hJ1, hρ_ne]
      ring
    have herr_d : HasDerivAt err
        (μ₁ t • bodyAxis (R t) 1 - μ₂ t • bodyAxis (R t) 2 +
          ((bodyAxis (R t) 0 ⬝ᵥ v t) / radialDist (p t)) • err t -
          ((err t ⬝ᵥ v t) / radialDist (p t)) • unitRadial (p t)) t := by
      have hb0 := hasDerivAt_bodyAxis_zero hsol.1 ht
      have hu := hasDerivAt_unitRadial (hsol.1 t ht).1 hp_ne
      refine (hb0.add hu).congr_deriv ?_
      have hv_exp := bodyAxis_expansion (R t) (v t)
      have herr_v : err t ⬝ᵥ v t = bodyAxis (R t) 0 ⬝ᵥ v t + unitRadial (p t) ⬝ᵥ v t :=
        add_dotProduct _ _ _
      simp only [μ₁, μ₂, err, herr_v]
      conv_lhs => enter [2, 2, 1]; rw [hv_exp]
      ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hρ_ne]
      ring
    have hsq1 : (fun s ↦ μ₁ s ^ 2) = fun s ↦ μ₁ s * μ₁ s := funext fun s ↦ sq _
    have hsq2 : (fun s ↦ μ₂ s ^ 2) = fun s ↦ μ₂ s * μ₂ s := funext fun s ↦ sq _
    have h1 : HasDerivAt (fun s ↦ μ₁ s ^ 2)
        (2 * μ₁ t * (-Ω t 0 * μ₂ t - ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t)) * μ₁ t +
          (Ω t 2 / radialDist (p t)) * (err t ⬝ᵥ v t))) t := by
      rw [hsq1]; exact (hμ₁_d.mul hμ₁_d).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ μ₂ s ^ 2)
        (2 * μ₂ t * (Ω t 0 * μ₁ t - ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t)) * μ₂ t +
          (Ω t 1 / radialDist (p t)) * (err t ⬝ᵥ v t))) t := by
      rw [hsq2]; exact (hμ₂_d.mul hμ₂_d).congr_deriv (by ring)
    have h3 := (Dynamics.hasDerivAt_dotProduct herr_d herr_d).congr_deriv (by
      rw [dotProduct_comm _ (err t)])
    exact ((h1.add h2).add h3).congr_deriv (by dsimp only [E']; ring)
  have hE_bound : ∀ t ∈ S, ‖E' t‖ ≤ K * ‖E t‖ := fun t ht ↦ by
    have hp_ne : p t ≠ 0 := (hfeas t ht).2
    have hρ_pos : 0 < radialDist (p t) := (radialDist_pos_iff (p t)).mpr hp_ne
    have hv_bd : radialDist (v t) ≤ Mv :=
      le_trans (le_trans (le_abs_self _) (hBv t ht)) (le_max_left _ _)
    have hΩ1_bd : |Ω t 1| ≤ MΩ :=
      le_trans (hBΩ1 t ht) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hΩ2_bd : |Ω t 2| ≤ MΩ :=
      le_trans (hBΩ2 t ht) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hρ_bd : (radialDist (p t))⁻¹ ≤ Mρ := by
      have h0 : ‖(radialDist (p t))⁻¹‖ ≤ Bρ := hBρ t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (radialDist_nonneg _))] at h0
      exact le_trans h0 (le_max_left _ _)
    exact gronwall_energy_deriv_bound hρ_pos
      (radialDist_bodyAxis (R t) 0) (radialDist_bodyAxis (R t) 1) (radialDist_bodyAxis (R t) 2)
      (radialDist_unitRadial hp_ne) hv_bd hΩ1_bd hΩ2_bd hρ_bd
  have hE_cont : ContinuousOn E S := fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt
  have hE0 : E 0 = 0 := by
    have h1 : μ₁ 0 = 0 := by simpa [μ₁] using mem_constraintFiber_iff.mp hinitT 1
    have h2 : μ₂ 0 = 0 := by simpa [μ₂] using mem_constraintFiber_iff.mp hinitT 2
    have herr0 : err 0 = 0 := by
      dsimp only [err]; rw [hinitM.1.2, neg_add_cancel]
    simp [E, h1, h2, herr0]
  have hE_zero : ∀ t ∈ S, E t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hE_cont
      (fun t ht ↦ (hE_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) hE0
      (fun t ht ↦ hE_bound t (Set.Ico_subset_Icc_self ht))
  have hsq_split : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb, sq_eq_zero_iff.mp hc⟩
  intro t ht
  have hEt : μ₁ t ^ 2 + μ₂ t ^ 2 + radialDist (err t) ^ 2 = 0 := by
    have h := hE_zero t ht
    dsimp only [E] at h
    rwa [← radialDist_sq (err t)] at h
  obtain ⟨hμ₁_zero, hμ₂_zero, herr_norm_zero⟩ := hsq_split _ _ _ hEt
  have herr_zero : err t = 0 := (radialDist_eq_zero_iff (err t)).mp herr_norm_zero
  have hb0_eq : bodyAxis (R t) 0 = -unitRadial (p t) := eq_neg_of_add_eq_zero_left herr_zero
  refine ⟨⟨⟨hfeas t ht, hb0_eq⟩, halt_eq t ht⟩, ?_⟩
  rw [mem_constraintFiber_iff]; intro a; fin_cases a <;>
    simp [μ₀, μ₁, μ₂, hμ₀_zero t ht, hμ₁_zero, hμ₂_zero]

/-- **Repaired Theorem 1 (trajectory-level uniqueness of the feedback controller on
$\mathcal{M}_1$)**: for $T > 0$, $m \neq 0$, and $J_1, J_2, J_3 \neq 0$, any reduced control input
$u(t) = (f(t), \tau_2(t), \tau_3(t))$ driving a quadrotor solution on $[0, T]$ whose trajectory
remains in $\mathcal{M}_1(z_0)$ for all $t \in [0, T]$ must coincide identically with
`repairedControlLaw m g J (R t) (p t) (Ω t) (v t)` on $[0, T]$. -/
theorem control_eq_repairedControlLaw_of_pointingAltitudeSet_invariant {T z₀ m g : ℝ}
    (hT : 0 < T) (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ0 : J 0 ≠ 0) (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ u t 0) (fun t ↦ embeddedTorque pointingTorqueIdx (u t)))
    (hinv : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ pointingAltitudeSet z₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = repairedControlLaw m g J (R t) (p t) (Ω t) (v t) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) T
  have hJ : ∀ k : Fin 3, J k ≠ 0 := fun k ↦ by fin_cases k <;> assumption
  have hT_mem :
      ∀ t ∈ S, (Ω t, v t) ∈ constraintFiber tangentPointingCovectors (R t, p t) := by
    intro t ht
    have hd_pt :=
      hasDerivAt_bodyAxis_zero_add_unitRadial_on_pointingSet hsol.1 ht (hinv t ht).1
    have hpt_zero : HasDerivAt (fun s ↦ bodyAxis (R s) 0 + unitRadial (p s)) 0 t := by
      have hconst : HasDerivWithinAt (fun s ↦ bodyAxis (R s) 0 + unitRadial (p s)) 0 S t :=
        (hasDerivWithinAt_const t S (0 : Fin 3 → ℝ)).congr
          (fun s hs ↦ by rw [(hinv s hs).1.2, neg_add_cancel])
          (by rw [(hinv t ht).1.2, neg_add_cancel])
      have hderiv_eq : (Ω t 2 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 1 ⬝ᵥ v t)) •
          bodyAxis (R t) 1 +
          (-Ω t 1 + (radialDist (p t))⁻¹ * (bodyAxis (R t) 2 ⬝ᵥ v t)) •
          bodyAxis (R t) 2 = 0 :=
        (uniqueDiffOn_Icc hT t ht).eq_deriv S hd_pt.hasDerivWithinAt hconst
      exact hd_pt.congr_deriv hderiv_eq
    have hd_alt : HasDerivAt (fun s ↦ stdBasis 2 ⬝ᵥ p s - z₀) (stdBasis 2 ⬝ᵥ v t) t := by
      have hp := Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis 2)) (hsol.1 t ht).1
      simpa using hp.sub_const z₀
    have halt_zero : HasDerivAt (fun s ↦ stdBasis 2 ⬝ᵥ p s - z₀) 0 t := by
      have hconst : HasDerivWithinAt (fun s ↦ stdBasis 2 ⬝ᵥ p s - z₀) 0 S t :=
        (hasDerivWithinAt_const t S (0 : ℝ)).congr
          (fun s hs ↦ sub_eq_zero.mpr (hinv s hs).2)
          (sub_eq_zero.mpr (hinv t ht).2)
      have hderiv_eq : stdBasis 2 ⬝ᵥ v t = 0 :=
        (uniqueDiffOn_Icc hT t ht).eq_deriv S hd_alt.hasDerivWithinAt hconst
      exact hd_alt.congr_deriv hderiv_eq
    exact (hasDerivAt_pointing_and_altitude_eq_zero_iff hsol.1 ht (hinv t ht)).mp
      ⟨hpt_zero, halt_zero⟩
  intro t ht
  refine (repairedControlLaw_unique_invariant hm hJ1 hJ2 (hinv t ht).1 (hT_mem t ht) (u t)).mp
    fun a ↦ ?_
  let dC : Fin 3 → Se3Vec := ![0,
    (0, (radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 1) -
      ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 1),
    (0, -((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 2)) +
      ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 2)]
  have hdC := hasDerivAt_tangentPointingCovectors hsol.1 ht (hinv t ht).1.1.2
  have hC : ∀ b : Fin 3,
      HasDerivAt (fun s ↦ tangentPointingCovectors b (R s, p s)) (dC b) t := by
    intro b; fin_cases b
    · exact hdC.1
    · exact hdC.2.1
    · exact hdC.2.2
  have hform := hasDerivAt_constraintForm_along_quadrotor hm hJ hsol ht hC a
  have hconst : HasDerivWithinAt
      (fun s ↦ constraintForm tangentPointingCovectors a (R s, p s) (Ω s, v s)) 0 S t :=
    (hasDerivWithinAt_const t S (0 : ℝ)).congr
      (fun s hs ↦ mem_constraintFiber_iff.mp (hT_mem s hs) a)
      (mem_constraintFiber_iff.mp (hT_mem t ht) a)
  exact (uniqueDiffOn_Icc hT t ht).eq_deriv S hform.hasDerivWithinAt hconst

end RepairedTheorem1

end Papers.arxiv_2602_24268
