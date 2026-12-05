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

public import Papers.arxiv_2602_24268.PointingInvariance
public import Papers.arxiv_2602_24268.LocalExistence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Off-Manifold Velocity-Residual Stabilization (Proposition 2 and Remark 2)

Formalization of Section III-D of
`arXiv:2602.24268v1`:
- Velocity-level constraint residuals $\mu^1, \mu^2, \mu^3$ (Equation (31)) and their time
  derivatives along quadrotor trajectories (Equations
  (32)–(34), `\label{eq:mu3dot}`–`\label{eq:mu2dot}`), together with the configuration-tangent
  residuals $\tilde\mu^1, \tilde\mu^2, \tilde\mu^3$.
- Analysis of the paper's off-manifold stabilizing feedback law (Equations (36)–(38),
  `\label{eq:f_stab}`–`\label{eq:tau3_stab}`) and **Source Erratum 4**: Equation (36) writes $f
  = m(g - k_3 \mu^3)/(e_3^\top b_3)$ instead of
  $m(g - k_1 \mu^1)/(e_3^\top b_3)$, which yields $\dot\mu^1 = -k_3 \mu^3$ instead of the target
  dynamics $\dot\mu^1 = -k_1 \mu^1$ in Equation (35)
  (`not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw` and the non-vacuous
  Picard--Lindelöf trajectory witness
  `exists_not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw`).
- **Repaired Proposition 2** (lines 841–851): replacing $-k_3 \mu^3$ by $-k_1 \mu^1$ in $f$ gives
  exact residual ODEs $\dot\mu^i = -k_i \mu^i$ and exponential decay
  $\mu^i(t) = \mu^i(0) e^{-k_i t}$ on any interval $[0, T]$ within $\mathcal{M}_0$, while
  reducing to `paperControlLaw` when $\mu = 0$; the configuration-tangent counterpart
  `tangentStabControlLaw` likewise enforces $\dot{\tilde\mu}^i = -k_i \tilde\mu^i$ and
  $\tilde\mu^i(t) = \tilde\mu^i(0) e^{-k_i t}$ while reducing to `repairedControlLaw` when
  $\tilde\mu = 0$.
- **Remark 2** (lines 857–859): explicit altitude trajectories
  $e_3^\top p(t) = e_3^\top p(0) + \frac{\mu^1(0)}{k_1}(1 - e^{-k_1 t})$ and
  $e_3^\top p(t) = e_3^\top p(0) + \frac{\tilde\mu^1(0)}{k_1}(1 - e^{-k_1 t})$ showing why
  velocity-residual convergence alone does not recover the configuration altitude $z_0$ without
  compatible holonomic initialization.

## Main declarations

- **Residuals & derivatives**: `Papers.arxiv_2602_24268.paperResidual`,
  `Papers.arxiv_2602_24268.tangentResidual`,
  `Papers.arxiv_2602_24268.hasDerivAt_paperResidual`,
  `Papers.arxiv_2602_24268.hasDerivAt_tangentResidual`.
- **Printed Section III-D controller & Source Erratum 4**:
  `Papers.arxiv_2602_24268.paperStabControlLaw`,
  `Papers.arxiv_2602_24268.paperStabControlLaw_eq_paperControlLaw_of_residual_zero`,
  `Papers.arxiv_2602_24268.hasDerivAt_paperResidual_under_paperStabControlLaw`,
  `Papers.arxiv_2602_24268.not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw`,
  `exists_not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw`.
- **Repaired Proposition 2 & Remark 2**:
  `Papers.arxiv_2602_24268.repairedPaperStabThrust`,
  `Papers.arxiv_2602_24268.repairedPaperStabControlLaw`,
  `Papers.arxiv_2602_24268.repairedPaperStabControlLaw_eq_paperControlLaw_of_residual_zero`,
  `Papers.arxiv_2602_24268.hasDerivAt_paperResidual_of_repairedPaperStabControlLaw`,
  `Papers.arxiv_2602_24268.paperResidual_eq_mul_exp_neg_of_repairedPaperStabControlLaw`,
  `Papers.arxiv_2602_24268.altitude_eq_of_repairedPaperStabControlLaw`,
  `Papers.arxiv_2602_24268.tangentStabThrust`,
  `Papers.arxiv_2602_24268.tangentStabTorque2`,
  `Papers.arxiv_2602_24268.tangentStabTorque3`,
  `Papers.arxiv_2602_24268.tangentStabControlLaw`,
  `Papers.arxiv_2602_24268.tangentStabControlLaw_eq_repairedControlLaw_of_residual_zero`,
  `Papers.arxiv_2602_24268.hasDerivAt_tangentResidual_of_tangentStabControlLaw`,
  `Papers.arxiv_2602_24268.tangentResidual_eq_mul_exp_neg_of_tangentStabControlLaw`,
  `Papers.arxiv_2602_24268.altitude_eq_of_tangentStabControlLaw`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Section III-D):
- Equations (31)–(38) (`\label{eq:mu_residuals}` through `\label{eq:tau3_stab}`), Proposition 2
  (lines 841–851), and Remark 2 (lines 857–859).

## Formalization Notes

- **Source Erratum 4** (Section III-D, Equation (36) `\label{eq:f_stab}` and Proposition 2,
  lines 776–782, 841–851): Equation (36) defines $f = m(g - k_3 \mu^3)/(e_3^\top b_3)$ using
  $-k_3 \mu^3$ instead of $-k_1 \mu^1$ (inconsistent with the residual indexing $\mu^1 = e_3^\top v$
  in Equation (31)). Along closed-loop solutions this produces
  $\dot\mu^1 = -k_3 \mu^3$ rather than the target dynamics $\dot\mu^1 = -k_1 \mu^1$ of Equation
  (35), violating Proposition 2 whenever
  $k_3 \mu^3(0) \neq k_1 \mu^1(0)$
  (`not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw`,
  `exists_not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw`). Replacing
  $-k_3 \mu^3$ with $-k_1 \mu^1$ yields $\dot\mu^i = -k_i \mu^i$ and
  $\mu^i(t) = \mu^i(0) e^{-k_i t}$ for all $i \in \{1, 2, 3\}$.
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

private lemma embeddedTorque_pointing_one (f τ2 τ3 : ℝ) :
    embeddedTorque pointingTorqueIdx ![f, τ2, τ3] 1 = τ2 := by
  rw [embeddedTorque_def, pointingTorqueIdx_def]
  simp [Fin.sum_univ_two]

private lemma embeddedTorque_pointing_two (f τ2 τ3 : ℝ) :
    embeddedTorque pointingTorqueIdx ![f, τ2, τ3] 2 = τ3 := by
  rw [embeddedTorque_def, pointingTorqueIdx_def]
  simp [Fin.sum_univ_two]

/-! ### 1. Velocity-level constraint residuals and time derivatives -/

section ResidualDynamics

/-- Paper's velocity-level constraint residuals $(\mu^1, \mu^2, \mu^3)$ from Equation (31)
(`\label{eq:mu_residuals}`, 0-indexed by `Fin 3`):
$$\mu^1 = e_3^\top v, \qquad \mu^2 = \Omega_3 - \frac{v_2}{\rho}, \qquad
\mu^3 = \Omega_2 + \frac{v_3}{\rho}.$$ -/
noncomputable def paperResidual (a : Fin 3) (R : SO3) (p Ω v : Fin 3 → ℝ) : ℝ :=
  constraintForm paperPointingCovectors a (R, p) (Ω, v)

@[simp]
theorem paperResidual_zero (R : SO3) (p Ω v : Fin 3 → ℝ) :
    paperResidual 0 R p Ω v = stdBasis 2 ⬝ᵥ v :=
  constraintForm_paperPointingCovectors_zero (R, p) (Ω, v)

@[simp]
theorem paperResidual_one (R : SO3) (p Ω v : Fin 3 → ℝ) :
    paperResidual 1 R p Ω v = Ω 2 - (radialDist p)⁻¹ * (bodyAxis R 1 ⬝ᵥ v) :=
  constraintForm_paperPointingCovectors_one (R, p) (Ω, v)

@[simp]
theorem paperResidual_two (R : SO3) (p Ω v : Fin 3 → ℝ) :
    paperResidual 2 R p Ω v = Ω 1 + (radialDist p)⁻¹ * (bodyAxis R 2 ⬝ᵥ v) :=
  constraintForm_paperPointingCovectors_two (R, p) (Ω, v)

/-- Configuration-tangent velocity residuals $(\tilde\mu^1, \tilde\mu^2, \tilde\mu^3)$
(0-indexed by `Fin 3`):
$$\tilde\mu^1 = e_3^\top v, \qquad \tilde\mu^2 = \Omega_3 + \frac{v_2}{\rho}, \qquad
\tilde\mu^3 = \Omega_2 - \frac{v_3}{\rho}.$$ -/
noncomputable def tangentResidual (a : Fin 3) (R : SO3) (p Ω v : Fin 3 → ℝ) : ℝ :=
  constraintForm tangentPointingCovectors a (R, p) (Ω, v)

@[simp]
theorem tangentResidual_zero (R : SO3) (p Ω v : Fin 3 → ℝ) :
    tangentResidual 0 R p Ω v = stdBasis 2 ⬝ᵥ v :=
  constraintForm_tangentPointingCovectors_zero (R, p) (Ω, v)

@[simp]
theorem tangentResidual_one (R : SO3) (p Ω v : Fin 3 → ℝ) :
    tangentResidual 1 R p Ω v = Ω 2 + (radialDist p)⁻¹ * (bodyAxis R 1 ⬝ᵥ v) :=
  constraintForm_tangentPointingCovectors_one (R, p) (Ω, v)

@[simp]
theorem tangentResidual_two (R : SO3) (p Ω v : Fin 3 → ℝ) :
    tangentResidual 2 R p Ω v = Ω 1 - (radialDist p)⁻¹ * (bodyAxis R 2 ⬝ᵥ v) :=
  constraintForm_tangentPointingCovectors_two (R, p) (Ω, v)

/-- Time derivatives of the paper's velocity residuals $(\mu^1, \mu^2, \mu^3)$ along any
quadrotor solution on $S$ when $p(t) \neq 0$ (Equations (32)–(34),
`\label{eq:mu3dot}`–`\label{eq:mu2dot}`). -/
theorem hasDerivAt_paperResidual {S : Set ℝ} {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k : Fin 3, J k ≠ 0) {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    {f : ℝ → ℝ} {τ : ℝ → Fin 3 → ℝ}
    (hsol : IsQuadrotorSolutionOn S m g J R p Ω v f τ) {t : ℝ} (ht : t ∈ S) (hp : p t ≠ 0) :
    HasDerivAt (fun s ↦ paperResidual 0 (R s) (p s) (Ω s) (v s))
        ((f t / m) * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 2) - g) t ∧
      HasDerivAt (fun s ↦ paperResidual 1 (R s) (p s) (Ω s) (v s))
        (((J 0 - J 1) / J 2) * (Ω t 0 * Ω t 1) + τ t 2 / J 2 -
          (Ω t 0 * (bodyAxis (R t) 2 ⬝ᵥ v t) - Ω t 2 * (bodyAxis (R t) 0 ⬝ᵥ v t) -
            g * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 1)) / radialDist (p t) +
          (bodyAxis (R t) 1 ⬝ᵥ v t) * (unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t ∧
      HasDerivAt (fun s ↦ paperResidual 2 (R s) (p s) (Ω s) (v s))
        (((J 2 - J 0) / J 1) * (Ω t 2 * Ω t 0) + τ t 1 / J 1 +
          (Ω t 1 * (bodyAxis (R t) 0 ⬝ᵥ v t) - Ω t 0 * (bodyAxis (R t) 1 ⬝ᵥ v t) +
            f t / m - g * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 2)) / radialDist (p t) -
          (bodyAxis (R t) 2 ⬝ᵥ v t) * (unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t := by
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp |>.ne'
  have hω := hasDerivAt_omega_of_isQuadrotorSolutionOn hJ hsol ht
  have hv := hasDerivAt_vel_of_isQuadrotorSolutionOn hm hsol ht
  have hv_comp := hasDerivAt_bodyVel_components hm hsol ht
  have hinv_d : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹)
      (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t :=
    (hasDerivAt_radialDist (hsol.1 t ht).1 hp).inv hρ_ne
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [paperResidual_zero]
    refine (Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis 2)) hv).congr_deriv ?_
    simp only [zero_dotProduct, zero_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      stdBasis_dotProduct, ite_true, mul_one]
  · simp_rw [paperResidual_one]
    refine (hω.2.2.sub (hinv_d.mul hv_comp.1)).congr_deriv ?_
    field_simp [hJ 2, hρ_ne]; ring
  · simp_rw [paperResidual_two]
    refine (hω.2.1.add (hinv_d.mul hv_comp.2)).congr_deriv ?_
    field_simp [hJ 1, hρ_ne]; ring

/-- Time derivatives of the configuration-tangent residuals $(\tilde\mu^1, \tilde\mu^2,
\tilde\mu^3)$ along any quadrotor solution on $S$ when $p(t) \neq 0$. -/
theorem hasDerivAt_tangentResidual {S : Set ℝ} {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ : ∀ k : Fin 3, J k ≠ 0) {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    {f : ℝ → ℝ} {τ : ℝ → Fin 3 → ℝ}
    (hsol : IsQuadrotorSolutionOn S m g J R p Ω v f τ) {t : ℝ} (ht : t ∈ S) (hp : p t ≠ 0) :
    HasDerivAt (fun s ↦ tangentResidual 0 (R s) (p s) (Ω s) (v s))
        ((f t / m) * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 2) - g) t ∧
      HasDerivAt (fun s ↦ tangentResidual 1 (R s) (p s) (Ω s) (v s))
        (((J 0 - J 1) / J 2) * (Ω t 0 * Ω t 1) + τ t 2 / J 2 +
          (Ω t 0 * (bodyAxis (R t) 2 ⬝ᵥ v t) - Ω t 2 * (bodyAxis (R t) 0 ⬝ᵥ v t) -
            g * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 1)) / radialDist (p t) -
          (bodyAxis (R t) 1 ⬝ᵥ v t) * (unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t ∧
      HasDerivAt (fun s ↦ tangentResidual 2 (R s) (p s) (Ω s) (v s))
        (((J 2 - J 0) / J 1) * (Ω t 2 * Ω t 0) + τ t 1 / J 1 -
          (Ω t 1 * (bodyAxis (R t) 0 ⬝ᵥ v t) - Ω t 0 * (bodyAxis (R t) 1 ⬝ᵥ v t) +
            f t / m - g * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 2)) / radialDist (p t) +
          (bodyAxis (R t) 2 ⬝ᵥ v t) * (unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t := by
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp |>.ne'
  have hω := hasDerivAt_omega_of_isQuadrotorSolutionOn hJ hsol ht
  have hv := hasDerivAt_vel_of_isQuadrotorSolutionOn hm hsol ht
  have hv_comp := hasDerivAt_bodyVel_components hm hsol ht
  have hinv_d : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹)
      (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t :=
    (hasDerivAt_radialDist (hsol.1 t ht).1 hp).inv hρ_ne
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [tangentResidual_zero]
    refine (Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis 2)) hv).congr_deriv ?_
    simp only [zero_dotProduct, zero_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      stdBasis_dotProduct, ite_true, mul_one]
  · simp_rw [tangentResidual_one]
    refine (hω.2.2.add (hinv_d.mul hv_comp.1)).congr_deriv ?_
    field_simp [hJ 2, hρ_ne]; ring
  · simp_rw [tangentResidual_two]
    refine (hω.2.1.sub (hinv_d.mul hv_comp.2)).congr_deriv ?_
    field_simp [hJ 1, hρ_ne]; ring

end ResidualDynamics

/-! ### 2. Printed Section III-D stabilizer (Equations (36)–(38)) and Source Erratum 4 -/

section PrintedStabilizationAndErratum

/-- Paper's off-manifold thrust law from Equation (36):
$$f = m \frac{g - k_3 \mu^3}{e_3^\top b_3}.$$ -/
noncomputable def paperStabThrust (m g : ℝ) (k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : ℝ :=
  m * ((g - k 2 * paperResidual 2 R p Ω v) / (stdBasis 2 ⬝ᵥ bodyAxis R 2))

/-- Paper's off-manifold $\tau_2$ stabilization law from Equation (37):
$$\tau_2 = J_2\!\left[-k_3\mu^3 - \frac{J_3 - J_1}{J_2}\Omega_3\Omega_1 -
\frac{\Omega_2 v_1 - \Omega_1 v_2 + \frac{f}{m} - g s_3}{\rho} +
\frac{v_3 (\hat p^\top v)}{\rho^2}\right].$$ -/
noncomputable def paperStabTorque2 (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  let v0 := bodyAxis R 0 ⬝ᵥ v
  let v1 := bodyAxis R 1 ⬝ᵥ v
  let v2 := bodyAxis R 2 ⬝ᵥ v
  let s3 := stdBasis 2 ⬝ᵥ bodyAxis R 2
  let ρ := radialDist p
  J 1 * (-k 2 * paperResidual 2 R p Ω v - ((J 2 - J 0) / J 1) * (Ω 2 * Ω 0) -
    (Ω 1 * v0 - Ω 0 * v1 + f / m - g * s3) / ρ + (v2 * (unitRadial p ⬝ᵥ v)) / ρ ^ 2)

/-- Paper's off-manifold $\tau_3$ stabilization law from Equation (38):
$$\tau_3 = J_3\!\left[-k_2\mu^2 - \frac{J_1 - J_2}{J_3}\Omega_1\Omega_2 +
\frac{\Omega_1 v_3 - \Omega_3 v_1 - g s_2}{\rho} -
\frac{v_2 (\hat p^\top v)}{\rho^2}\right].$$ -/
noncomputable def paperStabTorque3 (g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : ℝ :=
  let v0 := bodyAxis R 0 ⬝ᵥ v
  let v1 := bodyAxis R 1 ⬝ᵥ v
  let v2 := bodyAxis R 2 ⬝ᵥ v
  let s2 := stdBasis 2 ⬝ᵥ bodyAxis R 1
  let ρ := radialDist p
  J 2 * (-k 1 * paperResidual 1 R p Ω v - ((J 0 - J 1) / J 2) * (Ω 0 * Ω 1) +
    (Ω 0 * v2 - Ω 2 * v0 - g * s2) / ρ - (v1 * (unitRadial p ⬝ᵥ v)) / ρ ^ 2)

/-- Bundled reduced input $(f, \tau_2, \tau_3)$ from Equations (36)–(38)
(`\label{eq:f_stab}`–`\label{eq:tau3_stab}`). -/
noncomputable def paperStabControlLaw (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let f := paperStabThrust m g k R p Ω v
  ![f, paperStabTorque2 m g J k R p Ω v f, paperStabTorque3 g J k R p Ω v]

/-- When $(R, p) \in \mathcal{M}$ and all residuals vanish ($\mu^1 = \mu^2 = \mu^3 = 0$), the
off-manifold law `paperStabControlLaw` reduces identically to the invariance-enforcing law
`paperControlLaw` (Section III-D, line 834). -/
theorem paperStabControlLaw_eq_paperControlLaw_of_residual_zero {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (k : Fin 3 → ℝ)
    {R : SO3} {p Ω v : Fin 3 → ℝ} (hM : (R, p) ∈ pointingSet)
    (hres : ∀ a : Fin 3, paperResidual a R p Ω v = 0) :
    paperStabControlLaw m g J k R p Ω v = paperControlLaw m g J R p Ω := by
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis R 2 ≠ 0 := hM.1.1
  have hρ_ne : radialDist p ≠ 0 := (radialDist_pos_iff p).mpr hM.1.2 |>.ne'
  have hr1 : paperResidual 1 R p Ω v = 0 := hres 1
  have hr2 : paperResidual 2 R p Ω v = 0 := hres 2
  have hv1 : bodyAxis R 1 ⬝ᵥ v = radialDist p * Ω 2 := by
    simp only [paperResidual_one] at hr1
    have h' := congrArg (fun x ↦ radialDist p * x) hr1
    simp only [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul] at h'
    linarith
  have hv2 : bodyAxis R 2 ⬝ᵥ v = -(radialDist p * Ω 1) := by
    simp only [paperResidual_two] at hr2
    have h' := congrArg (fun x ↦ radialDist p * x) hr2
    simp only [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul] at h'
    linarith
  have hpv : unitRadial p ⬝ᵥ v = -(bodyAxis R 0 ⬝ᵥ v) := by
    have hb0 : unitRadial p = -bodyAxis R 0 := by rw [hM.2, neg_neg]
    rw [hb0, neg_dotProduct]
  have hf_eq : paperStabThrust m g k R p Ω v = pointingThrust m g R := by
    simp only [paperStabThrust, hr2, pointingThrust_def]
    field_simp [hm, hs3]; ring
  ext l; fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [paperStabControlLaw, paperControlLaw_def]; simpa using hf_eq
  · rw [paperStabControlLaw, paperControlLaw_def, paperTorque2_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hf_eq, paperStabTorque2, hr2,
      pointingThrust_def]
    rw [hpv, hv1, hv2]; field_simp [hm, hJ1, hs3, hρ_ne]; ring
  · rw [paperStabControlLaw, paperControlLaw_def, paperTorque3_def]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, paperStabTorque3, hr1]
    rw [hpv, hv1, hv2]; field_simp [hJ2, hρ_ne]; ring

/-- Closed-loop residual derivatives under Equations (36)–(38)
(`\label{eq:f_stab}`–`\label{eq:tau3_stab}`) on $\mathcal{M}_0$:
$$\dot\mu^1 = -k_3 \mu^3, \qquad \dot\mu^2 = -k_2 \mu^2, \qquad \dot\mu^3 = -k_3 \mu^3.$$
Notice that $\dot\mu^1$ equals $-k_3 \mu^3$ rather than $-k_1 \mu^1$ because Equation (36)
contains $-k_3 \mu^3$ instead of $-k_1 \mu^1$. -/
theorem hasDerivAt_paperResidual_under_paperStabControlLaw {S : Set ℝ} {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} (hJ : ∀ k : Fin 3, J k ≠ 0) (k : Fin 3 → ℝ)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ S, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn S m g J R p Ω v
      (fun t ↦ paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t))))
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ paperResidual 0 (R s) (p s) (Ω s) (v s))
        (-k 2 * paperResidual 2 (R t) (p t) (Ω t) (v t)) t ∧
      HasDerivAt (fun s ↦ paperResidual 1 (R s) (p s) (Ω s) (v s))
        (-k 1 * paperResidual 1 (R t) (p t) (Ω t) (v t)) t ∧
      HasDerivAt (fun s ↦ paperResidual 2 (R s) (p s) (Ω s) (v s))
        (-k 2 * paperResidual 2 (R t) (p t) (Ω t) (v t)) t := by
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis (R t) 2 ≠ 0 := (hfeas t ht).1
  have hp_ne : p t ≠ 0 := (hfeas t ht).2
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp_ne |>.ne'
  have hd := hasDerivAt_paperResidual hm hJ hsol ht hp_ne
  refine ⟨hd.1.congr_deriv ?_, hd.2.1.congr_deriv ?_, hd.2.2.congr_deriv ?_⟩
  · simp only [paperStabControlLaw, Matrix.cons_val_zero, paperStabThrust]
    field_simp [hm, hs3]; ring
  · rw [paperStabControlLaw, embeddedTorque_pointing_two]
    simp only [paperStabTorque3]; field_simp [hJ 2, hρ_ne]; ring
  · rw [paperStabControlLaw, embeddedTorque_pointing_one]
    simp only [Matrix.cons_val_zero, paperStabTorque2]; field_simp [hm, hJ 1, hρ_ne]; ring

private lemma not_hasDerivAt_paperResidual_eq_neg_gain_on {T : ℝ} (hT : 0 ≤ T) :
    let m : ℝ := 1
    let g : ℝ := 9.8
    let J : Fin 3 → ℝ := ![2, 2, 6]
    let k : Fin 3 → ℝ := ![1, 1, 2]
    ∀ {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ},
      (∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet) →
      IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
        (fun t ↦ paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
        (fun t ↦ embeddedTorque pointingTorqueIdx
          (paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t))) →
      R 0 = 1 → p 0 = stdBasis 0 → Ω 0 = 0 → v 0 = stdBasis 2 →
      ¬ HasDerivAt (fun s ↦ paperResidual 0 (R s) (p s) (Ω s) (v s))
          (-k 0 * paperResidual 0 (R 0) (p 0) (Ω 0) (v 0)) 0 := by
  intro m g J k R p Ω v hfeas hsol hR0 hp0 hΩ0 hv0 hclaim
  have hJ : ∀ i : Fin 3, J i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [J]
  have hd := (hasDerivAt_paperResidual_under_paperStabControlLaw (by norm_num [m]) hJ k
    hfeas hsol ⟨le_rfl, hT⟩).1
  have heq := hd.unique hclaim
  have hρ0 : radialDist (p 0) = 1 := by
    rw [hp0, radialDist_eq_sqrt_dotProduct, stdBasis_dotProduct]; simp
  have hb2 : bodyAxis (R 0) 2 = stdBasis 2 := by
    rw [hR0]; ext i; simp [Matrix.one_apply]
  simp only [paperResidual_zero, paperResidual_two, hΩ0, hv0, hρ0, hb2, stdBasis_dotProduct,
    Pi.zero_apply, ite_true, inv_one, mul_one, zero_add, k] at heq
  norm_num at heq

/-- **Source Erratum 4 counterexample (Section III-D, Equation (36) `\label{eq:f_stab}` and
Proposition 2)**: for $(m, g, J_1, J_2, J_3) = (1, 9.8, 2, 2, 6)$, positive gains
$(k_1, k_2, k_3) = (1, 1, 2)$, and any quadrotor solution driven by Equations (36)–(38) initialized
at $(R(0), p(0)) = (I, e_1) \in \mathcal{M}_0$, $\Omega(0) = 0$, $v(0) = e_3$ (where
$\mu^1(0) = 1$, $\mu^2(0) = 0$, $\mu^3(0) = 1$), we have
$\dot\mu^1(0) = -2 \neq -1 = -k_1 \mu^1(0)$. -/
theorem not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw :
    let m : ℝ := 1
    let g : ℝ := 9.8
    let J : Fin 3 → ℝ := ![2, 2, 6]
    let k : Fin 3 → ℝ := ![1, 1, 2]
    ∀ {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ},
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (R t, p t) ∈ feasibleSet) →
      IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) 1) m g J R p Ω v
        (fun t ↦ paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
        (fun t ↦ embeddedTorque pointingTorqueIdx
          (paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t))) →
      R 0 = 1 → p 0 = stdBasis 0 → Ω 0 = 0 → v 0 = stdBasis 2 →
      ¬ HasDerivAt (fun s ↦ paperResidual 0 (R s) (p s) (Ω s) (v s))
          (-k 0 * paperResidual 0 (R 0) (p 0) (Ω 0) (v 0)) 0 :=
  not_hasDerivAt_paperResidual_eq_neg_gain_on zero_le_one

private noncomputable def rawBodyAxis (x : QuadRawState) (i : Fin 3) : Fin 3 → ℝ :=
  Matrix.of x.1 *ᵥ stdBasis i

private lemma rawBodyAxis_eq (R : SO3) (p Ω v : Fin 3 → ℝ) (i : Fin 3) :
    rawBodyAxis (R.1, p, Ω, v) i = bodyAxis R i := rfl

private lemma contDiffAt_rawBodyAxis (x₀ : QuadRawState) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun x : QuadRawState ↦ rawBodyAxis x i) x₀ := by
  rw [contDiffAt_pi]
  intro r
  simp only [rawBodyAxis, mulVec_stdBasis, Matrix.col_apply, Matrix.of_apply]
  exact contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_fst r) i

private lemma contDiffAt_dotProduct {u v : QuadRawState → Fin 3 → ℝ} {x₀ : QuadRawState}
    (hu : ContDiffAt ℝ 1 u x₀) (hv : ContDiffAt ℝ 1 v x₀) :
    ContDiffAt ℝ 1 (fun x ↦ u x ⬝ᵥ v x) x₀ := by
  simp only [dotProduct]
  exact ContDiffAt.sum fun i _ ↦ (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv i)

private noncomputable def rawPaperStabThrust (m g : ℝ) (k : Fin 3 → ℝ) (x : QuadRawState) : ℝ :=
  m * ((g - k 2 * (x.2.2.1 1 + (radialDist x.2.1)⁻¹ * (rawBodyAxis x 2 ⬝ᵥ x.2.2.2))) *
    (stdBasis 2 ⬝ᵥ rawBodyAxis x 2)⁻¹)

private noncomputable def rawPaperStabTorque (m g : ℝ) (J k : Fin 3 → ℝ)
    (x : QuadRawState) : Fin 3 → ℝ :=
  let v0 := rawBodyAxis x 0 ⬝ᵥ x.2.2.2
  let v1 := rawBodyAxis x 1 ⬝ᵥ x.2.2.2
  let v2 := rawBodyAxis x 2 ⬝ᵥ x.2.2.2
  let ρinv := (radialDist x.2.1)⁻¹
  ![0,
    J 1 * (-k 2 * (x.2.2.1 1 + ρinv * v2) - ((J 2 - J 0) / J 1) * (x.2.2.1 2 * x.2.2.1 0) -
      (x.2.2.1 1 * v0 - x.2.2.1 0 * v1 + rawPaperStabThrust m g k x / m -
        g * (stdBasis 2 ⬝ᵥ rawBodyAxis x 2)) * ρinv +
      (v2 * (unitRadial x.2.1 ⬝ᵥ x.2.2.2)) * (ρinv * ρinv)),
    J 2 * (-k 1 * (x.2.2.1 2 - ρinv * v1) - ((J 0 - J 1) / J 2) * (x.2.2.1 0 * x.2.2.1 1) +
      (x.2.2.1 0 * v2 - x.2.2.1 2 * v0 - g * (stdBasis 2 ⬝ᵥ rawBodyAxis x 1)) * ρinv -
      (v1 * (unitRadial x.2.1 ⬝ᵥ x.2.2.2)) * (ρinv * ρinv))]

private lemma rawPaperStabThrust_eq (m g : ℝ) (k : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) :
    rawPaperStabThrust m g k (R.1, p, Ω, v) = paperStabThrust m g k R p Ω v := by
  simp only [rawPaperStabThrust, paperStabThrust, rawBodyAxis_eq, paperResidual_two,
    div_eq_mul_inv]

private lemma rawPaperStabTorque_eq (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) :
    rawPaperStabTorque m g J k (R.1, p, Ω, v) =
      embeddedTorque pointingTorqueIdx (paperStabControlLaw m g J k R p Ω v) := by
  ext i
  rw [embeddedTorque_def, pointingTorqueIdx_def]
  fin_cases i <;>
    simp [rawPaperStabTorque, paperStabControlLaw, paperStabTorque2, paperStabTorque3,
      rawPaperStabThrust_eq, rawBodyAxis_eq, paperResidual_one, paperResidual_two,
      Fin.sum_univ_two, div_eq_mul_inv, sq]

private lemma contDiffAt_rawPaperStab {m g : ℝ} {J k : Fin 3 → ℝ} {x₀ : QuadRawState}
    (hp₀ : x₀.2.1 ≠ 0) (hs3₀ : stdBasis 2 ⬝ᵥ rawBodyAxis x₀ 2 ≠ 0) :
    ContDiffAt ℝ 1 (rawPaperStabThrust m g k) x₀ ∧
      ContDiffAt ℝ 1 (rawPaperStabTorque m g J k) x₀ := by
  have hρinv := contDiffAt_radialDist_inv hp₀
  have hu := contDiffAt_unitRadial hp₀
  have hΩ : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.2.1 i) x₀ :=
    fun i ↦ contDiffAt_pi.mp contDiffAt_snd.snd.fst i
  have hv : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.2.2) x₀ := contDiffAt_snd.snd.snd
  have hv_comp : ∀ i : Fin 3,
      ContDiffAt ℝ 1 (fun x : QuadRawState ↦ rawBodyAxis x i ⬝ᵥ x.2.2.2) x₀ :=
    fun i ↦ contDiffAt_dotProduct (contDiffAt_rawBodyAxis x₀ i) hv
  have hs2 : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ stdBasis 2 ⬝ᵥ rawBodyAxis x 1) x₀ :=
    contDiffAt_dotProduct contDiffAt_const (contDiffAt_rawBodyAxis x₀ 1)
  have hs3 : ContDiffAt ℝ 1 (fun x : QuadRawState ↦ stdBasis 2 ⬝ᵥ rawBodyAxis x 2) x₀ :=
    contDiffAt_dotProduct contDiffAt_const (contDiffAt_rawBodyAxis x₀ 2)
  have hr1 := (hΩ 2).sub (hρinv.mul (hv_comp 1))
  have hr2 := (hΩ 1).add (hρinv.mul (hv_comp 2))
  have hf : ContDiffAt ℝ 1 (rawPaperStabThrust m g k) x₀ :=
    contDiffAt_const.mul
      ((contDiffAt_const.sub (contDiffAt_const.mul hr2)).mul (hs3.inv hs3₀))
  have huv := contDiffAt_dotProduct hu hv
  have hτ2 : ContDiffAt ℝ 1 (fun x ↦ rawPaperStabTorque m g J k x 1) x₀ := by
    dsimp only [rawPaperStabTorque, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact contDiffAt_const.mul
      ((((contDiffAt_const.mul hr2).sub (contDiffAt_const.mul ((hΩ 2).mul (hΩ 0)))).sub
        (((((hΩ 1).mul (hv_comp 0)).sub ((hΩ 0).mul (hv_comp 1))).add (hf.div_const m)).sub
          (contDiffAt_const.mul hs3) |>.mul hρinv)).add
        (((hv_comp 2).mul huv).mul (hρinv.mul hρinv)))
  have hτ3 : ContDiffAt ℝ 1 (fun x ↦ rawPaperStabTorque m g J k x 2) x₀ := by
    dsimp only [rawPaperStabTorque, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact contDiffAt_const.mul
      ((((contDiffAt_const.mul hr1).sub (contDiffAt_const.mul ((hΩ 0).mul (hΩ 1)))).add
        (((((hΩ 0).mul (hv_comp 2)).sub ((hΩ 2).mul (hv_comp 0))).sub
          (contDiffAt_const.mul hs2)).mul hρinv)).sub
        (((hv_comp 1).mul huv).mul (hρinv.mul hρinv)))
  refine ⟨hf, contDiffAt_pi.mpr fun i ↦ ?_⟩
  fin_cases i
  · simpa [rawPaperStabTorque] using contDiffAt_const
  · exact hτ2
  · exact hτ3

/-- **Source Erratum 4 (non-vacuous existential counterexample via local ODE existence)**:
for $(m, g, J_1, J_2, J_3) = (1, 9.8, 2, 2, 6)$ and positive gains $(k_1, k_2, k_3) = (1, 1, 2)$,
there exist $T > 0$ and a closed-loop quadrotor solution $(R, p, \Omega, v)$ on $[0, T]$ within
$\mathcal{M}_0$ driven by Equations (36)–(38) (`paperStabControlLaw`) initialized at
$(R(0), p(0), \Omega(0), v(0)) = (I, e_1, 0, e_3)$ such that
$\dot\mu^1(0) = -2 \neq -1 = -k_1 \mu^1(0)$. -/
theorem exists_not_hasDerivAt_paperResidual_eq_neg_gain_under_paperStabControlLaw :
    let m : ℝ := 1
    let g : ℝ := 9.8
    let J : Fin 3 → ℝ := ![2, 2, 6]
    let k : Fin 3 → ℝ := ![1, 1, 2]
    ∃ (T : ℝ) (_ : 0 < T) (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet) ∧
      IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
        (fun t ↦ paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
        (fun t ↦ embeddedTorque pointingTorqueIdx
          (paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t))) ∧
      R 0 = 1 ∧ p 0 = stdBasis 0 ∧ Ω 0 = 0 ∧ v 0 = stdBasis 2 ∧
      ¬ HasDerivAt (fun s ↦ paperResidual 0 (R s) (p s) (Ω s) (v s))
          (-k 0 * paperResidual 0 (R 0) (p 0) (Ω 0) (v 0)) 0 := by
  intro m g J k
  let x₀ : QuadRawState := ((1 : SO3).1, stdBasis 0, 0, stdBasis 2)
  have hp₀ : x₀.2.1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [x₀] at this
  have hx₀_22 : x₀.1 2 2 = 1 := rfl
  have hs3₀ : stdBasis 2 ⬝ᵥ rawBodyAxis x₀ 2 ≠ 0 := by
    rw [rawBodyAxis, stdBasis_dotProduct_vec, mulVec_stdBasis]
    change x₀.1 2 2 ≠ 0
    rw [hx₀_22]; exact one_ne_zero
  obtain ⟨hf, hτ⟩ := contDiffAt_rawPaperStab (m := m) (g := g) (J := J) (k := k) hp₀ hs3₀
  let U : Set QuadRawState := {x | x.1 2 2 ≠ 0 ∧ x.2.1 ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage ((continuous_apply (2 : Fin 3)).comp
      ((continuous_apply (2 : Fin 3)).comp continuous_fst))).inter
      (isOpen_ne.preimage continuous_snd.fst)
  have hJ : ∀ i : Fin 3, J i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [J]
  have hx₀_U : x₀ ∈ U := ⟨by rw [hx₀_22]; exact one_ne_zero, hp₀⟩
  obtain ⟨T, hT, R, p, Ω, v, hR0, hp0, hΩ0, hv0, hU_mem, hsol_raw⟩ :=
    exists_local_quadrotor_solution_of_contDiffAt (m := m) (g := g) (J := J)
      (by norm_num [m]) hJ hf hτ (hU_open.mem_nhds hx₀_U)
  have hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet := fun t ht ↦ by
    refine ⟨?_, (hU_mem t ht).2⟩
    rw [stdBasis_dotProduct_vec, bodyAxis_def, mulVec_stdBasis]
    exact (hU_mem t ht).1
  have hf_eq : (fun t ↦ rawPaperStabThrust m g k ((R t).1, p t, Ω t, v t)) =
      (fun t ↦ paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0) :=
    funext fun t ↦ rawPaperStabThrust_eq m g k (R t) (p t) (Ω t) (v t)
  have hτ_eq : (fun t ↦ rawPaperStabTorque m g J k ((R t).1, p t, Ω t, v t)) =
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t))) :=
    funext fun t ↦ rawPaperStabTorque_eq m g J k (R t) (p t) (Ω t) (v t)
  have hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (paperStabControlLaw m g J k (R t) (p t) (Ω t) (v t))) := by
    rwa [hf_eq, hτ_eq] at hsol_raw
  exact ⟨T, hT, R, p, Ω, v, hfeas, hsol, hR0, hp0, hΩ0, hv0,
    not_hasDerivAt_paperResidual_eq_neg_gain_on hT.le hfeas hsol hR0 hp0 hΩ0 hv0⟩

end PrintedStabilizationAndErratum

/-! ### 3. Repaired Proposition 2 and Remark 2 -/

section RepairedProposition2AndRemark2

/-- Integrating-factor lemma on $[0, T]$: if $\dot y(t) = -k \, y(t)$ for all $t \in [0, T]$
($T \ge 0$), then $y(t) = y(0) e^{-k t}$ for all $t \in [0, T]$. -/
private theorem eq_mul_exp_neg_of_hasDerivAt_eq_neg_mul {T k : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (-k * y t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, y t = y 0 * Real.exp (-k * t) := by
  let z : ℝ → ℝ := fun t ↦ Real.exp (k * t) * y t
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt z 0 t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (k * s)) (k * Real.exp (k * t)) t := by
      have hlin : HasDerivAt (fun s ↦ k * s) k t := by
        simpa using (hasDerivAt_id' t).const_mul k
      exact ((Real.hasDerivAt_exp (k * t)).comp t hlin).congr_deriv (by ring)
    exact (hexp.mul (hy t ht)).congr_deriv (by ring)
  intro t ht
  have hconst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs ↦ (hz s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht ⟨le_rfl, hT⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, z, mul_zero, Real.exp_zero, one_mul] at hconst
  calc y t = Real.exp (-k * t) * (Real.exp (k * t) * y t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-k * t) * y 0 := by rw [hconst]
    _ = y 0 * Real.exp (-k * t) := mul_comm _ _

/-- Repaired off-manifold thrust law using $-k_1 \mu^1$ (in place of $-k_3 \mu^3$ in Equation (36)):
$$f = m \frac{g - k_1 \mu^1}{e_3^\top b_3}.$$ -/
noncomputable def repairedPaperStabThrust (m g : ℝ) (k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : ℝ :=
  m * ((g - k 0 * paperResidual 0 R p Ω v) / (stdBasis 2 ⬝ᵥ bodyAxis R 2))

/-- Bundled repaired Section III-D stabilizer for $(\mu^1, \mu^2, \mu^3)$. -/
noncomputable def repairedPaperStabControlLaw (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let f := repairedPaperStabThrust m g k R p Ω v
  ![f, paperStabTorque2 m g J k R p Ω v f, paperStabTorque3 g J k R p Ω v]

/-- When $(R, p) \in \mathcal{M}$ and all residuals vanish ($\mu^1 = \mu^2 = \mu^3 = 0$), the
repaired off-manifold law `repairedPaperStabControlLaw` reduces identically to the
invariance-enforcing law `paperControlLaw` (Section III-D, line 834). -/
theorem repairedPaperStabControlLaw_eq_paperControlLaw_of_residual_zero {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (k : Fin 3 → ℝ)
    {R : SO3} {p Ω v : Fin 3 → ℝ} (hM : (R, p) ∈ pointingSet)
    (hres : ∀ a : Fin 3, paperResidual a R p Ω v = 0) :
    repairedPaperStabControlLaw m g J k R p Ω v = paperControlLaw m g J R p Ω := by
  have hf_eq : repairedPaperStabThrust m g k R p Ω v = paperStabThrust m g k R p Ω v := by
    simp only [repairedPaperStabThrust, paperStabThrust, hres 0, hres 2, mul_zero, sub_zero]
  have hlaw_eq :
      repairedPaperStabControlLaw m g J k R p Ω v = paperStabControlLaw m g J k R p Ω v := by
    simp only [repairedPaperStabControlLaw, paperStabControlLaw, hf_eq]
  rw [hlaw_eq]
  exact paperStabControlLaw_eq_paperControlLaw_of_residual_zero hm hJ1 hJ2 k hM hres

/-- **Repaired Proposition 2 (closed-loop residual ODEs for $\mu^i$, lines 841–851)**:
along any quadrotor solution on $[0, T]$ within $\mathcal{M}_0$ driven by
`repairedPaperStabControlLaw`, the residuals satisfy Equation (35):
$$\dot\mu^a(t) = -k_a \mu^a(t), \qquad a \in \{0, 1, 2\}, \quad t \in [0, T].$$ -/
theorem hasDerivAt_paperResidual_of_repairedPaperStabControlLaw {T m g : ℝ}
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ : ∀ i : Fin 3, J i ≠ 0) (k : Fin 3 → ℝ)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ repairedPaperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (repairedPaperStabControlLaw m g J k (R t) (p t) (Ω t) (v t)))) :
    ∀ a : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ paperResidual a (R s) (p s) (Ω s) (v s))
        (-k a * paperResidual a (R t) (p t) (Ω t) (v t)) t := by
  intro a t ht
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis (R t) 2 ≠ 0 := (hfeas t ht).1
  have hp_ne : p t ≠ 0 := (hfeas t ht).2
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp_ne |>.ne'
  have hd := hasDerivAt_paperResidual hm hJ hsol ht hp_ne
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine hd.1.congr_deriv ?_
    simp only [repairedPaperStabControlLaw, Matrix.cons_val_zero, repairedPaperStabThrust]
    field_simp [hm, hs3]; ring
  · refine hd.2.1.congr_deriv ?_
    rw [repairedPaperStabControlLaw, embeddedTorque_pointing_two]
    simp only [paperStabTorque3]; field_simp [hJ 2, hρ_ne]; ring
  · refine hd.2.2.congr_deriv ?_
    rw [repairedPaperStabControlLaw, embeddedTorque_pointing_one]
    simp only [Matrix.cons_val_zero, paperStabTorque2]; field_simp [hm, hJ 1, hρ_ne]; ring

/-- **Repaired Proposition 2 (exponential residual decay for $\mu^i$, lines 841–851)**:
along any quadrotor solution on $[0, T]$ within $\mathcal{M}_0$ driven by
`repairedPaperStabControlLaw`, the residuals satisfy
$$\mu^a(t) = \mu^a(0) e^{-k_a t}, \qquad a \in \{0, 1, 2\}, \quad t \in [0, T].$$ -/
theorem paperResidual_eq_mul_exp_neg_of_repairedPaperStabControlLaw {T m g : ℝ} (hT : 0 ≤ T)
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ : ∀ i : Fin 3, J i ≠ 0) (k : Fin 3 → ℝ)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ repairedPaperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (repairedPaperStabControlLaw m g J k (R t) (p t) (Ω t) (v t)))) :
    ∀ a : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T,
      paperResidual a (R t) (p t) (Ω t) (v t) =
        paperResidual a (R 0) (p 0) (Ω 0) (v 0) * Real.exp (-k a * t) := fun a ↦
  eq_mul_exp_neg_of_hasDerivAt_eq_neg_mul hT
    (hasDerivAt_paperResidual_of_repairedPaperStabControlLaw hm hJ k hfeas hsol a)

/-- Configuration-tangent off-manifold thrust law driving $\dot{\tilde\mu}^1 = -k_1 \tilde\mu^1$:
$$f^*_{\mathrm{stab}} = m \frac{g - k_1 \tilde\mu^1}{e_3^\top b_3}.$$ -/
noncomputable def tangentStabThrust (m g : ℝ) (k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : ℝ :=
  m * ((g - k 0 * tangentResidual 0 R p Ω v) / (stdBasis 2 ⬝ᵥ bodyAxis R 2))

/-- Definitional unfolding of `tangentStabThrust`. -/
theorem tangentStabThrust_def (m g : ℝ) (k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) :
    tangentStabThrust m g k R p Ω v =
      m * ((g - k 0 * tangentResidual 0 R p Ω v) / (stdBasis 2 ⬝ᵥ bodyAxis R 2)) := rfl

/-- Configuration-tangent off-manifold $\tau_2$ stabilization law driving $\dot{\tilde\mu}^3 =
-k_3 \tilde\mu^3$. -/
noncomputable def tangentStabTorque2 (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  let v0 := bodyAxis R 0 ⬝ᵥ v
  let v1 := bodyAxis R 1 ⬝ᵥ v
  let v2 := bodyAxis R 2 ⬝ᵥ v
  let s3 := stdBasis 2 ⬝ᵥ bodyAxis R 2
  let ρ := radialDist p
  J 1 * (-k 2 * tangentResidual 2 R p Ω v - ((J 2 - J 0) / J 1) * (Ω 2 * Ω 0) +
    (Ω 1 * v0 - Ω 0 * v1 + f / m - g * s3) / ρ - (v2 * (unitRadial p ⬝ᵥ v)) / ρ ^ 2)

/-- Definitional unfolding of `tangentStabTorque2`. -/
theorem tangentStabTorque2_def (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) (f : ℝ) :
    tangentStabTorque2 m g J k R p Ω v f =
      J 1 * (-k 2 * tangentResidual 2 R p Ω v - ((J 2 - J 0) / J 1) * (Ω 2 * Ω 0) +
        (Ω 1 * (bodyAxis R 0 ⬝ᵥ v) - Ω 0 * (bodyAxis R 1 ⬝ᵥ v) +
          f / m - g * (stdBasis 2 ⬝ᵥ bodyAxis R 2)) / radialDist p -
        ((bodyAxis R 2 ⬝ᵥ v) * (unitRadial p ⬝ᵥ v)) / radialDist p ^ 2) := rfl

/-- Configuration-tangent off-manifold $\tau_3$ stabilization law driving $\dot{\tilde\mu}^2 =
-k_2 \tilde\mu^2$. -/
noncomputable def tangentStabTorque3 (g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : ℝ :=
  let v0 := bodyAxis R 0 ⬝ᵥ v
  let v1 := bodyAxis R 1 ⬝ᵥ v
  let v2 := bodyAxis R 2 ⬝ᵥ v
  let s2 := stdBasis 2 ⬝ᵥ bodyAxis R 1
  let ρ := radialDist p
  J 2 * (-k 1 * tangentResidual 1 R p Ω v - ((J 0 - J 1) / J 2) * (Ω 0 * Ω 1) -
    (Ω 0 * v2 - Ω 2 * v0 - g * s2) / ρ + (v1 * (unitRadial p ⬝ᵥ v)) / ρ ^ 2)

/-- Definitional unfolding of `tangentStabTorque3`. -/
theorem tangentStabTorque3_def (g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) :
    tangentStabTorque3 g J k R p Ω v =
      J 2 * (-k 1 * tangentResidual 1 R p Ω v - ((J 0 - J 1) / J 2) * (Ω 0 * Ω 1) -
        (Ω 0 * (bodyAxis R 2 ⬝ᵥ v) - Ω 2 * (bodyAxis R 0 ⬝ᵥ v) -
          g * (stdBasis 2 ⬝ᵥ bodyAxis R 1)) / radialDist p +
        ((bodyAxis R 1 ⬝ᵥ v) * (unitRadial p ⬝ᵥ v)) / radialDist p ^ 2) := rfl

/-- Bundled configuration-tangent off-manifold stabilizer $(f^*_{\mathrm{stab}},
\tau^*_{2,\mathrm{stab}}, \tau^*_{3,\mathrm{stab}})$. -/
noncomputable def tangentStabControlLaw (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let f := tangentStabThrust m g k R p Ω v
  ![f, tangentStabTorque2 m g J k R p Ω v f, tangentStabTorque3 g J k R p Ω v]

/-- Definitional unfolding of `tangentStabControlLaw`. -/
theorem tangentStabControlLaw_def (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) :
    tangentStabControlLaw m g J k R p Ω v =
      ![tangentStabThrust m g k R p Ω v,
        tangentStabTorque2 m g J k R p Ω v (tangentStabThrust m g k R p Ω v),
        tangentStabTorque3 g J k R p Ω v] := rfl

/-- On $\mathcal{M}$, when $\tilde\mu = 0$, `tangentStabControlLaw` reduces identically to
`repairedControlLaw`. -/
theorem tangentStabControlLaw_eq_repairedControlLaw_of_residual_zero {m g : ℝ} (hm : m ≠ 0)
    {J : Fin 3 → ℝ} (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) (k : Fin 3 → ℝ)
    {R : SO3} {p Ω v : Fin 3 → ℝ} (hM : (R, p) ∈ pointingSet)
    (hres : ∀ a : Fin 3, tangentResidual a R p Ω v = 0) :
    tangentStabControlLaw m g J k R p Ω v = repairedControlLaw m g J R p Ω v := by
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis R 2 ≠ 0 := hM.1.1
  have hρ_ne : radialDist p ≠ 0 := (radialDist_pos_iff p).mpr hM.1.2 |>.ne'
  have hr0 : tangentResidual 0 R p Ω v = 0 := hres 0
  have hr1 : tangentResidual 1 R p Ω v = 0 := hres 1
  have hr2 : tangentResidual 2 R p Ω v = 0 := hres 2
  have hv1 : bodyAxis R 1 ⬝ᵥ v = -(radialDist p * Ω 2) := by
    simp only [tangentResidual_one] at hr1
    have h' := congrArg (fun x ↦ radialDist p * x) hr1
    simp only [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul] at h'
    linarith
  have hv2 : bodyAxis R 2 ⬝ᵥ v = radialDist p * Ω 1 := by
    simp only [tangentResidual_two] at hr2
    have h' := congrArg (fun x ↦ radialDist p * x) hr2
    simp only [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul] at h'
    linarith
  have hpv : unitRadial p ⬝ᵥ v = -(bodyAxis R 0 ⬝ᵥ v) := by
    have hb0 : unitRadial p = -bodyAxis R 0 := by rw [hM.2, neg_neg]
    rw [hb0, neg_dotProduct]
  have hf_eq : tangentStabThrust m g k R p Ω v = pointingThrust m g R := by
    simp only [tangentStabThrust, hr0, pointingThrust_def]
    field_simp [hm, hs3]; ring
  ext l; fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [tangentStabControlLaw, repairedControlLaw_def]; simpa using hf_eq
  · rw [tangentStabControlLaw, repairedControlLaw_def, repairedTorque2_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hf_eq, tangentStabTorque2, hr2,
      pointingThrust_def]
    rw [hpv, hv1, hv2]; field_simp [hm, hJ1, hs3, hρ_ne]; ring
  · rw [tangentStabControlLaw, repairedControlLaw_def, repairedTorque3_def]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, tangentStabTorque3, hr1]
    rw [hpv, hv1, hv2]; field_simp [hJ2, hρ_ne]; ring

/-- **Closed-loop residual ODEs for configuration-tangent residuals $\tilde\mu^i$**:
along any quadrotor solution on $[0, T]$ within $\mathcal{M}_0$ driven by `tangentStabControlLaw`,
$$\dot{\tilde\mu}^a(t) = -k_a \tilde\mu^a(t), \qquad a \in \{0, 1, 2\}, \quad t \in [0, T].$$ -/
theorem hasDerivAt_tangentResidual_of_tangentStabControlLaw {T m g : ℝ}
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ : ∀ i : Fin 3, J i ≠ 0) (k : Fin 3 → ℝ)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ tangentStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (tangentStabControlLaw m g J k (R t) (p t) (Ω t) (v t)))) :
    ∀ a : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ tangentResidual a (R s) (p s) (Ω s) (v s))
        (-k a * tangentResidual a (R t) (p t) (Ω t) (v t)) t := by
  intro a t ht
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis (R t) 2 ≠ 0 := (hfeas t ht).1
  have hp_ne : p t ≠ 0 := (hfeas t ht).2
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp_ne |>.ne'
  have hd := hasDerivAt_tangentResidual hm hJ hsol ht hp_ne
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine hd.1.congr_deriv ?_
    simp only [tangentStabControlLaw, Matrix.cons_val_zero, tangentStabThrust]
    field_simp [hm, hs3]; ring
  · refine hd.2.1.congr_deriv ?_
    rw [tangentStabControlLaw, embeddedTorque_pointing_two]
    simp only [tangentStabTorque3]; field_simp [hJ 2, hρ_ne]; ring
  · refine hd.2.2.congr_deriv ?_
    rw [tangentStabControlLaw, embeddedTorque_pointing_one]
    simp only [Matrix.cons_val_zero, tangentStabTorque2]; field_simp [hm, hJ 1, hρ_ne]; ring

/-- **Exponential convergence of configuration-tangent residuals**: along any quadrotor solution
on $[0, T]$ within $\mathcal{M}_0$ driven by `tangentStabControlLaw`,
$$\tilde\mu^a(t) = \tilde\mu^a(0) e^{-k_a t}, \qquad a \in \{0, 1, 2\}, \quad t \in [0, T].$$ -/
theorem tangentResidual_eq_mul_exp_neg_of_tangentStabControlLaw {T m g : ℝ} (hT : 0 ≤ T)
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ : ∀ i : Fin 3, J i ≠ 0) (k : Fin 3 → ℝ)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ tangentStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (tangentStabControlLaw m g J k (R t) (p t) (Ω t) (v t)))) :
    ∀ a : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T,
      tangentResidual a (R t) (p t) (Ω t) (v t) =
        tangentResidual a (R 0) (p 0) (Ω 0) (v 0) * Real.exp (-k a * t) := fun a ↦
  eq_mul_exp_neg_of_hasDerivAt_eq_neg_mul hT
    (hasDerivAt_tangentResidual_of_tangentStabControlLaw hm hJ k hfeas hsol a)

private theorem altitude_eq_of_vertical_vel_eq_mul_exp {T k₀ μ₀ : ℝ} (hT : 0 ≤ T) (hk₀ : k₀ ≠ 0)
    {p v : ℝ → Fin 3 → ℝ} (hp : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt p (v t) t)
    (hv3 : ∀ t ∈ Set.Icc (0 : ℝ) T, stdBasis 2 ⬝ᵥ v t = μ₀ * Real.exp (-k₀ * t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      stdBasis 2 ⬝ᵥ p t = stdBasis 2 ⬝ᵥ p 0 + (μ₀ / k₀) * (1 - Real.exp (-k₀ * t)) := by
  let φ : ℝ → ℝ := fun t ↦ stdBasis 2 ⬝ᵥ p t + (μ₀ / k₀) * Real.exp (-k₀ * t)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt φ 0 t := fun t ht ↦ by
    have hp_d : HasDerivAt (fun s ↦ stdBasis 2 ⬝ᵥ p s) (μ₀ * Real.exp (-k₀ * t)) t := by
      have hd := Dynamics.hasDerivAt_dotProduct (hasDerivAt_const t (stdBasis 2)) (hp t ht)
      simp only [zero_dotProduct, zero_add] at hd
      rwa [hv3 t ht] at hd
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-k₀ * s)) (-k₀ * Real.exp (-k₀ * t)) t := by
      have hlin : HasDerivAt (fun s ↦ -k₀ * s) (-k₀) t := by
        simpa using (hasDerivAt_id' t).const_mul (-k₀)
      exact ((Real.hasDerivAt_exp (-k₀ * t)).comp t hlin).congr_deriv (by ring)
    refine (hp_d.add (hexp_d.const_mul (μ₀ / k₀))).congr_deriv ?_
    field_simp [hk₀]; ring
  intro t ht
  have hconst := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs ↦ (hφ_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht ⟨le_rfl, hT⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, φ, mul_zero, Real.exp_zero, mul_one] at hconst
  linarith

/-- **Remark 2 (explicit holonomic altitude evolution under `repairedPaperStabControlLaw`,
lines 857–859)**: along any quadrotor solution on $[0, T]$ within $\mathcal{M}_0$ driven by
`repairedPaperStabControlLaw` with vertical gain $k_1 \neq 0$, the vertical position satisfies
$$e_3^\top p(t) = e_3^\top p(0) + \frac{\mu^1(0)}{k_1}\bigl(1 - e^{-k_1 t}\bigr),
\qquad t \in [0, T].$$ -/
theorem altitude_eq_of_repairedPaperStabControlLaw {T m g : ℝ} (hT : 0 ≤ T)
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ : ∀ i : Fin 3, J i ≠ 0) {k : Fin 3 → ℝ} (hk0 : k 0 ≠ 0)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ repairedPaperStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (repairedPaperStabControlLaw m g J k (R t) (p t) (Ω t) (v t)))) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      stdBasis 2 ⬝ᵥ p t =
        stdBasis 2 ⬝ᵥ p 0 +
          (paperResidual 0 (R 0) (p 0) (Ω 0) (v 0) / k 0) * (1 - Real.exp (-k 0 * t)) := by
  have hμ0 := paperResidual_eq_mul_exp_neg_of_repairedPaperStabControlLaw hT hm hJ k hfeas hsol 0
  refine altitude_eq_of_vertical_vel_eq_mul_exp hT hk0 (fun t ht ↦ (hsol.1 t ht).1) fun t ht ↦ ?_
  simpa [paperResidual_zero] using hμ0 t ht

/-- **Remark 2 (explicit holonomic altitude evolution under `tangentStabControlLaw`,
lines 857–859)**: along any quadrotor solution on $[0, T]$ within $\mathcal{M}_0$ driven by
`tangentStabControlLaw` with vertical gain $k_1 \neq 0$, the vertical position satisfies
$$e_3^\top p(t) = e_3^\top p(0) + \frac{\tilde\mu^1(0)}{k_1}\bigl(1 - e^{-k_1 t}\bigr),
\qquad t \in [0, T].$$ -/
theorem altitude_eq_of_tangentStabControlLaw {T m g : ℝ} (hT : 0 ≤ T)
    (hm : m ≠ 0) {J : Fin 3 → ℝ} (hJ : ∀ i : Fin 3, J i ≠ 0) {k : Fin 3 → ℝ} (hk0 : k 0 ≠ 0)
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet)
    (hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) m g J R p Ω v
      (fun t ↦ tangentStabControlLaw m g J k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (tangentStabControlLaw m g J k (R t) (p t) (Ω t) (v t)))) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      stdBasis 2 ⬝ᵥ p t =
        stdBasis 2 ⬝ᵥ p 0 +
          (tangentResidual 0 (R 0) (p 0) (Ω 0) (v 0) / k 0) * (1 - Real.exp (-k 0 * t)) := by
  have hμ0 := tangentResidual_eq_mul_exp_neg_of_tangentStabControlLaw hT hm hJ k hfeas hsol 0
  refine altitude_eq_of_vertical_vel_eq_mul_exp hT hk0 (fun t ht ↦ (hsol.1 t ht).1) fun t ht ↦ ?_
  simpa [tangentResidual_zero] using hμ0 t ht

end RepairedProposition2AndRemark2

end Papers.arxiv_2602_24268
