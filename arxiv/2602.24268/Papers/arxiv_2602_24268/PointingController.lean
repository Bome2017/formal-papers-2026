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

public import Papers.arxiv_2602_24268.PointingManifold

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Theorem 1: Invariance-Enforcing Thrust and Torque Controllers on $\mathcal{M}_1$

Formalization of the controller formulas and trajectory counterexample in Section III-C of the
paper:
- Closed-form expressions for the invariance-enforcing thrust $f$ (Equation (24)) and body
  torques $(0, \tau_2, \tau_3)$ derived in Theorem 1
  (`\label{eq:tau23-laws}`, Equation (23) and restated in Equation (30)), both for the
  paper's stated velocity constraints $\mathcal{D}^{\mathrm{paper}}$ and for the repaired
  configuration-tangent distribution $T\mathcal{M}_1$.
- Existence and uniqueness for $\mathcal{D}^{\mathrm{paper}}$: proof that the paper's feedback
  law is the unique input keeping $\mathcal{D}^{\mathrm{paper}}$ invariant along $\mathcal{M}$
  (`paperControlLaw_unique_invariant`).
- **Source Erratum 3 (trajectory counterexample)**: explicit closed-form solution of the
  closed-loop quadrotor ODE under the paper's un-repaired feedback law starting in
  $\mathcal{M}_1(0)$ with $T\mathcal{M}_1$-compatible initial velocity that leaves $\mathcal{M}_1$
  at $t = 1$ (`not_pointingAltitudeSet_invariant_under_paperControlLaw`).
- **Repaired Theorem 1 formulas**: exact closed-form thrust and torque feedback laws $f^*$,
  $\tau_2^*$, $\tau_3^*$ (with $\tau_1^* = 0$) (`repairedControlLaw`) together with body-velocity
  and constraint-covector time derivatives (`hasDerivAt_bodyVel_components`,
  `hasDerivAt_paperPointingCovectors`, `hasDerivAt_tangentPointingCovectors`). Uniqueness for
  $T\mathcal{M}_1$-invariance and control invariance of $\mathcal{M}_1$ are established in
  `Papers.arxiv_2602_24268.PointingInvariance`.

## Main declarations

- **Paper feedback laws (Theorem 1, Equations (23)–(24) & (30))**:
  `Papers.arxiv_2602_24268.pointingThrust`,
  `Papers.arxiv_2602_24268.paperTorque2`,
  `Papers.arxiv_2602_24268.paperTorque3`,
  `Papers.arxiv_2602_24268.paperControlLaw`,
  `Papers.arxiv_2602_24268.paperControlLaw_unique_invariant`.
- **Source Erratum 3 trajectory counterexample**:
  `Papers.arxiv_2602_24268.not_pointingAltitudeSet_invariant_under_paperControlLaw`.
- **Repaired Theorem 1 feedback laws & derivative identities**:
  `Papers.arxiv_2602_24268.repairedTorque2`,
  `Papers.arxiv_2602_24268.repairedTorque3`,
  `Papers.arxiv_2602_24268.repairedControlLaw`,
  `Papers.arxiv_2602_24268.hasDerivAt_bodyVel_components`,
  `Papers.arxiv_2602_24268.hasDerivAt_paperPointingCovectors`,
  `Papers.arxiv_2602_24268.hasDerivAt_tangentPointingCovectors`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Section III-C):
- Theorem 1 (lines 602–614, Equation (23)), Equation (24), Equations (25)–(29)
  (`\label{eq:diff-Omega23}`–`\label{eq:Omega23dot-required}`), and Equation (30) (lines 682–687):
  thrust feedback law $f = mg/(e_3^\top R e_3)$ and torque laws $\tau_2, \tau_3$ enforcing
  virtual-constraint invariance of $\mathcal{M}_1$.

## Formalization Notes

- **Source Erratum 3** (Section III-C, Theorem 1 `\label{eq:tau23-laws}`, Equations (23)–(30)):
  because Section III-A reversed the signs in $\Omega_3 = v_2/\rho$ and $\Omega_2 = -v_3/\rho$,
  the resulting Theorem 1 formulas force invariance of $\mathcal{D}^{\mathrm{paper}}$ rather than
  $T\mathcal{M}_1$, omit the radial-velocity coupling terms $2 v_1 \Omega_{2,3}/\rho$ and reverse
  signs in Equations (23) and (29)–(30) (the radial-velocity terms cancel only under the
  reversed signs), and fail to keep $\mathcal{M}_1$ invariant
  (`not_pointingAltitudeSet_invariant_under_paperControlLaw`). Note additionally two typo
  artifacts in the proof text: line 643 writes $\dot b_i = (R\Omega) \times b_1$ (missing
  subscript $i$), and line 659 writes $v_2 = \rho\Omega_3, v_3 = -\rho\Omega_2$ into Equations
  (27)–(28) (`\label{eq:vdot2-simpl}`–`\label{eq:vdot3-simpl}`), which corresponds to
  $\mathcal{D}^{\mathrm{paper}}$ rather than $T\mathcal{M}_1$. Including the radial-velocity
  coupling terms $2 v_1 \Omega_{2,3}/\rho$ and correcting the signs yields `repairedControlLaw`,
  which uniquely makes $T\mathcal{M}_1$ and $\mathcal{M}_1$ invariant (proved in
  `Papers.arxiv_2602_24268.PointingInvariance`).
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Body-coordinate velocity derivatives and controller formulas -/

section ControllerFormulas

/-- Thrust feedback law $f = \frac{m g}{e_3^\top R e_3}$ from Theorem 1 and Equation (24)
keeping vertical acceleration zero. -/
noncomputable def pointingThrust (m g : ℝ) (R : SO3) : ℝ :=
  (m * g) / (stdBasis 2 ⬝ᵥ bodyAxis R 2)

/-- Definitional unfolding of `pointingThrust`. -/
theorem pointingThrust_def (m g : ℝ) (R : SO3) :
    pointingThrust m g R = (m * g) / (stdBasis 2 ⬝ᵥ bodyAxis R 2) := rfl

/-- Paper's printed $\tau_2$ feedback law from Theorem 1, Equation (23),
and Equation (30):
$$\tau_2^{\mathrm{paper}} = J_2 \Bigl(\Omega_1\Omega_3 + \frac{1}{\rho}\Bigl(-\frac{f}{m} +
g s_3\Bigr)\Bigr) + (J_1 - J_3)\Omega_1\Omega_3.$$ -/
noncomputable def paperTorque2 (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω : Fin 3 → ℝ) : ℝ :=
  let s3 := stdBasis 2 ⬝ᵥ bodyAxis R 2
  let f := pointingThrust m g R
  J 1 * (Ω 0 * Ω 2 + (radialDist p)⁻¹ * (-(f / m) + g * s3)) + (J 0 - J 2) * (Ω 0 * Ω 2)

/-- Definitional unfolding of `paperTorque2`. -/
theorem paperTorque2_def (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω : Fin 3 → ℝ) :
    paperTorque2 m g J R p Ω =
      J 1 * (Ω 0 * Ω 2 + (radialDist p)⁻¹ *
        (-(pointingThrust m g R / m) + g * (stdBasis 2 ⬝ᵥ bodyAxis R 2))) +
        (J 0 - J 2) * (Ω 0 * Ω 2) := rfl

/-- Paper's printed $\tau_3$ feedback law from Theorem 1, Equation (23),
and Equation (30):
$$\tau_3^{\mathrm{paper}} = J_3 \Bigl(-\Omega_1\Omega_2 - \frac{g s_2}{\rho}\Bigr) +
(J_2 - J_1)\Omega_1\Omega_2.$$ -/
noncomputable def paperTorque3 (g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω : Fin 3 → ℝ) : ℝ :=
  let s2 := stdBasis 2 ⬝ᵥ bodyAxis R 1
  J 2 * (-(Ω 0 * Ω 1) - (g / radialDist p) * s2) + (J 1 - J 0) * (Ω 0 * Ω 1)

/-- Definitional unfolding of `paperTorque3`. -/
theorem paperTorque3_def (g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω : Fin 3 → ℝ) :
    paperTorque3 g J R p Ω =
      J 2 * (-(Ω 0 * Ω 1) - (g / radialDist p) * (stdBasis 2 ⬝ᵥ bodyAxis R 1)) +
        (J 1 - J 0) * (Ω 0 * Ω 1) := rfl

/-- Bundled reduced control vector $(f, \tau_2^{\mathrm{paper}}, \tau_3^{\mathrm{paper}}) \in
\mathbb{R}^3$ for the paper's Theorem 1 controller (Equations (23)–(24) and (30)). -/
noncomputable def paperControlLaw (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![pointingThrust m g R, paperTorque2 m g J R p Ω, paperTorque3 g J R p Ω]

/-- Definitional unfolding of `paperControlLaw`. -/
theorem paperControlLaw_def (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω : Fin 3 → ℝ) :
    paperControlLaw m g J R p Ω =
      ![pointingThrust m g R, paperTorque2 m g J R p Ω, paperTorque3 g J R p Ω] := rfl

/-- Repaired $\tau_2^*$ feedback law (correcting Theorem 1, Equations (23), (30), and (31) per
Source Erratum 3) enforcing genuine invariance of $T\mathcal{M}_1$ and $\mathcal{M}_1$:
$$\tau_2^* = J_2 \Bigl(\Omega_1\Omega_3 + \frac{2 v_1 \Omega_2}{\rho} + \frac{1}{\rho}\Bigl(
\frac{f}{m} - g s_3\Bigr)\Bigr) + (J_1 - J_3)\Omega_1\Omega_3.$$ -/
noncomputable def repairedTorque2 (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) : ℝ :=
  let s3 := stdBasis 2 ⬝ᵥ bodyAxis R 2
  let v1 := bodyAxis R 0 ⬝ᵥ v
  let f := pointingThrust m g R
  J 1 * (Ω 0 * Ω 2 + (2 * v1 * Ω 1) / radialDist p + (radialDist p)⁻¹ * (f / m - g * s3)) +
    (J 0 - J 2) * (Ω 0 * Ω 2)

/-- Definitional unfolding of `repairedTorque2`. -/
theorem repairedTorque2_def (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) :
    repairedTorque2 m g J R p Ω v =
      J 1 * (Ω 0 * Ω 2 + (2 * (bodyAxis R 0 ⬝ᵥ v) * Ω 1) / radialDist p +
        (radialDist p)⁻¹ * (pointingThrust m g R / m - g * (stdBasis 2 ⬝ᵥ bodyAxis R 2))) +
        (J 0 - J 2) * (Ω 0 * Ω 2) := rfl

/-- Repaired $\tau_3^*$ feedback law (correcting Theorem 1, Equations (24), (30), and (31) per
Source Erratum 3) enforcing genuine invariance of $T\mathcal{M}_1$ and $\mathcal{M}_1$:
$$\tau_3^* = J_3 \Bigl(-\Omega_1\Omega_2 + \frac{2 v_1 \Omega_3}{\rho} + \frac{g s_2}{\rho}\Bigr)
+ (J_2 - J_1)\Omega_1\Omega_2.$$ -/
noncomputable def repairedTorque3 (g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) : ℝ :=
  let s2 := stdBasis 2 ⬝ᵥ bodyAxis R 1
  let v1 := bodyAxis R 0 ⬝ᵥ v
  J 2 * (-(Ω 0 * Ω 1) + (2 * v1 * Ω 2) / radialDist p + (g / radialDist p) * s2) +
    (J 1 - J 0) * (Ω 0 * Ω 1)

/-- Definitional unfolding of `repairedTorque3`. -/
theorem repairedTorque3_def (g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) :
    repairedTorque3 g J R p Ω v =
      J 2 * (-(Ω 0 * Ω 1) + (2 * (bodyAxis R 0 ⬝ᵥ v) * Ω 2) / radialDist p +
        (g / radialDist p) * (stdBasis 2 ⬝ᵥ bodyAxis R 1)) +
        (J 1 - J 0) * (Ω 0 * Ω 1) := rfl

/-- Bundled reduced control vector $(f^*, \tau_2^*, \tau_3^*) \in \mathbb{R}^3$ for the repaired
Theorem 1 controller. -/
noncomputable def repairedControlLaw (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![pointingThrust m g R, repairedTorque2 m g J R p Ω v, repairedTorque3 g J R p Ω v]

/-- Definitional unfolding of `repairedControlLaw`. -/
theorem repairedControlLaw_def (m g : ℝ) (J : Fin 3 → ℝ) (R : SO3) (p Ω v : Fin 3 → ℝ) :
    repairedControlLaw m g J R p Ω v =
      ![pointingThrust m g R, repairedTorque2 m g J R p Ω v, repairedTorque3 g J R p Ω v] := rfl

/-- Time derivatives of the body-frame velocity components $v_i(t) = b_i(t) \cdot v(t)$ ($i = 1,
2$ in 0-based indexing; cf. Equations (28)–(29), `\label{eq:vdot2-simpl}`–`\label{eq:vdot3-simpl}`)
along any quadrotor solution on $S$ with $m \neq 0$:
$$\dot v_2 = \Omega_1 v_3 - \Omega_3 v_1 - g s_2, \qquad
\dot v_3 = \Omega_2 v_1 - \Omega_1 v_2 + \frac{f}{m} - g s_3.$$ -/
theorem hasDerivAt_bodyVel_components {S : Set ℝ} {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {τ : ℝ → Fin 3 → ℝ}
    (hsol : IsQuadrotorSolutionOn S m g J R p Ω v f τ) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ bodyAxis (R s) 1 ⬝ᵥ v s)
        (Ω t 0 * (bodyAxis (R t) 2 ⬝ᵥ v t) - Ω t 2 * (bodyAxis (R t) 0 ⬝ᵥ v t) -
          g * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 1)) t ∧
      HasDerivAt (fun s ↦ bodyAxis (R s) 2 ⬝ᵥ v s)
        (Ω t 1 * (bodyAxis (R t) 0 ⬝ᵥ v t) - Ω t 0 * (bodyAxis (R t) 1 ⬝ᵥ v t) +
          f t / m - g * (stdBasis 2 ⬝ᵥ bodyAxis (R t) 2)) t := by
  have hb1 := (hasDerivAt_bodyAxis hsol.1 ht 1).2
  have hb2 := (hasDerivAt_bodyAxis hsol.1 ht 2).2
  have hv := hasDerivAt_vel_of_isQuadrotorSolutionOn hm hsol ht
  refine ⟨(Dynamics.hasDerivAt_dotProduct hb1 hv).congr_deriv ?_,
    (Dynamics.hasDerivAt_dotProduct hb2 hv).congr_deriv ?_⟩
  · rw [mulVec_cross_bodyAxis_one_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, bodyAxis_dotProduct_bodyAxis, ite_eq_right (by decide), mul_zero,
      zero_sub, dotProduct_comm (bodyAxis (R t) 1) (stdBasis 2)]
    ring
  · rw [mulVec_cross_bodyAxis_two_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, bodyAxis_dotProduct_bodyAxis,
      dotProduct_comm (bodyAxis (R t) 2) (stdBasis 2)]
    simp
    ring

/-- Time derivatives of the paper's constraint covectors `paperPointingCovectors` along a
left-trivialized curve in $\mathcal{M}_0$. -/
theorem hasDerivAt_paperPointingCovectors {S : Set ℝ} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S) (hp : p t ≠ 0) :
    HasDerivAt (fun s ↦ paperPointingCovectors 0 (R s, p s)) 0 t ∧
      HasDerivAt (fun s ↦ paperPointingCovectors 1 (R s, p s))
        (0, -((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 1)) +
          ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 1) t ∧
      HasDerivAt (fun s ↦ paperPointingCovectors 2 (R s, p s))
        (0, (radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 2) -
          ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 2) t := by
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp |>.ne'
  have hinv : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹)
      (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t :=
    (hasDerivAt_radialDist (hc t ht).1 hp).inv hρ_ne
  have hb1 := (hasDerivAt_bodyAxis hc ht 1).2
  have hb2 := (hasDerivAt_bodyAxis hc ht 2).2
  refine ⟨hasDerivAt_const t _, ?_, ?_⟩
  · have hs : HasDerivAt (fun s ↦ -((radialDist (p s))⁻¹ • bodyAxis (R s) 1))
        (-((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 1) +
          (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 1)) t :=
      (hinv.smul hb1).neg
    refine (hasDerivAt_const t (stdBasis 2)).prodMk (hs.congr_deriv ?_)
    ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hs : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹ • bodyAxis (R s) 2)
        ((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 2) +
          (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 2) t :=
      hinv.smul hb2
    refine (hasDerivAt_const t (stdBasis 1)).prodMk (hs.congr_deriv ?_)
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Time derivatives of the tangent-space covectors `tangentPointingCovectors` along a
left-trivialized curve in $\mathcal{M}_0$. -/
theorem hasDerivAt_tangentPointingCovectors {S : Set ℝ} {R : ℝ → SO3} {p Ω v : ℝ → Fin 3 → ℝ}
    (hc : IsLeftTrivializedCurveOn S R p Ω v) {t : ℝ} (ht : t ∈ S) (hp : p t ≠ 0) :
    HasDerivAt (fun s ↦ tangentPointingCovectors 0 (R s, p s)) 0 t ∧
      HasDerivAt (fun s ↦ tangentPointingCovectors 1 (R s, p s))
        (0, (radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 1) -
          ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 1) t ∧
      HasDerivAt (fun s ↦ tangentPointingCovectors 2 (R s, p s))
        (0, -((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 2)) +
          ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 2) t := by
  have hρ_ne : radialDist (p t) ≠ 0 := (radialDist_pos_iff (p t)).mpr hp |>.ne'
  have hinv : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹)
      (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) t :=
    (hasDerivAt_radialDist (hc t ht).1 hp).inv hρ_ne
  have hb1 := (hasDerivAt_bodyAxis hc ht 1).2
  have hb2 := (hasDerivAt_bodyAxis hc ht 2).2
  refine ⟨hasDerivAt_const t _, ?_, ?_⟩
  · have hs : HasDerivAt (fun s ↦ (radialDist (p s))⁻¹ • bodyAxis (R s) 1)
        ((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 1) +
          (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 1) t :=
      hinv.smul hb1
    refine (hasDerivAt_const t (stdBasis 2)).prodMk (hs.congr_deriv ?_)
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hs : HasDerivAt (fun s ↦ -((radialDist (p s))⁻¹ • bodyAxis (R s) 2))
        (-((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 2) +
          (-(unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 2)) t :=
      (hinv.smul hb2).neg
    refine (hasDerivAt_const t (stdBasis 1)).prodMk (hs.congr_deriv ?_)
    ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

end ControllerFormulas

/-! ### 2. Uniqueness for $\mathcal{D}^{\mathrm{paper}}$ and Source Erratum 3 counterexample -/

section PaperTheorem1AndErratum

/-- **Theorem 1 (paper's $\mathcal{D}^{\mathrm{paper}}$-invariance characterization, Equations
(23)–(31))**: along a point $(R, p) \in \mathcal{M}$
($b_1 = -\hat p$, $p \neq 0$, $e_3^\top R e_3 \neq 0$) with velocity $(\Omega, v) \in
\mathcal{D}^{\mathrm{paper}}_{(R, p)}$, the reduced input $u \in \mathbb{R}^3$ renders the time
derivatives of all three paper residuals $\mu^a$ zero **if and only if**
$u = \mathrm{paperControlLaw}\,m\,g\,J\,R\,p\,\Omega$. -/
theorem paperControlLaw_unique_invariant {m g : ℝ} (hm : m ≠ 0) {J : Fin 3 → ℝ}
    (hJ1 : J 1 ≠ 0) (hJ2 : J 2 ≠ 0) {R : SO3} {p Ω v : Fin 3 → ℝ}
    (hM : (R, p) ∈ pointingSet)
    (hD : (Ω, v) ∈ constraintFiber paperPointingCovectors (R, p)) :
    let dC : Fin 3 → Se3Vec := ![0,
      (0, -((radialDist p)⁻¹ • ((R.1 *ᵥ Ω) ⨯₃ bodyAxis R 1)) +
        ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) • bodyAxis R 1),
      (0, (radialDist p)⁻¹ • ((R.1 *ᵥ Ω) ⨯₃ bodyAxis R 2) -
        ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) • bodyAxis R 2)]
    ∀ u : Fin 3 → ℝ,
      (∀ a : Fin 3, se3Dot (dC a) (Ω, v) +
        se3Dot (paperPointingCovectors a (R, p)) (quadDrift g J (Ω, v)) +
        (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) a = 0) ↔
      u = paperControlLaw m g J R p Ω := by
  intro dC u
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis R 2 ≠ 0 := hM.1.1
  have hρ_ne : radialDist p ≠ 0 := (radialDist_pos_iff p).mpr hM.1.2 |>.ne'
  have hμ1 : Ω 2 = (radialDist p)⁻¹ * (bodyAxis R 1 ⬝ᵥ v) := by
    have h := mem_constraintFiber_iff.mp hD 1
    simp only [constraintForm_paperPointingCovectors_one] at h; linarith
  have hμ2 : Ω 1 = -((radialDist p)⁻¹ * (bodyAxis R 2 ⬝ᵥ v)) := by
    have h := mem_constraintFiber_iff.mp hD 2
    simp only [constraintForm_paperPointingCovectors_two] at h; linarith
  have hpv : unitRadial p ⬝ᵥ v = -(bodyAxis R 0 ⬝ᵥ v) := by
    have hb0 : unitRadial p = -bodyAxis R 0 := by rw [hM.2, neg_neg]
    rw [hb0, neg_dotProduct]
  have hcd0 : controlDirection m J pointingTorqueIdx R 0 = (0, m⁻¹ • bodyAxis R 2) := rfl
  have hcd1 : controlDirection m J pointingTorqueIdx R 1 = torqueDir J 1 := rfl
  have hcd2 : controlDirection m J pointingTorqueIdx R 2 = torqueDir J 2 := rfl
  have hc0 : (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 0 =
      u 0 * (stdBasis 2 ⬝ᵥ bodyAxis R 2) / m := by
    rw [paperPointingCovectors_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcd0, hcd1, hcd2, torqueDir_def,
      se3Dot_def, smul_eq_mul, div_eq_mul_inv]
    ring
  have hc1 : (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 1 =
      u 2 / J 2 := by
    have horth : bodyAxis R 1 ⬝ᵥ bodyAxis R 2 = 0 := by simp [bodyAxis_dotProduct_bodyAxis]
    simp [dotProduct, Fin.sum_univ_three] at horth
    rw [paperPointingCovectors_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcd0, hcd1, hcd2, torqueDir_def,
      se3Dot_def, stdBasis_apply, div_eq_mul_inv]
    linear_combination -((radialDist p)⁻¹ * m⁻¹ * u 0) * horth
  have hc2 : (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 2 =
      u 1 / J 1 + (radialDist p)⁻¹ * (u 0 / m) := by
    have hnorm : bodyAxis R 2 ⬝ᵥ bodyAxis R 2 = 1 := by simp [bodyAxis_dotProduct_bodyAxis]
    simp [dotProduct, Fin.sum_univ_three] at hnorm
    rw [paperPointingCovectors_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hcd0, hcd1, hcd2, torqueDir_def,
      se3Dot_def, stdBasis_apply, div_eq_mul_inv]
    linear_combination ((radialDist p)⁻¹ * m⁻¹ * u 0) * hnorm
  have ha0 : se3Dot (dC 0) (Ω, v) +
      se3Dot (paperPointingCovectors 0 (R, p)) (quadDrift g J (Ω, v)) +
      (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 0 =
      u 0 * (stdBasis 2 ⬝ᵥ bodyAxis R 2) / m - g := by
    rw [hc0, paperPointingCovectors_def]
    simp [dC, se3Dot_def, quadDrift_def]
    ring
  have ha1 : se3Dot (dC 1) (Ω, v) +
      se3Dot (paperPointingCovectors 1 (R, p)) (quadDrift g J (Ω, v)) +
      (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 1 =
      (u 2 - (J 1 - J 0) * (Ω 0 * Ω 1)) / J 2 +
        Ω 0 * Ω 1 + (g / radialDist p) * (stdBasis 2 ⬝ᵥ bodyAxis R 1) := by
    have hdC1 : se3Dot (dC 1) (Ω, v) =
        -(radialDist p)⁻¹ * (Ω 0 * (bodyAxis R 2 ⬝ᵥ v) - Ω 2 * (bodyAxis R 0 ⬝ᵥ v)) +
          ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) * (bodyAxis R 1 ⬝ᵥ v) := by
      simp [dC, se3Dot_def, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
        mulVec_cross_bodyAxis_one_dotProduct]
    have hq1 : se3Dot (paperPointingCovectors 1 (R, p)) (quadDrift g J (Ω, v)) =
        -((Ω 0 * (J 1 * Ω 1) - Ω 1 * (J 0 * Ω 0)) / J 2) +
          (radialDist p)⁻¹ * (g * (stdBasis 2 ⬝ᵥ bodyAxis R 1)) := by
      have hbody1 : bodyAxis R 1 ⬝ᵥ stdBasis 2 = stdBasis 2 ⬝ᵥ bodyAxis R 1 := dotProduct_comm _ _
      rw [paperPointingCovectors_def]
      simp [quadDrift_def, se3Dot_def, stdBasis_dotProduct_vec,
        cross_apply, Matrix.mulVec_diagonal, dotProduct_smul, smul_eq_mul, hbody1, div_eq_mul_inv]
      ring
    rw [hdC1, hq1, hc1, hpv, hμ1, hμ2]
    field_simp [hm, hJ1, hJ2, hρ_ne]
    ring
  have ha2 : se3Dot (dC 2) (Ω, v) +
      se3Dot (paperPointingCovectors 2 (R, p)) (quadDrift g J (Ω, v)) +
      (couplingMatrix paperPointingCovectors m J pointingTorqueIdx (R, p) *ᵥ u) 2 =
      (u 1 - (J 0 - J 2) * (Ω 0 * Ω 2)) / J 1 -
        Ω 0 * Ω 2 + (radialDist p)⁻¹ * (u 0 / m - g * (stdBasis 2 ⬝ᵥ bodyAxis R 2)) := by
    have hdC2 : se3Dot (dC 2) (Ω, v) =
        (radialDist p)⁻¹ * (Ω 1 * (bodyAxis R 0 ⬝ᵥ v) - Ω 0 * (bodyAxis R 1 ⬝ᵥ v)) -
          ((unitRadial p ⬝ᵥ v) / radialDist p ^ 2) * (bodyAxis R 2 ⬝ᵥ v) := by
      simp [dC, se3Dot_def, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        mulVec_cross_bodyAxis_two_dotProduct]
    have hq2 : se3Dot (paperPointingCovectors 2 (R, p)) (quadDrift g J (Ω, v)) =
        -((Ω 2 * (J 0 * Ω 0) - Ω 0 * (J 2 * Ω 2)) / J 1) -
          (radialDist p)⁻¹ * (g * (stdBasis 2 ⬝ᵥ bodyAxis R 2)) := by
      have hbody2 : bodyAxis R 2 ⬝ᵥ stdBasis 2 = stdBasis 2 ⬝ᵥ bodyAxis R 2 := dotProduct_comm _ _
      rw [paperPointingCovectors_def]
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
    have h1 : u 1 = paperTorque2 m g J R p Ω := by
      have hh := hu 2; rw [ha2, h0] at hh
      simp only [paperTorque2, pointingThrust_def] at hh ⊢
      field_simp [hm, hJ1, hs3, hρ_ne] at hh ⊢; linarith
    have h2 : u 2 = paperTorque3 g J R p Ω := by
      have hh := hu 1; rw [ha1] at hh
      simp only [paperTorque3] at hh ⊢
      field_simp [hJ2, hρ_ne] at hh ⊢; linarith
    ext l; fin_cases l
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl a; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [ha0]; simp only [paperControlLaw, Matrix.cons_val_zero, pointingThrust_def]
      field_simp [hm, hs3]; ring
    · rw [ha1]; simp only [paperControlLaw, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        paperTorque3]
      field_simp [hJ2, hρ_ne]; ring
    · rw [ha2]; simp only [paperControlLaw, Matrix.cons_val_one, Matrix.cons_val_zero,
        paperTorque2, pointingThrust_def]
      field_simp [hm, hJ1, hs3, hρ_ne]; ring

private noncomputable def counterexampleRotMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.cos t, -Real.sin t, 0;
     Real.sin t, -Real.cos t, 0;
     0, 0, 1]

private lemma counterexampleRotMat_mem_SO3 (t : ℝ) :
    counterexampleRotMat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleRotMat, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq t
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq t
  · rw [Matrix.det_fin_three]
    simp [counterexampleRotMat]
    linear_combination Real.cos_sq_add_sin_sq t

private lemma hasDerivAt_counterexampleRotMat (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ counterexampleRotMat s i j)
      ((counterexampleRotMat t * TauCeti.crossProductMatrix ℝ ![0, 0, -1]) i j) t := by
  have hncos : HasDerivAt (fun s ↦ -Real.cos s) (Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).neg using 1
    ring
  have hnsin : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t := by
    convert (Real.hasDerivAt_sin t).neg using 1
  fin_cases i <;> fin_cases j
  · exact hncos.congr_deriv (by
      simp [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact hnsin.congr_deriv (by
      simp [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three])
  · simpa [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · exact (Real.hasDerivAt_sin t).congr_deriv (by
      simp [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact hncos.congr_deriv (by
      simp [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three])
  · simpa [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · simpa [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · simpa [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · simpa [counterexampleRotMat, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three] using hasDerivAt_const t (1 : ℝ)

/-- **Source Erratum 3 (explicit closed-loop counterexample to Theorem 1 as printed)**:
with Section IV's physical parameters $(m, g, J_1, J_2, J_3) = (1, 9.8, 2, 2, 6)$, the analytic
trajectory $R(t) = \mathrm{diag}(-1, -1, 1) R_z(-t)$, $p(t) = (1 - t, -t, 0)$,
$\Omega(t) = (0, 0, -1)$, $v(t) = (-1, -1, 0)$ is a global solution of the quadrotor dynamics
driven by the exact paper control law `paperControlLaw` (with $\tau_1 = 0$) whose initial state
lies in $\mathcal{M}_1(0)$ with $T\mathcal{M}_1$-compatible velocity $(\Omega(0), v(0)) \in
T_{(R(0), p(0))}\mathcal{M}_1(0)$, yet $(R(1), p(1)) \notin \mathcal{M}_1(0)$. -/
theorem not_pointingAltitudeSet_invariant_under_paperControlLaw :
    ∃ (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      let m : ℝ := 1
      let g : ℝ := 9.8
      let J : Fin 3 → ℝ := ![2, 2, 6]
      let u : ℝ → Fin 3 → ℝ := fun t ↦ paperControlLaw m g J (R t) (p t) (Ω t)
      IsQuadrotorSolution m g J R p Ω v (fun t ↦ u t 0)
          (fun t ↦ embeddedTorque pointingTorqueIdx (u t)) ∧
        (R 0, p 0) ∈ pointingAltitudeSet 0 ∧
        (Ω 0, v 0) ∈ constraintFiber tangentPointingCovectors (R 0, p 0) ∧
        (R 1, p 1) ∉ pointingAltitudeSet 0 := by
  let R : ℝ → SO3 := fun t ↦ ⟨counterexampleRotMat t, counterexampleRotMat_mem_SO3 t⟩
  let p : ℝ → Fin 3 → ℝ := fun t ↦ ![1 - t, -t, 0]
  let v : ℝ → Fin 3 → ℝ := fun _ ↦ ![-1, -1, 0]
  let Ω : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, -1]
  let m : ℝ := 1
  let g : ℝ := 9.8
  let J : Fin 3 → ℝ := ![2, 2, 6]
  let u : ℝ → Fin 3 → ℝ := fun t ↦ paperControlLaw m g J (R t) (p t) (Ω t)
  have hb1 : ∀ t : ℝ, bodyAxis (R t) 1 = ![-Real.sin t, -Real.cos t, 0] := fun t ↦ by
    ext i; fin_cases i <;> simp [R, counterexampleRotMat]
  have hb2 : ∀ t : ℝ, bodyAxis (R t) 2 = stdBasis 2 := fun t ↦ by
    ext i; fin_cases i <;> simp [R, counterexampleRotMat]
  have hs2 : ∀ t : ℝ, stdBasis 2 ⬝ᵥ bodyAxis (R t) 1 = 0 := fun t ↦ by
    rw [hb1 t]; simp [dotProduct]
  have hs3 : ∀ t : ℝ, stdBasis 2 ⬝ᵥ bodyAxis (R t) 2 = 1 := fun t ↦ by
    rw [hb2 t]; simp
  have hu_eq : ∀ t : ℝ, u t = ![9.8, 0, 0] := fun t ↦ by
    have hs2t : (R t).1 2 1 = 0 := by simpa [stdBasis_dotProduct_vec, stdBasis_apply] using hs2 t
    have hs3t : (R t).1 2 2 = 1 := by simpa [stdBasis_dotProduct_vec, stdBasis_apply] using hs3 t
    ext l; fin_cases l
    · simp [u, paperControlLaw, pointingThrust_def, hs3t, m, g]
    · simp [u, paperControlLaw, paperTorque2, pointingThrust_def, hs3t, Ω, m, g, J]
    · simp [u, paperControlLaw, paperTorque3, hs2t, Ω, g, J]
  have hτ_eq : ∀ t : ℝ, embeddedTorque pointingTorqueIdx (u t) = 0 := fun t ↦ by
    ext i; rw [hu_eq t, embeddedTorque_def, pointingTorqueIdx_def]
    fin_cases i <;> simp [Fin.sum_univ_two]
  refine ⟨R, p, Ω, v, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t _ ↦ ⟨?_, fun i j ↦ hasDerivAt_counterexampleRotMat t i j⟩,
      fun t _ ↦ ⟨?_, ?_⟩⟩
    · have hp0_d : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hp1_d : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := by
        convert (hasDerivAt_id' t).neg using 1
      have hp_eq : p = fun s : ℝ ↦ (1 - s) • stdBasis 0 + (-s) • stdBasis 1 := by
        ext s i; fin_cases i <;> simp [p]
      have hv_eq : v t = (-1 : ℝ) • stdBasis 0 + (-1 : ℝ) • stdBasis 1 := by
        ext i; fin_cases i <;> simp [v]
      rw [hp_eq, hv_eq]
      exact (hp0_d.smul_const (stdBasis 0)).add (hp1_d.smul_const (stdBasis 1))
    · have hf0 : paperControlLaw 1 9.8 ![2, 2, 6] (R t) (p t) (Ω t) 0 = 9.8 := by
        simpa [u, m, g, J] using congrFun (hu_eq t) 0
      simp only [hf0, hb2 t, one_smul, one_mul, sub_self]
      exact hasDerivAt_const t (![-1, -1, 0] : Fin 3 → ℝ)
    · have hτ0 : embeddedTorque pointingTorqueIdx
          (paperControlLaw 1 9.8 ![2, 2, 6] (R t) (p t) (Ω t)) = 0 := by
        simpa [u, m, g, J] using hτ_eq t
      dsimp only; rw [hτ0]
      have hzero : (0 : Fin 3 → ℝ) - Ω t ⨯₃ (Matrix.diagonal J *ᵥ Ω t) = 0 := by
        ext i; fin_cases i <;>
          simp [Ω, J, cross_apply, Matrix.mulVec_diagonal]
      rw [hzero]
      exact hasDerivAt_const t (Matrix.diagonal J *ᵥ Ω t)
  · have hp0 : p 0 = stdBasis 0 := by ext i; fin_cases i <;> simp [p]
    have hρ0 : radialDist (p 0) = 1 := by
      rw [hp0, radialDist_eq_sqrt_dotProduct, stdBasis_dotProduct]; simp
    have hu0 : unitRadial (p 0) = stdBasis 0 := by
      rw [unitRadial_def, hρ0, inv_one, one_smul, hp0]
    have hb0 : bodyAxis (R 0) 0 = -stdBasis 0 := by
      ext i; fin_cases i <;> simp [R, counterexampleRotMat]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hs3 0]; exact one_ne_zero
    · rw [hp0]; intro h; have := congrFun h 0; simp at this
    · rw [hb0, hu0]
    · rw [hp0, stdBasis_dotProduct]; simp
  · have hp0 : p 0 = stdBasis 0 := by ext i; fin_cases i <;> simp [p]
    have hρ0 : radialDist (p 0) = 1 := by
      rw [hp0, radialDist_eq_sqrt_dotProduct, stdBasis_dotProduct]; simp
    rw [mem_constraintFiber_iff]; intro a; fin_cases a
    · simp [constraintForm_tangentPointingCovectors_zero, v, dotProduct]
    · have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
      rw [h1, constraintForm_tangentPointingCovectors_one, hb1 0]
      simp [Ω, hρ0, v, dotProduct, Fin.sum_univ_three]
    · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2, constraintForm_tangentPointingCovectors_two, hb2 0]
      simp [Ω, hρ0, v, dotProduct]
  · intro hmem
    have hpt : bodyAxis (R 1) 0 = -unitRadial (p 1) := hmem.1.2
    have hc0 := congrFun hpt 0
    have hb0_1 : bodyAxis (R 1) 0 0 = -Real.cos 1 := by
      simp [R, counterexampleRotMat]
    have hp1 : p 1 = -stdBasis 1 := by ext i; fin_cases i <;> simp [p]
    have hρ1 : radialDist (p 1) = 1 := by
      rw [hp1, radialDist_eq_sqrt_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg,
        stdBasis_dotProduct]; simp
    have hu1 : (-unitRadial (p 1)) 0 = 0 := by
      simp [unitRadial_def, hp1]
    rw [hb0_1, hu1] at hc0
    have hcos_zero : Real.cos 1 = 0 := by linarith
    have hpyth := Real.cos_sq_add_sin_sq 1
    rw [hcos_zero] at hpyth
    have hsin_lt : Real.sin 1 < 1 := Real.sin_lt zero_lt_one
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    have hprod_neg : (Real.sin 1 - 1) * (Real.sin 1 + 1) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hsin_lt) (by linarith)
    have hprod_zero : (Real.sin 1 - 1) * (Real.sin 1 + 1) = 0 := by
      linear_combination hpyth
    linarith

end PaperTheorem1AndErratum

end Papers.arxiv_2602_24268
