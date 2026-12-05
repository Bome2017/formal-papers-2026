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

public import Papers.arxiv_2602_24268.ResidualStabilization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section IV Simulation Parameters, Task Errors, and Analytical Conical-Pendulum Orbit

Formalization of the Section IV numerical setup and configuration-level task error metrics from
`arXiv:2602.24268v1` (Section IV, lines 862–935), together with a closed-form global analytical
solution of the quadrotor equations of motion on the pointing--altitude submanifold
$\mathcal{M}_1(z_0)$ driven by the invariance-enforcing feedback law `repairedControlLaw`, and
concrete non-vacuity and singular-locus witnesses for Proposition 1, Proposition 2, and Remark 2.

## Main declarations

- **Section IV parameters and configuration errors**:
  `Papers.arxiv_2602_24268.simMass`,
  `Papers.arxiv_2602_24268.simGravity`,
  `Papers.arxiv_2602_24268.simInertia`,
  `Papers.arxiv_2602_24268.simAltitude`,
  `Papers.arxiv_2602_24268.simRadius`,
  `Papers.arxiv_2602_24268.pointingError`,
  `Papers.arxiv_2602_24268.altitudeError`,
  `Papers.arxiv_2602_24268.pointingError_eq_zero_and_altitudeError_eq_zero_iff`.
- **Closed-form circular conical-pendulum orbit on $\mathcal{M}_1(z_0)$**:
  `Papers.arxiv_2602_24268.circularOrbitRate`,
  `Papers.arxiv_2602_24268.circularOrbitR`,
  `Papers.arxiv_2602_24268.circularOrbitPos`,
  `Papers.arxiv_2602_24268.circularOrbitOmega`,
  `Papers.arxiv_2602_24268.circularOrbitVel`,
  `Papers.arxiv_2602_24268.circularOrbitControl`,
  `Papers.arxiv_2602_24268.circularOrbit_mem_pointingAltitudeSet`,
  `Papers.arxiv_2602_24268.circularOrbit_mem_tangentConstraintFiber`,
  `Papers.arxiv_2602_24268.circularOrbit_repairedControlLaw_eq`,
  `Papers.arxiv_2602_24268.circularOrbit_isQuadrotorSolution`,
  `Papers.arxiv_2602_24268.exists_nontrivial_invariant_pointingAltitude_solution`.
- **Proposition 1, singular-locus, Proposition 2, and Remark 2 witnesses**:
  `Papers.arxiv_2602_24268.proposition_1_pointing_witness`,
  `Papers.arxiv_2602_24268.singular_locus_witness`,
  `Papers.arxiv_2602_24268.exists_global_prop2_exponential_decay_witness`,
  `Papers.arxiv_2602_24268.exists_local_remark2_altitude_drift_witness`.

## Source correspondence

From `main_file__1_.tex` (`arXiv:2602.24268v1`, Section IV):
- Line 866: physical parameter values $(m, g, J_1, J_2, J_3) = (1, 9.8, 2, 2, 6)$ with diagonal
  inertia $J = \mathrm{diag}(J_1, J_2, J_3)$.
- Lines 868–870: configuration-level task errors $e_{\mathrm{pt}}(t) = \|b_1(t) + \hat{p}(t)\|$ and
  $e_z(t) = |e_3^\top p(t) - z_0|$.
- Line 876: reference circular trajectory on $z = z_0$ with $z_0 = 0.58$ and $R_{\mathrm{traj}} =
  0.9$.
-/

@[expose] public section

namespace Papers.arxiv_2602_24268

open Matrix
open scoped Matrix

/-! ### 1. Section IV parameters and configuration-level task errors -/

section SimulationSetup

/-- Quadrotor mass $m = 1$ used in Section IV simulations (`arXiv:2602.24268v1`, line 866). -/
def simMass : ℝ := 1

/-- Gravitational acceleration $g = 9.8$ used in Section IV simulations
(`arXiv:2602.24268v1`, line 866). -/
noncomputable def simGravity : ℝ := 9.8

/-- Diagonal inertia vector $(J_1, J_2, J_3) = (2, 2, 6)$ used in Section IV simulations
(`arXiv:2602.24268v1`, line 866). -/
def simInertia : Fin 3 → ℝ := ![2, 2, 6]

/-- Prescribed flight altitude $z_0 = 0.58$ used in Section IV (`arXiv:2602.24268v1`, line 876). -/
noncomputable def simAltitude : ℝ := 0.58

/-- Reference circular trajectory radius $R_{\mathrm{traj}} = 0.9$ used in Section IV
(`arXiv:2602.24268v1`, line 876). -/
noncomputable def simRadius : ℝ := 0.9

/-- Configuration-level body-axis pointing error $e_{\mathrm{pt}} = \|b_1 + \hat{p}\|$
(`arXiv:2602.24268v1`, Section IV, line 868). -/
noncomputable def pointingError (R : SO3) (p : Fin 3 → ℝ) : ℝ :=
  radialDist (bodyAxis R 0 + unitRadial p)

/-- Definitional unfolding of `pointingError`. -/
theorem pointingError_def (R : SO3) (p : Fin 3 → ℝ) :
    pointingError R p = radialDist (bodyAxis R 0 + unitRadial p) := rfl

/-- Configuration-level altitude error $e_z = |e_3^\top p - z_0|$
(`arXiv:2602.24268v1`, Section IV, line 870). -/
noncomputable def altitudeError (z₀ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  |stdBasis 2 ⬝ᵥ p - z₀|

/-- Definitional unfolding of `altitudeError`. -/
theorem altitudeError_def (z₀ : ℝ) (p : Fin 3 → ℝ) :
    altitudeError z₀ p = |stdBasis 2 ⬝ᵥ p - z₀| := rfl

/-- Nonnegativity of `pointingError`. -/
theorem pointingError_nonneg (R : SO3) (p : Fin 3 → ℝ) : 0 ≤ pointingError R p :=
  radialDist_nonneg _

/-- Nonnegativity of `altitudeError`. -/
theorem altitudeError_nonneg (z₀ : ℝ) (p : Fin 3 → ℝ) : 0 ≤ altitudeError z₀ p :=
  abs_nonneg _

/-- Exact characterization of $\mathcal{M}_1(z_0)$ in terms of `feasibleSet`, `pointingError`,
and `altitudeError`: $(R, p) \in \mathcal{M}_1(z_0)$ iff $(R, p) \in \mathcal{M}_0$,
$e_{\mathrm{pt}}(R, p) = 0$, and $e_z(z_0, p) = 0$. -/
theorem pointingError_eq_zero_and_altitudeError_eq_zero_iff (z₀ : ℝ) (g : SE3) :
    g ∈ pointingAltitudeSet z₀ ↔
      g ∈ feasibleSet ∧ pointingError g.1 g.2 = 0 ∧ altitudeError z₀ g.2 = 0 := by
  rw [mem_pointingAltitudeSet_iff, mem_pointingSet_iff, pointingError_def, altitudeError_def,
    radialDist_eq_zero_iff, add_eq_zero_iff_eq_neg, abs_eq_zero, sub_eq_zero]
  tauto

end SimulationSetup

/-! ### 2. Closed-form circular conical-pendulum orbit on $\mathcal{M}_1(z_0)$ -/

section CircularConicalOrbit

/-- Angular frequency $\omega = \sqrt{g z_0} / r$ of a steady circular conical-pendulum orbit
of radius $r > 0$ at altitude $z_0 > 0$ with inward body axis $b_1 = -\hat{p}$. -/
noncomputable def circularOrbitRate (g r z₀ : ℝ) : ℝ :=
  Real.sqrt (g * z₀) / r

/-- Squared angular frequency $\omega^2 = g z_0 / r^2$ for $g \ge 0$, $z_0 \ge 0$. -/
theorem circularOrbitRate_sq {g r z₀ : ℝ} (hg : 0 ≤ g) (hz : 0 ≤ z₀) :
    circularOrbitRate g r z₀ ^ 2 = g * z₀ / r ^ 2 := by
  rw [circularOrbitRate, div_pow, Real.sq_sqrt (mul_nonneg hg hz)]

/-- Attitude curve $R(t) \in \mathrm{SO}(3)$ along the steady circular orbit at radius $r > 0$ and
altitude $z_0$. -/
noncomputable def circularOrbitR {r : ℝ} (hr : 0 < r) (g z₀ t : ℝ) : SO3 :=
  (circularSE3 hr z₀ (circularOrbitRate g r z₀ * t)).1

/-- Inertial position curve $p(t) = (r\cos(\omega t),\, r\sin(\omega t),\, z_0)$ along the
steady circular orbit. -/
noncomputable def circularOrbitPos (g r z₀ t : ℝ) : Fin 3 → ℝ :=
  circularPos r z₀ (circularOrbitRate g r z₀ * t)

/-- Constant body-frame angular velocity $\Omega = \omega(-z_0/\rho,\, 0,\, r/\rho)$ along the
steady circular orbit, where $\rho = \sqrt{r^2 + z_0^2}$. -/
noncomputable def circularOrbitOmega (g r z₀ : ℝ) : Fin 3 → ℝ :=
  let ω := circularOrbitRate g r z₀
  let ρ := Real.sqrt (r ^ 2 + z₀ ^ 2)
  ![-ω * z₀ / ρ, 0, ω * r / ρ]

/-- Inertial linear velocity $v(t) = (-r\omega\sin(\omega t),\, r\omega\cos(\omega t),\, 0)$
along the steady circular orbit. -/
noncomputable def circularOrbitVel (g r z₀ t : ℝ) : Fin 3 → ℝ :=
  let ω := circularOrbitRate g r z₀
  ![-r * ω * Real.sin (ω * t), r * ω * Real.cos (ω * t), 0]

/-- Constant scalar thrust $f = m g \rho / r$ required to sustain the steady circular orbit. -/
noncomputable def circularOrbitThrust (m g r z₀ : ℝ) : ℝ :=
  m * g * Real.sqrt (r ^ 2 + z₀ ^ 2) / r

/-- Constant actuated feedback vector $(f, \tau_2, \tau_3)$ along the steady circular orbit
(with $\tau_3 = 0$). -/
noncomputable def circularOrbitControl (m g : ℝ) (J : Fin 3 → ℝ) (r z₀ : ℝ) : Fin 3 → ℝ :=
  let ω := circularOrbitRate g r z₀
  let ρ := Real.sqrt (r ^ 2 + z₀ ^ 2)
  ![circularOrbitThrust m g r z₀, (J 2 - J 0) * r * z₀ * ω ^ 2 / ρ ^ 2, 0]

/-- Along the circular orbit, $(R(t), p(t)) \in \mathcal{M}_1(z_0)$ for all $t \in \mathbb{R}$,
and both configuration errors $e_{\mathrm{pt}}(t)$ and $e_z(t)$ vanish identically. -/
theorem circularOrbit_mem_pointingAltitudeSet {r : ℝ} (hr : 0 < r) (g z₀ t : ℝ) :
    (circularOrbitR hr g z₀ t, circularOrbitPos g r z₀ t) ∈ pointingAltitudeSet z₀ ∧
      pointingError (circularOrbitR hr g z₀ t) (circularOrbitPos g r z₀ t) = 0 ∧
      altitudeError z₀ (circularOrbitPos g r z₀ t) = 0 := by
  have hmem := (circularSE3_mem_pointingAltitudeSet hr z₀ (circularOrbitRate g r z₀ * t)).1
  have hpair : (circularOrbitR hr g z₀ t, circularOrbitPos g r z₀ t) =
      circularSE3 hr z₀ (circularOrbitRate g r z₀ * t) := rfl
  rw [hpair]
  obtain ⟨_, hpt, halt⟩ := (pointingError_eq_zero_and_altitudeError_eq_zero_iff z₀ _).mp hmem
  exact ⟨hmem, hpt, halt⟩

/-- Body-frame velocity components along the circular orbit:
$b_1(t) \cdot v(t) = 0$, $b_2(t) \cdot v(t) = -r\omega$, and $b_3(t) \cdot v(t) = 0$. -/
theorem circularOrbit_bodyVel {r : ℝ} (hr : 0 < r) (g z₀ t : ℝ) :
    bodyAxis (circularOrbitR hr g z₀ t) 0 ⬝ᵥ circularOrbitVel g r z₀ t = 0 ∧
      bodyAxis (circularOrbitR hr g z₀ t) 1 ⬝ᵥ circularOrbitVel g r z₀ t =
        -r * circularOrbitRate g r z₀ ∧
      bodyAxis (circularOrbitR hr g z₀ t) 2 ⬝ᵥ circularOrbitVel g r z₀ t = 0 := by
  set θ := circularOrbitRate g r z₀ * t
  set ω := circularOrbitRate g r z₀
  have hb0 : bodyAxis (circularOrbitR hr g z₀ t) 0 = -unitRadial (circularPos r z₀ θ) := by
    rw [circularOrbitR, circularSE3_def, bodyAxis_def, mulVec_stdBasis]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero _ _
  have hb1 : bodyAxis (circularOrbitR hr g z₀ t) 1 = circularHorizontalAxis θ := by
    rw [circularOrbitR, circularSE3_def, bodyAxis_def, mulVec_stdBasis]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one _ _
  have hb2 : bodyAxis (circularOrbitR hr g z₀ t) 2 =
      (-unitRadial (circularPos r z₀ θ)) ⨯₃ circularHorizontalAxis θ := by
    rw [circularOrbitR, circularSE3_def, bodyAxis_def, mulVec_stdBasis]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hb0, circularPos_def]
    simp only [unitRadial_def, circularOrbitVel, dotProduct, Fin.sum_univ_three,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [hb1, circularHorizontalAxis_def]
    simp only [circularOrbitVel, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    calc Real.sin θ * (-r * ω * Real.sin θ) + (-Real.cos θ) * (r * ω * Real.cos θ) + 0 * 0
        = (-r * ω) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = -r * ω := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · rw [hb2, circularPos_def, circularHorizontalAxis_def]
    simp only [cross_apply, unitRadial_apply, circularOrbitVel, dotProduct, Fin.sum_univ_three,
      Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Along the circular orbit, the velocity vector $(\Omega(t), v(t))$ lies in the configuration-
tangent constraint fiber $\mathcal{D}_{\mathrm{tan}}(R(t), p(t))$ (and all tangent residuals
$\tilde\mu^a$ vanish) for every $t \in \mathbb{R}$. -/
theorem circularOrbit_mem_tangentConstraintFiber {r : ℝ} (hr : 0 < r) (g z₀ t : ℝ) :
    (circularOrbitOmega g r z₀, circularOrbitVel g r z₀ t) ∈
        constraintFiber tangentPointingCovectors
          (circularOrbitR hr g z₀ t, circularOrbitPos g r z₀ t) ∧
      ∀ a : Fin 3,
        tangentResidual a (circularOrbitR hr g z₀ t) (circularOrbitPos g r z₀ t)
          (circularOrbitOmega g r z₀) (circularOrbitVel g r z₀ t) = 0 := by
  have hv := circularOrbit_bodyVel hr g z₀ t
  have hρ : radialDist (circularOrbitPos g r z₀ t) = Real.sqrt (r ^ 2 + z₀ ^ 2) :=
    radialDist_circularPos r z₀ _
  have hρ_ne : Real.sqrt (r ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hres : ∀ a : Fin 3,
      tangentResidual a (circularOrbitR hr g z₀ t) (circularOrbitPos g r z₀ t)
        (circularOrbitOmega g r z₀) (circularOrbitVel g r z₀ t) = 0 := by
    intro a; fin_cases a
    · simp [tangentResidual_zero, circularOrbitVel, stdBasis_def]
    · simp only [Fin.mk_one, tangentResidual_one, circularOrbitOmega, hv.2.1, hρ,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hρ_ne]; ring
    · simp [Fin.reduceFinMk, tangentResidual_two, circularOrbitOmega, hv.2.2]
  refine ⟨?_, hres⟩
  rw [mem_constraintFiber_iff]
  exact hres

/-- Along the circular orbit, `repairedControlLaw` evaluates identically to the constant
feed-forward control vector `circularOrbitControl m g J r z₀` at every $t \in \mathbb{R}$. -/
theorem circularOrbit_repairedControlLaw_eq {r : ℝ} (hr : 0 < r) {m g z₀ : ℝ}
    (hm : m ≠ 0) (hg : 0 ≤ g) (hz : 0 ≤ z₀) (J : Fin 3 → ℝ) (t : ℝ) :
    repairedControlLaw m g J (circularOrbitR hr g z₀ t) (circularOrbitPos g r z₀ t)
        (circularOrbitOmega g r z₀) (circularOrbitVel g r z₀ t) =
      circularOrbitControl m g J r z₀ := by
  set θ := circularOrbitRate g r z₀ * t
  set ω := circularOrbitRate g r z₀
  set ρ := Real.sqrt (r ^ 2 + z₀ ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = r ^ 2 + z₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hω_sq : ω ^ 2 = g * z₀ / r ^ 2 := circularOrbitRate_sq hg hz
  have hv := circularOrbit_bodyVel hr g z₀ t
  have hρ_eq : radialDist (circularOrbitPos g r z₀ t) = ρ := radialDist_circularPos r z₀ θ
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis (circularOrbitR hr g z₀ t) 2 = r / ρ :=
    (circularSE3_mem_pointingAltitudeSet hr z₀ θ).2
  have hs2 : stdBasis 2 ⬝ᵥ bodyAxis (circularOrbitR hr g z₀ t) 1 = 0 := by
    have hb1 : bodyAxis (circularOrbitR hr g z₀ t) 1 = circularHorizontalAxis θ := by
      rw [circularOrbitR, circularSE3_def, bodyAxis_def, mulVec_stdBasis]
      exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one _ _
    rw [hb1, circularHorizontalAxis_def]
    simp [stdBasis_def]
  have hf_eq : pointingThrust m g (circularOrbitR hr g z₀ t) = circularOrbitThrust m g r z₀ := by
    rw [pointingThrust_def, hs3, circularOrbitThrust]
    field_simp [hr.ne', hρ_ne]; rfl
  refine funext fun a ↦ ?_
  fin_cases a
  · rw [repairedControlLaw_def]
    simpa [Fin.zero_eta, circularOrbitControl] using hf_eq
  · rw [repairedControlLaw_def, repairedTorque2_def]
    simp only [Fin.mk_one, circularOrbitControl, hf_eq, circularOrbitThrust, circularOrbitOmega,
      hv.1, hs3, hρ_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hdiff : m * g * ρ / r / m - g * (r / ρ) = g * z₀ ^ 2 / (r * ρ) := by
      have hsub : ρ ^ 2 - r ^ 2 = z₀ ^ 2 := by linarith
      calc m * g * ρ / r / m - g * (r / ρ)
          = g * (ρ ^ 2 - r ^ 2) / (r * ρ) := by field_simp [hm, hr.ne', hρ_ne]
        _ = g * z₀ ^ 2 / (r * ρ) := by rw [hsub]
    rw [hdiff]
    change J 1 * (-ω * z₀ / ρ * (ω * r / ρ) + 2 * 0 * 0 / ρ + ρ⁻¹ * (g * z₀ ^ 2 / (r * ρ))) +
      (J 0 - J 2) * (-ω * z₀ / ρ * (ω * r / ρ)) = (J 2 - J 0) * r * z₀ * ω ^ 2 / ρ ^ 2
    calc J 1 * (-ω * z₀ / ρ * (ω * r / ρ) + 2 * 0 * 0 / ρ + ρ⁻¹ * (g * z₀ ^ 2 / (r * ρ))) +
          (J 0 - J 2) * (-ω * z₀ / ρ * (ω * r / ρ))
        = (J 2 - J 0) * r * z₀ * ω ^ 2 / ρ ^ 2 -
            J 1 * (r * z₀ * ω ^ 2 - g * z₀ ^ 2 / r) / ρ ^ 2 := by
          field_simp [hρ_ne]; ring
      _ = (J 2 - J 0) * r * z₀ * ω ^ 2 / ρ ^ 2 := by
          rw [hω_sq]
          have hcancel : r * z₀ * (g * z₀ / r ^ 2) - g * z₀ ^ 2 / r = 0 := by
            field_simp [hr.ne']; ring
          rw [hcancel]; ring
  · rw [repairedControlLaw_def, repairedTorque3_def]
    simp [Fin.reduceFinMk, circularOrbitControl, circularOrbitOmega, hv.1, hs2, hρ_eq]

/-- Helper derivative for linear combinations $a\cos(\omega s) + b\sin(\omega s) + c$. -/
private theorem hasDerivAt_lin_trig (a b c ω t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.cos (ω * s) + b * Real.sin (ω * s) + c)
      (-a * ω * Real.sin (ω * t) + b * ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  refine (((hcos.const_mul a).add (hsin.const_mul b)).add (hasDerivAt_const t c)).congr_deriv ?_
  ring

private theorem ofFrame_apply_zero (u v : Fin 3 → ℝ) (i : Fin 3) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v i 0 = u i :=
  congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero u v) i

private theorem ofFrame_apply_one (u v : Fin 3 → ℝ) (i : Fin 3) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v i 1 = v i :=
  congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one u v) i

private theorem ofFrame_apply_two (u v : Fin 3 → ℝ) (i : Fin 3) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v i 2 = (u ⨯₃ v) i :=
  congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two u v) i

private theorem circularOrbitR_apply {r : ℝ} (hr : 0 < r) (g z₀ s : ℝ) :
    (circularOrbitR hr g z₀ s).1 =
      !![-(r / Real.sqrt (r ^ 2 + z₀ ^ 2)) * Real.cos (circularOrbitRate g r z₀ * s),
          Real.sin (circularOrbitRate g r z₀ * s),
          -(z₀ / Real.sqrt (r ^ 2 + z₀ ^ 2)) * Real.cos (circularOrbitRate g r z₀ * s);
         -(r / Real.sqrt (r ^ 2 + z₀ ^ 2)) * Real.sin (circularOrbitRate g r z₀ * s),
          -Real.cos (circularOrbitRate g r z₀ * s),
          -(z₀ / Real.sqrt (r ^ 2 + z₀ ^ 2)) * Real.sin (circularOrbitRate g r z₀ * s);
         -(z₀ / Real.sqrt (r ^ 2 + z₀ ^ 2)), 0, r / Real.sqrt (r ^ 2 + z₀ ^ 2)] := by
  change circularAttitudeMat r z₀ (circularOrbitRate g r z₀ * s) = _
  rw [circularAttitudeMat_def]
  ext i j
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.of_apply, cross_apply, Pi.neg_apply, unitRadial_apply,
      radialDist_circularPos, circularHorizontalAxis_def, div_eq_mul_inv] <;>
    simp only [circularPos_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ring
  · ring
  · ring
  · ring
  · ring
  · calc _
        = r * (Real.sqrt (r ^ 2 + z₀ ^ 2))⁻¹ *
            (Real.cos (circularOrbitRate g r z₀ * s) ^ 2 +
              Real.sin (circularOrbitRate g r z₀ * s) ^ 2) := by ring
      _ = r * (Real.sqrt (r ^ 2 + z₀ ^ 2))⁻¹ := by
            rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem hasDerivAt_circularOrbitR {r : ℝ} (hr : 0 < r) (g z₀ t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 i j)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) i j) t := by
  set ω := circularOrbitRate g r z₀
  set ρ := Real.sqrt (r ^ 2 + z₀ ^ 2)
  have hρ_ne : ρ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hρ_sq : ρ ^ 2 = r ^ 2 + z₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
    ((Real.hasDerivAt_sin (ω * t)).comp t hlin).congr_deriv (by ring)
  have hentry : ∀ a b : Fin 3, (fun s ↦ (circularOrbitR hr g z₀ s).1 a b) = fun s ↦
      !![-(r / ρ) * Real.cos (ω * s), Real.sin (ω * s), -(z₀ / ρ) * Real.cos (ω * s);
         -(r / ρ) * Real.sin (ω * s), -Real.cos (ω * s), -(z₀ / ρ) * Real.sin (ω * s);
         -(z₀ / ρ), 0, r / ρ] a b := fun a b ↦ by ext s; rw [circularOrbitR_apply]
  have h00 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 0 0)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 0 0) t := by
    rw [hentry 0 0, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, circularOrbitOmega, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact (hcos.const_mul (-(r / ρ))).congr_deriv (by ring)
  have h01 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 0 1)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 0 1) t := by
    rw [hentry 0 1, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_apply,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, circularOrbitOmega,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine hsin.congr_deriv ?_
    calc ω * Real.cos (ω * t)
        = ω * Real.cos (ω * t) * ((r ^ 2 + z₀ ^ 2) / ρ ^ 2) := by
            rw [hρ_sq, div_self (by positivity), mul_one]
      _ = _ := by dsimp only [ω, ρ]; field_simp [hρ_ne]; ring
  have h02 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 0 2)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 0 2) t := by
    rw [hentry 0 2, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.mul_apply,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, circularOrbitOmega,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    exact (hcos.const_mul (-(z₀ / ρ))).congr_deriv (by ring)
  have h10 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 1 0)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 1 0) t := by
    rw [hentry 1 0, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mul_apply,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, circularOrbitOmega,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact (hsin.const_mul (-(r / ρ))).congr_deriv (by ring)
  have h11 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 1 1)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 1 1) t := by
    rw [hentry 1 1, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, circularOrbitOmega, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine hcos.neg.congr_deriv ?_
    calc -(-ω * Real.sin (ω * t))
        = ω * Real.sin (ω * t) * ((r ^ 2 + z₀ ^ 2) / ρ ^ 2) := by
            rw [hρ_sq, div_self (by positivity)]; ring
      _ = _ := by dsimp only [ω, ρ]; field_simp [hρ_ne]; ring
  have h12 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 1 2)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 1 2) t := by
    rw [hentry 1 2, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.mul_apply,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, circularOrbitOmega,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    exact (hsin.const_mul (-(z₀ / ρ))).congr_deriv (by ring)
  have h20 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 2 0)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 2 0) t := by
    rw [hentry 2 0, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.mul_apply,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, circularOrbitOmega,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    exact (hasDerivAt_const t (-(z₀ / ρ))).congr_deriv (by ring)
  have h21 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 2 1)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 2 1) t := by
    rw [hentry 2 1, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.mul_apply,
      Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, circularOrbitOmega,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  have h22 : HasDerivAt (fun s ↦ (circularOrbitR hr g z₀ s).1 2 2)
      (((circularOrbitR hr g z₀ t).1 *
        TauCeti.crossProductMatrix ℝ (circularOrbitOmega g r z₀)) 2 2) t := by
    rw [hentry 2 2, circularOrbitR_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, circularOrbitOmega, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    exact (hasDerivAt_const t (r / ρ)).congr_deriv (by ring)
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

/-- **Global closed-form solution on $\mathcal{M}_1(z_0)$**: for any $r > 0$, $z_0 \ge 0$,
$m \neq 0$, $g \ge 0$, and diagonal inertia $J = \mathrm{diag}(J_1, J_2, J_3)$, the circular
conical-pendulum trajectory `(circularOrbitR, circularOrbitPos, circularOrbitOmega,
circularOrbitVel)` is a global `IsQuadrotorSolution` on all of $\mathbb{R}$ driven by
`repairedControlLaw` (with $\tau_1 = 0$). -/
theorem circularOrbit_isQuadrotorSolution {r : ℝ} (hr : 0 < r) {m g z₀ : ℝ}
    (hm : m ≠ 0) (hg : 0 ≤ g) (hz : 0 ≤ z₀) (J : Fin 3 → ℝ) :
    IsQuadrotorSolution m g J
      (circularOrbitR hr g z₀) (circularOrbitPos g r z₀)
      (fun _ ↦ circularOrbitOmega g r z₀) (circularOrbitVel g r z₀)
      (fun t ↦ repairedControlLaw m g J
        (circularOrbitR hr g z₀ t) (circularOrbitPos g r z₀ t)
        (circularOrbitOmega g r z₀) (circularOrbitVel g r z₀ t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (repairedControlLaw m g J
          (circularOrbitR hr g z₀ t) (circularOrbitPos g r z₀ t)
          (circularOrbitOmega g r z₀) (circularOrbitVel g r z₀ t))) := by
  set ω := circularOrbitRate g r z₀
  set ρ := Real.sqrt (r ^ 2 + z₀ ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hω_sq : circularOrbitRate g r z₀ ^ 2 = g * z₀ / r ^ 2 := circularOrbitRate_sq hg hz
  refine ⟨?_, ?_⟩
  · intro t _
    refine ⟨?_, hasDerivAt_circularOrbitR hr g z₀ t⟩
    rw [hasDerivAt_pi]
    intro k; fin_cases k
    · simp only [circularOrbitPos, circularPos_def]
      simpa [Fin.zero_eta, circularOrbitVel] using hasDerivAt_lin_trig r 0 0 ω t
    · simp only [circularOrbitPos, circularPos_def]
      simpa [Fin.mk_one, circularOrbitVel] using hasDerivAt_lin_trig 0 r 0 ω t
    · simp only [circularOrbitPos, circularPos_def]
      simpa [Fin.reduceFinMk, circularOrbitVel] using hasDerivAt_const t z₀
  · intro t _
    have hctrl := circularOrbit_repairedControlLaw_eq hr hm hg hz J t
    refine ⟨?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have hfn : (fun s ↦ (m • circularOrbitVel g r z₀ s) 0) =
            fun s ↦ 0 * Real.cos (ω * s) + (-m * r * ω) * Real.sin (ω * s) + 0 := by
          ext s; simp [circularOrbitVel, ω]; ring
        rw [hfn, hctrl]
        refine (hasDerivAt_lin_trig 0 (-m * r * ω) 0 ω t).congr_deriv ?_
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          bodyAxis_apply, circularOrbitR_apply, circularOrbitControl, circularOrbitThrust,
          stdBasis_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.of_apply, show ((0 : Fin 3) = 2) = False from by decide, ↓reduceIte,
          mul_zero, sub_zero, zero_mul, neg_zero, zero_add]
        have hω2 : ω * ω = g * z₀ / r ^ 2 := by rw [← sq]; exact hω_sq
        rw [show (-m * r * ω) * ω * Real.cos (ω * t) =
            -(m * r * (ω * ω) * Real.cos (ω * t)) by ring, hω2, mul_comm ω t]
        field_simp [hr.ne', hρ_ne]
      · have hfn : (fun s ↦ (m • circularOrbitVel g r z₀ s) 1) =
            fun s ↦ (m * r * ω) * Real.cos (ω * s) + 0 * Real.sin (ω * s) + 0 := by
          ext s; simp [circularOrbitVel, ω]; ring
        rw [hfn, hctrl]
        refine (hasDerivAt_lin_trig (m * r * ω) 0 0 ω t).congr_deriv ?_
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          bodyAxis_apply, circularOrbitR_apply, circularOrbitControl, circularOrbitThrust,
          stdBasis_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
          show ((1 : Fin 3) = 2) = False from by decide, ↓reduceIte,
          mul_zero, sub_zero, zero_mul, add_zero]
        have hω2 : ω * ω = g * z₀ / r ^ 2 := by rw [← sq]; exact hω_sq
        rw [show -(m * r * ω) * ω * Real.sin (ω * t) =
            -(m * r * (ω * ω) * Real.sin (ω * t)) by ring, hω2, mul_comm ω t]
        field_simp [hr.ne', hρ_ne]
      · have hfn : (fun s ↦ (m • circularOrbitVel g r z₀ s) 2) = fun _ ↦ 0 := by
          ext s; simp [circularOrbitVel]
        rw [hfn, hctrl]
        refine (hasDerivAt_const t 0).congr_deriv ?_
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          bodyAxis_apply, circularOrbitR_apply, circularOrbitControl, circularOrbitThrust,
          stdBasis_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.of_apply, ↓reduceIte, mul_one]
        field_simp [hr.ne', hρ_ne]; ring
    · dsimp only
      rw [hctrl, embeddedTorque_def, pointingTorqueIdx_def]
      refine (hasDerivAt_const t (Matrix.diagonal J *ᵥ circularOrbitOmega g r z₀)).congr_deriv ?_
      ext k; fin_cases k <;>
        simp [Fin.sum_univ_two, circularOrbitControl, circularOrbitOmega, cross_apply,
          Matrix.mulVec_diagonal];
        ring

/-- **Joint intended-domain non-vacuity witness**: on the Section IV physical parameters
$(m, g, J_1, J_2, J_3) = (1, 9.8, 2, 2, 6)$, flight altitude $z_0 = 0.58$, and circle radius
$R_{\mathrm{traj}} = 0.9$, there exists a genuinely dynamic, non-constant global quadrotor
solution $(R, p, \Omega, v)$ driven by `repairedControlLaw` that satisfies every hypothesis of
`pointingAltitudeSet_invariant_under_repairedControlLaw` and `repairedControlLaw_unique_invariant`,
remains in $\mathcal{M}_1(z_0)$ with $e_{\mathrm{pt}}(t) = 0$ and $e_z(t) = 0$ for all
$t \in \mathbb{R}$, and has $\exists t_1 > 0,\; p(0) \neq p(t_1)$. -/
theorem exists_nontrivial_invariant_pointingAltitude_solution :
    ∃ (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      IsQuadrotorSolution simMass simGravity simInertia R p Ω v
        (fun t ↦ repairedControlLaw simMass simGravity simInertia (R t) (p t) (Ω t) (v t) 0)
        (fun t ↦ embeddedTorque pointingTorqueIdx
          (repairedControlLaw simMass simGravity simInertia (R t) (p t) (Ω t) (v t))) ∧
      (∀ t : ℝ,
        (R t, p t) ∈ pointingAltitudeSet simAltitude ∧
          (Ω t, v t) ∈ constraintFiber tangentPointingCovectors (R t, p t) ∧
          pointingError (R t) (p t) = 0 ∧
          altitudeError simAltitude (p t) = 0) ∧
      ∃ t₁ : ℝ, 0 < t₁ ∧ p 0 ≠ p t₁ := by
  have hr : (0 : ℝ) < simRadius := by norm_num [simRadius]
  have hm : simMass ≠ 0 := by norm_num [simMass]
  have hg : (0 : ℝ) ≤ simGravity := by norm_num [simGravity]
  have hz : (0 : ℝ) ≤ simAltitude := by norm_num [simAltitude]
  refine ⟨circularOrbitR hr simGravity simAltitude,
    circularOrbitPos simGravity simRadius simAltitude,
    fun _ ↦ circularOrbitOmega simGravity simRadius simAltitude,
    circularOrbitVel simGravity simRadius simAltitude,
    circularOrbit_isQuadrotorSolution hr hm hg hz simInertia, ?_, ?_⟩
  · intro t
    obtain ⟨hM, hpt, halt⟩ := circularOrbit_mem_pointingAltitudeSet hr simGravity simAltitude t
    obtain ⟨hT, _⟩ := circularOrbit_mem_tangentConstraintFiber hr simGravity simAltitude t
    exact ⟨hM, hT, hpt, halt⟩
  · set ω := circularOrbitRate simGravity simRadius simAltitude
    have hω_pos : 0 < ω := by
      unfold ω circularOrbitRate simGravity simRadius simAltitude
      positivity
    refine ⟨Real.pi / (2 * ω), by positivity, fun hp_eq ↦ ?_⟩
    have h0 : simRadius * Real.cos (ω * 0) =
        simRadius * Real.cos (ω * (Real.pi / (2 * ω))) := by
      have hc0 := congrFun hp_eq 0
      rw [circularOrbitPos, circularOrbitPos, circularPos_def, circularPos_def] at hc0
      simpa using hc0
    have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by
      field_simp [hω_pos.ne']
    rw [mul_zero, Real.cos_zero, mul_one, harg, Real.cos_pi_div_two, mul_zero] at h0
    norm_num [simRadius] at h0

end CircularConicalOrbit

/-! ### 3. Proposition 1, singular-locus, Proposition 2, and Remark 2 witnesses -/

section TheoreticalWitnesses

/-- **Proposition 1 witness on the circular conical-pendulum orbit**: with Section IV parameters
`(simMass, simGravity, simInertia, simAltitude, simRadius)` on `[0, 1]`, the coupling matrix for
`tangentPointingCovectors` and `pointingTorqueIdx` has strictly negative determinant, so
$T_g\mathcal{M}_1$ and $\mathcal{F}_g^{\{2, 3\}}$ are transversal, the invariance system admits
a unique control `uStar` at every $t \in [0, 1]$, and the velocity stays in $T_g\mathcal{M}_1$.
-/
theorem proposition_1_pointing_witness :
    let hr : (0 : ℝ) < simRadius := by norm_num [simRadius]
    let R := circularOrbitR hr simGravity simAltitude
    let p := circularOrbitPos simGravity simRadius simAltitude
    let Ω : ℝ → Fin 3 → ℝ := fun _ ↦ circularOrbitOmega simGravity simRadius simAltitude
    let v := circularOrbitVel simGravity simRadius simAltitude
    let dC : ℝ → Fin 3 → Se3Vec := fun t ↦ ![0,
      (0, (radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 1) -
        ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 1),
      (0, -((radialDist (p t))⁻¹ • (((R t).1 *ᵥ Ω t) ⨯₃ bodyAxis (R t) 2)) +
        ((unitRadial (p t) ⬝ᵥ v t) / radialDist (p t) ^ 2) • bodyAxis (R t) 2)]
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (couplingMatrix tangentPointingCovectors simMass simInertia pointingTorqueIdx
          (R t, p t)).det =
        -(simRadius / Real.sqrt (simRadius ^ 2 + simAltitude ^ 2)) /
          (simMass * simInertia 1 * simInertia 2) ∧
      (couplingMatrix tangentPointingCovectors simMass simInertia pointingTorqueIdx
          (R t, p t)).det ≠ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsCompl (constraintFiber tangentPointingCovectors (R t, p t))
          (effectiveControlSubspace simMass simInertia pointingTorqueIdx (R t)) ∧
        Function.Injective (controlInputMap simMass simInertia pointingTorqueIdx (R t))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃! uStar : Fin 3 → ℝ,
      ∀ a : Fin 3,
        se3Dot (dC t a) (Ω t, v t) +
          se3Dot (tangentPointingCovectors a (R t, p t))
            (quadDrift simGravity simInertia (Ω t, v t)) +
          (couplingMatrix tangentPointingCovectors simMass simInertia pointingTorqueIdx
            (R t, p t) *ᵥ uStar) a = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Ω t, v t) ∈ constraintFiber tangentPointingCovectors (R t, p t)) := by
  intro hr R p Ω v dC
  have hm : simMass ≠ 0 := by norm_num [simMass]
  have hJ : ∀ k : Fin 3, simInertia k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [simInertia]
  have hdet : ∀ t : ℝ, (couplingMatrix tangentPointingCovectors simMass simInertia
      pointingTorqueIdx (R t, p t)).det = -(simRadius / Real.sqrt (simRadius ^ 2 +
        simAltitude ^ 2)) / (simMass * simInertia 1 * simInertia 2) := fun t ↦ by
    rw [det_couplingMatrix_tangentPointing]
    change -(stdBasis 2 ⬝ᵥ bodyAxis (circularOrbitR hr simGravity simAltitude t) 2) /
      (simMass * simInertia 1 * simInertia 2) = _
    rw [circularOrbitR, (circularSE3_mem_pointingAltitudeSet hr simAltitude _).2]
  have hdet_ne : ∀ t : ℝ, (couplingMatrix tangentPointingCovectors simMass simInertia
      pointingTorqueIdx (R t, p t)).det ≠ 0 := fun t ↦ by
    rw [hdet t]
    exact div_ne_zero (neg_ne_zero.mpr (div_pos hr (Real.sqrt_pos.mpr (by positivity))).ne')
      (by norm_num [simMass, simInertia])
  have hcompl : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsCompl (constraintFiber tangentPointingCovectors (R t, p t))
          (effectiveControlSubspace simMass simInertia pointingTorqueIdx (R t)) ∧
        Function.Injective (controlInputMap simMass simInertia pointingTorqueIdx (R t)) :=
    fun t _ ↦ isCompl_constraintFiber_effectiveControlSubspace_of_det_ne_zero (hdet_ne t)
  let u : ℝ → Fin 3 → ℝ :=
    fun t ↦ repairedControlLaw simMass simGravity simInertia (R t) (p t) (Ω t) (v t)
  have hsol_glob := circularOrbit_isQuadrotorSolution (r := simRadius) hr (m := simMass)
    (g := simGravity) (z₀ := simAltitude) hm (by norm_num [simGravity])
    (by norm_num [simAltitude]) simInertia
  have hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) 1) simMass simGravity simInertia R p Ω v
      (fun t ↦ u t 0) (fun t ↦ embeddedTorque pointingTorqueIdx (u t)) :=
    ⟨fun t _ ↦ hsol_glob.1 t (Set.mem_univ t), fun t _ ↦ hsol_glob.2 t (Set.mem_univ t)⟩
  have hsurj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Function.Surjective (constraintLinearMap tangentPointingCovectors (R t, p t)) :=
    fun t _ w ↦ ⟨(![0, w 2 + (radialDist (p t))⁻¹ * (w 0 * (bodyAxis (R t) 2 ⬝ᵥ stdBasis 2)),
      w 1 - (radialDist (p t))⁻¹ * (w 0 * (bodyAxis (R t) 1 ⬝ᵥ stdBasis 2))],
      w 0 • stdBasis 2), by ext a; fin_cases a <;> simp [dotProduct_smul]⟩
  have hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin 3,
      HasDerivAt (fun s ↦ tangentPointingCovectors a (R s, p s)) (dC t a) t := fun t ht a ↦ by
    have hd := hasDerivAt_tangentPointingCovectors hsol.1 ht (circularPos_ne_zero hr simAltitude _)
    fin_cases a
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2
  have hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin 3, se3Dot (dC t a) (Ω t, v t) +
      se3Dot (tangentPointingCovectors a (R t, p t)) (quadDrift simGravity simInertia (Ω t, v t)) +
      (couplingMatrix tangentPointingCovectors simMass simInertia pointingTorqueIdx
        (R t, p t) *ᵥ u t) a = 0 := fun t ht a ↦
    (hasDerivAt_constraintForm_along_quadrotor hm hJ hsol ht (hC t ht) a).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
        (circularOrbit_mem_tangentConstraintFiber hr simGravity simAltitude s).2 a))
  refine ⟨fun t _ ↦ ⟨hdet t, hdet_ne t⟩, hcompl, fun t _ ↦
    proposition_1_unique_invariant_control tangentPointingCovectors simMass simGravity simInertia
      pointingTorqueIdx (R t) (p t) (Ω t) (v t) (dC t) (hdet_ne t),
    (proposition_1_invariance_of_transversal zero_le_one hm hJ (fun t ht ↦ (hcompl t ht).1)
      hsurj hC hu hsol (circularOrbit_mem_tangentConstraintFiber hr simGravity simAltitude 0).1).2⟩

/-- **Singular locus witness**: at $R_{\mathrm{sing}}$ with $e_3^\top b_3 = 0$ and
$p_{\mathrm{sing}} = 2 e_1 \neq 0$, we have $(R_{\mathrm{sing}}, p_{\mathrm{sing}}) \notin
\mathcal{M}_0$, transversality fails, and $(e_2, \rho b_3) \neq 0$ lies in
$T_g\mathcal{M}_1 \cap \mathcal{F}_g^{\{2, 3\}}$. -/
theorem singular_locus_witness :
    ∃ (R_sing : SO3) (p_sing : Fin 3 → ℝ),
      stdBasis 2 ⬝ᵥ bodyAxis R_sing 2 = 0 ∧ p_sing = (2 : ℝ) • stdBasis 0 ∧
      (R_sing, p_sing) ∉ feasibleSet ∧
      ¬ IsCompl (constraintFiber tangentPointingCovectors (R_sing, p_sing))
          (effectiveControlSubspace simMass simInertia pointingTorqueIdx R_sing) ∧
      (stdBasis 1, radialDist p_sing • bodyAxis R_sing 2) ∈
        constraintFiber tangentPointingCovectors (R_sing, p_sing) ⊓
          effectiveControlSubspace simMass simInertia pointingTorqueIdx R_sing ∧
      (stdBasis 1, radialDist p_sing • bodyAxis R_sing 2) ≠ 0 := by
  let R_mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]
  have hR_so : R_mat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, by rw [Matrix.det_fin_three]; norm_num [R_mat]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [R_mat, Matrix.mul_apply, Fin.sum_univ_three]
  let R_sing : SO3 := ⟨R_mat, hR_so⟩
  let p_sing : Fin 3 → ℝ := (2 : ℝ) • stdBasis 0
  have hs3 : stdBasis 2 ⬝ᵥ bodyAxis R_sing 2 = 0 := by simp [R_sing, R_mat]
  have hp_ne : p_sing ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [p_sing] at this
  refine ⟨R_sing, p_sing, hs3, rfl, fun hfeas ↦ hfeas.1 hs3, ?_,
    singular_intersection_mem_tangentPointing (by norm_num [simMass])
      (by norm_num [simInertia]) hs3 hp_ne,
    fun h ↦ by have := congrFun (congrArg Prod.fst h) 1; norm_num at this⟩
  rw [isCompl_tangentPointing_iff (by norm_num [simMass])
    (by norm_num [simInertia]) (by norm_num [simInertia])]
  exact not_not.mpr hs3

private noncomputable def yawHoverCol0 (t : ℝ) : Fin 3 → ℝ :=
  ![-Real.cos ((1 - Real.exp (-2 * t)) / 2), -Real.sin ((1 - Real.exp (-2 * t)) / 2), 0]

private noncomputable def yawHoverCol1 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.sin ((1 - Real.exp (-2 * t)) / 2), -Real.cos ((1 - Real.exp (-2 * t)) / 2), 0]

private noncomputable def yawHoverMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (yawHoverCol0 t) (yawHoverCol1 t)

private lemma yawHoverMat_mem_SO3 (t : ℝ) :
    yawHoverMat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨?_, ?_, ?_⟩
  · simp [yawHoverCol0, dotProduct, Fin.sum_univ_three]
    linear_combination Real.cos_sq_add_sin_sq ((1 - Real.exp (-(2 * t))) / 2)
  · simp [yawHoverCol1, dotProduct, Fin.sum_univ_three]
    linear_combination Real.cos_sq_add_sin_sq ((1 - Real.exp (-(2 * t))) / 2)
  · simp [yawHoverCol0, yawHoverCol1, dotProduct, Fin.sum_univ_three]
    ring

private lemma yawHoverMat_col2_0 (t : ℝ) : yawHoverMat t 0 2 = 0 := by
  rw [yawHoverMat, ofFrame_apply_two, cross_apply]
  simp [yawHoverCol0, yawHoverCol1]

private lemma yawHoverMat_col2_1 (t : ℝ) : yawHoverMat t 1 2 = 0 := by
  rw [yawHoverMat, ofFrame_apply_two, cross_apply]
  simp [yawHoverCol0, yawHoverCol1]

private lemma yawHoverMat_col2_2 (t : ℝ) : yawHoverMat t 2 2 = 1 := by
  rw [yawHoverMat, ofFrame_apply_two, cross_apply]
  simp [yawHoverCol0, yawHoverCol1]
  linear_combination Real.cos_sq_add_sin_sq ((1 - Real.exp (-(2 * t))) / 2)

private lemma hasDerivAt_yawHoverMat (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ yawHoverMat s i j)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) i j) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    exact ((Real.hasDerivAt_exp (-2 * t)).comp t h1).congr_deriv (by ring)
  have hθ : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * t)) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const 2).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((1 - Real.exp (-2 * s)) / 2))
      (Real.cos ((1 - Real.exp (-2 * t)) / 2) * Real.exp (-2 * t)) t :=
    (Real.hasDerivAt_sin _).comp t hθ
  have hncos : HasDerivAt (fun s : ℝ ↦ -Real.cos ((1 - Real.exp (-2 * s)) / 2))
      (Real.sin ((1 - Real.exp (-2 * t)) / 2) * Real.exp (-2 * t)) t :=
    ((Real.hasDerivAt_cos _).comp t hθ).neg.congr_deriv (by ring)
  have hnsin : HasDerivAt (fun s : ℝ ↦ -Real.sin ((1 - Real.exp (-2 * s)) / 2))
      (-Real.cos ((1 - Real.exp (-2 * t)) / 2) * Real.exp (-2 * t)) t :=
    hsin.neg.congr_deriv (by ring)
  have h00 : HasDerivAt (fun s ↦ yawHoverMat s 0 0)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 0 0) t := by
    have hfn : (fun s ↦ yawHoverMat s 0 0) =
        fun s ↦ -Real.cos ((1 - Real.exp (-2 * s)) / 2) := funext fun s ↦ by
      rw [yawHoverMat, ofFrame_apply_zero]; rfl
    rw [hfn]
    refine hncos.congr_deriv ?_
    simp [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverCol0, yawHoverCol1,
      Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply]
  have h01 : HasDerivAt (fun s ↦ yawHoverMat s 0 1)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 0 1) t := by
    have hfn : (fun s ↦ yawHoverMat s 0 1) =
        fun s ↦ Real.sin ((1 - Real.exp (-2 * s)) / 2) := funext fun s ↦ by
      rw [yawHoverMat, ofFrame_apply_one]; rfl
    rw [hfn]
    refine hsin.congr_deriv ?_
    simp [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverCol0, yawHoverCol1,
      Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply]
  have h02 : HasDerivAt (fun s ↦ yawHoverMat s 0 2)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 0 2) t := by
    have hfn : (fun s ↦ yawHoverMat s 0 2) = fun _ ↦ (0 : ℝ) := funext yawHoverMat_col2_0
    rw [hfn]
    simpa [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverMat_col2_0,
      yawHoverCol0, yawHoverCol1, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply] using hasDerivAt_const t (0 : ℝ)
  have h10 : HasDerivAt (fun s ↦ yawHoverMat s 1 0)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 1 0) t := by
    have hfn : (fun s ↦ yawHoverMat s 1 0) =
        fun s ↦ -Real.sin ((1 - Real.exp (-2 * s)) / 2) := funext fun s ↦ by
      rw [yawHoverMat, ofFrame_apply_zero]; rfl
    rw [hfn]
    refine hnsin.congr_deriv ?_
    simp [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverCol0, yawHoverCol1,
      Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply]
  have h11 : HasDerivAt (fun s ↦ yawHoverMat s 1 1)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 1 1) t := by
    have hfn : (fun s ↦ yawHoverMat s 1 1) =
        fun s ↦ -Real.cos ((1 - Real.exp (-2 * s)) / 2) := funext fun s ↦ by
      rw [yawHoverMat, ofFrame_apply_one]; rfl
    rw [hfn]
    refine hncos.congr_deriv ?_
    simp [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverCol0, yawHoverCol1,
      Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply]
  have h12 : HasDerivAt (fun s ↦ yawHoverMat s 1 2)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 1 2) t := by
    have hfn : (fun s ↦ yawHoverMat s 1 2) = fun _ ↦ (0 : ℝ) := funext yawHoverMat_col2_1
    rw [hfn]
    simpa [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverMat_col2_1,
      yawHoverCol0, yawHoverCol1, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply] using hasDerivAt_const t (0 : ℝ)
  have h20 : HasDerivAt (fun s ↦ yawHoverMat s 2 0)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 2 0) t := by
    have hfn : (fun s ↦ yawHoverMat s 2 0) = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
      rw [yawHoverMat, ofFrame_apply_zero]; rfl
    rw [hfn]
    simpa [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverCol0, yawHoverCol1,
      Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply] using
      hasDerivAt_const t (0 : ℝ)
  have h21 : HasDerivAt (fun s ↦ yawHoverMat s 2 1)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 2 1) t := by
    have hfn : (fun s ↦ yawHoverMat s 2 1) = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
      rw [yawHoverMat, ofFrame_apply_one]; rfl
    rw [hfn]
    simpa [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverCol0, yawHoverCol1,
      Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply] using
      hasDerivAt_const t (0 : ℝ)
  have h22 : HasDerivAt (fun s ↦ yawHoverMat s 2 2)
      ((yawHoverMat t * TauCeti.crossProductMatrix ℝ ![0, 0, Real.exp (-2 * t)]) 2 2) t := by
    have hfn : (fun s ↦ yawHoverMat s 2 2) = fun _ ↦ (1 : ℝ) := funext yawHoverMat_col2_2
    rw [hfn]
    simpa [yawHoverMat, ofFrame_apply_zero, ofFrame_apply_one, yawHoverMat_col2_2,
      yawHoverCol0, yawHoverCol1, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply] using hasDerivAt_const t (1 : ℝ)
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

/-- **Global Proposition 2 exponential-decay witness**: with Section IV parameters
`(simMass, simGravity, simInertia)` and gains `k = ![1, 2, 1]`, the yawing hover trajectory
driven by `tangentStabControlLaw` (with $\tau_1 = 0$) is a global quadrotor solution in
$\mathcal{M}_0$ with $\tilde\mu^2(0) = 1 \neq 0$ and $\tilde\mu^2(t) = e^{-2t}$. -/
theorem exists_global_prop2_exponential_decay_witness :
    let k : Fin 3 → ℝ := ![1, 2, 1]
    ∃ (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      let u : ℝ → Fin 3 → ℝ :=
        fun t ↦ tangentStabControlLaw simMass simGravity simInertia k (R t) (p t) (Ω t) (v t)
      IsQuadrotorSolution simMass simGravity simInertia R p Ω v
          (fun t ↦ u t 0) (fun t ↦ embeddedTorque pointingTorqueIdx (u t)) ∧
        (∀ t : ℝ, (R t, p t) ∈ feasibleSet) ∧
        tangentResidual 1 (R 0) (p 0) (Ω 0) (v 0) = 1 ∧
        tangentResidual 1 (R 0) (p 0) (Ω 0) (v 0) ≠ 0 ∧
        (∀ t : ℝ, tangentResidual 1 (R t) (p t) (Ω t) (v t) = Real.exp (-2 * t)) := by
  intro k
  let R : ℝ → SO3 := fun t ↦ ⟨yawHoverMat t, yawHoverMat_mem_SO3 t⟩
  let p : ℝ → Fin 3 → ℝ := fun _ ↦ stdBasis 0
  let Ω : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 0, Real.exp (-2 * t)]
  let v : ℝ → Fin 3 → ℝ := fun _ ↦ 0
  let u : ℝ → Fin 3 → ℝ :=
    fun t ↦ tangentStabControlLaw simMass simGravity simInertia k (R t) (p t) (Ω t) (v t)
  have hρ : ∀ t : ℝ, radialDist (p t) = 1 := fun t ↦ by
    rw [radialDist_eq_sqrt_dotProduct]; simp [p]
  have hb2 : ∀ t : ℝ, bodyAxis (R t) 2 = stdBasis 2 := fun t ↦ by
    ext i; rw [bodyAxis_apply, stdBasis_apply]
    change yawHoverMat t i 2 = _
    fin_cases i
    · exact yawHoverMat_col2_0 t
    · exact yawHoverMat_col2_1 t
    · exact yawHoverMat_col2_2 t
  have hs3 : ∀ t : ℝ, stdBasis 2 ⬝ᵥ bodyAxis (R t) 2 = 1 := fun t ↦ by
    rw [hb2 t, stdBasis_dotProduct]; simp
  have hs2 : ∀ t : ℝ, stdBasis 2 ⬝ᵥ bodyAxis (R t) 1 = 0 := fun t ↦ by
    rw [stdBasis_dotProduct_vec, bodyAxis_def, mulVec_stdBasis]
    change yawHoverMat t 2 1 = 0
    rw [yawHoverMat, ofFrame_apply_one]
    rfl
  have hres1 : ∀ t : ℝ, tangentResidual 1 (R t) (p t) (Ω t) (v t) = Real.exp (-2 * t) := fun t ↦ by
    simp [tangentResidual_one, Ω, v]
  have hu_eq : ∀ t : ℝ, u t = ![9.8, 0, -12 * Real.exp (-2 * t)] := fun t ↦ by
    ext l; fin_cases l
    · change tangentStabThrust simMass simGravity k (R t) (p t) (Ω t) (v t) = 9.8
      rw [tangentStabThrust_def, hs3 t]
      simp [v, simMass, simGravity]
    · change tangentStabTorque2 simMass simGravity simInertia k (R t) (p t) (Ω t) (v t)
          (tangentStabThrust simMass simGravity k (R t) (p t) (Ω t) (v t)) = 0
      rw [tangentStabTorque2_def, tangentStabThrust_def, hs3 t, hρ t]
      simp [v, Ω, simMass, simGravity, simInertia, k]
    · change tangentStabTorque3 simGravity simInertia k (R t) (p t) (Ω t) (v t) =
          -12 * Real.exp (-2 * t)
      rw [tangentStabTorque3_def, hres1 t, hs2 t, hρ t]
      have hJ2 : simInertia 2 = 6 := rfl
      have hΩ0 : Ω t 0 = 0 := rfl
      have hΩ1 : Ω t 1 = 0 := rfl
      have hk1 : k 1 = 2 := rfl
      rw [hJ2, hΩ0, hΩ1, hk1]
      simp [v]
      ring
  refine ⟨R, p, Ω, v, ⟨fun t _ ↦ ⟨hasDerivAt_const t (stdBasis 0), hasDerivAt_yawHoverMat t⟩,
      fun t _ ↦ ⟨?_, ?_⟩⟩, fun t ↦ ⟨?_, fun h ↦ by have := congrFun h 0; simp [p] at this⟩,
      by simp [hres1 0], by simp [hres1 0], hres1⟩
  · change HasDerivAt (fun s ↦ simMass • v s)
      (u t 0 • bodyAxis (R t) 2 - (simMass * simGravity) • stdBasis 2) t
    rw [hu_eq t, hb2 t]
    simp only [Matrix.cons_val_zero, simMass, simGravity, one_smul, one_mul, sub_self]
    exact hasDerivAt_const t (0 : Fin 3 → ℝ)
  · change HasDerivAt (fun s ↦ Matrix.diagonal simInertia *ᵥ Ω s)
      (embeddedTorque pointingTorqueIdx (u t) - Ω t ⨯₃ (Matrix.diagonal simInertia *ᵥ Ω t)) t
    have hτ : embeddedTorque pointingTorqueIdx (u t) = ![0, 0, -12 * Real.exp (-2 * t)] := by
      ext i; rw [hu_eq t, embeddedTorque_def, pointingTorqueIdx_def]
      fin_cases i <;> simp [Fin.sum_univ_two]
    have hcross : Ω t ⨯₃ (Matrix.diagonal simInertia *ᵥ Ω t) = 0 := by
      ext i; fin_cases i <;> simp [Ω, simInertia, Matrix.mulVec_diagonal]
    have hd2 : HasDerivAt (fun s ↦ (Matrix.diagonal simInertia *ᵥ Ω s) 2)
        (![0, 0, -12 * Real.exp (-2 * t)] 2) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
          simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
        exact ((Real.hasDerivAt_exp (-2 * t)).comp t h1).congr_deriv (by ring)
      have hJ2 : simInertia 2 = 6 := rfl
      have hfn6 : (fun s ↦ (Matrix.diagonal simInertia *ᵥ Ω s) 2) =
          fun s ↦ 6 * Real.exp (-2 * s) := funext fun s ↦ by
        simp [Matrix.mulVec_diagonal, Ω, hJ2]
      rw [hfn6]
      exact (hexp.const_mul (6 : ℝ)).congr_deriv (by simp; ring)
    rw [hτ, hcross, sub_zero, hasDerivAt_pi]; intro i; fin_cases i
    · simpa [Matrix.mulVec_diagonal, Ω] using hasDerivAt_const t (0 : ℝ)
    · simpa [Matrix.mulVec_diagonal, Ω] using hasDerivAt_const t (0 : ℝ)
    · exact hd2
  · rw [hs3 t]; exact one_ne_zero

private noncomputable def rawTangentStabControlLaw (m g : ℝ) (J k : Fin 3 → ℝ)
    (x : QuadRawState) : Fin 3 → ℝ :=
  let b : Fin 3 → Fin 3 → ℝ := fun i l ↦ x.1 l i
  let v0 := b 0 ⬝ᵥ x.2.2.2; let v1 := b 1 ⬝ᵥ x.2.2.2; let v2 := b 2 ⬝ᵥ x.2.2.2
  let s2 := stdBasis 2 ⬝ᵥ b 1; let s3 := stdBasis 2 ⬝ᵥ b 2; let ρinv := (radialDist x.2.1)⁻¹
  let f := m * ((g - k 0 * (stdBasis 2 ⬝ᵥ x.2.2.2)) / s3)
  ![f,
    J 1 * (-k 2 * (x.2.2.1 1 - ρinv * v2) - ((J 2 - J 0) / J 1) * (x.2.2.1 2 * x.2.2.1 0) +
      (x.2.2.1 1 * v0 - x.2.2.1 0 * v1 + f / m - g * s3) * ρinv -
      (v2 * (unitRadial x.2.1 ⬝ᵥ x.2.2.2)) * ρinv ^ 2),
    J 2 * (-k 1 * (x.2.2.1 2 + ρinv * v1) - ((J 0 - J 1) / J 2) * (x.2.2.1 0 * x.2.2.1 1) -
      (x.2.2.1 0 * v2 - x.2.2.1 2 * v0 - g * s2) * ρinv +
      (v1 * (unitRadial x.2.1 ⬝ᵥ x.2.2.2)) * ρinv ^ 2)]

private lemma rawTangentStabControlLaw_eq (m g : ℝ) (J k : Fin 3 → ℝ) (R : SO3)
    (p Ω v : Fin 3 → ℝ) :
    rawTangentStabControlLaw m g J k (R.1, p, Ω, v) = tangentStabControlLaw m g J k R p Ω v := by
  have hb : ∀ i : Fin 3, (fun l ↦ R.1 l i) = bodyAxis R i := fun i ↦ by
    ext l; rw [bodyAxis_def, mulVec_stdBasis]; rfl
  ext a; fin_cases a <;>
    simp [rawTangentStabControlLaw, tangentStabControlLaw_def, tangentStabThrust_def,
      tangentStabTorque2_def, tangentStabTorque3_def, hb, div_eq_mul_inv, inv_pow]

private lemma contDiffAt_rawTangentStabControlLaw (m g : ℝ) (J k : Fin 3 → ℝ)
    {x₀ : QuadRawState} (hp₀ : x₀.2.1 ≠ 0) (hs3₀ : x₀.1 2 2 ≠ 0) :
    ContDiffAt ℝ 1 (rawTangentStabControlLaw m g J k) x₀ := by
  have hb : ∀ i l : Fin 3, ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.1 l i) x₀ :=
    fun i l ↦ contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_fst l) i
  have hΩ : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.2.1 i) x₀ :=
    fun i ↦ contDiffAt_pi.mp contDiffAt_snd.snd.fst i
  have hv : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun x : QuadRawState ↦ x.2.2.2 i) x₀ :=
    fun i ↦ contDiffAt_pi.mp contDiffAt_snd.snd.snd i
  have hdot : ∀ u w : QuadRawState → Fin 3 → ℝ, (∀ i, ContDiffAt ℝ 1 (fun x ↦ u x i) x₀) →
      (∀ i, ContDiffAt ℝ 1 (fun x ↦ w x i) x₀) → ContDiffAt ℝ 1 (fun x ↦ u x ⬝ᵥ w x) x₀ :=
    fun u w hu hw ↦ by simp only [dotProduct]; exact ContDiffAt.sum fun i _ ↦ (hu i).mul (hw i)
  have hv0 := hdot _ _ (hb 0) hv; have hv1 := hdot _ _ (hb 1) hv; have hv2 := hdot _ _ (hb 2) hv
  have hs2 := hdot (fun _ ↦ stdBasis 2) _ (fun _ ↦ contDiffAt_const) (hb 1)
  have hs3 := hdot (fun _ ↦ stdBasis 2) _ (fun _ ↦ contDiffAt_const) (hb 2)
  have hurv := hdot _ _ (fun i ↦ contDiffAt_pi.mp (contDiffAt_unitRadial hp₀) i) hv
  have hρinv := contDiffAt_radialDist_inv hp₀
  have hμ0 := hdot (fun _ ↦ stdBasis 2) _ (fun _ ↦ contDiffAt_const) hv
  have hf : ContDiffAt ℝ 1 (fun x : QuadRawState ↦
      m * ((g - k 0 * (stdBasis 2 ⬝ᵥ x.2.2.2)) / (stdBasis 2 ⬝ᵥ fun l ↦ x.1 l 2))) x₀ :=
    contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_const.mul hμ0)).div hs3
      (by simpa [stdBasis_dotProduct_vec] using hs3₀))
  rw [contDiffAt_pi]; intro a; fin_cases a
  · exact hf
  · exact contDiffAt_const.mul (((((contDiffAt_const.mul ((hΩ 1).sub (hρinv.mul hv2))).sub
      (contDiffAt_const.mul ((hΩ 2).mul (hΩ 0)))).add
      (((((hΩ 1).mul hv0).sub ((hΩ 0).mul hv1)).add (hf.div_const m)).sub
        (contDiffAt_const.mul hs3) |>.mul hρinv)).sub ((hv2.mul hurv).mul (hρinv.pow 2))))
  · exact contDiffAt_const.mul (((((contDiffAt_const.mul ((hΩ 2).add (hρinv.mul hv1))).sub
      (contDiffAt_const.mul ((hΩ 0).mul (hΩ 1)))).sub
      (((((hΩ 0).mul hv2).sub ((hΩ 2).mul hv0)).sub (contDiffAt_const.mul hs2)).mul hρinv)).add
      ((hv1.mul hurv).mul (hρinv.pow 2))))

/-- **Local Remark 2 altitude-drift witness**: starting at $(R_0, p_0) = (I, e_1) \in
\mathcal{M}_0$, $\Omega_0 = 0$, $v_0 = e_3$ with gains $k = (1, 1, 1)$, there exists $T > 0$
and a closed-loop quadrotor solution on $[0, T]$ within $\mathcal{M}_0$ driven by
`tangentStabControlLaw` (with $\tau_1 = 0$) satisfying $\tilde\mu^1(0) = 1 \neq 0$ and
$e_3^\top p(T) = 1 - e^{-T} \neq 0$. -/
theorem exists_local_remark2_altitude_drift_witness :
    let k : Fin 3 → ℝ := ![1, 1, 1]
    ∃ (T : ℝ) (_ : 0 < T) (R : ℝ → SO3) (p Ω v : ℝ → Fin 3 → ℝ),
      let u : ℝ → Fin 3 → ℝ :=
        fun t ↦ tangentStabControlLaw simMass simGravity simInertia k (R t) (p t) (Ω t) (v t)
      R 0 = 1 ∧ p 0 = stdBasis 0 ∧ Ω 0 = 0 ∧ v 0 = stdBasis 2 ∧
      IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) simMass simGravity simInertia R p Ω v
          (fun t ↦ u t 0) (fun t ↦ embeddedTorque pointingTorqueIdx (u t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet) ∧
        tangentResidual 0 (R 0) (p 0) (Ω 0) (v 0) = 1 ∧
        tangentResidual 0 (R 0) (p 0) (Ω 0) (v 0) ≠ 0 ∧
        stdBasis 2 ⬝ᵥ p T = 1 - Real.exp (-T) ∧ stdBasis 2 ⬝ᵥ p T ≠ 0 := by
  intro k
  have hm : simMass ≠ 0 := by norm_num [simMass]
  have hJ : ∀ i : Fin 3, simInertia i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [simInertia]
  let x₀ : QuadRawState := ((1 : SO3).1, stdBasis 0, 0, stdBasis 2)
  have hp₀ : x₀.2.1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [x₀] at this
  have hx₀_22 : x₀.1 2 2 = 1 := rfl
  have hs3₀ : x₀.1 2 2 ≠ 0 := by rw [hx₀_22]; exact one_ne_zero
  let raw := rawTangentStabControlLaw simMass simGravity simInertia k
  have hraw := contDiffAt_rawTangentStabControlLaw simMass simGravity simInertia k hp₀ hs3₀
  have hτ : ContDiffAt ℝ 1 (fun x ↦ embeddedTorque pointingTorqueIdx (raw x)) x₀ := by
    rw [show (fun x ↦ embeddedTorque pointingTorqueIdx (raw x)) =
        fun x ↦ ![0, raw x 1, raw x 2] from funext fun x ↦ by
      ext i; fin_cases i <;> simp [embeddedTorque_def, pointingTorqueIdx_def, Fin.sum_univ_two],
      contDiffAt_pi]
    intro i; fin_cases i
    · exact contDiffAt_const
    · exact contDiffAt_pi.mp hraw 1
    · exact contDiffAt_pi.mp hraw 2
  have hU_nhds : {x : QuadRawState | x.1 2 2 ≠ 0 ∧ x.2.1 0 ≠ 0} ∈ nhds x₀ :=
    ((isOpen_compl_singleton.preimage ((continuous_apply (2 : Fin 3)).comp
      ((continuous_apply (2 : Fin 3)).comp continuous_fst))).inter
      (isOpen_compl_singleton.preimage ((continuous_apply (0 : Fin 3)).comp
        (continuous_fst.comp continuous_snd)))).mem_nhds
      ⟨hs3₀, by change stdBasis 0 0 ≠ 0; simp⟩
  obtain ⟨T, hT_pos, R, p, Ω, v, hR0, hp0, hΩ0, hv0, hmemU, hsol_raw⟩ :=
    exists_local_quadrotor_solution_of_contDiffAt hm hJ (contDiffAt_pi.mp hraw 0) hτ hU_nhds
  have hsol : IsQuadrotorSolutionOn (Set.Icc (0 : ℝ) T) simMass simGravity simInertia R p Ω v
      (fun t ↦ tangentStabControlLaw simMass simGravity simInertia k (R t) (p t) (Ω t) (v t) 0)
      (fun t ↦ embeddedTorque pointingTorqueIdx
        (tangentStabControlLaw simMass simGravity simInertia k (R t) (p t) (Ω t) (v t))) := by
    simpa [raw, rawTangentStabControlLaw_eq] using hsol_raw
  have hfeas : ∀ t ∈ Set.Icc (0 : ℝ) T, (R t, p t) ∈ feasibleSet := fun t ht ↦
    ⟨by rw [stdBasis_dotProduct_vec, bodyAxis_def, mulVec_stdBasis]; exact (hmemU t ht).1,
      fun hp_eq ↦ (hmemU t ht).2 (congrFun hp_eq 0)⟩
  have hres0 : tangentResidual 0 (R 0) (p 0) (Ω 0) (v 0) = 1 := by
    simp [tangentResidual_zero, hv0]
  have haltT : stdBasis 2 ⬝ᵥ p T = 1 - Real.exp (-T) := by
    have h := altitude_eq_of_tangentStabControlLaw hT_pos.le hm hJ (by norm_num [k])
      hfeas hsol T ⟨hT_pos.le, le_rfl⟩
    rw [hres0] at h
    simpa [hp0, k] using h
  exact ⟨T, hT_pos, R, p, Ω, v, hR0, hp0, hΩ0, hv0, hsol, hfeas, hres0,
    by rw [hres0]; exact one_ne_zero, haltT, by
      rw [haltT]; exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT_pos)).ne'⟩

end TheoreticalWitnesses

end Papers.arxiv_2602_24268
