module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_00861.Defs

import PaperLib.Optimization.Control.DirectTranscription
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Thrust Continuous Dynamics, Logarithmic-Mass Transformation, and Linearization

Formalization of Section 2.1 (Eqs. 1a–4e) of Carmine Giordano, *Low-Thrust Trajectory Optimization
with Quantum Computing and Sequential Convex Programming* (`arXiv:2609.00861v1`).

## Main declarations

- **Physical dynamics**: `physicalAccel`, `physicalStateDeriv`, `IsPhysicalTrajectory`,
  `isPhysicalTrajectory_def`, `isPhysicalTrajectory_iff`, `exists_isPhysicalTrajectory_circular`.
- **Transformed dynamics**: `transformedField`, `logMassThrustBound`,
  `hasDerivAt_physical_iff_transformed`, `IsPhysicalTrajectory.transformed_ode_and_bounds`,
  `thrustBound_iff_logMassThrustBound`, `isMinOn_neg_mass_iff_neg_logMass`.
- **Fréchet Jacobians**: `gravityJacobian`, `gravityJacobian_isSymm`, `gravityJacobian_mulVec`,
  `stateJacobian`, `stateJacobian_mulVec`, `controlJacobian`, `controlJacobian_mulVec`,
  `hasFDerivAt_transformedField`, `fderiv_transformedField_apply`.
- **Convexified subproblem**: `linearizedTransformedField`, `linearizedTransformedField_self`,
  `linearizedTransformedField_eq_affine`, `linearizedThrustUpper`, `linearizedThrustUpper_self`,
  `linearizedThrustUpper_le_logMassThrustBound`, `linearizedThrustUpper_eq_logMassThrustBound_iff`,
  `le_logMassThrustBound_of_le_linearizedThrustUpper`, `continuousConvexCost`,
  `continuousConvexCost_zero_virtual`, `continuousConvexCost_mono`,
  `neg_wTf_le_continuousConvexCost`.
- **Earth–Mars benchmark**: `gravityJacobian_earthMars_initState`,
  `hasFDerivAt_transformedField_earthMars_initState`.

## Source correspondence (`main.tex`, `arXiv:2609.00861v1`)

- Section 2.1 (`\label{eq:EoM1}`--`\label{eq:u_cons}`): `physicalAccel`, `physicalStateDeriv`,
  `IsPhysicalTrajectory`, `exists_isPhysicalTrajectory_circular`.
- Section 2.1: `transformedField`, `logMassThrustBound`,
  `hasDerivAt_physical_iff_transformed`, `thrustBound_iff_logMassThrustBound`,
  `isMinOn_neg_mass_iff_neg_logMass`.
- Section 2.1 (lines 120–137): `gravityJacobian`, `stateJacobian`, `controlJacobian`,
  `hasFDerivAt_transformedField`, `fderiv_transformedField_apply`.
- Section 2.1 (`\label{eq:J_con}`--`\label{eq:Gamma_cons}`): `linearizedTransformedField`,
  `linearizedThrustUpper`, `linearizedThrustUpper_le_logMassThrustBound`, `continuousConvexCost`.
- Table 1: `gravityJacobian_earthMars_initState`,
  `hasFDerivAt_transformedField_earthMars_initState`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_00861

/-! ### 1. Physical low-thrust dynamics (Section 2.1, Eqs. 1a–1e) -/

section PhysicalDynamics

/-- Planar physical acceleration
$\mathbf{a} = -\mu \frac{\mathbf{r}}{\|\mathbf{r}\|_2^3} + \frac{T}{m}[\cos\alpha, \sin\alpha]^T$
from Eq. (1b). -/
noncomputable def physicalAccel (mu : ℝ) (r : Fin 2 → ℝ) (m T alpha : ℝ) : Fin 2 → ℝ :=
  -(mu / l2Norm r ^ 3) • r + (T / m) • ![Real.cos alpha, Real.sin alpha]

lemma physicalAccel_def (mu : ℝ) (r : Fin 2 → ℝ) (m T alpha : ℝ) :
    physicalAccel mu r m T alpha =
      -(mu / l2Norm r ^ 3) • r + (T / m) • ![Real.cos alpha, Real.sin alpha] := rfl
@[simp, grind =] lemma physicalAccel_zero (mu : ℝ) (r : Fin 2 → ℝ) (m T alpha : ℝ) :
    physicalAccel mu r m T alpha 0 = -(mu / l2Norm r ^ 3) * r 0 + (T / m) * Real.cos alpha := rfl
@[simp, grind =] lemma physicalAccel_one (mu : ℝ) (r : Fin 2 → ℝ) (m T alpha : ℝ) :
    physicalAccel mu r m T alpha 1 = -(mu / l2Norm r ^ 3) * r 1 + (T / m) * Real.sin alpha := rfl

/-- Right-hand side $(\dot{\mathbf{r}}, \dot{\mathbf{v}}, \dot{m})$ of the physical low-thrust
equations of motion (Eq. 1b). -/
noncomputable def physicalStateDeriv (mu Isp g0 : ℝ) (r v : Fin 2 → ℝ) (m T alpha : ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ :=
  (v, -(mu / l2Norm r ^ 3) • r + (T / m) • ![Real.cos alpha, Real.sin alpha], -(T / (Isp * g0)))

lemma physicalStateDeriv_def (mu Isp g0 : ℝ) (r v : Fin 2 → ℝ) (m T alpha : ℝ) :
    physicalStateDeriv mu Isp g0 r v m T alpha =
      (v, physicalAccel mu r m T alpha, -(T / (Isp * g0))) := rfl
@[simp, grind =] lemma physicalStateDeriv_fst (mu Isp g0 : ℝ) (r v : Fin 2 → ℝ) (m T alpha : ℝ) :
    (physicalStateDeriv mu Isp g0 r v m T alpha).1 = v := rfl
@[simp, grind =] lemma physicalStateDeriv_snd_fst (mu Isp g0 : ℝ) (r v : Fin 2 → ℝ)
    (m T alpha : ℝ) :
    (physicalStateDeriv mu Isp g0 r v m T alpha).2.1 = physicalAccel mu r m T alpha := rfl
@[simp, grind =] lemma physicalStateDeriv_snd_snd (mu Isp g0 : ℝ) (r v : Fin 2 → ℝ)
    (m T alpha : ℝ) :
    (physicalStateDeriv mu Isp g0 r v m T alpha).2.2 = -(T / (Isp * g0)) := rfl

/-- Physical feasibility predicate for a planar low-thrust trajectory $(\mathbf{r}, \mathbf{v}, m)$
and control $(T, \alpha)$ satisfying Eqs. (1b)–(1e) on $[t_0, t_f]$, with prescribed initial state
$(\mathbf{r}_0, \mathbf{v}_0, m_0)$ and final position/velocity $(\mathbf{r}_f, \mathbf{v}_f)$. -/
structure IsPhysicalTrajectory (spec : TransferSpec)
    (r v : ℝ → Fin 2 → ℝ) (m T alpha : ℝ → ℝ) : Prop where
  /-- Position ODE $\dot{\mathbf{r}}(t) = \mathbf{v}(t)$ on $[t_0, t_f]$. -/
  pos_hasDerivAt : ∀ t ∈ Set.Icc spec.t0 spec.tf, HasDerivAt r (v t) t
  /-- Velocity ODE (gravity plus thrust acceleration) on $[t_0, t_f]$. -/
  vel_hasDerivAt : ∀ t ∈ Set.Icc spec.t0 spec.tf,
    HasDerivAt v (physicalAccel spec.mu (r t) (m t) (T t) (alpha t)) t
  /-- Mass-flow ODE $\dot{m}(t) = -T(t)/(I_{\mathrm{sp}} g_0)$ on $[t_0, t_f]$. -/
  mass_hasDerivAt : ∀ t ∈ Set.Icc spec.t0 spec.tf, HasDerivAt m (-(T t / (spec.Isp * spec.g0))) t
  /-- Strict positivity of spacecraft mass $m(t) > 0$ on $[t_0, t_f]$. -/
  mass_pos : ∀ t ∈ Set.Icc spec.t0 spec.tf, 0 < m t
  /-- Nonzero heliocentric position $\mathbf{r}(t) \neq 0$ on $[t_0, t_f]$. -/
  pos_ne_zero : ∀ t ∈ Set.Icc spec.t0 spec.tf, r t ≠ 0
  /-- Thrust lower bound $0 \le T(t)$ on $[t_0, t_f]$. -/
  thrust_nonneg : ∀ t ∈ Set.Icc spec.t0 spec.tf, 0 ≤ T t
  /-- Thrust upper bound $T(t) \le T_{\max}$ on $[t_0, t_f]$. -/
  thrust_le_tMax : ∀ t ∈ Set.Icc spec.t0 spec.tf, T t ≤ spec.tMax
  /-- Initial position $\mathbf{r}(t_0) = \mathbf{r}_0$. -/
  r_init : r spec.t0 = spec.r0
  /-- Initial velocity $\mathbf{v}(t_0) = \mathbf{v}_0$. -/
  v_init : v spec.t0 = spec.v0
  /-- Initial mass $m(t_0) = m_0$. -/
  m_init : m spec.t0 = spec.m0
  /-- Final position $\mathbf{r}(t_f) = \mathbf{r}_f$. -/
  r_final : r spec.tf = spec.rf
  /-- Final velocity $\mathbf{v}(t_f) = \mathbf{v}_f$. -/
  v_final : v spec.tf = spec.vf

lemma isPhysicalTrajectory_def (spec : TransferSpec) (r v : ℝ → Fin 2 → ℝ) (m T alpha : ℝ → ℝ) :
    IsPhysicalTrajectory spec r v m T alpha ↔
      (∀ t ∈ Set.Icc spec.t0 spec.tf, HasDerivAt r (v t) t) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf,
        HasDerivAt v (physicalAccel spec.mu (r t) (m t) (T t) (alpha t)) t) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf, HasDerivAt m (-(T t / (spec.Isp * spec.g0))) t) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf, 0 < m t) ∧ (∀ t ∈ Set.Icc spec.t0 spec.tf, r t ≠ 0) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf, 0 ≤ T t) ∧ (∀ t ∈ Set.Icc spec.t0 spec.tf, T t ≤ spec.tMax) ∧
      r spec.t0 = spec.r0 ∧ v spec.t0 = spec.v0 ∧ m spec.t0 = spec.m0 ∧
      r spec.tf = spec.rf ∧ v spec.tf = spec.vf :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

@[simp, grind =] lemma isPhysicalTrajectory_iff {spec : TransferSpec} {r v : ℝ → Fin 2 → ℝ}
    {m T alpha : ℝ → ℝ} :
    IsPhysicalTrajectory spec r v m T alpha ↔
      (∀ t ∈ Set.Icc spec.t0 spec.tf, HasDerivAt r (v t) t) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf,
        HasDerivAt v (physicalAccel spec.mu (r t) (m t) (T t) (alpha t)) t) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf, HasDerivAt m (-(T t / (spec.Isp * spec.g0))) t) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf, 0 < m t) ∧ (∀ t ∈ Set.Icc spec.t0 spec.tf, r t ≠ 0) ∧
      (∀ t ∈ Set.Icc spec.t0 spec.tf, 0 ≤ T t) ∧ (∀ t ∈ Set.Icc spec.t0 spec.tf, T t ≤ spec.tMax) ∧
      r spec.t0 = spec.r0 ∧ v spec.t0 = spec.v0 ∧ m spec.t0 = spec.m0 ∧
      r spec.tf = spec.rf ∧ v spec.tf = spec.vf :=
  isPhysicalTrajectory_def spec r v m T alpha

/-- Non-vacuity witness: a zero-thrust circular Keplerian orbit provides an admissible
`TransferSpec` and a physically feasible trajectory `IsPhysicalTrajectory`. -/
theorem exists_isPhysicalTrajectory_circular :
    ∃ spec : TransferSpec, ∃ r v : ℝ → Fin 2 → ℝ, ∃ m T alpha : ℝ → ℝ,
      IsAdmissibleTransferSpec spec ∧ IsPhysicalTrajectory spec r v m T alpha := by
  let r : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, Real.sin t]
  let v : ℝ → Fin 2 → ℝ := fun t ↦ ![-Real.sin t, Real.cos t]
  let m : ℝ → ℝ := fun _ ↦ 1
  let T : ℝ → ℝ := fun _ ↦ 0
  let alpha : ℝ → ℝ := fun _ ↦ 0
  let spec : TransferSpec := ⟨1, 1, 1, 1, 0, 1, r 0, v 0, r 1, v 1, 1⟩
  have hnorm : ∀ t : ℝ, l2Norm (r t) = 1 := fun t ↦ by
    rw [l2Norm_def, l2NormSq_fin_two]; simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hne : ∀ t : ℝ, r t ≠ 0 := fun t hrt ↦ by
    have := congrArg l2Norm hrt; rw [hnorm t, l2Norm_zero] at this; norm_num at this
  refine ⟨spec, r, v, m, T, alpha,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hne 0, hne 1⟩,
    ⟨fun t _ ↦ hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;>
        [simpa [r, v] using Real.hasDerivAt_cos t; simpa [r, v] using Real.hasDerivAt_sin t],
      fun t _ ↦ hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact (Real.hasDerivAt_sin t).neg.congr_deriv (by
            simp [physicalAccel_zero, spec, hnorm t, r, T, m])
        · exact (Real.hasDerivAt_cos t).congr_deriv (by
            simp [physicalAccel_one, spec, hnorm t, r, T, m]),
      fun t _ ↦ by simpa [m, T] using hasDerivAt_const t (1 : ℝ),
      fun _ _ ↦ by norm_num [m], fun t _ ↦ hne t, fun _ _ ↦ by norm_num [T],
      fun _ _ ↦ by norm_num [T, spec], rfl, rfl, rfl, rfl, rfl⟩⟩

end PhysicalDynamics

/-! ### 2. Scaled-control and log-mass transformation (Section 2.1, Eqs. 2–3) -/

section TransformedDynamics

/-- Transformed low-thrust vector field
$\mathbf{f}(\mathbf{x}, \mathbf{u}) = [\mathbf{v}^T,\;
-\mu \frac{\mathbf{r}}{\|\mathbf{r}\|_2^3} + \Gamma [\cos\alpha, \sin\alpha]^T,\;
-\Gamma / (I_{\mathrm{sp}} g_0)]^T$
with state $\mathbf{x} = [\mathbf{r}^T, \mathbf{v}^T, w]^T \in \mathbb{R}^5$ and
scaled control $\mathbf{u} = [\Gamma, \alpha]^T \in \mathbb{R}^2$. -/
noncomputable def transformedField (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    Fin 5 → ℝ :=
  stateOfComponents (vecVel x)
    (-(mu / l2Norm (vecPos x) ^ 3) • vecPos x +
      controlGamma u • ![Real.cos (controlAlpha u), Real.sin (controlAlpha u)])
    (-(controlGamma u / (Isp * g0)))

lemma transformedField_def (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    transformedField mu Isp g0 x u = stateOfComponents (vecVel x)
      (-(mu / l2Norm (vecPos x) ^ 3) • vecPos x +
        controlGamma u • ![Real.cos (controlAlpha u), Real.sin (controlAlpha u)])
      (-(controlGamma u / (Isp * g0))) := rfl
@[simp, grind =] lemma vecPos_transformedField (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    vecPos (transformedField mu Isp g0 x u) = vecVel x := by
  rw [transformedField_def, vecPos_stateOfComponents]
@[simp, grind =] lemma vecVel_transformedField (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    vecVel (transformedField mu Isp g0 x u) = -(mu / l2Norm (vecPos x) ^ 3) • vecPos x +
      controlGamma u • ![Real.cos (controlAlpha u), Real.sin (controlAlpha u)] := by
  rw [transformedField_def, vecVel_stateOfComponents]
@[simp, grind =] lemma vecLogMass_transformedField (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    vecLogMass (transformedField mu Isp g0 x u) = -(controlGamma u / (Isp * g0)) := by
  rw [transformedField_def, vecLogMass_stateOfComponents]
@[simp, grind =] lemma transformedField_zero (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    transformedField mu Isp g0 x u 0 = x 2 := rfl
@[simp, grind =] lemma transformedField_one (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    transformedField mu Isp g0 x u 1 = x 3 := rfl
@[simp, grind =] lemma transformedField_two (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    transformedField mu Isp g0 x u 2 =
      -(mu / l2Norm (vecPos x) ^ 3) * x 0 + controlGamma u * Real.cos (controlAlpha u) := by
  rw [transformedField_def, stateOfComponents_two]; simp
@[simp, grind =] lemma transformedField_three (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    transformedField mu Isp g0 x u 3 =
      -(mu / l2Norm (vecPos x) ^ 3) * x 1 + controlGamma u * Real.sin (controlAlpha u) := by
  rw [transformedField_def, stateOfComponents_three]; simp
@[simp, grind =] lemma transformedField_four (mu Isp g0 : ℝ) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    transformedField mu Isp g0 x u 4 = -(controlGamma u / (Isp * g0)) := rfl

/-- Upper thrust-to-mass bound $T_{\max} e^{-w}$ in logarithmic mass coordinate $w = \ln m$
from Eq. (3). -/
noncomputable def logMassThrustBound (tMax w : ℝ) : ℝ := tMax * Real.exp (-w)
lemma logMassThrustBound_def (tMax w : ℝ) : logMassThrustBound tMax w = tMax * Real.exp (-w) := rfl
@[simp, grind =] lemma logMassThrustBound_apply (tMax w : ℝ) :
    logMassThrustBound tMax w = tMax * Real.exp (-w) := rfl

/-- Exact ODE equivalence between the physical low-thrust dynamics (Eq. 1b) and the transformed
dynamics (Eq. 2) under $w = \ln m$, $\Gamma = T / m$, and local positivity of $m$ around $t$. -/
theorem hasDerivAt_physical_iff_transformed {mu Isp g0 t : ℝ}
    {r v : ℝ → Fin 2 → ℝ} {m T alpha : ℝ → ℝ}
    (hIsp : 0 < Isp) (hg0 : 0 < g0) (hm : ∀ᶠ s in nhds t, 0 < m s) :
    (HasDerivAt r (v t) t ∧
      HasDerivAt v (physicalAccel mu (r t) (m t) (T t) (alpha t)) t ∧
      HasDerivAt m (-(T t / (Isp * g0))) t) ↔
      HasDerivAt (fun s ↦ stateOfComponents (r s) (v s) (Real.log (m s)))
        (transformedField mu Isp g0 (stateOfComponents (r t) (v t) (Real.log (m t)))
          (controlOfComponents (T t / m t) (alpha t))) t := by
  have hm_t : 0 < m t := hm.self_of_nhds
  have hIspg0 : Isp * g0 ≠ 0 := (mul_pos hIsp hg0).ne'
  have hm_iff : HasDerivAt m (-(T t / (Isp * g0))) t ↔
      HasDerivAt (fun s ↦ Real.log (m s)) (-(T t / m t / (Isp * g0))) t := by
    refine ⟨fun hd ↦ ((Real.hasDerivAt_log hm_t.ne').comp t hd).congr_deriv (by ring),
      fun hd ↦ ?_⟩
    have hexp := (Real.hasDerivAt_exp (Real.log (m t))).comp t hd
    have hev : (fun s ↦ Real.exp (Real.log (m s))) =ᶠ[nhds t] m :=
      hm.mono fun _ hs ↦ Real.exp_log hs
    refine (hexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [Real.exp_log hm_t]; field_simp [hm_t.ne', hIspg0]
  have htrans_iff :
      HasDerivAt (fun s ↦ stateOfComponents (r s) (v s) (Real.log (m s)))
        (transformedField mu Isp g0 (stateOfComponents (r t) (v t) (Real.log (m t)))
          (controlOfComponents (T t / m t) (alpha t))) t ↔
      HasDerivAt (fun s ↦ r s 0) (v t 0) t ∧ HasDerivAt (fun s ↦ r s 1) (v t 1) t ∧
      HasDerivAt (fun s ↦ v s 0)
        (-(mu / l2Norm (r t) ^ 3) * r t 0 + T t / m t * Real.cos (alpha t)) t ∧
      HasDerivAt (fun s ↦ v s 1)
        (-(mu / l2Norm (r t) ^ 3) * r t 1 + T t / m t * Real.sin (alpha t)) t ∧
      HasDerivAt (fun s ↦ Real.log (m s)) (-(T t / m t / (Isp * g0))) t := by
    rw [hasDerivAt_pi]
    refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2,
      by simpa using h 3, by simpa using h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by
      fin_cases i
      exacts [by simpa using h0, by simpa using h1, by simpa [neg_mul] using h2,
        by simpa [neg_mul] using h3, by simpa using h4]⟩
  rw [hasDerivAt_pi, Fin.forall_fin_two, hasDerivAt_pi, Fin.forall_fin_two,
    physicalAccel_zero, physicalAccel_one, hm_iff, htrans_iff]
  tauto

/-- Every `IsPhysicalTrajectory` satisfies the transformed ODE and the scaled thrust bounds
`0 ≤ T t / m t ≤ logMassThrustBound spec.tMax (Real.log (m t))` on $[t_0, t_f]$. -/
theorem IsPhysicalTrajectory.transformed_ode_and_bounds {spec : TransferSpec}
    {r v : ℝ → Fin 2 → ℝ} {m T alpha : ℝ → ℝ}
    (hadm : IsAdmissibleTransferSpec spec)
    (htraj : IsPhysicalTrajectory spec r v m T alpha)
    {t : ℝ} (ht : t ∈ Set.Icc spec.t0 spec.tf) :
    HasDerivAt (fun s ↦ stateOfComponents (r s) (v s) (Real.log (m s)))
      (transformedField spec.mu spec.Isp spec.g0
        (stateOfComponents (r t) (v t) (Real.log (m t)))
        (controlOfComponents (T t / m t) (alpha t))) t ∧
    0 ≤ T t / m t ∧ T t / m t ≤ logMassThrustBound spec.tMax (Real.log (m t)) := by
  have hm_deriv := htraj.mass_hasDerivAt t ht
  have hm_pos := htraj.mass_pos t ht
  have hm_ev : ∀ᶠ s in nhds t, 0 < m s :=
    (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) t).eventually_lt
      hm_deriv.continuousAt hm_pos
  refine ⟨(hasDerivAt_physical_iff_transformed hadm.isp_pos hadm.g0_pos hm_ev).mp
      ⟨htraj.pos_hasDerivAt t ht, htraj.vel_hasDerivAt t ht, hm_deriv⟩,
    div_nonneg (htraj.thrust_nonneg t ht) hm_pos.le, ?_⟩
  rw [logMassThrustBound_apply, Real.exp_neg, Real.exp_log hm_pos, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (htraj.thrust_le_tMax t ht) hm_pos.le

/-- Equivalence of the physical thrust constraint $0 \le T \le T_{\max}$ and the transformed
constraint $0 \le T/m \le T_{\max} e^{-\ln m}$ for $m > 0$ (Eqs. 1e and 3). -/
theorem thrustBound_iff_logMassThrustBound {tMax m T : ℝ} (hm : 0 < m) :
    (0 ≤ T ∧ T ≤ tMax) ↔ (0 ≤ T / m ∧ T / m ≤ logMassThrustBound tMax (Real.log m)) := by
  rw [logMassThrustBound_apply, Real.exp_neg, Real.exp_log hm, ← div_eq_mul_inv]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨div_nonneg h0 hm.le, div_le_div_of_nonneg_right h1 hm.le⟩,
    fun ⟨h0, h1⟩ ↦ ⟨(div_nonneg_iff.mp h0).elim (·.1) (fun h ↦ by linarith),
      (div_le_div_iff_of_pos_right hm).mp h1⟩⟩

/-- Minimizing `-Real.log (mf x)` over any feasible set on which `mf > 0` is equivalent to
minimizing `-mf x` (monotone objective equivalence between Eq. 1a and Eq. 4a). -/
theorem isMinOn_neg_mass_iff_neg_logMass {α : Type*} {mf : α → ℝ} {s : Set α} {x₀ : α}
    (hpos : ∀ x ∈ s, 0 < mf x) (hx₀ : 0 < mf x₀) :
    IsMinOn (fun x ↦ -Real.log (mf x)) s x₀ ↔ IsMinOn (fun x ↦ -mf x) s x₀ := by
  have hanti : StrictAnti fun y : ℝ ↦ -y := fun _ _ h ↦ neg_lt_neg h
  exact (isMinOn_comp_iff_of_strictAnti hanti).trans
    ((isMaxOn_comp_iff_of_strictMonoOn Real.strictMonoOn_log (fun _ hx ↦ hpos _ hx) hx₀).trans
      (isMinOn_comp_iff_of_strictAnti hanti).symm)

end TransformedDynamics

/-! ### 3. Exact Fréchet Jacobians $A(\bar{\mathbf{x}})$ and $B(\bar{\mathbf{u}})$ -/

section Jacobians

/-- $2 \times 2$ gravitational acceleration Jacobian block
$-\mu \left(\frac{I_2}{\|\bar{\mathbf{r}}\|^3} -
\frac{3 \bar{\mathbf{r}} \bar{\mathbf{r}}^T}{\|\bar{\mathbf{r}}\|^5}\right)$. -/
noncomputable def gravityJacobian (mu : ℝ) (rBar : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    -mu * ((if i = j then 1 else 0) / l2Norm rBar ^ 3 - 3 * (rBar i * rBar j) / l2Norm rBar ^ 5)
lemma gravityJacobian_def (mu : ℝ) (rBar : Fin 2 → ℝ) :
    gravityJacobian mu rBar = Matrix.of fun i j ↦
      -mu * ((if i = j then 1 else 0) / l2Norm rBar ^ 3 -
        3 * (rBar i * rBar j) / l2Norm rBar ^ 5) := rfl
@[simp, grind =] lemma gravityJacobian_apply (mu : ℝ) (rBar : Fin 2 → ℝ) (i j : Fin 2) :
    gravityJacobian mu rBar i j =
      -mu * ((if i = j then 1 else 0) / l2Norm rBar ^ 3 -
        3 * (rBar i * rBar j) / l2Norm rBar ^ 5) := rfl

/-- Symmetry of the gravitational Jacobian block `gravityJacobian mu rBar`. -/
theorem gravityJacobian_isSymm (mu : ℝ) (rBar : Fin 2 → ℝ) : (gravityJacobian mu rBar).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gravityJacobian_apply, eq_comm, mul_comm (rBar j)]

/-- Action of `gravityJacobian mu rBar` on a displacement `dr : Fin 2 → ℝ`. -/
theorem gravityJacobian_mulVec (mu : ℝ) (rBar dr : Fin 2 → ℝ) (i : Fin 2) :
    (gravityJacobian mu rBar *ᵥ dr) i = -mu * (dr i / l2Norm rBar ^ 3 -
      3 * (rBar 0 * dr 0 + rBar 1 * dr 1) * rBar i / l2Norm rBar ^ 5) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp <;> ring

/-- $5 \times 5$ state Jacobian $A(\bar{\mathbf{x}}) =
\partial \mathbf{f} / \partial \mathbf{x} \big|_{\bar{\mathbf{x}}}$ from Section 2.1. -/
noncomputable def stateJacobian (mu : ℝ) (xBar : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < 2 then (if i.1 + 2 = j.1 then 1 else 0)
    else if hi2 : i.1 < 4 then (if hj : j.1 < 2 then
      gravityJacobian mu (vecPos xBar) ⟨i.1 - 2, by omega⟩ ⟨j.1, hj⟩ else 0) else 0

lemma stateJacobian_def (mu : ℝ) (xBar : Fin 5 → ℝ) :
    stateJacobian mu xBar = Matrix.of fun i j ↦
      if hi : i.1 < 2 then (if i.1 + 2 = j.1 then 1 else 0)
      else if hi2 : i.1 < 4 then (if hj : j.1 < 2 then
        gravityJacobian mu (vecPos xBar) ⟨i.1 - 2, by omega⟩ ⟨j.1, hj⟩ else 0) else 0 := rfl
@[simp, grind =] lemma stateJacobian_apply (mu : ℝ) (xBar : Fin 5 → ℝ) (i j : Fin 5) :
    stateJacobian mu xBar i j = if hi : i.1 < 2 then (if i.1 + 2 = j.1 then 1 else 0)
      else if hi2 : i.1 < 4 then (if hj : j.1 < 2 then
        gravityJacobian mu (vecPos xBar) ⟨i.1 - 2, by omega⟩ ⟨j.1, hj⟩ else 0) else 0 := rfl

/-- Block decomposition of `stateJacobian mu xBar *ᵥ dx`. -/
theorem stateJacobian_mulVec (mu : ℝ) (xBar dx : Fin 5 → ℝ) :
    stateJacobian mu xBar *ᵥ dx =
      stateOfComponents (vecVel dx) (gravityJacobian mu (vecPos xBar) *ᵥ vecPos dx) 0 := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;>
    simp [stateJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- $5 \times 2$ control Jacobian $B(\bar{\mathbf{u}}) =
\partial \mathbf{f} / \partial \mathbf{u} \big|_{\bar{\mathbf{u}}}$ from Section 2.1. -/
noncomputable def controlJacobian (Isp g0 : ℝ) (uBar : Fin 2 → ℝ) : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 2 ∧ j.1 = 0 then Real.cos (controlAlpha uBar)
    else if i.1 = 2 ∧ j.1 = 1 then -(controlGamma uBar * Real.sin (controlAlpha uBar))
    else if i.1 = 3 ∧ j.1 = 0 then Real.sin (controlAlpha uBar)
    else if i.1 = 3 ∧ j.1 = 1 then controlGamma uBar * Real.cos (controlAlpha uBar)
    else if i.1 = 4 ∧ j.1 = 0 then -(1 / (Isp * g0)) else 0

lemma controlJacobian_def (Isp g0 : ℝ) (uBar : Fin 2 → ℝ) :
    controlJacobian Isp g0 uBar = Matrix.of fun i j ↦
      if i.1 = 2 ∧ j.1 = 0 then Real.cos (controlAlpha uBar)
      else if i.1 = 2 ∧ j.1 = 1 then -(controlGamma uBar * Real.sin (controlAlpha uBar))
      else if i.1 = 3 ∧ j.1 = 0 then Real.sin (controlAlpha uBar)
      else if i.1 = 3 ∧ j.1 = 1 then controlGamma uBar * Real.cos (controlAlpha uBar)
      else if i.1 = 4 ∧ j.1 = 0 then -(1 / (Isp * g0)) else 0 := rfl
@[simp, grind =] lemma controlJacobian_apply (Isp g0 : ℝ) (uBar : Fin 2 → ℝ) (i : Fin 5)
    (j : Fin 2) :
    controlJacobian Isp g0 uBar i j = if i.1 = 2 ∧ j.1 = 0 then Real.cos (controlAlpha uBar)
      else if i.1 = 2 ∧ j.1 = 1 then -(controlGamma uBar * Real.sin (controlAlpha uBar))
      else if i.1 = 3 ∧ j.1 = 0 then Real.sin (controlAlpha uBar)
      else if i.1 = 3 ∧ j.1 = 1 then controlGamma uBar * Real.cos (controlAlpha uBar)
      else if i.1 = 4 ∧ j.1 = 0 then -(1 / (Isp * g0)) else 0 := rfl

/-- Componentwise expansion of `controlJacobian Isp g0 uBar *ᵥ du`. -/
theorem controlJacobian_mulVec (Isp g0 : ℝ) (uBar du : Fin 2 → ℝ) :
    controlJacobian Isp g0 uBar *ᵥ du = stateOfComponents 0
      ![Real.cos (controlAlpha uBar) * du 0 -
          controlGamma uBar * Real.sin (controlAlpha uBar) * du 1,
        Real.sin (controlAlpha uBar) * du 0 +
          controlGamma uBar * Real.cos (controlAlpha uBar) * du 1]
      (-(du 0 / (Isp * g0))) := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [controlJacobian_apply] <;> ring

private noncomputable def stateCoordProj (i : Fin 5) :
    ((Fin 5 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) (Fin 2 → ℝ))
private lemma stateCoordProj_apply (i : Fin 5) (p : (Fin 5 → ℝ) × (Fin 2 → ℝ)) :
    stateCoordProj i p = p.1 i := rfl

private noncomputable def controlCoordProj (j : Fin 2) :
    ((Fin 5 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) (Fin 2 → ℝ))
private lemma controlCoordProj_apply (j : Fin 2) (p : (Fin 5 → ℝ) × (Fin 2 → ℝ)) :
    controlCoordProj j p = p.2 j := rfl

private lemma hasFDerivAt_l2Norm_pos (xBar : Fin 5 → ℝ) (uBar : Fin 2 → ℝ) (hr : vecPos xBar ≠ 0) :
    HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ l2Norm (vecPos p.1))
      ((1 / l2Norm (vecPos xBar)) • (xBar 0 • stateCoordProj 0 + xBar 1 • stateCoordProj 1))
      (xBar, uBar) := by
  have hr_pos : 0 < l2Norm (vecPos xBar) :=
    (l2Norm_nonneg _).lt_of_ne' (mt l2Norm_eq_zero_iff.mp hr)
  have hsq_pos : 0 < l2NormSq (vecPos xBar) := by rw [← sq_l2Norm]; exact sq_pos_of_pos hr_pos
  have h0 : HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0 ^ 2)
      ((2 * xBar 0) • stateCoordProj 0) (xBar, uBar) :=
    (((stateCoordProj 0).hasFDerivAt (x := (xBar, uBar))).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ by simp [stateCoordProj_apply, smul_eq_mul])
  have h1 : HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1 ^ 2)
      ((2 * xBar 1) • stateCoordProj 1) (xBar, uBar) :=
    (((stateCoordProj 1).hasFDerivAt (x := (xBar, uBar))).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ by simp [stateCoordProj_apply, smul_eq_mul])
  have hsum : HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0 ^ 2 + p.1 1 ^ 2)
      ((2 * xBar 0) • stateCoordProj 0 + (2 * xBar 1) • stateCoordProj 1) (xBar, uBar) :=
    h0.add h1
  have hsq_bar : xBar 0 ^ 2 + xBar 1 ^ 2 = l2NormSq (vecPos xBar) := by
    rw [l2NormSq_fin_two, vecPos_zero, vecPos_one]
  have hsqrt := (Real.hasDerivAt_sqrt (hsq_bar.symm ▸ hsq_pos.ne')).comp_hasFDerivAt
    (xBar, uBar) hsum
  have hnorm_eq : (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ l2Norm (vecPos p.1)) =
      (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)) := by
    ext p; rw [l2Norm_def, l2NormSq_fin_two, vecPos_zero, vecPos_one]
  rw [hnorm_eq]
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_)
  rw [hsq_bar, ← l2Norm_def]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    stateCoordProj_apply]
  field_simp [hr_pos.ne']

private lemma hasFDerivAt_gravity_coord (mu : ℝ) (xBar : Fin 5 → ℝ) (uBar : Fin 2 → ℝ)
    (hr : vecPos xBar ≠ 0) (k : Fin 5) :
    HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ -(mu / l2Norm (vecPos p.1) ^ 3) * p.1 k)
      ((-mu / l2Norm (vecPos xBar) ^ 3) • stateCoordProj k +
        (3 * mu * xBar k / l2Norm (vecPos xBar) ^ 5) •
          (xBar 0 • stateCoordProj 0 + xBar 1 • stateCoordProj 1))
      (xBar, uBar) := by
  have hr_pos : 0 < l2Norm (vecPos xBar) :=
    (l2Norm_nonneg _).lt_of_ne' (mt l2Norm_eq_zero_iff.mp hr)
  have hcube : HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ l2Norm (vecPos p.1) ^ 3)
      ((3 * l2Norm (vecPos xBar)) • (xBar 0 • stateCoordProj 0 + xBar 1 • stateCoordProj 1))
      (xBar, uBar) := by
    refine ((hasFDerivAt_l2Norm_pos xBar uBar hr).pow 3).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_)
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      stateCoordProj_apply, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hr_pos.ne']
  have hinv := (hasDerivAt_inv (pow_ne_zero 3 hr_pos.ne')).comp_hasFDerivAt (xBar, uBar) hcube
  have hnum := ((stateCoordProj k).hasFDerivAt (x := (xBar, uBar))).const_mul (-mu)
  have hfun_eq :
      (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ -(mu / l2Norm (vecPos p.1) ^ 3) * p.1 k) =
      (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ (-mu * p.1 k) * (l2Norm (vecPos p.1) ^ 3)⁻¹) := by
    ext p; ring
  rw [hfun_eq]
  refine (hnum.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_)
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, Function.comp_apply,
    smul_eq_mul, stateCoordProj_apply]
  field_simp [hr_pos.ne']; ring

/-- **Exact Fréchet Jacobian theorem**: at any `(xBar, uBar)` with `vecPos xBar ≠ 0` and
`Isp * g0 ≠ 0`, `transformedField mu Isp g0` has total Fréchet derivative given by the block
matrices `stateJacobian mu xBar` and `controlJacobian Isp g0 uBar`. -/
theorem hasFDerivAt_transformedField (mu Isp g0 : ℝ) (xBar : Fin 5 → ℝ) (uBar : Fin 2 → ℝ)
    (hr : vecPos xBar ≠ 0) (hIspg0 : Isp * g0 ≠ 0) :
    HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2)
      ((stateJacobian mu xBar).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) (Fin 2 → ℝ)) +
        (controlJacobian Isp g0 uBar).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) (Fin 2 → ℝ)))
      (xBar, uBar) := by
  let L : ((Fin 5 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 5 → ℝ) :=
    (stateJacobian mu xBar).mulVecLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) (Fin 2 → ℝ)) +
      (controlJacobian Isp g0 uBar).mulVecLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) (Fin 2 → ℝ))
  have hL (i : Fin 5) (dx : Fin 5 → ℝ) (du : Fin 2 → ℝ) :
      ((ContinuousLinearMap.proj i).comp L) (dx, du) =
        (stateJacobian mu xBar *ᵥ dx + controlJacobian Isp g0 uBar *ᵥ du) i := rfl
  change HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2)
    L (xBar, uBar)
  rw [hasFDerivAt_pi']
  intro i; fin_cases i
  · change HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 0)
      ((ContinuousLinearMap.proj 0).comp L) (xBar, uBar)
    refine ((stateCoordProj 2).hasFDerivAt (x := (xBar, uBar))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ by
        rw [hL]; simp [stateJacobian_mulVec, controlJacobian_mulVec, stateCoordProj_apply])
  · change HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 1)
      ((ContinuousLinearMap.proj 1).comp L) (xBar, uBar)
    refine ((stateCoordProj 3).hasFDerivAt (x := (xBar, uBar))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ by
        rw [hL]; simp [stateJacobian_mulVec, controlJacobian_mulVec, stateCoordProj_apply])
  · change HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 2)
      ((ContinuousLinearMap.proj 2).comp L) (xBar, uBar)
    have hcos_comp := (Real.hasDerivAt_cos (uBar 1)).comp_hasFDerivAt (xBar, uBar)
      ((controlCoordProj 1).hasFDerivAt (x := (xBar, uBar)))
    have hcos : HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ Real.cos (p.2 1))
        ((-Real.sin (uBar 1)) • controlCoordProj 1) (xBar, uBar) := hcos_comp
    have hsum := (hasFDerivAt_gravity_coord mu xBar uBar hr 0).add
      (((controlCoordProj 0).hasFDerivAt (x := (xBar, uBar))).mul hcos)
    rw [show (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 2) =
        fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦
          -(mu / l2Norm (vecPos p.1) ^ 3) * p.1 0 + p.2 0 * Real.cos (p.2 1) by
      ext p; simp [transformedField_two, controlGamma_def, controlAlpha_def]]
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_)
    rw [hL]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      stateCoordProj_apply, controlCoordProj_apply, stateJacobian_mulVec, controlJacobian_mulVec,
      stateOfComponents_two, controlGamma_def, controlAlpha_def, Matrix.cons_val_zero,
      gravityJacobian_mulVec mu (vecPos xBar) (vecPos dx) 0, vecPos_zero, vecPos_one]
    ring
  · change HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 3)
      ((ContinuousLinearMap.proj 3).comp L) (xBar, uBar)
    have hsin_comp := (Real.hasDerivAt_sin (uBar 1)).comp_hasFDerivAt (xBar, uBar)
      ((controlCoordProj 1).hasFDerivAt (x := (xBar, uBar)))
    have hsin : HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ Real.sin (p.2 1))
        ((Real.cos (uBar 1)) • controlCoordProj 1) (xBar, uBar) := hsin_comp
    have hsum := (hasFDerivAt_gravity_coord mu xBar uBar hr 1).add
      (((controlCoordProj 0).hasFDerivAt (x := (xBar, uBar))).mul hsin)
    rw [show (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 3) =
        fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦
          -(mu / l2Norm (vecPos p.1) ^ 3) * p.1 1 + p.2 0 * Real.sin (p.2 1) by
      ext p; simp [transformedField_three, controlGamma_def, controlAlpha_def]]
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_)
    rw [hL]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      stateCoordProj_apply, controlCoordProj_apply, stateJacobian_mulVec, controlJacobian_mulVec,
      stateOfComponents_three, controlGamma_def, controlAlpha_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, gravityJacobian_mulVec mu (vecPos xBar) (vecPos dx) 1,
      vecPos_zero, vecPos_one]
    ring
  · change HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 4)
      ((ContinuousLinearMap.proj 4).comp L) (xBar, uBar)
    have h := (((hasDerivAt_id (uBar 0)).neg).div (hasDerivAt_const (uBar 0) (Isp * g0))
      hIspg0).comp_hasFDerivAt (xBar, uBar) ((controlCoordProj 0).hasFDerivAt (x := (xBar, uBar)))
    rw [show (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2 4) =
        (fun s : ℝ ↦ (-s) / (Isp * g0)) ∘ controlCoordProj 0 by
      ext p; simp [transformedField_four, controlGamma_def, controlCoordProj_apply, neg_div]]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, du⟩ ↦ ?_)
    rw [hL]
    simp only [FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, controlCoordProj_apply,
      stateJacobian_mulVec, controlJacobian_mulVec, stateOfComponents_four]
    field_simp [left_ne_zero_of_mul hIspg0, right_ne_zero_of_mul hIspg0]; ring

/-- Explicit matrix-vector evaluation of the Fréchet derivative of `transformedField` at
`(xBar, uBar)`. -/
theorem fderiv_transformedField_apply (mu Isp g0 : ℝ) (xBar : Fin 5 → ℝ) (uBar : Fin 2 → ℝ)
    (hr : vecPos xBar ≠ 0) (hIspg0 : Isp * g0 ≠ 0) (dx : Fin 5 → ℝ) (du : Fin 2 → ℝ) :
    fderiv ℝ (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦ transformedField mu Isp g0 p.1 p.2)
        (xBar, uBar) (dx, du) =
      stateJacobian mu xBar *ᵥ dx + controlJacobian Isp g0 uBar *ᵥ du := by
  rw [(hasFDerivAt_transformedField mu Isp g0 xBar uBar hr hIspg0).fderiv]; rfl

end Jacobians

/-! ### 4. Convexified continuous-time subproblem (Section 2.1, Eqs. 4a–4e) -/

section ConvexifiedSubproblem

/-- First-order linearized dynamics with virtual control $\boldsymbol{\nu}$ from Eq. (4b):
$\mathbf{f}(\bar{\mathbf{x}}, \bar{\mathbf{u}}) + A(\bar{\mathbf{x}})(\mathbf{x} - \bar{\mathbf{x}})
+ B(\bar{\mathbf{u}})(\mathbf{u} - \bar{\mathbf{u}}) + \boldsymbol{\nu}$. -/
noncomputable def linearizedTransformedField (mu Isp g0 : ℝ)
    (xBar x : Fin 5 → ℝ) (uBar u : Fin 2 → ℝ) (nu : Fin 5 → ℝ) : Fin 5 → ℝ :=
  transformedField mu Isp g0 xBar uBar + stateJacobian mu xBar *ᵥ (x - xBar) +
    controlJacobian Isp g0 uBar *ᵥ (u - uBar) + nu

lemma linearizedTransformedField_def (mu Isp g0 : ℝ)
    (xBar x : Fin 5 → ℝ) (uBar u : Fin 2 → ℝ) (nu : Fin 5 → ℝ) :
    linearizedTransformedField mu Isp g0 xBar x uBar u nu =
      transformedField mu Isp g0 xBar uBar + stateJacobian mu xBar *ᵥ (x - xBar) +
        controlJacobian Isp g0 uBar *ᵥ (u - uBar) + nu := rfl
@[simp, grind =] lemma linearizedTransformedField_apply (mu Isp g0 : ℝ)
    (xBar x : Fin 5 → ℝ) (uBar u : Fin 2 → ℝ) (nu : Fin 5 → ℝ) (i : Fin 5) :
    linearizedTransformedField mu Isp g0 xBar x uBar u nu i =
      transformedField mu Isp g0 xBar uBar i + (stateJacobian mu xBar *ᵥ (x - xBar)) i +
        (controlJacobian Isp g0 uBar *ᵥ (u - uBar)) i + nu i := rfl

/-- Evaluating `linearizedTransformedField` at `(xBar, uBar)` with `nu = 0` recovers
`transformedField`. -/
@[simp, grind =] theorem linearizedTransformedField_self (mu Isp g0 : ℝ)
    (xBar : Fin 5 → ℝ) (uBar : Fin 2 → ℝ) :
    linearizedTransformedField mu Isp g0 xBar xBar uBar uBar 0 =
      transformedField mu Isp g0 xBar uBar := by simp [linearizedTransformedField_def]

/-- Affine rearrangement of `linearizedTransformedField` separating $A \mathbf{x} + B \mathbf{u}$
from $\mathbf{f}(\bar{\mathbf{x}}, \bar{\mathbf{u}}) - A \bar{\mathbf{x}} - B \bar{\mathbf{u}}$. -/
theorem linearizedTransformedField_eq_affine (mu Isp g0 : ℝ)
    (xBar x : Fin 5 → ℝ) (uBar u : Fin 2 → ℝ) (nu : Fin 5 → ℝ) :
    linearizedTransformedField mu Isp g0 xBar x uBar u nu =
      stateJacobian mu xBar *ᵥ x + controlJacobian Isp g0 uBar *ᵥ u +
        (transformedField mu Isp g0 xBar uBar -
          stateJacobian mu xBar *ᵥ xBar - controlJacobian Isp g0 uBar *ᵥ uBar) + nu := by
  rw [linearizedTransformedField_def, Matrix.mulVec_sub, Matrix.mulVec_sub]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Linearized thrust upper bound $T_{\max} e^{-\bar{w}}(1 - w + \bar{w})$ from Eq. (4e). -/
noncomputable def linearizedThrustUpper (tMax wBar w : ℝ) : ℝ :=
  tMax * Real.exp (-wBar) * (1 - w + wBar)
lemma linearizedThrustUpper_def (tMax wBar w : ℝ) :
    linearizedThrustUpper tMax wBar w = tMax * Real.exp (-wBar) * (1 - w + wBar) := rfl
@[simp, grind =] lemma linearizedThrustUpper_apply (tMax wBar w : ℝ) :
    linearizedThrustUpper tMax wBar w = tMax * Real.exp (-wBar) * (1 - w + wBar) := rfl

/-- At `w = wBar`, `linearizedThrustUpper` matches `logMassThrustBound`. -/
theorem linearizedThrustUpper_self (tMax wBar : ℝ) :
    linearizedThrustUpper tMax wBar wBar = logMassThrustBound tMax wBar := by
  simp [linearizedThrustUpper_apply, logMassThrustBound_apply]

/-- Convexity lower bound: for `0 ≤ tMax`, `linearizedThrustUpper ≤ logMassThrustBound`. -/
theorem linearizedThrustUpper_le_logMassThrustBound {tMax wBar w : ℝ} (ht : 0 ≤ tMax) :
    linearizedThrustUpper tMax wBar w ≤ logMassThrustBound tMax w := by
  rw [linearizedThrustUpper_apply, logMassThrustBound_apply]
  have hexp : Real.exp (-w) = Real.exp (-wBar) * Real.exp (wBar - w) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (wBar - w)])
    (mul_nonneg ht (Real.exp_pos _).le)

/-- Strict convexity equality characterization: for `0 < tMax`, `linearizedThrustUpper` equals
`logMassThrustBound` iff `w = wBar`. -/
theorem linearizedThrustUpper_eq_logMassThrustBound_iff {tMax wBar w : ℝ} (ht : 0 < tMax) :
    linearizedThrustUpper tMax wBar w = logMassThrustBound tMax w ↔ w = wBar := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact linearizedThrustUpper_self tMax w⟩
  rw [linearizedThrustUpper_apply, logMassThrustBound_apply] at heq
  have hexp : Real.exp (-w) = Real.exp (-wBar) * Real.exp (wBar - w) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc] at heq
  have hlin_exp : (wBar - w) + 1 = Real.exp (wBar - w) := by
    linarith [mul_left_cancel₀ (mul_pos ht (Real.exp_pos _)).ne' heq]
  by_contra hne
  exact (Real.add_one_lt_exp (sub_ne_zero.mpr (Ne.symm hne))).ne hlin_exp

/-- Any `gamma ≤ linearizedThrustUpper` satisfies `gamma ≤ logMassThrustBound`. -/
theorem le_logMassThrustBound_of_le_linearizedThrustUpper {tMax wBar w gamma : ℝ}
    (ht : 0 ≤ tMax) (hlin : gamma ≤ linearizedThrustUpper tMax wBar w) :
    gamma ≤ logMassThrustBound tMax w :=
  hlin.trans (linearizedThrustUpper_le_logMassThrustBound ht)

/-- Continuous-time convexified SCP objective functional from Eq. (4a):
$-w(t_f) + \int_{t_0}^{t_f} \kappa \|\boldsymbol{\nu}(t)\|_1\,\mathrm{d}t +
\int_{t_0}^{t_f} \theta \max(0, \eta(t))\,\mathrm{d}t$. -/
noncomputable def continuousConvexCost (kappa theta t0 tf wTf : ℝ)
    (nu : ℝ → Fin 5 → ℝ) (eta : ℝ → ℝ) : ℝ :=
  -wTf + (∫ t in t0..tf, kappa * l1Norm (nu t)) + (∫ t in t0..tf, theta * max 0 (eta t))
lemma continuousConvexCost_def (kappa theta t0 tf wTf : ℝ) (nu : ℝ → Fin 5 → ℝ) (eta : ℝ → ℝ) :
    continuousConvexCost kappa theta t0 tf wTf nu eta =
      -wTf + (∫ t in t0..tf, kappa * l1Norm (nu t)) + (∫ t in t0..tf, theta * max 0 (eta t)) :=
  rfl
@[simp, grind =] lemma continuousConvexCost_apply (kappa theta t0 tf wTf : ℝ)
    (nu : ℝ → Fin 5 → ℝ) (eta : ℝ → ℝ) :
    continuousConvexCost kappa theta t0 tf wTf nu eta =
      -wTf + (∫ t in t0..tf, kappa * l1Norm (nu t)) + (∫ t in t0..tf, theta * max 0 (eta t)) :=
  rfl

/-- When `nu = 0` and `eta ≤ 0` on `[t0, tf]`, `continuousConvexCost` reduces to `-wTf`. -/
theorem continuousConvexCost_zero_virtual (kappa theta t0 tf wTf : ℝ)
    (ht : t0 ≤ tf) {eta : ℝ → ℝ} (heta : ∀ t ∈ Set.Icc t0 tf, eta t ≤ 0) :
    continuousConvexCost kappa theta t0 tf wTf (fun _ ↦ 0) eta = -wTf := by
  rw [continuousConvexCost_apply]
  have h1 : (∫ _ in t0..tf, kappa * l1Norm (0 : Fin 5 → ℝ)) = 0 := by simp
  have h2 : (∫ t in t0..tf, theta * max 0 (eta t)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht' ↦ ?_),
      intervalIntegral.integral_zero]
    rw [Set.uIoc_of_le ht] at ht'; simp [max_eq_left (heta t (Set.Ioc_subset_Icc_self ht'))]
  rw [h1, h2, add_zero, add_zero]

/-- Monotonicity of `continuousConvexCost` in terminal log-mass and penalties on `[t0, tf]`. -/
theorem continuousConvexCost_mono {kappa theta t0 tf wTf₁ wTf₂ : ℝ}
    {nu₁ nu₂ : ℝ → Fin 5 → ℝ} {eta₁ eta₂ : ℝ → ℝ}
    (ht : t0 ≤ tf) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta) (hw : wTf₂ ≤ wTf₁)
    (hnu : ∀ t ∈ Set.Icc t0 tf, l1Norm (nu₁ t) ≤ l1Norm (nu₂ t))
    (heta : ∀ t ∈ Set.Icc t0 tf, eta₁ t ≤ eta₂ t)
    (hnu₁ : IntervalIntegrable (fun t ↦ kappa * l1Norm (nu₁ t)) MeasureTheory.volume t0 tf)
    (hnu₂ : IntervalIntegrable (fun t ↦ kappa * l1Norm (nu₂ t)) MeasureTheory.volume t0 tf)
    (heta₁ : IntervalIntegrable (fun t ↦ theta * max 0 (eta₁ t)) MeasureTheory.volume t0 tf)
    (heta₂ : IntervalIntegrable (fun t ↦ theta * max 0 (eta₂ t)) MeasureTheory.volume t0 tf) :
    continuousConvexCost kappa theta t0 tf wTf₁ nu₁ eta₁ ≤
      continuousConvexCost kappa theta t0 tf wTf₂ nu₂ eta₂ := by
  rw [continuousConvexCost_apply, continuousConvexCost_apply]
  have h1 := intervalIntegral.integral_mono_on ht hnu₁ hnu₂ fun t ht' ↦
    mul_le_mul_of_nonneg_left (hnu t ht') hkappa
  have h2 := intervalIntegral.integral_mono_on ht heta₁ heta₂ fun t ht' ↦
    mul_le_mul_of_nonneg_left (max_le_max_left 0 (heta t ht')) htheta
  linarith

/-- For `t0 ≤ tf`, `0 ≤ kappa`, `0 ≤ theta`, and interval-integrable penalties, `-wTf`
lower-bounds `continuousConvexCost`. -/
theorem neg_wTf_le_continuousConvexCost {kappa theta t0 tf wTf : ℝ}
    {nu : ℝ → Fin 5 → ℝ} {eta : ℝ → ℝ}
    (ht : t0 ≤ tf) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hnu_int : IntervalIntegrable (fun t ↦ kappa * l1Norm (nu t)) MeasureTheory.volume t0 tf)
    (heta_int : IntervalIntegrable (fun t ↦ theta * max 0 (eta t)) MeasureTheory.volume t0 tf) :
    -wTf ≤ continuousConvexCost kappa theta t0 tf wTf nu eta := by
  have h0 : continuousConvexCost kappa theta t0 tf wTf (fun _ ↦ 0) (fun _ ↦ 0) = -wTf :=
    continuousConvexCost_zero_virtual kappa theta t0 tf wTf ht fun _ _ ↦ le_rfl
  have hmax : continuousConvexCost kappa theta t0 tf wTf nu (fun t ↦ max 0 (eta t)) =
      continuousConvexCost kappa theta t0 tf wTf nu eta := by simp [continuousConvexCost_apply]
  have heta_max : IntervalIntegrable (fun t ↦ theta * max 0 (max 0 (eta t)))
      MeasureTheory.volume t0 tf := by simpa [max_assoc] using heta_int
  rw [← h0, ← hmax]
  exact continuousConvexCost_mono ht hkappa htheta le_rfl
    (fun _ _ ↦ by simp [l1Norm_nonneg]) (fun t _ ↦ le_max_left 0 (eta t))
    intervalIntegrable_const hnu_int intervalIntegrable_const heta_max

end ConvexifiedSubproblem

/-! ### 5. Concrete Earth–Mars Jacobian verification -/

section EarthMarsBenchmark

private lemma earthMars_r0 : earthMarsTransferSpec.r0 = ![1.496e11, 0] := rfl

/-- Explicit diagonal gravitational Jacobian
$\mathrm{diag}(2\mu/R_0^3, -\mu/R_0^3)$ at `initState earthMarsTransferSpec`
($R_0 = 1.496 \times 10^{11}\,\mathrm{m}$). -/
theorem gravityJacobian_earthMars_initState :
    gravityJacobian earthMarsTransferSpec.mu (vecPos (initState earthMarsTransferSpec)) =
      Matrix.diagonal ![2 * earthMarsTransferSpec.mu / (1.496e11 : ℝ) ^ 3,
        -(earthMarsTransferSpec.mu / (1.496e11 : ℝ) ^ 3)] := by
  rw [vecPos_initState, earthMars_r0]
  have hnorm : l2Norm (![(1.496e11 : ℝ), 0]) = 1.496e11 := by
    rw [l2Norm_def, l2NormSq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> simp [gravityJacobian_apply, hnorm] <;> ring

/-- The transformed low-thrust vector field is Fréchet differentiable at
`(initState earthMarsTransferSpec, uBar)` for every scaled control `uBar : Fin 2 → ℝ`, with
exact derivative given by `stateJacobian` and `controlJacobian`. -/
theorem hasFDerivAt_transformedField_earthMars_initState (uBar : Fin 2 → ℝ) :
    HasFDerivAt (fun p : (Fin 5 → ℝ) × (Fin 2 → ℝ) ↦
        transformedField earthMarsTransferSpec.mu earthMarsTransferSpec.Isp
          earthMarsTransferSpec.g0 p.1 p.2)
      (((stateJacobian earthMarsTransferSpec.mu
            (initState earthMarsTransferSpec)).mulVecLin.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) (Fin 2 → ℝ)) +
        ((controlJacobian earthMarsTransferSpec.Isp
            earthMarsTransferSpec.g0 uBar).mulVecLin.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) (Fin 2 → ℝ)))
      (initState earthMarsTransferSpec, uBar) := by
  have hadm := isAdmissibleTransferSpec_earthMars
  exact hasFDerivAt_transformedField earthMarsTransferSpec.mu earthMarsTransferSpec.Isp
    earthMarsTransferSpec.g0 (initState earthMarsTransferSpec) uBar
    (by rw [vecPos_initState]; exact hadm.r0_ne_zero) hadm.isp_mul_g0_pos.ne'

end EarthMarsBenchmark

end Papers.arxiv_2609_00861
