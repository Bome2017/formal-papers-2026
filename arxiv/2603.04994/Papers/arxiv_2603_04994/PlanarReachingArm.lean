module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_04994.ControlRiccatiAndTrace
public import Papers.arxiv_2603_04994.ProblemFormulation
public import Papers.arxiv_2603_04994.StatisticalLinearizationMain

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Link Six-Muscle Planar Reaching Arm Model and Tracking Cost Equivalence

This module formalizes the 2-degree-of-freedom, 6-muscle Katayama–Kawato planar reaching arm
model, its 12-dimensional partially observed stochastic differential equation, its passive joint
and Cartesian endpoint stiffnesses, and the exact equivalence between its minimum-jerk trajectory
tracking objective and a regular quadratic Bolza cost under standard Lean axioms:

1. **Biomechanical and Sensorimotor Parameters**:
   `PlanarArmParams`, `PlanarArmParams.IsPhysical`, and canonical parameter realizations
   `planarArmDefaultParams` for null-field (NF) and divergent-force-field (DF) conditions with
   and without visual feedback.
2. **Forward Kinematics and 2-DOF Rigid-Body Dynamics**:
   Endpoint position `planarArmEndpoint`, Jacobian `planarArmJacobian`, inertia matrix
   `planarArmInertia` (`isSymm_planarArmInertia`, `posDef_planarArmInertia`), Coriolis matrix
   `planarArmCoriolis` (passivity skew-symmetry of $\dot{\mathcal{M}} - 2\mathcal{C}$), and
   environmental force-field torque `planarArmExternalTorque`.
3. **Six-Muscle Katayama–Kawato Actuators and Stiffness**:
   Moment arm matrix `planarArmMomentArm`, muscle forces `planarArmMuscleForce`, joint torques
   `planarArmMuscleTorque`, passive joint stiffness $-\partial \tau_m / \partial q = M^\top K(a) M$
   (`planarArmJointStiffness`), and lateral Cartesian endpoint stiffness
   `planarArmLateralEndpointStiffness`.
4. **12-Dimensional Partially Observed SDE**:
   State $x = (q_1, q_2, \dot{q}_1, \dot{q}_2, a_1, \dots, a_6, z_1, z_2) \in \mathbb{R}^{12}$,
   control $u \in \mathbb{R}^6$, observations $y = z \in \mathbb{R}^2$, and 8-dimensional process
   noise (`planarArmSDE : PartiallyObservedSDE 12 6 2 8`), observation diffusion invertibility
   (`isInvertibleObsDiff_planarArmSDE`), and augmented state dimension $n(n + 2) = 168$
   (`planarArm_augmented_dim`).
5. **Minimum-Jerk Tracking Cost Equivalence**:
   Non-homogeneous quadratic Bolza cost `planarArmTrackingCost`, regularity Hypothesis $(H)$
   (`planarArmTrackingCost_isRegularOn`), and exact path-cost equivalence up to a
   control-independent reference constant (`planarArmTrackingCost_pathCost_add_ref_eq`).

## Main declarations

* `Papers.«arxiv-2603.04994».PlanarArmParams`,
  `Papers.«arxiv-2603.04994».PlanarArmParams.IsPhysical`.
* `Papers.«arxiv-2603.04994».planarArmEndpoint`, `Papers.«arxiv-2603.04994».planarArmJacobian`,
  `Papers.«arxiv-2603.04994».planarArmInertia`, `Papers.«arxiv-2603.04994».isSymm_planarArmInertia`,
  `Papers.«arxiv-2603.04994».posDef_planarArmInertia`,
  `Papers.«arxiv-2603.04994».planarArmCoriolis`,
  `Papers.«arxiv-2603.04994».planarArmExternalTorque`.
* `Papers.«arxiv-2603.04994».planarArmMomentArm`, `Papers.«arxiv-2603.04994».planarArmMuscleForce`,
  `Papers.«arxiv-2603.04994».planarArmMuscleTorque`,
  `Papers.«arxiv-2603.04994».planarArmJointStiffness`,
  `Papers.«arxiv-2603.04994».hasFDerivAt_neg_planarArmMuscleTorque`,
  `Papers.«arxiv-2603.04994».posSemidef_planarArmJointStiffness`,
  `Papers.«arxiv-2603.04994».planarArmLateralEndpointStiffness`.
* `Papers.«arxiv-2603.04994».planarArmSDE`,
  `Papers.«arxiv-2603.04994».isInvertibleObsDiff_planarArmSDE`,
  `Papers.«arxiv-2603.04994».planarArm_augmented_dim`.
* `Papers.«arxiv-2603.04994».planarArmTrackingCost`,
  `Papers.«arxiv-2603.04994».planarArmTrackingCost_isRegularOn`,
  `Papers.«arxiv-2603.04994».planarArmTrackingCost_pathCost_add_ref_eq`.

## Source correspondence

* `arXiv:2603.04994v1`, Section "Results", paragraph *Planar reaching task with six muscles*
  (lines 357–379) and Figure 3 caption (line 365); Section "Methods", paragraph *Simulation
  details for the 2-dof reaching task* (lines 657–737).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Topology

/-! ### 1. Katayama–Kawato Biomechanical and Sensorimotor Parameters -/

section Parameters

/-- Biomechanical, muscle-viscoelasticity, delay, environmental force-field, and sensorimotor
noise parameters for the 2-DOF, 6-muscle planar reaching arm model of Katayama and Kawato. -/
@[ext]
structure PlanarArmParams where
  /-- Upper-arm link length $L_1$ (m). -/
  L₁ : ℝ
  /-- Forearm link length $L_2$ (m). -/
  L₂ : ℝ
  /-- Upper-arm link mass $m_1$ (kg). -/
  m_link₁ : ℝ
  /-- Forearm link mass $m_2$ (kg). -/
  m_link₂ : ℝ
  /-- Upper-arm center-of-mass distance $l_{c1}$ (m). -/
  l_c₁ : ℝ
  /-- Forearm center-of-mass distance $l_{c2}$ (m). -/
  l_c₂ : ℝ
  /-- Upper-arm moment of inertia $I_1$ ($\mathrm{kg\cdot m^2}$). -/
  I₁ : ℝ
  /-- Forearm moment of inertia $I_2$ ($\mathrm{kg\cdot m^2}$). -/
  I₂ : ℝ
  /-- Passive muscle stiffness vector $k_0 \in \mathbb{R}^6$ (N/m). -/
  k₀ : Fin 6 → ℝ
  /-- Activation-dependent muscle stiffness gain vector $k \in \mathbb{R}^6$ (N/m). -/
  k : Fin 6 → ℝ
  /-- Passive muscle viscosity vector $b_0 \in \mathbb{R}^6$ ($\mathrm{N\cdot s/m}$). -/
  b₀ : Fin 6 → ℝ
  /-- Activation-dependent muscle viscosity gain $b \in \mathbb{R}^6$ ($\mathrm{N\cdot s/m}$). -/
  b : Fin 6 → ℝ
  /-- Passive muscle resting length vector $l_0 \in \mathbb{R}^6$ (m). -/
  l₀ : Fin 6 → ℝ
  /-- Zero-angle reference muscle length vector $l_m \in \mathbb{R}^6$ (m). -/
  l_m : Fin 6 → ℝ
  /-- Activation-dependent resting-length coefficient $(r_1, \dots, r_6) \in \mathbb{R}^6$ (m). -/
  r_rest : Fin 6 → ℝ
  /-- Shoulder flexor moment arm $m_1$ (m). -/
  m₁ : ℝ
  /-- Shoulder extensor moment arm $m_2$ (m). -/
  m₂ : ℝ
  /-- Elbow flexor moment arm $m_3$ (m). -/
  m₃ : ℝ
  /-- Elbow extensor moment arm $m_4$ (m). -/
  m₄ : ℝ
  /-- Biarticular flexor shoulder moment arm $m_5$ (m). -/
  m₅ : ℝ
  /-- Biarticular extensor shoulder moment arm $m_6$ (m). -/
  m₆ : ℝ
  /-- Biarticular flexor elbow moment arm $m_7$ (m). -/
  m₇ : ℝ
  /-- Biarticular extensor elbow moment arm $m_8$ (m). -/
  m₈ : ℝ
  /-- First-order muscle activation time constant $\gamma$ (s; $0.06\,\mathrm{s}$ in text). -/
  γ_act : ℝ
  /-- Sensory feedback delay time constant $\rho$ (s; $0.10\,\mathrm{s}$ in text). -/
  ρ_delay : ℝ
  /-- Lateral divergent force-field stiffness $\beta$ (N/m; $0$ in NF, $300$ in DF). -/
  β : ℝ
  /-- Additive motor noise magnitude $\sigma_a$ ($\mathrm{a.u.}/\sqrt{\mathrm{s}}$; $0.025$). -/
  σ_a : ℝ
  /-- Multiplicative motor noise magnitude $\sigma_m$ ($1/\sqrt{\mathrm{s}}$; $0.005$). -/
  σ_m : ℝ
  /-- Internal sensory-integration noise $\omega$ ($\mathrm{rad}/\sqrt{\mathrm{s}}$; $0.01$). -/
  ω : ℝ
  /-- Observation sensory noise magnitude $\eta$ ($\mathrm{rad}\sqrt{\mathrm{s}}$). -/
  η : ℝ

/-- Physical positivity conditions ensuring positive link geometry, masses, inertias, time
constants, and non-degenerate observation noise. -/
def PlanarArmParams.IsPhysical (p : PlanarArmParams) : Prop :=
  0 < p.L₁ ∧ 0 < p.L₂ ∧ 0 < p.m_link₁ ∧ 0 < p.m_link₂ ∧
  0 < p.l_c₁ ∧ 0 < p.l_c₂ ∧ 0 < p.I₁ ∧ 0 < p.I₂ ∧
  0 < p.γ_act ∧ 0 < p.ρ_delay ∧ p.η ≠ 0

theorem PlanarArmParams.isPhysical_def (p : PlanarArmParams) :
    p.IsPhysical = (0 < p.L₁ ∧ 0 < p.L₂ ∧ 0 < p.m_link₁ ∧ 0 < p.m_link₂ ∧
      0 < p.l_c₁ ∧ 0 < p.l_c₂ ∧ 0 < p.I₁ ∧ 0 < p.I₂ ∧
      0 < p.γ_act ∧ 0 < p.ρ_delay ∧ p.η ≠ 0) := by
  unfold PlanarArmParams.IsPhysical; rfl

@[simp, grind =]
theorem PlanarArmParams.isPhysical_iff (p : PlanarArmParams) :
    p.IsPhysical ↔ 0 < p.L₁ ∧ 0 < p.L₂ ∧ 0 < p.m_link₁ ∧ 0 < p.m_link₂ ∧
      0 < p.l_c₁ ∧ 0 < p.l_c₂ ∧ 0 < p.I₁ ∧ 0 < p.I₂ ∧
      0 < p.γ_act ∧ 0 < p.ρ_delay ∧ p.η ≠ 0 := by
  unfold PlanarArmParams.IsPhysical; exact Iff.rfl

/-- Concrete anthropometric 2-link 6-muscle parameter set parameterized by force-field stiffness
$\beta$ and sensory noise $\eta$. -/
def planarArmDefaultParams (β η : ℝ) : PlanarArmParams :=
  { L₁ := 3 / 10, L₂ := 33 / 100, m_link₁ := 193 / 100, m_link₂ := 152 / 100,
    l_c₁ := 165 / 1000, l_c₂ := 19 / 100, I₁ := 141 / 10000, I₂ := 188 / 10000,
    k₀ := fun _ ↦ 500, k := fun _ ↦ 1500, b₀ := fun _ ↦ 10, b := fun _ ↦ 30,
    l₀ := fun _ ↦ 3 / 10, l_m := fun _ ↦ 32 / 100, r_rest := fun _ ↦ 5 / 100,
    m₁ := 4 / 100, m₂ := -4 / 100, m₃ := 3 / 100, m₄ := -3 / 100,
    m₅ := 3 / 100, m₆ := -3 / 100, m₇ := 25 / 1000, m₈ := -25 / 1000,
    γ_act := 6 / 100, ρ_delay := 1 / 10, β := β,
    σ_a := 25 / 1000, σ_m := 5 / 1000, ω := 1 / 100, η := η }

theorem planarArmDefaultParams_def (β η : ℝ) :
    planarArmDefaultParams β η =
      { L₁ := 3 / 10, L₂ := 33 / 100, m_link₁ := 193 / 100, m_link₂ := 152 / 100,
        l_c₁ := 165 / 1000, l_c₂ := 19 / 100, I₁ := 141 / 10000, I₂ := 188 / 10000,
        k₀ := fun _ ↦ 500, k := fun _ ↦ 1500, b₀ := fun _ ↦ 10, b := fun _ ↦ 30,
        l₀ := fun _ ↦ 3 / 10, l_m := fun _ ↦ 32 / 100, r_rest := fun _ ↦ 5 / 100,
        m₁ := 4 / 100, m₂ := -4 / 100, m₃ := 3 / 100, m₄ := -3 / 100,
        m₅ := 3 / 100, m₆ := -3 / 100, m₇ := 25 / 1000, m₈ := -25 / 1000,
        γ_act := 6 / 100, ρ_delay := 1 / 10, β := β,
        σ_a := 25 / 1000, σ_m := 5 / 1000, ω := 1 / 100, η := η } := by
  unfold planarArmDefaultParams; rfl

@[simp, grind =]
theorem planarArmDefaultParams_η (β η : ℝ) : (planarArmDefaultParams β η).η = η := by
  unfold planarArmDefaultParams; rfl

@[simp, grind =]
theorem planarArmDefaultParams_β (β η : ℝ) : (planarArmDefaultParams β η).β = β := by
  unfold planarArmDefaultParams; rfl

/-- `planarArmDefaultParams β η` satisfies `IsPhysical` whenever `η ≠ 0`. -/
theorem isPhysical_planarArmDefaultParams {β η : ℝ} (hη : η ≠ 0) :
    (planarArmDefaultParams β η).IsPhysical := by
  simp only [PlanarArmParams.isPhysical_iff, planarArmDefaultParams_def]
  norm_num [hη]

end Parameters

/-! ### 2. Forward Kinematics and 2-DOF Rigid-Body Manipulator Dynamics -/

section RigidBodyDynamics

/-- Planar endpoint Cartesian position $(x_{\mathrm{ee}}, y_{\mathrm{ee}}) \in \mathbb{R}^2$
as a function of shoulder and elbow joint angles $q = (q_1, q_2)$. -/
def planarArmEndpoint (p : PlanarArmParams) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1),
    p.L₁ * Real.sin (q 0) + p.L₂ * Real.sin (q 0 + q 1)]

theorem planarArmEndpoint_def (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    planarArmEndpoint p q =
      ![p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1),
        p.L₁ * Real.sin (q 0) + p.L₂ * Real.sin (q 0 + q 1)] := by
  unfold planarArmEndpoint; rfl

@[simp, grind =]
theorem planarArmEndpoint_apply (p : PlanarArmParams) (q : Fin 2 → ℝ) (i : Fin 2) :
    planarArmEndpoint p q i =
      ![p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1),
        p.L₁ * Real.sin (q 0) + p.L₂ * Real.sin (q 0 + q 1)] i := by
  unfold planarArmEndpoint; rfl

/-- Endpoint Jacobian matrix $\mathrm{J}(q) = \partial (x_{\mathrm{ee}}, y_{\mathrm{ee}}) /
\partial (q_1, q_2) \in M_{2,2}(\mathbb{R})$. -/
def planarArmJacobian (p : PlanarArmParams) (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-p.L₁ * Real.sin (q 0) - p.L₂ * Real.sin (q 0 + q 1), -p.L₂ * Real.sin (q 0 + q 1);
     p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1), p.L₂ * Real.cos (q 0 + q 1)]

theorem planarArmJacobian_def (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    planarArmJacobian p q =
      !![-p.L₁ * Real.sin (q 0) - p.L₂ * Real.sin (q 0 + q 1), -p.L₂ * Real.sin (q 0 + q 1);
         p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1), p.L₂ * Real.cos (q 0 + q 1)] := by
  unfold planarArmJacobian; rfl

@[simp, grind =]
theorem planarArmJacobian_apply (p : PlanarArmParams) (q : Fin 2 → ℝ) (i j : Fin 2) :
    planarArmJacobian p q i j =
      !![-p.L₁ * Real.sin (q 0) - p.L₂ * Real.sin (q 0 + q 1), -p.L₂ * Real.sin (q 0 + q 1);
         p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1), p.L₂ * Real.cos (q 0 + q 1)]
        i j := by
  unfold planarArmJacobian; rfl

/-- Determinant of the 2-DOF planar arm Jacobian: $\det \mathrm{J}(q) = L_1 L_2 \sin q_2$. -/
theorem det_planarArmJacobian (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    (planarArmJacobian p q).det = p.L₁ * p.L₂ * Real.sin (q 1) := by
  rw [Matrix.det_fin_two]
  simp only [planarArmJacobian_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdiff : q 0 + q 1 - q 0 = q 1 := by ring
  have hsin := Real.sin_sub (q 0 + q 1) (q 0)
  rw [hdiff] at hsin
  calc (-p.L₁ * Real.sin (q 0) - p.L₂ * Real.sin (q 0 + q 1)) * (p.L₂ * Real.cos (q 0 + q 1)) -
        (-p.L₂ * Real.sin (q 0 + q 1)) *
          (p.L₁ * Real.cos (q 0) + p.L₂ * Real.cos (q 0 + q 1))
      = p.L₁ * p.L₂ * (Real.sin (q 0 + q 1) * Real.cos (q 0) -
          Real.cos (q 0 + q 1) * Real.sin (q 0)) := by ring
    _ = p.L₁ * p.L₂ * Real.sin (q 1) := by rw [← hsin]

/-- Invertibility of $\mathrm{J}(q)$ away from elbow singularities ($\sin q_2 \ne 0$). -/
theorem isUnit_planarArmJacobian {p : PlanarArmParams} (hp : p.IsPhysical)
    {q : Fin 2 → ℝ} (hq : Real.sin (q 1) ≠ 0) :
    IsUnit (planarArmJacobian p q) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_planarArmJacobian]
  exact mul_ne_zero (mul_ne_zero hp.1.ne' hp.2.1.ne') hq

/-- Fréchet differentiability of `planarArmEndpoint p` with differential
`(Matrix.toLin' (planarArmJacobian p q)).toContinuousLinearMap`. -/
theorem hasFDerivAt_planarArmEndpoint (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    HasFDerivAt (planarArmEndpoint p)
      (Matrix.toLin' (planarArmJacobian p q)).toContinuousLinearMap q := by
  unfold planarArmEndpoint
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 q :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 q :=
    hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q
  have hcos0 := (Real.hasDerivAt_cos (q 0)).comp_hasFDerivAt q h0
  have hcos01 := (Real.hasDerivAt_cos (q 0 + q 1)).comp_hasFDerivAt q (h0.add h1)
  have hsin0 := (Real.hasDerivAt_sin (q 0)).comp_hasFDerivAt q h0
  have hsin01 := (Real.hasDerivAt_sin (q 0 + q 1)).comp_hasFDerivAt q (h0.add h1)
  let d0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    p.L₁ • ((-Real.sin (q 0)) • p0) + p.L₂ • ((-Real.sin (q 0 + q 1)) • (p0 + p1))
  let d1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    p.L₁ • ((Real.cos (q 0)) • p0) + p.L₂ • ((Real.cos (q 0 + q 1)) • (p0 + p1))
  have hpi : HasFDerivAt (fun q' : Fin 2 → ℝ ↦
      ![p.L₁ * Real.cos (q' 0) + p.L₂ * Real.cos (q' 0 + q' 1),
        p.L₁ * Real.sin (q' 0) + p.L₂ * Real.sin (q' 0 + q' 1)])
      (ContinuousLinearMap.pi ![d0, d1]) q := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (hcos0.const_mul p.L₁).add (hcos01.const_mul p.L₂)
    · exact (hsin0.const_mul p.L₁).add (hsin01.const_mul p.L₂)
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i
  fin_cases i <;>
    · simp [d0, d1, p0, p1, planarArmJacobian_apply, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
      ring

/-- Standard 2-link rigid-body manipulator inertia matrix
$\mathcal{M}(q) \in M_{2,2}(\mathbb{R})$. -/
def planarArmInertia (p : PlanarArmParams) (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.I₁ + p.I₂ + p.m_link₁ * p.l_c₁ ^ 2 +
       p.m_link₂ * (p.L₁ ^ 2 + p.l_c₂ ^ 2 + 2 * p.L₁ * p.l_c₂ * Real.cos (q 1)),
     p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1));
     p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1)),
     p.I₂ + p.m_link₂ * p.l_c₂ ^ 2]

theorem planarArmInertia_def (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    planarArmInertia p q =
      !![p.I₁ + p.I₂ + p.m_link₁ * p.l_c₁ ^ 2 +
           p.m_link₂ * (p.L₁ ^ 2 + p.l_c₂ ^ 2 + 2 * p.L₁ * p.l_c₂ * Real.cos (q 1)),
         p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1));
         p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1)),
         p.I₂ + p.m_link₂ * p.l_c₂ ^ 2] := by
  unfold planarArmInertia; rfl

@[simp, grind =]
theorem planarArmInertia_apply (p : PlanarArmParams) (q : Fin 2 → ℝ) (i j : Fin 2) :
    planarArmInertia p q i j =
      !![p.I₁ + p.I₂ + p.m_link₁ * p.l_c₁ ^ 2 +
           p.m_link₂ * (p.L₁ ^ 2 + p.l_c₂ ^ 2 + 2 * p.L₁ * p.l_c₂ * Real.cos (q 1)),
         p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1));
         p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1)),
         p.I₂ + p.m_link₂ * p.l_c₂ ^ 2] i j := by
  unfold planarArmInertia; rfl

/-- Symmetry of the 2-link manipulator inertia matrix $\mathcal{M}(q)$ for every $q$. -/
theorem isSymm_planarArmInertia (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    (planarArmInertia p q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact Sylvester determinant formula for the 2-link manipulator inertia matrix:
$$\det \mathcal{M}(q) = (I_1 + m_1 l_{c1}^2)(I_2 + m_2 l_{c2}^2) +
  m_2 L_1^2 \bigl(I_2 + m_2 l_{c2}^2 \sin^2 q_2\bigr).$$ -/
theorem det_planarArmInertia (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    (planarArmInertia p q).det =
      (p.I₁ + p.m_link₁ * p.l_c₁ ^ 2) * (p.I₂ + p.m_link₂ * p.l_c₂ ^ 2) +
        p.m_link₂ * p.L₁ ^ 2 * (p.I₂ + p.m_link₂ * p.l_c₂ ^ 2 * Real.sin (q 1) ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [planarArmInertia_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have htrig : Real.cos (q 1) ^ 2 = 1 - Real.sin (q 1) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (q 1)]
  calc (p.I₁ + p.I₂ + p.m_link₁ * p.l_c₁ ^ 2 +
          p.m_link₂ * (p.L₁ ^ 2 + p.l_c₂ ^ 2 + 2 * p.L₁ * p.l_c₂ * Real.cos (q 1))) *
        (p.I₂ + p.m_link₂ * p.l_c₂ ^ 2) -
        (p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1))) *
        (p.I₂ + p.m_link₂ * (p.l_c₂ ^ 2 + p.L₁ * p.l_c₂ * Real.cos (q 1)))
      = (p.I₁ + p.m_link₁ * p.l_c₁ ^ 2) * (p.I₂ + p.m_link₂ * p.l_c₂ ^ 2) +
          p.m_link₂ * p.L₁ ^ 2 * p.I₂ +
          p.m_link₂ ^ 2 * p.L₁ ^ 2 * p.l_c₂ ^ 2 * (1 - Real.cos (q 1) ^ 2) := by ring
    _ = (p.I₁ + p.m_link₁ * p.l_c₁ ^ 2) * (p.I₂ + p.m_link₂ * p.l_c₂ ^ 2) +
          p.m_link₂ * p.L₁ ^ 2 * (p.I₂ + p.m_link₂ * p.l_c₂ ^ 2 * Real.sin (q 1) ^ 2) := by
        rw [htrig]; ring

/-- Uniform positive definiteness of $\mathcal{M}(q)$ for every physical parameter set and
configuration $q \in \mathbb{R}^2$. -/
theorem posDef_planarArmInertia {p : PlanarArmParams} (hp : p.IsPhysical) (q : Fin 2 → ℝ) :
    (planarArmInertia p q).PosDef := by
  have hL₁ := hp.1; have hm₁ := hp.2.2.1; have hm₂ := hp.2.2.2.1
  have hlc₁ := hp.2.2.2.2.1; have hlc₂ := hp.2.2.2.2.2.1
  have hI₁ := hp.2.2.2.2.2.2.1; have hI₂ := hp.2.2.2.2.2.2.2.1
  have hdet_pos : 0 < (planarArmInertia p q).det := by rw [det_planarArmInertia]; positivity
  have hdet_eq : (planarArmInertia p q).det =
      planarArmInertia p q 0 0 * planarArmInertia p q 1 1 -
        planarArmInertia p q 0 1 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [planarArmInertia_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hm22_pos : 0 < planarArmInertia p q 1 1 := by
    simp only [planarArmInertia_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    positivity
  have hm11_pos : 0 < planarArmInertia p q 0 0 := by
    nlinarith [sq_nonneg (planarArmInertia p q 0 1)]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_planarArmInertia p q), fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hsymm10 : planarArmInertia p q 1 0 = planarArmInertia p q 0 1 :=
    (isSymm_planarArmInertia p q).apply 1 0
  have hquad : planarArmInertia p q 0 0 *
      (x 0 * (planarArmInertia p q 0 0 * x 0 + planarArmInertia p q 0 1 * x 1) +
        x 1 * (planarArmInertia p q 1 0 * x 0 + planarArmInertia p q 1 1 * x 1)) =
      (planarArmInertia p q 0 0 * x 0 + planarArmInertia p q 0 1 * x 1) ^ 2 +
        (planarArmInertia p q).det * x 1 ^ 2 := by
    rw [hsymm10, hdet_eq]; ring
  have hpos_scaled : 0 < planarArmInertia p q 0 0 *
      (x 0 * (planarArmInertia p q 0 0 * x 0 + planarArmInertia p q 0 1 * x 1) +
        x 1 * (planarArmInertia p q 1 0 * x 0 + planarArmInertia p q 1 1 * x 1)) := by
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero hm11_pos.ne' hx0)
    · have hsq1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      nlinarith [sq_nonneg (planarArmInertia p q 0 0 * x 0 + planarArmInertia p q 0 1 * x 1)]
  exact pos_of_mul_pos_right hpos_scaled hm11_pos.le

/-- Invertibility of $\mathcal{M}(q)$ for every physical parameter set and $q \in \mathbb{R}^2$. -/
theorem isUnit_planarArmInertia {p : PlanarArmParams} (hp : p.IsPhysical) (q : Fin 2 → ℝ) :
    IsUnit (planarArmInertia p q) :=
  (posDef_planarArmInertia hp q).isUnit

/-- Time derivative $\dot{\mathcal{M}}(q, \dot{q})$ along joint velocity $\dot{q}$, with
$h = -m_2 L_1 l_{c2} \sin q_2$. -/
def planarArmInertiaTimeDeriv (p : PlanarArmParams) (q dq : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let h := -p.m_link₂ * p.L₁ * p.l_c₂ * Real.sin (q 1)
  !![2 * h * dq 1, h * dq 1; h * dq 1, 0]

theorem planarArmInertiaTimeDeriv_def (p : PlanarArmParams) (q dq : Fin 2 → ℝ) :
    planarArmInertiaTimeDeriv p q dq =
      let h := -p.m_link₂ * p.L₁ * p.l_c₂ * Real.sin (q 1)
      !![2 * h * dq 1, h * dq 1; h * dq 1, 0] := by
  unfold planarArmInertiaTimeDeriv; rfl

@[simp, grind =]
theorem planarArmInertiaTimeDeriv_apply (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (i j : Fin 2) :
    planarArmInertiaTimeDeriv p q dq i j =
      (let h := -p.m_link₂ * p.L₁ * p.l_c₂ * Real.sin (q 1)
       !![2 * h * dq 1, h * dq 1; h * dq 1, 0]) i j := by
  unfold planarArmInertiaTimeDeriv; rfl

/-- Standard 2-link Coriolis/centripetal matrix $\mathcal{C}(q, \dot{q}) \in M_{2,2}(\mathbb{R})$
with $h = -m_2 L_1 l_{c2} \sin q_2$. -/
def planarArmCoriolis (p : PlanarArmParams) (q dq : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let h := -p.m_link₂ * p.L₁ * p.l_c₂ * Real.sin (q 1)
  !![h * dq 1, h * (dq 0 + dq 1); -h * dq 0, 0]

theorem planarArmCoriolis_def (p : PlanarArmParams) (q dq : Fin 2 → ℝ) :
    planarArmCoriolis p q dq =
      let h := -p.m_link₂ * p.L₁ * p.l_c₂ * Real.sin (q 1)
      !![h * dq 1, h * (dq 0 + dq 1); -h * dq 0, 0] := by
  unfold planarArmCoriolis; rfl

@[simp, grind =]
theorem planarArmCoriolis_apply (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (i j : Fin 2) :
    planarArmCoriolis p q dq i j =
      (let h := -p.m_link₂ * p.L₁ * p.l_c₂ * Real.sin (q 1)
       !![h * dq 1, h * (dq 0 + dq 1); -h * dq 0, 0]) i j := by
  unfold planarArmCoriolis; rfl

/-- Passivity skew-symmetry of $\dot{\mathcal{M}}(q, \dot{q}) - 2\mathcal{C}(q, \dot{q})$. -/
theorem transpose_planarArmInertiaTimeDeriv_sub_two_coriolis (p : PlanarArmParams)
    (q dq : Fin 2 → ℝ) :
    (planarArmInertiaTimeDeriv p q dq - (2 : ℝ) • planarArmCoriolis p q dq)ᵀ =
      -(planarArmInertiaTimeDeriv p q dq - (2 : ℝ) • planarArmCoriolis p q dq) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Energy-conservation identity
$v^\top (\dot{\mathcal{M}}(q, \dot{q}) - 2\mathcal{C}(q, \dot{q})) v = 0$. -/
theorem dotProduct_planarArmInertiaTimeDeriv_sub_two_coriolis_zero (p : PlanarArmParams)
    (q dq v : Fin 2 → ℝ) :
    v ⬝ᵥ ((planarArmInertiaTimeDeriv p q dq - (2 : ℝ) • planarArmCoriolis p q dq) *ᵥ v) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    planarArmInertiaTimeDeriv_apply, planarArmCoriolis_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- External joint torque $\tau_e(q) = \mathrm{J}(q)^\top (\beta x_{\mathrm{ee}}(q), 0)^\top$
produced by the lateral divergent force field $F_e = (\beta x_{\mathrm{ee}}, 0)$ (`\eqref{eq:RBD}`
and line 359 of `arXiv:2603.04994v1`). -/
def planarArmExternalTorque (p : PlanarArmParams) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (planarArmJacobian p q)ᵀ *ᵥ ![p.β * planarArmEndpoint p q 0, 0]

theorem planarArmExternalTorque_def (p : PlanarArmParams) (q : Fin 2 → ℝ) :
    planarArmExternalTorque p q =
      (planarArmJacobian p q)ᵀ *ᵥ ![p.β * planarArmEndpoint p q 0, 0] := by
  unfold planarArmExternalTorque; rfl

@[simp, grind =]
theorem planarArmExternalTorque_apply (p : PlanarArmParams) (q : Fin 2 → ℝ) (i : Fin 2) :
    planarArmExternalTorque p q i =
      ((planarArmJacobian p q)ᵀ *ᵥ ![p.β * planarArmEndpoint p q 0, 0]) i := by
  unfold planarArmExternalTorque; rfl

/-- In the null-field (NF) condition $\beta = 0$, the external joint torque vanishes identically. -/
theorem planarArmExternalTorque_nf_eq_zero {p : PlanarArmParams} (hβ : p.β = 0)
    (q : Fin 2 → ℝ) :
    planarArmExternalTorque p q = 0 := by
  ext i; fin_cases i <;> simp [hβ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end RigidBodyDynamics

/-! ### 3. Six-Muscle Katayama–Kawato Actuators and Endpoint Stiffness -/

section MuscleActuators

/-- Constant $6 \times 2$ moment arm matrix $M$ (line 687 of `arXiv:2603.04994v1`). -/
def planarArmMomentArm (p : PlanarArmParams) : Matrix (Fin 6) (Fin 2) ℝ :=
  !![p.m₁, 0; p.m₂, 0; 0, p.m₃; 0, p.m₄; p.m₅, p.m₇; p.m₆, p.m₈]

theorem planarArmMomentArm_def (p : PlanarArmParams) :
    planarArmMomentArm p =
      !![p.m₁, 0; p.m₂, 0; 0, p.m₃; 0, p.m₄; p.m₅, p.m₇; p.m₆, p.m₈] := by
  unfold planarArmMomentArm; rfl

@[simp, grind =]
theorem planarArmMomentArm_apply (p : PlanarArmParams) (i : Fin 6) (j : Fin 2) :
    planarArmMomentArm p i j =
      !![p.m₁, 0; p.m₂, 0; 0, p.m₃; 0, p.m₄; p.m₅, p.m₇; p.m₆, p.m₈] i j := by
  unfold planarArmMomentArm; rfl

/-- Katayama–Kawato 6-muscle force vector
$f_m(l, \dot{l}, a) = K(a)(l_r(a) - l(q)) - B(a)\dot{l}(\dot{q}) \in \mathbb{R}^6$. -/
def planarArmMuscleForce (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  let K : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i ↦ p.k₀ i + p.k i * a i
  let B : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i ↦ p.b₀ i + p.b i * a i
  let l_r : Fin 6 → ℝ := fun i ↦ p.l₀ i + p.r_rest i * a i
  let l : Fin 6 → ℝ := p.l_m - planarArmMomentArm p *ᵥ q
  let dl : Fin 6 → ℝ := -(planarArmMomentArm p *ᵥ dq)
  K *ᵥ (l_r - l) - B *ᵥ dl

theorem planarArmMuscleForce_def (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    planarArmMuscleForce p q dq a =
      let K : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i ↦ p.k₀ i + p.k i * a i
      let B : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i ↦ p.b₀ i + p.b i * a i
      let l_r : Fin 6 → ℝ := fun i ↦ p.l₀ i + p.r_rest i * a i
      let l : Fin 6 → ℝ := p.l_m - planarArmMomentArm p *ᵥ q
      let dl : Fin 6 → ℝ := -(planarArmMomentArm p *ᵥ dq)
      K *ᵥ (l_r - l) - B *ᵥ dl := by
  unfold planarArmMuscleForce; rfl

@[simp, grind =]
theorem planarArmMuscleForce_apply (p : PlanarArmParams) (q dq : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) (i : Fin 6) :
    planarArmMuscleForce p q dq a i =
      (p.k₀ i + p.k i * a i) *
          ((p.l₀ i + p.r_rest i * a i) - (p.l_m i - (planarArmMomentArm p *ᵥ q) i)) +
        (p.b₀ i + p.b i * a i) * (planarArmMomentArm p *ᵥ dq) i := by
  rw [planarArmMuscleForce_def]
  simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_diagonal]
  ring

/-- Net muscle joint torque $\tau_m(q, \dot{q}, a) = -M^\top f_m(q, \dot{q}, a) \in
\mathbb{R}^2$. -/
def planarArmMuscleTorque (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    Fin 2 → ℝ :=
  -((planarArmMomentArm p)ᵀ *ᵥ planarArmMuscleForce p q dq a)

theorem planarArmMuscleTorque_def (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    planarArmMuscleTorque p q dq a =
      -((planarArmMomentArm p)ᵀ *ᵥ planarArmMuscleForce p q dq a) := by
  unfold planarArmMuscleTorque; rfl

@[simp, grind =]
theorem planarArmMuscleTorque_apply (p : PlanarArmParams) (q dq : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) (i : Fin 2) :
    planarArmMuscleTorque p q dq a i =
      -((planarArmMomentArm p)ᵀ *ᵥ planarArmMuscleForce p q dq a) i := by
  unfold planarArmMuscleTorque; rfl

/-- Passive joint stiffness matrix $K_{\mathrm{joint}}(a) = M^\top K(a) M \in
M_{2,2}(\mathbb{R})$, where $K(a) = \mathrm{diag}(k_0 + k \odot a)$. -/
def planarArmJointStiffness (p : PlanarArmParams) (a : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (planarArmMomentArm p)ᵀ * (Matrix.diagonal fun i ↦ p.k₀ i + p.k i * a i) *
    planarArmMomentArm p

theorem planarArmJointStiffness_def (p : PlanarArmParams) (a : Fin 6 → ℝ) :
    planarArmJointStiffness p a =
      (planarArmMomentArm p)ᵀ * (Matrix.diagonal fun i ↦ p.k₀ i + p.k i * a i) *
        planarArmMomentArm p := by
  unfold planarArmJointStiffness; rfl

@[simp, grind =]
theorem planarArmJointStiffness_apply (p : PlanarArmParams) (a : Fin 6 → ℝ) (i j : Fin 2) :
    planarArmJointStiffness p a i j =
      ((planarArmMomentArm p)ᵀ * (Matrix.diagonal fun r ↦ p.k₀ r + p.k r * a r) *
        planarArmMomentArm p) i j := by
  unfold planarArmJointStiffness; rfl

/-- Affine-in-$q$ decomposition $-\tau_m(q, \dot{q}, a) = M^\top K(a) M q + c(\dot{q}, a)$. -/
theorem neg_planarArmMuscleTorque_eq (p : PlanarArmParams) (q dq : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    -(planarArmMuscleTorque p q dq a) =
      planarArmJointStiffness p a *ᵥ q +
        (planarArmMomentArm p)ᵀ *ᵥ
          fun i ↦ (p.k₀ i + p.k i * a i) * (p.l₀ i + p.r_rest i * a i - p.l_m i) +
            (p.b₀ i + p.b i * a i) * (planarArmMomentArm p *ᵥ dq) i := by
  ext r
  rw [planarArmMuscleTorque_def, neg_neg, planarArmJointStiffness_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, planarArmMuscleForce_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact passive joint stiffness derivative identity
$-\partial \tau_m / \partial q = M^\top K(a) M$. -/
theorem hasFDerivAt_neg_planarArmMuscleTorque (p : PlanarArmParams) (q dq : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) :
    HasFDerivAt (fun q' ↦ -(planarArmMuscleTorque p q' dq a))
      (Matrix.toLin' (planarArmJointStiffness p a)).toContinuousLinearMap q := by
  let c : Fin 2 → ℝ :=
    (planarArmMomentArm p)ᵀ *ᵥ
      fun i ↦ (p.k₀ i + p.k i * a i) * (p.l₀ i + p.r_rest i * a i - p.l_m i) +
        (p.b₀ i + p.b i * a i) * (planarArmMomentArm p *ᵥ dq) i
  have hfun : (fun q' ↦ -(planarArmMuscleTorque p q' dq a)) =
      fun q' ↦ (Matrix.toLin' (planarArmJointStiffness p a)).toContinuousLinearMap q' + c := by
    ext q' i; rw [neg_planarArmMuscleTorque_eq]; rfl
  rw [hfun]
  simpa using
    (Matrix.toLin' (planarArmJointStiffness p a)).toContinuousLinearMap.hasFDerivAt.add_const c

/-- Symmetry of the passive joint stiffness matrix $M^\top K(a) M$. -/
theorem isSymm_planarArmJointStiffness (p : PlanarArmParams) (a : Fin 6 → ℝ) :
    (planarArmJointStiffness p a).IsSymm := by
  rw [planarArmJointStiffness_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of $M^\top K(a) M$ whenever $k_{0,i} + k_i a_i \ge 0$. -/
theorem posSemidef_planarArmJointStiffness {p : PlanarArmParams} {a : Fin 6 → ℝ}
    (hk : ∀ i : Fin 6, 0 ≤ p.k₀ i + p.k i * a i) :
    (planarArmJointStiffness p a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_planarArmJointStiffness p a), fun x ↦ ?_⟩
  rw [star_trivial, planarArmJointStiffness_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsq : 0 ≤ (planarArmMomentArm p *ᵥ x) i * (planarArmMomentArm p *ᵥ x) i :=
    mul_self_nonneg _
  nlinarith [hk i]

/-- Cartesian endpoint stiffness matrix
$K_{\mathrm{cart}}(q, a) = \mathrm{J}(q)^{-\top} K_{\mathrm{joint}}(a) \mathrm{J}(q)^{-1} \in
M_{2,2}(\mathbb{R})$ (Figure 3B of `arXiv:2603.04994v1`). -/
def planarArmEndpointStiffnessMatrix (p : PlanarArmParams) (q : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (planarArmJacobian p q)⁻¹ᵀ * planarArmJointStiffness p a * (planarArmJacobian p q)⁻¹

theorem planarArmEndpointStiffnessMatrix_def (p : PlanarArmParams) (q : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) :
    planarArmEndpointStiffnessMatrix p q a =
      (planarArmJacobian p q)⁻¹ᵀ * planarArmJointStiffness p a * (planarArmJacobian p q)⁻¹ := by
  unfold planarArmEndpointStiffnessMatrix; rfl

@[simp, grind =]
theorem planarArmEndpointStiffnessMatrix_apply (p : PlanarArmParams) (q : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) (i j : Fin 2) :
    planarArmEndpointStiffnessMatrix p q a i j =
      ((planarArmJacobian p q)⁻¹ᵀ * planarArmJointStiffness p a * (planarArmJacobian p q)⁻¹)
        i j := by
  unfold planarArmEndpointStiffnessMatrix; rfl

/-- Lateral Cartesian endpoint stiffness $K_{\mathrm{ee}}(q, a) = (K_{\mathrm{cart}}(q, a))_{0,0}$
along the lateral $x$-axis (Figure 3B, line 365 of `arXiv:2603.04994v1`). -/
def planarArmLateralEndpointStiffness (p : PlanarArmParams) (q : Fin 2 → ℝ) (a : Fin 6 → ℝ) :
    ℝ :=
  planarArmEndpointStiffnessMatrix p q a 0 0

theorem planarArmLateralEndpointStiffness_def (p : PlanarArmParams) (q : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) :
    planarArmLateralEndpointStiffness p q a = planarArmEndpointStiffnessMatrix p q a 0 0 := by
  unfold planarArmLateralEndpointStiffness; rfl

@[simp, grind =]
theorem planarArmLateralEndpointStiffness_apply (p : PlanarArmParams) (q : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) :
    planarArmLateralEndpointStiffness p q a = planarArmEndpointStiffnessMatrix p q a 0 0 := by
  unfold planarArmLateralEndpointStiffness; rfl

/-- Quadratic-form representation $K_{\mathrm{ee}}(q, a) =
(\mathrm{J}(q)^{-1} e_1)^\top K_{\mathrm{joint}}(a) (\mathrm{J}(q)^{-1} e_1)$. -/
theorem planarArmLateralEndpointStiffness_eq_quadForm (p : PlanarArmParams) (q : Fin 2 → ℝ)
    (a : Fin 6 → ℝ) :
    planarArmLateralEndpointStiffness p q a =
      ((planarArmJacobian p q)⁻¹ *ᵥ ![1, 0]) ⬝ᵥ
        (planarArmJointStiffness p a *ᵥ ((planarArmJacobian p q)⁻¹ *ᵥ ![1, 0])) := by
  rw [planarArmLateralEndpointStiffness_def, planarArmEndpointStiffnessMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Nonnegativity of the lateral Cartesian endpoint stiffness whenever $k_{0,i} + k_i a_i \ge 0$. -/
theorem planarArmLateralEndpointStiffness_nonneg {p : PlanarArmParams} {a : Fin 6 → ℝ}
    (hk : ∀ i : Fin 6, 0 ≤ p.k₀ i + p.k i * a i) (q : Fin 2 → ℝ) :
    0 ≤ planarArmLateralEndpointStiffness p q a := by
  rw [planarArmLateralEndpointStiffness_eq_quadForm]
  exact (posSemidef_planarArmJointStiffness hk).dotProduct_mulVec_nonneg _

end MuscleActuators

/-! ### 4. Twelve-Dimensional Augmented State-Space Partially Observed SDE -/

section AugmentedSDE

/-- Controlled drift $f(t, x, u) = (\dot{q}, \ddot{q}, \dot{a}, \dot{z}) \in \mathbb{R}^{12}$
merging `\eqref{eq:RBD}`, `\eqref{eq:act_dyn}`, and `\eqref{eq:aux_dyn}` (line 701 of
`arXiv:2603.04994v1`). -/
def planarArmDrift (p : PlanarArmParams) (_t : ℝ) (x : Fin 12 → ℝ) (u : Fin 6 → ℝ) :
    Fin 12 → ℝ :=
  fun idx ↦
    let q : Fin 2 → ℝ := ![x 0, x 1]
    let dq : Fin 2 → ℝ := ![x 2, x 3]
    let a : Fin 6 → ℝ := fun i ↦ x ⟨4 + i.val, by omega⟩
    let z : Fin 2 → ℝ := ![x 10, x 11]
    let ddq := (planarArmInertia p q)⁻¹ *ᵥ
      (planarArmMuscleTorque p q dq a + planarArmExternalTorque p q -
        planarArmCoriolis p q dq *ᵥ dq)
    if h0 : idx.val < 2 then dq ⟨idx.val, h0⟩
    else if h1 : idx.val < 4 then ddq ⟨idx.val - 2, by omega⟩
    else if h2 : idx.val < 10 then
      (p.γ_act)⁻¹ * (u ⟨idx.val - 4, by omega⟩ - a ⟨idx.val - 4, by omega⟩)
    else (p.ρ_delay)⁻¹ * (q ⟨idx.val - 10, by omega⟩ - z ⟨idx.val - 10, by omega⟩)

theorem planarArmDrift_def (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) (u : Fin 6 → ℝ) :
    planarArmDrift p t x u =
      fun idx ↦
        let q : Fin 2 → ℝ := ![x 0, x 1]
        let dq : Fin 2 → ℝ := ![x 2, x 3]
        let a : Fin 6 → ℝ := fun i ↦ x ⟨4 + i.val, by omega⟩
        let z : Fin 2 → ℝ := ![x 10, x 11]
        let ddq := (planarArmInertia p q)⁻¹ *ᵥ
          (planarArmMuscleTorque p q dq a + planarArmExternalTorque p q -
            planarArmCoriolis p q dq *ᵥ dq)
        if h0 : idx.val < 2 then dq ⟨idx.val, h0⟩
        else if h1 : idx.val < 4 then ddq ⟨idx.val - 2, by omega⟩
        else if h2 : idx.val < 10 then
          (p.γ_act)⁻¹ * (u ⟨idx.val - 4, by omega⟩ - a ⟨idx.val - 4, by omega⟩)
        else (p.ρ_delay)⁻¹ * (q ⟨idx.val - 10, by omega⟩ - z ⟨idx.val - 10, by omega⟩) := by
  unfold planarArmDrift; rfl

@[simp, grind =]
theorem planarArmDrift_apply (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) (u : Fin 6 → ℝ)
    (idx : Fin 12) :
    planarArmDrift p t x u idx =
      (let q : Fin 2 → ℝ := ![x 0, x 1]
       let dq : Fin 2 → ℝ := ![x 2, x 3]
       let a : Fin 6 → ℝ := fun i ↦ x ⟨4 + i.val, by omega⟩
       let z : Fin 2 → ℝ := ![x 10, x 11]
       let ddq := (planarArmInertia p q)⁻¹ *ᵥ
         (planarArmMuscleTorque p q dq a + planarArmExternalTorque p q -
           planarArmCoriolis p q dq *ᵥ dq)
       if h0 : idx.val < 2 then dq ⟨idx.val, h0⟩
       else if h1 : idx.val < 4 then ddq ⟨idx.val - 2, by omega⟩
       else if h2 : idx.val < 10 then
         (p.γ_act)⁻¹ * (u ⟨idx.val - 4, by omega⟩ - a ⟨idx.val - 4, by omega⟩)
       else (p.ρ_delay)⁻¹ * (q ⟨idx.val - 10, by omega⟩ - z ⟨idx.val - 10, by omega⟩)) := by
  unfold planarArmDrift; rfl

/-- Block-diagonal state diffusion matrix $G(t, x, u) \in M_{12,8}(\mathbb{R})$ encoding affine
muscle activation noise $\mathrm{diag}(\sigma_a + \sigma_m a)$ and sensory-integration noise
$\mathrm{diag}(\omega, \omega)$ (line 706 of `arXiv:2603.04994v1`). -/
def planarArmDiff (p : PlanarArmParams) (_t : ℝ) (x : Fin 12 → ℝ) (_u : Fin 6 → ℝ) :
    Matrix (Fin 12) (Fin 8) ℝ :=
  fun r c ↦
    if 4 ≤ r.val ∧ r.val < 10 then
      if c.val < 6 ∧ r.val - 4 = c.val then p.σ_a + p.σ_m * x r else 0
    else if 10 ≤ r.val then
      if 6 ≤ c.val ∧ r.val - 10 = c.val - 6 then p.ω else 0
    else 0

theorem planarArmDiff_def (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) (u : Fin 6 → ℝ) :
    planarArmDiff p t x u =
      fun r c ↦
        if 4 ≤ r.val ∧ r.val < 10 then
          if c.val < 6 ∧ r.val - 4 = c.val then p.σ_a + p.σ_m * x r else 0
        else if 10 ≤ r.val then
          if 6 ≤ c.val ∧ r.val - 10 = c.val - 6 then p.ω else 0
        else 0 := by
  unfold planarArmDiff; rfl

@[simp, grind =]
theorem planarArmDiff_apply (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) (u : Fin 6 → ℝ)
    (r : Fin 12) (c : Fin 8) :
    planarArmDiff p t x u r c =
      (if 4 ≤ r.val ∧ r.val < 10 then
         if c.val < 6 ∧ r.val - 4 = c.val then p.σ_a + p.σ_m * x r else 0
       else if 10 ≤ r.val then
         if 6 ≤ c.val ∧ r.val - 10 = c.val - 6 then p.ω else 0
       else 0) := by
  unfold planarArmDiff; rfl

/-- Observation drift $g(t, x) = z = (x_{10}, x_{11}) \in \mathbb{R}^2$ (line 701 of
`arXiv:2603.04994v1`). -/
def planarArmObsDrift (_p : PlanarArmParams) (_t : ℝ) (x : Fin 12 → ℝ) : Fin 2 → ℝ :=
  ![x 10, x 11]

theorem planarArmObsDrift_def (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) :
    planarArmObsDrift p t x = ![x 10, x 11] := by
  unfold planarArmObsDrift; rfl

@[simp, grind =]
theorem planarArmObsDrift_apply (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) (i : Fin 2) :
    planarArmObsDrift p t x i = (![x 10, x 11] : Fin 2 → ℝ) i := by
  unfold planarArmObsDrift; rfl

/-- Observation diffusion matrix $H(t, x) = \eta I_2 \in M_{2,2}(\mathbb{R})$ (line 717 of
`arXiv:2603.04994v1`). -/
def planarArmObsDiff (p : PlanarArmParams) (_t : ℝ) (_x : Fin 12 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  p.η • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem planarArmObsDiff_def (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) :
    planarArmObsDiff p t x = p.η • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold planarArmObsDiff; rfl

@[simp, grind =]
theorem planarArmObsDiff_apply (p : PlanarArmParams) (t : ℝ) (x : Fin 12 → ℝ) (i j : Fin 2) :
    planarArmObsDiff p t x i j = (p.η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
  unfold planarArmObsDiff; rfl

/-- Complete 12-dimensional partially observed SDE `(n = 12, m = 6, p = 2, k = 8)` for the 2-DOF
6-muscle planar reaching arm with delayed visual and proprioceptive feedback. -/
def planarArmSDE (p : PlanarArmParams) : PartiallyObservedSDE 12 6 2 8 where
  drift := planarArmDrift p
  diff := planarArmDiff p
  obsDrift := planarArmObsDrift p
  obsDiff := planarArmObsDiff p

theorem planarArmSDE_def (p : PlanarArmParams) :
    planarArmSDE p =
      { drift := planarArmDrift p, diff := planarArmDiff p,
        obsDrift := planarArmObsDrift p, obsDiff := planarArmObsDiff p } := by
  unfold planarArmSDE; rfl

@[simp, grind =]
theorem planarArmSDE_drift (p : PlanarArmParams) :
    (planarArmSDE p).drift = planarArmDrift p := by
  unfold planarArmSDE; rfl

@[simp, grind =]
theorem planarArmSDE_diff (p : PlanarArmParams) :
    (planarArmSDE p).diff = planarArmDiff p := by
  unfold planarArmSDE; rfl

@[simp, grind =]
theorem planarArmSDE_obsDrift (p : PlanarArmParams) :
    (planarArmSDE p).obsDrift = planarArmObsDrift p := by
  unfold planarArmSDE; rfl

@[simp, grind =]
theorem planarArmSDE_obsDiff (p : PlanarArmParams) :
    (planarArmSDE p).obsDiff = planarArmObsDiff p := by
  unfold planarArmSDE; rfl

/-- Observation-diffusion invertibility `IsInvertibleObsDiff` for `planarArmSDE p` whenever
`p.η ≠ 0`. -/
theorem isInvertibleObsDiff_planarArmSDE {p : PlanarArmParams} (hη : p.η ≠ 0) :
    (planarArmSDE p).IsInvertibleObsDiff := by
  intro t x
  rw [planarArmSDE_obsDiff, planarArmObsDiff_def, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, isUnit_iff_ne_zero]
  exact pow_ne_zero 2 hη

/-- Equivalent deterministic optimal control state space dimension for the 12-dimensional planar
reaching arm: $\dim_{\mathbb{R}}(\mathrm{AugmentedSymmState}\;12) = 12 \times 14 = 168$
(line 359 of `arXiv:2603.04994v1`). -/
theorem planarArm_augmented_dim :
    Module.finrank ℝ (AugmentedSymmState 12) = 168 :=
  finrank_augmentedSymmState_twelve

end AugmentedSDE

/-! ### 5. Minimum-Jerk Trajectory Tracking Cost Equivalence to Hypothesis `(H)` -/

section TrackingCost

/-- Running state quadratic weight matrix $Q = \mathrm{diag}(10^4, 10^4, 10^2, 10^2, 1_{8\times 8})
\in M_{12,12}(\mathbb{R})$ (line 732 of `arXiv:2603.04994v1`). -/
def planarArmRunningStateWeight : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.diagonal ![10000, 10000, 100, 100, 1, 1, 1, 1, 1, 1, 1, 1]

theorem planarArmRunningStateWeight_def :
    planarArmRunningStateWeight =
      Matrix.diagonal ![10000, 10000, 100, 100, 1, 1, 1, 1, 1, 1, 1, 1] := by
  unfold planarArmRunningStateWeight; rfl

@[simp, grind =]
theorem planarArmRunningStateWeight_apply (i j : Fin 12) :
    planarArmRunningStateWeight i j =
      Matrix.diagonal (![10000, 10000, 100, 100, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 12 → ℝ) i j := by
  unfold planarArmRunningStateWeight; rfl

/-- Terminal state quadratic weight matrix $Q_\psi = \mathrm{diag}(10^4, 10^4, 10^2, 10^2,
0_{8\times 8}) \in M_{12,12}(\mathbb{R})$ (line 732 of `arXiv:2603.04994v1`). -/
def planarArmTerminalStateWeight : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.diagonal ![10000, 10000, 100, 100, 0, 0, 0, 0, 0, 0, 0, 0]

theorem planarArmTerminalStateWeight_def :
    planarArmTerminalStateWeight =
      Matrix.diagonal ![10000, 10000, 100, 100, 0, 0, 0, 0, 0, 0, 0, 0] := by
  unfold planarArmTerminalStateWeight; rfl

@[simp, grind =]
theorem planarArmTerminalStateWeight_apply (i j : Fin 12) :
    planarArmTerminalStateWeight i j =
      Matrix.diagonal (![10000, 10000, 100, 100, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) i j := by
  unfold planarArmTerminalStateWeight; rfl

/-- Symmetry of `planarArmRunningStateWeight`. -/
theorem isSymm_planarArmRunningStateWeight : planarArmRunningStateWeight.IsSymm := by
  rw [planarArmRunningStateWeight_def]; exact Matrix.isSymm_diagonal _

/-- Symmetry of `planarArmTerminalStateWeight`. -/
theorem isSymm_planarArmTerminalStateWeight : planarArmTerminalStateWeight.IsSymm := by
  rw [planarArmTerminalStateWeight_def]; exact Matrix.isSymm_diagonal _

/-- Positive semidefiniteness of `planarArmRunningStateWeight`. -/
theorem posSemidef_planarArmRunningStateWeight : planarArmRunningStateWeight.PosSemidef := by
  rw [planarArmRunningStateWeight_def, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> simp

/-- Positive semidefiniteness of `planarArmTerminalStateWeight`. -/
theorem posSemidef_planarArmTerminalStateWeight : planarArmTerminalStateWeight.PosSemidef := by
  rw [planarArmTerminalStateWeight_def, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> simp

/-- Non-homogeneous `QuadraticBolzaCost 12 6` representing the planar reaching minimum-jerk
reference tracking cost (lines 728–732 of `arXiv:2603.04994v1`). -/
def planarArmTrackingCost (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) : QuadraticBolzaCost 12 6 where
  R := fun _ ↦ 1
  Q := fun _ ↦ planarArmRunningStateWeight
  q := fun t ↦ (-2 : ℝ) • (planarArmRunningStateWeight *ᵥ x_r t)
  r := 0
  Q_ψ := planarArmTerminalStateWeight
  q_ψ := (-2 : ℝ) • (planarArmTerminalStateWeight *ᵥ x_r T)

theorem planarArmTrackingCost_def (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    planarArmTrackingCost x_r T =
      { R := fun _ ↦ 1, Q := fun _ ↦ planarArmRunningStateWeight,
        q := fun t ↦ (-2 : ℝ) • (planarArmRunningStateWeight *ᵥ x_r t),
        r := 0, Q_ψ := planarArmTerminalStateWeight,
        q_ψ := (-2 : ℝ) • (planarArmTerminalStateWeight *ᵥ x_r T) } := by
  unfold planarArmTrackingCost; rfl

@[simp, grind =]
theorem planarArmTrackingCost_R (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    (planarArmTrackingCost x_r T).R = fun _ ↦ 1 := by
  unfold planarArmTrackingCost; rfl

@[simp, grind =]
theorem planarArmTrackingCost_Q (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    (planarArmTrackingCost x_r T).Q = fun _ ↦ planarArmRunningStateWeight := by
  unfold planarArmTrackingCost; rfl

@[simp, grind =]
theorem planarArmTrackingCost_q (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    (planarArmTrackingCost x_r T).q =
      fun t ↦ (-2 : ℝ) • (planarArmRunningStateWeight *ᵥ x_r t) := by
  unfold planarArmTrackingCost; rfl

@[simp, grind =]
theorem planarArmTrackingCost_r (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    (planarArmTrackingCost x_r T).r = 0 := by
  unfold planarArmTrackingCost; rfl

@[simp, grind =]
theorem planarArmTrackingCost_Q_ψ (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    (planarArmTrackingCost x_r T).Q_ψ = planarArmTerminalStateWeight := by
  unfold planarArmTrackingCost; rfl

@[simp, grind =]
theorem planarArmTrackingCost_q_ψ (x_r : ℝ → Fin 12 → ℝ) (T : ℝ) :
    (planarArmTrackingCost x_r T).q_ψ =
      (-2 : ℝ) • (planarArmTerminalStateWeight *ᵥ x_r T) := by
  unfold planarArmTrackingCost; rfl

/-- Regularity Hypothesis $(H)$ for `planarArmTrackingCost x_r T` on `[0, T]` whenever the
reference trajectory `x_r` is continuous on `[0, T]`. -/
theorem planarArmTrackingCost_isRegularOn {x_r : ℝ → Fin 12 → ℝ} {T : ℝ}
    (hx_r : ContinuousOn x_r (Set.Icc 0 T)) :
    (planarArmTrackingCost x_r T).IsRegularOn T := by
  rw [QuadraticBolzaCost.isRegularOn_iff]
  have hlin : Continuous (fun v : Fin 12 → ℝ ↦ (-2 : ℝ) • (planarArmRunningStateWeight *ᵥ v)) :=
    (continuous_const_smul (-2 : ℝ)).comp
      (Matrix.mulVecLin planarArmRunningStateWeight).toContinuousLinearMap.continuous
  refine ⟨continuousOn_const, continuousOn_const, hlin.comp_continuousOn hx_r,
    continuousOn_const, fun _ _ ↦ Matrix.PosDef.one,
    fun _ _ ↦ posSemidef_planarArmRunningStateWeight,
    posSemidef_planarArmTerminalStateWeight⟩

private lemma symm_quad_sub_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (a b : Fin n → ℝ) :
    a ⬝ᵥ (M *ᵥ a) + ((-2 : ℝ) • (M *ᵥ b)) ⬝ᵥ a + b ⬝ᵥ (M *ᵥ b) =
      (a - b) ⬝ᵥ (M *ᵥ (a - b)) := by
  have hsymm : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    calc b ⬝ᵥ (M *ᵥ a) = (b ᵥ* M) ⬝ᵥ a := Matrix.dotProduct_mulVec b M a
      _ = (b ᵥ* Mᵀ) ⬝ᵥ a := by rw [hM.eq]
      _ = (M *ᵥ b) ⬝ᵥ a := by rw [Matrix.vecMul_transpose]
      _ = a ⬝ᵥ (M *ᵥ b) := dotProduct_comm _ _
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    smul_eq_mul, hsymm, dotProduct_comm (M *ᵥ b) a]
  ring

private lemma intervalIntegrable_quad_of_continuousOn {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : ContinuousOn x (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ x t ⬝ᵥ (M *ᵥ x t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hcont : ContinuousOn (fun t ↦ x t ⬝ᵥ (M *ᵥ x t)) (Set.Icc 0 T) := by
    have hpt : (fun t ↦ x t ⬝ᵥ (M *ᵥ x t)) =
        fun t ↦ ∑ i : Fin n, ∑ j : Fin n, M i j * (x t i * x t j) := by
      ext t
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact continuousOn_const.mul
      (((continuous_apply i).comp_continuousOn hx).mul
        ((continuous_apply j).comp_continuousOn hx))
  exact hcont.integrableOn_Icc

/-- **Exact tracking-to-Bolza equivalence identity:**
up to the control-independent constant
$x_r(T)^\top Q_\psi x_r(T) + \int_0^T x_r(t)^\top Q x_r(t)\,dt$ depending only on the
reference trajectory $x_r$, the sample-path Bolza cost
`(planarArmTrackingCost x_r T).pathCost T x u` coincides identically with the minimum-jerk
tracking objective in lines 729–730 of `arXiv:2603.04994v1`. -/
theorem planarArmTrackingCost_pathCost_add_ref_eq {x_r x : ℝ → Fin 12 → ℝ}
    {u : ℝ → Fin 6 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx_r : ContinuousOn x_r (Set.Icc 0 T)) (hx : ContinuousOn x (Set.Icc 0 T))
    (hu : MemOpenLoopL2 T u) :
    (planarArmTrackingCost x_r T).pathCost T x u +
        (x_r T ⬝ᵥ (planarArmTerminalStateWeight *ᵥ x_r T) +
          ∫ t in (0 : ℝ)..T, x_r t ⬝ᵥ (planarArmRunningStateWeight *ᵥ x_r t)) =
      (x T - x_r T) ⬝ᵥ (planarArmTerminalStateWeight *ᵥ (x T - x_r T)) +
        ∫ t in (0 : ℝ)..T,
          ((x t - x_r t) ⬝ᵥ (planarArmRunningStateWeight *ᵥ (x t - x_r t)) +
            u t ⬝ᵥ ((1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ u t)) := by
  have hrun_int : IntervalIntegrable
      (fun t ↦ (planarArmTrackingCost x_r T).runningCost t (x t) (u t)) volume 0 T :=
    intervalIntegrable_runningCost hT (planarArmTrackingCost_isRegularOn hx_r) hx hu
  have href_int : IntervalIntegrable
      (fun t ↦ x_r t ⬝ᵥ (planarArmRunningStateWeight *ᵥ x_r t)) volume 0 T :=
    intervalIntegrable_quad_of_continuousOn hT hx_r
  rw [QuadraticBolzaCost.pathCost_apply, QuadraticBolzaCost.terminalCost_apply,
    planarArmTrackingCost_Q_ψ, planarArmTrackingCost_q_ψ]
  have hterm : x T ⬝ᵥ (planarArmTerminalStateWeight *ᵥ x T) +
      ((-2 : ℝ) • (planarArmTerminalStateWeight *ᵥ x_r T)) ⬝ᵥ x T +
      x_r T ⬝ᵥ (planarArmTerminalStateWeight *ᵥ x_r T) =
      (x T - x_r T) ⬝ᵥ (planarArmTerminalStateWeight *ᵥ (x T - x_r T)) :=
    symm_quad_sub_eq isSymm_planarArmTerminalStateWeight (x T) (x_r T)
  have hint :
      (∫ t in (0 : ℝ)..T, (planarArmTrackingCost x_r T).runningCost t (x t) (u t)) +
        (∫ t in (0 : ℝ)..T, x_r t ⬝ᵥ (planarArmRunningStateWeight *ᵥ x_r t)) =
      ∫ t in (0 : ℝ)..T,
        ((x t - x_r t) ⬝ᵥ (planarArmRunningStateWeight *ᵥ (x t - x_r t)) +
          u t ⬝ᵥ ((1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ u t)) := by
    rw [← intervalIntegral.integral_add hrun_int href_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [QuadraticBolzaCost.runningCost_apply, planarArmTrackingCost_R,
      planarArmTrackingCost_Q, planarArmTrackingCost_q, planarArmTrackingCost_r,
      Pi.zero_apply, zero_dotProduct, add_zero]
    have hq := symm_quad_sub_eq isSymm_planarArmRunningStateWeight (x t) (x_r t)
    linarith
  linarith

end TrackingCost

end Papers.arxiv_2603_04994
