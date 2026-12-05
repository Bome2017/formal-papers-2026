module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Alexandre Anahory
   Simoes, Leonardo Colombo, "Safety-Critical Control for Quadrotor UAVs via Decentralized
   Navigation Functions", arXiv:2608.13507 (v1), https://arxiv.org/abs/2608.13507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13507.QuadrotorDynamics
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Decentralized Navigation Functions and Thrust–Attitude Implementation

Formalizes Section III of Omayra Yago Nieto, Alexandre Anahory
Simoes, and Leonardo Colombo, *Safety-Critical Control for Quadrotor UAVs via Decentralized
Navigation Functions* (`arXiv:2608.13507v1`, `12ago26.tex`):

1. **Decentralized navigation configuration space and potentials (Assumption 3.1)**:
   neighborhood inclusion `navConfigSpace_subset_pos_dist` (`d_nav < d_min`), bounds and goal
   vanishing for `diffeoNavPotential` (`diffeoNavPotential_nonneg`, `diffeoNavPotential_le_one`,
   `diffeoNavPotential_eq_zero_of_goal_inactive`), `IsDecentralizedNavFunction` accessors
   (including `IsDecentralizedNavFunction.hasGradientAt`), and a concrete quadratic-goal instance
   `isDecentralizedNavFunction_quadraticGoal`.
2. **Fully actuated reference dynamics, desired acceleration, and geometric tracking**:
   inverse relation `desiredAccel_rearrange` (`mᵢ a_{d,i}(x) + mᵢ g + μ_{f,i}(xᵢ) = Fᵢ^{nav}(x)`),
   unit desired thrust direction `norm_desiredThrustDir`, orthogonal projection property
   `nominalThrust_rotAct_eq_proj`, and equilibrium identities for `attitudeTrackingError`,
   `angVelTrackingError`, and `nominalTorque`.
3. **Thrust–attitude implementation error (Proposition 3.2, )**:
   exact implemented translational dynamics `implemented_nav_dynamics_eq`, orthogonal-component
   decomposition `attitudeImplError_eq_orthogonal_component`, exact angle identity
   `norm_attitudeImplError_eq_sin_angle` (`‖eᵢ^{att}‖ = mᵢ ‖a_{d,i}‖ sin θᵢ`), chord-angle
   inequality `sin_angle_le_norm_sub_of_unit`, upper bound `norm_attitudeImplError_le`, the
   complete implementation error theorem `proposition_implementation_error`, and its
   specialization `proposition_implementation_error_navForce` to `navForce`.

## Main declarations

- `navConfigSpace_subset_pos_dist`, `config_mem_navConfigSpace_of_mem_teamSafeSet`,
  `diffeoNavPotential_nonneg`, `diffeoNavPotential_le_one`,
  `diffeoNavPotential_eq_zero_of_goal_inactive`, `IsDecentralizedNavFunction.nonneg`,
  `IsDecentralizedNavFunction.eq_zero_of_goal`, `IsDecentralizedNavFunction.hasGradientAt`,
  `IsDecentralizedNavFunction.grad_local`, `isDecentralizedNavFunction_quadraticGoal`.
- `desiredAccel_rearrange`, `norm_desiredThrustDir`, `norm_smul_desiredThrustDir`,
  `nominalThrust_rotAct_eq_proj`, `attitudeImplError_eq_zero_of_aligned`,
  `attitudeTrackingError_self`, `angVelTrackingError_self`, `nominalTorque_equilibrium`.
- `implemented_nav_dynamics_eq`, `attitudeImplError_eq_orthogonal_component`,
  `norm_attitudeImplError_eq_sin_angle`, `sin_angle_le_norm_sub_of_unit`,
  `norm_attitudeImplError_le`, `proposition_implementation_error`,
  `proposition_implementation_error_navForce`.

## Source correspondence

`12ago26.tex`, Section III:
- Configuration space $\mathcal{Q}_{\rm nav}$, Assumption 3.1,
  and `\eqref{eq:decentralized_navigation_function}`: `navConfigSpace_subset_pos_dist`,
  `IsDecentralizedNavFunction`, `diffeoNavPotential_nonneg`, `diffeoNavPotential_le_one`,
  `diffeoNavPotential_eq_zero_of_goal_inactive`, `isDecentralizedNavFunction_quadraticGoal`.
- Equations `\eqref{eq:nav_force}`–`\eqref{eq:nominal_thrust}` and geometric attitude tracking:
  `desiredAccel_rearrange`, `norm_desiredThrustDir`, `nominalThrust_rotAct_eq_proj`,
  `attitudeTrackingError_self`, `angVelTrackingError_self`, `nominalTorque_equilibrium`.
- Proposition 3.2 (, equations
  `\eqref{eq:thrust_direction_error}`–`\eqref{eq:att_error_bound}`):
  `proposition_implementation_error`, `proposition_implementation_error_navForce`.

## Formalization Notes

None.
-/

public section

open InnerProductGeometry Set
open scoped Matrix

namespace Papers.arxiv_2608_13507

/-! ### 1. Decentralized navigation configuration space and potentials -/

section DecentralizedNavigation

/-- Every configuration `g ∈ Q_nav` maintains strict pairwise separation `‖pᵢ - pⱼ‖ > d_nav`
across all graph edges `(i, j) ∈ E`. -/
theorem navConfigSpace_subset_pos_dist {V : Type*} {G : SimpleGraph V} {dNav : ℝ}
    {g : V → QuadrotorConfig} (hg : g ∈ NavConfigSpace G dNav) {i j : V} (hadj : G.Adj i j) :
    dNav < ‖(g i).pos - (g j).pos‖ :=
  (mem_navConfigSpace_iff.mp hg).2 i j hadj

/-- Every team state `x ∈ TeamSafeSet G dMin` with `dNav < dMin` projects into `NavConfigSpace`. -/
theorem config_mem_navConfigSpace_of_mem_teamSafeSet {V : Type*} {G : SimpleGraph V}
    {dNav dMin : ℝ} (hd : dNav < dMin) {x : V → QuadrotorState}
    (hatt : ∀ i, IsValidAttitude (x i).attitude) (hx : x ∈ TeamSafeSet G dMin) :
    (fun i ↦ (x i).config) ∈ NavConfigSpace G dNav :=
  ⟨hatt, fun _ _ hadj ↦ hd.trans_le (norm_sub_ge_of_mem_teamSafeSet hx hadj)⟩

/-- Nonnegativity of the Rimon–Koditschek-type decentralized navigation potential when
`γ_{d,i} ≥ 0`, `cᵢ(Gᵢ) ≥ 0`, and `Gᵢ ≥ 0`. -/
theorem diffeoNavPotential_nonneg {κ γd cG Gval : ℝ}
    (hγ : 0 ≤ γd) (hc : 0 ≤ cG) (hG : 0 ≤ Gval) :
    0 ≤ diffeoNavPotential κ γd cG Gval := by
  rw [diffeoNavPotential_apply]
  have hnum : 0 ≤ γd + cG := add_nonneg hγ hc
  have hden : 0 ≤ ((γd + cG) ^ κ + Gval) ^ (1 / κ) :=
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hnum κ) hG) (1 / κ)
  exact div_nonneg hnum hden

/-- Upper bound `ψᵢ(g) ≤ 1` for the decentralized navigation potential when `κ > 0`, `γ_{d,i} ≥ 0`,
`cᵢ(Gᵢ) ≥ 0`, and `Gᵢ ≥ 0`. -/
theorem diffeoNavPotential_le_one {κ γd cG Gval : ℝ}
    (hκ : 0 < κ) (hγ : 0 ≤ γd) (hc : 0 ≤ cG) (hG : 0 ≤ Gval) :
    diffeoNavPotential κ γd cG Gval ≤ 1 := by
  rw [diffeoNavPotential_apply]
  have hnum : 0 ≤ γd + cG := add_nonneg hγ hc
  have hpow : 0 ≤ (γd + cG) ^ κ := Real.rpow_nonneg hnum κ
  have hden_pos : 0 ≤ ((γd + cG) ^ κ + Gval) ^ (1 / κ) :=
    Real.rpow_nonneg (add_nonneg hpow hG) (1 / κ)
  by_cases hzero : γd + cG = 0
  · simp [hzero]
  · have hnum_pos : 0 < γd + cG := lt_of_le_of_ne hnum (Ne.symm hzero)
    have hbase_le : (γd + cG) ^ κ ≤ (γd + cG) ^ κ + Gval := le_add_of_nonneg_right hG
    have hrpow_le : ((γd + cG) ^ κ) ^ (1 / κ) ≤ ((γd + cG) ^ κ + Gval) ^ (1 / κ) :=
      Real.rpow_le_rpow hpow hbase_le (by positivity)
    rw [← Real.rpow_mul hnum, mul_one_div_cancel hκ.ne', Real.rpow_one] at hrpow_le
    exact (div_le_one (hnum_pos.trans_le hrpow_le)).mpr hrpow_le

/-- Vanishing of the decentralized navigation potential when `κ > 0`, `γ_{d,i}(gᵢ) = 0`,
`cᵢ(Gᵢ) = 0`, and `Gᵢ > 0` (so the denominator is strictly positive). -/
theorem diffeoNavPotential_eq_zero_of_goal_inactive {κ γd cG Gval : ℝ}
    (hκ : 0 < κ) (hγ : γd = 0) (hc : cG = 0) (hG : 0 < Gval) :
    diffeoNavPotential κ γd cG Gval = 0 := by
  rw [diffeoNavPotential_apply, hγ, hc, add_zero, Real.zero_rpow hκ.ne', zero_add]
  have hden : 0 < Gval ^ (1 / κ) := Real.rpow_pos_of_pos hG (1 / κ)
  exact zero_div _

theorem IsDecentralizedNavFunction.nonneg {V : Type*} {G : SimpleGraph V} {dNav : ℝ}
    {gDesired : V → QuadrotorConfig} {activeRelation : V → (V → QuadrotorConfig) → Prop}
    {ψ : V → (V → QuadrotorConfig) → ℝ}
    {gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDecentralizedNavFunction G dNav gDesired activeRelation ψ gradPos)
    (i : V) {g : V → QuadrotorConfig} (hg : g ∈ NavConfigSpace G dNav) :
    0 ≤ ψ i g :=
  h.1 i g hg

theorem IsDecentralizedNavFunction.eq_zero_of_goal {V : Type*} {G : SimpleGraph V} {dNav : ℝ}
    {gDesired : V → QuadrotorConfig} {activeRelation : V → (V → QuadrotorConfig) → Prop}
    {ψ : V → (V → QuadrotorConfig) → ℝ}
    {gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDecentralizedNavFunction G dNav gDesired activeRelation ψ gradPos)
    (i : V) {g : V → QuadrotorConfig} (hg : g ∈ NavConfigSpace G dNav)
    (hgoal : g i = gDesired i) (hinact : ¬ activeRelation i g) :
    ψ i g = 0 :=
  h.2.1 i g hg hgoal hinact

theorem IsDecentralizedNavFunction.hasGradientAt {V : Type*} {G : SimpleGraph V} {dNav : ℝ}
    {gDesired : V → QuadrotorConfig} {activeRelation : V → (V → QuadrotorConfig) → Prop}
    {ψ : V → (V → QuadrotorConfig) → ℝ}
    {gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDecentralizedNavFunction G dNav gDesired activeRelation ψ gradPos)
    (i : V) {g : V → QuadrotorConfig} (hg : g ∈ NavConfigSpace G dNav) :
    HasGradientAt
      (fun p ↦ ψ i (by classical exact fun k ↦ if k = i then ⟨(g i).attitude, p⟩ else g k))
      (gradPos i g) (g i).pos :=
  h.2.2.1 i g hg

theorem IsDecentralizedNavFunction.grad_local {V : Type*} {G : SimpleGraph V} {dNav : ℝ}
    {gDesired : V → QuadrotorConfig} {activeRelation : V → (V → QuadrotorConfig) → Prop}
    {ψ : V → (V → QuadrotorConfig) → ℝ}
    {gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3)}
    (h : IsDecentralizedNavFunction G dNav gDesired activeRelation ψ gradPos)
    (i : V) {g₁ g₂ : V → QuadrotorConfig}
    (hg₁ : g₁ ∈ NavConfigSpace G dNav) (hg₂ : g₂ ∈ NavConfigSpace G dNav)
    (hi : g₁ i = g₂ i) (hnb : ∀ j, G.Adj i j → g₁ j = g₂ j) :
    gradPos i g₁ = gradPos i g₂ :=
  h.2.2.2 i g₁ hg₁ g₂ hg₂ hi hnb

/-- Concrete quadratic goal potential `ψᵢ(g) = (1/2) ‖pᵢ - p_{d,i}‖²` with exact position
gradient `∇_{pᵢ} ψᵢ(g) = pᵢ - p_{d,i}` satisfies `IsDecentralizedNavFunction`. -/
theorem isDecentralizedNavFunction_quadraticGoal {V : Type*}
    (G : SimpleGraph V) (dNav : ℝ) (gDesired : V → QuadrotorConfig) :
    IsDecentralizedNavFunction G dNav gDesired (fun _ _ ↦ False)
      (fun i g ↦ (1 / 2 : ℝ) * ‖(g i).pos - (gDesired i).pos‖ ^ 2)
      (fun i g ↦ (g i).pos - (gDesired i).pos) := by
  refine ⟨fun i g _ ↦ by positivity, fun i g _ hgoal _ ↦ by simp [hgoal],
    fun i g _ ↦ ?_, fun i _ _ _ _ hi _ ↦ by simp [hi]⟩
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p - (gDesired i).pos)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (g i).pos :=
    (hasFDerivAt_id (g i).pos).sub_const (gDesired i).pos
  have hin := (h1.inner ℝ h1).const_mul (1 / 2 : ℝ)
  simp_rw [real_inner_self_eq_norm_sq] at hin
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [↓reduceIte]
  refine hin.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, fderivInnerCLM_apply, real_inner_comm v]
  ring

end DecentralizedNavigation

/-! ### 2. Desired acceleration, unit thrust direction, and nominal control -/

section DesiredAccelerationAndThrust

/-- Algebraic rearrangement `mᵢ a_{d,i}(x) + mᵢ g + μ_{f,i}(xᵢ) = Fᵢ^{nav}(x)` for `mᵢ ≠ 0`. -/
theorem desiredAccel_rearrange {V : Type*} {params : QuadrotorParams} (hm : params.mass ≠ 0)
    (forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3))
    (meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (i : V) (x : V → QuadrotorState) :
    params.mass • desiredAccel params forceNav meanForce i x +
        params.mass • params.gravity + meanForce (x i) =
      forceNav x := by
  rw [desiredAccel_apply, smul_sub, smul_smul, mul_one_div_cancel hm, one_smul]
  abel

/-- Whenever `a_{d,i} ≠ 0`, the desired thrust direction `b_{3c,i} = a_{d,i} / ‖a_{d,i}‖` has
unit Euclidean norm. -/
theorem norm_desiredThrustDir {aDes : EuclideanSpace ℝ (Fin 3)} (ha : aDes ≠ 0) :
    ‖desiredThrustDir aDes‖ = 1 := by
  rw [desiredThrustDir_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

/-- Decomposition `a_{d,i} = ‖a_{d,i}‖ b_{3c,i}` when `a_{d,i} ≠ 0`. -/
theorem norm_smul_desiredThrustDir {aDes : EuclideanSpace ℝ (Fin 3)} (ha : aDes ≠ 0) :
    ‖aDes‖ • desiredThrustDir aDes = aDes := by
  rw [desiredThrustDir_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]

/-- The nominal applied force `fᵢ^{nom} Rᵢ e₃` is the orthogonal projection of `mᵢ a_{d,i}` onto
`span{Rᵢ e₃}`. -/
theorem nominalThrust_rotAct_eq_proj (mass : ℝ) (aDes : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    nominalThrust mass aDes R • rotAct R e3Vec =
      inner ℝ (mass • aDes) (rotAct R e3Vec) • rotAct R e3Vec := by
  rw [nominalThrust_apply, inner_smul_left, RCLike.conj_to_real, mul_smul]

/-- When `a_{d,i} ≠ 0` and `Rᵢ e₃ = b_{3c,i}`, the attitude implementation error `eᵢ^{att}`
vanishes identically. -/
theorem attitudeImplError_eq_zero_of_aligned (mass : ℝ) {aDes : EuclideanSpace ℝ (Fin 3)}
    (ha : aDes ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (halign : rotAct R e3Vec = desiredThrustDir aDes) :
    attitudeImplError mass aDes R = 0 := by
  rw [attitudeImplError_apply]
  nth_rw 1 [← norm_smul_desiredThrustDir ha]
  rw [halign, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_desiredThrustDir ha, one_pow, mul_one, norm_smul_desiredThrustDir ha, sub_self, smul_zero]

/-- When actual attitude equals commanded attitude (`Rᵢ = R_{c,i}`), the geometric attitude
tracking error `e_{R,i}` vanishes. -/
theorem attitudeTrackingError_self (R : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeTrackingError R R = 0 := by
  rw [attitudeTrackingError_apply, sub_self, smul_zero, ← map_zero (TauCeti.crossProductMatrix ℝ),
    PaperLib.Dynamics.skewAxialVec_crossProductMatrix]
  rfl

/-- When `Rᵢ ∈ SO(3)` equals `R_{c,i}` and `Ωᵢ = Ω_{c,i}`, the angular-velocity tracking error
`e_{Ω,i}` vanishes. -/
theorem angVelTrackingError_self {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsValidAttitude R)
    (Omega : EuclideanSpace ℝ (Fin 3)) :
    angVelTrackingError R R Omega Omega = 0 := by
  have horth : Rᵀ * R = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hR.1)
  simp [angVelTrackingError_apply, horth]

/-- At an attitude equilibrium `Rᵢ = R_{c,i}`, `Ωᵢ = 0`, `Ω_{c,i} = 0`, `Ω̇_{c,i} = 0`, the
geometric tracking torque reduces to exact disturbance mean cancellation `-μ_{τ,i}(xᵢ)`. -/
theorem nominalTorque_equilibrium (kR kOmega : ℝ) (params : QuadrotorParams)
    (meanTorque : QuadrotorState → EuclideanSpace ℝ (Fin 3))
    (xi : QuadrotorState) (hOmega : xi.angVel = 0) :
    nominalTorque kR kOmega params meanTorque xi xi.attitude 0 0 = -meanTorque xi := by
  simp [nominalTorque_def, angVelTrackingError_apply, hOmega]

end DesiredAccelerationAndThrust

/-! ### 3. Thrust–attitude implementation error (Proposition 3.2) -/

section ImplementationError

/-- Translational dynamics identity under nominal thrust `fᵢ^{nom} = mᵢ a_{d,i}ᵀ Rᵢ e₃`:
`mᵢ v̇ᵢ = Fᵢ^{nav}(x) + eᵢ^{att}(x) + eᵢ^{GP}(xᵢ)`. -/
theorem implemented_nav_dynamics_eq {V : Type*} {params : QuadrotorParams} (hm : params.mass ≠ 0)
    {forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3)}
    {meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    (i : V) {x : ℝ → V → QuadrotorState} {u : ℝ → QuadrotorInput} {t : ℝ}
    (hd : HasQuadrotorDynamics params forceDist torqueDist (fun s ↦ x s i) u t)
    (hnom : (u t).thrust =
      nominalThrust params.mass (desiredAccel params forceNav meanForce i (x t))
        (x t i).attitude) :
    params.mass • deriv (fun s ↦ (x s i).vel) t =
      forceNav (x t) +
        attitudeImplError params.mass (desiredAccel params forceNav meanForce i (x t))
          (x t i).attitude +
        gpForceError forceDist meanForce (x t i) := by
  set aDes := desiredAccel params forceNav meanForce i (x t)
  rw [hd.trans_eq hm, hnom, nominalThrust_apply, mul_smul, attitudeImplError_apply,
    gpForceError_apply, smul_sub]
  have hrearr := desiredAccel_rearrange hm forceNav meanForce i (x t)
  calc params.mass •
          (inner ℝ aDes (rotAct (x t i).attitude e3Vec) • rotAct (x t i).attitude e3Vec) +
        params.mass • params.gravity + forceDist (x t i)
      = (params.mass • aDes + params.mass • params.gravity + meanForce (x t i)) +
          (params.mass •
              (inner ℝ aDes (rotAct (x t i).attitude e3Vec) • rotAct (x t i).attitude e3Vec) -
            params.mass • aDes) +
          (forceDist (x t i) - meanForce (x t i)) := by abel
    _ = forceNav (x t) +
          (params.mass •
              (inner ℝ aDes (rotAct (x t i).attitude e3Vec) • rotAct (x t i).attitude e3Vec) -
            params.mass • aDes) +
          (forceDist (x t i) - meanForce (x t i)) := by rw [hrearr]

/-- Orthogonal-component decomposition of `eᵢ^{att}`:
`eᵢ^{att}(x) = mᵢ ‖a_{d,i}(x)‖ ((b_{3c,i}ᵀ uᵢ) uᵢ - b_{3c,i})`. -/
theorem attitudeImplError_eq_orthogonal_component (mass : ℝ)
    {aDes : EuclideanSpace ℝ (Fin 3)} (ha : aDes ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    attitudeImplError mass aDes R =
      (mass * ‖aDes‖) •
        (inner ℝ (desiredThrustDir aDes) (rotAct R e3Vec) • rotAct R e3Vec -
          desiredThrustDir aDes) := by
  rw [attitudeImplError_apply]
  conv_lhs => rw [← norm_smul_desiredThrustDir ha]
  rw [inner_smul_left, RCLike.conj_to_real, mul_smul, ← smul_sub, mul_smul]

/-- For unit vectors `u, b` in a real inner product space,
`‖(⟪b, u⟫) • u - b‖ = sin (angle u b)`. -/
private lemma norm_orth_proj_sub_eq_sin_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u b : E} (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) :
    ‖inner ℝ b u • u - b‖ = Real.sin (angle u b) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have hu_in : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hb_in : inner ℝ b b = 1 := by
    rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hsq : ‖inner ℝ b u • u - b‖ ^ 2 = 1 - inner ℝ u b * inner ℝ u b := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, hu_in, hb_in, real_inner_comm b u]
    ring
  have hnonneg : 0 ≤ 1 - inner ℝ u b * inner ℝ u b := by
    nlinarith [sq_nonneg ‖inner ℝ b u • u - b‖]
  rw [sin_angle hu0 hb0, hu, hb, mul_one, div_one, hu_in, hb_in, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Exact angle identity `‖eᵢ^{att}(x)‖ = mᵢ ‖a_{d,i}(x)‖ sin θᵢ`, where
`θᵢ = angle (Rᵢ e₃) b_{3c,i} ∈ [0, π]`. -/
theorem norm_attitudeImplError_eq_sin_angle {mass : ℝ} (hm : 0 < mass)
    {aDes : EuclideanSpace ℝ (Fin 3)} (ha : aDes ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsValidAttitude R) :
    ‖attitudeImplError mass aDes R‖ =
      mass * ‖aDes‖ * Real.sin (angle (rotAct R e3Vec) (desiredThrustDir aDes)) := by
  rw [attitudeImplError_eq_orthogonal_component mass ha R, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hm.le (norm_nonneg aDes)),
    norm_orth_proj_sub_eq_sin_angle (norm_rotAct_e3 hR) (norm_desiredThrustDir ha)]

/-- Chord–angle inequality for unit vectors `u, b` (`‖u‖ = ‖b‖ = 1`):
`sin (angle u b) ≤ ‖u - b‖`. -/
theorem sin_angle_le_norm_sub_of_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u b : E} (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) :
    Real.sin (angle u b) ≤ ‖u - b‖ := by
  rw [← norm_orth_proj_sub_eq_sin_angle hu hb]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hu_in : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hb_in : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have h1 : ‖inner ℝ b u • u - b‖ ^ 2 = 1 - inner ℝ u b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, hu_in, hb_in, real_inner_comm b u]
    ring
  have h2 : ‖u - b‖ ^ 2 = 2 - 2 * inner ℝ u b := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [hu_in, hb_in, real_inner_comm b u]
    ring
  rw [h1, h2]
  nlinarith [sq_nonneg (1 - inner ℝ u b)]

/-- Upper bound: if `‖Rᵢ e₃ - b_{3c,i}‖ ≤ εᵢ`, then `‖eᵢ^{att}(x)‖ ≤ mᵢ ‖a_{d,i}(x)‖ εᵢ`. -/
theorem norm_attitudeImplError_le {mass ε : ℝ} (hm : 0 < mass)
    {aDes : EuclideanSpace ℝ (Fin 3)} (ha : aDes ≠ 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsValidAttitude R)
    (herr : ‖rotAct R e3Vec - desiredThrustDir aDes‖ ≤ ε) :
    ‖attitudeImplError mass aDes R‖ ≤ mass * ‖aDes‖ * ε := by
  rw [norm_attitudeImplError_eq_sin_angle hm ha hR]
  exact mul_le_mul_of_nonneg_left
    ((sin_angle_le_norm_sub_of_unit (norm_rotAct_e3 hR) (norm_desiredThrustDir ha)).trans herr)
    (mul_nonneg hm.le (norm_nonneg aDes))

/-- Thrust–attitude implementation error decomposition and bound: for agent `i` under nominal
thrust `fᵢ^{nom} = mᵢ a_{d,i}(x)ᵀ Rᵢ e₃` with `a_{d,i}(x) ≠ 0` and `‖Rᵢ e₃ - b_{3c,i}(x)‖ ≤ εᵢ`,
1. `mᵢ v̇ᵢ = Fᵢ^{nav}(x) + eᵢ^{att}(x) + eᵢ^{GP}(xᵢ)`.
2. `‖eᵢ^{att}(x)‖ = mᵢ ‖a_{d,i}(x)‖ sin θᵢ ≤ mᵢ ‖a_{d,i}(x)‖ εᵢ`.
3. If `eᵢ^{GP}(xᵢ) = 0` and `Rᵢ e₃ = b_{3c,i}(x)`, then the closed-loop translational dynamics
   coincide with the fully actuated reference dynamics `mᵢ v̇ᵢ = Fᵢ^{nav}(x)`. -/
theorem proposition_implementation_error {V : Type*} {params : QuadrotorParams}
    (hm : 0 < params.mass)
    {forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {forceNav : (V → QuadrotorState) → EuclideanSpace ℝ (Fin 3)}
    {meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    (i : V) {x : ℝ → V → QuadrotorState} {u : ℝ → QuadrotorInput} {t ε : ℝ}
    (hd : HasQuadrotorDynamics params forceDist torqueDist (fun s ↦ x s i) u t)
    (hnom : (u t).thrust =
      nominalThrust params.mass (desiredAccel params forceNav meanForce i (x t))
        (x t i).attitude)
    (ha : desiredAccel params forceNav meanForce i (x t) ≠ 0)
    (herr : ‖rotAct (x t i).attitude e3Vec -
      desiredThrustDir (desiredAccel params forceNav meanForce i (x t))‖ ≤ ε) :
    (params.mass • deriv (fun s ↦ (x s i).vel) t =
        forceNav (x t) +
          attitudeImplError params.mass (desiredAccel params forceNav meanForce i (x t))
            (x t i).attitude +
          gpForceError forceDist meanForce (x t i)) ∧
      (‖attitudeImplError params.mass (desiredAccel params forceNav meanForce i (x t))
          (x t i).attitude‖ =
        params.mass * ‖desiredAccel params forceNav meanForce i (x t)‖ *
          Real.sin (angle (rotAct (x t i).attitude e3Vec)
            (desiredThrustDir (desiredAccel params forceNav meanForce i (x t)))) ∧
       ‖attitudeImplError params.mass (desiredAccel params forceNav meanForce i (x t))
          (x t i).attitude‖ ≤
        params.mass * ‖desiredAccel params forceNav meanForce i (x t)‖ * ε) ∧
      (gpForceError forceDist meanForce (x t i) = 0 →
        rotAct (x t i).attitude e3Vec =
          desiredThrustDir (desiredAccel params forceNav meanForce i (x t)) →
        IsFullyActuatedRefDynamics params.mass forceNav i x t) := by
  have hk := (hasQuadrotorDynamics_iff.mp hd).1
  have hR := (hasQuadrotorKinematics_iff.mp hk).1
  refine ⟨implemented_nav_dynamics_eq hm.ne' i hd hnom,
    ⟨norm_attitudeImplError_eq_sin_angle hm ha hR, norm_attitudeImplError_le hm ha hR herr⟩,
    fun hgp halign ↦ ?_⟩
  have htrans := implemented_nav_dynamics_eq hm.ne' i hd hnom
  rw [attitudeImplError_eq_zero_of_aligned params.mass ha halign, hgp, add_zero, add_zero]
    at htrans
  have hderiv : deriv (fun s ↦ (x s i).vel) t = (1 / params.mass) • forceNav (x t) := by
    calc deriv (fun s ↦ (x s i).vel) t
        = (1 / params.mass) • (params.mass • deriv (fun s ↦ (x s i).vel) t) := by
            rw [smul_smul, one_div_mul_cancel hm.ne', one_smul]
      _ = (1 / params.mass) • forceNav (x t) := by rw [htrans]
  rw [isFullyActuatedRefDynamics_iff, ← hderiv]
  exact (hasQuadrotorDynamics_iff.mp hd).2.1.differentiableAt.hasDerivAt

/-- Specialization of `proposition_implementation_error` to the decentralized navigation feedback
force `navForce kp kv gradPos i`. -/
theorem proposition_implementation_error_navForce {V : Type*} {params : QuadrotorParams}
    (hm : 0 < params.mass) (kp kv : ℝ)
    (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3))
    {forceDist torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    {meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3)}
    (i : V) {x : ℝ → V → QuadrotorState} {u : ℝ → QuadrotorInput} {t ε : ℝ}
    (hd : HasQuadrotorDynamics params forceDist torqueDist (fun s ↦ x s i) u t)
    (hnom : (u t).thrust =
      nominalThrust params.mass
        (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t)) (x t i).attitude)
    (ha : desiredAccel params (navForce kp kv gradPos i) meanForce i (x t) ≠ 0)
    (herr : ‖rotAct (x t i).attitude e3Vec -
      desiredThrustDir (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t))‖ ≤ ε) :
    (params.mass • deriv (fun s ↦ (x s i).vel) t =
        navForce kp kv gradPos i (x t) +
          attitudeImplError params.mass
            (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t))
            (x t i).attitude +
          gpForceError forceDist meanForce (x t i)) ∧
      (‖attitudeImplError params.mass
          (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t))
          (x t i).attitude‖ =
        params.mass *
          ‖desiredAccel params (navForce kp kv gradPos i) meanForce i (x t)‖ *
          Real.sin (angle (rotAct (x t i).attitude e3Vec)
            (desiredThrustDir
              (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t)))) ∧
       ‖attitudeImplError params.mass
          (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t))
          (x t i).attitude‖ ≤
        params.mass *
          ‖desiredAccel params (navForce kp kv gradPos i) meanForce i (x t)‖ * ε) ∧
      (gpForceError forceDist meanForce (x t i) = 0 →
        rotAct (x t i).attitude e3Vec =
          desiredThrustDir (desiredAccel params (navForce kp kv gradPos i) meanForce i (x t)) →
        IsFullyActuatedRefDynamics params.mass (navForce kp kv gradPos i) i x t) :=
  proposition_implementation_error hm i hd hnom ha herr

end ImplementationError

end Papers.arxiv_2608_13507
