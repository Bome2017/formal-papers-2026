module
/- Source paper attribution (adapted work):
   Adapted from Navot Israeli, Vitaly Shaferman, Oded Golan (https://arxiv.org/abs/2606.13012v1);
   copyright (c) 2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2606_13012/README.md. -/
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Navot Israeli, Vitaly Shaferman, and Oded Golan,
"Flyby Distance Pursuit for Guarding a Target with an Inferior Guard", arXiv:2606.13012 (v1),
https://arxiv.org/abs/2606.13012v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2606_13012.BZBGeometry
public import Papers.arxiv_2606_13012.FlybyDistance
public import Papers.arxiv_2606_13012.Kinematics
/-!
# Differential-Game Hamiltonian, Optimal Controls, and Two-Point Boundary Value Problem

Formalizes the Pontryagin–Isaacs optimal control and differential-game structure of planar Flyby
Distance Pursuit (`arXiv:2606.13012v1`), connecting the nondimensionalized aerodynamic kinematics
and smoothed flyby-distance variable to the game Hamiltonian, adjoint costate differential
equations, closed-form moderated angle-of-attack controls, transversality conditions, and the
complete 19-condition Two-Point Boundary Value Problem (TPBVP).

## Main declarations

- **Game state, costate, pairing, and state vector field**: `Dynamics.FBDPState`,
  `Dynamics.FBDPState.pos`, `Dynamics.FBDPState.vel`, `Dynamics.FBDPCostate`,
  `Dynamics.FBDPCostate.posCostate`, `Dynamics.FBDPCostate.velCostate`, `Dynamics.fbdpPairing`,
  `Dynamics.fbdpStateRHS`.
- **Mayer terminal cost, termination manifold, and transversality**: `Dynamics.fbdpMayerCost`,
  `Dynamics.fbdpConstraintVec`, `Dynamics.fbdpAugmentedCost`,
  `Dynamics.hasFDerivAt_fbdpAugmentedCost_rAttacker`,
  `Dynamics.hasFDerivAt_fbdpAugmentedCost_rGuard`,
  `Dynamics.hasFDerivAt_fbdpAugmentedCost_vAttacker`,
  `Dynamics.hasFDerivAt_fbdpMayerCost_vAttacker`,
  `Dynamics.hasFDerivAt_fbdpAugmentedCost_vGuard`, `Dynamics.hasDerivAt_fbdpAugmentedCost_mu`,
  `Dynamics.IsCATSTerminalBC`, `Dynamics.IsFATSTerminalBC`,
  `Dynamics.isFATSTerminalBC_of_isCATSTerminalBC`, `Dynamics.isCATSTerminalBC_of_isFATSTerminalBC`.
- **Game Hamiltonian and exact adjoint costate dynamics**: `Dynamics.fbdpHamiltonian`,
  `Dynamics.posCostateRHS`, `Dynamics.playerPosCostateRHS`, `Dynamics.velCostateRHS`,
  `Dynamics.muCostateRHS`, `Dynamics.fbdpCostateRHS`,
  `Dynamics.hasFDerivAt_fbdpHamiltonian_rAttacker`, `Dynamics.hasFDerivAt_fbdpHamiltonian_rGuard`,
  `Dynamics.hasFDerivAt_fbdpHamiltonian_vAttacker`, `Dynamics.hasFDerivAt_fbdpHamiltonian_vGuard`,
  `Dynamics.hasDerivAt_fbdpHamiltonian_mu`.
- **Isaacs minimax condition, optimal controls, terminal vanishing, and bang-bang limit**:
  `Dynamics.attackerControlAngle`, `Dynamics.guardControlAngle`, `Dynamics.angleControlObj`,
  `Dynamics.moderationAngle`, `Dynamics.optimalScaledControl`,
  `Dynamics.isMaxOn_angleControlObj_optimalScaledControl`,
  `Dynamics.eq_optimalScaledControl_of_isMaxOn_angleControlObj`,
  `Dynamics.isMaxOn_attackerAccelPairing`, `Dynamics.isMinOn_guardAccelPairing`,
  `Dynamics.fbdpHamiltonian_saddle_point`, `Dynamics.fbdpHamiltonian_max_min_eq_min_max`,
  `Dynamics.optimalScaledControl_attacker_eq_zero_of_collinear`,
  `Dynamics.optimalScaledControl_guard_eq_zero_of_transversality`,
  `Dynamics.tendsto_moderationAngle_zero`, `Dynamics.optimalScaledControl_eq_sign_of_lt_abs`.
- **Complete TPBVP and reference-scenario consistency**: `Dynamics.HasFBDPStateDerivAt`,
  `Dynamics.HasFBDPCostateDerivAt`, `Dynamics.IsFBDPTPBVPSolution`,
  `Dynamics.IsFBDPTPBVPFreeSpeedSolution`, `Dynamics.isFBDPTPBVPFreeSpeedSolution_of_cats`,
  `Dynamics.isFBDPTPBVPSolution_of_freeSpeed`,
  `Dynamics.exists_reference_cats_terminal_configuration`.

## Source correspondence

Anchored to `flyby_distance_pursuit.tex` (`arXiv:2606.13012v1`):

- `eq:game_state`, `eq:Costatesdef` (lines 207–212, 258–261): `Dynamics.FBDPState`,
  `Dynamics.FBDPCostate`, `Dynamics.fbdpPairing`, `Dynamics.fbdpStateRHS`.
- `sec:ObjectiveFunction`, `eq:terminal_cost`, `sec:BoundaryConditions`, `eq:kinematic_bc`,
  `eq:flyby_bc`, `eq:termination_condition`, `eq:termination_speed_condition`,
  `eq:transversality_def`, `eq:augmented_cost`, `eq:transversality_bc`,
  `eq:attacker_lambdav_bc_wfvconst`, `eq:attacker_lambdav_bc_nofvconst`, `eq:freetime_bc`
  (lines 238–248, 344–428): `Dynamics.fbdpMayerCost`, `Dynamics.fbdpConstraintVec`,
  `Dynamics.fbdpAugmentedCost`, `Dynamics.IsCATSTerminalBC`, `Dynamics.IsFATSTerminalBC`,
  `Dynamics.IsFBDPTPBVPSolution`, `Dynamics.IsFBDPTPBVPFreeSpeedSolution`.
- `sec:Hamiltonian`, `eq:Hmiltonial`, `eq:costate_dynamics` (lines 250–288):
  `Dynamics.fbdpHamiltonian`, `Dynamics.posCostateRHS`, `Dynamics.velCostateRHS`,
  `Dynamics.muCostateRHS`, `Dynamics.fbdpCostateRHS`.
- `sec:OptimalControls`, `eq:optimal_controls`, `eq:optimal_controls2`, `eq:optimal_controls3`,
  `sec:CATSSolutions`, `sec:TypeASolutions` (lines 290–343, 467–468, 499–505):
  `Dynamics.attackerControlAngle`, `Dynamics.guardControlAngle`, `Dynamics.angleControlObj`,
  `Dynamics.moderationAngle`, `Dynamics.optimalScaledControl`,
  `Dynamics.fbdpHamiltonian_max_min_eq_min_max`, `Dynamics.tendsto_moderationAngle_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13012.Dynamics

/-! ### 1. 9D Game State, Costate, Pairing, and State Vector Field -/
/-- Scaled 9-dimensional Flyby Distance Pursuit state vector
$x = [r_a^T, r_g^T, v_a^T, v_g^T, \mu]^T$. -/
@[ext]
structure FBDPState where
  /-- Scaled planar position $r_a$ of the Attacker. -/
  rAttacker : EuclideanSpace ℝ (Fin 2)
  /-- Scaled planar position $r_g$ of the Guard. -/
  rGuard : EuclideanSpace ℝ (Fin 2)
  /-- Scaled planar velocity $v_a$ of the Attacker. -/
  vAttacker : EuclideanSpace ℝ (Fin 2)
  /-- Scaled planar velocity $v_g$ of the Guard. -/
  vGuard : EuclideanSpace ℝ (Fin 2)
  /-- Auxiliary smoothed flyby-distance state variable $\mu$. -/
  mu : ℝ
/-- Player-indexed scaled planar position $r_i$ of `x : FBDPState`. -/
def FBDPState.pos (x : FBDPState) : PursuitPlayer → EuclideanSpace ℝ (Fin 2)
  | .attacker => x.rAttacker
  | .guard => x.rGuard
/-- Explicit pattern-match unfolding of `FBDPState.pos`. -/
theorem FBDPState.pos_def (x : FBDPState) (i : PursuitPlayer) :
    x.pos i = match i with | .attacker => x.rAttacker | .guard => x.rGuard := by rfl

@[simp, grind =] theorem FBDPState.pos_attacker (x : FBDPState) : x.pos .attacker = x.rAttacker :=
  by rfl

@[simp, grind =] theorem FBDPState.pos_guard (x : FBDPState) : x.pos .guard = x.rGuard := by rfl
/-- Player-indexed scaled planar velocity $v_i$ of `x : FBDPState`. -/
def FBDPState.vel (x : FBDPState) : PursuitPlayer → EuclideanSpace ℝ (Fin 2)
  | .attacker => x.vAttacker
  | .guard => x.vGuard

/-- Explicit pattern-match unfolding of `FBDPState.vel`. -/
theorem FBDPState.vel_def (x : FBDPState) (i : PursuitPlayer) :
    x.vel i = match i with | .attacker => x.vAttacker | .guard => x.vGuard := by rfl

@[simp, grind =] theorem FBDPState.vel_attacker (x : FBDPState) : x.vel .attacker = x.vAttacker :=
  by rfl

@[simp, grind =] theorem FBDPState.vel_guard (x : FBDPState) : x.vel .guard = x.vGuard := by rfl

/-- 9-dimensional Flyby Distance Pursuit costate vector
$\lambda = [\lambda_{r_a}^T, \lambda_{r_g}^T, \lambda_{v_a}^T, \lambda_{v_g}^T, \lambda_\mu]^T$. -/
@[ext]
structure FBDPCostate where
  /-- Attacker position costate $\lambda_{r_a}$. -/
  lambdaRAttacker : EuclideanSpace ℝ (Fin 2)
  /-- Guard position costate $\lambda_{r_g}$. -/
  lambdaRGuard : EuclideanSpace ℝ (Fin 2)
  /-- Attacker velocity costate $\lambda_{v_a}$. -/
  lambdaVAttacker : EuclideanSpace ℝ (Fin 2)
  /-- Guard velocity costate $\lambda_{v_g}$. -/
  lambdaVGuard : EuclideanSpace ℝ (Fin 2)
  /-- Auxiliary flyby-distance costate $\lambda_\mu$. -/
  lambdaMu : ℝ

/-- Player-indexed position costate $\lambda_{r_i}$ of `lam : FBDPCostate`. -/
def FBDPCostate.posCostate (lam : FBDPCostate) : PursuitPlayer → EuclideanSpace ℝ (Fin 2)
  | .attacker => lam.lambdaRAttacker
  | .guard => lam.lambdaRGuard

/-- Explicit pattern-match unfolding of `FBDPCostate.posCostate`. -/
theorem FBDPCostate.posCostate_def (lam : FBDPCostate) (i : PursuitPlayer) :
    lam.posCostate i =
      match i with | .attacker => lam.lambdaRAttacker | .guard => lam.lambdaRGuard := by rfl

@[simp, grind =]
theorem FBDPCostate.posCostate_attacker (lam : FBDPCostate) :
    lam.posCostate .attacker = lam.lambdaRAttacker := by rfl

@[simp, grind =]
theorem FBDPCostate.posCostate_guard (lam : FBDPCostate) :
    lam.posCostate .guard = lam.lambdaRGuard := by rfl

/-- Player-indexed velocity costate $\lambda_{v_i}$ of `lam : FBDPCostate`. -/
def FBDPCostate.velCostate (lam : FBDPCostate) : PursuitPlayer → EuclideanSpace ℝ (Fin 2)
  | .attacker => lam.lambdaVAttacker
  | .guard => lam.lambdaVGuard

/-- Explicit pattern-match unfolding of `FBDPCostate.velCostate`. -/
theorem FBDPCostate.velCostate_def (lam : FBDPCostate) (i : PursuitPlayer) :
    lam.velCostate i =
      match i with | .attacker => lam.lambdaVAttacker | .guard => lam.lambdaVGuard := by rfl

@[simp, grind =]
theorem FBDPCostate.velCostate_attacker (lam : FBDPCostate) :
    lam.velCostate .attacker = lam.lambdaVAttacker := by rfl

@[simp, grind =]
theorem FBDPCostate.velCostate_guard (lam : FBDPCostate) :
    lam.velCostate .guard = lam.lambdaVGuard := by rfl

/-- Canonical Euclidean inner-product pairing $\lambda^T \dot{x}$ between a 9D costate `lam` and a
9D state tangent vector `dx`. -/
noncomputable def fbdpPairing (lam : FBDPCostate) (dx : FBDPState) : ℝ :=
  inner ℝ lam.lambdaRAttacker dx.rAttacker + inner ℝ lam.lambdaRGuard dx.rGuard +
    inner ℝ lam.lambdaVAttacker dx.vAttacker + inner ℝ lam.lambdaVGuard dx.vGuard +
    lam.lambdaMu * dx.mu

/-- Explicit formula for `fbdpPairing`. -/
theorem fbdpPairing_def (lam : FBDPCostate) (dx : FBDPState) :
    fbdpPairing lam dx =
      inner ℝ lam.lambdaRAttacker dx.rAttacker + inner ℝ lam.lambdaRGuard dx.rGuard +
        inner ℝ lam.lambdaVAttacker dx.vAttacker + inner ℝ lam.lambdaVGuard dx.vGuard +
        lam.lambdaMu * dx.mu := by rfl

/-- Full 9D scaled Flyby Distance Pursuit state vector field $\dot{x} = f(x, u_a, u_g)$, with
Attacker turn-radius ratio $\zeta_a = 1$. -/
noncomputable def fbdpStateRHS (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    (x : FBDPState) : FBDPState where
  rAttacker := x.vAttacker
  rGuard := x.vGuard
  vAttacker := scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker
  vGuard := scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard
  mu := flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard)

/-- Explicit record formula for `fbdpStateRHS`. -/
theorem fbdpStateRHS_def (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) :
    fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x =
      { rAttacker := x.vAttacker, rGuard := x.vGuard
        vAttacker := scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker
        vGuard := scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard
        mu := flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) } := by rfl

@[simp, grind =]
theorem fbdpStateRHS_rAttacker (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) :
    (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x).rAttacker = x.vAttacker := by rfl

@[simp, grind =]
theorem fbdpStateRHS_rGuard (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) :
    (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x).rGuard = x.vGuard := by rfl

@[simp, grind =]
theorem fbdpStateRHS_vAttacker (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) :
    (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x).vAttacker =
      scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker := by rfl

@[simp, grind =]
theorem fbdpStateRHS_vGuard (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) :
    (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x).vGuard =
      scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard := by rfl

@[simp, grind =]
theorem fbdpStateRHS_mu (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) :
    (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x).mu =
      flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) := by rfl

/-! ### 2. Mayer Terminal Cost, Termination Manifold, and Transversality Calculus -/

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v₀ : E} (hv₀ : v₀ ≠ 0) :
    HasFDerivAt (fun v : E ↦ ‖v‖) (innerSL ℝ ((1 / ‖v₀‖) • v₀)) v₀ := by
  have hnsq_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀)
  have hnsq : HasFDerivAt (fun v : E ↦ ‖v‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ v₀).comp (ContinuousLinearMap.id ℝ E)) v₀ :=
    (hasFDerivAt_id v₀).norm_sq
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(‖v₀‖ ^ 2))) (‖v₀‖ ^ 2) :=
    Real.hasDerivAt_sqrt hnsq_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt v₀ hnsq
  have hfun : (Real.sqrt ∘ fun v : E ↦ ‖v‖ ^ 2) = fun v : E ↦ ‖v‖ := by
    ext v
    exact Real.sqrt_sq (norm_nonneg v)
  have hmap : (1 / (2 * √(‖v₀‖ ^ 2))) •
      ((2 : ℕ) • (innerSL ℝ v₀).comp (ContinuousLinearMap.id ℝ E)) =
      innerSL ℝ ((1 / ‖v₀‖) • v₀) := by
    rw [Real.sqrt_sq (norm_nonneg v₀)]
    have hne : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul]
    field_simp [hne]
  rwa [hfun, hmap] at hcomp

/-- Mayer terminal cost
$\mathcal{J}(x) = \mu + \phi_{v_a} \|v_a\| - \phi_{v_g} \|v_g\|$ maximized by the Attacker and
minimized by the Guard. -/
noncomputable def fbdpMayerCost (φ_va φ_vg : ℝ) (x : FBDPState) : ℝ :=
  x.mu + φ_va * ‖x.vAttacker‖ - φ_vg * ‖x.vGuard‖

/-- Explicit formula for `fbdpMayerCost`. -/
theorem fbdpMayerCost_def (φ_va φ_vg : ℝ) (x : FBDPState) :
    fbdpMayerCost φ_va φ_vg x = x.mu + φ_va * ‖x.vAttacker‖ - φ_vg * ‖x.vGuard‖ := by rfl

/-- Termination constraint map
$\Gamma(x) = (r_a - r_{\mathrm{target}}, \|v_a\| - V_{a,\mathrm{terminal}})$ defining the CATS
termination manifold $\Gamma(x(t_f)) = 0$. -/
noncomputable def fbdpConstraintVec (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (x : FBDPState) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (x.rAttacker - r_target, ‖x.vAttacker‖ - V_term)

/-- Explicit formula for `fbdpConstraintVec`. -/
theorem fbdpConstraintVec_def (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (x : FBDPState) :
    fbdpConstraintVec r_target V_term x = (x.rAttacker - r_target, ‖x.vAttacker‖ - V_term) := by rfl

@[simp, grind =]
theorem fbdpConstraintVec_eq_zero_iff (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (x : FBDPState) :
    fbdpConstraintVec r_target V_term x = 0 ↔
      x.rAttacker = r_target ∧ ‖x.vAttacker‖ = V_term := by
  rw [fbdpConstraintVec_def, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, sub_eq_zero]

/-- Lagrange-multiplier-augmented terminal cost
$\bar{\mathcal{J}}(x) = \mathcal{J}(x) + \langle \kappa_r, r_a - r_{\mathrm{target}} \rangle +
\kappa_3 (\|v_a\| - V_{a,\mathrm{terminal}})$. -/
noncomputable def fbdpAugmentedCost (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2))
    (V_term : ℝ) (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) (x : FBDPState) : ℝ :=
  fbdpMayerCost φ_va φ_vg x + inner ℝ κ_r (x.rAttacker - r_target) +
    κ₃ * (‖x.vAttacker‖ - V_term)

/-- Explicit formula for `fbdpAugmentedCost`. -/
theorem fbdpAugmentedCost_def (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2))
    (V_term : ℝ) (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) (x : FBDPState) :
    fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ x =
      fbdpMayerCost φ_va φ_vg x + inner ℝ κ_r (x.rAttacker - r_target) +
        κ₃ * (‖x.vAttacker‖ - V_term) := by rfl

/-- On the termination manifold $\Gamma(x) = 0$, the augmented terminal cost $\bar{\mathcal{J}}(x)$
coincides with the Mayer terminal cost $\mathcal{J}(x)$ for every $(\kappa_r, \kappa_3)$. -/
theorem fbdpAugmentedCost_eq_mayerCost_of_constraint_eq_zero
    {φ_va φ_vg V_term κ₃ : ℝ} {r_target κ_r : EuclideanSpace ℝ (Fin 2)} {x : FBDPState}
    (hΓ : fbdpConstraintVec r_target V_term x = 0) :
    fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ x = fbdpMayerCost φ_va φ_vg x := by
  rcases (fbdpConstraintVec_eq_zero_iff r_target V_term x).mp hΓ with ⟨hr, hv⟩
  simp [fbdpAugmentedCost_def, hr, hv]

/-- Partial Fréchet derivative of `fbdpAugmentedCost` with respect to $r_a$:
$\partial \bar{\mathcal{J}} / \partial r_a = \langle \kappa_r, \cdot \rangle$. -/
theorem hasFDerivAt_fbdpAugmentedCost_rAttacker
    (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) (x : FBDPState) :
    HasFDerivAt
      (fun r ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with rAttacker := r })
      (innerSL ℝ κ_r) x.rAttacker := by
  have hsub : HasFDerivAt (fun r ↦ r - r_target)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x.rAttacker :=
    (hasFDerivAt_id x.rAttacker).sub_const r_target
  have hinner : HasFDerivAt (fun r ↦ inner ℝ κ_r (r - r_target))
      (innerSL ℝ κ_r) x.rAttacker := by
    have hc := (innerSL ℝ κ_r).hasFDerivAt.comp x.rAttacker hsub
    rwa [ContinuousLinearMap.comp_id] at hc
  exact (hinner.const_add (fbdpMayerCost φ_va φ_vg x)).add_const (κ₃ * (‖x.vAttacker‖ - V_term))

/-- Partial Fréchet derivative of `fbdpAugmentedCost` with respect to $r_g$:
$\partial \bar{\mathcal{J}} / \partial r_g = 0$. -/
theorem hasFDerivAt_fbdpAugmentedCost_rGuard
    (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) (x : FBDPState) :
    HasFDerivAt
      (fun r ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with rGuard := r })
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.rGuard := by
  let c := fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ x
  have hrew : (fun r ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with rGuard := r }) =
      fun r ↦ inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) r + c := by
    ext r; simp [c, fbdpAugmentedCost_def, fbdpMayerCost_def]
  rw [hrew]
  have h0 : HasFDerivAt (fun r ↦ inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) r)
      (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))) x.rGuard :=
    (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  have hd := h0.add_const c
  rwa [map_zero] at hd

/-- Partial Fréchet derivative of `fbdpAugmentedCost` with respect to $v_a$ at $v_a \ne 0$:
$(\partial \bar{\mathcal{J}} / \partial v_a)^T = (\phi_{v_a} + \kappa_3) v_a / \|v_a\|$. -/
theorem hasFDerivAt_fbdpAugmentedCost_vAttacker
    (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) {x : FBDPState} (hva : x.vAttacker ≠ 0) :
    HasFDerivAt
      (fun v ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with vAttacker := v })
      (innerSL ℝ (((φ_va + κ₃) / ‖x.vAttacker‖) • x.vAttacker)) x.vAttacker := by
  let c := x.mu - φ_vg * ‖x.vGuard‖ + inner ℝ κ_r (x.rAttacker - r_target) - κ₃ * V_term
  have hlin : (fun v ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃
      { x with vAttacker := v }) = fun v ↦ (φ_va + κ₃) * ‖v‖ + c := by
    ext v; simp only [c, fbdpAugmentedCost_def, fbdpMayerCost_def]; ring
  rw [hlin]
  have hd := ((hasFDerivAt_norm_of_ne_zero hva).const_mul (φ_va + κ₃)).add_const c
  have hmap : (φ_va + κ₃) • innerSL ℝ ((1 / ‖x.vAttacker‖) • x.vAttacker) =
      innerSL ℝ (((φ_va + κ₃) / ‖x.vAttacker‖) • x.vAttacker) := by
    ext h; simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul]; ring
  rwa [hmap] at hd

/-- Partial Fréchet derivative of `fbdpMayerCost` with respect to $v_a$ at $v_a \ne 0$ (FATS
transversality without terminal speed constraint):
$(\partial \mathcal{J} / \partial v_a)^T = \phi_{v_a} v_a / \|v_a\|$. -/
theorem hasFDerivAt_fbdpMayerCost_vAttacker (φ_va φ_vg : ℝ) {x : FBDPState}
    (hva : x.vAttacker ≠ 0) :
    HasFDerivAt (fun v ↦ fbdpMayerCost φ_va φ_vg { x with vAttacker := v })
      (innerSL ℝ ((φ_va / ‖x.vAttacker‖) • x.vAttacker)) x.vAttacker := by
  simpa [fbdpAugmentedCost_def] using
    hasFDerivAt_fbdpAugmentedCost_vAttacker φ_va φ_vg x.rAttacker 0 0 0 hva

/-- Partial Fréchet derivative of `fbdpAugmentedCost` with respect to $v_g$ at $v_g \ne 0$:
$(\partial \bar{\mathcal{J}} / \partial v_g)^T = -(\phi_{v_g} / \|v_g\|) v_g$. -/
theorem hasFDerivAt_fbdpAugmentedCost_vGuard
    (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) {x : FBDPState} (hvg : x.vGuard ≠ 0) :
    HasFDerivAt
      (fun v ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with vGuard := v })
      (innerSL ℝ (-(φ_vg / ‖x.vGuard‖) • x.vGuard)) x.vGuard := by
  let c := x.mu + φ_va * ‖x.vAttacker‖ + inner ℝ κ_r (x.rAttacker - r_target) +
    κ₃ * (‖x.vAttacker‖ - V_term)
  have hlin : (fun v ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃
      { x with vGuard := v }) = fun v ↦ (-φ_vg) * ‖v‖ + c := by
    ext v; simp only [c, fbdpAugmentedCost_def, fbdpMayerCost_def]; ring
  rw [hlin]
  have hd := ((hasFDerivAt_norm_of_ne_zero hvg).const_mul (-φ_vg)).add_const c
  have hmap : (-φ_vg) • innerSL ℝ ((1 / ‖x.vGuard‖) • x.vGuard) =
      innerSL ℝ (-(φ_vg / ‖x.vGuard‖) • x.vGuard) := by
    ext h; simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul]; ring
  rwa [hmap] at hd

/-- Partial derivative of `fbdpAugmentedCost` with respect to $\mu$:
$\partial \bar{\mathcal{J}} / \partial \mu = 1$. -/
theorem hasDerivAt_fbdpAugmentedCost_mu
    (φ_va φ_vg : ℝ) (r_target : EuclideanSpace ℝ (Fin 2)) (V_term : ℝ)
    (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ) (x : FBDPState) :
    HasDerivAt
      (fun m ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with mu := m })
      1 x.mu := by
  have hlin : (fun m ↦ fbdpAugmentedCost φ_va φ_vg r_target V_term κ_r κ₃ { x with mu := m }) =
      fun m ↦ m + (φ_va * ‖x.vAttacker‖ - φ_vg * ‖x.vGuard‖ +
        inner ℝ κ_r (x.rAttacker - r_target) + κ₃ * (‖x.vAttacker‖ - V_term)) := by
    ext m; simp only [fbdpAugmentedCost_def, fbdpMayerCost_def]; ring
  rw [hlin]
  exact (hasDerivAt_id x.mu).add_const _

/-- Constrained Attacker Terminal Speed (CATS) terminal boundary conditions on `(x_f, lam_f)`. -/
def IsCATSTerminalBC (r_target : EuclideanSpace ℝ (Fin 2)) (V_term φ_vg : ℝ)
    (x_f : FBDPState) (lam_f : FBDPCostate) : Prop :=
  x_f.rAttacker = r_target ∧ ‖x_f.vAttacker‖ = V_term ∧ lam_f.lambdaRGuard = 0 ∧
    (∃ c : ℝ, lam_f.lambdaVAttacker = c • x_f.vAttacker) ∧
    lam_f.lambdaVGuard = -(φ_vg / ‖x_f.vGuard‖) • x_f.vGuard ∧ lam_f.lambdaMu = 1

/-- Explicit unfolding of `IsCATSTerminalBC`. -/
theorem isCATSTerminalBC_def (r_target : EuclideanSpace ℝ (Fin 2)) (V_term φ_vg : ℝ)
    (x_f : FBDPState) (lam_f : FBDPCostate) :
    IsCATSTerminalBC r_target V_term φ_vg x_f lam_f ↔
      x_f.rAttacker = r_target ∧ ‖x_f.vAttacker‖ = V_term ∧ lam_f.lambdaRGuard = 0 ∧
        (∃ c : ℝ, lam_f.lambdaVAttacker = c • x_f.vAttacker) ∧
        lam_f.lambdaVGuard = -(φ_vg / ‖x_f.vGuard‖) • x_f.vGuard ∧ lam_f.lambdaMu = 1 := by rfl

/-- Free Attacker Terminal Speed (FATS) terminal boundary conditions on `(x_f, lam_f)`. -/
def IsFATSTerminalBC (r_target : EuclideanSpace ℝ (Fin 2)) (φ_va φ_vg : ℝ)
    (x_f : FBDPState) (lam_f : FBDPCostate) : Prop :=
  x_f.rAttacker = r_target ∧ lam_f.lambdaRGuard = 0 ∧
    lam_f.lambdaVAttacker = (φ_va / ‖x_f.vAttacker‖) • x_f.vAttacker ∧
    lam_f.lambdaVGuard = -(φ_vg / ‖x_f.vGuard‖) • x_f.vGuard ∧ lam_f.lambdaMu = 1

/-- Explicit unfolding of `IsFATSTerminalBC`. -/
theorem isFATSTerminalBC_def (r_target : EuclideanSpace ℝ (Fin 2)) (φ_va φ_vg : ℝ)
    (x_f : FBDPState) (lam_f : FBDPCostate) :
    IsFATSTerminalBC r_target φ_va φ_vg x_f lam_f ↔
      x_f.rAttacker = r_target ∧ lam_f.lambdaRGuard = 0 ∧
        lam_f.lambdaVAttacker = (φ_va / ‖x_f.vAttacker‖) • x_f.vAttacker ∧
        lam_f.lambdaVGuard = -(φ_vg / ‖x_f.vGuard‖) • x_f.vGuard ∧ lam_f.lambdaMu = 1 := Iff.rfl

/-- Equivalence between `IsCATSTerminalBC` and existence of Lagrange multipliers
$(\kappa_r, \kappa_3)$ realizing `lam_f` via the augmented-cost gradient formulas (showing that
$\kappa_r$ leaves $\lambda_{r_a}(t_f)$ free and $\kappa_3$ absorbs $\phi_{v_a}$ whenever
$v_a(t_f) \ne 0$). -/
theorem isCATSTerminalBC_iff_exists_multipliers
    {r_target : EuclideanSpace ℝ (Fin 2)} {V_term φ_va φ_vg : ℝ}
    {x_f : FBDPState} {lam_f : FBDPCostate} (hva : x_f.vAttacker ≠ 0) :
    IsCATSTerminalBC r_target V_term φ_vg x_f lam_f ↔
      fbdpConstraintVec r_target V_term x_f = 0 ∧
        ∃ (κ_r : EuclideanSpace ℝ (Fin 2)) (κ₃ : ℝ),
          lam_f =
            { lambdaRAttacker := κ_r, lambdaRGuard := 0
              lambdaVAttacker := ((φ_va + κ₃) / ‖x_f.vAttacker‖) • x_f.vAttacker
              lambdaVGuard := -(φ_vg / ‖x_f.vGuard‖) • x_f.vGuard, lambdaMu := 1 } := by
  have hnorm_ne : ‖x_f.vAttacker‖ ≠ 0 := norm_ne_zero_iff.mpr hva
  rw [isCATSTerminalBC_def, fbdpConstraintVec_eq_zero_iff]
  constructor
  · rintro ⟨hr, hv, hrg, ⟨c, hva_col⟩, hvg, hmu⟩
    refine ⟨⟨hr, hv⟩, lam_f.lambdaRAttacker, c * ‖x_f.vAttacker‖ - φ_va, ?_⟩
    ext1
    · rfl
    · exact hrg
    · have hscalar : (φ_va + (c * ‖x_f.vAttacker‖ - φ_va)) / ‖x_f.vAttacker‖ = c := by
        field_simp [hnorm_ne]; ring
      rw [hva_col, hscalar]
    · exact hvg
    · exact hmu
  · rintro ⟨⟨hr, hv⟩, κ_r, κ₃, rfl⟩
    exact ⟨hr, hv, rfl, ⟨(φ_va + κ₃) / ‖x_f.vAttacker‖, rfl⟩, rfl, rfl⟩

/-- CATS-to-FATS terminal boundary condition interchangeability: for $v_a(t_f) \ne 0$, any
`(x_f, lam_f)` satisfying `IsCATSTerminalBC` also satisfies `IsFATSTerminalBC` with effective
terminal speed weight $\phi_{v_a} = \langle \lambda_{v_a}(t_f), v_a(t_f) \rangle / \|v_a(t_f)\|$. -/
theorem isFATSTerminalBC_of_isCATSTerminalBC
    {r_target : EuclideanSpace ℝ (Fin 2)} {V_term φ_vg : ℝ}
    {x_f : FBDPState} {lam_f : FBDPCostate} (hva : x_f.vAttacker ≠ 0)
    (hcats : IsCATSTerminalBC r_target V_term φ_vg x_f lam_f) :
    IsFATSTerminalBC r_target
      (inner ℝ lam_f.lambdaVAttacker x_f.vAttacker / ‖x_f.vAttacker‖) φ_vg x_f lam_f := by
  have hnorm_ne : ‖x_f.vAttacker‖ ≠ 0 := norm_ne_zero_iff.mpr hva
  rcases hcats with ⟨hr, -, hrg, ⟨c, hcol⟩, hvg, hmu⟩
  refine ⟨hr, hrg, ?_, hvg, hmu⟩
  rw [hcol, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hcoeff : c * ‖x_f.vAttacker‖ ^ 2 / ‖x_f.vAttacker‖ / ‖x_f.vAttacker‖ = c := by
    field_simp [hnorm_ne]
  rw [hcoeff]

/-- FATS-to-CATS terminal boundary condition interchangeability: every `(x_f, lam_f)` satisfying
`IsFATSTerminalBC` satisfies `IsCATSTerminalBC` with $V_{\mathrm{term}} = \|v_a(t_f)\|$. -/
theorem isCATSTerminalBC_of_isFATSTerminalBC
    {r_target : EuclideanSpace ℝ (Fin 2)} {φ_va φ_vg : ℝ}
    {x_f : FBDPState} {lam_f : FBDPCostate}
    (hfats : IsFATSTerminalBC r_target φ_va φ_vg x_f lam_f) :
    IsCATSTerminalBC r_target ‖x_f.vAttacker‖ φ_vg x_f lam_f := by
  rcases hfats with ⟨hr, hrg, hva, hvg, hmu⟩
  exact ⟨hr, rfl, hrg, ⟨φ_va / ‖x_f.vAttacker‖, hva⟩, hvg, hmu⟩

/-! ### 3. Game Hamiltonian and Exact Adjoint Costate Dynamics -/

/-- Differential-game Hamiltonian
$\mathcal{H} = \lambda_{r_a}^T \dot{r}_a + \lambda_{r_g}^T \dot{r}_g +
\lambda_{v_a}^T \dot{v}_a + \lambda_{v_g}^T \dot{v}_g + \lambda_\mu \dot{\mu}$. -/
noncomputable def fbdpHamiltonian (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) : ℝ :=
  inner ℝ lam.lambdaRAttacker x.vAttacker + inner ℝ lam.lambdaRGuard x.vGuard +
    inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
    inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard) +
    lam.lambdaMu * flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard)

/-- Explicit formula for `fbdpHamiltonian`. -/
theorem fbdpHamiltonian_def (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) :
    fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x lam =
      inner ℝ lam.lambdaRAttacker x.vAttacker + inner ℝ lam.lambdaRGuard x.vGuard +
        inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
        inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard) +
        lam.lambdaMu * flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) := by rfl

/-- `fbdpHamiltonian` equals the canonical pairing `fbdpPairing lam (fbdpStateRHS ... x)`. -/
@[simp, grind =]
theorem fbdpHamiltonian_eq_pairing (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) :
    fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x lam =
      fbdpPairing lam (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x) := by rfl

/-- Position costate right-hand side
$\dot{\lambda}_{r_i} = -\frac{r_i - r_{\bar{i}}}{\Delta r} \frac{\lambda_\mu}{\tau}
[\Theta'(\mu - \Delta r)(\mu - \Delta r) + \Theta(\mu - \Delta r)]$. -/
noncomputable def posCostateRHS (τ δ : ℝ) (r_i r_opp : EuclideanSpace ℝ (Fin 2))
    (μ lam_mu : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -((lam_mu / τ) * flybyKernel δ (μ - smoothedSep δ r_i r_opp) / smoothedSep δ r_i r_opp) •
    (r_i - r_opp)

/-- Explicit formula for `posCostateRHS`. -/
theorem posCostateRHS_def (τ δ : ℝ) (r_i r_opp : EuclideanSpace ℝ (Fin 2)) (μ lam_mu : ℝ) :
    posCostateRHS τ δ r_i r_opp μ lam_mu =
      -((lam_mu / τ) * flybyKernel δ (μ - smoothedSep δ r_i r_opp) / smoothedSep δ r_i r_opp) •
        (r_i - r_opp) := by rfl

/-- Player-indexed position costate right-hand side using `PursuitPlayer.opponent` ($\bar{i}$). -/
noncomputable def playerPosCostateRHS (τ δ : ℝ) (x : FBDPState) (lam : FBDPCostate)
    (i : PursuitPlayer) : EuclideanSpace ℝ (Fin 2) :=
  posCostateRHS τ δ (x.pos i) (x.pos i.opponent) x.mu lam.lambdaMu

/-- Explicit formula for `playerPosCostateRHS`. -/
theorem playerPosCostateRHS_def (τ δ : ℝ) (x : FBDPState) (lam : FBDPCostate)
    (i : PursuitPlayer) :
    playerPosCostateRHS τ δ x lam i =
      posCostateRHS τ δ (x.pos i) (x.pos i.opponent) x.mu lam.lambdaMu := by rfl

@[simp, grind =]
theorem playerPosCostateRHS_attacker (τ δ : ℝ) (x : FBDPState) (lam : FBDPCostate) :
    playerPosCostateRHS τ δ x lam .attacker =
      posCostateRHS τ δ x.rAttacker x.rGuard x.mu lam.lambdaMu := by
  simp [playerPosCostateRHS_def]

@[simp, grind =]
theorem playerPosCostateRHS_guard (τ δ : ℝ) (x : FBDPState) (lam : FBDPCostate) :
    playerPosCostateRHS τ δ x lam .guard =
      posCostateRHS τ δ x.rGuard x.rAttacker x.mu lam.lambdaMu := by
  simp [playerPosCostateRHS_def]

/-- Velocity costate right-hand side
$\dot{\lambda}_{v_i} = -\lambda_{r_i} + \zeta_i \bigl\{ [(Cd_{0_i} + Cd_{\alpha^2_i} u_i^2)
(\lambda_{v_i}^T v_i) - u_i (\lambda_{v_i}^T v_{i\perp})] \frac{v_i}{\|v_i\|} +
\|v_i\| [u_i \lambda_{v_{i\perp}} + (Cd_{0_i} + Cd_{\alpha^2_i} u_i^2) \lambda_{v_i}] \bigr\}$. -/
noncomputable def velCostateRHS (ζ Cd0 Cd u : ℝ)
    (v lam_r lam_v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -lam_r +
    ζ • (((((Cd0 + Cd * u ^ 2) * inner ℝ lam_v v - u * inner ℝ lam_v (perp2D v)) / ‖v‖) • v) +
      ‖v‖ • (u • perp2D lam_v + (Cd0 + Cd * u ^ 2) • lam_v))

/-- Explicit formula for `velCostateRHS`. -/
theorem velCostateRHS_def (ζ Cd0 Cd u : ℝ) (v lam_r lam_v : EuclideanSpace ℝ (Fin 2)) :
    velCostateRHS ζ Cd0 Cd u v lam_r lam_v =
      -lam_r +
        ζ • (((((Cd0 + Cd * u ^ 2) * inner ℝ lam_v v - u * inner ℝ lam_v (perp2D v)) / ‖v‖) • v) +
          ‖v‖ • (u • perp2D lam_v + (Cd0 + Cd * u ^ 2) • lam_v)) := by rfl

/-- Auxiliary flyby-distance costate right-hand side
$\dot{\lambda}_\mu = \frac{\lambda_\mu}{\tau} [\Theta'(\mu - \Delta r)(\mu - \Delta r) +
\Theta(\mu - \Delta r)]$. -/
noncomputable def muCostateRHS (τ δ μ Δr lam_mu : ℝ) : ℝ :=
  (lam_mu / τ) * flybyKernel δ (μ - Δr)

/-- Explicit formula for `muCostateRHS`. -/
theorem muCostateRHS_def (τ δ μ Δr lam_mu : ℝ) :
    muCostateRHS τ δ μ Δr lam_mu = (lam_mu / τ) * flybyKernel δ (μ - Δr) := by rfl

/-- Full 9-dimensional costate right-hand side
$\dot{\lambda} = -(\partial \mathcal{H} / \partial x)^T$. -/
noncomputable def fbdpCostateRHS (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) : FBDPCostate where
  lambdaRAttacker := posCostateRHS τ δ x.rAttacker x.rGuard x.mu lam.lambdaMu
  lambdaRGuard := posCostateRHS τ δ x.rGuard x.rAttacker x.mu lam.lambdaMu
  lambdaVAttacker := velCostateRHS 1 Cd0_a Cd_a u_a x.vAttacker lam.lambdaRAttacker
    lam.lambdaVAttacker
  lambdaVGuard := velCostateRHS ζ_g Cd0_g Cd_g u_g x.vGuard lam.lambdaRGuard lam.lambdaVGuard
  lambdaMu := muCostateRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) lam.lambdaMu

/-- Explicit record formula for `fbdpCostateRHS`. -/
theorem fbdpCostateRHS_def (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) :
    fbdpCostateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x lam =
      { lambdaRAttacker := posCostateRHS τ δ x.rAttacker x.rGuard x.mu lam.lambdaMu
        lambdaRGuard := posCostateRHS τ δ x.rGuard x.rAttacker x.mu lam.lambdaMu
        lambdaVAttacker := velCostateRHS 1 Cd0_a Cd_a u_a x.vAttacker lam.lambdaRAttacker
          lam.lambdaVAttacker
        lambdaVGuard := velCostateRHS ζ_g Cd0_g Cd_g u_g x.vGuard lam.lambdaRGuard lam.lambdaVGuard
        lambdaMu := muCostateRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) lam.lambdaMu } := by
  rfl

/-- Partial Fréchet derivative of `fbdpHamiltonian` with respect to $r_a$ for $0 < \delta$, proving
$-(\partial \mathcal{H} / \partial r_a)^T = \mathrm{posCostateRHS}(\tau, \delta, r_a, r_g, \mu,
\lambda_\mu)$. -/
theorem hasFDerivAt_fbdpHamiltonian_rAttacker
    {δ : ℝ} (hδ : 0 < δ) (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) :
    HasFDerivAt
      (fun r ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g { x with rAttacker := r } lam)
      (innerSL ℝ (-posCostateRHS τ δ x.rAttacker x.rGuard x.mu lam.lambdaMu)) x.rAttacker := by
  have hfly := (hasFDerivAt_flybyRHS_smoothedSep_left hδ τ x.mu x.rAttacker x.rGuard).const_mul
    lam.lambdaMu
  have hd := hfly.const_add (inner ℝ lam.lambdaRAttacker x.vAttacker +
    inner ℝ lam.lambdaRGuard x.vGuard +
    inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
    inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard))
  have hmap : lam.lambdaMu •
      ((flybyKernel δ (x.mu - smoothedSep δ x.rAttacker x.rGuard) /
          (τ * smoothedSep δ x.rAttacker x.rGuard)) • innerSL ℝ (x.rAttacker - x.rGuard)) =
      innerSL ℝ (-posCostateRHS τ δ x.rAttacker x.rGuard x.mu lam.lambdaMu) := by
    ext h; simp only [posCostateRHS_def, neg_smul, neg_neg, smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring
  rwa [hmap] at hd

/-- Partial Fréchet derivative of `fbdpHamiltonian` with respect to $r_g$ for $0 < \delta$, proving
$-(\partial \mathcal{H} / \partial r_g)^T = \mathrm{posCostateRHS}(\tau, \delta, r_g, r_a, \mu,
\lambda_\mu)$. -/
theorem hasFDerivAt_fbdpHamiltonian_rGuard
    {δ : ℝ} (hδ : 0 < δ) (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) :
    HasFDerivAt
      (fun r ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g { x with rGuard := r } lam)
      (innerSL ℝ (-posCostateRHS τ δ x.rGuard x.rAttacker x.mu lam.lambdaMu)) x.rGuard := by
  have hfly := (hasFDerivAt_flybyRHS_smoothedSep_right hδ τ x.mu x.rAttacker x.rGuard).const_mul
    lam.lambdaMu
  have hd := hfly.const_add (inner ℝ lam.lambdaRAttacker x.vAttacker +
    inner ℝ lam.lambdaRGuard x.vGuard +
    inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
    inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard))
  have hmap : lam.lambdaMu •
      ((flybyKernel δ (x.mu - smoothedSep δ x.rAttacker x.rGuard) /
          (τ * smoothedSep δ x.rAttacker x.rGuard)) • innerSL ℝ (x.rGuard - x.rAttacker)) =
      innerSL ℝ (-posCostateRHS τ δ x.rGuard x.rAttacker x.mu lam.lambdaMu) := by
    rw [posCostateRHS_def, smoothedSep_symm δ x.rGuard x.rAttacker]
    ext h; simp only [neg_smul, neg_neg, smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]; ring
  rwa [hmap] at hd

/-- Fréchet derivative of a single player's kinematic Hamiltonian contribution
$v \mapsto \langle \lambda_r, v \rangle + \langle \lambda_v, \mathrm{scaledAccel}(\zeta, Cd_0,
Cd_{\alpha^2}, u, v) \rangle$ at any nonzero velocity $v_0 \ne 0$, proving its negative gradient
equals `velCostateRHS ζ Cd0 Cd u v₀ lam_r lam_v`. -/
theorem hasFDerivAt_kinematicHamiltonian_vel
    (ζ Cd0 Cd u : ℝ) (lam_r lam_v : EuclideanSpace ℝ (Fin 2))
    {v₀ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ≠ 0) :
    HasFDerivAt
      (fun v ↦ inner ℝ lam_r v + inner ℝ lam_v (scaledAccel ζ Cd0 Cd u v))
      (innerSL ℝ (-velCostateRHS ζ Cd0 Cd u v₀ lam_r lam_v)) v₀ := by
  let w : EuclideanSpace ℝ (Fin 2) := -(u • perp2D lam_v + (Cd0 + Cd * u ^ 2) • lam_v)
  have hinner_w : ∀ v, inner ℝ w v =
      u * inner ℝ lam_v (perp2D v) - (Cd0 + Cd * u ^ 2) * inner ℝ lam_v v := fun v ↦ by
    simp only [w, inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_perp2D_left]; ring
  have hrew : (fun v ↦ inner ℝ lam_r v + inner ℝ lam_v (scaledAccel ζ Cd0 Cd u v)) =
      fun v ↦ inner ℝ lam_r v + ζ * (‖v‖ * inner ℝ w v) := by
    ext v; rw [inner_scaledAccel_right, totalDragCoeff_def, hinner_w v]; ring
  rw [hrew]
  have hprod : HasFDerivAt (fun v ↦ ‖v‖ * inner ℝ w v)
      (‖v₀‖ • innerSL ℝ w + inner ℝ w v₀ • innerSL ℝ ((1 / ‖v₀‖) • v₀)) v₀ :=
    (hasFDerivAt_norm_of_ne_zero hv₀).mul (innerSL ℝ w).hasFDerivAt
  have hsum : HasFDerivAt (fun v ↦ inner ℝ lam_r v + ζ * (‖v‖ * inner ℝ w v))
      (innerSL ℝ lam_r + ζ • (‖v₀‖ • innerSL ℝ w + inner ℝ w v₀ • innerSL ℝ ((1 / ‖v₀‖) • v₀)))
      v₀ :=
    (innerSL ℝ lam_r).hasFDerivAt.add (hprod.const_mul ζ)
  have hmap : innerSL ℝ lam_r +
      ζ • (‖v₀‖ • innerSL ℝ w + inner ℝ w v₀ • innerSL ℝ ((1 / ‖v₀‖) • v₀)) =
      innerSL ℝ (-velCostateRHS ζ Cd0 Cd u v₀ lam_r lam_v) := by
    rw [hinner_w v₀]
    ext h; simp only [velCostateRHS_def, w, add_apply, smul_apply, innerSL_apply_apply, neg_add_rev,
      neg_neg, inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  rwa [hmap] at hsum

/-- Partial Fréchet derivative of `fbdpHamiltonian` with respect to $v_a$ at $v_a \ne 0$. -/
theorem hasFDerivAt_fbdpHamiltonian_vAttacker
    (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    {x : FBDPState} (hva : x.vAttacker ≠ 0) (lam : FBDPCostate) :
    HasFDerivAt
      (fun v ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g { x with vAttacker := v } lam)
      (innerSL ℝ
        (-velCostateRHS 1 Cd0_a Cd_a u_a x.vAttacker lam.lambdaRAttacker lam.lambdaVAttacker))
      x.vAttacker := by
  have hkin := hasFDerivAt_kinematicHamiltonian_vel 1 Cd0_a Cd_a u_a
    lam.lambdaRAttacker lam.lambdaVAttacker hva
  have hrew : (fun v ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g
      { x with vAttacker := v } lam) =
      fun v ↦ (inner ℝ lam.lambdaRAttacker v +
        inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a v)) +
        (inner ℝ lam.lambdaRGuard x.vGuard +
          inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard) +
          lam.lambdaMu * flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard)) := by
    ext v; simp only [fbdpHamiltonian_def]; ring
  rw [hrew]
  exact hkin.add_const _

/-- Partial Fréchet derivative of `fbdpHamiltonian` with respect to $v_g$ at $v_g \ne 0$. -/
theorem hasFDerivAt_fbdpHamiltonian_vGuard
    (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ)
    {x : FBDPState} (hvg : x.vGuard ≠ 0) (lam : FBDPCostate) :
    HasFDerivAt
      (fun v ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g { x with vGuard := v } lam)
      (innerSL ℝ (-velCostateRHS ζ_g Cd0_g Cd_g u_g x.vGuard lam.lambdaRGuard lam.lambdaVGuard))
      x.vGuard := by
  have hkin := hasFDerivAt_kinematicHamiltonian_vel ζ_g Cd0_g Cd_g u_g
    lam.lambdaRGuard lam.lambdaVGuard hvg
  have hrew : (fun v ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g
      { x with vGuard := v } lam) =
      fun v ↦ (inner ℝ lam.lambdaRGuard v +
        inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g v)) +
        (inner ℝ lam.lambdaRAttacker x.vAttacker +
          inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
          lam.lambdaMu * flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard)) := by
    ext v; simp only [fbdpHamiltonian_def]; ring
  rw [hrew]
  exact hkin.add_const _

/-- Partial derivative of `fbdpHamiltonian` with respect to $\mu$ for $0 < \delta$. -/
theorem hasDerivAt_fbdpHamiltonian_mu
    {δ : ℝ} (hδ : 0 < δ) (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ u_a u_g : ℝ)
    (x : FBDPState) (lam : FBDPCostate) :
    HasDerivAt
      (fun m ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g { x with mu := m } lam)
      (-muCostateRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) lam.lambdaMu) x.mu := by
  have hd := ((hasDerivAt_flybyRHS_mu hδ τ x.mu (smoothedSep δ x.rAttacker x.rGuard)).const_mul
    lam.lambdaMu).const_add
    (inner ℝ lam.lambdaRAttacker x.vAttacker + inner ℝ lam.lambdaRGuard x.vGuard +
      inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
      inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard))
  have hval : lam.lambdaMu *
      (-flybyKernel δ (x.mu - smoothedSep δ x.rAttacker x.rGuard) / τ) =
      -muCostateRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard) lam.lambdaMu := by
    rw [muCostateRHS_def]; ring
  rwa [hval] at hd

/-! ### 4. Isaacs Minimax Condition and Closed-Form Optimal Controls -/

private lemma sInf_image_eq_of_isMinOn {S : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ S) (hmin : IsMinOn f S x₀) : sInf (f '' S) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx))

private lemma sSup_image_eq_of_isMaxOn {S : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ S) (hmax : IsMaxOn f S x₀) : sSup (f '' S) = f x₀ :=
  le_antisymm (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    (le_csSup ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩ ⟨x₀, hx₀, rfl⟩)

/-- Additive control separability of `fbdpHamiltonian` into a control-independent base term, an
Attacker control term, and a Guard control term. -/
theorem fbdpHamiltonian_eq_const_add_controls
    (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g : ℝ) (x : FBDPState) (lam : FBDPCostate) :
    fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x lam =
      (inner ℝ lam.lambdaRAttacker x.vAttacker + inner ℝ lam.lambdaRGuard x.vGuard +
        lam.lambdaMu * flybyRHS τ δ x.mu (smoothedSep δ x.rAttacker x.rGuard)) +
        inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) +
        inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard) := by
  rw [fbdpHamiltonian_def]; ring

/-- Angle $\varphi_a = \mathrm{atan2}(\lambda_{v_a}^T v_{a\perp}, \lambda_{v_a}^T v_a)$ between the
Attacker's velocity $v_a$ and velocity costate $\lambda_{v_a}$. -/
noncomputable def attackerControlAngle (v_a lam_va : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  atan2Real (inner ℝ lam_va (perp2D v_a)) (inner ℝ lam_va v_a)

/-- Explicit formula for `attackerControlAngle`. -/
theorem attackerControlAngle_def (v_a lam_va : EuclideanSpace ℝ (Fin 2)) :
    attackerControlAngle v_a lam_va =
      atan2Real (inner ℝ lam_va (perp2D v_a)) (inner ℝ lam_va v_a) := by rfl

/-- Angle $\varphi_g = \mathrm{atan2}(-\lambda_{v_g}^T v_{g\perp}, -\lambda_{v_g}^T v_g)$ between
the Guard's velocity $v_g$ and negated velocity costate $-\lambda_{v_g}$. -/
noncomputable def guardControlAngle (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  atan2Real (-inner ℝ lam_vg (perp2D v_g)) (-inner ℝ lam_vg v_g)

/-- Explicit formula for `guardControlAngle`. -/
theorem guardControlAngle_def (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    guardControlAngle v_g lam_vg =
      atan2Real (-inner ℝ lam_vg (perp2D v_g)) (-inner ℝ lam_vg v_g) := by rfl

@[simp, grind =]
theorem guardControlAngle_eq_attackerControlAngle_neg (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    guardControlAngle v_g lam_vg = attackerControlAngle v_g (-lam_vg) := by
  simp [guardControlAngle_def, attackerControlAngle_def]

/-- `attackerControlAngle` always lies in the principal interval $(-\pi, \pi]$. -/
theorem attackerControlAngle_mem_Ioc (v_a lam_va : EuclideanSpace ℝ (Fin 2)) :
    attackerControlAngle v_a lam_va ∈ Set.Ioc (-Real.pi) Real.pi := atan2Real_mem_Ioc _ _

/-- `guardControlAngle` always lies in the principal interval $(-\pi, \pi]$. -/
theorem guardControlAngle_mem_Ioc (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    guardControlAngle v_g lam_vg ∈ Set.Ioc (-Real.pi) Real.pi := atan2Real_mem_Ioc _ _

private lemma sqrt_inner_sq_add_perp2D_sq (w v : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (inner ℝ w v ^ 2 + inner ℝ w (perp2D v) ^ 2) = ‖v‖ * ‖w‖ := by
  rw [sq_inner_add_sq_inner_perp2D, mul_comm (‖w‖ ^ 2) (‖v‖ ^ 2), ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg v) (norm_nonneg w))]

/-- Sine projection $\lambda_{v_a}^T v_{a\perp} = \|v_a\| \|\lambda_{v_a}\| \sin \varphi_a$. -/
theorem inner_perp2D_eq_norm_mul_sin_attackerControlAngle (v_a lam_va : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ lam_va (perp2D v_a) =
      ‖v_a‖ * ‖lam_va‖ * Real.sin (attackerControlAngle v_a lam_va) := by
  rw [attackerControlAngle_def, ← sqrt_inner_sq_add_perp2D_sq lam_va v_a, norm_mul_sin_atan2Real]

/-- Cosine projection $\lambda_{v_a}^T v_a = \|v_a\| \|\lambda_{v_a}\| \cos \varphi_a$. -/
theorem inner_eq_norm_mul_cos_attackerControlAngle (v_a lam_va : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ lam_va v_a = ‖v_a‖ * ‖lam_va‖ * Real.cos (attackerControlAngle v_a lam_va) := by
  rw [attackerControlAngle_def, ← sqrt_inner_sq_add_perp2D_sq lam_va v_a, norm_mul_cos_atan2Real]

/-- Sine projection $-\lambda_{v_g}^T v_{g\perp} = \|v_g\| \|\lambda_{v_g}\| \sin \varphi_g$. -/
theorem neg_inner_perp2D_eq_norm_mul_sin_guardControlAngle
    (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    -inner ℝ lam_vg (perp2D v_g) =
      ‖v_g‖ * ‖lam_vg‖ * Real.sin (guardControlAngle v_g lam_vg) := by
  simpa using inner_perp2D_eq_norm_mul_sin_attackerControlAngle v_g (-lam_vg)

/-- Cosine projection $-\lambda_{v_g}^T v_g = \|v_g\| \|\lambda_{v_g}\| \cos \varphi_g$. -/
theorem neg_inner_eq_norm_mul_cos_guardControlAngle (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    -inner ℝ lam_vg v_g = ‖v_g‖ * ‖lam_vg‖ * Real.cos (guardControlAngle v_g lam_vg) := by
  simpa using inner_eq_norm_mul_cos_attackerControlAngle v_g (-lam_vg)

/-- Reduced dimensionless control objective
$g(Cd, \varphi, u) = \sin \varphi \cdot u - Cd \cos \varphi \cdot u^2$. -/
noncomputable def angleControlObj (Cd φ u : ℝ) : ℝ :=
  Real.sin φ * u - Cd * Real.cos φ * u ^ 2

/-- Explicit formula for `angleControlObj`. -/
theorem angleControlObj_def (Cd φ u : ℝ) :
    angleControlObj Cd φ u = Real.sin φ * u - Cd * Real.cos φ * u ^ 2 := by rfl

@[simp, grind =]
theorem angleControlObj_neg_neg (Cd φ u : ℝ) :
    angleControlObj Cd (-φ) (-u) = angleControlObj Cd φ u := by
  rw [angleControlObj_def, angleControlObj_def, Real.sin_neg, Real.cos_neg]; ring

/-- Exact decomposition of the Attacker's velocity-costate acceleration pairing in terms of
`angleControlObj`. -/
theorem inner_scaledAccel_eq_angleControlObj_attacker
    (ζ_a Cd0_a Cd_a u_a : ℝ) (v_a lam_va : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u_a v_a) =
      -ζ_a * ‖v_a‖ * Cd0_a * inner ℝ lam_va v_a +
        ζ_a * ‖v_a‖ ^ 2 * ‖lam_va‖ *
          angleControlObj Cd_a (attackerControlAngle v_a lam_va) u_a := by
  rw [inner_scaledAccel_right, totalDragCoeff_def, angleControlObj_def,
    inner_perp2D_eq_norm_mul_sin_attackerControlAngle v_a lam_va,
    inner_eq_norm_mul_cos_attackerControlAngle v_a lam_va]
  ring

/-- Exact decomposition of the Guard's velocity-costate acceleration pairing in terms of
`angleControlObj` (with negative sign reflecting Guard minimization). -/
theorem inner_scaledAccel_eq_angleControlObj_guard
    (ζ_g Cd0_g Cd_g u_g : ℝ) (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ lam_vg (scaledAccel ζ_g Cd0_g Cd_g u_g v_g) =
      -ζ_g * ‖v_g‖ * Cd0_g * inner ℝ lam_vg v_g -
        ζ_g * ‖v_g‖ ^ 2 * ‖lam_vg‖ *
          angleControlObj Cd_g (guardControlAngle v_g lam_vg) u_g := by
  have h := inner_scaledAccel_eq_angleControlObj_attacker ζ_g Cd0_g Cd_g u_g v_g (-lam_vg)
  rw [inner_neg_left, inner_neg_left, norm_neg, ← guardControlAngle_eq_attackerControlAngle_neg]
    at h
  linarith

/-- Induced-drag control-moderation threshold $\bar{\varphi}_i = \arctan(2 Cd_{\alpha^2_i})$. -/
noncomputable def moderationAngle (Cd : ℝ) : ℝ := Real.arctan (2 * Cd)

/-- Explicit formula for `moderationAngle`. -/
theorem moderationAngle_def (Cd : ℝ) : moderationAngle Cd = Real.arctan (2 * Cd) := by rfl

@[simp, grind =]
theorem moderationAngle_zero : moderationAngle 0 = 0 := by simp [moderationAngle_def]

@[simp, grind =]
theorem tan_moderationAngle (Cd : ℝ) : Real.tan (moderationAngle Cd) = 2 * Cd := by
  rw [moderationAngle_def, Real.tan_arctan]

/-- Nonnegativity `0 ≤ moderationAngle Cd` for `0 ≤ Cd`. -/
theorem moderationAngle_nonneg {Cd : ℝ} (hCd : 0 ≤ Cd) : 0 ≤ moderationAngle Cd := by
  rw [moderationAngle_def, ← Real.arctan_zero]
  exact Real.arctan_mono (by linarith)

/-- For `0 < Cd`, `moderationAngle Cd` lies strictly in `(0, π / 2)`. -/
theorem moderationAngle_mem_Ioo {Cd : ℝ} (hCd : 0 < Cd) :
    moderationAngle Cd ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [moderationAngle_def]
  exact ⟨by rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by linarith),
    Real.arctan_lt_pi_div_two (2 * Cd)⟩

/-- Closed-form piecewise optimal scaled control $u_i^* \in [-1, 1]$ solving
$\max_{|u_i| \le 1} [\sin \varphi_i \cdot u_i - Cd_{\alpha^2_i} \cos \varphi_i \cdot u_i^2]$. -/
noncomputable def optimalScaledControl (Cd φ : ℝ) : ℝ :=
  if moderationAngle Cd < φ then 1
  else if |φ| ≤ moderationAngle Cd then Real.tan φ / (2 * Cd)
  else -1

/-- Explicit formula for `optimalScaledControl`. -/
theorem optimalScaledControl_def (Cd φ : ℝ) :
    optimalScaledControl Cd φ =
      if moderationAngle Cd < φ then 1
      else if |φ| ≤ moderationAngle Cd then Real.tan φ / (2 * Cd)
      else -1 := by rfl

/-- Upper saturation branch `optimalScaledControl Cd φ = 1` when `moderationAngle Cd < φ`. -/
theorem optimalScaledControl_of_gt {Cd φ : ℝ} (hφ : moderationAngle Cd < φ) :
    optimalScaledControl Cd φ = 1 := by
  rw [optimalScaledControl_def, ite_eq_left hφ]

/-- Moderated linear-tangent branch `optimalScaledControl Cd φ = Real.tan φ / (2 * Cd)` when
`|φ| ≤ moderationAngle Cd`. -/
theorem optimalScaledControl_of_abs_le {Cd φ : ℝ} (hφ : |φ| ≤ moderationAngle Cd) :
    optimalScaledControl Cd φ = Real.tan φ / (2 * Cd) := by
  have hnot_gt : ¬ moderationAngle Cd < φ := not_lt.mpr ((le_abs_self φ).trans hφ)
  rw [optimalScaledControl_def, ite_eq_right hnot_gt, ite_eq_left hφ]

/-- Lower saturation branch `optimalScaledControl Cd φ = -1` when `0 ≤ Cd` and
`φ < -moderationAngle Cd`. -/
theorem optimalScaledControl_of_lt_neg {Cd φ : ℝ} (hCd : 0 ≤ Cd)
    (hφ : φ < -moderationAngle Cd) :
    optimalScaledControl Cd φ = -1 := by
  have hmod : 0 ≤ moderationAngle Cd := moderationAngle_nonneg hCd
  have hnot_gt : ¬ moderationAngle Cd < φ := not_lt.mpr (by linarith)
  have hnot_abs : ¬ |φ| ≤ moderationAngle Cd := fun h ↦ by linarith [(abs_le.mp h).1]
  rw [optimalScaledControl_def, ite_eq_right hnot_gt, ite_eq_right hnot_abs]

private lemma lt_neg_of_not_gt_of_not_abs_le {a φ : ℝ} (hgt : ¬ a < φ) (habs : ¬ |φ| ≤ a) :
    φ < -a := by
  push Not at hgt habs
  rcases le_or_gt 0 φ with h0 | h0
  · rw [abs_of_nonneg h0] at habs; linarith
  · rw [abs_of_neg h0] at habs; linarith

/-- Odd symmetry `optimalScaledControl Cd (-φ) = -optimalScaledControl Cd φ` for `0 ≤ Cd`. -/
theorem optimalScaledControl_neg {Cd : ℝ} (hCd : 0 ≤ Cd) (φ : ℝ) :
    optimalScaledControl Cd (-φ) = -optimalScaledControl Cd φ := by
  by_cases hgt : moderationAngle Cd < φ
  · rw [optimalScaledControl_of_gt hgt, optimalScaledControl_of_lt_neg hCd (by linarith)]
  · by_cases habs : |φ| ≤ moderationAngle Cd
    · have habs_neg : |-φ| ≤ moderationAngle Cd := by simpa only [abs_neg] using habs
      rw [optimalScaledControl_of_abs_le habs, optimalScaledControl_of_abs_le habs_neg,
        Real.tan_neg, neg_div]
    · have hlt := lt_neg_of_not_gt_of_not_abs_le hgt habs
      rw [optimalScaledControl_of_lt_neg hCd hlt, optimalScaledControl_of_gt (by linarith), neg_neg]

/-- Control admissibility: `optimalScaledControl Cd φ ∈ Set.Icc (-1) 1` for all `0 < Cd` and
`φ : ℝ`. -/
theorem optimalScaledControl_mem_Icc {Cd : ℝ} (hCd : 0 < Cd) (φ : ℝ) :
    optimalScaledControl Cd φ ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hgt : moderationAngle Cd < φ
  · rw [optimalScaledControl_of_gt hgt]; constructor <;> norm_num
  · by_cases habs : |φ| ≤ moderationAngle Cd
    · rw [optimalScaledControl_of_abs_le habs]
      have hmod := moderationAngle_mem_Ioo hCd
      have hφ_mem : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        abs_lt.mp (lt_of_le_of_lt habs hmod.2)
      have hmod_mem : moderationAngle Cd ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hmod.1, hmod.2], hmod.2⟩
      have hneg_mem : -moderationAngle Cd ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hmod.1, hmod.2], by linarith [hmod.1, hmod.2]⟩
      rw [abs_le] at habs
      have hlo : -(2 * Cd) ≤ Real.tan φ := by
        calc -(2 * Cd) = Real.tan (-moderationAngle Cd) := by
              rw [Real.tan_neg, tan_moderationAngle]
          _ ≤ Real.tan φ := Real.strictMonoOn_tan.monotoneOn hneg_mem hφ_mem habs.1
      have hhi : Real.tan φ ≤ 2 * Cd := by
        calc Real.tan φ ≤ Real.tan (moderationAngle Cd) :=
              Real.strictMonoOn_tan.monotoneOn hφ_mem hmod_mem habs.2
          _ = 2 * Cd := tan_moderationAngle Cd
      have h2Cd : 0 < 2 * Cd := by positivity
      exact ⟨(le_div_iff₀ h2Cd).mpr (by linarith), (div_le_iff₀ h2Cd).mpr (by linarith)⟩
    · rw [optimalScaledControl_def, ite_eq_right hgt, ite_eq_right habs]
      constructor <;> norm_num

private lemma angleControlObj_le_one_of_gt {Cd φ u : ℝ} (hCd : 0 < Cd)
    (hφ_gt : moderationAngle Cd < φ) (hφ_le : φ ≤ Real.pi) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    angleControlObj Cd φ u ≤ angleControlObj Cd φ 1 ∧
      (φ < Real.pi → angleControlObj Cd φ u = angleControlObj Cd φ 1 → u = 1) := by
  have hmod := moderationAngle_mem_Ioo hCd
  rcases lt_or_ge φ (Real.pi / 2) with hacute | hobtuse
  · have hcos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmod.1, hφ_gt, Real.pi_pos], hacute⟩
    have htan_gt : 2 * Cd < Real.tan φ := by
      rw [← tan_moderationAngle Cd]
      exact Real.strictMonoOn_tan ⟨by linarith [hmod.1, hmod.2], hmod.2⟩
        ⟨by linarith [hmod.1, hφ_gt, Real.pi_pos], hacute⟩ hφ_gt
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan_gt
    have hdiff : angleControlObj Cd φ 1 - angleControlObj Cd φ u =
        (1 - u) * (Real.sin φ - Cd * Real.cos φ * (1 + u)) := by
      rw [angleControlObj_def, angleControlObj_def]; ring
    have hfac : 0 < Real.sin φ - Cd * Real.cos φ * (1 + u) := by
      nlinarith [mul_pos hCd hcos, hu.2]
    refine ⟨by nlinarith [hdiff, hu.2, hfac], fun _ heq ↦ ?_⟩
    have hz : (1 - u) * (Real.sin φ - Cd * Real.cos φ * (1 + u)) = 0 := by linarith [hdiff, heq]
    exact (mul_eq_zero.mp hz).elim (fun h1 ↦ by linarith) (fun h2 ↦ False.elim (hfac.ne' h2))
  · have hsin_nonneg : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hφ_le
    have hcos_nonpos : Real.cos φ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hobtuse (by linarith [Real.pi_pos])
    have husq : u ^ 2 ≤ 1 ^ 2 := by nlinarith [hu.1, hu.2]
    have hcoeff : 0 ≤ -Cd * Real.cos φ := mul_nonneg_of_nonpos_of_nonpos (by linarith) hcos_nonpos
    have hterm1 : Real.sin φ * u ≤ Real.sin φ * 1 := mul_le_mul_of_nonneg_left hu.2 hsin_nonneg
    have hterm2 : -Cd * Real.cos φ * u ^ 2 ≤ -Cd * Real.cos φ * 1 ^ 2 :=
      mul_le_mul_of_nonneg_left husq hcoeff
    refine ⟨by rw [angleControlObj_def, angleControlObj_def]; linarith, fun hlt_pi heq ↦ ?_⟩
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hlt_pi
    rw [angleControlObj_def, angleControlObj_def] at heq
    exact mul_left_cancel₀ hsin_pos.ne' (by linarith)

/-- Global optimality of `optimalScaledControl Cd φ` for `angleControlObj Cd φ` on `[-1, 1]` across
all `0 < Cd` and all angles `φ ∈ (-π, π]` (including acute, moderated, and obtuse angles). -/
theorem isMaxOn_angleControlObj_optimalScaledControl {Cd φ : ℝ} (hCd : 0 < Cd)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    IsMaxOn (angleControlObj Cd φ) (Set.Icc (-1 : ℝ) 1) (optimalScaledControl Cd φ) := by
  intro u hu
  change angleControlObj Cd φ u ≤ angleControlObj Cd φ (optimalScaledControl Cd φ)
  by_cases hgt : moderationAngle Cd < φ
  · rw [optimalScaledControl_of_gt hgt]
    exact (angleControlObj_le_one_of_gt hCd hgt hφ.2 hu).1
  · by_cases habs : |φ| ≤ moderationAngle Cd
    · rw [optimalScaledControl_of_abs_le habs]
      have hmod := moderationAngle_mem_Ioo hCd
      have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt habs hmod.2))
      have hsin : Real.sin φ = Real.cos φ * Real.tan φ := by
        rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
      have hsq : angleControlObj Cd φ (Real.tan φ / (2 * Cd)) - angleControlObj Cd φ u =
          Cd * Real.cos φ * (u - Real.tan φ / (2 * Cd)) ^ 2 := by
        rw [angleControlObj_def, angleControlObj_def, hsin]; field_simp [hCd.ne']; ring
      have hnonneg : 0 ≤ Cd * Real.cos φ * (u - Real.tan φ / (2 * Cd)) ^ 2 := by positivity
      linarith
    · have hlt := lt_neg_of_not_gt_of_not_abs_le hgt habs
      rw [optimalScaledControl_of_lt_neg hCd.le hlt]
      have hneg_u : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hsym : angleControlObj Cd (-φ) (-u) ≤ angleControlObj Cd (-φ) 1 :=
        (angleControlObj_le_one_of_gt hCd (by linarith) (by linarith [hφ.1]) hneg_u).1
      have h1 : angleControlObj Cd (-φ) 1 = angleControlObj Cd φ (-1) := by
        simpa using angleControlObj_neg_neg Cd φ (-1)
      rwa [angleControlObj_neg_neg, h1] at hsym

/-- Strict uniqueness of the maximizer `optimalScaledControl Cd φ` on `[-1, 1]` whenever `0 < Cd`
and `φ ∈ (-π, π)` (`φ ≠ π`). -/
theorem eq_optimalScaledControl_of_isMaxOn_angleControlObj {Cd φ u : ℝ} (hCd : 0 < Cd)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (angleControlObj Cd φ) (Set.Icc (-1 : ℝ) 1) u) :
    u = optimalScaledControl Cd φ := by
  have hopt_mem := optimalScaledControl_mem_Icc hCd φ
  have hopt_max := isMaxOn_angleControlObj_optimalScaledControl hCd ⟨hφ.1, hφ.2.le⟩
  have heq : angleControlObj Cd φ u = angleControlObj Cd φ (optimalScaledControl Cd φ) :=
    le_antisymm (hopt_max hu) (hmax hopt_mem)
  by_cases hgt : moderationAngle Cd < φ
  · rw [optimalScaledControl_of_gt hgt] at heq ⊢
    exact (angleControlObj_le_one_of_gt hCd hgt hφ.2.le hu).2 hφ.2 heq
  · by_cases habs : |φ| ≤ moderationAngle Cd
    · rw [optimalScaledControl_of_abs_le habs] at heq ⊢
      have hmod := moderationAngle_mem_Ioo hCd
      have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt habs hmod.2))
      have hsin : Real.sin φ = Real.cos φ * Real.tan φ := by
        rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
      have hsq : Cd * Real.cos φ * (u - Real.tan φ / (2 * Cd)) ^ 2 = 0 := by
        have hid : Cd * Real.cos φ * (u - Real.tan φ / (2 * Cd)) ^ 2 =
            angleControlObj Cd φ (Real.tan φ / (2 * Cd)) - angleControlObj Cd φ u := by
          rw [angleControlObj_def, angleControlObj_def, hsin]; field_simp [hCd.ne']; ring
        linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hsq).resolve_left (mul_pos hCd hcos).ne'))
    · have hlt := lt_neg_of_not_gt_of_not_abs_le hgt habs
      rw [optimalScaledControl_of_lt_neg hCd.le hlt] at heq ⊢
      have hneg_u : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h1 : angleControlObj Cd φ (-1) = angleControlObj Cd (-φ) 1 := by
        simpa using (angleControlObj_neg_neg Cd φ (-1)).symm
      have heq_neg : angleControlObj Cd (-φ) (-u) = angleControlObj Cd (-φ) 1 := by
        rw [angleControlObj_neg_neg, heq, h1]
      have hnu := (angleControlObj_le_one_of_gt hCd (by linarith) (by linarith [hφ.1]) hneg_u).2
        (by linarith [hφ.1]) heq_neg
      linarith

/-- Attacker optimal control theorem: for `0 ≤ ζ_a` and `0 < Cd_a`,
`optimalScaledControl Cd_a (attackerControlAngle v_a lam_va)` maximizes
`u_a ↦ inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u_a v_a)` over `[-1, 1]`. -/
theorem isMaxOn_attackerAccelPairing {ζ_a Cd0_a Cd_a : ℝ}
    (hζ : 0 ≤ ζ_a) (hCd : 0 < Cd_a) (v_a lam_va : EuclideanSpace ℝ (Fin 2)) :
    IsMaxOn (fun u_a ↦ inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u_a v_a))
      (Set.Icc (-1 : ℝ) 1)
      (optimalScaledControl Cd_a (attackerControlAngle v_a lam_va)) := by
  intro u_a hu_a
  change inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u_a v_a) ≤
    inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a
      (optimalScaledControl Cd_a (attackerControlAngle v_a lam_va)) v_a)
  have hmax : angleControlObj Cd_a (attackerControlAngle v_a lam_va) u_a ≤
      angleControlObj Cd_a (attackerControlAngle v_a lam_va)
        (optimalScaledControl Cd_a (attackerControlAngle v_a lam_va)) :=
    isMaxOn_angleControlObj_optimalScaledControl hCd (attackerControlAngle_mem_Ioc v_a lam_va) hu_a
  have hfac : 0 ≤ ζ_a * ‖v_a‖ ^ 2 * ‖lam_va‖ := by positivity
  rw [inner_scaledAccel_eq_angleControlObj_attacker, inner_scaledAccel_eq_angleControlObj_attacker]
  nlinarith

/-- Uniqueness of the Attacker's optimal control on `[-1, 1]` whenever `0 < ζ_a`, `v_a ≠ 0`,
`lam_va ≠ 0`, and `attackerControlAngle v_a lam_va ≠ Real.pi`. -/
theorem eq_optimalScaledControl_of_isMaxOn_attackerAccelPairing {ζ_a Cd0_a Cd_a u_a : ℝ}
    (hζ : 0 < ζ_a) (hCd : 0 < Cd_a) {v_a lam_va : EuclideanSpace ℝ (Fin 2)}
    (hv : v_a ≠ 0) (hlam : lam_va ≠ 0)
    (hpi : attackerControlAngle v_a lam_va ≠ Real.pi)
    (hu : u_a ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun u ↦ inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u v_a))
      (Set.Icc (-1 : ℝ) 1) u_a) :
    u_a = optimalScaledControl Cd_a (attackerControlAngle v_a lam_va) := by
  have hφ_oc := attackerControlAngle_mem_Ioc v_a lam_va
  have hφ_oo : attackerControlAngle v_a lam_va ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨hφ_oc.1, lt_of_le_of_ne hφ_oc.2 hpi⟩
  have hfac : 0 < ζ_a * ‖v_a‖ ^ 2 * ‖lam_va‖ :=
    mul_pos (mul_pos hζ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))) (norm_pos_iff.mpr hlam)
  refine eq_optimalScaledControl_of_isMaxOn_angleControlObj hCd hφ_oo hu fun u' hu' ↦ ?_
  change angleControlObj Cd_a (attackerControlAngle v_a lam_va) u' ≤
    angleControlObj Cd_a (attackerControlAngle v_a lam_va) u_a
  have hle : inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u' v_a) ≤
      inner ℝ lam_va (scaledAccel ζ_a Cd0_a Cd_a u_a v_a) := hmax hu'
  rw [inner_scaledAccel_eq_angleControlObj_attacker,
    inner_scaledAccel_eq_angleControlObj_attacker] at hle
  nlinarith

/-- Guard optimal control theorem: for `0 ≤ ζ_g` and `0 < Cd_g`,
`optimalScaledControl Cd_g (guardControlAngle v_g lam_vg)` minimizes
`u_g ↦ inner ℝ lam_vg (scaledAccel ζ_g Cd0_g Cd_g u_g v_g)` over `[-1, 1]`. -/
theorem isMinOn_guardAccelPairing {ζ_g Cd0_g Cd_g : ℝ}
    (hζ : 0 ≤ ζ_g) (hCd : 0 < Cd_g) (v_g lam_vg : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (fun u_g ↦ inner ℝ lam_vg (scaledAccel ζ_g Cd0_g Cd_g u_g v_g))
      (Set.Icc (-1 : ℝ) 1)
      (optimalScaledControl Cd_g (guardControlAngle v_g lam_vg)) := by
  intro u_g hu_g
  change inner ℝ lam_vg (scaledAccel ζ_g Cd0_g Cd_g
      (optimalScaledControl Cd_g (guardControlAngle v_g lam_vg)) v_g) ≤
    inner ℝ lam_vg (scaledAccel ζ_g Cd0_g Cd_g u_g v_g)
  have hmax : angleControlObj Cd_g (guardControlAngle v_g lam_vg) u_g ≤
      angleControlObj Cd_g (guardControlAngle v_g lam_vg)
        (optimalScaledControl Cd_g (guardControlAngle v_g lam_vg)) :=
    isMaxOn_angleControlObj_optimalScaledControl hCd (guardControlAngle_mem_Ioc v_g lam_vg) hu_g
  have hfac : 0 ≤ ζ_g * ‖v_g‖ ^ 2 * ‖lam_vg‖ := by positivity
  rw [inner_scaledAccel_eq_angleControlObj_guard, inner_scaledAccel_eq_angleControlObj_guard]
  nlinarith

/-- Optimal feedback scaled control $u_a^*(x, \lambda)$ for the Attacker. -/
noncomputable def optimalAttackerControl (Cd_a : ℝ) (x : FBDPState) (lam : FBDPCostate) : ℝ :=
  optimalScaledControl Cd_a (attackerControlAngle x.vAttacker lam.lambdaVAttacker)

/-- Explicit formula for `optimalAttackerControl`. -/
theorem optimalAttackerControl_def (Cd_a : ℝ) (x : FBDPState) (lam : FBDPCostate) :
    optimalAttackerControl Cd_a x lam =
      optimalScaledControl Cd_a (attackerControlAngle x.vAttacker lam.lambdaVAttacker) := by rfl

/-- Optimal feedback scaled control $u_g^*(x, \lambda)$ for the Guard. -/
noncomputable def optimalGuardControl (Cd_g : ℝ) (x : FBDPState) (lam : FBDPCostate) : ℝ :=
  optimalScaledControl Cd_g (guardControlAngle x.vGuard lam.lambdaVGuard)

/-- Explicit formula for `optimalGuardControl`. -/
theorem optimalGuardControl_def (Cd_g : ℝ) (x : FBDPState) (lam : FBDPCostate) :
    optimalGuardControl Cd_g x lam =
      optimalScaledControl Cd_g (guardControlAngle x.vGuard lam.lambdaVGuard) := by rfl

/-- Global saddle-point theorem for `fbdpHamiltonian` on `[-1, 1] × [-1, 1]` at the closed-form
optimal controls `(optimalAttackerControl Cd_a x lam, optimalGuardControl Cd_g x lam)`. -/
theorem fbdpHamiltonian_saddle_point {ζ_g Cd_a Cd_g : ℝ}
    (hζ_g : 0 ≤ ζ_g) (hCd_a : 0 < Cd_a) (hCd_g : 0 < Cd_g)
    (Cd0_a Cd0_g τ δ : ℝ) (x : FBDPState) (lam : FBDPCostate)
    {u_a u_g : ℝ} (hu_a : u_a ∈ Set.Icc (-1 : ℝ) 1) (hu_g : u_g ∈ Set.Icc (-1 : ℝ) 1) :
    let u_a_star := optimalAttackerControl Cd_a x lam
    let u_g_star := optimalGuardControl Cd_g x lam
    fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g_star x lam ≤
        fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a_star u_g_star x lam ∧
      fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a_star u_g_star x lam ≤
        fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a_star u_g x lam := by
  intro u_a_star u_g_star
  have ha : inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) ≤
      inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a_star x.vAttacker) :=
    isMaxOn_attackerAccelPairing (Cd0_a := Cd0_a) zero_le_one hCd_a
      x.vAttacker lam.lambdaVAttacker hu_a
  have hg : inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g_star x.vGuard) ≤
      inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard) :=
    isMinOn_guardAccelPairing (Cd0_g := Cd0_g) hζ_g hCd_g x.vGuard lam.lambdaVGuard hu_g
  simp only [fbdpHamiltonian_def]
  constructor <;> linarith

/-- Isaacs minimax condition for `fbdpHamiltonian` on `[-1, 1] × [-1, 1]`: both iterated extrema
$\sup_{|u_a| \le 1} \inf_{|u_g| \le 1} \mathcal{H}$ and
$\inf_{|u_g| \le 1} \sup_{|u_a| \le 1} \mathcal{H}$ equal the saddle value at `(u_a^*, u_g^*)`. -/
theorem fbdpHamiltonian_max_min_eq_min_max {ζ_g Cd_a Cd_g : ℝ}
    (hζ_g : 0 ≤ ζ_g) (hCd_a : 0 < Cd_a) (hCd_g : 0 < Cd_g)
    (Cd0_a Cd0_g τ δ : ℝ) (x : FBDPState) (lam : FBDPCostate) :
    let H := fun u_a u_g ↦ fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g x lam
    let u_a_star := optimalAttackerControl Cd_a x lam
    let u_g_star := optimalGuardControl Cd_g x lam
    sSup ((fun u_a ↦ sInf ((fun u_g ↦ H u_a u_g) '' Set.Icc (-1 : ℝ) 1)) '' Set.Icc (-1 : ℝ) 1) =
        H u_a_star u_g_star ∧
      sInf ((fun u_g ↦ sSup ((fun u_a ↦ H u_a u_g) '' Set.Icc (-1 : ℝ) 1)) '' Set.Icc (-1 : ℝ) 1) =
        H u_a_star u_g_star := by
  intro H u_a_star u_g_star
  have hua_mem : u_a_star ∈ Set.Icc (-1 : ℝ) 1 := optimalScaledControl_mem_Icc hCd_a _
  have hug_mem : u_g_star ∈ Set.Icc (-1 : ℝ) 1 := optimalScaledControl_mem_Icc hCd_g _
  have hinner_inf : ∀ u_a, sInf ((fun u_g ↦ H u_a u_g) '' Set.Icc (-1 : ℝ) 1) = H u_a u_g_star := by
    intro u_a
    refine sInf_image_eq_of_isMinOn hug_mem fun u_g hu_g ↦ ?_
    change H u_a u_g_star ≤ H u_a u_g
    have hg : inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g_star x.vGuard) ≤
        inner ℝ lam.lambdaVGuard (scaledAccel ζ_g Cd0_g Cd_g u_g x.vGuard) :=
      isMinOn_guardAccelPairing (Cd0_g := Cd0_g) hζ_g hCd_g x.vGuard lam.lambdaVGuard hu_g
    simp only [H, fbdpHamiltonian_def]
    linarith
  have hinner_sup : ∀ u_g, sSup ((fun u_a ↦ H u_a u_g) '' Set.Icc (-1 : ℝ) 1) = H u_a_star u_g := by
    intro u_g
    refine sSup_image_eq_of_isMaxOn hua_mem fun u_a hu_a ↦ ?_
    change H u_a u_g ≤ H u_a_star u_g
    have ha : inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a x.vAttacker) ≤
        inner ℝ lam.lambdaVAttacker (scaledAccel 1 Cd0_a Cd_a u_a_star x.vAttacker) :=
      isMaxOn_attackerAccelPairing (Cd0_a := Cd0_a) zero_le_one hCd_a
        x.vAttacker lam.lambdaVAttacker hu_a
    simp only [H, fbdpHamiltonian_def]
    linarith
  constructor
  · simp only [hinner_inf]
    exact sSup_image_eq_of_isMaxOn hua_mem fun u_a hu_a ↦
      (fbdpHamiltonian_saddle_point hζ_g hCd_a hCd_g Cd0_a Cd0_g τ δ x lam hu_a hug_mem).1
  · simp only [hinner_sup]
    exact sInf_image_eq_of_isMinOn hug_mem fun u_g hu_g ↦
      (fbdpHamiltonian_saddle_point hζ_g hCd_a hCd_g Cd0_a Cd0_g τ δ x lam hua_mem hu_g).2

/-! ### 5. Terminal Control Vanishing and Low-Induced-Drag Bang-Bang Limit -/

/-- At zero control angle $\varphi = 0$, `optimalScaledControl Cd 0 = 0` for `0 ≤ Cd`. -/
@[simp, grind =]
theorem optimalScaledControl_zero_right {Cd : ℝ} (hCd : 0 ≤ Cd) :
    optimalScaledControl Cd 0 = 0 := by
  rw [optimalScaledControl_of_abs_le (by simpa using moderationAngle_nonneg hCd)]; simp

/-- Positive collinearity $\lambda_{v_a} = c v_a$ ($0 \le c$) gives $\varphi_a = 0$. -/
theorem attackerControlAngle_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (v_a : EuclideanSpace ℝ (Fin 2)) : attackerControlAngle v_a (c • v_a) = 0 := by
  rw [attackerControlAngle_def, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    inner_self_perp2D, mul_zero, real_inner_self_eq_norm_sq]
  exact atan2Real_zero_left_of_nonneg (mul_nonneg hc (sq_nonneg ‖v_a‖))

/-- Antiparallel collinearity $\lambda_{v_a} = c v_a$ ($c < 0$, $v_a \ne 0$) gives
$\varphi_a = \pi$. -/
theorem attackerControlAngle_smul_of_neg {c : ℝ} (hc : c < 0)
    {v_a : EuclideanSpace ℝ (Fin 2)} (hv : v_a ≠ 0) :
    attackerControlAngle v_a (c • v_a) = Real.pi := by
  rw [attackerControlAngle_def, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    inner_self_perp2D, mul_zero, real_inner_self_eq_norm_sq]
  exact atan2Real_zero_left_of_neg
    (mul_neg_of_neg_of_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)))

/-- Guard terminal transversality alignment $\lambda_{v_g} = -(\phi_{v_g} / \|v_g\|) v_g$ with
$0 \le \phi_{v_g}$ gives $\varphi_g = 0$. -/
theorem guardControlAngle_eq_zero_of_transversality {φ_vg : ℝ} (hφ : 0 ≤ φ_vg)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    guardControlAngle v_g (-(φ_vg / ‖v_g‖) • v_g) = 0 := by
  rw [guardControlAngle_eq_attackerControlAngle_neg, neg_smul, neg_neg]
  exact attackerControlAngle_smul_of_nonneg (div_nonneg hφ (norm_nonneg v_g)) v_g

/-- Vanishing Attacker terminal optimal control $u_a^*(t_f) = 0$ under nonnegative collinearity
$\lambda_{v_a}(t_f) = c v_a(t_f)$ ($0 \le c$, e.g. FATS transversality with $0 \le \phi_{v_a}$). -/
theorem optimalScaledControl_attacker_eq_zero_of_collinear {Cd_a c : ℝ}
    (hCd : 0 ≤ Cd_a) (hc : 0 ≤ c) (v_a : EuclideanSpace ℝ (Fin 2)) :
    optimalScaledControl Cd_a (attackerControlAngle v_a (c • v_a)) = 0 := by
  rw [attackerControlAngle_smul_of_nonneg hc v_a, optimalScaledControl_zero_right hCd]

/-- Vanishing Guard terminal optimal control $u_g^*(t_f) = 0$ under terminal transversality
$\lambda_{v_g}(t_f) = -(\phi_{v_g} / \|v_g(t_f)\|) v_g(t_f)$ with $0 \le \phi_{v_g}$. -/
theorem optimalScaledControl_guard_eq_zero_of_transversality {Cd_g φ_vg : ℝ}
    (hCd : 0 ≤ Cd_g) (hφ : 0 ≤ φ_vg) (v_g : EuclideanSpace ℝ (Fin 2)) :
    optimalScaledControl Cd_g (guardControlAngle v_g (-(φ_vg / ‖v_g‖) • v_g)) = 0 := by
  rw [guardControlAngle_eq_zero_of_transversality hφ v_g, optimalScaledControl_zero_right hCd]

/-- Vanishing of the moderated-control region in the low induced-drag limit:
$\lim_{Cd \to 0} \bar{\varphi}(Cd) = 0$. -/
theorem tendsto_moderationAngle_zero : Filter.Tendsto moderationAngle (nhds 0) (nhds 0) := by
  have hcont : Continuous moderationAngle :=
    Real.continuous_arctan.comp (continuous_const.mul continuous_id)
  simpa [moderationAngle_zero] using hcont.tendsto 0

/-- Outside the moderated region (`moderationAngle Cd < |φ|` with `0 ≤ Cd`), `optimalScaledControl`
is purely bang-bang (`1` if `0 < φ`, `-1` if `φ < 0`). -/
theorem optimalScaledControl_eq_sign_of_lt_abs {Cd φ : ℝ} (hCd : 0 ≤ Cd)
    (hφ : moderationAngle Cd < |φ|) :
    optimalScaledControl Cd φ = if 0 < φ then 1 else -1 := by
  rcases lt_or_ge 0 φ with hpos | hnonpos
  · rw [abs_of_pos hpos] at hφ; rw [ite_eq_left hpos, optimalScaledControl_of_gt hφ]
  · rw [abs_of_nonpos hnonpos] at hφ
    rw [ite_eq_right (not_lt.mpr hnonpos), optimalScaledControl_of_lt_neg hCd (by linarith)]

/-- Bang-bang convergence in the low induced-drag limit: for every nonzero angle $\varphi \ne 0$,
`optimalScaledControl Cd φ` equals `if 0 < φ then 1 else -1` for all sufficiently small `Cd > 0`. -/
theorem eventually_optimalScaledControl_eq_sign {φ : ℝ} (hφ : φ ≠ 0) :
    ∀ᶠ Cd in nhdsWithin 0 (Set.Ioi 0), optimalScaledControl Cd φ = if 0 < φ then 1 else -1 := by
  have htend : Filter.Tendsto moderationAngle (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_moderationAngle_zero.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually (Iio_mem_nhds (abs_pos.mpr hφ)), self_mem_nhdsWithin]
    with Cd hlt hCd using optimalScaledControl_eq_sign_of_lt_abs hCd.le hlt

/-! ### 6. Complete 19-Condition TPBVP Formulation and Reference-Scenario Consistency -/

/-- Componentwise time derivative of a 9D state trajectory `x : ℝ → FBDPState` at time `t`. -/
def HasFBDPStateDerivAt (x : ℝ → FBDPState) (dx : FBDPState) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (x s).rAttacker) dx.rAttacker t ∧
    HasDerivAt (fun s ↦ (x s).rGuard) dx.rGuard t ∧
    HasDerivAt (fun s ↦ (x s).vAttacker) dx.vAttacker t ∧
    HasDerivAt (fun s ↦ (x s).vGuard) dx.vGuard t ∧ HasDerivAt (fun s ↦ (x s).mu) dx.mu t

/-- Explicit unfolding of `HasFBDPStateDerivAt`. -/
theorem hasFBDPStateDerivAt_def (x : ℝ → FBDPState) (dx : FBDPState) (t : ℝ) :
    HasFBDPStateDerivAt x dx t ↔
      HasDerivAt (fun s ↦ (x s).rAttacker) dx.rAttacker t ∧
        HasDerivAt (fun s ↦ (x s).rGuard) dx.rGuard t ∧
        HasDerivAt (fun s ↦ (x s).vAttacker) dx.vAttacker t ∧
        HasDerivAt (fun s ↦ (x s).vGuard) dx.vGuard t ∧
        HasDerivAt (fun s ↦ (x s).mu) dx.mu t := by rfl

/-- Componentwise time derivative of a 9D costate trajectory `lam : ℝ → FBDPCostate` at `t`. -/
def HasFBDPCostateDerivAt (lam : ℝ → FBDPCostate) (dlam : FBDPCostate) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (lam s).lambdaRAttacker) dlam.lambdaRAttacker t ∧
    HasDerivAt (fun s ↦ (lam s).lambdaRGuard) dlam.lambdaRGuard t ∧
    HasDerivAt (fun s ↦ (lam s).lambdaVAttacker) dlam.lambdaVAttacker t ∧
    HasDerivAt (fun s ↦ (lam s).lambdaVGuard) dlam.lambdaVGuard t ∧
    HasDerivAt (fun s ↦ (lam s).lambdaMu) dlam.lambdaMu t

/-- Explicit unfolding of `HasFBDPCostateDerivAt`. -/
theorem hasFBDPCostateDerivAt_def (lam : ℝ → FBDPCostate) (dlam : FBDPCostate) (t : ℝ) :
    HasFBDPCostateDerivAt lam dlam t ↔
      HasDerivAt (fun s ↦ (lam s).lambdaRAttacker) dlam.lambdaRAttacker t ∧
        HasDerivAt (fun s ↦ (lam s).lambdaRGuard) dlam.lambdaRGuard t ∧
        HasDerivAt (fun s ↦ (lam s).lambdaVAttacker) dlam.lambdaVAttacker t ∧
        HasDerivAt (fun s ↦ (lam s).lambdaVGuard) dlam.lambdaVGuard t ∧
        HasDerivAt (fun s ↦ (lam s).lambdaMu) dlam.lambdaMu t := by rfl

/-- Complete 19-condition Constrained Attacker Terminal Speed (CATS) TPBVP solution `(x, lam, t_f)`
over `[0, t_f]` (`0 < t_f`). -/
def IsFBDPTPBVPSolution (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 r_target : EuclideanSpace ℝ (Fin 2)) (V_term φ_vg : ℝ)
    (x : ℝ → FBDPState) (lam : ℝ → FBDPCostate) (t_f : ℝ) : Prop :=
  0 < t_f ∧ (x 0).rAttacker = r_a0 ∧ (x 0).rGuard = r_g0 ∧
    (x 0).vAttacker = v_a0 ∧ (x 0).vGuard = v_g0 ∧
    (x 0).mu = initialFlybyValue τ δ r_a0 r_g0 v_a0 v_g0 ∧
    (∀ t ∈ Set.Icc 0 t_f, (x t).vAttacker ≠ 0 ∧ (x t).vGuard ≠ 0) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      let u_a := optimalAttackerControl Cd_a (x t) (lam t)
      let u_g := optimalGuardControl Cd_g (x t) (lam t)
      HasFBDPStateDerivAt x (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g (x t)) t ∧
        HasFBDPCostateDerivAt lam
          (fbdpCostateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g (x t) (lam t)) t) ∧
    IsCATSTerminalBC r_target V_term φ_vg (x t_f) (lam t_f) ∧
    fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ
      (optimalAttackerControl Cd_a (x t_f) (lam t_f))
      (optimalGuardControl Cd_g (x t_f) (lam t_f)) (x t_f) (lam t_f) = 0

/-- Complete 19-condition Free Attacker Terminal Speed (FATS) TPBVP solution `(x, lam, t_f)` over
`[0, t_f]` (`0 < t_f`). -/
def IsFBDPTPBVPFreeSpeedSolution (ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 r_target : EuclideanSpace ℝ (Fin 2)) (φ_va φ_vg : ℝ)
    (x : ℝ → FBDPState) (lam : ℝ → FBDPCostate) (t_f : ℝ) : Prop :=
  0 < t_f ∧ (x 0).rAttacker = r_a0 ∧ (x 0).rGuard = r_g0 ∧
    (x 0).vAttacker = v_a0 ∧ (x 0).vGuard = v_g0 ∧
    (x 0).mu = initialFlybyValue τ δ r_a0 r_g0 v_a0 v_g0 ∧
    (∀ t ∈ Set.Icc 0 t_f, (x t).vAttacker ≠ 0 ∧ (x t).vGuard ≠ 0) ∧
    (∀ t ∈ Set.Icc 0 t_f,
      let u_a := optimalAttackerControl Cd_a (x t) (lam t)
      let u_g := optimalGuardControl Cd_g (x t) (lam t)
      HasFBDPStateDerivAt x (fbdpStateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g (x t)) t ∧
        HasFBDPCostateDerivAt lam
          (fbdpCostateRHS ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ u_a u_g (x t) (lam t)) t) ∧
    IsFATSTerminalBC r_target φ_va φ_vg (x t_f) (lam t_f) ∧
    fbdpHamiltonian ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ
      (optimalAttackerControl Cd_a (x t_f) (lam t_f))
      (optimalGuardControl Cd_g (x t_f) (lam t_f)) (x t_f) (lam t_f) = 0

/-- Trajectory-level CATS-to-FATS interchangeability: every CATS TPBVP solution `(x, lam, t_f)` is
a FATS TPBVP solution with
$\phi_{v_a} = \langle \lambda_{v_a}(t_f), v_a(t_f) \rangle / \|v_a(t_f)\|$. -/
theorem isFBDPTPBVPFreeSpeedSolution_of_cats
    {ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ V_term φ_vg t_f : ℝ}
    {r_a0 r_g0 v_a0 v_g0 r_target : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → FBDPState} {lam : ℝ → FBDPCostate}
    (hsol : IsFBDPTPBVPSolution ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ
      r_a0 r_g0 v_a0 v_g0 r_target V_term φ_vg x lam t_f) :
    IsFBDPTPBVPFreeSpeedSolution ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ r_a0 r_g0 v_a0 v_g0 r_target
      (inner ℝ (lam t_f).lambdaVAttacker (x t_f).vAttacker / ‖(x t_f).vAttacker‖)
      φ_vg x lam t_f := by
  rcases hsol with ⟨htf, hr_a0, hr_g0, hv_a0, hv_g0, hmu0, hvel_ne, hode, hcats, hH⟩
  exact ⟨htf, hr_a0, hr_g0, hv_a0, hv_g0, hmu0, hvel_ne, hode,
    isFATSTerminalBC_of_isCATSTerminalBC (hvel_ne t_f ⟨htf.le, le_rfl⟩).1 hcats, hH⟩

/-- Trajectory-level FATS-to-CATS interchangeability: every FATS TPBVP solution `(x, lam, t_f)` is
a CATS TPBVP solution with terminal speed constraint $V_{\mathrm{term}} = \|v_a(t_f)\|$. -/
theorem isFBDPTPBVPSolution_of_freeSpeed
    {ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ φ_va φ_vg t_f : ℝ}
    {r_a0 r_g0 v_a0 v_g0 r_target : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → FBDPState} {lam : ℝ → FBDPCostate}
    (hsol : IsFBDPTPBVPFreeSpeedSolution ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ
      r_a0 r_g0 v_a0 v_g0 r_target φ_va φ_vg x lam t_f) :
    IsFBDPTPBVPSolution ζ_g Cd0_a Cd_a Cd0_g Cd_g τ δ
      r_a0 r_g0 v_a0 v_g0 r_target ‖(x t_f).vAttacker‖ φ_vg x lam t_f := by
  rcases hsol with ⟨htf, hr_a0, hr_g0, hv_a0, hv_g0, hmu0, hvel_ne, hode, hfats, hH⟩
  exact ⟨htf, hr_a0, hr_g0, hv_a0, hv_g0, hmu0, hvel_ne, hode,
    isCATSTerminalBC_of_isFATSTerminalBC hfats, hH⟩

/-- Joint intended-domain terminal consistency in the reference scenario
(`origClRef`, `origCd0Ref`, `origCdRef`, `umaxAttackerRef`, `umaxGuardRef`, $\zeta_g = 2$,
$\phi_{v_a} = \phi_{v_g} = 0.37$, $V_{\mathrm{term}} = 0.4$, $r_{\mathrm{target}} = 0$). -/
theorem exists_reference_cats_terminal_configuration :
    let Cd0_a := scaledCd0 origCd0Ref origClRef umaxAttackerRef
    let Cd_a := scaledCd origCdRef origClRef umaxAttackerRef
    let Cd0_g := scaledCd0 origCd0Ref origClRef umaxGuardRef
    let Cd_g := scaledCd origCdRef origClRef umaxGuardRef
    ∃ (x_f : FBDPState) (lam_f : FBDPCostate),
      0 < ‖x_f.vAttacker‖ ∧ 0 < ‖x_f.vGuard‖ ∧
        IsCATSTerminalBC 0 (2 / 5) (37 / 100) x_f lam_f ∧
        IsFATSTerminalBC 0 (37 / 100) (37 / 100) x_f lam_f ∧
        optimalAttackerControl Cd_a x_f lam_f = 0 ∧ optimalGuardControl Cd_g x_f lam_f = 0 ∧
        fbdpHamiltonian 2 Cd0_a Cd_a Cd0_g Cd_g (1 / 100) (1 / 100)
          (optimalAttackerControl Cd_a x_f lam_f)
          (optimalGuardControl Cd_g x_f lam_f) x_f lam_f = 0 := by
  intro Cd0_a Cd_a Cd0_g Cd_g
  rcases scaled_drag_ref_pos with ⟨_, hCd_a, _, hCd_g, _, _⟩
  let v_a : EuclideanSpace ℝ (Fin 2) := vec2 (-2 / 5) 0
  let v_g : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 5) 0
  have hv_a_norm : ‖v_a‖ = 2 / 5 := by
    have hsq : ‖v_a‖ ^ 2 = (2 / 5 : ℝ) ^ 2 := by rw [norm_sq_vec2]; norm_num
    nlinarith [norm_nonneg v_a]
  have hv_g_norm : ‖v_g‖ = 1 / 5 := by
    have hsq : ‖v_g‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [norm_sq_vec2]; norm_num
    nlinarith [norm_nonneg v_g]
  let lam_va : EuclideanSpace ℝ (Fin 2) := ((37 / 100) / ‖v_a‖) • v_a
  let lam_vg : EuclideanSpace ℝ (Fin 2) := -((37 / 100) / ‖v_g‖) • v_g
  let drag_sum : ℝ :=
    inner ℝ lam_va (scaledAccel 1 Cd0_a Cd_a 0 v_a) +
      inner ℝ lam_vg (scaledAccel 2 Cd0_g Cd_g 0 v_g)
  let x_f : FBDPState :=
    { rAttacker := 0, rGuard := vec2 (-1) 0, vAttacker := v_a, vGuard := v_g, mu := 1 / 50 }
  let lam_f : FBDPCostate :=
    { lambdaRAttacker := vec2 ((5 / 2) * drag_sum) 0
      lambdaRGuard := 0, lambdaVAttacker := lam_va, lambdaVGuard := lam_vg, lambdaMu := 1 }
  have hfats : IsFATSTerminalBC 0 (37 / 100) (37 / 100) x_f lam_f := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hcats : IsCATSTerminalBC 0 (2 / 5) (37 / 100) x_f lam_f := by
    simpa [x_f, hv_a_norm] using isCATSTerminalBC_of_isFATSTerminalBC hfats
  have hua0 : optimalAttackerControl Cd_a x_f lam_f = 0 := by
    rw [optimalAttackerControl_def]
    exact optimalScaledControl_attacker_eq_zero_of_collinear hCd_a.le
      (div_nonneg (by norm_num) (norm_nonneg v_a)) v_a
  have hug0 : optimalGuardControl Cd_g x_f lam_f = 0 := by
    rw [optimalGuardControl_def]
    exact optimalScaledControl_guard_eq_zero_of_transversality hCd_g.le (by norm_num) v_g
  have hsep_ge : 1 ≤ smoothedSep (1 / 100) x_f.rAttacker x_f.rGuard := by
    have hnorm1 : ‖x_f.rAttacker - x_f.rGuard‖ = 1 := by simp [x_f, norm_vec2]
    exact hnorm1 ▸ norm_sub_le_smoothedSep (1 / 100) x_f.rAttacker x_f.rGuard
  have hfly0 : flybyRHS (1 / 100) (1 / 100) x_f.mu
      (smoothedSep (1 / 100) x_f.rAttacker x_f.rGuard) = 0 :=
    flybyRHS_of_sub_le_neg (by norm_num) (by change (1 / 50 : ℝ) - _ ≤ _; linarith) (1 / 100)
  have hH0 : fbdpHamiltonian 2 Cd0_a Cd_a Cd0_g Cd_g (1 / 100) (1 / 100)
      (optimalAttackerControl Cd_a x_f lam_f)
      (optimalGuardControl Cd_g x_f lam_f) x_f lam_f = 0 := by
    rw [hua0, hug0, fbdpHamiltonian_def, hfly0]
    have hinner_ra : inner ℝ lam_f.lambdaRAttacker x_f.vAttacker = -drag_sum := by
      simp only [lam_f, x_f, v_a, inner_vec2]; ring
    simp only [lam_f, x_f, inner_zero_left]; linarith
  exact ⟨x_f, lam_f, by linarith [hv_a_norm], by linarith [hv_g_norm],
    hcats, hfats, hua0, hug0, hH0⟩

end Papers.arxiv_2606_13012.Dynamics

end
