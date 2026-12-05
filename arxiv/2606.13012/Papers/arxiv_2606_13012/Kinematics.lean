module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navot Israeli, Vitaly Shaferman, Oded
   Golan, "Flyby Distance Pursuit for Guarding a Target with an Inferior Guard",
   arXiv:2606.13012, https://arxiv.org/abs/2606.13012v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Navot Israeli, Vitaly Shaferman, and Oded Golan,
"Flyby Distance Pursuit for Guarding a Target with an Inferior Guard", arXiv:2606.13012 (v1),
https://arxiv.org/abs/2606.13012v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_13012/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Planar Aerodynamic Kinematics, Nondimensionalization, and Constant-Control Integration

Formalizes the two-player planar point-mass thrust-free aerodynamic equations of motion, their
nondimensionalization by the Attacker's minimal turn radius and turn time scale, the analytical
integration of speed, arc length, flight time, velocity, and circular-arc / straight-line position
under constant angle-of-attack control, and the reference scenario aerodynamic parameters for Flyby
Distance Pursuit (`arXiv:2606.13012v1`).

## Main declarations

- **Planar vectors & perpendicular operator**:
  - `Dynamics.vec2`: two-dimensional Euclidean vector constructor on `EuclideanSpace ℝ (Fin 2)` with
    coordinate, norm, inner-product, and time-derivative APIs.
  - `Dynamics.perp2D`: continuous linear $90^\circ$ counterclockwise rotation
    $z \mapsto [-z_y, z_x]^T$, with isometry, skew-symmetry, involution, orthonormal decomposition
    (`Dynamics.eq_proj_add_perp2D_proj`), and Parseval identity
    (`Dynamics.sq_inner_add_sq_inner_perp2D`).
- **Two-player pursuit indexing**:
  - `Dynamics.PursuitPlayer`, `Dynamics.PursuitPlayer.opponent`: Attacker/Guard player type and
    opponent involution $\bar{i} = \{a, g\} \setminus \{i\}$.
- **Aerodynamic equations of motion & nondimensionalization**:
  - `Dynamics.unscaledAccel`, `Dynamics.minTurnRadius`, `Dynamics.turnTimeScale`: unscaled planar
    aerodynamic acceleration and characteristic length/time scales.
  - `Dynamics.scaledCd0`, `Dynamics.scaledCd`, `Dynamics.scaledControl`,
    `Dynamics.turnRadiusRatio`, `Dynamics.totalDragCoeff`, `Dynamics.scaledAccel`: scaled
    aerodynamic parameters and velocity vector field, control bound transfer
    (`Dynamics.abs_scaledControl_le_one_iff`), and exact chain-rule nondimensionalization theorem
    (`Dynamics.hasDerivAt_nondimensionalized_eom`).
- **Speed decay & constant-control analytical integration**:
  - `Dynamics.hasDerivAt_norm_of_scaledAccel`: instantaneous speed-decay law
    $\frac{d}{dt}\|v(t)\| = -\zeta \|v(t)\|^2 (Cd_0 + Cd_{\alpha^2} u(t)^2)$ along any nonzero
    scaled trajectory.
  - `Dynamics.constControlSpeed`, `Dynamics.constControlArcLength`,
    `Dynamics.constControlFlightTime`: closed-form speed, traveled arc length, and flight time under
    constant control, ODE uniqueness (`Dynamics.eq_constControlSpeed_of_hasDerivAt`), mutual
    inverses (`Dynamics.constControlFlightTime_constControlArcLength`,
    `Dynamics.constControlArcLength_constControlFlightTime`), and exact 2D velocity and circular-arc
    position integration (`Dynamics.hasDerivAt_constControl_vel`,
    `Dynamics.hasDerivAt_constControl_turnPos`, `Dynamics.dist_constControl_turnCenter`).
- **Reference scenario parameters**:
  - `Dynamics.origClRef`, `Dynamics.origCd0Ref`, `Dynamics.origCdRef`,
    `Dynamics.umaxAttackerRef`, `Dynamics.umaxGuardRef`, `Dynamics.umaxGuardTypeCRef`: aerodynamic
    constants and angle-of-attack limits, turn-radius ratio `2`
    (`Dynamics.turnRadiusRatio_ref`), and $5 \times 10^{-4}$ three-decimal rounding bounds.

## Source correspondence

- `sec:FlybyDistancePursuit` (`eq:player_states`, `eq:eom`, `eq:initial_condition`,
  `eq:scaled_eom`, `eq:scaled_par`, lines 163–213): `Dynamics.vec2`, `Dynamics.perp2D`,
  `Dynamics.PursuitPlayer`, `Dynamics.unscaledAccel`, `Dynamics.minTurnRadius`,
  `Dynamics.turnTimeScale`, `Dynamics.scaledCd0`, `Dynamics.scaledCd`, `Dynamics.scaledControl`,
  `Dynamics.turnRadiusRatio`, `Dynamics.scaledAccel`, `Dynamics.hasDerivAt_nondimensionalized_eom`.
- `sec:Scenario` & `sec:TypeCSolutions` (lines 448–453, 549): `Dynamics.origClRef`,
  `Dynamics.origCd0Ref`, `Dynamics.origCdRef`, `Dynamics.umaxAttackerRef`, `Dynamics.umaxGuardRef`,
  `Dynamics.umaxGuardTypeCRef`, `Dynamics.turnRadiusRatio_ref`,
  `Dynamics.abs_scaledCd0_attacker_ref_sub_lt`, `Dynamics.abs_scaledCd_attacker_ref_sub_lt`,
  `Dynamics.abs_scaledCd0_guard_ref_sub_lt`, `Dynamics.abs_scaledCd_guard_ref_sub_lt`,
  `Dynamics.abs_scaledCd0_guard_typeC_ref_sub_lt`, `Dynamics.abs_scaledCd_guard_typeC_ref_sub_lt`.
- `sec:AppendixBZB` (`eq:bzb_traveled_distance`, `eq:bzb_flight_time`, lines 659–680):
  `Dynamics.totalDragCoeff`, `Dynamics.hasDerivAt_norm_of_scaledAccel`,
  `Dynamics.constControlSpeed`, `Dynamics.eq_constControlSpeed_of_hasDerivAt`,
  `Dynamics.constControlArcLength`, `Dynamics.constControlFlightTime`,
  `Dynamics.constControlFlightTime_constControlArcLength`,
  `Dynamics.constControlArcLength_constControlFlightTime`,
  `Dynamics.hasDerivAt_constControl_vel`, `Dynamics.hasDerivAt_constControl_turnPos`,
  `Dynamics.dist_constControl_turnCenter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13012.Dynamics

/-! ### 1. Planar Euclidean Vectors and the Perpendicular Operator -/

/-- Constructs the planar vector $[x, y]^T$ in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Explicit unfolding of `vec2` in terms of `WithLp.toLp 2 ![x, y]`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by
  rfl

@[simp, grind =]
theorem vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := by
  rfl

@[simp, grind =]
theorem vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := by
  rfl

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` equals `vec2` of its two coordinates. -/
theorem eq_vec2_ofLp (z : EuclideanSpace ℝ (Fin 2)) : z = vec2 (z.ofLp 0) (z.ofLp 1) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vec2_zero_zero : vec2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem smul_vec2 (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vec2_eq_iff (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z ↦ z.ofLp 0) h,
      by simpa using congrArg (fun z ↦ z.ofLp 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp, grind =]
theorem vec2_eq_zero_iff (x y : ℝ) : vec2 x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← vec2_zero_zero, vec2_eq_iff]

@[simp, grind =]
theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Euclidean norm of `vec2 x y` in terms of `Real.sqrt`. -/
theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 x y)), norm_sq_vec2]

@[simp, grind =]
theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Time derivative of a planar curve `s ↦ vec2 (fx s) (fy s)` from coordinate derivatives. -/
theorem hasDerivAt_vec2 {fx fy : ℝ → ℝ} {fx' fy' t : ℝ}
    (hx : HasDerivAt fx fx' t) (hy : HasDerivAt fy fy' t) :
    HasDerivAt (fun s ↦ vec2 (fx s) (fy s)) (vec2 fx' fy') t := by
  have hfun : (fun s ↦ vec2 (fx s) (fy s)) = fun s ↦ fx s • vec2 1 0 + fy s • vec2 0 1 := by
    ext s i
    fin_cases i <;> simp
  have hval : vec2 fx' fy' = fx' • vec2 1 0 + fy' • vec2 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [hfun, hval]
  exact (hx.smul_const (vec2 1 0)).add (hy.smul_const (vec2 0 1))

/-- The continuous linear perpendicular operator $z_\perp = [-z_y, z_x]^T$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perp2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-EuclideanSpace.proj (1 : Fin 2)).smulRight (vec2 1 0) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (vec2 0 1)

/-- Explicit coordinate formula `perp2D z = vec2 (-z.ofLp 1) (z.ofLp 0)`. -/
theorem perp2D_def (z : EuclideanSpace ℝ (Fin 2)) :
    perp2D z = vec2 (-z.ofLp 1) (z.ofLp 0) := by
  ext i
  fin_cases i <;> simp [perp2D]

@[simp, grind =]
theorem perp2D_vec2 (x y : ℝ) : perp2D (vec2 x y) = vec2 (-y) x := by
  rw [perp2D_def, vec2_ofLp_zero, vec2_ofLp_one]

@[simp, grind =]
theorem perp2D_ofLp_zero (z : EuclideanSpace ℝ (Fin 2)) : (perp2D z).ofLp 0 = -z.ofLp 1 := by
  rw [perp2D_def, vec2_ofLp_zero]

@[simp, grind =]
theorem perp2D_ofLp_one (z : EuclideanSpace ℝ (Fin 2)) : (perp2D z).ofLp 1 = z.ofLp 0 := by
  rw [perp2D_def, vec2_ofLp_one]

@[simp, grind =]
theorem norm_perp2D (z : EuclideanSpace ℝ (Fin 2)) : ‖perp2D z‖ = ‖z‖ := by
  rw [eq_vec2_ofLp z, perp2D_vec2, norm_vec2, norm_vec2]
  ring_nf

@[simp, grind =]
theorem inner_perp2D_self (z : EuclideanSpace ℝ (Fin 2)) : inner ℝ (perp2D z) z = 0 := by
  rw [eq_vec2_ofLp z, perp2D_vec2, inner_vec2]
  ring

@[simp, grind =]
theorem inner_self_perp2D (z : EuclideanSpace ℝ (Fin 2)) : inner ℝ z (perp2D z) = 0 := by
  rw [real_inner_comm, inner_perp2D_self]

@[simp, grind =]
theorem perp2D_perp2D (z : EuclideanSpace ℝ (Fin 2)) : perp2D (perp2D z) = -z := by
  rw [eq_vec2_ofLp z, perp2D_vec2, perp2D_vec2, ← vec2_neg]

/-- Skew-symmetry of `perp2D` with respect to the Euclidean inner product. -/
@[grind =]
theorem inner_perp2D_left (w z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (perp2D w) z = -inner ℝ w (perp2D z) := by
  rw [eq_vec2_ofLp w, eq_vec2_ofLp z, perp2D_vec2, perp2D_vec2, inner_vec2, inner_vec2]
  ring

@[simp, grind =]
theorem inner_perp2D_perp2D (w z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (perp2D w) (perp2D z) = inner ℝ w z := by
  rw [inner_perp2D_left, perp2D_perp2D, inner_neg_right, neg_neg]

@[simp, grind =]
theorem perp2D_eq_zero_iff (z : EuclideanSpace ℝ (Fin 2)) : perp2D z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_perp2D, norm_eq_zero]

/-- Time derivative of `s ↦ perp2D (f s)` along any differentiable planar curve `f`. -/
theorem hasDerivAt_perp2D {f : ℝ → EuclideanSpace ℝ (Fin 2)} {f' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ perp2D (f s)) (perp2D f') t :=
  perp2D.hasFDerivAt.comp_hasDerivAt t hf

/-- Orthogonal decomposition of any planar vector `w` along a nonzero vector `v` and `perp2D v`. -/
theorem eq_proj_add_perp2D_proj {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (inner ℝ w v / ‖v‖ ^ 2) • v + (inner ℝ w (perp2D v) / ‖v‖ ^ 2) • perp2D v := by
  have hnsq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [eq_vec2_ofLp v] at hv hnsq ⊢
  rw [eq_vec2_ofLp w]
  simp only [perp2D_vec2, inner_vec2, norm_sq_vec2, smul_vec2, vec2_add, vec2_eq_iff] at hnsq ⊢
  constructor <;> · field_simp [hnsq]; ring

/-- Planar Parseval / Lagrange identity for any vector `w` relative to `v` and `perp2D v`. -/
theorem sq_inner_add_sq_inner_perp2D (w v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ w v ^ 2 + inner ℝ w (perp2D v) ^ 2 = ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [eq_vec2_ofLp w, eq_vec2_ofLp v]
  simp only [perp2D_vec2, inner_vec2, norm_sq_vec2]
  ring

/-! ### 2. Two-Player Pursuit Indexing -/

/-- Player index $i \in \{a, g\}$ in Flyby Distance Pursuit: `attacker` or `guard`. -/
inductive PursuitPlayer : Type
  | attacker
  | guard
  deriving DecidableEq, Repr

/-- Finite type instance on `PursuitPlayer` enumerating `attacker` and `guard`. -/
instance instFintypePursuitPlayer : Fintype PursuitPlayer where
  elems := {.attacker, .guard}
  complete i := by cases i <;> simp

@[simp, grind =]
theorem PursuitPlayer.card : Fintype.card PursuitPlayer = 2 := by
  rfl

/-- Opponent $\bar{i} = \{a, g\} \setminus \{i\}$ of player `i`. -/
def PursuitPlayer.opponent : PursuitPlayer → PursuitPlayer
  | .attacker => .guard
  | .guard => .attacker

/-- Explicit pattern-match unfolding of `PursuitPlayer.opponent`. -/
theorem PursuitPlayer.opponent_def (i : PursuitPlayer) :
    i.opponent = match i with | .attacker => .guard | .guard => .attacker := by
  rfl

@[simp, grind =]
theorem PursuitPlayer.opponent_attacker : PursuitPlayer.attacker.opponent = .guard := by
  rfl

@[simp, grind =]
theorem PursuitPlayer.opponent_guard : PursuitPlayer.guard.opponent = .attacker := by
  rfl

@[simp, grind =]
theorem PursuitPlayer.opponent_opponent (i : PursuitPlayer) : i.opponent.opponent = i := by
  cases i <;> rfl

@[simp]
theorem PursuitPlayer.opponent_ne_self (i : PursuitPlayer) : i.opponent ≠ i := by
  cases i <;> decide

@[simp]
theorem PursuitPlayer.self_ne_opponent (i : PursuitPlayer) : i ≠ i.opponent := by
  cases i <;> decide

/-- `PursuitPlayer.opponent` is an involution on `PursuitPlayer`. -/
theorem PursuitPlayer.opponent_involutive : Function.Involutive PursuitPlayer.opponent :=
  PursuitPlayer.opponent_opponent

/-! ### 3. Unscaled Aerodynamic Equations of Motion and Nondimensionalization -/

/-- Unscaled planar aerodynamic acceleration
$\frac{\tilde{S} \tilde{\rho} \|\tilde{v}\|}{2 \tilde{m}}
[\tilde{C}l_\alpha \tilde{u} \tilde{v}_\perp -
(\tilde{C}d_0 + \tilde{C}d_{\alpha^2} \tilde{u}^2) \tilde{v}]$ of a thrust-free point mass. -/
noncomputable def unscaledAccel (S ρ m Cl Cd0 Cd u : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((S * ρ * ‖v‖) / (2 * m)) • ((Cl * u) • perp2D v - (Cd0 + Cd * u ^ 2) • v)

/-- Explicit formula for `unscaledAccel`. -/
theorem unscaledAccel_def (S ρ m Cl Cd0 Cd u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    unscaledAccel S ρ m Cl Cd0 Cd u v =
      ((S * ρ * ‖v‖) / (2 * m)) • ((Cl * u) • perp2D v - (Cd0 + Cd * u ^ 2) • v) := by
  rfl

@[simp, grind =]
theorem unscaledAccel_zero_right (S ρ m Cl Cd0 Cd u : ℝ) :
    unscaledAccel S ρ m Cl Cd0 Cd u 0 = 0 := by
  simp [unscaledAccel]

/-- Minimal turn radius (radius of maximal turn)
$\tilde{R}_i = \frac{2 \tilde{m}_i}{\tilde{S}_i \tilde{\rho} \tilde{C}l_{\alpha_i} \tilde{U}_i}$. -/
noncomputable def minTurnRadius (m S ρ Cl U : ℝ) : ℝ :=
  (2 * m) / (S * ρ * Cl * U)

/-- Explicit formula for `minTurnRadius`. -/
theorem minTurnRadius_def (m S ρ Cl U : ℝ) :
    minTurnRadius m S ρ Cl U = (2 * m) / (S * ρ * Cl * U) := by
  rfl

/-- Positivity of `minTurnRadius` under positive physical parameters. -/
theorem minTurnRadius_pos {m S ρ Cl U : ℝ}
    (hm : 0 < m) (hS : 0 < S) (hρ : 0 < ρ) (hCl : 0 < Cl) (hU : 0 < U) :
    0 < minTurnRadius m S ρ Cl U := by
  rw [minTurnRadius_def]
  positivity

/-- Characteristic turn time scale $\tilde{T}_a = \tilde{R}_a / \tilde{V}_{0a}$. -/
noncomputable def turnTimeScale (R_a V0_a : ℝ) : ℝ :=
  R_a / V0_a

/-- Explicit formula for `turnTimeScale`. -/
theorem turnTimeScale_def (R_a V0_a : ℝ) : turnTimeScale R_a V0_a = R_a / V0_a := by
  rfl

/-- Positivity of `turnTimeScale` for positive turn radius and initial speed. -/
theorem turnTimeScale_pos {R_a V0_a : ℝ} (hRa : 0 < R_a) (hV0 : 0 < V0_a) :
    0 < turnTimeScale R_a V0_a := by
  rw [turnTimeScale_def]
  exact div_pos hRa hV0

/-- Nondimensional parasitic drag parameter
$Cd_{0_i} = \frac{\tilde{C}d_{0_i}}{\tilde{C}l_{\alpha_i} \tilde{U}_i}$. -/
noncomputable def scaledCd0 (origCd0 origCl U : ℝ) : ℝ :=
  origCd0 / (origCl * U)

/-- Explicit formula for `scaledCd0`. -/
theorem scaledCd0_def (origCd0 origCl U : ℝ) :
    scaledCd0 origCd0 origCl U = origCd0 / (origCl * U) := by
  rfl

/-- Positivity of `scaledCd0` when unscaled parasitic drag, lift slope, and max AoA are positive. -/
theorem scaledCd0_pos {origCd0 origCl U : ℝ}
    (hCd0 : 0 < origCd0) (hCl : 0 < origCl) (hU : 0 < U) :
    0 < scaledCd0 origCd0 origCl U := by
  rw [scaledCd0_def]
  positivity

/-- Nondimensional induced drag parameter
$Cd_{\alpha^2_i} = \frac{\tilde{C}d_{\alpha^2_i} \tilde{U}_i}{\tilde{C}l_{\alpha_i}}$. -/
noncomputable def scaledCd (origCd origCl U : ℝ) : ℝ :=
  (origCd * U) / origCl

/-- Explicit formula for `scaledCd`. -/
theorem scaledCd_def (origCd origCl U : ℝ) :
    scaledCd origCd origCl U = (origCd * U) / origCl := by
  rfl

/-- Positivity of `scaledCd` when unscaled induced drag, lift slope, and max AoA are positive. -/
theorem scaledCd_pos {origCd origCl U : ℝ}
    (hCd : 0 < origCd) (hCl : 0 < origCl) (hU : 0 < U) :
    0 < scaledCd origCd origCl U := by
  rw [scaledCd_def]
  positivity

/-- Nondimensional angle-of-attack control $u_i = \tilde{u}_i / \tilde{U}_i$. -/
noncomputable def scaledControl (origU U : ℝ) : ℝ :=
  origU / U

/-- Explicit formula for `scaledControl`. -/
theorem scaledControl_def (origU U : ℝ) : scaledControl origU U = origU / U := by
  rfl

@[simp, grind =]
theorem scaledControl_zero_left (U : ℝ) : scaledControl 0 U = 0 := by
  rw [scaledControl_def, zero_div]

@[simp, grind =]
theorem scaledControl_self {U : ℝ} (hU : U ≠ 0) : scaledControl U U = 1 := by
  rw [scaledControl_def, div_self hU]

@[simp, grind =]
theorem scaledControl_neg_left (origU U : ℝ) :
    scaledControl (-origU) U = -scaledControl origU U := by
  rw [scaledControl_def, scaledControl_def, neg_div]

/-- Control bound equivalence: for $\tilde{U} > 0$, the scaled control satisfies $|u| \le 1$ if and
only if the unscaled angle-of-attack control satisfies $|\tilde{u}| \le \tilde{U}$. -/
theorem abs_scaledControl_le_one_iff {origU U : ℝ} (hU : 0 < U) :
    |scaledControl origU U| ≤ 1 ↔ |origU| ≤ U := by
  rw [scaledControl_def, abs_div, abs_of_pos hU, div_le_iff₀ hU, one_mul]

/-- Turn-radius ratio $\zeta_i = \tilde{R}_a / \tilde{R}_i$ measuring maneuverability relative to
the Attacker. -/
noncomputable def turnRadiusRatio (R_a R_g : ℝ) : ℝ :=
  R_a / R_g

/-- Explicit formula for `turnRadiusRatio`. -/
theorem turnRadiusRatio_def (R_a R_g : ℝ) : turnRadiusRatio R_a R_g = R_a / R_g := by
  rfl

@[simp, grind =]
theorem turnRadiusRatio_self {R_a : ℝ} (hRa : R_a ≠ 0) : turnRadiusRatio R_a R_a = 1 := by
  rw [turnRadiusRatio_def, div_self hRa]

/-- Positivity of `turnRadiusRatio` when both turn radii are positive. -/
theorem turnRadiusRatio_pos {R_a R_g : ℝ} (hRa : 0 < R_a) (hRg : 0 < R_g) :
    0 < turnRadiusRatio R_a R_g := by
  rw [turnRadiusRatio_def]
  exact div_pos hRa hRg

/-- Total scaled drag coefficient $C_{d_{\mathrm{total}}}(u) = Cd_0 + Cd_{\alpha^2} u^2$. -/
def totalDragCoeff (Cd0 Cd u : ℝ) : ℝ :=
  Cd0 + Cd * u ^ 2

/-- Explicit formula for `totalDragCoeff`. -/
theorem totalDragCoeff_def (Cd0 Cd u : ℝ) : totalDragCoeff Cd0 Cd u = Cd0 + Cd * u ^ 2 := by
  rfl

@[simp, grind =]
theorem totalDragCoeff_zero (Cd0 Cd : ℝ) : totalDragCoeff Cd0 Cd 0 = Cd0 := by
  simp [totalDragCoeff]

@[simp, grind =]
theorem totalDragCoeff_neg (Cd0 Cd u : ℝ) :
    totalDragCoeff Cd0 Cd (-u) = totalDragCoeff Cd0 Cd u := by
  simp [totalDragCoeff]

/-- Positivity of `totalDragCoeff` when $Cd_0 > 0$ and $Cd_{\alpha^2} \ge 0$. -/
theorem totalDragCoeff_pos {Cd0 Cd : ℝ} (hCd0 : 0 < Cd0) (hCd : 0 ≤ Cd) (u : ℝ) :
    0 < totalDragCoeff Cd0 Cd u := by
  rw [totalDragCoeff_def]
  have hsq : 0 ≤ Cd * u ^ 2 := mul_nonneg hCd (sq_nonneg u)
  linarith

/-- Nonnegativity of `totalDragCoeff` when $Cd_0 \ge 0$ and $Cd_{\alpha^2} \ge 0$. -/
theorem totalDragCoeff_nonneg {Cd0 Cd : ℝ} (hCd0 : 0 ≤ Cd0) (hCd : 0 ≤ Cd) (u : ℝ) :
    0 ≤ totalDragCoeff Cd0 Cd u := by
  rw [totalDragCoeff_def]
  positivity

/-- Scaled planar aerodynamic acceleration
$\dot{v}_i = \zeta_i \|v_i\| [u_i v_{i\perp} - (Cd_{0_i} + Cd_{\alpha^2_i} u_i^2) v_i]$. -/
noncomputable def scaledAccel (ζ Cd0 Cd u : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (ζ * ‖v‖) • (u • perp2D v - totalDragCoeff Cd0 Cd u • v)

/-- Explicit formula for `scaledAccel`. -/
theorem scaledAccel_def (ζ Cd0 Cd u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    scaledAccel ζ Cd0 Cd u v =
      (ζ * ‖v‖) • (u • perp2D v - totalDragCoeff Cd0 Cd u • v) := by
  rfl

@[simp, grind =]
theorem scaledAccel_zero_right (ζ Cd0 Cd u : ℝ) : scaledAccel ζ Cd0 Cd u 0 = 0 := by
  simp [scaledAccel]

@[simp, grind =]
theorem inner_scaledAccel_right (w v : EuclideanSpace ℝ (Fin 2)) (ζ Cd0 Cd u : ℝ) :
    inner ℝ w (scaledAccel ζ Cd0 Cd u v) =
      ζ * ‖v‖ * (u * inner ℝ w (perp2D v) - totalDragCoeff Cd0 Cd u * inner ℝ w v) := by
  rw [scaledAccel_def, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]

@[simp, grind =]
theorem inner_scaledAccel_left (v w : EuclideanSpace ℝ (Fin 2)) (ζ Cd0 Cd u : ℝ) :
    inner ℝ (scaledAccel ζ Cd0 Cd u v) w =
      ζ * ‖v‖ * (u * inner ℝ (perp2D v) w - totalDragCoeff Cd0 Cd u * inner ℝ v w) := by
  rw [real_inner_comm, inner_scaledAccel_right, real_inner_comm w (perp2D v), real_inner_comm w v]

/-- Inner product of a velocity vector `v` with its own `scaledAccel`, isolating pure drag
dissipation $-\zeta \|v\|^3 C_{d_{\mathrm{total}}}(u)$. -/
theorem inner_self_scaledAccel (v : EuclideanSpace ℝ (Fin 2)) (ζ Cd0 Cd u : ℝ) :
    inner ℝ v (scaledAccel ζ Cd0 Cd u v) = -ζ * ‖v‖ ^ 3 * totalDragCoeff Cd0 Cd u := by
  rw [inner_scaledAccel_right, inner_self_perp2D, real_inner_self_eq_norm_sq]
  ring

/-- Algebraic nondimensionalization identity relating `unscaledAccel` evaluated at an unscaled
velocity $\tilde{v}$ to `scaledAccel` evaluated at $v = (1 / \tilde{V}_{0a}) \tilde{v}$. -/
theorem scaled_smul_unscaledAccel {S_i ρ m_i Cl_i origCd0_i origCd_i origU U_i R_a V0_a : ℝ}
    (v_tilde : EuclideanSpace ℝ (Fin 2))
    (hS : 0 < S_i) (hρ : 0 < ρ) (hm : 0 < m_i) (hCl : 0 < Cl_i) (hU : 0 < U_i)
    (hV0 : 0 < V0_a) :
    (turnTimeScale R_a V0_a / V0_a) •
        unscaledAccel S_i ρ m_i Cl_i origCd0_i origCd_i origU v_tilde =
      scaledAccel
        (turnRadiusRatio R_a (minTurnRadius m_i S_i ρ Cl_i U_i))
        (scaledCd0 origCd0_i Cl_i U_i)
        (scaledCd origCd_i Cl_i U_i)
        (scaledControl origU U_i)
        ((1 / V0_a) • v_tilde) := by
  have hS0 : S_i ≠ 0 := hS.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hm0 : m_i ≠ 0 := hm.ne'
  have hCl0 : Cl_i ≠ 0 := hCl.ne'
  have hU0 : U_i ≠ 0 := hU.ne'
  have hV00 : V0_a ≠ 0 := hV0.ne'
  have hnorm : ‖(1 / V0_a) • v_tilde‖ = (1 / V0_a) * ‖v_tilde‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hV0)]
  rw [unscaledAccel_def, scaledAccel_def, hnorm, map_smul]
  simp only [smul_sub, smul_smul]
  congr 1
  · congr 1
    simp only [turnTimeScale_def, turnRadiusRatio_def, minTurnRadius_def, scaledControl_def]
    field_simp [hS0, hρ0, hm0, hCl0, hU0, hV00]
  · congr 1
    simp only [turnTimeScale_def, turnRadiusRatio_def, minTurnRadius_def, totalDragCoeff_def,
      scaledCd0_def, scaledCd_def, scaledControl_def]
    field_simp [hS0, hρ0, hm0, hCl0, hU0, hV00]

/-- Nondimensionalization theorem: rescaling position by $1 / \tilde{R}_a$, velocity by
$1 / \tilde{V}_{0a}$, and time by $\tilde{T}_a = \tilde{R}_a / \tilde{V}_{0a}$ transforms any
solution $(\tilde{r}, \tilde{v})$ of the unscaled aerodynamic equations of motion into a solution
$(r, v)$ of the scaled equations of motion. -/
theorem hasDerivAt_nondimensionalized_eom
    {r_tilde v_tilde : ℝ → EuclideanSpace ℝ (Fin 2)} {u_tilde : ℝ → ℝ}
    {S_i ρ m_i Cl_i origCd0_i origCd_i U_i R_a V0_a t : ℝ}
    (hS : 0 < S_i) (hρ : 0 < ρ) (hm : 0 < m_i) (hCl : 0 < Cl_i) (hU : 0 < U_i)
    (hRa : 0 < R_a) (hV0 : 0 < V0_a)
    (hr : HasDerivAt r_tilde (v_tilde (turnTimeScale R_a V0_a * t)) (turnTimeScale R_a V0_a * t))
    (hv : HasDerivAt v_tilde
      (unscaledAccel S_i ρ m_i Cl_i origCd0_i origCd_i
        (u_tilde (turnTimeScale R_a V0_a * t)) (v_tilde (turnTimeScale R_a V0_a * t)))
      (turnTimeScale R_a V0_a * t)) :
    let T_a := turnTimeScale R_a V0_a
    let R_i := minTurnRadius m_i S_i ρ Cl_i U_i
    let r := fun s ↦ (1 / R_a) • r_tilde (T_a * s)
    let v := fun s ↦ (1 / V0_a) • v_tilde (T_a * s)
    HasDerivAt r (v t) t ∧
      HasDerivAt v
        (scaledAccel (turnRadiusRatio R_a R_i) (scaledCd0 origCd0_i Cl_i U_i)
          (scaledCd origCd_i Cl_i U_i) (scaledControl (u_tilde (T_a * t)) U_i) (v t)) t := by
  intro T_a R_i r v
  have htime : HasDerivAt (fun s ↦ T_a * s) T_a t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul T_a
  constructor
  · have hr_comp : HasDerivAt r ((1 / R_a) • (T_a • v_tilde (T_a * t))) t := by
      have h1 : HasDerivAt (fun s ↦ r_tilde (T_a * s)) (T_a • v_tilde (T_a * t)) t := by
        simpa [Function.comp_def] using HasDerivAt.scomp t hr htime
      exact h1.const_smul (1 / R_a)
    have hcoeff : (1 / R_a) * T_a = 1 / V0_a := by
      simp only [T_a, turnTimeScale_def]
      field_simp [hRa.ne']
    rw [smul_smul, hcoeff] at hr_comp
    exact hr_comp
  · have hv_comp :
        HasDerivAt v
          ((1 / V0_a) • (T_a • unscaledAccel S_i ρ m_i Cl_i origCd0_i origCd_i
            (u_tilde (T_a * t)) (v_tilde (T_a * t)))) t := by
      have h1 :
          HasDerivAt (fun s ↦ v_tilde (T_a * s))
            (T_a • unscaledAccel S_i ρ m_i Cl_i origCd0_i origCd_i
              (u_tilde (T_a * t)) (v_tilde (T_a * t))) t := by
        simpa [Function.comp_def] using HasDerivAt.scomp t hv htime
      exact h1.const_smul (1 / V0_a)
    have hmul : (1 / V0_a) * T_a = T_a / V0_a := one_div_mul_eq_div V0_a T_a
    rw [smul_smul, hmul, scaled_smul_unscaledAccel (v_tilde (T_a * t)) hS hρ hm hCl hU hV0]
      at hv_comp
    exact hv_comp

/-! ### 4. Speed Decay and Constant-Control Analytical Integration -/

private lemma hasDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {v' : E} {t : ℝ} (hv : HasDerivAt v v' t) (hvt : v t ≠ 0) :
    HasDerivAt (fun s ↦ ‖v s‖) (inner ℝ (v t) v' / ‖v t‖) t := by
  have hnsq_ne : ‖v t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvt)
  have hsq : HasDerivAt (fun s ↦ √(‖v s‖ ^ 2)) ((2 * inner ℝ (v t) v') / (2 * √(‖v t‖ ^ 2))) t :=
    hv.norm_sq.sqrt hnsq_ne
  have hfun : (fun s ↦ √(‖v s‖ ^ 2)) = fun s ↦ ‖v s‖ := by
    ext s
    exact Real.sqrt_sq (norm_nonneg (v s))
  rw [hfun, Real.sqrt_sq (norm_nonneg (v t)), mul_div_mul_left _ _ two_ne_zero] at hsq
  exact hsq

/-- Instantaneous speed-decay law along any scaled trajectory: whenever $v(t) \ne 0$ and $v$
satisfies `HasDerivAt v (scaledAccel ζ Cd0 Cd u (v t)) t` (for arbitrary, possibly time-varying
control value `u` at time `t`), the speed $s \mapsto \|v(s)\|$ satisfies
$\frac{d}{dt}\|v(t)\| = -\zeta \|v(t)\|^2 (Cd_0 + Cd_{\alpha^2} u^2)$. -/
theorem hasDerivAt_norm_of_scaledAccel {v : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ Cd0 Cd u t : ℝ}
    (hv : HasDerivAt v (scaledAccel ζ Cd0 Cd u (v t)) t) (hvt : v t ≠ 0) :
    HasDerivAt (fun s ↦ ‖v s‖) (-ζ * ‖v t‖ ^ 2 * totalDragCoeff Cd0 Cd u) t := by
  have hnorm_ne : ‖v t‖ ≠ 0 := norm_ne_zero_iff.mpr hvt
  have hd := hasDerivAt_norm_of_ne_zero hv hvt
  rw [inner_self_scaledAccel] at hd
  have hval : (-ζ * ‖v t‖ ^ 3 * totalDragCoeff Cd0 Cd u) / ‖v t‖ =
      -ζ * ‖v t‖ ^ 2 * totalDragCoeff Cd0 Cd u := by
    field_simp [hnorm_ne]
  rwa [hval] at hd

/-- Analytical speed $v_i(t) = (\zeta_i C_{d_{\mathrm{total}}} (t - t_0) + v_0^{-1})^{-1}$ during
flight with constant control and initial speed $v_0$ at $t_0$. -/
noncomputable def constControlSpeed (ζ C_d v₀ t₀ t : ℝ) : ℝ :=
  (ζ * C_d * (t - t₀) + v₀⁻¹)⁻¹

/-- Explicit formula for `constControlSpeed`. -/
theorem constControlSpeed_def (ζ C_d v₀ t₀ t : ℝ) :
    constControlSpeed ζ C_d v₀ t₀ t = (ζ * C_d * (t - t₀) + v₀⁻¹)⁻¹ := by
  rfl

@[simp, grind =]
theorem constControlSpeed_self (ζ C_d v₀ t₀ : ℝ) :
    constControlSpeed ζ C_d v₀ t₀ t₀ = v₀ := by
  simp [constControlSpeed]

private lemma constControl_denom_pos {ζ C_d v₀ t₀ t : ℝ}
    (hζ : 0 ≤ ζ) (hCd : 0 ≤ C_d) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    0 < ζ * C_d * (t - t₀) + v₀⁻¹ := by
  have h1 : 0 ≤ ζ * C_d * (t - t₀) :=
    mul_nonneg (mul_nonneg hζ hCd) (sub_nonneg.mpr ht)
  have h2 : 0 < v₀⁻¹ := inv_pos.mpr hv₀
  linarith

/-- Positivity of `constControlSpeed` for $t \ge t_0$ when $v_0 > 0$, $\zeta \ge 0$, and
$C_d \ge 0$. -/
theorem constControlSpeed_pos {ζ C_d v₀ t₀ t : ℝ}
    (hζ : 0 ≤ ζ) (hCd : 0 ≤ C_d) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    0 < constControlSpeed ζ C_d v₀ t₀ t := by
  rw [constControlSpeed_def]
  exact inv_pos.mpr (constControl_denom_pos hζ hCd hv₀ ht)

/-- Time derivative of `constControlSpeed`, solving $\dot{v} = -\zeta v^2 C_d$. -/
theorem hasDerivAt_constControlSpeed {ζ C_d v₀ t₀ t : ℝ}
    (hζ : 0 ≤ ζ) (hCd : 0 ≤ C_d) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    HasDerivAt (constControlSpeed ζ C_d v₀ t₀)
      (-ζ * constControlSpeed ζ C_d v₀ t₀ t ^ 2 * C_d) t := by
  have hden : ζ * C_d * (t - t₀) + v₀⁻¹ ≠ 0 := (constControl_denom_pos hζ hCd hv₀ ht).ne'
  have hlin : HasDerivAt (fun s ↦ ζ * C_d * (s - t₀) + v₀⁻¹) (ζ * C_d) t := by
    have hid : HasDerivAt (fun s ↦ s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have hmul := hid.const_mul (ζ * C_d)
    rw [mul_one] at hmul
    exact hmul.add_const v₀⁻¹
  have hinv : HasDerivAt (fun s ↦ (ζ * C_d * (s - t₀) + v₀⁻¹)⁻¹)
      (-(ζ * C_d) / (ζ * C_d * (t - t₀) + v₀⁻¹) ^ 2) t := hlin.inv hden
  have hval : -(ζ * C_d) / (ζ * C_d * (t - t₀) + v₀⁻¹) ^ 2 =
      -ζ * constControlSpeed ζ C_d v₀ t₀ t ^ 2 * C_d := by
    rw [constControlSpeed_def]
    field_simp [hden]
  rw [hval] at hinv
  exact hinv

private lemma eq_initial_of_hasDerivAt_zero {g : ℝ → ℝ} {t₀ tf : ℝ}
    (hcont : ContinuousOn g (Set.Icc t₀ tf))
    (hderiv : ∀ t ∈ Set.Ioo t₀ tf, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc t₀ tf, g t = g t₀ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hsub_cc : Set.Icc t₀ t ⊆ Set.Icc t₀ tf := Set.Icc_subset_Icc_right ht.2
    have hsub_oo : Set.Ioo t₀ t ⊆ Set.Ioo t₀ tf := Set.Ioo_subset_Ioo_right ht.2
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (hcont.mono hsub_cc) (fun s hs ↦ hderiv s (hsub_oo hs))
    have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : g t - g t₀ = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hsub_ne
    exact sub_eq_zero.mp hdiff

/-- Uniqueness of the constant-control speed ODE: any continuous, strictly positive function
$v : \mathbb{R} \to \mathbb{R}$ on $[t_0, t_f]$ with $v(t_0) = v_0$ and
$\dot{v}(t) = -\zeta v(t)^2 C_d$ on $(t_0, t_f)$ equals `constControlSpeed ζ C_d v₀ t₀` throughout
$[t_0, t_f]$. -/
theorem eq_constControlSpeed_of_hasDerivAt {v : ℝ → ℝ} {ζ C_d v₀ t₀ tf : ℝ}
    (hcont : ContinuousOn v (Set.Icc t₀ tf))
    (hpos : ∀ t ∈ Set.Icc t₀ tf, 0 < v t)
    (hv₀ : v t₀ = v₀)
    (hderiv : ∀ t ∈ Set.Ioo t₀ tf, HasDerivAt v (-ζ * v t ^ 2 * C_d) t) :
    ∀ t ∈ Set.Icc t₀ tf, v t = constControlSpeed ζ C_d v₀ t₀ t := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ (v s)⁻¹ - ζ * C_d * (s - t₀)
  have hg_cont : ContinuousOn g (Set.Icc t₀ tf) := by
    refine (ContinuousOn.inv₀ hcont fun s hs ↦ (hpos s hs).ne').sub ?_
    exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hg_deriv : ∀ s ∈ Set.Ioo t₀ tf, HasDerivAt g 0 s := by
    intro s hs
    have hvs_ne : v s ≠ 0 := (hpos s (Set.Ioo_subset_Icc_self hs)).ne'
    have hinv : HasDerivAt (fun τ ↦ (v τ)⁻¹) (-(-ζ * v s ^ 2 * C_d) / v s ^ 2) s :=
      (hderiv s hs).inv hvs_ne
    have hlin : HasDerivAt (fun τ ↦ ζ * C_d * (τ - t₀)) (ζ * C_d) s := by
      simpa [mul_one] using ((hasDerivAt_id s).sub_const t₀).const_mul (ζ * C_d)
    have hsub := hinv.sub hlin
    have hzero : -(-ζ * v s ^ 2 * C_d) / v s ^ 2 - ζ * C_d = 0 := by
      field_simp [hvs_ne]
      ring
    rwa [hzero] at hsub
  have hgt : g t = g t₀ := eq_initial_of_hasDerivAt_zero hg_cont hg_deriv t ht
  have hvinv : (v t)⁻¹ = ζ * C_d * (t - t₀) + v₀⁻¹ := by
    simp only [g, hv₀, sub_self, mul_zero, sub_zero] at hgt
    linarith
  rw [constControlSpeed_def, ← hvinv, inv_inv]

/-- Analytical traveled arc length
$l_i(t) = l_0 + \frac{1}{\zeta_i C_{d_{\mathrm{total}}}}
[\log(\zeta_i C_{d_{\mathrm{total}}} (t - t_0) + v_0^{-1}) + \log v_0]$ under constant control. -/
noncomputable def constControlArcLength (ζ C_d v₀ l₀ t₀ t : ℝ) : ℝ :=
  l₀ + (1 / (ζ * C_d)) * (Real.log (ζ * C_d * (t - t₀) + v₀⁻¹) + Real.log v₀)

/-- Explicit formula for `constControlArcLength`. -/
theorem constControlArcLength_def (ζ C_d v₀ l₀ t₀ t : ℝ) :
    constControlArcLength ζ C_d v₀ l₀ t₀ t =
      l₀ + (1 / (ζ * C_d)) * (Real.log (ζ * C_d * (t - t₀) + v₀⁻¹) + Real.log v₀) := by
  rfl

@[simp, grind =]
theorem constControlArcLength_self (ζ C_d v₀ l₀ t₀ : ℝ) :
    constControlArcLength ζ C_d v₀ l₀ t₀ t₀ = l₀ := by
  simp [constControlArcLength]

/-- Time derivative of `constControlArcLength`: $\frac{d}{dt} l_i(t) = v_i(t)$. -/
theorem hasDerivAt_constControlArcLength {ζ C_d v₀ l₀ t₀ t : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < C_d) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    HasDerivAt (constControlArcLength ζ C_d v₀ l₀ t₀)
      (constControlSpeed ζ C_d v₀ t₀ t) t := by
  have hden : ζ * C_d * (t - t₀) + v₀⁻¹ ≠ 0 :=
    (constControl_denom_pos hζ.le hCd.le hv₀ ht).ne'
  have hlin : HasDerivAt (fun s ↦ ζ * C_d * (s - t₀) + v₀⁻¹) (ζ * C_d) t := by
    have hid : HasDerivAt (fun s ↦ s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have hmul := hid.const_mul (ζ * C_d)
    rw [mul_one] at hmul
    exact hmul.add_const v₀⁻¹
  have hlog : HasDerivAt (fun s ↦ Real.log (ζ * C_d * (s - t₀) + v₀⁻¹) + Real.log v₀)
      ((ζ * C_d) / (ζ * C_d * (t - t₀) + v₀⁻¹)) t :=
    (hlin.log hden).add_const (Real.log v₀)
  have hfull : HasDerivAt
      (fun s ↦ l₀ + (1 / (ζ * C_d)) * (Real.log (ζ * C_d * (s - t₀) + v₀⁻¹) + Real.log v₀))
      ((1 / (ζ * C_d)) * ((ζ * C_d) / (ζ * C_d * (t - t₀) + v₀⁻¹))) t :=
    (hlog.const_mul (1 / (ζ * C_d))).const_add l₀
  have hval : (1 / (ζ * C_d)) * ((ζ * C_d) / (ζ * C_d * (t - t₀) + v₀⁻¹)) =
      constControlSpeed ζ C_d v₀ t₀ t := by
    rw [constControlSpeed_def]
    field_simp [hζ.ne', hCd.ne', hden]
  rw [hval] at hfull
  exact hfull

/-- Analytical flight time
$t(l) = t_0 + \frac{1}{\zeta_i C_{d_{\mathrm{total}}} v_0}
(\exp(\zeta_i C_{d_{\mathrm{total}}} (l - l_0)) - 1)$ as a function of traveled arc length $l$. -/
noncomputable def constControlFlightTime (ζ C_d v₀ l₀ t₀ l : ℝ) : ℝ :=
  t₀ + (1 / (ζ * C_d * v₀)) * (Real.exp (ζ * C_d * (l - l₀)) - 1)

/-- Explicit formula for `constControlFlightTime`. -/
theorem constControlFlightTime_def (ζ C_d v₀ l₀ t₀ l : ℝ) :
    constControlFlightTime ζ C_d v₀ l₀ t₀ l =
      t₀ + (1 / (ζ * C_d * v₀)) * (Real.exp (ζ * C_d * (l - l₀)) - 1) := by
  rfl

@[simp, grind =]
theorem constControlFlightTime_self (ζ C_d v₀ l₀ t₀ : ℝ) :
    constControlFlightTime ζ C_d v₀ l₀ t₀ l₀ = t₀ := by
  simp [constControlFlightTime]

/-- `constControlFlightTime` left-inverts `constControlArcLength` whenever the reciprocal-speed
denominator $\zeta C_d (t - t_0) + v_0^{-1}$ is positive. -/
theorem constControlFlightTime_constControlArcLength_of_pos {ζ C_d v₀ l₀ t₀ t : ℝ}
    (hζ : ζ ≠ 0) (hCd : C_d ≠ 0) (hv₀ : 0 < v₀) (hden : 0 < ζ * C_d * (t - t₀) + v₀⁻¹) :
    constControlFlightTime ζ C_d v₀ l₀ t₀ (constControlArcLength ζ C_d v₀ l₀ t₀ t) = t := by
  rw [constControlFlightTime_def, constControlArcLength_def, add_sub_cancel_left]
  have hcancel : ζ * C_d * ((1 / (ζ * C_d)) *
      (Real.log (ζ * C_d * (t - t₀) + v₀⁻¹) + Real.log v₀)) =
      Real.log ((ζ * C_d * (t - t₀) + v₀⁻¹) * v₀) := by
    rw [← Real.log_mul hden.ne' hv₀.ne']
    field_simp [hζ, hCd]
  rw [hcancel, Real.exp_log (mul_pos hden hv₀)]
  field_simp [hζ, hCd, hv₀.ne']
  ring

/-- `constControlFlightTime` left-inverts `constControlArcLength` for all forward times $t \ge t_0$
when $\zeta > 0$, $C_d > 0$, and $v_0 > 0$. -/
theorem constControlFlightTime_constControlArcLength {ζ C_d v₀ l₀ t₀ t : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < C_d) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    constControlFlightTime ζ C_d v₀ l₀ t₀ (constControlArcLength ζ C_d v₀ l₀ t₀ t) = t :=
  constControlFlightTime_constControlArcLength_of_pos hζ.ne' hCd.ne' hv₀
    (constControl_denom_pos hζ.le hCd.le hv₀ ht)

/-- `constControlArcLength` left-inverts `constControlFlightTime` for every arc length
$l \in \mathbb{R}$ when $\zeta > 0$, $C_d > 0$, and $v_0 > 0$. -/
theorem constControlArcLength_constControlFlightTime {ζ C_d v₀ : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < C_d) (hv₀ : 0 < v₀) (l₀ t₀ l : ℝ) :
    constControlArcLength ζ C_d v₀ l₀ t₀ (constControlFlightTime ζ C_d v₀ l₀ t₀ l) = l := by
  rw [constControlArcLength_def, constControlFlightTime_def, add_sub_cancel_left]
  have harg : ζ * C_d * ((1 / (ζ * C_d * v₀)) * (Real.exp (ζ * C_d * (l - l₀)) - 1)) + v₀⁻¹ =
      Real.exp (ζ * C_d * (l - l₀)) / v₀ := by
    field_simp [hζ.ne', hCd.ne', hv₀.ne']
    ring
  rw [harg, Real.log_div (Real.exp_ne_zero _) hv₀.ne', Real.log_exp, sub_add_cancel]
  field_simp [hζ.ne', hCd.ne']
  ring

/-- `constControlFlightTime` is strictly increasing in arc length $l$ when $\zeta > 0$, $C_d > 0$,
and $v_0 > 0$. -/
theorem strictMono_constControlFlightTime {ζ C_d v₀ : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < C_d) (hv₀ : 0 < v₀) (l₀ t₀ : ℝ) :
    StrictMono (constControlFlightTime ζ C_d v₀ l₀ t₀) := by
  intro l₁ l₂ hl
  rw [constControlFlightTime_def, constControlFlightTime_def]
  have hexp : Real.exp (ζ * C_d * (l₁ - l₀)) < Real.exp (ζ * C_d * (l₂ - l₀)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hl l₀) (mul_pos hζ hCd))
  have hfac : 0 < 1 / (ζ * C_d * v₀) := by positivity
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hexp 1) hfac]

/-- Exact 2D velocity integration under constant control $u$: along heading
$\theta(t) = \theta_0 + \zeta u (l(t) - l_0)$ and speed `constControlSpeed`, the planar velocity
$v(t) = v_{\mathrm{spd}}(t) [\cos \theta(t), \sin \theta(t)]^T$ satisfies the scaled velocity ODE
$\dot{v}(t) = \mathrm{scaledAccel}(\zeta, Cd_0, Cd_{\alpha^2}, u, v(t))$. -/
theorem hasDerivAt_constControl_vel {ζ Cd0 Cd v₀ l₀ t₀ θ₀ u t : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < totalDragCoeff Cd0 Cd u) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    let C_d := totalDragCoeff Cd0 Cd u
    let θ := fun s ↦ θ₀ + ζ * u * (constControlArcLength ζ C_d v₀ l₀ t₀ s - l₀)
    let v := fun s ↦ constControlSpeed ζ C_d v₀ t₀ s • vec2 (Real.cos (θ s)) (Real.sin (θ s))
    HasDerivAt v (scaledAccel ζ Cd0 Cd u (v t)) t := by
  intro C_d θ v
  have hspd_pos : 0 < constControlSpeed ζ C_d v₀ t₀ t :=
    constControlSpeed_pos hζ.le hCd.le hv₀ ht
  have hspd_deriv : HasDerivAt (constControlSpeed ζ C_d v₀ t₀)
      (-ζ * constControlSpeed ζ C_d v₀ t₀ t ^ 2 * C_d) t :=
    hasDerivAt_constControlSpeed hζ.le hCd.le hv₀ ht
  have harc_deriv : HasDerivAt (constControlArcLength ζ C_d v₀ l₀ t₀)
      (constControlSpeed ζ C_d v₀ t₀ t) t :=
    hasDerivAt_constControlArcLength hζ hCd hv₀ ht
  have hθ_deriv : HasDerivAt θ (ζ * u * constControlSpeed ζ C_d v₀ t₀ t) t :=
    ((harc_deriv.sub_const l₀).const_mul (ζ * u)).const_add θ₀
  have he_deriv : HasDerivAt (fun s ↦ vec2 (Real.cos (θ s)) (Real.sin (θ s)))
      (vec2 (-Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))
        (Real.cos (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))) t :=
    hasDerivAt_vec2 hθ_deriv.cos hθ_deriv.sin
  have hv_deriv : HasDerivAt v
      (constControlSpeed ζ C_d v₀ t₀ t •
          vec2 (-Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))
            (Real.cos (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t)) +
        (-ζ * constControlSpeed ζ C_d v₀ t₀ t ^ 2 * C_d) •
          vec2 (Real.cos (θ t)) (Real.sin (θ t))) t :=
    hspd_deriv.smul he_deriv
  have hnorm_e : ‖vec2 (Real.cos (θ t)) (Real.sin (θ t))‖ = 1 := by
    rw [norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hnorm_vt : ‖v t‖ = constControlSpeed ζ C_d v₀ t₀ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspd_pos, hnorm_e, mul_one]
  have hrhs :
      constControlSpeed ζ C_d v₀ t₀ t •
          vec2 (-Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))
            (Real.cos (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t)) +
        (-ζ * constControlSpeed ζ C_d v₀ t₀ t ^ 2 * C_d) •
          vec2 (Real.cos (θ t)) (Real.sin (θ t)) =
        scaledAccel ζ Cd0 Cd u (v t) := by
    rw [scaledAccel_def, hnorm_vt]
    simp only [v, C_d, perp2D_vec2, smul_vec2, vec2_add, vec2_sub, vec2_eq_iff]
    constructor <;> ring
  rwa [hrhs] at hv_deriv

/-- Exact 2D circular-arc position integration under nonzero constant control $u \ne 0$:
$r(t) = r_0 + \frac{1}{\zeta u} [\sin \theta(t) - \sin \theta_0, -\cos \theta(t) + \cos \theta_0]^T$
satisfies $\dot{r}(t) = v(t)$. -/
theorem hasDerivAt_constControl_turnPos {ζ Cd0 Cd v₀ l₀ t₀ θ₀ u t : ℝ}
    (r₀ : EuclideanSpace ℝ (Fin 2))
    (hζ : 0 < ζ) (hCd : 0 < totalDragCoeff Cd0 Cd u) (hv₀ : 0 < v₀)
    (hu : u ≠ 0) (ht : t₀ ≤ t) :
    let C_d := totalDragCoeff Cd0 Cd u
    let θ := fun s ↦ θ₀ + ζ * u * (constControlArcLength ζ C_d v₀ l₀ t₀ s - l₀)
    let v := fun s ↦ constControlSpeed ζ C_d v₀ t₀ s • vec2 (Real.cos (θ s)) (Real.sin (θ s))
    let r := fun s ↦
      r₀ + (1 / (ζ * u)) • vec2 (Real.sin (θ s) - Real.sin θ₀) (-Real.cos (θ s) + Real.cos θ₀)
    HasDerivAt r (v t) t := by
  intro C_d θ v r
  have harc_deriv : HasDerivAt (constControlArcLength ζ C_d v₀ l₀ t₀)
      (constControlSpeed ζ C_d v₀ t₀ t) t :=
    hasDerivAt_constControlArcLength hζ hCd hv₀ ht
  have hθ_deriv : HasDerivAt θ (ζ * u * constControlSpeed ζ C_d v₀ t₀ t) t :=
    ((harc_deriv.sub_const l₀).const_mul (ζ * u)).const_add θ₀
  have hx : HasDerivAt (fun s ↦ Real.sin (θ s) - Real.sin θ₀)
      (Real.cos (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t)) t :=
    hθ_deriv.sin.sub_const (Real.sin θ₀)
  have hy : HasDerivAt (fun s ↦ -Real.cos (θ s) + Real.cos θ₀)
      (Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t)) t := by
    have hc := hθ_deriv.cos.neg.add_const (Real.cos θ₀)
    have hy_val : -(-Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t)) =
        Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t) := by ring
    rwa [hy_val] at hc
  have hr_deriv : HasDerivAt r
      ((1 / (ζ * u)) •
        vec2 (Real.cos (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))
          (Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))) t :=
    ((hasDerivAt_vec2 hx hy).const_smul (1 / (ζ * u))).const_add r₀
  have hrhs :
      (1 / (ζ * u)) •
        vec2 (Real.cos (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t))
          (Real.sin (θ t) * (ζ * u * constControlSpeed ζ C_d v₀ t₀ t)) = v t := by
    simp only [v, smul_vec2, vec2_eq_iff]
    constructor <;> field_simp [hζ.ne', hu]
  rwa [hrhs] at hr_deriv

/-- Exact 2D straight-line position integration under zero control $u = 0$:
$r(t) = r_0 + (l(t) - l_0) [\cos \theta_0, \sin \theta_0]^T$ satisfies $\dot{r}(t) = v(t)$. -/
theorem hasDerivAt_constControl_straightPos {ζ Cd0 v₀ l₀ t₀ θ₀ t : ℝ}
    (r₀ : EuclideanSpace ℝ (Fin 2))
    (hζ : 0 < ζ) (hCd0 : 0 < Cd0) (hv₀ : 0 < v₀) (ht : t₀ ≤ t) :
    let r := fun s ↦ r₀ + (constControlArcLength ζ Cd0 v₀ l₀ t₀ s - l₀) •
      vec2 (Real.cos θ₀) (Real.sin θ₀)
    let v := fun s ↦ constControlSpeed ζ Cd0 v₀ t₀ s • vec2 (Real.cos θ₀) (Real.sin θ₀)
    HasDerivAt r (v t) t := by
  intro r v
  have harc_deriv : HasDerivAt (constControlArcLength ζ Cd0 v₀ l₀ t₀)
      (constControlSpeed ζ Cd0 v₀ t₀ t) t :=
    hasDerivAt_constControlArcLength hζ hCd0 hv₀ ht
  exact ((harc_deriv.sub_const l₀).smul_const (vec2 (Real.cos θ₀) (Real.sin θ₀))).const_add r₀

/-- Constant turn radius under nonzero constant control $u \ne 0$: every point on the integrated
circular arc has constant Euclidean distance $\frac{1}{\zeta |u|}$ from the turn center
$r_0 + \frac{1}{\zeta u} [-\sin \theta_0, \cos \theta_0]^T$, independent of speed decay from
aerodynamic drag. -/
theorem dist_constControl_turnCenter {ζ u θ₀ : ℝ} (θ : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 2)) (hζ : 0 < ζ) (hu : u ≠ 0) :
    dist (r₀ + (1 / (ζ * u)) • vec2 (Real.sin θ - Real.sin θ₀) (-Real.cos θ + Real.cos θ₀))
      (r₀ + (1 / (ζ * u)) • vec2 (-Real.sin θ₀) (Real.cos θ₀)) = 1 / (ζ * |u|) := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, vec2_sub, norm_smul, Real.norm_eq_abs,
    norm_vec2]
  have htrig : (Real.sin θ - Real.sin θ₀ - -Real.sin θ₀) ^ 2 +
      (-Real.cos θ + Real.cos θ₀ - Real.cos θ₀) ^ 2 = 1 := by
    calc
      (Real.sin θ - Real.sin θ₀ - -Real.sin θ₀) ^ 2 +
          (-Real.cos θ + Real.cos θ₀ - Real.cos θ₀) ^ 2
        = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ
  rw [htrig, Real.sqrt_one, mul_one, eq_div_iff (mul_ne_zero hζ.ne' (abs_ne_zero.mpr hu)),
    ← abs_of_pos hζ, ← abs_mul, ← abs_mul, abs_of_pos hζ,
    one_div_mul_cancel (mul_ne_zero hζ.ne' hu), abs_one]

/-- Unit turn radius for maximal Attacker turns ($\zeta = 1$, $|u| = 1$): the distance to the turn
center equals $1$ at every heading $\theta$. -/
theorem dist_constControl_turnCenter_unit {u θ₀ : ℝ} (θ : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 2)) (hu : |u| = 1) :
    dist (r₀ + (1 / (1 * u)) • vec2 (Real.sin θ - Real.sin θ₀) (-Real.cos θ + Real.cos θ₀))
      (r₀ + (1 / (1 * u)) • vec2 (-Real.sin θ₀) (Real.cos θ₀)) = 1 := by
  have hu0 : u ≠ 0 := by
    intro h0
    simp [h0] at hu
  rw [dist_constControl_turnCenter θ r₀ zero_lt_one hu0, hu, mul_one, div_one]

/-! ### 5. Reference Scenario Aerodynamic Parameters -/

/-- Reference scenario unscaled lift slope $\tilde{C}l_\alpha = 0.75 = 3 / 4$. -/
noncomputable def origClRef : ℝ := 3 / 4

/-- Explicit rational value of `origClRef`. -/
theorem origClRef_def : origClRef = 3 / 4 := by rfl

/-- Reference scenario unscaled parasitic drag coefficient $\tilde{C}d_0 = 0.012 = 12 / 1000$. -/
noncomputable def origCd0Ref : ℝ := 12 / 1000

/-- Explicit rational value of `origCd0Ref`. -/
theorem origCd0Ref_def : origCd0Ref = 12 / 1000 := by rfl

/-- Reference scenario unscaled induced drag coefficient $\tilde{C}d_{\alpha^2} = 0.6 = 3 / 5$. -/
noncomputable def origCdRef : ℝ := 3 / 5

/-- Explicit rational value of `origCdRef`. -/
theorem origCdRef_def : origCdRef = 3 / 5 := by rfl

/-- Reference scenario Attacker maximal angle-of-attack $\tilde{U}_a = 15^\circ = \pi / 12$. -/
noncomputable def umaxAttackerRef : ℝ := Real.pi / 12

/-- Explicit formula for `umaxAttackerRef`. -/
theorem umaxAttackerRef_def : umaxAttackerRef = Real.pi / 12 := by rfl

/-- Reference scenario Guard maximal angle-of-attack $\tilde{U}_g = 30^\circ = \pi / 6$. -/
noncomputable def umaxGuardRef : ℝ := Real.pi / 6

/-- Explicit formula for `umaxGuardRef`. -/
theorem umaxGuardRef_def : umaxGuardRef = Real.pi / 6 := by rfl

/-- Reduced Guard maximal angle-of-attack $\tilde{U}_g = 20^\circ = \pi / 9$ for Type C
solutions. -/
noncomputable def umaxGuardTypeCRef : ℝ := Real.pi / 9

/-- Explicit formula for `umaxGuardTypeCRef`. -/
theorem umaxGuardTypeCRef_def : umaxGuardTypeCRef = Real.pi / 9 := by rfl

/-- Positivity of `origClRef`. -/
theorem origClRef_pos : 0 < origClRef := by norm_num [origClRef]

/-- Positivity of `origCd0Ref`. -/
theorem origCd0Ref_pos : 0 < origCd0Ref := by norm_num [origCd0Ref]

/-- Positivity of `origCdRef`. -/
theorem origCdRef_pos : 0 < origCdRef := by norm_num [origCdRef]

/-- Positivity of `umaxAttackerRef`. -/
theorem umaxAttackerRef_pos : 0 < umaxAttackerRef := by
  rw [umaxAttackerRef_def]
  exact div_pos Real.pi_pos (by norm_num)

/-- Positivity of `umaxGuardRef`. -/
theorem umaxGuardRef_pos : 0 < umaxGuardRef := by
  rw [umaxGuardRef_def]
  exact div_pos Real.pi_pos (by norm_num)

/-- Positivity of `umaxGuardTypeCRef`. -/
theorem umaxGuardTypeCRef_pos : 0 < umaxGuardTypeCRef := by
  rw [umaxGuardTypeCRef_def]
  exact div_pos Real.pi_pos (by norm_num)

/-- In the main reference scenario ($\tilde{U}_a = 15^\circ$, $\tilde{U}_g = 30^\circ$, shared
mass, reference area, air density, and lift slope), the Guard-to-Attacker maneuverability ratio
$\zeta_g = \tilde{R}_a / \tilde{R}_g$ equals $2$. -/
theorem turnRadiusRatio_ref {m S ρ : ℝ} (hm : m ≠ 0) (hS : S ≠ 0) (hρ : ρ ≠ 0) :
    turnRadiusRatio (minTurnRadius m S ρ origClRef umaxAttackerRef)
      (minTurnRadius m S ρ origClRef umaxGuardRef) = 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [turnRadiusRatio_def, minTurnRadius_def, origClRef_def, umaxAttackerRef_def,
    umaxGuardRef_def]
  field_simp [hm, hS, hρ, hpi]
  norm_num

/-- In the Type C scenario ($\tilde{U}_a = 15^\circ$, $\tilde{U}_g = 20^\circ$), the
Guard-to-Attacker maneuverability ratio $\zeta_g = \tilde{R}_a / \tilde{R}_g$ equals $4 / 3$. -/
theorem turnRadiusRatio_typeC_ref {m S ρ : ℝ} (hm : m ≠ 0) (hS : S ≠ 0) (hρ : ρ ≠ 0) :
    turnRadiusRatio (minTurnRadius m S ρ origClRef umaxAttackerRef)
      (minTurnRadius m S ρ origClRef umaxGuardTypeCRef) = 4 / 3 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [turnRadiusRatio_def, minTurnRadius_def, origClRef_def, umaxAttackerRef_def,
    umaxGuardTypeCRef_def]
  field_simp [hm, hS, hρ, hpi]
  norm_num

/-- Positivity of all scaled aerodynamic drag coefficients in the reference and Type C scenarios. -/
theorem scaled_drag_ref_pos :
    0 < scaledCd0 origCd0Ref origClRef umaxAttackerRef ∧
      0 < scaledCd origCdRef origClRef umaxAttackerRef ∧
      0 < scaledCd0 origCd0Ref origClRef umaxGuardRef ∧
      0 < scaledCd origCdRef origClRef umaxGuardRef ∧
      0 < scaledCd0 origCd0Ref origClRef umaxGuardTypeCRef ∧
      0 < scaledCd origCdRef origClRef umaxGuardTypeCRef :=
  ⟨scaledCd0_pos origCd0Ref_pos origClRef_pos umaxAttackerRef_pos,
    scaledCd_pos origCdRef_pos origClRef_pos umaxAttackerRef_pos,
    scaledCd0_pos origCd0Ref_pos origClRef_pos umaxGuardRef_pos,
    scaledCd_pos origCdRef_pos origClRef_pos umaxGuardRef_pos,
    scaledCd0_pos origCd0Ref_pos origClRef_pos umaxGuardTypeCRef_pos,
    scaledCd_pos origCdRef_pos origClRef_pos umaxGuardTypeCRef_pos⟩

private lemma abs_div_pi_sub_lt {num approx : ℝ}
    (hlow : (approx - 1 / 2000) * 3.1416 < num)
    (hhigh : num < (approx + 1 / 2000) * 3.1415)
    (hpos_low : 0 < approx - 1 / 2000) :
    |num / Real.pi - approx| < 1 / 2000 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpos_high : 0 < approx + 1 / 2000 := by linarith
  rw [abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpi_pos]
    have h2 : (approx + 1 / 2000) * 3.1415 < (approx + 1 / 2000) * Real.pi :=
      mul_lt_mul_of_pos_left hpi_gt hpos_high
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hpi_pos]
    have h1 : (approx - 1 / 2000) * Real.pi < (approx - 1 / 2000) * 3.1416 :=
      mul_lt_mul_of_pos_left hpi_lt hpos_low
    linarith

private lemma abs_mul_pi_sub_lt {coeff approx : ℝ} (hcoeff : 0 < coeff)
    (hlow : approx - 1 / 2000 < coeff * 3.1415)
    (hhigh : coeff * 3.1416 < approx + 1 / 2000) :
    |coeff * Real.pi - approx| < 1 / 2000 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h1 : coeff * 3.1415 < coeff * Real.pi := mul_lt_mul_of_pos_left hpi_gt hcoeff
  have h2 : coeff * Real.pi < coeff * 3.1416 := mul_lt_mul_of_pos_left hpi_lt hcoeff
  rw [abs_lt]
  constructor <;> linarith

/-- Three-decimal rounding accuracy for the Attacker's scaled parasitic drag
$Cd_{0_a} \approx 0.061$ ($Cd_{0_a} = \frac{24}{125 \pi}$). -/
theorem abs_scaledCd0_attacker_ref_sub_lt :
    |scaledCd0 origCd0Ref origClRef umaxAttackerRef - 61 / 1000| < 1 / 2000 := by
  have heq : scaledCd0 origCd0Ref origClRef umaxAttackerRef = (24 / 125 : ℝ) / Real.pi := by
    simp only [scaledCd0_def, origCd0Ref_def, origClRef_def, umaxAttackerRef_def]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [heq]
  exact abs_div_pi_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Three-decimal rounding accuracy for the Attacker's scaled induced drag
$Cd_{\alpha^2_a} \approx 0.209$ ($Cd_{\alpha^2_a} = \pi / 15$). -/
theorem abs_scaledCd_attacker_ref_sub_lt :
    |scaledCd origCdRef origClRef umaxAttackerRef - 209 / 1000| < 1 / 2000 := by
  have heq : scaledCd origCdRef origClRef umaxAttackerRef = (1 / 15 : ℝ) * Real.pi := by
    simp only [scaledCd_def, origCdRef_def, origClRef_def, umaxAttackerRef_def]
    ring
  rw [heq]
  exact abs_mul_pi_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Three-decimal rounding accuracy for the Guard's scaled parasitic drag $Cd_{0_g} \approx 0.031$
($Cd_{0_g} = \frac{12}{125 \pi}$). -/
theorem abs_scaledCd0_guard_ref_sub_lt :
    |scaledCd0 origCd0Ref origClRef umaxGuardRef - 31 / 1000| < 1 / 2000 := by
  have heq : scaledCd0 origCd0Ref origClRef umaxGuardRef = (12 / 125 : ℝ) / Real.pi := by
    simp only [scaledCd0_def, origCd0Ref_def, origClRef_def, umaxGuardRef_def]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [heq]
  exact abs_div_pi_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Three-decimal rounding accuracy for the Guard's scaled induced drag
$Cd_{\alpha^2_g} \approx 0.419$ ($Cd_{\alpha^2_g} = 2 \pi / 15$). -/
theorem abs_scaledCd_guard_ref_sub_lt :
    |scaledCd origCdRef origClRef umaxGuardRef - 419 / 1000| < 1 / 2000 := by
  have heq : scaledCd origCdRef origClRef umaxGuardRef = (2 / 15 : ℝ) * Real.pi := by
    simp only [scaledCd_def, origCdRef_def, origClRef_def, umaxGuardRef_def]
    ring
  rw [heq]
  exact abs_mul_pi_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Three-decimal rounding accuracy for the Type C Guard's scaled parasitic drag
$Cd_{0_g} \approx 0.046$ ($Cd_{0_g} = \frac{18}{125 \pi}$). -/
theorem abs_scaledCd0_guard_typeC_ref_sub_lt :
    |scaledCd0 origCd0Ref origClRef umaxGuardTypeCRef - 46 / 1000| < 1 / 2000 := by
  have heq : scaledCd0 origCd0Ref origClRef umaxGuardTypeCRef = (18 / 125 : ℝ) / Real.pi := by
    simp only [scaledCd0_def, origCd0Ref_def, origClRef_def, umaxGuardTypeCRef_def]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [heq]
  exact abs_div_pi_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Three-decimal rounding accuracy for the Type C Guard's scaled induced drag
$Cd_{\alpha^2_g} \approx 0.279$ ($Cd_{\alpha^2_g} = 4 \pi / 45$). -/
theorem abs_scaledCd_guard_typeC_ref_sub_lt :
    |scaledCd origCdRef origClRef umaxGuardTypeCRef - 279 / 1000| < 1 / 2000 := by
  have heq : scaledCd origCdRef origClRef umaxGuardTypeCRef = (4 / 45 : ℝ) * Real.pi := by
    simp only [scaledCd_def, origCdRef_def, origClRef_def, umaxGuardTypeCRef_def]
    ring
  rw [heq]
  exact abs_mul_pi_sub_lt (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2606_13012.Dynamics

end
