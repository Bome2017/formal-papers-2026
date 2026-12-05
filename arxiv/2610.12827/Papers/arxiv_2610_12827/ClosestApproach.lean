module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrian A. Yasintus, Xiaofeng Wu, "Adaptive
   Node Distribution via Probability Density Functions for Birkhoff Pseudospectral Trajectory
   Optimisation", arXiv:2610.12827, https://arxiv.org/abs/2610.12827. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous-Time Two-Body Flyby Dynamics and Closest-Approach Keep-Out Theory

This module formalizes the continuous-time two-body spacecraft flyby optimal control formulation
and the closest-approach inter-node keep-out violation theory for collision avoidance manoeuvres
from Yasintus and Wu (`arXiv:2610.12827`).

## Main declarations

* `Papers.arxiv_2610_12827.Vec3` and `Papers.arxiv_2610_12827.SpacecraftState`: genuine
  three-dimensional Euclidean position/velocity carrier $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`)
  and six-dimensional state space equipped with an $\mathbb{R}$-module structure and explicit
  coordinate equivalence `stateCoords : SpacecraftState ≃ₗ[ℝ] (Fin 6 → ℝ)`.
* `Papers.arxiv_2610_12827.twoBodyAccel`, `Papers.arxiv_2610_12827.flybyDynamics`,
  `Papers.arxiv_2610_12827.fuelCost`, and
  `Papers.arxiv_2610_12827.IsAdmissibleFlybyTrajectory`: continuous-thrust Keplerian two-body
  dynamics, $L^1$-norm fuel objective, and admissible trajectory conditions, together with fuel
  cost bounds, specific orbital energy rate/conservation (`specificOrbitalEnergy`), and a concrete
  three-dimensional circular Keplerian orbit witness (`circularOrbitState`).
* `Papers.arxiv_2610_12827.relPos`, `Papers.arxiv_2610_12827.relVel`,
  `Papers.arxiv_2610_12827.unitRelPos`, `Papers.arxiv_2610_12827.sepDist`, and
  `Papers.arxiv_2610_12827.temporalSep`: chaser-debris relative kinematics, separation distance,
  and discrete node-to-closest-approach temporal separation $\mathrm{sep}(N)$, with grid
  refinement monotonicity.
* `Papers.arxiv_2610_12827.exists_stationary_sep_between_nodes`,
  `Papers.arxiv_2610_12827.sep_lt_keepOut_of_strictMinOn`, and
  `Papers.arxiv_2610_12827.sep_lt_keepOut_of_isStrictLocalMin_of_unique_stationary`: Rolle's
  theorem guarantee of an interior stationary separation point and unavoidable continuous-time
  keep-out violation between collocation nodes optimised to the boundary $\rho_{\mathrm{KO}}$.
* `Papers.arxiv_2610_12827.hasDerivAt_sepDist`,
  `Papers.arxiv_2610_12827.inner_unitRelPos_relVel_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2610_12827.relVelParallel`, and `Papers.arxiv_2610_12827.relVelPerp`:
  range-rate identity $\dot{d} = \hat{\mathbf{r}}_{\mathrm{rel}} \cdot \mathbf{v}_{\mathrm{rel}}$,
  orthogonality at closest approach, and parallel/transverse velocity decomposition.
* `Papers.arxiv_2610_12827.exactMinSep`, `Papers.arxiv_2610_12827.exactKeepOutViolation`, and
  `Papers.arxiv_2610_12827.predictedKeepOutViolation`: straight-line closest-approach distance
  relation, exact turning-point minimum separation $d_{\min}$, exact inter-node violation, and
  first-order Taylor prediction $v_\perp^2 \mathrm{sep}(N)^2 / (2 \rho_{\mathrm{KO}})$, together
  with global lower bound, sharp quartic remainder estimate, asymptotic equivalence as
  $\mathrm{sep} \to 0$, and strict monotonicity in $\mathrm{sep}$.

## Source correspondence

* Continuous-thrust two-body flyby optimal control problem: `main.tex`, `\label{eq:opt_eqn}`
  (lines 191--206).
* Closest-approach time and node temporal separation $\mathrm{sep}(N)$: `main.tex`,
  `\label{eq:sepn}` (lines 507--515).
* Rolle's theorem inter-node keep-out violation, range-rate derivative, and orthogonal relative
  velocity decomposition: `main.tex`, Section 3.2.1 (lines 538--568).
* Straight-line closest-approach relation, exact minimum separation $d_{\min}$, and predicted
  inter-node keep-out violation: `main.tex`, and
  `\label{eq:violation_pred}` (lines 569--582).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12827

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Three-dimensional Euclidean state carrier and coordinate equivalence -/

/-- Three-dimensional Euclidean vector space $\mathbb{R}^3$ equipped with the standard $L^2$ inner
product and norm, serving as the physical position, velocity, and thrust carrier. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Six-dimensional continuous-time spacecraft state $\mathbf{x} = [\mathbf{r}, \mathbf{v}]^\top$
consisting of three-dimensional position `pos` and velocity `vel`. -/
@[ext]
structure SpacecraftState where
  /-- Spacecraft position vector $\mathbf{r} \in \mathbb{R}^3$. -/
  pos : Vec3
  /-- Spacecraft velocity vector $\mathbf{v} \in \mathbb{R}^3$. -/
  vel : Vec3

instance : Zero SpacecraftState := ⟨⟨0, 0⟩⟩
instance : Add SpacecraftState := ⟨fun x y ↦ ⟨x.pos + y.pos, x.vel + y.vel⟩⟩
instance : Neg SpacecraftState := ⟨fun x ↦ ⟨-x.pos, -x.vel⟩⟩
instance : Sub SpacecraftState := ⟨fun x y ↦ ⟨x.pos - y.pos, x.vel - y.vel⟩⟩
instance : SMul ℕ SpacecraftState := ⟨fun n x ↦ ⟨n • x.pos, n • x.vel⟩⟩
instance : SMul ℤ SpacecraftState := ⟨fun n x ↦ ⟨n • x.pos, n • x.vel⟩⟩
instance : SMul ℝ SpacecraftState := ⟨fun c x ↦ ⟨c • x.pos, c • x.vel⟩⟩

@[simp, grind =]
theorem spacecraftState_zero_pos : (0 : SpacecraftState).pos = 0 := rfl

@[simp, grind =]
theorem spacecraftState_zero_vel : (0 : SpacecraftState).vel = 0 := rfl

@[simp, grind =]
theorem spacecraftState_add_pos (x y : SpacecraftState) : (x + y).pos = x.pos + y.pos := rfl

@[simp, grind =]
theorem spacecraftState_add_vel (x y : SpacecraftState) : (x + y).vel = x.vel + y.vel := rfl

@[simp, grind =]
theorem spacecraftState_neg_pos (x : SpacecraftState) : (-x).pos = -x.pos := rfl

@[simp, grind =]
theorem spacecraftState_neg_vel (x : SpacecraftState) : (-x).vel = -x.vel := rfl

@[simp, grind =]
theorem spacecraftState_sub_pos (x y : SpacecraftState) : (x - y).pos = x.pos - y.pos := rfl

@[simp, grind =]
theorem spacecraftState_sub_vel (x y : SpacecraftState) : (x - y).vel = x.vel - y.vel := rfl

@[simp, grind =]
theorem spacecraftState_smul_pos (c : ℝ) (x : SpacecraftState) : (c • x).pos = c • x.pos := rfl

@[simp, grind =]
theorem spacecraftState_smul_vel (c : ℝ) (x : SpacecraftState) : (c • x).vel = c • x.vel := rfl

instance : AddCommGroup SpacecraftState where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  add_comm x y := by ext <;> simp [add_comm]

instance : Module ℝ SpacecraftState where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [smul_add]
  add_smul a b x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

/-- Linear equivalence identifying `SpacecraftState` with row vectors `Fin 6 → ℝ` ordered as
$(r_0, r_1, r_2, v_0, v_1, v_2)$ for pseudospectral state-matrix transcription. -/
noncomputable def stateCoords : SpacecraftState ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := Fin.append (m := 3) (n := 3) x.pos.ofLp x.vel.ofLp
  invFun w :=
    { pos := WithLp.toLp 2 (fun i : Fin 3 ↦ w (Fin.castAdd 3 i))
      vel := WithLp.toLp 2 (fun i : Fin 3 ↦ w (Fin.natAdd 3 i)) }
  left_inv x := by
    ext i
    · change Fin.append (m := 3) (n := 3) x.pos.ofLp x.vel.ofLp (Fin.castAdd 3 i) = x.pos i
      exact Fin.append_left _ _ i
    · change Fin.append (m := 3) (n := 3) x.pos.ofLp x.vel.ofLp (Fin.natAdd 3 i) = x.vel i
      exact Fin.append_right _ _ i
  right_inv w := by
    funext k
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  map_add' x y := by
    funext k
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.append_left, Pi.add_apply]
      rfl
    · simp only [Fin.append_right, Pi.add_apply]
      rfl
  map_smul' c x := by
    funext k
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.append_left, RingHom.id_apply, Pi.smul_apply]
      rfl
    · simp only [Fin.append_right, RingHom.id_apply, Pi.smul_apply]
      rfl

@[simp, grind =]
theorem stateCoords_castAdd (x : SpacecraftState) (i : Fin 3) :
    stateCoords x (Fin.castAdd 3 i) = x.pos i :=
  Fin.append_left _ _ i

@[grind =]
theorem stateCoords_natAdd (x : SpacecraftState) (i : Fin 3) :
    stateCoords x (Fin.natAdd 3 i) = x.vel i :=
  Fin.append_right _ _ i

/-- Velocity coordinates of `stateCoords x` under `Fin.addNat`. -/
@[simp, grind =]
theorem stateCoords_addNat (x : SpacecraftState) (i : Fin 3) :
    stateCoords x (i.addNat 3) = x.vel i := by
  rw [← Fin.natAdd_eq_addNat, stateCoords_natAdd]

@[simp, grind =]
theorem stateCoords_symm_pos (w : Fin 6 → ℝ) (i : Fin 3) :
    (stateCoords.symm w).pos i = w (Fin.castAdd 3 i) := rfl

@[simp, grind =]
theorem stateCoords_symm_vel (w : Fin 6 → ℝ) (i : Fin 3) :
    (stateCoords.symm w).vel i = w (Fin.natAdd 3 i) := rfl

@[simp]
theorem stateCoords_symm (w : Fin 6 → ℝ) :
    stateCoords.symm w =
      { pos := WithLp.toLp 2 (fun i : Fin 3 ↦ w (Fin.castAdd 3 i))
        vel := WithLp.toLp 2 (fun i : Fin 3 ↦ w (Fin.natAdd 3 i)) } := rfl

/-! ### Continuous-time two-body flyby dynamics and fuel-optimal control -/

/-- Controlled two-body gravitational acceleration
$-(\mu / \|\mathbf{r}\|^3)\mathbf{r} + \mathbf{u}$ in $\mathbb{R}^3$. -/
noncomputable def twoBodyAccel (μ : ℝ) (r u : Vec3) : Vec3 :=
  -(μ / ‖r‖ ^ 3) • r + u

theorem twoBodyAccel_def (μ : ℝ) (r u : Vec3) :
    twoBodyAccel μ r u = -(μ / ‖r‖ ^ 3) • r + u := rfl

@[simp, grind =]
theorem twoBodyAccel_apply (μ : ℝ) (r u : Vec3) (i : Fin 3) :
    twoBodyAccel μ r u i = -(μ / ‖r‖ ^ 3) * r i + u i := by
  simp [twoBodyAccel]

@[simp, grind =]
theorem twoBodyAccel_zero_control (μ : ℝ) (r : Vec3) :
    twoBodyAccel μ r 0 = -(μ / ‖r‖ ^ 3) • r := by
  simp [twoBodyAccel]

@[simp, grind =]
theorem twoBodyAccel_zero_grav (r u : Vec3) :
    twoBodyAccel 0 r u = u := by
  simp [twoBodyAccel]

/-- Continuous-time state derivative vector field
$f(\mathbf{x}, \mathbf{u}) = [\mathbf{v}, -(\mu / \|\mathbf{r}\|^3)\mathbf{r} + \mathbf{u}]^\top$
for the controlled two-body flyby problem. -/
noncomputable def flybyDynamics (μ : ℝ) (x : SpacecraftState) (u : Vec3) : SpacecraftState :=
  ⟨x.vel, twoBodyAccel μ x.pos u⟩

theorem flybyDynamics_def (μ : ℝ) (x : SpacecraftState) (u : Vec3) :
    flybyDynamics μ x u = ⟨x.vel, twoBodyAccel μ x.pos u⟩ := rfl

@[simp, grind =]
theorem flybyDynamics_pos (μ : ℝ) (x : SpacecraftState) (u : Vec3) :
    (flybyDynamics μ x u).pos = x.vel := rfl

@[simp, grind =]
theorem flybyDynamics_vel (μ : ℝ) (x : SpacecraftState) (u : Vec3) :
    (flybyDynamics μ x u).vel = twoBodyAccel μ x.pos u := rfl

/-- Continuous-thrust $L^1$-norm fuel expenditure functional
$J = \int_{t_0}^{t_f} \|\mathbf{u}(t)\|\,\mathrm{d}t$. -/
noncomputable def fuelCost (t0 tf : ℝ) (u : ℝ → Vec3) : ℝ :=
  ∫ t in t0..tf, ‖u t‖

theorem fuelCost_def (t0 tf : ℝ) (u : ℝ → Vec3) :
    fuelCost t0 tf u = ∫ t in t0..tf, ‖u t‖ := rfl

@[simp, grind =]
theorem fuelCost_zero_control (t0 tf : ℝ) :
    fuelCost t0 tf (fun _ ↦ 0) = 0 := by
  simp [fuelCost]

@[simp, grind =]
theorem fuelCost_same (t : ℝ) (u : ℝ → Vec3) :
    fuelCost t t u = 0 := by
  simp [fuelCost]

/-- Fuel expenditure is nonnegative whenever $t_0 \le t_f$. -/
theorem fuelCost_nonneg {t0 tf : ℝ} (ht : t0 ≤ tf) (u : ℝ → Vec3) :
    0 ≤ fuelCost t0 tf u :=
  intervalIntegral.integral_nonneg ht (fun _ _ ↦ norm_nonneg _)

/-- Admissibility conditions for a continuous-time spacecraft trajectory $\mathbf{x}(t)$ and
control history $\mathbf{u}(t)$ on $[t_0, t_f]$ in the fuel-efficient two-body flyby problem:
non-collision with the central body ($\mathbf{r}(t) \neq \mathbf{0}$), satisfaction of the
controlled two-body differential equations on $[t_0, t_f]$, interval integrability of
$\|\mathbf{u}\|$, terminal position rendezvous $\mathbf{r}(t_f) = \mathbf{r}_{\mathrm{target}}$,
and pointwise thrust bound $\|\mathbf{u}(t)\| \le u_{\max}$. -/
structure IsAdmissibleFlybyTrajectory (μ uMax t0 tf : ℝ) (rTarget : Vec3)
    (x : ℝ → SpacecraftState) (u : ℝ → Vec3) : Prop where
  /-- Nonempty forward horizon $t_0 \le t_f$. -/
  time_le : t0 ≤ tf
  /-- Trajectory avoids the central gravitational singularity on $[t_0, t_f]$. -/
  pos_ne_zero : ∀ t ∈ Icc t0 tf, (x t).pos ≠ 0
  /-- Position derivative equals velocity along $[t_0, t_f]$. -/
  hasDerivWithinAt_pos :
    ∀ t ∈ Icc t0 tf, HasDerivWithinAt (fun s ↦ (x s).pos) (x t).vel (Icc t0 tf) t
  /-- Velocity derivative equals controlled two-body acceleration along $[t_0, t_f]$. -/
  hasDerivWithinAt_vel :
    ∀ t ∈ Icc t0 tf,
      HasDerivWithinAt (fun s ↦ (x s).vel) (twoBodyAccel μ (x t).pos (u t)) (Icc t0 tf) t
  /-- Thrust magnitude profile is interval-integrable on $[t_0, t_f]$. -/
  integrable_norm_control : IntervalIntegrable (fun t ↦ ‖u t‖) volume t0 tf
  /-- Terminal position matches the target rendezvous position at $t_f$. -/
  terminal_pos : (x tf).pos = rTarget
  /-- Thrust magnitude satisfies the maximum bound $u_{\max}$ across $[t_0, t_f]$. -/
  control_le : ∀ t ∈ Icc t0 tf, ‖u t‖ ≤ uMax

/-- Along any admissible flyby trajectory, the thrust ceiling $u_{\max}$ is nonnegative. -/
theorem IsAdmissibleFlybyTrajectory.uMax_nonneg
    {μ uMax t0 tf : ℝ} {rTarget : Vec3} {x : ℝ → SpacecraftState} {u : ℝ → Vec3}
    (hadm : IsAdmissibleFlybyTrajectory μ uMax t0 tf rTarget x u) :
    0 ≤ uMax :=
  (norm_nonneg (u t0)).trans (hadm.control_le t0 ⟨le_rfl, hadm.time_le⟩)

/-- Along any admissible flyby trajectory, the fuel cost satisfies
$0 \le J \le u_{\max}(t_f - t_0)$. -/
theorem fuelCost_le_mul_sub
    {μ uMax t0 tf : ℝ} {rTarget : Vec3} {x : ℝ → SpacecraftState} {u : ℝ → Vec3}
    (hadm : IsAdmissibleFlybyTrajectory μ uMax t0 tf rTarget x u) :
    0 ≤ fuelCost t0 tf u ∧ fuelCost t0 tf u ≤ uMax * (tf - t0) := by
  refine ⟨fuelCost_nonneg hadm.time_le u, ?_⟩
  calc
    fuelCost t0 tf u = ∫ t in t0..tf, ‖u t‖ := rfl
    _ ≤ ∫ _ in t0..tf, uMax :=
      intervalIntegral.integral_mono_on hadm.time_le hadm.integrable_norm_control
        intervalIntegrable_const hadm.control_le
    _ = uMax * (tf - t0) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-! ### Keplerian specific orbital energy and 3D circular orbit witness -/

/-- Specific mechanical orbital energy
$\mathcal{E}(\mathbf{x}) = \|\mathbf{v}\|^2 / 2 - \mu / \|\mathbf{r}\|$ of a spacecraft in a
central gravitational field with parameter $\mu$. -/
noncomputable def specificOrbitalEnergy (μ : ℝ) (x : SpacecraftState) : ℝ :=
  ‖x.vel‖ ^ 2 / 2 - μ / ‖x.pos‖

theorem specificOrbitalEnergy_def (μ : ℝ) (x : SpacecraftState) :
    specificOrbitalEnergy μ x = ‖x.vel‖ ^ 2 / 2 - μ / ‖x.pos‖ := rfl

/-- Derivative of the Euclidean norm $t \mapsto \|\mathbf{f}(t)\|$ at any point where
$\mathbf{f}(t) \neq \mathbf{0}$. -/
private theorem hasDerivAt_norm_vec3 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s ↦ ‖f s‖) (⟪f t, f'⟫ / ‖f t‖) t := by
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hsq_ne : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (‖f s‖ ^ 2))
      ((2 * ⟪f t, f'⟫) / (2 * Real.sqrt (‖f t‖ ^ 2))) t :=
    (hf.norm_sq).sqrt hsq_ne
  have heq : (fun s ↦ Real.sqrt (‖f s‖ ^ 2)) = (fun s ↦ ‖f s‖) := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  convert hsqrt using 1
  field_simp [hpos.ne']

/-- Within-set derivative of the Euclidean norm $t \mapsto \|\mathbf{f}(t)\|$ at any point where
$\mathbf{f}(t) \neq \mathbf{0}$. -/
private theorem hasDerivWithinAt_norm_vec3 {f : ℝ → Vec3} {f' : Vec3} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hne : f t ≠ 0) :
    HasDerivWithinAt (fun τ ↦ ‖f τ‖) (⟪f t, f'⟫ / ‖f t‖) s t := by
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hsq_ne : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hsqrt : HasDerivWithinAt (fun τ ↦ Real.sqrt (‖f τ‖ ^ 2))
      ((2 * ⟪f t, f'⟫) / (2 * Real.sqrt (‖f t‖ ^ 2))) s t :=
    (hf.norm_sq).sqrt hsq_ne
  have heq : (fun τ ↦ Real.sqrt (‖f τ‖ ^ 2)) = (fun τ ↦ ‖f τ‖) := by
    funext τ
    exact Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  convert hsqrt using 1
  field_simp [hpos.ne']

/-- Exact power-rate identity for specific orbital energy: along any two-body trajectory with
$\mathbf{r}(t) \neq \mathbf{0}$, the time derivative of $\mathcal{E}(\mathbf{x}(t))$ equals the
thrust power $\langle \mathbf{v}(t), \mathbf{u}(t) \rangle$, as gravitational work cancels
identically. -/
theorem hasDerivAt_specificOrbitalEnergy
    {μ : ℝ} {x : ℝ → SpacecraftState} {u : ℝ → Vec3} {t : ℝ}
    (hne : (x t).pos ≠ 0)
    (hpos : HasDerivAt (fun s ↦ (x s).pos) (x t).vel t)
    (hvel : HasDerivAt (fun s ↦ (x s).vel) (twoBodyAccel μ (x t).pos (u t)) t) :
    HasDerivAt (fun s ↦ specificOrbitalEnergy μ (x s)) ⟪(x t).vel, u t⟫ t := by
  have hr_pos : 0 < ‖(x t).pos‖ := norm_pos_iff.mpr hne
  have hr_ne : ‖(x t).pos‖ ≠ 0 := hr_pos.ne'
  have hkin : HasDerivAt (fun s ↦ ‖(x s).vel‖ ^ 2 / 2)
      ((2 * ⟪(x t).vel, twoBodyAccel μ (x t).pos (u t)⟫) / 2) t :=
    (hvel.norm_sq).div_const 2
  have hnorm : HasDerivAt (fun s ↦ ‖(x s).pos‖) (⟪(x t).pos, (x t).vel⟫ / ‖(x t).pos‖) t :=
    hasDerivAt_norm_vec3 hpos hne
  have hpot : HasDerivAt (fun s ↦ μ / ‖(x s).pos‖)
      ((0 * ‖(x t).pos‖ - μ * (⟪(x t).pos, (x t).vel⟫ / ‖(x t).pos‖)) / ‖(x t).pos‖ ^ 2) t :=
    (hasDerivAt_const t μ).fun_div hnorm hr_ne
  have htot : HasDerivAt (fun s ↦ specificOrbitalEnergy μ (x s))
      ((2 * ⟪(x t).vel, twoBodyAccel μ (x t).pos (u t)⟫) / 2 -
        (0 * ‖(x t).pos‖ - μ * (⟪(x t).pos, (x t).vel⟫ / ‖(x t).pos‖)) / ‖(x t).pos‖ ^ 2) t :=
    hkin.sub hpot
  convert htot using 1
  rw [twoBodyAccel_def, inner_add_right, inner_smul_right,
    real_inner_comm (x t).pos (x t).vel]
  field_simp [hr_ne]
  ring

/-- Within-set power-rate identity for specific orbital energy along $[t_0, t_f]$. -/
theorem hasDerivWithinAt_specificOrbitalEnergy
    {μ : ℝ} {x : ℝ → SpacecraftState} {u : ℝ → Vec3} {s : Set ℝ} {t : ℝ}
    (hne : (x t).pos ≠ 0)
    (hpos : HasDerivWithinAt (fun τ ↦ (x τ).pos) (x t).vel s t)
    (hvel : HasDerivWithinAt (fun τ ↦ (x τ).vel) (twoBodyAccel μ (x t).pos (u t)) s t) :
    HasDerivWithinAt (fun τ ↦ specificOrbitalEnergy μ (x τ)) ⟪(x t).vel, u t⟫ s t := by
  have hr_pos : 0 < ‖(x t).pos‖ := norm_pos_iff.mpr hne
  have hr_ne : ‖(x t).pos‖ ≠ 0 := hr_pos.ne'
  have hkin : HasDerivWithinAt (fun τ ↦ ‖(x τ).vel‖ ^ 2 / 2)
      ((2 * ⟪(x t).vel, twoBodyAccel μ (x t).pos (u t)⟫) / 2) s t :=
    (hvel.norm_sq).div_const 2
  have hnorm : HasDerivWithinAt (fun τ ↦ ‖(x τ).pos‖)
      (⟪(x t).pos, (x t).vel⟫ / ‖(x t).pos‖) s t :=
    hasDerivWithinAt_norm_vec3 hpos hne
  have hpot : HasDerivWithinAt (fun τ ↦ μ / ‖(x τ).pos‖)
      ((0 * ‖(x t).pos‖ - μ * (⟪(x t).pos, (x t).vel⟫ / ‖(x t).pos‖)) / ‖(x t).pos‖ ^ 2) s t :=
    (hasDerivWithinAt_const t s μ).fun_div hnorm hr_ne
  have htot : HasDerivWithinAt (fun τ ↦ specificOrbitalEnergy μ (x τ))
      ((2 * ⟪(x t).vel, twoBodyAccel μ (x t).pos (u t)⟫) / 2 -
        (0 * ‖(x t).pos‖ - μ * (⟪(x t).pos, (x t).vel⟫ / ‖(x t).pos‖)) / ‖(x t).pos‖ ^ 2) s t :=
    hkin.sub hpot
  convert htot using 1
  rw [twoBodyAccel_def, inner_add_right, inner_smul_right,
    real_inner_comm (x t).pos (x t).vel]
  field_simp [hr_ne]
  ring

/-- Exact conservation of specific orbital energy on $[t_0, t_f]$ along any ballistic
($\mathbf{u} = \mathbf{0}$) admissible two-body trajectory. -/
theorem specificOrbitalEnergy_conserved_of_zero_control
    {μ uMax t0 tf : ℝ} {rTarget : Vec3} {x : ℝ → SpacecraftState}
    (hadm : IsAdmissibleFlybyTrajectory μ uMax t0 tf rTarget x (fun _ ↦ 0))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Icc t0 tf) (ht2 : t2 ∈ Icc t0 tf) :
    specificOrbitalEnergy μ (x t1) = specificOrbitalEnergy μ (x t2) := by
  have hd : ∀ t ∈ Icc t0 tf,
      HasDerivWithinAt (fun s ↦ specificOrbitalEnergy μ (x s)) 0 (Icc t0 tf) t := by
    intro t ht
    simpa using hasDerivWithinAt_specificOrbitalEnergy (u := fun _ ↦ 0)
      (hadm.pos_ne_zero t ht) (hadm.hasDerivWithinAt_pos t ht) (hadm.hasDerivWithinAt_vel t ht)
  have hlip : ∀ s1 ∈ Icc t0 tf, ∀ s2 ∈ Icc t0 tf,
      ‖specificOrbitalEnergy μ (x s2) - specificOrbitalEnergy μ (x s1)‖ ≤ 0 * ‖s2 - s1‖ :=
    fun s1 hs1 s2 hs2 ↦
      (convex_Icc t0 tf).norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun _ _ ↦ by simp) hs1 hs2
  have hzero := hlip t2 ht2 t1 ht1
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hzero
  exact hzero

/-- Three-dimensional equatorial circular Keplerian position
$\mathbf{r}(t) = R (\cos(\omega t)\,\mathbf{e}_0 + \sin(\omega t)\,\mathbf{e}_1)$. -/
noncomputable def circularOrbitPos (R ω t : ℝ) : Vec3 :=
  (R * Real.cos (ω * t)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (R * Real.sin (ω * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- Three-dimensional equatorial circular Keplerian velocity
$\mathbf{v}(t) = R \omega (-\sin(\omega t)\,\mathbf{e}_0 + \cos(\omega t)\,\mathbf{e}_1)$. -/
noncomputable def circularOrbitVel (R ω t : ℝ) : Vec3 :=
  (-R * ω * Real.sin (ω * t)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (R * ω * Real.cos (ω * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- Six-dimensional circular Keplerian spacecraft state trajectory in
$\mathbb{R}^3 \times \mathbb{R}^3$. -/
noncomputable def circularOrbitState (R ω t : ℝ) : SpacecraftState :=
  ⟨circularOrbitPos R ω t, circularOrbitVel R ω t⟩

/-- Squared norm of `circularOrbitPos R ω t` equals $R^2$. -/
theorem norm_circularOrbitPos_sq (R ω t : ℝ) :
    ‖circularOrbitPos R ω t‖ ^ 2 = R ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [circularOrbitPos, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num
  calc
    (R * Real.cos (ω * t)) ^ 2 + (R * Real.sin (ω * t)) ^ 2
      = R ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean norm of `circularOrbitPos R ω t` equals $R$ when $0 \le R$. -/
@[simp]
theorem norm_circularOrbitPos {R : ℝ} (hR : 0 ≤ R) (ω t : ℝ) :
    ‖circularOrbitPos R ω t‖ = R := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_circularOrbitPos_sq, Real.sqrt_sq hR]

/-- Squared norm of `circularOrbitVel R ω t` equals $(R \omega)^2$. -/
theorem norm_circularOrbitVel_sq (R ω t : ℝ) :
    ‖circularOrbitVel R ω t‖ ^ 2 = (R * ω) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [circularOrbitVel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  have h0 : ((-R * ω * Real.sin (ω * t)) * 1 + R * ω * Real.cos (ω * t) * 0) ^ 2 +
      ((-R * ω * Real.sin (ω * t)) * 0 + R * ω * Real.cos (ω * t) * 1) ^ 2 +
      ((-R * ω * Real.sin (ω * t)) * 0 + R * ω * Real.cos (ω * t) * 0) ^ 2 =
      (R * ω) ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by ring
  simpa [Real.cos_sq_add_sin_sq] using h0

/-- Time derivative of `circularOrbitPos` equals `circularOrbitVel`. -/
theorem hasDerivAt_circularOrbitPos (R ω t : ℝ) :
    HasDerivAt (circularOrbitPos R ω) (circularOrbitVel R ω t) t := by
  have hωt : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s ↦ R * Real.cos (ω * s)) (-R * ω * Real.sin (ω * t)) t := by
    have hc : HasDerivAt (fun s ↦ R * Real.cos (ω * s)) (R * (-Real.sin (ω * t) * ω)) t :=
      (hωt.cos).const_mul R
    convert hc using 1
    ring
  have hsin : HasDerivAt (fun s ↦ R * Real.sin (ω * s)) (R * ω * Real.cos (ω * t)) t := by
    have hs : HasDerivAt (fun s ↦ R * Real.sin (ω * s)) (R * (Real.cos (ω * t) * ω)) t :=
      (hωt.sin).const_mul R
    convert hs using 1
    ring
  exact (hcos.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (hsin.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))

/-- Time derivative of `circularOrbitVel` satisfies Kepler's third law
$\dot{\mathbf{v}}(t) = -\omega^2 \mathbf{r}(t) = -(R^3 \omega^2 / \|\mathbf{r}(t)\|^3)\mathbf{r}(t)$
for $R > 0$. -/
theorem hasDerivAt_circularOrbitVel {R : ℝ} (hR : 0 < R) (ω t : ℝ) :
    HasDerivAt (circularOrbitVel R ω)
      (twoBodyAccel (R ^ 3 * ω ^ 2) (circularOrbitPos R ω t) 0) t := by
  have hωt : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have h1 : HasDerivAt (fun s ↦ -R * ω * Real.sin (ω * s)) (-R * ω ^ 2 * Real.cos (ω * t)) t := by
    have hs : HasDerivAt (fun s ↦ (-R * ω) * Real.sin (ω * s))
        ((-R * ω) * (Real.cos (ω * t) * ω)) t :=
      (hωt.sin).const_mul (-R * ω)
    convert hs using 1
    ring
  have h2 : HasDerivAt (fun s ↦ R * ω * Real.cos (ω * s)) (-R * ω ^ 2 * Real.sin (ω * t)) t := by
    have hc : HasDerivAt (fun s ↦ (R * ω) * Real.cos (ω * s))
        ((R * ω) * (-Real.sin (ω * t) * ω)) t :=
      (hωt.cos).const_mul (R * ω)
    convert hc using 1
    ring
  have hd : HasDerivAt (circularOrbitVel R ω)
      ((-R * ω ^ 2 * Real.cos (ω * t)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-R * ω ^ 2 * Real.sin (ω * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) t :=
    (h1.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (h2.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  convert hd using 1
  ext i
  rw [twoBodyAccel_zero_control, norm_circularOrbitPos hR.le]
  simp only [circularOrbitPos, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
  field_simp [hR3]
  ring

/-- Vis-viva orbital energy formula along the 3D circular Keplerian orbit:
$\mathcal{E} = -R^2 \omega^2 / 2 = -\mu / (2 R)$. -/
theorem specificOrbitalEnergy_circularOrbitState {R : ℝ} (hR : 0 < R) (ω t : ℝ) :
    specificOrbitalEnergy (R ^ 3 * ω ^ 2) (circularOrbitState R ω t) = -(R ^ 2 * ω ^ 2) / 2 := by
  rw [specificOrbitalEnergy_def]
  change ‖circularOrbitVel R ω t‖ ^ 2 / 2 - R ^ 3 * ω ^ 2 / ‖circularOrbitPos R ω t‖ = _
  rw [norm_circularOrbitVel_sq, norm_circularOrbitPos hR.le]
  field_simp [hR.ne']
  ring

/-- Non-vacuous three-dimensional Keplerian circular orbit witness: for any radius $R > 0$,
angular rate $\omega > 0$, non-negative thrust ceiling $u_{\max} \ge 0$, and horizon $t_0 \le t_f$,
the 3D circular orbit with $\mu = R^3 \omega^2$ and zero thrust is an admissible flyby trajectory
with zero fuel cost and strictly positive speed $R \omega > 0$. -/
theorem circularOrbitState_isAdmissibleFlybyTrajectory
    {R ω uMax t0 tf : ℝ} (hR : 0 < R) (hω : 0 < ω) (huMax : 0 ≤ uMax) (ht : t0 ≤ tf) :
    IsAdmissibleFlybyTrajectory (R ^ 3 * ω ^ 2) uMax t0 tf (circularOrbitPos R ω tf)
      (circularOrbitState R ω) (fun _ ↦ 0) ∧
      0 < ‖(circularOrbitState R ω t0).vel‖ := by
  refine ⟨?_, ?_⟩
  · exact
      { time_le := ht
        pos_ne_zero := fun t _ hzero ↦ by
          have hnorm : ‖circularOrbitPos R ω t‖ = 0 := by
            change circularOrbitPos R ω t = 0 at hzero
            simp [hzero]
          rw [norm_circularOrbitPos hR.le] at hnorm
          linarith
        hasDerivWithinAt_pos := fun t _ ↦ (hasDerivAt_circularOrbitPos R ω t).hasDerivWithinAt
        hasDerivWithinAt_vel := fun t _ ↦ (hasDerivAt_circularOrbitVel hR ω t).hasDerivWithinAt
        integrable_norm_control := by simp
        terminal_pos := rfl
        control_le := fun _ _ ↦ by simpa using huMax }
  · have hnorm : ‖(circularOrbitState R ω t0).vel‖ = R * ω := by
      change ‖circularOrbitVel R ω t0‖ = R * ω
      rw [← Real.sqrt_sq (norm_nonneg _), norm_circularOrbitVel_sq,
        Real.sqrt_sq (mul_pos hR hω).le]
    rw [hnorm]
    exact mul_pos hR hω

/-! ### Relative kinematics and discrete temporal separation `temporalSep` -/

/-- Relative position vector $\mathbf{r}_{\mathrm{rel}} = \mathbf{r} - \mathbf{r}_{\mathrm{deb}}$
between spacecraft and debris in $\mathbb{R}^3$. -/
def relPos (r rDeb : Vec3) : Vec3 := r - rDeb

@[simp, grind =]
theorem relPos_def (r rDeb : Vec3) : relPos r rDeb = r - rDeb := rfl

/-- Relative velocity vector $\mathbf{v}_{\mathrm{rel}} = \mathbf{v} - \mathbf{v}_{\mathrm{deb}}$
between spacecraft and debris in $\mathbb{R}^3$. -/
def relVel (v vDeb : Vec3) : Vec3 := v - vDeb

@[simp, grind =]
theorem relVel_def (v vDeb : Vec3) : relVel v vDeb = v - vDeb := rfl

/-- Unit relative line-of-sight vector
$\hat{\mathbf{r}}_{\mathrm{rel}} = \|\mathbf{r} - \mathbf{r}_{\mathrm{deb}}\|^{-1}
(\mathbf{r} - \mathbf{r}_{\mathrm{deb}})$. -/
noncomputable def unitRelPos (r rDeb : Vec3) : Vec3 :=
  (‖r - rDeb‖)⁻¹ • (r - rDeb)

theorem unitRelPos_def (r rDeb : Vec3) :
    unitRelPos r rDeb = (‖r - rDeb‖)⁻¹ • (r - rDeb) := rfl

/-- Whenever spacecraft and debris positions are distinct, `unitRelPos r rDeb` has unit norm. -/
@[simp]
theorem norm_unitRelPos {r rDeb : Vec3} (hne : r ≠ rDeb) :
    ‖unitRelPos r rDeb‖ = 1 := by
  have hnorm : ‖r - rDeb‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [unitRelPos, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm]

/-- Continuous-time Euclidean separation distance
$d(t) = \|\mathbf{r}(t) - \mathbf{r}_{\mathrm{deb}}(t)\|$ between spacecraft and debris. -/
noncomputable def sepDist (r rDeb : ℝ → Vec3) (t : ℝ) : ℝ :=
  ‖r t - rDeb t‖

@[simp, grind =]
theorem sepDist_apply (r rDeb : ℝ → Vec3) (t : ℝ) :
    sepDist r rDeb t = ‖r t - rDeb t‖ := rfl

theorem sepDist_nonneg (r rDeb : ℝ → Vec3) (t : ℝ) :
    0 ≤ sepDist r rDeb t :=
  norm_nonneg _

/-- Temporal distance $\mathrm{sep}(N) = \min_k |t_k - t_{\mathrm{critical}}|$ from the closest
collocation node to the physical closest-approach time $t_{\mathrm{critical}}$. -/
noncomputable def temporalSep {m : ℕ} [NeZero m] (nodes : Fin m → ℝ) (tCrit : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |nodes k - tCrit|)

theorem temporalSep_def {m : ℕ} [NeZero m] (nodes : Fin m → ℝ) (tCrit : ℝ) :
    temporalSep nodes tCrit =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |nodes k - tCrit|) := rfl

/-- Temporal node separation `temporalSep` is always nonnegative. -/
theorem temporalSep_nonneg {m : ℕ} [NeZero m] (nodes : Fin m → ℝ) (tCrit : ℝ) :
    0 ≤ temporalSep nodes tCrit :=
  Finset.le_inf' Finset.univ_nonempty _ (fun _ _ ↦ abs_nonneg _)

/-- Every node $k$ lies at temporal distance at least `temporalSep nodes tCrit` from
$t_{\mathrm{critical}}$. -/
theorem temporalSep_le {m : ℕ} [NeZero m] (nodes : Fin m → ℝ) (tCrit : ℝ) (k : Fin m) :
    temporalSep nodes tCrit ≤ |nodes k - tCrit| :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- There exists a collocation node attaining the minimum temporal distance `temporalSep`. -/
theorem exists_eq_temporalSep {m : ℕ} [NeZero m] (nodes : Fin m → ℝ) (tCrit : ℝ) :
    ∃ k : Fin m, |nodes k - tCrit| = temporalSep nodes tCrit := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin m ↦ |nodes k - tCrit|)
  exact ⟨k, hk.symm⟩

/-- `temporalSep nodes tCrit = 0` if and only if $t_{\mathrm{critical}}$ coincides with a
collocation node. -/
theorem temporalSep_eq_zero_iff {m : ℕ} [NeZero m] (nodes : Fin m → ℝ) (tCrit : ℝ) :
    temporalSep nodes tCrit = 0 ↔ ∃ k : Fin m, nodes k = tCrit := by
  constructor
  · intro h0
    obtain ⟨k, hk⟩ := exists_eq_temporalSep nodes tCrit
    rw [h0, abs_eq_zero, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    apply le_antisymm
    · simpa using temporalSep_le nodes (nodes k) k
    · exact temporalSep_nonneg nodes (nodes k)

/-- Grid refinement monotonicity: if `coarse` embeds as a subgrid of `fine` via `emb`, then
`temporalSep fine tCrit ≤ temporalSep coarse tCrit`. -/
theorem temporalSep_le_of_subgrid {m n : ℕ} [NeZero m] [NeZero n]
    (coarse : Fin m → ℝ) (fine : Fin n → ℝ) (tCrit : ℝ)
    (emb : Fin m → Fin n) (hemb : ∀ i : Fin m, fine (emb i) = coarse i) :
    temporalSep fine tCrit ≤ temporalSep coarse tCrit := by
  obtain ⟨i, hi⟩ := exists_eq_temporalSep coarse tCrit
  calc
    temporalSep fine tCrit ≤ |fine (emb i) - tCrit| := temporalSep_le fine tCrit (emb i)
    _ = |coarse i - tCrit| := by rw [hemb i]
    _ = temporalSep coarse tCrit := hi

/-! ### Rolle's theorem and unavoidable inter-node keep-out violations -/

/-- Rolle's theorem between adjacent collocation nodes: if the separation function $d$ is
continuous on $[t_k, t_{k+1}]$, differentiable on $(t_k, t_{k+1})$, and optimised to the keep-out
radius $d(t_k) = d(t_{k+1}) = \rho_{\mathrm{KO}}$ at both surrounding nodes, then there exists a
stationary separation time $c \in (t_k, t_{k+1})$ with $d'(c) = 0$. -/
theorem exists_stationary_sep_between_nodes
    {d : ℝ → ℝ} {tk tk1 ρKO : ℝ}
    (ht : tk < tk1)
    (hcont : ContinuousOn d (Icc tk tk1))
    (hdiff : DifferentiableOn ℝ d (Ioo tk tk1))
    (hk : d tk = ρKO) (hk1 : d tk1 = ρKO) :
    ∃ c ∈ Ioo tk tk1, deriv d c = 0 := by
  have hderiv : ∀ t ∈ Ioo tk tk1, HasDerivAt d (deriv d t) t := fun t ht_mem ↦
    ((hdiff t ht_mem).differentiableAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
  exact exists_hasDerivAt_eq_zero ht hcont (hk.trans hk1.symm) hderiv

/-- If $t_{\mathrm{critical}} \in (t_k, t_{k+1})$ is the strict minimum of $d$ on $[t_k, t_{k+1}]$
and $d(t_k) = \rho_{\mathrm{KO}}$, then $d(t_{\mathrm{critical}}) < \rho_{\mathrm{KO}}$: a
continuous-time keep-out violation strictly inside the inter-node gap is unavoidable. -/
theorem sep_lt_keepOut_of_strictMinOn
    {d : ℝ → ℝ} {tk tk1 tCrit ρKO : ℝ}
    (htCrit : tCrit ∈ Ioo tk tk1)
    (hk : d tk = ρKO)
    (hmin : ∀ t ∈ Icc tk tk1, t ≠ tCrit → d tCrit < d t) :
    d tCrit < ρKO := by
  have htk_mem : tk ∈ Icc tk tk1 := ⟨le_rfl, (htCrit.1.trans htCrit.2).le⟩
  rw [← hk]
  exact hmin tk htk_mem htCrit.1.ne

/-- Unavoidable inter-node keep-out violation from Rolle's theorem and strict local minimality:
if $d$ is continuous on $[t_k, t_{k+1}]$, differentiable on $(t_k, t_{k+1})$, equals
$\rho_{\mathrm{KO}}$ at both nodes $t_k$ and $t_{k+1}$, has a strict local minimum at
$t_{\mathrm{critical}} \in (t_k, t_{k+1})$ (meaning $d(t_{\mathrm{critical}}) < d(t)$ for all
$t \neq t_{\mathrm{critical}}$ near $t_{\mathrm{critical}}$), and $t_{\mathrm{critical}}$ is the
unique stationary point in $(t_k, t_{k+1})$, then
$d(t_{\mathrm{critical}}) < \rho_{\mathrm{KO}}$. -/
theorem sep_lt_keepOut_of_isStrictLocalMin_of_unique_stationary
    {d : ℝ → ℝ} {tk tk1 tCrit ρKO : ℝ}
    (ht : tk < tk1)
    (hcont : ContinuousOn d (Icc tk tk1))
    (hdiff : DifferentiableOn ℝ d (Ioo tk tk1))
    (hk : d tk = ρKO) (hk1 : d tk1 = ρKO)
    (htCrit : tCrit ∈ Ioo tk tk1)
    (hstrict : ∀ᶠ t in 𝓝[≠] tCrit, d tCrit < d t)
    (huniq : ∀ c ∈ Ioo tk tk1, deriv d c = 0 → c = tCrit) :
    d tCrit < ρKO := by
  -- Pick a small radius `δ > 0` inside `(tk, tk1)` on which `d tCrit < d t` for `t ≠ tCrit`.
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hstrict
  obtain ⟨ε, hε, hball⟩ := hstrict
  set δ := min (ε / 2) (min ((tCrit - tk) / 2) ((tk1 - tCrit) / 2))
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hε) (lt_min ?_ ?_) <;> linarith [htCrit.1, htCrit.2]
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_right : tCrit + δ < tk1 := by
    have hle : δ ≤ (tk1 - tCrit) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [htCrit.2]
  set tR := tCrit + δ
  have htR_Ioo : tR ∈ Ioo tk tk1 := ⟨by linarith [htCrit.1], hδ_right⟩
  have htR_Icc : tR ∈ Icc tk tk1 := Ioo_subset_Icc_self htR_Ioo
  have hd_tR : d tCrit < d tR := by
    apply hball
    · rw [Real.dist_eq]
      have habs : |tR - tCrit| = δ := by
        simp [tR, abs_of_pos hδ_pos]
      linarith
    · intro heq
      change tCrit + δ = tCrit at heq
      linarith
  obtain ⟨tMax, htMax_mem, htMax_ge⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hcont
  by_contra! hge
  -- Since `d tCrit ≥ ρKO` and `d tR > d tCrit ≥ ρKO`, the global maximum satisfies `d tMax > ρKO`.
  have hMax_gt : ρKO < d tMax := lt_of_le_of_lt hge (lt_of_lt_of_le hd_tR (htMax_ge htR_Icc))
  have hMax_ne_k : tMax ≠ tk := by
    intro heq; rw [heq, hk] at hMax_gt; exact lt_irrefl _ hMax_gt
  have hMax_ne_k1 : tMax ≠ tk1 := by
    intro heq; rw [heq, hk1] at hMax_gt; exact lt_irrefl _ hMax_gt
  have htMax_Ioo : tMax ∈ Ioo tk tk1 :=
    ⟨lt_of_le_of_ne htMax_mem.1 hMax_ne_k.symm, lt_of_le_of_ne htMax_mem.2 hMax_ne_k1⟩
  have hMax_diff : DifferentiableAt ℝ d tMax :=
    (hdiff tMax htMax_Ioo).differentiableAt (Ioo_mem_nhds htMax_Ioo.1 htMax_Ioo.2)
  have hMax_stat : deriv d tMax = 0 :=
    (htMax_ge.isLocalMax (Icc_mem_nhds htMax_Ioo.1 htMax_Ioo.2)).hasDerivAt_eq_zero
      hMax_diff.hasDerivAt
  have hMax_eq_crit : tMax = tCrit := huniq tMax htMax_Ioo hMax_stat
  -- This forces `d tCrit = d tMax ≥ d tR > d tCrit`, contradiction!
  have hle_R : d tR ≤ d tCrit := by
    rw [← hMax_eq_crit]
    exact htMax_ge htR_Icc
  exact not_lt_of_ge hle_R hd_tR

/-! ### Separation derivative and orthogonal relative velocity decomposition -/

/-- Range-rate derivative formula: whenever $\mathbf{r}(t) \neq \mathbf{r}_{\mathrm{deb}}(t)$,
the separation distance $d(t) = \|\mathbf{r}(t) - \mathbf{r}_{\mathrm{deb}}(t)\|$ is differentiable
at $t$ with derivative $\dot{d}(t) = \langle \hat{\mathbf{r}}_{\mathrm{rel}}(t),
\mathbf{v}_{\mathrm{rel}}(t) \rangle$. -/
theorem hasDerivAt_sepDist
    {r rDeb v vDeb : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hrDeb : HasDerivAt rDeb (vDeb t) t)
    (hne : r t ≠ rDeb t) :
    HasDerivAt (sepDist r rDeb) ⟪unitRelPos (r t) (rDeb t), relVel (v t) (vDeb t)⟫ t := by
  have hsub_ne : r t - rDeb t ≠ 0 := sub_ne_zero.mpr hne
  have hd : HasDerivAt (sepDist r rDeb) (⟪r t - rDeb t, v t - vDeb t⟫ / ‖r t - rDeb t‖) t :=
    hasDerivAt_norm_vec3 (f := fun s ↦ r s - rDeb s) (hr.sub hrDeb) hsub_ne
  convert hd using 1
  rw [unitRelPos_def, relVel_def, inner_smul_left]
  simp [div_eq_inv_mul]

/-- At a local minimum $t_{\mathrm{critical}}$ of $d(t)$ with non-zero separation, the range rate
vanishes ($\dot{d}(t_{\mathrm{critical}}) = 0$) and the relative velocity is orthogonal to the
unit relative position vector
($\langle \hat{\mathbf{r}}_{\mathrm{rel}}(t_{\mathrm{critical}}),
\mathbf{v}_{\mathrm{rel}}(t_{\mathrm{critical}}) \rangle = 0$). -/
theorem inner_unitRelPos_relVel_eq_zero_of_isLocalMin
    {r rDeb v vDeb : ℝ → Vec3} {tCrit : ℝ}
    (hmin : IsLocalMin (sepDist r rDeb) tCrit)
    (hr : HasDerivAt r (v tCrit) tCrit)
    (hrDeb : HasDerivAt rDeb (vDeb tCrit) tCrit)
    (hne : r tCrit ≠ rDeb tCrit) :
    deriv (sepDist r rDeb) tCrit = 0 ∧
      ⟪unitRelPos (r tCrit) (rDeb tCrit), relVel (v tCrit) (vDeb tCrit)⟫ = 0 := by
  have hd := hasDerivAt_sepDist hr hrDeb hne
  exact ⟨hmin.deriv_eq_zero, hmin.hasDerivAt_eq_zero hd⟩

/-- Radial component $\mathbf{v}_{\mathrm{rel},\parallel} =
(\hat{\mathbf{r}}_{\mathrm{rel}} \cdot \mathbf{v}_{\mathrm{rel}})\,\hat{\mathbf{r}}_{\mathrm{rel}}$
of the relative velocity along the line of sight. -/
noncomputable def relVelParallel (r rDeb v vDeb : Vec3) : Vec3 :=
  ⟪unitRelPos r rDeb, relVel v vDeb⟫ • unitRelPos r rDeb

theorem relVelParallel_def (r rDeb v vDeb : Vec3) :
    relVelParallel r rDeb v vDeb = ⟪unitRelPos r rDeb, relVel v vDeb⟫ • unitRelPos r rDeb := rfl

/-- Transverse component $\mathbf{v}_{\mathrm{rel},\perp} =
\mathbf{v}_{\mathrm{rel}} - \mathbf{v}_{\mathrm{rel},\parallel}$ of the relative velocity
perpendicular to the line of sight. -/
noncomputable def relVelPerp (r rDeb v vDeb : Vec3) : Vec3 :=
  relVel v vDeb - relVelParallel r rDeb v vDeb

theorem relVelPerp_def (r rDeb v vDeb : Vec3) :
    relVelPerp r rDeb v vDeb = relVel v vDeb - relVelParallel r rDeb v vDeb := rfl

/-- Exact decomposition $\mathbf{v}_{\mathrm{rel}} =
\mathbf{v}_{\mathrm{rel},\parallel} + \mathbf{v}_{\mathrm{rel},\perp}$. -/
@[simp, grind =]
theorem relVelParallel_add_relVelPerp (r rDeb v vDeb : Vec3) :
    relVelParallel r rDeb v vDeb + relVelPerp r rDeb v vDeb = relVel v vDeb :=
  add_sub_cancel _ _

/-- For distinct positions $\mathbf{r} \neq \mathbf{r}_{\mathrm{deb}}$, the transverse component
$\mathbf{v}_{\mathrm{rel},\perp}$ is orthogonal to $\hat{\mathbf{r}}_{\mathrm{rel}}$. -/
theorem inner_unitRelPos_relVelPerp {r rDeb : Vec3} (hne : r ≠ rDeb) (v vDeb : Vec3) :
    ⟪unitRelPos r rDeb, relVelPerp r rDeb v vDeb⟫ = 0 := by
  have hunit : ⟪unitRelPos r rDeb, unitRelPos r rDeb⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitRelPos hne, one_pow]
  rw [relVelPerp_def, relVelParallel_def, inner_sub_right, inner_smul_right, hunit, mul_one,
    sub_self]

/-- For distinct positions $\mathbf{r} \neq \mathbf{r}_{\mathrm{deb}}$, the parallel and transverse
relative velocity components are mutually orthogonal. -/
theorem inner_relVelParallel_relVelPerp {r rDeb : Vec3} (hne : r ≠ rDeb) (v vDeb : Vec3) :
    ⟪relVelParallel r rDeb v vDeb, relVelPerp r rDeb v vDeb⟫ = 0 := by
  rw [relVelParallel_def, inner_smul_left]
  simp [inner_unitRelPos_relVelPerp hne]

/-- Pythagorean norm identity $\|\mathbf{v}_{\mathrm{rel}}\|^2 =
\|\mathbf{v}_{\mathrm{rel},\parallel}\|^2 + \|\mathbf{v}_{\mathrm{rel},\perp}\|^2$ for distinct
positions $\mathbf{r} \neq \mathbf{r}_{\mathrm{deb}}$. -/
theorem norm_relVel_sq_eq {r rDeb : Vec3} (hne : r ≠ rDeb) (v vDeb : Vec3) :
    ‖relVel v vDeb‖ ^ 2 =
      ‖relVelParallel r rDeb v vDeb‖ ^ 2 + ‖relVelPerp r rDeb v vDeb‖ ^ 2 := by
  rw [← relVelParallel_add_relVelPerp r rDeb v vDeb, norm_add_sq_real,
    inner_relVelParallel_relVelPerp hne]
  ring

/-- At closest approach ($\hat{\mathbf{r}}_{\mathrm{rel}} \cdot \mathbf{v}_{\mathrm{rel}} = 0$),
the radial velocity vanishes ($\mathbf{v}_{\mathrm{rel},\parallel} = \mathbf{0}$) and the relative
velocity is purely transverse ($\mathbf{v}_{\mathrm{rel}} = \mathbf{v}_{\mathrm{rel},\perp}$). -/
theorem relVel_eq_relVelPerp_of_inner_eq_zero
    {r rDeb v vDeb : Vec3}
    (horth : ⟪unitRelPos r rDeb, relVel v vDeb⟫ = 0) :
    relVelParallel r rDeb v vDeb = 0 ∧ relVel v vDeb = relVelPerp r rDeb v vDeb := by
  have hpar : relVelParallel r rDeb v vDeb = 0 := by
    rw [relVelParallel_def, horth, zero_smul]
  refine ⟨hpar, ?_⟩
  rw [relVelPerp_def, hpar, sub_zero]

/-! ### Straight-line closest-approach relation, `exactMinSep`, and `predictedKeepOutViolation` -/

/-- Exact straight-line closest-approach squared-distance identity: for constant-velocity relative
motion $\mathbf{r}_{\mathrm{rel}}(t) = \mathbf{r}_{\mathrm{crit}} +
(t - t_{\mathrm{crit}})\,\mathbf{v}_{\mathrm{crit}}$ with $\langle \mathbf{r}_{\mathrm{crit}},
\mathbf{v}_{\mathrm{crit}} \rangle = 0$,
$\|\mathbf{r}_{\mathrm{crit}} + (t - t_{\mathrm{crit}})\,\mathbf{v}_{\mathrm{crit}}\|^2 =
\|\mathbf{r}_{\mathrm{crit}}\|^2 + \|\mathbf{v}_{\mathrm{crit}}\|^2 (t - t_{\mathrm{crit}})^2$. -/
theorem norm_straightLineRelPos_sq
    {rCrit vCrit : Vec3} (horth : ⟪rCrit, vCrit⟫ = 0) (tCrit t : ℝ) :
    ‖rCrit + (t - tCrit) • vCrit‖ ^ 2 = ‖rCrit‖ ^ 2 + ‖vCrit‖ ^ 2 * (t - tCrit) ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, Real.norm_eq_abs]
  have habs : (|t - tCrit| * ‖vCrit‖) ^ 2 = ‖vCrit‖ ^ 2 * (t - tCrit) ^ 2 := by
    rw [mul_pow, sq_abs, mul_comm]
  rw [habs]
  ring

/-- Along straight-line orthogonal relative motion, $t_{\mathrm{crit}}$ is the global minimum of
the separation distance $t \mapsto \|\mathbf{r}_{\mathrm{crit}} +
(t - t_{\mathrm{crit}})\,\mathbf{v}_{\mathrm{crit}}\|$. -/
theorem norm_le_norm_straightLineRelPos
    {rCrit vCrit : Vec3} (horth : ⟪rCrit, vCrit⟫ = 0) (tCrit t : ℝ) :
    ‖rCrit‖ ≤ ‖rCrit + (t - tCrit) • vCrit‖ := by
  rw [← Real.sqrt_sq (norm_nonneg rCrit),
    ← Real.sqrt_sq (norm_nonneg (rCrit + (t - tCrit) • vCrit)),
    norm_straightLineRelPos_sq horth]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ‖vCrit‖, sq_nonneg (t - tCrit)]

/-- When the transverse relative velocity $\mathbf{v}_{\mathrm{crit}}$ is non-zero,
$t_{\mathrm{crit}}$ is the strict global minimum of straight-line separation distance. -/
theorem norm_lt_norm_straightLineRelPos
    {rCrit vCrit : Vec3} (horth : ⟪rCrit, vCrit⟫ = 0) (hv : vCrit ≠ 0)
    {tCrit t : ℝ} (ht : t ≠ tCrit) :
    ‖rCrit‖ < ‖rCrit + (t - tCrit) • vCrit‖ := by
  have hv_pos : 0 < ‖vCrit‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have ht_pos : 0 < (t - tCrit) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
  have hsq_lt : ‖rCrit‖ ^ 2 < ‖rCrit + (t - tCrit) • vCrit‖ ^ 2 := by
    rw [norm_straightLineRelPos_sq horth]
    linarith [mul_pos hv_pos ht_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

/-- Exact second-derivative curvature identity for general twice-differentiable relative
trajectories: if $\mathbf{r}_{\mathrm{rel}}$ has velocity $\mathbf{v}_{\mathrm{rel}}$ on a
neighbourhood of $t_{\mathrm{crit}}$ and acceleration $\mathbf{a}_{\mathrm{rel}}(t_{\mathrm{crit}})$
at $t_{\mathrm{crit}}$, then the second derivative of $t \mapsto \|\mathbf{r}_{\mathrm{rel}}(t)\|^2$
at $t_{\mathrm{crit}}$ equals $2(\|\mathbf{v}_{\mathrm{rel}}(t_{\mathrm{crit}})\|^2 +
\langle \mathbf{r}_{\mathrm{rel}}(t_{\mathrm{crit}}),
\mathbf{a}_{\mathrm{rel}}(t_{\mathrm{crit}}) \rangle)$. -/
theorem hasDerivAt_deriv_norm_relPos_sq
    {rRel vRel : ℝ → Vec3} {aCrit : Vec3} {tCrit : ℝ}
    (hr : ∀ᶠ t in 𝓝 tCrit, HasDerivAt rRel (vRel t) t)
    (hv : HasDerivAt vRel aCrit tCrit) :
    HasDerivAt (deriv (fun t ↦ ‖rRel t‖ ^ 2))
      (2 * (‖vRel tCrit‖ ^ 2 + ⟪rRel tCrit, aCrit⟫)) tCrit := by
  have hderiv_eq : deriv (fun t ↦ ‖rRel t‖ ^ 2) =ᶠ[𝓝 tCrit] fun t ↦ 2 * ⟪rRel t, vRel t⟫ := by
    filter_upwards [hr] with t ht
    exact (ht.norm_sq).deriv
  have hrCrit : HasDerivAt rRel (vRel tCrit) tCrit := hr.self_of_nhds
  have hinner : HasDerivAt (fun t ↦ 2 * ⟪rRel t, vRel t⟫)
      (2 * (⟪rRel tCrit, aCrit⟫ + ⟪vRel tCrit, vRel tCrit⟫)) tCrit :=
    (hrCrit.inner ℝ hv).const_mul 2
  rw [real_inner_self_eq_norm_sq, add_comm] at hinner
  exact hinner.congr_of_eventuallyEq hderiv_eq

/-- Exact minimum separation $d_{\min} = \sqrt{\rho_{\mathrm{KO}}^2 - v_\perp^2\,\mathrm{sep}^2}$
at the closest-approach turning point under the straight-line constant-velocity model when the
nearest collocation node is optimised to $d(t_k) = \rho_{\mathrm{KO}}$. -/
noncomputable def exactMinSep (ρKO vPerp sep : ℝ) : ℝ :=
  Real.sqrt (ρKO ^ 2 - vPerp ^ 2 * sep ^ 2)

theorem exactMinSep_def (ρKO vPerp sep : ℝ) :
    exactMinSep ρKO vPerp sep = Real.sqrt (ρKO ^ 2 - vPerp ^ 2 * sep ^ 2) := rfl

@[simp, grind =]
theorem exactMinSep_zero_sep {ρKO : ℝ} (hρ : 0 ≤ ρKO) (vPerp : ℝ) :
    exactMinSep ρKO vPerp 0 = ρKO := by
  simp [exactMinSep, Real.sqrt_sq hρ]

theorem exactMinSep_nonneg (ρKO vPerp sep : ℝ) :
    0 ≤ exactMinSep ρKO vPerp sep :=
  Real.sqrt_nonneg _

/-- Exact inter-node keep-out violation
$\mathrm{violation}_{\mathrm{exact}} = \rho_{\mathrm{KO}} - d_{\min}$ under the straight-line
closest-approach model. -/
noncomputable def exactKeepOutViolation (ρKO vPerp sep : ℝ) : ℝ :=
  ρKO - exactMinSep ρKO vPerp sep

theorem exactKeepOutViolation_def (ρKO vPerp sep : ℝ) :
    exactKeepOutViolation ρKO vPerp sep = ρKO - exactMinSep ρKO vPerp sep := rfl

@[simp, grind =]
theorem exactKeepOutViolation_zero_sep {ρKO : ℝ} (hρ : 0 ≤ ρKO) (vPerp : ℝ) :
    exactKeepOutViolation ρKO vPerp 0 = 0 := by
  simp [exactKeepOutViolation, hρ]

/-- First-order Taylor predicted keep-out violation
$\mathrm{violation}_{\mathrm{pred}} = v_\perp^2\,\mathrm{sep}^2 / (2 \rho_{\mathrm{KO}})$. -/
noncomputable def predictedKeepOutViolation (ρKO vPerp sep : ℝ) : ℝ :=
  vPerp ^ 2 * sep ^ 2 / (2 * ρKO)

theorem predictedKeepOutViolation_def (ρKO vPerp sep : ℝ) :
    predictedKeepOutViolation ρKO vPerp sep = vPerp ^ 2 * sep ^ 2 / (2 * ρKO) := rfl

@[simp, grind =]
theorem predictedKeepOutViolation_zero_sep (ρKO vPerp : ℝ) :
    predictedKeepOutViolation ρKO vPerp 0 = 0 := by
  simp [predictedKeepOutViolation]

/-- Exact node-boundary recovery: if the closest collocation node $t_k$ lies on the keep-out
boundary $\rho_{\mathrm{KO}}^2 = d_{\min}^2 + v_\perp^2 (t_k - t_{\mathrm{crit}})^2$ with
$|t_k - t_{\mathrm{crit}}| = \mathrm{sep}$, $d_{\min} \ge 0$, and $\rho_{\mathrm{KO}} \ge 0$, then
$v_\perp^2\,\mathrm{sep}^2 \le \rho_{\mathrm{KO}}^2$, $d_{\min} = \mathrm{exactMinSep}$,
$\rho_{\mathrm{KO}} - d_{\min} = \mathrm{exactKeepOutViolation}$, and
$d_{\min} \le \rho_{\mathrm{KO}}$. -/
theorem exactMinSep_eq_of_node_boundary
    {ρKO dMin vPerp tk tCrit sep : ℝ}
    (hdMin : 0 ≤ dMin) (hρ : 0 ≤ ρKO)
    (hrel : ρKO ^ 2 = dMin ^ 2 + vPerp ^ 2 * (tk - tCrit) ^ 2)
    (hsep : |tk - tCrit| = sep) :
    vPerp ^ 2 * sep ^ 2 ≤ ρKO ^ 2 ∧
      dMin = exactMinSep ρKO vPerp sep ∧
      ρKO - dMin = exactKeepOutViolation ρKO vPerp sep ∧
      dMin ≤ ρKO := by
  have hsep_sq : (tk - tCrit) ^ 2 = sep ^ 2 := by
    rw [← hsep, sq_abs]
  have hd_sq : dMin ^ 2 = ρKO ^ 2 - vPerp ^ 2 * sep ^ 2 := by
    rw [hsep_sq] at hrel
    linarith
  have hbound : vPerp ^ 2 * sep ^ 2 ≤ ρKO ^ 2 := by
    linarith [sq_nonneg dMin]
  have hd_eq : dMin = exactMinSep ρKO vPerp sep := by
    rw [exactMinSep_def, ← hd_sq, Real.sqrt_sq hdMin]
  have hd_le_ρ : dMin ≤ ρKO := by
    rw [← Real.sqrt_sq hdMin, ← Real.sqrt_sq hρ]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg vPerp, sq_nonneg sep]
  exact ⟨hbound, hd_eq, by rw [exactKeepOutViolation_def, hd_eq], hd_le_ρ⟩

/-- Conjugate rationalization identity: for $\rho_{\mathrm{KO}} > 0$ and
$v_\perp^2\,\mathrm{sep}^2 \le \rho_{\mathrm{KO}}^2$,
$\rho_{\mathrm{KO}} - \sqrt{\rho_{\mathrm{KO}}^2 - v_\perp^2\,\mathrm{sep}^2} =
v_\perp^2\,\mathrm{sep}^2 / (\rho_{\mathrm{KO}} + d_{\min})$. -/
theorem exactKeepOutViolation_eq_div
    {ρKO vPerp sep : ℝ} (hρ : 0 < ρKO) (hle : vPerp ^ 2 * sep ^ 2 ≤ ρKO ^ 2) :
    exactKeepOutViolation ρKO vPerp sep =
      vPerp ^ 2 * sep ^ 2 / (ρKO + exactMinSep ρKO vPerp sep) := by
  have hsub_nonneg : 0 ≤ ρKO ^ 2 - vPerp ^ 2 * sep ^ 2 := sub_nonneg.mpr hle
  have hs_nonneg : 0 ≤ exactMinSep ρKO vPerp sep := exactMinSep_nonneg ρKO vPerp sep
  have hdenom_pos : 0 < ρKO + exactMinSep ρKO vPerp sep := by linarith
  have hs_sq : exactMinSep ρKO vPerp sep ^ 2 = ρKO ^ 2 - vPerp ^ 2 * sep ^ 2 :=
    Real.sq_sqrt hsub_nonneg
  rw [eq_div_iff hdenom_pos.ne', exactKeepOutViolation_def]
  calc
    (ρKO - exactMinSep ρKO vPerp sep) * (ρKO + exactMinSep ρKO vPerp sep)
      = ρKO ^ 2 - exactMinSep ρKO vPerp sep ^ 2 := by ring
    _ = vPerp ^ 2 * sep ^ 2 := by rw [hs_sq]; ring

/-- Global lower-bound property: whenever $\rho_{\mathrm{KO}} > 0$ and
$v_\perp^2\,\mathrm{sep}^2 \le \rho_{\mathrm{KO}}^2$, the first-order Taylor formula
`predictedKeepOutViolation` is nonnegative and never overestimates the exact straight-line
keep-out violation (`0 ≤ predictedKeepOutViolation ≤ exactKeepOutViolation`). -/
theorem predictedKeepOutViolation_le_exactKeepOutViolation
    {ρKO vPerp sep : ℝ} (hρ : 0 < ρKO) (hle : vPerp ^ 2 * sep ^ 2 ≤ ρKO ^ 2) :
    0 ≤ predictedKeepOutViolation ρKO vPerp sep ∧
      predictedKeepOutViolation ρKO vPerp sep ≤ exactKeepOutViolation ρKO vPerp sep := by
  have hnum_nonneg : 0 ≤ vPerp ^ 2 * sep ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpred_nonneg : 0 ≤ predictedKeepOutViolation ρKO vPerp sep := by
    rw [predictedKeepOutViolation_def]
    exact div_nonneg hnum_nonneg (by positivity)
  refine ⟨hpred_nonneg, ?_⟩
  have hs_le : exactMinSep ρKO vPerp sep ≤ ρKO := by
    rw [exactMinSep_def]
    exact Real.sqrt_le_iff.mpr ⟨hρ.le, by linarith⟩
  have hdenom_pos : 0 < ρKO + exactMinSep ρKO vPerp sep :=
    add_pos_of_pos_of_nonneg hρ (exactMinSep_nonneg _ _ _)
  have hdenom_le : ρKO + exactMinSep ρKO vPerp sep ≤ 2 * ρKO := by linarith
  rw [predictedKeepOutViolation_def, exactKeepOutViolation_eq_div hρ hle]
  exact div_le_div_of_nonneg_left hnum_nonneg hdenom_pos hdenom_le

/-- Sharp quartic Taylor remainder bound: for $\rho_{\mathrm{KO}} > 0$ and
$v_\perp^2\,\mathrm{sep}^2 \le \rho_{\mathrm{KO}}^2$,
$0 \le \mathrm{exactKeepOutViolation} - \mathrm{predictedKeepOutViolation} \le
v_\perp^4\,\mathrm{sep}^4 / (2 \rho_{\mathrm{KO}}^3)$. -/
theorem exactKeepOutViolation_sub_predictedKeepOutViolation_le
    {ρKO vPerp sep : ℝ} (hρ : 0 < ρKO) (hle : vPerp ^ 2 * sep ^ 2 ≤ ρKO ^ 2) :
    exactKeepOutViolation ρKO vPerp sep - predictedKeepOutViolation ρKO vPerp sep ≤
      vPerp ^ 4 * sep ^ 4 / (2 * ρKO ^ 3) := by
  set s := exactMinSep ρKO vPerp sep
  set x := vPerp ^ 2 * sep ^ 2
  have hs_nonneg : 0 ≤ s := exactMinSep_nonneg ρKO vPerp sep
  have hs_sq : s ^ 2 = ρKO ^ 2 - x := Real.sq_sqrt (sub_nonneg.mpr hle)
  have hdenom_pos : 0 < ρKO + s := by linarith
  have hident :
      exactKeepOutViolation ρKO vPerp sep - predictedKeepOutViolation ρKO vPerp sep =
        x ^ 2 / (2 * ρKO * (ρKO + s) ^ 2) := by
    rw [exactKeepOutViolation_eq_div hρ hle, predictedKeepOutViolation_def]
    change x / (ρKO + s) - x / (2 * ρKO) = x ^ 2 / (2 * ρKO * (ρKO + s) ^ 2)
    have hρ_ne : ρKO ≠ 0 := hρ.ne'
    have hd_ne : ρKO + s ≠ 0 := hdenom_pos.ne'
    have hdiff_s : ρKO - s = x / (ρKO + s) := by
      rw [eq_div_iff hd_ne]
      calc
        (ρKO - s) * (ρKO + s) = ρKO ^ 2 - s ^ 2 := by ring
        _ = x := by rw [hs_sq]; ring
    calc
      x / (ρKO + s) - x / (2 * ρKO)
        = x * (ρKO - s) / (2 * ρKO * (ρKO + s)) := by
            field_simp [hρ_ne, hd_ne]
            ring
      _ = x * (x / (ρKO + s)) / (2 * ρKO * (ρKO + s)) := by rw [hdiff_s]
      _ = x ^ 2 / (2 * ρKO * (ρKO + s) ^ 2) := by
            field_simp [hρ_ne, hd_ne]
  have hx2 : x ^ 2 = vPerp ^ 4 * sep ^ 4 := by
    dsimp [x]
    ring
  rw [hident, hx2]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hsq_ge : ρKO ^ 2 ≤ (ρKO + s) ^ 2 := by nlinarith
  nlinarith [hρ]

/-- First-order Taylor asymptotic equivalence: for $\rho_{\mathrm{KO}} > 0$ and $v_\perp \neq 0$,
the ratio `exactKeepOutViolation / predictedKeepOutViolation` converges to $1$ as
$\mathrm{sep} \to 0$ with $\mathrm{sep} \neq 0$. -/
theorem tendsto_exactKeepOutViolation_div_predictedKeepOutViolation
    {ρKO vPerp : ℝ} (hρ : 0 < ρKO) (hv : vPerp ≠ 0) :
    Tendsto
      (fun sep ↦ exactKeepOutViolation ρKO vPerp sep / predictedKeepOutViolation ρKO vPerp sep)
      (𝓝[≠] 0) (𝓝 1) := by
  have hv_pos : 0 < |vPerp| := abs_pos.mpr hv
  have hδ : 0 < ρKO / |vPerp| := div_pos hρ hv_pos
  -- Near `sep = 0` (`0 < |sep| < ρKO / |vPerp|`), the ratio simplifies to `2 ρKO / (ρKO + d_min)`.
  have heq :
      (fun sep ↦ exactKeepOutViolation ρKO vPerp sep / predictedKeepOutViolation ρKO vPerp sep)
        =ᶠ[𝓝[≠] 0]
      (fun sep ↦ 2 * ρKO / (ρKO + exactMinSep ρKO vPerp sep)) := by
    change ∀ᶠ sep in 𝓝[≠] 0,
      exactKeepOutViolation ρKO vPerp sep / predictedKeepOutViolation ρKO vPerp sep =
        2 * ρKO / (ρKO + exactMinSep ρKO vPerp sep)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ρKO / |vPerp|, hδ, fun sep hdist hsep_ne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    have hmul_le : |vPerp| * |sep| ≤ ρKO := by
      have hlt := (mul_lt_mul_of_pos_left hdist hv_pos)
      rw [mul_div_cancel₀ _ hv_pos.ne'] at hlt
      exact hlt.le
    have hsq_le : vPerp ^ 2 * sep ^ 2 ≤ ρKO ^ 2 := by
      have h1 : (|vPerp| * |sep|) ^ 2 ≤ ρKO ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul_le 2
      simpa [mul_pow, sq_abs] using h1
    have hsep_ne' : sep ≠ 0 := hsep_ne
    have hx_ne : vPerp ^ 2 * sep ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hsep_ne')
    have hd_ne : ρKO + exactMinSep ρKO vPerp sep ≠ 0 :=
      (add_pos_of_pos_of_nonneg hρ (exactMinSep_nonneg _ _ _)).ne'
    rw [exactKeepOutViolation_eq_div hρ hsq_le, predictedKeepOutViolation_def]
    field_simp [hx_ne, hd_ne, hρ.ne', hv, hsep_ne']
  -- By continuity of `exactMinSep` at `sep = 0`, `2 ρKO / (ρKO + exactMinSep)` tends to `1`.
  have hcont_min : Continuous (fun sep : ℝ ↦ exactMinSep ρKO vPerp sep) := by
    unfold exactMinSep
    exact Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
  have hcont_denom : ContinuousAt (fun sep : ℝ ↦ ρKO + exactMinSep ρKO vPerp sep) 0 :=
    continuousAt_const.add hcont_min.continuousAt
  have hdenom_zero : ρKO + exactMinSep ρKO vPerp 0 = 2 * ρKO := by
    rw [exactMinSep_zero_sep hρ.le, two_mul]
  have hlim_nhds :
      Tendsto (fun sep ↦ 2 * ρKO / (ρKO + exactMinSep ρKO vPerp sep)) (𝓝 0) (𝓝 1) := by
    have hne : ρKO + exactMinSep ρKO vPerp 0 ≠ 0 := by rw [hdenom_zero]; positivity
    have ht : Tendsto (fun sep ↦ 2 * ρKO / (ρKO + exactMinSep ρKO vPerp sep))
        (𝓝 0) (𝓝 (2 * ρKO / (ρKO + exactMinSep ρKO vPerp 0))) :=
      tendsto_const_nhds.div hcont_denom.tendsto hne
    rwa [hdenom_zero, div_self (by positivity)] at ht
  exact (hlim_nhds.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Strict monotonicity in node temporal separation `sep`: for $\rho_{\mathrm{KO}} > 0$,
$v_\perp > 0$, and $0 \le s_1 < s_2$ with $v_\perp s_2 \le \rho_{\mathrm{KO}}$, larger temporal
distance from $t_{\mathrm{critical}}$ yields a strictly smaller turning-point separation $d_{\min}$
and strictly larger exact and predicted keep-out violations. -/
theorem exactMinSep_strictAnti_and_keepOutViolation_strictMono
    {ρKO vPerp s1 s2 : ℝ}
    (hρ : 0 < ρKO) (hv : 0 < vPerp)
    (hs1 : 0 ≤ s1) (hs : s1 < s2) (hs2_bound : vPerp * s2 ≤ ρKO) :
    exactMinSep ρKO vPerp s2 < exactMinSep ρKO vPerp s1 ∧
      exactKeepOutViolation ρKO vPerp s1 < exactKeepOutViolation ρKO vPerp s2 ∧
      predictedKeepOutViolation ρKO vPerp s1 < predictedKeepOutViolation ρKO vPerp s2 := by
  have hs2_pos : 0 < s2 := lt_of_le_of_lt hs1 hs
  have hs_sq_lt : s1 ^ 2 < s2 ^ 2 := pow_lt_pow_left₀ hs hs1 two_ne_zero
  have hv_sq_pos : 0 < vPerp ^ 2 := sq_pos_of_pos hv
  have hprod_lt : vPerp ^ 2 * s1 ^ 2 < vPerp ^ 2 * s2 ^ 2 :=
    mul_lt_mul_of_pos_left hs_sq_lt hv_sq_pos
  have hs2_sq_bound : vPerp ^ 2 * s2 ^ 2 ≤ ρKO ^ 2 := by
    have h1 : (vPerp * s2) ^ 2 ≤ ρKO ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hv.le hs2_pos.le) hs2_bound 2
    simpa [mul_pow] using h1
  have hrad_nonneg : 0 ≤ ρKO ^ 2 - vPerp ^ 2 * s2 ^ 2 := sub_nonneg.mpr hs2_sq_bound
  have hrad_lt : ρKO ^ 2 - vPerp ^ 2 * s2 ^ 2 < ρKO ^ 2 - vPerp ^ 2 * s1 ^ 2 := by linarith
  have hmin_lt : exactMinSep ρKO vPerp s2 < exactMinSep ρKO vPerp s1 :=
    Real.sqrt_lt_sqrt hrad_nonneg hrad_lt
  have hexact_lt : exactKeepOutViolation ρKO vPerp s1 < exactKeepOutViolation ρKO vPerp s2 := by
    rw [exactKeepOutViolation_def, exactKeepOutViolation_def]
    linarith
  have hpred_lt :
      predictedKeepOutViolation ρKO vPerp s1 < predictedKeepOutViolation ρKO vPerp s2 := by
    rw [predictedKeepOutViolation_def, predictedKeepOutViolation_def]
    exact div_lt_div_of_pos_right hprod_lt (by positivity)
  exact ⟨hmin_lt, hexact_lt, hpred_lt⟩

end Papers.arxiv_2610_12827
