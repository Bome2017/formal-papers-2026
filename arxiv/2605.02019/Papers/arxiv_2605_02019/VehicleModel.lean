module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anja Hellander, Daniel Axehill,
   "Multi-Agent Motion Planning for Simultaneous Arrival using Time-Reversed Search and
   Distributed Optimal Control", arXiv:2605.02019, https://arxiv.org/abs/2605.02019. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02019.SimultaneousOptimality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kinematic Bicycle Vehicle Model and Multi-Agent Instantiation

Formalizes the 7-state kinematic bicycle vehicle dynamics and quadratic running cost from
Section V.A (`numerical.tex:7-32`) of Hellander and Axehill (`arXiv:2605.02019`), proves rest
equilibrium and strictly positive waiting cost (`l(x, 0) ≥ 1 > 0`), and constructs a
non-degenerate 2-agent simultaneous-arrival MAMP witness on the kinematic bicycle dynamics.

## Main declarations

- `kinematicBicycleDynamics`, `kinematicBicycleRunningCost`, `kinematicBicycleAgent`:
  7-state kinematic bicycle ODE `f(x, u) = [v cos θ, v sin θ, v tan α / L, ω, u_ω, a, u_a]^T`
  and running cost `l(x, u) = 1 + (1 / 2) (α² + 10 ω² + a² + ‖u‖²)`.
- `kinematicBicycleDynamics_eq_zero_of_rest`: equilibrium-at-rest theorem (`f(x, 0) = 0`
  whenever `ω = v = a = 0`), satisfying the rest requirement of Algorithm 2 (Theorem 1).
- `kinematicBicycleRunningCost_ge_one`, `kinematicBicycle_not_zero_wait_cost`: strictly positive
  waiting cost `l(x, 0) ≥ 1 > 0` for every state `x`, demonstrating why Theorem 3 (`c_wait = 0`)
  does not apply whereas Theorem 4 (constant positive resting cost `c_wait = 1`) does.
- `kinematicBicycle_straightCruise_hasDerivAt`: closed-form analytic constant-velocity trajectory
  for zero steering and acceleration.
- `twoAgentKinematicBicycleProblem`, `twoAgentKinematicBicycle_alg2_witness`: non-degenerate
  2-agent `MampProblem 2` on the 7-state kinematic bicycle dynamics with unequal backward arrival
  times `t_{f, 0} = 1` and `t_{f, 1} = 2`, verified backward-feasible, padded via Algorithm 2,
  and evaluated for exact total cost.

## Source correspondence

Section V.A (`numerical.tex`, lines 7–32):
- Kinematic bicycle dynamics `(12)` (`numerical.tex:10-23`): `kinematicBicycleDynamics`,
  `kinematicBicycleDynamics_eq_zero_of_rest`, `kinematicBicycle_straightCruise_hasDerivAt`.
- Running cost `(13)` (`numerical.tex:25-28`): `kinematicBicycleRunningCost`,
  `kinematicBicycleRunningCost_ge_one`, `kinematicBicycle_not_zero_wait_cost`.
- Multi-agent simultaneous-arrival instantiation (`numerical.tex:34-40`):
  `kinematicBicycleAgent`, `twoAgentKinematicBicycleProblem`,
  `twoAgentKinematicBicycle_alg2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set
open scoped InnerProductSpace BigOperators

/-! ### 1. 7-State Kinematic Bicycle Dynamics and Quadratic Running Cost -/

section KinematicBicycle

/-- 7-state kinematic bicycle vehicle dynamics (`numerical.tex:11-21`):
for state `x = [x_pos, y_pos, θ, α, ω, v, a]^T`, control `u = [u_ω, u_a]^T`, and wheelbase `L`,
`f(x, u) = [v cos θ, v sin θ, v tan α / L, ω, u_ω, a, u_a]^T`. -/
noncomputable def kinematicBicycleDynamics (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 7) :=
  !₂[x 5 * Real.cos (x 2),
     x 5 * Real.sin (x 2),
     x 5 * Real.tan (x 3) / L,
     x 4,
     u 0,
     x 6,
     u 1]

lemma kinematicBicycleDynamics_def (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleDynamics L x u =
      !₂[x 5 * Real.cos (x 2),
         x 5 * Real.sin (x 2),
         x 5 * Real.tan (x 3) / L,
         x 4,
         u 0,
         x 6,
         u 1] :=
  rfl

@[simp, grind =]
lemma kinematicBicycleDynamics_apply (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleDynamics L x u =
      !₂[x 5 * Real.cos (x 2),
         x 5 * Real.sin (x 2),
         x 5 * Real.tan (x 3) / L,
         x 4,
         u 0,
         x 6,
         u 1] :=
  rfl

/-- Running cost for the kinematic bicycle model (`numerical.tex:27`):
`l(x, u) = 1 + (1 / 2) * (α² + 10 ω² + a² + ‖u‖²)`. -/
noncomputable def kinematicBicycleRunningCost
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 2) * (x 3 ^ 2 + 10 * x 4 ^ 2 + x 6 ^ 2 + ‖u‖ ^ 2)

lemma kinematicBicycleRunningCost_def
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleRunningCost x u =
      1 + (1 / 2) * (x 3 ^ 2 + 10 * x 4 ^ 2 + x 6 ^ 2 + ‖u‖ ^ 2) :=
  rfl

@[simp, grind =]
lemma kinematicBicycleRunningCost_apply
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) :
    kinematicBicycleRunningCost x u =
      1 + (1 / 2) * (x 3 ^ 2 + 10 * x 4 ^ 2 + x 6 ^ 2 + ‖u‖ ^ 2) :=
  rfl

/-- **Equilibrium-at-rest property**: any state `x` with zero steering rate (`x 4 = 0`), zero
velocity (`x 5 = 0`), and zero acceleration (`x 6 = 0`) is an equilibrium under zero input `u = 0`.
-/
theorem kinematicBicycleDynamics_eq_zero_of_rest (L : ℝ) (x : EuclideanSpace ℝ (Fin 7))
    (hω : x 4 = 0) (hv : x 5 = 0) (ha : x 6 = 0) :
    kinematicBicycleDynamics L x 0 = 0 := by
  ext k
  fin_cases k <;> simp [hω, hv, ha]

/-- The kinematic bicycle running cost is uniformly bounded below by `1`. -/
theorem kinematicBicycleRunningCost_ge_one
    (x : EuclideanSpace ℝ (Fin 7)) (u : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ kinematicBicycleRunningCost x u := by
  rw [kinematicBicycleRunningCost_def]
  have h1 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 10 * x 4 ^ 2 := by positivity
  have h3 : 0 ≤ x 6 ^ 2 := sq_nonneg _
  have h4 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  linarith

/-- At zero control `u = 0`, the kinematic bicycle waiting cost is strictly positive for every
state `x` (`l(x, 0) ≥ 1 > 0`). Thus Theorem 3 (`c_wait = 0`) does not apply, whereas Theorem 4
applies because `l(x_{s,i}, 0) = 1` is constant across all resting initial states with
`α = ω = a = 0`. -/
theorem kinematicBicycle_not_zero_wait_cost (x : EuclideanSpace ℝ (Fin 7)) :
    kinematicBicycleRunningCost x 0 ≠ 0 := by
  have h := kinematicBicycleRunningCost_ge_one x 0
  linarith

/-- At a resting state with zero steering angle (`α = 0`), steering rate (`ω = 0`), and
acceleration (`a = 0`), the zero-control running cost equals `1`. -/
theorem kinematicBicycleRunningCost_rest_eq_one (x : EuclideanSpace ℝ (Fin 7))
    (hα : x 3 = 0) (hω : x 4 = 0) (ha : x 6 = 0) :
    kinematicBicycleRunningCost x 0 = 1 := by
  simp [hα, hω, ha]

/-- `AgentDynamics` instance for the 7-state kinematic bicycle model (`numerical.tex:10-28`). -/
noncomputable def kinematicBicycleAgent (L : ℝ)
    (U_set : Set (EuclideanSpace ℝ (Fin 2)))
    (footprint : EuclideanSpace ℝ (Fin 7) → Set Workspace2D) : AgentDynamics 7 2 where
  f := kinematicBicycleDynamics L
  controlSet := U_set
  footprint := footprint
  runningCost := kinematicBicycleRunningCost

/-- Analytic straight-line constant-velocity trajectory `x(t) = [x₀ + v₀ t, y₀, 0, 0, 0, v₀, 0]^T`
under zero control `u(t) = 0`. -/
noncomputable def straightCruiseTraj (x₀ y₀ v₀ t : ℝ) : EuclideanSpace ℝ (Fin 7) :=
  !₂[x₀ + v₀ * t, y₀, 0, 0, 0, v₀, 0]

/-- Exact ODE verification for `straightCruiseTraj` under `kinematicBicycleDynamics L · 0`. -/
theorem kinematicBicycle_straightCruise_hasDerivAt (L x₀ y₀ v₀ t : ℝ) :
    HasDerivAt (straightCruiseTraj x₀ y₀ v₀)
      (kinematicBicycleDynamics L (straightCruiseTraj x₀ y₀ v₀ t) 0) t := by
  have hf_eq : kinematicBicycleDynamics L (straightCruiseTraj x₀ y₀ v₀ t) 0 =
      !₂[v₀, 0, 0, 0, 0, 0, 0] := by
    ext k
    fin_cases k <;> simp [straightCruiseTraj]
  rw [hf_eq]
  have hcurve : straightCruiseTraj x₀ y₀ v₀ =
      fun s : ℝ ↦ !₂[x₀, y₀, 0, 0, 0, v₀, 0] + s • !₂[v₀, 0, 0, 0, 0, 0, 0] := by
    ext s k
    fin_cases k <;> simp [straightCruiseTraj]; ring
  rw [hcurve, hasDerivAt_iff_hasFDerivAt]
  convert (((ContinuousLinearMap.id ℝ ℝ).smulRight
    (!₂[v₀, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7))).hasFDerivAt.const_add
    (!₂[x₀, y₀, 0, 0, 0, v₀, 0] : EuclideanSpace ℝ (Fin 7))) using 1
  <;> · ext x; simp

end KinematicBicycle

/-! ### 2. Non-Degenerate Two-Agent Kinematic Bicycle Simultaneous-Arrival Witness -/

section KinematicBicycleWitness

/-- Axis-aligned rectangular planar footprint around the vehicle position `(x₀, y₀)`. -/
noncomputable def bicycleBoxFootprint (x : EuclideanSpace ℝ (Fin 7)) : Set Workspace2D :=
  {q | |q 0 - x 0| ≤ 1 ∧ |q 1 - x 1| ≤ 1 / 2}

private lemma mem_bicycleBoxFootprint_iff (x : EuclideanSpace ℝ (Fin 7)) (q : Workspace2D) :
    q ∈ bicycleBoxFootprint x ↔ |q 0 - x 0| ≤ 1 ∧ |q 1 - x 1| ≤ 1 / 2 :=
  Iff.rfl

/-- Box control constraint set `|u_ω| ≤ 1, |u_a| ≤ 60` for the kinematic bicycle inputs. -/
noncomputable def bicycleControlBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | |u 0| ≤ 1 ∧ |u 1| ≤ 60}

/-- Two-agent planar simultaneous-arrival MAMP instance using the 7-state kinematic bicycle
model (`L = 2`) in an obstacle-free `20 × 20` workspace:
- Agent 0 moves from rest at `(-2, 2)` to rest at `(-1, 2)` (`t_{f, 0} = 1`),
- Agent 1 moves from rest at `(0, -2)` to rest at `(-2, -2)` (`t_{f, 1} = 2`). -/
noncomputable def twoAgentKinematicBicycleProblem : MampProblem 2 where
  workspace := {q | |q 0| ≤ 10 ∧ |q 1| ≤ 10}
  obstacle := ∅
  obstacle_subset := Set.empty_subset _
  stateDim := fun _ ↦ 7
  controlDim := fun _ ↦ 2
  agent := fun _ ↦ kinematicBicycleAgent 2 bicycleControlBox bicycleBoxFootprint
  initState := fun i ↦
    if i = 0 then !₂[-2, 2, 0, 0, 0, 0, 0] else !₂[0, -2, 0, 0, 0, 0, 0]
  goalState := fun i ↦
    if i = 0 then !₂[-1, 2, 0, 0, 0, 0, 0] else !₂[-2, -2, 0, 0, 0, 0, 0]

private lemma twoAgentKinematicBicycleProblem_agent (i : Fin 2) :
    twoAgentKinematicBicycleProblem.agent i =
      kinematicBicycleAgent 2 bicycleControlBox bicycleBoxFootprint :=
  rfl

private lemma twoAgentKinematicBicycleProblem_initState (i : Fin 2) :
    twoAgentKinematicBicycleProblem.initState i =
      if i = 0 then !₂[-2, 2, 0, 0, 0, 0, 0] else !₂[0, -2, 0, 0, 0, 0, 0] :=
  rfl

private lemma twoAgentKinematicBicycleProblem_goalState (i : Fin 2) :
    twoAgentKinematicBicycleProblem.goalState i =
      if i = 0 then !₂[-1, 2, 0, 0, 0, 0, 0] else !₂[-2, -2, 0, 0, 0, 0, 0] :=
  rfl

/-- Quintic smooth-step position profile `10 s³ - 15 s⁴ + 6 s⁵` on `[0, 1]`. -/
def polyPos (s : ℝ) : ℝ := 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

/-- Derivative `30 s² (1 - s)²` of `polyPos`. -/
def polyVel (s : ℝ) : ℝ := 30 * s ^ 2 * (1 - s) ^ 2

/-- Second derivative `-60 s (1 - s) (1 - 2 s)` of `polyPos`. -/
def polyAcc (s : ℝ) : ℝ := -60 * s * (1 - s) * (1 - 2 * s)

/-- Third derivative `-60 (1 - 6 s + 6 s²)` of `polyPos`. -/
def polyJerk (s : ℝ) : ℝ := -60 * (1 - 6 * s + 6 * s ^ 2)

private lemma hasDerivAt_pow_two (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
  have h := (hasDerivAt_id s).mul (hasDerivAt_id s)
  simp only [id_eq] at h
  have heq : (id * id : ℝ → ℝ) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ (sq x).symm
  have hval : (1 : ℝ) * s + s * 1 = 2 * s := by ring
  rwa [heq, hval] at h

private lemma hasDerivAt_pow_three (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * s ^ 2) s := by
  have h := (hasDerivAt_pow_two s).mul (hasDerivAt_id s)
  simp only [id_eq] at h
  have heq : ((fun x : ℝ ↦ x ^ 2) * id : ℝ → ℝ) = fun x : ℝ ↦ x ^ 3 :=
    funext fun x ↦ by dsimp; ring
  have hval : 2 * s * s + s ^ 2 * 1 = 3 * s ^ 2 := by ring
  rwa [heq, hval] at h

private lemma hasDerivAt_pow_four (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * s ^ 3) s := by
  have h := (hasDerivAt_pow_three s).mul (hasDerivAt_id s)
  simp only [id_eq] at h
  have heq : ((fun x : ℝ ↦ x ^ 3) * id : ℝ → ℝ) = fun x : ℝ ↦ x ^ 4 :=
    funext fun x ↦ by dsimp; ring
  have hval : 3 * s ^ 2 * s + s ^ 3 * 1 = 4 * s ^ 3 := by ring
  rwa [heq, hval] at h

private lemma hasDerivAt_pow_five (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * s ^ 4) s := by
  have h := (hasDerivAt_pow_four s).mul (hasDerivAt_id s)
  simp only [id_eq] at h
  have heq : ((fun x : ℝ ↦ x ^ 4) * id : ℝ → ℝ) = fun x : ℝ ↦ x ^ 5 :=
    funext fun x ↦ by dsimp; ring
  have hval : 4 * s ^ 3 * s + s ^ 4 * 1 = 5 * s ^ 4 := by ring
  rwa [heq, hval] at h

private lemma polyPos_hasDerivAt (s : ℝ) : HasDerivAt polyPos (polyVel s) s := by
  unfold polyPos polyVel
  have h3 := (hasDerivAt_pow_three s).const_mul (10 : ℝ)
  have h4 := (hasDerivAt_pow_four s).const_mul (15 : ℝ)
  have h5 := (hasDerivAt_pow_five s).const_mul (6 : ℝ)
  have hsum := (h3.sub h4).add h5
  have hval : 10 * (3 * s ^ 2) - 15 * (4 * s ^ 3) + 6 * (5 * s ^ 4) =
      30 * s ^ 2 * (1 - s) ^ 2 := by ring
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |> fun h ↦ by
    rwa [hval] at h

private lemma polyVel_hasDerivAt (s : ℝ) : HasDerivAt polyVel (-polyAcc s) s := by
  have heq : polyVel = fun r : ℝ ↦ 30 * r ^ 2 - 60 * r ^ 3 + 30 * r ^ 4 := by
    ext r; unfold polyVel; ring
  rw [heq]; unfold polyAcc
  have h2 := (hasDerivAt_pow_two s).const_mul (30 : ℝ)
  have h3 := (hasDerivAt_pow_three s).const_mul (60 : ℝ)
  have h4 := (hasDerivAt_pow_four s).const_mul (30 : ℝ)
  have hsum := (h2.sub h3).add h4
  have hval : 30 * (2 * s) - 60 * (3 * s ^ 2) + 30 * (4 * s ^ 3) =
      -(-60 * s * (1 - s) * (1 - 2 * s)) := by ring
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |> fun h ↦ by
    rwa [hval] at h

private lemma polyAcc_hasDerivAt (s : ℝ) : HasDerivAt polyAcc (polyJerk s) s := by
  have heq : polyAcc = fun r : ℝ ↦ -60 * r + 180 * r ^ 2 - 120 * r ^ 3 := by
    ext r; unfold polyAcc; ring
  rw [heq]; unfold polyJerk
  have h1 := (hasDerivAt_id s).const_mul (-60 : ℝ)
  have h2 := (hasDerivAt_pow_two s).const_mul (180 : ℝ)
  have h3 := (hasDerivAt_pow_three s).const_mul (120 : ℝ)
  have hsum := (h1.add h2).sub h3
  have hval : -60 * (1 : ℝ) + 180 * (2 * s) - 120 * (3 * s ^ 2) =
      -60 * (1 - 6 * s + 6 * s ^ 2) := by ring
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |> fun h ↦ by
    rwa [hval] at h

private lemma polyPos_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ polyPos s ∧ polyPos s ≤ 1 := by
  have h1 : polyPos s = s ^ 3 * (6 * (s - 1) ^ 2 + 4 - 3 * s) := by unfold polyPos; ring
  have h2 : 1 - polyPos s = (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by unfold polyPos; ring
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have h1s3 : 0 ≤ (1 - s) ^ 3 := pow_nonneg (sub_nonneg.mpr hs1) 3
  have ha : 0 ≤ 6 * (s - 1) ^ 2 + 4 - 3 * s := by nlinarith [sq_nonneg (s - 1)]
  have hb : 0 ≤ 1 + 3 * s + 6 * s ^ 2 := by positivity
  exact ⟨h1 ▸ mul_nonneg hs3 ha, sub_nonneg.mp (h2 ▸ mul_nonneg h1s3 hb)⟩

private lemma polyJerk_abs_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |polyJerk s| ≤ 60 := by
  unfold polyJerk
  rw [abs_le]
  have hprod : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
  have hprod_ub : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  constructor <;> nlinarith

/-- Backward rest-to-rest trajectories for `twoAgentKinematicBicycleProblem`. -/
noncomputable def bicycleBackTraj (i : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 7) :=
  if i = 0 then !₂[-1 - polyPos s, 2, 0, 0, 0, polyVel s, polyAcc s]
  else !₂[-2 + 2 * polyPos (s / 2), -2, 0, 0, 0, -polyVel (s / 2), -(1 / 2) * polyAcc (s / 2)]

/-- Backward acceleration inputs for `twoAgentKinematicBicycleProblem`. -/
noncomputable def bicycleBackCtrl (i : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then !₂[0, -polyJerk s]
  else !₂[0, (1 / 4) * polyJerk (s / 2)]

private lemma bicycleBackTraj_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (bicycleBackTraj i)
      (-kinematicBicycleDynamics 2 (bicycleBackTraj i s) (bicycleBackCtrl i s)) s := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hcurve : bicycleBackTraj 0 =
        fun r : ℝ ↦ !₂[-1, 2, 0, 0, 0, 0, 0] +
          (-polyPos r) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
          (polyVel r) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
          (polyAcc r) • (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)) := by
      ext r k; fin_cases k <;> simp [bicycleBackTraj, sub_eq_add_neg]
    have hderiv : HasDerivAt
        (fun r : ℝ ↦ !₂[-1, 2, 0, 0, 0, 0, 0] +
          (-polyPos r) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
          (polyVel r) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
          (polyAcc r) • (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)))
        ((-polyVel s) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
          (-polyAcc s) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
          (polyJerk s) • (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7))) s := by
      have hd1 := ((polyPos_hasDerivAt s).neg).smul_const
        (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7))
      have hd2 := (polyVel_hasDerivAt s).smul_const
        (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7))
      have hd3 := (polyAcc_hasDerivAt s).smul_const
        (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7))
      have hsum := (((hasDerivAt_const s (!₂[-1, 2, 0, 0, 0, 0, 0] :
        EuclideanSpace ℝ (Fin 7))).add hd1).add hd2).add hd3
      rw [zero_add] at hsum
      exact hsum
    have hfeq : (-polyVel s) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
        (-polyAcc s) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
        (polyJerk s) • (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)) =
        -kinematicBicycleDynamics 2 (bicycleBackTraj 0 s) (bicycleBackCtrl 0 s) := by
      ext k; fin_cases k <;> simp [bicycleBackTraj, bicycleBackCtrl]
    rw [← hfeq]
    exact hcurve ▸ hderiv
  · have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℝ)
    have hp1 : HasDerivAt (fun r : ℝ ↦ 2 * polyPos (r / 2)) (polyVel (s / 2)) s := by
      have hc : HasDerivAt (fun r : ℝ ↦ polyPos (r / 2)) (polyVel (s / 2) * (1 / 2)) s :=
        HasDerivAt.comp (h₂ := polyPos) s (polyPos_hasDerivAt (s / 2)) hhalf
      have h0 : HasDerivAt (fun r : ℝ ↦ 2 * polyPos (r / 2)) (2 * (polyVel (s / 2) * (1 / 2))) s :=
        hc.const_mul 2
      have hval : 2 * (polyVel (s / 2) * (1 / 2)) = polyVel (s / 2) := by ring
      rwa [hval] at h0
    have hp2 : HasDerivAt (fun r : ℝ ↦ -polyVel (r / 2)) ((1 / 2) * polyAcc (s / 2)) s := by
      have hc : HasDerivAt (fun r : ℝ ↦ polyVel (r / 2)) (-polyAcc (s / 2) * (1 / 2)) s :=
        HasDerivAt.comp (h₂ := polyVel) s (polyVel_hasDerivAt (s / 2)) hhalf
      have h0 : HasDerivAt (fun r : ℝ ↦ -polyVel (r / 2)) (-(-polyAcc (s / 2) * (1 / 2))) s :=
        hc.neg
      have hval : -(-polyAcc (s / 2) * (1 / 2)) = (1 / 2) * polyAcc (s / 2) := by ring
      rwa [hval] at h0
    have hp3 : HasDerivAt (fun r : ℝ ↦ -(1 / 2) * polyAcc (r / 2))
        (-(1 / 4) * polyJerk (s / 2)) s := by
      have hc : HasDerivAt (fun r : ℝ ↦ polyAcc (r / 2)) (polyJerk (s / 2) * (1 / 2)) s :=
        HasDerivAt.comp (h₂ := polyAcc) s (polyAcc_hasDerivAt (s / 2)) hhalf
      have h0 : HasDerivAt (fun r : ℝ ↦ -(1 / 2) * polyAcc (r / 2))
          (-(1 / 2) * (polyJerk (s / 2) * (1 / 2))) s :=
        hc.const_mul (-(1 / 2))
      have hval : -(1 / 2) * (polyJerk (s / 2) * (1 / 2)) = -(1 / 4) * polyJerk (s / 2) := by ring
      rwa [hval] at h0
    have hcurve : bicycleBackTraj 1 =
        fun r : ℝ ↦ !₂[-2, -2, 0, 0, 0, 0, 0] +
          (2 * polyPos (r / 2)) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
          (-polyVel (r / 2)) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
          (-(1 / 2) * polyAcc (r / 2)) •
            (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)) := by
      ext r k; fin_cases k <;> simp [bicycleBackTraj]
    have hderiv : HasDerivAt
        (fun r : ℝ ↦ !₂[-2, -2, 0, 0, 0, 0, 0] +
          (2 * polyPos (r / 2)) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
          (-polyVel (r / 2)) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
          (-(1 / 2) * polyAcc (r / 2)) •
            (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)))
        ((polyVel (s / 2)) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
          ((1 / 2) * polyAcc (s / 2)) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
          (-(1 / 4) * polyJerk (s / 2)) •
            (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7))) s := by
      have hd1 := hp1.smul_const (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7))
      have hd2 := hp2.smul_const (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7))
      have hd3 := hp3.smul_const (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7))
      have hsum := (((hasDerivAt_const s (!₂[-2, -2, 0, 0, 0, 0, 0] :
        EuclideanSpace ℝ (Fin 7))).add hd1).add hd2).add hd3
      rw [zero_add] at hsum
      exact hsum
    have hfeq : (polyVel (s / 2)) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
        ((1 / 2) * polyAcc (s / 2)) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
        (-(1 / 4) * polyJerk (s / 2)) •
          (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)) =
        -kinematicBicycleDynamics 2 (bicycleBackTraj 1 s) (bicycleBackCtrl 1 s) := by
      ext k; fin_cases k <;> simp [bicycleBackTraj, bicycleBackCtrl]
    rw [← hfeq]
    exact hcurve ▸ hderiv

/-- **Non-degenerate 2-agent kinematic bicycle MAMP witness**:
for `twoAgentKinematicBicycleProblem` with individual backward durations `t_f = ![1, 2]`:
1. Both agents satisfy the rest-equilibrium hypothesis (`0 ∈ controlSet` and `f(x_{s, i}, 0) = 0`),
2. `bicycleBackTraj` / `bicycleBackCtrl` is goal-extended backward feasible on `[0, 2]`,
3. Algorithm 2 produces a feasible, collision-free simultaneous-arrival trajectory on `[0, 2]`, and
4. The total cost is bounded below by `4` (`totalCost ≥ 4`, reflecting unit base running cost
   `l ≥ 1` over horizon `T = 2` for `K = 2` agents). -/
theorem twoAgentKinematicBicycle_alg2_witness :
    let t_f : Fin 2 → ℝ := ![1, 2]
    IsBackwardExtendedFeasible twoAgentKinematicBicycleProblem t_f
      bicycleBackTraj bicycleBackCtrl ∧
    twoAgentKinematicBicycleProblem.IsSimArrivalFeasible 0 (alg2Horizon t_f)
      (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f)
      (alg2Ctrl bicycleBackCtrl t_f) ∧
    4 ≤ twoAgentKinematicBicycleProblem.totalCost 0 (alg2Horizon t_f)
      (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f)
      (alg2Ctrl bicycleBackCtrl t_f) := by
  intro t_f
  have h_zero_ctrl : ∀ i : Fin 2, 0 ∈ (twoAgentKinematicBicycleProblem.agent i).controlSet := by
    intro i
    rw [twoAgentKinematicBicycleProblem_agent]
    change |(0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ 1 ∧ |(0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ 60
    simp
  have h_rest : ∀ i : Fin 2,
      (twoAgentKinematicBicycleProblem.agent i).f
        (twoAgentKinematicBicycleProblem.initState i) 0 = 0 := by
    intro i
    rw [twoAgentKinematicBicycleProblem_agent, twoAgentKinematicBicycleProblem_initState]
    refine kinematicBicycleDynamics_eq_zero_of_rest 2 _ ?_ ?_ ?_ <;>
      · fin_cases i <;> simp
  have hext : IsBackwardExtendedFeasible twoAgentKinematicBicycleProblem t_f
      bicycleBackTraj bicycleBackCtrl := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have htf : 0 ≤ t_f i := by fin_cases i <;> norm_num [t_f]
      refine ⟨htf, ⟨?_, ?_, fun s hs ↦ ?_, ?_, ?_, ∅, fun s _ ↦ ?_⟩, ?_, ?_⟩
      · rw [backwardMampProblem_initState, twoAgentKinematicBicycleProblem_goalState]
        fin_cases i <;>
          (ext k; fin_cases k <;> simp [bicycleBackTraj, polyPos, polyVel, polyAcc])
      · exact (continuous_iff_continuousAt.mpr fun s ↦
          (bicycleBackTraj_hasDerivAt i s).continuousAt).continuousOn
      · rw [backwardMampProblem_agent, reversedAgent_controlSet,
          twoAgentKinematicBicycleProblem_agent]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · simp only [t_f, Matrix.cons_val_zero] at hs
          change |(bicycleBackCtrl 0 s) 0| ≤ 1 ∧ |(bicycleBackCtrl 0 s) 1| ≤ 60
          have hb := polyJerk_abs_le (s := s) hs.1 hs.2
          simp only [bicycleBackCtrl, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, abs_zero, zero_le_one, true_and]
          rw [abs_neg]
          exact hb
        · simp only [t_f, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs
          change |(bicycleBackCtrl 1 s) 0| ≤ 1 ∧ |(bicycleBackCtrl 1 s) 1| ≤ 60
          have hb := polyJerk_abs_le (s := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
          simp only [bicycleBackCtrl, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero, zero_le_one, true_and]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith
      · change IntervalIntegrable
            (fun s ↦ -kinematicBicycleDynamics 2 (bicycleBackTraj i s) (bicycleBackCtrl i s))
            volume 0 (t_f i)
        have hcont_poly : Continuous polyVel ∧ Continuous polyAcc ∧ Continuous polyJerk :=
          ⟨by unfold polyVel; fun_prop, by unfold polyAcc; fun_prop, by unfold polyJerk; fun_prop⟩
        rcases hcont_poly with ⟨hc_vel, hc_acc, hc_jerk⟩
        have hcont_f : Continuous
            (fun s ↦ -kinematicBicycleDynamics 2 (bicycleBackTraj i s) (bicycleBackCtrl i s)) := by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · have heq : (fun s ↦ -kinematicBicycleDynamics 2
                (bicycleBackTraj 0 s) (bicycleBackCtrl 0 s)) =
                fun s ↦ (-polyVel s) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
                  (-polyAcc s) • (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
                  (polyJerk s) • (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)) := by
              ext s k; fin_cases k <;> simp [bicycleBackTraj, bicycleBackCtrl]
            rw [heq]
            exact ((hc_vel.neg.smul continuous_const).add
              (hc_acc.neg.smul continuous_const)).add (hc_jerk.smul continuous_const)
          · have heq : (fun s ↦ -kinematicBicycleDynamics 2
                (bicycleBackTraj 1 s) (bicycleBackCtrl 1 s)) =
                fun s ↦ (polyVel (s / 2)) • (!₂[1, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 7)) +
                  ((1 / 2) * polyAcc (s / 2)) •
                    (!₂[0, 0, 0, 0, 0, 1, 0] : EuclideanSpace ℝ (Fin 7)) +
                  (-(1 / 4) * polyJerk (s / 2)) •
                    (!₂[0, 0, 0, 0, 0, 0, 1] : EuclideanSpace ℝ (Fin 7)) := by
              ext s k; fin_cases k <;> simp [bicycleBackTraj, bicycleBackCtrl]
            rw [heq]
            have hdiv : Continuous (fun s : ℝ ↦ s / 2) := by fun_prop
            exact (((hc_vel.comp hdiv).smul continuous_const).add
              (((hc_acc.comp hdiv).const_mul (1 / 2)).smul continuous_const)).add
              (((hc_jerk.comp hdiv).const_mul (-(1 / 4))).smul continuous_const)
        exact hcont_f.intervalIntegrable 0 _
      · change IntervalIntegrable
            (fun s ↦ kinematicBicycleRunningCost (bicycleBackTraj i s) (bicycleBackCtrl i s))
            volume 0 (t_f i)
        have hcont_rc : Continuous
            (fun s ↦ kinematicBicycleRunningCost (bicycleBackTraj i s) (bicycleBackCtrl i s)) := by
          have hc_acc : Continuous polyAcc := by unfold polyAcc; fun_prop
          have hc_jerk : Continuous polyJerk := by unfold polyJerk; fun_prop
          obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          · have heq : (fun s ↦ kinematicBicycleRunningCost
                (bicycleBackTraj 0 s) (bicycleBackCtrl 0 s)) =
                fun s ↦ 1 + (1 / 2) * ((polyAcc s) ^ 2 + (-polyJerk s) ^ 2) := by
              ext s
              simp only [kinematicBicycleRunningCost_apply, bicycleBackTraj, ↓reduceIte,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                bicycleBackCtrl, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
                Real.norm_eq_abs, sq_abs]
              norm_num
            rw [heq]; fun_prop
          · have heq : (fun s ↦ kinematicBicycleRunningCost
                (bicycleBackTraj 1 s) (bicycleBackCtrl 1 s)) =
                fun s ↦ 1 + (1 / 2) *
                  ((-(1 / 2) * polyAcc (s / 2)) ^ 2 + ((1 / 4) * polyJerk (s / 2)) ^ 2) := by
              ext s
              simp only [kinematicBicycleRunningCost_apply, bicycleBackTraj, one_ne_zero,
                ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                bicycleBackCtrl, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
                Real.norm_eq_abs, sq_abs]
              norm_num
            rw [heq]
            have hdiv : Continuous (fun s : ℝ ↦ s / 2) := by fun_prop
            have h1 := (hc_acc.comp hdiv).const_mul (-(1 / 2))
            have h2 := (hc_jerk.comp hdiv).const_mul (1 / 4)
            fun_prop
        exact hcont_rc.intervalIntegrable 0 _
      · change HasDerivAt (bicycleBackTraj i)
            (-kinematicBicycleDynamics 2 (bicycleBackTraj i s) (bicycleBackCtrl i s)) s
        exact bicycleBackTraj_hasDerivAt i s
      · rw [backwardMampProblem_goalState, twoAgentKinematicBicycleProblem_initState]
        fin_cases i <;>
          (ext k; fin_cases k <;>
            simp [bicycleBackTraj, t_f, polyPos, polyVel, polyAcc]; norm_num)
      · intro s hs
        refine (MampProblem.mem_freeSpace_iff
          (backwardMampProblem twoAgentKinematicBicycleProblem) i _).mpr ?_
        refine ⟨fun q hq ↦ ?_, Set.disjoint_left.mpr fun _ _ h ↦ False.elim h⟩
        change |q 0 - (bicycleBackTraj i s) (0 : Fin 7)| ≤ 1 ∧
          |q 1 - (bicycleBackTraj i s) (1 : Fin 7)| ≤ 1 / 2 at hq
        change |q 0| ≤ 10 ∧ |q 1| ≤ 10
        obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · simp only [t_f, Matrix.cons_val_zero] at hs
          obtain ⟨hp0, hp1⟩ := polyPos_bounds (s := s) hs.1 hs.2
          have hx : (bicycleBackTraj 0 s) (0 : Fin 7) = -1 - polyPos s := by
            simp [bicycleBackTraj]
          have hy : (bicycleBackTraj 0 s) (1 : Fin 7) = 2 := by simp [bicycleBackTraj]
          rcases abs_le.mp hq.1 with ⟨_, _⟩
          rcases abs_le.mp hq.2 with ⟨_, _⟩
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · simp only [t_f, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs
          obtain ⟨hp0, hp1⟩ := polyPos_bounds (s := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
          have hx : (bicycleBackTraj 1 s) (0 : Fin 7) = -2 + 2 * polyPos (s / 2) := by
            simp [bicycleBackTraj]
          have hy : (bicycleBackTraj 1 s) (1 : Fin 7) = -2 := by simp [bicycleBackTraj]
          rcases abs_le.mp hq.1 with ⟨_, _⟩
          rcases abs_le.mp hq.2 with ⟨_, _⟩
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · intro i j hij s _
      refine Set.disjoint_left.mpr fun q hqi hqj ↦ ?_
      change |q 0 - (extendedBackwardState twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f i s) (0 : Fin 7)| ≤ 1 ∧
        |q 1 - (extendedBackwardState twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f i s) (1 : Fin 7)| ≤ 1 / 2 at hqi
      change |q 0 - (extendedBackwardState twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f j s) (0 : Fin 7)| ≤ 1 ∧
        |q 1 - (extendedBackwardState twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f j s) (1 : Fin 7)| ≤ 1 / 2 at hqj
      rcases abs_le.mp hqi.2 with ⟨_, _⟩
      rcases abs_le.mp hqj.2 with ⟨_, _⟩
      have hy0 : (extendedBackwardState twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f 0 s) (1 : Fin 7) = 2 := by
        have happ := extendedBackwardState_apply twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f 0 s
        calc (extendedBackwardState twoAgentKinematicBicycleProblem
              bicycleBackTraj t_f 0 s) (1 : Fin 7)
            = ((if t_f 0 < s then twoAgentKinematicBicycleProblem.initState 0
                else bicycleBackTraj 0 s) : EuclideanSpace ℝ (Fin 7)) (1 : Fin 7) :=
              congrArg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v (1 : Fin 7)) happ
          _ = 2 := by
              rw [twoAgentKinematicBicycleProblem_initState]
              by_cases hlt : t_f 0 < s <;> simp [bicycleBackTraj, hlt]
      have hy1 : (extendedBackwardState twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f 1 s) (1 : Fin 7) = -2 := by
        have happ := extendedBackwardState_apply twoAgentKinematicBicycleProblem
          bicycleBackTraj t_f 1 s
        calc (extendedBackwardState twoAgentKinematicBicycleProblem
              bicycleBackTraj t_f 1 s) (1 : Fin 7)
            = ((if t_f 1 < s then twoAgentKinematicBicycleProblem.initState 1
                else bicycleBackTraj 1 s) : EuclideanSpace ℝ (Fin 7)) (1 : Fin 7) :=
              congrArg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v (1 : Fin 7)) happ
          _ = -2 := by
              rw [twoAgentKinematicBicycleProblem_initState]
              by_cases hlt : t_f 1 < s <;> simp [bicycleBackTraj, hlt]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · exact absurd rfl hij
        · linarith
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        · linarith
        · exact absurd rfl hij
  have hsim := alg2_feasible_of_backward_extended twoAgentKinematicBicycleProblem t_f
    bicycleBackTraj bicycleBackCtrl h_zero_ctrl h_rest hext
  have hT : alg2Horizon t_f = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [t_f]
    · simpa [t_f] using le_alg2Horizon t_f 1
  have hagent_ge_two : ∀ i : Fin 2,
      2 ≤ ∫ t in (0 : ℝ)..2,
        (twoAgentKinematicBicycleProblem.agent i).runningCost
          (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f i t)
          (alg2Ctrl bicycleBackCtrl t_f i t) := by
    intro i
    have htf_le : t_f i ≤ 2 := by fin_cases i <;> norm_num [t_f]
    have htf_nonneg : 0 ≤ t_f i := by fin_cases i <;> norm_num [t_f]
    have h0b : 0 ≤ 2 - t_f i := sub_nonneg.mpr htf_le
    have hb2 : 2 - t_f i ≤ 2 := sub_le_self 2 htf_nonneg
    have hwait_eq :
        ∫ t in (0 : ℝ)..(2 - t_f i),
          (twoAgentKinematicBicycleProblem.agent i).runningCost
            (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f i t)
            (alg2Ctrl bicycleBackCtrl t_f i t) = 2 - t_f i := by
      have hcongr :
          ∫ t in (0 : ℝ)..(2 - t_f i),
            (twoAgentKinematicBicycleProblem.agent i).runningCost
              (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f i t)
              (alg2Ctrl bicycleBackCtrl t_f i t) =
          ∫ _ in (0 : ℝ)..(2 - t_f i), (1 : ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le h0b fun t ht ↦ ?_
        have hlt' : t < alg2Horizon t_f - t_f i := by linarith [ht.2]
        rw [alg2State_eq_of_lt (x_s := twoAgentKinematicBicycleProblem.initState)
              (x_rev := bicycleBackTraj) (t_f := t_f) (i := i) (t := t) hlt',
            alg2Ctrl_eq_of_lt (u_rev := bicycleBackCtrl) (t_f := t_f) (i := i) (t := t) hlt',
            twoAgentKinematicBicycleProblem_agent]
        change kinematicBicycleRunningCost (twoAgentKinematicBicycleProblem.initState i) 0 = 1
        rw [twoAgentKinematicBicycleProblem_initState]
        refine kinematicBicycleRunningCost_rest_eq_one _ ?_ ?_ ?_ <;>
          · fin_cases i <;> simp
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hmove_int : IntervalIntegrable
        (fun t ↦ (twoAgentKinematicBicycleProblem.agent i).runningCost
          (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f i t)
          (alg2Ctrl bicycleBackCtrl t_f i t)) volume (2 - t_f i) 2 := by
      obtain ⟨_, ⟨_, _, _, _, hl_int, _⟩, _⟩ := hext.1 i
      change IntervalIntegrable
        (fun t ↦ (twoAgentKinematicBicycleProblem.agent i).runningCost
          (bicycleBackTraj i t) (bicycleBackCtrl i t)) volume 0 (t_f i) at hl_int
      have hcomp : IntervalIntegrable
          (fun t ↦ (twoAgentKinematicBicycleProblem.agent i).runningCost
            (bicycleBackTraj i (2 - t)) (bicycleBackCtrl i (2 - t)))
          volume (2 - t_f i) 2 := by
        simpa only [sub_zero] using (hl_int.comp_sub_left 2).symm
      refine hcomp.congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hb2] at ht
      have hge : alg2Horizon t_f - t_f i ≤ t := by linarith [ht.1]
      rw [alg2State_eq_of_le (x_s := twoAgentKinematicBicycleProblem.initState)
            (x_rev := bicycleBackTraj) (t_f := t_f) (i := i) (t := t) hge,
          alg2Ctrl_eq_of_le (u_rev := bicycleBackCtrl) (t_f := t_f) (i := i) (t := t) hge, hT]
    have hmove_ge : t_f i ≤
        ∫ t in (2 - t_f i)..2,
          (twoAgentKinematicBicycleProblem.agent i).runningCost
            (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f i t)
            (alg2Ctrl bicycleBackCtrl t_f i t) := by
      have hmono := intervalIntegral.integral_mono_on hb2
        (intervalIntegrable_const (c := (1 : ℝ))) hmove_int fun t _ ↦ by
          rw [twoAgentKinematicBicycleProblem_agent]
          exact kinematicBicycleRunningCost_ge_one _ _
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hwait_int : IntervalIntegrable
        (fun t ↦ (twoAgentKinematicBicycleProblem.agent i).runningCost
          (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f i t)
          (alg2Ctrl bicycleBackCtrl t_f i t)) volume 0 (2 - t_f i) := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le h0b] at ht
      have hlt' : t < alg2Horizon t_f - t_f i := by linarith [ht.2]
      rw [alg2State_eq_of_lt (x_s := twoAgentKinematicBicycleProblem.initState)
            (x_rev := bicycleBackTraj) (t_f := t_f) (i := i) (t := t) hlt',
          alg2Ctrl_eq_of_lt (u_rev := bicycleBackCtrl) (t_f := t_f) (i := i) (t := t) hlt',
          twoAgentKinematicBicycleProblem_agent]
      symm
      change kinematicBicycleRunningCost (twoAgentKinematicBicycleProblem.initState i) 0 = 1
      rw [twoAgentKinematicBicycleProblem_initState]
      refine kinematicBicycleRunningCost_rest_eq_one _ ?_ ?_ ?_ <;>
        · fin_cases i <;> simp
    rw [← intervalIntegral.integral_add_adjacent_intervals hwait_int hmove_int, hwait_eq]
    linarith
  have hcost : 4 ≤ twoAgentKinematicBicycleProblem.totalCost 0 (alg2Horizon t_f)
      (alg2State twoAgentKinematicBicycleProblem.initState bicycleBackTraj t_f)
      (alg2Ctrl bicycleBackCtrl t_f) := by
    rw [hT, MampProblem.totalCost_apply twoAgentKinematicBicycleProblem 0 2, Fin.sum_univ_two]
    have hsum := add_le_add (hagent_ge_two 0) (hagent_ge_two 1)
    norm_num at hsum
    exact hsum
  exact ⟨hext, hsim, hcost⟩

end KinematicBicycleWitness

end Papers.arxiv_2605_02019
