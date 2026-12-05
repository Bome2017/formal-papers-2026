module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.StronglyContractingBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Safety-Aware Stochastic Control Case Study and Joint Non-Vacuity Verification

This module formalizes Section V of Zishun Liu, Liqian Ma, Hongzhe Yu,
and Yongxin Chen, *Concentration of Stochastic System Trajectories with Time-varying Contraction
Conditions* (`arXiv:2604.01403v1`), and provides concrete domain-authentic instantiations:

1. **Closed-loop nonlinear stochastic control dynamics (`FeedbackControlledSDE`, `closedLoopSDE`)**:
   incorporating a state-feedback controller
   `K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)` and safety-aware open-loop reference
   input `u_t` into `f_{cl}(t, x, u_t) = f(t, x, K(x), u_t)`.
2. **Minkowski set erosion and metric-ellipsoid erosion (`metricBall`, `minkowskiErosion`,
   `euclideanMinkowskiErosion`)**:
   `C ⊖ E = {x ∈ ℝ^n : ∀ e ∈ E, x + e ∈ C}` with `E_t = {e ∈ ℝ^n : ‖e‖_{M_t} ≤ r̄_{δ, t}}` and
   its Euclidean outer ball `B(r̄_{δ, t} / √(λ_min(M_t)))`.
3. **Formal trajectory safety theorems (`setErosion_trajectory_safety`,
   `euclideanSetErosion_trajectory_safety`)**:
   if `x_t ∈ C ⊖ E_t` (or `x_t ∈ C ⊖ B(r̄_{δ, t} / √(λ_min(M_t)))`) for all `t ∈ [0, T]` under
   strong contraction (`IsStronglyContracting`), then `P(∀ t ≤ T, X_t ∈ C) ≥ 1 - δ`.
4. **Planar Vertical Take-Off and Landing (PVTOL) aircraft (`PVTOLAircraft`,
   `standardPVTOLAircraft`, `pvtolDrift`, `pvtolPositionProjection`,
   `pvtolPositionProjection_norm_le`)**:
   the 6-state PVTOL dynamics `(x, z, θ, v_x, v_z, θ̇)` with thrust/roll-moment inputs
   `(u_1, u_2)`, projection `π_{xz}` onto the `(x, z)` obstacle plane, and outer-circle radius
   bound `‖π_{xz}(e)‖ ≤ r̄_{δ, t} / √(λ_min(M_t))` from Section V.
5. **Two-dimensional non-diagonal time-varying joint witness
   (`stronglyContracting_joint_witness_fin_two`)**:
   explicit instantiation on canonical `MultiWienerSpace (Fin 2)` with non-zero initial state
   `X₀ = (1, 1)`, curved nominal trajectory `x_t = (1 + t, cos t)`, feedback control
   `K(y) = -(1/2) y`, non-zero open-loop input `u_t = (2 + t, cos t - sin t)`, time-varying
   non-diagonal positive-definite metric `M_t = (1 + exp(-t)) ![![2, 1], ![1, 2]]`, `c_t = -1 < 0`,
   non-divisible step size `Δt = 1 / 3` on `T = 1`, and bounded safe ball `C ≠ Set.univ`,
   verifying that all hypotheses and conclusions of Theorems 1, 2, 3, and Section V hold jointly.

## Main declarations

* `Papers.arxiv_2604_01403.FeedbackControlledSDE`,
  `Papers.arxiv_2604_01403.closedLoopSDE`.
* `Papers.arxiv_2604_01403.metricBall`,
  `Papers.arxiv_2604_01403.minkowskiErosion`,
  `Papers.arxiv_2604_01403.euclideanMinkowskiErosion`.
* `Papers.arxiv_2604_01403.setErosion_trajectory_safety`,
  `Papers.arxiv_2604_01403.euclideanSetErosion_trajectory_safety`.
* `Papers.arxiv_2604_01403.PVTOLAircraft`,
  `Papers.arxiv_2604_01403.standardPVTOLAircraft`,
  `Papers.arxiv_2604_01403.pvtolDrift`,
  `Papers.arxiv_2604_01403.pvtolPositionProjection`,
  `Papers.arxiv_2604_01403.pvtolPositionProjection_norm_le`.
* `Papers.arxiv_2604_01403.stronglyContracting_joint_witness_fin_two`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  Section V (`\label{sys: control}`, lines 387–424).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2604_01403

/-! ### 1. Closed-Loop Control System and Minkowski Set Erosion -/

/-- Nonlinear stochastic control plant with state-feedback controller `K : ℝ^n → ℝ^p` and
safety-aware open-loop reference input `u_t : ℝ → ℝ^p`. -/
@[ext]
structure FeedbackControlledSDE (n p m : ℕ) where
  /-- Controlled plant drift `f(t, x, v, u)`. -/
  plantDrift : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)
  /-- State-feedback controller `K(x)`. -/
  feedback : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
  /-- Diffusion matrix field `g_t(x)`. -/
  g : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ
  /-- Safety-aware open-loop reference input `u_t`. -/
  u : ℝ → EuclideanSpace ℝ (Fin p)

/-- Closed-loop controlled Itô SDE `f_{cl}(t, x, u) = f(t, x, K(x), u)`. -/
def closedLoopSDE {n p m : ℕ} (csys : FeedbackControlledSDE n p m) :
    ControlledItoSDE n p m where
  f t x u := csys.plantDrift t x (csys.feedback x) u
  g := csys.g
  u := csys.u

/-- Definitional unfolding of `closedLoopSDE`. -/
lemma closedLoopSDE_def {n p m : ℕ} (csys : FeedbackControlledSDE n p m) :
    closedLoopSDE csys =
      { f := fun t x u ↦ csys.plantDrift t x (csys.feedback x) u
        g := csys.g
        u := csys.u } := by
  rfl

@[simp, grind =]
lemma closedLoopSDE_f {n p m : ℕ} (csys : FeedbackControlledSDE n p m) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
    (closedLoopSDE csys).f t x u = csys.plantDrift t x (csys.feedback x) u := by
  rfl

@[simp, grind =]
lemma closedLoopSDE_g {n p m : ℕ} (csys : FeedbackControlledSDE n p m) :
    (closedLoopSDE csys).g = csys.g := by
  rfl

@[simp, grind =]
lemma closedLoopSDE_u {n p m : ℕ} (csys : FeedbackControlledSDE n p m) :
    (closedLoopSDE csys).u = csys.u := by
  rfl

/-- Weighted metric ellipsoid `{e ∈ ℝ^n : ‖e‖_M ≤ r}`. -/
def metricBall {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {e | M.weightedNorm e ≤ r}

/-- Definitional unfolding of `metricBall`. -/
lemma metricBall_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    metricBall M r = {e | M.weightedNorm e ≤ r} := by
  rfl

@[simp, grind =]
lemma mem_metricBall_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {e : EuclideanSpace ℝ (Fin n)} :
    e ∈ metricBall M r ↔ M.weightedNorm e ≤ r := by
  rfl

/-- Minkowski set difference `C ⊖ E = {x ∈ ℝ^n : ∀ e ∈ E, x + e ∈ C}`. -/
def minkowskiErosion {n : ℕ} (C E : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ e ∈ E, x + e ∈ C}

/-- Definitional unfolding of `minkowskiErosion`. -/
lemma minkowskiErosion_def {n : ℕ} (C E : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiErosion C E = {x | ∀ e ∈ E, x + e ∈ C} := by
  rfl

@[simp, grind =]
lemma mem_minkowskiErosion_iff {n : ℕ} {C E : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ minkowskiErosion C E ↔ ∀ e ∈ E, x + e ∈ C := by
  rfl

/-- Euclidean Minkowski erosion `C ⊖ B(r) = {x ∈ ℝ^n : ∀ e, ‖e‖ ≤ r → x + e ∈ C}`. -/
def euclideanMinkowskiErosion {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ r → x + e ∈ C}

/-- Definitional unfolding of `euclideanMinkowskiErosion`. -/
lemma euclideanMinkowskiErosion_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    euclideanMinkowskiErosion C r = {x | ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ r → x + e ∈ C} := by
  rfl

@[simp, grind =]
lemma mem_euclideanMinkowskiErosion_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanMinkowskiErosion C r ↔
      ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ r → x + e ∈ C := by
  rfl

/-- Section V set-erosion trajectory safety (`\label{sys: control}`, metric-ellipsoid form):
if the closed-loop system is strongly contracting (`IsStronglyContracting`), has uniform
diffusion bound `σ`, and the nominal trajectory satisfies `x_t ∈ C ⊖ {e : ‖e‖_{M_t} ≤ r̄_{δ, t}}`
for all `t ∈ [0, T]`, then `P(∀ t ≤ T, X_t ∈ C) ≥ 1 - δ`. -/
theorem setErosion_trajectory_safety {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (csys : FeedbackControlledSDE n p m)
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories (closedLoopSDE csys) ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound (closedLoopSDE csys) T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hstrong : IsStronglyContracting (closedLoopSDE csys) T c M Mdot Jf)
    {Δt : ℝ} (hΔt : 0 < Δt)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (herode : ∀ t ≤ T, x (t : ℝ) ∈ minkowskiErosion C
      (metricBall (M (t : ℝ))
        (stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ)))) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, stateAt X t ω ∈ C} := by
  have hbound := stronglyContracting_trajectory_bound hassoc hg hstrong hΔt hδ0 hδ1 hε0 hε1
  have hsub : {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
        stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ)} ⊆
      {ω | ∀ t ≤ T, stateAt X t ω ∈ C} := by
    intro ω hω t ht
    have hmem_ball : stateAt X t ω - x (t : ℝ) ∈
        metricBall (M (t : ℝ))
          (stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ)) :=
      mem_metricBall_iff.mpr (hω t ht)
    have hsum := (mem_minkowskiErosion_iff.mp (herode t ht)) _ hmem_ball
    simpa only [add_sub_cancel] using hsum
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hprob : IsProbabilityMeasure P :=
    (hassoc.ito_coord i₀).isFilteredIndepPreBrownian.isProbabilityMeasure
  have hfin : P {ω | ∀ t ≤ T, stateAt X t ω ∈ C} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (by rw [hprob.measure_univ]; exact ENNReal.one_lt_top)).ne
  exact hbound.trans (measureReal_mono (h₂ := hfin) hsub)

/-- Section V Euclidean set-erosion trajectory safety (`\label{sys: control}`, outer-ball form):
if `x_t ∈ C ⊖ B(r̄_{δ, t} / √(λ_min(M_t)))` for all `t ∈ [0, T]`, then
`P(∀ t ≤ T, X_t ∈ C) ≥ 1 - δ`. -/
theorem euclideanSetErosion_trajectory_safety {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (csys : FeedbackControlledSDE n p m)
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories (closedLoopSDE csys) ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound (closedLoopSDE csys) T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hstrong : IsStronglyContracting (closedLoopSDE csys) T c M Mdot Jf)
    {Δt : ℝ} (hΔt : 0 < Δt)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (herode : ∀ t ≤ T, x (t : ℝ) ∈ euclideanMinkowskiErosion C
      (stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ) /
        Real.sqrt (M (t : ℝ)).lambdaMin)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, stateAt X t ω ∈ C} := by
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  refine setErosion_trajectory_safety csys hassoc hg hstrong hΔt hδ0 hδ1 hε0 hε1 C
    fun t ht ↦ mem_minkowskiErosion_iff.mpr fun e he ↦ ?_
  have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hposDef := (isStronglyContracting_iff.mp hstrong).1.metric_posDef (t : ℝ) ht_mem
  exact (mem_euclideanMinkowskiErosion_iff.mp (herode t ht)) e
    (hposDef.norm_le_div_sqrt_lambdaMin_of_weightedNorm_le (mem_metricBall_iff.mp he))

/-! ### 2. 6D Planar Vertical Take-Off and Landing (PVTOL) Aircraft & `(x, z)` Projection -/

/-- Physical parameters of a 6-state Planar Vertical Take-Off and Landing (PVTOL) aircraft
(mass `m > 0`, gravitational acceleration `g > 0`, pitch moment of inertia `J > 0`). -/
@[ext]
structure PVTOLAircraft where
  /-- Aircraft mass `m > 0`. -/
  mass : ℝ
  /-- Gravitational acceleration `g > 0`. -/
  gravity : ℝ
  /-- Pitch moment of inertia `J > 0`. -/
  inertia : ℝ
  /-- Strict positivity of aircraft mass. -/
  mass_pos : 0 < mass
  /-- Strict positivity of gravitational acceleration. -/
  gravity_pos : 0 < gravity
  /-- Strict positivity of pitch moment of inertia. -/
  inertia_pos : 0 < inertia

/-- Concrete benchmark `PVTOLAircraft` instance (`m = 4.86`, `g = 9.81`, `J = 0.0383`). -/
def standardPVTOLAircraft : PVTOLAircraft where
  mass := 486 / 100
  gravity := 981 / 100
  inertia := 383 / 10000
  mass_pos := by norm_num
  gravity_pos := by norm_num
  inertia_pos := by norm_num

/-- 6-state PVTOL drift vector field on `(x, z, θ, v_x, v_z, θ̇) ∈ ℝ⁶` with thrust and roll-torque
inputs `(u_1, u_2) ∈ ℝ²` (`Section V`). -/
def pvtolDrift (ac : PVTOLAircraft) (state : EuclideanSpace ℝ (Fin 6))
    (input : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 6) :=
  let θ := state 2
  let vx := state 3
  let vz := state 4
  let ωθ := state 5
  let u₁ := input 0
  let u₂ := input 1
  WithLp.toLp 2 fun i : Fin 6 ↦
    match i with
    | ⟨0, _⟩ => vx * Real.cos θ - vz * Real.sin θ
    | ⟨1, _⟩ => vx * Real.sin θ + vz * Real.cos θ
    | ⟨2, _⟩ => ωθ
    | ⟨3, _⟩ => vz * ωθ - ac.gravity * Real.sin θ
    | ⟨4, _⟩ => -vx * ωθ - ac.gravity * Real.cos θ + u₁ / ac.mass
    | ⟨5, _⟩ => u₂ / ac.inertia

/-- Definitional unfolding of `pvtolDrift`. -/
lemma pvtolDrift_def (ac : PVTOLAircraft) (state : EuclideanSpace ℝ (Fin 6))
    (input : EuclideanSpace ℝ (Fin 2)) :
    pvtolDrift ac state input =
      WithLp.toLp 2 fun i : Fin 6 ↦
        match i with
        | ⟨0, _⟩ => state 3 * Real.cos (state 2) - state 4 * Real.sin (state 2)
        | ⟨1, _⟩ => state 3 * Real.sin (state 2) + state 4 * Real.cos (state 2)
        | ⟨2, _⟩ => state 5
        | ⟨3, _⟩ => state 4 * state 5 - ac.gravity * Real.sin (state 2)
        | ⟨4, _⟩ => -state 3 * state 5 - ac.gravity * Real.cos (state 2) + input 0 / ac.mass
        | ⟨5, _⟩ => input 1 / ac.inertia := by
  rfl

/-- Orthogonal projection `π_{xz} : ℝ⁶ → ℝ²` onto the horizontal-vertical `(x, z)` obstacle
planning plane (`Section V`). -/
def pvtolPositionProjection (state : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![state 0, state 1]

/-- Definitional unfolding of `pvtolPositionProjection`. -/
lemma pvtolPositionProjection_def (state : EuclideanSpace ℝ (Fin 6)) :
    pvtolPositionProjection state = WithLp.toLp 2 ![state 0, state 1] := by
  rfl

@[simp, grind =]
lemma pvtolPositionProjection_zero_coord (state : EuclideanSpace ℝ (Fin 6)) :
    pvtolPositionProjection state 0 = state 0 := by
  rfl

@[simp, grind =]
lemma pvtolPositionProjection_one_coord (state : EuclideanSpace ℝ (Fin 6)) :
    pvtolPositionProjection state 1 = state 1 := by
  rfl

/-- PVTOL `(x, z)`-plane outer-circle bound (`Section V`): any 6D state deviation `e` inside the
metric ellipsoid `‖e‖_{M} ≤ r` projects onto the `(x, z)`-plane inside the Euclidean disk of
radius `r / √(λ_min(M))`. -/
theorem pvtolPositionProjection_norm_le {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef)
    {e : EuclideanSpace ℝ (Fin 6)} {r : ℝ} (he : M.weightedNorm e ≤ r) :
    ‖pvtolPositionProjection e‖ ≤ r / Real.sqrt M.lambdaMin := by
  have hproj_norm : ‖pvtolPositionProjection e‖ ≤ ‖e‖ := by
    have hsq : ‖pvtolPositionProjection e‖ ^ 2 ≤ ‖e‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
        Fin.sum_univ_six, pvtolPositionProjection_zero_coord, pvtolPositionProjection_one_coord]
      nlinarith [sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5)]
    nlinarith [norm_nonneg (pvtolPositionProjection e), norm_nonneg e]
  exact hproj_norm.trans (hM.norm_le_div_sqrt_lambdaMin_of_weightedNorm_le he)

/-! ### 3. Two-Dimensional Non-Diagonal Time-Varying Joint Non-Vacuity Instantiation -/

/-- Genuine 2D Wiener-space instantiation simultaneously satisfying and exercising Theorems 1, 2,
3, and Section V Euclidean set-erosion safety on a non-degenerate feedback-controlled stochastic
system with non-zero initial condition `X₀ = (1, 1)`, curved nominal trajectory
`x_t = (1 + t, cos t)`, feedback control `K(y) = -(1/2) y`, non-zero open-loop input
`u_t = (2 + t, cos t - sin t)`, time-varying non-diagonal contraction metric
`M_t = (1 + exp(-t)) ![![2, 1], ![1, 2]]`, `c_t = -1 < 0`, non-divisible step `Δt = 1 / 3` on
`T = 1`, and proper bounded safe ball `C ≠ Set.univ`. -/
theorem stronglyContracting_joint_witness_fin_two :
    ∃ (csys : FeedbackControlledSDE 2 2 2)
      (X₀ : EuclideanSpace ℝ (Fin 2))
      (X : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (M Mdot : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (c : ℝ → ℝ)
      (Jf : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      let P := multiWienerMeasure (Fin 2)
      let ℱ := multiWienerFiltration (Fin 2)
      let B := multiWienerCoord (κ := Fin 2)
      let T : ℝ≥0 := 1
      let σ : ℝ := 1
      let Δt : ℝ := 1 / 3
      let δ : ℝ := 1 / 4
      let ε : ℝ := 1 / 2
      X₀ ≠ 0 ∧
      csys.u 0 ≠ 0 ∧
      csys.g 0 X₀ ≠ 0 ∧
      M 0 0 1 ≠ 0 ∧
      Mdot 0 ≠ 0 ∧
      C ≠ Set.univ ∧
      AssociatedTrajectories (closedLoopSDE csys) ℱ B P T X₀ X x ∧
      HasUniformDiffusionBound (closedLoopSDE csys) T σ ∧
      IsStronglyContracting (closedLoopSDE csys) T c M Mdot Jf ∧
      IsSingleTimeConcentrationBound P M X x T δ
        (singleTimeRadius (n := 2) M σ c δ ε (T : ℝ)) ∧
      IsTrajectoryConcentrationBound P T M X x δ
        (fun t ↦ trajectoryTubeRadius (n := 2) M σ c δ ε (T : ℝ) (t : ℝ)) ∧
      1 - δ ≤ P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
        stronglyContractingTubeRadius (n := 2) M σ c δ ε Δt (T : ℝ) (t : ℝ)} ∧
      1 - δ ≤ P.real {ω | ∀ t ≤ T, stateAt X t ω ∈ C} := by
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let B := multiWienerCoord (κ := Fin 2)
  let T : ℝ≥0 := 1
  let σ : ℝ := 1
  let Δt : ℝ := 1 / 3
  let δ : ℝ := 1 / 4
  let ε : ℝ := 1 / 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let X₀ : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let x (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (1 + t) • e₀ + Real.cos t • e₁
  let u_in (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    (2 + t) • e₀ + (Real.cos t - Real.sin t) • e₁
  let csys : FeedbackControlledSDE 2 2 2 :=
    { plantDrift := fun _ y v u ↦ -(1 / 2 : ℝ) • y + v + u
      feedback := fun y ↦ -(1 / 2 : ℝ) • y
      g := fun t _ ↦ Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      u := u_in }
  let X (i : Fin 2) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
    Real.exp (-1 * (t : ℝ)) * B i t ω + x (t : ℝ) i
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
  let M (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 + Real.exp (-t)) • A₀
  let Mdot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (-Real.exp (-t)) • A₀
  let c : ℝ → ℝ := fun _ ↦ -1
  let Jf : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ -1
  let R₀ : ℝ := 2 * Real.sqrt (scaledDiffusionEnergy M σ c (T : ℝ)) *
    Real.sqrt (epsOne ε * (2 : ℝ) +
      epsTwo ε * Real.log (2 * (subintervalCount (T : ℝ) Δt : ℝ) / δ))
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (3 + max 0 R₀)
  refine ⟨csys, X₀, X, x, M, Mdot, c, Jf, C, ?_⟩
  have hf_closed (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      (closedLoopSDE csys).f t y (csys.u t) = -y + u_in t := by
    ext i
    simp only [closedLoopSDE_f, csys, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have h1 : X₀ 0 = 0 := by rw [h0]; rfl
    simp [X₀, e₀, e₁, EuclideanSpace.single] at h1
  have hu0_ne : csys.u 0 ≠ 0 := by
    intro h0
    have h1 : (csys.u 0) 0 = 0 := by rw [h0]; rfl
    simp [csys, u_in, e₀, e₁, EuclideanSpace.single] at h1
  have hg0_ne : csys.g 0 X₀ ≠ 0 := by
    intro h0
    have h1 : csys.g 0 X₀ 0 0 = 0 := by rw [h0]; rfl
    simp [csys] at h1
  have hA₀_apply (i j : Fin 2) : A₀ i j = if i = j then 2 else 1 := by
    fin_cases i <;> fin_cases j <;> rfl
  have hM01_ne : M 0 0 1 ≠ 0 := by
    simp [M, hA₀_apply]
  have hMdot0_ne : Mdot 0 ≠ 0 := by
    intro h0
    have h1 : Mdot 0 0 0 = 0 := by rw [h0]; rfl
    simp [Mdot, hA₀_apply] at h1
  have hC_ne : C ≠ Set.univ := by
    intro huniv
    let z_out : EuclideanSpace ℝ (Fin 2) := (4 + max 0 R₀) • e₀
    have hmem : z_out ∈ C := huniv ▸ Set.mem_univ z_out
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hznorm : ‖z_out‖ = 4 + max 0 R₀ := by
      have hpos : 0 ≤ 4 + max 0 R₀ := by positivity
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.single]
        nlinarith [norm_nonneg e₀]
      rw [norm_smul, Real.norm_of_nonneg hpos, he₀_norm, mul_one]
    linarith
  have hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord
  have hcB : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    fun i ↦ .of_forall (continuous_multiWienerCoord i)
  have hB_pred (i : Fin 2) : IsStronglyPredictable ℱ (B i) :=
    (adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord i)
  let dx_vec (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • e₀ + (-Real.sin t) • e₁
  have hx_deriv_all (t : ℝ) : HasDerivAt x (dx_vec t) t := by
    have hd0 := (((hasDerivAt_id t).const_add 1).smul_const e₀).add
      ((Real.hasDerivAt_cos t).smul_const e₁)
    exact hd0.congr_deriv (by ext i; simp [dx_vec, e₀, e₁])
  have hdx_eq_f (t : ℝ) : dx_vec t = (closedLoopSDE csys).f t (x t) (csys.u t) := by
    rw [hf_closed]
    ext i
    fin_cases i <;> simp [dx_vec, x, u_in, e₀, e₁, EuclideanSpace.single] <;> ring
  have hX_ito (i : Fin 2) :
      IsFilteredMultiItoProcess ℱ B P (X i) (fun _ ↦ X₀ i)
        (fun t ω ↦ (closedLoopSDE csys).f (t : ℝ) (stateAt X t ω)
          ((closedLoopSDE csys).u (t : ℝ)) i)
        (fun j t ω ↦ (closedLoopSDE csys).g (t : ℝ) (stateAt X t ω) i j) := by
    have hexp := (IsFilteredMultiItoProcess.of_brownian hB hcB (hB_pred i)).exp_mul (-1)
    let x_coord (r : ℝ) : ℝ := if i = 0 then 1 + r else Real.cos r
    let dx_coord (r : ℝ) : ℝ := if i = 0 then 1 else -Real.sin r
    have hxc_eq (r : ℝ) : x_coord r = x r i := by
      fin_cases i <;> simp [x_coord, x, e₀, e₁, EuclideanSpace.single]
    have hdxc_eq (r : ℝ) : dx_coord r = dx_vec r i := by
      fin_cases i <;> simp [dx_coord, dx_vec, e₀, e₁, EuclideanSpace.single]
    have hdet := IsFilteredMultiItoProcess.of_hasDerivAt hB hcB x_coord dx_coord
      (fun r ↦ by
        fin_cases i
        · simpa [x_coord, dx_coord] using (hasDerivAt_id r).const_add 1
        · simpa [x_coord, dx_coord] using Real.hasDerivAt_cos r)
      (by
        fin_cases i
        · simpa [dx_coord] using continuous_const
        · simpa [dx_coord] using Real.continuous_sin.neg)
    have hsum := hexp.add hdet
    have hf_pred : IsStronglyPredictable ℱ
        (fun t ω ↦ (closedLoopSDE csys).f (t : ℝ) (stateAt X t ω)
          ((closedLoopSDE csys).u (t : ℝ)) i) := by
      have hf_eq : (fun (t : ℝ≥0) ω ↦ (closedLoopSDE csys).f (t : ℝ) (stateAt X t ω)
            ((closedLoopSDE csys).u (t : ℝ)) i) =
          fun (t : ℝ≥0) ω ↦ -1 * (Real.exp (-1 * (t : ℝ)) * B i t ω) + dx_coord (t : ℝ) := by
        ext t ω
        have hdx_t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hdx_eq_f (t : ℝ))
        simp only [closedLoopSDE_u] at hdx_t ⊢
        rw [hf_closed] at hdx_t ⊢
        change -(stateAt X t ω i) + u_in (t : ℝ) i = _
        change dx_vec (t : ℝ) i = -(x (t : ℝ) i) + u_in (t : ℝ) i at hdx_t
        rw [stateAt_apply, hdxc_eq, hdx_t]
        dsimp only [X]
        ring
      rw [hf_eq]
      exact ((hexp.smul (-1)).isStronglyPredictable_X).add hdet.isStronglyPredictable_drift
    have hg_pred (j : Fin 2) : IsStronglyPredictable ℱ
        (fun t ω ↦ (closedLoopSDE csys).g (t : ℝ) (stateAt X t ω) i j) := by
      have hg_eq : (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
            (closedLoopSDE csys).g (t : ℝ) (stateAt X t ω) i j) =
          fun (t : ℝ≥0) _ ↦ Real.exp (-(t : ℝ)) * (if i = j then (1 : ℝ) else 0) := by
        ext t ω
        simp [csys, Matrix.one_apply]
      rw [hg_eq]
      exact (IsFilteredMultiItoProcess.of_hasDerivAt hB hcB
        (fun r : ℝ ↦ Real.exp (-r) * (if i = j then (1 : ℝ) else 0))
        (fun r : ℝ ↦ -Real.exp (-r) * (if i = j then (1 : ℝ) else 0))
        (fun r ↦ (((hasDerivAt_id r).neg.exp).mul_const
          (if i = j then (1 : ℝ) else 0)).congr_deriv (by simp))
        ((Real.continuous_exp.comp continuous_neg).neg.mul
          continuous_const)).isStronglyPredictable_X
    have hX_pred : IsStronglyPredictable ℱ (X i) := by
      have hX_eq : X i = (fun (t : ℝ≥0) ω ↦ Real.exp (-1 * (t : ℝ)) * B i t ω) +
          fun (t : ℝ≥0) _ ↦ x_coord (t : ℝ) := by
        ext t ω
        simp [X, hxc_eq]
      rw [hX_eq]
      exact hsum.isStronglyPredictable_X
    refine hsum.congr_ae hX_pred hf_pred hg_pred
      (.of_forall fun ω t ↦ by simp [X, hxc_eq])
      (.of_forall fun _ ↦ by
        fin_cases i <;> simp [x_coord, X₀, e₀, e₁, EuclideanSpace.single])
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        have hdx_t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hdx_eq_f (t : ℝ))
        simp only [closedLoopSDE_u] at hdx_t ⊢
        rw [hf_closed] at hdx_t ⊢
        change Real.exp (-1 * (t : ℝ)) * (-1 * B i t ω + 0) + dx_coord (t : ℝ) =
          -(stateAt X t ω i) + u_in (t : ℝ) i
        change dx_vec (t : ℝ) i = -(x (t : ℝ) i) + u_in (t : ℝ) i at hdx_t
        rw [stateAt_apply, hdxc_eq, hdx_t]
        dsimp only [X]
        ring)
      (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun t ↦ by
        simp only [add_zero, closedLoopSDE_g, csys, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, neg_one_mul, eq_comm])
  have hassoc : AssociatedTrajectories (closedLoopSDE csys) ℱ B P T X₀ X x :=
    { ito_coord := hX_ito
      det_init := by
        ext i; fin_cases i <;> simp [x, X₀, e₀, e₁, EuclideanSpace.single]
      det_deriv := fun t _ ↦ (hx_deriv_all t).congr_deriv (hdx_eq_f t)
      det_deriv_cont := by
        have hc : Continuous (fun t : ℝ ↦ dx_vec t) :=
          continuous_const.add (Real.continuous_sin.neg.smul continuous_const)
        exact hc.continuousOn.congr fun t _ ↦ (hdx_eq_f t).symm }
  have hg : HasUniformDiffusionBound (closedLoopSDE csys) T σ :=
    { sigma_pos := by norm_num [σ]
      diffusion_le := fun t ht _ ↦ by
        simp only [closedLoopSDE_g, csys, σ, one_pow, one_smul, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.mul_smul, mul_one, smul_smul]
        have hexp_le : Real.exp (-t) * Real.exp (-t) ≤ 1 := by
          rw [← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by linarith [ht.1])
        rw [Matrix.le_iff]
        have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            (Real.exp (-t) * Real.exp (-t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (1 - Real.exp (-t) * Real.exp (-t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; simp [sub_mul]
        rw [hsub]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hexp_le) }
  have hA₀_symm : A₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA₀_posDef : A₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA₀_symm, fun v hv ↦ ?_⟩
    have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv
      ext i
      fin_cases i <;> simp [h0]
    have hsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases hnz with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hquad : star v ⬝ᵥ A₀ *ᵥ v = (v 0 + v 1) ^ 2 + (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hA₀_apply,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hquad]
    linarith [sq_nonneg (v 0 + v 1)]
  have hA₀_ge_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A₀ := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [hA₀_apply], fun v ↦ ?_⟩
    have hquad : star v ⬝ᵥ (A₀ - 1) *ᵥ v = (v 0 + v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        hA₀_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hquad]
    exact sq_nonneg _
  have hcon : IsTimeVaryingContracting (closedLoopSDE csys) T c M Mdot Jf :=
    { metric_posDef := fun _ _ ↦ hA₀_posDef.smul (by positivity)
      metric_hasDerivAt := fun t _ ↦ by
        have hd := ((hasDerivAt_id t).neg.exp.const_add 1).smul_const A₀
        refine hd.congr_deriv ?_
        ext i j
        simp [Mdot]
      metric_deriv_cont :=
        ((Real.continuous_exp.comp continuous_neg).neg.smul continuous_const).continuousOn
      rate_cont := continuousOn_const
      drift_cont := by
        have hu_c : Continuous u_in :=
          ((continuous_const.add continuous_id).smul continuous_const).add
            ((Real.continuous_cos.sub Real.continuous_sin).smul continuous_const)
        have hf_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -p.2 + u_in p.1) :=
          continuous_snd.neg.add (hu_c.comp continuous_fst)
        exact hf_c.continuousOn.congr fun p _ ↦ hf_closed p.1 p.2
      drift_hasFDerivAt := fun t _ y ↦ by
        have heq_fn : (fun z ↦ (closedLoopSDE csys).f t z ((closedLoopSDE csys).u t)) =
            fun z ↦ -z + u_in t := funext (hf_closed t)
        rw [heq_fn]
        refine ((hasFDerivAt_id y).neg.add_const (u_in t)).congr_fderiv ?_
        ext v i
        simp [Jf]
      jacobian_cont := continuousOn_const
      contraction_lmi := fun t _ y ↦ by
        rw [Matrix.le_iff]
        have hdiff : (2 * c t) • M t -
            ((Jf t y ((closedLoopSDE csys).u t))ᵀ * M t +
              M t * Jf t y ((closedLoopSDE csys).u t) + Mdot t) =
            Real.exp (-t) • A₀ := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Jf, M, Mdot, c, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
              Matrix.transpose_neg, Matrix.transpose_one, neg_mul, one_mul, mul_neg, mul_one,
              Matrix.neg_apply, hA₀_apply, smul_eq_mul] <;> ring
        rw [hdiff]
        exact (hA₀_posDef.smul (Real.exp_pos (-t))).posSemidef }
  have hstrong : IsStronglyContracting (closedLoopSDE csys) T c M Mdot Jf :=
    isStronglyContracting_iff.mpr ⟨hcon, fun _ _ ↦ by norm_num [c]⟩
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hΔt : 0 < Δt := by norm_num [Δt]
  have hthm1 := singleTime_concentration_bound hassoc hg hcon le_rfl hδ0 hδ1 hε0 hε1
  have hthm2 := trajectory_concentration_bound hassoc hg hcon hδ0 hδ1 hε0 hε1
  have hthm3 := stronglyContracting_trajectory_bound hassoc hg hstrong hΔt hδ0 hδ1 hε0 hε1
  have herode : ∀ t ≤ T, x (t : ℝ) ∈ euclideanMinkowskiErosion C
      (stronglyContractingTubeRadius (n := 2) M σ c δ ε Δt (T : ℝ) (t : ℝ) /
        Real.sqrt (M (t : ℝ)).lambdaMin) := by
    intro t ht
    rw [mem_euclideanMinkowskiErosion_iff]
    intro e he
    have ht_Icc : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hpd_t := hcon.metric_posDef (t : ℝ) ht_Icc
    have hM_ge_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M (t : ℝ) := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A₀ := hA₀_ge_one
        _ = (1 : ℝ) • A₀ := (one_smul ℝ A₀).symm
        _ ≤ (1 + Real.exp (-(t : ℝ))) • A₀ := by
            rw [Matrix.le_iff]
            have hsub : (1 + Real.exp (-(t : ℝ))) • A₀ - (1 : ℝ) • A₀ =
                Real.exp (-(t : ℝ)) • A₀ := by
              ext i j; simp [add_mul]
            rw [hsub]
            exact (hA₀_posDef.smul (Real.exp_pos _)).posSemidef
    have hlam_ge_one : 1 ≤ (M (t : ℝ)).lambdaMin :=
      (hpd_t.posSemidef.isHermitian.le_lambdaMin_iff_smul_one_le 1).mpr
        (by simpa using hM_ge_one)
    have hsqrt_lam_ge_one : 1 ≤ Real.sqrt (M (t : ℝ)).lambdaMin := by
      simpa using Real.sqrt_le_sqrt hlam_ge_one
    have hint_cont : ContinuousOn
        (fun τ : ℝ ↦ effectiveDiffusionBound M σ τ ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c τ))
        (Set.Icc 0 (T : ℝ)) := by
      have hM_c : ContinuousOn M (Set.Icc 0 (T : ℝ)) :=
        fun s hs ↦ (hcon.metric_hasDerivAt s hs).continuousAt.continuousWithinAt
      have hc_u : ContinuousOn c (Set.uIcc 0 (T : ℝ)) := by
        rw [Set.uIcc_of_le T.coe_nonneg]; exact hcon.rate_cont
      have hψ_c : ContinuousOn (cumulativeContractionRate c) (Set.Icc 0 (T : ℝ)) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (hc_u.integrableOn_uIcc (μ := MeasureTheory.volume))
        have hfeq : cumulativeContractionRate c = fun s ↦ ∫ τ in (0 : ℝ)..s, c τ :=
          funext (cumulativeContractionRate_def c)
        rw [hfeq, ← Set.uIcc_of_le T.coe_nonneg]
        exact hprim
      have hnorm_c : ContinuousOn
          (fun s : ℝ ↦ ‖M s‖ * σ ^ 2 * Real.exp (-2 * cumulativeContractionRate c s))
          (Set.Icc 0 (T : ℝ)) :=
        ((continuous_norm.comp_continuousOn hM_c).mul continuousOn_const).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_c))
      refine hnorm_c.congr fun s hs ↦ ?_
      have hpsd_s : (M s).PosSemidef := (hcon.metric_posDef s hs).posSemidef
      dsimp only
      rw [effectiveDiffusionBound_def, mul_pow, Real.sq_sqrt hpsd_s.lambdaMax_nonneg,
        hpsd_s.lambdaMax_eq_norm]
    have hgInt_nn (τ : ℝ) :
        0 ≤ effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hΨ_le : scaledDiffusionEnergy M σ c (t : ℝ) ≤ scaledDiffusionEnergy M σ c (T : ℝ) := by
      rw [scaledDiffusionEnergy_def, scaledDiffusionEnergy_def]
      have hs1 : Set.Icc (0 : ℝ) (t : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
        fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht_Icc.2⟩
      have hs2 : Set.Icc (t : ℝ) (T : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
        fun τ hτ ↦ ⟨t.coe_nonneg.trans hτ.1, hτ.2⟩
      have hi1 := (hint_cont.mono hs1).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
        t.coe_nonneg
      have hi2 := (hint_cont.mono hs2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
        ht_Icc.2
      have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht_Icc.2
        fun τ _ ↦ hgInt_nn τ
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      linarith
    have hseg_le : segmentDiffusionEnergy M σ c Δt (T : ℝ) (t : ℝ) ≤
        scaledDiffusionEnergy M σ c (T : ℝ) := by
      obtain ⟨ha0, ha_t, ht_b, hb_T⟩ := subinterval_bounds hΔt ht_Icc
      have hab : subintervalStart (T : ℝ) Δt (t : ℝ) ≤ subintervalEnd (T : ℝ) Δt (t : ℝ) :=
        ha_t.trans ht_b
      rw [segmentDiffusionEnergy_def, scaledDiffusionEnergy_def]
      have hs1 : Set.Icc (0 : ℝ) (subintervalStart (T : ℝ) Δt (t : ℝ)) ⊆ Set.Icc 0 (T : ℝ) :=
        fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (hab.trans hb_T)⟩
      have hs2 : Set.Icc (subintervalStart (T : ℝ) Δt (t : ℝ))
          (subintervalEnd (T : ℝ) Δt (t : ℝ)) ⊆ Set.Icc 0 (T : ℝ) :=
        fun τ hτ ↦ ⟨ha0.trans hτ.1, hτ.2.trans hb_T⟩
      have hs3 : Set.Icc (subintervalEnd (T : ℝ) Δt (t : ℝ)) (T : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
        fun τ hτ ↦ ⟨(ha0.trans hab).trans hτ.1, hτ.2⟩
      have hi1 := (hint_cont.mono hs1).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ha0
      have hi2 := (hint_cont.mono hs2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
      have hi3 := (hint_cont.mono hs3).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb_T
      have hnn1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ha0
        fun τ _ ↦ hgInt_nn τ
      have hnn3 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hb_T
        fun τ _ ↦ hgInt_nn τ
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      linarith
    have hexp_le1 : Real.exp (2 * cumulativeContractionRate c (t : ℝ)) ≤ 1 := by
      have hpsi : cumulativeContractionRate c (t : ℝ) = -(t : ℝ) := by
        simp [cumulativeContractionRate_def, c]
      rw [hpsi]
      exact Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])
    have hΨ_t_nn : 0 ≤ scaledDiffusionEnergy M σ c (t : ℝ) := by
      rw [scaledDiffusionEnergy_def]
      exact intervalIntegral.integral_nonneg t.coe_nonneg fun τ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have htube_le_R₀ :
        stronglyContractingTubeRadius (n := 2) M σ c δ ε Δt (T : ℝ) (t : ℝ) ≤ R₀ := by
      rw [stronglyContractingTubeRadius_def]
      have hs1 : Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
          scaledDiffusionEnergy M σ c (t : ℝ)) ≤
          Real.sqrt (scaledDiffusionEnergy M σ c (T : ℝ)) :=
        Real.sqrt_le_sqrt ((mul_le_of_le_one_left hΨ_t_nn hexp_le1).trans hΨ_le)
      have hs2 : Real.sqrt (segmentDiffusionEnergy M σ c Δt (T : ℝ) (t : ℝ)) ≤
          Real.sqrt (scaledDiffusionEnergy M σ c (T : ℝ)) :=
        Real.sqrt_le_sqrt hseg_le
      have hk_nn : 0 ≤ Real.sqrt (epsOne ε * (2 : ℝ) +
          epsTwo ε * Real.log (2 * (subintervalCount (T : ℝ) Δt : ℝ) / δ)) :=
        Real.sqrt_nonneg _
      dsimp only [R₀]
      nlinarith
    have he_le_R₀ : ‖e‖ ≤ max 0 R₀ := by
      have hdiv_le : stronglyContractingTubeRadius (n := 2) M σ c δ ε Δt (T : ℝ) (t : ℝ) /
          Real.sqrt (M (t : ℝ)).lambdaMin ≤ max 0 R₀ := by
        calc stronglyContractingTubeRadius (n := 2) M σ c δ ε Δt (T : ℝ) (t : ℝ) /
              Real.sqrt (M (t : ℝ)).lambdaMin
            ≤ max 0 R₀ / Real.sqrt (M (t : ℝ)).lambdaMin :=
              div_le_div_of_nonneg_right (htube_le_R₀.trans (le_max_right 0 R₀))
                (by linarith)
          _ ≤ max 0 R₀ / 1 :=
              div_le_div_of_nonneg_left (le_max_left 0 R₀) zero_lt_one hsqrt_lam_ge_one
          _ = max 0 R₀ := div_one _
      exact he.trans hdiv_le
    have hx_le3 : ‖x (t : ℝ)‖ ≤ 3 := by
      have hsq : ‖x (t : ℝ)‖ ^ 2 ≤ 9 := by
        have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
        have ht1 : (t : ℝ) ≤ 1 := by simpa [T] using ht_Icc.2
        have hcos : Real.cos (t : ℝ) ^ 2 ≤ 1 := Real.cos_sq_le_one (t : ℝ)
        have h0 : x (t : ℝ) 0 = 1 + (t : ℝ) := by simp [x, e₀, e₁, EuclideanSpace.single]
        have h1 : x (t : ℝ) 1 = Real.cos (t : ℝ) := by simp [x, e₀, e₁, EuclideanSpace.single]
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, h0, h1]
        nlinarith
      nlinarith [norm_nonneg (x (t : ℝ))]
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x (t : ℝ) + e‖ ≤ ‖x (t : ℝ)‖ + ‖e‖ := norm_add_le _ _
      _ ≤ 3 + max 0 R₀ := add_le_add hx_le3 he_le_R₀
  have hsafety := euclideanSetErosion_trajectory_safety csys hassoc hg hstrong hΔt
    hδ0 hδ1 hε0 hε1 C herode
  exact ⟨hX₀_ne, hu0_ne, hg0_ne, hM01_ne, hMdot0_ne, hC_ne, hassoc, hg, hstrong,
    hthm1, hthm2, hthm3, hsafety⟩

end Papers.arxiv_2604_01403
