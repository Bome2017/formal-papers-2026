module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anutam Srinivasan, Antoine Leeman, Glen
   Chou, "Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized
   System Level Synthesis", arXiv:2602.12047 (v1), https://arxiv.org/abs/2602.12047. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nonlinear Discrete-Time Dynamics, Constraint Sets, and Benchmark Models

Foundational Euclidean state-control spaces, nonlinear dynamics residual decomposition,
pointwise inequality constraint sets, Euclidean unit balls, forward Euler discretization, and the
4D Dubins car and 12D quadcopter benchmark vector fields for `arXiv:2602.12047v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12047.StateVec`, `Papers.arxiv_2602_12047.ControlVec`,
  `Papers.arxiv_2602_12047.JointVec`, `Papers.arxiv_2602_12047.toJointVec`,
  `Papers.arxiv_2602_12047.jointDist`: Euclidean state, control, and joint $\ell_2$ spaces.
- `Papers.arxiv_2602_12047.dynamicsError`, `Papers.arxiv_2602_12047.feasibleSet`,
  `Papers.arxiv_2602_12047.unitBall`: dynamics residual $\varepsilon = f - \hat f$, pointwise
  state-control constraint set $\mathcal{F}$, and unit $\ell_2$-ball $\mathcal{B}^m$.
- `Papers.arxiv_2602_12047.eulerStep`, `Papers.arxiv_2602_12047.dubinsCarVecField`,
  `Papers.arxiv_2602_12047.dubinsOodVecField`,
  `Papers.arxiv_2602_12047.dubinsActiveUncertVecField`,
  `Papers.arxiv_2602_12047.dubinsFrictionVecField`,
  `Papers.arxiv_2602_12047.dubinsFeasibleConstraints`: 4D Dubins car in-domain and OOD models.
- `Papers.arxiv_2602_12047.QuadcopterPhys`, `Papers.arxiv_2602_12047.defaultQuadcopterPhys`,
  `Papers.arxiv_2602_12047.quadcopterVecField`,
  `Papers.arxiv_2602_12047.quadcopterNominalVecField`: 12D quadcopter dynamics and hover
  equilibrium.

## Source correspondence

In `l4dc2026-sample.tex` (`arXiv:2602.12047v1`):
- `\label{sec:preliminaries}`, `\label{eq:constraints}`:
  `StateVec`, `ControlVec`, `JointVec`, `dynamicsError`, `feasibleSet`, `unitBall`.
- `\label{sec:results}` (line 697): `dubinsFeasibleConstraints`, `dubinsFeasibleOffsets`,
  `mem_feasibleSet_dubins_iff`.
- `\label{app:car_dyn}`, `\label{eq:w_attr}`:
  `eulerStep`, `dubinsCarVecField`, `dubinsOodVecField`, `dubinsActiveUncertVecField`,
  `dubinsFrictionVecField`.
- `\label{app:quad_dyn}`: `QuadcopterPhys`, `defaultQuadcopterPhys`, `quadFallAccel`,
  `quadcopterVecField`, `quadcopterNominalVecField`.

## Formalization notes

None in this module; see `Papers/arxiv_2602_12047/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Metric Real Set WithLp

namespace Papers.arxiv_2602_12047

/-! ### 1. Euclidean state, control, and joint $\ell_2$ spaces -/

/-- Euclidean state space $\mathbb{R}^{n_x}$ equipped with the standard $\ell_2$ norm. -/
abbrev StateVec (nx : ℕ) : Type := EuclideanSpace ℝ (Fin nx)

/-- Euclidean control space $\mathbb{R}^{n_u}$ equipped with the standard $\ell_2$ norm. -/
abbrev ControlVec (nu : ℕ) : Type := EuclideanSpace ℝ (Fin nu)

/-- Joint state-control space $\mathbb{R}^{n_x} \times \mathbb{R}^{n_u}$ equipped with the
Euclidean $\ell_2$ product norm $\|(x, u)\|_2 = \sqrt{\|x\|_2^2 + \|u\|_2^2}$. -/
abbrev JointVec (nx nu : ℕ) : Type := WithLp 2 (StateVec nx × ControlVec nu)

/-- Embeds a state-control pair `(x, u)` into the joint $\ell_2$ space `JointVec nx nu`. -/
def toJointVec {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) : JointVec nx nu :=
  toLp 2 (x, u)

/-- Unfolding lemma for `toJointVec`. -/
theorem toJointVec_def {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    toJointVec x u = toLp 2 (x, u) := rfl

@[simp, grind =]
theorem fst_toJointVec {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    WithLp.fst (toJointVec x u) = x := rfl

@[simp, grind =]
theorem snd_toJointVec {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    WithLp.snd (toJointVec x u) = u := rfl

theorem ofLp_fst_toJointVec {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    (ofLp (toJointVec x u)).1 = x := rfl

theorem ofLp_snd_toJointVec {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    (ofLp (toJointVec x u)).2 = u := rfl

@[simp, grind =]
theorem toJointVec_zero (nx nu : ℕ) : toJointVec (0 : StateVec nx) (0 : ControlVec nu) = 0 := rfl

theorem toJointVec_sub {nx nu : ℕ} (x₁ x₂ : StateVec nx) (u₁ u₂ : ControlVec nu) :
    toJointVec x₁ u₁ - toJointVec x₂ u₂ = toJointVec (x₁ - x₂) (u₁ - u₂) := rfl

/-- Squared Euclidean norm of `toJointVec x u` equals `‖x‖ ^ 2 + ‖u‖ ^ 2`. -/
theorem norm_toJointVec_sq {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    ‖toJointVec x u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
  simpa [toJointVec_def] using prod_norm_sq_eq_of_L2 (x := toLp 2 (x, u))

/-- Joint Euclidean distance $\|[x_1^\top, u_1^\top] - [x_2^\top, u_2^\top]\|_2$ between two
state-control pairs. -/
def jointDist {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) : ℝ :=
  ‖toJointVec x₁ u₁ - toJointVec x₂ u₂‖

/-- Unfolding lemma for `jointDist`. -/
theorem jointDist_def {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) :
    jointDist x₁ u₁ x₂ u₂ = ‖toJointVec x₁ u₁ - toJointVec x₂ u₂‖ := rfl

@[simp, grind =]
theorem jointDist_self {nx nu : ℕ} (x : StateVec nx) (u : ControlVec nu) :
    jointDist x u x u = 0 := by
  simp [jointDist_def]

theorem jointDist_nonneg {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) :
    0 ≤ jointDist x₁ u₁ x₂ u₂ :=
  norm_nonneg _

theorem jointDist_comm {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) :
    jointDist x₁ u₁ x₂ u₂ = jointDist x₂ u₂ x₁ u₁ := by
  rw [jointDist_def, jointDist_def, norm_sub_rev]

theorem jointDist_eq_dist {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) :
    jointDist x₁ u₁ x₂ u₂ = dist (toJointVec x₁ u₁) (toJointVec x₂ u₂) :=
  (dist_eq_norm _ _).symm

/-- Squared joint distance decomposes into state and control Euclidean norm squares. -/
theorem jointDist_sq {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) :
    jointDist x₁ u₁ x₂ u₂ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 := by
  rw [jointDist_def, toJointVec_sub, norm_toJointVec_sq]

/-- Explicit square-root formula for `jointDist`. -/
theorem jointDist_eq_sqrt {nx nu : ℕ} (x₁ : StateVec nx) (u₁ : ControlVec nu)
    (x₂ : StateVec nx) (u₂ : ControlVec nu) :
    jointDist x₁ u₁ x₂ u₂ = √(‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by
  rw [← Real.sqrt_sq (jointDist_nonneg x₁ u₁ x₂ u₂), jointDist_sq]

/-! ### 2. Nonlinear dynamics error, constraint sets, and unit $\ell_2$-ball -/

/-- Dynamics prediction residual $\varepsilon(x, u) := f(x, u) - \hat f(x, u)$ between the true
unknown dynamics `f` and learned model `fHat`. -/
def dynamicsError {nx nu : ℕ}
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) : StateVec nx :=
  f x u - fHat x u

/-- Unfolding lemma for `dynamicsError`. -/
theorem dynamicsError_def {nx nu : ℕ}
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    dynamicsError f fHat x u = f x u - fHat x u := rfl

/-- Additive decomposition $f(x, u) = \hat f(x, u) + \varepsilon(x, u)$ of the true dynamics. -/
@[simp, grind =]
theorem add_dynamicsError {nx nu : ℕ}
    (f fHat : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    fHat x u + dynamicsError f fHat x u = f x u :=
  add_sub_cancel _ _

/-- Pointwise state-control feasible set
$\mathcal{F} := \{(x, u) \mid \forall i,\, g_i(x, u) + b_i \le 0\}$. -/
def feasibleSet {nx nu nc : ℕ}
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ) :
    Set (StateVec nx × ControlVec nu) :=
  {xu | ∀ i : Fin nc, g i xu.1 xu.2 + b i ≤ 0}

/-- Unfolding lemma for `feasibleSet`. -/
theorem feasibleSet_def {nx nu nc : ℕ}
    (g : Fin nc → StateVec nx → ControlVec nu → ℝ) (b : Fin nc → ℝ) :
    feasibleSet g b = {xu | ∀ i : Fin nc, g i xu.1 xu.2 + b i ≤ 0} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {nx nu nc : ℕ}
    {g : Fin nc → StateVec nx → ControlVec nu → ℝ} {b : Fin nc → ℝ}
    {x : StateVec nx} {u : ControlVec nu} :
    (x, u) ∈ feasibleSet g b ↔ ∀ i : Fin nc, g i x u + b i ≤ 0 := Iff.rfl

/-- Closed unit $\ell_2$-ball $\mathcal{B}^m \subseteq \mathbb{R}^m$. -/
def unitBall (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Metric.closedBall 0 1

/-- Unfolding lemma for `unitBall`. -/
theorem unitBall_def (m : ℕ) :
    unitBall m = Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := rfl

@[simp, grind =]
theorem mem_unitBall_iff {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} :
    ξ ∈ unitBall m ↔ ‖ξ‖ ≤ 1 := by
  simp [unitBall_def]

theorem zero_mem_unitBall (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ unitBall m := by
  simp

theorem neg_mem_unitBall {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ unitBall m) :
    -ξ ∈ unitBall m := by
  simpa using hξ

theorem isBounded_unitBall (m : ℕ) : Bornology.IsBounded (unitBall m) :=
  Metric.isBounded_closedBall

/-- Forward Euler discretization $x + \Delta t \cdot F(x, u)$ of a continuous-time vector field
`F` with step size `dt`. -/
def eulerStep {nx nu : ℕ} (dt : ℝ)
    (F : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) : StateVec nx :=
  x + dt • F x u

/-- Unfolding lemma for `eulerStep`. -/
theorem eulerStep_def {nx nu : ℕ} (dt : ℝ)
    (F : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    eulerStep dt F x u = x + dt • F x u := rfl

@[simp, grind =]
theorem eulerStep_zero {nx nu : ℕ}
    (F : StateVec nx → ControlVec nu → StateVec nx)
    (x : StateVec nx) (u : ControlVec nu) :
    eulerStep 0 F x u = x := by
  simp [eulerStep_def]

/-! ### 3. 4D Dubins' car in-domain and out-of-distribution dynamics models -/

/-- Nominal 4D Dubins' car continuous-time vector field on state $x = [p_x, p_y, \theta, v]^\top$
and control $u = [\omega, a]^\top$:
$[\dot p_x, \dot p_y, \dot\theta, \dot v]^\top = [v\cos\theta, v\sin\theta, \omega, a]^\top$. -/
def dubinsCarVecField (x : StateVec 4) (u : ControlVec 2) : StateVec 4 :=
  toLp 2 ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2), u 0, u 1]

/-- Unfolding lemma for `dubinsCarVecField`. -/
theorem dubinsCarVecField_def (x : StateVec 4) (u : ControlVec 2) :
    dubinsCarVecField x u =
      toLp 2 ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2), u 0, u 1] := rfl

/-- Squared planar distance $d^2 = (p_x - 2.5)^2 + p_y^2$ from the Dubins obstacle center
$(2.5, 0)$. -/
def dubinsObsDistSq (x : StateVec 4) : ℝ :=
  (x 0 - 5 / 2) ^ 2 + (x 1) ^ 2

theorem dubinsObsDistSq_def (x : StateVec 4) :
    dubinsObsDistSq x = (x 0 - 5 / 2) ^ 2 + (x 1) ^ 2 := rfl

theorem dubinsObsDistSq_nonneg (x : StateVec 4) : 0 ≤ dubinsObsDistSq x := by
  rw [dubinsObsDistSq_def]; positivity

/-- Bearing angle $\theta_a = \mathrm{atan2}(p_y, p_x)$ in the Dubins OOD steering perturbation. -/
def dubinsObsAngle (x : StateVec 4) : ℝ :=
  Real.arctan2 (x 1) (x 0)

/-- Wrapped heading difference
$\Delta\theta_{\mathrm{norm}} = \mathrm{atan2}(\sin(\theta_a - \theta), \cos(\theta_a - \theta))$.
-/
def dubinsWrappedHeadingDiff (x : StateVec 4) : ℝ :=
  Real.arctan2 (Real.sin (dubinsObsAngle x - x 2)) (Real.cos (dubinsObsAngle x - x 2))

/-- Unregularized OOD attractive steering rate $\omega_{\mathrm{attr}} = (k_{\mathrm{attr}} / d^2)
\Delta\theta_{\mathrm{norm}}$. -/
def dubinsAttractiveOmega (kAttr : ℝ) (x : StateVec 4) : ℝ :=
  (kAttr / dubinsObsDistSq x) * dubinsWrappedHeadingDiff x

/-- Out-of-distribution Dubins' car vector field adding attractive steering on $|p_y| < 6$. -/
def dubinsOodVecField (kAttr : ℝ) (x : StateVec 4) (u : ControlVec 2) : StateVec 4 :=
  toLp 2 ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2),
    (if |x 1| < 6 then dubinsAttractiveOmega kAttr x else 0) + u 0, u 1]

/-- Outside the OOD strip $|p_y| < 6$, `dubinsOodVecField` agrees identically with the nominal
Dubins' car dynamics `dubinsCarVecField`. -/
theorem dubinsOodVecField_eq_of_le (kAttr : ℝ) {x : StateVec 4} (u : ControlVec 2)
    (hpy : 6 ≤ |x 1|) :
    dubinsOodVecField kAttr x u = dubinsCarVecField x u := by
  have hnot : ¬ |x 1| < 6 := not_lt.mpr hpy
  ext i; fin_cases i <;> simp [dubinsOodVecField, dubinsCarVecField, hnot]

/-- Singularity-regularized attractive steering rate
$\tilde\omega_{\mathrm{attr}} = (k_{\mathrm{attr}} / (d^2 + 0.1))\,\Delta\theta_{\mathrm{norm}}$
used in the active uncertainty reduction benchmark. -/
def dubinsRegAttractiveOmega (kAttr : ℝ) (x : StateVec 4) : ℝ :=
  (kAttr / (dubinsObsDistSq x + 1 / 10)) * dubinsWrappedHeadingDiff x

/-- Strict positivity of the regularized denominator $d^2 + 0.1 > 0$ for all states `x`. -/
theorem dubinsObsDistSq_add_tenth_pos (x : StateVec 4) :
    0 < dubinsObsDistSq x + 1 / 10 := by
  linarith [dubinsObsDistSq_nonneg x]

/-- Active-uncertainty benchmark Dubins' car vector field with regularized attractive steering and
radial cosine friction inside $d^2 < 1$. -/
def dubinsActiveUncertVecField (kAttr : ℝ) (x : StateVec 4) (u : ControlVec 2) : StateVec 4 :=
  toLp 2 ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2),
    (if dubinsObsDistSq x < 1 then dubinsRegAttractiveOmega kAttr x else 0) + u 0,
    (if dubinsObsDistSq x < 1 then -(1 + Real.cos (Real.pi * √(dubinsObsDistSq x))) else 0) + u 1]

/-- Outside the unseen disk $d^2 < 1$, `dubinsActiveUncertVecField` agrees identically with
`dubinsCarVecField`. -/
theorem dubinsActiveUncertVecField_eq_of_le (kAttr : ℝ) {x : StateVec 4} (u : ControlVec 2)
    (hd : 1 ≤ dubinsObsDistSq x) :
    dubinsActiveUncertVecField kAttr x u = dubinsCarVecField x u := by
  have hnot : ¬ dubinsObsDistSq x < 1 := not_lt.mpr hd
  ext i; fin_cases i <;> simp [dubinsActiveUncertVecField, dubinsCarVecField, hnot]

/-- Gaussian slippage term $a_{\mathrm{slip}}(p_y) = 0.7 e^{-2 p_y^2}$ in the friction-car model. -/
def dubinsSlippage (py : ℝ) : ℝ :=
  (7 / 10 : ℝ) * Real.exp (-2 * py ^ 2)

/-- Disjoint-domain friction-car vector field with spatially varying friction across the state
space and attractive steering plus slippage on $|p_y| < 2$. -/
def dubinsFrictionVecField (kAttr : ℝ) (x : StateVec 4) (u : ControlVec 2) : StateVec 4 :=
  toLp 2 ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2),
    (if |x 1| < 2 then dubinsAttractiveOmega kAttr x else 0) + u 0,
    u 1 - sign (x 3) * ((1 / 10 : ℝ) * Real.cos ((2 * Real.pi / 5) * x 1) + 1 / 10 -
      if |x 1| < 2 then dubinsSlippage (x 1) else 0)]

/-- Inequality constraint functions $g_0, \dots, g_4$ encoding the Dubins car feasible set
$p_x \in [0, 5]$, $p_y \in [-5, 5]$, and $\|[p_x, p_y]^\top - [2.5, 0]^\top\|_2 \ge 1$. -/
def dubinsFeasibleConstraints : Fin 5 → StateVec 4 → ControlVec 2 → ℝ :=
  ![fun x _ ↦ -x 0, fun x _ ↦ x 0, fun x _ ↦ -x 1, fun x _ ↦ x 1,
    fun x _ ↦ -√(dubinsObsDistSq x)]

/-- Constant offsets $b_0, \dots, b_4$ paired with `dubinsFeasibleConstraints`. -/
def dubinsFeasibleOffsets : Fin 5 → ℝ :=
  ![0, -5, -5, -5, 1]

/-- Exact characterization of the Dubins benchmark feasible set
$\mathcal{F} = \{(x, u) \mid p_x \in [0, 5],\, p_y \in [-5, 5],\,
\sqrt{(p_x - 2.5)^2 + p_y^2} \ge 1\}$. -/
theorem mem_feasibleSet_dubins_iff (x : StateVec 4) (u : ControlVec 2) :
    (x, u) ∈ feasibleSet dubinsFeasibleConstraints dubinsFeasibleOffsets ↔
      x 0 ∈ Set.Icc 0 5 ∧ x 1 ∈ Set.Icc (-5) 5 ∧ 1 ≤ √(dubinsObsDistSq x) := by
  rw [mem_feasibleSet_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [dubinsFeasibleConstraints, dubinsFeasibleOffsets, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_Icc]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hx0, hx5⟩, ⟨hy0, hy5⟩, hd⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Any state-control pair in the Dubins feasible set satisfies $d^2 > 0$ (in fact $d^2 \ge 1$),
ensuring the unregularized OOD steering denominator $d^2$ never vanishes on $\mathcal{F}$. -/
theorem dubinsObsDistSq_pos_of_mem_feasibleSet {x : StateVec 4} {u : ControlVec 2}
    (hx : (x, u) ∈ feasibleSet dubinsFeasibleConstraints dubinsFeasibleOffsets) :
    0 < dubinsObsDistSq x := by
  have hsqrt : 1 ≤ √(dubinsObsDistSq x) := ((mem_feasibleSet_dubins_iff x u).mp hx).2.2
  have h1 : 1 ≤ dubinsObsDistSq x := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ √(dubinsObsDistSq x) ^ 2 := pow_le_pow_left₀ zero_le_one hsqrt 2
      _ = dubinsObsDistSq x := Real.sq_sqrt (dubinsObsDistSq_nonneg x)
  linarith

/-- Non-emptiness of the Dubins benchmark feasible set, witnessed by the origin state
$x = [0, 0, 0, 0]^\top$ and zero control $u = 0$. -/
theorem exists_mem_feasibleSet_dubins :
    ∃ x : StateVec 4, ∃ u : ControlVec 2,
      (x, u) ∈ feasibleSet dubinsFeasibleConstraints dubinsFeasibleOffsets := by
  refine ⟨toLp 2 ![0, 0, 0, 0], 0, (mem_feasibleSet_dubins_iff _ _).mpr ?_⟩
  refine ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hd : (1 : ℝ) ≤ dubinsObsDistSq (toLp 2 ![0, 0, 0, 0]) := by
    simp [dubinsObsDistSq]
    norm_num
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(dubinsObsDistSq (toLp 2 ![0, 0, 0, 0])) := Real.sqrt_le_sqrt hd

/-! ### 4. 12D quadcopter dynamics model and hover equilibrium -/

/-- Physical inertial and gravitational parameters $(g, m, I_x, I_y, I_z)$ of the 12D quadcopter. -/
@[ext]
structure QuadcopterPhys where
  /-- Signed gravitational acceleration $g$ (e.g., $-9.81\,\mathrm{m/s^2}$). -/
  g : ℝ
  /-- Quadcopter mass $m$. -/
  m : ℝ
  /-- Roll principal moment of inertia $I_x$. -/
  Ix : ℝ
  /-- Pitch principal moment of inertia $I_y$. -/
  Iy : ℝ
  /-- Yaw principal moment of inertia $I_z$. -/
  Iz : ℝ

/-- Default 12D quadcopter physical parameters $g = -9.81$, $m = 1.0$, $I_x = 0.5$, $I_y = 0.1$,
and $I_z = 0.3$. -/
def defaultQuadcopterPhys : QuadcopterPhys where
  g := -981 / 100
  m := 1
  Ix := 1 / 2
  Iy := 1 / 10
  Iz := 3 / 10

/-- Squared spatial distance $d^2 = (p_x - 2.5)^2 + (p_y - 2.5)^2 + (p_z - 2.5)^2$ from the
quadcopter spherical obstacle center $(2.5, 2.5, 2.5)$. -/
def quadObsDistSq (x : StateVec 12) : ℝ :=
  (x 0 - 5 / 2) ^ 2 + (x 1 - 5 / 2) ^ 2 + (x 2 - 5 / 2) ^ 2

/-- Out-of-distribution downward acceleration perturbation
$a_{\mathrm{fall}} = (0.1 + 0.1\cos(2\pi d^2 - \pi))\,\mathbf{1}[d^2 < 1]$. -/
def quadFallAccel (x : StateVec 12) : ℝ :=
  if quadObsDistSq x < 1 then
    1 / 10 + (1 / 10) * Real.cos (2 * Real.pi * quadObsDistSq x - Real.pi)
  else 0

/-- 12D quadcopter continuous-time vector field with state
$[p_x, p_y, p_z, \psi, \theta, \phi, \dot p_x, \dot p_y, \dot p_z, p, q, r]^\top$ and control
$[u_1, u_2, u_3, u_4]^\top$, including the OOD falling perturbation `quadFallAccel`. -/
def quadcopterVecField (phys : QuadcopterPhys) (x : StateVec 12) (u : ControlVec 4) :
    StateVec 12 :=
  let ψ := x 3; let θ := x 4; let φ := x 5
  let vx := x 6; let vy := x 7; let vz := x 8
  let p := x 9; let q := x 10; let r := x 11
  toLp 2 ![
    vx,
    vy,
    vz,
    q * Real.sin φ / Real.cos θ + r * Real.cos φ / Real.cos θ,
    q * Real.cos φ - r * Real.sin φ,
    p + q * Real.sin φ * Real.tan θ + r * Real.cos φ * Real.tan θ,
    (u 0 / phys.m) * (Real.sin φ * Real.sin ψ + Real.cos φ * Real.cos ψ * Real.sin θ),
    (u 0 / phys.m) * (Real.cos ψ * Real.sin φ - Real.cos φ * Real.sin ψ * Real.sin θ),
    phys.g + (u 0 / phys.m) * (Real.cos φ * Real.cos θ) - quadFallAccel x,
    ((phys.Iy - phys.Iz) / phys.Ix) * q * r + u 1 / phys.Ix,
    ((phys.Iz - phys.Ix) / phys.Iy) * p * r + u 2 / phys.Iy,
    ((phys.Ix - phys.Iy) / phys.Iz) * p * q + u 3 / phys.Iz
  ]

/-- Nominal in-distribution 12D quadcopter vector field without the OOD falling term. -/
def quadcopterNominalVecField (phys : QuadcopterPhys) (x : StateVec 12) (u : ControlVec 4) :
    StateVec 12 :=
  let ψ := x 3; let θ := x 4; let φ := x 5
  let vx := x 6; let vy := x 7; let vz := x 8
  let p := x 9; let q := x 10; let r := x 11
  toLp 2 ![
    vx,
    vy,
    vz,
    q * Real.sin φ / Real.cos θ + r * Real.cos φ / Real.cos θ,
    q * Real.cos φ - r * Real.sin φ,
    p + q * Real.sin φ * Real.tan θ + r * Real.cos φ * Real.tan θ,
    (u 0 / phys.m) * (Real.sin φ * Real.sin ψ + Real.cos φ * Real.cos ψ * Real.sin θ),
    (u 0 / phys.m) * (Real.cos ψ * Real.sin φ - Real.cos φ * Real.sin ψ * Real.sin θ),
    phys.g + (u 0 / phys.m) * (Real.cos φ * Real.cos θ),
    ((phys.Iy - phys.Iz) / phys.Ix) * q * r + u 1 / phys.Ix,
    ((phys.Iz - phys.Ix) / phys.Iy) * p * r + u 2 / phys.Iy,
    ((phys.Ix - phys.Iy) / phys.Iz) * p * q + u 3 / phys.Iz
  ]

/-- Outside the OOD shell $d^2 < 1$, `quadcopterVecField` agrees identically with the in-domain
model `quadcopterNominalVecField`. -/
theorem quadcopterVecField_eq_nominal_of_le (phys : QuadcopterPhys) {x : StateVec 12}
    (u : ControlVec 4) (hd : 1 ≤ quadObsDistSq x) :
    quadcopterVecField phys x u = quadcopterNominalVecField phys x u := by
  have hfall : quadFallAccel x = 0 := by simp [quadFallAccel, not_lt.mpr hd]
  ext i; fin_cases i <;> simp [quadcopterVecField, quadcopterNominalVecField, hfall]

/-- Any level stationary state outside the OOD region ($d^2 \ge 1$) with thrust $u_1 = -m g$ and
zero torque inputs $u_2 = u_3 = u_4 = 0$ is an exact equilibrium of `quadcopterVecField`. -/
theorem quadcopterVecField_hover_eq_zero (phys : QuadcopterPhys) (hm : phys.m ≠ 0)
    (px py pz : ℝ) (hd : 1 ≤ (px - 5 / 2) ^ 2 + (py - 5 / 2) ^ 2 + (pz - 5 / 2) ^ 2) :
    let x : StateVec 12 := toLp 2 ![px, py, pz, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let u : ControlVec 4 := toLp 2 ![-phys.m * phys.g, 0, 0, 0]
    quadcopterVecField phys x u = 0 := by
  intro x u
  have hobs : 1 ≤ quadObsDistSq x := by simpa [quadObsDistSq, x] using hd
  have hfall : quadFallAccel x = 0 := by simp [quadFallAccel, not_lt.mpr hobs]
  have hz : -(phys.m * phys.g) / phys.m = -phys.g := by
    rw [neg_div, mul_div_cancel_left₀ _ hm]
  ext i
  fin_cases i <;> simp [quadcopterVecField, x, u, hfall, hz]

/-- Non-negativity of the squared spatial distance $d^2$ to the quadcopter obstacle center. -/
theorem quadObsDistSq_nonneg (x : StateVec 12) : 0 ≤ quadObsDistSq x := by
  rw [quadObsDistSq]
  positivity

/-- Inequality constraint function
$g_0(x, u) = -\sqrt{(p_x - 2.5)^2 + (p_y - 2.5)^2 + (p_z - 2.5)^2}$ for the 12D quadcopter
spherical obstacle avoidance region. -/
def quadFeasibleConstraints : Fin 1 → StateVec 12 → ControlVec 4 → ℝ :=
  ![fun x _ ↦ -√(quadObsDistSq x)]

/-- Constant offset $b_0 = 0.8$ paired with `quadFeasibleConstraints` to enforce $d \ge 0.8$. -/
def quadFeasibleOffsets : Fin 1 → ℝ :=
  ![4 / 5]

/-- Exact characterization of the 12D quadcopter spherical obstacle avoidance set
$\mathcal{F} = \{(x, u) \mid \sqrt{(p_x - 2.5)^2 + (p_y - 2.5)^2 + (p_z - 2.5)^2} \ge 0.8\}$. -/
theorem mem_feasibleSet_quad_iff (x : StateVec 12) (u : ControlVec 4) :
    (x, u) ∈ feasibleSet quadFeasibleConstraints quadFeasibleOffsets ↔
      4 / 5 ≤ √(quadObsDistSq x) := by
  rw [mem_feasibleSet_iff, Fin.forall_fin_one]
  simp only [quadFeasibleConstraints, quadFeasibleOffsets, Matrix.cons_val_zero]
  constructor <;> intro h <;> linarith

/-- Any state-control pair in the 12D quadcopter feasible set satisfies $d^2 > 0$. -/
theorem quadObsDistSq_pos_of_mem_feasibleSet {x : StateVec 12} {u : ControlVec 4}
    (hx : (x, u) ∈ feasibleSet quadFeasibleConstraints quadFeasibleOffsets) :
    0 < quadObsDistSq x := by
  have hsqrt : (4 / 5 : ℝ) ≤ √(quadObsDistSq x) := (mem_feasibleSet_quad_iff x u).mp hx
  have h1 : (4 / 5 : ℝ) ^ 2 ≤ quadObsDistSq x := by
    calc (4 / 5 : ℝ) ^ 2 ≤ √(quadObsDistSq x) ^ 2 := pow_le_pow_left₀ (by norm_num) hsqrt 2
      _ = quadObsDistSq x := Real.sq_sqrt (quadObsDistSq_nonneg x)
  linarith [show (0 : ℝ) < (4 / 5) ^ 2 by norm_num]

/-- Non-vanishing of the default quadcopter mass $m = 1 \ne 0$. -/
theorem defaultQuadcopterPhys_m_ne_zero : defaultQuadcopterPhys.m ≠ 0 := by
  norm_num [defaultQuadcopterPhys]

/-- Hover equilibrium at the origin $x = 0$ for `defaultQuadcopterPhys` under thrust
$u_1 = -m g$ and zero torques $u_2 = u_3 = u_4 = 0$. -/
theorem quadcopterVecField_default_hover_eq_zero :
    quadcopterVecField defaultQuadcopterPhys
      (toLp 2 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (toLp 2 ![-defaultQuadcopterPhys.m * defaultQuadcopterPhys.g, 0, 0, 0]) = 0 :=
  quadcopterVecField_hover_eq_zero defaultQuadcopterPhys defaultQuadcopterPhys_m_ne_zero 0 0 0
    (by norm_num)

end Papers.arxiv_2602_12047
