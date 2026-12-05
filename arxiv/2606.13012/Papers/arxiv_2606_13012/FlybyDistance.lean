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

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smoothed Separation, Step Regularization, and Flyby Distance Dynamics

This module formalizes the smoothed flyby-distance state variable, its $C^1$ piecewise quadratic
step regularization, sensitivity kernel, boundary initialization, steady-state lag and exponential
convergence under constant closing speed, post-flyby constancy, costate approximation, and the
exact Bang-Zero-Bang running minimum separation for Flyby Distance Pursuit in the plane
(`EuclideanSpace ℝ (Fin 2)`):

1. **Smoothed planar separation (`Dynamics.smoothedSep`)**:
   $\Delta r = \sqrt{\|r_a - r_g\|^2 + \delta^2}$ with symmetry, diagonal and zero-smoothing
   evaluations, sharp two-sided norm comparison bounds
   $\|r_a - r_g\| \le \Delta r \le \|r_a - r_g\| + |\delta|$, partial Fréchet derivatives with
   respect to $r_a$ and $r_g$, and time differentiation along smooth planar trajectories.
2. **Piecewise quadratic $\delta$-smoothed step (`Dynamics.smoothStep`,
   `Dynamics.smoothStepDeriv`)**: the $C^1$ transition function $\Theta(x)$ on $[-\delta, \delta]$
   and its continuous tent derivative $\Theta'(x) = \max(0, \delta - |x|) / \delta^2$, reflection
   symmetry $\Theta(-x) = 1 - \Theta(x)$, $[0, 1]$ range, monotonicity, global `HasDerivAt`, and
   `ContDiff ℝ 1`.
3. **Auxiliary flyby ODE, sensitivity kernel, steady-state lag, and costate approximation
   (`Dynamics.flybyRHS`, `Dynamics.flybyKernel`, `Dynamics.initialFlybyValue`,
   `Dynamics.steadyStateFlyby`, `Dynamics.approxCostateMu`)**: exact partial derivatives of
   $\dot{\mu} = -\Theta(\mu - \Delta r)(\mu - \Delta r) / \tau$, active/inactive regime identities,
   finite-width transition overshoot ($\mathrm{flybyKernel}(\delta, \delta / 2) = 9 / 8 > 1$ and
   $\mathrm{flybyKernel}(\delta, -\delta / 2) = -1 / 8 < 0$ within global bounds $[-1/6, 7/6]$),
   constant-closing-speed steady-state tracking and exponential decay $e^{-t/\tau}$, constancy when
   $\mu(t) + \delta \le \Delta r(t)$, and the piecewise exponential costate profile.
4. **Exact running minimum separation (`Dynamics.runningMinSep`)**:
   $\mu_{\mathrm{BZB}}(t) = \inf_{s \in [0, t]} \|r_a(s) - r_g(s)\|$ with attainment on compact
   intervals $[0, t]$, antitonicity on $[0, \infty)$, and post-flyby constancy on $[t_{\mathrm{fb}},
   t_f]$.

## Main declarations

* `Dynamics.smoothedSep`, `Dynamics.smoothedSep_symm`, `Dynamics.smoothedSep_le_norm_sub_add_abs`,
  `Dynamics.hasFDerivAt_smoothedSep_left`, `Dynamics.hasFDerivAt_smoothedSep_right`,
  `Dynamics.hasDerivAt_smoothedSep`.
* `Dynamics.smoothStep`, `Dynamics.smoothStepDeriv`, `Dynamics.smoothStepDeriv_eq_max`,
  `Dynamics.smoothStep_neg`, `Dynamics.monotone_smoothStep`, `Dynamics.hasDerivAt_smoothStep`,
  `Dynamics.continuous_smoothStepDeriv`, `Dynamics.contDiff_smoothStep`.
* `Dynamics.flybyRHS`, `Dynamics.flybyKernel`, `Dynamics.hasDerivAt_flybyRHS_mu`,
  `Dynamics.hasDerivAt_flybyRHS_sep`, `Dynamics.flybyKernel_half_delta`,
  `Dynamics.flybyKernel_neg_half_delta`, `Dynamics.initialFlybyValue`, `Dynamics.steadyStateFlyby`,
  `Dynamics.hasDerivAt_steadyStateFlyby`, `Dynamics.flyby_sub_steadyStateFlyby_eq_exp`,
  `Dynamics.flyby_eq_const_of_add_delta_le`, `Dynamics.approxCostateMu`.
* `Dynamics.runningMinSep`, `Dynamics.exists_mem_Icc_eq_runningMinSep`,
  `Dynamics.antitoneOn_runningMinSep`, `Dynamics.runningMinSep_eq_of_mem_Icc_of_eq`.

## Source correspondence

* Source file: `flyby_distance_pursuit.tex` (`arXiv:2606.13012v1`).
* `\label{sec:FlybyDistanceVariable}`, `\label{eq:mudynamics}` (lines 214–237):
  `Dynamics.smoothedSep`, `Dynamics.smoothStep`, `Dynamics.smoothStepDeriv`, `Dynamics.flybyRHS`,
  `Dynamics.hasDerivAt_smoothStep`, `Dynamics.contDiff_smoothStep`,
  `Dynamics.hasDerivAt_steadyStateFlyby`, `Dynamics.flyby_sub_steadyStateFlyby_eq_exp`,
  `Dynamics.flyby_eq_const_of_add_delta_le`.
* `\label{sec:Hamiltonian}`, `\label{eq:costate_dynamics}` (lines 263–286) and
  `\label{sec:CATSSolutions}` (line 469): `Dynamics.flybyKernel`,
  `Dynamics.hasDerivAt_flybyRHS_mu`, `Dynamics.hasDerivAt_flybyRHS_sep`,
  `Dynamics.hasFDerivAt_flybyRHS_smoothedSep_left`,
  `Dynamics.hasFDerivAt_flybyRHS_smoothedSep_right`, `Dynamics.flybyKernel_half_delta`,
  `Dynamics.flybyKernel_neg_half_delta`.
* `\label{sec:BoundaryConditions}`, `\label{eq:approxlmu}` (lines 357–363,
  429–439): `Dynamics.initialFlybyValue`, `Dynamics.approxCostateMu`,
  `Dynamics.continuous_approxCostateMu`, `Dynamics.hasDerivAt_approxCostateMu_of_lt`,
  `Dynamics.hasDerivAt_approxCostateMu_of_gt`.
* `\label{sec:AppendixBZB}` (lines 708–710, 735): `Dynamics.runningMinSep`,
  `Dynamics.exists_mem_Icc_eq_runningMinSep`, `Dynamics.antitoneOn_runningMinSep`,
  `Dynamics.runningMinSep_eq_of_mem_Icc_of_eq`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_13012.Dynamics

/-! ### 1. Smoothed Planar Separation Distance -/

section SmoothedSep

/-- The $\delta$-smoothed planar Euclidean separation distance
$\Delta r = \sqrt{\|r_a - r_g\|^2 + \delta^2}$ between attacker position $r_a$ and guard position
$r_g$. -/
noncomputable def smoothedSep (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖r_a - r_g‖ ^ 2 + δ ^ 2)

lemma smoothedSep_def (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g = Real.sqrt (‖r_a - r_g‖ ^ 2 + δ ^ 2) := by rfl

@[simp, grind =]
theorem smoothedSep_sq (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g ^ 2 = ‖r_a - r_g‖ ^ 2 + δ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The smoothed separation distance is always nonnegative. -/
theorem smoothedSep_nonneg (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ smoothedSep δ r_a r_g :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem smoothedSep_neg_delta (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep (-δ) r_a r_g = smoothedSep δ r_a r_g := by
  simp [smoothedSep]

@[simp, grind =]
theorem smoothedSep_abs_delta (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep |δ| r_a r_g = smoothedSep δ r_a r_g := by
  simp [smoothedSep]

/-- Symmetry of the smoothed separation distance with respect to player positions. -/
theorem smoothedSep_symm (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g = smoothedSep δ r_g r_a := by
  rw [smoothedSep, smoothedSep, norm_sub_rev]

/-- Translation invariance of the smoothed separation distance. -/
@[simp, grind =]
theorem smoothedSep_add_right (δ : ℝ) (r_a r_g c : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ (r_a + c) (r_g + c) = smoothedSep δ r_a r_g := by
  rw [smoothedSep, smoothedSep, add_sub_add_right_eq_sub]

/-- At coincident positions, `smoothedSep δ r r` equals `|δ|`. -/
@[simp, grind =]
theorem smoothedSep_self (δ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r r = |δ| := by
  simp [smoothedSep, Real.sqrt_sq_eq_abs]

/-- At coincident positions for nonnegative `δ`, `smoothedSep δ r r` equals `δ`. -/
theorem smoothedSep_self_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (r : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r r = δ := by
  rw [smoothedSep_self, abs_of_nonneg hδ]

/-- For zero smoothing `δ = 0`, `smoothedSep` recovers the exact Euclidean distance
`‖r_a - r_g‖`. -/
@[simp, grind =]
theorem smoothedSep_zero_delta (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep 0 r_a r_g = ‖r_a - r_g‖ := by
  simp [smoothedSep]

/-- Strict positivity of `smoothedSep` whenever `0 < δ`. -/
theorem smoothedSep_pos {δ : ℝ} (hδ : 0 < δ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    0 < smoothedSep δ r_a r_g :=
  Real.sqrt_pos.mpr (by positivity)

/-- Nonvanishing of `smoothedSep` whenever `δ ≠ 0`. -/
theorem smoothedSep_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g ≠ 0 :=
  (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hδ))).ne'

/-- Lower bound `|δ| ≤ smoothedSep δ r_a r_g`. -/
theorem abs_le_smoothedSep (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    |δ| ≤ smoothedSep δ r_a r_g := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖r_a - r_g‖])

/-- Lower bound `δ ≤ smoothedSep δ r_a r_g`. -/
theorem le_smoothedSep (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    δ ≤ smoothedSep δ r_a r_g :=
  (le_abs_self δ).trans (abs_le_smoothedSep δ r_a r_g)

/-- The smoothed separation dominates the exact Euclidean distance `‖r_a - r_g‖`. -/
theorem norm_sub_le_smoothedSep (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    ‖r_a - r_g‖ ≤ smoothedSep δ r_a r_g := by
  rw [← Real.sqrt_sq (norm_nonneg (r_a - r_g))]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

/-- Upper triangle bound `smoothedSep δ r_a r_g ≤ ‖r_a - r_g‖ + |δ|`. -/
theorem smoothedSep_le_norm_sub_add_abs (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g ≤ ‖r_a - r_g‖ + |δ| := by
  have hnonneg : 0 ≤ ‖r_a - r_g‖ + |δ| := by positivity
  rw [smoothedSep, ← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 0 ≤ 2 * ‖r_a - r_g‖ * |δ| := by positivity
  nlinarith [sq_abs δ]

/-- Upper bound `smoothedSep δ r_a r_g ≤ ‖r_a - r_g‖ + δ` when `0 ≤ δ`. -/
theorem smoothedSep_le_norm_sub_add {δ : ℝ} (hδ : 0 ≤ δ)
    (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g ≤ ‖r_a - r_g‖ + δ := by
  simpa [abs_of_nonneg hδ] using smoothedSep_le_norm_sub_add_abs δ r_a r_g

/-- Nonnegativity of the smoothing discrepancy `smoothedSep δ r_a r_g - ‖r_a - r_g‖`. -/
theorem smoothedSep_sub_norm_sub_nonneg (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ smoothedSep δ r_a r_g - ‖r_a - r_g‖ :=
  sub_nonneg.mpr (norm_sub_le_smoothedSep δ r_a r_g)

/-- Uniform `δ`-accuracy bound `smoothedSep δ r_a r_g - ‖r_a - r_g‖ ≤ δ` for `0 ≤ δ`. -/
theorem smoothedSep_sub_norm_sub_le {δ : ℝ} (hδ : 0 ≤ δ)
    (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ r_a r_g - ‖r_a - r_g‖ ≤ δ :=
  sub_le_iff_le_add'.mpr (smoothedSep_le_norm_sub_add hδ r_a r_g)

/-- Joint continuity of `smoothedSep δ` on `ℝ² × ℝ²`. -/
theorem continuous_smoothedSep (δ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      smoothedSep δ p.1 p.2) :=
  Real.continuous_sqrt.comp
    ((((continuous_fst.sub continuous_snd).norm.pow 2).add continuous_const))

/-- Partial Fréchet derivative of `smoothedSep δ · r_g` with respect to the attacker position `r_a`
when `0 < δ`. -/
theorem hasFDerivAt_smoothedSep_left {δ : ℝ} (hδ : 0 < δ)
    (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun r ↦ smoothedSep δ r r_g)
      ((1 / smoothedSep δ r_a r_g) • innerSL ℝ (r_a - r_g)) r_a := by
  have hsub : HasFDerivAt (fun r ↦ r - r_g)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) r_a :=
    (hasFDerivAt_id r_a).sub_const r_g
  have hnsq := (hsub.norm_sq).add_const (δ ^ 2)
  have hsq : HasDerivAt Real.sqrt (1 / (2 * smoothedSep δ r_a r_g))
      (‖r_a - r_g‖ ^ 2 + δ ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp := hsq.comp_hasFDerivAt r_a hnsq
  have hsmul : (1 / (2 * smoothedSep δ r_a r_g)) •
      ((2 : ℕ) • ((innerSL ℝ (r_a - r_g)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) =
      (1 / smoothedSep δ r_a r_g) • innerSL ℝ (r_a - r_g) := by
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, two_smul]
    have hne : smoothedSep δ r_a r_g ≠ 0 := (smoothedSep_pos hδ r_a r_g).ne'
    field_simp
    ring
  exact hsmul ▸ hcomp

/-- Partial Fréchet derivative of `smoothedSep δ r_a ·` with respect to the guard position `r_g`
when `0 < δ`. -/
theorem hasFDerivAt_smoothedSep_right {δ : ℝ} (hδ : 0 < δ)
    (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun r ↦ smoothedSep δ r_a r)
      ((1 / smoothedSep δ r_a r_g) • innerSL ℝ (r_g - r_a)) r_g := by
  have h := hasFDerivAt_smoothedSep_left hδ r_g r_a
  simpa only [smoothedSep_symm δ r_g r_a, fun r ↦ smoothedSep_symm δ r r_a] using h

/-- Exact time derivative of the smoothed separation `smoothedSep δ (r_a s) (r_g s)` along
differentiable planar curves `r_a` and `r_g` when `0 < δ`. -/
theorem hasDerivAt_smoothedSep {δ : ℝ} (hδ : 0 < δ)
    {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)} {v_a v_g : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ha : HasDerivAt r_a v_a t) (hg : HasDerivAt r_g v_g t) :
    HasDerivAt (fun s ↦ smoothedSep δ (r_a s) (r_g s))
      (inner ℝ (r_a t - r_g t) (v_a - v_g) / smoothedSep δ (r_a t) (r_g t)) t := by
  have hnsq : HasDerivAt (fun s ↦ ‖r_a s - r_g s‖ ^ 2 + δ ^ 2)
      (2 * inner ℝ (r_a t - r_g t) (v_a - v_g)) t := by
    simpa using ((ha.sub hg).norm_sq).add_const (δ ^ 2)
  have hsq : HasDerivAt Real.sqrt (1 / (2 * smoothedSep δ (r_a t) (r_g t)))
      (‖r_a t - r_g t‖ ^ 2 + δ ^ 2) :=
    Real.hasDerivAt_sqrt (by positivity)
  have hcomp := hsq.comp t hnsq
  have hval : 1 / (2 * smoothedSep δ (r_a t) (r_g t)) *
      (2 * inner ℝ (r_a t - r_g t) (v_a - v_g)) =
      inner ℝ (r_a t - r_g t) (v_a - v_g) / smoothedSep δ (r_a t) (r_g t) := by
    have hne : smoothedSep δ (r_a t) (r_g t) ≠ 0 := (smoothedSep_pos hδ (r_a t) (r_g t)).ne'
    field_simp
  exact hval ▸ hcomp

end SmoothedSep

/-! ### 2. Piecewise Quadratic `δ`-Smoothed Step Function -/

section SmoothStep

/-- The piecewise quadratic $\delta$-smoothed step function $\Theta(x)$ transitioning smoothly
from `0` on `(-∞, -δ]` to `1` on `[δ, ∞)`. -/
noncomputable def smoothStep (δ x : ℝ) : ℝ :=
  if δ < x then 1
  else if 0 < x then 1 - (x - δ) ^ 2 / (2 * δ ^ 2)
  else if -δ < x then (x + δ) ^ 2 / (2 * δ ^ 2)
  else 0

/-- Explicit first derivative $\Theta'(x)$ of the $\delta$-smoothed step function
`Dynamics.smoothStep`. -/
noncomputable def smoothStepDeriv (δ x : ℝ) : ℝ :=
  if δ < x then 0
  else if 0 < x then (δ - x) / δ ^ 2
  else if -δ < x then (x + δ) / δ ^ 2
  else 0

lemma smoothStep_def (δ x : ℝ) :
    smoothStep δ x =
      if δ < x then 1
      else if 0 < x then 1 - (x - δ) ^ 2 / (2 * δ ^ 2)
      else if -δ < x then (x + δ) ^ 2 / (2 * δ ^ 2)
      else 0 := by rfl

lemma smoothStepDeriv_def (δ x : ℝ) :
    smoothStepDeriv δ x =
      if δ < x then 0
      else if 0 < x then (δ - x) / δ ^ 2
      else if -δ < x then (x + δ) / δ ^ 2
      else 0 := by rfl

/-- Evaluation of `smoothStep` above `δ`. -/
theorem smoothStep_of_gt {δ x : ℝ} (hx : δ < x) : smoothStep δ x = 1 := by
  simp [smoothStep, hx]

/-- Evaluation of `smoothStep` on the upper quadratic transition `(0, δ]`. -/
theorem smoothStep_of_mem_Ioc_zero {δ x : ℝ} (hx : x ∈ Ioc 0 δ) :
    smoothStep δ x = 1 - (x - δ) ^ 2 / (2 * δ ^ 2) := by
  rw [smoothStep, ite_eq_right (not_lt.mpr hx.2), ite_eq_left hx.1]

/-- Evaluation of `smoothStep` on the lower quadratic transition `(-δ, 0]`. -/
theorem smoothStep_of_mem_Ioc_neg {δ x : ℝ} (hx : x ∈ Ioc (-δ) 0) :
    smoothStep δ x = (x + δ) ^ 2 / (2 * δ ^ 2) := by
  have h1 : ¬ δ < x := not_lt.mpr (by linarith [hx.1, hx.2])
  have h2 : ¬ 0 < x := not_lt.mpr hx.2
  rw [smoothStep, ite_eq_right h1, ite_eq_right h2, ite_eq_left hx.1]

/-- Evaluation of `smoothStep` below `-δ` when `0 < δ`. -/
theorem smoothStep_of_le_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) : smoothStep δ x = 0 := by
  have h1 : ¬ δ < x := not_lt.mpr (by linarith)
  have h2 : ¬ 0 < x := not_lt.mpr (by linarith)
  have h3 : ¬ -δ < x := not_lt.mpr hx
  rw [smoothStep, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- Evaluation of `smoothStep` on `[δ, ∞)` when `0 < δ`. -/
theorem smoothStep_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : smoothStep δ x = 1 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [smoothStep_of_mem_Ioc_zero ⟨hδ, le_rfl⟩]; ring
  · exact smoothStep_of_gt hlt

/-- Evaluation of `smoothStep` on the closed upper transition `[0, δ]` when `0 < δ`. -/
theorem smoothStep_of_mem_Icc_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc 0 δ) :
    smoothStep δ x = 1 - (x - δ) ^ 2 / (2 * δ ^ 2) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rw [smoothStep_of_mem_Ioc_neg ⟨by linarith, le_rfl⟩]
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  · exact smoothStep_of_mem_Ioc_zero ⟨hpos, hx.2⟩

/-- Evaluation of `smoothStep` on the closed lower transition `[-δ, 0]` when `0 < δ`. -/
theorem smoothStep_of_mem_Icc_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (-δ) 0) :
    smoothStep δ x = (x + δ) ^ 2 / (2 * δ ^ 2) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [smoothStep_of_le_neg hδ le_rfl]; ring
  · exact smoothStep_of_mem_Ioc_neg ⟨hgt, hx.2⟩

/-- At `x = 0`, `smoothStep δ 0 = 1 / 2` for `0 < δ`. -/
theorem smoothStep_zero {δ : ℝ} (hδ : 0 < δ) : smoothStep δ 0 = 1 / 2 := by
  rw [smoothStep_of_mem_Icc_zero hδ ⟨le_rfl, hδ.le⟩]
  have hne : δ ≠ 0 := hδ.ne'
  field_simp
  ring

/-- At `x = δ`, `smoothStep δ δ = 1` for `0 < δ`. -/
theorem smoothStep_delta {δ : ℝ} (hδ : 0 < δ) : smoothStep δ δ = 1 :=
  smoothStep_of_ge hδ le_rfl

/-- At `x = -δ`, `smoothStep δ (-δ) = 0` for `0 < δ`. -/
theorem smoothStep_neg_delta {δ : ℝ} (hδ : 0 < δ) : smoothStep δ (-δ) = 0 :=
  smoothStep_of_le_neg hδ le_rfl

/-- Evaluation of `smoothStepDeriv` above `δ`. -/
theorem smoothStepDeriv_of_gt {δ x : ℝ} (hx : δ < x) : smoothStepDeriv δ x = 0 := by
  simp [smoothStepDeriv, hx]

/-- Evaluation of `smoothStepDeriv` on `[δ, ∞)` when `0 < δ`. -/
theorem smoothStepDeriv_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    smoothStepDeriv δ x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [smoothStepDeriv, hδ]
  · exact smoothStepDeriv_of_gt hlt

/-- Evaluation of `smoothStepDeriv` on `(0, δ]`. -/
theorem smoothStepDeriv_of_mem_Ioc_zero {δ x : ℝ} (hx : x ∈ Ioc 0 δ) :
    smoothStepDeriv δ x = (δ - x) / δ ^ 2 := by
  rw [smoothStepDeriv, ite_eq_right (not_lt.mpr hx.2), ite_eq_left hx.1]

/-- Evaluation of `smoothStepDeriv` on `(-δ, 0]`. -/
theorem smoothStepDeriv_of_mem_Ioc_neg {δ x : ℝ} (hx : x ∈ Ioc (-δ) 0) :
    smoothStepDeriv δ x = (x + δ) / δ ^ 2 := by
  have h1 : ¬ δ < x := not_lt.mpr (by linarith [hx.1, hx.2])
  have h2 : ¬ 0 < x := not_lt.mpr hx.2
  rw [smoothStepDeriv, ite_eq_right h1, ite_eq_right h2, ite_eq_left hx.1]

/-- Evaluation of `smoothStepDeriv` below `-δ` when `0 < δ`. -/
theorem smoothStepDeriv_of_le_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) :
    smoothStepDeriv δ x = 0 := by
  have h1 : ¬ δ < x := not_lt.mpr (by linarith)
  have h2 : ¬ 0 < x := not_lt.mpr (by linarith)
  have h3 : ¬ -δ < x := not_lt.mpr hx
  rw [smoothStepDeriv, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- Closed-form tent representation `smoothStepDeriv δ x = max 0 (δ - |x|) / δ ^ 2` for `0 < δ`. -/
theorem smoothStepDeriv_eq_max {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothStepDeriv δ x = max 0 (δ - |x|) / δ ^ 2 := by
  by_cases h1 : δ < x
  · rw [smoothStepDeriv_of_gt h1, abs_of_pos (hδ.trans h1), max_eq_left (by linarith), zero_div]
  · push Not at h1
    by_cases h2 : 0 < x
    · rw [smoothStepDeriv_of_mem_Ioc_zero ⟨h2, h1⟩, abs_of_pos h2, max_eq_right (by linarith)]
    · push Not at h2
      by_cases h3 : -δ < x
      · rw [smoothStepDeriv_of_mem_Ioc_neg ⟨h3, h2⟩, abs_of_nonpos h2,
          show δ - -x = x + δ by ring, max_eq_right (by linarith)]
      · push Not at h3
        rw [smoothStepDeriv_of_le_neg hδ h3, abs_of_nonpos h2, max_eq_left (by linarith),
          zero_div]

/-- Even symmetry of `smoothStepDeriv` for `0 < δ`. -/
theorem smoothStepDeriv_neg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothStepDeriv δ (-x) = smoothStepDeriv δ x := by
  rw [smoothStepDeriv_eq_max hδ, smoothStepDeriv_eq_max hδ, abs_neg]

/-- Nonnegativity of `smoothStepDeriv δ x` for `0 < δ`. -/
theorem smoothStepDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ smoothStepDeriv δ x := by
  rw [smoothStepDeriv_eq_max hδ]
  exact div_nonneg (le_max_left 0 _) (sq_nonneg δ)

/-- Sharp peak bound `smoothStepDeriv δ x ≤ 1 / δ` for `0 < δ`. -/
theorem smoothStepDeriv_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : smoothStepDeriv δ x ≤ 1 / δ := by
  rw [smoothStepDeriv_eq_max hδ]
  have hmax : max 0 (δ - |x|) ≤ δ := max_le hδ.le (by linarith [abs_nonneg x])
  calc max 0 (δ - |x|) / δ ^ 2
      ≤ δ / δ ^ 2 := div_le_div_of_nonneg_right hmax (sq_nonneg δ)
    _ = 1 / δ := by
        have hne : δ ≠ 0 := hδ.ne'
        field_simp

/-- Reflection symmetry `smoothStep δ (-x) = 1 - smoothStep δ x` for `0 < δ`. -/
theorem smoothStep_neg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothStep δ (-x) = 1 - smoothStep δ x := by
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · by_cases hlt : -δ < x
    · rw [smoothStep_of_mem_Ioc_neg ⟨hlt, hxneg.le⟩,
        smoothStep_of_mem_Ioc_zero ⟨neg_pos.mpr hxneg, by linarith⟩]
      ring
    · push Not at hlt
      rw [smoothStep_of_le_neg hδ hlt, smoothStep_of_ge hδ (by linarith)]
      ring
  · rw [neg_zero, smoothStep_zero hδ]; ring
  · by_cases hle : x ≤ δ
    · rw [smoothStep_of_mem_Ioc_zero ⟨hxpos, hle⟩,
        smoothStep_of_mem_Icc_neg hδ ⟨by linarith, by linarith⟩]
      ring
    · push Not at hle
      rw [smoothStep_of_gt hle, smoothStep_of_le_neg hδ (by linarith)]
      ring

private lemma hasDerivAt_quadNeg {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ (y + δ) ^ 2 / (2 * δ ^ 2)) ((x + δ) / δ ^ 2) x := by
  have hlin : HasDerivAt (fun y ↦ y + δ) 1 x := (hasDerivAt_id x).add_const δ
  have hd : HasDerivAt (fun y ↦ (y + δ) ^ 2 / (2 * δ ^ 2))
      ((2 : ℕ) * (x + δ) ^ (2 - 1) * 1 / (2 * δ ^ 2)) x :=
    (hlin.fun_pow 2).div_const (2 * δ ^ 2)
  have hval : (2 : ℕ) * (x + δ) ^ (2 - 1) * 1 / (2 * δ ^ 2) = (x + δ) / δ ^ 2 := by
    field_simp
    ring
  exact hval ▸ hd

private lemma hasDerivAt_quadPos {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ 1 - (y - δ) ^ 2 / (2 * δ ^ 2)) ((δ - x) / δ ^ 2) x := by
  have hlin : HasDerivAt (fun y ↦ y - δ) 1 x := (hasDerivAt_id x).sub_const δ
  have hd : HasDerivAt (fun y ↦ 1 - (y - δ) ^ 2 / (2 * δ ^ 2))
      (0 - (2 : ℕ) * (x - δ) ^ (2 - 1) * 1 / (2 * δ ^ 2)) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub ((hlin.fun_pow 2).div_const (2 * δ ^ 2))
  have hval : 0 - (2 : ℕ) * (x - δ) ^ (2 - 1) * 1 / (2 * δ ^ 2) = (δ - x) / δ ^ 2 := by
    field_simp
    ring
  exact hval ▸ hd

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (h₁ : HasDerivWithinAt f f' (Iic x) x) (h₂ : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  have hu := h₁.union h₂
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- Global differentiability of `smoothStep δ` with derivative `smoothStepDeriv δ x` at every
`x : ℝ` when `0 < δ`. -/
theorem hasDerivAt_smoothStep {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothStep δ) (smoothStepDeriv δ x) x := by
  have hne : δ ≠ 0 := hδ.ne'
  rcases lt_trichotomy x (-δ) with hlt_neg | rfl | hgt_neg
  · rw [smoothStepDeriv_of_le_neg hδ hlt_neg.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt_neg] with y hy using smoothStep_of_le_neg hδ hy.le
  · rw [smoothStepDeriv_of_le_neg hδ le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · exact ((hasDerivAt_const (-δ) (0 : ℝ)).hasDerivWithinAt).congr
        (fun y hy ↦ smoothStep_of_le_neg hδ hy) (smoothStep_neg_delta hδ)
    · have hquad : HasDerivWithinAt (fun y ↦ (y + δ) ^ 2 / (2 * δ ^ 2)) 0 (Icc (-δ) 0) (-δ) := by
        simpa using (hasDerivAt_quadNeg hne (-δ)).hasDerivWithinAt
      exact (hquad.congr (fun y hy ↦ smoothStep_of_mem_Icc_neg hδ hy)
        (by rw [smoothStep_neg_delta hδ]; ring)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by linarith))
  · rcases lt_trichotomy x 0 with hlt_zero | rfl | hgt_zero
    · rw [smoothStepDeriv_of_mem_Ioc_neg ⟨hgt_neg, hlt_zero.le⟩]
      refine (hasDerivAt_quadNeg hne x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt_neg hlt_zero] with y hy
        using smoothStep_of_mem_Ioc_neg ⟨hy.1, hy.2.le⟩
    · have hd0 : smoothStepDeriv δ 0 = 1 / δ := by
        rw [smoothStepDeriv_of_mem_Ioc_neg ⟨by linarith, le_rfl⟩]; field_simp; ring
      rw [hd0]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hquad : HasDerivWithinAt (fun y ↦ (y + δ) ^ 2 / (2 * δ ^ 2)) (1 / δ)
            (Icc (-δ) 0) 0 := by
          have h0 : (0 + δ) / δ ^ 2 = 1 / δ := by field_simp; ring
          exact h0 ▸ (hasDerivAt_quadNeg hne 0).hasDerivWithinAt
        exact (hquad.congr (fun y hy ↦ smoothStep_of_mem_Icc_neg hδ hy)
          (smoothStep_of_mem_Icc_neg hδ ⟨by linarith, le_rfl⟩)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (by linarith))
      · have hquad : HasDerivWithinAt (fun y ↦ 1 - (y - δ) ^ 2 / (2 * δ ^ 2)) (1 / δ)
            (Icc 0 δ) 0 := by
          have h0 : (δ - 0) / δ ^ 2 = 1 / δ := by field_simp; ring
          exact h0 ▸ (hasDerivAt_quadPos hne 0).hasDerivWithinAt
        exact (hquad.congr (fun y hy ↦ smoothStep_of_mem_Icc_zero hδ hy)
          (smoothStep_of_mem_Icc_zero hδ ⟨le_rfl, hδ.le⟩)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE hδ)
    · rcases lt_trichotomy δ x with hgt_pos | rfl | hlt_pos
      · rw [smoothStepDeriv_of_gt hgt_pos]
        refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt_pos] with y hy using smoothStep_of_gt hy
      · rw [smoothStepDeriv_of_ge hδ le_rfl]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have hquad : HasDerivWithinAt (fun y ↦ 1 - (y - δ) ^ 2 / (2 * δ ^ 2)) 0
              (Icc 0 δ) δ := by
            simpa using (hasDerivAt_quadPos hne δ).hasDerivWithinAt
          exact (hquad.congr (fun y hy ↦ smoothStep_of_mem_Icc_zero hδ hy)
            (smoothStep_of_mem_Icc_zero hδ ⟨hδ.le, le_rfl⟩)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE hδ)
        · exact ((hasDerivAt_const δ (1 : ℝ)).hasDerivWithinAt).congr
            (fun y (hy : δ ≤ y) ↦ smoothStep_of_ge hδ hy) (smoothStep_delta hδ)
      · rw [smoothStepDeriv_of_mem_Ioc_zero ⟨hgt_zero, hlt_pos.le⟩]
        refine (hasDerivAt_quadPos hne x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt_zero hlt_pos] with y hy
          using smoothStep_of_mem_Ioc_zero ⟨hy.1, hy.2.le⟩

@[simp, grind =]
theorem deriv_smoothStep {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    deriv (smoothStep δ) x = smoothStepDeriv δ x :=
  (hasDerivAt_smoothStep hδ x).deriv

/-- Continuity of the first derivative `smoothStepDeriv δ` on `ℝ` for `0 < δ`. -/
theorem continuous_smoothStepDeriv {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothStepDeriv δ) := by
  have heq : smoothStepDeriv δ = fun x ↦ max 0 (δ - |x|) / δ ^ 2 :=
    funext (smoothStepDeriv_eq_max hδ)
  rw [heq]
  exact (continuous_const.max (continuous_const.sub continuous_abs)).div_const (δ ^ 2)

/-- The $\delta$-smoothed step function `smoothStep δ` is $C^1$ on `ℝ` for `0 < δ`. -/
theorem contDiff_smoothStep {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (smoothStep δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothStep hδ x).differentiableAt, ?_⟩
  have heq : deriv (smoothStep δ) = smoothStepDeriv δ := funext (deriv_smoothStep hδ)
  rw [heq]
  exact continuous_smoothStepDeriv hδ

/-- Continuity of `smoothStep δ` on `ℝ` for `0 < δ`. -/
theorem continuous_smoothStep {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothStep δ) :=
  (contDiff_smoothStep hδ).continuous

/-- Global monotonicity of `smoothStep δ` for `0 < δ`. -/
theorem monotone_smoothStep {δ : ℝ} (hδ : 0 < δ) : Monotone (smoothStep δ) :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_smoothStep hδ x).differentiableAt)
    (fun x ↦ (deriv_smoothStep hδ x).symm ▸ smoothStepDeriv_nonneg hδ x)

/-- Nonnegativity `0 ≤ smoothStep δ x` for `0 < δ`. -/
theorem smoothStep_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ smoothStep δ x := by
  rcases le_or_gt x (-δ) with hx | hx
  · rw [smoothStep_of_le_neg hδ hx]
  · exact (smoothStep_neg_delta hδ) ▸ monotone_smoothStep hδ hx.le

/-- Upper bound `smoothStep δ x ≤ 1` for `0 < δ`. -/
theorem smoothStep_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : smoothStep δ x ≤ 1 := by
  rcases le_or_gt x δ with hx | hx
  · exact (smoothStep_delta hδ) ▸ monotone_smoothStep hδ hx
  · rw [smoothStep_of_gt hx]

/-- Strict positivity `0 < smoothStep δ x` on `(-δ, ∞)` when `0 < δ`. -/
theorem smoothStep_pos_of_gt_neg {δ x : ℝ} (hδ : 0 < δ) (hx : -δ < x) : 0 < smoothStep δ x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [smoothStep_of_mem_Ioc_neg ⟨hx, hx0⟩]
    have hsum : 0 < x + δ := by linarith
    positivity
  · have hhalf : (1 : ℝ) / 2 ≤ smoothStep δ x :=
      (smoothStep_zero hδ) ▸ monotone_smoothStep hδ hx0.le
    linarith

end SmoothStep

/-! ### 3. Flyby Auxiliary ODE, Sensitivity Kernel, Steady-State Lag, and Costate Profile -/

section FlybyDynamics

/-- Right-hand side $-\Theta(\mu - \Delta r) (\mu - \Delta r) / \tau$ of the auxiliary flyby
distance differential equation $\dot{\mu}$. -/
noncomputable def flybyRHS (τ δ μ Δr : ℝ) : ℝ :=
  -(smoothStep δ (μ - Δr) * (μ - Δr)) / τ

/-- Sensitivity kernel $\Theta'(x) x + \Theta(x)$ governing the flyby costate and position-costate
dynamics. -/
noncomputable def flybyKernel (δ x : ℝ) : ℝ :=
  smoothStepDeriv δ x * x + smoothStep δ x

lemma flybyRHS_def (τ δ μ Δr : ℝ) :
    flybyRHS τ δ μ Δr = -(smoothStep δ (μ - Δr) * (μ - Δr)) / τ := by rfl

lemma flybyKernel_def (δ x : ℝ) :
    flybyKernel δ x = smoothStepDeriv δ x * x + smoothStep δ x := by rfl

@[simp, grind =]
theorem flybyRHS_add_right (τ δ μ Δr c : ℝ) :
    flybyRHS τ δ (μ + c) (Δr + c) = flybyRHS τ δ μ Δr := by
  simp [flybyRHS, add_sub_add_right_eq_sub]

@[simp, grind =]
theorem flybyRHS_self (τ δ r : ℝ) : flybyRHS τ δ r r = 0 := by
  simp [flybyRHS]

/-- Derivative of `y ↦ smoothStep δ y * y` equals `flybyKernel δ x` for `0 < δ`. -/
theorem hasDerivAt_smoothStep_mul_self {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun y ↦ smoothStep δ y * y) (flybyKernel δ x) x := by
  have hd := (hasDerivAt_smoothStep hδ x).fun_mul (hasDerivAt_id x)
  have hval : smoothStepDeriv δ x * id x + smoothStep δ x * 1 = flybyKernel δ x := by
    rw [id_eq, mul_one, flybyKernel]
  exact hval ▸ hd

/-- Partial derivative of `flybyRHS τ δ · Δr` with respect to `μ` when `0 < δ`. -/
theorem hasDerivAt_flybyRHS_mu {δ : ℝ} (hδ : 0 < δ) (τ μ Δr : ℝ) :
    HasDerivAt (fun m ↦ flybyRHS τ δ m Δr) (-(flybyKernel δ (μ - Δr)) / τ) μ := by
  have hsub : HasDerivAt (fun m ↦ m - Δr) 1 μ := (hasDerivAt_id' μ).sub_const Δr
  have hd1 := (hasDerivAt_smoothStep hδ (μ - Δr)).comp μ hsub
  have hprod := (hd1.fun_mul hsub).fun_neg.div_const τ
  have hval : -((smoothStepDeriv δ (μ - Δr) * 1) * (μ - Δr) + smoothStep δ (μ - Δr) * 1) / τ =
      -(flybyKernel δ (μ - Δr)) / τ := by
    rw [flybyKernel]
    ring
  exact hval ▸ hprod

/-- Partial derivative of `flybyRHS τ δ μ ·` with respect to `Δr` when `0 < δ`. -/
theorem hasDerivAt_flybyRHS_sep {δ : ℝ} (hδ : 0 < δ) (τ μ Δr : ℝ) :
    HasDerivAt (fun d ↦ flybyRHS τ δ μ d) (flybyKernel δ (μ - Δr) / τ) Δr := by
  have hsub : HasDerivAt (fun d ↦ μ - d) (0 - 1) Δr :=
    (hasDerivAt_const Δr μ).fun_sub (hasDerivAt_id Δr)
  have hcomp : HasDerivAt (fun d ↦ smoothStep δ (μ - d) * (μ - d))
      (flybyKernel δ (μ - Δr) * (0 - 1)) Δr :=
    HasDerivAt.comp Δr (hasDerivAt_smoothStep_mul_self hδ (μ - Δr)) hsub
  have hd := (hcomp.fun_neg).div_const τ
  have hval : -(flybyKernel δ (μ - Δr) * (0 - 1)) / τ = flybyKernel δ (μ - Δr) / τ := by ring
  exact hval ▸ hd

/-- Partial Fréchet derivative of `r ↦ flybyRHS τ δ μ (smoothedSep δ r r_g)` with respect to `r_a`
for `0 < δ`, matching the position-costate coupling in `eq:costate_dynamics`. -/
theorem hasFDerivAt_flybyRHS_smoothedSep_left {δ : ℝ} (hδ : 0 < δ) (τ μ : ℝ)
    (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun r ↦ flybyRHS τ δ μ (smoothedSep δ r r_g))
      ((flybyKernel δ (μ - smoothedSep δ r_a r_g) / (τ * smoothedSep δ r_a r_g)) •
        innerSL ℝ (r_a - r_g)) r_a := by
  have h1 := hasDerivAt_flybyRHS_sep hδ τ μ (smoothedSep δ r_a r_g)
  have h2 := hasFDerivAt_smoothedSep_left hδ r_a r_g
  have hcomp := h1.comp_hasFDerivAt r_a h2
  have hsmul : (flybyKernel δ (μ - smoothedSep δ r_a r_g) / τ) •
      ((1 / smoothedSep δ r_a r_g) • innerSL ℝ (r_a - r_g)) =
      (flybyKernel δ (μ - smoothedSep δ r_a r_g) / (τ * smoothedSep δ r_a r_g)) •
        innerSL ℝ (r_a - r_g) := by
    rw [smul_smul, div_mul_div_comm, mul_one]
  exact hsmul ▸ hcomp

/-- Partial Fréchet derivative of `r ↦ flybyRHS τ δ μ (smoothedSep δ r_a r)` with respect to `r_g`
for `0 < δ`, matching the opponent position-costate coupling in `eq:costate_dynamics`. -/
theorem hasFDerivAt_flybyRHS_smoothedSep_right {δ : ℝ} (hδ : 0 < δ) (τ μ : ℝ)
    (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun r ↦ flybyRHS τ δ μ (smoothedSep δ r_a r))
      ((flybyKernel δ (μ - smoothedSep δ r_a r_g) / (τ * smoothedSep δ r_a r_g)) •
        innerSL ℝ (r_g - r_a)) r_g := by
  have h1 := hasDerivAt_flybyRHS_sep hδ τ μ (smoothedSep δ r_a r_g)
  have h2 := hasFDerivAt_smoothedSep_right hδ r_a r_g
  have hcomp := h1.comp_hasFDerivAt r_g h2
  have hsmul : (flybyKernel δ (μ - smoothedSep δ r_a r_g) / τ) •
      ((1 / smoothedSep δ r_a r_g) • innerSL ℝ (r_g - r_a)) =
      (flybyKernel δ (μ - smoothedSep δ r_a r_g) / (τ * smoothedSep δ r_a r_g)) •
        innerSL ℝ (r_g - r_a) := by
    rw [smul_smul, div_mul_div_comm, mul_one]
  exact hsmul ▸ hcomp

/-- Continuity of `flybyKernel δ` on `ℝ` for `0 < δ`. -/
theorem continuous_flybyKernel {δ : ℝ} (hδ : 0 < δ) : Continuous (flybyKernel δ) :=
  ((continuous_smoothStepDeriv hδ).mul continuous_id).add (continuous_smoothStep hδ)

/-- Continuity of `flybyRHS τ δ` in `(μ, Δr)` for `0 < δ`. -/
theorem continuous_flybyRHS {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ flybyRHS τ δ p.1 p.2) :=
  ((((continuous_smoothStep hδ).comp (continuous_fst.sub continuous_snd)).mul
    (continuous_fst.sub continuous_snd)).neg).div_const τ

/-- Inactive regime (`x ≤ -δ`): `flybyKernel δ x = 0` for `0 < δ`. -/
theorem flybyKernel_of_le_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) : flybyKernel δ x = 0 := by
  rw [flybyKernel, smoothStepDeriv_of_le_neg hδ hx, smoothStep_of_le_neg hδ hx]
  ring

/-- Inactive regime (`x ≤ -δ`): `flybyRHS τ δ (Δr + x) Δr = 0` for `0 < δ`. -/
theorem flybyRHS_add_of_le_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ -δ) (τ Δr : ℝ) :
    flybyRHS τ δ (Δr + x) Δr = 0 := by
  rw [flybyRHS, add_sub_cancel_left, smoothStep_of_le_neg hδ hx]
  ring

/-- Inactive regime (`μ - Δr ≤ -δ`): `flybyRHS τ δ μ Δr = 0` for `0 < δ`. -/
theorem flybyRHS_of_sub_le_neg {δ μ Δr : ℝ} (hδ : 0 < δ) (h : μ - Δr ≤ -δ) (τ : ℝ) :
    flybyRHS τ δ μ Δr = 0 := by
  rw [flybyRHS, smoothStep_of_le_neg hδ h]
  ring

/-- Active tracking regime (`δ < x`): `flybyKernel δ x = 1`. -/
theorem flybyKernel_of_gt {δ x : ℝ} (hx : δ < x) : flybyKernel δ x = 1 := by
  rw [flybyKernel, smoothStepDeriv_of_gt hx, smoothStep_of_gt hx]
  ring

/-- Active tracking regime (`δ ≤ x`, `0 < δ`): `flybyKernel δ x = 1`. -/
theorem flybyKernel_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : flybyKernel δ x = 1 := by
  rw [flybyKernel, smoothStepDeriv_of_ge hδ hx, smoothStep_of_ge hδ hx]
  ring

/-- Active tracking regime (`δ < x`): `flybyRHS τ δ (Δr + x) Δr = -x / τ`. -/
theorem flybyRHS_add_of_gt {δ x : ℝ} (hx : δ < x) (τ Δr : ℝ) :
    flybyRHS τ δ (Δr + x) Δr = -x / τ := by
  rw [flybyRHS, add_sub_cancel_left, smoothStep_of_gt hx, one_mul]

/-- Active tracking regime (`δ < μ - Δr`): `flybyRHS τ δ μ Δr = -(μ - Δr) / τ`. -/
theorem flybyRHS_of_gt_sub {δ μ Δr : ℝ} (h : δ < μ - Δr) (τ : ℝ) :
    flybyRHS τ δ μ Δr = -(μ - Δr) / τ := by
  rw [flybyRHS, smoothStep_of_gt h, one_mul]

/-- Quadratic expression for `flybyKernel δ x` on `(0, δ]`. -/
theorem flybyKernel_of_mem_Ioc_zero {δ x : ℝ} (hx : x ∈ Ioc 0 δ) :
    flybyKernel δ x = (-3 * x ^ 2 + 4 * δ * x + δ ^ 2) / (2 * δ ^ 2) := by
  have hne : δ ≠ 0 := (hx.1.trans_le hx.2).ne'
  rw [flybyKernel, smoothStepDeriv_of_mem_Ioc_zero hx, smoothStep_of_mem_Ioc_zero hx]
  field_simp
  ring

/-- Quadratic expression for `flybyKernel δ x` on `(-δ, 0]`. -/
theorem flybyKernel_of_mem_Ioc_neg {δ x : ℝ} (hx : x ∈ Ioc (-δ) 0) :
    flybyKernel δ x = (3 * x ^ 2 + 4 * δ * x + δ ^ 2) / (2 * δ ^ 2) := by
  have hne : δ ≠ 0 := (by linarith [hx.1, hx.2] : 0 < δ).ne'
  rw [flybyKernel, smoothStepDeriv_of_mem_Ioc_neg hx, smoothStep_of_mem_Ioc_neg hx]
  field_simp
  ring

/-- Positive transition overshoot at `x = δ / 2`: `flybyKernel δ (δ / 2) = 9 / 8` for `0 < δ`. -/
theorem flybyKernel_half_delta {δ : ℝ} (hδ : 0 < δ) :
    flybyKernel δ (δ / 2) = 9 / 8 := by
  rw [flybyKernel_of_mem_Ioc_zero ⟨by linarith, by linarith⟩]
  have hne : δ ≠ 0 := hδ.ne'
  field_simp
  ring

/-- Strict overshoot `1 < flybyKernel δ (δ / 2)` above the ideal step sensitivity `1` when
`0 < δ`. -/
theorem one_lt_flybyKernel_half_delta {δ : ℝ} (hδ : 0 < δ) :
    1 < flybyKernel δ (δ / 2) := by
  rw [flybyKernel_half_delta hδ]
  norm_num

/-- Negative transition undershoot at `x = -δ / 2`: `flybyKernel δ (-δ / 2) = -1 / 8` for
`0 < δ`. -/
theorem flybyKernel_neg_half_delta {δ : ℝ} (hδ : 0 < δ) :
    flybyKernel δ (-δ / 2) = -1 / 8 := by
  rw [flybyKernel_of_mem_Ioc_neg ⟨by linarith, by linarith⟩]
  have hne : δ ≠ 0 := hδ.ne'
  field_simp
  ring

/-- Strict undershoot `flybyKernel δ (-δ / 2) < 0` below the ideal step sensitivity `0` when
`0 < δ`. -/
theorem flybyKernel_neg_half_delta_lt_zero {δ : ℝ} (hδ : 0 < δ) :
    flybyKernel δ (-δ / 2) < 0 := by
  rw [flybyKernel_neg_half_delta hδ]
  norm_num

/-- Sharp global range `-1 / 6 ≤ flybyKernel δ x ∧ flybyKernel δ x ≤ 7 / 6` for `0 < δ`, with
extrema attained at `x = -2 * δ / 3` and `x = 2 * δ / 3`. -/
theorem flybyKernel_mem_Icc {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    flybyKernel δ x ∈ Icc (-1 / 6 : ℝ) (7 / 6) := by
  have hsq_pos : 0 < 2 * δ ^ 2 := by positivity
  by_cases h1 : δ < x
  · rw [flybyKernel_of_gt h1]; constructor <;> norm_num
  · push Not at h1
    by_cases h2 : 0 < x
    · rw [flybyKernel_of_mem_Ioc_zero ⟨h2, h1⟩]
      constructor
      · rw [le_div_iff₀ hsq_pos]
        nlinarith [mul_nonneg h2.le (sub_nonneg.mpr h1)]
      · rw [div_le_iff₀ hsq_pos]
        nlinarith [sq_nonneg (3 * x - 2 * δ)]
    · push Not at h2
      by_cases h3 : -δ < x
      · rw [flybyKernel_of_mem_Ioc_neg ⟨h3, h2⟩]
        constructor
        · rw [le_div_iff₀ hsq_pos]
          nlinarith [sq_nonneg (3 * x + 2 * δ)]
        · rw [div_le_iff₀ hsq_pos]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x + δ) h2]
      · push Not at h3
        rw [flybyKernel_of_le_neg hδ h3]; constructor <;> norm_num

/-- Initial boundary value $\mu(0) = \Delta r(0) - \tau \dot{\Delta r}(0)$ placing the auxiliary
flyby variable on its constant-closing-speed steady-state manifold at $t = 0$. -/
noncomputable def initialFlybyValue (τ δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  smoothedSep δ r_a0 r_g0 -
    τ * (inner ℝ (r_a0 - r_g0) (v_a0 - v_g0) / smoothedSep δ r_a0 r_g0)

lemma initialFlybyValue_def (τ δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)) :
    initialFlybyValue τ δ r_a0 r_g0 v_a0 v_g0 =
      smoothedSep δ r_a0 r_g0 -
        τ * (inner ℝ (r_a0 - r_g0) (v_a0 - v_g0) / smoothedSep δ r_a0 r_g0) := by rfl

@[simp, grind =]
theorem initialFlybyValue_sub_smoothedSep (τ δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)) :
    initialFlybyValue τ δ r_a0 r_g0 v_a0 v_g0 - smoothedSep δ r_a0 r_g0 =
      -τ * (inner ℝ (r_a0 - r_g0) (v_a0 - v_g0) / smoothedSep δ r_a0 r_g0) := by
  unfold initialFlybyValue
  ring

@[simp, grind =]
theorem initialFlybyValue_zero_tau (δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)) :
    initialFlybyValue 0 δ r_a0 r_g0 v_a0 v_g0 = smoothedSep δ r_a0 r_g0 := by
  simp [initialFlybyValue]

/-- Symmetry of `initialFlybyValue` under simultaneous exchange of attacker and guard states. -/
theorem initialFlybyValue_symm (τ δ : ℝ)
    (r_a0 r_g0 v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)) :
    initialFlybyValue τ δ r_a0 r_g0 v_a0 v_g0 =
      initialFlybyValue τ δ r_g0 r_a0 v_g0 v_a0 := by
  have hinner : inner ℝ (r_a0 - r_g0) (v_a0 - v_g0) =
      inner ℝ (r_g0 - r_a0) (v_g0 - v_a0) := by
    rw [show r_a0 - r_g0 = -(r_g0 - r_a0) by abel,
      show v_a0 - v_g0 = -(v_g0 - v_a0) by abel, inner_neg_left, inner_neg_right, neg_neg]
  rw [initialFlybyValue, initialFlybyValue, smoothedSep_symm δ r_a0 r_g0, hinner]

/-- Along differentiable trajectories `r_a, r_g` at `t = 0` with `0 < δ`, `initialFlybyValue`
equals `Δr(0) - τ * deriv Δr 0`. -/
theorem initialFlybyValue_eq_sub_mul_deriv {δ : ℝ} (hδ : 0 < δ) (τ : ℝ)
    {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)} {v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)}
    (ha : HasDerivAt r_a v_a0 0) (hg : HasDerivAt r_g v_g0 0) :
    initialFlybyValue τ δ (r_a 0) (r_g 0) v_a0 v_g0 =
      smoothedSep δ (r_a 0) (r_g 0) -
        τ * deriv (fun s ↦ smoothedSep δ (r_a s) (r_g s)) 0 := by
  rw [(hasDerivAt_smoothedSep hδ ha hg).deriv, initialFlybyValue]

/-- Steady-state flyby trajectory $\mu_{\mathrm{ss}}(t) = (\Delta r_0 + c t) - \tau c$ lagging
behind a constant-closing-speed separation $\Delta r(t) = \Delta r_0 + c t$ by $-\tau c$. -/
def steadyStateFlyby (τ Δr₀ c t : ℝ) : ℝ :=
  Δr₀ + c * t - τ * c

lemma steadyStateFlyby_def (τ Δr₀ c t : ℝ) :
    steadyStateFlyby τ Δr₀ c t = Δr₀ + c * t - τ * c := by rfl

@[simp, grind =]
theorem steadyStateFlyby_zero (τ Δr₀ c : ℝ) :
    steadyStateFlyby τ Δr₀ c 0 = Δr₀ - τ * c := by
  simp [steadyStateFlyby]

@[simp, grind =]
theorem steadyStateFlyby_sub_sep (τ Δr₀ c t : ℝ) :
    steadyStateFlyby τ Δr₀ c t - (Δr₀ + c * t) = -τ * c := by
  unfold steadyStateFlyby
  ring

private lemma hasDerivAt_steadyStateFlyby_raw (τ Δr₀ c t : ℝ) :
    HasDerivAt (steadyStateFlyby τ Δr₀ c) c t := by
  unfold steadyStateFlyby
  have hd : HasDerivAt (fun s ↦ Δr₀ + c * s - τ * c) (0 + c * 1) t :=
    ((hasDerivAt_const t Δr₀).fun_add ((hasDerivAt_id t).const_mul c)).sub_const (τ * c)
  rwa [zero_add, mul_one] at hd

/-- When the constant closing rate satisfies `c < -δ / τ` with `0 < τ`, the steady-state trajectory
`μ_ss(t) = (Δr₀ + c * t) - τ * c` remains strictly in the active tracking region
`μ_ss(t) - (Δr₀ + c * t) > δ` and solves `μ̇ = flybyRHS τ δ μ (Δr₀ + c * t)` for all `t : ℝ`. -/
theorem hasDerivAt_steadyStateFlyby {τ δ Δr₀ c : ℝ} (hτ : 0 < τ) (hc : c < -δ / τ) (t : ℝ) :
    HasDerivAt (steadyStateFlyby τ Δr₀ c)
      (flybyRHS τ δ (steadyStateFlyby τ Δr₀ c t) (Δr₀ + c * t)) t := by
  have hlag : δ < steadyStateFlyby τ Δr₀ c t - (Δr₀ + c * t) := by
    rw [steadyStateFlyby_sub_sep]
    have hmul : c * τ < (-δ / τ) * τ := mul_lt_mul_of_pos_right hc hτ
    rw [div_mul_cancel₀ (-δ) hτ.ne'] at hmul
    linarith
  have hrhs : flybyRHS τ δ (steadyStateFlyby τ Δr₀ c t) (Δr₀ + c * t) = c := by
    rw [flybyRHS_of_gt_sub hlag, steadyStateFlyby_sub_sep]
    have hne : τ ≠ 0 := hτ.ne'
    field_simp
  rw [hrhs]
  exact hasDerivAt_steadyStateFlyby_raw τ Δr₀ c t

/-- Exponential convergence to the steady-state lag under constant closing speed: any continuous
solution `μ` on `[0, T]` solving `μ̇ = flybyRHS τ δ μ (Δr₀ + c * t)` on `(0, T)` inside the active
region `μ(t) - (Δr₀ + c * t) > δ` satisfies
`μ(t) - μ_ss(t) = (μ(0) - μ_ss(0)) * Real.exp (-t / τ)` on `[0, T]`. -/
theorem flyby_sub_steadyStateFlyby_eq_exp_of_Ioo {τ δ Δr₀ c T : ℝ} (hτ : 0 < τ)
    {μ : ℝ → ℝ} (hμ_cont : ContinuousOn μ (Icc 0 T))
    (hμ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt μ (flybyRHS τ δ (μ s) (Δr₀ + c * s)) s)
    (hμ_gt : ∀ s ∈ Ioo 0 T, δ < μ s - (Δr₀ + c * s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    μ t - steadyStateFlyby τ Δr₀ c t =
      (μ 0 - steadyStateFlyby τ Δr₀ c 0) * Real.exp (-t / τ) := by
  let g : ℝ → ℝ := fun s ↦ (μ s - steadyStateFlyby τ Δr₀ c s) * Real.exp (s / τ)
  have hg_eq : g t = g 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rfl
    · have hg_cont : ContinuousOn g (Icc 0 t) := by
        refine ((hμ_cont.mono (Icc_subset_Icc_right ht.2)).sub ?_).mul ?_
        · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
            continuous_const).continuousOn
        · exact (Real.continuous_exp.comp (continuous_id.div_const τ)).continuousOn
      have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := by
        intro s hs
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hd_mu : HasDerivAt μ (-(μ s - (Δr₀ + c * s)) / τ) s := by
          simpa [flybyRHS_of_gt_sub (hμ_gt s hsT)] using hμ_deriv s hsT
        have hd_ss : HasDerivAt (steadyStateFlyby τ Δr₀ c) c s :=
          hasDerivAt_steadyStateFlyby_raw τ Δr₀ c s
        have hd_diff : HasDerivAt (fun u ↦ μ u - steadyStateFlyby τ Δr₀ c u)
            (-(μ s - steadyStateFlyby τ Δr₀ c s) / τ) s := by
          have hsub := hd_mu.fun_sub hd_ss
          have hval : -(μ s - (Δr₀ + c * s)) / τ - c =
              -(μ s - steadyStateFlyby τ Δr₀ c s) / τ := by
            rw [steadyStateFlyby_def]
            have hne : τ ≠ 0 := hτ.ne'
            field_simp
            ring
          exact hval ▸ hsub
        have hd_exp : HasDerivAt (fun u ↦ Real.exp (u / τ)) (Real.exp (s / τ) * (1 / τ)) s :=
          ((hasDerivAt_id s).div_const τ).exp
        have hmul := hd_diff.fun_mul hd_exp
        have hzero : -(μ s - steadyStateFlyby τ Δr₀ c s) / τ * Real.exp (s / τ) +
            (μ s - steadyStateFlyby τ Δr₀ c s) * (Real.exp (s / τ) * (1 / τ)) = 0 := by ring
        exact hzero ▸ hmul
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos hg_cont
        (fun s hs ↦ hg_deriv s hs)
      have hsub_zero : (g t - g 0) / (t - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hsub_zero
      rcases hsub_zero with hgt | ht0
      · exact sub_eq_zero.mp hgt
      · exact False.elim (ht_pos.ne' ht0)
  have hexp : Real.exp (t / τ) * Real.exp (-t / τ) = 1 := by
    rw [← Real.exp_add, show t / τ + -t / τ = 0 by ring, Real.exp_zero]
  calc μ t - steadyStateFlyby τ Δr₀ c t
      = g t * Real.exp (-t / τ) := by
          dsimp [g]; rw [mul_assoc, hexp, mul_one]
    _ = g 0 * Real.exp (-t / τ) := by rw [hg_eq]
    _ = (μ 0 - steadyStateFlyby τ Δr₀ c 0) * Real.exp (-t / τ) := by
          simp [g]

/-- Exponential convergence to the steady-state lag on `[0, T]` when `HasDerivAt` and the active
region condition `μ(t) - (Δr₀ + c * t) > δ` hold across `[0, T]`. -/
theorem flyby_sub_steadyStateFlyby_eq_exp {τ δ Δr₀ c T : ℝ} (hτ : 0 < τ)
    {μ : ℝ → ℝ}
    (hμ_deriv : ∀ s ∈ Icc 0 T, HasDerivAt μ (flybyRHS τ δ (μ s) (Δr₀ + c * s)) s)
    (hμ_gt : ∀ s ∈ Icc 0 T, δ < μ s - (Δr₀ + c * s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    μ t - steadyStateFlyby τ Δr₀ c t =
      (μ 0 - steadyStateFlyby τ Δr₀ c 0) * Real.exp (-t / τ) :=
  flyby_sub_steadyStateFlyby_eq_exp_of_Ioo hτ
    (fun s hs ↦ (hμ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hμ_deriv s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hμ_gt s (Ioo_subset_Icc_self hs))
    ht

/-- Constancy of the auxiliary flyby variable `μ` whenever the smoothed separation stays at least
`μ(t) + δ` across `(t₁, t₂)`. -/
theorem flyby_eq_const_of_add_delta_le {τ δ t₁ t₂ : ℝ} (hδ : 0 < δ) {μ Δr : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Icc t₁ t₂))
    (hμ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt μ (flybyRHS τ δ (μ t) (Δr t)) t)
    (hsep : ∀ t ∈ Ioo t₁ t₂, μ t + δ ≤ Δr t) :
    ∀ t ∈ Icc t₁ t₂, μ t = μ t₁ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hzero : ∀ s ∈ Ioo t₁ t, HasDerivAt μ 0 s := by
      intro s hs
      have hs12 : s ∈ Ioo t₁ t₂ := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hle : μ s - Δr s ≤ -δ := by linarith [hsep s hs12]
      simpa [flybyRHS_of_sub_le_neg hδ hle] using hμ_deriv s hs12
    obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope μ (fun _ ↦ (0 : ℝ)) hlt
      (hμ_cont.mono (Icc_subset_Icc_right ht.2)) hzero
    have hdiv : (μ t - μ t₁) / (t - t₁) = 0 := hslope.symm
    rw [div_eq_zero_iff] at hdiv
    rcases hdiv with hsub | hdiff
    · exact sub_eq_zero.mp hsub
    · exact False.elim ((sub_ne_zero.mpr hlt.ne') hdiff)

/-- Piecewise exponential pre-flyby and unit post-flyby approximation to the auxiliary flyby
costate $\lambda_\mu(t)$ around the flyby time $t_{\mathrm{fb}}$. -/
noncomputable def approxCostateMu (τ t_fb t : ℝ) : ℝ :=
  if t ≤ t_fb then Real.exp ((t - t_fb) / τ) else 1

lemma approxCostateMu_def (τ t_fb t : ℝ) :
    approxCostateMu τ t_fb t = if t ≤ t_fb then Real.exp ((t - t_fb) / τ) else 1 := by rfl

theorem approxCostateMu_of_le {t t_fb : ℝ} (ht : t ≤ t_fb) (τ : ℝ) :
    approxCostateMu τ t_fb t = Real.exp ((t - t_fb) / τ) := by
  rw [approxCostateMu, ite_eq_left ht]

theorem approxCostateMu_of_gt {t t_fb : ℝ} (ht : t_fb < t) (τ : ℝ) :
    approxCostateMu τ t_fb t = 1 := by
  rw [approxCostateMu, ite_eq_right (not_le.mpr ht)]

@[simp, grind =]
theorem approxCostateMu_self (τ t_fb : ℝ) : approxCostateMu τ t_fb t_fb = 1 := by
  simp [approxCostateMu]

/-- Strict positivity of `approxCostateMu`. -/
theorem approxCostateMu_pos (τ t_fb t : ℝ) : 0 < approxCostateMu τ t_fb t := by
  by_cases ht : t ≤ t_fb
  · rw [approxCostateMu_of_le ht]; exact Real.exp_pos _
  · rw [approxCostateMu_of_gt (not_le.mp ht)]; exact zero_lt_one

/-- Upper bound `approxCostateMu τ t_fb t ≤ 1` when `0 < τ`. -/
theorem approxCostateMu_le_one {τ : ℝ} (hτ : 0 < τ) (t_fb t : ℝ) :
    approxCostateMu τ t_fb t ≤ 1 := by
  by_cases ht : t ≤ t_fb
  · rw [approxCostateMu_of_le ht, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hτ.le
  · rw [approxCostateMu_of_gt (not_le.mp ht)]

/-- Continuity of `approxCostateMu τ t_fb` across all `t : ℝ`. -/
theorem continuous_approxCostateMu (τ t_fb : ℝ) : Continuous (approxCostateMu τ t_fb) := by
  refine continuous_if_le continuous_id continuous_const
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const τ)).continuousOn
    continuous_const.continuousOn ?_
  intro x hx
  have hxeq : x = t_fb := hx
  simp [hxeq]

/-- Pre-flyby derivative `HasDerivAt (approxCostateMu τ t_fb) (approxCostateMu τ t_fb t / τ) t` on
`Iio t_fb`. -/
theorem hasDerivAt_approxCostateMu_of_lt {t_fb t : ℝ} (ht : t ∈ Iio t_fb) (τ : ℝ) :
    HasDerivAt (approxCostateMu τ t_fb) (approxCostateMu τ t_fb t / τ) t := by
  have hlt : t < t_fb := ht
  rw [approxCostateMu_of_le hlt.le]
  have hd : HasDerivAt (fun s ↦ Real.exp ((s - t_fb) / τ))
      (Real.exp ((t - t_fb) / τ) * (1 / τ)) t :=
    (((hasDerivAt_id t).sub_const t_fb).div_const τ).exp
  have hval : Real.exp ((t - t_fb) / τ) * (1 / τ) = Real.exp ((t - t_fb) / τ) / τ :=
    mul_one_div _ _
  refine (hval ▸ hd).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hlt] with s hs using approxCostateMu_of_le hs.le τ

/-- Post-flyby derivative `HasDerivAt (approxCostateMu τ t_fb) 0 t` on `Ioi t_fb`. -/
theorem hasDerivAt_approxCostateMu_of_gt {t_fb t : ℝ} (ht : t ∈ Ioi t_fb) (τ : ℝ) :
    HasDerivAt (approxCostateMu τ t_fb) 0 t := by
  refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using approxCostateMu_of_gt hs τ

end FlybyDynamics

/-! ### 4. Exact Running Minimum Separation (`μ_BZB`) -/

section RunningMinSep

/-- Exact running minimum separation
$\mu_{\mathrm{BZB}}(t) = \inf_{s \in [0, t]} \|r_a(s) - r_g(s)\|$ over $[0, t]$. -/
noncomputable def runningMinSep (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  sInf ((fun s ↦ ‖r_a s - r_g s‖) '' Icc 0 t)

lemma runningMinSep_def (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    runningMinSep r_a r_g t = sInf ((fun s ↦ ‖r_a s - r_g s‖) '' Icc 0 t) := by rfl

private lemma bddBelow_sep_image (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) (S : Set ℝ) :
    BddBelow ((fun s ↦ ‖r_a s - r_g s‖) '' S) :=
  ⟨0, by rintro _ ⟨s, -, rfl⟩; exact norm_nonneg _⟩

/-- Symmetry of `runningMinSep` under swapping the two trajectories. -/
theorem runningMinSep_symm (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    runningMinSep r_a r_g t = runningMinSep r_g r_a t := by
  simp only [runningMinSep, norm_sub_rev]

/-- Nonnegativity `0 ≤ runningMinSep r_a r_g t`. -/
theorem runningMinSep_nonneg (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ runningMinSep r_a r_g t :=
  Real.sInf_nonneg (by rintro _ ⟨s, -, rfl⟩; exact norm_nonneg _)

/-- At `t = 0`, `runningMinSep r_a r_g 0 = ‖r_a 0 - r_g 0‖`. -/
@[simp, grind =]
theorem runningMinSep_zero (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) :
    runningMinSep r_a r_g 0 = ‖r_a 0 - r_g 0‖ := by
  simp [runningMinSep]

/-- Pointwise lower-bound property: `runningMinSep r_a r_g t ≤ ‖r_a s - r_g s‖` for every
`s ∈ Icc 0 t`. -/
theorem runningMinSep_le_of_mem (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) {s t : ℝ}
    (hs : s ∈ Icc 0 t) :
    runningMinSep r_a r_g t ≤ ‖r_a s - r_g s‖ :=
  csInf_le (bddBelow_sep_image r_a r_g (Icc 0 t)) ⟨s, hs, rfl⟩

/-- Instantaneous lower bound `runningMinSep r_a r_g t ≤ ‖r_a t - r_g t‖` for `0 ≤ t`. -/
theorem runningMinSep_le_self {t : ℝ} (ht : 0 ≤ t) (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) :
    runningMinSep r_a r_g t ≤ ‖r_a t - r_g t‖ :=
  runningMinSep_le_of_mem r_a r_g ⟨ht, le_rfl⟩

/-- Greatest-lower-bound characterization of `runningMinSep` for `0 ≤ t`. -/
theorem le_runningMinSep_iff {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ} (ht : 0 ≤ t) :
    c ≤ runningMinSep r_a r_g t ↔ ∀ s ∈ Icc 0 t, c ≤ ‖r_a s - r_g s‖ := by
  rw [runningMinSep, le_csInf_iff (bddBelow_sep_image r_a r_g (Icc 0 t))
    ((nonempty_Icc.mpr ht).image _)]
  constructor
  · exact fun h s hs ↦ h _ ⟨s, hs, rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩; exact h s hs

/-- Antitonicity of `runningMinSep r_a r_g` on `[0, ∞)`. -/
theorem antitoneOn_runningMinSep (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) :
    AntitoneOn (runningMinSep r_a r_g) (Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  exact csInf_le_csInf (bddBelow_sep_image r_a r_g (Icc 0 t₂))
    ((nonempty_Icc.mpr ht₁).image _) (image_mono (Icc_subset_Icc_right ht₁₂))

/-- Attainment of `runningMinSep` on `Icc 0 t` for trajectories continuous on `Icc 0 t` when
`0 ≤ t`. -/
theorem exists_mem_Icc_eq_runningMinSep_of_continuousOn {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn r_a (Icc 0 t)) (hg : ContinuousOn r_g (Icc 0 t)) :
    ∃ t_fb ∈ Icc 0 t, ‖r_a t_fb - r_g t_fb‖ = runningMinSep r_a r_g t := by
  have hcomp : IsCompact ((fun s ↦ ‖r_a s - r_g s‖) '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn (ha.sub hg))
  have hne : ((fun s ↦ ‖r_a s - r_g s‖) '' Icc 0 t).Nonempty := (nonempty_Icc.mpr ht).image _
  simpa [runningMinSep] using hcomp.sInf_mem hne

/-- Attainment of `runningMinSep` on `Icc 0 t` for continuous trajectories `r_a, r_g` when
`0 ≤ t`. -/
theorem exists_mem_Icc_eq_runningMinSep {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : 0 ≤ t) (ha : Continuous r_a) (hg : Continuous r_g) :
    ∃ t_fb ∈ Icc 0 t, ‖r_a t_fb - r_g t_fb‖ = runningMinSep r_a r_g t :=
  exists_mem_Icc_eq_runningMinSep_of_continuousOn ht ha.continuousOn hg.continuousOn

/-- Post-flyby constancy of `runningMinSep`: if `t_fb ∈ Icc 0 t_f` attains the running minimum on
`Icc 0 t_f`, then `runningMinSep r_a r_g t = runningMinSep r_a r_g t_f` for all
`t ∈ Icc t_fb t_f`. -/
theorem runningMinSep_eq_of_mem_Icc_of_eq {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t_fb t_f : ℝ} (ht_fb : t_fb ∈ Icc 0 t_f)
    (hmin : ‖r_a t_fb - r_g t_fb‖ = runningMinSep r_a r_g t_f) :
    ∀ t ∈ Icc t_fb t_f, runningMinSep r_a r_g t = runningMinSep r_a r_g t_f := by
  intro t ht
  have ht0 : 0 ≤ t := ht_fb.1.trans ht.1
  refine le_antisymm ?_ (antitoneOn_runningMinSep r_a r_g ht0 (ht0.trans ht.2) ht.2)
  calc runningMinSep r_a r_g t
      ≤ ‖r_a t_fb - r_g t_fb‖ := runningMinSep_le_of_mem r_a r_g ⟨ht_fb.1, ht.1⟩
    _ = runningMinSep r_a r_g t_f := hmin

/-- Post-flyby constancy of `runningMinSep` stated via `IsMinOn` on `Icc 0 t_f`. -/
theorem runningMinSep_eq_of_isMinOn {r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t_fb t_f : ℝ} (ht_fb : t_fb ∈ Icc 0 t_f)
    (hmin : IsMinOn (fun s ↦ ‖r_a s - r_g s‖) (Icc 0 t_f) t_fb) :
    ∀ t ∈ Icc t_fb t_f, runningMinSep r_a r_g t = runningMinSep r_a r_g t_f := by
  have heq : ‖r_a t_fb - r_g t_fb‖ = runningMinSep r_a r_g t_f :=
    le_antisymm
      ((le_runningMinSep_iff (ht_fb.1.trans ht_fb.2)).mpr hmin)
      (runningMinSep_le_of_mem r_a r_g ht_fb)
  exact runningMinSep_eq_of_mem_Icc_of_eq ht_fb heq

end RunningMinSep

end Papers.arxiv_2606_13012.Dynamics
