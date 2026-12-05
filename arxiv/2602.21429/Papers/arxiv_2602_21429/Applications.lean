module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Ahmed Allibhoy, Fabio
   Pasqualetti, "Provably Safe Generative Sampling with Constricting Barrier Functions",
   arXiv:2602.21429 (v3), https://arxiv.org/abs/2602.21429v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21429.ConstrictingBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concrete Barrier Constructions, Separable QP, Disjunctive Windows, and Latent Diffusion

Formalizes the domain-specific barrier functions, block-separable quadratic program (QP)
decomposition, average second-difference curvature smoothness barrier, non-convex disjunctive
window barrier and LogSumExp surrogate, latent-diffusion decoder pullback barrier, and a
non-vacuous planar constricting CBF safe-sampling witness from Section 5 and Appendix A.2 & A.4
of Gadginmath, Allibhoy, and Pasqualetti (`arXiv:2602.21429v3`).

## Main declarations

* `Papers.arxiv_2602_21429.lorenzField`,
  `Papers.arxiv_2602_21429.lorenzTrajectoryBarrier`,
  `Papers.arxiv_2602_21429.lorenzTrajectoryBarrier_euler_eq` — Lorenz dynamics and discrete
  trajectory physics-consistency barrier (`sec:lorenz`, `eqn:lorenz`).
* `Papers.arxiv_2602_21429.colorRampMask`,
  `Papers.arxiv_2602_21429.colorRampMask_mem_Icc`,
  `Papers.arxiv_2602_21429.pixelBarrier`,
  `Papers.arxiv_2602_21429.separableHalfspaceQp_decomposition` — per-pixel image barriers,
  linear ramp spatial mask, and block-separable QP reduction (`sec:safe_image`,
  `eqn:spatial_barrier`, `eqn:color_mask`, `eqn:color_barrier`).
* `Papers.arxiv_2602_21429.actionSmoothnessBarrier`,
  `Papers.arxiv_2602_21429.actionSmoothnessBarrier_const_eq`,
  `Papers.arxiv_2602_21429.actionSmoothnessBarrier_affine_eq` — average second-difference
  curvature smoothness barrier for robot trajectory generation (`sec:pusht_smooth`).
* `Papers.arxiv_2602_21429.disjunctiveBarrier`,
  `Papers.arxiv_2602_21429.safeSet_disjunctiveBarrier_eq`,
  `Papers.arxiv_2602_21429.disjunctiveBarrier_nonconvex_witness`,
  `Papers.arxiv_2602_21429.logSumExpBarrier`,
  `Papers.arxiv_2602_21429.softmaxWeightA`,
  `Papers.arxiv_2602_21429.softmaxWeightB`,
  `Papers.arxiv_2602_21429.fderiv_logSumExpBarrier`,
  `Papers.arxiv_2602_21429.disjunctiveBarrier_lt_logSumExpBarrier`,
  `Papers.arxiv_2602_21429.logSumExpBarrier_le_disjunctiveBarrier_add`,
  `Papers.arxiv_2602_21429.contDiff_logSumExpBarrier` — non-convex union-of-basins barrier,
  smooth LogSumExp surrogate (`eq:lse-barrier`), softmax-weighted gradient, approximation bounds,
  and smoothness (`sec:disjunctive-window`).
* `Papers.arxiv_2602_21429.latentBarrier`,
  `Papers.arxiv_2602_21429.fderiv_latentBarrier`,
  `Papers.arxiv_2602_21429.latent_constricting_safe_decoded`,
  `Papers.arxiv_2602_21429.mem_safeSet_decoded_of_latent_constricting_cbf` — decoder pullback
  barrier, chain-rule gradient, and decoded-sample safety (`app:latent_diffusion`,
  `eq:latent_barrier`, `eq:latent_gradient`).
* `Papers.arxiv_2602_21429.planarDiskBarrier`,
  `Papers.arxiv_2602_21429.planarInitialSample`,
  `Papers.arxiv_2602_21429.planarLinearConstriction`,
  `Papers.arxiv_2602_21429.planarGuidedTrajectory`,
  `Papers.arxiv_2602_21429.planarWitness_initial_and_nontrivial`,
  `Papers.arxiv_2602_21429.planarWitness_dynamics_and_cbf`,
  `Papers.arxiv_2602_21429.exists_constricting_cbf_safe_sampling_witness` — concrete
  non-vacuous 2D safe-sampling trajectory starting outside `Dynamics.safeSet planarDiskBarrier` at
  `t = 1` and entering `Dynamics.safeSet planarDiskBarrier` at `t = 0` under `linearConstriction`.

## Source correspondence

* `main.tex`: Section 5.1 (`sec:lorenz`, `eqn:lorenz`),
  Section 5.2 (`sec:safe_image`, `eqn:spatial_barrier`, `eqn:color_mask`, `eqn:color_barrier`),
  Section 5.3 (`sec:pusht_smooth`), compiled Appendix A.2 (`sec:disjunctive-window`,
  `eq:lse-barrier`), and compiled Appendix A.4 (`app:latent_diffusion`, `eq:latent_barrier`,
  `eq:latent_gradient`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_21429

open Set

/-! ### Lorenz System Physics-Consistency Barrier (`sec:lorenz`, `eqn:lorenz`) -/

section LorenzBarrier

/-- Lorenz system vector field
`f(z) = (σ (z₁ - z₀), z₀ (ρ - z₂) - z₁, z₀ z₁ - β z₂)` on `EuclideanSpace ℝ (Fin 3)`
(`sec:lorenz`, `eqn:lorenz`, where `(σ, ρ, β) = (10, 28, 8 / 3)`). -/
noncomputable def lorenzField (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (z 1 - z 0), z 0 * (ρ - z 2) - z 1, z 0 * z 1 - β * z 2]

/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β z =
      WithLp.toLp 2 ![σ * (z 1 - z 0), z 0 * (ρ - z 2) - z 1, z 0 * z 1 - β * z 2] := rfl

/-- Coordinate evaluation of `lorenzField` at `i : Fin 3`. -/
@[simp, grind =]
theorem lorenzField_apply (σ ρ β : ℝ) (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenzField σ ρ β z i =
      ![σ * (z 1 - z 0), z 0 * (ρ - z 2) - z 1, z 0 * z 1 - β * z 2] i := rfl

/-- Discrete-time physics-consistency barrier function for Lorenz trajectories
`h(z) = e - (1 / L) ∑_{l=0}^{L-1} ‖(1 / Δ) • (z_{l+1} - z_l) - f(z_l)‖ ^ 2`
(`sec:lorenz`). -/
noncomputable def lorenzTrajectoryBarrier {L : ℕ} (σ ρ β Δ e : ℝ)
    (z : Fin (L + 1) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  e - (1 / (L : ℝ)) * ∑ l : Fin L,
    ‖(1 / Δ) • (z l.succ - z l.castSucc) - lorenzField σ ρ β (z l.castSucc)‖ ^ 2

/-- Definitional unfolding of `lorenzTrajectoryBarrier`. -/
theorem lorenzTrajectoryBarrier_def {L : ℕ} (σ ρ β Δ e : ℝ)
    (z : Fin (L + 1) → EuclideanSpace ℝ (Fin 3)) :
    lorenzTrajectoryBarrier σ ρ β Δ e z =
      e - (1 / (L : ℝ)) * ∑ l : Fin L,
        ‖(1 / Δ) • (z l.succ - z l.castSucc) - lorenzField σ ρ β (z l.castSucc)‖ ^ 2 := rfl

/-- Evaluation lemma for `lorenzTrajectoryBarrier`. -/
@[simp, grind =]
theorem lorenzTrajectoryBarrier_apply {L : ℕ} (σ ρ β Δ e : ℝ)
    (z : Fin (L + 1) → EuclideanSpace ℝ (Fin 3)) :
    lorenzTrajectoryBarrier σ ρ β Δ e z =
      e - (1 / (L : ℝ)) * ∑ l : Fin L,
        ‖(1 / Δ) • (z l.succ - z l.castSucc) - lorenzField σ ρ β (z l.castSucc)‖ ^ 2 := rfl

/-- On an exact forward-Euler discretization `z_{l+1} = z_l + Δ • f(z_l)` with `Δ ≠ 0`, the
physics residual vanishes at every step so `lorenzTrajectoryBarrier σ ρ β Δ e z = e`. -/
theorem lorenzTrajectoryBarrier_euler_eq {L : ℕ} {σ ρ β Δ e : ℝ}
    {z : Fin (L + 1) → EuclideanSpace ℝ (Fin 3)} (hΔ : Δ ≠ 0)
    (heuler : ∀ l : Fin L, z l.succ = z l.castSucc + Δ • lorenzField σ ρ β (z l.castSucc)) :
    lorenzTrajectoryBarrier σ ρ β Δ e z = e := by
  rw [lorenzTrajectoryBarrier_apply]
  have hsum : ∑ l : Fin L,
      ‖(1 / Δ) • (z l.succ - z l.castSucc) - lorenzField σ ρ β (z l.castSucc)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [heuler l, add_sub_cancel_left, smul_smul, one_div_mul_cancel hΔ, one_smul, sub_self,
      norm_zero, sq, mul_zero]
  rw [hsum, mul_zero, sub_zero]

/-- For a nonnegative tolerance `0 ≤ e`, an exact forward-Euler Lorenz trajectory with `Δ ≠ 0`
lies in `Dynamics.safeSet (lorenzTrajectoryBarrier σ ρ β Δ e)`. -/
theorem lorenzTrajectoryBarrier_euler_mem_safeSet {L : ℕ} {σ ρ β Δ e : ℝ}
    {z : Fin (L + 1) → EuclideanSpace ℝ (Fin 3)} (hΔ : Δ ≠ 0) (he : 0 ≤ e)
    (heuler : ∀ l : Fin L, z l.succ = z l.castSucc + Δ • lorenzField σ ρ β (z l.castSucc)) :
    z ∈ Dynamics.safeSet (lorenzTrajectoryBarrier σ ρ β Δ e) := by
  rw [Dynamics.mem_safeSet_iff, lorenzTrajectoryBarrier_euler_eq hΔ heuler]
  exact he

end LorenzBarrier

/-! ### Per-Pixel Image Barriers and Separable QP Decomposition (`sec:safe_image`) -/

section ImageBarriers

/-- Linear vertical ramp mask `v(i, j)` over the lower rectangular region
`{ (i, j) | iMin ≤ i ≤ iMax ∧ 1 ≤ j ≤ iMax }` (`sec:safe_image`, `eqn:color_mask`). -/
noncomputable def colorRampMask (iMin iMax : ℕ) (vMin vMax : ℝ) (i j : ℕ) : ℝ :=
  if iMin ≤ i ∧ i ≤ iMax ∧ 1 ≤ j ∧ j ≤ iMax then
    ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ)) * vMax +
      (1 - ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ))) * vMin
  else
    0

/-- Definitional unfolding of `colorRampMask`. -/
theorem colorRampMask_def (iMin iMax : ℕ) (vMin vMax : ℝ) (i j : ℕ) :
    colorRampMask iMin iMax vMin vMax i j =
      if iMin ≤ i ∧ i ≤ iMax ∧ 1 ≤ j ∧ j ≤ iMax then
        ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ)) * vMax +
          (1 - ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ))) * vMin
      else
        0 := rfl

/-- Evaluation lemma for `colorRampMask`. -/
@[simp, grind =]
theorem colorRampMask_apply (iMin iMax : ℕ) (vMin vMax : ℝ) (i j : ℕ) :
    colorRampMask iMin iMax vMin vMax i j =
      if iMin ≤ i ∧ i ≤ iMax ∧ 1 ≤ j ∧ j ≤ iMax then
        ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ)) * vMax +
          (1 - ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ))) * vMin
      else
        0 := rfl

/-- When `iMin < iMax` and `vMin, vMax ∈ [0, 1]`, the spatial ramp mask takes values in `[0, 1]`
at every pixel `(i, j)` (`eqn:color_mask`). -/
theorem colorRampMask_mem_Icc {iMin iMax : ℕ} {vMin vMax : ℝ}
    (hBounds : iMin < iMax) (hvMin : vMin ∈ Icc (0 : ℝ) 1) (hvMax : vMax ∈ Icc (0 : ℝ) 1)
    (i j : ℕ) :
    colorRampMask iMin iMax vMin vMax i j ∈ Icc (0 : ℝ) 1 := by
  rw [colorRampMask_apply]
  split_ifs with hreg
  · obtain ⟨hi1, hi2, _, _⟩ := hreg
    have hden : (0 : ℝ) < (iMax : ℝ) - (iMin : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hBounds)
    have hnum0 : (0 : ℝ) ≤ (i : ℝ) - (iMin : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hi1)
    have hnum1 : (i : ℝ) - (iMin : ℝ) ≤ (iMax : ℝ) - (iMin : ℝ) :=
      sub_le_sub_right (Nat.cast_le.mpr hi2) _
    set t : ℝ := ((i : ℝ) - (iMin : ℝ)) / ((iMax : ℝ) - (iMin : ℝ))
    have ht0 : 0 ≤ t := div_nonneg hnum0 hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr hnum1
    refine ⟨?_, ?_⟩
    · exact add_nonneg (mul_nonneg ht0 hvMax.1) (mul_nonneg (sub_nonneg.mpr ht1) hvMin.1)
    · have hle : t * vMax + (1 - t) * vMin ≤ t * 1 + (1 - t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hvMax.2 ht0)
          (mul_le_mul_of_nonneg_left hvMin.2 (sub_nonneg.mpr ht1))
      linarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- At the upper boundary row `i = iMin` inside the active column range, `colorRampMask`
evaluates to `vMin`. -/
theorem colorRampMask_at_iMin {iMin iMax j : ℕ} {vMin vMax : ℝ}
    (hBounds : iMin < iMax) (hj1 : 1 ≤ j) (hj2 : j ≤ iMax) :
    colorRampMask iMin iMax vMin vMax iMin j = vMin := by
  rw [colorRampMask_apply, ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot ⟨le_rfl, hBounds.le, hj1, hj2⟩)]
  simp

/-- At the lower boundary row `i = iMax` inside the active column range, `colorRampMask`
evaluates to `vMax`. -/
theorem colorRampMask_at_iMax {iMin iMax j : ℕ} {vMin vMax : ℝ}
    (hBounds : iMin < iMax) (hj1 : 1 ≤ j) (hj2 : j ≤ iMax) :
    colorRampMask iMin iMax vMin vMax iMax j = vMax := by
  have hne : (iMax : ℝ) - (iMin : ℝ) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hBounds))
  rw [colorRampMask_apply, ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot ⟨hBounds.le, le_rfl, hj1, hj2⟩), div_self hne]
  ring

/-- Per-pixel spatial or color-intensity barrier function
`h_p(x) = e - v(p) * ‖x(p) - x*(p)‖ ^ 2` (`sec:safe_image`, `eqn:spatial_barrier`,
`eqn:color_barrier`). -/
def pixelBarrier {P C : Type*} [NormedAddCommGroup C] (e : ℝ) (v : P → ℝ)
    (xStar x : P → C) (p : P) : ℝ :=
  e - v p * ‖x p - xStar p‖ ^ 2

/-- Definitional unfolding of `pixelBarrier`. -/
theorem pixelBarrier_def {P C : Type*} [NormedAddCommGroup C] (e : ℝ) (v : P → ℝ)
    (xStar x : P → C) (p : P) :
    pixelBarrier e v xStar x p = e - v p * ‖x p - xStar p‖ ^ 2 := rfl

/-- Evaluation lemma for `pixelBarrier`. -/
@[simp, grind =]
theorem pixelBarrier_apply {P C : Type*} [NormedAddCommGroup C] (e : ℝ) (v : P → ℝ)
    (xStar x : P → C) (p : P) :
    pixelBarrier e v xStar x p = e - v p * ‖x p - xStar p‖ ^ 2 := rfl

/-- The Fréchet derivative of `x ↦ pixelBarrier e v xStar x p` depends only on the `p`-th pixel
component `w p`, pairing it against `(-2 * v p) • (x p - xStar p)`. -/
theorem fderiv_pixelBarrier_apply {P C : Type*} [Finite P] [NormedAddCommGroup C]
    [InnerProductSpace ℝ C] (e : ℝ) (v : P → ℝ) (xStar x w : P → C) (p : P) :
    fderiv ℝ (fun y : P → C ↦ pixelBarrier e v xStar y p) x w =
      inner ℝ ((-2 * v p) • (x p - xStar p)) (w p) := by
  let _ := Fintype.ofFinite P
  let projP : (P → C) →L[ℝ] C := ContinuousLinearMap.proj p
  have hproj0 : HasFDerivAt (fun y : P → C ↦ y p) projP x := projP.hasFDerivAt
  have hproj : HasFDerivAt (fun y : P → C ↦ y p - xStar p) projP x :=
    HasFDerivAt.sub_const (xStar p) hproj0
  have hcomp : HasFDerivAt (fun y : P → C ↦ ‖y p - xStar p‖ ^ 2)
      ((2 • innerSL ℝ (x p - xStar p)).comp projP) x :=
    hproj.norm_sq
  have hbar : HasFDerivAt (fun y : P → C ↦ e - v p * ‖y p - xStar p‖ ^ 2)
      (0 - v p • ((2 • innerSL ℝ (x p - xStar p)).comp projP)) x :=
    (hasFDerivAt_const e x).sub (hcomp.const_mul (v p))
  have hfd : fderiv ℝ (fun y : P → C ↦ pixelBarrier e v xStar y p) x =
      -(v p • ((2 • innerSL ℝ (x p - xStar p)).comp projP)) := by
    change fderiv ℝ (fun y : P → C ↦ e - v p * ‖y p - xStar p‖ ^ 2) x = _
    rw [hbar.fderiv, zero_sub]
  rw [hfd, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, inner_smul_left, starRingEnd_apply,
    star_trivial]
  dsimp [projP]
  ring

/-- Per-pixel halfspace feasibility of the block-diagonal projection
`u*(p) = Dynamics.halfspaceProj (-a p) (-b p) 0` when `0 ≤ b p ∨ a p ≠ 0` (`sec:safe_image`). -/
theorem separableHalfspaceQp_feasible {P C : Type*} [NormedAddCommGroup C]
    [InnerProductSpace ℝ C] (a : P → C) (b : P → ℝ)
    (hfeas : ∀ p : P, 0 ≤ b p ∨ a p ≠ 0) (p : P) :
    inner ℝ (a p) (Dynamics.halfspaceProj (-a p) (-b p) 0) ≤ b p := by
  have hcond : -b p ≤ inner ℝ (-a p) 0 ∨ -a p ≠ 0 := by
    rcases hfeas p with hb | ha
    · left
      rw [inner_zero_right]
      linarith
    · right
      exact neg_ne_zero.mpr ha
  have hge := Dynamics.inner_halfspaceProj_ge (-a p) (-b p) 0 hcond
  rw [inner_neg_left] at hge
  linarith

/-- Block-separable QP optimality (`sec:safe_image`, `main.tex:600`): the pixelwise closed-form
projection `u*(p) = Dynamics.halfspaceProj (-a p) (-b p) 0` minimizes the global quadratic cost
`(1 / 2) * ∑ p, ‖u p‖ ^ 2` over all controls satisfying `∀ p, inner ℝ (a p) (u p) ≤ b p`. -/
theorem separableHalfspaceQp_minimizer {P C : Type*} [Fintype P] [NormedAddCommGroup C]
    [InnerProductSpace ℝ C] (a : P → C) (b : P → ℝ) {u : P → C}
    (hu : ∀ p : P, inner ℝ (a p) (u p) ≤ b p) :
    (1 / 2 : ℝ) * ∑ p : P, ‖Dynamics.halfspaceProj (-a p) (-b p) 0‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ p : P, ‖u p‖ ^ 2 := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by norm_num)
  have hge : -b p ≤ inner ℝ (-a p) (u p) := by
    rw [inner_neg_left]
    linarith [hu p]
  have hsq := Dynamics.norm_halfspaceProj_sub_sq_le (-a p) (-b p) 0 (u p) hge
  simpa only [sub_zero] using hsq

/-- Uniqueness of the separable QP minimizer: any feasible `u : P → C` achieving quadratic cost
no greater than `u*(p) = Dynamics.halfspaceProj (-a p) (-b p) 0` equals `u*` pixelwise. -/
theorem separableHalfspaceQp_eq_of_le {P C : Type*} [Fintype P] [NormedAddCommGroup C]
    [InnerProductSpace ℝ C] (a : P → C) (b : P → ℝ) {u : P → C}
    (hu : ∀ p : P, inner ℝ (a p) (u p) ≤ b p)
    (hle : (1 / 2 : ℝ) * ∑ p : P, ‖u p‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ p : P, ‖Dynamics.halfspaceProj (-a p) (-b p) 0‖ ^ 2) :
    u = fun p ↦ Dynamics.halfspaceProj (-a p) (-b p) 0 := by
  have hsum_le : ∑ p : P, ‖u p‖ ^ 2 ≤
      ∑ p : P, ‖Dynamics.halfspaceProj (-a p) (-b p) 0‖ ^ 2 := by
    linarith
  have hterm : ∀ p ∈ (Finset.univ : Finset P),
      ‖Dynamics.halfspaceProj (-a p) (-b p) 0‖ ^ 2 ≤ ‖u p‖ ^ 2 := by
    intro p _
    have hge : -b p ≤ inner ℝ (-a p) (u p) := by
      rw [inner_neg_left]
      linarith [hu p]
    simpa only [sub_zero] using Dynamics.norm_halfspaceProj_sub_sq_le (-a p) (-b p) 0 (u p) hge
  have heq_sq := (Finset.sum_eq_sum_iff_of_le hterm).mp
    (le_antisymm (Finset.sum_le_sum hterm) hsum_le)
  ext p
  have hge : -b p ≤ inner ℝ (-a p) (u p) := by
    rw [inner_neg_left]
    linarith [hu p]
  refine Dynamics.eq_halfspaceProj_of_sq_le (-a p) (-b p) 0 (u p) hge ?_
  have hp := (heq_sq p (Finset.mem_univ p)).symm
  simpa only [sub_zero] using hp.le

/-- Combined block-separable QP decomposition theorem (`sec:safe_image`, `main.tex:600`):
for a finite pixel index set `P` and inner-product pixel space `C`, the decoupled control
`u*(p) = Dynamics.halfspaceProj (-a p) (-b p) 0` is feasible for every per-pixel linear
constraint `inner ℝ (a p) (u* p) ≤ b p`, globally minimizes `(1 / 2) * ∑ p, ‖u p‖ ^ 2`, and is
the unique minimizer. -/
theorem separableHalfspaceQp_decomposition {P C : Type*} [Fintype P] [NormedAddCommGroup C]
    [InnerProductSpace ℝ C] (a : P → C) (b : P → ℝ)
    (hfeas : ∀ p : P, 0 ≤ b p ∨ a p ≠ 0) :
    let uStar : P → C := fun p ↦ Dynamics.halfspaceProj (-a p) (-b p) 0
    (∀ p : P, inner ℝ (a p) (uStar p) ≤ b p) ∧
      (∀ u : P → C, (∀ p : P, inner ℝ (a p) (u p) ≤ b p) →
        (1 / 2 : ℝ) * ∑ p : P, ‖uStar p‖ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p : P, ‖u p‖ ^ 2) ∧
      (∀ u : P → C, (∀ p : P, inner ℝ (a p) (u p) ≤ b p) →
        (1 / 2 : ℝ) * ∑ p : P, ‖u p‖ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p : P, ‖uStar p‖ ^ 2 →
        u = uStar) :=
  ⟨separableHalfspaceQp_feasible a b hfeas,
    fun _ hu ↦ separableHalfspaceQp_minimizer a b hu,
    fun _ hu hle ↦ separableHalfspaceQp_eq_of_le a b hu hle⟩

end ImageBarriers

/-! ### Action Smoothness (Average Curvature) Barrier (`sec:pusht_smooth`) -/

section ActionSmoothness

/-- Action smoothness (average second-difference curvature) barrier function
`h(a) = e_smooth - (1 / S) ∑_{s=1}^{S-1} ‖a_{s+1} - 2 a_s + a_{s-1}‖ ^ 2`
for robot policy trajectory generation (`sec:pusht_smooth`), reindexed over `Fin (S - 1)`. -/
noncomputable def actionSmoothnessBarrier {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    (eSmooth : ℝ) (a : Fin (S + 1) → A) : ℝ :=
  eSmooth - (1 / (S : ℝ)) *
    ∑ s : Fin (S - 1),
      ‖a ⟨s.1 + 2, by omega⟩ - (2 : ℕ) • a ⟨s.1 + 1, by omega⟩ + a ⟨s.1, by omega⟩‖ ^ 2

/-- Definitional unfolding of `actionSmoothnessBarrier`. -/
theorem actionSmoothnessBarrier_def {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    (eSmooth : ℝ) (a : Fin (S + 1) → A) :
    actionSmoothnessBarrier eSmooth a =
      eSmooth - (1 / (S : ℝ)) *
        ∑ s : Fin (S - 1),
          ‖a ⟨s.1 + 2, by omega⟩ - (2 : ℕ) • a ⟨s.1 + 1, by omega⟩ + a ⟨s.1, by omega⟩‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `actionSmoothnessBarrier`. -/
@[simp, grind =]
theorem actionSmoothnessBarrier_apply {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    (eSmooth : ℝ) (a : Fin (S + 1) → A) :
    actionSmoothnessBarrier eSmooth a =
      eSmooth - (1 / (S : ℝ)) *
        ∑ s : Fin (S - 1),
          ‖a ⟨s.1 + 2, by omega⟩ - (2 : ℕ) • a ⟨s.1 + 1, by omega⟩ + a ⟨s.1, by omega⟩‖ ^ 2 :=
  rfl

/-- On a constant action sequence `fun _ ↦ a₀`, the second-difference curvature vanishes so
`actionSmoothnessBarrier eSmooth (fun _ ↦ a₀) = eSmooth` (`sec:pusht_smooth`). -/
theorem actionSmoothnessBarrier_const_eq {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    (eSmooth : ℝ) (a₀ : A) :
    actionSmoothnessBarrier eSmooth (fun _ : Fin (S + 1) ↦ a₀) = eSmooth := by
  rw [actionSmoothnessBarrier_apply]
  have hzero : a₀ - (2 : ℕ) • a₀ + a₀ = 0 := by
    rw [two_nsmul]
    abel
  simp [hzero]

/-- For a nonnegative curvature threshold `0 ≤ eSmooth`, any constant action sequence lies in
`Dynamics.safeSet (actionSmoothnessBarrier eSmooth)`. -/
theorem actionSmoothnessBarrier_const_mem_safeSet {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    (eSmooth : ℝ) (he : 0 ≤ eSmooth) (a₀ : A) :
    (fun _ : Fin (S + 1) ↦ a₀) ∈ Dynamics.safeSet (actionSmoothnessBarrier eSmooth) := by
  rw [Dynamics.mem_safeSet_iff, actionSmoothnessBarrier_const_eq]
  exact he

/-- On an affine action sequence `k ↦ a₀ + (k : ℝ) • v`, the second-difference curvature vanishes
at every interior index so `actionSmoothnessBarrier eSmooth a = eSmooth` (`sec:pusht_smooth`). -/
theorem actionSmoothnessBarrier_affine_eq {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    [Module ℝ A] (eSmooth : ℝ) (a₀ v : A) :
    actionSmoothnessBarrier eSmooth (fun k : Fin (S + 1) ↦ a₀ + (k.1 : ℝ) • v) = eSmooth := by
  rw [actionSmoothnessBarrier_apply]
  have hsum : ∑ s : Fin (S - 1),
      ‖(a₀ + ((s.1 + 2 : ℕ) : ℝ) • v) - (2 : ℕ) • (a₀ + ((s.1 + 1 : ℕ) : ℝ) • v) +
        (a₀ + (s.1 : ℝ) • v)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hdiff :
        (a₀ + ((s.1 + 2 : ℕ) : ℝ) • v) - (2 : ℕ) • (a₀ + ((s.1 + 1 : ℕ) : ℝ) • v) +
          (a₀ + (s.1 : ℝ) • v) = 0 := by
      rw [two_nsmul]
      push_cast
      module
    rw [hdiff, norm_zero, sq, mul_zero]
  rw [hsum, mul_zero, sub_zero]

/-- For a nonnegative curvature threshold `0 ≤ eSmooth`, any affine action sequence
`k ↦ a₀ + (k : ℝ) • v` lies in `Dynamics.safeSet (actionSmoothnessBarrier eSmooth)`. -/
theorem actionSmoothnessBarrier_affine_mem_safeSet {S : ℕ} {A : Type*} [NormedAddCommGroup A]
    [Module ℝ A] (eSmooth : ℝ) (he : 0 ≤ eSmooth) (a₀ v : A) :
    (fun k : Fin (S + 1) ↦ a₀ + (k.1 : ℝ) • v) ∈
      Dynamics.safeSet (actionSmoothnessBarrier eSmooth) := by
  rw [Dynamics.mem_safeSet_iff, actionSmoothnessBarrier_affine_eq]
  exact he

end ActionSmoothness

/-! ### Non-Convex Disjunctive Window Barrier and LogSumExp Surrogate (`sec:disjunctive-window`) -/

section DisjunctiveWindow

/-- Pointwise maximum barrier `h(x) = max(h_A(x), h_B(x))` encoding the union of two safe sets
(`sec:disjunctive-window`, `main.tex:1192`). -/
def disjunctiveBarrier {X : Type*} (hA hB : X → ℝ) (x : X) : ℝ :=
  max (hA x) (hB x)

/-- Definitional unfolding of `disjunctiveBarrier`. -/
theorem disjunctiveBarrier_def {X : Type*} (hA hB : X → ℝ) (x : X) :
    disjunctiveBarrier hA hB x = max (hA x) (hB x) := rfl

/-- Evaluation lemma for `disjunctiveBarrier`. -/
@[simp, grind =]
theorem disjunctiveBarrier_apply {X : Type*} (hA hB : X → ℝ) (x : X) :
    disjunctiveBarrier hA hB x = max (hA x) (hB x) := rfl

/-- The safe set of `disjunctiveBarrier hA hB` equals the union
`Dynamics.safeSet hA ∪ Dynamics.safeSet hB` (`sec:disjunctive-window`). -/
theorem safeSet_disjunctiveBarrier_eq {X : Type*} (hA hB : X → ℝ) :
    Dynamics.safeSet (disjunctiveBarrier hA hB) =
      Dynamics.safeSet hA ∪ Dynamics.safeSet hB := by
  ext x
  simp only [Dynamics.mem_safeSet_iff, disjunctiveBarrier_apply, le_max_iff, mem_union]

/-- Concrete non-convexity witness (`sec:disjunctive-window`, `main.tex:1187-1189`): for two
disjoint Euclidean basins centered at `A = 0` and `B = (2, 0)` with tolerance `e = 1 / 4` and
weight `v = 1`, `A` and `B` both lie in `Dynamics.safeSet (disjunctiveBarrier hA hB)`, whereas
their midpoint `(1 / 2) • (A + B)` does not, so the disjunctive safe set is non-convex. -/
theorem disjunctiveBarrier_nonconvex_witness :
    let A : EuclideanSpace ℝ (Fin 2) := 0
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let hA : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) - (1 : ℝ) * ‖x - A‖ ^ 2
    let hB : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 4 : ℝ) - (1 : ℝ) * ‖x - B‖ ^ 2
    Disjoint (Dynamics.safeSet hA) (Dynamics.safeSet hB) ∧
      A ∈ Dynamics.safeSet (disjunctiveBarrier hA hB) ∧
      B ∈ Dynamics.safeSet (disjunctiveBarrier hA hB) ∧
      (1 / 2 : ℝ) • (A + B) ∉ Dynamics.safeSet (disjunctiveBarrier hA hB) ∧
      ¬ Convex ℝ (Dynamics.safeSet (disjunctiveBarrier hA hB)) := by
  intro A B hA hB
  have hnormAB : ‖A - B‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [A, B]
    norm_num
  have hdisj : Disjoint (Dynamics.safeSet hA) (Dynamics.safeSet hB) := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    rw [Dynamics.mem_safeSet_iff] at hxA hxB
    have hA_le : ‖A - x‖ ^ 2 ≤ 1 / 4 := by
      have hsq : ‖x - A‖ ^ 2 ≤ 1 / 4 := by dsimp [hA] at hxA; linarith
      simpa [norm_sub_rev] using hsq
    have hB_le : ‖x - B‖ ^ 2 ≤ 1 / 4 := by
      dsimp [hB] at hxB
      linarith
    have htri : ‖A - B‖ ≤ ‖A - x‖ + ‖x - B‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (A - x) (x - B)
    have hsq_tri : ‖A - B‖ ^ 2 ≤ (‖A - x‖ + ‖x - B‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : (‖A - x‖ + ‖x - B‖) ^ 2 ≤ 2 * (‖A - x‖ ^ 2 + ‖x - B‖ ^ 2) := by
      nlinarith [sq_nonneg (‖A - x‖ - ‖x - B‖)]
    linarith
  have hmemA : A ∈ Dynamics.safeSet (disjunctiveBarrier hA hB) := by
    rw [safeSet_disjunctiveBarrier_eq]
    left
    rw [Dynamics.mem_safeSet_iff]
    dsimp [hA]
    norm_num
  have hmemB : B ∈ Dynamics.safeSet (disjunctiveBarrier hA hB) := by
    rw [safeSet_disjunctiveBarrier_eq]
    right
    rw [Dynamics.mem_safeSet_iff]
    dsimp [hB]
    norm_num
  have hmidA : ‖(1 / 2 : ℝ) • (A + B) - A‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [A, B]
  have hmidB : ‖(1 / 2 : ℝ) • (A + B) - B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [A, B]
    norm_num
  have hnotMem : (1 / 2 : ℝ) • (A + B) ∉ Dynamics.safeSet (disjunctiveBarrier hA hB) := by
    rw [Dynamics.mem_safeSet_iff, disjunctiveBarrier_apply]
    dsimp [hA, hB]
    rw [hmidA, hmidB]
    norm_num
  have hnonconv : ¬ Convex ℝ (Dynamics.safeSet (disjunctiveBarrier hA hB)) := by
    intro hconv
    have hcomb :
        (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B ∈ Dynamics.safeSet (disjunctiveBarrier hA hB) :=
      hconv hmemA hmemB (by norm_num) (by norm_num) (by norm_num)
    rw [← smul_add] at hcomb
    exact hnotMem hcomb
  exact ⟨hdisj, hmemA, hmemB, hnotMem, hnonconv⟩

/-- Smooth LogSumExp surrogate barrier
`h_β(x) = (1 / β) * log (exp (β * h_A(x)) + exp (β * h_B(x)))`
for the disjunctive barrier `disjunctiveBarrier hA hB` (`sec:disjunctive-window`,
  `eq:lse-barrier`). -/
noncomputable def logSumExpBarrier {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) : ℝ :=
  (1 / β) * Real.log (Real.exp (β * hA x) + Real.exp (β * hB x))

/-- Definitional unfolding of `logSumExpBarrier`. -/
theorem logSumExpBarrier_def {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    logSumExpBarrier β hA hB x =
      (1 / β) * Real.log (Real.exp (β * hA x) + Real.exp (β * hB x)) := rfl

/-- Evaluation lemma for `logSumExpBarrier`. -/
@[simp, grind =]
theorem logSumExpBarrier_apply {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    logSumExpBarrier β hA hB x =
      (1 / β) * Real.log (Real.exp (β * hA x) + Real.exp (β * hB x)) := rfl

/-- Softmax weight `σ_A(x) = exp(β h_A(x)) / (exp(β h_A(x)) + exp(β h_B(x)))` for basin `A`
(`sec:disjunctive-window`, `main.tex:1203-1204`). -/
noncomputable def softmaxWeightA {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) : ℝ :=
  Real.exp (β * hA x) / (Real.exp (β * hA x) + Real.exp (β * hB x))

/-- Definitional unfolding of `softmaxWeightA`. -/
theorem softmaxWeightA_def {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    softmaxWeightA β hA hB x =
      Real.exp (β * hA x) / (Real.exp (β * hA x) + Real.exp (β * hB x)) := rfl

/-- Evaluation lemma for `softmaxWeightA`. -/
@[simp, grind =]
theorem softmaxWeightA_apply {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    softmaxWeightA β hA hB x =
      Real.exp (β * hA x) / (Real.exp (β * hA x) + Real.exp (β * hB x)) := rfl

/-- Softmax weight `σ_B(x) = exp(β h_B(x)) / (exp(β h_A(x)) + exp(β h_B(x)))` for basin `B`
(`sec:disjunctive-window`, `main.tex:1203-1204`). -/
noncomputable def softmaxWeightB {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) : ℝ :=
  Real.exp (β * hB x) / (Real.exp (β * hA x) + Real.exp (β * hB x))

/-- Definitional unfolding of `softmaxWeightB`. -/
theorem softmaxWeightB_def {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    softmaxWeightB β hA hB x =
      Real.exp (β * hB x) / (Real.exp (β * hA x) + Real.exp (β * hB x)) := rfl

/-- Evaluation lemma for `softmaxWeightB`. -/
@[simp, grind =]
theorem softmaxWeightB_apply {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    softmaxWeightB β hA hB x =
      Real.exp (β * hB x) / (Real.exp (β * hA x) + Real.exp (β * hB x)) := rfl

/-- Positivity of the basin-`A` softmax weight `softmaxWeightA`. -/
theorem softmaxWeightA_pos {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    0 < softmaxWeightA β hA hB x :=
  div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Positivity of the basin-`B` softmax weight `softmaxWeightB`. -/
theorem softmaxWeightB_pos {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    0 < softmaxWeightB β hA hB x :=
  div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Partition-of-unity identity `σ_A(x) + σ_B(x) = 1` for the two-basin softmax weights
(`sec:disjunctive-window`). -/
theorem softmaxWeightA_add_softmaxWeightB {X : Type*} (β : ℝ) (hA hB : X → ℝ) (x : X) :
    softmaxWeightA β hA hB x + softmaxWeightB β hA hB x = 1 := by
  rw [softmaxWeightA_apply, softmaxWeightB_apply, ← add_div]
  exact div_self (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

/-- Gradient (Fréchet derivative) of the LogSumExp surrogate barrier as a softmax-weighted blend:
`fderiv ℝ (logSumExpBarrier β hA hB) x = σ_A(x) • fderiv ℝ hA x + σ_B(x) • fderiv ℝ hB x`
(`sec:disjunctive-window`, `main.tex:1202-1204`). -/
theorem fderiv_logSumExpBarrier {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : ℝ} {hA hB : X → ℝ} {x : X} (hβ : β ≠ 0)
    (hhA : DifferentiableAt ℝ hA x) (hhB : DifferentiableAt ℝ hB x) :
    fderiv ℝ (logSumExpBarrier β hA hB) x =
      softmaxWeightA β hA hB x • fderiv ℝ hA x +
        softmaxWeightB β hA hB x • fderiv ℝ hB x := by
  have hexpA : HasFDerivAt (fun y ↦ Real.exp (β * hA y))
      (Real.exp (β * hA x) • (β • fderiv ℝ hA x)) x :=
    (hhA.hasFDerivAt.const_mul β).exp
  have hexpB : HasFDerivAt (fun y ↦ Real.exp (β * hB y))
      (Real.exp (β * hB x) • (β • fderiv ℝ hB x)) x :=
    (hhB.hasFDerivAt.const_mul β).exp
  have hsum_ne : Real.exp (β * hA x) + Real.exp (β * hB x) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hlog : HasFDerivAt (fun y ↦ Real.log (Real.exp (β * hA y) + Real.exp (β * hB y)))
      ((Real.exp (β * hA x) + Real.exp (β * hB x))⁻¹ •
        (Real.exp (β * hA x) • (β • fderiv ℝ hA x) +
          Real.exp (β * hB x) • (β • fderiv ℝ hB x))) x :=
    (hexpA.add hexpB).log hsum_ne
  have hlse : HasFDerivAt (logSumExpBarrier β hA hB)
      ((1 / β) • ((Real.exp (β * hA x) + Real.exp (β * hB x))⁻¹ •
        (Real.exp (β * hA x) • (β • fderiv ℝ hA x) +
          Real.exp (β * hB x) • (β • fderiv ℝ hB x)))) x :=
    hlog.const_mul (1 / β)
  rw [hlse.fderiv]
  simp only [smul_add, smul_smul]
  have hcA : (1 / β) * ((Real.exp (β * hA x) + Real.exp (β * hB x))⁻¹ *
      (Real.exp (β * hA x) * β)) = softmaxWeightA β hA hB x := by
    rw [softmaxWeightA_apply]
    field_simp [hβ, hsum_ne]
  have hcB : (1 / β) * ((Real.exp (β * hA x) + Real.exp (β * hB x))⁻¹ *
      (Real.exp (β * hB x) * β)) = softmaxWeightB β hA hB x := by
    rw [softmaxWeightB_apply]
    field_simp [hβ, hsum_ne]
  rw [← hcA, ← hcB]

/-- Strict lower bound: for `0 < β`, the LogSumExp surrogate strictly dominates the pointwise
maximum `disjunctiveBarrier hA hB x < logSumExpBarrier β hA hB x` (`sec:disjunctive-window`). -/
theorem disjunctiveBarrier_lt_logSumExpBarrier {X : Type*} {β : ℝ} (hβ : 0 < β)
    (hA hB : X → ℝ) (x : X) :
    disjunctiveBarrier hA hB x < logSumExpBarrier β hA hB x := by
  rw [disjunctiveBarrier_apply, logSumExpBarrier_apply]
  have hexp_lt : Real.exp (β * max (hA x) (hB x)) <
      Real.exp (β * hA x) + Real.exp (β * hB x) := by
    rcases le_total (hA x) (hB x) with hAB | hBA
    · rw [max_eq_right hAB]
      exact lt_add_of_pos_left _ (Real.exp_pos _)
    · rw [max_eq_left hBA]
      exact lt_add_of_pos_right _ (Real.exp_pos _)
  have hlog : β * max (hA x) (hB x) <
      Real.log (Real.exp (β * hA x) + Real.exp (β * hB x)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hmul := mul_lt_mul_of_pos_left hlog (one_div_pos.mpr hβ)
  have hcalc : (1 / β) * (β * max (hA x) (hB x)) = max (hA x) (hB x) := by
    field_simp [hβ.ne']
  exact hcalc.symm.trans_lt hmul

/-- Uniform upper bound: for `0 < β`, the LogSumExp surrogate exceeds the pointwise maximum by at
most `(log 2) / β` (`sec:disjunctive-window`, `main.tex:1199-1205`). -/
theorem logSumExpBarrier_le_disjunctiveBarrier_add {X : Type*} {β : ℝ} (hβ : 0 < β)
    (hA hB : X → ℝ) (x : X) :
    logSumExpBarrier β hA hB x ≤ disjunctiveBarrier hA hB x + Real.log 2 / β := by
  rw [disjunctiveBarrier_apply, logSumExpBarrier_apply]
  have hleA : Real.exp (β * hA x) ≤ Real.exp (β * max (hA x) (hB x)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.le)
  have hleB : Real.exp (β * hB x) ≤ Real.exp (β * max (hA x) (hB x)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ.le)
  have hsum_le : Real.exp (β * hA x) + Real.exp (β * hB x) ≤
      2 * Real.exp (β * max (hA x) (hB x)) := by
    linarith
  have hlog : Real.log (Real.exp (β * hA x) + Real.exp (β * hB x)) ≤
      Real.log 2 + β * max (hA x) (hB x) := by
    have hlog0 := Real.log_le_log (add_pos (Real.exp_pos _) (Real.exp_pos _)) hsum_le
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog0
  have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hβ).le
  have hcalc : (1 / β) * (Real.log 2 + β * max (hA x) (hB x)) =
      max (hA x) (hB x) + Real.log 2 / β := by
    field_simp [hβ.ne']
    ring
  exact hmul.trans_eq hcalc

/-- General `ContDiff ℝ n` smoothness of the LogSumExp surrogate for any smoothness exponent
`n : WithTop ℕ∞` (covering `C^∞` as well as analytic `⊤`, `sec:disjunctive-window`,
`main.tex:1204`). -/
theorem contDiff_logSumExpBarrier_of_contDiff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : WithTop ℕ∞} (β : ℝ) {hA hB : X → ℝ}
    (hhA : ContDiff ℝ n hA) (hhB : ContDiff ℝ n hB) :
    ContDiff ℝ n (logSumExpBarrier β hA hB) := by
  have hexpA : ContDiff ℝ n (fun x ↦ Real.exp (β * hA x)) :=
    (contDiff_const.mul hhA).exp
  have hexpB : ContDiff ℝ n (fun x ↦ Real.exp (β * hB x)) :=
    (contDiff_const.mul hhB).exp
  have hlog : ContDiff ℝ n (fun x ↦ Real.log (Real.exp (β * hA x) + Real.exp (β * hB x))) :=
    (hexpA.add hexpB).log fun x ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  exact contDiff_const.mul hlog

/-- Smoothness (`ContDiff ℝ ⊤`) of the LogSumExp surrogate `logSumExpBarrier β hA hB` whenever
`hA` and `hB` are `ContDiff ℝ ⊤` (`sec:disjunctive-window`, `main.tex:1204`). -/
theorem contDiff_logSumExpBarrier {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : ℝ) {hA hB : X → ℝ} (hhA : ContDiff ℝ ⊤ hA) (hhB : ContDiff ℝ ⊤ hB) :
    ContDiff ℝ ⊤ (logSumExpBarrier β hA hB) :=
  contDiff_logSumExpBarrier_of_contDiff β hhA hhB

end DisjunctiveWindow

/-! ### Latent Diffusion Decoder Pullback Barrier (`app:latent_diffusion`) -/

section LatentDiffusion

/-- Latent-space pullback barrier `h̄(z) = h(D(z))` induced by a decoder `D : Z → X` and an
ambient-space barrier `h : X → ℝ` (`app:latent_diffusion`, `eq:latent_barrier`). -/
def latentBarrier {Z X : Type*} (h : X → ℝ) (D : Z → X) (z : Z) : ℝ :=
  h (D z)

/-- Definitional unfolding of `latentBarrier`. -/
theorem latentBarrier_def {Z X : Type*} (h : X → ℝ) (D : Z → X) (z : Z) :
    latentBarrier h D z = h (D z) := rfl

/-- Evaluation lemma for `latentBarrier`. -/
@[simp, grind =]
theorem latentBarrier_apply {Z X : Type*} (h : X → ℝ) (D : Z → X) (z : Z) :
    latentBarrier h D z = h (D z) := rfl

/-- Chain-rule differential of the latent pullback barrier:
`fderiv ℝ (latentBarrier h D) z = (fderiv ℝ h (D z)).comp (fderiv ℝ D z)`
(`app:latent_diffusion`, `eq:latent_gradient`). -/
theorem fderiv_latentBarrier {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {h : X → ℝ} {D : Z → X} {z : Z}
    (hh : DifferentiableAt ℝ h (D z)) (hD : DifferentiableAt ℝ D z) :
    fderiv ℝ (latentBarrier h D) z = (fderiv ℝ h (D z)).comp (fderiv ℝ D z) :=
  fderiv_comp z hh hD

/-- Safety of the decoded sample `D z₀` at `t = 0` when the latent constricting barrier
satisfies `0 ≤ constrictingBarrier (latentBarrier h D) ε zT z₀ 0` and `ε zT 0 = 0`
(`app:latent_diffusion`; formalizes the pullback deduction cited with Theorem 4.2
`thm:discrete-invariance`). -/
theorem latent_constricting_safe_decoded {Z X : Type*} (h : X → ℝ) (D : Z → X)
    (ε : Z → ℝ → ℝ) (zT z₀ : Z)
    (hnonneg : 0 ≤ constrictingBarrier (latentBarrier h D) ε zT z₀ 0)
    (hε0 : ε zT 0 = 0) :
    D z₀ ∈ Dynamics.safeSet h := by
  rw [Dynamics.mem_safeSet_iff]
  rw [constrictingBarrier_apply, latentBarrier_apply, hε0, add_zero] at hnonneg
  exact hnonneg

/-- End-to-end decoded safety for latent diffusion sampling: any latent trajectory `z : ℝ → Z`
satisfying the constricting CBF conditions for `latentBarrier h D` decodes at `t = 0` to a safe
ambient sample `D (z 0) ∈ Dynamics.safeSet h` (`app:latent_diffusion`, continuous-time
counterpart to Theorem 4.2 `thm:discrete-invariance`). -/
theorem mem_safeSet_decoded_of_latent_constricting_cbf
    {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {fθ : Z → ℝ → Z} {g : ℝ → ℝ} {h : X → ℝ} {D : Z → X}
    {ε : Z → ℝ → ℝ} {ε' : ℝ → ℝ} {γ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hγ : Dynamics.IsExtendedClassK γ) {zT : Z}
    (hcb : IsConstrictingBarrier T (latentBarrier h D) ε zT ε')
    {z ξ : ℝ → Z} {u : Z → Z → ℝ → Z}
    (hzT : z T = zT)
    (hzCont : ContinuousOn z (Icc 0 T))
    (hhCont : ContinuousOn (latentBarrier h D) (z '' Icc 0 T))
    (hzDeriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt z (fθ (z t) t + u (z t) (ξ t) t + g t • ξ t) t)
    (hhDiff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (latentBarrier h D) (z t))
    (hcbf : ∀ t ∈ Ioo 0 T,
      ConstrictingCbfCondition fθ g (latentBarrier h D) ε ε' γ zT (z t) (ξ t) t
        (u (z t) (ξ t) t)) :
    D (z 0) ∈ Dynamics.safeSet h := by
  have hz0 := mem_safeSet_at_zero_of_constricting_cbf hT hγ hcb hzT hzCont hhCont hzDeriv
    hhDiff hcbf
  rwa [Dynamics.mem_safeSet_iff, latentBarrier_apply] at hz0

end LatentDiffusion

/-! ### Non-Vacuous Intended-Domain Safe-Sampling Witness -/

section PlanarWitness

/-- First standard basis vector `e₀ = (1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnitBasis0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `planarUnitBasis0`. -/
theorem planarUnitBasis0_def :
    planarUnitBasis0 = WithLp.toLp 2 ![1, 0] := rfl

/-- Planar unit-disk barrier `h(x) = 1 - ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarDiskBarrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ‖x‖ ^ 2

/-- Definitional unfolding of `planarDiskBarrier`. -/
theorem planarDiskBarrier_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiskBarrier x = 1 - ‖x‖ ^ 2 := rfl

/-- Evaluation lemma for `planarDiskBarrier`. -/
@[simp, grind =]
theorem planarDiskBarrier_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiskBarrier x = 1 - ‖x‖ ^ 2 := rfl

/-- Unsafe initial prior sample `x_T = (2, 0)` at horizon `T = 1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarInitialSample : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • planarUnitBasis0

/-- Definitional unfolding of `planarInitialSample`. -/
theorem planarInitialSample_def :
    planarInitialSample = (2 : ℝ) • planarUnitBasis0 := rfl

/-- Linear constriction schedule `linearConstriction 1 0 planarDiskBarrier` on `[0, 1]`. -/
noncomputable def planarLinearConstriction : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
  linearConstriction 1 0 planarDiskBarrier

/-- Definitional unfolding of `planarLinearConstriction`. -/
theorem planarLinearConstriction_def :
    planarLinearConstriction = linearConstriction 1 0 planarDiskBarrier := rfl

/-- Time derivative of `planarLinearConstriction planarInitialSample` on `[0, 1]`. -/
noncomputable def planarConstrictionDeriv (_ : ℝ) : ℝ :=
  (initialViolation planarDiskBarrier planarInitialSample + 0) / 1

/-- Definitional unfolding of `planarConstrictionDeriv`. -/
theorem planarConstrictionDeriv_def (t : ℝ) :
    planarConstrictionDeriv t =
      (initialViolation planarDiskBarrier planarInitialSample + 0) / 1 := rfl

/-- Evaluation lemma for `planarConstrictionDeriv`. -/
@[simp, grind =]
theorem planarConstrictionDeriv_apply (t : ℝ) :
    planarConstrictionDeriv t =
      (initialViolation planarDiskBarrier planarInitialSample + 0) / 1 := rfl

/-- Linear class-`𝒦` comparison function `γ(r) = 3 r` for the planar safe-sampling witness. -/
def planarClassK (r : ℝ) : ℝ :=
  3 * r

/-- Definitional unfolding of `planarClassK`. -/
theorem planarClassK_def (r : ℝ) :
    planarClassK r = 3 * r := rfl

/-- Evaluation lemma for `planarClassK`. -/
@[simp, grind =]
theorem planarClassK_apply (r : ℝ) :
    planarClassK r = 3 * r := rfl

/-- Unconstrained reverse-time drift `f_θ(x, t) = (2, 0)` for the planar witness. -/
noncomputable def planarDrift (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • planarUnitBasis0

/-- Definitional unfolding of `planarDrift`. -/
theorem planarDrift_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarDrift x t = (2 : ℝ) • planarUnitBasis0 := rfl

/-- Evaluation lemma for `planarDrift`. -/
@[simp, grind =]
theorem planarDrift_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarDrift x t = (2 : ℝ) • planarUnitBasis0 := rfl

/-- Constant unit noise schedule `g(t) = 1` for the planar witness. -/
def planarNoiseSchedule (_ : ℝ) : ℝ :=
  1

/-- Definitional unfolding of `planarNoiseSchedule`. -/
theorem planarNoiseSchedule_def (t : ℝ) :
    planarNoiseSchedule t = 1 := rfl

/-- Evaluation lemma for `planarNoiseSchedule`. -/
@[simp, grind =]
theorem planarNoiseSchedule_apply (t : ℝ) :
    planarNoiseSchedule t = 1 := rfl

/-- Realized noise path `ξ(t) = (1, 0)` for the planar witness. -/
noncomputable def planarNoisePath (_ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarUnitBasis0

/-- Definitional unfolding of `planarNoisePath`. -/
theorem planarNoisePath_def (t : ℝ) :
    planarNoisePath t = planarUnitBasis0 := rfl

/-- Evaluation lemma for `planarNoisePath`. -/
@[simp, grind =]
theorem planarNoisePath_apply (t : ℝ) :
    planarNoisePath t = planarUnitBasis0 := rfl

/-- Guided feedback control `u(x, ξ, t) = (-1, 0)` for the planar witness. -/
noncomputable def planarGuidedControl (_ _ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (-1 : ℝ) • planarUnitBasis0

/-- Definitional unfolding of `planarGuidedControl`. -/
theorem planarGuidedControl_def (x ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarGuidedControl x ξ t = (-1 : ℝ) • planarUnitBasis0 := rfl

/-- Evaluation lemma for `planarGuidedControl`. -/
@[simp, grind =]
theorem planarGuidedControl_apply (x ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarGuidedControl x ξ t = (-1 : ℝ) • planarUnitBasis0 := rfl

/-- Guided reverse-time sampling trajectory `x(t) = (2 t, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarGuidedTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * t) • planarUnitBasis0

/-- Definitional unfolding of `planarGuidedTrajectory`. -/
theorem planarGuidedTrajectory_def (t : ℝ) :
    planarGuidedTrajectory t = (2 * t) • planarUnitBasis0 := rfl

/-- Evaluation lemma for `planarGuidedTrajectory`. -/
@[simp, grind =]
theorem planarGuidedTrajectory_apply (t : ℝ) :
    planarGuidedTrajectory t = (2 * t) • planarUnitBasis0 := rfl

private lemma norm_sq_planarUnitBasis0 : ‖planarUnitBasis0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, planarUnitBasis0_def]
  norm_num

private lemma planarUnitBasis0_ne_zero : planarUnitBasis0 ≠ 0 := by
  intro h0
  have hnorm := norm_sq_planarUnitBasis0
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

private lemma planarDiskBarrier_initialSample :
    planarDiskBarrier planarInitialSample = -3 := by
  rw [planarDiskBarrier_apply, planarInitialSample_def, norm_smul, Real.norm_eq_abs, mul_pow,
    norm_sq_planarUnitBasis0]
  norm_num

private lemma differentiableAt_planarDiskBarrier (y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ planarDiskBarrier y :=
  (differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.norm_sq ℝ)

private lemma fderiv_planarDiskBarrier_apply (y v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ planarDiskBarrier y v = -2 * inner ℝ y v := by
  have hsub : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - ‖z‖ ^ 2) y =
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) y -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) y :=
    fderiv_sub (differentiableAt_const (1 : ℝ)) (differentiableAt_id.norm_sq ℝ)
  change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) - ‖z‖ ^ 2) y v = _
  rw [hsub, fderiv_const_apply, fderiv_norm_sq_apply, zero_sub, neg_apply, smul_apply,
    innerSL_apply_apply, nsmul_eq_mul]
  ring

private lemma planarGuidedVelocity_eq (t : ℝ) :
    planarDrift (planarGuidedTrajectory t) t +
        planarGuidedControl (planarGuidedTrajectory t) (planarNoisePath t) t +
        planarNoiseSchedule t • planarNoisePath t =
      (2 : ℝ) • planarUnitBasis0 := by
  ext i
  simp only [planarDrift_apply, planarGuidedControl_apply, planarNoiseSchedule_apply,
    planarNoisePath_apply, planarUnitBasis0_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> norm_num

/-- Initial constraint violation (`h(x_T) = -3`, `x_T ∉ safeSet h`) and non-degeneracy of the
drift, noise schedule, and noise path in the 2D safe-sampling witness. -/
theorem planarWitness_initial_and_nontrivial :
    planarDiskBarrier planarInitialSample = -3 ∧
      planarInitialSample ∉ Dynamics.safeSet planarDiskBarrier ∧
      planarDrift planarInitialSample 1 ≠ 0 ∧
      planarNoiseSchedule 1 ≠ 0 ∧
      planarNoisePath 1 ≠ 0 := by
  refine ⟨planarDiskBarrier_initialSample, ?_, ?_, one_ne_zero, planarUnitBasis0_ne_zero⟩
  · rw [Dynamics.mem_safeSet_iff, planarDiskBarrier_initialSample]
    norm_num
  · rw [planarDrift_apply]
    exact smul_ne_zero (by norm_num) planarUnitBasis0_ne_zero

/-- Constricting barrier validity, horizon boundary value `x(1) = x_T`, guided ODE derivative, and
`ConstrictingCbfCondition` satisfaction along `planarGuidedTrajectory` on `(0, 1)`. -/
theorem planarWitness_dynamics_and_cbf :
    IsConstrictingBarrier 1 planarDiskBarrier planarLinearConstriction
        planarInitialSample planarConstrictionDeriv ∧
      planarGuidedTrajectory 1 = planarInitialSample ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt planarGuidedTrajectory
          (planarDrift (planarGuidedTrajectory t) t +
            planarGuidedControl (planarGuidedTrajectory t) (planarNoisePath t) t +
            planarNoiseSchedule t • planarNoisePath t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ConstrictingCbfCondition planarDrift planarNoiseSchedule planarDiskBarrier
          planarLinearConstriction planarConstrictionDeriv planarClassK planarInitialSample
          (planarGuidedTrajectory t) (planarNoisePath t) t
          (planarGuidedControl (planarGuidedTrajectory t) (planarNoisePath t) t)) := by
  have hcb : IsConstrictingBarrier 1 planarDiskBarrier planarLinearConstriction
      planarInitialSample planarConstrictionDeriv := by
    rw [planarLinearConstriction_def]
    exact isConstrictingBarrier_linearConstriction zero_lt_one le_rfl
      planarDiskBarrier planarInitialSample
  have hx1 : planarGuidedTrajectory 1 = planarInitialSample := by
    rw [planarGuidedTrajectory_apply, planarInitialSample_def, mul_one]
  have hxDeriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt planarGuidedTrajectory
        (planarDrift (planarGuidedTrajectory t) t +
          planarGuidedControl (planarGuidedTrajectory t) (planarNoisePath t) t +
          planarNoiseSchedule t • planarNoisePath t) t := by
    intro t _
    have hs : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
      HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id t)
    refine (HasDerivAt.smul_const hs planarUnitBasis0).congr_deriv ?_
    rw [planarGuidedVelocity_eq, mul_one]
  have hcbf : ∀ t ∈ Ioo (0 : ℝ) 1,
      ConstrictingCbfCondition planarDrift planarNoiseSchedule planarDiskBarrier
        planarLinearConstriction planarConstrictionDeriv planarClassK planarInitialSample
        (planarGuidedTrajectory t) (planarNoisePath t) t
        (planarGuidedControl (planarGuidedTrajectory t) (planarNoisePath t) t) := by
    intro t ht
    rw [constrictingCbfCondition_iff, constrictingBarrier_apply, planarGuidedVelocity_eq,
      fderiv_planarDiskBarrier_apply, planarLinearConstriction_def, linearConstriction_apply,
      planarConstrictionDeriv_apply, initialViolation_def, planarDiskBarrier_initialSample,
      planarClassK_apply, planarGuidedTrajectory_apply, planarDiskBarrier_apply]
    have hviol : max (0 : ℝ) (-(-3)) = 3 := by norm_num
    have hinner : inner ℝ ((2 * t) • planarUnitBasis0) ((2 : ℝ) • planarUnitBasis0) = 4 * t := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, norm_sq_planarUnitBasis0]
      ring
    have hnormx : ‖(2 * t) • planarUnitBasis0‖ ^ 2 = 4 * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_planarUnitBasis0]
      ring
    rw [hviol, hinner, hnormx]
    nlinarith [ht.1, ht.2]
  exact ⟨hcb, hx1, hxDeriv, hcbf⟩

/-- **Non-vacuous intended-domain producer witness for pathwise reverse invariance
(`eqn:constricting-cbf-condition`)**: starting outside the target unit disk at `t = 1`
(`planarInitialSample ∉ Dynamics.safeSet planarDiskBarrier`), the guided 2D trajectory
`planarGuidedTrajectory` stays inside `constrictingTube` over `[0, 1]` and lands inside
`Dynamics.safeSet planarDiskBarrier` at `t = 0`. -/
theorem exists_constricting_cbf_safe_sampling_witness :
    planarInitialSample ∉ Dynamics.safeSet planarDiskBarrier ∧
      IsConstrictingBarrier 1 planarDiskBarrier planarLinearConstriction
        planarInitialSample planarConstrictionDeriv ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        planarGuidedTrajectory t ∈
          constrictingTube planarDiskBarrier planarLinearConstriction planarInitialSample t) ∧
      planarGuidedTrajectory 0 ∈ Dynamics.safeSet planarDiskBarrier := by
  obtain ⟨_, hxT_not_mem, _, _, _⟩ := planarWitness_initial_and_nontrivial
  obtain ⟨hcb, hx1, hxDeriv, hcbf⟩ := planarWitness_dynamics_and_cbf
  have hxCont : ContinuousOn planarGuidedTrajectory (Icc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  have hhCont : ContinuousOn planarDiskBarrier (planarGuidedTrajectory '' Icc (0 : ℝ) 1) :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn
  have hγ : Dynamics.IsExtendedClassK planarClassK :=
    Dynamics.IsExtendedClassK.linear (by norm_num : (0 : ℝ) < 3)
  have htube := reverse_invariance_constricting_tube zero_le_one hγ hcb hx1 hxCont hhCont
    hxDeriv (fun t _ ↦ differentiableAt_planarDiskBarrier (planarGuidedTrajectory t)) hcbf
  have hx0 := mem_safeSet_at_zero_of_constricting_cbf zero_le_one hγ hcb hx1 hxCont hhCont
    hxDeriv (fun t _ ↦ differentiableAt_planarDiskBarrier (planarGuidedTrajectory t)) hcbf
  exact ⟨hxT_not_mem, hcb, htube, hx0⟩

end PlanarWitness

end Papers.arxiv_2602_21429

end
