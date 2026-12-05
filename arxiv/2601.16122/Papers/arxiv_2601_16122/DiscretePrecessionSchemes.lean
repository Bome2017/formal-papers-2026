module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.IntegrationSchemes
public import Papers.arxiv_2601_16122.PrecessionalSwitching

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Discrete Precession Schemes and Stepsize Stability

This module formalizes the exact $n$-step discrete evolutions in the undamped stepsize-stability
study ($\alpha = 0$) of Section 5 of `arXiv:2601.16122v1` for the exponential update integrator
and classical backward Euler, proved in Lean 4 under standard axioms:

1. the exponential integrator `undampedExpIter`, which coincides identically with the exact
   continuous ODE trajectory `dampedPrecessionSol` at every step and step size $\Delta t$,
   preserves unit norm, and returns to $\bm{a}_1 = [1, 0, 0]^T$ after $k$ steps of
   $\Delta t_k = t_{\max} / k$ for every $k \ge 1$ with zero position error relative to the
   $k = 1000$ reference solution; and
2. classical backward Euler `undampedBEIter`, whose exact polar representation exhibits strict norm
   shrinkage $(1 + \theta^2)^{-n/2}$ (reproducing $\|\bm{m}_3\| \approx 0.08$ at $k = 3$ and
   $\|\bm{m}_{100}\| \approx 0.82$ at $k = 100$), strict phase lag $k \arctan(2\pi / k) < 2\pi$
   preventing full-period closure for every $k \ge 1$, and convergence back to $\bm{a}_1$ as
   $k \to \infty$.

## Main declarations

* `Papers.arxiv_2601_16122.discreteLLGMatrix_zero_damping_anisoAxis_two`: axial specialization of
  the undamped discrete LLG generator under uniform field $H_3 \bm{a}_3$.
* `Papers.arxiv_2601_16122.undampedExpIter`,
  `Papers.arxiv_2601_16122.expResidual_undampedExpIter_eq_zero_iff`,
  `Papers.arxiv_2601_16122.expResidual_undampedExpIter`,
  `Papers.arxiv_2601_16122.undampedExpIter_eq`,
  `Papers.arxiv_2601_16122.undampedExpIter_eq_dampedPrecessionSol`,
  `Papers.arxiv_2601_16122.norm_undampedExpIter`,
  `Papers.arxiv_2601_16122.undampedExpIter_period_return`,
  `Papers.arxiv_2601_16122.undampedExpIter_eq_reference_1000`,
  `Papers.arxiv_2601_16122.norm_undampedExpIter_sub_reference_1000`.
* `Papers.arxiv_2601_16122.undampedBEStep`, `Papers.arxiv_2601_16122.undampedBEIter`,
  `Papers.arxiv_2601_16122.backwardEulerResidual_undampedBEStep_eq_zero_iff`,
  `Papers.arxiv_2601_16122.backwardEulerResidual_undampedBEIter_eq_zero_iff`,
  `Papers.arxiv_2601_16122.backwardEulerResidual_undampedBEIter`,
  `Papers.arxiv_2601_16122.existsUnique_backwardEulerResidual_undampedBEIter`,
  `Papers.arxiv_2601_16122.undampedBEIter_eq`,
  `Papers.arxiv_2601_16122.norm_undampedBEIter`,
  `Papers.arxiv_2601_16122.norm_undampedBEIter_pos`,
  `Papers.arxiv_2601_16122.strictAnti_norm_undampedBEIter`,
  `Papers.arxiv_2601_16122.norm_undampedBEIter_lt_one`,
  `Papers.arxiv_2601_16122.norm_undampedBEIter_three_bounds`,
  `Papers.arxiv_2601_16122.norm_undampedBEIter_hundred_bounds`,
  `Papers.arxiv_2601_16122.backwardEuler_accumulated_angle_bounds`,
  `Papers.arxiv_2601_16122.undampedBEIter_period_ne_anisoAxis_zero`,
  `Papers.arxiv_2601_16122.tendsto_undampedBEIter_period_atTop`.

## Source correspondence

* `sec_examples.tex` (lines 170–219, 333–406, 514–532):
  - Exponential update stepsize stability and $k = 1000$ reference comparison
    , .
  - Classical backward Euler norm loss ($k = 100 \mapsto 0.82$, $k = 3 \mapsto 0.08$), phase lag,
    and small-step convergence ,
    .
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

private lemma anisoAxis_zero_eq : anisoAxis 0 = vec3 1 0 0 :=
  ext_fin_three (by simp) (by simp) (by simp)

private lemma anisoAxis_two_eq : anisoAxis 2 = vec3 0 0 1 :=
  ext_fin_three (by simp) (by simp) (by simp)

private lemma norm_anisoAxis_zero : ‖anisoAxis 0‖ = 1 := by
  rw [anisoAxis_zero_eq, norm_vec3]; norm_num

/-- Undamped ($\alpha = 0$) discrete canonical LLG matrix under uniform $x_3$-aligned field
$H_3 \bm{a}_3$:
$\bm{W}^{\Delta t}(\bm{m}, H_3 \bm{a}_3) = \bm{\Omega}_{[0, 0, \gamma H_3 \Delta t]}$. -/
theorem discreteLLGMatrix_zero_damping_anisoAxis_two (γ H₃ Δt : ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) :
    discreteLLGMatrix γ 0 Δt (H₃ • anisoAxis 2) m = axialMatrix (vec3 0 0 (γ * H₃ * Δt)) := by
  rw [discreteLLGMatrix_zero_damping, ← axialMatrix_smul, anisoAxis_two_eq, smul_vec3, smul_vec3]
  congr 1
  exact vec3_eq_iff.mpr ⟨by ring, by ring, by ring⟩

/-! ### Undamped Stepsize Stability: Exponential Update Trajectory -/

/-- Exact $n$-step discrete trajectory of the exponential update algorithm starting from
$\bm{m}_0 = \bm{a}_1 = [1, 0, 0]^T$ under undamped ($\alpha = 0$) uniform field
$\bm{H} = H_3 \bm{a}_3$ with time increment $\Delta t$. -/
def undampedExpIter (γ H₃ Δt : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => anisoAxis 0
  | n + 1 =>
    (NormedSpace.exp
      (discreteLLGMatrix γ 0 Δt (H₃ • anisoAxis 2) (undampedExpIter γ H₃ Δt n))).toEuclideanLin
      (undampedExpIter γ H₃ Δt n)

/-- Definitional unfolding of `undampedExpIter` by step cases. -/
theorem undampedExpIter_def (γ H₃ Δt : ℝ) (n : ℕ) : undampedExpIter γ H₃ Δt n =
    match n with
    | 0 => anisoAxis 0
    | k + 1 => (NormedSpace.exp (discreteLLGMatrix γ 0 Δt (H₃ • anisoAxis 2)
        (undampedExpIter γ H₃ Δt k))).toEuclideanLin (undampedExpIter γ H₃ Δt k) := by
  cases n <;> rfl

/-- Initial state `undampedExpIter γ H₃ Δt 0 = anisoAxis 0`. -/
@[simp, grind =] theorem undampedExpIter_zero (γ H₃ Δt : ℝ) :
    undampedExpIter γ H₃ Δt 0 = anisoAxis 0 := by rfl

/-- One-step recurrence of `undampedExpIter`. -/
@[simp, grind =] theorem undampedExpIter_succ (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedExpIter γ H₃ Δt (n + 1) = (NormedSpace.exp (discreteLLGMatrix γ 0 Δt
      (H₃ • anisoAxis 2) (undampedExpIter γ H₃ Δt n))).toEuclideanLin
        (undampedExpIter γ H₃ Δt n) := by rfl

/-- At every step $n$, `undampedExpIter γ H₃ Δt (n + 1)` is the unique solution $\bm{m}_{n+1}$ of
the implicit exponential residual equation `expResidual γ 0 Δt (H₃ • anisoAxis 2) mNext m_n = 0`. -/
theorem expResidual_undampedExpIter_eq_zero_iff (γ H₃ Δt : ℝ) (n : ℕ)
    (mNext : EuclideanSpace ℝ (Fin 3)) :
    expResidual γ 0 Δt (H₃ • anisoAxis 2) mNext (undampedExpIter γ H₃ Δt n) = 0 ↔
      mNext = undampedExpIter γ H₃ Δt (n + 1) := by
  rw [expResidual_eq_zero_iff, undampedExpIter_succ,
    discreteLLGMatrix_zero_damping_anisoAxis_two, discreteLLGMatrix_zero_damping_anisoAxis_two]

/-- `undampedExpIter` satisfies the implicit exponential residual `expResidual = 0` at every step
$n \in \mathbb{N}$. -/
theorem expResidual_undampedExpIter (γ H₃ Δt : ℝ) (n : ℕ) :
    expResidual γ 0 Δt (H₃ • anisoAxis 2) (undampedExpIter γ H₃ Δt (n + 1))
      (undampedExpIter γ H₃ Δt n) = 0 :=
  (expResidual_undampedExpIter_eq_zero_iff γ H₃ Δt n _).mpr rfl

/-- Closed-form formula for the $n$-step exponential integrator trajectory:
$\bm{m}_n^{\mathrm{exp}} = [\cos(n \gamma H_3 \Delta t), \sin(n \gamma H_3 \Delta t), 0]^T$. -/
theorem undampedExpIter_eq (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedExpIter γ H₃ Δt n =
      vec3 (Real.cos ((n : ℝ) * (γ * H₃ * Δt))) (Real.sin ((n : ℝ) * (γ * H₃ * Δt))) 0 := by
  set θ := γ * H₃ * Δt
  induction n with
  | zero => rw [undampedExpIter_zero, anisoAxis_zero_eq]; simp
  | succ n ih =>
    rw [undampedExpIter_succ, discreteLLGMatrix_zero_damping_anisoAxis_two,
      exp_axialMatrix_vec3_zero_zero, ih]
    have hadd : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by
      rw [Nat.cast_add, Nat.cast_one, add_one_mul]
    rw [hadd, Real.cos_add, Real.sin_add]
    refine ext_fin_three ?_ ?_ ?_ <;>
      (simp only [toEuclideanLin_apply_coord, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        vec3_zero_apply, vec3_one_apply, vec3_two_apply]; ring)

/-- Exactness of the exponential update for undamped precession: for every step size $\Delta t$ and
every step $n \in \mathbb{N}$, `undampedExpIter γ H₃ Δt n` coincides identically with the exact
continuous ODE solution `dampedPrecessionSol γ 0 H₃ (n * Δt)`. -/
theorem undampedExpIter_eq_dampedPrecessionSol (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedExpIter γ H₃ Δt n = dampedPrecessionSol γ 0 H₃ ((n : ℝ) * Δt) := by
  rw [undampedExpIter_eq, dampedPrecessionSol_zero_damping,
    show (n : ℝ) * (γ * H₃ * Δt) = γ * H₃ * ((n : ℝ) * Δt) by ring]

/-- Unconditional unit-length conservation of `undampedExpIter` for all parameters and steps. -/
theorem norm_undampedExpIter (γ H₃ Δt : ℝ) (n : ℕ) : ‖undampedExpIter γ H₃ Δt n‖ = 1 := by
  rw [undampedExpIter_eq]; exact norm_planar_unit _

/-- Exact full-period return of the exponential update algorithm: for every positive step count
$k \ge 1$ ($\gamma \ne 0$, $H_3 \ne 0$), taking $k$ steps of $\Delta t_k = t_{\max} / k$ returns
the magnetization vector identically to its initial configuration $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem undampedExpIter_period_return {γ H₃ : ℝ} (hγ : γ ≠ 0) (hH : H₃ ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    undampedExpIter γ H₃ (precessionPeriod γ H₃ / k) k = anisoAxis 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [undampedExpIter_eq, period_step_angle (mul_ne_zero hγ hH) k, mul_div_cancel₀ _ hk_ne,
    Real.cos_two_pi, Real.sin_two_pi, anisoAxis_zero_eq]

/-- Exact agreement between any $k$-step exponential discretization ($k \ge 1$) and the $k = 1000$
fine-grid exponential reference solution $\bm{m}^\ast$ at $t_{\max}$. -/
theorem undampedExpIter_eq_reference_1000 {γ H₃ : ℝ} (hγ : γ ≠ 0) (hH : H₃ ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    undampedExpIter γ H₃ (precessionPeriod γ H₃ / k) k =
      undampedExpIter γ H₃ (precessionPeriod γ H₃ / 1000) 1000 := by
  have hcast : ((1000 : ℕ) : ℝ) = 1000 := by norm_num
  rw [undampedExpIter_period_return hγ hH hk, ← hcast,
    undampedExpIter_period_return hγ hH (by norm_num : 1 ≤ 1000)]

/-- Zero Euclidean position deviation from the $k = 1000$ reference solution $\bm{m}^\ast$ for
every positive step count $k \ge 1$. -/
theorem norm_undampedExpIter_sub_reference_1000 {γ H₃ : ℝ} (hγ : γ ≠ 0) (hH : H₃ ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ‖undampedExpIter γ H₃ (precessionPeriod γ H₃ / k) k -
      undampedExpIter γ H₃ (precessionPeriod γ H₃ / 1000) 1000‖ = 0 := by
  rw [undampedExpIter_eq_reference_1000 hγ hH hk, sub_self, norm_zero]

/-! ### Undamped Stepsize Stability: Classical Backward Euler Trajectory -/

/-- Single-step linear resolvent operator $(1 - \bm{\Omega}_{[0, 0, \theta]})^{-1}$ of classical
backward Euler under dimensionless step angle $\theta = \gamma H_3 \Delta t$. -/
def undampedBEStep (θ : ℝ) (m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - axialMatrix (vec3 0 0 θ))⁻¹.toEuclideanLin m

/-- Definitional unfolding of `undampedBEStep`. -/
theorem undampedBEStep_def (θ : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    undampedBEStep θ m = (1 - axialMatrix (vec3 0 0 θ))⁻¹.toEuclideanLin m := by rfl

/-- Coordinate evaluation of `undampedBEStep`. -/
@[simp, grind =] theorem undampedBEStep_apply (θ : ℝ) (m : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    undampedBEStep θ m i = ((1 - axialMatrix (vec3 0 0 θ))⁻¹.toEuclideanLin m) i := by rfl

/-- Scalar-multiplication linearity of `undampedBEStep`. -/
theorem undampedBEStep_smul (θ c : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    undampedBEStep θ (c • m) = c • undampedBEStep θ m := by
  rw [undampedBEStep_def, undampedBEStep_def, map_smul]

/-- Exact polar action of `undampedBEStep θ` on any unit equatorial vector
$[\cos \varphi, \sin \varphi, 0]^T$: it shrinks the norm by $(1 + \theta^2)^{-1/2}$ and rotates the
angle by $\arctan \theta$. -/
theorem undampedBEStep_planar (θ φ : ℝ) :
    undampedBEStep θ (vec3 (Real.cos φ) (Real.sin φ) 0) =
      (Real.sqrt (1 + θ ^ 2))⁻¹ •
        vec3 (Real.cos (φ + Real.arctan θ)) (Real.sin (φ + Real.arctan θ)) 0 := by
  let w := vec3 0 0 θ
  let v := vec3 (Real.cos φ) (Real.sin φ) 0
  have hw_sq : ‖w‖ ^ 2 = θ ^ 2 := by rw [norm_vec3_sq]; ring
  have hinner : ⟪w, v⟫_ℝ = 0 := by simp [w, v]
  have hcross : crossVec w v = vec3 (-θ * Real.sin φ) (θ * Real.cos φ) 0 :=
    ext_fin_three (by simp [w, v]) (by simp [w, v]) (by simp [w, v])
  rw [undampedBEStep_def, inv_one_sub_axialMatrix, hw_sq, map_smul, map_add, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply, toEuclideanLin_one_apply,
    toEuclideanLin_axialMatrix, toEuclideanLin_outerMatrix, hinner, zero_smul, add_zero, hcross,
    vec3_add, add_zero]
  have hpos : 0 < 1 + θ ^ 2 := one_add_sq_pos θ
  have hsqrt_ne : Real.sqrt (1 + θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_sqrt : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt hpos.le
  rw [Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan, smul_vec3, smul_vec3,
    mul_zero, vec3_eq_iff]
  refine ⟨?_, ?_, by ring⟩ <;> (field_simp [hpos.ne', hsqrt_ne]; rw [hsq_sqrt]; ring)

/-- Exact $n$-step discrete trajectory of classical backward Euler starting from
$\bm{m}_0 = \bm{a}_1 = [1, 0, 0]^T$ under undamped ($\alpha = 0$) uniform field
$\bm{H} = H_3 \bm{a}_3$ with time increment $\Delta t$. -/
def undampedBEIter (γ H₃ Δt : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => anisoAxis 0
  | n + 1 => undampedBEStep (γ * H₃ * Δt) (undampedBEIter γ H₃ Δt n)

/-- Definitional unfolding of `undampedBEIter` by step cases. -/
theorem undampedBEIter_def (γ H₃ Δt : ℝ) (n : ℕ) : undampedBEIter γ H₃ Δt n =
    match n with
    | 0 => anisoAxis 0
    | k + 1 => undampedBEStep (γ * H₃ * Δt) (undampedBEIter γ H₃ Δt k) := by cases n <;> rfl

/-- Initial state `undampedBEIter γ H₃ Δt 0 = anisoAxis 0`. -/
@[simp, grind =] theorem undampedBEIter_zero (γ H₃ Δt : ℝ) :
    undampedBEIter γ H₃ Δt 0 = anisoAxis 0 := by rfl

/-- One-step recurrence of `undampedBEIter`. -/
@[simp, grind =] theorem undampedBEIter_succ (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedBEIter γ H₃ Δt (n + 1) =
      undampedBEStep (γ * H₃ * Δt) (undampedBEIter γ H₃ Δt n) := by rfl

/-- Single-step characterization of the undamped backward Euler residual equation:
$\bm{R}_{\mathrm{BE}}(\bm{m}_{n+1}, \bm{m}_n) = \bm{0} \iff \bm{m}_{n+1} =
\mathrm{undampedBEStep}(\gamma H_3 \Delta t, \bm{m}_n)$. -/
theorem backwardEulerResidual_undampedBEStep_eq_zero_iff (γ H₃ Δt : ℝ)
    (mNext mCurr : EuclideanSpace ℝ (Fin 3)) :
    backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2) mNext mCurr = 0 ↔
      mNext = undampedBEStep (γ * H₃ * Δt) mCurr := by
  rw [backwardEulerResidual_eq_zero_iff, discreteLLGMatrix_zero_damping_anisoAxis_two,
    one_sub_skew_toEuclideanLin_eq_iff (transpose_axialMatrix _), undampedBEStep_def]

/-- At every step $n$, `undampedBEIter γ H₃ Δt (n + 1)` is the unique vector solving
`backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2) mNext (undampedBEIter γ H₃ Δt n) = 0`. -/
theorem backwardEulerResidual_undampedBEIter_eq_zero_iff (γ H₃ Δt : ℝ) (n : ℕ)
    (mNext : EuclideanSpace ℝ (Fin 3)) :
    backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2) mNext (undampedBEIter γ H₃ Δt n) = 0 ↔
      mNext = undampedBEIter γ H₃ Δt (n + 1) := by
  rw [backwardEulerResidual_undampedBEStep_eq_zero_iff, undampedBEIter_succ]

/-- `undampedBEIter` satisfies `backwardEulerResidual = 0` at every step $n \in \mathbb{N}$. -/
theorem backwardEulerResidual_undampedBEIter (γ H₃ Δt : ℝ) (n : ℕ) :
    backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2) (undampedBEIter γ H₃ Δt (n + 1))
      (undampedBEIter γ H₃ Δt n) = 0 :=
  (backwardEulerResidual_undampedBEIter_eq_zero_iff γ H₃ Δt n _).mpr rfl

/-- Existence and uniqueness of the backward Euler iterate at step $n + 1$. -/
theorem existsUnique_backwardEulerResidual_undampedBEIter (γ H₃ Δt : ℝ) (n : ℕ) :
    ∃! mNext : EuclideanSpace ℝ (Fin 3),
      backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2) mNext (undampedBEIter γ H₃ Δt n) = 0 :=
  ⟨undampedBEIter γ H₃ Δt (n + 1), backwardEulerResidual_undampedBEIter γ H₃ Δt n,
    fun _ hy ↦ (backwardEulerResidual_undampedBEIter_eq_zero_iff γ H₃ Δt n _).mp hy⟩

/-- Exact closed-form polar representation of classical backward Euler after $n$ steps:
$\bm{m}_n^{\mathrm{BE}} = (\sqrt{1 + \theta^2})^{-n} [\cos(n \arctan \theta),
\sin(n \arctan \theta), 0]^T$ for $\theta = \gamma H_3 \Delta t$. -/
theorem undampedBEIter_eq (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedBEIter γ H₃ Δt n =
      ((Real.sqrt (1 + (γ * H₃ * Δt) ^ 2))⁻¹ ^ n) •
        vec3 (Real.cos ((n : ℝ) * Real.arctan (γ * H₃ * Δt)))
          (Real.sin ((n : ℝ) * Real.arctan (γ * H₃ * Δt))) 0 := by
  set θ := γ * H₃ * Δt
  induction n with
  | zero => rw [undampedBEIter_zero, anisoAxis_zero_eq]; simp
  | succ n ih =>
    rw [undampedBEIter_succ, ih, undampedBEStep_smul, undampedBEStep_planar, smul_smul,
      ← pow_succ, show (n : ℝ) * Real.arctan θ + Real.arctan θ =
        ((n + 1 : ℕ) : ℝ) * Real.arctan θ by rw [Nat.cast_add, Nat.cast_one, add_one_mul]]

/-- Exact Euclidean norm formula for classical backward Euler at step $n$:
$\|\bm{m}_n^{\mathrm{BE}}\| = (\sqrt{1 + (\gamma H_3 \Delta t)^2})^{-n}$. -/
theorem norm_undampedBEIter (γ H₃ Δt : ℝ) (n : ℕ) :
    ‖undampedBEIter γ H₃ Δt n‖ = (Real.sqrt (1 + (γ * H₃ * Δt) ^ 2))⁻¹ ^ n := by
  have hnonneg : 0 ≤ (Real.sqrt (1 + (γ * H₃ * Δt) ^ 2))⁻¹ ^ n :=
    pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) n
  rw [undampedBEIter_eq, norm_smul, Real.norm_of_nonneg hnonneg, norm_planar_unit, mul_one]

/-- At every step $n \in \mathbb{N}$, `undampedBEIter γ H₃ Δt n` has strictly positive norm. -/
theorem norm_undampedBEIter_pos (γ H₃ Δt : ℝ) (n : ℕ) : 0 < ‖undampedBEIter γ H₃ Δt n‖ := by
  rw [norm_undampedBEIter]
  exact pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (one_add_sq_pos _))) n

/-- Strict monotonic norm shrinkage of classical backward Euler across steps $n \in \mathbb{N}$
whenever $\gamma > 0$, $H_3 > 0$, and $\Delta t > 0$. -/
theorem strictAnti_norm_undampedBEIter {γ H₃ Δt : ℝ} (hγ : 0 < γ) (hH : 0 < H₃) (hΔt : 0 < Δt) :
    StrictAnti fun n : ℕ ↦ ‖undampedBEIter γ H₃ Δt n‖ := by
  have hθ_pos : 0 < γ * H₃ * Δt := mul_pos (mul_pos hγ hH) hΔt
  have hsqrt_gt : 1 < Real.sqrt (1 + (γ * H₃ * Δt) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hθ_pos])
  have hinv_pos : 0 < (Real.sqrt (1 + (γ * H₃ * Δt) ^ 2))⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans hsqrt_gt)
  intro m n hmn
  dsimp only
  rw [norm_undampedBEIter, norm_undampedBEIter]
  exact pow_lt_pow_right_of_lt_one₀ hinv_pos (inv_lt_one_of_one_lt₀ hsqrt_gt) hmn

/-- Strict loss of unit length $\|\bm{m}_n^{\mathrm{BE}}\| < 1$ at every positive step $n \ge 1$
when $\gamma > 0$, $H_3 > 0$, and $\Delta t > 0$. -/
theorem norm_undampedBEIter_lt_one {γ H₃ Δt : ℝ} (hγ : 0 < γ) (hH : 0 < H₃) (hΔt : 0 < Δt)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖undampedBEIter γ H₃ Δt n‖ < 1 := by
  have hlt := strictAnti_norm_undampedBEIter hγ hH hΔt (Nat.pos_of_ne_zero (by omega) : 0 < n)
  simpa [norm_undampedBEIter, norm_anisoAxis_zero] using hlt

/-- Quantitative verification of the extreme coarse-step norm shrinkage at $k = 3$
($\Delta t = t_{\max} / 3$): $0.079 < \|\bm{m}_3^{\mathrm{BE}}\| < 0.081$ (matching the paper's
reported $\|\bm{m}\| = 0.08$). -/
theorem norm_undampedBEIter_three_bounds {γ H₃ : ℝ} (hγ : 0 < γ) (hH : 0 < H₃) :
    0.079 < ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 3) 3‖ ∧
      ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 3) 3‖ < 0.081 := by
  have hθ : γ * H₃ * (precessionPeriod γ H₃ / 3) = 2 * Real.pi / 3 :=
    period_step_angle (mul_ne_zero hγ.ne' hH.ne') 3
  let S := 1 + (2 * Real.pi / 3) ^ 2
  have hS_pos : 0 < S := one_add_sq_pos _
  have hN_pos : 0 < ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 3) 3‖ :=
    norm_undampedBEIter_pos γ H₃ _ 3
  have hN_sq : ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 3) 3‖ ^ 2 = (S ^ 3)⁻¹ := by
    rw [norm_undampedBEIter, hθ]
    change ((Real.sqrt S)⁻¹ ^ 3) ^ 2 = (S ^ 3)⁻¹
    rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, inv_pow, Real.sq_sqrt hS_pos.le, inv_pow]
  have hS_low : (5.38 : ℝ) < S := by
    dsimp only [S]
    have h1 : (2 * 3.14 / 3 : ℝ) ^ 2 < (2 * Real.pi / 3) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.pi_gt_d2]) (by norm_num) two_ne_zero
    linarith [show (5.38 : ℝ) < 1 + (2 * 3.14 / 3) ^ 2 by norm_num]
  have hS_upp : S < (5.41 : ℝ) := by
    dsimp only [S]
    have h1 : (2 * Real.pi / 3) ^ 2 < (2 * 3.15 / 3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.pi_lt_d2]) (by positivity) two_ne_zero
    linarith [show 1 + (2 * 3.15 / 3 : ℝ) ^ 2 = 5.41 by norm_num]
  have hS3_low : (5.38 : ℝ) ^ 3 < S ^ 3 := pow_lt_pow_left₀ hS_low (by norm_num) (by norm_num)
  have hS3_upp : S ^ 3 < (5.41 : ℝ) ^ 3 := pow_lt_pow_left₀ hS_upp hS_pos.le (by norm_num)
  have hS3_pos : 0 < S ^ 3 := pow_pos hS_pos 3
  have hlow_sq : (0.079 : ℝ) ^ 2 < ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 3) 3‖ ^ 2 := by
    rw [hN_sq, lt_inv_comm₀ (by norm_num) hS3_pos]
    linarith [show (5.41 : ℝ) ^ 3 < ((0.079 : ℝ) ^ 2)⁻¹ by norm_num]
  have hupp_sq : ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 3) 3‖ ^ 2 < (0.081 : ℝ) ^ 2 := by
    rw [hN_sq, inv_lt_comm₀ hS3_pos (by norm_num)]
    linarith [show ((0.081 : ℝ) ^ 2)⁻¹ < (5.38 : ℝ) ^ 3 by norm_num]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Quantitative verification of the fine-step norm shrinkage at $k = 100$
($\Delta t = t_{\max} / 100$): $0.81 < \|\bm{m}_{100}^{\mathrm{BE}}\| < 0.83$ (matching the
paper's reported $\|\bm{m}\| = 0.82$). -/
theorem norm_undampedBEIter_hundred_bounds {γ H₃ : ℝ} (hγ : 0 < γ) (hH : 0 < H₃) :
    0.81 < ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 100) 100‖ ∧
      ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 100) 100‖ < 0.83 := by
  have hθ : γ * H₃ * (precessionPeriod γ H₃ / 100) = Real.pi / 50 := by
    rw [period_step_angle (mul_ne_zero hγ.ne' hH.ne') 100]; ring
  let S := 1 + (Real.pi / 50) ^ 2
  have hS_pos : 0 < S := one_add_sq_pos _
  have hN_eq : ‖undampedBEIter γ H₃ (precessionPeriod γ H₃ / 100) 100‖ = (S ^ 50)⁻¹ := by
    rw [norm_undampedBEIter, hθ]
    change (Real.sqrt S)⁻¹ ^ (2 * 50) = (S ^ 50)⁻¹
    rw [pow_mul, inv_pow, Real.sq_sqrt hS_pos.le, inv_pow]
  have hS_low : (255 / 254 : ℝ) < S := by
    dsimp only [S]
    have h1 : (3.14 / 50 : ℝ) ^ 2 < (Real.pi / 50) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.pi_gt_d2]) (by norm_num) two_ne_zero
    linarith [show (255 / 254 : ℝ) < 1 + (3.14 / 50) ^ 2 by norm_num]
  have hS_upp : S < (251 / 250 : ℝ) := by
    dsimp only [S]
    have h1 : (Real.pi / 50) ^ 2 < (3.15 / 50 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.pi_lt_d2]) (by positivity) two_ne_zero
    linarith [show 1 + (3.15 / 50 : ℝ) ^ 2 < 251 / 250 by norm_num]
  have hS50_low : (255 / 254 : ℝ) ^ 50 < S ^ 50 :=
    pow_lt_pow_left₀ hS_low (by norm_num) (by norm_num)
  have hS50_upp : S ^ 50 < (251 / 250 : ℝ) ^ 50 :=
    pow_lt_pow_left₀ hS_upp hS_pos.le (by norm_num)
  have hS50_pos : 0 < S ^ 50 := pow_pos hS_pos 50
  rw [hN_eq]
  refine ⟨(lt_inv_comm₀ (by norm_num) hS50_pos).mpr ?_,
    (inv_lt_comm₀ hS50_pos (by norm_num)).mpr ?_⟩
  · linarith [show (251 / 250 : ℝ) ^ 50 < (0.81 : ℝ)⁻¹ by norm_num]
  · linarith [show (0.83 : ℝ)⁻¹ < (255 / 254 : ℝ) ^ 50 by norm_num]

/-- Strict phase lag of the accumulated backward Euler rotation angle over one nominal period:
for every positive step count $k \ge 1$, $0 < k \arctan(2\pi / k) < 2\pi$. -/
theorem backwardEuler_accumulated_angle_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < (k : ℝ) * Real.arctan (2 * Real.pi / k) ∧
      (k : ℝ) * Real.arctan (2 * Real.pi / k) < 2 * Real.pi := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hθ_pos : 0 < 2 * Real.pi / (k : ℝ) := div_pos (mul_pos two_pos Real.pi_pos) hk_pos
  refine ⟨mul_pos hk_pos (Real.arctan_pos.mpr hθ_pos), ?_⟩
  calc
    (k : ℝ) * Real.arctan (2 * Real.pi / k) < (k : ℝ) * (2 * Real.pi / k) :=
      mul_lt_mul_of_pos_left (arctan_lt_self_of_pos hθ_pos) hk_pos
    _ = 2 * Real.pi := mul_div_cancel₀ _ hk_pos.ne'

/-- Classical backward Euler never returns to its initial position $\bm{a}_1 = [1, 0, 0]^T$ after
$k$ steps of $\Delta t_k = t_{\max} / k$ for any $k \ge 1$ ($\gamma > 0$, $H_3 > 0$). -/
theorem undampedBEIter_period_ne_anisoAxis_zero {γ H₃ : ℝ} (hγ : 0 < γ) (hH : 0 < H₃) {k : ℕ}
    (hk : 1 ≤ k) :
    undampedBEIter γ H₃ (precessionPeriod γ H₃ / k) k ≠ anisoAxis 0 := by
  intro hEq
  have hΔt : 0 < precessionPeriod γ H₃ / k :=
    div_pos (precessionPeriod_pos hγ hH) (Nat.cast_pos.mpr hk)
  have hlt := norm_undampedBEIter_lt_one hγ hH hΔt hk
  rw [hEq, norm_anisoAxis_zero] at hlt
  exact lt_irrefl 1 hlt

/-- Small-stepsize convergence of classical backward Euler: as the number of increments per period
$k \to \infty$ ($\Delta t_k = t_{\max} / k \to 0$), the final vector
`undampedBEIter γ H₃ (precessionPeriod γ H₃ / k) k` converges to $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem tendsto_undampedBEIter_period_atTop (γ H₃ : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ undampedBEIter γ H₃ (precessionPeriod γ H₃ / k) k)
      Filter.atTop (nhds (anisoAxis 0)) := by
  by_cases h0 : γ * H₃ = 0
  · have hconst : ∀ k : ℕ, undampedBEIter γ H₃ (precessionPeriod γ H₃ / k) k = anisoAxis 0 := by
      intro k
      rw [undampedBEIter_eq, h0, zero_mul, Real.arctan_zero, mul_zero, sq, mul_zero, add_zero,
        Real.sqrt_one, inv_one, one_pow, one_smul, Real.cos_zero, Real.sin_zero, anisoAxis_zero_eq]
    simp_rw [hconst]; exact tendsto_const_nhds
  · have hvec := (tendsto_inv_sqrt_one_add_div_sq_pow (2 * Real.pi)).smul
      (tendsto_planar_two_pi (tendsto_nat_mul_arctan_div (c := 2 * Real.pi) (by positivity)))
    rw [one_smul] at hvec
    refine hvec.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    rw [undampedBEIter_eq, period_step_angle h0 k]

end Papers.arxiv_2601_16122
