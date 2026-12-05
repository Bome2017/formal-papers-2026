module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Asymptotic
   Semantic Collapse in Hierarchical Optimization", arXiv:2602.18450 (v1),
   https://arxiv.org/abs/2602.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.RiemannianGradient.Smoothness
public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Instances.RealVectorSpace
public import Papers.arxiv_2602_18450.Model
public import Papers.arxiv_2602_18450.RiemannianSGD
public import Papers.arxiv_2602_18450.RademacherNoise

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Trajectory Irrelevance under Deterministic Gradient Flow and Stochastic Iterations

Formalizes Section 3.1 (Theorem 1) of Faruk Alpay and Bugra Kilictas,
*Asymptotic Semantic Collapse in Hierarchical Optimization* (`arXiv:2602.18450v1`):

1. **Deterministic Riemannian gradient flow (Theorem 1, Part 1)**:
   * For a smooth trajectory `x : ℝ → M` solving `IsRiemannianGradientFlow I a x`
     (`Dx/dt = -grad f_a` with `f_a(y) = d_M(a, y)^2`), the Lyapunov energy
     `lyapunovEnergy a x t = (1 / 2) * dist a (x t)^2` satisfies the exact dissipation identity
     `HasDerivAt (lyapunovEnergy a x) (-(1 / 2) * ‖mgradient I (nodeLoss a) (x t)‖ ^ 2) t`.
   * Hence `lyapunovEnergy a x` is antitone (`Antitone`) and converges to its infimum as `t → ∞`.
   * Under the Riemannian Polyak–Łojasiewicz / strong-convexity inequality
     `HasRiemannianPL I (nodeLoss a) 0 (2 * μ)` (`0 < μ`), the Lyapunov energy and geodesic distance
     decay exponentially: `lyapunovEnergy a x t ≤ lyapunovEnergy a x 0 * Real.exp (-2 * μ * t)` and
     `dist a (x t) ≤ dist a (x 0) * Real.exp (-μ * t)` for all `t ≥ 0`. Consequently `x t → a`, and
     for a multi-agent system `x : Fin N → ℝ → M`, `x t → collapsedState N a`.
2. **Stochastic tangent-error recursion via Robbins–Monro (Theorem 1, Part 2)**:
   * In tangent coordinates, the perturbed Robbins–Monro recursion
     `u_{t+1} = u_t - α_t (H u_t) + α_t η_t + r_t` with higher-order remainder `r_t` converges
     almost surely to `0` (`tendsto_ae_tangentErrorIter_zero`) under diminishing Robbins–Monro step
     sizes `IsRobbinsMonroStepSize α`, strongly positive-definite local Hessian `H`,
     martingale-difference noise `IsMartingaleDifference η ℱ P` with bounded conditional variance,
     and almost surely summable remainder `∑ ‖r_t‖ < ∞`, and lifts via `riemannianExp`
     (`tendsto_ae_riemannianExp_of_tendsto_zero`).
3. **Trajectory Irrelevance (Theorem 1) and Euclidean Rademacher witness**:
   * Both the deterministic gradient flow `x_det` (`IsSystemGradientFlow I a x_det`) and the
     coordinate-free discrete manifold stochastic iterations (`riemannianStochasticIter` in
     `trajectory_irrelevance` and `geodesicLogStochasticIter` in
     `trajectory_irrelevance_geodesicLog`) converge to the identical collapsed configuration
     `collapsedState N a`.
   * Instantiated jointly for both branches on `EuclideanSpace ℝ (Fin 2)` with genuine i.i.d.
     multi-agent Rademacher martingale-difference noise `radAgentNoise 2 2` over
     `RadAgentSpace 2 2` (`euclidean_trajectory_irrelevance_witness`).

## Main declarations

* `Papers.arxiv_2602_18450.lyapunovEnergy`,
  `Papers.arxiv_2602_18450.hasDerivAt_lyapunovEnergy_of_gradientFlow`,
  `Papers.arxiv_2602_18450.antitone_lyapunovEnergy_of_gradientFlow`,
  `Papers.arxiv_2602_18450.tendsto_lyapunovEnergy_atTop`,
  `Papers.arxiv_2602_18450.mgradient_nodeLoss_eq_zero_iff`,
  `Papers.arxiv_2602_18450.lyapunovEnergy_le_exp_of_hasRiemannianPL`,
  `Papers.arxiv_2602_18450.dist_le_exp_of_hasRiemannianPL`,
  `Papers.arxiv_2602_18450.tendsto_gradientFlow_anchor`,
  `Papers.arxiv_2602_18450.tendsto_systemGradientFlow_collapsed`.
* `Papers.arxiv_2602_18450.tangentErrorIter`,
  `Papers.arxiv_2602_18450.tendsto_tangentErrorIter_sub_zero_rem`,
  `Papers.arxiv_2602_18450.tendsto_ae_tangentErrorIter_zero`,
  `Papers.arxiv_2602_18450.tendsto_ae_riemannianExp_of_tendsto_zero`.
* `Papers.arxiv_2602_18450.trajectory_irrelevance`,
  `Papers.arxiv_2602_18450.trajectory_irrelevance_geodesicLog`,
  `Papers.arxiv_2602_18450.euclidean_trajectory_irrelevance_witness`.

## Source correspondence

* Section 3.1 (Theorem 1, deterministic flow): `lyapunovEnergy`,
  `hasDerivAt_lyapunovEnergy_of_gradientFlow`, `antitone_lyapunovEnergy_of_gradientFlow`,
  `tendsto_lyapunovEnergy_atTop`, `mgradient_nodeLoss_eq_zero_iff`,
  `lyapunovEnergy_le_exp_of_hasRiemannianPL`, `dist_le_exp_of_hasRiemannianPL`,
  `tendsto_gradientFlow_anchor`, `tendsto_systemGradientFlow_collapsed`.
* Section 3.1 (Theorem 1, tangent stochastic approximation): `tangentErrorIter`,
  `tendsto_tangentErrorIter_sub_zero_rem`, `tendsto_ae_tangentErrorIter_zero`,
  `tendsto_ae_riemannianExp_of_tendsto_zero`.
* Section 3.1 (Theorem 1, combined conclusion): `trajectory_irrelevance`,
  `trajectory_irrelevance_geodesicLog`, `euclidean_trajectory_irrelevance_witness`.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Manifold
  Optimization
open scoped ContDiff ENNReal InnerProductSpace Manifold MeasureTheory ProbabilityTheory
  RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_18450

/-! ### 1. Deterministic Riemannian Gradient Flow (Theorem 1, Part 1) -/

section DeterministicGradientFlow

/-- Lyapunov energy `V_i(t) = (1 / 2) d_M(a, x_i(t))^2 = (1 / 2) f_a(x_i(t))` along a trajectory
`x : ℝ → M` (Theorem 1 proof). -/
@[expose]
def lyapunovEnergy {M : Type*} [PseudoMetricSpace M] (a : M) (x : ℝ → M) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * nodeLoss a (x t)

/-- Definitional unfolding of `lyapunovEnergy`. -/
theorem lyapunovEnergy_def {M : Type*} [PseudoMetricSpace M] (a : M) (x : ℝ → M) (t : ℝ) :
    lyapunovEnergy a x t = (1 / 2 : ℝ) * nodeLoss a (x t) := rfl

/-- Nonnegativity of `lyapunovEnergy`. -/
theorem lyapunovEnergy_nonneg {M : Type*} [PseudoMetricSpace M] (a : M) (x : ℝ → M) (t : ℝ) :
    0 ≤ lyapunovEnergy a x t :=
  mul_nonneg (by norm_num) (nodeLoss_nonneg a (x t))

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]

/-- **Lyapunov energy dissipation identity**: along a Riemannian gradient flow
`Dx(t)/dt = -grad f_a(x(t))`, `V'(t) = -(1 / 2) ‖grad f_a(x(t))‖^2 ≤ 0`. -/
theorem hasDerivAt_lyapunovEnergy_of_gradientFlow {a : M} {x : ℝ → M}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsRiemannianGradientFlow I a x) (t : ℝ) :
    HasDerivAt (lyapunovEnergy a x) (-(1 / 2 : ℝ) * ‖mgradient I (nodeLoss a) (x t)‖ ^ 2) t := by
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (nodeLoss a ∘ x) t
      ((mfderiv I 𝓘(ℝ) (nodeLoss a) (x t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I x t))) :=
    (hf (x t)).hasMFDerivAt.comp t (hasMFDerivAt_curveVelocity (hx.1 t))
  let g' : ℝ →L[ℝ] ℝ :=
    (mfderiv I 𝓘(ℝ) (nodeLoss a) (x t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I x t))
  have hcomp' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (nodeLoss a ∘ x) t g' := hcomp
  have hfd : HasFDerivAt (nodeLoss a ∘ x) g' t := hasMFDerivAt_iff_hasFDerivAt.mp hcomp'
  have hderiv : HasDerivAt (nodeLoss a ∘ x)
      (mvfderiv I (nodeLoss a) (x t) (curveVelocity I x t)) t := by
    refine hfd.hasDerivAt.congr_deriv ?_
    change (mfderiv I 𝓘(ℝ) (nodeLoss a) (x t))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I x t)) 1) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
      mvfderiv_apply_eq_mfderiv_apply]
  rw [← inner_mgradient, hx.2 t, inner_neg_right, real_inner_self_eq_norm_sq] at hderiv
  exact (hderiv.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- **Monotonicity of the Lyapunov function**: `lyapunovEnergy a x` is non-increasing in `t`. -/
theorem antitone_lyapunovEnergy_of_gradientFlow {a : M} {x : ℝ → M}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsRiemannianGradientFlow I a x) :
    Antitone (lyapunovEnergy a x) := by
  refine antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_lyapunovEnergy_of_gradientFlow I hf hx t).differentiableAt)
    (fun t ↦ ?_)
  rw [(hasDerivAt_lyapunovEnergy_of_gradientFlow I hf hx t).deriv]
  have hsq : 0 ≤ ‖mgradient I (nodeLoss a) (x t)‖ ^ 2 := sq_nonneg _
  linarith

/-- **Existence of the limiting Lyapunov energy**: `lim_{t → ∞} V_i(t) = inf_t V_i(t)` exists. -/
theorem tendsto_lyapunovEnergy_atTop {a : M} {x : ℝ → M}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsRiemannianGradientFlow I a x) :
    Tendsto (lyapunovEnergy a x) atTop (𝓝 (⨅ t : ℝ, lyapunovEnergy a x t)) :=
  tendsto_atTop_ciInf (antitone_lyapunovEnergy_of_gradientFlow I hf hx)
    ⟨0, Set.forall_mem_range.mpr fun t ↦ lyapunovEnergy_nonneg a x t⟩

/-- **Unique critical point under PL / strong convexity**: when
`HasRiemannianPL I (nodeLoss a) 0 (2 * μ)`, `grad f_a(y) = 0 ↔ y = a`. -/
theorem mgradient_nodeLoss_eq_zero_iff [I.Boundaryless] {a y : M} {μ : ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a))
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ)) :
    mgradient I (nodeLoss a) y = 0 ↔ y = a := by
  refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
  · have hle := hpl.le_of_mgradient_eq_zero h0
    exact (nodeLoss_eq_zero_iff a y).mp (le_antisymm hle (nodeLoss_nonneg a y))
  · rcases hy with rfl
    rw [mgradient_eq_zero_iff]
    ext v
    obtain ⟨γ, hγ0, hγ_cd, hγ_vel⟩ := exists_contMDiffAt_curveVelocity_eq (I := I) le_rfl y v 0
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ_cd.mdifferentiableAt one_ne_zero
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (nodeLoss y ∘ γ) 0
        ((mfderiv I 𝓘(ℝ) (nodeLoss y) (γ 0)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0))) :=
      (hf (γ 0)).hasMFDerivAt.comp 0 (hasMFDerivAt_curveVelocity hγ_md)
    have hderiv : HasDerivAt (nodeLoss y ∘ γ) (mvfderiv I (nodeLoss y) y v) 0 := by
      let g' : ℝ →L[ℝ] ℝ :=
        (mfderiv I 𝓘(ℝ) (nodeLoss y) (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0))
      have hcomp' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (nodeLoss y ∘ γ) 0 g' := hcomp
      have hfd : HasFDerivAt (nodeLoss y ∘ γ) g' 0 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp'
      refine hfd.hasDerivAt.congr_deriv ?_
      change (mfderiv I 𝓘(ℝ) (nodeLoss y) (γ 0))
          (((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ 0)) 1) = _
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, hγ0, hγ_vel,
        mvfderiv_apply_eq_mfderiv_apply]
    have hloc : IsLocalMin (nodeLoss y ∘ γ) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply]
        rw [hγ0, nodeLoss_self]
        exact nodeLoss_nonneg y (γ t)
    exact hderiv.deriv.symm.trans hloc.deriv_eq_zero

/-- **Exponential Lyapunov energy decay under Riemannian PL / strong convexity**: when
`HasRiemannianPL I (nodeLoss a) 0 (2 * μ)` (`0 < μ`, equivalently `‖grad V_a(y)‖^2 ≥ 2 μ V_a(y)`),
`V_i(t) ≤ V_i(0) exp(-2 μ t)` for all `t ≥ 0` (Theorem 1 proof). -/
theorem lyapunovEnergy_le_exp_of_hasRiemannianPL {a : M} {x : ℝ → M} {μ : ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsRiemannianGradientFlow I a x)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ)) {t : ℝ} (ht : 0 ≤ t) :
    lyapunovEnergy a x t ≤ lyapunovEnergy a x 0 * Real.exp (-2 * μ * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * lyapunovEnergy a x s
  have hderiv : ∀ s : ℝ, HasDerivAt g
      (Real.exp (2 * μ * s) *
        (2 * μ * lyapunovEnergy a x s - (1 / 2 : ℝ) * ‖mgradient I (nodeLoss a) (x s)‖ ^ 2)) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * μ * u))
        (Real.exp (2 * μ * s) * (2 * μ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * μ)).exp
    have hV := hasDerivAt_lyapunovEnergy_of_gradientFlow I hf hx s
    convert hexp.mul hV using 1
    ring
  have hantitone : Antitone g := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ ?_)
    rw [(hderiv s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hpl_s := hpl.le_norm_sq (x s)
    rw [sub_zero] at hpl_s
    have hμ_pos : 0 < μ := by linarith [hpl.m_pos]
    have hnode_nn : 0 ≤ nodeLoss a (x s) := nodeLoss_nonneg a (x s)
    rw [lyapunovEnergy_def]
    nlinarith
  have hle0 : g t ≤ g 0 := hantitone ht
  dsimp only [g] at hle0
  simp only [mul_zero, Real.exp_zero, one_mul] at hle0
  have hpos : 0 < Real.exp (-2 * μ * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle0 hpos.le
  rw [← mul_assoc, ← Real.exp_add, show -2 * μ * t + 2 * μ * t = 0 by ring,
    Real.exp_zero, one_mul, mul_comm] at hmul
  exact hmul

/-- **Exponential geodesic distance convergence rate (Theorem 1 proof)**:
`d_M(a, x_i(t)) ≤ d_M(a, x_i(0)) exp(-μ t)` for all `t ≥ 0`. -/
theorem dist_le_exp_of_hasRiemannianPL {a : M} {x : ℝ → M} {μ : ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsRiemannianGradientFlow I a x)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ)) {t : ℝ} (ht : 0 ≤ t) :
    dist a (x t) ≤ dist a (x 0) * Real.exp (-μ * t) := by
  have hV := lyapunovEnergy_le_exp_of_hasRiemannianPL I hf hx hpl ht
  rw [lyapunovEnergy_def, lyapunovEnergy_def, nodeLoss_def, nodeLoss_def] at hV
  have hsq : dist a (x t) ^ 2 ≤ (dist a (x 0) * Real.exp (-μ * t)) ^ 2 := by
    calc
      dist a (x t) ^ 2 = 2 * ((1 / 2 : ℝ) * dist a (x t) ^ 2) := by ring
      _ ≤ 2 * ((1 / 2 : ℝ) * dist a (x 0) ^ 2 * Real.exp (-2 * μ * t)) := by linarith
      _ = dist a (x 0) ^ 2 * (Real.exp (-μ * t) * Real.exp (-μ * t)) := by
          rw [← Real.exp_add]; ring_nf
      _ = (dist a (x 0) * Real.exp (-μ * t)) ^ 2 := by ring
  nlinarith [dist_nonneg (x := a) (y := x t),
    mul_nonneg (dist_nonneg (x := a) (y := x 0)) (Real.exp_pos (-μ * t)).le]

/-- **Deterministic single-agent convergence to the anchor**: `lim_{t → ∞} x_i(t) = a`. -/
theorem tendsto_gradientFlow_anchor {a : M} {x : ℝ → M} {μ : ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsRiemannianGradientFlow I a x)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ)) :
    Tendsto x atTop (𝓝 a) := by
  have hμ_pos : 0 < μ := by linarith [hpl.m_pos]
  rw [tendsto_iff_dist_tendsto_zero]
  have hexp_zero : Tendsto (fun t : ℝ ↦ dist a (x 0) * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      filter_upwards [eventually_ge_atTop ((-b) / μ)] with t ht
      have hmul : (-b) ≤ t * μ := (div_le_iff₀ hμ_pos).mp ht
      linarith
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (dist a (x 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [dist_comm]
  exact dist_le_exp_of_hasRiemannianPL I hf hx hpl ht

/-- **Deterministic multi-agent convergence to the collapsed state**: under
`IsSystemGradientFlow I a x`, `x(t) → collapsedState N a` as `t → ∞`. -/
theorem tendsto_systemGradientFlow_collapsed {N : ℕ} {a : M} {x : Fin N → ℝ → M} {μ : ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) (nodeLoss a)) (hx : IsSystemGradientFlow I a x)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ)) :
    Tendsto (fun t : ℝ ↦ fun i : Fin N ↦ x i t) atTop (𝓝 (collapsedState N a)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_gradientFlow_anchor I hf (hx i) hpl

end DeterministicGradientFlow

/-! ### 2. Stochastic Iterations via Robbins–Monro (Theorem 1, Part 2) -/

section StochasticApproximation

/-- Normal-coordinate tangent error recursion (Theorem 1 proof):
`u_{t+1} = u_t - α_t (H u_t) + α_t η_t + r_t`. -/
@[expose]
def tangentErrorIter {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (H : V →L[ℝ] V) (α : ℕ → ℝ) (η r : ℕ → V) (u₀ : V) : ℕ → V
  | 0 => u₀
  | t + 1 =>
      tangentErrorIter H α η r u₀ t - α t • H (tangentErrorIter H α η r u₀ t) +
        α t • η t + r t

/-- At `t = 0`, `tangentErrorIter` equals `u₀`. -/
@[simp, grind =]
theorem tangentErrorIter_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (H : V →L[ℝ] V) (α : ℕ → ℝ) (η r : ℕ → V) (u₀ : V) :
    tangentErrorIter H α η r u₀ 0 = u₀ := rfl

/-- Step recurrence for `tangentErrorIter`. -/
@[simp]
theorem tangentErrorIter_succ {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (H : V →L[ℝ] V) (α : ℕ → ℝ) (η r : ℕ → V) (u₀ : V) (t : ℕ) :
    tangentErrorIter H α η r u₀ (t + 1) =
      tangentErrorIter H α η r u₀ t - α t • H (tangentErrorIter H α η r u₀ t) +
        α t • η t + r t := rfl

/-- When the higher-order remainder `r = 0`, `tangentErrorIter` coincides with
`ProbabilityTheory.robbinsMonroIter H α (-η) u₀`. -/
theorem tangentErrorIter_zero_rem_eq_robbinsMonroIter
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (H : V →L[ℝ] V) (α : ℕ → ℝ) (η : ℕ → V) (u₀ : V) (t : ℕ) :
    tangentErrorIter H α η 0 u₀ t = robbinsMonroIter H α (fun k ↦ -η k) u₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [tangentErrorIter_succ, robbinsMonroIter_succ, ih, Pi.zero_apply, add_zero, smul_add,
      smul_neg, sub_add_eq_sub_sub, sub_neg_eq_add]

/-- **Perturbation stability under summable remainders (Theorem 1 proof)**:
under Robbins–Monro step sizes `IsRobbinsMonroStepSize α`, strongly positive-definite local
Hessian `H` (`μ ‖u‖^2 ≤ ⟪H u, u⟫`, `μ > 0`), and a summable remainder sequence `∑ ‖r_t‖ < ∞`,
the perturbed tangent-error recursion `tangentErrorIter H α η r u₀ t` has the same asymptotic
limit as the unperturbed recursion `tangentErrorIter H α η 0 u₀ t`. -/
theorem tendsto_tangentErrorIter_sub_zero_rem {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {H : V →L[ℝ] V} {α : ℕ → ℝ} {η r : ℕ → V} {u₀ : V} {μ : ℝ}
    (ha : IsRobbinsMonroStepSize α)
    (hμ : 0 < μ) (hH_mono : ∀ u : V, μ * ‖u‖ ^ 2 ≤ inner ℝ (H u) u)
    (hr_sum : Summable (fun n : ℕ ↦ ‖r n‖)) :
    Tendsto (fun n : ℕ ↦ tangentErrorIter H α η r u₀ n - tangentErrorIter H α η 0 u₀ n)
      atTop (𝓝 0) := by
  let δ : ℕ → V := fun n ↦ tangentErrorIter H α η r u₀ n - tangentErrorIter H α η 0 u₀ n
  let α' : ℕ → ℝ := fun n ↦ (μ / 2) * α n
  have ha' : IsRobbinsMonroStepSize α' := ha.const_mul (half_pos hμ)
  have hα'_le : ∀ᶠ n in atTop, α' n ≤ 1 :=
    ha'.tendsto_zero.eventually (ge_mem_nhds (zero_lt_one (α := ℝ)))
  have hα_H : ∀ᶠ n in atTop, α n * ‖H‖ ^ 2 ≤ μ := by
    have hlim : Tendsto (fun n ↦ α n * ‖H‖ ^ 2) atTop (𝓝 0) := by
      simpa using ha.tendsto_zero.mul_const (‖H‖ ^ 2)
    exact hlim.eventually (ge_mem_nhds hμ)
  have hrec : ∀ᶠ n in atTop, ‖δ (n + 1)‖ ≤ (1 - α' n) * ‖δ n‖ + α' n * 0 + ‖r n‖ := by
    filter_upwards [hα'_le, hα_H] with n h1 h2
    have hαn : 0 ≤ α n := ha.nonneg n
    have hα'n : 0 ≤ α' n := ha'.nonneg n
    have hstep_eq : δ (n + 1) = (δ n - α n • H (δ n)) + r n := by
      dsimp only [δ]
      rw [tangentErrorIter_succ, tangentErrorIter_succ, Pi.zero_apply, add_zero, map_sub,
        smul_sub]
      abel
    have hsq : ‖δ n - α n • H (δ n)‖ ^ 2 ≤ ((1 - α' n) * ‖δ n‖) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
        norm_smul, Real.norm_of_nonneg hαn]
      have hH_norm : ‖H (δ n)‖ ≤ ‖H‖ * ‖δ n‖ := H.le_opNorm (δ n)
      have hH_sq : ‖H (δ n)‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖δ n‖ ^ 2 := by
        calc
          ‖H (δ n)‖ ^ 2 ≤ (‖H‖ * ‖δ n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH_norm 2
          _ = ‖H‖ ^ 2 * ‖δ n‖ ^ 2 := by ring
      have hmono := hH_mono (δ n)
      have hα_sq_nonneg : 0 ≤ α n ^ 2 := sq_nonneg (α n)
      have hδ_sq_nonneg : 0 ≤ ‖δ n‖ ^ 2 := sq_nonneg ‖δ n‖
      have h1_bound :
          ‖δ n‖ ^ 2 - 2 * (α n * inner ℝ (H (δ n)) (δ n)) + (α n * ‖H (δ n)‖) ^ 2 ≤
            (1 - 2 * α n * μ + α n ^ 2 * ‖H‖ ^ 2) * ‖δ n‖ ^ 2 := by
        have hmul_H : (α n * ‖H (δ n)‖) ^ 2 ≤ α n ^ 2 * ‖H‖ ^ 2 * ‖δ n‖ ^ 2 := by
          calc
            (α n * ‖H (δ n)‖) ^ 2 = α n ^ 2 * ‖H (δ n)‖ ^ 2 := by ring
            _ ≤ α n ^ 2 * (‖H‖ ^ 2 * ‖δ n‖ ^ 2) := mul_le_mul_of_nonneg_left hH_sq hα_sq_nonneg
            _ = α n ^ 2 * ‖H‖ ^ 2 * ‖δ n‖ ^ 2 := by ring
        nlinarith
      have h2_bound :
          (1 - 2 * α n * μ + α n ^ 2 * ‖H‖ ^ 2) * ‖δ n‖ ^ 2 ≤
            ((1 - α' n) * ‖δ n‖) ^ 2 := by
        have hαH_quad : α n ^ 2 * ‖H‖ ^ 2 ≤ α n * μ := by
          calc
            α n ^ 2 * ‖H‖ ^ 2 = α n * (α n * ‖H‖ ^ 2) := by ring
            _ ≤ α n * μ := mul_le_mul_of_nonneg_left h2 hαn
        have hsq_α' : 0 ≤ (μ / 2 * α n) ^ 2 := sq_nonneg _
        have hcoeff : 1 - 2 * α n * μ + α n ^ 2 * ‖H‖ ^ 2 ≤ (1 - α' n) ^ 2 := by
          dsimp only [α']
          linarith [show (1 - μ / 2 * α n) ^ 2 = 1 - α n * μ + (μ / 2 * α n) ^ 2 by ring]
        calc
          (1 - 2 * α n * μ + α n ^ 2 * ‖H‖ ^ 2) * ‖δ n‖ ^ 2
              ≤ (1 - α' n) ^ 2 * ‖δ n‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff hδ_sq_nonneg
          _ = ((1 - α' n) * ‖δ n‖) ^ 2 := by ring
      exact h1_bound.trans h2_bound
    have hlin : ‖δ n - α n • H (δ n)‖ ≤ (1 - α' n) * ‖δ n‖ := by
      have hrhs_nn : 0 ≤ (1 - α' n) * ‖δ n‖ := mul_nonneg (sub_nonneg.mpr h1) (norm_nonneg _)
      nlinarith [norm_nonneg (δ n - α n • H (δ n))]
    rw [hstep_eq]
    calc
      ‖(δ n - α n • H (δ n)) + r n‖ ≤ ‖δ n - α n • H (δ n)‖ + ‖r n‖ := norm_add_le _ _
      _ ≤ (1 - α' n) * ‖δ n‖ + ‖r n‖ := by linarith
      _ = (1 - α' n) * ‖δ n‖ + α' n * 0 + ‖r n‖ := by ring
  have hnorm_zero := tendsto_zero_of_contraction_perturbation
    (fun n ↦ norm_nonneg (δ n)) ha'.nonneg (fun n ↦ norm_nonneg (r n))
    ha'.not_summable hα'_le tendsto_const_nhds hr_sum hrec
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- **Almost-sure tangent-error convergence with higher-order remainders (Theorem 1
proof)**: under Robbins–Monro step sizes `IsRobbinsMonroStepSize α`, strongly positive-definite
local Hessian `H` (`μ ‖u‖^2 ≤ ⟪H u, u⟫`, `μ > 0`), martingale-difference noise `η` with bounded
conditional variance, and an almost surely summable remainder `∑ ‖r_t‖ < ∞`, the normal-coordinate
tangent error `tangentErrorIter H α η r u₀ n` converges to `0` almost surely. -/
theorem tendsto_ae_tangentErrorIter_zero {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {H : V →L[ℝ] V} {α : ℕ → ℝ} {η r : ℕ → Ω → V} {u₀ : Ω → V} {μ σ : ℝ}
    (ha : IsRobbinsMonroStepSize α)
    (hu₀_meas : StronglyMeasurable[ℱ 0] u₀) (hu₀_L2 : MemLp u₀ 2 P)
    (hη : IsMartingaleDifference η ℱ P) (hη_L2 : ∀ n : ℕ, MemLp (η n) 2 P)
    (hμ : 0 < μ) (hH_mono : ∀ u : V, μ * ‖u‖ ^ 2 ≤ inner ℝ (H u) u)
    (hη_var : ∀ n : ℕ, condExp (ℱ n) P (fun w ↦ ‖η n w‖ ^ 2) ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hr_sum : Filter.Eventually (fun w ↦ Summable (fun n : ℕ ↦ ‖r n w‖)) (ae P)) :
    Filter.Eventually
      (fun w ↦ Tendsto
        (fun n : ℕ ↦ tangentErrorIter H α (fun k ↦ η k w) (fun k ↦ r k w) (u₀ w) n)
        atTop (𝓝 0))
      (ae P) := by
  have hneg_η : IsMartingaleDifference (fun k w ↦ -η k w) ℱ P := hη.neg
  have hneg_η_L2 : ∀ n : ℕ, MemLp (fun w ↦ -η n w) 2 P := fun n ↦ (hη_L2 n).neg
  have hrm := robbinsMonro_ae_tendsto_of_stronglyMonotone (H := ⇑H) (a := α)
    (ξ := fun k w ↦ -η k w) (X₀ := u₀) (xStar := 0) (L := ‖H‖) (m := μ) (C₂ := σ ^ 2)
    ha hu₀_meas hu₀_L2 hneg_η hneg_η_L2 (map_zero H) (norm_nonneg H)
    (fun u v ↦ by rw [← map_sub]; exact H.le_opNorm (u - v))
    hμ (fun u v ↦ by rw [← map_sub]; exact hH_mono (u - v))
    (sq_nonneg σ) (fun n ↦ by
      filter_upwards [hη_var n] with w hw
      simp only [norm_neg, sub_zero]
      exact hw.trans (le_mul_of_one_le_right (sq_nonneg σ)
        (by linarith [sq_nonneg ‖robbinsMonroIter (⇑H) α (fun k ↦ -η k w) (u₀ w) n‖])))
  filter_upwards [hrm.2.2, hr_sum] with w hw_lin hw_r
  have hlin : Tendsto (fun n : ℕ ↦ tangentErrorIter H α (fun k ↦ η k w) 0 (u₀ w) n)
      atTop (𝓝 0) :=
    hw_lin.congr fun n ↦
      (tangentErrorIter_zero_rem_eq_robbinsMonroIter H α (fun k ↦ η k w) (u₀ w) n).symm
  have hpert := tendsto_tangentErrorIter_sub_zero_rem
    (η := fun k ↦ η k w) (u₀ := u₀ w) ha hμ hH_mono hw_r
  simpa using hpert.add hlin

/-- **Manifold lift via exponential map (Theorem 1 proof)**: if `u n w → 0`
almost surely in `TangentSpace I a`, then `x_stoch n w = riemannianExp I M a (u n w)` converges
to `a` almost surely on the manifold `M`. -/
theorem tendsto_ae_riemannianExp_of_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (a : M) {u : ℕ → Ω → TangentSpace I a}
    (hu : Filter.Eventually (fun w ↦ Tendsto (fun n : ℕ ↦ u n w) atTop (𝓝 0)) (ae P)) :
    Filter.Eventually
      (fun w ↦ Tendsto (fun n : ℕ ↦ riemannianExp I M a (u n w)) atTop (𝓝 a)) (ae P) := by
  have hcont_at : ContinuousAt (riemannianExp I M a) 0 :=
    continuousAt_riemannianExp (zero_mem_expDomain a)
  refine hu.mono fun w hw ↦ ?_
  simpa [Function.comp_def, riemannianExp_zero] using hcont_at.tendsto.comp hw

end StochasticApproximation

/-! ### 3. Combined Trajectory Irrelevance Theorem and Rademacher Witness -/

section TrajectoryIrrelevanceMain

/-- **Theorem 1 (Trajectory Irrelevance)**:
Consider a multi-agent semantic system on a complete Riemannian manifold `M` with Dominant Anchor
Node `a` and `N` Peripheral Agent Nodes, where `nodeLoss a` has `L`-Lipschitz Riemannian gradient
and satisfies the Riemannian Polyak–Łojasiewicz inequality
`HasRiemannianPL I (nodeLoss a) 0 (2 * μ)`:
1. A deterministic trajectory `x_det : Fin N → ℝ → M` following the Riemannian gradient flow
   `IsSystemGradientFlow I a x_det` converges to `collapsedState N a` as `t → ∞`.
2. The coordinate-free discrete manifold stochastic iteration
   `x_stoch i n w = riemannianStochasticIter I a α (fun k y ↦ ξ i k w y) (x₀ i w) n` under
   diminishing Robbins–Monro step sizes `IsRobbinsMonroStepSize α`, `L²` initial distance
   `dist a (x₀ i ·) ∈ L²(P)`, and bounded-variance coordinate-free Riemannian martingale-difference
   noise `IsRiemannianMartingaleNoise` converges almost surely to the exact same configuration
   `collapsedState N a`. -/
theorem trajectory_irrelevance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {a : M}
    {x_det : Fin N → ℝ → M} {α : ℕ → ℝ}
    {ξ : Fin N → ℕ → Ω → (y : M) → TangentSpace I y} {x₀ : Fin N → Ω → M}
    {L μ σ : ℝ}
    (hx_det : IsSystemGradientFlow I a x_det)
    (hf_lip : HasRiemannianLipschitzGrad I (nodeLoss a) L)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ))
    (ha : IsRobbinsMonroStepSize α)
    (hx₀_L2 : ∀ i : Fin N, MemLp (fun w ↦ dist a (x₀ i w)) 2 P)
    (hξ : ∀ i : Fin N, IsRiemannianMartingaleNoise I M
      (fun n w ↦ riemannianStochasticIter I a α (fun k y ↦ ξ i k w y) (x₀ i w) n)
      (ξ i) ℱ P)
    (hξ_var : ∀ (i : Fin N) (n : ℕ),
      condExp (ℱ n) P (fun w ↦ ‖ξ i n w
        (riemannianStochasticIter I a α (fun k y ↦ ξ i k w y) (x₀ i w) n)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ σ ^ 2) :
    Tendsto (fun t : ℝ ↦ fun i : Fin N ↦ x_det i t) atTop (𝓝 (collapsedState N a)) ∧
      ∀ᵐ w ∂P, Tendsto
        (fun n : ℕ ↦ fun i : Fin N ↦
          riemannianStochasticIter I a α (fun k y ↦ ξ i k w y) (x₀ i w) n)
        atTop (𝓝 (collapsedState N a)) := by
  refine ⟨tendsto_systemGradientFlow_collapsed I (fun y ↦ hf_lip.mdifferentiable y) hx_det hpl,
    ?_⟩
  have hae_i : ∀ i : Fin N, ∀ᵐ w ∂P, Tendsto
      (fun n : ℕ ↦ riemannianStochasticIter I a α (fun k y ↦ ξ i k w y) (x₀ i w) n)
      atTop (𝓝 a) := fun i ↦
    tendsto_ae_riemannianStochasticIter I hf_lip hpl ha (hx₀_L2 i) (hξ i) (hξ_var i)
  exact (Filter.eventually_all.mpr hae_i).mono fun w hw ↦ tendsto_pi_nhds.mpr fun i ↦ hw i

/-- **Theorem 1 (Geodesic-Logarithm Trajectory Irrelevance)**:
Under the exact gradient-logarithm relation
`mgradient I (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog I M y a`, Lipschitz gradient,
Riemannian PL inequality, Robbins–Monro step sizes, and coordinate-free martingale-difference
noise, both the deterministic gradient flow `x_det` and the discrete geodesic-logarithm stochastic
iteration `geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ i k w y) (x₀ i w) n` converge to
the identical collapsed state `collapsedState N a`. -/
theorem trajectory_irrelevance_geodesicLog
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {a : M}
    {x_det : Fin N → ℝ → M} {α : ℕ → ℝ}
    {ξ : Fin N → ℕ → Ω → (y : M) → TangentSpace I y} {x₀ : Fin N → Ω → M}
    {L μ σ : ℝ}
    (hx_det : IsSystemGradientFlow I a x_det)
    (hgrad : ∀ y : M, mgradient I (nodeLoss a) y = (-2 : ℝ) • riemannianMinLog I M y a)
    (hf_lip : HasRiemannianLipschitzGrad I (nodeLoss a) L)
    (hpl : HasRiemannianPL I (nodeLoss a) 0 (2 * μ))
    (ha : IsRobbinsMonroStepSize α)
    (hx₀_L2 : ∀ i : Fin N, MemLp (fun w ↦ dist a (x₀ i w)) 2 P)
    (hξ : ∀ i : Fin N, IsRiemannianMartingaleNoise I M
      (fun n w ↦ geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ i k w y) (x₀ i w) n)
      (ξ i) ℱ P)
    (hξ_var : ∀ (i : Fin N) (n : ℕ),
      condExp (ℱ n) P (fun w ↦ ‖ξ i n w
        (geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ i k w y) (x₀ i w) n)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ σ ^ 2) :
    Tendsto (fun t : ℝ ↦ fun i : Fin N ↦ x_det i t) atTop (𝓝 (collapsedState N a)) ∧
      ∀ᵐ w ∂P, Tendsto
        (fun n : ℕ ↦ fun i : Fin N ↦
          geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ i k w y) (x₀ i w) n)
        atTop (𝓝 (collapsedState N a)) := by
  refine ⟨tendsto_systemGradientFlow_collapsed I (fun y ↦ hf_lip.mdifferentiable y) hx_det hpl,
    ?_⟩
  have hae_i : ∀ i : Fin N, ∀ᵐ w ∂P, Tendsto
      (fun n : ℕ ↦ geodesicLogStochasticIter I a α (fun k y ↦ α k • ξ i k w y) (x₀ i w) n)
      atTop (𝓝 a) := fun i ↦
    tendsto_ae_geodesicLogStochasticIter_of_mgradient_eq I hgrad hf_lip hpl ha (hx₀_L2 i)
      (hξ i) (hξ_var i)
  exact (Filter.eventually_all.mpr hae_i).mono fun w hw ↦ tendsto_pi_nhds.mpr fun i ↦ hw i

/-- Linear isometry frame `y ↦ (NormedSpace.fromTangentSpace y).symm` on a real inner product
space `F`. -/
private def euclideanTangentFrame {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y : F) : F ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, F) y where
  toLinearEquiv := (NormedSpace.fromTangentSpace y).symm.toLinearEquiv
  norm_map' u := by
    have h := norm_tangentSpace_vectorSpace (F := F)
      (v := (NormedSpace.fromTangentSpace y).symm u)
    change ‖(NormedSpace.fromTangentSpace y).symm u‖ = ‖u‖
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

private lemma continuous_euclideanTangentFrame {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : F) :
    Continuous (fun y : F ↦
      (TotalSpace.mk' F y (euclideanTangentFrame y u) : TangentBundle 𝓘(ℝ, F) F)) := by
  have heq : (fun y : F ↦
      (TotalSpace.mk' F y (euclideanTangentFrame y u) : TangentBundle 𝓘(ℝ, F) F)) =
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm ∘ (fun y : F ↦ (y, u)) := by
    ext y <;> rfl
  rw [heq]
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private lemma witness_det_gradientFlow :
    let F := EuclideanSpace ℝ (Fin 2)
    IsSystemGradientFlow 𝓘(ℝ, F) (0 : F)
      (fun (i : Fin 2) (t : ℝ) ↦ Real.exp (-2 * t) • EuclideanSpace.single i (1 : ℝ)) := by
  intro F i
  let x₀ : Fin 2 → F := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (-2 * t) • x₀ i) :=
    ((contDiff_const (c := (-2 : ℝ))).mul contDiff_id).exp.smul contDiff_const
  refine ⟨hcd.contMDiff.mdifferentiable (by simp), fun t ↦ ?_⟩
  rw [curveVelocity_eq_deriv]
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s) • x₀ i)
      ((-2 : ℝ) • (Real.exp (-2 * t) • x₀ i)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s))
        ((-2 : ℝ) * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    convert hexp.smul_const (x₀ i) using 1
    rw [smul_smul]
  rw [hderiv.deriv, mgradient_nodeLoss_innerProductSpace (0 : F) (Real.exp (-2 * t) • x₀ i),
    sub_zero]
  change (-2 : ℝ) • (Real.exp (-2 * t) • x₀ i) = -((2 : ℝ) • (Real.exp (-2 * t) • x₀ i))
  rw [neg_smul]

private lemma witness_stoch_measurable (i : Fin 2) (n : ℕ) :
    Measurable[radAgentFiltration 2 2 n] (fun w : RadAgentSpace 2 2 ↦
      riemannianStochasticIter 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
        (fun k ↦ 1 / ((k : ℝ) + 1))
        (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (radAgentNoise 2 2 i k w))
        (EuclideanSpace.single i (1 : ℝ)) n) := by
  let F := EuclideanSpace ℝ (Fin 2)
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let X : ℕ → RadAgentSpace 2 2 → F := fun m w ↦
    riemannianStochasticIter 𝓘(ℝ, F) 0 α
      (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (radAgentNoise 2 2 i k w))
      (EuclideanSpace.single i (1 : ℝ)) m
  change Measurable[radAgentFiltration 2 2 n] (X n)
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    have hsucc : X (k + 1) = fun w ↦
        X k w + (-α k • ((2 : ℝ) • (X k w - 0)) + α k • radAgentNoise 2 2 i k w) := by
      ext w
      dsimp only [X]
      rw [riemannianStochasticIter_succ, riemannianStochasticStep_def,
        riemannianExp_model_space, mgradient_nodeLoss_innerProductSpace]
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [hsucc]
    have hXk : StronglyMeasurable[radAgentFiltration 2 2 (k + 1)] (X k) :=
      (ih.mono ((radAgentFiltration 2 2).mono k.le_succ) le_rfl).stronglyMeasurable
    have hηk : StronglyMeasurable[radAgentFiltration 2 2 (k + 1)] (radAgentNoise 2 2 i k) :=
      (isMartingaleDifference_radAgentNoise 2 2 i).stronglyMeasurable_succ k
    exact (hXk.add (((hXk.sub stronglyMeasurable_const).const_smul (2 : ℝ)).const_smul
      (-α k) |>.add (hηk.const_smul (α k)))).measurable

private lemma witness_stoch_martingaleNoise (i : Fin 2) :
    IsRiemannianMartingaleNoise 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (fun n w ↦ riemannianStochasticIter 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
        (fun k ↦ 1 / ((k : ℝ) + 1))
        (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (radAgentNoise 2 2 i k w))
        (EuclideanSpace.single i (1 : ℝ)) n)
      (fun n w y ↦ (NormedSpace.fromTangentSpace y).symm (radAgentNoise 2 2 i n w))
      (radAgentFiltration 2 2) (radAgentProb 2 2) :=
  isRiemannianMartingaleNoise_of_isometryFrame 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (euclideanTangentFrame (F := EuclideanSpace ℝ (Fin 2)))
    (continuous_euclideanTangentFrame (F := EuclideanSpace ℝ (Fin 2)))
    (witness_stoch_measurable i)
    (fun n ↦ (isMartingaleDifference_radAgentNoise 2 2 i).stronglyMeasurable_succ n)
    (fun n ↦ memLp_radAgentNoise 2 2 i n)
    (fun n _ hZ_meas hZ_L2 ↦
      (isMartingaleDifference_radAgentNoise 2 2 i).condExp_inner_left_ae_eq_zero
        hZ_meas hZ_L2 (memLp_radAgentNoise 2 2 i n))

private lemma witness_stoch_condExp_var (i : Fin 2) (n : ℕ) :
    condExp (radAgentFiltration 2 2 n) (radAgentProb 2 2)
        (fun w ↦ ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (riemannianStochasticIter 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
            (fun k ↦ 1 / ((k : ℝ) + 1))
            (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (radAgentNoise 2 2 i k w))
            (EuclideanSpace.single i (1 : ℝ)) n)).symm
          (radAgentNoise 2 2 i n w)‖ ^ 2) ≤ᵐ[radAgentProb 2 2]
      fun _ ↦ (Real.sqrt (2 : ℝ)) ^ 2 := by
  have heq :
      (fun w ↦ ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (riemannianStochasticIter 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
            (fun k ↦ 1 / ((k : ℝ) + 1))
            (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (radAgentNoise 2 2 i k w))
            (EuclideanSpace.single i (1 : ℝ)) n)).symm
          (radAgentNoise 2 2 i n w)‖ ^ 2) =
        fun w ↦ ‖radAgentNoise 2 2 i n w‖ ^ 2 := by
    ext w
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact condExp_radAgentNoise_norm_sq_le 2 2 i n

/-- **Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with Rademacher
noise**:
For anchor `a = 0` and nontrivial initial peripheral states `x₀ 0 = e₀ ≠ 0`, `x₀ 1 = e₁ ≠ 0`:
1. The explicit gradient flow `x_det i t = Real.exp (-2 * t) • x₀ i` satisfies
   `IsSystemGradientFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 x_det`.
2. Over the i.i.d. multi-agent Rademacher probability space `RadAgentSpace 2 2` with measure
   `radAgentProb 2 2` and filtration `radAgentFiltration 2 2`, the nonvanishing
   martingale-difference noise `η i n w = radAgentNoise 2 2 i n w` satisfies `η i n w ≠ 0` and
   `‖η i n w‖ ^ 2 = 2` everywhere.
3. Invoking `trajectory_irrelevance` proves that both `x_det` and the noisy iteration
   `x_stoch i n w = riemannianStochasticIter 𝓘(ℝ, F) a α
     (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (η i k w)) (x₀ i) n`
   with `α n = 1 / ((n : ℝ) + 1)` converge (`radAgentProb 2 2`-almost surely for `x_stoch`) to the
   identical configuration `collapsedState 2 0`. -/
theorem euclidean_trajectory_irrelevance_witness :
    let F := EuclideanSpace ℝ (Fin 2)
    let a : F := 0
    let x₀ : Fin 2 → F := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let x_det : Fin 2 → ℝ → F := fun i t ↦ Real.exp (-2 * t) • x₀ i
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let η : Fin 2 → ℕ → RadAgentSpace 2 2 → F := fun i n w ↦ radAgentNoise 2 2 i n w
    let x_stoch : Fin 2 → ℕ → RadAgentSpace 2 2 → F := fun i n w ↦
      riemannianStochasticIter 𝓘(ℝ, F) a α
        (fun k y ↦ (NormedSpace.fromTangentSpace y).symm (η i k w)) (x₀ i) n
    x₀ 0 ≠ a ∧ x₀ 1 ≠ a ∧
      (∀ (i : Fin 2) (n : ℕ) (w : RadAgentSpace 2 2), η i n w ≠ 0) ∧
      (∀ (i : Fin 2) (n : ℕ) (w : RadAgentSpace 2 2), ‖η i n w‖ ^ 2 = 2) ∧
      IsSystemGradientFlow 𝓘(ℝ, F) a x_det ∧
      Tendsto (fun t : ℝ ↦ fun i : Fin 2 ↦ x_det i t) atTop (𝓝 (collapsedState 2 a)) ∧
      ∀ᵐ w ∂radAgentProb 2 2,
        Tendsto (fun n : ℕ ↦ fun i : Fin 2 ↦ x_stoch i n w) atTop (𝓝 (collapsedState 2 a)) := by
  intro F a x₀ x_det α η x_stoch
  have hx0_ne : x₀ 0 ≠ a := by
    intro h
    have h0 := congrArg (fun v : F ↦ v 0) h
    simp [x₀, a, EuclideanSpace.single] at h0
  have hx1_ne : x₀ 1 ≠ a := by
    intro h
    have h1 := congrArg (fun v : F ↦ v 1) h
    simp [x₀, a, EuclideanSpace.single] at h1
  have hη_ne : ∀ (i : Fin 2) (n : ℕ) (w : RadAgentSpace 2 2), η i n w ≠ 0 := fun i n w ↦
    radAgentNoise_ne_zero 2 2 i n w (by norm_num)
  have hη_sq : ∀ (i : Fin 2) (n : ℕ) (w : RadAgentSpace 2 2), ‖η i n w‖ ^ 2 = 2 :=
    fun i n w ↦ by simpa only [Nat.cast_ofNat] using norm_sq_radAgentNoise 2 2 i n w
  have hflow : IsSystemGradientFlow 𝓘(ℝ, F) a x_det := witness_det_gradientFlow
  have hpl : HasRiemannianPL 𝓘(ℝ, F) (nodeLoss a) 0 (2 * 1) := by
    simpa only [mul_one] using hasRiemannianPL_nodeLoss_innerProductSpace a
  have hmain := trajectory_irrelevance (P := radAgentProb 2 2) (ℱ := radAgentFiltration 2 2)
    (x₀ := fun i _ ↦ x₀ i)
    (ξ := fun i n w y ↦ (NormedSpace.fromTangentSpace y).symm (η i n w))
    (σ := Real.sqrt (2 : ℝ)) 𝓘(ℝ, F) hflow
    (hasRiemannianLipschitzGrad_nodeLoss_innerProductSpace a) hpl
    isRobbinsMonroStepSize_one_div_succ (fun _ ↦ memLp_const _)
    witness_stoch_martingaleNoise witness_stoch_condExp_var
  exact ⟨hx0_ne, hx1_ne, hη_ne, hη_sq, hflow, hmain.1, hmain.2⟩

end TrajectoryIrrelevanceMain

end Papers.arxiv_2602_18450

end
