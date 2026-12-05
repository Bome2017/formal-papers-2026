module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshed Gal, Eldad Haber, Uri Ascher,
   "Score-Based Stabilization for Time-Dependent Problems", arXiv:2607.25119 (v1),
   https://arxiv.org/abs/2607.25119v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25119.CircleEnergies
public import Papers.arxiv_2607_25119.ManifoldStability

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# End-to-End Manifold Stability and Phase-Drift Separation on the Unit Circle

Concrete instantiations of the score-stabilized time-integration theory of `arXiv:2607.25119v1` on
the planar harmonic-oscillator manifold `unitCircleManifold` in `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms. Uniting `ManifoldContraction` and `ManifoldStability` with `CircleModel` and
`CircleEnergies`, this module establishes:

1. **Order-of-accuracy preservation**: closed-ball invariance and `(1 + (9 / 2) η)^K`-Lipschitz
   stability of `(scoreStep circleScore η)^[K]`, preserving the second-order `O(h²)` local accuracy
   of `circleEulerStep` relative to `circleFlow`.
2. **One-step numerical distance bound**: `dist(G_h x, M) ≤ √(1 + h²) ε + h²` when `dist(x, M) ≤ ε`.
3. **Manifold contraction**: global `3`-smooth contraction for `circleGlobalEnergy` and
   convex-domain `(9 / 2)`-smooth contraction for `circlePotential` and `circleScore`.
4. **Uniform-in-time manifold stability**: parametric and concrete numerical stability bounds
   (`h = 1 / 10`, `ε = 1 / 8`, `η = 2 / 9`, `K = 16` for `circleScore`; `h = 1 / 10`, `ε = 1 / 4`,
   `η = 1 / 3`, `K = 64` for `circleGlobalEnergy`), plus single-step (`K = 1`, `η = 1 / 2`)
   stabilization contrasted against outward spiral divergence of uncorrected forward Euler.
5. **Trajectory accuracy versus manifold distance**: polar phase representation `j * arctan h`
   (`arctan h < h` for `h > 0`), showing that score-stabilized iterates remain uniformly close to
   `unitCircleManifold` for all `j : ℕ` while angular phase drift forces `‖u_j - Φ_{j h}(u_0)‖ ≥ 1`
   infinitely often.

## Main declarations

* `Papers.arxiv_2607_25119.unitCircleManifold_subset_interior_closedBall`,
  `Papers.arxiv_2607_25119.mapsTo_scoreStep_circleScore_closedBall`,
  `Papers.arxiv_2607_25119.circle_scoreStep_preserves_accuracy`,
  `Papers.arxiv_2607_25119.circle_iterate_scoreStep_preserves_order_two`:
  closed-ball invariance and second-order local accuracy preservation on `unitCircleManifold`.
* `Papers.arxiv_2607_25119.constraintResidual_circleEulerStep_le`,
  `Papers.arxiv_2607_25119.circleGlobalEnergy_contracts_to_unitCircle`,
  `Papers.arxiv_2607_25119.circlePotential_contracts_to_unitCircle`,
  `Papers.arxiv_2607_25119.circleScore_contracts_to_unitCircle`:
  one-step Euler residual growth and iterated contraction toward `unitCircleManifold`.
* `Papers.arxiv_2607_25119.circle_conditional_manifold_stability_global`,
  `Papers.arxiv_2607_25119.circle_conditional_manifold_stability_potential`,
  `Papers.arxiv_2607_25119.circlePotential_concrete_manifold_stability`,
  `Papers.arxiv_2607_25119.circleGlobalEnergy_concrete_manifold_stability`,
  `Papers.arxiv_2607_25119.circleSingleStep_stabilizes_vs_euler_diverges`:
  parametric and concrete uniform-in-time manifold stability on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2607_25119.twoStageIter_scoreStep_circleScore_eq_norm_smul_circleFlow`,
  `Papers.arxiv_2607_25119.arctan_lt_self_of_pos`,
  `Papers.arxiv_2607_25119.circle_stability_with_phase_drift`,
  `Papers.arxiv_2607_25119.circleInit_concrete_stability_and_phase_drift`:
  discrete phase `j * arctan h` and separation between uniform manifold proximity and long-time
  pointwise trajectory tracking.

## Source correspondence

Read against `main.tex` (`arXiv:2607.25119v1`):

* `\label{sec:simple-example}`: `circleSingleStep_stabilizes_vs_euler_diverges`,
  `circleScore_contracts_to_unitCircle`.
* `\label{sec:math_analysis}` and Appendix A: `unitCircleManifold_subset_interior_closedBall`,
  `mapsTo_scoreStep_circleScore_closedBall`, `lipschitzOnWith_iterate_scoreStep_circleScore`,
  `circle_scoreStep_preserves_accuracy`, `norm_iterate_scoreStep_circleEulerStep_sub_circleFlow_le`,
  `circle_iterate_scoreStep_preserves_order_two`, `constraintResidual_circleEulerStep_le`,
  `constraintResidual_provisionalState_circleEulerStep_le`,
  `circleGlobalEnergy_contracts_to_unitCircle`, `circlePotential_contracts_to_unitCircle`,
  `iterate_scoreStep_circleScore`, `circle_conditional_manifold_stability_global`,
  `circle_conditional_manifold_stability_potential`, `circlePotential_concrete_manifold_stability`,
  `circleGlobalEnergy_concrete_manifold_stability`.
* Appendix A, *Remark on Trajectory Accuracy vs. Manifold Distance*:
  `exists_nonneg_smul_iterate_scoreStep_circleScore`,
  `twoStageIter_scoreStep_circleScore_eq_norm_smul_circleFlow`, `arctan_lt_self_of_pos`,
  `circle_stability_with_phase_drift`, `circleInit_concrete_stability_and_phase_drift`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_25119

open Filter Metric Set Topology
open scoped Gradient NNReal RealInnerProductSpace

/-! ### Order-of-accuracy preservation on the unit circle -/

/-- The unit circle `unitCircleManifold` lies in the open ball of radius `√(7 / 4)` and hence in the
topological interior of `Metric.closedBall 0 (√(7 / 4))`. -/
theorem unitCircleManifold_subset_interior_closedBall :
    unitCircleManifold ⊆
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) := by
  have h1 : (1 : ℝ) < Real.sqrt (7 / 4) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  intro u hu
  apply Metric.ball_subset_interior_closedBall
  rw [Metric.mem_ball, dist_zero_right, mem_unitCircleManifold_iff_norm.mp hu]; exact h1

private lemma one_sub_mul_norm_sq_sub_one_nonneg {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) :
    0 ≤ 1 - η * (‖x‖ ^ 2 - 1) := by
  rw [mem_closedBall_zero_iff] at hx
  have hx2 := (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (Real.sq_sqrt (by norm_num))
  nlinarith

/-- For `0 ≤ η ≤ 2 / 9`, a single forward-Euler step along `circleScore` maps
`Metric.closedBall 0 (√(7 / 4))` into itself. -/
theorem mapsTo_scoreStep_circleScore_closedBall {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9) :
    Set.MapsTo (scoreStep circleScore η)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) := by
  intro x hx
  have hscale_nonneg := one_sub_mul_norm_sq_sub_one_nonneg hη0 hη hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [scoreStep_circleScore, gradDescentStep_circlePotential, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hscale_nonneg]
  rcases le_or_gt 1 (‖x‖ ^ 2) with hge | hlt
  · exact (mul_le_mul_of_nonneg_right (by nlinarith : 1 - η * (‖x‖ ^ 2 - 1) ≤ 1)
      (norm_nonneg x)).trans (by simpa using hx)
  · have hx_le_one : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
    have h11_9 : (11 / 9 : ℝ) ≤ Real.sqrt (7 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 9)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hscale_le : 1 - η * (‖x‖ ^ 2 - 1) ≤ 11 / 9 := by nlinarith [sq_nonneg ‖x‖]
    exact (mul_le_mul hscale_le hx_le_one (norm_nonneg x) (by norm_num)).trans (by linarith)

/-- For `0 ≤ η ≤ 2 / 9`, `(scoreStep circleScore η)^[K]` is `((1 + ‖η‖₊ * (9 / 2)) ^ K)`-Lipschitz
on `Metric.closedBall 0 (√(7 / 4))`. -/
theorem lipschitzOnWith_iterate_scoreStep_circleScore {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9)
    (K : ℕ) :
    LipschitzOnWith ((1 + ‖η‖₊ * (9 / 2 : ℝ≥0)) ^ K) (scoreStep circleScore η)^[K]
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) :=
  lipschitzOnWith_iterate_scoreStep η K lipschitzOnWith_circleScore
    (mapsTo_scoreStep_circleScore_closedBall hη0 hη)

private lemma coe_circleScore_lip_pow {η : ℝ} (hη0 : 0 ≤ η) (K : ℕ) :
    (((1 + ‖η‖₊ * (9 / 2 : ℝ≥0)) ^ K : ℝ≥0) : ℝ) = (1 + (9 / 2) * η) ^ K := by
  push_cast; rw [Real.norm_of_nonneg hη0, mul_comm η (9 / 2)]

/-- For `0 ≤ η ≤ 2 / 9`, `u_exact ∈ unitCircleManifold`, `0 ≤ C`, and `1 ≤ p`, `K` radial score
steps preserve any `C * h ^ p` provisional accuracy bound for sufficiently small `h > 0`. -/
theorem circle_scoreStep_preserves_accuracy {η C : ℝ} {p : ℕ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9)
    (K : ℕ) {u_exact : EuclideanSpace ℝ (Fin 2)} (hu_mem : u_exact ∈ unitCircleManifold)
    (hC : 0 ≤ C) (hp : 1 ≤ p) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ u_hat : EuclideanSpace ℝ (Fin 2),
      ‖u_hat - u_exact‖ ≤ C * h ^ p →
        ‖(scoreStep circleScore η)^[K] u_hat - u_exact‖ ≤ (1 + (9 / 2) * η) ^ K * C * h ^ p := by
  obtain ⟨h₀, hh₀, hbound⟩ := iterate_scoreStep_preserves_accuracy η K hu_mem
    unitCircleManifold_subset_interior_closedBall (fun _ hu ↦ circleScore_eq_zero_of_mem hu)
    lipschitzOnWith_circleScore (mapsTo_scoreStep_circleScore_closedBall hη0 hη) hC hp
  exact ⟨h₀, hh₀, fun h hh u_hat herr ↦ by
    simpa only [coe_circleScore_lip_pow hη0 K] using hbound h hh u_hat herr⟩

/-- Explicit second-order accuracy bound for `(scoreStep circleScore η)^[K] (circleEulerStep h u₀)`
relative to `circleFlow h u₀` whenever `|h| ≤ √(3 / 4)` and `0 ≤ η ≤ 2 / 9`. -/
theorem norm_iterate_scoreStep_circleEulerStep_sub_circleFlow_le {η h : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 2 / 9) (hh : |h| ≤ Real.sqrt (3 / 4)) (K : ℕ)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ unitCircleManifold) :
    ‖(scoreStep circleScore η)^[K] (circleEulerStep h u₀) - circleFlow h u₀‖ ≤
      (1 + (9 / 2) * η) ^ K * h ^ 2 := by
  have hu_flow := circleFlow_mem_unitCircleManifold hu₀ h
  have hflow_ball := interior_subset (unitCircleManifold_subset_interior_closedBall hu_flow)
  have hh_sq : h ^ 2 ≤ 3 / 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg h) hh 2).trans_eq (Real.sq_sqrt (by norm_num))
  have heuler_ball : circleEulerStep h u₀ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4)) := by
    rw [mem_closedBall_zero_iff, norm_circleEulerStep, mem_unitCircleManifold_iff_norm.mp hu₀,
      mul_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have herr : ‖circleEulerStep h u₀ - circleFlow h u₀‖ ≤ 1 * h ^ 2 := by
    simpa only [one_mul] using norm_circleEulerStep_sub_circleFlow_le_of_mem hu₀ h
  have hacc := score_correction_preserves_accuracy_on hu_flow hflow_ball heuler_ball
    (lipschitzOnWith_iterate_scoreStep_circleScore hη0 hη K)
    (fun _ hu ↦ iterate_scoreStep_eq_self_of_mem η K
      (fun _ hv ↦ circleScore_eq_zero_of_mem hv) hu) herr
  simpa only [coe_circleScore_lip_pow hη0 K, mul_one] using hacc

/-- Small-step second-order accuracy preservation on `unitCircleManifold`: for `0 ≤ η ≤ 2 / 9`,
`K : ℕ`, and `u₀ ∈ unitCircleManifold`, there exists `h₀ > 0` such that for all `0 < h ≤ h₀`,
`‖(scoreStep circleScore η)^[K] (circleEulerStep h u₀) - circleFlow h u₀‖ ≤ (1 + (9 / 2) η)^K h²`.
-/
theorem circle_iterate_scoreStep_preserves_order_two {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9)
    (K : ℕ) {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ unitCircleManifold) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀,
      ‖(scoreStep circleScore η)^[K] (circleEulerStep h u₀) - circleFlow h u₀‖ ≤
        (1 + (9 / 2) * η) ^ K * h ^ 2 :=
  ⟨Real.sqrt (3 / 4), Real.sqrt_pos.mpr (by norm_num), fun _ hh ↦
    norm_iterate_scoreStep_circleEulerStep_sub_circleFlow_le hη0 hη
      (by rw [abs_of_pos hh.1]; exact hh.2) K hu₀⟩

/-! ### One-step forward-Euler manifold distance bound on the unit circle -/

/-- Whenever `constraintResidual unitCircleManifold x ≤ ε`, one forward-Euler step
`circleEulerStep h x` satisfies `constraintResidual unitCircleManifold (G_h x) ≤ √(1 + h²) ε + h²`.
-/
theorem constraintResidual_circleEulerStep_le (h : ℝ) {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : constraintResidual unitCircleManifold x ≤ ε) :
    constraintResidual unitCircleManifold (circleEulerStep h x) ≤
      Real.sqrt (1 + h ^ 2) * ε + h ^ 2 := by
  have hstep := constraintResidual_numericalStep_le unitCircleManifold_nonempty
    (U := Set.univ) (G_h := circleEulerStep h) (Φ_h := circleFlow h)
    (L_h := (Real.sqrt (1 + h ^ 2)).toNNReal) (C := 1) (q := 2)
    (fun u hu ↦ by simpa only [one_mul] using norm_circleEulerStep_sub_circleFlow_le_of_mem hu h)
    (lipschitzOnWith_circleEulerStep h Set.univ)
    (mapsTo_circleFlow_unitCircleManifold h) (subset_univ _) hx
  rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _), one_mul] at hstep

/-- Provisional-state manifold distance bound at step `j` of a two-stage scheme driven by
`circleEulerStep h` on `unitCircleManifold`. -/
theorem constraintResidual_provisionalState_circleEulerStep_le (h : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2)} {j : ℕ}
    (hj : constraintResidual unitCircleManifold (twoStageIter (circleEulerStep h) R u₀ j) ≤ ε) :
    constraintResidual unitCircleManifold (provisionalState (circleEulerStep h) R u₀ j) ≤
      Real.sqrt (1 + h ^ 2) * ε + h ^ 2 := by
  rw [provisionalState_apply]; exact constraintResidual_circleEulerStep_le h hj

/-! ### Score-based manifold contraction on the unit circle -/

/-- Gradient stabilization on `circleGlobalEnergy` (`c_- = 1/18`, `c_+ = 1/2`, `L = 3`, `μ = 1/9`,
`E_max = 1/16`) preserves the sublevel basin, decays energy by `(1 - (1 / 9) η)^K`, and contracts
manifold distance for `0 < η ≤ 1 / 3`. -/
theorem circleGlobalEnergy_contracts_to_unitCircle {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 3)
    (K : ℕ) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ energyBasin circleGlobalEnergy (1 / 16)) :
    gradStabilizer circleGlobalEnergy η K u ∈ energyBasin circleGlobalEnergy (1 / 16) ∧
      circleGlobalEnergy (gradStabilizer circleGlobalEnergy η K u) ≤
        (1 - (1 / 9) * η) ^ K * circleGlobalEnergy u ∧
      constraintResidual unitCircleManifold (gradStabilizer circleGlobalEnergy η K u) ≤
        contractionFactor (1 / 18) (1 / 2) (1 / 9) η K *
          constraintResidual unitCircleManifold u :=
  score_stabilization_contracts_to_manifold (K := K) circleGlobalEnergy_nonneg
    (fun _ ↦ circleGlobalEnergy_eq_zero_iff)
    (fun _ hv ↦ gradient_circleGlobalEnergy_eq_zero_of_mem hv) (by norm_num) (by norm_num)
    (fun v _ ↦ circleGlobalEnergy_ge_constraintResidual_sq v)
    (fun v _ ↦ circleGlobalEnergy_le_constraintResidual_sq v)
    hasLipschitzGrad_circleGlobalEnergy hη_pos hη_le
    (fun _ hv ↦ pl_inequality_circleGlobalEnergy hv) hu

/-- Convex-domain gradient stabilization on `circlePotential` over `Metric.closedBall 0 (√(7 / 4))`
(`c_- = 9/16`, `c_+ = 2`, `L = 9/2`, `μ = 1/2`, `E_max = 9/64`) preserves the sublevel basin,
decays energy by `(1 - (1 / 2) η)^K`, and contracts manifold distance for `0 < η ≤ 2 / 9`. -/
theorem circlePotential_contracts_to_unitCircle {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 2 / 9)
    (K : ℕ) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ energyBasin circlePotential (9 / 64)) :
    gradStabilizer circlePotential η K u ∈ energyBasin circlePotential (9 / 64) ∧
      circlePotential (gradStabilizer circlePotential η K u) ≤
        (1 - (1 / 2) * η) ^ K * circlePotential u ∧
      constraintResidual unitCircleManifold (gradStabilizer circlePotential η K u) ≤
        contractionFactor (9 / 16) 2 (1 / 2) η K *
          constraintResidual unitCircleManifold u := by
  have hη_L : η ≤ 1 / ((9 / 2 : ℝ≥0) : ℝ) := by push_cast; linarith
  exact score_stabilization_contracts_on_convex (K := K)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4)))
    subset_closedBall_energyBasin_circlePotential circlePotential_nonneg
    (fun _ ↦ circlePotential_eq_zero_iff)
    (fun _ hv ↦ gradient_circlePotential_eq_zero_of_mem hv) (by norm_num) (by norm_num)
    (fun _ hv ↦ circlePotential_ge_constraintResidual_sq hv)
    (fun _ hv ↦ circlePotential_le_constraintResidual_sq hv)
    (fun x _ ↦ by rw [gradient_circlePotential]; exact hasGradientAt_circlePotential x)
    lipschitzOnWith_gradient_circlePotential
    (mapsTo_gradDescentStep_circlePotential_closedBall hη_pos.le hη_le)
    hη_pos hη_L (fun _ hv ↦ pl_inequality_circlePotential hv) hu

/-- Exact equivalence `(scoreStep circleScore η)^[K] x = gradStabilizer circlePotential η K x`
between `K` forward-Euler radial score steps and `K` gradient-descent steps on `circlePotential`. -/
theorem iterate_scoreStep_circleScore (η : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (scoreStep circleScore η)^[K] x = gradStabilizer circlePotential η K x := by
  have hfun : circleScore = fun u ↦ -∇ circlePotential u := funext circleScore_eq_neg_gradient
  rw [hfun, iterate_scoreStep_neg_gradient]

/-- For `0 < η ≤ 2 / 9` and `u ∈ energyBasin circlePotential (9 / 64)`, `(scoreStep circleScore
η)^[K] u` stays in the basin, contracts `circlePotential` by `(1 - (1 / 2) η)^K`, and contracts
manifold distance by `contractionFactor (9 / 16) 2 (1 / 2) η K`. -/
theorem circleScore_contracts_to_unitCircle {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 2 / 9)
    (K : ℕ) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ energyBasin circlePotential (9 / 64)) :
    (scoreStep circleScore η)^[K] u ∈ energyBasin circlePotential (9 / 64) ∧
      circlePotential ((scoreStep circleScore η)^[K] u) ≤
        (1 - (1 / 2) * η) ^ K * circlePotential u ∧
      constraintResidual unitCircleManifold ((scoreStep circleScore η)^[K] u) ≤
        contractionFactor (9 / 16) 2 (1 / 2) η K *
          constraintResidual unitCircleManifold u := by
  rw [iterate_scoreStep_circleScore]
  exact circlePotential_contracts_to_unitCircle hη_pos hη_le K hu

/-! ### Conditional manifold stability and concrete joint inhabitation on the unit circle -/

/-- Conditional manifold stability on `unitCircleManifold` under `circleGlobalEnergy`: whenever
`0 < η ≤ 1 / 3`, `0 < ε`, `√(1 + h²) * ε + h² ≤ √2 / 4`, and
`contractionFactor (1 / 18) (1 / 2) (1 / 9) η K * (√(1 + h²) * ε + h²) ≤ ε`, every iterate stays
within distance `ε` of `unitCircleManifold` uniformly in `j : ℕ`. -/
theorem circle_conditional_manifold_stability_global {η h ε : ℝ} {K : ℕ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 3) (hε : 0 < ε)
    (hbasin : Real.sqrt (1 + h ^ 2) * ε + h ^ 2 ≤ Real.sqrt 2 / 4)
    (hcontract : contractionFactor (1 / 18) (1 / 2) (1 / 9) η K *
      (Real.sqrt (1 + h ^ 2) * ε + h ^ 2) ≤ ε)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : constraintResidual unitCircleManifold u₀ ≤ ε)
    (j : ℕ) :
    constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep h) (gradStabilizer circleGlobalEnergy η K) u₀ j) ≤ ε := by
  have hcontract' : contractionFactor (1 / 18) (1 / 2) (1 / 9) η K *
      (((Real.sqrt (1 + h ^ 2)).toNNReal : ℝ) * ε + 1 * h ^ 2) ≤ ε := by
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _), one_mul]
  exact conditional_manifold_stability_of_flow unitCircleManifold_nonempty
    circleGlobalEnergy_nonneg (fun _ ↦ circleGlobalEnergy_eq_zero_iff)
    (fun _ hv ↦ gradient_circleGlobalEnergy_eq_zero_of_mem hv) (by norm_num) (by norm_num)
    (fun v _ ↦ circleGlobalEnergy_ge_constraintResidual_sq v)
    (fun v _ ↦ circleGlobalEnergy_le_constraintResidual_sq v)
    hasLipschitzGrad_circleGlobalEnergy hη_pos hη_le
    (fun _ hv ↦ pl_inequality_circleGlobalEnergy hv) hε
    (fun u hu ↦ by simpa only [one_mul] using norm_circleEulerStep_sub_circleFlow_le_of_mem hu h)
    (lipschitzOnWith_circleEulerStep h Set.univ) (mapsTo_circleFlow_unitCircleManifold h)
    (subset_univ _) (fun _ hv ↦ mem_energyBasin_circleGlobalEnergy_of_constraintResidual_le
      ((constraintResidual_circleEulerStep_le h hv).trans hbasin)) hcontract' hu₀ j

/-- Conditional manifold stability on `unitCircleManifold` under `(scoreStep circleScore η)^[K]`:
whenever `0 < η ≤ 2 / 9`, `0 < ε`, `√(1 + h²) * ε + h² ≤ 1 / 4`, and
`contractionFactor (9 / 16) 2 (1 / 2) η K * (√(1 + h²) * ε + h²) ≤ ε`, every iterate stays within
distance `ε` of `unitCircleManifold` uniformly over all `j : ℕ`. -/
theorem circle_conditional_manifold_stability_potential {η h ε : ℝ} {K : ℕ}
    (hη_pos : 0 < η) (hη_le : η ≤ 2 / 9) (hε : 0 < ε)
    (hbasin : Real.sqrt (1 + h ^ 2) * ε + h ^ 2 ≤ 1 / 4)
    (hcontract : contractionFactor (9 / 16) 2 (1 / 2) η K *
      (Real.sqrt (1 + h ^ 2) * ε + h ^ 2) ≤ ε)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : constraintResidual unitCircleManifold u₀ ≤ ε)
    (j : ℕ) :
    constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep h) ((scoreStep circleScore η)^[K]) u₀ j) ≤ ε := by
  rw [show (scoreStep circleScore η)^[K] = gradStabilizer circlePotential η K from
    funext (iterate_scoreStep_circleScore η K)]
  have hη_L : η ≤ 1 / ((9 / 2 : ℝ≥0) : ℝ) := by push_cast; linarith
  have hcontract' : contractionFactor (9 / 16) 2 (1 / 2) η K *
      (((Real.sqrt (1 + h ^ 2)).toNNReal : ℝ) * ε + 1 * h ^ 2) ≤ ε := by
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _), one_mul]
  exact conditional_manifold_stability_on_convex unitCircleManifold_nonempty
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4)))
    subset_closedBall_energyBasin_circlePotential circlePotential_nonneg
    (fun _ ↦ circlePotential_eq_zero_iff)
    (fun _ hv ↦ gradient_circlePotential_eq_zero_of_mem hv) (by norm_num) (by norm_num)
    (fun _ hv ↦ circlePotential_ge_constraintResidual_sq hv)
    (fun _ hv ↦ circlePotential_le_constraintResidual_sq hv)
    (fun x _ ↦ by rw [gradient_circlePotential]; exact hasGradientAt_circlePotential x)
    lipschitzOnWith_gradient_circlePotential
    (mapsTo_gradDescentStep_circlePotential_closedBall hη_pos.le hη_le)
    hη_pos hη_L (fun _ hv ↦ pl_inequality_circlePotential hv) hε
    (fun u hu ↦ by simpa only [one_mul] using norm_circleEulerStep_sub_circleFlow_le_of_mem hu h)
    (lipschitzOnWith_circleEulerStep h Set.univ) (mapsTo_circleFlow_unitCircleManifold h)
    (subset_univ _) (fun _ hv ↦ mem_energyBasin_circlePotential_of_constraintResidual_le
      ((constraintResidual_circleEulerStep_le h hv).trans hbasin)) hcontract' hu₀ j

private lemma sqrt_one_add_tenth_sq_le : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) ≤ 21 / 20 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 20)]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma concrete_potential_bounds :
    Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) * (1 / 8) + (1 / 10) ^ 2 ≤ 1 / 4 ∧
      contractionFactor (9 / 16) 2 (1 / 2) (2 / 9) 16 *
        (Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) * (1 / 8) + (1 / 10) ^ 2) ≤ 1 / 8 := by
  have hpred : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) * (1 / 8) + (1 / 10) ^ 2 ≤ 113 / 800 := by
    linarith [sqrt_one_add_tenth_sq_le]
  have hsqrt : Real.sqrt ((2 : ℝ) / (9 / 16)) ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) / (9 / 16) ≤ 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hrpow : (1 - (1 / 2 : ℝ) * (2 / 9)) ^ (((16 : ℕ) : ℝ) / 2) = (8 / 9 : ℝ) ^ (8 : ℕ) := by
    rw [show (1 - (1 / 2 : ℝ) * (2 / 9)) = 8 / 9 by norm_num,
      show ((16 : ℕ) : ℝ) / 2 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hfactor : contractionFactor (9 / 16) 2 (1 / 2) (2 / 9) 16 ≤ 4 / 5 := by
    rw [contractionFactor_def, hrpow]
    exact (mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans (by norm_num)
  have hmul := mul_le_mul hfactor hpred (by positivity) (by norm_num)
  exact ⟨hpred.trans (by norm_num), by linarith⟩

/-- Uniform-in-time manifold stability on `unitCircleManifold` at concrete step parameters
`h = 1 / 10`, `ε = 1 / 8`, `η = 2 / 9`, and `K = 16` under `(scoreStep circleScore (2 / 9))^[16]`.
-/
theorem circlePotential_concrete_manifold_stability {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : constraintResidual unitCircleManifold u₀ ≤ 1 / 8) (j : ℕ) :
    constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep (1 / 10))
        ((scoreStep circleScore (2 / 9))^[16]) u₀ j) ≤ 1 / 8 :=
  circle_conditional_manifold_stability_potential (by norm_num) (by norm_num) (by norm_num)
    concrete_potential_bounds.1 concrete_potential_bounds.2 hu₀ j

/-- Uniform-in-time manifold stability on `unitCircleManifold` at concrete step parameters
`h = 1 / 10`, `ε = 1 / 4`, `η = 1 / 3`, and `K = 64` under `gradStabilizer circleGlobalEnergy`. -/
theorem circleGlobalEnergy_concrete_manifold_stability {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : constraintResidual unitCircleManifold u₀ ≤ 1 / 4) (j : ℕ) :
    constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep (1 / 10))
        (gradStabilizer circleGlobalEnergy (1 / 3) 64) u₀ j) ≤ 1 / 4 := by
  have hpred : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) * (1 / 4) + (1 / 10) ^ 2 ≤ 109 / 400 := by
    linarith [sqrt_one_add_tenth_sq_le]
  have hs2 : (109 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 109 / 100)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_ratio : Real.sqrt ((1 / 2 : ℝ) / (1 / 18)) = 3 := by
    rw [show (1 / 2 : ℝ) / (1 / 18) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow : (1 - (1 / 9 : ℝ) * (1 / 3)) ^ (((64 : ℕ) : ℝ) / 2) = (26 / 27 : ℝ) ^ (32 : ℕ) := by
    rw [show (1 - (1 / 9 : ℝ) * (1 / 3)) = 26 / 27 by norm_num,
      show ((64 : ℕ) : ℝ) / 2 = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hfactor : contractionFactor (1 / 18) (1 / 2) (1 / 9) (1 / 3) 64 ≤ 9 / 10 := by
    rw [contractionFactor_def, hsqrt_ratio, hrpow]; norm_num
  have hmul := mul_le_mul hfactor hpred (by positivity) (by norm_num)
  exact circle_conditional_manifold_stability_global (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hu₀ j

/-- Single-step (`K = 1`, `η = 1 / 2`) radial score stabilization versus forward-Euler spiral
divergence: for `0 < h ≤ 1 / 2` and `u₀ ∈ unitCircleManifold`, one score step per Euler step bounds
`constraintResidual unitCircleManifold` by `h ^ 4` for all `j : ℕ`, whereas uncorrected forward
Euler iterates `(circleEulerStep h)^[j] u₀` diverge in manifold distance to `+∞`. -/
theorem circleSingleStep_stabilizes_vs_euler_diverges {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 2)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ unitCircleManifold) :
    (∀ j : ℕ, constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep h) (scoreStep circleScore (1 / 2)) u₀ j) ≤ h ^ 4) ∧
      Tendsto (fun j : ℕ ↦ constraintResidual unitCircleManifold ((circleEulerStep h)^[j] u₀))
        atTop atTop := by
  refine ⟨fun j ↦ ?_, tendsto_constraintResidual_iterate_circleEulerStep hh_pos hu₀⟩
  have hinv : ∀ m : ℕ,
      1 - h ^ 4 ≤ ‖twoStageIter (circleEulerStep h) (scoreStep circleScore (1 / 2)) u₀ m‖ ^ 2 ∧
        ‖twoStageIter (circleEulerStep h) (scoreStep circleScore (1 / 2)) u₀ m‖ ^ 2 ≤ 1 := by
    intro m; induction m with
    | zero =>
      rw [twoStageIter_zero, mem_unitCircleManifold_iff.mp hu₀]
      exact ⟨by linarith [pow_nonneg hh_pos.le 4], le_rfl⟩
    | succ k ih =>
      rw [twoStageIter_succ]
      set u := twoStageIter (circleEulerStep h) (scoreStep circleScore (1 / 2)) u₀ k
      set w := circleEulerStep h u
      have hq_eq : ‖w‖ ^ 2 = (1 + h ^ 2) * ‖u‖ ^ 2 := by
        rw [norm_circleEulerStep, mul_pow, Real.sq_sqrt (by positivity)]
      set q : ℝ := ‖w‖ ^ 2
      have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
      have hq_ge : 1 ≤ q := by
        have hh4 : h ^ 4 ≤ 1 / 16 := by nlinarith
        have hprod : 1 ≤ (1 + h ^ 2) * (1 - h ^ 4) := by
          nlinarith [show (1 + h ^ 2) * (1 - h ^ 4) - 1 = h ^ 2 * (1 - h ^ 2 - h ^ 4) by ring]
        exact hprod.trans (hq_eq ▸ mul_le_mul_of_nonneg_left ih.1 (by positivity))
      have hq_le : q ≤ 1 + h ^ 2 := by
        rw [hq_eq]; exact (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (mul_one _)
      have hnext_sq : ‖scoreStep circleScore (1 / 2) w‖ ^ 2 =
          1 - (1 / 4) * (q - 1) ^ 2 * (4 - q) := by
        rw [scoreStep_circleScore, gradDescentStep_circlePotential, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        change (1 - 1 / 2 * (q - 1)) ^ 2 * q = 1 - 1 / 4 * (q - 1) ^ 2 * (4 - q); ring
      have hqm1_sq : (q - 1) ^ 2 ≤ h ^ 4 := by
        have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ q - 1) (by linarith : q - 1 ≤ h ^ 2) 2
        linarith [show (h ^ 2) ^ 2 = h ^ 4 by ring]
      rw [hnext_sq]
      exact ⟨by nlinarith [sq_nonneg (q - 1)], by nlinarith [sq_nonneg (q - 1)]⟩
  obtain ⟨hlo, hhi⟩ := hinv j
  set v := twoStageIter (circleEulerStep h) (scoreStep circleScore (1 / 2)) u₀ j
  have hv_le_one : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
  rw [constraintResidual_unitCircleManifold, abs_of_nonpos (by linarith)]
  nlinarith [norm_nonneg v]

/-! ### Trajectory accuracy versus manifold distance under angular phase drift -/

/-- Every `K`-fold radial score step `(scoreStep circleScore η)^[K]` (`0 ≤ η ≤ 2 / 9`) acts on
`Metric.closedBall 0 (√(7 / 4))` by nonnegative radial scaling. -/
theorem exists_nonneg_smul_iterate_scoreStep_circleScore {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / 9)
    (K : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (7 / 4))) :
    ∃ c : ℝ, 0 ≤ c ∧ (scoreStep circleScore η)^[K] x = c • x := by
  induction K with
  | zero => exact ⟨1, zero_le_one, (one_smul ℝ x).symm⟩
  | succ k ih =>
    obtain ⟨c, hc, hcx⟩ := ih
    have hy := (mapsTo_scoreStep_circleScore_closedBall hη0 hη).iterate k hx
    have hs := one_sub_mul_norm_sq_sub_one_nonneg hη0 hη hy
    refine ⟨(1 - η * (‖(scoreStep circleScore η)^[k] x‖ ^ 2 - 1)) * c, mul_nonneg hs hc, ?_⟩
    rw [Function.iterate_succ_apply', scoreStep_circleScore, gradDescentStep_circlePotential]
    nth_rw 2 [hcx]; rw [smul_smul]

private lemma twoStageIter_eq_norm_smul_circleFlow_of_radial {h : ℝ}
    {R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ unitCircleManifold)
    (hR : ∀ m : ℕ, ∃ c : ℝ, 0 ≤ c ∧ R (provisionalState (circleEulerStep h) R u₀ m) =
      c • provisionalState (circleEulerStep h) R u₀ m)
    (j : ℕ) :
    twoStageIter (circleEulerStep h) R u₀ j =
      ‖twoStageIter (circleEulerStep h) R u₀ j‖ • circleFlow ((j : ℝ) * Real.arctan h) u₀ := by
  have hu₀_norm : ‖u₀‖ = 1 := mem_unitCircleManifold_iff_norm.mp hu₀
  induction j with
  | zero => rw [twoStageIter_zero, Nat.cast_zero, zero_mul, circleFlow_zero, hu₀_norm, one_smul]
  | succ m ih =>
    obtain ⟨c, hc, hc_eq⟩ := hR m
    rw [twoStageIter_succ_eq_apply_provisionalState, hc_eq, provisionalState_apply]
    set u_m := twoStageIter (circleEulerStep h) R u₀ m
    have hw : circleEulerStep h u_m =
        (‖u_m‖ * Real.sqrt (1 + h ^ 2)) • circleFlow (((m + 1 : ℕ) : ℝ) * Real.arctan h) u₀ := by
      nth_rw 1 [ih]
      rw [circleEulerStep_smul, circleEulerStep_eq_smul_circleFlow, smul_smul, ← circleFlow_add,
        Nat.cast_add, Nat.cast_one,
        show Real.arctan h + (m : ℝ) * Real.arctan h = ((m : ℝ) + 1) * Real.arctan h by ring]
    rw [hw, smul_smul]
    have ha : 0 ≤ c * (‖u_m‖ * Real.sqrt (1 + h ^ 2)) :=
      mul_nonneg hc (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg ha, norm_circleFlow, hu₀_norm, mul_one]

/-- Polar representation of the score-stabilized forward-Euler trajectory on `unitCircleManifold`:
under the conditional stability bounds for `circlePotential`, every iterate `u_j` aligns with
`circleFlow ((j : ℝ) * Real.arctan h) u₀`, rotating by angle `arctan h` per step. -/
theorem twoStageIter_scoreStep_circleScore_eq_norm_smul_circleFlow {η h ε : ℝ} {K : ℕ}
    (hη_pos : 0 < η) (hη_le : η ≤ 2 / 9) (hε : 0 < ε)
    (hbasin : Real.sqrt (1 + h ^ 2) * ε + h ^ 2 ≤ 1 / 4)
    (hcontract : contractionFactor (9 / 16) 2 (1 / 2) η K *
      (Real.sqrt (1 + h ^ 2) * ε + h ^ 2) ≤ ε)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ unitCircleManifold) (j : ℕ) :
    twoStageIter (circleEulerStep h) ((scoreStep circleScore η)^[K]) u₀ j =
      ‖twoStageIter (circleEulerStep h) ((scoreStep circleScore η)^[K]) u₀ j‖ •
        circleFlow ((j : ℝ) * Real.arctan h) u₀ := by
  have hu₀_res : constraintResidual unitCircleManifold u₀ ≤ ε := by
    rw [constraintResidual_eq_zero_of_mem hu₀]; exact hε.le
  refine twoStageIter_eq_norm_smul_circleFlow_of_radial hu₀ (fun m ↦ ?_) j
  have hm_res := circle_conditional_manifold_stability_potential hη_pos hη_le hε hbasin hcontract
    hu₀_res m
  have hw_res := (constraintResidual_provisionalState_circleEulerStep_le h
    ((scoreStep circleScore η)^[K]) hm_res).trans hbasin
  exact exists_nonneg_smul_iterate_scoreStep_circleScore hη_pos.le hη_le K
    (subset_closedBall_energyBasin_circlePotential
      (mem_energyBasin_circlePotential_of_constraintResidual_le hw_res))

/-- Strict angular phase lag `Real.arctan h < h` of forward-Euler steps for every `0 < h`. -/
theorem arctan_lt_self_of_pos {h : ℝ} (hh : 0 < h) : Real.arctan h < h := by
  let g : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - 1 / (1 + t ^ 2)) t :=
    fun t ↦ (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
  have hdiff : Differentiable ℝ g := fun t ↦ (hderiv t).differentiableAt
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hderiv t).deriv, sub_pos]
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right 1 (sq_pos_of_pos ht))
  simpa [g] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh.le) hh

private lemma exists_step_cos_mul_nonpos {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi) (N : ℕ) :
    ∃ j ≥ N, Real.cos ((j : ℝ) * δ) ≤ 0 := by
  let a : ℝ := (2 * (N : ℝ) + 1 / 2) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := by positivity
  let j : ℕ := Nat.floor (a / δ) + 1
  have ha_lt : a < (j : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp (by
    dsimp only [j]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (a / δ))
  have hj_le : (j : ℝ) * δ ≤ a + δ := by
    have hmul := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ha_pos.le hδ_pos.le))
    dsimp only [j]; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
  have hN_lt_j : N ≤ j := by
    have h1 := mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg N)
    have h2 : (N : ℝ) * Real.pi ≤ a := by dsimp only [a]; nlinarith
    exact (Nat.cast_lt.mp (by nlinarith : (N : ℝ) < (j : ℝ))).le
  refine ⟨j, hN_lt_j, ?_⟩
  set θ : ℝ := (j : ℝ) * δ - (N : ℝ) * (2 * Real.pi)
  have hcos_eq : Real.cos ((j : ℝ) * δ) = Real.cos θ := by
    rw [← sub_add_cancel ((j : ℝ) * δ) ((N : ℝ) * (2 * Real.pi)), Real.cos_add_nat_mul_two_pi]
  have hθ_lo : -(Real.pi / 2) ≤ θ - Real.pi := by dsimp only [θ, a] at ha_lt ⊢; linarith
  have hθ_hi : θ - Real.pi ≤ Real.pi / 2 := by dsimp only [θ, a] at hj_le ⊢; linarith
  have hcos_shift : Real.cos θ = -Real.cos (θ - Real.pi) := by
    conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
  rw [hcos_eq, hcos_shift]
  linarith [Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, hθ_hi⟩]

/-- Separation between uniform manifold stability and long-time pointwise trajectory tracking: for
`0 < h ≤ Real.pi` satisfying the conditional stability bounds for `circlePotential` and
`u₀ ∈ unitCircleManifold`, the score-stabilized iterates stay within distance `ε` of
`unitCircleManifold` for all `j : ℕ`, while angular phase drift `h - arctan h > 0` forces
`1 ≤ ‖u_j - circleFlow (j * h) u₀‖` infinitely often. -/
theorem circle_stability_with_phase_drift {η h ε : ℝ} {K : ℕ}
    (hη_pos : 0 < η) (hη_le : η ≤ 2 / 9) (hh_pos : 0 < h) (hh_le : h ≤ Real.pi) (hε : 0 < ε)
    (hbasin : Real.sqrt (1 + h ^ 2) * ε + h ^ 2 ≤ 1 / 4)
    (hcontract : contractionFactor (9 / 16) 2 (1 / 2) η K *
      (Real.sqrt (1 + h ^ 2) * ε + h ^ 2) ≤ ε)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ ∈ unitCircleManifold) :
    (∀ j : ℕ, constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep h) ((scoreStep circleScore η)^[K]) u₀ j) ≤ ε) ∧
      (∀ N : ℕ, ∃ j ≥ N,
        1 ≤ ‖twoStageIter (circleEulerStep h) ((scoreStep circleScore η)^[K]) u₀ j -
          circleFlow ((j : ℝ) * h) u₀‖) := by
  have hu₀_res : constraintResidual unitCircleManifold u₀ ≤ ε := by
    rw [constraintResidual_eq_zero_of_mem hu₀]; exact hε.le
  refine ⟨circle_conditional_manifold_stability_potential hη_pos hη_le hε hbasin hcontract hu₀_res,
    fun N ↦ ?_⟩
  let δ : ℝ := h - Real.arctan h
  have hδ_pos : 0 < δ := sub_pos.mpr (arctan_lt_self_of_pos hh_pos)
  have hδ_le : δ ≤ Real.pi := by
    have harctan_pos : 0 < Real.arctan h := by simpa using Real.arctan_strictMono hh_pos
    dsimp only [δ]; linarith
  obtain ⟨j, hjN, hcos⟩ := exists_step_cos_mul_nonpos hδ_pos hδ_le N
  refine ⟨j, hjN, ?_⟩
  let u_j := twoStageIter (circleEulerStep h) ((scoreStep circleScore η)^[K]) u₀ j
  have hpolar : u_j = ‖u_j‖ • circleFlow ((j : ℝ) * Real.arctan h) u₀ :=
    twoStageIter_scoreStep_circleScore_eq_norm_smul_circleFlow hη_pos hη_le hε hbasin hcontract
      hu₀ j
  have hsplit_t : (j : ℝ) * h = (j : ℝ) * Real.arctan h + (j : ℝ) * δ := by dsimp only [δ]; ring
  have hiso : ‖u_j - circleFlow ((j : ℝ) * h) u₀‖ =
      ‖‖u_j‖ • u₀ - circleFlow ((j : ℝ) * δ) u₀‖ := by
    conv_lhs => rw [hpolar, ← circleFlow_smul, hsplit_t, circleFlow_add]
    exact norm_circleFlow_sub _ _ _
  have hlin : ‖u_j‖ • u₀ - circleFlow ((j : ℝ) * δ) u₀ =
      (‖u_j‖ - Real.cos ((j : ℝ) * δ)) • u₀ + (-Real.sin ((j : ℝ) * δ)) • circleGen u₀ := by
    rw [circleFlow_apply, sub_smul, neg_smul]; abel
  have hsq : ‖‖u_j‖ • u₀ - circleFlow ((j : ℝ) * δ) u₀‖ ^ 2 =
      ‖u_j‖ ^ 2 - 2 * ‖u_j‖ * Real.cos ((j : ℝ) * δ) + 1 := by
    rw [hlin, norm_smul_add_smul_circleGen_sq, mem_unitCircleManifold_iff.mp hu₀, mul_one]
    nlinarith [Real.cos_sq_add_sin_sq ((j : ℝ) * δ)]
  have hone_le_sq : 1 ^ 2 ≤ ‖u_j - circleFlow ((j : ℝ) * h) u₀‖ ^ 2 := by
    rw [hiso, hsq]
    nlinarith [sq_nonneg ‖u_j‖, mul_nonpos_of_nonneg_of_nonpos (norm_nonneg u_j) hcos]
  exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hone_le_sq

/-- Concrete separation between manifold distance and trajectory tracking at `h = 1 / 10`,
`η = 2 / 9`, `K = 16`, and `u₀ = circleInit`: the stabilized trajectory stays within `1 / 8` of
`unitCircleManifold` for every step `j : ℕ`, while deviating from `circleFlow (j * (1 / 10))
circleInit` by at least `1` infinitely often. -/
theorem circleInit_concrete_stability_and_phase_drift :
    (∀ j : ℕ, constraintResidual unitCircleManifold
      (twoStageIter (circleEulerStep (1 / 10))
        ((scoreStep circleScore (2 / 9))^[16]) circleInit j) ≤ 1 / 8) ∧
      (∀ N : ℕ, ∃ j ≥ N,
        1 ≤ ‖twoStageIter (circleEulerStep (1 / 10))
          ((scoreStep circleScore (2 / 9))^[16]) circleInit j -
            circleFlow ((j : ℝ) * (1 / 10)) circleInit‖) :=
  circle_stability_with_phase_drift (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.two_le_pi]) (by norm_num) concrete_potential_bounds.1
    concrete_potential_bounds.2 circleInit_mem_unitCircleManifold

end Papers.arxiv_2607_25119
