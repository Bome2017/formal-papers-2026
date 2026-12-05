/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Toan Nguyen, César A. Uribe,
   "Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded
   Sectional Curvature", arXiv:2603.17096, https://arxiv.org/abs/2603.17096v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17096.StochasticConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Non-Vacuity Witnesses for Decentralized Stochastic Riemannian Optimization

This module constructs concrete, non-degenerate witnesses establishing joint satisfiability of
every hypothesis of Theorems 1 and 2 (`stochastic_consensus_bound` and
`ergodic_global_optimality_gap_bound`) from Duc Toan Nguyen and César A. Uribe, *Intrinsic
Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded Sectional Curvature*
(`arXiv:2603.17096v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17096.euclideanSpace_drd_joint_witness`: constructs a complete
  end-to-end 3-agent DRD stochastic run on `M = EuclideanSpace ℝ (Fin 2)` over the closed unit
  ball `X = Metric.closedBall 0 1` (`D = 2`, `K_min = K_max = 0`) with symmetric connected doubly
  stochastic mixing matrix `W₃`, three distinct smooth geodesically convex quadratic objectives
  sharing global minimizer `x_star = 0 ∈ X`, a genuine stochastic gradient oracle on a 2-point
  uniform probability space with honest filtration (`σ = 1 / 8 > 0`, nonzero noise at `t = 1`,
  and genuine inter-agent spread at `t = 2`), proves all assumptions simultaneously, and applies
  both `stochastic_consensus_bound` and `ergodic_global_optimality_gap_bound`.
* `Papers.arxiv_2603_17096.curved_drd_parameters_witness`: verifies that in the genuinely
  curved regime `K_min = -1`, `K_max = 1`, `D = 1` with `W₃`, the curvature comparison constants
  strictly depart from their flat values (`C₁ > 1`, `0 < C₂ < 1`, `C₄ > 0`), the consensus step
  size satisfies `0 < s < 1 / 2`, and the contraction parameter satisfies `0 < ξ < 1`.

## Source correspondence

* Supports joint satisfiability of Assumptions 1–4 and Theorems 1–2 in
  `Papers.arxiv_2603_17096.Defs` and `Papers.arxiv_2603_17096.StochasticConvergence`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2603_17096

/-! ### 1. Euclidean 3-Agent Stochastic DRD Construction -/

section EuclideanWitnessHelpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev I2 : ModelWithCorners ℝ E2 E2 := 𝓘(ℝ, E2)
private noncomputable def e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def e1 : E2 := EuclideanSpace.single 1 (1 : ℝ)

private theorem norm_e0 : ‖e0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

private theorem norm_e1 : ‖e1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1

/-- Mixing matrix `W₃` on `Fin 3`: `1/2` on the diagonal and `1/4` off-diagonal. -/
private noncomputable def W3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 1 / 4

private theorem W3_network : IsConnectedDoublyStochasticNetwork W3 := by
  have hSymm : W3.IsSymm := by
    ext i j
    simp [W3, eq_comm]
  have hDS : W3 ∈ doublyStochastic ℝ (Fin 3) := by
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W3]
    · ext i
      fin_cases i <;> simp [W3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · ext j
      fin_cases j <;> simp [W3, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hDiag : ∀ i : Fin 3, 0 < W3 i i := by
    intro i
    fin_cases i <;> simp [W3]
  have hConn : W3.supportSimpleGraph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · refine SimpleGraph.Adj.reachable ?_
      fin_cases u <;> fin_cases v <;> simp_all [Matrix.supportSimpleGraph, W3]
  exact ⟨by norm_num, hSymm, hDS, hDiag, hConn⟩

private theorem W3_row_sum (i : Fin 3) : ∑ j : Fin 3, W3 i j = 1 :=
  sum_row_of_mem_doublyStochastic W3_network.doublyStochastic i

private theorem W3_nonneg (i j : Fin 3) : 0 ≤ W3 i j :=
  nonneg_of_mem_doublyStochastic W3_network.doublyStochastic

/-- Closed unit ball `X = closedBall 0 1 ⊆ ℝ²`. -/
private noncomputable def X2 : Set E2 := Metric.closedBall (0 : E2) 1

private theorem mem_X2_iff {x : E2} : x ∈ X2 ↔ ‖x‖ ≤ 1 := by
  simp [X2, Metric.mem_closedBall, dist_zero_right]

private theorem cutTime_E2 (p : E2) {v : TangentSpace I2 p} (hv : ‖v‖ = 1) :
    TauCeti.Manifold.cutTime I2 E2 p v = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hmin : dist p (TauCeti.Manifold.riemannianExp I2 E2 p ((r : ℝ) • v)) = (r : ℝ) := by
    rw [TauCeti.Manifold.riemannianExp_model_space, map_smul, dist_eq_norm, sub_add_cancel_left,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
    have hv' : ‖NormedSpace.fromTangentSpace p v‖ = 1 := by
      simpa [norm_tangentSpace_vectorSpace] using hv
    rw [hv', mul_one]
  simpa [ENNReal.ofReal_coe_nnreal] using
    TauCeti.Manifold.le_cutTime_of_dist_eq (I := I2) (M := E2) r.coe_nonneg hmin

private theorem injRadiusOn_X2 : injRadiusOn I2 E2 X2 = ⊤ := by
  rw [injRadiusOn_def]
  simp only [iInf_eq_top]
  intro x _
  rw [TauCeti.Manifold.injectivityRadiusAt_def]
  simp only [iInf_eq_top]
  exact fun v ↦ cutTime_E2 x (by simp)

private theorem normalRadius_X2 : normalRadius I2 E2 X2 2 = 3 := by
  rw [normalRadius_def, injRadiusOn_X2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  norm_num

private theorem logMap_X2_eq {x y : E2} (hx : x ∈ X2) (hy : y ∈ X2) :
    logMap I2 E2 X2 2 x y = (NormedSpace.fromTangentSpace x).symm (y - x) := by
  rw [logMap_def, normalBall_def, normalRadius_X2]
  have hdist : dist y x < 3 := by
    rw [dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ ≤ 1 + 1 := add_le_add (mem_X2_iff.mp hy) (mem_X2_iff.mp hx)
      _ < 3 := by norm_num
  exact TauCeti.Manifold.riemannianLog_ball_model_space (p := x) (q := y) (r := 3)
    (Metric.mem_ball.mpr hdist)

private theorem boundedCurvatureDomain_X2 : BoundedCurvatureDomain I2 E2 X2 0 0 2 where
  nonempty := ⟨0, mem_X2_iff.mpr (by simp)⟩
  geodConvex := by
    rw [isGeodesicallyConvexSet_iff]
    intro x hx y hy t ht
    rw [logMap_X2_eq hx hy, TauCeti.Manifold.riemannianExp_model_space, map_smul,
      (NormedSpace.fromTangentSpace x).apply_symm_apply]
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [mem_X2_iff, hcomb]
    calc ‖(1 - t) • x + t • y‖
        ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * 1 + t * 1 := by nlinarith [mem_X2_iff.mp hx, mem_X2_iff.mp hy, ht.1, ht.2]
      _ = 1 := by ring
  curvature_bounds := by
    refine ⟨le_rfl, fun x _ u v _ ↦ ?_⟩
    have hzero : (leviCivitaConnection I2 E2).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I2) x u v = 0 := by
      simp [CovariantDerivative.sectionalCurvature_apply,
        TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    exact ⟨hzero.ge, hzero.le⟩
  diam_pos := by norm_num
  diam_lt_injOn := by rw [injRadiusOn_X2]; exact ENNReal.ofReal_lt_top
  diam_lt_pi_div_two_sqrt := fun h ↦ absurd h (lt_irrefl 0)
  dist_le_diam := fun x hx y hy ↦ by
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add (mem_X2_iff.mp hx) (mem_X2_iff.mp hy)
      _ = 2 := by norm_num

/-- Distinct linear shifts `a : Fin 3 → ℝ²` summing to `0`, with `‖a i‖ ≤ 1 / 2`. -/
private noncomputable def shiftVec : Fin 3 → E2
  | ⟨0, _⟩ => (1 / 2 : ℝ) • e0
  | ⟨1, _⟩ => -(1 / 2 : ℝ) • e0
  | ⟨2, _⟩ => 0

private theorem norm_shiftVec_le (i : Fin 3) : ‖shiftVec i‖ ≤ 1 / 2 := by
  fin_cases i <;> simp [shiftVec, norm_smul, norm_e0]

private theorem sum_shiftVec : ∑ i : Fin 3, shiftVec i = 0 := by
  simp [Fin.sum_univ_three, shiftVec]

/-- Three distinct smooth geodesically convex quadratic objectives
`f_i(x) = (1 / 4) * (‖x‖^2 / 2 + ⟪a_i, x⟫)`. -/
private noncomputable def localObj (i : Fin 3) (x : E2) : ℝ :=
  (1 / 4 : ℝ) * (‖x‖ ^ 2 / 2 + inner ℝ (shiftVec i) x)

private noncomputable def trueGrad (i : Fin 3) (x : E2) : E2 :=
  (1 / 4 : ℝ) • (x + shiftVec i)

private theorem hasGradientAt_localObj (i : Fin 3) (x : E2) :
    HasGradientAt (localObj i) (trueGrad i x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have heq : (fun t : E2 ↦ inner ℝ (id t) (id t)) = fun y : E2 ↦ ‖y‖ ^ 2 :=
    funext fun y ↦ real_inner_self_eq_norm_sq y
  rw [heq] at h0
  have h1 := h0.const_smul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun y : E2 ↦ inner ℝ (shiftVec i) y) (innerSL ℝ (shiftVec i)) x :=
    (innerSL ℝ (shiftVec i)).hasFDerivAt
  have hcomb := (h1.add h2).const_smul (1 / 4 : ℝ)
  have heq2 :
      ((1 / 4 : ℝ) • (((1 / 2 : ℝ) • fun y : E2 ↦ ‖y‖ ^ 2) +
        fun y : E2 ↦ inner ℝ (shiftVec i) y)) = localObj i :=
    funext fun y ↦ by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, localObj]; ring
  rw [heq2] at hcomb
  convert hcomb using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, trueGrad, smul_apply, add_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul,
    real_inner_smul_left, inner_add_left, real_inner_comm x v]
  ring

private theorem mgradient_localObj (i : Fin 3) (x : E2) :
    TauCeti.Manifold.mgradient I2 (localObj i) x =
      (NormedSpace.fromTangentSpace x).symm (trueGrad i x) :=
  (TauCeti.Manifold.mgradient_eq_gradient (localObj i) x).trans
    (hasGradientAt_localObj i x).gradient

private theorem hasBoundedRiemannianGradient_localObj :
    HasBoundedRiemannianGradient I2 E2 X2 localObj 1 where
  delta_pos := one_pos
  contMDiffAt := fun i x _ ↦ by
    have hnorm_cd : ContDiff ℝ 1 (fun y : E2 ↦ ‖y‖ ^ 2) := by
      have h : ContDiff ℝ 1 (fun y : E2 ↦ inner ℝ y y) := contDiff_id.inner ℝ contDiff_id
      have heq : (fun y : E2 ↦ inner ℝ y y) = fun y : E2 ↦ ‖y‖ ^ 2 :=
        funext fun y ↦ real_inner_self_eq_norm_sq y
      rwa [heq] at h
    have hcd : ContDiff ℝ 1 (localObj i) :=
      contDiff_const.mul ((hnorm_cd.div_const 2).add (innerSL ℝ (shiftVec i)).contDiff)
    exact hcd.contMDiff.contMDiffAt
  grad_norm_le := fun i x hx ↦ by
    rw [mgradient_localObj i x, norm_tangentSpace_vectorSpace,
      (NormedSpace.fromTangentSpace x).apply_symm_apply, trueGrad, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc (1 / 4 : ℝ) * ‖x + shiftVec i‖
        ≤ (1 / 4 : ℝ) * (‖x‖ + ‖shiftVec i‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le x (shiftVec i)) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (1 + 1 / 2) := by linarith [mem_X2_iff.mp hx, norm_shiftVec_le i]
      _ ≤ 1 := by norm_num

private theorem localObj_geodConvex (i : Fin 3) :
    IsGeodesicallyConvexOn I2 E2 2 X2 (localObj i) := by
  rw [isGeodesicallyConvexOn_iff]
  intro x hx y hy
  rw [mgradient_localObj i x, logMap_X2_eq hx hy, TauCeti.Manifold.inner_tangentSpace_vectorSpace,
    (NormedSpace.fromTangentSpace x).apply_symm_apply,
    (NormedSpace.fromTangentSpace x).apply_symm_apply]
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hlin : inner ℝ (trueGrad i x) (y - x) =
      (1 / 4 : ℝ) * (inner ℝ x y - ‖x‖ ^ 2 + inner ℝ (shiftVec i) y - inner ℝ (shiftVec i) x) := by
    rw [trueGrad, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [localObj, localObj, hlin, real_inner_comm y x]
  linarith

private theorem globalObjective_zero_min :
    ∀ x ∈ X2, globalObjective localObj (fun _ ↦ (0 : E2)) ≤
      globalObjective localObj (fun _ ↦ x) := by
  intro x _
  rw [globalObjective_def, globalObjective_def]
  have hsum0 : ∑ i : Fin 3, localObj i 0 = 0 := by simp [localObj]
  have hsumx : ∑ i : Fin 3, localObj i x = (3 / 8 : ℝ) * ‖x‖ ^ 2 := by
    have hinner_sum : ∑ i : Fin 3, inner ℝ (shiftVec i) x = 0 := by
      rw [← sum_inner, sum_shiftVec, inner_zero_left]
    have hrew : ∑ i : Fin 3, localObj i x =
        (∑ _i : Fin 3, (1 / 8 : ℝ) * ‖x‖ ^ 2) +
          (1 / 4 : ℝ) * ∑ i : Fin 3, inner ℝ (shiftVec i) x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [localObj]; ring
    rw [hrew, hinner_sum, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum0, hsumx, mul_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Uniform probability measure on `Bool`: `1/2` at `true` and `1/2` at `false`. -/
private noncomputable def μBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private theorem isProbabilityMeasure_μBool : IsProbabilityMeasure μBool where
  measure_univ := by simp [μBool, ENNReal.inv_two_add_inv_two]

private theorem integral_μBool (g : Bool → ℝ) :
    ∫ b, g b ∂μBool = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by simp [lt_top_iff_ne_top]⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp [lt_top_iff_ne_top]⟩
  rw [μBool, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

/-- Honest filtration on `Bool`: trivial at `t ≤ 1`, full σ-algebra for `t ≥ 2`. -/
private def filtBool : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t ≤ 1 then ⊥ else (inferInstance : MeasurableSpace Bool)
  mono' s t hst := by
    by_cases hs : s ≤ 1
    · simp [hs]
    · have ht : ¬ t ≤ 1 := by omega
      simp [hs, ht]
  le' t := by by_cases ht : t ≤ 1 <;> simp [ht]

private theorem eq_const_of_stronglyMeasurable_bot
    {z : Bool → E2} (hz : StronglyMeasurable[⊥] z) (b : Bool) : z b = z true := by
  have hmeas : MeasurableSet[⊥] (z ⁻¹' {z true}) :=
    hz.measurable (measurableSet_singleton (z true))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with hemp | huniv
  · exact absurd (show true ∈ z ⁻¹' {z true} from rfl) (by simp [hemp])
  · exact Set.mem_singleton_iff.mp ((Set.ext_iff.mp huniv b).mpr trivial)

/-- Zero-mean stochastic gradient perturbation at `t = 1`: `± (1 / 8) • e₁`. -/
private noncomputable def noiseVec (b : Bool) : E2 :=
  (if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) • e1

private theorem norm_noiseVec (b : Bool) : ‖noiseVec b‖ = 1 / 8 := by
  cases b <;> simp [noiseVec, norm_smul, norm_e1]

private noncomputable def gHatVec (t : ℕ) (x : E2) (i : Fin 3) (b : Bool) : E2 :=
  if t = 1 then trueGrad i x + noiseVec b else trueGrad i x

private noncomputable def yStep (t : ℕ) (x : Fin 3 → Bool → E2) (i : Fin 3) (b : Bool) : E2 :=
  x i b - stepSize 1 t • gHatVec t (x i b) i b

private noncomputable def xStep (y : Fin 3 → Bool → E2) (i : Fin 3) (b : Bool) : E2 :=
  y i b + (1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • (y j b - y i b)

private noncomputable def xIter : ℕ → Fin 3 → Bool → E2
  | 0 => fun _ _ ↦ 0
  | 1 => fun _ _ ↦ 0
  | t + 2 => xStep (yStep (t + 1) (xIter (t + 1)))

private noncomputable def yIter : ℕ → Fin 3 → Bool → E2
  | 0 => fun _ _ ↦ 0
  | 1 => fun _ _ ↦ 0
  | t + 2 => yStep (t + 1) (xIter (t + 1))

private noncomputable def avgVec (p : Fin 3 → E2) : E2 :=
  (1 / 3 : ℝ) • ∑ i : Fin 3, p i

private theorem avgVec_mem_X2 {p : Fin 3 → E2} (hp : ∀ i : Fin 3, p i ∈ X2) :
    avgVec p ∈ X2 := by
  rw [mem_X2_iff, avgVec, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  calc (1 / 3 : ℝ) * ‖∑ i : Fin 3, p i‖
      ≤ (1 / 3 : ℝ) * ∑ i : Fin 3, ‖p i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (1 / 3 : ℝ) * ∑ _i : Fin 3, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mem_X2_iff.mp (hp i)) (by norm_num)
    _ = 1 := by simp

private theorem avgVec_isConstrainedFrechetMean {p : Fin 3 → E2} (hp : ∀ i : Fin 3, p i ∈ X2) :
    IsConstrainedFrechetMean E2 X2 p (avgVec p) := by
  rw [isConstrainedFrechetMean_iff]
  refine ⟨avgVec_mem_X2 hp, fun z _ ↦ ?_⟩
  rw [frechetObjective_def, frechetObjective_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set m := avgVec p
  have hsum_zero : ∑ i : Fin 3, (p i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ 3 m]
    dsimp only [m, avgVec]
    rw [smul_smul]; norm_num
  have hexp : ∑ i : Fin 3, dist (p i) z ^ 2 =
      ∑ i : Fin 3, dist (p i) m ^ 2 + (3 : ℝ) * ‖m - z‖ ^ 2 := by
    have hpt : ∀ i : Fin 3, dist (p i) z ^ 2 =
        dist (p i) m ^ 2 + 2 * inner ℝ (p i - m) (m - z) + ‖m - z‖ ^ 2 := fun i ↦ by
      rw [dist_eq_norm, dist_eq_norm, show p i - z = (p i - m) + (m - z) by abel,
        norm_add_sq_real]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_zero,
      inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
  rw [hexp]
  linarith [sq_nonneg ‖m - z‖]

private theorem stepSize_one_le_one {t : ℕ} (ht : 1 ≤ t) : stepSize 1 t ≤ 1 := by
  rw [stepSize_def]
  have hsq : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr ht)
  exact div_le_one_of_le₀ hsq (Real.sqrt_nonneg _)

private theorem stepSize_one_pos {t : ℕ} (ht : 1 ≤ t) : 0 < stepSize 1 t := by
  rw [stepSize_def]
  exact div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

private theorem yStep_mem_X2 {t : ℕ} (ht : 1 ≤ t) {x : Fin 3 → Bool → E2}
    (hx : ∀ i b, x i b ∈ X2) (h1 : t = 1 → ∀ i b, x i b = 0) (i : Fin 3) (b : Bool) :
    yStep t x i b ∈ X2 := by
  rw [mem_X2_iff, yStep]
  have hη_pos : 0 < stepSize 1 t := stepSize_one_pos ht
  have hη_le : stepSize 1 t ≤ 1 := stepSize_one_le_one ht
  by_cases ht1 : t = 1
  · have hη1 : stepSize 1 t = 1 := by rw [ht1, stepSize_def]; simp
    rw [h1 ht1 i b, zero_sub, norm_neg, hη1, one_smul, gHatVec,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h), trueGrad, zero_add]
    calc ‖(1 / 4 : ℝ) • shiftVec i + noiseVec b‖
        ≤ ‖(1 / 4 : ℝ) • shiftVec i‖ + ‖noiseVec b‖ := norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖shiftVec i‖ + 1 / 8 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
            norm_noiseVec]
      _ ≤ (1 / 4 : ℝ) * (1 / 2) + 1 / 8 := by linarith [norm_shiftVec_le i]
      _ ≤ 1 := by norm_num
  · rw [gHatVec, ite_eq_right_iff.mpr (fun h ↦ absurd h ht1), trueGrad]
    set η := stepSize 1 t
    have hrew : x i b - η • ((1 / 4 : ℝ) • (x i b + shiftVec i)) =
        (1 - η / 4) • x i b - (η / 4) • shiftVec i := by
      rw [smul_smul, smul_add, sub_smul, one_smul, show η * (1 / 4 : ℝ) = η / 4 by ring]; abel
    rw [hrew]
    calc ‖(1 - η / 4) • x i b - (η / 4) • shiftVec i‖
        ≤ ‖(1 - η / 4) • x i b‖ + ‖(η / 4) • shiftVec i‖ := norm_sub_le _ _
      _ = (1 - η / 4) * ‖x i b‖ + (η / 4) * ‖shiftVec i‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      _ ≤ (1 - η / 4) * 1 + (η / 4) * (1 / 2) := by
          nlinarith [mem_X2_iff.mp (hx i b), norm_shiftVec_le i]
      _ ≤ 1 := by linarith

private theorem xStep_mem_X2 {y : Fin 3 → Bool → E2} (hy : ∀ i b, y i b ∈ X2)
    (i : Fin 3) (b : Bool) : xStep y i b ∈ X2 := by
  have hrew : xStep y i b =
      (1 / 2 : ℝ) • y i b + (1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • y j b := by
    rw [xStep]
    have hsum : ∑ j : Fin 3, W3 i j • (y j b - y i b) =
        (∑ j : Fin 3, W3 i j • y j b) - y i b := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, W3_row_sum i, one_smul]
    have hhalf : y i b - (1 / 2 : ℝ) • y i b = (1 / 2 : ℝ) • y i b := by
      nth_rw 1 [← one_smul ℝ (y i b)]
      rw [← sub_smul]; norm_num
    rw [hsum, smul_sub]
    calc y i b + ((1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • y j b - (1 / 2 : ℝ) • y i b)
        = (y i b - (1 / 2 : ℝ) • y i b) + (1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • y j b := by abel
      _ = (1 / 2 : ℝ) • y i b + (1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • y j b := by rw [hhalf]
  rw [mem_X2_iff, hrew]
  have hsum_norm : ‖∑ j : Fin 3, W3 i j • y j b‖ ≤ 1 := by
    calc ‖∑ j : Fin 3, W3 i j • y j b‖
        ≤ ∑ j : Fin 3, ‖W3 i j • y j b‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, W3 i j * ‖y j b‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (W3_nonneg i j)]
      _ ≤ ∑ j : Fin 3, W3 i j * 1 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (mem_X2_iff.mp (hy j b)) (W3_nonneg i j)
      _ = 1 := by simp [W3_row_sum i]
  calc ‖(1 / 2 : ℝ) • y i b + (1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • y j b‖
      ≤ ‖(1 / 2 : ℝ) • y i b‖ + ‖(1 / 2 : ℝ) • ∑ j : Fin 3, W3 i j • y j b‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖y i b‖ + (1 / 2 : ℝ) * ‖∑ j : Fin 3, W3 i j • y j b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by linarith [mem_X2_iff.mp (hy i b), hsum_norm]
    _ = 1 := by norm_num

private theorem xIter_mem_X2 : ∀ t : ℕ, 1 ≤ t → ∀ i b, xIter t i b ∈ X2 := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ k ih =>
    cases k with
    | zero => intro _ i b; exact mem_X2_iff.mpr (by simp [xIter])
    | succ m =>
      intro _ i b
      have hk : 1 ≤ m + 1 := by omega
      have hy : ∀ j b', yStep (m + 1) (xIter (m + 1)) j b' ∈ X2 := fun j b' ↦
        yStep_mem_X2 hk (ih hk) (fun hm1 ↦ by
          have hm0 : m = 0 := by omega
          subst hm0; intro _ _; rfl) j b'
      exact xStep_mem_X2 hy i b

private theorem yIter_mem_X2 (t : ℕ) (ht : 1 ≤ t) (i : Fin 3) (b : Bool) :
    yIter (t + 1) i b ∈ X2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact yStep_mem_X2 (by omega) (xIter_mem_X2 (m + 1) (by omega)) (fun hm1 ↦ by
    have hm0 : m = 0 := by omega
    subst hm0; intro _ _; rfl) i b

/-- The concrete 3-agent DRD stochastic run on `EuclideanSpace ℝ (Fin 2)` over `Bool`. -/
private noncomputable def drdRunWitness :
    @DRDStochasticRun E2 _ _ _ E2 _ I2 E2 _ _ _ _ _ 3 Bool _ μBool isProbabilityMeasure_μBool
      filtBool X2 localObj W3 0 0 2 1 (1 / 8) := by
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_μBool
  refine
    { g_pos := one_pos
      sigma_nonneg := by norm_num
      x := xIter
      y := yIter
      x_bar := fun t b ↦ avgVec (fun i ↦ xIter t i b)
      y_bar := fun t b ↦ avgVec (fun i ↦ yIter t i b)
      x_init := fun _ ↦ 0
      g_hat := fun t i b ↦ (NormedSpace.fromTangentSpace (xIter t i b)).symm
        (gHatVec t (xIter t i b) i b)
      init_consensus := fun _ _ ↦ rfl
      x_init_mem := fun _ ↦ mem_X2_iff.mpr (by simp)
      x_mem := xIter_mem_X2
      y_mem := yIter_mem_X2
      y_eq := fun t ht i b ↦ ?_
      x_eq := fun t ht i b ↦ ?_
      x_measurable := fun t ht i ↦ ?_
      x_bar_measurable := fun t ht ↦ ?_
      y_measurable := fun _ _ _ ↦ StronglyMeasurable.of_discrete
      x_bar_mean := fun t ht b ↦ avgVec_isConstrainedFrechetMean fun i ↦ xIter_mem_X2 t ht i b
      y_bar_mean := fun t ht b ↦ avgVec_isConstrainedFrechetMean fun i ↦ yIter_mem_X2 t ht i b
      condExp_inner_eq := fun t ht i z hz_m hz ↦ ?_
      condExp_var_le := fun t ht i ↦ ?_
      grad_norm_ae_le := fun t ht i ↦ ?_
      aestronglyMeasurable_var_err := fun _ _ _ ↦
        StronglyMeasurable.of_discrete.aestronglyMeasurable
      aestronglyMeasurable_grad_sq := fun _ _ _ ↦
        StronglyMeasurable.of_discrete.aestronglyMeasurable
      aestronglyMeasurable_inner_hat := fun _ _ _ _ _ _ ↦
        StronglyMeasurable.of_discrete.aestronglyMeasurable
      aestronglyMeasurable_inner_true := fun _ _ _ _ _ _ ↦
        StronglyMeasurable.of_discrete.aestronglyMeasurable }
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hη0 : initialStepSize 2 1 = 1 := by rw [initialStepSize_def]; norm_num
    rw [gradientStep_def, hη0, TauCeti.Manifold.riemannianExp_model_space, map_smul,
      (NormedSpace.fromTangentSpace _).apply_symm_apply, neg_smul, ← sub_eq_add_neg]
    rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hC1 : Riemannian.hingedCosineUpperConst 0 2 = 1 :=
      Riemannian.hingedCosineUpperConst_of_nonneg le_rfl 2
    have hC2 : Riemannian.hingedCosineLowerConst 0 2 = 1 :=
      Riemannian.hingedCosineLowerConst_of_nonpos le_rfl 2
    have hs : consensusStepSize 1 1 = 1 / 2 := by rw [consensusStepSize_def]; norm_num
    rw [consensusStep_def, hC1, hC2, hs, TauCeti.Manifold.riemannianExp_model_space, map_smul,
      map_sum]
    have hsum :
        ∑ j : Fin 3, (NormedSpace.fromTangentSpace (yIter (m + 1 + 1) i b))
            (W3 i j • logMap I2 E2 X2 2 (yIter (m + 1 + 1) i b) (yIter (m + 1 + 1) j b)) =
          ∑ j : Fin 3, W3 i j • (yIter (m + 1 + 1) j b - yIter (m + 1 + 1) i b) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [logMap_X2_eq (yIter_mem_X2 (m + 1) (by omega) i b) (yIter_mem_X2 (m + 1) (by omega) j b),
        map_smul, (NormedSpace.fromTangentSpace _).apply_symm_apply]
    rw [hsum]; rfl
  · by_cases ht1 : t ≤ 1
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      change StronglyMeasurable[⊥] (fun _ : Bool ↦ (0 : E2))
      exact stronglyMeasurable_const
    · have hft : filtBool t = (inferInstance : MeasurableSpace Bool) := by simp [filtBool, ht1]
      rw [hft]; exact StronglyMeasurable.of_discrete
  · by_cases ht1 : t ≤ 1
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      change StronglyMeasurable[⊥] (fun _ : Bool ↦ avgVec (fun _ : Fin 3 ↦ (0 : E2)))
      exact stronglyMeasurable_const
    · have hft : filtBool t = (inferInstance : MeasurableSpace Bool) := by simp [filtBool, ht1]
      rw [hft]; exact StronglyMeasurable.of_discrete
  · by_cases ht1 : t ≤ 1
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      have hft : filtBool 1 = ⊥ := by simp [filtBool]
      rw [hft] at hz_m ⊢
      have hz_const : ∀ b : Bool, z b = z true := eq_const_of_stronglyMeasurable_bot hz_m
      have hfn_eq :
          (fun b ↦ inner ℝ (logMap I2 E2 X2 2 (xIter 1 i b) (z b))
              ((NormedSpace.fromTangentSpace (xIter 1 i b)).symm
                (gHatVec 1 (xIter 1 i b) i b))) =
            fun b ↦ inner ℝ (z true) (trueGrad i 0 + noiseVec b) := by
        ext b
        rw [logMap_X2_eq (xIter_mem_X2 1 le_rfl i b) (hz b),
          TauCeti.Manifold.inner_tangentSpace_vectorSpace,
          (NormedSpace.fromTangentSpace _).apply_symm_apply,
          (NormedSpace.fromTangentSpace _).apply_symm_apply]
        simp [xIter, gHatVec, hz_const b]
      rw [hfn_eq, condExp_bot]
      refine Filter.Eventually.of_forall fun b ↦ ?_
      dsimp only
      rw [integral_μBool, logMap_X2_eq (xIter_mem_X2 1 le_rfl i b) (hz b),
        mgradient_localObj i (xIter 1 i b), TauCeti.Manifold.inner_tangentSpace_vectorSpace,
        (NormedSpace.fromTangentSpace _).apply_symm_apply,
        (NormedSpace.fromTangentSpace _).apply_symm_apply]
      have hcancel : inner ℝ (z true) (noiseVec true) + inner ℝ (z true) (noiseVec false) = 0 := by
        rw [← inner_add_right, show noiseVec true + noiseVec false = 0 by simp [noiseVec],
          inner_zero_right]
      rw [inner_add_right, inner_add_right, hz_const b]
      change (1 / 2 : ℝ) * (inner ℝ (z true) (trueGrad i 0) + inner ℝ (z true) (noiseVec true)) +
          (1 / 2 : ℝ) * (inner ℝ (z true) (trueGrad i 0) + inner ℝ (z true) (noiseVec false)) =
        inner ℝ (z true - 0) (trueGrad i 0)
      rw [sub_zero]; linarith
    · have hft : filtBool t = (inferInstance : MeasurableSpace Bool) := by simp [filtBool, ht1]
      have hne1 : t ≠ 1 := by omega
      have hfn_eq :
          (fun b ↦ inner ℝ (logMap I2 E2 X2 2 (xIter t i b) (z b))
              ((NormedSpace.fromTangentSpace (xIter t i b)).symm
                (gHatVec t (xIter t i b) i b))) =
            fun b ↦ inner ℝ (logMap I2 E2 X2 2 (xIter t i b) (z b))
              (TauCeti.Manifold.mgradient I2 (localObj i) (xIter t i b)) := by
        ext b
        rw [mgradient_localObj i (xIter t i b), gHatVec,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
      rw [hft, hfn_eq, condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
        Integrable.of_finite]
  · by_cases ht1 : t ≤ 1
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      have hft : filtBool 1 = ⊥ := by simp [filtBool]
      rw [hft]
      have hfn_eq :
          (fun b ↦ ‖(NormedSpace.fromTangentSpace (xIter 1 i b)).symm
              (gHatVec 1 (xIter 1 i b) i b) -
              TauCeti.Manifold.mgradient I2 (localObj i) (xIter 1 i b)‖ ^ 2) =
            fun _ ↦ ((1 / 8 : ℝ) ^ 2) := by
        ext b
        rw [mgradient_localObj i (xIter 1 i b), ← map_sub, norm_tangentSpace_vectorSpace,
          (NormedSpace.fromTangentSpace _).apply_symm_apply, gHatVec,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_sub_cancel_left, norm_noiseVec]
      rw [hfn_eq, condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ by simp
    · have hft : filtBool t = (inferInstance : MeasurableSpace Bool) := by simp [filtBool, ht1]
      have hne1 : t ≠ 1 := by omega
      have hfn_eq :
          (fun b ↦ ‖(NormedSpace.fromTangentSpace (xIter t i b)).symm
              (gHatVec t (xIter t i b) i b) -
              TauCeti.Manifold.mgradient I2 (localObj i) (xIter t i b)‖ ^ 2) =
            fun _ ↦ (0 : ℝ) := by
        ext b
        rw [mgradient_localObj i (xIter t i b), ← map_sub, norm_tangentSpace_vectorSpace,
          (NormedSpace.fromTangentSpace _).apply_symm_apply, gHatVec,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), sub_self, norm_zero, zero_pow two_ne_zero]
      rw [hft, hfn_eq, condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
        Integrable.of_finite]
      refine Filter.Eventually.of_forall fun _ ↦ by norm_num
  · refine Filter.Eventually.of_forall fun b ↦ ?_
    rw [norm_tangentSpace_vectorSpace, (NormedSpace.fromTangentSpace _).apply_symm_apply]
    by_cases ht1 : t = 1
    · rw [gHatVec, ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h), ht1]
      change ‖trueGrad i 0 + noiseVec b‖ ≤ 1
      rw [trueGrad, zero_add]
      calc ‖(1 / 4 : ℝ) • shiftVec i + noiseVec b‖
          ≤ ‖(1 / 4 : ℝ) • shiftVec i‖ + ‖noiseVec b‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖shiftVec i‖ + 1 / 8 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
              norm_noiseVec]
        _ ≤ (1 / 4 : ℝ) * (1 / 2) + 1 / 8 := by linarith [norm_shiftVec_le i]
        _ ≤ 1 := by norm_num
    · rw [gHatVec, ite_eq_right_iff.mpr (fun h ↦ absurd h ht1), trueGrad, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      calc (1 / 4 : ℝ) * ‖xIter t i b + shiftVec i‖
          ≤ (1 / 4 : ℝ) * (‖xIter t i b‖ + ‖shiftVec i‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * (1 + 1 / 2) := by
            linarith [mem_X2_iff.mp (xIter_mem_X2 t ht i b), norm_shiftVec_le i]
        _ ≤ 1 := by norm_num

/-! ### 2. Public Non-Vacuity Witnesses -/

/-- **End-to-end joint non-vacuity witness for Theorems 1 and 2 on `EuclideanSpace ℝ (Fin 2)`.**
Constructs a concrete 3-agent DRD stochastic optimization instance over the closed unit ball
`X = Metric.closedBall 0 1 ⊆ ℝ²` (`D = 2`, `K_min = K_max = 0`), with symmetric connected doubly
stochastic mixing matrix `W₃`, distinct smooth geodesically convex quadratic local objectives
`f_0, f_1, f_2` minimized globally at `x_star = 0 ∈ X`, and a genuinely stochastic run on `Bool`
(`σ = 1 / 8 > 0`, nonzero noise `g_hat 1 0 true ≠ g_hat 1 0 false`, and genuine inter-agent spread
`y 2 0 true ≠ y 2 1 true`), proves all assumptions simultaneously, and applies both
`stochastic_consensus_bound` (Theorem 1) and `ergodic_global_optimality_gap_bound` (Theorem 2). -/
theorem euclideanSpace_drd_joint_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (W : Matrix (Fin 3) (Fin 3) ℝ)
      (μ : Measure Bool) (hμ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (run : @DRDStochasticRun (EuclideanSpace ℝ (Fin 2)) _ _ _
        (EuclideanSpace ℝ (Fin 2)) _ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _ 3 Bool _ μ hμ ℱ X f W 0 0 2 1 (1 / 8))
      (x_star : EuclideanSpace ℝ (Fin 2)),
      BoundedCurvatureDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) X 0 0 2 ∧
      IsConnectedDoublyStochasticNetwork W ∧
      HasBoundedRiemannianGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) X f 1 ∧
      (∀ i : Fin 3, IsGeodesicallyConvexOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) 2 X (f i)) ∧
      x_star ∈ X ∧
      (∀ x ∈ X, globalObjective f (fun _ ↦ x_star) ≤ globalObjective f (fun _ ↦ x)) ∧
      (∃ h : run.x 1 0 true = run.x 1 0 false, h ▸ run.g_hat 1 0 true ≠ run.g_hat 1 0 false) ∧
      run.y 2 0 true ≠ run.y 2 1 true ∧
      (∀ t : ℕ, 1 ≤ t →
        ∑ i : Fin 3, ∫ b, dist (run.x t i b) (run.x_bar t b) ^ 2 ∂μ ≤
          (initialStepSize 2 1 ^ 2 *
            cXiParam (xiParam (Riemannian.hingedCosineUpperConst 0 2)
              (Riemannian.hingedCosineLowerConst 0 2)
              (Riemannian.logDistortionUpperConst 0 2) 2 (W.singularValue 1)) *
            (3 : ℝ) *
            bParam (Riemannian.hingedCosineUpperConst 0 2)
              (xiParam (Riemannian.hingedCosineUpperConst 0 2)
                (Riemannian.hingedCosineLowerConst 0 2)
                (Riemannian.logDistortionUpperConst 0 2) 2 (W.singularValue 1)) (1 / 8) 1) /
            (t : ℝ)) ∧
      (∀ T : ℕ, 1 ≤ T →
        (∑ t ∈ Finset.Icc 1 T,
            stepSize (initialStepSize 2 1) t *
              ∫ b, (globalObjective f (fun _ ↦ run.x_bar t b) -
                globalObjective f (fun _ ↦ x_star)) ∂μ) /
          (∑ t ∈ Finset.Icc 1 T, stepSize (initialStepSize 2 1) t) ≤
          (1 / (2 * (3 : ℝ) * initialStepSize 2 1 * Real.sqrt (T : ℝ))) *
              ∑ i : Fin 3, ∫ b, dist (run.x 1 i b) x_star ^ 2 ∂μ +
            initialStepSize 2 1 *
              (1 * Real.sqrt (cXiParam (xiParam (Riemannian.hingedCosineUpperConst 0 2)
                    (Riemannian.hingedCosineLowerConst 0 2)
                    (Riemannian.logDistortionUpperConst 0 2) 2 (W.singularValue 1)) *
                  bParam (Riemannian.hingedCosineUpperConst 0 2)
                    (xiParam (Riemannian.hingedCosineUpperConst 0 2)
                      (Riemannian.hingedCosineLowerConst 0 2)
                      (Riemannian.logDistortionUpperConst 0 2) 2 (W.singularValue 1)) (1 / 8) 1) +
                Riemannian.hingedCosineUpperConst 0 2 * ((1 / 8 : ℝ) ^ 2 + 1 ^ 2)) *
              ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ))) := by
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_μBool
  have hdom := boundedCurvatureDomain_X2
  have hnet := W3_network
  have hf := hasBoundedRiemannianGradient_localObj
  have hconv := localObj_geodConvex
  have hx0 : (0 : E2) ∈ X2 := mem_X2_iff.mpr (by simp)
  have hnoise : drdRunWitness.g_hat 1 0 true ≠ drdRunWitness.g_hat 1 0 false := by
    intro heq
    have hval := congrArg (NormedSpace.fromTangentSpace (0 : E2)) heq
    change gHatVec 1 0 0 true = gHatVec 1 0 0 false at hval
    have h1 := congrArg (fun v : E2 ↦ inner ℝ e1 v) hval
    have he10 : inner ℝ e1 e0 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
    simp [gHatVec, trueGrad, shiftVec, noiseVec, inner_add_right, real_inner_smul_right,
      he10, norm_e1] at h1
    norm_num at h1
  have hspread : drdRunWitness.y 2 0 true ≠ drdRunWitness.y 2 1 true := by
    intro heq
    have h0 := congrArg (fun v : E2 ↦ inner ℝ e0 v) heq
    have hstep1 : stepSize 1 1 = 1 := by rw [stepSize_def]; simp
    have he01 : inner ℝ e0 e1 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
    simp [drdRunWitness, yIter, yStep, xIter, hstep1, gHatVec, trueGrad, shiftVec, noiseVec,
      inner_add_right, inner_neg_right, real_inner_smul_right, he01, norm_e0] at h0
    norm_num at h0
  refine ⟨X2, localObj, W3, μBool, isProbabilityMeasure_μBool, filtBool, drdRunWitness, 0,
    hdom, hnet, hf, hconv, hx0, globalObjective_zero_min,
    ⟨rfl, hnoise⟩, hspread, ?_, ?_⟩
  · exact stochastic_consensus_bound I2 E2 hdom hf hnet drdRunWitness
  · intro T hT
    exact ergodic_global_optimality_gap_bound I2 E2 hdom hf hconv hnet drdRunWitness hx0 hT

end EuclideanWitnessHelpers

/-- **Curved-regime parameter witness (`K_min = -1`, `K_max = 1`, `D = 1` with `W₃`).**
Shows that under strictly nonzero bilateral curvature bounds `K_min = -1 < 0 < 1 = K_max` with
diameter `D = 1 < π / 2` and mixing matrix `W₃`, the curvature comparison constants depart strictly
from their Euclidean values (`C₁ > 1`, `0 < C₂ < 1`, `C₄ > 0`), the consensus step size satisfies
`0 < s < 1 / 2`, and the contraction parameters satisfy `0 < ξ < 1`, `0 < ρ₁ < 1`, `0 < ρ₂ < 1`. -/
theorem curved_drd_parameters_witness :
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 1 / 4
    let C₁ := Riemannian.hingedCosineUpperConst (-1) 1
    let C₂ := Riemannian.hingedCosineLowerConst 1 1
    let C₄ := Riemannian.logDistortionUpperConst 1 1
    let s := consensusStepSize C₁ C₂
    let ξ := xiParam C₁ C₂ C₄ 1 (W.singularValue 1)
    1 < C₁ ∧ 0 < C₂ ∧ C₂ < 1 ∧ 0 < C₄ ∧
      0 < s ∧ s < 1 / 2 ∧
      0 < ξ ∧ ξ < 1 ∧
      0 < rho1Param ξ ∧ rho1Param ξ < 1 ∧
      0 < rho2Param ξ ∧ rho2Param ξ < 1 := by
  intro W C₁ C₂ C₄ s ξ
  obtain ⟨hC₂_pos, hC₂_lt1, hC₄_pos, h1_lt_C₁, _⟩ :=
    Riemannian.curved_hingedCosine_logDistortion_strict_witness
  have hσ₂_lt1 : W.singularValue 1 < 1 := singularValue_one_lt_one_of_network W3_network
  have hC₁_ge : 1 ≤ C₁ := h1_lt_C₁.le
  have hC₁_pos : 0 < C₁ := lt_trans zero_lt_one h1_lt_C₁
  have hσ₂_nn : 0 ≤ W.singularValue 1 := singularValue_one_nonneg_of_network W
  have hs_pos : 0 < s := by
    rw [show s = consensusStepSize C₁ C₂ from rfl, consensusStepSize_def]
    positivity
  have hs_lt : s < 1 / 2 := by
    rw [show s = consensusStepSize C₁ C₂ from rfl, consensusStepSize_def,
      div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hξ_pos : 0 < ξ := xiParam_pos hC₁_ge hC₂_pos hC₄_pos.le hσ₂_lt1
  have hξ_lt : ξ < 1 := xiParam_lt_one hC₁_ge hC₂_pos hC₂_lt1.le hC₄_pos.le hσ₂_nn
  have hρ₁_pos : 0 < rho1Param ξ := rho1Param_pos hξ_lt
  have hρ₁_lt : rho1Param ξ < 1 := by rw [rho1Param_def]; linarith
  have hρ₂_pos : 0 < rho2Param ξ := by rw [rho2Param_def]; nlinarith
  have hρ₂_lt : rho2Param ξ < 1 := by rw [rho2Param_def]; nlinarith
  exact ⟨h1_lt_C₁, hC₂_pos, hC₂_lt1, hC₄_pos, hs_pos, hs_lt, hξ_pos, hξ_lt,
    hρ₁_pos, hρ₁_lt, hρ₂_pos, hρ₂_lt⟩

end Papers.arxiv_2603_17096

end
