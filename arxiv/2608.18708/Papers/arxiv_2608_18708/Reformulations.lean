module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18708.FlowBounds

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# KKT Reformulations and Bounded Multiplier Necessity

This module establishes the first-order convexity inequalities for the User Equilibrium (UE) and
System Optimum (SO) objectives and proves sufficiency and necessity of their KKT systems with
nonnegative bounded dual multipliers.

## Main declarations

- `Papers.arxiv_2608_18708.ueObjective_sub_ge`, `Papers.arxiv_2608_18708.soCostMul_convexOn`,
  `Papers.arxiv_2608_18708.soObjective_sub_ge`: convexity and first-order optimality inequalities.
- `Papers.arxiv_2608_18708.isUserEquilibrium_of_isUeKkt`,
  `Papers.arxiv_2608_18708.isSystemOptimum_of_isSoKkt`: KKT sufficiency.
- `Papers.arxiv_2608_18708.exists_isUeKkt_of_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.exists_isSoKkt_of_isSystemOptimum`,
  `Papers.arxiv_2608_18708.exists_isUeKkt_nonneg_of_isUserEquilibrium`,
  `Papers.arxiv_2608_18708.exists_isSoKkt_nonneg_of_isSystemOptimum`,
  `Papers.arxiv_2608_18708.mem_ueFlowSet_iff_exists_isUeKkt`,
  `Papers.arxiv_2608_18708.mem_soFlowSet_iff_exists_isSoKkt`: KKT necessity and nonnegative
  bounded dual multipliers.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `formulations.tex`: `\label{eq:user-equi:kkt}`, and `\label{prop:bound-tau}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

open Finset MeasureTheory
open scoped Matrix Topology

section FirstOrderConvexity

section ScalarDerivs
variable {V : Type*}

private lemma differentiableOn_cost_of_hasRegularCosts {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) (a : Arc N.graph) :
    DifferentiableOn ℝ (N.cost a) (Set.Ici 0) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp (hreg.contDiffOn a)).1

private lemma derivWithin_cost_nonneg {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ derivWithin (N.cost a) (Set.Ici 0) z := by
  have hd : HasDerivWithinAt (N.cost a) (derivWithin (N.cost a) (Set.Ici 0) z)
      (Set.Ici 0) z :=
    ((differentiableOn_cost_of_hasRegularCosts hreg a) z hz).hasDerivWithinAt
  have hdIoi : HasDerivWithinAt (N.cost a) (derivWithin (N.cost a) (Set.Ici 0) z)
      (Set.Ioi z) z :=
    hd.mono fun _ ht ↦ hz.trans ht.le
  have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hdIoi
  have : (𝓝[Set.Ioi z] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.self_mem_Ici)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hreg.monotoneOn a hz (hz.trans ht.le) ht.le))
    (sub_nonneg.mpr ht.le)

private lemma soMarginalCost_pos {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {z : ℝ} (hz : 0 ≤ z) :
    0 < N.cost a z + z * derivWithin (N.cost a) (Set.Ici 0) z :=
  add_pos_of_pos_of_nonneg (hreg.pos a hz) (mul_nonneg hz (derivWithin_cost_nonneg hreg a hz))

private lemma hasDerivWithinAt_soCostMul {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (fun t : ℝ ↦ N.cost a t * t)
      (N.cost a z + z * derivWithin (N.cost a) (Set.Ici 0) z) (Set.Ici 0) z := by
  have hd : HasDerivWithinAt (N.cost a) (derivWithin (N.cost a) (Set.Ici 0) z)
      (Set.Ici 0) z :=
    ((differentiableOn_cost_of_hasRegularCosts hreg a) z hz).hasDerivWithinAt
  have hmul : HasDerivWithinAt (fun t : ℝ ↦ N.cost a t * t)
      (derivWithin (N.cost a) (Set.Ici 0) z * z + N.cost a z * 1) (Set.Ici 0) z :=
    hd.mul (hasDerivWithinAt_id z (Set.Ici 0))
  exact hmul.congr_deriv (by ring)

private lemma intervalIntegrable_cost_nonneg {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable (N.cost a) volume u v :=
  ContinuousOn.intervalIntegrable
    ((hreg.contDiffOn a).continuousOn.mono fun _ hξ ↦ (le_min hu hv).trans hξ.1)

private lemma ueArcSub_ge {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    N.cost a u * (v - u) ≤
      (∫ ξ in (0 : ℝ)..v, N.cost a ξ) - ∫ ξ in (0 : ℝ)..u, N.cost a ξ := by
  rw [intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_cost_nonneg hreg a le_rfl hv)
    (intervalIntegrable_cost_nonneg hreg a le_rfl hu)]
  rcases le_or_gt u v with huv | hvu
  · calc N.cost a u * (v - u)
        = ∫ _ in u..v, N.cost a u := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ξ in u..v, N.cost a ξ :=
          intervalIntegral.integral_mono_on huv intervalIntegrable_const
            (intervalIntegrable_cost_nonneg hreg a hu hv) fun ξ hξ ↦
              hreg.monotoneOn a hu (hu.trans hξ.1) hξ.1
  · rw [intervalIntegral.integral_symm v u]
    have hmono : ∫ ξ in v..u, N.cost a ξ ≤ ∫ _ in v..u, N.cost a u :=
      intervalIntegral.integral_mono_on hvu.le
        (intervalIntegrable_cost_nonneg hreg a hv hu) intervalIntegrable_const
        fun ξ hξ ↦ hreg.monotoneOn a (hv.trans hξ.1) hu hξ.2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    linarith

/-- For each arc `a`, the System Optimum arc cost `z ↦ c_a(z) * z` is convex on `Set.Ici 0` under
`HasRegularCosts`. -/
theorem soCostMul_convexOn {N : TrafficNetwork V} (hreg : HasRegularCosts N) (a : Arc N.graph) :
    ConvexOn ℝ (Set.Ici 0) (fun z : ℝ ↦ N.cost a z * z) := by
  refine ⟨convex_Ici 0, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have hxy_nonneg : 0 ≤ α * x + β * y := add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
  have hconv : N.cost a (α * x + β * y) ≤ α * N.cost a x + β * N.cost a y := by
    simpa [smul_eq_mul] using (hreg.convexOn a).2 hx hy hα hβ hαβ
  have h1 : N.cost a (α * x + β * y) * (α * x + β * y) ≤
      (α * N.cost a x + β * N.cost a y) * (α * x + β * y) :=
    mul_le_mul_of_nonneg_right hconv hxy_nonneg
  have hmono : 0 ≤ (N.cost a x - N.cost a y) * (x - y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hreg.monotoneOn a hx hy hxy)) (sub_nonpos.mpr hxy)
    · exact mul_nonneg (sub_nonneg.mpr (hreg.monotoneOn a hy hx hyx)) (sub_nonneg.mpr hyx)
  have hident : α * (N.cost a x * x) + β * (N.cost a y * y) -
      (α * N.cost a x + β * N.cost a y) * (α * x + β * y) =
      α * β * ((N.cost a x - N.cost a y) * (x - y)) := by
    have hcalc : α * (N.cost a x * x) * (α + β) + β * (N.cost a y * y) * (α + β) -
        (α * N.cost a x + β * N.cost a y) * (α * x + β * y) =
        α * β * ((N.cost a x - N.cost a y) * (x - y)) := by ring
    rwa [hαβ, mul_one, mul_one] at hcalc
  have hdiff : 0 ≤ α * (N.cost a x * x) + β * (N.cost a y * y) -
      (α * N.cost a x + β * N.cost a y) * (α * x + β * y) := by
    rw [hident]
    exact mul_nonneg (mul_nonneg hα hβ) hmono
  simpa [smul_eq_mul] using h1.trans (sub_nonneg.mp hdiff)

private lemma soArcSub_ge {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    (a : Arc N.graph) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (N.cost a u + u * derivWithin (N.cost a) (Set.Ici 0) u) * (v - u) ≤
      N.cost a v * v - N.cost a u * u := by
  have hconv := soCostMul_convexOn hreg a
  have hderiv := hasDerivWithinAt_soCostMul hreg a hu
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hle := hconv.le_slope_of_hasDerivWithinAt hu hv huv hderiv
    rw [slope_def_field] at hle
    exact (le_div_iff₀ (sub_pos.mpr huv)).mp hle
  · simp
  · have hle := hconv.slope_le_of_hasDerivWithinAt hv hu hvu hderiv
    rw [slope_def_field] at hle
    have hmul := (div_le_iff₀ (sub_pos.mpr hvu)).mp hle
    linarith

end ScalarDerivs

section ObjectiveConvexity
variable {V : Type*} [Fintype V]

/-- First-order convexity lower bound for the Beckmann UE objective under `HasRegularCosts`. -/
theorem ueObjective_sub_ge {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    [DecidableRel N.graph.Adj] {f f' : Arc N.graph → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hf' : ∀ a, 0 ≤ f' a) :
    ∑ a : Arc N.graph, N.cost a (f a) * (f' a - f a) ≤ ueObjective N f' - ueObjective N f := by
  rw [ueObjective_def, ueObjective_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ ↦ ueArcSub_ge hreg a (hf a) (hf' a)

/-- First-order convexity lower bound for the System Optimum objective under `HasRegularCosts`. -/
theorem soObjective_sub_ge {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    [DecidableRel N.graph.Adj] {f f' : Arc N.graph → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hf' : ∀ a, 0 ≤ f' a) :
    ∑ a : Arc N.graph,
        (N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a)) * (f' a - f a) ≤
      soObjective N f' - soObjective N f := by
  rw [soObjective_def, soObjective_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ ↦ soArcSub_ge hreg a (hf a) (hf' a)

end ObjectiveConvexity

end FirstOrderConvexity

section KktSufficiency
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_potential_diff_eq_zero {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} {f f' : Arc N.graph → ℝ} {x x' : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hf' : IsFeasibleFlow N d f' x')
    (τ : ↥N.origins → V → ℝ) (s : ↥N.origins) :
    ∑ a : Arc N.graph, (τ s a.1.1 - τ s a.1.2) * (x' s a - x s a) = 0 := by
  have h1 : ∑ a : Arc N.graph, τ s a.1.1 * (x' s a - x s a) =
      ∑ v : V, τ s v * (outFlow N.graph (x' s) v - outFlow N.graph (x s) v) := by
    have hsplit : ∀ a : Arc N.graph, τ s a.1.1 * (x' s a - x s a) =
        ∑ v : V, if a.1.1 = v then τ s v * (x' s a - x s a) else 0 := fun a ↦ by
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [outFlow_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  have h2 : ∑ a : Arc N.graph, τ s a.1.2 * (x' s a - x s a) =
      ∑ v : V, τ s v * (inFlow N.graph (x' s) v - inFlow N.graph (x s) v) := by
    have hsplit : ∀ a : Arc N.graph, τ s a.1.2 * (x' s a - x s a) =
        ∑ v : V, if a.1.2 = v then τ s v * (x' s a - x s a) else 0 := fun a ↦ by
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [inFlow_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  have hsub : ∑ a : Arc N.graph, (τ s a.1.1 - τ s a.1.2) * (x' s a - x s a) =
      (∑ a : Arc N.graph, τ s a.1.1 * (x' s a - x s a)) -
        ∑ a : Arc N.graph, τ s a.1.2 * (x' s a - x s a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hc : (outFlow N.graph (x' s) v - outFlow N.graph (x s) v) -
      (inFlow N.graph (x' s) v - inFlow N.graph (x s) v) = 0 := by
    have h' := hf'.flow_conservation s v
    have h := hf.flow_conservation s v
    linarith
  rw [← mul_sub, hc, mul_zero]

private lemma sum_arc_mul_sub_eq_sum_reduced {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} {f f' : Arc N.graph → ℝ} {x x' : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) (hf' : IsFeasibleFlow N d f' x')
    (w : Arc N.graph → ℝ) (τ : ↥N.origins → V → ℝ) :
    (∑ a : Arc N.graph, w a * (f' a - f a)) =
      ∑ s : ↥N.origins, ∑ a : Arc N.graph,
        (w a + τ s a.1.1 - τ s a.1.2) * (x' s a - x s a) := by
  calc (∑ a : Arc N.graph, w a * (f' a - f a))
      = ∑ a : Arc N.graph, w a * ∑ s : ↥N.origins, (x' s a - x s a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hf'.flow_eq_sum a, hf.flow_eq_sum a, Finset.sum_sub_distrib]
    _ = ∑ s : ↥N.origins, ∑ a : Arc N.graph, w a * (x' s a - x s a) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ s : ↥N.origins, ((∑ a : Arc N.graph, w a * (x' s a - x s a)) +
          ∑ a : Arc N.graph, (τ s a.1.1 - τ s a.1.2) * (x' s a - x s a)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sum_potential_diff_eq_zero hf hf' τ s, add_zero]
    _ = ∑ s : ↥N.origins, ∑ a : Arc N.graph,
          (w a + τ s a.1.1 - τ s a.1.2) * (x' s a - x s a) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Sufficiency of the UE KKT system (`eq:user-equi:kkt`): under `HasRegularCosts`, any KKT
tuple `(f, x, τ)` yields a User Equilibrium solution `(f, x)`. -/
theorem isUserEquilibrium_of_isUeKkt {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    (hkkt : IsUeKkt N d f x τ) : IsUserEquilibrium N d f x := by
  classical
  rw [isUserEquilibrium_iff]
  refine ⟨hkkt.feasible, fun f' x' hf' ↦ ?_⟩
  have hsub := ueObjective_sub_ge hreg hkkt.feasible.arcFlow_nonneg hf'.arcFlow_nonneg
  have hnonneg : 0 ≤ ∑ a : Arc N.graph, N.cost a (f a) * (f' a - f a) := by
    rw [sum_arc_mul_sub_eq_sum_reduced hkkt.feasible hf' _ τ]
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
    have hrc : N.cost a (f a) + τ s a.1.1 - τ s a.1.2 = ueReducedCost N f τ s a :=
      (ueReducedCost_def N f τ s a).symm
    rw [hrc, mul_sub, hkkt.comp_slack s a, sub_zero]
    exact mul_nonneg (hkkt.reducedCost_nonneg s a) (hf'.comFlow_nonneg s a)
  linarith

/-- Sufficiency of the SO KKT system (`eq:system-opt:kkt`): under `HasRegularCosts`, any KKT
tuple `(f, x, τ)` yields a System Optimum solution `(f, x)`. -/
theorem isSystemOptimum_of_isSoKkt {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ}
    {x : ↥N.origins → Arc N.graph → ℝ} {τ : ↥N.origins → V → ℝ}
    (hkkt : IsSoKkt N d f x τ) : IsSystemOptimum N d f x := by
  classical
  rw [isSystemOptimum_iff]
  refine ⟨hkkt.feasible, fun f' x' hf' ↦ ?_⟩
  have hsub := soObjective_sub_ge hreg hkkt.feasible.arcFlow_nonneg hf'.arcFlow_nonneg
  have hnonneg : 0 ≤ ∑ a : Arc N.graph,
      (N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a)) * (f' a - f a) := by
    rw [sum_arc_mul_sub_eq_sum_reduced hkkt.feasible hf' _ τ]
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
    have hrc : N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a) +
        τ s a.1.1 - τ s a.1.2 = soReducedCost N f τ s a :=
      (soReducedCost_def N f τ s a).symm
    rw [hrc, mul_sub, hkkt.comp_slack s a, sub_zero]
    exact mul_nonneg (hkkt.reducedCost_nonneg s a) (hf'.comFlow_nonneg s a)
  linarith

end KktSufficiency

section KktNecessityAndBounds

section WalkWeightHelpers
variable {V : Type*}

private lemma sum_weights_along_arrowWalk {N : TrafficNetwork V}
    (w : Arc N.graph → ℝ) (τ₀ : V → ℝ) {u v : V}
    (q : TauCeti.ArrowWalk N.graph.AdjHom u v)
    (hq : ∀ e ∈ TauCeti.ArrowWalk.arrows q,
      w ⟨(e.1, e.2.1), e.2.2.down⟩ + τ₀ e.1 - τ₀ e.2.1 = 0) :
    τ₀ v - τ₀ u =
      ((TauCeti.ArrowWalk.arrows q).map fun e ↦ w ⟨(e.1, e.2.1), e.2.2.down⟩).sum := by
  induction q with
  | nil => simp
  | @cons y z q e ih =>
    have hcons : TauCeti.ArrowWalk.arrows (TauCeti.ArrowWalk.cons q e) =
        TauCeti.ArrowWalk.arrows q ++ [⟨y, z, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons q e
    rw [hcons, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hq_sub : ∀ e' ∈ TauCeti.ArrowWalk.arrows q,
        w ⟨(e'.1, e'.2.1), e'.2.2.down⟩ + τ₀ e'.1 - τ₀ e'.2.1 = 0 :=
      fun e' he' ↦ hq e' (by rw [hcons]; exact List.mem_append_left _ he')
    have he_mem : (⟨y, z, e⟩ : Σ a b, N.graph.AdjHom a b) ∈
        TauCeti.ArrowWalk.arrows (TauCeti.ArrowWalk.cons q e) := by
      rw [hcons]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have he_eq := hq ⟨y, z, e⟩ he_mem
    dsimp only at he_eq
    linarith [ih hq_sub]

end WalkWeightHelpers

section PrimalLinearization
variable {V : Type*} [Fintype V] [DecidableEq V]

private def flowIncMatrix (N : TrafficNetwork V) : Matrix V (Arc N.graph) ℝ :=
  Matrix.of fun v a ↦ (if a.1.1 = v then (1 : ℝ) else 0) - if a.1.2 = v then 1 else 0

private lemma flowIncMatrix_mulVec (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    (g : Arc N.graph → ℝ) (v : V) :
    (flowIncMatrix N *ᵥ g) v = outFlow N.graph g v - inFlow N.graph g v := by
  simp only [flowIncMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, outFlow_def, inFlow_def]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_ <;> split_ifs <;> ring

private lemma flowIncMatrix_transpose_mulVec (N : TrafficNetwork V)
    (π : V → ℝ) (a : Arc N.graph) :
    ((flowIncMatrix N)ᵀ *ᵥ π) a = π a.1.1 - π a.1.2 := by
  simp only [flowIncMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ v : V, (if a.1.1 = v then (1 : ℝ) else 0) * π v) = π a.1.1 := by
    have hite : ∀ v : V, (if a.1.1 = v then (1 : ℝ) else 0) * π v =
        if a.1.1 = v then π v else 0 := fun v ↦ by split_ifs <;> ring
    simp [hite]
  have h2 : (∑ v : V, (if a.1.2 = v then (1 : ℝ) else 0) * π v) = π a.1.2 := by
    have hite : ∀ v : V, (if a.1.2 = v then (1 : ℝ) else 0) * π v =
        if a.1.2 = v then π v else 0 := fun v ↦ by split_ifs <;> ring
    simp [hite]
  rw [h1, h2]

private lemma isPrimalFeasible_flowIncMatrix_iff (N : TrafficNetwork V) [DecidableRel N.graph.Adj]
    (d : ↥N.commodities → ℝ) (s : ↥N.origins) (g : Arc N.graph → ℝ) :
    LinearProgramming.IsPrimalFeasible (flowIncMatrix N) (fun v ↦ netDemand N d s.1 v) g ↔
      (∀ v, outFlow N.graph g v - inFlow N.graph g v = netDemand N d s.1 v) ∧ ∀ a, 0 ≤ g a := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine and_congr ⟨fun h v ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩ Iff.rfl
  · rw [← flowIncMatrix_mulVec N g v]
    exact congrFun h v
  · rw [flowIncMatrix_mulVec N g v]
    exact h v

private lemma isFeasibleFlow_update_origin {N : TrafficNetwork V}
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) {s₀ : ↥N.origins} {u : Arc N.graph → ℝ}
    (hu_cons : ∀ v, outFlow N.graph u v - inFlow N.graph u v = netDemand N d s₀.1 v)
    (hu_nonneg : ∀ a, 0 ≤ u a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFeasibleFlow N d (fun a ↦ f a + t * (u a - x s₀ a))
      (fun s a ↦ if s = s₀ then (1 - t) * x s₀ a + t * u a else x s a) := by
  classical
  let x_t : ↥N.origins → Arc N.graph → ℝ :=
    fun s a ↦ if s = s₀ then (1 - t) * x s₀ a + t * u a else x s a
  have hx_t0 : ∀ s a, 0 ≤ x_t s a := fun s a ↦ by
    dsimp [x_t]
    split_ifs
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hf.comFlow_nonneg s₀ a))
        (mul_nonneg ht0 (hu_nonneg a))
    · exact hf.comFlow_nonneg s a
  have hf_eq : ∀ a, f a + t * (u a - x s₀ a) = ∑ s : ↥N.origins, x_t s a := fun a ↦ by
    rw [hf.flow_eq_sum a]
    have hsplit : ∀ s : ↥N.origins, x_t s a =
        x s a + if s = s₀ then t * (u a - x s₀ a) else 0 := fun s ↦ by
      dsimp [x_t]
      split_ifs with hs
      · subst hs; ring
      · ring
    simp [hsplit, Finset.sum_add_distrib]
  rw [isFeasibleFlow_iff]
  refine ⟨fun a ↦ by rw [hf_eq a]; exact Finset.sum_nonneg fun s _ ↦ hx_t0 s a,
    hx_t0, hf_eq, fun s v ↦ ?_⟩
  by_cases hs : s = s₀
  · have hx_s : (fun a ↦ if s = s₀ then (1 - t) * x s₀ a + t * u a else x s a) =
        fun a ↦ (1 - t) * x s₀ a + t * u a := funext fun a ↦ by simp [hs]
    rw [hx_s]
    have hlin_out : outFlow N.graph (fun a ↦ (1 - t) * x s₀ a + t * u a) v =
        (1 - t) * outFlow N.graph (x s₀) v + t * outFlow N.graph u v := by
      simp only [outFlow_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.1.1 = v
      · simp [ha]
      · simp [ha]
    have hlin_in : inFlow N.graph (fun a ↦ (1 - t) * x s₀ a + t * u a) v =
        (1 - t) * inFlow N.graph (x s₀) v + t * inFlow N.graph u v := by
      simp only [inFlow_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.1.2 = v
      · simp [ha]
      · simp [ha]
    rw [hlin_out, hlin_in]
    calc ((1 - t) * outFlow N.graph (x s₀) v + t * outFlow N.graph u v) -
          ((1 - t) * inFlow N.graph (x s₀) v + t * inFlow N.graph u v)
        = (1 - t) * (outFlow N.graph (x s₀) v - inFlow N.graph (x s₀) v) +
            t * (outFlow N.graph u v - inFlow N.graph u v) := by ring
      _ = (1 - t) * netDemand N d s₀.1 v + t * netDemand N d s₀.1 v := by
            rw [hf.flow_conservation s₀ v, hu_cons v]
      _ = netDemand N d s.1 v := by rw [hs]; ring
  · have hx_s : (fun a ↦ if s = s₀ then (1 - t) * x s₀ a + t * u a else x s a) = x s :=
      funext fun a ↦ by simp [hs]
    rw [hx_s]
    exact hf.flow_conservation s v

private lemma isPrimalOptimal_of_lineDeriv {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x) {s₀ : ↥N.origins}
    (obj : (Arc N.graph → ℝ) → ℝ) (w : Arc N.graph → ℝ)
    (hmin : ∀ f' x', IsFeasibleFlow N d f' x' → obj f ≤ obj f')
    (hderiv : ∀ u : Arc N.graph → ℝ, (∀ a, 0 ≤ u a) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 ≤ f a + t * (u a - x s₀ a)) →
      HasDerivWithinAt (fun t : ℝ ↦ obj (fun a ↦ f a + t * (u a - x s₀ a)))
        (∑ a : Arc N.graph, w a * (u a - x s₀ a)) (Set.Icc 0 1) 0) :
    LinearProgramming.IsPrimalOptimal (flowIncMatrix N)
      (fun v ↦ netDemand N d s₀.1 v) w (x s₀) := by
  rw [LinearProgramming.isPrimalOptimal_iff]
  refine ⟨(isPrimalFeasible_flowIncMatrix_iff N d s₀ (x s₀)).mpr
    ⟨hf.flow_conservation s₀, hf.comFlow_nonneg s₀⟩, fun u hu ↦ ?_⟩
  obtain ⟨hu_cons, hu_nonneg⟩ := (isPrimalFeasible_flowIncMatrix_iff N d s₀ u).mp hu
  let f_t : ℝ → Arc N.graph → ℝ := fun t a ↦ f a + t * (u a - x s₀ a)
  have hf_t_feas : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsFeasibleFlow N d (f_t t)
        (fun s a ↦ if s = s₀ then (1 - t) * x s₀ a + t * u a else x s a) :=
    fun t ⟨ht0, ht1⟩ ↦ isFeasibleFlow_update_origin hf hu_cons hu_nonneg ht0 ht1
  have hφ_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, obj (f_t 0) ≤ obj (f_t t) := fun t ht ↦ by
    have h0 : f_t 0 = f := funext fun a ↦ by simp [f_t]
    rw [h0]
    exact hmin (f_t t) _ (hf_t_feas t ht)
  have hIoc : HasDerivWithinAt (fun t ↦ obj (f_t t))
      (∑ a : Arc N.graph, w a * (u a - x s₀ a)) (Set.Ioc 0 1) 0 :=
    (hderiv u hu_nonneg fun t ht ↦ (hf_t_feas t ht).arcFlow_nonneg).mono Set.Ioc_subset_Icc_self
  have htend := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioc 0 1)).mp hIoc
  have : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hnonneg : 0 ≤ ∑ a : Arc N.graph, w a * (u a - x s₀ a) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hφ_min t ⟨ht.1.le, ht.2⟩)) ht.1.le
  simp only [dotProduct]
  linarith [show (∑ a : Arc N.graph, w a * (u a - x s₀ a)) =
    (∑ a : Arc N.graph, w a * u a) - ∑ a : Arc N.graph, w a * x s₀ a by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring]

private lemma ueLinearized_le_of_isUserEquilibrium
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj] (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) (s₀ : ↥N.origins) :
    LinearProgramming.IsPrimalOptimal (flowIncMatrix N) (fun v ↦ netDemand N d s₀.1 v)
      (fun a ↦ N.cost a (f a)) (x s₀) := by
  refine isPrimalOptimal_of_lineDeriv hue.feasible (ueObjective N) _
    (fun f' x' hf' ↦ hue.le_objective hf') fun u _ hf_t_nonneg ↦ ?_
  let ψ : ℝ → ℝ := fun t ↦ ∑ a : Arc N.graph,
    ∫ ξ in (0 : ℝ)..(f a + t * (u a - x s₀ a)), N.cost a (max ξ 0)
  have hψ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ueObjective N (fun a ↦ f a + t * (u a - x s₀ a)) = ψ t := fun t ht ↦ by
    rw [ueObjective_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le (hf_t_nonneg t ht a)] at hξ
    simp [max_eq_left hξ.1]
  have hψ_deriv : HasDerivAt ψ (∑ a : Arc N.graph, N.cost a (f a) * (u a - x s₀ a)) 0 := by
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    have hcont : Continuous fun ξ : ℝ ↦ N.cost a (max ξ 0) :=
      (hreg.contDiffOn a).continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun ξ ↦ le_max_right ξ 0
    have hf0 : f a + (0 : ℝ) * (u a - x s₀ a) = f a := by ring
    have hint : HasDerivAt (fun z ↦ ∫ ξ in (0 : ℝ)..z, N.cost a (max ξ 0))
        (N.cost a (f a)) (f a + (0 : ℝ) * (u a - x s₀ a)) := by
      rw [hf0]
      simpa [max_eq_left (hue.feasible.arcFlow_nonneg a)] using
        (hcont.integral_hasStrictDerivAt 0 (f a)).hasDerivAt
    have haff : HasDerivAt (fun t : ℝ ↦ f a + t * (u a - x s₀ a)) (u a - x s₀ a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u a - x s₀ a) |>.const_add (f a)
    have hcomp := hint.comp (0 : ℝ) haff
    simpa [Function.comp_def] using hcomp
  exact hψ_deriv.hasDerivWithinAt.congr hψ_eq (hψ_eq 0 ⟨le_rfl, zero_le_one⟩)

private lemma soLinearized_le_of_isSystemOptimum
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj] (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) (s₀ : ↥N.origins) :
    LinearProgramming.IsPrimalOptimal (flowIncMatrix N) (fun v ↦ netDemand N d s₀.1 v)
      (fun a ↦ N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a)) (x s₀) := by
  refine isPrimalOptimal_of_lineDeriv hso.feasible (soObjective N) _
    (fun f' x' hf' ↦ hso.le_objective hf') fun u _ hf_t_nonneg ↦ ?_
  have hfun : (fun t : ℝ ↦ soObjective N (fun a ↦ f a + t * (u a - x s₀ a))) =
      fun t ↦ ∑ a : Arc N.graph,
        N.cost a (f a + t * (u a - x s₀ a)) * (f a + t * (u a - x s₀ a)) := by
    ext t; exact soObjective_def N _
  rw [hfun]
  refine HasDerivWithinAt.fun_sum fun a _ ↦ ?_
  have hmaps : Set.MapsTo (fun t ↦ f a + t * (u a - x s₀ a)) (Set.Icc 0 1) (Set.Ici 0) :=
    fun t ht ↦ hf_t_nonneg t ht a
  have hlin : HasDerivWithinAt (fun t ↦ f a + t * (u a - x s₀ a))
      (u a - x s₀ a) (Set.Icc 0 1) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ f a + t * (u a - x s₀ a)) (u a - x s₀ a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u a - x s₀ a) |>.const_add (f a)
    exact haff.hasDerivWithinAt
  have hf0 : f a + (0 : ℝ) * (u a - x s₀ a) = f a := by ring
  have houter : HasDerivWithinAt (fun t : ℝ ↦ N.cost a t * t)
      (N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a))
      (Set.Ici 0) (f a + (0 : ℝ) * (u a - x s₀ a)) := by
    rw [hf0]
    exact hasDerivWithinAt_soCostMul hreg a (hso.feasible.arcFlow_nonneg a)
  have hcomp := houter.comp 0 hlin hmaps
  simpa [Function.comp_def] using hcomp

private lemma clamp_sub_clamp_le {W x y w : ℝ} (hW : 0 ≤ W) (hw : 0 ≤ w) (hyx : y - x ≤ w) :
    max 0 (min W y) - max 0 (min W x) ≤ w := by
  rcases le_total (min W y) 0 with hy0 | hy0
  · rw [max_eq_left hy0]
    linarith [le_max_left (0 : ℝ) (min W x)]
  · rw [max_eq_right hy0]
    have h1 : min W y ≤ y := min_le_right W y
    have h2 : min W y ≤ W := min_le_left W y
    rcases le_total W x with hWx | hxW
    · rw [min_eq_left hWx, max_eq_right hW]
      linarith
    · rw [min_eq_right hxW]
      linarith [le_max_right (0 : ℝ) x]

omit [DecidableEq V] in
private lemma sum_weights_le_univ_of_nodup {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {w : Arc N.graph → ℝ} (hw : ∀ a, 0 ≤ w a) {u v : V}
    {q : TauCeti.ArrowWalk N.graph.AdjHom u v} (hnodup : q.arrows.Nodup) :
    (q.arrows.map fun e ↦ w ⟨(e.1, e.2.1), e.2.2.down⟩).sum ≤ ∑ a : Arc N.graph, w a := by
  classical
  let toArc : (Σ x y, N.graph.AdjHom x y) → Arc N.graph :=
    fun e ↦ ⟨(e.1, e.2.1), e.2.2.down⟩
  have hinj : Function.Injective toArc := by
    rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
    have hx : x₁ = x₂ := congrArg (fun a : Arc N.graph ↦ a.1.1) h
    have hy : y₁ = y₂ := congrArg (fun a : Arc N.graph ↦ a.1.2) h
    subst hx hy
    have he : e₁ = e₂ := by cases e₁; cases e₂; rfl
    subst he
    rfl
  have hnodup' : (q.arrows.map toArc).Nodup := hnodup.map hinj
  have hsum_eq : (q.arrows.map fun e ↦ w (toArc e)).sum =
      ((q.arrows.map toArc).map w).sum := by
    rw [List.map_map]; rfl
  rw [hsum_eq, ← List.sum_toFinset w hnodup']
  exact Finset.sum_le_univ_sum_of_nonneg hw

private lemma exists_clamped_multipliers_of_primalOptimal
    {N : TrafficNetwork V} [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hf : IsFeasibleFlow N d f x)
    (hacyc : ∀ s : ↥N.origins, (toAssignment N.graph (x s)).IsAcyclic)
    (w : Arc N.graph → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hopt : ∀ s : ↥N.origins, LinearProgramming.IsPrimalOptimal (flowIncMatrix N)
      (fun v ↦ netDemand N d s.1 v) w (x s))
    {W_max : ℝ} (hW : ∑ a : Arc N.graph, w a ≤ W_max) :
    ∃ τ : ↥N.origins → V → ℝ,
      (∀ s a, 0 ≤ w a + τ s a.1.1 - τ s a.1.2) ∧
      (∀ s a, (w a + τ s a.1.1 - τ s a.1.2) * x s a = 0) ∧
      (∀ s v, 0 ≤ τ s v ∧ τ s v ≤ W_max) := by
  have hW_nonneg : 0 ≤ W_max := (Finset.sum_nonneg fun a _ ↦ hw a).trans hW
  have hdual : ∀ s : ↥N.origins,
      ∃ π : V → ℝ, LinearProgramming.IsDualFeasible (flowIncMatrix N) w π ∧
        (fun v ↦ netDemand N d s.1 v) ⬝ᵥ π = w ⬝ᵥ x s :=
    fun s ↦ LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal (hopt s)
  choose π hπ_dual hπ_eq using hdual
  let τ : ↥N.origins → V → ℝ := fun s v ↦ max 0 (min W_max (-π s v - (-π s s.1)))
  refine ⟨τ, fun s a ↦ ?_, fun s a ↦ ?_, fun s v ↦ ?_⟩
  · have hfeas := hπ_dual s a
    rw [flowIncMatrix_transpose_mulVec] at hfeas
    have hclamp := clamp_sub_clamp_le hW_nonneg (hw a)
      (show (-π s a.1.2 - (-π s s.1)) - (-π s a.1.1 - (-π s s.1)) ≤ w a by linarith)
    dsimp [τ]
    linarith
  · have hcs := (LinearProgramming.complementary_slackness_iff
      ((hopt s).isPrimalFeasible) (hπ_dual s)).mp (hπ_eq s).symm
    rcases (hf.comFlow_nonneg s a).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
    · obtain ⟨t, p, hp, hmem, hp_pos⟩ :=
        exists_isPath_mem_arrows_of_comFlow_pos_of_isAcyclic hf hd (hacyc s) hpos
      obtain ⟨p₁, p₂, rfl⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
      have harrows_eq :
          (p₁.comp (((TauCeti.ArrowWalk.nil a.1.1).cons ⟨a.2⟩).comp p₂)).arrows =
            p₁.arrows ++ [⟨a.1.1, a.1.2, ⟨a.2⟩⟩] ++ p₂.arrows := by
        simp [List.append_assoc]
      have hp_nodup := hp.nodup_arrows
      rw [harrows_eq] at hp_nodup
      have hp₁_nodup : p₁.arrows.Nodup := (hp_nodup.of_append_left).of_append_left
      have hp₁c_nodup : (p₁.cons ⟨a.2⟩).arrows.Nodup := by
        rw [TauCeti.ArrowWalk.arrows_cons]
        exact hp_nodup.of_append_left
      have hslack0 : ∀ e ∈ (p₁.comp (((TauCeti.ArrowWalk.nil a.1.1).cons ⟨a.2⟩).comp p₂)).arrows,
          w ⟨(e.1, e.2.1), e.2.2.down⟩ + (-π s e.1) - (-π s e.2.1) = 0 := by
        intro e he
        have he_pos : 0 < x s ⟨(e.1, e.2.1), e.2.2.down⟩ := hp_pos e he
        have hcs_e := hcs ⟨(e.1, e.2.1), e.2.2.down⟩
        rw [LinearProgramming.dualSlack_apply, flowIncMatrix_transpose_mulVec] at hcs_e
        rcases mul_eq_zero.mp hcs_e with hz | hz
        · linarith
        · exact False.elim (he_pos.ne' hz)
      have htele_i : -π s a.1.1 - (-π s s.1) =
          (p₁.arrows.map fun e ↦ w ⟨(e.1, e.2.1), e.2.2.down⟩).sum :=
        sum_weights_along_arrowWalk w (-π s) p₁ fun e he ↦
          hslack0 e (by rw [harrows_eq]; simp [he])
      have htele_j : -π s a.1.2 - (-π s s.1) =
          ((p₁.cons ⟨a.2⟩).arrows.map fun e ↦ w ⟨(e.1, e.2.1), e.2.2.down⟩).sum :=
        sum_weights_along_arrowWalk w (-π s) (p₁.cons ⟨a.2⟩) fun e he ↦ by
          rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hslack0 e (by rw [harrows_eq]; simp [he])
          · exact hslack0 _ (by rw [harrows_eq]; simp)
      have hi_bounds : 0 ≤ -π s a.1.1 - (-π s s.1) ∧ -π s a.1.1 - (-π s s.1) ≤ W_max := by
        rw [htele_i]
        exact ⟨List.sum_nonneg fun r hr ↦ by
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact hw _,
          (sum_weights_le_univ_of_nodup hw hp₁_nodup).trans hW⟩
      have hj_bounds : 0 ≤ -π s a.1.2 - (-π s s.1) ∧ -π s a.1.2 - (-π s s.1) ≤ W_max := by
        rw [htele_j]
        exact ⟨List.sum_nonneg fun r hr ↦ by
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact hw _,
          (sum_weights_le_univ_of_nodup hw hp₁c_nodup).trans hW⟩
      have hτi : τ s a.1.1 = -π s a.1.1 - (-π s s.1) := by
        dsimp [τ]; rw [min_eq_right hi_bounds.2, max_eq_right hi_bounds.1]
      have hτj : τ s a.1.2 = -π s a.1.2 - (-π s s.1) := by
        dsimp [τ]; rw [min_eq_right hj_bounds.2, max_eq_right hj_bounds.1]
      have hzero := hslack0 ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ (by rw [harrows_eq]; simp)
      dsimp only at hzero
      have hrc : w a + τ s a.1.1 - τ s a.1.2 = 0 := by linarith
      rw [hrc, zero_mul]
  · dsimp [τ]
    exact ⟨le_max_left _ _, max_le hW_nonneg (min_le_left _ _)⟩

/-- Necessity of the UE KKT system (`eq:user-equi:kkt`) with nonnegative multipliers uniformly
bounded by any `W_max` dominating `∑ a, N.cost a (f a)`. -/
theorem exists_isUeKkt_of_isUserEquilibrium
    {N : TrafficNetwork V} (hreg : HasRegularCosts N) [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) {W_max : ℝ}
    (hW : ∑ a : Arc N.graph, N.cost a (f a) ≤ W_max) :
    ∃ τ : ↥N.origins → V → ℝ, IsUeKkt N d f x τ ∧ ∀ s v, 0 ≤ τ s v ∧ τ s v ≤ W_max := by
  obtain ⟨τ, hnonneg, hcomp, hbounds⟩ := exists_clamped_multipliers_of_primalOptimal hd
    hue.feasible (isAcyclic_of_isUserEquilibrium hreg hue)
    (fun a ↦ N.cost a (f a)) (fun a ↦ (hreg.pos a (hue.feasible.arcFlow_nonneg a)).le)
    (ueLinearized_le_of_isUserEquilibrium hreg hue) hW
  exact ⟨τ, isUeKkt_iff.mpr ⟨hue.feasible, fun s a ↦ by
    rw [ueReducedCost_def]
    exact ⟨hnonneg s a, hcomp s a⟩⟩, hbounds⟩

/-- Necessity of the SO KKT system (`eq:system-opt:kkt`) with nonnegative multipliers uniformly
bounded by any `W_max` dominating `∑ a, (c_a(f_a) + f_a c'_a(f_a))`. -/
theorem exists_isSoKkt_of_isSystemOptimum
    {N : TrafficNetwork V} (hreg : HasRegularCosts N) [DecidableRel N.graph.Adj]
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) {W_max : ℝ}
    (hW : ∑ a : Arc N.graph,
      (N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a)) ≤ W_max) :
    ∃ τ : ↥N.origins → V → ℝ, IsSoKkt N d f x τ ∧ ∀ s v, 0 ≤ τ s v ∧ τ s v ≤ W_max := by
  obtain ⟨τ, hnonneg, hcomp, hbounds⟩ := exists_clamped_multipliers_of_primalOptimal hd
    hso.feasible (isAcyclic_of_isSystemOptimum hreg hso)
    (fun a ↦ N.cost a (f a) + f a * derivWithin (N.cost a) (Set.Ici 0) (f a))
    (fun a ↦ (soMarginalCost_pos hreg a (hso.feasible.arcFlow_nonneg a)).le)
    (soLinearized_le_of_isSystemOptimum hreg hso) hW
  exact ⟨τ, isSoKkt_iff.mpr ⟨hso.feasible, fun s a ↦ by
    rw [soReducedCost_def]
    exact ⟨hnonneg s a, hcomp s a⟩⟩, hbounds⟩

/-- Nonnegative UE KKT multipliers (`prop:bound-tau`). -/
theorem exists_isUeKkt_nonneg_of_isUserEquilibrium
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hue : IsUserEquilibrium N d f x) :
    ∃ τ : ↥N.origins → V → ℝ, IsUeKkt N d f x τ ∧ ∀ s v, 0 ≤ τ s v := by
  classical
  obtain ⟨τ, hkkt, hbounds⟩ := exists_isUeKkt_of_isUserEquilibrium hreg hd hue le_rfl
  exact ⟨τ, hkkt, fun s v ↦ (hbounds s v).1⟩

/-- Nonnegative SO KKT multipliers (`prop:bound-tau`). -/
theorem exists_isSoKkt_nonneg_of_isSystemOptimum
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k)
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
    (hso : IsSystemOptimum N d f x) :
    ∃ τ : ↥N.origins → V → ℝ, IsSoKkt N d f x τ ∧ ∀ s v, 0 ≤ τ s v := by
  classical
  obtain ⟨τ, hkkt, hbounds⟩ := exists_isSoKkt_of_isSystemOptimum hreg hd hso le_rfl
  exact ⟨τ, hkkt, fun s v ↦ (hbounds s v).1⟩

/-- Equivalence between `ueFlowSet N d` and existence of UE KKT solutions. -/
theorem mem_ueFlowSet_iff_exists_isUeKkt
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) {f : Arc N.graph → ℝ} :
    f ∈ ueFlowSet N d ↔ ∃ x τ, IsUeKkt N d f x τ := by
  rw [mem_ueFlowSet_iff]
  constructor
  · rintro ⟨x, hue⟩
    obtain ⟨τ, hkkt, _⟩ := exists_isUeKkt_nonneg_of_isUserEquilibrium hreg hd hue
    exact ⟨x, τ, hkkt⟩
  · rintro ⟨x, τ, hkkt⟩
    exact ⟨x, isUserEquilibrium_of_isUeKkt hreg hkkt⟩

/-- Equivalence between `soFlowSet N d` and existence of SO KKT solutions. -/
theorem mem_soFlowSet_iff_exists_isSoKkt
    {N : TrafficNetwork V} (hreg : HasRegularCosts N)
    {d : ↥N.commodities → ℝ} (hd : ∀ k, 0 ≤ d k) {f : Arc N.graph → ℝ} :
    f ∈ soFlowSet N d ↔ ∃ x τ, IsSoKkt N d f x τ := by
  rw [mem_soFlowSet_iff]
  constructor
  · rintro ⟨x, hso⟩
    obtain ⟨τ, hkkt, _⟩ := exists_isSoKkt_nonneg_of_isSystemOptimum hreg hd hso
    exact ⟨x, τ, hkkt⟩
  · rintro ⟨x, τ, hkkt⟩
    exact ⟨x, isSystemOptimum_of_isSoKkt hreg hkkt⟩

end PrimalLinearization

end KktNecessityAndBounds

end Papers.arxiv_2608_18708
