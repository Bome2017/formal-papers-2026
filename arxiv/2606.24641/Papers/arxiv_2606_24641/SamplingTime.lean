module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2606_24641.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sampling-Time Sensitivity and Coupled Trajectory Bounds for SMART-MPC

This module formalizes the continuous-time reduced flow, discrete-time reduced dynamics,
uniform-in-sampling-time Lipschitz bounds for the sampled slow, fast, and reduced subsystems, and
coupled trajectory deviation bounds used in the boundary-layer, reduced-system, and composite
Lyapunov analyses of `arXiv:2606.24641`, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24641.IsReducedFlow`, `Papers.arxiv_2606_24641.sampledReduced`,
  `Papers.arxiv_2606_24641.reducedFlow_unique`, `Papers.arxiv_2606_24641.sampledReduced_eq_flow`
- `Papers.arxiv_2606_24641.reducedField_lipschitz`,
  `Papers.arxiv_2606_24641.flow_diff_bound`,
  `Papers.arxiv_2606_24641.sampledSlow_lip_fast_input`,
  `Papers.arxiv_2606_24641.sampledFast_lip_fast_input`
- `Papers.arxiv_2606_24641.lemma_single_int`
- `Papers.arxiv_2606_24641.flow_fst_sub_init_le`,
  `Papers.arxiv_2606_24641.sampledSlow_sub_init_le`,
  `Papers.arxiv_2606_24641.flow_snd_manifold_dev_le`,
  `Papers.arxiv_2606_24641.sampledFast_manifold_dev_le`,
  `Papers.arxiv_2606_24641.sampledSlow_sub_sampledReduced_le`

## Source correspondence

- `1st_sbm_arxiv_subopt_mpc.tex` Section 4.1 and Appendix B:
  - Equation `(20)`: `IsReducedFlow`, `sampledReduced`
  - Lemma 1, equations `(21a)`–`(21c)`: `lemma_single_int`
  - Auxiliary coupled trajectory estimates for the boundary-layer and composite Lyapunov analyses:
    `flow_fst_sub_init_le`, `sampledSlow_sub_init_le`, `flow_snd_manifold_dev_le`,
    `sampledFast_manifold_dev_le`, `sampledSlow_sub_sampledReduced_le`
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_24641

/-! ### 1. Private Norm and Continuity Helpers -/

section PrivateHelpers

private theorem norm_triple_toLp_le_add {A B C : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup C] (a : A) (b : B) (c : C) :
    ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖ ≤ ‖WithLp.toLp 2 (a, b)‖ + ‖c‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (a, b)), norm_nonneg c]

private theorem norm_triple_toLp_le_sum {A B C : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup C] (a : A) (b : B) (c : C) :
    ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  calc ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖
    _ ≤ ‖WithLp.toLp 2 (a, b)‖ + ‖c‖ := norm_triple_toLp_le_add a b c
    _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := add_le_add_left (norm_toLp_two_le_add a b) _

private theorem add_mul_norm_le_sqrt_mul_toLp {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (c₁ c₂ : ℝ) (a : A) (b : B) :
    c₁ * ‖a‖ + c₂ * ‖b‖ ≤ Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * ‖WithLp.toLp 2 (a, b)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [sq_nonneg (c₁ * ‖b‖ - c₂ * ‖a‖)]

private theorem alpha_mul_delta_le {L₁ L₂ η δ δ_bar : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hη : 0 < η) (hδ : 0 < δ) (hδ_le : δ ≤ δ_bar) :
    Real.sqrt (L₁ ^ 2 + (L₂ / (η * δ)) ^ 2) * δ ≤
      Real.sqrt (L₁ ^ 2 * δ_bar ^ 2 + (L₂ / η) ^ 2) := by
  have h1 : Real.sqrt (L₁ ^ 2 + (L₂ / (η * δ)) ^ 2) * δ =
      Real.sqrt ((L₁ ^ 2 + (L₂ / (η * δ)) ^ 2) * δ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
  rw [h1]
  refine Real.sqrt_le_sqrt ?_
  have h2 : (L₁ ^ 2 + (L₂ / (η * δ)) ^ 2) * δ ^ 2 = L₁ ^ 2 * δ ^ 2 + (L₂ / η) ^ 2 := by
    field_simp [hη.ne', hδ.ne']
  rw [h2]
  have hsq : δ ^ 2 ≤ δ_bar ^ 2 := by nlinarith
  nlinarith [sq_nonneg L₁]

private theorem continuousOn_fc_along_flow {E F U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ P.domX) {ξ : F} (hξ : ξ ∈ P.domXi)
    {u : U} (hu : u ∈ P.domU) {δ : ℝ} :
    ContinuousOn (fun s ↦ P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) (Set.Icc 0 δ) := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      (P.flow ε x ξ u s).1 ∈ P.domX ∧ (P.flow ε x ξ u s).2 ∈ P.domXi :=
    fun s hs ↦ hFlow.flow_mem hε hx hξ hu hs.1
  have hcont_flow : ContinuousOn (fun s ↦ P.flow ε x ξ u s) (Set.Icc 0 δ) :=
    (hFlow.flow_continuousOn hε hx hξ hu).mono Set.Icc_subset_Ici_self
  rw [Metric.continuousOn_iff]
  intro s hs e he
  have hLpos : 0 < hLip.L_fc := hLip.L_fc_pos
  obtain ⟨d, hd, hball⟩ := Metric.continuousOn_iff.mp hcont_flow s hs (e / (2 * hLip.L_fc))
    (by positivity)
  refine ⟨d, hd, fun t ht htd ↦ ?_⟩
  have hlip := hLip.fc_lipschitz (hmem t ht).1 (hmem s hs).1 (hmem t ht).2 (hmem s hs).2 hu hu
  have hdist := hball t ht htd
  rw [Prod.dist_eq] at hdist
  have h1 : ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ < e / (2 * hLip.L_fc) := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hdist
  have h2 : ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ < e / (2 * hLip.L_fc) := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hdist
  have hnorm_le : ‖WithLp.toLp 2 ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1,
      WithLp.toLp 2 ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2, u - u))‖ ≤
      ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
        ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ := by
    have htri := norm_triple_toLp_le_sum ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1)
      ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2) (u - u)
    simpa [sub_self] using htri
  rw [dist_eq_norm]
  calc ‖P.fc (P.flow ε x ξ u t).1 (P.flow ε x ξ u t).2 u -
          P.fc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u‖
    _ ≤ hLip.L_fc * (‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
          ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖) :=
        hlip.trans (mul_le_mul_of_nonneg_left hnorm_le hLpos.le)
    _ < hLip.L_fc * (e / (2 * hLip.L_fc) + e / (2 * hLip.L_fc)) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) hLpos
    _ = e := by field_simp [hLpos.ne']; ring

private theorem continuousOn_gc_along_flow {E F U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ P.domX) {ξ : F} (hξ : ξ ∈ P.domXi)
    {u : U} (hu : u ∈ P.domU) {δ : ℝ} :
    ContinuousOn (fun s ↦ P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u) (Set.Icc 0 δ) := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      (P.flow ε x ξ u s).1 ∈ P.domX ∧ (P.flow ε x ξ u s).2 ∈ P.domXi :=
    fun s hs ↦ hFlow.flow_mem hε hx hξ hu hs.1
  have hcont_flow : ContinuousOn (fun s ↦ P.flow ε x ξ u s) (Set.Icc 0 δ) :=
    (hFlow.flow_continuousOn hε hx hξ hu).mono Set.Icc_subset_Ici_self
  rw [Metric.continuousOn_iff]
  intro s hs e he
  have hLpos : 0 < hLip.L_gc := hLip.L_gc_pos
  obtain ⟨d, hd, hball⟩ := Metric.continuousOn_iff.mp hcont_flow s hs (e / (2 * hLip.L_gc))
    (by positivity)
  refine ⟨d, hd, fun t ht htd ↦ ?_⟩
  have hlip := hLip.gc_lipschitz (hmem t ht).1 (hmem s hs).1 (hmem t ht).2 (hmem s hs).2 hu hu
  have hdist := hball t ht htd
  rw [Prod.dist_eq] at hdist
  have h1 : ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ < e / (2 * hLip.L_gc) := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hdist
  have h2 : ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ < e / (2 * hLip.L_gc) := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hdist
  have hnorm_le : ‖WithLp.toLp 2 ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1,
      WithLp.toLp 2 ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2, u - u))‖ ≤
      ‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
        ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖ := by
    have htri := norm_triple_toLp_le_sum ((P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1)
      ((P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2) (u - u)
    simpa [sub_self] using htri
  rw [dist_eq_norm]
  calc ‖P.gc (P.flow ε x ξ u t).1 (P.flow ε x ξ u t).2 u -
          P.gc (P.flow ε x ξ u s).1 (P.flow ε x ξ u s).2 u‖
    _ ≤ hLip.L_gc * (‖(P.flow ε x ξ u t).1 - (P.flow ε x ξ u s).1‖ +
          ‖(P.flow ε x ξ u t).2 - (P.flow ε x ξ u s).2‖) :=
        hlip.trans (mul_le_mul_of_nonneg_left hnorm_le hLpos.le)
    _ < hLip.L_gc * (e / (2 * hLip.L_gc) + e / (2 * hLip.L_gc)) :=
        mul_lt_mul_of_pos_left (add_lt_add h1 h2) hLpos
    _ = e := by field_simp [hLpos.ne']; ring

end PrivateHelpers

/-! ### 2. Continuous-Time Reduced Flow and Sampled Reduced Dynamics -/

section ReducedFlow

/-- Specification that `xR : ℝ → E` is a continuous-time solution of the reduced dynamics
`ẋ = f_R^c(x, u)` on `[0, δ]` with initial condition `xR 0 = x` remaining in `P.domX`. -/
@[expose] def IsReducedFlow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PlantDynamics E F U) (xiEq : E → U → F) (x : E) (u : U) (δ : ℝ)
    (xR : ℝ → E) : Prop :=
  xR 0 = x ∧
  ContinuousOn xR (Set.Icc 0 δ) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) δ, xR s ∈ P.domX) ∧
  ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt xR (reducedField P xiEq (xR s) u) (Set.Ici s) s

/-- Definitional equality for `IsReducedFlow`. -/
theorem isReducedFlow_def {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PlantDynamics E F U) (xiEq : E → U → F) (x : E) (u : U) (δ : ℝ)
    (xR : ℝ → E) :
    IsReducedFlow P xiEq x u δ xR =
      (xR 0 = x ∧
        ContinuousOn xR (Set.Icc 0 δ) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) δ, xR s ∈ P.domX) ∧
        ∀ s ∈ Set.Ico (0 : ℝ) δ,
          HasDerivWithinAt xR (reducedField P xiEq (xR s) u) (Set.Ici s) s) := rfl

/-- Unfolded characterization of `IsReducedFlow`. -/
@[simp, grind =]
theorem isReducedFlow_iff {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : PlantDynamics E F U} {xiEq : E → U → F} {x : E} {u : U} {δ : ℝ} {xR : ℝ → E} :
    IsReducedFlow P xiEq x u δ xR ↔
      xR 0 = x ∧
      ContinuousOn xR (Set.Icc 0 δ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) δ, xR s ∈ P.domX) ∧
      ∀ s ∈ Set.Ico (0 : ℝ) δ,
        HasDerivWithinAt xR (reducedField P xiEq (xR s) u) (Set.Ici s) s := Iff.rfl

/-- Discrete-time reduced dynamics `f_R(x, u, δ) := x + ∫ s in 0..δ, f_R^c(xR s, u)` along a
continuous-time reduced flow `xR`. -/
@[expose] noncomputable def sampledReduced {E F U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : PlantDynamics E F U) (xiEq : E → U → F) (x : E) (u : U) (δ : ℝ)
    (xR : ℝ → E) : E :=
  x + ∫ s in (0 : ℝ)..δ, reducedField P xiEq (xR s) u

/-- Definitional equality for `sampledReduced`. -/
theorem sampledReduced_def {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PlantDynamics E F U) (xiEq : E → U → F) (x : E) (u : U) (δ : ℝ) (xR : ℝ → E) :
    sampledReduced P xiEq x u δ xR =
      x + ∫ s in (0 : ℝ)..δ, reducedField P xiEq (xR s) u := rfl

/-- Joint Lipschitz continuity of the reduced vector field `f_R^c(x, u) = f^c(x, ξ^{eq}(x, u), u)`
on `P.domX × P.domU`. -/
theorem reducedField_lipschitz {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    {x x' : E} (hx : x ∈ P.domX) (hx' : x' ∈ P.domX)
    {u u' : U} (hu : u ∈ P.domU) (hu' : u' ∈ P.domU) :
    ‖reducedField P hFast.xiEq x u - reducedField P hFast.xiEq x' u'‖ ≤
      hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * ‖WithLp.toLp 2 (x - x', u - u')‖ := by
  have hfc := hLip.fc_lipschitz hx hx' (hFast.xiEq_mem hx hu) (hFast.xiEq_mem hx' hu') hu hu'
  have hxi := hFast.xiEq_lipschitz hx hx' hu hu'
  have hnorm : ‖WithLp.toLp 2 (x - x', WithLp.toLp 2 (hFast.xiEq x u - hFast.xiEq x' u', u - u'))‖ ≤
      Real.sqrt (1 + hFast.L_xi ^ 2) * ‖WithLp.toLp 2 (x - x', u - u')‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    have hxi_sq : ‖hFast.xiEq x u - hFast.xiEq x' u'‖ ^ 2 ≤
        hFast.L_xi ^ 2 * (‖x - x'‖ ^ 2 + ‖u - u'‖ ^ 2) := by
      have hsq : ‖hFast.xiEq x u - hFast.xiEq x' u'‖ ^ 2 ≤
          (hFast.L_xi * ‖WithLp.toLp 2 (x - x', u - u')‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxi 2
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at hsq
      simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using hsq
    linarith
  calc ‖reducedField P hFast.xiEq x u - reducedField P hFast.xiEq x' u'‖
    _ = ‖P.fc x (hFast.xiEq x u) u - P.fc x' (hFast.xiEq x' u') u'‖ := rfl
    _ ≤ hLip.L_fc *
          ‖WithLp.toLp 2 (x - x', WithLp.toLp 2 (hFast.xiEq x u - hFast.xiEq x' u', u - u'))‖ := hfc
    _ ≤ hLip.L_fc * (Real.sqrt (1 + hFast.L_xi ^ 2) * ‖WithLp.toLp 2 (x - x', u - u')‖) :=
        mul_le_mul_of_nonneg_left hnorm hLip.L_fc_pos.le
    _ = hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * ‖WithLp.toLp 2 (x - x', u - u')‖ := by ring

/-- State Lipschitz continuity of `y ↦ reducedField P hFast.xiEq y u` on `P.domX` for fixed
`u ∈ P.domU`. -/
theorem reducedField_lipschitzOnWith {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    {u : U} (hu : u ∈ P.domU) :
    LipschitzOnWith
      (NNReal.mk (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2))
        (mul_nonneg hLip.L_fc_pos.le (Real.sqrt_nonneg _)))
      (fun y ↦ reducedField P hFast.xiEq y u) P.domX := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy y' hy'
  have h := reducedField_lipschitz hLip hFast hy hy' hu hu
  have hnorm : ‖WithLp.toLp 2 (y - y', u - u)‖ = ‖y - y'‖ := by
    refine le_antisymm ?_ (norm_fst_le_toLp_two _ _)
    have htri := norm_toLp_two_le_add (y - y') (u - u)
    simp [sub_self] at htri ⊢
  rw [hnorm] at h
  simpa [dist_eq_norm] using h

private theorem continuousOn_reducedField_along_flow {E F U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    {x : E} {u : U} (hu : u ∈ P.domU) {δ : ℝ} {xR : ℝ → E}
    (hxR : IsReducedFlow P hFast.xiEq x u δ xR) :
    ContinuousOn (fun s ↦ reducedField P hFast.xiEq (xR s) u) (Set.Icc 0 δ) :=
  (reducedField_lipschitzOnWith hLip hFast hu).continuousOn.comp hxR.2.1 (fun s hs ↦ hxR.2.2.1 s hs)

/-- Uniqueness of continuous-time reduced flows on `[0, δ]` with the same initial state and
constant input. -/
theorem reducedFlow_unique {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    {x : E} {u : U} (hu : u ∈ P.domU) {δ : ℝ} {xR₁ xR₂ : ℝ → E}
    (hxR₁ : IsReducedFlow P hFast.xiEq x u δ xR₁)
    (hxR₂ : IsReducedFlow P hFast.xiEq x u δ xR₂) :
    Set.EqOn xR₁ xR₂ (Set.Icc 0 δ) :=
  ODE_solution_unique_of_mem_Icc_right
    (fun _ _ ↦ reducedField_lipschitzOnWith hLip hFast hu)
    hxR₁.2.1 hxR₁.2.2.2 (fun s hs ↦ hxR₁.2.2.1 s ⟨hs.1, hs.2.le⟩)
    hxR₂.2.1 hxR₂.2.2.2 (fun s hs ↦ hxR₂.2.2.1 s ⟨hs.1, hs.2.le⟩)
    (hxR₁.1.trans hxR₂.1.symm)

/-- The sampled reduced state is independent of the choice of reduced flow witness on `[0, δ]`. -/
theorem sampledReduced_congr_flow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    {x : E} {u : U} (hu : u ∈ P.domU) {δ : ℝ} (hδ : 0 ≤ δ) {xR₁ xR₂ : ℝ → E}
    (hxR₁ : IsReducedFlow P hFast.xiEq x u δ xR₁)
    (hxR₂ : IsReducedFlow P hFast.xiEq x u δ xR₂) :
    sampledReduced P hFast.xiEq x u δ xR₁ = sampledReduced P hFast.xiEq x u δ xR₂ := by
  have heq := reducedFlow_unique hLip hFast hu hxR₁ hxR₂
  rw [sampledReduced_def, sampledReduced_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hδ] at hs
  rw [heq hs]

/-- Under completeness of `E`, the integral definition of `sampledReduced` recovers `xR δ`. -/
theorem sampledReduced_eq_flow {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    {x : E} {u : U} (hu : u ∈ P.domU) {δ : ℝ} (hδ : 0 ≤ δ) {xR : ℝ → E}
    (hxR : IsReducedFlow P hFast.xiEq x u δ xR) :
    sampledReduced P hFast.xiEq x u δ xR = xR δ := by
  have hint : IntervalIntegrable (fun s ↦ reducedField P hFast.xiEq (xR s) u) volume 0 δ :=
    (continuousOn_reducedField_along_flow hLip hFast hu hxR).intervalIntegrable_of_Icc hδ
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      HasDerivWithinAt xR (reducedField P hFast.xiEq (xR s) u) (Set.Ioi s) s :=
    fun s hs ↦ (hxR.2.2.2 s ⟨hs.1.le, hs.2⟩).mono Set.Ioi_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hδ hxR.2.1 hderiv hint
  rw [sampledReduced_def, hftc, hxR.1]
  abel

end ReducedFlow

/-! ### 3. Coupled Plant Sensitivity and Uniform Sampling-Time Bounds -/

section PlantSensitivity

/-- Coupled Grönwall sensitivity bound between two continuous-time plant flows on `[0, δ]`. -/
theorem flow_diff_bound {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {ε : ℝ} (hε : 0 < ε)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ P.domX) (hx₂ : x₂ ∈ P.domX)
    {ξ₁ ξ₂ : F} (hξ₁ : ξ₁ ∈ P.domXi) (hξ₂ : ξ₂ ∈ P.domXi)
    {u₁ u₂ : U} (hu₁ : u₁ ∈ P.domU) (hu₂ : u₂ ∈ P.domU)
    {δ : ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) δ) :
    ‖WithLp.toLp 2 ((P.flow ε x₁ ξ₁ u₁ s).1 - (P.flow ε x₂ ξ₂ u₂ s).1,
        (P.flow ε x₁ ξ₁ u₁ s).2 - (P.flow ε x₂ ξ₂ u₂ s).2)‖ ≤
      Real.exp (Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / ε) ^ 2) * s) *
        ‖WithLp.toLp 2 (x₁ - x₂, ξ₁ - ξ₂)‖ +
      ‖u₁ - u₂‖ *
        (Real.exp (Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / ε) ^ 2) * s) - 1) := by
  let eL := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
  let φ : ℝ → WithLp 2 (E × F) :=
    fun t ↦ eL (P.flow ε x₁ ξ₁ u₁ t - P.flow ε x₂ ξ₂ u₂ t)
  let φ' : ℝ → WithLp 2 (E × F) :=
    fun t ↦ eL
      (P.fc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
          P.fc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂,
        ε⁻¹ • P.gc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
          ε⁻¹ • P.gc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂)
  let α : ℝ := Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / ε) ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity [hLip.L_fc_pos])
  have hcont : ContinuousOn φ (Set.Icc 0 δ) :=
    (eL.continuous.comp_continuousOn
      ((hFlow.flow_continuousOn hε hx₁ hξ₁ hu₁).sub
        (hFlow.flow_continuousOn hε hx₂ hξ₂ hu₂))).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt φ (φ' t) (Set.Ici t) t := by
    intro t ht
    have hdiff := (hFlow.flow_hasDerivWithinAt hε hx₁ hξ₁ hu₁ t ht.1).sub
      (hFlow.flow_hasDerivWithinAt hε hx₂ hξ₂ hu₂ t ht.1)
    exact (eL.hasFDerivAt.comp_hasDerivWithinAt t hdiff).mono (Set.Ici_subset_Ici.mpr ht.1)
  have hinit : ‖φ 0‖ ≤ ‖WithLp.toLp 2 (x₁ - x₂, ξ₁ - ξ₂)‖ := by
    change ‖WithLp.toLp 2 ((P.flow ε x₁ ξ₁ u₁ 0).1 - (P.flow ε x₂ ξ₂ u₂ 0).1,
        (P.flow ε x₁ ξ₁ u₁ 0).2 - (P.flow ε x₂ ξ₂ u₂ 0).2)‖ ≤ _
    rw [hFlow.flow_zero hε hx₁ hξ₁ hu₁, hFlow.flow_zero hε hx₂ hξ₂ hu₂]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) δ, ‖φ' t‖ ≤ α * ‖φ t‖ + α * ‖u₁ - u₂‖ := by
    intro t ht
    have hm₁ := hFlow.flow_mem hε hx₁ hξ₁ hu₁ ht.1
    have hm₂ := hFlow.flow_mem hε hx₂ hξ₂ hu₂ ht.1
    have hfc := hLip.fc_lipschitz hm₁.1 hm₂.1 hm₁.2 hm₂.2 hu₁ hu₂
    have hgc := hLip.gc_lipschitz hm₁.1 hm₂.1 hm₁.2 hm₂.2 hu₁ hu₂
    let d : ℝ := ‖WithLp.toLp 2 ((P.flow ε x₁ ξ₁ u₁ t).1 - (P.flow ε x₂ ξ₂ u₂ t).1,
      WithLp.toLp 2 ((P.flow ε x₁ ξ₁ u₁ t).2 - (P.flow ε x₂ ξ₂ u₂ t).2, u₁ - u₂))‖
    have hφ'_le : ‖φ' t‖ ≤ α * d := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      change ‖WithLp.toLp 2
          (P.fc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
              P.fc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂,
            ε⁻¹ • P.gc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
              ε⁻¹ • P.gc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂)‖ ^ 2 ≤ _
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      have hfc_sq : ‖P.fc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
            P.fc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂‖ ^ 2 ≤
          hLip.L_fc ^ 2 * d ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hfc 2
      have hgc_sq : (ε⁻¹ * ‖P.gc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
            P.gc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂‖) ^ 2 ≤
          (hLip.L_gc / ε) ^ 2 * d ^ 2 := by
        have hgc' : ε⁻¹ * ‖P.gc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
              P.gc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂‖ ≤
            (hLip.L_gc / ε) * d := by
          calc ε⁻¹ * ‖P.gc (P.flow ε x₁ ξ₁ u₁ t).1 (P.flow ε x₁ ξ₁ u₁ t).2 u₁ -
                  P.gc (P.flow ε x₂ ξ₂ u₂ t).1 (P.flow ε x₂ ξ₂ u₂ t).2 u₂‖
            _ ≤ ε⁻¹ * (hLip.L_gc * d) := mul_le_mul_of_nonneg_left hgc (inv_nonneg.mpr hε.le)
            _ = (hLip.L_gc / ε) * d := by ring
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hgc' 2
      linarith
    have hd_le : d ≤ ‖φ t‖ + ‖u₁ - u₂‖ := by
      have htri := norm_triple_toLp_le_add
        ((P.flow ε x₁ ξ₁ u₁ t).1 - (P.flow ε x₂ ξ₂ u₂ t).1)
        ((P.flow ε x₁ ξ₁ u₁ t).2 - (P.flow ε x₂ ξ₂ u₂ t).2) (u₁ - u₂)
      have hφt : φ t = WithLp.toLp 2
          ((P.flow ε x₁ ξ₁ u₁ t).1 - (P.flow ε x₂ ξ₂ u₂ t).1,
            (P.flow ε x₁ ξ₁ u₁ t).2 - (P.flow ε x₂ ξ₂ u₂ t).2) := rfl
      simpa only [d, hφt] using htri
    calc ‖φ' t‖
      _ ≤ α * d := hφ'_le
      _ ≤ α * (‖φ t‖ + ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left hd_le hα_pos.le
      _ = α * ‖φ t‖ + α * ‖u₁ - u₂‖ := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound s hs
  rw [sub_zero, gronwallBound_of_K_ne_0 hα_pos.ne'] at hgron
  have hφs : φ s = WithLp.toLp 2
      ((P.flow ε x₁ ξ₁ u₁ s).1 - (P.flow ε x₂ ξ₂ u₂ s).1,
        (P.flow ε x₁ ξ₁ u₁ s).2 - (P.flow ε x₂ ξ₂ u₂ s).2) := rfl
  have hsimp : ‖WithLp.toLp 2 (x₁ - x₂, ξ₁ - ξ₂)‖ * Real.exp (α * s) +
      α * ‖u₁ - u₂‖ / α * (Real.exp (α * s) - 1) =
      Real.exp (α * s) * ‖WithLp.toLp 2 (x₁ - x₂, ξ₁ - ξ₂)‖ +
        ‖u₁ - u₂‖ * (Real.exp (α * s) - 1) := by
    field_simp [hα_pos.ne']
  simpa only [hφs, hsimp] using hgron

/-- Uniform-in-sampling-time Lipschitz bound for `sampledSlow` with respect to `(ξ, u)` when
`ε = η * δ` and `δ ∈ (0, δ_bar₁)`. -/
theorem sampledSlow_lip_fast_input {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {η δ_bar₁ δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ_lt : δ < δ_bar₁)
    {x : E} (hx : x ∈ P.domX) {ξ ξ' : F} (hξ : ξ ∈ P.domXi) (hξ' : ξ' ∈ P.domXi)
    {u u' : U} (hu : u ∈ P.domU) (hu' : u' ∈ P.domU) :
    ‖sampledSlow P (η * δ) x ξ u δ - sampledSlow P (η * δ) x ξ' u' δ‖ ≤
      δ * hLip.L_fc *
        Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) *
        (‖ξ - ξ'‖ + ‖u - u'‖) := by
  have hε : 0 < η * δ := mul_pos hη hδ
  have hint₁ : IntervalIntegrable
      (fun s ↦ P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u) volume 0 δ :=
    (continuousOn_fc_along_flow hFlow hLip hε hx hξ hu).intervalIntegrable_of_Icc hδ.le
  have hint₂ : IntervalIntegrable
      (fun s ↦ P.fc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u') volume 0 δ :=
    (continuousOn_fc_along_flow hFlow hLip hε hx hξ' hu').intervalIntegrable_of_Icc hδ.le
  rw [sampledSlow_def, sampledSlow_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hint₁ hint₂]
  let E_exp : ℝ := Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2))
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
          P.fc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u'‖ ≤
        hLip.L_fc * E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
    have hm₁ := hFlow.flow_mem hε hx hξ hu hs_icc.1
    have hm₂ := hFlow.flow_mem hε hx hξ' hu' hs_icc.1
    have hfc := hLip.fc_lipschitz hm₁.1 hm₂.1 hm₁.2 hm₂.2 hu hu'
    have htri := norm_triple_toLp_le_add
      ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1)
      ((P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2) (u - u')
    have hgron := flow_diff_bound hFlow hLip hε hx hx hξ hξ' hu hu' hs_icc
    have hzero : ‖WithLp.toLp 2 (x - x, ξ - ξ')‖ = ‖ξ - ξ'‖ := by
      refine le_antisymm ?_ (norm_snd_le_toLp_two _ _)
      have htri := norm_toLp_two_le_add (x - x) (ξ - ξ')
      simp [sub_self] at htri ⊢
    rw [hzero] at hgron
    have hexp_le : Real.exp (Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * s) ≤
        E_exp := by
      refine Real.exp_le_exp.mpr ?_
      calc Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * s
        _ ≤ Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * δ :=
            mul_le_mul_of_nonneg_left hs_icc.2 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2) :=
            alpha_mul_delta_le hLip.L_fc_pos hLip.L_gc_pos hη hδ hδ_lt.le
    have hsum : ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1,
        (P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2)‖ + ‖u - u'‖ ≤
        E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) := by
      calc ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1,
            (P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2)‖ + ‖u - u'‖
        _ ≤ Real.exp (Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * s) *
              (‖ξ - ξ'‖ + ‖u - u'‖) := by linarith
        _ ≤ E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
    calc ‖P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
            P.fc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u'‖
      _ ≤ hLip.L_fc * (‖WithLp.toLp 2
            ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1,
              (P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2)‖ + ‖u - u'‖) :=
          hfc.trans (mul_le_mul_of_nonneg_left htri hLip.L_fc_pos.le)
      _ ≤ hLip.L_fc * (E_exp * (‖ξ - ξ'‖ + ‖u - u'‖)) :=
          mul_le_mul_of_nonneg_left hsum hLip.L_fc_pos.le
      _ = hLip.L_fc * E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hδ] at hint_le
  linarith

/-- Uniform-in-sampling-time Lipschitz bound for `sampledFast` with respect to `(ξ, u)` when
`ε = η * δ` and `δ ∈ (0, δ_bar₁)`. -/
theorem sampledFast_lip_fast_input {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    {η δ_bar₁ δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ_lt : δ < δ_bar₁)
    {x : E} (hx : x ∈ P.domX) {ξ ξ' : F} (hξ : ξ ∈ P.domXi) (hξ' : ξ' ∈ P.domXi)
    {u u' : U} (hu : u ∈ P.domU) (hu' : u' ∈ P.domU) :
    ‖sampledFast P (η * δ) x ξ u δ - sampledFast P (η * δ) x ξ' u' δ‖ ≤
      (1 + (hLip.L_gc / η) *
        Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2))) *
        ‖ξ - ξ'‖ +
      (hLip.L_gc / η) *
        Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) *
        ‖u - u'‖ := by
  have hε : 0 < η * δ := mul_pos hη hδ
  have hint₁ : IntervalIntegrable
      (fun s ↦ (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u)
      volume 0 δ :=
    ((continuousOn_gc_along_flow hFlow hLip hε hx hξ hu).const_smul
      (η * δ)⁻¹).intervalIntegrable_of_Icc hδ.le
  have hint₂ : IntervalIntegrable
      (fun s ↦ (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u')
      volume 0 δ :=
    ((continuousOn_gc_along_flow hFlow hLip hε hx hξ' hu').const_smul
      (η * δ)⁻¹).intervalIntegrable_of_Icc hδ.le
  rw [sampledFast_def, sampledFast_def]
  have hsplit : (ξ + ∫ s in (0 : ℝ)..δ,
      (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u) -
      (ξ' + ∫ s in (0 : ℝ)..δ,
        (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u') =
      (ξ - ξ') + ∫ s in (0 : ℝ)..δ,
        ((η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
          (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u') := by
    rw [intervalIntegral.integral_sub hint₁ hint₂]
    abel
  rw [hsplit]
  let E_exp : ℝ := Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2))
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖(η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
          (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u'‖ ≤
        (hLip.L_gc / (η * δ)) * E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
    have hm₁ := hFlow.flow_mem hε hx hξ hu hs_icc.1
    have hm₂ := hFlow.flow_mem hε hx hξ' hu' hs_icc.1
    have hgc := hLip.gc_lipschitz hm₁.1 hm₂.1 hm₁.2 hm₂.2 hu hu'
    have htri := norm_triple_toLp_le_add
      ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1)
      ((P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2) (u - u')
    have hgron := flow_diff_bound hFlow hLip hε hx hx hξ hξ' hu hu' hs_icc
    have hzero : ‖WithLp.toLp 2 (x - x, ξ - ξ')‖ = ‖ξ - ξ'‖ := by
      refine le_antisymm ?_ (norm_snd_le_toLp_two _ _)
      have htri := norm_toLp_two_le_add (x - x) (ξ - ξ')
      simp [sub_self] at htri ⊢
    rw [hzero] at hgron
    have hexp_le : Real.exp (Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * s) ≤
        E_exp := by
      refine Real.exp_le_exp.mpr ?_
      calc Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * s
        _ ≤ Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * δ :=
            mul_le_mul_of_nonneg_left hs_icc.2 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2) :=
            alpha_mul_delta_le hLip.L_fc_pos hLip.L_gc_pos hη hδ hδ_lt.le
    have hsum : ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1,
        (P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2)‖ + ‖u - u'‖ ≤
        E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) := by
      calc ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1,
            (P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2)‖ + ‖u - u'‖
        _ ≤ Real.exp (Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2) * s) *
              (‖ξ - ξ'‖ + ‖u - u'‖) := by linarith
        _ ≤ E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    calc (η * δ)⁻¹ * ‖P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
            P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u'‖
      _ ≤ (η * δ)⁻¹ * (hLip.L_gc * (‖WithLp.toLp 2
            ((P.flow (η * δ) x ξ u s).1 - (P.flow (η * δ) x ξ' u' s).1,
              (P.flow (η * δ) x ξ u s).2 - (P.flow (η * δ) x ξ' u' s).2)‖ + ‖u - u'‖)) :=
          mul_le_mul_of_nonneg_left
            (hgc.trans (mul_le_mul_of_nonneg_left htri hLip.L_gc_pos.le))
            (inv_nonneg.mpr hε.le)
      _ ≤ (η * δ)⁻¹ * (hLip.L_gc * (E_exp * (‖ξ - ξ'‖ + ‖u - u'‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hLip.L_gc_pos.le)
            (inv_nonneg.mpr hε.le)
      _ = (hLip.L_gc / (η * δ)) * E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hδ] at hint_le
  have hcancel : (hLip.L_gc / (η * δ)) * E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) * δ =
      (hLip.L_gc / η) * E_exp * ‖ξ - ξ'‖ + (hLip.L_gc / η) * E_exp * ‖u - u'‖ := by
    field_simp [hη.ne', hδ.ne']
  calc ‖(ξ - ξ') + ∫ s in (0 : ℝ)..δ,
        ((η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
          (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u')‖
    _ ≤ ‖ξ - ξ'‖ + ‖∫ s in (0 : ℝ)..δ,
        ((η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
          (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ' u' s).1 (P.flow (η * δ) x ξ' u' s).2 u')‖ :=
        norm_add_le _ _
    _ ≤ ‖ξ - ξ'‖ + (hLip.L_gc / (η * δ)) * E_exp * (‖ξ - ξ'‖ + ‖u - u'‖) * δ :=
        add_le_add_right hint_le _
    _ = (1 + (hLip.L_gc / η) * E_exp) * ‖ξ - ξ'‖ + (hLip.L_gc / η) * E_exp * ‖u - u'‖ := by
        rw [hcancel]; ring

end PlantSensitivity

/-! ### 4. Reduced-Flow Deviation and Single-Integrator Lemma -/

section SingleIntegrator

private theorem reducedField_along_flow_norm_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {δ_bar₁ δ : ℝ} (hδ_le : δ ≤ δ_bar₁) {x : E} (hx : x ∈ feasSet M) {xR : ℝ → E}
    (hxR : IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) δ) :
    ‖reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))‖ ≤
      hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * (1 + hMPC.L_proj * hMPC.L_zStar) *
        Real.exp (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * δ_bar₁) *
        ‖x - hRed.xStar‖ := by
  let L_red : ℝ := hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2)
  let K_u : ℝ := hMPC.L_proj * hMPC.L_zStar
  have hL_red_pos : 0 < L_red := mul_pos hLip.L_fc_pos (Real.sqrt_pos.mpr (by positivity))
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hxStar_dom : hRed.xStar ∈ P.domX := hMPC.stateSet_subset hRed.xStar_mem.1
  have hu : M.proj (hMPC.zStar x) ∈ P.domU := hMPC.proj_mem (hMPC.zStar_mem hx)
  have huStar : M.proj (hMPC.zStar hRed.xStar) ∈ P.domU :=
    hMPC.proj_mem (hMPC.zStar_mem hRed.xStar_mem)
  have hu_diff : ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar)‖ ≤
      K_u * ‖x - hRed.xStar‖ := by
    calc ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar)‖
      _ ≤ hMPC.L_proj * ‖hMPC.zStar x - hMPC.zStar hRed.xStar‖ :=
          hMPC.proj_lipschitz (hMPC.zStar_mem hx) (hMPC.zStar_mem hRed.xStar_mem)
      _ ≤ hMPC.L_proj * (hMPC.L_zStar * ‖x - hRed.xStar‖) :=
          mul_le_mul_of_nonneg_left (hMPC.zStar_lipschitz hx hRed.xStar_mem) hMPC.L_proj_pos.le
      _ = K_u * ‖x - hRed.xStar‖ := by ring
  have hfield_le : ∀ y ∈ P.domX,
      ‖reducedField P hFast.xiEq y (M.proj (hMPC.zStar x))‖ ≤
        L_red * ‖y - hRed.xStar‖ + L_red * K_u * ‖x - hRed.xStar‖ := by
    intro y hy
    have hlip := reducedField_lipschitz hLip hFast hy hxStar_dom hu huStar
    rw [hRed.xStar_eq, sub_zero] at hlip
    have htri := norm_toLp_two_le_add (y - hRed.xStar)
      (M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar))
    calc ‖reducedField P hFast.xiEq y (M.proj (hMPC.zStar x))‖
      _ ≤ L_red * (‖y - hRed.xStar‖ +
            ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar)‖) :=
          hlip.trans (mul_le_mul_of_nonneg_left htri hL_red_pos.le)
      _ ≤ L_red * (‖y - hRed.xStar‖ + K_u * ‖x - hRed.xStar‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hu_diff _) hL_red_pos.le
      _ = L_red * ‖y - hRed.xStar‖ + L_red * K_u * ‖x - hRed.xStar‖ := by ring
  have hcont : ContinuousOn (fun t ↦ xR t - hRed.xStar) (Set.Icc 0 δ) :=
    hxR.2.1.sub continuousOn_const
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) δ,
      HasDerivWithinAt (fun r ↦ xR r - hRed.xStar)
        (reducedField P hFast.xiEq (xR t) (M.proj (hMPC.zStar x))) (Set.Ici t) t := fun t ht ↦ by
    simpa only [sub_zero] using (hxR.2.2.2 t ht).sub_const hRed.xStar
  have hinit : ‖xR 0 - hRed.xStar‖ ≤ ‖x - hRed.xStar‖ := by rw [hxR.1]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit
    (fun t ht ↦ hfield_le (xR t) (hxR.2.2.1 t ⟨ht.1, ht.2.le⟩)) s hs
  rw [sub_zero, gronwallBound_of_K_ne_0 hL_red_pos.ne'] at hgron
  have hcancel : L_red * K_u * ‖x - hRed.xStar‖ / L_red = K_u * ‖x - hRed.xStar‖ := by
    field_simp [hL_red_pos.ne']
  rw [hcancel] at hgron
  have hexp_le : Real.exp (L_red * s) ≤ Real.exp (L_red * δ_bar₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hδ_le) hL_red_pos.le)
  have hKu_nn : 0 ≤ 1 + K_u := by
    have hp : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    dsimp [K_u]
    positivity
  have hcomb : ‖xR s - hRed.xStar‖ + K_u * ‖x - hRed.xStar‖ ≤
      (1 + K_u) * Real.exp (L_red * δ_bar₁) * ‖x - hRed.xStar‖ := by
    calc ‖xR s - hRed.xStar‖ + K_u * ‖x - hRed.xStar‖
      _ ≤ (1 + K_u) * Real.exp (L_red * s) * ‖x - hRed.xStar‖ := by linarith
      _ ≤ (1 + K_u) * Real.exp (L_red * δ_bar₁) * ‖x - hRed.xStar‖ := by gcongr
  calc ‖reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))‖
    _ ≤ L_red * ‖xR s - hRed.xStar‖ + L_red * K_u * ‖x - hRed.xStar‖ :=
        hfield_le (xR s) (hxR.2.2.1 s hs)
    _ = L_red * (‖xR s - hRed.xStar‖ + K_u * ‖x - hRed.xStar‖) := by ring
    _ ≤ L_red * ((1 + K_u) * Real.exp (L_red * δ_bar₁) * ‖x - hRed.xStar‖) :=
        mul_le_mul_of_nonneg_left hcomb hL_red_pos.le
    _ = L_red * (1 + K_u) * Real.exp (L_red * δ_bar₁) * ‖x - hRed.xStar‖ := by ring

/-- Pointwise deviation of a continuous-time reduced flow from its initial state on `[0, δ]`. -/
theorem reducedFlow_sub_init_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {δ_bar₁ δ : ℝ} (hδ_le : δ ≤ δ_bar₁) {x : E} (hx : x ∈ feasSet M) {xR : ℝ → E}
    (hxR : IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) δ) :
    ‖xR s - x‖ ≤
      s * (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * (1 + hMPC.L_proj * hMPC.L_zStar) *
        Real.exp (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * δ_bar₁)) *
        ‖x - hRed.xStar‖ := by
  let B : ℝ := hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * (1 + hMPC.L_proj * hMPC.L_zStar) *
    Real.exp (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * δ_bar₁) * ‖x - hRed.xStar‖
  have hcont : ContinuousOn (fun t ↦ xR t - x) (Set.Icc 0 s) :=
    (hxR.2.1.sub continuousOn_const).mono (Set.Icc_subset_Icc_right hs.2)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) s,
      HasDerivWithinAt (fun r ↦ xR r - x)
        (reducedField P hFast.xiEq (xR t) (M.proj (hMPC.zStar x))) (Set.Ici t) t :=
    fun t ht ↦ (hxR.2.2.2 t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩).sub_const x
  have hinit : ‖xR 0 - x‖ ≤ 0 := by rw [hxR.1, sub_self, norm_zero]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) s,
      ‖reducedField P hFast.xiEq (xR t) (M.proj (hMPC.zStar x))‖ ≤ 0 * ‖xR t - x‖ + B := by
    intro t ht
    rw [zero_mul, zero_add]
    exact reducedField_along_flow_norm_le hLip hFast hMPC hRed hδ_le hx hxR
      ⟨ht.1, ht.2.le.trans hs.2⟩
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound s
    ⟨hs.1, le_rfl⟩
  rw [sub_zero, gronwallBound_K0] at hgron
  dsimp only at hgron
  linarith

/-- Uniform sampling-time linear bound on the one-step reduced displacement
`sampledReduced P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR - x`. -/
theorem sampledReduced_sub_init_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {δ_bar₁ δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ δ_bar₁) {x : E} (hx : x ∈ feasSet M) {xR : ℝ → E}
    (hxR : IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR) :
    ‖sampledReduced P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR - x‖ ≤
      δ * (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * (1 + hMPC.L_proj * hMPC.L_zStar) *
        Real.exp (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * δ_bar₁)) *
        ‖x - hRed.xStar‖ := by
  rw [sampledReduced_def, add_sub_cancel_left]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))‖ ≤
        hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * (1 + hMPC.L_proj * hMPC.L_zStar) *
          Real.exp (hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2) * δ_bar₁) *
          ‖x - hRed.xStar‖ := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    exact reducedField_along_flow_norm_le hLip hFast hMPC hRed hδ_le hx hxR ⟨hs.1.le, hs.2⟩
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hδ] at hint_le
  linarith

/-- Uniform sampling-time sensitivity bounds for the slow dynamics, fast-and-optimizer stack, and
discrete-time reduced dynamics when `ε = η * δ`. -/
theorem lemma_single_int {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ_bar₁ > (0 : ℝ), ∃ L_f > (0 : ℝ), ∃ L_G > (0 : ℝ), ∃ L_f_tilde > (0 : ℝ),
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ →
        ∀ ⦃x : E⦄, x ∈ feasSet M →
          (∀ ⦃ξ ξ' : F⦄, ξ ∈ P.domXi → ξ' ∈ P.domXi →
            ∀ ⦃z z' : Z⦄, z ∈ M.domZ → z' ∈ M.domZ →
              ‖sampledSlow P (η * δ) x ξ (M.proj z) δ -
                  sampledSlow P (η * δ) x ξ' (M.proj z') δ‖ ≤
                δ * L_f * ‖WithLp.toLp 2 (ξ - ξ', z - z')‖ ∧
              ‖WithLp.toLp 2
                  (sampledFast P (η * δ) x ξ (M.proj z) δ -
                      sampledFast P (η * δ) x ξ' (M.proj z') δ,
                    M.alg z x - M.alg z' x)‖ ≤
                L_G * ‖WithLp.toLp 2 (ξ - ξ', z - z')‖) ∧
          (∀ ⦃xR : ℝ → E⦄, IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR →
            ‖sampledReduced P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR - x‖ ≤
              δ * L_f_tilde * ‖x - hRed.xStar‖) := by
  let δ_bar₁ : ℝ := 1
  let E_exp : ℝ := Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2))
  let L_f : ℝ := hLip.L_fc * E_exp * Real.sqrt (1 + hMPC.L_proj ^ 2)
  let L₁ : ℝ := 1 + (hLip.L_gc / η) * E_exp
  let L₂ : ℝ := (hLip.L_gc / η) * E_exp * hMPC.L_proj + hMPC.L_alg
  let L_G : ℝ := Real.sqrt (L₁ ^ 2 + L₂ ^ 2)
  let L_red : ℝ := hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2)
  let L_f_tilde : ℝ := L_red * (1 + hMPC.L_proj * hMPC.L_zStar) * Real.exp (L_red * δ_bar₁)
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have hL_f_pos : 0 < L_f := by
    have hsq : 0 < Real.sqrt (1 + hMPC.L_proj ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (mul_pos hLip.L_fc_pos hE_pos) hsq
  have hL₁_pos : 0 < L₁ := by
    have hgc : 0 < hLip.L_gc := hLip.L_gc_pos
    positivity
  have hL₂_pos : 0 < L₂ := by
    have hgc : 0 < hLip.L_gc := hLip.L_gc_pos
    have hproj : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have halg : 0 < hMPC.L_alg := hMPC.L_alg_pos
    positivity
  have hL_G_pos : 0 < L_G := Real.sqrt_pos.mpr (by positivity)
  have hL_red_pos : 0 < L_red := mul_pos hLip.L_fc_pos (Real.sqrt_pos.mpr (by positivity))
  have hL_f_tilde_pos : 0 < L_f_tilde := by
    have hproj : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    have hexp : 0 < Real.exp (L_red * δ_bar₁) := Real.exp_pos _
    positivity
  refine ⟨δ_bar₁, zero_lt_one, L_f, hL_f_pos, L_G, hL_G_pos, L_f_tilde, hL_f_tilde_pos, ?_⟩
  intro δ hδ hδ_lt x hx
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  refine ⟨fun ξ ξ' hξ hξ' z z' hz hz' ↦ ?_, fun xR hxR ↦ ?_⟩
  · have hu := hMPC.proj_mem hz
    have hu' := hMPC.proj_mem hz'
    have hproj := hMPC.proj_lipschitz hz hz'
    constructor
    · have hslow := sampledSlow_lip_fast_input hFlow hLip hη hδ hδ_lt hx_dom hξ hξ' hu hu'
      have hcs := add_mul_norm_le_sqrt_mul_toLp 1 hMPC.L_proj (ξ - ξ') (z - z')
      rw [one_mul, one_pow] at hcs
      have hsum : ‖ξ - ξ'‖ + ‖M.proj z - M.proj z'‖ ≤
          Real.sqrt (1 + hMPC.L_proj ^ 2) * ‖WithLp.toLp 2 (ξ - ξ', z - z')‖ :=
        (add_le_add_right hproj _).trans hcs
      calc ‖sampledSlow P (η * δ) x ξ (M.proj z) δ -
              sampledSlow P (η * δ) x ξ' (M.proj z') δ‖
        _ ≤ δ * hLip.L_fc * E_exp * (‖ξ - ξ'‖ + ‖M.proj z - M.proj z'‖) := hslow
        _ ≤ δ * hLip.L_fc * E_exp *
              (Real.sqrt (1 + hMPC.L_proj ^ 2) * ‖WithLp.toLp 2 (ξ - ξ', z - z')‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity [hLip.L_fc_pos])
        _ = δ * L_f * ‖WithLp.toLp 2 (ξ - ξ', z - z')‖ := by dsimp [L_f]; ring
    · have hfast := sampledFast_lip_fast_input hFlow hLip hη hδ hδ_lt hx_dom hξ hξ' hu hu'
      have halg := hMPC.alg_lipschitz hz hz' hx hx
      have halg_norm : ‖WithLp.toLp 2 (z - z', x - x)‖ = ‖z - z'‖ := by
        refine le_antisymm ?_ (norm_fst_le_toLp_two _ _)
        have htri := norm_toLp_two_le_add (z - z') (x - x)
        simp [sub_self] at htri ⊢
      rw [halg_norm] at halg
      have hfast' : ‖sampledFast P (η * δ) x ξ (M.proj z) δ -
            sampledFast P (η * δ) x ξ' (M.proj z') δ‖ ≤
          L₁ * ‖ξ - ξ'‖ + (hLip.L_gc / η) * E_exp * hMPC.L_proj * ‖z - z'‖ := by
        have hgc_nn : 0 ≤ (hLip.L_gc / η) * E_exp :=
          mul_nonneg (div_nonneg hLip.L_gc_pos.le hη.le) hE_pos.le
        calc ‖sampledFast P (η * δ) x ξ (M.proj z) δ -
                sampledFast P (η * δ) x ξ' (M.proj z') δ‖
          _ ≤ L₁ * ‖ξ - ξ'‖ + (hLip.L_gc / η) * E_exp * ‖M.proj z - M.proj z'‖ := hfast
          _ ≤ L₁ * ‖ξ - ξ'‖ + (hLip.L_gc / η) * E_exp * (hMPC.L_proj * ‖z - z'‖) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hproj hgc_nn) _
          _ = L₁ * ‖ξ - ξ'‖ + (hLip.L_gc / η) * E_exp * hMPC.L_proj * ‖z - z'‖ := by ring
      have hcs := add_mul_norm_le_sqrt_mul_toLp L₁ L₂ (ξ - ξ') (z - z')
      calc ‖WithLp.toLp 2
            (sampledFast P (η * δ) x ξ (M.proj z) δ -
                sampledFast P (η * δ) x ξ' (M.proj z') δ,
              M.alg z x - M.alg z' x)‖
        _ ≤ ‖sampledFast P (η * δ) x ξ (M.proj z) δ -
              sampledFast P (η * δ) x ξ' (M.proj z') δ‖ + ‖M.alg z x - M.alg z' x‖ :=
            norm_toLp_two_le_add _ _
        _ ≤ L₁ * ‖ξ - ξ'‖ + L₂ * ‖z - z'‖ := by dsimp [L₂]; linarith
        _ ≤ L_G * ‖WithLp.toLp 2 (ξ - ξ', z - z')‖ := hcs
  · exact sampledReduced_sub_init_le hLip hFast hMPC hRed hδ hδ_lt.le hx hxR

end SingleIntegrator

/-! ### 5. Coupled Trajectory Deviation Bounds -/

section CoupledBounds

private theorem fc_along_flow_norm_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₁ δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ_lt : δ < δ_bar₁)
    {x : E} (hx : x ∈ feasSet M) {ξ : F} (hξ : ξ ∈ P.domXi) {z : Z} (hz : z ∈ M.domZ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) δ) :
    ‖P.fc (P.flow (η * δ) x ξ (M.proj z) s).1 (P.flow (η * δ) x ξ (M.proj z) s).2 (M.proj z)‖ ≤
      hLip.L_fc * Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) *
        ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar))) *
        (‖x - hRed.xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
  have hε : 0 < η * δ := mul_pos hη hδ
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hxStar_dom : hRed.xStar ∈ P.domX := hMPC.stateSet_subset hRed.xStar_mem.1
  have hu : M.proj z ∈ P.domU := hMPC.proj_mem hz
  have huStar : M.proj (hMPC.zStar hRed.xStar) ∈ P.domU :=
    hMPC.proj_mem (hMPC.zStar_mem hRed.xStar_mem)
  have hxiStar_dom : hFast.xiEq hRed.xStar (M.proj (hMPC.zStar hRed.xStar)) ∈ P.domXi :=
    hFast.xiEq_mem hxStar_dom huStar
  let xStar : E := hRed.xStar
  let uStar : U := M.proj (hMPC.zStar xStar)
  let ξStar : F := hFast.xiEq xStar uStar
  let eL := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
  let ψ : ℝ → WithLp 2 (E × F) :=
    fun t ↦ eL (P.flow (η * δ) x ξ (M.proj z) t - (xStar, ξStar))
  let ψ' : ℝ → WithLp 2 (E × F) :=
    fun t ↦ eL
      (P.fc (P.flow (η * δ) x ξ (M.proj z) t).1 (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z),
        (η * δ)⁻¹ •
          P.gc (P.flow (η * δ) x ξ (M.proj z) t).1 (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z))
  let α : ℝ := Real.sqrt (hLip.L_fc ^ 2 + (hLip.L_gc / (η * δ)) ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity [hLip.L_fc_pos])
  have hfc_star : P.fc xStar ξStar uStar = 0 := hRed.xStar_eq
  have hgc_star : P.gc xStar ξStar uStar = 0 := hFast.xiEq_root hxStar_dom huStar
  have hcont : ContinuousOn ψ (Set.Icc 0 δ) :=
    (eL.continuous.comp_continuousOn
      ((hFlow.flow_continuousOn hε hx_dom hξ hu).sub continuousOn_const)).mono
      Set.Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt ψ (ψ' t) (Set.Ici t) t := by
    intro t ht
    have hsub := (hFlow.flow_hasDerivWithinAt hε hx_dom hξ hu t ht.1).sub_const (xStar, ξStar)
    exact (eL.hasFDerivAt.comp_hasDerivWithinAt t hsub).mono (Set.Ici_subset_Ici.mpr ht.1)
  have hinit : ‖ψ 0‖ ≤ ‖WithLp.toLp 2 (x - xStar, ξ - ξStar)‖ := by
    change ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ (M.proj z) 0).1 - xStar,
        (P.flow (η * δ) x ξ (M.proj z) 0).2 - ξStar)‖ ≤ _
    rw [hFlow.flow_zero hε hx_dom hξ hu]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) δ, ‖ψ' t‖ ≤ α * ‖ψ t‖ + α * ‖M.proj z - uStar‖ := by
    intro t ht
    have hm := hFlow.flow_mem hε hx_dom hξ hu ht.1
    have hfc := hLip.fc_lipschitz hm.1 hxStar_dom hm.2 hxiStar_dom hu huStar
    have hgc := hLip.gc_lipschitz hm.1 hxStar_dom hm.2 hxiStar_dom hu huStar
    rw [hfc_star, sub_zero] at hfc
    rw [hgc_star, sub_zero] at hgc
    let d : ℝ := ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ (M.proj z) t).1 - xStar,
      WithLp.toLp 2 ((P.flow (η * δ) x ξ (M.proj z) t).2 - ξStar, M.proj z - uStar))‖
    have hψ'_le : ‖ψ' t‖ ≤ α * d := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      change ‖WithLp.toLp 2
          (P.fc (P.flow (η * δ) x ξ (M.proj z) t).1
              (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z),
            (η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ (M.proj z) t).1
              (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z))‖ ^ 2 ≤ _
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      have hfc_sq : ‖P.fc (P.flow (η * δ) x ξ (M.proj z) t).1
            (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z)‖ ^ 2 ≤ hLip.L_fc ^ 2 * d ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hfc 2
      have hgc_sq : ((η * δ)⁻¹ * ‖P.gc (P.flow (η * δ) x ξ (M.proj z) t).1
            (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z)‖) ^ 2 ≤
          (hLip.L_gc / (η * δ)) ^ 2 * d ^ 2 := by
        have hgc' : (η * δ)⁻¹ * ‖P.gc (P.flow (η * δ) x ξ (M.proj z) t).1
              (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z)‖ ≤
            (hLip.L_gc / (η * δ)) * d := by
          calc (η * δ)⁻¹ * ‖P.gc (P.flow (η * δ) x ξ (M.proj z) t).1
                  (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z)‖
            _ ≤ (η * δ)⁻¹ * (hLip.L_gc * d) := mul_le_mul_of_nonneg_left hgc (inv_nonneg.mpr hε.le)
            _ = (hLip.L_gc / (η * δ)) * d := by ring
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hgc' 2
      linarith
    have hd_le : d ≤ ‖ψ t‖ + ‖M.proj z - uStar‖ := by
      have htri := norm_triple_toLp_le_add
        ((P.flow (η * δ) x ξ (M.proj z) t).1 - xStar)
        ((P.flow (η * δ) x ξ (M.proj z) t).2 - ξStar) (M.proj z - uStar)
      have hψt : ψ t = WithLp.toLp 2
          ((P.flow (η * δ) x ξ (M.proj z) t).1 - xStar,
            (P.flow (η * δ) x ξ (M.proj z) t).2 - ξStar) := rfl
      simpa only [d, hψt] using htri
    calc ‖ψ' t‖
      _ ≤ α * d := hψ'_le
      _ ≤ α * (‖ψ t‖ + ‖M.proj z - uStar‖) := mul_le_mul_of_nonneg_left hd_le hα_pos.le
      _ = α * ‖ψ t‖ + α * ‖M.proj z - uStar‖ := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound s hs
  rw [sub_zero, gronwallBound_of_K_ne_0 hα_pos.ne'] at hgron
  have hcancel : α * ‖M.proj z - uStar‖ / α = ‖M.proj z - uStar‖ := by
    field_simp [hα_pos.ne']
  rw [hcancel] at hgron
  let E_exp : ℝ := Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2))
  have hexp_le : Real.exp (α * s) ≤ E_exp := by
    refine Real.exp_le_exp.mpr ?_
    calc α * s
      _ ≤ α * δ := mul_le_mul_of_nonneg_left hs.2 hα_pos.le
      _ ≤ Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2) :=
          alpha_mul_delta_le hLip.L_fc_pos hLip.L_gc_pos hη hδ hδ_lt.le
  have hu_le : ‖M.proj z - uStar‖ ≤
      hMPC.L_proj * (‖z - hMPC.zStar x‖ + hMPC.L_zStar * ‖x - xStar‖) := by
    have htri : ‖z - hMPC.zStar xStar‖ ≤
        ‖z - hMPC.zStar x‖ + ‖hMPC.zStar x - hMPC.zStar xStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - hMPC.zStar x)
        (hMPC.zStar x - hMPC.zStar xStar)
    calc ‖M.proj z - uStar‖
      _ ≤ hMPC.L_proj * ‖z - hMPC.zStar xStar‖ :=
          hMPC.proj_lipschitz hz (hMPC.zStar_mem hRed.xStar_mem)
      _ ≤ hMPC.L_proj * (‖z - hMPC.zStar x‖ + ‖hMPC.zStar x - hMPC.zStar xStar‖) :=
          mul_le_mul_of_nonneg_left htri hMPC.L_proj_pos.le
      _ ≤ hMPC.L_proj * (‖z - hMPC.zStar x‖ + hMPC.L_zStar * ‖x - xStar‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (hMPC.zStar_lipschitz hx hRed.xStar_mem) _) hMPC.L_proj_pos.le
  have hxi_le : ‖ξ - ξStar‖ ≤
      ‖ξ - hFast.xiEq x (M.proj z)‖ + hFast.L_xi * (‖x - xStar‖ + ‖M.proj z - uStar‖) := by
    have htri : ‖ξ - ξStar‖ ≤
        ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖hFast.xiEq x (M.proj z) - ξStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ξ - hFast.xiEq x (M.proj z))
        (hFast.xiEq x (M.proj z) - ξStar)
    have hlip_xi := hFast.xiEq_lipschitz hx_dom hxStar_dom hu huStar
    have hlp := norm_toLp_two_le_add (x - xStar) (M.proj z - uStar)
    exact htri.trans (add_le_add_right
      (hlip_xi.trans (mul_le_mul_of_nonneg_left hlp hFast.L_xi_pos.le)) _)
  have hinit_sum : ‖WithLp.toLp 2 (x - xStar, ξ - ξStar)‖ + ‖M.proj z - uStar‖ ≤
      (1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)) *
        (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
    have h0 := norm_toLp_two_le_add (x - xStar) (ξ - ξStar)
    have hLxi : 0 < hFast.L_xi := hFast.L_xi_pos
    have hLproj : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hLz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    have hnx : 0 ≤ ‖x - xStar‖ := norm_nonneg _
    have hnxi : 0 ≤ ‖ξ - hFast.xiEq x (M.proj z)‖ := norm_nonneg _
    have hnz : 0 ≤ ‖z - hMPC.zStar x‖ := norm_nonneg _
    have h1 : ‖WithLp.toLp 2 (x - xStar, ξ - ξStar)‖ + ‖M.proj z - uStar‖ ≤
        ‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + hFast.L_xi * ‖x - xStar‖ +
          (1 + hFast.L_xi) * hMPC.L_proj * (‖z - hMPC.zStar x‖ + hMPC.L_zStar * ‖x - xStar‖) := by
      nlinarith
    have h2 : ‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + hFast.L_xi * ‖x - xStar‖ +
        (1 + hFast.L_xi) * hMPC.L_proj * (‖z - hMPC.zStar x‖ + hMPC.L_zStar * ‖x - xStar‖) ≤
        (1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)) *
          (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
      have hdiff : (1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)) *
            (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) -
          (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + hFast.L_xi * ‖x - xStar‖ +
            (1 + hFast.L_xi) * hMPC.L_proj * (‖z - hMPC.zStar x‖ + hMPC.L_zStar * ‖x - xStar‖)) =
          (1 + hFast.L_xi) * hMPC.L_proj * ‖x - xStar‖ +
            (hFast.L_xi + (1 + hFast.L_xi) * hMPC.L_proj * (1 + hMPC.L_zStar)) *
              ‖ξ - hFast.xiEq x (M.proj z)‖ +
            (1 + hFast.L_xi) * (1 + hMPC.L_proj * hMPC.L_zStar) * ‖z - hMPC.zStar x‖ := by
        ring
      have hnonneg : 0 ≤ (1 + hFast.L_xi) * hMPC.L_proj * ‖x - xStar‖ +
          (hFast.L_xi + (1 + hFast.L_xi) * hMPC.L_proj * (1 + hMPC.L_zStar)) *
            ‖ξ - hFast.xiEq x (M.proj z)‖ +
          (1 + hFast.L_xi) * (1 + hMPC.L_proj * hMPC.L_zStar) * ‖z - hMPC.zStar x‖ := by
        positivity
      linarith
    exact h1.trans h2
  have hm := hFlow.flow_mem hε hx_dom hξ hu hs.1
  have hfc := hLip.fc_lipschitz hm.1 hxStar_dom hm.2 hxiStar_dom hu huStar
  rw [hfc_star, sub_zero] at hfc
  have htri := norm_triple_toLp_le_add ((P.flow (η * δ) x ξ (M.proj z) s).1 - xStar)
    ((P.flow (η * δ) x ξ (M.proj z) s).2 - ξStar) (M.proj z - uStar)
  have hψs_norm : ψ s = WithLp.toLp 2
      ((P.flow (η * δ) x ξ (M.proj z) s).1 - xStar,
        (P.flow (η * δ) x ξ (M.proj z) s).2 - ξStar) := rfl
  have hψs_add : ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ (M.proj z) s).1 - xStar,
        (P.flow (η * δ) x ξ (M.proj z) s).2 - ξStar)‖ + ‖M.proj z - uStar‖ ≤
      E_exp * ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)) *
        (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖)) := by
    rw [← hψs_norm]
    calc ‖ψ s‖ + ‖M.proj z - uStar‖
      _ ≤ Real.exp (α * s) * (‖WithLp.toLp 2 (x - xStar, ξ - ξStar)‖ + ‖M.proj z - uStar‖) := by
          linarith
      _ ≤ E_exp * (‖WithLp.toLp 2 (x - xStar, ξ - ξStar)‖ + ‖M.proj z - uStar‖) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ ≤ E_exp * ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)) *
            (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖)) :=
          mul_le_mul_of_nonneg_left hinit_sum (Real.exp_pos _).le
  calc ‖P.fc (P.flow (η * δ) x ξ (M.proj z) s).1 (P.flow (η * δ) x ξ (M.proj z) s).2 (M.proj z)‖
    _ ≤ hLip.L_fc * (‖WithLp.toLp 2 ((P.flow (η * δ) x ξ (M.proj z) s).1 - xStar,
          (P.flow (η * δ) x ξ (M.proj z) s).2 - ξStar)‖ + ‖M.proj z - uStar‖) :=
        hfc.trans (mul_le_mul_of_nonneg_left htri hLip.L_fc_pos.le)
    _ ≤ hLip.L_fc * (E_exp * ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)) *
          (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖))) :=
        mul_le_mul_of_nonneg_left hψs_add hLip.L_fc_pos.le
    _ = hLip.L_fc * E_exp * ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar))) *
          (‖x - xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by ring

/-- Uniform bound on the slow-state deviation `(P.flow (η * δ) x ξ (M.proj z) s).1 - x` along the
coupled trajectory for `s ∈ [0, δ]` and `δ ∈ (0, δ_bar₁)`. -/
theorem flow_fst_sub_init_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₁ : ℝ} (hη : 0 < η) :
    ∃ C_x > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ →
      ∀ ⦃x : E⦄, x ∈ feasSet M → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi → ∀ ⦃z : Z⦄, z ∈ M.domZ →
        ∀ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) δ →
          ‖(P.flow (η * δ) x ξ (M.proj z) s).1 - x‖ ≤
            s * C_x *
              (‖x - hRed.xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
  let C_x : ℝ := hLip.L_fc *
    Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) *
    ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)))
  have hC_pos : 0 < C_x := by
    have hLfc : 0 < hLip.L_fc := hLip.L_fc_pos
    have hLxi : 0 < hFast.L_xi := hFast.L_xi_pos
    have hLproj : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hLz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    have hexp : 0 < Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) :=
      Real.exp_pos _
    positivity
  refine ⟨C_x, hC_pos, fun δ hδ hδ_lt x hx ξ hξ z hz s hs ↦ ?_⟩
  have hε : 0 < η * δ := mul_pos hη hδ
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hu : M.proj z ∈ P.domU := hMPC.proj_mem hz
  have hcont : ContinuousOn (fun t ↦ (P.flow (η * δ) x ξ (M.proj z) t).1 - x) (Set.Icc 0 s) :=
    ((continuous_fst.comp_continuousOn (hFlow.flow_continuousOn hε hx_dom hξ hu)).sub
      continuousOn_const).mono (fun t ht ↦ ht.1)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) s,
      HasDerivWithinAt (fun r ↦ (P.flow (η * δ) x ξ (M.proj z) r).1 - x)
        (P.fc (P.flow (η * δ) x ξ (M.proj z) t).1 (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z))
        (Set.Ici t) t := fun t ht ↦ by
    have hf1 := (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t
      (hFlow.flow_hasDerivWithinAt hε hx_dom hξ hu t ht.1)
    exact (hf1.mono (Set.Ici_subset_Ici.mpr ht.1)).sub_const x
  have hinit : ‖(P.flow (η * δ) x ξ (M.proj z) 0).1 - x‖ ≤ 0 := by
    rw [hFlow.flow_zero hε hx_dom hξ hu, sub_self, norm_zero]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) s,
      ‖P.fc (P.flow (η * δ) x ξ (M.proj z) t).1 (P.flow (η * δ) x ξ (M.proj z) t).2 (M.proj z)‖ ≤
        0 * ‖(P.flow (η * δ) x ξ (M.proj z) t).1 - x‖ +
          C_x * (‖x - hRed.xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
    intro t ht
    rw [zero_mul, zero_add]
    exact fc_along_flow_norm_le hFlow hLip hFast hMPC hRed hη hδ hδ_lt hx hξ hz
      ⟨ht.1, ht.2.le.trans hs.2⟩
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound s
    ⟨hs.1, le_rfl⟩
  rw [sub_zero, gronwallBound_K0] at hgron
  dsimp only at hgron
  linarith

/-- Consequence of `flow_fst_sub_init_le` for the one-step displacement of `sampledSlow`. -/
theorem sampledSlow_sub_init_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₁ : ℝ} (hη : 0 < η) :
    ∃ C_x > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ →
      ∀ ⦃x : E⦄, x ∈ feasSet M → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi → ∀ ⦃z : Z⦄, z ∈ M.domZ →
        ‖sampledSlow P (η * δ) x ξ (M.proj z) δ - x‖ ≤
          δ * C_x *
            (‖x - hRed.xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
  let C_x : ℝ := hLip.L_fc *
    Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) *
    ((1 + hFast.L_xi) * (1 + hMPC.L_proj * (1 + hMPC.L_zStar)))
  have hC_pos : 0 < C_x := by
    have hLfc : 0 < hLip.L_fc := hLip.L_fc_pos
    have hLxi : 0 < hFast.L_xi := hFast.L_xi_pos
    have hLproj : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hLz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    have hexp : 0 < Real.exp (Real.sqrt (hLip.L_fc ^ 2 * δ_bar₁ ^ 2 + (hLip.L_gc / η) ^ 2)) :=
      Real.exp_pos _
    positivity
  refine ⟨C_x, hC_pos, fun δ hδ hδ_lt x hx ξ hξ z hz ↦ ?_⟩
  rw [sampledSlow_def, add_sub_cancel_left]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖P.fc (P.flow (η * δ) x ξ (M.proj z) s).1 (P.flow (η * δ) x ξ (M.proj z) s).2 (M.proj z)‖ ≤
        C_x * (‖x - hRed.xStar‖ + ‖ξ - hFast.xiEq x (M.proj z)‖ + ‖z - hMPC.zStar x‖) := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    exact fc_along_flow_norm_le hFlow hLip hFast hMPC hRed hη hδ hδ_lt hx hξ hz ⟨hs.1.le, hs.2⟩
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hδ] at hint_le
  linarith

private theorem manifold_flow_gc_bound {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ C_x : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hC_x : 0 < C_x)
    {x : E} (hx : x ∈ feasSet M) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) δ)
    (hxt : ‖(P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
        (M.proj (hMPC.zStar x)) s).1 - x‖ ≤ δ * C_x * ‖x - hRed.xStar‖) :
    ‖(η * δ)⁻¹ • P.gc
        (P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
          (M.proj (hMPC.zStar x)) s).1
        (P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
          (M.proj (hMPC.zStar x)) s).2
        (M.proj (hMPC.zStar x))‖ ≤
      (hLip.L_gc / (η * δ)) *
        ‖(P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
            (M.proj (hMPC.zStar x)) s).2 -
          hFast.xiEq x (M.proj (hMPC.zStar x))‖ +
      (hLip.L_gc / η) * C_x * ‖x - hRed.xStar‖ := by
  have hε : 0 < η * δ := mul_pos hη hδ
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  let u : U := M.proj (hMPC.zStar x)
  let ξ : F := hFast.xiEq x u
  have hu : u ∈ P.domU := hMPC.proj_mem (hMPC.zStar_mem hx)
  have hξ : ξ ∈ P.domXi := hFast.xiEq_mem hx_dom hu
  have hm := hFlow.flow_mem hε hx_dom hξ hu hs.1
  have hgc := hLip.gc_lipschitz hm.1 hx_dom hm.2 hξ hu hu
  rw [hFast.xiEq_root hx_dom hu, sub_zero] at hgc
  have htri : ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).1 - x,
      WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).2 - ξ, u - u))‖ ≤
      ‖(P.flow (η * δ) x ξ u s).1 - x‖ + ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ := by
    simpa [sub_self] using norm_triple_toLp_le_sum ((P.flow (η * δ) x ξ u s).1 - x)
      ((P.flow (η * δ) x ξ u s).2 - ξ) (u - u)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hmul : (hLip.L_gc / (η * δ)) * (δ * C_x * ‖x - hRed.xStar‖) =
      (hLip.L_gc / η) * C_x * ‖x - hRed.xStar‖ := by
    field_simp [hη.ne', hδ.ne']
  calc (η * δ)⁻¹ * ‖P.gc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u‖
    _ ≤ (η * δ)⁻¹ * (hLip.L_gc * (‖(P.flow (η * δ) x ξ u s).1 - x‖ +
          ‖(P.flow (η * δ) x ξ u s).2 - ξ‖)) :=
        mul_le_mul_of_nonneg_left
          (hgc.trans (mul_le_mul_of_nonneg_left htri hLip.L_gc_pos.le)) (inv_nonneg.mpr hε.le)
    _ = (hLip.L_gc / (η * δ)) * ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ +
          (hLip.L_gc / (η * δ)) * ‖(P.flow (η * δ) x ξ u s).1 - x‖ := by ring
    _ ≤ (hLip.L_gc / (η * δ)) * ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ +
          (hLip.L_gc / (η * δ)) * (δ * C_x * ‖x - hRed.xStar‖) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left hxt (div_nonneg hLip.L_gc_pos.le hε.le)) _
    _ = (hLip.L_gc / (η * δ)) * ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ +
          (hLip.L_gc / η) * C_x * ‖x - hRed.xStar‖ := by rw [hmul]

/-- Uniform `O(δ)` deviation of the fast plant trajectory from the steady-state manifold when
initialized at `(ξ, z) = (ξ^{eq}(x, Π(z⋆(x))), z⋆(x))`. -/
theorem flow_snd_manifold_dev_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₁ : ℝ} (hη : 0 < η) :
    ∃ C_xi > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ →
      ∀ ⦃x : E⦄, x ∈ feasSet M → ∀ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) δ →
        ‖(P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
            (M.proj (hMPC.zStar x)) s).2 -
          hFast.xiEq x (M.proj (hMPC.zStar x))‖ ≤
          δ * C_xi * ‖x - hRed.xStar‖ := by
  obtain ⟨C_x, hC_x_pos, hfst⟩ :=
    flow_fst_sub_init_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := δ_bar₁)
  let C_xi : ℝ := C_x * Real.exp (hLip.L_gc / η)
  refine ⟨C_xi, mul_pos hC_x_pos (Real.exp_pos _), fun δ hδ hδ_lt x hx s hs ↦ ?_⟩
  have hε : 0 < η * δ := mul_pos hη hδ
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  let z : Z := hMPC.zStar x
  let u : U := M.proj z
  let ξ : F := hFast.xiEq x u
  have hz : z ∈ M.domZ := hMPC.zStar_mem hx
  have hu : u ∈ P.domU := hMPC.proj_mem hz
  have hξ : ξ ∈ P.domXi := hFast.xiEq_mem hx_dom hu
  let K : ℝ := hLip.L_gc / (η * δ)
  let b : ℝ := (hLip.L_gc / η) * C_x * ‖x - hRed.xStar‖
  have hK_pos : 0 < K := div_pos hLip.L_gc_pos hε
  have hcont : ContinuousOn (fun t ↦ (P.flow (η * δ) x ξ u t).2 - ξ) (Set.Icc 0 δ) :=
    ((continuous_snd.comp_continuousOn (hFlow.flow_continuousOn hε hx_dom hξ hu)).sub
      continuousOn_const).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) δ,
      HasDerivWithinAt (fun r ↦ (P.flow (η * δ) x ξ u r).2 - ξ)
        ((η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u t).1 (P.flow (η * δ) x ξ u t).2 u)
        (Set.Ici t) t := fun t ht ↦ by
    have hf2 := (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t
      (hFlow.flow_hasDerivWithinAt hε hx_dom hξ hu t ht.1)
    exact (hf2.mono (Set.Ici_subset_Ici.mpr ht.1)).sub_const ξ
  have hinit : ‖(P.flow (η * δ) x ξ u 0).2 - ξ‖ ≤ 0 := by
    rw [hFlow.flow_zero hε hx_dom hξ hu, sub_self, norm_zero]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) δ,
      ‖(η * δ)⁻¹ • P.gc (P.flow (η * δ) x ξ u t).1 (P.flow (η * δ) x ξ u t).2 u‖ ≤
        K * ‖(P.flow (η * δ) x ξ u t).2 - ξ‖ + b := by
    intro t ht
    have hxt : ‖(P.flow (η * δ) x ξ u t).1 - x‖ ≤ δ * C_x * ‖x - hRed.xStar‖ := by
      have h1 := hfst hδ hδ_lt hx hξ hz ⟨ht.1, ht.2.le⟩
      simp only [z, u, ξ, sub_self, norm_zero, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht.2.le hC_x_pos.le) (norm_nonneg _))
    exact manifold_flow_gc_bound hFlow hLip hFast hMPC hRed hη hδ hC_x_pos hx
      ⟨ht.1, ht.2.le⟩ hxt
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hinit hbound s hs
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgron
  dsimp only at hgron
  rw [zero_mul, zero_add] at hgron
  have hbK : b / K = δ * C_x * ‖x - hRed.xStar‖ := by
    dsimp [K, b]
    field_simp [hLip.L_gc_pos.ne', hη.ne', hδ.ne']
  rw [hbK] at hgron
  have hKs : K * s ≤ hLip.L_gc / η := by
    calc K * s
      _ ≤ K * δ := mul_le_mul_of_nonneg_left hs.2 hK_pos.le
      _ = hLip.L_gc / η := by dsimp [K]; field_simp [hη.ne', hδ.ne']
  have hexp_sub : Real.exp (K * s) - 1 ≤ Real.exp (hLip.L_gc / η) := by
    linarith [Real.exp_le_exp.mpr hKs]
  calc ‖(P.flow (η * δ) x ξ u s).2 - ξ‖
    _ ≤ δ * C_x * ‖x - hRed.xStar‖ * (Real.exp (K * s) - 1) := hgron
    _ ≤ δ * C_x * ‖x - hRed.xStar‖ * Real.exp (hLip.L_gc / η) :=
        mul_le_mul_of_nonneg_left hexp_sub (by positivity)
    _ = δ * C_xi * ‖x - hRed.xStar‖ := by dsimp [C_xi]; ring

/-- Uniform `O(δ)` deviation of the sampled fast state from the steady-state manifold when
initialized at `(ξ, z) = (ξ^{eq}(x, Π(z⋆(x))), z⋆(x))`. -/
theorem sampledFast_manifold_dev_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₁ : ℝ} (hη : 0 < η) :
    ∃ C_fast_man > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ →
      ∀ ⦃x : E⦄, x ∈ feasSet M →
        ‖sampledFast P (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
            (M.proj (hMPC.zStar x)) δ -
          hFast.xiEq x (M.proj (hMPC.zStar x))‖ ≤
          δ * C_fast_man * ‖x - hRed.xStar‖ := by
  obtain ⟨C_x, hC_x_pos, hfst⟩ :=
    flow_fst_sub_init_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := δ_bar₁)
  obtain ⟨C_xi, hC_xi_pos, hsnd⟩ :=
    flow_snd_manifold_dev_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := δ_bar₁)
  let C_fast_man : ℝ := (hLip.L_gc / η) * (C_x + C_xi)
  have hC_pos : 0 < C_fast_man := mul_pos (div_pos hLip.L_gc_pos hη) (add_pos hC_x_pos hC_xi_pos)
  refine ⟨C_fast_man, hC_pos, fun δ hδ hδ_lt x hx ↦ ?_⟩
  rw [sampledFast_def, add_sub_cancel_left]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖(η * δ)⁻¹ • P.gc
          (P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
            (M.proj (hMPC.zStar x)) s).1
          (P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
            (M.proj (hMPC.zStar x)) s).2
          (M.proj (hMPC.zStar x))‖ ≤
        C_fast_man * ‖x - hRed.xStar‖ := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
    have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
    have hz : hMPC.zStar x ∈ M.domZ := hMPC.zStar_mem hx
    have hξ : hFast.xiEq x (M.proj (hMPC.zStar x)) ∈ P.domXi :=
      hFast.xiEq_mem hx_dom (hMPC.proj_mem hz)
    have hxt : ‖(P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
        (M.proj (hMPC.zStar x)) s).1 - x‖ ≤ δ * C_x * ‖x - hRed.xStar‖ := by
      have h1 := hfst hδ hδ_lt hx hξ hz hs_icc
      simp only [sub_self, norm_zero, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs_icc.2 hC_x_pos.le) (norm_nonneg _))
    have hbd := manifold_flow_gc_bound hFlow hLip hFast hMPC hRed hη hδ hC_x_pos hx hs_icc hxt
    have hxis := hsnd hδ hδ_lt hx hs_icc
    have hmul_xi : (hLip.L_gc / (η * δ)) * (δ * C_xi * ‖x - hRed.xStar‖) =
        (hLip.L_gc / η) * C_xi * ‖x - hRed.xStar‖ := by
      field_simp [hη.ne', hδ.ne']
    calc ‖(η * δ)⁻¹ • P.gc
            (P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
              (M.proj (hMPC.zStar x)) s).1
            (P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
              (M.proj (hMPC.zStar x)) s).2
            (M.proj (hMPC.zStar x))‖
      _ ≤ (hLip.L_gc / (η * δ)) *
            ‖(P.flow (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
                (M.proj (hMPC.zStar x)) s).2 -
              hFast.xiEq x (M.proj (hMPC.zStar x))‖ +
            (hLip.L_gc / η) * C_x * ‖x - hRed.xStar‖ := hbd
      _ ≤ (hLip.L_gc / (η * δ)) * (δ * C_xi * ‖x - hRed.xStar‖) +
            (hLip.L_gc / η) * C_x * ‖x - hRed.xStar‖ :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left hxis (div_nonneg hLip.L_gc_pos.le (mul_pos hη hδ).le)) _
      _ = C_fast_man * ‖x - hRed.xStar‖ := by rw [hmul_xi]; dsimp [C_fast_man]; ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hδ] at hint_le
  linarith

/-- Uniform `O(δ ^ 2)` discrepancy between the sampled slow state initialized on the steady-state
manifold and the sampled reduced state. -/
theorem sampledSlow_sub_sampledReduced_le {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₁ : ℝ} (hη : 0 < η) :
    ∃ C_slow_man > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ →
      ∀ ⦃x : E⦄, x ∈ feasSet M →
        ∀ ⦃xR : ℝ → E⦄, IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR →
          ‖sampledSlow P (η * δ) x (hFast.xiEq x (M.proj (hMPC.zStar x)))
              (M.proj (hMPC.zStar x)) δ -
            sampledReduced P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR‖ ≤
            δ ^ 2 * C_slow_man * ‖x - hRed.xStar‖ := by
  obtain ⟨C_x, hC_x_pos, hfst⟩ :=
    flow_fst_sub_init_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := δ_bar₁)
  obtain ⟨C_xi, hC_xi_pos, hsnd⟩ :=
    flow_snd_manifold_dev_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := δ_bar₁)
  let L_red : ℝ := hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2)
  let L_f_tilde : ℝ := L_red * (1 + hMPC.L_proj * hMPC.L_zStar) * Real.exp (L_red * δ_bar₁)
  let C_slow_man : ℝ := hLip.L_fc * (C_x + (1 + hFast.L_xi) * L_f_tilde + C_xi)
  have hL_f_tilde_pos : 0 < L_f_tilde := by
    have hLfc : 0 < hLip.L_fc := hLip.L_fc_pos
    have hLproj : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hLz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    have hsq : 0 < Real.sqrt (1 + hFast.L_xi ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hexp : 0 < Real.exp (L_red * δ_bar₁) := Real.exp_pos _
    dsimp [L_f_tilde, L_red]
    positivity
  have hC_pos : 0 < C_slow_man := by
    have hLfc : 0 < hLip.L_fc := hLip.L_fc_pos
    have hLxi : 0 < hFast.L_xi := hFast.L_xi_pos
    positivity
  refine ⟨C_slow_man, hC_pos, fun δ hδ hδ_lt x hx xR hxR ↦ ?_⟩
  have hε : 0 < η * δ := mul_pos hη hδ
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  let u : U := M.proj (hMPC.zStar x)
  let ξ : F := hFast.xiEq x u
  have hz : hMPC.zStar x ∈ M.domZ := hMPC.zStar_mem hx
  have hu : u ∈ P.domU := hMPC.proj_mem hz
  have hξ : ξ ∈ P.domXi := hFast.xiEq_mem hx_dom hu
  have hint₁ : IntervalIntegrable
      (fun s ↦ P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u) volume 0 δ :=
    (continuousOn_fc_along_flow hFlow hLip hε hx_dom hξ hu).intervalIntegrable_of_Icc hδ.le
  have hint₂ : IntervalIntegrable (fun s ↦ reducedField P hFast.xiEq (xR s) u) volume 0 δ :=
    (continuousOn_reducedField_along_flow hLip hFast hu hxR).intervalIntegrable_of_Icc hδ.le
  rw [sampledSlow_def, sampledReduced_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hint₁ hint₂]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) δ,
      ‖P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
          reducedField P hFast.xiEq (xR s) u‖ ≤
        δ * C_slow_man * ‖x - hRed.xStar‖ := by
    intro s hs
    rw [Set.uIoc_of_le hδ.le] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1.le, hs.2⟩
    have hm := hFlow.flow_mem hε hx_dom hξ hu hs_icc.1
    have hxR_dom : xR s ∈ P.domX := hxR.2.2.1 s hs_icc
    have hxiR_dom : hFast.xiEq (xR s) u ∈ P.domXi := hFast.xiEq_mem hxR_dom hu
    have hfc := hLip.fc_lipschitz hm.1 hxR_dom hm.2 hxiR_dom hu hu
    have htri : ‖WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).1 - xR s,
        WithLp.toLp 2 ((P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u, u - u))‖ ≤
        ‖(P.flow (η * δ) x ξ u s).1 - xR s‖ +
          ‖(P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u‖ := by
      simpa [sub_self] using norm_triple_toLp_le_sum ((P.flow (η * δ) x ξ u s).1 - xR s)
        ((P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u) (u - u)
    have hxs : ‖(P.flow (η * δ) x ξ u s).1 - x‖ ≤ δ * C_x * ‖x - hRed.xStar‖ := by
      have h1 := hfst hδ hδ_lt hx hξ hz hs_icc
      simp only [u, ξ, sub_self, norm_zero, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs_icc.2 hC_x_pos.le) (norm_nonneg _))
    have hxRs : ‖xR s - x‖ ≤ δ * L_f_tilde * ‖x - hRed.xStar‖ := by
      have h1 := reducedFlow_sub_init_le hLip hFast hMPC hRed hδ_lt.le hx hxR hs_icc
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs_icc.2 hL_f_tilde_pos.le) (norm_nonneg _))
    have hxis : ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ ≤ δ * C_xi * ‖x - hRed.xStar‖ :=
      hsnd hδ hδ_lt hx hs_icc
    have hdiff_x : ‖(P.flow (η * δ) x ξ u s).1 - xR s‖ ≤
        ‖(P.flow (η * δ) x ξ u s).1 - x‖ + ‖xR s - x‖ := by
      have heq : (P.flow (η * δ) x ξ u s).1 - xR s =
          ((P.flow (η * δ) x ξ u s).1 - x) - (xR s - x) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have hdiff_xi : ‖(P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u‖ ≤
        ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ + hFast.L_xi * ‖xR s - x‖ := by
      have htri2 : ‖(P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u‖ ≤
          ‖(P.flow (η * δ) x ξ u s).2 - ξ‖ + ‖ξ - hFast.xiEq (xR s) u‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          ((P.flow (η * δ) x ξ u s).2 - ξ) (ξ - hFast.xiEq (xR s) u)
      have hxi_lip := hFast.xiEq_lipschitz hx_dom hxR_dom hu hu
      have hlp : ‖WithLp.toLp 2 (x - xR s, u - u)‖ ≤ ‖xR s - x‖ := by
        have h := norm_toLp_two_le_add (x - xR s) (u - u)
        simp [sub_self, norm_sub_rev] at h ⊢
      exact htri2.trans (add_le_add_right
        (hxi_lip.trans (mul_le_mul_of_nonneg_left hlp hFast.L_xi_pos.le)) _)
    have hsum : ‖(P.flow (η * δ) x ξ u s).1 - xR s‖ +
        ‖(P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u‖ ≤
        δ * (C_x + (1 + hFast.L_xi) * L_f_tilde + C_xi) * ‖x - hRed.xStar‖ := by
      have hLxi_nn : 0 ≤ hFast.L_xi := hFast.L_xi_pos.le
      nlinarith
    calc ‖P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
            reducedField P hFast.xiEq (xR s) u‖
      _ = ‖P.fc (P.flow (η * δ) x ξ u s).1 (P.flow (η * δ) x ξ u s).2 u -
            P.fc (xR s) (hFast.xiEq (xR s) u) u‖ := rfl
      _ ≤ hLip.L_fc * (‖(P.flow (η * δ) x ξ u s).1 - xR s‖ +
            ‖(P.flow (η * δ) x ξ u s).2 - hFast.xiEq (xR s) u‖) :=
          hfc.trans (mul_le_mul_of_nonneg_left htri hLip.L_fc_pos.le)
      _ ≤ hLip.L_fc * (δ * (C_x + (1 + hFast.L_xi) * L_f_tilde + C_xi) * ‖x - hRed.xStar‖) :=
          mul_le_mul_of_nonneg_left hsum hLip.L_fc_pos.le
      _ = δ * C_slow_man * ‖x - hRed.xStar‖ := by dsimp [C_slow_man]; ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hδ] at hint_le
  nlinarith

end CoupledBounds

end Papers.arxiv_2606_24641
