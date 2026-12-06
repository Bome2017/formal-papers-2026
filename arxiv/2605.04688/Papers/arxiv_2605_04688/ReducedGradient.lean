module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2605_04688.LinearizedState

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fréchet Differentiability, Lagrangian Identity, and Reduced Cost Gradient

Quadratic Grönwall linearization remainder and Fréchet differentiability of the control-to-state
map $u \mapsto (X_u, a_u) \in C([0, T] \times [0, 1]; \mathbb{R}^2 \times \mathbb{R}^2)$ and
regularized interface length, integration-by-parts and Lagrangian duality identities (`eq:IBP`,
`eq:Lagrangian_id`), and the reduced cost Fréchet derivative and componentwise $L^2$ gradient
(`eq:DJ`, `eq:grad_uk`, Proposition `prop:adjoint`, Remark `rem:disc_cont_consistency`).

## Main declarations

* `Papers.arxiv_2605_04688.exists_state_linearization_remainder`,
  `Papers.arxiv_2605_04688.statePairMap`, `Papers.arxiv_2605_04688.linStatePairCLM`,
  `Papers.arxiv_2605_04688.hasFDerivAt_statePairMap`,
  `Papers.arxiv_2605_04688.hasFDerivAt_regInterfaceLength`.
* `Papers.arxiv_2605_04688.ibp_linStatePos_adjointP`,
  `Papers.arxiv_2605_04688.ibp_linStateTan_adjointQ`,
  `Papers.arxiv_2605_04688.inner_adjointQ_linStateTan_terminal_eq`,
  `Papers.arxiv_2605_04688.lagrangian_identity`.
* `Papers.arxiv_2605_04688.adjointModeGrad`, `Papers.arxiv_2605_04688.reducedCostGrad`,
  `Papers.arxiv_2605_04688.inner_reducedCostGrad_eq`,
  `Papers.arxiv_2605_04688.hasFDerivAt_costFunctional`,
  `Papers.arxiv_2605_04688.hasGradientAt_costFunctional`,
  `Papers.arxiv_2605_04688.ae_reducedCostGrad_apply`,
  `Papers.arxiv_2605_04688.fderiv_costFunctional_singleMode`,
  `Papers.arxiv_2605_04688.ae_reducedCostGrad_apply_of_diagonal_gram`,
  `Papers.arxiv_2605_04688.reduced_gradient_via_adjoint`.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`, Section 3.2 (Proposition 3.8 (`prop:adjoint`),
  Remark 3.9 (`rem:disc_cont_consistency`), lines 555--632).

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section Helpers

private lemma rx_forcing_split {G : Type*} [AddCommGroup G] (vu1 vdu1 vu0 Adx vdu0 : G) :
    (Adx + vdu0) - (vu1 + vdu1 - vu0) = -((vu1 - vu0 - Adx) + (vdu1 - vdu0)) := by abel

private lemma ra_forcing_split {G : Type*} [AddCommGroup G]
    (Ju0_da DJ_dx DJ_err Jdu0_a0 Ju1_a0 Ju1_da Jdu1_a0 Jdu1_da Ju0_a0 : G) :
    (Ju0_da + ((DJ_dx - DJ_err) + Jdu0_a0)) -
      (Ju1_a0 + Ju1_da + (Jdu1_a0 + Jdu1_da) - Ju0_a0) =
    -((Ju1_da - Ju0_da) + (Ju1_a0 - Ju0_a0 - DJ_dx) + DJ_err +
      (Jdu1_a0 - Jdu0_a0) + Jdu1_da) := by abel

private lemma integrable_fun_sum {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (S : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    change Integrable (f i + fun x ↦ ∑ j ∈ S, f j x) μ
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_fun_sum {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Set α} (S : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    change ContinuousOn (f i + fun x ↦ ∑ j ∈ S, f j x) s
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_regNormGrad {ε : ℝ} (hε : 0 < ε) : Continuous (regNormGrad ε) := by
  rw [Metric.continuous_iff]
  intro z δ hδ
  have hpos : 0 < 2 / ε := div_pos two_pos hε
  refine ⟨δ / (2 / ε), div_pos hδ hpos, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  exact (norm_regNormGrad_sub_le hε w z).trans_lt
    ((mul_lt_mul_of_pos_left hw hpos).trans_eq (mul_div_cancel₀ δ hpos.ne'))

private lemma hasFDerivAt_of_quad_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {u : E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ δu : E, ‖δu‖ ≤ 1 → ‖f (u + δu) - f u - f' δu‖ ≤ C * ‖δu‖ ^ 2) :
    HasFDerivAt f f' u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hK : 0 < C + 1 := by linarith
  refine Metric.eventually_nhds_iff.mpr
    ⟨min 1 (c / (C + 1)), lt_min one_pos (div_pos hc hK), fun δu hδu ↦ ?_⟩
  rw [dist_zero_right] at hδu
  calc ‖f (u + δu) - f u - f' δu‖
    _ ≤ C * ‖δu‖ ^ 2 := h δu (hδu.le.trans (min_le_left _ _))
    _ ≤ (C + 1) * (c / (C + 1)) * ‖δu‖ := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
          (hδu.le.trans (min_le_right _ _)) (norm_nonneg _) hK.le) (norm_nonneg _)
    _ = c * ‖δu‖ := by field_simp [hK.ne']

private lemma inner_gramOp_left_eq_integral (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    {T : ℝ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (hT : 0 ≤ T)
    (u δu : ControlSpace N T) :
    ⟪gramOp Ω h T u, δu⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t), δu t⟫_ℝ := by
  rw [real_inner_comm, inner_gramOp_eq_integral Ω h hT δu u]
  exact intervalIntegral.integral_congr fun _ _ ↦ real_inner_comm _ _

private lemma integrableOn_inner_continuousOn_left {T : ℝ}
    {p g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ ⟪p t, g t⟫_ℝ) (Icc 0 T) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪p t, g t⟫_ℝ) (volume.restrict (Icc 0 T)) :=
    isBoundedBilinearMap_inner.continuous.comp_aestronglyMeasurable
      ((hp.aestronglyMeasurable measurableSet_Icc).prodMk hg.aestronglyMeasurable)
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  refine Integrable.mono' (hg.norm.const_mul (max Mp 0)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (p t) (g t)).trans
    (mul_le_mul_of_nonneg_right ((hMp t ht).trans (le_max_left Mp 0)) (norm_nonneg (g t)))

private lemma integrableOn_control_coord {N : ℕ} {T : ℝ} (w : ControlSpace N T) (k : Fin N) :
    IntegrableOn (fun t ↦ w t k) (Icc 0 T) :=
  Integrable.mono' (integrableOn_norm_control w)
    ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
    (Eventually.of_forall fun t ↦ PiLp.norm_apply_le (w t) k)

private lemma integrableOn_control_coord_mul {N : ℕ} {T : ℝ} (w : ControlSpace N T) (k : Fin N)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    IntegrableOn (fun t ↦ w t k * φ t) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine Integrable.mono' ((integrableOn_norm_control w).mul_const (max M 0))
    ((integrableOn_control_coord w k).aestronglyMeasurable.mul
      (hφ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le (w t) k)
    ((hM t ht).trans (le_max_left M 0)) (abs_nonneg _) (norm_nonneg _)

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ S, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ S, f j x) = ∑ j ∈ S, f j from
        funext fun x ↦ (Finset.sum_apply x S f).symm]
      exact IntervalIntegrable.sum S fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i S)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_intervalIntegral_space {T : ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (fun z : ℝ × ℝ ↦ Φ z.1 z.2) (Icc 0 T ×ˢ Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..1, Φ t s) (Icc 0 T) := by
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ)
  rw [Metric.continuousOn_iff]
  intro t ht η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / 2) (half_pos hη)
  refine ⟨δ, hδ_pos, fun t' ht' hdist ↦ ?_⟩
  have hcont : ∀ r ∈ Icc 0 T, ContinuousOn (fun s ↦ Φ r s) (Icc 0 1) := fun r hr ↦
    hΦ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hr, hs⟩
  have hi' := (hcont t' ht').intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi := (hcont t ht).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi' hi, ← Real.norm_eq_abs]
  refine (le_trans (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ η / 2)
    zero_le_one ?_ intervalIntegrable_const) (by simp)).trans_lt (half_lt_self hη)
  refine Eventually.of_forall fun s hs ↦ ?_
  have hd : dist (t', s) (t, s) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
  rw [Real.norm_eq_abs, ← Real.dist_eq]
  exact (hδ (t', s) ⟨ht', ⟨hs.1.le, hs.2⟩⟩ (t, s) ⟨ht, ⟨hs.1.le, hs.2⟩⟩ hd).le

private lemma continuousOn_intervalIntegral_control_mul {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (w : ControlSpace N T) (k : Fin N) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (fun z : ℝ × ℝ ↦ Φ z.1 z.2) (Icc 0 T ×ˢ Icc 0 1)) :
    ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..T, w t k * Φ t s) (Icc 0 1) := by
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ)
  have hterm_int : ∀ s ∈ Icc 0 1, IntegrableOn (fun t ↦ w t k * Φ t s) (Icc 0 T) := fun s hs ↦
    integrableOn_control_coord_mul w k
      (hΦ.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hs⟩)
  rw [Metric.continuousOn_iff]
  intro s hs η hη
  let C := Real.sqrt T * ‖w‖ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.sqrt T * ‖w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    dsimp only [C]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / (2 * C)) (div_pos hη (by positivity))
  refine ⟨δ, hδ_pos, fun s' hs' hdist ↦ ?_⟩
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hterm_int s' hs')
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hterm_int s hs)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi' hi, ← Real.norm_eq_abs]
  have hw_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((integrableOn_norm_control w).mul_const (η / (2 * C)))
  have hle : ‖∫ t in (0 : ℝ)..T, (w t k * Φ t s' - w t k * Φ t s)‖ ≤
      (Real.sqrt T * ‖w‖) * (η / (2 * C)) := by
    calc ‖∫ t in (0 : ℝ)..T, (w t k * Φ t s' - w t k * Φ t s)‖
      _ ≤ ∫ t in (0 : ℝ)..T, ‖w t‖ * (η / (2 * C)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hT ?_ hw_iv
          refine Eventually.of_forall fun t ht ↦ ?_
          have hd : dist (t, s') (t, s) < δ := by
            simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le (w t) k) (by
            rw [← Real.dist_eq]
            exact (hδ (t, s') ⟨⟨ht.1.le, ht.2⟩, hs'⟩ (t, s) ⟨⟨ht.1.le, ht.2⟩, hs⟩ hd).le)
            (abs_nonneg _) (norm_nonneg _)
      _ = (∫ t in (0 : ℝ)..T, ‖w t‖) * (η / (2 * C)) := intervalIntegral.integral_mul_const _ _
      _ ≤ (Real.sqrt T * ‖w‖) * (η / (2 * C)) :=
          mul_le_mul_of_nonneg_right (integral_norm_control_le hT w) (by positivity)
  have hleC : Real.sqrt T * ‖w‖ ≤ C := by dsimp only [C]; linarith
  have hlt : (Real.sqrt T * ‖w‖) * (η / (2 * C)) < η :=
    ((mul_le_mul_of_nonneg_right hleC (by positivity)).trans_eq
      (by field_simp [hC_pos.ne'])).trans_lt (half_lt_self hη)
  exact hle.trans_lt hlt

private lemma intervalIntegral_swap_control_sum {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (w : ControlSpace N T) {Φ : Fin N → ℝ → ℝ → ℝ}
    (hΦ : ∀ k : Fin N, ContinuousOn (fun z : ℝ × ℝ ↦ Φ k z.1 z.2) (Icc 0 T ×ˢ Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T, ∑ k : Fin N, w t k * Φ k t s) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1, ∑ k : Fin N, w t k * Φ k t s := by
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun s t ↦ ∑ k : Fin N, w t k * Φ k t s) ?_
  have hsub : uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := by
    rw [uIoc_of_le zero_le_one, uIoc_of_le hT]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  refine IntegrableOn.mono_set (integrable_fun_sum Finset.univ fun k _ ↦ ?_) hsub
  let μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) =
      μ₁.prod μ₂ := by rw [Measure.volume_eq_prod, Measure.prod_restrict]
  change Integrable (fun z : ℝ × ℝ ↦ w z.2 k * Φ k z.2 z.1)
    ((volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T))
  rw [hprod_eq]
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ₁ :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hw_prod : Integrable (fun z : ℝ × ℝ ↦ w z.2 k) (μ₁.prod μ₂) := by
    simpa only [one_mul] using h1.mul_prod (integrableOn_control_coord w k)
  have hΦ_swap : ContinuousOn (fun z : ℝ × ℝ ↦ Φ k z.2 z.1) (Icc 0 1 ×ˢ Icc 0 T) :=
    (hΦ k).comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ_swap
  have hΦ_meas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ Φ k z.2 z.1) (μ₁.prod μ₂) := by
    rw [← hprod_eq]
    exact hΦ_swap.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  refine Integrable.mono' (hw_prod.norm.mul_const (max M 0))
    (hw_prod.aestronglyMeasurable.mul hΦ_meas) ?_
  rw [← hprod_eq, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  refine Eventually.of_forall fun z hz ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left M 0)) (abs_nonneg _)

private lemma ibp_intervalIntegral_inner {T : ℝ} (hT : 0 ≤ T)
    {y p y' p' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy_ac : AbsolutelyContinuousOnInterval y 0 T)
    (hp_ac : AbsolutelyContinuousOnInterval p 0 T)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hp_cont : ContinuousOn p (Icc 0 T))
    (hy_int : IntegrableOn y' (Icc 0 T)) (hp_int : IntegrableOn p' (Icc 0 T))
    (hy_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (y' t) t)
    (hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p (p' t) t) :
    (∫ t in (0 : ℝ)..T, ⟪p t, deriv y t⟫_ℝ) =
      ⟪p T, y T⟫_ℝ - ⟪p 0, y 0⟫_ℝ - ∫ t in (0 : ℝ)..T, ⟪deriv p t, y t⟫_ℝ := by
  have hφ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪p t, y t⟫_ℝ) 0 T :=
    (hp_ac.prodMk hy_ac).comp_of_contDiffAt
      (φ := fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ⟪q.1, q.2⟫_ℝ)
      fun _ _ ↦ contDiff_inner.contDiffAt
  have hpy'_int := integrableOn_inner_continuousOn_left hp_cont hy_int
  have hp'y_int := (integrableOn_inner_continuousOn_left hy_cont hp_int).congr_fun
    (fun _ _ ↦ real_inner_comm _ _) measurableSet_Icc
  have hpy_eq : (∫ t in (0 : ℝ)..T, ⟪p t, deriv y t⟫_ℝ) = ∫ t in (0 : ℝ)..T, ⟪p t, y' t⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_ae] with t hyt ht
    rw [uIoc_of_le hT] at ht; rw [(hyt (Ioc_subset_Icc_self ht)).deriv]
  have hp'y_eq : (∫ t in (0 : ℝ)..T, ⟪deriv p t, y t⟫_ℝ) = ∫ t in (0 : ℝ)..T, ⟪p' t, y t⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp_ae] with t hpt ht
    rw [uIoc_of_le hT] at ht; rw [(hpt (Ioc_subset_Icc_self ht)).deriv]
  have htot : (∫ t in (0 : ℝ)..T, (⟪p t, y' t⟫_ℝ + ⟪p' t, y t⟫_ℝ)) =
      ⟪p T, y T⟫_ℝ - ⟪p 0, y 0⟫_ℝ := by
    rw [← hφ_ac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hy_ae] with t hpt hyt ht
    rw [uIoc_of_le hT] at ht
    exact (((hpt (Ioc_subset_Icc_self ht)).inner ℝ (hyt (Ioc_subset_Icc_self ht))).deriv).symm
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hpy'_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hp'y_int)] at htot
  rw [hpy_eq, hp'y_eq]; linarith

private lemma continuousOn_streamVelocity_basis {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N) :
    ContinuousOn (streamVelocity (h k)) (closure Ω) := by
  have hgrad : ContDiff ℝ 1 (gradient (extBasis hΩ hb k)) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
      ((contDiff_extBasis hΩ hb k).fderiv_right (m := 1) (by simp))
  have hc : Continuous (streamVelocity (extBasis hΩ hb k)) := by
    rw [show streamVelocity (extBasis hΩ hb k) =
        fun y ↦ symplecticJ (gradient (extBasis hΩ hb k) y) from
      funext fun y ↦ streamVelocity_def _ y]
    exact symplecticJ.continuous.comp hgrad.continuous
  exact hc.continuousOn.congr fun _ hx ↦ (streamVelocity_extBasis_eq_on_closure hΩ hb k hx).symm

private lemma continuousOn_symplecticHessian_basis {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N) :
    ContinuousOn (fun x ↦ symplecticJ.comp (fderiv ℝ (gradient (h k)) x)) (closure Ω) := by
  let compJ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) symplecticJ
  have hgrad : ContDiff ℝ 2 (gradient (extBasis hΩ hb k)) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
      ((contDiff_extBasis hΩ hb k).fderiv_right (m := 2) (by simp))
  have hc : Continuous (fun x ↦ compJ (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) :=
    compJ.continuous.comp (hgrad.fderiv_right (m := 1) (by norm_num)).continuous
  refine hc.continuousOn.congr fun x hx ↦ ?_
  obtain ⟨U, hU_open, hU_sub, hU_eq⟩ := extBasis_eqOn_nhds_closure hΩ hb
  have hev : gradient (extBasis hΩ hb k) =ᶠ[𝓝 x] gradient (h k) := by
    filter_upwards [hU_open.mem_nhds (hU_sub hx)] with y hy
    have hev_y := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) (hU_eq k)
    simp only [gradient, hev_y.fderiv_eq]
  change symplecticJ.comp (fderiv ℝ (gradient (h k)) x) =
    symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)
  rw [hev.fderiv_eq]

end Helpers

/-! ### Quadratic Grönwall remainder and Fréchet differentiability of state and length -/

section StateDifferentiability

variable {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
  {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- **Second-order Grönwall linearization remainder**: for every $u \in L^2(0, T; \mathbb{R}^N)$,
there exists $C_{\mathrm{rem}} \ge 0$ such that for all $\|\delta u\|_{L^2} \le 1$ and
$(t, s) \in [0, T] \times [0, 1]$, both $|X_{u+\delta u} - X_u - \delta X|$ and
$|a_{u+\delta u} - a_u - \delta a|$ are bounded by $C_{\mathrm{rem}}\,\|\delta u\|_{L^2}^2$. -/
theorem exists_state_linearization_remainder
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ (δu : ControlSpace N T), ‖δu‖ ≤ 1 →
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        ‖statePos hΩ hb hT (u + δu) γ₀ t s - statePos hΩ hb hT u γ₀ t s -
            linStatePos hΩ hb hT u δu γ₀ t s‖ ≤ C_rem * ‖δu‖ ^ 2 ∧
        ‖stateTan hΩ hb hT (u + δu) γ₀ t s - stateTan hΩ hb hT u γ₀ t s -
            linStateTan hΩ hb hT u δu γ₀ t s‖ ≤ C_rem * ‖δu‖ ^ 2 := by
  obtain ⟨L, hL_nn, hL_lip⟩ := exists_state_control_lipschitz hΩ hb hT hγ (‖u‖ + 1)
  obtain ⟨C₁, hC₁_nn, hC₁_le⟩ := exists_extVelocityField_lip hΩ hb
  obtain ⟨C₂, hC₂_nn, hC₂_le⟩ := exists_extVelocityField_taylor_bound hΩ hb
  obtain ⟨CJ, hCJ_nn, hCJ_le⟩ := exists_velJacobian_extBasis_bound hΩ hb
  obtain ⟨C₃, hC₃_nn, hC₃_le⟩ := exists_velJacobian_extBasis_lip hΩ hb
  obtain ⟨M₃, _, hM₃_nn, _, hM₃_le, _⟩ := exists_fderiv_velJacobian_extBasis_bound_lip hΩ hb
  obtain ⟨C₄, hC₄_nn, hC₄_le⟩ := exists_velJacobian_extBasis_taylor_bound hΩ hb
  let Ma := tangentBoundU Ω h γ₀ u
  let Mq := adjointQBoundU Ω h u
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]; rw [tangentBoundU_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMq_nn : 0 ≤ Mq := by dsimp only [Mq]; rw [adjointQBoundU_def]; exact Real.exp_nonneg _
  let CrX := (C₂ * L ^ 2 * Real.sqrt T * ‖u‖ + C₁ * L * Real.sqrt T) * Mq
  have hCrX_nn : 0 ≤ CrX := mul_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hC₂_nn (sq_nonneg L))
      (Real.sqrt_nonneg _)) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hC₁_nn hL_nn) (Real.sqrt_nonneg _))) hMq_nn
  let K₁ := C₃ * L ^ 2 + C₄ * Ma * L ^ 2 + M₃ * Ma * CrX
  let K₂ := C₃ * Ma * L + CJ * L
  have hK₁_nn : 0 ≤ K₁ := add_nonneg (add_nonneg (mul_nonneg hC₃_nn (sq_nonneg L))
    (mul_nonneg (mul_nonneg hC₄_nn hMa_nn) (sq_nonneg L)))
    (mul_nonneg (mul_nonneg hM₃_nn hMa_nn) hCrX_nn)
  have hK₂_nn : 0 ≤ K₂ := add_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hL_nn)
    (mul_nonneg hCJ_nn hL_nn)
  let Cra := (K₁ * Real.sqrt T * ‖u‖ + K₂ * Real.sqrt T) * Mq
  refine ⟨max CrX Cra, hCrX_nn.trans (le_max_left _ _), fun δu hδu t ht s hs ↦ ?_⟩
  have hu_add_le : ‖u + δu‖ ≤ ‖u‖ + 1 := (norm_add_le u δu).trans (by linarith)
  have hΔ_le : ∀ r ∈ Icc 0 T,
      ‖statePos hΩ hb hT (u + δu) γ₀ r s - statePos hΩ hb hT u γ₀ r s‖ ≤ L * ‖δu‖ ∧
      ‖stateTan hΩ hb hT (u + δu) γ₀ r s - stateTan hΩ hb hT u γ₀ r s‖ ≤ L * ‖δu‖ := fun r hr ↦ by
    simpa only [add_sub_cancel_left] using hL_lip (u + δu) u hu_add_le (by linarith) r hr s hs
  have hrX_all : ∀ r ∈ Icc 0 T,
      ‖statePos hΩ hb hT (u + δu) γ₀ r s - statePos hΩ hb hT u γ₀ r s -
          linStatePos hΩ hb hT u δu γ₀ r s‖ ≤ CrX * ‖δu‖ ^ 2 := by
    intro r hr
    rw [norm_sub_rev, linStatePos_def hΩ hb hT u δu γ₀ r s]
    let hf₁ := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT (u + δu)).choose_spec.2
    let hf₀ := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
    let g₁ := fun τ ↦ extVelocityField hΩ hb (u + δu) τ (statePos hΩ hb hT (u + δu) γ₀ τ s)
    let g₀ := fun τ ↦ extVelocityField hΩ hb u τ (statePos hΩ hb hT u γ₀ τ s)
    have hg₁_int := hf₁.integrableOn_comp (continuousOn_statePos_time hΩ hb hT (u + δu) γ₀ s)
    have hg₀_int := hf₀.integrableOn_comp (continuousOn_statePos_time hΩ hb hT u γ₀ s)
    have hbd := norm_linState_forwardSol_sub_le_of_ae hΩ hb hT u δu hγ hs _ 0
      (fun ρ ↦ statePos hΩ hb hT (u + δu) γ₀ ρ s - statePos hΩ hb hT u γ₀ ρ s)
      (fun τ ↦ g₁ τ - g₀ τ) 0 (C₂ * L ^ 2 * ‖δu‖ ^ 2) (C₁ * L * ‖δu‖) le_rfl
      (mul_nonneg (mul_nonneg hC₂_nn (sq_nonneg L)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hC₁_nn hL_nn) (norm_nonneg _))
      (isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s)
      ((continuousOn_statePos_time hΩ hb hT (u + δu) γ₀ s).sub
        (continuousOn_statePos_time hΩ hb hT u γ₀ s))
      (hg₁_int.sub hg₀_int)
      (fun ρ hρ ↦ by
        have hsub : Icc 0 ρ ⊆ Icc 0 T := Icc_subset_Icc_right hρ.2
        have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          (hg₁_int.mono_set hsub)
        have hi₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          (hg₀_int.mono_set hsub)
        simp only [statePos_def, hamiltonianFlow_zero, sub_self, zero_add]
        rw [hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT (u + δu) (γ₀ s) hρ,
          hamiltonianFlow_eq_add_intervalIntegral_ext hΩ hb hT u (γ₀ s) hρ,
          add_sub_add_left_eq_sub]
        simp_rw [← statePos_def hΩ hb hT]
        exact (intervalIntegral.integral_sub hi₁ hi₀).symm)
      (by simp)
      (by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add u δu)] with τ hτ hτT
        let X₁ := statePos hΩ hb hT (u + δu) γ₀ τ s
        let X₀ := statePos hΩ hb hT u γ₀ τ s
        have hv_add : extVelocityField hΩ hb (u + δu) τ X₁ =
            extVelocityField hΩ hb u τ X₁ + extVelocityField hΩ hb δu τ X₁ := by
          rw [extVelocityField_def, extVelocityField_def, extVelocityField_def, hτ hτT,
            Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.add_apply, add_smul]
        dsimp only [g₁, g₀]
        rw [hv_add, rx_forcing_split, norm_neg]
        have hΔX := (hΔ_le τ hτT).1
        have hp1 : ‖extVelocityField hΩ hb u τ X₁ - extVelocityField hΩ hb u τ X₀ -
            velJacobian (extBasis hΩ hb) (u τ) X₀ (X₁ - X₀)‖ ≤ C₂ * L ^ 2 * ‖δu‖ ^ 2 * ‖u τ‖ :=
          ((hC₂_le u τ X₀ X₁).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hΔX 2)
            (mul_nonneg hC₂_nn (norm_nonneg _)))).trans (le_of_eq (by ring))
        have hp2 : ‖extVelocityField hΩ hb δu τ X₁ - extVelocityField hΩ hb δu τ X₀‖ ≤
            C₁ * L * ‖δu‖ * ‖δu τ‖ :=
          ((hC₁_le δu τ X₁ X₀).trans
            (mul_le_mul_of_nonneg_left hΔX (mul_nonneg hC₁_nn (norm_nonneg _)))).trans
            (le_of_eq (by ring))
        exact (norm_add_le _ _).trans (add_le_add hp1 hp2))
      hr
    exact hbd.trans (le_of_eq (by dsimp only [CrX, Mq]; ring))
  have hra_t : ‖stateTan hΩ hb hT (u + δu) γ₀ t s - stateTan hΩ hb hT u γ₀ t s -
      linStateTan hΩ hb hT u δu γ₀ t s‖ ≤ Cra * ‖δu‖ ^ 2 := by
    rw [norm_sub_rev, linStateTan_def hΩ hb hT u δu γ₀ t s]
    let hf₁ := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT (u + δu) γ₀ s
    let hf₀ := isCaratheodoryLipschitzOn_tangentODE hΩ hb hT u γ₀ s
    let g₁ := fun τ ↦ velJacobian (extBasis hΩ hb) ((u + δu) τ)
      (statePos hΩ hb hT (u + δu) γ₀ τ s) (stateTan hΩ hb hT (u + δu) γ₀ τ s)
    let g₀ := fun τ ↦ velJacobian (extBasis hΩ hb) (u τ)
      (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)
    have hg₁_int : IntegrableOn g₁ (Icc 0 T) :=
      (hf₁.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT (u + δu) γ₀ s)).congr_fun
        (fun _ _ ↦ add_zero _) measurableSet_Icc
    have hg₀_int : IntegrableOn g₀ (Icc 0 T) :=
      (hf₀.integrableOn_comp (continuousOn_stateTan_time hΩ hb hT u γ₀ s)).congr_fun
        (fun _ _ ↦ add_zero _) measurableSet_Icc
    have hbd := norm_linState_forwardSol_sub_le_of_ae hΩ hb hT u δu hγ hs _ 0
      (fun ρ ↦ stateTan hΩ hb hT (u + δu) γ₀ ρ s - stateTan hΩ hb hT u γ₀ ρ s)
      (fun τ ↦ g₁ τ - g₀ τ) 0 (K₁ * ‖δu‖ ^ 2) (K₂ * ‖δu‖) le_rfl
      (mul_nonneg hK₁_nn (sq_nonneg _)) (mul_nonneg hK₂_nn (norm_nonneg _))
      (isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s)
      ((continuousOn_stateTan_time hΩ hb hT (u + δu) γ₀ s).sub
        (continuousOn_stateTan_time hΩ hb hT u γ₀ s))
      (hg₁_int.sub hg₀_int)
      (fun ρ hρ ↦ by
        have hsub : Icc 0 ρ ⊆ Icc 0 T := Icc_subset_Icc_right hρ.2
        have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          (hg₁_int.mono_set hsub)
        have hi₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.1).mpr
          (hg₀_int.mono_set hsub)
        rw [stateTan_zero, stateTan_zero, sub_self, zero_add,
          stateTan_eq_add_intervalIntegral_ext hΩ hb hT (u + δu) γ₀ s hρ,
          stateTan_eq_add_intervalIntegral_ext hΩ hb hT u γ₀ s hρ,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₀])
      (by simp)
      (by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add u δu)] with τ hτ hτT
        let X₁ := statePos hΩ hb hT (u + δu) γ₀ τ s
        let X₀ := statePos hΩ hb hT u γ₀ τ s
        let a₁ := stateTan hΩ hb hT (u + δu) γ₀ τ s
        let a₀ := stateTan hΩ hb hT u γ₀ τ s
        let dX := linStatePos hΩ hb hT u δu γ₀ τ s
        let ΔX := X₁ - X₀; let Δa := a₁ - a₀
        let Ju₀ := velJacobian (extBasis hΩ hb) (u τ) X₀
        let Ju₁ := velJacobian (extBasis hΩ hb) (u τ) X₁
        let Jdu₀ := velJacobian (extBasis hΩ hb) (δu τ) X₀
        let Jdu₁ := velJacobian (extBasis hΩ hb) (δu τ) X₁
        let DJ := fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₀
        have hg₁_eq : g₁ τ = Ju₁ a₀ + Ju₁ Δa + (Jdu₁ a₀ + Jdu₁ Δa) := by
          have hjac_add : velJacobian (extBasis hΩ hb) ((u + δu) τ) X₁ = Ju₁ + Jdu₁ := by
            dsimp only [Ju₁, Jdu₁]
            rw [hτ hτT, Pi.add_apply, velJacobian_def, velJacobian_def, velJacobian_def,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.add_apply, add_smul]
          dsimp only [g₁]
          rw [hjac_add, add_apply]
          change Ju₁ a₁ + Jdu₁ a₁ = _
          rw [(add_sub_cancel a₀ a₁).symm, map_add, map_add]
        have hT₃_eq : velThirdOrder (extBasis hΩ hb) (u τ) X₀ a₀ dX =
            DJ ΔX a₀ - DJ (ΔX - dX) a₀ := by
          rw [velThirdOrder_apply, ← sub_apply, ← map_sub, sub_sub_cancel]
        change ‖(Ju₀ Δa + (velThirdOrder (extBasis hΩ hb) (u τ) X₀ a₀ dX + Jdu₀ a₀)) -
          (g₁ τ - Ju₀ a₀)‖ ≤ _
        rw [hT₃_eq, hg₁_eq, ra_forcing_split, norm_neg, ← sub_apply, ← sub_apply, ← sub_apply,
          ← sub_apply]
        have hΔX := (hΔ_le τ hτT).1; have hΔa := (hΔ_le τ hτT).2
        have ha₀_le := norm_stateTan_le hΩ hb hT u hγ hτT hs
        have ht1 : ‖(Ju₁ - Ju₀) Δa‖ ≤ C₃ * L ^ 2 * ‖δu‖ ^ 2 * ‖u τ‖ :=
          ((Ju₁ - Ju₀).le_opNorm Δa).trans ((mul_le_mul ((hC₃_le (u τ) X₁ X₀).trans
            (mul_le_mul_of_nonneg_left hΔX (mul_nonneg hC₃_nn (norm_nonneg _)))) hΔa
            (norm_nonneg _) (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
              (mul_nonneg hL_nn (norm_nonneg _)))).trans (le_of_eq (by ring)))
        have ht2 : ‖(Ju₁ - Ju₀ - DJ ΔX) a₀‖ ≤ C₄ * Ma * L ^ 2 * ‖δu‖ ^ 2 * ‖u τ‖ :=
          ((Ju₁ - Ju₀ - DJ ΔX).le_opNorm a₀).trans ((mul_le_mul ((hC₄_le (u τ) X₀ X₁).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔX 2)
              (mul_nonneg hC₄_nn (norm_nonneg _)))) ha₀_le (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC₄_nn (norm_nonneg _)) (sq_nonneg _))).trans
            (le_of_eq (by ring)))
        have ht3 : ‖DJ (ΔX - dX) a₀‖ ≤ M₃ * Ma * CrX * ‖δu‖ ^ 2 * ‖u τ‖ :=
          ((DJ (ΔX - dX)).le_opNorm a₀).trans ((mul_le_mul ((DJ.le_opNorm (ΔX - dX)).trans
            (mul_le_mul (hM₃_le (u τ) X₀) (hrX_all τ hτT) (norm_nonneg _)
              (mul_nonneg hM₃_nn (norm_nonneg _)))) ha₀_le (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _))
              (mul_nonneg hCrX_nn (sq_nonneg _)))).trans (le_of_eq (by ring)))
        have ht4 : ‖(Jdu₁ - Jdu₀) a₀‖ ≤ C₃ * Ma * L * ‖δu‖ * ‖δu τ‖ :=
          ((Jdu₁ - Jdu₀).le_opNorm a₀).trans ((mul_le_mul ((hC₃_le (δu τ) X₁ X₀).trans
            (mul_le_mul_of_nonneg_left hΔX (mul_nonneg hC₃_nn (norm_nonneg _)))) ha₀_le
            (norm_nonneg _) (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
              (mul_nonneg hL_nn (norm_nonneg _)))).trans (le_of_eq (by ring)))
        have ht5 : ‖Jdu₁ Δa‖ ≤ CJ * L * ‖δu‖ * ‖δu τ‖ :=
          (Jdu₁.le_opNorm Δa).trans ((mul_le_mul (hCJ_le (δu τ) X₁) hΔa (norm_nonneg _)
            (mul_nonneg hCJ_nn (norm_nonneg _))).trans (le_of_eq (by ring)))
        refine (norm_add_le _ _).trans ((add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans
              (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3))
            ht4)) ht5).trans (le_of_eq ?_))
        dsimp only [K₁, K₂]; ring)
      ht
    exact hbd.trans (le_of_eq (by dsimp only [Cra, Mq]; ring))
  exact ⟨(hrX_all t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hra_t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- Control-to-state map $u \mapsto (X_u, a_u) \in C([0, T] \times [0, 1];
\mathbb{R}^2 \times \mathbb{R}^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def statePairMap (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    C(↥(Icc (0 : ℝ) T) × ↥(Icc (0 : ℝ) 1),
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z ↦ (statePos hΩ hb hT u γ₀ z.1.1 z.2.1, stateTan hΩ hb hT u γ₀ z.1.1 z.2.1),
    ((continuousOn_statePos hΩ hb hT u hγ).prodMk
      (continuousOn_stateTan hΩ hb hT u hγ)).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun z ↦ ⟨z.1.2, z.2.2⟩⟩

@[simp]
lemma statePairMap_apply (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T)
    (z : ↥(Icc (0 : ℝ) T) × ↥(Icc (0 : ℝ) 1)) :
    statePairMap hΩ hb hT hγ u z =
      (statePos hΩ hb hT u γ₀ z.1.1 z.2.1, stateTan hΩ hb hT u γ₀ z.1.1 z.2.1) := by
  rw [statePairMap]; rfl

/-- Continuous linear map $\delta u \mapsto (\delta X, \delta a) \in C([0, T] \times [0, 1];
\mathbb{R}^2 \times \mathbb{R}^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def linStatePairCLM (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    ControlSpace N T →L[ℝ]
      C(↥(Icc (0 : ℝ) T) × ↥(Icc (0 : ℝ) 1),
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun δu ↦
        ⟨fun z ↦ (linStatePos hΩ hb hT u δu γ₀ z.1.1 z.2.1,
            linStateTan hΩ hb hT u δu γ₀ z.1.1 z.2.1),
          (continuousOn_linStatePair hΩ hb hT u δu hγ).comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))
            fun z ↦ ⟨z.1.2, z.2.2⟩⟩
      map_add' := fun δu₁ δu₂ ↦ ContinuousMap.ext fun ⟨⟨t, ht⟩, ⟨s, _⟩⟩ ↦
        Prod.ext (linStatePos_add hΩ hb hT u δu₁ δu₂ γ₀ s ht)
          (linStateTan_add hΩ hb hT u δu₁ δu₂ γ₀ s ht)
      map_smul' := fun c δu ↦ ContinuousMap.ext fun ⟨⟨t, ht⟩, ⟨s, _⟩⟩ ↦
        Prod.ext (linStatePos_smul hΩ hb hT u c δu γ₀ s ht)
          (linStateTan_smul hΩ hb hT u c δu γ₀ s ht) }
    (max (max (linStatePosBoundU Ω h u) (linStateTanBoundU Ω h γ₀ u)) 0)
    fun δu ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) (norm_nonneg δu))]
      rintro ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
      rw [Prod.norm_def]
      exact max_le
        ((norm_linStatePos_le hΩ hb hT u δu hγ ht hs).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)))
        ((norm_linStateTan_le hΩ hb hT u δu hγ ht hs).trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (norm_nonneg _)))

@[simp]
lemma linStatePairCLM_apply (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (hγ : IsW2InfCurve Ω γ₀) (u δu : ControlSpace N T)
    (z : ↥(Icc (0 : ℝ) T) × ↥(Icc (0 : ℝ) 1)) :
    linStatePairCLM hΩ hb hT hγ u δu z =
      (linStatePos hΩ hb hT u δu γ₀ z.1.1 z.2.1,
        linStateTan hΩ hb hT u δu γ₀ z.1.1 z.2.1) := by
  rw [linStatePairCLM]; rfl

/-- **Fréchet differentiability of the control-to-state map**
$u \mapsto (X_u, a_u) \in C([0, T] \times [0, 1]; \mathbb{R}^2 \times \mathbb{R}^2)$
(Proposition `prop:adjoint`, Step 1). -/
theorem hasFDerivAt_statePairMap (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    HasFDerivAt (statePairMap hΩ hb hT hγ) (linStatePairCLM hΩ hb hT hγ u) u := by
  obtain ⟨C_rem, hC_nn, hC_le⟩ := exists_state_linearization_remainder hΩ hb hT u hγ
  refine hasFDerivAt_of_quad_bound hC_nn fun δu hδu1 ↦ ?_
  rw [ContinuousMap.norm_le _ (mul_nonneg hC_nn (sq_nonneg _))]
  rintro ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
  simp only [ContinuousMap.sub_apply, statePairMap_apply, linStatePairCLM_apply,
    Prod.mk_sub_mk, Prod.norm_mk]
  exact max_le (hC_le δu hδu1 t ht s hs).1 (hC_le δu hδu1 t ht s hs).2

private lemma continuousOn_inner_regNormGrad_linStateTan
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn
      (fun s ↦ ⟪regNormGrad ε (stateTan hΩ hb hT u γ₀ t s),
        linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ) (Icc 0 1) :=
  ((continuous_regNormGrad hε).comp_continuousOn
    ((continuousOn_stateTan hΩ hb hT u hγ).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨ht, hs⟩)).inner
    ((continuousOn_linStateTan hΩ hb hT u δu hγ).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨ht, hs⟩)

/-- Continuous linear functional
$\delta u \mapsto \int_0^1 \langle \nabla\ell_\varepsilon(a(t, s)), \delta a(t, s) \rangle\,ds$
giving the Fréchet derivative of `regInterfaceLength` at time $t$. -/
@[nolint defsWithUnderscore]
noncomputable def regInterfaceLengthFDeriv (hΩ : TauCeti.IsC2BoundedDomain Ω)
    (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T)
    (hγ : IsW2InfCurve Ω γ₀) {t : ℝ} (ht : t ∈ Icc 0 T) : ControlSpace N T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun δu ↦ ∫ s in (0 : ℝ)..1,
        ⟪regNormGrad ε (stateTan hΩ hb hT u γ₀ t s), linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ
      map_add' := fun δu₁ δu₂ ↦ by
        have hi₁ := (continuousOn_inner_regNormGrad_linStateTan hΩ hb hT hε u δu₁ hγ
          ht).intervalIntegrable_of_Icc (μ := volume) zero_le_one
        have hi₂ := (continuousOn_inner_regNormGrad_linStateTan hΩ hb hT hε u δu₂ hγ
          ht).intervalIntegrable_of_Icc (μ := volume) zero_le_one
        rw [← intervalIntegral.integral_add hi₁ hi₂]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [linStateTan_add hΩ hb hT u δu₁ δu₂ γ₀ s ht, inner_add_right]
      map_smul' := fun c δu ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [linStateTan_smul hΩ hb hT u c δu γ₀ s ht, inner_smul_right] }
    (max (linStateTanBoundU Ω h γ₀ u) 0)
    fun δu ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (intervalIntegral.norm_integral_le_of_norm_le
        (g := fun _ ↦ max (linStateTanBoundU Ω h γ₀ u) 0 * ‖δu‖) zero_le_one ?_
        intervalIntegrable_const).trans_eq (by simp)
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_regNormGrad_le_one hε _)
        (norm_linStateTan_le hΩ hb hT u δu hγ ht ⟨hs.1.le, hs.2⟩) (norm_nonneg _)
        zero_le_one).trans (by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

@[simp]
lemma regInterfaceLengthFDeriv_apply (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    regInterfaceLengthFDeriv hΩ hb hT hε u hγ ht δu =
      ∫ s in (0 : ℝ)..1,
        ⟪regNormGrad ε (stateTan hΩ hb hT u γ₀ t s), linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ := by
  rw [regInterfaceLengthFDeriv]; rfl

/-- **Fréchet differentiability of `regInterfaceLength`** with respect to $u \in L^2(0, T;
\mathbb{R}^N)$ for $\varepsilon > 0$. -/
theorem hasFDerivAt_regInterfaceLength (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (fun v : ControlSpace N T ↦ regInterfaceLength hΩ hb hT ε v γ₀ t)
      (regInterfaceLengthFDeriv hΩ hb hT hε u hγ ht) u := by
  obtain ⟨L, _, hL_lip⟩ := exists_state_control_lipschitz hΩ hb hT hγ (‖u‖ + 1)
  obtain ⟨C_rem, hC_nn, hC_le⟩ := exists_state_linearization_remainder hΩ hb hT u hγ
  have hC_tot : 0 ≤ (1 / ε) * L ^ 2 + C_rem :=
    add_nonneg (mul_nonneg (one_div_nonneg.mpr hε.le) (sq_nonneg L)) hC_nn
  refine hasFDerivAt_of_quad_bound hC_tot fun δu hδu1 ↦ ?_
  have hu_add : ‖u + δu‖ ≤ ‖u‖ + 1 := (norm_add_le u δu).trans (by linarith)
  have hcont_len : ∀ w : ControlSpace N T,
      ContinuousOn (fun s ↦ regNorm ε (stateTan hΩ hb hT w γ₀ t s)) (Icc 0 1) := fun w ↦
    (lipschitzWith_one_regNorm hε).continuous.comp_continuousOn
      ((continuousOn_stateTan hΩ hb hT w hγ).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ ⟨ht, hs⟩)
  have hi₁ := (hcont_len (u + δu)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi₀ := (hcont_len u).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hif := (continuousOn_inner_regNormGrad_linStateTan hΩ hb hT hε u δu hγ
    ht).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [regInterfaceLength_def, regInterfaceLength_def, regInterfaceLengthFDeriv_apply,
    ← intervalIntegral.integral_sub hi₁ hi₀, ← intervalIntegral.integral_sub (hi₁.sub hi₀) hif]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun _ ↦ ((1 / ε) * L ^ 2 + C_rem) * ‖δu‖ ^ 2) zero_le_one ?_
    intervalIntegrable_const).trans_eq (by simp)
  refine Eventually.of_forall fun s hs ↦ ?_
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  let a₁ := stateTan hΩ hb hT (u + δu) γ₀ t s
  let a₀ := stateTan hΩ hb hT u γ₀ t s
  let da := linStateTan hΩ hb hT u δu γ₀ t s
  have hsplit : regNorm ε a₁ - regNorm ε a₀ - ⟪regNormGrad ε a₀, da⟫_ℝ =
      (regNorm ε (a₀ + (a₁ - a₀)) - regNorm ε a₀ - ⟪regNormGrad ε a₀, a₁ - a₀⟫_ℝ) +
      ⟪regNormGrad ε a₀, a₁ - a₀ - da⟫_ℝ := by
    rw [add_sub_cancel a₀ a₁, inner_sub_right, inner_sub_right, inner_sub_right]; ring
  rw [Real.norm_eq_abs, hsplit]
  have hΔa : ‖a₁ - a₀‖ ≤ L * ‖δu‖ := by
    simpa only [a₁, a₀, add_sub_cancel_left] using
      (hL_lip (u + δu) u hu_add (by linarith) t ht s hsI).2
  have hp1 : |regNorm ε (a₀ + (a₁ - a₀)) - regNorm ε a₀ - ⟪regNormGrad ε a₀, a₁ - a₀⟫_ℝ| ≤
      (1 / ε) * L ^ 2 * ‖δu‖ ^ 2 :=
    ((abs_regNorm_taylor_remainder_le hε a₀ (a₁ - a₀)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔa 2)
        (one_div_nonneg.mpr hε.le))).trans (le_of_eq (by ring))
  have hp2 : |⟪regNormGrad ε a₀, a₁ - a₀ - da⟫_ℝ| ≤ C_rem * ‖δu‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_regNormGrad_le_one hε a₀)
      (hC_le δu hδu1 t ht s hsI).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans (le_of_eq (by ring)))

end StateDifferentiability

/-! ### Step 2: Integration by parts (`eq:IBP`) and Lagrangian identity (`eq:Lagrangian_id`) -/

section LagrangianIdentity

variable {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
  {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Pointwise integration by parts on $[0, T]$ for $\langle p, \partial_t \delta X \rangle$
(`eq:IBP`, first identity for fixed $s$). -/
theorem ibp_linStatePos_adjointP_pointwise (hΩ : TauCeti.IsC2BoundedDomain Ω)
    (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T) (ε : ℝ) (u δu : ControlSpace N T)
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (∫ t in (0 : ℝ)..T,
        ⟪adjointP hΩ hb hT ε u γ₀ t s, deriv (fun τ ↦ linStatePos hΩ hb hT u δu γ₀ τ s) t⟫_ℝ) =
      -∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointP hΩ hb hT ε u γ₀ τ s) t, linStatePos hΩ hb hT u δu γ₀ t s⟫_ℝ := by
  let hfX := isCaratheodoryLipschitzOn_linStatePos hΩ hb hT u δu γ₀ s
  let hfp := isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s
  have hX_eq : hfX.forwardSol 0 = fun τ ↦ linStatePos hΩ hb hT u δu γ₀ τ s :=
    funext fun τ ↦ (linStatePos_def hΩ hb hT u δu γ₀ τ s).symm
  have hp_eq : hfp.backwardSol 0 = fun τ ↦ adjointP hΩ hb hT ε u γ₀ τ s :=
    funext fun τ ↦ (adjointP_def hΩ hb hT ε u γ₀ τ s).symm
  have hdX := hfX.ae_hasDerivAt_forwardSol 0; rw [hX_eq] at hdX
  have hdp := hfp.ae_hasDerivAt_backwardSol 0; rw [hp_eq] at hdp
  have hibp := ibp_intervalIntegral_inner hT
    (absolutelyContinuousOnInterval_linStatePos hΩ hb hT u δu γ₀ s)
    (absolutelyContinuousOnInterval_adjointP hΩ hb hT ε u γ₀ s)
    (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s)
    (continuousOn_adjointP_time hΩ hb hT ε u γ₀ s)
    (hfX.integrableOn_comp (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s))
    (hfp.integrableOn_comp (continuousOn_adjointP_time hΩ hb hT ε u γ₀ s))
    hdX hdp
  rw [adjointP_terminal, linStatePos_zero, inner_zero_left, inner_zero_right, sub_zero,
    zero_sub] at hibp
  exact hibp

/-- Pointwise integration by parts on $[0, T]$ for $\langle q, \partial_t \delta a \rangle$
(`eq:IBP`, second identity for fixed $s$). -/
theorem ibp_linStateTan_adjointQ_pointwise (hΩ : TauCeti.IsC2BoundedDomain Ω)
    (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T) (ε : ℝ) (u δu : ControlSpace N T)
    (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (∫ t in (0 : ℝ)..T,
        ⟪adjointQ hΩ hb hT ε u γ₀ t s, deriv (fun τ ↦ linStateTan hΩ hb hT u δu γ₀ τ s) t⟫_ℝ) =
      ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ -
      ∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s) t, linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ := by
  let hfa := isCaratheodoryLipschitzOn_linStateTan hΩ hb hT u δu γ₀ s
  let hfq := isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s
  have ha_eq : hfa.forwardSol 0 = fun τ ↦ linStateTan hΩ hb hT u δu γ₀ τ s :=
    funext fun τ ↦ (linStateTan_def hΩ hb hT u δu γ₀ τ s).symm
  have hq_eq : hfq.backwardSol (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s)) =
      fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s :=
    funext fun τ ↦ (adjointQ_def hΩ hb hT ε u γ₀ τ s).symm
  have hda := hfa.ae_hasDerivAt_forwardSol 0; rw [ha_eq] at hda
  have hdq := hfq.ae_hasDerivAt_backwardSol (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s))
  rw [hq_eq] at hdq
  have hibp := ibp_intervalIntegral_inner hT
    (absolutelyContinuousOnInterval_linStateTan hΩ hb hT u δu γ₀ s)
    (absolutelyContinuousOnInterval_adjointQ hΩ hb hT ε u γ₀ s)
    (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s)
    (continuousOn_adjointQ_time hΩ hb hT ε u γ₀ s)
    (hfa.integrableOn_comp (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s))
    (hfq.integrableOn_comp (continuousOn_adjointQ_time hΩ hb hT ε u γ₀ s))
    hda hdq
  rw [linStateTan_zero, inner_zero_right, sub_zero] at hibp
  exact hibp

/-- Double-integral integration by parts on $[0, T] \times [0, 1]$ for
$\langle p, \partial_t \delta X \rangle$ (`eq:IBP`, first identity). -/
theorem ibp_linStatePos_adjointP (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (ε : ℝ) (u δu : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
        ⟪adjointP hΩ hb hT ε u γ₀ t s, deriv (fun τ ↦ linStatePos hΩ hb hT u δu γ₀ τ s) t⟫_ℝ) =
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointP hΩ hb hT ε u γ₀ τ s) t, linStatePos hΩ hb hT u δu γ₀ t s⟫_ℝ := by
  rw [intervalIntegral.integral_congr fun s _ ↦
    ibp_linStatePos_adjointP_pointwise hΩ hb hT ε u δu γ₀ s, intervalIntegral.integral_neg]

/-- Double-integral integration by parts on $[0, T] \times [0, 1]$ for
$\langle q, \partial_t \delta a \rangle$ (`eq:IBP`, second identity). -/
theorem ibp_linStateTan_adjointQ {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
        ⟪adjointQ hΩ hb hT ε u γ₀ t s, deriv (fun τ ↦ linStateTan hΩ hb hT u δu γ₀ τ s) t⟫_ℝ) =
      (∫ s in (0 : ℝ)..1,
        ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ) -
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s) t, linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ := by
  have hterm_cont : ContinuousOn
      (fun s ↦ ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ) (Icc 0 1) :=
    ((continuousOn_adjointQ hΩ hb hT hε u hγ).comp' (f := fun s ↦ (T, s))
      (continuousOn_const.prodMk (continuousOn_id' _)) fun _ hs ↦ ⟨⟨hT, le_rfl⟩, hs⟩).inner
      ((continuousOn_linStateTan hΩ hb hT u δu hγ).comp' (f := fun s ↦ (T, s))
        (continuousOn_const.prodMk (continuousOn_id' _)) fun _ hs ↦ ⟨⟨hT, le_rfl⟩, hs⟩)
  let Φ : Fin N → ℝ → ℝ → ℝ := fun k t s ↦
    -⟪adjointQ hΩ hb hT ε u γ₀ t s,
      (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
        (linStateTan hΩ hb hT u δu γ₀ t s)⟫_ℝ
  have hΦ_cont : ∀ k : Fin N, ContinuousOn (fun z : ℝ × ℝ ↦ Φ k z.1 z.2)
      (Icc 0 T ×ˢ Icc 0 1) := fun k ↦ by
    have hJk : ContinuousOn
        (fun z : ℝ × ℝ ↦ symplecticJ.comp
          (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ z.1 z.2)))
        (Icc 0 T ×ˢ Icc 0 1) :=
      (continuousOn_symplecticHessian_basis hΩ hb k).comp (continuousOn_statePos hΩ hb hT u hγ)
        fun _ hz ↦ statePos_mem_closure hΩ hb hT u hγ hz.1 hz.2
    have happ := isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hJk.prodMk (continuousOn_linStateTan hΩ hb hT u δu hγ))
    exact ((continuousOn_adjointQ hΩ hb hT hε u hγ).inner happ).neg
  have hrhs_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s) t, linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ) =
      ∑ k : Fin N, ∫ t in (0 : ℝ)..T, u t k * Φ k t s := by
    intro s hs
    have h1 : (∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s) t, linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ∑ k : Fin N, u t k * Φ k t s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_hasDerivAt_adjointQ hΩ hb hT ε u hγ hs)] with t hqt ht
      rw [uIoc_of_le hT] at ht
      rw [(hqt (Ioc_subset_Icc_self ht)).deriv, inner_neg_left,
        ContinuousLinearMap.adjoint_inner_left, velJacobian_def, sum_apply, inner_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, inner_smul_right, mul_neg]
    rw [h1]
    refine intervalIntegral_finset_sum Finset.univ fun k _ ↦ ?_
    have hck : ContinuousOn (fun t ↦ Φ k t s) (Icc 0 T) :=
      (hΦ_cont k).comp' (f := fun t ↦ (t, s))
        ((continuousOn_id' _).prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hs⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_control_coord_mul u k hck)
  have hrhs_cont : ContinuousOn
      (fun s ↦ ∫ t in (0 : ℝ)..T,
        ⟪deriv (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s) t, linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ)
      (Icc 0 1) :=
    (continuousOn_fun_sum Finset.univ fun k _ ↦
      continuousOn_intervalIntegral_control_mul hT u k (Φ := Φ k) (hΦ_cont k)).congr
      fun s hs ↦ hrhs_eq s hs
  rw [intervalIntegral.integral_congr fun s _ ↦
      ibp_linStateTan_adjointQ_pointwise hΩ hb hT ε u δu γ₀ s,
    intervalIntegral.integral_sub
      (hterm_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hrhs_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]

/-- Pointwise adjoint-state duality identity for each $s \in [0, 1]$: bulk terms cancel via
`ODE.inner_adjoint_sub_eq_integral` and `ContinuousLinearMap.adjoint_inner_left`. -/
theorem inner_adjointQ_linStateTan_terminal_eq {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ∑ k : Fin N, δu t k *
        (⟪adjointP hΩ hb hT ε u γ₀ t s,
            streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
         ⟪adjointQ hΩ hb hT ε u γ₀ t s,
            (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
              (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ) := by
  obtain ⟨hA_meas, hA_int⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  let v₁ := fun t ↦ extVelocityField hΩ hb δu t (statePos hΩ hb hT u γ₀ t s)
  let g₁ := fun t ↦ (velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
    (stateTan hΩ hb hT u γ₀ t s)).adjoint (adjointQ hΩ hb hT ε u γ₀ t s)
  have hv₁_int : IntegrableOn v₁ (Icc 0 T) :=
    ((isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT δu).choose_spec.2).integrableOn_comp
      (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  have hg₁_int : IntegrableOn g₁ (Icc 0 T) := by
    have h0 := (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).integrableOn_comp
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 2))))
    exact h0.neg.congr_fun (fun t _ ↦ by simp [g₁]) measurableSet_Icc
  have hdual₁ := ODE.inner_adjoint_sub_eq_integral hT hA_meas hA_int hv₁_int hg₁_int
    (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s)
    (continuousOn_adjointP_time hΩ hb hT ε u γ₀ s)
    (fun t ht ↦ by
      rw [linStatePos_zero, zero_add]
      exact linStatePos_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s ht)
    (fun t ht ↦ by
      rw [adjointP_terminal, zero_add]
      exact adjointP_eq_intervalIntegral_ext hΩ hb hT ε u γ₀ s ht)
  rw [adjointP_terminal, linStatePos_zero, inner_zero_left, inner_zero_right, sub_zero] at hdual₁
  let v₂ := fun t ↦ velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
      (stateTan hΩ hb hT u γ₀ t s) (linStatePos hΩ hb hT u δu γ₀ t s) +
    velJacobian (extBasis hΩ hb) (δu t) (statePos hΩ hb hT u γ₀ t s)
      (stateTan hΩ hb hT u γ₀ t s)
  have hv₂_int : IntegrableOn v₂ (Icc 0 T) :=
    integrableOn_linStateTan_forcing_ext hΩ hb hT u δu γ₀ s
  have hdual₂ := ODE.inner_adjoint_sub_eq_integral (g := fun _ ↦ 0) hT hA_meas hA_int
    hv₂_int integrableOn_zero
    (continuousOn_linStateTan_time hΩ hb hT u δu γ₀ s)
    (continuousOn_adjointQ_time hΩ hb hT ε u γ₀ s)
    (fun t ht ↦ by
      rw [linStateTan_zero, zero_add]
      exact linStateTan_eq_intervalIntegral_ext hΩ hb hT u δu γ₀ s ht)
    (fun t ht ↦ by
      rw [adjointQ_terminal, adjointQ_eq_add_intervalIntegral_ext hΩ hb hT ε u γ₀ s ht]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ (add_zero _).symm)
  rw [linStateTan_zero, inner_zero_right, sub_zero] at hdual₂
  have hi₁ : IntervalIntegrable
      (fun t ↦ ⟪adjointP hΩ hb hT ε u γ₀ t s, v₁ t⟫_ℝ -
        ⟪g₁ t, linStatePos hΩ hb hT u δu γ₀ t s⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((integrableOn_inner_continuousOn_left
        (continuousOn_adjointP_time hΩ hb hT ε u γ₀ s) hv₁_int).sub
        ((integrableOn_inner_continuousOn_left
          (continuousOn_linStatePos_time hΩ hb hT u δu γ₀ s) hg₁_int).congr_fun
          (fun _ _ ↦ real_inner_comm _ _) measurableSet_Icc))
  have hi₂ : IntervalIntegrable
      (fun t ↦ ⟪adjointQ hΩ hb hT ε u γ₀ t s, v₂ t⟫_ℝ -
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      ((integrableOn_inner_continuousOn_left
        (continuousOn_adjointQ_time hΩ hb hT ε u γ₀ s) hv₂_int).sub
        (integrableOn_zero.congr_fun (fun _ _ ↦ (inner_zero_left _).symm) measurableSet_Icc))
  have hsum : ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ =
      (∫ t in (0 : ℝ)..T, (⟪adjointP hΩ hb hT ε u γ₀ t s, v₁ t⟫_ℝ -
        ⟪g₁ t, linStatePos hΩ hb hT u δu γ₀ t s⟫_ℝ)) +
      ∫ t in (0 : ℝ)..T, (⟪adjointQ hΩ hb hT ε u γ₀ t s, v₂ t⟫_ℝ -
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), linStateTan hΩ hb hT u δu γ₀ t s⟫_ℝ) := by
    rw [← hdual₁, zero_add, hdual₂]
  rw [hsum, ← intervalIntegral.integral_add hi₁ hi₂]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have hcl := statePos_mem_closure hΩ hb hT u hγ ht hs
  dsimp only [v₁, g₁, v₂]
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, sub_zero, inner_add_right,
    extVelocityField_eq_on_closure hΩ hb δu t hcl,
    velJacobian_extBasis_eq_on_closure hΩ hb (δu t) hcl,
    velJacobian_def, sum_apply, inner_sum, inner_sum,
    show ∀ a b c : ℝ, (a - b) + (b + c) = a + c from fun _ _ _ ↦ by ring,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, inner_smul_right, inner_smul_right, ← mul_add]

private lemma continuousOn_adjointIntegrandMode {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) (k : Fin N) :
    ContinuousOn
      (fun z : ℝ × ℝ ↦
        ⟪adjointP hΩ hb hT ε u γ₀ z.1 z.2,
            streamVelocity (h k) (statePos hΩ hb hT u γ₀ z.1 z.2)⟫_ℝ +
        ⟪adjointQ hΩ hb hT ε u γ₀ z.1 z.2,
            (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ z.1 z.2)))
              (stateTan hΩ hb hT u γ₀ z.1 z.2)⟫_ℝ)
      (Icc 0 T ×ˢ Icc 0 1) := by
  have hvk := (continuousOn_streamVelocity_basis hΩ hb k).comp
    (continuousOn_statePos hΩ hb hT u hγ) fun _ hz ↦ statePos_mem_closure hΩ hb hT u hγ hz.1 hz.2
  have hJk := (continuousOn_symplecticHessian_basis hΩ hb k).comp
    (continuousOn_statePos hΩ hb hT u hγ) fun _ hz ↦ statePos_mem_closure hΩ hb hT u hγ hz.1 hz.2
  have hJka := isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (hJk.prodMk (continuousOn_stateTan hΩ hb hT u hγ))
  exact ((continuousOn_adjointP hΩ hb hT hε u hγ).inner hvk).add
    ((continuousOn_adjointQ hΩ hb hT hε u hγ).inner hJka)

/-- **Lagrangian duality identity** (`eq:Lagrangian_id`, Proposition `prop:adjoint` Step 2):
$\int_0^1 q(T, s) \cdot \delta a(T, s)\,ds = \int_0^T \int_0^1 \sum_{k=1}^N \delta u_k(t)
[p \cdot J\nabla h_k(X) + q \cdot J\nabla_x^2 h_k(X)\,a]\,ds\,dt$. -/
theorem lagrangian_identity {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u δu : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    (∫ s in (0 : ℝ)..1,
        ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1, ∑ k : Fin N, δu t k *
        (⟪adjointP hΩ hb hT ε u γ₀ t s,
            streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
         ⟪adjointQ hΩ hb hT ε u γ₀ t s,
            (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
              (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ) := by
  let Ψ : Fin N → ℝ → ℝ → ℝ := fun k t s ↦
    ⟪adjointP hΩ hb hT ε u γ₀ t s, streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
    ⟪adjointQ hΩ hb hT ε u γ₀ t s,
      (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
        (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) 1,
      ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ =
        ∫ t in (0 : ℝ)..T, ∑ k : Fin N, δu t k * Ψ k t s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    exact inner_adjointQ_linStateTan_terminal_eq hΩ hb hT ε u δu hγ hs
  rw [intervalIntegral.integral_congr hcongr]
  exact intervalIntegral_swap_control_sum hT δu (Φ := Ψ)
    (continuousOn_adjointIntegrandMode hΩ hb hT hε u hγ)

end LagrangianIdentity

/-! ### Step 3: Reduced cost Fréchet derivative (`eq:DJ`) and $L^2$ gradient (`eq:grad_uk`) -/

section ReducedCostGradient

/-- Velocity expansion on $\overline{\Omega}$ (`eq:DJ` and Section 3.2 line 623):
$J\nabla_x (\sum_{k=1}^N v_k h_k)(x) = \sum_{k=1}^N v_k J\nabla h_k(x)$ for
$x \in \overline{\Omega}$. -/
theorem streamVelocity_streamFun_eq_sum {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    streamVelocity (fun y ↦ ∑ k : Fin N, v k * h k y) x =
      ∑ k : Fin N, v k • streamVelocity (h k) x := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hfd : HasFDerivAt (fun y ↦ ∑ k : Fin N, v k * h k y)
      (InnerProductSpace.toDual ℝ _ (∑ k : Fin N, v k • gradient (h k) x)) x := by
    rw [map_sum]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    rw [map_smul]
    exact (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).differentiableAt
      (by simp)).hasGradientAt.hasFDerivAt.const_mul (v k)
  have hgrad : gradient (fun y ↦ ∑ k : Fin N, v k * h k y) x =
      ∑ k : Fin N, v k • gradient (h k) x := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient
  rw [streamVelocity_def, hgrad, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [streamVelocity_def, map_smul]

/-- Velocity-gradient expansion on $\overline{\Omega}$ (Section 3.2 line 627):
$\nabla_x (J\nabla_x \sum_{k=1}^N v_k h_k)(x) = \sum_{k=1}^N v_k J\nabla_x^2 h_k(x)$ for
$x \in \overline{\Omega}$. -/
theorem fderiv_streamVelocity_streamFun_eq_sum {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    fderiv ℝ (streamVelocity (fun y ↦ ∑ k : Fin N, v k * h k y)) x =
      ∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) x)) := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∑ k : Fin N, v k * h k y
  have hψ : ContDiffAt ℝ 2 ψ x :=
    ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul
      (((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp))
  have hgrad_diff : DifferentiableAt ℝ (gradient ψ) x :=
    (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.contDiffAt).comp x
      (hψ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (streamVelocity ψ) x = symplecticJ.comp (fderiv ℝ (gradient ψ) x) := by
    rw [show streamVelocity ψ = fun y ↦ symplecticJ (gradient ψ y) from
      funext fun y ↦ streamVelocity_def ψ y]
    exact (symplecticJ.hasFDerivAt.comp x hgrad_diff.hasFDerivAt).fderiv
  have hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) x := fun k ↦
    ((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hx))).of_le (by simp)
  rw [h1, ← velJacobian_eq_comp_fderiv_gradient hh, velJacobian_def]

/-- Single-mode control embedding $\varphi \mapsto \delta u$ with $\delta u_\ell(t) =
\delta_{k\ell}\,\varphi(t)$ for $\varphi \in L^2(0, T)$ (Proposition `prop:adjoint`, Step 3). -/
@[nolint defsWithUnderscore]
noncomputable def singleModeControl {N : ℕ} (T : ℝ) (k : Fin N) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)) →L[ℝ] ControlSpace N T :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single k (1 : ℝ))).compLpL 2 (volume.restrict (Icc (0 : ℝ) T))

/-- Almost-everywhere coordinate evaluation $\delta u_\ell(t) = \delta_{k\ell}\,\varphi(t)$ of
`singleModeControl`. -/
theorem ae_singleModeControl_apply {N : ℕ} (T : ℝ) (k : Fin N)
    (φ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ l : Fin N,
      singleModeControl T k φ t l = if l = k then φ t else 0 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k (1 : ℝ))
  filter_upwards [ContinuousLinearMap.coeFn_compLpL L φ
    (p := 2) (μ := volume.restrict (Icc (0 : ℝ) T))] with t ht l
  change ((L.compLpL 2 (volume.restrict (Icc (0 : ℝ) T))) φ) t l = _
  rw [ht]; dsimp only [L]
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk]

section WithStandingVars

variable {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
  {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Adjoint integral contribution to the $k$-th reduced gradient component at time $t$:
$\int_0^1 [p(t, s) \cdot J\nabla h_k(X(t, s)) +
q(t, s) \cdot J\nabla_x^2 h_k(X(t, s))\,a(t, s)]\,ds$. -/
@[nolint defsWithUnderscore]
noncomputable def adjointModeGrad (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (k : Fin N) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (⟪adjointP hΩ hb hT ε u γ₀ t s,
        streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
     ⟪adjointQ hΩ hb hT ε u γ₀ t s,
        (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
          (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ)

/-- Definitional unfolding of `adjointModeGrad`. -/
lemma adjointModeGrad_def (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (k : Fin N) (t : ℝ) :
    adjointModeGrad hΩ hb hT ε u γ₀ k t =
      ∫ s in (0 : ℝ)..1,
        (⟪adjointP hΩ hb hT ε u γ₀ t s,
            streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
         ⟪adjointQ hΩ hb hT ε u γ₀ t s,
            (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
              (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ) := by
  rw [adjointModeGrad]

/-- Continuity of $t \mapsto \mathrm{adjointModeGrad}_k(t)$ on $[0, T]$ for $\varepsilon > 0$. -/
theorem continuousOn_adjointModeGrad {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) (k : Fin N) :
    ContinuousOn (adjointModeGrad hΩ hb hT ε u γ₀ k) (Icc 0 T) :=
  continuousOn_intervalIntegral_space
    (Φ := fun t s ↦
      ⟪adjointP hΩ hb hT ε u γ₀ t s, streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
      ⟪adjointQ hΩ hb hT ε u γ₀ t s,
        (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
          (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ)
    (continuousOn_adjointIntegrandMode hΩ hb hT hε u hγ k)

/-- Vector-valued adjoint contribution $t \mapsto (\mathrm{adjointModeGrad}_k(t))_{k=1}^N \in
\mathbb{R}^N$. -/
@[nolint defsWithUnderscore]
noncomputable def adjointGradVec (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦ adjointModeGrad hΩ hb hT ε u γ₀ k t

@[simp]
lemma adjointGradVec_apply (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (hT : 0 ≤ T) (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (k : Fin N) :
    adjointGradVec hΩ hb hT ε u γ₀ t k = adjointModeGrad hΩ hb hT ε u γ₀ k t := by
  rw [adjointGradVec]

/-- $L^2(0, T; \mathbb{R}^N)$ membership of `adjointGradVec` for $\varepsilon > 0$. -/
theorem memLp_adjointGradVec {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    MemLp (adjointGradVec hΩ hb hT ε u γ₀) 2 (volume.restrict (Icc 0 T)) := by
  have hsum_eq : adjointGradVec hΩ hb hT ε u γ₀ =
      fun t ↦ ∑ k : Fin N, adjointModeGrad hΩ hb hT ε u γ₀ k t •
        EuclideanSpace.single k (1 : ℝ) :=
    funext fun t ↦ ext_inner_right ℝ fun w ↦ by
      rw [sum_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, adjointGradVec_apply, inner_smul_left,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hcont : ContinuousOn (adjointGradVec hΩ hb hT ε u γ₀) (Icc 0 T) := by
    rw [hsum_eq]
    exact continuousOn_fun_sum Finset.univ fun k _ ↦
      (continuousOn_adjointModeGrad hΩ hb hT hε u hγ k).smul continuousOn_const
  exact hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2

/-- **Riesz $L^2$ gradient of the reduced cost functional** (`eq:grad_uk`):
$\nabla j_{\lambda, \varepsilon}(u) = \lambda M u + (\mathrm{adjointModeGrad}_k)_{k=1}^N \in
L^2(0, T; \mathbb{R}^N)$. -/
@[nolint defsWithUnderscore]
noncomputable def reducedCostGrad {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀)
    (u : ControlSpace N T) : ControlSpace N T :=
  lam • gramOp Ω h T u +
    (memLp_adjointGradVec hΩ hb hT hε u hγ).toLp (adjointGradVec hΩ hb hT ε u γ₀)

/-- Definitional unfolding of `reducedCostGrad`. -/
lemma reducedCostGrad_def {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    reducedCostGrad hΩ hb hT lam hε hγ u =
      lam • gramOp Ω h T u +
        (memLp_adjointGradVec hΩ hb hT hε u hγ).toLp (adjointGradVec hΩ hb hT ε u γ₀) := by
  rw [reducedCostGrad]

/-- Basis-sum integral representation of $\langle \nabla j_{\lambda, \varepsilon}(u), \delta u
\rangle_{L^2}$. -/
theorem inner_reducedCostGrad_eq_sum {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) (u δu : ControlSpace N T) :
    ⟪reducedCostGrad hΩ hb hT lam hε hγ u, δu⟫_ℝ =
      lam * (∫ t in (0 : ℝ)..T,
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t), δu t⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1, ∑ k : Fin N, δu t k *
        (⟪adjointP hΩ hb hT ε u γ₀ t s,
            streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
         ⟪adjointQ hΩ hb hT ε u γ₀ t s,
            (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
              (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ) := by
  rw [reducedCostGrad_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_gramOp_left_eq_integral Ω h hT u δu]
  congr 1
  let hm := memLp_adjointGradVec hΩ hb hT hε u hγ
  rw [L2.inner_def (f := hm.toLp (adjointGradVec hΩ hb hT ε u γ₀)) (g := δu)]
  have h2 : (∫ t in Icc 0 T, ⟪(hm.toLp (adjointGradVec hΩ hb hT ε u γ₀)) t, δu t⟫_ℝ) =
      ∫ t in Icc 0 T, ⟪adjointGradVec hΩ hb hT ε u γ₀ t, δu t⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with t ht; rw [ht]
  rw [h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, adjointGradVec_apply]
  have hterm_iv : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun s ↦ δu t k *
        (⟪adjointP hΩ hb hT ε u γ₀ t s,
            streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
         ⟪adjointQ hΩ hb hT ε u γ₀ t s,
            (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
              (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ)) volume 0 1 := fun k _ ↦
    (continuousOn_const.mul ((continuousOn_adjointIntegrandMode hΩ hb hT hε u hγ k).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  rw [intervalIntegral_finset_sum Finset.univ hterm_iv]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [adjointModeGrad_def, intervalIntegral.integral_const_mul]

/-- **Stream-function perturbation representation** (`eq:DJ`): with $\eta := \sum_{k=1}^N
\delta u_k h_k = \mathrm{streamFun}\,h\,\delta u$, the inner product
$\langle \nabla j_{\lambda, \varepsilon}(u), \delta u \rangle_{L^2}$ equals (`eq:DJ`). -/
theorem inner_reducedCostGrad_eq {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) (u δu : ControlSpace N T) :
    ⟪reducedCostGrad hΩ hb hT lam hε hγ u, δu⟫_ℝ =
      lam * (∫ t in (0 : ℝ)..T,
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t), δu t⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1,
        (⟪adjointP hΩ hb hT ε u γ₀ t s,
            streamVelocity (streamFun h δu t) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
         ⟪adjointQ hΩ hb hT ε u γ₀ t s,
            (symplecticJ.comp (fderiv ℝ (gradient (streamFun h δu t))
              (statePos hΩ hb hT u γ₀ t s))) (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ) := by
  rw [inner_reducedCostGrad_eq_sum hΩ hb hT lam hε hγ u δu]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hcl := statePos_mem_closure hΩ hb hT u hγ ht hs
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) (statePos hΩ hb hT u γ₀ t s) := fun k ↦
    ((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds (hb'.2.1 hcl))).of_le (by simp)
  rw [show streamFun h δu t = fun y ↦ ∑ k : Fin N, δu t k * h k y from
      funext fun y ↦ streamFun_def h δu t y,
    streamVelocity_streamFun_eq_sum hb (δu t) hcl,
    ← velJacobian_eq_comp_fderiv_gradient hh, velJacobian_def, sum_apply,
    inner_sum, inner_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, inner_smul_right, inner_smul_right, mul_add]

/-- **Fréchet differentiability of the reduced cost functional** $j_{\lambda, \varepsilon}$ on
`ControlSpace N T` (`eq:DJ`, Proposition `prop:adjoint`). -/
theorem hasFDerivAt_costFunctional {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    HasFDerivAt (costFunctional hΩ hb hT lam ε γ₀)
      (innerSL ℝ (reducedCostGrad hΩ hb hT lam hε hγ u)) u := by
  rw [show costFunctional hΩ hb hT lam ε γ₀ =
      fun v ↦ -regInterfaceLength hΩ hb hT ε v γ₀ T + controlPenalty Ω h lam T v from
    funext fun v ↦ costFunctional_def hΩ hb hT lam ε γ₀ v]
  have hT_mem : T ∈ Icc 0 T := mem_Icc.mpr ⟨hT, le_rfl⟩
  refine ((hasFDerivAt_regInterfaceLength hΩ hb hT hε u hγ hT_mem).neg.add
    (hasFDerivAt_controlPenalty hΩ hb hT lam u)).congr_fderiv ?_
  ext δu
  rw [add_apply, neg_apply, regInterfaceLengthFDeriv_apply,
    smul_apply, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
    inner_reducedCostGrad_eq_sum hΩ hb hT lam hε hγ u δu]
  have hlen : -(∫ s in (0 : ℝ)..1,
      ⟪regNormGrad ε (stateTan hΩ hb hT u γ₀ T s), linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ) =
      ∫ s in (0 : ℝ)..1,
        ⟪adjointQ hΩ hb hT ε u γ₀ T s, linStateTan hΩ hb hT u δu γ₀ T s⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [adjointQ_terminal, inner_neg_left]
  rw [hlen, lagrangian_identity hΩ hb hT hε u δu hγ,
    inner_gramOp_left_eq_integral Ω h hT u δu, add_comm]

/-- Hilbert-space gradient formulation `HasGradientAt` of Proposition `prop:adjoint`. -/
theorem hasGradientAt_costFunctional {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    HasGradientAt (costFunctional hΩ hb hT lam ε γ₀)
      (reducedCostGrad hΩ hb hT lam hε hγ u) u :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_costFunctional hΩ hb hT lam hε hγ u)

/-- **Componentwise reduced gradient formula** (`eq:grad_uk`) almost everywhere on $[0, T]$ for
every mode $k \in \{1, \dots, N\}$. -/
theorem ae_reducedCostGrad_apply {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) (u : ControlSpace N T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin N,
      reducedCostGrad hΩ hb hT lam hε hγ u t k =
        lam * (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t)) k +
        ∫ s in (0 : ℝ)..1,
          (⟪adjointP hΩ hb hT ε u γ₀ t s,
              streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
           ⟪adjointQ hΩ hb hT ε u γ₀ t s,
              (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
                (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ) := by
  let hm := memLp_adjointGradVec hΩ hb hT hε u hγ
  have hgram : (gramOp Ω h T u : ℝ → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t) := by
    rw [gramOp_def]
    exact ContinuousLinearMap.coeFn_compLpL (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h)) u
  filter_upwards [Lp.coeFn_add (lam • gramOp Ω h T u) (hm.toLp (adjointGradVec hΩ hb hT ε u γ₀)),
    Lp.coeFn_smul lam (gramOp Ω h T u), hgram, hm.coeFn_toLp]
    with t ht_add ht_smul ht_gram ht_adj k
  rw [reducedCostGrad_def, ht_add, Pi.add_apply, PiLp.add_apply, ht_smul, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, ht_gram, ht_adj, adjointGradVec_apply, adjointModeGrad_def]

/-- Specializing $Dj_{\lambda, \varepsilon}(u)[\delta u]$ to a single-mode perturbation
$\delta u_\ell(t) = \delta_{k\ell}\,\varphi(t)$ recovers the $k$-th component (`eq:grad_uk`)
tested against $\varphi \in L^2(0, T)$ (Proposition `prop:adjoint`, line 612). -/
theorem fderiv_costFunctional_singleMode {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀)
    (u : ControlSpace N T) (k : Fin N) (φ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    fderiv ℝ (costFunctional hΩ hb hT lam ε γ₀) u (singleModeControl T k φ) =
      ∫ t in (0 : ℝ)..T, φ t *
        (lam * (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t)) k +
        ∫ s in (0 : ℝ)..1,
          (⟪adjointP hΩ hb hT ε u γ₀ t s,
              streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
           ⟪adjointQ hΩ hb hT ε u γ₀ t s,
              (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
                (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ)) := by
  rw [(hasFDerivAt_costFunctional hΩ hb hT lam hε hγ u).fderiv, innerSL_apply_apply,
    L2.inner_def, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k (1 : ℝ))
  filter_upwards [ae_reducedCostGrad_apply hΩ hb hT lam hε hγ u,
    ContinuousLinearMap.coeFn_compLpL L φ (p := 2) (μ := volume.restrict (Icc 0 T))]
    with t hgrad hφ
  change ⟪reducedCostGrad hΩ hb hT lam hε hγ u t,
    ((L.compLpL 2 (volume.restrict (Icc 0 T))) φ) t⟫_ℝ = _
  rw [hφ]; dsimp only [L]
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, hgrad k]

/-- **Diagonal Gram matrix specialization** (Remark `rem:disc_cont_consistency`): when
$M = \mathrm{diag}(\gamma_1, \dots, \gamma_N)$, the penalty contribution in (`eq:grad_uk`) reduces
to $\lambda\,\gamma_k\,u_k(t)$ almost everywhere on $[0, T]$. -/
theorem ae_reducedCostGrad_apply_of_diagonal_gram {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {γ : Fin N → ℝ} (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀)
    (hdiag : gramMatrix Ω h = Matrix.diagonal γ) (u : ControlSpace N T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin N,
      reducedCostGrad hΩ hb hT lam hε hγ u t k =
        lam * γ k * u t k + adjointModeGrad hΩ hb hT ε u γ₀ k t := by
  filter_upwards [ae_reducedCostGrad_apply hΩ hb hT lam hε hγ u] with t ht k
  rw [ht k, hdiag, ← adjointModeGrad_def]
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal γ) (u t)) k = γ k * u t k := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rw [hmul, mul_assoc]

/-- **Reduced gradient via the adjoint system** (Proposition `prop:adjoint`): under the standing
domain, stream-basis, and $W^{2,\infty}$-interface assumptions with $\varepsilon > 0$, the reduced
cost functional $j_{\lambda, \varepsilon}$ is Fréchet differentiable on $L^2(0, T; \mathbb{R}^N)$,
its directional derivative along $\delta u$ with $\eta = \sum_{k=1}^N \delta u_k h_k$ satisfies
(`eq:DJ`), and its $L^2$ gradient `reducedCostGrad` satisfies the componentwise formula
(`eq:grad_uk`) almost everywhere on $[0, T]$. -/
theorem reduced_gradient_via_adjoint {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hγ : IsW2InfCurve Ω γ₀) :
    Differentiable ℝ (costFunctional hΩ hb hT lam ε γ₀) ∧
    (∀ u δu : ControlSpace N T,
      HasFDerivAt (costFunctional hΩ hb hT lam ε γ₀)
        (innerSL ℝ (reducedCostGrad hΩ hb hT lam hε hγ u)) u ∧
      fderiv ℝ (costFunctional hΩ hb hT lam ε γ₀) u δu =
        lam * (∫ t in (0 : ℝ)..T,
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t), δu t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..1,
          (⟪adjointP hΩ hb hT ε u γ₀ t s,
              streamVelocity (streamFun h δu t) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
           ⟪adjointQ hΩ hb hT ε u γ₀ t s,
              (symplecticJ.comp (fderiv ℝ (gradient (streamFun h δu t))
                (statePos hΩ hb hT u γ₀ t s))) (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ)) ∧
    (∀ u : ControlSpace N T, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin N,
      reducedCostGrad hΩ hb hT lam hε hγ u t k =
        lam * (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramMatrix Ω h) (u t)) k +
        ∫ s in (0 : ℝ)..1,
          (⟪adjointP hΩ hb hT ε u γ₀ t s,
              streamVelocity (h k) (statePos hΩ hb hT u γ₀ t s)⟫_ℝ +
           ⟪adjointQ hΩ hb hT ε u γ₀ t s,
              (symplecticJ.comp (fderiv ℝ (gradient (h k)) (statePos hΩ hb hT u γ₀ t s)))
                (stateTan hΩ hb hT u γ₀ t s)⟫_ℝ)) := by
  refine ⟨fun u ↦ (hasFDerivAt_costFunctional hΩ hb hT lam hε hγ u).differentiableAt,
    fun u δu ↦ ⟨hasFDerivAt_costFunctional hΩ hb hT lam hε hγ u, ?_⟩,
    fun u ↦ ae_reducedCostGrad_apply hΩ hb hT lam hε hγ u⟩
  rw [(hasFDerivAt_costFunctional hΩ hb hT lam hε hγ u).fderiv, innerSL_apply_apply,
    inner_reducedCostGrad_eq hΩ hb hT lam hε hγ u δu]

end WithStandingVars

end ReducedCostGradient

end Papers.arxiv_2605_04688
