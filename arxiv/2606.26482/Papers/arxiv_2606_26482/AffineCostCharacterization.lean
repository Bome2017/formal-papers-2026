module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.Defs
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.CTransform.CyclicalMonotonicity

/-!
# Characterization of Costs for Positive-Definite Affine Optimal Maps (Necessity and Regularity)

This module formalizes the necessity and regularity parts of Theorem 5.4 (`\label{thm:cost
function}`), Remark 5.5 (regularity improvement for $n \ge 2$), Remark 5.6 (dense translations),
and the Step 1 proof erratum counterexample of Luo and Zhang (*Minkowski-Type Wasserstein Metrics
and Barycenters for Location-Scale Mixtures with Application to Domain Adaptation*,
`arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Step 1 proof erratum counterexample**:
  `Papers.«arxiv-2606.26482».erratum_thm54_continuous_c2_compl_finite_not_locLipschitz`.
- **Cyclical monotonicity and local second-order conditions**:
  `Papers.«arxiv-2606.26482».measure_pos_of_ae_rnDeriv_pos`,
  `Papers.«arxiv-2606.26482».isCyclicallyMonotone_graph_on_open_of_isBddBelowOptimalTransportMap`,
  `Papers.«arxiv-2606.26482».hessian_comm_and_posSemidef_of_full_translations`,
  `Papers.«arxiv-2606.26482».hessian_comm_and_posSemidef_of_dense_translations`.
- **Theorem 5.4(i), Remark 5.5, and Remark 5.6**:
  `Papers.«arxiv-2606.26482».affine_optimal_cost_separable_convex`,
  `Papers.«arxiv-2606.26482».affine_optimal_cost_separable_convex_of_dense_translations`,
  `Papers.«arxiv-2606.26482».affine_optimal_cost_contDiff_two_of_two_le_card`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5, lines
  898–966 and 1003–1009: Theorem 5.3(i) (`\label{thm:cost function}`), Remark 5, and Remark 6.
  See `README.md#formalization-notes` for the Step 1 proof note.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Step 1 Proof Erratum Counterexample -/

section Step1Erratum

/-- **Step 1 proof erratum counterexample**: on `EuclideanSpace ℝ (Fin 1)`, the function
`z ↦ √‖z‖` is continuous everywhere and `C²` outside the finite set `{0}`, yet fails to be locally
Lipschitz at `0` (disproving the claim in Theorem 5.4 Step 1 that `C(ℝⁿ) ∩ C²(ℝⁿ \ S)` for finite
`S` implies local Lipschitzness). -/
theorem erratum_thm54_continuous_c2_compl_finite_not_locLipschitz :
    ∃ (cTilde : EuclideanSpace ℝ (Fin 1) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 1))),
      Continuous cTilde ∧ S.Finite ∧ ContDiffOn ℝ 2 cTilde Sᶜ ∧
        ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 1))), U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)) ∧
          ∃ K : ℝ≥0, LipschitzOnWith K cTilde U := by
  refine ⟨fun z ↦ Real.sqrt ‖z‖, {0}, by fun_prop, Set.finite_singleton 0, ?_, ?_⟩
  · have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := fun z ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [show (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt ‖w‖) =
        (fun w ↦ ((w.ofLp 0) ^ 2) ^ ((1 : ℝ) / 4)) from funext fun w ↦ by
      rw [← hnorm_sq w, Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖w‖ 2,
        ← Real.rpow_mul (norm_nonneg w)]; norm_num]
    intro z hz
    have hz0 : z.ofLp 0 ≠ 0 := fun h0 ↦
      hz (by rw [Set.mem_singleton_iff]; ext i; fin_cases i; exact h0)
    have h1 := Real.contDiffAt_rpow_const (p := (1 : ℝ) / 4) (n := 2) (Or.inl (pow_ne_zero 2 hz0))
    have hcoord : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 1) ↦ (w.ofLp 0) ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 2
    exact (h1.comp z hcoord.contDiffAt).contDiffWithinAt
  · rintro ⟨U, hU, K, hLip⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    let t : ℝ := min (r / 2) ((K + 1 : ℝ) ^ 2)⁻¹
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
    have hznorm : ‖z‖ = t := by simp [z, PiLp.norm_single, abs_of_pos ht_pos]
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hzU : z ∈ U := hball (by simp [Metric.mem_ball, dist_zero_right, hznorm, ht_lt_r])
    have hdist := hLip.dist_le_mul z hzU 0 (hball (Metric.mem_ball_self hr_pos))
    simp only [norm_zero, Real.sqrt_zero, dist_zero_right, hznorm] at hdist
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg t)] at hdist
    have hK_lt : (K : ℝ) < (Real.sqrt t)⁻¹ := by
      have hsq : Real.sqrt t ≤ (K + 1 : ℝ)⁻¹ :=
        calc Real.sqrt t ≤ Real.sqrt (((K + 1 : ℝ) ^ 2)⁻¹) := Real.sqrt_le_sqrt (min_le_right _ _)
          _ = (Real.sqrt ((K + 1 : ℝ) ^ 2))⁻¹ := Real.sqrt_inv _
          _ = (K + 1 : ℝ)⁻¹ := by rw [Real.sqrt_sq (by positivity)]
      linarith [(le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr ht_pos)).mpr hsq]
    have h2 : (K : ℝ) * t < Real.sqrt t :=
      calc (K : ℝ) * t < (Real.sqrt t)⁻¹ * t := mul_lt_mul_of_pos_right hK_lt ht_pos
        _ = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht_pos.le]
        _ = Real.sqrt t := by field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
    linarith

end Step1Erratum

/-! ### 2. Positive Open-Set Mass and Cyclical Monotonicity on Open Sets -/

section CyclicalMonotonicity

/-- If `μ ≪ volume` and the Radon–Nikodym density `μ.rnDeriv volume` is strictly positive
`volume`-a.e. on an open set `U`, then every nonempty open subset `V ⊆ U` has strictly positive
`μ`-measure. -/
theorem measure_pos_of_ae_rnDeriv_pos {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ ι)} (hμ_ac : μ ≪ volume)
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 < μ.rnDeriv volume x) :
    ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V := by
  intro V hV_open hV_ne hVU
  rw [← Measure.withDensity_rnDeriv_eq μ volume hμ_ac, withDensity_apply _ hV_open.measurableSet]
  refine pos_iff_ne_zero.mpr fun h0 ↦ (hV_open.measure_pos volume hV_ne).ne' ?_
  have hbot : ∀ᵐ x ∂volume.restrict V, False := by
    filter_upwards [ae_mono (Measure.restrict_mono hVU le_rfl) hpos,
      (lintegral_eq_zero_iff (μ.measurable_rnDeriv volume)).mp h0] with x hx1 hx2
    exact hx1.ne' hx2
  simpa [Measure.restrict_apply_univ] using (show (volume.restrict V) Set.univ = 0 by
    simpa [ae_iff] using hbot)

/-- Elementary finite mass-swapping proof that any continuous bounded-below optimal transport map
`T` for a continuous real-valued cost `c` (with finite optimal transport cost) is cyclically
monotone on any open set `U` whose nonempty open subsets all have positive `μ`-measure. -/
theorem isCyclicallyMonotone_graph_on_open_of_isBddBelowOptimalTransportMap
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {U : Set E} (hU_open : IsOpen U)
    (hμ_pos : ∀ V : Set E, IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    {c : E × F → ℝ} (hc : Continuous c)
    {T : E → F} (hT_cont : Continuous T)
    (h : IntegrableSplitLowerBound (fun p ↦ (c p : EReal)) μ (μ.map T))
    (hfin : transportCostBddBelow (fun p ↦ (c p : EReal)) μ (μ.map T) h < ⊤)
    (hopt : IsBddBelowOptimalTransportMap c μ (μ.map T) T) :
    IsCyclicallyMonotone c ((fun x ↦ (x, T x)) '' U) := by
  rw [isCyclicallyMonotone_iff]
  intro m x y hmem σ
  have hy_eq : ∀ i, y i = T (x i) ∧ x i ∈ U := by
    intro i
    rcases hmem i with ⟨xi, hxiU, hpair⟩
    have h1 : xi = x i := congrArg Prod.fst hpair
    have h2 : T xi = y i := congrArg Prod.snd hpair
    exact ⟨h1 ▸ h2.symm, h1 ▸ hxiU⟩
  by_cases hm : m = 0
  · subst hm; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_contra hlt
  push Not at hlt
  set Δ : ℝ := ∑ i, c (x i, y i) - ∑ i, c (x i, y (σ i)) with hΔ_def
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  set ε : ℝ := Δ / (4 * (m : ℝ)) with hε_def
  have hε_pos : 0 < ε := by positivity
  -- Choose a uniform radius `r > 0` such that each `ball (x i) r ⊆ U` and `c` varies by `< ε`.
  have hrad : ∀ i : Fin m, ∃ r : ℝ, 0 < r ∧ Metric.ball (x i) r ⊆ U ∧
      (∀ z ∈ Metric.ball (x i) r, |c (z, T z) - c (x i, y i)| < ε) ∧
      (∀ z ∈ Metric.ball (x i) r, ∀ w ∈ Metric.ball (x (σ i)) r,
        |c (z, T w) - c (x i, y (σ i))| < ε) := fun i ↦ by
    have h1 : U ∈ 𝓝 (x i) := hU_open.mem_nhds (hy_eq i).2
    have h2 : {z | |c (z, T z) - c (x i, y i)| < ε} ∈ 𝓝 (x i) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [(hy_eq i).1, hε_pos])
    have h3 : {p : E × E | |c (p.1, T p.2) - c (x i, y (σ i))| < ε} ∈ 𝓝 (x i, x (σ i)) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [(hy_eq (σ i)).1, hε_pos])
    rw [nhds_prod_eq, Filter.mem_prod_iff] at h3
    rcases h3 with ⟨A, hA, B, hB, hAB⟩
    obtain ⟨r₁, hr₁, hball₁⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem h1 (Filter.inter_mem h2 hA))
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hB
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1,
      fun z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).2.1,
      fun z hz w hw ↦ hAB (Set.mk_mem_prod
        (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).2.2
        (hball₂ (Metric.ball_subset_ball (min_le_right _ _) hw)))⟩
  choose rad hrad_pos hrad_U hrad_diag hrad_swap using hrad
  have hne_fin : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rad
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).2 fun i _ ↦ hrad_pos i
  have hr_le : ∀ i, r ≤ rad i := fun i ↦ Finset.inf'_le rad (Finset.mem_univ i)
  let B : Fin m → Set E := fun i ↦ Metric.ball (x i) r
  have hB_meas : ∀ i, MeasurableSet (B i) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_pos : ∀ i, 0 < μ (B i) := fun i ↦ hμ_pos (B i) Metric.isOpen_ball
    ⟨x i, Metric.mem_ball_self hr_pos⟩ ((Metric.ball_subset_ball (hr_le i)).trans (hrad_U i))
  have hB_ne_top : ∀ i, μ (B i) ≠ ⊤ := fun i ↦ measure_ne_top μ (B i)
  let μi : Fin m → Measure E := fun i ↦ (μ (B i))⁻¹ • μ.restrict (B i)
  have hμi_prob : ∀ i, IsProbabilityMeasure (μi i) := fun i ↦ ⟨by
    simp only [μi, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hB_pos i).ne' (hB_ne_top i)⟩
  let mMin : ℝ≥0∞ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ (B i))
  have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff _).2 fun i _ ↦ hB_pos i
  have hmMin_ne_top : mMin ≠ ⊤ :=
    ne_top_of_le_ne_top (hB_ne_top ⟨0, hm_pos⟩) (Finset.inf'_le _ (Finset.mem_univ _))
  let α : ℝ≥0∞ := mMin / (m : ℝ≥0∞)
  have hα_pos : 0 < α := ENNReal.div_pos hmMin_pos.ne' (ENNReal.natCast_ne_top m)
  have hα_ne_top : α ≠ ⊤ := ENNReal.div_ne_top hmMin_ne_top (Nat.cast_ne_zero.mpr hm)
  have hα_le : ∀ i, α / μ (B i) ≤ (m : ℝ≥0∞)⁻¹ := fun i ↦ by
    have hle : mMin ≤ μ (B i) := Finset.inf'_le _ (Finset.mem_univ i)
    dsimp only [α]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_comm (m : ℝ≥0∞)⁻¹, ← mul_assoc]
    calc (μ (B i))⁻¹ * mMin * (m : ℝ≥0∞)⁻¹
        ≤ (μ (B i))⁻¹ * μ (B i) * (m : ℝ≥0∞)⁻¹ := by gcongr
      _ = (m : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_mul_cancel (hB_pos i).ne' (hB_ne_top i), one_mul]
  let w : Fin m → E → ℝ≥0∞ := fun i ↦ (B i).indicator (fun _ ↦ α / μ (B i))
  have hw_meas : ∀ i, Measurable (w i) := fun i ↦ measurable_const.indicator (hB_meas i)
  have hw_sum_le : ∀ z, ∑ i, w i z ≤ 1 := fun z ↦
    calc ∑ i : Fin m, w i z
        ≤ ∑ _i : Fin m, (m : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          by_cases hz : z ∈ B i <;> simp [w, hz, hα_le i]
      _ = (m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ := by simp
      _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)
  let w_rem : E → ℝ≥0∞ := fun z ↦ 1 - ∑ i, w i z
  have hw_rem_meas : Measurable w_rem :=
    measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hw_meas i)
  let μ_rem : Measure E := μ.withDensity w_rem
  have hwith_i : ∀ i, μ.withDensity (w i) = α • μi i := fun i ↦ by
    rw [withDensity_indicator (hB_meas i), withDensity_const]
    simp only [μi, smul_smul, ENNReal.div_eq_inv_mul, mul_comm α]
  have hwith_sum : ∀ s : Finset (Fin m),
      ∑ i ∈ s, μ.withDensity (w i) = μ.withDensity (fun z ↦ ∑ i ∈ s, w i z) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, ih, ← withDensity_add_left (hw_meas a)]
      congr 1; funext z; simp [Finset.sum_insert ha]
  have hμ_decomp : μ = μ_rem + ∑ i, α • μi i := by
    have h1 : μ_rem + ∑ i, α • μi i = μ.withDensity (fun z ↦ w_rem z + ∑ i, w i z) := by
      simp_rw [← hwith_i]; rw [hwith_sum, ← withDensity_add_left hw_rem_meas]; rfl
    rw [h1, show (fun z ↦ w_rem z + ∑ i, w i z) = (1 : E → ℝ≥0∞) from
      funext fun z ↦ tsub_add_cancel_of_le (hw_sum_le z), withDensity_one]
  have hT_meas : Measurable T := hT_cont.measurable
  have hpair_meas : Measurable (fun z : E ↦ (z, T z)) := measurable_id.prodMk hT_meas
  let π₀ : Measure (E × F) := graphPlan T μ
  let π₁ : Measure (E × F) :=
    graphPlan T μ_rem + ∑ i, α • ((μi i).prod ((μi (σ i)).map T))
  have hπ₀_decomp : π₀ = graphPlan T μ_rem + ∑ i, α • graphPlan T (μi i) := by
    simp only [π₀, graphPlan_def]; conv_lhs => rw [hμ_decomp]
    rw [Measure.map_add _ _ hpair_meas, Measure.map_finset_sum hpair_meas.aemeasurable]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Measure.map_smul _ hpair_meas.aemeasurable
  have hμi_map_prob : ∀ i, IsProbabilityMeasure ((μi i).map T) := fun i ↦ by
    have _ := hμi_prob i
    exact ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hgraph_prob : ∀ i, IsProbabilityMeasure (graphPlan T (μi i)) := fun i ↦ by
    have _ := hμi_prob i; rw [graphPlan_def]
    exact ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hπ₁_coup : IsCoupling π₁ μ (μ.map T) := by
    refine ⟨?_, ?_⟩
    · change π₁.map Prod.fst = μ
      rw [Measure.map_add _ _ measurable_fst, Measure.map_finset_sum measurable_fst.aemeasurable,
        show (graphPlan T μ_rem).map Prod.fst = μ_rem by
          rw [graphPlan_def, Measure.map_map measurable_fst hpair_meas]; exact Measure.map_id,
        hμ_decomp]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have _ := hμi_prob i; have _ := hμi_map_prob (σ i)
      rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ,
        one_smul]
    · change π₁.map Prod.snd = μ.map T
      rw [Measure.map_add _ _ measurable_snd, Measure.map_finset_sum measurable_snd.aemeasurable,
        show (graphPlan T μ_rem).map Prod.snd = μ_rem.map T by
          rw [graphPlan_def, Measure.map_map measurable_snd hpair_meas]; rfl]
      rw [show μ.map T = μ_rem.map T + ∑ i, α • (μi i).map T by
        conv_lhs => rw [hμ_decomp]
        rw [Measure.map_add _ _ hT_meas, Measure.map_finset_sum hT_meas.aemeasurable]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Measure.map_smul _ hT_meas.aemeasurable]
      congr 1
      have hterm : ∀ i, (α • (μi i).prod ((μi (σ i)).map T)).map Prod.snd =
          α • (μi (σ i)).map T := fun i ↦ by
        have _ := hμi_prob i; have _ := hμi_map_prob (σ i)
        rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ,
          one_smul]
      simp_rw [hterm]; exact Equiv.sum_comp σ (fun i ↦ α • (μi i).map T)
  have hcost_le : planCostBddBelow π₀ (isCoupling_graphPlan hopt.hasLaw) h ≤
      planCostBddBelow π₁ hπ₁_coup h := by
    rw [hopt.planCostBddBelow_eq h]; exact transportCostBddBelow_le hπ₁_coup h
  have hfin_π₀ : ∫⁻ p, h.residual p ∂π₀ ≠ ⊤ := fun htop ↦ by
    have h1 := hopt.planCostBddBelow_eq h
    rw [planCostBddBelow_def, htop, EReal.coe_ennreal_top, EReal.top_add_coe, EReal.top_add_coe]
      at h1
    exact hfin.ne h1.symm
  have hres_le : ∫⁻ p, h.residual p ∂π₀ ≤ ∫⁻ p, h.residual p ∂π₁ := by
    rw [planCostBddBelow_def, planCostBddBelow_def, add_assoc, add_assoc, ← EReal.coe_add]
      at hcost_le
    by_cases h1 : ∫⁻ p, h.residual p ∂π₁ = ⊤
    · rw [h1]; exact le_top
    · rw [← ENNReal.ofReal_toReal hfin_π₀, ← ENNReal.ofReal_toReal h1] at hcost_le ⊢
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcost_le
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hrem_ne_top : ∫⁻ p, h.residual p ∂(graphPlan T μ_rem) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_π₀ (lintegral_mono' (hπ₀_decomp ▸ Measure.le_add_right le_rfl) le_rfl)
  have hlint_sum : ∀ (s : Finset (Fin m)) (ν : Fin m → Measure (E × F)),
      ∫⁻ p, h.residual p ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ p, h.residual p ∂(ν i) := fun s ν ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, lintegral_add_measure, ih, Finset.sum_cons]
  rw [hπ₀_decomp, lintegral_add_measure, hlint_sum, lintegral_add_measure, hlint_sum] at hres_le
  simp_rw [lintegral_smul_measure, smul_eq_mul, ← Finset.mul_sum] at hres_le
  have hsum_le : ∑ i, ∫⁻ p, h.residual p ∂(graphPlan T (μi i)) ≤
      ∑ i, ∫⁻ p, h.residual p ∂((μi i).prod ((μi (σ i)).map T)) := by
    have h2 := mul_le_mul_right (ENNReal.le_of_add_le_add_left hrem_ne_top hres_le) α⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hα_pos.ne' hα_ne_top, one_mul, one_mul]
      at h2
  have hB_ae : ∀ j, ∀ᵐ z ∂(μi j), z ∈ B j := fun j ↦ by
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' (hB_meas j),
      show {a | a ∉ B j} ∩ B j = ∅ from Set.compl_inter_self (B j), measure_empty, mul_zero]
  have hdiag_ae : ∀ i, ∀ᵐ p ∂(graphPlan T (μi i)), |c p - c (x i, y i)| < ε := fun i ↦ by
    have hopen : IsOpen {p : E × F | |c p - c (x i, y i)| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    rw [graphPlan_def, ae_map_iff hpair_meas.aemeasurable hopen.measurableSet]
    filter_upwards [hB_ae i] with z hz
    exact hrad_diag i z (Metric.ball_subset_ball (hr_le i) hz)
  have hswap_ae : ∀ i, ∀ᵐ p ∂((μi i).prod ((μi (σ i)).map T)),
      |c p - c (x i, y (σ i))| < ε := fun i ↦ by
    have _ := hμi_prob i; have _ := hμi_prob (σ i)
    have hmap_prod : (μi i).prod ((μi (σ i)).map T) =
        ((μi i).prod (μi (σ i))).map (Prod.map id T) := by
      rw [← Measure.map_prod_map _ _ measurable_id hT_meas, Measure.map_id]
    have hopen : IsOpen {p : E × F | |c p - c (x i, y (σ i))| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    rw [hmap_prod, ae_map_iff (measurable_id.prodMap hT_meas).aemeasurable hopen.measurableSet]
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hB_ae i),
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hB_ae (σ i))] with p hp1 hp2
    exact hrad_swap i p.1 (Metric.ball_subset_ball (hr_le i) hp1)
      p.2 (Metric.ball_subset_ball (hr_le i) hp2)
  have hdiag_c_int : ∀ i, Integrable c (graphPlan T (μi i)) := fun i ↦ by
    have _ := hgraph_prob i
    refine Integrable.of_bound hc.aestronglyMeasurable (|c (x i, y i)| + ε) ?_
    filter_upwards [hdiag_ae i] with p hp
    rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (c p) (c (x i, y i))]
  have hswap_c_int : ∀ i, Integrable c ((μi i).prod ((μi (σ i)).map T)) := fun i ↦ by
    have _ := hμi_prob i; have _ := hμi_map_prob (σ i)
    refine Integrable.of_bound hc.aestronglyMeasurable (|c (x i, y (σ i))| + ε) ?_
    filter_upwards [hswap_ae i] with p hp
    rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (c p) (c (x i, y (σ i)))]
  have hμi_le : ∀ i, μi i ≤ (μ (B i))⁻¹ • μ := fun i ↦ Measure.le_iff'.mpr fun s ↦ by
    simp only [μi, smul_apply, smul_eq_mul]; exact mul_le_mul_right (Measure.restrict_le_self s) _
  have hfst_int : ∀ i, Integrable h.fst (μi i) := fun i ↦
    (h.integrable_fst.smul_measure (ENNReal.inv_ne_top.mpr (hB_pos i).ne')).mono_measure (hμi_le i)
  have hsnd_int : ∀ i, Integrable h.snd ((μi i).map T) := fun i ↦
    (h.integrable_snd.smul_measure (ENNReal.inv_ne_top.mpr (hB_pos i).ne')).mono_measure
      (by rw [← Measure.map_smul _ hT_meas.aemeasurable]; exact Measure.map_mono (hμi_le i) hT_meas)
  have hres_eq_ofReal : ∀ p : E × F,
      h.residual p = ENNReal.ofReal (c p - h.fst p.1 - h.snd p.2) := fun p ↦ by
    rw [IntegrableSplitLowerBound.residual_def, show ((c p : EReal) -
      ((h.fst p.1 + h.snd p.2 : ℝ) : EReal)) = ((c p - h.fst p.1 - h.snd p.2 : ℝ) : EReal) by
      rw [← EReal.coe_sub]; congr 1; ring]; rfl
  have hres_nonneg : ∀ p : E × F, 0 ≤ c p - h.fst p.1 - h.snd p.2 := fun p ↦ by
    linarith [EReal.coe_le_coe_iff.mp (h.le_cost p.1 p.2)]
  have hres_formula : ∀ {γ : Measure (E × F)} {μ₁ : Measure E} {ν₁ : Measure F},
      IsCoupling γ μ₁ ν₁ → Integrable c γ → Integrable h.fst μ₁ → Integrable h.snd ν₁ →
      (∫⁻ p, h.residual p ∂γ = ENNReal.ofReal ((∫ p, c p ∂γ) - (∫ z, h.fst z ∂μ₁) -
        (∫ w, h.snd w ∂ν₁))) ∧
      0 ≤ (∫ p, c p ∂γ) - (∫ z, h.fst z ∂μ₁) - (∫ w, h.snd w ∂ν₁) := by
    intro γ μ₁ ν₁ hcoup hc_int hf₁ hs₁
    have hf_int : Integrable (fun p : E × F ↦ h.fst p.1) γ :=
      (hcoup.measurePreserving_fst.integrable_comp hf₁.aestronglyMeasurable).2 hf₁
    have hs_int : Integrable (fun p : E × F ↦ h.snd p.2) γ :=
      (hcoup.measurePreserving_snd.integrable_comp hs₁.aestronglyMeasurable).2 hs₁
    have hcf_int : Integrable (fun p : E × F ↦ c p - h.fst p.1) γ := hc_int.sub hf_int
    have hcfs_int : Integrable (fun p : E × F ↦ c p - h.fst p.1 - h.snd p.2) γ :=
      hcf_int.sub hs_int
    have hsub_eq : (∫ p, (c p - h.fst p.1 - h.snd p.2) ∂γ) =
        (∫ p, c p ∂γ) - (∫ z, h.fst z ∂μ₁) - (∫ w, h.snd w ∂ν₁) := by
      rw [integral_sub hcf_int hs_int, integral_sub hc_int hf_int,
        hcoup.integral_comp_fst hf₁.aestronglyMeasurable,
        hcoup.integral_comp_snd hs₁.aestronglyMeasurable]
    refine ⟨?_, hsub_eq ▸ integral_nonneg hres_nonneg⟩
    simp_rw [hres_eq_ofReal]
    rw [← hsub_eq, ofReal_integral_eq_lintegral_ofReal hcfs_int
      (Filter.Eventually.of_forall hres_nonneg)]
  have hswap_coup : ∀ i,
      IsCoupling ((μi i).prod ((μi (σ i)).map T)) (μi i) ((μi (σ i)).map T) := fun i ↦ by
    have _ := hμi_prob i; have _ := hμi_map_prob (σ i)
    exact ⟨by change ((μi i).prod _).map Prod.fst = _; rw [Measure.map_fst_prod, measure_univ,
        one_smul],
      by change ((μi i).prod _).map Prod.snd = _; rw [Measure.map_snd_prod, measure_univ,
        one_smul]⟩
  have hdiag_f := fun i ↦ hres_formula (isCoupling_graphPlan ⟨hT_meas.aemeasurable, rfl⟩)
    (hdiag_c_int i) (hfst_int i) (hsnd_int i)
  have hswap_f := fun i ↦ hres_formula (hswap_coup i) (hswap_c_int i) (hfst_int i) (hsnd_int (σ i))
  simp_rw [fun i ↦ (hdiag_f i).1, fun i ↦ (hswap_f i).1] at hsum_le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hdiag_f i).2),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hswap_f i).2),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ (hswap_f i).2)] at hsum_le
  simp only [Finset.sum_sub_distrib] at hsum_le
  rw [Equiv.sum_comp σ (fun i ↦ ∫ w, h.snd w ∂((μi i).map T))] at hsum_le
  have hc_sum_le : ∑ i, ∫ p, c p ∂(graphPlan T (μi i)) ≤
      ∑ i, ∫ p, c p ∂((μi i).prod ((μi (σ i)).map T)) := by linarith
  have hLHS : ∑ i, (c (x i, y i) - ε) ≤ ∑ i, ∫ p, c p ∂(graphPlan T (μi i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      have _ := hgraph_prob i
      calc c (x i, y i) - ε = ∫ _p, (c (x i, y i) - ε) ∂(graphPlan T (μi i)) := by simp
        _ ≤ ∫ p, c p ∂(graphPlan T (μi i)) := integral_mono_ae (integrable_const _) (hdiag_c_int i)
            (by filter_upwards [hdiag_ae i] with p hp; linarith [(abs_lt.mp hp).1])
  have hRHS : ∑ i, ∫ p, c p ∂((μi i).prod ((μi (σ i)).map T)) ≤ ∑ i, (c (x i, y (σ i)) + ε) :=
    Finset.sum_le_sum fun i _ ↦ by
      have _ := hμi_prob i; have _ := hμi_map_prob (σ i)
      calc ∫ p, c p ∂((μi i).prod ((μi (σ i)).map T))
          ≤ ∫ _p, (c (x i, y (σ i)) + ε) ∂((μi i).prod ((μi (σ i)).map T)) :=
            integral_mono_ae (hswap_c_int i) (integrable_const _)
              (by filter_upwards [hswap_ae i] with p hp; linarith [(abs_lt.mp hp).2])
        _ = c (x i, y (σ i)) + ε := by simp
  have hfinal := hLHS.trans (hc_sum_le.trans hRHS)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hfinal
  have h2m : 2 * (m : ℝ) * ε = Δ / 2 := by
    rw [hε_def]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']; ring
  linarith

end CyclicalMonotonicity

/-! ### 3. Local Rockafellar Potential Calculus and Second-Order Conditions -/

section LocalSecondOrder

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_sub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  rw [map_sub, LinearMap.sub_apply]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis,
    LinearMap.comp_apply]

private lemma nonneg_second_deriv_of_isLocalMin {γ γ' : ℝ → ℝ} {c : ℝ}
    (hmin : IsLocalMin γ 0) (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (γ' t) t)
    (h0 : γ' 0 = 0) (hγ' : HasDerivAt γ' c 0) : 0 ≤ c := by
  by_contra hc; push Not at hc
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (γ' t - γ' 0)) (𝓝[≠] 0) (𝓝 c) := by
    simpa [hasDerivAt_iff_tendsto_slope, slope_def_field, div_eq_inv_mul] using
      hγ'.tendsto_slope_zero
  have hneg_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * γ' t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hc)] with t ht; simpa [h0] using ht
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_slope)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp hγ
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.eventually_nhds_iff.mp hmin
  let δ : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ < min δ₁ (min δ₂ δ₃) := half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have hδ_lt₁ : δ < δ₁ := lt_of_lt_of_le hδ_half (min_le_left _ _)
  have hδ_lt₂ : δ < δ₂ := lt_of_lt_of_le hδ_half ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt₃ : δ < δ₃ := lt_of_lt_of_le hδ_half ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope γ γ' hδ_pos
    (fun t ht ↦ (h2 (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hδ_lt₂)).continuousAt.continuousWithinAt)
    (fun t ht ↦ h2 (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; exact lt_trans ht.2 hδ_lt₂))
  have hξ_neg : ξ⁻¹ * γ' ξ < 0 :=
    h1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact lt_trans hξ.2 hδ_lt₁) hξ.1.ne'
  have hγ'_neg : γ' ξ < 0 := by
    have h := mul_lt_mul_of_pos_left hξ_neg hξ.1
    rwa [← mul_assoc, mul_inv_cancel₀ hξ.1.ne', one_mul, mul_zero] at h
  have hγδ_lt : γ δ < γ 0 := by
    have : (γ δ - γ 0) / (δ - 0) < 0 := hslope_eq ▸ hγ'_neg
    rw [sub_zero, div_lt_iff₀ hδ_pos, zero_mul] at this; linarith
  have hγδ_ge : γ 0 ≤ γ δ := h3 (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt₃)
  linarith

/-- Core local second-order theorem: if `T = affineMap A b` has cyclically monotone graph on an
open set `U` for `c(x, y) = c̃(x - y)`, and `c̃` is `C²` outside a finite set `S`, then at any
`x₀ ∈ U` with `z := x₀ - T x₀ ∉ S`, the Hessian `H = D² c̃(z)` commutes with `A` (as bilinear
forms: `H (A v) w = H v (A w)`) and `H * A` is positive semidefinite (`0 ≤ H (A v) v`). -/
theorem hessian_comm_and_posSemidef_at_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U S : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hS_fin : S.Finite)
    {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι}
    (hCM : IsCyclicallyMonotone (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) ((fun x ↦ (x, affineMap A b x)) '' U))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ U)
    (hz : x₀ - affineMap A b x₀ ∈ Sᶜ) :
    let H := fderiv ℝ (fderiv ℝ cTilde) (x₀ - affineMap A b x₀)
    let LA := A.toEuclideanLin.toContinuousLinearMap
    (∀ v w, H (LA v) w = H v (LA w)) ∧ (∀ v, 0 ≤ H (LA v) v) := by
  set T := affineMap A b with hT_def
  set c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦ cTilde (p.1 - p.2)
  set z₀ : EuclideanSpace ℝ ι := x₀ - T x₀
  have hSc_open : IsOpen Sᶜ := hS_fin.isClosed.isOpen_compl
  have hT_cont : Continuous T := by rw [hT_def, affineMap_def]; fun_prop
  -- Choose `r > 0` with `ball x₀ r ⊆ U` and `x' - T x ∈ Sᶜ` for all `x, x' ∈ ball x₀ r`.
  have hnhds : {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | p.1 - T p.2 ∈ Sᶜ} ∈ 𝓝 (x₀, x₀) := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 - T p.2) := by
      fun_prop
    exact (hSc_open.preimage hcont).mem_nhds hz
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU_open.mem_nhds hx₀) (Filter.inter_mem hV₁ hV₂))
  set B : Set (EuclideanSpace ℝ ι) := Metric.ball x₀ r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hx₀B : x₀ ∈ B := Metric.mem_ball_self hr_pos
  have hB_U : B ⊆ U := fun x hx ↦ (hball hx).1
  have hB_Sc : ∀ x' ∈ B, ∀ x ∈ B, x' - T x ∈ Sᶜ := fun x' hx' x hx ↦
    hV₁₂ (Set.mk_mem_prod (hball hx').2.1 (hball hx).2.2)
  -- Local Rockafellar potential on `Γ_B = {(x, T x) | x ∈ B}` anchored at `(x₀, T x₀)`.
  set ΓB : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := (fun x ↦ (x, T x)) '' B
  have hCM_B : IsCyclicallyMonotone c ΓB := hCM.mono (Set.image_mono hB_U)
  set φE : EuclideanSpace ℝ ι → EReal := rockafellarPotential c ΓB (x₀, T x₀)
  have hφE_x₀ : φE x₀ = 0 := rockafellarPotential_self hCM_B ⟨x₀, hx₀B, rfl⟩
  have hφE_step : ∀ x ∈ B, ∀ x',
      φE x' ≤ φE x + ((c (x', T x) - c (x, T x) : ℝ) : EReal) := fun x hx x' ↦
    rockafellarPotential_le_add (S := ΓB) (q := (x, T x)) ⟨x, hx, rfl⟩ x'
  have hφE_finite : ∀ x ∈ B, φE x ≠ ⊤ ∧ φE x ≠ ⊥ := by
    intro x hx
    have htop : φE x < ⊤ := by
      calc φE x ≤ ((c (x, T x₀) - c (x₀, T x₀) : ℝ) : EReal) :=
            rockafellarPotential_le_sub (S := ΓB) (p := (x₀, T x₀)) ⟨x₀, hx₀B, rfl⟩ x
        _ < ⊤ := EReal.coe_lt_top _
    have hbot : ⊥ < φE x := by
      by_contra hle
      push Not at hle
      have heq : φE x = ⊥ := le_bot_iff.mp hle
      have h1 := hφE_step x hx x₀
      rw [hφE_x₀, heq, EReal.bot_add _] at h1
      exact (EReal.bot_lt_coe (0 : ℝ)).not_ge h1
    exact ⟨htop.ne, hbot.ne'⟩
  -- Real-valued local potential `φ x := (φE x).toReal` and two-sided first-order sandwich.
  set φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ (φE x).toReal
  have hφ_sub_le : ∀ x ∈ B, ∀ x' ∈ B, φ x' - φ x ≤ cTilde (x' - T x) - cTilde (x - T x) := by
    intro x hx x' hx'
    have h1 := hφE_step x hx x'
    have hfx := EReal.coe_toReal (hφE_finite x hx).1 (hφE_finite x hx).2
    have hfx' := EReal.coe_toReal (hφE_finite x' hx').1 (hφE_finite x' hx').2
    rw [← hfx, ← hfx', ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    change φ x' - φ x ≤ c (x', T x) - c (x, T x)
    linarith
  -- Differentiability of `φ` at every `x ∈ B` via two-sided `IsLittleO` squeeze.
  have hφ_fderiv : ∀ x ∈ B, HasFDerivAt φ (fderiv ℝ cTilde (x - T x)) x := by
    intro x hx
    have hzx : x - T x ∈ Sᶜ := hB_Sc x hx x hx
    have hc_cd : ContDiffAt ℝ 2 cTilde (x - T x) := hcTilde_c2.contDiffAt (hSc_open.mem_nhds hzx)
    have hc_fd : HasFDerivAt cTilde (fderiv ℝ cTilde (x - T x)) (x - T x) :=
      (hc_cd.differentiableAt (by norm_num)).hasFDerivAt
    set L : EuclideanSpace ℝ ι →L[ℝ] ℝ := fderiv ℝ cTilde (x - T x)
    set L1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      (1 - A).toEuclideanLin.toContinuousLinearMap
    set LA : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
    have hupper : (fun x' ↦ cTilde (x' - T x) - cTilde (x - T x) - L (x' - x)) =o[𝓝 x]
        fun x' ↦ x' - x := by
      have h1 : HasFDerivAt (fun x' ↦ cTilde (x' - T x)) L x := by
        have htr : HasFDerivAt (fun x' : EuclideanSpace ℝ ι ↦ x' - T x)
            (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const (T x)
        have hcomp := hc_fd.comp x htr
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
      exact h1.isLittleO
    have hlower : (fun x' ↦ cTilde (x' - T x') - cTilde (x - T x') - L (x' - x)) =o[𝓝 x]
        fun x' ↦ x' - x := by
      have hf1 : HasFDerivAt (fun x' ↦ cTilde (x' - T x')) (L.comp L1) x := by
        have hlin : (fun x' : EuclideanSpace ℝ ι ↦ x' - T x') = fun x' ↦ L1 x' - b := by
          funext x'
          simp only [hT_def, affineMap_apply, L1, LinearMap.coe_toContinuousLinearMap',
            toEuclideanLin_sub_apply, toEuclideanLin_one_apply]
          abel
        have harg : HasFDerivAt (fun x' : EuclideanSpace ℝ ι ↦ x' - T x') L1 x := by
          rw [hlin]; exact L1.hasFDerivAt.sub_const b
        exact hc_fd.comp x harg
      have hf2 : HasFDerivAt (fun x' ↦ cTilde (x - T x')) (L.comp (-LA)) x := by
        have hlin : (fun x' : EuclideanSpace ℝ ι ↦ x - T x') = fun x' ↦ (x - b) - LA x' := by
          funext x'
          simp only [hT_def, affineMap_apply, LA, LinearMap.coe_toContinuousLinearMap']
          abel
        have harg : HasFDerivAt (fun x' : EuclideanSpace ℝ ι ↦ x - T x') (-LA) x := by
          rw [hlin]
          exact LA.hasFDerivAt.const_sub (x - b)
        exact hc_fd.comp x harg
      have hdiff := hf1.sub hf2
      rw [show L.comp L1 - L.comp (-LA) = L by
        ext v; simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
          sub_neg_eq_add, L1, LA, LinearMap.coe_toContinuousLinearMap', toEuclideanLin_one_apply,
          map_sub]; ring] at hdiff
      simpa only [Pi.sub_apply, sub_self, sub_zero] using hdiff.isLittleO
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at *
    intro ε hε
    filter_upwards [hupper hε, hlower hε, hB_open.mem_nhds hx] with x' hu hl hx'B
    have hup_le := sub_le_sub_right (hφ_sub_le x hx x' hx'B) (L (x' - x))
    have hlo_le : cTilde (x' - T x') - cTilde (x - T x') - L (x' - x) ≤
        φ x' - φ x - L (x' - x) := by linarith [hφ_sub_le x' hx'B x hx]
    rw [Real.norm_eq_abs] at hu hl ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).1], by linarith [(abs_le.mp hu).2]⟩
  have hc_cd2 : ContDiffAt ℝ 2 cTilde z₀ := hcTilde_c2.contDiffAt (hSc_open.mem_nhds hz)
  have hc_fderiv_ev : ∀ᶠ z in 𝓝 z₀, HasFDerivAt cTilde (fderiv ℝ cTilde z) z := by
    filter_upwards [hSc_open.mem_nhds hz] with z hz'
    exact ((hcTilde_c2.contDiffAt (hSc_open.mem_nhds hz')).differentiableAt
      (by norm_num)).hasFDerivAt
  have hc_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ cTilde) z₀ :=
    (hc_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set H := fderiv ℝ (fderiv ℝ cTilde) z₀
  set L1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (1 - A).toEuclideanLin.toContinuousLinearMap
  set LA : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hH_symm : ∀ v w, H v w = H w v :=
    second_derivative_symmetric_of_eventually hc_fderiv_ev hc_fderiv_diff.hasFDerivAt
  have harg_fd : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x - T x) L1 x₀ := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ x - T x) = fun x ↦ L1 x - b by
      funext x; simp only [hT_def, affineMap_apply, L1, LinearMap.coe_toContinuousLinearMap',
        toEuclideanLin_sub_apply, toEuclideanLin_one_apply]; abel]
    exact L1.hasFDerivAt.sub_const b
  have hφ'_fd : HasFDerivAt (fun x ↦ fderiv ℝ cTilde (x - T x)) (H.comp L1) x₀ :=
    hc_fderiv_diff.hasFDerivAt.comp x₀ harg_fd
  have hφ_ev : ∀ᶠ x in 𝓝 x₀, HasFDerivAt φ (fderiv ℝ cTilde (x - T x)) x := by
    filter_upwards [hB_open.mem_nhds hx₀B] with x hx; exact hφ_fderiv x hx
  have hcomm : ∀ v w, H (LA v) w = H v (LA w) := fun v w ↦ by
    have hsym := second_derivative_symmetric_of_eventually hφ_ev hφ'_fd v w
    simp only [ContinuousLinearMap.comp_apply, L1, LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin_one_apply, map_sub, sub_apply] at hsym
    have hvw := hH_symm v w; have hLAw := hH_symm (LA w) v
    exact (show H (LA v) w = H (LA w) v by
      change H (A.toEuclideanLin v) w = H (A.toEuclideanLin w) v; linarith).trans hLAw
  have hpsd : ∀ v, 0 ≤ H (LA v) v := fun v ↦ by
    let f : EuclideanSpace ℝ ι → ℝ := fun x' ↦ cTilde (x' - T x₀) - φ x'
    let f' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      fun x' ↦ fderiv ℝ cTilde (x' - T x₀) - fderiv ℝ cTilde (x' - T x')
    have hf_fd : ∀ x' ∈ B, HasFDerivAt f (f' x') x' := fun x' hx' ↦ by
      have hcd := hcTilde_c2.contDiffAt (hSc_open.mem_nhds (hB_Sc x' hx' x₀ hx₀B))
      have hfd := (hcd.differentiableAt (by norm_num)).hasFDerivAt
      have htr : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ w - T x₀)
          (ContinuousLinearMap.id ℝ _) x' := (hasFDerivAt_id x').sub_const (T x₀)
      have h1 : HasFDerivAt (fun w ↦ cTilde (w - T x₀)) (fderiv ℝ cTilde (x' - T x₀)) x' := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hfd.comp x' htr
      exact h1.sub (hφ_fderiv x' hx')
    have hf'_fd : HasFDerivAt f' (H - H.comp L1) x₀ := by
      have htr : HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ w - T x₀)
          (ContinuousLinearMap.id ℝ _) x₀ := (hasFDerivAt_id x₀).sub_const (T x₀)
      have h1 : HasFDerivAt (fun w ↦ fderiv ℝ cTilde (w - T x₀)) H x₀ := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
          hc_fderiv_diff.hasFDerivAt.comp x₀ htr
      exact h1.sub hφ'_fd
    let ray : ℝ → EuclideanSpace ℝ ι := fun t ↦ x₀ + t • v
    have hray_0 : ray 0 = x₀ := by simp [ray]
    have hray_deriv : ∀ t, HasDerivAt ray v t := fun t ↦ by
      simpa only [ray, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), ray t ∈ B :=
      (by fun_prop : Continuous ray).continuousAt.eventually (hray_0 ▸ hB_open.mem_nhds hx₀B)
    have hγ_min : IsLocalMin (f ∘ ray) 0 := by
      filter_upwards [hpre] with t ht
      change cTilde (ray 0 - T x₀) - φ (ray 0) ≤ cTilde (ray t - T x₀) - φ (ray t)
      rw [hray_0]; linarith [hφ_sub_le x₀ hx₀B (ray t) ht]
    have hγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (f ∘ ray) (f' (ray t) v) t := by
      filter_upwards [hpre] with t ht; exact (hf_fd (ray t) ht).comp_hasDerivAt t (hray_deriv t)
    have hγ'_deriv : HasDerivAt (fun t ↦ f' (ray t) v) ((H - H.comp L1) v v) 0 := by
      have h1 : HasDerivAt (fun t ↦ f' (ray t)) ((H - H.comp L1) v) (0 : ℝ) :=
        (hray_0.symm ▸ hf'_fd).comp_hasDerivAt (0 : ℝ) (hray_deriv 0)
      exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have hnonneg := nonneg_second_deriv_of_isLocalMin hγ_min hγ_ev (by simp [f', hray_0]) hγ'_deriv
    have hval : (H - H.comp L1) v v = H (LA v) v := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, L1, LA,
        LinearMap.coe_toContinuousLinearMap', toEuclideanLin_one_apply, map_sub]; ring
    linarith
  exact ⟨hcomm, hpsd⟩

/-- Globalization of the second-order Hessian condition to all `z ∈ Sᶜ` under full translations
(`∀ b, affineMap A b` is optimal). -/
theorem hessian_comm_and_posSemidef_of_full_translations {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ}
    (hfin : ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b)) :
    ∀ z ∈ Sᶜ,
      let H := fderiv ℝ (fderiv ℝ cTilde) z
      let LA := A.toEuclideanLin.toContinuousLinearMap
      (∀ v w, H (LA v) w = H v (LA w)) ∧ (∀ v, 0 ≤ H (LA v) v) := by
  intro z hz
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let b : EuclideanSpace ℝ ι := (1 - A).toEuclideanLin x₀ - z
  obtain ⟨h, hlt⟩ := hfin b
  have hc_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) := hcTilde_cont.comp (continuous_fst.sub continuous_snd)
  have hT_cont : Continuous (affineMap A b) := by rw [affineMap_def]; fun_prop
  have hCM := isCyclicallyMonotone_graph_on_open_of_isBddBelowOptimalTransportMap
    hU_open hμ_pos hc_cont hT_cont h hlt (hopt b)
  have hxeq : x₀ - affineMap A b x₀ = z := by
    simp only [b, affineMap_apply, toEuclideanLin_sub_apply, toEuclideanLin_one_apply]
    abel
  have hres := hessian_comm_and_posSemidef_at_point hU_open hS_fin hcTilde_c2 hCM hx₀
    (hxeq.symm ▸ hz)
  simpa only [hxeq] using hres

/-- Globalization of the second-order Hessian condition to all `z ∈ Sᶜ` under a **dense** set of
translations `B_A` when `1 - A` is invertible (`IsUnit (1 - A).det`, Remark 5.6). -/
theorem hessian_comm_and_posSemidef_of_dense_translations {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S B_A : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hdet : (1 - A).det ≠ 0) (hB_dense : Dense B_A)
    (hfin : ∀ b ∈ B_A,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b ∈ B_A,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b)) :
    ∀ z ∈ Sᶜ,
      let H := fderiv ℝ (fderiv ℝ cTilde) z
      let LA := A.toEuclideanLin.toContinuousLinearMap
      (∀ v w, H (LA v) w = H v (LA w)) ∧ (∀ v, 0 ≤ H (LA v) v) := by
  intro z hz
  -- `x ↦ (1 - A) x - z` is a homeomorphism since `det (1 - A) ≠ 0`, so its image of `U` is open.
  let L : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    LinearEquiv.ofBijective (1 - A).toEuclideanLin <| by
      have hunit : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hdet
      have hmul_l : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hunit
      have hmul_r : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(1 - A)⁻¹.toEuclideanLin y, ?_⟩⟩
      · have h1 := congrArg (1 - A)⁻¹.toEuclideanLin hxy
        simpa only [← toEuclideanLin_mul_apply, hmul_l, toEuclideanLin_one_apply] using h1
      · simp only [← toEuclideanLin_mul_apply, hmul_r, toEuclideanLin_one_apply]
  let e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
    L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.subRight z)
  have hV_open : IsOpen (e '' U) := e.isOpenMap U hU_open
  have hV_ne : (e '' U).Nonempty := hU_ne.image e
  obtain ⟨b, hbV, hbB⟩ := hB_dense.inter_open_nonempty (e '' U) hV_open hV_ne
  rcases hbV with ⟨x₀, hx₀, rfl⟩
  obtain ⟨h, hlt⟩ := hfin (e x₀) hbB
  have hc_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) := hcTilde_cont.comp (continuous_fst.sub continuous_snd)
  have hT_cont : Continuous (affineMap A (e x₀)) := by rw [affineMap_def]; fun_prop
  have hCM := isCyclicallyMonotone_graph_on_open_of_isBddBelowOptimalTransportMap
    hU_open hμ_pos hc_cont hT_cont h hlt (hopt (e x₀) hbB)
  have hxeq : x₀ - affineMap A (e x₀) x₀ = z := by
    have he_apply : e x₀ = (1 - A).toEuclideanLin x₀ - z := rfl
    rw [he_apply]
    simp only [affineMap_apply, toEuclideanLin_sub_apply, toEuclideanLin_one_apply]
    abel
  have hres := hessian_comm_and_posSemidef_at_point hU_open hS_fin hcTilde_c2 hCM hx₀
    (hxeq.symm ▸ hz)
  simpa only [hxeq] using hres

end LocalSecondOrder

/-! ### 4. Separability, Regularity Improvement (Remark 5.5), and Theorem 5.4(i) -/

section SeparabilityAndRegularity

private lemma toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A.toEuclideanLin x).ofLp = A.mulVec x.ofLp := by
  ext i
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma euclideanSpace_single_apply {ι : Type*} [DecidableEq ι] (i : ι) (a : ℝ) (j : ι) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 :=
  PiLp.single_apply 2 ℝ i a j

private lemma euclideanSpace_single_zero {ι : Type*} [DecidableEq ι] (i : ι) :
    EuclideanSpace.single i (0 : ℝ) = 0 := by
  ext j; simp

private lemma rectDiff_eq_zero_of_finite_exceptional
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (F : Finset (ℝ × ℝ))
    (hclean : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      (∀ p ∈ F, ¬ (p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d)) →
      f (b, d) - f (a, d) - f (b, c) + f (a, c) = 0) :
    ∀ a b c d : ℝ, f (b, d) - f (a, d) - f (b, c) + f (a, c) = 0 := by
  let R : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦ f (b, d) - f (a, d) - f (b, c) + f (a, c)
  have hlim_max : ∀ u x : ℝ, u ≤ x → Tendsto (fun ε : ℝ ↦ max u (x - ε)) (𝓝[>] 0) (𝓝 x) :=
    fun u x hux ↦ by
      have h1 : Tendsto (fun ε : ℝ ↦ max u (x - ε)) (𝓝[>] 0) (𝓝 (max u (x - 0))) :=
        (tendsto_const_nhds.max (tendsto_const_nhds.sub tendsto_id)).mono_left nhdsWithin_le_nhds
      simpa [max_eq_right hux] using h1
  have hlim_min : ∀ v x : ℝ, x ≤ v → Tendsto (fun ε : ℝ ↦ min v (x + ε)) (𝓝[>] 0) (𝓝 x) :=
    fun v x hxv ↦ by
      have h1 : Tendsto (fun ε : ℝ ↦ min v (x + ε)) (𝓝[>] 0) (𝓝 (min v (x + 0))) :=
        (tendsto_const_nhds.min (tendsto_const_nhds.add tendsto_id)).mono_left nhdsWithin_le_nhds
      simpa [min_eq_right hxv] using h1
  have hmain : ∀ k : ℕ, ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      (F.filter (fun p ↦ p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d)).card ≤ k →
      R a b c d = 0 := by
    intro k; induction k with
    | zero =>
      intro a b c d hab hcd hcard
      have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine hclean a b c d hab hcd fun p hp hmem ↦ ?_
      exact Finset.notMem_empty p (hemp ▸ Finset.mem_filter.mpr ⟨hp, hmem⟩)
    | succ k ih =>
      intro a b c d hab hcd hcard
      set S := F.filter (fun p ↦ p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d) with hS_def
      by_cases hS : S.Nonempty
      · obtain ⟨p, hpS⟩ := hS
        have hp_mem : p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc c d := (Finset.mem_filter.mp hpS).2
        have hstep : ∀ ε : ℝ, 0 < ε →
            R a b c d = R (max a (p.1 - ε)) (min b (p.1 + ε))
              (max c (p.2 - ε)) (min d (p.2 + ε)) := by
          intro ε hε
          set a₁ := max a (p.1 - ε); set b₁ := min b (p.1 + ε)
          set c₁ := max c (p.2 - ε); set d₁ := min d (p.2 + ε)
          have ha₁ : a ≤ a₁ := le_max_left _ _; have hb₁ : b₁ ≤ b := min_le_left _ _
          have hc₁ : c ≤ c₁ := le_max_left _ _; have hd₁ : d₁ ≤ d := min_le_left _ _
          have ha₁b₁ : a₁ ≤ b₁ := le_min (max_le hab (by linarith [hp_mem.1.2]))
            (max_le (by linarith [hp_mem.1.1]) (by linarith))
          have hc₁d₁ : c₁ ≤ d₁ := le_min (max_le hcd (by linarith [hp_mem.2.2]))
            (max_le (by linarith [hp_mem.2.1]) (by linarith))
          have hsub_zero : ∀ u v w z : ℝ, a ≤ u → u ≤ v → v ≤ b → c ≤ w → w ≤ z → z ≤ d →
              (u = v ∨ w = z ∨ ¬ (p.1 ∈ Set.Icc u v ∧ p.2 ∈ Set.Icc w z)) → R u v w z = 0 := by
            intro u v w z hau huv hvb hcw hwz hzd hcond
            rcases hcond with rfl | rfl | hnotp
            · dsimp [R]; ring
            · dsimp [R]; ring
            · refine ih u v w z huv hwz (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ hnotp ?_⟩)) hcard))
              · obtain ⟨hqF, hq1, hq2⟩ := Finset.mem_filter.mp hq
                exact Finset.mem_filter.mpr ⟨hqF, ⟨hau.trans hq1.1, hq1.2.trans hvb⟩,
                  ⟨hcw.trans hq2.1, hq2.2.trans hzd⟩⟩
              · rw [← heq] at hpS; exact (Finset.mem_filter.mp hpS).2
          have r1 : R a a₁ c d = 0 := hsub_zero a a₁ c d le_rfl ha₁ (ha₁b₁.trans hb₁) le_rfl hcd
            le_rfl (if h : a = a₁ then Or.inl h else Or.inr <| Or.inr fun hm ↦ by
              linarith [hm.1.2, (max_choice a (p.1 - ε)).resolve_left (Ne.symm h)])
          have r2 : R b₁ b c d = 0 := hsub_zero b₁ b c d (ha₁.trans ha₁b₁) hb₁ le_rfl le_rfl hcd
            le_rfl (if h : b₁ = b then Or.inl h else Or.inr <| Or.inr fun hm ↦ by
              linarith [hm.1.1, (min_choice b (p.1 + ε)).resolve_left h])
          have r3 : R a₁ b₁ c c₁ = 0 := hsub_zero a₁ b₁ c c₁ ha₁ ha₁b₁ hb₁ le_rfl hc₁
            (hc₁d₁.trans hd₁) (if h : c = c₁ then Or.inr (Or.inl h) else Or.inr <| Or.inr fun hm ↦
              by linarith [hm.2.2, (max_choice c (p.2 - ε)).resolve_left (Ne.symm h)])
          have r4 : R a₁ b₁ d₁ d = 0 := hsub_zero a₁ b₁ d₁ d ha₁ ha₁b₁ hb₁ (hc₁.trans hc₁d₁)
            hd₁ le_rfl (if h : d₁ = d then Or.inr (Or.inl h) else Or.inr <| Or.inr fun hm ↦ by
              linarith [hm.2.1, (min_choice d (p.2 + ε)).resolve_left h])
          have htelescope : R a b c d =
              R a a₁ c d + R b₁ b c d + R a₁ b₁ c c₁ + R a₁ b₁ d₁ d + R a₁ b₁ c₁ d₁ := by
            dsimp [R]; ring
          linarith
        have ha₁_l := hlim_max a p.1 hp_mem.1.1; have hb₁_l := hlim_min b p.1 hp_mem.1.2
        have hc₁_l := hlim_max c p.2 hp_mem.2.1; have hd₁_l := hlim_min d p.2 hp_mem.2.2
        have hR_lim : Tendsto (fun ε : ℝ ↦ R (max a (p.1 - ε)) (min b (p.1 + ε))
            (max c (p.2 - ε)) (min d (p.2 + ε))) (𝓝[>] 0) (𝓝 0) := by
          simpa [R] using
            (((hf.continuousAt.tendsto.comp (hb₁_l.prodMk_nhds hd₁_l)).sub
              (hf.continuousAt.tendsto.comp (ha₁_l.prodMk_nhds hd₁_l))).sub
              (hf.continuousAt.tendsto.comp (hb₁_l.prodMk_nhds hc₁_l))).add
              (hf.continuousAt.tendsto.comp (ha₁_l.prodMk_nhds hc₁_l))
        exact tendsto_nhds_unique tendsto_const_nhds (hR_lim.congr'
          (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hstep ε hε).symm))
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        exact ih a b c d hab hcd (by rw [← hS_def, hS]; simp)
  intro a b c d
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hmain F.card a b c d hab hcd (Finset.card_filter_le _ _)
  · have h := hmain F.card a b d c hab hdc (Finset.card_filter_le _ _); dsimp [R] at h; linarith
  · have h := hmain F.card b a c d hba hcd (Finset.card_filter_le _ _); dsimp [R] at h; linarith
  · have h := hmain F.card b a d c hba hdc (Finset.card_filter_le _ _); dsimp [R] at h; linarith

private lemma separable_of_mixed_rect_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ}
    (hrect : ∀ (i j : ι), i ≠ j → ∀ (w : EuclideanSpace ℝ ι) (a b c d : ℝ),
      f (w + EuclideanSpace.single i b + EuclideanSpace.single j d) -
      f (w + EuclideanSpace.single i a + EuclideanSpace.single j d) -
      f (w + EuclideanSpace.single i b + EuclideanSpace.single j c) +
      f (w + EuclideanSpace.single i a + EuclideanSpace.single j c) = 0) :
    let c : ι → ℝ → ℝ := fun i u ↦
      f (EuclideanSpace.single i u) - (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * f 0
    ∀ t : EuclideanSpace ℝ ι, f t = ∑ i, c i (t.ofLp i) := by
  intro c t
  have hshift : ∀ (s : Finset ι) (i : ι), i ∉ s →
      f ((∑ k ∈ s, EuclideanSpace.single k (t.ofLp k)) + EuclideanSpace.single i (t.ofLp i)) -
      f (∑ k ∈ s, EuclideanSpace.single k (t.ofLp k)) =
      f (EuclideanSpace.single i (t.ofLp i)) - f 0 := by
    intro s i hi; induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ Finset.mem_cons_self j s)
      set w : EuclideanSpace ℝ ι := ∑ k ∈ s, EuclideanSpace.single k (t.ofLp k)
      have hr := hrect i j hij w 0 (t.ofLp i) 0 (t.ofLp j)
      simp only [euclideanSpace_single_zero, add_zero] at hr
      have h1 : w + EuclideanSpace.single i (t.ofLp i) + EuclideanSpace.single j (t.ofLp j) =
          (EuclideanSpace.single j (t.ofLp j) + w) + EuclideanSpace.single i (t.ofLp i) := by abel
      rw [Finset.sum_cons, ← h1, ← add_comm w (EuclideanSpace.single j (t.ofLp j))]
      linarith [ih fun hmem ↦ hi (Finset.mem_cons_of_mem hmem)]
  have hsum : ∀ s : Finset ι,
      f (∑ k ∈ s, EuclideanSpace.single k (t.ofLp k)) - f 0 =
        ∑ k ∈ s, (f (EuclideanSpace.single k (t.ofLp k)) - f 0) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_comm (EuclideanSpace.single i (t.ofLp i))]
      linarith [hshift s i hi]
  have ht_eq : (∑ k : ι, EuclideanSpace.single k (t.ofLp k)) = t := by ext k; simp
  have htot := hsum Finset.univ; rw [ht_eq] at htot
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcalc : ∑ i : ι, c i (t.ofLp i) =
      (∑ i : ι, (f (EuclideanSpace.single i (t.ofLp i)) - f 0)) + f 0 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  linarith

private lemma convexOn_univ_of_local_midpoint_convex {f : ℝ → ℝ} (hf : Continuous f)
    {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hmid : ∀ m q : ℝ, 0 < q → q < q₀ → 2 * f m ≤ f (m - q) + f (m + q)) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_ne x y with rfl | hxy
  · rw [show a * x + b * x = x by rw [← add_mul, hab, one_mul],
      show a * f x + b * f x = f x by rw [← add_mul, hab, one_mul]]
  have hseg : ∀ u v : ℝ, u < v → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - t) * u + t * v) ≤ (1 - t) * f u + t * f v := by
    intro u v huv t ht
    let g : ℝ → ℝ := fun s ↦ f s - (f u + ((f v - f u) / (v - u)) * (s - u))
    have hg_cont : Continuous g := by fun_prop
    have hgu : g u = 0 := by simp [g]
    have hgv : g v = 0 := by dsimp [g]; field_simp [(sub_pos.mpr huv).ne']; ring
    have hg_mid : ∀ m q : ℝ, 0 < q → q < q₀ → 2 * g m ≤ g (m - q) + g (m + q) :=
      fun m q hq1 hq2 ↦ by have hm := hmid m q hq1 hq2; dsimp [g]; linarith
    have hle_zero : ∀ s ∈ Set.Icc u v, g s ≤ 0 := by
      obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr huv.le) hg_cont.continuousOn
      set M : ℝ := g x_max
      by_cases hM : M ≤ 0
      · exact fun s hs ↦ (hx_max hs).trans hM
      · exfalso; push Not at hM
        set A : Set ℝ := {s ∈ Set.Icc u v | g s = M}
        have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_eq hg_cont continuous_const)
        have hA_bdd : BddBelow A := ⟨u, fun s hs ↦ hs.1.1⟩
        set x_min : ℝ := sInf A
        have hx_min_mem : x_min ∈ A := hA_closed.csInf_mem ⟨x_max, hx_max_mem, rfl⟩ hA_bdd
        have hu_lt : u < x_min := lt_of_le_of_ne hx_min_mem.1.1 fun heq ↦ by
          linarith [heq ▸ hx_min_mem.2]
        have hlt_v : x_min < v := lt_of_le_of_ne hx_min_mem.1.2 fun heq ↦ by
          linarith [heq ▸ hx_min_mem.2]
        let q : ℝ := min (q₀ / 2) (min (x_min - u) (v - x_min))
        have hq_pos : 0 < q := lt_min (by positivity) (lt_min (by linarith) (by linarith))
        have hq_lt : q < q₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hq₀)
        have hq_l : q ≤ x_min - u := (min_le_right _ _).trans (min_le_left _ _)
        have hq_r : q ≤ v - x_min := (min_le_right _ _).trans (min_le_right _ _)
        have hleft_mem : x_min - q ∈ Set.Icc u v := ⟨by linarith, by linarith⟩
        have hright_mem : x_min + q ∈ Set.Icc u v := ⟨by linarith, by linarith⟩
        have hleft_lt : g (x_min - q) < M := lt_of_le_of_ne (hx_max hleft_mem) fun heq ↦ by
          linarith [csInf_le hA_bdd (show x_min - q ∈ A from ⟨hleft_mem, heq⟩)]
        have hright_le : g (x_min + q) ≤ M := hx_max hright_mem
        have h2 := hg_mid x_min q hq_pos hq_lt; rw [hx_min_mem.2] at h2; linarith
    have hpt := hle_zero ((1 - t) * u + t * v)
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    dsimp [g] at hpt
    rw [show (1 - t) * u + t * v - u = t * (v - u) by ring,
      show (f v - f u) / (v - u) * (t * (v - u)) = t * (f v - f u) by
        field_simp [(sub_pos.mpr huv).ne']] at hpt
    linarith
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [show a = 1 - b by linarith]; exact hseg x y hlt b ⟨hb, by linarith⟩
  · rw [show b = 1 - a by linarith, add_comm (a * x), add_comm (a * f x)]
    exact hseg y x hgt a ⟨ha, by linarith⟩

private lemma convexOn_univ_of_dense_cm_oneD {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 1) {U B_A : Set (EuclideanSpace ℝ ι)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hB_dense : Dense B_A)
    {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hCM : ∀ b ∈ B_A, IsCyclicallyMonotone (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) ((fun x ↦ (x, affineMap A b x)) '' U))
    (i₀ : ι) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦
      cTilde ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).toEuclideanLin
        (EuclideanSpace.single i₀ u))) := by
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  set Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set a : ℝ := hA.isHermitian.eigenvalues i₀
  have ha_pos : 0 < a := hA.eigenvalues_pos i₀
  have hQ_eig : Q.toEuclideanLin (EuclideanSpace.single i₀ 1) =
      hA.isHermitian.eigenvectorBasis i₀ := by
    ext j; rw [toEuclideanLin_ofLp]
    rw [show (EuclideanSpace.single i₀ (1 : ℝ)).ofLp = Pi.single i₀ (1 : ℝ) by
      ext k; simp [Pi.single_apply]]
    exact congrFun (hA.isHermitian.eigenvectorUnitary_mulVec i₀) j
  have hA_smul : ∀ x : EuclideanSpace ℝ ι, A.toEuclideanLin x = a • x := fun x ↦ by
    have hspec : A.toEuclideanLin (hA.isHermitian.eigenvectorBasis i₀) =
        a • (hA.isHermitian.eigenvectorBasis i₀) := by
      ext j; rw [toEuclideanLin_ofLp]; exact congrFun (hA.isHermitian.mulVec_eigenvectorBasis i₀) j
    have hrepr := (hA.isHermitian.eigenvectorBasis).sum_repr' x
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (Subsingleton.elim j i₀) hj)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hrepr
    rw [← hrepr, map_smul, hspec, smul_comm]
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀)
  set θ : ℝ := (1 - a) / (1 + a)
  have hθ_abs : |θ| < 1 := abs_lt.mpr
    ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have hstep : ∀ (m v : EuclideanSpace ℝ ι), ‖v‖ < (1 + a) * r →
      cTilde (m - θ • v) + cTilde (m + θ • v) ≤ cTilde (m - v) + cTilde (m + v) := by
    intro m v hv
    let x₁ := x₀ - (1 + a)⁻¹ • v; let x₂ := x₀ + (1 + a)⁻¹ • v
    have hdist : ‖(1 + a)⁻¹ • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rwa [inv_mul_lt_iff₀ (by linarith : (0 : ℝ) < 1 + a)]
    have hx₁ : x₁ ∈ U := hball (by simp [x₁, Metric.mem_ball, hdist])
    have hx₂ : x₂ ∈ U := hball (by simp [x₂, Metric.mem_ball, hdist])
    have hpoint : B_A ⊆ {b : EuclideanSpace ℝ ι |
        cTilde (((1 - a) • x₀ - b) - θ • v) + cTilde (((1 - a) • x₀ - b) + θ • v) ≤
        cTilde (((1 - a) • x₀ - b) - v) + cTilde (((1 - a) • x₀ - b) + v)} := by
      intro b hb
      have h2 := (hCM b hb).add_le_add_swap ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
      have h1a : (1 + a) ≠ 0 := by linarith
      have heq1 : x₁ - affineMap A b x₁ = ((1 - a) • x₀ - b) - θ • v := by
        simp only [affineMap_apply, hA_smul, x₁, θ]; ext j
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a]; ring
      have heq2 : x₂ - affineMap A b x₂ = ((1 - a) • x₀ - b) + θ • v := by
        simp only [affineMap_apply, hA_smul, x₂, θ]; ext j
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a]; ring
      have heq3 : x₁ - affineMap A b x₂ = ((1 - a) • x₀ - b) - v := by
        simp only [affineMap_apply, hA_smul, x₁, x₂]; ext j
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a]; ring
      have heq4 : x₂ - affineMap A b x₁ = ((1 - a) • x₀ - b) + v := by
        simp only [affineMap_apply, hA_smul, x₁, x₂]; ext j
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1a]; ring
      change cTilde (((1 - a) • x₀ - b) - θ • v) + cTilde (((1 - a) • x₀ - b) + θ • v) ≤
        cTilde (((1 - a) • x₀ - b) - v) + cTilde (((1 - a) • x₀ - b) + v)
      simpa only [heq1, heq2, heq3, heq4] using h2
    let b₀ : EuclideanSpace ℝ ι := (1 - a) • x₀ - m
    have hclosed : IsClosed {b : EuclideanSpace ℝ ι |
        cTilde (((1 - a) • x₀ - b) - θ • v) + cTilde (((1 - a) • x₀ - b) + θ • v) ≤
        cTilde (((1 - a) • x₀ - b) - v) + cTilde (((1 - a) • x₀ - b) + v)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hb₀_mem : b₀ ∈ closure B_A := by rw [hB_dense.closure_eq]; exact Set.mem_univ b₀
    simpa only [Set.mem_ofPred_eq, show (1 - a) • x₀ - b₀ = m by simp [b₀]] using
      closure_minimal hpoint hclosed hb₀_mem
  have hsingle_smul : ∀ u : ℝ, EuclideanSpace.single i₀ u = u • EuclideanSpace.single i₀ (1 : ℝ) :=
    fun u ↦ by ext j; simp
  have hf_cont : Continuous (fun u : ℝ ↦
      cTilde (Q.toEuclideanLin (EuclideanSpace.single i₀ u))) := by
    have h1 : Continuous (fun u : ℝ ↦ EuclideanSpace.single i₀ u) := by
      rw [show (fun u : ℝ ↦ EuclideanSpace.single i₀ u) =
        fun u ↦ u • EuclideanSpace.single i₀ (1 : ℝ) from funext hsingle_smul]; fun_prop
    exact hcTilde_cont.comp (Q.toEuclideanLin.toContinuousLinearMap.continuous.comp h1)
  refine convexOn_univ_of_local_midpoint_convex hf_cont (by positivity : 0 < (1 + a) * r) ?_
  intro m q hq_pos hq_lt
  let vm := Q.toEuclideanLin (EuclideanSpace.single i₀ m)
  let vq := Q.toEuclideanLin (EuclideanSpace.single i₀ q)
  have hvq_norm : ‖vq‖ < (1 + a) * r := by
    dsimp only [vq]; rw [hsingle_smul q, map_smul, hQ_eig, norm_smul, Real.norm_eq_abs,
      (hA.isHermitian.eigenvectorBasis.orthonormal).1 i₀, mul_one, abs_of_pos hq_pos]; exact hq_lt
  have hiter : ∀ k : ℕ, cTilde (vm - (θ ^ k) • vq) + cTilde (vm + (θ ^ k) • vq) ≤
      cTilde (vm - vq) + cTilde (vm + vq) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnorm_k : ‖(θ ^ k) • vq‖ < (1 + a) * r := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc |θ| ^ k * ‖vq‖ ≤ 1 * ‖vq‖ := by gcongr; exact pow_le_one₀ (abs_nonneg _) hθ_abs.le
          _ < (1 + a) * r := by simpa using hvq_norm
      have hnext := hstep vm ((θ ^ k) • vq) hnorm_k
      rw [smul_smul, ← pow_succ'] at hnext; exact hnext.trans ih
  have hlim_zero : Tendsto (fun k : ℕ ↦ (θ ^ k) • vq) atTop (𝓝 (0 : EuclideanSpace ℝ ι)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hθ_abs).smul_const vq
  have hlim : Tendsto (fun k : ℕ ↦ cTilde (vm - (θ ^ k) • vq) + cTilde (vm + (θ ^ k) • vq))
      atTop (𝓝 (cTilde vm + cTilde vm)) :=
    (hcTilde_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub hlim_zero)).add
      (hcTilde_cont.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hlim_zero))
  have h2le := le_of_tendsto hlim (Filter.Eventually.of_forall hiter)
  rw [show vm - vq = Q.toEuclideanLin (EuclideanSpace.single i₀ (m - q)) by
        rw [← map_sub]; congr 1; ext j; simp; split_ifs <;> ring,
      show vm + vq = Q.toEuclideanLin (EuclideanSpace.single i₀ (m + q)) by
        rw [← map_add]; congr 1; ext j; simp; split_ifs <;> ring] at h2le
  change 2 * cTilde vm ≤ cTilde (Q.toEuclideanLin (EuclideanSpace.single i₀ (m - q))) +
    cTilde (Q.toEuclideanLin (EuclideanSpace.single i₀ (m + q)))
  linarith

/-- Core bridge from the globalized second-order Hessian conditions on `Sᶜ` (plus 1D convexity when
`card ι = 1`) to separability in the eigenbasis `Q = hA.isHermitian.eigenvectorUnitary`, global
convexity of every component `c_i` and of `c̃`, and global `C²` regularity when `2 ≤ card ι`. -/
private lemma separable_convex_of_hessian_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Set (EuclideanSpace ℝ ι)} (hS_fin : S.Finite)
    {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA_inj : Function.Injective hA.isHermitian.eigenvalues)
    (hHess : ∀ z ∈ Sᶜ,
      let H := fderiv ℝ (fderiv ℝ cTilde) z
      let LA := A.toEuclideanLin.toContinuousLinearMap
      (∀ v w, H (LA v) w = H v (LA w)) ∧ (∀ v, 0 ≤ H (LA v) v))
    (h1D : Fintype.card ι = 1 → ∀ i : ι,
      ConvexOn ℝ Set.univ (fun u : ℝ ↦
        cTilde ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ).toEuclideanLin
          (EuclideanSpace.single i u)))) :
    ∃ c : ι → ℝ → ℝ,
      (∀ z : EuclideanSpace ℝ ι, cTilde z =
        ∑ i, c i (((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.toEuclideanLin z).ofLp i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (c i)) ∧ ConvexOn ℝ Set.univ cTilde ∧
      (2 ≤ Fintype.card ι → ∀ i, ContDiff ℝ 2 (c i)) := by
  set Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) with hQ_def
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hQQT : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hQ_eig : ∀ j : ι, Q.toEuclideanLin (EuclideanSpace.single j 1) =
      hA.isHermitian.eigenvectorBasis j := fun j ↦ by
    ext k; rw [toEuclideanLin_ofLp, show (EuclideanSpace.single j (1 : ℝ)).ofLp =
      Pi.single j (1 : ℝ) by ext m; simp [Pi.single_apply]]
    exact congrFun (hA.isHermitian.eigenvectorUnitary_mulVec j) k
  have hA_eig : ∀ j : ι, A.toEuclideanLin (hA.isHermitian.eigenvectorBasis j) =
      hA.isHermitian.eigenvalues j • hA.isHermitian.eigenvectorBasis j := fun j ↦ by
    ext k; rw [toEuclideanLin_ofLp]; exact congrFun (hA.isHermitian.mulVec_eigenvectorBasis j) k
  set LQ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Q.toEuclideanLin.toContinuousLinearMap
  set cHat : EuclideanSpace ℝ ι → ℝ := fun t ↦ cTilde (LQ t)
  set SQ : Set (EuclideanSpace ℝ ι) := LQ ⁻¹' S
  have hLQ_inj : Function.Injective LQ := fun x y hxy ↦ by
    simpa only [LQ, LinearMap.coe_toContinuousLinearMap', ← toEuclideanLin_mul_apply, hQTQ,
      toEuclideanLin_one_apply] using congrArg Qᵀ.toEuclideanLin hxy
  have hSQ_fin : SQ.Finite := hS_fin.preimage hLQ_inj.injOn
  have hSQc_open : IsOpen SQᶜ := hSQ_fin.isClosed.isOpen_compl
  have hcHat_cont : Continuous cHat := hcTilde_cont.comp LQ.continuous
  have hcHat_c2 : ContDiffOn ℝ 2 cHat SQᶜ := hcTilde_c2.comp LQ.contDiff.contDiffOn fun _ ht ↦ ht
  have hray_deriv : ∀ (w : EuclideanSpace ℝ ι) (k : ι) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ w + EuclideanSpace.single k s) (EuclideanSpace.single k 1) t :=
    fun w k t ↦ by
      rw [show (fun s : ℝ ↦ w + EuclideanSpace.single k s) =
        fun s ↦ w + s • EuclideanSpace.single k (1 : ℝ) by funext s; ext m; simp]
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add w
  have hcHat_hess : ∀ t ∈ SQᶜ, ∀ i j : ι,
      fderiv ℝ (fderiv ℝ cHat) t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ cTilde) (LQ t)
          (hA.isHermitian.eigenvectorBasis i) (hA.isHermitian.eigenvectorBasis j) := by
    intro t ht i j
    have hSc_open : IsOpen Sᶜ := hS_fin.isClosed.isOpen_compl
    have hcHat_fd_eq : ∀ᶠ s in 𝓝 t, fderiv ℝ cHat s = (fderiv ℝ cTilde (LQ s)).comp LQ := by
      filter_upwards [hSQc_open.mem_nhds ht] with s hs
      exact (((hcTilde_c2.contDiffAt (hSc_open.mem_nhds hs)).differentiableAt
        (by norm_num)).hasFDerivAt.comp s LQ.hasFDerivAt).fderiv
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ cTilde) (LQ t) :=
      ((hcTilde_c2.contDiffAt (hSc_open.mem_nhds ht)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hcomp_fd := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
        ℝ).flip LQ).hasFDerivAt.comp t (hfd2.hasFDerivAt.comp t LQ.hasFDerivAt)
    rw [(hcomp_fd.congr_of_eventuallyEq hcHat_fd_eq).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    change fderiv ℝ (fderiv ℝ cTilde) (LQ t)
      (Q.toEuclideanLin (EuclideanSpace.single i 1))
      (Q.toEuclideanLin (EuclideanSpace.single j 1)) = _
    rw [hQ_eig i, hQ_eig j]
  have hmixed_zero : ∀ t ∈ SQᶜ, ∀ i j : ι, i ≠ j →
      fderiv ℝ (fderiv ℝ cHat) t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
    intro t ht i j hij; rw [hcHat_hess t ht i j]
    have hcomm := (hHess (LQ t) ht).1 (hA.isHermitian.eigenvectorBasis i)
      (hA.isHermitian.eigenvectorBasis j)
    simp only [LinearMap.coe_toContinuousLinearMap', hA_eig, map_smul, smul_apply,
      smul_eq_mul] at hcomm
    have hne : hA.isHermitian.eigenvalues i - hA.isHermitian.eigenvalues j ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hij (hA_inj heq)
    exact (mul_eq_zero.mp (show (hA.isHermitian.eigenvalues i - hA.isHermitian.eigenvalues j) *
      fderiv ℝ (fderiv ℝ cTilde) (LQ t) (hA.isHermitian.eigenvectorBasis i)
        (hA.isHermitian.eigenvectorBasis j) = 0 by linarith)).resolve_left hne
  have hdiag_nonneg : ∀ t ∈ SQᶜ, ∀ i : ι,
      0 ≤ fderiv ℝ (fderiv ℝ cHat) t (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro t ht i; rw [hcHat_hess t ht i i]
    have hpsd := (hHess (LQ t) ht).2 (hA.isHermitian.eigenvectorBasis i)
    simp only [LinearMap.coe_toContinuousLinearMap', hA_eig, map_smul, smul_apply,
      smul_eq_mul] at hpsd
    exact nonneg_of_mul_nonneg_right hpsd (hA.eigenvalues_pos i)
  have hrect : ∀ (i j : ι), i ≠ j → ∀ (w : EuclideanSpace ℝ ι) (a b c d : ℝ),
      cHat (w + EuclideanSpace.single i b + EuclideanSpace.single j d) -
      cHat (w + EuclideanSpace.single i a + EuclideanSpace.single j d) -
      cHat (w + EuclideanSpace.single i b + EuclideanSpace.single j c) +
      cHat (w + EuclideanSpace.single i a + EuclideanSpace.single j c) = 0 := by
    intro i j hij w
    let emb : ℝ × ℝ → EuclideanSpace ℝ ι := fun p ↦
      w + EuclideanSpace.single i p.1 + EuclideanSpace.single j p.2
    have hemb_cont : Continuous emb := by
      rw [show emb = fun p ↦ w + p.1 • EuclideanSpace.single i (1 : ℝ) +
        p.2 • EuclideanSpace.single j (1 : ℝ) by funext p; ext k; simp [emb]]; fun_prop
    have hemb_inj : Function.Injective emb := fun p q hpq ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hpq
      have h2 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hpq
      simp only [emb, PiLp.add_apply, euclideanSpace_single_apply, hij, hij.symm, ↓reduceIte,
        add_zero] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    refine rectDiff_eq_zero_of_finite_exceptional (hcHat_cont.comp hemb_cont)
      (hSQ_fin.preimage hemb_inj.injOn).toFinset ?_
    intro a b c d hab hcd hdisj
    have hrect_mem : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, emb (u, v) ∈ SQᶜ := fun u hu v hv hm ↦
      hdisj (u, v) ((Set.Finite.mem_toFinset _).mpr hm) ⟨hu, hv⟩
    let g : ℝ → ℝ := fun u ↦ cHat (emb (u, d)) - cHat (emb (u, c))
    have hg_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt g 0 u := by
      intro u hu
      have hline_deriv : ∀ v ∈ Set.Icc c d,
          HasDerivAt (fun s ↦ cHat (emb (s, v)))
            (fderiv ℝ cHat (emb (u, v)) (EuclideanSpace.single i 1)) u := fun v hv ↦ by
        have hfd : HasFDerivAt cHat (fderiv ℝ cHat (emb (u, v))) (emb (u, v)) :=
          ((hcHat_c2.contDiffAt (hSQc_open.mem_nhds (hrect_mem u hu v hv))).differentiableAt
            (by norm_num)).hasFDerivAt
        have hray : HasDerivAt (fun s : ℝ ↦ emb (s, v)) (EuclideanSpace.single i 1) u := by
          rw [show (fun s : ℝ ↦ emb (s, v)) = fun s ↦ (w + EuclideanSpace.single j v) +
            EuclideanSpace.single i s by funext s; simp only [emb]; abel]
          exact hray_deriv _ i u
        change HasDerivAt (cHat ∘ fun s ↦ emb (s, v)) _ u
        exact hfd.comp_hasDerivAt u hray
      let h : ℝ → ℝ := fun v ↦ fderiv ℝ cHat (emb (u, v)) (EuclideanSpace.single i 1)
      have hh_deriv : ∀ v ∈ Set.Icc c d, HasDerivAt h 0 v := fun v hv ↦ by
        have hfd2 := (((hcHat_c2.contDiffAt (hSQc_open.mem_nhds (hrect_mem u hu v hv))).fderiv_right
          (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
        have h2 := (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt v
          (hfd2.comp_hasDerivAt v (hray_deriv (w + EuclideanSpace.single i u) j v))
        have h0 : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
            (fderiv ℝ (fderiv ℝ cHat) (emb (u, v)) (EuclideanSpace.single j 1)) = 0 :=
          hmixed_zero (emb (u, v)) (hrect_mem u hu v hv) j i hij.symm
        rw [h0] at h2; exact h2
      have hhd_eq : h d = h c := by
        rcases eq_or_lt_of_le hcd with rfl | hlt
        · rfl
        · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hlt
            (fun v hv ↦ (hh_deriv v hv).continuousAt.continuousWithinAt)
            (fun v hv ↦ hh_deriv v (Set.Ioo_subset_Icc_self hv))
          have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
          linarith
      have hsub := (hline_deriv d ⟨hcd, le_rfl⟩).sub (hline_deriv c ⟨le_rfl, hcd⟩)
      rw [show fderiv ℝ cHat (emb (u, d)) (EuclideanSpace.single i 1) -
        fderiv ℝ cHat (emb (u, c)) (EuclideanSpace.single i 1) = 0 from sub_eq_zero.mpr hhd_eq]
        at hsub
      exact hsub
    rcases eq_or_lt_of_le hab with rfl | hlt
    · ring
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
        (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ hg_deriv u (Set.Ioo_subset_Icc_self hu))
      have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      dsimp only [g, Function.comp_apply] at hsub ⊢; linarith
  let c : ι → ℝ → ℝ := fun i u ↦
    cHat (EuclideanSpace.single i u) -
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * cHat 0
  have hcHat_sep : ∀ t : EuclideanSpace ℝ ι, cHat t = ∑ i, c i (t.ofLp i) :=
    separable_of_mixed_rect_zero hrect
  have hcTilde_sep : ∀ z : EuclideanSpace ℝ ι,
      cTilde z = ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i) := fun z ↦ by
    have hz_eq : LQ (Qᵀ.toEuclideanLin z) = z := by
      simp only [LQ, LinearMap.coe_toContinuousLinearMap', ← toEuclideanLin_mul_apply, hQQT,
        toEuclideanLin_one_apply]
    simpa only [cHat, hz_eq] using hcHat_sep (Qᵀ.toEuclideanLin z)
  have hc_c2_of_ge2 : 2 ≤ Fintype.card ι → ∀ i : ι, ContDiff ℝ 2 (c i) ∧
      ∀ u : ℝ, 0 ≤ deriv (deriv (c i)) u := by
    intro hcard2 i
    obtain ⟨j, hji⟩ : ∃ j : ι, j ≠ i := by
      by_contra hall; push Not at hall
      have hsub : Subsingleton ι := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      exact absurd (Fintype.card_le_one_iff_subsingleton.mpr hsub) (by omega)
    obtain ⟨r₀, hr₀⟩ := (Set.infinite_univ.sdiff (hSQ_fin.image
      (fun s : EuclideanSpace ℝ ι ↦ s.ofLp j))).nonempty
    let w : EuclideanSpace ℝ ι := EuclideanSpace.single j r₀
    let slice : ℝ → EuclideanSpace ℝ ι := fun u ↦ w + EuclideanSpace.single i u
    have hslice_mem : ∀ u : ℝ, slice u ∈ SQᶜ := fun u hm ↦ hr₀.2
      ⟨slice u, hm, by simp [slice, w, hji.symm]⟩
    have hslice_cd : ContDiff ℝ 2 slice := by
      rw [show slice = fun u ↦ w + u • EuclideanSpace.single i (1 : ℝ) by
        funext u; ext k; simp [slice]]
      fun_prop
    have hcomp_cd : ContDiff ℝ 2 (cHat ∘ slice) := contDiff_iff_contDiffAt.mpr fun u ↦
      (hcHat_c2.contDiffAt (hSQc_open.mem_nhds (hslice_mem u))).comp u hslice_cd.contDiffAt
    set K : ℝ := ∑ k ∈ Finset.univ.erase i, c k (w.ofLp k)
    have hci_eq : c i = fun u ↦ (cHat ∘ slice) u - K := funext fun u ↦ by
      have h1 := hcHat_sep (slice u)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have hi_c : (slice u).ofLp i = u := by simp [slice, w, hji]
      have hk_c : ∀ k ∈ Finset.univ.erase i, (slice u).ofLp k = w.ofLp k := fun k hk ↦ by
        simp [slice, Finset.ne_of_mem_erase hk]
      rw [hi_c, Finset.sum_congr rfl fun k hk ↦ by rw [hk_c k hk]] at h1
      change c i u = cHat (slice u) - K; linarith
    refine ⟨by rw [hci_eq]; exact hcomp_cd.sub contDiff_const, fun u ↦ ?_⟩
    have hderiv1 : deriv (c i) = fun t ↦ fderiv ℝ cHat (slice t) (EuclideanSpace.single i 1) := by
      funext t
      have hfd : HasFDerivAt cHat (fderiv ℝ cHat (slice t)) (slice t) :=
        ((hcHat_c2.contDiffAt (hSQc_open.mem_nhds (hslice_mem t))).differentiableAt
          (by norm_num)).hasFDerivAt
      have hcomp : HasDerivAt (cHat ∘ slice)
          (fderiv ℝ cHat (slice t) (EuclideanSpace.single i 1)) t :=
        hfd.comp_hasDerivAt t (hray_deriv w i t)
      have hsub : HasDerivAt (fun s ↦ (cHat ∘ slice) s - K)
          (fderiv ℝ cHat (slice t) (EuclideanSpace.single i 1)) t := by
        simpa using hcomp.sub_const K
      rw [hci_eq]; exact hsub.deriv
    have hfd2 := (((hcHat_c2.contDiffAt (hSQc_open.mem_nhds (hslice_mem u))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt u
      (hfd2.comp_hasDerivAt u (hray_deriv w i u))
    rw [hderiv1]
    have h2_eq : deriv (fun t ↦ fderiv ℝ cHat (slice t) (EuclideanSpace.single i 1)) u =
        fderiv ℝ (fderiv ℝ cHat) (slice u) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := h2.deriv
    rw [h2_eq]; exact hdiag_nonneg (slice u) (hslice_mem u) i
  have hc_conv : ∀ i : ι, ConvexOn ℝ Set.univ (c i) := fun i ↦ by
    by_cases h2 : 2 ≤ Fintype.card ι
    · obtain ⟨hci_cd, hci_d2⟩ := hc_c2_of_ge2 h2 i
      have hcd_d1 : ContDiff ℝ 1 (deriv (c i)) :=
        (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hci_cd |>.2.2
      exact convexOn_univ_of_deriv2_nonneg (hci_cd.differentiable (by norm_num))
        (hcd_d1.differentiable (by norm_num))
        fun u ↦ by simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
          id_eq] using hci_d2 u
    · have h1 : Fintype.card ι = 1 := by have := Fintype.card_pos (α := ι); omega
      rw [show c i = fun u ↦ cTilde (Q.toEuclideanLin (EuclideanSpace.single i u)) by
        funext u; simp [c, cHat, LQ, h1]]
      exact h1D h1 i
  have hcTilde_conv : ConvexOn ℝ Set.univ cTilde := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [hcTilde_sep (a • x + b • y), hcTilde_sep x, hcTilde_sep y,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (Qᵀ.toEuclideanLin (a • x + b • y)).ofLp i =
      a * (Qᵀ.toEuclideanLin x).ofLp i + b * (Qᵀ.toEuclideanLin y).ofLp i by
        simp [map_add, map_smul]]
    exact (hc_conv i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  exact ⟨c, hcTilde_sep, hc_conv, hcTilde_conv, fun h2 i ↦ (hc_c2_of_ge2 h2 i).1⟩

/-- **Theorem 5.4(i) (Necessity)**: if `c(x, y) = c̃(x - y)` with `c̃ ∈ C(E) ∩ C²(Sᶜ)` (`S` finite),
`A` is SPD with mutually distinct eigenvalues, and `T_{A, b}` is a bounded-below optimal transport
map with finite optimal cost for every translation `b ∈ E`, then `c̃` is globally convex and
separable in the eigenbasis `Q = hA.isHermitian.eigenvectorUnitary`, i.e.
`c̃(z) = ∑ i, c_i ((Qᵀ z)_i)` with each `c_i` convex, and when `2 ≤ card ι` each `c_i` is globally
`C²`. -/
theorem affine_optimal_cost_separable_convex {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA_inj : Function.Injective hA.isHermitian.eigenvalues)
    (hfin : ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b)) :
    let Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    ∃ c : ι → ℝ → ℝ,
      (∀ z : EuclideanSpace ℝ ι, cTilde z = ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (c i)) ∧
      ConvexOn ℝ Set.univ cTilde ∧
      (2 ≤ Fintype.card ι → ∀ i, ContDiff ℝ 2 (c i)) := by
  have hHess := hessian_comm_and_posSemidef_of_full_translations hU_open hU_ne hμ_pos hS_fin
    hcTilde_cont hcTilde_c2 hfin hopt
  refine separable_convex_of_hessian_cond hS_fin hcTilde_cont hcTilde_c2 hA hA_inj hHess ?_
  intro hcard1 i₀
  have hc_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) := hcTilde_cont.comp (continuous_fst.sub continuous_snd)
  refine convexOn_univ_of_dense_cm_oneD hcard1 hU_open hU_ne dense_univ hcTilde_cont hA ?_ i₀
  intro b _; obtain ⟨h, hlt⟩ := hfin b
  exact isCyclicallyMonotone_graph_on_open_of_isBddBelowOptimalTransportMap
    hU_open hμ_pos hc_cont (by rw [affineMap_def]; fun_prop) h hlt (hopt b)

/-- **Remark 5.6 (Dense Translations)**: the necessity conclusion of Theorem 5.4(i) continues to
hold when optimality is assumed only on a **dense** set of translations `B_A ⊆ E`, provided `1` is
not an eigenvalue of `A` (`(1 - A).det ≠ 0`). -/
theorem affine_optimal_cost_separable_convex_of_dense_translations
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S B_A : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA_inj : Function.Injective hA.isHermitian.eigenvalues)
    (hdet : (1 - A).det ≠ 0) (hB_dense : Dense B_A)
    (hfin : ∀ b ∈ B_A,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b ∈ B_A,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b)) :
    let Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    ∃ c : ι → ℝ → ℝ,
      (∀ z : EuclideanSpace ℝ ι, cTilde z = ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (c i)) ∧
      ConvexOn ℝ Set.univ cTilde ∧
      (2 ≤ Fintype.card ι → ∀ i, ContDiff ℝ 2 (c i)) := by
  have hHess := hessian_comm_and_posSemidef_of_dense_translations hU_open hU_ne hμ_pos hS_fin
    hcTilde_cont hcTilde_c2 hdet hB_dense hfin hopt
  refine separable_convex_of_hessian_cond hS_fin hcTilde_cont hcTilde_c2 hA hA_inj hHess ?_
  intro hcard1 i₀
  have hc_cont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) := hcTilde_cont.comp (continuous_fst.sub continuous_snd)
  refine convexOn_univ_of_dense_cm_oneD hcard1 hU_open hU_ne hB_dense hcTilde_cont hA ?_ i₀
  intro b hb; obtain ⟨h, hlt⟩ := hfin b hb
  exact isCyclicallyMonotone_graph_on_open_of_isBddBelowOptimalTransportMap
    hU_open hμ_pos hc_cont (by rw [affineMap_def]; fun_prop) h hlt (hopt b hb)

/-- **Remark 5.5 (Regularity Improvement for `n ≥ 2`)**: under the hypotheses of Theorem 5.4(i)
with `2 ≤ Fintype.card ι`, every isolated singularity in the finite set `S` is removable, so `c̃`
is globally `C²` on the entire space `EuclideanSpace ℝ ι`. -/
theorem affine_optimal_cost_contDiff_two_of_two_le_card
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hcard2 : 2 ≤ Fintype.card ι)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA_inj : Function.Injective hA.isHermitian.eigenvalues)
    (hfin : ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b)) :
    ContDiff ℝ 2 cTilde := by
  obtain ⟨c, hsep, _, _, hc2⟩ := affine_optimal_cost_separable_convex hU_open hU_ne hμ_pos hS_fin
    hcTilde_cont hcTilde_c2 hA hA_inj hfin hopt
  set Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  rw [show cTilde = fun z ↦ ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i) from funext hsep]
  refine ContDiff.sum fun i _ ↦ (hc2 hcard2 i).comp ?_
  let hproj : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp Qᵀ.toEuclideanLin.toContinuousLinearMap
  change ContDiff ℝ 2 hproj
  exact hproj.contDiff

end SeparabilityAndRegularity

end Papers.arxiv_2606_26482

end
