module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Qing He, Wei Cai, "Weak Adversarial
   Neural Pushforward Method for the McKean-Vlasov / Mean-Field Fokker-Planck Equation",
   arXiv:2603.16186, https://arxiv.org/abs/2603.16186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16186.Defs
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Analysis.Calculus.VectorCalculus.Identities
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Probability.Moments.Covariance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Foundations for the McKean-Vlasov Weak Adversarial Neural Pushforward Method

Core differential calculus identities, McKean-Vlasov drift and aggregation-diffusion identities,
quadratic and separable interaction kernel reductions, stationary and space-time plane-wave
calculus, time-parameterized pushforward laws, and the symmetric two-point distribution for the
Weak Adversarial Neural Pushforward Method (WANPM) of He and Cai (`arXiv:2603.16186`).

## Main results

* Differential calculus & quadratic kernels: `sum_inner_basis_mul_eq_inner`,
  `laplacian_eq_sum_secondPartialDeriv`, `divergence_gradient_eq_laplacian`,
  `divergence_sub_const_eq`, `gradient_quadPotential`, `gradient_quadKernel`,
  `gradient_quadKernel_sub`.
* McKean-Vlasov operators & empirical measures: `interactionForce_zero_measure`,
  `gradient_convolution_eq_interactionForce`, `gradient_convolution_quadKernel_eq`,
  `isProbabilityMeasure_densityMeasure`, `integral_densityMeasure`, `integrable_densityMeasure_iff`,
  `fokkerPlanckRhs_eq_aggregationDiffusionRhs`, `integral_empiricalMeasure`,
  `empiricalFiniteMeasure_comp_eq_map`, `interactionForce_empiricalMeasure`,
  `mckeanVlasovDrift_empiricalMeasure`.
* Reductions, plane waves, pushforward & two-point law: `meanPosition_zero`,
  `quadratic_interaction_integral`, `quadratic_interaction_integral_density`,
  `linear_mckeanVlasov_drift`, `separable_interaction_integral`, `gradient_separable_kernel`,
  `separable_kernel_interaction_integral`, `separable_kernel_empiricalMeasure`,
  `gradient_planeWave`, `laplacian_planeWave`, `hasDerivAt_spaceTimePlaneWave_time`,
  `gradient_spaceTimePlaneWave`, `laplacian_spaceTimePlaneWave`, `timePushforward_zero`,
  `map_timePushforward_zero`, `timePushforwardMeasure_zero`,
  `isProbabilityMeasure_timePushforwardMeasure`, `integral_timePushforwardMeasure`,
  `isProbabilityMeasure_twoPointMeasure`, `integral_twoPointMeasure`,
  `integral_id_twoPointMeasure`, `variance_id_twoPointMeasure`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal ProbabilityTheory Laplacian Topology

namespace Papers.arxiv_2603_16186

/-! ### Euclidean differential calculus bridges and quadratic potentials -/

/-- Parseval-type inner product expansion in the standard basis of `EuclideanSpace ℝ (Fin n)`. -/
theorem sum_inner_basis_mul_eq_inner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
        ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  simp [PiLp.inner_apply, mul_comm]

/-- The canonical Mathlib Laplacian `Δ f x` agrees with the sum of second coordinate partial
derivatives when `fderiv ℝ f` is differentiable at `x`. -/
theorem laplacian_eq_sum_secondPartialDeriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x =
      ∑ i : Fin n,
        EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i f) x := by
  rw [← EuclideanSpace.laplacian_eq_innerProductSpace_laplacian hf, EuclideanSpace.laplacian_def]

/-- The divergence of the gradient equals the Laplacian at points where the gradient is
differentiable: `∇ · (∇u) = Δu`. -/
theorem divergence_gradient_eq_laplacian {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ (gradient u) x) :
    EuclideanSpace.divergence (gradient u) x = Δ u x := by
  have hgrad : fderiv ℝ u =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘
        gradient u := by
    ext y v
    simp [toDual_gradient]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x := by
    rw [hgrad]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.differentiableAt).comp x hu
  rw [EuclideanSpace.divergence_gradient hu,
    EuclideanSpace.laplacian_eq_innerProductSpace_laplacian hdiff]

/-- Gradient of the harmonic confinement potential: `∇V(x) = θ x`. -/
@[simp]
theorem gradient_quadPotential {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadPotential θ) x = θ • x := by
  have h : quadPotential θ = fun y : EuclideanSpace ℝ (Fin n) => θ / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    rw [quadPotential_def, add_zero]
  rw [h]
  exact TauCeti.gradient_mul_norm_sq_add θ 0 x

/-- Gradient of the quadratic interaction kernel: `∇W(z) = z`. -/
@[simp]
theorem gradient_quadKernel {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    gradient quadKernel z = z := by
  have h : quadKernel (n := n) = quadPotential (1 : ℝ) := by
    ext y
    rw [quadKernel_def, quadPotential_def]
  rw [h, gradient_quadPotential, one_smul]

/-- Gradient of the shifted quadratic interaction kernel `x ↦ W(x - y)` at `x`:
`∇ₓ W(x - y) = x - y`. -/
@[simp]
theorem gradient_quadKernel_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z => quadKernel (z - y)) x = x - y := by
  have h : (fun z : EuclideanSpace ℝ (Fin n) => quadKernel (z - y)) =
      (1 / 2 : ℝ) • fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2 := by
    ext z
    rw [quadKernel_def, Pi.smul_apply, smul_eq_mul]
  rw [h, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub]
  simp

/-- Divergence of the shifted identity vector field `x ↦ x - c` on `ℝⁿ` equals `n`. -/
theorem divergence_sub_const_eq {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.divergence (fun y => y - c) x = n := by
  have h : (fun y : EuclideanSpace ℝ (Fin n) => y - c) =
      fun y => (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y - (fun _ => c) y :=
    rfl
  rw [h, EuclideanSpace.divergence_sub differentiableAt_id (differentiableAt_const c),
    EuclideanSpace.divergence_id, EuclideanSpace.divergence_const, sub_zero]

/-! ### Aggregation-diffusion McKean-Vlasov operators and empirical measures -/

/-- The interaction force against the zero measure vanishes. -/
@[simp]
theorem interactionForce_zero_measure {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    interactionForce W (0 : Measure (EuclideanSpace ℝ (Fin n))) x = 0 := by
  rw [interactionForce_def]
  simp

private lemma lipschitzOnWith_sub_of_ae_fderiv_le {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : Differentiable ℝ W)
    {x y : EuclideanSpace ℝ (Fin n)} {ε C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ z ∂(volume.restrict (Metric.ball x ε)), ‖fderiv ℝ W (z - y)‖ ≤ C) :
    LipschitzOnWith (Real.nnabs C) (fun z => W (z - y)) (Metric.ball x ε) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z₀ hz₀ z₁ hz₁
  rw [Real.coe_nnabs, abs_of_nonneg hC, Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  set v : EuclideanSpace ℝ (Fin n) := z₁ - z₀
  set δ : ℝ := min (ε - dist z₀ x) (ε - dist z₁ x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr (Metric.mem_ball.mp hz₀))
    (sub_pos.mpr (Metric.mem_ball.mp hz₁))
  let N : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | z ∈ Metric.ball x ε ∧ ¬ ‖fderiv ℝ W (z - y)‖ ≤ C}
  have hN_meas : MeasurableSet N := measurableSet_ball.inter
    ((measurableSet_le ((measurable_fderiv ℝ W).comp
      (measurable_id.sub_const y)).norm measurable_const).compl)
  have hN_null : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_ball] at hae
    simpa only [N, not_imp] using ae_iff.mp hae
  have hstep : ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ‖W (z₁ + w - y) - W (z₀ + w - y)‖ ≤ C * ‖v‖ := by
    intro r hr hrδ
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μ₂ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Metric.ball 0 r)
    let P : ℝ → EuclideanSpace ℝ (Fin n) → Prop :=
      fun t w => ‖fderiv ℝ W (z₀ + w + t • v - y)‖ ≤ C
    have hP_meas : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) | P p.1 p.2} :=
      measurableSet_le (((measurable_fderiv ℝ W).comp (by fun_prop)).norm) measurable_const
    have hae_tw : ∀ᵐ t ∂μ₁, ∀ᵐ w ∂μ₂, P t w := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [ae_restrict_iff' measurableSet_ball]
      have htrans :
          volume ((fun w : EuclideanSpace ℝ (Fin n) => (z₀ + t • v) + w) ⁻¹' N) = 0 := by
        rw [Measure.measure_preimage_of_map_eq_self
          (Measure.IsAddLeftInvariant.map_add_left_eq_self (z₀ + t • v))
          (measurable_const_add (z₀ + t • v)).aemeasurable hN_meas.nullMeasurableSet, hN_null]
      have hae_N : ∀ᵐ w ∂volume, (z₀ + t • v) + w ∉ N :=
        ae_iff.mpr (by simpa [Set.preimage] using htrans)
      filter_upwards [hae_N] with w hw hwr
      by_contra hnot
      apply hw
      have hwr' : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hwr
      have hball_add : ∀ u : EuclideanSpace ℝ (Fin n), δ ≤ ε - dist u x →
          u + w ∈ Metric.ball x ε := fun u hu => by
        rw [Metric.mem_ball]
        have : dist (u + w) x ≤ dist u x + ‖w‖ := by
          simpa [dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            norm_add_le (u - x) w
        linarith
      have hsub : z₀ + w + t • v = (1 - t) • (z₀ + w) + t • (z₁ + w) := by
        simp only [v]; module
      have hcomm : z₀ + t • v + w = z₀ + w + t • v := by abel
      rw [Set.mem_ofPred_eq, hcomm]
      exact ⟨by
        rw [hsub]
        exact (convex_ball x ε) (hball_add z₀ (min_le_left _ _)) (hball_add z₁ (min_le_right _ _))
          (sub_nonneg.mpr ht.2) ht.1 (by ring), hnot⟩
    rw [Measure.ae_ae_comm hP_meas] at hae_tw
    have hpos : 0 < μ₂ (Metric.ball 0 r) := by
      rw [Measure.restrict_apply_self]; exact Metric.measure_ball_pos volume 0 hr
    have : (ae μ₂).NeBot := MeasureTheory.ae_neBot.mpr fun hbot => by simpa [hbot] using hpos.ne'
    obtain ⟨w, hwr, hwt⟩ := ((ae_restrict_mem measurableSet_ball).and hae_tw).exists
    refine ⟨w, hwr, ?_⟩
    let g : ℝ → ℝ := fun t => W (z₀ + w + t • v - y)
    let g' : ℝ → ℝ := fun t => fderiv ℝ W (z₀ + w + t • v - y) v
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
      (hW _).hasFDerivAt.comp_hasDerivAt t <| by
        simpa using ((((hasDerivAt_id t).smul_const v).const_add (z₀ + w)).sub_const y)
    have hwt_ioc : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 → ‖g' t‖ ≤ C * ‖v‖ := by
      rw [ae_restrict_iff' measurableSet_Icc] at hwt
      filter_upwards [hwt] with t ht htioc
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ht ⟨htioc.1.le, htioc.2⟩) (norm_nonneg v))
    have hg'_int : IntervalIntegrable g' volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine IntegrableOn.of_bound (by simp [Real.volume_Ioc])
        ((measurable_fderiv_apply_const ℝ W v).comp (by fun_prop)).aestronglyMeasurable.restrict
        (C * ‖v‖) (by rw [ae_restrict_iff' measurableSet_Ioc]; exact hwt_ioc)
    have hnorm_le : ‖∫ t in (0 : ℝ)..1, g' t‖ ≤ (C * ‖v‖) * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (by simpa [Set.uIoc_of_le zero_le_one] using hwt_ioc)
    have hnorm_sub : ‖g 1 - g 0‖ ≤ C * ‖v‖ := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t) hg'_int]
      simpa using hnorm_le
    have hg1 : g 1 = W (z₁ + w - y) := by simp only [g, v, one_smul]; congr 1; abel
    have hg0 : g 0 = W (z₀ + w - y) := by simp only [g, zero_smul, add_zero]
    rwa [hg1, hg0] at hnorm_sub
  choose w hw_ball hw_le using fun k : ℕ =>
    hstep (min δ (1 / ((k : ℝ) + 1))) (lt_min hδ (by positivity)) (min_le_left _ _)
  have hw_tendsto : Filter.Tendsto w Filter.atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1))
      (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    have hwk := hw_ball k
    rw [Metric.mem_ball, dist_zero_right] at hwk
    exact hwk.le.trans (min_le_right _ _)
  have hcont : Filter.Tendsto (fun k => ‖W (z₁ + w k - y) - W (z₀ + w k - y)‖) Filter.atTop
      (𝓝 ‖W (z₁ - y) - W (z₀ - y)‖) :=
    (((hW.continuous.tendsto _).comp
        (by simpa using (tendsto_const_nhds.add hw_tendsto).sub_const y)).sub
      ((hW.continuous.tendsto _).comp
        (by simpa using (tendsto_const_nhds.add hw_tendsto).sub_const y))).norm
  rw [Real.norm_eq_abs, abs_sub_comm, ← Real.norm_eq_abs,
    ← dist_eq_norm z₀ z₁, dist_comm, dist_eq_norm]
  exact le_of_tendsto hcont (Filter.Eventually.of_forall fun k => by simpa [v] using hw_le k)

private lemma sigmaFinite_restrict_iUnion_of_integrable {α ι : Type*} [MeasurableSpace α]
    [Countable ι] {μ : Measure α} (f : ι → α → ℝ) (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i, Integrable (f i) μ) :
    SigmaFinite (μ.restrict (⋃ i, {y | f i y ≠ 0})) := by
  let B : Set α := ⋃ i, {y | f i y ≠ 0}
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion fun i => hfm i (measurableSet_singleton 0).compl
  let S : Option (ι × ℕ) → Set α := fun
    | none => Bᶜ
    | some p => {y | 1 / ((p.2 : ℝ) + 1) ≤ ‖f p.1 y‖}
  refine Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range S) ?_ ?_
  · rintro _ ⟨o, rfl⟩
    cases o with
    | none =>
      dsimp only [S]
      rw [Measure.restrict_apply hB.compl, Set.compl_inter_self]
      simp
    | some p =>
      exact (Measure.restrict_apply_le _ _).trans_lt
        ((hf p.1).norm.measure_ge_lt_top (by positivity))
  · ext y
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    by_cases hy : y ∈ B
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hi)
      exact ⟨some (i, k), hk.le⟩
    · exact ⟨none, hy⟩

/-- Differentiation under the integral sign (`eq:drift`): for a differentiable kernel `W`
satisfying local integrability and dominated gradient bounds around `x`,
`∇_x ∫ W(x - y) dμ(y) = (∇W * μ)(x)`. -/
theorem gradient_convolution_eq_interactionForce {n : ℕ}
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (bound : EuclideanSpace ℝ (Fin n) → ℝ)
    (hW_diff : ∀ y, DifferentiableAt ℝ W (x - y))
    (hW_int : ∀ᶠ z in 𝓝 x, Integrable (fun y => W (z - y)) μ)
    (h_bound : ∀ᶠ z in 𝓝 x, ∀ᵐ y ∂μ, ‖gradient W (z - y)‖ ≤ bound y)
    (hbound_int : Integrable bound μ) :
    gradient (fun z => ∫ y, W (z - y) ∂μ) x = interactionForce W μ x := by
  have hW : Differentiable ℝ W := fun u => by simpa using hW_diff (x - u)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW_int.and h_bound)
  have hW_int_ball : ∀ z ∈ Metric.ball x ε, Integrable (fun y => W (z - y)) μ :=
    fun z hz => (hball hz).1
  have h_bound_ball : ∀ z ∈ Metric.ball x ε, ∀ᵐ y ∂μ, ‖gradient W (z - y)‖ ≤ bound y :=
    fun z hz => (hball hz).2
  let bound' : EuclideanSpace ℝ (Fin n) → ℝ := hbound_int.aestronglyMeasurable.mk bound
  have hbound_eq : bound =ᵐ[μ] bound' := hbound_int.aestronglyMeasurable.ae_eq_mk
  have hbound'_meas : Measurable bound' :=
    hbound_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hbound'_int : Integrable bound' μ := hbound_int.congr hbound_eq
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Metric.ball x ε)
  have : Countable D := hD_count.to_subtype
  let f : Option D → EuclideanSpace ℝ (Fin n) → ℝ := fun
    | none => bound'
    | some q => fun y => W (q.1 - y)
  have hf_meas : ∀ i, Measurable (f i) := fun i => by
    cases i with
    | none => exact hbound'_meas
    | some q => exact hW.continuous.measurable.comp (measurable_const.sub measurable_id)
  have hf_int : ∀ i, Integrable (f i) μ := fun i => by
    cases i with
    | none => exact hbound'_int
    | some q => exact hW_int_ball q.1 (hD_sub q.2)
  let B : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Option D, {y | f i y ≠ 0}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun i => hf_meas i (measurableSet_singleton 0).compl
  have h_sigma : SigmaFinite (μ.restrict B) :=
    sigmaFinite_restrict_iUnion_of_integrable f hf_meas hf_int
  have hae_B : ∀ᵐ y ∂(μ.restrict B),
      ∀ᵐ z ∂(volume.restrict (Metric.ball x ε)), ‖fderiv ℝ W (z - y)‖ ≤ bound' y := by
    have hP_meas : MeasurableSet
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          ‖fderiv ℝ W (p.1 - p.2)‖ ≤ bound' p.2} :=
      measurableSet_le ((measurable_fderiv ℝ W).comp (measurable_fst.sub measurable_snd)).norm
        (hbound'_meas.comp measurable_snd)
    rw [← Measure.ae_ae_comm hP_meas, ae_restrict_iff' measurableSet_ball]
    refine Filter.Eventually.of_forall fun z hz => ae_restrict_of_ae ?_
    filter_upwards [h_bound_ball z hz, hbound_eq] with y hy hyeq
    rw [← hyeq]
    simpa [← toDual_gradient, LinearIsometryEquiv.norm_map] using hy
  have hbound_nonneg : ∀ᵐ y ∂μ, 0 ≤ bound y := by
    filter_upwards [h_bound_ball x (Metric.mem_ball_self hε)] with y hy
    exact (norm_nonneg _).trans hy
  have hae_all : ∀ᵐ y ∂μ,
      ∀ᵐ z ∂(volume.restrict (Metric.ball x ε)), ‖fderiv ℝ W (z - y)‖ ≤ bound y := by
    filter_upwards [(ae_restrict_iff' hB_meas).mp hae_B, hbound_eq, hbound_nonneg]
      with y hyB hyeq hynonneg
    by_cases hy : y ∈ B
    · filter_upwards [hyB hy] with z hz; rwa [hyeq]
    · have hWq0 : ∀ q ∈ D, W (q - y) = 0 := fun q hq => by
        by_contra hne
        exact hy (Set.mem_iUnion.mpr ⟨some ⟨q, hq⟩, hne⟩)
      have hWz0 : ∀ z ∈ Metric.ball x ε, W (z - y) = 0 := fun z hz =>
        (isClosed_eq (hW.continuous.comp (continuous_id.sub continuous_const))
          continuous_const).closure_subset_iff.mpr hWq0 (hD_dense hz)
      refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
      have hderiv0 : fderiv ℝ (fun u => W (u - y)) z = 0 := by
        have heq : (fun u => W (u - y)) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Metric.ball x ε, Metric.isOpen_ball.mem_nhds hz, hWz0⟩
        rw [heq.fderiv_eq]; simp
      have hcomp : fderiv ℝ (fun u => W (u - y)) z = fderiv ℝ W (z - y) := by
        simpa [Function.comp_def] using
          ((hW (z - y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).fderiv
      rw [← hcomp, hderiv0, norm_zero]
      exact hynonneg
  have h_lip : ∀ᵐ y ∂μ,
      LipschitzOnWith (Real.nnabs (bound y)) (fun z => W (z - y)) (Metric.ball x ε) := by
    filter_upwards [hae_all, hbound_nonneg] with y hy hy0
    exact lipschitzOnWith_sub_of_ae_fderiv_le hW hy0 hy
  have hfderiv_int :
      HasFDerivAt (fun z => ∫ y, W (z - y) ∂μ) (∫ y, fderiv ℝ W (x - y) ∂μ) x :=
    (hasFDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds x hε)
      (hW_int.mono fun z hz => hz.aestronglyMeasurable) (hW_int_ball x (Metric.mem_ball_self hε))
      ((measurable_fderiv ℝ W).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      h_lip hbound_int (Filter.Eventually.of_forall fun y => by
        simpa [Function.comp_def] using
          ((hW (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)))).2
  have hgrad_int : Integrable (fun y => gradient W (x - y)) μ :=
    hbound_int.mono' ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ W).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (h_bound_ball x (Metric.mem_ball_self hε))
  have hdual : ∫ y, fderiv ℝ W (x - y) ∂μ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (interactionForce W μ x) := by
    let T := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap
    change ∫ y, fderiv ℝ W (x - y) ∂μ = T (interactionForce W μ x)
    rw [interactionForce_def, ← T.integral_comp_comm hgrad_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => toDual_gradient.symm)
  rw [hdual] at hfderiv_int
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv_int).gradient

/-- A nonnegative Lebesgue-integrable density with unit integral induces a probability
measure. -/
theorem isProbabilityMeasure_densityMeasure {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_int : ∫ y, ρ y = 1) :
    IsProbabilityMeasure (densityMeasure ρ) := by
  have hρ_ble : Integrable ρ volume := by
    by_contra h_not
    rw [integral_undef h_not] at hρ_int
    exact one_ne_zero hρ_int.symm
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_ble (.of_forall hρ_nonneg), hρ_int,
    ENNReal.ofReal_one]

/-- Integration against `densityMeasure ρ` for a nonnegative `AEMeasurable` density `ρ` agrees
with Lebesgue integration weighted by `ρ`. -/
theorem integral_densityMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_meas : AEMeasurable ρ volume)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ y, f y ∂(densityMeasure ρ) = ∫ y, ρ y • f y := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hρ_meas.ennreal_ofReal (.of_forall fun y => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ_nonneg y)]

/-- Integrability against `densityMeasure ρ` for a nonnegative `AEMeasurable` density `ρ` is
equivalent to Lebesgue integrability of `y ↦ ρ y • f y`. -/
theorem integrable_densityMeasure_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_meas : AEMeasurable ρ volume)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (f : EuclideanSpace ℝ (Fin n) → E) :
    Integrable f (densityMeasure ρ) ↔ Integrable (fun y => ρ y • f y) := by
  rw [densityMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    hρ_meas.ennreal_ofReal (.of_forall fun y => ENNReal.ofReal_lt_top) (g := f)]
  refine integrable_congr (.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ_nonneg y)]

/-- Equivalence of the McKean-Vlasov Fokker-Planck operator and the aggregation-diffusion
operator at a point where `ρ`, `∇V`, and `∇W * ρ` are differentiable. -/
theorem fokkerPlanckRhs_eq_aggregationDiffusionRhs {n : ℕ}
    (V W : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hρ : DifferentiableAt ℝ ρ x)
    (hV : DifferentiableAt ℝ (gradient V) x)
    (hW : DifferentiableAt ℝ (interactionForce W (densityMeasure ρ)) x) :
    fokkerPlanckRhs V W σ ρ x = aggregationDiffusionRhs V W σ ρ x := by
  have h1 : DifferentiableAt ℝ (fun y => ρ y • gradient V y) x := hρ.smul hV
  have h2 : DifferentiableAt ℝ (fun y => ρ y • interactionForce W (densityMeasure ρ) y) x :=
    hρ.smul hW
  have hfun : (fun y => ρ y • mckeanVlasovDrift V W (densityMeasure ρ) y) =
      fun y => -(((fun z => ρ z • gradient V z) y) +
        ((fun z => ρ z • interactionForce W (densityMeasure ρ) z) y)) := by
    ext y
    simp only [mckeanVlasovDrift_def, smul_sub, smul_neg]
    abel_nf
  rw [fokkerPlanckRhs_def, aggregationDiffusionRhs_def, hfun, EuclideanSpace.divergence_neg,
    EuclideanSpace.divergence_add h1 h2]
  ring

/-- Expectation of a function under `TauCeti.Probability.empiricalFiniteMeasure` equals the
finite sample average. -/
theorem integral_empiricalMeasure {N : ℕ} {α E : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin N → α) (f : α → E) :
    ∫ y, f y ∂(TauCeti.Probability.empiricalFiniteMeasure x : Measure α) =
      (1 / (N : ℝ)) • ∑ j : Fin N, f (x j) := by
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, one_div]

/-- Pushing forward the empirical finite measure along a measurable map `F` yields the empirical
finite measure of the pushed sample points `F (r m)`. -/
theorem empiricalFiniteMeasure_comp_eq_map {κ α β : Type*} [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] {F : α → β} (hF : Measurable F) (r : κ → α) :
    (TauCeti.Probability.empiricalFiniteMeasure (fun m => F (r m)) : Measure β) =
      (TauCeti.Probability.empiricalFiniteMeasure r : Measure α).map F := by
  rw [← MeasureTheory.FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure hF]
  rfl

/-- Interaction force induced by an empirical particle measure. -/
theorem interactionForce_empiricalMeasure {n N : ℕ}
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    interactionForce W
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) z =
      (1 / (N : ℝ)) • ∑ j : Fin N, gradient W (z - x j) := by
  rw [interactionForce_def, integral_empiricalMeasure]

/-- McKean-Vlasov drift induced by an empirical particle measure. -/
theorem mckeanVlasovDrift_empiricalMeasure {n N : ℕ}
    (V W : EuclideanSpace ℝ (Fin n) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    mckeanVlasovDrift V W
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) z =
      -gradient V z - (1 / (N : ℝ)) • ∑ j : Fin N, gradient W (z - x j) := by
  rw [mckeanVlasovDrift_def, interactionForce_empiricalMeasure]

/-! ### Quadratic interaction kernel reduction and separable kernels -/

/-- Mean position of the zero measure is zero. -/
@[simp]
theorem meanPosition_zero {n : ℕ} :
    meanPosition (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [meanPosition_def]
  simp

/-- Quadratic interaction kernel reduction: for a probability measure `μ` with finite first
moment, `(∇W * μ)(x) = x - m` where `W(z) = (1 / 2) ‖z‖²` and `m = ∫ y, y dμ`. -/
theorem quadratic_interaction_integral {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (x : EuclideanSpace ℝ (Fin n)) :
    interactionForce quadKernel μ x = x - meanPosition μ := by
  rw [interactionForce_def]
  simp_rw [gradient_quadKernel]
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin n) => y) μ := hμ
  rw [integral_sub (integrable_const x) hid, integral_const, probReal_univ, one_smul,
    meanPosition_def]

/-- Gradient under the integral sign for the quadratic interaction kernel `W(z) = (1 / 2) ‖z‖²`
with finite second moment: `∇_x ∫ W(x - y) dμ(y) = x - meanPosition μ`. -/
theorem gradient_convolution_quadKernel_eq {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun y => ‖y‖ ^ 2) μ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z => ∫ y, quadKernel (z - y) ∂μ) x = x - meanPosition μ := by
  have hμ1 : Integrable id μ := by
    refine ((integrable_const (1 : ℝ)).add hμ2).mono' aestronglyMeasurable_id
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, id_eq]
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hW_diff : ∀ y, DifferentiableAt ℝ quadKernel (x - y) := fun y => by
    have hq : quadKernel (n := n) = fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2 := by ext z; rw [quadKernel_def]
    rw [hq]
    exact ((differentiableAt_id (x := x - y)).norm_sq ℝ).const_mul (1 / 2 : ℝ)
  have hW_int : ∀ᶠ z in 𝓝 x, Integrable (fun y => quadKernel (z - y)) μ :=
    Filter.Eventually.of_forall fun z => by
      have hq : (fun y => quadKernel (z - y)) = fun y => (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
        ext y; rw [quadKernel_def]
      refine ((integrable_const (‖z‖ ^ 2)).add hμ2).mono'
        (Continuous.aestronglyMeasurable (by rw [hq]; fun_prop))
        (Filter.Eventually.of_forall fun y => ?_)
      rw [quadKernel_def, Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      have htri : ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
      have htri2 : ‖z - y‖ ^ 2 ≤ (‖z‖ + ‖y‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖z‖ - ‖y‖)]
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (‖x‖ + 1) + ‖y‖
  have hbound_int : Integrable bound μ := (integrable_const (‖x‖ + 1)).add hμ1.norm
  have h_bound : ∀ᶠ z in 𝓝 x, ∀ᵐ y ∂μ, ‖gradient quadKernel (z - y)‖ ≤ bound y := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with z hz
    refine Filter.Eventually.of_forall fun y => ?_
    rw [gradient_quadKernel]
    have hzx : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzx' : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
    linarith [norm_sub_le z y]
  rw [gradient_convolution_eq_interactionForce quadKernel μ x bound hW_diff hW_int h_bound
      hbound_int,
    quadratic_interaction_integral μ hμ1 x]

/-- Quadratic interaction kernel reduction in density form: for a nonnegative density `ρ`
integrating to `1` with finite first moment, `(∇W * ρ)(x) = x - m`. -/
theorem quadratic_interaction_integral_density {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_int : ∫ y, ρ y = 1) (hρ_mom : Integrable (fun y => ρ y • y))
    (x : EuclideanSpace ℝ (Fin n)) :
    interactionForce quadKernel (densityMeasure ρ) x = x - meanPosition (densityMeasure ρ) := by
  have hρ_ble : Integrable ρ volume := by
    by_contra h_not
    rw [integral_undef h_not] at hρ_int
    exact one_ne_zero hρ_int.symm
  have hprob : IsProbabilityMeasure (densityMeasure ρ) :=
    isProbabilityMeasure_densityMeasure hρ_nonneg hρ_int
  have hid : Integrable id (densityMeasure ρ) :=
    (integrable_densityMeasure_iff hρ_ble.aemeasurable hρ_nonneg id).2 hρ_mom
  exact quadratic_interaction_integral (densityMeasure ρ) hid x

/-- Linear drift reduction for harmonic confinement `V(x) = (θ / 2) ‖x‖²` and quadratic
interaction `W(z) = (1 / 2) ‖z‖²`: `b(x, μ) = -(θ + 1) x + m`. -/
theorem linear_mckeanVlasov_drift {n : ℕ} (θ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : EuclideanSpace ℝ (Fin n)) :
    mckeanVlasovDrift (quadPotential θ) quadKernel μ x =
      -(effectiveRate θ) • x + meanPosition μ := by
  rw [mckeanVlasovDrift_def, gradient_quadPotential,
    quadratic_interaction_integral μ hμ x, effectiveRate_def]
  module

/-- Separable kernel reduction: for a finite-rank separable interaction expansion, integrating
the spatial gradient against `μ` factors into scalar expectations times basis gradients. -/
theorem separable_interaction_integral {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ∀ r, Integrable (ψ r) μ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, ∑ r, ψ r y • gradient (φ r) x ∂μ =
      ∑ r, (∫ y, ψ r y ∂μ) • gradient (φ r) x := by
  rw [integral_finsetSum _ fun r _ => (hψ r).smul_const (gradient (φ r) x)]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact integral_smul_const (ψ r) (gradient (φ r) x)

/-- Gradient of a finite-rank separable kernel `x ↦ ∑ r, φ r x * ψ r y` with respect to `x`. -/
theorem gradient_separable_kernel {n : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (hφ : ∀ r, DifferentiableAt ℝ (φ r) x) :
    gradient (fun z => ∑ r, φ r z * ψ r y) x = ∑ r, ψ r y • gradient (φ r) x := by
  have hfun : (fun z => ∑ r, φ r z * ψ r y) = ∑ r, ψ r y • φ r := by
    ext z
    simp [Finset.sum_apply, mul_comm]
  rw [hfun]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp only [toDual_gradient, map_sum, map_smul]
  rw [fderiv_sum fun r _ => (hφ r).const_smul (ψ r y)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [fderiv_const_smul (hφ r)]

/-- Interaction integral for a kernel `W x y = ∑ r, φ r x * ψ r y` reduces to scalar
expectations of the factors `ψ r`. -/
theorem separable_kernel_interaction_integral {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hW : ∀ x y, W x y = ∑ r, φ r x * ψ r y)
    (hφ : ∀ r x, DifferentiableAt ℝ (φ r) x) (hψ : ∀ r, Integrable (ψ r) μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, gradient (fun z => W z y) x ∂μ =
      ∑ r, (∫ y, ψ r y ∂μ) • gradient (φ r) x := by
  simp_rw [hW, gradient_separable_kernel φ ψ x _ (fun r => hφ r x)]
  exact separable_interaction_integral μ φ ψ hψ x

/-- Empirical-measure evaluation of a separable interaction kernel (`Section 6`):
`∫ y, ∇_x W(z₀, y) dμ_N(y) = ∑ r, ((1 / N) ∑ j, ψ r (x j)) • ∇φ r (z₀)`. -/
theorem separable_kernel_empiricalMeasure {n N : ℕ} {ι : Type*} [Fintype ι]
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hW : ∀ x y, W x y = ∑ r, φ r x * ψ r y)
    (hφ : ∀ r z, DifferentiableAt ℝ (φ r) z)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ y, gradient (fun z => W z y) z₀ ∂(TauCeti.Probability.empiricalFiniteMeasure x :
        Measure (EuclideanSpace ℝ (Fin n))) =
      ∑ r, ((1 / (N : ℝ)) * ∑ j : Fin N, ψ r (x j)) • gradient (φ r) z₀ := by
  by_cases hN : N = 0
  · subst hN
    simp [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty]
  have hψ : ∀ r, Integrable (ψ r)
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) :=
    fun r => by
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin, ← Finset.smul_sum]
      refine Integrable.smul_measure ?_ (by simp [hN])
      refine integrable_finsetSum_measure.mpr fun j _ => ?_
      exact (integrable_const (ψ r (x j))).congr (ae_eq_dirac (ψ r)).symm
  rw [separable_kernel_interaction_integral
    (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n)))
    W φ ψ hW hφ hψ z₀]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_empiricalMeasure x (ψ r), smul_eq_mul]

/-! ### Stationary and space-time plane-wave test functions -/

private lemma hasGradientAt_inner_add_const {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y => ⟪w, y⟫_ℝ + b) w x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : (fun y : EuclideanSpace ℝ (Fin n) => ⟪w, y⟫_ℝ + b) =
      fun y => (_root_.innerSL ℝ w) y + b := rfl
  rw [h]
  refine ((_root_.innerSL ℝ w).hasFDerivAt.add_const b).congr_fderiv ?_
  ext v
  simp

/-- Gradient of the stationary plane-wave test function:
`∇(x ↦ sin(⟨w, x⟩ + b))(x) = cos(⟨w, x⟩ + b) • w`. -/
theorem gradient_planeWave {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (planeWave w b) x = Real.cos (⟪w, x⟫_ℝ + b) • w := by
  have hcomp : planeWave w b = Real.sin ∘ fun y => ⟪w, y⟫_ℝ + b := by
    ext y
    rw [planeWave_def, Function.comp_apply]
  rw [hcomp]
  exact HasDerivAt.comp_hasGradientAt (f := Real.sin) (Real.hasDerivAt_sin _)
    (hasGradientAt_inner_add_const w b x) |>.gradient

/-- Laplacian of the stationary plane-wave test function:
`Δ(x ↦ sin(⟨w, x⟩ + b))(x) = -‖w‖² sin(⟨w, x⟩ + b)`. -/
theorem laplacian_planeWave {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (planeWave w b) x = -‖w‖ ^ 2 * Real.sin (⟪w, x⟫_ℝ + b) := by
  have hpw : planeWave w b = Real.sin ∘ fun y => ⟪w, y⟫_ℝ + b := by
    ext y; rw [planeWave_def, Function.comp_apply]
  have haff : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => ⟪w, y⟫_ℝ + b) :=
    (contDiff_const.inner ℝ contDiff_id).add contDiff_const
  have hcd : ContDiffAt ℝ 2 (planeWave w b) x := by
    rw [hpw]; exact Real.contDiff_sin.contDiffAt.comp x haff.contDiffAt
  have hlap0 : EuclideanSpace.laplacian
      (fun y : EuclideanSpace ℝ (Fin n) => ⟪w, y⟫_ℝ + b) x = 0 := by
    have h1 : ∀ i, EuclideanSpace.coordPartialDeriv i
        (fun y => ⟪w, y⟫_ℝ + b) = fun _ => w i := fun i => by
      ext y
      rw [EuclideanSpace.coordPartialDeriv_eq_inner_gradient,
        (hasGradientAt_inner_add_const w b y).gradient, EuclideanSpace.inner_single_right]
      simp
    simp [EuclideanSpace.laplacian_def, h1]
  rw [← EuclideanSpace.laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hcd, hpw,
    EuclideanSpace.laplacian_comp Real.contDiff_sin.contDiffAt haff.contDiffAt,
    (hasGradientAt_inner_add_const w b x).gradient, hlap0, Real.deriv_sin,
    show deriv Real.cos (⟪w, x⟫_ℝ + b) = -Real.sin (⟪w, x⟫_ℝ + b) from
      (Real.hasDerivAt_cos _).deriv]
  ring

/-- Time derivative of the space-time plane-wave test function:
`∂_t ψ(t, x) = κ cos(⟨w, x⟩ + κ t + b)`. -/
theorem hasDerivAt_spaceTimePlaneWave_time {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (κ b t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => spaceTimePlaneWave w κ b s x)
      (κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) t := by
  have hlin : HasDerivAt (fun s => ⟪w, x⟫_ℝ + κ * s + b) κ t := by
    simpa using (((hasDerivAt_id t).const_mul κ).const_add (⟪w, x⟫_ℝ)).add_const b
  have hcomp : (fun s => spaceTimePlaneWave w κ b s x) =
      Real.sin ∘ fun s => ⟪w, x⟫_ℝ + κ * s + b := by
    ext s
    rw [spaceTimePlaneWave_def, Function.comp_apply]
  rw [hcomp]
  simpa [mul_comm] using (Real.hasDerivAt_sin (⟪w, x⟫_ℝ + κ * t + b)).comp t hlin

/-- Spatial gradient of the space-time plane-wave test function:
`∇ₓ ψ(t, x) = cos(⟨w, x⟩ + κ t + b) • w`. -/
theorem gradient_spaceTimePlaneWave {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (κ b t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (spaceTimePlaneWave w κ b t) x = Real.cos (⟪w, x⟫_ℝ + κ * t + b) • w := by
  have h : spaceTimePlaneWave w κ b t = planeWave w (κ * t + b) := by
    ext y
    rw [spaceTimePlaneWave_def, planeWave_def, add_assoc]
  rw [h, gradient_planeWave, add_assoc]

/-- Spatial Laplacian of the space-time plane-wave test function:
`Δₓ ψ(t, x) = -‖w‖² sin(⟨w, x⟩ + κ t + b)`. -/
theorem laplacian_spaceTimePlaneWave {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (κ b t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (spaceTimePlaneWave w κ b t) x =
      -‖w‖ ^ 2 * Real.sin (⟪w, x⟫_ℝ + κ * t + b) := by
  have h : spaceTimePlaneWave w κ b t = planeWave w (κ * t + b) := by
    ext y
    rw [spaceTimePlaneWave_def, planeWave_def, add_assoc]
  rw [h, laplacian_planeWave, add_assoc]

/-! ### Time-parameterized pushforward and symmetric two-point distribution -/

/-- At `t = 0`, `timePushforward` reduces to the initial state projection `x₀`. -/
@[simp]
theorem timePushforward_zero {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin d)) :
    timePushforward Ftilde 0 x₀ r = x₀ := by
  rw [timePushforward_def]
  simp

/-- At `t = 0`, pushing forward the product law `ρ₀ ⊗ πBase` recovers `ρ₀`. -/
theorem map_timePushforward_zero {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (πBase : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure πBase] :
    (ρ₀.prod πBase).map (fun p => timePushforward Ftilde 0 p.1 p.2) = ρ₀ := by
  have h : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) =>
      timePushforward Ftilde 0 p.1 p.2) = Prod.fst := by
    ext p
    simp
  rw [h]
  exact (MeasureTheory.measurePreserving_fst (μ := ρ₀) (ν := πBase)).map_eq

/-- At `t = 0`, `timePushforwardMeasure` recovers the initial law `ρ₀`. -/
@[simp]
theorem timePushforwardMeasure_zero {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (πBase : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure πBase] :
    timePushforwardMeasure Ftilde 0 ρ₀ πBase = ρ₀ := by
  rw [timePushforwardMeasure_def, map_timePushforward_zero]

/-- The pushforward law `timePushforwardMeasure` of probability laws under a measurable
pushforward map is a probability measure. -/
theorem isProbabilityMeasure_timePushforwardMeasure {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (πBase : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure πBase]
    (hF : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) =>
        timePushforward Ftilde t p.1 p.2)
      (ρ₀.prod πBase)) :
    IsProbabilityMeasure (timePushforwardMeasure Ftilde t ρ₀ πBase) := by
  rw [timePushforwardMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance

/-- Expectation under `timePushforwardMeasure` pulls back to expectation under `ρ₀ ⊗ πBase`. -/
theorem integral_timePushforwardMeasure {n d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (πBase : Measure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hF : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) =>
        timePushforward Ftilde t p.1 p.2)
      (ρ₀.prod πBase))
    (hf : AEStronglyMeasurable f (timePushforwardMeasure Ftilde t ρ₀ πBase)) :
    ∫ y, f y ∂(timePushforwardMeasure Ftilde t ρ₀ πBase) =
      ∫ p, f (timePushforward Ftilde t p.1 p.2) ∂(ρ₀.prod πBase) := by
  rw [timePushforwardMeasure_def] at hf ⊢
  exact integral_map hF hf

/-- The symmetric two-point distribution is a probability measure. -/
instance isProbabilityMeasure_twoPointMeasure (a : ℝ) :
    IsProbabilityMeasure (twoPointMeasure a) := by
  refine ⟨?_⟩
  rw [twoPointMeasure_def]
  simp [ENNReal.inv_two_add_inv_two]

/-- Expectation of a function under `twoPointMeasure a`. -/
theorem integral_twoPointMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(twoPointMeasure a) = (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f (-a) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have ha : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    ((integrable_const (f a)).congr (ae_eq_dirac f).symm).smul_measure hhalf
  have hna : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a)) :=
    ((integrable_const (f (-a))).congr (ae_eq_dirac f).symm).smul_measure hhalf
  rw [twoPointMeasure_def, integral_add_measure ha hna, integral_smul_measure,
    integral_smul_measure]
  simp

/-- The symmetric two-point distribution has mean zero. -/
@[simp]
theorem integral_id_twoPointMeasure (a : ℝ) :
    ∫ x, x ∂(twoPointMeasure a) = 0 := by
  have h := integral_twoPointMeasure a (id : ℝ → ℝ)
  simp only [id_eq, smul_eq_mul] at h
  linarith

/-- The symmetric two-point distribution on `{±a}` has variance `a²`. -/
@[simp]
theorem variance_id_twoPointMeasure (a : ℝ) :
    ProbabilityTheory.variance id (twoPointMeasure a) = a ^ 2 := by
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
  have hmean : (twoPointMeasure a)[(id : ℝ → ℝ)] = 0 := integral_id_twoPointMeasure a
  simp_rw [hmean, id_eq, sub_zero]
  rw [integral_twoPointMeasure a (fun x : ℝ => x ^ 2)]
  simp only [smul_eq_mul]
  ring

end Papers.arxiv_2603_16186
