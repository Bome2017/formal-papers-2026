module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.OptimalPolicy

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Performance Difference Lemma and Occupancy $L^2(\rho)$ Concentrability

Formalization of the bounded-operator occupancy inversion identity, Lemma 6 (performance
difference lemma), and Lemma 7 (occupancy $L^2(\rho)$ concentrability) for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `boundedBorelMap_eq_inv_one_sub_discount_mul_integral_occKernel`: bounded-operator inversion
  identity $f(s) = (1 - \gamma)^{-1} \int_S g(s') \, d^\pi(ds' \mid s)$ for
  $g = f - \gamma P_\pi f$.
* `valueFn_sub_valueFn_optPolicy` and `expectedValue_sub_expectedValue_optPolicy`: statewise and
  $\rho$-integrated performance difference formulas.
* `occupancy_L2_bounds`: uniform $L^2(\rho)$ transition
  concentrability implies `HasOccupancyConcentrability mdp π ρ ((1 - γ) + γ A₂)` for every Markov
  policy $\pi$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix B.
  * Appendix G.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Bounded-operator occupancy identity and Lemma 6 (`lem:performance_diff`) -/

private def stateKernelIntegralMap {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (f : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction (fun s ↦ ∫ s', f s' ∂(stateKernel mdp π s))
    (f.measurable.stronglyMeasurable.integral_kernel.measurable)
    ⟨‖f‖, norm_nonneg f, fun s ↦ by
      simpa [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
        (μ := stateKernel mdp π s) (C := ‖f‖)
        (Eventually.of_forall fun s' ↦ f.norm_coe_le_norm s')⟩

/-- Bounded-operator occupancy inversion identity: if $f, g \in B_b(S)$ satisfy
$g(s) = f(s) - \gamma \int_S f(s') P_\pi(ds' \mid s)$ for every $s \in S$, then
$f(s) = (1 - \gamma)^{-1} \int_S g(s') d^\pi(ds' \mid s)$ (`main_arxiv.tex` L694–696). -/
theorem boundedBorelMap_eq_inv_one_sub_discount_mul_integral_occKernel
    {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (f g : BoundedBorelMap S ℝ)
    (hg : ∀ s : S, g s = f s - mdp.discount * ∫ s', f s' ∂(stateKernel mdp π s)) (s : S) :
    f s = (1 - mdp.discount)⁻¹ * ∫ s', g s' ∂(occKernel mdp π s) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hiter : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, mdp.discount ^ n * ∫ s', g s' ∂(iterStateKernel mdp π n s)) =
        f s - mdp.discount ^ N * ∫ s', f s' ∂(iterStateKernel mdp π N s) := by
    intro N
    induction N with
    | zero =>
        simp [iterStateKernel_zero, Kernel.id_apply,
          integral_dirac' _ _ f.measurable.stronglyMeasurable]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, iterStateKernel_succ,
          Kernel.integral_comp (f.integrable _)]
        have hdecomp : ∫ s', g s' ∂(iterStateKernel mdp π N s) =
            (∫ s', f s' ∂(iterStateKernel mdp π N s)) -
              mdp.discount *
                ∫ s', (∫ s'', f s'' ∂(stateKernel mdp π s')) ∂(iterStateKernel mdp π N s) := by
          have hf_eq :
              (fun s' ↦ f s' - mdp.discount * stateKernelIntegralMap mdp π f s') = g := by
            ext s'
            simp only [stateKernelIntegralMap, BoundedBorelMap.ofFunction_apply]
            exact (hg s').symm
          have hi : Integrable (fun s' ↦ mdp.discount * stateKernelIntegralMap mdp π f s')
              (iterStateKernel mdp π N s) :=
            ((stateKernelIntegralMap mdp π f).integrable _).const_mul mdp.discount
          rw [← hf_eq, integral_sub (f.integrable _) hi, integral_const_mul]
          congr 2
          refine integral_congr_ae (Eventually.of_forall fun s' ↦ ?_)
          exact BoundedBorelMap.ofFunction_apply _ _ _ s'
        rw [hdecomp]
        ring
  have htend : Tendsto
      (fun N : ℕ ↦ f s - mdp.discount ^ N * ∫ s', f s' ∂(iterStateKernel mdp π N s))
      atTop (𝓝 (f s)) := by
    suffices h0 : Tendsto (fun N : ℕ ↦ mdp.discount ^ N * ∫ s', f s' ∂(iterStateKernel mdp π N s))
        atTop (𝓝 0) by
      simpa using tendsto_const_nhds.sub h0
    refine squeeze_zero_norm (fun N ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_const
        ‖f‖ |>.trans (by simp))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.discount_pos.le N)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg mdp.discount_pos.le N)
    simpa [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := iterStateKernel mdp π N s) (C := ‖f‖)
      (Eventually.of_forall fun s' ↦ f.norm_coe_le_norm s')
  have hhas : HasSum (fun n : ℕ ↦ mdp.discount ^ n * ∫ s', g s' ∂(iterStateKernel mdp π n s))
      (f s) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simpa only [hiter] using htend
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (?_: ‖mdp.discount ^ n * ∫ s', g s' ∂(iterStateKernel mdp π n s)‖ ≤
          ‖g‖ * mdp.discount ^ n))
        ((summable_geometric_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_left ‖g‖)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.discount_pos.le n), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg mdp.discount_pos.le n)
      simpa [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
        (μ := iterStateKernel mdp π n s) (C := ‖g‖)
        (Eventually.of_forall fun s' ↦ g.norm_coe_le_norm s')
  have hg_int : Integrable g
      (Measure.sum fun n ↦ ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n) •
        iterStateKernel mdp π n s) := by
    rw [← occKernel_apply]
    exact g.integrable _
  have hocc : ∫ s', g s' ∂(occKernel mdp π s) = (1 - mdp.discount) * f s := by
    rw [occKernel_apply, integral_sum_measure hg_int]
    have hterm : (fun n : ℕ ↦ ∫ s', g s' ∂(ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n) •
        iterStateKernel mdp π n s)) =
        fun n : ℕ ↦
          (1 - mdp.discount) * (mdp.discount ^ n * ∫ s', g s' ∂(iterStateKernel mdp π n s)) := by
      ext n
      have hnn : 0 ≤ (1 - mdp.discount) * mdp.discount ^ n :=
        mul_nonneg h1γ.le (pow_nonneg mdp.discount_pos.le n)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_assoc]
    rw [hterm, tsum_mul_left, hhas.tsum_eq]
  rw [hocc, ← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul]

private def perfDiffIntegrand {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) : BoundedBorelMap S ℝ :=
  let Q := bellmanQMap mdp (valueFnBorelMap mdp π hπ)
  let I₁ := BoundedBorelMap.ofFunction (fun s ↦ ∫ a, Q (s, a) ∂(π s))
    (Q.measurable.stronglyMeasurable.integral_kernel_prod_right'.measurable)
    ⟨‖Q‖, norm_nonneg Q, fun s ↦ by
      simpa [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := π s)
        (C := ‖Q‖) (Eventually.of_forall fun a ↦ Q.norm_coe_le_norm (s, a))⟩
  let I₂ := BoundedBorelMap.ofFunction (fun s ↦ ∫ a, Q (s, a) ∂(optPolicy mdp s))
    (Q.measurable.stronglyMeasurable.integral_kernel_prod_right'.measurable)
    ⟨‖Q‖, norm_nonneg Q, fun s ↦ by
      let _ : IsProbabilityMeasure (optPolicy mdp s) := inferInstance
      have hle := norm_integral_le_of_norm_le_const (μ := optPolicy mdp s) (C := ‖Q‖)
        (Eventually.of_forall fun a ↦ Q.norm_coe_le_norm (s, a))
      rwa [probReal_univ, mul_one] at hle⟩
  (I₁ - I₂) +
    mdp.tau • (actionEntropyBorelMap (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp) -
      actionEntropyBorelMap π hπ)

private lemma perfDiffIntegrand_apply {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    perfDiffIntegrand mdp π hπ s =
      (∫ a, qValueFn mdp π (s, a) ∂(π s)) - (∫ a, qValueFn mdp π (s, a) ∂(optPolicy mdp s)) +
        mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (π s)) := by
  have hQ : (fun a ↦ bellmanQMap mdp (valueFnBorelMap mdp π hπ) (s, a)) =
      fun a ↦ qValueFn mdp π (s, a) := by
    ext a
    rw [bellmanQMap_apply, qValueFn_def]
    simp_rw [valueFnBorelMap_apply]
  simp only [perfDiffIntegrand, BoundedBorelMap.add_apply, BoundedBorelMap.sub_apply,
    BoundedBorelMap.smul_apply, BoundedBorelMap.ofFunction_apply, actionEntropyBorelMap_apply,
    smul_eq_mul, hQ]

/-- **Lemma 6, statewise performance difference**:
$V_\tau^\pi(s) - V_\tau^{\pi^*}(s) = (1 - \gamma)^{-1} \int_S \bigl(\int_A Q_\tau^\pi(s', a)
(\pi - \pi^*)(da \mid s') + \tau (\mathrm{H}(\pi^*(\cdot \mid s')) - \mathrm{H}(\pi(\cdot \mid s')))
\bigr) d^{\pi^*}(ds' \mid s)$. -/
theorem valueFn_sub_valueFn_optPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (s : S) :
    valueFn mdp π s - valueFn mdp (optPolicy mdp) s =
      (1 - mdp.discount)⁻¹ *
        ∫ s', ((∫ a, qValueFn mdp π (s', a) ∂(π s')) -
          (∫ a, qValueFn mdp π (s', a) ∂(optPolicy mdp s')) +
          mdp.tau * (actionEntropy (optPolicy mdp s') - actionEntropy (π s')))
          ∂(occKernel mdp (optPolicy mdp) s) := by
  let f : BoundedBorelMap S ℝ := valueFnBorelMap mdp π hπ - optBellmanValue mdp
  let g := perfDiffIntegrand mdp π hπ
  have hf_eq : ∀ s' : S, f s' = valueFn mdp π s' - valueFn mdp (optPolicy mdp) s' := fun s' ↦ by
    simp [f, valueFnBorelMap_apply, valueFn_optPolicy_eq_optBellmanValue]
  have hg_eq : ∀ s' : S,
      g s' = f s' - mdp.discount * ∫ s'', f s'' ∂(stateKernel mdp (optPolicy mdp) s') := by
    intro s'
    rw [perfDiffIntegrand_apply, hf_eq]
    have hb₁ := (valueFn_policy_bellman mdp π hπ s').1
    have hb₂ := (valueFn_policy_bellman mdp (optPolicy mdp)
      (hasBoundedActionEntropy_optPolicy mdp) s').1
    have hQ₁ : Integrable (fun a ↦ qValueFn mdp π (s', a)) (optPolicy mdp s') :=
      (((bellmanQMap mdp (valueFnBorelMap mdp π hπ)).compL (Prod.mk s')
        (measurable_const.prodMk measurable_id)).integrable (optPolicy mdp s')).congr
        (Eventually.of_forall fun a ↦ by
          simp [BoundedBorelMap.compL_apply, bellmanQMap_apply, qValueFn_def,
            valueFnBorelMap_apply])
    have hQ₂ : Integrable (fun a ↦ qValueFn mdp (optPolicy mdp) (s', a)) (optPolicy mdp s') :=
      (((optQValue mdp).compL (Prod.mk s')
        (measurable_const.prodMk measurable_id)).integrable (optPolicy mdp s')).congr
        (Eventually.of_forall fun a ↦ by
          simp [BoundedBorelMap.compL_apply, qValueFn_optPolicy_eq_optQValue])
    have hQ_sub : (∫ a, qValueFn mdp π (s', a) ∂(optPolicy mdp s')) -
        (∫ a, qValueFn mdp (optPolicy mdp) (s', a) ∂(optPolicy mdp s')) =
        mdp.discount * ∫ s'', f s'' ∂(stateKernel mdp (optPolicy mdp) s') := by
      rw [← integral_sub hQ₁ hQ₂, integral_stateKernel]
      have hsub_pt : (fun a ↦ qValueFn mdp π (s', a) - qValueFn mdp (optPolicy mdp) (s', a)) =
          fun a ↦ mdp.discount * ∫ s'', f s'' ∂(mdp.P (s', a)) := by
        ext a
        rw [qValueFn_def, qValueFn_def,
          show mdp.cost (s', a) + mdp.discount * ∫ s'', valueFn mdp π s'' ∂mdp.P (s', a) -
              (mdp.cost (s', a) +
                mdp.discount * ∫ s'', valueFn mdp (optPolicy mdp) s'' ∂mdp.P (s', a)) =
            mdp.discount * ((∫ s'', valueFn mdp π s'' ∂mdp.P (s', a)) -
              ∫ s'', valueFn mdp (optPolicy mdp) s'' ∂mdp.P (s', a)) by ring,
          ← integral_sub
            ((valueFnBorelMap mdp π hπ).integrable _ |>.congr
              (Eventually.of_forall fun _ ↦ valueFnBorelMap_apply _ _ _ _))
            ((optBellmanValue mdp).integrable _ |>.congr
              (Eventually.of_forall fun _ ↦ (valueFn_optPolicy_eq_optBellmanValue _ _).symm))]
        congr 2; ext s''; exact (hf_eq s'').symm
      rw [hsub_pt, integral_const_mul]
    linarith
  have hinv := boundedBorelMap_eq_inv_one_sub_discount_mul_integral_occKernel
    mdp (optPolicy mdp) f g hg_eq s
  rw [hf_eq] at hinv
  simpa only [g, perfDiffIntegrand_apply] using hinv

/-- **Lemma 6, integrated performance difference**:
$V_\tau^\pi(\rho) - V_\tau^{\pi^*}(\rho) = (1 - \gamma)^{-1} \int_S \bigl(\int_A Q_\tau^\pi(s, a)
(\pi - \pi^*)(da \mid s) + \tau (\mathrm{H}(\pi^*(\cdot \mid s)) -
\mathrm{H}(\pi(\cdot \mid s)))\bigr) d_\rho^{\pi^*}(ds)$. -/
theorem expectedValue_sub_expectedValue_optPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (hπ : HasBoundedActionEntropy π) (ρ : Measure S) [IsFiniteMeasure ρ] :
    expectedValue mdp π ρ - expectedValue mdp (optPolicy mdp) ρ =
      (1 - mdp.discount)⁻¹ *
        ∫ s, ((∫ a, qValueFn mdp π (s, a) ∂(π s)) -
          (∫ a, qValueFn mdp π (s, a) ∂(optPolicy mdp s)) +
          mdp.tau * (actionEntropy (optPolicy mdp s) - actionEntropy (π s)))
          ∂(occMeasure mdp (optPolicy mdp) ρ) := by
  have hi₁ : Integrable (fun s ↦ valueFn mdp π s) ρ :=
    ((valueFnBorelMap mdp π hπ).integrable ρ).congr
      (Eventually.of_forall fun s ↦ valueFnBorelMap_apply mdp π hπ s)
  have hi₂ : Integrable (fun s ↦ valueFn mdp (optPolicy mdp) s) ρ :=
    ((optBellmanValue mdp).integrable ρ).congr
      (Eventually.of_forall fun s ↦ (valueFn_optPolicy_eq_optBellmanValue mdp s).symm)
  let g := perfDiffIntegrand mdp π hπ
  have hdiff : expectedValue mdp π ρ - expectedValue mdp (optPolicy mdp) ρ =
      (1 - mdp.discount)⁻¹ * ∫ s, (∫ s', g s' ∂(occKernel mdp (optPolicy mdp) s)) ∂ρ := by
    rw [expectedValue_def, expectedValue_def, ← integral_sub hi₁ hi₂]
    trans ∫ s, (1 - mdp.discount)⁻¹ * ∫ s', g s' ∂(occKernel mdp (optPolicy mdp) s) ∂ρ
    · refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simpa only [g, perfDiffIntegrand_apply] using valueFn_sub_valueFn_optPolicy mdp π hπ s
    · exact integral_const_mul _ _
  have hcomp : ∫ s, (∫ s', g s' ∂(occKernel mdp (optPolicy mdp) s)) ∂ρ =
      ∫ s', g s' ∂(occMeasure mdp (optPolicy mdp) ρ) := by
    rw [occMeasure_def, Measure.comp_eq_comp_const_apply]
    symm
    exact Kernel.integral_comp (g.integrable _)
  rw [hdiff, hcomp]
  exact congr_arg ((1 - mdp.discount)⁻¹ * ·)
    (integral_congr_ae (Eventually.of_forall fun s ↦ perfDiffIntegrand_apply mdp π hπ s))

/-! ### Lemma 7: Occupancy $L^2(\rho)$ Concentrability (`lemma:occupancy_L2_bounds`) -/

private lemma lintegral_stateKernel {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (s : S) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s', g s' ∂(stateKernel mdp π s) = ∫⁻ a, (∫⁻ s', g s' ∂(mdp.P (s, a))) ∂(π s) := by
  rw [stateKernel_def, Kernel.lintegral_comp _ _ _ hg, Kernel.prod_apply, Kernel.id_apply,
    lintegral_prod _ (hg.lintegral_kernel).aemeasurable]
  exact lintegral_dirac' s ((hg.lintegral_kernel).lintegral_prod_right')

private lemma measure_L2_duality_bound {S : Type*} [MeasurableSpace S]
    {μ ρ : Measure S} [IsFiniteMeasure μ] [IsProbabilityMeasure ρ]
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : S → ℝ≥0∞, Measurable g →
      ∫⁻ s, g s ∂μ ≤ ENNReal.ofReal C * (∫⁻ s, g s ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ)) :
    μ ≪ ρ ∧ MemLp (fun s ↦ (μ.rnDeriv ρ s).toReal) 2 ρ ∧
      √(∫ s, ((μ.rnDeriv ρ s).toReal) ^ 2 ∂ρ) ≤ C := by
  have hac : μ ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hρs ↦ ?_
    have h1 := hbound (s.indicator 1) (measurable_const.indicator hs)
    have hind : ∫⁻ a, s.indicator 1 a ∂μ = μ s := lintegral_indicator_one hs
    have hind2 : ∫⁻ a, s.indicator 1 a ^ (2 : ℝ) ∂ρ = ρ s := by
      have heq : (fun a ↦ s.indicator (1 : S → ℝ≥0∞) a ^ (2 : ℝ)) = s.indicator 1 := by
        ext a; by_cases ha : a ∈ s <;> simp [ha]
      rw [heq]
      exact lintegral_indicator_one hs
    rw [hind, hind2, hρs] at h1
    norm_num at h1
    exact h1
  set f := μ.rnDeriv ρ
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ ρ
  have htrunc : ∀ n : ℕ, ∫⁻ s, (min (f s) (n : ℝ≥0∞)) ^ (2 : ℝ) ∂ρ ≤ ENNReal.ofReal (C ^ 2) := by
    intro n
    let g : S → ℝ≥0∞ := fun s ↦ min (f s) (n : ℝ≥0∞)
    have hg : Measurable g := hf_meas.min measurable_const
    set I := ∫⁻ s, g s ^ (2 : ℝ) ∂ρ
    have hI_ne : I ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono fun s ↦
        ENNReal.rpow_le_rpow (min_le_right (f s) (n : ℝ≥0∞)) (by norm_num))
      simp [lintegral_const, measure_univ]
    have hI_le_μ : I ≤ ∫⁻ s, g s ∂μ := by
      conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ ρ hac]
      rw [lintegral_withDensity_eq_lintegral_mul ρ hf_meas hg]
      refine lintegral_mono fun s ↦ ?_
      rw [ENNReal.rpow_two, sq, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_right (min_le_left (f s) (n : ℝ≥0∞)) (bot_le : 0 ≤ g s)
    have hI_ineq : I ≤ ENNReal.ofReal C * I ^ (1 / 2 : ℝ) := hI_le_μ.trans (hbound g hg)
    have hx_le : I.toReal ≤ C * √(I.toReal) := by
      have hne : ENNReal.ofReal C * I ^ (1 / 2 : ℝ) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI_ne)
      have htr := ENNReal.toReal_mono hne hI_ineq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
        ← Real.sqrt_eq_rpow] at htr
    have hsqrt_le : √(I.toReal) ≤ C := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < √(I.toReal) := lt_of_le_of_lt hC hlt
      nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := I))]
    have hx_sq : I.toReal ≤ C ^ 2 := by
      have := mul_le_mul hsqrt_le hsqrt_le (Real.sqrt_nonneg _) hC
      rwa [← sq, Real.sq_sqrt ENNReal.toReal_nonneg, ← sq] at this
    rw [← ENNReal.ofReal_toReal hI_ne]
    exact ENNReal.ofReal_le_ofReal hx_sq
  have hsup : (fun s ↦ f s ^ (2 : ℝ)) = fun s ↦ ⨆ n : ℕ, (min (f s) (n : ℝ≥0∞)) ^ (2 : ℝ) := by
    ext s
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num), ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hf2_le : ∫⁻ s, f s ^ (2 : ℝ) ∂ρ ≤ ENNReal.ofReal (C ^ 2) := by
    rw [lintegral_congr (fun s ↦ congrFun hsup s),
      lintegral_iSup (fun n ↦ (hf_meas.min measurable_const).pow_const _)
        (fun m n hmn s ↦ ENNReal.rpow_le_rpow (min_le_min_left (f s) (Nat.cast_le.mpr hmn))
          (by norm_num))]
    exact iSup_le htrunc
  have hofReal_eq : (fun s ↦ ENNReal.ofReal ((f s).toReal ^ 2)) =ᵐ[ρ] fun s ↦ f s ^ (2 : ℝ) := by
    filter_upwards [Measure.rnDeriv_lt_top μ ρ] with s hs
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hs.ne]
  have hofReal_le : ∫⁻ s, ENNReal.ofReal ((f s).toReal ^ 2) ∂ρ ≤ ENNReal.ofReal (C ^ 2) := by
    rw [lintegral_congr_ae hofReal_eq]
    exact hf2_le
  have hsq_int : Integrable (fun s ↦ (f s).toReal ^ 2) ρ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hf_meas.ennreal_toReal.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hofReal_le)
  have hmem : MemLp (fun s ↦ (f s).toReal) 2 ρ :=
    (memLp_two_iff_integrable_sq hf_meas.ennreal_toReal.aestronglyMeasurable).mpr hsq_int
  have hL2 : √(∫ s, ((f s).toReal) ^ 2 ∂ρ) ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hofReal_le
    have hint_le : ∫ s, (f s).toReal ^ 2 ∂ρ ≤ C ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hofReal_le
    exact Real.sqrt_le_iff.mpr ⟨hC, hint_le⟩
  exact ⟨hac, hmem, hL2⟩

private lemma occupancy_L2_P_step {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ] {A₂ : ℝ}
    (hP_ac : ∀ s : S, ∀ a : ActionSpace M, mdp.P (s, a) ≪ ρ)
    (hP_memLp : ∀ s : S, ∀ a : ActionSpace M,
      MemLp (fun s' ↦ ((mdp.P (s, a)).rnDeriv ρ s').toReal) 2 ρ)
    (hP_bound : ∀ s : S, ∀ a : ActionSpace M,
      √(∫ s', (((mdp.P (s, a)).rnDeriv ρ s').toReal) ^ 2 ∂ρ) ≤ A₂)
    {g : S → ℝ≥0∞} (hg : Measurable g) (s : S) (a : ActionSpace M) :
    ∫⁻ s', g s' ∂(mdp.P (s, a)) ≤ ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := by
  have hhc : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (mdp.P (s, a)) ρ (hP_ac s a)]
  rw [lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv _ _) hg]
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hhc
    (Measure.measurable_rnDeriv (mdp.P (s, a)) ρ).aemeasurable hg.aemeasurable
  have hrn_eq : (fun s' ↦ (mdp.P (s, a)).rnDeriv ρ s' ^ (2 : ℝ)) =ᵐ[ρ]
      fun s' ↦ ENNReal.ofReal (((mdp.P (s, a)).rnDeriv ρ s').toReal ^ 2) := by
    filter_upwards [Measure.rnDeriv_lt_top (mdp.P (s, a)) ρ] with s' hs'
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hs'.ne]
  have hsq_int : Integrable (fun s' ↦ ((mdp.P (s, a)).rnDeriv ρ s').toReal ^ 2) ρ :=
    (memLp_two_iff_integrable_sq
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable).mp (hP_memLp s a)
  have hrn_le : (∫⁻ s', (mdp.P (s, a)).rnDeriv ρ s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal A₂ := by
    rw [lintegral_congr_ae hrn_eq, ← ofReal_integral_eq_lintegral_ofReal hsq_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (hP_bound s a)
  simpa only [Pi.mul_apply] using hmul.trans (by gcongr)

private lemma occupancy_L2_stateKernel_step {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ] {A₂ : ℝ}
    (hP_ac : ∀ s : S, ∀ a : ActionSpace M, mdp.P (s, a) ≪ ρ)
    (hP_memLp : ∀ s : S, ∀ a : ActionSpace M,
      MemLp (fun s' ↦ ((mdp.P (s, a)).rnDeriv ρ s').toReal) 2 ρ)
    (hP_bound : ∀ s : S, ∀ a : ActionSpace M,
      √(∫ s', (((mdp.P (s, a)).rnDeriv ρ s').toReal) ^ 2 ∂ρ) ≤ A₂)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    {g : S → ℝ≥0∞} (hg : Measurable g) (s : S) :
    ∫⁻ s', g s' ∂(stateKernel mdp π s) ≤
      ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := by
  rw [lintegral_stateKernel mdp π s hg]
  calc ∫⁻ a, (∫⁻ s', g s' ∂(mdp.P (s, a))) ∂(π s)
      ≤ ∫⁻ _, ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) ∂(π s) :=
        lintegral_mono fun a ↦ occupancy_L2_P_step mdp ρ hP_ac hP_memLp hP_bound hg s a
    _ = ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := by
        simp [lintegral_const, measure_univ]

private lemma occupancy_L2_iterStateKernel_step {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ] {A₂ : ℝ}
    (hP_ac : ∀ s : S, ∀ a : ActionSpace M, mdp.P (s, a) ≪ ρ)
    (hP_memLp : ∀ s : S, ∀ a : ActionSpace M,
      MemLp (fun s' ↦ ((mdp.P (s, a)).rnDeriv ρ s').toReal) 2 ρ)
    (hP_bound : ∀ s : S, ∀ a : ActionSpace M,
      √(∫ s', (((mdp.P (s, a)).rnDeriv ρ s').toReal) ^ 2 ∂ρ) ≤ A₂)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    {g : S → ℝ≥0∞} (hg : Measurable g) (m : ℕ) (s : S) :
    ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ≤
      ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := by
  rw [iterStateKernel_succ, Kernel.lintegral_comp _ _ _ hg]
  calc ∫⁻ s', (∫⁻ s'', g s'' ∂(stateKernel mdp π s')) ∂(iterStateKernel mdp π m s)
      ≤ ∫⁻ _, ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ)
          ∂(iterStateKernel mdp π m s) :=
        lintegral_mono fun s' ↦ occupancy_L2_stateKernel_step mdp ρ hP_ac hP_memLp hP_bound π hg s'
    _ = ENNReal.ofReal A₂ * (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := by
        simp [lintegral_const, measure_univ]

private lemma lintegral_occMeasure_eq_zero_add_tsum {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M))
    (ρ : Measure S) (g : S → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ s', g s' ∂(occMeasure mdp π ρ) =
      ENNReal.ofReal (1 - mdp.discount) *
          ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π 0 s) ∂ρ +
        ∑' m : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
          ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ∂ρ := by
  rw [occMeasure_def, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  have hker : ∀ s : S, ∫⁻ s', g s' ∂(occKernel mdp π s) =
      ∑' n : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n) *
        ∫⁻ s', g s' ∂(iterStateKernel mdp π n s) := by
    intro s
    rw [occKernel_apply, lintegral_sum_measure]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [hker]
  rw [lintegral_tsum fun n ↦
    ((hg.lintegral_kernel (κ := iterStateKernel mdp π n)).const_mul _).aemeasurable]
  rw [tsum_congr fun n ↦
    lintegral_const_mul _ (hg.lintegral_kernel (κ := iterStateKernel mdp π n))]
  rw [tsum_eq_zero_add' (f := fun i ↦
    ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ i) *
      ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π i s) ∂ρ) CompleteLattice.summable]
  simp only [pow_zero, mul_one]

private lemma tsum_one_sub_mul_pow_succ {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∑' m : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ (m + 1)) = ENNReal.ofReal γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  have hne : (1 - γ) ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hg0 := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_left ((1 - γ) * γ)
  have hval : (1 - γ) * γ * (1 - γ)⁻¹ = γ := by field_simp
  rw [hval] at hg0
  have hsum : HasSum (fun m : ℕ ↦ (1 - γ) * γ ^ (m + 1)) γ :=
    hg0.congr_fun fun m ↦ by rw [pow_succ]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg h1γ (pow_nonneg hγ₀ _)) hsum.summable,
    hsum.tsum_eq]

private lemma occupancy_L2_occMeasure_bound {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hP_ac : ∀ s : S, ∀ a : ActionSpace M, mdp.P (s, a) ≪ ρ)
    (hP_memLp : ∀ s : S, ∀ a : ActionSpace M,
      MemLp (fun s' ↦ ((mdp.P (s, a)).rnDeriv ρ s').toReal) 2 ρ)
    (hP_bound : ∀ s : S, ∀ a : ActionSpace M,
      √(∫ s', (((mdp.P (s, a)).rnDeriv ρ s').toReal) ^ 2 ∂ρ) ≤ A₂)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ s', g s' ∂(occMeasure mdp π ρ) ≤
      ENNReal.ofReal ((1 - mdp.discount) + mdp.discount * A₂) *
        (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ) := by
  have h1γ : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
  have hhc : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  set N₂ := (∫⁻ s', g s' ^ (2 : ℝ) ∂ρ) ^ (1 / 2 : ℝ)
  have h0 : ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π 0 s) ∂ρ ≤ N₂ := by
    have hdir : (fun s ↦ ∫⁻ s', g s' ∂(iterStateKernel mdp π 0 s)) = g := by
      ext s; rw [iterStateKernel_zero, Kernel.id_apply, lintegral_dirac' s hg]
    rw [hdir]
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hhc hg.aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ : S ↦ (1 : ℝ≥0∞)) ρ)
    simpa [N₂, lintegral_const, measure_univ] using hmul
  have htail : ∑' m : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
        ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ∂ρ ≤
      ENNReal.ofReal (mdp.discount * A₂) * N₂ := by
    have hterm : ∀ m : ℕ,
        ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
          ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ∂ρ ≤
        ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
          (ENNReal.ofReal A₂ * N₂) := by
      intro m
      refine mul_le_mul_of_nonneg_left ?_ (bot_le : 0 ≤ ENNReal.ofReal _)
      calc ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ∂ρ
          ≤ ∫⁻ _, ENNReal.ofReal A₂ * N₂ ∂ρ :=
            lintegral_mono fun s ↦
              occupancy_L2_iterStateKernel_step mdp ρ hP_ac hP_memLp hP_bound π hg m s
        _ = ENNReal.ofReal A₂ * N₂ := by simp [lintegral_const, measure_univ]
    calc ∑' m : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
            ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ∂ρ
        ≤ ∑' m : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
            (ENNReal.ofReal A₂ * N₂) := tsum_le_tsum hterm
      _ = (∑' m : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1))) *
            (ENNReal.ofReal A₂ * N₂) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal mdp.discount * (ENNReal.ofReal A₂ * N₂) := by
            rw [tsum_one_sub_mul_pow_succ mdp.discount_pos.le mdp.discount_lt_one]
      _ = ENNReal.ofReal (mdp.discount * A₂) * N₂ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul mdp.discount_pos.le]
  rw [lintegral_occMeasure_eq_zero_add_tsum mdp π ρ g hg]
  calc ENNReal.ofReal (1 - mdp.discount) * ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π 0 s) ∂ρ +
        ∑' m : ℕ, ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ (m + 1)) *
          ∫⁻ s, ∫⁻ s', g s' ∂(iterStateKernel mdp π (m + 1) s) ∂ρ
      ≤ ENNReal.ofReal (1 - mdp.discount) * N₂ + ENNReal.ofReal (mdp.discount * A₂) * N₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (bot_le : 0 ≤ ENNReal.ofReal _)) htail
    _ = ENNReal.ofReal ((1 - mdp.discount) + mdp.discount * A₂) * N₂ := by
        rw [← add_mul, ← ENNReal.ofReal_add h1γ (mul_nonneg mdp.discount_pos.le hA₂)]

/-- **Lemma 7 (`\label{lemma:occupancy_L2_bounds}`, `main_arxiv.tex` L2305–2510)**:
if $\rho \in \mathcal{P}(S)$ and $P(\cdot \mid s, a) \ll \rho$ with
$\left\|\frac{dP}{d\rho}(s, a, \cdot)\right\|_{L^2(\rho)} \le A_2$ for all $(s, a) \in S \times A$,
then for every Markov policy $\pi \in \mathcal{P}(A \mid S)$,
$\left\|\frac{d d_\rho^\pi}{d\rho}\right\|_{L^2(\rho)} \le (1 - \gamma) + \gamma A_2$,
establishing `HasOccupancyConcentrability mdp π ρ ((1 - mdp.discount) + mdp.discount * A₂)`. -/
theorem occupancy_L2_bounds {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hP_ac : ∀ s : S, ∀ a : ActionSpace M, mdp.P (s, a) ≪ ρ)
    (hP_memLp : ∀ s : S, ∀ a : ActionSpace M,
      MemLp (fun s' ↦ ((mdp.P (s, a)).rnDeriv ρ s').toReal) 2 ρ)
    (hP_bound : ∀ s : S, ∀ a : ActionSpace M,
      √(∫ s', (((mdp.P (s, a)).rnDeriv ρ s').toReal) ^ 2 ∂ρ) ≤ A₂)
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] :
    HasOccupancyConcentrability mdp π ρ ((1 - mdp.discount) + mdp.discount * A₂) := by
  have h1γ : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
  have hC_nn : 0 ≤ (1 - mdp.discount) + mdp.discount * A₂ := by nlinarith [mdp.discount_pos]
  let _ : IsProbabilityMeasure (occMeasure mdp π ρ) := inferInstance
  obtain ⟨hac, hmem, hL2⟩ := measure_L2_duality_bound hC_nn
    (occupancy_L2_occMeasure_bound mdp ρ hA₂ hP_ac hP_memLp hP_bound π)
  exact hasOccupancyConcentrability_iff.mpr ⟨hC_nn, hac, hmem, hL2⟩

end Papers.arxiv_2609_35466
