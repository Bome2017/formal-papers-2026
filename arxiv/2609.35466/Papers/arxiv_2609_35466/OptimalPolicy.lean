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

public import Papers.arxiv_2609_35466.DynamicProgramming

/-!
# Optimality of the Soft Bellman Fixed Point and Boltzmann–Gibbs Policy

Second half of Theorem 4 split out from
`DynamicProgramming.lean`:

* Universal lower bound `coe_optBellmanValue_le_extValueFn`: $V_\tau^*(s) \le V_\tau^\pi(s)$
  in `EReal` for *every* Markov policy $\pi$ (with no entropy finiteness assumption).
* `hasBoundedActionEntropy_optPolicy`, `valueFnBorelMap_optPolicy_eq`,
  `valueFn_optPolicy_eq_optBellmanValue`, and `qValueFn_optPolicy_eq_optQValue`.
* Trajectory and real-valued optimality `extValueFn_optPolicy_le`, `extExpectedValue_optPolicy_le`,
  `optExtExpectedValue_eq_expectedValue_optPolicy`, and `expectedValue_optPolicy_le_expectedValue`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

private lemma neg_norm_div_le_optBellmanValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) :
    -‖mdp.cost‖ / (1 - mdp.discount) ≤ optBellmanValue mdp s := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  set m := (⨅ s', optBellmanValue mdp s') with hm_def
  by_cases hS : Nonempty S; swap
  · exact (hS ⟨s⟩).elim
  have hbdd : BddBelow (Set.range (optBellmanValue mdp)) :=
    ⟨-‖optBellmanValue mdp‖, by
      rintro _ ⟨s', rfl⟩
      exact neg_le_of_abs_le ((optBellmanValue mdp).norm_coe_le_norm s')⟩
  have hm_le : ∀ s' : S, m ≤ optBellmanValue mdp s' := fun s' ↦ ciInf_le hbdd s'
  suffices hmain : -‖mdp.cost‖ + mdp.discount * m ≤ m by
    have hm_bound : -‖mdp.cost‖ / (1 - mdp.discount) ≤ m := by
      rw [div_le_iff₀ h1γ]
      linarith
    exact hm_bound.trans (hm_le s)
  refine le_ciInf fun s' ↦ ?_
  have hQ_lo : ∀ a : ActionSpace M,
      (-‖mdp.cost‖ + mdp.discount * m) / mdp.tau ≤
        mdp.tau⁻¹ * optQValue mdp (s', a) := fun a ↦ by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr mdp.tau_pos.le)
    rw [optQValue_apply]
    have hc := neg_le_of_abs_le (mdp.cost.norm_coe_le_norm (s', a))
    have hV : m ≤ ∫ s'', optBellmanValue mdp s'' ∂(mdp.P (s', a)) := by
      simpa using integral_mono (μ := mdp.P (s', a)) (integrable_const m)
        ((optBellmanValue mdp).integrable _) hm_le
    nlinarith [mdp.discount_pos]
  have hZ_le := gibbsPartition_le_exp_neg_of_bddBelow (γ := actionLebesgue M)
    (Eventually.of_forall hQ_lo)
  have hm_meas : AEMeasurable (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s', a)) (actionLebesgue M) :=
    (((optQValue mdp).measurable.comp
      (measurable_const.prodMk measurable_id)).const_mul mdp.tau⁻¹).aemeasurable
  have hZ_pos := gibbsPartition_pos_of_bddBelow hm_meas
    ⟨(-‖mdp.cost‖ + mdp.discount * m) / mdp.tau, Eventually.of_forall hQ_lo⟩
  have hlog := Real.log_le_log hZ_pos hZ_le
  rw [Real.log_exp] at hlog
  have hV_eq : optBellmanValue mdp s' =
      -mdp.tau *
        Real.log (gibbsPartition (actionLebesgue M)
          (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s', a))) := by
    conv_lhs => rw [← softBellmanOp_optBellmanValue mdp]
    simpa [optQValue_def] using
      softBellmanOp_eq_neg_tau_mul_log_gibbsPartition mdp (optBellmanValue mdp) s'
  rw [hV_eq]
  have hmul := mul_le_mul_of_nonneg_left hlog mdp.tau_pos.le
  have hcancel : mdp.tau * (-((-‖mdp.cost‖ + mdp.discount * m) / mdp.tau)) =
      -(-‖mdp.cost‖ + mdp.discount * m) := by field_simp [mdp.tau_pos.ne']
  linarith

/-- **Dynamic programming lower bound**: for *every* Markov policy $\pi \in \mathcal{P}(A \mid S)$
(without any entropy finiteness condition) and every $s \in S$,
$V_\tau^*(s) \le V_\tau^\pi(s)$ in `EReal`. -/
theorem coe_optBellmanValue_le_extValueFn {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    (optBellmanValue mdp s : EReal) ≤ extValueFn mdp π s := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  set C₀ := ‖mdp.cost‖ / (1 - mdp.discount)
  have hC₀_eq : C₀ = ‖mdp.cost‖ + mdp.discount * C₀ := by
    simp only [C₀]; field_simp [h1γ.ne']; ring
  let W : S → ℝ≥0∞ := fun s' ↦ ENNReal.ofReal (optBellmanValue mdp s' + C₀)
  have hW_meas : Measurable W :=
    ENNReal.measurable_ofReal.comp ((optBellmanValue mdp).measurable.add measurable_const)
  have hV_nn : ∀ s' : S, 0 ≤ optBellmanValue mdp s' + C₀ := fun s' ↦ by
    have hlo : -C₀ ≤ optBellmanValue mdp s' := by
      simpa [C₀, neg_div] using neg_norm_div_le_optBellmanValue mdp s'
    linarith
  let stepCost : S → ℝ≥0∞ := fun s' ↦
    (∫⁻ a, ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s')) +
      ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M)
  have hstep_meas : Measurable stepCost := by
    have hm1 : Measurable fun sa : S × ActionSpace M ↦
        ENNReal.ofReal (mdp.cost sa + ‖mdp.cost‖) :=
      ENNReal.measurable_ofReal.comp (mdp.cost.measurable.add measurable_const)
    have hkl : Measurable fun s' : S ↦ klDiv (π s') (actionLebesgue M) :=
      Kernel.measurable_klDiv π (Kernel.const S (actionLebesgue M))
    exact hm1.lintegral_kernel_prod_right'.add (hkl.const_mul _)
  have hstep_ineq : ∀ s' : S,
      W s' ≤ stepCost s' + ENNReal.ofReal mdp.discount * ∫⁻ s'', W s'' ∂(stateKernel mdp π s') := by
    intro s'
    let c : ActionSpace M → ℝ := fun a ↦ mdp.tau⁻¹ * optQValue mdp (s', a)
    have hc_meas : AEMeasurable c (actionLebesgue M) :=
      (((optQValue mdp).measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul mdp.tau⁻¹).aemeasurable
    have hc_lo : ∀ a : ActionSpace M, -(C₀ / mdp.tau) ≤ c a := fun a ↦ by
      simp only [c, optQValue_apply]
      have hcost : -‖mdp.cost‖ ≤ mdp.cost (s', a) :=
        neg_le_of_abs_le (mdp.cost.norm_coe_le_norm (s', a))
      have hint : -C₀ ≤ ∫ s'', optBellmanValue mdp s'' ∂(mdp.P (s', a)) := by
        simpa using integral_mono (μ := mdp.P (s', a)) (integrable_const (-C₀))
          ((optBellmanValue mdp).integrable _) fun s'' ↦ by
            simpa [C₀, neg_div] using neg_norm_div_le_optBellmanValue mdp s''
      have hsum : -C₀ ≤ mdp.cost (s', a) +
          mdp.discount * ∫ s'', optBellmanValue mdp s'' ∂(mdp.P (s', a)) := by
        linarith [mul_le_mul_of_nonneg_left hint mdp.discount_pos.le, hC₀_eq]
      have hdiv := div_le_div_of_nonneg_right hsum mdp.tau_pos.le
      simpa [neg_div, div_eq_inv_mul] using hdiv
    have hvar := InformationTheory.ofReal_sub_log_gibbsPartition_le_lintegral_add_klDiv
      (γ := actionLebesgue M) (μ := π s') hc_meas (Eventually.of_forall hc_lo)
    have hmul := mul_le_mul_right hvar (ENNReal.ofReal mdp.tau)
    have hlhs : ENNReal.ofReal mdp.tau *
        ENNReal.ofReal (-(-(C₀ / mdp.tau)) - Real.log (gibbsPartition (actionLebesgue M) c)) =
        W s' := by
      rw [← ENNReal.ofReal_mul mdp.tau_pos.le]
      congr 1
      have hV_eq : optBellmanValue mdp s' =
          -mdp.tau * Real.log (gibbsPartition (actionLebesgue M) c) := by
        conv_lhs => rw [← softBellmanOp_optBellmanValue mdp]
        simpa [c, optQValue_def] using
          softBellmanOp_eq_neg_tau_mul_log_gibbsPartition mdp (optBellmanValue mdp) s'
      rw [hV_eq]
      field_simp [mdp.tau_pos.ne']
      ring
    have hm_integrand : Measurable fun a : ActionSpace M ↦ ENNReal.ofReal (c a - -(C₀ / mdp.tau)) :=
      ENNReal.measurable_ofReal.comp
        ((((optQValue mdp).measurable.comp (measurable_const.prodMk measurable_id)).const_mul
          mdp.tau⁻¹).sub measurable_const)
    rw [hlhs, mul_add, ← lintegral_const_mul _ hm_integrand] at hmul
    refine hmul.trans ?_
    have hpoint : ∀ a : ActionSpace M,
        ENNReal.ofReal mdp.tau * ENNReal.ofReal (c a - -(C₀ / mdp.tau)) =
          ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) +
            ENNReal.ofReal mdp.discount * ∫⁻ s'', W s'' ∂(mdp.P (s', a)) := by
      intro a
      rw [← ENNReal.ofReal_mul mdp.tau_pos.le]
      have hval : mdp.tau * (c a - -(C₀ / mdp.tau)) =
          (mdp.cost (s', a) + ‖mdp.cost‖) +
            mdp.discount * ∫ s'', (optBellmanValue mdp s'' + C₀) ∂(mdp.P (s', a)) := by
        simp only [c, optQValue_apply]
        rw [integral_add ((optBellmanValue mdp).integrable _) (integrable_const C₀),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
        have htau := mdp.tau_pos.ne'
        calc mdp.tau * (mdp.tau⁻¹ * (mdp.cost (s', a) +
              mdp.discount * ∫ s'', optBellmanValue mdp s'' ∂mdp.P (s', a)) - -(C₀ / mdp.tau))
            = mdp.cost (s', a) + mdp.discount * ∫ s'', optBellmanValue mdp s'' ∂mdp.P (s', a) +
                C₀ := by field_simp; ring
          _ = (mdp.cost (s', a) + ‖mdp.cost‖) +
                mdp.discount * ((∫ s'', optBellmanValue mdp s'' ∂mdp.P (s', a)) + C₀) := by
              linarith [hC₀_eq]
      have hc_nn : 0 ≤ mdp.cost (s', a) + ‖mdp.cost‖ := by
        have hc := mdp.cost.norm_coe_le_norm (s', a)
        rw [Real.norm_eq_abs] at hc
        linarith [(abs_le.mp hc).1]
      have hint_nn : 0 ≤ ∫ s'', (optBellmanValue mdp s'' + C₀) ∂(mdp.P (s', a)) :=
        integral_nonneg hV_nn
      rw [hval, ENNReal.ofReal_add hc_nn (mul_nonneg mdp.discount_pos.le hint_nn),
        ENNReal.ofReal_mul mdp.discount_pos.le,
        show ENNReal.ofReal (∫ s'', (optBellmanValue mdp s'' + C₀) ∂(mdp.P (s', a))) =
            ∫⁻ s'', W s'' ∂(mdp.P (s', a)) from
          ofReal_integral_eq_lintegral_ofReal
            (((optBellmanValue mdp).integrable _).add (integrable_const C₀))
            (Eventually.of_forall hV_nn)]
    simp_rw [hpoint]
    have hm1 : Measurable fun a : ActionSpace M ↦ ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) :=
      ENNReal.measurable_ofReal.comp
        ((mdp.cost.measurable.comp (measurable_const.prodMk measurable_id)).add measurable_const)
    have hm2 : Measurable fun a : ActionSpace M ↦ ∫⁻ s'', W s'' ∂(mdp.P (s', a)) :=
      (hW_meas.lintegral_kernel).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
    apply le_of_eq
    have hsk : ∫⁻ s'', W s'' ∂(stateKernel mdp π s') =
        ∫⁻ a, ∫⁻ s'', W s'' ∂(mdp.P (s', a)) ∂(π s') := by
      rw [stateKernel_def, Kernel.lintegral_comp _ _ _ hW_meas, Kernel.prod_apply,
        Kernel.id_apply, lintegral_prod _ (hW_meas.lintegral_kernel).aemeasurable]
      have hmeas_dir :
          Measurable fun x : S ↦
            ∫⁻ y : ActionSpace M, ∫⁻ b : S, W b ∂mdp.P (x, y) ∂(Kernel.const S (π s') x) :=
        (hW_meas.lintegral_kernel).lintegral_kernel_prod_right'
      exact lintegral_dirac' s' hmeas_dir
    rw [hsk]
    change
        ((∫⁻ a, ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s')) +
          ENNReal.ofReal mdp.discount * ∫⁻ a, ∫⁻ s'', W s'' ∂(mdp.P (s', a)) ∂(π s')) +
          ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M) =
        ((∫⁻ a, ENNReal.ofReal (mdp.cost (s', a) + ‖mdp.cost‖) ∂(π s')) +
          ENNReal.ofReal mdp.tau * klDiv (π s') (actionLebesgue M)) +
          ENNReal.ofReal mdp.discount * ∫⁻ a, ∫⁻ s'', W s'' ∂(mdp.P (s', a)) ∂(π s')
    ac_rfl
  have hnext_meas : Measurable fun s' : S ↦ ∫⁻ s'', W s'' ∂(stateKernel mdp π s') :=
    hW_meas.lintegral_kernel
  have hiter : ∀ N : ℕ,
      W s ≤ (∑ k ∈ Finset.range N,
          ENNReal.ofReal (mdp.discount ^ k) * ∫⁻ s', stepCost s' ∂(iterStateKernel mdp π k s)) +
        ENNReal.ofReal (mdp.discount ^ N) * ∫⁻ s', W s' ∂(iterStateKernel mdp π N s) := by
    intro N
    induction N with
    | zero =>
        rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, ENNReal.ofReal_one, one_mul,
          iterStateKernel_zero, Kernel.id_apply, lintegral_dirac' _ hW_meas]
    | succ N ih =>
        have hstep_k : ∫⁻ s', W s' ∂(iterStateKernel mdp π N s) ≤
            (∫⁻ s', stepCost s' ∂(iterStateKernel mdp π N s)) +
              ENNReal.ofReal mdp.discount *
                ∫⁻ s'', W s'' ∂(iterStateKernel mdp π (N + 1) s) := by
          calc ∫⁻ s', W s' ∂(iterStateKernel mdp π N s)
              ≤ ∫⁻ s', (stepCost s' +
                  ENNReal.ofReal mdp.discount * ∫⁻ s'', W s'' ∂(stateKernel mdp π s'))
                  ∂(iterStateKernel mdp π N s) := lintegral_mono hstep_ineq
            _ = (∫⁻ s', stepCost s' ∂(iterStateKernel mdp π N s)) +
                  ENNReal.ofReal mdp.discount *
                    ∫⁻ s', (∫⁻ s'', W s'' ∂(stateKernel mdp π s'))
                      ∂(iterStateKernel mdp π N s) := by
                rw [lintegral_add_left hstep_meas, lintegral_const_mul _ hnext_meas]
            _ = (∫⁻ s', stepCost s' ∂(iterStateKernel mdp π N s)) +
                  ENNReal.ofReal mdp.discount *
                    ∫⁻ s'', W s'' ∂(iterStateKernel mdp π (N + 1) s) := by
                rw [iterStateKernel_succ, Kernel.lintegral_comp _ _ _ hW_meas]
        have hmul_k := mul_le_mul_right hstep_k (ENNReal.ofReal (mdp.discount ^ N))
        rw [mul_add, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg mdp.discount_pos.le N), ← pow_succ] at hmul_k
        refine ih.trans ?_
        rw [Finset.sum_range_succ, add_assoc]
        exact add_le_add le_rfl hmul_k
  set B := ‖optBellmanValue mdp‖ + C₀
  have hB_nn : 0 ≤ B := add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) h1γ.le)
  have hW_le_B : ∀ s' : S, W s' ≤ ENNReal.ofReal B := fun s' ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have h := (optBellmanValue mdp).norm_coe_le_norm s'
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).2]
  set I := ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
    ∂mdpTrajMeasure mdp π s
  have hI_eq : I = ∑' k : ℕ,
      ENNReal.ofReal (mdp.discount ^ k) * ∫⁻ s', stepCost s' ∂(iterStateKernel mdp π k s) := by
    simpa [I, stepCost] using lintegral_mdpTrajMeasure_tsum mdp π s
  have hbound : ∀ N : ℕ, W s ≤ I + ENNReal.ofReal (mdp.discount ^ N * B) := fun N ↦ by
    have hsum_le : (∑ k ∈ Finset.range N,
        ENNReal.ofReal (mdp.discount ^ k) *
          ∫⁻ s', stepCost s' ∂(iterStateKernel mdp π k s)) ≤ I := by
      rw [hI_eq]
      exact sum_le_tsum (Finset.range N)
    have hrem_le : ENNReal.ofReal (mdp.discount ^ N) * ∫⁻ s', W s' ∂(iterStateKernel mdp π N s) ≤
        ENNReal.ofReal (mdp.discount ^ N * B) := by
      calc ENNReal.ofReal (mdp.discount ^ N) * ∫⁻ s', W s' ∂(iterStateKernel mdp π N s)
          ≤ ENNReal.ofReal (mdp.discount ^ N) *
              ∫⁻ _, ENNReal.ofReal B ∂(iterStateKernel mdp π N s) :=
            mul_le_mul_right (lintegral_mono hW_le_B) _
        _ = ENNReal.ofReal (mdp.discount ^ N) * ENNReal.ofReal B := by simp
        _ = ENNReal.ofReal (mdp.discount ^ N * B) :=
            (ENNReal.ofReal_mul (pow_nonneg mdp.discount_pos.le N)).symm
    exact (hiter N).trans (add_le_add hsum_le hrem_le)
  have htend_rem : Tendsto (fun N : ℕ ↦ I + ENNReal.ofReal (mdp.discount ^ N * B)) atTop (𝓝 I) := by
    have h0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (mdp.discount ^ N * B)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one mdp.discount_pos.le
        mdp.discount_lt_one).mul_const B
    simpa using tendsto_const_nhds.add h0
  have hW_le_I : W s ≤ I := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rem hbound
  have hcoe_le : (W s : EReal) ≤ (I : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hW_le_I
  have hW_coe : (W s : EReal) = ((optBellmanValue mdp s + C₀ : ℝ) : EReal) := by
    simp only [W]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hV_nn s)]
  rw [hW_coe] at hcoe_le
  rw [extValueFn_def]
  change (optBellmanValue mdp s : EReal) ≤ (I : EReal) - (C₀ : EReal)
  have hadd := add_le_add_right hcoe_le (-(C₀ : EReal))
  rw [show -(C₀ : EReal) + ((optBellmanValue mdp s + C₀ : ℝ) : EReal) =
      (optBellmanValue mdp s : EReal) by
    rw [add_comm, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring] at hadd
  exact hadd.trans_eq (by rw [add_comm, sub_eq_add_neg])

/-- `optPolicy mdp` has uniformly bounded action entropy (`HasBoundedActionEntropy`). -/
theorem hasBoundedActionEntropy_optPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) : HasBoundedActionEntropy (optPolicy mdp) := by
  set B := (‖optQValue mdp‖ + ‖optBellmanValue mdp‖) / mdp.tau
  have hB_nn : 0 ≤ B := div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) mdp.tau_pos.le
  have hac : ∀ s : S, optPolicy mdp s ≪ actionLebesgue M := fun s ↦ by
    rw [optPolicy_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hllr_bdd : ∀ s : S, ∀ᵐ a ∂actionLebesgue M,
      |llr (optPolicy mdp s) (actionLebesgue M) a| ≤ B := fun s ↦ by
    filter_upwards [llr_optPolicy_ae_eq mdp s] with a ha
    rw [ha, abs_div, abs_neg, abs_of_pos mdp.tau_pos]
    refine div_le_div_of_nonneg_right ?_ mdp.tau_pos.le
    calc |optQValue mdp (s, a) - optBellmanValue mdp s|
        ≤ |optQValue mdp (s, a)| + |optBellmanValue mdp s| := abs_sub _ _
      _ ≤ ‖optQValue mdp‖ + ‖optBellmanValue mdp‖ :=
          add_le_add ((optQValue mdp).norm_coe_le_norm (s, a))
            ((optBellmanValue mdp).norm_coe_le_norm s)
  have hllr_int : ∀ s : S,
      Integrable (llr (optPolicy mdp s) (actionLebesgue M)) (optPolicy mdp s) := by
    intro s
    have hmeas :
        AEStronglyMeasurable (llr (optPolicy mdp s) (actionLebesgue M)) (optPolicy mdp s) :=
      (measurable_llr _ _).aestronglyMeasurable
    refine Integrable.of_bound hmeas B ?_
    exact (hac s).ae_le (by
      filter_upwards [hllr_bdd s] with a ha
      rwa [Real.norm_eq_abs])
  have hfin : ∀ s : S, klDiv (optPolicy mdp s) (actionLebesgue M) ≠ ∞ := fun s ↦
    klDiv_ne_top_iff.mpr ⟨hac s, hllr_int s⟩
  refine hasBoundedActionEntropy_iff.mpr ⟨hfin, B, hB_nn, fun s ↦ ?_⟩
  rw [actionEntropy_eq_neg_integral_llr _ (hac s), abs_neg]
  have hbound_ae : ∀ᵐ a ∂(optPolicy mdp s), ‖llr (optPolicy mdp s) (actionLebesgue M) a‖ ≤ B :=
    (hac s).ae_le (by
      filter_upwards [hllr_bdd s] with a ha
      rwa [Real.norm_eq_abs])
  have hle := norm_integral_le_of_norm_le_const (μ := optPolicy mdp s) (C := B) hbound_ae
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hle
  exact hle

/-- `optBellmanValue mdp` satisfies the policy Bellman equation for `optPolicy mdp`, hence equals
`valueFnBorelMap mdp (optPolicy mdp)`. -/
theorem valueFnBorelMap_optPolicy_eq {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) :
    valueFnBorelMap mdp (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp) =
      optBellmanValue mdp := by
  symm
  rw [← eq_valueFnBorelMap_iff]
  intro s
  have hπ := hasBoundedActionEntropy_iff.mp (hasBoundedActionEntropy_optPolicy mdp)
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp (hπ.1 s)
  have hQ_eq : ∀ a : ActionSpace M, bellmanQMap mdp (optBellmanValue mdp) (s, a) =
      optQValue mdp (s, a) := fun a ↦ by
    rw [bellmanQMap_apply, optQValue_apply]
  have hQ_int : Integrable (fun a ↦ optQValue mdp (s, a)) (optPolicy mdp s) :=
    (((optQValue mdp).compL (Prod.mk s)
      (measurable_const.prodMk measurable_id)).integrable (optPolicy mdp s)).congr
      (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply (Prod.mk s) _ (optQValue mdp) a)
  have hae : (fun a ↦ optQValue mdp (s, a) +
      mdp.tau * llr (optPolicy mdp s) (actionLebesgue M) a) =ᵐ[optPolicy mdp s]
      fun _ ↦ optBellmanValue mdp s := by
    refine hac.ae_le ?_
    filter_upwards [llr_optPolicy_ae_eq mdp s] with a ha
    rw [ha]
    have htau := mdp.tau_pos.ne'
    field_simp
    ring
  calc optBellmanValue mdp s
      = ∫ _, optBellmanValue mdp s ∂(optPolicy mdp s) := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ = ∫ a, (optQValue mdp (s, a) + mdp.tau * llr (optPolicy mdp s) (actionLebesgue M) a)
          ∂(optPolicy mdp s) := (integral_congr_ae hae).symm
    _ = (∫ a, optQValue mdp (s, a) ∂(optPolicy mdp s)) +
          mdp.tau * ∫ a, llr (optPolicy mdp s) (actionLebesgue M) a ∂(optPolicy mdp s) := by
        rw [integral_add hQ_int (hllr_int.const_mul mdp.tau), integral_const_mul]
    _ = (∫ a, bellmanQMap mdp (optBellmanValue mdp) (s, a) ∂(optPolicy mdp s)) -
          mdp.tau * actionEntropy (optPolicy mdp s) := by
        simp_rw [hQ_eq]
        rw [actionEntropy_eq_neg_integral_llr _ hac]
        ring

/-- **Theorem 4**:
$V_\tau^{\pi^*}(s) = V_\tau^*(s)$ everywhere. -/
@[simp]
theorem valueFn_optPolicy_eq_optBellmanValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) :
    valueFn mdp (optPolicy mdp) s = optBellmanValue mdp s := by
  rw [← valueFnBorelMap_apply mdp (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp) s,
    valueFnBorelMap_optPolicy_eq mdp]

/-- **Theorem 4**:
$Q_\tau^{\pi^*}(s, a) = Q_\tau^*(s, a)$ everywhere. -/
@[simp]
theorem qValueFn_optPolicy_eq_optQValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (sa : S × ActionSpace M) :
    qValueFn mdp (optPolicy mdp) sa = optQValue mdp sa := by
  rw [qValueFn_def, optQValue_apply]
  simp_rw [valueFn_optPolicy_eq_optBellmanValue mdp]

/-- **Theorem 4, statewise trajectory optimality**:
for every Markov policy $\pi$, $V_\tau^{\pi^*}(s) \le V_\tau^\pi(s)$ in `EReal`. -/
theorem extValueFn_optPolicy_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    extValueFn mdp (optPolicy mdp) s ≤ extValueFn mdp π s := by
  rw [extValueFn_eq_coe_valueFn mdp (optPolicy mdp) (hasBoundedActionEntropy_optPolicy mdp) s,
    valueFn_optPolicy_eq_optBellmanValue]
  exact coe_optBellmanValue_le_extValueFn mdp π s

/-- **Theorem 4, integrated optimality**:
for every finite initial measure $\rho$ and every Markov policy $\pi$,
$V_\tau^{\pi^*}(\rho) \le V_\tau^\pi(\rho)$ in `EReal`. -/
theorem extExpectedValue_optPolicy_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsFiniteMeasure ρ]
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] :
    extExpectedValue mdp (optPolicy mdp) ρ ≤ extExpectedValue mdp π ρ := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  set C₀ := ‖mdp.cost‖ / (1 - mdp.discount)
  have hpt : ∀ s : S,
      ENNReal.ofReal (optBellmanValue mdp s + C₀) ≤
        ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
          ∂mdpTrajMeasure mdp π s := by
    intro s
    have hle := coe_optBellmanValue_le_extValueFn mdp π s
    rw [extValueFn_def] at hle
    set I := ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
      ∂mdpTrajMeasure mdp π s
    have hadd := add_le_add_right hle (C₀ : EReal)
    have hsub_add : ((I : EReal) - (C₀ : EReal)) + (C₀ : EReal) = (I : EReal) := by
      cases I with
      | top => simp [EReal.coe_ennreal_top]
      | coe r =>
          rw [← EReal.coe_ennreal_toReal (x := (r : ℝ≥0∞)) ENNReal.coe_ne_top, ← EReal.coe_sub,
            ← EReal.coe_add, sub_add_cancel]
    have hV_nn : 0 ≤ optBellmanValue mdp s + C₀ := by
      have hlo : -C₀ ≤ optBellmanValue mdp s := by
        simpa [C₀, neg_div] using neg_norm_div_le_optBellmanValue mdp s
      linarith
    have hleI : (ENNReal.ofReal (optBellmanValue mdp s + C₀) : EReal) ≤ (I : EReal) := by
      calc (ENNReal.ofReal (optBellmanValue mdp s + C₀) : EReal)
          = ((optBellmanValue mdp s + C₀ : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hV_nn]
        _ = (C₀ : EReal) + (optBellmanValue mdp s : EReal) := by
            rw [← EReal.coe_add]; congr 1; ring
        _ ≤ (C₀ : EReal) + ((I : EReal) - (C₀ : EReal)) := hadd
        _ = ((I : EReal) - (C₀ : EReal)) + (C₀ : EReal) := add_comm _ _
        _ = (I : EReal) := hsub_add
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hleI
  have hπstar := hasBoundedActionEntropy_optPolicy mdp
  rw [extExpectedValue_eq_coe_expectedValue mdp (optPolicy mdp) hπstar ρ,
    expectedValue_def, extExpectedValue_def]
  have hint_opt : Integrable (fun s ↦ valueFn mdp (optPolicy mdp) s + C₀) ρ := by
    have hfun : (fun s ↦ valueFn mdp (optPolicy mdp) s + C₀) =
        fun s ↦ optBellmanValue mdp s + C₀ := by
      ext s; rw [valueFn_optPolicy_eq_optBellmanValue]
    rw [hfun]
    exact (optBellmanValue mdp).integrable ρ |>.add (integrable_const C₀)
  have hnn_opt : ∀ s : S, 0 ≤ valueFn mdp (optPolicy mdp) s + C₀ := fun s ↦ by
    rw [valueFn_optPolicy_eq_optBellmanValue]
    have hlo : -C₀ ≤ optBellmanValue mdp s := by
      simpa [C₀, neg_div] using neg_norm_div_le_optBellmanValue mdp s
    linarith
  have hnn_int : 0 ≤ ∫ s, (valueFn mdp (optPolicy mdp) s + C₀) ∂ρ := integral_nonneg hnn_opt
  have hlint_le : ENNReal.ofReal (∫ s, (valueFn mdp (optPolicy mdp) s + C₀) ∂ρ) ≤
      ∫⁻ s, ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
        ∂mdpTrajMeasure mdp π s ∂ρ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_opt (Eventually.of_forall hnn_opt)]
    refine lintegral_mono fun s ↦ ?_
    rw [valueFn_optPolicy_eq_optBellmanValue]
    exact hpt s
  have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_le
  rw [EReal.coe_ennreal_ofReal, max_eq_left hnn_int] at hcoe
  have hval_int : Integrable (fun s ↦ valueFn mdp (optPolicy mdp) s) ρ := by
    rw [show (fun s ↦ valueFn mdp (optPolicy mdp) s) = optBellmanValue mdp from
      funext (valueFn_optPolicy_eq_optBellmanValue mdp)]
    exact (optBellmanValue mdp).integrable ρ
  have hint_lhs : ((∫ s, valueFn mdp (optPolicy mdp) s ∂ρ : ℝ) : EReal) =
      ((∫ s, (valueFn mdp (optPolicy mdp) s + C₀) ∂ρ : ℝ) : EReal) -
        ((ρ.real univ * C₀ : ℝ) : EReal) := by
    rw [← EReal.coe_sub, integral_add hval_int (integrable_const C₀), integral_const,
      smul_eq_mul, add_sub_cancel_right]
  rw [hint_lhs]
  exact EReal.sub_le_sub hcoe le_rfl

/-- **Theorem 4, variational optimality**:
$V_\tau^*(\rho) = V_\tau^{\pi^*}(\rho)$ (`optExtExpectedValue`). -/
theorem optExtExpectedValue_eq_expectedValue_optPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsFiniteMeasure ρ] :
    optExtExpectedValue mdp ρ = (expectedValue mdp (optPolicy mdp) ρ : EReal) := by
  rw [optExtExpectedValue_def]
  apply le_antisymm
  · exact (iInf₂_le (optPolicy mdp) (inferInstance : IsMarkovKernel (optPolicy mdp))).trans
      (le_of_eq (extExpectedValue_eq_coe_expectedValue mdp (optPolicy mdp)
        (hasBoundedActionEntropy_optPolicy mdp) ρ))
  · refine le_iInf₂ fun π hπ ↦ ?_
    rw [← extExpectedValue_eq_coe_expectedValue mdp (optPolicy mdp)
      (hasBoundedActionEntropy_optPolicy mdp) ρ]
    exact extExpectedValue_optPolicy_le mdp ρ π

/-- Real-valued policy optimality $V_\tau^{\pi^*}(\rho) \le V_\tau^\pi(\rho)$ for bounded-entropy
policies. -/
theorem expectedValue_optPolicy_le_expectedValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsFiniteMeasure ρ]
    (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (hπ : HasBoundedActionEntropy π) :
    expectedValue mdp (optPolicy mdp) ρ ≤ expectedValue mdp π ρ := by
  have h := extExpectedValue_optPolicy_le mdp ρ π
  rw [extExpectedValue_eq_coe_expectedValue mdp (optPolicy mdp)
      (hasBoundedActionEntropy_optPolicy mdp) ρ,
    extExpectedValue_eq_coe_expectedValue mdp π hπ ρ] at h
  exact EReal.coe_le_coe_iff.mp h

end Papers.arxiv_2609_35466
