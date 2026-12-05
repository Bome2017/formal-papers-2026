module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.ServiceCriterion

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mixtures of Exponential Service Distributions

Formalizes Corollary 6.3 (`\label{cor:exponential}`, `\eqref{eq:exponentialfilter}`) of Shmalo
(`arXiv:2609.25084v1`):

- `exponential_mixture_service_criterion` (`\label{cor:exponential}`,
  `\eqref{eq:exponentialfilter}`): for a mixture of exponential service distributions
  `ℙ(B > u) = ∫_{(0,∞)} e^{-qu} ν(dq)` with `∫ q⁻² ν(dq) < ∞`,
  `H_B(s) = ∫_{(0,∞)} (q² + s²)⁻¹ ν(dq)` is nonincreasing on `[0, ∞)`, so the equivalent
  conditions of `universal_second_order_service_criterion` hold.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

private lemma setIntegral_Ioi_exp_mul_cos {q s : ℝ} (hq : 0 < q) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-q * u) * Real.cos (s * u)) = q / (q ^ 2 + s ^ 2) := by
  let a : ℂ := -(q : ℂ) + (s : ℂ) * Complex.I
  have ha : a.re < 0 := by simp [a, hq]
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  have heval := integral_exp_mul_complex_Ioi ha 0
  have hre : (∫ u in Set.Ioi (0 : ℝ), (Complex.exp (a * (u : ℂ))).re) =
      (∫ u in Set.Ioi (0 : ℝ), Complex.exp (a * (u : ℂ))).re := by
    have hc := Complex.reCLM.integral_comp_comm hint
    dsimp [Complex.reCLM] at hc
    exact hc
  have hpt (u : ℝ) : (Complex.exp (a * (u : ℂ))).re = Real.exp (-q * u) * Real.cos (s * u) := by
    have harg : a * (u : ℂ) = ((-q * u : ℝ) : ℂ) + ((s * u : ℝ) : ℂ) * Complex.I := by
      dsimp [a]; push_cast; ring
    rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  simp_rw [hpt] at hre
  rw [hre, heval]
  have ha_ne : a ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp [a] at hre0
    linarith
  have hconj : a * starRingEnd ℂ a = ((q ^ 2 + s ^ 2 : ℝ) : ℂ) := by
    dsimp [a]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    calc (-↑q + ↑s * Complex.I) * (-↑q + ↑s * -Complex.I)
        = ↑q ^ 2 - ↑s ^ 2 * Complex.I ^ 2 := by ring
      _ = ↑q ^ 2 + ↑s ^ 2 := by rw [Complex.I_sq]; ring
  have hdiv : -Complex.exp (a * ((0 : ℝ) : ℂ)) / a =
      (-(starRingEnd ℂ a)) / ((q ^ 2 + s ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← hconj]
    have hstar_ne : starRingEnd ℂ a ≠ 0 := star_ne_zero.mpr ha_ne
    field_simp [ha_ne, hstar_ne]
  rw [hdiv, Complex.div_ofReal_re]
  dsimp [a]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Mixtures of exponential service distributions (`\label{cor:exponential}`,
`\eqref{eq:exponentialfilter}`): if `ℙ(B > u) = ∫ e^{-q u} ν(dq)` for `u ≥ 0` where `ν` is a
probability measure on `(0, ∞)` with `∫ q⁻² ν(dq) < ∞`, then `0 < 𝔼[B]`, `𝔼[B²] < ∞`,
`H_B(s) = ∫ (q² + s²)⁻¹ ν(dq)` for all `s : ℝ`, and `H_B` is nonincreasing on `[0, ∞)`. -/
theorem exponential_mixture_service_criterion
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (ν_rate : Measure ℝ) [IsProbabilityMeasure ν_rate]
    (hν_pos : ∀ᵐ q ∂ν_rate, 0 < q)
    (hν_inv_sq : Integrable (fun q : ℝ ↦ q⁻¹ ^ 2) ν_rate)
    (hsurv : ∀ u : ℝ, 0 ≤ u → ν_B (Set.Ioi u) = ENNReal.ofReal (∫ q, Real.exp (-q * u) ∂ν_rate)) :
    (0 < ∫ b, b ∂ν_B) ∧
    Integrable (fun b : ℝ ↦ b ^ 2) ν_B ∧
    (∀ s : ℝ, serviceSpectralMultiplier ν_B s = ∫ q, 1 / (q ^ 2 + s ^ 2) ∂ν_rate) ∧
    AntitoneOn (serviceSpectralMultiplier ν_B) (Set.Ici 0) := by
  have hq_inv : Integrable (fun q : ℝ ↦ q⁻¹) ν_rate := by
    refine ((integrable_const (1 : ℝ)).add hν_inv_sq).mono'
      measurable_id.inv.aestronglyMeasurable ?_
    filter_upwards [hν_pos] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (q⁻¹ - 1)]
  have hq_exp_int (t : ℝ) (ht : 0 ≤ t) : Integrable (fun q : ℝ ↦ Real.exp (-q * t)) ν_rate := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp (measurable_id.neg.mul measurable_const)).aestronglyMeasurable ?_
    filter_upwards [hν_pos] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hk_eq (u : ℝ) (hu : 0 ≤ u) :
      Integrable (fun b : ℝ ↦ max 0 (b - u)) ν_B ∧
      serviceResidualKernel ν_B u = ∫ q, Real.exp (-q * u) / q ∂ν_rate := by
    let g_q : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q)
    have hg_nn : ∀ q : ℝ, 0 ≤ g_q q := by
      intro q
      dsimp [g_q]
      rw [Set.indicator_apply]
      split_ifs with hq
      · exact div_nonneg (Real.exp_nonneg _) (Set.mem_Ioi.mp hq).le
      · exact le_rfl
    have hg_ae : g_q =ᵐ[ν_rate] fun q : ℝ ↦ Real.exp (-q * u) / q := by
      filter_upwards [hν_pos] with q hq
      exact Set.indicator_of_mem (Set.mem_Ioi.mpr hq) _
    have hg_int : Integrable g_q ν_rate := by
      refine hq_inv.mono'
        (((Real.measurable_exp.comp (measurable_id.neg.mul measurable_const)).div
          measurable_id).indicator measurableSet_Ioi).aestronglyMeasurable ?_
      filter_upwards [hν_pos] with q hq
      have hq_mem : g_q q = Real.exp (-q * u) / q := Set.indicator_of_mem (Set.mem_Ioi.mpr hq) _
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn q), hq_mem, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hq.le)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have hlayer_b (b : ℝ) :
        ENNReal.ofReal (max 0 (b - u)) =
          ∫⁻ t in Set.Ioi u, (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) b := by
      have hind_eq :
          (fun t : ℝ ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) b) =
            (Set.Iio b).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext t
        simp [Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio]
      rw [hind_eq, lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Iio]
      by_cases hub : u ≤ b
      · have hinter : Set.Iio b ∩ Set.Ioi u = Set.Ioo u b := by
          ext t; simp [and_comm]
        rw [hinter, Real.volume_Ioo, max_eq_right (sub_nonneg.mpr hub)]
      · have hbu : b < u := lt_of_not_ge hub
        have hinter : Set.Iio b ∩ Set.Ioi u = ∅ := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 h2; linarith
        rw [hinter, measure_empty, max_eq_left (sub_nonpos.mpr hbu.le), ENNReal.ofReal_zero]
    have hton_lhs :
        (∫⁻ b, ENNReal.ofReal (max 0 (b - u)) ∂ν_B) =
          ∫⁻ t in Set.Ioi u, ν_B (Set.Ioi t) := by
      simp_rw [hlayer_b]
      have hm_ind : Measurable
          (Function.uncurry fun (b t : ℝ) ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) b) := by
        have hset : {p : ℝ × ℝ | p.2 < p.1} = {p : ℝ × ℝ | p.2 - p.1 < 0} := by
          ext p; simp
        have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := by
          rw [hset]; exact measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const
        have hfun :
            (Function.uncurry fun (b t : ℝ) ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) b) =
              ({p : ℝ × ℝ | p.2 < p.1}.indicator fun _ ↦ (1 : ℝ≥0∞)) := by
          ext ⟨b, t⟩; simp [Set.indicator_apply]
        rw [hfun]
        exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hmeas_set
      rw [lintegral_lintegral_swap hm_ind.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [lintegral_indicator measurableSet_Ioi]; simp
    have hton_rhs :
        (∫⁻ t in Set.Ioi u, ν_B (Set.Ioi t)) = ENNReal.ofReal (∫ q, g_q q ∂ν_rate) := by
      have hsub : (∫⁻ t in Set.Ioi u, ν_B (Set.Ioi t)) =
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (∫ q, Real.exp (-q * t) ∂ν_rate) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        exact hsurv t (le_trans hu (Set.mem_Ioi.mp ht).le)
      rw [hsub]
      have hrewrite_t : ∀ t ∈ Set.Ioi u,
          ENNReal.ofReal (∫ q, Real.exp (-q * t) ∂ν_rate) =
            ∫⁻ q, ENNReal.ofReal (Real.exp (-q * t)) ∂ν_rate := fun t ht ↦
        ofReal_integral_eq_lintegral_ofReal
          (hq_exp_int t (le_trans hu (Set.mem_Ioi.mp ht).le))
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      have hm_qt : Measurable
          (Function.uncurry fun (t q : ℝ) ↦ ENNReal.ofReal (Real.exp (-q * t))) :=
        ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_snd.neg.mul measurable_fst))
      rw [setLIntegral_congr_fun measurableSet_Ioi hrewrite_t,
        lintegral_lintegral_swap hm_qt.aemeasurable]
      have hinner_q : ∀ᵐ q ∂ν_rate,
          (∫⁻ t in Set.Ioi u, ENNReal.ofReal (Real.exp (-q * t))) = ENNReal.ofReal (g_q q) := by
        filter_upwards [hν_pos] with q hq
        have hint_t := integrableOn_exp_mul_Ioi (a := -q) (by linarith) u
        have heval_t := integral_exp_mul_Ioi (a := -q) (by linarith) u
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _), heval_t]
        congr 1
        dsimp [g_q]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq)]
        field_simp [hq.ne']
      rw [lintegral_congr_ae hinner_q,
        ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    have hint_max : Integrable (fun b : ℝ ↦ max 0 (b - u)) ν_B := by
      refine ⟨(measurable_const.max (measurable_id.sub measurable_const)).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq_n : (∫⁻ b, ‖max 0 (b - u)‖ₑ ∂ν_B) = ∫⁻ b, ENNReal.ofReal (max 0 (b - u)) ∂ν_B := by
        refine lintegral_congr fun b ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_left _ _)]
      rw [heq_n, hton_lhs, hton_rhs]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_max, ?_⟩
    have hfin_eq := hton_lhs.trans hton_rhs
    rw [← ofReal_integral_eq_lintegral_ofReal hint_max
      (ae_of_all _ fun _ : ℝ ↦ le_max_left (0 : ℝ) _)] at hfin_eq
    have heq_real := (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ : ℝ ↦ le_max_left (0 : ℝ) _)
      (integral_nonneg hg_nn)).mp hfin_eq
    rw [serviceResidualKernel_apply, heq_real]
    exact integral_congr_ae hg_ae
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    have hlayer_sq (b : ℝ) (hb : 0 ≤ b) :
        ENNReal.ofReal (b ^ 2) = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * max 0 (b - u)) := by
      have hint_u : IntegrableOn (fun u : ℝ ↦ 2 * max 0 (b - u)) (Set.Ioi (0 : ℝ)) volume := by
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b :=
          (Set.Ioc_union_Ioi_eq_Ioi hb).symm
        rw [hunion]
        refine IntegrableOn.union
          (by fun_prop : Continuous fun u : ℝ ↦ 2 * max 0 (b - u)).integrableOn_Ioc
          ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
            (fun u hu ↦ by
              rw [max_eq_left (sub_nonpos.mpr (Set.mem_Ioi.mp hu).le), mul_zero])
            measurableSet_Ioi)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (le_max_left _ _))]
      congr 1
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b :=
        (Set.Ioc_union_Ioi_eq_Ioi hb).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (by fun_prop : Continuous fun u : ℝ ↦ 2 * max 0 (b - u)).integrableOn_Ioc
        ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
          (fun u hu ↦ by
            rw [max_eq_left (sub_nonpos.mpr (Set.mem_Ioi.mp hu).le), mul_zero])
          measurableSet_Ioi)]
      have hzero : (∫ u in Set.Ioi b, 2 * max 0 (b - u)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          rw [max_eq_left (sub_nonpos.mpr (Set.mem_Ioi.mp hu).le), mul_zero]
      rw [hzero, add_zero, ← intervalIntegral.integral_of_le hb]
      have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) b, 2 * max 0 (b - u) = 2 * b - 2 * u := by
        intro u hu
        rw [Set.uIcc_of_le hb] at hu
        rw [max_eq_right (sub_nonneg.mpr hu.2)]; ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub (f := fun _ ↦ 2 * b) (g := fun u ↦ 2 * u)
          (continuous_const.intervalIntegrable 0 b)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 b),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      ring
    have hm_bu : Measurable
        (Function.uncurry fun (b u : ℝ) ↦ ENNReal.ofReal (2 * max 0 (b - u))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_const.max (measurable_fst.sub measurable_snd)))
    have hton_sq :
        (∫⁻ b, ENNReal.ofReal (b ^ 2) ∂ν_B) =
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * serviceResidualKernel ν_B u) := by
      rw [lintegral_congr_ae (hB_nn.mono fun b hb ↦ hlayer_sq b hb),
        lintegral_lintegral_swap hm_bu.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hint_2m : Integrable (fun b : ℝ ↦ 2 * max 0 (b - u)) ν_B :=
        (hk_eq u (Set.mem_Ioi.mp hu).le).1.const_mul 2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_2m
        (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (le_max_left _ _)),
        integral_const_mul, serviceResidualKernel_apply]
    have hfin_sq : (∫⁻ b, ENNReal.ofReal (b ^ 2) ∂ν_B) < ⊤ := by
      rw [hton_sq]
      have hrew_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * serviceResidualKernel ν_B u) =
            ∫⁻ q, ENNReal.ofReal (2 * (Set.Ioi (0 : ℝ)).indicator
              (fun q ↦ Real.exp (-q * u) / q) q) ∂ν_rate := by
        intro u hu
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        rw [(hk_eq u hu_pos.le).2]
        let g2 : ℝ → ℝ :=
          fun q ↦ 2 * (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q
        have hg2_nn : ∀ q : ℝ, 0 ≤ g2 q := by
          intro q
          dsimp [g2]
          rw [Set.indicator_apply]
          split_ifs with hq
          · exact mul_nonneg (by norm_num)
              (div_nonneg (Real.exp_nonneg _) (Set.mem_Ioi.mp hq).le)
          · simp
        have hg2_int : Integrable g2 ν_rate := by
          refine (hq_inv.const_mul 2).mono'
            ((measurable_const.mul
              (((Real.measurable_exp.comp (measurable_id.neg.mul measurable_const)).div
                measurable_id).indicator measurableSet_Ioi)).aestronglyMeasurable) ?_
          filter_upwards [hν_pos] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (hg2_nn q)]
          dsimp [g2]
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq), div_eq_mul_inv]
          have hneg_qu : -q * u ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hu_pos.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (inv_nonneg.mpr hq.le) (Real.exp_le_one_iff.mpr hneg_qu))
            (by norm_num)
        have h2int : 2 * ∫ q, Real.exp (-q * u) / q ∂ν_rate = ∫ q, g2 q ∂ν_rate := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hν_pos] with q hq
          dsimp [g2]
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq)]
        rw [h2int, ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ hg2_nn)]
      have hm_uq : Measurable (Function.uncurry fun (u q : ℝ) ↦
          ENNReal.ofReal (2 * (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (((Real.measurable_exp.comp (measurable_snd.neg.mul measurable_fst)).div
            measurable_snd).indicator (measurableSet_Ioi.preimage measurable_snd)))
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew_u,
        lintegral_lintegral_swap hm_uq.aemeasurable]
      have hinner_q : ∀ᵐ q ∂ν_rate,
          (∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q)) =
          ENNReal.ofReal (2 * q⁻¹ ^ 2) := by
        filter_upwards [hν_pos] with q hq
        have hrew_in : ∀ u ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q) =
            ENNReal.ofReal ((2 / q) * Real.exp (-q * u)) := by
          intro u _
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq)]
          congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew_in,
          ← ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_exp_mul_Ioi (a := -q) (by linarith) 0).const_mul (2 / q))
            (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)),
          integral_const_mul, integral_exp_mul_Ioi (a := -q) (by linarith) 0]
        congr 1
        simp only [mul_zero, Real.exp_zero]
        field_simp [hq.ne']
      rw [lintegral_congr_ae hinner_q,
        ← ofReal_integral_eq_lintegral_ofReal (hν_inv_sq.const_mul 2)
          (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq_n : (∫⁻ b, ‖b ^ 2‖ₑ ∂ν_B) = ∫⁻ b, ENNReal.ofReal (b ^ 2) ∂ν_B := by
      refine lintegral_congr fun b ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg b)]
    rw [heq_n]
    exact hfin_sq
  have hb₁_pos : 0 < ∫ b, b ∂ν_B := by
    have hb₁_eq : (∫ b, b ∂ν_B) = serviceResidualKernel ν_B 0 := by
      rw [serviceResidualKernel_apply]
      refine integral_congr_ae ?_
      filter_upwards [hB_nn] with b hb
      simp [max_eq_right hb]
    rw [hb₁_eq, (hk_eq 0 le_rfl).2]
    have hq_div_eq : (fun q : ℝ ↦ Real.exp (-q * 0) / q) = fun q : ℝ ↦ q⁻¹ := by
      ext q; simp
    rw [hq_div_eq]
    have hsupp_Ioi : ν_rate (Set.Ioi (0 : ℝ)) = 1 := by
      rw [← prob_compl_eq_zero_iff measurableSet_Ioi]
      rw [ae_iff] at hν_pos
      convert hν_pos using 2
      ext q; simp
    have hunion_Ioi : (⋃ N : ℕ, Set.Ioc (0 : ℝ) ((N : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      refine ⟨fun ⟨_, hq0, _⟩ ↦ hq0, fun hq0 ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge q
      exact ⟨N, hq0, by linarith⟩
    have hex_N : ∃ N : ℕ, 0 < ν_rate (Set.Ioc (0 : ℝ) ((N : ℝ) + 1)) := by
      by_contra hall
      push Not at hall
      have h0 : ν_rate (Set.Ioi (0 : ℝ)) = 0 := by
        rw [← hunion_Ioi]
        exact measure_iUnion_null fun N ↦ nonpos_iff_eq_zero.mp (hall N)
      rw [hsupp_Ioi] at h0
      exact one_ne_zero h0
    obtain ⟨N, hN_pos⟩ := hex_N
    have hlow_N : (1 / ((N : ℝ) + 1)) * ν_rate.real (Set.Ioc (0 : ℝ) ((N : ℝ) + 1)) ≤
        ∫ q in Set.Ioc (0 : ℝ) ((N : ℝ) + 1), q⁻¹ ∂ν_rate := by
      have hconst : (1 / ((N : ℝ) + 1)) * ν_rate.real (Set.Ioc (0 : ℝ) ((N : ℝ) + 1)) =
          ∫ _ in Set.Ioc (0 : ℝ) ((N : ℝ) + 1), (1 / ((N : ℝ) + 1)) ∂ν_rate := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν_rate _))
        hq_inv.integrableOn measurableSet_Ioc fun q hq ↦ ?_
      rw [one_div]
      exact inv_anti₀ hq.1 hq.2
    have hset_le : (∫ q in Set.Ioc (0 : ℝ) ((N : ℝ) + 1), q⁻¹ ∂ν_rate) ≤ ∫ q, q⁻¹ ∂ν_rate := by
      refine setIntegral_le_integral hq_inv ?_
      filter_upwards [hν_pos] with q hq
      exact inv_nonneg.mpr hq.le
    have hreal_pos : 0 < ν_rate.real (Set.Ioc (0 : ℝ) ((N : ℝ) + 1)) :=
      ENNReal.toReal_pos hN_pos.ne' (measure_ne_top ν_rate _)
    exact lt_of_lt_of_le (mul_pos (by positivity) hreal_pos) (hlow_N.trans hset_le)
  have hH_eq (s : ℝ) : serviceSpectralMultiplier ν_B s = ∫ q, 1 / (q ^ 2 + s ^ 2) ∂ν_rate := by
    rw [serviceFilter_cosine_eq hB_nn hb₂_int s]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ serviceResidualKernel ν_B u * Real.cos (s * u))
        (fun u : ℝ ↦ ∫ q, (Real.exp (-q * u) / q) * Real.cos (s * u) ∂ν_rate)
        (Set.Ioi 0) := by
      intro u hu
      dsimp only
      rw [(hk_eq u (Set.mem_Ioi.mp hu).le).2, integral_mul_const]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    let μ_u : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    have hm_prod : Measurable (Function.uncurry fun (u q : ℝ) ↦
        (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q * Real.cos (s * u)) :=
      (((Real.measurable_exp.comp (measurable_snd.neg.mul measurable_fst)).div
        measurable_snd).indicator (measurableSet_Ioi.preimage measurable_snd)).mul
        (Real.measurable_cos.comp (measurable_const.mul measurable_fst))
    have hint_prod : Integrable (Function.uncurry fun (u q : ℝ) ↦
        (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q * Real.cos (s * u))
        (μ_u.prod ν_rate) := by
      have hm_dom : Measurable (Function.uncurry fun (u q : ℝ) ↦
          (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q) :=
        ((Real.measurable_exp.comp (measurable_snd.neg.mul measurable_fst)).div
          measurable_snd).indicator (measurableSet_Ioi.preimage measurable_snd)
      have hint_dom : Integrable (Function.uncurry fun (u q : ℝ) ↦
          (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q) (μ_u.prod ν_rate) := by
        rw [integrable_prod_iff' hm_dom.aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun q ↦ ?_, ?_⟩
        · change IntegrableOn
              (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q)
              (Set.Ioi 0) volume
          by_cases hq : 0 < q
          · have heq : (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q) =
                fun u : ℝ ↦ (1 / q) * Real.exp (-q * u) := by
              ext u; rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq)]; ring
            rw [heq]
            exact (integrableOn_exp_mul_Ioi (a := -q) (by linarith) 0).const_mul (1 / q)
          · have heq : (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q) =
                fun _ ↦ 0 := by
              ext u; rw [Set.indicator_of_notMem hq]
            rw [heq]; exact integrableOn_zero
        · change Integrable (fun q : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
              ‖(Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q‖) ν_rate
          have hm_int_q : Measurable (fun q : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
              ‖(Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q‖) :=
            (hm_dom.norm.stronglyMeasurable.integral_prod_left' (μ := μ_u)).measurable
          refine hν_inv_sq.mono' hm_int_q.aestronglyMeasurable ?_
          filter_upwards [hν_pos] with q hq
          have heq : (∫ u in Set.Ioi (0 : ℝ),
              ‖(Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q‖) = q⁻¹ ^ 2 := by
            have h1 : ∀ u ∈ Set.Ioi (0 : ℝ),
                ‖(Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q‖ =
                  (1 / q) * Real.exp (-q * u) := by
              intro u _
              rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq), Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hq.le)]
              ring
            rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
              integral_exp_mul_Ioi (a := -q) (by linarith) 0]
            simp only [mul_zero, Real.exp_zero]
            field_simp [hq.ne']
          rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine hint_dom.mono' hm_prod.aestronglyMeasurable (Eventually.of_forall fun ⟨u, q⟩ ↦ ?_)
      dsimp [Function.uncurry]
      have hnn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q := by
        rw [Set.indicator_apply]
        split_ifs with hq
        · exact div_nonneg (Real.exp_nonneg _) (Set.mem_Ioi.mp hq).le
        · exact le_rfl
      rw [abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    have h_lhs_eq :
        (∫ u in Set.Ioi (0 : ℝ), ∫ q, (Real.exp (-q * u) / q) * Real.cos (s * u) ∂ν_rate) =
        ∫ u in Set.Ioi (0 : ℝ), ∫ q,
          (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q *
            Real.cos (s * u) ∂ν_rate := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [hν_pos] with q hq
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq)]
    have hswap := integral_integral_swap hint_prod
    dsimp [Function.uncurry, μ_u] at hswap
    rw [h_lhs_eq]
    change (∫ x in Set.Ioi (0 : ℝ), ∫ y,
        (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * x) / q) y * Real.cos (s * x)
        ∂ν_rate ∂volume) = _
    rw [hswap]
    refine integral_congr_ae ?_
    filter_upwards [hν_pos] with q hq
    have h1 : ∀ u ∈ Set.Ioi (0 : ℝ),
        (Set.Ioi (0 : ℝ)).indicator (fun q ↦ Real.exp (-q * u) / q) q * Real.cos (s * u) =
          (1 / q) * (Real.exp (-q * u) * Real.cos (s * u)) := by
      intro u _
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hq)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      setIntegral_Ioi_exp_mul_cos hq]
    field_simp [hq.ne']
  refine ⟨hb₁_pos, hb₂_int, hH_eq, ?_⟩
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [hH_eq s₁, hH_eq s₂]
  have hint_s (s : ℝ) : Integrable (fun q : ℝ ↦ 1 / (q ^ 2 + s ^ 2)) ν_rate := by
    have hm_s : Measurable (fun q : ℝ ↦ 1 / (q ^ 2 + s ^ 2)) :=
      measurable_const.div ((measurable_id.pow_const 2).add measurable_const)
    refine hν_inv_sq.mono' hm_s.aestronglyMeasurable ?_
    filter_upwards [hν_pos] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, ← one_div]
    have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
    have hden : q ^ 2 ≤ q ^ 2 + s ^ 2 := by nlinarith [sq_nonneg s]
    gcongr
  refine integral_mono_ae (hint_s s₂) (hint_s s₁) ?_
  filter_upwards [hν_pos] with q hq
  have hs₁_nn : 0 ≤ s₁ := Set.mem_Ici.mp hs₁
  have hs₂_nn : 0 ≤ s₂ := Set.mem_Ici.mp hs₂
  have hden1 : 0 < q ^ 2 + s₁ ^ 2 := by positivity
  have hden12 : q ^ 2 + s₁ ^ 2 ≤ q ^ 2 + s₂ ^ 2 := by nlinarith
  gcongr

end Papers.arxiv_2609_25084
