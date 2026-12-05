module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DigammaInequalities
public import Papers.arxiv_2605_11973.UnimodalCriteria
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.HalfStudentT.Basic

/-!
# Examples 2.4 and 2.5: Gamma and Half-Student Comparisons

Formalizes the worked applications in Section 2.1 of Zakaria Derbazi,
*"Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions"* (`arXiv:2605.11973`):

* Example 2.4: `ex_gamma_relativeLogConcave_iff`,
  `ex_gamma_stoch_and_hr_iff`.
* Example 2.5: `ex_halfStudent_unimodal_and_not_lc`,
  `ex_halfStudent_stoch_and_hr`.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.Order ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11973

/-! ### Example 2.4: Gamma versus Gamma -/

section GammaExample

/-- `ℝ≥0`-valued version of the Gamma density supported strictly on `(0, ∞)` (zero at `0`
even when `a = 1`, which agrees a.e. with `gammaPDFReal a r`). -/
noncomputable def gammaDensityNNReal (a r x : ℝ) : ℝ≥0 :=
  if 0 < x then Real.toNNReal (gammaPDFReal a r x) else 0

lemma measurable_gammaDensityNNReal (a r : ℝ) : Measurable (gammaDensityNNReal a r) :=
  Measurable.ite measurableSet_Ioi (measurable_gammaPDFReal a r).real_toNNReal measurable_const

lemma gammaDensityNNReal_eq_zero_of_not_pos {a r x : ℝ} (hx : ¬ 0 < x) :
    gammaDensityNNReal a r x = 0 :=
  ite_eq_right hx

lemma gammaDensityNNReal_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    0 < gammaDensityNNReal a r x := by
  simp only [gammaDensityNNReal, ite_eq_left hx, Real.toNNReal_pos]
  exact gammaPDFReal_pos ha hr hx

lemma gammaDensityNNReal_coe_of_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    (gammaDensityNNReal a r x : ℝ) =
      r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) := by
  simp only [gammaDensityNNReal, ite_eq_left hx,
    Real.coe_toNNReal _ (gammaPDFReal_nonneg ha hr x)]
  exact TauCeti.Probability.gammaPDFReal_of_nonneg hx.le

lemma withDensity_gammaDensityNNReal_eq (a r : ℝ) :
    (volume.withDensity fun x ↦ (gammaDensityNNReal a r x : ℝ≥0∞)) = gammaMeasure a r := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
  simp only [mem_compl_iff] at hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · simp [gammaDensityNNReal, not_lt.mpr hx_neg.le, gammaPDFReal, not_le.mpr hx_neg]
  · rw [gammaDensityNNReal, ite_eq_left hx_pos,
      TauCeti.Probability.gammaPDFReal_of_nonneg hx_pos.le]
    simp [ENNReal.ofReal]

private lemma gamma_density_ratio_eq {r₁ r₂ β₁ β₂ x : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hx : 0 < x) :
    (gammaDensityNNReal r₁ β₁⁻¹ x : ℝ) / (gammaDensityNNReal r₂ β₂⁻¹ x : ℝ) =
      (Real.Gamma r₂ * β₂ ^ r₂) / (Real.Gamma r₁ * β₁ ^ r₁) *
        x ^ (r₁ - r₂) * Real.exp (-((β₁⁻¹ - β₂⁻¹) * x)) := by
  rw [gammaDensityNNReal_coe_of_pos hr₁ (inv_pos.mpr hβ₁) hx,
    gammaDensityNNReal_coe_of_pos hr₂ (inv_pos.mpr hβ₂) hx]
  have hG₁ : Real.Gamma r₁ ≠ 0 := (Real.Gamma_pos_of_pos hr₁).ne'
  have hG₂ : Real.Gamma r₂ ≠ 0 := (Real.Gamma_pos_of_pos hr₂).ne'
  have hb₁r : β₁ ^ r₁ ≠ 0 := (Real.rpow_pos_of_pos hβ₁ r₁).ne'
  have hb₂r : β₂ ^ r₂ ≠ 0 := (Real.rpow_pos_of_pos hβ₂ r₂).ne'
  have hrpow_x : x ^ (r₁ - 1) / x ^ (r₂ - 1) = x ^ (r₁ - r₂) := by
    rw [← Real.rpow_sub hx]
    ring_nf
  have hexp :
      Real.exp (-(β₁⁻¹ * x)) / Real.exp (-(β₂⁻¹ * x)) = Real.exp (-((β₁⁻¹ - β₂⁻¹) * x)) := by
    rw [← Real.exp_sub]
    ring_nf
  calc ((β₁⁻¹) ^ r₁ / Real.Gamma r₁ * x ^ (r₁ - 1) * Real.exp (-(β₁⁻¹ * x))) /
        ((β₂⁻¹) ^ r₂ / Real.Gamma r₂ * x ^ (r₂ - 1) * Real.exp (-(β₂⁻¹ * x)))
      = (((β₁⁻¹) ^ r₁ / Real.Gamma r₁) / ((β₂⁻¹) ^ r₂ / Real.Gamma r₂)) *
          (x ^ (r₁ - 1) / x ^ (r₂ - 1)) *
          (Real.exp (-(β₁⁻¹ * x)) / Real.exp (-(β₂⁻¹ * x))) := by ring
    _ = ((Real.Gamma r₂ * β₂ ^ r₂) / (Real.Gamma r₁ * β₁ ^ r₁)) *
          x ^ (r₁ - r₂) * Real.exp (-((β₁⁻¹ - β₂⁻¹) * x)) := by
        rw [hrpow_x, hexp]
        congr 2
        rw [Real.inv_rpow hβ₁.le, Real.inv_rpow hβ₂.le]
        field_simp [hG₁, hG₂, hb₁r, hb₂r]

private lemma gamma_log_density_ratio_eq {r₁ r₂ β₁ β₂ x : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hx : 0 < x) :
    Real.log ((gammaDensityNNReal r₁ β₁⁻¹ x : ℝ) / (gammaDensityNNReal r₂ β₂⁻¹ x : ℝ)) =
      Real.log ((Real.Gamma r₂ * β₂ ^ r₂) / (Real.Gamma r₁ * β₁ ^ r₁)) +
        (r₁ - r₂) * Real.log x - (β₁⁻¹ - β₂⁻¹) * x := by
  rw [gamma_density_ratio_eq hr₁ hr₂ hβ₁ hβ₂ hx]
  have hc_pos : 0 < (Real.Gamma r₂ * β₂ ^ r₂) / (Real.Gamma r₁ * β₁ ^ r₁) := by
    have := Real.Gamma_pos_of_pos hr₁
    have := Real.Gamma_pos_of_pos hr₂
    positivity
  have hxp_pos : 0 < x ^ (r₁ - r₂) := Real.rpow_pos_of_pos hx _
  rw [Real.log_mul (mul_ne_zero hc_pos.ne' hxp_pos.ne') (Real.exp_ne_zero _),
    Real.log_mul hc_pos.ne' hxp_pos.ne',
    Real.log_rpow hx, Real.log_exp]
  ring

/-- **Gamma relative log-concavity characterization**: for `P = Gamma(r₁, β₁)` and
`Q = Gamma(r₂, β₂)` (shape `rᵢ > 0`, scale `βᵢ > 0`), `P ≤_lc Q` on `(0, ∞)` if and only if
`r₂ ≤ r₁`. -/
theorem ex_gamma_relativeLogConcave_iff {r₁ r₂ β₁ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    RelativeLogConcaveRealLe (gammaDensityNNReal r₁ β₁⁻¹) (gammaDensityNNReal r₂ β₂⁻¹)
        (Set.Ioi (0 : ℝ)) ↔
      r₂ ≤ r₁ := by
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 < gammaDensityNNReal r₁ β₁⁻¹ x ∧ 0 < gammaDensityNNReal r₂ β₂⁻¹ x := fun x hx ↦
    ⟨gammaDensityNNReal_pos hr₁ (inv_pos.mpr hβ₁) hx,
      gammaDensityNNReal_pos hr₂ (inv_pos.mpr hβ₂) hx⟩
  set c₀ : ℝ := Real.log ((Real.Gamma r₂ * β₂ ^ r₂) / (Real.Gamma r₁ * β₁ ^ r₁))
  set g : ℝ → ℝ := fun x ↦ c₀ + (r₁ - r₂) * Real.log x - (β₁⁻¹ - β₂⁻¹) * x
  have hconc_iff :
      ConcaveOn ℝ (Set.Ioi (0 : ℝ))
          (fun x ↦ Real.log ((gammaDensityNNReal r₁ β₁⁻¹ x : ℝ) /
            (gammaDensityNNReal r₂ β₂⁻¹ x : ℝ))) ↔
        ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g := by
    refine ⟨fun hc ↦ hc.congr fun x hx ↦ gamma_log_density_ratio_eq hr₁ hr₂ hβ₁ hβ₂ hx,
      fun hc ↦ hc.congr fun x hx ↦ (gamma_log_density_ratio_eq hr₁ hr₂ hβ₁ hβ₂ hx).symm⟩
  refine ⟨fun hlc ↦ ?_, fun hr ↦ ⟨hpos, hconc_iff.mpr ?_⟩⟩
  · have hg := hconc_iff.mp hlc.2
    have hmid := hg.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 5 / 2 := by norm_num
    rw [hpt] at hmid
    simp only [g, smul_eq_mul, Real.log_one, mul_zero, add_zero] at hmid
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [hlog4] at hmid
    have hlog_lt : Real.log 2 < Real.log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    nlinarith
  · have hlog_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := by
      refine concaveOn_of_deriv2_nonpos (convex_Ioi 0)
        (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx
          exact (Real.differentiableAt_log (ne_of_gt hx)).differentiableWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ioi] at hx
        have hcongr : Set.EqOn (deriv Real.log) Inv.inv (Set.Ioi 0) := fun y _ ↦ Real.deriv_log y
        exact ((differentiableAt_inv hx.ne').congr_of_eventuallyEq
          (hcongr.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx))).differentiableWithinAt
      · rw [interior_Ioi] at hx
        have hcongr : Set.EqOn (deriv Real.log) Inv.inv (Set.Ioi 0) := fun y _ ↦ Real.deriv_log y
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
          Function.id_def]
        rw [((hasDerivAt_inv hx.ne').congr_of_eventuallyEq
          (hcongr.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx))).deriv]
        have : 0 ≤ (x ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg x)
        linarith
    have h1 : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun _ ↦ c₀) := concaveOn_const c₀ (convex_Ioi 0)
    have h2 : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ (r₁ - r₂) * Real.log x) := by
      simpa only [smul_eq_mul] using ConcaveOn.smul (sub_nonneg.mpr hr) hlog_conc
    have h3 : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ -((β₁⁻¹ - β₂⁻¹) * x)) :=
      ((LinearMap.mulLeft ℝ (-(β₁⁻¹ - β₂⁻¹))).concaveOn (convex_Ioi 0)).congr fun x _ ↦ by
        simp only [LinearMap.mulLeft_apply]
        ring
    exact ((h1.add h2).add h3).congr fun x _ ↦ by simp only [Pi.add_apply, g]; ring

/-- **Gamma stochastic and hazard-rate ordering criterion**: under `r₂ ≤ r₁`,
`Gamma(r₁, β₁) ≤_st Gamma(r₂, β₂) ↔ Gamma(r₁, β₁) ≤_hr Gamma(r₂, β₂) ↔ r₁ = r₂ ∧ β₁ ≤ β₂`. -/
theorem ex_gamma_stoch_and_hr_iff {r₁ r₂ β₁ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hr : r₂ ≤ r₁) :
    (StochLe (gammaMeasure r₁ β₁⁻¹) (gammaMeasure r₂ β₂⁻¹) ↔
        HazardRateOrderLe (gammaMeasure r₁ β₁⁻¹) (gammaMeasure r₂ β₂⁻¹)) ∧
      (StochLe (gammaMeasure r₁ β₁⁻¹) (gammaMeasure r₂ β₂⁻¹) ↔ r₁ = r₂ ∧ β₁ ≤ β₂) := by
  set fP := gammaDensityNNReal r₁ β₁⁻¹
  set fQ := gammaDensityNNReal r₂ β₂⁻¹
  have hfP : Measurable fP := measurable_gammaDensityNNReal r₁ β₁⁻¹
  have hfQ : Measurable fQ := measurable_gammaDensityNNReal r₂ β₂⁻¹
  have hP_eq : (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) = gammaMeasure r₁ β₁⁻¹ :=
    withDensity_gammaDensityNNReal_eq r₁ β₁⁻¹
  have hQ_eq : (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) = gammaMeasure r₂ β₂⁻¹ :=
    withDensity_gammaDensityNNReal_eq r₂ β₂⁻¹
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) := by
    rw [hP_eq]
    exact isProbabilityMeasure_gammaMeasure hr₁ (inv_pos.mpr hβ₁)
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact isProbabilityMeasure_gammaMeasure hr₂ (inv_pos.mpr hβ₂)
  have hzero : ∀ x ∉ Set.Ioi (0 : ℝ), fP x = 0 ∧ fQ x = 0 := fun x hx ↦
    ⟨gammaDensityNNReal_eq_zero_of_not_pos hx, gammaDensityNNReal_eq_zero_of_not_pos hx⟩
  have hlc : RelativeLogConcaveRealLe fP fQ (Set.Ioi (0 : ℝ)) :=
    (ex_gamma_relativeLogConcave_iff hr₁ hr₂ hβ₁ hβ₂).mpr hr
  set C : ℝ := (Real.Gamma r₂ * β₂ ^ r₂) / (Real.Gamma r₁ * β₁ ^ r₁)
  have hC_pos : 0 < C := by
    have := Real.Gamma_pos_of_pos hr₁
    have := Real.Gamma_pos_of_pos hr₂
    positivity
  rcases lt_or_eq_of_le hr with hr_lt | hr_eq
  · have hlim : Tendsto (densityRatio fP fQ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hreal : Tendsto
          (fun x : ℝ ↦ C * x ^ (r₁ - r₂) * Real.exp (-((β₁⁻¹ - β₂⁻¹) * x)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ x ^ (r₁ - r₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc := (Real.continuous_rpow_const (sub_pos.mpr hr_lt).le).tendsto (0 : ℝ)
          rw [Real.zero_rpow (sub_pos.mpr hr_lt).ne'] at hc
          exact tendsto_nhdsWithin_of_tendsto_nhds hc
        have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-((β₁⁻¹ - β₂⁻¹) * x))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hc : Continuous (fun x : ℝ ↦ Real.exp (-((β₁⁻¹ - β₂⁻¹) * x))) := by fun_prop
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
        simpa using (tendsto_const_nhds.mul h1).mul h2
      have henn : Tendsto
          (fun x : ℝ ↦ ENNReal.ofReal (C * x ^ (r₁ - r₂) * Real.exp (-((β₁⁻¹ - β₂⁻¹) * x))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      refine henn.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [densityRatio_of_pos (gammaDensityNNReal_pos hr₂ (inv_pos.mpr hβ₂) hx),
        gamma_density_ratio_eq hr₁ hr₂ hβ₁ hβ₂ hx]
    have hcor := cor_lc_endpoints_real hfP hfQ (J := Set.Ioi (0 : ℝ)) hzero
      (fun _ hx ↦ le_of_lt hx) zero_lt_one (fun _ hx ↦ hx.1) hlc hlim
    rw [hP_eq, hQ_eq] at hcor
    refine ⟨hcor.1, hcor.2.trans ?_⟩
    simp [ne_of_gt hr_lt]
  · have hC_eq : C = (β₂ / β₁) ^ r₁ := by
      have hG : Real.Gamma r₁ ≠ 0 := (Real.Gamma_pos_of_pos hr₁).ne'
      simp only [C, hr_eq]
      rw [mul_div_mul_left _ _ hG, Real.div_rpow hβ₂.le hβ₁.le]
    have hlim : Tendsto (densityRatio fP fQ) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal ((β₂ / β₁) ^ r₁))) := by
      have hreal : Tendsto
          (fun x : ℝ ↦ C * x ^ (r₁ - r₂) * Real.exp (-((β₁⁻¹ - β₂⁻¹) * x)))
          (𝓝[>] (0 : ℝ)) (𝓝 C) := by
        have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-((β₁⁻¹ - β₂⁻¹) * x))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hc : Continuous (fun x : ℝ ↦ Real.exp (-((β₁⁻¹ - β₂⁻¹) * x))) := by fun_prop
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
        simpa [hr_eq] using (tendsto_const_nhds (x := C)).mul h2
      have henn : Tendsto
          (fun x : ℝ ↦ ENNReal.ofReal (C * x ^ (r₁ - r₂) * Real.exp (-((β₁⁻¹ - β₂⁻¹) * x))))
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal ((β₂ / β₁) ^ r₁))) := by
        rw [← hC_eq]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      refine henn.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [densityRatio_of_pos (gammaDensityNNReal_pos hr₂ (inv_pos.mpr hβ₂) hx),
        gamma_density_ratio_eq hr₁ hr₂ hβ₁ hβ₂ hx]
    have hcor := cor_lc_endpoints_real hfP hfQ (J := Set.Ioi (0 : ℝ)) hzero
      (fun _ hx ↦ le_of_lt hx) zero_lt_one (fun _ hx ↦ hx.1) hlc hlim
    rw [hP_eq, hQ_eq] at hcor
    refine ⟨hcor.1, hcor.2.trans ?_⟩
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← Real.one_rpow r₁, Real.rpow_le_rpow_iff zero_le_one (div_pos hβ₂ hβ₁).le hr₁]
    simp [hr_eq, one_le_div hβ₁]

end GammaExample

/-! ### Example 2.5: Half-Student in degrees of freedom -/

section HalfStudentExample

/-- `ℝ≥0`-valued density of the unit-scale half-Student law `|X_ν|` on `(0, ∞)`. -/
noncomputable def halfStudentDensityNNReal (ν x : ℝ) : ℝ≥0 :=
  Real.toNNReal (TauCeti.Probability.halfStudentTPDFReal ν 1 x)

lemma measurable_halfStudentDensityNNReal (ν : ℝ) : Measurable (halfStudentDensityNNReal ν) := by
  have h1 : Measurable fun x : ℝ ↦ TauCeti.Probability.halfStudentTPDFReal ν 1 x :=
    TauCeti.Probability.measurable_uncurry_halfStudentTPDFReal.comp
      ((measurable_const (a := (ν, (1 : ℝ)))).prodMk measurable_id)
  exact h1.real_toNNReal

lemma halfStudentDensityNNReal_eq_zero_of_not_pos {ν x : ℝ} (hx : ¬ 0 < x) :
    halfStudentDensityNNReal ν x = 0 := by
  simp only [halfStudentDensityNNReal, Real.toNNReal_eq_zero]
  rw [TauCeti.Probability.halfStudentTPDFReal_of_not_pos (fun h ↦ hx h.2.2)]

lemma halfStudentDensityNNReal_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < halfStudentDensityNNReal ν x := by
  simp only [halfStudentDensityNNReal, Real.toNNReal_pos]
  exact (TauCeti.Probability.halfStudentTPDFReal_pos_iff hν zero_lt_one).mpr hx

lemma halfStudentDensityNNReal_coe_of_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    (halfStudentDensityNNReal ν x : ℝ) =
      (2 * Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))) *
        (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
  simp only [halfStudentDensityNNReal,
    Real.coe_toNNReal _ (TauCeti.Probability.halfStudentTPDFReal_nonneg ν 1 x)]
  rw [TauCeti.Probability.halfStudentTPDFReal_of_pos zero_lt_one hx, div_one,
    TauCeti.Probability.studentTPDFReal_of_pos hν (x / 1), div_one]
  ring

lemma withDensity_halfStudentDensityNNReal_eq (ν : ℝ) :
    (volume.withDensity fun x ↦ (halfStudentDensityNNReal ν x : ℝ≥0∞)) =
      TauCeti.Probability.halfStudentTMeasure ν 1 := by
  rw [TauCeti.Probability.halfStudentTMeasure_eq_withDensity]
  congr 1
  ext x
  rw [TauCeti.Probability.halfStudentTPDF_eq_ofReal]
  simp [halfStudentDensityNNReal, ENNReal.ofReal]

private noncomputable def halfStudentNormConst (ν : ℝ) : ℝ :=
  2 * Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))

private lemma halfStudentNormConst_pos {ν : ℝ} (hν : 0 < ν) : 0 < halfStudentNormConst ν := by
  unfold halfStudentNormConst
  have := Real.Gamma_pos_of_pos (show 0 < (ν + 1) / 2 by linarith)
  have := Real.Gamma_pos_of_pos (show 0 < ν / 2 by linarith)
  have := Real.pi_pos
  positivity

private noncomputable def halfStudentLogRatio (ν₁ ν₂ x : ℝ) : ℝ :=
  Real.log (halfStudentNormConst ν₂ / halfStudentNormConst ν₁) -
    ((ν₂ + 1) / 2) * Real.log (1 + x ^ 2 / ν₂) +
    ((ν₁ + 1) / 2) * Real.log (1 + x ^ 2 / ν₁)

private lemma halfStudent_log_density_ratio_eq {ν₁ ν₂ x : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hx : 0 < x) :
    Real.log ((halfStudentDensityNNReal ν₂ x : ℝ) / (halfStudentDensityNNReal ν₁ x : ℝ)) =
      halfStudentLogRatio ν₁ ν₂ x := by
  rw [halfStudentDensityNNReal_coe_of_pos hν₂ hx, halfStudentDensityNNReal_coe_of_pos hν₁ hx]
  have hc₁ : 0 < halfStudentNormConst ν₁ := halfStudentNormConst_pos hν₁
  have hc₂ : 0 < halfStudentNormConst ν₂ := halfStudentNormConst_pos hν₂
  have hb₁ : 0 < 1 + x ^ 2 / ν₁ := by positivity
  have hb₂ : 0 < 1 + x ^ 2 / ν₂ := by positivity
  have hp₁ : 0 < (1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2)) := Real.rpow_pos_of_pos hb₁ _
  have hp₂ : 0 < (1 + x ^ 2 / ν₂) ^ (-((ν₂ + 1) / 2)) := Real.rpow_pos_of_pos hb₂ _
  have hdiv :
      (halfStudentNormConst ν₂ * (1 + x ^ 2 / ν₂) ^ (-((ν₂ + 1) / 2))) /
        (halfStudentNormConst ν₁ * (1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2))) =
      (halfStudentNormConst ν₂ / halfStudentNormConst ν₁) *
        (1 + x ^ 2 / ν₂) ^ (-((ν₂ + 1) / 2)) *
        ((1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2)))⁻¹ := by ring
  change Real.log
    ((halfStudentNormConst ν₂ * (1 + x ^ 2 / ν₂) ^ (-((ν₂ + 1) / 2))) /
      (halfStudentNormConst ν₁ * (1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2)))) = _
  rw [hdiv,
    Real.log_mul (mul_ne_zero (div_pos hc₂ hc₁).ne' hp₂.ne') (inv_ne_zero hp₁.ne'),
    Real.log_mul (div_pos hc₂ hc₁).ne' hp₂.ne',
    Real.log_inv, Real.log_rpow hb₂, Real.log_rpow hb₁]
  unfold halfStudentLogRatio
  ring

private lemma hasDerivAt_halfStudentLogRatio {ν₁ ν₂ x : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    HasDerivAt (halfStudentLogRatio ν₁ ν₂)
      ((ν₂ - ν₁) * x * (1 - x ^ 2) / ((ν₁ + x ^ 2) * (ν₂ + x ^ 2))) x := by
  have hb₁ : 1 + x ^ 2 / ν₁ ≠ 0 := by positivity
  have hb₂ : 1 + x ^ 2 / ν₂ ≠ 0 := by positivity
  have hd₁ : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / ν₁) (2 * x / ν₁) x := by
    simpa using ((hasDerivAt_pow 2 x).div_const ν₁).const_add (1 : ℝ)
  have hd₂ : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / ν₂) (2 * x / ν₂) x := by
    simpa using ((hasDerivAt_pow 2 x).div_const ν₂).const_add (1 : ℝ)
  have hl₁ := (HasDerivAt.log hd₁ hb₁).const_mul ((ν₁ + 1) / 2)
  have hl₂ := (HasDerivAt.log hd₂ hb₂).const_mul ((ν₂ + 1) / 2)
  have htot :=
    ((hasDerivAt_const x (Real.log (halfStudentNormConst ν₂ / halfStudentNormConst ν₁))).sub
      hl₂).add hl₁
  refine htot.congr_deriv ?_
  have hν₁_ne : ν₁ ≠ 0 := hν₁.ne'
  have hν₂_ne : ν₂ ≠ 0 := hν₂.ne'
  have hs₁ : ν₁ + x ^ 2 ≠ 0 := by positivity
  have hs₂ : ν₂ + x ^ 2 ≠ 0 := by positivity
  field_simp [hν₁_ne, hν₂_ne, hb₁, hb₂, hs₁, hs₂]
  ring

/-- **Half-Student likelihood-ratio unimodality and non-log-concavity**: for unit-scale
half-Student laws `|X_{ν₂}|` and `|X_{ν₁}|` with `0 < ν₁ < ν₂`, the likelihood ratio `ℓ` is
unimodal on `(0, ∞)` (with mode at `x = 1`), whereas `|X_{ν₂}| ≤_lc |X_{ν₁}|` fails. -/
theorem ex_halfStudent_unimodal_and_not_lc {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    IsUnimodalOn (densityRatio (halfStudentDensityNNReal ν₂) (halfStudentDensityNNReal ν₁))
        (Set.Ioi (0 : ℝ)) ∧
      ¬ RelativeLogConcaveRealLe (halfStudentDensityNNReal ν₂) (halfStudentDensityNNReal ν₁)
        (Set.Ioi (0 : ℝ)) := by
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  have hdiff : Differentiable ℝ (halfStudentLogRatio ν₁ ν₂) := fun x ↦
    (hasDerivAt_halfStudentLogRatio hν₁ hν₂).differentiableAt
  have hderiv_eq :
      deriv (halfStudentLogRatio ν₁ ν₂) =
        fun x ↦ (ν₂ - ν₁) * x * (1 - x ^ 2) / ((ν₁ + x ^ 2) * (ν₂ + x ^ 2)) := by
    ext x
    exact (hasDerivAt_halfStudentLogRatio hν₁ hν₂).deriv
  have hmono_left : MonotoneOn (halfStudentLogRatio ν₁ ν₂) (Set.Ioc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [hderiv_eq]
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ ν₂ - ν₁ := sub_nonneg.mpr hν.le
    have h3 : 0 ≤ x := hx.1.le
    positivity
  have hanti_right : AntitoneOn (halfStudentLogRatio ν₁ ν₂) (Set.Ici (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [hderiv_eq]
    have hnum : (ν₂ - ν₁) * x * (1 - x ^ 2) ≤ 0 := by
      have hx_sq : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
      have : 1 - x ^ 2 < 0 := by linarith
      have : 0 < (ν₂ - ν₁) * x := mul_pos (sub_pos.mpr hν) (zero_lt_one.trans hx)
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  refine ⟨?_, ?_⟩
  · rw [isUnimodalOn_iff]
    refine ⟨1, show (1 : ℝ) ∈ Set.Ioi 0 by norm_num, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2⟩
      have hy' : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy.1, hy.2⟩
      rw [densityRatio_of_pos (halfStudentDensityNNReal_pos hν₁ hx.1),
        densityRatio_of_pos (halfStudentDensityNNReal_pos hν₁ hy.1)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpx := div_pos (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₂ hx.1))
        (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₁ hx.1))
      have hpy := div_pos (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₂ hy.1))
        (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₁ hy.1))
      rw [← Real.log_le_log_iff hpx hpy,
        halfStudent_log_density_ratio_eq hν₁ hν₂ hx.1,
        halfStudent_log_density_ratio_eq hν₁ hν₂ hy.1]
      exact hmono_left hx' hy' hxy
    · intro x hx y hy hxy
      have hx' : x ∈ Set.Ici (1 : ℝ) := hx.2
      have hy' : y ∈ Set.Ici (1 : ℝ) := hy.2
      rw [densityRatio_of_pos (halfStudentDensityNNReal_pos hν₁ hx.1),
        densityRatio_of_pos (halfStudentDensityNNReal_pos hν₁ hy.1)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpx := div_pos (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₂ hx.1))
        (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₁ hx.1))
      have hpy := div_pos (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₂ hy.1))
        (NNReal.coe_pos.mpr (halfStudentDensityNNReal_pos hν₁ hy.1))
      rw [← Real.log_le_log_iff hpy hpx,
        halfStudent_log_density_ratio_eq hν₁ hν₂ hx.1,
        halfStudent_log_density_ratio_eq hν₁ hν₂ hy.1]
      exact hanti_right hx' hy' hxy
  · intro hlc
    have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (halfStudentLogRatio ν₁ ν₂) :=
      hlc.2.congr fun x hx ↦ halfStudent_log_density_ratio_eq hν₁ hν₂ hx
    have htend : Tendsto (deriv (halfStudentLogRatio ν₁ ν₂)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [hderiv_eq]
      have hc : Continuous
          (fun x : ℝ ↦ (ν₂ - ν₁) * x * (1 - x ^ 2) / ((ν₁ + x ^ 2) * (ν₂ + x ^ 2))) :=
        ((continuous_const.mul continuous_id).mul (continuous_const.sub (continuous_id.pow 2))).div
          ((continuous_const.add (continuous_id.pow 2)).mul
            (continuous_const.add (continuous_id.pow 2)))
          (fun x ↦ by positivity)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    have hslope_pos : 0 < (halfStudentLogRatio ν₁ ν₂ (1 / 2) - halfStudentLogRatio ν₁ ν₂ (1 / 4)) /
        (1 / 2 - 1 / 4) := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (halfStudentLogRatio ν₁ ν₂)
        (deriv (halfStudentLogRatio ν₁ ν₂)) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
        hdiff.continuous.continuousOn (fun x _ ↦ (hdiff x).hasDerivAt)
      rw [← hξ_eq, hderiv_eq]
      have h1 : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
      have h2 : 0 < ν₂ - ν₁ := sub_pos.mpr hν
      have h3 : 0 < ξ := (show (0 : ℝ) < 1 / 4 by norm_num).trans hξ.1
      positivity
    obtain ⟨x, hx_lt, hx_deriv⟩ :=
      ((tendsto_order.mp htend).2 _ hslope_pos).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) |>.exists
    have hx_pos : 0 < x := hx_deriv.1
    have hx_quarter : x < 1 / 4 := hx_deriv.2
    have hsec :
        (halfStudentLogRatio ν₁ ν₂ (1 / 4) - halfStudentLogRatio ν₁ ν₂ x) / (1 / 4 - x) ≤
          deriv (halfStudentLogRatio ν₁ ν₂) x := by
      rw [← slope_def_field]
      exact hconc.slope_le_deriv hx_pos (show (1 / 4 : ℝ) ∈ Set.Ioi 0 by norm_num) hx_quarter
        (hdiff x)
    have hne : (1 / 2 : ℝ) - x ≠ 0 := by linarith
    set t : ℝ := (1 / 2 - 1 / 4) / (1 / 2 - x)
    have hmul_t : (1 / 2 - x) * t = 1 / 4 := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ hne]
      norm_num
    have ht0 : 0 ≤ t := div_nonneg (by norm_num) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hcomb : t + (1 - t) = 1 := by ring
    have hpt : t • x + (1 - t) • (1 / 2 : ℝ) = 1 / 4 := by
      simp only [smul_eq_mul]
      apply mul_left_cancel₀ hne
      calc (1 / 2 - x) * (t * x + (1 - t) * (1 / 2))
          = ((1 / 2 - x) * t) * x + (1 / 2 - x - (1 / 2 - x) * t) * (1 / 2) := by ring
        _ = (1 / 4) * x + (1 / 2 - x - 1 / 4) * (1 / 2) := by rw [hmul_t]
        _ = (1 / 2 - x) * (1 / 4) := by ring
    have hcv := hconc.2 hx_pos (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) ht0 ht1 hcomb
    rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
    have hsec2 :
        (halfStudentLogRatio ν₁ ν₂ (1 / 2) - halfStudentLogRatio ν₁ ν₂ (1 / 4)) / (1 / 2 - 1 / 4) ≤
          (halfStudentLogRatio ν₁ ν₂ (1 / 4) - halfStudentLogRatio ν₁ ν₂ x) / (1 / 4 - x) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hcv (show 0 ≤ (1 / 2 - x) by linarith)
      have hsimp : (1 / 2 - x) * (t * halfStudentLogRatio ν₁ ν₂ x +
          (1 - t) * halfStudentLogRatio ν₁ ν₂ (1 / 2)) =
          (1 / 4) * halfStudentLogRatio ν₁ ν₂ x +
            (1 / 4 - x) * halfStudentLogRatio ν₁ ν₂ (1 / 2) := by
        calc (1 / 2 - x) * (t * halfStudentLogRatio ν₁ ν₂ x +
              (1 - t) * halfStudentLogRatio ν₁ ν₂ (1 / 2))
            = ((1 / 2 - x) * t) * halfStudentLogRatio ν₁ ν₂ x +
                (1 / 2 - x - (1 / 2 - x) * t) * halfStudentLogRatio ν₁ ν₂ (1 / 2) := by ring
          _ = (1 / 4) * halfStudentLogRatio ν₁ ν₂ x +
                (1 / 4 - x) * halfStudentLogRatio ν₁ ν₂ (1 / 2) := by
              rw [hmul_t]
              ring
      linarith
    linarith

/-- **Half-Student stochastic and hazard-rate ordering in degrees of freedom**: for unit-scale
half-Student laws `|X_ν|` with `0 < ν₁ < ν₂`, larger degrees of freedom give a smaller
random variable in both the usual stochastic and hazard-rate orders:
`|X_{ν₂}| ≤_st |X_{ν₁}|` and `|X_{ν₂}| ≤_hr |X_{ν₁}|`. -/
theorem ex_halfStudent_stoch_and_hr {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    StochLe (TauCeti.Probability.halfStudentTMeasure ν₂ 1)
        (TauCeti.Probability.halfStudentTMeasure ν₁ 1) ∧
      HazardRateOrderLe (TauCeti.Probability.halfStudentTMeasure ν₂ 1)
        (TauCeti.Probability.halfStudentTMeasure ν₁ 1) := by
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  set fP := halfStudentDensityNNReal ν₂
  set fQ := halfStudentDensityNNReal ν₁
  have hfP : Measurable fP := measurable_halfStudentDensityNNReal ν₂
  have hfQ : Measurable fQ := measurable_halfStudentDensityNNReal ν₁
  have hP_eq :
      (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) =
        TauCeti.Probability.halfStudentTMeasure ν₂ 1 :=
    withDensity_halfStudentDensityNNReal_eq ν₂
  have hQ_eq :
      (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) =
        TauCeti.Probability.halfStudentTMeasure ν₁ 1 :=
    withDensity_halfStudentDensityNNReal_eq ν₁
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) := by
    rw [hP_eq]
    exact TauCeti.Probability.isProbabilityMeasure_halfStudentTMeasure hν₂ zero_lt_one
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact TauCeti.Probability.isProbabilityMeasure_halfStudentTMeasure hν₁ zero_lt_one
  have hsupp : supportUnion fP fQ = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [mem_supportUnion_iff, mem_Ioi]
    refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (halfStudentDensityNNReal_pos hν₂ hx)⟩
    by_contra hx
    dsimp only [fP, fQ] at h
    rw [halfStudentDensityNNReal_eq_zero_of_not_pos hx,
      halfStudentDensityNNReal_eq_zero_of_not_pos hx] at h
    exact lt_irrefl 0 (h.elim id id)
  have : (supportUnion fP fQ).OrdConnected := hsupp ▸ ordConnected_Ioi
  have huni : IsUnimodalOn (densityRatio fP fQ) (supportUnion fP fQ) := by
    rw [hsupp]
    exact (ex_halfStudent_unimodal_and_not_lc hν₁ hν).1
  set L₀ : ℝ := halfStudentNormConst ν₂ / halfStudentNormConst ν₁
  have hc₁ : 0 < halfStudentNormConst ν₁ := halfStudentNormConst_pos hν₁
  have hc₂ : 0 < halfStudentNormConst ν₂ := halfStudentNormConst_pos hν₂
  have hlim : Tendsto (densityRatio fP fQ) (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal L₀)) := by
    have hreal : Tendsto
        (fun x : ℝ ↦
          (halfStudentNormConst ν₂ * (1 + x ^ 2 / ν₂) ^ (-((ν₂ + 1) / 2))) /
            (halfStudentNormConst ν₁ * (1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 L₀) := by
      have hc : Continuous
          (fun x : ℝ ↦
            (halfStudentNormConst ν₂ * (1 + x ^ 2 / ν₂) ^ (-((ν₂ + 1) / 2))) /
              (halfStudentNormConst ν₁ * (1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2)))) := by
        refine (continuous_const.mul
            ((continuous_const.add ((continuous_id.pow 2).div_const ν₂)).rpow_const
              (fun x ↦ Or.inl
                (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg x) hν₂.le)).ne'))).div
          (continuous_const.mul
            ((continuous_const.add ((continuous_id.pow 2).div_const ν₁)).rpow_const
              (fun x ↦ Or.inl
                (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg x) hν₁.le)).ne')))
          (fun x ↦ ?_)
        have hb₁ : 0 < 1 + x ^ 2 / ν₁ := by positivity
        have hp₁ : 0 < (1 + x ^ 2 / ν₁) ^ (-((ν₁ + 1) / 2)) := Real.rpow_pos_of_pos hb₁ _
        exact (mul_pos hc₁ hp₁).ne'
      have h0 := hc.tendsto (0 : ℝ)
      rw [zero_pow two_ne_zero] at h0
      simp only [zero_div, add_zero, Real.one_rpow, mul_one] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    refine henn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [densityRatio_of_pos (halfStudentDensityNNReal_pos hν₁ hx),
      halfStudentDensityNNReal_coe_of_pos hν₂ hx,
      halfStudentDensityNNReal_coe_of_pos hν₁ hx]
    rfl
  have hthm := thm_unimodal_criterion_real hfP hfQ
    (x₀ := 0) (δ := 1) (fun x hx ↦ by rw [hsupp] at hx; exact le_of_lt hx) zero_lt_one
    (fun x hx ↦ by rw [hsupp]; exact hx.1) huni hlim
  rw [hP_eq, hQ_eq] at hthm
  have hmono_c := Real.strictMonoOn_halfStudentNormConst hν₁ hν₂ hν
  have hL_ge : 1 ≤ ENNReal.ofReal L₀ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (div_pos hc₂ hc₁).le]
    exact (one_le_div hc₁).mpr hmono_c.le
  have hsto := hthm.2.mpr hL_ge
  exact ⟨hsto, hthm.1.mp hsto⟩

end HalfStudentExample

end Papers.arxiv_2605_11973
