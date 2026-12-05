module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.Comparisons
public import Papers.arxiv_2603_16037.Monotonicity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Generalized Hazard Comparisons, Equilibrium, and Proportional Odds (Section 4, Part 2B)

Formalization of Theorem 8, Proposition 8, and Proposition 9 of Chadjiconstantinidis and Bozikas
(`arXiv:2603.16037`), together with non-vacuous Lomax (`lomaxMeasure`) instantiations.

## Main declarations

- `dtMrl_le_of_genFailureRate_le`, `crie_le_integral_dtMrl_of_genFailureRate_le`: Theorem 8(i),
  truncated generalized failure rate comparison and MRL expectation bound.
- `dcre_le_of_hazardRateLe_isIMRL`, `cre_le_of_hazardRateLe_isIMRL`: Theorem 8(i), untruncated
  dynamic CRE and CRE comparisons under `HazardRateLe ν μ` (`Y ≤_hr X`) and `[IsIMRL μ]`.
- `dcre_lomaxMeasure_le`, `cre_lomaxMeasure_le`: concrete witness on `lomaxMeasure 1 3` vs
  `lomaxMeasure 1 2`.
- `genFailureRate_equilibriumMeasure_eq`, `isDFR_equilibriumMeasure_of_isIMRL`,
  `hazardRateLe_equilibriumMeasure_of_isIMRL`, `dcre_le_dcre_equilibriumMeasure_of_isIMRL`,
  `cre_le_cre_equilibriumMeasure_of_isIMRL`, `cre_le_cre_equilibriumMeasure_lomaxMeasure`:
  Proposition 8 corrected GFR identity and untruncated `IsIMRL` equilibrium comparison.
- `propOddsPDFReal`, `propOddsMeasure`, `isProbabilityMeasure_propOddsMeasure`,
  `survivalFun_propOddsMeasure`, `genFailureRate_le_propOddsMeasure`,
  `isLikelihoodRatioDominated_propOddsMeasure`, `hazardRateLe_propOddsMeasure`,
  `crie_propOddsMeasure_le_integral_dtMrl`, `dcre_propOddsMeasure_le_of_isIMRL`,
  `cre_propOddsMeasure_le_of_isIMRL`, `cre_propOddsMeasure_lomaxMeasure_le`: Proposition 9
  proportional odds family (`eq (42)`), likelihood-ratio/hazard-rate orderings, and `IsIMRL`
  CRE/DCRE comparison.

## Source correspondence

- Section 4 (`arXiv:2603.16037`, Theorem 8, Proposition 8, Proposition 9, eq (42)).

## Mathematical notes

- Theorem 8(i) truncated `m_{X,1}(x, τ₂)` increasing up to `τ₂` is falsified in `Errata.lean`
  (for continuous densities `m_{X,1}(x, τ₂) → 0`), and Theorem 8(ii) is falsified in
  `ErrataComparisons.lean` (`m_{X,1}` decreasing still allows `H(Y) < H(X)`).
- Proposition 8 omits factor `m_X(τ₂)` at `ArXiv.tex` L1087 and its `h_{X,1}`-increasing /
  `IsIFR` claim fails in both truncated and untruncated settings (`ErrataComparisons.lean`).
- Proposition 9 truncated claim likewise requires the untruncated `IsIMRL` form proved here.
-/

public section

namespace Papers.arxiv_2603_16037

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Theorem 8: Truncated MRL bound, untruncated `IsIMRL` comparison, and Lomax witness -/

section Theorem8

/-- Lemma 1(i) consequence for Theorem 8(i): if `h_{μ,1}(t, τ₂) ≤ h_{ν,1}(t, τ₂)` on
`[τ₁, τ₂)`, then `dtMrl ν x τ₂ ≤ dtMrl μ x τ₂` for all `x ∈ [τ₁, τ₂)`. -/
theorem dtMrl_le_of_genFailureRate_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ}
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂)
    {x : ℝ} (hx : x ∈ Set.Ico τ₁ τ₂) :
    dtMrl ν x τ₂ ≤ dtMrl μ x τ₂ := by
  have hxμ := (hdom x hx).1
  have hxν := (hdom x hx).2
  have hst := stochOrderLe_iff.mp (stochOrderLe_truncIntervalMeasure_of_genFailureRate_le hμ hfm
    hfnn hν hgm hgnn hx.2 (fun y hy ↦ hdom y ⟨hx.1.trans hy.1, hy.2⟩)
    (fun t ht ↦ hle t ⟨hx.1.trans ht.1, ht.2⟩))
  rw [dtMrl_eq_integral_ratio hxν, dtMrl_eq_integral_ratio hxμ]
  refine setIntegral_mono_on (integrableOn_ratio_Ioc ν x τ₂) (integrableOn_ratio_Ioc μ x τ₂)
    measurableSet_Ioc fun t ht ↦ ?_
  simpa only [survivalFun_truncIntervalMeasure_of_mem_Icc hxν ⟨ht.1.le, ht.2⟩,
    survivalFun_truncIntervalMeasure_of_mem_Icc hxμ ⟨ht.1.le, ht.2⟩] using hst t

private lemma dtMrl_eq_zero_of_not_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {y τ₂ : ℝ}
    (hy : y ≤ τ₂) (hdy : (y, τ₂) ∉ intervalDomain μ) : dtMrl μ y τ₂ = 0 := by
  rw [mem_intervalDomain_iff, not_lt] at hdy
  have hnull : μ (Set.Ioc y τ₂) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
      Measure.measureReal_Ioc_eq_cdf_sub μ hy]
    linarith [monotone_cdf μ hy]
  have hcond0 : ProbabilityTheory.cond μ (Set.Ioc y τ₂) = 0 := by
    rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hnull]
    simp
  rw [dtMrl_def, residualIntervalMeasure_def, truncIntervalMeasure_def, hcond0, Measure.map_zero,
    integral_zero_measure]

/-- Theorem 8(i), first-step truncated expectation bound (`ArXiv.tex` L1060–1063): if
`h_{μ,1}(t, τ₂) ≤ h_{ν,1}(t, τ₂)` on `[τ₁, τ₂)`, then
`crie ν τ₁ τ₂ ≤ ∫ y, dtMrl μ y τ₂ ∂(truncIntervalMeasure ν τ₁ τ₂)`. -/
theorem crie_le_integral_dtMrl_of_genFailureRate_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂) :
    crie ν τ₁ τ₂ ≤ ∫ y, dtMrl μ y τ₂ ∂(truncIntervalMeasure ν τ₁ τ₂) := by
  have hτν := (hdom τ₁ ⟨le_rfl, hτ⟩).2
  have _ := isProbabilityMeasure_truncIntervalMeasure hτν
  have _ := nullSingletonClass_of_eq_withDensity hμ
  have _ := nullSingletonClass_of_eq_withDensity hν
  rw [crie_eq_integral_dtMrl hν hgm hgnn hτν]
  have hae_ioo : ∀ᵐ y ∂(truncIntervalMeasure ν τ₁ τ₂), y ∈ Set.Ico τ₁ τ₂ := by
    rw [ae_iff, show {y | y ∉ Set.Ico τ₁ τ₂} = (Set.Ico τ₁ τ₂)ᶜ from rfl,
      truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc]
    have hinter : Set.Ioc τ₁ τ₂ ∩ (Set.Ico τ₁ τ₂)ᶜ = {τ₂} := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_compl_iff, mem_Ico, not_and, not_lt,
        mem_singleton_iff]; constructor
      · rintro ⟨h1, h2⟩; exact le_antisymm h1.2 (h2 h1.1.le)
      · rintro rfl; exact ⟨⟨hτ, le_rfl⟩, fun _ ↦ le_rfl⟩
    rw [hinter, measure_singleton, mul_zero]
  have hm_bd : ∀ μ' : Measure ℝ, [IsProbabilityMeasure μ'] →
      ∀ y ∈ Set.Ico τ₁ τ₂, 0 ≤ dtMrl μ' y τ₂ ∧ dtMrl μ' y τ₂ ≤ τ₂ - τ₁ := fun μ' _ y hy ↦ by
    refine ⟨?_, (dtMrl_le_sub hy.2.le).trans (sub_le_sub_left hy.1 τ₂)⟩
    by_cases hdy : (y, τ₂) ∈ intervalDomain μ'
    · exact (dtMrl_pos hdy).le
    · rw [dtMrl_eq_zero_of_not_mem hy.2.le hdy]
  have hint_m : ∀ μ' : Measure ℝ, [IsProbabilityMeasure μ'] → [NullSingletonClass μ'] →
      Integrable (fun y ↦ dtMrl μ' y τ₂) (truncIntervalMeasure ν τ₁ τ₂) := by
    intro μ' _ _
    refine Integrable.mono' (integrable_const (τ₂ - τ₁)) ?_ ?_
    · have hcS : Continuous (survivalFun μ') := continuous_survivalFun_of_noAtoms μ'
      have hf : Continuous fun s : ℝ ↦ ∫ u in τ₁..s, survivalFun μ' u :=
        continuous_iff_continuousAt.mpr fun s ↦ (intervalIntegral.integral_hasDerivAt_right
          (hcS.intervalIntegrable τ₁ s) (hcS.stronglyMeasurableAtFilter volume (𝓝 s))
          hcS.continuousAt).continuousAt
      have hmeas_num : Measurable fun y : ℝ ↦
          (∫ u in y..τ₂, survivalFun μ' u) - (τ₂ - y) * survivalFun μ' τ₂ := by
        have heq : ∀ y : ℝ, ∫ u in y..τ₂, survivalFun μ' u =
            (∫ u in τ₁..τ₂, survivalFun μ' u) - ∫ u in τ₁..y, survivalFun μ' u := fun y ↦ by
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hcS.intervalIntegrable (μ := volume) τ₁ y)
            (hcS.intervalIntegrable (μ := volume) y τ₂)]
        rw [show (fun y : ℝ ↦ (∫ u in y..τ₂, survivalFun μ' u) - (τ₂ - y) * survivalFun μ' τ₂) =
            fun y ↦ ((∫ u in τ₁..τ₂, survivalFun μ' u) - ∫ u in τ₁..y, survivalFun μ' u) -
              (τ₂ - y) * survivalFun μ' τ₂ from funext fun y ↦ by rw [heq y]]
        exact ((measurable_const.sub hf.measurable).sub
          ((measurable_const.sub measurable_id).mul measurable_const))
      have heq_dt : (fun y ↦ dtMrl μ' y τ₂) =ᵐ[truncIntervalMeasure ν τ₁ τ₂] fun y ↦
          if y < τ₂ then ((∫ u in y..τ₂, survivalFun μ' u) - (τ₂ - y) * survivalFun μ' τ₂) /
            (survivalFun μ' y - survivalFun μ' τ₂) else 0 := by
        filter_upwards [hae_ioo] with y hy
        rw [ite_eq_left hy.2]
        by_cases hdy : (y, τ₂) ∈ intervalDomain μ'
        · rw [dtMrl_eq_integral_survivalFun_sub hdy, intervalIntegral.integral_of_le hy.2.le]
        · have h0 : survivalFun μ' y - survivalFun μ' τ₂ = 0 := by
            rw [mem_intervalDomain_iff, not_lt] at hdy
            rw [survivalFun_def, survivalFun_def, le_antisymm (monotone_cdf μ' hy.2.le) hdy,
              sub_self]
          rw [dtMrl_eq_zero_of_not_mem hy.2.le hdy, h0, div_zero]
      exact (Measurable.ite measurableSet_Iio
        (hmeas_num.div (hcS.measurable.sub_const _)) measurable_const).aestronglyMeasurable.congr
        heq_dt.symm
    · filter_upwards [hae_ioo] with y hy
      rw [Real.norm_of_nonneg (hm_bd μ' y hy).1]
      exact (hm_bd μ' y hy).2
  refine integral_mono_ae (hint_m ν) (hint_m μ) ?_
  filter_upwards [hae_ioo] with y hy
  exact dtMrl_le_of_genFailureRate_le hμ hfm hfnn hν hgm hgnn hdom hle hy

/-- Almost every point under an atomless probability measure has `0 < survivalFun ρ x`. -/
theorem ae_survivalFun_pos_of_nullSingletonClass (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] : ∀ᵐ x ∂ρ, 0 < survivalFun ρ x := by
  let A : Set ℝ := {x : ℝ | survivalFun ρ x = 0}
  by_cases hA : A = ∅
  · exact ae_of_all _ fun x ↦ lt_of_le_of_ne (survivalFun_nonneg ρ x) fun h0 ↦
      by have : x ∈ A := h0.symm; rw [hA] at this; exact this
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hA
  by_cases hbd : BddBelow A
  · set a := sInf A
    have hIoi : Set.Ioi a ⊆ A := fun x hx ↦ by
      obtain ⟨y, hyA, hyx⟩ := (csInf_lt_iff hbd ⟨x₀, hx₀⟩).mp hx
      exact le_antisymm (hyA ▸ antitone_survivalFun ρ hyx.le) (survivalFun_nonneg ρ x)
    have hAsub : A ⊆ Set.Ici a := fun _ hx ↦ csInf_le hbd hx
    have hρIoi : ρ (Set.Ioi a) = 0 := by
      have hex : ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ A) ∧ Tendsto seq atTop (𝓝 a) := by
        have hmem : ∀ n : ℕ, ∃ y ∈ A, y < a + 1 / ((n : ℝ) + 1) := fun n ↦
          (csInf_lt_iff hbd ⟨x₀, hx₀⟩).mp (lt_add_of_pos_right a (by positivity))
        refine ⟨fun n ↦ (hmem n).choose, fun n ↦ (hmem n).choose_spec.1, ?_⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using
            (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n ↦ csInf_le hbd (hmem n).choose_spec.1)
          (fun n ↦ (hmem n).choose_spec.2.le)
      obtain ⟨seq, hseqA, hseq_lim⟩ := hex
      have hsub : Set.Ioi a ⊆ ⋃ n : ℕ, Set.Ioi (seq n) := fun x hx ↦ by
        obtain ⟨n, hn⟩ := (hseq_lim.eventually (Iio_mem_nhds hx)).exists
        exact Set.mem_iUnion.mpr ⟨n, hn⟩
      refine le_antisymm ((measure_mono hsub).trans (le_trans (measure_iUnion_le _) ?_))
        (zero_le (a := ρ (Set.Ioi a)))
      simp only [show ∀ n, ρ (Set.Ioi (seq n)) = 0 from fun n ↦ by
        rw [← measureReal_eq_zero_iff (measure_ne_top _ _), ← survivalFun_eq_measureReal_Ioi]
        exact hseqA n, tsum_zero, le_rfl]
    have hIci_eq : Set.Ici a = {a} ∪ Set.Ioi a := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hρA : ρ A = 0 := le_antisymm ((measure_mono hAsub).trans (by
      rw [hIci_eq, measure_union (by simp) measurableSet_Ioi,
        measure_singleton, hρIoi, zero_add])) (zero_le (a := ρ A))
    rw [ae_iff]
    convert hρA using 2
    ext x
    simp only [mem_ofPred_eq, A]
    exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (survivalFun_nonneg ρ x), fun h ↦ h ▸ lt_irrefl _⟩
  · exfalso
    have hIoi_lim := ProbabilityTheory.tendsto_cdf_atBot (μ := ρ)
    obtain ⟨n, hn⟩ := (hIoi_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    obtain ⟨y, hyA, hyn⟩ := not_bddBelow_iff.mp hbd n
    have hSy : survivalFun ρ y = 0 := hyA
    have hSn : cdf ρ n = 1 := by
      have := antitone_survivalFun ρ hyn.le
      rw [hSy, survivalFun_def] at this
      linarith [cdf_le_one ρ n]
    linarith

/-- Hazard-rate order `HazardRateLe ν μ` implies stochastic order on conditional tail laws
`cond ν (Ioi t) ≤_st cond μ (Ioi t)`. -/
theorem stochOrderLe_cond_Ioi_of_hazardRateLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hhr : HazardRateLe ν μ) {t : ℝ} (ht : 0 ≤ t)
    (hSν : 0 < survivalFun ν t) (hSμ : 0 < survivalFun μ t) :
    StochOrderLe (ProbabilityTheory.cond ν (Set.Ioi t))
      (ProbabilityTheory.cond μ (Set.Ioi t)) := by
  have hν_pos : ν (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSν.ne'
  have hμ_pos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSμ.ne'
  have _ := cond_isProbabilityMeasure hν_pos
  have _ := cond_isProbabilityMeasure hμ_pos
  rw [stochOrderLe_iff]
  intro x
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
    measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioi,
    ProbabilityTheory.cond_apply measurableSet_Ioi]
  by_cases hx : t ≤ x
  · rw [inter_eq_right.mpr (Set.Ioi_subset_Ioi hx), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      ← measureReal_def, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi,
      ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi,
      ← survivalFun_eq_measureReal_Ioi, inv_mul_eq_div, inv_mul_eq_div,
      div_le_div_iff₀ hSν hSμ]
    linarith [hazardRateLe_iff.mp hhr ht hx]
  · have hx' : x < t := not_le.mp hx
    rw [inter_eq_left.mpr (Set.Ioi_subset_Ioi hx'.le), ENNReal.inv_mul_cancel hν_pos
        (measure_ne_top _ _), ENNReal.inv_mul_cancel hμ_pos (measure_ne_top _ _)]

private lemma cond_Ioi_nullSingletonClass {ρ : Measure ℝ} [NullSingletonClass ρ] (t : ℝ) :
    NullSingletonClass (ProbabilityTheory.cond ρ (Set.Ioi t)) :=
  ⟨fun x ↦ by
    rw [ProbabilityTheory.cond_apply measurableSet_Ioi]
    by_cases hx : t < x
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx), measure_singleton, mul_zero]
    · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hx),
        measure_empty, mul_zero]⟩

private lemma measurable_meanResidualLife {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (hint : Integrable id ρ) : Measurable (meanResidualLife ρ) := by
  rw [show meanResidualLife ρ = fun x ↦ (∫ u in Set.Ioi x, survivalFun ρ u) / survivalFun ρ x
    from funext (meanResidualLife_def ρ)]
  exact (continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_integral_survivalFun_Ioi hint x).continuousAt).measurable.div
    (measurable_survivalFun ρ)

/-- Theorem 8(i), untruncated IMRL comparison (`ArXiv.tex` L1044–1070): if `ν ≤_hr μ`
(`HazardRateLe ν μ`) and `μ` is `IsIMRL`, then for any `t ≥ 0` with `0 < S_ν t`, `0 < S_μ 0`,
finite means, and integrable DCRE, `dcre ν t ≤ dcre μ t`. -/
theorem dcre_le_of_hazardRateLe_isIMRL {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] [IsIMRL μ]
    (hhr : HazardRateLe ν μ) (hintμ : Integrable id μ) (hintν : Integrable id ν)
    (hSμ0 : 0 < survivalFun μ 0) {t : ℝ} (ht : 0 ≤ t) (hSνt : 0 < survivalFun ν t)
    (hdcreμ : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t))
    (hdcreν : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun ν x / survivalFun ν t))
      (Set.Ioi t)) :
    dcre ν t ≤ dcre μ t := by
  have hSμt : 0 < survivalFun μ t :=
    pos_of_mul_pos_right ((mul_pos hSνt hSμ0).trans_le (hazardRateLe_iff.mp hhr le_rfl ht))
      (survivalFun_nonneg ν 0)
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond ν (Set.Ioi t)) :=
    cond_isProbabilityMeasure (by
      rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSνt.ne')
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (Set.Ioi t)) :=
    cond_isProbabilityMeasure (by
      rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSμt.ne')
  have _ := cond_Ioi_nullSingletonClass (ρ := ν) t
  have _ := cond_Ioi_nullSingletonClass (ρ := μ) t
  obtain ⟨hint_mν, hdcre_ν⟩ := dcre_eq_integral_meanResidualLife hSνt hintν hdcreν
  obtain ⟨hint_mμ, hdcre_μ⟩ := dcre_eq_integral_meanResidualLife hSμt hintμ hdcreμ
  obtain ⟨γ, hγ, hae_le⟩ := stochOrderLe_iff_exists_isCoupling.mp
    (stochOrderLe_cond_Ioi_of_hazardRateLe hhr ht hSνt hSμt)
  have _ := hγ.isProbabilityMeasure
  have hae_gt1 : ∀ᵐ z ∂γ, t < z.1 :=
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_Ioi_cond (μ := ν) (t := t))
  have hae_pos1 : ∀ᵐ z ∂γ, 0 < survivalFun ν z.1 := by
    refine hγ.measurePreserving_fst.quasiMeasurePreserving.ae (p := fun x ↦ 0 < survivalFun ν x) ?_
    have hae_pos_c :=
      ae_survivalFun_pos_of_nullSingletonClass (ProbabilityTheory.cond ν (Set.Ioi t))
    filter_upwards [ae_mem_Ioi_cond (μ := ν) (t := t), hae_pos_c] with x htx hxpos
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      ProbabilityTheory.cond_apply measurableSet_Ioi, inter_eq_right.mpr (Set.Ioi_subset_Ioi
      htx.le), ENNReal.toReal_mul, ENNReal.toReal_inv] at hxpos
    simp_rw [← measureReal_def, ← survivalFun_eq_measureReal_Ioi] at hxpos
    exact pos_of_mul_pos_right hxpos (inv_nonneg.mpr hSνt.le)
  have hae_pos2 : ∀ᵐ z ∂γ, 0 < survivalFun μ z.2 := by
    refine hγ.measurePreserving_snd.quasiMeasurePreserving.ae (p := fun y ↦ 0 < survivalFun μ y) ?_
    filter_upwards [ae_mem_Ioi_cond (μ := μ) (t := t),
      ae_survivalFun_pos_of_nullSingletonClass (ProbabilityTheory.cond μ (Set.Ioi t))]
      with y hty hypos
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      ProbabilityTheory.cond_apply measurableSet_Ioi, inter_eq_right.mpr (Set.Ioi_subset_Ioi
      hty.le), ENNReal.toReal_mul, ENNReal.toReal_inv] at hypos
    simp_rw [← measureReal_def, ← survivalFun_eq_measureReal_Ioi] at hypos
    exact pos_of_mul_pos_right hypos (inv_nonneg.mpr hSμt.le)
  have hmrl_ord := mrlOrderLe_iff.mp (mrlOrderLe_of_hazardRateLe hintν hintμ hSμ0 hhr)
  have hmμ_m : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ meanResidualLife μ z.1) γ :=
    ((measurable_meanResidualLife hintμ).comp measurable_fst).aestronglyMeasurable
  have hint_γ2 : Integrable (fun z : ℝ × ℝ ↦ meanResidualLife μ z.2) γ :=
    hγ.integrable_comp_snd hint_mμ
  have hint_γ1_nu : Integrable (fun z : ℝ × ℝ ↦ meanResidualLife ν z.1) γ :=
    hγ.integrable_comp_fst hint_mν
  have hae_chain : ∀ᵐ z ∂γ,
      meanResidualLife ν z.1 ≤ meanResidualLife μ z.1 ∧
        0 ≤ meanResidualLife μ z.1 ∧
        meanResidualLife μ z.1 ≤ meanResidualLife μ z.2 := by
    filter_upwards [hae_le, hae_gt1, hae_pos1, hae_pos2] with z hle hgt1 hpos1 hpos2
    have hμ1 : 0 < survivalFun μ z.1 :=
      (hmrl_ord z.1 (ht.trans hgt1.le) hpos1).1
    have h12 : meanResidualLife ν z.1 ≤ meanResidualLife μ z.1 :=
      (hmrl_ord z.1 (ht.trans hgt1.le) hpos1).2
    have hm1_nn : 0 ≤ meanResidualLife μ z.1 := by
      rw [meanResidualLife_def]
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg μ _)
        hμ1.le
    have h23 : meanResidualLife μ z.1 ≤ meanResidualLife μ z.2 :=
      meanResidualLife_le_of_isIMRL μ (ht.trans hgt1.le) hle hpos2
    exact ⟨h12, hm1_nn, h23⟩
  have hint_γ1_mu : Integrable (fun z : ℝ × ℝ ↦ meanResidualLife μ z.1) γ :=
    hint_γ2.mono' hmμ_m (hae_chain.mono fun z hz ↦ by
      rw [Real.norm_of_nonneg hz.2.1]; exact hz.2.2)
  rw [hdcre_ν, hdcre_μ, ← hγ.integral_comp_fst hint_mν.aestronglyMeasurable,
    ← hγ.integral_comp_snd hint_mμ.aestronglyMeasurable]
  exact integral_mono_ae hint_γ1_nu hint_γ2 (hae_chain.mono fun _ hz ↦ hz.1.trans hz.2.2)

/-- Theorem 8(i), untruncated `cre` form for laws on `[0, ∞)`: under `HazardRateLe ν μ`,
`[IsIMRL μ]`, finite means, and integrable CREs, `cre ν ≤ cre μ`. -/
theorem cre_le_of_hazardRateLe_isIMRL {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] [IsIMRL μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hhr : HazardRateLe ν μ) (hintμ : Integrable id μ) (hintν : Integrable id ν)
    (hcreμ : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0))
    (hcreν : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun ν x)) (Set.Ioi 0)) :
    cre ν ≤ cre μ := by
  have hSμ0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hμ0
  have hSν0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hν0
  simpa only [hSμ0, hSν0, div_one, dcre_zero_eq_cre hSμ0, dcre_zero_eq_cre hSν0] using
    dcre_le_of_hazardRateLe_isIMRL hhr hintμ hintν (by linarith) le_rfl (by linarith)
      (by simpa only [hSμ0, div_one] using hcreμ) (by simpa only [hSν0, div_one] using hcreν)

/-- `lomaxMeasure lam α` is a probability measure for `lam > 0, α > 0`. -/
theorem isProbabilityMeasure_lomaxMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    IsProbabilityMeasure (lomaxMeasure lam α) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure hlam hα
  rw [lomaxMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `lomaxMeasure lam α` equals `volume.withDensity` with shifted Pareto density. -/
theorem lomaxMeasure_eq_withDensity_ofReal {lam α : ℝ} :
    lomaxMeasure lam α =
      volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal lam α (x + lam)) := by
  rw [lomaxMeasure_def, TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    show (fun x : ℝ ↦ x - lam) = fun x ↦ x + (-lam) by ext x; ring,
    Measure.map_add_right_withDensity volume _ (-lam)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [sub_neg_eq_add]

/-- `lomaxMeasure lam α` is supported on `[0, ∞)` (`(Iio 0)` has measure zero). -/
theorem lomaxMeasure_Iio_zero {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    lomaxMeasure lam α (Set.Iio 0) = 0 := by
  have _ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure hlam hα
  rw [lomaxMeasure_def, Measure.map_apply (measurable_id'.sub_const lam) measurableSet_Iio,
    show (fun x : ℝ ↦ x - lam) ⁻¹' Set.Iio 0 = Set.Iio lam by ext x; simp]
  have hae := ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici lam α)
  simpa [Set.Iio_def, not_le] using hae

/-- `lomaxMeasure lam α` is decreasing failure rate (`IsDFR`) for `lam > 0, α > 0`. -/
theorem isDFR_lomaxMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    IsDFR (lomaxMeasure lam α) := by
  rw [isDFR_iff]
  intro s t δ hs hst hδ
  rw [survivalFun_lomaxMeasure hlam hα (by linarith),
    survivalFun_lomaxMeasure hlam hα (by linarith),
    survivalFun_lomaxMeasure hlam hα (by linarith),
    survivalFun_lomaxMeasure hlam hα hs]
  have h1 : 0 < lam + (s + δ) := by linarith
  have h2 : 0 < lam + t := by linarith
  have h3 : 0 < lam + (t + δ) := by linarith
  have h4 : 0 < lam + s := by linarith
  rw [div_rpow hlam.le h1.le, div_rpow hlam.le h2.le, div_rpow hlam.le h3.le,
    div_rpow hlam.le h4.le]
  have hnum : (lam ^ α / (lam + (s + δ)) ^ α) * (lam ^ α / (lam + t) ^ α) =
      (lam ^ α * lam ^ α) / ((lam + (s + δ)) * (lam + t)) ^ α := by
    rw [← mul_div_mul_comm, mul_rpow h1.le h2.le]
  have hden : (lam ^ α / (lam + (t + δ)) ^ α) * (lam ^ α / (lam + s) ^ α) =
      (lam ^ α * lam ^ α) / ((lam + (t + δ)) * (lam + s)) ^ α := by
    rw [← mul_div_mul_comm, mul_rpow h3.le h4.le]
  rw [hnum, hden]
  refine div_le_div_of_nonneg_left (mul_nonneg (rpow_nonneg hlam.le _) (rpow_nonneg hlam.le _))
    (rpow_pos_of_pos (mul_pos h3 h4) _) (rpow_le_rpow (mul_pos h3 h4).le (by nlinarith) hα.le)

/-- `lomaxMeasure lam α` has finite first moment when `1 < α`. -/
theorem integrable_id_lomaxMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : 1 < α) :
    Integrable id (lomaxMeasure lam α) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure hlam (zero_lt_one.trans hα)
  rw [lomaxMeasure_def, integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_id'.sub_const lam).aemeasurable]
  have hid : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (paretoMeasure lam α) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff hlam (zero_lt_one.trans hα) 1).mpr hα
  exact ((hid.congr (ae_of_all _ fun x ↦ rpow_one x)).sub (integrable_const lam)).congr
    (ae_of_all _ fun _ ↦ rfl)

/-- `lomaxMeasure lam α` has finite second moment when `2 < α`. -/
theorem integrable_sq_lomaxMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : 2 < α) :
    Integrable (fun x : ℝ ↦ x ^ 2) (lomaxMeasure lam α) := by
  have hα0 : 0 < α := by linarith
  have _ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure hlam hα0
  rw [lomaxMeasure_def, integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
    (measurable_id'.sub_const lam).aemeasurable]
  have hx1 : Integrable (fun x : ℝ ↦ x) (paretoMeasure lam α) := by
    simpa only [rpow_one] using (TauCeti.Probability.integrable_rpow_paretoMeasure_iff
      hlam hα0 1).mpr (by linarith)
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (paretoMeasure lam α) := by
    simpa only [rpow_two] using (TauCeti.Probability.integrable_rpow_paretoMeasure_iff
      hlam hα0 2).mpr hα
  exact ((hx2.sub (hx1.const_mul (2 * lam))).add (integrable_const (lam ^ 2))).congr
    (ae_of_all _ fun x ↦ by dsimp; ring)

/-- Hazard-rate ordering between Lomax laws: for `0 < α ≤ β`,
`lomaxMeasure lam β ≤_hr lomaxMeasure lam α`. -/
theorem hazardRateLe_lomaxMeasure {lam α β : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hβα : α ≤ β) :
    HazardRateLe (lomaxMeasure lam β) (lomaxMeasure lam α) := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  have hβ : 0 < β := hα.trans_le hβα
  rw [survivalFun_lomaxMeasure hlam hβ (hs.trans hst), survivalFun_lomaxMeasure hlam hα hs,
    survivalFun_lomaxMeasure hlam hβ hs, survivalFun_lomaxMeasure hlam hα (hs.trans hst)]
  have hq : lam / (lam + t) ≤ lam / (lam + s) :=
    div_le_div_of_nonneg_left hlam.le (by linarith) (by linarith)
  have hq_pos : 0 < lam / (lam + t) := div_pos hlam (by linarith)
  have hqp : (lam / (lam + t)) ^ (β - α) ≤ (lam / (lam + s)) ^ (β - α) :=
    rpow_le_rpow hq_pos.le hq (sub_nonneg.mpr hβα)
  have hpow_t : (lam / (lam + t)) ^ β = (lam / (lam + t)) ^ α * (lam / (lam + t)) ^ (β - α) := by
    rw [← rpow_add hq_pos, add_sub_cancel]
  have hpow_s : (lam / (lam + s)) ^ β = (lam / (lam + s)) ^ α * (lam / (lam + s)) ^ (β - α) := by
    rw [← rpow_add (div_pos hlam (by linarith)), add_sub_cancel]
  rw [hpow_t, hpow_s]
  calc (lam / (lam + t)) ^ α * (lam / (lam + t)) ^ (β - α) * (lam / (lam + s)) ^ α
      = ((lam / (lam + t)) ^ α * (lam / (lam + s)) ^ α) * (lam / (lam + t)) ^ (β - α) := by ring
    _ ≤ ((lam / (lam + t)) ^ α * (lam / (lam + s)) ^ α) * (lam / (lam + s)) ^ (β - α) :=
        mul_le_mul_of_nonneg_left hqp (mul_nonneg (rpow_nonneg hq_pos.le _)
          (rpow_nonneg (div_pos hlam (by linarith)).le _))
    _ = (lam / (lam + s)) ^ α * (lam / (lam + s)) ^ (β - α) * (lam / (lam + t)) ^ α := by ring

/-- Integrability of DCRE for `lomaxMeasure lam α` whenever `2 ≤ α` and `0 ≤ t`. -/
theorem integrableOn_dcre_lomaxMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : 2 ≤ α) {t : ℝ}
    (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ Real.negMulLog (survivalFun (lomaxMeasure lam α) x /
      survivalFun (lomaxMeasure lam α) t)) (Set.Ioi t) := by
  have hα0 : 0 < α := by linarith
  have hSt : 0 < survivalFun (lomaxMeasure lam α) t := by
    rw [survivalFun_lomaxMeasure hlam hα0 ht]; exact rpow_pos_of_pos (div_pos hlam (by linarith)) _
  let C : ℝ := 4 * (lam + t) ^ (α * (3 / 4 : ℝ))
  have hr_int : IntegrableOn (fun x : ℝ ↦ C * (x + lam) ^ (-(α * (3 / 4 : ℝ)))) (Set.Ioi t) := by
    have hbase : IntegrableOn (fun y : ℝ ↦ y ^ (-(α * (3 / 4 : ℝ)))) (Set.Ioi (t + lam)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
    have hmp := (measurePreserving_add_right volume lam).integrableOn_comp_preimage
      (measurableEmbedding_addRight lam) (f := fun y : ℝ ↦ y ^ (-(α * (3 / 4 : ℝ))))
      (s := Set.Ioi (t + lam))
    have hpre : (fun x : ℝ ↦ x + lam) ⁻¹' Set.Ioi (t + lam) = Set.Ioi t := by
      ext x; simp
    rw [hpre] at hmp
    exact (hmp.mpr hbase).const_mul C
  refine hr_int.mono' (Real.continuous_negMulLog.measurable.comp
    ((measurable_survivalFun _).div_const _)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
  have hx' : t < x := mem_Ioi.mp hx
  have hxt : 0 ≤ x := ht.trans hx'.le
  have hux : survivalFun (lomaxMeasure lam α) x / survivalFun (lomaxMeasure lam α) t =
      ((lam + t) / (lam + x)) ^ α := by
    rw [survivalFun_lomaxMeasure hlam hα0 hxt, survivalFun_lomaxMeasure hlam hα0 ht,
      ← div_rpow (div_pos hlam (by linarith)).le (div_pos hlam (by linarith)).le]
    congr 1; field_simp
  set u := ((lam + t) / (lam + x)) ^ α
  have hu_pos : 0 < u := rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  have hu_le1 : u ≤ 1 := rpow_le_one (div_pos (by linarith) (by linarith)).le
    ((div_le_one (by linarith)).mpr (by linarith)) hα0.le
  rw [hux, Real.norm_of_nonneg (Real.negMulLog_nonneg hu_pos.le hu_le1)]
  have hlog : -Real.log u ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hu_pos (-(1 / 4 : ℝ)))
    rw [Real.log_rpow hu_pos] at h1
    linarith [rpow_pos_of_pos hu_pos (-(1 / 4 : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
  have hpow_u : u * u ^ (-(1 / 4 : ℝ)) = u ^ (3 / 4 : ℝ) := by
    calc u * u ^ (-(1 / 4 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(1 / 4 : ℝ)) := by rw [rpow_one]
      _ = u ^ (3 / 4 : ℝ) := by rw [← rpow_add hu_pos]; norm_num
  have hpow_split : u ^ (3 / 4 : ℝ) = (lam + t) ^ (α * (3 / 4 : ℝ)) *
      (x + lam) ^ (-(α * (3 / 4 : ℝ))) := by
    dsimp [u]
    rw [← rpow_mul (div_pos (by linarith) (by linarith)).le,
      div_rpow (by linarith) (by linarith), div_eq_mul_inv,
      ← rpow_neg (by linarith), add_comm x lam]
  rw [Real.negMulLog_def]; dsimp
  nlinarith [hmul, hpow_u, hpow_split]

/-- Concrete non-vacuous witness for Theorem 8(i) (`dcre` form): for `t ≥ 0`,
`dcre (lomaxMeasure 1 3) t ≤ dcre (lomaxMeasure 1 2) t`. -/
theorem dcre_lomaxMeasure_le {t : ℝ} (ht : 0 ≤ t) :
    dcre (lomaxMeasure 1 3) t ≤ dcre (lomaxMeasure 1 2) t := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
    (α := 3))
  have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
    (α := 2))
  have hint2 := integrable_id_lomaxMeasure zero_lt_one (by norm_num : (1 : ℝ) < 2)
  have hint3 := integrable_id_lomaxMeasure zero_lt_one (by norm_num : (1 : ℝ) < 3)
  have hS20 : 0 < survivalFun (lomaxMeasure 1 2) 0 := by
    rw [survivalFun_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2) le_rfl]; norm_num
  have _ : IsDFR (lomaxMeasure 1 2) := isDFR_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have _ : IsIMRL (lomaxMeasure 1 2) := isIMRL_of_isDFR hint2 hS20
  have hS3t : 0 < survivalFun (lomaxMeasure 1 3) t := by
    rw [survivalFun_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3) ht]
    exact rpow_pos_of_pos (div_pos zero_lt_one (by linarith)) _
  exact dcre_le_of_hazardRateLe_isIMRL
    (hazardRateLe_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3))
    hint2 hint3 hS20 ht hS3t (integrableOn_dcre_lomaxMeasure zero_lt_one (by norm_num) ht)
    (integrableOn_dcre_lomaxMeasure zero_lt_one (by norm_num) ht)

/-- Concrete non-vacuous witness for Theorem 8(i) (`cre` form):
`cre (lomaxMeasure 1 3) ≤ cre (lomaxMeasure 1 2)`. -/
theorem cre_lomaxMeasure_le : cre (lomaxMeasure 1 3) ≤ cre (lomaxMeasure 1 2) := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
    (α := 3))
  have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
    (α := 2))
  have hS30 : survivalFun (lomaxMeasure 1 3) 0 = 1 :=
    survivalFun_zero_eq_one_of_measure_Iio_eq_zero (lomaxMeasure_Iio_zero zero_lt_one (by norm_num))
  have hS20 : survivalFun (lomaxMeasure 1 2) 0 = 1 :=
    survivalFun_zero_eq_one_of_measure_Iio_eq_zero (lomaxMeasure_Iio_zero zero_lt_one (by norm_num))
  simpa only [dcre_zero_eq_cre hS30, dcre_zero_eq_cre hS20] using dcre_lomaxMeasure_le le_rfl

end Theorem8

/-! ### Proposition 8: Corrected equilibrium GFR formula and untruncated `IsIMRL` comparison -/

section Proposition8

/-- Corrected equilibrium generalized failure rate identity (`ArXiv.tex` L1086–1087, restoring
missing factor `meanResidualLife μ τ₂`): for `0 < x`, `(x, τ₂) ∈ intervalDomain μ`,
`genFailureRate (equilibriumMeasure μ) (equilibriumPDFReal μ) x τ₂ =`
`(meanResidualLife μ x - (survivalFun μ τ₂ / survivalFun μ x) * meanResidualLife μ τ₂)⁻¹`. -/
theorem genFailureRate_equilibriumMeasure_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hmean : 0 < ∫ y, y ∂μ) {x τ₂ : ℝ}
    (hx : 0 < x) (hdom : (x, τ₂) ∈ intervalDomain μ) :
    genFailureRate (equilibriumMeasure μ) (equilibriumPDFReal μ) x τ₂ =
      (meanResidualLife μ x -
        (survivalFun μ τ₂ / survivalFun μ x) * meanResidualLife μ τ₂)⁻¹ := by
  have hlt := lt_of_mem_intervalDomain hdom
  have hSx : 0 < survivalFun μ x :=
    (survivalFun_nonneg μ τ₂).trans_lt (survivalFun_lt_of_mem_intervalDomain hdom)
  have hSe : survivalFun (equilibriumMeasure μ) x - survivalFun (equilibriumMeasure μ) τ₂ =
      (∫ u in Set.Ioc x τ₂, survivalFun μ u) / ∫ y, y ∂μ := by
    rw [survivalFun_equilibriumMeasure h0 hint hmean hx.le,
      survivalFun_equilibriumMeasure h0 hint hmean (hx.le.trans hlt.le), ← sub_div]
    congr 1
    rw [← Set.Ioc_union_Ioi_eq_Ioi hlt.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (integrableOn_survivalFun_Ioc μ x τ₂)
      (integrableOn_survivalFun_Ioi hint τ₂)]
    ring
  have hsplit : ∫ u in Set.Ioc x τ₂, survivalFun μ u =
      survivalFun μ x * meanResidualLife μ x - survivalFun μ τ₂ * meanResidualLife μ τ₂ := by
    have hx_eq : survivalFun μ x * meanResidualLife μ x = ∫ u in Set.Ioi x, survivalFun μ u := by
      rw [meanResidualLife_def, mul_div_cancel₀ _ hSx.ne']
    have hτ₂_eq : survivalFun μ τ₂ * meanResidualLife μ τ₂ =
        ∫ u in Set.Ioi τ₂, survivalFun μ u := by
      rcases (survivalFun_nonneg μ τ₂).eq_or_lt with h0τ | hτp
      · rw [← h0τ, zero_mul]
        symm
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          le_antisymm (h0τ ▸ antitone_survivalFun μ (mem_Ioi.mp hu).le) (survivalFun_nonneg μ u)
      · rw [meanResidualLife_def, mul_div_cancel₀ _ hτp.ne']
    rw [hx_eq, hτ₂_eq, ← Set.Ioc_union_Ioi_eq_Ioi hlt.le, setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (integrableOn_survivalFun_Ioc μ x τ₂)
      (integrableOn_survivalFun_Ioi hint τ₂)]
    ring
  rw [genFailureRate_def, equilibriumPDFReal_def, ite_eq_left hx, hSe, hsplit,
    div_div_div_cancel_right₀ hmean.ne', ← inv_div]
  congr 1
  field_simp [hSx.ne']

/-- Any `IsIMRL` probability law on `[0, ∞)` with positive mean has strictly positive survival on
`[0, ∞)`. -/
theorem survivalFun_pos_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsIMRL μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hmean : 0 < ∫ y, y ∂μ)
    {t : ℝ} (ht : 0 ≤ t) : 0 < survivalFun μ t := by
  by_contra hle
  have ht0 : survivalFun μ t = 0 := le_antisymm (not_lt.mp hle) (survivalFun_nonneg μ t)
  let A : Set ℝ := {x : ℝ | 0 ≤ x ∧ survivalFun μ x = 0}
  have hAne : A.Nonempty := ⟨t, ht, ht0⟩
  have hAbd : BddBelow A := ⟨0, fun _ hx ↦ hx.1⟩
  set b := sInf A
  have hb0 : 0 ≤ b := le_csInf hAne fun _ hx ↦ hx.1
  have hb_pos : 0 < b := by
    by_contra hb_le
    have hbz : b = 0 := le_antisymm (not_lt.mp hb_le) hb0
    have hS_zero : ∀ u > 0, survivalFun μ u = 0 := fun u hu ↦ by
      obtain ⟨x, hxA, hxu⟩ := (csInf_lt_iff hAbd hAne).mp (hbz ▸ hu)
      exact le_antisymm (hxA.2 ▸ antitone_survivalFun μ hxu.le) (survivalFun_nonneg μ u)
    have hint0 : ∫ u in Set.Ioi (0 : ℝ), survivalFun μ u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hS_zero u (mem_Ioi.mp hu)
    have hm0 := meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hint
    rw [meanResidualLife_def, hint0, zero_div] at hm0
    linarith
  set s := max 0 (b - (∫ y, y ∂μ) / 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hsb : s < b := max_lt hb_pos (by linarith)
  have hSs : 0 < survivalFun μ s := lt_of_le_of_ne (survivalFun_nonneg μ s) fun h0s ↦
    hsb.not_ge (csInf_le hAbd ⟨hs0, h0s.symm⟩)
  have hS_ub : ∀ u ∈ Set.Ioi b, survivalFun μ u = 0 := fun u hu ↦ by
    obtain ⟨x, hxA, hxu⟩ := (csInf_lt_iff hAbd hAne).mp (mem_Ioi.mp hu)
    exact le_antisymm (hxA.2 ▸ antitone_survivalFun μ hxu.le) (survivalFun_nonneg μ u)
  have hint_s : ∫ u in Set.Ioi s, survivalFun μ u = ∫ u in Set.Ioc s b, survivalFun μ u := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hsb.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (integrableOn_survivalFun_Ioc μ s b) (integrableOn_survivalFun_Ioi hint b),
      setIntegral_eq_zero_of_forall_eq_zero hS_ub, add_zero]
  have hint_bd : ∫ u in Set.Ioc s b, survivalFun μ u ≤ (b - s) * survivalFun μ s := by
    have hmono := setIntegral_mono_on (integrableOn_survivalFun_Ioc μ s b)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := survivalFun μ s))
      measurableSet_Ioc fun u hu ↦ antitone_survivalFun μ hu.1.le
    simpa only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hsb.le] using hmono
  have hmrl_s : meanResidualLife μ s ≤ (∫ y, y ∂μ) / 2 := by
    rw [meanResidualLife_def, hint_s, div_le_iff₀ hSs]
    exact hint_bd.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_right 0 (b - (∫ y, y ∂μ) / 2)]) hSs.le)
  have hm0 := meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hint
  have himrl := meanResidualLife_le_of_isIMRL μ le_rfl hs0 hSs
  linarith

/-- For an `IsIMRL` law on `[0, ∞)` with finite second moment, `equilibriumMeasure μ` is
`IsDFR`. -/
theorem isDFR_equilibriumMeasure_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hmean : 0 < ∫ y, y ∂μ) :
    IsDFR (equilibriumMeasure μ) := by
  have hint : Integrable id μ := memLp_one_iff_integrable.mp
    (MemLp.mono_exponent ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2)
      one_le_two)
  have hsupp : ∀ x ≥ 0, 0 < survivalFun μ x := fun _ hx ↦
    survivalFun_pos_of_isIMRL h0 hint hmean hx
  let g : ℝ → ℝ := fun x ↦ ∫ u in Set.Ioi x, survivalFun μ u
  have hm0 : meanResidualLife μ 0 = ∫ y, y ∂μ :=
    meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hint
  have hg_pos : ∀ x ≥ 0, 0 < g x := fun x hx ↦ by
    have hm := (hm0 ▸ meanResidualLife_le_of_isIMRL μ le_rfl hx (hsupp x hx))
    have heq : g x = survivalFun μ x * meanResidualLife μ x := by
      dsimp [g]; rw [meanResidualLife_def, mul_div_cancel₀ _ (hsupp x hx).ne']
    rw [heq]; exact mul_pos (hsupp x hx) (hmean.trans_le hm)
  have hcS : Continuous (survivalFun μ) := continuous_survivalFun_of_noAtoms μ
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_integral_survivalFun_Ioi hint x).continuousAt
  have hmrl_cont : ContinuousOn (fun x ↦ (-1 : ℝ) / meanResidualLife μ x) (Set.Ici 0) := by
    refine ContinuousOn.div continuousOn_const ?_ fun x hx ↦
      (hmean.trans_le (hm0 ▸ meanResidualLife_le_of_isIMRL μ le_rfl hx (hsupp x hx))).ne'
    exact (hgc.continuousOn.div hcS.continuousOn fun x hx ↦ (hsupp x hx).ne').congr fun x _ ↦
      meanResidualLife_def μ x
  have hlog_deriv : ∀ x ≥ 0, HasDerivAt (fun z ↦ Real.log (g z))
      (-1 / meanResidualLife μ x) x := fun x hx ↦ by
    have hd := (hasDerivAt_integral_survivalFun_Ioi hint x).log (hg_pos x hx).ne'
    refine hd.congr_deriv ?_
    rw [meanResidualLife_def]; field_simp [(hsupp x hx).ne']
  rw [isDFR_iff]
  intro s t δ hs hst hδ
  rw [survivalFun_equilibriumMeasure h0 hint hmean (by linarith),
    survivalFun_equilibriumMeasure h0 hint hmean (by linarith),
    survivalFun_equilibriumMeasure h0 hint hmean (by linarith),
    survivalFun_equilibriumMeasure h0 hint hmean hs]
  change (g (s + δ) / ∫ y, y ∂μ) * (g t / ∫ y, y ∂μ) ≤
    (g (t + δ) / ∫ y, y ∂μ) * (g s / ∫ y, y ∂μ)
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (mul_pos hmean hmean)]
  have hlog_sub : ∀ a ≥ 0,
      Real.log (g (a + δ)) - Real.log (g a) =
        ∫ u in (0 : ℝ)..δ, (-1 / meanResidualLife μ (a + u)) :=
    fun a ha ↦ by
      have hi : IntervalIntegrable (fun u ↦ -1 / meanResidualLife μ (a + u)) volume 0 δ :=
        (hmrl_cont.comp (continuous_const_add a).continuousOn fun u hu ↦
          Set.mem_Ici.mpr (by rw [uIcc_of_le hδ] at hu; linarith [hu.1])).intervalIntegrable
      simpa only [add_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ Real.log (g (a + z)))
          (fun u hu ↦ by
            rw [uIcc_of_le hδ] at hu
            exact ((hlog_deriv (a + u) (by linarith [hu.1])).comp u
              ((hasDerivAt_id' u).const_add a)).congr_deriv (by simp)) hi).symm
  have hmono_int : Real.log (g (s + δ)) - Real.log (g s) ≤
      Real.log (g (t + δ)) - Real.log (g t) := by
    rw [hlog_sub s hs, hlog_sub t (hs.trans hst)]
    refine intervalIntegral.integral_mono_on hδ
      ((hmrl_cont.comp (continuous_const_add s).continuousOn fun u hu ↦
        Set.mem_Ici.mpr (by rw [uIcc_of_le hδ] at hu; linarith [hu.1])).intervalIntegrable)
      ((hmrl_cont.comp (continuous_const_add t).continuousOn fun u hu ↦
        Set.mem_Ici.mpr (by rw [uIcc_of_le hδ] at hu; linarith [hu.1])).intervalIntegrable)
      fun u hu ↦ ?_
    have hsu : 0 ≤ s + u := by linarith [hu.1]
    have htu : s + u ≤ t + u := by linarith
    have hms : 0 < meanResidualLife μ (s + u) :=
      hmean.trans_le (hm0 ▸ meanResidualLife_le_of_isIMRL μ le_rfl hsu (hsupp _ hsu))
    have hmt : 0 < meanResidualLife μ (t + u) :=
      hmean.trans_le (hm0 ▸ meanResidualLife_le_of_isIMRL μ le_rfl (hsu.trans htu)
        (hsupp _ (hsu.trans htu)))
    have hle_m := meanResidualLife_le_of_isIMRL μ hsu htu (hsupp _ (hsu.trans htu))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left zero_le_one hms hle_m
  have hexp := Real.exp_le_exp.mpr hmono_int
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hg_pos _ (by linarith)),
    Real.exp_log (hg_pos _ hs), Real.exp_log (hg_pos _ (by linarith)),
    Real.exp_log (hg_pos _ (hs.trans hst)), div_le_div_iff₀ (hg_pos _ hs)
    (hg_pos _ (hs.trans hst))] at hexp
  exact hexp

/-- For an `IsIMRL` law on `[0, ∞)`, `μ ≤_hr equilibriumMeasure μ`. -/
theorem hazardRateLe_equilibriumMeasure_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmean : 0 < ∫ y, y ∂μ) : HazardRateLe μ (equilibriumMeasure μ) := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  have hSt : 0 < survivalFun μ t := survivalFun_pos_of_isIMRL h0 hint hmean (hs.trans hst)
  have hSs : 0 < survivalFun μ s := survivalFun_pos_of_isIMRL h0 hint hmean hs
  rw [survivalFun_equilibriumMeasure h0 hint hmean hs,
    survivalFun_equilibriumMeasure h0 hint hmean (hs.trans hst),
    show ∫ u in Set.Ioi s, survivalFun μ u = survivalFun μ s * meanResidualLife μ s by
      rw [meanResidualLife_def, mul_div_cancel₀ _ hSs.ne'],
    show ∫ u in Set.Ioi t, survivalFun μ u = survivalFun μ t * meanResidualLife μ t by
      rw [meanResidualLife_def, mul_div_cancel₀ _ hSt.ne'],
    mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hmean]
  have hm := meanResidualLife_le_of_isIMRL μ hs hst hSt
  nlinarith [mul_pos hSs hSt]

/-- Finite second moment of `μ` implies finite first moment of `equilibriumMeasure μ`. -/
theorem integrable_id_equilibriumMeasure_of_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hmean : 0 < ∫ y, y ∂μ) :
    Integrable id (equilibriumMeasure μ) := by
  have hint : Integrable id μ := memLp_one_iff_integrable.mp
    (MemLp.mono_exponent ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2)
      one_le_two)
  have ⟨_, hwd⟩ := equilibriumMeasure_eq_withDensity_ofReal h0 hint hmean
  rw [hwd, integrable_withDensity_ofReal_iff (measurable_equilibriumPDFReal μ).aemeasurable
    (ae_of_all _ fun x ↦ by
      rw [equilibriumPDFReal_def]; split_ifs
      · exact div_nonneg (survivalFun_nonneg μ x) hmean.le
      · exact le_rfl)]
  have hIoi : Integrable ((Set.Ioi (0 : ℝ)).indicator
      fun x ↦ (x - 0) * survivalFun μ x / ∫ y, y ∂μ) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integral_sub_sq_cond_Ioi h2 0).1.div_const _)
  refine hIoi.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 0 < x
  · dsimp only
    rw [Set.indicator_of_mem hx, smul_eq_mul, id_eq, equilibriumPDFReal_def, ite_eq_left hx]
    ring
  · dsimp only
    rw [Set.indicator_of_notMem hx, smul_eq_mul, id_eq, equilibriumPDFReal_def, ite_eq_right hx,
      zero_mul]

/-- Proposition 8 (repaired untruncated IMRL dynamic CRE form): if `[IsIMRL μ]` with finite
second moment and positive mean, then `dcre μ t ≤ dcre (equilibriumMeasure μ) t` for all
`t ≥ 0`. -/
theorem dcre_le_dcre_equilibriumMeasure_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hmean : 0 < ∫ y, y ∂μ) {t : ℝ} (ht : 0 ≤ t)
    (hdcreμ : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t))
    (hdcre_e : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (equilibriumMeasure μ) x / survivalFun (equilibriumMeasure μ) t)) (Set.Ioi t)) :
    dcre μ t ≤ dcre (equilibriumMeasure μ) t := by
  have hintμ : Integrable id μ := memLp_one_iff_integrable.mp
    (MemLp.mono_exponent ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2)
      one_le_two)
  have ⟨hprobe, hwde⟩ := equilibriumMeasure_eq_withDensity_ofReal h0 hintμ hmean
  have _ := nullSingletonClass_of_eq_withDensity hwde
  have hint_e := integrable_id_equilibriumMeasure_of_sq h0 h2 hmean
  have _ := isDFR_equilibriumMeasure_of_isIMRL h0 h2 hmean
  have hSe0 : 0 < survivalFun (equilibriumMeasure μ) 0 := by
    have hS01 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
    have hm0 : meanResidualLife μ 0 = ∫ y, y ∂μ :=
      meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hintμ
    have hI0 : ∫ u in Set.Ioi (0 : ℝ), survivalFun μ u = ∫ y, y ∂μ := by
      calc ∫ u in Set.Ioi (0 : ℝ), survivalFun μ u
          = survivalFun μ 0 * meanResidualLife μ 0 := by
            rw [meanResidualLife_def, mul_div_cancel₀ _ (hS01 ▸ one_ne_zero)]
        _ = ∫ y, y ∂μ := by rw [hS01, one_mul, hm0]
    rw [survivalFun_equilibriumMeasure h0 hintμ hmean le_rfl, hI0, div_self hmean.ne']
    exact zero_lt_one
  have _ := isIMRL_of_isDFR hint_e hSe0
  have hSμt := survivalFun_pos_of_isIMRL h0 hintμ hmean ht
  exact dcre_le_of_hazardRateLe_isIMRL (hazardRateLe_equilibriumMeasure_of_isIMRL h0 hintμ hmean)
    hint_e hintμ hSe0 ht hSμt hdcre_e hdcreμ

/-- Proposition 8 (repaired untruncated IMRL CRE form): `cre μ ≤ cre (equilibriumMeasure μ)`. -/
theorem cre_le_cre_equilibriumMeasure_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] (h0 : μ (Set.Iio 0) = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hmean : 0 < ∫ y, y ∂μ)
    (hcreμ : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0))
    (hcre_e : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun (equilibriumMeasure μ) x))
      (Set.Ioi 0)) :
    cre μ ≤ cre (equilibriumMeasure μ) := by
  have hintμ : Integrable id μ := memLp_one_iff_integrable.mp
    (MemLp.mono_exponent ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2)
      one_le_two)
  have ⟨hprobe, hwde⟩ := equilibriumMeasure_eq_withDensity_ofReal h0 hintμ hmean
  have _ := nullSingletonClass_of_eq_withDensity hwde
  have he0 : equilibriumMeasure μ (Set.Iio 0) = 0 := by
    rw [hwde, withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
    rw [equilibriumPDFReal_def, ite_eq_right (not_lt.mpr (mem_Iio.mp hx).le), ENNReal.ofReal_zero]
    rfl
  have hSμ0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hSe0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero he0
  simpa only [hSμ0, hSe0, div_one, dcre_zero_eq_cre hSμ0, dcre_zero_eq_cre hSe0] using
    dcre_le_dcre_equilibriumMeasure_of_isIMRL h0 h2 hmean le_rfl
      (by simpa only [hSμ0, div_one] using hcreμ) (by simpa only [hSe0, div_one] using hcre_e)

/-- Concrete non-vacuous witness of Proposition 8 (untruncated IMRL direction):
`cre (lomaxMeasure 1 3) ≤ cre (equilibriumMeasure (lomaxMeasure 1 3))`. -/
theorem cre_le_cre_equilibriumMeasure_lomaxMeasure :
    cre (lomaxMeasure 1 3) ≤ cre (equilibriumMeasure (lomaxMeasure 1 3)) := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
    (α := 3))
  have h0 := lomaxMeasure_Iio_zero zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have hint := integrable_id_lomaxMeasure zero_lt_one (by norm_num : (1 : ℝ) < 3)
  have h2 := integrable_sq_lomaxMeasure zero_lt_one (by norm_num : (2 : ℝ) < 3)
  have hmean : 0 < ∫ y, y ∂(lomaxMeasure 1 3) := by
    rw [← meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hint]
    exact meanResidualLife_pos (hint.sup (integrable_const 0))
      (survivalFun_pos_iff_cdf_lt_one.mp (by
        rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]; exact zero_lt_one))
  have _ : IsDFR (lomaxMeasure 1 3) := isDFR_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have _ : IsIMRL (lomaxMeasure 1 3) := isIMRL_of_isDFR hint
    (by rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]; exact zero_lt_one)
  have hS3 : ∀ x ≥ 0, survivalFun (lomaxMeasure 1 3) x = (1 / (1 + x)) ^ (3 : ℝ) := fun _ hx ↦
    survivalFun_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3) hx
  have h1add : Tendsto (fun z : ℝ ↦ 1 + z) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b - 1, fun z hz ↦ by linarith⟩
  have hSe_eq : ∀ x ≥ 0, survivalFun (equilibriumMeasure (lomaxMeasure 1 3)) x =
      (1 / (1 + x)) ^ (2 : ℝ) := by
    have hmean_val : ∫ y, y ∂(lomaxMeasure 1 3) = 1 / 2 := by
      have hm1 : ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ (-3 : ℝ) = 1 / 2 := by
        have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) *
            (1 + z) ^ (-2 : ℝ)) ((1 + x) ^ (-3 : ℝ)) x := fun x hx ↦ by
          refine ((((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := (-2 : ℝ))
            (Or.inl (by linarith [mem_Ioi.mp hx]))).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
          rw [show (-2 : ℝ) - 1 = -3 by norm_num]; ring
        have hcont : ContinuousWithinAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * (1 + z) ^ (-2 : ℝ))
            (Set.Ici 0) 0 := by fun_prop (disch := norm_num)
        have htend : Tendsto (fun z : ℝ ↦ -(1 / 2 : ℝ) * (1 + z) ^ (-2 : ℝ)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul
              ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1add)
        rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun x hx ↦ rpow_nonneg
          (by linarith [mem_Ioi.mp hx]) _) htend]
        norm_num
      rw [← meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hint, meanResidualLife_def,
        survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0, div_one]
      simpa only [← one_div, rpow_neg (by linarith : (0 : ℝ) ≤ 1 + _), inv_rpow] using
        (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          rw [hS3 x (mem_Ioi.mp hx).le, one_div, inv_rpow (by linarith [mem_Ioi.mp hx]),
            rpow_neg (by linarith [mem_Ioi.mp hx])]).trans hm1
    intro x hx
    rw [survivalFun_equilibriumMeasure h0 hint hmean hx, hmean_val]
    have hIoi : ∫ u in Set.Ioi x, survivalFun (lomaxMeasure 1 3) u =
        (1 / 2) * (1 / (1 + x)) ^ (2 : ℝ) := by
      have hderiv : ∀ u ∈ Set.Ioi x, HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) *
          (1 + z) ^ (-2 : ℝ)) ((1 + u) ^ (-3 : ℝ)) u := fun u hu ↦ by
        refine ((((hasDerivAt_id' u).const_add (1 : ℝ)).rpow_const (p := (-2 : ℝ))
          (Or.inl (by linarith [mem_Ioi.mp hu]))).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
        rw [show (-2 : ℝ) - 1 = -3 by norm_num]; ring
      have hcont : ContinuousWithinAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * (1 + z) ^ (-2 : ℝ))
          (Set.Ici x) x :=
        (((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith))).const_mul
          (-(1 / 2 : ℝ))).continuousWithinAt
      have htend : Tendsto (fun z : ℝ ↦ -(1 / 2 : ℝ) * (1 + z) ^ (-2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul
            ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1add)
      have hcongr : ∫ u in Set.Ioi x, survivalFun (lomaxMeasure 1 3) u =
          ∫ u in Set.Ioi x, (1 + u) ^ (-3 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          rw [hS3 u (hx.trans (mem_Ioi.mp hu).le), one_div,
            inv_rpow (by linarith [mem_Ioi.mp hu]), rpow_neg (by linarith [mem_Ioi.mp hu])]
      rw [hcongr, integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun u hu ↦ rpow_nonneg
        (by linarith [mem_Ioi.mp hu]) _) htend, zero_sub, neg_mul, neg_neg]
      rw [show (1 + x) ^ (-2 : ℝ) = (1 / (1 + x)) ^ (2 : ℝ) by
        rw [one_div, inv_rpow (by linarith), rpow_neg (by linarith)]]
    rw [hIoi, mul_div_cancel_left₀ _ (by norm_num)]
  have hcre3 : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun (lomaxMeasure 1 3) x))
      (Set.Ioi 0) := by
    have hS30 : survivalFun (lomaxMeasure 1 3) 0 = 1 :=
      survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
    simpa only [hS30, div_one] using
      integrableOn_dcre_lomaxMeasure zero_lt_one (by norm_num : (2 : ℝ) ≤ 3) le_rfl
  have hcre_e : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (equilibriumMeasure (lomaxMeasure 1 3)) x)) (Set.Ioi 0) := by
    have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2)
    have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
      (α := 2))
    have hS20 : survivalFun (lomaxMeasure 1 2) 0 = 1 :=
      survivalFun_zero_eq_one_of_measure_Iio_eq_zero
        (lomaxMeasure_Iio_zero zero_lt_one (by norm_num : (0 : ℝ) < 2))
    have h2_int : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun (lomaxMeasure 1 2) x))
        (Set.Ioi 0) := by
      simpa only [hS20, div_one] using
        integrableOn_dcre_lomaxMeasure zero_lt_one (by norm_num : (2 : ℝ) ≤ 2) le_rfl
    exact h2_int.congr_fun (fun x hx ↦ by
      dsimp only
      rw [hSe_eq x (mem_Ioi.mp hx).le,
        survivalFun_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 2) (mem_Ioi.mp hx).le])
      measurableSet_Ioi
  exact cre_le_cre_equilibriumMeasure_of_isIMRL h0 h2 hmean hcre3 hcre_e

end Proposition8

/-! ### Proposition 9: Proportional odds family (`eq (42)`) and `IsIMRL` comparison -/

section Proposition9

/-- Proportional odds density $g_p(x) = \frac{p f_X(x)}{[1 - (1 - p)\overline{F}_X(x)]^2}$ from
eq (42) (`ArXiv.tex` L1095). -/
noncomputable def propOddsPDFReal (μ : Measure ℝ) (f : ℝ → ℝ) (p x : ℝ) : ℝ :=
  p * f x / (1 - (1 - p) * survivalFun μ x) ^ 2

/-- Definitional expansion of `propOddsPDFReal`. -/
theorem propOddsPDFReal_def (μ : Measure ℝ) (f : ℝ → ℝ) (p x : ℝ) :
    propOddsPDFReal μ f p x = p * f x / (1 - (1 - p) * survivalFun μ x) ^ 2 := by rfl

/-- Proportional odds distribution $X^{(p)}$ associated to `μ`, density `f`, and tilt parameter
`p ∈ (0, 1]` (`ArXiv.tex` L1093–1096). -/
noncomputable def propOddsMeasure (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (propOddsPDFReal μ f p x)

/-- Definitional expansion of `propOddsMeasure`. -/
theorem propOddsMeasure_def (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    propOddsMeasure μ f p = volume.withDensity fun x ↦ ENNReal.ofReal (propOddsPDFReal μ f p x) :=
  by rfl

/-- `AEMeasurable` property for `propOddsPDFReal`. -/
theorem aemeasurable_propOddsPDFReal (μ : Measure ℝ) {f : ℝ → ℝ} (hfm : AEMeasurable f) (p : ℝ) :
    AEMeasurable (propOddsPDFReal μ f p) :=
  (hfm.const_mul p).div ((measurable_const.sub ((measurable_survivalFun μ).const_mul
    (1 - p))).pow_const 2).aemeasurable

private lemma propOdds_denom_pos {p u : ℝ} (hp1 : p ≤ 1) (hu1 : u ≤ 1) :
    p ≤ 1 - (1 - p) * u := by
  nlinarith

/-- Integrability of `propOddsPDFReal μ f p` on `ℝ` when `0 < p ≤ 1`. -/
theorem integrable_propOddsPDFReal {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Integrable (propOddsPDFReal μ f p) volume := by
  have hif := TauCeti.Probability.integrable_of_eq_withDensity hμ hfm hfnn
  refine (hif.const_mul p⁻¹).mono' (aemeasurable_propOddsPDFReal μ hfm p).aestronglyMeasurable ?_
  filter_upwards [hfnn] with x hfx
  have hden := propOdds_denom_pos hp1 (survivalFun_le_one μ x)
  have hnn : 0 ≤ propOddsPDFReal μ f p x := by
    rw [propOddsPDFReal_def]; exact div_nonneg (mul_nonneg hp0.le hfx) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn, propOddsPDFReal_def,
    div_le_iff₀ (pow_pos (hp0.trans_le hden) 2)]
  have hsq : p ^ 2 ≤ (1 - (1 - p) * survivalFun μ x) ^ 2 := by nlinarith
  calc p * f x = p⁻¹ * f x * p ^ 2 := by field_simp [hp0.ne']
    _ ≤ p⁻¹ * f x * (1 - (1 - p) * survivalFun μ x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (inv_nonneg.mpr hp0.le) hfx)

private lemma integral_Ioc_propOddsPDFReal {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, propOddsPDFReal μ f p x =
      p * survivalFun μ a / (1 - (1 - p) * survivalFun μ a) -
        p * survivalFun μ b / (1 - (1 - p) * survivalFun μ b) := by
  have hcdf :=
    TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hfnn a b
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) a b :=
    continuousOn_const.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t _ ↦ hasDerivAt_const t _) intervalIntegrable_const
  have hS : AbsolutelyContinuousOnInterval (survivalFun μ) a b := by
    have hEq : survivalFun μ = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
    rw [hEq]; exact hconst.sub hcdf
  have hden0 : ∀ t ∈ Set.uIcc a b, 1 - (1 - p) * survivalFun μ t ≠ 0 := fun t _ ↦
    (hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ t))).ne'
  have hF : AbsolutelyContinuousOnInterval
      (fun t ↦ p * survivalFun μ t / (1 - (1 - p) * survivalFun μ t)) a b :=
    (hS.const_mul p).div (hconst.sub (hS.const_mul (1 - p))) hden0
  have hae_d : ∀ᵐ t, t ∈ Set.uIoc a b →
      HasDerivAt (fun z ↦ p * survivalFun μ z / (1 - (1 - p) * survivalFun μ z))
        (-propOddsPDFReal μ f p t) t := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn] with t ht _
    have hSd : HasDerivAt (survivalFun μ) (-f t) t := by
      have hEq : survivalFun μ = fun z ↦ 1 - cdf μ z := funext (survivalFun_def μ)
      rw [hEq]
      exact ((hasDerivAt_const t _).sub ht).congr_deriv (by ring)
    have hqd := (hSd.const_mul p).div ((hasDerivAt_const t (1 : ℝ)).sub (hSd.const_mul (1 - p)))
      (hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ t))).ne'
    refine hqd.congr_deriv ?_
    dsimp only [Pi.sub_apply]
    rw [propOddsPDFReal_def]
    field_simp [(hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ t))).ne']
    ring
  have hint := hF.integral_eq_sub_of_ae_hasDerivAt hae_d
  rw [intervalIntegral.integral_of_le hab, integral_neg] at hint
  linarith

private lemma tendsto_propOdds_ratio_atTop {μ : Measure ℝ} (p : ℝ) :
    Tendsto (fun x : ℝ ↦ p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x)) atTop (𝓝 0) := by
  have hS_eq : survivalFun μ = fun x ↦ 1 - cdf μ x := funext (survivalFun_def μ)
  have hSlim : Tendsto (survivalFun μ) atTop (𝓝 0) := by
    rw [hS_eq, show (0 : ℝ) = 1 - 1 by norm_num]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atTop (μ := μ))
  have h1 : Tendsto (fun x : ℝ ↦ p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x))
      atTop (𝓝 (p * 0 / (1 - (1 - p) * 0))) :=
    ((tendsto_const_nhds (x := p)).mul hSlim).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 - p))).mul hSlim)) (by norm_num)
  simpa using h1

private lemma tendsto_propOdds_ratio_atBot {μ : Measure ℝ} {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun x : ℝ ↦ p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x)) atBot (𝓝 1) := by
  have hS_eq : survivalFun μ = fun x ↦ 1 - cdf μ x := funext (survivalFun_def μ)
  have hSlim : Tendsto (survivalFun μ) atBot (𝓝 1) := by
    rw [hS_eq]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atBot (μ := μ))
  have h1 : Tendsto (fun x : ℝ ↦ p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x))
      atBot (𝓝 (p * 1 / (1 - (1 - p) * 1))) :=
    ((tendsto_const_nhds (x := p)).mul hSlim).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 - p))).mul hSlim)) (by linarith)
  simpa [div_self hp0.ne'] using h1

/-- For `0 < p ≤ 1`, `propOddsMeasure μ f p` is a probability measure. -/
theorem isProbabilityMeasure_propOddsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (propOddsMeasure μ f p) := by
  refine ⟨?_⟩
  have hint := integrable_propOddsPDFReal hμ hfm hfnn hp0 hp1
  have hf_nn : 0 ≤ᵐ[volume] propOddsPDFReal μ f p := hfnn.mono fun x hx ↦ by
    rw [propOddsPDFReal_def]; exact div_nonneg (mul_nonneg hp0.le hx) (sq_nonneg _)
  let A : ℕ → Set ℝ := fun n ↦ Set.Ioc (-(n : ℝ)) n
  have hmono : Monotone A := fun m n hmn ↦ Set.Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn))
    (Nat.cast_le.mpr hmn)
  have huniv : (⋃ n : ℕ, A n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true, A]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hlim_meas := MeasureTheory.tendsto_measure_iUnion_atTop (μ := propOddsMeasure μ f p) hmono
  rw [huniv] at hlim_meas
  have hval : ∀ n : ℕ, propOddsMeasure μ f p (A n) =
      ENNReal.ofReal (p * survivalFun μ (-(n : ℝ)) / (1 - (1 - p) * survivalFun μ (-(n : ℝ))) -
        p * survivalFun μ n / (1 - (1 - p) * survivalFun μ n)) := fun n ↦ by
    have hle : -(n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [propOddsMeasure_def, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hf_nn),
      integral_Ioc_propOddsPDFReal hμ hfm hfnn hp0 hp1 hle]
  have htop : Tendsto (fun n : ℕ ↦ p * survivalFun μ n / (1 - (1 - p) * survivalFun μ n))
      atTop (𝓝 0) :=
    (tendsto_propOdds_ratio_atTop (μ := μ) p).comp tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n : ℕ ↦
      p * survivalFun μ (-(n : ℝ)) / (1 - (1 - p) * survivalFun μ (-(n : ℝ)))) atTop (𝓝 1) :=
    (tendsto_propOdds_ratio_atBot (μ := μ) hp0).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlim_val : Tendsto (fun n : ℕ ↦ propOddsMeasure μ f p (A n)) atTop (𝓝 1) := by
    simp only [hval]
    simpa only [Function.comp_def, sub_zero, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hbot.sub htop)
  exact tendsto_nhds_unique hlim_meas hlim_val

/-- Formula for the survival function of `propOddsMeasure μ f p` (`ArXiv.tex` eq (42)):
`survivalFun (propOddsMeasure μ f p) x = p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x)`.
-/
theorem survivalFun_propOddsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x : ℝ) :
    survivalFun (propOddsMeasure μ f p) x =
      p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x) := by
  have _ := isProbabilityMeasure_propOddsMeasure hμ hfm hfnn hp0 hp1
  have hint := integrable_propOddsPDFReal hμ hfm hfnn hp0 hp1
  have hf_nn : 0 ≤ᵐ[volume] propOddsPDFReal μ f p := hfnn.mono fun z hz ↦ by
    rw [propOddsPDFReal_def]; exact div_nonneg (mul_nonneg hp0.le hz) (sq_nonneg _)
  let A : ℕ → Set ℝ := fun n ↦ Set.Ioc x (x + (n : ℝ))
  have hmono : Monotone A := fun m n hmn ↦
    Set.Ioc_subset_Ioc_right (add_le_add le_rfl (Nat.cast_le.mpr hmn))
  have hioi : (⋃ n : ℕ, A n) = Set.Ioi x := by
    ext z; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi, A]; constructor
    · rintro ⟨_, h1, _⟩; exact h1
    · intro hz; obtain ⟨n, hn⟩ := exists_nat_gt (z - x)
      exact ⟨n, hz, by linarith⟩
  have hlim_meas := MeasureTheory.tendsto_measure_iUnion_atTop (μ := propOddsMeasure μ f p) hmono
  rw [hioi] at hlim_meas
  have hval : ∀ n : ℕ, propOddsMeasure μ f p (A n) =
      ENNReal.ofReal (p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x) -
        p * survivalFun μ (x + n) / (1 - (1 - p) * survivalFun μ (x + n))) := fun n ↦ by
    have hle : x ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [propOddsMeasure_def, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hf_nn),
      integral_Ioc_propOddsPDFReal hμ hfm hfnn hp0 hp1 hle]
  have haddx : Tendsto (fun n : ℕ ↦ x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (b - x)
      exact ⟨N, fun n hn ↦ by have h1 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith⟩
  have htop : Tendsto (fun n : ℕ ↦
      p * survivalFun μ (x + n) / (1 - (1 - p) * survivalFun μ (x + n))) atTop (𝓝 0) :=
    (tendsto_propOdds_ratio_atTop (μ := μ) p).comp haddx
  have hlim_val : Tendsto (fun n : ℕ ↦ propOddsMeasure μ f p (A n)) atTop
      (𝓝 (ENNReal.ofReal (p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x)))) := by
    simp only [hval]
    simpa only [Function.comp_def, sub_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := p * survivalFun μ x / (1 - (1 - p) * survivalFun μ x))).sub htop)
  have heq_m := tendsto_nhds_unique hlim_meas hlim_val
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, heq_m, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg hp0.le (survivalFun_nonneg μ x))
      (hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ x))).le)]

/-- Generalized failure rate comparison for the proportional odds family: for `0 < p ≤ 1` and
`(x, τ₂) ∈ intervalDomain μ`,
`genFailureRate μ f x τ₂ ≤ genFailureRate (propOddsMeasure μ f p) (propOddsPDFReal μ f p) x τ₂`.
-/
theorem genFailureRate_le_propOddsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {x τ₂ : ℝ}
    (hx : 0 ≤ f x) (hdom : (x, τ₂) ∈ intervalDomain μ) :
    genFailureRate μ f x τ₂ ≤
      genFailureRate (propOddsMeasure μ f p) (propOddsPDFReal μ f p) x τ₂ := by
  have hlt := lt_of_mem_intervalDomain hdom
  have hSμ := survivalFun_sub_pos_of_mem_intervalDomain hdom
  have hden_x : 0 < 1 - (1 - p) * survivalFun μ x :=
    hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ x))
  have hden_τ : 0 < 1 - (1 - p) * survivalFun μ τ₂ :=
    hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ τ₂))
  have hdiff : survivalFun (propOddsMeasure μ f p) x - survivalFun (propOddsMeasure μ f p) τ₂ =
      p * (survivalFun μ x - survivalFun μ τ₂) /
        ((1 - (1 - p) * survivalFun μ x) * (1 - (1 - p) * survivalFun μ τ₂)) := by
    rw [survivalFun_propOddsMeasure hμ hfm hfnn hp0 hp1 x,
      survivalFun_propOddsMeasure hμ hfm hfnn hp0 hp1 τ₂,
      div_sub_div _ _ hden_x.ne' hden_τ.ne']
    congr 1; ring
  rw [genFailureRate_def, genFailureRate_def, propOddsPDFReal_def, hdiff,
    show (p * f x / (1 - (1 - p) * survivalFun μ x) ^ 2) /
      (p * (survivalFun μ x - survivalFun μ τ₂) /
        ((1 - (1 - p) * survivalFun μ x) * (1 - (1 - p) * survivalFun μ τ₂))) =
      (f x / (survivalFun μ x - survivalFun μ τ₂)) *
        ((1 - (1 - p) * survivalFun μ τ₂) / (1 - (1 - p) * survivalFun μ x)) by
      field_simp [hp0.ne', hden_x.ne', hden_τ.ne', hSμ.ne']]
  refine le_mul_of_one_le_right (div_nonneg hx hSμ.le) ?_
  rw [one_le_div hden_x]
  nlinarith [antitone_survivalFun μ hlt.le, hp1]

/-- Likelihood-ratio order for the proportional odds family: for `0 < p ≤ 1`,
`propOddsMeasure μ f p ≤_lr μ`. -/
theorem isLikelihoodRatioDominated_propOddsMeasure {μ : Measure ℝ} {f : ℝ → ℝ}
    (hfnn : ∀ x, 0 ≤ f x) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsLikelihoodRatioDominated (propOddsPDFReal μ f p) f := by
  rw [isLikelihoodRatioDominated_iff]
  refine ⟨fun x ↦ div_nonneg (mul_nonneg hp0.le (hfnn x)) (sq_nonneg _), hfnn, fun x y hxy ↦ ?_⟩
  rw [propOddsPDFReal_def, propOddsPDFReal_def]
  have hden_x : 0 < 1 - (1 - p) * survivalFun μ x :=
    hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ x))
  have hden_y : 0 < 1 - (1 - p) * survivalFun μ y :=
    hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ y))
  have hle_den : 1 - (1 - p) * survivalFun μ x ≤ 1 - (1 - p) * survivalFun μ y := by
    nlinarith [antitone_survivalFun μ hxy, hp1]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hden_y 2) (pow_pos hden_x 2)]
  have hsq : (1 - (1 - p) * survivalFun μ x) ^ 2 ≤ (1 - (1 - p) * survivalFun μ y) ^ 2 := by
    nlinarith
  calc p * f y * f x * (1 - (1 - p) * survivalFun μ x) ^ 2
      = p * f x * f y * (1 - (1 - p) * survivalFun μ x) ^ 2 := by ring
    _ ≤ p * f x * f y * (1 - (1 - p) * survivalFun μ y) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg hp0.le (hfnn x)) (hfnn y))

/-- Hazard-rate order for the proportional odds family: for `0 < p ≤ 1`,
`propOddsMeasure μ f p ≤_hr μ`. -/
theorem hazardRateLe_propOddsMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HazardRateLe (propOddsMeasure μ f p) μ := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  rw [survivalFun_propOddsMeasure hμ hfm hfnn hp0 hp1 t,
    survivalFun_propOddsMeasure hμ hfm hfnn hp0 hp1 s]
  have hden_s : 0 < 1 - (1 - p) * survivalFun μ s :=
    hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ s))
  have hden_t : 0 < 1 - (1 - p) * survivalFun μ t :=
    hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ t))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_t hden_s]
  have hle_den : 1 - (1 - p) * survivalFun μ s ≤ 1 - (1 - p) * survivalFun μ t := by
    nlinarith [antitone_survivalFun μ hst, hp1]
  have hmul : p * survivalFun μ t * survivalFun μ s * (1 - (1 - p) * survivalFun μ s) ≤
      p * survivalFun μ t * survivalFun μ s * (1 - (1 - p) * survivalFun μ t) :=
    mul_le_mul_of_nonneg_left hle_den (mul_nonneg (mul_nonneg hp0.le (survivalFun_nonneg μ t))
      (survivalFun_nonneg μ s))
  linarith

/-- Proposition 9, first-step truncated expectation bound (`ArXiv.tex` L1100–1107):
`crie (propOddsMeasure μ f p) τ₁ τ₂ ≤ ∫ y, dtMrl μ y τ₂ ∂(truncIntervalMeasure ...)` . -/
theorem crie_propOddsMeasure_le_integral_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : ∀ x, 0 ≤ f x) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    crie (propOddsMeasure μ f p) τ₁ τ₂ ≤
      ∫ y, dtMrl μ y τ₂ ∂(truncIntervalMeasure (propOddsMeasure μ f p) τ₁ τ₂) := by
  have _ := isProbabilityMeasure_propOddsMeasure hμ hfm (ae_of_all _ hfnn) hp0 hp1
  have hdom' : ∀ x ∈ Set.Ico τ₁ τ₂,
      (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain (propOddsMeasure μ f p) := by
    intro x hx
    refine ⟨hdom x hx, ?_⟩
    have hden_x : 0 < 1 - (1 - p) * survivalFun μ x :=
      hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ x))
    have hden_τ : 0 < 1 - (1 - p) * survivalFun μ τ₂ :=
      hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ τ₂))
    have hltS : survivalFun (propOddsMeasure μ f p) τ₂ <
        survivalFun (propOddsMeasure μ f p) x := by
      rw [survivalFun_propOddsMeasure hμ hfm (ae_of_all _ hfnn) hp0 hp1 x,
        survivalFun_propOddsMeasure hμ hfm (ae_of_all _ hfnn) hp0 hp1 τ₂,
        div_lt_div_iff₀ hden_τ hden_x]
      have hltS_μ := survivalFun_lt_of_mem_intervalDomain (hdom x hx)
      nlinarith [hp0]
    rw [mem_intervalDomain_iff]
    rw [survivalFun_def, survivalFun_def] at hltS
    linarith
  exact crie_le_integral_dtMrl_of_genFailureRate_le hμ hfm (ae_of_all _ hfnn)
    (propOddsMeasure_def μ f p) (aemeasurable_propOddsPDFReal μ hfm p) (ae_of_all _ fun x ↦ by
      rw [propOddsPDFReal_def]; exact div_nonneg (mul_nonneg hp0.le (hfnn x)) (sq_nonneg _))
    hτ hdom' fun t ht ↦ genFailureRate_le_propOddsMeasure hμ hfm (ae_of_all _ hfnn) hp0 hp1
      (hfnn t) (hdom t ht)

private lemma propOddsMeasure_Iio_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) (p : ℝ) :
    propOddsMeasure μ f p (Set.Iio 0) = 0 := by
  have hμ_iio : μ (Set.Iio 0) = 0 := h0
  rw [hμ, withDensity_apply _ measurableSet_Iio] at hμ_iio
  have h0' := (setLIntegral_eq_zero_iff' measurableSet_Iio
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hfm).restrict).mp hμ_iio
  rw [propOddsMeasure_def, withDensity_apply _ measurableSet_Iio]
  refine (setLIntegral_eq_zero_iff' measurableSet_Iio
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (aemeasurable_propOddsPDFReal μ hfm p)).restrict).mpr ?_
  filter_upwards [hfnn, h0'] with x hfx h0x hx
  have hfx0 : f x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (h0x hx)) hfx
  simp [propOddsPDFReal_def, hfx0]

private lemma integrable_id_propOddsMeasure {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (hint : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Integrable id (propOddsMeasure μ f p) := by
  have hp_m := aemeasurable_propOddsPDFReal μ hfm p
  have hp_nn : 0 ≤ᵐ[volume] propOddsPDFReal μ f p := hfnn.mono fun x hx ↦ by
    rw [propOddsPDFReal_def]; exact div_nonneg (mul_nonneg hp0.le hx) (sq_nonneg _)
  rw [propOddsMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_m hp_nn]
  have hfx_int : Integrable (fun x : ℝ ↦ f x • id x) volume :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hfnn).mp (hμ ▸ hint)
  refine (hfx_int.norm.const_mul p⁻¹).mono'
    (hp_m.aestronglyMeasurable.smul measurable_id.aestronglyMeasurable) ?_
  filter_upwards [hfnn] with x hx
  have hden := propOdds_denom_pos hp1 (survivalFun_le_one μ x)
  have hp_le : propOddsPDFReal μ f p x ≤ p⁻¹ * f x := by
    rw [propOddsPDFReal_def, div_le_iff₀ (pow_pos (hp0.trans_le hden) 2)]
    have hsq : p ^ 2 ≤ (1 - (1 - p) * survivalFun μ x) ^ 2 := by nlinarith
    calc p * f x = p⁻¹ * f x * p ^ 2 := by field_simp [hp0.ne']
      _ ≤ p⁻¹ * f x * (1 - (1 - p) * survivalFun μ x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (inv_nonneg.mpr hp0.le) hx)
  have hhp_nn : 0 ≤ propOddsPDFReal μ f p x := by
    rw [propOddsPDFReal_def]; exact div_nonneg (mul_nonneg hp0.le hx) (sq_nonneg _)
  simp only [smul_eq_mul, id_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hhp_nn,
    abs_of_nonneg hx]
  calc propOddsPDFReal μ f p x * |x| ≤ (p⁻¹ * f x) * |x| :=
        mul_le_mul_of_nonneg_right hp_le (abs_nonneg x)
    _ = p⁻¹ * (f x * |x|) := by ring

/-- Proposition 9 (repaired untruncated `IsIMRL` dynamic CRE form): for `0 < p ≤ 1` and
`[IsIMRL μ]` on `[0, ∞)` with finite mean and integrable DCRE,
`dcre (propOddsMeasure μ f p) t ≤ dcre μ t`. -/
theorem dcre_propOddsMeasure_le_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmean : 0 < ∫ y, y ∂μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hdcreμ : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    dcre (propOddsMeasure μ f p) t ≤ dcre μ t := by
  have _ : IsProbabilityMeasure (propOddsMeasure μ f p) :=
    isProbabilityMeasure_propOddsMeasure hμ hfm hfnn hp0 hp1
  have _ : NullSingletonClass (propOddsMeasure μ f p) :=
    nullSingletonClass_of_eq_withDensity (propOddsMeasure_def μ f p)
  have hSμt : 0 < survivalFun μ t := survivalFun_pos_of_isIMRL h0 hint hmean ht
  have hSμ0 : 0 < survivalFun μ 0 := survivalFun_pos_of_isIMRL h0 hint hmean le_rfl
  have hSνt : 0 < survivalFun (propOddsMeasure μ f p) t := by
    rw [survivalFun_propOddsMeasure hμ hfm hfnn hp0 hp1 t]
    exact div_pos (mul_pos hp0 hSμt)
      (hp0.trans_le (propOdds_denom_pos hp1 (survivalFun_le_one μ t)))
  have hintν := integrable_id_propOddsMeasure hμ hfm hfnn hint hp0 hp1
  have hhr := hazardRateLe_propOddsMeasure hμ hfm hfnn hp0 hp1
  exact dcre_le_of_hazardRateLe_isIMRL hhr hint hintν hSμ0 ht hSνt hdcreμ
    (dcre_le_of_hazardRateLe hhr hintν hint ht hSνt hSμt hdcreμ).1

/-- Proposition 9 (repaired untruncated `IsIMRL` CRE form): for `0 < p ≤ 1` and `[IsIMRL μ]` on
`[0, ∞)` with finite mean and integrable CRE, `cre (propOddsMeasure μ f p) ≤ cre μ`. -/
theorem cre_propOddsMeasure_le_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmean : 0 < ∫ y, y ∂μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcreμ : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0)) :
    cre (propOddsMeasure μ f p) ≤ cre μ := by
  have _ : IsProbabilityMeasure (propOddsMeasure μ f p) :=
    isProbabilityMeasure_propOddsMeasure hμ hfm hfnn hp0 hp1
  have _ : NullSingletonClass (propOddsMeasure μ f p) :=
    nullSingletonClass_of_eq_withDensity (propOddsMeasure_def μ f p)
  have hμ0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hν0 : survivalFun (propOddsMeasure μ f p) 0 = 1 :=
    survivalFun_zero_eq_one_of_measure_Iio_eq_zero (propOddsMeasure_Iio_zero hμ hfm hfnn h0 p)
  simpa only [hμ0, hν0, div_one, dcre_zero_eq_cre hμ0, dcre_zero_eq_cre hν0] using
    dcre_propOddsMeasure_le_of_isIMRL hμ hfm hfnn h0 hint hmean hp0 hp1 le_rfl
      (by simpa only [hμ0, div_one] using hcreμ)

/-- Concrete non-vacuous witness of Proposition 9 on Lomax(`1`, `3`) with `p = 1/2`:
`cre (propOddsMeasure (lomaxMeasure 1 3) (fun x ↦ paretoPDFReal 1 3 (x + 1)) (1 / 2)) ≤`
`cre (lomaxMeasure 1 3)`. -/
theorem cre_propOddsMeasure_lomaxMeasure_le :
    cre (propOddsMeasure (lomaxMeasure 1 3) (fun x ↦ paretoPDFReal 1 3 (x + 1)) (1 / 2)) ≤
      cre (lomaxMeasure 1 3) := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have hμ : lomaxMeasure 1 3 =
      volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal 1 3 (x + 1)) :=
    lomaxMeasure_eq_withDensity_ofReal
  have _ := nullSingletonClass_of_eq_withDensity hμ
  have hfm : AEMeasurable (fun x : ℝ ↦ paretoPDFReal 1 3 (x + 1)) :=
    ((ProbabilityTheory.measurable_paretoPDFReal 1 3).comp
      (measurable_id.add_const 1)).aemeasurable
  have hfnn : 0 ≤ᵐ[volume] fun x : ℝ ↦ paretoPDFReal 1 3 (x + 1) :=
    ae_of_all _ fun x ↦ ProbabilityTheory.paretoPDFReal_nonneg zero_le_one (by norm_num) (x + 1)
  have h0 := lomaxMeasure_Iio_zero zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have hint := integrable_id_lomaxMeasure zero_lt_one (by norm_num : (1 : ℝ) < 3)
  have hmean : 0 < ∫ y, y ∂(lomaxMeasure 1 3) := by
    rw [← meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0 hint]
    exact meanResidualLife_pos (hint.sup (integrable_const 0))
      (survivalFun_pos_iff_cdf_lt_one.mp (by
        rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]; exact zero_lt_one))
  have _ : IsDFR (lomaxMeasure 1 3) := isDFR_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
  have _ : IsIMRL (lomaxMeasure 1 3) := isIMRL_of_isDFR hint
    (by rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]; exact zero_lt_one)
  have hS30 : survivalFun (lomaxMeasure 1 3) 0 = 1 :=
    survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hcre3 : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun (lomaxMeasure 1 3) x))
      (Set.Ioi 0) := by
    simpa only [hS30, div_one] using
      integrableOn_dcre_lomaxMeasure zero_lt_one (by norm_num : (2 : ℝ) ≤ 3) le_rfl
  exact cre_propOddsMeasure_le_of_isIMRL hμ hfm hfnn h0 hint hmean (by norm_num) (by norm_num) hcre3

end Proposition9

end Papers.arxiv_2603_16037
