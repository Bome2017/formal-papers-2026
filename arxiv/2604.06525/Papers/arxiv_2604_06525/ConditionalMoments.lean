module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.TrajectoryBound

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Moments, Mini-Batch Variances, and Lemma 6 (`\label{prop:exp}`)

This module develops the shared probability, measurability, mini-batch oracle-stream, and
conditional-expectation infrastructure for the in-expectation convergence analysis of
`arXiv:2604.06525` (`\label{a:unbiasness}`, `\label{assump:Bounded local variance}`,
`\label{prop:exp}`):

1. **Conditional orthogonality and monotone-truncation conditional expectation**:
   `probReal_le_one`, `integral_indicator_inner_eq_zero_of_condExp_eq_zero`,
   `integral_inner_eq_zero_of_condExp_eq_zero`,
   `integrableOn_mul_and_setIntegral_le_of_condExp_le`,
   `integrable_mul_and_integral_le_of_condExp_le`,
   `setIntegral_const_bound_of_condExp`, `integral_mul_le_of_condExp_le`, and
   `sq_integral_mul_le_mul_integral_sq`.
2. **Mini-batch oracle-stream bridge (Assumptions 1 and 3)**:
   `condExp_batchAvg_eq_of_unbiased`, `condExp_batchAvg_sq_le`,
   `condExp_avgSampleLocalSmooth_sq_le`, and `condExp_le_of_subsigma`.
3. **Adapted measurability of stepsizes, scaling sequences, iterates, composite objective, and
   proximal/reduced-gradient maps**:
   `stronglyMeasurable_guardedMin`, `stronglyMeasurable_stepsizeFixedN`,
   `stronglyMeasurable_stepsizeAnytime`, `stronglyMeasurable_vMax`,
   `stronglyMeasurable_aSeq`, `stronglyMeasurable_aSeq_from_one`,
   `stronglyMeasurable_hatLSeq`, `stronglyMeasurable_compositeObj_comp`,
   `stronglyMeasurable_proximalMap_comp`, `stronglyMeasurable_anchoredProxStep_comp`,
   `stronglyMeasurable_reducedGradient_comp`, `aestronglyMeasurable_reducedGradient_comp`,
   `iterate_x_mem`, `iterate_x_meas_s1`, `iterate_y_meas_ambient`, and `iterate_y_meas`.
4. **Lemma 6 (`\label{prop:exp}`)**:
   `exp_martingale_inner_zero` and `exp_smoothness_var_normalize`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Real Topology
open Set (Iic indicator indicator_of_mem indicator_of_notMem indicator_nonneg univ subset_univ)
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Conditional orthogonality, monotone truncation, and Cauchy–Schwarz -/

section CondExpCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Any event in a probability space has `μ.real s ≤ 1`. -/
theorem probReal_le_one [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa [measure_univ] using measure_mono (μ := μ) (subset_univ s))

/-- Dimension-free Hilbert-space martingale zero-expectation lemma on an `m`-measurable event `A`:
if `Y` is integrable with `μ[Y | m] =ᵐ[μ] 0`, `X` is `m`-strongly measurable, `A` is `m`-measurable,
and `⟪Y, X⟫` is integrable on `A`, then `∫ ω in A, ⟪Y ω, X ω⟫ ∂μ = 0`. -/
theorem integral_indicator_inner_eq_zero_of_condExp_eq_zero [CompleteSpace E] [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A) {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[m] X) (hY_int : Integrable Y μ) (hY_ce : μ[Y | m] =ᵐ[μ] 0)
    (hinner_int : IntegrableOn (fun ω ↦ ⟪Y ω, X ω⟫) A μ) :
    ∫ ω in A, ⟪Y ω, X ω⟫ ∂μ = 0 := by
  have hbdd : ∀ (B : Set Ω) (M : ℝ), MeasurableSet[m] B → 0 ≤ M →
      (∀ ω ∈ B, ‖X ω‖ ≤ M) → ∫ ω in B, ⟪Y ω, X ω⟫ ∂μ = 0 := fun B M hB hM hXM ↦ by
    let s := hX_meas.approxBounded M
    have hzero_n : ∀ n : ℕ, ∫ ω in B, ⟪Y ω, s n ω⟫ ∂μ = 0 := fun n ↦ by
      rw [show (fun ω ↦ ⟪Y ω, s n ω⟫) =
          fun ω ↦ ∑ v ∈ (s n).range, ((s n) ⁻¹' {v}).indicator (fun ω' ↦ ⟪Y ω', v⟫) ω from
        funext fun ω ↦ by
          rw [sum_eq_single (s n ω) (fun v _ hne ↦ indicator_of_notMem (by simp [hne.symm]) _)
            (fun h' ↦ absurd ((s n).mem_range_self ω) h')]; simp,
        integral_finsetSum _ fun v _ ↦ ((show Integrable (fun ω ↦ ⟪Y ω, v⟫) μ by
          simpa only [innerSL_apply_apply, real_inner_comm] using
            (innerSL ℝ v).integrable_comp hY_int).indicator
          (hm _ ((s n).measurableSet_fiber v))).mono_measure Measure.restrict_le_self]
      refine sum_eq_zero fun v _ ↦ ?_; have hS := (s n).measurableSet_fiber v
      rw [setIntegral_indicator (μ := μ) (hm _ hS), show ∫ ω in B ∩ (s n) ⁻¹' {v}, ⟪Y ω, v⟫ ∂μ =
        ⟪∫ ω in B ∩ (s n) ⁻¹' {v}, Y ω ∂μ, v⟫ by
          let _ : MeasurableSpace Ω := mΩ
          simpa only [innerSL_apply_apply, real_inner_comm] using
            (innerSL ℝ v).integral_comp_comm (hY_int.mono_measure Measure.restrict_le_self),
        ← setIntegral_condExp hm hY_int (hB.inter hS), integral_congr_ae (ae_restrict_of_ae hY_ce)]
      simp only [Pi.zero_apply, integral_zero, inner_zero_left]
    have htend := tendsto_integral_of_dominated_convergence (fun ω ↦ M * ‖Y ω‖)
      (fun n ↦ hY_int.aestronglyMeasurable.restrict.inner
        ((s n).stronglyMeasurable.mono hm).aestronglyMeasurable.restrict)
      ((hY_int.norm.const_mul M).mono_measure Measure.restrict_le_self)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hX_meas.norm_approxBounded_le hM n ω) (norm_nonneg _)))
      ((ae_restrict_mem (hm _ hB)).mono fun ω hω ↦
        tendsto_const_nhds.inner (hX_meas.tendsto_approxBounded_of_norm_le (hXM ω hω)))
    exact tendsto_nhds_unique (htend.congr hzero_n) tendsto_const_nhds
  let B : ℕ → Set Ω := fun M ↦ A ∩ {ω | ‖X ω‖ ≤ (M : ℝ)}
  have hB_m : ∀ M : ℕ, MeasurableSet[m] (B M) :=
    fun M ↦ hA.inter (measurableSet_le hX_meas.norm.measurable measurable_const)
  let fn : ℕ → Ω → ℝ := fun M ↦ (B M).indicator (fun ω ↦ ⟪Y ω, X ω⟫)
  have hB_zero : ∀ M : ℕ, ∫ ω, fn M ω ∂μ = 0 := fun M ↦ by
    dsimp only [fn]; rw [integral_indicator (hm _ (hB_m M))]
    exact hbdd (B M) (M : ℝ) (hB_m M) (Nat.cast_nonneg M) fun _ hω ↦ hω.2
  let _ : MeasurableSpace Ω := mΩ
  have hA_Ω := hm _ hA
  have hfn_meas : ∀ M : ℕ, AEStronglyMeasurable (fn M) μ := fun M ↦
    (hY_int.aestronglyMeasurable.inner (𝕜 := ℝ)
      (hX_meas.mono hm).aestronglyMeasurable).indicator (hm _ (hB_m M))
  have htend := tendsto_integral_of_dominated_convergence (F := fn)
    (f := A.indicator (fun ω ↦ ⟪Y ω, X ω⟫)) (bound := A.indicator (fun ω ↦ ‖⟪Y ω, X ω⟫‖))
    hfn_meas (IntegrableOn.integrable_indicator hinner_int.norm hA_Ω)
    (fun M ↦ Eventually.of_forall fun ω ↦ by
      dsimp only [fn]
      by_cases hω : ω ∈ B M
      · rw [indicator_of_mem hω, indicator_of_mem hω.1]
      · rw [indicator_of_notMem hω, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω)
    (Eventually.of_forall fun ω ↦ by
      dsimp only [fn]
      by_cases hω : ω ∈ A
      · obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖X ω‖
        exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ by
          have hBM : ω ∈ B M := ⟨hω, hM₀.trans (Nat.cast_le.mpr hM)⟩
          rw [indicator_of_mem hBM, indicator_of_mem hω]
      · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun M _ ↦ by
          have hnBM : ω ∉ B M := fun h ↦ hω h.1
          rw [indicator_of_notMem hnBM, indicator_of_notMem hω])
  rw [← integral_indicator hA_Ω]
  exact tendsto_nhds_unique (htend.congr hB_zero) tendsto_const_nhds

/-- Conditional orthogonality on `univ`: `μ[Y | 𝒢] =ᵐ[μ] 0` implies `∫ ⟪Y, u⟫ = 0` for
`𝒢`-strongly measurable `u`. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero [CompleteSpace E] [IsProbabilityMeasure μ]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {Y u : Ω → E}
    (hY_int : Integrable Y μ) (hY_ce : μ[Y | 𝒢] =ᵐ[μ] 0)
    (hu_meas : StronglyMeasurable[𝒢] u) (hYu_int : Integrable (fun ω ↦ ⟪Y ω, u ω⟫) μ) :
    ∫ ω, ⟪Y ω, u ω⟫ ∂μ = 0 := by
  rw [← setIntegral_univ]
  exact integral_indicator_inner_eq_zero_of_condExp_eq_zero h𝒢 .univ hu_meas hY_int hY_ce
    hYu_int.integrableOn

/-- Monotone-truncation product integrability and conditional-expectation upper bound:
for nonnegative `m`-strongly measurable weight `w` on an `m`-measurable set `A`, nonnegative
integrable `f`, and `μ[f | m] ≤ᵐ[μ] b` with `0 ≤ b` on `A` and `w * b` integrable on `A`,
`w * f` is integrable on `A` and `∫ in A, w * f ≤ ∫ in A, w * b`. -/
theorem integrableOn_mul_and_setIntegral_le_of_condExp_le [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A) {w f b : Ω → ℝ}
    (hw_meas : StronglyMeasurable[m] w) (hw_nn : ∀ ω ∈ A, 0 ≤ w ω)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    (hb_nn : ∀ ω ∈ A, 0 ≤ b ω) (hwb_int : IntegrableOn (fun ω ↦ w ω * b ω) A μ)
    (hce : μ[f | m] ≤ᵐ[μ] b) :
    IntegrableOn (fun ω ↦ w ω * f ω) A μ ∧ ∫ ω in A, w ω * f ω ∂μ ≤ ∫ ω in A, w ω * b ω ∂μ := by
  have hA_Ω := hm _ hA; let wM : ℕ → Ω → ℝ := fun M ω ↦ min (max (w ω) 0) (M : ℝ)
  have hwM_meas : ∀ M, StronglyMeasurable[m] (wM M) := fun M ↦
    continuous_min.comp_stronglyMeasurable ((continuous_max.comp_stronglyMeasurable
      (hw_meas.prodMk stronglyMeasurable_const)).prodMk stronglyMeasurable_const)
  have hwM_nn : ∀ M ω, 0 ≤ wM M ω := fun M ω ↦ le_min (le_max_right _ _) (Nat.cast_nonneg M)
  have hwM_le : ∀ M ω, ω ∈ A → wM M ω ≤ w ω :=
    fun M ω hω ↦ (min_le_left _ _).trans_eq (max_eq_left (hw_nn ω hω))
  have hstep : ∀ M : ℕ, ∫⁻ ω in A, ENNReal.ofReal (wM M ω * f ω) ∂μ ≤
      ENNReal.ofReal (∫ ω in A, w ω * b ω ∂μ) := fun M ↦ by
    let g := A.indicator (wM M); have hg_m : StronglyMeasurable[m] g := (hwM_meas M).indicator hA
    have hgf : Integrable (g * f) μ := hf_int.bdd_mul (hg_m.mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun ω' _ ↦ hwM_nn M ω') ω)]
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω]; exact min_le_right _ _
        · rw [indicator_of_notMem hω]; exact Nat.cast_nonneg M)
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_m hgf hf_int
    have hint_le : ∫ ω in A, wM M ω * f ω ∂μ ≤ ∫ ω in A, w ω * b ω ∂μ := by
      rw [show ∫ ω in A, wM M ω * f ω ∂μ = ∫ ω, (g * f) ω ∂μ by
          rw [← integral_indicator hA_Ω]; congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [g, hω],
        ← integral_condExp hm, integral_congr_ae hpull, ← integral_indicator hA_Ω]
      exact integral_mono_ae (integrable_condExp.congr hpull) (hwb_int.integrable_indicator hA_Ω)
        (hce.mono fun ω hω ↦ by
          simp only [Pi.mul_apply, g]
          by_cases hmem : ω ∈ A
          · simp only [indicator_of_mem hmem]
            exact (mul_le_mul_of_nonneg_left hω (hwM_nn M ω)).trans
              (mul_le_mul_of_nonneg_right (hwM_le M ω hmem) (hb_nn ω hmem))
          · simp [indicator_of_notMem hmem])
    have hwMf : IntegrableOn (fun ω ↦ wM M ω * f ω) A μ := (integrable_indicator_iff (μ := μ)
      hA_Ω).mp (hgf.congr (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [g, hω]))
    rw [← ofReal_integral_eq_lintegral_ofReal hwMf
      (Eventually.of_forall fun ω ↦ mul_nonneg (hwM_nn M ω) (hf_nn ω))]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hcongr : ∀ᵐ ω ∂μ.restrict A,
      ENNReal.ofReal (w ω * f ω) = ⨆ M : ℕ, ENNReal.ofReal (wM M ω * f ω) :=
    (ae_restrict_mem hA_Ω).mono fun ω hω ↦ le_antisymm
      (let ⟨M, hM⟩ := exists_nat_ge (w ω)
       le_iSup_of_le M (by simp [wM, max_eq_left (hw_nn ω hω), min_eq_left hM]))
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hwM_le M ω hω) (hf_nn ω)))
  have hlint : ∫⁻ ω in A, ENNReal.ofReal (w ω * f ω) ∂μ ≤
      ENNReal.ofReal (∫ ω in A, w ω * b ω ∂μ) := by
    rw [lintegral_congr_ae hcongr,
      lintegral_iSup' (f := fun M ω ↦ ENNReal.ofReal (wM M ω * f ω))
        (fun M ↦ (((hwM_meas M).mono hm).aestronglyMeasurable.restrict.mul
          hf_int.aestronglyMeasurable.restrict).aemeasurable.ennreal_ofReal)
        (Eventually.of_forall fun ω _ _ hM ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hM)) (hf_nn ω)))]
    exact iSup_le hstep
  have hwf : IntegrableOn (fun ω ↦ w ω * f ω) A μ :=
    ⟨(hw_meas.mono hm).aestronglyMeasurable.restrict.mul hf_int.aestronglyMeasurable.restrict, by
      rw [HasFiniteIntegral, lintegral_congr_ae ((ae_restrict_mem hA_Ω).mono fun ω hω ↦
        Real.eNorm_eq_ofReal (mul_nonneg (hw_nn ω hω) (hf_nn ω)))]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  refine ⟨hwf, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hA_Ω fun ω hω ↦
      mul_nonneg (hw_nn ω hω) (hb_nn ω hω)), ofReal_integral_eq_lintegral_ofReal hwf
    ((ae_restrict_mem hA_Ω).mono fun ω hω ↦ mul_nonneg (hw_nn ω hω) (hf_nn ω))]
  exact hlint

/-- Full-space monotone-truncation product integrability and conditional-expectation bound:
without assuming `w * f` is integrable beforehand, `Integrable (w * b)` and `μ[f | m] ≤ᵐ[μ] b`
imply `Integrable (w * f)` and `∫ w * f ≤ ∫ w * b`. -/
theorem integrable_mul_and_integral_le_of_condExp_le [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {w f b : Ω → ℝ}
    (hw_meas : StronglyMeasurable[m] w) (hw_nn : ∀ ω, 0 ≤ w ω)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    (hb_nn : ∀ ω, 0 ≤ b ω) (hwb_int : Integrable (fun ω ↦ w ω * b ω) μ)
    (hce : μ[f | m] ≤ᵐ[μ] b) :
    Integrable (fun ω ↦ w ω * f ω) μ ∧ ∫ ω, w ω * f ω ∂μ ≤ ∫ ω, w ω * b ω ∂μ := by
  obtain ⟨h1, h2⟩ := integrableOn_mul_and_setIntegral_le_of_condExp_le hm .univ hw_meas
    (fun ω _ ↦ hw_nn ω) hf_nn hf_int (fun ω _ ↦ hb_nn ω) hwb_int.integrableOn hce
  rw [integrableOn_univ] at h1
  rw [setIntegral_univ, setIntegral_univ] at h2
  exact ⟨h1, h2⟩

/-- Constant-cap specialization on `A`: if `w * b ≤ C` on `A` and `μ[f | m] ≤ᵐ[μ] b`, then `w * f`
is integrable on `A` and `∫ in A, w * f ≤ C`. -/
theorem setIntegral_const_bound_of_condExp [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {w f b : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw_m : StronglyMeasurable[m] w) (hw_nn : ∀ ω ∈ A, 0 ≤ w ω) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) (hb_m : StronglyMeasurable[m] b) (hb_nn : ∀ ω ∈ A, 0 ≤ b ω)
    (hwb_le : ∀ ω ∈ A, w ω * b ω ≤ C) (hce : μ[f | m] ≤ᵐ[μ] b) :
    IntegrableOn (fun ω ↦ w ω * f ω) A μ ∧ ∫ ω in A, w ω * f ω ∂μ ≤ C := by
  have hA_Ω := hm _ hA
  have hwb : IntegrableOn (fun ω ↦ w ω * b ω) A μ :=
    (integrableOn_const (C := C) (hs := measure_ne_top μ A)).mono'
      ((hw_m.mul hb_m).mono hm).aestronglyMeasurable.restrict
      ((ae_restrict_mem hA_Ω).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ω hω) (hb_nn ω hω))]; exact hwb_le ω hω)
  obtain ⟨hwf, hle⟩ := integrableOn_mul_and_setIntegral_le_of_condExp_le hm hA
    hw_m hw_nn hf_nn hf_int hb_nn hwb hce
  refine ⟨hwf, hle.trans ((setIntegral_mono_on hwb
    (integrableOn_const (C := C) (hs := measure_ne_top μ A)) hA_Ω hwb_le).trans ?_)⟩
  rw [setIntegral_const, smul_eq_mul]; exact mul_le_of_le_one_left hC (probReal_le_one A)

/-- Tower-property inequality with a nonnegative `𝒢`-measurable factor `w`. -/
theorem integral_mul_le_of_condExp_le [IsProbabilityMeasure μ]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {w X Y : Ω → ℝ}
    (hw_meas : StronglyMeasurable[𝒢] w) (hw_nn : ∀ ω, 0 ≤ w ω) (hX_int : Integrable X μ)
    (hwX_int : Integrable (fun ω ↦ w ω * X ω) μ) (hwY_int : Integrable (fun ω ↦ w ω * Y ω) μ)
    (hce : μ[X | 𝒢] ≤ᵐ[μ] Y) : ∫ ω, w ω * X ω ∂μ ≤ ∫ ω, w ω * Y ω ∂μ := by
  refine (integral_condExp h𝒢).symm.trans_le (integral_mono_ae integrable_condExp hwY_int ?_)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hw_meas hwX_int hX_int, hce] with ω h1 h2
  change μ[w * X | 𝒢] ω ≤ w ω * Y ω
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (hw_nn ω)

/-- Cauchy–Schwarz inequality `(∫ A * B)² ≤ (∫ A²) * (∫ B²)` via `t ↦ ∫ (t * A - B)² ≥ 0`. -/
theorem sq_integral_mul_le_mul_integral_sq {A B : Ω → ℝ}
    (hA2 : Integrable (fun ω ↦ A ω ^ 2) μ) (hB2 : Integrable (fun ω ↦ B ω ^ 2) μ)
    (hAB : Integrable (fun ω ↦ A ω * B ω) μ) :
    (∫ ω, A ω * B ω ∂μ) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ) := by
  set p := ∫ ω, A ω ^ 2 ∂μ; set q := ∫ ω, A ω * B ω ∂μ; set r := ∫ ω, B ω ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * p - 2 * t * q + r := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * A ω - B ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := hA2.const_mul (t ^ 2); have h2 := hAB.const_mul (2 * t)
    have h12 : Integrable (fun ω ↦ t ^ 2 * A ω ^ 2 - 2 * t * (A ω * B ω)) μ := h1.sub h2
    rw [show (fun ω ↦ (t * A ω - B ω) ^ 2) = fun ω ↦ (t ^ 2 * A ω ^ 2 - 2 * t * (A ω * B ω)) +
      B ω ^ 2 from funext fun _ ↦ by ring, integral_add h12 hB2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn; exact hnn
  have hp_nn : 0 ≤ p := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hq0 : q = 0 := by
      by_contra hq; have hval := hquad ((r + 1) / (2 * q))
      rw [← hp0, mul_zero, zero_sub,
        show 2 * ((r + 1) / (2 * q)) * q = r + 1 by field_simp [hq]] at hval; linarith
    rw [hq0, ← hp0]; norm_num
  · have hval := hquad (q / p)
    rw [show (q / p) ^ 2 * p - 2 * (q / p) * q + r = r - q ^ 2 / p by
      field_simp [hp_pos.ne']; ring] at hval
    linarith [(div_le_iff₀ hp_pos).mp (show q ^ 2 / p ≤ r by linarith)]

end CondExpCore

/-! ### 2. Mini-batch oracle-stream bridge (Assumptions 1 and 3) -/

section OracleStreamBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **Mini-batch conditional unbiasedness** (`\label{a:unbiasness}`): if each sample
`G (x ω) (ξ i ω)` is conditionally unbiased given `𝒢` and `m` is `𝒢`-measurable with `1 ≤ m ω`,
then `batchAvg G (x ω) (m ω) (ξ · ω)` is conditionally unbiased given `𝒢`. -/
theorem condExp_batchAvg_eq_of_unbiased {Ξ : Type*} {𝒢 : MeasurableSpace Ω}
    {G : E → Ξ → E} {gradF : E → E} {x : Ω → E} {m : Ω → ℕ} {ξ : ℕ → Ω → Ξ}
    (hm_meas : Measurable[𝒢] m) (hm_pos : ∀ ω, 1 ≤ m ω)
    (hf_int : Integrable (fun ω ↦ batchAvg G (x ω) (m ω) (fun i ↦ ξ i ω)) μ)
    (hG_int : ∀ i, Integrable (fun ω ↦ G (x ω) (ξ i ω)) μ)
    (hG_ce : ∀ i, μ[fun ω ↦ G (x ω) (ξ i ω) | 𝒢] =ᵐ[μ] fun ω ↦ gradF (x ω)) :
    μ[fun ω ↦ batchAvg G (x ω) (m ω) (fun i ↦ ξ i ω) | 𝒢] =ᵐ[μ] fun ω ↦ gradF (x ω) := by
  let f : Ω → E := fun ω ↦ batchAvg G (x ω) (m ω) (fun i ↦ ξ i ω)
  have hpiece : ∀ k : ℕ, ∀ᵐ ω ∂μ, m ω = k → μ[f | 𝒢] ω = gradF (x ω) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact Eventually.of_forall fun ω h0 ↦ absurd (h0 ▸ hm_pos ω) (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let fk : Ω → E := fun ω ↦ batchAvg G (x ω) k (fun i ↦ ξ i ω)
    have hfk_eq : fk = (k : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Icc 1 k, G (x ω) (ξ i ω) :=
      funext fun ω ↦ by simp [fk, batchAvg_def]
    have hfk_int : Integrable fk μ :=
      hfk_eq ▸ (integrable_finsetSum (Icc 1 k) fun i _ ↦ hG_int i).smul (k : ℝ)⁻¹
    have hsum_ce : μ[fun ω ↦ ∑ i ∈ Icc 1 k, G (x ω) (ξ i ω) | 𝒢] =ᵐ[μ]
        fun ω ↦ ∑ i ∈ Icc 1 k, μ[fun ω' ↦ G (x ω') (ξ i ω') | 𝒢] ω := by
      rw [show (fun ω ↦ ∑ i ∈ Icc 1 k, G (x ω) (ξ i ω)) =
          ∑ i ∈ Icc 1 k, fun ω ↦ G (x ω) (ξ i ω) by ext; simp]
      filter_upwards [condExp_finsetSum (m := 𝒢) (μ := μ) (s := Icc 1 k)
        (f := fun i ω ↦ G (x ω) (ξ i ω)) (fun i _ ↦ hG_int i)] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Icc 1 k, μ[fun ω' ↦ G (x ω') (ξ i ω') | 𝒢] ω = gradF (x ω) :=
      (ae_ball_iff (countable_toSet (Icc 1 k))).mpr fun i _ ↦ hG_ce i
    have hce_fk : μ[fk | 𝒢] =ᵐ[μ] fun ω ↦ gradF (x ω) := by
      rw [hfk_eq]
      filter_upwards [condExp_smul (μ := μ) (k : ℝ)⁻¹
        (fun ω ↦ ∑ i ∈ Icc 1 k, G (x ω) (ξ i ω)) 𝒢, hsum_ce, hall] with ω h1 h2 h3
      simp only [Pi.smul_apply] at h1
      rw [h1, h2, sum_congr rfl (h3), sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
    let sk : Set Ω := {ω | m ω = k}
    have hsk : MeasurableSet[𝒢] sk := hm_meas (measurableSet_singleton k)
    have hi1 := condExp_indicator (m := 𝒢) hf_int hsk
    rw [show sk.indicator f = sk.indicator fk from funext fun ω ↦ by
      by_cases hω : ω ∈ sk
      · have hmk : m ω = k := hω; simp [indicator_of_mem hω, f, fk, hmk]
      · simp [indicator_of_notMem hω]] at hi1
    filter_upwards [hi1, condExp_indicator (m := 𝒢) hfk_int hsk, hce_fk] with ω h1 h2 h3 hmk
    have heq : μ[f | 𝒢] ω = μ[fk | 𝒢] ω := by
      simpa [indicator_of_mem (show ω ∈ sk from hmk)] using h1.symm.trans h2
    exact heq.trans h3
  filter_upwards [ae_all_iff.mpr hpiece] with ω hω; exact hω (m ω) rfl

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- **Mini-batch conditional variance bound** (`\label{assump:Bounded local variance}`):
for a random `𝒢`-measurable batch size `m ≥ 1` and conditionally orthogonal zero-mean sample errors
with conditional variance `≤ σ²`, `μ[‖batchAvg G x m ξ - gradF x‖² | 𝒢] ≤ᵐ[μ] σ² / m`. -/
theorem condExp_batchAvg_sq_le {Ξ : Type*} {𝒢 : MeasurableSpace Ω}
    {G : E → Ξ → E} {gradF : E → E} {x : Ω → E}
    {m : Ω → ℕ} {ξ : ℕ → Ω → Ξ} {σ : Ω → ℝ} (hm_meas : Measurable[𝒢] m) (hm_pos : ∀ ω, 1 ≤ m ω)
    (hf_int : Integrable (fun ω ↦ ‖batchAvg G (x ω) (m ω) (fun i ↦ ξ i ω) - gradF (x ω)‖ ^ 2) μ)
    (hD_int : ∀ i, Integrable (fun ω ↦ ‖G (x ω) (ξ i ω) - gradF (x ω)‖ ^ 2) μ)
    (hD_cross_int : ∀ i j, i ≠ j →
      Integrable (fun ω ↦ ⟪G (x ω) (ξ i ω) - gradF (x ω), G (x ω) (ξ j ω) - gradF (x ω)⟫) μ)
    (hD_var : ∀ i, μ[fun ω ↦ ‖G (x ω) (ξ i ω) - gradF (x ω)‖ ^ 2 | 𝒢] ≤ᵐ[μ] fun ω ↦ σ ω ^ 2)
    (hD_orth : ∀ i j, i ≠ j →
      μ[fun ω ↦ ⟪G (x ω) (ξ i ω) - gradF (x ω), G (x ω) (ξ j ω) - gradF (x ω)⟫ | 𝒢] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖batchAvg G (x ω) (m ω) (fun i ↦ ξ i ω) - gradF (x ω)‖ ^ 2 | 𝒢] ≤ᵐ[μ]
      fun ω ↦ σ ω ^ 2 / (m ω : ℝ) := by
  let D : ℕ → Ω → E := fun i ω ↦ G (x ω) (ξ i ω) - gradF (x ω)
  let f : Ω → ℝ := fun ω ↦ ‖batchAvg G (x ω) (m ω) (fun i ↦ ξ i ω) - gradF (x ω)‖ ^ 2
  have hpiece : ∀ k : ℕ, ∀ᵐ ω ∂μ, m ω = k → μ[f | 𝒢] ω ≤ σ ω ^ 2 / (k : ℝ) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact Eventually.of_forall fun ω h0 ↦ absurd (h0 ▸ hm_pos ω) (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let S := Icc 1 k ×ˢ Icc 1 k
    let fk : Ω → ℝ := fun ω ↦ ‖batchAvg G (x ω) k (fun i ↦ ξ i ω) - gradF (x ω)‖ ^ 2
    have hfk_eq : ∀ ω, fk ω = ((k : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, ⟪D p.1 ω, D p.2 ω⟫ := fun ω ↦ by
      have hsub : batchAvg G (x ω) k (fun i ↦ ξ i ω) - gradF (x ω) =
          (k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, D i ω := by
        rw [batchAvg_def, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
          show ((Icc 1 k).card : ℝ) = (k : ℝ) by simp, smul_sub, smul_smul,
          inv_mul_cancel₀ hk_pos.ne', one_smul]
      dsimp only [fk, S]; rw [hsub, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos),
        mul_pow, inv_pow, ← real_inner_self_eq_norm_sq, sum_inner, sum_product]
      exact congrArg _ (sum_congr rfl fun i _ ↦ inner_sum _ _ _)
    have hinner_int : ∀ i j, Integrable (fun ω ↦ ⟪D i ω, D j ω⟫) μ := fun i j ↦
      if h : i = j then h ▸ by simpa only [real_inner_self_eq_norm_sq] using hD_int i
      else hD_cross_int i j h
    have hfk_int : Integrable fk μ := (funext hfk_eq : fk = _) ▸
      (integrable_finsetSum _ fun p _ ↦ hinner_int p.1 p.2).const_mul _
    have hsum : μ[fun ω ↦ ∑ p ∈ S, ⟪D p.1 ω, D p.2 ω⟫ | 𝒢] =ᵐ[μ]
        fun ω ↦ ∑ p ∈ S, μ[fun ω' ↦ ⟪D p.1 ω', D p.2 ω'⟫ | 𝒢] ω := by
      rw [show (fun ω ↦ ∑ p ∈ S, ⟪D p.1 ω, D p.2 ω⟫) = ∑ p ∈ S, fun ω ↦ ⟪D p.1 ω, D p.2 ω⟫ by
        ext; simp]
      filter_upwards [condExp_finsetSum (m := 𝒢) (μ := μ) (s := S)
        (f := fun p ω ↦ ⟪D p.1 ω, D p.2 ω⟫) (fun p _ ↦ hinner_int p.1 p.2)] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂μ, ∀ p ∈ S,
        μ[fun ω' ↦ ⟪D p.1 ω', D p.2 ω'⟫ | 𝒢] ω ≤ if p.1 = p.2 then σ ω ^ 2 else 0 :=
      (ae_ball_iff (countable_toSet S)).mpr fun p _ ↦ by
        by_cases h : p.1 = p.2
        · filter_upwards [hD_var p.1] with ω hω
          simpa only [h, ↓reduceIte, real_inner_self_eq_norm_sq, D] using hω
        · filter_upwards [hD_orth p.1 p.2 h] with ω hω; simp only [h, ↓reduceIte]; exact hω.le
    have hce_fk : μ[fk | 𝒢] ≤ᵐ[μ] fun ω ↦ σ ω ^ 2 / (k : ℝ) := by
      rw [show fk = ((k : ℝ) ^ 2)⁻¹ • fun ω ↦ ∑ p ∈ S, ⟪D p.1 ω, D p.2 ω⟫ from
        funext fun ω ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hfk_eq ω]
      filter_upwards [condExp_smul (μ := μ) (((k : ℝ) ^ 2)⁻¹)
        (fun ω ↦ ∑ p ∈ S, ⟪D p.1 ω, D p.2 ω⟫) 𝒢, hsum, hall] with ω h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
      have hdouble : ∑ p ∈ S, μ[fun ω' ↦ ⟪D p.1 ω', D p.2 ω'⟫ | 𝒢] ω ≤ (k : ℝ) * σ ω ^ 2 :=
        (sum_le_sum h3).trans_eq (by
          dsimp only [S]; rw [sum_product]; simp only [sum_ite_eq]
          rw [sum_congr rfl (g := fun _ ↦ σ ω ^ 2) fun i (hi : i ∈ Icc 1 k) ↦ by simp [hi],
            sum_const, nsmul_eq_mul, Nat.card_Icc, show k + 1 - 1 = k by omega])
      exact (mul_le_mul_of_nonneg_left hdouble (by positivity)).trans_eq
        (by field_simp [hk_pos.ne'])
    let sk : Set Ω := {ω | m ω = k}
    have hsk : MeasurableSet[𝒢] sk := hm_meas (measurableSet_singleton k)
    have hi1 := condExp_indicator (m := 𝒢) hf_int hsk
    rw [show sk.indicator f = sk.indicator fk from funext fun ω ↦ by
      by_cases hω : ω ∈ sk
      · have hmk : m ω = k := hω; simp [indicator_of_mem hω, f, fk, hmk]
      · simp [indicator_of_notMem hω]] at hi1
    filter_upwards [hi1, condExp_indicator (m := 𝒢) hfk_int hsk, hce_fk] with ω h1 h2 h3 hmk
    have heq : μ[f | 𝒢] ω = μ[fk | 𝒢] ω := by
      simpa [indicator_of_mem (show ω ∈ sk from hmk)] using h1.symm.trans h2
    exact heq ▸ h3
  filter_upwards [ae_all_iff.mpr hpiece] with ω hω; exact hω (m ω) rfl

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
/-- **Sample-smoothness mini-batch conditional variance bound** (`\label{eqn:definition-v_k}`):
if each `sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat i ω) - popLocalSmooth f gradF ...` has
conditional variance `≤ v ω` and pairwise zero conditional covariance given `𝒢`, then
`avgSampleLocalSmooth` has conditional variance `≤ v ω / n ω`. -/
theorem condExp_avgSampleLocalSmooth_sq_le {Ξ : Type*} {𝒢 : MeasurableSpace Ω}
    {F : E → Ξ → ℝ} {G : E → Ξ → E} {f : E → ℝ} {gradF : E → E} {xPrev xCurr : Ω → E}
    {n : Ω → ℕ} {ξHat : ℕ → Ω → Ξ} {v : Ω → ℝ}
    (hn_meas : Measurable[𝒢] n) (hn_pos : ∀ ω, 1 ≤ n ω) (hv_nn : ∀ ω, 0 ≤ v ω)
    (hf_int : Integrable (fun ω ↦ (avgSampleLocalSmooth F G (xPrev ω) (xCurr ω) (n ω)
      (fun i ↦ ξHat i ω) - popLocalSmooth f gradF (xPrev ω) (xCurr ω)) ^ 2) μ)
    (hD_int : ∀ i, Integrable (fun ω ↦ (sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat i ω) -
      popLocalSmooth f gradF (xPrev ω) (xCurr ω)) ^ 2) μ)
    (hD_cross_int : ∀ i j, i ≠ j → Integrable (fun ω ↦
      (sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat i ω) -
        popLocalSmooth f gradF (xPrev ω) (xCurr ω)) *
      (sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat j ω) -
        popLocalSmooth f gradF (xPrev ω) (xCurr ω))) μ)
    (hD_var : ∀ i, μ[fun ω ↦ (sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat i ω) -
      popLocalSmooth f gradF (xPrev ω) (xCurr ω)) ^ 2 | 𝒢] ≤ᵐ[μ] v)
    (hD_orth : ∀ i j, i ≠ j → μ[fun ω ↦
      (sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat i ω) -
        popLocalSmooth f gradF (xPrev ω) (xCurr ω)) *
      (sampleLocalSmooth F G (xPrev ω) (xCurr ω) (ξHat j ω) -
        popLocalSmooth f gradF (xPrev ω) (xCurr ω)) | 𝒢] =ᵐ[μ] 0) :
    μ[fun ω ↦ (avgSampleLocalSmooth F G (xPrev ω) (xCurr ω) (n ω) (fun i ↦ ξHat i ω) -
      popLocalSmooth f gradF (xPrev ω) (xCurr ω)) ^ 2 | 𝒢] ≤ᵐ[μ] fun ω ↦ v ω / (n ω : ℝ) := by
  let G1 : ℝ → (E × E × Ξ) → ℝ := fun _ q ↦ sampleLocalSmooth F G q.1 q.2.1 q.2.2 +
    (0 - popLocalSmooth f gradF q.1 q.2.1)
  have heq_avg : ∀ ω, avgSampleLocalSmooth F G (xPrev ω) (xCurr ω) (n ω) (fun i ↦ ξHat i ω) -
      popLocalSmooth f gradF (xPrev ω) (xCurr ω) =
      batchAvg G1 0 (n ω) (fun i ↦ (xPrev ω, xCurr ω, ξHat i ω)) - 0 := fun ω ↦ by
    have hk_pos : (0 : ℝ) < (n ω : ℝ) := Nat.cast_pos.mpr (hn_pos ω)
    rw [avgSampleLocalSmooth_def, batchAvg_def, sub_zero, smul_eq_mul]
    dsimp only [G1]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
      show n ω + 1 - 1 = n ω by omega, mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    ring
  have hres := condExp_batchAvg_sq_le (E := ℝ) (G := G1) (gradF := fun _ ↦ 0)
    (x := fun _ ↦ 0) (m := n) (ξ := fun i ω ↦ (xPrev ω, xCurr ω, ξHat i ω))
    (σ := fun ω ↦ Real.sqrt (v ω)) hn_meas hn_pos
    (by simpa only [Real.norm_eq_abs, sq_abs, ← heq_avg] using hf_int)
    (fun i ↦ by simpa only [Real.norm_eq_abs, sq_abs, G1, zero_sub, sub_zero, ← sub_eq_add_neg]
      using hD_int i)
    (fun i j hij ↦ by
      simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm, G1,
        zero_sub, sub_zero, ← sub_eq_add_neg] using hD_cross_int j i hij.symm)
    (fun i ↦ (hD_var i).mono fun ω hω ↦ by
      simpa only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hv_nn ω), G1, zero_sub, sub_zero,
        ← sub_eq_add_neg] using hω)
    (fun i j hij ↦ (hD_orth j i hij.symm).mono fun ω hω ↦ by
      simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm, G1,
        zero_sub, sub_zero, ← sub_eq_add_neg] using hω)
  filter_upwards [hres] with ω hω
  simpa only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hv_nn ω), ← heq_avg] using hω

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- **Iterate-filtration tower bridge** (`\label{eqn:local-var-2}`): if `𝒢 ≤ ℋ ≤ mΩ` (such as
`𝒢_k ≤ fStep1 ℱ k`), `B` is `𝒢`-strongly measurable, and `μ[Z | ℋ] ≤ᵐ[μ] B`, then
`μ[Z | 𝒢] ≤ᵐ[μ] B`. -/
theorem condExp_le_of_subsigma {𝒢 ℋ : MeasurableSpace Ω} (h𝒢ℋ : 𝒢 ≤ ℋ) (hℋ : ℋ ≤ mΩ)
    {Z B : Ω → ℝ} (hB_int : Integrable B μ)
    (hB_meas : StronglyMeasurable[𝒢] B) (hce : μ[Z | ℋ] ≤ᵐ[μ] B) :
    μ[Z | 𝒢] ≤ᵐ[μ] B := by
  have h1 : μ[Z | 𝒢] =ᵐ[μ] μ[μ[Z | ℋ] | 𝒢] := (condExp_condExp_of_le h𝒢ℋ hℋ).symm
  have h2 : μ[μ[Z | ℋ] | 𝒢] ≤ᵐ[μ] μ[B | 𝒢] :=
    condExp_mono (m := 𝒢) integrable_condExp hB_int hce
  have h3 : μ[B | 𝒢] = B := condExp_of_stronglyMeasurable (h𝒢ℋ.trans hℋ) hB_meas hB_int
  filter_upwards [h1, h2] with ω hω1 hω2
  simpa only [h3] using hω1.trans_le hω2

end OracleStreamBridge

/-! ### 3. Filtration monotonicity and adapted measurability -/

section AdaptedMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `fStep1 ℱ` is monotone in its index. -/
theorem fStep1_mono (ℱ : Filtration ℕ mΩ) {i j : ℕ} (hij : i ≤ j) : fStep1 ℱ i ≤ fStep1 ℱ j :=
  ℱ.mono (by omega)

/-- `fFull ℱ` is monotone in its index. -/
theorem fFull_mono (ℱ : Filtration ℕ mΩ) {i j : ℕ} (hij : i ≤ j) : fFull ℱ i ≤ fFull ℱ j :=
  ℱ.mono (by omega)

/-- `fStep1 ℱ k ≤ fFull ℱ k` for every `k : ℕ`. -/
theorem fStep1_le_fFull (ℱ : Filtration ℕ mΩ) (k : ℕ) : fStep1 ℱ k ≤ fFull ℱ k := ℱ.mono (by omega)

/-- Measurability of `vMax` given `fStep1 ℱ i`-measurable `v i`. -/
theorem stronglyMeasurable_vMax (ℱ : Filtration ℕ mΩ) {v : ℕ → Ω → ℝ} {k : ℕ}
    (hv : ∀ i ≤ k, StronglyMeasurable[fStep1 ℱ i] (v i)) :
    StronglyMeasurable[fStep1 ℱ k] (fun ω ↦ vMax (fun i ↦ v i ω) k) := by
  induction k with
  | zero => exact hv 0 le_rfl
  | succ m ih =>
    exact (continuous_max (α := ℝ)).comp_stronglyMeasurable
      (((ih fun i hi ↦ hv i (hi.trans (Nat.le_succ m))).mono
        (fStep1_mono ℱ (Nat.le_succ m))).prodMk (hv (m + 1) le_rfl))

/-- Measurability of `aSeq` given `fStep1 ℱ i`-measurable `v i`. -/
theorem stronglyMeasurable_aSeq (ℱ : Filtration ℕ mΩ) {ctilde β : ℝ} {v : ℕ → Ω → ℝ} {k : ℕ}
    (hv : ∀ i ≤ k, StronglyMeasurable[fStep1 ℱ i] (v i)) :
    StronglyMeasurable[fStep1 ℱ k] (fun ω ↦ aSeq ctilde β (fun i ↦ v i ω) k) :=
  (stronglyMeasurable_vMax ℱ hv).const_mul (ctilde / β)

/-- Measurability of `aSeq` at `k ∈ Icc 1 (N + 1)` when `v 0` is deterministic `v₀` and `v j` is
`fStep1 ℱ j`-strongly measurable for `j ∈ Icc 1 (N + 1)`. -/
theorem stronglyMeasurable_aSeq_from_one {ℱ : Filtration ℕ mΩ} {ctilde β v₀ : ℝ}
    {v : ℕ → Ω → ℝ} {N : ℕ} (hv0 : ∀ ω, v 0 ω = v₀)
    (hv_m : ∀ j ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ j] (v j)) :
    ∀ k ∈ Icc 1 (N + 1),
      StronglyMeasurable[fStep1 ℱ k] (fun ω ↦ aSeq ctilde β (fun i ↦ v i ω) k) := fun _ hk ↦
  stronglyMeasurable_aSeq ℱ fun i hi ↦ match i with
    | 0 => (funext hv0 : v 0 = fun _ ↦ v₀) ▸ stronglyMeasurable_const
    | r + 1 => hv_m (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, hi.trans (mem_Icc.mp hk).2⟩)

/-- Measurability of `hatLSeq` given `fFull ℱ j`-measurable `barL j`. -/
theorem stronglyMeasurable_hatLSeq (ℱ : Filtration ℕ mΩ) {base : ℝ} {barL : ℕ → Ω → ℝ} {k : ℕ}
    (hbarL : ∀ j ∈ Icc 1 k, StronglyMeasurable[fFull ℱ j] (barL j)) :
    StronglyMeasurable[fFull ℱ k] (fun ω ↦ hatLSeq base (fun j ↦ barL j ω) k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ m ih =>
    exact (continuous_max (α := ℝ)).comp_stronglyMeasurable
      (((ih fun j hj ↦ hbarL j (Icc_subset_Icc_right (Nat.le_succ m) hj)).mono
        (fFull_mono ℱ (Nat.le_succ m))).prodMk
        (hbarL (m + 1) (mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)))

/-- Measurability of `guardedMin cap (f ω) (g ω)`. -/
theorem stronglyMeasurable_guardedMin {𝒢 : MeasurableSpace Ω} {cap : ℝ} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[𝒢] f) (hg : StronglyMeasurable[𝒢] g) :
    StronglyMeasurable[𝒢] (fun ω ↦ guardedMin cap (f ω) (g ω)) := by
  have hs : MeasurableSet[𝒢] {ω | f ω ≤ 0} := measurableSet_le hf.measurable measurable_const
  simpa only [guardedMin_def, Pi.div_apply] using StronglyMeasurable.ite hs hg
    ((continuous_min (α := ℝ)).comp_stronglyMeasurable
      ((stronglyMeasurable_const.div hf).prodMk hg))

/-- Measurability of `stepsizeFixedN` at index `k` with respect to `fFull ℱ (k - 1)`. -/
theorem stronglyMeasurable_stepsizeFixedN (ℱ : Filtration ℕ mΩ) {β η₁ : ℝ} {barL : ℕ → Ω → ℝ}
    {N : ℕ} (hbarL : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (barL j)) :
    ∀ k ≤ N + 1,
      StronglyMeasurable[fFull ℱ (k - 1)] (fun ω ↦ stepsizeFixedN β η₁ (fun j ↦ barL j ω) k)
  | 0, _ | 1, _ => stronglyMeasurable_const
  | 2, hk => by
    simpa only [stepsizeFixedN_two, show (2 : ℕ) - 1 = 1 from rfl] using
      stronglyMeasurable_guardedMin (cap := 1 / 16)
        (hbarL 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)) stronglyMeasurable_const
  | m + 3, hk => by
    have hprev := (stronglyMeasurable_stepsizeFixedN (β := β) (η₁ := η₁) ℱ hbarL (m + 2)
      (by omega)).mono (fFull_mono ℱ (by omega : m + 2 - 1 ≤ m + 2))
    simpa only [stepsizeFixedN_succ_succ_succ, show m + 3 - 1 = m + 2 from rfl] using
      stronglyMeasurable_guardedMin (cap := ((m + 2 : ℕ) : ℝ) / 16)
        (hbarL (m + 2) (mem_Icc.mpr ⟨by omega, by omega⟩)) (hprev.const_mul _)

/-- Measurability of `stepsizeAnytime` at index `k` with respect to `fFull ℱ (k - 1)`. -/
theorem stronglyMeasurable_stepsizeAnytime {ℱ : Filtration ℕ mΩ} {β η₁ : ℝ} {barL : ℕ → Ω → ℝ}
    {N : ℕ} (hbarL : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (barL j)) :
    ∀ k ∈ Icc 1 (N + 1),
      StronglyMeasurable[fFull ℱ (k - 1)] (fun ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; have hk2 := (mem_Icc.mp hk).2
    match k with
    | 0 => simp at hk
    | 1 => simpa only [stepsizeAnytime_one] using stronglyMeasurable_const
    | 2 =>
      simpa only [stepsizeAnytime_two, show (2 : ℕ) - 1 = 1 from rfl] using
        stronglyMeasurable_guardedMin (cap := 1 / 16) (hbarL 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
          stronglyMeasurable_const
    | p + 3 =>
      have hp : StronglyMeasurable[fFull ℱ (p + 2)]
          (fun ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) (p + 2)) :=
        (ih (p + 2) (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)).mono
          ((fFullFiltration ℱ).mono (by omega))
      simpa only [stepsizeAnytime_succ_succ_succ, show p + 3 - 1 = p + 2 from rfl] using
        stronglyMeasurable_guardedMin (cap := ((p + 2 : ℕ) : ℝ) / 16)
          (hbarL (p + 2) (mem_Icc.mpr ⟨by omega, by omega⟩)) (hp.const_mul _)

/-- Strong measurability of `ω ↦ compositeObj f h (x ω)` for an `X`-valued strongly measurable `x`
when `X` is closed, `f` has gradient `gradF` on `X`, and `h` is lower semicontinuous on `X`. -/
theorem stronglyMeasurable_compositeObj_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f h : E → ℝ} {gradF : E → E}
    (hX_cl : IsClosed X) (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
    (hh_lsc : LowerSemicontinuousOn h X) {x : Ω → E}
    (hx_sm : StronglyMeasurable[mΩ] x) (hx_mem : ∀ ω, x ω ∈ X) :
    StronglyMeasurable[mΩ] (fun ω ↦ compositeObj f h (x ω)) := by
  have hf_sm : StronglyMeasurable[mΩ] (fun ω ↦ f (x ω)) := ⟨fun n ↦ (hx_sm.approx n).map f,
    fun ω ↦ ((hgradF (x ω) (hx_mem ω)).hasFDerivAt.continuousAt).tendsto.comp
      (hx_sm.tendsto_approx ω)⟩
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have hh_m : Measurable[mΩ] (fun ω ↦ h (x ω)) := measurable_of_Iic fun r ↦ by
    have hcl : IsClosed {z ∈ X | h z ≤ r} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z hz
      by_cases hzX : z ∈ X
      · exact (eventually_nhdsWithin_iff.mp (hh_lsc z hzX r (by
          by_contra hle; push Not at hle; exact hz ⟨hzX, hle⟩))).mono
            fun _ hy hm ↦ not_lt_of_ge hm.2 (hy hm.1)
      · exact mem_of_superset (hX_cl.isOpen_compl.mem_nhds hzX) fun _ hy hm ↦ hy hm.1
    rw [show (fun ω ↦ h (x ω)) ⁻¹' Iic r = x ⁻¹' {z ∈ X | h z ≤ r} by ext ω; simp [hx_mem ω]]
    exact hx_sm.measurable hcl.measurableSet
  exact hf_sm.add hh_m.stronglyMeasurable

/-- Strong measurability of `ω ↦ TauCeti.proximalMap (hExt X h) (Real.toNNReal (τ ω)) (u ω)` for
strongly measurable `u : Ω → E` and positive strongly measurable `τ : Ω → ℝ`. -/
theorem stronglyMeasurable_proximalMap_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {𝒢 : MeasurableSpace Ω}
    {X : Set E} {h : E → ℝ} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {u : Ω → E} {τ : Ω → ℝ} (hτ_pos : ∀ ω, 0 < τ ω)
    (hu : StronglyMeasurable[𝒢] u) (hτ : StronglyMeasurable[𝒢] τ) :
    StronglyMeasurable[𝒢] (fun ω ↦ TauCeti.proximalMap (hExt X h) (Real.toNNReal (τ ω)) (u ω)) := by
  let p : E × ℝ → E := fun q ↦ TauCeti.proximalMap (hExt X h) (Real.toNNReal q.2) q.1
  have hp_cont : ∀ q : E × ℝ, 0 < q.2 → ContinuousAt p q := by
    rintro ⟨u₀, c₀⟩ hc₀; dsimp only at hc₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let p_0 := TauCeti.proximalMap (hExt X h) (Real.toNNReal c₀) u₀
    let B : ℝ := ‖p_0 - u₀‖ / c₀ + 1
    have hB_pos : 0 < B := by positivity
    let δ : ℝ := min (c₀ / 2) (min (ε / 2) (ε / 2 / B))
    refine ⟨δ, lt_min (half_pos hc₀) (lt_min (half_pos hε) (div_pos (half_pos hε) hB_pos)), ?_⟩
    rintro ⟨u', c⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist; dsimp only at hdist
    rcases hdist with ⟨hu_lt, hc_lt⟩
    have hc_abs : |c - c₀| < δ := by simpa [Real.dist_eq] using hc_lt
    have hc_pos : 0 < c := by
      have h1 := (abs_lt.mp hc_abs).1
      have h2 : δ ≤ c₀ / 2 := min_le_left _ _
      linarith
    have hτc : 0 < Real.toNNReal c := Real.toNNReal_pos.mpr hc_pos
    have hτ0 : 0 < Real.toNNReal c₀ := Real.toNNReal_pos.mpr hc₀
    have hlip := TauCeti.lipschitzWith_proximalMap (isProper_hExt hX_ne h)
      (convex_epigraph_hExt hX_conv hh_conv) (lowerSemicontinuous_hExt hX_closed hh_lsc) hτc
    set p_c := TauCeti.proximalMap (hExt X h) (Real.toNNReal c) u₀
    have hd1 : dist (TauCeti.proximalMap (hExt X h) (Real.toNNReal c) u') p_c < ε / 2 := by
      have h1 := hlip.dist_le_mul u' u₀; simp only [NNReal.coe_one, one_mul] at h1
      exact h1.trans_lt (hu_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hp_c_mem : p_c ∈ X := hExt_ne_top_iff.mp (TauCeti.apply_proximalMap_ne_top
      (isProper_hExt hX_ne h) (convex_epigraph_hExt hX_conv hh_conv)
      (lowerSemicontinuous_hExt hX_closed hh_lsc) hτc u₀)
    have hp_0_mem : p_0 ∈ X := hExt_ne_top_iff.mp (TauCeti.apply_proximalMap_ne_top
      (isProper_hExt hX_ne h) (convex_epigraph_hExt hX_conv hh_conv)
      (lowerSemicontinuous_hExt hX_closed hh_lsc) hτ0 u₀)
    have hs_c := subgradient_hExt_le (TauCeti.smul_sub_proximalMap_mem_subdifferential
      (isProper_hExt hX_ne h) (convex_epigraph_hExt hX_conv hh_conv)
      (lowerSemicontinuous_hExt hX_closed hh_lsc) hτc u₀) hp_c_mem hp_0_mem
    have hs_0 := subgradient_hExt_le (TauCeti.smul_sub_proximalMap_mem_subdifferential
      (isProper_hExt hX_ne h) (convex_epigraph_hExt hX_conv hh_conv)
      (lowerSemicontinuous_hExt hX_closed hh_lsc) hτ0 u₀) hp_0_mem hp_c_mem
    rw [Real.coe_toNNReal c hc_pos.le] at hs_c
    rw [Real.coe_toNNReal c₀ hc₀.le] at hs_0
    have hsum : 0 ≤ ⟪c⁻¹ • (u₀ - p_c) - c₀⁻¹ • (u₀ - p_0), p_c - p_0⟫ := by
      have h1 : ⟪c⁻¹ • (u₀ - p_c), p_0 - p_c⟫ = -⟪c⁻¹ • (u₀ - p_c), p_c - p_0⟫ := by
        rw [← inner_neg_right, neg_sub]
      rw [inner_sub_left]; linarith
    have hid : c⁻¹ • (u₀ - p_c) - c₀⁻¹ • (u₀ - p_0) =
        (-c⁻¹) • (p_c - p_0) + (c⁻¹ - c₀⁻¹) • (u₀ - p_0) := by
      rw [show u₀ - p_c = (u₀ - p_0) - (p_c - p_0) by abel, smul_sub, sub_smul, neg_smul]; abel
    rw [hid, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hsum
    have hmul_le : |(c⁻¹ - c₀⁻¹) * ⟪u₀ - p_0, p_c - p_0⟫| ≤
        |c - c₀| / (c * c₀) * ‖p_0 - u₀‖ * ‖p_c - p_0‖ := by
      rw [abs_mul, show c⁻¹ - c₀⁻¹ = (c₀ - c) / (c * c₀) by field_simp [hc_pos.ne', hc₀.ne'],
        abs_div, abs_sub_comm, abs_of_pos (mul_pos hc_pos hc₀)]
      refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq ?_
      rw [norm_sub_rev u₀ p_0, mul_assoc]
    have hineq : c⁻¹ * ‖p_c - p_0‖ ^ 2 ≤ |c - c₀| / (c * c₀) * ‖p_0 - u₀‖ * ‖p_c - p_0‖ := by
      linarith [le_abs_self ((c⁻¹ - c₀⁻¹) * ⟪u₀ - p_0, p_c - p_0⟫)]
    have hd2 : dist p_c p_0 < ε / 2 := by
      rw [dist_eq_norm]
      by_cases h0 : ‖p_c - p_0‖ = 0
      · rw [h0]; positivity
      have hp_pos : 0 < ‖p_c - p_0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hdiv : c⁻¹ * ‖p_c - p_0‖ ≤ |c - c₀| / (c * c₀) * ‖p_0 - u₀‖ := by
        nlinarith [sq ‖p_c - p_0‖]
      have hnorm_le : ‖p_c - p_0‖ ≤ |c - c₀| * (‖p_0 - u₀‖ / c₀) := by
        have hm := mul_le_mul_of_nonneg_left hdiv hc_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul,
          show c * (|c - c₀| / (c * c₀) * ‖p_0 - u₀‖) = |c - c₀| * (‖p_0 - u₀‖ / c₀) by
            field_simp [hc_pos.ne', hc₀.ne']] at hm
      have hδ_lt : |c - c₀| < ε / 2 / B :=
        hc_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hB_lt : ‖p_0 - u₀‖ / c₀ < B := by dsimp only [B]; linarith
      exact hnorm_le.trans_lt ((mul_lt_mul_of_nonneg_of_pos' hδ_lt.le hB_lt
        (div_nonneg (norm_nonneg _) hc₀.le) (div_pos (half_pos hε) hB_pos)).trans_eq
        (div_mul_cancel₀ _ hB_pos.ne'))
    exact (dist_triangle _ p_c _).trans_lt (by linarith)
  let q : Ω → E × ℝ := fun ω ↦ (u ω, τ ω)
  have hq : StronglyMeasurable[𝒢] q := hu.prodMk hτ
  let s : ℕ → SimpleFunc Ω (E × ℝ) := fun n ↦
    (hq.approx n).map (fun r ↦ (r.1, max r.2 ((n + 1 : ℕ) : ℝ)⁻¹))
  refine ⟨fun n ↦ (s n).map p, fun ω ↦ ?_⟩
  have hconv : Tendsto (fun n ↦ s n ω) atTop (𝓝 (q ω)) := by
    have h1 := hq.tendsto_approx ω
    rw [Prod.tendsto_iff] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / τ ω)
    have hτ2 : ∀ᶠ n in atTop, τ ω / 2 < (hq.approx n ω).2 :=
      h1.2.eventually (Ioi_mem_nhds (half_lt_self (hτ_pos ω)))
    refine h1.2.congr' ?_
    filter_upwards [eventually_ge_atTop N₀, hτ2] with n hn hgt
    have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ < τ ω / 2 := by
      rw [inv_lt_comm₀ (by positivity) (half_pos (hτ_pos ω)), inv_div]
      exact hN₀.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    exact (max_eq_left (hinv.trans hgt).le).symm
  exact (hp_cont (q ω) (hτ_pos ω)).tendsto.comp hconv

/-- Strong measurability of `anchoredProxStep X h (yPrev ω) y₀ (g ω) (η ω) γ`. -/
theorem stronglyMeasurable_anchoredProxStep_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {𝒢 : MeasurableSpace Ω}
    {X : Set E} {h : E → ℝ} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {yPrev g : Ω → E} {y₀ : E} {η : Ω → ℝ} {γ : ℝ} (hη_pos : ∀ ω, 0 < η ω) (hγ : 0 ≤ γ)
    (hy : StronglyMeasurable[𝒢] yPrev) (hg : StronglyMeasurable[𝒢] g)
    (hη : StronglyMeasurable[𝒢] η) :
    StronglyMeasurable[𝒢] (fun ω ↦ anchoredProxStep X h (yPrev ω) y₀ (g ω) (η ω) γ) := by
  have hu : StronglyMeasurable[𝒢] (fun ω ↦ (1 + γ)⁻¹ • (yPrev ω + γ • y₀ - η ω • g ω)) :=
    (((hy.add stronglyMeasurable_const).sub (hη.smul hg)).const_smul (1 + γ)⁻¹)
  have hτ : StronglyMeasurable[𝒢] (fun ω ↦ η ω / (1 + γ)) :=
    hη.div stronglyMeasurable_const
  exact stronglyMeasurable_proximalMap_comp hX_ne hX_closed hX_conv hh_conv hh_lsc
    (fun ω ↦ div_pos (hη_pos ω) (by linarith)) hu hτ

/-- Strong measurability of `reducedGradient X h (y ω) (g ω) (η ω)`. -/
theorem stronglyMeasurable_reducedGradient_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {𝒢 : MeasurableSpace Ω}
    {X : Set E} {h : E → ℝ} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {y g : Ω → E} {η : Ω → ℝ} (hη_pos : ∀ ω, 0 < η ω)
    (hy : StronglyMeasurable[𝒢] y) (hg : StronglyMeasurable[𝒢] g) (hη : StronglyMeasurable[𝒢] η) :
    StronglyMeasurable[𝒢] (fun ω ↦ reducedGradient X h (y ω) (g ω) (η ω)) := by
  have hu : StronglyMeasurable[𝒢] (fun ω ↦ y ω - η ω • g ω) := hy.sub (hη.smul hg)
  have hprox : StronglyMeasurable[𝒢] (fun ω ↦ proxMapping X h (y ω) (g ω) (η ω)) := by
    simpa only [proxMapping_def, TauCeti.proxGradStep_def,
      show ∀ ω, (Real.toNNReal (η ω) : ℝ) = η ω from fun ω ↦ Real.coe_toNNReal _ (hη_pos ω).le]
      using stronglyMeasurable_proximalMap_comp hX_ne hX_closed hX_conv hh_conv hh_lsc hη_pos hu hη
  have hinv : StronglyMeasurable[𝒢] (fun ω ↦ (η ω)⁻¹) := by
    rw [show (fun ω ↦ (η ω)⁻¹) = (fun _ : Ω ↦ (1 : ℝ)) / η from funext fun ω ↦ (one_div _).symm]
    exact stronglyMeasurable_const.div hη
  have heq : (fun ω ↦ reducedGradient X h (y ω) (g ω) (η ω)) =
      fun ω ↦ (η ω)⁻¹ • (y ω - proxMapping X h (y ω) (g ω) (η ω)) :=
    funext fun ω ↦ reducedGradient_eq_smul_sub (hη_pos ω)
  rw [heq]
  exact hinv.smul (hy.sub hprox)

/-- `AEStronglyMeasurable` version of `stronglyMeasurable_reducedGradient_comp` when `g` is only
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_reducedGradient_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    {X : Set E} {h : E → ℝ} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {y g : Ω → E} {η : Ω → ℝ} (hη_pos : ∀ ω, 0 < η ω)
    (hy : StronglyMeasurable[mΩ] y) (hg : AEStronglyMeasurable g μ)
    (hη : StronglyMeasurable[mΩ] η) :
    AEStronglyMeasurable (fun ω ↦ reducedGradient X h (y ω) (g ω) (η ω)) μ := by
  refine ⟨fun ω ↦ reducedGradient X h (y ω) (hg.mk g ω) (η ω),
    stronglyMeasurable_reducedGradient_comp hX_ne hX_closed hX_conv hh_conv hh_lsc hη_pos hy
      hg.stronglyMeasurable_mk hη, ?_⟩
  filter_upwards [hg.ae_eq_mk] with ω hω
  rw [hω]

/-- Convex-combination feasibility of iterates `x k ∈ X` for `k ≤ K`. -/
theorem iterate_x_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {x z : ℕ → E} {τ : ℕ → ℝ} {K : ℕ}
    (hτ : ∀ k ∈ Icc 1 K, 0 < τ k) (hx0 : x 0 ∈ X) (hz : ∀ k ∈ Icc 1 K, z k ∈ X)
    (hx_rec : ∀ k ∈ Icc 1 K, x k = (τ k / (1 + τ k)) • x (k - 1) + (1 / (1 + τ k)) • z k) :
    ∀ k ≤ K, x k ∈ X := by
  intro k hk; induction k with
  | zero => exact hx0
  | succ r ih =>
    have hr := mem_Icc.mpr ⟨Nat.succ_pos r, hk⟩
    have h1τ : 0 < 1 + τ (r + 1) := by linarith [hτ _ hr]
    rw [hx_rec (r + 1) hr, Nat.add_sub_cancel]
    exact hX (ih (by omega)) (hz (r + 1) hr) (div_nonneg (hτ _ hr).le h1τ.le) (by positivity)
      (by field_simp [h1τ.ne']; ring)

/-- Adapted `fStep1 ℱ k`-measurability of `x k` for `1 ≤ k ≤ N` (and `fFull ℱ 0` at `k = 0`). -/
theorem iterate_x_meas_s1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {x z : ℕ → Ω → E} {x₀ : E} {τ : ℕ → ℝ} {N : ℕ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hx_rec : ∀ k ∈ Icc 1 N, ∀ ω,
      x k ω = (τ k / (1 + τ k)) • x (k - 1) ω + (1 / (1 + τ k)) • z k ω)
    (hz_m : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ k] (z k)) :
    ∀ k ≤ N, (k = 0 → StronglyMeasurable[fFull ℱ 0] (x k)) ∧
      (1 ≤ k → StronglyMeasurable[fStep1 ℱ k] (x k)) := by
  intro k hk; induction k with
  | zero => exact ⟨fun _ ↦ by
      rw [show x 0 = fun _ ↦ x₀ from funext hx0]; exact stronglyMeasurable_const, by omega⟩
  | succ r ih =>
    refine ⟨by omega, fun _ ↦ ?_⟩
    have hp : StronglyMeasurable[fStep1 ℱ (r + 1)] (x r) := by
      cases r with
      | zero => exact ((ih (by omega)).1 rfl).mono (fFull_pred_le_fStep1 ℱ le_rfl)
      | succ _ => exact ((ih (by omega)).2 (by omega)).mono (ℱ.mono (by omega))
    rw [show x (r + 1) = fun ω ↦ (τ (r + 1) / (1 + τ (r + 1))) • x r ω +
      (1 / (1 + τ (r + 1))) • z (r + 1) ω from
        funext fun ω ↦ hx_rec (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, hk⟩) ω]
    exact (hp.const_smul _).add
      ((hz_m (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩)).const_smul _)

/-- Ambient `mΩ`-measurability of `y k` for `k ≤ N + 1` from `z k` measurability on
`Icc 1 (N + 1)`. -/
theorem iterate_y_meas_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y z : ℕ → Ω → E} {x₀ : E} {β : ℝ} {N : ℕ}
    (hy0 : ∀ ω, y 0 ω = x₀) (hy1 : ∀ ω, y 1 ω = x₀)
    (hy_rec : ∀ k ∈ Icc 2 (N + 1), ∀ ω, y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
    (hz_m : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[mΩ] (z k)) :
    ∀ k ≤ N + 1, StronglyMeasurable[mΩ] (y k) := by
  intro k hk; induction k with
  | zero => rw [show y 0 = fun _ ↦ x₀ from funext hy0]; exact stronglyMeasurable_const
  | succ r ih => cases r with
    | zero => rw [show y 1 = fun _ ↦ x₀ from funext hy1]; exact stronglyMeasurable_const
    | succ m =>
      rw [show y (m + 2) = fun ω ↦ (1 - β) • y (m + 1) ω + β • z (m + 2) ω from
        funext fun ω ↦ hy_rec (m + 2) (mem_Icc.mpr ⟨by omega, hk⟩) ω]
      exact ((ih (by omega)).const_smul _).add
        ((hz_m (m + 2) (mem_Icc.mpr ⟨by omega, hk⟩)).const_smul _)

/-- Ambient `mΩ`-measurability of `y k` for `k ≤ N + 1` from `fStep1 ℱ k`-measurable `z k`. -/
theorem iterate_y_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {y z : ℕ → Ω → E} {x₀ : E} {β : ℝ} {N : ℕ}
    (hy0 : ∀ ω, y 0 ω = x₀) (hy1 : ∀ ω, y 1 ω = x₀)
    (hy_rec : ∀ k ∈ Icc 2 (N + 1), ∀ ω, y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
    (hz_m : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ k] (z k)) :
    ∀ k ≤ N + 1, StronglyMeasurable[mΩ] (y k) :=
  iterate_y_meas_ambient hy0 hy1 hy_rec fun k hk ↦ (hz_m k hk).mono (fStep1_le ℱ k)

end AdaptedMeasurability

/-! ### 4. Lemma 6 (`\label{prop:exp}`) -/

section Lemma6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemma 6, Part 1 (`\label{prop:exp}`, eq. `(eqn:exp-innerproduct)`)**:
conditional unbiasedness of `g_k` given `ℱ_{k-1}` makes the martingale inner-product term vanish. -/
theorem exp_martingale_inner_zero {ℱ : Filtration ℕ mΩ}
    {gradF : E → E} {x z g : ℕ → Ω → E} {η a : ℕ → Ω → ℝ} {γ : ℕ → ℝ} {β : ℝ} {xStar : E} {k : ℕ}
    (hη_meas : StronglyMeasurable[fFull ℱ (k - 1)] (η k))
    (ha_meas : StronglyMeasurable[fFull ℱ (k - 1)] (a (k - 1)))
    (hz_meas : StronglyMeasurable[fFull ℱ (k - 1)] (z (k - 1)))
    (hg_int : Integrable (g k) μ)
    (hg_ce : μ[g k | fFull ℱ (k - 1)] =ᵐ[μ] fun ω ↦ gradF (x (k - 1) ω))
    (hint : Integrable (fun ω ↦ β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
      (a (k - 1) ω * gammaProd (fun _ ↦ β) γ k * (1 + γ k))) μ) :
    ∫ ω, β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
      (a (k - 1) ω * gammaProd (fun _ ↦ β) γ k * (1 + γ k)) ∂μ = 0 := by
  let 𝒢 := fFull ℱ (k - 1); have h𝒢 : 𝒢 ≤ mΩ := fFull_le ℱ (k - 1)
  have hgrad_int : Integrable (fun ω ↦ gradF (x (k - 1) ω)) μ := integrable_condExp.congr hg_ce
  have hgrad_ce : μ[fun ω ↦ gradF (x (k - 1) ω) | 𝒢] =ᵐ[μ] fun ω ↦ gradF (x (k - 1) ω) :=
    (condExp_congr_ae hg_ce.symm).trans ((condExp_condExp_of_le (le_refl 𝒢) h𝒢).trans hg_ce)
  have hY_ce : μ[g k - fun ω ↦ gradF (x (k - 1) ω) | 𝒢] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub hg_int hgrad_int 𝒢, hg_ce, hgrad_ce] with ω hsub h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢; rw [hsub, h1, h2, sub_self]
  let u : Ω → E := fun ω ↦ (β * η k ω / (a (k - 1) ω * gammaProd (fun _ ↦ β) γ k * (1 + γ k))) •
    (xStar - z (k - 1) ω)
  have heq : (fun ω ↦ β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
      (a (k - 1) ω * gammaProd (fun _ ↦ β) γ k * (1 + γ k))) =
      fun ω ↦ ⟪(g k - fun ω' ↦ gradF (x (k - 1) ω')) ω, u ω⟫ :=
    funext fun ω ↦ by dsimp only [u, Pi.sub_apply]; rw [real_inner_smul_right]; ring
  rw [heq] at hint ⊢
  exact integral_inner_eq_zero_of_condExp_eq_zero h𝒢 (hg_int.sub hgrad_int) hY_ce
    (((hη_meas.const_mul β).div ((ha_meas.mul_const _).mul_const _)).smul
      (stronglyMeasurable_const.sub hz_meas)) hint

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- **Lemma 6, Part 2 (`\label{prop:exp}`, eq. `(eqn:normalize)`)**:
normalizing the smoothness-variance fluctuation sum under `a k ω = aSeq ctilde β (v · ω) k`,
simultaneously establishing integrability of the fluctuation terms via monotone truncation. -/
theorem exp_smoothness_var_normalize {ℱ : Filtration ℕ mΩ}
    {x z : ℕ → Ω → E} {Ltilde Lpop v a : ℕ → Ω → ℝ} {n : ℕ → Ω → ℕ}
    {γ τ : ℕ → ℝ} {β lam ctilde : ℝ} {xStar : E} {N : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hctilde : 0 < ctilde) (hγ : ∀ j, 0 ≤ γ j)
    (hv0 : ∀ ω, 0 < v 0 ω) (hv_nn : ∀ j ∈ Icc 1 N, ∀ ω, 0 ≤ v j ω)
    (ha_eq : ∀ k ≤ N, ∀ ω, a k ω = aSeq ctilde β (fun i ↦ v i ω) k)
    (hn_pos : ∀ j ∈ Icc 1 N, ∀ ω, 1 ≤ n j ω) (hn_meas : ∀ j ∈ Icc 1 N, Measurable[fStep1 ℱ j] (n j))
    (hv_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fStep1 ℱ j] (v j))
    (ha_meas : ∀ k ∈ Icc 2 (N + 1), StronglyMeasurable[fStep1 ℱ (k - 1)] (a (k - 1)) ∧
      StronglyMeasurable[fStep1 ℱ (k - 1)] (a (k - 2)) ∧
      StronglyMeasurable[fStep1 ℱ (k - 1)] (a (k - 3)))
    (hz_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fStep1 ℱ j] (z j))
    (hx_meas : ∀ k ∈ Icc 2 (N + 1), StronglyMeasurable[fStep1 ℱ (k - 1)] (x (k - 2)))
    (hL_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ (Ltilde j ω - Lpop j ω) ^ 2) μ)
    (hL_var : ∀ j ∈ Icc 1 N,
      μ[fun ω ↦ (Ltilde j ω - Lpop j ω) ^ 2 | fStep1 ℱ j] ≤ᵐ[μ] fun ω ↦ v j ω / (n j ω : ℝ))
    (hrhs_int : ∀ k ∈ Icc 2 (N + 1), Integrable (fun ω ↦
      (9 * β ^ 3 * lam / (ctilde * gammaProd (fun _ ↦ β) γ k * (1 + γ k) * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω)) μ) :
    (∀ k ∈ Icc 2 (N + 1), Integrable (fun ω ↦
      (1 / (gammaProd (fun _ ↦ β) γ k * (1 + γ k))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
          (a (k - 1) ω * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω)) μ) ∧
    ∫ ω, ∑ k ∈ Icc 2 (N + 1),
      (1 / (gammaProd (fun _ ↦ β) γ k * (1 + γ k))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
          (a (k - 1) ω * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) ∂μ ≤
    ∫ ω, ∑ k ∈ Icc 2 (N + 1),
      (9 * β ^ 3 * lam / (ctilde * gammaProd (fun _ ↦ β) γ k * (1 + γ k) * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) ∂μ := by
  have hstep : ∀ k ∈ Icc 2 (N + 1),
      Integrable (fun ω ↦ (1 / (gammaProd (fun _ ↦ β) γ k * (1 + γ k))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
          (a (k - 1) ω * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω)) μ ∧
      ∫ ω, (1 / (gammaProd (fun _ ↦ β) γ k * (1 + γ k))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
          (a (k - 1) ω * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) ∂μ ≤
      ∫ ω, (9 * β ^ 3 * lam / (ctilde * gammaProd (fun _ ↦ β) γ k * (1 + γ k) * τ (k - 1) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) ∂μ :=
    fun k hk ↦ by
      rcases mem_Icc.mp hk with ⟨hk2, hkN⟩
      have hk1 : k - 1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
      set Γk := gammaProd (fun _ ↦ β) γ k
      have hΓk := gammaProd_pos (fun _ ↦ hβ1) hγ k; have h1γk : 0 < 1 + γ k := by linarith [hγ k]
      let R : Ω → ℝ := fun ω ↦
        ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω
      let w : Ω → ℝ := fun ω ↦ (1 / (Γk * (1 + γ k))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam / (a (k - 1) ω * τ (k - 1) ^ 2)) * R ω
      have ha_pos : ∀ j ≤ N, ∀ ω, 0 < a j ω := fun j hj ω ↦
        (ha_eq j hj ω).symm ▸ aSeq_pos hctilde hβ0 (hv0 ω) j
      have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ by
        have := ha_pos (k - 1) (by omega) ω; have := ha_pos (k - 2) (by omega) ω
        have := ha_pos (k - 3) (by omega) ω; dsimp only [w, R]; positivity
      have hma := ha_meas k hk
      have hnR : StronglyMeasurable[fStep1 ℱ (k - 1)] (fun ω ↦ (n (k - 1) ω : ℝ)) :=
        ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
          (hn_meas (k - 1) hk1)).stronglyMeasurable
      have hw_meas : StronglyMeasurable[fStep1 ℱ (k - 1)] w :=
        (((((hnR.const_mul 9).mul_const (β ^ 2)).mul_const lam).div
          (hma.1.mul_const _)).const_mul _).mul
          (((((hz_meas (k - 1) hk1).sub stronglyMeasurable_const).norm.pow 2).div hma.2.1).add
            (((stronglyMeasurable_const.sub (hx_meas k hk)).norm.pow 2).div hma.2.2))
      have hmid_le : ∀ ω, w ω * (v (k - 1) ω / (n (k - 1) ω : ℝ)) ≤
          (9 * β ^ 3 * lam / (ctilde * Γk * (1 + γ k) * τ (k - 1) ^ 2)) * R ω := fun ω ↦ by
        have hn_p : (0 : ℝ) < (n (k - 1) ω : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1) hk1 ω)
        have ha1 := ha_pos (k - 1) (by omega) ω; have ha2 := ha_pos (k - 2) (by omega) ω
        have ha3 := ha_pos (k - 3) (by omega) ω
        have hv_rat : v (k - 1) ω / a (k - 1) ω ≤ β / ctilde := by
          rw [ha_eq (k - 1) (by omega) ω, aSeq_def]
          have hvM := lt_of_lt_of_le (hv0 ω) (le_vMax (v := fun i ↦ v i ω) (Nat.zero_le (k - 1)))
          exact (div_le_div_of_nonneg_right (le_vMax (v := fun i ↦ v i ω) le_rfl)
            (by positivity)).trans_eq (by field_simp [hctilde.ne', hβ0.ne', hvM.ne'])
        rw [show w ω * (v (k - 1) ω / (n (k - 1) ω : ℝ)) =
            ((9 * β ^ 2 * lam / (Γk * (1 + γ k) * τ (k - 1) ^ 2)) * (v (k - 1) ω / a (k - 1) ω)) *
              R ω by
            dsimp only [w]; by_cases hτ0 : τ (k - 1) = 0
            · simp [hτ0]
            · field_simp [hn_p.ne', ha1.ne', hΓk.ne', h1γk.ne', hτ0]]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hv_rat (by positivity)).trans_eq
            (by rw [div_mul_div_comm]; ring)) (by dsimp only [R]; positivity)
      have hmid_int : Integrable (fun ω ↦ w ω * (v (k - 1) ω / (n (k - 1) ω : ℝ))) μ :=
        (hrhs_int k hk).mono'
          ((hw_meas.mul ((hv_meas (k - 1) hk1).div hnR)).mono
            (fStep1_le ℱ (k - 1))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [norm_of_nonneg (mul_nonneg (hw_nn ω) (div_nonneg (hv_nn (k - 1) hk1 ω)
              (Nat.cast_nonneg _)))]; exact hmid_le ω)
      obtain ⟨hwf_int, hwf_le⟩ := integrable_mul_and_integral_le_of_condExp_le
        (fStep1_le ℱ (k - 1)) hw_meas hw_nn (fun _ ↦ sq_nonneg _) (hL_int (k - 1) hk1)
        (fun ω ↦ div_nonneg (hv_nn (k - 1) hk1 ω) (Nat.cast_nonneg _)) hmid_int
        (hL_var (k - 1) hk1)
      have hlhs_eq : (fun ω ↦ (1 / (Γk * (1 + γ k))) *
          (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
            (a (k - 1) ω * τ (k - 1) ^ 2)) * R ω) =
          fun ω ↦ w ω * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 :=
        funext fun ω ↦ by dsimp only [w]; ring
      have hle_k : ∫ ω, (1 / (Γk * (1 + γ k))) *
            (9 * (n (k - 1) ω : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
              (a (k - 1) ω * τ (k - 1) ^ 2)) * R ω ∂μ ≤
          ∫ ω, (9 * β ^ 3 * lam / (ctilde * Γk * (1 + γ k) * τ (k - 1) ^ 2)) * R ω ∂μ := by
        rw [hlhs_eq]
        exact hwf_le.trans (integral_mono hmid_int (hrhs_int k hk) hmid_le)
      exact ⟨hlhs_eq ▸ hwf_int, hle_k⟩
  refine ⟨fun k hk ↦ (hstep k hk).1, ?_⟩
  rw [integral_finsetSum _ (fun k hk ↦ (hstep k hk).1), integral_finsetSum _ hrhs_int]
  exact sum_le_sum fun k hk ↦ (hstep k hk).2

end Lemma6

end Papers.arxiv_2604_06525
