module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.Defs
public import PaperLib.Statistics.TimeSeries.RhoMixingVariance

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Symmetric Truncation Operators and Uniform Peligrad Variance Bounds (`arXiv:2609.04638`)

This module defines the centered left- and right-truncated processes $X_{t,1}, X_{t,2}$ used in
the proof of Theorem 2.2, proves their stationarity, centering, moment,
and $\rho$-mixing monotonicity properties, and establishes a uniform-in-truncation version of
Peligrad's dyadic upper variance bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section TruncationHelpers

/-- Symmetric left truncation $x \mathbf{1}_{|x| \le B}$. -/
noncomputable def truncLeft (B x : ℝ) : ℝ :=
  if |x| ≤ B then x else 0

/-- Symmetric right tail truncation $x \mathbf{1}_{|x| > B}$. -/
noncomputable def truncRight (B x : ℝ) : ℝ :=
  if B < |x| then x else 0

lemma measurable_truncLeft (B : ℝ) : Measurable (truncLeft B) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

lemma measurable_truncRight (B : ℝ) : Measurable (truncRight B) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id measurable_const

lemma truncLeft_add_truncRight (B x : ℝ) : truncLeft B x + truncRight B x = x := by
  dsimp only [truncLeft, truncRight]
  split_ifs with h1 h2
  · exfalso; linarith
  · ring
  · ring
  · exfalso; linarith

lemma abs_truncLeft_le_bound {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |truncLeft B x| ≤ B := by
  dsimp only [truncLeft]; split_ifs with h
  · exact h
  · simpa using hB

lemma abs_truncLeft_le_abs (B x : ℝ) : |truncLeft B x| ≤ |x| := by
  dsimp only [truncLeft]; split_ifs <;> simp

lemma abs_truncRight_le_abs (B x : ℝ) : |truncRight B x| ≤ |x| := by
  dsimp only [truncRight]; split_ifs <;> simp

/-- Centered left-truncated stationary process $X_{t,1} = X_t \mathbf{1}_{|X_t| \le B} -
\mathbb{E}[X_0 \mathbf{1}_{|X_0| \le B}]$. -/
noncomputable def truncProcLeft {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (B : ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  truncLeft B (X t ω) - ∫ ω', truncLeft B (X 0 ω') ∂μ

/-- Centered right-truncated stationary process $X_{t,2} = X_t \mathbf{1}_{|X_t| > B} -
\mathbb{E}[X_0 \mathbf{1}_{|X_0| > B}]$. -/
noncomputable def truncProcRight {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (B : ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  truncRight B (X t ω) - ∫ ω', truncRight B (X 0 ω') ∂μ

lemma truncProcLeft_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) (B : ℝ) (t : ℤ) :
    Measurable (truncProcLeft X μ B t) :=
  ((measurable_truncLeft B).comp (hX.measurable t)).sub measurable_const

lemma truncProcRight_measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) (B : ℝ) (t : ℤ) :
    Measurable (truncProcRight X μ B t) :=
  ((measurable_truncRight B).comp (hX.measurable t)).sub measurable_const

private lemma isStationaryIntLaw_comp_coordwise {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsStationaryIntLaw (μ.map fun ω t ↦ φ (X t ω)) := by
  rw [isStationaryIntLaw_iff]
  have hPhi : Measurable (fun ω (t : ℤ) ↦ X t ω) := Measurable.of_eval hX.measurable
  let ψ : (ℤ → ℝ) → (ℤ → ℝ) := fun f t ↦ φ (f t)
  have hpsi : Measurable ψ := Measurable.of_eval fun t ↦ hφ.comp (measurable_pi_apply t)
  refine ⟨⟨by simp⟩, fun k ↦ ?_⟩
  have hcomm : intCoordShift k ∘ ψ = ψ ∘ intCoordShift k := rfl
  change ((μ.map (ψ ∘ fun ω t ↦ X t ω)).map (intCoordShift k)) = μ.map (ψ ∘ fun ω t ↦ X t ω)
  rw [← Measure.map_map hpsi hPhi, Measure.map_map (measurable_intCoordShift k) hpsi, hcomm,
    ← Measure.map_map hpsi (measurable_intCoordShift k), hX.stationary.map_intShift k]

lemma truncProcLeft_stationary {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) :
    IsStationaryIntLaw (μ.map fun ω t ↦ truncProcLeft X μ B t ω) :=
  isStationaryIntLaw_comp_coordwise hX ((measurable_truncLeft B).sub measurable_const)

lemma truncProcRight_stationary {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) :
    IsStationaryIntLaw (μ.map fun ω t ↦ truncProcRight X μ B t ω) :=
  isStationaryIntLaw_comp_coordwise hX ((measurable_truncRight B).sub measurable_const)

lemma truncProcLeft_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) :
    ∫ ω, truncProcLeft X μ B 0 ω ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ truncLeft B (X 0 ω)) μ :=
    (hX.memLp_two.integrable one_le_two).norm.mono'
      ((measurable_truncLeft B).comp (hX.measurable 0)).aestronglyMeasurable
      (.of_forall fun ω ↦ abs_truncLeft_le_abs B (X 0 ω))
  simp [truncProcLeft, integral_sub hint (integrable_const _)]

lemma truncProcRight_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) :
    ∫ ω, truncProcRight X μ B 0 ω ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ truncRight B (X 0 ω)) μ :=
    (hX.memLp_two.integrable one_le_two).norm.mono'
      ((measurable_truncRight B).comp (hX.measurable 0)).aestronglyMeasurable
      (.of_forall fun ω ↦ abs_truncRight_le_abs B (X 0 ω))
  simp [truncProcRight, integral_sub hint (integrable_const _)]

lemma truncProcLeft_add_truncProcRight {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) (t : ℤ) (ω : Ω) :
    truncProcLeft X μ B t ω + truncProcRight X μ B t ω = X t ω := by
  have h1 : Integrable (fun ω' ↦ truncLeft B (X 0 ω')) μ :=
    (hX.memLp_two.integrable one_le_two).norm.mono'
      ((measurable_truncLeft B).comp (hX.measurable 0)).aestronglyMeasurable
      (.of_forall fun ω' ↦ abs_truncLeft_le_abs B (X 0 ω'))
  have h2 : Integrable (fun ω' ↦ truncRight B (X 0 ω')) μ :=
    (hX.memLp_two.integrable one_le_two).norm.mono'
      ((measurable_truncRight B).comp (hX.measurable 0)).aestronglyMeasurable
      (.of_forall fun ω' ↦ abs_truncRight_le_abs B (X 0 ω'))
  have hsum_int : (∫ ω', truncLeft B (X 0 ω') ∂μ) + (∫ ω', truncRight B (X 0 ω') ∂μ) = 0 := by
    rw [← integral_add h1 h2]; simp [truncLeft_add_truncRight, hX.mean_zero]
  dsimp only [truncProcLeft, truncProcRight]; linarith [truncLeft_add_truncRight B (X t ω)]

lemma partialSum_trunc_add {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) (n : ℕ) (ω : Ω) :
    partialSum (truncProcLeft X μ B) n ω + partialSum (truncProcRight X μ B) n ω =
      partialSum X n ω := by
  simp only [partialSum_apply, shiftedPartialSum_apply, ← Finset.sum_add_distrib,
    truncProcLeft_add_truncProcRight hX B]

lemma truncProcLeft_memLp {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {B : ℝ} (hB : 0 ≤ B) (p : ℝ≥0∞) :
    MemLp (truncProcLeft X μ B 0) p μ := by
  refine MemLp.of_bound (truncProcLeft_measurable hX B 0).aestronglyMeasurable (2 * B)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [truncProcLeft]
  have h1 : |truncLeft B (X 0 ω)| ≤ B := abs_truncLeft_le_bound hB (X 0 ω)
  have h2 : |∫ ω', truncLeft B (X 0 ω') ∂μ| ≤ B :=
    abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const B)
        (.of_forall fun ω' ↦ abs_truncLeft_le_bound hB (X 0 ω'))).trans_eq (by simp))
  linarith [abs_sub (truncLeft B (X 0 ω)) (∫ ω', truncLeft B (X 0 ω') ∂μ)]

lemma truncProcRight_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (B : ℝ) :
    MemLp (truncProcRight X μ B 0) 2 μ :=
  (hX.memLp_two.norm.mono' ((measurable_truncRight B).comp (hX.measurable 0)).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      simpa only [Real.norm_eq_abs] using abs_truncRight_le_abs B (X 0 ω))).sub (memLp_const _)

lemma truncProcLeft_rhoCoeff_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} (μ : Measure Ω) (B : ℝ) (k : ℕ) :
    rhoCoeff (truncProcLeft X μ B) μ k ≤ rhoCoeff X μ k :=
  processRhoMixing_comp_le ((measurable_truncLeft B).sub measurable_const) μ k

lemma truncProcRight_rhoCoeff_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} (μ : Measure Ω) (B : ℝ) (k : ℕ) :
    rhoCoeff (truncProcRight X μ B) μ k ≤ rhoCoeff X μ k :=
  processRhoMixing_comp_le ((measurable_truncRight B).sub measurable_const) μ k

lemma truncProcLeft_rpow_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {δ : ℝ} (hδ0 : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    ∫ ω, |truncProcLeft X μ B 0 ω| ^ (2 + δ) ∂μ ≤
      (2 : ℝ) ^ (3 + δ) * B ^ δ * ∫ ω, X 0 ω ^ 2 ∂μ := by
  let p : ℝ := 2 + δ
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp1 : 1 ≤ p := by dsimp only [p]; linarith
  let f : Ω → ℝ := fun ω ↦ truncLeft B (X 0 ω)
  have hf_meas : Measurable f := (measurable_truncLeft B).comp (hX.measurable 0)
  have hf_memp : MemLp f (ENNReal.ofReal p) μ :=
    MemLp.of_bound hf_meas.aestronglyMeasurable B
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_truncLeft_le_bound hB (X 0 ω))
  have hf_mem1 : MemLp f 1 μ := hf_memp.mono_exponent (ENNReal.one_le_ofReal.mpr hp1)
  have hmean_pow : |∫ ω, f ω ∂μ| ^ p ≤ ∫ ω, |f ω| ^ p ∂μ := by
    have h1 : |∫ ω, f ω ∂μ| ≤ (eLpNorm f 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hf_mem1.integrable le_rfl),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact abs_integral_le_integral_abs
    have hp_toReal : (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
            ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp_pos.le]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (hf_meas.norm.pow_const p).aestronglyMeasurable]
      refine congr_arg ENNReal.toReal (lintegral_congr fun ω ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    have h2 : |∫ ω, f ω ∂μ| ≤ (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) :=
      h1.trans ((ENNReal.toReal_mono hf_memp.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp1))).trans_eq hp_toReal)
    have h3 := Real.rpow_le_rpow (abs_nonneg _) h2 hp_pos.le
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h3
  have hf_int_p : Integrable (fun ω ↦ |f ω| ^ p) μ :=
    (integrable_const (B ^ p)).mono' (hf_meas.norm.pow_const p).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_truncLeft_le_bound hB (X 0 ω)) hp_pos.le)
  have hpt : ∀ ω, |truncProcLeft X μ B 0 ω| ^ p ≤
      (2 : ℝ) ^ p * (|f ω| ^ p + |∫ ω', f ω' ∂μ| ^ p) := by
    intro ω
    have htri : |truncProcLeft X μ B 0 ω| ≤ 2 * max |f ω| |∫ ω', f ω' ∂μ| := by
      have habs : |truncProcLeft X μ B 0 ω| ≤ |f ω| + |∫ ω', f ω' ∂μ| :=
        abs_sub (f ω) (∫ ω', f ω' ∂μ)
      linarith [le_max_left |f ω| |∫ ω', f ω' ∂μ|, le_max_right |f ω| |∫ ω', f ω' ∂μ|]
    calc
      |truncProcLeft X μ B 0 ω| ^ p
          ≤ (2 * max |f ω| |∫ ω', f ω' ∂μ|) ^ p := Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le
      _ = (2 : ℝ) ^ p * (max |f ω| |∫ ω', f ω' ∂μ|) ^ p :=
            Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
      _ ≤ (2 : ℝ) ^ p * (|f ω| ^ p + |∫ ω', f ω' ∂μ| ^ p) := by
            gcongr
            rcases le_total |f ω| |∫ ω', f ω' ∂μ| with hle | hge
            · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
            · rw [max_eq_left hge]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hf_rpow_le : ∀ ω, |f ω| ^ p ≤ B ^ δ * X 0 ω ^ 2 := by
    intro ω
    have hsplit : |f ω| ^ p = |f ω| ^ δ * |f ω| ^ (2 : ℝ) := by
      dsimp only [p]; rw [Real.rpow_add' (abs_nonneg _) hp_pos.ne', mul_comm]
    rw [hsplit, Real.rpow_two, sq_abs]
    have h1 : |f ω| ^ δ ≤ B ^ δ :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_truncLeft_le_bound hB _) hδ0.le
    have h2 : f ω ^ 2 ≤ X 0 ω ^ 2 := by
      rw [← sq_abs (f ω), ← sq_abs (X 0 ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncLeft_le_abs B (X 0 ω)) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hB _)
  have hX2_int : Integrable (fun ω ↦ X 0 ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hX.measurable 0).aestronglyMeasurable).mp hX.memLp_two
  have h2p_nn : 0 ≤ (2 : ℝ) ^ p := by positivity
  calc
    ∫ ω, |truncProcLeft X μ B 0 ω| ^ p ∂μ
        ≤ ∫ ω, (2 : ℝ) ^ p * (|f ω| ^ p + |∫ ω', f ω' ∂μ| ^ p) ∂μ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            ((hf_int_p.add (integrable_const _)).const_mul _) (.of_forall hpt)
    _ = (2 : ℝ) ^ p * ((∫ ω, |f ω| ^ p ∂μ) + |∫ ω', f ω' ∂μ| ^ p) := by
          rw [integral_const_mul, integral_add hf_int_p (integrable_const _), integral_const,
            probReal_univ, one_smul]
    _ ≤ (2 : ℝ) ^ p * (2 * ∫ ω, |f ω| ^ p ∂μ) := by nlinarith
    _ ≤ (2 : ℝ) ^ p * (2 * ∫ ω, B ^ δ * X 0 ω ^ 2 ∂μ) := by
          have hint_mono : ∫ ω, |f ω| ^ p ∂μ ≤ ∫ ω, B ^ δ * X 0 ω ^ 2 ∂μ :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (hX2_int.const_mul _) (.of_forall hf_rpow_le)
          nlinarith
    _ = (2 : ℝ) ^ (3 + δ) * B ^ δ * ∫ ω, X 0 ω ^ 2 ∂μ := by
          rw [integral_const_mul]
          have hpow : (2 : ℝ) ^ p * 2 = (2 : ℝ) ^ (3 + δ) := by
            dsimp only [p]
            rw [show (3 : ℝ) + δ = 1 + (2 + δ) by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (2 + δ), Real.rpow_one]
            ring
          calc
            (2 : ℝ) ^ p * (2 * (B ^ δ * ∫ ω, X 0 ω ^ 2 ∂μ))
                = ((2 : ℝ) ^ p * 2) * B ^ δ * ∫ ω, X 0 ω ^ 2 ∂μ := by ring
            _ = (2 : ℝ) ^ (3 + δ) * B ^ δ * ∫ ω, X 0 ω ^ 2 ∂μ := by rw [hpow]

lemma truncProcRight_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_int : Integrable (fun ω ↦ X 0 ω ^ 2 * g |X 0 ω|) μ)
    {B : ℝ} (hB0 : 0 ≤ B) (hgB : 0 < g B) :
    ∫ ω, truncProcRight X μ B 0 ω ^ 2 ∂μ ≤
      (g B)⁻¹ * ∫ ω, X 0 ω ^ 2 * g |X 0 ω| * (if B < |X 0 ω| then (1 : ℝ) else 0) ∂μ := by
  let Y : Ω → ℝ := fun ω ↦ truncRight B (X 0 ω)
  have hY_mem : MemLp Y 2 μ :=
    hX.memLp_two.norm.mono' ((measurable_truncRight B).comp (hX.measurable 0)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using abs_truncRight_le_abs B (X 0 ω))
  have hvar_le : ∫ ω, truncProcRight X μ B 0 ω ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
    have hv : Var[Y; μ] = ∫ ω, truncProcRight X μ B 0 ω ^ 2 ∂μ := by
      rw [variance_eq_integral hY_mem.aestronglyMeasurable.aemeasurable]; rfl
    rw [← hv, variance_eq_sub hY_mem]; exact sub_le_self _ (sq_nonneg _)
  have hpt : ∀ ω, Y ω ^ 2 ≤
      (g B)⁻¹ * (X 0 ω ^ 2 * g |X 0 ω| * (if B < |X 0 ω| then (1 : ℝ) else 0)) := by
    intro ω; dsimp only [Y, truncRight]; split_ifs with hgt
    · have hg_le : g B ≤ g |X 0 ω| := hg_mono hB0 (abs_nonneg _) hgt.le
      have h1 : X 0 ω ^ 2 * 1 ≤ (g B)⁻¹ * (X 0 ω ^ 2 * g |X 0 ω| * 1) := by
        rw [inv_mul_eq_div, le_div_iff₀ hgB]; nlinarith [sq_nonneg (X 0 ω)]
      simpa using h1
    · simp
  have htail_int : Integrable
      (fun ω ↦ X 0 ω ^ 2 * g |X 0 ω| * (if B < |X 0 ω| then (1 : ℝ) else 0)) μ := by
    have hset : MeasurableSet {ω | B < |X 0 ω|} :=
      measurableSet_lt measurable_const (hX.measurable 0).norm
    refine (hg_int.indicator hset).congr (.of_forall fun ω ↦ ?_)
    by_cases hω : B < |X 0 ω|
    · simp [hω]
    · simp [hω]
  exact hvar_le.trans ((integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    (htail_int.const_mul _) (.of_forall hpt)).trans_eq (integral_const_mul _ _))

lemma tendsto_tail_weighted_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    (hg_int : Integrable (fun ω ↦ X 0 ω ^ 2 * g |X 0 ω|) μ) :
    Tendsto (fun B : ℝ ↦
      ∫ ω, X 0 ω ^ 2 * g |X 0 ω| * (if B < |X 0 ω| then (1 : ℝ) else 0) ∂μ) atTop (𝓝 0) := by
  let F : ℝ → Ω → ℝ := fun B ω ↦
    X 0 ω ^ 2 * g |X 0 ω| * (if B < |X 0 ω| then (1 : ℝ) else 0)
  let bound : Ω → ℝ := fun ω ↦ X 0 ω ^ 2 * g |X 0 ω|
  have hF_meas : ∀ B : ℝ, AEStronglyMeasurable (F B) μ := fun B ↦ by
    have hset : MeasurableSet {ω | B < |X 0 ω|} :=
      measurableSet_lt measurable_const (hX.measurable 0).norm
    refine (hg_int.indicator hset).aestronglyMeasurable.congr (.of_forall fun ω ↦ ?_)
    by_cases hω : B < |X 0 ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | B < |X 0 ω|} from hω)]; simp [F, hω]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | B < |X 0 ω|} from hω)]; simp [F, hω]
  have hF_bound : ∀ B : ℝ, ∀ᵐ ω ∂μ, ‖F B ω‖ ≤ bound ω := fun B ↦ .of_forall fun ω ↦ by
    have hnn : 0 ≤ bound ω := mul_nonneg (sq_nonneg _) (hg_nonneg _ (abs_nonneg _))
    dsimp only [F, bound]; split_ifs
    · rw [mul_one, Real.norm_of_nonneg hnn]
    · simpa using hnn
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun B : ℝ ↦ F B ω) atTop (𝓝 0) := .of_forall fun ω ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop |X 0 ω|] with B hB
      simp [F, not_lt.mpr hB])
  simpa [F] using tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall hF_meas) (.of_forall hF_bound) hg_int hF_lim

end TruncationHelpers

section UniformPeligradUpper

lemma finset_one_le_prod_clt {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma finset_prod_le_prod_clt {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (ha_nn.trans (hfg a (Finset.mem_insert_self a s)))

private lemma abel_sum_antitone_le_clt {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc_cum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, c i ≤ C * ((m : ℝ) + 1)) (M : ℕ) :
    ∀ {a : ℕ → ℝ}, Antitone a → (∀ i : ℕ, 0 ≤ a i) →
      ∑ i ∈ Finset.Icc 1 M, c i * a i ≤ C * (a 1 + ∑ i ∈ Finset.Icc 1 M, a i) := by
  induction M with
  | zero =>
    intro a _ ha_nn
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, add_zero]
    exact mul_nonneg hC (ha_nn 1)
  | succ m ihm =>
    intro a ha_anti ha_nn
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm_notMem : m + 1 ∉ Finset.Icc 1 m := by simp
    let a' : ℕ → ℝ := fun i ↦ max (a i - a (m + 1)) 0
    have ha'_anti : Antitone a' := fun _ _ hij ↦
      max_le_max_right 0 (sub_le_sub_right (ha_anti hij) _)
    have ha'_nn : ∀ i : ℕ, 0 ≤ a' i := fun _ ↦ le_max_right _ _
    have ha'_eq : ∀ i ∈ Finset.Icc 1 m, a' i = a i - a (m + 1) := fun i hi ↦
      max_eq_left (sub_nonneg.mpr (ha_anti (by simp only [Finset.mem_Icc] at hi; omega)))
    have hih := ihm ha'_anti ha'_nn
    have hsum_a' : ∑ i ∈ Finset.Icc 1 m, a' i =
        (∑ i ∈ Finset.Icc 1 m, a i) - (m : ℝ) * a (m + 1) := by
      rw [Finset.sum_congr rfl ha'_eq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul]; simp
    have hsum_split : ∑ i ∈ Finset.Icc 1 (m + 1), c i * a i =
        ∑ i ∈ Finset.Icc 1 m, c i * a' i + (∑ i ∈ Finset.Icc 1 (m + 1), c i) * a (m + 1) := by
      have h1 : ∑ i ∈ Finset.Icc 1 m, c i * a' i =
          ∑ i ∈ Finset.Icc 1 m, c i * (a i - a (m + 1)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ha'_eq i hi]
      rw [h1, hIcc_succ, Finset.sum_insert hm_notMem, Finset.sum_insert hm_notMem, add_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have ha'1 : a' 1 = a 1 - a (m + 1) := max_eq_left (sub_nonneg.mpr (ha_anti (by omega)))
    have hcum_m1 : (∑ i ∈ Finset.Icc 1 (m + 1), c i) * a (m + 1) ≤
        C * ((m : ℝ) + 2) * a (m + 1) := by
      have h1 := mul_le_mul_of_nonneg_right (hc_cum (m + 1) (by omega)) (ha_nn (m + 1))
      have h2 : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rwa [h2] at h1
    rw [hIcc_succ, Finset.sum_insert hm_notMem] at hcum_m1
    rw [hsum_split, hIcc_succ, Finset.sum_insert hm_notMem, Finset.sum_insert hm_notMem]
    rw [ha'1, hsum_a'] at hih
    linarith [show C * (a 1 - a (m + 1) + ((∑ i ∈ Finset.Icc 1 m, a i) - (m : ℝ) * a (m + 1))) +
      C * ((m : ℝ) + 2) * a (m + 1) =
      C * (a 1 + (a (m + 1) + ∑ i ∈ Finset.Icc 1 m, a i)) by ring]

private lemma abel_dyadic_rho_sum_le_clt {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) {ε₁ : ℝ} (hε₁1 : ε₁ < 1)
    {k₁ r : ℕ} (hk₁ : 1 ≤ intPart ((1 - ε₁) * (k₁ : ℝ))) (hr : k₁ ≤ r) :
    ∑ j ∈ Finset.Icc k₁ (r - 1), rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (j : ℝ))) ≤
      (1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
        rhoCoeff X μ (2 ^ i)) := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0; have hk0 : k₁ = 0 := by omega
    rw [hk0] at hk₁; simp [intPart_def] at hk₁
  let f : ℕ → ℕ := fun j ↦ intPart ((1 - ε₁) * (j : ℝ))
  let M : ℕ := intPart ((1 - ε₁) * (r : ℝ))
  have hf_maps : ∀ j ∈ Finset.Icc k₁ (r - 1), f j ∈ Finset.Icc 1 M := fun j hj ↦ by
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hk₁.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.1) h1m₁.le)),
      Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) h1m₁.le)⟩
  let c : ℕ → ℝ := fun i ↦ (((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j = i).card : ℝ)
  have hfib : ∑ j ∈ Finset.Icc k₁ (r - 1), rhoCoeff X μ (2 ^ f j) =
      ∑ i ∈ Finset.Icc 1 M, c i * rhoCoeff X μ (2 ^ i) := by
    rw [← Finset.sum_fiberwise_of_maps_to hf_maps fun j ↦ rhoCoeff X μ (2 ^ f j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.sum_const, nsmul_eq_mul]
  have hc_cum : ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, c i ≤ (1 / (1 - ε₁)) * ((m : ℝ) + 1) := by
    intro m _
    have hcard_eq : ∑ i ∈ Finset.Icc 1 m,
        ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j = i).card =
        ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨fun ⟨_, hi, hj, rfl⟩ ↦ ⟨hj, hi⟩, fun ⟨hj, hi⟩ ↦ ⟨f j, hi, hj, rfl⟩⟩
      · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne <| by
          simp only [Finset.mem_filter] at hj₁ hj₂; exact hj₁.2.symm.trans hj₂.2
    have hsub : ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m) ⊆
        Finset.Icc 1 (Nat.floor (((m : ℝ) + 1) / (1 - ε₁))) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀' h1m₁]
      have hfl : (1 - ε₁) * (j : ℝ) < (f j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfj : (f j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj.2.2
      linarith
    have hcard_le : ((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card ≤
        Nat.floor (((m : ℝ) + 1) / (1 - ε₁)) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcast : ∑ i ∈ Finset.Icc 1 m, c i =
        (((Finset.Icc k₁ (r - 1)).filter fun j ↦ f j ∈ Finset.Icc 1 m).card : ℝ) := by
      dsimp only [c]; exact_mod_cast hcard_eq
    rw [hcast]
    exact (Nat.cast_le.mpr hcard_le).trans
      ((Nat.floor_le (by positivity)).trans_eq (by ring))
  have habel := abel_sum_antitone_le_clt (by positivity : (0 : ℝ) ≤ 1 / (1 - ε₁)) hc_cum M
    (fun _ _ hij ↦ rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hij))
    (fun i ↦ rhoCoeff_nonneg X μ (2 ^ i))
  rw [hfib]
  have hrho1 : rhoCoeff X μ (2 ^ 1) ≤ 1 := rhoCoeff_le_one X μ (2 ^ 1)
  calc
    ∑ i ∈ Finset.Icc 1 M, c i * rhoCoeff X μ (2 ^ i)
        ≤ (1 / (1 - ε₁)) * (rhoCoeff X μ (2 ^ 1) +
            ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i)) := habel
    _ ≤ (1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 M, rhoCoeff X μ (2 ^ i)) := by gcongr

lemma expect_sq_eq_sq_sigma_one_of_stat {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mean : ∫ ω, Y 0 ω ∂μ = 0) (hY_mem2 : MemLp (Y 0) 2 μ) :
    ∫ ω, Y 0 ω ^ 2 ∂μ = sigma Y μ 1 ^ 2 := by
  have h01 : shiftedPartialSum Y 0 1 = Y 1 := by ext ω; simp [shiftedPartialSum_apply]
  have hS1 : partialSum Y 1 = Y 1 := by ext ω; rw [partialSum_apply, h01]
  have hid : IdentDistrib (Y 1) (Y 0) μ μ := by
    refine ⟨(hY_meas 1).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    have hp0 : Measurable (fun f : ℤ → ℝ ↦ f 0) := measurable_pi_apply 0
    have hmap0 : (μ.map fun ω t ↦ Y t ω).map (fun f : ℤ → ℝ ↦ f 0) = μ.map (Y 0) := by
      rw [Measure.map_map hp0 (Measurable.of_eval hY_meas)]; rfl
    have hmap1 : ((μ.map fun ω t ↦ Y t ω).map (intCoordShift 1)).map
        (fun f : ℤ → ℝ ↦ f 0) = μ.map (Y 1) := by
      rw [Measure.map_map hp0 (measurable_intCoordShift 1),
        Measure.map_map (hp0.comp (measurable_intCoordShift 1)) (Measurable.of_eval hY_meas)]
      rfl
    rw [← hmap1, ← hmap0, hY_stat.map_intShift 1]
  have hsq1 : ∫ ω, Y 1 ω ^ 2 ∂μ = ∫ ω, Y 0 ω ^ 2 ∂μ :=
    (hid.comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq
  have hmem1 : MemLp (Y 1) 2 μ := by
    rw [← h01]; exact memLp_shiftedPartialSum hY_meas hY_stat hY_mem2 0 1
  rw [sq_sigma, hS1, variance_eq_sub hmem1, hid.integral_eq, hY_mean]
  simp [Pi.pow_apply, hsq1]

lemma sigma_le_sum_dyadic_of_stat {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mem2 : MemLp (Y 0) 2 μ) (r m : ℕ) (hm : m < 2 ^ (r + 1)) :
    sigma Y μ m ≤ ∑ j ∈ Finset.range (r + 1), sigma Y μ (2 ^ j) := by
  induction r generalizing m with
  | zero =>
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp [sigma_zero, sigma_nonneg]
    · simp
  | succ r ihr =>
    by_cases hlt : m < 2 ^ (r + 1)
    · rw [Finset.sum_range_succ]
      exact (ihr m hlt).trans (le_add_of_nonneg_right (sigma_nonneg Y μ (2 ^ (r + 1))))
    · have hsub_lt : m - 2 ^ (r + 1) < 2 ^ (r + 1) := by rw [pow_succ'] at hm; omega
      have hadd := partialSumStd_add_le hY_meas hY_stat hY_mem2 (2 ^ (r + 1)) (m - 2 ^ (r + 1))
      rw [show 2 ^ (r + 1) + (m - 2 ^ (r + 1)) = m by omega] at hadd
      rw [Finset.sum_range_succ]; simp only [sigma_def] at ihr ⊢
      linarith [ihr (m - 2 ^ (r + 1)) hsub_lt]

lemma two_mul_sigma_le_of_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mem2 : MemLp (Y 0) 2 μ)
    (hY_rho : ∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k) (m g : ℕ) :
    sigma Y μ (2 * m) ≤ Real.sqrt (2 * (1 + rhoCoeff X μ g)) * sigma Y μ m + 2 * sigma Y μ g := by
  obtain ⟨hdiff, _, _, hup⟩ := two_block_variance_bounds hY_meas hY_stat hY_mem2 m g
  have hrho_le : processRhoMixing Y μ (g + 1) ≤ rhoCoeff X μ g :=
    (processRhoMixing_anti Y μ (Nat.le_succ g)).trans (hY_rho g)
  have hsq : Var[fun ω ↦ partialSum Y m ω + shiftedPartialSum Y ((m + g : ℕ) : ℤ) m ω; μ] ≤
      (Real.sqrt (2 * (1 + rhoCoeff X μ g)) * sigma Y μ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by have := rhoCoeff_nonneg X μ g; positivity), sq_sigma]
    have hvar_nn : 0 ≤ Var[partialSum Y m; μ] := variance_nonneg _ μ
    have hstep1 : 2 * (1 + processRhoMixing Y μ (g + 1)) * Var[partialSum Y m; μ] ≤
        2 * (1 + rhoCoeff X μ g) * Var[partialSum Y m; μ] := by gcongr
    rw [sq_partialSumStd] at hup; linarith
  have hW_le := (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sigma_nonneg Y μ m)))
  simp only [sigma_def] at hW_le ⊢; linarith [(abs_le.mp hdiff).2]

private lemma dyadic_peligrad_rec_clt {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ t : ℤ, Measurable (Y t))
    (hY_stat : IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω))
    (hY_mem2 : MemLp (Y 0) 2 μ)
    (hY_rho : ∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k)
    {ε₁ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1) (j : ℕ) :
    sigma Y μ (2 ^ j) ≤
      (∏ m ∈ Finset.range j, (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)))) *
        (2 : ℝ) ^ ((j : ℝ) / 2) *
        Real.exp ((1 / 2) * ∑ m ∈ Finset.range j,
          rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ)))) *
        sigma Y μ 1 := by
  let A : ℕ → ℝ := fun k ↦
    Real.exp ((1 / 2) * ∑ m ∈ Finset.range k, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))))
  let B : ℕ → ℝ := fun k ↦
    ∏ m ∈ Finset.range k, (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)))
  change sigma Y μ (2 ^ j) ≤ B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma Y μ 1
  have hA_mono : Monotone A := fun j₁ j₂ hj ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      fun _ _ _ ↦ rhoCoeff_nonneg X μ _) (by positivity))
  have hA_ge1 : ∀ k : ℕ, 1 ≤ A k := fun k ↦ Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ rhoCoeff_nonneg X μ _))
  have hB_ge1 : ∀ k : ℕ, 1 ≤ B k := fun k ↦
    finset_one_le_prod_clt (Finset.range k) fun m _ ↦ by
      have : 0 ≤ 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)) := by positivity
      linarith
  have hB_mono : Monotone B := fun j₁ j₂ hj ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [← Nat.add_assoc, show B (j₁ + d + 1) =
        ∏ m ∈ Finset.range (j₁ + d + 1), (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) from rfl,
        Finset.prod_range_succ]
      have hge1 : 1 ≤ 1 + 2 * (2 : ℝ) ^ (-(((j₁ + d : ℕ) : ℝ) * ε₁ / 2)) := by
        have : 0 ≤ 2 * (2 : ℝ) ^ (-(((j₁ + d : ℕ) : ℝ) * ε₁ / 2)) := by positivity
        linarith
      exact (ihd (Nat.le_add_right j₁ d)).trans
        (le_mul_of_one_le_right ((le_trans zero_le_one (hB_ge1 j₁)).trans
          (ihd (Nat.le_add_right j₁ d))) hge1)
  induction j using Nat.strong_induction_on with
  | ind j ihj =>
    cases j with
    | zero => simp [A, B]
    | succ j =>
      let pj : ℕ := intPart ((1 - ε₁) * (j : ℝ))
      have hpj_le : pj ≤ j := by
        rw [← Nat.cast_le (α := ℝ)]
        exact (Nat.floor_le (by positivity)).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have hstep := two_mul_sigma_le_of_rho_le hY_meas hY_stat hY_mem2 hY_rho (2 ^ j) (2 ^ pj)
      rw [← pow_succ'] at hstep
      have h1_le : Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) ≤ Real.exp (rhoCoeff X μ (2 ^ pj) / 2) :=
        (Real.sqrt_le_sqrt ((Real.add_one_le_exp _).trans_eq' (add_comm _ _))).trans_eq
          (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf)
      have hpow2 : Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) =
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      have hexp_A : Real.exp (rhoCoeff X μ (2 ^ pj) / 2) * A j = A (j + 1) := by
        dsimp only [A, pj]; rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
      have hnn_B : 0 ≤ B j := le_trans zero_le_one (hB_ge1 j)
      have hnn_s : 0 ≤ sigma Y μ 1 := sigma_nonneg Y μ 1
      have hterm1 : Real.sqrt (2 * (1 + rhoCoeff X μ (2 ^ pj))) *
          (B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma Y μ 1) ≤
          B j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 := by
        have h1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right h1_le (le_trans zero_le_one (hA_ge1 j))).trans_eq hexp_A)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2))
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hnn_B hnn_s)
        rw [Real.sqrt_mul (by norm_num)]
        calc
          Real.sqrt 2 * Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) *
              (B j * (2 : ℝ) ^ ((j : ℝ) / 2) * A j * sigma Y μ 1)
              = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) *
                  (Real.sqrt (1 + rhoCoeff X μ (2 ^ pj)) * A j) * (B j * sigma Y μ 1) := by
                  rw [← hpow2]; ring
          _ ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * (B j * sigma Y μ 1) := h2
          _ = B j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 := by ring
      have hterm2 : 2 * sigma Y μ (2 ^ pj) ≤
          (2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) * B j *
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 := by
        have hpj_r : (pj : ℝ) ≤ (1 - ε₁) * (j : ℝ) := Nat.floor_le (by positivity)
        have hpow_pj : (2 : ℝ) ^ ((pj : ℝ) / 2) ≤
            (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2)) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        have h1 := mul_le_mul (mul_le_mul (hB_mono hpj_le) hpow_pj (by positivity) hnn_B)
          (hA_mono (hpj_le.trans (Nat.le_succ j)))
          (le_trans zero_le_one (hA_ge1 pj)) (by positivity)
        have h2 := (mul_le_mul_of_nonneg_left (ihj pj (Nat.lt_succ_of_le hpj_le))
          (by norm_num : (0 : ℝ) ≤ 2)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hnn_s)
            (by norm_num : (0 : ℝ) ≤ 2))
        linarith [h2, show 2 * (B j * ((2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2)) *
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2)) * A (j + 1) * sigma Y μ 1) =
          (2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) * B j *
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 by ring]
      have hB_succ : B (j + 1) = B j * (1 + 2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) := by
        dsimp only [B]; rw [Finset.prod_range_succ]
      have h1 := mul_le_mul_of_nonneg_left (ihj j (Nat.lt_succ_self j))
        (Real.sqrt_nonneg (2 * (1 + rhoCoeff X μ (2 ^ pj))))
      linarith [hstep,
        show B (j + 1) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 =
          B j * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 +
            (2 * (2 : ℝ) ^ (-((j : ℝ) * ε₁ / 2))) * B j *
              (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) * A (j + 1) * sigma Y μ 1 by
          rw [hB_succ]; ring]

/-- Peligrad's upper variance bound applied uniformly over any stationary centered $L^2$
process $Y$ whose $\rho$-mixing coefficients are dominated by $\rho_X$. -/
lemma uniform_peligrad_upper_of_rho_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε₁ : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ < 1) :
    ∃ c₁_pel : ℝ, 0 < c₁_pel ∧ ∀ (Y : ℤ → Ω → ℝ),
      (∀ t : ℤ, Measurable (Y t)) →
      IsStationaryIntLaw (μ.map fun ω t ↦ Y t ω) →
      (∫ ω, Y 0 ω ∂μ = 0) →
      MemLp (Y 0) 2 μ →
      (∀ k : ℕ, rhoCoeff Y μ k ≤ rhoCoeff X μ k) →
      ∀ p : ℕ, 1 ≤ p →
        sigma Y μ p ^ 2 ≤
          (p : ℝ) * c₁_pel * (∫ ω, Y 0 ω ^ 2 ∂μ) *
            Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))),
              rhoCoeff X μ (2 ^ i)) / (1 - ε₁)) := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  let k₀_p : ℕ := ⌈1 / (1 - ε₁)⌉₊
  let C_abel : ℝ := Real.exp ((1 / 2) * ((k₀_p : ℝ) + 1 / (1 - ε₁)))
  let C_up0 : ℝ := Real.exp (2 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))))
  let C_bin : ℝ := Real.sqrt 2 / (Real.sqrt 2 - 1)
  let c₁_pel : ℝ := (C_bin * (C_up0 * C_abel)) ^ 2
  have hc₁_pel_pos : 0 < c₁_pel := by
    have : 0 < Real.sqrt 2 - 1 := by linarith
    dsimp only [c₁_pel, C_bin, C_up0, C_abel]; positivity
  have hk₀_fl : 1 ≤ intPart ((1 - ε₁) * (k₀_p : ℝ)) := by
    rw [intPart_def, Nat.le_floor_iff (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / (1 - ε₁))) h1m₁.le
    rw [mul_div_cancel₀ _ h1m₁.ne'] at h1; exact_mod_cast h1
  have hA_bound : ∀ j : ℕ,
      Real.exp ((1 / 2) * ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ)))) ≤
      C_abel * Real.exp ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
        rhoCoeff X μ (2 ^ i)) / (2 * (1 - ε₁))) := by
    intro j
    dsimp only [C_abel]; rw [← Real.exp_add, Real.exp_le_exp]
    have hsum_le : ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
        (k₀_p : ℝ) + 1 / (1 - ε₁) +
          (1 / (1 - ε₁)) * ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
            rhoCoeff X μ (2 ^ i) := by
      by_cases hjk : j ≤ k₀_p
      · have h1 : ∑ m ∈ Finset.range j, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
            (k₀_p : ℝ) :=
          ((Finset.sum_le_sum fun m _ ↦ rhoCoeff_le_one X μ _).trans_eq (by simp)).trans
            (Nat.cast_le.mpr hjk)
        have h2 : 0 ≤ 1 / (1 - ε₁) + (1 / (1 - ε₁)) *
            ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i) := by
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ)))) ↦
            rhoCoeff_nonneg X μ (2 ^ i)
          positivity
        linarith
      · have hk₀_lt : k₀_p < j := Nat.lt_of_not_ge hjk
        have hrange_eq : Finset.range j = Finset.range k₀_p ∪ Finset.Icc k₀_p (j - 1) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        rw [hrange_eq, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega)]
        have hhead : ∑ m ∈ Finset.range k₀_p, rhoCoeff X μ (2 ^ intPart ((1 - ε₁) * (m : ℝ))) ≤
            (k₀_p : ℝ) :=
          (Finset.sum_le_sum fun m _ ↦ rhoCoeff_le_one X μ _).trans_eq (by simp)
        have htail := abel_dyadic_rho_sum_le_clt X μ hε₁1 hk₀_fl hk₀_lt.le
        linarith [show (1 / (1 - ε₁)) * (1 + ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
          rhoCoeff X μ (2 ^ i)) = 1 / (1 - ε₁) + (1 / (1 - ε₁)) *
          ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i) by ring]
    linarith [show (1 / 2) * ((k₀_p : ℝ) + 1 / (1 - ε₁)) +
      (∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (2 * (1 - ε₁)) =
      (1 / 2) * ((k₀_p : ℝ) + 1 / (1 - ε₁) +
        (1 / (1 - ε₁)) * ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))),
          rhoCoeff X μ (2 ^ i)) by field_simp [h1m₁.ne']]
  have hB_le_C : ∀ j : ℕ,
      ∏ m ∈ Finset.range j, (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) ≤ C_up0 := by
    intro j
    have hq_lt1 : (2 : ℝ) ^ (-(ε₁ / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1mq : 0 < 1 - (2 : ℝ) ^ (-(ε₁ / 2)) := by linarith
    have hprod_le : ∏ m ∈ Finset.range j, (1 + 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) ≤
        Real.exp (∑ m ∈ Finset.range j, 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2))) :=
      (finset_prod_le_prod_clt (Finset.range j) (fun _ _ ↦ by positivity)
        (fun m _ ↦ (Real.add_one_le_exp _).trans_eq' (add_comm _ _))).trans_eq
        (Real.exp_sum _ _).symm
    have hrew : ∀ m : ℕ, 2 * (2 : ℝ) ^ (-((m : ℝ) * ε₁ / 2)) =
        2 * ((2 : ℝ) ^ (-(ε₁ / 2))) ^ m := fun m ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 2; ring
    have hsum_le : ∑ m ∈ Finset.range j, ((2 : ℝ) ^ (-(ε₁ / 2))) ^ m ≤
        1 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))) := by
      rw [geom_sum_eq hq_lt1.ne, show (((2 : ℝ) ^ (-(ε₁ / 2))) ^ j - 1) /
        ((2 : ℝ) ^ (-(ε₁ / 2)) - 1) = (1 - ((2 : ℝ) ^ (-(ε₁ / 2))) ^ j) /
        (1 - (2 : ℝ) ^ (-(ε₁ / 2))) by rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ε₁ / 2))) j]) h1mq.le
    refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
    simp_rw [hrew, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq (by ring)
  refine ⟨c₁_pel, hc₁_pel_pos, fun Y hY_meas hY_stat hY_mean hY_mem2 hY_rho p hp ↦ ?_⟩
  rw [expect_sq_eq_sq_sigma_one_of_stat hY_meas hY_stat hY_mean hY_mem2]
  set r : ℕ := intPart (log2 (p : ℝ))
  let E : ℕ → ℝ := fun j ↦ Real.exp
    ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (j : ℝ))), rhoCoeff X μ (2 ^ i)) / (2 * (1 - ε₁)))
  have hE_mono : Monotone E := fun j₁ j₂ hj ↦ Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) h1m₁.le)))
      fun _ _ _ ↦ rhoCoeff_nonneg X μ _) (by positivity))
  have hdyad_bound : ∀ j : ℕ,
      sigma Y μ (2 ^ j) ≤ (C_up0 * C_abel) * (2 : ℝ) ^ ((j : ℝ) / 2) * E j * sigma Y μ 1 := by
    intro j
    have hd := dyadic_peligrad_rec_clt hY_meas hY_stat hY_mem2 hY_rho hε₁0 hε₁1 j
    have h1 := mul_le_mul_of_nonneg_right (hB_le_C j)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2))
    have h2 := mul_le_mul h1 (hA_bound j) (Real.exp_pos _).le (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (sigma_nonneg Y μ 1)
    linarith [hd, show C_up0 * (2 : ℝ) ^ ((j : ℝ) / 2) * (C_abel * E j) * sigma Y μ 1 =
      (C_up0 * C_abel) * (2 : ℝ) ^ ((j : ℝ) / 2) * E j * sigma Y μ 1 by ring]
  have hsum_dyad : sigma Y μ p ≤
      C_bin * (C_up0 * C_abel) * (2 : ℝ) ^ ((r : ℝ) / 2) * E r * sigma Y μ 1 := by
    have hbin :=
      sigma_le_sum_dyadic_of_stat hY_meas hY_stat hY_mem2 r p (lt_two_pow_intPart_log2_succ hp)
    have hterm_le : ∀ j ∈ Finset.range (r + 1),
        sigma Y μ (2 ^ j) ≤ (C_up0 * C_abel) * E r * sigma Y μ 1 * (Real.sqrt 2) ^ j := by
      intro j hj
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := mul_le_mul_of_nonneg_left (hE_mono hj_le)
        (mul_nonneg (mul_nonneg (Real.exp_pos (2 / (1 - (2 : ℝ) ^ (-(ε₁ / 2))))).le
          (Real.exp_pos ((1 / 2) * ((k₀_p : ℝ) + 1 / (1 - ε₁)))).le)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((j : ℝ) / 2)))
      have h2 := mul_le_mul_of_nonneg_right h1 (sigma_nonneg Y μ 1)
      have hpow_eq : (2 : ℝ) ^ ((j : ℝ) / 2) = (Real.sqrt 2) ^ j := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      linarith [hdyad_bound j, show (C_up0 * C_abel) * (2 : ℝ) ^ ((j : ℝ) / 2) * E r * sigma Y μ 1 =
        (C_up0 * C_abel) * E r * sigma Y μ 1 * (Real.sqrt 2) ^ j by rw [hpow_eq]; ring]
    have hgeom_sqrt : ∑ j ∈ Finset.range (r + 1), (Real.sqrt 2) ^ j ≤
        C_bin * (2 : ℝ) ^ ((r : ℝ) / 2) := by
      rw [geom_sum_eq hsqrt2_gt1.ne']
      have hden_pos : 0 < Real.sqrt 2 - 1 := by linarith
      have hpow_r1 : (Real.sqrt 2) ^ (r + 1) = Real.sqrt 2 * (2 : ℝ) ^ ((r : ℝ) / 2) := by
        rw [pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      rw [div_le_iff₀ hden_pos]; dsimp only [C_bin]
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hden_pos.ne', hpow_r1]; linarith
    have hpref_nn : 0 ≤ (C_up0 * C_abel) * E r * sigma Y μ 1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (Real.exp_nonneg _)) (sigma_nonneg Y μ 1)
    calc
      sigma Y μ p ≤ ∑ j ∈ Finset.range (r + 1), sigma Y μ (2 ^ j) := hbin
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            ((C_up0 * C_abel) * E r * sigma Y μ 1 * (Real.sqrt 2) ^ j) :=
            Finset.sum_le_sum hterm_le
      _ = ((C_up0 * C_abel) * E r * sigma Y μ 1) *
            ∑ j ∈ Finset.range (r + 1), (Real.sqrt 2) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_up0 * C_abel) * E r * sigma Y μ 1) * (C_bin * (2 : ℝ) ^ ((r : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hgeom_sqrt hpref_nn
      _ = C_bin * (C_up0 * C_abel) * (2 : ℝ) ^ ((r : ℝ) / 2) * E r * sigma Y μ 1 := by ring
  have h2r_le : (2 : ℝ) ^ (r : ℝ) ≤ (p : ℝ) := by
    have h2r_nat : ((2 ^ r : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast two_pow_intPart_log2_le hp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using h2r_nat
  have hEr_le : E r ^ 2 ≤ Real.exp
      ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (1 - ε₁)) := by
    dsimp only [E]; rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hfl_le : intPart ((1 - ε₁) * (r : ℝ)) ≤ intPart ((1 - ε₁) * log2 (p : ℝ)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Nat.floor_le (log2_nonneg (Nat.one_le_cast.mpr hp))) h1m₁.le)
    have hsum_le : ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i) ≤
        ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))), rhoCoeff X μ (2 ^ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_le)
        fun _ _ _ ↦ rhoCoeff_nonneg X μ _
    have h1 : (2 : ℝ) * ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))),
        rhoCoeff X μ (2 ^ i)) / (2 * (1 - ε₁))) =
        (∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * (r : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₁) := by field_simp [h1m₁.ne']
    push_cast; rw [h1]; exact div_le_div_of_nonneg_right hsum_le h1m₁.le
  have h2r_sq : ((2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsq1 : sigma Y μ p ^ 2 ≤ c₁_pel * (2 : ℝ) ^ (r : ℝ) * E r ^ 2 * sigma Y μ 1 ^ 2 := by
    have h0 := pow_le_pow_left₀ (sigma_nonneg Y μ p) hsum_dyad 2
    simp only [mul_pow, h2r_sq] at h0
    linarith [show C_bin ^ 2 * (C_up0 ^ 2 * C_abel ^ 2) * (2 : ℝ) ^ (r : ℝ) * E r ^ 2 *
      sigma Y μ 1 ^ 2 = c₁_pel * (2 : ℝ) ^ (r : ℝ) * E r ^ 2 * sigma Y μ 1 ^ 2 by
      dsimp only [c₁_pel]; ring]
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h2r_le hc₁_pel_pos.le) hEr_le
    (sq_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (sigma Y μ 1))
  linarith [hsq1, show c₁_pel * (p : ℝ) * Real.exp
    ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))), rhoCoeff X μ (2 ^ i)) /
      (1 - ε₁)) * sigma Y μ 1 ^ 2 =
    (p : ℝ) * c₁_pel * sigma Y μ 1 ^ 2 * Real.exp
      ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (p : ℝ))), rhoCoeff X μ (2 ^ i)) /
        (1 - ε₁)) by ring]

lemma overlineH_mul_const_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (hε₁1 : ε₁ < 1)
    {K : ℕ} (hK : 1 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    overlineH X μ c₁ ε₁ (m * K) ≤
      Real.exp (((⌈(1 - ε₁) * log2 (K : ℝ)⌉₊ + 2 : ℕ) : ℝ) / (1 - ε₁)) *
        overlineH X μ c₁ ε₁ m := by
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  let M_K : ℕ := ⌈(1 - ε₁) * log2 (K : ℝ)⌉₊ + 2
  rw [overlineH_def, overlineH_def]
  set u : ℕ := intPart ((1 - ε₁) * log2 (m : ℝ))
  set v : ℕ := intPart ((1 - ε₁) * log2 ((m * K : ℕ) : ℝ))
  have hv_le : v ≤ u + M_K := by
    have hlog_mul : log2 ((m * K : ℕ) : ℝ) = log2 (m : ℝ) + log2 (K : ℝ) := by
      rw [log2_def, log2_def, log2_def, Real.logb, Real.logb, Real.logb, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)), add_div]
    have h1 : (1 - ε₁) * log2 ((m * K : ℕ) : ℝ) < ((u + M_K : ℕ) : ℝ) := by
      have hfl_u : (1 - ε₁) * log2 (m : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
      have hceil_K := Nat.le_ceil ((1 - ε₁) * log2 (K : ℝ))
      rw [hlog_mul]; dsimp only [M_K]; push_cast; nlinarith
    have hfl_v : (v : ℝ) ≤ (1 - ε₁) * log2 ((m * K : ℕ) : ℝ) :=
      Nat.floor_le (mul_nonneg h1m₁.le
        (log2_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (by positivity)))))
    have hv_lt : v < u + M_K := by exact_mod_cast (hfl_v.trans_lt h1)
    omega
  have hsub : Finset.Icc 1 v ⊆ Finset.Icc 1 u ∪ Finset.Icc (u + 1) (u + M_K) := fun i hi ↦ by
    simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢; omega
  have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) (u + M_K)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_le : ∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i) ≤
      (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) + (M_K : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
    rw [Finset.sum_union hdisj] at h1
    have htail : ∑ i ∈ Finset.Icc (u + 1) (u + M_K), rhoCoeff X μ (2 ^ i) ≤ (M_K : ℝ) := by
      have hle1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.Icc (u + 1) (u + M_K)) ↦
        rhoCoeff_le_one X μ (2 ^ i)
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hle1
      have hcard : ((u + M_K + 1 - (u + 1) : ℕ) : ℝ) ≤ (M_K : ℝ) := by
        exact_mod_cast (by omega : u + M_K + 1 - (u + 1) ≤ M_K)
      linarith
    linarith
  have hdiv_le : (∑ i ∈ Finset.Icc 1 v, rhoCoeff X μ (2 ^ i)) / (1 - ε₁) ≤
      (M_K : ℝ) / (1 - ε₁) + (∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁) := by
    rw [← add_div, add_comm (M_K : ℝ)]; exact div_le_div_of_nonneg_right hsum_le h1m₁.le
  have hexp := Real.exp_le_exp.mpr hdiv_le
  rw [Real.exp_add] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg hc₁.le hX.expect_sq_pos.le)
  linarith [show c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * (Real.exp ((M_K : ℝ) / (1 - ε₁)) *
    Real.exp ((∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁))) =
    Real.exp ((M_K : ℝ) / (1 - ε₁)) * (c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) *
      Real.exp ((∑ i ∈ Finset.Icc 1 u, rhoCoeff X μ (2 ^ i)) / (1 - ε₁))) by ring]

end UniformPeligradUpper

end Papers.arxiv_2609_04638
