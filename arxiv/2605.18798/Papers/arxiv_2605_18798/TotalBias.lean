module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18798.FiniteSampleBias
public import Papers.arxiv_2605_18798.TruncationBias

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Total Estimation Bias, Asymptotic Unbiasedness, and Extrapolation Regimes

This module formalizes Section 4 (`Total Estimation Bias`, lines 618–653, and cutoff-tradeoff
properties at lines 556–559) of Miyagawa and Ebihara, *Accurate Evaluation of Quickest Changepoint
Detectors via Non-parametric Survival Analysis* (`arXiv:2605.18798v1`), proved under standard Lean
axioms.

## Main declarations

- `kmArlTotalBias_bounds`, `kmAddTotalBias_bounds`: total estimation bias bounds combining the
  finite-sample and truncation bias bounds for arbitrary `0 ≤ a` (`0 ≤ b`).
- `kmArlTruncationBias_mono`, `kmAddTruncationBias_mono`,
  `kmArlFiniteSampleBound_mono`: monotonicity tradeoff in the truncation horizon `a`
  (`_main.tex:558-559`).
- `arlSurvival_eq_zero_of_cdfUpperEdge_le`, `kmArlTruncationBias_cdfUpperEdge_eq_zero`,
  `kmArlTotalBias_bounds_at_cdfUpperEdge`, `addSurvival_eq_zero_of_cdfUpperEdge_le`,
  `kmAddTruncationBias_cdfUpperEdge_eq_zero`, `kmAddTotalBias_bounds_at_cdfUpperEdge`: vanishing
  of the truncation bias at $a = t_F = \mathrm{cdfUpperEdge}(\mu_F)$ and resulting total-bias
  bounds.
- `cdfUpperEdge_min_le_left`, `cdfUpperEdge_min_le_right`,
  `not_cdfUpperEdge_lt_cdfUpperEdge_min`, `cdfUpperEdge_min_eq_min`,
  `measure_singleton_cdfUpperEdge_eq_zero_of_cdf_lt_one`: exact identity
  $t_H = \min(t_F, t_G)$ (showing $t_F < t_H$ in `_main.tex:645` never holds when $t_F$ is
  finite) and zero boundary mass $\mu_F(\{t_F\}) = 0$ under $t_F < t_G$ with continuous $H$.
- `abs_kmArlFiniteSampleBias_le_of_lt_cdfUpperEdge_min`,
  `abs_kmAddFiniteSampleBias_le_of_lt_cdfUpperEdge_min`: exponential decay $O(H(a)^{N-1})$ for
  any horizon $0 \le a < t_H$ (`_main.tex:556`).
- `kmArlTotalBias_tendsto_zero_of_cdf_censor_lt_one`,
  `kmArlTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor`,
  `kmAddTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor`: repaired asymptotic unbiasedness at
  $a = t_F$ when $t_F < t_G$ (or $G(t_F) < 1$) and $H$ is continuous.
- `kmArlTotalBias_bounds_split_at_cdfUpperEdge_min`,
  `tendsto_extrapolation_split_zero_Ico`: splitting $[0, t_F]$ into $[0, t_H) \cup [t_H, t_F]$
  isolates the $N$-independent extrapolation terms when $t_H < t_F$ (`_main.tex:646-652`).

## Source correspondence

- `_main.tex` (Section 4, lines 556–559 and 618–653),
  `arXiv:2605.18798v1`.

## Formalization Notes

- `_main.tex:645-652` (`arXiv:2605.18798v1`): the asymptotic
  unbiasedness dichotomy is stated in terms of $t_F < t_H$ vs. $t_F \ge t_H$ where
  $t_H = \inf\{t \ge 0 \mid H^{\mathrm{ARL}}(t) = 1\}$. Because
  $F^{\mathrm{ARL}} \le H^{\mathrm{ARL}}$ (under independence $t_H = \min(t_F, t_G)$), $t_F < t_H$
  is impossible whenever $t_F$ is finite (`not_cdfUpperEdge_lt_cdfUpperEdge_min`), while
  $t_F < t_G$ yields $t_F = t_H$, where $\mathcal{B} \to 0$ as $N \to \infty$ (with exponential
  decay on $[0, a]$ for any $a < t_H$). Concrete counterexample and witness theorems are formalized
  in `Witnesses.lean` and logged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Private Integral and Measure Helpers -/

section Helpers

private lemma isProbabilityMeasure_map_min (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] :
    IsProbabilityMeasure ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr
    inferInstance

private lemma preChange_map_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ : AEMeasurable τ (preChangeCond P ν)) :
    IsProbabilityMeasure ((preChangeCond P ν).map τ) := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  exact (Measure.isProbabilityMeasure_map_iff hτ).mpr hprob

private lemma postChange_map_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτm : Measurable τ)
    (hνm : Measurable ν) (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0) :
    IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP
  exact (Measure.isProbabilityMeasure_map_iff (measurable_detectionDelay hτm hνm).aemeasurable).mpr
    hprob

private lemma postChangeDelay_map_Iio_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτm : Measurable τ) (hνm : Measurable ν) :
    ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) (Set.Iio 0) = 0 := by
  have hΔ_meas := measurable_detectionDelay hτm hνm
  have hΔ_nn : ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ detectionDelay τ ν ω := by
    rw [postChangeDelayCond_def]
    exact ae_cond_of_forall_mem
      ((measurableSet_lt hνm measurable_const).inter (measurableSet_le measurable_const hΔ_meas))
      fun _ h ↦ h.2
  rw [Measure.map_apply hΔ_meas measurableSet_Iio]
  exact measure_mono_null (fun _ h ↦ not_le_of_gt h) (ae_iff.mp hΔ_nn)

private lemma prob_measureReal_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Set ℝ) :
    μ.real s ≤ 1 := by
  simpa [Measure.real_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := s))

private lemma integrableOn_id_mul_cdf_Icc (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    IntegrableOn
      (fun t ↦ t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m)
      (Set.Icc 0 a) μF := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := isProbabilityMeasure_map_min μF μG
  refine IntegrableOn.of_bound (measure_lt_top μF _)
    (((measurable_id.mul (ProbabilityTheory.monotone_cdf μG).measurable).mul
      ((ProbabilityTheory.monotone_cdf μH).measurable.pow_const m)).aestronglyMeasurable.restrict)
    (a * ProbabilityTheory.cdf μH a ^ m) ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
  have hG_nn := ProbabilityTheory.cdf_nonneg μG t
  have hH_nn := ProbabilityTheory.cdf_nonneg μH t
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.1 hG_nn) (pow_nonneg hH_nn m))]
  have hH_le : ProbabilityTheory.cdf μH t ^ m ≤ ProbabilityTheory.cdf μH a ^ m :=
    pow_le_pow_left₀ hH_nn (ProbabilityTheory.monotone_cdf μH ht.2) m
  calc t * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ m
      ≤ a * 1 * ProbabilityTheory.cdf μH a ^ m :=
        mul_le_mul (mul_le_mul ht.2 (ProbabilityTheory.cdf_le_one μG t) hG_nn ha) hH_le
          (pow_nonneg hH_nn m) (mul_nonneg ha zero_le_one)
    _ = a * ProbabilityTheory.cdf μH a ^ m := by ring

private lemma integrableOn_const_mul_cdf_Icc (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] {c a : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    IntegrableOn
      (fun t ↦ c * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m)
      (Set.Icc 0 a) μF := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := isProbabilityMeasure_map_min μF μG
  refine IntegrableOn.of_bound (measure_lt_top μF _)
    (((measurable_const.mul (ProbabilityTheory.monotone_cdf μG).measurable).mul
      ((ProbabilityTheory.monotone_cdf μH).measurable.pow_const m)).aestronglyMeasurable.restrict)
    (c * ProbabilityTheory.cdf μH a ^ m) ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
  have hG_nn := ProbabilityTheory.cdf_nonneg μG t
  have hH_nn := ProbabilityTheory.cdf_nonneg μH t
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc hG_nn) (pow_nonneg hH_nn m))]
  have hH_le : ProbabilityTheory.cdf μH t ^ m ≤ ProbabilityTheory.cdf μH a ^ m :=
    pow_le_pow_left₀ hH_nn (ProbabilityTheory.monotone_cdf μH ht.2) m
  calc c * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ m
      ≤ c * 1 * ProbabilityTheory.cdf μH a ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left (ProbabilityTheory.cdf_le_one μG t) hc) hH_le
          (pow_nonneg hH_nn m) (mul_nonneg hc zero_le_one)
    _ = c * ProbabilityTheory.cdf μH a ^ m := by ring

private lemma setIntegral_id_mul_cdf_Icc_le (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∫ t in Set.Icc 0 a,
      t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m ∂μF ≤
      ∫ t in Set.Icc 0 a,
        a * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m ∂μF := by
  refine setIntegral_mono_on (integrableOn_id_mul_cdf_Icc μF μG a ha m)
    (integrableOn_const_mul_cdf_Icc μF μG ha m) measurableSet_Icc fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht.2 (ProbabilityTheory.cdf_nonneg μG t))
    (pow_nonneg (ProbabilityTheory.cdf_nonneg _ t) m)

private lemma setIntegral_const_mul_cdf_Icc_le (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∫ t in Set.Icc 0 a,
      a * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m ∂μF ≤
      a * ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) a ^ m := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := isProbabilityMeasure_map_min μF μG
  calc ∫ t in Set.Icc 0 a,
        a * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ m ∂μF
      ≤ ∫ _ in Set.Icc 0 a, a * ProbabilityTheory.cdf μH a ^ m ∂μF := by
        refine setIntegral_mono_on (integrableOn_const_mul_cdf_Icc μF μG ha m)
          (integrable_const _).integrableOn measurableSet_Icc fun t ht ↦ ?_
        have hH_le : ProbabilityTheory.cdf μH t ^ m ≤ ProbabilityTheory.cdf μH a ^ m :=
          pow_le_pow_left₀ (ProbabilityTheory.cdf_nonneg μH t)
            (ProbabilityTheory.monotone_cdf μH ht.2) m
        calc a * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ m
            ≤ a * 1 * ProbabilityTheory.cdf μH a ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ProbabilityTheory.cdf_le_one μG t) ha) hH_le
                (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) m) (mul_nonneg ha zero_le_one)
          _ = a * ProbabilityTheory.cdf μH a ^ m := by ring
    _ = μF.real (Set.Icc 0 a) * (a * ProbabilityTheory.cdf μH a ^ m) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * (a * ProbabilityTheory.cdf μH a ^ m) :=
        mul_le_mul_of_nonneg_right (prob_measureReal_le_one μF _)
          (mul_nonneg ha (pow_nonneg (ProbabilityTheory.cdf_nonneg μH a) m))
    _ = a * ProbabilityTheory.cdf μH a ^ m := one_mul _

end Helpers

/-! ### Total Estimation Bias Bounds, Cutoff Tradeoff, and Vanishing Truncation Bias -/

section TotalBiasBounds

/-- **Total Estimation Bias Bounds for KM-ARL (`_main.tex:622-631`)**: for every `0 ≤ a`,
$-\int_{[0, a]} t\,G(t)\,H(t)^{N-1}\,\mathrm{d}F(t) - \int_a^\infty S^{\mathrm{ARL}}(t)\,\mathrm{d}t
\le \mathcal{B}(\hat{\mu}_T^{\mathrm{(KM)}}(a)) \le
\int_{[0, a]} a\,G(t)\,H(t)^{N-1}\,\mathrm{d}F(t) - \int_a^\infty S^{\mathrm{ARL}}(t)\,\mathrm{d}t$.
-/
theorem kmArlTotalBias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    (-∫ t in Set.Icc 0 a, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ)) -
        ∫ t in Set.Ioi a, arlSurvival P τ ν t ≤
      kmArlTotalBias P τ_s C_s τ ν a ∧
    kmArlTotalBias P τ_s C_s τ ν a ≤
      (∫ t in Set.Icc 0 a, a * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ)) -
        ∫ t in Set.Ioi a, arlSurvival P τ ν t := by
  have hfs := kmArlFiniteSampleBias_bounds hP hτ hτ_nn hindep hτ_law hC_law hτC hH ha
  have htr := kmArlTruncationBias_eq_neg_tail_integral hP hτ_nn hint ha
  rw [kmArlTotalBias_eq_add, htr]
  exact ⟨by linarith [hfs.1], by linarith [hfs.2]⟩

/-- **Total Estimation Bias Bounds for KM-ADD (`_main.tex:619`)**: total bias bounds combining
Theorem 4.2 with the negative tail-integral truncation bias identity. -/
theorem kmAddTotalBias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {b : ℝ} (hb : 0 ≤ b) :
    (-∫ t in Set.Icc 0 b, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν))) -
        ∫ t in Set.Ioi b, addSurvival P τ ν t ≤
      kmAddTotalBias P Δτ_s C_s τ ν b ∧
    kmAddTotalBias P Δτ_s C_s τ ν b ≤
      (∫ t in Set.Icc 0 b, b * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν))) -
        ∫ t in Set.Ioi b, addSurvival P τ ν t := by
  have hfs := kmAddFiniteSampleBias_bounds hτm hνm hP hindep hΔ_law hC_law hΔC hH hb
  have htr := kmAddTruncationBias_eq_neg_tail_integral hP hτm hνm hint hb
  rw [kmAddTotalBias_eq_add, htr]
  exact ⟨by linarith [hfs.1], by linarith [hfs.2]⟩

/-- **Cutoff tradeoff (`_main.tex:558-559`)**: the nonpositive KM-ARL truncation bias increases
monotonically as the horizon `a` increases. -/
theorem kmArlTruncationBias_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) :
    kmArlTruncationBias P τ ν a₁ ≤ kmArlTruncationBias P τ ν a₂ := by
  rw [kmArlTruncationBias_def, kmArlTruncationBias_def, kmArlTarget_def, kmArlTarget_def]
  exact sub_le_sub_right (ProbabilityTheory.monotone_rmst _ ha) _

/-- **Cutoff tradeoff (`_main.tex:558-559`)**: the nonpositive KM-ADD truncation bias increases
monotonically as the horizon `b` increases. -/
theorem kmAddTruncationBias_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : Ω → ℝ)
    (ν : Ω → WithTop ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    kmAddTruncationBias P τ ν b₁ ≤ kmAddTruncationBias P τ ν b₂ := by
  rw [kmAddTruncationBias_def, kmAddTruncationBias_def, kmAddTarget_def, kmAddTarget_def]
  exact sub_le_sub_right (ProbabilityTheory.monotone_rmst _ hb) _

/-- **Cutoff tradeoff (`_main.tex:558`)**: the finite-sample upper-bound integral in Theorem 4.1
grows monotonically with the truncation horizon `a`. -/
theorem kmArlFiniteSampleBound_mono (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (m : ℕ) :
    ∫ t in Set.Icc 0 a₁,
      a₁ * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m ∂μF ≤
    ∫ t in Set.Icc 0 a₂,
      a₂ * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m ∂μF := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have ha₂ : 0 ≤ a₂ := ha₁.trans ha
  have h1 : ∫ t in Set.Icc 0 a₁,
      a₁ * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ m ∂μF ≤
      ∫ t in Set.Icc 0 a₁,
        a₂ * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ m ∂μF := by
    refine setIntegral_mono_on (integrableOn_const_mul_cdf_Icc μF μG ha₁ m)
      (integrableOn_const_mul_cdf_Icc μF μG ha₂ m) measurableSet_Icc fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (ProbabilityTheory.cdf_nonneg μG t))
      (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) m)
  refine h1.trans (setIntegral_mono_set (integrableOn_const_mul_cdf_Icc μF μG ha₂ m) ?_
    (Eventually.of_forall (Set.Icc_subset_Icc_right ha)))
  exact ae_of_all _ fun t ↦ mul_nonneg (mul_nonneg ha₂ (ProbabilityTheory.cdf_nonneg μG t))
    (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) m)

/-- For `t ≥ cdfUpperEdge ((preChangeCond P ν).map τ)`, `arlSurvival P τ ν t = 0`. -/
theorem arlSurvival_eq_zero_of_cdfUpperEdge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ : AEMeasurable τ (preChangeCond P ν))
    (hbdd : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty)
    {t : ℝ} (ht : cdfUpperEdge ((preChangeCond P ν).map τ) ≤ t) :
    arlSurvival P τ ν t = 0 := by
  have _ := preChange_map_isProbabilityMeasure hP hτ
  have h1 : ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1 :=
    le_antisymm (ProbabilityTheory.cdf_le_one _ t)
      ((cdf_cdfUpperEdge_eq_one hbdd).symm.trans_le (ProbabilityTheory.monotone_cdf _ ht))
  rw [arlSurvival_def, ProbabilityTheory.survivalFun_def, h1, sub_self]

/-- At $a = t_F = \mathrm{cdfUpperEdge}((P(\cdot \mid \nu = \infty)).\mathrm{map}\,\tau)$, the
KM-ARL truncation bias vanishes (`_main.tex:636`). -/
theorem kmArlTruncationBias_cdfUpperEdge_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ : AEMeasurable τ (preChangeCond P ν)) (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω)
    (hint : Integrable τ (preChangeCond P ν))
    (hbdd : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty) :
    kmArlTruncationBias P τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)) = 0 := by
  have _ := preChange_map_isProbabilityMeasure hP hτ
  have h0 : ((preChangeCond P ν).map τ) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hτ measurableSet_Iio]
    exact measure_mono_null (fun _ h ↦ not_le_of_gt h) (ae_iff.mp hτ_nn)
  have htF_nn : 0 ≤ cdfUpperEdge ((preChangeCond P ν).map τ) :=
    cdfUpperEdge_nonneg_of_measure_Iio_eq_zero h0
  rw [kmArlTruncationBias_eq_neg_tail_integral hP hτ_nn hint htF_nn]
  have hz : ∫ t in Set.Ioi (cdfUpperEdge ((preChangeCond P ν).map τ)), arlSurvival P τ ν t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      arlSurvival_eq_zero_of_cdfUpperEdge_le hP hτ hbdd (Set.mem_Ioi.mp ht).le
  rw [hz, neg_zero]

/-- **Total Bias Bounds at $a = t_F$ (`_main.tex:638-644`)**: setting
$a = t_F = \mathrm{cdfUpperEdge}((P(\cdot \mid \nu = \infty)).\mathrm{map}\,\tau)$ eliminates the
truncation bias term. -/
theorem kmArlTotalBias_bounds_at_cdfUpperEdge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hbdd : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty) :
    -∫ t in Set.Icc 0 (cdfUpperEdge ((preChangeCond P ν).map τ)),
        t * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
            (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) ≤
      kmArlTotalBias P τ_s C_s τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)) ∧
    kmArlTotalBias P τ_s C_s τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)) ≤
      ∫ t in Set.Icc 0 (cdfUpperEdge ((preChangeCond P ν).map τ)),
        cdfUpperEdge ((preChangeCond P ν).map τ) * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
            (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) := by
  have _ := preChange_map_isProbabilityMeasure hP hτ
  have h0 : ((preChangeCond P ν).map τ) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hτ measurableSet_Iio]
    exact measure_mono_null (fun _ h ↦ not_le_of_gt h) (ae_iff.mp hτ_nn)
  have htF_nn := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero h0
  rw [kmArlTotalBias_eq_add, kmArlTruncationBias_cdfUpperEdge_eq_zero hP hτ hτ_nn hint hbdd,
    add_zero]
  exact kmArlFiniteSampleBias_bounds hP hτ hτ_nn hindep hτ_law hC_law hτC hH htF_nn

/-- For `t ≥ cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))`,
`addSurvival P τ ν t = 0`. -/
theorem addSurvival_eq_zero_of_cdfUpperEdge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτm : Measurable τ)
    (hνm : Measurable ν) (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t = 1}.Nonempty)
    {t : ℝ} (ht : cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) ≤ t) :
    addSurvival P τ ν t = 0 := by
  have _ := postChange_map_isProbabilityMeasure hτm hνm hP
  have h1 : ProbabilityTheory.cdf ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t = 1 :=
    le_antisymm (ProbabilityTheory.cdf_le_one _ t)
      ((cdf_cdfUpperEdge_eq_one hbdd).symm.trans_le (ProbabilityTheory.monotone_cdf _ ht))
  rw [addSurvival_def, ProbabilityTheory.survivalFun_def, h1, sub_self]

/-- At $b = t_{F,\mathrm{ADD}}$, the KM-ADD truncation bias vanishes (`_main.tex:619`). -/
theorem kmAddTruncationBias_cdfUpperEdge_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτm : Measurable τ)
    (hνm : Measurable ν) (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t = 1}.Nonempty) :
    kmAddTruncationBias P τ ν
      (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))) = 0 := by
  have _ := postChange_map_isProbabilityMeasure hτm hνm hP
  have htF_nn := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero
    (postChangeDelay_map_Iio_zero (P := P) hτm hνm)
  rw [kmAddTruncationBias_eq_neg_tail_integral hP hτm hνm hint htF_nn]
  have hz : ∫ t in Set.Ioi (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))),
      addSurvival P τ ν t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      addSurvival_eq_zero_of_cdfUpperEdge_le hτm hνm hP hbdd (Set.mem_Ioi.mp ht).le
  rw [hz, neg_zero]

/-- **Total Bias Bounds for KM-ADD at $b = t_{F,\mathrm{ADD}}$ (`_main.tex:619`)**: setting
$b = \mathrm{cdfUpperEdge}((P(\cdot \mid \nu < \infty, \Delta\tau \ge 0)).\mathrm{map}\,
\Delta\tau)$ eliminates the KM-ADD truncation bias term. -/
theorem kmAddTotalBias_bounds_at_cdfUpperEdge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t = 1}.Nonempty) :
    -∫ t in Set.Icc 0 (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))),
        t * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
              fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) ≤
      kmAddTotalBias P Δτ_s C_s τ ν
        (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))) ∧
    kmAddTotalBias P Δτ_s C_s τ ν
        (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))) ≤
      ∫ t in Set.Icc 0 (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))),
        cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) *
          ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
              fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
  have _ := postChange_map_isProbabilityMeasure hτm hνm hP
  have hb_nn := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero
    (postChangeDelay_map_Iio_zero (P := P) hτm hνm)
  rw [kmAddTotalBias_eq_add, kmAddTruncationBias_cdfUpperEdge_eq_zero hτm hνm hP hint hbdd,
    add_zero]
  exact kmAddFiniteSampleBias_bounds hτm hνm hP hindep hΔ_law hC_law hΔC hH hb_nn

end TotalBiasBounds

/-! ### Support-Endpoint Relations, Exponential Decay, Asymptotic Unbiasedness & Splitting -/

section AsymptoticAndExtrapolation

/-- For any probability measures `μF, μG` on `ℝ`, if `{t | cdf μF t = 1}.Nonempty`, then the
upper support edge of the minimum `t_H = cdfUpperEdge ((μF.prod μG).map min)` satisfies
`t_H ≤ t_F`. -/
theorem cdfUpperEdge_min_le_left (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hbddF : {t : ℝ | ProbabilityTheory.cdf μF t = 1}.Nonempty) :
    cdfUpperEdge ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) ≤ cdfUpperEdge μF := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  rw [cdfUpperEdge_def, cdfUpperEdge_def]
  refine csInf_le_csInf (bddBelow_setOf_cdf_eq_one μH) hbddF fun t ht ↦ ?_
  change ProbabilityTheory.cdf μF t = 1 at ht
  change ProbabilityTheory.cdf μH t = 1
  rw [ProbabilityTheory.cdf_map_min_prod μF μG t, ht]
  ring

/-- Symmetric bound `t_H ≤ t_G` when `{t | cdf μG t = 1}.Nonempty`. -/
theorem cdfUpperEdge_min_le_right (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hbddG : {t : ℝ | ProbabilityTheory.cdf μG t = 1}.Nonempty) :
    cdfUpperEdge ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) ≤ cdfUpperEdge μG := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  rw [cdfUpperEdge_def, cdfUpperEdge_def]
  refine csInf_le_csInf (bddBelow_setOf_cdf_eq_one μH) hbddG fun t ht ↦ ?_
  change ProbabilityTheory.cdf μG t = 1 at ht
  change ProbabilityTheory.cdf μH t = 1
  rw [ProbabilityTheory.cdf_map_min_prod μF μG t, ht]
  ring

/-- The literal condition `t_F < t_H` in `_main.tex:645` never holds when `{t | cdf μF t = 1}` is
nonempty. -/
theorem not_cdfUpperEdge_lt_cdfUpperEdge_min (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hbddF : {t : ℝ | ProbabilityTheory.cdf μF t = 1}.Nonempty) :
    ¬ cdfUpperEdge μF < cdfUpperEdge ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  not_lt.mpr (cdfUpperEdge_min_le_left μF μG hbddF)

/-- Exact support-edge identity $t_H = \min(t_F, t_G)$ whenever both `μF` and `μG` attain CDF `1`.
-/
theorem cdfUpperEdge_min_eq_min (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hbddF : {t : ℝ | ProbabilityTheory.cdf μF t = 1}.Nonempty)
    (hbddG : {t : ℝ | ProbabilityTheory.cdf μG t = 1}.Nonempty) :
    cdfUpperEdge ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) =
      min (cdfUpperEdge μF) (cdfUpperEdge μG) := by
  refine le_antisymm
    (le_min (cdfUpperEdge_min_le_left μF μG hbddF) (cdfUpperEdge_min_le_right μF μG hbddG)) ?_
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  obtain ⟨t₀, ht₀⟩ := hbddF
  have hbddH : {t : ℝ | ProbabilityTheory.cdf μH t = 1}.Nonempty := by
    refine ⟨t₀, ?_⟩
    change ProbabilityTheory.cdf μH t₀ = 1
    rw [ProbabilityTheory.cdf_map_min_prod, ht₀]
    ring
  simp_rw [cdfUpperEdge_def]
  refine le_csInf hbddH fun t ht ↦ ?_
  change ProbabilityTheory.cdf μH t = 1 at ht
  rw [ProbabilityTheory.cdf_map_min_prod] at ht
  have hmul : (1 - ProbabilityTheory.cdf μF t) * (1 - ProbabilityTheory.cdf μG t) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with hF | hG
  · have hF1 : ProbabilityTheory.cdf μF t = 1 := by linarith
    exact (min_le_left _ _).trans (csInf_le (bddBelow_setOf_cdf_eq_one μF) hF1)
  · have hG1 : ProbabilityTheory.cdf μG t = 1 := by linarith
    exact (min_le_right _ _).trans (csInf_le (bddBelow_setOf_cdf_eq_one μG) hG1)

/-- If $H$ is continuous and $G(t_F) < 1$ (e.g., whenever $t_F < t_G$), then $\mu_F(\{t_F\}) = 0$.
-/
theorem measure_singleton_cdfUpperEdge_eq_zero_of_cdf_lt_one (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hbddF : {t : ℝ | ProbabilityTheory.cdf μF t = 1}.Nonempty)
    (hH : Continuous (ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hG : ProbabilityTheory.cdf μG (cdfUpperEdge μF) < 1) :
    μF {cdfUpperEdge μF} = 0 := by
  let tF := cdfUpperEdge μF
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := isProbabilityMeasure_map_min μF μG
  have htF_F : ProbabilityTheory.cdf μF tF = 1 := cdf_cdfUpperEdge_eq_one hbddF
  have htF_H : ProbabilityTheory.cdf μH tF = 1 := by
    rw [ProbabilityTheory.cdf_map_min_prod, htF_F]; ring
  have hc_pos : 0 < 1 - ProbabilityTheory.cdf μG tF := sub_pos.mpr hG
  have hle : ∀ t : ℝ, 0 ≤ 1 - ProbabilityTheory.cdf μF t ∧
      1 - ProbabilityTheory.cdf μF t ≤ (1 - ProbabilityTheory.cdf μH t) /
        (1 - ProbabilityTheory.cdf μG tF) := fun t ↦ by
    refine ⟨sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ t), ?_⟩
    rcases lt_or_ge t tF with hlt | hge
    · have hG_le : 1 - ProbabilityTheory.cdf μG tF ≤ 1 - ProbabilityTheory.cdf μG t :=
        sub_le_sub_left (ProbabilityTheory.monotone_cdf μG hlt.le) 1
      have hprod : (1 - ProbabilityTheory.cdf μF t) * (1 - ProbabilityTheory.cdf μG tF) ≤
          1 - ProbabilityTheory.cdf μH t := by
        calc (1 - ProbabilityTheory.cdf μF t) * (1 - ProbabilityTheory.cdf μG tF)
            ≤ (1 - ProbabilityTheory.cdf μF t) * (1 - ProbabilityTheory.cdf μG t) :=
              mul_le_mul_of_nonneg_left hG_le (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ t))
          _ = 1 - ProbabilityTheory.cdf μH t := by
              rw [ProbabilityTheory.cdf_map_min_prod]; ring
      exact (le_div_iff₀ hc_pos).mpr hprod
    · have ht1 : ProbabilityTheory.cdf μF t = 1 :=
        le_antisymm (ProbabilityTheory.cdf_le_one _ t)
          (htF_F.symm.trans_le (ProbabilityTheory.monotone_cdf μF hge))
      rw [ht1, sub_self]
      exact div_nonneg (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ t)) hc_pos.le
  have htend_rhs : Tendsto (fun t ↦ (1 - ProbabilityTheory.cdf μH t) /
      (1 - ProbabilityTheory.cdf μG tF)) (𝓝 tF) (𝓝 0) := by
    have h0 : (1 - ProbabilityTheory.cdf μH tF) / (1 - ProbabilityTheory.cdf μG tF) = 0 := by
      rw [htF_H, sub_self, zero_div]
    rw [← h0]
    exact (continuous_const.sub hH).continuousAt.div_const _
  have htend_lhs : Tendsto (fun t ↦ 1 - ProbabilityTheory.cdf μF t) (𝓝 tF) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun t ↦ (hle t).1) (fun t ↦ (hle t).2)
  have htend_F : ContinuousAt (ProbabilityTheory.cdf μF) tF := by
    rw [ContinuousAt, htF_F]
    have hlim : Tendsto (fun t : ℝ ↦ (1 : ℝ) - (1 - ProbabilityTheory.cdf μF t)) (𝓝 tF)
        (𝓝 (1 - 0)) := tendsto_const_nhds.sub htend_lhs
    simpa [sub_sub_cancel] using hlim
  exact (Measure.continuousAt_cdf_iff μF tF).mp htend_F

/-- **Exponential finite-sample bound for KM-ARL on `[0, a]` with $a < t_H$ (`_main.tex:556`)**:
for any $0 \le a < t_H$, letting $r := H^{\mathrm{ARL}}(a) < 1$, we have
$|\mathcal{B}_{\mathrm{FS}}(\hat{\mu}_T^{\mathrm{(KM)}}(a))| \le a \, r^{N - 1}$. -/
theorem abs_kmArlFiniteSampleBias_le_of_lt_cdfUpperEdge_min {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha0 : 0 ≤ a)
    (haH : a < cdfUpperEdge
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)) :
    |kmArlFiniteSampleBias P τ_s C_s τ ν a| ≤
      a * ProbabilityTheory.cdf
        ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) a ^
        (Fintype.card ι - 1) ∧
    ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) a < 1 := by
  let μF := (preChangeCond P ν).map τ
  have _ := preChange_map_isProbabilityMeasure hP hτ
  have hb := kmArlFiniteSampleBias_bounds hP hτ hτ_nn hindep hτ_law hC_law hτC hH ha0
  have h1 := (setIntegral_id_mul_cdf_Icc_le μF μG ha0 (Fintype.card ι - 1)).trans
    (setIntegral_const_mul_cdf_Icc_le μF μG ha0 (Fintype.card ι - 1))
  have h2 := setIntegral_const_mul_cdf_Icc_le μF μG ha0 (Fintype.card ι - 1)
  exact ⟨abs_le.mpr ⟨by linarith [hb.1, h1], by linarith [hb.2, h2]⟩,
    cdf_lt_one_of_lt_cdfUpperEdge haH⟩

/-- **Exponential finite-sample bound for KM-ADD on `[0, b]` with $b < t_H$**:
$|\mathcal{B}_{\mathrm{FS}}(\hat{M}_T^{\mathrm{(KM)}}(b))| \le b \, H^{\mathrm{ADD}}(b)^{N'' - 1}$.
-/
theorem abs_kmAddFiniteSampleBias_le_of_lt_cdfUpperEdge_min {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {b : ℝ} (hb0 : 0 ≤ b)
    (hbH : b < cdfUpperEdge
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)) :
    |kmAddFiniteSampleBias P Δτ_s C_s τ ν b| ≤
      b * ProbabilityTheory.cdf
        ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
          fun p : ℝ × ℝ ↦ min p.1 p.2) b ^ (Fintype.card ι - 1) ∧
    ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2) b < 1 := by
  let μF := (postChangeDelayCond P τ ν).map (detectionDelay τ ν)
  have _ := postChange_map_isProbabilityMeasure hτm hνm hP
  have hb := kmAddFiniteSampleBias_bounds hτm hνm hP hindep hΔ_law hC_law hΔC hH hb0
  have h1 := (setIntegral_id_mul_cdf_Icc_le μF μG hb0 (Fintype.card ι - 1)).trans
    (setIntegral_const_mul_cdf_Icc_le μF μG hb0 (Fintype.card ι - 1))
  have h2 := setIntegral_const_mul_cdf_Icc_le μF μG hb0 (Fintype.card ι - 1)
  exact ⟨abs_le.mpr ⟨by linarith [hb.1, h1], by linarith [hb.2, h2]⟩,
    cdf_lt_one_of_lt_cdfUpperEdge hbH⟩

/-- Repaired dominated-convergence limit for the finite-sample upper bound at $a = t_F$: whenever
$H$ is continuous and $G(t_F) < 1$ (in particular, whenever $t_F < t_G$),
$\int_{[0, t_F]} t_F\,G(t)\,H(t)^n\,\mathrm{d}\mu_F(t) \to 0$ as $n \to \infty$. -/
theorem tendsto_setIntegral_cdfUpperEdge_zero_of_cdf_censor_lt_one (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] (h0 : μF (Set.Iio 0) = 0)
    (hbddF : {t : ℝ | ProbabilityTheory.cdf μF t = 1}.Nonempty)
    (hH : Continuous (ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hG : ProbabilityTheory.cdf μG (cdfUpperEdge μF) < 1) :
    Tendsto (fun n : ℕ ↦
      ∫ t in Set.Icc 0 (cdfUpperEdge μF),
        cdfUpperEdge μF * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ n ∂μF)
      atTop (𝓝 0) := by
  let tF := cdfUpperEdge μF
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := isProbabilityMeasure_map_min μF μG
  have htF_nn : 0 ≤ tF := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero h0
  have hsingle0 : μF {tF} = 0 :=
    measure_singleton_cdfUpperEdge_eq_zero_of_cdf_lt_one μF μG hbddF hH hG
  let ν : Measure ℝ := μF.restrict (Set.Icc 0 tF)
  have _ : IsFiniteMeasure ν := inferInstance
  let F : ℕ → ℝ → ℝ := fun n t ↦
    tF * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) ν := fun n ↦
    ((measurable_const.mul (ProbabilityTheory.monotone_cdf μG).measurable).mul
      ((ProbabilityTheory.monotone_cdf μH).measurable.pow_const n)).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ t ∂ν, ‖F n t‖ ≤ tF := fun n ↦ by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hnn : 0 ≤ F n t := mul_nonneg (mul_nonneg htF_nn (ProbabilityTheory.cdf_nonneg μG t))
      (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) n)
    rw [Real.norm_of_nonneg hnn]
    calc tF * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n
        ≤ tF * 1 * 1 ^ n := mul_le_mul (mul_le_mul_of_nonneg_left
          (ProbabilityTheory.cdf_le_one μG t) htF_nn)
          (pow_le_pow_left₀ (ProbabilityTheory.cdf_nonneg μH t)
            (ProbabilityTheory.cdf_le_one μH t) n)
          (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) n) (mul_nonneg htF_nn zero_le_one)
      _ = tF := by simp
  have hae_lt : ∀ᵐ t ∂ν, t < tF := by
    have hle : ∀ᵐ t ∂ν, t ≤ tF := (ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦ ht.2
    have hne : ∀ᵐ t ∂ν, t ≠ tF := by
      rw [ae_iff]
      have hsub : {t : ℝ | ¬ t ≠ tF} = {tF} := by ext t; simp
      rw [hsub, Measure.restrict_apply (measurableSet_singleton tF)]
      exact measure_mono_null Set.inter_subset_left hsingle0
    filter_upwards [hle, hne] with t ht1 ht2
    exact lt_of_le_of_ne ht1 ht2
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 0) := by
    filter_upwards [hae_lt] with t ht_lt
    have hFt_lt : ProbabilityTheory.cdf μF t < 1 := cdf_lt_one_of_lt_cdfUpperEdge ht_lt
    have hGt_lt : ProbabilityTheory.cdf μG t < 1 :=
      (ProbabilityTheory.monotone_cdf μG ht_lt.le).trans_lt hG
    have hHt_lt : ProbabilityTheory.cdf μH t < 1 := by
      have hpos1 : 0 < 1 - ProbabilityTheory.cdf μF t := sub_pos.mpr hFt_lt
      have hpos2 : 0 < 1 - ProbabilityTheory.cdf μG t := sub_pos.mpr hGt_lt
      have hprod : 0 < 1 - ProbabilityTheory.cdf μH t := by
        rw [ProbabilityTheory.cdf_map_min_prod]
        linarith [mul_pos hpos1 hpos2]
      linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (ProbabilityTheory.cdf_nonneg μH t) hHt_lt
    simpa [F] using (tendsto_const_nhds.mul hpow :
      Tendsto (fun n ↦ (tF * ProbabilityTheory.cdf μG t) * ProbabilityTheory.cdf μH t ^ n)
        atTop (𝓝 ((tF * ProbabilityTheory.cdf μG t) * 0)))
  simpa [F, ν] using
    tendsto_integral_of_dominated_convergence (fun _ ↦ tF) hF_meas (integrable_const tF)
      h_bound hlim

/-- **Asymptotic Unbiasedness of KM-ARL (repaired `_main.tex:645`)**: if $H^{\mathrm{ARL}}$ is
continuous and $t_F < t_G$ (more generally $G^{\mathrm{ARL}}(t_F) < 1$), then for any infinite
i.i.d. sequence $(\tau_i, C_i)_{i \in \mathbb{N}}$ with $\tau_i \perp C_i$,
$\mathcal{B}(\hat{\mu}_T^{\mathrm{(KM)}}(t_F)) \to 0$ as sample size $n + 1 \to \infty$. -/
theorem kmArlTotalBias_tendsto_zero_of_cdf_censor_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hbddF : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty)
    (hG : ProbabilityTheory.cdf μG (cdfUpperEdge ((preChangeCond P ν).map τ)) < 1) :
    Tendsto (fun n : ℕ ↦
      kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_s i) (fun i : Fin (n + 1) ↦ C_s i)
        τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)))
      atTop (𝓝 0) := by
  let μF := (preChangeCond P ν).map τ
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := preChange_map_isProbabilityMeasure hP hτ
  have h0 : μF (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hτ measurableSet_Iio]
    exact measure_mono_null (fun _ h ↦ not_le_of_gt h) (ae_iff.mp hτ_nn)
  let tF := cdfUpperEdge μF
  have htF_nn := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero h0
  let B : ℕ → ℝ := fun n ↦
    ∫ t in Set.Icc 0 tF, tF * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n ∂μF
  have hB_tend : Tendsto B atTop (𝓝 0) :=
    tendsto_setIntegral_cdfUpperEdge_zero_of_cdf_censor_lt_one μF μG h0 hbddF hH hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hB_tend.neg) hB_tend
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have hb := kmArlTotalBias_bounds_at_cdfUpperEdge hP hτ hτ_nn hint
      (hindep.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin (n + 1) → ℕ)))
      (fun i ↦ hτ_law i) (fun i ↦ hC_law i) (fun i ↦ hτC i) hH hbddF
    have hlow := setIntegral_id_mul_cdf_Icc_le μF μG htF_nn (Fintype.card (Fin (n + 1)) - 1)
    have hcard : Fintype.card (Fin (n + 1)) - 1 = n := by simp
    rw [hcard] at hb hlow
    exact (neg_le_neg_iff.mpr hlow).trans hb.1
  · have hb := kmArlTotalBias_bounds_at_cdfUpperEdge hP hτ hτ_nn hint
      (hindep.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin (n + 1) → ℕ)))
      (fun i ↦ hτ_law i) (fun i ↦ hC_law i) (fun i ↦ hτC i) hH hbddF
    have hcard : Fintype.card (Fin (n + 1)) - 1 = n := by simp
    rw [hcard] at hb
    exact hb.2

/-- Corollary of `kmArlTotalBias_tendsto_zero_of_cdf_censor_lt_one` stated directly in terms of
$t_F < t_G$. -/
theorem kmArlTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hbddF : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty)
    (hlt : cdfUpperEdge ((preChangeCond P ν).map τ) < cdfUpperEdge μG) :
    Tendsto (fun n : ℕ ↦
      kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_s i) (fun i : Fin (n + 1) ↦ C_s i)
        τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)))
      atTop (𝓝 0) :=
  kmArlTotalBias_tendsto_zero_of_cdf_censor_lt_one hP hτ hτ_nn hint hindep hτ_law hC_law hτC hH
    hbddF (cdf_lt_one_of_lt_cdfUpperEdge hlt)

/-- **Asymptotic Unbiasedness of KM-ADD (repaired `_main.tex:645`, ADD counterpart)**: if
$H^{\mathrm{ADD}}$ is continuous and $t_{F,\mathrm{ADD}} < t_{G,\mathrm{ADD}}$ (or
$G^{\mathrm{ADD}}(t_{F,\mathrm{ADD}}) < 1$), then $\mathcal{B}(\hat{M}_T^{\mathrm{(KM)}}) \to 0$.
-/
theorem kmAddTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hbddF : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t = 1}.Nonempty)
    (hlt : cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) < cdfUpperEdge μG) :
    Tendsto (fun n : ℕ ↦
      kmAddTotalBias P (fun i : Fin (n + 1) ↦ Δτ_s i) (fun i : Fin (n + 1) ↦ C_s i)
        τ ν (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))))
      atTop (𝓝 0) := by
  let μF := (postChangeDelayCond P τ ν).map (detectionDelay τ ν)
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ := postChange_map_isProbabilityMeasure hτm hνm hP
  have h0 : μF (Set.Iio 0) = 0 := postChangeDelay_map_Iio_zero (P := P) hτm hνm
  let tF := cdfUpperEdge μF
  have htF_nn := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero h0
  let B : ℕ → ℝ := fun n ↦
    ∫ t in Set.Icc 0 tF, tF * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n ∂μF
  have hB_tend : Tendsto B atTop (𝓝 0) :=
    tendsto_setIntegral_cdfUpperEdge_zero_of_cdf_censor_lt_one μF μG h0 hbddF hH
      (cdf_lt_one_of_lt_cdfUpperEdge hlt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hB_tend.neg) hB_tend
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have hb := kmAddTotalBias_bounds_at_cdfUpperEdge hτm hνm hP hint
      (hindep.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin (n + 1) → ℕ)))
      (fun i ↦ hΔ_law i) (fun i ↦ hC_law i) (fun i ↦ hΔC i) hH hbddF
    have hlow := setIntegral_id_mul_cdf_Icc_le μF μG htF_nn (Fintype.card (Fin (n + 1)) - 1)
    have hcard : Fintype.card (Fin (n + 1)) - 1 = n := by simp
    rw [hcard] at hb hlow
    exact (neg_le_neg_iff.mpr hlow).trans hb.1
  · have hb := kmAddTotalBias_bounds_at_cdfUpperEdge hτm hνm hP hint
      (hindep.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin (n + 1) → ℕ)))
      (fun i ↦ hΔ_law i) (fun i ↦ hC_law i) (fun i ↦ hΔC i) hH hbddF
    have hcard : Fintype.card (Fin (n + 1)) - 1 = n := by simp
    rw [hcard] at hb
    exact hb.2

/-- **Extrapolation split at $t_H \le t_F$ (`_main.tex:646-652`)**: splitting `[0, t_F]` into
`[0, t_H) ∪ [t_H, t_F]` isolates the $N$-independent integrals over `[t_H, t_F]` (where $H(t) = 1$).
-/
theorem kmArlTotalBias_bounds_split_at_cdfUpperEdge_min {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ}
    {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (hbddF : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty)
    (htH_nn : 0 ≤ cdfUpperEdge
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)) :
    -((∫ t in Set.Ico 0 (cdfUpperEdge
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)),
        t * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
            (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ)) +
      ∫ t in Set.Icc
          (cdfUpperEdge
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2))
          (cdfUpperEdge ((preChangeCond P ν).map τ)),
        t * ProbabilityTheory.cdf μG t ∂((preChangeCond P ν).map τ)) ≤
      kmArlTotalBias P τ_s C_s τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)) ∧
    kmArlTotalBias P τ_s C_s τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)) ≤
      (∫ t in Set.Ico 0 (cdfUpperEdge
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)),
        cdfUpperEdge ((preChangeCond P ν).map τ) * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
            (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ)) +
      ∫ t in Set.Icc
          (cdfUpperEdge
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2))
          (cdfUpperEdge ((preChangeCond P ν).map τ)),
        cdfUpperEdge ((preChangeCond P ν).map τ) *
          ProbabilityTheory.cdf μG t ∂((preChangeCond P ν).map τ) := by
  let μF := (preChangeCond P ν).map τ
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  let tF := cdfUpperEdge μF
  let tH := cdfUpperEdge μH
  have _ := preChange_map_isProbabilityMeasure hP hτ
  have _ := isProbabilityMeasure_map_min μF μG
  have htH_le_tF : tH ≤ tF := cdfUpperEdge_min_le_left μF μG hbddF
  have hbddH : {t : ℝ | ProbabilityTheory.cdf μH t = 1}.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hbddF
    refine ⟨t₀, ?_⟩
    change ProbabilityTheory.cdf μH t₀ = 1
    rw [ProbabilityTheory.cdf_map_min_prod, ht₀]; ring
  have hH_one : ∀ t ∈ Set.Icc tH tF, ProbabilityTheory.cdf μH t = 1 := fun t ht ↦
    le_antisymm (ProbabilityTheory.cdf_le_one μH t)
      ((cdf_cdfUpperEdge_eq_one hbddH).symm.trans_le (ProbabilityTheory.monotone_cdf μH ht.1))
  have hunion : Set.Icc 0 tF = Set.Ico 0 tH ∪ Set.Icc tH tF :=
    (Set.Ico_union_Icc_eq_Icc htH_nn htH_le_tF).symm
  have hdisj : Disjoint (Set.Ico 0 tH) (Set.Icc tH tF) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  have hb :=
    kmArlTotalBias_bounds_at_cdfUpperEdge hP hτ hτ_nn hint hindep hτ_law hC_law hτC hH hbddF
  have h0 : μF (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hτ measurableSet_Iio]
    exact measure_mono_null (fun _ h ↦ not_le_of_gt h) (ae_iff.mp hτ_nn)
  have htF_nn := cdfUpperEdge_nonneg_of_measure_Iio_eq_zero h0
  let fL : ℝ → ℝ := fun t ↦
    t * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ (Fintype.card ι - 1)
  let fU : ℝ → ℝ := fun t ↦
    tF * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ (Fintype.card ι - 1)
  have hint_fL := integrableOn_id_mul_cdf_Icc μF μG tF htF_nn (Fintype.card ι - 1)
  have hint_fU := integrableOn_const_mul_cdf_Icc μF μG (a := tF) htF_nn (Fintype.card ι - 1)
  have hspL : ∫ t in Set.Icc 0 tF, fL t ∂μF =
      (∫ t in Set.Ico 0 tH, fL t ∂μF) +
        (∫ t in Set.Icc tH tF, t * ProbabilityTheory.cdf μG t ∂μF) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Icc
      (hint_fL.mono_set (Set.subset_union_left.trans_eq hunion.symm))
      (hint_fL.mono_set (Set.subset_union_right.trans_eq hunion.symm))]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      change t * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf μH t ^ (Fintype.card ι - 1) =
        t * ProbabilityTheory.cdf μG t
      rw [hH_one t ht, one_pow, mul_one]
  have hspU : ∫ t in Set.Icc 0 tF, fU t ∂μF =
      (∫ t in Set.Ico 0 tH, fU t ∂μF) +
        (∫ t in Set.Icc tH tF, tF * ProbabilityTheory.cdf μG t ∂μF) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Icc
      (hint_fU.mono_set (Set.subset_union_left.trans_eq hunion.symm))
      (hint_fU.mono_set (Set.subset_union_right.trans_eq hunion.symm))]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      change tF * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf μH t ^ (Fintype.card ι - 1) =
        tF * ProbabilityTheory.cdf μG t
      rw [hH_one t ht, one_pow, mul_one]
  change -(∫ t in Set.Icc 0 tF, fL t ∂μF) ≤ _ ∧ _ ≤ ∫ t in Set.Icc 0 tF, fU t ∂μF at hb
  rw [hspL, hspU] at hb
  exact hb

/-- The `[0, t_H)` contribution in the split extrapolation bound converges to `0` as `n → ∞`. -/
theorem tendsto_extrapolation_split_zero_Ico (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (c : ℝ) (hc : 0 ≤ c) :
    let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
    let tH := cdfUpperEdge μH
    Tendsto (fun n : ℕ ↦
      ∫ t in Set.Ico 0 tH, c * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n ∂μF)
      atTop (𝓝 0) := by
  intro μH tH
  have _ := isProbabilityMeasure_map_min μF μG
  let ν : Measure ℝ := μF.restrict (Set.Ico 0 tH)
  have _ : IsFiniteMeasure ν := inferInstance
  let F : ℕ → ℝ → ℝ := fun n t ↦ c * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) ν := fun n ↦
    ((measurable_const.mul (ProbabilityTheory.monotone_cdf μG).measurable).mul
      ((ProbabilityTheory.monotone_cdf μH).measurable.pow_const n)).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ t ∂ν, ‖F n t‖ ≤ c := fun n ↦ by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hnn : 0 ≤ F n t := mul_nonneg (mul_nonneg hc (ProbabilityTheory.cdf_nonneg μG t))
      (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) n)
    rw [Real.norm_of_nonneg hnn]
    calc c * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n
        ≤ c * 1 * 1 ^ n := mul_le_mul (mul_le_mul_of_nonneg_left
          (ProbabilityTheory.cdf_le_one μG t) hc)
          (pow_le_pow_left₀ (ProbabilityTheory.cdf_nonneg μH t)
            (ProbabilityTheory.cdf_le_one μH t) n)
          (pow_nonneg (ProbabilityTheory.cdf_nonneg μH t) n) (mul_nonneg hc zero_le_one)
      _ = c := by simp
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 0) := by
    refine (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ ?_
    have hHt_lt : ProbabilityTheory.cdf μH t < 1 := cdf_lt_one_of_lt_cdfUpperEdge ht.2
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (ProbabilityTheory.cdf_nonneg μH t) hHt_lt
    simpa [F] using (tendsto_const_nhds.mul hpow :
      Tendsto (fun n ↦ (c * ProbabilityTheory.cdf μG t) * ProbabilityTheory.cdf μH t ^ n)
        atTop (𝓝 ((c * ProbabilityTheory.cdf μG t) * 0)))
  simpa [F, ν] using
    tendsto_integral_of_dominated_convergence (fun _ ↦ c) hF_meas (integrable_const c)
      h_bound hlim

end AsymptoticAndExtrapolation

end Papers.arxiv_2605_18798
