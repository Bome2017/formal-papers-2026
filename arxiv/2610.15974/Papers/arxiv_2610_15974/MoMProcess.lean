module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_15974.BlockBounds
public import Papers.arxiv_2610_15974.HansenTruncation
public import Papers.arxiv_2610_15974.RioAsymptotics

import Papers.arxiv_2610_15974.RioInequality

/-!
# Median-of-Means Concentration, Uniform MoM Process, and Adversarial Contamination

This module establishes the non-asymptotic Rio concentration inequalities and asymptotic decay
rates for both the scalar Median-of-Means (MoM) estimator under $L^r$ heavy tails ($r > 1$) and
the uniform Median-of-Means process over separable or majorized function classes under adversarial
block and sample contamination in `arXiv:2610.15974v1`:

1. **Asymptotic lag calibrations and vanishing of `rioBound`**: the polynomial-mixing lag schedule
   `Papers.«arxiv-2610.15974».rioPolyLag`, the geometric-mixing lag schedule
   `Papers.«arxiv-2610.15974».rioGeomLag`, their eventual admissibility, the $O((K B)^{-a} \log^a(K
   B))$
   and $O(\kappa^{\sqrt{K B}})$ asymptotic rates, and sequential vanishing
   `Papers.«arxiv-2610.15974».tendsto_rioBound_atTop_zero`.
2. **Uniform Median-of-Means process under adversarial contamination**: the indicator-majorant
   outer-probability Rio bound without separability, the separable-class adversarial block and
   sample-outlier Rio bounds, the uncorrupted and continuous-median / lower-median specializations,
   and polynomial and geometric decay rates for the uniform MoM process.
3. **Scalar heavy-tailed MoM deviation bounds and decay rates**: the block-size exponent
   `Papers.«arxiv-2610.15974».hansenBlockExp` and threshold constant
   `Papers.«arxiv-2610.15974».hansenBlockThresholdConst`, non-asymptotic Rio concentration for the
   MoM
   estimator via Hansen truncation (both general $a \neq 1$ and summable / $a > 1$), and
   polynomial $O((K B)^{-a} \log^a(K B))$ and sub-exponential $O(\kappa^{\sqrt{K B}})$ decay rates.

## Main declarations

- `Papers.«arxiv-2610.15974».rioPolyLag`,
  `Papers.«arxiv-2610.15974».eventually_rioPolyLag_admissible`,
  `Papers.«arxiv-2610.15974».rioBound_rioPolyLag_isBigO`, `Papers.«arxiv-2610.15974».rioGeomLag`,
  `Papers.«arxiv-2610.15974».eventually_rioGeomLag_admissible`,
  `Papers.«arxiv-2610.15974».rioBound_rioGeomLag_isBigO`,
  `Papers.«arxiv-2610.15974».tendsto_rioBound_atTop_zero`: lag schedules and asymptotic decay /
  vanishing
  for `Papers.«arxiv-2610.15974».rioBound`.
- `Papers.«arxiv-2610.15974».measureReal_iSup_corrupted_median_ge_le_rio_of_majorant`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_corrupted_median_ge_le_rio`,
  `Papers.«arxiv-2610.15974».lt_mul_half_sub_iff_sub_div_sub_pos`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_corrupted_median_ge_le_rio_of_sample_outliers`:
  uniform MoM
  process outer-probability bounds under adversarial contamination.
- `Papers.«arxiv-2610.15974».measureReal_iSup_median_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measurableSet_and_measureReal_iSup_continuous_median_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measurableSet_and_measureReal_iSup_lowerSampleMedian_ge_le_rio`:
  uncorrupted
  and continuous-median uniform MoM process deviation bounds.
- `Papers.«arxiv-2610.15974».measureReal_iSup_corrupted_median_ge_isBigO_poly`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_corrupted_median_ge_isBigO_geom`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_median_ge_isBigO_poly`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_median_ge_isBigO_geom`: polynomial and geometric decay
  rates
  for the uniform MoM process.
- `Papers.«arxiv-2610.15974».hansenBlockExp`, `Papers.«arxiv-2610.15974».hansenBlockThresholdConst`,
  `Papers.«arxiv-2610.15974».half_sub_hansen_block_eq`,
  `Papers.«arxiv-2610.15974».half_sub_hansen_block_pos`,
  `Papers.«arxiv-2610.15974».measureReal_abs_mom_ge_le_rio_of_hansen_const`,
  `Papers.«arxiv-2610.15974».measureReal_abs_mom_ge_le_rio_hansen`,
  `Papers.«arxiv-2610.15974».measureReal_abs_lowerSampleMedian_mom_ge_le_rio_hansen`: non-asymptotic
  heavy-tailed MoM concentration under polynomial $\alpha$-mixing.
- `Papers.«arxiv-2610.15974».summable_natProcessAlphaMixing_of_isBigO_geom`,
  `Papers.«arxiv-2610.15974».measureReal_abs_mom_ge_le_rio_of_summable`,
  `Papers.«arxiv-2610.15974».measureReal_abs_mom_ge_le_rio_of_one_lt`,
  `Papers.«arxiv-2610.15974».measureReal_abs_mom_ge_isBigO_poly`,
  `Papers.«arxiv-2610.15974».measureReal_abs_lowerSampleMedian_mom_ge_isBigO_poly`,
  `Papers.«arxiv-2610.15974».measureReal_abs_mom_ge_isBigO_geom`,
  `Papers.«arxiv-2610.15974».measureReal_abs_lowerSampleMedian_mom_ge_isBigO_geom`:
  explicit-constant bounds
  and polynomial / geometric decay rates for the heavy-tailed MoM estimator.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`):
- `\label{eq:Bsize}` and `\label{thm:main}`: `hansenBlockExp`, `hansenBlockExp_def`,
  `hansenBlockExp_apply`, `hansenBlockExp_eq_min`, `hansenBlockExp_of_one_le`,
  `hansenBlockExp_pos`, `hansenBlockThresholdConst`, `hansenBlockThresholdConst_def`,
  `hansenBlockThresholdConst_apply`, `hansenBlockThresholdConst_nonneg`,
  `hansenBlockThresholdConst_pos`, `half_sub_hansen_block_eq`, `half_sub_hansen_block_pos`,
  `measureReal_abs_mom_ge_le_rio_of_hansen_const`, `measureReal_abs_mom_ge_le_rio_hansen`,
  `measureReal_abs_lowerSampleMedian_mom_ge_le_rio_hansen`.
- `\label{cor:specmix}`: `rioPolyLag`, `rioPolyLag_def`, `rioPolyLag_apply`,
  `eventually_rioPolyLag_admissible`, `rioBound_rioPolyLag_isBigO`, `rioGeomLag`,
  `rioGeomLag_def`, `rioGeomLag_apply`, `eventually_rioGeomLag_admissible`,
  `rioBound_rioGeomLag_isBigO`, `summable_natProcessAlphaMixing_of_isBigO_geom`,
  `measureReal_abs_mom_ge_le_rio_of_summable`, `measureReal_abs_mom_ge_le_rio_of_one_lt`,
  `measureReal_abs_mom_ge_isBigO_poly`, `measureReal_abs_lowerSampleMedian_mom_ge_isBigO_poly`,
  `measureReal_abs_mom_ge_isBigO_geom`, `measureReal_abs_lowerSampleMedian_mom_ge_isBigO_geom`.
- `\label{thm:MoMproc}`: `measureReal_iSup_median_ge_le_rio`,
  `measurableSet_and_measureReal_iSup_continuous_median_ge_le_rio`,
  `measurableSet_and_measureReal_iSup_lowerSampleMedian_ge_le_rio`.
- `\label{rem:decrate}`, `\label{cor:NW}`, `\label{cor:KDE}`: `tendsto_rioBound_atTop_zero`,
  `measureReal_iSup_corrupted_median_ge_isBigO_poly`,
  `measureReal_iSup_corrupted_median_ge_isBigO_geom`, `measureReal_iSup_median_ge_isBigO_poly`,
  `measureReal_iSup_median_ge_isBigO_geom`.
- `\label{rem:VC}` (line 613): `measureReal_iSup_corrupted_median_ge_le_rio_of_majorant`.
- `\label{cor:contamination}`: `measureReal_iSup_corrupted_median_ge_le_rio`,
  `lt_mul_half_sub_iff_sub_div_sub_pos`,
  `measureReal_iSup_corrupted_median_ge_le_rio_of_sample_outliers`.

-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section UniformMoMProcess

private lemma lt_and_seven_mul_div_le_of_le_two_sevenths
    {q K : ℕ} {Δ : ℝ} (hq1 : 1 < q) (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * Δ)
    (hΔ_half : Δ ≤ 1 / 2) :
    q < K ∧ 7 * (q : ℝ) / (2 * (K : ℝ)) ≤ Δ := by
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_le_seventh : (q : ℝ) ≤ (1 / 7 : ℝ) * (K : ℝ) :=
    hqK.trans ((mul_le_mul_of_nonneg_left hΔ_half (by positivity)).trans_eq (by ring))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  exact ⟨Nat.cast_lt.mp (by linarith : (q : ℝ) < (K : ℝ)),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Equivalence between the outlier-count threshold `n_o < K * (1 / 2 - ε_B)` and positivity of
the contamination margin `1 / 2 - n_o / K - ε_B` for `[NeZero K]`. -/
theorem lt_mul_half_sub_iff_sub_div_sub_pos {K n_o : ℕ} [NeZero K] {ε_B : ℝ} :
    (n_o : ℝ) < (K : ℝ) * (1 / 2 - ε_B) ↔ 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  constructor <;> intro h
  · have hdiv : (n_o : ℝ) / (K : ℝ) < 1 / 2 - ε_B := (div_lt_iff₀ hK_pos).mpr (by linarith)
    linarith
  · have hdiv : (n_o : ℝ) / (K : ℝ) < 1 / 2 - ε_B := by linarith
    linarith [(div_lt_iff₀ hK_pos).mp hdiv]

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}

/-- Indicator-majorant outer-probability Rio bound for the uniform Median-of-Means process under
adversarial block contamination: without requiring `SatisfiesSeparabilityCond`, if `Z' l` are
`blockSigma B Y l`-measurable `{0, 1}`-valued random variables majorizing the single-block
exceedance events `{ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω}` with expectations at
most `ε_B`, then for `Δ_o = 1 / 2 - n_o / K - ε_B > 0` and any `1 < q ≤ (2 / 7) K Δ_o`, the outer
probability of `{ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|}` is at most
`rioBound K q Δ_o (natProcessAlphaMixing Y μ (q * B))`. -/
theorem measureReal_iSup_corrupted_median_ge_le_rio_of_majorant [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y Y_corr : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} {Z' : ℕ → Ω → ℝ}
    (hZ'_bin : ∀ l < K, ∀ ω, Z' l ω = 0 ∨ Z' l ω = 1)
    (hZ'_meas : ∀ l < K, Measurable[blockSigma B Y l] (Z' l))
    (hZ'_maj : ∀ l < K, ∀ ω, ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω → Z' l ω = 1)
    (hZ'_mean : ∀ l < K, ∫ ω, Z' l ω ∂μ ≤ ε_B)
    (hcorr : IsBlockCorruptedAtMost K B n_o Y Y_corr)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y_corr μ f l.1 ω) (hat_μ f ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B)) :
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) (natProcessAlphaMixing Y μ (q * B)) := by
  classical
  set Δ_o : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B
  have hK0 : 0 < K := NeZero.pos K
  have hZ'_nn : ∀ l < K, ∀ ω, 0 ≤ Z' l ω := fun l hl ω ↦ by
    rcases hZ'_bin l hl ω with h | h <;> simp [h]
  have hε_nn : 0 ≤ ε_B := (integral_nonneg (hZ'_nn 0 hK0)).trans (hZ'_mean 0 hK0)
  have hΔ_half : Δ_o ≤ 1 / 2 := by
    have : 0 ≤ (n_o : ℝ) / (K : ℝ) := by positivity
    dsimp only [Δ_o]; linarith
  obtain ⟨hq_lt_K, hΔ_ge⟩ := lt_and_seven_mul_div_le_of_le_two_sevenths hq1 hqK hΔ_half
  let Z : ℕ → Ω → ℝ := fun l ω ↦ if l < K then Z' l ω else 0
  have hZ_eq : ∀ l < K, Z l = Z' l := fun l hl ↦ funext fun _ ↦ by simp [Z, hl]
  have hZ_block : ∀ l < K, Measurable[blockSigma B Y l] (Z l) := fun l hl ↦
    hZ_eq l hl ▸ hZ'_meas l hl
  have hZ_zero : ∀ l ≥ K, ∀ ω, Z l ω = 0 := fun l hl _ ↦ by simp [Z, not_lt.mpr hl]
  obtain ⟨hZ_meas, _, hZ_mix_succ⟩ :=
    natProcessAlphaMixing_of_blockSigma_measurable (μ := μ) hY_meas hZ_block hZ_zero
  have hZ_bin : ∀ l ω, Z l ω = 0 ∨ Z l ω = 1 := fun l ω ↦
    if hl : l < K then hZ_eq l hl ▸ hZ'_bin l hl ω else Or.inl (hZ_zero l (not_lt.mp hl) ω)
  have hZ_mean : ∀ l < K, ∫ ω, Z l ω ∂μ ≤ ε_B := fun l hl ↦ hZ_eq l hl ▸ hZ'_mean l hl
  have hincl : {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ⊆
      {ω | Δ_o ≤ (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)|} := by
    intro ω hω
    have h1 := mem_sum_blockSup_indicator_of_iSup_corrupted_median_ge hB hcorr hmed ω
      (inst := fun _ ↦ Classical.propDecidable _) hω
    refine centering_inclusion_of_sum_indicator_ge hZ_mean
      (h1.trans (Finset.sum_le_sum fun l hl ↦ ?_))
    have hlK : l < K := Finset.mem_range.mp hl
    simp only [hlK, ↓reduceIte, hZ_eq l hlK]
    split_ifs with hge
    · exact (hZ'_maj l hlK ω hge).ge
    · exact hZ'_nn l hlK ω
  refine (measureReal_mono hincl).trans <| (?_ : _ ≤ rioBound K q Δ_o
      (natProcessAlphaMixing Z μ (q + 1))).trans (rioBound_mono_right hΔ (hZ_mix_succ q).2)
  rw [rioBound_apply]
  exact measureReal_abs_avg_binary_range_sub_ge_le_rio hZ_meas hZ_bin hq1 hq_lt_K hΔ_ge

/-- Uniform Median-of-Means process deviation bound under adversarial block contamination: under
`SatisfiesSeparabilityCond (Y 0) μ C`, single-block supremum probabilities bounded by `ε_B`, and
at most `n_o` adversarially corrupted blocks (`IsBlockCorruptedAtMost K B n_o Y Y_corr`), if
`Δ_o = 1 / 2 - n_o / K - ε_B > 0` and `1 < q ≤ (2 / 7) K Δ_o`, the outer probability of
`{ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|}` is at most
`rioBound K q Δ_o (natProcessAlphaMixing Y μ (q * B))`. -/
theorem measureReal_iSup_corrupted_median_ge_le_rio [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y Y_corr : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    (hcorr : IsBlockCorruptedAtMost K B n_o Y Y_corr)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y_corr μ f l.1 ω) (hat_μ f ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B)) :
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) (natProcessAlphaMixing Y μ (q * B)) := by
  let G (l : ℕ) : Set Ω := {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω}
  have hG_block (l : ℕ) : MeasurableSet[blockSigma B Y l] (G l) :=
    measurableSet_le measurable_const (measurable_blockSupDiscrepancy_blockSigma hB hC_meas hS l)
  refine measureReal_iSup_corrupted_median_ge_le_rio_of_majorant hB hY_meas
    (Z' := fun l ↦ (G l).indicator (fun _ ↦ (1 : ℝ)))
    (fun l _ ω ↦ by by_cases hω : ω ∈ G l <;> simp [hω])
    (fun l _ ↦ (@measurable_const ℝ Ω _ (blockSigma B Y l) 1).indicator (hG_block l))
    (fun l _ _ hω ↦ Set.indicator_of_mem hω _)
    (fun l hl ↦ ?_) hcorr hmed hΔ hq1 hqK
  rw [integral_indicator ((blockSigma_le hY_meas) (G l) (hG_block l)),
    setIntegral_const, smul_eq_mul, mul_one]
  exact hblock l hl

/-- Sample-outlier specialization of `measureReal_iSup_corrupted_median_ge_le_rio`: replacing at
most `n_o` individual sample observations in `{1, ..., K * B}` (with `n_o < K * (1 / 2 - ε_B)`)
preserves the uniform Median-of-Means outer-probability Rio bound with margin
`Δ_o = 1 / 2 - n_o / K - ε_B`. -/
theorem measureReal_iSup_corrupted_median_ge_le_rio_of_sample_outliers [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y Y_corr : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {inst : ∀ ω : Ω, DecidablePred fun i : ℕ ↦ Y_corr i ω ≠ Y i ω}
    (houtliers : ∀ ω : Ω,
      (@Finset.filter ℕ (fun i ↦ Y_corr i ω ≠ Y i ω) (inst ω)
        (Finset.Icc 1 (K * B))).card ≤ n_o)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y_corr μ f l.1 ω) (hat_μ f ω))
    (hno : (n_o : ℝ) < (K : ℝ) * (1 / 2 - ε_B)) {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B)) :
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) (natProcessAlphaMixing Y μ (q * B)) :=
  measureReal_iSup_corrupted_median_ge_le_rio hB hY_meas hC_meas hS hblock
    (isBlockCorruptedAtMost_of_sample_outliers houtliers) hmed
    (lt_mul_half_sub_iff_sub_div_sub_pos.mp hno) hq1 hqK

/-- Uncorrupted (`n_o = 0`) uniform Median-of-Means process outer-probability Rio bound for any
choice of sample median rule `hat_μ` over a class `C` satisfying
`SatisfiesSeparabilityCond (Y 0) μ C`. -/
theorem measureReal_iSup_median_ge_le_rio [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω) (hat_μ f ω))
    (hΔ : 0 < 1 / 2 - ε_B) {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - ε_B)) :
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ≤
      rioBound K q (1 / 2 - ε_B) (natProcessAlphaMixing Y μ (q * B)) := by
  have hmed' : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y μ f l.1 ω) (hat_μ f ω) := by
    simpa only [corruptedBlockMean_self] using hmed
  simpa using measureReal_iSup_corrupted_median_ge_le_rio hB hY_meas hC_meas hS hblock
    (isBlockCorruptedAtMost_self K B 0 Y) hmed' (by simpa using hΔ) hq1 (by simpa using hqK)

/-- Event measurability and Rio deviation bound for the uniform Median-of-Means process computed by
any continuous sample median rule `φ : (Fin K → ℝ) → ℝ` over a class `C` satisfying
`SatisfiesSeparabilityCond (Y 0) μ C`. -/
theorem measurableSet_and_measureReal_iSup_continuous_median_ge_le_rio [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {φ : (Fin K → ℝ) → ℝ} (hφ_cont : Continuous φ)
    (hφ_med : ∀ x : Fin K → ℝ, IsSampleMedian x (φ x))
    (hΔ : 0 < 1 / 2 - ε_B) {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - ε_B)) :
    MeasurableSet {ω | ENNReal.ofReal δ ≤
        ⨆ f ∈ C, ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|} ∧
      μ.real {ω | ENNReal.ofReal δ ≤
        ⨆ f ∈ C, ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|} ≤
        rioBound K q (1 / 2 - ε_B) (natProcessAlphaMixing Y μ (q * B)) :=
  ⟨measurableSet_le measurable_const
      (measurable_iSup_continuous_median hB hY_meas hC_meas hφ_cont hS),
    measureReal_iSup_median_ge_le_rio hB hY_meas hC_meas hS hblock
      (fun _ _ _ ↦ hφ_med _) hΔ hq1 hqK⟩

/-- Event measurability and Rio deviation bound for the uniform Median-of-Means process computed
using `Papers.«arxiv-2610.15974».lowerSampleMedian`. -/
theorem measurableSet_and_measureReal_iSup_lowerSampleMedian_ge_le_rio [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    (hΔ : 0 < 1 / 2 - ε_B) {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - ε_B)) :
    MeasurableSet {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal
        |lowerSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|} ∧
      μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal
        |lowerSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|} ≤
        rioBound K q (1 / 2 - ε_B) (natProcessAlphaMixing Y μ (q * B)) :=
  measurableSet_and_measureReal_iSup_continuous_median_ge_le_rio hB hY_meas hC_meas hS hblock
    continuous_lowerSampleMedian isSampleMedian_lowerSampleMedian hΔ hq1 hqK

/-- Polynomial $O((K B)^{-a} \log^a(K B))$ decay of the uniform Median-of-Means process under
adversarial contamination when `1 / 2 - n_o K / K - ε_B` is uniformly bounded below by `Δ₀ > 0`
and `natProcessAlphaMixing Y μ =O[atTop] (fun n ↦ n ^ (-a))` (`0 < a`). -/
theorem measureReal_iSup_corrupted_median_ge_isBigO_poly [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {δ ε_B Δ₀ a : ℝ} (ha : 0 < a) (hΔ₀ : 0 < Δ₀)
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    (hα : natProcessAlphaMixing Y μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {n_o : ℕ → ℕ} {Y_corr : ℕ → ℕ → Ω → α}
    (hcorr : ∀ K, 1 ≤ K → IsBlockCorruptedAtMost K B (n_o K) Y (Y_corr K))
    {hat_μ : ℕ → (α → ℝ) → Ω → ℝ}
    (hmed : ∀ K, 1 ≤ K → ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y (Y_corr K) μ f l.1 ω) (hat_μ K f ω))
    (hmargin : ∀ K, 1 ≤ K → Δ₀ ≤ 1 / 2 - (n_o K : ℝ) / (K : ℝ) - ε_B) :
    (fun K : ℕ ↦ μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ K f ω|})
      =O[atTop]
    (fun K : ℕ ↦ ((K * B : ℕ) : ℝ) ^ (-a) * (Real.log ((K * B : ℕ) : ℝ)) ^ a) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (rioBound_rioPolyLag_isBigO ha hB hΔ₀ hα)
  refine Asymptotics.isBigO_iff.mpr ⟨C₀, ?_⟩
  filter_upwards [eventually_rioPolyLag_admissible ha hB hΔ₀, eventually_ge_atTop 1, hC₀] with
    K ⟨hq1, hqK₀⟩ hK1 hC₀K
  have : NeZero K := ⟨by omega⟩
  have hΔK_ge : Δ₀ ≤ 1 / 2 - (n_o K : ℝ) / (K : ℝ) - ε_B := hmargin K hK1
  have hqK : (rioPolyLag Δ₀ a B K : ℝ) ≤
      (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o K : ℝ) / (K : ℝ) - ε_B) :=
    hqK₀.trans (mul_le_mul_of_nonneg_left hΔK_ge (by positivity))
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact ((measureReal_iSup_corrupted_median_ge_le_rio hB hY_meas hC_meas hS
    (fun l _ ↦ hblock l) (hcorr K hK1) (hmed K hK1) (hΔ₀.trans_le hΔK_ge) hq1 hqK).trans
    (rioBound_anti_left hΔ₀ hΔK_ge (natProcessAlphaMixing_nonneg Y μ _))).trans
    ((le_abs_self _).trans hC₀K)

/-- Sub-exponential $O(\kappa^{\sqrt{K B}})$ decay of the uniform Median-of-Means process under
adversarial contamination when `1 / 2 - n_o K / K - ε_B` is uniformly bounded below by `Δ₀ > 0`
and `natProcessAlphaMixing Y μ =O[atTop] (fun n ↦ ρ ^ n)` (`ρ ∈ (0, 1)`). -/
theorem measureReal_iSup_corrupted_median_ge_isBigO_geom [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {δ ε_B Δ₀ ρ : ℝ} (hΔ₀ : 0 < Δ₀) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    (hα : natProcessAlphaMixing Y μ =O[atTop] fun n : ℕ ↦ ρ ^ n)
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {n_o : ℕ → ℕ} {Y_corr : ℕ → ℕ → Ω → α}
    (hcorr : ∀ K, 1 ≤ K → IsBlockCorruptedAtMost K B (n_o K) Y (Y_corr K))
    {hat_μ : ℕ → (α → ℝ) → Ω → ℝ}
    (hmed : ∀ K, 1 ≤ K → ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y (Y_corr K) μ f l.1 ω) (hat_μ K f ω))
    (hmargin : ∀ K, 1 ≤ K → Δ₀ ≤ 1 / 2 - (n_o K : ℝ) / (K : ℝ) - ε_B) :
    ∃ κ ∈ Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ K f ω|})
        =O[atTop]
      (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) := by
  obtain ⟨κ, hκ, hbigO⟩ := rioBound_rioGeomLag_isBigO hB hΔ₀ hρ hα
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hbigO
  refine ⟨κ, hκ, Asymptotics.isBigO_iff.mpr ⟨C₀, ?_⟩⟩
  filter_upwards [eventually_rioGeomLag_admissible hB hΔ₀, eventually_ge_atTop 1, hC₀] with
    K ⟨hq1, hqK₀⟩ hK1 hC₀K
  have : NeZero K := ⟨by omega⟩
  have hΔK_ge : Δ₀ ≤ 1 / 2 - (n_o K : ℝ) / (K : ℝ) - ε_B := hmargin K hK1
  have hqK : (rioGeomLag B K : ℝ) ≤
      (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o K : ℝ) / (K : ℝ) - ε_B) :=
    hqK₀.trans (mul_le_mul_of_nonneg_left hΔK_ge (by positivity))
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact ((measureReal_iSup_corrupted_median_ge_le_rio hB hY_meas hC_meas hS
    (fun l _ ↦ hblock l) (hcorr K hK1) (hmed K hK1) (hΔ₀.trans_le hΔK_ge) hq1 hqK).trans
    (rioBound_anti_left hΔ₀ hΔK_ge (natProcessAlphaMixing_nonneg Y μ _))).trans
    ((le_abs_self _).trans hC₀K)

/-- Uncorrupted polynomial $O((K B)^{-a} \log^a(K B))$ decay rate of the uniform Median-of-Means
process when the single-block supremum probabilities satisfy `ε_B ≤ 1 / 4` (giving margin
`Δ = 1 / 2 - ε_B ≥ 1 / 4`) and `natProcessAlphaMixing Y μ =O[atTop] (fun n ↦ n ^ (-a))`. -/
theorem measureReal_iSup_median_ge_isBigO_poly [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {δ ε_B a : ℝ} (ha : 0 < a) (hε : ε_B ≤ 1 / 4)
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    (hα : natProcessAlphaMixing Y μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {hat_μ : ℕ → (α → ℝ) → Ω → ℝ}
    (hmed : ∀ K, 1 ≤ K → ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω) (hat_μ K f ω)) :
    (fun K : ℕ ↦ μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ K f ω|})
      =O[atTop]
    (fun K : ℕ ↦ ((K * B : ℕ) : ℝ) ^ (-a) * (Real.log ((K * B : ℕ) : ℝ)) ^ a) :=
  measureReal_iSup_corrupted_median_ge_isBigO_poly (Δ₀ := 1 / 4) (n_o := fun _ ↦ 0)
    (Y_corr := fun _ ↦ Y) hB ha (by norm_num) hY_meas hα hC_meas hS hblock
    (fun K _ ↦ isBlockCorruptedAtMost_self K B 0 Y)
    (fun K hK f hf ω ↦ by simpa only [corruptedBlockMean_self] using hmed K hK f hf ω)
    (fun _ _ ↦ by simp; linarith)

/-- Uncorrupted sub-exponential $O(\kappa^{\sqrt{K B}})$ decay rate of the uniform Median-of-Means
process when the single-block supremum probabilities satisfy `ε_B ≤ 1 / 4` and
`natProcessAlphaMixing Y μ =O[atTop] (fun n ↦ ρ ^ n)` (`ρ ∈ (0, 1)`). -/
theorem measureReal_iSup_median_ge_isBigO_geom [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {δ ε_B ρ : ℝ} (hε : ε_B ≤ 1 / 4) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    (hα : natProcessAlphaMixing Y μ =O[atTop] fun n : ℕ ↦ ρ ^ n)
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {hat_μ : ℕ → (α → ℝ) → Ω → ℝ}
    (hmed : ∀ K, 1 ≤ K → ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω) (hat_μ K f ω)) :
    ∃ κ ∈ Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ K f ω|})
        =O[atTop]
      (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) :=
  measureReal_iSup_corrupted_median_ge_isBigO_geom (Δ₀ := 1 / 4) (n_o := fun _ ↦ 0)
    (Y_corr := fun _ ↦ Y) hB (by norm_num) hρ hY_meas hα hC_meas hS hblock
    (fun K _ ↦ isBlockCorruptedAtMost_self K B 0 Y)
    (fun K hK f hf ω ↦ by simpa only [corruptedBlockMean_self] using hmed K hK f hf ω)
    (fun _ _ ↦ by simp; linarith)

end UniformMoMProcess

/-! ### 3. Scalar Heavy-Tailed Median-of-Means Concentration and Decay Rates -/

section ScalarHeavyTailedMoM

/-- Hansen block-average decay exponent
$b(a, r) = \frac{1}{2}(1 - (1 - a)_+)(1 - 1/r)$ under $L^r$ moments and $O(n^{-a})$ mixing. -/
noncomputable def hansenBlockExp (a r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)

/-- Definitional equality for `Papers.«arxiv-2610.15974».hansenBlockExp`. -/
lemma hansenBlockExp_def :
    hansenBlockExp = fun a r ↦ (1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r) :=
  rfl

@[simp, grind =]
lemma hansenBlockExp_apply (a r : ℝ) :
    hansenBlockExp a r = (1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r) :=
  rfl

/-- Representation of `hansenBlockExp a r` via `min a 1`:
`hansenBlockExp a r = (1 / 2) * min a 1 * (1 - 1 / r)`. -/
theorem hansenBlockExp_eq_min (a r : ℝ) :
    hansenBlockExp a r = (1 / 2 : ℝ) * min a 1 * (1 - 1 / r) := by
  rw [hansenBlockExp_apply, one_sub_posPart_one_sub_eq_min]

/-- When `1 ≤ a`, `hansenBlockExp a r` simplifies to `(1 / 2) * (1 - 1 / r)`. -/
theorem hansenBlockExp_of_one_le {a : ℝ} (ha : 1 ≤ a) (r : ℝ) :
    hansenBlockExp a r = (1 / 2 : ℝ) * (1 - 1 / r) := by
  rw [hansenBlockExp_eq_min, min_eq_right ha, mul_one]

/-- Positivity of `hansenBlockExp a r` for `0 < a` and `1 < r`. -/
theorem hansenBlockExp_pos {a r : ℝ} (ha : 0 < a) (hr : 1 < r) : 0 < hansenBlockExp a r := by
  rw [hansenBlockExp_eq_min]
  have hmin : 0 < min a 1 := lt_min ha zero_lt_one
  have h1r : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr
  have : 0 < 1 - 1 / r := by linarith
  positivity

/-- Block-size threshold constant $C(c, b) = (2 c)^{1 / b}$ ensuring positive MoM margin
$\Delta = \frac{1}{2} - \frac{c}{\delta} B^{-b} > 0$ whenever $B > C \delta^{-1 / b}$. -/
noncomputable def hansenBlockThresholdConst (c b : ℝ) : ℝ :=
  (2 * c) ^ (1 / b)

/-- Definitional equality for `Papers.«arxiv-2610.15974».hansenBlockThresholdConst`. -/
lemma hansenBlockThresholdConst_def :
    hansenBlockThresholdConst = fun c b ↦ (2 * c) ^ (1 / b) :=
  rfl

@[simp, grind =]
lemma hansenBlockThresholdConst_apply (c b : ℝ) :
    hansenBlockThresholdConst c b = (2 * c) ^ (1 / b) :=
  rfl

/-- Nonnegativity of `hansenBlockThresholdConst c b` for `0 ≤ c`. -/
theorem hansenBlockThresholdConst_nonneg {c : ℝ} (hc : 0 ≤ c) (b : ℝ) :
    0 ≤ hansenBlockThresholdConst c b := by
  rw [hansenBlockThresholdConst_apply]; exact Real.rpow_nonneg (by positivity) _

/-- Positivity of `hansenBlockThresholdConst c b` for `0 < c`. -/
theorem hansenBlockThresholdConst_pos {c : ℝ} (hc : 0 < c) (b : ℝ) :
    0 < hansenBlockThresholdConst c b := by
  rw [hansenBlockThresholdConst_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Algebraic representation of the Hansen single-block MoM margin: for `0 ≤ c`, `0 < b`, `0 < δ`,
and `0 < (B : ℝ)`, `1 / 2 - (c / δ) * B ^ (-b)` equals
`(1 / 2) * (1 - (hansenBlockThresholdConst c b * δ ^ (-(1 / b)) / B) ^ b)`. -/
theorem half_sub_hansen_block_eq {c b δ : ℝ} {B : ℕ}
    (hc : 0 ≤ c) (hb : 0 < b) (hδ : 0 < δ) (hB : 0 < (B : ℝ)) :
    1 / 2 - (c / δ) * (B : ℝ) ^ (-b) =
      (1 / 2 : ℝ) * (1 - (hansenBlockThresholdConst c b * δ ^ (-(1 / b)) / (B : ℝ)) ^ b) := by
  rw [hansenBlockThresholdConst_apply]
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [hb.ne']
  · have h2c : 0 < 2 * c := by positivity
    have h1 : ((2 * c) ^ (1 / b) * δ ^ (-(1 / b)) / (B : ℝ)) ^ b =
        2 * (c / δ) * (B : ℝ) ^ (-b) := by
      rw [div_eq_mul_inv _ (B : ℝ),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hB.le),
        Real.mul_rpow (Real.rpow_nonneg h2c.le _) (Real.rpow_nonneg hδ.le _),
        ← Real.rpow_mul h2c.le, one_div_mul_cancel hb.ne', Real.rpow_one,
        ← Real.rpow_mul hδ.le, neg_mul, one_div_mul_cancel hb.ne', Real.rpow_neg_one,
        ← Real.rpow_neg_one (B : ℝ), ← Real.rpow_mul hB.le, neg_one_mul]
      ring
    rw [h1]; ring

/-- Whenever `0 ≤ c`, `0 < b`, `0 < δ`, and `hansenBlockThresholdConst c b * δ ^ (-(1 / b)) < B`,
we automatically have `1 ≤ B` and `0 < 1 / 2 - (c / δ) * B ^ (-b)`. -/
theorem half_sub_hansen_block_pos {c b δ : ℝ} {B : ℕ}
    (hc : 0 ≤ c) (hb : 0 < b) (hδ : 0 < δ)
    (hB_gt : hansenBlockThresholdConst c b * δ ^ (-(1 / b)) < (B : ℝ)) :
    1 ≤ B ∧ 0 < 1 / 2 - (c / δ) * (B : ℝ) ^ (-b) := by
  have hlhs_nn : 0 ≤ hansenBlockThresholdConst c b * δ ^ (-(1 / b)) :=
    mul_nonneg (hansenBlockThresholdConst_nonneg hc b) (Real.rpow_nonneg hδ.le _)
  have hB_pos : 0 < (B : ℝ) := lt_of_le_of_lt hlhs_nn hB_gt
  rw [half_sub_hansen_block_eq hc hb hδ hB_pos]
  have hub_lt1 : (hansenBlockThresholdConst c b * δ ^ (-(1 / b)) / (B : ℝ)) ^ b < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow
      (div_nonneg hlhs_nn hB_pos.le) ((div_lt_one hB_pos).mpr hB_gt) hb
  exact ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hB_pos), by linarith⟩

/-- Summability of strong mixing coefficients under geometric decay `α^X(n) = O(ρ ^ n)` with
`ρ ∈ (0, 1)`. -/
theorem summable_natProcessAlphaMixing_of_isBigO_geom
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {X : ℕ → Ω → E}
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ ρ ^ n) :
    Summable (natProcessAlphaMixing X μ) := by
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hα
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC₀_ev
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun k : ℕ ↦ max 0 C₀ * ρ ^ (k + N₀)) :=
    ((summable_nat_add_iff N₀).mpr (summable_geometric_of_lt_one hρ.1.le hρ.2)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ natProcessAlphaMixing_nonneg X μ (k + N₀))
    (fun k ↦ ?_) hgeom
  have hbd := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  rw [Real.norm_of_nonneg (natProcessAlphaMixing_nonneg X μ (k + N₀)),
    Real.norm_of_nonneg (pow_nonneg hρ.1.le _)] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (pow_nonneg hρ.1.le _))

private lemma abs_seqBlockAvg_eq {Ω : Type*} {B : ℕ} (hB : 1 ≤ B) (X : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    |seqBlockAvg B X l ω| = (1 / (B : ℝ)) * |∑ j ∈ Finset.Icc 1 B, X (l * B + j) ω| := by
  rw [seqBlockAvg_apply, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))), one_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma summable_hansen_const_and_exp_pos (X : ℕ → Ω → ℝ) {r : ℝ} (hr : 1 < r) :
    0 ≤ Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ ∧
      0 < (1 / 2 : ℝ) * (1 - 1 / r) := by
  have hmom : 0 ≤ ∫ ω, |X 0 ω| ^ r ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (X 0 ω)) r
  have h1r : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr
  exact ⟨by positivity, by linarith⟩

/-- Non-asymptotic Rio concentration inequality for any sample median `hat_μ` of `K` sequential
block averages `seqBlockAvg B X` given a polynomial single-block tail bound
`μ.real {ω | δ ≤ |seqBlockAvg B X l ω|} ≤ c * δ⁻¹ * B ^ (-b)` (`0 ≤ c`, `0 < b`, `0 < δ`) and
block size `B > hansenBlockThresholdConst c b * δ ^ (-(1 / b))`. -/
theorem measureReal_abs_mom_ge_le_rio_of_hansen_const [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    {c b δ : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hδ : 0 < δ) {K B : ℕ} [NeZero K]
    (hB_gt : hansenBlockThresholdConst c b * δ ^ (-(1 / b)) < (B : ℝ))
    (hblock : ∀ l < K, μ.real {ω | δ ≤ |seqBlockAvg B X l ω|} ≤ c * δ⁻¹ * (B : ℝ) ^ (-b))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (c / δ) * (B : ℝ) ^ (-b)))
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun k : Fin K ↦ seqBlockAvg B X k.1 ω) (hat_μ ω)) :
    μ.real {ω | δ ≤ |hat_μ ω|} ≤
      rioBound K q (1 / 2 - (c / δ) * (B : ℝ) ^ (-b)) (natProcessAlphaMixing X μ (q * B)) := by
  classical
  obtain ⟨_, hΔ_pos⟩ := half_sub_hansen_block_pos hc hb hδ hB_gt
  set ε_B : ℝ := (c / δ) * (B : ℝ) ^ (-b)
  set Δ : ℝ := 1 / 2 - ε_B
  have hε_nn : 0 ≤ ε_B := by positivity
  obtain ⟨hq_lt_K, hΔ_ge⟩ := lt_and_seven_mul_div_le_of_le_two_sevenths hq1 hqK
    (by dsimp only [Δ]; linarith)
  let G (l : ℕ) : Set Ω := {ω | δ ≤ |seqBlockAvg B X l ω|}
  have hG_block (l : ℕ) : MeasurableSet[blockSigma B X l] (G l) :=
    measurableSet_le (@measurable_const ℝ Ω _ (blockSigma B X l) δ)
      (continuous_abs.measurable.comp (measurable_seqBlockAvg_blockSigma B X l))
  let Z : ℕ → Ω → ℝ := fun l ↦ if l < K then (G l).indicator (fun _ ↦ (1 : ℝ)) else 0
  have hZ_eq : ∀ l < K, Z l = (G l).indicator (fun _ ↦ (1 : ℝ)) := fun l hl ↦ by simp [Z, hl]
  have hZ_block : ∀ l < K, Measurable[blockSigma B X l] (Z l) := fun l hl ↦
    hZ_eq l hl ▸ (@measurable_const ℝ Ω _ (blockSigma B X l) 1).indicator (hG_block l)
  have hZ_zero : ∀ l ≥ K, ∀ ω, Z l ω = 0 := fun l hl _ ↦ by simp [Z, not_lt.mpr hl]
  obtain ⟨hZ_meas, _, hZ_mix_succ⟩ :=
    natProcessAlphaMixing_of_blockSigma_measurable (μ := μ) hX_meas hZ_block hZ_zero
  have hZ_bin : ∀ l ω, Z l ω = 0 ∨ Z l ω = 1 := fun l ω ↦ by
    by_cases hl : l < K
    · rw [hZ_eq l hl]; by_cases hω : ω ∈ G l <;> simp [hω]
    · exact Or.inl (hZ_zero l (not_lt.mp hl) ω)
  have hZ_mean : ∀ l < K, ∫ ω, Z l ω ∂μ ≤ ε_B := fun l hl ↦ by
    rw [hZ_eq l hl, integral_indicator ((blockSigma_le hX_meas) (G l) (hG_block l)),
      setIntegral_const, smul_eq_mul, mul_one]
    exact (hblock l hl).trans_eq (by dsimp only [ε_B]; ring)
  have hincl : {ω | δ ≤ |hat_μ ω|} ⊆
      {ω | Δ ≤ (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)|} := by
    intro ω hω
    have hcard := half_le_card_abs_ge_of_isSampleMedian (hmed ω) hω
    have hsum_eq :
        ((Finset.univ.filter fun k : Fin K ↦ δ ≤ |seqBlockAvg B X k.1 ω|).card : ℝ) =
          ∑ l ∈ Finset.range K, Z l ω := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hZ_eq k.1 k.2, G, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    exact centering_inclusion_uncorrupted_of_sum_indicator_ge hZ_mean (hsum_eq ▸ hcard)
  refine (measureReal_mono hincl).trans <| (?_ : _ ≤ rioBound K q Δ
      (natProcessAlphaMixing Z μ (q + 1))).trans (rioBound_mono_right hΔ_pos (hZ_mix_succ q).2)
  rw [rioBound_apply]
  exact measureReal_abs_avg_binary_range_sub_ge_le_rio hZ_meas hZ_bin hq1 hq_lt_K hΔ_ge

/-- Non-asymptotic Rio concentration inequality for the Median-of-Means estimator of an
identically distributed centered $\alpha$-mixing sequence `X` with $\mathbb{E}|X_0|^r < \infty$
(`1 < r`) and $\alpha^X(n) = O(n^{-a})$ (`0 < a`, `a ≠ 1`), valid for every choice of sample
median `hat_μ` and block size exceeding $C \delta^{-1 / b}$. -/
theorem measureReal_abs_mom_ge_le_rio_hansen [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {δ : ℝ} (hδ : 0 < δ) {K B : ℕ} [NeZero K]
    (hB_gt : hansenBlockThresholdConst
        (hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a)
        (hansenBlockExp a r) * δ ^ (-(1 / hansenBlockExp a r)) < (B : ℝ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a / δ) *
        (B : ℝ) ^ (-hansenBlockExp a r)))
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun k : Fin K ↦ seqBlockAvg B X k.1 ω) (hat_μ ω)) :
    μ.real {ω | δ ≤ |hat_μ ω|} ≤
      rioBound K q
        (1 / 2 - (hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a / δ) *
          (B : ℝ) ^ (-hansenBlockExp a r))
        (natProcessAlphaMixing X μ (q * B)) := by
  have hc_pos : 0 < hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a :=
    hansenConst_pos (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (X 0 ω)) r)
  have hb_pos : 0 < hansenBlockExp a r := hansenBlockExp_pos ha_pos hr
  obtain ⟨hB_ge1, _⟩ := half_sub_hansen_block_pos hc_pos.le hb_pos hδ hB_gt
  refine measureReal_abs_mom_ge_le_rio_of_hansen_const hX_meas hc_pos.le hb_pos hδ hB_gt
    (fun l _ ↦ ?_) hq1 hqK hmed
  rw [show {ω | δ ≤ |seqBlockAvg B X l ω|} =
    {ω | δ ≤ (1 / (B : ℝ)) * |∑ j ∈ Finset.Icc 1 B, X (l * B + j) ω|} from
      Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, abs_seqBlockAvg_eq hB_ge1]]
  exact (measureReal_abs_avg_shifted_ge_le_hansen hX_meas hX_id hX_zero hr hX_mom ha_pos ha_ne hα
    (l * B) hB_ge1 hδ).trans_eq (by rw [hansenBlockExp_apply]; congr 2; ring)

/-- Specialization of `measureReal_abs_mom_ge_le_rio_hansen` to the lower-median-of-means
estimator `ω ↦ lowerSampleMedian (fun k : Fin K ↦ seqBlockAvg B X k.1 ω)`. -/
theorem measureReal_abs_lowerSampleMedian_mom_ge_le_rio_hansen [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {δ : ℝ} (hδ : 0 < δ) {K B : ℕ} [NeZero K]
    (hB_gt : hansenBlockThresholdConst
        (hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a)
        (hansenBlockExp a r) * δ ^ (-(1 / hansenBlockExp a r)) < (B : ℝ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a / δ) *
        (B : ℝ) ^ (-hansenBlockExp a r))) :
    μ.real {ω | δ ≤ |lowerSampleMedian (fun k : Fin K ↦ seqBlockAvg B X k.1 ω)|} ≤
      rioBound K q
        (1 / 2 - (hansenConst r (∫ ω, |X 0 ω| ^ r ∂μ) (natProcessAlphaMixing X μ) a / δ) *
          (B : ℝ) ^ (-hansenBlockExp a r))
        (natProcessAlphaMixing X μ (q * B)) :=
  measureReal_abs_mom_ge_le_rio_hansen hX_meas hX_id hX_zero hr hX_mom ha_pos ha_ne hα hδ hB_gt
    hq1 hqK fun _ ↦ isSampleMedian_lowerSampleMedian _

/-- Explicit-constant non-asymptotic Rio concentration inequality for the heavy-tailed MoM
estimator under summable strong mixing (`c = √(32 ∑' k, α^X(k)) + 2 E|X_0|^r`,
`b = (1 / 2) * (1 - 1 / r)`). -/
theorem measureReal_abs_mom_ge_le_rio_of_summable [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    (hsum : Summable (natProcessAlphaMixing X μ)) {δ : ℝ} (hδ : 0 < δ) {K B : ℕ} [NeZero K]
    (hB_gt : hansenBlockThresholdConst
        (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ)
        ((1 / 2 : ℝ) * (1 - 1 / r)) * δ ^ (-(1 / ((1 / 2 : ℝ) * (1 - 1 / r)))) < (B : ℝ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - ((Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) +
          2 * ∫ ω, |X 0 ω| ^ r ∂μ) / δ) * (B : ℝ) ^ (-((1 / 2 : ℝ) * (1 - 1 / r)))))
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun k : Fin K ↦ seqBlockAvg B X k.1 ω) (hat_μ ω)) :
    μ.real {ω | δ ≤ |hat_μ ω|} ≤
      rioBound K q
        (1 / 2 - ((Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) +
            2 * ∫ ω, |X 0 ω| ^ r ∂μ) / δ) * (B : ℝ) ^ (-((1 / 2 : ℝ) * (1 - 1 / r))))
        (natProcessAlphaMixing X μ (q * B)) := by
  obtain ⟨hc_nn, hb_pos⟩ := summable_hansen_const_and_exp_pos (μ := μ) X hr
  obtain ⟨hB_ge1, _⟩ := half_sub_hansen_block_pos hc_nn hb_pos hδ hB_gt
  refine measureReal_abs_mom_ge_le_rio_of_hansen_const hX_meas hc_nn hb_pos hδ hB_gt
    (fun l _ ↦ ?_) hq1 hqK hmed
  rw [show {ω | δ ≤ |seqBlockAvg B X l ω|} =
    {ω | δ ≤ (1 / (B : ℝ)) * |∑ j ∈ Finset.Icc 1 B, X (l * B + j) ω|} from
      Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, abs_seqBlockAvg_eq hB_ge1]]
  exact (measureReal_abs_avg_shifted_ge_le_of_summable hX_meas hX_id hX_zero hr hX_mom hsum
    (l * B) hB_ge1 hδ).trans_eq (by congr 2; ring)

/-- Explicit-constant non-asymptotic Rio concentration inequality for the heavy-tailed MoM
estimator under polynomial strong mixing with `1 < a` (`α^X(n) = O(n ^ (-a))`). -/
theorem measureReal_abs_mom_ge_le_rio_of_one_lt [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {a : ℝ} (ha : 1 < a)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {δ : ℝ} (hδ : 0 < δ) {K B : ℕ} [NeZero K]
    (hB_gt : hansenBlockThresholdConst
        (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ)
        ((1 / 2 : ℝ) * (1 - 1 / r)) * δ ^ (-(1 / ((1 / 2 : ℝ) * (1 - 1 / r)))) < (B : ℝ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - ((Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) +
          2 * ∫ ω, |X 0 ω| ^ r ∂μ) / δ) * (B : ℝ) ^ (-((1 / 2 : ℝ) * (1 - 1 / r)))))
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun k : Fin K ↦ seqBlockAvg B X k.1 ω) (hat_μ ω)) :
    μ.real {ω | δ ≤ |hat_μ ω|} ≤
      rioBound K q
        (1 / 2 - ((Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) +
            2 * ∫ ω, |X 0 ω| ^ r ∂μ) / δ) * (B : ℝ) ^ (-((1 / 2 : ℝ) * (1 - 1 / r))))
        (natProcessAlphaMixing X μ (q * B)) :=
  measureReal_abs_mom_ge_le_rio_of_summable hX_meas hX_id hX_zero hr hX_mom
    (summable_natProcessAlphaMixing_of_isBigO_rpow ha hα) hδ hB_gt hq1 hqK hmed

/-- Polynomial $O((K B)^{-a} \log^a(K B))$ decay rate of the deviation probability
`μ.real {ω | δ ≤ |hat_μ K ω|}` of any Median-of-Means estimator sequence `hat_μ` for fixed `δ > 0`
and fixed block size `B > C δ ^ (-1 / b)` under `1 < r`, `1 < a`, and `α^X(n) = O(n ^ (-a))`. -/
theorem measureReal_abs_mom_ge_isBigO_poly [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {a : ℝ} (ha : 1 < a)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {δ : ℝ} (hδ : 0 < δ) {B : ℕ}
    (hB_gt : hansenBlockThresholdConst
        (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ)
        ((1 / 2 : ℝ) * (1 - 1 / r)) * δ ^ (-(1 / ((1 / 2 : ℝ) * (1 - 1 / r)))) < (B : ℝ))
    {hat_μ : ℕ → Ω → ℝ}
    (hmed : ∀ K, 1 ≤ K → ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B X l.1 ω) (hat_μ K ω)) :
    (fun K : ℕ ↦ μ.real {ω | δ ≤ |hat_μ K ω|}) =O[atTop]
      (fun K : ℕ ↦ ((K * B : ℕ) : ℝ) ^ (-a) * (Real.log ((K * B : ℕ) : ℝ)) ^ a) := by
  set c : ℝ := Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ
  set b : ℝ := (1 / 2 : ℝ) * (1 - 1 / r)
  set Δ : ℝ := 1 / 2 - (c / δ) * (B : ℝ) ^ (-b)
  obtain ⟨hc_nn, hb_pos⟩ := summable_hansen_const_and_exp_pos (μ := μ) X hr
  obtain ⟨hB_ge1, hΔ_pos⟩ := half_sub_hansen_block_pos hc_nn hb_pos hδ hB_gt
  have ha_pos : 0 < a := by linarith
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (rioBound_rioPolyLag_isBigO ha_pos hB_ge1 hΔ_pos hα)
  refine Asymptotics.isBigO_iff.mpr ⟨C₀, ?_⟩
  filter_upwards [eventually_rioPolyLag_admissible ha_pos hB_ge1 hΔ_pos,
    eventually_ge_atTop 1, hC₀] with K ⟨hq1, hqK⟩ hK1 hC₀K
  have : NeZero K := ⟨by omega⟩
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_abs_mom_ge_le_rio_of_one_lt hX_meas hX_id hX_zero hr hX_mom ha hα
    hδ hB_gt hq1 hqK (hmed K hK1)).trans ((le_abs_self _).trans hC₀K)

/-- Specialization of `measureReal_abs_mom_ge_isBigO_poly` to `lowerSampleMedian`. -/
theorem measureReal_abs_lowerSampleMedian_mom_ge_isBigO_poly [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {a : ℝ} (ha : 1 < a)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a))
    {δ : ℝ} (hδ : 0 < δ) {B : ℕ}
    (hB_gt : hansenBlockThresholdConst
        (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ)
        ((1 / 2 : ℝ) * (1 - 1 / r)) * δ ^ (-(1 / ((1 / 2 : ℝ) * (1 - 1 / r)))) < (B : ℝ))
    {hat_μ : ℕ → Ω → ℝ}
    (hmed : ∀ (K : ℕ) [NeZero K] (ω : Ω),
      hat_μ K ω = lowerSampleMedian (fun l : Fin K ↦ seqBlockAvg B X l.1 ω)) :
    (fun K : ℕ ↦ μ.real {ω | δ ≤ |hat_μ K ω|}) =O[atTop]
      (fun K : ℕ ↦ ((K * B : ℕ) : ℝ) ^ (-a) * (Real.log ((K * B : ℕ) : ℝ)) ^ a) :=
  measureReal_abs_mom_ge_isBigO_poly hX_meas hX_id hX_zero hr hX_mom ha hα hδ hB_gt fun K _ ω ↦ by
    have : NeZero K := ⟨by omega⟩; rw [hmed K ω]; exact isSampleMedian_lowerSampleMedian _

/-- Sub-exponential $O(\kappa^{\sqrt{K B}})$ decay rate of the deviation probability
`μ.real {ω | δ ≤ |hat_μ K ω|}` of any Median-of-Means estimator sequence `hat_μ` for fixed `δ > 0`
and fixed block size `B > C δ ^ (-1 / b)` under `1 < r` and geometric strong mixing
`α^X(n) = O(ρ ^ n)` (`ρ ∈ (0, 1)`). -/
theorem measureReal_abs_mom_ge_isBigO_geom [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ ρ ^ n)
    {δ : ℝ} (hδ : 0 < δ) {B : ℕ}
    (hB_gt : hansenBlockThresholdConst
        (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ)
        ((1 / 2 : ℝ) * (1 - 1 / r)) * δ ^ (-(1 / ((1 / 2 : ℝ) * (1 - 1 / r)))) < (B : ℝ))
    {hat_μ : ℕ → Ω → ℝ}
    (hmed : ∀ K, 1 ≤ K → ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B X l.1 ω) (hat_μ K ω)) :
    ∃ κ ∈ Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ μ.real {ω | δ ≤ |hat_μ K ω|}) =O[atTop]
        (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) := by
  set c : ℝ := Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ
  set b : ℝ := (1 / 2 : ℝ) * (1 - 1 / r)
  set Δ : ℝ := 1 / 2 - (c / δ) * (B : ℝ) ^ (-b)
  obtain ⟨hc_nn, hb_pos⟩ := summable_hansen_const_and_exp_pos (μ := μ) X hr
  obtain ⟨hB_ge1, hΔ_pos⟩ := half_sub_hansen_block_pos hc_nn hb_pos hδ hB_gt
  have hsum : Summable (natProcessAlphaMixing X μ) :=
    summable_natProcessAlphaMixing_of_isBigO_geom hρ hα
  obtain ⟨κ, hκ, hbigO⟩ := rioBound_rioGeomLag_isBigO hB_ge1 hΔ_pos hρ hα
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hbigO
  refine ⟨κ, hκ, Asymptotics.isBigO_iff.mpr ⟨C₀, ?_⟩⟩
  filter_upwards [eventually_rioGeomLag_admissible hB_ge1 hΔ_pos, eventually_ge_atTop 1, hC₀] with
    K ⟨hq1, hqK⟩ hK1 hC₀K
  have : NeZero K := ⟨by omega⟩
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_abs_mom_ge_le_rio_of_summable hX_meas hX_id hX_zero hr hX_mom hsum
    hδ hB_gt hq1 hqK (hmed K hK1)).trans ((le_abs_self _).trans hC₀K)

/-- Specialization of `measureReal_abs_mom_ge_isBigO_geom` to `lowerSampleMedian`. -/
theorem measureReal_abs_lowerSampleMedian_mom_ge_isBigO_geom [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hα : natProcessAlphaMixing X μ =O[atTop] fun n : ℕ ↦ ρ ^ n)
    {δ : ℝ} (hδ : 0 < δ) {B : ℕ}
    (hB_gt : hansenBlockThresholdConst
        (Real.sqrt (32 * ∑' k : ℕ, natProcessAlphaMixing X μ k) + 2 * ∫ ω, |X 0 ω| ^ r ∂μ)
        ((1 / 2 : ℝ) * (1 - 1 / r)) * δ ^ (-(1 / ((1 / 2 : ℝ) * (1 - 1 / r)))) < (B : ℝ))
    {hat_μ : ℕ → Ω → ℝ}
    (hmed : ∀ (K : ℕ) [NeZero K] (ω : Ω),
      hat_μ K ω = lowerSampleMedian (fun l : Fin K ↦ seqBlockAvg B X l.1 ω)) :
    ∃ κ ∈ Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ μ.real {ω | δ ≤ |hat_μ K ω|}) =O[atTop]
        (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) :=
  measureReal_abs_mom_ge_isBigO_geom hX_meas hX_id hX_zero hr hX_mom hρ hα hδ hB_gt fun K _ ω ↦ by
    have : NeZero K := ⟨by omega⟩; rw [hmed K ω]; exact isSampleMedian_lowerSampleMedian _

end ScalarHeavyTailedMoM

end Papers.arxiv_2610_15974
