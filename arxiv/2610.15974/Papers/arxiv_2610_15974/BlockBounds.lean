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

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import Papers.arxiv_2610_15974.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# Block Supremum Measurability, Deterministic Median Inclusions, and Chebyshev Bounds

This module establishes the measurability, deterministic majority-indicator inclusion, Chebyshev
polynomial decay, and Vapnik–Chervonenkis non-measurability counterexample for the uniform
Median-of-Means process on $\alpha$-mixing sequences in `arXiv:2610.15974v1`:

1. **Extended-real block supremum discrepancy and measurability**:
   `Papers.«arxiv-2610.15974».blockSupDiscrepancy`, countable reduction under
   `SatisfiesSeparabilityCond`,
   block $\sigma$-algebra measurability, and measurability of the uniform supremum for continuous
   median rules (including `lowerSampleMedian`).
2. **Deterministic majority-indicator and centering inclusions**: the corrupted-block-mean
   inclusion under adversarial contamination (`IsBlockCorruptedAtMost`), its uncorrupted
   specialization, and the centered-sum deviation inclusion.
3. **Elementary Chebyshev polynomial bound**: polynomial deviation bound for the uniform
   Median-of-Means process using block indicator variances and $\alpha$-mixing covariances without
   invoking Rio's exponential inequality.
4. **Vapnik–Chervonenkis non-measurability counterexample**: existence of a non-Borel subset
   `A ⊆ Set.Icc 0 1` whose singleton class has VC dimension at most `1` and whose indicator class
   is `L^∞`-approximated by `{0}` on `(ℝ, volume.restrict (Set.Icc 0 1))` while having a
   non-measurable supremum.

## Main declarations

- `Papers.«arxiv-2610.15974».blockSupDiscrepancy`,
  `Papers.«arxiv-2610.15974».exists_countable_blockSupDiscrepancy_eq`,
  `Papers.«arxiv-2610.15974».measurable_blockSupDiscrepancy_blockSigma`,
  `Papers.«arxiv-2610.15974».measurable_blockSupDiscrepancy`,
  `Papers.«arxiv-2610.15974».exists_countable_iSup_continuous_median_eq`,
  `Papers.«arxiv-2610.15974».measurable_iSup_continuous_median`,
  `Papers.«arxiv-2610.15974».measurable_iSup_lowerSampleMedian`: block supremum discrepancy and
  measurability under `SatisfiesSeparabilityCond`.
- `Papers.«arxiv-2610.15974».corruptedBlockMean`,
  `Papers.«arxiv-2610.15974».mem_sum_blockSup_indicator_of_iSup_corrupted_median_ge`,
  `Papers.«arxiv-2610.15974».mem_sum_blockSup_indicator_of_iSup_median_ge`,
  `Papers.«arxiv-2610.15974».centering_inclusion_of_sum_indicator_ge`,
  `Papers.«arxiv-2610.15974».centering_inclusion_uncorrupted_of_sum_indicator_ge`: deterministic
  majority
  counting and centering inclusions under adversarial contamination.
- `Papers.«arxiv-2610.15974».measureReal_iSup_corrupted_median_ge_le_chebyshev`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_median_ge_le_chebyshev`: Chebyshev polynomial bounds
  for
  the uniform Median-of-Means process.
- `Papers.«arxiv-2610.15974».exists_nonBorel_subset_Icc_zero_one`,
  `Papers.«arxiv-2610.15974».vc_counterexample_to_measurability`: VC dimension $1$ counterexample to
  dropping `SatisfiesSeparabilityCond`.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`):
- `\label{lem:meas}`: `blockSupDiscrepancy`, `blockSupDiscrepancy_def`,
  `blockSupDiscrepancy_apply`, `blockSupDiscrepancy_mono`,
  `exists_countable_blockSupDiscrepancy_eq`, `measurable_blockSupDiscrepancy_blockSigma`,
  `measurable_blockSupDiscrepancy`, `exists_countable_iSup_continuous_median_eq`,
  `measurable_iSup_continuous_median`, `measurable_iSup_lowerSampleMedian`.
- `\label{eq:inclusion}`, `\label{thm:MoMproc}`, `\label{cor:contamination}`:
  `corruptedBlockMean`, `corruptedBlockMean_def`, `corruptedBlockMean_apply`,
  `corruptedBlockMean_self`, `mem_sum_blockSup_indicator_of_iSup_corrupted_median_ge`,
  `mem_sum_blockSup_indicator_of_iSup_median_ge`, `centering_inclusion_of_sum_indicator_ge`,
  `centering_inclusion_uncorrupted_of_sum_indicator_ge`.
- `\label{rem:decrate}`, `\label{thm:VaR}` (line 905):
  `measureReal_iSup_corrupted_median_ge_le_chebyshev`,
  `measureReal_iSup_median_ge_le_chebyshev`.
- `\label{rem:VC}`: `exists_nonBorel_subset_Icc_zero_one`, `vc_counterexample_to_measurability`.

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped Cardinal ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

/-! ### 1. Extended-Real Block Supremum Discrepancy and Measurability -/

section BlockSupMeasurability

/-- Extended-nonnegative-real single-block uniform discrepancy
$\sup_{f \in C} |\mu_l(f)(\omega)| \in [0, \infty]$ of a function class `C` on the `l`-th block of
size `B`. -/
noncomputable def blockSupDiscrepancy {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (C : Set (α → ℝ)) (l : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ f ∈ C, ENNReal.ofReal |centeredBlockMean B Y μ f l ω|

/-- Definitional equality for `Papers.«arxiv-2610.15974».blockSupDiscrepancy`. -/
lemma blockSupDiscrepancy_def {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (C : Set (α → ℝ)) :
    blockSupDiscrepancy B Y μ C =
      fun l ω ↦ ⨆ f ∈ C, ENNReal.ofReal |centeredBlockMean B Y μ f l ω| :=
  rfl

@[simp, grind =]
lemma blockSupDiscrepancy_apply {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (C : Set (α → ℝ)) (l : ℕ) (ω : Ω) :
    blockSupDiscrepancy B Y μ C l ω =
      ⨆ f ∈ C, ENNReal.ofReal |centeredBlockMean B Y μ f l ω| :=
  rfl

/-- Monotonicity of `blockSupDiscrepancy` with respect to function-class inclusion. -/
theorem blockSupDiscrepancy_mono {Ω α : Type*} [MeasurableSpace Ω]
    {B : ℕ} {Y : ℕ → Ω → α} {μ : Measure Ω} {C₁ C₂ : Set (α → ℝ)}
    (hsub : C₁ ⊆ C₂) (l : ℕ) (ω : Ω) :
    blockSupDiscrepancy B Y μ C₁ l ω ≤ blockSupDiscrepancy B Y μ C₂ l ω :=
  iSup₂_le fun f hf ↦ le_iSup₂_of_le f (hsub hf) le_rfl

private lemma tendsto_centeredBlockMean_of_tendsto {Ω α : Type*} [MeasurableSpace Ω]
    {B : ℕ} {Y : ℕ → Ω → α} {μ : Measure Ω} {g : ℕ → α → ℝ} {f : α → ℝ}
    (hpt : ∀ y, Tendsto (fun m ↦ g m y) atTop (nhds (f y)))
    (hint : Tendsto (fun m ↦ ∫ ω', g m (Y 0 ω') ∂μ) atTop (nhds (∫ ω', f (Y 0 ω') ∂μ)))
    (l : ℕ) (ω : Ω) :
    Tendsto (fun m ↦ centeredBlockMean B Y μ (g m) l ω) atTop
      (nhds (centeredBlockMean B Y μ f l ω)) := by
  simp only [centeredBlockMean_apply]
  exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ hpt (Y (l * B + j) ω))).sub hint

/-- Under `SatisfiesSeparabilityCond (Y 0) μ C` and `1 ≤ B`, there exists a countable subclass
`C₀ ⊆ C` whose single-block supremum discrepancy agrees identically with that of `C` across all
block indices `l` and sample points `ω`. -/
theorem exists_countable_blockSupDiscrepancy_eq {Ω α : Type*} [MeasurableSpace Ω]
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)}
    (hS : SatisfiesSeparabilityCond (Y 0) μ C) :
    ∃ C₀ ⊆ C, C₀.Countable ∧
      ∀ l ω, blockSupDiscrepancy B Y μ C l ω = blockSupDiscrepancy B Y μ C₀ l ω := by
  have _hB_pos : 0 < B := hB
  obtain ⟨C₀, hC₀_sub, hC₀_cnt, happrox⟩ := satisfiesSeparabilityCond_iff.mp hS
  refine ⟨C₀, hC₀_sub, hC₀_cnt, fun l ω ↦ le_antisymm ?_ (blockSupDiscrepancy_mono hC₀_sub l ω)⟩
  rw [blockSupDiscrepancy_apply]
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨g, hg_mem, hpt, hint⟩ := happrox f hf
  have hlim : Tendsto (fun m ↦ ENNReal.ofReal |centeredBlockMean B Y μ (g m) l ω|) atTop
      (nhds (ENNReal.ofReal |centeredBlockMean B Y μ f l ω|)) :=
    ENNReal.tendsto_ofReal ((tendsto_centeredBlockMean_of_tendsto hpt hint l ω).abs)
  exact le_of_tendsto' hlim fun m ↦ by
    rw [blockSupDiscrepancy_apply]; exact le_iSup₂_of_le (g m) (hg_mem m) le_rfl

private lemma measurable_iSup_ennreal_of {Ω ι : Type*} {m : MeasurableSpace Ω} [Countable ι]
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ⨆ i, f i ω) :=
  Measurable.iSup hf

private lemma measurable_ennreal_ofReal_abs_of {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ ENNReal.ofReal |f ω|) :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)

/-- Under `SatisfiesSeparabilityCond (Y 0) μ C` and `1 ≤ B`, if every `f ∈ C` is measurable, then
`blockSupDiscrepancy B Y μ C l` is measurable with respect to `blockSigma B Y l`. -/
theorem measurable_blockSupDiscrepancy_blockSigma {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)}
    (hC_meas : ∀ f ∈ C, Measurable f) (hS : SatisfiesSeparabilityCond (Y 0) μ C) (l : ℕ) :
    Measurable[blockSigma B Y l] (blockSupDiscrepancy B Y μ C l) := by
  obtain ⟨C₀, hC₀_sub, hC₀_cnt, heq⟩ := exists_countable_blockSupDiscrepancy_eq hB hS
  have : Countable C₀ := hC₀_cnt.to_subtype
  have hfun : blockSupDiscrepancy B Y μ C l =
      fun ω ↦ ⨆ g : C₀, ENNReal.ofReal |centeredBlockMean B Y μ g.1 l ω| := by
    ext ω; rw [heq l ω, blockSupDiscrepancy_apply, iSup_subtype]
  rw [hfun]
  exact measurable_iSup_ennreal_of fun g ↦ measurable_ennreal_ofReal_abs_of
    (measurable_centeredBlockMean_blockSigma (hC_meas g.1 (hC₀_sub g.2)))

/-- Under `SatisfiesSeparabilityCond (Y 0) μ C`, `1 ≤ B`, measurable process coordinates `Y n`, and
measurable `f ∈ C`, `blockSupDiscrepancy B Y μ C l` is measurable on `Ω`. -/
theorem measurable_blockSupDiscrepancy {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} (hY : ∀ n, Measurable (Y n))
    {μ : Measure Ω} {C : Set (α → ℝ)}
    (hC_meas : ∀ f ∈ C, Measurable f) (hS : SatisfiesSeparabilityCond (Y 0) μ C) (l : ℕ) :
    Measurable (blockSupDiscrepancy B Y μ C l) :=
  (measurable_blockSupDiscrepancy_blockSigma hB hC_meas hS l).mono (blockSigma_le hY) le_rfl

/-- For any continuous aggregation rule `φ : (Fin K → ℝ) → ℝ`, under
`SatisfiesSeparabilityCond (Y 0) μ C` and `1 ≤ B`, there exists a countable subclass `C₀ ⊆ C` whose
pointwise supremum of `ENNReal.ofReal |φ (fun l ↦ centeredBlockMean B Y μ f l.1 ω)|` coincides with
that over `C`. -/
theorem exists_countable_iSup_continuous_median_eq {Ω α : Type*} [MeasurableSpace Ω]
    {K B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)}
    {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C) :
    ∃ C₀ ⊆ C, C₀.Countable ∧
      ∀ ω, (⨆ f ∈ C, ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|) =
        (⨆ g ∈ C₀, ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ g l.1 ω)|) := by
  have _hB_pos : 0 < B := hB
  obtain ⟨C₀, hC₀_sub, hC₀_cnt, happrox⟩ := satisfiesSeparabilityCond_iff.mp hS
  refine ⟨C₀, hC₀_sub, hC₀_cnt, fun ω ↦ le_antisymm ?_
    (iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hC₀_sub hg) le_rfl)⟩
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨g, hg_mem, hpt, hint⟩ := happrox f hf
  have hvec : Tendsto (fun m ↦ fun l : Fin K ↦ centeredBlockMean B Y μ (g m) l.1 ω) atTop
      (nhds (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)) :=
    tendsto_pi_nhds.mpr fun l ↦ tendsto_centeredBlockMean_of_tendsto hpt hint l.1 ω
  have hlim : Tendsto
      (fun m ↦ ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ (g m) l.1 ω)|) atTop
      (nhds (ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|)) :=
    ENNReal.tendsto_ofReal (((hφ.tendsto _).comp hvec).abs)
  exact le_of_tendsto' hlim fun m ↦ le_iSup₂_of_le (g m) (hg_mem m) le_rfl

/-- Measurability of the uniform supremum `ω ↦ ⨆ f ∈ C, ENNReal.ofReal |φ (μ_0(f)(ω), ...)|`
for any continuous rule `φ : (Fin K → ℝ) → ℝ` under `SatisfiesSeparabilityCond (Y 0) μ C` and
`1 ≤ B`. -/
theorem measurable_iSup_continuous_median {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {K B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} (hY : ∀ n, Measurable (Y n))
    {μ : Measure Ω} {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C) :
    Measurable (fun ω ↦
      ⨆ f ∈ C, ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|) := by
  obtain ⟨C₀, hC₀_sub, hC₀_cnt, heq⟩ := exists_countable_iSup_continuous_median_eq hB hφ hS
  have : Countable C₀ := hC₀_cnt.to_subtype
  have hfun : (fun ω ↦
      ⨆ f ∈ C, ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|) =
      fun ω ↦ ⨆ g : C₀,
        ENNReal.ofReal |φ (fun l : Fin K ↦ centeredBlockMean B Y μ g.1 l.1 ω)| := by
    ext ω; rw [heq ω, iSup_subtype]
  rw [hfun]
  refine Measurable.iSup fun g ↦ ENNReal.measurable_ofReal.comp <|
    continuous_abs.measurable.comp <| hφ.measurable.comp <| measurable_pi_iff.mpr fun l ↦ ?_
  exact (measurable_centeredBlockMean_blockSigma (hC_meas g.1 (hC₀_sub g.2))).mono
    (blockSigma_le hY) le_rfl

/-- Measurability of the uniform supremum of the lower-median-of-means process over a class `C`
satisfying `SatisfiesSeparabilityCond (Y 0) μ C`. -/
theorem measurable_iSup_lowerSampleMedian {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {K B : ℕ} [NeZero K] (hB : 1 ≤ B) {Y : ℕ → Ω → α} (hY : ∀ n, Measurable (Y n))
    {μ : Measure Ω} {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C) :
    Measurable (fun ω ↦ ⨆ f ∈ C,
      ENNReal.ofReal |lowerSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω)|) :=
  measurable_iSup_continuous_median hB hY hC_meas continuous_lowerSampleMedian hS

end BlockSupMeasurability

/-! ### 2. Deterministic Supremum-to-Indicator and Centering Inclusions -/

section DeterministicInclusions

/-- Corrupted `l`-th block empirical mean centered at the true reference expectation
`μ^o_l(f)(ω) = B⁻¹ ∑_{j=1}^B f(Y_corr(lB + j)(ω)) - ∫ f(Y_0) dμ`. -/
noncomputable def corruptedBlockMean {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y Y_corr : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y_corr (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ

/-- Definitional equality for `Papers.«arxiv-2610.15974».corruptedBlockMean`. -/
lemma corruptedBlockMean_def {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y Y_corr : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) :
    corruptedBlockMean B Y Y_corr μ f = fun l ω ↦
      ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y_corr (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ :=
  rfl

@[simp, grind =]
lemma corruptedBlockMean_apply {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y Y_corr : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) (l : ℕ) (ω : Ω) :
    corruptedBlockMean B Y Y_corr μ f l ω =
      ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y_corr (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ :=
  rfl

/-- When the sample is uncorrupted (`Y_corr = Y`), `corruptedBlockMean` coincides with
`centeredBlockMean`. -/
theorem corruptedBlockMean_self {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) :
    corruptedBlockMean B Y Y μ f = centeredBlockMean B Y μ f := by
  ext l ω; rw [corruptedBlockMean_apply, centeredBlockMean_apply]

/-- Deterministic majority-indicator inclusion under adversarial block contamination: if at most
`n_o` of the `K` blocks of size `B` are corrupted (`IsBlockCorruptedAtMost K B n_o Y Y_corr`),
`hat_μ f ω` is any sample median of the corrupted centered block means
`corruptedBlockMean B Y Y_corr μ f l.1 ω` for every `f ∈ C`, and
`ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|`, then at least `K / 2 - n_o`
uncorrupted single-block suprema satisfy `ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω`. -/
theorem mem_sum_blockSup_indicator_of_iSup_corrupted_median_ge
    {Ω α : Type*} [MeasurableSpace Ω]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B) {δ : ℝ}
    {Y Y_corr : ℕ → Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)}
    (hcorr : IsBlockCorruptedAtMost K B n_o Y Y_corr)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y_corr μ f l.1 ω) (hat_μ f ω))
    (ω : Ω)
    {inst : ∀ l, Decidable (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω)}
    (hsup : ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|) :
    (K : ℝ) / 2 - (n_o : ℝ) ≤
      ∑ l ∈ Finset.range K,
        if l < K then
          @ite ℝ (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω) (inst l) 1 0
        else 0 := by
  have _hB_pos : 0 < B := hB
  classical
  by_contra hlt
  push Not at hlt
  let s (l : Fin K) : ℝ≥0∞ := blockSupDiscrepancy B Y μ C l.1 ω
  let p_corr (l : Fin K) : Prop :=
    ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω
  let B_dev : Finset (Fin K) := Finset.univ.filter fun l : Fin K ↦ ENNReal.ofReal δ ≤ s l
  let B_corr : Finset (Fin K) := @Finset.filter (Fin K) p_corr (Classical.decPred _) Finset.univ
  let B_bad : Finset (Fin K) := B_dev ∪ B_corr
  have hsum_eq : (∑ l ∈ Finset.range K, if l < K then
      @ite ℝ (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω) (inst l) 1 0 else 0) =
      (B_dev.card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : (∑ l : Fin K, if (l : ℕ) < K then
        @ite ℝ (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l.1 ω) (inst l.1) 1 0 else 0) =
        ∑ l : Fin K, if ENNReal.ofReal δ ≤ s l then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by simp only [l.2, ↓reduceIte, s]
    rw [h1, Finset.sum_boole]
  rw [hsum_eq] at hlt
  have hcorr_card : (B_corr.card : ℝ) ≤ (n_o : ℝ) :=
    Nat.cast_le.mpr (isBlockCorruptedAtMost_iff.mp hcorr ω)
  have hbad_lt : (B_bad.card : ℝ) < (K : ℝ) / 2 := by
    have hunion_le : (B_bad.card : ℝ) ≤ (B_dev.card : ℝ) + (B_corr.card : ℝ) := by
      exact_mod_cast Finset.card_union_le B_dev B_corr
    linarith
  let L : Finset (Fin K) := Finset.univ \ B_bad
  have hL_ne : L.Nonempty := by
    by_contra hL_emp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hL_emp
    have hbad_eq : B_bad = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hL_emp
    have hcard_K : (B_bad.card : ℝ) = (K : ℝ) := by simp [hbad_eq]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
    linarith
  let e' : ℝ≥0∞ := L.sup' hL_ne s
  have he'_lt : e' < ENNReal.ofReal δ := by
    rw [Finset.sup'_lt_iff]
    intro l hl
    have hl_not_dev : l ∉ B_dev :=
      fun h ↦ (Finset.mem_sdiff.mp hl).2 (Finset.mem_union_left _ h)
    simp only [B_dev, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl_not_dev
    exact hl_not_dev
  have he'_ne_top : e' ≠ ⊤ := (he'_lt.trans_le le_top).ne_top
  let δ' : ℝ := e'.toReal
  have hδ'_nn : 0 ≤ δ' := ENNReal.toReal_nonneg
  have hofReal_δ' : ENNReal.ofReal δ' = e' := ENNReal.ofReal_toReal he'_ne_top
  have hsup_le : (⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|) ≤ e' := by
    refine iSup₂_le fun f hf ↦ ?_
    have hcard_gt_lt : ((Finset.univ.filter fun l : Fin K ↦
        δ' < |corruptedBlockMean B Y Y_corr μ f l.1 ω|).card : ℝ) < (K : ℝ) / 2 := by
      refine lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card fun l hl ↦ ?_)) hbad_lt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      by_contra hl_not_bad
      have hlL : l ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl_not_bad⟩
      have hl_not_corr : ¬ p_corr l := fun hc ↦ hl_not_bad <| Finset.mem_union_right _
        ((@Finset.mem_filter (Fin K) p_corr (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ l, hc⟩)
      have huncorr_mean : corruptedBlockMean B Y Y_corr μ f l.1 ω =
          centeredBlockMean B Y μ f l.1 ω := by
        rw [corruptedBlockMean_apply, centeredBlockMean_apply]
        congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Classical.not_not.mp fun hne ↦ hl_not_corr ⟨j, hj, hne⟩]
      rw [huncorr_mean] at hl
      have hle_e' : ENNReal.ofReal |centeredBlockMean B Y μ f l.1 ω| ≤ e' :=
        (by dsimp only [s]; rw [blockSupDiscrepancy_apply]; exact le_iSup₂_of_le f hf le_rfl :
          ENNReal.ofReal |centeredBlockMean B Y μ f l.1 ω| ≤ s l).trans (Finset.le_sup' s hlL)
      have hlt_ofReal : e' < ENNReal.ofReal |centeredBlockMean B Y μ f l.1 ω| := by
        rw [← hofReal_δ']; exact (ENNReal.ofReal_lt_ofReal_iff (hδ'_nn.trans_lt hl)).mpr hl
      exact hle_e'.not_gt hlt_ofReal
    rw [← hofReal_δ']
    exact ENNReal.ofReal_le_ofReal
      (abs_le_of_isSampleMedian_of_card_abs_gt_lt (hmed f hf ω) hcard_gt_lt)
  exact (hsup.trans hsup_le).not_gt he'_lt

/-- Uncorrupted (`n_o = 0`) deterministic majority-indicator inclusion: if `hat_μ f ω` is any
sample median of the centered block means `centeredBlockMean B Y μ f l.1 ω` for every `f ∈ C` and
`ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|`, then at least `K / 2` blocks
satisfy `ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω`. -/
theorem mem_sum_blockSup_indicator_of_iSup_median_ge
    {Ω α : Type*} [MeasurableSpace Ω]
    {K B : ℕ} [NeZero K] (hB : 1 ≤ B) {δ : ℝ}
    {Y : ℕ → Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)}
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω) (hat_μ f ω))
    (ω : Ω)
    {inst : ∀ l, Decidable (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω)}
    (hsup : ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|) :
    (K : ℝ) / 2 ≤
      ∑ l ∈ Finset.range K,
        if l < K then
          @ite ℝ (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω) (inst l) 1 0
        else 0 := by
  have hmed' : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y μ f l.1 ω) (hat_μ f ω) := by
    simpa only [corruptedBlockMean_self] using hmed
  simpa using mem_sum_blockSup_indicator_of_iSup_corrupted_median_ge hB
    (isBlockCorruptedAtMost_self K B 0 Y) hmed' ω (inst := inst) hsup

/-- Deterministic centering inclusion under contamination margin `Δ_o = 1/2 - n_o/K - ε_B`: if
every block indicator mean is at most `ε_B` and `(K : ℝ) / 2 - n_o ≤ ∑ l ∈ range K, Z l ω`, then
`1 / 2 - (n_o : ℝ) / K - ε_B ≤ (1 / K) * |∑ l ∈ range K, (Z l ω - ∫ Z l ∂μ)|`. -/
theorem centering_inclusion_of_sum_indicator_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K n_o : ℕ} [NeZero K] {Z : ℕ → Ω → ℝ} {ε_B : ℝ}
    (hmean : ∀ l < K, ∫ ω', Z l ω' ∂μ ≤ ε_B)
    {ω : Ω} (hsum : (K : ℝ) / 2 - (n_o : ℝ) ≤ ∑ l ∈ Finset.range K, Z l ω) :
    1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B ≤
      (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)| := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsum_mean : ∑ l ∈ Finset.range K, ∫ ω', Z l ω' ∂μ ≤ (K : ℝ) * ε_B :=
    (Finset.sum_le_sum fun l hl ↦ hmean l (Finset.mem_range.mp hl)).trans_eq (by simp)
  have hdiff : (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) ≤
      ∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ) := by
    rw [Finset.sum_sub_distrib]
    have hring : (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) =
        (K : ℝ) / 2 - (n_o : ℝ) - (K : ℝ) * ε_B := by field_simp [hK_pos.ne']
    linarith
  calc
    1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B
      = (1 / (K : ℝ)) * ((K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B)) := by
        field_simp [hK_pos.ne']
    _ ≤ (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)| :=
        mul_le_mul_of_nonneg_left (hdiff.trans (le_abs_self _)) (by positivity)

/-- Uncorrupted (`n_o = 0`) centering inclusion under margin `Δ = 1 / 2 - ε_B`. -/
theorem centering_inclusion_uncorrupted_of_sum_indicator_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} [NeZero K] {Z : ℕ → Ω → ℝ} {ε_B : ℝ}
    (hmean : ∀ l < K, ∫ ω', Z l ω' ∂μ ≤ ε_B)
    {ω : Ω} (hsum : (K : ℝ) / 2 ≤ ∑ l ∈ Finset.range K, Z l ω) :
    1 / 2 - ε_B ≤ (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)| := by
  simpa using centering_inclusion_of_sum_indicator_ge (n_o := 0) hmean (by simpa using hsum)

end DeterministicInclusions

/-! ### 3. Elementary Chebyshev Polynomial Bound for the MoM Process -/

section ChebyshevBound

private lemma variance_indicator_le_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) :
    Var[E.indicator (fun _ : Ω ↦ (1 : ℝ)); μ] ≤ 1 / 4 := by
  have hb : ∀ᵐ ω ∂μ, E.indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]
  refine (variance_le_sq_of_bounded hb (measurable_const.indicator hE).aemeasurable).trans_eq ?_
  norm_num

private lemma abs_cov_indicators_le_alphaMixing {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {A B : Set Ω} (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |cov[A.indicator (fun _ ↦ (1 : ℝ)), B.indicator (fun _ ↦ (1 : ℝ)); μ]| ≤
      alphaMixing mA mB μ := by
  have hAm : MeasurableSet A := hmA A hA
  have hBm : MeasurableSet B := hmB B hB
  let U : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let V : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hU_Lp : MemLp U 2 μ := MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [U]; by_cases hω : ω ∈ A <;> simp [hω])
  have hV_Lp : MemLp V 2 μ := MemLp.of_bound (measurable_const.indicator hBm).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [V]; by_cases hω : ω ∈ B <;> simp [hω])
  have hmul : (fun ω ↦ U ω * V ω) = (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [U, V, h1, h2]
  have hcov_eq : cov[U, V; μ] = μ.real (A ∩ B) - μ.real A * μ.real B := by
    rw [covariance_eq_sub hU_Lp hV_Lp]
    have hIU : ∫ ω, U ω ∂μ = μ.real A := by simp [U, integral_indicator hAm]
    have hIV : ∫ ω, V ω ∂μ = μ.real B := by simp [V, integral_indicator hBm]
    have hIUV : ∫ ω, (U * V) ω ∂μ = μ.real (A ∩ B) := by
      change ∫ ω, U ω * V ω ∂μ = μ.real (A ∩ B)
      rw [hmul, integral_indicator (hAm.inter hBm), setIntegral_const, smul_eq_mul, mul_one]
    rw [hIUV, hIU, hIV]
  rw [hcov_eq]
  exact le_alphaMixing hA hB

private lemma measurableSet_const_le_of {Ω : Type*} {m : MeasurableSpace Ω}
    {c : ℝ≥0∞} {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    MeasurableSet[m] {ω | c ≤ f ω} :=
  measurableSet_le measurable_const hf

private lemma measureReal_ge_le_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |X ω - ∫ ω', X ω' ∂μ|} ≤ Var[X; μ] / c ^ 2 := by
  rw [measureReal_def]
  have hnn : 0 ≤ Var[X; μ] / c ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hc)).trans_eq
    (ENNReal.toReal_ofReal hnn)

/-- Elementary Chebyshev polynomial tail bound for the uniform Median-of-Means process under
adversarial block contamination (`IsBlockCorruptedAtMost K B n_o Y Y_corr`), bounding the outer
probability of `{ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|}` by
`((1 / 4) + 2 * ∑ k ∈ range K, α^Y(k * B + 1)) / (K * Δ_o ^ 2)` where
`Δ_o = 1 / 2 - n_o / K - ε_B > 0`. -/
theorem measureReal_iSup_corrupted_median_ge_le_chebyshev
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y Y_corr : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    (hcorr : IsBlockCorruptedAtMost K B n_o Y Y_corr)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y_corr μ f l.1 ω) (hat_μ f ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) :
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ≤
      ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1)) /
        ((K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B) ^ 2) := by
  classical
  set Δ_o : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε_B
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let G (l : ℕ) : Set Ω := {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω}
  have hG_block (l : ℕ) : MeasurableSet[blockSigma B Y l] (G l) :=
    measurableSet_const_le_of (measurable_blockSupDiscrepancy_blockSigma hB hC_meas hS l)
  have hG_meas (l : ℕ) : MeasurableSet (G l) := (blockSigma_le hY_meas) (G l) (hG_block l)
  let Z (l : ℕ) : Ω → ℝ := if l < K then (G l).indicator (fun _ ↦ (1 : ℝ)) else 0
  have hZ_eq (l : ℕ) (hl : l < K) : Z l = (G l).indicator (fun _ ↦ (1 : ℝ)) := by
    dsimp only [Z]; simp only [hl, ↓reduceIte]
  have hZ_Lp (l : ℕ) (hl : l < K) : MemLp (Z l) 2 μ := by
    rw [hZ_eq l hl]
    exact MemLp.of_bound (measurable_const.indicator (hG_meas l)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ G l <;> simp [hω])
  have hZ_int (l : ℕ) (hl : l < K) : Integrable (Z l) μ := (hZ_Lp l hl).integrable one_le_two
  have hZ_mean (l : ℕ) (hl : l < K) : ∫ ω, Z l ω ∂μ ≤ ε_B := by
    rw [hZ_eq l hl, integral_indicator (hG_meas l), setIntegral_const, smul_eq_mul, mul_one]
    exact hblock l hl
  let S_Z : Ω → ℝ := ∑ l ∈ Finset.range K, Z l
  have hSZ_Lp : MemLp S_Z 2 μ := memLp_finsetSum' (Finset.range K) fun l hl ↦
    hZ_Lp l (Finset.mem_range.mp hl)
  have hSZ_mean (ω : Ω) : S_Z ω - ∫ ω', S_Z ω' ∂μ =
      ∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ) := by
    simp only [S_Z, Finset.sum_apply]
    rw [integral_finsetSum (Finset.range K) fun l hl ↦ hZ_int l (Finset.mem_range.mp hl),
      Finset.sum_sub_distrib]
  have hincl : {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ⊆
      {ω | (K : ℝ) * Δ_o ≤ |S_Z ω - ∫ ω', S_Z ω' ∂μ|} := by
    intro ω hω
    have h1 := mem_sum_blockSup_indicator_of_iSup_corrupted_median_ge hB hcorr hmed ω
      (inst := fun l ↦ Classical.propDecidable _) hω
    have hsum_Z : (∑ l ∈ Finset.range K, if l < K then
        @ite ℝ (ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω)
          (Classical.propDecidable _) 1 0 else 0) = ∑ l ∈ Finset.range K, Z l ω := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlK : l < K := Finset.mem_range.mp hl
      simp only [hlK, ↓reduceIte, hZ_eq l hlK, G, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> rfl
    have h2 := centering_inclusion_of_sum_indicator_ge hZ_mean (hsum_Z ▸ h1)
    rw [← hSZ_mean ω] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 hK_pos.le
    rwa [show (K : ℝ) * ((1 / (K : ℝ)) * |S_Z ω - ∫ ω', S_Z ω' ∂μ|) =
      |S_Z ω - ∫ ω', S_Z ω' ∂μ| by field_simp [hK_pos.ne']] at hmul
  have hvar_le : Var[S_Z; μ] ≤ (K : ℝ) *
      ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1)) := by
    have hcov_pair : ∀ i < K, ∀ j < K, i < j →
        cov[Z i, Z j; μ] ≤ natProcessAlphaMixing Y μ ((j - i - 1) * B + 1) := by
      intro i hi j hj hij
      rw [hZ_eq i hi, hZ_eq j hj]
      have hle_cov := (le_abs_self _).trans <| abs_cov_indicators_le_alphaMixing (μ := μ)
        (blockSigma_le hY_meas) (blockSigma_le hY_meas) (hG_block i) (hG_block j)
      have hfut : blockSigma B Y j ≤ natFutureSigma Y ((i + 1) * B + ((j - i - 1) * B + 1)) := by
        rw [show (i + 1) * B + ((j - i - 1) * B + 1) = j * B + 1 by
          rw [← Nat.add_assoc, ← Nat.add_mul, show (i + 1) + (j - i - 1) = j by omega]]
        exact blockSigma_le_natFutureSigma le_rfl
      exact hle_cov.trans <| (alphaMixing_mono (blockSigma_le_natPastSigma le_rfl) hfut).trans
        (alphaMixing_natPastSigma_natFutureSigma_le Y μ ((i + 1) * B) ((j - i - 1) * B + 1))
    have hind : ∀ m ≤ K, Var[∑ l ∈ Finset.range m, Z l; μ] ≤
        (m : ℝ) * ((1 / 4 : ℝ) +
          2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmK : m < K := Nat.lt_of_succ_le hm
        let Sm : Ω → ℝ := ∑ l ∈ Finset.range m, Z l
        have hSm_Lp : MemLp Sm 2 μ := memLp_finsetSum' (Finset.range m) fun l hl ↦
          hZ_Lp l ((Finset.mem_range.mp hl).trans hmK)
        rw [Finset.sum_range_succ Z m, variance_add hSm_Lp (hZ_Lp m hmK)]
        have hvar_Zm : Var[Z m; μ] ≤ 1 / 4 := by
          rw [hZ_eq m hmK]; exact variance_indicator_le_quarter (hG_meas m)
        have hcov_Sm : cov[Sm, Z m; μ] ≤
            ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1) := by
          rw [show Sm = ∑ l ∈ Finset.range m, Z l from rfl,
            covariance_sum_left' (fun l hl ↦ hZ_Lp l ((Finset.mem_range.mp hl).trans hmK))
              (hZ_Lp m hmK)]
          calc
            ∑ l ∈ Finset.range m, cov[Z l, Z m; μ]
              ≤ ∑ l ∈ Finset.range m, natProcessAlphaMixing Y μ ((m - l - 1) * B + 1) :=
                Finset.sum_le_sum fun l hl ↦
                  hcov_pair l ((Finset.mem_range.mp hl).trans hmK) m hmK (Finset.mem_range.mp hl)
            _ = ∑ k ∈ Finset.range m, natProcessAlphaMixing Y μ (k * B + 1) :=
                Finset.sum_nbij' (fun l ↦ m - 1 - l) (fun k ↦ m - 1 - k)
                  (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega)
                  (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
                  (fun l hl ↦ by rw [Finset.mem_range] at hl; omega)
                  (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
                  fun l hl ↦ by
                    rw [Finset.mem_range] at hl; rw [show m - l - 1 = m - 1 - l by omega]
            _ ≤ ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmK.le)
                  fun k _ _ ↦ natProcessAlphaMixing_nonneg Y μ (k * B + 1)
        have hih := ih hmK.le; push_cast; linarith
    exact hind K le_rfl
  calc
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|}
      ≤ μ.real {ω | (K : ℝ) * Δ_o ≤ |S_Z ω - ∫ ω', S_Z ω' ∂μ|} := measureReal_mono hincl
    _ ≤ Var[S_Z; μ] / ((K : ℝ) * Δ_o) ^ 2 :=
        measureReal_ge_le_variance_div_sq hSZ_Lp (mul_pos hK_pos hΔ)
    _ ≤ ((K : ℝ) * ((1 / 4 : ℝ) +
          2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1))) /
        ((K : ℝ) * Δ_o) ^ 2 := div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    _ = ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1)) /
        ((K : ℝ) * Δ_o ^ 2) := by field_simp [hK_pos.ne']

/-- Uncorrupted (`n_o = 0`) elementary Chebyshev polynomial tail bound for the uniform
Median-of-Means process (`Δ = 1 / 2 - ε_B > 0`). -/
theorem measureReal_iSup_median_ge_le_chebyshev
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K] (hB : 1 ≤ B) {δ ε_B : ℝ}
    {Y : ℕ → Ω → α} (hY_meas : ∀ n, Measurable (Y n))
    {C : Set (α → ℝ)} (hC_meas : ∀ f ∈ C, Measurable f)
    (hS : SatisfiesSeparabilityCond (Y 0) μ C)
    (hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ C l ω} ≤ ε_B)
    {hat_μ : (α → ℝ) → Ω → ℝ}
    (hmed : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ centeredBlockMean B Y μ f l.1 ω) (hat_μ f ω))
    (hΔ : 0 < 1 / 2 - ε_B) :
    μ.real {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} ≤
      ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing Y μ (k * B + 1)) /
        ((K : ℝ) * (1 / 2 - ε_B) ^ 2) := by
  have hmed' : ∀ f ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Y Y μ f l.1 ω) (hat_μ f ω) := by
    simpa only [corruptedBlockMean_self] using hmed
  simpa using measureReal_iSup_corrupted_median_ge_le_chebyshev hB hY_meas hC_meas hS hblock
    (isBlockCorruptedAtMost_self K B 0 Y) hmed' (by simpa using hΔ)

end ChebyshevBound

/-! ### 4. VC Counterexample to Dropping the Separability Condition `(S)` -/

section VCCounterexample

/-- Existence of a non-Borel measurable subset `A ⊆ Set.Icc (0 : ℝ) 1`, proved via the cardinality
bound `#{s : Set ℝ | MeasurableSet s} ≤ 𝔠 < 2 ^ 𝔠 = #(Set (Set.Icc (0 : ℝ) 1))`. -/
theorem exists_nonBorel_subset_Icc_zero_one :
    ∃ A : Set ℝ, A ⊆ Set.Icc (0 : ℝ) 1 ∧ ¬ MeasurableSet A := by
  have hborel_card : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
    let gen : Set (Set ℝ) := ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Set.Ioo (a : ℝ) (b : ℝ)}
    have hgen_card : #gen ≤ 𝔠 := by
      let f : ℚ × ℚ → Set ℝ := fun p ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)
      have hsub : gen ⊆ Set.range f := by
        rintro s hs
        simp only [gen, Set.mem_iUnion, Set.mem_singleton_iff] at hs
        rcases hs with ⟨a, b, _, rfl⟩
        exact ⟨(a, b), rfl⟩
      calc
        #gen ≤ #(Set.range f) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(ℚ × ℚ) := Cardinal.mk_range_le
        _ = ℵ₀ := by simp
        _ ≤ 𝔠 := Cardinal.aleph0_le_continuum
    have heq_borel : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom gen :=
      BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioo_rat
    have hcard_gen : #{t : Set ℝ | @MeasurableSet ℝ (MeasurableSpace.generateFrom gen) t} ≤ 𝔠 :=
      MeasurableSpace.cardinal_measurableSet_le_continuum hgen_card
    rwa [← heq_borel] at hcard_gen
  have hpow_gt : 𝔠 < #(Set (Set.Icc (0 : ℝ) 1)) := by
    rw [Cardinal.mk_set, Cardinal.mk_Icc_real zero_lt_one]
    exact Cardinal.cantor 𝔠
  by_contra h_all
  push Not at h_all
  let φ : Set (Set.Icc (0 : ℝ) 1) → {t : Set ℝ | MeasurableSet t} :=
    fun s ↦ ⟨Subtype.val '' s, h_all (Subtype.val '' s) (Subtype.coe_image_subset _ _)⟩
  have hinj : Function.Injective φ := fun s₁ s₂ h ↦
    (Set.image_injective.mpr Subtype.coe_injective) (congrArg Subtype.val h)
  exact hpow_gt.not_ge ((Cardinal.mk_le_of_injective hinj).trans hborel_card)

/-- Explicit VC-dimension-1 counterexample showing that neither `HasVCDimLe _ 1` nor
$L^\infty(\mu)$-density suffices for `SatisfiesSeparabilityCond` or supremum measurability:
on `Ω = ℝ` with `μ = volume.restrict (Set.Icc 0 1)` (`[IsProbabilityMeasure μ]`,
`[NullSingletonClass μ]`), for any non-Borel `A ⊆ Set.Icc 0 1`, the singleton family
`S_A = (fun a ↦ {a}) '' A` has `HasVCDimLe S_A 1`, every `f ∈ C_A ∪ {0}` (`C_A` = indicators of
`S_A`) satisfies `f =ᵐ[μ] 0` (so `{0}` is $L^\infty(\mu)$-dense in `C_A ∪ {0}`), yet the pointwise
supremum `ω ↦ ⨆ f ∈ C_A ∪ {0}, ENNReal.ofReal (f ω)` equals `A.indicator 1` (composed with
`ENNReal.ofReal`) and is not Borel measurable
(hence `¬ SatisfiesSeparabilityCond id μ (C_A ∪ {0})`). -/
theorem vc_counterexample_to_measurability :
    ∃ A : Set ℝ, A ⊆ Set.Icc (0 : ℝ) 1 ∧ ¬ MeasurableSet A ∧
      let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      let S_A : Set (Set ℝ) := (fun a ↦ {a}) '' A
      let C : Set (ℝ → ℝ) := indicatorClass S_A ∪ {(0 : ℝ → ℝ)}
      IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ HasVCDimLe S_A 1 ∧
        (∀ f ∈ C, f =ᵐ[μ] (0 : ℝ → ℝ) ∧ eLpNorm (f - 0) ⊤ μ = 0) ∧
        (∀ ω : ℝ, (⨆ f ∈ C, ENNReal.ofReal (f ω)) = ENNReal.ofReal (A.indicator 1 ω)) ∧
        ¬ Measurable (fun ω : ℝ ↦ ⨆ f ∈ C, ENNReal.ofReal (f ω)) ∧
        ¬ SatisfiesSeparabilityCond (id : ℝ → ℝ) μ C := by
  obtain ⟨A, hA_sub, hA_nonmeas⟩ := exists_nonBorel_subset_Icc_zero_one
  refine ⟨A, hA_sub, hA_nonmeas, ?_⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let S_A : Set (Set ℝ) := (fun a ↦ {a}) '' A
  let C : Set (ℝ → ℝ) := indicatorClass S_A ∪ {(0 : ℝ → ℝ)}
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμ_atom : NullSingletonClass μ := inferInstance
  have hVC : HasVCDimLe S_A 1 := by
    intro S hS hshat
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
    rw [Finset.coe_insert, Finset.coe_singleton] at hshat
    obtain ⟨D, ⟨a, _, rfl⟩, hD_eq⟩ := hshat (Set.Subset.rfl : ({x, y} : Set ℝ) ⊆ {x, y})
    have hx : x ∈ ({x, y} : Set ℝ) ∩ {a} := hD_eq.symm ▸ Set.mem_insert x {y}
    have hy : y ∈ ({x, y} : Set ℝ) ∩ {a} := hD_eq.symm ▸ Set.mem_insert_of_mem x rfl
    rw [Set.mem_inter_iff, Set.mem_singleton_iff] at hx hy
    exact hxy (hx.2.trans hy.2.symm)
  have hae : ∀ f ∈ C, f =ᵐ[μ] (0 : ℝ → ℝ) ∧ eLpNorm (f - 0) ⊤ μ = 0 := by
    intro f hf
    have hf0 : f =ᵐ[μ] (0 : ℝ → ℝ) := by
      rcases hf with hf_ind | hf_zero
      · obtain ⟨D, ⟨a, _, rfl⟩, rfl⟩ := mem_indicatorClass_iff.mp hf_ind
        filter_upwards [Measure.ae_ne μ a] with ω hω
        change ({a} : Set ℝ).indicator (1 : ℝ → ℝ) ω = 0
        rw [Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hω)]
      · rw [Set.mem_singleton_iff.mp hf_zero]
    exact ⟨hf0, by rw [eLpNorm_eq_zero_iff (by norm_num)]; simpa only [sub_zero] using hf0⟩
  have hsup_eq : ∀ ω : ℝ, (⨆ f ∈ C, ENNReal.ofReal (f ω)) = ENNReal.ofReal (A.indicator 1 ω) := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun f hf ↦ ?_
      rcases hf with hf_ind | hf_zero
      · obtain ⟨D, ⟨a, haA, rfl⟩, rfl⟩ := mem_indicatorClass_iff.mp hf_ind
        by_cases hωa : ω = a
        · subst hωa; simp [Set.indicator_of_mem haA]
        · change ENNReal.ofReal (({a} : Set ℝ).indicator (1 : ℝ → ℝ) ω) ≤ _
          rw [Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hωa)]; simp
      · rw [Set.mem_singleton_iff.mp hf_zero]; simp
    · by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA, Pi.one_apply]
        exact le_iSup₂_of_le (({ω} : Set ℝ).indicator (1 : ℝ → ℝ))
          (Or.inl (indicator_mem_indicatorClass ⟨ω, hωA, rfl⟩)) (by simp)
      · rw [Set.indicator_of_notMem hωA, ENNReal.ofReal_zero]; exact bot_le
  have hnot_meas : ¬ Measurable (fun ω : ℝ ↦ ⨆ f ∈ C, ENNReal.ofReal (f ω)) := by
    intro hmeas
    have hpre : {ω : ℝ | (⨆ f ∈ C, ENNReal.ofReal (f ω)) = 1} = A := by
      ext ω; rw [Set.mem_ofPred_eq, hsup_eq ω]; by_cases hωA : ω ∈ A <;> simp [hωA]
    exact hA_nonmeas (hpre ▸ hmeas (MeasurableSet.singleton 1))
  have hnot_sep : ¬ SatisfiesSeparabilityCond (id : ℝ → ℝ) μ C := by
    intro hS
    obtain ⟨C₀, hC₀_sub, hC₀_cnt, happrox⟩ := satisfiesSeparabilityCond_iff.mp hS
    have hsup_cnt : (fun ω : ℝ ↦ ⨆ f ∈ C, ENNReal.ofReal (f ω)) =
        fun ω : ℝ ↦ ⨆ g ∈ C₀, ENNReal.ofReal (g ω) := by
      ext ω
      refine le_antisymm ?_ (iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hC₀_sub hg) le_rfl)
      refine iSup₂_le fun f hf ↦ ?_
      obtain ⟨g, hg_mem, hpt, _⟩ := happrox f hf
      exact le_of_tendsto' (ENNReal.tendsto_ofReal (hpt ω)) fun m ↦
        le_iSup₂_of_le (g m) (hg_mem m) le_rfl
    have hmeas_C₀ : ∀ g ∈ C₀, Measurable (fun ω : ℝ ↦ ENNReal.ofReal (g ω)) := by
      intro g hg
      rcases hC₀_sub hg with hg_ind | hg_zero
      · obtain ⟨D, ⟨a, _, rfl⟩, rfl⟩ := mem_indicatorClass_iff.mp hg_ind
        exact ENNReal.measurable_ofReal.comp
          (measurable_one.indicator (MeasurableSet.singleton a))
      · rw [Set.mem_singleton_iff.mp hg_zero]
        exact ENNReal.measurable_ofReal.comp measurable_const
    have : Countable C₀ := hC₀_cnt.to_subtype
    have hmeas_sup : Measurable (fun ω : ℝ ↦ ⨆ f ∈ C, ENNReal.ofReal (f ω)) := by
      have hsub : (fun ω : ℝ ↦ ⨆ g ∈ C₀, ENNReal.ofReal (g ω)) =
          fun ω ↦ ⨆ g : C₀, ENNReal.ofReal (g.1 ω) := by
        ext ω; simp only [iSup_subtype]
      rw [hsup_cnt, hsub]
      exact Measurable.iSup fun g ↦ hmeas_C₀ g.1 g.2
    exact hnot_meas hmeas_sup
  exact ⟨hμ_prob, hμ_atom, hVC, hae, hsup_eq, hnot_meas, hnot_sep⟩

end VCCounterexample

end Papers.arxiv_2610_15974
