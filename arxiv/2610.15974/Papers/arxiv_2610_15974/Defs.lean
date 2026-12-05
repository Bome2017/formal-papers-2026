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

public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Papers.arxiv_2610_15974.SampleMedian

/-!
# Sample Medians, Block Processes, Separability, and Adversarial Contamination

This module establishes the foundational definitions and structural lemmas for the Median-of-Means
(MoM) estimator and uniform Median-of-Means process on $\alpha$-mixing sequences in
`arXiv:2610.15974v1`:

1. **General sample medians and deterministic majority counting**: the predicate
   `Papers.«arxiv-2610.15974».IsSampleMedian`, its characterization between the two central order
   statistics, the lower sample median `Papers.«arxiv-2610.15974».lowerSampleMedian` and its infimum
   representation, affine equivariance, Lipschitz continuity, measurability, majority exceedance
   counting, strict-majority subset bracketing, and two-block sharpness.
2. **Sequential block averages, block $\sigma$-algebras, mixing transfer, and Rio's bound**:
   `Papers.«arxiv-2610.15974».seqBlockAvg`, `Papers.«arxiv-2610.15974».blockSigma`, transfer of
   strong mixing
   coefficients from an underlying process to block-measurable sequences via
   `Papers.«arxiv-2610.15974».natProcessAlphaMixing_of_blockSigma_measurable`, and the
   exponential-plus-
   mixing concentration quantity `Papers.«arxiv-2610.15974».rioBound`.
3. **Centered block means, separability, adversarial block contamination, mixing sums, and outer
   probability**: `Papers.«arxiv-2610.15974».centeredBlockMean`, the pointwise-and-mean separability
   condition `Papers.«arxiv-2610.15974».SatisfiesSeparabilityCond` together with its countable,
   uniformly
   dense, separable-continuous, and dominated-convergence sufficient criteria, the adversarial
   corruption predicate `Papers.«arxiv-2610.15974».IsBlockCorruptedAtMost`, partial and total mixing
   sums
   `Papers.«arxiv-2610.15974».partialMixingSum` and `Papers.«arxiv-2610.15974».totalMixingSum`, and
   the
   measurable-cover characterization of outer probability
   `Papers.«arxiv-2610.15974».measureReal_eq_iInf_measurableSet`.

## Main declarations

- `Papers.«arxiv-2610.15974».IsSampleMedian`,
  `Papers.«arxiv-2610.15974».isSampleMedian_iff_orderStatistic_le`:
  characterization of arbitrary sample medians via half-sample exceedance counts and central order
  statistics.
- `Papers.«arxiv-2610.15974».lowerSampleMedian`,
  `Papers.«arxiv-2610.15974».lowerSampleMedian_eq_sInf`,
  `Papers.«arxiv-2610.15974».abs_lowerSampleMedian_sub_le`,
  `Papers.«arxiv-2610.15974».continuous_lowerSampleMedian`,
  `Papers.«arxiv-2610.15974».measurable_lowerSampleMedian`: the lower sample median and its
  analytical
  properties.
- `Papers.«arxiv-2610.15974».half_le_card_abs_ge_of_isSampleMedian`,
  `Papers.«arxiv-2610.15974».half_le_card_abs_sub_ge_of_isSampleMedian`,
  `Papers.«arxiv-2610.15974».half_le_card_abs_gt_of_isSampleMedian`,
  `Papers.«arxiv-2610.15974».abs_le_of_isSampleMedian_of_card_abs_gt_lt`,
  `Papers.«arxiv-2610.15974».inf_le_and_le_sup_of_isSampleMedian_of_half_lt_card`,
  `Papers.«arxiv-2610.15974».abs_sub_le_sum_of_isSampleMedian_of_half_lt_card`,
  `Papers.«arxiv-2610.15974».exists_isSampleMedian_fin_two_sharpness`: deterministic majority
  counting,
  strict-majority subset bracketing, and sharpness witness.
- `Papers.«arxiv-2610.15974».seqBlockAvg`, `Papers.«arxiv-2610.15974».blockSigma`,
  `Papers.«arxiv-2610.15974».natProcessAlphaMixing_of_blockSigma_measurable`: block averages, block
  $\sigma$-algebras, and strong mixing transfer across blocks.
- `Papers.«arxiv-2610.15974».rioBound`, `Papers.«arxiv-2610.15974».rioBound_nonneg`,
  `Papers.«arxiv-2610.15974».rioBound_mono_right`, `Papers.«arxiv-2610.15974».rioBound_anti_left`:
  Rio's deviation
  bound expression and its monotonicity properties.
- `Papers.«arxiv-2610.15974».centeredBlockMean`,
  `Papers.«arxiv-2610.15974».SatisfiesSeparabilityCond`,
  `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_countable`,
  `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_uniform_dense`,
  `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_separable_continuous`,
  `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_separable_dominated`: centered block
  empirical
  means and sufficient conditions for empirical-process separability.
- `Papers.«arxiv-2610.15974».IsBlockCorruptedAtMost`,
  `Papers.«arxiv-2610.15974».isBlockCorruptedAtMost_of_finset`,
  `Papers.«arxiv-2610.15974».isBlockCorruptedAtMost_of_sample_outliers`,
  `Papers.«arxiv-2610.15974».half_lt_card_uncorrupted_of_isBlockCorruptedAtMost`: adversarial block
  and
  sample outlier contamination and strict-majority uncorrupted block counts.
- `Papers.«arxiv-2610.15974».partialMixingSum`, `Papers.«arxiv-2610.15974».totalMixingSum`,
  `Papers.«arxiv-2610.15974».partialMixingSum_le_totalMixingSum`,
  `Papers.«arxiv-2610.15974».measureReal_eq_iInf_measurableSet`: partial and total $\alpha$-mixing
  sums and
  outer probability measurable-envelope formula.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`):
- `\label{eq:movAvg}`: `seqBlockAvg`, `seqBlockAvg_def`, `seqBlockAvg_apply`, `blockSigma`,
  `blockSigma_def`, `measurable_coord_blockSigma`, `measurable_seqBlockAvg_blockSigma`,
  `blockSigma_le`, `blockSigma_le_natPastSigma`, `blockSigma_le_natFutureSigma`.
- `\label{eq:MoM}` and `\label{thm:MoMproc}`: `IsSampleMedian`, `isSampleMedian_def`,
  `isSampleMedian_iff`, `isSampleMedian_iff_orderStatistic_le`, `lowerSampleMedian`,
  `lowerSampleMedian_def`, `isSampleMedian_lowerSampleMedian`, `isSampleMedian_centralSampleMedian`,
  `lowerSampleMedian_eq_sInf`, `lowerSampleMedian_const`, `lowerSampleMedian_comp_perm`,
  `lowerSampleMedian_mono`, `lowerSampleMedian_affine`, `lowerSampleMedian_add_const`,
  `lowerSampleMedian_sub_const`, `lowerSampleMedian_smul_nonneg`,
  `le_lowerSampleMedian_of_forall_le`, `lowerSampleMedian_le_of_forall_le`,
  `abs_lowerSampleMedian_sub_le`, `continuous_lowerSampleMedian`, `measurable_lowerSampleMedian`,
  `half_le_card_abs_ge_of_isSampleMedian`, `half_le_card_abs_sub_ge_of_isSampleMedian`,
  `half_le_card_abs_gt_of_isSampleMedian`, `abs_le_of_isSampleMedian_of_card_abs_gt_lt`,
  `exists_isSampleMedian_fin_two_sharpness`, `natProcessAlphaMixing_of_blockSigma_measurable`,
  `measureReal_eq_iInf_measurableSet`.
- `\label{eq:Rbound}`: `rioBound`, `rioBound_def`, `rioBound_apply`, `rioBound_nonneg`,
  `rioBound_mono_right`, `rioBound_anti_left`.
- `\label{eq:S}` and `\label{lem:meas}`: `centeredBlockMean`, `centeredBlockMean_def`,
  `centeredBlockMean_apply`, `centeredBlockMean_eq_seqBlockAvg_sub`, `centeredBlockMean_add`,
  `centeredBlockMean_sub`, `centeredBlockMean_const_mul`, `measurable_centeredBlockMean_blockSigma`,
  `SatisfiesSeparabilityCond`, `satisfiesSeparabilityCond_def`, `satisfiesSeparabilityCond_iff`,
  `satisfiesSeparabilityCond_of_countable`, `satisfiesSeparabilityCond_of_uniform_dense`,
  `satisfiesSeparabilityCond_of_separable_continuous`,
  `satisfiesSeparabilityCond_of_separable_dominated`.
- `\label{cor:contamination}`: `IsBlockCorruptedAtMost`, `isBlockCorruptedAtMost_def`,
  `isBlockCorruptedAtMost_iff`, `isBlockCorruptedAtMost_iff_of_decidable`,
  `isBlockCorruptedAtMost_self`, `IsBlockCorruptedAtMost.mono`, `isBlockCorruptedAtMost_of_finset`,
  `isBlockCorruptedAtMost_of_sample_outliers`,
  `half_lt_card_uncorrupted_of_isBlockCorruptedAtMost`.
- `\label{lem:block}`: `partialMixingSum`, `partialMixingSum_def`, `partialMixingSum_apply`,
  `totalMixingSum`, `totalMixingSum_def`, `totalMixingSum_apply`, `partialMixingSum_nonneg`,
  `partialMixingSum_mono`, `partialMixingSum_le_totalMixingSum`.
- `\label{prop:KDEL1}`: `inf_le_and_le_sup_of_isSampleMedian_of_half_lt_card`,
  `abs_sub_le_sum_of_isSampleMedian_of_half_lt_card`.

-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section BlockProcessesAndRioBound

/-- Sequential block-average process $\mu_k = B^{-1} \sum_{l=1}^B X_{kB+l}$ of block size `B`
associated with an $\mathbb{N}$-indexed real-valued process `X`. -/
noncomputable def seqBlockAvg {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (B : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 B, X (k * B + l) ω

/-- Definitional equality for `Papers.«arxiv-2610.15974».seqBlockAvg`. -/
lemma seqBlockAvg_def {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) :
    seqBlockAvg B X = fun k ω ↦ (B : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 B, X (k * B + l) ω :=
  rfl

@[simp, grind =]
lemma seqBlockAvg_apply {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    seqBlockAvg B X k ω = (B : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 B, X (k * B + l) ω :=
  rfl

/-- The $\sigma$-algebra $\sigma(Y_{lB+1}, \dots, Y_{lB+B})$ generated by the `l`-th consecutive
block of size `B` of an $\mathbb{N}$-indexed process `Y`. -/
@[instance_reducible]
def blockSigma {Ω α : Type*} [MeasurableSpace α] (B : ℕ) (Y : ℕ → Ω → α) (l : ℕ) :
    MeasurableSpace Ω :=
  ⨆ j ∈ Finset.Icc 1 B, MeasurableSpace.comap (Y (l * B + j)) inferInstance

/-- Definitional equality for `Papers.«arxiv-2610.15974».blockSigma`. -/
lemma blockSigma_def {Ω α : Type*} [MeasurableSpace α] (B : ℕ) (Y : ℕ → Ω → α) (l : ℕ) :
    blockSigma B Y l =
      ⨆ j ∈ Finset.Icc 1 B, MeasurableSpace.comap (Y (l * B + j)) inferInstance :=
  rfl

/-- Every coordinate `Y (l * B + j)` with `j ∈ Finset.Icc 1 B` is measurable with respect to
`blockSigma B Y l`. -/
lemma measurable_coord_blockSigma {Ω α : Type*} [MeasurableSpace α] {B : ℕ}
    {Y : ℕ → Ω → α} {l j : ℕ} (hj : j ∈ Finset.Icc 1 B) :
    Measurable[blockSigma B Y l] (Y (l * B + j)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.Icc 1 B) ↦
    MeasurableSpace.comap (Y (l * B + j)) inferInstance) j hj)

private lemma measurable_finset_sum_real {Ω ι : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Measurable[m] (g i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact @measurable_const ℝ Ω _ m 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact @Measurable.add ℝ Ω _ _ m _ _ _ (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The `l`-th block average `seqBlockAvg B X l` is measurable with respect to `blockSigma B X l`.
-/
theorem measurable_seqBlockAvg_blockSigma {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (l : ℕ) :
    Measurable[blockSigma B X l] (seqBlockAvg B X l) := by
  let m : MeasurableSpace Ω := blockSigma B X l
  change Measurable[m] (fun ω ↦ (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, X (l * B + j) ω)
  exact (measurable_const_mul (B : ℝ)⁻¹).comp
    (measurable_finset_sum_real (Finset.Icc 1 B) fun j hj ↦
      measurable_coord_blockSigma (Y := X) (l := l) hj)

/-- If every coordinate `Y n` is measurable on `(Ω, mΩ)`, then `blockSigma B Y l ≤ mΩ`. -/
lemma blockSigma_le {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {B l : ℕ} {Y : ℕ → Ω → α} (hY : ∀ n, Measurable (Y n)) :
    blockSigma B Y l ≤ mΩ :=
  iSup₂_le fun j _ ↦ (hY (l * B + j)).comap_le

/-- For `l ≤ k`, the `l`-th block $\sigma$-algebra `blockSigma B Y l` is contained in the past
$\sigma$-algebra `natPastSigma Y ((k + 1) * B)`. -/
lemma blockSigma_le_natPastSigma {Ω α : Type*} [MeasurableSpace α]
    {B : ℕ} {Y : ℕ → Ω → α} {l k : ℕ} (hlk : l ≤ k) :
    blockSigma B Y l ≤ natPastSigma Y ((k + 1) * B) := by
  refine iSup₂_le fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hle : l * B + j ≤ (k + 1) * B := by
    calc l * B + j ≤ k * B + B := Nat.add_le_add (Nat.mul_le_mul_right B hlk) hj.2
      _ = (k + 1) * B := by ring
  exact (measurable_natPastSigma_of_le Y hle).comap_le

/-- For `k ≤ l`, the `l`-th block $\sigma$-algebra `blockSigma B Y l` is contained in the future
$\sigma$-algebra `natFutureSigma Y (k * B + 1)`. -/
lemma blockSigma_le_natFutureSigma {Ω α : Type*} [MeasurableSpace α]
    {B : ℕ} {Y : ℕ → Ω → α} {k l : ℕ} (hkl : k ≤ l) :
    blockSigma B Y l ≤ natFutureSigma Y (k * B + 1) := by
  refine iSup₂_le fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact (measurable_natFutureSigma_of_le Y
    (Nat.add_le_add (Nat.mul_le_mul_right B hkl) hj.1)).comap_le

/-- Transfer of measurability and strong ($\alpha$-) mixing coefficients from a process `Y` to a
finite block-measurable sequence `Z` supported on `{0, ..., K - 1}`: if `Z l` is
`blockSigma B Y l`-measurable for `l < K` and vanishes for `l ≥ K`, then every `Z l` is measurable
and `α^Z(q) ≤ α^Y((q - 1) B + 1) ≤ α^Y((q - 1) B)` for all `q ≥ 1`. -/
theorem natProcessAlphaMixing_of_blockSigma_measurable
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B K : ℕ}
    {Y : ℕ → Ω → α} (hY : ∀ n, Measurable (Y n))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ l < K, Measurable[blockSigma B Y l] (Z l))
    (hZ_zero : ∀ l ≥ K, ∀ ω, Z l ω = 0) :
    (∀ l, Measurable (Z l)) ∧
      (∀ q, 1 ≤ q →
        natProcessAlphaMixing Z μ q ≤ natProcessAlphaMixing Y μ ((q - 1) * B + 1) ∧
          natProcessAlphaMixing Z μ q ≤ natProcessAlphaMixing Y μ ((q - 1) * B)) ∧
      (∀ q,
        natProcessAlphaMixing Z μ (q + 1) ≤ natProcessAlphaMixing Y μ (q * B + 1) ∧
          natProcessAlphaMixing Z μ (q + 1) ≤ natProcessAlphaMixing Y μ (q * B)) := by
  have hZ : ∀ l, Measurable (Z l) := fun l ↦ by
    by_cases hl : l < K
    · exact (hZ_meas l hl).mono (blockSigma_le hY) le_rfl
    · rw [show Z l = fun _ ↦ 0 from funext (hZ_zero l (not_lt.mp hl))]
      exact measurable_const
  have hq_gen : ∀ q, 1 ≤ q →
      natProcessAlphaMixing Z μ q ≤ natProcessAlphaMixing Y μ ((q - 1) * B + 1) ∧
        natProcessAlphaMixing Z μ q ≤ natProcessAlphaMixing Y μ ((q - 1) * B) := by
    intro q hq
    have hmain : natProcessAlphaMixing Z μ q ≤ natProcessAlphaMixing Y μ ((q - 1) * B + 1) := by
      refine natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_
      have hpast : natPastSigma Z t ≤ natPastSigma Y ((t + 1) * B) := by
        rw [natPastSigma_def]
        refine sSup_le fun m ⟨l, hlt, hm⟩ ↦ ?_
        subst hm
        by_cases hlK : l < K
        · exact (hZ_meas l hlK).comap_le.trans (blockSigma_le_natPastSigma hlt)
        · rw [show Z l = fun _ ↦ 0 from funext (hZ_zero l (not_lt.mp hlK))]
          exact (@measurable_const ℝ Ω _ ⊥ 0).comap_le.trans bot_le
      have hfut : natFutureSigma Z (t + q) ≤ natFutureSigma Y ((t + q) * B + 1) := by
        rw [natFutureSigma_def]
        refine sSup_le fun m ⟨l, htl, hm⟩ ↦ ?_
        subst hm
        by_cases hlK : l < K
        · exact (hZ_meas l hlK).comap_le.trans (blockSigma_le_natFutureSigma htl)
        · rw [show Z l = fun _ ↦ 0 from funext (hZ_zero l (not_lt.mp hlK))]
          exact (@measurable_const ℝ Ω _ ⊥ 0).comap_le.trans bot_le
      have hidx : (t + q) * B + 1 = (t + 1) * B + ((q - 1) * B + 1) := by
        rw [show t + q = (t + 1) + (q - 1) by omega, Nat.add_mul, Nat.add_assoc]
      rw [hidx] at hfut
      exact (alphaMixing_mono hpast hfut).trans
        (alphaMixing_natPastSigma_natFutureSigma_le Y μ ((t + 1) * B) ((q - 1) * B + 1))
    exact ⟨hmain, hmain.trans (natProcessAlphaMixing_anti Y μ (Nat.le_succ _))⟩
  exact ⟨hZ, hq_gen, fun q ↦ by simpa using hq_gen (q + 1) (Nat.le_add_left 1 q)⟩

/-- Rio's concentration bound expression
`R_{K,q}(Δ, t) = 4 exp(-(Δ K / (7 q)) log(1 + (2/7) Δ K / (K + q))) + (28 / Δ) t` for `K` blocks,
lag parameter `q`, margin `Δ`, and mixing term `t`. -/
noncomputable def rioBound (K q : ℕ) (Δ t : ℝ) : ℝ :=
  4 * Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
    Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) + (28 / Δ) * t

/-- Definitional equality for `Papers.«arxiv-2610.15974».rioBound`. -/
lemma rioBound_def (K q : ℕ) :
    rioBound K q = fun Δ t ↦
      4 * Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
        Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) + (28 / Δ) * t :=
  rfl

@[simp, grind =]
lemma rioBound_apply (K q : ℕ) (Δ t : ℝ) :
    rioBound K q Δ t =
      4 * Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
        Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) + (28 / Δ) * t :=
  rfl

/-- Nonnegativity of `rioBound K q Δ t` for `0 < Δ` and `0 ≤ t`. -/
theorem rioBound_nonneg {K q : ℕ} {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    0 ≤ rioBound K q Δ t := by
  rw [rioBound_apply]
  positivity

/-- Monotonicity of `rioBound K q Δ t` in its mixing argument `t` when `0 < Δ`. -/
theorem rioBound_mono_right {K q : ℕ} {Δ t₁ t₂ : ℝ} (hΔ : 0 < Δ) (ht : t₁ ≤ t₂) :
    rioBound K q Δ t₁ ≤ rioBound K q Δ t₂ := by
  rw [rioBound_apply, rioBound_apply]
  gcongr

/-- Antitonicity of `rioBound K q Δ t` in its margin argument `Δ` for `0 < Δ₁ ≤ Δ₂` and `0 ≤ t`. -/
theorem rioBound_anti_left {K q : ℕ} {Δ₁ Δ₂ t : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₂) (ht : 0 ≤ t) :
    rioBound K q Δ₂ t ≤ rioBound K q Δ₁ t := by
  rw [rioBound_apply, rioBound_apply]
  set u₁ : ℝ := (2 / 7 : ℝ) * Δ₁ * (K : ℝ) / ((K : ℝ) + (q : ℝ))
  set u₂ : ℝ := (2 / 7 : ℝ) * Δ₂ * (K : ℝ) / ((K : ℝ) + (q : ℝ))
  have hu₁_nn : 0 ≤ u₁ := by positivity
  have hu_le : u₁ ≤ u₂ := by dsimp only [u₁, u₂]; gcongr
  have hsecond : (28 / Δ₂) * t ≤ (28 / Δ₁) * t :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hΔ₁ hΔ) ht
  have hfirst :
      Real.exp (-(Δ₂ * (K : ℝ)) / (7 * (q : ℝ)) * Real.log (1 + u₂)) ≤
        Real.exp (-(Δ₁ * (K : ℝ)) / (7 * (q : ℝ)) * Real.log (1 + u₁)) := by
    rw [Real.exp_le_exp]
    have hcoef_nn : 0 ≤ (Δ₁ * (K : ℝ)) / (7 * (q : ℝ)) := by positivity
    have hcoef_le : (Δ₁ * (K : ℝ)) / (7 * (q : ℝ)) ≤ (Δ₂ * (K : ℝ)) / (7 * (q : ℝ)) := by
      gcongr
    have hlog_le : Real.log (1 + u₁) ≤ Real.log (1 + u₂) :=
      Real.log_le_log (by linarith) (by linarith)
    have hprod := mul_le_mul hcoef_le hlog_le (Real.log_nonneg (by linarith))
      (hcoef_nn.trans hcoef_le)
    simpa only [neg_div, neg_mul] using neg_le_neg hprod
  linarith

end BlockProcessesAndRioBound

/-! ### 3. Centered Block Means, Separability Condition, Contamination, and Mixing Sums -/

section CenteredBlockMeanAndSeparability

/-- Centered `l`-th block empirical mean
`μ_l(f)(ω) = B⁻¹ ∑_{j=1}^B f(Y_{lB+j}(ω)) - ∫ f(Y_0) dμ` of a function `f : α → ℝ` along a
process `Y` with respect to `μ`. -/
noncomputable def centeredBlockMean {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ

/-- Definitional equality for `Papers.«arxiv-2610.15974».centeredBlockMean`. -/
lemma centeredBlockMean_def {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) :
    centeredBlockMean B Y μ f = fun l ω ↦
      ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ :=
  rfl

@[simp, grind =]
lemma centeredBlockMean_apply {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) (l : ℕ) (ω : Ω) :
    centeredBlockMean B Y μ f l ω =
      ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ :=
  rfl

/-- Representation of `centeredBlockMean` via `seqBlockAvg` minus the reference expectation. -/
lemma centeredBlockMean_eq_seqBlockAvg_sub {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (f : α → ℝ) (l : ℕ) (ω : Ω) :
    centeredBlockMean B Y μ f l ω =
      seqBlockAvg B (fun n ω' ↦ f (Y n ω')) l ω - ∫ ω', f (Y 0 ω') ∂μ :=
  rfl

/-- Additivity of `centeredBlockMean` for functions `f, g` whose compositions with `Y 0` are
`μ`-integrable. -/
theorem centeredBlockMean_add {Ω α : Type*} [MeasurableSpace Ω]
    {B : ℕ} {Y : ℕ → Ω → α} {μ : Measure Ω} {f g : α → ℝ}
    (hf : Integrable (fun ω ↦ f (Y 0 ω)) μ) (hg : Integrable (fun ω ↦ g (Y 0 ω)) μ)
    (l : ℕ) (ω : Ω) :
    centeredBlockMean B Y μ (f + g) l ω =
      centeredBlockMean B Y μ f l ω + centeredBlockMean B Y μ g l ω := by
  simp only [centeredBlockMean_apply, Pi.add_apply, Finset.sum_add_distrib]
  rw [integral_add hf hg]
  ring

/-- Subtractivity of `centeredBlockMean` for functions `f, g` whose compositions with `Y 0` are
`μ`-integrable. -/
theorem centeredBlockMean_sub {Ω α : Type*} [MeasurableSpace Ω]
    {B : ℕ} {Y : ℕ → Ω → α} {μ : Measure Ω} {f g : α → ℝ}
    (hf : Integrable (fun ω ↦ f (Y 0 ω)) μ) (hg : Integrable (fun ω ↦ g (Y 0 ω)) μ)
    (l : ℕ) (ω : Ω) :
    centeredBlockMean B Y μ (f - g) l ω =
      centeredBlockMean B Y μ f l ω - centeredBlockMean B Y μ g l ω := by
  simp only [centeredBlockMean_apply, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [integral_sub hf hg]
  ring

/-- Scalar homogeneity of `centeredBlockMean` under multiplication by any real constant `c`. -/
theorem centeredBlockMean_const_mul {Ω α : Type*} [MeasurableSpace Ω]
    (B : ℕ) (Y : ℕ → Ω → α) (μ : Measure Ω) (c : ℝ) (f : α → ℝ) (l : ℕ) (ω : Ω) :
    centeredBlockMean B Y μ (fun y ↦ c * f y) l ω = c * centeredBlockMean B Y μ f l ω := by
  simp only [centeredBlockMean_apply, ← Finset.mul_sum, integral_const_mul]
  ring

/-- For any measurable `f : α → ℝ`, the `l`-th centered block mean `centeredBlockMean B Y μ f l`
is measurable with respect to `blockSigma B Y l`. -/
theorem measurable_centeredBlockMean_blockSigma {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {B l : ℕ} {Y : ℕ → Ω → α} {μ : Measure Ω} {f : α → ℝ} (hf : Measurable f) :
    Measurable[blockSigma B Y l] (centeredBlockMean B Y μ f l) := by
  let m : MeasurableSpace Ω := blockSigma B Y l
  change Measurable[m] (fun ω ↦
    ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, f (Y (l * B + j) ω)) - ∫ ω', f (Y 0 ω') ∂μ)
  have hsum : Measurable[m] (fun ω ↦ ∑ j ∈ Finset.Icc 1 B, f (Y (l * B + j) ω)) :=
    measurable_finset_sum_real (Finset.Icc 1 B) fun j hj ↦
      hf.comp (measurable_coord_blockSigma (Y := Y) (l := l) hj)
  exact (measurable_sub_const (∫ ω', f (Y 0 ω') ∂μ)).comp
    ((measurable_const_mul (B : ℝ)⁻¹).comp hsum)

/-- Pointwise-and-expectation separability condition on a function class `C : Set (α → ℝ)` with
respect to a reference variable `Y₀ : Ω → α` and measure `μ`: there exists a countable subclass
`C₀ ⊆ C` such that every `f ∈ C` is approximated both pointwise on `α` and in `μ`-expectation along
`Y₀` by a sequence in `C₀`. -/
def SatisfiesSeparabilityCond {Ω α : Type*} [MeasurableSpace Ω]
    (Y₀ : Ω → α) (μ : Measure Ω) (C : Set (α → ℝ)) : Prop :=
  ∃ C₀ ⊆ C, C₀.Countable ∧
    ∀ f ∈ C, ∃ g : ℕ → α → ℝ,
      (∀ m, g m ∈ C₀) ∧
      (∀ y, Filter.Tendsto (fun m ↦ g m y) Filter.atTop (nhds (f y))) ∧
      Filter.Tendsto (fun m ↦ ∫ ω, g m (Y₀ ω) ∂μ) Filter.atTop (nhds (∫ ω, f (Y₀ ω) ∂μ))

/-- Definitional equality for `Papers.«arxiv-2610.15974».SatisfiesSeparabilityCond`. -/
lemma satisfiesSeparabilityCond_def {Ω α : Type*} [MeasurableSpace Ω]
    (Y₀ : Ω → α) (μ : Measure Ω) (C : Set (α → ℝ)) :
    SatisfiesSeparabilityCond Y₀ μ C =
      (∃ C₀ ⊆ C, C₀.Countable ∧
        ∀ f ∈ C, ∃ g : ℕ → α → ℝ,
          (∀ m, g m ∈ C₀) ∧
          (∀ y, Filter.Tendsto (fun m ↦ g m y) Filter.atTop (nhds (f y))) ∧
          Filter.Tendsto (fun m ↦ ∫ ω, g m (Y₀ ω) ∂μ) Filter.atTop (nhds (∫ ω, f (Y₀ ω) ∂μ))) :=
  rfl

@[simp, grind =]
lemma satisfiesSeparabilityCond_iff {Ω α : Type*} [MeasurableSpace Ω]
    {Y₀ : Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)} :
    SatisfiesSeparabilityCond Y₀ μ C ↔
      ∃ C₀ ⊆ C, C₀.Countable ∧
        ∀ f ∈ C, ∃ g : ℕ → α → ℝ,
          (∀ m, g m ∈ C₀) ∧
          (∀ y, Filter.Tendsto (fun m ↦ g m y) Filter.atTop (nhds (f y))) ∧
          Filter.Tendsto (fun m ↦ ∫ ω, g m (Y₀ ω) ∂μ) Filter.atTop (nhds (∫ ω, f (Y₀ ω) ∂μ)) :=
  Iff.rfl

/-- Every countable function class `C` satisfies `SatisfiesSeparabilityCond Y₀ μ C`. -/
theorem satisfiesSeparabilityCond_of_countable {Ω α : Type*} [MeasurableSpace Ω]
    {Y₀ : Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)} (hC : C.Countable) :
    SatisfiesSeparabilityCond Y₀ μ C :=
  ⟨C, Set.Subset.rfl, hC, fun f hf ↦
    ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds, tendsto_const_nhds⟩⟩

/-- Uniform-norm density criterion for `SatisfiesSeparabilityCond`: on a probability space, if
every `f ∈ C` has `μ`-integrable composition `f ∘ Y₀` and `C` contains a countable subset `C₀`
that is dense in `C` with respect to the uniform supremum distance on `α`, then
`SatisfiesSeparabilityCond Y₀ μ C` holds. -/
theorem satisfiesSeparabilityCond_of_uniform_dense {Ω α : Type*} [MeasurableSpace Ω]
    {Y₀ : Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ] {C C₀ : Set (α → ℝ)}
    (hint : ∀ f ∈ C, Integrable (fun ω ↦ f (Y₀ ω)) μ)
    (hC₀_sub : C₀ ⊆ C) (hC₀_cnt : C₀.Countable)
    (hdense : ∀ f ∈ C, ∀ ε > 0, ∃ g ∈ C₀, ∀ y, |g y - f y| ≤ ε) :
    SatisfiesSeparabilityCond Y₀ μ C := by
  refine ⟨C₀, hC₀_sub, hC₀_cnt, fun f hf ↦ ?_⟩
  choose g hg_mem hg_le using fun m : ℕ ↦ hdense f hf (1 / ((m : ℝ) + 1)) (by positivity)
  have hzero : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨g, hg_mem, fun y ↦ ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with m hm
    rw [Real.dist_eq]
    exact (hg_le m y).trans_lt hm
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with m hm
    rw [Real.dist_eq, ← integral_sub (hint (g m) (hC₀_sub (hg_mem m))) (hint f hf)]
    have hbd : |∫ ω, (g m (Y₀ ω) - f (Y₀ ω)) ∂μ| ≤ 1 / ((m : ℝ) + 1) :=
      calc
        |∫ ω, (g m (Y₀ ω) - f (Y₀ ω)) ∂μ|
          ≤ ∫ ω, |g m (Y₀ ω) - f (Y₀ ω)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ g m (Y₀ ω) - f (Y₀ ω))
        _ ≤ ∫ _ω : Ω, (1 / ((m : ℝ) + 1) : ℝ) ∂μ :=
            integral_mono ((hint (g m) (hC₀_sub (hg_mem m))).sub (hint f hf)).abs
              (integrable_const (1 / ((m : ℝ) + 1) : ℝ)) fun ω ↦ hg_le m (Y₀ ω)
        _ = 1 / ((m : ℝ) + 1) := by
            rw [MeasureTheory.integral_const (1 / ((m : ℝ) + 1) : ℝ), probReal_univ, one_smul]
    exact hbd.trans_lt hm

/-- Separable continuous parametrization criterion for `SatisfiesSeparabilityCond`: if
`C = Set.range φ` is indexed by a separable pseudometric space `Θ` such that `θ ↦ φ θ y` is
continuous for each `y : α` and `θ ↦ ∫ ω, φ θ (Y₀ ω) ∂μ` is continuous, then
`SatisfiesSeparabilityCond Y₀ μ C` holds. -/
theorem satisfiesSeparabilityCond_of_separable_continuous {Ω α Θ : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace Θ] [TopologicalSpace.SeparableSpace Θ]
    {Y₀ : Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)} {φ : Θ → α → ℝ}
    (hC : C = Set.range φ)
    (hcont_pt : ∀ y, Continuous (fun θ ↦ φ θ y))
    (hcont_int : Continuous (fun θ ↦ ∫ ω, φ θ (Y₀ ω) ∂μ)) :
    SatisfiesSeparabilityCond Y₀ μ C := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Θ
  refine ⟨φ '' D, hC ▸ Set.image_subset_range φ D, hD_cnt.image φ, ?_⟩
  intro f hf
  rw [hC] at hf
  obtain ⟨θ, rfl⟩ := hf
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense θ)
  exact ⟨fun m ↦ φ (u m), fun m ↦ ⟨u m, hu_mem m, rfl⟩,
    fun y ↦ ((hcont_pt y).tendsto θ).comp hu_lim,
    (hcont_int.tendsto θ).comp hu_lim⟩

/-- Dominated separable parametrization criterion for `SatisfiesSeparabilityCond`: if
`C = Set.range φ` is indexed by a separable pseudometric space `Θ` with pointwise continuity
`θ ↦ φ θ y`, a.e. strong measurability of `ω ↦ φ θ (Y₀ ω)`, and domination `|φ θ (Y₀ ω)| ≤ F ω` by
a `μ`-integrable envelope `F`, then `SatisfiesSeparabilityCond Y₀ μ C` holds. -/
theorem satisfiesSeparabilityCond_of_separable_dominated {Ω α Θ : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace Θ] [TopologicalSpace.SeparableSpace Θ]
    {Y₀ : Ω → α} {μ : Measure Ω} {C : Set (α → ℝ)} {φ : Θ → α → ℝ} {F : Ω → ℝ}
    (hC : C = Set.range φ)
    (hcont_pt : ∀ y, Continuous (fun θ ↦ φ θ y))
    (hmeas : ∀ θ, AEStronglyMeasurable (fun ω ↦ φ θ (Y₀ ω)) μ)
    (hF : Integrable F μ)
    (hdom : ∀ θ ω, |φ θ (Y₀ ω)| ≤ F ω) :
    SatisfiesSeparabilityCond Y₀ μ C :=
  satisfiesSeparabilityCond_of_separable_continuous hC hcont_pt <|
    MeasureTheory.continuous_of_dominated hmeas
      (fun θ ↦ ae_of_all μ fun ω ↦ by simpa only [Real.norm_eq_abs] using hdom θ ω)
      hF (ae_of_all μ fun ω ↦ hcont_pt (Y₀ ω))

end CenteredBlockMeanAndSeparability

section ContaminationAndMixingSums

/-- Adversarial block contamination predicate: for every sample point `ω : Ω`, at most `n_o` of
the `K` blocks `0, ..., K - 1` of size `B` contain any observation index `j ∈ {1, ..., B}` at
which the corrupted sample `Y_corr` differs from the uncorrupted sample `Y`. -/
def IsBlockCorruptedAtMost {Ω α : Type*} (K B n_o : ℕ) (Y Y_corr : ℕ → Ω → α) : Prop :=
  ∀ ω : Ω,
    (@Finset.filter (Fin K)
      (fun l : Fin K ↦ ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω)
      (Classical.decPred _) Finset.univ).card ≤ n_o

/-- Definitional equality for `Papers.«arxiv-2610.15974».IsBlockCorruptedAtMost`. -/
lemma isBlockCorruptedAtMost_def {Ω α : Type*} (K B n_o : ℕ) (Y Y_corr : ℕ → Ω → α) :
    IsBlockCorruptedAtMost K B n_o Y Y_corr =
      (∀ ω : Ω,
        (@Finset.filter (Fin K)
          (fun l : Fin K ↦ ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω)
          (Classical.decPred _) Finset.univ).card ≤ n_o) :=
  rfl

@[grind =]
lemma isBlockCorruptedAtMost_iff {Ω α : Type*} {K B n_o : ℕ} {Y Y_corr : ℕ → Ω → α} :
    IsBlockCorruptedAtMost K B n_o Y Y_corr ↔
      ∀ ω : Ω,
        (@Finset.filter (Fin K)
          (fun l : Fin K ↦ ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω)
          (Classical.decPred _) Finset.univ).card ≤ n_o :=
  Iff.rfl

/-- Decidability-polymorphic equivalence for `Papers.«arxiv-2610.15974».IsBlockCorruptedAtMost`. -/
lemma isBlockCorruptedAtMost_iff_of_decidable {Ω α : Type*} {K B n_o : ℕ}
    {Y Y_corr : ℕ → Ω → α}
    [∀ ω, DecidablePred fun l : Fin K ↦
      ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω] :
    IsBlockCorruptedAtMost K B n_o Y Y_corr ↔
      ∀ ω : Ω,
        (Finset.univ.filter fun l : Fin K ↦
          ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω).card ≤ n_o := by
  rw [isBlockCorruptedAtMost_iff]
  exact forall_congr' fun ω ↦ by rw [Finset.filter_congr_decidable]

/-- An uncorrupted process trivially satisfies `IsBlockCorruptedAtMost K B n_o Y Y`. -/
@[simp]
theorem isBlockCorruptedAtMost_self {Ω α : Type*} (K B n_o : ℕ) (Y : ℕ → Ω → α) :
    IsBlockCorruptedAtMost K B n_o Y Y := by
  classical
  rw [isBlockCorruptedAtMost_iff_of_decidable]
  intro ω; simp

/-- Monotonicity of `IsBlockCorruptedAtMost` in the corruption budget `n_o`. -/
theorem IsBlockCorruptedAtMost.mono {Ω α : Type*} {K B n₁ n₂ : ℕ} {Y Y_corr : ℕ → Ω → α}
    (h : IsBlockCorruptedAtMost K B n₁ Y Y_corr) (hn : n₁ ≤ n₂) :
    IsBlockCorruptedAtMost K B n₂ Y Y_corr :=
  fun ω ↦ (h ω).trans hn

/-- If all corrupted block indices lie in a fixed finite set `O : Finset (Fin K)` of cardinality
at most `n_o`, then `IsBlockCorruptedAtMost K B n_o Y Y_corr` holds. -/
theorem isBlockCorruptedAtMost_of_finset {Ω α : Type*} {K B n_o : ℕ} {Y Y_corr : ℕ → Ω → α}
    (O : Finset (Fin K)) (hO_card : O.card ≤ n_o)
    (huncorr : ∀ ω : Ω, ∀ l : Fin K, l ∉ O →
      ∀ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω = Y (l.1 * B + j) ω) :
    IsBlockCorruptedAtMost K B n_o Y Y_corr := by
  classical
  rw [isBlockCorruptedAtMost_iff_of_decidable]
  intro ω
  refine (Finset.card_le_card fun l hl ↦ ?_).trans hO_card
  obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hl).2
  by_contra hlO
  exact hne (huncorr ω l hlO j hj)

/-- Replacing at most `n_o` individual observations across `{1, ..., K * B}` affects at most `n_o`
blocks, hence implies `IsBlockCorruptedAtMost K B n_o Y Y_corr`. -/
theorem isBlockCorruptedAtMost_of_sample_outliers {Ω α : Type*} {K B n_o : ℕ}
    {Y Y_corr : ℕ → Ω → α}
    {inst : ∀ ω : Ω, DecidablePred fun i : ℕ ↦ Y_corr i ω ≠ Y i ω}
    (h : ∀ ω : Ω,
      (@Finset.filter ℕ (fun i ↦ Y_corr i ω ≠ Y i ω) (inst ω)
        (Finset.Icc 1 (K * B))).card ≤ n_o) :
    IsBlockCorruptedAtMost K B n_o Y Y_corr := by
  rw [isBlockCorruptedAtMost_iff]
  intro ω
  let p (l : Fin K) : Prop := ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω
  let badBlocks := @Finset.filter (Fin K) p (Classical.decPred p) Finset.univ
  let badIdx := @Finset.filter ℕ (fun i ↦ Y_corr i ω ≠ Y i ω) (inst ω) (Finset.Icc 1 (K * B))
  let jOf (l : Fin K) : ℕ :=
    @dite ℕ (p l) (Classical.propDecidable (p l)) (fun hex ↦ hex.choose) (fun _ ↦ 1)
  let f (l : Fin K) : ℕ := l.1 * B + jOf l
  have hf_maps : ∀ l ∈ badBlocks, f l ∈ badIdx := by
    intro l hl
    have hex : p l := (@Finset.mem_filter (Fin K) p (Classical.decPred p) _ _).mp hl |>.2
    have hjOf : jOf l = hex.choose := by dsimp only [jOf]; simp only [hex, ↓reduceDIte]
    have hjIcc : jOf l ∈ Finset.Icc 1 B := hjOf ▸ hex.choose_spec.1
    have hjne : Y_corr (l.1 * B + jOf l) ω ≠ Y (l.1 * B + jOf l) ω := hjOf ▸ hex.choose_spec.2
    rw [Finset.mem_Icc] at hjIcc
    have hfIcc : f l ∈ Finset.Icc 1 (K * B) := Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by
      calc l.1 * B + jOf l ≤ l.1 * B + B := Nat.add_le_add_left hjIcc.2 _
        _ = (l.1 + 1) * B := by ring
        _ ≤ K * B := Nat.mul_le_mul_right B l.2⟩
    exact (@Finset.mem_filter ℕ _ (inst ω) _ _).mpr ⟨hfIcc, hjne⟩
  have hlt_mul : ∀ {a b j₁ j₂ : ℕ}, a < b → j₁ ≤ B → 1 ≤ j₂ → a * B + j₁ < b * B + j₂ :=
    fun {a b j₁ j₂} hab hj₁ hj₂ ↦
      calc a * B + j₁ ≤ a * B + B := Nat.add_le_add_left hj₁ _
        _ = (a + 1) * B := by ring
        _ ≤ b * B := Nat.mul_le_mul_right B hab
        _ < b * B + j₂ := Nat.lt_add_of_pos_right (by omega)
  have hf_inj : Set.InjOn f badBlocks := by
    intro l₁ hl₁ l₂ hl₂ heq
    have hex₁ : p l₁ := (@Finset.mem_filter (Fin K) p (Classical.decPred p) _ _).mp hl₁ |>.2
    have hex₂ : p l₂ := (@Finset.mem_filter (Fin K) p (Classical.decPred p) _ _).mp hl₂ |>.2
    have hj₁ : jOf l₁ ∈ Finset.Icc 1 B := by
      dsimp only [jOf]; simp only [hex₁, ↓reduceDIte]; exact hex₁.choose_spec.1
    have hj₂ : jOf l₂ ∈ Finset.Icc 1 B := by
      dsimp only [jOf]; simp only [hex₂, ↓reduceDIte]; exact hex₂.choose_spec.1
    rw [Finset.mem_Icc] at hj₁ hj₂
    dsimp only [f] at heq
    ext
    rcases lt_trichotomy l₁.1 l₂.1 with hlt | heql | hgt
    · exact ((hlt_mul hlt hj₁.2 hj₂.1).ne heq).elim
    · exact heql
    · exact ((hlt_mul hgt hj₂.2 hj₁.1).ne heq.symm).elim
  exact (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans (h ω)

/-- Under `IsBlockCorruptedAtMost K B n_o Y Y_corr` and `2 * n_o < K`, the uncorrupted block
indices at any sample point `ω` form a strict majority (`> K / 2`) of `Fin K`. -/
theorem half_lt_card_uncorrupted_of_isBlockCorruptedAtMost {Ω α : Type*} {K B n_o : ℕ}
    {Y Y_corr : ℕ → Ω → α} (hcorr : IsBlockCorruptedAtMost K B n_o Y Y_corr)
    (hno : 2 * n_o < K) (ω : Ω)
    {inst : DecidablePred fun l : Fin K ↦
      ∀ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω = Y (l.1 * B + j) ω} :
    (K : ℝ) / 2 < ((@Finset.filter (Fin K)
      (fun l : Fin K ↦ ∀ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω = Y (l.1 * B + j) ω)
      inst Finset.univ).card : ℝ) := by
  classical
  have hbad := hcorr ω
  let p (l : Fin K) : Prop := ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω
  set S_good := @Finset.filter (Fin K)
    (fun l : Fin K ↦ ∀ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω = Y (l.1 * B + j) ω)
    inst Finset.univ
  set S_bad := @Finset.filter (Fin K) p (Classical.decPred p) Finset.univ
  have hdisj : Disjoint S_good S_bad := Finset.disjoint_left.mpr fun l hg hb ↦ by
    have hg' := (@Finset.mem_filter _ _ inst _ _).mp hg |>.2
    obtain ⟨j, hj, hne⟩ := (@Finset.mem_filter (Fin K) p (Classical.decPred p) _ _).mp hb |>.2
    exact hne (hg' j hj)
  have hunion : S_good ∪ S_bad = Finset.univ := by
    ext l
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hl : p l
    · exact Or.inr ((@Finset.mem_filter (Fin K) p (Classical.decPred p) _ _).mpr
        ⟨Finset.mem_univ l, hl⟩)
    · exact Or.inl ((@Finset.mem_filter _ _ inst _ _).mpr
        ⟨Finset.mem_univ l, fun j hj ↦ Classical.not_not.mp fun hne ↦ hl ⟨j, hj, hne⟩⟩)
  have hcompl : S_good.card + S_bad.card = K := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hlt_nat : K < 2 * S_good.card := by omega
  have hlt_real : (K : ℝ) < 2 * (S_good.card : ℝ) := by exact_mod_cast hlt_nat
  linarith

/-- Partial strong-mixing sum $A_B = \sum_{k=1}^B \alpha^X(k)$ of an $\mathbb{N}$-indexed process
`X` up to lag `B`. -/
noncomputable def partialMixingSum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (μ : Measure Ω) (B : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 B, natProcessAlphaMixing X μ k

/-- Definitional equality for `Papers.«arxiv-2610.15974».partialMixingSum`. -/
lemma partialMixingSum_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (μ : Measure Ω) :
    partialMixingSum X μ = fun B ↦ ∑ k ∈ Finset.Icc 1 B, natProcessAlphaMixing X μ k :=
  rfl

@[simp, grind =]
lemma partialMixingSum_apply {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (μ : Measure Ω) (B : ℕ) :
    partialMixingSum X μ B = ∑ k ∈ Finset.Icc 1 B, natProcessAlphaMixing X μ k :=
  rfl

/-- Total strong-mixing sum $A_\infty = \sum_{k \ge 1} \alpha^X(k)$ of an $\mathbb{N}$-indexed
process `X`. -/
noncomputable def totalMixingSum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (μ : Measure Ω) : ℝ :=
  ∑' k : ℕ, natProcessAlphaMixing X μ (k + 1)

/-- Definitional equality for `Papers.«arxiv-2610.15974».totalMixingSum`. -/
lemma totalMixingSum_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) :
    totalMixingSum X = fun μ ↦ ∑' k : ℕ, natProcessAlphaMixing X μ (k + 1) :=
  rfl

@[simp, grind =]
lemma totalMixingSum_apply {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (μ : Measure Ω) :
    totalMixingSum X μ = ∑' k : ℕ, natProcessAlphaMixing X μ (k + 1) :=
  rfl

/-- Nonnegativity of `partialMixingSum X μ B`. -/
theorem partialMixingSum_nonneg {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (μ : Measure Ω) (B : ℕ) :
    0 ≤ partialMixingSum X μ B :=
  Finset.sum_nonneg fun k _ ↦ natProcessAlphaMixing_nonneg X μ k

/-- Monotonicity of `partialMixingSum X μ B` in the horizon `B`. -/
theorem partialMixingSum_mono {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℕ → Ω → α} {μ : Measure Ω} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    partialMixingSum X μ B₁ ≤ partialMixingSum X μ B₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hB)
    fun k _ _ ↦ natProcessAlphaMixing_nonneg X μ k

/-- When the positive-lag strong mixing coefficients `k ↦ natProcessAlphaMixing X μ (k + 1)` are
summable, every partial mixing sum `partialMixingSum X μ B` is bounded by `totalMixingSum X μ`. -/
theorem partialMixingSum_le_totalMixingSum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℕ → Ω → α} {μ : Measure Ω}
    (hsum : Summable (fun k : ℕ ↦ natProcessAlphaMixing X μ (k + 1))) (B : ℕ) :
    partialMixingSum X μ B ≤ totalMixingSum X μ := by
  rw [partialMixingSum_apply, totalMixingSum_apply]
  have hreindex : ∑ k ∈ Finset.Icc 1 B, natProcessAlphaMixing X μ k =
      ∑ k ∈ Finset.range B, natProcessAlphaMixing X μ (k + 1) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1)
      (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k _ ↦ by omega) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hk; omega
    · rw [Finset.mem_Icc] at hk; congr 1; omega
  rw [hreindex]
  exact hsum.sum_le_tsum (Finset.range B) fun k _ ↦ natProcessAlphaMixing_nonneg X μ (k + 1)

/-- Measurable-envelope characterization of outer probability on a probability space: for any
subset `s : Set Ω` (not necessarily measurable), `μ.real s` equals the infimum of `μ.real E` over
all measurable supersets `E ⊇ s`. -/
theorem measureReal_eq_iInf_measurableSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) :
    μ.real s = ⨅ t : {E : Set Ω // s ⊆ E ∧ MeasurableSet E}, μ.real t.1 := by
  have : Nonempty {E : Set Ω // s ⊆ E ∧ MeasurableSet E} :=
    ⟨⟨Set.univ, Set.subset_univ s, MeasurableSet.univ⟩⟩
  refine le_antisymm (le_ciInf fun t ↦ measureReal_mono t.2.1) ?_
  let t₀ : {E : Set Ω // s ⊆ E ∧ MeasurableSet E} :=
    ⟨toMeasurable μ s, subset_toMeasurable μ s, measurableSet_toMeasurable μ s⟩
  have hbdd : BddBelow (Set.range fun t : {E : Set Ω // s ⊆ E ∧ MeasurableSet E} ↦ μ.real t.1) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩
  have hle := ciInf_le hbdd t₀
  rwa [measureReal_def, measure_toMeasurable s, ← measureReal_def] at hle

end ContaminationAndMixingSums

end Papers.arxiv_2610_15974
