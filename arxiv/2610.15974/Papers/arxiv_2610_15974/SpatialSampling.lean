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

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2610_15974.Defs
public import Papers.arxiv_2610_15974.SpatialSerialization

import Papers.arxiv_2610_15974.BlockBounds
import Papers.arxiv_2610_15974.RioInequality

/-!
# Spatial Bulk Sampling via Well-Separated Group Median-of-Means

This module formalizes the reduction of spatial bulk-material sampling on metric spaces to
one-dimensional Median-of-Means (MoM) estimation under $\alpha$-mixing in `arXiv:2610.15974v1`:

1. **Spatial random-field $\sigma$-algebras and mixing coefficients**: finite-point-set
   sub-$\sigma$-algebras `Papers.«arxiv-2610.15974».fieldSetSigma` and spatial strong ($\alpha$-)
   mixing
   coefficients `Papers.«arxiv-2610.15974».spatialAlphaMixing` $\alpha^C_N(D)$ on pseudometric
   spaces, with
   monotonicity in $N$, antitonicity in $D$, universal upper bounds, and vanishing for mutually
   independent fields at positive separation.
2. **Well-separated group designs and serialization**: the inter-group separation predicate
   `Papers.«arxiv-2610.15974».IsWellSeparatedDesign`, the serialized process
   `Papers.«arxiv-2610.15974».serializedField`, identification of block averages with spatial group
   means
   (`Papers.«arxiv-2610.15974».seqBlockAvg_serializedField`), and finite-horizon mixing formulas.
3. **One-dimensional mixing reduction**: control of lag-$m$ ($m \ge B$) process mixing of
   `serializedField` by $\alpha^C_{KB}(D)$ and of pairwise group $\sigma$-algebra mixing by
   $\alpha^C_{2B}(D)$.
4. **Median-of-Means concentration for corrupted bulk sampling**: under adversarial corruption of
   at most $n_o$ groups (`Papers.«arxiv-2610.15974».IsBlockCorruptedAtMost`), outer probability
   bounds for
   any sample median of group averages via Rio's exponential inequality, its $(1 + \Delta / 4)$
   specialization at $q = 2$ when $K \ge 7 / \Delta$, and the Chebyshev pairwise-group bound.
5. **Single-group variance and truncation bounds**: the local intra-group mixing sum
   `Papers.«arxiv-2610.15974».localGroupMixingSum` $A^{\mathrm{loc}}_l$ and single-group deviation
   bounds
   for measurable-set indicators, bounded functions, and level-$M$ truncated integrable fields.
6. **Euclidean $\mathbb{R}^3$ ball-packing design bound**: upper bound
   $K \le \mathrm{Vol}(\mathbb{H}^{D/2}) / (\pi D^3 / 6)$ on the number of $D$-separated groups in a
   lot $\mathbb{H} \subseteq \mathbb{R}^3$.

## Main declarations

- `Papers.«arxiv-2610.15974».fieldSetSigma`, `Papers.«arxiv-2610.15974».spatialAlphaMixing`,
  `Papers.«arxiv-2610.15974».spatialAlphaMixing_mono_left`,
  `Papers.«arxiv-2610.15974».spatialAlphaMixing_anti_right`,
  `Papers.«arxiv-2610.15974».spatialAlphaMixing_eq_zero_of_iIndepFun`: finite-subset
  $\sigma$-algebras and
  spatial $\alpha$-mixing coefficients.
- `Papers.«arxiv-2610.15974».IsWellSeparatedDesign`, `Papers.«arxiv-2610.15974».serializedField`,
  `Papers.«arxiv-2610.15974».seqBlockAvg_serializedField`,
  `Papers.«arxiv-2610.15974».natProcessAlphaMixing_serializedField_eq_sSup_Ico`,
  `Papers.«arxiv-2610.15974».natProcessAlphaMixing_serializedField_eq_sup'_Ico`: well-separated
  designs,
  serialization, and finite-horizon mixing characterizations.
- `Papers.«arxiv-2610.15974».natProcessAlphaMixing_serializedField_le`,
  `Papers.«arxiv-2610.15974».alphaMixing_blockSigma_serializedField_le`: one-dimensional reduction
  of
  process and pairwise-group $\alpha$-mixing to spatial $\alpha$-mixing.
- `Papers.«arxiv-2610.15974».measureReal_spatial_mom_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_ge_le_rpow`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_ge_le_chebyshev`,
  `Papers.«arxiv-2610.15974».spatial_chebyshev_bound_le`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_ge_le_chebyshev_add`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_uncorrupted_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_identDistrib_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_identDistrib_ge_le_rpow`,
  `Papers.«arxiv-2610.15974».measureReal_spatial_mom_identDistrib_ge_le_chebyshev`: Median-of-Means
  tail
  bounds for bulk spatial sampling with and without adversarial group corruption.
- `Papers.«arxiv-2610.15974».localGroupMixingSum`,
  `Papers.«arxiv-2610.15974».measureReal_spatialGroup_indicator_ge_le`,
  `Papers.«arxiv-2610.15974».measureReal_spatialGroup_bounded_ge_le`,
  `Papers.«arxiv-2610.15974».measureReal_spatialGroup_fun_trunc_ge_le`,
  `Papers.«arxiv-2610.15974».measureReal_spatialGroup_trunc_ge_le`: single-group Chebyshev and
  truncation
  deviation bounds via pairwise intra-group $\alpha^C_2$ mixing.
- `Papers.«arxiv-2610.15974».le_volume_thickening_div_of_isWellSeparatedDesign`: Euclidean
  $\mathbb{R}^3$
  ball-packing upper bound on the number of $D$-separated groups.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`,
`\label{sec:spatial}`, lines 1003–1096):
- `\label{eq:spatial_mixing}`: `fieldSetSigma`, `fieldSetSigma_def`, `fieldSetSigma_empty`,
  `fieldSetSigma_singleton`, `measurable_coord_fieldSetSigma`, `fieldSetSigma_mono`,
  `fieldSetSigma_le`, `spatialAlphaMixing`, `spatialAlphaMixing_def`, `spatialAlphaMixing_apply`,
  `le_spatialAlphaMixing`, `spatialAlphaMixing_le_iff`, `spatialAlphaMixing_nonneg`,
  `spatialAlphaMixing_le_quarter`, `spatialAlphaMixing_zero_left`, `spatialAlphaMixing_mono_left`,
  `spatialAlphaMixing_anti_right`, `spatialAlphaMixing_eq_zero_of_iIndepFun`.
- `\label{eq:spatial_gap}` and `\label{eq:serial}`: `IsWellSeparatedDesign`,
  `isWellSeparatedDesign_def`, `isWellSeparatedDesign_iff`, `IsWellSeparatedDesign.anti_left`,
  `serializedField`, `serializedField_def`, `serializedField_block_index`, `serializedField_zero`,
  `serializedField_of_gt`, `measurable_serializedField`, `seqBlockAvg_serializedField`,
  `natPastSigma_serializedField_eq`, `natFutureSigma_serializedField_eq`,
  `natProcessAlphaMixing_serializedField_eq_sSup_Ico`,
  `natProcessAlphaMixing_serializedField_eq_sup'_Ico`.
- `\label{prop:serial}`: `natProcessAlphaMixing_serializedField_le`,
  `alphaMixing_blockSigma_serializedField_le`.
- `\label{cor:spatial}`: `measureReal_spatial_mom_ge_le_rio`,
  `measureReal_spatial_mom_uncorrupted_ge_le_rio`,
  `measureReal_spatial_mom_identDistrib_ge_le_rio`, `measureReal_spatial_mom_ge_le_rpow`,
  `measureReal_spatial_mom_uncorrupted_ge_le_rpow`,
  `measureReal_spatial_mom_identDistrib_ge_le_rpow`, `measureReal_spatial_mom_ge_le_chebyshev`,
  `spatial_chebyshev_bound_le`, `measureReal_spatial_mom_ge_le_chebyshev_add`,
  `measureReal_spatial_mom_uncorrupted_ge_le_chebyshev`,
  `measureReal_spatial_mom_identDistrib_ge_le_chebyshev`.
- `\label{rem:spatial_block}`: `localGroupMixingSum`, `localGroupMixingSum_def`,
  `localGroupMixingSum_apply`, `localGroupMixingSum_nonneg`,
  `measureReal_spatialGroup_indicator_ge_le`, `measureReal_spatialGroup_bounded_ge_le`,
  `measureReal_spatialGroup_fun_trunc_ge_le`, `measureReal_spatialGroup_trunc_ge_le`.
- `\label{rem:spatial_design}`: `le_volume_thickening_div_of_isWellSeparatedDesign`.

-/

@[expose] public section

open Filter Finset Function MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section BulkSamplingMoM

private lemma groupDevEvent_blockSigma_measurable {Ω : Type*} (B : ℕ) (Y : ℕ → Ω → ℝ)
    (mean_C δ : ℝ) (l : ℕ) :
    MeasurableSet[blockSigma B Y l] {ω | δ ≤ |seqBlockAvg B Y l ω - mean_C|} :=
  have hf : Measurable[blockSigma B Y l] (fun ω ↦ |seqBlockAvg B Y l ω - mean_C|) :=
    continuous_abs.measurable.comp
      ((measurable_sub_const mean_C).comp (measurable_seqBlockAvg_blockSigma B Y l))
  measurableSet_le measurable_const hf

private lemma measurable_indicator_const_of {Ω : Type*} {m : MeasurableSpace Ω}
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    Measurable[m] (s.indicator fun _ : Ω ↦ (1 : ℝ)) :=
  measurable_const.indicator hs

private lemma sum_uncorrupted_group_indicator_ge_of_median_ge
    {Ω : Type*} {K B n_o : ℕ} {Y Y_corr : ℕ → Ω → ℝ}
    (hcorr : IsBlockCorruptedAtMost K B n_o Y Y_corr)
    {mean_C δ : ℝ} {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    {ω : Ω} (hdev : δ ≤ |hat_μ ω - mean_C|) :
    let Z : ℕ → Ω → ℝ := fun l ↦
      if l < K then {ω' | δ ≤ |seqBlockAvg B Y l ω' - mean_C|}.indicator (fun _ ↦ (1 : ℝ)) else 0
    (K : ℝ) / 2 - (n_o : ℝ) ≤ ∑ l ∈ Finset.range K, Z l ω := by
  intro Z; classical
  have hhalf := half_le_card_abs_sub_ge_of_isSampleMedian (hmed ω) hdev
  let B_dev : Finset (Fin K) :=
    Finset.univ.filter fun l : Fin K ↦ δ ≤ |seqBlockAvg B Y l.1 ω - mean_C|
  let p_corr (l : Fin K) : Prop :=
    ∃ j ∈ Finset.Icc 1 B, Y_corr (l.1 * B + j) ω ≠ Y (l.1 * B + j) ω
  let B_corr : Finset (Fin K) := @Finset.filter (Fin K) p_corr (Classical.decPred _) Finset.univ
  have hsub : (Finset.univ.filter fun l : Fin K ↦ δ ≤ |seqBlockAvg B Y_corr l.1 ω - mean_C|) ⊆
      B_dev ∪ B_corr := fun l hl ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    by_cases hc : p_corr l
    · exact Finset.mem_union_right _
        ((@Finset.mem_filter (Fin K) p_corr (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ l, hc⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩)
      have heq_avg : seqBlockAvg B Y_corr l.1 ω = seqBlockAvg B Y l.1 ω := by
        rw [seqBlockAvg_apply, seqBlockAvg_apply]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦
          Classical.not_not.mp fun hne ↦ hc ⟨j, hj, hne⟩
      rwa [← heq_avg]
  have hcard_le : ((Finset.univ.filter fun l : Fin K ↦
      δ ≤ |seqBlockAvg B Y_corr l.1 ω - mean_C|).card : ℝ) ≤ (B_dev.card : ℝ) + (n_o : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le B_dev B_corr)
    exact_mod_cast h1.trans (Nat.add_le_add_left (isBlockCorruptedAtMost_iff.mp hcorr ω) _)
  have hsum_eq : (∑ l ∈ Finset.range K, Z l ω) = (B_dev.card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range, show (∑ l : Fin K, Z l.1 ω) =
        ∑ l : Fin K, if δ ≤ |seqBlockAvg B Y l.1 ω - mean_C| then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun l _ ↦ by
        simp only [Z, l.2, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq], Finset.sum_boole]
  rw [hsum_eq]; linarith

private lemma variance_sum_range_binary_le_of_pairwise_cov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {Z : ℕ → Ω → ℝ}
    (hZ_Lp : ∀ l < K, MemLp (Z l) 2 μ) (hZ_var : ∀ l < K, Var[Z l; μ] ≤ 1 / 4)
    {α₂ : ℝ} (hcov : ∀ l m, l < m → m < K → cov[Z l, Z m; μ] ≤ α₂) :
    Var[∑ l ∈ Finset.range K, Z l; μ] ≤ (K : ℝ) * ((1 / 4 : ℝ) + ((K : ℝ) - 1) * α₂) := by
  have hind : ∀ m ≤ K, Var[∑ l ∈ Finset.range m, Z l; μ] ≤
      (m : ℝ) * (1 / 4 : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * α₂ := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hmK : m < K := Nat.lt_of_succ_le hm
      let Sm : Ω → ℝ := ∑ l ∈ Finset.range m, Z l
      have hSm_Lp : MemLp Sm 2 μ := memLp_finsetSum' (Finset.range m) fun l hl ↦
        hZ_Lp l ((Finset.mem_range.mp hl).trans hmK)
      rw [Finset.sum_range_succ Z m, variance_add hSm_Lp (hZ_Lp m hmK)]
      have hcov_m : cov[Sm, Z m; μ] ≤ (m : ℝ) * α₂ := by
        rw [show Sm = ∑ l ∈ Finset.range m, Z l from rfl,
          covariance_sum_left' (fun l hl ↦ hZ_Lp l ((Finset.mem_range.mp hl).trans hmK))
            (hZ_Lp m hmK)]
        exact (Finset.sum_le_sum (g := fun _ ↦ α₂) fun l hl ↦
          hcov l m (Finset.mem_range.mp hl) hmK).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hvar_m := hZ_var m hmK; have hih := ih hmK.le; push_cast; linarith
  exact (hind K le_rfl).trans_eq (by ring)

private lemma cov_indicators_eq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    cov[A.indicator (fun _ ↦ (1 : ℝ)), B.indicator (fun _ ↦ (1 : ℝ)); μ] =
      μ.real (A ∩ B) - μ.real A * μ.real B := by
  let U : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let V : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hU_Lp : MemLp U 2 μ := MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [U]; by_cases hω : ω ∈ A <;> simp [hω])
  have hV_Lp : MemLp V 2 μ := MemLp.of_bound (measurable_const.indicator hBm).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [V]; by_cases hω : ω ∈ B <;> simp [hω])
  rw [covariance_eq_sub hU_Lp hV_Lp,
    show ∫ ω, (U * V) ω ∂μ = μ.real (A ∩ B) by
      rw [show (U * V) = (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) by
          ext ω; change U ω * V ω = _; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;>
            simp [U, V, h1, h2],
        integral_indicator (hAm.inter hBm), setIntegral_const, smul_eq_mul, mul_one],
    show ∫ ω, U ω ∂μ = μ.real A by simp [U, integral_indicator hAm],
    show ∫ ω, V ω ∂μ = μ.real B by simp [V, integral_indicator hBm]]

private lemma abs_cov_indicators_le_alphaMixing_sub {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {A B : Set Ω} (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |cov[A.indicator (fun _ ↦ (1 : ℝ)), B.indicator (fun _ ↦ (1 : ℝ)); μ]| ≤
      @alphaMixing Ω mA mB mΩ μ := by
  rw [cov_indicators_eq_sub (hmA A hA) (hmB B hB)]
  exact @le_alphaMixing Ω mA mB mΩ μ _ _ _ hA hB

private lemma cov_block_indicators_le_spatialAlphaMixing {Ω H : Type*} [mΩ : MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} {D : ℝ} {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x)
    {l m : Fin K} (hne : l ≠ m) {A E : Set Ω}
    (hA : MeasurableSet[blockSigma B (serializedField K B C x) l.1] A)
    (hE : MeasurableSet[blockSigma B (serializedField K B C x) m.1] E) :
    cov[A.indicator (fun _ ↦ (1 : ℝ)), E.indicator (fun _ ↦ (1 : ℝ)); μ] ≤
      spatialAlphaMixing C μ (2 * B) D := by
  have hY_meas := measurable_serializedField (K := K) (B := B) hC_meas x
  have h1 := abs_cov_indicators_le_alphaMixing_sub (mΩ := mΩ) (μ := μ)
    (blockSigma_le hY_meas) (blockSigma_le hY_meas) hA hE
  exact (le_abs_self _).trans
    (h1.trans (alphaMixing_blockSigma_serializedField_le (C := C) (μ := μ) hx hne))

/-- **Median-of-Means Rio concentration bound for bulk spatial sampling under adversarial group
corruption**: for a measurable field `C : H → Ω → ℝ`, a `D`-well-separated design
`x : Fin K → Fin B → H` (`[NeZero K]`, `[NeZero B]`), uncorrupted single-group error bound `ε`,
corrupted observations `Y_corr` differing from `serializedField K B C x` on at most `n_o` groups,
positive margin `Δ = 1 / 2 - n_o / K - ε > 0`, and any sample median `hat_μ` of the corrupted
group averages, for every integer `1 < q` with `(q : ℝ) ≤ (2 / 7) * K * Δ`,
`μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤ rioBound K q Δ (spatialAlphaMixing C μ (K * B) D)`. -/
theorem measureReal_spatial_mom_ge_le_rio {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) {q : ℕ} (hq1 : 1 < q)
    (hqΔ : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε)) :
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) (spatialAlphaMixing C μ (K * B) D) := by
  set Δ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε
  let Y := serializedField K B C x
  have hY_meas : ∀ n, Measurable (Y n) := measurable_serializedField hC_meas x
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hε_nn : 0 ≤ ε := measureReal_nonneg.trans (hgroup ⟨0, NeZero.pos K⟩)
  have hno_nn : 0 ≤ (n_o : ℝ) / (K : ℝ) := by positivity
  have hΔ_le_half : Δ ≤ 1 / 2 := by dsimp [Δ]; linarith
  have hqK : q < K := by exact_mod_cast (show (q : ℝ) < (K : ℝ) by nlinarith)
  have h7q : 7 * (q : ℝ) / (2 * (K : ℝ)) ≤ Δ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]; linarith
  let G (l : ℕ) : Set Ω := {ω | δ ≤ |seqBlockAvg B Y l ω - mean_C|}
  have hG_block : ∀ l : ℕ, MeasurableSet[blockSigma B Y l] (G l) :=
    groupDevEvent_blockSigma_measurable B Y mean_C δ
  let Z : ℕ → Ω → ℝ := fun l ↦ if l < K then (G l).indicator (fun _ ↦ (1 : ℝ)) else 0
  have hZ_block : ∀ l < K, Measurable[blockSigma B Y l] (Z l) := fun l hl ↦ by
    rw [show Z l = (G l).indicator (fun _ ↦ (1 : ℝ)) by simp [Z, hl]]
    exact measurable_indicator_const_of (hG_block l)
  have hZ_zero : ∀ l ≥ K, ∀ ω, Z l ω = 0 := fun l hl _ ↦ by simp [Z, not_lt.mpr hl]
  obtain ⟨hZ_meas, _, hZ_mix⟩ :=
    natProcessAlphaMixing_of_blockSigma_measurable (μ := μ) hY_meas hZ_block hZ_zero
  have hZ_bin : ∀ l ω, Z l ω = 0 ∨ Z l ω = 1 := fun l ω ↦ by
    by_cases hl : l < K
    · by_cases hω : ω ∈ G l <;> simp [Z, hl, hω]
    · simp [Z, hl]
  have hZ_mean : ∀ l < K, ∫ ω', Z l ω' ∂μ ≤ ε := fun l hl ↦ by
    have hGm : MeasurableSet (G l) := (blockSigma_le hY_meas) (G l) (hG_block l)
    rw [show Z l = (G l).indicator (fun _ ↦ (1 : ℝ)) by simp [Z, hl],
      integral_indicator hGm, setIntegral_const, smul_eq_mul, mul_one]
    exact hgroup ⟨l, hl⟩
  have hincl : {ω | δ ≤ |hat_μ ω - mean_C|} ⊆
      {ω | Δ ≤ (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)|} :=
    fun _ hω ↦ centering_inclusion_of_sum_indicator_ge hZ_mean
      (sum_uncorrupted_group_indicator_ge_of_median_ge hcorr hmed hω)
  have hrio := measureReal_abs_avg_binary_range_sub_ge_le_rio (μ := μ) hZ_meas hZ_bin hq1 hqK h7q
  have hmix_le : natProcessAlphaMixing Z μ (q + 1) ≤ spatialAlphaMixing C μ (K * B) D :=
    (hZ_mix q).2.trans <| natProcessAlphaMixing_serializedField_le hx
      (Nat.le_mul_of_pos_left B (by omega))
  exact (measureReal_mono hincl).trans <|
    (by rw [rioBound_apply]; exact hrio :
      _ ≤ rioBound K q Δ (natProcessAlphaMixing Z μ (q + 1))).trans
      (rioBound_mono_right hΔ hmix_le)

/-- Uncorrupted (`n_o = 0`) specialization of `measureReal_spatial_mom_ge_le_rio` (`Δ = 1 / 2 - ε`).
-/
theorem measureReal_spatial_mom_uncorrupted_ge_le_rio {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B (serializedField K B C x) l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - ε) {q : ℕ} (hq1 : 1 < q)
    (hqΔ : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - ε)) :
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      rioBound K q (1 / 2 - ε) (spatialAlphaMixing C μ (K * B) D) := by
  simpa using measureReal_spatial_mom_ge_le_rio hC_meas hx hgroup
    (isBlockCorruptedAtMost_self K B 0 (serializedField K B C x)) hmed
    (by simpa using hΔ) hq1 (by simpa using hqΔ)

/-- Identically-distributed-field specialization of `measureReal_spatial_mom_ge_le_rio` with
target mean `∫ ω, C z₀ ω ∂μ`. -/
theorem measureReal_spatial_mom_identDistrib_ge_le_rio {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ) (hC_int : Integrable (C z₀) μ)
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, C (x l j) ω) - ∫ ω', C z₀ ω' ∂μ|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) {q : ℕ} (hq1 : 1 < q)
    (hqΔ : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε)) :
    (∀ z, ∫ ω, C z ω ∂μ = ∫ ω, C z₀ ω ∂μ) ∧
      Integrable (C (x ⟨0, NeZero.pos K⟩ ⟨0, NeZero.pos B⟩)) μ ∧
      μ.real {ω | δ ≤ |hat_μ ω - ∫ ω', C z₀ ω' ∂μ|} ≤
        rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) (spatialAlphaMixing C μ (K * B) D) :=
  ⟨fun z ↦ (hC_id z).integral_eq, (hC_id _).integrable_iff.mpr hC_int,
    measureReal_spatial_mom_ge_le_rio hC_meas hx
      (fun l ↦ by simpa only [seqBlockAvg_serializedField] using hgroup l) hcorr hmed hΔ hq1 hqΔ⟩

/-- **Simplified `q = 2` exponential-plus-mixing bound for bulk spatial sampling**: under the
hypotheses of `measureReal_spatial_mom_ge_le_rio`, if `7 / Δ ≤ (K : ℝ)` where
`Δ = 1 / 2 - n_o / K - ε > 0`, then `q = 2` is admissible (`14 ≤ K`) and
`μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤ 4 * (1 + Δ / 4) ^ (-Δ * K / 14) + (28 / Δ) * α^C_{KB}(D)`. -/
theorem measureReal_spatial_mom_ge_le_rpow {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε)
    (hKΔ : 7 / (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) ≤ (K : ℝ)) :
    let Δ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      4 * (1 + Δ / 4) ^ (-Δ * (K : ℝ) / 14) +
        (28 / Δ) * spatialAlphaMixing C μ (K * B) D := by
  intro Δ
  have hΔ_pos : 0 < Δ := hΔ
  have hε_nn : 0 ≤ ε := measureReal_nonneg.trans (hgroup ⟨0, NeZero.pos K⟩)
  have hno_nn : 0 ≤ (n_o : ℝ) / (K : ℝ) := by positivity
  have hΔ_le_half : Δ ≤ 1 / 2 := by dsimp [Δ]; linarith
  have h7_le : 7 ≤ (K : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp hKΔ
  have hK14 : (14 : ℝ) ≤ (K : ℝ) := by nlinarith
  have hqΔ : ((2 : ℕ) : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * Δ := by push_cast; linarith
  refine (measureReal_spatial_mom_ge_le_rio hC_meas hx hgroup hcorr hmed hΔ (by decide : 1 < 2)
    hqΔ).trans ?_
  change rioBound K 2 Δ (spatialAlphaMixing C μ (K * B) D) ≤ _
  rw [rioBound_apply]; push_cast
  have hbase_pos : 0 < 1 + Δ / 4 := by linarith
  have hfrac : Δ / 4 ≤ (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + 2) := by
    rw [le_div_iff₀ (by linarith : 0 < (K : ℝ) + 2)]; nlinarith
  have hlog := Real.log_le_log hbase_pos (by linarith :
    1 + Δ / 4 ≤ 1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + 2))
  have hcoeff_nonpos : -(Δ * (K : ℝ)) / 14 ≤ 0 := by
    have : 0 ≤ Δ * (K : ℝ) := by positivity
    linarith
  have hexp : Real.exp (-(Δ * (K : ℝ)) / (7 * 2) *
        Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + 2))) ≤
      (1 + Δ / 4) ^ (-Δ * (K : ℝ) / 14) := by
    rw [Real.rpow_def_of_pos hbase_pos]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonpos_left hlog hcoeff_nonpos])
  linarith

/-- Uncorrupted (`n_o = 0`) specialization of `measureReal_spatial_mom_ge_le_rpow`. -/
theorem measureReal_spatial_mom_uncorrupted_ge_le_rpow {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B (serializedField K B C x) l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - ε) (hKΔ : 7 / (1 / 2 - ε) ≤ (K : ℝ)) :
    let Δ : ℝ := 1 / 2 - ε
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      4 * (1 + Δ / 4) ^ (-Δ * (K : ℝ) / 14) +
        (28 / Δ) * spatialAlphaMixing C μ (K * B) D := by
  intro Δ
  simpa [Δ] using measureReal_spatial_mom_ge_le_rpow hC_meas hx hgroup
    (isBlockCorruptedAtMost_self K B 0 (serializedField K B C x)) hmed
    (by simpa using hΔ) (by simpa using hKΔ)

/-- Identically-distributed-field specialization of `measureReal_spatial_mom_ge_le_rpow` with
target mean `∫ ω, C z₀ ω ∂μ`. -/
theorem measureReal_spatial_mom_identDistrib_ge_le_rpow {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ) (hC_int : Integrable (C z₀) μ)
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, C (x l j) ω) - ∫ ω', C z₀ ω' ∂μ|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε)
    (hKΔ : 7 / (1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) ≤ (K : ℝ)) :
    let Δ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε
    (∀ z, ∫ ω, C z ω ∂μ = ∫ ω, C z₀ ω ∂μ) ∧
      Integrable (C (x ⟨0, NeZero.pos K⟩ ⟨0, NeZero.pos B⟩)) μ ∧
      μ.real {ω | δ ≤ |hat_μ ω - ∫ ω', C z₀ ω' ∂μ|} ≤
        4 * (1 + Δ / 4) ^ (-Δ * (K : ℝ) / 14) +
          (28 / Δ) * spatialAlphaMixing C μ (K * B) D := by
  intro Δ
  exact ⟨fun z ↦ (hC_id z).integral_eq, (hC_id _).integrable_iff.mpr hC_int,
    measureReal_spatial_mom_ge_le_rpow hC_meas hx
      (fun l ↦ by simpa only [seqBlockAvg_serializedField] using hgroup l) hcorr hmed hΔ hKΔ⟩

/-- **Chebyshev pairwise-group concentration bound for bulk spatial sampling**: without invoking
Rio's inequality, under the hypotheses of `measureReal_spatial_mom_ge_le_rio` (`Δ = 1/2 - n_o/K - ε
> 0`), the outer deviation probability is bounded using only pairwise `2 * B`-point mixing by
`((1 / 4) + (K - 1) * spatialAlphaMixing C μ (2 * B) D) / (K * Δ ^ 2)`. -/
theorem measureReal_spatial_mom_ge_le_chebyshev {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) :
    let Δ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      ((1 / 4 : ℝ) + ((K : ℝ) - 1) * spatialAlphaMixing C μ (2 * B) D) /
        ((K : ℝ) * Δ ^ 2) := by
  intro Δ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let Y := serializedField K B C x
  have hY_meas : ∀ n, Measurable (Y n) := measurable_serializedField hC_meas x
  let G (l : ℕ) : Set Ω := {ω | δ ≤ |seqBlockAvg B Y l ω - mean_C|}
  have hG_block : ∀ l : ℕ, MeasurableSet[blockSigma B Y l] (G l) :=
    groupDevEvent_blockSigma_measurable B Y mean_C δ
  have hG_meas : ∀ l : ℕ, MeasurableSet (G l) := fun l ↦ (blockSigma_le hY_meas) (G l) (hG_block l)
  let Z : ℕ → Ω → ℝ := fun l ↦ if l < K then (G l).indicator (fun _ ↦ (1 : ℝ)) else 0
  have hZ_eq : ∀ l < K, Z l = (G l).indicator (fun _ ↦ (1 : ℝ)) := fun l hl ↦ by simp [Z, hl]
  have hZ_Lp : ∀ l < K, MemLp (Z l) 2 μ := fun l hl ↦ by
    rw [hZ_eq l hl]
    exact MemLp.of_bound (measurable_const.indicator (hG_meas l)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ G l <;> simp [hω])
  have hZ_mean : ∀ l < K, ∫ ω', Z l ω' ∂μ ≤ ε := fun l hl ↦ by
    rw [hZ_eq l hl, integral_indicator (hG_meas l), setIntegral_const, smul_eq_mul, mul_one]
    exact hgroup ⟨l, hl⟩
  let S_Z : Ω → ℝ := ∑ l ∈ Finset.range K, Z l
  have hSZ_Lp : MemLp S_Z 2 μ := memLp_finsetSum' (Finset.range K) fun l hl ↦
    hZ_Lp l (Finset.mem_range.mp hl)
  have hincl : {ω | δ ≤ |hat_μ ω - mean_C|} ⊆ {ω | (K : ℝ) * Δ ≤ |S_Z ω - ∫ ω', S_Z ω' ∂μ|} := by
    intro ω hω
    have h1 := centering_inclusion_of_sum_indicator_ge hZ_mean
      (sum_uncorrupted_group_indicator_ge_of_median_ge hcorr hmed hω)
    have hSZ_sub : S_Z ω - ∫ ω', S_Z ω' ∂μ = ∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ) := by
      simp only [S_Z, Finset.sum_apply]
      rw [integral_finsetSum (Finset.range K) fun l hl ↦
        (hZ_Lp l (Finset.mem_range.mp hl)).integrable one_le_two, Finset.sum_sub_distrib]
    rw [← hSZ_sub] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hK_pos.le
    rwa [show (K : ℝ) * ((1 / (K : ℝ)) * |S_Z ω - ∫ ω', S_Z ω' ∂μ|) =
      |S_Z ω - ∫ ω', S_Z ω' ∂μ| by field_simp [hK_pos.ne']] at hmul
  have hZ_var : ∀ m < K, Var[Z m; μ] ≤ 1 / 4 := fun m hmK ↦ by
    rw [hZ_eq m hmK]
    have hb : ∀ᵐ ω ∂μ, (G m).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∈ Set.Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ G m <;> simp [hω]
    exact (variance_le_sq_of_bounded hb
      (measurable_const.indicator (hG_meas m)).aemeasurable).trans_eq (by norm_num)
  have hZ_cov : ∀ l m, l < m → m < K →
      cov[Z l, Z m; μ] ≤ spatialAlphaMixing C μ (2 * B) D := fun l m hlm hmK ↦ by
    have hlK : l < K := hlm.trans hmK
    rw [hZ_eq l hlK, hZ_eq m hmK]
    exact cov_block_indicators_le_spatialAlphaMixing hC_meas hx
      (l := ⟨l, hlK⟩) (m := ⟨m, hmK⟩) (fun h ↦ hlm.ne (congrArg Fin.val h))
      (hG_block l) (hG_block m)
  have hvar_le := variance_sum_range_binary_le_of_pairwise_cov hZ_Lp hZ_var hZ_cov
  have hcheb : μ.real {ω | (K : ℝ) * Δ ≤ |S_Z ω - ∫ ω', S_Z ω' ∂μ|} ≤
      Var[S_Z; μ] / ((K : ℝ) * Δ) ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hSZ_Lp (mul_pos hK_pos hΔ))).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  exact (measureReal_mono hincl).trans <| hcheb.trans <|
    (div_le_div_of_nonneg_right hvar_le (sq_nonneg _)).trans_eq (by field_simp [hK_pos.ne'])

/-- Additive simplification of the spatial Chebyshev bound: for `[NeZero K]` and `0 < Δ`,
`((1 / 4) + (K - 1) * spatialAlphaMixing C μ (2 * B) D) / (K * Δ ^ 2) ≤`
`1 / (4 * K * Δ ^ 2) + spatialAlphaMixing C μ (2 * B) D / Δ ^ 2`. -/
theorem spatial_chebyshev_bound_le {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    (C : H → Ω → ℝ) (μ : Measure Ω) {K : ℕ} [NeZero K] (B : ℕ) (D : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ((1 / 4 : ℝ) + ((K : ℝ) - 1) * spatialAlphaMixing C μ (2 * B) D) / ((K : ℝ) * Δ ^ 2) ≤
      1 / (4 * (K : ℝ) * Δ ^ 2) + spatialAlphaMixing C μ (2 * B) D / Δ ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hα_nn : 0 ≤ spatialAlphaMixing C μ (2 * B) D := spatialAlphaMixing_nonneg C μ (2 * B) D
  have hnum : (1 / 4 : ℝ) + ((K : ℝ) - 1) * spatialAlphaMixing C μ (2 * B) D ≤
      (1 / 4 : ℝ) + (K : ℝ) * spatialAlphaMixing C μ (2 * B) D := by linarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (by field_simp [hK_pos.ne', hΔ.ne'])

/-- Combined additive Chebyshev bound
`μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤ 1 / (4 * K * Δ ^ 2) + α^C_{2B}(D) / Δ ^ 2`. -/
theorem measureReal_spatial_mom_ge_le_chebyshev_add {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) :
    let Δ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      1 / (4 * (K : ℝ) * Δ ^ 2) + spatialAlphaMixing C μ (2 * B) D / Δ ^ 2 := by
  intro Δ
  exact (measureReal_spatial_mom_ge_le_chebyshev hC_meas hx hgroup hcorr hmed hΔ).trans
    (spatial_chebyshev_bound_le C μ B D hΔ)

/-- Uncorrupted (`n_o = 0`) specialization of `measureReal_spatial_mom_ge_le_chebyshev`. -/
theorem measureReal_spatial_mom_uncorrupted_ge_le_chebyshev {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero K]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {mean_C δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - mean_C|} ≤ ε)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B (serializedField K B C x) l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - ε) :
    let Δ : ℝ := 1 / 2 - ε
    μ.real {ω | δ ≤ |hat_μ ω - mean_C|} ≤
      ((1 / 4 : ℝ) + ((K : ℝ) - 1) * spatialAlphaMixing C μ (2 * B) D) /
        ((K : ℝ) * Δ ^ 2) := by
  intro Δ
  simpa [Δ] using measureReal_spatial_mom_ge_le_chebyshev hC_meas hx hgroup
    (isBlockCorruptedAtMost_self K B 0 (serializedField K B C x)) hmed (by simpa using hΔ)

/-- Identically-distributed-field specialization of `measureReal_spatial_mom_ge_le_chebyshev` with
target mean `∫ ω, C z₀ ω ∂μ`. -/
theorem measureReal_spatial_mom_identDistrib_ge_le_chebyshev {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] [NeZero B]
    {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ) (hC_int : Integrable (C z₀) μ)
    {D : ℝ} {x : Fin K → Fin B → H} (hx : IsWellSeparatedDesign D x) {δ ε : ℝ}
    (hgroup : ∀ l : Fin K,
      μ.real {ω | δ ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, C (x l j) ω) - ∫ ω', C z₀ ω' ∂μ|} ≤ ε)
    {Y_corr : ℕ → Ω → ℝ} (hcorr : IsBlockCorruptedAtMost K B n_o (serializedField K B C x) Y_corr)
    {hat_μ : Ω → ℝ}
    (hmed : ∀ ω, IsSampleMedian (fun l : Fin K ↦ seqBlockAvg B Y_corr l.1 ω) (hat_μ ω))
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε) :
    let Δ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - ε
    (∀ z, ∫ ω, C z ω ∂μ = ∫ ω, C z₀ ω ∂μ) ∧
      Integrable (C (x ⟨0, NeZero.pos K⟩ ⟨0, NeZero.pos B⟩)) μ ∧
      μ.real {ω | δ ≤ |hat_μ ω - ∫ ω', C z₀ ω' ∂μ|} ≤
        ((1 / 4 : ℝ) + ((K : ℝ) - 1) * spatialAlphaMixing C μ (2 * B) D) /
          ((K : ℝ) * Δ ^ 2) := by
  intro Δ
  exact ⟨fun z ↦ (hC_id z).integral_eq, (hC_id _).integrable_iff.mpr hC_int,
    measureReal_spatial_mom_ge_le_chebyshev hC_meas hx
      (fun l ↦ by simpa only [seqBlockAvg_serializedField] using hgroup l) hcorr hmed hΔ⟩

end BulkSamplingMoM

/-! ### 5. Single-Group Variance and Truncation Bounds -/

section SingleGroupBounds

/-- Local intra-group strong-mixing sum
$A^{\mathrm{loc}}_l := \frac{1}{2B} \sum_{i \ne j} \alpha^C_2(d(x_{l,i}, x_{l,j}))$ for the `l`-th
group of a spatial design `x : Fin K → Fin B → H`. -/
noncomputable def localGroupMixingSum {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    {K B : ℕ} (C : H → Ω → ℝ) (μ : Measure Ω) (x : Fin K → Fin B → H) (l : Fin K) : ℝ :=
  (1 / (2 * (B : ℝ))) *
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ p.1 ≠ p.2),
      spatialAlphaMixing C μ 2 (dist (x l p.1) (x l p.2))

/-- Definitional equality for `Papers.«arxiv-2610.15974».localGroupMixingSum`. -/
lemma localGroupMixingSum_def {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    {K B : ℕ} (C : H → Ω → ℝ) (μ : Measure Ω) (x : Fin K → Fin B → H) :
    localGroupMixingSum C μ x = fun l ↦
      (1 / (2 * (B : ℝ))) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ p.1 ≠ p.2),
          spatialAlphaMixing C μ 2 (dist (x l p.1) (x l p.2)) := rfl

@[simp, grind =]
lemma localGroupMixingSum_apply {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    {K B : ℕ} (C : H → Ω → ℝ) (μ : Measure Ω) (x : Fin K → Fin B → H) (l : Fin K) :
    localGroupMixingSum C μ x l =
      (1 / (2 * (B : ℝ))) *
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ p.1 ≠ p.2),
          spatialAlphaMixing C μ 2 (dist (x l p.1) (x l p.2)) := rfl

/-- Nonnegativity of `localGroupMixingSum C μ x l`. -/
theorem localGroupMixingSum_nonneg {Ω H : Type*} [MeasurableSpace Ω] [PseudoMetricSpace H]
    {K B : ℕ} (C : H → Ω → ℝ) (μ : Measure Ω) (x : Fin K → Fin B → H) (l : Fin K) :
    0 ≤ localGroupMixingSum C μ x l :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ spatialAlphaMixing_nonneg C μ 2 _)

private lemma variance_sum_fin_le_diag_offDiag {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℕ} {W : Fin B → Ω → ℝ}
    (hW : ∀ j, MemLp (W j) 2 μ) {γ₀ : ℝ} {γ : Fin B × Fin B → ℝ}
    (hdiag : ∀ j, Var[W j; μ] ≤ γ₀)
    (hoff : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ p.1 ≠ p.2),
      cov[W p.1, W p.2; μ] ≤ γ p) :
    Var[∑ j : Fin B, W j; μ] ≤ (B : ℝ) * γ₀ +
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ p.1 ≠ p.2), γ p := by
  rw [variance_sum hW, ← Finset.sum_product',
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun p : Fin B × Fin B ↦ p.1 ≠ p.2)]
  have hdiag_sum :
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ ¬ p.1 ≠ p.2),
        cov[W p.1, W p.2; μ] ≤ (B : ℝ) * γ₀ := by
    have heq : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin B × Fin B ↦ ¬ p.1 ≠ p.2),
        cov[W p.1, W p.2; μ]) = ∑ j : Fin B, Var[W j; μ] :=
      Finset.sum_nbij' (fun p ↦ p.1) (fun j ↦ (j, j)) (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ j, Finset.mem_univ j⟩, not_not.mpr rfl⟩)
        (fun p hp ↦ Prod.ext rfl (not_not.mp (Finset.mem_filter.mp hp).2)) (fun _ _ ↦ rfl)
        fun p hp ↦ by
          rw [← not_not.mp (Finset.mem_filter.mp hp).2, covariance_self (hW p.1).aemeasurable]
    rw [heq]; exact (Finset.sum_le_sum fun j _ ↦ hdiag j).trans_eq (by simp)
  linarith [Finset.sum_le_sum hoff]

private lemma spatialGroup_meas_ge_le_of_variance {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B : ℕ} [NeZero B]
    {C : H → Ω → ℝ} {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ)
    {x : Fin K → Fin B → H} (l : Fin K) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hLp : MemLp (fun ω ↦ g (C z₀ ω)) 2 μ) {η V : ℝ} (hη : 0 < η)
    (hvar : Var[∑ j : Fin B, (fun ω ↦ g (C (x l j) ω)); μ] ≤ V) :
    μ.real {ω | η ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, g (C (x l j) ω)) - ∫ ω', g (C z₀ ω') ∂μ|} ≤
      V / ((B : ℝ) ^ 2 * η ^ 2) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  let S_B : Ω → ℝ := ∑ j : Fin B, (fun ω ↦ g (C (x l j) ω))
  have hW_Lp : ∀ j : Fin B, MemLp (fun ω ↦ g (C (x l j) ω)) 2 μ := fun j ↦
    ((hC_id (x l j)).comp hg_meas).symm.memLp_snd hLp
  have hSB_Lp : MemLp S_B 2 μ := memLp_finsetSum' Finset.univ fun j _ ↦ hW_Lp j
  have hSB_mean : ∫ ω, S_B ω ∂μ = (B : ℝ) * ∫ ω, g (C z₀ ω) ∂μ := by
    simp only [S_B, Finset.sum_apply]
    rw [integral_finsetSum (f := fun (j : Fin B) ω ↦ g (C (x l j) ω)) Finset.univ
      fun j _ ↦ (hW_Lp j).integrable one_le_two]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin B)),
        ∫ ω, g (C (x l j) ω) ∂μ = ∫ ω, g (C z₀ ω) ∂μ := fun j _ ↦
      ((hC_id (x l j)).comp hg_meas).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hevent : {ω | η ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, g (C (x l j) ω)) - ∫ ω', g (C z₀ ω') ∂μ|} =
      {ω | (B : ℝ) * η ≤ |S_B ω - ∫ ω', S_B ω' ∂μ|} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hSB_mean]
    rw [show S_B ω - (B : ℝ) * ∫ ω', g (C z₀ ω') ∂μ =
        (B : ℝ) * ((B : ℝ)⁻¹ * (∑ j : Fin B, g (C (x l j) ω)) - ∫ ω', g (C z₀ ω') ∂μ) by
        simp only [S_B, Finset.sum_apply]; field_simp [hB_pos.ne'],
      abs_mul, abs_of_pos hB_pos]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hB_pos.le, fun h ↦ le_of_mul_le_mul_left h hB_pos⟩
  rw [hevent, measureReal_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hSB_Lp (mul_pos hB_pos hη))).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))).trans <| by
    rw [show ((B : ℝ) * η) ^ 2 = (B : ℝ) ^ 2 * η ^ 2 by ring]
    exact div_le_div_of_nonneg_right hvar (by positivity)

/-- **Single-group deviation bound (i)** for measurable-set indicators of an identically
distributed spatial field: for `p = μ.real (C z₀ ⁻¹' S)` and `0 < η`,
`μ.real {ω | η ≤ |B⁻¹ ∑_{j : Fin B} 1_S(C(x_{l,j})(ω)) - p|} ≤`
`(p(1 - p) + 2 * ((1 / (2B)) ∑_{i ≠ j} min(α^C_2(d(x_{l,i}, x_{l,j})), p(1 - p)))) / (B η^2)`. -/
theorem measureReal_spatialGroup_indicator_ge_le {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero B] {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ)
    (x : Fin K → Fin B → H) (l : Fin K) {S : Set ℝ} (hS : MeasurableSet S) {η : ℝ} (hη : 0 < η) :
    let p : ℝ := μ.real (C z₀ ⁻¹' S)
    μ.real {ω | η ≤ |(B : ℝ)⁻¹ *
        (∑ j : Fin B, S.indicator (fun _ ↦ (1 : ℝ)) (C (x l j) ω)) - p|} ≤
      (p * (1 - p) + 2 * ((1 / (2 * (B : ℝ))) *
          ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin B × Fin B ↦ q.1 ≠ q.2),
            min (spatialAlphaMixing C μ 2 (dist (x l q.1) (x l q.2))) (p * (1 - p)))) /
        ((B : ℝ) * η ^ 2) := by
  intro p; classical
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_one.indicator hS
  let W (j : Fin B) (ω : Ω) : ℝ := g (C (x l j) ω)
  have hW_ind : ∀ z : H, (fun ω ↦ g (C z ω)) = (C z ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
    intro z; ext ω; by_cases h : C z ω ∈ S <;> simp [g, h]
  have hp_mem : ∀ z : H, μ.real (C z ⁻¹' S) = p := fun z ↦ by
    simp [p, measureReal_def, (hC_id z).measure_mem_eq hS]
  have hp_mean : ∫ ω', g (C z₀ ω') ∂μ = p := by
    rw [hW_ind z₀, integral_indicator (hS.preimage (hC_meas z₀)), setIntegral_const,
      smul_eq_mul, mul_one]
  have h0_Lp : MemLp (fun ω ↦ g (C z₀ ω)) 2 μ := MemLp.of_bound
    (hg_meas.comp (hC_meas z₀)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by dsimp [g]; by_cases h : C z₀ ω ∈ S <;> simp [h])
  have hW_Lp : ∀ j : Fin B, MemLp (W j) 2 μ := fun j ↦
    ((hC_id (x l j)).comp hg_meas).symm.memLp_snd h0_Lp
  have hvar_j : ∀ j : Fin B, Var[W j; μ] = p * (1 - p) := fun j ↦ by
    have hmean : ∫ ω, W j ω ∂μ = p := by
      change ∫ ω, g (C (x l j) ω) ∂μ = p
      rw [hW_ind (x l j), integral_indicator (hS.preimage (hC_meas _)), setIntegral_const,
        smul_eq_mul, mul_one, hp_mem]
    have hpow : ∫ ω, (W j ^ 2) ω ∂μ = p := by
      rw [show (fun ω ↦ (W j ^ 2) ω) = W j by
        ext ω; change (W j ω) ^ 2 = W j ω
        dsimp [W, g]; by_cases h : C (x l j) ω ∈ S <;> simp [h], hmean]
    rw [variance_eq_sub (hW_Lp j), hpow, hmean]; ring
  have hcov_pair : ∀ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin B × Fin B ↦ q.1 ≠ q.2),
      cov[W q.1, W q.2; μ] ≤
        min (spatialAlphaMixing C μ 2 (dist (x l q.1) (x l q.2))) (p * (1 - p)) := by
    intro q _
    have hcov_eq : cov[W q.1, W q.2; μ] =
        μ.real ((C (x l q.1) ⁻¹' S) ∩ (C (x l q.2) ⁻¹' S)) - p * p := by
      dsimp only [W]
      rw [hW_ind (x l q.1), hW_ind (x l q.2),
        cov_indicators_eq_sub (hS.preimage (hC_meas _)) (hS.preimage (hC_meas _)),
        hp_mem (x l q.1), hp_mem (x l q.2)]
    rw [hcov_eq]; refine le_min ?_ ?_
    · have h1_comap : MeasurableSet[MeasurableSpace.comap (C (x l q.1)) inferInstance]
          (C (x l q.1) ⁻¹' S) := ⟨S, hS, rfl⟩
      have h2_comap : MeasurableSet[MeasurableSpace.comap (C (x l q.2)) inferInstance]
          (C (x l q.2) ⁻¹' S) := ⟨S, hS, rfl⟩
      rw [show p * p = μ.real (C (x l q.1) ⁻¹' S) * μ.real (C (x l q.2) ⁻¹' S) by
        rw [hp_mem (x l q.1), hp_mem (x l q.2)]]
      exact (le_abs_self _).trans <| (le_alphaMixing h1_comap h2_comap).trans
        (alphaMixing_comap_coord_le_spatialAlphaMixing_two C μ (x l q.1) (x l q.2))
    · have hsub_le : μ.real ((C (x l q.1) ⁻¹' S) ∩ (C (x l q.2) ⁻¹' S)) ≤ p :=
        (measureReal_mono (Set.inter_subset_left :
          (C (x l q.1) ⁻¹' S) ∩ (C (x l q.2) ⁻¹' S) ⊆ C (x l q.1) ⁻¹' S)).trans_eq
          (hp_mem (x l q.1))
      linarith
  have hmain := spatialGroup_meas_ge_le_of_variance hC_id l hg_meas h0_Lp hη
    (variance_sum_fin_le_diag_offDiag hW_Lp (fun j ↦ (hvar_j j).le) hcov_pair)
  rw [hp_mean] at hmain
  exact hmain.trans_eq (by field_simp [hB_pos.ne', hη.ne'])

/-- **Single-group deviation bound (ii)** for bounded measurable transformations `|g y| ≤ a` of an
identically distributed spatial field:
`μ.real {ω | η ≤ |B⁻¹ ∑_{j : Fin B} g(C(x_{l,j})(ω)) - ∫ g(C(z₀)) ∂μ|} ≤`
`a ^ 2 * (1 + 8 * localGroupMixingSum C μ x l) / (B * η ^ 2)`. -/
theorem measureReal_spatialGroup_bounded_ge_le {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero B] {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ) (x : Fin K → Fin B → H) (l : Fin K)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {a : ℝ} (ha : ∀ y, |g y| ≤ a) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, g (C (x l j) ω)) - ∫ ω', g (C z₀ ω') ∂μ|} ≤
      a ^ 2 * (1 + 8 * localGroupMixingSum C μ x l) / ((B : ℝ) * η ^ 2) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  let W (j : Fin B) (ω : Ω) : ℝ := g (C (x l j) ω)
  have h0_Lp : MemLp (fun ω ↦ g (C z₀ ω)) 2 μ := MemLp.of_bound
    (hg_meas.comp (hC_meas z₀)).aestronglyMeasurable a
    (Eventually.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using ha _)
  have hW_Lp : ∀ j : Fin B, MemLp (W j) 2 μ := fun j ↦
    ((hC_id (x l j)).comp hg_meas).symm.memLp_snd h0_Lp
  have hvar_j : ∀ j : Fin B, Var[W j; μ] ≤ a ^ 2 := fun j ↦
    (variance_le_expectation_sq (hW_Lp j).aestronglyMeasurable).trans <|
      (integral_mono (hW_Lp j).integrable_sq (integrable_const _) fun ω ↦ by
        rw [← sq_abs (W j ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha _) 2).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
  have hcov_pair : ∀ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin B × Fin B ↦ q.1 ≠ q.2),
      cov[W q.1, W q.2; μ] ≤
        4 * a ^ 2 * spatialAlphaMixing C μ 2 (dist (x l q.1) (x l q.2)) := by
    intro q _
    have hcov := abs_covariance_le_four_mul_alphaMixing (μ := μ)
      (hC_meas (x l q.1)).comap_le (hC_meas (x l q.2)).comap_le
      (hg_meas.comp (comap_measurable (C (x l q.1)))).stronglyMeasurable
      (hg_meas.comp (comap_measurable (C (x l q.2)))).stronglyMeasurable
      (Eventually.of_forall fun _ ↦ ha _) (Eventually.of_forall fun _ ↦ ha _)
    have hα := alphaMixing_comap_coord_le_spatialAlphaMixing_two C μ (x l q.1) (x l q.2)
    have ha0 : 0 ≤ a :=
      (abs_nonneg _).trans (ha (C z₀ (MeasureTheory.nonempty_of_isProbabilityMeasure μ).some))
    have hmul : 4 * alphaMixing (MeasurableSpace.comap (C (x l q.1)) inferInstance)
          (MeasurableSpace.comap (C (x l q.2)) inferInstance) μ * a * a ≤
        4 * spatialAlphaMixing C μ 2 (dist (x l q.1) (x l q.2)) * a * a :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα (by positivity)) ha0) ha0
    exact (le_abs_self _).trans (hcov.trans (hmul.trans_eq (by ring)))
  refine (spatialGroup_meas_ge_le_of_variance hC_id l hg_meas h0_Lp hη
    (variance_sum_fin_le_diag_offDiag hW_Lp hvar_j hcov_pair)).trans_eq ?_
  rw [localGroupMixingSum_apply, ← Finset.mul_sum]; field_simp [hB_pos.ne', hη.ne']; ring

/-- **Single-group deviation bound (iii) for general measurable transformations** `g : ℝ → ℝ` via
level-`M` (`0 ≤ M`) truncation of an identically distributed spatial field:
`μ.real {ω | δ ≤ |B⁻¹ ∑_{j : Fin B} g(C(x_{l,j})(ω)) - ∫ g(C(z₀)) ∂μ|} ≤`
`4 * M ^ 2 * (1 + 8 * localGroupMixingSum C μ x l) / (B * δ ^ 2) +`
`4 * (∫ max 0 (|g(C(z₀))| - M) ∂μ) / δ`. -/
theorem measureReal_spatialGroup_fun_trunc_ge_le {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero B] {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ) (x : Fin K → Fin B → H) (l : Fin K)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (C z₀ ω)) μ)
    {M : ℝ} (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |(B : ℝ)⁻¹ * (∑ j : Fin B, g (C (x l j) ω)) - ∫ ω', g (C z₀ ω') ∂μ|} ≤
      4 * M ^ 2 * (1 + 8 * localGroupMixingSum C μ x l) / ((B : ℝ) * δ ^ 2) +
        4 * (∫ ω', max (0 : ℝ) (|g (C z₀ ω')| - M) ∂μ) / δ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  let gM : ℝ → ℝ := fun y ↦ max (-M) (min M (g y))
  let rM : ℝ → ℝ := fun y ↦ g y - gM y
  have hgM_meas : Measurable gM := measurable_const.max (measurable_const.min hg_meas)
  have hrM_meas : Measurable rM := hg_meas.sub hgM_meas
  have hgM_bd : ∀ y, |gM y| ≤ M := fun y ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hrM_abs : ∀ y, |rM y| = max (0 : ℝ) (|g y| - M) := fun y ↦ by
    dsimp only [rM, gM]; rcases le_total (g y) (-M) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    · rcases le_total (g y) M with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero,
          max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩))]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have hgM_int : Integrable (fun ω ↦ gM (C z₀ ω)) μ := Integrable.of_bound
    (hgM_meas.comp (hC_meas z₀)).aestronglyMeasurable M
    (Eventually.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hgM_bd _)
  have hrM_int : Integrable (fun ω ↦ rM (C z₀ ω)) μ := hg_int.sub hgM_int
  let Dm (f : ℝ → ℝ) (ω : Ω) : ℝ :=
    (B : ℝ)⁻¹ * (∑ j : Fin B, f (C (x l j) ω)) - ∫ ω', f (C z₀ ω') ∂μ
  have hDm_decomp : ∀ ω, Dm g ω = Dm gM ω + Dm rM ω := fun ω ↦ by
    dsimp only [Dm]
    rw [show (∑ j : Fin B, g (C (x l j) ω)) =
          (∑ j : Fin B, gM (C (x l j) ω)) + ∑ j : Fin B, rM (C (x l j) ω) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [rM],
      show ∫ ω', g (C z₀ ω') ∂μ = ∫ ω', gM (C z₀ ω') ∂μ + ∫ ω', rM (C z₀ ω') ∂μ by
        rw [← integral_add hgM_int hrM_int]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [rM])]; ring
  have hincl : {ω | δ ≤ |Dm g ω|} ⊆ {ω | δ / 2 ≤ |Dm gM ω|} ∪ {ω | δ / 2 ≤ |Dm rM ω|} := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hnot
    have htri : |Dm g ω| ≤ |Dm gM ω| + |Dm rM ω| := hDm_decomp ω ▸ abs_add_le _ _
    have hge : δ ≤ |Dm g ω| := hω
    linarith [hnot.1, hnot.2, htri, hge]
  have h1 := measureReal_spatialGroup_bounded_ge_le hC_meas hC_id x l hgM_meas hgM_bd (half_pos hδ)
  have hrM_id_int : ∀ z, Integrable (fun ω ↦ rM (C z ω)) μ := fun z ↦
    ((hC_id z).comp hrM_meas).integrable_iff.mpr hrM_int
  have hmarkov : μ.real {ω | δ / 2 ≤ |Dm rM ω|} ≤
      4 * (∫ ω', max (0 : ℝ) (|g (C z₀ ω')| - M) ∂μ) / δ := by
    let E : Set Ω := {ω | δ / 2 ≤ |Dm rM ω|}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const <|
      continuous_abs.measurable.comp <| ((measurable_const_mul (B : ℝ)⁻¹).comp
        (Finset.measurable_sum Finset.univ fun j _ ↦ hrM_meas.comp (hC_meas (x l j)))).sub
        measurable_const
    have hDm_int : Integrable (Dm rM) μ :=
      ((integrable_finsetSum Finset.univ fun j _ ↦ hrM_id_int (x l j)).const_mul _).sub
        (integrable_const _)
    have hadd1 : Integrable (fun ω ↦ (B : ℝ)⁻¹ * ∑ j : Fin B, |rM (C (x l j) ω)|) μ :=
      (integrable_finsetSum Finset.univ fun j _ ↦ (hrM_id_int (x l j)).abs).const_mul _
    have hsum_abs_int : ∫ ω, (B : ℝ)⁻¹ * ∑ j : Fin B, |rM (C (x l j) ω)| ∂μ =
        ∫ ω, |rM (C z₀ ω)| ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hrM_id_int (x l j)).abs]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin B)),
          ∫ ω, |rM (C (x l j) ω)| ∂μ = ∫ ω, |rM (C z₀ ω)| ∂μ := fun j _ ↦
        ((hC_id (x l j)).comp (continuous_abs.measurable.comp hrM_meas)).integral_eq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hB_pos.ne']
    have hmean_rM : ∫ ω, |Dm rM ω| ∂μ ≤ 2 * ∫ ω, max (0 : ℝ) (|g (C z₀ ω)| - M) ∂μ :=
      (integral_mono hDm_int.abs (hadd1.add (integrable_const _)) fun ω ↦ by
        dsimp only [Dm]
        have h1' : |(B : ℝ)⁻¹ * ∑ j : Fin B, rM (C (x l j) ω)| ≤
            (B : ℝ)⁻¹ * ∑ j : Fin B, |rM (C (x l j) ω)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)⁻¹)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        have h2' : |∫ ω', rM (C z₀ ω') ∂μ| ≤ ∫ ω', |rM (C z₀ ω')| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun ω' ↦ rM (C z₀ ω')
        exact (abs_sub _ _).trans (add_le_add h1' h2')).trans_eq <| by
          dsimp only [Pi.add_apply]
          rw [integral_add hadd1 (integrable_const _), hsum_abs_int, integral_const,
            probReal_univ, one_smul]; simp_rw [hrM_abs]; ring
    have hE_le : (δ / 2) * μ.real E ≤ ∫ ω, |Dm rM ω| ∂μ := by
      rw [show (δ / 2) * μ.real E = ∫ ω, E.indicator (fun _ ↦ δ / 2) ω ∂μ by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]]
      refine integral_mono ((integrable_const _).indicator hE_meas) hDm_int.abs fun ω ↦ ?_
      by_cases hω : ω ∈ E <;> simp [hω, show ω ∈ E → δ / 2 ≤ |Dm rM ω| from id]
    rw [le_div_iff₀ hδ]; linarith [hE_le.trans hmean_rM]
  exact (measureReal_mono hincl).trans <| (measureReal_union_le _ _).trans <|
    (add_le_add h1 hmarkov).trans_eq (by ring)

/-- **Single-group truncation bound (iii) for the spatial group mean**: for an identically
distributed integrable real-valued field `C : H → Ω → ℝ`, level `0 ≤ M`, and tolerance `0 < δ`,
`μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - ∫ C z₀ ∂μ|} ≤`
`4 * M ^ 2 * (1 + 8 * localGroupMixingSum C μ x l) / (B * δ ^ 2) +`
`4 * (∫ max 0 (|C z₀| - M) ∂μ) / δ`. -/
theorem measureReal_spatialGroup_trunc_ge_le {Ω H : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B : ℕ} [NeZero B] {C : H → Ω → ℝ} (hC_meas : ∀ z, Measurable (C z))
    {z₀ : H} (hC_id : ∀ z, IdentDistrib (C z) (C z₀) μ μ) (hC_int : Integrable (C z₀) μ)
    (x : Fin K → Fin B → H) (l : Fin K) {M : ℝ} (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |seqBlockAvg B (serializedField K B C x) l.1 ω - ∫ ω', C z₀ ω' ∂μ|} ≤
      4 * M ^ 2 * (1 + 8 * localGroupMixingSum C μ x l) / ((B : ℝ) * δ ^ 2) +
        4 * (∫ ω', max (0 : ℝ) (|C z₀ ω'| - M) ∂μ) / δ := by
  simpa only [seqBlockAvg_serializedField, id_eq] using
    measureReal_spatialGroup_fun_trunc_ge_le hC_meas hC_id x l measurable_id hC_int hM hδ

end SingleGroupBounds

/-! ### 6. Euclidean $\mathbb{R}^3$ Ball-Packing Design Bound -/

section SpatialDesignBound

/-- **Euclidean $\mathbb{R}^3$ ball-packing bound on the number of well-separated groups**: if
`H_set ⊆ EuclideanSpace ℝ (Fin 3)` has finite `(D / 2)`-thickening volume (`0 < D`), `[NeZero B]`,
and `x : Fin K → Fin B → EuclideanSpace ℝ (Fin 3)` is a `D`-well-separated design with all sampling
points in `H_set`, then `(K : ℝ) ≤ volume.real (Metric.thickening (D / 2) H_set) / (π * D ^ 3 / 6)`.
-/
theorem le_volume_thickening_div_of_isWellSeparatedDesign
    {H_set : Set (EuclideanSpace ℝ (Fin 3))} {K B : ℕ} [NeZero B] {D : ℝ} (hD : 0 < D)
    (hvol : volume (Metric.thickening (D / 2) H_set) ≠ ⊤)
    {x : Fin K → Fin B → EuclideanSpace ℝ (Fin 3)}
    (hx_mem : ∀ l j, x l j ∈ H_set) (hx_sep : IsWellSeparatedDesign D x) :
    (K : ℝ) ≤ volume.real (Metric.thickening (D / 2) H_set) / (Real.pi * D ^ 3 / 6) := by
  let j₀ : Fin B := ⟨0, NeZero.pos B⟩
  let c : Fin K → EuclideanSpace ℝ (Fin 3) := fun l ↦ x l j₀
  have hdisj : Pairwise (Function.onFun Disjoint fun l : Fin K ↦ Metric.ball (c l) (D / 2)) :=
    fun l l' hne ↦ Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rw [Metric.mem_ball] at hy1 hy2
      linarith [dist_triangle_left (c l) (c l') y, hx_sep l l' hne j₀ j₀]
  have hsub : (⋃ l : Fin K, Metric.ball (c l) (D / 2)) ⊆ Metric.thickening (D / 2) H_set :=
    Set.iUnion_subset fun l ↦ Metric.ball_subset_thickening (hx_mem l j₀) (D / 2)
  have hball_vol : ∀ l : Fin K,
      volume (Metric.ball (c l) (D / 2)) = ENNReal.ofReal (Real.pi * D ^ 3 / 6) := fun l ↦ by
    rw [EuclideanSpace.volume_ball_fin_three (c l) (D / 2),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ D / 2) 3,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (D / 2) ^ 3)]
    congr 1; ring
  have hunion_vol : volume (⋃ l : Fin K, Metric.ball (c l) (D / 2)) =
      ENNReal.ofReal ((K : ℝ) * (Real.pi * D ^ 3 / 6)) := by
    rw [measure_iUnion hdisj fun _ ↦ Metric.isOpen_ball.measurableSet, tsum_fintype]
    simp_rw [hball_vol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  have hle_real : (K : ℝ) * (Real.pi * D ^ 3 / 6) ≤
      volume.real (Metric.thickening (D / 2) H_set) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono hvol (hunion_vol ▸ measure_mono hsub))
  exact (le_div_iff₀ (by positivity : 0 < Real.pi * D ^ 3 / 6)).mpr hle_real

end SpatialDesignBound

end Papers.arxiv_2610_15974
