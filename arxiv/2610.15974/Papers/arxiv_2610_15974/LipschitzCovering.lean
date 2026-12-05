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

public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import Papers.arxiv_2610_15974.BlockBounds

/-!
# Covering-Number Single-Block Bounds for Lipschitz-Parametrized Classes

Formalizes Proposition 2.12 (`prop:Lipf`) of `arXiv:2610.15974v1` together with the $\ell^\infty$
hypercube covering-number bound for $[-R, R]^d$.

## Main declarations

* `Papers.«arxiv-2610.15974».satisfiesSeparabilityCond_of_lipschitz`
* `Papers.«arxiv-2610.15974».measureReal_blockSupDiscrepancy_ge_le_coveringNumber`
* `Papers.«arxiv-2610.15974».measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const`
* `Papers.«arxiv-2610.15974».coveringNumber_pi_Icc_le`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 2
(`\label{prop:Lipf}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section LipschitzCovering

/-- Every Lipschitz-parametrized function class `φ '' s` over a totally bounded subset `s` of a
pseudometric space satisfies `SatisfiesSeparabilityCond (Y 0) μ (φ '' s)` when each `φ θ ∘ Y 0` is
integrable and the Lipschitz envelope `Λ ∘ Y 0` is integrable (`0 ≤ Λ`). -/
theorem satisfiesSeparabilityCond_of_lipschitz
    {Ω α Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    {s : Set Θ} (hs : TotallyBounded s)
    {Y : ℕ → Ω → α} {μ : Measure Ω}
    {φ : Θ → α → ℝ} (hφ_int : ∀ θ ∈ s, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {Λ : α → ℝ} (hΛ_nonneg : ∀ y, 0 ≤ Λ y) (hΛ_int : Integrable (fun ω ↦ Λ (Y 0 ω)) μ)
    (hlip : ∀ θ ∈ s, ∀ θ' ∈ s, ∀ y, |φ θ y - φ θ' y| ≤ dist θ θ' * Λ y) :
    SatisfiesSeparabilityCond (Y 0) μ (φ '' s) := by
  have hsep_sub : TopologicalSpace.SeparableSpace s := hs.isSeparable.separableSpace
  obtain ⟨D_sub, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense s
  refine ⟨(fun p : s ↦ φ p.1) '' D_sub, by rintro _ ⟨p, _, rfl⟩; exact ⟨p.1, p.2, rfl⟩,
    hD_cnt.image _, fun f hf ↦ ?_⟩
  obtain ⟨θ, hθ, rfl⟩ := hf
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨θ, hθ⟩)
  have hu_tend : Tendsto (fun m ↦ dist (u m).1 θ) atTop (nhds 0) := by
    simpa only [Subtype.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hu_lim
  refine ⟨fun m ↦ φ (u m).1, fun m ↦ ⟨u m, hu_mem m, rfl⟩, fun y ↦ ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rcases eq_or_lt_of_le (hΛ_nonneg y) with hΛ0 | hΛpos
    · exact Eventually.of_forall fun m ↦ by
        rw [Real.dist_eq]
        exact (hlip (u m).1 (u m).2 θ hθ y).trans_lt (by rw [← hΛ0, mul_zero]; exact hε)
    · filter_upwards [hu_tend.eventually (gt_mem_nhds (div_pos hε hΛpos))] with m hm
      rw [Real.dist_eq]
      exact (hlip (u m).1 (u m).2 θ hθ y).trans_lt <|
        (mul_lt_mul_of_pos_right hm hΛpos).trans_eq (div_mul_cancel₀ ε hΛpos.ne')
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hI_nn : 0 ≤ ∫ ω, Λ (Y 0 ω) ∂μ := integral_nonneg fun ω ↦ hΛ_nonneg (Y 0 ω)
    have hint_bd : ∀ m, |∫ ω, (φ (u m).1 (Y 0 ω) - φ θ (Y 0 ω)) ∂μ| ≤
        dist (u m).1 θ * ∫ ω, Λ (Y 0 ω) ∂μ := fun m ↦
      calc
        |∫ ω, (φ (u m).1 (Y 0 ω) - φ θ (Y 0 ω)) ∂μ|
          ≤ ∫ ω, |φ (u m).1 (Y 0 ω) - φ θ (Y 0 ω)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ φ (u m).1 (Y 0 ω) - φ θ (Y 0 ω))
        _ ≤ ∫ ω, dist (u m).1 θ * Λ (Y 0 ω) ∂μ :=
            integral_mono ((hφ_int (u m).1 (u m).2).sub (hφ_int θ hθ)).abs
              (hΛ_int.const_mul _) fun ω ↦ hlip (u m).1 (u m).2 θ hθ (Y 0 ω)
        _ = dist (u m).1 θ * ∫ ω, Λ (Y 0 ω) ∂μ := integral_const_mul _ _
    rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
    · exact Eventually.of_forall fun m ↦ by
        rw [Real.dist_eq, ← integral_sub (hφ_int (u m).1 (u m).2) (hφ_int θ hθ)]
        exact (hint_bd m).trans_lt (by rw [← hI0, mul_zero]; exact hε)
    · filter_upwards [hu_tend.eventually (gt_mem_nhds (div_pos hε hIpos))] with m hm
      rw [Real.dist_eq, ← integral_sub (hφ_int (u m).1 (u m).2) (hφ_int θ hθ)]
      exact (hint_bd m).trans_lt <|
        (mul_lt_mul_of_pos_right hm hIpos).trans_eq (div_mul_cancel₀ ε hIpos.ne')

/-- Full-space (`s = Set.univ`) specialization of `satisfiesSeparabilityCond_of_lipschitz`. -/
theorem satisfiesSeparabilityCond_of_lipschitz_univ
    {Ω α Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (hΘ : TotallyBounded (Set.univ : Set Θ))
    {Y : ℕ → Ω → α} {μ : Measure Ω}
    {φ : Θ → α → ℝ} (hφ_int : ∀ θ, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {Λ : α → ℝ} (hΛ_nonneg : ∀ y, 0 ≤ Λ y) (hΛ_int : Integrable (fun ω ↦ Λ (Y 0 ω)) μ)
    (hlip : ∀ θ θ' y, |φ θ y - φ θ' y| ≤ dist θ θ' * Λ y) :
    SatisfiesSeparabilityCond (Y 0) μ (Set.range φ) := by
  simpa using satisfiesSeparabilityCond_of_lipschitz hΘ (fun θ _ ↦ hφ_int θ)
    hΛ_nonneg hΛ_int (fun θ _ θ' _ y ↦ hlip θ θ' y)

private lemma abs_centeredBlockMean_sub_le_of_lipschitz {Ω α Θ : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (B : ℕ) {Y : ℕ → Ω → α} {μ : Measure Ω}
    {φ : Θ → α → ℝ} {s : Set Θ} (hφ_int : ∀ θ ∈ s, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {Λ : α → ℝ} (hΛ_nonneg : ∀ y, 0 ≤ Λ y) (hΛ_int : Integrable (fun ω ↦ Λ (Y 0 ω)) μ)
    (hlip : ∀ θ ∈ s, ∀ θ' ∈ s, ∀ y, |φ θ y - φ θ' y| ≤ dist θ θ' * Λ y)
    {θ θ' : Θ} (hθ : θ ∈ s) (hθ' : θ' ∈ s) {η : ℝ} (hdist : dist θ θ' ≤ η) (l : ℕ) (ω : Ω) :
    |centeredBlockMean B Y μ (φ θ) l ω - centeredBlockMean B Y μ (φ θ') l ω| ≤
      η * ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω) + ∫ ω', Λ (Y 0 ω') ∂μ) := by
  have hsum_bd :
      |((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ (Y (l * B + j) ω)) -
        ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ' (Y (l * B + j) ω))| ≤
        η * ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ)⁻¹),
      ← Finset.sum_sub_distrib]
    calc
      (B : ℝ)⁻¹ * |∑ j ∈ Finset.Icc 1 B, (φ θ (Y (l * B + j) ω) - φ θ' (Y (l * B + j) ω))|
        ≤ (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, |φ θ (Y (l * B + j) ω) - φ θ' (Y (l * B + j) ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, η * Λ (Y (l * B + j) ω) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            (hlip θ hθ θ' hθ' _).trans (mul_le_mul_of_nonneg_right hdist (hΛ_nonneg _)))
            (by positivity)
      _ = η * ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω)) := by
          rw [← Finset.mul_sum]; ring
  have hint_bd : |∫ ω', φ θ (Y 0 ω') ∂μ - ∫ ω', φ θ' (Y 0 ω') ∂μ| ≤
      η * ∫ ω', Λ (Y 0 ω') ∂μ := by
    rw [← integral_sub (hφ_int θ hθ) (hφ_int θ' hθ')]
    calc
      |∫ ω', (φ θ (Y 0 ω') - φ θ' (Y 0 ω')) ∂μ|
        ≤ ∫ ω', |φ θ (Y 0 ω') - φ θ' (Y 0 ω')| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω' ↦ φ θ (Y 0 ω') - φ θ' (Y 0 ω'))
      _ ≤ ∫ ω', η * Λ (Y 0 ω') ∂μ :=
          integral_mono ((hφ_int θ hθ).sub (hφ_int θ' hθ')).abs (hΛ_int.const_mul _) fun ω' ↦
            (hlip θ hθ θ' hθ' _).trans (mul_le_mul_of_nonneg_right hdist (hΛ_nonneg _))
      _ = η * ∫ ω', Λ (Y 0 ω') ∂μ := integral_const_mul _ _
  rw [centeredBlockMean_apply, centeredBlockMean_apply]
  calc
    |(((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ (Y (l * B + j) ω)) - ∫ ω', φ θ (Y 0 ω') ∂μ) -
      (((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ' (Y (l * B + j) ω)) - ∫ ω', φ θ' (Y 0 ω') ∂μ)|
      = |(((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ (Y (l * B + j) ω)) -
          ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ' (Y (l * B + j) ω))) -
          (∫ ω', φ θ (Y 0 ω') ∂μ - ∫ ω', φ θ' (Y 0 ω') ∂μ)| := by ring_nf
    _ ≤ |((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ (Y (l * B + j) ω)) -
          ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, φ θ' (Y (l * B + j) ω))| +
          |∫ ω', φ θ (Y 0 ω') ∂μ - ∫ ω', φ θ' (Y 0 ω') ∂μ| := abs_sub _ _
    _ ≤ η * ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω)) +
          η * ∫ ω', Λ (Y 0 ω') ∂μ := add_le_add hsum_bd hint_bd
    _ = η * ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω) + ∫ ω', Λ (Y 0 ω') ∂μ) := by
          ring

private lemma exists_finset_isCover_eq_coveringNumber {Θ : Type*} [PseudoMetricSpace Θ]
    {s : Set Θ} (hs : TotallyBounded s) {η : ℝ} (hη : 0 < η) :
    ∃ J : Finset Θ, (J : Set Θ) ⊆ s ∧ Metric.IsCover η.toNNReal s (J : Set Θ) ∧
      (J.card : ℝ) = ((Metric.coveringNumber η.toNNReal s).toNat : ℝ) := by
  obtain ⟨N₀, hN₀_sub, hN₀_fin, hN₀_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (ne_of_gt (Real.toNNReal_pos.mpr hη)) hs
  have hcov_ne_top : Metric.coveringNumber η.toNNReal s ≠ ⊤ :=
    ne_top_of_le_ne_top hN₀_fin.encard_lt_top.ne (hN₀_cov.coveringNumber_le_encard hN₀_sub)
  obtain ⟨N, hNs, hN_fin, hN_cov, hN_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  refine ⟨hN_fin.toFinset, by simpa using hNs, by simpa using hN_cov, ?_⟩
  have h1 : (hN_fin.toFinset.card : ℕ∞) = Metric.coveringNumber η.toNNReal s := by
    simpa [hN_fin.encard_eq_coe_toFinset_card] using hN_card
  exact_mod_cast (congrArg ENat.toNat h1)

private lemma measureReal_blockSupDiscrepancy_ge_le_coveringNumber_core
    {Ω α Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    {s : Set Θ} (hs : TotallyBounded s)
    {B : ℕ} {Y : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Θ → α → ℝ} (l : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (E_W : Set Ω)
    (h_rad : ∀ ω ∉ E_W, ∃ r < δ, ∀ θ ∈ s, ∀ θ' ∈ s, dist θ θ' ≤ η →
      |centeredBlockMean B Y μ (φ θ') l ω| < δ / 2 →
      |centeredBlockMean B Y μ (φ θ) l ω| ≤ r) :
    μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (φ '' s) l ω} ≤
      ((Metric.coveringNumber η.toNNReal s).toNat : ℝ) *
          sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) '' s) +
        μ.real E_W := by
  rcases s.eq_empty_or_nonempty with rfl | _
  · simp only [Set.image_empty, blockSupDiscrepancy_apply,
      Metric.coveringNumber_empty, ENat.toNat_zero, Nat.cast_zero, Real.sSup_empty, mul_zero,
      zero_add]
    have hemp : {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ (∅ : Set (α → ℝ)),
        ENNReal.ofReal |centeredBlockMean B Y μ f l ω|} = ∅ := by
      ext ω; simp [(ENNReal.ofReal_pos.mpr hδ).not_ge]
    rw [hemp, measureReal_empty]
    exact measureReal_nonneg
  · obtain ⟨J, hJs, hJ_cov, hJ_card⟩ := exists_finset_isCover_eq_coveringNumber hs hη
    let E_J : Set Ω := ⋃ θ ∈ J, {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}
    have hincl : {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (φ '' s) l ω} ⊆ E_J ∪ E_W := by
      intro ω hω; by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hJ_lt : ∀ θ ∈ J, |centeredBlockMean B Y μ (φ θ) l ω| < δ / 2 := fun θ hθJ ↦
        not_le.mp fun hge ↦ hnot.1 (Set.mem_biUnion hθJ hge)
      obtain ⟨r, hr_lt, hr_bd⟩ := h_rad ω hnot.2
      have hsup_lt : blockSupDiscrepancy B Y μ (φ '' s) l ω < ENNReal.ofReal δ := by
        rw [blockSupDiscrepancy_apply]
        refine (iSup₂_le ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hr_lt)
        rintro _ ⟨θ, hθs, rfl⟩
        have hmem_ball := hJ_cov.subset_iUnion_closedBall hθs
        simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall] at hmem_ball
        obtain ⟨θ', hθ'J, hdist⟩ := hmem_ball
        exact ENNReal.ofReal_le_ofReal <| hr_bd θ hθs θ' (hJs hθ'J)
          (by simpa [Real.coe_toNNReal η hη.le] using hdist) (hJ_lt θ' hθ'J)
      exact hsup_lt.not_ge hω
    have hbdd : BddAbove
        ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) '' s) :=
      ⟨1, by
        rintro _ ⟨_, _, rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩
    have hEJ_le : μ.real E_J ≤ (J.card : ℝ) *
        sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) '' s) :=
      (measureReal_biUnion_finset_le _ _).trans <|
        (Finset.sum_le_sum fun θ hθJ ↦ le_csSup hbdd ⟨θ, hJs hθJ, rfl⟩).trans_eq (by simp)
    exact (measureReal_mono hincl (measure_ne_top μ _)).trans <|
      (measureReal_union_le _ _).trans <| by rw [← hJ_card]; exact add_le_add_left hEJ_le _

/-- Covering-number single-block uniform deviation bound for Lipschitz-parametrized function
classes `φ '' s` over a totally bounded subset `s` of a pseudometric space:
`μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (φ '' s) l ω} ≤`
`(coveringNumber η.toNNReal s).toNat * sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |μ_l(φ θ)|}) '' s) +`
`4 * η * (∫ ω, Λ (Y 0 ω) ∂μ) / δ`. -/
theorem measureReal_blockSupDiscrepancy_ge_le_coveringNumber
    {Ω α Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [PseudoMetricSpace Θ]
    {s : Set Θ} (hs : TotallyBounded s)
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ n, Measurable (Y n)) (hY_id : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    {φ : Θ → α → ℝ} (hφ_int : ∀ θ ∈ s, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {Λ : α → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_int : Integrable (fun ω ↦ Λ (Y 0 ω)) μ)
    (hlip : ∀ θ ∈ s, ∀ θ' ∈ s, ∀ y, |φ θ y - φ θ' y| ≤ dist θ θ' * Λ y)
    (l : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (φ '' s) l ω} ≤
      ((Metric.coveringNumber η.toNNReal s).toNat : ℝ) *
          sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) '' s) +
        4 * η * (∫ ω, Λ (Y 0 ω) ∂μ) / δ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let W (ω : Ω) : ℝ :=
    η * ((B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω) + ∫ ω', Λ (Y 0 ω') ∂μ)
  let E_W : Set Ω := {ω | δ / 2 ≤ W ω}
  have hW_meas : Measurable W := measurable_const.mul
    ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hΛ_meas.comp (hY_meas _))).add
      measurable_const)
  have hΛ_id_int : ∀ n, Integrable (fun ω ↦ Λ (Y n ω)) μ := fun n ↦
    ((hY_id n).comp hΛ_meas).integrable_iff.mpr hΛ_int
  have hW_int : Integrable W μ :=
    ((integrable_finsetSum _ fun j _ ↦ hΛ_id_int (l * B + j)).const_mul _ |>.add
      (integrable_const _)).const_mul _
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω ↦ mul_nonneg hη.le
    (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hΛ_nonneg _))
      (integral_nonneg fun ω' ↦ hΛ_nonneg _))
  have hW_mean : ∫ ω, W ω ∂μ = 2 * η * ∫ ω, Λ (Y 0 ω) ∂μ := by
    have hsum_int : ∫ ω, (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, Λ (Y (l * B + j) ω) ∂μ =
        ∫ ω, Λ (Y 0 ω) ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hΛ_id_int (l * B + j)]
      have hterm : ∀ j ∈ Finset.Icc 1 B, ∫ ω, Λ (Y (l * B + j) ω) ∂μ = ∫ ω, Λ (Y 0 ω) ∂μ :=
        fun j _ ↦ ((hY_id (l * B + j)).comp hΛ_meas).integral_eq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show B + 1 - 1 = B by omega]
      field_simp [hB_pos.ne']
    dsimp only [W]
    rw [integral_const_mul, integral_add
      ((integrable_finsetSum _ fun j _ ↦ hΛ_id_int (l * B + j)).const_mul _)
      (integrable_const _), hsum_int, integral_const, probReal_univ, one_smul]
    ring
  have hcore := measureReal_blockSupDiscrepancy_ge_le_coveringNumber_core hs (μ := μ)
    (φ := φ) l hδ hη E_W fun ω hω ↦ by
    have hω_lt : W ω < δ / 2 := not_le.mp (show ¬ (δ / 2 ≤ W ω) from hω)
    refine ⟨δ / 2 + W ω, ?_, fun θ hθ θ' hθ' hdist hlt ↦ ?_⟩
    · calc
        δ / 2 + W ω < δ / 2 + δ / 2 := add_lt_add_right hω_lt (δ / 2)
        _ = δ := add_halves δ
    · have h1 := abs_centeredBlockMean_sub_le_of_lipschitz B hφ_int hΛ_nonneg hΛ_int hlip
        hθ hθ' hdist l ω
      have htri : |centeredBlockMean B Y μ (φ θ) l ω| - |centeredBlockMean B Y μ (φ θ') l ω| ≤
          |centeredBlockMean B Y μ (φ θ) l ω - centeredBlockMean B Y μ (φ θ') l ω| :=
        abs_sub_abs_le_abs_sub _ _
      have h1' : |centeredBlockMean B Y μ (φ θ) l ω - centeredBlockMean B Y μ (φ θ') l ω| ≤
          W ω := h1
      calc
        |centeredBlockMean B Y μ (φ θ) l ω|
          = (|centeredBlockMean B Y μ (φ θ) l ω| - |centeredBlockMean B Y μ (φ θ') l ω|) +
              |centeredBlockMean B Y μ (φ θ') l ω| := by ring
        _ ≤ W ω + δ / 2 := add_le_add (htri.trans h1') hlt.le
        _ = δ / 2 + W ω := add_comm _ _
  have hEW_le : μ.real E_W ≤ 4 * η * (∫ ω, Λ (Y 0 ω) ∂μ) / δ := by
    have hEW_meas : MeasurableSet E_W := measurableSet_le measurable_const hW_meas
    have hmarkov : (δ / 2) * μ.real E_W ≤ ∫ ω, W ω ∂μ := by
      calc
        (δ / 2) * μ.real E_W = ∫ ω, E_W.indicator (fun _ ↦ δ / 2) ω ∂μ := by
          rw [integral_indicator hEW_meas, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, W ω ∂μ := integral_mono ((integrable_const _).indicator hEW_meas) hW_int
            fun ω ↦ by
              by_cases hω : ω ∈ E_W
              · rw [Set.indicator_of_mem hω]; exact hω
              · rw [Set.indicator_of_notMem hω]; exact hW_nonneg ω
    rw [hW_mean] at hmarkov; rw [le_div_iff₀ hδ]
    linarith [hmarkov]
  exact hcore.trans (add_le_add_right hEW_le _)

/-- Full-space (`s = Set.univ`) specialization of
`measureReal_blockSupDiscrepancy_ge_le_coveringNumber`. -/
theorem measureReal_blockSupDiscrepancy_ge_le_coveringNumber_univ
    {Ω α Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [PseudoMetricSpace Θ]
    (hΘ : TotallyBounded (Set.univ : Set Θ))
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY_meas : ∀ n, Measurable (Y n)) (hY_id : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    {φ : Θ → α → ℝ} (hφ_int : ∀ θ, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {Λ : α → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_int : Integrable (fun ω ↦ Λ (Y 0 ω)) μ)
    (hlip : ∀ θ θ' y, |φ θ y - φ θ' y| ≤ dist θ θ' * Λ y)
    (l : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (Set.range φ) l ω} ≤
      ((Metric.coveringNumber η.toNNReal (Set.univ : Set Θ)).toNat : ℝ) *
          sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) ''
            Set.univ) +
        4 * η * (∫ ω, Λ (Y 0 ω) ∂μ) / δ := by
  simpa using measureReal_blockSupDiscrepancy_ge_le_coveringNumber hΘ hB hY_meas hY_id
    (fun θ _ ↦ hφ_int θ) hΛ_meas hΛ_nonneg hΛ_int
    (fun θ _ θ' _ y ↦ hlip θ θ' y) l hδ hη

/-- Constant-Lipschitz covering-number single-block uniform deviation bound: when `Λ ≡ L` is
constant (`0 ≤ L`) and `4 * L * η < δ`, the remainder term vanishes. -/
theorem measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const
    {Ω α Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    {s : Set Θ} (hs : TotallyBounded s)
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Θ → α → ℝ} (hφ_int : ∀ θ ∈ s, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ θ ∈ s, ∀ θ' ∈ s, ∀ y, |φ θ y - φ θ' y| ≤ dist θ θ' * L)
    (l : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hrem : 4 * L * η < δ) :
    μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (φ '' s) l ω} ≤
      ((Metric.coveringNumber η.toNNReal s).toNat : ℝ) *
        sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) '' s) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hcore := measureReal_blockSupDiscrepancy_ge_le_coveringNumber_core hs (μ := μ)
    (φ := φ) l hδ hη ∅ fun ω _ ↦ by
    refine ⟨δ / 2 + 2 * L * η, ?_, fun θ hθ θ' hθ' hdist hlt ↦ ?_⟩
    · calc
        δ / 2 + 2 * L * η < δ / 2 + δ / 2 := by
          refine add_lt_add_right ?_ (δ / 2); linarith [hrem]
        _ = δ := add_halves δ
    · have h1 := abs_centeredBlockMean_sub_le_of_lipschitz B hφ_int (fun _ ↦ hL)
        (integrable_const L) hlip hθ hθ' hdist l ω
      have h1' : |centeredBlockMean B Y μ (φ θ) l ω - centeredBlockMean B Y μ (φ θ') l ω| ≤
          2 * L * η := by
        refine h1.trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show B + 1 - 1 = B by omega,
          integral_const, probReal_univ, one_smul]
        field_simp [hB_pos.ne']; ring
      have htri : |centeredBlockMean B Y μ (φ θ) l ω| - |centeredBlockMean B Y μ (φ θ') l ω| ≤
          |centeredBlockMean B Y μ (φ θ) l ω - centeredBlockMean B Y μ (φ θ') l ω| :=
        abs_sub_abs_le_abs_sub _ _
      calc
        |centeredBlockMean B Y μ (φ θ) l ω|
          = (|centeredBlockMean B Y μ (φ θ) l ω| - |centeredBlockMean B Y μ (φ θ') l ω|) +
              |centeredBlockMean B Y μ (φ θ') l ω| := by ring
        _ ≤ 2 * L * η + δ / 2 := add_le_add (htri.trans h1') hlt.le
        _ = δ / 2 + 2 * L * η := add_comm _ _
  simpa only [measureReal_empty, add_zero] using hcore

/-- Full-space (`s = Set.univ`) constant-Lipschitz specialization of
`measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const`. -/
theorem measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const_univ
    {Ω α Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (hΘ : TotallyBounded (Set.univ : Set Θ))
    {B : ℕ} (hB : 1 ≤ B) {Y : ℕ → Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : Θ → α → ℝ} (hφ_int : ∀ θ, Integrable (fun ω ↦ φ θ (Y 0 ω)) μ)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ θ θ' y, |φ θ y - φ θ' y| ≤ dist θ θ' * L)
    (l : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hrem : 4 * L * η < δ) :
    μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B Y μ (Set.range φ) l ω} ≤
      ((Metric.coveringNumber η.toNNReal (Set.univ : Set Θ)).toNat : ℝ) *
        sSup ((fun θ ↦ μ.real {ω | δ / 2 ≤ |centeredBlockMean B Y μ (φ θ) l ω|}) ''
          Set.univ) := by
  simpa using measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const hΘ hB
    (fun θ _ ↦ hφ_int θ) hL (fun θ _ θ' _ y ↦ hlip θ θ' y) l hδ hη hrem

/-- Covering number bound for the $\ell^\infty$ cube `[-R, R]^d ⊆ (Fin d → ℝ)`:
`Metric.coveringNumber η.toNNReal {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R} ≤`
`(Nat.ceil (R / η) : ℕ∞) ^ d` for `0 < R` and `0 < η`. -/
theorem coveringNumber_pi_Icc_le (d : ℕ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    Metric.coveringNumber η.toNNReal {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R} ≤
      (Nat.ceil (R / η) : ℕ∞) ^ d := by
  let cube : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Icc (-R) R}
  let m : ℕ := Nat.ceil (R / η)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hR hη)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hRm : R / (m : ℝ) ≤ η := by
    rw [div_le_iff₀ hm_real]
    have h1 := (div_le_iff₀ hη).mp (Nat.le_ceil (R / η))
    linarith
  let c : Fin m → ℝ := fun k ↦ -R + (2 * (k.1 : ℝ) + 1) * R / (m : ℝ)
  have hc_mem : ∀ k : Fin m, c k ∈ Set.Icc (-R) R := fun k ↦ by
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk_lt : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.2
    have h1 : 0 ≤ (2 * (k.1 : ℝ) + 1) * R / (m : ℝ) := by positivity
    have h2 : (2 * (k.1 : ℝ) + 1) * R / (m : ℝ) ≤ 2 * R := by
      rw [div_le_iff₀ hm_real]; nlinarith
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have h1d : ∀ t ∈ Set.Icc (-R) R, ∃ k : Fin m, |t - c k| ≤ R / (m : ℝ) := by
    intro t ⟨htL, htR⟩
    let k : Fin m := ⟨min (m - 1) ⌊(t + R) * (m : ℝ) / (2 * R)⌋₊, by omega⟩
    refine ⟨k, ?_⟩
    have hpos_val : 0 ≤ (t + R) * (m : ℝ) / (2 * R) := by
      have : 0 ≤ t + R := by linarith
      positivity
    rcases le_or_gt ((m : ℝ) - 1) ((t + R) * (m : ℝ) / (2 * R)) with htop | hmid
    · have hk_val : (k.1 : ℝ) = (m : ℝ) - 1 := by
        have hfl : m - 1 ≤ ⌊(t + R) * (m : ℝ) / (2 * R)⌋₊ :=
          Nat.le_floor (by rw [Nat.cast_sub hm_pos]; simpa using htop)
        rw [show k.1 = m - 1 from min_eq_left hfl, Nat.cast_sub hm_pos, Nat.cast_one]
      have hck : c k = R - R / (m : ℝ) := by
        dsimp [c]; rw [hk_val]; field_simp [hm_real.ne']; ring
      have ht_lo : R - 2 * R / (m : ℝ) ≤ t := by
        have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp htop
        have hdiv : (((m : ℝ) - 1) * (2 * R)) / (m : ℝ) ≤ t + R :=
          (div_le_iff₀ hm_real).mpr (by linarith)
        have hring : (((m : ℝ) - 1) * (2 * R)) / (m : ℝ) = 2 * R - 2 * R / (m : ℝ) := by
          field_simp [hm_real.ne']
        linarith
      rw [hck, abs_le]
      exact ⟨by linarith only [ht_lo, show 2 * R / (m : ℝ) = R / (m : ℝ) + R / (m : ℝ) by ring],
        by linarith⟩
    · have hfl_lt : ⌊(t + R) * (m : ℝ) / (2 * R)⌋₊ < m := by
        by_contra hge
        have hm_le : (m : ℝ) ≤ ⌊(t + R) * (m : ℝ) / (2 * R)⌋₊ := by exact_mod_cast not_lt.mp hge
        linarith [hm_le.trans (Nat.floor_le hpos_val)]
      have hk_eq : k.1 = ⌊(t + R) * (m : ℝ) / (2 * R)⌋₊ := min_eq_right (Nat.le_pred_of_lt hfl_lt)
      have hfl_le : (k.1 : ℝ) ≤ (t + R) * (m : ℝ) / (2 * R) := by
        rw [hk_eq]; exact Nat.floor_le hpos_val
      have hfl_lt1 : (t + R) * (m : ℝ) / (2 * R) < (k.1 : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.lt_floor_add_one _
      have ht_lo : -R + (2 * (k.1 : ℝ)) * R / (m : ℝ) ≤ t := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hfl_le
        have h2 : ((2 * (k.1 : ℝ)) * R) / (m : ℝ) ≤ t + R := by
          rw [div_le_iff₀ hm_real]; linarith
        linarith
      have ht_hi : t < -R + (2 * ((k.1 : ℝ) + 1)) * R / (m : ℝ) := by
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hfl_lt1
        have h2 : t + R < (2 * ((k.1 : ℝ) + 1) * R) / (m : ℝ) := by
          rw [lt_div_iff₀ hm_real]; linarith
        linarith
      have hc_lo : c k - R / (m : ℝ) = -R + 2 * (k.1 : ℝ) * R / (m : ℝ) := by
        dsimp [c]; field_simp [hm_real.ne']; ring
      have hc_hi : c k + R / (m : ℝ) = -R + 2 * ((k.1 : ℝ) + 1) * R / (m : ℝ) := by
        dsimp [c]; field_simp [hm_real.ne']; ring
      rw [abs_le]; constructor <;> linarith
  let N_fin : Finset (Fin d → ℝ) := (Finset.univ : Finset (Fin d → Fin m)).image (fun f i ↦ c (f i))
  have hN_sub : (N_fin : Set (Fin d → ℝ)) ⊆ cube := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨f, _, rfl⟩
    exact fun i ↦ hc_mem (f i)
  have hN_cov : Metric.IsCover η.toNNReal cube (N_fin : Set (Fin d → ℝ)) := by
    intro x hx
    choose f hf using fun i : Fin d ↦ h1d (x i) (hx i)
    refine ⟨fun i ↦ c (f i), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f)), ?_⟩
    change edist x (fun i ↦ c (f i)) ≤ (η.toNNReal : ℝ≥0∞)
    rw [edist_pi_le_iff]
    intro i
    rw [edist_dist]
    have hle_nn : dist (x i) (c (f i)) ≤ (η.toNNReal : ℝ) := by
      simpa [Real.coe_toNNReal η hη.le, Real.dist_eq] using (hf i).trans hRm
    exact (ENNReal.ofReal_le_ofReal hle_nn).trans_eq (ENNReal.ofReal_coe_nnreal)
  calc
    Metric.coveringNumber η.toNNReal cube ≤ (N_fin : Set (Fin d → ℝ)).encard :=
      hN_cov.coveringNumber_le_encard hN_sub
    _ = (N_fin.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard N_fin
    _ ≤ ((Finset.univ : Finset (Fin d → Fin m)).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (m : ℕ∞) ^ d := by simp [Fintype.card_pi, Fintype.card_fin]

/-- `Nat` specialization of `coveringNumber_pi_Icc_le`. -/
theorem coveringNumber_pi_Icc_toNat_le (d : ℕ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    (Metric.coveringNumber η.toNNReal {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R}).toNat ≤
      Nat.ceil (R / η) ^ d := by
  have h : Metric.coveringNumber η.toNNReal {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R} ≤
      ((Nat.ceil (R / η) ^ d : ℕ) : ℕ∞) := by
    simpa [Nat.cast_pow] using coveringNumber_pi_Icc_le d hR hη
  exact ENat.toNat_le_of_le_natCast h

end LipschitzCovering

end Papers.arxiv_2610_15974
