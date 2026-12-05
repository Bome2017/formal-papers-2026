module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Validation Metrics for Multimodal Traffic Flow

This module formalizes the GEH traffic-volume statistic and normalized $L^2$ cumulative flow
deviation from Section 4 of Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang, *Link-Based
Multimodal Traffic Dynamics Model in Continuous-Time Framework* (`arXiv:2607.07152v1`), under
standard Lean axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `gehStatistic`, `gehStatistic_symm`, `gehStatistic_self`, `gehStatistic_nonneg`,
  `gehStatistic_eq_zero_iff`, `gehStatistic_smul`, `gehStatistic_lt_iff_sq`,
  `gehStatistic_lt_four_iff`, `gehStatistic_lt_five_iff`.
* `normalizedDeviation`, `normalizedDeviation_symm`, `normalizedDeviation_self`,
  `normalizedDeviation_nonneg`, `normalizedDeviation_smul_count`,
  `normalizedDeviation_le_of_abs_sub_le`, `normalizedDeviation_le_of_abs_sub_le_of_continuousOn`,
  `normalizedDeviation_eq_zero_iff_ae`, `normalizedDeviation_eq_zero_iff_of_continuousOn`.

## Source correspondence

* Section 4:
  - Eq. (25): `gehStatistic` and associated theorems.
  - Eq. (26): `normalizedDeviation` and associated theorems.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2607_07152

/-! ### Eq. (25): GEH statistic -/

/-- GEH traffic-volume validation statistic comparing model average flow rate `qModel` against
baseline average flow rate `qBase`, guarded to `0` when `qModel + qBase ≤ 0`. -/
noncomputable def gehStatistic (qModel qBase : ℝ) : ℝ :=
  if qModel + qBase ≤ 0 then 0
  else Real.sqrt (2 * (qModel - qBase) ^ 2 / (qModel + qBase))

/-- Unfolding equation for `gehStatistic`. -/
theorem gehStatistic_def (qModel qBase : ℝ) :
    gehStatistic qModel qBase =
      if qModel + qBase ≤ 0 then 0
      else Real.sqrt (2 * (qModel - qBase) ^ 2 / (qModel + qBase)) := rfl

/-- When `qModel + qBase ≤ 0`, the guarded GEH statistic evaluates to `0`. -/
@[simp, grind =]
theorem gehStatistic_of_add_nonpos {qModel qBase : ℝ} (h : qModel + qBase ≤ 0) :
    gehStatistic qModel qBase = 0 := ite_eq_left h

/-- When `0 < qModel + qBase`, the GEH statistic equals
`Real.sqrt (2 * (qModel - qBase) ^ 2 / (qModel + qBase))`. -/
@[simp, grind =]
theorem gehStatistic_of_add_pos {qModel qBase : ℝ} (h : 0 < qModel + qBase) :
    gehStatistic qModel qBase = Real.sqrt (2 * (qModel - qBase) ^ 2 / (qModel + qBase)) :=
  ite_eq_right (not_le_of_gt h)

/-- Symmetry of the GEH statistic in its two flow-rate arguments. -/
theorem gehStatistic_symm (qModel qBase : ℝ) :
    gehStatistic qModel qBase = gehStatistic qBase qModel := by
  rw [gehStatistic_def, gehStatistic_def, add_comm qModel qBase]
  split_ifs
  · rfl
  · congr 2; ring

/-- The GEH statistic vanishes when model and baseline flow rates agree. -/
@[simp, grind =]
theorem gehStatistic_self (q : ℝ) : gehStatistic q q = 0 := by
  rw [gehStatistic_def]; split_ifs <;> simp

/-- The GEH statistic is nonnegative for all real inputs. -/
theorem gehStatistic_nonneg (qModel qBase : ℝ) : 0 ≤ gehStatistic qModel qBase := by
  rw [gehStatistic_def]; split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- Whenever `0 < qModel + qBase`, `gehStatistic qModel qBase = 0` iff `qModel = qBase`. -/
theorem gehStatistic_eq_zero_iff {qModel qBase : ℝ} (hpos : 0 < qModel + qBase) :
    gehStatistic qModel qBase = 0 ↔ qModel = qBase := by
  rw [gehStatistic_of_add_pos hpos, Real.sqrt_eq_zero (by positivity), div_eq_zero_iff]
  simp [hpos.ne', sub_eq_zero]

/-- Positive-homogeneity scaling law: scaling flow rates by `c ≥ 0` scales GEH by `√c`. -/
theorem gehStatistic_smul {c : ℝ} (hc : 0 ≤ c) (q₁ q₂ : ℝ) :
    gehStatistic (c * q₁) (c * q₂) = Real.sqrt c * gehStatistic q₁ q₂ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · by_cases hsum : q₁ + q₂ ≤ 0
    · have hscaled : c * q₁ + c * q₂ ≤ 0 := by nlinarith
      rw [gehStatistic_of_add_nonpos hscaled, gehStatistic_of_add_nonpos hsum, mul_zero]
    · have hsum_pos : 0 < q₁ + q₂ := lt_of_not_ge hsum
      have hscaled_pos : 0 < c * q₁ + c * q₂ := by nlinarith
      rw [gehStatistic_of_add_pos hscaled_pos, gehStatistic_of_add_pos hsum_pos]
      have harg : 2 * (c * q₁ - c * q₂) ^ 2 / (c * q₁ + c * q₂) =
          c * (2 * (q₁ - q₂) ^ 2 / (q₁ + q₂)) := by
        have hne1 : q₁ + q₂ ≠ 0 := hsum_pos.ne'
        have hne2 : c ≠ 0 := hpos.ne'
        field_simp [hne1, hne2]
      rw [harg, Real.sqrt_mul hc]

/-- Equivalence between `gehStatistic q₁ q₂ < M` and `2 * (q₁ - q₂) ^ 2 < M ^ 2 * (q₁ + q₂)`. -/
theorem gehStatistic_lt_iff_sq {q₁ q₂ M : ℝ} (hpos : 0 < q₁ + q₂) (hM : 0 < M) :
    gehStatistic q₁ q₂ < M ↔ 2 * (q₁ - q₂) ^ 2 < M ^ 2 * (q₁ + q₂) := by
  rw [gehStatistic_of_add_pos hpos, Real.sqrt_lt' hM, div_lt_iff₀ hpos]

/-- Equivalence between `gehStatistic q₁ q₂ ≤ M` and `2 * (q₁ - q₂) ^ 2 ≤ M ^ 2 * (q₁ + q₂)`. -/
theorem gehStatistic_le_iff_sq {q₁ q₂ M : ℝ} (hpos : 0 < q₁ + q₂) (hM : 0 ≤ M) :
    gehStatistic q₁ q₂ ≤ M ↔ 2 * (q₁ - q₂) ^ 2 ≤ M ^ 2 * (q₁ + q₂) := by
  rw [gehStatistic_of_add_pos hpos, Real.sqrt_le_left hM, div_le_iff₀ hpos]

/-- Exact characterization of `GEH < 4` for `0 < q₁ + q₂`. -/
theorem gehStatistic_lt_four_iff {q₁ q₂ : ℝ} (hpos : 0 < q₁ + q₂) :
    gehStatistic q₁ q₂ < 4 ↔ (q₁ - q₂) ^ 2 < 8 * (q₁ + q₂) := by
  rw [gehStatistic_lt_iff_sq hpos (by norm_num)]; constructor <;> intro h <;> linarith

/-- Exact characterization of `GEH < 5` for `0 < q₁ + q₂`. -/
theorem gehStatistic_lt_five_iff {q₁ q₂ : ℝ} (hpos : 0 < q₁ + q₂) :
    gehStatistic q₁ q₂ < 5 ↔ 2 * (q₁ - q₂) ^ 2 < 25 * (q₁ + q₂) := by
  rw [gehStatistic_lt_iff_sq hpos (by norm_num)]; norm_num

/-! ### Eq. (26): Normalized L² cumulative flow deviation -/

/-- Normalized $L^2$ deviation between cumulative traffic flow curves `NModel` and `NBase` over
horizon `[0, T]` relative to total cumulative flow `Q`, guarded to `0` when `T ≤ 0 ∨ Q ≤ 0`. -/
noncomputable def normalizedDeviation (NModel NBase : ℝ → ℝ) (T Q : ℝ) : ℝ :=
  if T ≤ 0 ∨ Q ≤ 0 then 0
  else Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2) / Q

/-- Unfolding equation for `normalizedDeviation`. -/
theorem normalizedDeviation_def (NModel NBase : ℝ → ℝ) (T Q : ℝ) :
    normalizedDeviation NModel NBase T Q =
      if T ≤ 0 ∨ Q ≤ 0 then 0
      else Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2) / Q := rfl

/-- When the horizon `T ≤ 0`, `normalizedDeviation` evaluates to `0`. -/
@[simp, grind =]
theorem normalizedDeviation_of_nonpos_time (NModel NBase : ℝ → ℝ) {T Q : ℝ} (hT : T ≤ 0) :
    normalizedDeviation NModel NBase T Q = 0 := ite_eq_left (Or.inl hT)

/-- When the total cumulative flow `Q ≤ 0`, `normalizedDeviation` evaluates to `0`. -/
@[simp, grind =]
theorem normalizedDeviation_of_nonpos_total (NModel NBase : ℝ → ℝ) {T Q : ℝ} (hQ : Q ≤ 0) :
    normalizedDeviation NModel NBase T Q = 0 := ite_eq_left (Or.inr hQ)

/-- When `0 < T` and `0 < Q`, `normalizedDeviation` equals the normalized $L^2$ quotient. -/
theorem normalizedDeviation_of_pos (NModel NBase : ℝ → ℝ) {T Q : ℝ} (hT : 0 < T) (hQ : 0 < Q) :
    normalizedDeviation NModel NBase T Q =
      Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2) / Q :=
  ite_eq_right (not_or.mpr ⟨not_le_of_gt hT, not_le_of_gt hQ⟩)

/-- Symmetry of `normalizedDeviation` in `NModel` and `NBase`. -/
theorem normalizedDeviation_symm (NModel NBase : ℝ → ℝ) (T Q : ℝ) :
    normalizedDeviation NModel NBase T Q = normalizedDeviation NBase NModel T Q := by
  rw [normalizedDeviation_def, normalizedDeviation_def]; split_ifs
  · rfl
  · congr 3; exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- The normalized deviation between a cumulative flow curve and itself vanishes. -/
@[simp, grind =]
theorem normalizedDeviation_self (N : ℝ → ℝ) (T Q : ℝ) : normalizedDeviation N N T Q = 0 := by
  rw [normalizedDeviation_def]; split_ifs <;> simp

/-- The normalized deviation is nonnegative for all inputs. -/
theorem normalizedDeviation_nonneg (NModel NBase : ℝ → ℝ) (T Q : ℝ) :
    0 ≤ normalizedDeviation NModel NBase T Q := by
  rw [normalizedDeviation_def]; split_ifs with h
  · exact le_rfl
  · exact div_nonneg (Real.sqrt_nonneg _) (lt_of_not_ge (not_or.mp h).2).le

/-- Scale invariance under positive simultaneous rescaling `(c * NModel, c * NBase, c * Q)`. -/
theorem normalizedDeviation_smul_count (NModel NBase : ℝ → ℝ) (T Q : ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedDeviation (fun t ↦ c * NModel t) (fun t ↦ c * NBase t) T (c * Q) =
      normalizedDeviation NModel NBase T Q := by
  by_cases hguard : T ≤ 0 ∨ Q ≤ 0
  · rcases hguard with hT | hQ
    · rw [normalizedDeviation_of_nonpos_time _ _ hT, normalizedDeviation_of_nonpos_time _ _ hT]
    · rw [normalizedDeviation_of_nonpos_total _ _ (mul_nonpos_of_nonneg_of_nonpos hc.le hQ),
        normalizedDeviation_of_nonpos_total _ _ hQ]
  · obtain ⟨hT, hQ⟩ := not_or.mp hguard
    have hTpos : 0 < T := lt_of_not_ge hT
    have hQpos : 0 < Q := lt_of_not_ge hQ
    rw [normalizedDeviation_of_pos _ _ hTpos (mul_pos hc hQpos),
      normalizedDeviation_of_pos _ _ hTpos hQpos]
    have hcongr :
        (∫ t in (0 : ℝ)..T, (c * NModel t - c * NBase t) ^ 2) =
          c ^ 2 * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, show (1 / T) * (c ^ 2 * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2) =
        c ^ 2 * ((1 / T) * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    exact mul_div_mul_left _ _ hc.ne'

/-- Uniform deviation bound: if `0 < T`, `0 < Q`, `(NModel - NBase) ^ 2` is interval-integrable on
`[0, T]`, and `|NModel t - NBase t| ≤ ε` on `[0, T]`, then `normalizedDeviation ≤ ε / Q`. -/
theorem normalizedDeviation_le_of_abs_sub_le {NModel NBase : ℝ → ℝ} {T Q ε : ℝ}
    (hT : 0 < T) (hQ : 0 < Q)
    (hint : IntervalIntegrable (fun t ↦ (NModel t - NBase t) ^ 2) volume 0 T)
    (hbound : ∀ t ∈ Set.Icc 0 T, |NModel t - NBase t| ≤ ε) :
    normalizedDeviation NModel NBase T Q ≤ ε / Q := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hbound 0 ⟨le_rfl, hT.le⟩)
  rw [normalizedDeviation_of_pos _ _ hT hQ]
  refine div_le_div_of_nonneg_right ?_ hQ.le
  rw [Real.sqrt_le_left hε]
  have hmono :
      (∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2) ≤ ∫ _ in (0 : ℝ)..T, ε ^ 2 := by
    refine intervalIntegral.integral_mono_on hT.le hint intervalIntegrable_const fun t ht ↦ ?_
    calc (NModel t - NBase t) ^ 2 = |NModel t - NBase t| ^ 2 := (sq_abs _).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbound t ht) 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc (1 / T) * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2 ≤ (1 / T) * (T * ε ^ 2) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ε ^ 2 := by field_simp [hT.ne']

/-- Uniform deviation bound specialized to pairs of functions continuous on `[0, T]`. -/
theorem normalizedDeviation_le_of_abs_sub_le_of_continuousOn {NModel NBase : ℝ → ℝ} {T Q ε : ℝ}
    (hT : 0 < T) (hQ : 0 < Q)
    (hcontM : ContinuousOn NModel (Set.Icc 0 T)) (hcontB : ContinuousOn NBase (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc 0 T, |NModel t - NBase t| ≤ ε) :
    normalizedDeviation NModel NBase T Q ≤ ε / Q :=
  normalizedDeviation_le_of_abs_sub_le hT hQ
    (((hcontM.sub hcontB).pow 2).intervalIntegrable_of_Icc hT.le) hbound

/-- Almost-everywhere zero characterization of `normalizedDeviation` on `Set.Ioc 0 T`. -/
theorem normalizedDeviation_eq_zero_iff_ae {NModel NBase : ℝ → ℝ} {T Q : ℝ}
    (hT : 0 < T) (hQ : 0 < Q)
    (hint : IntervalIntegrable (fun t ↦ (NModel t - NBase t) ^ 2) volume 0 T) :
    normalizedDeviation NModel NBase T Q = 0 ↔
      ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), NModel t = NBase t := by
  rw [normalizedDeviation_of_pos _ _ hT hQ, div_eq_zero_iff]
  simp only [hQ.ne', or_false]
  have hnn : 0 ≤ (1 / T) * ∫ t in (0 : ℝ)..T, (NModel t - NBase t) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _)
  rw [Real.sqrt_eq_zero hnn, mul_eq_zero, one_div, inv_eq_zero]
  simp only [hT.ne', false_or]
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T ∪ Set.Ioc T 0)]
      (fun t ↦ (NModel t - NBase t) ^ 2) := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nn hint,
    Set.Ioc_eq_empty (not_lt_of_gt hT), Set.union_empty]
  exact ⟨fun hae ↦ hae.mono fun t ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ht),
    fun hae ↦ hae.mono fun t ht ↦ by simp [ht]⟩

/-- Pointwise zero characterization of `normalizedDeviation` for continuous curves on `[0, T]`. -/
theorem normalizedDeviation_eq_zero_iff_of_continuousOn {NModel NBase : ℝ → ℝ} {T Q : ℝ}
    (hT : 0 < T) (hQ : 0 < Q)
    (hcontM : ContinuousOn NModel (Set.Icc 0 T)) (hcontB : ContinuousOn NBase (Set.Icc 0 T)) :
    normalizedDeviation NModel NBase T Q = 0 ↔ ∀ t ∈ Set.Icc 0 T, NModel t = NBase t := by
  have hint : IntervalIntegrable (fun t ↦ (NModel t - NBase t) ^ 2) volume 0 T :=
    ((hcontM.sub hcontB).pow 2).intervalIntegrable_of_Icc hT.le
  rw [normalizedDeviation_eq_zero_iff_ae hT hQ hint]
  constructor
  · intro hae
    have hIoo : ∀ t ∈ Set.Ioo 0 T, NModel t = NBase t := by
      intro t₀ ht₀; by_contra hne
      have hdiff_ne : NModel t₀ - NBase t₀ ≠ 0 := sub_ne_zero.mpr hne
      have hca : ContinuousAt (fun t ↦ NModel t - NBase t) t₀ :=
        (hcontM.sub hcontB).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hca (|NModel t₀ - NBase t₀| / 2)
        (half_pos (abs_pos.mpr hdiff_ne))
      let U : Set ℝ := Set.Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ))
      have hU_sub : U ⊆ Set.Ioc 0 T := fun t ht ↦
        ⟨(le_max_left 0 (t₀ - δ)).trans_lt ht.1, ht.2.le.trans (min_le_left T (t₀ + δ))⟩
      have hU_ne : ∀ t ∈ U, NModel t ≠ NBase t := fun t ht heq ↦ by
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht.1, le_max_right 0 (t₀ - δ)],
            by linarith [ht.2, min_le_right T (t₀ + δ)]⟩
        have hval := hδ hdist
        rw [Real.dist_eq, heq, sub_self, zero_sub, abs_neg] at hval
        linarith [abs_pos.mpr hdiff_ne]
      have hpos_meas : 0 < volume.restrict (Set.Ioc 0 T) U := by
        rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_left.mpr hU_sub]
        exact isOpen_Ioo.measure_pos volume ⟨t₀,
          ⟨max_lt ht₀.1 (sub_lt_self t₀ hδpos), lt_min ht₀.2 (lt_add_of_pos_right t₀ hδpos)⟩⟩
      exact hpos_meas.ne' (measure_mono_null (fun t ht ↦ hU_ne t ht) (ae_iff.mp hae))
    let Z : Set ℝ := Set.Icc 0 T ∩ (fun t ↦ NModel t - NBase t) ⁻¹' {0}
    have hZ_closed : IsClosed Z :=
      (hcontM.sub hcontB).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hIcc_sub : Set.Icc 0 T ⊆ Z := by
      rw [← closure_Ioo hT.ne]
      exact hZ_closed.closure_subset_iff.mpr fun t ht ↦
        ⟨Set.Ioo_subset_Icc_self ht, sub_eq_zero.mpr (hIoo t ht)⟩
    intro t ht; exact sub_eq_zero.mp (Set.mem_preimage.mp (hIcc_sub ht).2)
  · intro hforall
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      hforall t (Set.Ioc_subset_Icc_self ht)


end Papers.arxiv_2607_07152
