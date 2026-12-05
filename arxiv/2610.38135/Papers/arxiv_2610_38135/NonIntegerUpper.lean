module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38135.Defs

/-!
# Seed Isolating Triple and the Non-Integer Reciprocal Upper Bound

This module formalizes the seed `α`-isolating frequency set `B_0 = {1, 2, 3}` and the non-integer
reciprocal upper bound from Section 4 of Christina Giannitsi and José Madrid,
*"Exponential decay of threshold correlations for symmetric periodic functions"*
(`arXiv:2610.38135v1`):

1. **Seed isolating triple `{1, 2, 3}`**: for every antipodal wave `f ∈ 𝒲` and threshold
   `0 ≤ α < 1`, the frequency triple `{1, 2, 3}` has empty simultaneous negative-threshold set
   (`Papers.arxiv_2610_38135.negThresholdSet_one_two_three_eq_empty`, propagated to supersets by
   `Papers.arxiv_2610_38135.negThresholdSet_eq_empty_of_one_two_three_subset`), positive-threshold
   arc `{t ∈ 𝕋 | ‖t‖ < ρ_α / 3}` (`Papers.arxiv_2610_38135.posThresholdSet_one_two_three_eq`), and
   is `α`-isolating (`isIsolating_one_two_three`) with normalized correlation
   `P_α({1, 2, 3}) = 2 ρ_α / 3` and scaled seed identity
   `ρ_α⁻³ P_α({1, 2, 3}) = 2 ρ_α⁻² / 3`
   (`Papers.arxiv_2610_38135.thresholdRadius_inv_pow_three_mul_thresholdProb_one_two_three`).
2. **Contiguous seed blocks and non-integer reciprocal dilation**: every contiguous block
   `{1, ..., N}` with `3 ≤ N` is `α`-isolating (`Papers.arxiv_2610_38135.isIsolating_Icc`). When
   `ρ_α⁻¹ ∉ ℕ`, setting `ℓ = ⌊ρ_α⁻¹⌋₊` gives `4 ≤ ℓ`, `ρ_α < 1 / ℓ`, and `0 < 1 - ℓ ρ_α`; starting
   from `Papers.arxiv_2610_38135.nonIntSeedSet` (`{1, ..., N}` with
   `N = Papers.arxiv_2610_38135.nonIntSeedMax f α`), each dilation step `B ↦ {1} ∪ ℓ B` preserves
   the `α`-isolating property while incrementing cardinality by `1` and multiplying the maximum
   frequency by `ℓ` (`Papers.arxiv_2610_38135.isIsolating_insert_one_image_mul`).
3. **Exponential upper bound for non-integer reciprocal thresholds**: iterating the dilation step
   via `Papers.arxiv_2610_38135.nonIntIsolatingSeq` yields `F_α(n) ≤ C ⌊ρ_α⁻¹⌋⁻ⁿ` for all `n ≥ 1`
   (`Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_not_natCast` and its `Int.floor` /
   `zpow` and unqualified `ℕ` variants), together with a concrete specialization on the triangle
   wave (`Papers.arxiv_2610_38135.exists_minThresholdProb_triangleWaveReal_two_fifths_le`).

## Main declarations

* `Papers.arxiv_2610_38135.negThresholdSet_one_two_three_eq_empty`,
  `Papers.arxiv_2610_38135.negThresholdSet_eq_empty_of_one_two_three_subset`
* `Papers.arxiv_2610_38135.posThresholdSet_one_two_three_eq`,
  `Papers.arxiv_2610_38135.isIsolating_one_two_three`,
  `Papers.arxiv_2610_38135.thresholdProb_one_two_three`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_three_mul_thresholdProb_one_two_three`
* `Papers.arxiv_2610_38135.isIsolating_Icc`
* `Papers.arxiv_2610_38135.nonIntSeedMax`, `Papers.arxiv_2610_38135.nonIntSeedSet`,
  `Papers.arxiv_2610_38135.isIsolating_nonIntSeedSet`
* `Papers.arxiv_2610_38135.isIsolating_insert_one_image_mul`,
  `Papers.arxiv_2610_38135.nonIntIsolatingSeq`,
  `Papers.arxiv_2610_38135.isIsolating_nonIntIsolatingSeq`
* `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_not_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_not_natCast'`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_zpow_of_inv_not_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_zpow_of_inv_not_natCast'`

## Source correspondence

* Section 4, seed `α`-isolating set `B_0 = {1, 2, 3}` and initial scaled correlation
  `ρ_α⁻³ P_α(B_0) = 2 ℓ² / 3` (opening of the proof of `\label{prop:upper-integer}`):
  `Papers.arxiv_2610_38135.posThresholdSet_one_two_three_eq`,
  `Papers.arxiv_2610_38135.negThresholdSet_one_two_three_eq_empty`,
  `Papers.arxiv_2610_38135.negThresholdSet_eq_empty_of_one_two_three_subset`,
  `Papers.arxiv_2610_38135.isIsolating_one_two_three`,
  `Papers.arxiv_2610_38135.thresholdProb_one_two_three`,
  `Papers.arxiv_2610_38135.thresholdRadius_inv_pow_three_mul_thresholdProb_one_two_three`.
* Section 4, `\label{prop:upper-noninteger}` (and the upper bound in `\label{thm:main}`, part
  `\label{pt:main-noninteger}`):
  `Papers.arxiv_2610_38135.nonIntSeedMax`, `Papers.arxiv_2610_38135.nonIntSeedSet`,
  `Papers.arxiv_2610_38135.isIsolating_nonIntSeedSet`,
  `Papers.arxiv_2610_38135.isIsolating_insert_one_image_mul`,
  `Papers.arxiv_2610_38135.nonIntIsolatingSeq`,
  `Papers.arxiv_2610_38135.isIsolating_nonIntIsolatingSeq`,
  `Papers.arxiv_2610_38135.thresholdProb_nonIntIsolatingSeq`,
  `Papers.arxiv_2610_38135.minThresholdProb_le_of_nonIntSeedMax_le`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_of_inv_not_natCast`,
  `Papers.arxiv_2610_38135.exists_minThresholdProb_le_zpow_of_inv_not_natCast`.
-/

public noncomputable section

open Set

namespace Papers.arxiv_2610_38135

/-! ### Private torus norm and arithmetic helpers -/

private lemma norm_coe_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : UnitAddCircle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using ht)

private lemma exists_coe_eq_and_abs_eq_norm (x : UnitAddCircle) :
    ∃ s : ℝ, (s : UnitAddCircle) = x ∧ |s| = ‖x‖ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨u - round u, by simp, UnitAddCircle.norm_eq.symm⟩

private lemma two_nsmul_half_unitAddCircle :
    2 • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  norm_num [AddCircle.coe_period]

private lemma three_nsmul_half_unitAddCircle :
    3 • ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have h3 : (3 : ℕ) = 2 + 1 := rfl
  rw [h3, add_nsmul, two_nsmul_half_unitAddCircle, zero_add, one_nsmul]

private lemma coe_add_intCast_unitAddCircle (y : ℝ) (q : ℤ) :
    ((y + (q : ℝ) : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
  have hq : (((q : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨q, by simp⟩
  rw [AddCircle.coe_add, hq, add_zero]

private lemma norm_lt_div_three_of_norm_lt_of_norm_three_nsmul_lt {x : UnitAddCircle} {ρ : ℝ}
    (hρ : ρ ≤ 1 / 4) (hx1 : ‖x‖ < ρ) (hx3 : ‖3 • x‖ < ρ) :
    ‖x‖ < ρ / 3 := by
  obtain ⟨s, rfl, hs⟩ := exists_coe_eq_and_abs_eq_norm x
  set u : ℝ := |s|
  have hu0 : 0 ≤ u := abs_nonneg s
  have hu_lt : u < ρ := hs.trans_lt hx1
  have h3s : 3 • (s : UnitAddCircle) = ((3 * s : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    norm_num
  have h3u_norm : ‖((3 * u : ℝ) : UnitAddCircle)‖ < ρ := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have hu_eq : u = s := abs_of_nonneg hs0
      rwa [hu_eq, ← h3s]
    · have hu_eq : 3 * u = -(3 * s) := by
        dsimp only [u]
        rw [abs_of_neg hs0]
        ring
      rwa [hu_eq, AddCircle.coe_neg, norm_neg, ← h3s]
  rcases le_or_gt (3 * u) (1 / 2) with hle | hgt
  · have habs : |3 * u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hle⟩
    rw [norm_coe_eq_abs_of_abs_le_half habs, abs_of_nonneg (by positivity)] at h3u_norm
    rw [← hs]
    linarith
  · have hshift : ((3 * u - 1 : ℝ) : UnitAddCircle) = ((3 * u : ℝ) : UnitAddCircle) := by
      simp [AddCircle.coe_period]
    have habs : |3 * u - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← hshift, norm_coe_eq_abs_of_abs_le_half habs, abs_of_neg (by linarith)] at h3u_norm
    linarith

private lemma sup_id_Icc {N : ℕ} (hN : 1 ≤ N) : (Finset.Icc 1 N).sup id = N := by
  refine le_antisymm (Finset.sup_le fun b hb ↦ (Finset.mem_Icc.mp hb).2) ?_
  exact Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)

/-! ### Section 4: The seed `α`-isolating set `{1, 2, 3}` -/

private lemma sup_id_one_two_three : ({1, 2, 3} : Finset ℕ).sup id = 3 := by
  decide

/-- For any antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α < 1`, the simultaneous positive-threshold
set of `{1, 2, 3}` is the open central norm arc `{t ∈ 𝕋 | ‖t‖ < ρ_α / 3}`. -/
theorem posThresholdSet_one_two_three_eq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    posThresholdSet f α ({1, 2, 3} : Finset ℕ) =
      {t : UnitAddCircle | ‖t‖ < thresholdRadius f α / 3} := by
  rw [posThresholdSet_eq_norm_lt hf hα₀ hα₁]
  ext t
  simp only [mem_ofPred_eq]
  constructor
  · intro ht
    have ht1 : ‖t‖ < thresholdRadius f α := by simpa using ht 1 (by simp)
    have ht3 : ‖3 • t‖ < thresholdRadius f α := ht 3 (by simp)
    exact norm_lt_div_three_of_norm_lt_of_norm_three_nsmul_lt
      (thresholdRadius_le_quarter hf hα₀ hα₁) ht1 ht3
  · intro ht a ha
    have ha_le : (a : ℝ) ≤ 3 := by
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · norm_num
      · rcases Finset.mem_insert.mp ha2 with rfl | ha3
        · norm_num
        · rw [Finset.mem_singleton.mp ha3]
          norm_num
    have hnorm : ‖a • t‖ ≤ (a : ℝ) * ‖t‖ := norm_nsmul_le
    have hnonneg : 0 ≤ ‖t‖ := norm_nonneg t
    linarith [mul_le_mul_of_nonneg_right ha_le hnonneg]

/-- For any antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α < 1`, the frequencies `{1, 2, 3}` have no
common negative-threshold point: `S_α^-({1, 2, 3}) = ∅`. -/
theorem negThresholdSet_one_two_three_eq_empty {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    negThresholdSet f α ({1, 2, 3} : Finset ℕ) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  set x : UnitAddCircle := t - ((1 / 2 : ℝ) : UnitAddCircle)
  have hx1 : ‖x‖ < thresholdRadius f α := by
    have h1 := (torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁ (1 • t)).mp
      ((mem_negThresholdSet_iff.mp ht) 1 (by simp))
    simpa [x] using h1
  have hx3 : ‖3 • x‖ < thresholdRadius f α := by
    have h3 := (torusEval_lt_neg_iff_norm_sub_half_lt hf hα₀ hα₁ (3 • t)).mp
      ((mem_negThresholdSet_iff.mp ht) 3 (by simp))
    have h3x : 3 • x = 3 • t - ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [smul_sub, three_nsmul_half_unitAddCircle]
    rwa [h3x]
  have hx_third : ‖x‖ < thresholdRadius f α / 3 :=
    norm_lt_div_three_of_norm_lt_of_norm_three_nsmul_lt
      (thresholdRadius_le_quarter hf hα₀ hα₁) hx1 hx3
  have h2t_eq : 2 • t = 2 • x := by
    have ht_eq : t = x + ((1 / 2 : ℝ) : UnitAddCircle) := (sub_add_cancel t _).symm
    rw [ht_eq, smul_add, two_nsmul_half_unitAddCircle, add_zero]
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have h2t_norm : ‖2 • t‖ < thresholdRadius f α := by
    rw [h2t_eq]
    have hle : ‖2 • x‖ ≤ 2 * ‖x‖ := norm_nsmul_le
    linarith
  have hpos2 : α < torusEval f (2 • t) :=
    (lt_torusEval_iff_norm_lt hf hα₀ hα₁ (2 • t)).mpr h2t_norm
  have hneg2 : torusEval f (2 • t) < -α :=
    (mem_negThresholdSet_iff.mp ht) 2 (by simp)
  linarith

/-- Any finite frequency set `B` containing `{1, 2, 3}` has empty simultaneous negative-threshold
set `S_α^-(B) = ∅`. -/
theorem negThresholdSet_eq_empty_of_one_two_three_subset {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {B : Finset ℕ}
    (hB : ({1, 2, 3} : Finset ℕ) ⊆ B) :
    negThresholdSet f α B = ∅ :=
  eq_empty_of_subset (negThresholdSet_subset_of_subset hB)
    (negThresholdSet_one_two_three_eq_empty hf hα₀ hα₁)

/-- For any antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α < 1`, the seed frequency triple
`{1, 2, 3}` is `α`-isolating. -/
theorem isIsolating_one_two_three {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    IsIsolating f α ({1, 2, 3} : Finset ℕ) := by
  rw [isIsolating_iff]
  refine ⟨?_, by simp, ?_, negThresholdSet_one_two_three_eq_empty hf hα₀ hα₁⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb2
    · omega
    · rcases Finset.mem_insert.mp hb2 with rfl | hb3
      · omega
      · rw [Finset.mem_singleton.mp hb3]
        omega
  · rw [posThresholdSet_one_two_three_eq hf hα₀ hα₁, sup_id_one_two_three]
    norm_num

/-- Normalized common-threshold probability `P_α({1, 2, 3}) = 2 ρ_α / 3` of the seed triple. -/
theorem thresholdProb_one_two_three {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    thresholdProb f α ({1, 2, 3} : Finset ℕ) = 2 * thresholdRadius f α / 3 := by
  rw [thresholdProb_of_isIsolating hf hα₀ hα₁ (isIsolating_one_two_three hf hα₀ hα₁),
    sup_id_one_two_three]
  norm_num

/-- Scaled seed probability identity `ρ_α⁻³ P_α({1, 2, 3}) = 2 ρ_α⁻² / 3` for `f ∈ 𝒲` and
`0 ≤ α < 1`. -/
theorem thresholdRadius_inv_pow_three_mul_thresholdProb_one_two_three {f : ℝ → ℝ}
    (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (thresholdRadius f α)⁻¹ ^ 3 * thresholdProb f α ({1, 2, 3} : Finset ℕ) =
      2 * (thresholdRadius f α)⁻¹ ^ 2 / 3 := by
  have hρ : thresholdRadius f α ≠ 0 := (thresholdRadius_pos hf hα₀ hα₁).ne'
  rw [thresholdProb_one_two_three hf hα₀ hα₁]
  field_simp [hρ]

/-! ### Section 4: Contiguous integer blocks `{1, ..., N}` (`3 ≤ N`) -/

/-- For every integer `N ≥ 3`, `f ∈ 𝒲`, and `0 ≤ α < 1`, the contiguous frequency block
`Finset.Icc 1 N` is `α`-isolating. -/
theorem isIsolating_Icc {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {N : ℕ} (hN : 3 ≤ N) :
    IsIsolating f α (Finset.Icc 1 N) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro b hb
    rw [Finset.mem_Icc]
    rcases Finset.mem_insert.mp hb with rfl | hb2
    · omega
    · rcases Finset.mem_insert.mp hb2 with rfl | hb3
      · omega
      · rw [Finset.mem_singleton.mp hb3]
        omega
  rw [isIsolating_iff]
  refine ⟨fun _ hb ↦ (Finset.mem_Icc.mp hb).1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, ?_,
    negThresholdSet_eq_empty_of_one_two_three_subset hf hα₀ hα₁ hsub⟩
  rw [sup_id_Icc hN1, posThresholdSet_eq_norm_lt hf hα₀ hα₁]
  ext t
  simp only [mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · intro ht
    have ht1 : ‖t‖ < thresholdRadius f α := by simpa using ht 1 ⟨le_rfl, hN1⟩
    obtain ⟨u, rfl, hu_eq⟩ := exists_coe_eq_and_abs_eq_norm t
    rw [← hu_eq]
    by_contra! hge
    have hu_pos : 0 < |u| := lt_of_lt_of_le (div_pos hρ_pos hN_pos) hge
    set j : ℕ := ⌈thresholdRadius f α / |u|⌉₊
    have hdiv_gt_one : 1 < thresholdRadius f α / |u| :=
      (one_lt_div hu_pos).mpr (hu_eq.trans_lt ht1)
    have hj_gt_one : (1 : ℝ) < (j : ℝ) := hdiv_gt_one.trans_le (Nat.le_ceil _)
    have hj_ge_one : 1 ≤ j := by
      have : 1 < j := by exact_mod_cast hj_gt_one
      omega
    have hj_le_N : j ≤ N := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ hu_pos]
      have := (div_le_iff₀ hN_pos).mp hge
      linarith
    have hρ_le_ju : thresholdRadius f α ≤ (j : ℝ) * |u| :=
      (div_le_iff₀ hu_pos).mp (Nat.le_ceil _)
    have hju_lt : (j : ℝ) * |u| < 2 * thresholdRadius f α := by
      have hj_lt : (j : ℝ) < thresholdRadius f α / |u| + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hρ_pos.le hu_pos.le)
      have hmul := mul_lt_mul_of_pos_right hj_lt hu_pos
      rw [add_mul, div_mul_cancel₀ _ hu_pos.ne', one_mul] at hmul
      linarith [hu_eq.trans_lt ht1]
    have hju_abs : |(j : ℝ) * u| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      linarith
    have hjt_coe : j • (u : UnitAddCircle) = (((j : ℝ) * u : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have hjt_norm : thresholdRadius f α ≤ ‖j • (u : UnitAddCircle)‖ := by
      rw [hjt_coe, norm_coe_eq_abs_of_abs_le_half hju_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg j)]
      exact hρ_le_ju
    linarith [ht j ⟨hj_ge_one, hj_le_N⟩]
  · intro ht j ⟨_, hjN⟩
    have hj_real : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    have hle1 : ‖j • t‖ ≤ (j : ℝ) * ‖t‖ := norm_nsmul_le
    have hle2 : (j : ℝ) * ‖t‖ ≤ (N : ℝ) * ‖t‖ :=
      mul_le_mul_of_nonneg_right hj_real (norm_nonneg t)
    have hlt3 : (N : ℝ) * ‖t‖ < thresholdRadius f α := by
      have := mul_lt_mul_of_pos_left ht hN_pos
      rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
    linarith

/-! ### Section 4, Proposition 4.4: Non-integer reciprocal isolating construction -/

/-- For any antipodal wave `f ∈ 𝒲` and `0 ≤ α < 1`, the integer part `⌊ρ_α⁻¹⌋₊` is at least `4`. -/
theorem four_le_floor_thresholdRadius_inv {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    4 ≤ ⌊(thresholdRadius f α)⁻¹⌋₊ := by
  refine Nat.le_floor ?_
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  rw [Nat.cast_ofNat, le_inv_comm₀ (by norm_num) hρ_pos]
  linarith

/-- Since `ρ_α > 0`, `Int.floor (ρ_α⁻¹)` coincides with `(Nat.floor (ρ_α⁻¹) : ℤ)`. -/
theorem int_floor_thresholdRadius_inv_eq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ⌊(thresholdRadius f α)⁻¹⌋ = (⌊(thresholdRadius f α)⁻¹⌋₊ : ℤ) := by
  have h0 : 0 ≤ (thresholdRadius f α)⁻¹ := inv_nonneg.mpr (thresholdRadius_pos hf hα₀ hα₁).le
  exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le h0,
    by exact_mod_cast Nat.lt_floor_add_one _⟩

/-- Real-cast agreement `(⌊ρ_α⁻¹⌋ : ℝ) = (⌊ρ_α⁻¹⌋₊ : ℝ)` for `f ∈ 𝒲` and `0 ≤ α < 1`. -/
theorem cast_int_floor_thresholdRadius_inv_eq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (⌊(thresholdRadius f α)⁻¹⌋ : ℝ) = (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) := by
  exact_mod_cast int_floor_thresholdRadius_inv_eq hf hα₀ hα₁

/-- Equivalence between the positive-integer and natural-number formulations of `ρ_α⁻¹ ∉ ℕ`. -/
theorem not_exists_one_le_thresholdRadius_inv_eq_natCast_iff {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) ↔
      ¬ ∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ) :=
  not_congr ((exists_one_le_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).trans
    (exists_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).symm)

/-- When `ρ_α⁻¹ ∉ ℕ`, the floor `ℓ = ⌊ρ_α⁻¹⌋₊` is strictly smaller than `ρ_α⁻¹`. -/
theorem floor_lt_thresholdRadius_inv {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) < (thresholdRadius f α)⁻¹ := by
  have hle : (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) ≤ (thresholdRadius f α)⁻¹ :=
    Nat.floor_le (inv_nonneg.mpr (thresholdRadius_pos hf hα₀ hα₁).le)
  refine lt_of_le_of_ne hle fun heq ↦ hρ ⟨⌊(thresholdRadius f α)⁻¹⌋₊, ?_, heq.symm⟩
  have h4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  omega

/-- When `ρ_α⁻¹ ∉ ℕ`, `ρ_α < 1 / ⌊ρ_α⁻¹⌋₊`. -/
theorem thresholdRadius_lt_one_div_floor {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    thresholdRadius f α < 1 / (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hℓ4 : 4 ≤ ⌊(thresholdRadius f α)⁻¹⌋₊ := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  have hℓ_pos : (0 : ℝ) < (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) := by
    exact_mod_cast (by omega : 0 < ⌊(thresholdRadius f α)⁻¹⌋₊)
  rw [one_div, lt_inv_comm₀ hρ_pos hℓ_pos]
  exact floor_lt_thresholdRadius_inv hf hα₀ hα₁ hρ

/-- When `ρ_α⁻¹ ∉ ℕ`, `0 < 1 - ⌊ρ_α⁻¹⌋₊ * ρ_α`. -/
theorem sub_floor_mul_thresholdRadius_pos {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    0 < 1 - (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) * thresholdRadius f α := by
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hlt := floor_lt_thresholdRadius_inv hf hα₀ hα₁ hρ
  have hmul : (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) * thresholdRadius f α < 1 := by
    have := mul_lt_mul_of_pos_right hlt hρ_pos
    rwa [inv_mul_cancel₀ hρ_pos.ne'] at this
  linarith

/-- Cutoff `N = max 3 ⌈ρ_α / (1 - ⌊ρ_α⁻¹⌋₊ ρ_α)⌉₊` for the seed isolating block in the
non-integer reciprocal regime. -/
def nonIntSeedMax (f : ℝ → ℝ) (α : ℝ) : ℕ :=
  max 3 ⌈thresholdRadius f α /
    (1 - (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) * thresholdRadius f α)⌉₊

/-- Definitional unfolding of `nonIntSeedMax`. -/
theorem nonIntSeedMax_def (f : ℝ → ℝ) (α : ℝ) :
    nonIntSeedMax f α =
      max 3 ⌈thresholdRadius f α /
        (1 - (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) * thresholdRadius f α)⌉₊ := by rfl

/-- The seed cutoff `nonIntSeedMax f α` is always at least `3`. -/
theorem three_le_nonIntSeedMax (f : ℝ → ℝ) (α : ℝ) : 3 ≤ nonIntSeedMax f α :=
  le_max_left _ _

theorem one_le_nonIntSeedMax (f : ℝ → ℝ) (α : ℝ) : 1 ≤ nonIntSeedMax f α := by
  have := three_le_nonIntSeedMax f α
  omega

/-- Seed frequency block `B_0 = {1, ..., N}` (`Finset.Icc 1 (nonIntSeedMax f α)`) for the
non-integer reciprocal isolating construction. -/
def nonIntSeedSet (f : ℝ → ℝ) (α : ℝ) : Finset ℕ :=
  Finset.Icc 1 (nonIntSeedMax f α)

/-- Definitional unfolding of `nonIntSeedSet`. -/
theorem nonIntSeedSet_def (f : ℝ → ℝ) (α : ℝ) :
    nonIntSeedSet f α = Finset.Icc 1 (nonIntSeedMax f α) := by rfl

@[simp, grind =]
theorem mem_nonIntSeedSet_iff {f : ℝ → ℝ} {α : ℝ} {b : ℕ} :
    b ∈ nonIntSeedSet f α ↔ 1 ≤ b ∧ b ≤ nonIntSeedMax f α :=
  Finset.mem_Icc

@[simp, grind =]
theorem card_nonIntSeedSet (f : ℝ → ℝ) (α : ℝ) :
    (nonIntSeedSet f α).card = nonIntSeedMax f α := by
  rw [nonIntSeedSet_def, Nat.card_Icc]
  have := one_le_nonIntSeedMax f α
  omega

@[simp, grind =]
theorem sup_nonIntSeedSet (f : ℝ → ℝ) (α : ℝ) :
    (nonIntSeedSet f α).sup id = nonIntSeedMax f α :=
  sup_id_Icc (one_le_nonIntSeedMax f α)

/-- The seed block `nonIntSeedSet f α = {1, ..., N}` is `α`-isolating for every `f ∈ 𝒲` and
`0 ≤ α < 1`. -/
theorem isIsolating_nonIntSeedSet {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    IsIsolating f α (nonIntSeedSet f α) :=
  isIsolating_Icc hf hα₀ hα₁ (three_le_nonIntSeedMax f α)

/-- For every multiplier `ℓ ≥ 2` and finite set `B` of positive integers, `{1} ∪ ℓ B` has
cardinality `|B| + 1`. -/
theorem card_insert_one_image_mul {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {B : Finset ℕ} (hB : ∀ b ∈ B, 1 ≤ b) :
    (insert 1 (B.image (ℓ * ·))).card = B.card + 1 := by
  have hnotMem : 1 ∉ B.image (ℓ * ·) := by
    rw [Finset.mem_image]
    rintro ⟨b, hb, hmul⟩
    have hb1 := hB b hb
    have hge : 2 ≤ ℓ * b := by nlinarith
    omega
  rw [Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective B (mul_right_injective₀ (by omega))]

/-- For every multiplier `ℓ ≥ 1` and finite set `B` containing `1`, the maximum of `{1} ∪ ℓ B` is
`ℓ * max B`. -/
theorem sup_insert_one_image_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B : Finset ℕ} (h1 : 1 ∈ B) :
    (insert 1 (B.image (ℓ * ·))).sup id = ℓ * B.sup id := by
  rw [Finset.sup_insert, Finset.sup_image]
  have hne : B.Nonempty := ⟨1, h1⟩
  have hsup_mem : B.sup id ∈ B := by
    have heq : B.sup id = B.max' hne := by rw [Finset.max'_eq_sup', Finset.sup'_eq_sup]
    rw [heq]
    exact Finset.max'_mem B hne
  have himg : B.sup (id ∘ (ℓ * ·)) = ℓ * B.sup id := by
    refine le_antisymm (Finset.sup_le fun b hb ↦
      Nat.mul_le_mul_left ℓ (Finset.le_sup (f := id) hb)) ?_
    exact Finset.le_sup (f := id ∘ (ℓ * ·)) hsup_mem
  rw [himg]
  have hsup1 : 1 ≤ B.sup id := Finset.le_sup (f := id) h1
  dsimp only [id]
  exact max_eq_right (by nlinarith)

/-- Non-integer reciprocal dilation step: if `B` is `α`-isolating with `max B ≥ nonIntSeedMax f α`,
then `{1} ∪ ⌊ρ_α⁻¹⌋₊ B` (`insert 1 (B.image (⌊ρ_α⁻¹⌋₊ * ·))`) is again `α`-isolating. -/
theorem isIsolating_insert_one_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {B : Finset ℕ} (hB : IsIsolating f α B) (hmax : nonIntSeedMax f α ≤ B.sup id) :
    IsIsolating f α (insert 1 (B.image (⌊(thresholdRadius f α)⁻¹⌋₊ * ·))) := by
  set ρ : ℝ := thresholdRadius f α
  set ℓ : ℕ := ⌊ρ⁻¹⌋₊
  set M : ℕ := B.sup id
  have hρ_pos : 0 < ρ := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : ρ ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  have hℓ4 : 4 ≤ ℓ := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  have hM3 : 3 ≤ M := (three_le_nonIntSeedMax f α).trans hmax
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsub_pos : 0 < 1 - (ℓ : ℝ) * ρ := sub_floor_mul_thresholdRadius_pos hf hα₀ hα₁ hρ
  have hdiv_le_M : ρ / (1 - (ℓ : ℝ) * ρ) ≤ (M : ℝ) := by
    have hceil : ⌈ρ / (1 - (ℓ : ℝ) * ρ)⌉₊ ≤ M := (le_max_right 3 _).trans hmax
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hgap : ρ ≤ (1 - ρ / (M : ℝ)) / (ℓ : ℝ) := by
    have h1 : ρ ≤ (M : ℝ) * (1 - (ℓ : ℝ) * ρ) := (div_le_iff₀ hsub_pos).mp hdiv_le_M
    rw [le_div_iff₀ hℓ_pos, le_sub_iff_add_le]
    have h2 : (ρ * (ℓ : ℝ) + ρ / (M : ℝ)) * (M : ℝ) ≤ 1 * (M : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hM_pos.ne']
      linarith
    exact le_of_mul_le_mul_right h2 hM_pos
  rw [isIsolating_iff]
  refine ⟨?_, Finset.mem_insert_self 1 _, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · omega
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
      have hb1 := hB.one_le b hb
      nlinarith
  · rw [sup_insert_one_image_mul (by omega) hB.one_mem]
    ext t
    have hmem_iff : t ∈ posThresholdSet f α (insert 1 (B.image (ℓ * ·))) ↔
        ‖t‖ < ρ ∧ ‖ℓ • t‖ < ρ / (M : ℝ) := by
      have h1_iff : t ∈ posThresholdSet f α (insert 1 (B.image (ℓ * ·))) ↔
          α < torusEval f (1 • t) ∧ t ∈ posThresholdSet f α (B.image (ℓ * ·)) := by
        simp only [mem_posThresholdSet_iff, Finset.forall_mem_insert]
      rw [h1_iff, one_nsmul, lt_torusEval_iff_norm_lt hf hα₀ hα₁,
        posThresholdSet_image_mul, mem_ofPred_eq, hB.posThresholdSet_eq, mem_ofPred_eq]
    rw [hmem_iff, mem_ofPred_eq, Nat.cast_mul]
    constructor
    · rintro ⟨ht1, htℓ⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      obtain ⟨u, hu_coe, hu_abs⟩ := exists_coe_eq_and_abs_eq_norm (ℓ • (x : UnitAddCircle))
      have hu_lt : |u| < ρ / (M : ℝ) := hu_abs.trans_lt htℓ
      have hzero : (((ℓ : ℝ) * x - u : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hu_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
      rw [zsmul_one] at hk
      set q : ℤ := k / (ℓ : ℤ)
      set r : ℤ := k % (ℓ : ℤ)
      have hℓ_int_pos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ℓ)
      have hr0 : 0 ≤ r := Int.emod_nonneg k hℓ_int_pos.ne'
      have hr_lt : r < (ℓ : ℤ) := Int.emod_lt_of_pos k hℓ_int_pos
      have hk_decomp : (k : ℝ) = (ℓ : ℝ) * (q : ℝ) + (r : ℝ) := by
        have hk_int : k = (ℓ : ℤ) * q + r := (Int.mul_ediv_add_emod k (ℓ : ℤ)).symm
        exact_mod_cast hk_int
      set y : ℝ := ((r : ℝ) + u) / (ℓ : ℝ)
      have hx_eq : x = y + (q : ℝ) := by
        dsimp only [y]
        have hkx : (ℓ : ℝ) * x = (k : ℝ) + u := by linarith
        field_simp [hℓ_pos.ne']
        linarith
      have hy_coe : (y : UnitAddCircle) = (x : UnitAddCircle) := by
        rw [hx_eq, coe_add_intCast_unitAddCircle]
      rcases eq_or_ne r 0 with hr_eq | hr_ne
      · have hy_u : y = u / (ℓ : ℝ) := by simp [y, hr_eq]
        have hℓM_ge : (12 : ℝ) ≤ (ℓ : ℝ) * (M : ℝ) := by
          have hℓ_ge : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
          have hM_ge : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
          nlinarith
        have hy_abs_lt : |y| < ρ / ((ℓ : ℝ) * (M : ℝ)) := by
          rw [hy_u, abs_div, abs_of_pos hℓ_pos, mul_comm (ℓ : ℝ) (M : ℝ), ← div_div]
          exact div_lt_div_of_pos_right hu_lt hℓ_pos
        have hy_half : |y| ≤ 1 / 2 := by
          have h1 : ρ / ((ℓ : ℝ) * (M : ℝ)) ≤ ρ :=
            div_le_self hρ_pos.le (by linarith)
          linarith
        rw [← hy_coe, norm_coe_eq_abs_of_abs_le_half hy_half]
        exact hy_abs_lt
      · exfalso
        have hr1 : 1 ≤ r := by omega
        have hr_le : r ≤ (ℓ : ℤ) - 1 := by omega
        have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hr_le_real : (r : ℝ) ≤ (ℓ : ℝ) - 1 := by exact_mod_cast hr_le
        obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu_lt
        have hy_gt : (1 - ρ / (M : ℝ)) / (ℓ : ℝ) < y := by
          dsimp only [y]
          exact div_lt_div_of_pos_right (by linarith) hℓ_pos
        have hone_sub_gt : (1 - ρ / (M : ℝ)) / (ℓ : ℝ) < 1 - y := by
          have h1y : 1 - y = ((ℓ : ℝ) - (r : ℝ) - u) / (ℓ : ℝ) := by
            dsimp only [y]
            field_simp [hℓ_pos.ne']
            ring
          rw [h1y]
          exact div_lt_div_of_pos_right (by linarith) hℓ_pos
        set z : ℤ := round y
        have hnorm_y : ‖(y : UnitAddCircle)‖ = |y - (z : ℝ)| := UnitAddCircle.norm_eq
        have hge_ρ : ρ < ‖(y : UnitAddCircle)‖ := by
          rw [hnorm_y]
          rcases (by omega : z ≤ 0 ∨ 1 ≤ z) with hz0 | hz1
          · have hz_real : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
            have hpos : 0 < y - (z : ℝ) := by linarith
            rw [abs_of_pos hpos]
            linarith
          · have hz_real : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
            have hneg : y - (z : ℝ) < 0 := by linarith
            rw [abs_of_neg hneg]
            linarith
        rw [hy_coe] at hge_ρ
        linarith
    · intro ht
      have hℓM_ge : (1 : ℝ) ≤ (ℓ : ℝ) * (M : ℝ) := by
        have hℓ_ge : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
        have hM_ge : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
        nlinarith
      refine ⟨ht.trans_le (div_le_self hρ_pos.le hℓM_ge), ?_⟩
      have hle : ‖ℓ • t‖ ≤ (ℓ : ℝ) * ‖t‖ := norm_nsmul_le
      have hlt : (ℓ : ℝ) * ‖t‖ < ρ / (M : ℝ) := by
        have := mul_lt_mul_of_pos_left ht hℓ_pos
        rwa [← mul_div_assoc, mul_div_mul_left _ _ hℓ_pos.ne'] at this
      linarith
  · refine eq_empty_of_subset (negThresholdSet_subset_of_subset (Finset.subset_insert 1 _)) ?_
    rw [negThresholdSet_image_mul, hB.negThresholdSet_eq]
    ext
    simp

/-- Unqualified `ℕ` variant of `isIsolating_insert_one_image_mul`. -/
theorem isIsolating_insert_one_image_mul' {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ))
    {B : Finset ℕ} (hB : IsIsolating f α B) (hmax : nonIntSeedMax f α ≤ B.sup id) :
    IsIsolating f α (insert 1 (B.image (⌊(thresholdRadius f α)⁻¹⌋₊ * ·))) :=
  isIsolating_insert_one_image_mul hf hα₀ hα₁
    ((not_exists_one_le_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr hρ) hB hmax

/-- Recursive isolating sequence `B_0 = nonIntSeedSet f α`,
`B_{j + 1} = {1} ∪ ⌊ρ_α⁻¹⌋₊ · B_j` in the non-integer reciprocal regime. -/
def nonIntIsolatingSeq (f : ℝ → ℝ) (α : ℝ) : ℕ → Finset ℕ
  | 0 => nonIntSeedSet f α
  | j + 1 => insert 1 ((nonIntIsolatingSeq f α j).image (⌊(thresholdRadius f α)⁻¹⌋₊ * ·))

@[simp, grind =]
theorem nonIntIsolatingSeq_zero (f : ℝ → ℝ) (α : ℝ) :
    nonIntIsolatingSeq f α 0 = nonIntSeedSet f α := by rfl

@[simp, grind =]
theorem nonIntIsolatingSeq_succ (f : ℝ → ℝ) (α : ℝ) (j : ℕ) :
    nonIntIsolatingSeq f α (j + 1) =
      insert 1 ((nonIntIsolatingSeq f α j).image (⌊(thresholdRadius f α)⁻¹⌋₊ * ·)) := by rfl

theorem one_mem_nonIntIsolatingSeq (f : ℝ → ℝ) (α : ℝ) :
    ∀ j : ℕ, 1 ∈ nonIntIsolatingSeq f α j
  | 0 => mem_nonIntSeedSet_iff.mpr ⟨le_rfl, one_le_nonIntSeedMax f α⟩
  | _ + 1 => Finset.mem_insert_self 1 _

theorem one_le_of_mem_nonIntIsolatingSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∀ (j : ℕ), ∀ b ∈ nonIntIsolatingSeq f α j, 1 ≤ b
  | 0, _, hb => (mem_nonIntSeedSet_iff.mp hb).1
  | j + 1, _, hb => by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact le_rfl
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb'
        have hc1 := one_le_of_mem_nonIntIsolatingSeq hf hα₀ hα₁ j c hc
        have hℓ4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
        nlinarith

/-- Each set `B_j = nonIntIsolatingSeq f α j` has cardinality `nonIntSeedMax f α + j`. -/
theorem card_nonIntIsolatingSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (nonIntIsolatingSeq f α j).card = nonIntSeedMax f α + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hℓ4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
    rw [nonIntIsolatingSeq_succ,
      card_insert_one_image_mul (by omega) (one_le_of_mem_nonIntIsolatingSeq hf hα₀ hα₁ j),
      ih, Nat.add_assoc]

/-- Each set `B_j = nonIntIsolatingSeq f α j` has maximum element
`nonIntSeedMax f α * ⌊ρ_α⁻¹⌋₊ ^ j`. -/
theorem sup_nonIntIsolatingSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    (nonIntIsolatingSeq f α j).sup id =
      nonIntSeedMax f α * ⌊(thresholdRadius f α)⁻¹⌋₊ ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hℓ4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
    rw [nonIntIsolatingSeq_succ,
      sup_insert_one_image_mul (by omega) (one_mem_nonIntIsolatingSeq f α j), ih, pow_succ]
    ring

theorem nonIntSeedMax_le_sup_nonIntIsolatingSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : ℕ) :
    nonIntSeedMax f α ≤ (nonIntIsolatingSeq f α j).sup id := by
  rw [sup_nonIntIsolatingSeq hf hα₀ hα₁ j]
  have hℓ4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  have hpow : 1 ≤ ⌊(thresholdRadius f α)⁻¹⌋₊ ^ j := Nat.one_le_pow j _ (by omega)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- When `ρ_α⁻¹ ∉ ℕ`, every term `B_j = nonIntIsolatingSeq f α j` is `α`-isolating. -/
theorem isIsolating_nonIntIsolatingSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) (j : ℕ) :
    IsIsolating f α (nonIntIsolatingSeq f α j) := by
  induction j with
  | zero => exact isIsolating_nonIntSeedSet hf hα₀ hα₁
  | succ j ih =>
    exact isIsolating_insert_one_image_mul hf hα₀ hα₁ hρ ih
      (nonIntSeedMax_le_sup_nonIntIsolatingSeq hf hα₀ hα₁ j)

/-- Exact threshold correlation `P_α(B_j) = 2 ρ_α / (N ⌊ρ_α⁻¹⌋₊^j)` along `nonIntIsolatingSeq`. -/
theorem thresholdProb_nonIntIsolatingSeq {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) (j : ℕ) :
    thresholdProb f α (nonIntIsolatingSeq f α j) =
      2 * thresholdRadius f α /
        ((nonIntSeedMax f α : ℝ) * (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) ^ j) := by
  rw [thresholdProb_of_isIsolating hf hα₀ hα₁ (isIsolating_nonIntIsolatingSeq hf hα₀ hα₁ hρ j),
    sup_nonIntIsolatingSeq hf hα₀ hα₁ j]
  push_cast
  rfl

/-- Explicit pre-asymptotic upper bound `F_α(n) ≤ (2 ρ_α ℓ^N / N) ℓ⁻ⁿ` for all
`n ≥ nonIntSeedMax f α` when `ρ_α⁻¹ ∉ ℕ`. -/
theorem minThresholdProb_le_of_nonIntSeedMax_le {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ))
    {n : ℕ} (hn : nonIntSeedMax f α ≤ n) :
    minThresholdProb f α n ≤
      (2 * thresholdRadius f α * (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ) ^ nonIntSeedMax f α /
        (nonIntSeedMax f α : ℝ)) * ((⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ)⁻¹) ^ n := by
  set N : ℕ := nonIntSeedMax f α
  set j : ℕ := n - N
  have hB_iso := isIsolating_nonIntIsolatingSeq hf hα₀ hα₁ hρ j
  have hcard : (nonIntIsolatingSeq f α j).card = n := by
    rw [card_nonIntIsolatingSeq hf hα₀ hα₁ j]
    omega
  have hle := minThresholdProb_le_thresholdProb (f := f) (α := α) hB_iso.one_le hcard
  rw [thresholdProb_nonIntIsolatingSeq hf hα₀ hα₁ hρ j] at hle
  refine hle.trans_eq ?_
  set ℓ : ℝ := (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ)
  have hℓ4 := four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  have hℓ_ne : ℓ ≠ 0 := by
    have : (0 : ℝ) < ℓ := by
      dsimp only [ℓ]
      exact_mod_cast (by omega : 0 < ⌊(thresholdRadius f α)⁻¹⌋₊)
    exact this.ne'
  have hn_eq : n = N + j := by omega
  rw [hn_eq, pow_add, inv_pow, ← mul_assoc, div_mul_eq_mul_div,
    mul_assoc (2 * thresholdRadius f α), mul_inv_cancel₀ (pow_ne_zero N hℓ_ne), mul_one,
    ← div_div, div_eq_mul_inv, inv_pow]

/-- Non-integer reciprocal exponential upper bound: for any antipodal wave `f ∈ 𝒲` and threshold
`0 ≤ α < 1` with `ρ_α⁻¹ ∉ ℕ_{≥ 1}`, there exists `C > 0` such that
`F_α(n) ≤ C * (⌊ρ_α⁻¹⌋₊⁻¹)^n` for every integer `n ≥ 1`. -/
theorem exists_minThresholdProb_le_of_inv_not_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤ C * ((⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ)⁻¹) ^ n := by
  set N : ℕ := nonIntSeedMax f α
  set ℓ : ℝ := (⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ)
  have hℓ4 : (4 : ℝ) ≤ ℓ := by
    dsimp only [ℓ]
    exact_mod_cast four_le_floor_thresholdRadius_inv hf hα₀ hα₁
  have hℓ_pos : 0 < ℓ := by linarith
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast three_le_nonIntSeedMax f α
  have hρ_pos : 0 < thresholdRadius f α := thresholdRadius_pos hf hα₀ hα₁
  have hρ_le : thresholdRadius f α ≤ 1 / 4 := thresholdRadius_le_quarter hf hα₀ hα₁
  refine ⟨ℓ ^ N, pow_pos hℓ_pos N, fun n _ ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hprob_le : minThresholdProb f α n ≤ 1 := minThresholdProb_le_one f α n
    have hpow_le : ℓ ^ n ≤ ℓ ^ N := pow_le_pow_right₀ (by linarith) hn.le
    have hinv_nonneg : 0 ≤ (ℓ⁻¹) ^ n := by positivity
    have hone_eq : (1 : ℝ) = ℓ ^ n * (ℓ⁻¹) ^ n := by
      rw [← mul_pow, mul_inv_cancel₀ hℓ_pos.ne', one_pow]
    exact hprob_le.trans (hone_eq.trans_le (mul_le_mul_of_nonneg_right hpow_le hinv_nonneg))
  · refine (minThresholdProb_le_of_nonIntSeedMax_le hf hα₀ hα₁ hρ hn).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h2ρ : 2 * thresholdRadius f α ≤ (N : ℝ) := by linarith
    have hpow_nonneg : 0 ≤ ℓ ^ N := by positivity
    have := mul_le_mul_of_nonneg_right h2ρ hpow_nonneg
    linarith

/-- Unqualified `ℕ` variant of `exists_minThresholdProb_le_of_inv_not_natCast`. -/
theorem exists_minThresholdProb_le_of_inv_not_natCast' {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤ C * ((⌊(thresholdRadius f α)⁻¹⌋₊ : ℝ)⁻¹) ^ n :=
  exists_minThresholdProb_le_of_inv_not_natCast hf hα₀ hα₁
    ((not_exists_one_le_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr hρ)

/-- `Int.floor` and negative integer power (`zpow`) formulation `F_α(n) ≤ C * ⌊ρ_α⁻¹⌋^(-n)` of the
non-integer reciprocal exponential upper bound. -/
theorem exists_minThresholdProb_le_zpow_of_inv_not_natCast {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, 1 ≤ m ∧ (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤ C * (⌊(thresholdRadius f α)⁻¹⌋ : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_minThresholdProb_le_of_inv_not_natCast hf hα₀ hα₁ hρ
  refine ⟨C, hC, fun n hn ↦ (hbound n hn).trans_eq ?_⟩
  rw [cast_int_floor_thresholdRadius_inv_eq hf hα₀ hα₁, zpow_neg, zpow_natCast, inv_pow]

/-- Unqualified `ℕ` variant of `exists_minThresholdProb_le_zpow_of_inv_not_natCast`. -/
theorem exists_minThresholdProb_le_zpow_of_inv_not_natCast' {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hρ : ¬ ∃ m : ℕ, (thresholdRadius f α)⁻¹ = (m : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb f α n ≤ C * (⌊(thresholdRadius f α)⁻¹⌋ : ℝ) ^ (-(n : ℤ)) :=
  exists_minThresholdProb_le_zpow_of_inv_not_natCast hf hα₀ hα₁
    ((not_exists_one_le_thresholdRadius_inv_eq_natCast_iff hf hα₀ hα₁).mpr hρ)

/-- Concrete non-integer reciprocal specialization on the triangle wave at `α = 2 / 5`
(where `ρ_{2 / 5} = 3 / 20` and `⌊ρ_{2 / 5}⁻¹⌋₊ = 6`): there exists `C > 0` such that
`F_{2 / 5}(n) ≤ C * 6⁻ⁿ` for every `n ≥ 1`. -/
theorem exists_minThresholdProb_triangleWaveReal_two_fifths_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      minThresholdProb triangleWaveReal (2 / 5) n ≤ C * ((6 : ℝ)⁻¹) ^ n := by
  have hα₀ : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hα₁ : (2 / 5 : ℝ) < 1 := by norm_num
  have hρ_val : thresholdRadius triangleWaveReal (2 / 5) = 3 / 20 := by
    rw [thresholdRadius_triangleWaveReal hα₀ hα₁]
    norm_num
  have hρ_not_nat : ¬ ∃ m : ℕ, (thresholdRadius triangleWaveReal (2 / 5))⁻¹ = (m : ℝ) := by
    rintro ⟨m, hm⟩
    rw [hρ_val] at hm
    have hmul : (3 : ℝ) * (m : ℝ) = 20 := by linarith
    have hnat : 3 * m = 20 := by exact_mod_cast hmul
    omega
  have hfloor : ⌊(thresholdRadius triangleWaveReal (2 / 5))⁻¹⌋₊ = 6 := by
    rw [hρ_val]
    refine (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC, hbound⟩ := exists_minThresholdProb_le_of_inv_not_natCast'
    isAntipodalWave_triangleWaveReal hα₀ hα₁ hρ_not_nat
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  simpa [hfloor] using hbound n hn

end Papers.arxiv_2610_38135
