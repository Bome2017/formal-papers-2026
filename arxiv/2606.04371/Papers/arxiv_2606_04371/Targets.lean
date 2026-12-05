module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04371.Discrepancy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shrinking Targets Along Good Scales

This module formalizes the shrinking-target volume, quasi-independence, and full-measure limsup
estimates along good scale sequences for Xueyin Wang's paper *"Primitive inhomogeneous
approximation for fixed non-singular frequencies"* (`arXiv:2606.04371`, `arXiv math.DS (2026)`).

## Main declarations

- **Box disjointness and exact target volume**: `pairwiseDisjoint_targetBox_of_isGoodScaleSequence`,
  `volume_shrinkingTarget_eq_sum`, `volume_real_shrinkingTarget_eq_sum`.
- **Coordinate-slice packing bounds**: `tendsto_targetRadius_zero`,
  `card_filter_fractVec_mem_slice_le`, `tendsto_card_filter_fractVec_mem_slice_div_zero`,
  `tendsto_card_filter_fractVec_mem_finset_slice_div_zero`.
- **Target volume asymptotics**: `tendsto_volume_real_shrinkingTarget`,
  `tendsto_volume_real_shrinkingTarget_of_mem_nonSingularFreq`.
- **Quasi-independence between scales**: `tendsto_volume_real_shrinkingTarget_inter`,
  `tendsto_volume_real_shrinkingTarget_inter_of_mem_nonSingularFreq`,
  `tendsto_volume_real_shrinkingTarget_inter_sub_mul`,
  `tendsto_volume_real_shrinkingTarget_inter_sub_mul_of_mem_nonSingularFreq`.
- **Full measure of the limsup target set**: `measurableSet_limsup_shrinkingTarget`,
  `limsup_shrinkingTarget_subset_unitCube`, `volume_limsup_shrinkingTarget_eq_one`,
  `volume_limsup_shrinkingTarget_eq_one_of_mem_nonSingularFreq`,
  `volume_real_limsup_shrinkingTarget_eq_one`,
  `volume_real_limsup_shrinkingTarget_eq_one_of_mem_nonSingularFreq`,
  `ae_mem_limsup_shrinkingTarget_unitCube`,
  `ae_mem_limsup_shrinkingTarget_unitCube_of_mem_nonSingularFreq`,
  `volume_unitCube_sdiff_limsup_shrinkingTarget_eq_zero`.

## Source correspondence

- Section 4 (Shrinking targets along good scales):
  - Disjointness of `targetBox` along good scales:
    `pairwiseDisjoint_targetBox_of_isGoodScaleSequence`, `volume_real_shrinkingTarget_eq_sum`.
  - Boundary and slice packing bounds:
    `card_filter_fractVec_mem_slice_le`, `tendsto_card_filter_fractVec_mem_slice_div_zero`.
  - Target size asymptotics: `tendsto_volume_real_shrinkingTarget`.
  - Quasi-independence between scales: `tendsto_volume_real_shrinkingTarget_inter`,
    `tendsto_volume_real_shrinkingTarget_inter_sub_mul`.
  - Full-measure limsup via second-moment Borel–Cantelli:
    `volume_limsup_shrinkingTarget_eq_one`, `ae_mem_limsup_shrinkingTarget_unitCube`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open Filter MeasureTheory

/-! ### Box disjointness and exact shrinking-target volume -/

section TargetDisjointness

/-- Along a good scale sequence `N`, for `1 ≤ d` and `0 ≤ τ` with `2 * τ ≤ c₀`, the truncated
target boxes `targetBox (targetRadius d τ (N j)) (fractVec (n • α))` are pairwise disjoint for
`1 ≤ n ≤ N j`. -/
theorem pairwiseDisjoint_targetBox_of_isGoodScaleSequence {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : 2 * τ ≤ c₀) :
    Set.PairwiseDisjoint {n : ℕ | 1 ≤ n ∧ n ≤ N j} fun n : ℕ ↦
      targetBox (targetRadius d τ (N j)) (fractVec ((n : ℝ) • α)) := by
  let r : ℝ := targetRadius d τ (N j)
  rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · intro n₁ _ n₂ _ _
    refine Set.disjoint_left.mpr fun y hy₁ _ ↦ ?_
    have hk := (mem_targetBox_iff.mp hy₁).2 ⟨0, hd⟩
    simp only [targetRadius_def, zero_mul, sub_zero, add_zero] at hk
    linarith
  · have hr_pos : 0 < r := targetRadius_pos hτ_pos (hG.one_le j)
    have hsep := isSeparated_fractVec_of_isGoodScaleSequence hG j
    intro n₁ hn₁ n₂ hn₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    have hb₁ : y ∈ Metric.ball (fractVec ((n₁ : ℝ) • α)) r := targetBox_subset_ball hr_pos _ hy₁
    have hb₂ : y ∈ Metric.ball (fractVec ((n₂ : ℝ) • α)) r := targetBox_subset_ball hr_pos _ hy₂
    have hd1 : dist y (fractVec ((n₁ : ℝ) • α)) < r := Metric.mem_ball.mp hb₁
    have hd2 : dist y (fractVec ((n₂ : ℝ) • α)) < r := Metric.mem_ball.mp hb₂
    have htri : dist (fractVec ((n₁ : ℝ) • α)) (fractVec ((n₂ : ℝ) • α)) < 2 * r := by
      have h12 : dist (fractVec ((n₁ : ℝ) • α)) (fractVec ((n₂ : ℝ) • α)) ≤
          dist (fractVec ((n₁ : ℝ) • α)) y + dist y (fractVec ((n₂ : ℝ) • α)) :=
        dist_triangle _ _ _
      rw [dist_comm (fractVec ((n₁ : ℝ) • α)) y] at h12
      linarith
    have hpow_nonneg : 0 ≤ (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2r_le : 2 * r ≤ c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
      calc
        2 * r = (2 * τ) * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
          dsimp [r, targetRadius_def]
          ring
        _ ≤ c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hτ1 hpow_nonneg
    have hsep_n := hsep hn₁ hn₂ hne
    linarith

private lemma pairwiseDisjoint_targetBox_filter {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ}
    {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) (j : ℕ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : 2 * τ ≤ c₀) [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b] :
    ((Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b) : Set ℕ).PairwiseDisjoint fun n : ℕ ↦
      targetBox (targetRadius d τ (N j)) (fractVec ((n : ℝ) • α)) := by
  refine (pairwiseDisjoint_targetBox_of_isGoodScaleSequence hd hG j hτ0 hτ1).subset ?_
  intro n hn
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
  exact hn.1

private lemma volume_targetBox_ne_top {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    volume (targetBox r x) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    (measure_mono (targetBox_subset_unitCube r x))

/-- Exact `ℝ≥0∞` volume of `shrinkingTarget α b (N j) (targetRadius d τ (N j))` when `1 ≤ d` and
`0 ≤ 2 * τ ≤ c₀`. -/
theorem volume_shrinkingTarget_eq_sum {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) (j : ℕ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : 2 * τ ≤ c₀)
    [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b] :
    volume (shrinkingTarget α b (N j) (targetRadius d τ (N j))) =
      ∑ n ∈ (Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b),
        volume (targetBox (targetRadius d τ (N j)) (fractVec ((n : ℝ) • α))) := by
  rw [shrinkingTarget_eq_biUnion_filter]
  exact measure_biUnion_finset (pairwiseDisjoint_targetBox_filter hd hG b j hτ0 hτ1)
    fun n _ ↦ measurableSet_targetBox _ _

/-- Exact real Lebesgue volume of `shrinkingTarget α b (N j) (targetRadius d τ (N j))` when
`1 ≤ d` and `0 ≤ 2 * τ ≤ c₀`. -/
theorem volume_real_shrinkingTarget_eq_sum {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ) (j : ℕ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : 2 * τ ≤ c₀)
    [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b] :
    volume.real (shrinkingTarget α b (N j) (targetRadius d τ (N j))) =
      ∑ n ∈ (Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b),
        volume.real (targetBox (targetRadius d τ (N j)) (fractVec ((n : ℝ) • α))) := by
  rw [Measure.real, volume_shrinkingTarget_eq_sum hd hG b j hτ0 hτ1,
    ENNReal.toReal_sum fun n _ ↦ volume_targetBox_ne_top _ _]
  rfl

end TargetDisjointness

/-! ### Coordinate-slice packing bounds -/

section SlicePacking

/-- Along a good scale sequence `N` in dimension `1 ≤ d`, the shrinking target radius
`targetRadius d τ (N j)` converges to `0` as `j → ∞`. -/
theorem tendsto_targetRadius_zero {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (τ : ℝ) :
    Filter.Tendsto (fun j : ℕ ↦ targetRadius d τ (N j)) Filter.atTop (nhds 0) := by
  have hd_pos : (0 : ℝ) < 1 / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / (d : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [neg_div] using _root_.tendsto_rpow_neg_atTop hd_pos
  have hN : Filter.Tendsto (fun j : ℕ ↦ (N j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hG.tendsto
  simpa only [targetRadius_def, Function.comp_def, mul_zero] using
    tendsto_const_nhds.mul (hrpow.comp hN)

/-- Coordinate-slice packing bound along a good scale sequence `N`: the number of orbit points
`1 ≤ n ≤ N j` with `|fractVec (n • α) k₀ - t| ≤ r_j` is bounded by at most `M ^ (d - 1)` closed
cubes of side `2 * r_j`, giving `(⌊1 / (2 * r_j)⌋₊ + 1) ^ (d - 1) * C * (1 + (2 * τ) ^ d)`. -/
theorem card_filter_fractVec_mem_slice_le {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) {τ : ℝ} (hτ : 0 < τ)
    (j : ℕ) (k₀ : Fin d) (t : ℝ)
    [DecidablePred fun n : ℕ ↦ |fractVec ((n : ℝ) • α) k₀ - t| ≤ targetRadius d τ (N j)] :
    (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
        |fractVec ((n : ℝ) • α) k₀ - t| ≤ targetRadius d τ (N j)).card : ℝ) ≤
      ((⌊1 / (2 * targetRadius d τ (N j))⌋₊ + 1 : ℕ) : ℝ) ^ (d - 1) *
        (packingConst d c₀ * (1 + (2 * τ) ^ d)) := by
  classical
  let r : ℝ := targetRadius d τ (N j)
  let ρ : ℝ := 2 * r
  let M : ℕ := ⌊1 / ρ⌋₊ + 1
  let ι := {k : Fin d // k ≠ k₀} → Fin M
  have hr_pos : 0 < r := targetRadius_pos hτ (hG.one_le j)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let corner : ι → Fin d → ℝ := fun u k ↦
    if hk : k = k₀ then t - r else ((u ⟨k, hk⟩ : ℕ) : ℝ) * ρ
  let B : ι → Finset ℕ := fun u ↦ (Finset.Icc 1 (N j)).filter fun n : ℕ ↦
    fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun k ↦ Set.Icc (corner u k) (corner u k + ρ)
  let S : Finset ℕ := (Finset.Icc 1 (N j)).filter fun n : ℕ ↦
    |fractVec ((n : ℝ) • α) k₀ - t| ≤ r
  have hcov : S ⊆ (Finset.univ : Finset ι).biUnion B := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hslice⟩ := hn
    let x : Fin d → ℝ := fractVec ((n : ℝ) • α)
    have hx : ∀ k : Fin d, 0 ≤ x k ∧ x k < 1 :=
      mem_unitCube_iff.mp (fractVec_mem_unitCube ((n : ℝ) • α))
    let u : ι := fun k ↦
      ⟨⌊x k.1 / ρ⌋₊, by
        have hdiv : x k.1 / ρ ≤ 1 / ρ :=
          div_le_div_of_nonneg_right (hx k.1).2.le hρ_pos.le
        exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hn1, hnN⟩, fun k _ ↦ ?_⟩
    by_cases hk : k = k₀
    · subst hk
      have hc_eq : corner u k = t - r := by simp only [corner, ↓reduceDIte]
      dsimp only
      rw [hc_eq, Set.mem_Icc]
      simp only [fractVec_apply, Pi.smul_apply, smul_eq_mul, abs_sub_le_iff] at hslice ⊢
      exact ⟨by linarith, by dsimp [ρ]; linarith⟩
    · have hc_eq : corner u k = ((u ⟨k, hk⟩ : ℕ) : ℝ) * ρ := by
        simp only [corner, hk, ↓reduceDIte]
      dsimp only
      rw [hc_eq]
      have hdiv_nonneg : 0 ≤ x k / ρ := div_nonneg (hx k).1 hρ_pos.le
      have hlo : ((u ⟨k, hk⟩ : ℕ) : ℝ) * ρ ≤ x k := by
        change (⌊x k / ρ⌋₊ : ℝ) * ρ ≤ x k
        exact (le_div_iff₀ hρ_pos).mp (Nat.floor_le hdiv_nonneg)
      have hhi : x k < ((u ⟨k, hk⟩ : ℕ) : ℝ) * ρ + ρ := by
        have hlt : x k / ρ < ((⌊x k / ρ⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one (x k / ρ)
        have hlt_mul : x k < ((⌊x k / ρ⌋₊ : ℝ) + 1) * ρ := (div_lt_iff₀ hρ_pos).mp hlt
        change x k < (⌊x k / ρ⌋₊ : ℝ) * ρ + ρ
        linarith
      exact ⟨hlo, hhi.le⟩
  have hcard_sum : (S.card : ℝ) ≤ ∑ u : ι, ((B u).card : ℝ) := by
    have hnat : S.card ≤ ∑ u : ι, (B u).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hNρ : ρ ^ d * (N j : ℝ) = (2 * τ) ^ d := by
    have hNr : (N j : ℝ) * r ^ d = τ ^ d := natCast_mul_targetRadius_pow hd τ (hG.one_le j)
    calc
      ρ ^ d * (N j : ℝ) = (2 * r) ^ d * (N j : ℝ) := rfl
      _ = 2 ^ d * ((N j : ℝ) * r ^ d) := by rw [mul_pow]; ring
      _ = 2 ^ d * τ ^ d := by rw [hNr]
      _ = (2 * τ) ^ d := (mul_pow 2 τ d).symm
  have hterm : ∀ u : ι, ((B u).card : ℝ) ≤ packingConst d c₀ * (1 + (2 * τ) ^ d) := by
    intro u
    have hpack := card_filter_fractVec_mem_pi_Icc_le hd hG j (corner u) hρ_pos.le
    rw [hNρ] at hpack
    simpa [B] using hpack
  have hcard_ι : Fintype.card ι = M ^ (d - 1) := by
    have hsub : Fintype.card {k : Fin d // k ≠ k₀} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Fintype.card_fun, hsub, Fintype.card_fin]
  calc
    (S.card : ℝ) ≤ ∑ u : ι, ((B u).card : ℝ) := hcard_sum
    _ ≤ ∑ _u : ι, packingConst d c₀ * (1 + (2 * τ) ^ d) :=
      Finset.sum_le_sum fun u _ ↦ hterm u
    _ = (Fintype.card ι : ℝ) * (packingConst d c₀ * (1 + (2 * τ) ^ d)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (M : ℝ) ^ (d - 1) * (packingConst d c₀ * (1 + (2 * τ) ^ d)) := by
      rw [hcard_ι]
      push_cast
      rfl

/-- Asymptotic vanishing of the normalized coordinate-slice orbit count along a good scale
sequence `N`: `#{1 ≤ n ≤ N j : |fractVec (n • α) k₀ - t| ≤ r_j} / N j → 0` as `j → ∞`. -/
theorem tendsto_card_filter_fractVec_mem_slice_div_zero {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ}
    {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) {τ : ℝ} (hτ : 0 < τ)
    (k₀ : Fin d) (t : ℝ)
    [∀ j : ℕ, DecidablePred fun n : ℕ ↦
      |fractVec ((n : ℝ) • α) k₀ - t| ≤ targetRadius d τ (N j)] :
    Filter.Tendsto
      (fun j : ℕ ↦
        (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
          |fractVec ((n : ℝ) • α) k₀ - t| ≤ targetRadius d τ (N j)).card : ℝ) / (N j : ℝ))
      Filter.atTop (nhds 0) := by
  let C : ℝ := packingConst d c₀ * (1 + (2 * τ) ^ d)
  let ρ : ℕ → ℝ := fun j ↦ 2 * targetRadius d τ (N j)
  let M : ℕ → ℕ := fun j ↦ ⌊1 / ρ j⌋₊ + 1
  have hC_nonneg : 0 ≤ C := mul_nonneg (packingConst_pos d c₀).le (by positivity)
  have hρ_lim : Filter.Tendsto ρ Filter.atTop (nhds 0) := by
    simpa only [ρ, mul_zero] using
      tendsto_const_nhds.mul (tendsto_targetRadius_zero hd hG τ)
  have hupper_lim : Filter.Tendsto
      (fun j : ℕ ↦ ((1 + ρ j) ^ (d - 1) * ρ j / (2 * τ) ^ d) * C)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun j : ℕ ↦ (1 + ρ j) ^ (d - 1)) Filter.atTop (nhds 1) := by
      simpa only [add_zero, one_pow] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hρ_lim).pow (d - 1)
    have hnum : Filter.Tendsto (fun j : ℕ ↦ (1 + ρ j) ^ (d - 1) * ρ j) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hpow.mul hρ_lim
    simpa only [zero_div, zero_mul] using (hnum.div_const ((2 * τ) ^ d)).mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards with j
  have hr_pos : 0 < targetRadius d τ (N j) := targetRadius_pos hτ (hG.one_le j)
  have hρ_pos : 0 < ρ j := by dsimp [ρ]; linarith
  have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
  have hcard := card_filter_fractVec_mem_slice_le hd hG hτ j k₀ t
  have hMρ_le : (M j : ℝ) * ρ j ≤ 1 + ρ j := by
    have hfl : (⌊1 / ρ j⌋₊ : ℝ) ≤ 1 / ρ j := Nat.floor_le (by positivity)
    have hfl_mul : (⌊1 / ρ j⌋₊ : ℝ) * ρ j ≤ 1 := by
      calc
        (⌊1 / ρ j⌋₊ : ℝ) * ρ j ≤ (1 / ρ j) * ρ j :=
          mul_le_mul_of_nonneg_right hfl hρ_pos.le
        _ = 1 := by field_simp [hρ_pos.ne']
    dsimp [M]
    push_cast
    linarith
  have hNρ : (N j : ℝ) * ρ j ^ d = (2 * τ) ^ d := by
    have hNr : (N j : ℝ) * (targetRadius d τ (N j)) ^ d = τ ^ d :=
      natCast_mul_targetRadius_pow hd τ (hG.one_le j)
    calc
      (N j : ℝ) * ρ j ^ d = (N j : ℝ) * (2 * targetRadius d τ (N j)) ^ d := rfl
      _ = 2 ^ d * ((N j : ℝ) * (targetRadius d τ (N j)) ^ d) := by rw [mul_pow]; ring
      _ = 2 ^ d * τ ^ d := by rw [hNr]
      _ = (2 * τ) ^ d := (mul_pow 2 τ d).symm
  have hsplit : ρ j ^ d = ρ j ^ (d - 1) * ρ j := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ]
  have hratio_eq :
      (M j : ℝ) ^ (d - 1) / (N j : ℝ) =
        ((M j : ℝ) * ρ j) ^ (d - 1) * ρ j / (2 * τ) ^ d := by
    have hτ_ne : (2 * τ) ^ d ≠ 0 := pow_ne_zero d (by positivity)
    rw [mul_pow, mul_assoc, ← hsplit, ← hNρ]
    field_simp [hNpos.ne', hρ_pos.ne']
  have hratio_le :
      (M j : ℝ) ^ (d - 1) / (N j : ℝ) ≤ (1 + ρ j) ^ (d - 1) * ρ j / (2 * τ) ^ d := by
    rw [hratio_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hρ_pos.le
    exact pow_le_pow_left₀ (by positivity) hMρ_le (d - 1)
  calc
    (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
        |fractVec ((n : ℝ) • α) k₀ - t| ≤ targetRadius d τ (N j)).card : ℝ) / (N j : ℝ)
      ≤ ((M j : ℝ) ^ (d - 1) * C) / (N j : ℝ) :=
        div_le_div_of_nonneg_right (by simpa [C, M, ρ] using hcard) hNpos.le
    _ = ((M j : ℝ) ^ (d - 1) / (N j : ℝ)) * C := by ring
    _ ≤ ((1 + ρ j) ^ (d - 1) * ρ j / (2 * τ) ^ d) * C :=
        mul_le_mul_of_nonneg_right hratio_le hC_nonneg

/-- Asymptotic vanishing of the normalized union of finitely many coordinate-slice orbit counts
along a good scale sequence `N`: for any fixed finite set `F : Finset (Fin d × ℝ)`,
`#{1 ≤ n ≤ N j : ∃ p ∈ F, |fractVec (n • α) p.1 - p.2| ≤ r_j} / N j → 0`. -/
theorem tendsto_card_filter_fractVec_mem_finset_slice_div_zero {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N)
    {τ : ℝ} (hτ : 0 < τ) (F : Finset (Fin d × ℝ))
    [∀ j : ℕ, DecidablePred fun n : ℕ ↦
      ∃ p ∈ F, |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j)] :
    Filter.Tendsto
      (fun j : ℕ ↦
        (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
          ∃ p ∈ F, |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j)).card : ℝ) /
            (N j : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  have hsum_zero : Filter.Tendsto
      (fun j : ℕ ↦
        ∑ p ∈ F,
          (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
            |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j)).card : ℝ) / (N j : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _p ∈ F, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum F fun p _ ↦
      tendsto_card_filter_fractVec_mem_slice_div_zero hd hG hτ p.1 p.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards with j
  have hsub :
      (Finset.Icc 1 (N j)).filter (fun n : ℕ ↦
        ∃ p ∈ F, |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j)) ⊆
        F.biUnion fun p ↦ (Finset.Icc 1 (N j)).filter fun n : ℕ ↦
          |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, p, hp, hslice⟩ := hn
    exact Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, hslice⟩⟩
  have hcard :
      (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
          ∃ p ∈ F, |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j)).card : ℝ) ≤
        ∑ p ∈ F,
          (((Finset.Icc 1 (N j)).filter fun n : ℕ ↦
            |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ targetRadius d τ (N j)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

end SlicePacking

/-! ### Target volume asymptotics (`targetsize`) -/

section TargetSize

private lemma volume_real_targetBox_eq_of_not_slice {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d)
    (hns : ∀ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ ({0, 1} : Finset ℝ), r < |x p.1 - p.2|) :
    volume.real (targetBox r x) = (2 * r) ^ d := by
  refine volume_real_targetBox_eq_of_interior hr fun k ↦ ?_
  have hxk := mem_unitCube_iff.mp hx k
  have h0 : r < |x k - 0| := hns (k, 0) (Finset.mem_product.mpr ⟨Finset.mem_univ k, by simp⟩)
  have h1 : r < |x k - 1| := hns (k, 1) (Finset.mem_product.mpr ⟨Finset.mem_univ k, by simp⟩)
  rw [sub_zero, abs_of_nonneg hxk.1] at h0
  rw [abs_of_neg (by linarith [hxk.2]), neg_sub] at h1
  exact ⟨h0.le, by linarith⟩

/-- **Target size lemma**: for `2 ≤ d`, `α` non-resonant modulo `ℤ^d` with good scale sequence
`N`, `b : Fin d → ℤ`, and `0 < τ < c₀ / 8`,
`volume.real (shrinkingTarget α b (N j) (targetRadius d τ (N j))) → deltaConst d * (2 * τ) ^ d`. -/
theorem tendsto_volume_real_shrinkingTarget {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    Filter.Tendsto
      (fun j : ℕ ↦ volume.real (shrinkingTarget α b (N j) (targetRadius d τ (N j))))
      Filter.atTop (nhds (deltaConst d * (2 * τ) ^ d)) := by
  classical
  let F₀ : Finset (Fin d × ℝ) := Finset.univ ×ˢ ({0, 1} : Finset ℝ)
  let r : ℕ → ℝ := fun j ↦ targetRadius d τ (N j)
  let P : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b)
  let B : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 (N j)).filter fun n : ℕ ↦
    ∃ p ∈ F₀, |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ r j
  have h2τ : 2 * τ ≤ c₀ := by linarith
  have hmain_lim : Filter.Tendsto (fun j : ℕ ↦ (2 * r j) ^ d * ((P j).card : ℝ))
      Filter.atTop (nhds (deltaConst d * (2 * τ) ^ d)) := by
    have hcard_lim := tendsto_card_filter_primitiveSet_div hd hres hG b
    have hmul_lim : Filter.Tendsto
        (fun j : ℕ ↦ (2 * τ) ^ d * (((P j).card : ℝ) / (N j : ℝ)))
        Filter.atTop (nhds ((2 * τ) ^ d * deltaConst d)) :=
      tendsto_const_nhds.mul hcard_lim
    rw [mul_comm ((2 * τ) ^ d) (deltaConst d)] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards with j
    have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
    have hNr : (N j : ℝ) * r j ^ d = τ ^ d :=
      natCast_mul_targetRadius_pow (by omega : 1 ≤ d) τ (hG.one_le j)
    have h2r_eq : (2 * r j) ^ d = (2 * τ) ^ d / (N j : ℝ) := by
      rw [mul_pow, mul_pow]
      field_simp [hNpos.ne']
      rw [mul_comm (r j ^ d) (N j : ℝ), hNr]
    rw [h2r_eq]
    ring
  have herr_lim : Filter.Tendsto
      (fun j : ℕ ↦ (2 * r j) ^ d * ((P j).card : ℝ) -
        volume.real (shrinkingTarget α b (N j) (r j)))
      Filter.atTop (nhds 0) := by
    have hslice_lim : Filter.Tendsto
        (fun j : ℕ ↦ (2 * τ) ^ d * (((B j).card : ℝ) / (N j : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_card_filter_fractVec_mem_finset_slice_div_zero (by omega : 1 ≤ d) hG hτ0 F₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hslice_lim ?_ ?_
    · filter_upwards with j
      have hr_nn : 0 ≤ r j := targetRadius_nonneg hτ0.le (N j)
      rw [volume_real_shrinkingTarget_eq_sum (by omega : 1 ≤ d) hG b j hτ0.le h2τ]
      have hcard_sum : (2 * r j) ^ d * ((P j).card : ℝ) = ∑ _n ∈ P j, (2 * r j) ^ d := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcard_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun n _ ↦ ?_
      have hle := volume_real_targetBox_le hr_nn (fractVec ((n : ℝ) • α))
      linarith
    · filter_upwards with j
      have hr_nn : 0 ≤ r j := targetRadius_nonneg hτ0.le (N j)
      have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
      have hNr : (N j : ℝ) * r j ^ d = τ ^ d :=
        natCast_mul_targetRadius_pow (by omega : 1 ≤ d) τ (hG.one_le j)
      have h2r_eq : (2 * r j) ^ d = (2 * τ) ^ d / (N j : ℝ) := by
        rw [mul_pow, mul_pow]
        field_simp [hNpos.ne']
        rw [mul_comm (r j ^ d) (N j : ℝ), hNr]
      rw [volume_real_shrinkingTarget_eq_sum (by omega : 1 ≤ d) hG b j hτ0.le h2τ]
      have hcard_sum : (2 * r j) ^ d * ((P j).card : ℝ) = ∑ _n ∈ P j, (2 * r j) ^ d := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcard_sum, ← Finset.sum_sub_distrib]
      have hterm_le : ∀ n ∈ P j,
          (2 * r j) ^ d - volume.real (targetBox (r j) (fractVec ((n : ℝ) • α))) ≤
            if n ∈ B j then (2 * r j) ^ d else 0 := by
        intro n hn
        by_cases hnB : n ∈ B j
        · simp only [hnB, ↓reduceIte]
          have hnn : 0 ≤ volume.real (targetBox (r j) (fractVec ((n : ℝ) • α))) :=
            measureReal_nonneg
          linarith
        · simp only [hnB, ↓reduceIte]
          have hn1N : 1 ≤ n ∧ n ≤ N j :=
            Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hns : ∀ p ∈ F₀, r j < |fractVec ((n : ℝ) • α) p.1 - p.2| := by
            intro p hp
            by_contra hle
            exact hnB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn1N, p, hp, not_lt.mp hle⟩)
          have heq := volume_real_targetBox_eq_of_not_slice
            hr_nn (fractVec_mem_unitCube ((n : ℝ) • α)) hns
          linarith
      calc
        ∑ n ∈ P j, ((2 * r j) ^ d - volume.real (targetBox (r j) (fractVec ((n : ℝ) • α))))
          ≤ ∑ n ∈ P j, (if n ∈ B j then (2 * r j) ^ d else 0) := Finset.sum_le_sum hterm_le
        _ = ∑ _n ∈ (P j).filter (· ∈ B j), (2 * r j) ^ d := (Finset.sum_filter _ _).symm
        _ ≤ ∑ _n ∈ B j, (2 * r j) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ (Finset.mem_filter.mp hn).2)
            fun _ _ _ ↦ pow_nonneg (by linarith) d
        _ = ((B j).card : ℝ) * (2 * r j) ^ d := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * τ) ^ d * (((B j).card : ℝ) / (N j : ℝ)) := by rw [h2r_eq]; ring
  simpa only [sub_sub_cancel, sub_zero] using hmain_lim.sub herr_lim

/-- Specialization of `tendsto_volume_real_shrinkingTarget` to non-singular frequencies
`α ∈ NonSingularFreq d`. -/
theorem tendsto_volume_real_shrinkingTarget_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    Filter.Tendsto
      (fun j : ℕ ↦ volume.real (shrinkingTarget α b (N j) (targetRadius d τ (N j))))
      Filter.atTop (nhds (deltaConst d * (2 * τ) ^ d)) :=
  tendsto_volume_real_shrinkingTarget hd (isNonResonantModZ_of_mem_nonSingularFreq hα) hG b hτ0 hτ1

end TargetSize

/-! ### Quasi-independence between scales (`quasi`) -/

section QuasiIndependence

private lemma same_side_of_abs_sub_lt {a x y r : ℝ} (hyx : |y - x| < r) (hxa : r < |x - a|) :
    (a < y ↔ a < x) ∧ (y < a ↔ x < a) := by
  rw [abs_lt] at hyx
  rcases le_or_gt x a with hle | hgt
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hxa
    have hya : y < a := by linarith
    have hxa' : x < a := by linarith
    exact ⟨⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith)⟩,
      ⟨fun _ ↦ hxa', fun _ ↦ hya⟩⟩
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hxa
    have hay : a < y := by linarith
    exact ⟨⟨fun _ ↦ hgt, fun _ ↦ hay⟩,
      ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith)⟩⟩

private lemma targetBox_mem_shrinkingTarget_iff_of_not_slice {d : ℕ} {α : Fin d → ℝ}
    {b : Fin d → ℤ} {Nᵢ : ℕ} {rᵢ rⱼ : ℝ} {x y : Fin d → ℝ}
    [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b]
    (hy : y ∈ targetBox rⱼ x) (hx : x ∈ unitCube d)
    (hns : ∀ p ∈
      (Finset.univ ×ˢ ({0, 1} : Finset ℝ) : Finset (Fin d × ℝ)) ∪
        ((Finset.Icc 1 Nᵢ).filter (· ∈ primitiveSet α b)).biUnion (fun m ↦
          (Finset.univ : Finset (Fin d)).biUnion fun k ↦
            {(k, fractVec ((m : ℝ) • α) k - rᵢ), (k, fractVec ((m : ℝ) • α) k + rᵢ)}),
      rⱼ < |x p.1 - p.2|) :
    y ∈ shrinkingTarget α b Nᵢ rᵢ ↔ x ∈ shrinkingTarget α b Nᵢ rᵢ := by
  have hy_unit : y ∈ unitCube d := (mem_targetBox_iff_unitCube.mp hy).1
  have hy_box := (mem_targetBox_iff_unitCube.mp hy).2
  simp only [mem_shrinkingTarget_iff]
  refine exists_congr fun m ↦ and_congr_right fun hm1 ↦
    and_congr_right fun hmN ↦ and_congr_right fun hmP ↦ ?_
  simp only [mem_targetBox_iff_unitCube, hy_unit, hx, true_and]
  refine forall_congr' fun k ↦ ?_
  have hyx_k : |y k - x k| < rⱼ := by
    rw [abs_lt]
    have hkx := hy_box k
    exact ⟨by linarith, by linarith⟩
  have hmem_m : m ∈ (Finset.Icc 1 Nᵢ).filter (· ∈ primitiveSet α b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hmP⟩
  have hlo : rⱼ < |x k - (fractVec ((m : ℝ) • α) k - rᵢ)| := by
    refine hns (k, fractVec ((m : ℝ) • α) k - rᵢ) (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.mpr ⟨m, hmem_m,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩⟩
  have hhi : rⱼ < |x k - (fractVec ((m : ℝ) • α) k + rᵢ)| := by
    refine hns (k, fractVec ((m : ℝ) • α) k + rᵢ) (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.mpr ⟨m, hmem_m,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩⟩
  exact and_congr (same_side_of_abs_sub_lt hyx_k hlo).1 (same_side_of_abs_sub_lt hyx_k hhi).2

private lemma volume_real_inter_shrinkingTarget_eq_sum {d : ℕ} (hd : 1 ≤ d) {α : Fin d → ℝ}
    {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    (G : Set (Fin d → ℝ)) (hG_meas : MeasurableSet G) (j : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : 2 * τ ≤ c₀) [DecidablePred fun n : ℕ ↦ n ∈ primitiveSet α b] :
    volume.real (G ∩ shrinkingTarget α b (N j) (targetRadius d τ (N j))) =
      ∑ n ∈ (Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b),
        volume.real (G ∩ targetBox (targetRadius d τ (N j)) (fractVec ((n : ℝ) • α))) := by
  let S := (Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b)
  let r := targetRadius d τ (N j)
  have hinter : G ∩ shrinkingTarget α b (N j) r =
      ⋃ n ∈ S, G ∩ targetBox r (fractVec ((n : ℝ) • α)) := by
    rw [shrinkingTarget_eq_biUnion_filter, Set.inter_iUnion₂]
  have hdisj : (S : Set ℕ).PairwiseDisjoint fun n : ℕ ↦
      G ∩ targetBox r (fractVec ((n : ℝ) • α)) := fun n₁ hn₁ n₂ hn₂ hne ↦
    (pairwiseDisjoint_targetBox_filter hd hG b j hτ0 hτ1 hn₁ hn₂ hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ n ∈ S, MeasurableSet (G ∩ targetBox r (fractVec ((n : ℝ) • α))) :=
    fun n _ ↦ hG_meas.inter (measurableSet_targetBox r _)
  have hvol_eq : volume (G ∩ shrinkingTarget α b (N j) r) =
      ∑ n ∈ S, volume (G ∩ targetBox r (fractVec ((n : ℝ) • α))) := by
    rw [hinter]
    exact measure_biUnion_finset hdisj hmeas
  have hne_top : ∀ n ∈ S, volume (G ∩ targetBox r (fractVec ((n : ℝ) • α))) ≠ ⊤ := fun n _ ↦
    ne_top_of_le_ne_top (volume_targetBox_ne_top r (fractVec ((n : ℝ) • α)))
      (measure_mono Set.inter_subset_right)
  rw [Measure.real, hvol_eq, ENNReal.toReal_sum hne_top]
  rfl

/-- **Quasi-independence between scales (limit form)**: for `2 ≤ d`, `α` non-resonant modulo
`ℤ^d` with good scale sequence `N`, `b : Fin d → ℤ`, `0 < τ < c₀ / 8`, and any fixed scale
`i : ℕ`,
`volume.real (E_i ∩ E_j) → volume.real E_i * (deltaConst d * (2 * τ) ^ d)` as `j → ∞`. -/
theorem tendsto_volume_real_shrinkingTarget_inter {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) (i : ℕ) :
    Filter.Tendsto
      (fun j : ℕ ↦
        volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i)) ∩
          shrinkingTarget α b (N j) (targetRadius d τ (N j))))
      Filter.atTop
      (nhds (volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i))) *
        (deltaConst d * (2 * τ) ^ d))) := by
  classical
  let rᵢ : ℝ := targetRadius d τ (N i)
  let G : Set (Fin d → ℝ) := shrinkingTarget α b (N i) rᵢ
  let r : ℕ → ℝ := fun j ↦ targetRadius d τ (N j)
  let Sᵢ : Finset ℕ := (Finset.Icc 1 (N i)).filter (· ∈ primitiveSet α b)
  let F₀ : Finset (Fin d × ℝ) := Finset.univ ×ˢ ({0, 1} : Finset ℝ)
  let F : Finset (Fin d × ℝ) :=
    F₀ ∪ Sᵢ.biUnion fun m ↦
      (Finset.univ : Finset (Fin d)).biUnion fun k ↦
        {(k, fractVec ((m : ℝ) • α) k - rᵢ), (k, fractVec ((m : ℝ) • α) k + rᵢ)}
  let P : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 (N j)).filter (· ∈ primitiveSet α b)
  let B : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 (N j)).filter fun n : ℕ ↦
    ∃ p ∈ F, |fractVec ((n : ℝ) • α) p.1 - p.2| ≤ r j
  have h2τ : 2 * τ ≤ c₀ := by linarith
  have hG_meas : MeasurableSet G := measurableSet_shrinkingTarget α b (N i) rᵢ
  have hG_jord : IsJordanMeasurable G := isJordanMeasurable_shrinkingTarget α b (N i) rᵢ
  have hmain_lim : Filter.Tendsto
      (fun j : ℕ ↦ (2 * r j) ^ d * (primCount α b G (N j) : ℝ))
      Filter.atTop (nhds (volume.real G * (deltaConst d * (2 * τ) ^ d))) := by
    have hp := tendsto_primCount_div hd hres hG b hG_jord
    have hmul := tendsto_const_nhds (x := (2 * τ) ^ d).mul hp
    have hlim_eq : (2 * τ) ^ d * (deltaConst d * volume.real G) =
        volume.real G * (deltaConst d * (2 * τ) ^ d) := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards with j
    have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
    have hNr : (N j : ℝ) * r j ^ d = τ ^ d :=
      natCast_mul_targetRadius_pow (by omega : 1 ≤ d) τ (hG.one_le j)
    have h2r_eq : (2 * r j) ^ d = (2 * τ) ^ d / (N j : ℝ) := by
      rw [mul_pow, mul_pow]
      field_simp [hNpos.ne']
      rw [mul_comm (r j ^ d) (N j : ℝ), hNr]
    rw [h2r_eq]
    ring
  have herr_abs : Filter.Tendsto
      (fun j : ℕ ↦
        |volume.real (G ∩ shrinkingTarget α b (N j) (r j)) -
          (2 * r j) ^ d * (primCount α b G (N j) : ℝ)|)
      Filter.atTop (nhds 0) := by
    have hslice_lim : Filter.Tendsto
        (fun j : ℕ ↦ (2 * τ) ^ d * (((B j).card : ℝ) / (N j : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_card_filter_fractVec_mem_finset_slice_div_zero (by omega : 1 ≤ d) hG hτ0 F)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hslice_lim
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards with j
    have hr_nn : 0 ≤ r j := targetRadius_nonneg hτ0.le (N j)
    have hNpos : (0 : ℝ) < (N j : ℝ) := hG.pos_natCast j
    have hNr : (N j : ℝ) * r j ^ d = τ ^ d :=
      natCast_mul_targetRadius_pow (by omega : 1 ≤ d) τ (hG.one_le j)
    have h2r_eq : (2 * r j) ^ d = (2 * τ) ^ d / (N j : ℝ) := by
      rw [mul_pow, mul_pow]
      field_simp [hNpos.ne']
      rw [mul_comm (r j ^ d) (N j : ℝ), hNr]
    rw [volume_real_inter_shrinkingTarget_eq_sum (by omega : 1 ≤ d) hG b G hG_meas j hτ0.le h2τ]
    have hprim_eq :
        ((2 * r j) ^ d * (primCount α b G (N j) : ℝ)) =
          ∑ n ∈ P j, if fractVec ((n : ℝ) • α) ∈ G then (2 * r j) ^ d else 0 := by
      rw [primCount_eq_card_filter]
      have hflt : (Finset.Icc 1 (N j)).filter (fun n : ℕ ↦
          n ∈ primitiveSet α b ∧ fractVec ((n : ℝ) • α) ∈ G) =
          (P j).filter fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ G := by
        ext n
        simp only [P, Finset.mem_filter, Finset.mem_Icc]
        tauto
      have hconst :
          (2 * r j) ^ d * (((P j).filter fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ G).card : ℝ) =
            ∑ _n ∈ (P j).filter fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ G, (2 * r j) ^ d := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hflt, hconst, Finset.sum_filter]
    rw [hprim_eq, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ n ∈ P j,
        |volume.real (G ∩ targetBox (r j) (fractVec ((n : ℝ) • α))) -
            if fractVec ((n : ℝ) • α) ∈ G then (2 * r j) ^ d else 0| ≤
          if n ∈ B j then (2 * r j) ^ d else 0 := by
      intro n hn
      by_cases hnB : n ∈ B j
      · simp only [hnB, ↓reduceIte]
        have hbox_le := volume_real_targetBox_le hr_nn (fractVec ((n : ℝ) • α))
        have ht1 : 0 ≤ volume.real (G ∩ targetBox (r j) (fractVec ((n : ℝ) • α))) :=
          measureReal_nonneg
        have ht2 : volume.real (G ∩ targetBox (r j) (fractVec ((n : ℝ) • α))) ≤ (2 * r j) ^ d :=
          (measureReal_mono Set.inter_subset_right
            (volume_targetBox_ne_top (r j) (fractVec ((n : ℝ) • α)))).trans hbox_le
        have hu1 : 0 ≤ if fractVec ((n : ℝ) • α) ∈ G then (2 * r j) ^ d else 0 := by
          split_ifs
          · exact pow_nonneg (by linarith) d
          · exact le_rfl
        have hu2 : (if fractVec ((n : ℝ) • α) ∈ G then (2 * r j) ^ d else 0) ≤ (2 * r j) ^ d := by
          split_ifs
          · exact le_rfl
          · exact pow_nonneg (by linarith) d
        rw [abs_le]
        constructor <;> linarith
      · simp only [hnB, ↓reduceIte]
        have hn1N : 1 ≤ n ∧ n ≤ N j :=
          Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hns : ∀ p ∈ F, r j < |fractVec ((n : ℝ) • α) p.1 - p.2| := by
          intro p hp
          by_contra hle
          exact hnB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn1N, p, hp, not_lt.mp hle⟩)
        have hns₀ : ∀ p ∈ F₀, r j < |fractVec ((n : ℝ) • α) p.1 - p.2| :=
          fun p hp ↦ hns p (Finset.mem_union_left _ hp)
        have hbox_vol := volume_real_targetBox_eq_of_not_slice
          hr_nn (fractVec_mem_unitCube ((n : ℝ) • α)) hns₀
        have hiff : ∀ y ∈ targetBox (r j) (fractVec ((n : ℝ) • α)), y ∈ G ↔
            fractVec ((n : ℝ) • α) ∈ G := fun y hy ↦
          targetBox_mem_shrinkingTarget_iff_of_not_slice hy
            (fractVec_mem_unitCube ((n : ℝ) • α)) hns
        by_cases hxG : fractVec ((n : ℝ) • α) ∈ G
        · have hinter_eq : G ∩ targetBox (r j) (fractVec ((n : ℝ) • α)) =
              targetBox (r j) (fractVec ((n : ℝ) • α)) :=
            Set.inter_eq_right.mpr fun y hy ↦ (hiff y hy).mpr hxG
          simp only [hxG, ↓reduceIte, hinter_eq, hbox_vol, sub_self, abs_zero, le_refl]
        · have hinter_eq : G ∩ targetBox (r j) (fractVec ((n : ℝ) • α)) = ∅ := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hyG hyB
            exact hxG ((hiff y hyB).mp hyG)
          simp only [hxG, ↓reduceIte, hinter_eq, measureReal_empty, sub_zero, abs_zero, le_refl]
    calc
      |∑ n ∈ P j, (volume.real (G ∩ targetBox (r j) (fractVec ((n : ℝ) • α))) -
          if fractVec ((n : ℝ) • α) ∈ G then (2 * r j) ^ d else 0)|
        ≤ ∑ n ∈ P j, |volume.real (G ∩ targetBox (r j) (fractVec ((n : ℝ) • α))) -
            if fractVec ((n : ℝ) • α) ∈ G then (2 * r j) ^ d else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ P j, (if n ∈ B j then (2 * r j) ^ d else 0) := Finset.sum_le_sum hterm_le
      _ = ∑ _n ∈ (P j).filter (· ∈ B j), (2 * r j) ^ d := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _n ∈ B j, (2 * r j) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ (Finset.mem_filter.mp hn).2)
            fun _ _ _ ↦ pow_nonneg (by linarith) d
      _ = ((B j).card : ℝ) * (2 * r j) ^ d := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * τ) ^ d * (((B j).card : ℝ) / (N j : ℝ)) := by rw [h2r_eq]; ring
  have herr_lim : Filter.Tendsto
      (fun j : ℕ ↦
        volume.real (G ∩ shrinkingTarget α b (N j) (r j)) -
          (2 * r j) ^ d * (primCount α b G (N j) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using herr_abs)
  simpa only [zero_add] using (herr_lim.add hmain_lim).congr fun j ↦ by ring

/-- Specialization of `tendsto_volume_real_shrinkingTarget_inter` to non-singular frequencies
`α ∈ NonSingularFreq d`. -/
theorem tendsto_volume_real_shrinkingTarget_inter_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) (i : ℕ) :
    Filter.Tendsto
      (fun j : ℕ ↦
        volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i)) ∩
          shrinkingTarget α b (N j) (targetRadius d τ (N j))))
      Filter.atTop
      (nhds (volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i))) *
        (deltaConst d * (2 * τ) ^ d))) :=
  tendsto_volume_real_shrinkingTarget_inter hd (isNonResonantModZ_of_mem_nonSingularFreq hα)
    hG b hτ0 hτ1 i

/-- **Quasi-independence between scales (difference form)**: for `2 ≤ d`, `α` non-resonant modulo
`ℤ^d` with good scale sequence `N`, `b : Fin d → ℤ`, `0 < τ < c₀ / 8`, and any fixed scale
`i : ℕ`,
`volume.real (E_i ∩ E_j) - volume.real E_i * volume.real E_j → 0` as `j → ∞`. -/
theorem tendsto_volume_real_shrinkingTarget_inter_sub_mul {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) (i : ℕ) :
    Filter.Tendsto
      (fun j : ℕ ↦
        volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i)) ∩
            shrinkingTarget α b (N j) (targetRadius d τ (N j))) -
          volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i))) *
            volume.real (shrinkingTarget α b (N j) (targetRadius d τ (N j))))
      Filter.atTop (nhds 0) := by
  have hinter := tendsto_volume_real_shrinkingTarget_inter hd hres hG b hτ0 hτ1 i
  have hprod := tendsto_const_nhds
    (x := volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i)))).mul
    (tendsto_volume_real_shrinkingTarget hd hres hG b hτ0 hτ1)
  simpa only [sub_self] using hinter.sub hprod

/-- Specialization of `tendsto_volume_real_shrinkingTarget_inter_sub_mul` to non-singular
frequencies `α ∈ NonSingularFreq d`. -/
theorem tendsto_volume_real_shrinkingTarget_inter_sub_mul_of_mem_nonSingularFreq {d : ℕ}
    (hd : 2 ≤ d) {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) (i : ℕ) :
    Filter.Tendsto
      (fun j : ℕ ↦
        volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i)) ∩
            shrinkingTarget α b (N j) (targetRadius d τ (N j))) -
          volume.real (shrinkingTarget α b (N i) (targetRadius d τ (N i))) *
            volume.real (shrinkingTarget α b (N j) (targetRadius d τ (N j))))
      Filter.atTop (nhds 0) :=
  tendsto_volume_real_shrinkingTarget_inter_sub_mul hd
    (isNonResonantModZ_of_mem_nonSingularFreq hα) hG b hτ0 hτ1 i

end QuasiIndependence

/-! ### Full measure of the limsup target set (`fulllimsup`) -/

section FullLimsup

private lemma exists_goodSubseq_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ}
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0))
    (s : Finset ℕ) (k n : ℕ) :
    ∃ j : ℕ, k < j ∧ |μ.real (E j) - c| ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      ∀ i ∈ s, |μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have h1 : ∀ᶠ j : ℕ in Filter.atTop, k < j := Filter.eventually_gt_atTop k
  have h2 : ∀ᶠ j : ℕ in Filter.atTop, |μ.real (E j) - c| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds c hε)] with j hj
    rw [Real.dist_eq] at hj
    exact hj.le
  have h3 : ∀ᶠ j : ℕ in Filter.atTop,
      ∀ i ∈ s, |μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j)| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [Filter.eventually_all_finset]
    intro i _
    filter_upwards [(hquasi i).eventually (Metric.ball_mem_nhds 0 hε)] with j hj
    rw [Real.dist_eq, sub_zero] at hj
    exact hj.le
  exact (h1.and (h2.and h3)).exists

private def goodSubseq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ}
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0)) : ℕ → ℕ
  | n =>
    let s : Finset ℕ := Finset.univ.image fun a : Fin n ↦ goodSubseq hlim hquasi a.1
    let k : ℕ := s.sup id
    Classical.choose (exists_goodSubseq_step hlim hquasi s k n)
termination_by n => n

private lemma goodSubseq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ}
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0)) (n : ℕ) :
    goodSubseq hlim hquasi n =
      Classical.choose (exists_goodSubseq_step hlim hquasi
        (Finset.univ.image fun a : Fin n ↦ goodSubseq hlim hquasi a.1)
        ((Finset.univ.image fun a : Fin n ↦ goodSubseq hlim hquasi a.1).sup id) n) := by
  conv_lhs => rw [goodSubseq]

private lemma goodSubseq_strictMono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ}
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0)) :
    StrictMono (goodSubseq hlim hquasi) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hspec := Classical.choose_spec
    (exists_goodSubseq_step hlim hquasi
      (Finset.univ.image fun a : Fin (n + 1) ↦ goodSubseq hlim hquasi a.1)
      ((Finset.univ.image fun a : Fin (n + 1) ↦ goodSubseq hlim hquasi a.1).sup id)
      (n + 1))
  have hle : goodSubseq hlim hquasi n ≤
      (Finset.univ.image fun a : Fin (n + 1) ↦ goodSubseq hlim hquasi a.1).sup id :=
    Finset.le_sup (f := id)
      (Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩)
  have hlt : (Finset.univ.image fun a : Fin (n + 1) ↦ goodSubseq hlim hquasi a.1).sup id <
      goodSubseq hlim hquasi (n + 1) := by
    rw [goodSubseq_eq]
    exact hspec.1
  exact lt_of_le_of_lt hle hlt

private lemma goodSubseq_measure_close {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ}
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0))
    (ℓ : ℕ) :
    |μ.real (E (goodSubseq hlim hquasi ℓ)) - c| ≤ (1 / 2 : ℝ) ^ (ℓ + 1) := by
  have hspec := Classical.choose_spec
    (exists_goodSubseq_step hlim hquasi
      (Finset.univ.image fun a : Fin ℓ ↦ goodSubseq hlim hquasi a.1)
      ((Finset.univ.image fun a : Fin ℓ ↦ goodSubseq hlim hquasi a.1).sup id)
      ℓ)
  rw [goodSubseq_eq]
  exact hspec.2.1

private lemma goodSubseq_inter_close {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ}
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0))
    {a ℓ : ℕ} (hal : a < ℓ) :
    |μ.real (E (goodSubseq hlim hquasi a) ∩ E (goodSubseq hlim hquasi ℓ)) -
        μ.real (E (goodSubseq hlim hquasi a)) * μ.real (E (goodSubseq hlim hquasi ℓ))| ≤
      (1 / 2 : ℝ) ^ (ℓ + 1) := by
  have hspec := Classical.choose_spec
    (exists_goodSubseq_step hlim hquasi
      (Finset.univ.image fun u : Fin ℓ ↦ goodSubseq hlim hquasi u.1)
      ((Finset.univ.image fun u : Fin ℓ ↦ goodSubseq hlim hquasi u.1).sup id)
      ℓ)
  have hmem : goodSubseq hlim hquasi a ∈
      Finset.univ.image fun u : Fin ℓ ↦ goodSubseq hlim hquasi u.1 :=
    Finset.mem_image.mpr ⟨⟨a, hal⟩, Finset.mem_univ _, rfl⟩
  have hℓ := goodSubseq_eq hlim hquasi ℓ
  rw [hℓ]
  exact hspec.2.2 _ hmem

private lemma natCast_le_three_halves_pow (ℓ : ℕ) : (ℓ : ℝ) ≤ (3 / 2 : ℝ) ^ ℓ := by
  induction ℓ with
  | zero => norm_num
  | succ ℓ ih =>
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | h2
      · norm_num
      · have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h2
        have hstep : ((ℓ + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (ℓ : ℝ) := by
          push_cast
          linarith
        calc
          ((ℓ + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (ℓ : ℝ) := hstep
          _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ℓ := by linarith
          _ = (3 / 2 : ℝ) ^ (ℓ + 1) := (pow_succ' (3 / 2 : ℝ) ℓ).symm

private lemma sum_range_half_pow_le (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 := by
  have hgeom : ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) ^ ℓ ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have heq : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ L) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
    rw [heq]
    linarith
  calc
    ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) ^ (ℓ + 1)
      = ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [pow_succ']
    _ = (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) ^ ℓ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * 2 := by linarith
    _ = 1 := by norm_num

private lemma sum_range_mul_half_pow_le (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, (ℓ : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 2 := by
  have hgeom : ∑ ℓ ∈ Finset.range L, (3 / 4 : ℝ) ^ ℓ ≤ 4 := by
    rw [geom_sum_eq (by norm_num)]
    have heq : ((3 / 4 : ℝ) ^ L - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ L) := by ring
    have hnn : 0 ≤ (3 / 4 : ℝ) ^ L := by positivity
    rw [heq]
    linarith
  have hterm : ∀ ℓ ∈ Finset.range L,
      (ℓ : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1) ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ ℓ := fun ℓ _ ↦ by
    have hpow := natCast_le_three_halves_pow ℓ
    calc
      (ℓ : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1)
        ≤ (3 / 2 : ℝ) ^ ℓ * (1 / 2 : ℝ) ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (1 / 2 : ℝ) * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ ℓ := by
          rw [pow_succ', mul_pow]
          ring
      _ = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ ℓ := by norm_num
  calc
    ∑ ℓ ∈ Finset.range L, (ℓ : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1)
      ≤ ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ ℓ := Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.range L, (3 / 4 : ℝ) ^ ℓ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * 4 := by linarith
    _ = 2 := by norm_num

private lemma measure_limsup_eq_one_of_quasi_independent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hE_meas : ∀ j : ℕ, MeasurableSet (E j)) {c : ℝ} (hc : 0 < c)
    (hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop (nhds c))
    (hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0)) :
    μ (Filter.limsup E Filter.atTop) = 1 := by
  let sub : ℕ → ℕ := goodSubseq hlim hquasi
  let F : ℕ → Set Ω := fun ℓ ↦ E (sub ℓ)
  let S : ℕ → ℝ := fun L ↦ ∑ ℓ ∈ Finset.range L, μ.real (F ℓ)
  let I : ℕ → ℝ := fun L ↦
    ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, μ.real (F a ∩ F ℓ)
  have hsub_mono : StrictMono sub := goodSubseq_strictMono hlim hquasi
  have hF_meas : ∀ ℓ : ℕ, MeasurableSet (F ℓ) := fun ℓ ↦ hE_meas (sub ℓ)
  have hS_bounds : ∀ L : ℕ, c * (L : ℝ) - 1 ≤ S L ∧ S L ≤ c * (L : ℝ) + 1 := by
    intro L
    have hsum_abs :
        |S L - c * (L : ℝ)| ≤ ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) ^ (ℓ + 1) := by
      have hcL : c * (L : ℝ) = ∑ _ℓ ∈ Finset.range L, c := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcL, show S L - ∑ _ℓ ∈ Finset.range L, c =
        ∑ ℓ ∈ Finset.range L, (μ.real (F ℓ) - c) from (Finset.sum_sub_distrib _ _).symm]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ℓ _ ↦ goodSubseq_measure_close hlim hquasi ℓ)
    have hle1 : |S L - c * (L : ℝ)| ≤ 1 := hsum_abs.trans (sum_range_half_pow_le L)
    rw [abs_le] at hle1
    exact ⟨by linarith, by linarith⟩
  have hS_top : Filter.Tendsto S Filter.atTop Filter.atTop := by
    have hlow_top : Filter.Tendsto (fun L : ℕ ↦ c * (L : ℝ) - 1) Filter.atTop Filter.atTop :=
      ((tendsto_const_nhds (x := c)).pos_mul_atTop hc tendsto_natCast_atTop_atTop).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
    exact Filter.tendsto_atTop_mono (fun L ↦ (hS_bounds L).1) hlow_top
  have hIS_diff : ∀ L : ℕ, |I L - S L ^ 2| ≤ (L : ℝ) + 4 := by
    intro L
    have hS_sq :
        S L ^ 2 = ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, μ.real (F a) * μ.real (F ℓ) := by
      rw [sq, Finset.sum_mul_sum]
    have hdiff_eq :
        I L - S L ^ 2 =
          ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L,
            (μ.real (F a ∩ F ℓ) - μ.real (F a) * μ.real (F ℓ)) := by
      dsimp [I]
      rw [hS_sq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
    have hterm : ∀ a ℓ : ℕ,
        |μ.real (F a ∩ F ℓ) - μ.real (F a) * μ.real (F ℓ)| ≤
          (if a = ℓ then (1 : ℝ) else 0) +
            (if a < ℓ then (1 / 2 : ℝ) ^ (ℓ + 1) else 0) +
            (if ℓ < a then (1 / 2 : ℝ) ^ (a + 1) else 0) := by
      intro a ℓ
      rcases lt_trichotomy a ℓ with hlt | rfl | hgt
      · have hpair := goodSubseq_inter_close hlim hquasi hlt
        simpa [hlt.ne, hlt, not_lt.mpr hlt.le] using hpair
      · simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        have h0 : 0 ≤ μ.real (F a ∩ F a) := measureReal_nonneg
        have h1 : μ.real (F a ∩ F a) ≤ 1 := measureReal_le_one
        have h2 : 0 ≤ μ.real (F a) * μ.real (F a) :=
          mul_nonneg measureReal_nonneg measureReal_nonneg
        have h3 : μ.real (F a) * μ.real (F a) ≤ 1 := by
          calc
            μ.real (F a) * μ.real (F a) ≤ 1 * 1 :=
              mul_le_mul measureReal_le_one measureReal_le_one measureReal_nonneg zero_le_one
            _ = 1 := one_mul 1
        rw [abs_le]
        constructor <;> linarith
      · have hpair := goodSubseq_inter_close hlim hquasi hgt
        rw [Set.inter_comm (F a) (F ℓ), mul_comm (μ.real (F a)) (μ.real (F ℓ))]
        simpa [hgt.ne', not_lt.mpr hgt.le, hgt] using hpair
    have hsum1 :
        ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, (if a = ℓ then (1 : ℝ) else 0) = (L : ℝ) := by
      have hinner : ∀ a ∈ Finset.range L,
          (∑ ℓ ∈ Finset.range L, if a = ℓ then (1 : ℝ) else 0) = 1 := fun a ha ↦ by
        simp [Finset.mem_range.mp ha]
      rw [Finset.sum_congr rfl hinner]
      simp
    have hsum2 :
        ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L,
            (if a < ℓ then (1 / 2 : ℝ) ^ (ℓ + 1) else 0) ≤ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ ℓ ∈ Finset.range L,
          ∑ a ∈ Finset.range L, (if a < ℓ then (1 / 2 : ℝ) ^ (ℓ + 1) else 0) ≤
            (ℓ : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1) := by
        intro ℓ _
        rw [← Finset.sum_filter]
        have hsub_flt : (Finset.range L).filter (· < ℓ) ⊆ Finset.range ℓ := fun a ha ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
        calc
          ∑ _a ∈ (Finset.range L).filter (· < ℓ), (1 / 2 : ℝ) ^ (ℓ + 1)
            ≤ ∑ _a ∈ Finset.range ℓ, (1 / 2 : ℝ) ^ (ℓ + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_flt fun _ _ _ ↦ by positivity
          _ = (ℓ : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (Finset.sum_le_sum hinner).trans (sum_range_mul_half_pow_le L)
    have hsum3 :
        ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L,
            (if ℓ < a then (1 / 2 : ℝ) ^ (a + 1) else 0) ≤ 2 := by
      have hinner : ∀ a ∈ Finset.range L,
          ∑ ℓ ∈ Finset.range L, (if ℓ < a then (1 / 2 : ℝ) ^ (a + 1) else 0) ≤
            (a : ℝ) * (1 / 2 : ℝ) ^ (a + 1) := by
        intro a _
        rw [← Finset.sum_filter]
        have hsub_flt : (Finset.range L).filter (· < a) ⊆ Finset.range a := fun ℓ hℓ ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
        calc
          ∑ _ℓ ∈ (Finset.range L).filter (· < a), (1 / 2 : ℝ) ^ (a + 1)
            ≤ ∑ _ℓ ∈ Finset.range a, (1 / 2 : ℝ) ^ (a + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_flt fun _ _ _ ↦ by positivity
          _ = (a : ℝ) * (1 / 2 : ℝ) ^ (a + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (Finset.sum_le_sum hinner).trans (sum_range_mul_half_pow_le L)
    calc
      |I L - S L ^ 2|
        ≤ ∑ a ∈ Finset.range L,
            |∑ ℓ ∈ Finset.range L, (μ.real (F a ∩ F ℓ) - μ.real (F a) * μ.real (F ℓ))| := by
          rw [hdiff_eq]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range L,
            ∑ ℓ ∈ Finset.range L, |μ.real (F a ∩ F ℓ) - μ.real (F a) * μ.real (F ℓ)| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L,
            ((if a = ℓ then (1 : ℝ) else 0) +
              (if a < ℓ then (1 / 2 : ℝ) ^ (ℓ + 1) else 0) +
              (if ℓ < a then (1 / 2 : ℝ) ^ (a + 1) else 0)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun ℓ _ ↦ hterm a ℓ
      _ = (∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, (if a = ℓ then (1 : ℝ) else 0)) +
            (∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L,
              (if a < ℓ then (1 / 2 : ℝ) ^ (ℓ + 1) else 0)) +
            (∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L,
              (if ℓ < a then (1 / 2 : ℝ) ^ (a + 1) else 0)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (L : ℝ) + 2 + 2 := add_le_add (add_le_add hsum1.le hsum2) hsum3
      _ = (L : ℝ) + 4 := by ring
  have hI_ratio : Filter.Tendsto (fun L : ℕ ↦ I L / S L ^ 2) Filter.atTop (nhds 1) := by
    have hlow_top : Filter.Tendsto (fun L : ℕ ↦ c * (L : ℝ) - 1) Filter.atTop Filter.atTop :=
      ((tendsto_const_nhds (x := c)).pos_mul_atTop hc tendsto_natCast_atTop_atTop).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
    have hmaj_lim : Filter.Tendsto
        (fun L : ℕ ↦ ((L : ℝ) + 4) / (c * (L : ℝ) - 1) ^ 2) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hinv2 : Filter.Tendsto (fun L : ℕ ↦ (4 : ℝ) / (L : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        have hraw := (tendsto_const_nhds (x := (4 : ℝ))).mul
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2)
        rw [zero_pow (by norm_num), mul_zero] at hraw
        exact hraw.congr fun L ↦ by simp [div_eq_mul_inv]
      have hnum : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) / (L : ℝ) + 4 / (L : ℝ) ^ 2)
          Filter.atTop (nhds 0) := by
        simpa only [add_zero] using hinv.add hinv2
      have hden : Filter.Tendsto (fun L : ℕ ↦ (c - (1 : ℝ) / (L : ℝ)) ^ 2)
          Filter.atTop (nhds (c ^ 2)) := by
        simpa only [sub_zero] using ((tendsto_const_nhds (x := c)).sub hinv).pow 2
      have hquot : Filter.Tendsto
          (fun L : ℕ ↦ ((1 : ℝ) / (L : ℝ) + 4 / (L : ℝ) ^ 2) / (c - (1 : ℝ) / (L : ℝ)) ^ 2)
          Filter.atTop (nhds 0) := by
        have hraw := hnum.div hden (pow_ne_zero 2 hc.ne')
        rw [zero_div] at hraw
        exact hraw.congr fun _ ↦ rfl
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hL0]
    have hdiff_abs : Filter.Tendsto (fun L : ℕ ↦ |I L / S L ^ 2 - 1|) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_lim
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [hlow_top.eventually_gt_atTop 0] with L hL
      have hSL_pos : 0 < S L := lt_of_lt_of_le hL (hS_bounds L).1
      have hsq_le : (c * (L : ℝ) - 1) ^ 2 ≤ S L ^ 2 :=
        pow_le_pow_left₀ hL.le (hS_bounds L).1 2
      rw [show I L / S L ^ 2 - 1 = (I L - S L ^ 2) / S L ^ 2 by field_simp [hSL_pos.ne'],
        abs_div, abs_of_pos (sq_pos_of_pos hSL_pos)]
      calc
        |I L - S L ^ 2| / S L ^ 2 ≤ ((L : ℝ) + 4) / S L ^ 2 :=
          div_le_div_of_nonneg_right (hIS_diff L) (sq_nonneg _)
        _ ≤ ((L : ℝ) + 4) / (c * (L : ℝ) - 1) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL) hsq_le
    have hadd := (tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using hdiff_abs)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    exact hadd.congr fun L ↦ by ring
  have hF_lim : μ (Filter.limsup F Filter.atTop) = 1 :=
    measure_limsup_eq_one_of_secondMoment_range hF_meas hS_top hI_ratio
  have hlim_sub : Filter.limsup F Filter.atTop ⊆ Filter.limsup E Filter.atTop := by
    intro ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω ⊢
    intro K
    obtain ⟨ℓ, hℓK, hmem⟩ := hω K
    exact ⟨sub ℓ, hℓK.trans (hsub_mono.id_le ℓ), hmem⟩
  exact le_antisymm prob_le_one (hF_lim ▸ measure_mono hlim_sub)

/-- For any radius sequence `r : ℕ → ℝ`, `Filter.limsup (fun j ↦ shrinkingTarget α b (N j) (r j))`
is Borel measurable. -/
theorem measurableSet_limsup_shrinkingTarget {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (N : ℕ → ℕ) (r : ℕ → ℝ) :
    MeasurableSet (Filter.limsup (fun j : ℕ ↦ shrinkingTarget α b (N j) (r j)) Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_shrinkingTarget α b (N j) (r j)

/-- For any radius sequence `r : ℕ → ℝ`, `Filter.limsup (fun j ↦ shrinkingTarget α b (N j) (r j))`
is contained in `unitCube d`. -/
lemma limsup_shrinkingTarget_subset_unitCube {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ)
    (N : ℕ → ℕ) (r : ℕ → ℝ) :
    Filter.limsup (fun j : ℕ ↦ shrinkingTarget α b (N j) (r j)) Filter.atTop ⊆ unitCube d := by
  intro y hy
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hy
  obtain ⟨j, _, hj⟩ := hy 0
  exact shrinkingTarget_subset_unitCube _ _ _ _ hj

/-- **Full-measure limsup lemma** (`ℝ≥0∞`-measure form): for `2 ≤ d`, `α` non-resonant modulo
`ℤ^d` with good scale sequence `N`, `b : Fin d → ℤ`, and `0 < τ < c₀ / 8`, the limsup target
set has full Lebesgue measure `1`. -/
theorem volume_limsup_shrinkingTarget_eq_one {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    volume (Filter.limsup
      (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop) = 1 := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, volume_unitCube]⟩
  let E : ℕ → Set (Fin d → ℝ) := fun j ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))
  have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦ measurableSet_shrinkingTarget _ _ _ _
  have hE_sub : ∀ j : ℕ, E j ⊆ unitCube d := fun j ↦ shrinkingTarget_subset_unitCube _ _ _ _
  have hμ_eq : ∀ s : Set (Fin d → ℝ), s ⊆ unitCube d → μ.real s = volume.real s := by
    intro s hs
    simp only [Measure.real, μ, Measure.restrict_apply' (measurableSet_unitCube d),
      Set.inter_eq_left.mpr hs]
  have hlim : Filter.Tendsto (fun j : ℕ ↦ μ.real (E j)) Filter.atTop
      (nhds (deltaConst d * (2 * τ) ^ d)) := by
    refine (tendsto_volume_real_shrinkingTarget hd hres hG b hτ0 hτ1).congr fun j ↦ ?_
    exact (hμ_eq (E j) (hE_sub j)).symm
  have hquasi : ∀ i : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j))
      Filter.atTop (nhds 0) := by
    intro i
    refine (tendsto_volume_real_shrinkingTarget_inter_sub_mul hd hres hG b hτ0 hτ1 i).congr
      fun j ↦ ?_
    rw [hμ_eq (E i ∩ E j) (Set.inter_subset_left.trans (hE_sub i)),
      hμ_eq (E i) (hE_sub i), hμ_eq (E j) (hE_sub j)]
  have hc : 0 < deltaConst d * (2 * τ) ^ d :=
    mul_pos (deltaConst_pos (by omega : 1 ≤ d)) (pow_pos (by positivity) d)
  have hμ_one : μ (Filter.limsup E Filter.atTop) = 1 :=
    @measure_limsup_eq_one_of_quasi_independent _ _ μ hprob E hE_meas _ hc hlim hquasi
  have hsub_lim : Filter.limsup E Filter.atTop ⊆ unitCube d :=
    limsup_shrinkingTarget_subset_unitCube _ _ _ _
  simpa only [μ, Measure.restrict_apply' (measurableSet_unitCube d),
    Set.inter_eq_left.mpr hsub_lim] using hμ_one

/-- Specialization of `volume_limsup_shrinkingTarget_eq_one` to non-singular frequencies
`α ∈ NonSingularFreq d`. -/
theorem volume_limsup_shrinkingTarget_eq_one_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    volume (Filter.limsup
      (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop) = 1 :=
  volume_limsup_shrinkingTarget_eq_one hd (isNonResonantModZ_of_mem_nonSingularFreq hα)
    hG b hτ0 hτ1

/-- **Full-measure limsup lemma** (`ℝ`-measure form). -/
theorem volume_real_limsup_shrinkingTarget_eq_one {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    volume.real (Filter.limsup
      (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop) = 1 := by
  rw [Measure.real, volume_limsup_shrinkingTarget_eq_one hd hres hG b hτ0 hτ1, ENNReal.toReal_one]

/-- Specialization of `volume_real_limsup_shrinkingTarget_eq_one` to non-singular frequencies
`α ∈ NonSingularFreq d`. -/
theorem volume_real_limsup_shrinkingTarget_eq_one_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    volume.real (Filter.limsup
      (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop) = 1 :=
  volume_real_limsup_shrinkingTarget_eq_one hd (isNonResonantModZ_of_mem_nonSingularFreq hα)
    hG b hτ0 hτ1

/-- The complement in `unitCube d` of the limsup target set has Lebesgue measure `0`. -/
theorem volume_unitCube_sdiff_limsup_shrinkingTarget_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    volume (unitCube d \ Filter.limsup
      (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop) = 0 := by
  let L : Set (Fin d → ℝ) :=
    Filter.limsup (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop
  have hL_meas : MeasurableSet L := measurableSet_limsup_shrinkingTarget _ _ _ _
  have hL_sub : L ⊆ unitCube d := limsup_shrinkingTarget_subset_unitCube _ _ _ _
  have hL_vol : volume L = 1 := volume_limsup_shrinkingTarget_eq_one hd hres hG b hτ0 hτ1
  have hL_ne_top : volume L ≠ ⊤ := by rw [hL_vol]; exact ENNReal.one_ne_top
  rw [measure_sdiff hL_sub hL_meas.nullMeasurableSet hL_ne_top, volume_unitCube, hL_vol, tsub_self]

/-- Almost every point `η ∈ unitCube d` belongs to the limsup target set. -/
theorem ae_mem_limsup_shrinkingTarget_unitCube {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hres : UnitAddTorus.IsNonResonantModZ α) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    ∀ᵐ η ∂(volume.restrict (unitCube d)),
      η ∈ Filter.limsup
        (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop := by
  let L : Set (Fin d → ℝ) :=
    Filter.limsup (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop
  have hnull : (volume.restrict (unitCube d)) {η | η ∉ L} = 0 := by
    rw [Measure.restrict_apply' (measurableSet_unitCube d)]
    have hset : {η | η ∉ L} ∩ unitCube d = unitCube d \ L := by
      ext η
      simp [and_comm]
    rw [hset]
    exact volume_unitCube_sdiff_limsup_shrinkingTarget_eq_zero hd hres hG b hτ0 hτ1
  exact ae_iff.mpr hnull

/-- Specialization of `ae_mem_limsup_shrinkingTarget_unitCube` to non-singular frequencies
`α ∈ NonSingularFreq d`. -/
theorem ae_mem_limsup_shrinkingTarget_unitCube_of_mem_nonSingularFreq {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (b : Fin d → ℤ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < c₀ / 8) :
    ∀ᵐ η ∂(volume.restrict (unitCube d)),
      η ∈ Filter.limsup
        (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d τ (N j))) Filter.atTop :=
  ae_mem_limsup_shrinkingTarget_unitCube hd (isNonResonantModZ_of_mem_nonSingularFreq hα)
    hG b hτ0 hτ1

end FullLimsup

end Papers.arxiv_2606_04371
