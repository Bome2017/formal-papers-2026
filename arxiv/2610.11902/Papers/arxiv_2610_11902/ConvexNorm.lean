module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.DiskSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

/-!
# Weight Normalization and Convexity Preservation for `arXiv:2610.11902` (Section 2.2 & 2.4)

Formalizes weight normalization in both the general and log-convex settings from Sections 2.2
and 2.4 of Gerhard Schindl, *The differentiation and integration operator on weighted spaces of
analytic functions in the weight sequence setting* (`arXiv:2610.11902`):
piecewise affine normalization of entire and disk weights, the equivalence
between superlinear growth and diverging slopes (`\eqref{auxlemmaequ}` ↔ `\eqref{auxlemmaequvar}`),
convex normalization at zero, failure without superlinear growth, and
log-convex weight normalization with weight equivalence (`\label{normconvexrem}`,
`\eqref{normalizedweightrel}`).

## Main declarations

* `exists_entireWeight_cutoff`, `normalizeEntireWeight`, `normalizeEntireWeight_spec`,
  `weightEquiv_normalizeEntireWeight`
* `exists_diskWeight_cutoff`, `normalizeDiskWeight`, `normalizeDiskWeight_spec`,
  `diskWeightEquiv_normalizeDiskWeight`
* `weightEquiv_of_eq_on_Ici`, `weightEquiv_iff_two_sided`, `diskWeightEquiv_of_eq_on_Ico`
* `tendsto_div_id_iff_tendsto_slope`, `normalizeConvexAtZero`, `normalizeConvexAtZero_spec`,
  `not_convexOn_of_const_pos`
* `tendsto_phiOfWeight_div_atTop`, `exists_root_phiOfWeight`, `normalizeLogConvexPhi`,
  `normalizeLogConvexEntireWeight`, `normalizeLogConvexEntireWeight_spec`

## Source correspondence

* `\label{normrem}` (affine normalization for entire and disk weights)
* `\label{normconvexrem}`, `\eqref{normalizedweightrel}` (log-convex normalization and equivalence)
* `\label{auxlemma}`, `\eqref{auxlemmaequ}`, `\eqref{auxlemmaequvar}` (convex normalization at `0`)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Set Topology

/-! ### Section 1: Equivalence of Eventually Coinciding Weights (`\eqref{normalizedweightrel}`) -/

private lemma weightPreceq_of_eq_on_Ici {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) {r₀ : ℝ} (heq : ∀ t ≥ r₀, v₂ t = v₁ t) :
    WeightPreceq v₁ v₂ := by
  rw [weightPreceq_iff]
  have hcont : ContinuousOn (fun t ↦ v₂ t / v₁ t) (Set.Icc 0 r₀) :=
    (hv₂.continuousOn.mono Set.Icc_subset_Ici_self).div
      (hv₁.continuousOn.mono Set.Icc_subset_Ici_self) fun t ht ↦ hv₁.ne_zero ht.1
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max M 1, le_max_right M 1, fun t ht ↦ ?_⟩
  rcases le_or_gt t r₀ with htr | htr
  · exact (div_le_iff₀ (hv₁.pos ht)).mp ((hM ⟨t, ⟨ht, htr⟩, rfl⟩).trans (le_max_left M 1))
  · rw [heq t htr.le]; exact le_mul_of_one_le_left (hv₁.nonneg ht) (le_max_right M 1)

/-- Two entire weights that coincide for all sufficiently large radii are weight-equivalent
(`\eqref{normalizedweightrel}`). -/
theorem weightEquiv_of_eq_on_Ici {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) {r₀ : ℝ} (heq : ∀ t ≥ r₀, v₂ t = v₁ t) :
    WeightEquiv v₁ v₂ :=
  (weightEquiv_iff _ _).mpr
    ⟨weightPreceq_of_eq_on_Ici hv₁ hv₂ heq,
      weightPreceq_of_eq_on_Ici hv₂ hv₁ fun t ht ↦ (heq t ht).symm⟩

/-- `\eqref{normalizedweightrel}`: for nonnegative functions on `[0, ∞)`, `WeightEquiv v₁ v₂` is
equivalent to the two-sided bound `∃ C ≥ 1, ∀ t ≥ 0, C⁻¹ * v₁ t ≤ v₂ t ∧ v₂ t ≤ C * v₁ t`. -/
theorem weightEquiv_iff_two_sided {v₁ v₂ : ℝ → ℝ} (hv₁ : ∀ t ≥ (0 : ℝ), 0 ≤ v₁ t)
    (hv₂ : ∀ t ≥ (0 : ℝ), 0 ≤ v₂ t) :
    WeightEquiv v₁ v₂ ↔
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), C⁻¹ * v₁ t ≤ v₂ t ∧ v₂ t ≤ C * v₁ t := by
  rw [weightEquiv_iff, weightPreceq_iff, weightPreceq_iff]
  constructor
  · rintro ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have hCpos : 0 < max C₁ C₂ := lt_of_lt_of_le zero_lt_one (le_max_of_le_left hC₁)
      rw [inv_mul_le_iff₀ hCpos]
      exact (h2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (hv₂ t ht))
    · exact (h1 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (hv₁ t ht))
  · rintro ⟨C, hC, h⟩
    refine ⟨⟨C, hC, fun t ht ↦ (h t ht).2⟩, ⟨C, hC, fun t ht ↦ ?_⟩⟩
    exact (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hC)).mp (h t ht).1

private lemma diskWeightPreceq_of_eq_on_Ico {v₁ v₂ : ℝ → ℝ} (hv₁ : IsDiskWeight v₁)
    (hv₂ : IsDiskWeight v₂) {r₀ : ℝ} (hr₀ : r₀ < 1)
    (heq : ∀ t ∈ Set.Ico r₀ 1, v₂ t = v₁ t) : DiskWeightPreceq v₁ v₂ := by
  rw [diskWeightPreceq_iff]
  have hsub : Set.Icc (0 : ℝ) r₀ ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hr₀⟩
  have hcont : ContinuousOn (fun t ↦ v₂ t / v₁ t) (Set.Icc 0 r₀) :=
    (hv₂.continuousOn.mono hsub).div (hv₁.continuousOn.mono hsub) fun t ht ↦
      hv₁.ne_zero (hsub ht)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max M 1, le_max_right M 1, fun t ht ↦ ?_⟩
  rcases le_or_gt t r₀ with htr | htr
  · exact (div_le_iff₀ (hv₁.pos ht)).mp ((hM ⟨t, ⟨ht.1, htr⟩, rfl⟩).trans (le_max_left M 1))
  · rw [heq t ⟨htr.le, ht.2⟩]; exact le_mul_of_one_le_left (hv₁.nonneg ht) (le_max_right M 1)

/-- Two disk weights that coincide near `1` are weight-equivalent on `[0, 1)`. -/
theorem diskWeightEquiv_of_eq_on_Ico {v₁ v₂ : ℝ → ℝ} (hv₁ : IsDiskWeight v₁)
    (hv₂ : IsDiskWeight v₂) {r₀ : ℝ} (hr₀ : r₀ < 1)
    (heq : ∀ t ∈ Set.Ico r₀ 1, v₂ t = v₁ t) : DiskWeightEquiv v₁ v₂ :=
  (diskWeightEquiv_iff _ _).mpr
    ⟨diskWeightPreceq_of_eq_on_Ico hv₁ hv₂ hr₀ heq,
      diskWeightPreceq_of_eq_on_Ico hv₂ hv₁ hr₀ fun t ht ↦ (heq t ht).symm⟩

/-! ### Section 2: Piecewise Affine Normalization -/

/-- Existence of a cutoff `r₀ ≥ 2` past which an entire weight stays below `min 1 (v 0)`. -/
theorem exists_entireWeight_cutoff (v : ℝ → ℝ) (hv : IsEntireWeight v) :
    ∃ r₀ : ℝ, 2 ≤ r₀ ∧ ∀ t ≥ r₀, v t < min 1 (v 0) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (hv.tendsto_zero.eventually (Iio_mem_nhds (lt_min zero_lt_one (hv.pos le_rfl))))
  exact ⟨max t₀ 2, le_max_right t₀ 2, fun t ht ↦ ht₀ t ((le_max_left t₀ 2).trans ht)⟩

/-- Explicit piecewise affine normalization of an entire weight `v` (`vⁿ(t) = 1` on `[0, 1]`,
`vⁿ(t) = v(t)` for large `t`). -/
def normalizeEntireWeight (v : ℝ → ℝ) (hv : IsEntireWeight v) : ℝ → ℝ :=
  let r₀ : ℝ := Classical.choose (exists_entireWeight_cutoff v hv)
  fun t ↦
    if t ≤ 1 then 1
    else if r₀ ≤ t then v t
    else ((v r₀ - 1) / (r₀ - 1)) * t + (r₀ - v r₀) / (r₀ - 1)

/-- `normalizeEntireWeight v hv` is a normalized entire weight agreeing with `v` for large `t`. -/
theorem normalizeEntireWeight_spec (v : ℝ → ℝ) (hv : IsEntireWeight v) :
    IsNormalizedEntireWeight (normalizeEntireWeight v hv) ∧
      ∃ r₀ ≥ (1 : ℝ), ∀ t ≥ r₀, normalizeEntireWeight v hv t = v t := by
  let r₀ : ℝ := Classical.choose (exists_entireWeight_cutoff v hv)
  have hr₀_spec := Classical.choose_spec (exists_entireWeight_cutoff v hv)
  have hr₀1 : 1 < r₀ := by linarith [hr₀_spec.1]
  have hvr₀1 : v r₀ < 1 := lt_of_lt_of_le (hr₀_spec.2 r₀ le_rfl) (min_le_left _ _)
  have hden : 0 < r₀ - 1 := sub_pos.mpr hr₀1
  let vn := normalizeEntireWeight v hv
  have h_le1 : ∀ t ≤ 1, vn t = 1 := fun t _ ↦ by
    dsimp only [vn, normalizeEntireWeight]; split_ifs; rfl
  have h_ger₀ : ∀ t ≥ r₀, vn t = v t := fun t _ ↦ by
    dsimp only [vn, normalizeEntireWeight]; split_ifs <;> first | rfl | linarith
  have h_mid : ∀ t, 1 < t → t < r₀ →
      vn t = ((v r₀ - 1) / (r₀ - 1)) * t + (r₀ - v r₀) / (r₀ - 1) := fun t ht1 htr₀ ↦ by
    dsimp only [vn, normalizeEntireWeight]
    split_ifs with h1 h2
    · exact absurd h1 (not_le.mpr ht1)
    · exact absurd h2 (not_le.mpr htr₀)
    · rfl
  have hlin_1 : ((v r₀ - 1) / (r₀ - 1)) * 1 + (r₀ - v r₀) / (r₀ - 1) = 1 := by
    field_simp [hden.ne']; ring
  have hlin_r₀ : ((v r₀ - 1) / (r₀ - 1)) * r₀ + (r₀ - v r₀) / (r₀ - 1) = v r₀ := by
    field_simp [hden.ne']; ring
  have hslope : (v r₀ - 1) / (r₀ - 1) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hvr₀1) hden
  have hlin_gt : ∀ t ≤ r₀, v r₀ ≤ ((v r₀ - 1) / (r₀ - 1)) * t + (r₀ - v r₀) / (r₀ - 1) :=
    fun t ht ↦ by linarith [mul_le_mul_of_nonpos_left ht hslope.le, hlin_r₀]
  have hlin_le1 : ∀ t, 1 ≤ t → ((v r₀ - 1) / (r₀ - 1)) * t + (r₀ - v r₀) / (r₀ - 1) ≤ 1 :=
    fun t ht ↦ by linarith [mul_le_mul_of_nonpos_left ht hslope.le, hlin_1]
  have hval_Icc : ∀ t ∈ Set.Icc (1 : ℝ) r₀,
      vn t = ((v r₀ - 1) / (r₀ - 1)) * t + (r₀ - v r₀) / (r₀ - 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · rw [h_le1 1 le_rfl, hlin_1]
    · rcases eq_or_lt_of_le ht.2 with rfl | htr₀
      · rw [h_ger₀ r₀ le_rfl, hlin_r₀]
      · exact h_mid t ht1 htr₀
  have hpos : ∀ t, 0 ≤ t → 0 < vn t := fun t _ ↦ by
    rcases le_or_gt t 1 with h1 | h1
    · rw [h_le1 t h1]; exact zero_lt_one
    · rcases le_or_gt r₀ t with hr | hr
      · rw [h_ger₀ t hr]; exact hv.pos (by linarith)
      · rw [h_mid t h1 hr]; exact lt_of_lt_of_le (hv.pos (by linarith)) (hlin_gt t hr.le)
  have hanti : AntitoneOn vn (Set.Ici 0) := by
    have hIcc : AntitoneOn vn (Set.Icc 1 r₀) := fun a ha b hb hab ↦ by
      rw [hval_Icc a ha, hval_Icc b hb]; linarith [mul_le_mul_of_nonpos_left hab hslope.le]
    intro a (ha : (0 : ℝ) ≤ a) b (hb : (0 : ℝ) ≤ b) hab
    rcases le_or_gt a 1 with ha1 | ha1
    · rw [h_le1 a ha1]
      rcases le_or_gt b 1 with hb1 | hb1
      · rw [h_le1 b hb1]
      · rcases le_or_gt r₀ b with hbr | hbr
        · rw [h_ger₀ b hbr]
          exact (hv.antitoneOn (show (0 : ℝ) ≤ r₀ by linarith) hb hbr).trans hvr₀1.le
        · rw [h_mid b hb1 hbr]; exact hlin_le1 b hb1.le
    · rcases le_or_gt r₀ a with har | har
      · rw [h_ger₀ a har, h_ger₀ b (har.trans hab)]; exact hv.antitoneOn ha hb hab
      · rcases le_or_gt r₀ b with hbr | hbr
        · have h1 := hIcc ⟨ha1.le, har.le⟩ ⟨hr₀1.le, le_rfl⟩ har.le
          have h2 : v b ≤ v r₀ := hv.antitoneOn (show (0 : ℝ) ≤ r₀ by linarith) hb hbr
          rw [h_ger₀ b hbr]; rw [h_ger₀ r₀ le_rfl] at h1; exact h2.trans h1
        · exact hIcc ⟨ha1.le, har.le⟩ ⟨le_of_lt (ha1.trans_le hab), hbr.le⟩ hab
  have hcont : ContinuousOn vn (Set.Ici 0) := by
    have hjoin : ∀ {a b : ℝ}, a ≤ b → Set.Ici a = Set.Icc a b ∪ Set.Ici b := fun {a b} hab ↦ by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      exact ⟨fun hx ↦ (le_or_gt x b).imp (fun h ↦ ⟨hx, h⟩) le_of_lt,
        fun h ↦ h.elim And.left hab.trans⟩
    have hcont1 : ContinuousOn vn (Set.Icc 0 1) :=
      (continuousOn_const (c := (1 : ℝ))).congr fun t ht ↦ h_le1 t ht.2
    have hcont2 : ContinuousOn vn (Set.Icc 1 r₀) :=
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const).congr fun t ht ↦
        hval_Icc t ht
    have hcont3 : ContinuousOn vn (Set.Ici r₀) :=
      (hv.continuousOn.mono (Set.Ici_subset_Ici.mpr (by linarith))).congr fun t ht ↦ h_ger₀ t ht
    have h23 : ContinuousOn vn (Set.Ici 1) := by
      rw [hjoin hr₀1.le]; exact hcont2.union_of_isClosed hcont3 isClosed_Icc isClosed_Ici
    rw [hjoin zero_le_one]; exact hcont1.union_of_isClosed h23 isClosed_Icc isClosed_Ici
  have hrapid : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * vn t) atTop (𝓝 0) := fun k ↦
    (hv.rapidlyDecreasing k).congr' (eventually_atTop.mpr ⟨r₀, fun t ht ↦ by simp [h_ger₀ t ht]⟩)
  exact ⟨(isNormalizedEntireWeight_iff _).mpr
      ⟨(isEntireWeight_iff _).mpr ⟨hpos, hcont, hanti, hrapid⟩, fun t ht ↦ h_le1 t ht.2⟩,
    r₀, by linarith, h_ger₀⟩

/-- Any entire weight is equivalent to `normalizeEntireWeight v hv`
(`\eqref{normalizedweightrel}`). -/
theorem weightEquiv_normalizeEntireWeight (v : ℝ → ℝ) (hv : IsEntireWeight v) :
    WeightEquiv v (normalizeEntireWeight v hv) := by
  obtain ⟨hvn, r₀, _, heq⟩ := normalizeEntireWeight_spec v hv
  exact weightEquiv_of_eq_on_Ici hv hvn.isEntireWeight heq

/-- A cutoff `r₀ ∈ (0, 1)` past which a radial disk weight `v` stays below `min 1 (v 0)`. -/
theorem exists_diskWeight_cutoff (v : ℝ → ℝ) (hv : IsDiskWeight v) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ico r₀ 1, v t < min 1 (v 0) := by
  have hm : 0 < min 1 (v 0) := lt_min zero_lt_one (hv.pos (left_mem_Ico.mpr zero_lt_one))
  obtain ⟨r₀, hr₀1, hr₀v⟩ := hv.exists_radius_lt hm
  let r₁ := max r₀ (1 / 2)
  have hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, max_lt hr₀1 (by norm_num)⟩
  refine ⟨r₁, hr₁_mem, fun t ht ↦ ?_⟩
  have hbd := hr₀v (t : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hr₁_mem.1.le.trans ht.1)]
    exact ht.2) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr₁_mem.1.le.trans ht.1)]
    exact (le_max_left _ _).trans ht.1)
  simpa [Complex.norm_real, Real.norm_of_nonneg (hr₁_mem.1.le.trans ht.1)] using hbd

/-- Explicit piecewise affine normalization of a disk weight `v` (`vⁿ(0) = 1`, `vⁿ(t) = v(t)` near
`1`). -/
def normalizeDiskWeight (v : ℝ → ℝ) (hv : IsDiskWeight v) : ℝ → ℝ :=
  let r₀ : ℝ := Classical.choose (exists_diskWeight_cutoff v hv)
  fun t ↦
    if t ≤ 0 then 1
    else if r₀ ≤ t then v t
    else ((v r₀ - 1) / r₀) * t + 1

/-- `normalizeDiskWeight v hv` is a normalized disk weight agreeing with `v` near `1`. -/
theorem normalizeDiskWeight_spec (v : ℝ → ℝ) (hv : IsDiskWeight v) :
    IsNormalizedDiskWeight (normalizeDiskWeight v hv) ∧
      ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ico r₀ 1, normalizeDiskWeight v hv t = v t := by
  let r₀ : ℝ := Classical.choose (exists_diskWeight_cutoff v hv)
  have hr₀_spec := Classical.choose_spec (exists_diskWeight_cutoff v hv)
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := hr₀_spec.1
  have hr₀_pos : 0 < r₀ := hr₀_mem.1
  have hr₀_lt1 : r₀ < 1 := hr₀_mem.2
  have hvr₀1 : v r₀ < 1 :=
    lt_of_lt_of_le (hr₀_spec.2 r₀ ⟨le_rfl, hr₀_lt1⟩) (min_le_left _ _)
  have hslope : (v r₀ - 1) / r₀ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hvr₀1) hr₀_pos
  let vn := normalizeDiskWeight v hv
  have h_le0 : ∀ t ≤ 0, vn t = 1 := fun t _ ↦ by
    dsimp only [vn, normalizeDiskWeight]; split_ifs; rfl
  have h_ger₀ : ∀ t ≥ r₀, vn t = v t := fun t _ ↦ by
    dsimp only [vn, normalizeDiskWeight]; split_ifs <;> first | rfl | linarith
  have h_mid : ∀ t, 0 < t → t < r₀ → vn t = ((v r₀ - 1) / r₀) * t + 1 := fun t ht0 htr₀ ↦ by
    dsimp only [vn, normalizeDiskWeight]
    split_ifs with h1 h2
    · exact absurd h1 (not_le.mpr ht0)
    · exact absurd h2 (not_le.mpr htr₀)
    · rfl
  have hlin_r₀ : ((v r₀ - 1) / r₀) * r₀ + 1 = v r₀ := by rw [div_mul_cancel₀ _ hr₀_pos.ne']; ring
  have hval_Icc : ∀ t ∈ Set.Icc (0 : ℝ) r₀, vn t = ((v r₀ - 1) / r₀) * t + 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [h_le0 0 le_rfl]; ring
    · rcases eq_or_lt_of_le ht.2 with rfl | htr₀
      · rw [h_ger₀ r₀ le_rfl, hlin_r₀]
      · exact h_mid t ht0 htr₀
  have hpos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < vn t := fun t ht ↦ by
    rcases le_or_gt r₀ t with hr | hr
    · rw [h_ger₀ t hr]; exact hv.pos ht
    · rw [hval_Icc t ⟨ht.1, hr.le⟩]
      have hvr₀_pos : 0 < v r₀ := hv.pos ⟨hr₀_pos.le, hr₀_lt1⟩
      linarith [mul_le_mul_of_nonpos_left hr.le hslope.le, hlin_r₀]
  have hanti : AntitoneOn vn (Set.Ico (0 : ℝ) 1) := by
    have hIcc : AntitoneOn vn (Set.Icc 0 r₀) := fun a ha b hb hab ↦ by
      rw [hval_Icc a ha, hval_Icc b hb]; linarith [mul_le_mul_of_nonpos_left hab hslope.le]
    intro a ha b hb hab
    rcases le_or_gt r₀ a with har | har
    · rw [h_ger₀ a har, h_ger₀ b (har.trans hab)]; exact hv.antitoneOn ha hb hab
    · rcases le_or_gt r₀ b with hbr | hbr
      · have h1 := hIcc ⟨ha.1, har.le⟩ ⟨hr₀_pos.le, le_rfl⟩ har.le
        have h2 : v b ≤ v r₀ := hv.antitoneOn ⟨hr₀_pos.le, hr₀_lt1⟩ hb hbr
        rw [h_ger₀ b hbr]; rw [h_ger₀ r₀ le_rfl] at h1; exact h2.trans h1
      · exact hIcc ⟨ha.1, har.le⟩ ⟨hb.1, hbr.le⟩ hab
  have hcont : ContinuousOn vn (Set.Ico (0 : ℝ) 1) := by
    have hlin_c : Continuous fun s : ℝ ↦ ((v r₀ - 1) / r₀) * s + 1 :=
      (continuous_const.mul continuous_id).add continuous_const
    intro t ht
    rcases lt_trichotomy t r₀ with hlt | rfl | hgt
    · have hev : vn =ᶠ[𝓝[Set.Ico 0 1] t] fun s ↦ ((v r₀ - 1) / r₀) * s + 1 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs2
        exact hval_Icc s ⟨hs2.1, le_of_lt hs1⟩
      exact hlin_c.continuousWithinAt.congr_of_eventuallyEq hev (hval_Icc t ⟨ht.1, hlt.le⟩)
    · rw [continuousWithinAt_iff_continuous_left_right]
      refine ⟨?_, ?_⟩
      · have hsub : 𝓝[Set.Iic r₀] r₀ ≤ 𝓝[Set.Icc 0 r₀] r₀ := by
          rw [nhdsWithin_le_iff, mem_nhdsWithin]
          exact ⟨Set.Ioi 0, isOpen_Ioi, hr₀_pos, fun s ⟨hs1, hs2⟩ ↦ ⟨le_of_lt hs1, hs2⟩⟩
        exact ((hlin_c.continuousOn.congr fun s hs ↦ hval_Icc s hs) r₀
          ⟨hr₀_pos.le, le_rfl⟩ |>.mono_left hsub).mono_left (nhdsWithin_mono r₀ fun s hs ↦ hs.2)
      · have hev : vn =ᶠ[𝓝[Set.Ici r₀] r₀] v := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : r₀ ≤ s); exact h_ger₀ s hs
        have hv_right : ContinuousWithinAt v (Set.Ici r₀) r₀ := by
          refine (hv.continuousOn r₀ ⟨hr₀_pos.le, hr₀_lt1⟩).mono_left ?_
          rw [nhdsWithin_le_iff, mem_nhdsWithin]
          exact ⟨Set.Iio 1, isOpen_Iio, hr₀_lt1, fun s ⟨hs1, hs2⟩ ↦ ⟨hr₀_pos.le.trans hs2, hs1⟩⟩
        exact (hv_right.congr_of_eventuallyEq hev (h_ger₀ r₀ le_rfl)).mono_left
          (nhdsWithin_mono r₀ fun s hs ↦ hs.2)
    · have hev : vn =ᶠ[𝓝[Set.Ico 0 1] t] v := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s (hs : r₀ < s)
        exact h_ger₀ s hs.le
      exact (hv.continuousOn t ht).congr_of_eventuallyEq hev (h_ger₀ t hgt.le)
  have htend : Tendsto vn (𝓝[<] 1) (𝓝 0) :=
    hv.tendsto_zero.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hr₀_lt1] with t ht; exact (h_ger₀ t ht.1.le).symm)
  exact ⟨(isNormalizedDiskWeight_iff _).mpr
      ⟨(isDiskWeight_iff _).mpr ⟨hpos, hcont, hanti, htend⟩, h_le0 0 le_rfl⟩,
    r₀, hr₀_mem, fun t ht ↦ h_ger₀ t ht.1⟩

/-- Any disk weight is equivalent to `normalizeDiskWeight v hv` on `[0, 1)`. -/
theorem diskWeightEquiv_normalizeDiskWeight (v : ℝ → ℝ) (hv : IsDiskWeight v) :
    DiskWeightEquiv v (normalizeDiskWeight v hv) := by
  obtain ⟨hvn, r₀, hr₀, heq⟩ := normalizeDiskWeight_spec v hv
  exact diskWeightEquiv_of_eq_on_Ico hv hvn.1 hr₀.2 heq

/-! ### Section 3: Convex Normalization at Zero -/

/-- `\eqref{auxlemmaequ}` ↔ `\eqref{auxlemmaequvar}`: for any `f : ℝ → ℝ`, `f t / t → +∞` as
`t → +∞` if and only if the secant slope `(f y - f x) / (y - x) → +∞` as `y → +∞` for every
`x : ℝ`. -/
theorem tendsto_div_id_iff_tendsto_slope (f : ℝ → ℝ) :
    Tendsto (fun t ↦ f t / t) atTop atTop ↔
      ∀ x : ℝ, Tendsto (fun y ↦ (f y - f x) / (y - x)) atTop atTop := by
  constructor
  · intro hf x
    rw [tendsto_atTop_atTop] at hf ⊢
    intro B
    let C : ℝ := max (3 * (B + 1) / 2) 0
    obtain ⟨R, hR⟩ := hf C
    refine ⟨max (max R (2 * |x| + 1)) (x + |f x| + 1), fun y hy ↦ ?_⟩
    have hyR : R ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
    have hyx2 : 2 * |x| + 1 ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
    have hyfx : x + |f x| + 1 ≤ y := (le_max_right _ _).trans hy
    have hy_pos : 0 < y := by linarith [abs_nonneg x]
    have hyx_pos : 0 < y - x := by linarith [abs_nonneg (f x)]
    have hy_lt : 2 * (y - x) ≤ 3 * y := by linarith [neg_le_abs x]
    have hratio : (2 / 3 : ℝ) ≤ y / (y - x) := (le_div_iff₀ hyx_pos).mpr (by linarith)
    have hfx_le : f x / (y - x) ≤ 1 := (div_le_one hyx_pos).mpr (by linarith [le_abs_self (f x)])
    have hid : (f y - f x) / (y - x) = (y / (y - x)) * (f y / y) - f x / (y - x) := by
      field_simp [hy_pos.ne', hyx_pos.ne']
    have hmul : (2 / 3 : ℝ) * C ≤ (y / (y - x)) * (f y / y) :=
      mul_le_mul hratio (hR y hyR) (le_max_right _ _) (by positivity)
    have hCB : B + 1 ≤ (2 / 3 : ℝ) * C := by linarith [le_max_left (3 * (B + 1) / 2) 0]
    rw [hid]; linarith
  · intro hs
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp (hs 0) (B + 1)
    refine ⟨max R (|f 0| + 1), fun y hy ↦ ?_⟩
    have hy_ge : |f 0| + 1 ≤ y := (le_max_right R _).trans hy
    have hy_pos : 0 < y := by linarith [abs_nonneg (f 0)]
    have h1 : B + 1 ≤ (f y - f 0) / (y - 0) := hR y ((le_max_left _ _).trans hy)
    have h2 : (-1 : ℝ) ≤ f 0 / y := (le_div_iff₀ hy_pos).mpr (by linarith [neg_abs_le (f 0)])
    have hid : f y / y = (f y - f 0) / (y - 0) + f 0 / y := by
      rw [sub_zero]; field_simp [hy_pos.ne']; ring
    linarith

/-- Explicit convex normalization at `0`: for convex monotone `f : ℝ → ℝ`
with `f 0 > 0` and `f t / t → +∞`, constructs a convex monotone function agreeing with `0` on
`(-∞, 0]` and with `f` for large `t`, via a linear secant bridge through `(1, f 1)` and
`(y₀, f y₀)`. -/
def normalizeConvexAtZero (f : ℝ → ℝ) (_hf_conv : ConvexOn ℝ Set.univ f) (_hf_mono : Monotone f)
    (_hf0 : 0 < f 0) (hf_top : Tendsto (fun t ↦ f t / t) atTop atTop) : ℝ → ℝ :=
  have hex : ∃ y₀ : ℝ, 1 < y₀ ∧ f 1 ≤ (f y₀ - f 1) / (y₀ - 1) := by
    obtain ⟨Y, hY⟩ := tendsto_atTop_atTop.mp
      ((tendsto_div_id_iff_tendsto_slope f).mp hf_top 1) (f 1)
    exact ⟨max Y 2, by linarith [le_max_right Y 2], hY _ (le_max_left Y 2)⟩
  let y₀ : ℝ := Classical.choose hex
  let k₀ : ℝ := (f y₀ - f 1) / (y₀ - 1)
  let d₀ : ℝ := f 1 - k₀
  let t₀ : ℝ := 1 - f 1 / k₀
  fun t ↦
    if t ≤ t₀ then 0
    else if t < y₀ then k₀ * t + d₀
    else f t

/-- `normalizeConvexAtZero` is convex and monotone on `ℝ`, vanishes on `(-∞, 0]`, and agrees with
`f` on `[y₀, ∞)`. -/
theorem normalizeConvexAtZero_spec (f : ℝ → ℝ) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_mono : Monotone f) (hf0 : 0 < f 0)
    (hf_top : Tendsto (fun t ↦ f t / t) atTop atTop) :
    ConvexOn ℝ Set.univ (normalizeConvexAtZero f hf_conv hf_mono hf0 hf_top) ∧
      Monotone (normalizeConvexAtZero f hf_conv hf_mono hf0 hf_top) ∧
      (∀ t ≤ 0, normalizeConvexAtZero f hf_conv hf_mono hf0 hf_top t = 0) ∧
      (∃ y₀ : ℝ, ∀ t ≥ y₀, normalizeConvexAtZero f hf_conv hf_mono hf0 hf_top t = f t) := by
  have hex : ∃ y₀ : ℝ, 1 < y₀ ∧ f 1 ≤ (f y₀ - f 1) / (y₀ - 1) := by
    obtain ⟨Y, hY⟩ := tendsto_atTop_atTop.mp
      ((tendsto_div_id_iff_tendsto_slope f).mp hf_top 1) (f 1)
    exact ⟨max Y 2, by linarith [le_max_right Y 2], hY _ (le_max_left Y 2)⟩
  let y₀ : ℝ := Classical.choose hex
  obtain ⟨hy₀_gt, hk₀_ge⟩ := Classical.choose_spec hex
  let k₀ : ℝ := (f y₀ - f 1) / (y₀ - 1)
  let d₀ : ℝ := f 1 - k₀
  let t₀ : ℝ := 1 - f 1 / k₀
  let fn := normalizeConvexAtZero f hf_conv hf_mono hf0 hf_top
  let ℓ : ℝ → ℝ := fun t ↦ k₀ * t + d₀
  have hf1_pos : 0 < f 1 := lt_of_lt_of_le hf0 (hf_mono zero_le_one)
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le hf1_pos hk₀_ge
  have ht₀_nonneg : 0 ≤ t₀ := by dsimp [t₀]; rw [sub_nonneg, div_le_one hk₀_pos]; exact hk₀_ge
  have ht₀_lt_y₀ : t₀ < y₀ :=
    (show t₀ < 1 by change 1 - f 1 / k₀ < 1; linarith [div_pos hf1_pos hk₀_pos]).trans hy₀_gt
  have hℓ_t₀ : ℓ t₀ = 0 := by dsimp [ℓ, t₀, d₀]; field_simp [hk₀_pos.ne']; ring
  have hℓ_y₀ : ℓ y₀ = f y₀ := by
    dsimp [ℓ, d₀, k₀, y₀]; field_simp [sub_ne_zero.mpr hy₀_gt.ne']; ring
  have hℓ_sub_t₀ : ∀ t : ℝ, ℓ t = k₀ * (t - t₀) := fun t ↦ by
    linarith [hℓ_t₀, show ℓ t - ℓ t₀ = k₀ * (t - t₀) by simp only [ℓ]; ring]
  have hℓ_sub_y₀ : ∀ t : ℝ, ℓ t = f y₀ + k₀ * (t - y₀) := fun t ↦ by
    linarith [hℓ_y₀, show ℓ t - ℓ y₀ = k₀ * (t - y₀) by simp only [ℓ]; ring]
  have hfn_le_t₀ : ∀ t ≤ t₀, fn t = 0 := fun t ht ↦ by
    dsimp only [fn, normalizeConvexAtZero]
    split_ifs with h
    · rfl
    · exact absurd ht h
  have hfn_mid : ∀ t, t₀ < t → t < y₀ → fn t = ℓ t := fun t ht0 _ ↦ by
    dsimp only [fn, normalizeConvexAtZero]
    split_ifs with h1
    · exact absurd h1 (not_le.mpr ht0)
    · rfl
  have hfn_ge_y₀ : ∀ t ≥ y₀, fn t = f t := fun t ht ↦ by
    dsimp only [fn, normalizeConvexAtZero]
    split_ifs with h1 h2
    · exact absurd h1 (not_le.mpr (ht₀_lt_y₀.trans_le ht))
    · exact absurd h2 (not_lt.mpr ht)
    · rfl
  have hfn_le_y₀ : ∀ t ≤ y₀, fn t = max 0 (ℓ t) := fun t ht ↦ by
    rcases le_or_gt t t₀ with ht0 | ht0
    · rw [hfn_le_t₀ t ht0, eq_comm, max_eq_left_iff, hℓ_sub_t₀]
      exact mul_nonpos_of_nonneg_of_nonpos hk₀_pos.le (sub_nonpos.mpr ht0)
    · have hℓ_nn : 0 ≤ ℓ t := by
        rw [hℓ_sub_t₀]; exact mul_nonneg hk₀_pos.le (sub_nonneg.mpr ht0.le)
      rw [eq_comm, max_eq_right hℓ_nn]
      rcases eq_or_lt_of_le ht with rfl | hty
      · rw [hfn_ge_y₀ y₀ le_rfl, hℓ_y₀]
      · exact (hfn_mid t ht0 hty).symm
  have hℓ_le_f : ∀ t ≥ y₀, ℓ t ≤ f t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hyt
    · exact hℓ_y₀.le
    · have hmul := (le_div_iff₀ (sub_pos.mpr hyt)).mp
        (hf_conv.slope_mono_adjacent (mem_univ 1) (mem_univ t) hy₀_gt hyt)
      rw [hℓ_sub_y₀]; linarith
  have hmax_le_fn : ∀ t : ℝ, max 0 (ℓ t) ≤ fn t := fun t ↦ by
    rcases le_or_gt t y₀ with ht | ht
    · exact (hfn_le_y₀ t ht).ge
    · rw [hfn_ge_y₀ t ht.le]
      exact max_le (lt_of_lt_of_le hf0 (hf_mono (ht₀_nonneg.trans ht₀_lt_y₀.le |>.trans ht.le))).le
        (hℓ_le_f t ht.le)
  have hmono : Monotone fn := fun a b hab ↦ by
    rcases le_or_gt b y₀ with hby | hby
    · rw [hfn_le_y₀ a (hab.trans hby), hfn_le_y₀ b hby]
      exact max_le_max le_rfl
        (by simp only [ℓ]; linarith [mul_le_mul_of_nonneg_left hab hk₀_pos.le])
    · rcases le_or_gt y₀ a with hay | hay
      · rw [hfn_ge_y₀ a hay, hfn_ge_y₀ b (hay.trans hab)]; exact hf_mono hab
      · rw [hfn_le_y₀ a hay.le, hfn_ge_y₀ b hby.le]
        have hℓ_le : ℓ a ≤ ℓ y₀ := by
          simp only [ℓ]; linarith [mul_le_mul_of_nonneg_left hay.le hk₀_pos.le]
        have h2 : max 0 (ℓ y₀) = f y₀ := by
          rw [hℓ_y₀]
          exact max_eq_right (lt_of_lt_of_le hf0 (hf_mono (ht₀_nonneg.trans ht₀_lt_y₀.le))).le
        exact (max_le_max le_rfl hℓ_le).trans (h2.le.trans (hf_mono hby.le))
  have hconv_ord : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → x ≤ y →
      fn (a * x + b * y) ≤ a * fn x + b * fn y := fun x y a b ha hb hab hxy ↦ by
    set z : ℝ := a * x + b * y
    rcases le_or_gt z y₀ with hz | hz
    · rw [hfn_le_y₀ z hz]
      have hℓz : ℓ z = a * ℓ x + b * ℓ y := by
        calc ℓ z = k₀ * (a * x + b * y) + d₀ * (a + b) := by simp only [ℓ, z, hab, mul_one]
          _ = a * ℓ x + b * ℓ y := by simp only [ℓ]; ring
      have hmax_conv : max 0 (ℓ z) ≤ a * max 0 (ℓ x) + b * max 0 (ℓ y) := by
        rw [hℓz]
        refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
          (mul_nonneg hb (le_max_left _ _))) ?_
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      exact hmax_conv.trans (add_le_add (mul_le_mul_of_nonneg_left (hmax_le_fn x) ha)
        (mul_le_mul_of_nonneg_left (hmax_le_fn y) hb))
    · have hzy : z ≤ y := by
        have hy_eq : a * y + b * y = y := by rw [← add_mul, hab, one_mul]
        linarith [mul_le_mul_of_nonneg_left hxy ha]
      have hy_gt : y₀ < y := hz.trans_le hzy
      rcases le_or_gt y₀ x with hx | hx
      · rw [hfn_ge_y₀ z hz.le, hfn_ge_y₀ x hx, hfn_ge_y₀ y hy_gt.le]
        exact hf_conv.2 (mem_univ x) (mem_univ y) ha hb hab
      · let k₁ : ℝ := (f y - f y₀) / (y - y₀)
        let ℓ₁ : ℝ → ℝ := fun t ↦ f y₀ + k₁ * (t - y₀)
        have hyy₀_pos : 0 < y - y₀ := sub_pos.mpr hy_gt
        have hk₀_le_k₁ : k₀ ≤ k₁ :=
          hf_conv.slope_mono_adjacent (mem_univ 1) (mem_univ y) hy₀_gt hy_gt
        have hfz_le : f z ≤ ℓ₁ z := by
          rcases eq_or_lt_of_le hzy with hzy_eq | hzy_lt
          · rw [hzy_eq]; simp only [ℓ₁, k₁]; rw [div_mul_cancel₀ _ hyy₀_pos.ne']; ring_nf; rfl
          · have hsec := hf_conv.secant_mono_aux1 (mem_univ y₀) (mem_univ y) hz hzy_lt
            have hdiv : f z ≤ ((y - z) * f y₀ + (z - y₀) * f y) / (y - y₀) :=
              (le_div_iff₀ hyy₀_pos).mpr (by linarith)
            refine hdiv.trans_eq ?_
            simp only [ℓ₁, k₁]; field_simp [hyy₀_pos.ne']; ring
        have hℓ₁_aff : ℓ₁ z = a * ℓ₁ x + b * ℓ₁ y := by
          calc ℓ₁ z = f y₀ * (a + b) + k₁ * (a * x + b * y - y₀ * (a + b)) := by
                simp only [ℓ₁, z, hab, mul_one]
            _ = a * ℓ₁ x + b * ℓ₁ y := by simp only [ℓ₁]; ring
        have hℓ₁_y : ℓ₁ y = fn y := by
          rw [hfn_ge_y₀ y hy_gt.le]; simp only [ℓ₁, k₁]; rw [div_mul_cancel₀ _ hyy₀_pos.ne']; ring
        have hℓ₁_x : ℓ₁ x ≤ fn x := by
          have h1 : ℓ₁ x ≤ ℓ x := by
            rw [hℓ_sub_y₀ x]; simp only [ℓ₁]
            linarith [mul_le_mul_of_nonpos_right hk₀_le_k₁ (sub_nonpos.mpr hx.le)]
          exact h1.trans ((le_max_right 0 (ℓ x)).trans (hmax_le_fn x))
        rw [hfn_ge_y₀ z hz.le]
        exact hfz_le.trans (hℓ₁_aff ▸ add_le_add (mul_le_mul_of_nonneg_left hℓ₁_x ha)
          (mul_le_mul_of_nonneg_left hℓ₁_y.le hb))
  have hconv : ConvexOn ℝ Set.univ fn := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    rcases le_total x y with hxy | hyx
    · exact hconv_ord x y a b ha hb hab hxy
    · simpa only [add_comm, mul_comm] using hconv_ord y x b a hb ha (by linarith) hyx⟩
  exact ⟨hconv, hmono, fun t ht ↦ hfn_le_t₀ t (ht.trans ht₀_nonneg), y₀, hfn_ge_y₀⟩

/-- Counterexample showing superlinear growth is necessary in `\label{auxlemma}`: any function
`g : ℝ → ℝ` vanishing on `(-∞, t₀]` and equal to a constant `c > 0` on `[t₁, ∞)` with `t₀ < t₁`
cannot be convex on `ℝ`. -/
theorem not_convexOn_of_const_pos {c t₀ t₁ : ℝ} (hc : 0 < c) (ht : t₀ < t₁) {g : ℝ → ℝ}
    (hg0 : ∀ t ≤ t₀, g t = 0) (hg1 : ∀ t ≥ t₁, g t = c) : ¬ ConvexOn ℝ Set.univ g := by
  intro hconv
  let a : ℝ := 1 / (2 * (t₁ + 1 - t₀))
  let b : ℝ := 1 - a
  have hden : 0 < t₁ + 1 - t₀ := by linarith
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 / 2 := by dsimp [a]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hz_ge : t₁ ≤ a * t₀ + b * (t₁ + 1) := by
    have : a * (t₁ + 1 - t₀) = 1 / 2 := by dsimp [a]; field_simp [hden.ne']
    linarith [show a * t₀ + b * (t₁ + 1) = t₁ + 1 - a * (t₁ + 1 - t₀) by dsimp [b]; ring]
  have hle := hconv.2 (mem_univ t₀) (mem_univ (t₁ + 1)) ha_pos.le
    (show 0 ≤ b by dsimp [b]; linarith) (by dsimp [b]; ring)
  simp only [smul_eq_mul, hg0 t₀ le_rfl, hg1 (t₁ + 1) (by linarith), hg1 _ hz_ge] at hle
  nlinarith

/-! ### Section 4: Log-Convex Weight Normalization -/

/-- For any entire weight `v`, `phiOfWeight v t / t → +∞` as `t → +∞` (reflecting rapid decay
of `v`). -/
theorem tendsto_phiOfWeight_div_atTop {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    Tendsto (fun t : ℝ ↦ phiOfWeight v t / t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((hv.rapidlyDecreasing k).eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max (Real.log (max R 1)) 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  have hexp_ge : max R 1 ≤ Real.exp t := by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right R 1))]
    exact Real.exp_le_exp.mpr ((le_max_left _ _).trans ht)
  have hv_pos : 0 < v (Real.exp t) := hv.pos (Real.exp_nonneg t)
  have hlt1 : Real.exp t ^ k * v (Real.exp t) < 1 :=
    hR (Real.exp t) ((le_max_left R 1).trans hexp_ge)
  have hexp_lt : Real.exp ((k : ℝ) * t) < 1 / v (Real.exp t) := by
    rw [Real.exp_nat_mul, lt_div_iff₀ hv_pos]; simpa [mul_comm] using hlt1
  have hlog_lt : (k : ℝ) * t < phiOfWeight v t := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp, one_div, Real.log_inv, ← phiOfWeight_apply] at h1
  exact hk.le.trans ((lt_div_iff₀ ht_pos).mpr hlog_lt).le

/-- For a log-convex entire weight `v` with `phiOfWeight v 0 < 0`, there exists `t₀ > 0` where
`phiOfWeight v t₀ = 0`. -/
theorem exists_root_phiOfWeight {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (h0 : phiOfWeight v 0 < 0) : ∃ t₀ : ℝ, 0 < t₀ ∧ phiOfWeight v t₀ = 0 := by
  have hlim : Tendsto (phiOfWeight v) atTop atTop :=
    ((tendsto_omegaOfWeight_atTop hv.isEntireWeight).comp Real.tendsto_exp_atTop).congr fun t ↦ by
      rw [Function.comp_apply, omegaOfWeight_apply, phiOfWeight_apply]
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp hlim 0
  let b : ℝ := max R 1
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_right R 1))
    ((hv.convexOn_phi.continuousOn isOpen_univ).mono (subset_univ _))
    ⟨h0.le, hR b (le_max_left R 1)⟩
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ by subst h; linarith
  exact ⟨t₀, lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀_ne), ht₀_eq⟩

private lemma convexOn_max_zero {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun t ↦ max 0 (g t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  exact (hg.2 (mem_univ x) (mem_univ y) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

/-- Normalized convex logarithmic transform `φ̃` associated to `phiOfWeight v` in the three cases
`φ(0) = 0`, `φ(0) < 0`, and `φ(0) > 0`. -/
def normalizeLogConvexPhi (v : ℝ → ℝ) (hv : IsLogConvexEntireWeight v) : ℝ → ℝ :=
  if h0 : phiOfWeight v 0 = 0 then
    fun t ↦ if t ≤ 0 then 0 else phiOfWeight v t
  else if hneg : phiOfWeight v 0 < 0 then
    let t₀ : ℝ := Classical.choose (exists_root_phiOfWeight hv hneg)
    fun t ↦ if t ≤ t₀ then 0 else phiOfWeight v t
  else
    have hpos : 0 < phiOfWeight v 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0)
    normalizeConvexAtZero (phiOfWeight v) hv.convexOn_phi (monotone_phiOfWeight hv.isEntireWeight)
      hpos (tendsto_phiOfWeight_div_atTop hv.isEntireWeight)

private lemma normalizeLogConvexPhi_spec (v : ℝ → ℝ) (hv : IsLogConvexEntireWeight v) :
    ConvexOn ℝ Set.univ (normalizeLogConvexPhi v hv) ∧ Monotone (normalizeLogConvexPhi v hv) ∧
      (∀ t ≤ 0, normalizeLogConvexPhi v hv t = 0) ∧
      (∃ y₀ : ℝ, ∀ t ≥ y₀, normalizeLogConvexPhi v hv t = phiOfWeight v t) := by
  have hmono_phi : Monotone (phiOfWeight v) := monotone_phiOfWeight hv.isEntireWeight
  by_cases h0 : phiOfWeight v 0 = 0
  · have heq : normalizeLogConvexPhi v hv = fun t ↦ max 0 (phiOfWeight v t) := by
      ext t; simp only [normalizeLogConvexPhi, h0, ↓reduceDIte]
      split_ifs with ht
      · exact (max_eq_left (h0 ▸ hmono_phi ht)).symm
      · exact (max_eq_right (h0 ▸ hmono_phi (not_le.mp ht).le)).symm
    rw [heq]
    exact ⟨convexOn_max_zero hv.convexOn_phi, monotone_const.max hmono_phi,
      fun t ht ↦ max_eq_left (h0 ▸ hmono_phi ht), 0, fun t ht ↦ max_eq_right (h0 ▸ hmono_phi ht)⟩
  · by_cases hneg : phiOfWeight v 0 < 0
    · let t₀ : ℝ := Classical.choose (exists_root_phiOfWeight hv hneg)
      obtain ⟨ht₀_pos, ht₀_eq⟩ := Classical.choose_spec (exists_root_phiOfWeight hv hneg)
      have heq : normalizeLogConvexPhi v hv = fun t ↦ max 0 (phiOfWeight v t) := by
        ext t; simp only [normalizeLogConvexPhi, h0, ↓reduceDIte, hneg]
        split_ifs with ht
        · exact (max_eq_left (ht₀_eq ▸ hmono_phi ht)).symm
        · exact (max_eq_right (ht₀_eq ▸ hmono_phi (not_le.mp ht).le)).symm
      rw [heq]
      exact ⟨convexOn_max_zero hv.convexOn_phi, monotone_const.max hmono_phi,
        fun t ht ↦ max_eq_left (ht₀_eq ▸ hmono_phi (ht.trans ht₀_pos.le)),
        t₀, fun t ht ↦ max_eq_right (ht₀_eq ▸ hmono_phi ht)⟩
    · have hpos : 0 < phiOfWeight v 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0)
      have heq : normalizeLogConvexPhi v hv = normalizeConvexAtZero (phiOfWeight v) hv.convexOn_phi
          hmono_phi hpos (tendsto_phiOfWeight_div_atTop hv.isEntireWeight) := by
        ext t; simp only [normalizeLogConvexPhi, h0, ↓reduceDIte, hneg]
      rw [heq]
      exact normalizeConvexAtZero_spec (phiOfWeight v) hv.convexOn_phi hmono_phi hpos
        (tendsto_phiOfWeight_div_atTop hv.isEntireWeight)

/-- Explicit log-convex normalization of a log-convex entire weight `v`,
defined by `vⁿ(t) = 1` for `t ≤ 0` and `vⁿ(t) = exp(-φ̃(log t))` for `t > 0`. -/
def normalizeLogConvexEntireWeight (v : ℝ → ℝ) (hv : IsLogConvexEntireWeight v) : ℝ → ℝ :=
  fun t ↦ if t ≤ 0 then 1 else Real.exp (-normalizeLogConvexPhi v hv (Real.log t))

/-- `normalizeLogConvexEntireWeight v hv` is a normalized, log-convex entire weight agreeing with
`v` for large `t` and weight-equivalent to `v` (`\label{normconvexrem}`,
`\eqref{normalizedweightrel}`). -/
theorem normalizeLogConvexEntireWeight_spec (v : ℝ → ℝ) (hv : IsLogConvexEntireWeight v) :
    IsNormalizedEntireWeight (normalizeLogConvexEntireWeight v hv) ∧
      IsLogConvexEntireWeight (normalizeLogConvexEntireWeight v hv) ∧
      (∃ r₀ ≥ (1 : ℝ), ∀ t ≥ r₀, normalizeLogConvexEntireWeight v hv t = v t) ∧
      WeightEquiv v (normalizeLogConvexEntireWeight v hv) := by
  obtain ⟨hphi_conv, hphi_mono, hphi_nonpos, y₀, hy₀⟩ := normalizeLogConvexPhi_spec v hv
  let vn := normalizeLogConvexEntireWeight v hv
  have hvn_le0 : ∀ t ≤ 0, vn t = 1 := fun t ht ↦ by simp [vn, normalizeLogConvexEntireWeight, ht]
  have hvn_pos_arg : ∀ {t : ℝ}, 0 < t →
      vn t = Real.exp (-normalizeLogConvexPhi v hv (Real.log t)) := fun {t} ht ↦ by
    simp [vn, normalizeLogConvexEntireWeight, not_le.mpr ht]
  have hvn_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, vn t = 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hvn_le0 0 le_rfl
    · rw [hvn_pos_arg ht0, hphi_nonpos _ (Real.log_nonpos ht0.le ht.2), neg_zero, Real.exp_zero]
  have hphi_nonneg : ∀ s : ℝ, 0 ≤ normalizeLogConvexPhi v hv s := fun s ↦ by
    rcases le_or_gt s 0 with hs | hs
    · exact (hphi_nonpos s hs).ge
    · exact (hphi_nonpos 0 le_rfl).ge.trans (hphi_mono hs.le)
  have hvn_pos : ∀ t, 0 ≤ t → 0 < vn t := fun t _ ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hvn_le0 t ht]; exact zero_lt_one
    · rw [hvn_pos_arg ht]; exact Real.exp_pos _
  have hvn_anti : AntitoneOn vn (Set.Ici 0) := fun a _ b _ hab ↦ by
    rcases le_or_gt a 0 with ha0 | ha0
    · rw [hvn_le0 a ha0]
      rcases le_or_gt b 0 with hb0 | hb0
      · rw [hvn_le0 b hb0]
      · rw [hvn_pos_arg hb0, Real.exp_le_one_iff]; exact neg_nonpos.mpr (hphi_nonneg _)
    · have hb0 : 0 < b := ha0.trans_le hab
      rw [hvn_pos_arg ha0, hvn_pos_arg hb0, Real.exp_le_exp]
      exact neg_le_neg (hphi_mono (Real.log_le_log ha0 hab))
  have hphi_cont : Continuous (normalizeLogConvexPhi v hv) :=
    continuousOn_univ.mp (hphi_conv.continuousOn isOpen_univ)
  have hvn_cont : ContinuousOn vn (Set.Ici 0) := fun t ht ↦ by
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hev : vn =ᶠ[𝓝[Set.Ici 0] t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht1), self_mem_nhdsWithin] with s hs1 hs2
        exact hvn_Icc s ⟨hs2, hs1.le⟩
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (hvn_Icc t ⟨ht, ht1.le⟩)
    · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hev : vn =ᶠ[𝓝[Set.Ici 0] t]
          fun s ↦ Real.exp (-normalizeLogConvexPhi v hv (Real.log s)) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht0)] with s hs; exact hvn_pos_arg hs
      have hcat : ContinuousAt (fun s ↦ Real.exp (-normalizeLogConvexPhi v hv (Real.log s))) t :=
        Real.continuous_exp.continuousAt.comp
          ((hphi_cont.continuousAt.comp (Real.continuousAt_log ht0.ne')).neg)
      exact hcat.continuousWithinAt.congr_of_eventuallyEq hev (hvn_pos_arg ht0)
  let r₀ : ℝ := max (Real.exp y₀) 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right _ _
  have heq_large : ∀ t ≥ r₀, vn t = v t := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le (hr₀_ge1.trans ht)
    have hlog_ge : y₀ ≤ Real.log t :=
      (Real.le_log_iff_exp_le ht0).mpr ((le_max_left _ _).trans ht)
    rw [hvn_pos_arg ht0, hy₀ (Real.log t) hlog_ge, phiOfWeight_apply,
      Real.exp_log ht0, neg_neg, Real.exp_log (hv.isEntireWeight.pos ht0.le)]
  have hrapid : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * vn t) atTop (𝓝 0) := fun k ↦
    (hv.isEntireWeight.rapidlyDecreasing k).congr'
      (eventually_atTop.mpr ⟨r₀, fun t ht ↦ by simp [heq_large t ht]⟩)
  have hvn_entire : IsEntireWeight vn :=
    (isEntireWeight_iff _).mpr ⟨hvn_pos, hvn_cont, hvn_anti, hrapid⟩
  have hvn_norm : IsNormalizedEntireWeight vn :=
    (isNormalizedEntireWeight_iff _).mpr ⟨hvn_entire, hvn_Icc⟩
  have hphi_vn : phiOfWeight vn = normalizeLogConvexPhi v hv := by
    ext s; rw [phiOfWeight_apply, hvn_pos_arg (Real.exp_pos s), Real.log_exp, Real.log_exp, neg_neg]
  have hvn_lc : IsLogConvexEntireWeight vn :=
    (isLogConvexEntireWeight_iff _).mpr ⟨hvn_entire, by rw [hphi_vn]; exact hphi_conv⟩
  exact ⟨hvn_norm, hvn_lc, ⟨r₀, hr₀_ge1, heq_large⟩,
    weightEquiv_of_eq_on_Ici hv.isEntireWeight hvn_entire heq_large⟩

end Papers.arxiv_2610_11902
