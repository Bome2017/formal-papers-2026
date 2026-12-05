module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin
   Bleakley, Patrick Pamphile, "Post Hoc Inference for Component Attribution in Multivariate
   Change-Point Detection", arXiv:2607.14814 (v1), https://arxiv.org/abs/2607.14814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Background: Change-Point Segmentations, Localization Guarantees, and Block Projections

This module formalizes Section 2, Appendix A.1,
and Appendix B.1 of Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin Bleakley,
and Patrick Pamphile, *"Post Hoc Inference for Component Attribution in Multivariate Change-Point
Detection"* (`arXiv:2607.14814v1`).

## Main declarations

- `Papers.arxiv_2607_14814.floor_sub_le_floor_sub_floor`,
  `Papers.arxiv_2607_14814.floor_sub_floor_le_ceil_sub`,
  `Papers.arxiv_2607_14814.floor_sub_le_and_le_ceil_sub`: floor and ceiling inequalities for
  differences of real numbers.
- `Papers.arxiv_2607_14814.Segmentation`: valid segmentation
  `0 = τ₀ < τ₁ < ⋯ < τ_κ = n` of `⟦1, n⟧` into `κ` segments, together with true segment intervals
  `segment`, `oracleLeftSegment` (`S^{\star -}_{i_0}`), `oracleRightSegment` (`S^{\star +}_{i_0}`),
  minimal segment length `minSegLen`, and relative minimal segment length `relMinSegLen`
  (`\underline{\Lambda}_{\tau^\star}`).
- `Papers.arxiv_2607_14814.oneSidedSegDist`, `Papers.arxiv_2607_14814.hausdorffSegDist`:
  one-sided directed infinity distance `d_\infty^{(1)}` and Hausdorff distance `d_H` between
  segmentations.
- `Papers.arxiv_2607_14814.separabilityMargin`, `Papers.arxiv_2607_14814.HasMinimalSpacing`,
  `Papers.arxiv_2607_14814.DetectionEvent`: change-point detection localization event and minimal
  spacing / separability condition.
- `Papers.arxiv_2607_14814.existsUnique_abs_sub_le_of_minimalSpacing`,
  `Papers.arxiv_2607_14814.abs_true_sub_est_le_of_minimalSpacing`,
  `Papers.arxiv_2607_14814.mem_confidenceInterval_of_minimalSpacing`,
  `Papers.arxiv_2607_14814.hausdorffSegDist_eq_max_abs_sub_of_minimalSpacing`,
  `Papers.arxiv_2607_14814.abs_est_succ_sub_ge_of_minimalSpacing`,
  `Papers.arxiv_2607_14814.localization_lemma_on_event`: all four localization properties of
  Lemma 1.
- `Papers.arxiv_2607_14814.safeLeftSegment`, `Papers.arxiv_2607_14814.safeRightSegment`,
  `Papers.arxiv_2607_14814.safeLeftSegment_subset_oracleLeftSegment`,
  `Papers.arxiv_2607_14814.safeRightSegment_subset_oracleRightSegment`: uncontaminated
  data-driven segments `S_{i_0}^- \subseteq S_{i_0}^{\star -}` and
  `S_{i_0}^+ \subseteq S_{i_0}^{\star +}`.
- `Papers.arxiv_2607_14814.SegmentedTimeSeries`,
  `Papers.arxiv_2607_14814.IsLevelTwoSampleTest`: multivariate piecewise-i.i.d. time series,
  block projections `Z_t = \phi(X_t)`, projected segment distributions `P_{(i)}^\phi`, i.i.d. law
  across merged adjacent segments under the local null `H_0^\phi`, and generic level-`\alpha_1`
  two-sample tests.

## Source correspondence

- `02_background_noproof.tex`:
  , , ,
  , , , .
- `06_proof.tex`: .
- `appendix_court.tex`: .

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2607_14814

/-! ### 1. Floor and Ceiling Difference Inequalities -/

section FloorCeil

/-- Lower bound for integer parts of real differences: for all `a, b : ℝ`,
`⌊a - b⌋ ≤ ⌊a⌋ - ⌊b⌋`. -/
theorem floor_sub_le_floor_sub_floor (a b : ℝ) : ⌊a - b⌋ ≤ ⌊a⌋ - ⌊b⌋ := by
  have ha : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
  have hb : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hfl : (⌊a - b⌋ : ℝ) ≤ a - b := Int.floor_le (a - b)
  have hlt : (⌊a - b⌋ : ℝ) < (⌊a⌋ - ⌊b⌋ : ℝ) + 1 := by linarith
  have hlt_int : ⌊a - b⌋ < ⌊a⌋ - ⌊b⌋ + 1 := by exact_mod_cast hlt
  omega

/-- Upper bound for integer parts of real differences: for all `a, b : ℝ`,
`⌊a⌋ - ⌊b⌋ ≤ ⌈a - b⌉`. -/
theorem floor_sub_floor_le_ceil_sub (a b : ℝ) : ⌊a⌋ - ⌊b⌋ ≤ ⌈a - b⌉ := by
  have ha : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have hb : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  have hceil : a - b ≤ (⌈a - b⌉ : ℝ) := Int.le_ceil (a - b)
  have hlt : (⌊a⌋ - ⌊b⌋ : ℝ) < (⌈a - b⌉ : ℝ) + 1 := by linarith
  have hlt_int : ⌊a⌋ - ⌊b⌋ < ⌈a - b⌉ + 1 := by exact_mod_cast hlt
  omega

/-- Combined floor and ceiling inequalities for differences of real numbers: for any `a, b : ℝ`,
`⌊a - b⌋ ≤ ⌊a⌋ - ⌊b⌋ ≤ ⌈a - b⌉`. -/
theorem floor_sub_le_and_le_ceil_sub (a b : ℝ) :
    ⌊a - b⌋ ≤ ⌊a⌋ - ⌊b⌋ ∧ ⌊a⌋ - ⌊b⌋ ≤ ⌈a - b⌉ :=
  ⟨floor_sub_le_floor_sub_floor a b, floor_sub_floor_le_ceil_sub a b⟩

end FloorCeil

/-! ### 2. Segmentations, Segment Lengths, and Hausdorff Distance -/

section Segmentations

/-- A valid segmentation `τ = (τ₀, τ₁, …, τ_κ)` of `⟦1, n⟧` into `κ` segments, satisfying
`τ₀ = 0`, `τ_κ = n`, and `τ_i < τ_j` whenever `i < j ≤ κ`. -/
@[ext]
structure Segmentation (n : ℤ) (κ : ℕ) where
  /-- Boundary instants `τ_0, τ_1, …, τ_κ` indexed by `ℕ`. -/
  pts : ℕ → ℤ
  /-- Left boundary condition `τ_0 = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right boundary condition `τ_κ = n`. -/
  pts_last : pts κ = n
  /-- Strict monotonicity of the boundary instants on `⟦0, κ⟧`. -/
  strictMonoOn : ∀ ⦃i j : ℕ⦄, i < j → j ≤ κ → pts i < pts j

variable {n : ℤ} {κ : ℕ}

@[simp, grind =]
theorem Segmentation.pts_zero_eq (τ : Segmentation n κ) : τ.pts 0 = 0 :=
  τ.pts_zero

@[simp, grind =]
theorem Segmentation.pts_last_eq (τ : Segmentation n κ) : τ.pts κ = n :=
  τ.pts_last

/-- Weak monotonicity of segmentation boundaries on `⟦0, κ⟧`. -/
theorem Segmentation.monoOn (τ : Segmentation n κ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ κ) :
    τ.pts i ≤ τ.pts j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (τ.strictMonoOn hlt hj).le

/-- Each consecutive step `τ_{i+1} - τ_i` for `i < κ` is at least `1`. -/
theorem Segmentation.pts_succ_sub_ge_one (τ : Segmentation n κ) {i : ℕ} (hi : i < κ) :
    1 ≤ τ.pts (i + 1) - τ.pts i := by
  have hlt : τ.pts i < τ.pts (i + 1) := τ.strictMonoOn (Nat.lt_add_one i) hi
  omega

/-- Every boundary `τ_i` for `i ≤ κ` satisfies `0 ≤ τ_i ≤ n`. -/
theorem Segmentation.pts_bounds (τ : Segmentation n κ) {i : ℕ} (hi : i ≤ κ) :
    0 ≤ τ.pts i ∧ τ.pts i ≤ n :=
  ⟨τ.pts_zero.symm.le.trans (τ.monoOn (Nat.zero_le i) hi),
   (τ.monoOn hi le_rfl).trans τ.pts_last.le⟩

/-- The `i`-th segment `⟦τ_{i-1} + 1, τ_i⟧` (for `1 ≤ i ≤ κ`). -/
def Segmentation.segment (τ : Segmentation n κ) (i : ℕ) : Finset ℤ :=
  Finset.Icc (τ.pts (i - 1) + 1) (τ.pts i)

@[simp, grind =]
theorem Segmentation.mem_segment_iff (τ : Segmentation n κ) (i : ℕ) (t : ℤ) :
    t ∈ τ.segment i ↔ τ.pts (i - 1) + 1 ≤ t ∧ t ≤ τ.pts i :=
  Finset.mem_Icc

/-- The `0`-indexed `r`-th segment `S^\star_r = ⟦τ_r + 1, τ_{r+1}⟧` (for `0 ≤ r < κ`). -/
def Segmentation.segmentZero (τ : Segmentation n κ) (r : ℕ) : Finset ℤ :=
  Finset.Icc (τ.pts r + 1) (τ.pts (r + 1))

@[simp, grind =]
theorem Segmentation.mem_segmentZero_iff (τ : Segmentation n κ) (r : ℕ) (t : ℤ) :
    t ∈ τ.segmentZero r ↔ τ.pts r + 1 ≤ t ∧ t ≤ τ.pts (r + 1) :=
  Finset.mem_Icc

theorem Segmentation.segment_succ_eq_segmentZero (τ : Segmentation n κ) (r : ℕ) :
    τ.segment (r + 1) = τ.segmentZero r :=
  rfl

/-- Every segment `τ.segmentZero r` for `r < κ` is nonempty. -/
theorem Segmentation.segmentZero_nonempty (τ : Segmentation n κ) {r : ℕ} (hr : r < κ) :
    (τ.segmentZero r).Nonempty := by
  rw [Segmentation.segmentZero, Finset.nonempty_Icc]
  have h := τ.pts_succ_sub_ge_one hr
  omega

/-- Every segment `τ.segmentZero r` for `r < κ` is contained in `⟦1, n⟧`. -/
theorem Segmentation.segmentZero_subset_Icc (τ : Segmentation n κ) {r : ℕ} (hr : r < κ) :
    τ.segmentZero r ⊆ Finset.Icc 1 n := by
  intro t ht
  rw [Segmentation.mem_segmentZero_iff] at ht
  rw [Finset.mem_Icc]
  have h0 : 0 ≤ τ.pts r := (τ.pts_bounds (Nat.le_of_lt hr)).1
  have hn : τ.pts (r + 1) ≤ n := (τ.pts_bounds (by omega)).2
  omega

/-- Distinct segments `τ.segmentZero r₁` and `τ.segmentZero r₂` with `r₁ < r₂ ≤ κ - 1` are
strictly ordered elementwise. -/
theorem Segmentation.lt_of_mem_segmentZero_of_lt (τ : Segmentation n κ) {r₁ r₂ : ℕ}
    (hr : r₁ < r₂) (hr₂ : r₂ < κ) {t₁ t₂ : ℤ}
    (ht₁ : t₁ ∈ τ.segmentZero r₁) (ht₂ : t₂ ∈ τ.segmentZero r₂) :
    t₁ < t₂ := by
  rw [Segmentation.mem_segmentZero_iff] at ht₁ ht₂
  have hmono : τ.pts (r₁ + 1) ≤ τ.pts r₂ :=
    τ.monoOn (Nat.succ_le_of_lt hr) (Nat.le_of_lt hr₂)
  omega

/-- Distinct segments `τ.segmentZero r₁` and `τ.segmentZero r₂` for `r₁, r₂ < κ` are disjoint. -/
theorem Segmentation.disjoint_segmentZero (τ : Segmentation n κ) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < κ) (hr₂ : r₂ < κ) (hne : r₁ ≠ r₂) :
    Disjoint (τ.segmentZero r₁) (τ.segmentZero r₂) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lt_irrefl t (τ.lt_of_mem_segmentZero_of_lt hlt hr₂ ht₁ ht₂)).elim
  · exact (lt_irrefl t (τ.lt_of_mem_segmentZero_of_lt hgt hr₁ ht₂ ht₁)).elim

/-- Left oracle segment `S^{\star -}_{i_0} = ⟦τ_{i_0 - 1} + 1, τ_{i_0}⟧` adjacent to change-point
`τ_{i_0}`. -/
def Segmentation.oracleLeftSegment (τ : Segmentation n κ) (i₀ : ℕ) : Finset ℤ :=
  Finset.Icc (τ.pts (i₀ - 1) + 1) (τ.pts i₀)

/-- Right oracle segment `S^{\star +}_{i_0} = ⟦τ_{i_0} + 1, τ_{i_0 + 1}⟧` adjacent to change-point
`τ_{i_0}`. -/
def Segmentation.oracleRightSegment (τ : Segmentation n κ) (i₀ : ℕ) : Finset ℤ :=
  Finset.Icc (τ.pts i₀ + 1) (τ.pts (i₀ + 1))

@[simp, grind =]
theorem Segmentation.mem_oracleLeftSegment_iff (τ : Segmentation n κ) (i₀ : ℕ) (t : ℤ) :
    t ∈ τ.oracleLeftSegment i₀ ↔ τ.pts (i₀ - 1) + 1 ≤ t ∧ t ≤ τ.pts i₀ :=
  Finset.mem_Icc

@[simp, grind =]
theorem Segmentation.mem_oracleRightSegment_iff (τ : Segmentation n κ) (i₀ : ℕ) (t : ℤ) :
    t ∈ τ.oracleRightSegment i₀ ↔ τ.pts i₀ + 1 ≤ t ∧ t ≤ τ.pts (i₀ + 1) :=
  Finset.mem_Icc

/-- The left and right oracle segments around `i₀` are disjoint. -/
theorem Segmentation.disjoint_oracleLeft_oracleRight (τ : Segmentation n κ) (i₀ : ℕ) :
    Disjoint (τ.oracleLeftSegment i₀) (τ.oracleRightSegment i₀) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [Segmentation.mem_oracleLeftSegment_iff] at ht₁
  rw [Segmentation.mem_oracleRightSegment_iff] at ht₂
  omega

/-- The union of `S^{\star -}_{i_0}` and `S^{\star +}_{i_0}` is the merged two-segment window
`⟦τ_{i_0 - 1} + 1, τ_{i_0 + 1}⟧`. -/
theorem Segmentation.oracleLeft_union_oracleRight (τ : Segmentation n κ) {i₀ : ℕ}
    (hi₀_pos : 1 ≤ i₀) (hi₀_lt : i₀ < κ) :
    τ.oracleLeftSegment i₀ ∪ τ.oracleRightSegment i₀ =
      Finset.Icc (τ.pts (i₀ - 1) + 1) (τ.pts (i₀ + 1)) := by
  ext t
  simp only [Finset.mem_union, Segmentation.mem_oracleLeftSegment_iff,
    Segmentation.mem_oracleRightSegment_iff, Finset.mem_Icc]
  have hleft : τ.pts (i₀ - 1) < τ.pts i₀ :=
    τ.strictMonoOn (Nat.sub_lt hi₀_pos Nat.one_pos) (Nat.le_of_lt hi₀_lt)
  have hright : τ.pts i₀ < τ.pts (i₀ + 1) :=
    τ.strictMonoOn (Nat.lt_add_one i₀) (by omega)
  omega

/-- Minimal absolute segment length `min_{1 ≤ i ≤ κ} (τ_i - τ_{i-1})` of a segmentation `τ`
(equals `n \underline{\Lambda}_\tau`). -/
def Segmentation.minSegLen (τ : Segmentation n κ) : ℤ :=
  if hκ : (Finset.Icc 1 κ).Nonempty then
    (Finset.Icc 1 κ).inf' hκ (fun i ↦ τ.pts i - τ.pts (i - 1))
  else 0

theorem Segmentation.minSegLen_def (τ : Segmentation n κ) :
    τ.minSegLen = if hκ : (Finset.Icc 1 κ).Nonempty then
      (Finset.Icc 1 κ).inf' hκ (fun i ↦ τ.pts i - τ.pts (i - 1))
    else 0 :=
  rfl

theorem Segmentation.minSegLen_eq_inf' (τ : Segmentation n κ) (hκ : (Finset.Icc 1 κ).Nonempty) :
    τ.minSegLen = (Finset.Icc 1 κ).inf' hκ (fun i ↦ τ.pts i - τ.pts (i - 1)) :=
  dite_eq_left_of_eq_true (eq_true hκ)

/-- Every segment `i ∈ ⟦1, κ⟧` has length at least `τ.minSegLen`. -/
theorem Segmentation.minSegLen_le_sub (τ : Segmentation n κ) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ κ) :
    τ.minSegLen ≤ τ.pts i - τ.pts (i - 1) := by
  have himem : i ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩
  have hne : (Finset.Icc 1 κ).Nonempty := ⟨i, himem⟩
  rw [Segmentation.minSegLen, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le _ himem

/-- Every `0`-indexed segment `r < κ` has length `τ_{r+1} - τ_r ≥ τ.minSegLen`. -/
theorem Segmentation.minSegLen_le_succ_sub (τ : Segmentation n κ) {r : ℕ} (hr : r < κ) :
    τ.minSegLen ≤ τ.pts (r + 1) - τ.pts r := by
  have h := τ.minSegLen_le_sub (i := r + 1) (Nat.succ_pos r) (Nat.succ_le_of_lt hr)
  simpa using h

/-- For `κ ≥ 1`, `τ.minSegLen ≥ 1`. -/
theorem Segmentation.one_le_minSegLen (τ : Segmentation n κ) (hκ : 1 ≤ κ) :
    1 ≤ τ.minSegLen := by
  have hne : (Finset.Icc 1 κ).Nonempty := Finset.nonempty_Icc.mpr hκ
  rw [Segmentation.minSegLen, dite_eq_left_of_eq_true (eq_true hne), Finset.le_inf'_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hlt : i - 1 < i := Nat.sub_lt hi.1 Nat.one_pos
  have h := τ.strictMonoOn hlt hi.2
  omega

/-- Relative minimal segment length `\underline{\Lambda}_\tau := \frac{1}{n} \min_{1 ≤ i ≤ κ}
(τ_i - τ_{i-1})`. -/
noncomputable def Segmentation.relMinSegLen (τ : Segmentation n κ) : ℝ :=
  (τ.minSegLen : ℝ) / (n : ℝ)

theorem Segmentation.relMinSegLen_def (τ : Segmentation n κ) :
    τ.relMinSegLen = (τ.minSegLen : ℝ) / (n : ℝ) :=
  rfl

/-- When `n ≠ 0`, `n * \underline{\Lambda}_\tau = τ.minSegLen`. -/
@[simp, grind =]
theorem Segmentation.mul_relMinSegLen (τ : Segmentation n κ) (hn : n ≠ 0) :
    (n : ℝ) * τ.relMinSegLen = (τ.minSegLen : ℝ) := by
  rw [Segmentation.relMinSegLen, mul_div_cancel₀]
  exact_mod_cast hn

/-- One-sided directed distance `d_\infty^{(1)}(\tau^1, \tau^2) =
\max_{1 \le i \le \kappa_1 - 1} \min_{1 \le j \le \kappa_2 - 1} |\tau_i^1 - \tau_j^2|` between two
segmentations `τ¹` and `τ²` of `⟦1, n⟧`. -/
def oneSidedSegDist {κ₁ κ₂ : ℕ} (τ₁ : Segmentation n κ₁) (τ₂ : Segmentation n κ₂) : ℤ :=
  if h₁ : (Finset.Icc 1 (κ₁ - 1)).Nonempty then
    if h₂ : (Finset.Icc 1 (κ₂ - 1)).Nonempty then
      (Finset.Icc 1 (κ₁ - 1)).sup' h₁ fun i ↦
        (Finset.Icc 1 (κ₂ - 1)).inf' h₂ fun j ↦
          |τ₁.pts i - τ₂.pts j|
    else 0
  else 0

/-- Hausdorff distance `d_H(\tau^1, \tau^2) = \max(d_\infty^{(1)}(\tau^1, \tau^2),
d_\infty^{(1)}(\tau^2, \tau^1))` between two segmentations `τ¹` and `τ²`. -/
def hausdorffSegDist {κ₁ κ₂ : ℕ} (τ₁ : Segmentation n κ₁) (τ₂ : Segmentation n κ₂) : ℤ :=
  max (oneSidedSegDist τ₁ τ₂) (oneSidedSegDist τ₂ τ₁)

theorem hausdorffSegDist_def {κ₁ κ₂ : ℕ} (τ₁ : Segmentation n κ₁) (τ₂ : Segmentation n κ₂) :
    hausdorffSegDist τ₁ τ₂ = max (oneSidedSegDist τ₁ τ₂) (oneSidedSegDist τ₂ τ₁) :=
  rfl

/-- Symmetry of the Hausdorff distance `d_H`. -/
theorem hausdorffSegDist_comm {κ₁ κ₂ : ℕ} (τ₁ : Segmentation n κ₁) (τ₂ : Segmentation n κ₂) :
    hausdorffSegDist τ₁ τ₂ = hausdorffSegDist τ₂ τ₁ :=
  max_comm _ _

/-- Characterization of `d_\infty^{(1)}(\tau^1, \tau^2) \le \delta` when both segmentations have
at least one interior change-point (`κ₁, κ₂ ≥ 2`). -/
theorem oneSidedSegDist_le_iff {κ₁ κ₂ : ℕ} (τ₁ : Segmentation n κ₁) (τ₂ : Segmentation n κ₂)
    (hκ₁ : 2 ≤ κ₁) (hκ₂ : 2 ≤ κ₂) (δ : ℤ) :
    oneSidedSegDist τ₁ τ₂ ≤ δ ↔
      ∀ i ∈ Finset.Icc 1 (κ₁ - 1), ∃ j ∈ Finset.Icc 1 (κ₂ - 1), |τ₁.pts i - τ₂.pts j| ≤ δ := by
  have h₁ : (Finset.Icc 1 (κ₁ - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have h₂ : (Finset.Icc 1 (κ₂ - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  rw [oneSidedSegDist, dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂),
    Finset.sup'_le_iff]
  simp only [Finset.inf'_le_iff]

end Segmentations

/-! ### 3. Detection Localization and Minimal Spacing -/

section LocalizationLemma

variable {n : ℤ} {κ : ℕ}

/-- Separability margin `\delta_n' := \delta_n (1 + \mathbf{1}_{\kappa^\star > 2})`. -/
def separabilityMargin (κ : ℕ) (δ_n : ℤ) : ℤ :=
  δ_n * (1 + if 2 < κ then 1 else 0)

theorem separabilityMargin_def (κ : ℕ) (δ_n : ℤ) :
    separabilityMargin κ δ_n = δ_n * (1 + if 2 < κ then 1 else 0) :=
  rfl

@[simp, grind =]
theorem separabilityMargin_of_eq_two (δ_n : ℤ) :
    separabilityMargin 2 δ_n = δ_n := by
  simp [separabilityMargin]

@[simp, grind =]
theorem separabilityMargin_of_gt_two {κ : ℕ} (hκ : 2 < κ) (δ_n : ℤ) :
    separabilityMargin κ δ_n = 2 * δ_n := by
  simp [separabilityMargin, hκ]
  ring

theorem le_separabilityMargin {κ : ℕ} {δ_n : ℤ} (hδ : 0 ≤ δ_n) :
    δ_n ≤ separabilityMargin κ δ_n := by
  rw [separabilityMargin_def]
  split_ifs <;> linarith

/-- Minimal spacing / separability condition `n \underline{\Lambda}_{\tau^\star} > \delta_n'`. -/
def HasMinimalSpacing (τ : Segmentation n κ) (δ_n : ℤ) : Prop :=
  separabilityMargin κ δ_n < τ.minSegLen

@[simp, grind =]
theorem hasMinimalSpacing_iff (τ : Segmentation n κ) (δ_n : ℤ) :
    HasMinimalSpacing τ δ_n ↔ separabilityMargin κ δ_n < τ.minSegLen :=
  Iff.rfl

/-- Piecewise characterization of minimal spacing: `2 \delta_n < \tau.\mathrm{minSegLen}` when
`\kappa > 2`, and `\delta_n < \tau.\mathrm{minSegLen}` when `\kappa = 2`. -/
theorem hasMinimalSpacing_iff_cases (τ : Segmentation n κ) (hκ : 2 ≤ κ) (δ_n : ℤ) :
    HasMinimalSpacing τ δ_n ↔
      (2 < κ → 2 * δ_n < τ.minSegLen) ∧ (κ = 2 → δ_n < τ.minSegLen) := by
  rcases eq_or_lt_of_le hκ with rfl | hgt
  · simp [HasMinimalSpacing]
  · have hne : κ ≠ 2 := ne_of_gt hgt
    simp [HasMinimalSpacing, hgt, hne]

/-- If `τ` and `τ_hat` satisfy `d_\infty^{(1)}(\tau, \hat\tau) \le \delta_n` and `HasMinimalSpacing`
with `κ ≥ 2` and `δ_n ≥ 0`, then any matches `|\tau_i - \hat\tau_j| \le \delta_n` and
`|\tau_{i'} - \hat\tau_{j'}| \le \delta_n` for `1 ≤ i < i' ≤ κ - 1` satisfy `j < j'`. -/
private lemma match_index_strictMono (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hspace : HasMinimalSpacing τ δ_n)
    {i i' j j' : ℕ} (hi₁ : 1 ≤ i) (hii' : i < i') (hi' : i' ≤ κ - 1)
    (hj : j ≤ κ - 1) (hi_match : |τ.pts i - τ_hat.pts j| ≤ δ_n)
    (hi'_match : |τ.pts i' - τ_hat.pts j'| ≤ δ_n) :
    j < j' := by
  have hκ_gt : 2 < κ := by omega
  have hmin : 2 * δ_n < τ.minSegLen := by
    rwa [HasMinimalSpacing, separabilityMargin_of_gt_two hκ_gt] at hspace
  have hstep : τ.minSegLen ≤ τ.pts i' - τ.pts i := by
    have h1 : τ.pts (i + 1) ≤ τ.pts i' := τ.monoOn (Nat.succ_le_of_lt hii') (by omega)
    have h2 : τ.minSegLen ≤ τ.pts (i + 1) - τ.pts i := τ.minSegLen_le_succ_sub (by omega)
    omega
  have hdiff : 2 * δ_n < τ.pts i' - τ.pts i := lt_of_lt_of_le hmin hstep
  have h1 := abs_le.mp hi_match
  have h2 := abs_le.mp hi'_match
  have hpts_lt : τ_hat.pts j < τ_hat.pts j' := by omega
  by_contra hnot
  push Not at hnot
  have hmono : τ_hat.pts j' ≤ τ_hat.pts j := τ_hat.monoOn hnot (by omega)
  omega

/-- Strict order preservation on `⟦1, m⟧` forces fixed points: if `f : ℕ → ℕ` maps `⟦1, m⟧` into
`⟦1, m⟧` and is strictly increasing on `⟦1, m⟧`, then `f i = i` for all `i ∈ ⟦1, m⟧`. -/
private lemma eq_id_of_strictMono_Icc {m : ℕ} {f : ℕ → ℕ}
    (hmem : ∀ i, 1 ≤ i → i ≤ m → 1 ≤ f i ∧ f i ≤ m)
    (hmono : ∀ i j, 1 ≤ i → i < j → j ≤ m → f i < f j) :
    ∀ i, 1 ≤ i → i ≤ m → f i = i := by
  have hge : ∀ i, 1 ≤ i → i ≤ m → i ≤ f i := by
    intro i hi₁ hi₂
    induction i with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hi₁ with h0 | hk
      · have hk0 : k = 0 := by omega
        subst hk0
        exact (hmem 1 le_rfl hi₂).1
      · have hk_le : k ≤ m := Nat.le_of_succ_le hi₂
        have hk_ge : 1 ≤ k := Nat.le_of_lt_succ hk
        have ihk := ih hk_ge hk_le
        have hlt := hmono k (k + 1) hk_ge (Nat.lt_add_one k) hi₂
        omega
  have hle : ∀ d, d < m → f (m - d) ≤ m - d := by
    intro d hd
    induction d with
    | zero =>
      simpa using (hmem m (by omega) le_rfl).2
    | succ d ih =>
      have hd_lt : d < m := Nat.lt_of_succ_lt hd
      have ihd := ih hd_lt
      have hlt := hmono (m - (d + 1)) (m - d) (by omega) (by omega) (by omega)
      omega
  intro i hi₁ hi₂
  have h1 := hge i hi₁ hi₂
  have h2 := hle (m - i) (by omega)
  rw [Nat.sub_sub_self hi₂] at h2
  omega

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and
`HasMinimalSpacing \tau^\star \delta_n`, every interior change-point `i \in ⟦1, \kappa^\star - 1⟧`
satisfies `|\tau^\star_i - \hat\tau_i| \le \delta_n`. -/
theorem abs_true_sub_est_le_of_minimalSpacing (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hdist : oneSidedSegDist τ τ_hat ≤ δ_n) (hspace : HasMinimalSpacing τ δ_n)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ κ - 1) :
    |τ.pts i - τ_hat.pts i| ≤ δ_n := by
  classical
  have hex : ∀ k ∈ Finset.Icc 1 (κ - 1),
      ∃ j ∈ Finset.Icc 1 (κ - 1), |τ.pts k - τ_hat.pts j| ≤ δ_n :=
    (oneSidedSegDist_le_iff τ τ_hat hκ hκ δ_n).mp hdist
  let f : ℕ → ℕ := fun k ↦
    if hk : k ∈ Finset.Icc 1 (κ - 1) then (hex k hk).choose else k
  have hf_spec : ∀ k, 1 ≤ k → k ≤ κ - 1 →
      (1 ≤ f k ∧ f k ≤ κ - 1) ∧ |τ.pts k - τ_hat.pts (f k)| ≤ δ_n := by
    intro k hk₁ hk₂
    have hk : k ∈ Finset.Icc 1 (κ - 1) := Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩
    have hspec := (hex k hk).choose_spec
    have hfk : f k = (hex k hk).choose := dite_eq_left_of_eq_true (eq_true hk)
    rw [hfk]
    exact ⟨Finset.mem_Icc.mp hspec.1, hspec.2⟩
  have hf_id : ∀ k, 1 ≤ k → k ≤ κ - 1 → f k = k := by
    refine eq_id_of_strictMono_Icc (fun k hk₁ hk₂ ↦ (hf_spec k hk₁ hk₂).1) ?_
    intro k₁ k₂ hk₁ hlt hk₂
    have hk₁_le : k₁ ≤ κ - 1 := Nat.le_of_lt (lt_of_lt_of_le hlt hk₂)
    exact match_index_strictMono τ τ_hat hκ hspace hk₁ hlt hk₂
      (hf_spec k₁ hk₁ hk₁_le).1.2 (hf_spec k₁ hk₁ hk₁_le).2
      (hf_spec k₂ (by omega) hk₂).2
  have hmatch := (hf_spec i hi₁ hi₂).2
  rwa [hf_id i hi₁ hi₂] at hmatch

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and
`HasMinimalSpacing \tau^\star \delta_n`, for every `i \in ⟦1, \kappa^\star - 1⟧`, `j = i` is the
unique index in `⟦1, \kappa^\star - 1⟧` satisfying `|\tau^\star_i - \hat\tau_j| \le \delta_n`. -/
theorem existsUnique_abs_sub_le_of_minimalSpacing (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hdist : oneSidedSegDist τ τ_hat ≤ δ_n) (hspace : HasMinimalSpacing τ δ_n)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ κ - 1) :
    ∃! j, j ∈ Finset.Icc 1 (κ - 1) ∧ |τ.pts i - τ_hat.pts j| ≤ δ_n := by
  refine ⟨i, ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩,
    abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi₁ hi₂⟩, ?_⟩
  rintro j ⟨hj_mem, hj_match⟩
  rw [Finset.mem_Icc] at hj_mem
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hj_self := abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace
      hj_mem.1 (by omega)
    have hbad := match_index_strictMono τ τ_hat hκ hspace hj_mem.1 hlt hi₂
      hj_mem.2 hj_self hj_match
    omega
  · rfl
  · have hj_self := abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace
      (by omega) hj_mem.2
    have hbad := match_index_strictMono τ τ_hat hκ hspace hi₁ hgt hj_mem.2
      hj_mem.2 hj_match hj_self
    omega

/-- Confidence interval `\mathrm{CI}_i := ⟦\hat\tau_i - \delta_n, \hat\tau_i + \delta_n⟧` for the
`i`-th change-point. -/
def confidenceInterval (τ_hat : Segmentation n κ) (δ_n : ℤ) (i : ℕ) : Finset ℤ :=
  Finset.Icc (τ_hat.pts i - δ_n) (τ_hat.pts i + δ_n)

@[simp, grind =]
theorem mem_confidenceInterval_iff (τ_hat : Segmentation n κ) (δ_n : ℤ) (i : ℕ) (t : ℤ) :
    t ∈ confidenceInterval τ_hat δ_n i ↔ τ_hat.pts i - δ_n ≤ t ∧ t ≤ τ_hat.pts i + δ_n :=
  Finset.mem_Icc

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and
`HasMinimalSpacing \tau^\star \delta_n`, every true change-point `\tau^\star_i` lies in its
confidence interval `\mathrm{CI}_i` for `i \in ⟦1, \kappa^\star - 1⟧`. -/
theorem mem_confidenceInterval_of_minimalSpacing (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hdist : oneSidedSegDist τ τ_hat ≤ δ_n) (hspace : HasMinimalSpacing τ δ_n)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ κ - 1) :
    τ.pts i ∈ confidenceInterval τ_hat δ_n i := by
  have h := abs_le.mp (abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi₁ hi₂)
  rw [mem_confidenceInterval_iff]
  omega

/-- Maximum coordinatewise discrepancy `\max_{1 \le i \le \kappa - 1} |\tau^\star_i - \hat\tau_i|`
between two segmentations with `κ` segments. -/
def maxCoordSegDist (τ₁ τ₂ : Segmentation n κ) : ℤ :=
  if h : (Finset.Icc 1 (κ - 1)).Nonempty then
    (Finset.Icc 1 (κ - 1)).sup' h (fun i ↦ |τ₁.pts i - τ₂.pts i|)
  else 0

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and
`HasMinimalSpacing \tau^\star \delta_n`, the Hausdorff distance and both one-sided distances equal
the maximum coordinatewise discrepancy:
`d_H(\tau^\star, \hat\tau) = d_\infty^{(1)}(\tau^\star, \hat\tau) =
d_\infty^{(1)}(\hat\tau, \tau^\star) = \max_{1 \le i \le \kappa^\star - 1}
|\tau^\star_i - \hat\tau_i|`. -/
theorem hausdorffSegDist_eq_max_abs_sub_of_minimalSpacing (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hdist : oneSidedSegDist τ τ_hat ≤ δ_n) (hspace : HasMinimalSpacing τ δ_n) :
    oneSidedSegDist τ τ_hat = maxCoordSegDist τ τ_hat ∧
      oneSidedSegDist τ_hat τ = maxCoordSegDist τ τ_hat ∧
      hausdorffSegDist τ τ_hat = maxCoordSegDist τ τ_hat := by
  have h₁ : (Finset.Icc 1 (κ - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have h_diag : ∀ i ∈ Finset.Icc 1 (κ - 1), |τ.pts i - τ_hat.pts i| ≤ δ_n := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi.1 hi.2
  have h_off : ∀ i ∈ Finset.Icc 1 (κ - 1), ∀ j ∈ Finset.Icc 1 (κ - 1),
      |τ.pts i - τ_hat.pts i| ≤ |τ.pts i - τ_hat.pts j| ∧
        |τ.pts i - τ_hat.pts i| ≤ |τ_hat.pts i - τ.pts j| := by
    intro i hi j hj
    rcases eq_or_ne i j with rfl | hne
    · simp [abs_sub_comm]
    · have hi_le := h_diag i hi
      have hj_le := h_diag j hj
      rw [Finset.mem_Icc] at hi hj
      have hκ_gt : 2 < κ := by omega
      have hmin : 2 * δ_n < τ.minSegLen := by
        rwa [HasMinimalSpacing, separabilityMargin_of_gt_two hκ_gt] at hspace
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : τ.minSegLen ≤ τ.pts j - τ.pts i := by
          have h1 : τ.pts (i + 1) ≤ τ.pts j := τ.monoOn (Nat.succ_le_of_lt hlt) (by omega)
          have h2 : τ.minSegLen ≤ τ.pts (i + 1) - τ.pts i := τ.minSegLen_le_succ_sub (by omega)
          omega
        have hi_abs := abs_le.mp hi_le
        have hj_abs := abs_le.mp hj_le
        refine ⟨?_, ?_⟩
        · have hle1 : δ_n ≤ τ_hat.pts j - τ.pts i := by omega
          have hle2 : τ_hat.pts j - τ.pts i ≤ |τ.pts i - τ_hat.pts j| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          exact hi_le.trans (hle1.trans hle2)
        · have hle1 : δ_n ≤ τ.pts j - τ_hat.pts i := by omega
          have hle2 : τ.pts j - τ_hat.pts i ≤ |τ_hat.pts i - τ.pts j| := by
            rw [abs_sub_comm]
            exact le_abs_self _
          exact hi_le.trans (hle1.trans hle2)
      · have hstep : τ.minSegLen ≤ τ.pts i - τ.pts j := by
          have h1 : τ.pts (j + 1) ≤ τ.pts i := τ.monoOn (Nat.succ_le_of_lt hgt) (by omega)
          have h2 : τ.minSegLen ≤ τ.pts (j + 1) - τ.pts j := τ.minSegLen_le_succ_sub (by omega)
          omega
        have hi_abs := abs_le.mp hi_le
        have hj_abs := abs_le.mp hj_le
        refine ⟨?_, ?_⟩
        · have hle1 : δ_n ≤ τ.pts i - τ_hat.pts j := by omega
          exact hi_le.trans (hle1.trans (le_abs_self _))
        · have hle1 : δ_n ≤ τ_hat.pts i - τ.pts j := by omega
          exact hi_le.trans (hle1.trans (le_abs_self _))
  have h_one1 : oneSidedSegDist τ τ_hat = maxCoordSegDist τ τ_hat := by
    rw [oneSidedSegDist, maxCoordSegDist, dite_eq_left_of_eq_true (eq_true h₁),
      dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₁)]
    refine Finset.sup'_congr h₁ rfl fun i hi ↦ ?_
    refine le_antisymm (Finset.inf'_le _ hi) ?_
    rw [Finset.le_inf'_iff]
    intro j hj
    exact (h_off i hi j hj).1
  have h_one2 : oneSidedSegDist τ_hat τ = maxCoordSegDist τ τ_hat := by
    rw [oneSidedSegDist, maxCoordSegDist, dite_eq_left_of_eq_true (eq_true h₁),
      dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₁)]
    refine Finset.sup'_congr h₁ rfl fun i hi ↦ ?_
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (fun j ↦ |τ_hat.pts i - τ.pts j|) hi
      rwa [abs_sub_comm] at hle
    · rw [Finset.le_inf'_iff]
      intro j hj
      exact (h_off i hi j hj).2
  refine ⟨h_one1, h_one2, ?_⟩
  rw [hausdorffSegDist, h_one1, h_one2, max_self]

/-- Helper bounding `|τ_i - \hat\tau_i| \le \delta_n \cdot \mathbf{1}_{i \notin \{0, \kappa\}}`
across all boundary and interior indices `0 ≤ i ≤ κ`. -/
theorem abs_true_sub_est_le_indicator_of_minimalSpacing (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hdist : oneSidedSegDist τ τ_hat ≤ δ_n) (hspace : HasMinimalSpacing τ δ_n)
    {i : ℕ} (hi : i ≤ κ) :
    |τ.pts i - τ_hat.pts i| ≤ if i = 0 ∨ i = κ then 0 else δ_n := by
  by_cases h0 : i = 0
  · subst h0
    simp
  · by_cases hlast : i = κ
    · subst hlast
      simp
    · have hi₁ : 1 ≤ i := Nat.pos_of_ne_zero h0
      have hi₂ : i ≤ κ - 1 := by omega
      simp only [h0, hlast, or_self, ↓reduceIte]
      exact abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi₁ hi₂

/-- Under `d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n` and
`HasMinimalSpacing \tau^\star \delta_n`, consecutive estimated change-points satisfy
`|\hat\tau_{i+1} - \hat\tau_i| \ge n \underline{\Lambda}_{\tau^\star} - \delta_n'` for all
`i \in ⟦0, \kappa^\star - 1⟧`. -/
theorem abs_est_succ_sub_ge_of_minimalSpacing (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hdist : oneSidedSegDist τ τ_hat ≤ δ_n) (hspace : HasMinimalSpacing τ δ_n)
    {i : ℕ} (hi : i ≤ κ - 1) :
    τ.minSegLen - separabilityMargin κ δ_n ≤ |τ_hat.pts (i + 1) - τ_hat.pts i| := by
  have hi_lt : i < κ := by omega
  have hstep : τ.minSegLen ≤ τ.pts (i + 1) - τ.pts i := τ.minSegLen_le_succ_sub hi_lt
  have h_hat_pos : 0 < τ_hat.pts (i + 1) - τ_hat.pts i := by
    have := τ_hat.pts_succ_sub_ge_one hi_lt
    omega
  rw [abs_of_pos h_hat_pos]
  rcases eq_or_lt_of_le hκ with rfl | hgt
  · rw [separabilityMargin_of_eq_two]
    have h1 := abs_le.mp
      (abs_true_sub_est_le_of_minimalSpacing τ τ_hat (by decide) hdist hspace le_rfl le_rfl)
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · change τ.minSegLen ≤ τ.pts 1 - τ.pts 0 at hstep
      change τ.minSegLen - δ_n ≤ τ_hat.pts 1 - τ_hat.pts 0
      have h0 : τ.pts 0 = 0 := τ.pts_zero
      have hhat0 : τ_hat.pts 0 = 0 := τ_hat.pts_zero
      omega
    · change τ.minSegLen ≤ τ.pts 2 - τ.pts 1 at hstep
      change τ.minSegLen - δ_n ≤ τ_hat.pts 2 - τ_hat.pts 1
      have h2 : τ.pts 2 = n := τ.pts_last
      have hhat2 : τ_hat.pts 2 = n := τ_hat.pts_last
      omega
  · rw [separabilityMargin_of_gt_two hgt]
    have h_i := abs_true_sub_est_le_indicator_of_minimalSpacing τ τ_hat hκ hdist hspace
      (Nat.le_of_lt hi_lt)
    have h_succ := abs_true_sub_est_le_indicator_of_minimalSpacing τ τ_hat hκ hdist hspace
      (Nat.succ_le_of_lt hi_lt)
    have hδ_nonneg : 0 ≤ δ_n := by
      have h1 := abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace
        (i := 1) le_rfl (by omega)
      exact le_trans (abs_nonneg _) h1
    have h_i' : |τ.pts i - τ_hat.pts i| ≤ δ_n := by
      refine le_trans h_i ?_
      split_ifs <;> omega
    have h_succ' : |τ.pts (i + 1) - τ_hat.pts (i + 1)| ≤ δ_n := by
      refine le_trans h_succ ?_
      split_ifs <;> omega
    have h_i_abs := abs_le.mp h_i'
    have h_succ_abs := abs_le.mp h_succ'
    omega

/-- Safe data-driven left segment `S_{i_0}^- := ⟦\hat\tau_{i_0 - 1} + 1 + \delta_n,
\hat\tau_{i_0} - \delta_n⟧`. -/
def safeLeftSegment (τ_hat : Segmentation n κ) (δ_n : ℤ) (i₀ : ℕ) : Finset ℤ :=
  Finset.Icc (τ_hat.pts (i₀ - 1) + 1 + δ_n) (τ_hat.pts i₀ - δ_n)

/-- Safe data-driven right segment `S_{i_0}^+ := ⟦\hat\tau_{i_0} + 1 + \delta_n,
\hat\tau_{i_0 + 1} - \delta_n⟧`. -/
def safeRightSegment (τ_hat : Segmentation n κ) (δ_n : ℤ) (i₀ : ℕ) : Finset ℤ :=
  Finset.Icc (τ_hat.pts i₀ + 1 + δ_n) (τ_hat.pts (i₀ + 1) - δ_n)

/-- Uncontaminated left segment inclusion `S_{i_0}^- \subseteq S_{i_0}^{\star -} =
⟦\tau^\star_{i_0 - 1} + 1, \tau^\star_{i_0}⟧` on the localization event (`\delta_n \ge 0`). -/
theorem safeLeftSegment_subset_oracleLeftSegment (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hδ : 0 ≤ δ_n) (hdist : oneSidedSegDist τ τ_hat ≤ δ_n)
    (hspace : HasMinimalSpacing τ δ_n) {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    safeLeftSegment τ_hat δ_n i₀ ⊆ τ.oracleLeftSegment i₀ := by
  intro t ht
  rw [safeLeftSegment, Finset.mem_Icc] at ht
  rw [Segmentation.mem_oracleLeftSegment_iff]
  have hi₀_match := abs_le.mp
    (abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi₀₁ hi₀₂)
  have hprev := abs_true_sub_est_le_indicator_of_minimalSpacing τ τ_hat hκ hdist hspace
    (i := i₀ - 1) (by omega)
  have hprev' : |τ.pts (i₀ - 1) - τ_hat.pts (i₀ - 1)| ≤ δ_n := by
    refine le_trans hprev ?_
    split_ifs <;> omega
  have hprev_abs := abs_le.mp hprev'
  omega

/-- Uncontaminated right segment inclusion `S_{i_0}^+ \subseteq S_{i_0}^{\star +} =
⟦\tau^\star_{i_0} + 1, \tau^\star_{i_0 + 1}⟧` on the localization event (`\delta_n \ge 0`). -/
theorem safeRightSegment_subset_oracleRightSegment (τ τ_hat : Segmentation n κ) (hκ : 2 ≤ κ)
    {δ_n : ℤ} (hδ : 0 ≤ δ_n) (hdist : oneSidedSegDist τ τ_hat ≤ δ_n)
    (hspace : HasMinimalSpacing τ δ_n) {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    safeRightSegment τ_hat δ_n i₀ ⊆ τ.oracleRightSegment i₀ := by
  intro t ht
  rw [safeRightSegment, Finset.mem_Icc] at ht
  rw [Segmentation.mem_oracleRightSegment_iff]
  have hi₀_match := abs_le.mp
    (abs_true_sub_est_le_of_minimalSpacing τ τ_hat hκ hdist hspace hi₀₁ hi₀₂)
  have hnext := abs_true_sub_est_le_indicator_of_minimalSpacing τ τ_hat hκ hdist hspace
    (i := i₀ + 1) (by omega)
  have hnext' : |τ.pts (i₀ + 1) - τ_hat.pts (i₀ + 1)| ≤ δ_n := by
    refine le_trans hnext ?_
    split_ifs <;> omega
  have hnext_abs := abs_le.mp hnext'
  omega

/-- High-probability change-point detection and localization event `\Omega_{\alpha_0}` with
`\mathbb{P}(\Omega_{\alpha_0}) \ge 1 - \alpha_0` upon which `\widehat\kappa = \kappa^\star` and
`d_\infty^{(1)}(\tau^\star, \hat\tau) \le \delta_n`. -/
structure DetectionEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ_star : Segmentation n κ) (α₀ : ℝ) (δ_n : ℤ) where
  /-- Nonnegativity of the localization error bound `\delta_n \in \mathbb{N}`. -/
  δ_nonneg : 0 ≤ δ_n
  /-- The high-probability detection event `\Omega_{\alpha_0}`. -/
  event : Set Ω
  /-- Measurability of `\Omega_{\alpha_0}`. -/
  measurableSet_event : MeasurableSet event
  /-- Estimated number of segments `\widehat\kappa(\omega)`. -/
  κHat : Ω → ℕ
  /-- Estimated segmentation `\hat\tau(\omega)` of `⟦1, n⟧` into `\kappa^\star` segments on the
  event (and a default valid segmentation off the event). -/
  estSeg : Ω → Segmentation n κ
  /-- High-probability guarantee `\mathbb{P}(\Omega_{\alpha_0}) \ge 1 - \alpha_0`. -/
  prob_event_ge : 1 - α₀ ≤ μ.real event
  /-- Exact recovery of the number of segments `\widehat\kappa(\omega) = \kappa^\star` on
  `\Omega_{\alpha_0}`. -/
  κHat_eq_on : ∀ ω ∈ event, κHat ω = κ
  /-- Localization accuracy `d_\infty^{(1)}(\tau^\star, \hat\tau(\omega)) \le \delta_n` on
  `\Omega_{\alpha_0}`. -/
  dist_le_on : ∀ ω ∈ event, oneSidedSegDist τ_star (estSeg ω) ≤ δ_n

/-- Equivalent complement probability bound `\mathbb{P}(\Omega_{\alpha_0}^c) \le \alpha_0` derived
from `1 - \alpha_0 \le \mathbb{P}(\Omega_{\alpha_0})`. -/
theorem DetectionEvent.prob_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ_star : Segmentation n κ} {α₀ : ℝ} {δ_n : ℤ}
    (det : DetectionEvent μ τ_star α₀ δ_n) :
    μ.real det.eventᶜ ≤ α₀ := by
  rw [measureReal_compl det.measurableSet_event, probReal_univ]
  linarith [det.prob_event_ge]

/-- Combined localization guarantees on `\Omega_{\alpha_0}`: under minimal spacing, every
`\omega \in \Omega_{\alpha_0}` satisfies uniqueness of matched change-points, confidence interval
coverage `|\tau^\star_i - \hat\tau_i(\omega)| \le \delta_n`, Hausdorff distance equality, and
estimated change-point separation `|\hat\tau_{i+1}(\omega) - \hat\tau_i(\omega)| \ge
n \underline{\Lambda}_{\tau^\star} - \delta_n'`. -/
theorem localization_lemma_on_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ_star : Segmentation n κ} (hκ : 2 ≤ κ) {α₀ : ℝ} {δ_n : ℤ}
    (det : DetectionEvent μ τ_star α₀ δ_n) (hspace : HasMinimalSpacing τ_star δ_n)
    {ω : Ω} (hω : ω ∈ det.event) :
    (∀ i ∈ Finset.Icc 1 (κ - 1),
        ∃! j, j ∈ Finset.Icc 1 (κ - 1) ∧ |τ_star.pts i - (det.estSeg ω).pts j| ≤ δ_n) ∧
      (∀ i ∈ Finset.Icc 1 (κ - 1),
        |τ_star.pts i - (det.estSeg ω).pts i| ≤ δ_n ∧
          τ_star.pts i ∈ confidenceInterval (det.estSeg ω) δ_n i) ∧
      (hausdorffSegDist τ_star (det.estSeg ω) = oneSidedSegDist τ_star (det.estSeg ω) ∧
        oneSidedSegDist τ_star (det.estSeg ω) = oneSidedSegDist (det.estSeg ω) τ_star ∧
        oneSidedSegDist (det.estSeg ω) τ_star = maxCoordSegDist τ_star (det.estSeg ω)) ∧
      (∀ i ≤ κ - 1,
        τ_star.minSegLen - separabilityMargin κ δ_n ≤
          |(det.estSeg ω).pts (i + 1) - (det.estSeg ω).pts i|) := by
  have hdist := det.dist_le_on ω hω
  have h3 := hausdorffSegDist_eq_max_abs_sub_of_minimalSpacing τ_star (det.estSeg ω) hκ hdist hspace
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact existsUnique_abs_sub_le_of_minimalSpacing τ_star (det.estSeg ω) hκ hdist hspace hi.1 hi.2
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨abs_true_sub_est_le_of_minimalSpacing τ_star (det.estSeg ω) hκ hdist hspace hi.1 hi.2,
      mem_confidenceInterval_of_minimalSpacing τ_star (det.estSeg ω) hκ hdist hspace hi.1 hi.2⟩
  · exact ⟨h3.2.2.trans h3.1.symm, h3.1.trans h3.2.1.symm, h3.2.1⟩
  · intro i hi
    exact abs_est_succ_sub_ge_of_minimalSpacing τ_star (det.estSeg ω) hκ hdist hspace hi

end LocalizationLemma

/-! ### 4. Multivariate Segmented Time Series and Block Projections -/

section TimeSeriesAndProjections

/-- Multivariate segmented time series `\mathbf{X} = (X_t)_{t \in ⟦1, n⟧}`: observations `X_t` are
mutually independent across `t \in ⟦1, n⟧` and i.i.d. with distribution `P_{(i)}` on each segment
`⟦\tau^\star_{i-1} + 1, \tau^\star_i⟧`, with `P_{(i)} \ne P_{(i+1)}` for all
`1 \le i \le \kappa^\star - 1`. -/
structure SegmentedTimeSeries (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (XSpace : Type*) [MeasurableSpace XSpace] (n : ℤ) (κ : ℕ) where
  /-- Length condition `n ≥ 2`. -/
  two_le_n : 2 ≤ n
  /-- At least one change-point (`κ^\star ≥ 2`). -/
  two_le_κ : 2 ≤ κ
  /-- True segmentation `\tau^\star` of `⟦1, n⟧` into `\kappa^\star` segments. -/
  trueSeg : Segmentation n κ
  /-- Observed time series `X_t(\omega)`. -/
  obs : ℤ → Ω → XSpace
  /-- Segment marginal probability distributions `P_{(1)}, …, P_{(\kappa^\star)}`. -/
  segLaw : ℕ → Measure XSpace
  /-- Each `P_{(i)}` is a probability measure. -/
  isProb_segLaw : ∀ i, IsProbabilityMeasure (segLaw i)
  /-- Measurability of each observation `X_t`. -/
  measurable_obs : ∀ t, Measurable (obs t)
  /-- Mutual independence of `(X_t)_{t \in ⟦1, n⟧}`. -/
  indep_obs : iIndepFun (fun t : ↥(Finset.Icc 1 n) ↦ obs t.1) μ
  /-- Segmentwise identical distribution: for `1 \le i \le \kappa^\star` and
  `t \in ⟦\tau^\star_{i-1} + 1, \tau^\star_i⟧`, `X_t \sim P_{(i)}`. -/
  map_obs_eq : ∀ i ∈ Finset.Icc 1 κ, ∀ t ∈ trueSeg.segment i, Measure.map (obs t) μ = segLaw i
  /-- Adjacent segment distributions differ: `P_{(i)} \ne P_{(i+1)}` for
  `1 \le i \le \kappa^\star - 1`. -/
  segLaw_ne_succ : ∀ i ∈ Finset.Icc 1 (κ - 1), segLaw i ≠ segLaw (i + 1)

section ProjObs

variable {Ω XSpace ZSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace XSpace] {n : ℤ} {κ : ℕ}

/-- Projected time series `Z_t(\omega) := \phi(X_t(\omega))` on a block of coordinates. -/
def SegmentedTimeSeries.projObs
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ϕ : XSpace → ZSpace) : ℤ → Ω → ZSpace :=
  fun t ω ↦ ϕ (M.obs t ω)

@[simp, grind =]
theorem SegmentedTimeSeries.projObs_apply
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ϕ : XSpace → ZSpace) (t : ℤ) (ω : Ω) :
    M.projObs ϕ t ω = ϕ (M.obs t ω) :=
  rfl

end ProjObs

variable {Ω XSpace ZSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace XSpace] [MeasurableSpace ZSpace] {n : ℤ} {κ : ℕ}

/-- Projected distribution `P_{(i)}^\phi := P_{(i)} \circ \phi^{-1}` on segment `i`. -/
noncomputable def SegmentedTimeSeries.projLaw
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ϕ : XSpace → ZSpace) (i : ℕ) :
    Measure ZSpace :=
  Measure.map ϕ (M.segLaw i)

theorem SegmentedTimeSeries.projLaw_def
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ϕ : XSpace → ZSpace) (i : ℕ) :
    M.projLaw ϕ i = Measure.map ϕ (M.segLaw i) :=
  rfl

theorem SegmentedTimeSeries.isProbabilityMeasure_projLaw
    (M : SegmentedTimeSeries Ω μ XSpace n κ) {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ) (i : ℕ) :
    IsProbabilityMeasure (M.projLaw ϕ i) := by
  have := M.isProb_segLaw i
  exact ⟨by rw [SegmentedTimeSeries.projLaw_def, Measure.map_apply hϕ MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Local null hypothesis `H_0^\phi : P_{(i_0)}^\phi = P_{(i_0 + 1)}^\phi` at change-point `i₀`. -/
def SegmentedTimeSeries.LocalNull
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ϕ : XSpace → ZSpace) (i₀ : ℕ) : Prop :=
  M.projLaw ϕ i₀ = M.projLaw ϕ (i₀ + 1)

@[simp, grind =]
theorem SegmentedTimeSeries.localNull_iff
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ϕ : XSpace → ZSpace) (i₀ : ℕ) :
    M.LocalNull ϕ i₀ ↔ M.projLaw ϕ i₀ = M.projLaw ϕ (i₀ + 1) :=
  Iff.rfl

/-- Under `H_0^\phi : P_{(i_0)}^\phi = P_{(i_0 + 1)}^\phi`, every observation `Z_t` in the merged
two-segment window `⟦\tau^\star_{i_0 - 1} + 1, \tau^\star_{i_0 + 1}⟧` has marginal law
`P_{(i_0)}^\phi`. -/
theorem SegmentedTimeSeries.map_projObs_eq_of_localNull
    (M : SegmentedTimeSeries Ω μ XSpace n κ) {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) (hnull : M.LocalNull ϕ i₀)
    {t : ℤ} (ht : t ∈ Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1))) :
    Measure.map (M.projObs ϕ t) μ = M.projLaw ϕ i₀ := by
  have hi₀_lt : i₀ < κ := by omega
  rw [← M.trueSeg.oracleLeft_union_oracleRight hi₀₁ hi₀_lt, Finset.mem_union] at ht
  have hcomp : Measure.map (M.projObs ϕ t) μ = Measure.map ϕ (Measure.map (M.obs t) μ) :=
    (Measure.map_map hϕ (M.measurable_obs t)).symm
  rcases ht with hleft | hright
  · rw [hcomp, M.map_obs_eq i₀ (Finset.mem_Icc.mpr ⟨hi₀₁, by omega⟩) t hleft]
    rfl
  · rw [hcomp, M.map_obs_eq (i₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) t hright]
    exact hnull.symm

end TimeSeriesAndProjections

section TwoSampleTests

/-- A generic local two-sample test `T_{\alpha_1}^{\mathcal Z}(S^-, S^+, z) \in \{0, 1\}` comparing
observations `(z_i)_{i \in S^-}` and `(z_i)_{i \in S^+}` at nominal level `\alpha_1`:
- takes values in `{0, 1}` (returning `1` to reject `H_0^{\mathrm{local}}`),
- returns `0` whenever `S^- = \emptyset` or `S^+ = \emptyset`,
- depends on the path `z : ℤ → ZSpace` only through its restriction to `S^- ∪ S^+`,
- controls the Type I error at level `\alpha_1` for any disjoint deterministic segments
  `S^-, S^+` on which `(Z_i)_{i \in S^- \cup S^+}` are mutually independent and identically
  distributed. -/
structure IsLevelTwoSampleTest (Ω : Type*) [MeasurableSpace Ω]
    (ZSpace : Type*) [MeasurableSpace ZSpace]
    (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ) (α₁ : ℝ) : Prop where
  /-- The test decision is binary: `T(S^-, S^+, z) \in \{0, 1\}`. -/
  val_zero_or_one : ∀ S₁ S₂ z, T S₁ S₂ z = 0 ∨ T S₁ S₂ z = 1
  /-- By convention, if the first segment is empty, the test returns `0` (retains `H_0`). -/
  eq_zero_of_empty_left : ∀ S₂ z, T ∅ S₂ z = 0
  /-- By convention, if the second segment is empty, the test returns `0` (retains `H_0`). -/
  eq_zero_of_empty_right : ∀ S₁ z, T S₁ ∅ z = 0
  /-- Locality: `T(S_1, S_2, z)` depends only on the observations at indices in `S_1 \cup S_2`. -/
  congr_on : ∀ S₁ S₂ (z₁ z₂ : ℤ → ZSpace),
    (∀ i ∈ S₁ ∪ S₂, z₁ i = z₂ i) → T S₁ S₂ z₁ = T S₁ S₂ z₂
  /-- Measurability of the rejection set `{z | T S₁ S₂ z = 1}` in the product space `ℤ → ZSpace`.
  -/
  measurable_reject : ∀ S₁ S₂, MeasurableSet {z : ℤ → ZSpace | T S₁ S₂ z = 1}
  /-- Level-`\alpha_1` Type I error guarantee under mutual independence and identical marginal law
  on `S_1 \cup S_2`. -/
  level_bound : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Z : ℤ → Ω → ZSpace) (P₀ : Measure ZSpace) [IsProbabilityMeasure P₀]
    (S₁ S₂ : Finset ℤ),
    Disjoint S₁ S₂ →
    (∀ i ∈ S₁ ∪ S₂, Measurable (Z i)) →
    iIndepFun (fun i : ↥(S₁ ∪ S₂) ↦ Z i.1) ν →
    (∀ i ∈ S₁ ∪ S₂, Measure.map (Z i) ν = P₀) →
    ν.real {ω | T S₁ S₂ (fun i ↦ Z i ω) = 1} ≤ α₁

end TwoSampleTests

end Papers.arxiv_2607_14814
