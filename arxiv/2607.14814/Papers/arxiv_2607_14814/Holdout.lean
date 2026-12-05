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

public import Papers.arxiv_2607_14814.GTST

/-!
# Hold-Out Post Hoc Attribution

This module formalizes Section 3.2 and Appendices A.3–A.7 of Dhia-Elhaq Ouerfelli, Sylvain Arlot,
Kevin Bleakley, and Patrick Pamphile, *"Post Hoc Inference for Component Attribution in
Multivariate Change-Point Detection"* (`arXiv:2607.14814v1`).

## Main declarations

- `Papers.arxiv_2607_14814.HoldoutSplit`: partition of `⟦1, n⟧` into a sorted detection set
  `I_{\mathrm{det}} = \{j_1 < \dots < j_{n_{\mathrm{det}}}\}` (with `j_0 = 0`) and its complement
  inference set `I_{\mathrm{inf}} = ⟦1, n⟧ \setminus I_{\mathrm{det}}`.
- `Papers.arxiv_2607_14814.HoldoutSplit.detSegSet`,
  `Papers.arxiv_2607_14814.HoldoutSplit.HasMinimalCoverage`,
  `Papers.arxiv_2607_14814.HoldoutSplit.minDetSegCard`,
  `Papers.arxiv_2607_14814.HoldoutSplit.relMinDetSegLen`: segment detection intersections
  `I_{\mathrm{det}}^{(r)}` and Assumption 3 (, `\eqref{eq:Holdoutseg}`).
- `Papers.arxiv_2607_14814.HoldoutSplit.piMinus`,
  `Papers.arxiv_2607_14814.HoldoutSplit.piPlus`: left and right detection projection operators
  `\pi^-(i)` and `\pi^+(i)`.
- `Papers.arxiv_2607_14814.HoldoutSplit.piPlus_mem_detSegSet`,
  `Papers.arxiv_2607_14814.HoldoutSplit.piPlus_strictMono_of_minimalCoverage`,
  `Papers.arxiv_2607_14814.HoldoutSplit.piMinus_last_mem_detSet`: Lemma 4.
- `Papers.arxiv_2607_14814.HoldoutSplit.projTrueSeg`,
  `Papers.arxiv_2607_14814.HoldoutSplit.j_projTrueSegPts_eq_piMinus`: projected detection
  segmentation `\tau^{\star, \mathrm{det}}` and Lemma 5.
- `Papers.arxiv_2607_14814.HoldoutSplit.projTrueSeg_segmentZero_nonempty`,
  `Papers.arxiv_2607_14814.HoldoutSplit.reindexedDetObs_iIndepFun_and_map_eq`: Lemma 6.
- `Papers.arxiv_2607_14814.HoldoutSplit.maxGap`,
  `Papers.arxiv_2607_14814.HoldoutSplit.totLocBound`,
  `Papers.arxiv_2607_14814.HoldoutSplit.neg_totLocBound_le_and_le_totLocBound_add_maxGap`:
  maximum detection gap `q_{\mathrm{det}}`, total localization bound
  `\delta_n^{\mathrm{tot}} = (q_{\mathrm{det}} + 1)\delta_{n_{\mathrm{det}}}`, and Lemma 7.
- `Papers.arxiv_2607_14814.HoldoutSplit.holdoutLeftSegment`,
  `Papers.arxiv_2607_14814.HoldoutSplit.holdoutRightSegment`,
  `Papers.arxiv_2607_14814.HoldoutSplit.holdoutSegments_subset_trueWindow`: inference test
  segments `S_{i_0}^{-, \mathrm{inf}}` and `S_{i_0}^{+, \mathrm{inf}}` and Lemma 8.
- `Papers.arxiv_2607_14814.HoldoutDetection`,
  `Papers.arxiv_2607_14814.holdoutStat`,
  `Papers.arxiv_2607_14814.holdout_event_inter_reject_le`,
  `Papers.arxiv_2607_14814.holdout_typeI_error_le`,
  `Papers.arxiv_2607_14814.holdout_singleChangePoint_typeI_error_le`,
  `Papers.arxiv_2607_14814.HoldoutSplit.holdoutLeftSegment_eq_empty_of_spacing_violation`,
  `Papers.arxiv_2607_14814.HoldoutSplit.holdoutRightSegment_eq_empty_of_spacing_violation`,
  `Papers.arxiv_2607_14814.holdoutStat_eq_zero_of_left_spacing_violation`,
  `holdoutStat_eq_zero_of_right_spacing_violation`: Assumptions 4–5, Algorithm 2, Theorem 9, and
  Remarks 6–7.

## Source correspondence

- `03_methodes_noproof.tex`:
  , , , ,
  , ,
  , , ,
  , , ,
  .
- `06_proof.tex`:
  , , ,
  , .

## Formalization Notes

- Remark 7 (, `03_methodes_noproof.tex:904–907`,
  `arXiv:2607.14814v1`): the literal global true-segment condition
  `n_{\mathrm{det}} \underline{\Lambda}_{\tau^\star}^{\mathrm{det}} \le \delta_{n_{\mathrm{det}}}`
  does not imply emptiness of `S_{i_0}^{-,\mathrm{inf}}` or `S_{i_0}^{+,\mathrm{inf}}` (see
  `README.md#formalization-notes` and the counterexamples in `Witnesses.lean`). This module
  proves the sharp repaired conditions on the estimated interior-adjacent segment
  (`holdoutLeftSegment_eq_empty_of_spacing_violation`,
  `holdoutRightSegment_eq_empty_of_spacing_violation`, and their `holdoutStat = 0` corollaries).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2607_14814

/-! ### 1. Hold-Out Partition, Minimal Coverage, and Detection Projections -/

section HoldoutSplitAndProjections

/-- A hold-out partition of `⟦1, n⟧` into a detection set
`I_{\mathrm{det}} = \{j_1 < j_2 < \dots < j_{n_{\mathrm{det}}}\}` of size `n_det` and its complement
inference set `I_{\mathrm{inf}} = ⟦1, n⟧ \setminus I_{\mathrm{det}}`, with boundary convention
`j_0 = 0`. -/
@[ext]
structure HoldoutSplit (n : ℤ) (n_det : ℕ) where
  /-- Sorted detection indices `k ↦ j_k` (with `j_0 = 0` and `j_1 < \dots < j_{n_{\mathrm{det}}}`
  in `⟦1, n⟧`, extended strictly monotonically to `ℤ`). -/
  j : ℤ → ℤ
  /-- Boundary convention `j_0 = 0`. -/
  j_zero : j 0 = 0
  /-- Upper bound `j_{n_{\mathrm{det}}} \le n`. -/
  j_last_le : j (n_det : ℤ) ≤ n
  /-- Strict monotonicity of `k ↦ j_k`. -/
  strictMono : StrictMono j

variable {n : ℤ} {n_det : ℕ} {κ : ℕ}

@[simp, grind =]
theorem HoldoutSplit.j_zero_eq (H : HoldoutSplit n n_det) : H.j 0 = 0 := H.j_zero

theorem HoldoutSplit.mono (H : HoldoutSplit n n_det) : Monotone H.j := H.strictMono.monotone

/-- For every `k ≥ 0`, `k ≤ j_k`. -/
theorem HoldoutSplit.le_j_of_nonneg (H : HoldoutSplit n n_det) {k : ℤ} (hk : 0 ≤ k) :
    k ≤ H.j k := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : H.j (m : ℤ) < H.j ((m : ℤ) + 1) := H.strictMono (by omega)
    push_cast; omega

/-- For `1 ≤ k ≤ n_det`, `j_k ∈ ⟦1, n⟧`. -/
theorem HoldoutSplit.j_mem_Icc (H : HoldoutSplit n n_det) {k : ℤ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ (n_det : ℤ)) :
    H.j k ∈ Finset.Icc 1 n := by
  rw [Finset.mem_Icc]
  exact ⟨hk₁.trans (H.le_j_of_nonneg (by omega)), (H.mono hk₂).trans H.j_last_le⟩

/-- The detection index set `I_{\mathrm{det}} := \{j_1, \dots, j_{n_{\mathrm{det}}}\}`. -/
def HoldoutSplit.detSet (H : HoldoutSplit n n_det) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (n_det : ℤ)).image H.j

/-- The inference index set `I_{\mathrm{inf}} := ⟦1, n⟧ \setminus I_{\mathrm{det}}`. -/
def HoldoutSplit.infSet (H : HoldoutSplit n n_det) : Finset ℤ :=
  Finset.Icc 1 n \ H.detSet

@[simp, grind =]
theorem HoldoutSplit.mem_detSet_iff (H : HoldoutSplit n n_det) (x : ℤ) :
    x ∈ H.detSet ↔ ∃ k ∈ Finset.Icc (1 : ℤ) (n_det : ℤ), H.j k = x :=
  Finset.mem_image

theorem HoldoutSplit.j_mem_detSet (H : HoldoutSplit n n_det) {k : ℤ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ (n_det : ℤ)) :
    H.j k ∈ H.detSet :=
  Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩, rfl⟩

/-- The detection set `I_{\mathrm{det}}` is contained in `⟦1, n⟧`. -/
theorem HoldoutSplit.detSet_subset_Icc (H : HoldoutSplit n n_det) :
    H.detSet ⊆ Finset.Icc 1 n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  exact H.j_mem_Icc (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- The inference set `I_{\mathrm{inf}}` is contained in `⟦1, n⟧`. -/
theorem HoldoutSplit.infSet_subset_Icc (H : HoldoutSplit n n_det) :
    H.infSet ⊆ Finset.Icc 1 n :=
  Finset.sdiff_subset

/-- The detection and inference sets are disjoint:
`I_{\mathrm{det}} \cap I_{\mathrm{inf}} = \emptyset`. -/
theorem HoldoutSplit.disjoint_detSet_infSet (H : HoldoutSplit n n_det) :
    Disjoint H.detSet H.infSet :=
  Finset.disjoint_sdiff

/-- The detection and inference sets partition `⟦1, n⟧`:
`I_{\mathrm{det}} \cup I_{\mathrm{inf}} = ⟦1, n⟧`. -/
theorem HoldoutSplit.detSet_union_infSet (H : HoldoutSplit n n_det) :
    H.detSet ∪ H.infSet = Finset.Icc 1 n :=
  Finset.union_sdiff_of_subset H.detSet_subset_Icc

/-- The cardinality of `I_{\mathrm{det}}` is `n_det`. -/
@[simp, grind =]
theorem HoldoutSplit.card_detSet (H : HoldoutSplit n n_det) :
    H.detSet.card = n_det := by
  rw [HoldoutSplit.detSet, Finset.card_image_of_injective _ H.strictMono.injective, Int.card_Icc]
  omega

/-- The portion of segment `r` (`0 ≤ r ≤ \kappa^\star - 1`) included in the detection set:
`I_{\mathrm{det}}^{(r)} := I_{\mathrm{det}} \cap ⟦\tau^\star_r + 1, \tau^\star_{r+1}⟧`. -/
def HoldoutSplit.detSegSet (H : HoldoutSplit n n_det) (τ : Segmentation n κ) (r : ℕ) :
    Finset ℤ :=
  H.detSet ∩ τ.segmentZero r

@[simp, grind =]
theorem HoldoutSplit.mem_detSegSet_iff (H : HoldoutSplit n n_det) (τ : Segmentation n κ)
    (r : ℕ) (x : ℤ) :
    x ∈ H.detSegSet τ r ↔ x ∈ H.detSet ∧ τ.pts r + 1 ≤ x ∧ x ≤ τ.pts (r + 1) := by
  rw [HoldoutSplit.detSegSet, Finset.mem_inter, Segmentation.mem_segmentZero_iff]

/-- The sub-collections `I_{\mathrm{det}}^{(r)}` for `0 ≤ r < \kappa^\star` partition the detection
set `I_{\mathrm{det}}`. -/
theorem HoldoutSplit.biUnion_detSegSet_eq_detSet (H : HoldoutSplit n n_det)
    (τ : Segmentation n κ) :
    (Finset.range κ).biUnion (H.detSegSet τ) = H.detSet := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, HoldoutSplit.mem_detSegSet_iff]
  refine ⟨fun ⟨_, _, hx, _, _⟩ ↦ hx, fun hx ↦ ?_⟩
  have hxIcc := Finset.mem_Icc.mp (H.detSet_subset_Icc hx)
  let S := (Finset.Icc 0 κ).filter (fun r ↦ τ.pts r < x)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩, by rw [τ.pts_zero]; omega⟩
  let r := S.max' ⟨0, h0⟩
  have hrS : r ∈ Finset.Icc 0 κ ∧ τ.pts r < x :=
    Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)
  have hrIcc : 0 ≤ r ∧ r ≤ κ := Finset.mem_Icc.mp hrS.1
  have hr_lt : r < κ := by
    by_contra hge
    have hreq : r = κ := by omega
    have hlt := hrS.2; rw [hreq, τ.pts_last] at hlt; omega
  have hle : x ≤ τ.pts (r + 1) := by
    by_contra hgt; push Not at hgt
    have hr1 : r + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hgt⟩
    have := Finset.le_max' S (r + 1) hr1; omega
  exact ⟨r, hr_lt, hx, by omega, hle⟩

/-- Minimal detection segment cardinality
`n_{\mathrm{det}} \underline{\Lambda}_{\tau^\star}^{\mathrm{det}} :=
\min_{0 \le r \le \kappa^\star - 1} \mathrm{Card}(I_{\mathrm{det}}^{(r)})`. -/
def HoldoutSplit.minDetSegCard (H : HoldoutSplit n n_det) (τ : Segmentation n κ) : ℤ :=
  if hκ : (Finset.range κ).Nonempty then
    (Finset.range κ).inf' hκ (fun r ↦ ((H.detSegSet τ r).card : ℤ))
  else 0

theorem HoldoutSplit.minDetSegCard_le_card (H : HoldoutSplit n n_det) (τ : Segmentation n κ)
    {r : ℕ} (hr : r < κ) :
    H.minDetSegCard τ ≤ ((H.detSegSet τ r).card : ℤ) := by
  have hmem : r ∈ Finset.range κ := Finset.mem_range.mpr hr
  have hne : (Finset.range κ).Nonempty := ⟨r, hmem⟩
  rw [HoldoutSplit.minDetSegCard, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le _ hmem

/-- Relative minimal detection segment length `\underline{\Lambda}_{\tau^\star}^{\mathrm{det}}`. -/
noncomputable def HoldoutSplit.relMinDetSegLen (H : HoldoutSplit n n_det)
    (τ : Segmentation n κ) : ℝ :=
  (H.minDetSegCard τ : ℝ) / (n_det : ℝ)

/-- Minimal coverage condition: every true segment contains at least one detection index, i.e.,
`\min_{0 \le r \le \kappa^\star - 1} \mathrm{Card}(I_{\mathrm{det}}^{(r)}) > 0`. -/
def HoldoutSplit.HasMinimalCoverage (H : HoldoutSplit n n_det) (τ : Segmentation n κ) : Prop :=
  1 ≤ κ ∧ ∀ r < κ, (H.detSegSet τ r).Nonempty

theorem HoldoutSplit.hasMinimalCoverage_iff_minDetSegCard_pos (H : HoldoutSplit n n_det)
    (τ : Segmentation n κ) :
    H.HasMinimalCoverage τ ↔ 0 < H.minDetSegCard τ := by
  constructor
  · rintro ⟨hκ, hne_all⟩
    have hne : (Finset.range κ).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    rw [HoldoutSplit.minDetSegCard, dite_eq_left_of_eq_true (eq_true hne), Finset.lt_inf'_iff]
    intro r hr
    exact Int.natCast_pos.mpr (hne_all r (Finset.mem_range.mp hr)).card_pos
  · intro hpos
    by_cases hκ : (Finset.range κ).Nonempty
    · rw [HoldoutSplit.minDetSegCard, dite_eq_left_of_eq_true (eq_true hκ),
        Finset.lt_inf'_iff] at hpos
      rcases hκ with ⟨r₀, hr₀⟩
      rw [Finset.mem_range] at hr₀
      refine ⟨by omega, fun r hr ↦ Finset.card_pos.mp ?_⟩
      exact Int.natCast_pos.mp (hpos r (Finset.mem_range.mpr hr))
    · rw [HoldoutSplit.minDetSegCard, dite_eq_right_of_eq_false (eq_false hκ)] at hpos; omega

/-- Under minimal coverage, `n_det ≥ 1`. -/
theorem HoldoutSplit.one_le_n_det_of_minimalCoverage (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) :
    1 ≤ n_det := by
  rcases hcov.2 0 (by have := hcov.1; omega) with ⟨x, hx⟩
  rw [HoldoutSplit.mem_detSegSet_iff, HoldoutSplit.mem_detSet_iff] at hx
  rcases hx.1 with ⟨k, hk, _⟩
  have := (Finset.mem_Icc.mp hk).2; have := (Finset.mem_Icc.mp hk).1; omega

/-- Left projection `\pi^-(i) := \max\{j \in I_{\mathrm{det}} \cup \{0\} : j \le i\}`. -/
def HoldoutSplit.piMinus (H : HoldoutSplit n n_det) (i : ℤ) : ℤ :=
  if h : ((insert (0 : ℤ) H.detSet).filter (· ≤ i)).Nonempty then
    ((insert (0 : ℤ) H.detSet).filter (· ≤ i)).max' h
  else 0

/-- Right projection `\pi^+(i) := \min\{j \in I_{\mathrm{det}} \cup \{n\} : j \ge i\}`. -/
def HoldoutSplit.piPlus (H : HoldoutSplit n n_det) (i : ℤ) : ℤ :=
  if h : ((insert n H.detSet).filter (i ≤ ·)).Nonempty then
    ((insert n H.detSet).filter (i ≤ ·)).min' h
  else n

/-- Number of detection indices `j_k` (`1 ≤ k ≤ n_det`) that are at most `i`. -/
def HoldoutSplit.countLe (H : HoldoutSplit n n_det) (i : ℤ) : ℤ :=
  (((Finset.Icc (1 : ℤ) (n_det : ℤ)).filter (fun k ↦ H.j k ≤ i)).card : ℤ)

theorem HoldoutSplit.countLe_bounds (H : HoldoutSplit n n_det) (i : ℤ) :
    0 ≤ H.countLe i ∧ H.countLe i ≤ (n_det : ℤ) := by
  unfold HoldoutSplit.countLe
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hle := Finset.card_filter_le (Finset.Icc (1 : ℤ) (n_det : ℤ)) (fun k ↦ H.j k ≤ i)
  have hcard : (Finset.Icc (1 : ℤ) (n_det : ℤ)).card = n_det := by rw [Int.card_Icc]; omega
  exact Int.ofNat_le.mpr (hle.trans hcard.le)

/-- Because `k ↦ j_k` is strictly increasing, the filtered set
`{k ∈ ⟦1, n_det⟧ | j_k ≤ i}` equals the initial interval `⟦1, countLe i⟧`. -/
theorem HoldoutSplit.filter_j_le_eq_Icc (H : HoldoutSplit n n_det) (i : ℤ) :
    (Finset.Icc (1 : ℤ) (n_det : ℤ)).filter (fun k ↦ H.j k ≤ i) =
      Finset.Icc (1 : ℤ) (H.countLe i) := by
  let S := (Finset.Icc (1 : ℤ) (n_det : ℤ)).filter (fun k ↦ H.j k ≤ i)
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_bounds : (1 ≤ m ∧ m ≤ (n_det : ℤ)) ∧ H.j m ≤ i := by
      rwa [Finset.mem_filter, Finset.mem_Icc] at hm_mem
    have hEq : S = Finset.Icc (1 : ℤ) m := by
      ext k; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨fun hk ↦ ⟨hk.1.1, Finset.le_max' S k (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hk.1, hk.2⟩)⟩,
        fun hk ↦ ⟨⟨hk.1, hk.2.trans hm_bounds.1.2⟩, (H.mono hk.2).trans hm_bounds.2⟩⟩
    have hcard : H.countLe i = m := by
      change (S.card : ℤ) = m; rw [hEq, Int.card_Icc]; have : 1 ≤ m := hm_bounds.1.1; omega
    rw [hcard]; exact hEq
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hcard : H.countLe i = 0 := by
      change (S.card : ℤ) = 0; rw [hS, Finset.card_empty, Nat.cast_zero]
    rw [hcard]; change S = Finset.Icc 1 0
    rw [hS]; ext k; simp only [Finset.notMem_empty, Finset.mem_Icc, false_iff]; omega

/-- Fundamental equivalence for `countLe`: for `1 ≤ k ≤ n_det`, `j_k ≤ i ↔ k ≤ countLe i`. -/
theorem HoldoutSplit.j_le_iff_le_countLe (H : HoldoutSplit n n_det) {k : ℤ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ (n_det : ℤ)) (i : ℤ) :
    H.j k ≤ i ↔ k ≤ H.countLe i := by
  have hmem : k ∈ (Finset.Icc (1 : ℤ) (n_det : ℤ)).filter (fun k ↦ H.j k ≤ i) ↔
      k ∈ Finset.Icc (1 : ℤ) (H.countLe i) := by rw [H.filter_j_le_eq_Icc i]
  simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
  exact ⟨fun h ↦ (hmem.mp ⟨⟨hk₁, hk₂⟩, h⟩).2, fun h ↦ (hmem.mpr ⟨hk₁, h⟩).2⟩

theorem HoldoutSplit.countLe_mono (H : HoldoutSplit n n_det) : Monotone H.countLe := by
  intro a b hab
  unfold HoldoutSplit.countLe
  refine Int.ofNat_le.mpr (Finset.card_le_card fun k hk ↦ ?_)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans hab⟩

@[simp, grind =]
theorem HoldoutSplit.countLe_zero (H : HoldoutSplit n n_det) : H.countLe 0 = 0 := by
  have h0 := H.countLe_bounds 0
  have hle : H.countLe 0 ≤ 0 := by
    by_contra hgt
    have hj1 : H.j 1 ≤ 0 := (H.j_le_iff_le_countLe le_rfl (by omega) 0).mpr (by omega)
    have hpos : 1 ≤ H.j 1 := H.le_j_of_nonneg (by omega)
    omega
  omega

@[simp, grind =]
theorem HoldoutSplit.countLe_last (H : HoldoutSplit n n_det) : H.countLe n = (n_det : ℤ) := by
  have hb := H.countLe_bounds n
  rcases Nat.eq_zero_or_pos n_det with rfl | hpos
  · omega
  · have hle := (H.j_le_iff_le_countLe (by omega) le_rfl n).mp H.j_last_le; omega

/-- For every `i ≥ 0`, `j_{countLe i} ≤ i`. -/
theorem HoldoutSplit.j_countLe_le (H : HoldoutSplit n n_det) {i : ℤ} (hi : 0 ≤ i) :
    H.j (H.countLe i) ≤ i := by
  have hb := H.countLe_bounds i
  rcases eq_or_lt_of_le hb.1 with heq | hlt
  · rw [← heq, H.j_zero]; exact hi
  · exact (H.j_le_iff_le_countLe (by omega) hb.2 i).mpr le_rfl

/-- Whenever `countLe i < n_det`, `i < j_{countLe i + 1}`. -/
theorem HoldoutSplit.lt_j_countLe_add_one (H : HoldoutSplit n n_det) {i : ℤ}
    (hlt : H.countLe i < (n_det : ℤ)) :
    i < H.j (H.countLe i + 1) := by
  have hb := H.countLe_bounds i
  by_contra hge; push Not at hge
  have hle := (H.j_le_iff_le_countLe (by omega) (by omega) i).mp hge; omega

/-- For every `i ≥ 0`, `\pi^-(i) = j_{countLe i}`. -/
theorem HoldoutSplit.piMinus_eq_j_countLe (H : HoldoutSplit n n_det) {i : ℤ} (hi : 0 ≤ i) :
    H.piMinus i = H.j (H.countLe i) := by
  let S := (insert (0 : ℤ) H.detSet).filter (· ≤ i)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 H.detSet, hi⟩⟩
  rw [HoldoutSplit.piMinus, dite_eq_left_of_eq_true (eq_true hne)]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro x hx
    rw [Finset.mem_filter, Finset.mem_insert] at hx
    rcases hx with ⟨rfl | hxdet, hxi⟩
    · rw [← H.j_zero]; exact H.mono (H.countLe_bounds i).1
    · rcases Finset.mem_image.mp hxdet with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      exact H.mono ((H.j_le_iff_le_countLe hk.1 hk.2 i).mp hxi)
  · apply Finset.le_max'
    rw [Finset.mem_filter, Finset.mem_insert]
    refine ⟨?_, H.j_countLe_le hi⟩
    have hb := H.countLe_bounds i
    rcases eq_or_lt_of_le hb.1 with heq | hlt
    · exact Or.inl (by rw [← heq, H.j_zero])
    · exact Or.inr (H.j_mem_detSet (by omega) hb.2)

/-- When there exists a detection index `x ∈ I_{\mathrm{det}}` with `i ≤ x`, we have
`countLe (i - 1) < n_det` and `\pi^+(i) = j_{countLe (i - 1) + 1} ∈ I_{\mathrm{det}}`. -/
theorem HoldoutSplit.piPlus_eq_j_countLe_sub_one_add_one (H : HoldoutSplit n n_det) {i : ℤ}
    {x : ℤ} (hx : x ∈ H.detSet) (hix : i ≤ x) :
    H.countLe (i - 1) < (n_det : ℤ) ∧
      H.piPlus i = H.j (H.countLe (i - 1) + 1) ∧
      H.piPlus i ∈ H.detSet := by
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk
  have hlt_k : H.countLe (i - 1) < k := by
    by_contra hge; push Not at hge
    have := (H.j_le_iff_le_countLe hk.1 hk.2 (i - 1)).mpr hge; omega
  have hlt : H.countLe (i - 1) < (n_det : ℤ) := lt_of_lt_of_le hlt_k hk.2
  have hb := H.countLe_bounds (i - 1)
  let m := H.countLe (i - 1) + 1
  have hjm_det : H.j m ∈ H.detSet := H.j_mem_detSet (by omega) (by omega)
  have hlt_jm : i - 1 < H.j m := H.lt_j_countLe_add_one hlt
  let S := (insert n H.detSet).filter (i ≤ ·)
  have hjmS : H.j m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hjm_det, by omega⟩
  have hne : S.Nonempty := ⟨H.j m, hjmS⟩
  have hpi : H.piPlus i = H.j m := by
    rw [HoldoutSplit.piPlus, dite_eq_left_of_eq_true (eq_true hne)]
    apply le_antisymm
    · exact Finset.min'_le S (H.j m) hjmS
    · rw [Finset.le_min'_iff]
      intro y hy
      rw [Finset.mem_filter, Finset.mem_insert] at hy
      rcases hy with ⟨rfl | hydet, hiy⟩
      · exact (H.mono (by omega : m ≤ (n_det : ℤ))).trans H.j_last_le
      · rcases Finset.mem_image.mp hydet with ⟨l, hl, rfl⟩
        rw [Finset.mem_Icc] at hl
        have hlt_l : H.countLe (i - 1) < l := by
          by_contra hge; push Not at hge
          have := (H.j_le_iff_le_countLe hl.1 hl.2 (i - 1)).mpr hge; omega
        exact H.mono (by omega : m ≤ l)
  exact ⟨hlt, hpi, hpi ▸ hjm_det⟩

/-- Under the minimal coverage condition, for every `0 ≤ r < \kappa^\star`, the projection
`\pi^+(\tau_r^\star + 1)` belongs to `I_{\mathrm{det}}^{(r)}` and is the minimum element of
`I_{\mathrm{det}}^{(r)}`. -/
theorem HoldoutSplit.piPlus_mem_detSegSet (H : HoldoutSplit n n_det) {τ : Segmentation n κ}
    (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r < κ) :
    H.piPlus (τ.pts r + 1) ∈ H.detSegSet τ r ∧
      ∀ x ∈ H.detSegSet τ r, H.piPlus (τ.pts r + 1) ≤ x := by
  rcases hcov.2 r hr with ⟨x₀, hx₀⟩
  rw [HoldoutSplit.mem_detSegSet_iff] at hx₀
  have hpi := H.piPlus_eq_j_countLe_sub_one_add_one hx₀.1 hx₀.2.1
  have hsim : τ.pts r + 1 - 1 = τ.pts r := by omega
  have hpi_eq : H.piPlus (τ.pts r + 1) = H.j (H.countLe (τ.pts r) + 1) := by
    simpa [hsim] using hpi.2.1
  have hle_x : ∀ x ∈ H.detSegSet τ r, H.piPlus (τ.pts r + 1) ≤ x := by
    intro x hx
    rw [HoldoutSplit.mem_detSegSet_iff] at hx
    rcases Finset.mem_image.mp hx.1 with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hlt_k : H.countLe (τ.pts r) < k := by
      by_contra hge; push Not at hge
      have := (H.j_le_iff_le_countLe hk.1 hk.2 (τ.pts r)).mpr hge; omega
    rw [hpi_eq]; exact H.mono (by omega)
  have hle_x₀ := hle_x x₀ (HoldoutSplit.mem_detSegSet_iff H τ r x₀ |>.mpr hx₀)
  have hge : τ.pts r + 1 ≤ H.piPlus (τ.pts r + 1) := by
    rw [hpi_eq]
    have := H.lt_j_countLe_add_one (by simpa [hsim] using hpi.1); omega
  exact ⟨HoldoutSplit.mem_detSegSet_iff H τ r _ |>.mpr ⟨hpi.2.2, hge, hle_x₀.trans hx₀.2.2⟩,
    hle_x⟩

/-- Under the minimal coverage condition, the projections `\pi^+(\tau_r^\star + 1)` are strictly
increasing for `0 ≤ r ≤ \kappa^\star - 1`. -/
theorem HoldoutSplit.piPlus_strictMono_of_minimalCoverage (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r₁ r₂ : ℕ}
    (hr : r₁ < r₂) (hr₂ : r₂ < κ) :
    H.piPlus (τ.pts r₁ + 1) < H.piPlus (τ.pts r₂ + 1) := by
  have h₁ := (H.piPlus_mem_detSegSet hcov (lt_trans hr hr₂)).1
  have h₂ := (H.piPlus_mem_detSegSet hcov hr₂).1
  rw [HoldoutSplit.mem_detSegSet_iff] at h₁ h₂
  exact τ.lt_of_mem_segmentZero_of_lt hr hr₂
    (τ.mem_segmentZero_iff r₁ _ |>.mpr h₁.2) (τ.mem_segmentZero_iff r₂ _ |>.mpr h₂.2)

/-- Under the minimal coverage condition, `\pi^-(n)` equals `j_{n_{\mathrm{det}}}`, the last
element of `I_{\mathrm{det}}`. -/
theorem HoldoutSplit.piMinus_last_mem_detSet (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) :
    H.piMinus n = H.j (n_det : ℤ) ∧
      H.piMinus n ∈ H.detSet ∧
      ∀ x ∈ H.detSet, x ≤ H.piMinus n := by
  have hn_det : 1 ≤ n_det := H.one_le_n_det_of_minimalCoverage hcov
  have hn_nonneg : 0 ≤ n := by
    have := (τ.pts_bounds (le_rfl : κ ≤ κ)).1; simpa [τ.pts_last] using this
  have hpi : H.piMinus n = H.j (n_det : ℤ) := by
    rw [H.piMinus_eq_j_countLe hn_nonneg, H.countLe_last]
  refine ⟨hpi, hpi ▸ H.j_mem_detSet (by omega) le_rfl, fun x hx ↦ ?_⟩
  rw [hpi]
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  exact H.mono (Finset.mem_Icc.mp hk).2

end HoldoutSplitAndProjections

/-! ### 2. Projected True Segmentation on the Detection Set -/

section ProjectedTrueSegmentation

variable {n : ℤ} {n_det : ℕ} {κ : ℕ}

/-- The boundary sequence `\tau^{\star, \mathrm{det}}_r := \mathrm{countLe}(\tau^\star_r)` of the
projected true segmentation on the detection set `⟦1, n_{\mathrm{det}}⟧`. -/
def HoldoutSplit.projTrueSegPts (H : HoldoutSplit n n_det) (τ : Segmentation n κ) (r : ℕ) : ℤ :=
  H.countLe (τ.pts r)

/-- Under the minimal coverage condition, each segment `r < \kappa^\star` satisfies
`\tau^{\star, \mathrm{det}}_{r+1} - \tau^{\star, \mathrm{det}}_r =
\mathrm{Card}(I_{\mathrm{det}}^{(r)})`. -/
theorem HoldoutSplit.projTrueSegPts_succ_sub_eq_card_detSegSet (H : HoldoutSplit n n_det)
    (τ : Segmentation n κ) {r : ℕ} (hr : r < κ) :
    H.projTrueSegPts τ (r + 1) - H.projTrueSegPts τ r = ((H.detSegSet τ r).card : ℤ) := by
  unfold HoldoutSplit.projTrueSegPts
  have hcount_le := H.countLe_mono (τ.monoOn (Nat.le_add_right r 1) (Nat.succ_le_of_lt hr))
  have hb₁ := H.countLe_bounds (τ.pts r)
  have hb₂ := H.countLe_bounds (τ.pts (r + 1))
  have hEq : H.detSegSet τ r =
      (Finset.Icc (H.countLe (τ.pts r) + 1) (H.countLe (τ.pts (r + 1)))).image H.j := by
    ext x; rw [HoldoutSplit.mem_detSegSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨hxdet, hx₁, hx₂⟩
      rcases Finset.mem_image.mp hxdet with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hk_gt : H.countLe (τ.pts r) < k := by
        by_contra hge; push Not at hge
        have := (H.j_le_iff_le_countLe hk.1 hk.2 (τ.pts r)).mpr hge; omega
      have hk_le := (H.j_le_iff_le_countLe hk.1 hk.2 (τ.pts (r + 1))).mp hx₂
      exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hk₁ : 1 ≤ k := by omega
      have hk₂ : k ≤ (n_det : ℤ) := hk.2.trans hb₂.2
      have hgt : τ.pts r < H.j k := by
        by_contra hle'; push Not at hle'
        have := (H.j_le_iff_le_countLe hk₁ hk₂ (τ.pts r)).mp hle'; omega
      exact ⟨H.j_mem_detSet hk₁ hk₂, by omega,
        (H.j_le_iff_le_countLe hk₁ hk₂ (τ.pts (r + 1))).mpr hk.2⟩
  rw [hEq, Finset.card_image_of_injective _ H.strictMono.injective, Int.card_Icc]; omega

/-- The projected true segmentation `\tau^{\star, \mathrm{det}}` of `⟦1, n_{\mathrm{det}}⟧` into
`\kappa^\star` segments. -/
def HoldoutSplit.projTrueSeg (H : HoldoutSplit n n_det) (τ : Segmentation n κ)
    (hcov : H.HasMinimalCoverage τ) : Segmentation (n_det : ℤ) κ where
  pts := H.projTrueSegPts τ
  pts_zero := by change H.countLe (τ.pts 0) = 0; rw [τ.pts_zero, H.countLe_zero]
  pts_last := by change H.countLe (τ.pts κ) = (n_det : ℤ); rw [τ.pts_last, H.countLe_last]
  strictMonoOn := by
    intro a b hab hb
    have hstep : ∀ r < κ, H.projTrueSegPts τ r < H.projTrueSegPts τ (r + 1) := by
      intro r hr
      have hsub := H.projTrueSegPts_succ_sub_eq_card_detSegSet τ hr
      have hpos : 0 < ((H.detSegSet τ r).card : ℤ) :=
        Int.natCast_pos.mpr (hcov.2 r hr).card_pos
      omega
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep a (Nat.lt_of_succ_le hb)
      · exact lt_trans (ih hlt (Nat.le_of_succ_le hb)) (hstep m (Nat.lt_of_succ_le hb))

@[simp, grind =]
theorem HoldoutSplit.projTrueSeg_pts (H : HoldoutSplit n n_det) (τ : Segmentation n κ)
    (hcov : H.HasMinimalCoverage τ) (r : ℕ) :
    (H.projTrueSeg τ hcov).pts r = H.countLe (τ.pts r) :=
  rfl

/-- Defining relation for the projected true segmentation: for every
`0 ≤ r ≤ \kappa^\star - 1`, `j_{\tau^{\star, \mathrm{det}}_r + 1} = \pi^+(\tau^\star_r + 1)`. -/
theorem HoldoutSplit.j_projTrueSegPts_add_one_eq_piPlus (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r < κ) :
    H.j ((H.projTrueSeg τ hcov).pts r + 1) = H.piPlus (τ.pts r + 1) := by
  rcases hcov.2 r hr with ⟨x₀, hx₀⟩
  rw [HoldoutSplit.mem_detSegSet_iff] at hx₀
  have hpi := (H.piPlus_eq_j_countLe_sub_one_add_one hx₀.1 hx₀.2.1).2.1
  have hsim : τ.pts r + 1 - 1 = τ.pts r := by omega
  simpa [hsim] using hpi.symm

/-- Under the minimal coverage condition, for every integer `r` with `0 ≤ r ≤ \kappa^\star`,
`j_{\tau^{\star, \mathrm{det}}_r} = \pi^-(\tau^\star_r)`. -/
theorem HoldoutSplit.j_projTrueSegPts_eq_piMinus (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r ≤ κ) :
    H.j ((H.projTrueSeg τ hcov).pts r) = H.piMinus (τ.pts r) :=
  (H.piMinus_eq_j_countLe (τ.pts_bounds hr).1).symm

/-- For every `r ≤ \kappa^\star`, `j_{\tau^{\star, \mathrm{det}}_r} \le \tau^\star_r`. -/
theorem HoldoutSplit.j_projTrueSegPts_le_truePts (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r ≤ κ) :
    H.j ((H.projTrueSeg τ hcov).pts r) ≤ τ.pts r :=
  H.j_countLe_le (τ.pts_bounds hr).1

/-- For every `r < \kappa^\star`, `\tau^\star_r + 1 \le j_{\tau^{\star, \mathrm{det}}_r + 1}`. -/
theorem HoldoutSplit.truePts_add_one_le_j_projTrueSegPts_add_one (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r < κ) :
    τ.pts r + 1 ≤ H.j ((H.projTrueSeg τ hcov).pts r + 1) := by
  rw [H.j_projTrueSegPts_add_one_eq_piPlus hcov hr]
  exact ((H.mem_detSegSet_iff τ r _).mp (H.piPlus_mem_detSegSet hcov hr).1).2.1

/-- The minimal segment length of `\tau^{\star, \mathrm{det}}` equals
`n_{\mathrm{det}} \underline{\Lambda}_{\tau^\star}^{\mathrm{det}} =
\min_r \mathrm{Card}(I_{\mathrm{det}}^{(r)})`. -/
theorem HoldoutSplit.projTrueSeg_minSegLen_eq_minDetSegCard (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) :
    (H.projTrueSeg τ hcov).minSegLen = H.minDetSegCard τ := by
  have hne₁ : (Finset.Icc 1 κ).Nonempty := Finset.nonempty_Icc.mpr hcov.1
  have hne₂ : (Finset.range κ).Nonempty := Finset.nonempty_range_iff.mpr (by have := hcov.1; omega)
  rw [Segmentation.minSegLen_def, HoldoutSplit.minDetSegCard,
    dite_eq_left_of_eq_true (eq_true hne₁), dite_eq_left_of_eq_true (eq_true hne₂)]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro r hr; rw [Finset.mem_range] at hr
    have hle := Finset.inf'_le (s := Finset.Icc 1 κ)
      (f := fun i ↦ (H.projTrueSeg τ hcov).pts i - (H.projTrueSeg τ hcov).pts (i - 1))
      (b := r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact hle.trans (H.projTrueSegPts_succ_sub_eq_card_detSegSet τ hr).le
  · rw [Finset.le_inf'_iff]
    intro i hi; rw [Finset.mem_Icc] at hi
    have hle := Finset.inf'_le (s := Finset.range κ)
      (f := fun r ↦ ((H.detSegSet τ r).card : ℤ))
      (b := i - 1) (Finset.mem_range.mpr (by omega : i - 1 < κ))
    have hsub := H.projTrueSegPts_succ_sub_eq_card_detSegSet τ (r := i - 1) (by omega)
    rw [Nat.sub_add_cancel hi.1] at hsub
    exact hle.trans hsub.symm.le

/-- Under the minimal coverage condition, every projected detection segment
`⟦\tau^{\star, \mathrm{det}}_r + 1, \tau^{\star, \mathrm{det}}_{r+1}⟧` for
`0 ≤ r ≤ \kappa^\star - 1` is nonempty. -/
theorem HoldoutSplit.projTrueSeg_segmentZero_nonempty (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r < κ) :
    ((H.projTrueSeg τ hcov).segmentZero r).Nonempty :=
  (H.projTrueSeg τ hcov).segmentZero_nonempty hr

/-- Every detection index `j_k` for
`k ∈ ⟦\tau^{\star, \mathrm{det}}_r + 1, \tau^{\star, \mathrm{det}}_{r+1}⟧` lies in
`I_{\mathrm{det}}^{(r)} \subseteq ⟦\tau^\star_r + 1, \tau^\star_{r+1}⟧`. -/
theorem HoldoutSplit.j_mem_detSegSet_of_mem_projTrueSeg_segmentZero (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r < κ)
    {k : ℤ} (hk : k ∈ (H.projTrueSeg τ hcov).segmentZero r) :
    H.j k ∈ H.detSegSet τ r := by
  have hkIcc := Finset.mem_Icc.mp ((H.projTrueSeg τ hcov).segmentZero_subset_Icc hr hk)
  rw [Segmentation.mem_segmentZero_iff] at hk
  rw [HoldoutSplit.mem_detSegSet_iff]
  exact ⟨H.j_mem_detSet hkIcc.1 hkIcc.2,
    (H.truePts_add_one_le_j_projTrueSegPts_add_one hcov hr).trans (H.mono hk.1),
    (H.mono hk.2).trans (H.j_projTrueSegPts_le_truePts hcov (Nat.succ_le_of_lt hr))⟩

/-- Under the minimal coverage condition, for every `0 ≤ r ≤ \kappa^\star - 1`, the reindexed
detection observations `\widetilde{Z}_k := Z_{j_k}` for
`k ∈ ⟦\tau^{\star, \mathrm{det}}_r + 1, \tau^{\star, \mathrm{det}}_{r+1}⟧` are mutually independent
and identically distributed with marginal law `P_{(r+1)}^\phi`. -/
theorem HoldoutSplit.reindexedDetObs_iIndepFun_and_map_eq
    {Ω XSpace ZSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace XSpace] [MeasurableSpace ZSpace]
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (H : HoldoutSplit n n_det)
    (hcov : H.HasMinimalCoverage M.trueSeg)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ) {r : ℕ} (hr : r < κ) :
    iIndepFun (fun k : ↥((H.projTrueSeg M.trueSeg hcov).segmentZero r) ↦
      M.projObs ϕ (H.j k.1)) μ ∧
    ∀ k ∈ (H.projTrueSeg M.trueSeg hcov).segmentZero r,
      Measure.map (M.projObs ϕ (H.j k)) μ = M.projLaw ϕ (r + 1) := by
  have hj_mem : ∀ k : ↥((H.projTrueSeg M.trueSeg hcov).segmentZero r),
      H.j k.1 ∈ Finset.Icc 1 n := fun k ↦
    H.detSet_subset_Icc
      ((H.mem_detSegSet_iff M.trueSeg r _).mp
        (H.j_mem_detSegSet_of_mem_projTrueSeg_segmentZero hcov hr k.2)).1
  let emb : ↥((H.projTrueSeg M.trueSeg hcov).segmentZero r) → ↥(Finset.Icc 1 n) :=
    fun k ↦ ⟨H.j k.1, hj_mem k⟩
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦
    Subtype.ext (H.strictMono.injective (congrArg Subtype.val h))
  refine ⟨(M.indep_obs.precomp hemb_inj).comp (fun _ ↦ ϕ) (fun _ ↦ hϕ), fun k hk ↦ ?_⟩
  have hk_det := (H.mem_detSegSet_iff M.trueSeg r _).mp
    (H.j_mem_detSegSet_of_mem_projTrueSeg_segmentZero hcov hr hk)
  have hseg : H.j k ∈ M.trueSeg.segment (r + 1) := by
    rw [Segmentation.mem_segment_iff]; simpa using hk_det.2
  have hcomp : Measure.map (M.projObs ϕ (H.j k)) μ =
      Measure.map ϕ (Measure.map (M.obs (H.j k)) μ) :=
    (Measure.map_map hϕ (M.measurable_obs (H.j k))).symm
  rw [hcomp, M.map_obs_eq (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (H.j k) hseg]
  rfl

end ProjectedTrueSegmentation

/-! ### 3. Detection Gap Bound and Hold-Out Inference Segments -/

section AttributionBounds

variable {n : ℤ} {n_det : ℕ} {κ : ℕ}

/-- Maximum gap `q_{\mathrm{det}} := \max_{0 \le i \le n_{\mathrm{det}} - 1} (j_{i+1} - j_i - 1)`
between consecutive detection indices (with `j_0 = 0`). -/
def HoldoutSplit.maxGap (H : HoldoutSplit n n_det) : ℤ :=
  if h : (Finset.Icc (0 : ℤ) ((n_det : ℤ) - 1)).Nonempty then
    (Finset.Icc (0 : ℤ) ((n_det : ℤ) - 1)).sup' h (fun i ↦ H.j (i + 1) - H.j i - 1)
  else 0

/-- Total-series localization error bound
`\delta_n^{\mathrm{tot}} := (q_{\mathrm{det}} + 1) \delta_{n_{\mathrm{det}}}`. -/
def HoldoutSplit.totLocBound (H : HoldoutSplit n n_det) (δ_det : ℤ) : ℤ :=
  (H.maxGap + 1) * δ_det

theorem HoldoutSplit.maxGap_nonneg (H : HoldoutSplit n n_det) : 0 ≤ H.maxGap := by
  by_cases h : (Finset.Icc (0 : ℤ) ((n_det : ℤ) - 1)).Nonempty
  · rw [HoldoutSplit.maxGap, dite_eq_left_of_eq_true (eq_true h)]
    rcases h with ⟨i, hi⟩
    have hlt : H.j i < H.j (i + 1) := H.strictMono (by omega)
    exact (by omega : 0 ≤ H.j (i + 1) - H.j i - 1).trans
      (Finset.le_sup' (fun i ↦ H.j (i + 1) - H.j i - 1) hi)
  · rw [HoldoutSplit.maxGap, dite_eq_right_of_eq_false (eq_false h)]

/-- Every consecutive gap `j_{i+1} - j_i` for `0 ≤ i ≤ n_det - 1` is at most
`q_{\mathrm{det}} + 1`. -/
theorem HoldoutSplit.j_add_one_sub_j_le (H : HoldoutSplit n n_det) {i : ℤ}
    (hi₁ : 0 ≤ i) (hi₂ : i ≤ (n_det : ℤ) - 1) :
    H.j (i + 1) - H.j i ≤ H.maxGap + 1 := by
  have himem : i ∈ Finset.Icc (0 : ℤ) ((n_det : ℤ) - 1) := Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩
  have hne : (Finset.Icc (0 : ℤ) ((n_det : ℤ) - 1)).Nonempty := ⟨i, himem⟩
  have hsup : H.j (i + 1) - H.j i - 1 ≤ H.maxGap := by
    rw [HoldoutSplit.maxGap, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.le_sup' (fun i ↦ H.j (i + 1) - H.j i - 1) himem
  omega

/-- For `0 ≤ a ≤ b ≤ n_det`, `j_b - j_a ≤ (q_{\mathrm{det}} + 1)(b - a)`. -/
theorem HoldoutSplit.j_sub_le_maxGap_add_one_mul (H : HoldoutSplit n n_det) {a b : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (n_det : ℤ)) :
    H.j b - H.j a ≤ (H.maxGap + 1) * (b - a) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb_eq : b = a + (m : ℤ) := by omega
  subst hb_eq
  clear hm hab
  rw [add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := H.j_add_one_sub_j_le (i := a + (m : ℤ)) (by omega) (by omega)
    have hih : H.j (a + (m : ℤ)) - H.j a ≤ (H.maxGap + 1) * (m : ℤ) := ih (by omega)
    push_cast
    calc
      H.j (a + ((m : ℤ) + 1)) - H.j a =
          (H.j (a + (m : ℤ)) - H.j a) + (H.j (a + (m : ℤ) + 1) - H.j (a + (m : ℤ))) := by ring_nf
      _ ≤ (H.maxGap + 1) * (m : ℤ) + (H.maxGap + 1) := add_le_add hih hstep
      _ = (H.maxGap + 1) * ((m : ℤ) + 1) := by ring

/-- Symmetric spacing bound on detection indices: for all `0 ≤ a, b ≤ n_det`,
`|j_b - j_a| ≤ (q_{\mathrm{det}} + 1) |b - a|`. -/
theorem HoldoutSplit.abs_j_sub_le_maxGap_add_one_mul (H : HoldoutSplit n n_det) {a b : ℤ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ (n_det : ℤ)) (hb₀ : 0 ≤ b) (hb₁ : b ≤ (n_det : ℤ)) :
    |H.j b - H.j a| ≤ (H.maxGap + 1) * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (H.mono hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact H.j_sub_le_maxGap_add_one_mul ha₀ hab hb₁
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (H.mono hba)),
      abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact H.j_sub_le_maxGap_add_one_mul hb₀ hba ha₁

/-- Exact detection projection framing: for every `0 ≤ r ≤ \kappa^\star - 1`,
`0 ≤ \tau^\star_r - j_{\tau^{\star, \mathrm{det}}_r} ≤ q_{\mathrm{det}}`. -/
theorem HoldoutSplit.true_sub_j_projTrueSegPts_bounds (H : HoldoutSplit n n_det)
    {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ) {r : ℕ} (hr : r < κ) :
    0 ≤ τ.pts r - H.j ((H.projTrueSeg τ hcov).pts r) ∧
      τ.pts r - H.j ((H.projTrueSeg τ hcov).pts r) ≤ H.maxGap := by
  have hle := H.j_projTrueSegPts_le_truePts hcov (Nat.le_of_lt hr)
  have hge := H.truePts_add_one_le_j_projTrueSegPts_add_one hcov hr
  have hr_bounds := (H.projTrueSeg τ hcov).pts_bounds (Nat.le_of_lt hr)
  have hr_lt : (H.projTrueSeg τ hcov).pts r < (n_det : ℤ) := by
    simpa [(H.projTrueSeg τ hcov).pts_last] using (H.projTrueSeg τ hcov).strictMonoOn hr le_rfl
  have hgap := H.j_add_one_sub_j_le hr_bounds.1 (by omega)
  omega

/-- Total-series localization error bounds: under minimal coverage, detection localization
`d_\infty^{(1)}(\tau^{\star, \mathrm{det}}, \hat{\tau}^{\mathrm{det}})
\le \delta_{n_{\mathrm{det}}}`, and minimal spacing on the detection set, for every
`1 ≤ r ≤ \kappa^\star - 1`,
`-\delta_n^{\mathrm{tot}} \le \tau^\star_r - j_{\hat{\tau}^{\mathrm{det}}_r} \le
\delta_n^{\mathrm{tot}} + q_{\mathrm{det}}`. -/
theorem HoldoutSplit.neg_totLocBound_le_and_le_totLocBound_add_maxGap
    (H : HoldoutSplit n n_det) {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ)
    (hat_τ : Segmentation (n_det : ℤ) κ) {δ_det : ℤ}
    (hκ : 2 ≤ κ)
    (hdist : oneSidedSegDist (H.projTrueSeg τ hcov) hat_τ ≤ δ_det)
    (hspace : HasMinimalSpacing (H.projTrueSeg τ hcov) δ_det)
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ κ - 1) :
    -H.totLocBound δ_det ≤ τ.pts r - H.j (hat_τ.pts r) ∧
      τ.pts r - H.j (hat_τ.pts r) ≤ H.totLocBound δ_det + H.maxGap := by
  have hr_lt : r < κ := by omega
  have hloc := abs_true_sub_est_le_of_minimalSpacing (H.projTrueSeg τ hcov) hat_τ hκ hdist
    hspace hr₁ hr₂
  have hb_true := (H.projTrueSeg τ hcov).pts_bounds (Nat.le_of_lt hr_lt)
  have hb_hat := hat_τ.pts_bounds (Nat.le_of_lt hr_lt)
  have hspacing := H.abs_j_sub_le_maxGap_add_one_mul hb_true.1 hb_true.2 hb_hat.1 hb_hat.2
  rw [abs_sub_comm (hat_τ.pts r)] at hspacing
  have hq : 0 ≤ H.maxGap + 1 := by have := H.maxGap_nonneg; omega
  have hj_diff :
      |H.j ((H.projTrueSeg τ hcov).pts r) - H.j (hat_τ.pts r)| ≤ H.totLocBound δ_det := by
    rw [abs_sub_comm]
    exact hspacing.trans (mul_le_mul_of_nonneg_left hloc hq)
  have hframe := H.true_sub_j_projTrueSegPts_bounds hcov hr_lt
  have habs := abs_le.mp hj_diff
  omega

/-- Left hold-out inference segment `S_{i_0}^{-, \mathrm{inf}}`. -/
def HoldoutSplit.holdoutLeftSegment (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) : Finset ℤ :=
  let L := H.j (hat_τ.pts (i₀ - 1)) + 1 +
    if i₀ - 1 ≠ 0 then H.totLocBound δ_det + H.maxGap else 0
  let R := H.j (hat_τ.pts i₀ + 1) - 1
  Finset.Icc L R ∩ H.infSet

/-- Right hold-out inference segment `S_{i_0}^{+, \mathrm{inf}}`. -/
def HoldoutSplit.holdoutRightSegment (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) : Finset ℤ :=
  let L := H.j (hat_τ.pts i₀ + 1)
  let R := H.j (hat_τ.pts (i₀ + 1)) -
    if i₀ + 1 ≠ κ then H.totLocBound δ_det else 0
  Finset.Icc L R ∩ H.infSet

/-- The left and right hold-out inference segments `S_{i_0}^{-, \mathrm{inf}}` and
`S_{i_0}^{+, \mathrm{inf}}` are always disjoint. -/
theorem HoldoutSplit.disjoint_holdoutLeft_holdoutRight (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) :
    Disjoint (H.holdoutLeftSegment hat_τ δ_det i₀) (H.holdoutRightSegment hat_τ δ_det i₀) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [HoldoutSplit.holdoutLeftSegment, HoldoutSplit.holdoutRightSegment,
    Finset.mem_inter, Finset.mem_Icc] at hx₁ hx₂
  omega

/-- Both hold-out inference segments are contained in `I_{\mathrm{inf}}`. -/
theorem HoldoutSplit.holdoutLeftSegment_subset_infSet (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) :
    H.holdoutLeftSegment hat_τ δ_det i₀ ⊆ H.infSet :=
  Finset.inter_subset_right

theorem HoldoutSplit.holdoutRightSegment_subset_infSet (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) :
    H.holdoutRightSegment hat_τ δ_det i₀ ⊆ H.infSet :=
  Finset.inter_subset_right

/-- Containment of hold-out inference segments in the true two-segment window: under minimal
coverage, detection localization, and minimal spacing on the detection set, every index
`j \in S_{i_0}^{-, \mathrm{inf}} \cup S_{i_0}^{+, \mathrm{inf}}` lies in
`⟦\tau^\star_{i_0 - 1} + 1, \tau^\star_{i_0 + 1}⟧`. -/
theorem HoldoutSplit.holdoutSegments_subset_trueWindow
    (H : HoldoutSplit n n_det) {τ : Segmentation n κ} (hcov : H.HasMinimalCoverage τ)
    (hat_τ : Segmentation (n_det : ℤ) κ) {δ_det : ℤ}
    (hκ : 2 ≤ κ) (hδ : 0 ≤ δ_det)
    (hdist : oneSidedSegDist (H.projTrueSeg τ hcov) hat_τ ≤ δ_det)
    (hspace : HasMinimalSpacing (H.projTrueSeg τ hcov) δ_det)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1) :
    H.holdoutLeftSegment hat_τ δ_det i₀ ∪ H.holdoutRightSegment hat_τ δ_det i₀ ⊆
      Finset.Icc (τ.pts (i₀ - 1) + 1) (τ.pts (i₀ + 1)) := by
  have hi₀_lt : i₀ < κ := by omega
  have hloc_bounds := abs_le.mp
    (abs_true_sub_est_le_of_minimalSpacing (H.projTrueSeg τ hcov) hat_τ hκ hdist hspace hi₀₁ hi₀₂)
  have hmargin : δ_det ≤ separabilityMargin κ δ_det := le_separabilityMargin hδ
  have hmin_ge : separabilityMargin κ δ_det + 1 ≤ (H.projTrueSeg τ hcov).minSegLen := by
    rw [hasMinimalSpacing_iff] at hspace; omega
  intro x hx
  rw [Finset.mem_union] at hx
  rw [Finset.mem_Icc]
  rcases hx with hxL | hxR
  · dsimp only [HoldoutSplit.holdoutLeftSegment] at hxL
    rw [Finset.mem_inter, Finset.mem_Icc] at hxL
    refine ⟨?_, ?_⟩
    · by_cases hi₀1 : i₀ - 1 = 0
      · simp only [ne_eq, hi₀1, not_true_eq_false, ite_false, hat_τ.pts_zero, H.j_zero] at hxL
        rw [hi₀1, τ.pts_zero]; omega
      · simp only [ne_eq, hi₀1, not_false_eq_true, ite_true] at hxL
        have hlem7 := (H.neg_totLocBound_le_and_le_totLocBound_add_maxGap hcov hat_τ hκ hdist hspace
          (r := i₀ - 1) (by omega) (by omega)).2
        omega
    · have hseg_right := (H.projTrueSeg τ hcov).minSegLen_le_succ_sub hi₀_lt
      have hj_le := H.mono (by omega : hat_τ.pts i₀ + 1 ≤ (H.projTrueSeg τ hcov).pts (i₀ + 1))
      have htrue_le := H.j_projTrueSegPts_le_truePts hcov (r := i₀ + 1) (by omega)
      omega
  · dsimp only [HoldoutSplit.holdoutRightSegment] at hxR
    rw [Finset.mem_inter, Finset.mem_Icc] at hxR
    refine ⟨?_, ?_⟩
    · have hseg_left := (H.projTrueSeg τ hcov).minSegLen_le_sub hi₀₁ (Nat.le_of_lt hi₀_lt)
      have hj_ge := H.mono
        (by omega : (H.projTrueSeg τ hcov).pts (i₀ - 1) + 1 ≤ hat_τ.pts i₀ + 1)
      have htrue_ge := H.truePts_add_one_le_j_projTrueSegPts_add_one hcov (r := i₀ - 1) (by omega)
      omega
    · by_cases hi₀κ : i₀ + 1 = κ
      · simp only [ne_eq, hi₀κ, not_true_eq_false, ite_false, hat_τ.pts_last] at hxR
        rw [hi₀κ, τ.pts_last]; have := H.j_last_le; omega
      · simp only [ne_eq, hi₀κ, not_false_eq_true, ite_true] at hxR
        have hlem7 := (H.neg_totLocBound_le_and_le_totLocBound_add_maxGap hcov hat_τ hκ hdist hspace
          (r := i₀ + 1) (by omega) (by omega)).1
        omega

/-- Mechanical emptiness of the left hold-out inference segment under a severe spacing violation:
if `i_0 > 1` (`i_0 < \kappa`) and `\hat{\tau}^{\mathrm{det}}_{i_0} -
\hat{\tau}^{\mathrm{det}}_{i_0 - 1} \le \delta_{n_{\mathrm{det}}}`, then
`S_{i_0}^{-, \mathrm{inf}} = \emptyset`. -/
theorem HoldoutSplit.holdoutLeftSegment_eq_empty_of_spacing_violation (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) {δ_det : ℤ} {i₀ : ℕ}
    (hi₀₁ : 1 < i₀) (hi₀₂ : i₀ < κ)
    (hviol : hat_τ.pts i₀ - hat_τ.pts (i₀ - 1) ≤ δ_det) :
    H.holdoutLeftSegment hat_τ δ_det i₀ = ∅ := by
  have hprev_bounds := hat_τ.pts_bounds (i := i₀ - 1) (by omega)
  have hsucc_le : hat_τ.pts i₀ + 1 ≤ (n_det : ℤ) := by
    have hlt := hat_τ.strictMonoOn (Nat.lt_add_one i₀) (by omega)
    have hbd := (hat_τ.pts_bounds (i := i₀ + 1) (by omega)).2
    omega
  have hle : hat_τ.pts (i₀ - 1) ≤ hat_τ.pts i₀ + 1 := by
    have hlt := hat_τ.strictMonoOn (by omega : i₀ - 1 < i₀) (Nat.le_of_lt hi₀₂)
    omega
  have hspan := H.j_sub_le_maxGap_add_one_mul hprev_bounds.1 hle hsucc_le
  have hq : 0 ≤ H.maxGap + 1 := by have := H.maxGap_nonneg; omega
  have hbound : H.j (hat_τ.pts i₀ + 1) - H.j (hat_τ.pts (i₀ - 1)) ≤
      H.totLocBound δ_det + H.maxGap + 1 := by
    rw [HoldoutSplit.totLocBound]
    have hmul : (H.maxGap + 1) * (hat_τ.pts i₀ + 1 - hat_τ.pts (i₀ - 1)) ≤
        (H.maxGap + 1) * (δ_det + 1) :=
      mul_le_mul_of_nonneg_left (by omega) hq
    linarith
  have hne0 : i₀ - 1 ≠ 0 := by omega
  ext x
  simp only [HoldoutSplit.holdoutLeftSegment, hne0, ne_eq, not_false_eq_true, ↓reduceIte,
    Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
  intro hx _
  omega

/-- Mechanical emptiness of the right hold-out inference segment under a severe spacing violation:
if `i_0 + 1 < \kappa` with `\hat{\tau}^{\mathrm{det}}_{i_0 + 1} - \hat{\tau}^{\mathrm{det}}_{i_0}
\le \delta_{n_{\mathrm{det}}}`, then `S_{i_0}^{+, \mathrm{inf}} = \emptyset`. -/
theorem HoldoutSplit.holdoutRightSegment_eq_empty_of_spacing_violation (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) {δ_det : ℤ} {i₀ : ℕ}
    (hi₀₂ : i₀ + 1 < κ)
    (hviol : hat_τ.pts (i₀ + 1) - hat_τ.pts i₀ ≤ δ_det) :
    H.holdoutRightSegment hat_τ δ_det i₀ = ∅ := by
  have hi₀_bounds := hat_τ.pts_bounds (i := i₀) (by omega)
  have hnext_bounds := hat_τ.pts_bounds (i := i₀ + 1) (by omega)
  have hstep : hat_τ.pts i₀ + 1 ≤ hat_τ.pts (i₀ + 1) := by
    have hlt := hat_τ.strictMonoOn (Nat.lt_add_one i₀) (by omega)
    omega
  have hspan := H.j_sub_le_maxGap_add_one_mul (by omega) hstep hnext_bounds.2
  have hq : 0 ≤ H.maxGap + 1 := by have := H.maxGap_nonneg; omega
  have hbound : H.j (hat_τ.pts (i₀ + 1)) - H.j (hat_τ.pts i₀ + 1) < H.totLocBound δ_det := by
    rw [HoldoutSplit.totLocBound]
    have hmul : (H.maxGap + 1) * (hat_τ.pts (i₀ + 1) - (hat_τ.pts i₀ + 1)) ≤
        (H.maxGap + 1) * (δ_det - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hq
    have hq_pos : 0 < H.maxGap + 1 := by have := H.maxGap_nonneg; omega
    nlinarith
  have hneκ : i₀ + 1 ≠ κ := by omega
  ext x
  simp only [HoldoutSplit.holdoutRightSegment, hneκ, ne_eq, not_false_eq_true, ↓reduceIte,
    Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
  intro hx _
  omega

end AttributionBounds

/-! ### 4. Hold-Out Global Test and Type I Error Control -/

section HoldoutTest

variable {Ω XSpace ZSpace : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace XSpace] [MeasurableSpace ZSpace] {n : ℤ} {n_det : ℕ} {κ : ℕ}

/-- Restriction of the observed time series `(X_t)` to the detection indices
`t \in I_{\mathrm{det}}`. -/
def HoldoutSplit.detSample (H : HoldoutSplit n n_det)
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ω : Ω) : ↥H.detSet → XSpace :=
  fun t ↦ M.obs t.1 ω

/-- Restriction of the observed time series `(X_t)` to the inference indices
`t \in I_{\mathrm{inf}}`. -/
def HoldoutSplit.infSample (H : HoldoutSplit n n_det)
    (M : SegmentedTimeSeries Ω μ XSpace n κ) (ω : Ω) : ↥H.infSet → XSpace :=
  fun t ↦ M.obs t.1 ω

theorem HoldoutSplit.measurable_detSample (H : HoldoutSplit n n_det)
    (M : SegmentedTimeSeries Ω μ XSpace n κ) :
    Measurable (H.detSample M) :=
  Measurable.of_eval (fun t ↦ M.measurable_obs t.1)

theorem HoldoutSplit.measurable_infSample (H : HoldoutSplit n n_det)
    (M : SegmentedTimeSeries Ω μ XSpace n κ) :
    Measurable (H.infSample M) :=
  Measurable.of_eval (fun t ↦ M.measurable_obs t.1)

/-- Because `I_{\mathrm{det}}` and `I_{\mathrm{inf}}` are disjoint subsets of `⟦1, n⟧`, the
detection sample `(X_t)_{t \in I_{\mathrm{det}}}` and the inference sample
`(X_t)_{t \in I_{\mathrm{inf}}}` are mutually independent. -/
theorem HoldoutSplit.indepFun_detSample_infSample (H : HoldoutSplit n n_det)
    (M : SegmentedTimeSeries Ω μ XSpace n κ) :
    IndepFun (H.detSample M) (H.infSample M) μ := by
  let S : Finset ↥(Finset.Icc 1 n) := Finset.univ.filter (fun t ↦ t.1 ∈ H.detSet)
  let T : Finset ↥(Finset.Icc 1 n) := Finset.univ.filter (fun t ↦ t.1 ∈ H.infSet)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro t htS htT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at htS htT
    exact Finset.disjoint_left.mp H.disjoint_detSet_infSet htS htT
  have hind := M.indep_obs.indepFun_finset S T hST (fun t ↦ M.measurable_obs t.1)
  let φ : (↥S → XSpace) → (↥H.detSet → XSpace) := fun f t ↦
    f ⟨⟨t.1, H.detSet_subset_Icc t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
  let ψ : (↥T → XSpace) → (↥H.infSet → XSpace) := fun g t ↦
    g ⟨⟨t.1, H.infSet_subset_Icc t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
  have hφ : Measurable φ := Measurable.of_eval (fun _ ↦ measurable_pi_apply _)
  have hψ : Measurable ψ := Measurable.of_eval (fun _ ↦ measurable_pi_apply _)
  exact hind.comp hφ hψ

/-- High-probability change-point detection and localization event `\widetilde{\Omega}_{\alpha_0}`
on the detection subsample `(X_t)_{t \in I_{\mathrm{det}}}`. -/
structure HoldoutDetection
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det) (hcov : H.HasMinimalCoverage M.trueSeg)
    (α₀ : ℝ) (δ_det : ℤ) where
  /-- Non-negative localization error bound `\delta_{n_{\mathrm{det}}} \ge 0`. -/
  δ_det_nonneg : 0 ≤ δ_det
  /-- High-probability detection event `\widetilde{\Omega}_{\alpha_0}`. -/
  event : Set Ω
  /-- Measurability of `\widetilde{\Omega}_{\alpha_0}`. -/
  measurableSet_event : MeasurableSet event
  /-- Probability bound `\mathbb{P}(\widetilde{\Omega}_{\alpha_0}^c) \le \alpha_0`. -/
  prob_compl_le : μ.real eventᶜ ≤ α₀
  /-- Estimated number of segments `\widehat{\kappa}^{\mathrm{det}}(\omega)`. -/
  estKappa : Ω → ℕ
  /-- Estimated segmentation `\hat{\tau}^{\mathrm{det}}(\omega)` of `⟦1, n_{\mathrm{det}}⟧`. -/
  estSeg : Ω → Segmentation (n_det : ℤ) κ
  /-- On `\widetilde{\Omega}_{\alpha_0}`, `\widehat{\kappa}^{\mathrm{det}} = \kappa^\star`. -/
  estKappa_eq : ∀ ω ∈ event, estKappa ω = κ
  /-- On `\widetilde{\Omega}_{\alpha_0}`,
  `d_\infty^{(1)}(\tau^{\star, \mathrm{det}}, \hat{\tau}^{\mathrm{det}}) \le
  \delta_{n_{\mathrm{det}}}`. -/
  dist_le : ∀ ω ∈ event, oneSidedSegDist (H.projTrueSeg M.trueSeg hcov) (estSeg ω) ≤ δ_det
  /-- Detection-only dependence of `\widetilde{\Omega}_{\alpha_0}`: the event factors measurably
  through `(X_t)_{t \in I_{\mathrm{det}}}`. -/
  event_from_det : ∃ E : Set (↥H.detSet → XSpace),
    MeasurableSet E ∧ event = H.detSample M ⁻¹' E
  /-- Detection-only dependence of `\hat{\tau}^{\mathrm{det}}`: each boundary coordinate
  `(\hat{\tau}^{\mathrm{det}}_r)` factors measurably through `(X_t)_{t \in I_{\mathrm{det}}}`. -/
  pts_from_det : ∀ r ≤ κ, ∀ v : ℤ, ∃ E : Set (↥H.detSet → XSpace),
    MeasurableSet E ∧ {ω | (estSeg ω).pts r = v} = H.detSample M ⁻¹' E

/-- Global hold-out attribution test statistic. -/
def holdoutStat (T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ)
    (H : HoldoutSplit n n_det) (hat_τ : Segmentation (n_det : ℤ) κ)
    (δ_det : ℤ) (i₀ : ℕ) (z : ℤ → ZSpace) : ℕ :=
  T (H.holdoutLeftSegment hat_τ δ_det i₀) (H.holdoutRightSegment hat_τ δ_det i₀) z

private def rawHoldoutLeftSeg (H : HoldoutSplit n n_det) (δ_det : ℤ) (i₀ : ℕ) (a b : ℤ) :
    Finset ℤ :=
  Finset.Icc (H.j a + 1 + if i₀ - 1 ≠ 0 then H.totLocBound δ_det + H.maxGap else 0)
    (H.j (b + 1) - 1) ∩ H.infSet

private def rawHoldoutRightSeg (H : HoldoutSplit n n_det) (δ_det : ℤ) (i₀ κ : ℕ) (b c : ℤ) :
    Finset ℤ :=
  Finset.Icc (H.j (b + 1)) (H.j c - if i₀ + 1 ≠ κ then H.totLocBound δ_det else 0) ∩ H.infSet

private theorem holdoutLeftSegment_eq_raw (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) :
    H.holdoutLeftSegment hat_τ δ_det i₀ =
      rawHoldoutLeftSeg H δ_det i₀ (hat_τ.pts (i₀ - 1)) (hat_τ.pts i₀) :=
  rfl

private theorem holdoutRightSegment_eq_raw (H : HoldoutSplit n n_det)
    (hat_τ : Segmentation (n_det : ℤ) κ) (δ_det : ℤ) (i₀ : ℕ) :
    H.holdoutRightSegment hat_τ δ_det i₀ =
      rawHoldoutRightSeg H δ_det i₀ κ (hat_τ.pts i₀) (hat_τ.pts (i₀ + 1)) :=
  rfl

/-- Any level-`\alpha_1` local two-sample test on a probability space has `\alpha_1 \ge 0`. -/
theorem IsLevelTwoSampleTest.level_nonneg [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁) :
    0 ≤ α₁ := by
  have : IsProbabilityMeasure (M.projLaw ϕ 1) := M.isProbabilityMeasure_projLaw hϕ 1
  have h0 := hT.level_bound μ (M.projObs ϕ) (M.projLaw ϕ 1) ∅ ∅ (Finset.disjoint_empty_left ∅)
    (by intro i hi; simp at hi)
    (M.iIndepFun_projObs_of_subset hϕ (by simp))
    (by intro i hi; simp at hi)
  have hemp : {ω : Ω | T ∅ ∅ (fun i ↦ M.projObs ϕ i ω) = 1} = ∅ := by
    ext ω; simp [hT.eq_zero_of_empty_left]
  rw [hemp, measureReal_empty] at h0
  exact h0

/-- Conditional independence inequality for a single detection event `A` and deterministic
inference segments `S₁, S₂ \subseteq I_{\mathrm{inf}}` contained in the true two-segment window
`⟦\tau^\star_{i_0 - 1} + 1, \tau^\star_{i_0 + 1}⟧`. -/
private theorem measureReal_inter_localTest_le_mul [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀)
    {A : Set Ω} (hA_det : ∃ E : Set (↥H.detSet → XSpace),
      MeasurableSet E ∧ A = H.detSample M ⁻¹' E)
    {S₁ S₂ : Finset ℤ} (hdisj : Disjoint S₁ S₂)
    (hsub_inf : S₁ ∪ S₂ ⊆ H.infSet)
    (hsub_win : S₁ ∪ S₂ ⊆ Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1))) :
    μ.real (A ∩ {ω | T S₁ S₂ (fun i ↦ M.projObs ϕ i ω) = 1}) ≤ α₁ * μ.real A := by
  let B : Set Ω := {ω | T S₁ S₂ (fun i ↦ M.projObs ϕ i ω) = 1}
  have hα₁_nonneg : 0 ≤ α₁ := hT.level_nonneg M hϕ
  by_cases hBne : B.Nonempty
  · rcases hBne with ⟨ω₀, _⟩
    let z₀ : ZSpace := M.projObs ϕ 0 ω₀
    let extPath : (↥H.infSet → XSpace) → (ℤ → ZSpace) :=
      fun y i ↦ if hi : i ∈ H.infSet then ϕ (y ⟨i, hi⟩) else z₀
    have hext_meas : Measurable extPath := by
      refine Measurable.of_eval (fun i ↦ ?_)
      by_cases hi : i ∈ H.infSet
      · have h_eq : (fun y : ↥H.infSet → XSpace ↦ extPath y i) =
            fun y ↦ ϕ (y ⟨i, hi⟩) := by
          ext y; dsimp only [extPath]; exact dite_eq_left_of_eq_true (eq_true hi)
        rw [h_eq]
        exact hϕ.comp (measurable_pi_apply (⟨i, hi⟩ : ↥H.infSet))
      · have h_eq : (fun y : ↥H.infSet → XSpace ↦ extPath y i) = fun _ ↦ z₀ := by
          ext y; dsimp only [extPath]; exact dite_eq_right_of_eq_false (eq_false hi)
        rw [h_eq]
        exact measurable_const
    have hB_eq : B = H.infSample M ⁻¹' (extPath ⁻¹' {z | T S₁ S₂ z = 1}) := by
      ext ω
      change (T S₁ S₂ (fun i ↦ M.projObs ϕ i ω) = 1) ↔
        (T S₁ S₂ (extPath (H.infSample M ω)) = 1)
      have hcongr : T S₁ S₂ (fun i ↦ M.projObs ϕ i ω) =
          T S₁ S₂ (extPath (H.infSample M ω)) := by
        refine hT.congr_on S₁ S₂ _ _ (fun i hi ↦ ?_)
        have hi_inf : i ∈ H.infSet := hsub_inf hi
        simp [extPath, hi_inf, HoldoutSplit.infSample, SegmentedTimeSeries.projObs_apply]
      rw [hcongr]
    rcases hA_det with ⟨EA, hEA_meas, rfl⟩
    let EB : Set (↥H.infSet → XSpace) := extPath ⁻¹' {z | T S₁ S₂ z = 1}
    have hEB_meas : MeasurableSet EB := hext_meas (hT.measurable_reject S₁ S₂)
    have hmul := (H.indepFun_detSample_infSample M).measure_inter_preimage_eq_mul
      EA EB hEA_meas hEB_meas
    have hmul_real : μ.real (H.detSample M ⁻¹' EA ∩ B) =
        μ.real (H.detSample M ⁻¹' EA) * μ.real B := by
      rw [hB_eq, Measure.real, Measure.real, Measure.real, hmul, ENNReal.toReal_mul]
    have hB_le : μ.real B ≤ α₁ :=
      M.prob_twoSampleTest_le_of_localNull hϕ hT hi₀₁ hi₀₂ hnull hdisj
        (Finset.subset_union_left.trans hsub_win)
        (Finset.subset_union_right.trans hsub_win)
    rw [hmul_real, mul_comm]
    exact mul_le_mul_of_nonneg_right hB_le measureReal_nonneg
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    change μ.real (A ∩ B) ≤ α₁ * μ.real A
    rw [hBne, Set.inter_empty, measureReal_empty]
    exact mul_nonneg hα₁_nonneg measureReal_nonneg

/-- General conditional Type I error bound on any detection-measurable event `E₀` upon which the
hold-out inference segments `S_{i_0}^{-, \mathrm{inf}} \cup S_{i_0}^{+, \mathrm{inf}}` lie inside
the true two-segment window `⟦\tau^\star_{i_0 - 1} + 1, \tau^\star_{i_0 + 1}⟧`. -/
private theorem holdout_inter_reject_le_of_window [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det)
    (E₀ : Set Ω)
    (hE₀_det : ∃ E : Set (↥H.detSet → XSpace), MeasurableSet E ∧ E₀ = H.detSample M ⁻¹' E)
    (estSeg : Ω → Segmentation (n_det : ℤ) κ)
    (hpts_det : ∀ r ≤ κ, ∀ v : ℤ, ∃ E : Set (↥H.detSet → XSpace),
      MeasurableSet E ∧ {ω | (estSeg ω).pts r = v} = H.detSample M ⁻¹' E)
    (δ_det : ℤ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hwin_on_E₀ : ∀ ω ∈ E₀,
      H.holdoutLeftSegment (estSeg ω) δ_det i₀ ∪ H.holdoutRightSegment (estSeg ω) δ_det i₀ ⊆
        Finset.Icc (M.trueSeg.pts (i₀ - 1) + 1) (M.trueSeg.pts (i₀ + 1)))
    (hnull : M.LocalNull ϕ i₀) :
    μ.real (E₀ ∩
      {ω | holdoutStat T H (estSeg ω) δ_det i₀ (fun i ↦ M.projObs ϕ i ω) = 1}) ≤ α₁ := by
  let Reject : Set Ω :=
    {ω | holdoutStat T H (estSeg ω) δ_det i₀ (fun i ↦ M.projObs ϕ i ω) = 1}
  let Grid : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 0 (n_det : ℤ) ×ˢ (Finset.Icc 0 (n_det : ℤ) ×ˢ Finset.Icc 0 (n_det : ℤ))
  let cell : ℤ × ℤ × ℤ → Set Ω := fun p ↦
    E₀ ∩ ({ω | (estSeg ω).pts (i₀ - 1) = p.1} ∩
      ({ω | (estSeg ω).pts i₀ = p.2.1} ∩ {ω | (estSeg ω).pts (i₀ + 1) = p.2.2}))
  have hcell_det : ∀ p : ℤ × ℤ × ℤ, ∃ E : Set (↥H.detSet → XSpace),
      MeasurableSet E ∧ cell p = H.detSample M ⁻¹' E := fun p ↦ by
    rcases hE₀_det with ⟨E0, hE0, h0⟩
    rcases hpts_det (i₀ - 1) (by omega) p.1 with ⟨E1, hE1, h1⟩
    rcases hpts_det i₀ (by omega) p.2.1 with ⟨E2, hE2, h2⟩
    rcases hpts_det (i₀ + 1) (by omega) p.2.2 with ⟨E3, hE3, h3⟩
    exact ⟨E0 ∩ (E1 ∩ (E2 ∩ E3)), hE0.inter (hE1.inter (hE2.inter hE3)), by
      simp only [cell, h0, h1, h2, h3, Set.preimage_inter]⟩
  have hcell_meas : ∀ p : ℤ × ℤ × ℤ, MeasurableSet (cell p) := fun p ↦ by
    rcases hcell_det p with ⟨E, hE, hp⟩; rw [hp]; exact (H.measurable_detSample M) hE
  have hcell_disj : Set.Pairwise (Grid : Set (ℤ × ℤ × ℤ))
      (fun p₁ p₂ ↦ Disjoint (cell p₁) (cell p₂)) := by
    intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (Prod.ext (h₁.2.1.symm.trans h₂.2.1)
      (Prod.ext (h₁.2.2.1.symm.trans h₂.2.2.1) (h₁.2.2.2.symm.trans h₂.2.2.2)))
  have hbiUnion_cell : (⋃ p ∈ Grid, cell p) = E₀ := by
    ext ω; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨_, _, hω⟩ ↦ hω.1, fun hω ↦ ⟨((estSeg ω).pts (i₀ - 1),
      (estSeg ω).pts i₀, (estSeg ω).pts (i₀ + 1)), ?_, hω, rfl, rfl, rfl⟩⟩
    simp only [Grid, Finset.mem_product, Finset.mem_Icc]
    exact ⟨(estSeg ω).pts_bounds (by omega), (estSeg ω).pts_bounds (by omega),
      (estSeg ω).pts_bounds (by omega)⟩
  have hinter_eq : ∀ p : ℤ × ℤ × ℤ, cell p ∩ Reject =
      cell p ∩ {ω | T (rawHoldoutLeftSeg H δ_det i₀ p.1 p.2.1)
        (rawHoldoutRightSeg H δ_det i₀ κ p.2.1 p.2.2) (fun i ↦ M.projObs ϕ i ω) = 1} := by
    intro p; ext ω
    refine ⟨fun ⟨hω, hTω⟩ ↦ ⟨hω, ?_⟩, fun ⟨hω, hTω⟩ ↦ ⟨hω, ?_⟩⟩
    · change T (H.holdoutLeftSegment (estSeg ω) δ_det i₀)
        (H.holdoutRightSegment (estSeg ω) δ_det i₀) (fun i ↦ M.projObs ϕ i ω) = 1 at hTω
      rwa [holdoutLeftSegment_eq_raw, holdoutRightSegment_eq_raw,
        hω.2.1, hω.2.2.1, hω.2.2.2] at hTω
    · change T (H.holdoutLeftSegment (estSeg ω) δ_det i₀)
        (H.holdoutRightSegment (estSeg ω) δ_det i₀) (fun i ↦ M.projObs ϕ i ω) = 1
      rwa [holdoutLeftSegment_eq_raw, holdoutRightSegment_eq_raw, hω.2.1, hω.2.2.1, hω.2.2.2]
  have hcell_bound : ∀ p ∈ Grid, μ.real (cell p ∩ Reject) ≤ α₁ * μ.real (cell p) := by
    intro p _
    by_cases hne : (cell p).Nonempty
    · rcases hne with ⟨ω₀, hω₀⟩
      have hS₁_eq : H.holdoutLeftSegment (estSeg ω₀) δ_det i₀ =
          rawHoldoutLeftSeg H δ_det i₀ p.1 p.2.1 := by
        rw [holdoutLeftSegment_eq_raw, hω₀.2.1, hω₀.2.2.1]
      have hS₂_eq : H.holdoutRightSegment (estSeg ω₀) δ_det i₀ =
          rawHoldoutRightSeg H δ_det i₀ κ p.2.1 p.2.2 := by
        rw [holdoutRightSegment_eq_raw, hω₀.2.2.1, hω₀.2.2.2]
      rw [hinter_eq p]
      refine measureReal_inter_localTest_le_mul M H hϕ hT hi₀₁ hi₀₂ hnull (hcell_det p) ?_ ?_ ?_
      · rw [← hS₁_eq, ← hS₂_eq]; exact H.disjoint_holdoutLeft_holdoutRight (estSeg ω₀) δ_det i₀
      · rw [← hS₁_eq, ← hS₂_eq]
        exact Finset.union_subset (H.holdoutLeftSegment_subset_infSet (estSeg ω₀) δ_det i₀)
          (H.holdoutRightSegment_subset_infSet (estSeg ω₀) δ_det i₀)
      · rw [← hS₁_eq, ← hS₂_eq]; exact hwin_on_E₀ ω₀ hω₀.1
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.empty_inter, measureReal_empty, mul_zero]
  have hcell_inter_meas : ∀ p ∈ Grid, MeasurableSet (cell p ∩ Reject) := fun p _ ↦ by
    rw [hinter_eq p]
    exact (hcell_meas p).inter
      ((Measurable.of_eval (fun i ↦ hϕ.comp (M.measurable_obs i))) (hT.measurable_reject _ _))
  have hcell_inter_disj : Set.Pairwise (Grid : Set (ℤ × ℤ × ℤ))
      (fun p₁ p₂ ↦ Disjoint (cell p₁ ∩ Reject) (cell p₂ ∩ Reject)) :=
    fun _ hp₁ _ hp₂ hne ↦ (hcell_disj hp₁ hp₂ hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hEvent_inter : E₀ ∩ Reject = ⋃ p ∈ Grid, (cell p ∩ Reject) := by
    rw [← hbiUnion_cell]; ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨⟨p, hp, hω⟩, hR⟩ ↦ ⟨p, hp, hω, hR⟩, fun ⟨p, hp, hω, hR⟩ ↦ ⟨⟨p, hp, hω⟩, hR⟩⟩
  change μ.real (E₀ ∩ Reject) ≤ α₁
  rw [hEvent_inter, measureReal_biUnion_finset hcell_inter_disj hcell_inter_meas]
  calc
    ∑ p ∈ Grid, μ.real (cell p ∩ Reject) ≤ ∑ p ∈ Grid, α₁ * μ.real (cell p) :=
      Finset.sum_le_sum hcell_bound
    _ = α₁ * ∑ p ∈ Grid, μ.real (cell p) := by rw [← Finset.mul_sum]
    _ = α₁ * μ.real (⋃ p ∈ Grid, cell p) := by
      rw [measureReal_biUnion_finset hcell_disj (fun p _ ↦ hcell_meas p)]
    _ = α₁ * μ.real E₀ := by rw [hbiUnion_cell]
    _ ≤ α₁ * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (hT.level_nonneg M hϕ)
    _ = α₁ := mul_one α₁

/-- On the detection localization event `\widetilde{\Omega}_{\alpha_0}`, the probability of false
rejection by `T_{\alpha_1}^{\mathcal Z, \mathrm{holdout}}` under `H_0^\phi` is at most
`\alpha_1`. -/
theorem holdout_event_inter_reject_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det) (hcov : H.HasMinimalCoverage M.trueSeg)
    {α₀ : ℝ} {δ_det : ℤ}
    (det : HoldoutDetection M H hcov α₀ δ_det)
    (hspace : HasMinimalSpacing (H.projTrueSeg M.trueSeg hcov) δ_det)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real (det.event ∩
      {ω | holdoutStat T H (det.estSeg ω) δ_det i₀ (fun i ↦ M.projObs ϕ i ω) = 1}) ≤ α₁ :=
  holdout_inter_reject_le_of_window M H det.event det.event_from_det det.estSeg det.pts_from_det
    δ_det hϕ hT hi₀₁ hi₀₂
    (fun ω hω ↦ H.holdoutSegments_subset_trueWindow hcov (det.estSeg ω) M.two_le_κ
      det.δ_det_nonneg (det.dist_le ω hω) hspace hi₀₁ hi₀₂)
    hnull

/-- Type I error control for the hold-out procedure: under minimal coverage, high-probability
detection on `I_{\mathrm{det}}`, and minimal spacing on the detection set,
`T_{\alpha_1}^{\mathcal Z, \mathrm{holdout}}` rejects under
`H_0^\phi : P_{(i_0)}^\phi = P_{(i_0 + 1)}^\phi` with probability at most `\alpha_0 + \alpha_1`. -/
theorem holdout_typeI_error_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n κ)
    (H : HoldoutSplit n n_det) (hcov : H.HasMinimalCoverage M.trueSeg)
    {α₀ : ℝ} {δ_det : ℤ}
    (det : HoldoutDetection M H hcov α₀ δ_det)
    (hspace : HasMinimalSpacing (H.projTrueSeg M.trueSeg hcov) δ_det)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    {i₀ : ℕ} (hi₀₁ : 1 ≤ i₀) (hi₀₂ : i₀ ≤ κ - 1)
    (hnull : M.LocalNull ϕ i₀) :
    μ.real {ω | holdoutStat T H (det.estSeg ω) δ_det i₀ (fun i ↦ M.projObs ϕ i ω) = 1} ≤
      α₀ + α₁ := by
  let Reject : Set Ω :=
    {ω | holdoutStat T H (det.estSeg ω) δ_det i₀ (fun i ↦ M.projObs ϕ i ω) = 1}
  have hcover : Reject ⊆ det.eventᶜ ∪ (det.event ∩ Reject) := by
    intro ω hω
    by_cases hE : ω ∈ det.event
    · exact Or.inr ⟨hE, hω⟩
    · exact Or.inl hE
  calc
    μ.real Reject ≤ μ.real (det.eventᶜ ∪ (det.event ∩ Reject)) := measureReal_mono hcover
    _ ≤ μ.real det.eventᶜ + μ.real (det.event ∩ Reject) := measureReal_union_le _ _
    _ ≤ α₀ + α₁ := add_le_add det.prob_compl_le
      (holdout_event_inter_reject_le M H hcov det hspace hϕ hT hi₀₁ hi₀₂ hnull)

/-- Single change-point setting (`\kappa^\star = 2, i_0 = 1`): without requiring localization
accuracy or minimal spacing on the detection set, any detection segmentation estimator depending
only on `(X_t)_{t \in I_{\mathrm{det}}}` achieves Type I error at most `\alpha_1`. -/
theorem holdout_singleChangePoint_typeI_error_le [IsProbabilityMeasure μ]
    (M : SegmentedTimeSeries Ω μ XSpace n 2)
    (H : HoldoutSplit n n_det)
    (estSeg : Ω → Segmentation (n_det : ℤ) 2)
    (hpts_det : ∀ r ≤ 2, ∀ v : ℤ, ∃ E : Set (↥H.detSet → XSpace),
      MeasurableSet E ∧ {ω | (estSeg ω).pts r = v} = H.detSample M ⁻¹' E)
    (δ_det : ℤ)
    {ϕ : XSpace → ZSpace} (hϕ : Measurable ϕ)
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    (hnull : M.LocalNull ϕ 1) :
    μ.real {ω | holdoutStat T H (estSeg ω) δ_det 1 (fun i ↦ M.projObs ϕ i ω) = 1} ≤ α₁ := by
  have huniv_det : ∃ E : Set (↥H.detSet → XSpace),
      MeasurableSet E ∧ (Set.univ : Set Ω) = H.detSample M ⁻¹' E :=
    ⟨Set.univ, MeasurableSet.univ, rfl⟩
  have hwin : ∀ ω ∈ (Set.univ : Set Ω),
      H.holdoutLeftSegment (estSeg ω) δ_det 1 ∪ H.holdoutRightSegment (estSeg ω) δ_det 1 ⊆
        Finset.Icc (M.trueSeg.pts (1 - 1) + 1) (M.trueSeg.pts (1 + 1)) := by
    intro ω _
    have hwin_eq : Finset.Icc (M.trueSeg.pts (1 - 1) + 1) (M.trueSeg.pts (1 + 1)) =
        Finset.Icc 1 n := by
      change Finset.Icc (M.trueSeg.pts 0 + 1) (M.trueSeg.pts 2) = Finset.Icc 1 n
      rw [M.trueSeg.pts_zero, zero_add, M.trueSeg.pts_last]
    rw [hwin_eq]
    exact (Finset.union_subset
      (H.holdoutLeftSegment_subset_infSet (estSeg ω) δ_det 1)
      (H.holdoutRightSegment_subset_infSet (estSeg ω) δ_det 1)).trans H.infSet_subset_Icc
  simpa using holdout_inter_reject_le_of_window M H Set.univ huniv_det estSeg hpts_det δ_det
    hϕ hT le_rfl le_rfl hwin hnull

/-- If the left hold-out inference segment `S_{i_0}^{-, \mathrm{inf}}` is empty, any generic local
two-sample test retains `H_0^\phi` (`holdoutStat = 0`). -/
theorem holdoutStat_eq_zero_of_empty_leftSegment
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    (H : HoldoutSplit n n_det) (hat_τ : Segmentation (n_det : ℤ) κ)
    (δ_det : ℤ) (i₀ : ℕ) (z : ℤ → ZSpace)
    (hempty : H.holdoutLeftSegment hat_τ δ_det i₀ = ∅) :
    holdoutStat T H hat_τ δ_det i₀ z = 0 := by
  rw [holdoutStat, hempty, hT.eq_zero_of_empty_left]

/-- Under a severe left-segment spacing violation
`\hat{\tau}^{\mathrm{det}}_{i_0} - \hat{\tau}^{\mathrm{det}}_{i_0 - 1}
\le \delta_{n_{\mathrm{det}}}` with `1 < i_0 < \kappa`, the hold-out test defaults to retaining
`H_0^\phi` (`holdoutStat = 0`). -/
theorem holdoutStat_eq_zero_of_left_spacing_violation
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    (H : HoldoutSplit n n_det) (hat_τ : Segmentation (n_det : ℤ) κ)
    {δ_det : ℤ} {i₀ : ℕ} (hi₀₁ : 1 < i₀) (hi₀₂ : i₀ < κ)
    (hviol : hat_τ.pts i₀ - hat_τ.pts (i₀ - 1) ≤ δ_det) (z : ℤ → ZSpace) :
    holdoutStat T H hat_τ δ_det i₀ z = 0 :=
  holdoutStat_eq_zero_of_empty_leftSegment hT H hat_τ δ_det i₀ z
    (H.holdoutLeftSegment_eq_empty_of_spacing_violation hat_τ hi₀₁ hi₀₂ hviol)

/-- Under a severe right-segment spacing violation
`\hat{\tau}^{\mathrm{det}}_{i_0 + 1} - \hat{\tau}^{\mathrm{det}}_{i_0}
\le \delta_{n_{\mathrm{det}}}` with `i_0 + 1 < \kappa`, the hold-out test defaults to retaining
`H_0^\phi` (`holdoutStat = 0`). -/
theorem holdoutStat_eq_zero_of_right_spacing_violation
    {T : Finset ℤ → Finset ℤ → (ℤ → ZSpace) → ℕ} {α₁ : ℝ}
    (hT : IsLevelTwoSampleTest Ω ZSpace T α₁)
    (H : HoldoutSplit n n_det) (hat_τ : Segmentation (n_det : ℤ) κ)
    {δ_det : ℤ} {i₀ : ℕ} (hi₀₂ : i₀ + 1 < κ)
    (hviol : hat_τ.pts (i₀ + 1) - hat_τ.pts i₀ ≤ δ_det) (z : ℤ → ZSpace) :
    holdoutStat T H hat_τ δ_det i₀ z = 0 := by
  rw [holdoutStat, H.holdoutRightSegment_eq_empty_of_spacing_violation hat_τ hi₀₂ hviol,
    hT.eq_zero_of_empty_right]

end HoldoutTest

end Papers.arxiv_2607_14814
