module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gehrunger, "Linear crossing families
   via dual levels", arXiv:2609.29449, https://arxiv.org/abs/2609.29449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29449.LevelMarking

/-!
# Clean Intersection Ordering, Crossing Extraction, and Deletion Bound

This module formalizes Section 5 and Proposition 1.2 (`prop:deletion`) of Tim Gehrunger's paper
"Linear crossing families via dual levels" (`arXiv:2609.29449`), proving that clean red-blue
intersections at each fixed level `k` yield a crossing family (`lem:crossing`) and transferring
the `2 * m - 1` level families back to any separated general-position pair `(A, B)` to obtain
`prop_deletion` and `eq_bound`.

## Main declarations

* `Papers.arxiv_2609_29449.cleanInters`, `Papers.arxiv_2609_29449.segmentOfInter`,
  `Papers.arxiv_2609_29449.interOfSegment`, `Papers.arxiv_2609_29449.cleanSegments`: clean
  red-blue level-`k` intersections and their corresponding joining segments.
* `Papers.arxiv_2609_29449.clean_order`: vertical order of lines at earlier and later clean
  intersections (`lem:order`, `eq:earlier`, `eq:later`).
* `Papers.arxiv_2609_29449.clean_segments_isCrossingFamily`: the segments corresponding to
  clean red-blue level-`k` intersections form an `EuclideanGeometry.IsCrossingFamily`
  (`lem:crossing`).
* `Papers.arxiv_2609_29449.prop_deletion`, `Papers.arxiv_2609_29449.eq_bound`,
  `Papers.arxiv_2609_29449.exists_crossingFamily_div_four_of_defect_le`: deletion-and-partition
  theorem (`prop:deletion`) and size bounds (`eq:bound` and `m / 4`).
-/

public section

namespace Papers.arxiv_2609_29449

open EuclideanGeometry Convex
open scoped EuclideanGeometry
open PaperLib

/-! ### 1. Clean Intersections and Segment-Intersection Duality -/

section CleanSegments

/-- Clean red-blue intersections at level `k`. -/
noncomputable def cleanInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.filter _ (fun q ↦ IsCleanAtLevel A B k q) (Classical.decPred _) (rbInters A B)

/-- Definitional unfolding of `cleanInters`. -/
theorem cleanInters_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    cleanInters A B k =
      @Finset.filter _ (fun q ↦ IsCleanAtLevel A B k q) (Classical.decPred _) (rbInters A B) := by
  rfl

/-- Membership characterization of `cleanInters`. -/
@[simp, grind =]
theorem mem_cleanInters_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} : q ∈ cleanInters A B k ↔ IsCleanAtLevel A B k q := by
  rw [cleanInters_def]; simp only [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isCleanAtLevel_iff.mp h).1, h⟩⟩

/-- Disjoint decomposition of level-`k` red-blue intersections into clean and non-clean
intersections. -/
theorem card_cleanInters_add_nonCleanInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (cleanInters A B k).card + (nonCleanInters A B k).card =
      (@Finset.filter _ (fun q ↦ interLevel A B q = k) (Classical.decPred _)
        (rbInters A B)).card := by
  classical
  have hdisj : Disjoint (cleanInters A B k) (nonCleanInters A B k) := by
    rw [Finset.disjoint_left]; intro q hc hnc
    exact (mem_nonCleanInters_iff.mp hnc).2.2 (mem_cleanInters_iff.mp hc)
  have hunion : cleanInters A B k ∪ nonCleanInters A B k =
      @Finset.filter _ (fun q ↦ interLevel A B q = k) (Classical.decPred _) (rbInters A B) := by
    ext q; simp only [Finset.mem_union, mem_cleanInters_iff, mem_nonCleanInters_iff,
      Finset.mem_filter]
    constructor
    · rintro (hc | hnc)
      · obtain ⟨hq, hk, _⟩ := isCleanAtLevel_iff.mp hc; exact ⟨hq, hk⟩
      · exact ⟨hnc.1, hnc.2.1⟩
    · rintro ⟨hq, hk⟩
      by_cases hc : IsCleanAtLevel A B k q
      · exact Or.inl hc
      · exact Or.inr ⟨hq, hk, hc⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Map a dual intersection `s(L₁, L₂)` to the primal segment `s(L₁.dualPoint, L₂.dualPoint)`. -/
noncomputable def segmentOfInter (q : Sym2 AffineLine2D) : Sym2 (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.map AffineLine2D.dualPoint q

/-- Definitional unfolding of `segmentOfInter`. -/
theorem segmentOfInter_def (q : Sym2 AffineLine2D) :
    segmentOfInter q = Sym2.map AffineLine2D.dualPoint q := by rfl

/-- Evaluation of `segmentOfInter` on `s(L₁, L₂)`. -/
@[simp, grind =]
theorem segmentOfInter_mk (L₁ L₂ : AffineLine2D) :
    segmentOfInter s(L₁, L₂) = s(L₁.dualPoint, L₂.dualPoint) := by rfl

/-- Map a primal segment `s(p₁, p₂)` to the dual intersection
`s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂)`. -/
noncomputable def interOfSegment (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : Sym2 AffineLine2D :=
  Sym2.map AffineLine2D.dualLine e

/-- Definitional unfolding of `interOfSegment`. -/
theorem interOfSegment_def (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    interOfSegment e = Sym2.map AffineLine2D.dualLine e := by rfl

/-- Evaluation of `interOfSegment` on `s(p₁, p₂)`. -/
@[simp, grind =]
theorem interOfSegment_mk (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    interOfSegment s(p₁, p₂) = s(AffineLine2D.dualLine p₁, AffineLine2D.dualLine p₂) := by rfl

/-- `segmentOfInter` and `interOfSegment` cancel on primal segments. -/
@[simp, grind =]
theorem segmentOfInter_interOfSegment (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    segmentOfInter (interOfSegment e) = e := by
  rw [segmentOfInter_def, interOfSegment_def, Sym2.map_map]
  simp

/-- `interOfSegment` and `segmentOfInter` cancel on dual intersections. -/
@[simp, grind =]
theorem interOfSegment_segmentOfInter (q : Sym2 AffineLine2D) :
    interOfSegment (segmentOfInter q) = q := by
  rw [interOfSegment_def, segmentOfInter_def, Sym2.map_map]
  simp

/-- `segmentOfInter` is injective. -/
theorem segmentOfInter_injective : Function.Injective segmentOfInter :=
  Sym2.map.injective dualPoint_injective

/-- `interOfSegment` is injective. -/
theorem interOfSegment_injective : Function.Injective interOfSegment :=
  Sym2.map.injective dualLine_injective

/-- A dual pair `q` belongs to `rbInters A B` if and only if `segmentOfInter q` belongs to
`joiningSegments A B`. -/
theorem mem_rbInters_iff_segmentOfInter {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {q : Sym2 AffineLine2D} : q ∈ rbInters A B ↔ segmentOfInter q ∈ joiningSegments A B := by
  rw [mem_rbInters_iff, mem_joiningSegments_iff]
  constructor
  · rintro ⟨r, hr, b, hb, rfl⟩
    exact ⟨r.dualPoint, mem_redLines_iff_dualPoint.mp hr,
      b.dualPoint, mem_blueLines_iff_dualPoint.mp hb, rfl⟩
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨AffineLine2D.dualLine a, mem_redLines_iff.mpr ⟨a, ha, rfl⟩,
      AffineLine2D.dualLine b, mem_blueLines_iff.mpr ⟨b, hb, rfl⟩, ?_⟩
    exact segmentOfInter_injective (by simpa using h)

/-- Cardinality of `rbInters A B` when `(A, B)` is generically prepared. -/
theorem card_rbInters {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) : (rbInters A B).card = A.card * B.card := by
  rw [← card_joiningSegments_of_disjoint hprep.disjoint]
  refine Finset.card_bij (fun q _ ↦ segmentOfInter q)
    (fun _ hq ↦ mem_rbInters_iff_segmentOfInter.mp hq)
    (fun _ _ _ _ h ↦ segmentOfInter_injective h) ?_
  intro e he
  exact ⟨interOfSegment e, mem_rbInters_iff_segmentOfInter.mpr (by simpa using he),
    segmentOfInter_interOfSegment e⟩

/-- The retained joining segments corresponding to clean red-blue intersections at level `k`. -/
noncomputable def cleanSegments (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  @Finset.image _ _ (Classical.decEq _) segmentOfInter (cleanInters A B k)

/-- Definitional unfolding of `cleanSegments`. -/
theorem cleanSegments_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    cleanSegments A B k =
      @Finset.image _ _ (Classical.decEq _) segmentOfInter (cleanInters A B k) := by rfl

/-- Membership characterization of `cleanSegments`. -/
@[simp, grind =]
theorem mem_cleanSegments_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ cleanSegments A B k ↔ ∃ q ∈ cleanInters A B k, segmentOfInter q = e := by
  rw [cleanSegments_def]; simp only [Finset.mem_image]

/-- Equivalent membership characterization of `cleanSegments` via `interOfSegment`. -/
theorem mem_cleanSegments_iff_interOfSegment {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ cleanSegments A B k ↔ interOfSegment e ∈ cleanInters A B k := by
  rw [mem_cleanSegments_iff]
  exact ⟨fun ⟨q, hq, hqe⟩ ↦ by rwa [← hqe, interOfSegment_segmentOfInter],
    fun h ↦ ⟨interOfSegment e, h, segmentOfInter_interOfSegment e⟩⟩

/-- Cardinality of `cleanSegments A B k` equals `(cleanInters A B k).card`. -/
theorem card_cleanSegments (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (cleanSegments A B k).card = (cleanInters A B k).card := by
  rw [cleanSegments_def]
  exact @Finset.card_image_of_injective _ _ segmentOfInter (Classical.decEq _)
    (cleanInters A B k) segmentOfInter_injective

/-- Every clean segment at level `k` is a joining segment between `A` and `B`. -/
theorem cleanSegments_subset_joiningSegments (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    cleanSegments A B k ⊆ joiningSegments A B := fun _ he ↦ by
  obtain ⟨q, hq, rfl⟩ := mem_cleanSegments_iff.mp he
  exact mem_rbInters_iff_segmentOfInter.mp (isCleanAtLevel_iff.mp (mem_cleanInters_iff.mp hq)).1

/-- Clean segment families at distinct levels are disjoint. -/
theorem disjoint_cleanSegments {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : ℕ}
    (hne : k₁ ≠ k₂) : Disjoint (cleanSegments A B k₁) (cleanSegments A B k₂) := by
  rw [Finset.disjoint_left]; intro e he₁ he₂
  have h₁ := (isCleanAtLevel_iff.mp
    (mem_cleanInters_iff.mp (mem_cleanSegments_iff_interOfSegment.mp he₁))).2.1
  have h₂ := (isCleanAtLevel_iff.mp
    (mem_cleanInters_iff.mp (mem_cleanSegments_iff_interOfSegment.mp he₂))).2.1
  exact hne (h₁.symm.trans h₂)

end CleanSegments

/-! ### 2. Ordering at Clean Intersections (`lem:order`) and Crossing Family (`lem:crossing`) -/

section CleanOrderAndCrossing

private lemma eval_lt_of_slope_lt_of_eval_lt_le {L₁ L₂ : AffineLine2D} (hs : L₁.slope < L₂.slope)
    {x₀ x : ℝ} (he : L₁.eval x₀ < L₂.eval x₀) (hx : x₀ ≤ x) : L₁.eval x < L₂.eval x := by
  have hdiff : L₂.eval x - L₁.eval x =
      (L₂.eval x₀ - L₁.eval x₀) + (L₂.slope - L₁.slope) * (x - x₀) := by
    simp only [AffineLine2D.eval_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hx)]

private lemma eval_lt_of_slope_lt_of_le_eval_lt {L₁ L₂ : AffineLine2D} (hs : L₁.slope < L₂.slope)
    {x₀ x : ℝ} (he : L₂.eval x₀ < L₁.eval x₀) (hx : x ≤ x₀) : L₂.eval x < L₁.eval x := by
  have hdiff : L₁.eval x - L₂.eval x =
      (L₁.eval x₀ - L₂.eval x₀) + (L₂.slope - L₁.slope) * (x₀ - x) := by
    simp only [AffineLine2D.eval_apply]; ring
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hx)]

/-- Ordering lemma (`lem:order`): for two distinct clean red-blue intersections `s(r₁, b₁)` and
`s(r₂, b₂)` at level `k` with `s₁ = interXCoord s(r₁, b₁) < s₂ = interXCoord s(r₂, b₂)`, we have
`b₂.eval s₁ < h₁ < r₂.eval s₁` (`eq:earlier`) and `r₁.eval s₂ < h₂ < b₁.eval s₂` (`eq:later`). -/
theorem clean_order {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {k : ℕ} {r₁ r₂ b₁ b₂ : AffineLine2D}
    (hr₁ : r₁ ∈ redLines A) (hr₂ : r₂ ∈ redLines A)
    (hb₁ : b₁ ∈ blueLines B) (hb₂ : b₂ ∈ blueLines B)
    (hq₁_clean : IsCleanAtLevel A B k s(r₁, b₁))
    (hq₂_clean : IsCleanAtLevel A B k s(r₂, b₂))
    (hne : s(r₁, b₁) ≠ s(r₂, b₂))
    (hs_lt : interXCoord s(r₁, b₁) < interXCoord s(r₂, b₂)) :
    let s₁ := interXCoord s(r₁, b₁)
    let h₁ := interYCoord s(r₁, b₁)
    let s₂ := interXCoord s(r₂, b₂)
    let h₂ := interYCoord s(r₂, b₂)
    (b₂.eval s₁ < h₁ ∧ h₁ < r₂.eval s₁) ∧ (r₁.eval s₂ < h₂ ∧ h₂ < b₁.eval s₂) := by
  intro s₁ h₁ s₂ h₂
  obtain ⟨hq₁_rb, hk₁, hq₁_unm⟩ := isCleanAtLevel_iff.mp hq₁_clean
  obtain ⟨hq₂_rb, hk₂, hq₂_unm⟩ := isCleanAtLevel_iff.mp hq₂_clean
  have hr₁_unm : ¬ IsMarkedAtLevel A B k r₁ := hq₁_unm r₁ (Sym2.mem_mk_left _ _)
  have hb₁_unm : ¬ IsMarkedAtLevel A B k b₁ := hq₁_unm b₁ (Sym2.mem_mk_right _ _)
  have hr₂_unm : ¬ IsMarkedAtLevel A B k r₂ := hq₂_unm r₂ (Sym2.mem_mk_left _ _)
  have hb₂_unm : ¬ IsMarkedAtLevel A B k b₂ := hq₂_unm b₂ (Sym2.mem_mk_right _ _)
  have hr₁₂ : r₁ ≠ r₂ := fun heq ↦ hne (eq_of_mem_rbInters_of_not_isMarkedAtLevel hprep hr₁_unm
    hq₁_rb hk₁ (Sym2.mem_mk_left _ _) hq₂_rb hk₂ (heq ▸ Sym2.mem_mk_left _ _))
  have hb₁₂ : b₁ ≠ b₂ := fun heq ↦ hne (eq_of_mem_rbInters_of_not_isMarkedAtLevel hprep hb₁_unm
    hq₁_rb hk₁ (Sym2.mem_mk_right _ _) hq₂_rb hk₂ (heq ▸ Sym2.mem_mk_right _ _))
  have hq₁_all := rbInters_subset_allInters hprep hq₁_rb
  have hq₂_all := rbInters_subset_allInters hprep hq₂_rb
  have hr₂_not_q₁ : r₂ ∉ s(r₁, b₁) := fun hm ↦ by
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact hr₁₂ rfl
    · exact Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₂ hb₁
  have hb₂_not_q₁ : b₂ ∉ s(r₁, b₁) := fun hm ↦ by
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₁ hb₂
    · exact hb₁₂ rfl
  have hr₁_not_q₂ : r₁ ∉ s(r₂, b₂) := fun hm ↦ by
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact hr₁₂ rfl
    · exact Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₁ hb₂
  have hb₁_not_q₂ : b₁ ∉ s(r₂, b₂) := fun hm ↦ by
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₂ hb₁
    · exact hb₁₂ rfl
  have hr₂_ne : r₂.eval s₁ ≠ h₁ := eval_ne_interYCoord_of_notMem hprep hq₁_all
    (mem_allLines_iff.mpr (Or.inl hr₂)) hr₂_not_q₁
  have hb₂_ne : b₂.eval s₁ ≠ h₁ := eval_ne_interYCoord_of_notMem hprep hq₁_all
    (mem_allLines_iff.mpr (Or.inr hb₂)) hb₂_not_q₁
  have hr₁_ne : r₁.eval s₂ ≠ h₂ := eval_ne_interYCoord_of_notMem hprep hq₂_all
    (mem_allLines_iff.mpr (Or.inl hr₁)) hr₁_not_q₂
  have hb₁_ne : b₁.eval s₂ ≠ h₂ := eval_ne_interYCoord_of_notMem hprep hq₂_all
    (mem_allLines_iff.mpr (Or.inr hb₁)) hb₁_not_q₂
  have hr₁_ev₁ : r₁.eval s₁ = h₁ :=
    eval_interXCoord_of_mem_allInters hprep hq₁_all (Sym2.mem_mk_left _ _)
  have hb₁_ev₁ : b₁.eval s₁ = h₁ :=
    eval_interXCoord_of_mem_allInters hprep hq₁_all (Sym2.mem_mk_right _ _)
  have hr₂_ev₂ : r₂.eval s₂ = h₂ :=
    eval_interXCoord_of_mem_allInters hprep hq₂_all (Sym2.mem_mk_left _ _)
  have hb₂_ev₂ : b₂.eval s₂ = h₂ :=
    eval_interXCoord_of_mem_allInters hprep hq₂_all (Sym2.mem_mk_right _ _)
  obtain ⟨u₁, x₁, x₂, v₂, hu₁, hx₁, hx₁₂, hx₂, hv₂, hiso₁, hiso₂, hx_non⟩ :=
    exists_isolated_between hprep hq₁_all hq₂_all hs_lt
  have huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ x₁ ∧ interXCoord q ≠ x₂ := fun q hq ↦
    ⟨(hx_non q hq).1, (hx_non q hq).2⟩
  have hsw₁ := sweep_rule_rb hprep hr₁ hb₁ hu₁ hx₁ hiso₁
  have hsw₂ := sweep_rule_rb hprep hr₂ hb₂ hx₂ hv₂ hiso₂
  have hL₁_all : r₁ ∈ allLines A B := mem_allLines_iff.mpr (Or.inl hr₁)
  have hM₁_all : b₁ ∈ allLines A B := mem_allLines_iff.mpr (Or.inr hb₁)
  have hL₂_all : r₂ ∈ allLines A B := mem_allLines_iff.mpr (Or.inl hr₂)
  have hM₂_all : b₂ ∈ allLines A B := mem_allLines_iff.mpr (Or.inr hb₂)
  have hsl₁ : r₁.slope < b₁.slope := (red_slope_neg hprep hr₁).trans (blue_slope_pos hprep hb₁)
  have hsl₂ : r₂.slope < b₂.slope := (red_slope_neg hprep hr₂).trans (blue_slope_pos hprep hb₂)
  have hsl_r₂b₁ : r₂.slope < b₁.slope := (red_slope_neg hprep hr₂).trans (blue_slope_pos hprep hb₁)
  have hsl_r₁b₂ : r₁.slope < b₂.slope := (red_slope_neg hprep hr₁).trans (blue_slope_pos hprep hb₂)
  have hr₂_above_b₂ : ∀ x : ℝ, x < s₂ → b₂.eval x < r₂.eval x := fun x hx ↦ by
    have hev : r₂.eval s₂ = b₂.eval s₂ := by rw [hr₂_ev₂, hb₂_ev₂]
    have hdiff : b₂.eval x - r₂.eval x = (b₂.slope - r₂.slope) * (x - s₂) := by
      simp only [AffineLine2D.eval_apply] at hev ⊢; linarith
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hsl₂) (sub_neg.mpr hx)]
  have hr₁_below_b₁ : ∀ x : ℝ, s₁ < x → r₁.eval x < b₁.eval x := fun x hx ↦ by
    have hev : r₁.eval s₁ = b₁.eval s₁ := by rw [hr₁_ev₁, hb₁_ev₁]
    have hdiff : b₁.eval x - r₁.eval x = (b₁.slope - r₁.slope) * (x - s₁) := by
      simp only [AffineLine2D.eval_apply] at hev ⊢; linarith
    linarith [mul_pos (sub_pos.mpr hsl₁) (sub_pos.mpr hx)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra hge
    have hgt : h₁ < b₂.eval s₁ := lt_of_le_of_ne (not_lt.mp hge) hb₂_ne.symm
    have hnot_x₁ : b₂ ∉ lowestLines A B k x₁ := by
      have h := notMem_lowestLines_around_of_lt_eval hprep hL₁_all hM₁_all hsl₁ hu₁ hx₁ hiso₁
        hM₂_all hgt
      simpa [← hk₁] using h.2
    have hin_x₂ : b₂ ∈ lowestLines A B k x₂ := by simpa [← hk₂] using hsw₂.2.2.1
    have hbet : ∀ x ∈ Set.Ioo x₁ x₂,
        (r₁.eval x < b₂.eval x ∧ b₂.eval x < r₂.eval x) ∨
          (r₂.eval x < b₂.eval x ∧ b₂.eval x < r₁.eval x) := fun x hx ↦ Or.inl
      ⟨eval_lt_of_slope_lt_of_eval_lt_le hsl_r₁b₂ (hr₁_ev₁.symm ▸ hgt) (hx₁.trans hx.1).le,
        hr₂_above_b₂ x (hx.2.trans hx₂)⟩
    obtain ⟨q, hq, _⟩ :=
      marked_of_blue_entrance_between hprep k hb₂ hr₁ hr₂ hx₁₂ huv_non hnot_x₁ hin_x₂ hbet
    exact hb₂_unm (isMarkedAtLevel_iff_exists.mpr ⟨q, mem_marksAtLevel_iff.mp hq⟩)
  · by_contra hle
    have hlt : r₂.eval s₁ < h₁ := lt_of_le_of_ne (not_lt.mp hle) hr₂_ne
    have hin_x₁ : r₂ ∈ lowestLines A B k x₁ := by
      have h := mem_lowestLines_around_of_eval_lt hprep hL₁_all hM₁_all hsl₁ hu₁ hx₁ hiso₁
        hL₂_all hlt
      simpa [← hk₁] using h.2
    have hnot_x₂ : r₂ ∉ lowestLines A B k x₂ := by simpa [← hk₂] using hsw₂.1
    have hbet : ∀ x ∈ Set.Ioo x₁ x₂,
        (b₁.eval x < r₂.eval x ∧ r₂.eval x < b₂.eval x) ∨
          (b₂.eval x < r₂.eval x ∧ r₂.eval x < b₁.eval x) := fun x hx ↦ Or.inr
      ⟨hr₂_above_b₂ x (hx.2.trans hx₂),
        eval_lt_of_slope_lt_of_eval_lt_le hsl_r₂b₁ (hb₁_ev₁.symm ▸ hlt) (hx₁.trans hx.1).le⟩
    obtain ⟨q, hq, _⟩ :=
      marked_of_red_exit_between hprep k hr₂ hb₁ hb₂ hx₁₂ huv_non hin_x₁ hnot_x₂ hbet
    exact hr₂_unm (isMarkedAtLevel_iff_exists.mpr ⟨q, mem_marksAtLevel_iff.mp hq⟩)
  · by_contra hge
    have hgt : h₂ < r₁.eval s₂ := lt_of_le_of_ne (not_lt.mp hge) hr₁_ne.symm
    have hin_x₁ : r₁ ∈ lowestLines A B k x₁ := by simpa [← hk₁] using hsw₁.2.1
    have hnot_x₂ : r₁ ∉ lowestLines A B k x₂ := by
      have h := notMem_lowestLines_around_of_lt_eval hprep hL₂_all hM₂_all hsl₂ hx₂ hv₂ hiso₂
        hL₁_all hgt
      simpa [← hk₂] using h.1
    have hbet : ∀ x ∈ Set.Ioo x₁ x₂,
        (b₁.eval x < r₁.eval x ∧ r₁.eval x < b₂.eval x) ∨
          (b₂.eval x < r₁.eval x ∧ r₁.eval x < b₁.eval x) := fun x hx ↦ Or.inr
      ⟨eval_lt_of_slope_lt_of_le_eval_lt hsl_r₁b₂ (hb₂_ev₂.symm ▸ hgt) (hx.2.trans hx₂).le,
        hr₁_below_b₁ x (hx₁.trans hx.1)⟩
    obtain ⟨q, hq, _⟩ :=
      marked_of_red_exit_between hprep k hr₁ hb₁ hb₂ hx₁₂ huv_non hin_x₁ hnot_x₂ hbet
    exact hr₁_unm (isMarkedAtLevel_iff_exists.mpr ⟨q, mem_marksAtLevel_iff.mp hq⟩)
  · by_contra hle
    have hlt : b₁.eval s₂ < h₂ := lt_of_le_of_ne (not_lt.mp hle) hb₁_ne
    have hnot_x₁ : b₁ ∉ lowestLines A B k x₁ := by simpa [← hk₁] using hsw₁.2.2.2
    have hin_x₂ : b₁ ∈ lowestLines A B k x₂ := by
      have h := mem_lowestLines_around_of_eval_lt hprep hL₂_all hM₂_all hsl₂ hx₂ hv₂ hiso₂
        hM₁_all hlt
      simpa [← hk₂] using h.1
    have hbet : ∀ x ∈ Set.Ioo x₁ x₂,
        (r₁.eval x < b₁.eval x ∧ b₁.eval x < r₂.eval x) ∨
          (r₂.eval x < b₁.eval x ∧ b₁.eval x < r₁.eval x) := fun x hx ↦ Or.inl
      ⟨hr₁_below_b₁ x (hx₁.trans hx.1),
        eval_lt_of_slope_lt_of_le_eval_lt hsl_r₂b₁ (hr₂_ev₂.symm ▸ hlt) (hx.2.trans hx₂).le⟩
    obtain ⟨q, hq, _⟩ :=
      marked_of_blue_entrance_between hprep k hb₁ hr₁ hr₂ hx₁₂ huv_non hnot_x₁ hin_x₂ hbet
    exact hb₁_unm (isMarkedAtLevel_iff_exists.mpr ⟨q, mem_marksAtLevel_iff.mp hq⟩)

private lemma crossing_of_ordered_clean {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {k : ℕ} {r₁ r₂ b₁ b₂ : AffineLine2D}
    (hr₁ : r₁ ∈ redLines A) (hr₂ : r₂ ∈ redLines A)
    (hb₁ : b₁ ∈ blueLines B) (hb₂ : b₂ ∈ blueLines B)
    (hq₁_clean : IsCleanAtLevel A B k s(r₁, b₁))
    (hq₂_clean : IsCleanAtLevel A B k s(r₂, b₂))
    (hne : s(r₁, b₁) ≠ s(r₂, b₂))
    (hs_lt : interXCoord s(r₁, b₁) < interXCoord s(r₂, b₂)) :
    EuclideanGeometry.AreCrossingSegments
      r₁.dualPoint b₁.dualPoint r₂.dualPoint b₂.dualPoint := by
  obtain ⟨⟨hb₂_lt, hr₂_gt⟩, ⟨hr₁_lt, hb₁_gt⟩⟩ :=
    clean_order hprep hr₁ hr₂ hb₁ hb₂ hq₁_clean hq₂_clean hne hs_lt
  set a₁ := r₁.dualPoint
  set c₁ := b₁.dualPoint
  set a₂ := r₂.dualPoint
  set c₂ := b₂.dualPoint
  have ha₁ : a₁ ∈ A := mem_redLines_iff_dualPoint.mp hr₁
  have ha₂ : a₂ ∈ A := mem_redLines_iff_dualPoint.mp hr₂
  have hc₁ : c₁ ∈ B := mem_blueLines_iff_dualPoint.mp hb₁
  have hc₂ : c₂ ∈ B := mem_blueLines_iff_dualPoint.mp hb₂
  have hs₁_ne : a₁ 0 ≠ c₁ 0 := ((hprep.left_neg a₁ ha₁).trans (hprep.right_pos c₁ hc₁)).ne
  have hs₂_ne : a₂ 0 ≠ c₂ 0 := ((hprep.left_neg a₂ ha₂).trans (hprep.right_pos c₂ hc₂)).ne
  have h1a := eq_side (p := a₁) (q := c₁) (z := a₂) hs₁_ne
  have h1c := eq_side (p := a₁) (q := c₁) (z := c₂) hs₁_ne
  have h2a := eq_side (p := a₂) (q := c₂) (z := a₁) hs₂_ne
  have h2c := eq_side (p := a₂) (q := c₂) (z := c₁) hs₂_ne
  simp only [a₁, c₁, a₂, c₂, dualLine_dualPoint] at h1a h1c h2a h2c
  have hp1 : 0 < (a₁ 0 - c₁ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs₁_ne)
  have hp2 : 0 < (a₂ 0 - c₂ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs₂_ne)
  rw [sideTest_crossing]
  refine ⟨?_, ?_⟩
  · rw [h1a, h1c]
    have hmul : (a₁ 0 - c₁ 0) * (r₂.eval (interXCoord s(r₁, b₁)) - interYCoord s(r₁, b₁)) *
        ((a₁ 0 - c₁ 0) * (b₂.eval (interXCoord s(r₁, b₁)) - interYCoord s(r₁, b₁))) =
        (a₁ 0 - c₁ 0) ^ 2 * ((r₂.eval (interXCoord s(r₁, b₁)) - interYCoord s(r₁, b₁)) *
          (b₂.eval (interXCoord s(r₁, b₁)) - interYCoord s(r₁, b₁))) := by ring
    rw [hmul]
    exact mul_neg_of_pos_of_neg hp1 (mul_neg_of_pos_of_neg (sub_pos.mpr hr₂_gt)
      (sub_neg.mpr hb₂_lt))
  · rw [h2a, h2c]
    have hmul : (a₂ 0 - c₂ 0) * (r₁.eval (interXCoord s(r₂, b₂)) - interYCoord s(r₂, b₂)) *
        ((a₂ 0 - c₂ 0) * (b₁.eval (interXCoord s(r₂, b₂)) - interYCoord s(r₂, b₂))) =
        (a₂ 0 - c₂ 0) ^ 2 * ((r₁.eval (interXCoord s(r₂, b₂)) - interYCoord s(r₂, b₂)) *
          (b₁.eval (interXCoord s(r₂, b₂)) - interYCoord s(r₂, b₂))) := by ring
    rw [hmul]
    exact mul_neg_of_pos_of_neg hp2 (mul_neg_of_neg_of_pos (sub_neg.mpr hr₁_lt)
      (sub_pos.mpr hb₁_gt))

/-- Crossing family theorem (`lem:crossing`): the segments corresponding to clean red-blue
intersections at level `k` form an `EuclideanGeometry.IsCrossingFamily`. -/
theorem clean_segments_isCrossingFamily {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) :
    EuclideanGeometry.IsCrossingFamily (cleanSegments A B k) := by
  rw [EuclideanGeometry.isCrossingFamily_iff]
  refine ⟨fun e he ↦ not_isDiag_of_mem_joiningSegments hprep.disjoint
      (cleanSegments_subset_joiningSegments A B k he), fun e he f hf hef ↦ ?_⟩
  obtain ⟨q₁, hq₁, rfl⟩ := mem_cleanSegments_iff.mp he
  obtain ⟨q₂, hq₂, rfl⟩ := mem_cleanSegments_iff.mp hf
  have hq₁_clean := mem_cleanInters_iff.mp hq₁
  have hq₂_clean := mem_cleanInters_iff.mp hq₂
  have hq₁_c := isCleanAtLevel_iff.mp hq₁_clean
  have hq₂_c := isCleanAtLevel_iff.mp hq₂_clean
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hef (congrArg segmentOfInter h)
  have hx_ne : interXCoord q₁ ≠ interXCoord q₂ := (interXCoord_injOn hprep).ne
    (rbInters_subset_allInters hprep hq₁_c.1)
    (rbInters_subset_allInters hprep hq₂_c.1) hq₁₂
  obtain ⟨r₁, hr₁, b₁, hb₁, rfl⟩ := mem_rbInters_iff.mp hq₁_c.1
  obtain ⟨r₂, hr₂, b₂, hb₂, rfl⟩ := mem_rbInters_iff.mp hq₂_c.1
  refine ⟨r₁.dualPoint, b₁.dualPoint, r₂.dualPoint, b₂.dualPoint, rfl, rfl, ?_⟩
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · exact crossing_of_ordered_clean hprep hr₁ hr₂ hb₁ hb₂ hq₁_clean hq₂_clean hq₁₂ hlt
  · exact (crossing_of_ordered_clean hprep hr₂ hr₁ hb₂ hb₁ hq₂_clean hq₁_clean hq₁₂.symm hgt).symm

end CleanOrderAndCrossing

/-! ### 3. Deletion-Partition Theorem (`prop:deletion`) and Size Bounds (`eq:bound`) -/

section DeletionProposition

private noncomputable def transferPt {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (A' B' : Finset (EuclideanSpace ℝ (Fin 2)))
    (e : ↥(A ∪ B) ≃ ↥(A' ∪ B')) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  by classical exact if hz : z ∈ A' ∪ B' then (e.symm ⟨z, hz⟩).1 else z

private lemma transferPt_injOn {A B A' B' : Finset (EuclideanSpace ℝ (Fin 2))}
    (e : ↥(A ∪ B) ≃ ↥(A' ∪ B')) :
    ∀ x ∈ A' ∪ B', ∀ y ∈ A' ∪ B', transferPt A' B' e x = transferPt A' B' e y → x = y := by
  intro x hx y hy hxy
  dsimp [transferPt] at hxy
  split_ifs at hxy
  exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))

private lemma transferSeg_crossing {A B A' B' : Finset (EuclideanSpace ℝ (Fin 2))}
    (e : ↥(A ∪ B) ≃ ↥(A' ∪ B'))
    (he_cross : ∀ x₁ x₂ x₃ x₄ : ↥(A ∪ B),
      EuclideanGeometry.AreCrossingSegments x₁.1 x₂.1 x₃.1 x₄.1 ↔
        EuclideanGeometry.AreCrossingSegments (e x₁).1 (e x₂).1 (e x₃).1 (e x₄).1)
    {F' : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hF'_sub : F' ⊆ joiningSegments A' B')
    (hF'_cross : EuclideanGeometry.IsCrossingFamily F') :
    let F := @Finset.image _ _ (Classical.decEq _) (Sym2.map (transferPt A' B' e)) F'
    F.card = F'.card ∧ EuclideanGeometry.IsCrossingFamily F := by
  intro F
  have hinj_seg : ∀ s₁ ∈ F', ∀ s₂ ∈ F',
      Sym2.map (transferPt A' B' e) s₁ = Sym2.map (transferPt A' B' e) s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    rcases s₁ with ⟨x₁, y₁⟩; rcases s₂ with ⟨x₂, y₂⟩
    have hx₁ : x₁ ∈ A' ∪ B' := mem_union_of_mem_joiningSegments (hF'_sub hs₁) (Sym2.mem_mk_left _ _)
    have hy₁ : y₁ ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs₁) (Sym2.mem_mk_right _ _)
    have hx₂ : x₂ ∈ A' ∪ B' := mem_union_of_mem_joiningSegments (hF'_sub hs₂) (Sym2.mem_mk_left _ _)
    have hy₂ : y₂ ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs₂) (Sym2.mem_mk_right _ _)
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [transferPt_injOn e x₁ hx₁ x₂ hx₂ h1, transferPt_injOn e y₁ hy₁ y₂ hy₂ h2]
    · rw [transferPt_injOn e x₁ hx₁ y₂ hy₂ h1, transferPt_injOn e y₁ hy₁ x₂ hx₂ h2]
      simp
  refine ⟨@Finset.card_image_of_injOn _ _ F' _ (Classical.decEq _) hinj_seg, ?_⟩
  rw [EuclideanGeometry.isCrossingFamily_iff]
  constructor
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hs
    rcases s' with ⟨x', y'⟩
    intro hdiag
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
    have hx' : x' ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs') (Sym2.mem_mk_left _ _)
    have hy' : y' ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs') (Sym2.mem_mk_right _ _)
    have heq' : x' = y' := transferPt_injOn e x' hx' y' hy' hdiag
    exact (EuclideanGeometry.isCrossingFamily_iff.mp hF'_cross).1 s(x', y') hs'
      (Sym2.mk_isDiag_iff.mpr heq')
  · intro s₁ hs₁ s₂ hs₂ hsne
    obtain ⟨s₁', hs₁', rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hs₁
    obtain ⟨s₂', hs₂', rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hs₂
    have hsne' : s₁' ≠ s₂' := fun h ↦ hsne (congrArg _ h)
    obtain ⟨x₁', y₁', x₂', y₂', rfl, rfl, hcr'⟩ :=
      (EuclideanGeometry.isCrossingFamily_iff.mp hF'_cross).2 s₁' hs₁' s₂' hs₂' hsne'
    have hx₁' : x₁' ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs₁') (Sym2.mem_mk_left _ _)
    have hy₁' : y₁' ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs₁') (Sym2.mem_mk_right _ _)
    have hx₂' : x₂' ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs₂') (Sym2.mem_mk_left _ _)
    have hy₂' : y₂' ∈ A' ∪ B' :=
      mem_union_of_mem_joiningSegments (hF'_sub hs₂') (Sym2.mem_mk_right _ _)
    refine ⟨transferPt A' B' e x₁', transferPt A' B' e y₁',
      transferPt A' B' e x₂', transferPt A' B' e y₂', rfl, rfl, ?_⟩
    have hpt : ∀ z' (hz' : z' ∈ A' ∪ B'),
        (e (e.symm ⟨z', hz'⟩)).1 = z' := fun z' hz' ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨z', hz'⟩)
    have htr : ∀ z' (hz' : z' ∈ A' ∪ B'), transferPt A' B' e z' = (e.symm ⟨z', hz'⟩).1 :=
      fun z' hz' ↦ by dsimp [transferPt]; split_ifs; rfl
    rw [htr x₁' hx₁', htr y₁' hy₁', htr x₂' hx₂', htr y₂' hy₂']
    rw [he_cross (e.symm ⟨x₁', hx₁'⟩) (e.symm ⟨y₁', hy₁'⟩)
      (e.symm ⟨x₂', hx₂'⟩) (e.symm ⟨y₂', hy₂'⟩)]
    rwa [hpt x₁' hx₁', hpt y₁' hy₁', hpt x₂' hx₂', hpt y₂' hy₂']

/-- Deletion-partition proposition (`prop:deletion`): for separated `m`-point sets `A, B` (`m ≥ 1`)
whose union is in general position, after deleting at most `2 * avoidanceDefect A B` joining
segments, the remaining joining segments partition into `2 * m - 1` (possibly empty) crossing
families, and at least one family has size at least
`((m : ℝ) ^ 2 - 2 * (avoidanceDefect A B : ℝ)) / (2 * m - 1)`. -/
theorem prop_deletion {m : ℕ} (hm : 1 ≤ m) {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : A.card = m) (hB : B.card = m)
    (hsep : EuclideanGeometry.AreSeparatedSets A B)
    (hgp : EuclideanSpace.IsInGeneralPositionSet (A ∪ B)) :
    ∃ ℱ : Fin (2 * m - 1) → Finset (Sym2 (EuclideanSpace ℝ (Fin 2))),
      (∀ i, ℱ i ⊆ joiningSegments A B) ∧
      (∀ i, EuclideanGeometry.IsCrossingFamily (ℱ i)) ∧
      (∀ i j, i ≠ j → Disjoint (ℱ i) (ℱ j)) ∧
      (joiningSegments A B \ Finset.univ.biUnion ℱ).card ≤
        2 * EuclideanGeometry.avoidanceDefect A B ∧
      (∃ i : Fin (2 * m - 1),
        ((m : ℝ) ^ 2 - 2 * (EuclideanGeometry.avoidanceDefect A B : ℝ)) /
          (2 * (m : ℝ) - 1) ≤ ((ℱ i).card : ℝ)) := by
  classical
  obtain ⟨_, _, hpert⟩ := exists_genericallyPrepared_perturbation hsep hgp
  obtain ⟨A', B', eA, eB, e, _, heA, heB, hprep, _, hdef_eq, _, he_cross⟩ :=
    hpert 1 zero_lt_one
  have hA' : A'.card = m := by
    rw [← Fintype.card_coe A', ← Fintype.card_congr eA, Fintype.card_coe A, hA]
  have hB' : B'.card = m := by
    rw [← Fintype.card_coe B', ← Fintype.card_congr eB, Fintype.card_coe B, hB]
  let tr : Sym2 (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) :=
    Sym2.map (transferPt A' B' e)
  let ℱ : Fin (2 * m - 1) → Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := fun i ↦
    @Finset.image _ _ (Classical.decEq _) tr (cleanSegments A' B' (i.val + 1))
  have htr_join : ∀ s' ∈ joiningSegments A' B', tr s' ∈ joiningSegments A B := by
    intro s' hs'
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_joiningSegments_iff.mp hs'
    let a := eA.symm ⟨a', ha'⟩
    let b := eB.symm ⟨b', hb'⟩
    have ha_eq : transferPt A' B' e a' = a.1 := by
      have ha_mem : a' ∈ A' ∪ B' := Finset.mem_union_left B' ha'
      have he_a : e ⟨a.1, Finset.mem_union_left B a.2⟩ = ⟨a', ha_mem⟩ := by
        apply Subtype.ext
        rw [heA a]
        exact congrArg Subtype.val (eA.apply_symm_apply ⟨a', ha'⟩)
      have hes_a : e.symm ⟨a', ha_mem⟩ = ⟨a.1, Finset.mem_union_left B a.2⟩ :=
        e.symm_apply_eq.mpr he_a.symm
      dsimp [transferPt]
      split_ifs
      exact congrArg Subtype.val hes_a
    have hb_eq : transferPt A' B' e b' = b.1 := by
      have hb_mem : b' ∈ A' ∪ B' := Finset.mem_union_right A' hb'
      have he_b : e ⟨b.1, Finset.mem_union_right A b.2⟩ = ⟨b', hb_mem⟩ := by
        apply Subtype.ext
        rw [heB b]
        exact congrArg Subtype.val (eB.apply_symm_apply ⟨b', hb'⟩)
      have hes_b : e.symm ⟨b', hb_mem⟩ = ⟨b.1, Finset.mem_union_right A b.2⟩ :=
        e.symm_apply_eq.mpr he_b.symm
      dsimp [transferPt]
      split_ifs
      exact congrArg Subtype.val hes_b
    change s(transferPt A' B' e a', transferPt A' B' e b') ∈ joiningSegments A B
    rw [ha_eq, hb_eq]
    exact mem_joiningSegments_iff.mpr ⟨a.1, a.2, b.1, b.2, rfl⟩
  have hℱ_sub : ∀ i, ℱ i ⊆ joiningSegments A B := fun i s hs ↦ by
    obtain ⟨s', hs', rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hs
    exact htr_join s' (cleanSegments_subset_joiningSegments A' B' (i.val + 1) hs')
  have hℱ_card_cross : ∀ i, (ℱ i).card = (cleanSegments A' B' (i.val + 1)).card ∧
      EuclideanGeometry.IsCrossingFamily (ℱ i) := fun i ↦
    transferSeg_crossing e he_cross (cleanSegments_subset_joiningSegments A' B' (i.val + 1))
      (clean_segments_isCrossingFamily hprep (i.val + 1))
  have htr_inj_join : ∀ s₁ ∈ joiningSegments A' B', ∀ s₂ ∈ joiningSegments A' B',
      tr s₁ = tr s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    rcases s₁ with ⟨x₁, y₁⟩; rcases s₂ with ⟨x₂, y₂⟩
    have hx₁ : x₁ ∈ A' ∪ B' := mem_union_of_mem_joiningSegments hs₁ (Sym2.mem_mk_left _ _)
    have hy₁ : y₁ ∈ A' ∪ B' := mem_union_of_mem_joiningSegments hs₁ (Sym2.mem_mk_right _ _)
    have hx₂ : x₂ ∈ A' ∪ B' := mem_union_of_mem_joiningSegments hs₂ (Sym2.mem_mk_left _ _)
    have hy₂ : y₂ ∈ A' ∪ B' := mem_union_of_mem_joiningSegments hs₂ (Sym2.mem_mk_right _ _)
    simp only [tr, Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [transferPt_injOn e x₁ hx₁ x₂ hx₂ h1, transferPt_injOn e y₁ hy₁ y₂ hy₂ h2]
    · rw [transferPt_injOn e x₁ hx₁ y₂ hy₂ h1, transferPt_injOn e y₁ hy₁ x₂ hx₂ h2]
      simp
  have hℱ_disj : ∀ i j, i ≠ j → Disjoint (ℱ i) (ℱ j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro s hs₁ hs₂
    obtain ⟨s₁', hs₁', rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hs₁
    obtain ⟨s₂', hs₂', heq⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hs₂
    have hs'_eq := htr_inj_join s₂' (cleanSegments_subset_joiningSegments A' B' (j.val + 1) hs₂')
      s₁' (cleanSegments_subset_joiningSegments A' B' (i.val + 1) hs₁') heq
    subst hs'_eq
    exact Finset.disjoint_left.mp
      (disjoint_cleanSegments (A := A') (B := B') (by omega)) hs₁' hs₂'
  have hsum_clean :
      ∑ i : Fin (2 * m - 1), (ℱ i).card =
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), (cleanInters A' B' k).card := by
    calc ∑ i : Fin (2 * m - 1), (ℱ i).card
        = ∑ i : Fin (2 * m - 1), (cleanInters A' B' (i.val + 1)).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [(hℱ_card_cross i).1, card_cleanSegments]
      _ = ∑ k ∈ Finset.Icc 1 (2 * m - 1), (cleanInters A' B' k).card := by
            refine Finset.sum_bij (fun i _ ↦ i.val + 1) ?_ ?_ ?_ ?_
            · intro i _; rw [Finset.mem_Icc]; omega
            · intro i₁ _ i₂ _ h; ext; omega
            · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
              refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp; omega
            · intro _ _; rfl
  have hrb_sum :
      ∑ k ∈ Finset.Icc 1 (2 * m - 1),
          (@Finset.filter _ (fun q ↦ interLevel A' B' q = k) (Classical.decPred _)
            (rbInters A' B')).card = m ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := rbInters A' B')
      (f := interLevel A' B') (t := Finset.Icc 1 (2 * m - 1)) fun q hq ↦
      interLevel_mem_Icc hprep hm hA' hB' (rbInters_subset_allInters hprep hq)
    rw [card_rbInters hprep, hA', hB', ← sq] at hfib
    exact (Finset.sum_congr rfl fun k _ ↦
      congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans hfib.symm
  have hcard_union : (Finset.univ.biUnion ℱ).card = ∑ i : Fin (2 * m - 1), (ℱ i).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hℱ_disj i j hij
  have hbound_nat : m ^ 2 ≤ (Finset.univ.biUnion ℱ).card +
      2 * EuclideanGeometry.avoidanceDefect A B := by
    have h1 : m ^ 2 = ∑ k ∈ Finset.Icc 1 (2 * m - 1),
        ((cleanInters A' B' k).card + (nonCleanInters A' B' k).card) := by
      rw [← hrb_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (card_cleanInters_add_nonCleanInters A' B' k).symm
    have h2 : ∑ k ∈ Finset.Icc 1 (2 * m - 1), (nonCleanInters A' B' k).card ≤
        2 * EuclideanGeometry.avoidanceDefect A B := by
      calc ∑ k ∈ Finset.Icc 1 (2 * m - 1), (nonCleanInters A' B' k).card
          ≤ ∑ k ∈ Finset.Icc 1 (2 * m - 1), 2 * defectCount A' B' k :=
              Finset.sum_le_sum fun k _ ↦ card_nonClean_le_two_mul_defectCount hprep k
        _ = 2 * ∑ k ∈ Finset.Icc 1 (2 * m - 1), defectCount A' B' k :=
              (Finset.mul_sum _ _ 2).symm
        _ = 2 * EuclideanGeometry.avoidanceDefect A' B' := by
              rw [sum_defectCount hprep hm hA' hB']
        _ = 2 * EuclideanGeometry.avoidanceDefect A B := by rw [hdef_eq]
    rw [Finset.sum_add_distrib, ← hsum_clean, ← hcard_union] at h1
    omega
  have hunion_sub : Finset.univ.biUnion ℱ ⊆ joiningSegments A B :=
    Finset.biUnion_subset.mpr fun i _ ↦ hℱ_sub i
  have hsdiff_card : (joiningSegments A B \ Finset.univ.biUnion ℱ).card ≤
      2 * EuclideanGeometry.avoidanceDefect A B := by
    rw [Finset.card_sdiff_of_subset hunion_sub, card_joiningSegments_of_disjoint hsep.disjoint,
      hA, hB, ← sq]
    omega
  have havg : ∃ i : Fin (2 * m - 1),
      ((m : ℝ) ^ 2 - 2 * (EuclideanGeometry.avoidanceDefect A B : ℝ)) / (2 * (m : ℝ) - 1) ≤
        ((ℱ i).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hne_fin : (Finset.univ : Finset (Fin (2 * m - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ hlt i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hcast_den : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hden_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
      have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [hcast_den, mul_div_cancel₀ _ hden_pos.ne'] at hsum_lt
    have hsum_real : (m : ℝ) ^ 2 - 2 * (EuclideanGeometry.avoidanceDefect A B : ℝ) ≤
        ∑ i : Fin (2 * m - 1), ((ℱ i).card : ℝ) := by
      have h_le : (m : ℝ) ^ 2 ≤ ((Finset.univ.biUnion ℱ).card : ℝ) +
          2 * (EuclideanGeometry.avoidanceDefect A B : ℝ) := by exact_mod_cast hbound_nat
      rw [hcard_union, Nat.cast_sum] at h_le
      linarith
    linarith
  exact ⟨ℱ, hℱ_sub, fun i ↦ (hℱ_card_cross i).2, hℱ_disj, hsdiff_card, havg⟩

/-- Averaging size bound (`eq:bound`): under the hypotheses of `prop_deletion`, there is a
crossing family `F ⊆ joiningSegments A B` of size at least
`((m : ℝ) ^ 2 - 2 * (avoidanceDefect A B : ℝ)) / (2 * (m : ℝ) - 1)`. -/
theorem eq_bound {m : ℕ} (hm : 1 ≤ m) {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : A.card = m) (hB : B.card = m)
    (hsep : EuclideanGeometry.AreSeparatedSets A B)
    (hgp : EuclideanSpace.IsInGeneralPositionSet (A ∪ B)) :
    ∃ F ⊆ joiningSegments A B, EuclideanGeometry.IsCrossingFamily F ∧
      ((m : ℝ) ^ 2 - 2 * (EuclideanGeometry.avoidanceDefect A B : ℝ)) / (2 * (m : ℝ) - 1) ≤
        (F.card : ℝ) := by
  obtain ⟨ℱ, hsub, hcross, _, _, i, hi⟩ := prop_deletion hm hA hB hsep hgp
  exact ⟨ℱ i, hsub i, hcross i, hi⟩

/-- Linear quarter-size crossing family when `4 * avoidanceDefect A B ≤ m ^ 2`. -/
theorem exists_crossingFamily_div_four_of_defect_le {m : ℕ} (hm : 1 ≤ m)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hA : A.card = m) (hB : B.card = m)
    (hsep : EuclideanGeometry.AreSeparatedSets A B)
    (hgp : EuclideanSpace.IsInGeneralPositionSet (A ∪ B))
    (hdef : 4 * EuclideanGeometry.avoidanceDefect A B ≤ m ^ 2) :
    ∃ F ⊆ joiningSegments A B, EuclideanGeometry.IsCrossingFamily F ∧
      (m : ℝ) / 4 ≤ (F.card : ℝ) ∧ m / 4 ≤ F.card := by
  obtain ⟨F, hsub, hcross, hbound⟩ := eq_bound hm hA hB hsep hgp
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdef_r : 4 * (EuclideanGeometry.avoidanceDefect A B : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast hdef
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hq : (m : ℝ) / 4 ≤
      ((m : ℝ) ^ 2 - 2 * (EuclideanGeometry.avoidanceDefect A B : ℝ)) / (2 * (m : ℝ) - 1) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hreal : (m : ℝ) / 4 ≤ (F.card : ℝ) := hq.trans hbound
  have hnat_mul : m ≤ 4 * F.card := by
    exact_mod_cast (by linarith : (m : ℝ) ≤ 4 * (F.card : ℝ))
  exact ⟨F, hsub, hcross, hreal, by omega⟩

end DeletionProposition

end Papers.arxiv_2609_29449
