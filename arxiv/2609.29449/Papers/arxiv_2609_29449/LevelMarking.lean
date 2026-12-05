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

public import Papers.arxiv_2609_29449.DualArrangement

import Mathlib.Data.Finset.Sort

/-!
# Level-k Marking Rule, Transitions, and Deletion Bound

This module formalizes Section 4 of Tim Gehrunger's paper "Linear crossing families via dual
levels" (`arXiv:2609.29449`), working in a generically prepared configuration
(`IsGenericallyPrepared A B`).

## Main declarations

* `Papers.arxiv_2609_29449.MarksLineAtLevel`, `Papers.arxiv_2609_29449.marksAtLevel`,
  `Papers.arxiv_2609_29449.markCount`, `Papers.arxiv_2609_29449.IsMarkedAtLevel`: the level-`k`
  marking relation (`u_k(λ)` and marked lines).
* `Papers.arxiv_2609_29449.rbIntersOnAtLevel`, `Papers.arxiv_2609_29449.rbCountAtLevel`,
  `Papers.arxiv_2609_29449.IsCleanAtLevel`, `Papers.arxiv_2609_29449.nonCleanInters`:
  red-blue level-`k` intersections incident to `λ` (`d_k(λ)`), clean intersections, and
  discarded intersections.
* `Papers.arxiv_2609_29449.marked_of_red_exit_between`,
  `Papers.arxiv_2609_29449.marked_of_blue_entrance_between`,
  `Papers.arxiv_2609_29449.marked_of_transition_between`: transition marking lemma
  (`lem:marked-transition`).
* `Papers.arxiv_2609_29449.rbCount_le_one_add_markCount`: bound `d_k(λ) ≤ 1 + u_k(λ)`
  (`lem:repeat`), plus endpoint distinctness on unmarked lines.
* `Papers.arxiv_2609_29449.card_nonClean_le_two_mul_defectCount`: bound `(nonCleanInters A B
  k).card ≤ 2 * defectCount A B k` (`lem:count`).
-/

public section

namespace Papers.arxiv_2609_29449

open EuclideanGeometry Convex
open scoped EuclideanGeometry
open PaperLib

/-! ### 1. The Level-k Marking Rule and Clean Intersections -/

section MarkingDefs

/-- At level `k`, a defective same-color intersection `q` **marks** a line `L` if either `q` is a
defective red-red intersection and `L` is its larger-slope (exiting) red line, or `q` is a
defective blue-blue intersection and `L` is its smaller-slope (entering) blue line. -/
def MarksLineAtLevel (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (q : Sym2 AffineLine2D) (L : AffineLine2D) : Prop :=
  q ∈ defectiveInters A B k ∧ L ∈ q ∧
    ((q ∈ rrInters A ∧ ∀ L' ∈ q, L' ≠ L → L'.slope < L.slope) ∨
     (q ∈ bbInters B ∧ ∀ L' ∈ q, L' ≠ L → L.slope < L'.slope))

/-- Definitional unfolding of `MarksLineAtLevel`. -/
theorem marksLineAtLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (q : Sym2 AffineLine2D) (L : AffineLine2D) :
    MarksLineAtLevel A B k q L ↔
      q ∈ defectiveInters A B k ∧ L ∈ q ∧
        ((q ∈ rrInters A ∧ ∀ L' ∈ q, L' ≠ L → L'.slope < L.slope) ∨
         (q ∈ bbInters B ∧ ∀ L' ∈ q, L' ≠ L → L.slope < L'.slope)) := Iff.rfl

/-- Characterization of `MarksLineAtLevel`. -/
@[simp, grind =]
theorem marksLineAtLevel_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} {L : AffineLine2D} :
    MarksLineAtLevel A B k q L ↔
      q ∈ defectiveInters A B k ∧ L ∈ q ∧
        ((q ∈ rrInters A ∧ ∀ L' ∈ q, L' ≠ L → L'.slope < L.slope) ∨
         (q ∈ bbInters B ∧ ∀ L' ∈ q, L' ≠ L → L.slope < L'.slope)) := Iff.rfl

/-- Any line marked by `q` at level `k` belongs to `allLines A B`. -/
theorem mem_allLines_of_marksLineAtLevel {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} {L : AffineLine2D} (h : MarksLineAtLevel A B k q L) :
    L ∈ allLines A B :=
  mem_allLines_of_mem_allInters (mem_defectiveInters_iff.mp h.1).1 h.2.1

/-- Under generic preparation, each defective intersection marks at most one line. -/
theorem eq_of_marksLineAtLevel {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {k : ℕ} {q : Sym2 AffineLine2D}
    {L₁ L₂ : AffineLine2D} (h₁ : MarksLineAtLevel A B k q L₁)
    (h₂ : MarksLineAtLevel A B k q L₂) : L₁ = L₂ := by
  by_contra hne
  rcases h₁.2.2 with ⟨hrr₁, hs₁⟩ | ⟨hbb₁, hs₁⟩
  · rcases h₂.2.2 with ⟨_, hs₂⟩ | ⟨hbb₂, _⟩
    · have h12 := hs₁ L₂ h₂.2.1 (Ne.symm hne)
      have h21 := hs₂ L₁ h₁.2.1 hne
      exact lt_asymm h12 h21
    · exact Finset.disjoint_left.mp (disjoint_rrInters_bbInters hprep) hrr₁ hbb₂
  · rcases h₂.2.2 with ⟨hrr₂, _⟩ | ⟨_, hs₂⟩
    · exact Finset.disjoint_right.mp (disjoint_rrInters_bbInters hprep) hbb₁ hrr₂
    · have h12 := hs₁ L₂ h₂.2.1 (Ne.symm hne)
      have h21 := hs₂ L₁ h₁.2.1 hne
      exact lt_asymm h12 h21

/-- Under generic preparation, every defective level-`k` intersection marks some line in
`allLines A B`. -/
theorem exists_marksLineAtLevel_of_mem_defectiveInters
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hprep : IsGenericallyPrepared A B)
    {k : ℕ} {q : Sym2 AffineLine2D} (hq : q ∈ defectiveInters A B k) :
    ∃ L ∈ allLines A B, MarksLineAtLevel A B k q L := by
  obtain ⟨_, hdef, _⟩ := mem_defectiveInters_iff.mp hq
  rw [isDefectiveInter_iff] at hdef
  rcases hdef with ⟨hrr, _⟩ | ⟨hbb, _⟩
  · obtain ⟨r₁, hr₁, r₂, hr₂, hne, rfl⟩ := mem_rrInters_iff.mp hrr
    have h₁ : r₁ ∈ allLines A B := mem_allLines_iff.mpr (Or.inl hr₁)
    have h₂ : r₂ ∈ allLines A B := mem_allLines_iff.mpr (Or.inl hr₂)
    rcases lt_or_gt_of_ne (slope_ne_of_ne hprep h₁ h₂ hne) with hlt | hgt
    · refine ⟨r₂, h₂, hq, Sym2.mem_mk_right _ _, Or.inl ⟨hrr, fun L' hL' hL'ne ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hL' with rfl | rfl
      · exact hlt
      · exact absurd rfl hL'ne
    · refine ⟨r₁, h₁, hq, Sym2.mem_mk_left _ _, Or.inl ⟨hrr, fun L' hL' hL'ne ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hL' with rfl | rfl
      · exact absurd rfl hL'ne
      · exact hgt
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩ := mem_bbInters_iff.mp hbb
    have h₁ : b₁ ∈ allLines A B := mem_allLines_iff.mpr (Or.inr hb₁)
    have h₂ : b₂ ∈ allLines A B := mem_allLines_iff.mpr (Or.inr hb₂)
    rcases lt_or_gt_of_ne (slope_ne_of_ne hprep h₁ h₂ hne) with hlt | hgt
    · refine ⟨b₁, h₁, hq, Sym2.mem_mk_left _ _, Or.inr ⟨hbb, fun L' hL' hL'ne ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hL' with rfl | rfl
      · exact absurd rfl hL'ne
      · exact hlt
    · refine ⟨b₂, h₂, hq, Sym2.mem_mk_right _ _, Or.inr ⟨hbb, fun L' hL' hL'ne ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hL' with rfl | rfl
      · exact hgt
      · exact absurd rfl hL'ne

/-- The finite set of defective level-`k` intersections that mark `L`. -/
noncomputable def marksAtLevel (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) : Finset (Sym2 AffineLine2D) :=
  @Finset.filter _ (fun q ↦ MarksLineAtLevel A B k q L) (Classical.decPred _)
    (defectiveInters A B k)

/-- Definitional unfolding of `marksAtLevel`. -/
theorem marksAtLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) :
    marksAtLevel A B k L =
      @Finset.filter _ (fun q ↦ MarksLineAtLevel A B k q L) (Classical.decPred _)
        (defectiveInters A B k) := by rfl

/-- Membership characterization of `marksAtLevel`. -/
@[simp, grind =]
theorem mem_marksAtLevel_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {L : AffineLine2D} {q : Sym2 AffineLine2D} :
    q ∈ marksAtLevel A B k L ↔ MarksLineAtLevel A B k q L := by
  rw [marksAtLevel_def]; simp only [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The mark count `u_k(L)` received by `L` at level `k`. -/
noncomputable def markCount (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) : ℕ :=
  (marksAtLevel A B k L).card

/-- Definitional unfolding of `markCount`. -/
theorem markCount_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) :
    markCount A B k L = (marksAtLevel A B k L).card := by rfl

/-- A line `L` is **marked at level `k`** if it receives at least one mark at level `k`. -/
def IsMarkedAtLevel (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) : Prop :=
  0 < markCount A B k L

/-- Definitional unfolding of `IsMarkedAtLevel`. -/
theorem isMarkedAtLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) :
    IsMarkedAtLevel A B k L ↔ 0 < markCount A B k L := Iff.rfl

/-- Characterization of `IsMarkedAtLevel`. -/
@[simp, grind =]
theorem isMarkedAtLevel_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {L : AffineLine2D} :
    IsMarkedAtLevel A B k L ↔ 0 < markCount A B k L := Iff.rfl

/-- Existential characterization of `IsMarkedAtLevel`. -/
theorem isMarkedAtLevel_iff_exists {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {L : AffineLine2D} :
    IsMarkedAtLevel A B k L ↔ ∃ q, MarksLineAtLevel A B k q L := by
  rw [isMarkedAtLevel_iff, markCount_def, Finset.card_pos]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, mem_marksAtLevel_iff.mp hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, mem_marksAtLevel_iff.mpr hq⟩⟩

/-- Red-blue level-`k` intersections lying on `L`. -/
noncomputable def rbIntersOnAtLevel (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) : Finset (Sym2 AffineLine2D) :=
  @Finset.filter _ (fun q ↦ interLevel A B q = k ∧ L ∈ q) (Classical.decPred _) (rbInters A B)

/-- Definitional unfolding of `rbIntersOnAtLevel`. -/
theorem rbIntersOnAtLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) :
    rbIntersOnAtLevel A B k L =
      @Finset.filter _ (fun q ↦ interLevel A B q = k ∧ L ∈ q) (Classical.decPred _)
        (rbInters A B) := by rfl

/-- Membership characterization of `rbIntersOnAtLevel`. -/
@[simp, grind =]
theorem mem_rbIntersOnAtLevel_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {L : AffineLine2D} {q : Sym2 AffineLine2D} :
    q ∈ rbIntersOnAtLevel A B k L ↔ q ∈ rbInters A B ∧ interLevel A B q = k ∧ L ∈ q := by
  rw [rbIntersOnAtLevel_def]; simp only [Finset.mem_filter]

/-- The number `d_k(L)` of red-blue level-`k` intersections on `L`. -/
noncomputable def rbCountAtLevel (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) : ℕ :=
  (rbIntersOnAtLevel A B k L).card

/-- Definitional unfolding of `rbCountAtLevel`. -/
theorem rbCountAtLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineLine2D) :
    rbCountAtLevel A B k L = (rbIntersOnAtLevel A B k L).card := by rfl

/-- A red-blue level-`k` intersection `q` is **clean at level `k`** if neither line passing
through `q` is marked at level `k`. -/
def IsCleanAtLevel (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (q : Sym2 AffineLine2D) : Prop :=
  q ∈ rbInters A B ∧ interLevel A B q = k ∧ ∀ L ∈ q, ¬ IsMarkedAtLevel A B k L

/-- Definitional unfolding of `IsCleanAtLevel`. -/
theorem isCleanAtLevel_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (q : Sym2 AffineLine2D) :
    IsCleanAtLevel A B k q ↔
      q ∈ rbInters A B ∧ interLevel A B q = k ∧ ∀ L ∈ q, ¬ IsMarkedAtLevel A B k L := Iff.rfl

/-- Characterization of `IsCleanAtLevel`. -/
@[simp, grind =]
theorem isCleanAtLevel_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} :
    IsCleanAtLevel A B k q ↔
      q ∈ rbInters A B ∧ interLevel A B q = k ∧ ∀ L ∈ q, ¬ IsMarkedAtLevel A B k L := Iff.rfl

/-- Non-clean red-blue intersections at level `k` (those discarded by the marking rule). -/
noncomputable def nonCleanInters (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Finset (Sym2 AffineLine2D) :=
  @Finset.filter _ (fun q ↦ interLevel A B q = k ∧ ¬ IsCleanAtLevel A B k q)
    (Classical.decPred _) (rbInters A B)

/-- Definitional unfolding of `nonCleanInters`. -/
theorem nonCleanInters_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    nonCleanInters A B k =
      @Finset.filter _ (fun q ↦ interLevel A B q = k ∧ ¬ IsCleanAtLevel A B k q)
        (Classical.decPred _) (rbInters A B) := by rfl

/-- Membership characterization of `nonCleanInters`. -/
@[simp, grind =]
theorem mem_nonCleanInters_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} :
    q ∈ nonCleanInters A B k ↔
      q ∈ rbInters A B ∧ interLevel A B q = k ∧ ¬ IsCleanAtLevel A B k q := by
  rw [nonCleanInters_def]; simp only [Finset.mem_filter]

/-- Witness characterization of membership in `nonCleanInters`. -/
theorem mem_nonCleanInters_iff_exists_marked {A B : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Sym2 AffineLine2D} :
    q ∈ nonCleanInters A B k ↔
      q ∈ rbInters A B ∧ interLevel A B q = k ∧ ∃ L ∈ q, IsMarkedAtLevel A B k L := by
  rw [mem_nonCleanInters_iff, isCleanAtLevel_iff]
  constructor
  · rintro ⟨hq, hk, hnc⟩
    refine ⟨hq, hk, ?_⟩
    by_contra hno
    push Not at hno
    exact hnc ⟨hq, hk, hno⟩
  · rintro ⟨hq, hk, L, hL, hmark⟩
    exact ⟨hq, hk, fun hc ↦ hc.2.2 L hL hmark⟩

end MarkingDefs

/-! ### 2. Transition Marking Lemma (`lem:marked-transition`) -/

section TransitionMarking

private lemma exists_other_line_of_mem_allInters {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    {q : Sym2 AffineLine2D} (hq : q ∈ allInters A B) {L : AffineLine2D} (hL : L ∈ q) :
    ∃ L' ∈ allLines A B, L' ≠ L ∧ q = s(L, L') := by
  obtain ⟨L₁, h₁, L₂, h₂, hne, rfl⟩ := mem_allInters_iff.mp hq
  rcases Sym2.mem_iff.mp hL with rfl | rfl
  · exact ⟨L₂, h₂, hne.symm, rfl⟩
  · exact ⟨L₁, h₁, hne, Sym2.eq_swap⟩

/-- Red transition marking: if a red line `r` lies strictly between two blue lines throughout
`(u, v)` and exits `lowestLines A B k` between non-intersection coordinates `u < v`, then some
defective level-`k` intersection in `(u, v)` marks `r`. -/
theorem marked_of_red_exit_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {r b₁ b₂ : AffineLine2D}
    (hr : r ∈ redLines A) (hb₁ : b₁ ∈ blueLines B) (hb₂ : b₂ ∈ blueLines B)
    {u v : ℝ} (huv : u < v)
    (huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v)
    (hru : r ∈ lowestLines A B k u) (hrv : r ∉ lowestLines A B k v)
    (hbet : ∀ x ∈ Set.Ioo u v,
      (b₁.eval x < r.eval x ∧ r.eval x < b₂.eval x) ∨
        (b₂.eval x < r.eval x ∧ r.eval x < b₁.eval x)) :
    ∃ q ∈ marksAtLevel A B k r, interXCoord q ∈ Set.Ioo u v := by
  obtain ⟨q, hq, hqx, hqk, hrq, hslope⟩ :=
    exists_exit_between hprep k huv huv_non hru hrv
  obtain ⟨L', hL'_all, hL'_ne, hq_eq⟩ := exists_other_line_of_mem_allInters hq hrq
  have hL'_slope : L'.slope < r.slope := hslope L' (hq_eq ▸ Sym2.mem_mk_right _ _) hL'_ne
  have hL'_not_blue : L' ∉ blueLines B := fun hL'b ↦
    lt_asymm hL'_slope ((red_slope_neg hprep hr).trans (blue_slope_pos hprep hL'b))
  have hL'_red : L' ∈ redLines A := (mem_allLines_iff.mp hL'_all).resolve_right hL'_not_blue
  have hq_rr : q ∈ rrInters A :=
    mem_rrInters_iff.mpr ⟨r, hr, L', hL'_red, hL'_ne.symm, hq_eq⟩
  have hr_eval : r.eval (interXCoord q) = interYCoord q :=
    eval_interXCoord_of_mem_allInters hprep hq hrq
  have hdef : IsDefectiveInter A B q := by
    refine isDefectiveInter_iff.mpr (Or.inl ⟨hq_rr, ?_⟩)
    rcases hbet (interXCoord q) hqx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact ⟨⟨b₁, hb₁, hr_eval ▸ hlo⟩, ⟨b₂, hb₂, hr_eval ▸ hhi⟩⟩
    · exact ⟨⟨b₂, hb₂, hr_eval ▸ hlo⟩, ⟨b₁, hb₁, hr_eval ▸ hhi⟩⟩
  have hq_def : q ∈ defectiveInters A B k := mem_defectiveInters_iff.mpr ⟨hq, hdef, hqk⟩
  exact ⟨q, mem_marksAtLevel_iff.mpr ⟨hq_def, hrq, Or.inl ⟨hq_rr, hslope⟩⟩, hqx⟩

/-- Blue transition marking: if a blue line `b` lies strictly between two red lines throughout
`(u, v)` and enters `lowestLines A B k` between non-intersection coordinates `u < v`, then some
defective level-`k` intersection in `(u, v)` marks `b`. -/
theorem marked_of_blue_entrance_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {b r₁ r₂ : AffineLine2D}
    (hb : b ∈ blueLines B) (hr₁ : r₁ ∈ redLines A) (hr₂ : r₂ ∈ redLines A)
    {u v : ℝ} (huv : u < v)
    (huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v)
    (hbu : b ∉ lowestLines A B k u) (hbv : b ∈ lowestLines A B k v)
    (hbet : ∀ x ∈ Set.Ioo u v,
      (r₁.eval x < b.eval x ∧ b.eval x < r₂.eval x) ∨
        (r₂.eval x < b.eval x ∧ b.eval x < r₁.eval x)) :
    ∃ q ∈ marksAtLevel A B k b, interXCoord q ∈ Set.Ioo u v := by
  obtain ⟨q, hq, hqx, hqk, hbq, hslope⟩ :=
    exists_entrance_between hprep k huv huv_non hbu hbv
  obtain ⟨L', hL'_all, hL'_ne, hq_eq⟩ := exists_other_line_of_mem_allInters hq hbq
  have hL'_slope : b.slope < L'.slope := hslope L' (hq_eq ▸ Sym2.mem_mk_right _ _) hL'_ne
  have hL'_not_red : L' ∉ redLines A := fun hL'r ↦
    lt_asymm hL'_slope ((red_slope_neg hprep hL'r).trans (blue_slope_pos hprep hb))
  have hL'_blue : L' ∈ blueLines B := (mem_allLines_iff.mp hL'_all).resolve_left hL'_not_red
  have hq_bb : q ∈ bbInters B :=
    mem_bbInters_iff.mpr ⟨b, hb, L', hL'_blue, hL'_ne.symm, hq_eq⟩
  have hb_eval : b.eval (interXCoord q) = interYCoord q :=
    eval_interXCoord_of_mem_allInters hprep hq hbq
  have hdef : IsDefectiveInter A B q := by
    refine isDefectiveInter_iff.mpr (Or.inr ⟨hq_bb, ?_⟩)
    rcases hbet (interXCoord q) hqx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact ⟨⟨r₁, hr₁, hb_eval ▸ hlo⟩, ⟨r₂, hr₂, hb_eval ▸ hhi⟩⟩
    · exact ⟨⟨r₂, hr₂, hb_eval ▸ hlo⟩, ⟨r₁, hr₁, hb_eval ▸ hhi⟩⟩
  have hq_def : q ∈ defectiveInters A B k := mem_defectiveInters_iff.mpr ⟨hq, hdef, hqk⟩
  exact ⟨q, mem_marksAtLevel_iff.mpr ⟨hq_def, hbq, Or.inr ⟨hq_bb, hslope⟩⟩, hqx⟩

/-- Transition marking lemma (`lem:marked-transition`): summarizes both the red-exit and
blue-entrance marking implications, including the consequence that unmarked lines cannot make the
corresponding transitions. -/
theorem marked_of_transition_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {u v : ℝ} (huv : u < v)
    (huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ u ∧ interXCoord q ≠ v) :
    (∀ {r b₁ b₂ : AffineLine2D}, r ∈ redLines A → b₁ ∈ blueLines B → b₂ ∈ blueLines B →
      (∀ x ∈ Set.Ioo u v,
        (b₁.eval x < r.eval x ∧ r.eval x < b₂.eval x) ∨
          (b₂.eval x < r.eval x ∧ r.eval x < b₁.eval x)) →
      r ∈ lowestLines A B k u → r ∉ lowestLines A B k v → IsMarkedAtLevel A B k r) ∧
    (∀ {b r₁ r₂ : AffineLine2D}, b ∈ blueLines B → r₁ ∈ redLines A → r₂ ∈ redLines A →
      (∀ x ∈ Set.Ioo u v,
        (r₁.eval x < b.eval x ∧ b.eval x < r₂.eval x) ∨
          (r₂.eval x < b.eval x ∧ b.eval x < r₁.eval x)) →
      b ∉ lowestLines A B k u → b ∈ lowestLines A B k v → IsMarkedAtLevel A B k b) :=
  ⟨fun hr hb₁ hb₂ hbet hru hrv ↦
    let ⟨q, hq, _⟩ := marked_of_red_exit_between hprep k hr hb₁ hb₂ huv huv_non hru hrv hbet
    isMarkedAtLevel_iff_exists.mpr ⟨q, mem_marksAtLevel_iff.mp hq⟩,
   fun hb hr₁ hr₂ hbet hbu hbv ↦
    let ⟨q, hq, _⟩ := marked_of_blue_entrance_between hprep k hb hr₁ hr₂ huv huv_non hbu hbv hbet
    isMarkedAtLevel_iff_exists.mpr ⟨q, mem_marksAtLevel_iff.mp hq⟩⟩

/-- Given two intersections `q₁, q₂ ∈ allInters A B` with `interXCoord q₁ < interXCoord q₂`, there
exist non-intersection coordinates `x₁, x₂` with `interXCoord q₁ < x₁ < x₂ < interXCoord q₂` and
outer coordinates `u₁ < interXCoord q₁`, `interXCoord q₂ < v₂` such that `[u₁, x₁]` isolates `q₁`
and `[x₂, v₂]` isolates `q₂`. -/
theorem exists_isolated_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {q₁ q₂ : Sym2 AffineLine2D}
    (hq₁ : q₁ ∈ allInters A B) (hq₂ : q₂ ∈ allInters A B)
    (hs : interXCoord q₁ < interXCoord q₂) :
    ∃ u₁ x₁ x₂ v₂ : ℝ,
      u₁ < interXCoord q₁ ∧ interXCoord q₁ < x₁ ∧
      x₁ < x₂ ∧ x₂ < interXCoord q₂ ∧ interXCoord q₂ < v₂ ∧
      (∀ q ∈ allInters A B, q ≠ q₁ → interXCoord q ∉ Set.Icc u₁ x₁) ∧
      (∀ q ∈ allInters A B, q ≠ q₂ → interXCoord q ∉ Set.Icc x₂ v₂) ∧
      (∀ q ∈ allInters A B, interXCoord q ≠ x₁ ∧ interXCoord q ≠ x₂) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, honly₁⟩ := exists_isolated_interval hprep hq₁
  obtain ⟨u₂, v₂, hu₂, hv₂, honly₂⟩ := exists_isolated_interval hprep hq₂
  set s₁ := interXCoord q₁
  set s₂ := interXCoord q₂
  set δ := (s₂ - s₁) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set x₁ := min v₁ (s₁ + δ)
  set x₂ := max u₂ (s₂ - δ)
  have hx₁_gt : s₁ < x₁ := lt_min hv₁ (by linarith)
  have hx₂_lt : x₂ < s₂ := max_lt hu₂ (by linarith)
  have hx₁₂ : x₁ < x₂ := by
    have h1 : x₁ ≤ s₁ + δ := min_le_right _ _
    have h2 : s₂ - δ ≤ x₂ := le_max_right _ _
    have h3 : s₁ + δ < s₂ - δ := by dsimp [δ]; linarith
    linarith
  have hiso₁ : ∀ q ∈ allInters A B, q ≠ q₁ → interXCoord q ∉ Set.Icc u₁ x₁ :=
    fun q hq hne hm ↦ honly₁ q hq hne ⟨hm.1, hm.2.trans (min_le_left _ _)⟩
  have hiso₂ : ∀ q ∈ allInters A B, q ≠ q₂ → interXCoord q ∉ Set.Icc x₂ v₂ :=
    fun q hq hne hm ↦ honly₂ q hq hne ⟨(le_max_left _ _).trans hm.1, hm.2⟩
  refine ⟨u₁, x₁, x₂, v₂, hu₁, hx₁_gt, hx₁₂, hx₂_lt, hv₂, hiso₁, hiso₂, fun q hq ↦ ⟨?_, ?_⟩⟩
  · by_cases hqq₁ : q = q₁
    · rw [hqq₁]; exact hx₁_gt.ne
    · exact fun heq ↦ hiso₁ q hq hqq₁ (by rw [heq]; exact ⟨(hu₁.trans hx₁_gt).le, le_rfl⟩)
  · by_cases hqq₂ : q = q₂
    · rw [hqq₂]; exact hx₂_lt.ne'
    · exact fun heq ↦ hiso₂ q hq hqq₂ (by rw [heq]; exact ⟨le_rfl, (hx₂_lt.trans hv₂).le⟩)

end TransitionMarking

/-! ### 3. Repeated Appearances (`lem:repeat`) and Deletion Bound (`lem:count`) -/

section RepeatAndCount

private lemma red_blue_order_between {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {r b : AffineLine2D}
    (hr : r ∈ redLines A) (hb : b ∈ blueLines B) :
    (∀ x : ℝ, interXCoord s(r, b) < x → r.eval x < b.eval x) ∧
    (∀ x : ℝ, x < interXCoord s(r, b) → b.eval x < r.eval x) := by
  have hsl : r.slope < b.slope := (red_slope_neg hprep hr).trans (blue_slope_pos hprep hb)
  have hev : r.eval (interXCoord s(r, b)) = b.eval (interXCoord s(r, b)) := by
    simpa [interXCoord_mk] using AffineLine2D.eval_interX_eq hsl.ne
  constructor <;> intro x hx <;>
    have hdiff : b.eval x - r.eval x =
        (b.slope - r.slope) * (x - interXCoord s(r, b)) := by
      simp only [AffineLine2D.eval_apply] at hev ⊢; linarith
  · linarith [mul_pos (sub_pos.mpr hsl) (sub_pos.mpr hx)]
  · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hsl) (sub_neg.mpr hx)]

private lemma exists_mark_between_consecutive_rb {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {k : ℕ} {L : AffineLine2D}
    (hL : L ∈ allLines A B) {q₁ q₂ : Sym2 AffineLine2D}
    (hq₁ : q₁ ∈ rbIntersOnAtLevel A B k L) (hq₂ : q₂ ∈ rbIntersOnAtLevel A B k L)
    (hlt : interXCoord q₁ < interXCoord q₂) :
    ∃ q ∈ marksAtLevel A B k L, interXCoord q ∈ Set.Ioo (interXCoord q₁) (interXCoord q₂) := by
  obtain ⟨hq₁_rb, hq₁_lvl, hLq₁⟩ := mem_rbIntersOnAtLevel_iff.mp hq₁
  obtain ⟨hq₂_rb, hq₂_lvl, hLq₂⟩ := mem_rbIntersOnAtLevel_iff.mp hq₂
  have hq₁_all := rbInters_subset_allInters hprep hq₁_rb
  have hq₂_all := rbInters_subset_allInters hprep hq₂_rb
  obtain ⟨u₁, x₁, x₂, v₂, hu₁, hx₁, hx₁₂, hx₂, hv₂, hiso₁, hiso₂, hx_non⟩ :=
    exists_isolated_between hprep hq₁_all hq₂_all hlt
  have huv_non : ∀ q ∈ allInters A B, interXCoord q ≠ x₁ ∧ interXCoord q ≠ x₂ := fun q hq ↦
    ⟨(hx_non q hq).1, (hx_non q hq).2⟩
  rcases mem_allLines_iff.mp hL with hr | hb
  · obtain ⟨r₁, hr₁, b₁, hb₁, hq₁_eq⟩ := mem_rbInters_iff.mp hq₁_rb
    obtain ⟨r₂, hr₂, b₂, hb₂, hq₂_eq⟩ := mem_rbInters_iff.mp hq₂_rb
    have hL_eq₁ : L = r₁ := by
      have hm := hLq₁; rw [hq₁_eq] at hm
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · rfl
      · exact absurd hr (Finset.disjoint_right.mp (disjoint_redLines_blueLines hprep) hb₁)
    have hL_eq₂ : L = r₂ := by
      have hm := hLq₂; rw [hq₂_eq] at hm
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · rfl
      · exact absurd hr (Finset.disjoint_right.mp (disjoint_redLines_blueLines hprep) hb₂)
    rw [← hL_eq₁] at hq₁_eq
    rw [← hL_eq₂] at hq₂_eq
    have hsw₁ := sweep_rule_rb hprep hr hb₁ (hq₁_eq ▸ hu₁) (hq₁_eq ▸ hx₁)
      (fun q' hq' hne ↦ hiso₁ q' hq' (hq₁_eq ▸ hne))
    have hsw₂ := sweep_rule_rb hprep hr hb₂ (hq₂_eq ▸ hx₂) (hq₂_eq ▸ hv₂)
      (fun q' hq' hne ↦ hiso₂ q' hq' (hq₂_eq ▸ hne))
    have hL_in_x₁ : L ∈ lowestLines A B k x₁ := by
      simpa [← hq₁_eq, hq₁_lvl] using hsw₁.2.1
    have hL_not_x₂ : L ∉ lowestLines A B k x₂ := by
      simpa [← hq₂_eq, hq₂_lvl] using hsw₂.1
    have hbet : ∀ x ∈ Set.Ioo x₁ x₂,
        (b₁.eval x < L.eval x ∧ L.eval x < b₂.eval x) ∨
          (b₂.eval x < L.eval x ∧ L.eval x < b₁.eval x) := fun x hx ↦ by
      refine Or.inr ⟨?_, ?_⟩
      · exact (red_blue_order_between hprep hr hb₂).2 x (hq₂_eq ▸ hx.2.trans hx₂)
      · exact (red_blue_order_between hprep hr hb₁).1 x (hq₁_eq ▸ hx₁.trans hx.1)
    obtain ⟨q, hq_m, hq_x⟩ :=
      marked_of_red_exit_between hprep k hr hb₁ hb₂ hx₁₂ huv_non hL_in_x₁ hL_not_x₂ hbet
    exact ⟨q, hq_m, hx₁.trans hq_x.1, hq_x.2.trans hx₂⟩
  · obtain ⟨r₁, hr₁, b₁, hb₁, hq₁_eq⟩ := mem_rbInters_iff.mp hq₁_rb
    obtain ⟨r₂, hr₂, b₂, hb₂, hq₂_eq⟩ := mem_rbInters_iff.mp hq₂_rb
    have hL_eq₁ : L = b₁ := by
      have hm := hLq₁; rw [hq₁_eq] at hm
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact absurd hb (Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₁)
      · rfl
    have hL_eq₂ : L = b₂ := by
      have hm := hLq₂; rw [hq₂_eq] at hm
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact absurd hb (Finset.disjoint_left.mp (disjoint_redLines_blueLines hprep) hr₂)
      · rfl
    rw [← hL_eq₁] at hq₁_eq
    rw [← hL_eq₂] at hq₂_eq
    have hsw₁ := sweep_rule_rb hprep hr₁ hb (hq₁_eq ▸ hu₁) (hq₁_eq ▸ hx₁)
      (fun q' hq' hne ↦ hiso₁ q' hq' (hq₁_eq ▸ hne))
    have hsw₂ := sweep_rule_rb hprep hr₂ hb (hq₂_eq ▸ hx₂) (hq₂_eq ▸ hv₂)
      (fun q' hq' hne ↦ hiso₂ q' hq' (hq₂_eq ▸ hne))
    have hL_not_x₁ : L ∉ lowestLines A B k x₁ := by
      simpa [← hq₁_eq, hq₁_lvl] using hsw₁.2.2.2
    have hL_in_x₂ : L ∈ lowestLines A B k x₂ := by
      simpa [← hq₂_eq, hq₂_lvl] using hsw₂.2.2.1
    have hbet : ∀ x ∈ Set.Ioo x₁ x₂,
        (r₁.eval x < L.eval x ∧ L.eval x < r₂.eval x) ∨
          (r₂.eval x < L.eval x ∧ L.eval x < r₁.eval x) := fun x hx ↦ by
      refine Or.inl ⟨?_, ?_⟩
      · exact (red_blue_order_between hprep hr₁ hb).1 x (hq₁_eq ▸ hx₁.trans hx.1)
      · exact (red_blue_order_between hprep hr₂ hb).2 x (hq₂_eq ▸ hx.2.trans hx₂)
    obtain ⟨q, hq_m, hq_x⟩ :=
      marked_of_blue_entrance_between hprep k hb hr₁ hr₂ hx₁₂ huv_non hL_not_x₁ hL_in_x₂ hbet
    exact ⟨q, hq_m, hx₁.trans hq_x.1, hq_x.2.trans hx₂⟩

/-- Repeated-appearance bound (`lem:repeat`): every line `L ∈ allLines A B` satisfies
`rbCountAtLevel A B k L ≤ 1 + markCount A B k L`. -/
theorem rbCount_le_one_add_markCount {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {L : AffineLine2D} (hL : L ∈ allLines A B) :
    rbCountAtLevel A B k L ≤ 1 + markCount A B k L := by
  classical
  let S := rbIntersOnAtLevel A B k L
  change S.card ≤ 1 + (marksAtLevel A B k L).card
  by_cases hS : S.card ≤ 1
  · omega
  · have hS_gt : 1 ≤ S.card := by omega
    let X : Finset ℝ := S.image interXCoord
    have hS_sub : S ⊆ allInters A B := fun q hq ↦
      rbInters_subset_allInters hprep (mem_rbIntersOnAtLevel_iff.mp hq).1
    have hX_card : X.card = S.card :=
      Finset.card_image_of_injOn ((interXCoord_injOn hprep).mono hS_sub)
    let e : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin X.card,
        ∃ q ∈ S, interXCoord q = e i := fun i ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem X rfl i)
    let qOf : Fin X.card → Sym2 AffineLine2D := fun i ↦ (he_mem i).choose
    have hqOf_mem : ∀ i, qOf i ∈ S := fun i ↦ (he_mem i).choose_spec.1
    have hqOf_x : ∀ i, interXCoord (qOf i) = e i := fun i ↦ (he_mem i).choose_spec.2
    have hgap_ex : ∀ i : Fin (X.card - 1),
        ∃ q ∈ marksAtLevel A B k L,
          interXCoord q ∈ Set.Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩) := fun i ↦ by
      let i0 : Fin X.card := ⟨i.val, by omega⟩
      let i1 : Fin X.card := ⟨i.val + 1, by omega⟩
      have hlt_x : interXCoord (qOf i0) < interXCoord (qOf i1) := by
        rw [hqOf_x i0, hqOf_x i1]
        exact e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
      obtain ⟨q, hqm, hqx⟩ :=
        exists_mark_between_consecutive_rb hprep hL (hqOf_mem i0) (hqOf_mem i1) hlt_x
      exact ⟨q, hqm, by linarith [hqx.1, hqOf_x i0], by linarith [hqx.2, hqOf_x i1]⟩
    let gapMark : Fin (X.card - 1) → Sym2 AffineLine2D := fun i ↦ (hgap_ex i).choose
    have hgap_mem : ∀ i : Fin (X.card - 1), gapMark i ∈ marksAtLevel A B k L := fun i ↦
      (hgap_ex i).choose_spec.1
    have hgap_x : ∀ i : Fin (X.card - 1),
        interXCoord (gapMark i) ∈
          Set.Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩) := fun i ↦
      (hgap_ex i).choose_spec.2
    have hgap_inj : Function.Injective gapMark := fun i j hij ↦ by
      by_contra hne
      have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · have h1 := (hgap_x i).2
        have h2 := (hgap_x j).1
        have hle : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
          e.monotone (Fin.le_def.mpr (show i.val + 1 ≤ j.val by omega))
        have hxeq : interXCoord (gapMark i) = interXCoord (gapMark j) := congrArg interXCoord hij
        linarith
      · have h1 := (hgap_x j).2
        have h2 := (hgap_x i).1
        have hle : e ⟨j.val + 1, by omega⟩ ≤ e ⟨i.val, by omega⟩ :=
          e.monotone (Fin.le_def.mpr (show j.val + 1 ≤ i.val by omega))
        have hxeq : interXCoord (gapMark i) = interXCoord (gapMark j) := congrArg interXCoord hij
        linarith
    have hcard_le : X.card - 1 ≤ (marksAtLevel A B k L).card := by
      have hfin := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (X.card - 1))))
        gapMark (fun i _ ↦ hgap_mem i) (fun i _ j _ h ↦ hgap_inj h)
      simpa using hfin
    omega

/-- An unmarked line passes through at most one red-blue level-`k` intersection. -/
theorem rbCount_le_one_of_not_isMarkedAtLevel {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) {L : AffineLine2D} (hL : L ∈ allLines A B)
    (hunm : ¬ IsMarkedAtLevel A B k L) : rbCountAtLevel A B k L ≤ 1 := by
  have h0 : markCount A B k L = 0 := by
    by_contra hpos
    exact hunm (isMarkedAtLevel_iff.mpr (Nat.pos_of_ne_zero hpos))
  have hle := rbCount_le_one_add_markCount hprep k hL
  omega

/-- Two red-blue level-`k` intersections sharing an unmarked line must be equal. -/
theorem eq_of_mem_rbInters_of_not_isMarkedAtLevel {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) {k : ℕ} {L : AffineLine2D}
    (hunm : ¬ IsMarkedAtLevel A B k L) {q₁ q₂ : Sym2 AffineLine2D} (hq₁ : q₁ ∈ rbInters A B)
    (hk₁ : interLevel A B q₁ = k) (hLq₁ : L ∈ q₁) (hq₂ : q₂ ∈ rbInters A B)
    (hk₂ : interLevel A B q₂ = k) (hLq₂ : L ∈ q₂) : q₁ = q₂ := by
  have hL : L ∈ allLines A B :=
    mem_allLines_of_mem_allInters (rbInters_subset_allInters hprep hq₁) hLq₁
  have hle := rbCount_le_one_of_not_isMarkedAtLevel hprep k hL hunm
  rw [rbCountAtLevel_def, Finset.card_le_one] at hle
  exact hle q₁ (mem_rbIntersOnAtLevel_iff.mpr ⟨hq₁, hk₁, hLq₁⟩)
    q₂ (mem_rbIntersOnAtLevel_iff.mpr ⟨hq₂, hk₂, hLq₂⟩)

/-- Total marks identity at level `k`:
`∑ L ∈ allLines A B, markCount A B k L = defectCount A B k`. -/
theorem sum_markCount_eq_defectCount {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) :
    ∑ L ∈ allLines A B, markCount A B k L = defectCount A B k := by
  classical
  let f : Sym2 AffineLine2D → AffineLine2D := fun q ↦
    if h : ∃ L, MarksLineAtLevel A B k q L then h.choose else AffineLine2D.dualLine 0
  have hf_spec : ∀ q ∈ defectiveInters A B k, MarksLineAtLevel A B k q (f q) := fun q hq ↦ by
    obtain ⟨L, _, hL⟩ := exists_marksLineAtLevel_of_mem_defectiveInters hprep hq
    dsimp [f]; split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨L, hL⟩ h
  have hf_map : ∀ q ∈ defectiveInters A B k, f q ∈ allLines A B := fun q hq ↦
    mem_allLines_of_marksLineAtLevel (hf_spec q hq)
  have hfib := Finset.card_eq_sum_card_fiberwise hf_map
  rw [defectCount_def, hfib]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rw [markCount_def]
  congr 1; ext q
  simp only [Finset.mem_filter, mem_marksAtLevel_iff]
  constructor
  · intro hm; exact ⟨hm.1, eq_of_marksLineAtLevel hprep (hf_spec q hm.1) hm⟩
  · rintro ⟨hq, hfq⟩; have h := hf_spec q hq; rwa [hfq] at h

/-- Deletion bound (`lem:count`): at most `2 * defectCount A B k` red-blue level-`k` intersections
are not clean. -/
theorem card_nonClean_le_two_mul_defectCount {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hprep : IsGenericallyPrepared A B) (k : ℕ) :
    (nonCleanInters A B k).card ≤ 2 * defectCount A B k := by
  classical
  let S : Finset AffineLine2D :=
    (allLines A B).filter fun L ↦ IsMarkedAtLevel A B k L
  have hsub : nonCleanInters A B k ⊆ S.biUnion (rbIntersOnAtLevel A B k) := by
    intro q hq
    obtain ⟨hq_rb, hq_lvl, L, hLq, hmark⟩ := mem_nonCleanInters_iff_exists_marked.mp hq
    have hL_all : L ∈ allLines A B :=
      mem_allLines_of_mem_allInters (rbInters_subset_allInters hprep hq_rb) hLq
    exact Finset.mem_biUnion.mpr
      ⟨L, Finset.mem_filter.mpr ⟨hL_all, hmark⟩,
        mem_rbIntersOnAtLevel_iff.mpr ⟨hq_rb, hq_lvl, hLq⟩⟩
  have hle_sum : (nonCleanInters A B k).card ≤ ∑ L ∈ S, rbCountAtLevel A B k L := by
    calc (nonCleanInters A B k).card
        ≤ (S.biUnion (rbIntersOnAtLevel A B k)).card := Finset.card_le_card hsub
      _ ≤ ∑ L ∈ S, (rbIntersOnAtLevel A B k L).card := Finset.card_biUnion_le
      _ = ∑ L ∈ S, rbCountAtLevel A B k L := by
          refine Finset.sum_congr rfl fun L _ ↦ (rbCountAtLevel_def A B k L).symm
  have hle_two : ∑ L ∈ S, rbCountAtLevel A B k L ≤ ∑ L ∈ S, 2 * markCount A B k L := by
    refine Finset.sum_le_sum fun L hL ↦ ?_
    obtain ⟨hL_all, hmark⟩ := Finset.mem_filter.mp hL
    have hu : 1 ≤ markCount A B k L := isMarkedAtLevel_iff.mp hmark
    have hrep := rbCount_le_one_add_markCount hprep k hL_all
    omega
  have hsum_eq : ∑ L ∈ S, markCount A B k L = defectCount A B k := by
    rw [← sum_markCount_eq_defectCount hprep k]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL hL_not ↦ ?_
    have hunm : ¬ IsMarkedAtLevel A B k L := fun hm ↦
      hL_not (Finset.mem_filter.mpr ⟨hL, hm⟩)
    rw [isMarkedAtLevel_iff, not_lt, Nat.le_zero] at hunm
    exact hunm
  calc (nonCleanInters A B k).card
      ≤ ∑ L ∈ S, rbCountAtLevel A B k L := hle_sum
    _ ≤ ∑ L ∈ S, 2 * markCount A B k L := hle_two
    _ = 2 * ∑ L ∈ S, markCount A B k L := (Finset.mul_sum S (markCount A B k) 2).symm
    _ = 2 * defectCount A B k := by rw [hsum_eq]

end RepeatAndCount

end Papers.arxiv_2609_29449
