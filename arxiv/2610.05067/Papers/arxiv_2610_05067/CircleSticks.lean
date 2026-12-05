module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Circle Stick Partitions and Splitting Realization

This module formalizes under standard Lean axioms the canonical `[0, 1)` coordinates and
half-open arcs on `UnitAddCircle`, tuple stick-length multisets, circle-arc partitions,
permutation and rotation invariance, and forward and converse stick-splitting realization.

## Main declarations

* `Papers.arxiv_2610_05067.circleRep`, `Papers.arxiv_2610_05067.circleArc`: canonical `[0, 1)`
  coordinates, half-open forward arcs on `UnitAddCircle`, Haar/Lebesgue volume `volume_circleArc`,
  and disjoint arc splitting.
* `Papers.arxiv_2610_05067.tupleSortedReps`, `Papers.arxiv_2610_05067.tupleStickList`,
  `Papers.arxiv_2610_05067.tupleAscSticks`, `Papers.arxiv_2610_05067.tupleStickLengths`,
  `Papers.arxiv_2610_05067.tupleCircleSticks`: sorted circle representatives, cyclic gap lists,
  stick-length multisets, circle-arc partitions, permutation and rotation invariance, and forward
  and converse stick-splitting realization theorems.

## Source correspondence

* Section 2: circle stick partition model and cyclic gap multisets on `UnitAddCircle`.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Circle coordinates and half-open arcs on `UnitAddCircle` -/

/-- The canonical representative in `[0, 1)` of a point on the unit additive circle `ℝ ⧸ ℤ`. -/
noncomputable def circleRep (p : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)

/-- Unfolding identity for `circleRep`. -/
theorem circleRep_def (p : UnitAddCircle) :
    circleRep p = (AddCircle.equivIco (1 : ℝ) 0 p : ℝ) := by rfl

/-- Every canonical circle representative belongs to `[0, 1)`. -/
theorem circleRep_mem_Ico (p : UnitAddCircle) : circleRep p ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [circleRep] using (AddCircle.equivIco (1 : ℝ) 0 p).2

/-- Every canonical circle representative is nonnegative. -/
theorem circleRep_nonneg (p : UnitAddCircle) : 0 ≤ circleRep p := (circleRep_mem_Ico p).1

/-- Every canonical circle representative is strictly less than `1`. -/
theorem circleRep_lt_one (p : UnitAddCircle) : circleRep p < 1 := (circleRep_mem_Ico p).2

/-- Projecting `circleRep p` back to `UnitAddCircle` recovers `p`. -/
@[simp]
theorem coe_circleRep (p : UnitAddCircle) : ((circleRep p : ℝ) : UnitAddCircle) = p :=
  AddCircle.coe_equivIco

/-- The canonical coordinate map `circleRep` is injective. -/
theorem circleRep_injective : Function.Injective circleRep := fun p q h ↦ by
  rw [← coe_circleRep p, ← coe_circleRep q, h]

/-- Two points on `UnitAddCircle` have equal canonical representatives iff they are equal. -/
@[simp]
theorem circleRep_inj {p q : UnitAddCircle} : circleRep p = circleRep q ↔ p = q :=
  circleRep_injective.eq_iff

/-- A real number in `[0, 1)` is its own canonical circle representative. -/
theorem circleRep_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleRep (x : UnitAddCircle) = x :=
  AddCircle.equivIco_coe_of_mem (by simpa using hx)

/-- The canonical circle representative of the class of `x : ℝ` is `Int.fract x`. -/
@[simp]
theorem circleRep_coe_eq_fract (x : ℝ) : circleRep (x : UnitAddCircle) = Int.fract x := by
  simp [circleRep]

/-- The canonical circle representative of `0` is `0`. -/
@[simp]
theorem circleRep_zero : circleRep 0 = 0 := by
  rw [← AddCircle.coe_zero, circleRep_coe_eq_fract, Int.fract_zero]

/-- The canonical coordinate map `circleRep` is Borel measurable. -/
theorem measurable_circleRep : Measurable circleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/-- The half-open forward arc on `UnitAddCircle` starting at `p` of length `L`. -/
def circleArc (p : UnitAddCircle) (L : ℝ) : Set UnitAddCircle :=
  {z | ∃ t ∈ Set.Ico (0 : ℝ) L, z = p + (t : UnitAddCircle)}

/-- Unfolding identity for `circleArc`. -/
theorem circleArc_def (p : UnitAddCircle) (L : ℝ) :
    circleArc p L = {z | ∃ t ∈ Set.Ico (0 : ℝ) L, z = p + (t : UnitAddCircle)} := by rfl

/-- Membership characterization for `circleArc`. -/
@[simp, grind =]
theorem mem_circleArc_iff {p z : UnitAddCircle} {L : ℝ} :
    z ∈ circleArc p L ↔ ∃ t ∈ Set.Ico (0 : ℝ) L, z = p + (t : UnitAddCircle) := by rfl

/-- A forward arc of nonpositive length is empty. -/
theorem circleArc_of_nonpos (p : UnitAddCircle) {L : ℝ} (hL : L ≤ 0) : circleArc p L = ∅ := by
  ext z; simp [Set.Ico_eq_empty_of_le hL]

/-- A forward arc of length `0` is empty. -/
@[simp]
theorem circleArc_zero (p : UnitAddCircle) : circleArc p 0 = ∅ := circleArc_of_nonpos p le_rfl

/-- A forward arc of length at least `1` covers the entire circle. -/
theorem circleArc_of_one_le (p : UnitAddCircle) {L : ℝ} (hL : 1 ≤ L) :
    circleArc p L = Set.univ := by
  ext z
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨circleRep (z - p),
    ⟨circleRep_nonneg _, (circleRep_lt_one _).trans_le hL⟩, by rw [coe_circleRep, add_sub_cancel]⟩⟩

/-- A forward arc of length `1` is the entire circle. -/
@[simp]
theorem circleArc_one (p : UnitAddCircle) : circleArc p 1 = Set.univ := circleArc_of_one_le p le_rfl

/-- The starting point `p` belongs to `circleArc p L` whenever `0 < L`. -/
theorem left_mem_circleArc (p : UnitAddCircle) {L : ℝ} (hL : 0 < L) : p ∈ circleArc p L :=
  ⟨0, ⟨le_rfl, hL⟩, by simp⟩

/-- For `L ≤ 1`, membership in `circleArc p L` is equivalent to `circleRep (z - p) < L`. -/
theorem mem_circleArc_iff_circleRep_sub {p z : UnitAddCircle} {L : ℝ} (hL : L ≤ 1) :
    z ∈ circleArc p L ↔ circleRep (z - p) < L :=
  ⟨fun ⟨t, ⟨ht0, htL⟩, hz⟩ ↦ by
    rw [hz, add_sub_cancel_left, circleRep_coe_of_mem_Ico ⟨ht0, htL.trans_le hL⟩]; exact htL,
   fun hz ↦ ⟨circleRep (z - p), ⟨circleRep_nonneg _, hz⟩, by rw [coe_circleRep, add_sub_cancel]⟩⟩

/-- Every half-open circle arc `circleArc p L` is measurable. -/
theorem measurableSet_circleArc (p : UnitAddCircle) (L : ℝ) : MeasurableSet (circleArc p L) := by
  rcases le_or_gt L 1 with hL | hL
  · have h_eq : circleArc p L = (fun z : UnitAddCircle ↦ circleRep (z - p)) ⁻¹' Set.Iio L := by
      ext z; exact mem_circleArc_iff_circleRep_sub hL
    rw [h_eq]
    exact (measurable_circleRep.comp (measurable_id.sub measurable_const)) measurableSet_Iio
  · rw [circleArc_of_one_le p hL.le]; exact MeasurableSet.univ

/-- The Haar/Lebesgue volume of `circleArc p L` equals `ENNReal.ofReal L` for `0 ≤ L ≤ 1`. -/
theorem volume_circleArc (p : UnitAddCircle) {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1) :
    MeasureTheory.volume (circleArc p L) = ENNReal.ofReal L := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp
  have h_shift : circleArc p L = (fun z : UnitAddCircle ↦ -p + z) ⁻¹' circleArc 0 L := by
    ext z; simp only [Set.mem_preimage, mem_circleArc_iff, zero_add]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, by rw [hz, neg_add_cancel_left]⟩,
      fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, by rw [← hz, add_neg_cancel_left]⟩⟩
  rw [h_shift, MeasureTheory.measure_preimage_add,
    AddCircle.add_projection_respects_measure (1 : ℝ) 0 (measurableSet_circleArc 0 L)]
  have h_pre : (((↑) : ℝ → UnitAddCircle) ⁻¹' circleArc 0 L) ∩ Set.Ioc 0 (0 + 1) =
      {1} ∪ Set.Ioo (0 : ℝ) L := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_circleArc_iff_circleRep_sub h1, sub_zero,
      zero_add, Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxL, hx0, hx1⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · exact Or.inl rfl
      · rw [circleRep_coe_of_mem_Ico ⟨hx0.le, hx1'⟩] at hxL; exact Or.inr ⟨hx0, hxL⟩
    · rcases h with rfl | ⟨hx0, hxL⟩
      · rw [AddCircle.coe_period, circleRep_zero]; exact ⟨h0', zero_lt_one, le_rfl⟩
      · rw [circleRep_coe_of_mem_Ico ⟨hx0.le, hxL.trans h1'⟩]; exact ⟨hxL, hx0, (hxL.trans h1').le⟩
  have hdisj : Disjoint ({(1 : ℝ)} : Set ℝ) (Set.Ioo (0 : ℝ) L) :=
    Set.disjoint_singleton_left.mpr (fun hm ↦ absurd hm.2 (not_lt.mpr h1))
  rw [h_pre, MeasureTheory.measure_union hdisj measurableSet_Ioo, Real.volume_singleton,
    zero_add, Real.volume_Ioo, sub_zero]

/-- Splitting a circle arc `circleArc p L` at `p + t` yields the union of two sub-arcs. -/
theorem circleArc_eq_union (p : UnitAddCircle) {t L : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L)
    (hL1 : L ≤ 1) :
    circleArc p L = circleArc p t ∪ circleArc (p + (t : UnitAddCircle)) (L - t) := by
  ext z
  rw [Set.mem_union, mem_circleArc_iff_circleRep_sub hL1,
    mem_circleArc_iff_circleRep_sub (htL.trans hL1), mem_circleArc_iff_circleRep_sub (by linarith)]
  set u := circleRep (z - p)
  have hu0 : 0 ≤ u := circleRep_nonneg _
  have hu1 : u < 1 := circleRep_lt_one _
  have hsub : z - (p + (t : UnitAddCircle)) = ((u - t : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_circleRep]; abel
  rw [hsub]
  rcases eq_or_lt_of_le (htL.trans hL1) with rfl | ht1
  · obtain rfl : 1 = L := le_antisymm htL hL1; simp [hu1]
  · rcases lt_or_ge u t with hut | htu
    · rw [← AddCircle.coe_add_period (1 : ℝ) (u - t),
        circleRep_coe_of_mem_Ico ⟨by linarith, by linarith⟩]
      exact ⟨fun _ ↦ Or.inl hut, fun _ ↦ hut.trans_le htL⟩
    · rw [circleRep_coe_of_mem_Ico ⟨by linarith, by linarith⟩]
      exact ⟨fun h ↦ Or.inr (by linarith),
        fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith)⟩

/-- The two sub-arcs obtained by splitting `circleArc p L` at `p + t` are disjoint. -/
theorem disjoint_circleArc_sub (p : UnitAddCircle) {t L : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L)
    (hL1 : L ≤ 1) :
    Disjoint (circleArc p t) (circleArc (p + (t : UnitAddCircle)) (L - t)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [mem_circleArc_iff_circleRep_sub (htL.trans hL1)] at hz1
  rw [mem_circleArc_iff_circleRep_sub (by linarith)] at hz2
  rcases eq_or_lt_of_le (htL.trans hL1) with rfl | ht1
  · linarith [circleRep_nonneg (z - (p + ((1 : ℝ) : UnitAddCircle)))]
  · set u := circleRep (z - p)
    have hu0 : 0 ≤ u := circleRep_nonneg _
    have hsub : z - (p + (t : UnitAddCircle)) = ((u - t + 1 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add_period (1 : ℝ) (u - t), AddCircle.coe_sub, coe_circleRep]; abel
    rw [hsub, circleRep_coe_of_mem_Ico ⟨by linarith, by linarith⟩] at hz2
    linarith

/-- Translating a half-open circle arc by `c` shifts its left endpoint by `c`. -/
theorem image_add_const_circleArc (p c : UnitAddCircle) (L : ℝ) :
    (· + c) '' circleArc p L = circleArc (p + c) L := by
  ext z
  simp only [Set.mem_image, mem_circleArc_iff]
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by abel⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨p + (t : UnitAddCircle), ⟨t, ht, rfl⟩, by abel⟩

/-! ### Tuple stick partition and multiset of stick lengths -/

private def adjDiffs (prev : ℝ) : List ℝ → List ℝ
  | [] => []
  | y :: ys => (y - prev) :: adjDiffs y ys

private def listCyclicGaps : List ℝ → List ℝ
  | [] => []
  | x₀ :: xs => adjDiffs x₀ (xs ++ [x₀ + 1])

private def adjArcs (prev : ℝ) : List ℝ → List (Set UnitAddCircle)
  | [] => []
  | y :: ys => circleArc (prev : UnitAddCircle) (y - prev) :: adjArcs y ys

private def listCircleArcs : List ℝ → List (Set UnitAddCircle)
  | [] => []
  | x₀ :: xs => adjArcs x₀ (xs ++ [x₀ + 1])

private theorem length_adjDiffs (prev : ℝ) (xs : List ℝ) :
    (adjDiffs prev xs).length = xs.length := by
  induction xs generalizing prev <;> simp [adjDiffs, *]

private theorem sum_adjDiffs_snoc (prev last : ℝ) (xs : List ℝ) :
    (adjDiffs prev (xs ++ [last])).sum = last - prev := by
  induction xs generalizing prev with
  | nil => simp [adjDiffs]
  | cons y ys ih => simp only [List.cons_append, adjDiffs, List.sum_cons, ih]; ring

private theorem adjDiffs_append_cons (prev y : ℝ) (xs ys : List ℝ) :
    adjDiffs prev (xs ++ y :: ys) =
      adjDiffs prev xs ++
        (y - (prev :: xs).getLast (List.cons_ne_nil _ _)) :: adjDiffs y ys := by
  induction xs generalizing prev with
  | nil => simp [adjDiffs]
  | cons x xs' ih =>
    simp only [List.cons_append, adjDiffs, List.getLast_cons (List.cons_ne_nil _ _), ih]

private theorem adjDiffs_append_singleton (prev b : ℝ) (xs : List ℝ) :
    adjDiffs prev (xs ++ [b]) =
      adjDiffs prev xs ++ [b - (prev :: xs).getLast (List.cons_ne_nil _ _)] :=
  adjDiffs_append_cons prev b xs []

private theorem adjArcs_append_cons (prev y : ℝ) (xs ys : List ℝ) :
    adjArcs prev (xs ++ y :: ys) =
      adjArcs prev xs ++
        circleArc (((prev :: xs).getLast (List.cons_ne_nil _ _) : ℝ) : UnitAddCircle)
          (y - (prev :: xs).getLast (List.cons_ne_nil _ _)) :: adjArcs y ys := by
  induction xs generalizing prev with
  | nil => simp [adjArcs]
  | cons x xs' ih =>
    simp only [List.cons_append, adjArcs, List.getLast_cons (List.cons_ne_nil _ _), ih]

private theorem adjArcs_append_singleton (prev b : ℝ) (xs : List ℝ) :
    adjArcs prev (xs ++ [b]) =
      adjArcs prev xs ++
        [circleArc (((prev :: xs).getLast (List.cons_ne_nil _ _) : ℝ) : UnitAddCircle)
          (b - (prev :: xs).getLast (List.cons_ne_nil _ _))] :=
  adjArcs_append_cons prev b xs []

private theorem nonneg_of_mem_adjDiffs {prev : ℝ} {xs : List ℝ}
    (h : (prev :: xs).Pairwise (· ≤ ·)) : ∀ d ∈ adjDiffs prev xs, 0 ≤ d := by
  induction xs generalizing prev with
  | nil => simp [adjDiffs]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
    · linarith [h.1 y List.mem_cons_self]
    · exact ih h.2 d hd'

private theorem pos_of_mem_adjDiffs {prev : ℝ} {xs : List ℝ}
    (h : (prev :: xs).Pairwise (· < ·)) : ∀ d ∈ adjDiffs prev xs, 0 < d := by
  induction xs generalizing prev with
  | nil => simp [adjDiffs]
  | cons y ys ih =>
    rw [List.pairwise_cons] at h
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
    · linarith [h.1 y List.mem_cons_self]
    · exact ih h.2 d hd'

private theorem zero_mem_adjDiffs_of_not_nodup {prev : ℝ} {xs : List ℝ}
    (hle : (prev :: xs).Pairwise (· ≤ ·)) (hnd : ¬ (prev :: xs).Nodup) :
    (0 : ℝ) ∈ adjDiffs prev xs := by
  induction xs generalizing prev with
  | nil => exact absurd (List.nodup_singleton prev) hnd
  | cons y ys ih =>
    rw [List.pairwise_cons] at hle
    rw [List.nodup_cons, not_and_or, not_not] at hnd
    simp only [adjDiffs, List.mem_cons]
    rcases hnd with hmem | hnd_ys
    · left
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · ring
      · linarith [hle.1 y List.mem_cons_self, (List.pairwise_cons.mp hle.2).1 prev hmem']
    · exact Or.inr (ih hle.2 hnd_ys)

private theorem adjDiffs_map_add (prev c : ℝ) (xs : List ℝ) :
    adjDiffs (prev + c) (xs.map (· + c)) = adjDiffs prev xs := by
  induction xs generalizing prev <;> simp [adjDiffs, *]

private theorem adjArcs_map_add (prev k : ℝ) (xs : List ℝ) :
    adjArcs (prev + k) (xs.map (· + k)) =
      (adjArcs prev xs).map (fun S ↦ (· + (k : UnitAddCircle)) '' S) := by
  induction xs generalizing prev with
  | nil => simp [adjArcs]
  | cons x xs' ih =>
    simp only [List.map_cons, adjArcs, AddCircle.coe_add, image_add_const_circleArc,
      add_sub_add_right_eq_sub, ih]

private theorem circleArc_split_props {a b c : ℝ} (hab : a < b) (hbc : b < c) (hspan : c - a ≤ 1) :
    (b : UnitAddCircle) ∈ circleArc (a : UnitAddCircle) (c - a) ∧
      circleArc (a : UnitAddCircle) (b - a) ≠ circleArc (b : UnitAddCircle) (c - b) ∧
      Disjoint (circleArc (a : UnitAddCircle) (b - a)) (circleArc (b : UnitAddCircle) (c - b)) ∧
      circleArc (a : UnitAddCircle) (b - a) ∪ circleArc (b : UnitAddCircle) (c - b) =
        circleArc (a : UnitAddCircle) (c - a) ∧
      (MeasureTheory.volume (circleArc (a : UnitAddCircle) (b - a))).toReal = b - a ∧
      (MeasureTheory.volume (circleArc (b : UnitAddCircle) (c - b))).toReal = c - b ∧
      (MeasureTheory.volume (circleArc (a : UnitAddCircle) (c - a))).toReal = c - a := by
  have hq : (a : UnitAddCircle) + ((b - a : ℝ) : UnitAddCircle) = (b : UnitAddCircle) := by
    rw [← AddCircle.coe_add, add_sub_cancel]
  have hDisj :
      Disjoint (circleArc (a : UnitAddCircle) (b - a)) (circleArc (b : UnitAddCircle) (c - b)) := by
    have hd := disjoint_circleArc_sub (a : UnitAddCircle) (t := b - a) (L := c - a)
      (by linarith) (by linarith) hspan
    rwa [hq, show c - a - (b - a) = c - b by ring] at hd
  have hUnion : circleArc (a : UnitAddCircle) (b - a) ∪ circleArc (b : UnitAddCircle) (c - b) =
      circleArc (a : UnitAddCircle) (c - a) := by
    have hu := circleArc_eq_union (a : UnitAddCircle) (t := b - a) (L := c - a)
      (by linarith) (by linarith) hspan
    rw [hq, show c - a - (b - a) = c - b by ring] at hu
    exact hu.symm
  refine ⟨by rw [← hUnion]; exact Or.inr (left_mem_circleArc _ (by linarith)), fun hEq ↦ ?_,
    hDisj, hUnion, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mp hDisj (left_mem_circleArc _ (by linarith))
      (hEq ▸ left_mem_circleArc _ (by linarith))
  · rw [volume_circleArc _ (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
  · rw [volume_circleArc _ (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
  · rw [volume_circleArc _ (by linarith) hspan, ENNReal.toReal_ofReal (by linarith)]

private theorem adjArcs_union_and_disjoint {prev last : ℝ} {xs : List ℝ}
    (hinc : (prev :: (xs ++ [last])).Pairwise (· < ·)) (hspan : last - prev ≤ 1) :
    ⋃₀ {S | S ∈ adjArcs prev (xs ++ [last])} = circleArc (prev : UnitAddCircle) (last - prev) ∧
      (adjArcs prev (xs ++ [last])).Pairwise Disjoint ∧
      (∀ S ∈ adjArcs prev (xs ++ [last]), S.Nonempty) ∧
      (adjArcs prev (xs ++ [last])).map (fun S ↦ (MeasureTheory.volume S).toReal) =
        adjDiffs prev (xs ++ [last]) := by
  induction xs generalizing prev with
  | nil =>
    simp only [List.nil_append] at hinc ⊢
    have hlt : prev < last := (List.pairwise_cons.mp hinc).1 last List.mem_cons_self
    have hset :
        {S | S ∈ adjArcs prev [last]} = {circleArc (prev : UnitAddCircle) (last - prev)} := by
      ext S; simp [adjArcs]
    rw [hset, Set.sUnion_singleton]
    simp only [adjArcs, List.pairwise_singleton, List.map_cons, List.map_nil, adjDiffs,
      List.mem_singleton, forall_eq, true_and]
    exact ⟨⟨(prev : UnitAddCircle), left_mem_circleArc _ (by linarith)⟩,
      by rw [volume_circleArc _ (by linarith) hspan, ENNReal.toReal_ofReal (by linarith)]⟩
  | cons y ys ih =>
    simp only [List.cons_append] at hinc ⊢
    rw [List.pairwise_cons] at hinc
    have hpy : prev < y := hinc.1 y List.mem_cons_self
    have hylast : y < last := (List.pairwise_cons.mp hinc.2).1 last
      (List.mem_append_right _ (List.mem_singleton_self last))
    obtain ⟨hU, hD, hNE, hVol⟩ := ih hinc.2 (by linarith)
    obtain ⟨_, _, hDisj, hUnion, hv1, _, _⟩ := circleArc_split_props hpy hylast hspan
    have hset : {S | S ∈ adjArcs prev (y :: (ys ++ [last]))} =
        insert (circleArc (prev : UnitAddCircle) (y - prev))
          {S | S ∈ adjArcs y (ys ++ [last])} := by ext S; simp [adjArcs]
    refine ⟨by rw [hset, Set.sUnion_insert, hU, hUnion], ?_, ?_, ?_⟩
    · simp only [adjArcs, List.pairwise_cons]
      exact ⟨fun S hS ↦ hDisj.mono_right (hU ▸ Set.subset_sUnion_of_mem hS), hD⟩
    · simp only [adjArcs, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨(prev : UnitAddCircle), left_mem_circleArc _ (by linarith)⟩, hNE⟩
    · simp only [adjArcs, List.map_cons, adjDiffs, hVol, hv1]

/-- The canonical `[0, 1)` representatives of `pts`, sorted in nondecreasing order. -/
noncomputable def tupleSortedReps {n : ℕ} (pts : Fin n → UnitAddCircle) : List ℝ :=
  ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts i))).sort (· ≤ ·)

/-- Unfolding identity for `tupleSortedReps`. -/
theorem tupleSortedReps_def {n : ℕ} (pts : Fin n → UnitAddCircle) :
    tupleSortedReps pts =
      ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts i))).sort (· ≤ ·) := by rfl

/-- `tupleSortedReps pts` has length `n`. -/
@[simp]
theorem length_tupleSortedReps {n : ℕ} (pts : Fin n → UnitAddCircle) :
    (tupleSortedReps pts).length = n := by simp [tupleSortedReps]

/-- `tupleSortedReps pts` is sorted in nondecreasing order. -/
theorem pairwise_le_tupleSortedReps {n : ℕ} (pts : Fin n → UnitAddCircle) :
    (tupleSortedReps pts).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

/-- Every entry of `tupleSortedReps pts` lies in `[0, 1)`. -/
theorem mem_Ico_of_mem_tupleSortedReps {n : ℕ} {pts : Fin n → UnitAddCircle} {x : ℝ}
    (hx : x ∈ tupleSortedReps pts) : x ∈ Set.Ico (0 : ℝ) 1 := by
  rw [tupleSortedReps, Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact circleRep_mem_Ico (pts i)

/-- Membership characterization for `tupleSortedReps pts`. -/
theorem mem_tupleSortedReps_iff {n : ℕ} {pts : Fin n → UnitAddCircle} {x : ℝ} :
    x ∈ tupleSortedReps pts ↔ ∃ i : Fin n, circleRep (pts i) = x := by simp [tupleSortedReps]

/-- `tupleSortedReps pts` is strictly increasing if and only if `pts` is injective. -/
theorem pairwise_lt_tupleSortedReps_iff {n : ℕ} (pts : Fin n → UnitAddCircle) :
    (tupleSortedReps pts).Pairwise (· < ·) ↔ Function.Injective pts := by
  have hle := pairwise_le_tupleSortedReps pts
  have hlt_nodup : (tupleSortedReps pts).Pairwise (· < ·) ↔ (tupleSortedReps pts).Nodup :=
    ⟨fun h ↦ h.imp ne_of_lt, fun h ↦ hle.imp₂ (fun _ _ hab hne ↦ lt_of_le_of_ne hab hne) h⟩
  rw [hlt_nodup, tupleSortedReps, ← Multiset.coe_nodup, Multiset.sort_eq,
    Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin n)).nodup]
  simp [Function.Injective]

/-- Permuting the indices of `pts` leaves `tupleSortedReps` unchanged. -/
theorem tupleSortedReps_perm {n : ℕ} (pts : Fin n → UnitAddCircle) (σ : Equiv.Perm (Fin n)) :
    tupleSortedReps (pts ∘ σ) = tupleSortedReps pts := by
  simp only [tupleSortedReps]; congr 1
  conv_rhs => rw [← Finset.map_univ_equiv σ]
  rw [Finset.map_val, Multiset.map_map]; rfl

/-- Two injective tuples with the same range have identical sorted `[0, 1)` representatives. -/
theorem tupleSortedReps_eq_of_range_eq {n : ℕ} {pts₁ pts₂ : Fin n → UnitAddCircle}
    (h₁ : Function.Injective pts₁) (h₂ : Function.Injective pts₂)
    (hr : Set.range pts₁ = Set.range pts₂) :
    tupleSortedReps pts₁ = tupleSortedReps pts₂ := by
  simp only [tupleSortedReps]; congr 1
  have hnd₁ : ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts₁ i))).Nodup :=
    (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin n)).nodup).mpr
      (fun _ _ _ _ h ↦ h₁ (circleRep_injective h))
  have hnd₂ : ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts₂ i))).Nodup :=
    (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin n)).nodup).mpr
      (fun _ _ _ _ h ↦ h₂ (circleRep_injective h))
  refine (Multiset.Nodup.ext hnd₁ hnd₂).mpr (fun x ↦ ?_)
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ by obtain ⟨j, hj⟩ := hr ▸ Set.mem_range_self i; exact ⟨j, hj ▸ hi⟩,
    fun ⟨j, hj⟩ ↦ by obtain ⟨i, hi⟩ := hr.symm ▸ Set.mem_range_self j; exact ⟨i, hi ▸ hj⟩⟩

/-- The cyclic gap list of `pts` in ascending coordinate order on `[0, 1)`. -/
noncomputable def tupleStickList {n : ℕ} (pts : Fin n → UnitAddCircle) : List ℝ :=
  listCyclicGaps (tupleSortedReps pts)

/-- `tupleStickList pts` has length `n`. -/
theorem tupleStickList_length {n : ℕ} (pts : Fin n → UnitAddCircle) :
    (tupleStickList pts).length = n := by
  rw [tupleStickList]
  cases h : tupleSortedReps pts with
  | nil => simpa [listCyclicGaps, h] using length_tupleSortedReps pts
  | cons x₀ xs => simpa [listCyclicGaps, length_adjDiffs, h] using length_tupleSortedReps pts

/-- The multiset of stick lengths determined by `pts` on `UnitAddCircle`. -/
noncomputable def tupleStickLengths {n : ℕ} (pts : Fin n → UnitAddCircle) : Multiset ℝ :=
  ↑(tupleStickList pts)

/-- Unfolding identity for `tupleStickLengths`. -/
theorem tupleStickLengths_def {n : ℕ} (pts : Fin n → UnitAddCircle) :
    tupleStickLengths pts = ↑(tupleStickList pts) := by rfl

/-- The stick lengths of `pts` sorted in nondecreasing order. -/
noncomputable def tupleAscSticks {n : ℕ} (pts : Fin n → UnitAddCircle) : List ℝ :=
  (tupleStickLengths pts).sort (· ≤ ·)

/-- Unfolding identity for `tupleAscSticks`. -/
theorem tupleAscSticks_def {n : ℕ} (pts : Fin n → UnitAddCircle) :
    tupleAscSticks pts = (tupleStickLengths pts).sort (· ≤ ·) := by rfl

/-- The finite set of half-open circle arcs determined by `pts` on `UnitAddCircle`. -/
noncomputable def tupleCircleSticks {n : ℕ} (pts : Fin n → UnitAddCircle) :
    Finset (Set UnitAddCircle) :=
  (listCircleArcs (tupleSortedReps pts)).toFinset

/-- `tupleStickLengths pts` has cardinality `n`. -/
@[simp]
theorem card_tupleStickLengths {n : ℕ} (pts : Fin n → UnitAddCircle) :
    (tupleStickLengths pts).card = n := by simp [tupleStickLengths, tupleStickList_length]

/-- An empty tuple produces the empty multiset of stick lengths. -/
@[simp]
theorem tupleStickLengths_zero (pts : Fin 0 → UnitAddCircle) : tupleStickLengths pts = 0 := by
  rw [← Multiset.card_eq_zero, card_tupleStickLengths]

/-- A single point cuts the unit circle into one stick of length `1`. -/
@[simp]
theorem tupleStickLengths_one (pts : Fin 1 → UnitAddCircle) : tupleStickLengths pts = {1} := by
  obtain ⟨x₀, hx₀⟩ := List.length_eq_one_iff.mp (length_tupleSortedReps pts)
  simp [tupleStickLengths, tupleStickList, hx₀, listCyclicGaps, adjDiffs]

/-- For `1 ≤ n`, the stick lengths determined by `pts` sum to `1`. -/
@[simp]
theorem sum_tupleStickLengths {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → UnitAddCircle) :
    (tupleStickLengths pts).sum = 1 := by
  have hlen := length_tupleSortedReps pts
  cases h : tupleSortedReps pts with
  | nil => rw [h, List.length_nil] at hlen; omega
  | cons x₀ xs => simp [tupleStickLengths, tupleStickList, h, listCyclicGaps, sum_adjDiffs_snoc]

private theorem pairwise_le_snoc_add_one {x₀ : ℝ} {xs : List ℝ}
    (hle : (x₀ :: xs).Pairwise (· ≤ ·)) (hmem : ∀ x ∈ x₀ :: xs, x ∈ Set.Ico (0 : ℝ) 1) :
    (x₀ :: (xs ++ [x₀ + 1])).Pairwise (· ≤ ·) := by
  rw [← List.cons_append, List.pairwise_append]
  refine ⟨hle, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton.mp hb]
  linarith [(hmem a ha).2, (hmem x₀ List.mem_cons_self).1]

private theorem pairwise_lt_snoc_add_one {x₀ : ℝ} {xs : List ℝ}
    (hlt : (x₀ :: xs).Pairwise (· < ·)) (hmem : ∀ x ∈ x₀ :: xs, x ∈ Set.Ico (0 : ℝ) 1) :
    (x₀ :: (xs ++ [x₀ + 1])).Pairwise (· < ·) := by
  rw [← List.cons_append, List.pairwise_append]
  refine ⟨hlt, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton.mp hb]
  linarith [(hmem a ha).2, (hmem x₀ List.mem_cons_self).1]

/-- Every stick length in `tupleStickLengths pts` is nonnegative. -/
theorem nonneg_of_mem_tupleStickLengths {n : ℕ} {pts : Fin n → UnitAddCircle} {L : ℝ}
    (hL : L ∈ tupleStickLengths pts) : 0 ≤ L := by
  rw [tupleStickLengths, tupleStickList, Multiset.mem_coe] at hL
  have hle := pairwise_le_tupleSortedReps pts
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  cases h : tupleSortedReps pts with
  | nil => simp [h, listCyclicGaps] at hL
  | cons x₀ xs =>
    rw [h] at hle hmem hL
    exact nonneg_of_mem_adjDiffs (pairwise_le_snoc_add_one hle hmem) L hL

/-- Every stick length in `tupleStickLengths pts` is at most `1`. -/
theorem le_one_of_mem_tupleStickLengths {n : ℕ} {pts : Fin n → UnitAddCircle} {L : ℝ}
    (hL : L ∈ tupleStickLengths pts) : L ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hL
  · rw [← sum_tupleStickLengths hn pts]
    exact Multiset.single_le_sum (fun _ hx ↦ nonneg_of_mem_tupleStickLengths hx) _ hL

/-- If `pts` is injective, every stick length in `tupleStickLengths pts` is strictly positive. -/
theorem pos_of_mem_tupleStickLengths {n : ℕ} {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) {L : ℝ} (hL : L ∈ tupleStickLengths pts) : 0 < L := by
  rw [tupleStickLengths, tupleStickList, Multiset.mem_coe] at hL
  have hlt := (pairwise_lt_tupleSortedReps_iff pts).mpr h_inj
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  cases h : tupleSortedReps pts with
  | nil => simp [h, listCyclicGaps] at hL
  | cons x₀ xs =>
    rw [h] at hlt hmem hL
    exact pos_of_mem_adjDiffs (pairwise_lt_snoc_add_one hlt hmem) L hL

/-- All stick lengths in `tupleStickLengths pts` are strictly positive iff `pts` is injective. -/
theorem forall_pos_tupleStickLengths_iff_injective {n : ℕ} (pts : Fin n → UnitAddCircle) :
    (∀ L ∈ tupleStickLengths pts, 0 < L) ↔ Function.Injective pts := by
  refine ⟨fun hpos ↦ ?_, fun hinj _ hL ↦ pos_of_mem_tupleStickLengths hinj hL⟩
  by_contra hnot
  have hnd : ¬ (tupleSortedReps pts).Nodup := fun hnd ↦ hnot <|
    (pairwise_lt_tupleSortedReps_iff pts).mp <|
      (pairwise_le_tupleSortedReps pts).imp₂ (fun _ _ hab hne ↦ lt_of_le_of_ne hab hne) hnd
  cases h : tupleSortedReps pts with
  | nil => rw [h] at hnd; exact hnd List.nodup_nil
  | cons x₀ xs =>
    have hle := pairwise_le_tupleSortedReps pts
    rw [h] at hnd hle
    have h0 : (0 : ℝ) ∈ tupleStickLengths pts := by
      rw [tupleStickLengths, tupleStickList, h, listCyclicGaps, adjDiffs_append_singleton,
        Multiset.mem_coe, List.mem_append]
      exact Or.inl (zero_mem_adjDiffs_of_not_nodup hle hnd)
    exact (lt_irrefl (0 : ℝ)) (hpos 0 h0)

/-- Permuting the indices of `pts` leaves `tupleStickLengths` unchanged. -/
@[simp]
theorem tupleStickLengths_perm {n : ℕ} (pts : Fin n → UnitAddCircle) (σ : Equiv.Perm (Fin n)) :
    tupleStickLengths (pts ∘ σ) = tupleStickLengths pts := by
  simp [tupleStickLengths, tupleStickList, tupleSortedReps_perm]

/-- Permuting the indices of `pts` leaves `tupleCircleSticks` unchanged. -/
@[simp]
theorem tupleCircleSticks_perm {n : ℕ} (pts : Fin n → UnitAddCircle) (σ : Equiv.Perm (Fin n)) :
    tupleCircleSticks (pts ∘ σ) = tupleCircleSticks pts := by
  simp [tupleCircleSticks, tupleSortedReps_perm]

/-- Two injective tuples with the same range produce the same stick-length multiset. -/
theorem tupleStickLengths_eq_of_range_eq {n : ℕ} {pts₁ pts₂ : Fin n → UnitAddCircle}
    (h₁ : Function.Injective pts₁) (h₂ : Function.Injective pts₂)
    (hr : Set.range pts₁ = Set.range pts₂) :
    tupleStickLengths pts₁ = tupleStickLengths pts₂ := by
  simp [tupleStickLengths, tupleStickList, tupleSortedReps_eq_of_range_eq h₁ h₂ hr]

/-- Two injective tuples with the same range produce the same set of circle sticks. -/
theorem tupleCircleSticks_eq_of_range_eq {n : ℕ} {pts₁ pts₂ : Fin n → UnitAddCircle}
    (h₁ : Function.Injective pts₁) (h₂ : Function.Injective pts₂)
    (hr : Set.range pts₁ = Set.range pts₂) :
    tupleCircleSticks pts₁ = tupleCircleSticks pts₂ := by
  simp [tupleCircleSticks, tupleSortedReps_eq_of_range_eq h₁ h₂ hr]

private theorem tupleSortedReps_add_const_split {n : ℕ} (pts : Fin n → UnitAddCircle)
    {c : UnitAddCircle} (hδpos : 0 < circleRep c) :
    let δ := circleRep c
    let l := tupleSortedReps pts
    let l₁ := l.filter (fun x ↦ decide (x < 1 - δ))
    let l₂ := l.filter (fun x ↦ !decide (x < 1 - δ))
    l = l₁ ++ l₂ ∧
      tupleSortedReps (fun i ↦ pts i + c) = l₂.map (· + (δ - 1)) ++ l₁.map (· + δ) := by
  set δ := circleRep c
  have hδ1 : δ < 1 := circleRep_lt_one c
  set l := tupleSortedReps pts
  have hl_le : l.Pairwise (· ≤ ·) := pairwise_le_tupleSortedReps pts
  have hl_mem : ∀ x ∈ l, x ∈ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  let f : ℝ → ℝ := fun x ↦ if x < 1 - δ then x + δ else x + (δ - 1)
  have hshift : ∀ p : UnitAddCircle, circleRep (p + c) = f (circleRep p) := fun p ↦ by
    have hp0 := circleRep_nonneg p; have hp1 := circleRep_lt_one p
    have hpc : p + c = ((circleRep p + δ : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← coe_circleRep p, ← coe_circleRep c, ← AddCircle.coe_add]
    rw [hpc]; dsimp [f]; split_ifs with hlt
    · exact circleRep_coe_of_mem_Ico ⟨by linarith, by linarith⟩
    · have hper : ((circleRep p + δ : ℝ) : UnitAddCircle) =
          ((circleRep p + (δ - 1) : ℝ) : UnitAddCircle) := by
        rw [show circleRep p + δ = circleRep p + (δ - 1) + 1 by ring, AddCircle.coe_add_period]
      rw [← AddCircle.coe_add, hper]; exact circleRep_coe_of_mem_Ico ⟨by linarith, by linarith⟩
  set l₁ := l.filter (fun x ↦ decide (x < 1 - δ))
  set l₂ := l.filter (fun x ↦ !decide (x < 1 - δ))
  have hl_eq : l = l₁ ++ l₂ := by
    refine ((List.filter_append_perm _ l).symm).eq_of_pairwise' hl_le ?_
    rw [List.pairwise_append]
    refine ⟨hl_le.filter _, hl_le.filter _, fun x hx y hy ↦ ?_⟩
    simp only [l₁, l₂, List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hx hy
    linarith
  set l₁' := l₁.map (· + δ)
  set l₂' := l₂.map (· + (δ - 1))
  have hsorted : (l₂' ++ l₁').Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨(hl_le.filter _).map _ (fun _ _ h ↦ by linarith),
      (hl_le.filter _).map _ (fun _ _ h ↦ by linarith), fun x hx y hy ↦ ?_⟩
    simp only [l₂', l₁', l₂, l₁, List.mem_map, List.mem_filter] at hx hy
    obtain ⟨a, ⟨haL, _⟩, rfl⟩ := hx; obtain ⟨b, ⟨hbL, _⟩, rfl⟩ := hy
    linarith [(hl_mem a haL).2, (hl_mem b hbL).1]
  have hmset : ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts i + c))) =
      ↑(l₂' ++ l₁') := by
    have horig : ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts i))) = ↑l :=
      (Multiset.sort_eq _ (· ≤ ·)).symm
    have hmap : ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ circleRep (pts i + c))) =
        (↑l : Multiset ℝ).map f := by
      rw [← horig, Multiset.map_map]; congr 1; ext i; exact hshift (pts i)
    rw [hmap, hl_eq, ← Multiset.coe_add, Multiset.map_add, add_comm, ← Multiset.coe_add,
      Multiset.map_coe, Multiset.map_coe]
    congr 2
    · apply List.map_congr_left; intro x hx
      simp only [l₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
      simp [f, hx.2]
    · apply List.map_congr_left; intro x hx
      simp only [l₁, List.mem_filter, decide_eq_true_eq] at hx; simp [f, hx.2]
  have hrep : tupleSortedReps (fun i ↦ pts i + c) = l₂' ++ l₁' := by
    rw [tupleSortedReps, hmset]
    let m : Multiset ℝ := ↑(l₂' ++ l₁')
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq m (· ≤ ·))).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) hsorted
  exact ⟨hl_eq, hrep⟩

/-- Rotating all points by a constant `c` on `UnitAddCircle` preserves `tupleStickLengths`. -/
@[simp]
theorem tupleStickLengths_add_const {n : ℕ} (pts : Fin n → UnitAddCircle) (c : UnitAddCircle) :
    tupleStickLengths (fun i ↦ pts i + c) = tupleStickLengths pts := by
  set δ := circleRep c
  rcases eq_or_lt_of_le (circleRep_nonneg c) with hδz | hδpos
  · have hc0 : c = 0 := circleRep_injective (by simp [← hδz])
    simp [hc0]
  obtain ⟨hl_eq, hrep⟩ := tupleSortedReps_add_const_split pts hδpos
  set l := tupleSortedReps pts
  set l₁ := l.filter (fun x ↦ decide (x < 1 - δ))
  set l₂ := l.filter (fun x ↦ !decide (x < 1 - δ))
  set l₁' := l₁.map (· + δ)
  set l₂' := l₂.map (· + (δ - 1))
  rw [tupleStickLengths, tupleStickLengths, tupleStickList, tupleStickList, hrep]
  change (↑(listCyclicGaps (l₂' ++ l₁')) : Multiset ℝ) = ↑(listCyclicGaps l)
  rw [hl_eq]
  have hget_map : ∀ (u : ℝ) (us : List ℝ) (k : ℝ),
      ((u + k) :: us.map (· + k)).getLast (List.cons_ne_nil _ _) =
        (u :: us).getLast (List.cons_ne_nil _ _) + k := by
    intro u us k; induction us generalizing u <;> simp [List.getLast_cons, *]
  cases hl₁ : l₁ with
  | nil =>
    cases hl₂ : l₂ with
    | nil => simp [l₁', l₂', hl₁, hl₂, listCyclicGaps]
    | cons b bs =>
      have hlast : bs.map (· + (δ - 1)) ++ [b + (δ - 1) + 1] =
          (bs ++ [b + 1]).map (· + (δ - 1)) := by
        rw [List.map_append, List.map_singleton]; congr 2; ring
      simp only [l₁', l₂', hl₁, hl₂, List.map_nil, List.append_nil, List.nil_append,
        List.map_cons, listCyclicGaps]
      rw [hlast, adjDiffs_map_add]
  | cons a as =>
    cases hl₂ : l₂ with
    | nil =>
      have hlast : as.map (· + δ) ++ [a + δ + 1] = (as ++ [a + 1]).map (· + δ) := by
        rw [List.map_append, List.map_singleton]; congr 2; ring
      simp only [l₁', l₂', hl₁, hl₂, List.map_nil, List.append_nil, List.nil_append,
        List.map_cons, listCyclicGaps]
      rw [hlast, adjDiffs_map_add]
    | cons b bs =>
      have h_rhs : listCyclicGaps ((a :: as) ++ (b :: bs)) =
          (adjDiffs a as ++ [b - (a :: as).getLast (List.cons_ne_nil _ _)]) ++
            (adjDiffs b bs ++ [a + 1 - (b :: bs).getLast (List.cons_ne_nil _ _)]) := by
        simp [listCyclicGaps, List.append_assoc, adjDiffs_append_cons, adjDiffs]
      have h_lhs : listCyclicGaps (l₂' ++ l₁') =
          (adjDiffs b bs ++ [a + 1 - (b :: bs).getLast (List.cons_ne_nil _ _)]) ++
            (adjDiffs a as ++ [b - (a :: as).getLast (List.cons_ne_nil _ _)]) := by
        simp only [l₂', l₁', hl₂, hl₁, List.map_cons, List.cons_append, listCyclicGaps,
          List.append_assoc, adjDiffs_append_cons, adjDiffs, hget_map, adjDiffs_map_add,
          List.nil_append]
        congr 2; · ring
        congr 2; ring
      rw [h_lhs, h_rhs, Multiset.coe_eq_coe]
      exact List.perm_append_comm

private theorem tupleSortedReps_of_monotone_Ico {n : ℕ} (x : Fin n → ℝ) (hx_mono : Monotone x)
    (hx_Ico : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) :
    tupleSortedReps (fun i : Fin n ↦ (x i : UnitAddCircle)) = (List.finRange n).map x := by
  have huniv : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := by
    refine (Multiset.Nodup.ext (Finset.univ : Finset (Fin n)).nodup ?_).mpr (fun i ↦ by simp)
    exact Multiset.coe_nodup.mpr (List.nodup_finRange n)
  have hmset : ((Finset.univ : Finset (Fin n)).val.map
        (fun i ↦ circleRep (x i : UnitAddCircle))) = ↑((List.finRange n).map x) := by
    rw [huniv, Multiset.map_coe, Multiset.coe_eq_coe]
    exact List.Perm.of_eq (List.map_congr_left (fun i _ ↦ circleRep_coe_of_mem_Ico (hx_Ico i)))
  have hpair : ((List.finRange n).map x).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_finRange] at hi hj
    simp only [List.getElem_map, List.getElem_finRange]
    exact hx_mono (Fin.mk_le_mk.mpr hij.le)
  rw [tupleSortedReps, hmset]
  let m : Multiset ℝ := ↑((List.finRange n).map x)
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq m (· ≤ ·))).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hpair

private theorem adjDiffs_finRange_succ : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (last : ℝ),
    adjDiffs (f 0) ((List.finRange m).map (f ∘ Fin.succ) ++ [last]) =
      (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦
        if hi : i.1 + 1 < m + 1 then f ⟨i.1 + 1, hi⟩ - f i
        else last - f ⟨m, Nat.lt_succ_self m⟩)
  | 0, f, last => by simp [adjDiffs]
  | m + 1, f, last => by
    rw [List.finRange_succ, List.map_cons, List.cons_append, adjDiffs, List.map_map]
    have hsucc := adjDiffs_finRange_succ (f ∘ Fin.succ) last
    dsimp only [Function.comp_apply] at hsucc ⊢
    rw [show Fin.succ (0 : Fin (m + 1)) = 1 from rfl] at hsucc ⊢
    rw [hsucc]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    congr 1; refine List.map_congr_left (fun j _ ↦ ?_)
    simp only [Function.comp_apply, Fin.val_succ, Nat.add_lt_add_iff_right]; split_ifs <;> rfl

private theorem adjArcs_finRange_succ : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (last : ℝ),
    adjArcs (f 0) ((List.finRange m).map (f ∘ Fin.succ) ++ [last]) =
      (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦
        if hi : i.1 + 1 < m + 1 then
          circleArc (f i : UnitAddCircle) (f ⟨i.1 + 1, hi⟩ - f i)
        else
          circleArc (f ⟨m, Nat.lt_succ_self m⟩ : UnitAddCircle)
            (last - f ⟨m, Nat.lt_succ_self m⟩))
  | 0, f, last => by simp [adjArcs]
  | m + 1, f, last => by
    rw [List.finRange_succ, List.map_cons, List.cons_append, adjArcs, List.map_map]
    have hsucc := adjArcs_finRange_succ (f ∘ Fin.succ) last
    dsimp only [Function.comp_apply] at hsucc ⊢
    rw [show Fin.succ (0 : Fin (m + 1)) = 1 from rfl] at hsucc ⊢
    rw [hsucc]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    congr 1; refine List.map_congr_left (fun j _ ↦ ?_)
    simp only [Function.comp_apply, Fin.val_succ, Nat.add_lt_add_iff_right]; split_ifs <;> rfl

/-- Explicit stick-length formula for monotone coordinates `x : Fin n → ℝ` in `[0, 1)`. -/
theorem tupleStickLengths_of_monotone_Ico {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx_mono : Monotone x) (hx_Ico : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) :
    tupleStickLengths (fun i : Fin n ↦ (x i : UnitAddCircle)) =
      (Finset.range n).val.map (fun k ↦
        if hk : k + 1 < n then x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩
        else x ⟨0, hn⟩ + 1 - x ⟨n - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [tupleStickLengths, tupleStickList, tupleSortedReps_of_monotone_Ico x hx_mono hx_Ico,
    List.finRange_succ, List.map_cons, listCyclicGaps, List.map_map, adjDiffs_finRange_succ]
  have hrange : (Finset.range (m + 1)).val = ↑((List.finRange (m + 1)).map Fin.val) := by
    refine (Multiset.Nodup.ext (Finset.range (m + 1)).nodup ?_).mpr (fun k ↦ ?_)
    · exact Multiset.coe_nodup.mpr ((List.nodup_finRange (m + 1)).map Fin.val_injective)
    · simp only [Finset.range_val, Multiset.mem_range, Multiset.mem_coe, List.mem_map,
        List.mem_finRange, true_and]
      exact ⟨fun hk ↦ ⟨⟨k, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [hrange, Multiset.map_coe, List.map_map, Multiset.coe_eq_coe]
  exact List.Perm.of_eq (List.map_congr_left (fun i _ ↦ by dsimp))

/-- Explicit circle-stick partition for strictly increasing coordinates `x : Fin n → ℝ` in
`[0, 1)`. -/
theorem tupleCircleSticks_of_strictMono_Ico {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    (hx_mono : StrictMono x) (hx_Ico : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) :
    tupleCircleSticks (fun i : Fin n ↦ (x i : UnitAddCircle)) =
      (Finset.range n).image (fun k ↦
        if hk : k + 1 < n then
          circleArc (x ⟨k, by omega⟩ : UnitAddCircle) (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩)
        else
          circleArc (x ⟨n - 1, by omega⟩ : UnitAddCircle)
            (x ⟨0, hn⟩ + 1 - x ⟨n - 1, by omega⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [tupleCircleSticks, tupleSortedReps_of_monotone_Ico x hx_mono.monotone hx_Ico,
    List.finRange_succ, List.map_cons, listCircleArcs, List.map_map, adjArcs_finRange_succ]
  have hlist :
      (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦
        if hi : i.1 + 1 < m + 1 then circleArc (x i : UnitAddCircle) (x ⟨i.1 + 1, hi⟩ - x i)
        else circleArc (x ⟨m, Nat.lt_succ_self m⟩ : UnitAddCircle)
          (x 0 + 1 - x ⟨m, Nat.lt_succ_self m⟩)) =
      (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦
        if hk : i.1 + 1 < m + 1 then
          circleArc (x ⟨i.1, by omega⟩ : UnitAddCircle) (x ⟨i.1 + 1, hk⟩ - x ⟨i.1, by omega⟩)
        else
          circleArc (x ⟨m + 1 - 1, by omega⟩ : UnitAddCircle)
            (x ⟨0, hn⟩ + 1 - x ⟨m + 1 - 1, by omega⟩)) :=
    List.map_congr_left (fun i _ ↦ by split_ifs <;> rfl)
  rw [hlist]
  ext S; simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, Finset.mem_image,
    Finset.mem_range, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨k, hk, hS⟩ ↦ ⟨⟨k, hk⟩, hS⟩⟩

/-! ### Circle stick partition properties and step-splitting realization -/

private theorem pairwise_disjoint_of_mem {α : Type*} {l : List (Set α)}
    (h : l.Pairwise Disjoint) {S T : Set α} (hS : S ∈ l) (hT : T ∈ l) (hne : S ≠ T) :
    Disjoint S T := by
  induction l with
  | nil => simp at hS
  | cons A ls ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hS with rfl | hS' <;> rcases List.mem_cons.mp hT with rfl | hT'
    · exact absurd rfl hne
    · exact h.1 T hT'
    · exact (h.1 S hS').symm
    · exact ih h.2 hS' hT'

private theorem nodup_listCircleArcs_of_injective {n : ℕ} {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) : (listCircleArcs (tupleSortedReps pts)).Nodup := by
  have hlt := (pairwise_lt_tupleSortedReps_iff pts).mpr h_inj
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  cases h : tupleSortedReps pts with
  | nil => simp [listCircleArcs]
  | cons x₀ xs =>
    rw [h] at hlt hmem
    obtain ⟨_, hD, hNE, _⟩ :=
      adjArcs_union_and_disjoint (pairwise_lt_snoc_add_one hlt hmem) (by linarith)
    exact hD.imp_of_mem (fun {S T} hS _ hDisj hEq ↦ by
      subst hEq; obtain ⟨z, hz⟩ := hNE S hS; exact Set.disjoint_left.mp hDisj hz hz)

/-- Every stick in `tupleCircleSticks pts` is measurable. -/
theorem measurableSet_of_mem_tupleCircleSticks {n : ℕ} {pts : Fin n → UnitAddCircle}
    {S : Set UnitAddCircle} (hS : S ∈ tupleCircleSticks pts) : MeasurableSet S := by
  simp only [tupleCircleSticks, List.mem_toFinset] at hS
  cases h : tupleSortedReps pts with
  | nil => simp [h, listCircleArcs] at hS
  | cons x₀ xs =>
    rw [h, listCircleArcs] at hS
    have hm : ∀ (p : ℝ) (zs : List ℝ), ∀ A ∈ adjArcs p zs, MeasurableSet A := by
      intro p zs; induction zs generalizing p with
      | nil => simp [adjArcs]
      | cons z zs' ih =>
        simp only [adjArcs, List.mem_cons, forall_eq_or_imp]
        exact ⟨measurableSet_circleArc _ _, ih z⟩
    exact hm x₀ (xs ++ [x₀ + 1]) S hS

/-- For an injective tuple of `n ≥ 1` points, `tupleCircleSticks pts` has cardinality `n`,
is pairwise disjoint, covers `Set.univ`, consists of measurable sets, and its volumes recover
`tupleStickLengths pts`. -/
theorem tupleCircleSticks_properties {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) :
    (tupleCircleSticks pts).card = n ∧
      (tupleCircleSticks pts : Set (Set UnitAddCircle)).PairwiseDisjoint id ∧
      ⋃₀ (tupleCircleSticks pts : Set (Set UnitAddCircle)) = Set.univ ∧
      (∀ S ∈ tupleCircleSticks pts, MeasurableSet S) ∧
      (tupleCircleSticks pts).val.map (fun S ↦ (MeasureTheory.volume S).toReal) =
        tupleStickLengths pts := by
  have hlt := (pairwise_lt_tupleSortedReps_iff pts).mpr h_inj
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  have hlen := length_tupleSortedReps pts
  have hnd := nodup_listCircleArcs_of_injective h_inj
  cases h : tupleSortedReps pts with
  | nil => rw [h, List.length_nil] at hlen; omega
  | cons x₀ xs =>
    rw [h] at hlt hmem hlen hnd
    obtain ⟨hU, hD, _, hVol⟩ :=
      adjArcs_union_and_disjoint (pairwise_lt_snoc_add_one hlt hmem) (by linarith)
    have hlen_arcs : (listCircleArcs (x₀ :: xs)).length = n := by
      have hm := congrArg List.length hVol
      rw [List.length_map, length_adjDiffs, List.length_append, List.length_singleton] at hm
      simpa [listCircleArcs, List.length_cons] using hm.trans hlen
    refine ⟨by rw [tupleCircleSticks, h, List.toFinset_card_of_nodup hnd, hlen_arcs], ?_, ?_,
      fun _ hS ↦ measurableSet_of_mem_tupleCircleSticks hS, ?_⟩
    · intro S hS T hT hST
      simp only [Finset.mem_coe, tupleCircleSticks, h, List.mem_toFinset, listCircleArcs] at hS hT
      exact pairwise_disjoint_of_mem hD hS hT hST
    · have hset : (tupleCircleSticks pts : Set (Set UnitAddCircle)) =
          {S | S ∈ adjArcs x₀ (xs ++ [x₀ + 1])} := by
        ext S; simp [tupleCircleSticks, h, listCircleArcs]
      rw [hset, hU, add_sub_cancel_left, circleArc_one]
    · rw [tupleCircleSticks, h, List.toFinset_val, List.dedup_eq_self.mpr hnd,
        Multiset.map_coe, listCircleArcs, hVol, tupleStickLengths, tupleStickList, h,
        listCyclicGaps]

/-- Card of `tupleCircleSticks pts` for injective `pts` with `1 ≤ n`. -/
theorem card_tupleCircleSticks {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) : (tupleCircleSticks pts).card = n :=
  (tupleCircleSticks_properties hn h_inj).1

/-- Pairwise disjointness of `tupleCircleSticks pts` for injective `pts` with `1 ≤ n`. -/
theorem pairwiseDisjoint_tupleCircleSticks {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) :
    (tupleCircleSticks pts : Set (Set UnitAddCircle)).PairwiseDisjoint id :=
  (tupleCircleSticks_properties hn h_inj).2.1

/-- `tupleCircleSticks pts` covers `UnitAddCircle` for injective `pts` with `1 ≤ n`. -/
theorem sUnion_tupleCircleSticks {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) :
    ⋃₀ (tupleCircleSticks pts : Set (Set UnitAddCircle)) = Set.univ :=
  (tupleCircleSticks_properties hn h_inj).2.2.1

/-- Mapping Lebesgue/Haar volume across `tupleCircleSticks pts` yields `tupleStickLengths pts`. -/
theorem map_volume_tupleCircleSticks {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) :
    (tupleCircleSticks pts).val.map (fun S ↦ (MeasureTheory.volume S).toReal) =
      tupleStickLengths pts :=
  (tupleCircleSticks_properties hn h_inj).2.2.2.2

/-- Rotating all points by a constant `c` on `UnitAddCircle` translates every stick in
`tupleCircleSticks` by `+ c`. -/
theorem tupleCircleSticks_add_const {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) (c : UnitAddCircle) :
    tupleCircleSticks (fun i ↦ pts i + c) =
      (tupleCircleSticks pts).image (fun S ↦ (· + c) '' S) := by
  set δ := circleRep c
  rcases eq_or_lt_of_le (circleRep_nonneg c) with hδz | hδpos
  · have hc0 : c = 0 := circleRep_injective (by simp [← hδz])
    subst hc0; simp
  obtain ⟨hl_eq, hrep⟩ := tupleSortedReps_add_const_split pts hδpos
  set l := tupleSortedReps pts
  set l₁ := l.filter (fun x ↦ decide (x < 1 - δ)); set l₂ := l.filter (fun x ↦ !decide (x < 1 - δ))
  set l₁' := l₁.map (· + δ); set l₂' := l₂.map (· + (δ - 1))
  have hcoe_δ : (δ : UnitAddCircle) = c := coe_circleRep c
  have hcoe_δm1 : ((δ - 1 : ℝ) : UnitAddCircle) = c := by
    rw [← AddCircle.coe_add_period (1 : ℝ) (δ - 1), sub_add_cancel, hcoe_δ]
  have hget_map : ∀ (u : ℝ) (us : List ℝ) (k : ℝ),
      ((u + k) :: us.map (· + k)).getLast (List.cons_ne_nil _ _) =
        (u :: us).getLast (List.cons_ne_nil _ _) + k := by
    intro u us k; induction us generalizing u <;> simp [List.getLast_cons, *]
  have hperm : (listCircleArcs (l₂' ++ l₁')).Perm
      ((listCircleArcs l).map (fun S ↦ (· + c) '' S)) := by
    rw [hl_eq]
    cases hl₁ : l₁ with
    | nil =>
      cases hl₂ : l₂ with
      | nil => simp [l₁', l₂', hl₁, hl₂, listCircleArcs]
      | cons b bs =>
        simp only [l₁', l₂', hl₁, hl₂, List.map_nil, List.append_nil, List.nil_append,
          List.map_cons, listCircleArcs]
        rw [show bs.map (· + (δ - 1)) ++ [b + (δ - 1) + 1] = (bs ++ [b + 1]).map (· + (δ - 1)) by
          rw [List.map_append, List.map_singleton]; congr 2; ring, adjArcs_map_add, hcoe_δm1]
    | cons a as =>
      cases hl₂ : l₂ with
      | nil =>
        simp only [l₁', l₂', hl₁, hl₂, List.map_nil, List.append_nil, List.nil_append,
          List.map_cons, listCircleArcs]
        rw [show as.map (· + δ) ++ [a + δ + 1] = (as ++ [a + 1]).map (· + δ) by
          rw [List.map_append, List.map_singleton]; congr 2; ring, adjArcs_map_add, hcoe_δ]
      | cons b bs =>
        set la := (a :: as).getLast (List.cons_ne_nil _ _)
        set lb := (b :: bs).getLast (List.cons_ne_nil _ _)
        have h_rhs : listCircleArcs ((a :: as) ++ (b :: bs)) =
            (adjArcs a as ++ [circleArc (la : UnitAddCircle) (b - la)]) ++
              (adjArcs b bs ++ [circleArc (lb : UnitAddCircle) (a + 1 - lb)]) := by
          simp [listCircleArcs, List.append_assoc, adjArcs_append_cons, adjArcs, la, lb]
        have h_lhs : listCircleArcs (l₂' ++ l₁') =
            (adjArcs b bs ++ [circleArc (lb : UnitAddCircle) (a + 1 - lb)]).map
                (fun S ↦ (· + c) '' S) ++
              (adjArcs a as ++ [circleArc (la : UnitAddCircle) (b - la)]).map
                (fun S ↦ (· + c) '' S) := by
          conv_lhs =>
            simp only [l₂', l₁', hl₂, hl₁, List.map_cons, List.cons_append, listCircleArcs,
              List.append_assoc, adjArcs_append_cons, adjArcs, hget_map, adjArcs_map_add, hcoe_δ,
              hcoe_δm1, AddCircle.coe_add]
            rw [show a + δ - (lb + (δ - 1)) = a + 1 - lb by ring,
              show b + (δ - 1) + 1 - (la + δ) = b - la by ring]
          rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
            image_add_const_circleArc, image_add_const_circleArc]
          simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
        rw [h_lhs, h_rhs]; conv_rhs => rw [List.map_append]
        exact List.perm_append_comm
  have hsub : (tupleCircleSticks pts).image (fun S ↦ (· + c) '' S) ⊆
      tupleCircleSticks (fun i ↦ pts i + c) := fun S hS ↦ by
    simp only [Finset.mem_image, tupleCircleSticks, List.mem_toFinset, hrep] at hS ⊢
    rw [hperm.mem_iff, List.mem_map]; exact hS
  have h_inj' : Function.Injective (fun i ↦ pts i + c) := fun _ _ h ↦ h_inj (add_right_cancel h)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_tupleCircleSticks hn h_inj',
    Finset.card_image_of_injective _ (Set.image_injective.mpr (add_left_injective c)),
    card_tupleCircleSticks hn h_inj]

private theorem tupleSortedReps_snoc {n : ℕ} (pts : Fin n → UnitAddCircle) (q : UnitAddCircle) :
    tupleSortedReps (Fin.snoc pts q) =
      List.orderedInsert (· ≤ ·) (circleRep q) (tupleSortedReps pts) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
      Fin.last n ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.castSucc := by
    refine (Multiset.Nodup.ext (Finset.univ : Finset (Fin (n + 1))).nodup ?_).mpr (fun i ↦ ?_)
    · exact Multiset.nodup_cons.mpr ⟨by simp [Fin.castSucc_ne_last],
        (Finset.univ : Finset (Fin n)).nodup.map (Fin.castSucc_injective n)⟩
    · exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  let f : Fin (n + 1) → ℝ := fun i ↦ circleRep ((Fin.snoc pts q : Fin (n + 1) → UnitAddCircle) i)
  have hmset : (Finset.univ : Finset (Fin (n + 1))).val.map f =
      ↑(List.orderedInsert (· ≤ ·) (circleRep q) (tupleSortedReps pts)) := by
    rw [huniv, Multiset.map_cons, Multiset.map_map]
    have hlast : f (Fin.last n) = circleRep q := by
      simp [f, Fin.snoc_last (α := fun _ ↦ UnitAddCircle)]
    have hcast : (f ∘ Fin.castSucc) = fun x : Fin n ↦ circleRep (pts x) := by
      ext x; simp [f, Fin.snoc_castSucc (α := fun _ ↦ UnitAddCircle)]
    have hsort_pts : ((Finset.univ : Finset (Fin n)).val.map (fun x ↦ circleRep (pts x))) =
        ↑(tupleSortedReps pts) :=
      (Multiset.sort_eq _ (· ≤ ·)).symm
    rw [hlast, hcast, hsort_pts, Multiset.cons_coe, Multiset.coe_eq_coe]
    exact (List.perm_orderedInsert (· ≤ ·) (circleRep q) (tupleSortedReps pts)).symm
  rw [tupleSortedReps, hmset]
  let ins := List.orderedInsert (· ≤ ·) (circleRep q) (tupleSortedReps pts)
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑ins : Multiset ℝ) (· ≤ ·))).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) ((pairwise_le_tupleSortedReps pts).orderedInsert (circleRep q) _)

private theorem orderedInsert_append_singleton (y b : ℝ) (hyb : y ≤ b) (xs : List ℝ) :
    List.orderedInsert (· ≤ ·) y xs ++ [b] = List.orderedInsert (· ≤ ·) y (xs ++ [b]) := by
  induction xs with
  | nil => simp [hyb]
  | cons z zs ih => simp only [List.cons_append, List.orderedInsert_cons]; split_ifs <;> simp [ih]

private theorem multiset_cons_erase_eq {α : Type*} [DecidableEq α] (a L : α) (s t : Multiset α)
    (hL : L ∈ a ::ₘ s) (hLz : L = a → L ∈ s) :
    a ::ₘ (s.erase L + t) = (a ::ₘ s).erase L + t := by
  by_cases h : L = a
  · subst h; rw [Multiset.erase_cons_head, ← Multiset.cons_add, Multiset.cons_erase (hLz rfl)]
  · rw [Multiset.erase_cons_tail (s := s) (Ne.symm h), Multiset.cons_add]

private theorem multiset_add_singleton_erase {α : Type*} [DecidableEq α] (m : Multiset α)
    (a b c : α) :
    c ::ₘ (m + {b}) = (m + {a}).erase a + {b, c} := by
  rw [add_comm m {a}, Multiset.singleton_add, Multiset.erase_cons_head, add_comm m {b},
    Multiset.singleton_add, Multiset.cons_swap, add_comm m {b, c}, Multiset.insert_eq_cons,
    Multiset.cons_add, Multiset.singleton_add]

private theorem adjDiffs_orderedInsert_nonneg {prev y last : ℝ} {xs : List ℝ}
    (hle : (prev :: (xs ++ [last])).Pairwise (· ≤ ·)) (hpy : prev ≤ y) (hyl : y ≤ last) :
    ∃ L ∈ (↑(adjDiffs prev (xs ++ [last])) : Multiset ℝ),
      ∃ p₁ ≥ 0, ∃ p₂ ≥ 0, p₁ + p₂ = L ∧
        (↑(adjDiffs prev (List.orderedInsert (· ≤ ·) y (xs ++ [last]))) : Multiset ℝ) =
          (↑(adjDiffs prev (xs ++ [last])) : Multiset ℝ).erase L + {p₁, p₂} := by
  induction xs generalizing prev with
  | nil =>
    simp only [List.nil_append]
    rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) [] hyl]
    simp only [adjDiffs]
    refine ⟨last - prev, by simp, y - prev, by linarith, last - y, by linarith, by ring, ?_⟩
    change ({y - prev, last - y} : Multiset ℝ) =
      ({last - prev} : Multiset ℝ).erase (last - prev) + {y - prev, last - y}; simp
  | cons z zs ih =>
    simp only [List.cons_append] at hle ⊢; rw [List.pairwise_cons] at hle
    rcases le_or_gt y z with hyz | hzy
    · rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) _ hyz]; simp only [adjDiffs]
      refine ⟨z - prev, by simp, y - prev, by linarith, z - y, by linarith, by ring, ?_⟩
      change (y - prev) ::ₘ (z - y) ::ₘ ↑(adjDiffs z (zs ++ [last])) =
        ((z - prev) ::ₘ ↑(adjDiffs z (zs ++ [last]))).erase (z - prev) + ((y - prev) ::ₘ {z - y})
      rw [Multiset.erase_cons_head, add_comm]; simp [Multiset.cons_add]
    · rw [List.orderedInsert_of_not_le (r := (· ≤ ·)) _ (not_le.mpr hzy)]
      obtain ⟨L, hL, p₁, hp₁, p₂, hp₂, hsum, heq⟩ := ih hle.2 hzy.le
      refine ⟨L, Multiset.mem_cons_of_mem hL, p₁, hp₁, p₂, hp₂, hsum, ?_⟩
      simp only [adjDiffs, ← Multiset.cons_coe, heq]
      exact multiset_cons_erase_eq _ _ _ _ (Multiset.mem_cons_of_mem hL) (fun _ ↦ hL)

/-- Inserting one point on `UnitAddCircle` splits one stick length into two nonnegative parts
summing to it (even without injectivity). -/
theorem exists_split_tupleStickLengths_snoc_nonneg {n : ℕ} (hn : 1 ≤ n)
    (pts : Fin n → UnitAddCircle) (q : UnitAddCircle) :
    ∃ L ∈ tupleStickLengths pts, ∃ p₁ ≥ 0, ∃ p₂ ≥ 0, p₁ + p₂ = L ∧
      tupleStickLengths (Fin.snoc pts q) = (tupleStickLengths pts).erase L + {p₁, p₂} := by
  set y := circleRep q
  have hy0 := circleRep_nonneg q; have hy1 := circleRep_lt_one q
  have hlen := length_tupleSortedReps pts; have hle := pairwise_le_tupleSortedReps pts
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  rw [tupleStickLengths, tupleStickLengths, tupleStickList, tupleStickList, tupleSortedReps_snoc]
  cases h : tupleSortedReps pts with
  | nil => rw [h, List.length_nil] at hlen; omega
  | cons x₀ xs =>
    rw [h] at hle hmem
    rcases le_or_gt y x₀ with hyx | hxy
    · rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) _ hyx]
      set last := (x₀ :: xs).getLast (List.cons_ne_nil _ _)
      have hlast1 : last < 1 := (hmem last (List.getLast_mem _)).2
      refine ⟨x₀ + 1 - last, by simp [listCyclicGaps, adjDiffs_append_singleton, last],
        y + 1 - last, by linarith, x₀ - y, by linarith, by ring, ?_⟩
      simp only [listCyclicGaps, List.cons_append, adjDiffs, adjDiffs_append_singleton,
        ← Multiset.cons_coe, ← Multiset.coe_add]
      exact multiset_add_singleton_erase (↑(adjDiffs x₀ xs)) (x₀ + 1 - last) (y + 1 - last) (x₀ - y)
    · rw [List.orderedInsert_of_not_le (r := (· ≤ ·)) _ (not_le.mpr hxy)]
      have hy_last : y ≤ x₀ + 1 := by linarith [(hmem x₀ List.mem_cons_self).1]
      simp only [listCyclicGaps, orderedInsert_append_singleton y (x₀ + 1) hy_last xs]
      exact adjDiffs_orderedInsert_nonneg (pairwise_le_snoc_add_one hle hmem) hxy.le hy_last

private theorem adjArcs_orderedInsert_split {prev y last : ℝ} {xs : List ℝ}
    (hlt : (prev :: (xs ++ [last])).Pairwise (· < ·)) (hspan : last - prev ≤ 1)
    (hpy : prev < y) (hyl : y < last) (hnot : y ∉ xs) :
    ∃ S ∈ adjArcs prev (xs ++ [last]), ∃ C₁ C₂ : Set UnitAddCircle,
      (y : UnitAddCircle) ∈ S ∧ C₁ ≠ C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
      0 < (MeasureTheory.volume C₁).toReal ∧ 0 < (MeasureTheory.volume C₂).toReal ∧
      (MeasureTheory.volume C₁).toReal + (MeasureTheory.volume C₂).toReal =
        (MeasureTheory.volume S).toReal ∧
      (↑(adjArcs prev (List.orderedInsert (· ≤ ·) y (xs ++ [last]))) :
          Multiset (Set UnitAddCircle)) =
        (↑(adjArcs prev (xs ++ [last])) : Multiset (Set UnitAddCircle)).erase S + {C₁, C₂} := by
  induction xs generalizing prev with
  | nil =>
    simp only [List.nil_append]
    rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) [] hyl.le]
    obtain ⟨hyS, hne, hDisj, hUnion, hv1, hv2, hvS⟩ := circleArc_split_props hpy hyl hspan
    refine ⟨_, by simp [adjArcs], _, _, hyS, hne, hDisj, hUnion, by linarith, by linarith,
      by linarith, ?_⟩
    simp only [adjArcs]
    change ({circleArc (prev : UnitAddCircle) (y - prev),
        circleArc (y : UnitAddCircle) (last - y)} : Multiset _) =
      ({circleArc (prev : UnitAddCircle) (last - prev)} : Multiset _).erase _ + _; simp
  | cons z zs ih =>
    simp only [List.cons_append] at hlt ⊢; rw [List.pairwise_cons] at hlt
    have hpz : prev < z := hlt.1 z List.mem_cons_self
    have hzlast : z < last :=
      (List.pairwise_cons.mp hlt.2).1 last (List.mem_append_right _ (List.mem_singleton_self last))
    have hy_ne_z : y ≠ z := by rintro rfl; exact hnot List.mem_cons_self
    rcases lt_or_gt_of_ne hy_ne_z with hyz | hzy
    · rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) _ hyz.le]
      obtain ⟨hyS, hne, hDisj, hUnion, hv1, hv2, hvS⟩ := circleArc_split_props hpy hyz (by linarith)
      refine ⟨_, by simp [adjArcs], _, _, hyS, hne, hDisj, hUnion, by linarith, by linarith,
        by linarith, ?_⟩
      simp only [adjArcs, ← Multiset.cons_coe, Multiset.erase_cons_head]
      rw [add_comm]; simp [Multiset.cons_add]
    · rw [List.orderedInsert_of_not_le (r := (· ≤ ·)) _ (not_le.mpr hzy)]
      obtain ⟨S, hS, C₁, C₂, hyS, hne, hDisj, hUnion, hv1, hv2, hvS, heq⟩ :=
        ih hlt.2 (by linarith) hzy (fun h ↦ hnot (List.mem_cons_of_mem _ h))
      obtain ⟨_, _, hDisj_head, _, _, _, _⟩ := circleArc_split_props hpz hzlast hspan
      obtain ⟨hU_tail, _, _, _⟩ := adjArcs_union_and_disjoint hlt.2 (by linarith)
      have hS_ne : S ≠ circleArc (prev : UnitAddCircle) (z - prev) := fun hEq ↦
        Set.disjoint_left.mp (hDisj_head.mono_right (hU_tail ▸ Set.subset_sUnion_of_mem hS))
          (hEq ▸ hyS) hyS
      refine ⟨S, List.mem_cons_of_mem _ hS, C₁, C₂, hyS, hne, hDisj, hUnion, hv1, hv2, hvS, ?_⟩
      simp only [adjArcs, ← Multiset.cons_coe, heq]
      rw [Multiset.erase_cons_tail (s := ↑(adjArcs z (zs ++ [last]))) (Ne.symm hS_ne),
        Multiset.cons_add]

/-- Forward arc-level step splitting: inserting a fresh point `q` splits the unique circle stick
`S ∈ tupleCircleSticks pts` containing `q` into two disjoint positive-length child sticks `C₁, C₂`
with `C₁ ∪ C₂ = S`. -/
theorem exists_split_tupleCircleSticks_snoc {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    {q : UnitAddCircle} (h_inj : Function.Injective (Fin.snoc pts q)) :
    ∃ S ∈ tupleCircleSticks pts,
      q ∈ S ∧ (∀ T ∈ tupleCircleSticks pts, q ∈ T → T = S) ∧
      ∃ C₁ C₂ : Set UnitAddCircle,
        C₁ ∈ tupleCircleSticks (Fin.snoc pts q) ∧
        C₂ ∈ tupleCircleSticks (Fin.snoc pts q) ∧
        C₁ ≠ C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
        0 < (MeasureTheory.volume C₁).toReal ∧ 0 < (MeasureTheory.volume C₂).toReal ∧
        (MeasureTheory.volume C₁).toReal + (MeasureTheory.volume C₂).toReal =
          (MeasureTheory.volume S).toReal ∧
        tupleCircleSticks (Fin.snoc pts q) = (tupleCircleSticks pts).erase S ∪ {C₁, C₂} ∧
        (tupleCircleSticks (Fin.snoc pts q)).val =
          (tupleCircleSticks pts).val.erase S + {C₁, C₂} := by
  have h_inj_pts : Function.Injective pts := fun i j hij ↦
    Fin.castSucc_injective n (h_inj (by simpa [Fin.snoc_castSucc] using hij))
  have hq_not_mem : circleRep q ∉ tupleSortedReps pts := by
    rw [mem_tupleSortedReps_iff]; rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i
      (h_inj (by simp [Fin.snoc_castSucc, Fin.snoc_last, circleRep_injective hi]))
  have hlt := (pairwise_lt_tupleSortedReps_iff pts).mpr h_inj_pts
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  have hlen := length_tupleSortedReps pts
  have hval_old : (tupleCircleSticks pts).val = ↑(listCircleArcs (tupleSortedReps pts)) := by
    rw [tupleCircleSticks, List.toFinset_val,
      List.dedup_eq_self.mpr (nodup_listCircleArcs_of_injective h_inj_pts)]
  have hval_new : (tupleCircleSticks (Fin.snoc pts q)).val =
      ↑(listCircleArcs (tupleSortedReps (Fin.snoc pts q))) := by
    rw [tupleCircleSticks, List.toFinset_val,
      List.dedup_eq_self.mpr (nodup_listCircleArcs_of_injective h_inj)]
  set y := circleRep q
  have hy_coe : (y : UnitAddCircle) = q := coe_circleRep q
  have hy0 := circleRep_nonneg q; have hy1 := circleRep_lt_one q
  cases h : tupleSortedReps pts with
  | nil => rw [h, List.length_nil] at hlen; omega
  | cons x₀ xs =>
    rw [h] at hlt hmem hq_not_mem
    have hy_ne_x₀ : y ≠ x₀ := by rintro rfl; exact hq_not_mem List.mem_cons_self
    have hmset_split :
        ∃ S ∈ listCircleArcs (x₀ :: xs), ∃ C₁ C₂ : Set UnitAddCircle,
          q ∈ S ∧ C₁ ≠ C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
          0 < (MeasureTheory.volume C₁).toReal ∧ 0 < (MeasureTheory.volume C₂).toReal ∧
          (MeasureTheory.volume C₁).toReal + (MeasureTheory.volume C₂).toReal =
            (MeasureTheory.volume S).toReal ∧
          (↑(listCircleArcs (List.orderedInsert (· ≤ ·) y (x₀ :: xs))) :
              Multiset (Set UnitAddCircle)) =
            (↑(listCircleArcs (x₀ :: xs)) : Multiset _).erase S + {C₁, C₂} := by
      rcases lt_or_gt_of_ne hy_ne_x₀ with hyx | hxy
      · rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) _ hyx.le]
        let last := (x₀ :: xs).getLast (List.cons_ne_nil _ _)
        have hlast_mem : last ∈ x₀ :: xs := List.getLast_mem _
        have hlast1 : last < 1 := (hmem last hlast_mem).2
        have hx₀_le_last : x₀ ≤ last := by
          rcases List.mem_cons.mp hlast_mem with h_eq | hm
          · exact h_eq.ge
          · exact ((List.pairwise_cons.mp hlt).1 last hm).le
        obtain ⟨hy1S, hne, hDisj, hUnion, hv1, hv2, hvS⟩ :=
          circleArc_split_props (a := last) (b := y + 1) (c := x₀ + 1)
            (by linarith) (by linarith) (by linarith)
        have hy1_coe : ((y + 1 : ℝ) : UnitAddCircle) = (y : UnitAddCircle) :=
          AddCircle.coe_add_period (1 : ℝ) y
        rw [hy1_coe, hy_coe] at hy1S
        rw [hy1_coe, show x₀ + 1 - (y + 1) = x₀ - y by ring] at hne hDisj hUnion hv2
        refine ⟨_, by simp [listCircleArcs, adjArcs_append_singleton, last], _, _, hy1S, hne,
          hDisj, hUnion, by linarith, by linarith, by linarith, ?_⟩
        simp only [listCircleArcs, List.cons_append, adjArcs, adjArcs_append_singleton,
          ← Multiset.cons_coe, ← Multiset.coe_add]
        exact multiset_add_singleton_erase (↑(adjArcs x₀ xs) : Multiset (Set UnitAddCircle)) _ _ _
      · rw [List.orderedInsert_of_not_le (r := (· ≤ ·)) _ (not_le.mpr hxy)]
        have hy_lt : y < x₀ + 1 := by linarith [(hmem x₀ List.mem_cons_self).1]
        simp only [listCircleArcs, orderedInsert_append_singleton y (x₀ + 1) hy_lt.le xs]
        obtain ⟨S, hS, C₁, C₂, hyS, hne, hDisj, hUnion, hv1, hv2, hvS, heq⟩ :=
          adjArcs_orderedInsert_split (pairwise_lt_snoc_add_one hlt hmem) (by linarith) hxy hy_lt
            (fun hm ↦ hq_not_mem (List.mem_cons_of_mem _ hm))
        exact ⟨S, hS, C₁, C₂, hy_coe ▸ hyS, hne, hDisj, hUnion, hv1, hv2, hvS, heq⟩
    obtain ⟨S, hS_list, C₁, C₂, hqS, hne, hDisj, hUnion, hv1, hv2, hvS, hval_eq⟩ := hmset_split
    have hS_mem : S ∈ tupleCircleSticks pts := by simp [tupleCircleSticks, h, hS_list]
    have hS_uniq : ∀ T ∈ tupleCircleSticks pts, q ∈ T → T = S := fun T hT hqT ↦ by
      by_contra hTS
      exact Set.disjoint_left.mp (pairwiseDisjoint_tupleCircleSticks hn h_inj_pts hT hS_mem hTS)
        hqT hqS
    have hval_final : (tupleCircleSticks (Fin.snoc pts q)).val =
        (tupleCircleSticks pts).val.erase S + {C₁, C₂} := by
      rw [hval_new, tupleSortedReps_snoc, h, hval_old, h, hval_eq]
    have hfinset_eq : tupleCircleSticks (Fin.snoc pts q) =
        (tupleCircleSticks pts).erase S ∪ {C₁, C₂} := by
      ext A
      have h1 : A ∈ tupleCircleSticks (Fin.snoc pts q) ↔
          A ∈ (tupleCircleSticks pts).val.erase S + {C₁, C₂} := by
        rw [← Finset.mem_val, hval_final]
      rw [h1, Multiset.mem_add, ← Finset.erase_val, Finset.mem_val, Finset.mem_union]; simp
    exact ⟨S, hS_mem, hqS, hS_uniq, C₁, C₂, by rw [hfinset_eq]; simp, by rw [hfinset_eq]; simp,
      hne, hDisj, hUnion, hv1, hv2, hvS, hfinset_eq, hval_final⟩

private theorem multiset_map_erase {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {s : Multiset α} {a : α} (ha : a ∈ s) :
    (s.erase a).map f = (s.map f).erase (f a) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha; simp

/-- Forward length-level step splitting: inserting a fresh point `q` splits one positive stick
length `L ∈ tupleStickLengths pts` into two positive lengths `p₁, p₂` with `p₁ + p₂ = L`. -/
theorem exists_split_tupleStickLengths_snoc {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    {q : UnitAddCircle} (h_inj : Function.Injective (Fin.snoc pts q)) :
    ∃ L ∈ tupleStickLengths pts, ∃ p₁ > 0, ∃ p₂ > 0, p₁ + p₂ = L ∧
      tupleStickLengths (Fin.snoc pts q) = (tupleStickLengths pts).erase L + {p₁, p₂} := by
  have h_inj_pts : Function.Injective pts := fun i j hij ↦
    Fin.castSucc_injective n (h_inj (by simpa [Fin.snoc_castSucc] using hij))
  obtain ⟨S, hS, -, -, C₁, C₂, -, -, -, -, -, hv1, hv2, hvS, -, hval⟩ :=
    exists_split_tupleCircleSticks_snoc hn h_inj
  let vol : Set UnitAddCircle → ℝ := fun A ↦ (MeasureTheory.volume A).toReal
  refine ⟨vol S, ?_, vol C₁, hv1, vol C₂, hv2, hvS, ?_⟩
  · rw [← map_volume_tupleCircleSticks hn h_inj_pts]; exact Multiset.mem_map_of_mem vol hS
  · rw [← map_volume_tupleCircleSticks (by omega) h_inj, hval, Multiset.map_add,
      multiset_map_erase vol hS, map_volume_tupleCircleSticks hn h_inj_pts]
    simp [vol]

private theorem adjDiffs_orderedInsert_of_mem {prev : ℝ} {zs : List ℝ}
    (hlt : (prev :: zs).Pairwise (· < ·)) {L p₁ p₂ : ℝ} (hL : L ∈ adjDiffs prev zs)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = L) :
    ∃ u ∈ prev :: zs, prev < u + p₁ ∧ u + p₁ < (prev :: zs).getLast (List.cons_ne_nil _ _) ∧
      u + p₁ ∉ prev :: zs ∧
      ((u + p₁ = (prev :: zs.dropLast).getLast (List.cons_ne_nil _ _) + p₁ ∧
          L = (prev :: zs).getLast (List.cons_ne_nil _ _) - u) ∨
        u + p₁ < (prev :: zs.dropLast).getLast (List.cons_ne_nil _ _)) ∧
      (↑(adjDiffs prev (List.orderedInsert (· ≤ ·) (u + p₁) zs)) : Multiset ℝ) =
        (↑(adjDiffs prev zs) : Multiset ℝ).erase L + {p₁, p₂} := by
  induction zs generalizing prev with
  | nil => simp [adjDiffs] at hL
  | cons z zs' ih =>
    rw [List.pairwise_cons] at hlt
    have hpz : prev < z := hlt.1 z List.mem_cons_self
    rcases List.mem_cons.mp hL with rfl | hL'
    · have hyz : prev + p₁ < z := by linarith
      have hy_lt_last : prev + p₁ < (prev :: z :: zs').getLast (List.cons_ne_nil _ _) := by
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
        rcases List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil z zs')) with h_eq | hm
        · linarith
        · linarith [(List.pairwise_cons.mp hlt.2).1 _ hm]
      have hy_not_mem : prev + p₁ ∉ prev :: z :: zs' := by
        intro hm; rcases List.mem_cons.mp hm with h1 | hm'
        · linarith
        · rcases List.mem_cons.mp hm' with h2 | hm''
          · linarith
          · linarith [(List.pairwise_cons.mp hlt.2).1 _ hm'']
      have hcase : (prev + p₁ = (prev :: (z :: zs').dropLast).getLast (List.cons_ne_nil _ _) + p₁ ∧
            z - prev = (prev :: z :: zs').getLast (List.cons_ne_nil _ _) - prev) ∨
          prev + p₁ < (prev :: (z :: zs').dropLast).getLast (List.cons_ne_nil _ _) := by
        cases zs' with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons w ws =>
          right
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.getLast_cons (List.cons_ne_nil _ _)]
          rcases List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil z (w :: ws).dropLast)) with
            h_eq | hm'
          · linarith
          · linarith [(List.pairwise_cons.mp hlt.2).1 _ (List.mem_of_mem_dropLast hm')]
      refine ⟨prev, List.mem_cons_self, by linarith, hy_lt_last, hy_not_mem, hcase, ?_⟩
      rw [List.orderedInsert_cons_of_le (r := (· ≤ ·)) _ hyz.le]
      change (prev + p₁ - prev) ::ₘ (z - (prev + p₁)) ::ₘ ↑(adjDiffs z zs') =
        ((z - prev) ::ₘ ↑(adjDiffs z zs')).erase (z - prev) + (p₁ ::ₘ {p₂})
      rw [show prev + p₁ - prev = p₁ by ring, show z - (prev + p₁) = p₂ by linarith,
        Multiset.erase_cons_head, add_comm]
      simp [Multiset.cons_add]
    · obtain ⟨u, hu, hzy, hy_last, hy_not, hcase, heq⟩ := ih hlt.2 hL'
      have hy_not' : u + p₁ ∉ prev :: z :: zs' := by
        intro hm; rcases List.mem_cons.mp hm with h1 | hm'
        · linarith
        · exact hy_not hm'
      have hcase' : (u + p₁ = (prev :: (z :: zs').dropLast).getLast (List.cons_ne_nil _ _) + p₁ ∧
            L = (prev :: z :: zs').getLast (List.cons_ne_nil _ _) - u) ∨
          u + p₁ < (prev :: (z :: zs').dropLast).getLast (List.cons_ne_nil _ _) := by
        cases zs' with
        | nil => simp [adjDiffs] at hL'
        | cons w ws =>
          simpa [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.getLast_cons (List.cons_ne_nil _ _)] using hcase
      refine ⟨u, List.mem_cons_of_mem _ hu, by linarith,
        by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hy_last, hy_not', hcase', ?_⟩
      rw [List.orderedInsert_of_not_le (r := (· ≤ ·)) _ (not_le.mpr hzy)]
      simp only [adjDiffs, ← Multiset.cons_coe, heq]
      exact multiset_cons_erase_eq _ _ _ _ (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hL'))
        (fun _ ↦ Multiset.mem_coe.mpr hL')

/-- Converse geometric realization: any positive binary split `p₁ + p₂ = L` of an existing stick
length `L ∈ tupleStickLengths pts` is realized by appending a fresh point `q : UnitAddCircle`. -/
theorem exists_point_split_tupleStickLengths {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (h_inj : Function.Injective pts) {L : ℝ} (hL : L ∈ tupleStickLengths pts) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = L) :
    ∃ q : UnitAddCircle, Function.Injective (Fin.snoc pts q) ∧
      tupleStickLengths (Fin.snoc pts q) = (tupleStickLengths pts).erase L + {p₁, p₂} := by
  have hlt := (pairwise_lt_tupleSortedReps_iff pts).mpr h_inj
  have hmem : ∀ x ∈ tupleSortedReps pts, x ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ hx ↦ mem_Ico_of_mem_tupleSortedReps hx
  have hlen := length_tupleSortedReps pts
  have hinj_snoc : ∀ q : UnitAddCircle,
      circleRep q ∉ tupleSortedReps pts → Function.Injective (Fin.snoc pts q) := by
    intro q hnot i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd (mem_tupleSortedReps_iff.mpr ⟨j', by rw [hij]⟩) hnot
    · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd (mem_tupleSortedReps_iff.mpr ⟨i', by rw [hij]⟩) hnot
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (h_inj hij)
  cases h : tupleSortedReps pts with
  | nil => rw [h, List.length_nil] at hlen; omega
  | cons x₀ xs =>
    rw [tupleStickLengths, tupleStickList, h, listCyclicGaps, Multiset.mem_coe] at hL
    rw [h] at hlt hmem
    obtain ⟨u, hu, hx₀_lt_y, hy_lt_end, hy_not, hcase, heq⟩ :=
      adjDiffs_orderedInsert_of_mem (pairwise_lt_snoc_add_one hlt hmem) hL hp₁ hp₂ hsum
    have hlast_end : (x₀ :: (xs ++ [x₀ + 1])).getLast (List.cons_ne_nil _ _) = x₀ + 1 := by simp
    rw [hlast_end] at hy_lt_end hcase
    rw [List.dropLast_concat] at hcase
    rcases lt_or_ge (u + p₁) 1 with hlt1 | hge1
    · set y := u + p₁
      have hx₀_0 : 0 ≤ x₀ := (hmem x₀ List.mem_cons_self).1
      have hy_mem : y ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, hlt1⟩
      refine ⟨(y : UnitAddCircle), hinj_snoc _ ?_, ?_⟩
      · rw [h, circleRep_coe_of_mem_Ico hy_mem]
        intro hy_in; apply hy_not
        rcases List.mem_cons.mp hy_in with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hy')
      · rw [tupleStickLengths, tupleStickLengths, tupleStickList, tupleStickList,
          tupleSortedReps_snoc, h, circleRep_coe_of_mem_Ico hy_mem,
          List.orderedInsert_of_not_le (r := (· ≤ ·)) _ (not_le.mpr hx₀_lt_y)]
        simp only [listCyclicGaps, orderedInsert_append_singleton y (x₀ + 1) hy_lt_end.le xs, heq]
    · let last := (x₀ :: xs).getLast (List.cons_ne_nil _ _)
      have hlast_lt1 : last < 1 := (hmem last (List.getLast_mem _)).2
      rcases hcase with ⟨hu_eq, hL_eq⟩ | hlt_last
      · have hu_last : u = last := by linarith
        set y := u + p₁ - 1
        have hyx₀ : y < x₀ := by linarith
        have hy_mem : y ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by linarith, by linarith [(hmem x₀ List.mem_cons_self).2]⟩
        refine ⟨(y : UnitAddCircle), hinj_snoc _ ?_, ?_⟩
        · rw [h, circleRep_coe_of_mem_Ico hy_mem]
          intro hy_in; rcases List.mem_cons.mp hy_in with rfl | hy_xs
          · linarith
          · linarith [(List.pairwise_cons.mp hlt).1 y hy_xs]
        · rw [tupleStickLengths, tupleStickLengths, tupleStickList, tupleStickList,
            tupleSortedReps_snoc, h, circleRep_coe_of_mem_Ico hy_mem,
            List.orderedInsert_cons_of_le (r := (· ≤ ·)) _ hyx₀.le]
          simp only [listCyclicGaps, List.cons_append, adjDiffs, adjDiffs_append_singleton,
            ← Multiset.cons_coe, ← Multiset.coe_add]
          change (x₀ - y) ::ₘ ((↑(adjDiffs x₀ xs) : Multiset ℝ) + {y + 1 - last}) =
            ((↑(adjDiffs x₀ xs) : Multiset ℝ) + {x₀ + 1 - last}).erase L + {p₁, p₂}
          rw [show x₀ - y = p₂ by linarith, show y + 1 - last = p₁ by linarith,
            show x₀ + 1 - last = L by linarith]
          exact multiset_add_singleton_erase (↑(adjDiffs x₀ xs)) L p₁ p₂
      · linarith


end Papers.arxiv_2610_05067
