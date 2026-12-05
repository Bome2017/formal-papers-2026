module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Interval Ordering Problem

This module defines the fundamental mathematical objects of the `f`-Interval Ordering problem
from Sections 1 and 2 of Pawlowski and Froese (arXiv:2604.24237):

## Main definitions

* `Papers.arxiv_2604_24237.RealInterval`: non-empty half-open real intervals `[a, b) ⊂ ℝ`.
* `Papers.arxiv_2604_24237.IsIntervalDecomposition`: canonical decomposition of a set into
  pairwise disjoint, non-touching half-open intervals, together with `intervalComponents` and
  `intervalSetLength`.
* `Papers.arxiv_2604_24237.Ordering`, `coveredArea`, `induced`, `beforeSet`, `exposedPart`,
  `coveredAreas`, `IsCoveredInterval`, `exposedParts`.
* `Papers.arxiv_2604_24237.seqCost`, `optCost`, `IsOptimalOrdering`, `IntervalOrderingYes`
  (Problem 1, `pr:f-interval-ordering`).
* `Papers.arxiv_2604_24237.SubadditiveOnNonneg`, `SuperadditiveOnNonneg`,
  `ShiftedSubadditive`, `ShiftedSuperadditive`.

## Main results

* `isIntervalDecomposition_unique`: canonical interval component decompositions are unique.
* `IsIntervalDecomposition.length_le_card`: the canonical decomposition has minimum cardinality
  among all finite interval covers of a set.
* `exists_optimalOrdering` and `intervalOrderingYes_iff_optCost_le`: every finite instance admits
  an optimal ordering, and the decision problem reduces to `optCost f ℐ ≤ W`.
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators

/-! ### Half-open real intervals -/

/-- A non-empty half-open real interval `[startPt, endPt) ⊂ ℝ` with `startPt < endPt`. -/
@[ext]
structure RealInterval where
  /-- The left endpoint (start point) `a`. -/
  startPt : ℝ
  /-- The right endpoint (end point) `b`. -/
  endPt : ℝ
  /-- Non-emptiness condition `a < b`. -/
  lt : startPt < endPt

namespace RealInterval

/-- The underlying subset `[a, b) ⊆ ℝ` of a `RealInterval`. -/
@[expose] def toSet (I : RealInterval) : Set ℝ :=
  Set.Ico I.startPt I.endPt

theorem mem_toSet_iff (I : RealInterval) (x : ℝ) :
    x ∈ I.toSet ↔ I.startPt ≤ x ∧ x < I.endPt :=
  Set.mem_Ico

/-- The length `|I| = b - a` of an interval `I = [a, b)`. -/
@[expose] def length (I : RealInterval) : ℝ :=
  I.endPt - I.startPt

theorem length_eq (I : RealInterval) : I.length = I.endPt - I.startPt :=
  rfl

theorem length_pos (I : RealInterval) : 0 < I.length :=
  sub_pos.mpr I.lt

theorem length_nonneg (I : RealInterval) : 0 ≤ I.length :=
  le_of_lt I.length_pos

theorem startPt_mem (I : RealInterval) : I.startPt ∈ I.toSet :=
  ⟨le_refl _, I.lt⟩

theorem toSet_nonempty (I : RealInterval) : I.toSet.Nonempty :=
  ⟨I.startPt, I.startPt_mem⟩

theorem endPt_notMem (I : RealInterval) : I.endPt ∉ I.toSet :=
  fun h => lt_irrefl _ h.2

theorem toSet_subset_iff (I J : RealInterval) :
    I.toSet ⊆ J.toSet ↔ J.startPt ≤ I.startPt ∧ I.endPt ≤ J.endPt := by
  simpa [toSet] using Set.Ico_subset_Ico_iff I.lt

theorem toSet_injective : Function.Injective RealInterval.toSet := by
  intro I J h
  have h1 := (toSet_subset_iff I J).mp h.subset
  have h2 := (toSet_subset_iff J I).mp h.superset
  ext <;> linarith

theorem toSet_eq_iff (I J : RealInterval) : I.toSet = J.toSet ↔ I = J :=
  toSet_injective.eq_iff

theorem disjoint_toSet_iff (I J : RealInterval) :
    Disjoint I.toSet J.toSet ↔ I.endPt ≤ J.startPt ∨ J.endPt ≤ I.startPt := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have hlt : max I.startPt J.startPt < min I.endPt J.endPt := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨I.lt, h'.1⟩, ⟨h'.2, J.lt⟩⟩
    have hmemI : max I.startPt J.startPt ∈ I.toSet :=
      ⟨le_max_left _ _, lt_of_lt_of_le hlt (min_le_left _ _)⟩
    have hmemJ : max I.startPt J.startPt ∈ J.toSet :=
      ⟨le_max_right _ _, lt_of_lt_of_le hlt (min_le_right _ _)⟩
    exact Set.disjoint_left.mp h hmemI hmemJ
  · intro h
    refine Set.disjoint_left.mpr fun x hxI hxJ => ?_
    rcases h with h | h <;> linarith [hxI.1, hxI.2, hxJ.1, hxJ.2]

/-- Two intervals touch each other if they are disjoint and their union is an interval. -/
def touches (I J : RealInterval) : Prop :=
  Disjoint I.toSet J.toSet ∧ ∃ K : RealInterval, I.toSet ∪ J.toSet = K.toSet

theorem touches_iff (I J : RealInterval) :
    I.touches J ↔ I.endPt = J.startPt ∨ J.endPt = I.startPt := by
  constructor
  · rintro ⟨hdisj, K, hK⟩
    have hle := (disjoint_toSet_iff I J).mp hdisj
    have hIsub : I.toSet ⊆ K.toSet := hK ▸ Set.subset_union_left
    have hJsub : J.toSet ⊆ K.toSet := hK ▸ Set.subset_union_right
    have hI := (toSet_subset_iff I K).mp hIsub
    have hJ := (toSet_subset_iff J K).mp hJsub
    rcases hle with h | h
    · left
      by_contra hne
      have hlt : I.endPt < J.startPt := lt_of_le_of_ne h hne
      have hmemK : I.endPt ∈ K.toSet := ⟨le_trans hI.1 (le_of_lt I.lt), lt_of_lt_of_le hlt
        (le_trans (le_of_lt J.lt) hJ.2)⟩
      have hmem : I.endPt ∈ I.toSet ∪ J.toSet := hK.symm ▸ hmemK
      rcases hmem with hm | hm
      · exact I.endPt_notMem hm
      · linarith [hm.1]
    · right
      by_contra hne
      have hlt : J.endPt < I.startPt := lt_of_le_of_ne h hne
      have hmemK : J.endPt ∈ K.toSet := ⟨le_trans hJ.1 (le_of_lt J.lt), lt_of_lt_of_le hlt
        (le_trans (le_of_lt I.lt) hI.2)⟩
      have hmem : J.endPt ∈ I.toSet ∪ J.toSet := hK.symm ▸ hmemK
      rcases hmem with hm | hm
      · linarith [hm.1]
      · exact J.endPt_notMem hm
  · intro h
    rcases h with h | h
    · refine ⟨(disjoint_toSet_iff I J).mpr (Or.inl (le_of_eq h)),
        ⟨I.startPt, J.endPt, lt_trans I.lt (h ▸ J.lt)⟩, ?_⟩
      ext x
      simp only [Set.mem_union, toSet, Set.mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, lt_trans h2 (h ▸ J.lt)⟩
        · exact ⟨le_trans (le_of_lt I.lt) (h ▸ h1), h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x < I.endPt
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨h ▸ le_of_not_gt hx, h2⟩
    · refine ⟨(disjoint_toSet_iff I J).mpr (Or.inr (le_of_eq h)),
        ⟨J.startPt, I.endPt, lt_trans J.lt (h ▸ I.lt)⟩, ?_⟩
      ext x
      simp only [Set.mem_union, toSet, Set.mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨le_trans (le_of_lt J.lt) (h ▸ h1), h2⟩
        · exact ⟨h1, lt_trans h2 (h ▸ I.lt)⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x < J.endPt
        · exact Or.inr ⟨h1, hx⟩
        · exact Or.inl ⟨h ▸ le_of_not_gt hx, h2⟩

/-- `I` and `J` either intersect or touch each other. -/
def intersectsOrTouches (I J : RealInterval) : Prop :=
  (I.toSet ∩ J.toSet).Nonempty ∨ I.touches J

theorem intersectsOrTouches_iff (I J : RealInterval) :
    I.intersectsOrTouches J ↔ I.startPt ≤ J.endPt ∧ J.startPt ≤ I.endPt := by
  constructor
  · rintro (⟨x, hxI, hxJ⟩ | h)
    · exact ⟨le_of_lt (lt_of_le_of_lt hxI.1 hxJ.2), le_of_lt (lt_of_le_of_lt hxJ.1 hxI.2)⟩
    · rcases (touches_iff I J).mp h with h | h <;> constructor <;> linarith [I.lt, J.lt]
  · rintro ⟨h1, h2⟩
    by_cases hdisj : Disjoint I.toSet J.toSet
    · right
      rcases (disjoint_toSet_iff I J).mp hdisj with h | h
      · exact (touches_iff I J).mpr (Or.inl (le_antisymm h h2))
      · exact (touches_iff I J).mpr (Or.inr (le_antisymm h h1))
    · left
      exact Set.not_disjoint_iff_nonempty_inter.mp hdisj

/-- `J` is a proper subinterval of `I` if `J.toSet ⊂ I.toSet`. -/
def IsProperSubinterval (J I : RealInterval) : Prop :=
  J.toSet ⊂ I.toSet

theorem isProperSubinterval_iff (J I : RealInterval) :
    J.IsProperSubinterval I ↔
      I.startPt ≤ J.startPt ∧ J.endPt ≤ I.endPt ∧
      (I.startPt < J.startPt ∨ J.endPt < I.endPt) := by
  constructor
  · rintro ⟨hsub, hnsub⟩
    have ⟨h1, h2⟩ := (toSet_subset_iff J I).mp hsub
    refine ⟨h1, h2, ?_⟩
    by_contra h
    push Not at h
    apply hnsub
    exact (toSet_subset_iff I J).mpr ⟨h.1, h.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(toSet_subset_iff J I).mpr ⟨h1, h2⟩, ?_⟩
    intro hsub
    have ⟨h4, h5⟩ := (toSet_subset_iff I J).mp hsub
    rcases h3 with h3 | h3 <;> linarith

theorem length_lt_of_isProperSubinterval {J I : RealInterval}
    (h : J.IsProperSubinterval I) : J.length < I.length := by
  obtain ⟨h1, h2, h3 | h3⟩ := (isProperSubinterval_iff J I).mp h <;>
    simp only [length] <;> linarith

theorem isProperSubinterval_trans {K J I : RealInterval}
    (h1 : K.IsProperSubinterval J) (h2 : J.IsProperSubinterval I) :
    K.IsProperSubinterval I :=
  ssubset_trans h1 h2

theorem isProperSubinterval_irrefl (I : RealInterval) : ¬ I.IsProperSubinterval I :=
  ssubset_irrefl _

end RealInterval

/-! ### Cost function properties -/

/-- A cost function `g : ℝ → ℝ` is subadditive on `[0, ∞)` if `g(x + y) ≤ g(x) + g(y)`
for all `x, y ≥ 0`. -/
def SubadditiveOnNonneg (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) ≤ g x + g y

theorem subadditiveOnNonneg_iff (g : ℝ → ℝ) :
    SubadditiveOnNonneg g ↔ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) ≤ g x + g y :=
  Iff.rfl

/-- A cost function `g : ℝ → ℝ` is superadditive on `[0, ∞)` if `g(x) + g(y) ≤ g(x + y)`
for all `x, y ≥ 0`. -/
def SuperadditiveOnNonneg (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y)

theorem superadditiveOnNonneg_iff (g : ℝ → ℝ) :
    SuperadditiveOnNonneg g ↔ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y) :=
  Iff.rfl

/-- `f - f(0)` is subadditive on `[0, ∞)`. -/
def ShiftedSubadditive (f : ℝ → ℝ) : Prop :=
  SubadditiveOnNonneg (fun x => f x - f 0)

/-- `f - f(0)` is superadditive on `[0, ∞)`. -/
def ShiftedSuperadditive (f : ℝ → ℝ) : Prop :=
  SuperadditiveOnNonneg (fun x => f x - f 0)

theorem shiftedSubadditive_iff (f : ℝ → ℝ) :
    ShiftedSubadditive f ↔ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) + f 0 ≤ f x + f y := by
  constructor <;> intro h x y hx hy <;> linarith [h x y hx hy]

theorem shiftedSuperadditive_iff (f : ℝ → ℝ) :
    ShiftedSuperadditive f ↔ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x + y) + f 0 := by
  constructor <;> intro h x y hx hy <;> linarith [h x y hx hy]

theorem ShiftedSubadditive.sum_le {f : ℝ → ℝ} (hf : ShiftedSubadditive f)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) :
    f (a + ∑ i ∈ s, w i) + (s.card : ℝ) * f 0 ≤ f a + ∑ i ∈ s, f (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hwx : 0 ≤ w x := hw x (Finset.mem_insert_self x s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws
    have hstep := (shiftedSubadditive_iff f).mp hf (a + ∑ i ∈ s, w i) (w x) (by linarith) hwx
    have hih := ih hws
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    push_cast
    have heq : a + (w x + ∑ i ∈ s, w i) = (a + ∑ i ∈ s, w i) + w x := by ring
    rw [heq]
    linarith

/-! ### Interval decompositions and length -/

/-- A list `L` of half-open intervals is the canonical interval-component decomposition of `S`
if its elements are strictly gap-separated from left to right (`I.endPt < J.startPt` for `I`
before `J`) and their union equals `S`. -/
def IsIntervalDecomposition (S : Set ℝ) (L : List RealInterval) : Prop :=
  L.Pairwise (fun I J => I.endPt < J.startPt) ∧ S = ⋃ I ∈ L, I.toSet

theorem isIntervalDecomposition_iff {S : Set ℝ} {L : List RealInterval} :
    IsIntervalDecomposition S L ↔
      L.Pairwise (fun I J => I.endPt < J.startPt) ∧ S = ⋃ I ∈ L, I.toSet := by
  rfl

theorem isIntervalDecomposition_nil : IsIntervalDecomposition (∅ : Set ℝ) [] := by
  refine ⟨List.Pairwise.nil, ?_⟩
  ext x
  simp

theorem isIntervalDecomposition_singleton (I : RealInterval) :
    IsIntervalDecomposition I.toSet [I] := by
  refine ⟨List.pairwise_singleton _ _, ?_⟩
  ext x
  simp

theorem IsIntervalDecomposition.pairwise {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) :
    L.Pairwise (fun I J => I.endPt < J.startPt) := by
  exact h.1

theorem IsIntervalDecomposition.union_eq {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) :
    S = ⋃ I ∈ L, I.toSet := by
  exact h.2

theorem IsIntervalDecomposition.mem_iff {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) {x : ℝ} :
    x ∈ S ↔ ∃ I ∈ L, x ∈ I.toSet := by
  rw [h.2]
  simp

theorem IsIntervalDecomposition.notMem_endPt {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) {I : RealInterval} (hI : I ∈ L) :
    I.endPt ∉ S := by
  intro hx
  obtain ⟨J, hJ, hxJ⟩ := h.mem_iff.mp hx
  have hrel := List.pairwise_iff_getElem.mp h.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hI
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hJ
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hrel i j hi hj hij
    linarith [hxJ.1]
  · exact (L[i].endPt_notMem) hxJ
  · have := hrel j i hj hi hji
    linarith [hxJ.2, L[i].lt]

/-- Canonical interval decompositions are unique. -/
theorem isIntervalDecomposition_unique {S : Set ℝ} {L₁ L₂ : List RealInterval}
    (h₁ : IsIntervalDecomposition S L₁) (h₂ : IsIntervalDecomposition S L₂) :
    L₁ = L₂ := by
  induction L₁ generalizing S L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons J t₂ =>
      have hmem : J.startPt ∈ S := h₂.mem_iff.mpr ⟨J, List.mem_cons_self, J.startPt_mem⟩
      obtain ⟨_, hbot, _⟩ := h₁.mem_iff.mp hmem
      exact absurd hbot List.not_mem_nil
  | cons I t₁ ih =>
    cases L₂ with
    | nil =>
      have hmem : I.startPt ∈ S := h₁.mem_iff.mpr ⟨I, List.mem_cons_self, I.startPt_mem⟩
      obtain ⟨_, hbot, _⟩ := h₂.mem_iff.mp hmem
      exact absurd hbot List.not_mem_nil
    | cons J t₂ =>
      have hp₁ := List.pairwise_cons.mp h₁.1
      have hp₂ := List.pairwise_cons.mp h₂.1
      have hstartI : ∀ x ∈ S, I.startPt ≤ x := by
        intro x hx
        obtain ⟨K, hK, hxK⟩ := h₁.mem_iff.mp hx
        rcases List.mem_cons.mp hK with rfl | hK
        · exact hxK.1
        · linarith [I.lt, hp₁.1 K hK, hxK.1]
      have hstartJ : ∀ x ∈ S, J.startPt ≤ x := by
        intro x hx
        obtain ⟨K, hK, hxK⟩ := h₂.mem_iff.mp hx
        rcases List.mem_cons.mp hK with rfl | hK
        · exact hxK.1
        · linarith [J.lt, hp₂.1 K hK, hxK.1]
      have hstart : I.startPt = J.startPt :=
        le_antisymm
          (hstartI J.startPt (h₂.mem_iff.mpr ⟨J, List.mem_cons_self, J.startPt_mem⟩))
          (hstartJ I.startPt (h₁.mem_iff.mpr ⟨I, List.mem_cons_self, I.startPt_mem⟩))
      have hend : I.endPt = J.endPt := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : I.endPt ∈ S := h₂.mem_iff.mpr
            ⟨J, List.mem_cons_self, ⟨by linarith [I.lt], hlt⟩⟩
          exact h₁.notMem_endPt List.mem_cons_self hmem
        · have hmem : J.endPt ∈ S := h₁.mem_iff.mpr
            ⟨I, List.mem_cons_self, ⟨by linarith [J.lt], hgt⟩⟩
          exact h₂.notMem_endPt List.mem_cons_self hmem
      have hIJ : I = J := RealInterval.ext hstart hend
      subst hIJ
      have htail : (⋃ K ∈ t₁, K.toSet) = ⋃ K ∈ t₂, K.toSet := by
        have hS₁ : (⋃ K ∈ t₁, K.toSet) = S \ I.toSet := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨K, hK, hxK⟩
            refine ⟨h₁.mem_iff.mpr ⟨K, List.mem_cons_of_mem _ hK, hxK⟩, fun hxI => ?_⟩
            linarith [hp₁.1 K hK, hxK.1, hxI.2]
          · rintro ⟨hxS, hxI⟩
            obtain ⟨K, hK, hxK⟩ := h₁.mem_iff.mp hxS
            rcases List.mem_cons.mp hK with rfl | hK
            · exact absurd hxK hxI
            · exact ⟨K, hK, hxK⟩
        have hS₂ : (⋃ K ∈ t₂, K.toSet) = S \ I.toSet := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨K, hK, hxK⟩
            refine ⟨h₂.mem_iff.mpr ⟨K, List.mem_cons_of_mem _ hK, hxK⟩, fun hxI => ?_⟩
            linarith [hp₂.1 K hK, hxK.1, hxI.2]
          · rintro ⟨hxS, hxI⟩
            obtain ⟨K, hK, hxK⟩ := h₂.mem_iff.mp hxS
            rcases List.mem_cons.mp hK with rfl | hK
            · exact absurd hxK hxI
            · exact ⟨K, hK, hxK⟩
        rw [hS₁, hS₂]
      congr 1
      exact ih ⟨hp₁.2, rfl⟩ ⟨hp₂.2, htail⟩

/-- Every interval contained in a set `S` with decomposition `L` lies inside a unique component
of `L`. -/
theorem IsIntervalDecomposition.subset_component {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) {K : RealInterval} (hK : K.toSet ⊆ S) :
    ∃ I ∈ L, K.toSet ⊆ I.toSet := by
  obtain ⟨I, hI, hxI⟩ := h.mem_iff.mp (hK K.startPt_mem)
  refine ⟨I, hI, (RealInterval.toSet_subset_iff K I).mpr ⟨hxI.1, ?_⟩⟩
  by_contra hgt
  push Not at hgt
  have hmem : I.endPt ∈ K.toSet := ⟨le_of_lt hxI.2, hgt⟩
  exact h.notMem_endPt hI (hK hmem)

/-- The canonical decomposition has minimum cardinality among all finite sets of intervals
whose union equals `S`. -/
theorem IsIntervalDecomposition.length_le_card {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) (T : Finset RealInterval)
    (hT : S = ⋃ K ∈ T, K.toSet) :
    L.length ≤ T.card := by
  classical
  have hnodup : L.Nodup := h.1.imp (fun {I J} hlt heq => by subst heq; linarith [I.lt])
  have hpick : ∀ I ∈ L, ∃ K ∈ T, I.startPt ∈ K.toSet := by
    intro I hI
    have hmem : I.startPt ∈ S := h.mem_iff.mpr ⟨I, hI, I.startPt_mem⟩
    rw [hT] at hmem
    simpa only [Set.mem_iUnion, exists_prop] using hmem
  choose f hfT hfmem using hpick
  have hinj : ∀ (I : RealInterval) (hI : I ∈ L) (J : RealInterval) (hJ : J ∈ L),
      f I hI = f J hJ → I = J := by
    intro I hI J hJ heq
    set K := f I hI
    have hKsub : K.toSet ⊆ S := by
      intro x hx
      rw [hT]
      exact Set.mem_biUnion (hfT I hI) hx
    obtain ⟨C, hC, hKC⟩ := h.subset_component hKsub
    have hIC : I.startPt ∈ C.toSet := hKC (hfmem I hI)
    have hJC : J.startPt ∈ C.toSet := hKC (heq ▸ hfmem J hJ)
    have hIeq : I = C := by
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hI
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hC
      have hrel := List.pairwise_iff_getElem.mp h.1
      rcases lt_trichotomy i c with hlt | rfl | hgt
      · linarith [hrel i c hi hc hlt, L[i].lt, hIC.1]
      · exact hne rfl
      · linarith [hrel c i hc hi hgt, hIC.2]
    have hJeq : J = C := by
      by_contra hne
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hJ
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hC
      have hrel := List.pairwise_iff_getElem.mp h.1
      rcases lt_trichotomy j c with hlt | rfl | hgt
      · linarith [hrel j c hj hc hlt, L[j].lt, hJC.1]
      · exact hne rfl
      · linarith [hrel c j hc hj hgt, hJC.2]
    exact hIeq.trans hJeq.symm
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun I => if hI : I ∈ L then f I hI else
        ⟨0, 1, zero_lt_one⟩) ?_ ?_
      · intro I hI
        have hI' := List.mem_toFinset.mp hI
        simp only [hI', ↓reduceDIte]
        exact hfT I hI'
      · intro I hI J hJ heq
        have hI' := List.mem_toFinset.mp hI
        have hJ' := List.mem_toFinset.mp hJ
        simp only [hI', hJ', ↓reduceDIte] at heq
        exact hinj I hI' J hJ' heq

/-- The unique list of interval components of a set `S ⊆ ℝ` (or `[]` if `S` has no finite
interval decomposition). -/
noncomputable def intervalComponents (S : Set ℝ) : List RealInterval := by
  classical
  exact if h : ∃ L, IsIntervalDecomposition S L then Classical.choose h else []

theorem intervalComponents_eq {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) : intervalComponents S = L := by
  classical
  unfold intervalComponents
  have hex : ∃ L', IsIntervalDecomposition S L' := ⟨L, h⟩
  simp only [hex, ↓reduceDIte]
  exact isIntervalDecomposition_unique (Classical.choose_spec hex) h

theorem intervalComponents_empty : intervalComponents (∅ : Set ℝ) = [] :=
  intervalComponents_eq isIntervalDecomposition_nil

theorem intervalComponents_singleton (I : RealInterval) :
    intervalComponents I.toSet = [I] :=
  intervalComponents_eq (isIntervalDecomposition_singleton I)

/-- The length `|S|` of a finite union of intervals `S ⊆ ℝ`, defined as the sum of lengths of its
interval components. -/
noncomputable def intervalSetLength (S : Set ℝ) : ℝ :=
  ((intervalComponents S).map RealInterval.length).sum

theorem intervalSetLength_of_decomp {S : Set ℝ} {L : List RealInterval}
    (h : IsIntervalDecomposition S L) :
    intervalSetLength S = (L.map RealInterval.length).sum := by
  rw [intervalSetLength, intervalComponents_eq h]

theorem intervalSetLength_empty : intervalSetLength (∅ : Set ℝ) = 0 := by
  rw [intervalSetLength_of_decomp isIntervalDecomposition_nil]
  rfl

theorem intervalSetLength_singleton (I : RealInterval) :
    intervalSetLength I.toSet = I.length := by
  rw [intervalSetLength_of_decomp (isIntervalDecomposition_singleton I)]
  simp

theorem intervalSetLength_nonneg (S : Set ℝ) : 0 ≤ intervalSetLength S := by
  unfold intervalSetLength
  refine List.sum_nonneg ?_
  intro x hx
  obtain ⟨I, _, rfl⟩ := List.mem_map.mp hx
  exact I.length_nonneg

/-! ### Interval orderings, covered areas, exposed parts, and optimal cost -/

/-- An ordering (sequence) of a finite set `ℐ` of intervals is a bijection from positions
`0, …, |ℐ| - 1` to elements of `ℐ`. -/
abbrev Ordering (ℐ : Finset RealInterval) : Type :=
  Fin ℐ.card ≃ ℐ

/-- The covered area `C(ℐ') = ⋃_{I ∈ ℐ'} I` of a finite set of intervals. -/
def coveredArea (ℐ' : Finset RealInterval) : Set ℝ :=
  ⋃ I ∈ ℐ', I.toSet

theorem mem_coveredArea {ℐ' : Finset RealInterval} {x : ℝ} :
    x ∈ coveredArea ℐ' ↔ ∃ I ∈ ℐ', x ∈ I.toSet := by
  simp [coveredArea]

theorem coveredArea_empty : coveredArea ∅ = ∅ := by
  simp [coveredArea]

theorem coveredArea_singleton (I : RealInterval) : coveredArea {I} = I.toSet := by
  simp [coveredArea]

theorem coveredArea_union (A B : Finset RealInterval) [DecidableEq RealInterval] :
    coveredArea (A ∪ B) = coveredArea A ∪ coveredArea B := by
  ext x
  simp only [mem_coveredArea, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨I, hI | hI, hx⟩
    · exact Or.inl ⟨I, hI, hx⟩
    · exact Or.inr ⟨I, hI, hx⟩
  · rintro (⟨I, hI, hx⟩ | ⟨I, hI, hx⟩)
    · exact ⟨I, Or.inl hI, hx⟩
    · exact ⟨I, Or.inr hI, hx⟩

theorem coveredArea_mono {A B : Finset RealInterval} (h : A ⊆ B) :
    coveredArea A ⊆ coveredArea B := by
  intro x hx
  obtain ⟨I, hI, hxI⟩ := mem_coveredArea.mp hx
  exact mem_coveredArea.mpr ⟨I, h hI, hxI⟩

/-- The subinstance `ℐ_X = {I ∈ ℐ | I ⊆ X}` induced by a subset `X ⊆ ℝ`. -/
noncomputable def induced (ℐ : Finset RealInterval) (X : Set ℝ) : Finset RealInterval := by
  classical
  exact ℐ.filter (fun I => I.toSet ⊆ X)

theorem mem_induced {ℐ : Finset RealInterval} {X : Set ℝ} {I : RealInterval} :
    I ∈ induced ℐ X ↔ I ∈ ℐ ∧ I.toSet ⊆ X := by
  classical
  simp [induced]

theorem induced_subset (ℐ : Finset RealInterval) (X : Set ℝ) : induced ℐ X ⊆ ℐ := by
  classical
  exact Finset.filter_subset _ _

theorem coveredArea_induced_subset (ℐ : Finset RealInterval) (X : Set ℝ) :
    coveredArea (induced ℐ X) ⊆ X := by
  intro x hx
  obtain ⟨I, hI, hxI⟩ := mem_coveredArea.mp hx
  exact (mem_induced.mp hI).2 hxI

/-- The set of intervals occurring strictly before position `k` in ordering `σ`. -/
noncomputable def beforeSet {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    Finset RealInterval := by
  classical
  exact (Finset.univ.filter (· < k)).image (fun i => (σ i : RealInterval))

theorem mem_beforeSet {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card)
    {I : RealInterval} :
    I ∈ beforeSet σ k ↔ ∃ i : Fin ℐ.card, i < k ∧ (σ i : RealInterval) = I := by
  classical
  simp [beforeSet]

theorem beforeSet_subset {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    beforeSet σ k ⊆ ℐ := by
  intro I hI
  obtain ⟨i, _, rfl⟩ := (mem_beforeSet σ k).mp hI
  exact (σ i).2

theorem self_notMem_beforeSet {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    (σ k : RealInterval) ∉ beforeSet σ k := by
  intro h
  obtain ⟨i, hik, heq⟩ := (mem_beforeSet σ k).mp h
  have : i = k := σ.injective (Subtype.ext heq)
  exact lt_irrefl k (this ▸ hik)

theorem card_beforeSet {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    (beforeSet σ k).card = k.val := by
  classical
  unfold beforeSet
  rw [Finset.card_image_of_injective _ (fun a b h => σ.injective (Subtype.ext h))]
  have hbij : (Finset.univ.filter (fun i : Fin ℐ.card => i < k)).card =
      (Finset.univ : Finset (Fin k.val)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro a _
      exact ⟨⟨a.val, lt_trans a.isLt k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
  simpa using hbij

theorem beforeSet_zero {ℐ : Finset RealInterval} (σ : Ordering ℐ) (h : 0 < ℐ.card) :
    beforeSet σ ⟨0, h⟩ = ∅ := by
  ext J
  simp only [mem_beforeSet, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi
  exact absurd hi (Nat.not_lt_zero i.val)

/-- The exposed part `E_{σ, k}` of the `k`-th interval in ordering `σ`. -/
noncomputable def exposedPart {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    Set ℝ :=
  (σ k : RealInterval).toSet \ coveredArea (beforeSet σ k)

theorem exposedPart_eq {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    exposedPart σ k = (σ k : RealInterval).toSet \ coveredArea (beforeSet σ k) := by
  rfl

theorem exposedPart_subset {ℐ : Finset RealInterval} (σ : Ordering ℐ) (k : Fin ℐ.card) :
    exposedPart σ k ⊆ (σ k : RealInterval).toSet :=
  Set.sdiff_subset

/-- The set `𝒞_ℐ` of all covered areas `{C(ℐ') | ℐ' ⊆ ℐ}`. -/
def coveredAreas (ℐ : Finset RealInterval) : Set (Set ℝ) :=
  { S | ∃ ℐ' ⊆ ℐ, coveredArea ℐ' = S }

theorem mem_coveredAreas {ℐ : Finset RealInterval} {S : Set ℝ} :
    S ∈ coveredAreas ℐ ↔ ∃ ℐ' ⊆ ℐ, coveredArea ℐ' = S := by
  rfl

/-- `C` is a covered interval of `ℐ` (`C ∈ 𝒞*_ℐ`) if `C.toSet ∈ 𝒞_ℐ`. -/
def IsCoveredInterval (ℐ : Finset RealInterval) (C : RealInterval) : Prop :=
  C.toSet ∈ coveredAreas ℐ

theorem isCoveredInterval_iff {ℐ : Finset RealInterval} {C : RealInterval} :
    IsCoveredInterval ℐ C ↔ ∃ ℐ' ⊆ ℐ, coveredArea ℐ' = C.toSet := by
  rfl

theorem coveredArea_induced_eq_of_mem_coveredAreas {ℐ : Finset RealInterval} {X : Set ℝ}
    (hX : X ∈ coveredAreas ℐ) : coveredArea (induced ℐ X) = X := by
  obtain ⟨ℐ', hsub, rfl⟩ := hX
  refine Set.Subset.antisymm (coveredArea_induced_subset ℐ _) ?_
  refine coveredArea_mono fun I hI => mem_induced.mpr ⟨hsub hI, ?_⟩
  intro x hx
  exact mem_coveredArea.mpr ⟨I, hI, hx⟩

/-- The set `ℰ_ℐ` of all non-empty exposed parts achievable in some ordering of `ℐ`. -/
def exposedParts (ℐ : Finset RealInterval) : Set (Set ℝ) :=
  { E | E.Nonempty ∧ ∃ (σ : Ordering ℐ) (k : Fin ℐ.card), exposedPart σ k = E }

theorem mem_exposedParts {ℐ : Finset RealInterval} {E : Set ℝ} :
    E ∈ exposedParts ℐ ↔
      E.Nonempty ∧ ∃ (σ : Ordering ℐ) (k : Fin ℐ.card), exposedPart σ k = E := by
  rfl

/-- The total cost `∑_{k} f(|E_{σ, k}|)` of an ordering `σ` under cost function `f`. -/
noncomputable def seqCost (f : ℝ → ℝ) {ℐ : Finset RealInterval} (σ : Ordering ℐ) : ℝ :=
  ∑ k : Fin ℐ.card, f (intervalSetLength (exposedPart σ k))

theorem seqCost_eq (f : ℝ → ℝ) {ℐ : Finset RealInterval} (σ : Ordering ℐ) :
    seqCost f σ = ∑ k : Fin ℐ.card, f (intervalSetLength (exposedPart σ k)) := by
  rfl

theorem nonempty_ordering (ℐ : Finset RealInterval) : Nonempty (Ordering ℐ) := by
  have hcard : Fintype.card (Fin ℐ.card) = Fintype.card ℐ := by
    simp
  exact ⟨Fintype.equivOfCardEq hcard⟩

/-- The optimal cost `opt(ℐ)` of ordering `ℐ` under cost function `f`. -/
noncomputable def optCost (f : ℝ → ℝ) (ℐ : Finset RealInterval) : ℝ := by
  classical
  have : Nonempty (Ordering ℐ) := nonempty_ordering ℐ
  exact Finset.univ.inf' Finset.univ_nonempty (fun σ : Ordering ℐ => seqCost f σ)

theorem optCost_le (f : ℝ → ℝ) {ℐ : Finset RealInterval} (σ : Ordering ℐ) :
    optCost f ℐ ≤ seqCost f σ := by
  classical
  unfold optCost
  exact Finset.inf'_le (fun τ : Ordering ℐ => seqCost f τ) (Finset.mem_univ σ)

theorem le_optCost_iff (f : ℝ → ℝ) (ℐ : Finset RealInterval) (c : ℝ) :
    c ≤ optCost f ℐ ↔ ∀ σ : Ordering ℐ, c ≤ seqCost f σ := by
  classical
  unfold optCost
  simp [Finset.le_inf'_iff]

theorem exists_optimalOrdering (f : ℝ → ℝ) (ℐ : Finset RealInterval) :
    ∃ σ : Ordering ℐ, seqCost f σ = optCost f ℐ := by
  classical
  have : Nonempty (Ordering ℐ) := nonempty_ordering ℐ
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Ordering ℐ))
    (fun τ : Ordering ℐ => seqCost f τ)
  exact ⟨σ, hσ.symm⟩

theorem optCost_empty (f : ℝ → ℝ) : optCost f ∅ = 0 := by
  obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ∅
  rw [← hσ, seqCost]
  refine Finset.sum_eq_zero fun k _ => ?_
  exfalso
  have hk := k.isLt
  simp at hk

/-- An ordering `σ` is optimal for `(f, ℐ)` if no ordering achieves strictly smaller cost. -/
def IsOptimalOrdering (f : ℝ → ℝ) {ℐ : Finset RealInterval} (σ : Ordering ℐ) : Prop :=
  ∀ τ : Ordering ℐ, seqCost f σ ≤ seqCost f τ

theorem isOptimalOrdering_iff_eq_optCost (f : ℝ → ℝ) {ℐ : Finset RealInterval}
    (σ : Ordering ℐ) :
    IsOptimalOrdering f σ ↔ seqCost f σ = optCost f ℐ := by
  constructor
  · intro h
    exact le_antisymm ((le_optCost_iff f ℐ _).mpr h) (optCost_le f σ)
  · intro h τ
    rw [h]
    exact optCost_le f τ

/-- **Problem 1 (`f`-Interval Ordering)**: given a finite set `ℐ` of non-empty half-open real
intervals and a threshold `W ∈ ℝ`, is there an ordering `σ` of `ℐ` with total cost at most `W`? -/
def IntervalOrderingYes (f : ℝ → ℝ) (ℐ : Finset RealInterval) (W : ℝ) : Prop :=
  ∃ σ : Ordering ℐ, seqCost f σ ≤ W

theorem intervalOrderingYes_iff (f : ℝ → ℝ) (ℐ : Finset RealInterval) (W : ℝ) :
    IntervalOrderingYes f ℐ W ↔ ∃ σ : Ordering ℐ, seqCost f σ ≤ W :=
  Iff.rfl

theorem intervalOrderingYes_iff_optCost_le (f : ℝ → ℝ) (ℐ : Finset RealInterval) (W : ℝ) :
    IntervalOrderingYes f ℐ W ↔ optCost f ℐ ≤ W := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact le_trans (optCost_le f σ) hσ
  · intro h
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    exact ⟨σ, hσ.le.trans h⟩

/-- Every subset `P ⊆ ℐ` not containing `I` yields an ordering of `ℐ` with `beforeSet = P` at
`I`. -/
theorem exists_ordering_beforeSet {ℐ : Finset RealInterval} {I : RealInterval} (hI : I ∈ ℐ)
    {P : Finset RealInterval} (hP_sub : P ⊆ ℐ) (hI_not_P : I ∉ P) :
    ∃ (σ : Ordering ℐ) (k : Fin ℐ.card), (σ k : RealInterval) = I ∧ beforeSet σ k = P := by
  classical
  set R : Finset RealInterval := (ℐ.erase I) \ P
  have hdisj₁ : Disjoint P {I} := Finset.disjoint_singleton_right.mpr hI_not_P
  have hdisj₂ : Disjoint (P ∪ {I}) R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    have hxR' := Finset.mem_sdiff.mp hxR
    rcases Finset.mem_union.mp hx with hxP | hxI
    · exact hxR'.2 hxP
    · rw [Finset.mem_singleton.mp hxI] at hxR'
      exact (Finset.mem_erase.mp hxR'.1).1 rfl
  have hunion : (P ∪ {I}) ∪ R = ℐ := by
    ext x
    simp only [R, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ((hx | rfl) | ⟨⟨_, hx⟩, _⟩)
      · exact hP_sub hx
      · exact hI
      · exact hx
    · intro hx
      by_cases hxI : x = I
      · exact Or.inl (Or.inr hxI)
      · by_cases hxP : x ∈ P
        · exact Or.inl (Or.inl hxP)
        · exact Or.inr ⟨⟨hxI, hx⟩, hxP⟩
  have hcard_eq : P.card + 1 + R.card = ℐ.card := by
    have h1 := Finset.card_union_of_disjoint hdisj₂
    have h2 := Finset.card_union_of_disjoint hdisj₁
    rw [hunion] at h1
    rw [h2, Finset.card_singleton] at h1
    omega
  let eP : Fin P.card ≃ P := Fintype.equivOfCardEq (by simp)
  let eR : Fin R.card ≃ R := Fintype.equivOfCardEq (by simp)
  let toI : Fin ℐ.card → ℐ := fun i =>
    if h1 : i.val < P.card then
      ⟨(eP ⟨i.val, h1⟩ : RealInterval), hP_sub (eP ⟨i.val, h1⟩).2⟩
    else if h2 : i.val = P.card then
      ⟨I, hI⟩
    else
      ⟨(eR ⟨i.val - (P.card + 1), by omega⟩ : RealInterval),
        (Finset.erase_subset I ℐ) (Finset.sdiff_subset (eR ⟨i.val - (P.card + 1), by omega⟩).2)⟩
  have htoI_inj : Function.Injective toI := by
    intro i j hij
    by_cases hi1 : i.val < P.card <;> by_cases hj1 : j.val < P.card
    · simp only [toI, hi1, hj1, ↓reduceDIte, Subtype.mk.injEq] at hij
      have hval := congrArg Fin.val (eP.injective (Subtype.ext hij))
      exact Fin.ext hval
    · by_cases hj2 : j.val = P.card
      · simp only [toI, hi1, hj2, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
        exact absurd (hij ▸ (eP ⟨i.val, hi1⟩).2) hI_not_P
      · simp only [toI, hi1, hj1, hj2, ↓reduceDIte, Subtype.mk.injEq] at hij
        have hmemR := (eR ⟨j.val - (P.card + 1), by omega⟩).2
        rw [← hij] at hmemR
        exact absurd (eP ⟨i.val, hi1⟩).2 (Finset.mem_sdiff.mp hmemR).2
    · by_cases hi2 : i.val = P.card
      · simp only [toI, hi2, hj1, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
        exact absurd (hij.symm ▸ (eP ⟨j.val, hj1⟩).2) hI_not_P
      · simp only [toI, hi1, hi2, hj1, ↓reduceDIte, Subtype.mk.injEq] at hij
        have hmemR := (eR ⟨i.val - (P.card + 1), by omega⟩).2
        rw [hij] at hmemR
        exact absurd (eP ⟨j.val, hj1⟩).2 (Finset.mem_sdiff.mp hmemR).2
    · by_cases hi2 : i.val = P.card <;> by_cases hj2 : j.val = P.card
      · exact Fin.ext (hi2.trans hj2.symm)
      · simp only [toI, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
        have hmemR := (eR ⟨j.val - (P.card + 1), by omega⟩).2
        rw [← hij] at hmemR
        exact absurd rfl (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemR).1).1
      · simp only [toI, hi1, hi2, hj2, lt_irrefl, ↓reduceDIte, Subtype.mk.injEq] at hij
        have hmemR := (eR ⟨i.val - (P.card + 1), by omega⟩).2
        rw [hij] at hmemR
        exact absurd rfl (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemR).1).1
      · simp only [toI, hi1, hi2, hj1, hj2, ↓reduceDIte, Subtype.mk.injEq] at hij
        have hval := congrArg Fin.val (eR.injective (Subtype.ext hij))
        dsimp only at hval
        exact Fin.ext (by omega)
  have htoI_bij : Function.Bijective toI := by
    refine (Fintype.bijective_iff_injective_and_card toI).mpr ⟨htoI_inj, ?_⟩
    simp
  let σ : Ordering ℐ := Equiv.ofBijective toI htoI_bij
  let k : Fin ℐ.card := ⟨P.card, by omega⟩
  refine ⟨σ, k, ?_, ?_⟩
  · simp [σ, toI, k]
  · ext J
    rw [mem_beforeSet]
    constructor
    · rintro ⟨i, hik, rfl⟩
      have hi : i.val < P.card := hik
      simp only [σ, Equiv.ofBijective_apply, toI, hi, ↓reduceDIte]
      exact (eP ⟨i.val, hi⟩).2
    · intro hJ
      let a : Fin P.card := eP.symm ⟨J, hJ⟩
      refine ⟨⟨a.val, by omega⟩, a.isLt, ?_⟩
      simp [σ, toI, a]

/-- Characterization of `exposedParts ℐ`: a non-empty set `E` is an exposed part iff it is of
the form `I \ C(P)` for some `I ∈ ℐ` and `P ⊆ ℐ` with `I ∉ P`. -/
theorem mem_exposedParts_iff {ℐ : Finset RealInterval} {E : Set ℝ} :
    E ∈ exposedParts ℐ ↔
      E.Nonempty ∧ ∃ I ∈ ℐ, ∃ P ⊆ ℐ, I ∉ P ∧ I.toSet \ coveredArea P = E := by
  constructor
  · rintro ⟨hne, σ, k, rfl⟩
    exact ⟨hne, (σ k : RealInterval), (σ k).2, beforeSet σ k, beforeSet_subset σ k,
      self_notMem_beforeSet σ k, rfl⟩
  · rintro ⟨hne, I, hI, P, hP_sub, hI_not_P, rfl⟩
    obtain ⟨σ, k, hσk, hbef⟩ := exists_ordering_beforeSet hI hP_sub hI_not_P
    refine ⟨hne, σ, k, ?_⟩
    simp only [exposedPart, hσk, hbef]

end Papers.arxiv_2604_24237
