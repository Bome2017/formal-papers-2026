module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Chang Liu, "Bourbaki--Zorn Normal Forms
   for Maximality Arguments", arXiv:2605.08274, https://arxiv.org/abs/2605.08274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.WellFoundedSet

/-!
# Preliminaries for Bourbaki--Zorn Normal Forms

This module formalizes the order-theoretic preliminaries from Section 2 (Preliminaries) of
You-Chang Liu's preprint *Bourbaki--Zorn Normal Forms for Maximality Arguments*
(`arXiv:2605.08274`).

## Main declarations

* `IsWellOrdered`: predicate expressing that a subset of a partially ordered set is totally
  ordered by the induced order and every nonempty subset has a least element, together with
  equivalences to `IsChain (· ≤ ·) Y ∧ Y.IsWF` and `IsWellOrder Y (· < ·)`.
* `initSeg` and `weakInitSeg`: strict and weak initial segments of a subset determined by an
  element.
* `IsInitialSegOf` and `IsProperInitialSegOf`: initial-segment and proper initial-segment
  relations between well-ordered subsets.
* `IsSuccIn` and `succIn`: immediate successor relation and guarded successor operator in a
  well-ordered subset.
* `IsSuccElem` and `IsLimitElem`: successor and limit elements of a subset.

## Source correspondence

Corresponds to Section 2 (*Preliminaries*) of `Bourbaki--Zorn_Normal_Forms.tex`:
definitions of well-ordered subsets, initial segments, proper initial segments, successors,
successor/limit elements, and least upper bounds (`IsLUB` from Mathlib).
-/

@[expose] public section

namespace Papers.arxiv_2605_08274

section PartialOrder

variable {X : Type*} [PartialOrder X]

/-- A subset `Y` of a poset `X` is well-ordered if the induced order on `Y` is total and every
nonempty subset of `Y` has a least element. -/
def IsWellOrdered (Y : Set X) : Prop :=
  IsChain (· ≤ ·) Y ∧ ∀ A ⊆ Y, A.Nonempty → ∃ m, IsLeast A m

lemma isWellOrdered_def (Y : Set X) :
    IsWellOrdered Y ↔ IsChain (· ≤ ·) Y ∧ ∀ A ⊆ Y, A.Nonempty → ∃ m, IsLeast A m :=
  Iff.rfl

lemma IsWellOrdered.mk {Y : Set X} (hc : IsChain (· ≤ ·) Y)
    (hmin : ∀ A ⊆ Y, A.Nonempty → ∃ m, IsLeast A m) : IsWellOrdered Y :=
  ⟨hc, hmin⟩

/-- A subset is well-ordered iff it is a chain and well-founded with respect to `<`. -/
theorem isWellOrdered_iff_isChain_and_isWF (Y : Set X) :
    IsWellOrdered Y ↔ IsChain (· ≤ ·) Y ∧ Y.IsWF := by
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨hc, ?_⟩
    rw [Set.isWF_iff_no_descending_seq]
    intro f hdec hf
    have hsub : Set.range f ⊆ Y := Set.range_subset_iff.2 hf
    obtain ⟨m, hm⟩ := hmin (Set.range f) hsub ⟨f 0, ⟨0, rfl⟩⟩
    obtain ⟨n, rfl⟩ := hm.1
    have hlt : f (n + 1) < f n := hdec (Nat.lt_succ_self n)
    have hle : f n ≤ f (n + 1) := hm.2 ⟨n + 1, rfl⟩
    exact not_lt_of_ge hle hlt
  · rintro ⟨hc, hwf⟩
    refine ⟨hc, fun A hAY hAne ↦ ?_⟩
    have hAwf : A.IsWF := hwf.mono hAY
    refine ⟨hAwf.min hAne, hAwf.min_mem hAne, fun x hx ↦ ?_⟩
    have hxY : x ∈ Y := hAY hx
    have hmY : hAwf.min hAne ∈ Y := hAY (hAwf.min_mem hAne)
    exact hc.le_of_not_gt hxY hmY (hAwf.not_lt_min hAne hx)

/-- A subset `Y` is well-ordered iff the restricted strict order `(· < ·)` on `↥Y` is a well-order.
-/
theorem isWellOrdered_iff_isWellOrder (Y : Set X) :
    IsWellOrdered Y ↔ IsWellOrder Y (· < ·) := by
  rw [isWellOrdered_iff_isChain_and_isWF]
  constructor
  · rintro ⟨hc, hwf⟩
    refine
      { trichotomous := fun a b hab hba ↦ ?_
        wf := hwf }
    rcases hc.total a.2 b.2 with hle | hle
    · exact Subtype.ext (hle.eq_of_not_lt hab)
    · exact Subtype.ext (hle.eq_of_not_lt hba).symm
  · intro hwo
    refine ⟨fun a ha b hb _ ↦ ?_, hwo.wf⟩
    rcases trichotomous_of (· < ·) (⟨a, ha⟩ : Y) ⟨b, hb⟩ with hlt | heq | hgt
    · exact Or.inl (le_of_lt hlt)
    · exact Or.inl (le_of_eq (congrArg Subtype.val heq))
    · exact Or.inr (le_of_lt hgt)

lemma IsWellOrdered.isChain {Y : Set X} (hY : IsWellOrdered Y) : IsChain (· ≤ ·) Y :=
  hY.1

lemma IsWellOrdered.isWF {Y : Set X} (hY : IsWellOrdered Y) : Y.IsWF :=
  ((isWellOrdered_iff_isChain_and_isWF Y).1 hY).2

lemma IsWellOrdered.exists_isLeast {Y : Set X} (hY : IsWellOrdered Y)
    {A : Set X} (hAY : A ⊆ Y) (hA : A.Nonempty) : ∃ m, IsLeast A m :=
  hY.2 A hAY hA

lemma IsWellOrdered.total {Y : Set X} (hY : IsWellOrdered Y)
    {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) : a ≤ b ∨ b ≤ a :=
  hY.1.total ha hb

lemma IsWellOrdered.subset {Y Z : Set X} (hZ : IsWellOrdered Z) (hYZ : Y ⊆ Z) :
    IsWellOrdered Y :=
  ⟨hZ.1.mono hYZ, fun A hAY hA ↦ hZ.2 A (hAY.trans hYZ) hA⟩

lemma isWellOrdered_empty : IsWellOrdered (∅ : Set X) :=
  ⟨IsChain.empty, fun _ hA ⟨_, hx⟩ ↦ (hA hx).elim⟩

lemma isWellOrdered_singleton (x : X) : IsWellOrdered ({x} : Set X) := by
  refine ⟨Set.subsingleton_singleton.isChain, fun A hA ⟨a, ha⟩ ↦ ?_⟩
  have hax : a = x := hA ha
  subst hax
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have hba : b = a := hA hb
  exact le_of_eq hba.symm

/-- Adjoining an element strictly above every member of a well-ordered set preserves
well-orderedness. -/
lemma isWellOrdered_insert_top {Y : Set X} (hY : IsWellOrdered Y) {t : X}
    (ht : ∀ y ∈ Y, y < t) : IsWellOrdered (insert t Y) := by
  refine ⟨?_, fun A hA ⟨a, ha⟩ ↦ ?_⟩
  · intro x hx y hy _
    rcases hx with rfl | hxY <;> rcases hy with rfl | hyY
    · exact Or.inl le_rfl
    · exact Or.inr (le_of_lt (ht y hyY))
    · exact Or.inl (le_of_lt (ht x hxY))
    · exact hY.1.total hxY hyY
  · by_cases hAY : (A ∩ Y).Nonempty
    · obtain ⟨m, hm⟩ := hY.exists_isLeast Set.inter_subset_right hAY
      refine ⟨m, hm.1.1, fun b hb ↦ ?_⟩
      rcases hA hb with rfl | hbY
      · exact le_of_lt (ht m hm.1.2)
      · exact hm.2 ⟨hb, hbY⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hAY
      have hat : a = t := by
        rcases hA ha with rfl | haY
        · rfl
        · exfalso
          have hmem : a ∈ (∅ : Set X) := hAY ▸ ⟨ha, haY⟩
          exact hmem
      subst hat
      refine ⟨a, ha, fun b hb ↦ ?_⟩
      rcases hA hb with rfl | hbY
      · exact le_rfl
      · exfalso
        have hmem : b ∈ (∅ : Set X) := hAY ▸ ⟨hb, hbY⟩
        exact hmem

/-- The strict initial segment `{z ∈ Y | z < y}` of `Y` determined by `y`. -/
def initSeg (Y : Set X) (y : X) : Set X :=
  {z ∈ Y | z < y}

@[simp, grind =]
lemma mem_initSeg_iff {Y : Set X} {y z : X} : z ∈ initSeg Y y ↔ z ∈ Y ∧ z < y :=
  Iff.rfl

lemma initSeg_subset (Y : Set X) (y : X) : initSeg Y y ⊆ Y :=
  fun _ hz ↦ hz.1

/-- The weak initial segment `{z ∈ Y | z ≤ y}` of `Y` determined by `y`. -/
def weakInitSeg (Y : Set X) (y : X) : Set X :=
  {z ∈ Y | z ≤ y}

@[simp, grind =]
lemma mem_weakInitSeg_iff {Y : Set X} {y z : X} : z ∈ weakInitSeg Y y ↔ z ∈ Y ∧ z ≤ y :=
  Iff.rfl

lemma weakInitSeg_subset (Y : Set X) (y : X) : weakInitSeg Y y ⊆ Y :=
  fun _ hz ↦ hz.1

lemma weakInitSeg_eq_insert_initSeg {Y : Set X} {y : X} (hy : y ∈ Y) :
    weakInitSeg Y y = insert y (initSeg Y y) := by
  ext z
  simp only [mem_weakInitSeg_iff, Set.mem_insert_iff, mem_initSeg_iff]
  constructor
  · rintro ⟨hzY, hzy⟩
    rcases eq_or_lt_of_le hzy with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hzY, hlt⟩
  · rintro (rfl | ⟨hzY, hlt⟩)
    · exact ⟨hy, le_rfl⟩
    · exact ⟨hzY, le_of_lt hlt⟩

/-- `A` is an initial segment of `B` if both are well-ordered, `A ⊆ B`, and `A` is downward
closed in `B`. -/
def IsInitialSegOf (A B : Set X) : Prop :=
  IsWellOrdered A ∧ IsWellOrdered B ∧ A ⊆ B ∧ ∀ a ∈ A, ∀ b ∈ B, b < a → b ∈ A

lemma isInitialSegOf_def (A B : Set X) :
    IsInitialSegOf A B ↔
      IsWellOrdered A ∧ IsWellOrdered B ∧ A ⊆ B ∧ ∀ a ∈ A, ∀ b ∈ B, b < a → b ∈ A :=
  Iff.rfl

lemma IsInitialSegOf.mk {A B : Set X} (hA : IsWellOrdered A) (hB : IsWellOrdered B)
    (hAB : A ⊆ B) (hdown : ∀ a ∈ A, ∀ b ∈ B, b < a → b ∈ A) : IsInitialSegOf A B :=
  ⟨hA, hB, hAB, hdown⟩

/-- `A` is a proper initial segment of `B` if `A` is an initial segment of `B` and `A ≠ B`. -/
def IsProperInitialSegOf (A B : Set X) : Prop :=
  IsInitialSegOf A B ∧ A ≠ B

lemma isProperInitialSegOf_def (A B : Set X) :
    IsProperInitialSegOf A B ↔ IsInitialSegOf A B ∧ A ≠ B :=
  Iff.rfl

lemma IsInitialSegOf.isProperInitialSegOf {A B : Set X}
    (hAB : IsInitialSegOf A B) (hne : A ≠ B) : IsProperInitialSegOf A B :=
  ⟨hAB, hne⟩

lemma IsProperInitialSegOf.isInitialSegOf {A B : Set X} (h : IsProperInitialSegOf A B) :
    IsInitialSegOf A B :=
  h.1

lemma IsProperInitialSegOf.ne {A B : Set X} (h : IsProperInitialSegOf A B) : A ≠ B :=
  h.2

lemma IsWellOrdered.isInitialSegOf_self {A : Set X} (hA : IsWellOrdered A) :
    IsInitialSegOf A A :=
  ⟨hA, hA, Set.Subset.rfl, fun _ _ _ hb _ ↦ hb⟩

lemma IsInitialSegOf.isWellOrdered_left {A B : Set X} (hAB : IsInitialSegOf A B) :
    IsWellOrdered A :=
  hAB.1

lemma IsInitialSegOf.isWellOrdered_right {A B : Set X} (hAB : IsInitialSegOf A B) :
    IsWellOrdered B :=
  hAB.2.1

lemma IsInitialSegOf.subset {A B : Set X} (hAB : IsInitialSegOf A B) : A ⊆ B :=
  hAB.2.2.1

lemma IsInitialSegOf.mem_of_lt {A B : Set X} (hAB : IsInitialSegOf A B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) (hba : b < a) : b ∈ A :=
  hAB.2.2.2 a ha b hb hba

lemma IsInitialSegOf.antisymm {A B : Set X} (hAB : IsInitialSegOf A B)
    (hBA : IsInitialSegOf B A) : A = B :=
  Set.Subset.antisymm hAB.2.2.1 hBA.2.2.1

lemma IsInitialSegOf.lt_of_mem_of_not_mem {A B : Set X} (hAB : IsInitialSegOf A B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) (hbA : b ∉ A) : a < b := by
  rcases hAB.2.1.total (hAB.2.2.1 ha) hb with hab | hba
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact (hbA ha).elim
    · exact hlt
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · exact (hbA ha).elim
    · exact (hbA (hAB.2.2.2 a ha b hb hlt)).elim

lemma IsInitialSegOf.initSeg_eq {A B : Set X} (hAB : IsInitialSegOf A B)
    {y : X} (hy : y ∈ A) : initSeg A y = initSeg B y := by
  ext z
  simp only [mem_initSeg_iff]
  exact ⟨fun ⟨hzA, hzy⟩ ↦ ⟨hAB.2.2.1 hzA, hzy⟩,
    fun ⟨hzB, hzy⟩ ↦ ⟨hAB.2.2.2 y hy z hzB hzy, hzy⟩⟩

lemma IsInitialSegOf.weakInitSeg_eq {A B : Set X} (hAB : IsInitialSegOf A B)
    {y : X} (hy : y ∈ A) : weakInitSeg A y = weakInitSeg B y := by
  rw [weakInitSeg_eq_insert_initSeg hy, weakInitSeg_eq_insert_initSeg (hAB.2.2.1 hy),
    hAB.initSeg_eq hy]

lemma IsInitialSegOf.initSeg_min_sdiff_eq {V Y : Set X} (hVY : IsInitialSegOf V Y)
    {y : X} (hy : IsLeast (Y \ V) y) : initSeg Y y = V := by
  ext z
  simp only [mem_initSeg_iff]
  constructor
  · rintro ⟨hzY, hzy⟩
    by_contra hzV
    exact not_lt_of_ge (hy.2 ⟨hzY, hzV⟩) hzy
  · intro hzV
    exact ⟨hVY.subset hzV, hVY.lt_of_mem_of_not_mem hzV hy.1.1 hy.1.2⟩

/-- `s` is the immediate successor of `y` in `Y` if `s` is the least element of `{z ∈ Y | y < z}`.
-/
def IsSuccIn (Y : Set X) (y s : X) : Prop :=
  IsLeast {z ∈ Y | y < z} s

lemma isSuccIn_def (Y : Set X) (y s : X) :
    IsSuccIn Y y s ↔ IsLeast {z ∈ Y | y < z} s :=
  Iff.rfl

lemma IsSuccIn.mk {Y : Set X} {y s : X} (hs : s ∈ Y) (hys : y < s)
    (hle : ∀ z ∈ Y, y < z → s ≤ z) : IsSuccIn Y y s :=
  ⟨⟨hs, hys⟩, fun _ hz ↦ hle _ hz.1 hz.2⟩

lemma IsSuccIn.isLeast {Y : Set X} {y s : X} (h : IsSuccIn Y y s) :
    IsLeast {z ∈ Y | y < z} s :=
  h

lemma IsSuccIn.mem {Y : Set X} {y s : X} (h : IsSuccIn Y y s) : s ∈ Y :=
  h.1.1

lemma IsSuccIn.lt {Y : Set X} {y s : X} (h : IsSuccIn Y y s) : y < s :=
  h.1.2

lemma IsSuccIn.le_of_lt {Y : Set X} {y s z : X} (h : IsSuccIn Y y s)
    (hz : z ∈ Y) (hyz : y < z) : s ≤ z :=
  h.2 ⟨hz, hyz⟩

lemma IsSuccIn.unique {Y : Set X} {y s₁ s₂ : X}
    (h₁ : IsSuccIn Y y s₁) (h₂ : IsSuccIn Y y s₂) : s₁ = s₂ :=
  IsLeast.unique h₁ h₂

lemma IsWellOrdered.exists_isSuccIn {Y : Set X} (hY : IsWellOrdered Y)
    {y : X} (hy : y ∈ Y) (hnot : ¬ IsGreatest Y y) : ∃ s, IsSuccIn Y y s := by
  have hne : {z ∈ Y | y < z}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hnot
    refine ⟨hy, fun z hz ↦ ?_⟩
    by_contra hnz
    have hlt : y < z := hY.1.lt_of_not_ge hz hy hnz
    have hmem : z ∈ (∅ : Set X) := h ▸ ⟨hz, hlt⟩
    exact hmem
  exact hY.exists_isLeast (fun _ hz ↦ hz.1) hne

/-- In a well-ordered set `Y`, an element `y ∈ Y` has no immediate successor in `Y` iff `y` is
the greatest element of `Y`. -/
theorem IsWellOrdered.isGreatest_iff_not_exists_isSuccIn {Y : Set X} (hY : IsWellOrdered Y)
    {y : X} (hy : y ∈ Y) : IsGreatest Y y ↔ ¬ ∃ s, IsSuccIn Y y s :=
  ⟨fun hgy ⟨_, hs⟩ ↦ not_le_of_gt hs.lt (hgy.2 hs.mem),
    fun hno ↦ by_contra fun hnot ↦ hno (hY.exists_isSuccIn hy hnot)⟩

lemma IsSuccIn.weakInitSeg_eq {Y : Set X} (hY : IsWellOrdered Y)
    {y s : X} (hy : y ∈ Y) (hs : IsSuccIn Y y s) :
    weakInitSeg Y s = insert s (weakInitSeg Y y) := by
  ext z
  simp only [mem_weakInitSeg_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hzY, hzs⟩
    rcases eq_or_lt_of_le hzs with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ⟨hzY, ?_⟩
      by_contra hny
      have hyz : y < z := hY.total hy hzY |>.resolve_right (fun hzy ↦ hny hzy)
        |>.lt_of_ne (fun heq ↦ hny (le_of_eq heq.symm))
      exact not_lt_of_ge (hs.le_of_lt hzY hyz) hlt
  · rintro (rfl | ⟨hzY, hzy⟩)
    · exact ⟨hs.mem, le_rfl⟩
    · exact ⟨hzY, le_trans hzy hs.lt.le⟩

/-- The immediate successor of `y` in `Y`, defined via classical choice when `{z ∈ Y | y < z}`
has a least element and returning `y` otherwise. -/
noncomputable def succIn (Y : Set X) (y : X) : X := by
  classical
  exact if h : ∃ s, IsSuccIn Y y s then Classical.choose h else y

lemma isSuccIn_succIn {Y : Set X} (hY : IsWellOrdered Y)
    {y : X} (hy : y ∈ Y) (hnot : ¬ IsGreatest Y y) : IsSuccIn Y y (succIn Y y) := by
  classical
  have hex : ∃ s, IsSuccIn Y y s := hY.exists_isSuccIn hy hnot
  simpa [succIn, hex] using Classical.choose_spec hex

lemma succIn_eq_of_isSuccIn {Y : Set X} {y s : X} (h : IsSuccIn Y y s) :
    succIn Y y = s := by
  classical
  have hex : ∃ t, IsSuccIn Y y t := ⟨s, h⟩
  have hspec : IsSuccIn Y y (Classical.choose hex) := Classical.choose_spec hex
  simpa [succIn, hex] using hspec.unique h

/-- An element `y ∈ Y` is a successor element of `Y` if it is the immediate successor of some
`z ∈ Y`. -/
def IsSuccElem (Y : Set X) (y : X) : Prop :=
  y ∈ Y ∧ ∃ z ∈ Y, IsSuccIn Y z y

lemma isSuccElem_def (Y : Set X) (y : X) :
    IsSuccElem Y y ↔ y ∈ Y ∧ ∃ z ∈ Y, IsSuccIn Y z y :=
  Iff.rfl

lemma IsSuccElem.mk {Y : Set X} {y z : X} (hy : y ∈ Y) (hz : z ∈ Y) (h : IsSuccIn Y z y) :
    IsSuccElem Y y :=
  ⟨hy, z, hz, h⟩

lemma IsSuccElem.mem {Y : Set X} {y : X} (h : IsSuccElem Y y) : y ∈ Y :=
  h.1

lemma IsSuccElem.exists_pred {Y : Set X} {y : X} (h : IsSuccElem Y y) :
    ∃ z ∈ Y, IsSuccIn Y z y :=
  h.2

/-- An element `y ∈ Y` is a limit element of `Y` if it is neither the least element of `Y` nor a
successor element of `Y`. -/
def IsLimitElem (Y : Set X) (y : X) : Prop :=
  y ∈ Y ∧ ¬ IsLeast Y y ∧ ¬ IsSuccElem Y y

lemma isLimitElem_def (Y : Set X) (y : X) :
    IsLimitElem Y y ↔ y ∈ Y ∧ ¬ IsLeast Y y ∧ ¬ IsSuccElem Y y :=
  Iff.rfl

lemma IsLimitElem.mk {Y : Set X} {y : X} (hy : y ∈ Y) (hnotleast : ¬ IsLeast Y y)
    (hnotsucc : ¬ IsSuccElem Y y) : IsLimitElem Y y :=
  ⟨hy, hnotleast, hnotsucc⟩

lemma IsLimitElem.mem {Y : Set X} {y : X} (h : IsLimitElem Y y) : y ∈ Y :=
  h.1

lemma IsLimitElem.not_isLeast {Y : Set X} {y : X} (h : IsLimitElem Y y) : ¬ IsLeast Y y :=
  h.2.1

lemma IsLimitElem.not_isSuccElem {Y : Set X} {y : X} (h : IsLimitElem Y y) : ¬ IsSuccElem Y y :=
  h.2.2

end PartialOrder

end Papers.arxiv_2605_08274
