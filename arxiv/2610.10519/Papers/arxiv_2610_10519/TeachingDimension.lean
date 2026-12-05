module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2610_10519.Preliminaries

/-!
# Teaching Sets, Teaching Dimension, and Zero-One Loss ERM Collisions

This module formalizes teaching sets, the teaching dimension of a finite binary hypothesis class,
empirical risk minimization (ERM) under the zero-one classification loss, and the combinatorial
collision construction from `arXiv:2610.10519v1` showing that any zero-one loss ERM over a
hypothesis class of teaching dimension `τ` admits `N` distinct datasets of equal cardinality at most
`τ (τ + 2)` and a common deletion request `U` of cardinality at most `τ (τ + 1)` on which the ERM
outputs collide before deletion (`learn (S i) = learn (S j)`) and separate after deletion
(`learn (S i - U) = h i`).

## Main declarations

* `Papers.«arxiv-2610.10519».IsConsistentWith`: consistency of a binary hypothesis `h : X → Bool`
  with a
  labeled dataset `T : Multiset (X × Bool)`.
* `Papers.«arxiv-2610.10519».IsTeachingSet`: predicate that a labeled multiset `T` uniquely
  identifies
  `h ∈ H` among all hypotheses in `H : Finset (X → Bool)`.
* `Papers.«arxiv-2610.10519».HasTeachingDimensionAtMost`: predicate that every `h ∈ H` admits a
  teaching
  set of cardinality at most `τ`.
* `Papers.«arxiv-2610.10519».teachingDimension`: the exact teaching dimension
  `max_{h ∈ H} min_{T ∈ 𝓣(h)} |T|` of a finite hypothesis class `H : Finset (X → Bool)`.
* `Papers.«arxiv-2610.10519».exists_isTeachingSet_card_le_card_sub_one`: every hypothesis `h` in a
  finite
  hypothesis class `H` admits a teaching set of cardinality at most `H.card - 1`.
* `Papers.«arxiv-2610.10519».hasTeachingDimensionAtMost_teachingDimension`: every finite hypothesis
  class
  `H` satisfies `HasTeachingDimensionAtMost H (teachingDimension H)`.
* `Papers.«arxiv-2610.10519».empiricalMistakes`: number of zero-one classification mistakes made by
  `h` on
  a dataset `S : Multiset (X × Bool)`.
* `Papers.«arxiv-2610.10519».IsZeroOneERM` and `Papers.«arxiv-2610.10519».IsZeroOneERMAll`:
  empirical risk
  minimizers for the zero-one loss over `H`.
* `Papers.«arxiv-2610.10519».exists_teachingDimension_collision_datasets`: combinatorial collision
  engine
  constructing `N` equal-sized datasets `S i` and a common deletion request `U` with
  `U.card ≤ τ * (τ + 1)`, `(S i).card = n ≤ τ * (τ + 2)`, `learn (S i) = learn (S j)`, and
  `learn (S i - U) = h i` for every zero-one loss ERM `learn`.
* `Papers.«arxiv-2610.10519».teachingDimension_eq_finset`: equivalence between teaching
  multisets and duplicate-free teaching `Finset`s in the definition of `teachingDimension`.
* `Papers.«arxiv-2610.10519».IsTeachingSetOn`,
  `Papers.«arxiv-2610.10519».HasTeachingDimensionAtMostOn`,
  `Papers.«arxiv-2610.10519».IsZeroOneERMOn`, and
  `Papers.«arxiv-2610.10519».exists_teachingDimension_collision_datasets_on`: set-level teaching
  sets, finite-teaching-dimension predicate, zero-one ERM, and collision engine for arbitrary
  (possibly infinite) hypothesis classes `H : Set (X → Bool)`.
* `Papers.«arxiv-2610.10519».pointIndicatorClass` and
  `Papers.«arxiv-2610.10519».teachingDimension_pointIndicatorClass_fin_three`: concrete benchmark
  hypothesis class of point indicators on `Fin 3` with exact teaching dimension `1`.

## Source correspondence

* `def:teaching-dim` (Definition 5, Appendix B.3 `appendix_impossibility_proofs.tex` lines
  229–242): `Papers.«arxiv-2610.10519».IsConsistentWith`, `Papers.«arxiv-2610.10519».IsTeachingSet`,
  `Papers.«arxiv-2610.10519».HasTeachingDimensionAtMost`,
  `Papers.«arxiv-2610.10519».teachingDimension`,
  `Papers.«arxiv-2610.10519».teachingDimension_eq_finset`,
  `Papers.«arxiv-2610.10519».IsTeachingSetOn`,
  `Papers.«arxiv-2610.10519».HasTeachingDimensionAtMostOn`.
* `pp:teaching-dimension` (Proposition 3.2, Section 3 `section_impossibility.tex` lines 224–238 and
  Appendix B.3 `appendix_impossibility_proofs.tex` lines 244–253):
  `Papers.«arxiv-2610.10519».empiricalMistakes`, `Papers.«arxiv-2610.10519».IsZeroOneERM`,
  `Papers.«arxiv-2610.10519».IsZeroOneERMAll`,
  `Papers.«arxiv-2610.10519».exists_teachingDimension_collision_datasets`,
  `Papers.«arxiv-2610.10519».exists_teachingDimension_collision_datasets_exact`,
  `Papers.«arxiv-2610.10519».IsZeroOneERMOn`,
  `Papers.«arxiv-2610.10519».exists_teachingDimension_collision_datasets_on`.

## Formalization notes

None.
-/

public section

open InformationTheory

namespace Papers.arxiv_2610_10519

section Consistency

variable {X : Type*}

/-- A hypothesis `h : X → Bool` is consistent with a labeled dataset `T : Multiset (X × Bool)`
if `h x = y` for every labeled example `(x, y) ∈ T`. -/
def IsConsistentWith (h : X → Bool) (T : Multiset (X × Bool)) : Prop :=
  ∀ p ∈ T, h p.1 = p.2

theorem isConsistentWith_def (h : X → Bool) (T : Multiset (X × Bool)) :
    IsConsistentWith h T = (∀ p ∈ T, h p.1 = p.2) := by
  rfl

@[grind =]
theorem isConsistentWith_iff {h : X → Bool} {T : Multiset (X × Bool)} :
    IsConsistentWith h T ↔ ∀ p ∈ T, h p.1 = p.2 := by
  rfl

@[simp]
theorem isConsistentWith_zero (h : X → Bool) :
    IsConsistentWith h (0 : Multiset (X × Bool)) := by
  intro p hp
  simp at hp

@[simp]
theorem isConsistentWith_cons (h : X → Bool) (p : X × Bool) (T : Multiset (X × Bool)) :
    IsConsistentWith h (p ::ₘ T) ↔ h p.1 = p.2 ∧ IsConsistentWith h T := by
  simp only [IsConsistentWith, Multiset.mem_cons, forall_eq_or_imp]

@[simp]
theorem isConsistentWith_singleton (h : X → Bool) (p : X × Bool) :
    IsConsistentWith h ({p} : Multiset (X × Bool)) ↔ h p.1 = p.2 := by
  simp [IsConsistentWith]

@[simp]
theorem isConsistentWith_add (h : X → Bool) (T₁ T₂ : Multiset (X × Bool)) :
    IsConsistentWith h (T₁ + T₂) ↔ IsConsistentWith h T₁ ∧ IsConsistentWith h T₂ := by
  constructor
  · intro hT
    exact ⟨fun p hp ↦ hT p (Multiset.mem_add.mpr (Or.inl hp)),
      fun p hp ↦ hT p (Multiset.mem_add.mpr (Or.inr hp))⟩
  · rintro ⟨hT₁, hT₂⟩ p hp
    rcases Multiset.mem_add.mp hp with hp₁ | hp₂
    · exact hT₁ p hp₁
    · exact hT₂ p hp₂

@[simp]
theorem isConsistentWith_nsmul {h : X → Bool} {n : ℕ} {T : Multiset (X × Bool)} (hn : n ≠ 0) :
    IsConsistentWith h (n • T) ↔ IsConsistentWith h T := by
  simp [IsConsistentWith, Multiset.mem_nsmul, hn]

/-- Repeating a dataset `n` times preserves consistency of `h`. -/
theorem IsConsistentWith.nsmul {h : X → Bool} {T : Multiset (X × Bool)}
    (hT : IsConsistentWith h T) (n : ℕ) :
    IsConsistentWith h (n • T) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (isConsistentWith_nsmul hn).mpr hT

/-- Consistency is downward closed under multiset inclusion. -/
theorem IsConsistentWith.mono {h : X → Bool} {T₁ T₂ : Multiset (X × Bool)}
    (hle : T₁ ≤ T₂) (hT₂ : IsConsistentWith h T₂) :
    IsConsistentWith h T₁ :=
  fun p hp ↦ hT₂ p (Multiset.mem_of_le hle hp)

@[simp]
theorem isConsistentWith_dedup [DecidableEq X] (h : X → Bool) (T : Multiset (X × Bool)) :
    IsConsistentWith h T.dedup ↔ IsConsistentWith h T := by
  simp [IsConsistentWith, Multiset.mem_dedup]

end Consistency

section TeachingDimension

variable {X : Type*}

/-- A labeled dataset `T : Multiset (X × Bool)` is a teaching set (or teaching multiset) for a
hypothesis `h : X → Bool` with respect to a finite hypothesis class `H : Finset (X → Bool)` if
`h ∈ H`, `h` is consistent with `T`, and no other hypothesis `h' ∈ H` with `h' ≠ h` is consistent
with `T`. -/
def IsTeachingSet (H : Finset (X → Bool)) (h : X → Bool) (T : Multiset (X × Bool)) : Prop :=
  h ∈ H ∧ IsConsistentWith h T ∧ ∀ h' ∈ H, h' ≠ h → ¬ IsConsistentWith h' T

theorem isTeachingSet_def (H : Finset (X → Bool)) (h : X → Bool) (T : Multiset (X × Bool)) :
    IsTeachingSet H h T =
      (h ∈ H ∧ IsConsistentWith h T ∧ ∀ h' ∈ H, h' ≠ h → ¬ IsConsistentWith h' T) := by
  rfl

@[simp, grind =]
theorem isTeachingSet_iff {H : Finset (X → Bool)} {h : X → Bool} {T : Multiset (X × Bool)} :
    IsTeachingSet H h T ↔
      h ∈ H ∧ IsConsistentWith h T ∧ ∀ h' ∈ H, h' ≠ h → ¬ IsConsistentWith h' T := by
  rfl

/-- If `T` is a teaching set for `h` in `H`, then `h ∈ H`. -/
theorem IsTeachingSet.mem {H : Finset (X → Bool)} {h : X → Bool} {T : Multiset (X × Bool)}
    (hT : IsTeachingSet H h T) : h ∈ H :=
  hT.1

/-- If `T` is a teaching set for `h` in `H`, then `h` is consistent with `T`. -/
theorem IsTeachingSet.isConsistentWith {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) : IsConsistentWith h T :=
  hT.2.1

/-- If `T` is a teaching set for `h` in `H`, then no `h' ∈ H` with `h' ≠ h` is consistent with
`T`. -/
theorem IsTeachingSet.not_isConsistentWith {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) {h' : X → Bool}
    (hh' : h' ∈ H) (hne : h' ≠ h) : ¬ IsConsistentWith h' T :=
  hT.2.2 h' hh' hne

/-- Any hypothesis `h' ∈ H` that is consistent with a teaching set `T` for `h` must equal `h`. -/
theorem IsTeachingSet.eq_of_isConsistentWith {H : Finset (X → Bool)} {h h' : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) (hh' : h' ∈ H)
    (hcons : IsConsistentWith h' T) : h' = h := by
  by_contra hne
  exact hT.not_isConsistentWith hh' hne hcons

/-- Appending additional examples consistent with `h` to a teaching set for `h` yields a teaching
set for `h`. -/
theorem IsTeachingSet.add_of_isConsistentWith {H : Finset (X → Bool)} {h : X → Bool}
    {T T' : Multiset (X × Bool)} (hT : IsTeachingSet H h T) (hT' : IsConsistentWith h T') :
    IsTeachingSet H h (T + T') := by
  refine ⟨hT.mem, (isConsistentWith_add h T T').mpr ⟨hT.isConsistentWith, hT'⟩, ?_⟩
  intro h' hh' hne hcons
  exact hT.not_isConsistentWith hh' hne ((isConsistentWith_add h' T T').mp hcons).1

/-- Repeating a teaching set `n ≠ 0` times yields a teaching set for the same hypothesis. -/
theorem IsTeachingSet.nsmul {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) {n : ℕ} (hn : n ≠ 0) :
    IsTeachingSet H h (n • T) := by
  refine ⟨hT.mem, (isConsistentWith_nsmul hn).mpr hT.isConsistentWith, ?_⟩
  intro h' hh' hne hcons
  exact hT.not_isConsistentWith hh' hne ((isConsistentWith_nsmul hn).mp hcons)

/-- In any hypothesis class with at least two hypotheses, every teaching set is nonempty. -/
theorem IsTeachingSet.ne_zero_of_one_lt_card {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) (hH : 1 < H.card) :
    T ≠ 0 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hH
  rintro rfl
  rcases eq_or_ne a h with rfl | hah
  · exact hT.not_isConsistentWith hb hab.symm (isConsistentWith_zero b)
  · exact hT.not_isConsistentWith ha hah (isConsistentWith_zero a)

/-- In any hypothesis class with at least two hypotheses, every teaching set has cardinality at
least `1`. -/
theorem IsTeachingSet.one_le_card_of_one_lt_card {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) (hH : 1 < H.card) :
    1 ≤ T.card :=
  Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr (hT.ne_zero_of_one_lt_card hH))

/-- Any nonempty teaching set `T` of cardinality at most `τ` can be padded by duplicating an
element of `T` to obtain a teaching multiset `T'` of exact cardinality `τ` with `T ≤ T'`. -/
theorem IsTeachingSet.exists_card_eq {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} {τ : ℕ} (hT : IsTeachingSet H h T) (hne : T ≠ 0)
    (hcard : T.card ≤ τ) :
    ∃ T' : Multiset (X × Bool), IsTeachingSet H h T' ∧ T ≤ T' ∧ T'.card = τ := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  refine ⟨T + (τ - T.card) • ({p} : Multiset (X × Bool)), ?_, Multiset.le_add_right T _, ?_⟩
  · apply hT.add_of_isConsistentWith
    apply IsConsistentWith.nsmul
    rw [isConsistentWith_singleton]
    exact hT.isConsistentWith p hp
  · simp [Nat.add_sub_of_le hcard]

/-- Every hypothesis `h` in a finite hypothesis class `H : Finset (X → Bool)` admits a finite
teaching multiset `T` of exact cardinality `H.card - 1`, constructed by selecting one
distinguishing labeled example `(x, h x)` for each `h' ∈ H.erase h`. -/
theorem exists_isTeachingSet_card_eq_card_sub_one {H : Finset (X → Bool)} {h : X → Bool}
    (hh : h ∈ H) :
    ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card = H.card - 1 := by
  classical
  let f : {h' // h' ∈ H.erase h} → X × Bool := fun p ↦
    let hne : p.1 ≠ h := (Finset.mem_erase.mp p.2).1
    let x : X := (Function.ne_iff.mp hne).choose
    (x, h x)
  let T : Multiset (X × Bool) := (H.erase h).attach.val.map f
  refine ⟨T, ⟨hh, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hq
    rfl
  · intro h' hh' hne hcons
    have hmem : h' ∈ H.erase h := Finset.mem_erase.mpr ⟨hne, hh'⟩
    have hp : (⟨h', hmem⟩ : {g // g ∈ H.erase h}) ∈ (H.erase h).attach.val :=
      Finset.mem_attach _ _
    have hfp : f ⟨h', hmem⟩ ∈ T := Multiset.mem_map.mpr ⟨⟨h', hmem⟩, hp, rfl⟩
    have heq : h' (f ⟨h', hmem⟩).1 = (f ⟨h', hmem⟩).2 := hcons _ hfp
    exact (Function.ne_iff.mp hne).choose_spec heq
  · dsimp only [T]
    rw [Multiset.card_map]
    change (H.erase h).attach.card = H.card - 1
    rw [Finset.card_attach, Finset.card_erase_of_mem hh]

/-- Every hypothesis `h` in a finite hypothesis class `H : Finset (X → Bool)` admits a finite
teaching multiset `T` of cardinality at most `H.card - 1`. -/
theorem exists_isTeachingSet_card_le_card_sub_one {H : Finset (X → Bool)} {h : X → Bool}
    (hh : h ∈ H) :
    ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card ≤ H.card - 1 := by
  obtain ⟨T, hT, hcard⟩ := exists_isTeachingSet_card_eq_card_sub_one hh
  exact ⟨T, hT, hcard.le⟩

/-- Every hypothesis `h` in a finite hypothesis class `H : Finset (X → Bool)` admits a finite
teaching multiset. -/
theorem exists_isTeachingSet {H : Finset (X → Bool)} {h : X → Bool} (hh : h ∈ H) :
    ∃ T : Multiset (X × Bool), IsTeachingSet H h T := by
  obtain ⟨T, hT, -⟩ := exists_isTeachingSet_card_eq_card_sub_one hh
  exact ⟨T, hT⟩

/-- A finite hypothesis class `H : Finset (X → Bool)` has teaching dimension at most `τ` if every
hypothesis `h ∈ H` admits a teaching multiset `T` of cardinality at most `τ`. -/
def HasTeachingDimensionAtMost (H : Finset (X → Bool)) (τ : ℕ) : Prop :=
  ∀ h ∈ H, ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card ≤ τ

theorem hasTeachingDimensionAtMost_def (H : Finset (X → Bool)) (τ : ℕ) :
    HasTeachingDimensionAtMost H τ =
      (∀ h ∈ H, ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card ≤ τ) := by
  rfl

@[simp, grind =]
theorem hasTeachingDimensionAtMost_iff {H : Finset (X → Bool)} {τ : ℕ} :
    HasTeachingDimensionAtMost H τ ↔
      ∀ h ∈ H, ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card ≤ τ := by
  rfl

/-- `HasTeachingDimensionAtMost` is monotone in the upper bound `τ`. -/
theorem HasTeachingDimensionAtMost.mono {H : Finset (X → Bool)} {τ₁ τ₂ : ℕ}
    (hτ : HasTeachingDimensionAtMost H τ₁) (hle : τ₁ ≤ τ₂) :
    HasTeachingDimensionAtMost H τ₂ := by
  intro h hh
  obtain ⟨T, hT, hcard⟩ := hτ h hh
  exact ⟨T, hT, hcard.trans hle⟩

/-- Every finite hypothesis class `H` has teaching dimension at most `H.card - 1`. -/
theorem hasTeachingDimensionAtMost_card_sub_one (H : Finset (X → Bool)) :
    HasTeachingDimensionAtMost H (H.card - 1) :=
  fun _ hh ↦ exists_isTeachingSet_card_le_card_sub_one hh

/-- The teaching dimension of a finite hypothesis class `H : Finset (X → Bool)`, defined as the
maximum over `h ∈ H` of the minimum cardinality of a teaching multiset for `h` with respect to
`H`. -/
noncomputable def teachingDimension (H : Finset (X → Bool)) : ℕ :=
  H.sup (fun h ↦ sInf {k : ℕ | ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card = k})

theorem teachingDimension_def (H : Finset (X → Bool)) :
    teachingDimension H =
      H.sup (fun h ↦
        sInf {k : ℕ | ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card = k}) := by
  rfl

@[simp]
theorem teachingDimension_empty :
    teachingDimension (∅ : Finset (X → Bool)) = 0 := by
  simp [teachingDimension]

/-- Whenever every `h ∈ H` admits a finite teaching set, `H` satisfies
`HasTeachingDimensionAtMost H (teachingDimension H)`. -/
theorem hasTeachingDimensionAtMost_of_forall_exists {H : Finset (X → Bool)}
    (hH : ∀ h ∈ H, ∃ T : Multiset (X × Bool), IsTeachingSet H h T) :
    HasTeachingDimensionAtMost H (teachingDimension H) := by
  intro h hh
  obtain ⟨T₀, hT₀⟩ := hH h hh
  have hne : {k : ℕ | ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card = k}.Nonempty :=
    ⟨T₀.card, T₀, hT₀, rfl⟩
  obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hne
  refine ⟨T, hT, ?_⟩
  rw [hcard, teachingDimension]
  exact Finset.le_sup (f := fun g ↦
    sInf {k : ℕ | ∃ T : Multiset (X × Bool), IsTeachingSet H g T ∧ T.card = k}) hh

/-- Every finite hypothesis class `H : Finset (X → Bool)` unconditionally satisfies
`HasTeachingDimensionAtMost H (teachingDimension H)`. -/
theorem hasTeachingDimensionAtMost_teachingDimension (H : Finset (X → Bool)) :
    HasTeachingDimensionAtMost H (teachingDimension H) :=
  hasTeachingDimensionAtMost_of_forall_exists (fun _ hh ↦ exists_isTeachingSet hh)

/-- If `H` has teaching dimension at most `τ`, then `teachingDimension H ≤ τ`. -/
theorem teachingDimension_le_of_hasTeachingDimensionAtMost {H : Finset (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMost H τ) :
    teachingDimension H ≤ τ := by
  rw [teachingDimension]
  refine Finset.sup_le (fun h hh ↦ ?_)
  obtain ⟨T, hT, hcard⟩ := hτ h hh
  have hmem : T.card ∈ {k : ℕ | ∃ T' : Multiset (X × Bool), IsTeachingSet H h T' ∧ T'.card = k} :=
    ⟨T, hT, rfl⟩
  exact (Nat.sInf_le hmem).trans hcard

/-- A finite hypothesis class `H` has teaching dimension at most `τ` if and only if
`teachingDimension H ≤ τ`. -/
theorem hasTeachingDimensionAtMost_iff_teachingDimension_le {H : Finset (X → Bool)} {τ : ℕ} :
    HasTeachingDimensionAtMost H τ ↔ teachingDimension H ≤ τ :=
  ⟨teachingDimension_le_of_hasTeachingDimensionAtMost,
    fun hle ↦ (hasTeachingDimensionAtMost_teachingDimension H).mono hle⟩

/-- The teaching dimension of any finite hypothesis class `H` is at most `H.card - 1`. -/
theorem teachingDimension_le_card_sub_one (H : Finset (X → Bool)) :
    teachingDimension H ≤ H.card - 1 :=
  teachingDimension_le_of_hasTeachingDimensionAtMost (hasTeachingDimensionAtMost_card_sub_one H)

/-- If `H` contains at least two hypotheses and has teaching dimension at most `τ`, then `1 ≤ τ`. -/
theorem HasTeachingDimensionAtMost.one_le_of_one_lt_card {H : Finset (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMost H τ) (hH : 1 < H.card) :
    1 ≤ τ := by
  obtain ⟨h, hh⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans hH)
  obtain ⟨T, hT, hcard⟩ := hτ h hh
  exact (hT.one_le_card_of_one_lt_card hH).trans hcard

/-- If `H` contains at least two hypotheses, then `1 ≤ teachingDimension H`. -/
theorem one_le_teachingDimension_of_one_lt_card {H : Finset (X → Bool)} (hH : 1 < H.card) :
    1 ≤ teachingDimension H :=
  (hasTeachingDimensionAtMost_teachingDimension H).one_le_of_one_lt_card hH

/-- In a hypothesis class `H` with `1 < H.card` and teaching dimension at most `τ`, every `h ∈ H`
admits a padded teaching multiset of exact cardinality `τ`. -/
theorem HasTeachingDimensionAtMost.exists_isTeachingSet_card_eq {H : Finset (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMost H τ) (hH : 1 < H.card) {h : X → Bool} (hh : h ∈ H) :
    ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card = τ := by
  obtain ⟨T₀, hT₀, hcard₀⟩ := hτ h hh
  obtain ⟨T, hT, -, hcard⟩ := hT₀.exists_card_eq (hT₀.ne_zero_of_one_lt_card hH) hcard₀
  exact ⟨T, hT, hcard⟩

/-- Deduplicating a teaching multiset preserves the teaching-set property. -/
theorem isTeachingSet_dedup [DecidableEq X] {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} :
    IsTeachingSet H h T.dedup ↔ IsTeachingSet H h T := by
  simp [IsTeachingSet]

/-- The teaching dimension of a finite hypothesis class `H : Finset (X → Bool)` defined over
teaching multisets equals the teaching dimension defined over duplicate-free teaching sets
`T : Finset (X × Bool)`. -/
theorem teachingDimension_eq_finset (H : Finset (X → Bool)) :
    teachingDimension H =
      H.sup (fun h ↦
        sInf {k : ℕ | ∃ T : Finset (X × Bool), IsTeachingSet H h T.val ∧ T.card = k}) := by
  classical
  rw [teachingDimension_def]
  refine Finset.sup_congr rfl (fun h hh ↦ ?_)
  let S₁ : Set ℕ := {k : ℕ | ∃ T : Multiset (X × Bool), IsTeachingSet H h T ∧ T.card = k}
  let S₂ : Set ℕ := {k : ℕ | ∃ T : Finset (X × Bool), IsTeachingSet H h T.val ∧ T.card = k}
  change sInf S₁ = sInf S₂
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨T, hT⟩ := exists_isTeachingSet hh
    exact ⟨T.card, T, hT, rfl⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨T, hT⟩ := exists_isTeachingSet hh
    refine ⟨T.toFinset.card, T.toFinset, ?_, rfl⟩
    rw [Multiset.toFinset_val]
    exact isTeachingSet_dedup.mpr hT
  apply le_antisymm
  · obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hS₂_ne
    have hmem : sInf S₂ ∈ S₁ := ⟨T.val, hT, by rw [Finset.card_val]; exact hcard⟩
    exact Nat.sInf_le hmem
  · obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hS₁_ne
    have hT' : IsTeachingSet H h T.toFinset.val := by
      rw [Multiset.toFinset_val]
      exact isTeachingSet_dedup.mpr hT
    have hmem : T.toFinset.card ∈ S₂ := ⟨T.toFinset, hT', rfl⟩
    exact (Nat.sInf_le hmem).trans ((Multiset.toFinset_card_le T).trans hcard.le)

end TeachingDimension

section EmpiricalRiskMinimization

variable {X : Type*}

/-- The number of classification mistakes made by a hypothesis `h : X → Bool` on a labeled
dataset `S : Multiset (X × Bool)` under the zero-one loss. -/
def empiricalMistakes (h : X → Bool) (S : Multiset (X × Bool)) : ℕ :=
  (S.filter (fun p ↦ h p.1 ≠ p.2)).card

theorem empiricalMistakes_def (h : X → Bool) (S : Multiset (X × Bool)) :
    empiricalMistakes h S = (S.filter (fun p ↦ h p.1 ≠ p.2)).card := by
  rfl

@[simp]
theorem empiricalMistakes_zero (h : X → Bool) :
    empiricalMistakes h (0 : Multiset (X × Bool)) = 0 := by
  simp [empiricalMistakes]

@[simp]
theorem empiricalMistakes_cons (h : X → Bool) (p : X × Bool) (S : Multiset (X × Bool)) :
    empiricalMistakes h (p ::ₘ S) =
      (if h p.1 ≠ p.2 then 1 else 0) + empiricalMistakes h S := by
  simp only [empiricalMistakes, Multiset.filter_cons, Multiset.card_add]
  split_ifs <;> simp

@[simp]
theorem empiricalMistakes_singleton (h : X → Bool) (p : X × Bool) :
    empiricalMistakes h ({p} : Multiset (X × Bool)) = if h p.1 ≠ p.2 then 1 else 0 := by
  rw [← Multiset.cons_zero, empiricalMistakes_cons, empiricalMistakes_zero, Nat.add_zero]

@[simp]
theorem empiricalMistakes_add (h : X → Bool) (S₁ S₂ : Multiset (X × Bool)) :
    empiricalMistakes h (S₁ + S₂) = empiricalMistakes h S₁ + empiricalMistakes h S₂ := by
  simp [empiricalMistakes]

@[simp]
theorem empiricalMistakes_nsmul (h : X → Bool) (n : ℕ) (S : Multiset (X × Bool)) :
    empiricalMistakes h (n • S) = n * empiricalMistakes h S := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, empiricalMistakes_add, ih, Nat.succ_mul, Nat.add_comm]

@[simp]
theorem empiricalMistakes_eq_zero_iff {h : X → Bool} {S : Multiset (X × Bool)} :
    empiricalMistakes h S = 0 ↔ IsConsistentWith h S := by
  simp [empiricalMistakes, IsConsistentWith, Multiset.filter_eq_nil]

/-- If `h` is consistent with `S`, then `h` makes zero empirical mistakes on `S`. -/
theorem IsConsistentWith.empiricalMistakes_eq_zero {h : X → Bool} {S : Multiset (X × Bool)}
    (hS : IsConsistentWith h S) :
    empiricalMistakes h S = 0 :=
  empiricalMistakes_eq_zero_iff.mpr hS

/-- The number of empirical mistakes on `S` is at most `S.card`. -/
theorem empiricalMistakes_le_card (h : X → Bool) (S : Multiset (X × Bool)) :
    empiricalMistakes h S ≤ S.card :=
  Multiset.card_le_card (Multiset.filter_le _ S)

/-- If `h` is not consistent with `S`, then `h` makes at least one mistake on `S`. -/
theorem one_le_empiricalMistakes_of_not_isConsistentWith {h : X → Bool}
    {S : Multiset (X × Bool)} (hS : ¬ IsConsistentWith h S) :
    1 ≤ empiricalMistakes h S :=
  Nat.one_le_iff_ne_zero.mpr (empiricalMistakes_eq_zero_iff.not.mpr hS)

/-- On a teaching set `T` for `h` in `H`, `h` makes zero empirical mistakes. -/
theorem IsTeachingSet.empiricalMistakes_eq_zero {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) :
    empiricalMistakes h T = 0 :=
  hT.isConsistentWith.empiricalMistakes_eq_zero

/-- On a teaching set `T` for `h` in `H`, every other hypothesis `h' ∈ H` with `h' ≠ h` makes at
least one empirical mistake. -/
theorem IsTeachingSet.one_le_empiricalMistakes {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSet H h T) {h' : X → Bool}
    (hh' : h' ∈ H) (hne : h' ≠ h) :
    1 ≤ empiricalMistakes h' T :=
  one_le_empiricalMistakes_of_not_isConsistentWith (hT.not_isConsistentWith hh' hne)

/-- A learning rule `learn : Multiset (X × Bool) → (X → Bool)` is a zero-one loss empirical risk
minimizer (ERM) over `H : Finset (X → Bool)` on nonempty datasets if for every nonempty dataset
`S ≠ 0`, `learn S ∈ H` and `learn S` minimizes `empiricalMistakes · S` over `H`. -/
def IsZeroOneERM (H : Finset (X → Bool)) (learn : Multiset (X × Bool) → (X → Bool)) : Prop :=
  ∀ S : Multiset (X × Bool), S ≠ 0 →
    learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S

theorem isZeroOneERM_def (H : Finset (X → Bool))
    (learn : Multiset (X × Bool) → (X → Bool)) :
    IsZeroOneERM H learn =
      (∀ S : Multiset (X × Bool), S ≠ 0 →
        learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S) := by
  rfl

@[simp, grind =]
theorem isZeroOneERM_iff {H : Finset (X → Bool)}
    {learn : Multiset (X × Bool) → (X → Bool)} :
    IsZeroOneERM H learn ↔
      ∀ S : Multiset (X × Bool), S ≠ 0 →
        learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S := by
  rfl

/-- A learning rule `learn : Multiset (X × Bool) → (X → Bool)` is an unrestricted zero-one loss
empirical risk minimizer (ERM) over `H : Finset (X → Bool)` if for every dataset `S` (including
`0`), `learn S ∈ H` and `learn S` minimizes `empiricalMistakes · S` over `H`. -/
def IsZeroOneERMAll (H : Finset (X → Bool)) (learn : Multiset (X × Bool) → (X → Bool)) : Prop :=
  ∀ S : Multiset (X × Bool),
    learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S

theorem isZeroOneERMAll_def (H : Finset (X → Bool))
    (learn : Multiset (X × Bool) → (X → Bool)) :
    IsZeroOneERMAll H learn =
      (∀ S : Multiset (X × Bool),
        learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S) := by
  rfl

@[simp, grind =]
theorem isZeroOneERMAll_iff {H : Finset (X → Bool)}
    {learn : Multiset (X × Bool) → (X → Bool)} :
    IsZeroOneERMAll H learn ↔
      ∀ S : Multiset (X × Bool),
        learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S := by
  rfl

/-- Any unrestricted zero-one loss ERM is a zero-one loss ERM on nonempty datasets. -/
theorem IsZeroOneERMAll.isZeroOneERM {H : Finset (X → Bool)}
    {learn : Multiset (X × Bool) → (X → Bool)} (hlearn : IsZeroOneERMAll H learn) :
    IsZeroOneERM H learn :=
  fun S _ ↦ hlearn S

/-- On a nonempty teaching set `T` for `h ∈ H`, any zero-one loss ERM `learn` outputs `h`. -/
theorem IsTeachingSet.learn_eq_of_isZeroOneERM {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} {learn : Multiset (X × Bool) → (X → Bool)}
    (hT : IsTeachingSet H h T) (hlearn : IsZeroOneERM H learn) (hne : T ≠ 0) :
    learn T = h := by
  obtain ⟨hmem, hmin⟩ := hlearn T hne
  have hzero : empiricalMistakes (learn T) T = 0 :=
    Nat.eq_zero_of_le_zero ((hmin h hT.mem).trans hT.empiricalMistakes_eq_zero.le)
  exact hT.eq_of_isConsistentWith hmem (empiricalMistakes_eq_zero_iff.mp hzero)

/-- On any teaching set `T` for `h ∈ H`, any unrestricted zero-one loss ERM `learn` outputs `h`. -/
theorem IsTeachingSet.learn_eq_of_isZeroOneERMAll {H : Finset (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} {learn : Multiset (X × Bool) → (X → Bool)}
    (hT : IsTeachingSet H h T) (hlearn : IsZeroOneERMAll H learn) :
    learn T = h := by
  obtain ⟨hmem, hmin⟩ := hlearn T
  have hzero : empiricalMistakes (learn T) T = 0 :=
    Nat.eq_zero_of_le_zero ((hmin h hT.mem).trans hT.empiricalMistakes_eq_zero.le)
  exact hT.eq_of_isConsistentWith hmem (empiricalMistakes_eq_zero_iff.mp hzero)

/-- If a hypothesis `h₀ ∈ H` makes strictly fewer mistakes on a nonempty dataset `S` than every
other hypothesis `h' ∈ H` with `h' ≠ h₀`, then any zero-one loss ERM `learn` outputs
`learn S = h₀`. -/
theorem IsZeroOneERM.learn_eq_of_strict_min {H : Finset (X → Bool)}
    {learn : Multiset (X × Bool) → (X → Bool)} (hlearn : IsZeroOneERM H learn)
    {S : Multiset (X × Bool)} (hS : S ≠ 0) {h₀ : X → Bool} (hh₀ : h₀ ∈ H)
    (hstrict : ∀ h' ∈ H, h' ≠ h₀ → empiricalMistakes h₀ S < empiricalMistakes h' S) :
    learn S = h₀ := by
  obtain ⟨hmem, hmin⟩ := hlearn S hS
  by_contra hne
  exact (hmin h₀ hh₀).not_gt (hstrict (learn S) hmem hne)

end EmpiricalRiskMinimization

section CollisionEngine

variable {X : Type*}

/-- **Combinatorial collision construction for teaching dimension**
(`pp:teaching-dimension`, Proposition 3.2 in `arXiv:2610.10519v1`).
Given `N > 1` distinct hypotheses `h : Fin N → (X → Bool)` in a finite hypothesis class
`H : Finset (X → Bool)` with teaching dimension at most `τ`, there exist a common dataset size
`n : ℕ`, `N` datasets `S : Fin N → Multiset (X × Bool)`, and a common deletion request
`U : Multiset (X × Bool)` such that:
1. `U.card ≤ τ * (τ + 1)` and `n ≤ τ * (τ + 2)`,
2. for every `i : Fin N`, `(S i).card = n`, `U ≤ S i`, `S i ≠ 0`, and
   `retainedDataset (S i) U ≠ 0`,
3. for every zero-one loss ERM `learn` (`IsZeroOneERM H learn`), `learn (S i) = h ⟨0, _⟩` for all
   `i` (in particular `learn (S i) = learn (S j)` for all `i, j`), while
   `learn (retainedDataset (S i) U) = h i` for all `i`. -/
theorem exists_teachingDimension_collision_datasets {N : ℕ} (hN : 1 < N)
    {H : Finset (X → Bool)} {τ : ℕ} (hτ : HasTeachingDimensionAtMost H τ)
    {h : Fin N → (X → Bool)} (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ τ * (τ + 1) ∧
      n ≤ τ * (τ + 2) ∧
      (∀ i : Fin N, (S i).card = n) ∧
      (∀ i : Fin N, U ≤ S i) ∧
      (∀ i : Fin N, S i ≠ 0) ∧
      (∀ i : Fin N, retainedDataset (S i) U ≠ 0) ∧
      ∀ learn : Multiset (X × Bool) → (X → Bool), IsZeroOneERM H learn →
        (∀ i : Fin N, learn (S i) = h ⟨0, Nat.zero_lt_one.trans hN⟩) ∧
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) := by
  have hH_card : 1 < H.card := by
    have hle : N ≤ H.card := by
      calc
        N = (Finset.univ : Finset (Fin N)).card := by simp
        _ ≤ H.card :=
          Finset.card_le_card_of_injOn h (fun i _ ↦ hmem i) (fun _ _ _ _ hij ↦ hinj hij)
    exact hN.trans_le hle
  have hτ_pos : 1 ≤ τ := hτ.one_le_of_one_lt_card hH_card
  let i₀ : Fin N := ⟨0, Nat.zero_lt_one.trans hN⟩
  have h_ex : ∀ i : Fin N, ∃ R : Multiset (X × Bool), IsTeachingSet H (h i) R ∧ R.card = τ :=
    fun i ↦ hτ.exists_isTeachingSet_card_eq hH_card (hmem i)
  choose R hR_teach hR_card using h_ex
  let T₀ : Multiset (X × Bool) := R i₀
  let U : Multiset (X × Bool) := (τ + 1) • T₀
  let S : Fin N → Multiset (X × Bool) := fun i ↦ R i + U
  have hU_card : U.card = (τ + 1) * τ := by
    simp [U, T₀, hR_card i₀]
  have hR_ne : ∀ i : Fin N, R i ≠ 0 :=
    fun i ↦ (hR_teach i).ne_zero_of_one_lt_card hH_card
  refine ⟨τ + U.card, S, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_card, Nat.mul_comm]
  · rw [hU_card]
    have h12 : 1 + (τ + 1) = τ + 2 := by omega
    have h_eq : τ + (τ + 1) * τ = τ * (τ + 2) := by
      calc
        τ + (τ + 1) * τ = 1 * τ + (τ + 1) * τ := by rw [Nat.one_mul]
        _ = (1 + (τ + 1)) * τ := (Nat.add_mul 1 (τ + 1) τ).symm
        _ = (τ + 2) * τ := by rw [h12]
        _ = τ * (τ + 2) := Nat.mul_comm (τ + 2) τ
    exact h_eq.le
  · intro i
    simp [S, hR_card i]
  · intro i
    exact Multiset.le_add_left U (R i)
  · intro i hSi
    have : (S i).card = 0 := by simp [hSi]
    rw [
      show (S i).card = τ + U.card by simp [S, hR_card i]
    ] at this
    omega
  · intro i
    rw [show retainedDataset (S i) U = R i from retainedDataset_add_right (R i) U]
    exact hR_ne i
  · intro learn hlearn
    have hSi_ne : ∀ i : Fin N, S i ≠ 0 := by
      intro i hSi
      have : (S i).card = 0 := by simp [hSi]
      rw [show (S i).card = τ + U.card by simp [S, hR_card i]] at this
      omega
    have h_learn_Si : ∀ i : Fin N, learn (S i) = h i₀ := by
      intro i
      apply hlearn.learn_eq_of_strict_min (hSi_ne i) (hmem i₀)
      intro h' hh' hne
      have h_mist_i₀ : empiricalMistakes (h i₀) (S i) ≤ τ := by
        rw [
          show S i = R i + U from rfl,
          empiricalMistakes_add,
          show U = (τ + 1) • T₀ from rfl,
          empiricalMistakes_nsmul,
          (hR_teach i₀).empiricalMistakes_eq_zero,
          Nat.mul_zero,
          Nat.add_zero
        ]
        exact (empiricalMistakes_le_card (h i₀) (R i)).trans (hR_card i).le
      have h_mist_h' : τ + 1 ≤ empiricalMistakes h' (S i) := by
        rw [
          show S i = R i + U from rfl,
          empiricalMistakes_add,
          show U = (τ + 1) • T₀ from rfl,
          empiricalMistakes_nsmul
        ]
        have h1 : 1 ≤ empiricalMistakes h' T₀ :=
          (hR_teach i₀).one_le_empiricalMistakes hh' hne
        calc
          τ + 1 = (τ + 1) * 1 := (Nat.mul_one (τ + 1)).symm
          _ ≤ (τ + 1) * empiricalMistakes h' T₀ := Nat.mul_le_mul_left (τ + 1) h1
          _ ≤ empiricalMistakes h' (R i) + (τ + 1) * empiricalMistakes h' T₀ :=
            Nat.le_add_left _ _
      exact Nat.lt_of_le_of_lt h_mist_i₀ (Nat.lt_of_lt_of_le (Nat.lt_succ_self τ) h_mist_h')
    refine ⟨h_learn_Si, fun i j ↦ by rw [h_learn_Si i, h_learn_Si j], fun i ↦ ?_⟩
    rw [show retainedDataset (S i) U = R i from retainedDataset_add_right (R i) U]
    exact (hR_teach i).learn_eq_of_isZeroOneERM hlearn (hR_ne i)

/-- Specialization of `exists_teachingDimension_collision_datasets` to the exact teaching dimension
`τ = teachingDimension H` of any finite hypothesis class `H`. -/
theorem exists_teachingDimension_collision_datasets_exact {N : ℕ} (hN : 1 < N)
    (H : Finset (X → Bool)) {h : Fin N → (X → Bool)} (hinj : Function.Injective h)
    (hmem : ∀ i : Fin N, h i ∈ H) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ teachingDimension H * (teachingDimension H + 1) ∧
      n ≤ teachingDimension H * (teachingDimension H + 2) ∧
      (∀ i : Fin N, (S i).card = n) ∧
      (∀ i : Fin N, U ≤ S i) ∧
      (∀ i : Fin N, S i ≠ 0) ∧
      (∀ i : Fin N, retainedDataset (S i) U ≠ 0) ∧
      ∀ learn : Multiset (X × Bool) → (X → Bool), IsZeroOneERM H learn →
        (∀ i : Fin N, learn (S i) = h ⟨0, Nat.zero_lt_one.trans hN⟩) ∧
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) :=
  exists_teachingDimension_collision_datasets hN (hasTeachingDimensionAtMost_teachingDimension H)
    hinj hmem

end CollisionEngine

section SetLevelTeachingDimension

variable {X : Type*}

/-- A labeled multiset `T : Multiset (X × Bool)` is a teaching set for a hypothesis
`h : X → Bool` with respect to an arbitrary (possibly infinite) hypothesis class
`H : Set (X → Bool)` if `h ∈ H`, `h` is consistent with `T`, and no other `h' ∈ H` with
`h' ≠ h` is consistent with `T`. -/
def IsTeachingSetOn (H : Set (X → Bool)) (h : X → Bool) (T : Multiset (X × Bool)) : Prop :=
  h ∈ H ∧ IsConsistentWith h T ∧ ∀ h' ∈ H, h' ≠ h → ¬ IsConsistentWith h' T

theorem isTeachingSetOn_def (H : Set (X → Bool)) (h : X → Bool) (T : Multiset (X × Bool)) :
    IsTeachingSetOn H h T =
      (h ∈ H ∧ IsConsistentWith h T ∧ ∀ h' ∈ H, h' ≠ h → ¬ IsConsistentWith h' T) := by
  rfl

@[simp, grind =]
theorem isTeachingSetOn_iff {H : Set (X → Bool)} {h : X → Bool} {T : Multiset (X × Bool)} :
    IsTeachingSetOn H h T ↔
      h ∈ H ∧ IsConsistentWith h T ∧ ∀ h' ∈ H, h' ≠ h → ¬ IsConsistentWith h' T := by
  rfl

/-- On a finite hypothesis class coerced to `Set (X → Bool)`, `IsTeachingSetOn` agrees with
`IsTeachingSet`. -/
theorem isTeachingSetOn_coe_iff {H : Finset (X → Bool)} {h : X → Bool} {T : Multiset (X × Bool)} :
    IsTeachingSetOn (H : Set (X → Bool)) h T ↔ IsTeachingSet H h T := by
  simp [IsTeachingSetOn, IsTeachingSet]

/-- If `T` is a set-level teaching set for `h` in `H`, then `h ∈ H`. -/
theorem IsTeachingSetOn.mem {H : Set (X → Bool)} {h : X → Bool} {T : Multiset (X × Bool)}
    (hT : IsTeachingSetOn H h T) : h ∈ H :=
  hT.1

/-- If `T` is a set-level teaching set for `h` in `H`, then `h` is consistent with `T`. -/
theorem IsTeachingSetOn.isConsistentWith {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) : IsConsistentWith h T :=
  hT.2.1

/-- If `T` is a set-level teaching set for `h` in `H`, then no `h' ∈ H` with `h' ≠ h` is
consistent with `T`. -/
theorem IsTeachingSetOn.not_isConsistentWith {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) {h' : X → Bool}
    (hh' : h' ∈ H) (hne : h' ≠ h) : ¬ IsConsistentWith h' T :=
  hT.2.2 h' hh' hne

/-- Any hypothesis `h' ∈ H` consistent with a set-level teaching set `T` for `h` equals `h`. -/
theorem IsTeachingSetOn.eq_of_isConsistentWith {H : Set (X → Bool)} {h h' : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) (hh' : h' ∈ H)
    (hcons : IsConsistentWith h' T) : h' = h := by
  by_contra hne
  exact hT.not_isConsistentWith hh' hne hcons

/-- Appending examples consistent with `h` preserves `IsTeachingSetOn`. -/
theorem IsTeachingSetOn.add_of_isConsistentWith {H : Set (X → Bool)} {h : X → Bool}
    {T T' : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) (hT' : IsConsistentWith h T') :
    IsTeachingSetOn H h (T + T') := by
  refine ⟨hT.mem, (isConsistentWith_add h T T').mpr ⟨hT.isConsistentWith, hT'⟩, ?_⟩
  intro h' hh' hne hcons
  exact hT.not_isConsistentWith hh' hne ((isConsistentWith_add h' T T').mp hcons).1

/-- Repeating a teaching set `n ≠ 0` times preserves `IsTeachingSetOn`. -/
theorem IsTeachingSetOn.nsmul {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) {n : ℕ} (hn : n ≠ 0) :
    IsTeachingSetOn H h (n • T) := by
  refine ⟨hT.mem, (isConsistentWith_nsmul hn).mpr hT.isConsistentWith, ?_⟩
  intro h' hh' hne hcons
  exact hT.not_isConsistentWith hh' hne ((isConsistentWith_nsmul hn).mp hcons)

/-- If `H` contains at least one hypothesis distinct from `h`, every set-level teaching set for
`h` is nonempty. -/
theorem IsTeachingSetOn.ne_zero_of_exists_ne {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) (hne : ∃ h' ∈ H, h' ≠ h) :
    T ≠ 0 := by
  obtain ⟨h', hh', hne'⟩ := hne
  rintro rfl
  exact hT.not_isConsistentWith hh' hne' (isConsistentWith_zero h')

/-- If `H` contains at least one hypothesis distinct from `h`, every set-level teaching set for
`h` has cardinality at least `1`. -/
theorem IsTeachingSetOn.one_le_card_of_exists_ne {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) (hne : ∃ h' ∈ H, h' ≠ h) :
    1 ≤ T.card :=
  Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr (hT.ne_zero_of_exists_ne hne))

/-- Any nonempty set-level teaching set `T` of cardinality at most `τ` can be padded by duplicating
an element of `T` to obtain a teaching multiset `T'` of exact cardinality `τ` with `T ≤ T'`. -/
theorem IsTeachingSetOn.exists_card_eq {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} {τ : ℕ} (hT : IsTeachingSetOn H h T) (hne : T ≠ 0)
    (hcard : T.card ≤ τ) :
    ∃ T' : Multiset (X × Bool), IsTeachingSetOn H h T' ∧ T ≤ T' ∧ T'.card = τ := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  refine ⟨T + (τ - T.card) • ({p} : Multiset (X × Bool)), ?_, Multiset.le_add_right T _, ?_⟩
  · apply hT.add_of_isConsistentWith
    apply IsConsistentWith.nsmul
    rw [isConsistentWith_singleton]
    exact hT.isConsistentWith p hp
  · simp [Nat.add_sub_of_le hcard]

/-- On a set-level teaching set `T` for `h` in `H`, `h` makes zero empirical mistakes. -/
theorem IsTeachingSetOn.empiricalMistakes_eq_zero {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) :
    empiricalMistakes h T = 0 :=
  hT.isConsistentWith.empiricalMistakes_eq_zero

/-- On a set-level teaching set `T` for `h` in `H`, every other hypothesis `h' ∈ H` with `h' ≠ h`
makes at least one empirical mistake. -/
theorem IsTeachingSetOn.one_le_empiricalMistakes {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} (hT : IsTeachingSetOn H h T) {h' : X → Bool}
    (hh' : h' ∈ H) (hne : h' ≠ h) :
    1 ≤ empiricalMistakes h' T :=
  one_le_empiricalMistakes_of_not_isConsistentWith (hT.not_isConsistentWith hh' hne)

/-- An arbitrary (possibly infinite) hypothesis class `H : Set (X → Bool)` has teaching dimension
at most `τ` if every `h ∈ H` admits a duplicate-free finite teaching set `T : Finset (X × Bool)`
of cardinality at most `τ`. -/
def HasTeachingDimensionAtMostOn (H : Set (X → Bool)) (τ : ℕ) : Prop :=
  ∀ h ∈ H, ∃ T : Finset (X × Bool), IsTeachingSetOn H h T.val ∧ T.card ≤ τ

theorem hasTeachingDimensionAtMostOn_def (H : Set (X → Bool)) (τ : ℕ) :
    HasTeachingDimensionAtMostOn H τ =
      (∀ h ∈ H, ∃ T : Finset (X × Bool), IsTeachingSetOn H h T.val ∧ T.card ≤ τ) := by
  rfl

@[simp, grind =]
theorem hasTeachingDimensionAtMostOn_iff {H : Set (X → Bool)} {τ : ℕ} :
    HasTeachingDimensionAtMostOn H τ ↔
      ∀ h ∈ H, ∃ T : Finset (X × Bool), IsTeachingSetOn H h T.val ∧ T.card ≤ τ := by
  rfl

/-- On a finite hypothesis class `H : Finset (X → Bool)`, `HasTeachingDimensionAtMost H τ` is
equivalent to `HasTeachingDimensionAtMostOn (H : Set (X → Bool)) τ`. -/
theorem hasTeachingDimensionAtMost_iff_on {H : Finset (X → Bool)} {τ : ℕ} :
    HasTeachingDimensionAtMost H τ ↔ HasTeachingDimensionAtMostOn (H : Set (X → Bool)) τ := by
  classical
  constructor
  · intro hτ h hh
    obtain ⟨T, hT, hcard⟩ := hτ h (Finset.mem_coe.mp hh)
    refine ⟨T.toFinset, ?_, (Multiset.toFinset_card_le T).trans hcard⟩
    rw [isTeachingSetOn_coe_iff, Multiset.toFinset_val]
    exact isTeachingSet_dedup.mpr hT
  · intro hτ h hh
    obtain ⟨T, hT, hcard⟩ := hτ h (Finset.mem_coe.mpr hh)
    exact ⟨T.val, isTeachingSetOn_coe_iff.mp hT, by rw [Finset.card_val]; exact hcard⟩

/-- `HasTeachingDimensionAtMostOn` is monotone in the upper bound `τ`. -/
theorem HasTeachingDimensionAtMostOn.mono {H : Set (X → Bool)} {τ₁ τ₂ : ℕ}
    (hτ : HasTeachingDimensionAtMostOn H τ₁) (hle : τ₁ ≤ τ₂) :
    HasTeachingDimensionAtMostOn H τ₂ := by
  intro h hh
  obtain ⟨T, hT, hcard⟩ := hτ h hh
  exact ⟨T, hT, hcard.trans hle⟩

/-- If `H` contains at least two distinct hypotheses and has teaching dimension at most `τ`, then
`1 ≤ τ`. -/
theorem HasTeachingDimensionAtMostOn.one_le_of_exists_ne {H : Set (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMostOn H τ) {h : X → Bool} (hh : h ∈ H)
    (hne : ∃ h' ∈ H, h' ≠ h) :
    1 ≤ τ := by
  obtain ⟨T, hT, hcard⟩ := hτ h hh
  have hcard1 : 1 ≤ T.card := by
    rw [← Finset.card_val]
    exact hT.one_le_card_of_exists_ne hne
  exact hcard1.trans hcard

/-- In a hypothesis class `H : Set (X → Bool)` with teaching dimension at most `τ`, any `h ∈ H`
that differs from at least one other hypothesis in `H` admits a padded teaching multiset of exact
cardinality `τ`. -/
theorem HasTeachingDimensionAtMostOn.exists_isTeachingSetOn_card_eq {H : Set (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMostOn H τ) {h : X → Bool} (hh : h ∈ H)
    (hne : ∃ h' ∈ H, h' ≠ h) :
    ∃ T : Multiset (X × Bool), IsTeachingSetOn H h T ∧ T.card = τ := by
  obtain ⟨T₀, hT₀, hcard₀⟩ := hτ h hh
  have hT₀_ne : T₀.val ≠ 0 := hT₀.ne_zero_of_exists_ne hne
  have hcard₀' : T₀.val.card ≤ τ := by
    rw [Finset.card_val]
    exact hcard₀
  obtain ⟨T, hT, -, hcard⟩ := hT₀.exists_card_eq hT₀_ne hcard₀'
  exact ⟨T, hT, hcard⟩

/-- A learning rule `learn : Multiset (X × Bool) → (X → Bool)` is a zero-one loss empirical risk
minimizer (ERM) over an arbitrary hypothesis class `H : Set (X → Bool)` on nonempty datasets if
for every `S ≠ 0`, `learn S ∈ H` and `learn S` minimizes `empiricalMistakes · S` over `H`. -/
def IsZeroOneERMOn (H : Set (X → Bool)) (learn : Multiset (X × Bool) → (X → Bool)) : Prop :=
  ∀ S : Multiset (X × Bool), S ≠ 0 →
    learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S

theorem isZeroOneERMOn_def (H : Set (X → Bool)) (learn : Multiset (X × Bool) → (X → Bool)) :
    IsZeroOneERMOn H learn =
      (∀ S : Multiset (X × Bool), S ≠ 0 →
        learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S) := by
  rfl

@[simp, grind =]
theorem isZeroOneERMOn_iff {H : Set (X → Bool)} {learn : Multiset (X × Bool) → (X → Bool)} :
    IsZeroOneERMOn H learn ↔
      ∀ S : Multiset (X × Bool), S ≠ 0 →
        learn S ∈ H ∧ ∀ h ∈ H, empiricalMistakes (learn S) S ≤ empiricalMistakes h S := by
  rfl

/-- On a finite hypothesis class coerced to `Set (X → Bool)`, `IsZeroOneERMOn` agrees with
`IsZeroOneERM`. -/
theorem isZeroOneERMOn_coe_iff {H : Finset (X → Bool)}
    {learn : Multiset (X × Bool) → (X → Bool)} :
    IsZeroOneERMOn (H : Set (X → Bool)) learn ↔ IsZeroOneERM H learn := by
  simp [IsZeroOneERMOn, IsZeroOneERM]

/-- On a nonempty set-level teaching set `T` for `h ∈ H`, any zero-one loss ERM `learn` over `H`
outputs `h`. -/
theorem IsTeachingSetOn.learn_eq_of_isZeroOneERMOn {H : Set (X → Bool)} {h : X → Bool}
    {T : Multiset (X × Bool)} {learn : Multiset (X × Bool) → (X → Bool)}
    (hT : IsTeachingSetOn H h T) (hlearn : IsZeroOneERMOn H learn) (hne : T ≠ 0) :
    learn T = h := by
  obtain ⟨hmem, hmin⟩ := hlearn T hne
  have hzero : empiricalMistakes (learn T) T = 0 :=
    Nat.eq_zero_of_le_zero ((hmin h hT.mem).trans hT.empiricalMistakes_eq_zero.le)
  exact hT.eq_of_isConsistentWith hmem (empiricalMistakes_eq_zero_iff.mp hzero)

/-- If `h₀ ∈ H` makes strictly fewer mistakes on a nonempty dataset `S` than every other
`h' ∈ H` with `h' ≠ h₀`, then any zero-one loss ERM `learn` over `H` outputs `learn S = h₀`. -/
theorem IsZeroOneERMOn.learn_eq_of_strict_min {H : Set (X → Bool)}
    {learn : Multiset (X × Bool) → (X → Bool)} (hlearn : IsZeroOneERMOn H learn)
    {S : Multiset (X × Bool)} (hS : S ≠ 0) {h₀ : X → Bool} (hh₀ : h₀ ∈ H)
    (hstrict : ∀ h' ∈ H, h' ≠ h₀ → empiricalMistakes h₀ S < empiricalMistakes h' S) :
    learn S = h₀ := by
  obtain ⟨hmem, hmin⟩ := hlearn S hS
  by_contra hne
  exact (hmin h₀ hh₀).not_gt (hstrict (learn S) hmem hne)

/-- **Set-level combinatorial collision construction for teaching dimension**
(`pp:teaching-dimension`, Proposition 3.2 in `arXiv:2610.10519v1`).
Given `N > 1` distinct hypotheses `h : Fin N → (X → Bool)` in an arbitrary (possibly infinite)
hypothesis class `H : Set (X → Bool)` with teaching dimension at most `τ`, there exist a common
dataset size `n : ℕ`, `N` datasets `S : Fin N → Multiset (X × Bool)`, and a common deletion request
`U : Multiset (X × Bool)` such that:
1. `U.card ≤ τ * (τ + 1)` and `n ≤ τ * (τ + 2)`,
2. for every `i : Fin N`, `(S i).card = n`, `U ≤ S i`, `S i ≠ 0`, and
   `retainedDataset (S i) U ≠ 0`,
3. for every zero-one loss ERM `learn` (`IsZeroOneERMOn H learn`), `learn (S i) = h ⟨0, _⟩` for all
   `i` (in particular `learn (S i) = learn (S j)` for all `i, j`), while
   `learn (retainedDataset (S i) U) = h i` for all `i`. -/
theorem exists_teachingDimension_collision_datasets_on {N : ℕ} (hN : 1 < N)
    {H : Set (X → Bool)} {τ : ℕ} (hτ : HasTeachingDimensionAtMostOn H τ)
    {h : Fin N → (X → Bool)} (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ τ * (τ + 1) ∧
      n ≤ τ * (τ + 2) ∧
      (∀ i : Fin N, (S i).card = n) ∧
      (∀ i : Fin N, U ≤ S i) ∧
      (∀ i : Fin N, S i ≠ 0) ∧
      (∀ i : Fin N, retainedDataset (S i) U ≠ 0) ∧
      ∀ learn : Multiset (X × Bool) → (X → Bool), IsZeroOneERMOn H learn →
        (∀ i : Fin N, learn (S i) = h ⟨0, Nat.zero_lt_one.trans hN⟩) ∧
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) := by
  have h_other : ∀ i : Fin N, ∃ h' ∈ H, h' ≠ h i := by
    intro i
    rcases eq_or_ne i.1 0 with hi | hi
    · have hji : (⟨1, hN⟩ : Fin N) ≠ i := fun h_eq ↦ by
        have := congr_arg Fin.val h_eq; simp_all
      exact ⟨h ⟨1, hN⟩, hmem _, hinj.ne hji⟩
    · have hji : (⟨0, Nat.zero_lt_one.trans hN⟩ : Fin N) ≠ i := fun h_eq ↦ by
        have := congr_arg Fin.val h_eq; exact hi (by simpa using this.symm)
      exact ⟨h ⟨0, Nat.zero_lt_one.trans hN⟩, hmem _, hinj.ne hji⟩
  let i₀ : Fin N := ⟨0, Nat.zero_lt_one.trans hN⟩
  have h_ex : ∀ i : Fin N, ∃ R : Multiset (X × Bool), IsTeachingSetOn H (h i) R ∧ R.card = τ :=
    fun i ↦ hτ.exists_isTeachingSetOn_card_eq (hmem i) (h_other i)
  choose R hR_teach hR_card using h_ex
  let T₀ : Multiset (X × Bool) := R i₀
  let U : Multiset (X × Bool) := (τ + 1) • T₀
  let S : Fin N → Multiset (X × Bool) := fun i ↦ R i + U
  have hU_card : U.card = (τ + 1) * τ := by simp [U, T₀, hR_card i₀]
  have hR_ne : ∀ i : Fin N, R i ≠ 0 := fun i ↦ (hR_teach i).ne_zero_of_exists_ne (h_other i)
  have hτ_pos : 1 ≤ τ := hτ.one_le_of_exists_ne (hmem i₀) (h_other i₀)
  have hSi_ne : ∀ i : Fin N, S i ≠ 0 := fun i hSi ↦ by
    have : (S i).card = 0 := by simp [hSi]
    rw [show (S i).card = τ + U.card by simp [S, hR_card i]] at this
    omega
  refine ⟨τ + U.card, S, U, ?_, ?_, fun i ↦ by simp [S, hR_card i],
    fun i ↦ Multiset.le_add_left U (R i), hSi_ne, fun i ↦ ?_, fun learn hlearn ↦ ?_⟩
  · rw [hU_card, Nat.mul_comm]
  · rw [hU_card]
    have h_eq : τ + (τ + 1) * τ = τ * (τ + 2) := by
      calc τ + (τ + 1) * τ = 1 * τ + (τ + 1) * τ := by rw [Nat.one_mul]
        _ = (1 + (τ + 1)) * τ := (Nat.add_mul 1 (τ + 1) τ).symm
        _ = (τ + 2) * τ := by rw [show 1 + (τ + 1) = τ + 2 by omega]
        _ = τ * (τ + 2) := Nat.mul_comm (τ + 2) τ
    exact h_eq.le
  · rw [show retainedDataset (S i) U = R i from retainedDataset_add_right (R i) U]
    exact hR_ne i
  · have h_learn_Si : ∀ i : Fin N, learn (S i) = h i₀ := by
      intro i
      apply hlearn.learn_eq_of_strict_min (hSi_ne i) (hmem i₀)
      intro h' hh' hne
      have h_mist_i₀ : empiricalMistakes (h i₀) (S i) ≤ τ := by
        change empiricalMistakes (h i₀) (R i + (τ + 1) • T₀) ≤ τ
        rw [empiricalMistakes_add, empiricalMistakes_nsmul,
          (hR_teach i₀).empiricalMistakes_eq_zero, Nat.mul_zero, Nat.add_zero]
        exact (empiricalMistakes_le_card (h i₀) (R i)).trans (hR_card i).le
      have h_mist_h' : τ + 1 ≤ empiricalMistakes h' (S i) := by
        change τ + 1 ≤ empiricalMistakes h' (R i + (τ + 1) • T₀)
        rw [empiricalMistakes_add, empiricalMistakes_nsmul]
        have h1 : 1 ≤ empiricalMistakes h' T₀ := (hR_teach i₀).one_le_empiricalMistakes hh' hne
        calc τ + 1 = (τ + 1) * 1 := (Nat.mul_one (τ + 1)).symm
          _ ≤ (τ + 1) * empiricalMistakes h' T₀ := Nat.mul_le_mul_left (τ + 1) h1
          _ ≤ empiricalMistakes h' (R i) + (τ + 1) * empiricalMistakes h' T₀ := Nat.le_add_left _ _
      exact Nat.lt_of_le_of_lt h_mist_i₀ (Nat.lt_of_lt_of_le (Nat.lt_succ_self τ) h_mist_h')
    refine ⟨h_learn_Si, fun i j ↦ by rw [h_learn_Si i, h_learn_Si j], fun i ↦ ?_⟩
    rw [show retainedDataset (S i) U = R i from retainedDataset_add_right (R i) U]
    exact (hR_teach i).learn_eq_of_isZeroOneERMOn hlearn (hR_ne i)

end SetLevelTeachingDimension

section BenchmarkExample

/-- The point-indicator hypothesis on a type `X` that evaluates to `true` at `a` and `false`
elsewhere. -/
noncomputable def pointIndicator {X : Type*} (a : X) (x : X) : Bool := by
  classical exact decide (x = a)

theorem pointIndicator_def {X : Type*} (a x : X) :
    pointIndicator a x = by classical exact decide (x = a) := by
  rfl

@[simp, grind =]
theorem pointIndicator_apply {X : Type*} [DecidableEq X] (a x : X) :
    pointIndicator a x = decide (x = a) := by
  unfold pointIndicator
  congr!

theorem pointIndicator_self {X : Type*} (a : X) :
    pointIndicator a a = true := by
  classical simp [pointIndicator]

theorem pointIndicator_eq_false_of_ne {X : Type*} {a x : X} (h : x ≠ a) :
    pointIndicator a x = false := by
  classical exact decide_eq_false h

/-- Distinct points induce distinct point-indicator hypotheses. -/
theorem pointIndicator_injective (X : Type*) :
    Function.Injective (pointIndicator (X := X)) := by
  classical
  intro a b hab
  have h := congr_fun hab a
  simpa [pointIndicator] using h.symm

/-- The finite hypothesis class of all point-indicator functions on a finite domain `X`. -/
noncomputable def pointIndicatorClass (X : Type*) [Fintype X] : Finset (X → Bool) := by
  classical exact Finset.univ.image pointIndicator

theorem pointIndicatorClass_def (X : Type*) [Fintype X] :
    pointIndicatorClass X = by classical exact Finset.univ.image pointIndicator := by
  rfl

@[simp]
theorem mem_pointIndicatorClass {X : Type*} [Fintype X] {h : X → Bool} :
    h ∈ pointIndicatorClass X ↔ ∃ a : X, pointIndicator a = h := by
  classical simp [pointIndicatorClass]

theorem pointIndicator_mem_pointIndicatorClass {X : Type*} [Fintype X] (a : X) :
    pointIndicator a ∈ pointIndicatorClass X :=
  mem_pointIndicatorClass.mpr ⟨a, rfl⟩

@[simp]
theorem card_pointIndicatorClass (X : Type*) [Fintype X] :
    (pointIndicatorClass X).card = Fintype.card X := by
  classical
  rw [pointIndicatorClass, Finset.card_image_of_injective _ (pointIndicator_injective X),
    Finset.card_univ]

/-- For every `a : X`, the singleton labeled dataset `{(a, true)}` is a teaching set for
`pointIndicator a` in `pointIndicatorClass X`. -/
theorem isTeachingSet_singleton_pointIndicator {X : Type*} [Fintype X] (a : X) :
    IsTeachingSet (pointIndicatorClass X) (pointIndicator a)
      ({(a, true)} : Multiset (X × Bool)) := by
  refine ⟨pointIndicator_mem_pointIndicatorClass a, by simp [pointIndicator_self], ?_⟩
  intro h' hh' hne hcons
  obtain ⟨b, rfl⟩ := mem_pointIndicatorClass.mp hh'
  have hab : a ≠ b := fun h ↦ hne (h ▸ rfl)
  rw [isConsistentWith_singleton] at hcons
  have : pointIndicator b a = false := pointIndicator_eq_false_of_ne hab
  rw [this] at hcons
  exact Bool.false_ne_true hcons

/-- The point-indicator hypothesis class on any finite type `X` has teaching dimension at most
`1`. -/
theorem hasTeachingDimensionAtMost_one_pointIndicatorClass (X : Type*) [Fintype X] :
    HasTeachingDimensionAtMost (pointIndicatorClass X) 1 := by
  intro h hh
  obtain ⟨a, rfl⟩ := mem_pointIndicatorClass.mp hh
  exact ⟨{(a, true)}, isTeachingSet_singleton_pointIndicator a, by simp⟩

/-- For any finite type `X` with at least two elements, the exact teaching dimension of
`pointIndicatorClass X` is `1`. -/
theorem teachingDimension_pointIndicatorClass {X : Type*} [Fintype X]
    (hX : 1 < Fintype.card X) :
    teachingDimension (pointIndicatorClass X) = 1 := by
  apply le_antisymm
  · exact teachingDimension_le_of_hasTeachingDimensionAtMost
      (hasTeachingDimensionAtMost_one_pointIndicatorClass X)
  · apply one_le_teachingDimension_of_one_lt_card
    simpa using hX

/-- Concrete benchmark: the hypothesis class of point indicators on `Fin 3` has teaching dimension
equal to `1`. -/
theorem teachingDimension_pointIndicatorClass_fin_three :
    teachingDimension (pointIndicatorClass (Fin 3)) = 1 :=
  teachingDimension_pointIndicatorClass (by decide)

end BenchmarkExample

end Papers.arxiv_2610_10519
