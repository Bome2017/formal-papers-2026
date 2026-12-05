module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# Power Semigroups and Extended Dedekind Cuts

This module formalizes Section 2 and the first half of Section 3 of Andreas H. Hamel,
*Extended real number arithmetics via Dedekind cuts* (`arXiv:2601.02229`):

- **Section 2 (Power semigroups)**: Minkowski set addition $A + B$ on $\mathcal{P}(W)$ with
  empty-set absorption $A + \emptyset = \emptyset + A = \emptyset$, uniqueness and idempotence of
  $\emptyset$, neutrality of $\{0\}$, and the induced semigroup and monoid structures on
  $\mathcal{P}(W)$.
- **Section 3 (Ordinary and non-ordinary Dedekind cuts)**: Dedekind cuts $(A, B)$ of $\mathbb{Q}$,
  the collections $\mathcal{D}_L$ (no greatest element in $A$) and $\mathcal{D}_U$ (no least
  element in $B$), ordinary versus non-ordinary cuts $(\emptyset, \mathbb{Q})$ and
  $(\mathbb{Q}, \emptyset)$, rational-generated cuts, and lower/upper sets $\mathcal{L} \subseteq
  \mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$ and $\mathcal{U} \subseteq
  \mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$.

## Main declarations

- `Papers.arxiv_2601_02229.power_addSemigroup_laws`,
  `Papers.arxiv_2601_02229.power_addCommSemigroup_laws`,
  `Papers.arxiv_2601_02229.power_addMonoid_laws`,
  `Papers.arxiv_2601_02229.power_addCommMonoid_laws`
- `Papers.arxiv_2601_02229.IsDedekindCut`, `Papers.arxiv_2601_02229.IsOrdinaryCut`,
  `Papers.arxiv_2601_02229.LowerCutPair`, `Papers.arxiv_2601_02229.UpperCutPair`
- `Papers.arxiv_2601_02229.LowerSetQ`, `Papers.arxiv_2601_02229.UpperSetQ`,
  `Papers.arxiv_2601_02229.LowerCut`, `Papers.arxiv_2601_02229.UpperCut`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- `\label{EqMinkowskiAddition}`, `\label{EqEmptyAddition}`: `set_add_eq_of_nonempty`,
  `set_add_empty_right`, `set_add_empty_left`, `empty_unique_absorbing`, `empty_add_empty_eq`,
  `singleton_zero_neutral`
- `\label{PropPowerSemigroup}`: `power_addSemigroup_laws`, `power_addCommSemigroup_laws`,
  `power_addMonoid_laws`, `power_addCommMonoid_laws`
- `\label{DefDedekindCut}`: `IsDedekindCut`, `IsOrdinaryCut`, `LowerCutPair`, `UpperCutPair`,
  `non_ordinary_dedekindCut_iff`, `IsGeneratedByRat`, `both_dl3_du3_iff_not_rational_generated`
- `\label{PropLowerSets}`: `isLowerCutPair_iff`, `isOrdinaryLowerCutPair_iff`
- `\label{RemUpperSets}`: `isUpperCutPair_iff`, `isOrdinaryUpperCutPair_iff`

## Formalization Notes

None in Sections 2 and 3.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

/-! ### Section 2: Power semigroups -/

section PowerSemigroups

/-- Minkowski set addition for nonempty subsets $A, B \subseteq W$. -/
theorem set_add_eq_of_nonempty {W : Type*} [Add W] {A B : Set W}
    (_ : A.Nonempty) (_ : B.Nonempty) :
    A + B = {w : W | ∃ a ∈ A, ∃ b ∈ B, a + b = w} := by
  ext w
  simp [Set.mem_add]

/-- Right absorption of the empty set under Minkowski addition: $A + \emptyset = \emptyset$. -/
theorem set_add_empty_right {W : Type*} [Add W] (A : Set W) : A + (∅ : Set W) = ∅ :=
  Set.add_empty

/-- Left absorption of the empty set under Minkowski addition: $\emptyset + A = \emptyset$. -/
theorem set_add_empty_left {W : Type*} [Add W] (A : Set W) : (∅ : Set W) + A = ∅ :=
  Set.empty_add

/-- The empty set is idempotent under Minkowski addition: $\emptyset + \emptyset = \emptyset$. -/
theorem empty_add_empty_eq {W : Type*} [Add W] : (∅ : Set W) + ∅ = ∅ :=
  Set.empty_add

/-- The empty set is the unique absorbing element in $(\mathcal{P}(W), +)$. -/
theorem empty_unique_absorbing {W : Type*} [Add W] (z : Set W) :
    (∀ A : Set W, A + z = z ∧ z + A = z) ↔ z = ∅ := by
  refine ⟨fun h ↦ ((h ∅).1).symm.trans Set.empty_add, fun hz A ↦ ?_⟩
  subst hz
  exact ⟨Set.add_empty, Set.empty_add⟩

/-- When $W$ has an additive neutral element $0$, $\{0\}$ is neutral in $(\mathcal{P}(W), +)$. -/
theorem singleton_zero_neutral {W : Type*} [AddZeroClass W] (A : Set W) :
    A + ({0} : Set W) = A ∧ ({0} : Set W) + A = A := by
  rw [Set.singleton_zero, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- If $(W, +)$ is a semigroup, then $(\mathcal{P}(W), +)$ is a semigroup (realized canonically by
`Set.addSemigroup`). -/
theorem power_addSemigroup_laws {W : Type*} [AddSemigroup W] (A B C : Set W) :
    A + B + C = A + (B + C) :=
  add_assoc A B C

/-- If $(W, +)$ is a commutative semigroup, then $(\mathcal{P}(W), +)$ is a commutative
semigroup (realized canonically by `Set.addCommSemigroup`). -/
theorem power_addCommSemigroup_laws {W : Type*} [AddCommSemigroup W] (A B C : Set W) :
    (A + B + C = A + (B + C)) ∧ A + B = B + A :=
  ⟨add_assoc A B C, add_comm A B⟩

/-- If $(W, +)$ is a monoid, then $(\mathcal{P}(W), +)$ is a monoid with unit $\{0\}$
(realized canonically by `Set.addMonoid`). -/
theorem power_addMonoid_laws {W : Type*} [AddMonoid W] (A B C : Set W) :
    (A + B + C = A + (B + C)) ∧ A + ({0} : Set W) = A ∧ ({0} : Set W) + A = A :=
  ⟨add_assoc A B C, singleton_zero_neutral A⟩

/-- If $(W, +)$ is a commutative monoid, then $(\mathcal{P}(W), +)$ is a commutative monoid
with unit $\{0\}$ (realized canonically by `Set.addCommMonoid`). -/
theorem power_addCommMonoid_laws {W : Type*} [AddCommMonoid W] (A B C : Set W) :
    (A + B + C = A + (B + C)) ∧ A + B = B + A ∧ A + ({0} : Set W) = A ∧ ({0} : Set W) + A = A :=
  ⟨add_assoc A B C, add_comm A B, singleton_zero_neutral A⟩

end PowerSemigroups

/-! ### Section 3: Dedekind cuts, lower/upper sets, and interior operators -/

section DedekindCuts

/-- A Dedekind cut of $\mathbb{Q}$ is a pair $(A, B) \in \mathcal{P}(\mathbb{Q}) \times
\mathcal{P}(\mathbb{Q})$ partitioning $\mathbb{Q}$ (D1), strictly ordered $p < q$ for $p \in A,
q \in B$ (D2), such that either $A$ has no greatest element (DL3) or $B$ has no least element
(DU3). -/
def IsDedekindCut (A B : Set ℚ) : Prop :=
  (∀ q : ℚ, (q ∈ A ∨ q ∈ B) ∧ ¬(q ∈ A ∧ q ∈ B)) ∧
    (∀ p ∈ A, ∀ q ∈ B, p < q) ∧
    ((∀ a ∈ A, ∃ a' ∈ A, a < a') ∨ (∀ b ∈ B, ∃ b' ∈ B, b' < b))

/-- Definitional unfolding of `IsDedekindCut`. -/
theorem isDedekindCut_def (A B : Set ℚ) :
    IsDedekindCut A B =
      ((∀ q : ℚ, (q ∈ A ∨ q ∈ B) ∧ ¬(q ∈ A ∧ q ∈ B)) ∧
        (∀ p ∈ A, ∀ q ∈ B, p < q) ∧
        ((∀ a ∈ A, ∃ a' ∈ A, a < a') ∨ (∀ b ∈ B, ∃ b' ∈ B, b' < b))) :=
  rfl

/-- Logical characterization of `IsDedekindCut`. -/
@[simp, grind =]
theorem isDedekindCut_iff {A B : Set ℚ} :
    IsDedekindCut A B ↔
      (∀ q : ℚ, (q ∈ A ∨ q ∈ B) ∧ ¬(q ∈ A ∧ q ∈ B)) ∧
        (∀ p ∈ A, ∀ q ∈ B, p < q) ∧
        ((∀ a ∈ A, ∃ a' ∈ A, a < a') ∨ (∀ b ∈ B, ∃ b' ∈ B, b' < b)) :=
  Iff.rfl

/-- A Dedekind cut $(A, B)$ is ordinary if neither $A$ nor $B$ is $\emptyset$ or $\mathbb{Q}$. -/
def IsOrdinaryCut (A B : Set ℚ) : Prop :=
  IsDedekindCut A B ∧ A ≠ ∅ ∧ A ≠ Set.univ ∧ B ≠ ∅ ∧ B ≠ Set.univ

/-- Definitional unfolding of `IsOrdinaryCut`. -/
theorem isOrdinaryCut_def (A B : Set ℚ) :
    IsOrdinaryCut A B =
      (IsDedekindCut A B ∧ A ≠ ∅ ∧ A ≠ Set.univ ∧ B ≠ ∅ ∧ B ≠ Set.univ) :=
  rfl

/-- Logical characterization of `IsOrdinaryCut`. -/
@[simp, grind =]
theorem isOrdinaryCut_iff {A B : Set ℚ} :
    IsOrdinaryCut A B ↔
      IsDedekindCut A B ∧ A ≠ ∅ ∧ A ≠ Set.univ ∧ B ≠ ∅ ∧ B ≠ Set.univ :=
  Iff.rfl

/-- A Dedekind cut satisfying (DL3): the lower part $A$ has no greatest element ($\mathcal{D}_L$).
-/
@[ext]
structure LowerCutPair where
  /-- The lower rational subset $A$. -/
  lower : Set ℚ
  /-- The upper rational subset $B$. -/
  upper : Set ℚ
  /-- Partition property (D1). -/
  partition : ∀ q : ℚ, (q ∈ lower ∨ q ∈ upper) ∧ ¬(q ∈ lower ∧ q ∈ upper)
  /-- Order separation (D2). -/
  lt_of_mem : ∀ p ∈ lower, ∀ q ∈ upper, p < q
  /-- Absence of greatest element in the lower part (DL3). -/
  no_greatest : ∀ a ∈ lower, ∃ a' ∈ lower, a < a'

/-- A Dedekind cut satisfying (DU3): the upper part $B$ has no least element ($\mathcal{D}_U$). -/
@[ext]
structure UpperCutPair where
  /-- The lower rational subset $A$. -/
  lower : Set ℚ
  /-- The upper rational subset $B$. -/
  upper : Set ℚ
  /-- Partition property (D1). -/
  partition : ∀ q : ℚ, (q ∈ lower ∨ q ∈ upper) ∧ ¬(q ∈ lower ∧ q ∈ upper)
  /-- Order separation (D2). -/
  lt_of_mem : ∀ p ∈ lower, ∀ q ∈ upper, p < q
  /-- Absence of least element in the upper part (DU3). -/
  no_least : ∀ b ∈ upper, ∃ b' ∈ upper, b' < b

/-- Every element of $\mathcal{D}_L$ is a Dedekind cut. -/
theorem LowerCutPair.isDedekindCut (c : LowerCutPair) : IsDedekindCut c.lower c.upper :=
  ⟨c.partition, c.lt_of_mem, Or.inl c.no_greatest⟩

/-- Every element of $\mathcal{D}_U$ is a Dedekind cut. -/
theorem UpperCutPair.isDedekindCut (c : UpperCutPair) : IsDedekindCut c.lower c.upper :=
  ⟨c.partition, c.lt_of_mem, Or.inr c.no_least⟩

/-- A pair $(A, B)$ is a Dedekind cut if and only if it belongs to $\mathcal{D}_L$ or
$\mathcal{D}_U$. -/
theorem isDedekindCut_iff_lowerOrUpper {A B : Set ℚ} :
    IsDedekindCut A B ↔
      (∃ c : LowerCutPair, c.lower = A ∧ c.upper = B) ∨
        (∃ c : UpperCutPair, c.lower = A ∧ c.upper = B) := by
  refine ⟨fun ⟨hpart, hlt, h3⟩ ↦ ?_, ?_⟩
  · rcases h3 with hdl | hdu
    · exact Or.inl ⟨⟨A, B, hpart, hlt, hdl⟩, rfl, rfl⟩
    · exact Or.inr ⟨⟨A, B, hpart, hlt, hdu⟩, rfl, rfl⟩
  · rintro (⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩)
    · exact c.isDedekindCut
    · exact c.isDedekindCut

private lemma upper_eq_compl_of_partition {A B : Set ℚ}
    (hpart : ∀ q : ℚ, (q ∈ A ∨ q ∈ B) ∧ ¬(q ∈ A ∧ q ∈ B)) : B = Aᶜ := by
  ext q
  rcases hpart q with ⟨hor, hnot⟩
  simp only [Set.mem_compl_iff]
  exact ⟨fun hqB hqA ↦ hnot ⟨hqA, hqB⟩, fun hnotA ↦ hor.resolve_left hnotA⟩

/-- The non-ordinary Dedekind cuts are $(\emptyset, \mathbb{Q})$ and $(\mathbb{Q}, \emptyset)$:
both are Dedekind cuts, and every non-ordinary Dedekind cut equals one of them. -/
theorem isDedekindCut_empty_univ : IsDedekindCut (∅ : Set ℚ) Set.univ := by
  refine ⟨fun q ↦ ⟨Or.inr (Set.mem_univ q), by simp⟩, by simp, Or.inl (by simp)⟩

/-- $(\mathbb{Q}, \emptyset)$ is a Dedekind cut. -/
theorem isDedekindCut_univ_empty : IsDedekindCut (Set.univ : Set ℚ) ∅ := by
  refine ⟨fun q ↦ ⟨Or.inl (Set.mem_univ q), by simp⟩, by simp, Or.inr (by simp)⟩

/-- There are exactly two non-ordinary Dedekind cuts, namely $(\emptyset, \mathbb{Q})$ and
$(\mathbb{Q}, \emptyset)$. -/
theorem non_ordinary_dedekindCut_iff {A B : Set ℚ} :
    IsDedekindCut A B ∧ ¬IsOrdinaryCut A B ↔
      (A = ∅ ∧ B = Set.univ) ∨ (A = Set.univ ∧ B = ∅) := by
  refine ⟨fun ⟨hcut, hnot⟩ ↦ ?_, ?_⟩
  · have hB : B = Aᶜ := upper_eq_compl_of_partition hcut.1
    rw [isOrdinaryCut_iff, not_and_or, not_and_or, not_and_or, not_and_or] at hnot
    rcases hnot with h1 | hA0 | hAu | hB0 | hBu
    · exact absurd hcut h1
    · push Not at hA0
      exact Or.inl ⟨hA0, by simp [hB, hA0]⟩
    · push Not at hAu
      exact Or.inr ⟨hAu, by simp [hB, hAu]⟩
    · push Not at hB0
      have hAu : A = Set.univ := by
        rw [hB, compl_empty_iff] at hB0
        exact hB0
      exact Or.inr ⟨hAu, hB0⟩
    · push Not at hBu
      have hA0 : A = ∅ := by
        rw [hB, compl_univ_iff] at hBu
        exact hBu
      exact Or.inl ⟨hA0, hBu⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨isDedekindCut_empty_univ, fun h ↦ h.2.1 rfl⟩
    · exact ⟨isDedekindCut_univ_empty, fun h ↦ h.2.2.1 rfl⟩

/-- A Dedekind cut $(A, B)$ is generated by a rational number if $A = \{p \in \mathbb{Q} \mid
p \le a\}$ for some $a \in \mathbb{Q}$ or $B = \{q \in \mathbb{Q} \mid b \le q\}$ for some
$b \in \mathbb{Q}$. -/
def IsGeneratedByRat (A B : Set ℚ) : Prop :=
  (∃ a : ℚ, A = {p : ℚ | p ≤ a}) ∨ (∃ b : ℚ, B = {q : ℚ | b ≤ q})

/-- A Dedekind cut satisfies both (DL3) and (DU3) if and only if it is not generated by any
rational number. -/
theorem both_dl3_du3_iff_not_rational_generated {A B : Set ℚ} (hcut : IsDedekindCut A B) :
    ((∀ a ∈ A, ∃ a' ∈ A, a < a') ∧ (∀ b ∈ B, ∃ b' ∈ B, b' < b)) ↔
      ¬IsGeneratedByRat A B := by
  have hB : B = Aᶜ := upper_eq_compl_of_partition hcut.1
  refine ⟨fun ⟨hdl, hdu⟩ hgen ↦ ?_, fun hnotgen ↦ ?_⟩
  · rcases hgen with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨a', ha', haa'⟩ := hdl a (le_refl a)
      exact not_lt_of_ge ha' haa'
    · obtain ⟨b', hb', hbb'⟩ := hdu b (le_refl b)
      exact not_lt_of_ge hb' hbb'
  · rcases hcut.2.2 with hdl | hdu
    · refine ⟨hdl, fun b hb ↦ ?_⟩
      by_contra! hleast
      apply hnotgen
      refine Or.inr ⟨b, ?_⟩
      ext q
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hqB ↦ hleast q hqB, fun hbq ↦ ?_⟩
      by_contra hqnotB
      have hqA : q ∈ A := by
        rw [hB, Set.mem_compl_iff, not_not] at hqnotB
        exact hqnotB
      exact not_lt_of_ge hbq (hcut.2.1 q hqA b hb)
    · refine ⟨fun a ha ↦ ?_, hdu⟩
      by_contra! hgreatest
      apply hnotgen
      refine Or.inl ⟨a, ?_⟩
      ext p
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hpA ↦ hgreatest p hpA, fun hpa ↦ ?_⟩
      by_contra hpnotA
      have hpB : p ∈ B := by
        rw [hB, Set.mem_compl_iff]
        exact hpnotA
      exact not_lt_of_ge hpa (hcut.2.1 a ha p hpB)

/-- Characterization of Dedekind cuts satisfying (DL3) (`LowerCutPair`): $(A, B) \in \mathcal{D}_L$
if and only if $B = \mathbb{Q} \setminus A$ (A1), $A$ is downward closed (A2), and $A$ has no
greatest element (A3). -/
theorem isLowerCutPair_iff (A B : Set ℚ) :
    (∃ c : LowerCutPair, c.lower = A ∧ c.upper = B) ↔
      B = Aᶜ ∧ (∀ a ∈ A, ∀ a' < a, a' ∈ A) ∧ (∀ a ∈ A, ∃ a' ∈ A, a < a') := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨upper_eq_compl_of_partition c.partition, fun a ha a' ha'a ↦ ?_, c.no_greatest⟩
    rcases (c.partition a').1 with ha' | ha'
    · exact ha'
    · exact absurd (c.lt_of_mem a ha a' ha') (not_lt.2 ha'a.le)
  · rintro ⟨rfl, hdown, hno⟩
    refine ⟨⟨A, Aᶜ, fun q ↦ ?_, fun p hp q hq ↦ ?_, hno⟩, rfl, rfl⟩
    · by_cases hqA : q ∈ A
      · exact ⟨Or.inl hqA, fun h ↦ h.2 hqA⟩
      · exact ⟨Or.inr hqA, fun h ↦ hqA h.1⟩
    · by_contra! hqp
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hq hp
      · exact hq (hdown p hp q hlt)

/-- An element $(A, B) \in \mathcal{D}_L$ is an ordinary Dedekind cut if and only if
$A \notin \{\emptyset, \mathbb{Q}\}$. -/
theorem isOrdinaryLowerCutPair_iff (c : LowerCutPair) :
    IsOrdinaryCut c.lower c.upper ↔ c.lower ≠ ∅ ∧ c.lower ≠ Set.univ := by
  have hB : c.upper = c.lowerᶜ := upper_eq_compl_of_partition c.partition
  rw [isOrdinaryCut_iff]
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2.1⟩, fun ⟨h0, hu⟩ ↦ ⟨c.isDedekindCut, h0, hu, ?_, ?_⟩⟩
  · rw [hB, ne_eq, compl_empty_iff]
    exact hu
  · rw [hB, ne_eq, compl_univ_iff]
    exact h0

/-- Dual characterization of Dedekind cuts satisfying (DU3) (`UpperCutPair`): $(A, B) \in
\mathcal{D}_U$ if and only if $A = \mathbb{Q} \setminus B$, $B$ is upward closed (B2), and $B$ has
no least element (B3). -/
theorem isUpperCutPair_iff (A B : Set ℚ) :
    (∃ c : UpperCutPair, c.lower = A ∧ c.upper = B) ↔
      A = Bᶜ ∧ (∀ b ∈ B, ∀ b' : ℚ, b < b' → b' ∈ B) ∧ (∀ b ∈ B, ∃ b' ∈ B, b' < b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl, rfl⟩
    have hA : c.lower = c.upperᶜ := by
      rw [upper_eq_compl_of_partition c.partition, compl_compl]
    refine ⟨hA, fun b hb b' hbb' ↦ ?_, c.no_least⟩
    rcases (c.partition b').1 with hb' | hb'
    · exact absurd (c.lt_of_mem b' hb' b hb) (not_lt.2 hbb'.le)
    · exact hb'
  · rintro ⟨rfl, hup, hno⟩
    refine ⟨⟨Bᶜ, B, fun q ↦ ?_, fun p hp q hq ↦ ?_, hno⟩, rfl, rfl⟩
    · by_cases hqB : q ∈ B
      · exact ⟨Or.inr hqB, fun h ↦ h.1 hqB⟩
      · exact ⟨Or.inl hqB, fun h ↦ hqB h.2⟩
    · by_contra! hqp
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hp hq
      · exact hp (hup q hq p hlt)

/-- An element $(A, B) \in \mathcal{D}_U$ is an ordinary Dedekind cut if and only if
$B \notin \{\emptyset, \mathbb{Q}\}$. -/
theorem isOrdinaryUpperCutPair_iff (c : UpperCutPair) :
    IsOrdinaryCut c.lower c.upper ↔ c.upper ≠ ∅ ∧ c.upper ≠ Set.univ := by
  have hB : c.upper = c.lowerᶜ := upper_eq_compl_of_partition c.partition
  rw [isOrdinaryCut_iff]
  refine ⟨fun h ↦ h.2.2.2, fun ⟨h0, hu⟩ ↦ ⟨c.isDedekindCut, ?_, ?_, h0, hu⟩⟩
  · intro hA0
    apply hu
    rw [hB, hA0, compl_empty]
  · intro hAu
    apply h0
    rw [hB, hAu, compl_univ]

/-! #### Lower sets, upper sets, and Kuratowski interior operators -/

/-- The non-positive rational cone $-\mathbb{Q}_+ = \{p \in \mathbb{Q} \mid p \le 0\}$. -/
def negRatCone : Set ℚ := {p : ℚ | p ≤ 0}

/-- The non-negative rational cone $\mathbb{Q}_+ = \{p \in \mathbb{Q} \mid 0 \le p\}$. -/
def posRatCone : Set ℚ := {p : ℚ | 0 ≤ p}

/-- Downward closure of $D \subseteq \mathbb{Q}$ is equivalent to $D - \mathbb{Q}_+ \subseteq D$.
-/
theorem downward_iff_add_negRatCone (D : Set ℚ) :
    (∀ ⦃a a' : ℚ⦄, a' < a → a ∈ D → a' ∈ D) ↔ D + negRatCone ⊆ D := by
  refine ⟨fun hdown x hx ↦ ?_, fun hsub a a' ha'a ha ↦ ?_⟩
  · rcases Set.mem_add.1 hx with ⟨d, hd, p, hp, rfl⟩
    simp only [negRatCone, Set.mem_ofPred_eq] at hp
    rcases eq_or_lt_of_le hp with rfl | hlt
    · simpa using hd
    · exact hdown (add_lt_of_neg_right d hlt) hd
  · have hmem : a' - a ∈ negRatCone := sub_nonpos.2 ha'a.le
    have hsum : a + (a' - a) = a' := add_sub_cancel a a'
    exact hsub (hsum ▸ Set.add_mem_add ha hmem)

/-- Upward closure of $D \subseteq \mathbb{Q}$ is equivalent to $D + \mathbb{Q}_+ \subseteq D$. -/
theorem upward_iff_add_posRatCone (D : Set ℚ) :
    (∀ ⦃b b' : ℚ⦄, b < b' → b ∈ D → b' ∈ D) ↔ D + posRatCone ⊆ D := by
  refine ⟨fun hup x hx ↦ ?_, fun hsub b b' hbb' hb ↦ ?_⟩
  · rcases Set.mem_add.1 hx with ⟨d, hd, p, hp, rfl⟩
    simp only [posRatCone, Set.mem_ofPred_eq] at hp
    rcases eq_or_lt_of_le hp with rfl | hlt
    · simpa using hd
    · exact hup (lt_add_of_pos_right d hlt) hd
  · have hmem : b' - b ∈ posRatCone := sub_nonneg.2 hbb'.le
    have hsum : b + (b' - b) = b' := add_sub_cancel b b'
    exact hsub (hsum ▸ Set.add_mem_add hb hmem)

/-- Downward-closed subsets of $\mathbb{Q}$, i.e., $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$. -/
@[ext]
structure LowerSetQ where
  /-- Underlying subset of $\mathbb{Q}$. -/
  carrier : Set ℚ
  /-- Downward closure (A2). -/
  downward : ∀ ⦃a a' : ℚ⦄, a' < a → a ∈ carrier → a' ∈ carrier

instance : SetLike LowerSetQ ℚ where
  coe := LowerSetQ.carrier
  coe_injective _ _ h := LowerSetQ.ext h

/-- Upward-closed subsets of $\mathbb{Q}$, i.e., $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$. -/
@[ext]
structure UpperSetQ where
  /-- Underlying subset of $\mathbb{Q}$. -/
  carrier : Set ℚ
  /-- Upward closure (B2). -/
  upward : ∀ ⦃b b' : ℚ⦄, b < b' → b ∈ carrier → b' ∈ carrier

instance : SetLike UpperSetQ ℚ where
  coe := UpperSetQ.carrier
  coe_injective _ _ h := UpperSetQ.ext h

/-- The collection $\mathcal{L}$ of lower Dedekind subsets of $\mathbb{Q}$: downward-closed
subsets with no greatest element. -/
@[ext]
structure LowerCut where
  /-- Underlying subset of $\mathbb{Q}$. -/
  carrier : Set ℚ
  /-- Downward closure (A2). -/
  downward : ∀ ⦃a a' : ℚ⦄, a' < a → a ∈ carrier → a' ∈ carrier
  /-- No greatest element (A3). -/
  no_greatest : ∀ a ∈ carrier, ∃ a' ∈ carrier, a < a'

instance : SetLike LowerCut ℚ where
  coe := LowerCut.carrier
  coe_injective _ _ h := LowerCut.ext h

/-- Coercion from $\mathcal{L}$ to $\mathcal{P}(\mathbb{Q}, -\mathbb{Q}_+)$. -/
def LowerCut.toLowerSetQ (A : LowerCut) : LowerSetQ :=
  ⟨A.carrier, A.downward⟩

@[simp]
theorem LowerCut.coe_toLowerSetQ (A : LowerCut) : (A.toLowerSetQ : Set ℚ) = A :=
  rfl

/-- The collection $\mathcal{U}$ of upper Dedekind subsets of $\mathbb{Q}$: upward-closed
subsets with no least element. -/
@[ext]
structure UpperCut where
  /-- Underlying subset of $\mathbb{Q}$. -/
  carrier : Set ℚ
  /-- Upward closure (B2). -/
  upward : ∀ ⦃b b' : ℚ⦄, b < b' → b ∈ carrier → b' ∈ carrier
  /-- No least element (B3). -/
  no_least : ∀ b ∈ carrier, ∃ b' ∈ carrier, b' < b

instance : SetLike UpperCut ℚ where
  coe := UpperCut.carrier
  coe_injective _ _ h := UpperCut.ext h

/-- Coercion from $\mathcal{U}$ to $\mathcal{P}(\mathbb{Q}, \mathbb{Q}_+)$. -/
def UpperCut.toUpperSetQ (B : UpperCut) : UpperSetQ :=
  ⟨B.carrier, B.upward⟩

@[simp]
theorem UpperCut.coe_toUpperSetQ (B : UpperCut) : (B.toUpperSetQ : Set ℚ) = B :=
  rfl

/-- The empty lower set $\emptyset \in \mathcal{L}$ (representing $-\infty$ in $\mathcal{L}$). -/
def LowerCut.empty : LowerCut where
  carrier := ∅
  downward _ _ _ h := h.elim
  no_greatest _ h := h.elim

@[simp]
theorem LowerCut.coe_empty : (LowerCut.empty : Set ℚ) = ∅ := rfl

/-- The universal lower set $\mathbb{Q} \in \mathcal{L}$ (representing $+\infty$ in $\mathcal{L}$).
-/
def LowerCut.univ : LowerCut where
  carrier := Set.univ
  downward _ _ _ _ := Set.mem_univ _
  no_greatest a _ := ⟨a + 1, Set.mem_univ _, lt_add_one a⟩

@[simp]
theorem LowerCut.coe_univ : (LowerCut.univ : Set ℚ) = Set.univ := rfl

/-- The lower cut $\{p \in \mathbb{Q} \mid p < q\}$ generated by a rational number $q$. -/
def LowerCut.ofRat (q : ℚ) : LowerCut where
  carrier := {p : ℚ | p < q}
  downward _ _ ha'a ha := ha'a.trans ha
  no_greatest a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact ⟨(a + q) / 2, by linarith, by linarith⟩

@[simp]
theorem LowerCut.mem_ofRat (q p : ℚ) : p ∈ LowerCut.ofRat q ↔ p < q := Iff.rfl

/-- The zero lower cut $N_L = \{q \in \mathbb{Q} \mid q < 0\} \in \mathcal{L}$. -/
def LowerCut.zero : LowerCut := LowerCut.ofRat 0

theorem LowerCut.zero_def : LowerCut.zero = LowerCut.ofRat 0 := rfl

@[simp]
theorem LowerCut.mem_zero (p : ℚ) : p ∈ LowerCut.zero ↔ p < 0 := Iff.rfl

/-- The unit lower cut $O_L = \{q \in \mathbb{Q} \mid q < 1\} \in \mathcal{L}$. -/
def LowerCut.one : LowerCut := LowerCut.ofRat 1

theorem LowerCut.one_def : LowerCut.one = LowerCut.ofRat 1 := rfl

@[simp]
theorem LowerCut.mem_one (p : ℚ) : p ∈ LowerCut.one ↔ p < 1 := Iff.rfl

/-- A lower cut $A \in \mathcal{L}$ is ordinary if $A \notin \{\emptyset, \mathbb{Q}\}$. -/
def LowerCut.IsOrdinary (A : LowerCut) : Prop :=
  A ≠ LowerCut.empty ∧ A ≠ LowerCut.univ

/-- The universal upper set $\mathbb{Q} \in \mathcal{U}$ (representing $-\infty$ in $\mathcal{U}$).
-/
def UpperCut.univ : UpperCut where
  carrier := Set.univ
  upward _ _ _ _ := Set.mem_univ _
  no_least b _ := ⟨b - 1, Set.mem_univ _, sub_one_lt b⟩

@[simp]
theorem UpperCut.coe_univ : (UpperCut.univ : Set ℚ) = Set.univ := rfl

/-- The empty upper set $\emptyset \in \mathcal{U}$ (representing $+\infty$ in $\mathcal{U}$). -/
def UpperCut.empty : UpperCut where
  carrier := ∅
  upward _ _ _ h := h.elim
  no_least _ h := h.elim

@[simp]
theorem UpperCut.coe_empty : (UpperCut.empty : Set ℚ) = ∅ := rfl

/-- The upper cut $\{p \in \mathbb{Q} \mid q < p\}$ generated by a rational number $q$. -/
def UpperCut.ofRat (q : ℚ) : UpperCut where
  carrier := {p : ℚ | q < p}
  upward _ _ hbb' hb := hb.trans hbb'
  no_least b hb := by
    simp only [Set.mem_ofPred_eq] at hb ⊢
    exact ⟨(q + b) / 2, by linarith, by linarith⟩

@[simp]
theorem UpperCut.mem_ofRat (q p : ℚ) : p ∈ UpperCut.ofRat q ↔ q < p := Iff.rfl

/-- The zero upper cut $N_U = \{q \in \mathbb{Q} \mid 0 < q\} \in \mathcal{U}$. -/
def UpperCut.zero : UpperCut := UpperCut.ofRat 0

theorem UpperCut.zero_def : UpperCut.zero = UpperCut.ofRat 0 := rfl

@[simp]
theorem UpperCut.mem_zero (p : ℚ) : p ∈ UpperCut.zero ↔ 0 < p := Iff.rfl

/-- The unit upper cut $O_U = \{q \in \mathbb{Q} \mid 1 < q\} \in \mathcal{U}$. -/
def UpperCut.one : UpperCut := UpperCut.ofRat 1

theorem UpperCut.one_def : UpperCut.one = UpperCut.ofRat 1 := rfl

@[simp]
theorem UpperCut.mem_one (p : ℚ) : p ∈ UpperCut.one ↔ 1 < p := Iff.rfl

/-- An upper cut $B \in \mathcal{U}$ is ordinary if $B \notin \{\emptyset, \mathbb{Q}\}$. -/
def UpperCut.IsOrdinary (B : UpperCut) : Prop :=
  B ≠ UpperCut.univ ∧ B ≠ UpperCut.empty

end DedekindCuts

end Papers.arxiv_2601_02229
