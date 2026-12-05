module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Cuezva, "Marker endomorphisms for
   complex Hénon maps", arXiv:2609.24449, https://arxiv.org/abs/2609.24449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24449.Marker

/-!
# Saturated Single Marker Endomorphisms

This module formalizes the saturation criterion for single marker endomorphisms over any finite
two-symbol alphabet `A` (`Fintype.card A = 2`), establishing that a single marker endomorphism is
bijective if and only if it is an involution, if and only if its defining marker pair is
saturated, following Section 3 of Ivan Cuezva,
*Marker endomorphisms for complex Hénon maps* (`arXiv:2609.24449`).

## Main declarations

* `SymbolicDynamics.FullShift.MarkerPair.IsHeadSaturatedAt`,
  `SymbolicDynamics.FullShift.MarkerPair.IsTailSaturatedAt`,
  `SymbolicDynamics.FullShift.MarkerPair.IsSaturated`: coordinatewise head/tail saturation and
  global saturation predicates on `MarkerPair A`, with `_def`/`_iff` APIs and computable
  `Decidable` instances over `[DecidableEq A] [Fintype A]`.
* `SymbolicDynamics.FullShift.MarkerPair.isSaturated_rev_iff`,
  `SymbolicDynamics.FullShift.singleMarkerEndo_rev_revSeq`,
  `SymbolicDynamics.FullShift.revSeq_comp_singleMarkerEndo_rev_comp_revSeq`,
  `SymbolicDynamics.FullShift.injective_singleMarkerEndo_rev_iff`,
  `SymbolicDynamics.FullShift.bijective_singleMarkerEndo_rev_iff`: spatial reversal duality for
  saturation and single marker endomorphisms.
* `SymbolicDynamics.FullShift.involutive_singleMarkerEndo_of_isSaturated`: every saturated single
  marker endomorphism is an involution.
* `SymbolicDynamics.FullShift.not_injective_singleMarkerEndo_of_head_near`,
  `SymbolicDynamics.FullShift.not_bijective_singleMarkerEndo_of_head_near`,
  `SymbolicDynamics.FullShift.not_injective_singleMarkerEndo_of_tail_near`,
  `SymbolicDynamics.FullShift.not_bijective_singleMarkerEndo_of_tail_near`,
  `SymbolicDynamics.FullShift.not_injective_singleMarkerEndo_of_head_far`,
  `SymbolicDynamics.FullShift.not_bijective_singleMarkerEndo_of_head_far`,
  `SymbolicDynamics.FullShift.not_injective_singleMarkerEndo_of_tail_far`,
  `SymbolicDynamics.FullShift.not_bijective_singleMarkerEndo_of_tail_far`: non-injectivity and
  non-bijectivity of unsaturated single marker endomorphisms in the near-star and far-from-star
  regimes.
* `SymbolicDynamics.FullShift.singleMarkerEndo_tfae`,
  `SymbolicDynamics.FullShift.isSaturated_iff_involutive_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.isSaturated_iff_bijective_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.bijective_singleMarkerEndo_iff_involutive`: equivalence of
  saturation, involutivity, and bijectivity for single marker endomorphisms.
* `SymbolicDynamics.FullShift.singleMarkerAutOfSaturated`: construction of an element of
  `FullShiftAut A ℤ` (and `singleMarkerAutSet hcard`) from any saturated marker pair over a
  discrete two-symbol alphabet.

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2609.24449`):

* Saturated marker endomorphism definition: `MarkerPair.IsHeadSaturatedAt`,
  `MarkerPair.IsTailSaturatedAt`, `MarkerPair.IsSaturated`, and decidable instances.
* Near-star unsaturation non-bijectivity: `not_injective_singleMarkerEndo_of_head_near`,
  `not_bijective_singleMarkerEndo_of_head_near`, `not_injective_singleMarkerEndo_of_tail_near`,
  `not_bijective_singleMarkerEndo_of_tail_near`.
* Far-from-star unsaturation non-bijectivity:
  `not_injective_singleMarkerEndo_of_head_far`, `not_bijective_singleMarkerEndo_of_head_far`,
  `not_injective_singleMarkerEndo_of_tail_far`, `not_bijective_singleMarkerEndo_of_tail_far`.
* Main equivalence theorem: `involutive_singleMarkerEndo_of_isSaturated`,
  `singleMarkerEndo_tfae`, `isSaturated_iff_involutive_singleMarkerEndo`,
  `isSaturated_iff_bijective_singleMarkerEndo`, `bijective_singleMarkerEndo_iff_involutive`,
  `singleMarkerAutOfSaturated`.
* Concrete Boolean verification of the Section 2 `B*BAA` automorphism claim:
  `isSaturated_bbaa_bool`, `bbaaAut_mem_singleMarkerAutSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Function

namespace SymbolicDynamics.FullShift

/-! ### 1. Saturation predicates and decidability -/

section SaturationDef

/-- A marker pair `m` is **head-saturated** at zero-based index `i : Fin m.head.length` if either
`m.tail` is not a prefix of `m.head.drop (i.1 + 1) ++ [x] ++ m.tail` for any symbol `x : A`, or
`m.head.take i.1` is not a suffix of `m.head`. -/
def MarkerPair.IsHeadSaturatedAt {A : Type*} (m : MarkerPair A) (i : Fin m.head.length) : Prop :=
  (∀ x : A, ¬ (m.tail <+: m.head.drop (i.1 + 1) ++ [x] ++ m.tail)) ∨
    ¬ (m.head.take i.1 <:+ m.head)

/-- Definitional expansion of `MarkerPair.IsHeadSaturatedAt`. -/
theorem MarkerPair.isHeadSaturatedAt_def {A : Type*} (m : MarkerPair A) (i : Fin m.head.length) :
    m.IsHeadSaturatedAt i =
      ((∀ x : A, ¬ (m.tail <+: m.head.drop (i.1 + 1) ++ [x] ++ m.tail)) ∨
        ¬ (m.head.take i.1 <:+ m.head)) := rfl

/-- Characterization of `MarkerPair.IsHeadSaturatedAt`. -/
@[simp, grind =]
theorem MarkerPair.isHeadSaturatedAt_iff {A : Type*} {m : MarkerPair A}
    {i : Fin m.head.length} :
    m.IsHeadSaturatedAt i ↔
      (∀ x : A, ¬ (m.tail <+: m.head.drop (i.1 + 1) ++ [x] ++ m.tail)) ∨
        ¬ (m.head.take i.1 <:+ m.head) :=
  Iff.rfl

/-- Characterization of the negation `¬ m.IsHeadSaturatedAt i`. -/
theorem MarkerPair.not_isHeadSaturatedAt_iff {A : Type*} {m : MarkerPair A}
    {i : Fin m.head.length} :
    ¬ m.IsHeadSaturatedAt i ↔
      (∃ x : A, m.tail <+: m.head.drop (i.1 + 1) ++ [x] ++ m.tail) ∧
        m.head.take i.1 <:+ m.head := by
  rw [MarkerPair.isHeadSaturatedAt_iff, not_or]
  push Not
  rfl

/-- A marker pair `m` is **tail-saturated** at zero-based index `j : Fin m.tail.length` if either
`m.head` is not a suffix of `m.head ++ [x] ++ m.tail.take j.1` for any symbol `x : A`, or
`m.tail.drop (j.1 + 1)` is not a prefix of `m.tail`. -/
def MarkerPair.IsTailSaturatedAt {A : Type*} (m : MarkerPair A) (j : Fin m.tail.length) : Prop :=
  (∀ x : A, ¬ (m.head <:+ m.head ++ [x] ++ m.tail.take j.1)) ∨
    ¬ (m.tail.drop (j.1 + 1) <+: m.tail)

/-- Definitional expansion of `MarkerPair.IsTailSaturatedAt`. -/
theorem MarkerPair.isTailSaturatedAt_def {A : Type*} (m : MarkerPair A) (j : Fin m.tail.length) :
    m.IsTailSaturatedAt j =
      ((∀ x : A, ¬ (m.head <:+ m.head ++ [x] ++ m.tail.take j.1)) ∨
        ¬ (m.tail.drop (j.1 + 1) <+: m.tail)) := rfl

/-- Characterization of `MarkerPair.IsTailSaturatedAt`. -/
@[simp, grind =]
theorem MarkerPair.isTailSaturatedAt_iff {A : Type*} {m : MarkerPair A}
    {j : Fin m.tail.length} :
    m.IsTailSaturatedAt j ↔
      (∀ x : A, ¬ (m.head <:+ m.head ++ [x] ++ m.tail.take j.1)) ∨
        ¬ (m.tail.drop (j.1 + 1) <+: m.tail) :=
  Iff.rfl

/-- Characterization of the negation `¬ m.IsTailSaturatedAt j`. -/
theorem MarkerPair.not_isTailSaturatedAt_iff {A : Type*} {m : MarkerPair A}
    {j : Fin m.tail.length} :
    ¬ m.IsTailSaturatedAt j ↔
      (∃ x : A, m.head <:+ m.head ++ [x] ++ m.tail.take j.1) ∧
        m.tail.drop (j.1 + 1) <+: m.tail := by
  rw [MarkerPair.isTailSaturatedAt_iff, not_or]
  push Not
  rfl

/-- A marker pair `m` is **saturated** if every coordinate of `m.head` is head-saturated and every
coordinate of `m.tail` is tail-saturated. -/
def MarkerPair.IsSaturated {A : Type*} (m : MarkerPair A) : Prop :=
  (∀ i : Fin m.head.length, m.IsHeadSaturatedAt i) ∧
    (∀ j : Fin m.tail.length, m.IsTailSaturatedAt j)

/-- Definitional expansion of `MarkerPair.IsSaturated`. -/
theorem MarkerPair.isSaturated_def {A : Type*} (m : MarkerPair A) :
    m.IsSaturated =
      ((∀ i : Fin m.head.length, m.IsHeadSaturatedAt i) ∧
        (∀ j : Fin m.tail.length, m.IsTailSaturatedAt j)) := rfl

/-- Characterization of `MarkerPair.IsSaturated`. -/
@[simp, grind =]
theorem MarkerPair.isSaturated_iff {A : Type*} {m : MarkerPair A} :
    m.IsSaturated ↔
      (∀ i : Fin m.head.length, m.IsHeadSaturatedAt i) ∧
        (∀ j : Fin m.tail.length, m.IsTailSaturatedAt j) :=
  Iff.rfl

/-- Computable decidability of `MarkerPair.IsHeadSaturatedAt` over finite decidable alphabets. -/
instance MarkerPair.instDecidableIsHeadSaturatedAt {A : Type*} [DecidableEq A] [Fintype A]
    (m : MarkerPair A) (i : Fin m.head.length) : Decidable (m.IsHeadSaturatedAt i) :=
  decidable_of_iff
    ((∀ x : A, ¬ (m.tail <+: m.head.drop (i.1 + 1) ++ [x] ++ m.tail)) ∨
      ¬ (m.head.take i.1 <:+ m.head))
    MarkerPair.isHeadSaturatedAt_iff.symm

/-- Computable decidability of `MarkerPair.IsTailSaturatedAt` over finite decidable alphabets. -/
instance MarkerPair.instDecidableIsTailSaturatedAt {A : Type*} [DecidableEq A] [Fintype A]
    (m : MarkerPair A) (j : Fin m.tail.length) : Decidable (m.IsTailSaturatedAt j) :=
  decidable_of_iff
    ((∀ x : A, ¬ (m.head <:+ m.head ++ [x] ++ m.tail.take j.1)) ∨
      ¬ (m.tail.drop (j.1 + 1) <+: m.tail))
    MarkerPair.isTailSaturatedAt_iff.symm

/-- Computable decidability of `MarkerPair.IsSaturated` over finite decidable alphabets. -/
instance MarkerPair.instDecidableIsSaturated {A : Type*} [DecidableEq A] [Fintype A]
    (m : MarkerPair A) : Decidable m.IsSaturated :=
  decidable_of_iff
    ((∀ i : Fin m.head.length, m.IsHeadSaturatedAt i) ∧
      (∀ j : Fin m.tail.length, m.IsTailSaturatedAt j))
    MarkerPair.isSaturated_iff.symm

end SaturationDef

/-! ### 2. Reversal duality -/

section ReversalDuality

/-- Head-saturation of the spatially reversed marker `m.rev` at index `i` corresponds to
tail-saturation of `m` at the complementary index `m.tail.length - 1 - i.1`. -/
theorem MarkerPair.isHeadSaturatedAt_rev_iff {A : Type*} (m : MarkerPair A)
    (i : Fin m.rev.head.length) :
    m.rev.IsHeadSaturatedAt i ↔
      m.IsTailSaturatedAt ⟨m.tail.length - 1 - i.1, by
        have hi : i.1 < m.tail.length := by
          simpa only [MarkerPair.rev_head, List.length_reverse] using i.2
        omega⟩ := by
  have hi : i.1 < m.tail.length := by
    simpa only [MarkerPair.rev_head, List.length_reverse] using i.2
  let k : ℕ := i.1
  let j : ℕ := m.tail.length - 1 - k
  have hj_sub : m.tail.length - (k + 1) = j := by omega
  have hj_succ : m.tail.length - k = j + 1 := by omega
  change ((∀ x : A, ¬ (m.rev.tail <+: m.rev.head.drop (k + 1) ++ [x] ++ m.rev.tail)) ∨
      ¬ (m.rev.head.take k <:+ m.rev.head)) ↔
    ((∀ x : A, ¬ (m.head <:+ m.head ++ [x] ++ m.tail.take j)) ∨
      ¬ (m.tail.drop (j + 1) <+: m.tail))
  refine or_congr (forall_congr' fun x ↦ not_congr ?_) (not_congr ?_)
  · have hrev : (m.head ++ [x] ++ m.tail.take j).reverse =
        (m.tail.take j).reverse ++ [x] ++ m.head.reverse := by
      simp [List.append_assoc]
    rw [MarkerPair.rev_tail, MarkerPair.rev_head, List.drop_reverse, hj_sub, ← hrev,
      List.reverse_prefix]
  · rw [MarkerPair.rev_head, List.take_reverse, hj_succ, List.reverse_suffix]

/-- Tail-saturation of the spatially reversed marker `m.rev` at index `j` corresponds to
head-saturation of `m` at the complementary index `m.head.length - 1 - j.1`. -/
theorem MarkerPair.isTailSaturatedAt_rev_iff {A : Type*} (m : MarkerPair A)
    (j : Fin m.rev.tail.length) :
    m.rev.IsTailSaturatedAt j ↔
      m.IsHeadSaturatedAt ⟨m.head.length - 1 - j.1, by
        have hj : j.1 < m.head.length := by
          simpa only [MarkerPair.rev_tail, List.length_reverse] using j.2
        omega⟩ := by
  have hj : j.1 < m.head.length := by
    simpa only [MarkerPair.rev_tail, List.length_reverse] using j.2
  let k : ℕ := j.1
  let i : ℕ := m.head.length - 1 - k
  have hi_sub : m.head.length - (k + 1) = i := by omega
  have hi_succ : m.head.length - k = i + 1 := by omega
  change ((∀ x : A, ¬ (m.rev.head <:+ m.rev.head ++ [x] ++ m.rev.tail.take k)) ∨
      ¬ (m.rev.tail.drop (k + 1) <+: m.rev.tail)) ↔
    ((∀ x : A, ¬ (m.tail <+: m.head.drop (i + 1) ++ [x] ++ m.tail)) ∨
      ¬ (m.head.take i <:+ m.head))
  refine or_congr (forall_congr' fun x ↦ not_congr ?_) (not_congr ?_)
  · have hrev : (m.head.drop (i + 1) ++ [x] ++ m.tail).reverse =
        m.tail.reverse ++ [x] ++ (m.head.drop (i + 1)).reverse := by
      simp [List.append_assoc]
    rw [MarkerPair.rev_head, MarkerPair.rev_tail, List.take_reverse, hi_succ, ← hrev,
      List.reverse_suffix]
  · rw [MarkerPair.rev_tail, List.drop_reverse, hi_sub, List.reverse_prefix]

/-- Spatial marker reversal preserves saturation. -/
theorem MarkerPair.isSaturated_rev_iff {A : Type*} (m : MarkerPair A) :
    m.rev.IsSaturated ↔ m.IsSaturated := by
  rw [MarkerPair.isSaturated_iff, MarkerPair.isSaturated_iff]
  constructor
  · rintro ⟨hh, ht⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi_lt := i.2
      have hi := (MarkerPair.isTailSaturatedAt_rev_iff m ⟨m.head.length - 1 - i.1, by
        simp only [MarkerPair.rev_tail, List.length_reverse]; omega⟩).mp
        (ht ⟨m.head.length - 1 - i.1, by
          simp only [MarkerPair.rev_tail, List.length_reverse]; omega⟩)
      have hidx : (⟨m.head.length - 1 - (m.head.length - 1 - i.1), by omega⟩ :
          Fin m.head.length) = i := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hi
    · have hj_lt := j.2
      have hj := (MarkerPair.isHeadSaturatedAt_rev_iff m ⟨m.tail.length - 1 - j.1, by
        simp only [MarkerPair.rev_head, List.length_reverse]; omega⟩).mp
        (hh ⟨m.tail.length - 1 - j.1, by
          simp only [MarkerPair.rev_head, List.length_reverse]; omega⟩)
      have hidx : (⟨m.tail.length - 1 - (m.tail.length - 1 - j.1), by omega⟩ :
          Fin m.tail.length) = j := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hj
  · rintro ⟨hh, ht⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [MarkerPair.isHeadSaturatedAt_rev_iff]
      exact ht _
    · rw [MarkerPair.isTailSaturatedAt_rev_iff]
      exact hh _

/-- Evaluating the spatially reversed single marker endomorphism on `revSeq c` at `l` equals
evaluating the original endomorphism on `c` at `-l`. -/
theorem singleMarkerEndo_rev_revSeq {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (c : ℤ → A) (l : ℤ) :
    singleMarkerEndo hcard m.rev (revSeq c) l = singleMarkerEndo hcard m c (-l) := by
  by_cases hm : m.MatchesAt c (-l)
  · have hm_rev : m.rev.MatchesAt (revSeq c) l := (matchesAt_rev_revSeq m c l).mpr hm
    rw [singleMarkerEndo_of_matchesAt hcard hm_rev, singleMarkerEndo_of_matchesAt hcard hm,
      revSeq_apply]
  · have hm_rev : ¬ m.rev.MatchesAt (revSeq c) l := by
      rwa [matchesAt_rev_revSeq m c l]
    rw [singleMarkerEndo_of_not_matchesAt hcard hm_rev,
      singleMarkerEndo_of_not_matchesAt hcard hm, revSeq_apply]

/-- Reversing the output of `singleMarkerEndo hcard m.rev (revSeq c)` recovers
`singleMarkerEndo hcard m c`. -/
theorem revSeq_singleMarkerEndo_rev_revSeq {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (c : ℤ → A) :
    revSeq (singleMarkerEndo hcard m.rev (revSeq c)) = singleMarkerEndo hcard m c := by
  funext l
  rw [revSeq_apply, singleMarkerEndo_rev_revSeq, neg_neg]

/-- Conjugating `singleMarkerEndo hcard m.rev` by `revSeq` yields `singleMarkerEndo hcard m`. -/
theorem revSeq_comp_singleMarkerEndo_rev_comp_revSeq {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    revSeq ∘ singleMarkerEndo hcard m.rev ∘ revSeq = singleMarkerEndo hcard m := by
  funext c
  exact revSeq_singleMarkerEndo_rev_revSeq hcard m c

private theorem bijective_revSeq (A : Type*) : Bijective (revSeq : (ℤ → A) → (ℤ → A)) :=
  Function.Involutive.bijective revSeq_revSeq

/-- Spatial marker reversal preserves injectivity of `singleMarkerEndo`. -/
theorem injective_singleMarkerEndo_rev_iff {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) :
    Injective (singleMarkerEndo hcard m.rev) ↔ Injective (singleMarkerEndo hcard m) := by
  have hcomp : revSeq ∘ singleMarkerEndo hcard m.rev ∘ revSeq = singleMarkerEndo hcard m :=
    revSeq_comp_singleMarkerEndo_rev_comp_revSeq hcard m
  have hbij := bijective_revSeq A
  constructor
  · intro hinj
    rw [← hcomp]
    exact hbij.1.comp (hinj.comp hbij.1)
  · intro hinj
    have hcomp' : revSeq ∘ singleMarkerEndo hcard m ∘ revSeq = singleMarkerEndo hcard m.rev := by
      simpa only [MarkerPair.rev_rev] using
        revSeq_comp_singleMarkerEndo_rev_comp_revSeq hcard m.rev
    rw [← hcomp']
    exact hbij.1.comp (hinj.comp hbij.1)

/-- Spatial marker reversal preserves bijectivity of `singleMarkerEndo`. -/
theorem bijective_singleMarkerEndo_rev_iff {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) :
    Bijective (singleMarkerEndo hcard m.rev) ↔ Bijective (singleMarkerEndo hcard m) := by
  have hcomp : revSeq ∘ singleMarkerEndo hcard m.rev ∘ revSeq = singleMarkerEndo hcard m :=
    revSeq_comp_singleMarkerEndo_rev_comp_revSeq hcard m
  have hbij := bijective_revSeq A
  constructor
  · intro h
    rw [← hcomp]
    exact hbij.comp (h.comp hbij)
  · intro h
    have hcomp' : revSeq ∘ singleMarkerEndo hcard m ∘ revSeq = singleMarkerEndo hcard m.rev := by
      simpa only [MarkerPair.rev_rev] using
        revSeq_comp_singleMarkerEndo_rev_comp_revSeq hcard m.rev
    rw [← hcomp']
    exact hbij.comp (h.comp hbij)

end ReversalDuality

/-! ### 3. List prefix/suffix helpers and saturated involutions -/

section ListHelpers

private lemma isPrefix_iff_forall_getElem {A : Type*} {u v : List A} :
    u <+: v ↔ ∃ (_ : u.length ≤ v.length), ∀ k (hk : k < u.length), u[k] = v[k] := by
  constructor
  · intro h
    exact ⟨h.length_le, fun k hk ↦ h.getElem hk⟩
  · rintro ⟨hlen, hget⟩
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
    rw [List.getElem_take]
    exact hget k hk1

private lemma isSuffix_iff_forall_getElem {A : Type*} {u v : List A} :
    u <:+ v ↔
      ∃ (_ : u.length ≤ v.length), ∀ k (hk : k < u.length), u[k] = v[v.length - u.length + k] := by
  constructor
  · intro h
    exact ⟨h.length_le, fun k hk ↦ h.getElem hk⟩
  · rintro ⟨hlen, hget⟩
    rw [List.suffix_iff_eq_drop]
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
    rw [List.getElem_drop]
    exact hget k hk1

end ListHelpers

section SaturatedInvolutive

private lemma not_matchesAt_of_isHeadSaturatedAt_lt {A : Type*} {m : MarkerPair A}
    (hsat : ∀ i : Fin m.head.length, m.IsHeadSaturatedAt i) {d : ℤ → A} {l s : ℤ}
    (hl : m.MatchesAt d l) (hs_ge : l - (m.head.length : ℤ) ≤ s) (hs_lt : s < l) :
    ¬ m.MatchesAt d s := by
  intro hs
  rw [MarkerPair.matchesAt_iff] at hl hs
  let i : ℕ := (s - (l - (m.head.length : ℤ))).toNat
  have hi : i < m.head.length := by omega
  have hs_eq : s = l - (m.head.length : ℤ) + (i : ℤ) := by omega
  have hsuf : m.head.take i <:+ m.head := by
    rw [isSuffix_iff_forall_getElem]
    refine ⟨by simp, fun k hk ↦ ?_⟩
    have hki : k < i := by simp only [List.length_take] at hk; omega
    have hk_n : k < m.head.length := by omega
    have h1 := hl.1 ⟨k, hk_n⟩
    have hidx : m.head.length - (m.head.take i).length + k = m.head.length - i + k := by
      simp [List.length_take]; omega
    have hnik : m.head.length - i + k < m.head.length := by omega
    have h2 := hs.1 ⟨m.head.length - i + k, hnik⟩
    have hcoord : l - (m.head.length : ℤ) + (k : ℤ) =
        s - (m.head.length : ℤ) + ((m.head.length - i + k : ℕ) : ℤ) := by
      omega
    simp only [List.getElem_take, ← h1, hcoord, h2, hidx]
  have hpre : m.tail <+: m.head.drop (i + 1) ++ [d l] ++ m.tail := by
    rw [isPrefix_iff_forall_getElem]
    refine ⟨by simp; omega, fun j hj ↦ ?_⟩
    have h1 := hs.2 ⟨j, hj⟩
    have hcoord : s + 1 + (j : ℤ) = l - (m.head.length : ℤ) + ((i + 1 + j : ℕ) : ℤ) := by
      omega
    rw [← h1, hcoord]
    have hdrop_len : (m.head.drop (i + 1)).length = m.head.length - (i + 1) := by simp
    by_cases hlt : i + 1 + j < m.head.length
    · have hj_drop : j < (m.head.drop (i + 1)).length := by omega
      have h2 := hl.1 ⟨i + 1 + j, hlt⟩
      simp only [h2, List.append_assoc, List.getElem_append_left hj_drop, List.getElem_drop]
    · by_cases heq : i + 1 + j = m.head.length
      · have hzero : l - (m.head.length : ℤ) + ((i + 1 + j : ℕ) : ℤ) = l := by omega
        have hj_drop : (m.head.drop (i + 1)).length ≤ j := by omega
        have hsub : j - (m.head.drop (i + 1)).length = 0 := by omega
        simp only [hzero, List.append_assoc, List.getElem_append_right hj_drop, hsub]
        rfl
      · have hgt : m.head.length < i + 1 + j := by omega
        let r : ℕ := j - (m.head.length - i)
        have hr_lt : r < m.tail.length := by omega
        have hcoord2 : l - (m.head.length : ℤ) + ((i + 1 + j : ℕ) : ℤ) =
            l + 1 + (r : ℤ) := by omega
        have h2 := hl.2 ⟨r, hr_lt⟩
        rw [hcoord2, h2]
        have hj_drop1 : (m.head.drop (i + 1) ++ [d l]).length ≤ j := by simp; omega
        rw [List.getElem_append_right hj_drop1]
        congr 1
        simp; omega
  rcases (MarkerPair.isHeadSaturatedAt_iff.mp (hsat ⟨i, hi⟩)) with hno | hno
  · exact hno (d l) hpre
  · exact hno hsuf

private lemma not_matchesAt_of_isSaturated_ne {A : Type*} {m : MarkerPair A}
    (hm : m.IsSaturated) {d : ℤ → A} {l s : ℤ} (hl : m.MatchesAt d l)
    (hs1 : l - (m.head.length : ℤ) ≤ s) (hs2 : s ≤ l + (m.tail.length : ℤ)) (hne : s ≠ l) :
    ¬ m.MatchesAt d s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_matchesAt_of_isHeadSaturatedAt_lt (MarkerPair.isSaturated_iff.mp hm).1 hl hs1 hlt
  · have hm_rev : m.rev.IsSaturated := (MarkerPair.isSaturated_rev_iff m).mpr hm
    have hl_rev : m.rev.MatchesAt (revSeq d) (-l) := by
      simpa only [neg_neg] using
        (matchesAt_rev_revSeq m d (-l)).mpr (by simpa only [neg_neg] using hl)
    intro hs
    have hs_rev : m.rev.MatchesAt (revSeq d) (-s) := by
      simpa only [neg_neg] using
        (matchesAt_rev_revSeq m d (-s)).mpr (by simpa only [neg_neg] using hs)
    have hs1' : -l - (m.rev.head.length : ℤ) ≤ -s := by
      simp only [MarkerPair.rev_head, List.length_reverse]
      omega
    exact not_matchesAt_of_isHeadSaturatedAt_lt (MarkerPair.isSaturated_iff.mp hm_rev).1 hl_rev
      hs1' (by omega) hs_rev

/-- Every single marker endomorphism generated by a saturated marker pair `m` is an involution on
`ℤ → A`. -/
theorem involutive_singleMarkerEndo_of_isSaturated {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (hm : m.IsSaturated) :
    Involutive (singleMarkerEndo hcard m) := by
  intro c
  have hpersist : ∀ s : ℤ, m.MatchesAt c s → m.MatchesAt (singleMarkerEndo hcard m c) s := by
    intro s hs
    refine (MarkerPair.matchesAt_congr m fun t ht1 ht2 hne ↦ ?_).mp hs
    exact (singleMarkerEndo_of_not_matchesAt hcard
      (not_matchesAt_of_isSaturated_ne hm hs ht1 ht2 hne)).symm
  funext l
  by_cases hc : m.MatchesAt c l
  · have hphi : m.MatchesAt (singleMarkerEndo hcard m c) l := hpersist l hc
    rw [singleMarkerEndo_of_matchesAt hcard hphi, singleMarkerEndo_of_matchesAt hcard hc,
      twoSymbolFlip_twoSymbolFlip]
  · have hnot : ¬ m.MatchesAt (singleMarkerEndo hcard m c) l := by
      intro hphi
      have hex : ∃ s : ℤ, l - (m.head.length : ℤ) ≤ s ∧ s ≤ l + (m.tail.length : ℤ) ∧ s ≠ l ∧
          singleMarkerEndo hcard m c s ≠ c s := by
        by_contra! hall
        exact hc ((MarkerPair.matchesAt_congr m hall).mp hphi)
      obtain ⟨s, hs1, hs2, hne, hdiff⟩ := hex
      have hcs : m.MatchesAt c s := by
        by_contra hns
        exact hdiff (singleMarkerEndo_of_not_matchesAt hcard hns)
      exact not_matchesAt_of_isSaturated_ne hm hphi hs1 hs2 hne (hpersist s hcs)
    rw [singleMarkerEndo_of_not_matchesAt hcard hnot, singleMarkerEndo_of_not_matchesAt hcard hc]

end SaturatedInvolutive

/-! ### 4. Non-injectivity of unsaturated single marker endomorphisms -/

section NonInjectiveHelpers

private lemma not_injective_of_iterate_collision {α : Type*} {φ : α → α} {p : α}
    (hneq : ∀ s : ℕ, 1 ≤ s → φ^[s] p ≠ p)
    (hcoll : ∃ a b : ℕ, a < b ∧ φ^[a] p = φ^[b] p) :
    ¬ Injective φ := by
  classical
  have hex : ∃ r : ℕ, ∃ s : ℕ, r < s ∧ φ^[r] p = φ^[s] p := hcoll
  obtain ⟨s, hrs, heq⟩ := Nat.find_spec hex
  intro hinj
  rcases hzero : Nat.find hex with _ | r'
  · rw [hzero] at hrs heq
    exact hneq s (by omega) heq.symm
  · rw [hzero] at hrs heq
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have heq' : φ (φ^[r'] p) = φ (φ^[s'] p) := by
      simpa only [Function.iterate_succ_apply'] using heq
    exact Nat.find_min hex (hzero ▸ Nat.lt_succ_self r') ⟨s', by omega, hinj heq'⟩

private lemma eq_of_shift_eq {A : Type*} {L : ℕ} (hL : 0 < L) {x y : ℤ → A}
    (hx : shift (L : ℤ) x = x) (hy : shift (L : ℤ) y = y)
    (hagree : ∀ t : Fin L, x (t.1 : ℤ) = y (t.1 : ℤ)) : x = y := by
  have step : ∀ z : ℤ → A, shift (L : ℤ) z = z → ∀ (m : ℕ) (r : ℤ),
      z (r + (m : ℤ) * (L : ℤ)) = z r := fun z hz m r ↦ by
    induction m generalizing r with
    | zero => simp
    | succ m ih =>
      have h1 : r + ((m + 1 : ℕ) : ℤ) * (L : ℤ) = (r + (L : ℤ)) + (m : ℤ) * (L : ℤ) := by
        push_cast; ring
      rw [h1, ih (r + (L : ℤ))]
      have hsh := congrFun hz r
      simpa only [shift_apply, add_comm] using hsh
  have emod_eq : ∀ z : ℤ → A, shift (L : ℤ) z = z → ∀ k : ℤ, z k = z (k % (L : ℤ)) := by
    intro z hz k
    let q := k / (L : ℤ)
    have hdiv : k = k % (L : ℤ) + q * (L : ℤ) := by
      rw [mul_comm, add_comm, Int.mul_ediv_add_emod]
    cases hq : q with
    | ofNat m =>
      conv_lhs => rw [hdiv, hq]
      simpa [Int.ofNat_eq_natCast] using step z hz m (k % (L : ℤ))
    | negSucc m =>
      have hqm : q * (L : ℤ) = -(((m + 1 : ℕ) : ℤ) * (L : ℤ)) := by
        rw [hq, show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, neg_mul]
      have hneg := step z hz (m + 1) (k % (L : ℤ) - ((m + 1 : ℕ) : ℤ) * (L : ℤ))
      rw [sub_add_cancel] at hneg
      conv_lhs => rw [hdiv, hqm, ← sub_eq_add_neg]
      exact hneg.symm
  funext k
  have hp : (0 : ℤ) < L := Nat.cast_pos.mpr hL
  have hr0 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hp.ne'
  have hrlt : k % (L : ℤ) < L := Int.emod_lt_of_pos k hp
  have hidx : (k % (L : ℤ)).toNat < L := by omega
  rw [emod_eq x hx k, emod_eq y hy k, ← Int.toNat_of_nonneg hr0]
  exact hagree ⟨(k % (L : ℤ)).toNat, hidx⟩

end NonInjectiveHelpers

section NearStarUnsaturation

private lemma near_witness_elem_head_prefix {A : Type*} {m : MarkerPair A} {i₀ : ℕ}
    (hi₀ : i₀ < m.head.length) (hsuf : m.head.take i₀ <:+ m.head) {h : A}
    (p : ℤ → A)
    (hp_eq : ∀ (k : ℤ) (hk0 : 0 ≤ k) (hkW : k < ((m.head.take (m.head.length - i₀) ++
        m.head ++ [h] ++ m.tail).length : ℤ)),
      p k = (m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail)[k.toNat]'(by omega)) :
    (∀ r : Fin m.head.length, p (r.1 : ℤ) = m.head[r.1]) ∧
      (∀ r : Fin m.head.length, p ((m.head.length - i₀ : ℤ) + (r.1 : ℤ)) = m.head[r.1]) := by
  have hdrop : m.head.drop (m.head.length - i₀) = m.head.take i₀ := by
    have hlen : (m.head.take i₀).length = i₀ := by simp; omega
    have hs := List.suffix_iff_eq_drop.mp hsuf
    rw [hlen] at hs
    exact hs.symm
  have hpref_len : (m.head.take (m.head.length - i₀)).length = m.head.length - i₀ := by
    simp
  have hW_len : (m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail).length =
      (m.head.length - i₀) + m.head.length + 1 + m.tail.length := by
    simp [hpref_len]; omega
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · have hr_lt := r.2
    have hk_lt : (r.1 : ℤ) <
        ((m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail).length : ℤ) := by
      rw [hW_len]; omega
    simp only [hp_eq (r.1 : ℤ) (Int.natCast_nonneg r.1) hk_lt, Int.toNat_natCast]
    by_cases hr : r.1 < m.head.length - i₀
    · have hr1 : r.1 < (m.head.take (m.head.length - i₀)).length := by omega
      have hr2 : r.1 < (m.head.take (m.head.length - i₀) ++ m.head ++ [h]).length := by
        simp [hpref_len]; omega
      have hr3 : r.1 < (m.head.take (m.head.length - i₀) ++ m.head).length := by
        simp [hpref_len]; omega
      simp only [List.getElem_append_left hr2, List.getElem_append_left hr3,
        List.getElem_append_left hr1, List.getElem_take]
    · have hr1 : (m.head.take (m.head.length - i₀)).length ≤ r.1 := by omega
      have hr2 : r.1 < (m.head.take (m.head.length - i₀) ++ m.head ++ [h]).length := by
        simp [hpref_len]; omega
      have hr3 : r.1 < (m.head.take (m.head.length - i₀) ++ m.head).length := by
        simp [hpref_len]; omega
      simp only [List.getElem_append_left hr2, List.getElem_append_left hr3,
        List.getElem_append_right hr1, hpref_len]
      have hidx : r.1 - (m.head.length - i₀) < i₀ := by omega
      have hget : (m.head.take i₀)[r.1 - (m.head.length - i₀)]'(by simp; omega) =
          (m.head.drop (m.head.length - i₀))[r.1 - (m.head.length - i₀)]'(by simp; omega) := by
        simp [hdrop]
      rw [List.getElem_take, List.getElem_drop] at hget
      have hsum : m.head.length - i₀ + (r.1 - (m.head.length - i₀)) = r.1 := by omega
      rw [hget]
      congr 1
  · have hr_lt := r.2
    have hk_nn : 0 ≤ (m.head.length : ℤ) - (i₀ : ℤ) + (r.1 : ℤ) := by omega
    have hk_lt : (m.head.length : ℤ) - (i₀ : ℤ) + (r.1 : ℤ) <
        ((m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail).length : ℤ) := by
      rw [hW_len]; omega
    rw [hp_eq ((m.head.length : ℤ) - (i₀ : ℤ) + (r.1 : ℤ)) hk_nn hk_lt]
    have htoNat : ((m.head.length : ℤ) - (i₀ : ℤ) + (r.1 : ℤ)).toNat =
        (m.head.length - i₀) + r.1 := by omega
    have hr2 : (m.head.length - i₀) + r.1 <
        (m.head.take (m.head.length - i₀) ++ m.head ++ [h]).length := by
      simp [hpref_len]
    have hr3 : (m.head.length - i₀) + r.1 <
        (m.head.take (m.head.length - i₀) ++ m.head).length := by
      simp [hpref_len]
    have hr1 : (m.head.take (m.head.length - i₀)).length ≤ (m.head.length - i₀) + r.1 := by
      omega
    simp only [htoNat, List.getElem_append_left hr2, List.getElem_append_left hr3,
      List.getElem_append_right hr1, hpref_len]
    congr 1
    omega

private lemma near_witness_elem_tail_window {A : Type*} {m : MarkerPair A} {i₀ : ℕ}
    (hi₀ : i₀ < m.head.length) {h : A} (p : ℤ → A)
    (hp_eq : ∀ (k : ℤ) (hk0 : 0 ≤ k) (hkW : k < ((m.head.take (m.head.length - i₀) ++
        m.head ++ [h] ++ m.tail).length : ℤ)),
      p k = (m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail)[k.toNat]'(by omega))
    {t : ℕ} (ht : t < (m.head.drop (i₀ + 1) ++ [h] ++ m.tail).length) :
    p ((m.head.length : ℤ) + 1 + (t : ℤ)) = (m.head.drop (i₀ + 1) ++ [h] ++ m.tail)[t] := by
  have hpref_len : (m.head.take (m.head.length - i₀)).length = m.head.length - i₀ := by
    simp
  have hW_len : (m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail).length =
      (m.head.length - i₀) + m.head.length + 1 + m.tail.length := by
    simp [hpref_len]; omega
  have ht_lt : t < (m.head.length - (i₀ + 1)) + 1 + m.tail.length := by
    simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil] at ht
    omega
  have hk_nn : 0 ≤ (m.head.length : ℤ) + 1 + (t : ℤ) := by omega
  have hk_lt : (m.head.length : ℤ) + 1 + (t : ℤ) <
      ((m.head.take (m.head.length - i₀) ++ m.head ++ [h] ++ m.tail).length : ℤ) := by
    rw [hW_len]; omega
  rw [hp_eq ((m.head.length : ℤ) + 1 + (t : ℤ)) hk_nn hk_lt]
  have htoNat : ((m.head.length : ℤ) + 1 + (t : ℤ)).toNat = m.head.length + 1 + t := by omega
  simp only [htoNat]
  by_cases ht1 : t < m.head.length - (i₀ + 1)
  · have hlt2 : m.head.length + 1 + t <
        (m.head.take (m.head.length - i₀) ++ m.head ++ [h]).length := by
      simp [hpref_len]; omega
    have hlt3 : m.head.length + 1 + t <
        (m.head.take (m.head.length - i₀) ++ m.head).length := by
      simp [hpref_len]; omega
    have hge1 : (m.head.take (m.head.length - i₀)).length ≤ m.head.length + 1 + t := by omega
    have ht_drop : t < (m.head.drop (i₀ + 1) ++ [h]).length := by simp; omega
    have ht_drop1 : t < (m.head.drop (i₀ + 1)).length := by simp; omega
    simp only [List.getElem_append_left hlt2, List.getElem_append_left hlt3,
      List.getElem_append_right hge1, hpref_len,
      List.getElem_append_left ht_drop, List.getElem_append_left ht_drop1, List.getElem_drop]
    congr 1
    omega
  · by_cases ht2 : t = m.head.length - (i₀ + 1)
    · have hlt2 : m.head.length + 1 + t <
          (m.head.take (m.head.length - i₀) ++ m.head ++ [h]).length := by
        simp [hpref_len]; omega
      have hge3 : (m.head.take (m.head.length - i₀) ++ m.head).length ≤ m.head.length + 1 + t := by
        simp [hpref_len]; omega
      have ht_drop : t < (m.head.drop (i₀ + 1) ++ [h]).length := by simp; omega
      have hge_drop1 : (m.head.drop (i₀ + 1)).length ≤ t := by simp; omega
      rw [List.getElem_append_left hlt2, List.getElem_append_right hge3,
        List.getElem_append_left ht_drop, List.getElem_append_right hge_drop1]
      have hsub1 : m.head.length + 1 + t -
          (m.head.take (m.head.length - i₀) ++ m.head).length = 0 := by
        simp [hpref_len]; omega
      have hsub2 : t - (m.head.drop (i₀ + 1)).length = 0 := by simp; omega
      simp only [hsub1, hsub2, List.getElem_cons_zero]
    · have hge2 : (m.head.take (m.head.length - i₀) ++ m.head ++ [h]).length ≤
          m.head.length + 1 + t := by
        simp [hpref_len]; omega
      have hge_drop : (m.head.drop (i₀ + 1) ++ [h]).length ≤ t := by simp; omega
      rw [List.getElem_append_right hge2, List.getElem_append_right hge_drop]
      congr 1
      simp [hpref_len]; omega

private lemma near_not_matchesAt_lt {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {m : MarkerPair A} (hn : 0 < m.head.length) {q : ℤ → A}
    (hq_lt : ∀ k : ℤ, k < 0 → q k = twoSymbolFlip hcard (m.head[0]'hn))
    {k : ℤ} (hk : k < (m.head.length : ℤ)) : ¬ m.MatchesAt q k := by
  intro hmatch
  have h0 := (MarkerPair.matchesAt_iff.mp hmatch).1 ⟨0, hn⟩
  have hcoord : k - (m.head.length : ℤ) + ((0 : ℕ) : ℤ) < 0 := by omega
  rw [hq_lt _ hcoord] at h0
  exact twoSymbolFlip_ne hcard _ h0

private lemma near_not_matchesAt_gt {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {m : MarkerPair A} (hm : 1 ≤ m.tail.length) {L : ℕ} {q : ℤ → A}
    (hq_ge : ∀ k : ℤ, (L : ℤ) ≤ k →
      q k = twoSymbolFlip hcard (m.tail[m.tail.length - 1]'(by omega)))
    {k : ℤ} (hk : (L : ℤ) ≤ k + (m.tail.length : ℤ)) : ¬ m.MatchesAt q k := by
  intro hmatch
  have hm1 := (MarkerPair.matchesAt_iff.mp hmatch).2 ⟨m.tail.length - 1, by omega⟩
  have hcoord : (L : ℤ) ≤ k + 1 + ((m.tail.length - 1 : ℕ) : ℤ) := by omega
  rw [hq_ge _ hcoord] at hm1
  exact twoSymbolFlip_ne hcard _ hm1

/-- **Near-star unsaturation (head case)**: if `m.head` is unsaturated at some `i` satisfying
`m.head.length ≤ i.1 + m.tail.length` (near `*`), then `singleMarkerEndo hcard m` is not
injective. -/
theorem not_injective_singleMarkerEndo_of_head_near {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (i : Fin m.head.length)
    (hnear : m.head.length ≤ i.1 + m.tail.length) (hunsat : ¬ m.IsHeadSaturatedAt i) :
    ¬ Injective (singleMarkerEndo hcard m) := by
  obtain ⟨⟨h, hh_pre⟩, hsuf⟩ := MarkerPair.not_isHeadSaturatedAt_iff.mp hunsat
  let n := m.head.length
  let mLen := m.tail.length
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hm_pos : 1 ≤ mLen := by have := i.2; omega
  let W : List A := m.head.take (n - i.1) ++ m.head ++ [h] ++ m.tail
  let a₀ : A := twoSymbolFlip hcard (m.head[0]'hn_pos)
  let b₀ : A := twoSymbolFlip hcard (m.tail[mLen - 1]'(by omega))
  let p : ℤ → A := fun k ↦
    if hk0 : 0 ≤ k then if hkW : k.toNat < W.length then W[k.toNat] else b₀ else a₀
  have hp_eq : ∀ (k : ℤ) (hk0 : 0 ≤ k) (hkW : k < (W.length : ℤ)),
      p k = W[k.toNat]'(by omega) := fun k hk0 hkW ↦ by
    simp only [p, hk0, ↓reduceDIte]
    have hk_nat : k.toNat < W.length := by omega
    simp [hk_nat]
  have hp_lt0 : ∀ k : ℤ, k < 0 → p k = a₀ := fun k hk ↦ by
    have hk0 : ¬ 0 ≤ k := not_le.mpr hk
    simp [p, hk0]
  have hp_geW : ∀ k : ℤ, (W.length : ℤ) ≤ k → p k = b₀ := fun k hk ↦ by
    have hk0 : 0 ≤ k := by omega
    have hkW : ¬ k.toNat < W.length := by omega
    simp [p, hk0, hkW]
  have hpref_len : (m.head.take (n - i.1)).length = n - i.1 := by simp; omega
  have hW_len : W.length = 2 * n - i.1 + 1 + mLen := by
    have := i.2
    simp only [W, List.length_append, List.length_cons, List.length_nil, hpref_len]
    change (n - i.1) + n + 1 + mLen = 2 * n - i.1 + 1 + mLen
    omega
  obtain ⟨hp_head0, hp_head_shift⟩ := near_witness_elem_head_prefix i.2 hsuf p hp_eq
  have hp_tail_win := fun {t : ℕ} (ht : t < (m.head.drop (i.1 + 1) ++ [h] ++ m.tail).length) ↦
    near_witness_elem_tail_window i.2 p hp_eq ht
  let sStar : ℤ := 2 * (n : ℤ) - (i.1 : ℤ)
  have hp_n : p (n : ℤ) = m.head[i.1] := by
    have hidx : (n : ℤ) = (n - i.1 : ℤ) + (i.1 : ℤ) := by have := i.2; omega
    rw [hidx]
    exact hp_head_shift i
  have hp_sStar : p sStar = h := by
    have hlen : n - (i.1 + 1) < (m.head.drop (i.1 + 1) ++ [h] ++ m.tail).length := by
      simp; omega
    have hidx : sStar = (n : ℤ) + 1 + ((n - (i.1 + 1) : ℕ) : ℤ) := by have := i.2; omega
    rw [hidx, hp_tail_win hlen]
    have hlt : n - (i.1 + 1) < (m.head.drop (i.1 + 1) ++ [h]).length := by simp; omega
    have hge : (m.head.drop (i.1 + 1)).length ≤ n - (i.1 + 1) := by simp [n]
    rw [List.getElem_append_left hlt, List.getElem_append_right hge]
    have hsub : n - (i.1 + 1) - (m.head.drop (i.1 + 1)).length = 0 := by simp [n]
    simp only [hsub, List.getElem_cons_zero]
  have hmatch_n : m.MatchesAt p (n : ℤ) := by
    rw [MarkerPair.matchesAt_iff]
    refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩
    · have hidx : (n : ℤ) - (n : ℤ) + (r.1 : ℤ) = (r.1 : ℤ) := by omega
      rw [hidx]
      exact hp_head0 r
    · have hj_lt : j.1 < (m.head.drop (i.1 + 1) ++ [h] ++ m.tail).length := by simp; omega
      rw [hp_tail_win hj_lt]
      exact (hh_pre.getElem j.2).symm
  have hmatch_sStar : m.MatchesAt p sStar := by
    rw [MarkerPair.matchesAt_iff]
    refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩
    · have hidx : sStar - (n : ℤ) + (r.1 : ℤ) = (n - i.1 : ℤ) + (r.1 : ℤ) := by
        have := i.2; omega
      rw [hidx]
      exact hp_head_shift r
    · have hidx : sStar + 1 + (j.1 : ℤ) = (n : ℤ) + 1 + ((n - i.1 + j.1 : ℕ) : ℤ) := by
        have := i.2; omega
      have hlen : n - i.1 + j.1 < (m.head.drop (i.1 + 1) ++ [h] ++ m.tail).length := by
        have := i.2; simp; omega
      rw [hidx, hp_tail_win hlen]
      have hge : (m.head.drop (i.1 + 1) ++ [h]).length ≤ n - i.1 + j.1 := by
        have := i.2; simp; omega
      rw [List.getElem_append_right hge]
      congr 1
      have := i.2; simp; omega
  have hj₀_lt : n - i.1 - 1 < mLen := by have := i.2; omega
  have htail_j₀ : m.tail[n - i.1 - 1] = h := by
    have hm_tail := (MarkerPair.matchesAt_iff.mp hmatch_n).2 ⟨n - i.1 - 1, hj₀_lt⟩
    have hidx : (n : ℤ) + 1 + ((n - i.1 - 1 : ℕ) : ℤ) = sStar := by have := i.2; omega
    rw [hidx, hp_sStar] at hm_tail
    exact hm_tail.symm
  let φ := singleMarkerEndo hcard m
  have horbit : ∀ r : ℕ, 1 ≤ r →
      (∀ k : ℤ, k < (n : ℤ) → φ^[r] p k = p k) ∧
      (∀ k : ℤ, sStar < k → φ^[r] p k = p k) ∧
      φ^[r] p (n : ℤ) = twoSymbolFlip hcard m.head[i.1] ∧
      φ^[r] p sStar = twoSymbolFlip hcard h := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        rw [Function.iterate_one]
        refine ⟨fun k hk ↦ singleMarkerEndo_of_not_matchesAt hcard
            (near_not_matchesAt_lt hcard hn_pos hp_lt0 hk),
          fun k hk ↦ singleMarkerEndo_of_not_matchesAt hcard
            (near_not_matchesAt_gt hcard hm_pos hp_geW (by have := i.2; rw [hW_len]; omega)),
          ?_, ?_⟩
        · dsimp only [φ]
          rw [singleMarkerEndo_of_matchesAt hcard hmatch_n, hp_n]
        · dsimp only [φ]
          rw [singleMarkerEndo_of_matchesAt hcard hmatch_sStar, hp_sStar]
      · obtain ⟨ih_lt, ih_gt, ih_n, ih_sStar⟩ := ih (by omega)
        have hq_lt : ∀ k : ℤ, k < 0 → φ^[r] p k = a₀ := fun k hk ↦
          (ih_lt k (by omega)).trans (hp_lt0 k hk)
        have hq_ge : ∀ k : ℤ, (W.length : ℤ) ≤ k → φ^[r] p k = b₀ := fun k hk ↦
          (ih_gt k (by omega)).trans (hp_geW k hk)
        have hn_no : ¬ m.MatchesAt (φ^[r] p) (n : ℤ) := fun hmatch ↦ by
          have hm_j₀ := (MarkerPair.matchesAt_iff.mp hmatch).2 ⟨n - i.1 - 1, hj₀_lt⟩
          have hidx : (n : ℤ) + 1 + ((n - i.1 - 1 : ℕ) : ℤ) = sStar := by have := i.2; omega
          rw [hidx, ih_sStar, htail_j₀] at hm_j₀
          exact twoSymbolFlip_ne hcard h hm_j₀
        have hsStar_no : ¬ m.MatchesAt (φ^[r] p) sStar := fun hmatch ↦ by
          have hm_i := (MarkerPair.matchesAt_iff.mp hmatch).1 i
          have hidx : sStar - (n : ℤ) + (i.1 : ℤ) = (n : ℤ) := by omega
          rw [hidx, ih_n] at hm_i
          exact twoSymbolFlip_ne hcard m.head[i.1] hm_i
        rw [Function.iterate_succ_apply']
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
        · dsimp only [φ]
          rw [singleMarkerEndo_of_not_matchesAt hcard
            (near_not_matchesAt_lt hcard hn_pos hq_lt hk), ih_lt k hk]
        · dsimp only [φ]
          rw [singleMarkerEndo_of_not_matchesAt hcard
            (near_not_matchesAt_gt hcard hm_pos hq_ge (by have := i.2; rw [hW_len]; omega)),
            ih_gt k hk]
        · dsimp only [φ]
          rw [singleMarkerEndo_of_not_matchesAt hcard hn_no, ih_n]
        · dsimp only [φ]
          rw [singleMarkerEndo_of_not_matchesAt hcard hsStar_no, ih_sStar]
  have hneq : ∀ r : ℕ, 1 ≤ r → φ^[r] p ≠ p := fun r hr heq ↦ by
    have h0 := congrFun heq (n : ℤ)
    rw [(horbit r hr).2.2.1, hp_n] at h0
    exact twoSymbolFlip_ne hcard m.head[i.1] h0
  let midLen : ℕ := n - i.1 + 1
  let proj : ℕ → (Fin midLen → A) := fun r t ↦ φ^[r + 1] p ((n : ℤ) + (t.1 : ℤ))
  obtain ⟨a, b, hab, hproj⟩ := Finite.exists_ne_map_eq_of_infinite proj
  have heq_ab : φ^[a + 1] p = φ^[b + 1] p := by
    obtain ⟨ha_lt, ha_gt, _, _⟩ := horbit (a + 1) (by omega)
    obtain ⟨hb_lt, hb_gt, _, _⟩ := horbit (b + 1) (by omega)
    funext k
    by_cases hk1 : k < (n : ℤ)
    · exact (ha_lt k hk1).trans (hb_lt k hk1).symm
    · by_cases hk2 : sStar < k
      · exact (ha_gt k hk2).trans (hb_gt k hk2).symm
      · have hk_mid : (k - (n : ℤ)).toNat < midLen := by have := i.2; omega
        have hk_eq : (n : ℤ) + (((k - (n : ℤ)).toNat : ℕ) : ℤ) = k := by omega
        have h := congrFun hproj ⟨(k - (n : ℤ)).toNat, hk_mid⟩
        simpa only [proj, hk_eq] using h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_injective_of_iterate_collision hneq ⟨a + 1, b + 1, by omega, heq_ab⟩
  · exact not_injective_of_iterate_collision hneq ⟨b + 1, a + 1, by omega, heq_ab.symm⟩

/-- **Near-star unsaturation (head case, non-bijective)**: if `m.head` is unsaturated at some `i`
satisfying `m.head.length ≤ i.1 + m.tail.length`, then `singleMarkerEndo hcard m` is not
bijective. -/
theorem not_bijective_singleMarkerEndo_of_head_near {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (i : Fin m.head.length)
    (hnear : m.head.length ≤ i.1 + m.tail.length) (hunsat : ¬ m.IsHeadSaturatedAt i) :
    ¬ Bijective (singleMarkerEndo hcard m) :=
  fun h ↦ not_injective_singleMarkerEndo_of_head_near hcard i hnear hunsat h.1

/-- **Near-star unsaturation (tail case)**: if `m.tail` is unsaturated at some `j` satisfying
`j.1 + 1 ≤ m.head.length` (near `*`), then `singleMarkerEndo hcard m` is not injective. -/
theorem not_injective_singleMarkerEndo_of_tail_near {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (j : Fin m.tail.length)
    (hnear : j.1 + 1 ≤ m.head.length) (hunsat : ¬ m.IsTailSaturatedAt j) :
    ¬ Injective (singleMarkerEndo hcard m) := by
  let i : Fin m.rev.head.length := ⟨m.tail.length - 1 - j.1, by
    simp only [MarkerPair.rev_head, List.length_reverse]; omega⟩
  have hnear_rev : m.rev.head.length ≤ i.1 + m.rev.tail.length := by
    simp only [MarkerPair.rev_head, MarkerPair.rev_tail, List.length_reverse, i]
    omega
  have hunsat_rev : ¬ m.rev.IsHeadSaturatedAt i := by
    rw [MarkerPair.isHeadSaturatedAt_rev_iff]
    have hidx : (⟨m.tail.length - 1 - i.1, by
        have := j.2; dsimp only [i]; omega⟩ : Fin m.tail.length) = j := by
      ext; dsimp only [i]; omega
    rwa [hidx]
  rw [← injective_singleMarkerEndo_rev_iff hcard m]
  exact not_injective_singleMarkerEndo_of_head_near hcard i hnear_rev hunsat_rev

/-- **Near-star unsaturation (tail case, non-bijective)**: if `m.tail` is unsaturated at some `j`
satisfying `j.1 + 1 ≤ m.head.length`, then `singleMarkerEndo hcard m` is not bijective. -/
theorem not_bijective_singleMarkerEndo_of_tail_near {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (j : Fin m.tail.length)
    (hnear : j.1 + 1 ≤ m.head.length) (hunsat : ¬ m.IsTailSaturatedAt j) :
    ¬ Bijective (singleMarkerEndo hcard m) :=
  fun h ↦ not_injective_singleMarkerEndo_of_tail_near hcard j hnear hunsat h.1

end NearStarUnsaturation

section FarStarUnsaturation

private lemma far_take_suffix_drop {A : Type*} {m : MarkerPair A} {i₀ : Fin m.head.length}
    (hfar : i₀.1 + m.tail.length < m.head.length) (hsuf : m.head.take i₀.1 <:+ m.head)
    (hpre : m.tail <+: m.head.drop (i₀.1 + 1))
    (hmin : ∀ k : Fin m.head.length, k.1 < i₀.1 → m.IsHeadSaturatedAt k) (x₀ : A) :
    m.head.take i₀.1 <:+ m.head.drop (i₀.1 + 1) := by
  let n := m.head.length
  let P := m.head.drop i₀.1
  let L := P.length
  have hL : L = n - i₀.1 := by simp [L, P, n]
  have hle_drop : i₀.1 ≤ (m.head.drop (i₀.1 + 1)).length := by
    by_contra! hlt
    have hL_le : L ≤ i₀.1 := by
      simp only [List.length_drop] at hlt
      simp only [L, P, List.length_drop]
      omega
    let k : ℕ := i₀.1 - L
    have hk_def : k = i₀.1 - L := rfl
    have hk_lt_i₀ : k < i₀.1 := by have := i₀.2; rw [hk_def, hL]; omega
    have hk_lt_n : k < n := by have := i₀.2; omega
    have hP_suf : P <:+ m.head.take i₀.1 := by
      rw [isSuffix_iff_forall_getElem]
      refine ⟨by simp [P]; omega, fun r hr ↦ ?_⟩
      have hrL : r < L := hr
      have hlen_take : (m.head.take i₀.1).length = i₀.1 := by simp
      have hk_r : k + r < i₀.1 := by omega
      have hget1 := hsuf.getElem (by omega : k + r < (m.head.take i₀.1).length)
      have hidx : m.head.length - (m.head.take i₀.1).length + (k + r) = i₀.1 + r := by
        rw [hlen_take, hk_def, hL]; omega
      have hget1' : m.head[k + r] = m.head[i₀.1 + r]'(by rw [hL] at hrL; omega) := by
        simpa only [List.getElem_take, hidx] using hget1
      have hgetP : P[r] = m.head[i₀.1 + r]'(by rw [hL] at hrL; omega) := by
        simp [P]
      have hidx2 : (m.head.take i₀.1).length - P.length + r = k + r := by
        rw [hlen_take]
      rw [hgetP, ← hget1']
      simp only [List.getElem_take, hidx2]
    have htake_eq : m.head.take i₀.1 = m.head.take k ++ P := by
      have hsplit := (List.take_append_drop k (m.head.take i₀.1)).symm
      rw [List.take_take, Nat.min_eq_left hk_lt_i₀.le] at hsplit
      have hdrop_eq : (m.head.take i₀.1).drop k = P := by
        have h1 := List.suffix_iff_eq_drop.mp hP_suf
        have hlen_take : (m.head.take i₀.1).length = i₀.1 := by simp
        rw [hlen_take] at h1
        exact h1.symm
      rwa [hdrop_eq] at hsplit
    have hhead_eq : m.head = m.head.take k ++ P ++ P := by
      have h1 := (List.take_append_drop i₀.1 m.head).symm
      rwa [htake_eq] at h1
    obtain ⟨Q, hQ⟩ := hsuf
    have hQP : Q ++ (m.head.take k ++ P) = m.head.take k ++ P ++ P :=
      calc Q ++ (m.head.take k ++ P)
          = Q ++ m.head.take i₀.1 := by rw [htake_eq]
        _ = m.head := hQ
        _ = m.head.take k ++ P ++ P := hhead_eq
    have hQ_comm : Q ++ m.head.take k = m.head.take k ++ P := by
      have h1 : (Q ++ m.head.take k) ++ P = (m.head.take k ++ P) ++ P := by
        simpa [List.append_assoc] using hQP
      exact List.append_cancel_right h1
    have hhead_suf : m.head = (Q ++ Q) ++ m.head.take k := by
      calc m.head = (m.head.take k ++ P) ++ P := hhead_eq
        _ = (Q ++ m.head.take k) ++ P := by rw [hQ_comm]
        _ = Q ++ (m.head.take k ++ P) := by rw [List.append_assoc]
        _ = Q ++ (Q ++ m.head.take k) := by rw [hQ_comm]
        _ = (Q ++ Q) ++ m.head.take k := by rw [List.append_assoc]
    have hk_suf : m.head.take k <:+ m.head := ⟨Q ++ Q, hhead_suf.symm⟩
    have hdrop_k : m.head.drop (k + 1) = m.head.drop (i₀.1 + 1) ++ P := by
      have hlen_k : (m.head.take k).length = k := by simp; omega
      have hP_cons : P = m.head[i₀.1] :: m.head.drop (i₀.1 + 1) :=
        List.drop_eq_getElem_cons i₀.2
      have h1 : m.head = m.head.take k ++ (m.head[i₀.1] :: (m.head.drop (i₀.1 + 1) ++ P)) := by
        conv_lhs => rw [hhead_eq, List.append_assoc]
        conv_lhs => arg 2; arg 1; rw [hP_cons]
        rw [List.cons_append]
      calc m.head.drop (k + 1)
          = (m.head.drop k).drop 1 := by rw [List.drop_drop, add_comm]
        _ = (m.head[i₀.1] :: (m.head.drop (i₀.1 + 1) ++ P)).drop 1 := by
            conv_lhs => arg 2; rw [h1, List.drop_left' hlen_k]
        _ = m.head.drop (i₀.1 + 1) ++ P := rfl
    have hpre_k : ∀ x : A, m.tail <+: m.head.drop (k + 1) ++ [x] ++ m.tail := fun x ↦ by
      rw [hdrop_k]
      simp only [List.append_assoc]
      exact hpre.trans (List.prefix_append _ _)
    rcases MarkerPair.isHeadSaturatedAt_iff.mp (hmin ⟨k, hk_lt_n⟩ hk_lt_i₀) with hno | hno
    · exact hno x₀ (hpre_k x₀)
    · exact hno hk_suf
  rw [isSuffix_iff_forall_getElem]
  refine ⟨by simpa using hle_drop, fun r hr ↦ ?_⟩
  have hr_lt : r < i₀.1 := by simpa [List.length_take] using hr
  have h1 := hsuf.getElem hr
  have hlen_take : (m.head.take i₀.1).length = i₀.1 := by simp
  have hle' : i₀.1 ≤ n - (i₀.1 + 1) := by simpa [n] using hle_drop
  have hget_drop : (m.head.drop (i₀.1 + 1))[(m.head.drop (i₀.1 + 1)).length - i₀.1 + r] =
      m.head[n - i₀.1 + r]'(by have := i₀.2; omega) := by
    rw [List.getElem_drop]
    congr 1
    have := i₀.2; simp [n]; omega
  have hidx_eq : m.head.length - (m.head.take i₀.1).length + r = n - i₀.1 + r := by
    rw [hlen_take]
  simp only [List.getElem_take, hidx_eq] at h1
  simp only [hlen_take]
  rw [hget_drop, ← h1, List.getElem_take]

/-- **Far-from-star unsaturation (head case)**: if `m.head` is unsaturated
at some `i` satisfying `i.1 + m.tail.length < m.head.length` (far from `*`), then
`singleMarkerEndo hcard m` is not injective. -/
theorem not_injective_singleMarkerEndo_of_head_far {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (i : Fin m.head.length)
    (hfar : i.1 + m.tail.length < m.head.length) (hunsat : ¬ m.IsHeadSaturatedAt i) :
    ¬ Injective (singleMarkerEndo hcard m) := by
  classical
  let S : Finset (Fin m.head.length) := Finset.univ.filter fun k ↦ ¬ m.IsHeadSaturatedAt k
  have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hunsat⟩
  let i₀ : Fin m.head.length := S.min' ⟨i, hi_mem⟩
  have hi₀_spec : i₀ ∈ S := Finset.min'_mem S ⟨i, hi_mem⟩
  have hi₀_unsat : ¬ m.IsHeadSaturatedAt i₀ := (Finset.mem_filter.mp hi₀_spec).2
  have hi₀_le_i : i₀.1 ≤ i.1 := Finset.min'_le S i hi_mem
  have hfar₀ : i₀.1 + m.tail.length < m.head.length := by omega
  have hi₀_min : ∀ k : Fin m.head.length, k.1 < i₀.1 → m.IsHeadSaturatedAt k := by
    intro k hk
    by_contra hnk
    have hle := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnk⟩)
    exact Nat.not_lt_of_ge hle hk
  obtain ⟨⟨h, hh_pre⟩, hsuf⟩ := MarkerPair.not_isHeadSaturatedAt_iff.mp hi₀_unsat
  have hpre : m.tail <+: m.head.drop (i₀.1 + 1) := by
    rw [isPrefix_iff_forall_getElem]
    refine ⟨by simp; omega, fun j hj ↦ ?_⟩
    have h1 := hh_pre.getElem hj
    have hj_drop : j < (m.head.drop (i₀.1 + 1)).length := by simp; omega
    simpa only [List.append_assoc, List.getElem_append_left hj_drop] using h1
  have hsuf_drop : m.head.take i₀.1 <:+ m.head.drop (i₀.1 + 1) :=
    far_take_suffix_drop hfar₀ hsuf hpre hi₀_min h
  let P : List A := m.head.drop i₀.1
  have hP_len : P.length = m.head.length - i₀.1 := by simp [P]
  have hP_pos : 0 < P.length := by have := i₀.2; omega
  have hP : P ≠ [] := List.ne_nil_of_length_pos hP_pos
  let p : ℤ → A := periodicWord P hP
  have hp_sub : ∀ k : ℤ, p (k - (P.length : ℤ)) = p k := fun k ↦ by
    dsimp only [p]
    have h1 := (periodicWord_add_length P hP (k - (P.length : ℤ))).symm
    rwa [sub_add_cancel] at h1
  have hp_0 : p 0 = m.head[i₀.1] := by
    simp [p, P]
  have hmatch0 : m.MatchesAt p 0 := by
    rw [MarkerPair.matchesAt_iff]
    refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩
    · have hr_lt_n := r.2
      by_cases hr : i₀.1 ≤ r.1
      · let t : ℕ := r.1 - i₀.1
        have ht : t < P.length := by rw [hP_len]; omega
        have hidx : 0 - (m.head.length : ℤ) + (r.1 : ℤ) = (t : ℤ) - (P.length : ℤ) := by
          rw [hP_len]; omega
        rw [hidx, hp_sub]
        dsimp only [p]
        rw [periodicWord_natCast_lt P hP ht]
        simp [P, t]; congr 1; omega
      · have hr_lt : r.1 < i₀.1 := by omega
        let t : ℕ := P.length - i₀.1 + r.1
        have hlen_suf : (m.head.take i₀.1).length ≤ (m.head.drop (i₀.1 + 1)).length :=
          hsuf_drop.length_le
        have hi₀_lt_L : i₀.1 < P.length := by
          simp only [List.length_take, List.length_drop] at hlen_suf
          rw [hP_len]; omega
        have ht : t < P.length := by omega
        have hidx : 0 - (m.head.length : ℤ) + (r.1 : ℤ) =
            ((t : ℤ) - (P.length : ℤ)) - (P.length : ℤ) := by
          rw [hP_len]; omega
        rw [hidx, hp_sub, hp_sub]
        dsimp only [p]
        rw [periodicWord_natCast_lt P hP ht]
        have ht_pos : 1 ≤ t := by omega
        have hs_lt : t - 1 < (m.head.drop (i₀.1 + 1)).length := by rw [hP_len] at ht; simp; omega
        have hgetP : P[t] = (m.head.drop (i₀.1 + 1))[t - 1] := by
          simp [P, t]; congr 1; omega
        rw [hgetP]
        have hget_suf := hsuf_drop.getElem
          (by simp only [List.length_take, Fin.is_le', inf_of_le_left]; exact hr_lt)
        have hlen_take : (m.head.take i₀.1).length = i₀.1 := by simp
        have hlen_drop : (m.head.drop (i₀.1 + 1)).length - (m.head.take i₀.1).length + r.1 =
            t - 1 := by
          rw [hlen_take]; simp [t, P]; omega
        simp only [List.getElem_take, hlen_drop] at hget_suf
        exact hget_suf.symm
    · have hj_lt : 1 + j.1 < P.length := by rw [hP_len]; have := j.2; omega
      have hidx : (0 : ℤ) + 1 + (j.1 : ℤ) = ((1 + j.1 : ℕ) : ℤ) := by omega
      rw [hidx]
      dsimp only [p]
      rw [periodicWord_natCast_lt P hP hj_lt]
      have hgetP : P[1 + j.1] = (m.head.drop (i₀.1 + 1))[j.1]'(by simp; have := j.2; omega) := by
        simp [P]; congr 1; omega
      rw [hgetP]
      exact (hpre.getElem j.2).symm
  let φ := singleMarkerEndo hcard m
  have horbit : ∀ r : ℕ, 1 ≤ r →
      shift (P.length : ℤ) (φ^[r] p) = φ^[r] p ∧
      φ^[r] p 0 = twoSymbolFlip hcard m.head[i₀.1] := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        rw [Function.iterate_one]
        refine ⟨?_, ?_⟩
        · dsimp only [φ]
          rw [← singleMarkerEndo_shift hcard m, periodicWord_shift]
        · dsimp only [φ]
          rw [singleMarkerEndo_of_matchesAt hcard hmatch0, hp_0]
      · obtain ⟨ih_shift, ih_0⟩ := ih (by omega)
        have hno : ¬ m.MatchesAt (φ^[r] p) 0 := fun hmatch ↦ by
          have hi := (MarkerPair.matchesAt_iff.mp hmatch).1 i₀
          have hidx : 0 - (m.head.length : ℤ) + (i₀.1 : ℤ) = -(P.length : ℤ) := by omega
          have hper : φ^[r] p (-(P.length : ℤ)) = φ^[r] p 0 := by
            have hsh := congrFun ih_shift (-(P.length : ℤ))
            simpa only [shift_apply, add_neg_cancel] using hsh.symm
          rw [hidx, hper, ih_0] at hi
          exact twoSymbolFlip_ne hcard m.head[i₀.1] hi
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · dsimp only [φ]
          rw [← singleMarkerEndo_shift, ih_shift]
        · dsimp only [φ]
          rw [singleMarkerEndo_of_not_matchesAt hcard hno, ih_0]
  have hneq : ∀ r : ℕ, 1 ≤ r → φ^[r] p ≠ p := fun r hr heq ↦ by
    have h0 := congrFun heq 0
    rw [(horbit r hr).2, hp_0] at h0
    exact twoSymbolFlip_ne hcard m.head[i₀.1] h0
  let proj : ℕ → (Fin P.length → A) := fun r t ↦ φ^[r + 1] p (t.1 : ℤ)
  obtain ⟨a, b, hab, hproj⟩ := Finite.exists_ne_map_eq_of_infinite proj
  have heq_ab : φ^[a + 1] p = φ^[b + 1] p :=
    eq_of_shift_eq hP_pos (horbit (a + 1) (by omega)).1 (horbit (b + 1) (by omega)).1
      fun t ↦ congrFun hproj t
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_injective_of_iterate_collision hneq ⟨a + 1, b + 1, by omega, heq_ab⟩
  · exact not_injective_of_iterate_collision hneq ⟨b + 1, a + 1, by omega, heq_ab.symm⟩

/-- **Far-from-star unsaturation (head case, non-bijective)**: if `m.head` is unsaturated at some
`i` satisfying `i.1 + m.tail.length < m.head.length`, then `singleMarkerEndo hcard m` is not
bijective. -/
theorem not_bijective_singleMarkerEndo_of_head_far {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (i : Fin m.head.length)
    (hfar : i.1 + m.tail.length < m.head.length) (hunsat : ¬ m.IsHeadSaturatedAt i) :
    ¬ Bijective (singleMarkerEndo hcard m) :=
  fun h ↦ not_injective_singleMarkerEndo_of_head_far hcard i hfar hunsat h.1

/-- **Far-from-star unsaturation (tail case)**: if `m.tail` is unsaturated at some `j` satisfying
`m.head.length < j.1 + 1` (far from `*`), then `singleMarkerEndo hcard m` is not injective. -/
theorem not_injective_singleMarkerEndo_of_tail_far {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (j : Fin m.tail.length)
    (hfar : m.head.length < j.1 + 1) (hunsat : ¬ m.IsTailSaturatedAt j) :
    ¬ Injective (singleMarkerEndo hcard m) := by
  let i : Fin m.rev.head.length := ⟨m.tail.length - 1 - j.1, by
    simp only [MarkerPair.rev_head, List.length_reverse]; omega⟩
  have hfar_rev : i.1 + m.rev.tail.length < m.rev.head.length := by
    simp only [MarkerPair.rev_head, MarkerPair.rev_tail, List.length_reverse, i]
    omega
  have hunsat_rev : ¬ m.rev.IsHeadSaturatedAt i := by
    rw [MarkerPair.isHeadSaturatedAt_rev_iff]
    have hidx : (⟨m.tail.length - 1 - i.1, by
        have := j.2; dsimp only [i]; omega⟩ : Fin m.tail.length) = j := by
      ext; dsimp only [i]; omega
    rwa [hidx]
  rw [← injective_singleMarkerEndo_rev_iff hcard m]
  exact not_injective_singleMarkerEndo_of_head_far hcard i hfar_rev hunsat_rev

/-- **Far-from-star unsaturation (tail case, non-bijective)**: if `m.tail` is unsaturated at some
`j` satisfying `m.head.length < j.1 + 1`, then `singleMarkerEndo hcard m` is not bijective. -/
theorem not_bijective_singleMarkerEndo_of_tail_far {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (j : Fin m.tail.length)
    (hfar : m.head.length < j.1 + 1) (hunsat : ¬ m.IsTailSaturatedAt j) :
    ¬ Bijective (singleMarkerEndo hcard m) :=
  fun h ↦ not_injective_singleMarkerEndo_of_tail_far hcard j hfar hunsat h.1

/-- Any unsaturated single marker endomorphism is not injective. -/
theorem not_injective_singleMarkerEndo_of_not_isSaturated {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (hunsat : ¬ m.IsSaturated) :
    ¬ Injective (singleMarkerEndo hcard m) := by
  rw [MarkerPair.isSaturated_iff, not_and_or] at hunsat
  push Not at hunsat
  rcases hunsat with ⟨i, hi⟩ | ⟨j, hj⟩
  · by_cases hnear : m.head.length ≤ i.1 + m.tail.length
    · exact not_injective_singleMarkerEndo_of_head_near hcard i hnear hi
    · exact not_injective_singleMarkerEndo_of_head_far hcard i (by omega) hi
  · by_cases hnear : j.1 + 1 ≤ m.head.length
    · exact not_injective_singleMarkerEndo_of_tail_near hcard j hnear hj
    · exact not_injective_singleMarkerEndo_of_tail_far hcard j (by omega) hj

/-- Any unsaturated single marker endomorphism is not bijective. -/
theorem not_bijective_singleMarkerEndo_of_not_isSaturated {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {m : MarkerPair A} (hunsat : ¬ m.IsSaturated) :
    ¬ Bijective (singleMarkerEndo hcard m) :=
  fun h ↦ not_injective_singleMarkerEndo_of_not_isSaturated hcard hunsat h.1

end FarStarUnsaturation

/-! ### 5. Main equivalence theorem and full-shift automorphisms -/

section MainTheorem

/-- **Saturation Criterion**: for any marker pair `m` over a two-symbol finite
alphabet `A`, saturation of `m`, involutivity of `singleMarkerEndo hcard m`, and bijectivity of
`singleMarkerEndo hcard m` are pairwise equivalent. -/
theorem singleMarkerEndo_tfae {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) :
    List.TFAE [m.IsSaturated, Involutive (singleMarkerEndo hcard m),
      Bijective (singleMarkerEndo hcard m)] := by
  have h12 : m.IsSaturated → Involutive (singleMarkerEndo hcard m) :=
    involutive_singleMarkerEndo_of_isSaturated hcard
  have h23 : Involutive (singleMarkerEndo hcard m) → Bijective (singleMarkerEndo hcard m) :=
    Function.Involutive.bijective
  have h31 : Bijective (singleMarkerEndo hcard m) → m.IsSaturated := by
    intro hbij
    by_contra hunsat
    exact not_bijective_singleMarkerEndo_of_not_isSaturated hcard hunsat hbij
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨h12, fun h ↦ h31 (h23 h)⟩
  · exact ⟨fun h ↦ h23 (h12 h), h31⟩
  · exact ⟨fun h ↦ h31 (h23 h), h12⟩
  · exact Iff.rfl
  · exact ⟨h23, fun h ↦ h12 (h31 h)⟩
  · exact ⟨h31, fun h ↦ h23 (h12 h)⟩
  · exact ⟨fun h ↦ h12 (h31 h), h23⟩
  · exact Iff.rfl

/-- A single marker endomorphism is an involution if and only if its marker pair is saturated. -/
theorem isSaturated_iff_involutive_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    m.IsSaturated ↔ Involutive (singleMarkerEndo hcard m) :=
  (singleMarkerEndo_tfae hcard m).out 1 2

/-- A single marker endomorphism is bijective if and only if its marker pair is saturated. -/
theorem isSaturated_iff_bijective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    m.IsSaturated ↔ Bijective (singleMarkerEndo hcard m) :=
  (singleMarkerEndo_tfae hcard m).out 1 3

/-- A single marker endomorphism is injective if and only if its marker pair is saturated. -/
theorem isSaturated_iff_injective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    m.IsSaturated ↔ Injective (singleMarkerEndo hcard m) :=
  ⟨fun h ↦ ((isSaturated_iff_bijective_singleMarkerEndo hcard m).mp h).1, fun hinj ↦ by
    by_contra hunsat
    exact not_injective_singleMarkerEndo_of_not_isSaturated hcard hunsat hinj⟩

/-- A single marker endomorphism is bijective if and only if it is an involution. -/
theorem bijective_singleMarkerEndo_iff_involutive {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    Bijective (singleMarkerEndo hcard m) ↔ Involutive (singleMarkerEndo hcard m) :=
  (singleMarkerEndo_tfae hcard m).out 3 2

/-- A single marker endomorphism is injective if and only if it is bijective. -/
theorem injective_singleMarkerEndo_iff_bijective {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    Injective (singleMarkerEndo hcard m) ↔ Bijective (singleMarkerEndo hcard m) :=
  (isSaturated_iff_injective_singleMarkerEndo hcard m).symm.trans
    (isSaturated_iff_bijective_singleMarkerEndo hcard m)

/-- Construct the full-shift automorphism `FullShiftAut A ℤ` associated with any saturated marker
pair `m` over a discrete two-symbol alphabet `A`. -/
noncomputable def singleMarkerAutOfSaturated {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) (m : MarkerPair A) (hm : m.IsSaturated) :
    FullShiftAut A ℤ :=
  let hinv := involutive_singleMarkerEndo_of_isSaturated hcard hm
  let hcont := continuous_singleMarkerEndo hcard m
  ⟨{ toFun := singleMarkerEndo hcard m
     invFun := singleMarkerEndo hcard m
     left_inv := hinv
     right_inv := hinv
     continuous_toFun := hcont
     continuous_invFun := hcont },
    singleMarkerEndo_shift hcard m⟩

/-- Action of `singleMarkerAutOfSaturated` on `ℤ → A` agrees with `singleMarkerEndo`. -/
@[simp, grind =]
theorem coe_singleMarkerAutOfSaturated {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) (m : MarkerPair A) (hm : m.IsSaturated)
    (c : ℤ → A) :
    (singleMarkerAutOfSaturated hcard m hm).1 c = singleMarkerEndo hcard m c := rfl

/-- Every `singleMarkerAutOfSaturated` is self-inverse in `FullShiftAut A ℤ`. -/
@[simp]
theorem singleMarkerAutOfSaturated_inv {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) (m : MarkerPair A) (hm : m.IsSaturated) :
    (singleMarkerAutOfSaturated hcard m hm)⁻¹ = singleMarkerAutOfSaturated hcard m hm :=
  FullShiftAut.ext fun _ ↦ rfl

/-- Every `singleMarkerAutOfSaturated` has order dividing `2` in `FullShiftAut A ℤ`. -/
@[simp]
theorem singleMarkerAutOfSaturated_sq {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) (m : MarkerPair A) (hm : m.IsSaturated) :
    (singleMarkerAutOfSaturated hcard m hm) ^ 2 = 1 :=
  FullShiftAut.ext fun c ↦ by
    rw [FullShiftAut.pow_apply, Function.iterate_succ_apply', Function.iterate_one,
      coe_singleMarkerAutOfSaturated, coe_singleMarkerAutOfSaturated,
      involutive_singleMarkerEndo_of_isSaturated hcard hm c, FullShiftAut.one_apply]

/-- Every `singleMarkerAutOfSaturated` belongs to `singleMarkerAutSet hcard`. -/
theorem singleMarkerAutOfSaturated_mem_singleMarkerAutSet {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2) (m : MarkerPair A)
    (hm : m.IsSaturated) :
    singleMarkerAutOfSaturated hcard m hm ∈ singleMarkerAutSet hcard :=
  ⟨m, rfl⟩

end MainTheorem

/-! ### 6. Concrete Boolean witnesses -/

section ConcreteWitnesses

/-- Using `false` for `A` and `true` for `B`, the marker pair `B*BAA` is saturated. -/
theorem isSaturated_bbaa_bool :
    (⟨[true], [true, false, false]⟩ : MarkerPair Bool).IsSaturated := by
  decide

/-- Using `false` for `A` and `true` for `B`, the marker pair `A*BAA` is not saturated. -/
theorem not_isSaturated_abaa_bool :
    ¬ (⟨[false], [true, false, false]⟩ : MarkerPair Bool).IsSaturated := by
  decide

/-- The single marker endomorphism `B*BAA` on `ℤ → Bool` is an involution. -/
theorem involutive_singleMarkerEndo_bbaa_bool :
    Involutive (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, false]⟩) :=
  involutive_singleMarkerEndo_of_isSaturated _ isSaturated_bbaa_bool

/-- The single marker endomorphism `B*BAA` on `ℤ → Bool` is bijective. -/
theorem bijective_singleMarkerEndo_bbaa_bool :
    Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, false]⟩) :=
  (isSaturated_iff_bijective_singleMarkerEndo _ _).mp isSaturated_bbaa_bool

/-- The single marker endomorphism `B*BAA` yields a single marker automorphism in
`singleMarkerAutSet`. -/
theorem bbaaAut_mem_singleMarkerAutSet :
    singleMarkerAutOfSaturated (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, false]⟩ isSaturated_bbaa_bool ∈
      singleMarkerAutSet (by decide : Fintype.card Bool = 2) :=
  singleMarkerAutOfSaturated_mem_singleMarkerAutSet _ _ isSaturated_bbaa_bool

end ConcreteWitnesses

end SymbolicDynamics.FullShift
