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

public import PaperLib.Dynamics.SymbolicDynamics.Automorphism

/-!
# Marker Endomorphisms and Automorphisms of the Binary Full Shift

This module formalizes the foundational definitions, shift-commuting cellular-automaton
structure, worked examples, and combinatorial generation question for single and compound marker
endomorphisms on two-symbol bi-infinite sequences (`ℤ → A`), following Section 2 of
Ivan Cuezva, *Marker endomorphisms for complex Hénon maps* (`arXiv:2609.24449`).

## Main declarations

* `SymbolicDynamics.FullShift.twoSymbolFlip`: canonical non-identity involution on any finite
  two-symbol alphabet `A` (`Fintype.card A = 2`), with involution, uniqueness, permutation
  dichotomy (`perm_eq_one_or_twoSymbolFlip`), and Boolean specialization (`twoSymbolFlip_bool`).
* `SymbolicDynamics.FullShift.HasUniqueStar`, `SymbolicDynamics.FullShift.MarkerPair`,
  `SymbolicDynamics.FullShift.markerWordEquiv`: finite words on `Option A` with a unique wildcard
  `none` (`*`), bundled head-tail marker pairs `α * ω`, and their explicit equivalence.
* `SymbolicDynamics.FullShift.MarkerPair.MatchesAt`,
  `SymbolicDynamics.FullShift.MarkerPair.rev`, `SymbolicDynamics.FullShift.revSeq`: matching of a
  marker pair `α * ω` around coordinate `l : ℤ`, spatial marker reversal, and sequence reversal
  (`matchesAt_rev_revSeq`).
* `SymbolicDynamics.FullShift.singleMarkerEndo`,
  `SymbolicDynamics.FullShift.compoundMarkerEndo`,
  `SymbolicDynamics.FullShift.markerListLocalRule`,
  `SymbolicDynamics.FullShift.compoundMarkerEndo_eq_twoSidedCA`,
  `SymbolicDynamics.FullShift.singleMarkerEndo_eq_twoSidedCA`: single and compound marker
  endomorphisms, identification with centered two-sided cellular automata `Dynamics.twoSidedCA`,
  continuity over discrete two-symbol alphabets, shift commutation, and `twoSidedShift`
  semiconjugacy.
* `SymbolicDynamics.FullShift.IsSingleMarkerAut`,
  `SymbolicDynamics.FullShift.IsCompoundMarkerAut`,
  `SymbolicDynamics.FullShift.singleMarkerAutSet`,
  `SymbolicDynamics.FullShift.compoundMarkerAutSet`,
  `SymbolicDynamics.FullShift.HubbardCombinatorialQuestion`: single and compound marker
  automorphism sets inside `FullShiftAut A ℤ` and the combinatorial generation question asking
  whether `compoundMarkerAutSet` together with `FullShiftAut.twoSidedShiftAut A` generates
  `FullShiftAut A ℤ`.
* `SymbolicDynamics.FullShift.periodicWord`: bi-infinite periodic words and the three worked
  Section 2 examples on `Bool` (`B*BAA` on `BABAA`, non-injectivity of `A*BAA` via `BAA` and
  `BAB`, and period-`2` behavior of `[A*BAA, A*BABBA]` on `BAA`).

## Source correspondence

Corresponds to Section 2 of `main.tex`:

* Single marker words and endomorphisms: `HasUniqueStar`, `MarkerPair`, `markerWordEquiv`,
  `MarkerPair.MatchesAt`, `singleMarkerEndo`, `IsSingleMarkerAut`, `singleMarkerAutSet`.
* Compound marker words and endomorphisms: `compoundMarkerEndo`, `IsCompoundMarkerAut`,
  `compoundMarkerAutSet`, `singleMarkerAutSet_subset_compoundMarkerAutSet`.
* Continuity and shift commutation: `markerListLocalRule`, `compoundMarkerEndo_eq_twoSidedCA`,
  `singleMarkerEndo_eq_twoSidedCA`, `continuous_compoundMarkerEndo`,
  `continuous_singleMarkerEndo`, `compoundMarkerEndo_shift`, `singleMarkerEndo_shift`,
  `semiconj_compoundMarkerEndo_twoSidedShift`, `semiconj_singleMarkerEndo_twoSidedShift`.
* Worked periodic-word examples: `periodicWord`, `singleMarkerEndo_bbaa_periodic_babaa`,
  `singleMarkerEndo_abaa_periodic_baa`, `singleMarkerEndo_abaa_periodic_bab`,
  `not_injective_singleMarkerEndo_abaa`, `not_bijective_singleMarkerEndo_abaa`,
  `compoundMarkerEndo_abaa_ababba_periodic_baa`, `compoundMarkerEndo_abaa_ababba_sq_periodic_baa`.
* Combinatorial generation question: `HubbardCombinatorialQuestion`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Function Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Canonical flip on a two-symbol alphabet -/

section TwoSymbolFlip

/-- In any finite two-symbol alphabet `A`, every element `a : A` has a unique distinct element
`b ≠ a`. -/
theorem existsUnique_ne_of_card_eq_two {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (a : A) : ∃! b : A, b ≠ a := by
  classical
  have h1 : (Finset.univ.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
  refine ⟨b, ?_, fun c hc ↦ ?_⟩
  · have hmem : b ∈ Finset.univ.erase a := hb ▸ Finset.mem_singleton_self b
    exact (Finset.mem_erase.mp hmem).1
  · have hmem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
    rw [hb, Finset.mem_singleton] at hmem
    exact hmem

/-- Canonical non-identity involution on any finite two-symbol alphabet `A` (`Fintype.card A = 2`),
sending each `a : A` to the unique element `b ≠ a`. -/
noncomputable def twoSymbolFlip {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    Equiv.Perm A :=
  let f : A → A := fun a ↦ Classical.choose (existsUnique_ne_of_card_eq_two hcard a).exists
  have hf_ne : ∀ a : A, f a ≠ a := fun a ↦
    Classical.choose_spec (existsUnique_ne_of_card_eq_two hcard a).exists
  have hf_uniq : ∀ a b : A, b ≠ a → b = f a := fun a _ hb ↦
    (existsUnique_ne_of_card_eq_two hcard a).unique hb (hf_ne a)
  have hf_inv : Function.Involutive f := fun a ↦ (hf_uniq (f a) a (hf_ne a).symm).symm
  ⟨f, f, hf_inv, hf_inv⟩

/-- `twoSymbolFlip hcard a` is always distinct from `a`. -/
theorem twoSymbolFlip_ne {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) (a : A) :
    twoSymbolFlip hcard a ≠ a :=
  Classical.choose_spec (existsUnique_ne_of_card_eq_two hcard a).exists

/-- `twoSymbolFlip hcard` is an involutive map `A → A`. -/
theorem twoSymbolFlip_involutive {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    Function.Involutive (twoSymbolFlip hcard) :=
  fun a ↦ (twoSymbolFlip hcard).left_inv a

/-- Applying `twoSymbolFlip hcard` twice returns the original symbol. -/
@[simp]
theorem twoSymbolFlip_twoSymbolFlip {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (a : A) : twoSymbolFlip hcard (twoSymbolFlip hcard a) = a :=
  twoSymbolFlip_involutive hcard a

/-- `twoSymbolFlip hcard` is self-inverse as a permutation. -/
@[simp]
theorem twoSymbolFlip_symm {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    (twoSymbolFlip hcard).symm = twoSymbolFlip hcard :=
  Equiv.ext fun _ ↦ rfl

/-- Injectivity equivalence for `twoSymbolFlip hcard`. -/
theorem twoSymbolFlip_inj {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) {a b : A} :
    twoSymbolFlip hcard a = twoSymbolFlip hcard b ↔ a = b :=
  (twoSymbolFlip hcard).injective.eq_iff

/-- In a two-symbol alphabet, `b = twoSymbolFlip hcard a` holds if and only if `b ≠ a`. -/
theorem eq_twoSymbolFlip_iff_ne {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) {a b : A} :
    b = twoSymbolFlip hcard a ↔ b ≠ a :=
  ⟨fun h ↦ h ▸ twoSymbolFlip_ne hcard a,
    fun h ↦ (existsUnique_ne_of_card_eq_two hcard a).unique h (twoSymbolFlip_ne hcard a)⟩

/-- Every element `b` of a two-symbol alphabet equals either `a` or `twoSymbolFlip hcard a`. -/
theorem eq_or_eq_twoSymbolFlip {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) (a b : A) :
    b = a ∨ b = twoSymbolFlip hcard a :=
  (eq_or_ne b a).imp_right (eq_twoSymbolFlip_iff_ne hcard).mpr

/-- Every permutation of a two-symbol alphabet is either `1` or `twoSymbolFlip hcard`. -/
theorem perm_eq_one_or_twoSymbolFlip {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (g : Equiv.Perm A) : g = 1 ∨ g = twoSymbolFlip hcard := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  rcases eq_or_eq_twoSymbolFlip hcard a (g a) with hga | hga
  · left
    ext x
    rcases eq_or_eq_twoSymbolFlip hcard a x with rfl | rfl
    · simpa using hga
    · have hne : g (twoSymbolFlip hcard a) ≠ a := fun h ↦
        twoSymbolFlip_ne hcard a (g.injective (h.trans hga.symm))
      exact (eq_twoSymbolFlip_iff_ne hcard).mpr hne
  · right
    ext x
    rcases eq_or_eq_twoSymbolFlip hcard a x with rfl | rfl
    · exact hga
    · have hne : g (twoSymbolFlip hcard a) ≠ twoSymbolFlip hcard a := fun h ↦
        twoSymbolFlip_ne hcard a (g.injective (h.trans hga.symm))
      rcases eq_or_eq_twoSymbolFlip hcard a (g (twoSymbolFlip hcard a)) with h0 | h1
      · simpa using h0
      · exact (hne h1).elim

/-- On `Bool`, `twoSymbolFlip` agrees with Boolean negation `(!·)`. -/
@[simp]
theorem twoSymbolFlip_bool {hcard : Fintype.card Bool = 2} (b : Bool) :
    twoSymbolFlip hcard b = !b := by
  have hne : (!b) ≠ b := by cases b <;> decide
  exact ((eq_twoSymbolFlip_iff_ne hcard).mpr hne).symm

end TwoSymbolFlip

/-! ### 2. Marker words, `MarkerPair`, matching, and reversal -/

section MarkerWords

/-- Predicate asserting that a finite word `S : List (Option A)` contains the wildcard `none`
(`*`) exactly once. -/
def HasUniqueStar {A : Type*} (S : List (Option A)) : Prop :=
  have := Classical.typeDecidableEq A
  S.count none = 1

/-- Definitional expansion of `HasUniqueStar`. -/
theorem hasUniqueStar_def {A : Type*} (S : List (Option A)) :
    HasUniqueStar S = (have := Classical.typeDecidableEq A; S.count none = 1) := rfl

/-- Characterization of `HasUniqueStar S` via `List.countP Option.isNone = 1`. -/
theorem hasUniqueStar_iff_countP {A : Type*} {S : List (Option A)} :
    HasUniqueStar S ↔ S.countP Option.isNone = 1 := by
  classical
  change S.count none = 1 ↔ S.countP Option.isNone = 1
  rw [List.count_eq_countP]
  have hcp : S.countP (fun x : Option A ↦ x == none) = S.countP Option.isNone :=
    List.countP_congr fun x _ ↦ by cases x <;> simp
  rw [hcp]

/-- Characterization of `HasUniqueStar S` using any lawful `BEq A` instance. -/
theorem hasUniqueStar_iff_count {A : Type*} [BEq A] [LawfulBEq A] {S : List (Option A)} :
    HasUniqueStar S ↔ S.count none = 1 := by
  rw [hasUniqueStar_iff_countP, List.count_eq_countP]
  have hcp : S.countP Option.isNone = S.countP (fun x : Option A ↦ x == none) :=
    List.countP_congr fun x _ ↦ by cases x <;> simp
  rw [hcp]

/-- A marker pattern `α * ω` over an alphabet `A`, stored as the finite word `head` before `*`
and the finite word `tail` after `*`. -/
@[ext]
structure MarkerPair (A : Type*) where
  /-- Letters strictly to the left of `*`, ordered left-to-right. -/
  head : List A
  /-- Letters strictly to the right of `*`, ordered left-to-right. -/
  tail : List A
  deriving DecidableEq

/-- Split a `List (Option A)` at its first `none` into the prefix of `some`-wrapped letters
and the remaining `some`-wrapped letters. -/
def splitAtStar {A : Type*} : List (Option A) → List A × List A
  | [] => ([], [])
  | none :: rest => ([], rest.filterMap id)
  | some a :: rest =>
    let p := splitAtStar rest
    (a :: p.1, p.2)

/-- Splitting `head.map some ++ none :: tail.map some` at `none` recovers `(head, tail)`. -/
theorem splitAtStar_append_none {A : Type*} (h t : List A) :
    splitAtStar (h.map some ++ none :: t.map some) = (h, t) := by
  induction h with
  | nil => simp [splitAtStar]
  | cons a h ih => simp [splitAtStar, ih]

/-- Reassembling a word `S` with a unique `none` from `splitAtStar S` recovers `S`. -/
theorem append_none_splitAtStar {A : Type*} {S : List (Option A)}
    (hS : S.countP Option.isNone = 1) :
    (splitAtStar S).1.map some ++ none :: (splitAtStar S).2.map some = S := by
  induction S with
  | nil => simp at hS
  | cons x rest ih =>
    cases x with
    | none =>
      simp only [List.countP_cons, Option.isNone_none, ↓reduceIte] at hS
      have h0 : rest.countP Option.isNone = 0 := by omega
      simp only [splitAtStar, List.map_nil, List.nil_append, List.cons.injEq, true_and]
      clear ih hS
      induction rest with
      | nil => rfl
      | cons y ys ih2 =>
        cases y with
        | none => simp at h0
        | some b =>
          simp only [List.countP_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h0
          change List.map some (b :: List.filterMap id ys) = some b :: ys
          rw [List.map_cons, ih2 (by omega)]
    | some a =>
      simp only [List.countP_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hS
      simp [splitAtStar, ih hS]

/-- Every word `h.map some ++ none :: t.map some` contains `none` exactly once. -/
theorem hasUniqueStar_mk_word {A : Type*} (h t : List A) :
    HasUniqueStar (h.map some ++ none :: t.map some) := by
  rw [hasUniqueStar_iff_countP, List.countP_append, List.countP_cons]
  have h1 : (h.map (some : A → Option A)).countP Option.isNone = 0 := by
    rw [List.countP_map]
    simp [Function.comp_def]
  have h2 : (t.map (some : A → Option A)).countP Option.isNone = 0 := by
    rw [List.countP_map]
    simp [Function.comp_def]
  simp [h1, h2]

/-- Explicit equivalence between `MarkerPair A` and finite words on `Option A` containing `none`
(`*`) exactly once. -/
def markerWordEquiv (A : Type*) : MarkerPair A ≃ { S : List (Option A) // HasUniqueStar S } where
  toFun m := ⟨m.head.map some ++ none :: m.tail.map some, hasUniqueStar_mk_word m.head m.tail⟩
  invFun s := ⟨(splitAtStar s.1).1, (splitAtStar s.1).2⟩
  left_inv m := by
    ext : 1 <;> simp [splitAtStar_append_none]
  right_inv s := Subtype.ext (append_none_splitAtStar (hasUniqueStar_iff_countP.mp s.2))

/-- Underlying word of `markerWordEquiv A m`. -/
@[simp]
theorem markerWordEquiv_apply {A : Type*} (m : MarkerPair A) :
    (markerWordEquiv A m).1 = m.head.map some ++ none :: m.tail.map some := rfl

/-- Evaluating `(markerWordEquiv A).symm` on a split word `head.map some ++ none :: tail.map some`
recovers `⟨head, tail⟩`. -/
@[simp]
theorem markerWordEquiv_symm_apply {A : Type*} (head tail : List A)
    (hs : HasUniqueStar (head.map some ++ none :: tail.map some)) :
    (markerWordEquiv A).symm ⟨head.map some ++ none :: tail.map some, hs⟩ = ⟨head, tail⟩ :=
  (markerWordEquiv A).symm_apply_eq.mpr (Subtype.ext rfl)

/-- A marker pair `m` matches a configuration `c : ℤ → A` at position `l : ℤ` if `c` matches
`m.head` on `[l - m.head.length, l - 1]` and `m.tail` on `[l + 1, l + m.tail.length]`,
leaving coordinate `l` unconstrained. -/
def MarkerPair.MatchesAt {A : Type*} (m : MarkerPair A) (c : ℤ → A) (l : ℤ) : Prop :=
  (∀ i : Fin m.head.length, c (l - (m.head.length : ℤ) + (i.1 : ℤ)) = m.head[i.1]) ∧
    (∀ j : Fin m.tail.length, c (l + 1 + (j.1 : ℤ)) = m.tail[j.1])

/-- Definitional expansion of `MarkerPair.MatchesAt`. -/
theorem MarkerPair.matchesAt_def {A : Type*} (m : MarkerPair A) (c : ℤ → A) (l : ℤ) :
    m.MatchesAt c l =
      ((∀ i : Fin m.head.length, c (l - (m.head.length : ℤ) + (i.1 : ℤ)) = m.head[i.1]) ∧
        (∀ j : Fin m.tail.length, c (l + 1 + (j.1 : ℤ)) = m.tail[j.1])) := rfl

/-- Characterization of `MarkerPair.MatchesAt` by head and tail coordinate agreement. -/
@[simp, grind =]
theorem MarkerPair.matchesAt_iff {A : Type*} {m : MarkerPair A} {c : ℤ → A} {l : ℤ} :
    m.MatchesAt c l ↔
      (∀ i : Fin m.head.length, c (l - (m.head.length : ℤ) + (i.1 : ℤ)) = m.head[i.1]) ∧
        (∀ j : Fin m.tail.length, c (l + 1 + (j.1 : ℤ)) = m.tail[j.1]) :=
  Iff.rfl

/-- Shifting a configuration `c` by `g : ℤ` translates `MarkerPair.MatchesAt` positions by `g`.
-/
theorem MarkerPair.matchesAt_shift {A : Type*} (m : MarkerPair A) (g : ℤ) (c : ℤ → A) (l : ℤ) :
    m.MatchesAt (shift g c) l ↔ m.MatchesAt c (g + l) := by
  simp only [MarkerPair.matchesAt_iff, shift_apply]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [show g + (l - (m.head.length : ℤ) + (i.1 : ℤ)) =
      (g + l) - (m.head.length : ℤ) + (i.1 : ℤ) by omega]
  · rw [show g + (l + 1 + (j.1 : ℤ)) = (g + l) + 1 + (j.1 : ℤ) by omega]

/-- Congruence for `MarkerPair.MatchesAt`: matching at `l` depends only on coordinates in
`[l - m.head.length, l + m.tail.length] \ {l}`. -/
theorem MarkerPair.matchesAt_congr {A : Type*} (m : MarkerPair A) {c₁ c₂ : ℤ → A} {l : ℤ}
    (h : ∀ k : ℤ, l - (m.head.length : ℤ) ≤ k → k ≤ l + (m.tail.length : ℤ) → k ≠ l →
      c₁ k = c₂ k) :
    m.MatchesAt c₁ l ↔ m.MatchesAt c₂ l := by
  simp only [MarkerPair.matchesAt_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [h (l - (m.head.length : ℤ) + (i.1 : ℤ)) (by omega) (by omega) (by omega)]
  · rw [h (l + 1 + (j.1 : ℤ)) (by omega) (by omega) (by omega)]

/-- Decidability of `MarkerPair.MatchesAt` when the alphabet `A` has decidable equality. -/
instance MarkerPair.instDecidableMatchesAt {A : Type*} [DecidableEq A] (m : MarkerPair A)
    (c : ℤ → A) (l : ℤ) : Decidable (m.MatchesAt c l) :=
  decidable_of_iff
    ((∀ i : Fin m.head.length, c (l - (m.head.length : ℤ) + (i.1 : ℤ)) = m.head[i.1]) ∧
      (∀ j : Fin m.tail.length, c (l + 1 + (j.1 : ℤ)) = m.tail[j.1]))
    MarkerPair.matchesAt_iff.symm

/-- Spatial reversal of a marker pair `α * ω`, yielding `ωʳ * αʳ`. -/
def MarkerPair.rev {A : Type*} (m : MarkerPair A) : MarkerPair A :=
  ⟨m.tail.reverse, m.head.reverse⟩

/-- The head of `m.rev` is `m.tail.reverse`. -/
@[simp]
theorem MarkerPair.rev_head {A : Type*} (m : MarkerPair A) :
    m.rev.head = m.tail.reverse := rfl

/-- The tail of `m.rev` is `m.head.reverse`. -/
@[simp]
theorem MarkerPair.rev_tail {A : Type*} (m : MarkerPair A) :
    m.rev.tail = m.head.reverse := rfl

/-- Spatial marker reversal is an involution. -/
@[simp]
theorem MarkerPair.rev_rev {A : Type*} (m : MarkerPair A) :
    m.rev.rev = m := by
  ext <;> simp [MarkerPair.rev]

/-- Spatial coordinate reversal `k ↦ c (-k)` on two-sided sequences `ℤ → A`. -/
def revSeq {A : Type*} (c : ℤ → A) (k : ℤ) : A := c (-k)

/-- Definitional expansion of `revSeq`. -/
theorem revSeq_def {A : Type*} (c : ℤ → A) : revSeq c = fun k ↦ c (-k) := rfl

/-- Pointwise evaluation of `revSeq c` at coordinate `k : ℤ`. -/
@[simp, grind =]
theorem revSeq_apply {A : Type*} (c : ℤ → A) (k : ℤ) : revSeq c k = c (-k) := rfl

/-- Reversing coordinates twice recovers the original sequence. -/
@[simp]
theorem revSeq_revSeq {A : Type*} (c : ℤ → A) : revSeq (revSeq c) = c := by
  funext k
  simp

private lemma matchesAt_rev_revSeq_imp {A : Type*} (m : MarkerPair A) (c : ℤ → A) (l : ℤ)
    (h : m.rev.MatchesAt (revSeq c) l) : m.MatchesAt c (-l) := by
  rw [MarkerPair.matchesAt_iff] at h ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := h.2 ⟨m.head.length - 1 - i.1, by simp; omega⟩
    simp only [MarkerPair.rev_tail, revSeq_apply, List.getElem_reverse] at hi
    refine Eq.trans (congrArg c (by omega)) (hi.trans (Option.some.inj ?_))
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    congr 1
    omega
  · have hj := h.1 ⟨m.tail.length - 1 - j.1, by
      simp only [MarkerPair.rev_head, List.length_reverse]; omega⟩
    simp only [MarkerPair.rev_head, List.length_reverse, revSeq_apply,
      List.getElem_reverse] at hj
    refine Eq.trans (congrArg c (by omega)) (hj.trans (Option.some.inj ?_))
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    congr 1
    omega

/-- Reversed marker `m.rev` matches the reversed sequence `revSeq c` at `l` if and only if `m`
matches `c` at `-l`. -/
theorem matchesAt_rev_revSeq {A : Type*} (m : MarkerPair A) (c : ℤ → A) (l : ℤ) :
    m.rev.MatchesAt (revSeq c) l ↔ m.MatchesAt c (-l) :=
  ⟨matchesAt_rev_revSeq_imp m c l, fun h ↦ by
    have h' := matchesAt_rev_revSeq_imp m.rev (revSeq c) (-l) (by simpa using h)
    simpa using h'⟩

end MarkerWords

/-! ### 3. Single and compound marker endomorphisms -/

section MarkerEndo

/-- Single marker endomorphism associated with a marker pair `m` on a two-symbol alphabet `A`:
at every coordinate `l : ℤ`, `c l` is swapped via `twoSymbolFlip hcard` if `m.MatchesAt c l`
holds, and left unchanged otherwise. -/
noncomputable def singleMarkerEndo {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (c : ℤ → A) (l : ℤ) : A :=
  have := Classical.propDecidable (m.MatchesAt c l)
  if m.MatchesAt c l then twoSymbolFlip hcard (c l) else c l

/-- Definitional expansion of `singleMarkerEndo`. -/
theorem singleMarkerEndo_def {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (c : ℤ → A) :
    singleMarkerEndo hcard m c = fun l ↦
      have := Classical.propDecidable (m.MatchesAt c l)
      if m.MatchesAt c l then twoSymbolFlip hcard (c l) else c l := rfl

/-- Pointwise evaluation of `singleMarkerEndo` at site `l : ℤ`. -/
@[simp, grind =]
theorem singleMarkerEndo_apply {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (c : ℤ → A) (l : ℤ) :
    singleMarkerEndo hcard m c l =
      have := Classical.propDecidable (m.MatchesAt c l)
      if m.MatchesAt c l then twoSymbolFlip hcard (c l) else c l := rfl

/-- When `m.MatchesAt c l` holds, `singleMarkerEndo hcard m c l` equals `twoSymbolFlip hcard (c l)`.
-/
theorem singleMarkerEndo_of_matchesAt {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {m : MarkerPair A} {c : ℤ → A} {l : ℤ} (h : m.MatchesAt c l) :
    singleMarkerEndo hcard m c l = twoSymbolFlip hcard (c l) := by
  rw [singleMarkerEndo_apply, ite_eq_left h]

/-- When `¬ m.MatchesAt c l` holds, `singleMarkerEndo hcard m c l` leaves `c l` unchanged. -/
theorem singleMarkerEndo_of_not_matchesAt {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {m : MarkerPair A} {c : ℤ → A} {l : ℤ} (h : ¬ m.MatchesAt c l) :
    singleMarkerEndo hcard m c l = c l := by
  rw [singleMarkerEndo_apply, ite_eq_right h]

/-- Compound marker endomorphism associated with a finite list of marker pairs `ms` on a
two-symbol alphabet `A`: at every coordinate `l : ℤ`, `c l` is swapped via `twoSymbolFlip hcard`
if some `m ∈ ms` satisfies `m.MatchesAt c l`, and left unchanged otherwise. -/
noncomputable def compoundMarkerEndo {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (c : ℤ → A) (l : ℤ) : A :=
  have := Classical.propDecidable (∃ m ∈ ms, m.MatchesAt c l)
  if ∃ m ∈ ms, m.MatchesAt c l then twoSymbolFlip hcard (c l) else c l

/-- Definitional expansion of `compoundMarkerEndo`. -/
theorem compoundMarkerEndo_def {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (c : ℤ → A) :
    compoundMarkerEndo hcard ms c = fun l ↦
      have := Classical.propDecidable (∃ m ∈ ms, m.MatchesAt c l)
      if ∃ m ∈ ms, m.MatchesAt c l then twoSymbolFlip hcard (c l) else c l := rfl

/-- Pointwise evaluation of `compoundMarkerEndo` at site `l : ℤ`. -/
@[simp, grind =]
theorem compoundMarkerEndo_apply {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (c : ℤ → A) (l : ℤ) :
    compoundMarkerEndo hcard ms c l =
      have := Classical.propDecidable (∃ m ∈ ms, m.MatchesAt c l)
      if ∃ m ∈ ms, m.MatchesAt c l then twoSymbolFlip hcard (c l) else c l := rfl

/-- When some `m ∈ ms` matches `c` at `l`, `compoundMarkerEndo hcard ms c l` flips `c l`. -/
theorem compoundMarkerEndo_of_exists_matchesAt {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ms : List (MarkerPair A)} {c : ℤ → A} {l : ℤ}
    (h : ∃ m ∈ ms, m.MatchesAt c l) :
    compoundMarkerEndo hcard ms c l = twoSymbolFlip hcard (c l) := by
  rw [compoundMarkerEndo_apply, ite_eq_left h]

/-- When no `m ∈ ms` matches `c` at `l`, `compoundMarkerEndo hcard ms c l` leaves `c l` unchanged.
-/
theorem compoundMarkerEndo_of_forall_not_matchesAt {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ms : List (MarkerPair A)} {c : ℤ → A} {l : ℤ}
    (h : ∀ m ∈ ms, ¬ m.MatchesAt c l) :
    compoundMarkerEndo hcard ms c l = c l := by
  have hn : ¬ ∃ m ∈ ms, m.MatchesAt c l := fun ⟨m, hm, hmatch⟩ ↦ h m hm hmatch
  rw [compoundMarkerEndo_apply, ite_eq_right hn]

/-- A single marker endomorphism for `m` equals the compound marker endomorphism for `[m]`. -/
theorem singleMarkerEndo_eq_compoundMarkerEndo {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) : singleMarkerEndo hcard m = compoundMarkerEndo hcard [m] := by
  funext c l
  by_cases hm : m.MatchesAt c l
  · rw [singleMarkerEndo_of_matchesAt hcard hm,
      compoundMarkerEndo_of_exists_matchesAt hcard ⟨m, by simp, hm⟩]
  · rw [singleMarkerEndo_of_not_matchesAt hcard hm,
      compoundMarkerEndo_of_forall_not_matchesAt hcard (by simpa using hm)]

/-- The compound marker endomorphism of the empty marker list `[]` is the identity map. -/
@[simp]
theorem compoundMarkerEndo_nil {A : Type*} [Fintype A] (hcard : Fintype.card A = 2) :
    compoundMarkerEndo hcard [] = id := by
  funext c l
  exact compoundMarkerEndo_of_forall_not_matchesAt hcard (by simp)

/-- The marker `[⟨[], []⟩]` (`*`) swaps every coordinate via `twoSymbolFlip hcard`. -/
theorem compoundMarkerEndo_empty {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (c : ℤ → A) (l : ℤ) :
    compoundMarkerEndo hcard [⟨[], []⟩] c l = twoSymbolFlip hcard (c l) := by
  refine compoundMarkerEndo_of_exists_matchesAt hcard ⟨⟨[], []⟩, by simp, ?_⟩
  simp

/-- On `Bool`, the compound marker endomorphism for `[⟨[], []⟩]` (`*`) equals `bitFlipAut`. -/
theorem compoundMarkerEndo_empty_bool :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) [⟨[], []⟩] = ⇑(bitFlipAut.1) := by
  funext c l
  rw [compoundMarkerEndo_empty, twoSymbolFlip_bool, coe_bitFlipAut_apply]

private lemma head_length_le_foldr {A : Type*} {ms : List (MarkerPair A)} {m : MarkerPair A}
    (hm : m ∈ ms) :
    m.head.length ≤ ms.foldr (fun m acc ↦ max acc (max m.head.length m.tail.length)) 0 := by
  induction ms with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp only [List.foldr_cons]; omega
    · have := ih hrest; simp only [List.foldr_cons]; omega

private lemma tail_length_le_foldr {A : Type*} {ms : List (MarkerPair A)} {m : MarkerPair A}
    (hm : m ∈ ms) :
    m.tail.length ≤ ms.foldr (fun m acc ↦ max acc (max m.head.length m.tail.length)) 0 := by
  induction ms with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp only [List.foldr_cons]; omega
    · have := ih hrest; simp only [List.foldr_cons]; omega

/-- Local cellular-automaton rule of radius `R` associated with a marker list `ms` on a
two-symbol alphabet `A`. -/
noncomputable def markerListLocalRule {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (R : ℕ) (w : Fin (2 * R + 1) → A) : A :=
  let P : Prop := ∃ m ∈ ms, ∃ (_ : m.head.length ≤ R) (_ : m.tail.length ≤ R),
    (∀ i : Fin m.head.length, w ⟨R - m.head.length + i.1, by omega⟩ = m.head[i.1]) ∧
    (∀ j : Fin m.tail.length, w ⟨R + 1 + j.1, by omega⟩ = m.tail[j.1])
  have := Classical.propDecidable P
  if P then twoSymbolFlip hcard (w ⟨R, by omega⟩) else w ⟨R, by omega⟩

/-- For any radius `R` bounding all head and tail lengths in `ms`, `compoundMarkerEndo hcard ms`
equals the centered two-sided cellular automaton `Dynamics.twoSidedCA R`. -/
theorem compoundMarkerEndo_eq_twoSidedCA_of_le {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (R : ℕ)
    (hR : ∀ m ∈ ms, m.head.length ≤ R ∧ m.tail.length ≤ R) :
    compoundMarkerEndo hcard ms = Dynamics.twoSidedCA R (markerListLocalRule hcard ms R) := by
  funext c l
  rw [compoundMarkerEndo_apply, Dynamics.twoSidedCA_apply, markerListLocalRule]
  have hiff : (∃ m ∈ ms, m.MatchesAt c l) ↔
      ∃ m ∈ ms, ∃ (_ : m.head.length ≤ R) (_ : m.tail.length ≤ R),
        (∀ i : Fin m.head.length,
          twoSidedWindow R c l ⟨R - m.head.length + i.1, by omega⟩ = m.head[i.1]) ∧
        (∀ j : Fin m.tail.length,
          twoSidedWindow R c l ⟨R + 1 + j.1, by omega⟩ = m.tail[j.1]) := by
    constructor
    · rintro ⟨m, hm, hmatch⟩
      obtain ⟨hmh, hmt⟩ := hR m hm
      rw [MarkerPair.matchesAt_iff] at hmatch
      refine ⟨m, hm, hmh, hmt, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [twoSidedWindow_apply]
        have hidx : l - (R : ℤ) + ((R - m.head.length + i.1 : ℕ) : ℤ) =
            l - (m.head.length : ℤ) + (i.1 : ℤ) := by omega
        rw [hidx]
        exact hmatch.1 i
      · rw [twoSidedWindow_apply]
        have hidx : l - (R : ℤ) + ((R + 1 + j.1 : ℕ) : ℤ) = l + 1 + (j.1 : ℤ) := by omega
        rw [hidx]
        exact hmatch.2 j
    · rintro ⟨m, hm, _, _, hhead, htail⟩
      refine ⟨m, hm, MarkerPair.matchesAt_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · have hi := hhead i
        rw [twoSidedWindow_apply] at hi
        have hidx : l - (R : ℤ) + ((R - m.head.length + i.1 : ℕ) : ℤ) =
            l - (m.head.length : ℤ) + (i.1 : ℤ) := by omega
        rwa [hidx] at hi
      · have hj := htail j
        rw [twoSidedWindow_apply] at hj
        have hidx : l - (R : ℤ) + ((R + 1 + j.1 : ℕ) : ℤ) = l + 1 + (j.1 : ℤ) := by omega
        rwa [hidx] at hj
  have hctr : twoSidedWindow R c l ⟨R, by omega⟩ = c l := by
    rw [twoSidedWindow_apply]
    exact congrArg c (by simp)
  by_cases h1 : ∃ m ∈ ms, m.MatchesAt c l
  · have h2 : ∃ m ∈ ms, ∃ (_ : m.head.length ≤ R) (_ : m.tail.length ≤ R),
        (∀ i : Fin m.head.length,
          twoSidedWindow R c l ⟨R - m.head.length + i.1, by omega⟩ = m.head[i.1]) ∧
        (∀ j : Fin m.tail.length,
          twoSidedWindow R c l ⟨R + 1 + j.1, by omega⟩ = m.tail[j.1]) := hiff.mp h1
    rw [ite_eq_left h1, ite_eq_left h2, hctr]
  · have h2 : ¬ ∃ m ∈ ms, ∃ (_ : m.head.length ≤ R) (_ : m.tail.length ≤ R),
        (∀ i : Fin m.head.length,
          twoSidedWindow R c l ⟨R - m.head.length + i.1, by omega⟩ = m.head[i.1]) ∧
        (∀ j : Fin m.tail.length,
          twoSidedWindow R c l ⟨R + 1 + j.1, by omega⟩ = m.tail[j.1]) :=
      fun hp ↦ h1 (hiff.mpr hp)
    rw [ite_eq_right h1, ite_eq_right h2, hctr]

/-- Every compound marker endomorphism `compoundMarkerEndo hcard ms` is a centered two-sided
cellular automaton `Dynamics.twoSidedCA R τ` of radius
`R = ms.foldr (fun m acc ↦ max acc (max m.head.length m.tail.length)) 0`. -/
theorem compoundMarkerEndo_eq_twoSidedCA {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) :
    let R := ms.foldr (fun m acc ↦ max acc (max m.head.length m.tail.length)) 0
    compoundMarkerEndo hcard ms = Dynamics.twoSidedCA R (markerListLocalRule hcard ms R) :=
  compoundMarkerEndo_eq_twoSidedCA_of_le hcard ms _ fun _ hm ↦
    ⟨head_length_le_foldr hm, tail_length_le_foldr hm⟩

/-- Every single marker endomorphism `singleMarkerEndo hcard m` is a centered two-sided cellular
automaton of radius `max m.head.length m.tail.length`. -/
theorem singleMarkerEndo_eq_twoSidedCA {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) :
    let R := max m.head.length m.tail.length
    singleMarkerEndo hcard m = Dynamics.twoSidedCA R (markerListLocalRule hcard [m] R) := by
  rw [singleMarkerEndo_eq_compoundMarkerEndo]
  exact compoundMarkerEndo_eq_twoSidedCA_of_le hcard [m] (max m.head.length m.tail.length)
    fun m' hm' ↦ by
      obtain rfl := List.mem_singleton.mp hm'
      exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- Every compound marker endomorphism over a discrete two-symbol alphabet is continuous for the
product topology on `ℤ → A`. -/
theorem continuous_compoundMarkerEndo {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) (ms : List (MarkerPair A)) :
    Continuous (compoundMarkerEndo hcard ms) := by
  rw [compoundMarkerEndo_eq_twoSidedCA hcard ms]
  exact continuous_twoSidedCA _ _

/-- Every single marker endomorphism over a discrete two-symbol alphabet is continuous for the
product topology on `ℤ → A`. -/
theorem continuous_singleMarkerEndo {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    Continuous (singleMarkerEndo hcard m) := by
  rw [singleMarkerEndo_eq_compoundMarkerEndo]
  exact continuous_compoundMarkerEndo hcard [m]

/-- Every compound marker endomorphism commutes with every translation `shift g`. -/
theorem compoundMarkerEndo_shift {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (ms : List (MarkerPair A)) (g : ℤ) (c : ℤ → A) :
    compoundMarkerEndo hcard ms (shift g c) = shift g (compoundMarkerEndo hcard ms c) := by
  rw [compoundMarkerEndo_eq_twoSidedCA hcard ms]
  exact twoSidedCA_shift _ _ g c

/-- Every single marker endomorphism commutes with every translation `shift g`. -/
theorem singleMarkerEndo_shift {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (g : ℤ) (c : ℤ → A) :
    singleMarkerEndo hcard m (shift g c) = shift g (singleMarkerEndo hcard m c) := by
  rw [singleMarkerEndo_eq_compoundMarkerEndo]
  exact compoundMarkerEndo_shift hcard [m] g c

/-- Every compound marker endomorphism is semiconjugate from `twoSidedShift A` to itself. -/
theorem semiconj_compoundMarkerEndo_twoSidedShift {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) (ms : List (MarkerPair A)) :
    Semiconj (compoundMarkerEndo hcard ms) (twoSidedShift A) (twoSidedShift A) := by
  rw [compoundMarkerEndo_eq_twoSidedCA hcard ms]
  exact semiconj_twoSidedCA_twoSidedShift _ _

/-- Every single marker endomorphism is semiconjugate from `twoSidedShift A` to itself. -/
theorem semiconj_singleMarkerEndo_twoSidedShift {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) (m : MarkerPair A) :
    Semiconj (singleMarkerEndo hcard m) (twoSidedShift A) (twoSidedShift A) := by
  rw [singleMarkerEndo_eq_compoundMarkerEndo]
  exact semiconj_compoundMarkerEndo_twoSidedShift hcard [m]

end MarkerEndo

/-! ### 4. Marker automorphisms and Hubbard's combinatorial generation question -/

section MarkerAutomorphisms

/-- A full-shift automorphism `φ : FullShiftAut A ℤ` is a **single marker automorphism** if its
action on `ℤ → A` equals `singleMarkerEndo hcard m` for some marker pair `m : MarkerPair A`. -/
def IsSingleMarkerAut {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) (φ : FullShiftAut A ℤ) : Prop :=
  ∃ m : MarkerPair A, ⇑φ.1 = singleMarkerEndo hcard m

/-- Definitional expansion of `IsSingleMarkerAut`. -/
theorem isSingleMarkerAut_def {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) (φ : FullShiftAut A ℤ) :
    IsSingleMarkerAut hcard φ = (∃ m : MarkerPair A, ⇑φ.1 = singleMarkerEndo hcard m) := rfl

/-- Characterization of `IsSingleMarkerAut`. -/
@[simp, grind =]
theorem isSingleMarkerAut_iff {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) {φ : FullShiftAut A ℤ} :
    IsSingleMarkerAut hcard φ ↔ ∃ m : MarkerPair A, ⇑φ.1 = singleMarkerEndo hcard m := Iff.rfl

/-- A full-shift automorphism `φ : FullShiftAut A ℤ` is a **compound marker automorphism** if its
action on `ℤ → A` equals `compoundMarkerEndo hcard ms` for some finite list `ms`. -/
def IsCompoundMarkerAut {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) (φ : FullShiftAut A ℤ) : Prop :=
  ∃ ms : List (MarkerPair A), ⇑φ.1 = compoundMarkerEndo hcard ms

/-- Definitional expansion of `IsCompoundMarkerAut`. -/
theorem isCompoundMarkerAut_def {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) (φ : FullShiftAut A ℤ) :
    IsCompoundMarkerAut hcard φ =
      (∃ ms : List (MarkerPair A), ⇑φ.1 = compoundMarkerEndo hcard ms) := rfl

/-- Characterization of `IsCompoundMarkerAut`. -/
@[simp, grind =]
theorem isCompoundMarkerAut_iff {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) {φ : FullShiftAut A ℤ} :
    IsCompoundMarkerAut hcard φ ↔ ∃ ms : List (MarkerPair A), ⇑φ.1 = compoundMarkerEndo hcard ms :=
  Iff.rfl

/-- Set of all single marker automorphisms in `FullShiftAut A ℤ`. -/
def singleMarkerAutSet {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) : Set (FullShiftAut A ℤ) :=
  {φ | IsSingleMarkerAut hcard φ}

/-- Definitional expansion of `singleMarkerAutSet`. -/
theorem singleMarkerAutSet_def {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) :
    singleMarkerAutSet hcard = {φ | IsSingleMarkerAut hcard φ} := rfl

/-- Membership characterization for `singleMarkerAutSet`. -/
@[simp, grind =]
theorem mem_singleMarkerAutSet_iff {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) {φ : FullShiftAut A ℤ} :
    φ ∈ singleMarkerAutSet hcard ↔ IsSingleMarkerAut hcard φ := Iff.rfl

/-- Set of all compound marker automorphisms in `FullShiftAut A ℤ`. -/
def compoundMarkerAutSet {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) : Set (FullShiftAut A ℤ) :=
  {φ | IsCompoundMarkerAut hcard φ}

/-- Definitional expansion of `compoundMarkerAutSet`. -/
theorem compoundMarkerAutSet_def {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) :
    compoundMarkerAutSet hcard = {φ | IsCompoundMarkerAut hcard φ} := rfl

/-- Membership characterization for `compoundMarkerAutSet`. -/
@[simp, grind =]
theorem mem_compoundMarkerAutSet_iff {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) {φ : FullShiftAut A ℤ} :
    φ ∈ compoundMarkerAutSet hcard ↔ IsCompoundMarkerAut hcard φ := Iff.rfl

/-- Every single marker automorphism is a compound marker automorphism. -/
theorem singleMarkerAutSet_subset_compoundMarkerAutSet {A : Type*} [TopologicalSpace A]
    [Fintype A] (hcard : Fintype.card A = 2) :
    singleMarkerAutSet hcard ⊆ compoundMarkerAutSet hcard := fun _ ⟨m, hm⟩ ↦
  ⟨[m], hm.trans (singleMarkerEndo_eq_compoundMarkerEndo hcard m)⟩

/-- The identity automorphism `1` is a compound marker automorphism (witnessed by `[]`). -/
theorem one_mem_compoundMarkerAutSet {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) :
    (1 : FullShiftAut A ℤ) ∈ compoundMarkerAutSet hcard :=
  ⟨[], by funext c; simp [compoundMarkerEndo_nil]⟩

/-- The Boolean bit-flip automorphism `bitFlipAut` is a single marker automorphism (`*`). -/
theorem bitFlipAut_mem_singleMarkerAutSet :
    bitFlipAut ∈ singleMarkerAutSet (by decide : Fintype.card Bool = 2) :=
  ⟨⟨[], []⟩, by
    rw [singleMarkerEndo_eq_compoundMarkerEndo, compoundMarkerEndo_empty_bool]⟩

/-- Combinatorial generation question from Hubbard's conjecture: over a two-symbol topological
alphabet `A` (such as `Bool` with the discrete topology), is `FullShiftAut A ℤ` generated as a
group by the compound marker automorphisms together with `FullShiftAut.twoSidedShiftAut A`? -/
def HubbardCombinatorialQuestion {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) : Prop :=
  Subgroup.closure (compoundMarkerAutSet hcard ∪ {FullShiftAut.twoSidedShiftAut A}) = ⊤

/-- Definitional expansion of `HubbardCombinatorialQuestion`. -/
theorem hubbardCombinatorialQuestion_def {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) :
    HubbardCombinatorialQuestion hcard =
      (Subgroup.closure (compoundMarkerAutSet hcard ∪ {FullShiftAut.twoSidedShiftAut A}) = ⊤) :=
  rfl

/-- Characterization of `HubbardCombinatorialQuestion`. -/
@[simp, grind =]
theorem hubbardCombinatorialQuestion_iff {A : Type*} [TopologicalSpace A] [Fintype A]
    (hcard : Fintype.card A = 2) :
    HubbardCombinatorialQuestion hcard ↔
      Subgroup.closure (compoundMarkerAutSet hcard ∪ {FullShiftAut.twoSidedShiftAut A}) = ⊤ :=
  Iff.rfl

end MarkerAutomorphisms

/-! ### 5. Periodic words and worked examples -/

section PeriodicWordAndExamples

/-- Bi-infinite periodic configuration `ℤ → A` obtained by repeating a nonempty finite word
`w : List A`. -/
def periodicWord {A : Type*} (w : List A) (hw : w ≠ []) (k : ℤ) : A :=
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hlt : (k % (w.length : ℤ)).toNat < w.length := by
    have hpos : (0 : ℤ) < w.length := Nat.cast_pos.mpr hlen
    have h0 := Int.emod_nonneg k hpos.ne'
    have h1 := Int.emod_lt_of_pos k hpos
    omega
  w[(k % (w.length : ℤ)).toNat]'hlt

/-- Definitional expansion of `periodicWord`. -/
theorem periodicWord_def {A : Type*} (w : List A) (hw : w ≠ []) :
    periodicWord w hw = fun k ↦
      have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
      have hlt : (k % (w.length : ℤ)).toNat < w.length := by
        have hpos : (0 : ℤ) < w.length := Nat.cast_pos.mpr hlen
        have h0 := Int.emod_nonneg k hpos.ne'
        have h1 := Int.emod_lt_of_pos k hpos
        omega
      w[(k % (w.length : ℤ)).toNat]'hlt := rfl

/-- Pointwise evaluation of `periodicWord w hw` at integer index `k : ℤ`. -/
@[simp, grind =]
theorem periodicWord_apply {A : Type*} (w : List A) (hw : w ≠ []) (k : ℤ) :
    periodicWord w hw k = w[(k % (w.length : ℤ)).toNat]'(by
      have hpos : (0 : ℤ) < w.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hw)
      have h0 := Int.emod_nonneg k hpos.ne'
      have h1 := Int.emod_lt_of_pos k hpos
      omega) := rfl

/-- Adding `w.length` to the index leaves `periodicWord w hw` invariant. -/
theorem periodicWord_add_length {A : Type*} (w : List A) (hw : w ≠ []) (k : ℤ) :
    periodicWord w hw (k + (w.length : ℤ)) = periodicWord w hw k := by
  simp only [periodicWord_apply]
  exact Option.some.inj (by simp only [← List.getElem?_eq_getElem, Int.add_emod_right])

/-- `periodicWord w hw` is invariant under shifting by `w.length`. -/
theorem periodicWord_shift {A : Type*} (w : List A) (hw : w ≠ []) :
    shift (w.length : ℤ) (periodicWord w hw) = periodicWord w hw := by
  funext k
  rw [shift_apply, add_comm, periodicWord_add_length]

/-- For `i < w.length`, `periodicWord w hw (i : ℤ)` equals `w[i]`. -/
theorem periodicWord_natCast_lt {A : Type*} (w : List A) (hw : w ≠ []) {i : ℕ}
    (hi : i < w.length) :
    periodicWord w hw (i : ℤ) = w[i] := by
  have hmod : (i : ℤ) % (w.length : ℤ) = i :=
    Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hi)
  simp only [periodicWord_apply]
  exact Option.some.inj (by simp only [← List.getElem?_eq_getElem, hmod, Int.toNat_natCast])

private lemma eq_periodicWord_iff {A : Type*} {w : List A} (hw : w ≠ []) {c : ℤ → A}
    (hc : shift (w.length : ℤ) c = c) :
    c = periodicWord w hw ↔ ∀ i : Fin w.length, c (i.1 : ℤ) = w[i.1] := by
  refine ⟨fun h i ↦ h ▸ periodicWord_natCast_lt w hw i.2, fun h ↦ funext fun k ↦ ?_⟩
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hp : (0 : ℤ) < w.length := Nat.cast_pos.mpr hlen
  have hr0 : 0 ≤ k % (w.length : ℤ) := Int.emod_nonneg k hp.ne'
  have hrlt : k % (w.length : ℤ) < w.length := Int.emod_lt_of_pos k hp
  have hidx : (k % (w.length : ℤ)).toNat < w.length := by omega
  have hc_step : ∀ (m : ℕ) (r : ℤ), c (r + (m : ℤ) * (w.length : ℤ)) = c r := fun m r ↦ by
    induction m generalizing r with
    | zero => simp
    | succ m ih =>
      have h1 : r + ((m + 1 : ℕ) : ℤ) * (w.length : ℤ) =
          (r + (w.length : ℤ)) + (m : ℤ) * (w.length : ℤ) := by
        push_cast; ring
      rw [h1, ih (r + (w.length : ℤ))]
      have hsh := congrFun hc r
      simpa only [shift_apply, add_comm] using hsh
  have hc_neg : ∀ (m : ℕ) (r : ℤ), c (r - (m : ℤ) * (w.length : ℤ)) = c r := fun m r ↦ by
    have heq := hc_step m (r - (m : ℤ) * (w.length : ℤ))
    rw [sub_add_cancel] at heq
    exact heq.symm
  have hmod : c k = c (k % (w.length : ℤ)) := by
    let q := k / (w.length : ℤ)
    have hdiv : k = k % (w.length : ℤ) + q * (w.length : ℤ) := by
      rw [mul_comm, add_comm, Int.mul_ediv_add_emod]
    cases hq : q with
    | ofNat m =>
      conv_lhs => rw [hdiv, hq]
      simpa [Int.ofNat_eq_natCast] using hc_step m (k % (w.length : ℤ))
    | negSucc m =>
      have hqm : q * (w.length : ℤ) = -(((m + 1 : ℕ) : ℤ) * (w.length : ℤ)) := by
        rw [hq, show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, neg_mul]
      conv_lhs => rw [hdiv, hqm, ← sub_eq_add_neg]
      exact hc_neg (m + 1) (k % (w.length : ℤ))
  have hper : periodicWord w hw k = w[(k % (w.length : ℤ)).toNat] := by
    rw [periodicWord_apply w hw k]
  rw [hmod, ← Int.toNat_of_nonneg hr0, hper]
  exact h ⟨(k % (w.length : ℤ)).toNat, hidx⟩

private lemma map_periodicWord_eq_iff {A : Type*} {Φ : (ℤ → A) → (ℤ → A)}
    (hshift : ∀ (g : ℤ) (c : ℤ → A), Φ (shift g c) = shift g (Φ c))
    {u v : List A} (hu : u ≠ []) (hv : v ≠ []) (hlen : u.length = v.length) :
    Φ (periodicWord u hu) = periodicWord v hv ↔
      ∀ i : Fin v.length, Φ (periodicWord u hu) (i.1 : ℤ) = v[i.1] := by
  refine eq_periodicWord_iff hv ?_
  rw [← hlen, ← hshift, periodicWord_shift]

/-- Using `false` for `A` and `true` for `B`, the single marker endomorphism `B*BAA` sends the
periodic sequence `...BABAABABAA...` to `...BBBAABBBAA...`. -/
theorem singleMarkerEndo_bbaa_periodic_babaa :
    singleMarkerEndo (by decide : Fintype.card Bool = 2) ⟨[true], [true, false, false]⟩
      (periodicWord [true, false, true, false, false] (by decide)) =
      periodicWord [true, true, true, false, false] (by decide) := by
  rw [map_periodicWord_eq_iff (singleMarkerEndo_shift _ _) _ _ (by decide)]
  rintro ⟨i, hi⟩
  match i with
  | 0 =>
    change singleMarkerEndo _ _ _ ((0 : ℕ) : ℤ) = [true, true, true, false, false][0]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 1 =>
    change singleMarkerEndo _ _ _ ((1 : ℕ) : ℤ) = [true, true, true, false, false][1]
    rw [singleMarkerEndo_of_matchesAt _ (by decide), twoSymbolFlip_bool,
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 2 =>
    change singleMarkerEndo _ _ _ ((2 : ℕ) : ℤ) = [true, true, true, false, false][2]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 3 =>
    change singleMarkerEndo _ _ _ ((3 : ℕ) : ℤ) = [true, true, true, false, false][3]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 4 =>
    change singleMarkerEndo _ _ _ ((4 : ℕ) : ℤ) = [true, true, true, false, false][4]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl

/-- Using `false` for `A` and `true` for `B`, the single marker endomorphism `A*BAA` sends
`...BAABAA...` to `...BABBAB...`. -/
theorem singleMarkerEndo_abaa_periodic_baa :
    singleMarkerEndo (by decide : Fintype.card Bool = 2) ⟨[false], [true, false, false]⟩
      (periodicWord [true, false, false] (by decide)) =
      periodicWord [true, false, true] (by decide) := by
  rw [map_periodicWord_eq_iff (singleMarkerEndo_shift _ _) _ _ (by decide)]
  rintro ⟨i, hi⟩
  match i with
  | 0 =>
    change singleMarkerEndo _ _ _ ((0 : ℕ) : ℤ) = [true, false, true][0]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 1 =>
    change singleMarkerEndo _ _ _ ((1 : ℕ) : ℤ) = [true, false, true][1]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 2 =>
    change singleMarkerEndo _ _ _ ((2 : ℕ) : ℤ) = [true, false, true][2]
    rw [singleMarkerEndo_of_matchesAt _ (by decide), twoSymbolFlip_bool,
      periodicWord_natCast_lt _ _ (by decide)]
    rfl

/-- Using `false` for `A` and `true` for `B`, the single marker endomorphism `A*BAA` fixes
`...BABBAB...`. -/
theorem singleMarkerEndo_abaa_periodic_bab :
    singleMarkerEndo (by decide : Fintype.card Bool = 2) ⟨[false], [true, false, false]⟩
      (periodicWord [true, false, true] (by decide)) =
      periodicWord [true, false, true] (by decide) := by
  rw [map_periodicWord_eq_iff (singleMarkerEndo_shift _ _) _ _ (by decide)]
  rintro ⟨i, hi⟩
  match i with
  | 0 =>
    change singleMarkerEndo _ _ _ ((0 : ℕ) : ℤ) = [true, false, true][0]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
  | 1 =>
    change singleMarkerEndo _ _ _ ((1 : ℕ) : ℤ) = [true, false, true][1]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
  | 2 =>
    change singleMarkerEndo _ _ _ ((2 : ℕ) : ℤ) = [true, false, true][2]
    rw [singleMarkerEndo_of_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]

/-- The single marker endomorphism `A*BAA` on `ℤ → Bool` is not injective. -/
theorem not_injective_singleMarkerEndo_abaa :
    ¬ Injective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[false], [true, false, false]⟩) := by
  intro hinj
  have heq :=
    hinj (singleMarkerEndo_abaa_periodic_baa.trans singleMarkerEndo_abaa_periodic_bab.symm)
  have h2 := congrFun heq ((2 : ℕ) : ℤ)
  rw [periodicWord_natCast_lt _ _ (by decide),
    periodicWord_natCast_lt _ _ (by decide)] at h2
  revert h2
  decide

/-- The single marker endomorphism `A*BAA` on `ℤ → Bool` is not bijective. -/
theorem not_bijective_singleMarkerEndo_abaa :
    ¬ Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[false], [true, false, false]⟩) :=
  fun h ↦ not_injective_singleMarkerEndo_abaa h.1

/-- Using `false` for `A` and `true` for `B`, the compound marker endomorphism `[A*BAA, A*BABBA]`
sends `...BAABAA...` to `...BABBAB...`. -/
theorem compoundMarkerEndo_abaa_ababba_periodic_baa :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2)
      [⟨[false], [true, false, false]⟩, ⟨[false], [true, false, true, true, false]⟩]
      (periodicWord [true, false, false] (by decide)) =
      periodicWord [true, false, true] (by decide) := by
  rw [map_periodicWord_eq_iff (compoundMarkerEndo_shift _ _) _ _ (by decide)]
  rintro ⟨i, hi⟩
  match i with
  | 0 =>
    change compoundMarkerEndo _ _ _ ((0 : ℕ) : ℤ) = [true, false, true][0]
    rw [compoundMarkerEndo_of_forall_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 1 =>
    change compoundMarkerEndo _ _ _ ((1 : ℕ) : ℤ) = [true, false, true][1]
    rw [compoundMarkerEndo_of_forall_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 2 =>
    change compoundMarkerEndo _ _ _ ((2 : ℕ) : ℤ) = [true, false, true][2]
    rw [compoundMarkerEndo_of_exists_matchesAt _ (by decide), twoSymbolFlip_bool,
      periodicWord_natCast_lt _ _ (by decide)]
    rfl

/-- Using `false` for `A` and `true` for `B`, the compound marker endomorphism `[A*BAA, A*BABBA]`
sends `...BABBAB...` back to `...BAABAA...`. -/
theorem compoundMarkerEndo_abaa_ababba_periodic_bab :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2)
      [⟨[false], [true, false, false]⟩, ⟨[false], [true, false, true, true, false]⟩]
      (periodicWord [true, false, true] (by decide)) =
      periodicWord [true, false, false] (by decide) := by
  rw [map_periodicWord_eq_iff (compoundMarkerEndo_shift _ _) _ _ (by decide)]
  rintro ⟨i, hi⟩
  match i with
  | 0 =>
    change compoundMarkerEndo _ _ _ ((0 : ℕ) : ℤ) = [true, false, false][0]
    rw [compoundMarkerEndo_of_forall_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 1 =>
    change compoundMarkerEndo _ _ _ ((1 : ℕ) : ℤ) = [true, false, false][1]
    rw [compoundMarkerEndo_of_forall_not_matchesAt _ (by decide),
      periodicWord_natCast_lt _ _ (by decide)]
    rfl
  | 2 =>
    change compoundMarkerEndo _ _ _ ((2 : ℕ) : ℤ) = [true, false, false][2]
    rw [compoundMarkerEndo_of_exists_matchesAt _ (by decide), twoSymbolFlip_bool,
      periodicWord_natCast_lt _ _ (by decide)]
    rfl

/-- The square of `[A*BAA, A*BABBA]` fixes `...BAABAA...`. -/
theorem compoundMarkerEndo_abaa_ababba_sq_periodic_baa :
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2)
      [⟨[false], [true, false, false]⟩, ⟨[false], [true, false, true, true, false]⟩])^[2]
      (periodicWord [true, false, false] (by decide)) =
      periodicWord [true, false, false] (by decide) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [compoundMarkerEndo_abaa_ababba_periodic_baa, compoundMarkerEndo_abaa_ababba_periodic_bab]

end PeriodicWordAndExamples

end SymbolicDynamics.FullShift
