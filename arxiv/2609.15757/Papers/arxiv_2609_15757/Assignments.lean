module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Frequency Compositions, Block Assignments, Defect Analysis, and Switching Double-Counting

This module formalizes frequency compositions (`\label{eq:frequency-composition}`, Section 3.1)
and Steps 1–3 of the combinatorial switching proof (`\label{eq:count}`,
`\label{eq:switching-count}`, `\label{eq:switching-density}`, Section 4) from
Julius A. Zeiss, *"Optimal entanglement-assisted source coding under a balanced-difference
promise"* (`arXiv:2609.15757v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».freqComp`, `Papers.«arxiv-2609.15757».IsComposition`,
  `Papers.«arxiv-2609.15757».IsMonochromatic`, `Papers.«arxiv-2609.15757».multinomialCount`,
  `Papers.«arxiv-2609.15757».card_freqComp_eq`,
  `Papers.«arxiv-2609.15757».exists_perm_of_freqComp_eq`.
* `Papers.«arxiv-2609.15757».BlockPos`, `Papers.«arxiv-2609.15757».assignmentsOfComp`,
  `Papers.«arxiv-2609.15757».targetMap`, `Papers.«arxiv-2609.15757».IsValidAssignment`,
  `Papers.«arxiv-2609.15757».validAssignments`, `Papers.«arxiv-2609.15757».invalidAssignments`,
  `Papers.«arxiv-2609.15757».fixedShift`, `Papers.«arxiv-2609.15757».swapAssignment`,
  `Papers.«arxiv-2609.15757».card_assignmentsOfComp`.
* `Papers.«arxiv-2609.15757».not_isValidAssignment_swapAssignment_of_valid`,
  `Papers.«arxiv-2609.15757».targetMap_swapAssignment_ne_old_left`,
  `Papers.«arxiv-2609.15757».targetMap_swapAssignment_ne_old_right`,
  `Papers.«arxiv-2609.15757».repair_intersects_collision`,
  `Papers.«arxiv-2609.15757».repair_mem_of_ne_new_targets`,
  `Papers.«arxiv-2609.15757».repair_mem_of_eq_new_targets`.
* `Papers.«arxiv-2609.15757».permittedPairs`, `Papers.«arxiv-2609.15757».permittedRepairs`,
  `Papers.«arxiv-2609.15757».sum_card_permittedPairs_eq_sum_card_permittedRepairs`,
  `Papers.«arxiv-2609.15757».mul_card_validAssignments_le_mul_card_invalidAssignments`,
  `Papers.«arxiv-2609.15757».add_mul_card_validAssignments_le_mul_card_assignmentsOfComp`.

## Source correspondence

* `\label{eq:frequency-composition}` (Section 3.1): `freqComp`, `IsComposition`,
  `IsMonochromatic`, `multinomialCount`, `card_freqComp_eq`, `exists_perm_of_freqComp_eq`.
* Step 1 (`\label{eq:count}`, Section 4): `BlockPos`, `assignmentsOfComp`, `targetMap`,
  `IsValidAssignment`, `validAssignments`, `invalidAssignments`, `fixedShift`, `swapAssignment`,
  `card_assignmentsOfComp`.
* Step 2 (Section 4): `not_isValidAssignment_swapAssignment_of_valid`,
  `targetMap_swapAssignment_ne_old_left`, `targetMap_swapAssignment_ne_old_right`,
  `repair_intersects_collision`, `eq_of_targetMap_eq_of_apply_eq`,
  `repair_mem_of_ne_new_targets`, `repair_mem_of_eq_new_targets`.
* Step 3 (`\label{eq:switching-count}`, `\label{eq:switching-density}`, Section 4):
  `permittedPairs`, `permittedRepairs`, `sum_card_permittedPairs_eq_sum_card_permittedRepairs`,
  `mul_card_validAssignments_le_mul_card_invalidAssignments`,
  `add_mul_card_validAssignments_le_mul_card_assignmentsOfComp`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2609_15757

/-! ### 1. Frequency Compositions and Multinomial Counts -/

/-- The frequency composition $\mathrm{comp}(w)$ of a word $w : \alpha \to \mathbb{Z}_q$,
recording the number of positions carrying each letter $c \in \mathbb{Z}_q$. -/
def freqComp {α : Type*} [Fintype α] {q : ℕ} (w : α → ZMod q) : ZMod q → ℕ :=
  fun c ↦ (univ.filter (fun x : α ↦ w x = c)).card

/-- Definitional expansion of `freqComp`. -/
theorem freqComp_def {α : Type*} [Fintype α] {q : ℕ} (w : α → ZMod q) :
    freqComp w = fun c ↦ (univ.filter (fun x : α ↦ w x = c)).card :=
  rfl

/-- Evaluation of `freqComp w` at a residue `c : ZMod q`. -/
@[simp, grind =]
theorem freqComp_apply {α : Type*} [Fintype α] {q : ℕ} (w : α → ZMod q) (c : ZMod q) :
    freqComp w c = (univ.filter (fun x : α ↦ w x = c)).card :=
  rfl

/-- The letter counts of any word $w : \alpha \to \mathbb{Z}_q$ sum to $|\alpha|$. -/
theorem sum_freqComp {α : Type*} [Fintype α] {q : ℕ} [NeZero q] (w : α → ZMod q) :
    ∑ c : ZMod q, freqComp w c = Fintype.card α := by
  simp only [freqComp_apply, card_filter]
  rw [sum_comm]
  simp

/-- Precomposing a word with an equivalence of index types preserves its frequency composition. -/
@[simp]
theorem freqComp_comp_equiv {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    (e : β ≃ α) (w : α → ZMod q) :
    freqComp (w ∘ e) = freqComp w := by
  ext c
  simp only [freqComp_apply, Function.comp_apply]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩

/-- A function $r : \mathbb{Z}_q \to \mathbb{N}$ is a weak composition of $n$ into $q$ parts
if its values sum to $n$. -/
def IsComposition {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod q → ℕ) : Prop :=
  ∑ c : ZMod q, r c = n

/-- Definitional expansion of `IsComposition`. -/
theorem isComposition_def {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod q → ℕ) :
    IsComposition n r = (∑ c : ZMod q, r c = n) :=
  rfl

/-- Characterization of `IsComposition`. -/
@[simp, grind =]
theorem isComposition_iff {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod q → ℕ) :
    IsComposition n r ↔ ∑ c : ZMod q, r c = n :=
  Iff.rfl

/-- The frequency composition of any word `w : α → ZMod q` is a composition of `Fintype.card α`. -/
theorem isComposition_freqComp {α : Type*} [Fintype α] {q : ℕ} [NeZero q] (w : α → ZMod q) :
    IsComposition (Fintype.card α) (freqComp w) :=
  sum_freqComp w

/-- Any part of a composition of `n` is at most `n`. -/
theorem le_of_isComposition {q : ℕ} [NeZero q] {n : ℕ} {r : ZMod q → ℕ}
    (hr : IsComposition n r) (c : ZMod q) :
    r c ≤ n := by
  rw [← hr]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)

/-- A composition $r : \mathbb{Z}_q \to \mathbb{N}$ of $n$ is monochromatic if $r_c = n$ for some
letter $c \in \mathbb{Z}_q$. -/
def IsMonochromatic {q : ℕ} (n : ℕ) (r : ZMod q → ℕ) : Prop :=
  ∃ c : ZMod q, r c = n

/-- Definitional expansion of `IsMonochromatic`. -/
theorem isMonochromatic_def {q : ℕ} (n : ℕ) (r : ZMod q → ℕ) :
    IsMonochromatic n r = (∃ c : ZMod q, r c = n) :=
  rfl

/-- Characterization of `IsMonochromatic`. -/
@[simp, grind =]
theorem isMonochromatic_iff {q : ℕ} (n : ℕ) (r : ZMod q → ℕ) :
    IsMonochromatic n r ↔ ∃ c : ZMod q, r c = n :=
  Iff.rfl

/-- Decidability of `IsMonochromatic` when `NeZero q`. -/
instance instDecidablePredIsMonochromatic {q : ℕ} [NeZero q] (n : ℕ) :
    DecidablePred (IsMonochromatic (q := q) n) :=
  fun _ ↦ Fintype.decidableExistsFintype

/-- The multinomial coefficient $\binom{n}{r_0, \ldots, r_{q-1}} = (\sum_c r_c)! / \prod_c r_c!$
associated with a composition $r : \mathbb{Z}_q \to \mathbb{N}$. -/
def multinomialCount {q : ℕ} [NeZero q] (r : ZMod q → ℕ) : ℕ :=
  Nat.multinomial univ r

/-- Definitional expansion of `multinomialCount`. -/
theorem multinomialCount_def {q : ℕ} [NeZero q] (r : ZMod q → ℕ) :
    multinomialCount r = Nat.multinomial univ r :=
  rfl

/-- Every multinomial count is strictly positive. -/
@[simp]
theorem multinomialCount_pos {q : ℕ} [NeZero q] (r : ZMod q → ℕ) :
    0 < multinomialCount r :=
  Nat.multinomial_pos univ r

/-- If two words $w_1, w_2 : \alpha \to \mathbb{Z}_q$ have the same frequency composition,
then $w_2 = w_1 \circ \pi$ for some permutation $\pi$ of $\alpha$. -/
theorem exists_perm_of_freqComp_eq {α : Type*} [Fintype α] {q : ℕ}
    {w₁ w₂ : α → ZMod q} (h : freqComp w₁ = freqComp w₂) :
    ∃ π : Equiv.Perm α, w₂ = w₁ ∘ π := by
  have hcard : ∀ c : ZMod q,
      Fintype.card {x : α // w₂ x = c} = Fintype.card {x : α // w₁ x = c} := by
    intro c
    have hc := congr_fun h c
    simp only [freqComp_apply, ← Fintype.card_subtype] at hc
    exact hc.symm
  let e : ∀ c : ZMod q, {x : α // w₂ x = c} ≃ {x : α // w₁ x = c} :=
    fun c ↦ Fintype.equivOfCardEq (hcard c)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  ext x
  exact (Equiv.ofFiberEquiv_map e x).symm

/-- Auxiliary subset of words supported on `t : Finset α` with values in `s : Finset (ZMod q)`
and prescribed letter counts `r` on `s`. -/
private def wordsOnFinset {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (t : Finset α) (r : ZMod q → ℕ) : Finset (α → ZMod q) :=
  univ.filter fun w ↦
    (∀ x ∉ t, w x = 0) ∧ (∀ x ∈ t, w x ∈ s) ∧
      ∀ c ∈ s, (t.filter (fun x ↦ w x = c)).card = r c

private theorem card_wordsOnFinset {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (t : Finset α) (r : ZMod q → ℕ) (hr : ∑ c ∈ s, r c = t.card) :
    (wordsOnFinset s t r).card = Nat.multinomial s r := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [sum_empty, eq_comm, card_eq_zero] at hr; subst hr; rw [Nat.multinomial_empty]
    have hEq : wordsOnFinset (∅ : Finset (ZMod q)) (∅ : Finset α) r = {fun _ ↦ 0} := by
      ext w; simp [wordsOnFinset, funext_iff]
    rw [hEq, card_singleton]
  | @insert a s ha ih =>
    rw [Nat.multinomial_insert ha]
    have hsum : r a + ∑ c ∈ s, r c = t.card := by simpa [sum_insert ha] using hr
    have hdecomp :
        (wordsOnFinset (insert a s) t r).card =
          ∑ A ∈ t.powersetCard (r a), (wordsOnFinset s (t \ A) r).card := by
      rw [← card_sigma]
      refine Finset.card_bij'
        (fun w _ ↦ ⟨t.filter (fun x ↦ w x = a), fun x ↦ if x ∈ t ∧ w x = a then 0 else w x⟩)
        (fun p _ ↦ fun x ↦ if x ∈ p.1 then a else p.2 x) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [wordsOnFinset, mem_filter, mem_univ, true_and] at hw
        rcases hw with ⟨hw0, hws, hwc⟩
        simp only [mem_sigma, mem_powersetCard, wordsOnFinset, mem_filter, mem_univ, true_and]
        refine ⟨⟨filter_subset _ _, hwc a (mem_insert_self a s)⟩, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hxt : x ∈ t
          · have hwa : w x = a := by
              by_contra hne; exact hx (mem_sdiff.mpr ⟨hxt, by simp [hxt, hne]⟩)
            simp [hxt, hwa]
          · simp [hxt, hw0 x hxt]
        · intro x hx
          rw [mem_sdiff, mem_filter, not_and] at hx
          have hwa : w x ≠ a := hx.2 hx.1
          simp only [hx.1, hwa, and_false, ↓reduceIte]
          exact (mem_insert.mp (hws x hx.1)).resolve_left hwa
        · intro c hc
          have hca : c ≠ a := ne_of_mem_of_not_mem hc ha
          have hfilt :
              ((t \ t.filter (fun x ↦ w x = a)).filter
                (fun x ↦ (if x ∈ t ∧ w x = a then 0 else w x) = c)) =
                t.filter (fun x ↦ w x = c) := by
            ext x; simp only [mem_filter, mem_sdiff]
            refine ⟨fun ⟨⟨hxt, hnot⟩, hif⟩ ↦ ?_,
              fun ⟨hxt, hwc'⟩ ↦ ⟨⟨hxt, by simp [hwc', hca]⟩, by simp [hxt, hwc', hca]⟩⟩
            by_cases hwa : w x = a
            · exact False.elim (hnot ⟨hxt, hwa⟩)
            · simp only [hxt, hwa, and_false, ↓reduceIte] at hif
              exact ⟨hxt, hif⟩
          rw [hfilt]; exact hwc c (mem_insert_of_mem hc)
      · rintro ⟨A, w'⟩ hp
        simp only [mem_sigma, mem_powersetCard, wordsOnFinset, mem_filter, mem_univ, true_and]
          at hp ⊢
        rcases hp with ⟨⟨hAt, hAcard⟩, hw'0, hw's, hw'c⟩
        refine ⟨fun x hxt ↦ ?_, fun x hxt ↦ ?_, fun c hc ↦ ?_⟩
        · have hxA : x ∉ A := fun hxA ↦ hxt (hAt hxA)
          have hxs : x ∉ t \ A := fun hxs ↦ hxt (mem_sdiff.mp hxs).1
          simp [hxA, hw'0 x hxs]
        · by_cases hxA : x ∈ A
          · simp [hxA]
          · simp only [hxA, ↓reduceIte, mem_insert]
            exact Or.inr (hw's x (mem_sdiff.mpr ⟨hxt, hxA⟩))
        · rcases mem_insert.mp hc with rfl | hcs
          · have hfilt : t.filter (fun x ↦ (if x ∈ A then c else w' x) = c) = A := by
              ext x; simp only [mem_filter]
              refine ⟨fun ⟨hxt, hif⟩ ↦ ?_, fun hxA ↦ ⟨hAt hxA, by simp [hxA]⟩⟩
              by_cases hxA : x ∈ A
              · exact hxA
              · simp only [hxA, ↓reduceIte] at hif
                exact (ha (hif ▸ hw's x (mem_sdiff.mpr ⟨hxt, hxA⟩))).elim
            rw [hfilt, hAcard]
          · have hca : c ≠ a := ne_of_mem_of_not_mem hcs ha
            have hfilt :
                t.filter (fun x ↦ (if x ∈ A then a else w' x) = c) =
                  (t \ A).filter (fun x ↦ w' x = c) := by
              ext x; simp only [mem_filter, mem_sdiff]
              refine ⟨fun ⟨hxt, hif⟩ ↦ ?_, fun ⟨⟨hxt, hxA⟩, hw'x⟩ ↦ ⟨hxt, by simp [hxA, hw'x]⟩⟩
              by_cases hxA : x ∈ A
              · simp only [hxA, ↓reduceIte] at hif; exact (hca hif.symm).elim
              · simp only [hxA, ↓reduceIte] at hif; exact ⟨⟨hxt, hxA⟩, hif⟩
            rw [hfilt, hw'c c hcs]
      · intro w _; ext x
        by_cases hxt : x ∈ t <;> by_cases hwa : w x = a <;> simp [hxt, hwa]
      · rintro ⟨A, w'⟩ hp
        simp only [mem_sigma, mem_powersetCard, wordsOnFinset, mem_filter, mem_univ, true_and]
          at hp
        rcases hp with ⟨⟨hAt, _⟩, hw'0, hw's, _⟩
        have hfst : t.filter (fun x ↦ (if x ∈ A then a else w' x) = a) = A := by
          ext x; simp only [mem_filter]
          refine ⟨fun ⟨hxt, hif⟩ ↦ ?_, fun hxA ↦ ⟨hAt hxA, by simp [hxA]⟩⟩
          by_cases hxA : x ∈ A
          · exact hxA
          · simp only [hxA, ↓reduceIte] at hif
            exact (ha (hif ▸ hw's x (mem_sdiff.mpr ⟨hxt, hxA⟩))).elim
        refine Sigma.ext hfst (heq_of_eq ?_)
        ext x
        by_cases hxA : x ∈ A
        · have hxs : x ∉ t \ A := by simp [hxA]
          simp [hxA, hAt hxA, hw'0 x hxs]
        · by_cases hxt : x ∈ t
          · have hwa : w' x ≠ a := fun hEq ↦ ha (hEq ▸ hw's x (mem_sdiff.mpr ⟨hxt, hxA⟩))
            simp [hxA, hxt, hwa]
          · simp [hxA, hxt]
    rw [hdecomp]
    have hconst : ∀ A ∈ t.powersetCard (r a),
        (wordsOnFinset s (t \ A) r).card = Nat.multinomial s r := by
      intro A hA; rw [mem_powersetCard] at hA
      apply ih; rw [card_sdiff_of_subset hA.1, hA.2]; omega
    rw [sum_congr rfl hconst, sum_const, card_powersetCard, ← hsum, smul_eq_mul]

/-- The number of words $w : \alpha \to \mathbb{Z}_q$ with frequency composition $r$ equals the
multinomial coefficient `multinomialCount r`. -/
theorem card_freqComp_eq {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} [NeZero q]
    {r : ZMod q → ℕ} (hr : ∑ c : ZMod q, r c = Fintype.card α) :
    (univ.filter (fun w : α → ZMod q ↦ freqComp w = r)).card = multinomialCount r := by
  have hEq :
      univ.filter (fun w : α → ZMod q ↦ freqComp w = r) = wordsOnFinset univ univ r := by
    ext w
    simp [wordsOnFinset, funext_iff, freqComp_apply]
  rw [hEq, multinomialCount_def]
  exact card_wordsOnFinset univ univ r (by simpa using hr)

/-! ### 2. Block Positions, Assignments, Target Map, and Swaps (Step 1) -/

/-- The set of block positions $X = \{1, \ldots, \ell\} \times \mathbb{Z}_q$. -/
abbrev BlockPos (ℓ q : ℕ) : Type := Fin ℓ × ZMod q

/-- Cardinality of `BlockPos ℓ q`. -/
theorem card_blockPos (ℓ q : ℕ) [NeZero q] :
    Fintype.card (BlockPos ℓ q) = q * ℓ := by simp [BlockPos, mul_comm]

/-- The finite set $W_r$ of assignments $w : X \to \mathbb{Z}_q$ having composition $r$. -/
def assignmentsOfComp (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    Finset (BlockPos ℓ q → ZMod q) :=
  univ.filter (fun w ↦ freqComp w = r)

/-- Definitional expansion of `assignmentsOfComp`. -/
theorem assignmentsOfComp_def (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    assignmentsOfComp ℓ q r = univ.filter (fun w ↦ freqComp w = r) := rfl

/-- Membership characterization for `assignmentsOfComp`. -/
@[simp, grind =]
theorem mem_assignmentsOfComp {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    {w : BlockPos ℓ q → ZMod q} :
    w ∈ assignmentsOfComp ℓ q r ↔ freqComp w = r := by simp [assignmentsOfComp]

/-- The cardinality of $W_r$ equals the multinomial coefficient `multinomialCount r`. -/
theorem card_assignmentsOfComp {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    (hr : IsComposition (q * ℓ) r) :
    (assignmentsOfComp ℓ q r).card = multinomialCount r := by
  rw [← card_blockPos ℓ q] at hr; exact card_freqComp_eq hr

/-- Every non-empty composition class $W_r$ is nonempty. -/
theorem card_assignmentsOfComp_pos {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    (hr : IsComposition (q * ℓ) r) :
    0 < (assignmentsOfComp ℓ q r).card := by
  rw [card_assignmentsOfComp hr]; exact multinomialCount_pos r

/-- The target map $F_w(b, i) = (b, i + w(b, i))$ of an assignment $w : X \to \mathbb{Z}_q$. -/
def targetMap {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (p : BlockPos ℓ q) : BlockPos ℓ q :=
  (p.1, p.2 + w p)

/-- Definitional expansion of `targetMap`. -/
theorem targetMap_def {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (p : BlockPos ℓ q) :
    targetMap w p = (p.1, p.2 + w p) := rfl

/-- Evaluation of `targetMap`. -/
@[simp, grind =]
theorem targetMap_apply {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (p : BlockPos ℓ q) :
    targetMap w p = (p.1, p.2 + w p) := rfl

/-- First coordinate of `targetMap w p`. -/
theorem targetMap_fst {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (p : BlockPos ℓ q) :
    (targetMap w p).1 = p.1 := rfl

/-- Second coordinate of `targetMap w p`. -/
theorem targetMap_snd {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (p : BlockPos ℓ q) :
    (targetMap w p).2 = p.2 + w p := rfl

/-- An assignment $w : X \to \mathbb{Z}_q$ is valid if its target map $F_w$ is bijective. -/
def IsValidAssignment {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) : Prop :=
  Function.Bijective (targetMap w)

/-- Definitional expansion of `IsValidAssignment`. -/
theorem isValidAssignment_def {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) :
    IsValidAssignment w = Function.Bijective (targetMap w) := rfl

/-- Characterization of `IsValidAssignment`. -/
@[simp, grind =]
theorem isValidAssignment_iff {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) :
    IsValidAssignment w ↔ Function.Bijective (targetMap w) := Iff.rfl

/-- Decidability of `IsValidAssignment`. -/
instance instDecidablePredIsValidAssignment {ℓ q : ℕ} [NeZero q] :
    DecidablePred (IsValidAssignment (ℓ := ℓ) (q := q)) :=
  fun _ ↦ Fintype.decidableBijectiveFintype _

/-- On a finite block position space, validity is equivalent to injectivity of $F_w$. -/
theorem isValidAssignment_iff_injective {ℓ q : ℕ} [NeZero q] (w : BlockPos ℓ q → ZMod q) :
    IsValidAssignment w ↔ Function.Injective (targetMap w) :=
  (Fintype.bijective_iff_injective_and_card (targetMap w)).trans (and_iff_left rfl)

/-- An assignment $w$ is valid if and only if $i \mapsto i + w(b, i)$ is bijective on each
block $b \in \{1, \ldots, \ell\}$. -/
theorem isValidAssignment_iff_forall_block {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) :
    IsValidAssignment w ↔ ∀ b : Fin ℓ, Function.Bijective (fun i : ZMod q ↦ i + w (b, i)) := by
  constructor
  · rintro ⟨hinj, hsurj⟩ b
    refine ⟨fun i₁ i₂ h ↦ ?_, fun j ↦ ?_⟩
    · have hEq : targetMap w (b, i₁) = targetMap w (b, i₂) := Prod.ext rfl h
      exact congr_arg Prod.snd (hinj hEq)
    · obtain ⟨⟨b', i⟩, hbi⟩ := hsurj (b, j)
      rcases Prod.ext_iff.mp hbi with ⟨rfl, hi⟩
      exact ⟨i, hi⟩
  · intro h
    refine ⟨fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ hEq ↦ ?_, fun p ↦ ?_⟩
    · rcases Prod.ext_iff.mp hEq with ⟨rfl, hi⟩
      exact Prod.ext rfl ((h b₁).1 hi)
    · obtain ⟨i, hi⟩ := (h p.1).2 p.2
      exact ⟨(p.1, i), Prod.ext rfl hi⟩

/-- The finite set $E_r \subseteq W_r$ of valid assignments of composition $r$. -/
def validAssignments (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    Finset (BlockPos ℓ q → ZMod q) :=
  (assignmentsOfComp ℓ q r).filter IsValidAssignment

/-- Definitional expansion of `validAssignments`. -/
theorem validAssignments_def (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    validAssignments ℓ q r = (assignmentsOfComp ℓ q r).filter IsValidAssignment := rfl

/-- Membership characterization for `validAssignments`. -/
@[simp, grind =]
theorem mem_validAssignments {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    {w : BlockPos ℓ q → ZMod q} :
    w ∈ validAssignments ℓ q r ↔ freqComp w = r ∧ IsValidAssignment w := by
  simp [validAssignments]

/-- The finite set $I_r = W_r \setminus E_r$ of invalid assignments of composition $r$. -/
def invalidAssignments (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    Finset (BlockPos ℓ q → ZMod q) :=
  (assignmentsOfComp ℓ q r).filter (fun w ↦ ¬ IsValidAssignment w)

/-- Definitional expansion of `invalidAssignments`. -/
theorem invalidAssignments_def (ℓ q : ℕ) [NeZero q] (r : ZMod q → ℕ) :
    invalidAssignments ℓ q r = (assignmentsOfComp ℓ q r).filter (fun w ↦ ¬ IsValidAssignment w) :=
  rfl

/-- Membership characterization for `invalidAssignments`. -/
@[simp, grind =]
theorem mem_invalidAssignments {ℓ q : ℕ} [NeZero q] {r : ZMod q → ℕ}
    {w : BlockPos ℓ q → ZMod q} :
    w ∈ invalidAssignments ℓ q r ↔ freqComp w = r ∧ ¬ IsValidAssignment w := by
  simp [invalidAssignments]

/-- The valid and invalid assignments partition $W_r$: $|E_r| + |I_r| = |W_r|$. -/
theorem card_validAssignments_add_card_invalidAssignments (ℓ q : ℕ) [NeZero q]
    (r : ZMod q → ℕ) :
    (validAssignments ℓ q r).card + (invalidAssignments ℓ q r).card =
      (assignmentsOfComp ℓ q r).card :=
  card_filter_add_card_filter_not _

/-- The fixed cyclic shift $T_c(b, i) = (b, i + c)$ on block positions. -/
def fixedShift {ℓ q : ℕ} (c : ZMod q) (p : BlockPos ℓ q) : BlockPos ℓ q :=
  (p.1, p.2 + c)

/-- Definitional expansion of `fixedShift`. -/
theorem fixedShift_def {ℓ q : ℕ} (c : ZMod q) (p : BlockPos ℓ q) :
    fixedShift c p = (p.1, p.2 + c) := rfl

/-- Evaluation of `fixedShift`. -/
@[simp, grind =]
theorem fixedShift_apply {ℓ q : ℕ} (c : ZMod q) (p : BlockPos ℓ q) :
    fixedShift c p = (p.1, p.2 + c) := rfl

/-- For fixed `c : ZMod q`, `fixedShift c` is injective. -/
theorem fixedShift_injective {ℓ q : ℕ} (c : ZMod q) :
    Function.Injective (fixedShift (ℓ := ℓ) c) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  exact Prod.ext (Prod.ext_iff.mp h).1 (add_right_cancel (Prod.ext_iff.mp h).2)

/-- For fixed `c : ZMod q`, `fixedShift c` is bijective. -/
theorem fixedShift_bijective {ℓ q : ℕ} (c : ZMod q) :
    Function.Bijective (fixedShift (ℓ := ℓ) c) :=
  ⟨fixedShift_injective c, fun p ↦ ⟨(p.1, p.2 - c), by simp⟩⟩

/-- For fixed block position `p`, `c ↦ fixedShift c p` is injective. -/
theorem fixedShift_right_injective {ℓ q : ℕ} (p : BlockPos ℓ q) :
    Function.Injective (fun c : ZMod q ↦ fixedShift c p) :=
  fun _ _ h ↦ add_left_cancel (Prod.ext_iff.mp h).2

/-- Target evaluation expressed via `fixedShift`. -/
theorem targetMap_eq_fixedShift {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u : BlockPos ℓ q) :
    targetMap w u = fixedShift (w u) u := rfl

/-- Swapping the letters of an assignment $w$ at two positions $u, v \in X$:
$w^{\{u,v\}} = w \circ \tau_{u,v}$. -/
def swapAssignment {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u v : BlockPos ℓ q) :
    BlockPos ℓ q → ZMod q :=
  w ∘ Equiv.swap u v

/-- Definitional expansion of `swapAssignment`. -/
theorem swapAssignment_def {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u v : BlockPos ℓ q) :
    swapAssignment w u v = w ∘ Equiv.swap u v := rfl

/-- Pointwise evaluation of `swapAssignment`. -/
@[simp, grind =]
theorem swapAssignment_apply {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u v x : BlockPos ℓ q) :
    swapAssignment w u v x = w (Equiv.swap u v x) := rfl

/-- Value of `swapAssignment w u v` at `u`. -/
theorem swapAssignment_left {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u v : BlockPos ℓ q) :
    swapAssignment w u v u = w v := by simp

/-- Value of `swapAssignment w u v` at `v`. -/
theorem swapAssignment_right {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u v : BlockPos ℓ q) :
    swapAssignment w u v v = w u := by simp

/-- Value of `swapAssignment w u v` away from `u` and `v`. -/
theorem swapAssignment_of_ne_of_ne {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    {u v x : BlockPos ℓ q} (hxu : x ≠ u) (hxv : x ≠ v) :
    swapAssignment w u v x = w x := by
  simp [Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- Symmetry of `swapAssignment` in `u` and `v`. -/
theorem swapAssignment_comm {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u v : BlockPos ℓ q) :
    swapAssignment w u v = swapAssignment w v u := by
  rw [swapAssignment_def, swapAssignment_def, Equiv.swap_comm]

/-- Swapping a position with itself leaves the assignment unchanged. -/
@[simp]
theorem swapAssignment_self {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q) (u : BlockPos ℓ q) :
    swapAssignment w u u = w := by ext x; simp

/-- Swapping `(u, v)` twice restores the original assignment. -/
@[simp]
theorem swapAssignment_swapAssignment {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) :
    swapAssignment (swapAssignment w u v) u v = w := by ext x; simp

/-- Swapping two positions preserves frequency composition. -/
@[simp]
theorem freqComp_swapAssignment {ℓ q : ℕ} [NeZero q] (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) :
    freqComp (swapAssignment w u v) = freqComp w :=
  freqComp_comp_equiv (Equiv.swap u v) w

/-! ### 3. Defect Analysis and Double-Counting Identity (Steps 2–3) -/

/-- Target of `u` after swapping `(u, v)`. -/
theorem targetMap_swapAssignment_left {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) :
    targetMap (swapAssignment w u v) u = fixedShift (w v) u := by simp [targetMap, fixedShift]

/-- Target of `v` after swapping `(u, v)`. -/
theorem targetMap_swapAssignment_right {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    (u v : BlockPos ℓ q) :
    targetMap (swapAssignment w u v) v = fixedShift (w u) v := by simp [targetMap, fixedShift]

/-- Target of any position away from `{u, v}` is unchanged by swapping `(u, v)`. -/
theorem targetMap_swapAssignment_of_ne_of_ne {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    {u v x : BlockPos ℓ q} (hxu : x ≠ u) (hxv : x ≠ v) :
    targetMap (swapAssignment w u v) x = targetMap w x := by
  rw [targetMap_apply, targetMap_apply, swapAssignment_of_ne_of_ne w hxu hxv]

/-- After swapping two positions carrying distinct letters in a valid assignment $w$,
the old target $\alpha = F_w(u)$ has no preimage under $F_{w^{\{u,v\}}}$. -/
theorem targetMap_swapAssignment_ne_old_left {ℓ q : ℕ} {w : BlockPos ℓ q → ZMod q}
    (hw : IsValidAssignment w) {u v : BlockPos ℓ q} (hwuv : w u ≠ w v) (x : BlockPos ℓ q) :
    targetMap (swapAssignment w u v) x ≠ targetMap w u := by
  have huv : u ≠ v := ne_of_apply_ne w hwuv
  by_cases hxu : x = u
  · subst hxu; rw [targetMap_swapAssignment_left, targetMap_eq_fixedShift]
    exact fun h ↦ hwuv (fixedShift_right_injective x h).symm
  · by_cases hxv : x = v
    · subst hxv; rw [targetMap_swapAssignment_right, targetMap_eq_fixedShift]
      exact fun h ↦ huv (fixedShift_injective (w u) h).symm
    · rw [targetMap_swapAssignment_of_ne_of_ne w hxu hxv]
      exact fun h ↦ hxu (hw.1 h)

/-- After swapping two positions carrying distinct letters in a valid assignment $w$,
the old target $\beta = F_w(v)$ has no preimage under $F_{w^{\{u,v\}}}$. -/
theorem targetMap_swapAssignment_ne_old_right {ℓ q : ℕ} {w : BlockPos ℓ q → ZMod q}
    (hw : IsValidAssignment w) {u v : BlockPos ℓ q} (hwuv : w u ≠ w v) (x : BlockPos ℓ q) :
    targetMap (swapAssignment w u v) x ≠ targetMap w v := by
  rw [swapAssignment_comm]; exact targetMap_swapAssignment_ne_old_left hw hwuv.symm x

/-- Swapping two positions carrying distinct letters in a valid assignment always yields
an invalid assignment. -/
theorem not_isValidAssignment_swapAssignment_of_valid {ℓ q : ℕ} {w : BlockPos ℓ q → ZMod q}
    (hw : IsValidAssignment w) {u v : BlockPos ℓ q} (hwuv : w u ≠ w v) :
    ¬ IsValidAssignment (swapAssignment w u v) := by
  intro hval
  obtain ⟨x, hx⟩ := hval.2 (targetMap w u)
  exact targetMap_swapAssignment_ne_old_left hw hwuv x hx

/-- Any pair $\{u', v'\}$ whose swap repairs $v_{\mathrm{inv}}$ must intersect every pair of
distinct positions $\{x_1, x_2\}$ that collide under $F_{v_{\mathrm{inv}}}$. -/
theorem repair_intersects_collision {ℓ q : ℕ} {v_inv : BlockPos ℓ q → ZMod q}
    {u' v' : BlockPos ℓ q} (hval : IsValidAssignment (swapAssignment v_inv u' v'))
    {x₁ x₂ : BlockPos ℓ q} (hx : x₁ ≠ x₂)
    (hcoll : targetMap v_inv x₁ = targetMap v_inv x₂) :
    (x₁ = u' ∨ x₁ = v') ∨ (x₂ = u' ∨ x₂ = v') := by
  by_contra! h
  rcases h with ⟨⟨hx1u, hx1v⟩, ⟨hx2u, hx2v⟩⟩
  have h1 := targetMap_swapAssignment_of_ne_of_ne v_inv hx1u hx1v
  have h2 := targetMap_swapAssignment_of_ne_of_ne v_inv hx2u hx2v
  exact hx (hval.1 (by rw [h1, h2, hcoll]))

/-- If two positions $x_1, x_2$ carry the same letter $c$ and have the same target under $F_w$,
then $x_1 = x_2$ because $T_c$ is injective. -/
theorem eq_of_targetMap_eq_of_apply_eq {ℓ q : ℕ} (w : BlockPos ℓ q → ZMod q)
    {x₁ x₂ : BlockPos ℓ q} {c : ZMod q} (h1 : w x₁ = c) (h2 : w x₂ = c)
    (ht : targetMap w x₁ = targetMap w x₂) :
    x₁ = x₂ := by
  apply fixedShift_injective c
  calc
    fixedShift c x₁ = targetMap w x₁ := by rw [← h1, targetMap_eq_fixedShift]
    _ = targetMap w x₂ := ht
    _ = fixedShift c x₂ := by rw [← h2, targetMap_eq_fixedShift]

/-- In the defect pattern with two distinct new targets $\gamma = F_{w^{\{u,v\}}}(u)$ and
$\delta = F_{w^{\{u,v\}}}(v)$ ($\gamma \ne \delta$), where $u_0 = F_w^{-1}(\gamma)$ and
$v_0 = F_w^{-1}(\delta)$, any repair $\{u', v'\}$ of $w^{\{u,v\}}$ must choose one position from
$\{u, u_0\}$ and one position from $\{v, v_0\}$. -/
theorem repair_mem_of_ne_new_targets {ℓ q : ℕ} {w : BlockPos ℓ q → ZMod q}
    (hw : IsValidAssignment w) {u v u₀ v₀ : BlockPos ℓ q} (hwuv : w u ≠ w v)
    (hu₀ : targetMap w u₀ = targetMap (swapAssignment w u v) u)
    (hv₀ : targetMap w v₀ = targetMap (swapAssignment w u v) v)
    (hne : targetMap (swapAssignment w u v) u ≠ targetMap (swapAssignment w u v) v)
    {u' v' : BlockPos ℓ q}
    (hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) u' v')) :
    (u' ∈ ({u, u₀} : Finset (BlockPos ℓ q)) ∧ v' ∈ ({v, v₀} : Finset (BlockPos ℓ q))) ∨
      (u' ∈ ({v, v₀} : Finset (BlockPos ℓ q)) ∧ v' ∈ ({u, u₀} : Finset (BlockPos ℓ q))) := by
  set v_inv := swapAssignment w u v
  have hu₀u : u₀ ≠ u := fun h ↦
    targetMap_swapAssignment_ne_old_left hw hwuv u (by rw [← hu₀, h])
  have hu₀v : u₀ ≠ v := fun h ↦
    targetMap_swapAssignment_ne_old_right hw hwuv u (by rw [← hu₀, h])
  have hv₀u : v₀ ≠ u := fun h ↦
    targetMap_swapAssignment_ne_old_left hw hwuv v (by rw [← hv₀, h])
  have hv₀v : v₀ ≠ v := fun h ↦
    targetMap_swapAssignment_ne_old_right hw hwuv v (by rw [← hv₀, h])
  have htu₀ : targetMap v_inv u₀ = targetMap v_inv u := by
    rw [targetMap_swapAssignment_of_ne_of_ne w hu₀u hu₀v, hu₀]
  have htv₀ : targetMap v_inv v₀ = targetMap v_inv v := by
    rw [targetMap_swapAssignment_of_ne_of_ne w hv₀u hv₀v, hv₀]
  have hcoll₁ := repair_intersects_collision hrep hu₀u.symm htu₀.symm
  have hcoll₂ := repair_intersects_collision hrep hv₀v.symm htv₀.symm
  have hdisj : ∀ x, x ∈ ({u, u₀} : Finset (BlockPos ℓ q)) →
      x ∈ ({v, v₀} : Finset (BlockPos ℓ q)) → False := by
    intro x hx1 hx2
    have hx1' : targetMap v_inv x = targetMap v_inv u := by
      rcases mem_insert.mp hx1 with rfl | hx1
      · rfl
      · rw [mem_singleton.mp hx1, htu₀]
    have hx2' : targetMap v_inv x = targetMap v_inv v := by
      rcases mem_insert.mp hx2 with rfl | hx2
      · rfl
      · rw [mem_singleton.mp hx2, htv₀]
    exact hne (hx1'.symm.trans hx2')
  have h1 : u' ∈ ({u, u₀} : Finset _) ∨ v' ∈ ({u, u₀} : Finset _) := by
    simp only [mem_insert, mem_singleton]; tauto
  have h2 : u' ∈ ({v, v₀} : Finset _) ∨ v' ∈ ({v, v₀} : Finset _) := by
    simp only [mem_insert, mem_singleton]; tauto
  rcases h1 with hu1 | hv1 <;> rcases h2 with hu2 | hv2
  · exact (hdisj u' hu1 hu2).elim
  · exact Or.inl ⟨hu1, hv2⟩
  · exact Or.inr ⟨hu2, hv1⟩
  · exact (hdisj v' hv1 hv2).elim

/-- In the defect pattern with a single shared new target
$\gamma = F_{w^{\{u,v\}}}(u) = F_{w^{\{u,v\}}}(v)$, where $u_0 = F_w^{-1}(\gamma)$, any repair
$\{u', v'\}$ of $w^{\{u,v\}}$ must choose both positions from $\{u, v, u_0\}$. -/
theorem repair_mem_of_eq_new_targets {ℓ q : ℕ} {w : BlockPos ℓ q → ZMod q}
    (hw : IsValidAssignment w) {u v u₀ : BlockPos ℓ q} (hwuv : w u ≠ w v)
    (hu₀ : targetMap w u₀ = targetMap (swapAssignment w u v) u)
    (heq : targetMap (swapAssignment w u v) u = targetMap (swapAssignment w u v) v)
    {u' v' : BlockPos ℓ q}
    (hrep : IsValidAssignment (swapAssignment (swapAssignment w u v) u' v')) :
    u' ∈ ({u, v, u₀} : Finset (BlockPos ℓ q)) ∧ v' ∈ ({u, v, u₀} : Finset (BlockPos ℓ q)) := by
  set v_inv := swapAssignment w u v
  have huv : u ≠ v := ne_of_apply_ne w hwuv
  have hu₀u : u₀ ≠ u := fun h ↦
    targetMap_swapAssignment_ne_old_left hw hwuv u (by rw [← hu₀, h])
  have hu₀v : u₀ ≠ v := fun h ↦
    targetMap_swapAssignment_ne_old_right hw hwuv u (by rw [← hu₀, h])
  have htu₀ : targetMap v_inv u₀ = targetMap v_inv u := by
    rw [targetMap_swapAssignment_of_ne_of_ne w hu₀u hu₀v, hu₀]
  have hcoll₁ := repair_intersects_collision hrep huv heq
  have hcoll₂ := repair_intersects_collision hrep hu₀u.symm htu₀.symm
  have hcoll₃ := repair_intersects_collision hrep hu₀v.symm (htu₀.trans heq).symm
  simp only [mem_insert, mem_singleton]
  by_contra h; push Not at h
  by_cases hu' : u' = u ∨ u' = v ∨ u' = u₀
  · have hv' : v' ≠ u ∧ v' ≠ v ∧ v' ≠ u₀ := h hu'
    rcases hu' with rfl | rfl | rfl
    · rcases hcoll₃ with (rfl | h1) | (h2 | h3)
      · exact huv rfl
      · exact hv'.2.1 h1.symm
      · exact hu₀u h2
      · exact hv'.2.2 h3.symm
    · rcases hcoll₂ with (h1 | h2) | (h3 | h4)
      · exact huv h1
      · exact hv'.1 h2.symm
      · exact hu₀v h3
      · exact hv'.2.2 h4.symm
    · rcases hcoll₁ with (h1 | h2) | (h3 | h4)
      · exact hu₀u h1.symm
      · exact hv'.1 h2.symm
      · exact hu₀v h3.symm
      · exact hv'.2.1 h4.symm
  · rcases hcoll₁ with (h1 | rfl) | (h2 | rfl)
    · exact hu' (Or.inl h1.symm)
    · rcases hcoll₃ with (h3 | h4) | (h5 | h6)
      · exact hu' (Or.inr (Or.inl h3.symm))
      · exact huv h4.symm
      · exact hu' (Or.inr (Or.inr h5.symm))
      · exact hu₀u h6
    · exact hu' (Or.inr (Or.inl h2.symm))
    · rcases hcoll₂ with (h3 | h4) | (h5 | h6)
      · exact hu' (Or.inl h3.symm)
      · exact huv h4
      · exact hu' (Or.inr (Or.inr h5.symm))
      · exact hu₀v h6

/-- Set of ordered position pairs permitted for swapping in an assignment $w$. -/
def permittedPairs {ℓ q : ℕ} [NeZero q]
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)] (w : BlockPos ℓ q → ZMod q) :
    Finset (BlockPos ℓ q × BlockPos ℓ q) :=
  univ.filter (fun p ↦ Permitted w p.1 p.2)

/-- Definitional expansion of `permittedPairs`. -/
theorem permittedPairs_def {ℓ q : ℕ} [NeZero q]
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)] (w : BlockPos ℓ q → ZMod q) :
    permittedPairs Permitted w = univ.filter (fun p ↦ Permitted w p.1 p.2) := rfl

/-- Membership characterization for `permittedPairs`. -/
@[simp, grind =]
theorem mem_permittedPairs {ℓ q : ℕ} [NeZero q]
    {Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop}
    [∀ w u v, Decidable (Permitted w u v)] {w : BlockPos ℓ q → ZMod q}
    {p : BlockPos ℓ q × BlockPos ℓ q} :
    p ∈ permittedPairs Permitted w ↔ Permitted w p.1 p.2 := by
  simp [permittedPairs]

/-- Set of permitted ordered position pairs whose swap repairs an assignment $v$. -/
def permittedRepairs {ℓ q : ℕ} [NeZero q]
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)] (v : BlockPos ℓ q → ZMod q) :
    Finset (BlockPos ℓ q × BlockPos ℓ q) :=
  univ.filter (fun p ↦ Permitted v p.1 p.2 ∧ IsValidAssignment (swapAssignment v p.1 p.2))

/-- Definitional expansion of `permittedRepairs`. -/
theorem permittedRepairs_def {ℓ q : ℕ} [NeZero q]
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)] (v : BlockPos ℓ q → ZMod q) :
    permittedRepairs Permitted v =
      univ.filter (fun p ↦ Permitted v p.1 p.2 ∧ IsValidAssignment (swapAssignment v p.1 p.2)) :=
  rfl

/-- Membership characterization for `permittedRepairs`. -/
@[simp, grind =]
theorem mem_permittedRepairs {ℓ q : ℕ} [NeZero q]
    {Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop}
    [∀ w u v, Decidable (Permitted w u v)] {v : BlockPos ℓ q → ZMod q}
    {p : BlockPos ℓ q × BlockPos ℓ q} :
    p ∈ permittedRepairs Permitted v ↔
      Permitted v p.1 p.2 ∧ IsValidAssignment (swapAssignment v p.1 p.2) := by
  simp [permittedRepairs]

/-- The switching double-counting identity: for any swap rule `Permitted` that only permits swaps of
distinct letters and is preserved under reversing a swap, the total number of permitted swaps
leaving $E_r$ equals the total number of permitted repairs from $I_r$ into $E_r$. -/
theorem sum_card_permittedPairs_eq_sum_card_permittedRepairs {ℓ q : ℕ} [NeZero q]
    (r : ZMod q → ℕ)
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)]
    (h_ne : ∀ w ∈ validAssignments ℓ q r, ∀ u v, Permitted w u v → w u ≠ w v)
    (h_swap : ∀ w ∈ assignmentsOfComp ℓ q r, ∀ u v,
      Permitted (swapAssignment w u v) u v ↔ Permitted w u v) :
    ∑ w ∈ validAssignments ℓ q r, (permittedPairs Permitted w).card =
      ∑ v ∈ invalidAssignments ℓ q r, (permittedRepairs Permitted v).card := by
  rw [← card_sigma, ← card_sigma]
  refine Finset.card_bij'
    (fun x _ ↦ ⟨swapAssignment x.1 x.2.1 x.2.2, x.2⟩)
    (fun y _ ↦ ⟨swapAssignment y.1 y.2.1 y.2.2, y.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨w, ⟨u, v⟩⟩ hx
    simp only [mem_sigma, mem_validAssignments, mem_permittedPairs] at hx
    rcases hx with ⟨⟨hcomp, hval⟩, hperm⟩
    simp only [mem_sigma, mem_invalidAssignments, mem_permittedRepairs,
      freqComp_swapAssignment, swapAssignment_swapAssignment]
    have hw_mem : w ∈ validAssignments ℓ q r := mem_validAssignments.mpr ⟨hcomp, hval⟩
    have hw_ass : w ∈ assignmentsOfComp ℓ q r := mem_assignmentsOfComp.mpr hcomp
    refine ⟨⟨hcomp, not_isValidAssignment_swapAssignment_of_valid hval
      (h_ne w hw_mem u v hperm)⟩, (h_swap w hw_ass u v).mpr hperm, hval⟩
  · rintro ⟨v_inv, ⟨u, v⟩⟩ hy
    simp only [mem_sigma, mem_invalidAssignments, mem_permittedRepairs] at hy
    rcases hy with ⟨⟨hcomp, _⟩, hperm, hval⟩
    simp only [mem_sigma, mem_validAssignments, mem_permittedPairs, freqComp_swapAssignment]
    have hv_ass : v_inv ∈ assignmentsOfComp ℓ q r := mem_assignmentsOfComp.mpr hcomp
    exact ⟨⟨hcomp, hval⟩, (h_swap v_inv hv_ass u v).mpr hperm⟩
  · rintro ⟨w, ⟨u, v⟩⟩ _; simp
  · rintro ⟨v_inv, ⟨u, v⟩⟩ _; simp

/-- Double-counting inequality comparing valid and invalid assignments: if every $w \in E_r$ has at
least $d$ permitted pairs and every $v \in I_r$ has at most $R$ permitted repairs, then
$d |E_r| \le R |I_r|$. -/
theorem mul_card_validAssignments_le_mul_card_invalidAssignments {ℓ q : ℕ} [NeZero q]
    (r : ZMod q → ℕ)
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)]
    (h_ne : ∀ w ∈ validAssignments ℓ q r, ∀ u v, Permitted w u v → w u ≠ w v)
    (h_swap : ∀ w ∈ assignmentsOfComp ℓ q r, ∀ u v,
      Permitted (swapAssignment w u v) u v ↔ Permitted w u v)
    {d R : ℕ}
    (hd : ∀ w ∈ validAssignments ℓ q r, d ≤ (permittedPairs Permitted w).card)
    (hR : ∀ v ∈ invalidAssignments ℓ q r, (permittedRepairs Permitted v).card ≤ R) :
    d * (validAssignments ℓ q r).card ≤ R * (invalidAssignments ℓ q r).card := by
  calc
    d * (validAssignments ℓ q r).card
      = (validAssignments ℓ q r).card • d := by rw [smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ validAssignments ℓ q r, (permittedPairs Permitted w).card :=
      card_nsmul_le_sum (validAssignments ℓ q r) _ d hd
    _ = ∑ v ∈ invalidAssignments ℓ q r, (permittedRepairs Permitted v).card :=
      sum_card_permittedPairs_eq_sum_card_permittedRepairs r Permitted h_ne h_swap
    _ ≤ (invalidAssignments ℓ q r).card • R :=
      sum_le_card_nsmul (invalidAssignments ℓ q r) _ R hR
    _ = R * (invalidAssignments ℓ q r).card := by rw [smul_eq_mul, mul_comm]

/-- Switching density inequality: under the hypotheses of
`mul_card_validAssignments_le_mul_card_invalidAssignments`, $(d + R)|E_r| \le R|W_r|$. -/
theorem add_mul_card_validAssignments_le_mul_card_assignmentsOfComp {ℓ q : ℕ} [NeZero q]
    (r : ZMod q → ℕ)
    (Permitted : (BlockPos ℓ q → ZMod q) → BlockPos ℓ q → BlockPos ℓ q → Prop)
    [∀ w u v, Decidable (Permitted w u v)]
    (h_ne : ∀ w ∈ validAssignments ℓ q r, ∀ u v, Permitted w u v → w u ≠ w v)
    (h_swap : ∀ w ∈ assignmentsOfComp ℓ q r, ∀ u v,
      Permitted (swapAssignment w u v) u v ↔ Permitted w u v)
    {d R : ℕ}
    (hd : ∀ w ∈ validAssignments ℓ q r, d ≤ (permittedPairs Permitted w).card)
    (hR : ∀ v ∈ invalidAssignments ℓ q r, (permittedRepairs Permitted v).card ≤ R) :
    (d + R) * (validAssignments ℓ q r).card ≤ R * (assignmentsOfComp ℓ q r).card := by
  have h1 :=
    mul_card_validAssignments_le_mul_card_invalidAssignments r Permitted h_ne h_swap hd hR
  have h2 := card_validAssignments_add_card_invalidAssignments ℓ q r
  calc
    (d + R) * (validAssignments ℓ q r).card
      = d * (validAssignments ℓ q r).card + R * (validAssignments ℓ q r).card := add_mul d R _
    _ ≤ R * (invalidAssignments ℓ q r).card + R * (validAssignments ℓ q r).card :=
      Nat.add_le_add_right h1 _
    _ = R * ((validAssignments ℓ q r).card + (invalidAssignments ℓ q r).card) := by ring
    _ = R * (assignmentsOfComp ℓ q r).card := by rw [h2]

end Papers.arxiv_2609_15757
