module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Saturation
public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_10936.Defs

import PaperLib.Meta.Linter.ForbidAxioms
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Sequences, Recurrence, Finite Branching, and Minimal-Form Properties

This module continues the Section 2 and Section 4 definitions of Sam Arkle and Andrew Polonsky,
*A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`), defining reduction
sequences, cofinality, boundedness, recurrence, increasingness, finite branching, decidability
predicates, and the minimal-form family (`MF`, `WM`, `SM`, `SMseq`, `MP`).

Constructive propositions and proofs are verified free of `Classical.choice` via
`@[constructive_zf]`.

## Main declarations

* `Papers.arxiv_2603_10936.IsDecreasingSeq`, `IsIncreasingSeq`, `IsReflIncreasingSeq`,
  `HasCofinalityAt`, `HasCofinalityProperty`, `IsSeqBound`, `IsBoundedSeq`,
  `HasBoundednessProperty`, `HasRecurrenceProperty`, `HasWeakRecurrenceProperty`,
  `IsIncreasingRel`, `IsFinitelyBranchingAt`, `IsFinitelyBranching`, `DecSN`, `IsPredMinDec`:
  sequence, cofinality (`CP`), boundedness (`BP`), recurrence (`RP`, `RP^-`), increasingness
  (`Inc`), finite branching (`FB`), and decidability predicates.
* `Papers.arxiv_2603_10936.IsMinimalForm`, `IsWeaklyMinimalizing`,
  `IsWeaklyMinimalizingGlobal`, `IsStronglyMinimalizing`, `IsStronglyMinimalizingGlobal`,
  `IsSeqStronglyMinimalizing`, `IsSeqStronglyMinimalizingGlobal`, `HasMinimalFormPropAt`,
  `HasMinimalFormProp`: minimal-form family (`MF`, `WM`, `SM`, `SMseq`, `MP`).
* `Papers.arxiv_2603_10936.hasCofinalityAt_of_isNormalForm`,
  `hasCofinalityAt_imp_isConfluentAt`,
  `hasCofinalityAt_of_isWeaklyNormalizingAt_of_isConfluentAt`,
  `hasCofinalityAt_iff_isConfluentAt_of_isWeaklyNormalizingAt`,
  `exists_normalizing_not_hasCofinalityAt`: cofinality normal-form, confluence, and
  non-confluent counterexample results.
* `Papers.arxiv_2603_10936.hasRecurrenceProperty_of_isIncreasingRel`,
  `hasRecurrenceProperty_iff_weak`, `isFinitelyBranching_iff_isImageFinite`: basic Section 2
  propositions and upstream carrier bridge.

## Source correspondence

* `Definitions.tex:121-169`: `IsDecreasingSeq`, `IsIncreasingSeq`, `IsReflIncreasingSeq`,
  `HasCofinalityAt`, `HasCofinalityProperty`, `IsSeqBound`, `IsBoundedSeq`,
  `HasBoundednessProperty`, `HasRecurrenceProperty`, `HasWeakRecurrenceProperty`,
  `IsIncreasingRel`, `hasCofinalityAt_of_isNormalForm`, `hasCofinalityAt_imp_isConfluentAt`,
  `hasCofinalityAt_of_isWeaklyNormalizingAt_of_isConfluentAt`,
  `exists_normalizing_not_hasCofinalityAt`.
* `Definitions.tex:175-180`: `hasRecurrenceProperty_of_isIncreasingRel`,
  `hasRecurrenceProperty_iff_weak`.
* `Definitions.tex:192-201`: `IsFinitelyBranchingAt`, `IsFinitelyBranching`,
  `isFinitelyBranching_iff_isImageFinite`.
* `Implications.tex:20-30`: `IsMinimalForm`, `IsWeaklyMinimalizing`,
  `IsStronglyMinimalizing`, `IsSeqStronglyMinimalizing`, `HasMinimalFormPropAt` and globals.

## Formalization Notes

Note: `Definitions.tex:142` (`arXiv:2603.10936v1`) remarks parenthetically that "(In particular,
normalizing $x$ have the cofinality property.)" Because `HasCofinalityAt` implies local
confluence (`hasCofinalityAt_imp_isConfluentAt`), any non-confluent normalizing element (such as
`0` in `0 → 1`, `0 → 2` on `Fin 3`, witnessed by `exists_normalizing_not_hasCofinalityAt`)
refutes the literal `WN`/`SN` claim. The sharp repair holds for normal forms
(`hasCofinalityAt_of_isNormalForm`) and for confluent weakly normalizing elements
(`hasCofinalityAt_of_isWeaklyNormalizingAt_of_isConfluentAt`).
-/

public section

namespace Papers.arxiv_2603_10936

universe u

section SequencesAndRecurrence

variable {α : Type u}

/-- An `r`-decreasing sequence (`∀ k, r (s (k + 1)) (s k)`). -/
def IsDecreasingSeq (r : α → α → Prop) (s : ℕ → α) : Prop :=
  ∀ k, r (s (k + 1)) (s k)

/-- Definitional unfolding of `IsDecreasingSeq`. -/
@[constructive_zf]
theorem isDecreasingSeq_def (r : α → α → Prop) (s : ℕ → α) :
    IsDecreasingSeq r s = ∀ k, r (s (k + 1)) (s k) := by
  rw [IsDecreasingSeq]

/-- Characterization of `IsDecreasingSeq`. -/
@[simp, grind =, constructive_zf]
theorem isDecreasingSeq_iff {r : α → α → Prop} {s : ℕ → α} :
    IsDecreasingSeq r s ↔ ∀ k, r (s (k + 1)) (s k) := by
  rw [isDecreasingSeq_def]

/-- An `r`-increasing sequence (`∀ k, r (s k) (s (k + 1))`). -/
def IsIncreasingSeq (r : α → α → Prop) (s : ℕ → α) : Prop :=
  ∀ k, r (s k) (s (k + 1))

/-- Definitional unfolding of `IsIncreasingSeq`. -/
@[constructive_zf]
theorem isIncreasingSeq_def (r : α → α → Prop) (s : ℕ → α) :
    IsIncreasingSeq r s = ∀ k, r (s k) (s (k + 1)) := by
  rw [IsIncreasingSeq]

/-- Characterization of `IsIncreasingSeq`. -/
@[simp, grind =, constructive_zf]
theorem isIncreasingSeq_iff {r : α → α → Prop} {s : ℕ → α} :
    IsIncreasingSeq r s ↔ ∀ k, r (s k) (s (k + 1)) := by
  rw [isIncreasingSeq_def]

/-- A sequence is `r^r`-increasing (`∀ k, ReflGen r (s k) (s (k + 1))`). -/
def IsReflIncreasingSeq (r : α → α → Prop) (s : ℕ → α) : Prop :=
  ∀ k, Relation.ReflGen r (s k) (s (k + 1))

/-- Definitional unfolding of `IsReflIncreasingSeq`. -/
@[constructive_zf]
theorem isReflIncreasingSeq_def (r : α → α → Prop) (s : ℕ → α) :
    IsReflIncreasingSeq r s = ∀ k, Relation.ReflGen r (s k) (s (k + 1)) := by
  rw [IsReflIncreasingSeq]

/-- Characterization of `IsReflIncreasingSeq`. -/
@[simp, grind =, constructive_zf]
theorem isReflIncreasingSeq_iff {r : α → α → Prop} {s : ℕ → α} :
    IsReflIncreasingSeq r s ↔ ∀ k, Relation.ReflGen r (s k) (s (k + 1)) := by
  rw [isReflIncreasingSeq_def]

/-- Any `r`-increasing sequence satisfies `ReflTransGen r (s i) (s j)` whenever `i ≤ j`. -/
@[constructive_zf]
theorem IsIncreasingSeq.reflTransGen_of_le {r : α → α → Prop} {s : ℕ → α}
    (hs : IsIncreasingSeq r s) {i j : ℕ} (hij : i ≤ j) : Relation.ReflTransGen r (s i) (s j) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact .refl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact .refl
    · exact (ih (Nat.le_of_lt_succ hlt)).tail (hs k)

/-- Any `r^r`-increasing sequence satisfies `ReflTransGen r (s i) (s j)` whenever `i ≤ j`. -/
@[constructive_zf]
theorem IsReflIncreasingSeq.reflTransGen_of_le {r : α → α → Prop} {s : ℕ → α}
    (hs : IsReflIncreasingSeq r s) {i j : ℕ} (hij : i ≤ j) :
    Relation.ReflTransGen r (s i) (s j) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact .refl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact .refl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (hs k).to_reflTransGen

/-- Local cofinality property (`x ∈ CP_R`): there exists an `r^r`-increasing sequence starting
at `x` such that every multi-step reduct of `x` reduces to some term of the sequence. -/
def HasCofinalityAt (r : α → α → Prop) (x : α) : Prop :=
  ∃ s : ℕ → α, s 0 = x ∧ IsReflIncreasingSeq r s ∧
    ∀ y, Relation.ReflTransGen r x y → ∃ i, Relation.ReflTransGen r y (s i)

/-- Definitional unfolding of `HasCofinalityAt`. -/
@[constructive_zf]
theorem hasCofinalityAt_def (r : α → α → Prop) (x : α) :
    HasCofinalityAt r x =
      ∃ s : ℕ → α, s 0 = x ∧ IsReflIncreasingSeq r s ∧
        ∀ y, Relation.ReflTransGen r x y → ∃ i, Relation.ReflTransGen r y (s i) := by
  rw [HasCofinalityAt]

/-- Characterization of `HasCofinalityAt`. -/
@[simp, grind =, constructive_zf]
theorem hasCofinalityAt_iff {r : α → α → Prop} {x : α} :
    HasCofinalityAt r x ↔
      ∃ s : ℕ → α, s 0 = x ∧ IsReflIncreasingSeq r s ∧
        ∀ y, Relation.ReflTransGen r x y → ∃ i, Relation.ReflTransGen r y (s i) := by
  rw [hasCofinalityAt_def]

/-- Global cofinality property (`CP(R)`). -/
def HasCofinalityProperty (r : α → α → Prop) : Prop :=
  ∀ x, HasCofinalityAt r x

/-- Definitional unfolding of `HasCofinalityProperty`. -/
@[constructive_zf]
theorem hasCofinalityProperty_def (r : α → α → Prop) :
    HasCofinalityProperty r = ∀ x, HasCofinalityAt r x := by
  rw [HasCofinalityProperty]

/-- Characterization of `HasCofinalityProperty`. -/
@[simp, grind =, constructive_zf]
theorem hasCofinalityProperty_iff {r : α → α → Prop} :
    HasCofinalityProperty r ↔ ∀ x, HasCofinalityAt r x := by
  rw [hasCofinalityProperty_def]

/-- Normal forms satisfy the cofinality property via the constant sequence (`ReflGen.refl`). -/
@[constructive_zf]
theorem hasCofinalityAt_of_isNormalForm {r : α → α → Prop} {x : α}
    (hx : Relation.IsNormalForm r x) : HasCofinalityAt r x :=
  ⟨fun _ ↦ x, rfl, fun _ ↦ .refl, fun _ hxy ↦
    ⟨0, (isNormalForm_reflTransGen_eq hx hxy) ▸ .refl⟩⟩

@[constructive_zf]
private lemma exists_reflInc_to {r : α → α → Prop} {x m : α}
    (h : Relation.ReflTransGen r x m) :
    ∃ (k : ℕ) (s : ℕ → α), s 0 = x ∧ s k = m ∧ IsReflIncreasingSeq r s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ ↦ m, rfl, rfl, isReflIncreasingSeq_iff.mpr fun _ ↦ .refl⟩
  | head hxy _ ih =>
    rcases ih with ⟨k, s, hs0, hsk, hs⟩
    refine ⟨k + 1, fun | 0 => _ | n + 1 => s n, rfl, hsk, isReflIncreasingSeq_iff.mpr fun
      | 0 => ?_
      | n + 1 => isReflIncreasingSeq_iff.mp hs n⟩
    simpa only [hs0] using Relation.ReflGen.single hxy

/-- Local cofinality implies local confluence (`CP_x → CR_x`). -/
@[constructive_zf]
theorem hasCofinalityAt_imp_isConfluentAt {r : α → α → Prop} {x : α}
    (hcp : HasCofinalityAt r x) : IsConfluentAt r x := by
  rw [hasCofinalityAt_iff] at hcp; rw [isConfluentAt_iff]
  rcases hcp with ⟨s, _, hs, hcof⟩
  intro b c hxc hxb
  obtain ⟨i, hci⟩ := hcof c hxc
  obtain ⟨j, hbj⟩ := hcof b hxb
  exact ⟨s (max i j), hci.trans (hs.reflTransGen_of_le (Nat.le_max_left i j)),
    hbj.trans (hs.reflTransGen_of_le (Nat.le_max_right i j))⟩

/-- Sharp repair for `Definitions.tex:142`: every confluent weakly normalizing element satisfies
the cofinality property (`WN_x ∧ CR_x → CP_x`). -/
@[constructive_zf]
theorem hasCofinalityAt_of_isWeaklyNormalizingAt_of_isConfluentAt {r : α → α → Prop} {x : α}
    (hwn : IsWeaklyNormalizingAt r x) (hcr : IsConfluentAt r x) : HasCofinalityAt r x := by
  obtain ⟨n, hxn, hn⟩ := isWeaklyNormalizingAt_iff.mp hwn
  obtain ⟨k, s, hs0, hsk, hs⟩ := exists_reflInc_to hxn
  refine hasCofinalityAt_iff.mpr ⟨s, hs0, hs, fun y hxy ↦ ?_⟩
  obtain ⟨d, hyd, hnd⟩ := isConfluentAt_iff.mp hcr n y hxy hxn
  exact ⟨k, hsk ▸ (isNormalForm_reflTransGen_eq hn hnd) ▸ hyd⟩

/-- For a weakly normalizing element `x`, local cofinality is equivalent to local confluence. -/
@[constructive_zf]
theorem hasCofinalityAt_iff_isConfluentAt_of_isWeaklyNormalizingAt {r : α → α → Prop} {x : α}
    (hwn : IsWeaklyNormalizingAt r x) : HasCofinalityAt r x ↔ IsConfluentAt r x :=
  ⟨hasCofinalityAt_imp_isConfluentAt, hasCofinalityAt_of_isWeaklyNormalizingAt_of_isConfluentAt hwn⟩

private def nonConfForkRel (x y : Fin 3) : Prop := x = 0 ∧ (y = 1 ∨ y = 2)

/-- Disproof of the literal `Definitions.tex:142` remark: `0 → 1`, `0 → 2` on `Fin 3` is
strongly and weakly normalizing at `0` yet fails `HasCofinalityAt`. -/
@[constructive_zf]
theorem exists_normalizing_not_hasCofinalityAt :
    ∃ (r : Fin 3 → Fin 3 → Prop) (x : Fin 3),
      IsStronglyNormalizingAt r x ∧ IsWeaklyNormalizingAt r x ∧ ¬ HasCofinalityAt r x := by
  refine ⟨nonConfForkRel, 0, ?_, ?_, ?_⟩
  · rw [isStronglyNormalizingAt_iff]
    refine Acc.intro 0 fun y ⟨_, hy⟩ ↦ Acc.intro y fun z ⟨hz, _⟩ ↦ ?_
    rcases hy with rfl | rfl <;> cases hz
  · exact isWeaklyNormalizingAt_iff.mpr
      ⟨1, .single ⟨rfl, .inl rfl⟩, fun z ⟨h1, _⟩ ↦ by cases h1⟩
  · intro hcp
    obtain ⟨d, h1d, h2d⟩ := isConfluentAt_iff.mp (hasCofinalityAt_imp_isConfluentAt hcp) 2 1
      (.single ⟨rfl, .inl rfl⟩) (.single ⟨rfl, .inr rfl⟩)
    have nf1 : Relation.IsNormalForm nonConfForkRel 1 := fun _ ⟨h, _⟩ ↦ by cases h
    have nf2 : Relation.IsNormalForm nonConfForkRel 2 := fun _ ⟨h, _⟩ ↦ by cases h
    have heq : (1 : Fin 3) = 2 :=
      (isNormalForm_reflTransGen_eq nf1 h1d).trans (isNormalForm_reflTransGen_eq nf2 h2d).symm
    cases heq

/-- An element `a` is an `s`-bound if `ReflTransGen r (s i) a` for all `i : ℕ`. -/
def IsSeqBound (r : α → α → Prop) (s : ℕ → α) (a : α) : Prop :=
  ∀ i, Relation.ReflTransGen r (s i) a

/-- Definitional unfolding of `IsSeqBound`. -/
@[constructive_zf]
theorem isSeqBound_def (r : α → α → Prop) (s : ℕ → α) (a : α) :
    IsSeqBound r s a = ∀ i, Relation.ReflTransGen r (s i) a := by
  rw [IsSeqBound]

/-- Characterization of `IsSeqBound`. -/
@[simp, grind =, constructive_zf]
theorem isSeqBound_iff {r : α → α → Prop} {s : ℕ → α} {a : α} :
    IsSeqBound r s a ↔ ∀ i, Relation.ReflTransGen r (s i) a := by
  rw [isSeqBound_def]

/-- A sequence `s : ℕ → α` is bounded if there exists an `s`-bound. -/
def IsBoundedSeq (r : α → α → Prop) (s : ℕ → α) : Prop :=
  ∃ a, IsSeqBound r s a

/-- Definitional unfolding of `IsBoundedSeq`. -/
@[constructive_zf]
theorem isBoundedSeq_def (r : α → α → Prop) (s : ℕ → α) :
    IsBoundedSeq r s = ∃ a, IsSeqBound r s a := by
  rw [IsBoundedSeq]

/-- Characterization of `IsBoundedSeq`. -/
@[simp, grind =, constructive_zf]
theorem isBoundedSeq_iff {r : α → α → Prop} {s : ℕ → α} :
    IsBoundedSeq r s ↔ ∃ a, IsSeqBound r s a := by
  rw [isBoundedSeq_def]

/-- Boundedness property (`BP(R)`, called `Ind` in Terese): every `r`-increasing sequence is
bounded. -/
def HasBoundednessProperty (r : α → α → Prop) : Prop :=
  ∀ s, IsIncreasingSeq r s → IsBoundedSeq r s

/-- Definitional unfolding of `HasBoundednessProperty`. -/
@[constructive_zf]
theorem hasBoundednessProperty_def (r : α → α → Prop) :
    HasBoundednessProperty r = ∀ s, IsIncreasingSeq r s → IsBoundedSeq r s := by
  rw [HasBoundednessProperty]

/-- Characterization of `HasBoundednessProperty`. -/
@[simp, grind =, constructive_zf]
theorem hasBoundednessProperty_iff {r : α → α → Prop} :
    HasBoundednessProperty r ↔ ∀ s, IsIncreasingSeq r s → IsBoundedSeq r s := by
  rw [hasBoundednessProperty_def]

/-- Recurrence property (`RP(R)`): every bounded `r`-increasing sequence `s` has an index `i`
such that `s i →^* x` implies `x →^* s i` for all `x`. -/
def HasRecurrenceProperty (r : α → α → Prop) : Prop :=
  ∀ s, IsIncreasingSeq r s → IsBoundedSeq r s →
    ∃ i, ∀ x, Relation.ReflTransGen r (s i) x → Relation.ReflTransGen r x (s i)

/-- Definitional unfolding of `HasRecurrenceProperty`. -/
@[constructive_zf]
theorem hasRecurrenceProperty_def (r : α → α → Prop) :
    HasRecurrenceProperty r =
      ∀ s, IsIncreasingSeq r s → IsBoundedSeq r s →
        ∃ i, ∀ x, Relation.ReflTransGen r (s i) x → Relation.ReflTransGen r x (s i) := by
  rw [HasRecurrenceProperty]

/-- Characterization of `HasRecurrenceProperty`. -/
@[simp, grind =, constructive_zf]
theorem hasRecurrenceProperty_iff {r : α → α → Prop} :
    HasRecurrenceProperty r ↔
      ∀ s, IsIncreasingSeq r s → IsBoundedSeq r s →
        ∃ i, ∀ x, Relation.ReflTransGen r (s i) x → Relation.ReflTransGen r x (s i) := by
  rw [hasRecurrenceProperty_def]

/-- Weak recurrence property (`RP^-(R)`): for every `r`-increasing sequence `s` with bound `b`,
there exists `i : ℕ` such that `b →^* s i`. -/
def HasWeakRecurrenceProperty (r : α → α → Prop) : Prop :=
  ∀ s b, IsIncreasingSeq r s → IsSeqBound r s b → ∃ i, Relation.ReflTransGen r b (s i)

/-- Definitional unfolding of `HasWeakRecurrenceProperty`. -/
@[constructive_zf]
theorem hasWeakRecurrenceProperty_def (r : α → α → Prop) :
    HasWeakRecurrenceProperty r =
      ∀ s b, IsIncreasingSeq r s → IsSeqBound r s b → ∃ i, Relation.ReflTransGen r b (s i) := by
  rw [HasWeakRecurrenceProperty]

/-- Characterization of `HasWeakRecurrenceProperty`. -/
@[simp, grind =, constructive_zf]
theorem hasWeakRecurrenceProperty_iff {r : α → α → Prop} :
    HasWeakRecurrenceProperty r ↔
      ∀ s b, IsIncreasingSeq r s → IsSeqBound r s b → ∃ i, Relation.ReflTransGen r b (s i) := by
  rw [hasWeakRecurrenceProperty_def]

/-- Increasingness (`Inc(R)`): there exists a strictly increasing size function `f : α → ℕ`. -/
def IsIncreasingRel (r : α → α → Prop) : Prop :=
  ∃ f : α → ℕ, ∀ a b, r a b → f a < f b

/-- Definitional unfolding of `IsIncreasingRel`. -/
@[constructive_zf]
theorem isIncreasingRel_def (r : α → α → Prop) :
    IsIncreasingRel r = ∃ f : α → ℕ, ∀ a b, r a b → f a < f b := by
  rw [IsIncreasingRel]

/-- Characterization of `IsIncreasingRel`. -/
@[simp, grind =, constructive_zf]
theorem isIncreasingRel_iff {r : α → α → Prop} :
    IsIncreasingRel r ↔ ∃ f : α → ℕ, ∀ a b, r a b → f a < f b := by
  rw [isIncreasingRel_def]

@[constructive_zf]
private lemma IsIncreasingRel.le_of_reflTransGen {r : α → α → Prop} {f : α → ℕ}
    (hf : ∀ a b, r a b → f a < f b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    f a ≤ f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | tail _ hbc ih => exact Nat.le_trans ih (Nat.le_of_lt (hf _ _ hbc))

@[constructive_zf]
private lemma IsIncreasingRel.add_le_apply {r : α → α → Prop} {f : α → ℕ}
    (hf : ∀ a b, r a b → f a < f b) {s : ℕ → α} (hs : IsIncreasingSeq r s) :
    ∀ i : ℕ, f (s 0) + i ≤ f (s i)
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (Nat.succ_le_succ (add_le_apply hf hs i)) (hf _ _ (hs i))

/-- Global increasingness `Inc(R)` implies the global recurrence property `RP(R)` (no bounded
increasing sequences exist). -/
@[constructive_zf]
theorem hasRecurrenceProperty_of_isIncreasingRel {r : α → α → Prop}
    (hinc : IsIncreasingRel r) : HasRecurrenceProperty r := by
  rcases hinc with ⟨f, hf⟩
  rintro s hs ⟨b, hb⟩
  have h1 := IsIncreasingRel.add_le_apply hf hs (f b + 1)
  have h2 := IsIncreasingRel.le_of_reflTransGen hf (hb (f b + 1))
  exact False.elim (Nat.not_succ_le_self (f b) (Nat.le_trans (Nat.le_trans
    (Nat.le_add_left (f b + 1) (f (s 0))) h1) h2))

/-- The global recurrence property `RP(R)` is equivalent to weak recurrence `RP^-(R)`. -/
@[constructive_zf]
theorem hasRecurrenceProperty_iff_weak {r : α → α → Prop} :
    HasRecurrenceProperty r ↔ HasWeakRecurrenceProperty r := by
  constructor
  · intro hrp s b hs hb
    obtain ⟨i, hi⟩ := hrp s hs ⟨b, hb⟩
    exact ⟨i, hi b (hb i)⟩
  · intro hrpm s hs ⟨b, hb⟩
    obtain ⟨i, hbi⟩ := hrpm s b hs hb
    refine ⟨i, fun x hix ↦ ?_⟩
    have hxb : IsSeqBound r s x := fun j ↦ ((hb j).trans hbi).trans hix
    obtain ⟨k, hxk⟩ := hrpm s x hs hxb
    exact (hxk.trans (hb k)).trans hbi

/-- Local finite branching (`a ∈ FB`): there is a finite list containing all one-step reducts
of `a`. -/
def IsFinitelyBranchingAt (r : α → α → Prop) (a : α) : Prop :=
  ∃ xs : List α, ∀ b, r a b → b ∈ xs

/-- Definitional unfolding of `IsFinitelyBranchingAt`. -/
@[constructive_zf]
theorem isFinitelyBranchingAt_def (r : α → α → Prop) (a : α) :
    IsFinitelyBranchingAt r a = ∃ xs : List α, ∀ b, r a b → b ∈ xs := by
  rw [IsFinitelyBranchingAt]

/-- Characterization of `IsFinitelyBranchingAt`. -/
@[simp, grind =, constructive_zf]
theorem isFinitelyBranchingAt_iff {r : α → α → Prop} {a : α} :
    IsFinitelyBranchingAt r a ↔ ∃ xs : List α, ∀ b, r a b → b ∈ xs := by
  rw [isFinitelyBranchingAt_def]

/-- Global finite branching (`FB(R)`). -/
def IsFinitelyBranching (r : α → α → Prop) : Prop :=
  ∀ a, IsFinitelyBranchingAt r a

/-- Definitional unfolding of `IsFinitelyBranching`. -/
@[constructive_zf]
theorem isFinitelyBranching_def (r : α → α → Prop) :
    IsFinitelyBranching r = ∀ a, IsFinitelyBranchingAt r a := by
  rw [IsFinitelyBranching]

/-- Characterization of `IsFinitelyBranching`. -/
@[simp, grind =, constructive_zf]
theorem isFinitelyBranching_iff {r : α → α → Prop} :
    IsFinitelyBranching r ↔ ∀ a, IsFinitelyBranchingAt r a := by
  rw [isFinitelyBranching_def]

/-- Classical equivalence between list-based `IsFinitelyBranching r` and PaperLib's
`SetRel.IsImageFinite {(a, b) | r a b}`. -/
theorem isFinitelyBranching_iff_isImageFinite {r : α → α → Prop} :
    IsFinitelyBranching r ↔ SetRel.IsImageFinite {(a, b) : α × α | r a b} := by
  constructor
  · intro hfb a
    obtain ⟨xs, hxs⟩ := hfb a
    refine (xs.finite_toSet).subset fun b hb ↦ hxs b hb
  · intro hfin a
    obtain ⟨l, hl⟩ := (hfin a).exists_finset_coe
    refine ⟨l.toList, fun b hb ↦ ?_⟩
    have hmem : b ∈ (l : Set α) := hl ▸ hb
    exact Finset.mem_toList.mpr hmem

/-- Decidability of strong normalization (`dec(SN)`). -/
def DecSN (r : α → α → Prop) : Prop :=
  ∀ a, IsStronglyNormalizingAt r a ∨ ¬ IsStronglyNormalizingAt r a

/-- Definitional unfolding of `DecSN`. -/
@[constructive_zf]
theorem decSN_def (r : α → α → Prop) :
    DecSN r = ∀ a, IsStronglyNormalizingAt r a ∨ ¬ IsStronglyNormalizingAt r a := by
  rw [DecSN]

/-- Characterization of `DecSN`. -/
@[simp, grind =, constructive_zf]
theorem decSN_iff {r : α → α → Prop} :
    DecSN r ↔ ∀ a, IsStronglyNormalizingAt r a ∨ ¬ IsStronglyNormalizingAt r a := by
  rw [decSN_def]

/-- Decidability of being `r`-minimal (`isMinDec` for `r`, i.e., every `a` either has an
`r`-predecessor or no `r`-predecessor). For a reduction relation `→_R`, `IsPredMinDec (flip R)`
asserts `∀ a, (∃ b, R a b) ∨ IsNormalForm R a`. -/
def IsPredMinDec (r : α → α → Prop) : Prop :=
  ∀ a, (∃ b, r b a) ∨ ∀ b, ¬ r b a

/-- Definitional unfolding of `IsPredMinDec`. -/
@[constructive_zf]
theorem isPredMinDec_def (r : α → α → Prop) :
    IsPredMinDec r = ∀ a, (∃ b, r b a) ∨ ∀ b, ¬ r b a := by
  rw [IsPredMinDec]

/-- Characterization of `IsPredMinDec`. -/
@[simp, grind =, constructive_zf]
theorem isPredMinDec_iff {r : α → α → Prop} :
    IsPredMinDec r ↔ ∀ a, (∃ b, r b a) ∨ ∀ b, ¬ r b a := by
  rw [isPredMinDec_def]

end SequencesAndRecurrence

section MinimalFormFamily

variable {α : Type u}

/-- Minimal form (`a ∈ MF_R`): every multi-step reduct of `a` reduces back to `a`. -/
def IsMinimalForm (r : α → α → Prop) (a : α) : Prop :=
  ∀ b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a

/-- Definitional unfolding of `IsMinimalForm`. -/
@[constructive_zf]
theorem isMinimalForm_def (r : α → α → Prop) (a : α) :
    IsMinimalForm r a = ∀ b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
  rw [IsMinimalForm]

/-- Characterization of `IsMinimalForm`. -/
@[simp, grind =, constructive_zf]
theorem isMinimalForm_iff {r : α → α → Prop} {a : α} :
    IsMinimalForm r a ↔ ∀ b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
  rw [isMinimalForm_def]

/-- Local weak minimalization (`a ∈ WM_R`): `a` reduces in finitely many steps to a minimal form. -/
def IsWeaklyMinimalizing (r : α → α → Prop) (a : α) : Prop :=
  ∃ b, Relation.ReflTransGen r a b ∧ IsMinimalForm r b

/-- Definitional unfolding of `IsWeaklyMinimalizing`. -/
@[constructive_zf]
theorem isWeaklyMinimalizing_def (r : α → α → Prop) (a : α) :
    IsWeaklyMinimalizing r a = ∃ b, Relation.ReflTransGen r a b ∧ IsMinimalForm r b := by
  rw [IsWeaklyMinimalizing]

/-- Characterization of `IsWeaklyMinimalizing`. -/
@[simp, grind =, constructive_zf]
theorem isWeaklyMinimalizing_iff {r : α → α → Prop} {a : α} :
    IsWeaklyMinimalizing r a ↔ ∃ b, Relation.ReflTransGen r a b ∧ IsMinimalForm r b := by
  rw [isWeaklyMinimalizing_def]

/-- Global weak minimalization (`WM(R)`). -/
def IsWeaklyMinimalizingGlobal (r : α → α → Prop) : Prop :=
  ∀ a, IsWeaklyMinimalizing r a

/-- Definitional unfolding of `IsWeaklyMinimalizingGlobal`. -/
@[constructive_zf]
theorem isWeaklyMinimalizingGlobal_def (r : α → α → Prop) :
    IsWeaklyMinimalizingGlobal r = ∀ a, IsWeaklyMinimalizing r a := by
  rw [IsWeaklyMinimalizingGlobal]

/-- Characterization of `IsWeaklyMinimalizingGlobal`. -/
@[simp, grind =, constructive_zf]
theorem isWeaklyMinimalizingGlobal_iff {r : α → α → Prop} :
    IsWeaklyMinimalizingGlobal r ↔ ∀ a, IsWeaklyMinimalizing r a := by
  rw [isWeaklyMinimalizingGlobal_def]

/-- Local strong minimalization (`a ∈ SM_R`), defined inductively: `a ∈ SM_R` if either `a` is
a minimal form, or every one-step reduct of `a` is strongly minimalizing. -/
inductive IsStronglyMinimalizing (r : α → α → Prop) : α → Prop
  /-- Base case: every minimal form is strongly minimalizing. -/
  | minimal {a : α} : IsMinimalForm r a → IsStronglyMinimalizing r a
  /-- Inductive step: if every one-step reduct of `a` is strongly minimalizing, so is `a`. -/
  | step {a : α} : (∀ b, r a b → IsStronglyMinimalizing r b) → IsStronglyMinimalizing r a

/-- Global strong minimalization (`SM(R)`). -/
def IsStronglyMinimalizingGlobal (r : α → α → Prop) : Prop :=
  ∀ a, IsStronglyMinimalizing r a

/-- Definitional unfolding of `IsStronglyMinimalizingGlobal`. -/
@[constructive_zf]
theorem isStronglyMinimalizingGlobal_def (r : α → α → Prop) :
    IsStronglyMinimalizingGlobal r = ∀ a, IsStronglyMinimalizing r a := by
  rw [IsStronglyMinimalizingGlobal]

/-- Characterization of `IsStronglyMinimalizingGlobal`. -/
@[simp, grind =, constructive_zf]
theorem isStronglyMinimalizingGlobal_iff {r : α → α → Prop} :
    IsStronglyMinimalizingGlobal r ↔ ∀ a, IsStronglyMinimalizing r a := by
  rw [isStronglyMinimalizingGlobal_def]

/-- Local sequential strong minimalization (`a ∈ SMseq_R`): every `r`-increasing sequence
starting at `a` eventually reaches a minimal form. -/
def IsSeqStronglyMinimalizing (r : α → α → Prop) (a : α) : Prop :=
  ∀ s : ℕ → α, s 0 = a → IsIncreasingSeq r s → ∃ i, IsMinimalForm r (s i)

/-- Definitional unfolding of `IsSeqStronglyMinimalizing`. -/
@[constructive_zf]
theorem isSeqStronglyMinimalizing_def (r : α → α → Prop) (a : α) :
    IsSeqStronglyMinimalizing r a =
      ∀ s : ℕ → α, s 0 = a → IsIncreasingSeq r s → ∃ i, IsMinimalForm r (s i) := by
  rw [IsSeqStronglyMinimalizing]

/-- Characterization of `IsSeqStronglyMinimalizing`. -/
@[simp, grind =, constructive_zf]
theorem isSeqStronglyMinimalizing_iff {r : α → α → Prop} {a : α} :
    IsSeqStronglyMinimalizing r a ↔
      ∀ s : ℕ → α, s 0 = a → IsIncreasingSeq r s → ∃ i, IsMinimalForm r (s i) := by
  rw [isSeqStronglyMinimalizing_def]

/-- Global sequential strong minimalization (`SMseq(R)`). -/
def IsSeqStronglyMinimalizingGlobal (r : α → α → Prop) : Prop :=
  ∀ a, IsSeqStronglyMinimalizing r a

/-- Definitional unfolding of `IsSeqStronglyMinimalizingGlobal`. -/
@[constructive_zf]
theorem isSeqStronglyMinimalizingGlobal_def (r : α → α → Prop) :
    IsSeqStronglyMinimalizingGlobal r = ∀ a, IsSeqStronglyMinimalizing r a := by
  rw [IsSeqStronglyMinimalizingGlobal]

/-- Characterization of `IsSeqStronglyMinimalizingGlobal`. -/
@[simp, grind =, constructive_zf]
theorem isSeqStronglyMinimalizingGlobal_iff {r : α → α → Prop} :
    IsSeqStronglyMinimalizingGlobal r ↔ ∀ a, IsSeqStronglyMinimalizing r a := by
  rw [isSeqStronglyMinimalizingGlobal_def]

/-- Local minimal form property (`a ∈ MP_R`): if `c ←^*_R a →^*_R b` with `b ∈ MF_R`, then
`c →^*_R b`. -/
def HasMinimalFormPropAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ c b, IsMinimalForm r b → Relation.ReflTransGen r a c →
    Relation.ReflTransGen r a b → Relation.ReflTransGen r c b

/-- Definitional unfolding of `HasMinimalFormPropAt`. -/
@[constructive_zf]
theorem hasMinimalFormPropAt_def (r : α → α → Prop) (a : α) :
    HasMinimalFormPropAt r a =
      ∀ c b, IsMinimalForm r b → Relation.ReflTransGen r a c →
        Relation.ReflTransGen r a b → Relation.ReflTransGen r c b := by
  rw [HasMinimalFormPropAt]

/-- Characterization of `HasMinimalFormPropAt`. -/
@[simp, grind =, constructive_zf]
theorem hasMinimalFormPropAt_iff {r : α → α → Prop} {a : α} :
    HasMinimalFormPropAt r a ↔
      ∀ c b, IsMinimalForm r b → Relation.ReflTransGen r a c →
        Relation.ReflTransGen r a b → Relation.ReflTransGen r c b := by
  rw [hasMinimalFormPropAt_def]

/-- Global minimal form property (`MP(R)`). -/
def HasMinimalFormProp (r : α → α → Prop) : Prop :=
  ∀ a, HasMinimalFormPropAt r a

/-- Definitional unfolding of `HasMinimalFormProp`. -/
@[constructive_zf]
theorem hasMinimalFormProp_def (r : α → α → Prop) :
    HasMinimalFormProp r = ∀ a, HasMinimalFormPropAt r a := by
  rw [HasMinimalFormProp]

/-- Characterization of `HasMinimalFormProp`. -/
@[simp, grind =, constructive_zf]
theorem hasMinimalFormProp_iff {r : α → α → Prop} :
    HasMinimalFormProp r ↔ ∀ a, HasMinimalFormPropAt r a := by
  rw [hasMinimalFormProp_def]

end MinimalFormFamily

/-- Constructive non-vacuity witness on the `Fin 3` fork (`0 → 1`, `0 → 2`) for
`IsIncreasingRel`, `HasRecurrenceProperty`, `HasWeakRecurrenceProperty`, `HasBoundednessProperty`,
and `DecSN`. -/
@[constructive_zf] theorem fin3Fork_sequence_witnesses :
    let r : Fin 3 → Fin 3 → Prop := fun x y ↦ x = 0 ∧ (y = 1 ∨ y = 2)
    IsIncreasingRel r ∧ HasRecurrenceProperty r ∧ HasWeakRecurrenceProperty r ∧
      HasBoundednessProperty r ∧ DecSN r := by
  intro r
  have hinc : IsIncreasingRel r :=
    ⟨fun x ↦ if x = 0 then 0 else 1, fun a b ⟨ha, hb⟩ ↦ by
      subst ha; rcases hb with rfl | rfl <;> decide⟩
  have hrp : HasRecurrenceProperty r := hasRecurrenceProperty_of_isIncreasingRel hinc
  have hwrp : HasWeakRecurrenceProperty r := hasRecurrenceProperty_iff_weak.mp hrp
  have hbp : HasBoundednessProperty r := by
    rw [hasBoundednessProperty_iff]
    intro s hs
    obtain ⟨_, hs1⟩ := isIncreasingSeq_iff.mp hs 0
    obtain ⟨hs1', _⟩ := isIncreasingSeq_iff.mp hs 1
    rw [hs1'] at hs1
    rcases hs1 with h | h <;> cases h
  have hdec : DecSN r := by
    rw [decSN_iff]
    intro x
    refine Or.inl (isStronglyNormalizingAt_iff.mpr ?_)
    have hacc1 : ∀ z : Fin 3, z ≠ 0 → Acc (flip r) z := fun z hz ↦
      Acc.intro z fun w ⟨hw0, _⟩ ↦ False.elim (hz hw0)
    have hacc0 : Acc (flip r) 0 :=
      Acc.intro 0 fun z ⟨_, hz⟩ ↦ hacc1 z (by rcases hz with rfl | rfl <;> decide)
    exact if hx : x = 0 then hx ▸ hacc0 else hacc1 x hx
  exact ⟨hinc, hrp, hwrp, hbp, hdec⟩

end Papers.arxiv_2603_10936
