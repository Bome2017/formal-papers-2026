module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley, "Repetition in Permutation
   Wordle", arXiv:2601.05971, https://arxiv.org/abs/2601.05971, DOI:
   https://doi.org/10.47443/dml.2026.112. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.Fin

/-!
# Definitions for Repetition in Permutation Wordle

This module sets up the core definitions and foundational lemmas for *Repetition in Permutation
Wordle* (arXiv:2601.05971):

* `finRotate_two`, `finRotate_mem_derangements`, `finRotate_inv_mem_derangements`,
  `revPerm_mul_finRotate_mul_revPerm`: derangement and reversal conjugation properties of
  `finRotate`.
* `Strategy`: a family of components on `Fin k` for `k ≤ n`, required to be derangements for
  `2 ≤ k`.
* `csRight`, `csLeft`, `IsRightInductive`, `IsLeftInductive`, `csL`, `csR`, `Strategy.prefix`,
  and `Strategy.revConj`: cyclic-shift strategies, inductive strategies, truncation, and
  reversal conjugation.
* `correctPositions`, `incorrectPositions`, `subsetPermLift`, `nextInFinset`, `prevInFinset`,
  `stepPerm`, `stepGuess`, `guessSeq`, `IsOffending`, and `EntersInfiniteLoop`: game state,
  guess progression, and repetition of incorrect entries.
* `disp` and `leftDisp`: right and left displacement vectors of permutations on `Fin n`.
-/

@[expose] public section

namespace Papers.arxiv_2601_05971

open Equiv Equiv.Perm Finset

section AuxiliaryPerm

/-- On `Fin 2`, `finRotate 2` equals `Equiv.swap 0 1`. -/
theorem finRotate_two : finRotate 2 = Equiv.swap (0 : Fin 2) 1 := by
  apply Equiv.Perm.ext; intro i; fin_cases i <;> decide

/-- For `2 ≤ k`, the cyclic shift `finRotate k` is a derangement of `Fin k`. -/
theorem finRotate_mem_derangements {k : ℕ} (hk : 2 ≤ k) : finRotate k ∈ derangements (Fin k) := by
  intro i hi
  have : NeZero k := ⟨by omega⟩
  rw [finRotate_apply] at hi
  have h1 : (1 : Fin k) = 0 := add_left_cancel (a := i) (by simpa [add_comm] using hi)
  have hval := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- For `2 ≤ k`, `(finRotate k)⁻¹` is a derangement of `Fin k`. -/
theorem finRotate_inv_mem_derangements {k : ℕ} (hk : 2 ≤ k) :
    (finRotate k)⁻¹ ∈ derangements (Fin k) :=
  fun x hx ↦ finRotate_mem_derangements hk x (Equiv.Perm.inv_eq_iff_eq.mp hx).symm

/-- Conjugating `finRotate k` by `Fin.revPerm` yields `(finRotate k)⁻¹`. -/
theorem revPerm_mul_finRotate_mul_revPerm (k : ℕ) :
    Fin.revPerm * finRotate k * Fin.revPerm = (finRotate k)⁻¹ := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    apply Equiv.Perm.ext; intro i
    simp only [Perm.mul_apply, Fin.revPerm_apply, finRotate_apply, Perm.inv_def,
      finRotate_symm_apply, Fin.rev_add, Fin.rev_rev]

/-- Conjugating `(finRotate k)⁻¹` by `Fin.revPerm` yields `finRotate k`. -/
theorem revPerm_mul_finRotate_inv_mul_revPerm (k : ℕ) :
    Fin.revPerm * (finRotate k)⁻¹ * Fin.revPerm = finRotate k := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin k)) * Fin.revPerm = 1 := by
    apply Equiv.Perm.ext; intro x; simp
  rw [← revPerm_mul_finRotate_mul_revPerm]
  simp only [mul_assoc, hrr, mul_one]
  rw [← mul_assoc, hrr, one_mul]

end AuxiliaryPerm

section Strategies

/-- A Permutation Wordle strategy of length `n`, assigning a permutation of `Fin k` to each
subproblem size `k ≤ n`, with every component of size `k ≥ 2` being a derangement. -/
@[ext]
structure Strategy (n : ℕ) where
  /-- The component permutation used when `k ≤ n` positions are incorrect. -/
  component : (k : ℕ) → k ≤ n → Equiv.Perm (Fin k)
  /-- Every strategy component of length at least `2` is a derangement. -/
  component_mem_derangements :
    ∀ k, 2 ≤ k → (hk : k ≤ n) → component k hk ∈ derangements (Fin k)

@[simp]
theorem Strategy.component_zero {n : ℕ} (S : Strategy n) (h : 0 ≤ n) : S.component 0 h = 1 :=
  Subsingleton.elim _ _

@[simp]
theorem Strategy.component_one {n : ℕ} (S : Strategy n) (h : 1 ≤ n) : S.component 1 h = 1 :=
  Subsingleton.elim _ _

/-- For `2 ≤ n`, the length-`2` component of any strategy is `Equiv.swap 0 1`. -/
theorem Strategy.component_two {n : ℕ} (S : Strategy n) (h : 2 ≤ n) :
    S.component 2 h = Equiv.swap 0 1 := by
  have hder := S.component_mem_derangements 2 le_rfl h
  have h0 : S.component 2 h 0 = 1 := Fin.ext <| by
    have hne : (S.component 2 h 0).val ≠ 0 := fun hv ↦ hder 0 (Fin.ext hv)
    have hlt := (S.component 2 h 0).isLt; omega
  have h1 : S.component 2 h 1 = 0 := Fin.ext <| by
    have hne : (S.component 2 h 1).val ≠ 1 := fun hv ↦ hder 1 (Fin.ext hv)
    have hlt := (S.component 2 h 1).isLt; omega
  apply Equiv.Perm.ext; intro x; fin_cases x <;> simp [h0, h1]

/-- For `2 ≤ n`, the length-`2` component of any strategy equals `finRotate 2`. -/
theorem Strategy.component_two_eq_finRotate {n : ℕ} (S : Strategy n) (h : 2 ≤ n) :
    S.component 2 h = finRotate 2 := by rw [S.component_two h, finRotate_two]

/-- Two strategies of length `n` are equal if their components agree for all `2 ≤ k ≤ n`. -/
theorem Strategy.ext_ge_two {n : ℕ} {S₁ S₂ : Strategy n}
    (h : ∀ k, 2 ≤ k → (hk : k ≤ n) → S₁.component k hk = S₂.component k hk) : S₁ = S₂ := by
  apply Strategy.ext; funext k hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact Subsingleton.elim _ _
  · exact h k hk2 hk

/-- Two strategies of length `n` are equal iff their components agree for `2 ≤ k ≤ n`. -/
theorem Strategy.ext_ge_two_iff {n : ℕ} {S₁ S₂ : Strategy n} :
    S₁ = S₂ ↔ ∀ k, 2 ≤ k → (hk : k ≤ n) → S₁.component k hk = S₂.component k hk :=
  ⟨fun h k _ hk ↦ by rw [h], Strategy.ext_ge_two⟩

/-- Casting a strategy component along an equality of sizes via `Fin.castOrderIso`. -/
theorem Strategy.component_cast {n k m : ℕ} (S : Strategy n) (hk : k ≤ n) (hm : m ≤ n)
    (hkm : k = m) :
    Equiv.permCongr (Fin.castOrderIso hkm).toEquiv (S.component k hk) = S.component m hm := by
  subst hkm; apply Equiv.Perm.ext; intro x; rfl

/-- The rightward cyclic-shift strategy of length `n`, with `k`-th component `finRotate k`. -/
def csRight (n : ℕ) : Strategy n where
  component k _ := finRotate k
  component_mem_derangements _ hk _ := finRotate_mem_derangements hk

@[simp]
theorem csRight_component (n k : ℕ) (hk : k ≤ n) : (csRight n).component k hk = finRotate k := rfl

/-- The leftward cyclic-shift strategy of length `n`, with `k`-th component `(finRotate k)⁻¹`. -/
def csLeft (n : ℕ) : Strategy n where
  component k _ := (finRotate k)⁻¹
  component_mem_derangements _ hk _ := finRotate_inv_mem_derangements hk

@[simp]
theorem csLeft_component (n k : ℕ) (hk : k ≤ n) : (csLeft n).component k hk = (finRotate k)⁻¹ := rfl

/-- A strategy is right-inductive if every component of size `k < n` is `finRotate k`. -/
def IsRightInductive {n : ℕ} (S : Strategy n) : Prop :=
  ∀ k (hk : k < n), S.component k hk.le = finRotate k

/-- Definitional characterization of `IsRightInductive`. -/
theorem isRightInductive_def {n : ℕ} (S : Strategy n) :
    IsRightInductive S ↔ ∀ k (hk : k < n), S.component k hk.le = finRotate k := Iff.rfl

/-- Equivalence characterizing `IsRightInductive` on components of size `2 ≤ k < n`. -/
theorem isRightInductive_iff {n : ℕ} (S : Strategy n) :
    IsRightInductive S ↔ ∀ k, 2 ≤ k → (hk : k < n) → S.component k hk.le = finRotate k := by
  refine ⟨fun h k _ hk ↦ h k hk, fun h k hk ↦ ?_⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact Subsingleton.elim _ _
  · exact h k hk2 hk

/-- The rightward cyclic-shift strategy `csRight n` is right-inductive. -/
theorem csRight_isRightInductive (n : ℕ) : IsRightInductive (csRight n) := fun _ _ ↦ rfl

/-- A strategy is left-inductive if every component of size `k < n` is `(finRotate k)⁻¹`. -/
def IsLeftInductive {n : ℕ} (S : Strategy n) : Prop :=
  ∀ k (hk : k < n), S.component k hk.le = (finRotate k)⁻¹

/-- Definitional characterization of `IsLeftInductive`. -/
theorem isLeftInductive_def {n : ℕ} (S : Strategy n) :
    IsLeftInductive S ↔ ∀ k (hk : k < n), S.component k hk.le = (finRotate k)⁻¹ := Iff.rfl

/-- Equivalence characterizing `IsLeftInductive` on components of size `2 ≤ k < n`. -/
theorem isLeftInductive_iff {n : ℕ} (S : Strategy n) :
    IsLeftInductive S ↔ ∀ k, 2 ≤ k → (hk : k < n) → S.component k hk.le = (finRotate k)⁻¹ := by
  refine ⟨fun h k _ hk ↦ h k hk, fun h k hk ↦ ?_⟩
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact Subsingleton.elim _ _
  · exact h k hk2 hk

/-- The leftward cyclic-shift strategy `csLeft n` is left-inductive. -/
theorem csLeft_isLeftInductive (n : ℕ) : IsLeftInductive (csLeft n) := fun _ _ ↦ rfl

/-- The right-inductive strategy `CSL` whose top component of size `n` shifts leftward. -/
def csL (n : ℕ) : Strategy n where
  component k _ := if k = n then (finRotate k)⁻¹ else finRotate k
  component_mem_derangements k hk _ := by
    split_ifs <;> [exact finRotate_inv_mem_derangements hk; exact finRotate_mem_derangements hk]

/-- Formula for the `k`-th component of `csL n`. -/
theorem csL_component (n k : ℕ) (hk : k ≤ n) :
    (csL n).component k hk = if k = n then (finRotate k)⁻¹ else finRotate k := rfl

@[simp]
theorem csL_component_top (n : ℕ) : (csL n).component n le_rfl = (finRotate n)⁻¹ := by
  simp [csL_component]

/-- For `k < n`, the `k`-th component of `csL n` is `finRotate k`. -/
theorem csL_component_of_lt {n k : ℕ} (hk : k < n) :
    (csL n).component k hk.le = finRotate k := by simp [csL_component, hk.ne]

/-- `csL n` is a right-inductive strategy. -/
theorem csL_isRightInductive (n : ℕ) : IsRightInductive (csL n) := fun _ hk ↦ csL_component_of_lt hk

/-- The left-inductive strategy `CSR` whose top component of size `n` shifts rightward. -/
def csR (n : ℕ) : Strategy n where
  component k _ := if k = n then finRotate k else (finRotate k)⁻¹
  component_mem_derangements k hk _ := by
    split_ifs <;> [exact finRotate_mem_derangements hk; exact finRotate_inv_mem_derangements hk]

/-- Formula for the `k`-th component of `csR n`. -/
theorem csR_component (n k : ℕ) (hk : k ≤ n) :
    (csR n).component k hk = if k = n then finRotate k else (finRotate k)⁻¹ := rfl

@[simp]
theorem csR_component_top (n : ℕ) : (csR n).component n le_rfl = finRotate n := by
  simp [csR_component]

/-- For `k < n`, the `k`-th component of `csR n` is `(finRotate k)⁻¹`. -/
theorem csR_component_of_lt {n k : ℕ} (hk : k < n) :
    (csR n).component k hk.le = (finRotate k)⁻¹ := by simp [csR_component, hk.ne]

/-- `csR n` is a left-inductive strategy. -/
theorem csR_isLeftInductive (n : ℕ) : IsLeftInductive (csR n) := fun _ hk ↦ csR_component_of_lt hk

/-- Restriction of a strategy of length `n` to a prefix strategy of length `m ≤ n`. -/
def Strategy.prefix {n : ℕ} (S : Strategy n) {m : ℕ} (hm : m ≤ n) : Strategy m where
  component k hk := S.component k (hk.trans hm)
  component_mem_derangements k hk2 hk := S.component_mem_derangements k hk2 (hk.trans hm)

@[simp]
theorem Strategy.prefix_component {n m : ℕ} (S : Strategy n) (hm : m ≤ n) (k : ℕ) (hk : k ≤ m) :
    (S.prefix hm).component k hk = S.component k (hk.trans hm) := rfl

/-- Conjugation of every component of a strategy by order reversal `Fin.revPerm`. -/
def Strategy.revConj {n : ℕ} (S : Strategy n) : Strategy n where
  component k hk := Fin.revPerm * S.component k hk * Fin.revPerm
  component_mem_derangements k hk2 hk x hx :=
    S.component_mem_derangements k hk2 hk x.rev <| Fin.rev_injective <| by
      simpa [Perm.mul_apply, Fin.revPerm_apply] using hx.trans (Fin.rev_rev x).symm

@[simp]
theorem Strategy.revConj_component {n : ℕ} (S : Strategy n) (k : ℕ) (hk : k ≤ n) :
    S.revConj.component k hk = Fin.revPerm * S.component k hk * Fin.revPerm := rfl

@[simp]
theorem Strategy.revConj_revConj {n : ℕ} (S : Strategy n) : S.revConj.revConj = S := by
  apply Strategy.ext; funext k hk; apply Equiv.Perm.ext; intro x; simp [mul_assoc]

@[simp]
theorem Strategy.revConj_csRight (n : ℕ) : (csRight n).revConj = csLeft n := by
  apply Strategy.ext; funext k hk; simp [revPerm_mul_finRotate_mul_revPerm]

@[simp]
theorem Strategy.revConj_csLeft (n : ℕ) : (csLeft n).revConj = csRight n := by
  apply Strategy.ext; funext k hk; simp [revPerm_mul_finRotate_inv_mul_revPerm]

@[simp]
theorem Strategy.revConj_csL (n : ℕ) : (csL n).revConj = csR n := by
  apply Strategy.ext; funext k hk; simp only [revConj_component, csL_component, csR_component]
  split_ifs
  · exact revPerm_mul_finRotate_inv_mul_revPerm k
  · exact revPerm_mul_finRotate_mul_revPerm k

@[simp]
theorem Strategy.revConj_csR (n : ℕ) : (csR n).revConj = csL n := by
  rw [← Strategy.revConj_csL, Strategy.revConj_revConj]

@[simp]
theorem Strategy.revConj_prefix {n m : ℕ} (S : Strategy n) (hm : m ≤ n) :
    (S.prefix hm).revConj = S.revConj.prefix hm := by apply Strategy.ext; funext k hk; rfl

@[simp]
theorem Strategy.revConj_isRightInductive_iff {n : ℕ} (S : Strategy n) :
    IsRightInductive S.revConj ↔ IsLeftInductive S := by
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk' := h k hk
    rw [Strategy.revConj_component] at hk'
    calc S.component k hk.le
        = Fin.revPerm * (Fin.revPerm * S.component k hk.le * Fin.revPerm) * Fin.revPerm := by
          apply Equiv.Perm.ext; intro x; simp
      _ = (finRotate k)⁻¹ := by rw [hk', revPerm_mul_finRotate_mul_revPerm]
  · rw [Strategy.revConj_component, h k hk, revPerm_mul_finRotate_inv_mul_revPerm]

@[simp]
theorem Strategy.revConj_isLeftInductive_iff {n : ℕ} (S : Strategy n) :
    IsLeftInductive S.revConj ↔ IsRightInductive S := by
  have h := Strategy.revConj_isRightInductive_iff S.revConj
  rw [Strategy.revConj_revConj] at h; exact h.symm

end Strategies

section GameState

/-- The finset of positions where guess `γ` agrees with secret permutation `ω`. -/
def correctPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ γ i = ω i

/-- The finset of positions where guess `γ` differs from secret permutation `ω`. -/
def incorrectPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ γ i ≠ ω i

@[simp]
theorem mem_correctPositions {n : ℕ} {γ ω : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ correctPositions γ ω ↔ γ i = ω i := by simp [correctPositions]

@[simp]
theorem mem_incorrectPositions {n : ℕ} {γ ω : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ incorrectPositions γ ω ↔ γ i ≠ ω i := by simp [incorrectPositions]

/-- `correctPositions` is symmetric in `γ` and `ω`. -/
theorem correctPositions_comm {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    correctPositions γ ω = correctPositions ω γ := by ext i; simp [eq_comm]

/-- `incorrectPositions` is symmetric in `γ` and `ω`. -/
theorem incorrectPositions_comm {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    incorrectPositions γ ω = incorrectPositions ω γ := by ext i; simp [ne_comm]

@[simp]
theorem correctPositions_self {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    correctPositions ω ω = Finset.univ := by ext i; simp

@[simp]
theorem incorrectPositions_self {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    incorrectPositions ω ω = ∅ := by ext i; simp

@[simp]
theorem compl_correctPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    (correctPositions γ ω)ᶜ = incorrectPositions γ ω := by ext i; simp

@[simp]
theorem compl_incorrectPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    (incorrectPositions γ ω)ᶜ = correctPositions γ ω := by ext i; simp

/-- `correctPositions γ ω` and `incorrectPositions γ ω` are disjoint. -/
theorem disjoint_correctPositions_incorrectPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    Disjoint (correctPositions γ ω) (incorrectPositions γ ω) :=
  compl_correctPositions γ ω ▸ disjoint_compl_right

/-- `correctPositions γ ω` and `incorrectPositions γ ω` partition `Fin n`. -/
theorem correctPositions_union_incorrectPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    correctPositions γ ω ∪ incorrectPositions γ ω = Finset.univ :=
  compl_correctPositions γ ω ▸ union_compl (correctPositions γ ω)

/-- The counts of correct and incorrect positions sum to `n`. -/
theorem card_correctPositions_add_card_incorrectPositions {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    (correctPositions γ ω).card + (incorrectPositions γ ω).card = n := by
  rw [← compl_correctPositions, card_add_card_compl, Fintype.card_fin]

@[simp]
theorem incorrectPositions_eq_empty_iff {n : ℕ} {γ ω : Equiv.Perm (Fin n)} :
    incorrectPositions γ ω = ∅ ↔ γ = ω := by simp [Finset.ext_iff, Equiv.Perm.ext_iff]

@[simp]
theorem correctPositions_eq_univ_iff {n : ℕ} {γ ω : Equiv.Perm (Fin n)} :
    correctPositions γ ω = Finset.univ ↔ γ = ω := by simp [Finset.ext_iff, Equiv.Perm.ext_iff]

/-- Every position of the identity guess `1` is incorrect iff `ω` is a derangement. -/
theorem incorrectPositions_one_eq_univ_iff {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    incorrectPositions (1 : Equiv.Perm (Fin n)) ω = Finset.univ ↔ ω ∈ derangements (Fin n) := by
  simp [Finset.ext_iff, derangements, ne_comm]

/-- `incorrectPositions γ ω` equals the support of `γ⁻¹ * ω`. -/
theorem incorrectPositions_eq_support {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    incorrectPositions γ ω = (γ⁻¹ * ω).support := by
  apply Finset.ext; intro i; simp [Perm.mul_apply, Equiv.eq_symm_apply, eq_comm]

/-- Two permutations on `Fin n` cannot differ at exactly one position. -/
theorem card_incorrectPositions_ne_one {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    (incorrectPositions γ ω).card ≠ 1 :=
  incorrectPositions_eq_support γ ω ▸ Equiv.Perm.card_support_ne_one _

/-- The number of incorrect positions is at most `n`. -/
theorem card_incorrectPositions_le {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    (incorrectPositions γ ω).card ≤ n := by simpa using (incorrectPositions γ ω).card_le_univ

/-- Reversal conjugation maps `correctPositions` by `Fin.rev`. -/
theorem correctPositions_revConj {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    correctPositions (Fin.revPerm * γ * Fin.revPerm) (Fin.revPerm * ω * Fin.revPerm) =
      (correctPositions γ ω).image Fin.rev := by
  apply Finset.ext; intro i
  simp only [mem_correctPositions, Perm.mul_apply, Fin.revPerm_apply, Fin.rev_inj, mem_image]
  exact ⟨fun h ↦ ⟨Fin.rev i, h, Fin.rev_rev i⟩, fun ⟨j, hj, hji⟩ ↦ hji ▸ by simpa using hj⟩

/-- Reversal conjugation maps `incorrectPositions` by `Fin.rev`. -/
theorem incorrectPositions_revConj {n : ℕ} (γ ω : Equiv.Perm (Fin n)) :
    incorrectPositions (Fin.revPerm * γ * Fin.revPerm) (Fin.revPerm * ω * Fin.revPerm) =
      (incorrectPositions γ ω).image Fin.rev := by
  apply Finset.ext; intro i
  simp only [mem_incorrectPositions, Perm.mul_apply, Fin.revPerm_apply, ne_eq, Fin.rev_inj,
    mem_image]
  exact ⟨fun h ↦ ⟨Fin.rev i, h, Fin.rev_rev i⟩, fun ⟨j, hj, hji⟩ ↦ hji ▸ by simpa using hj⟩

end GameState

section SubsetPermLift

/-- Lift a permutation `σ` on `Fin s.card` to a permutation on `Fin n` acting on the ordered
elements of `s` and fixing all elements outside `s`. -/
def subsetPermLift {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card)) :
    Equiv.Perm (Fin n) :=
  σ.extendDomain (s.orderIsoOfFin rfl).toEquiv

/-- `subsetPermLift s σ` fixes every element outside `s`. -/
theorem subsetPermLift_apply_notMem {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card))
    {i : Fin n} (hi : i ∉ s) : subsetPermLift s σ i = i :=
  Equiv.Perm.extendDomain_apply_not_subtype σ (s.orderIsoOfFin rfl).toEquiv hi

/-- Action of `subsetPermLift s σ` on the `j`-th element of `s` in increasing order. -/
theorem subsetPermLift_apply_orderIso {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card))
    (j : Fin s.card) :
    subsetPermLift s σ (s.orderIsoOfFin rfl j).1 = (s.orderIsoOfFin rfl (σ j)).1 :=
  Equiv.Perm.extendDomain_apply_image σ (s.orderIsoOfFin rfl).toEquiv j

/-- Action of `subsetPermLift s σ` on an element `x ∈ s`. -/
theorem subsetPermLift_apply_mem {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card))
    {x : Fin n} (hx : x ∈ s) :
    subsetPermLift s σ x = (s.orderIsoOfFin rfl (σ ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩))).1 :=
  Equiv.Perm.extendDomain_apply_subtype σ (s.orderIsoOfFin rfl).toEquiv hx

@[simp]
theorem subsetPermLift_mem_iff {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card))
    (x : Fin n) : subsetPermLift s σ x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · simp [subsetPermLift_apply_mem s σ hx, hx]
  · simp [subsetPermLift_apply_notMem s σ hx, hx]

@[simp]
theorem subsetPermLift_one {n : ℕ} (s : Finset (Fin n)) :
    subsetPermLift s (1 : Equiv.Perm (Fin s.card)) = 1 := Equiv.Perm.extendDomain_one _

/-- `subsetPermLift s` is multiplicative in `σ`. -/
theorem subsetPermLift_mul {n : ℕ} (s : Finset (Fin n)) (σ₁ σ₂ : Equiv.Perm (Fin s.card)) :
    subsetPermLift s (σ₁ * σ₂) = subsetPermLift s σ₁ * subsetPermLift s σ₂ :=
  (Equiv.Perm.extendDomain_mul _ _ _).symm

@[simp]
theorem subsetPermLift_inv {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card)) :
    (subsetPermLift s σ)⁻¹ = subsetPermLift s σ⁻¹ := Equiv.Perm.extendDomain_inv _ _

private theorem orderIsoOfFin_univ_coe {n : ℕ}
    (hcard : (Finset.univ : Finset (Fin n)).card = n)
    (j : Fin (Finset.univ : Finset (Fin n)).card) :
    ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl j).1 = j.cast hcard := by
  have hemb :
      (Fin.castOrderIso hcard).toOrderEmbedding =
        (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique' (f := (Fin.castOrderIso hcard).toOrderEmbedding) rfl
      fun _ ↦ Finset.mem_univ _
  rw [Finset.coe_orderIsoOfFin_apply, ← hemb]; rfl

/-- Lifting a permutation from `Finset.univ` is conjugation by `Fin.castOrderIso`. -/
theorem subsetPermLift_univ {n : ℕ} (σ : Equiv.Perm (Fin (Finset.univ : Finset (Fin n)).card)) :
    subsetPermLift Finset.univ σ =
      Equiv.permCongr
        (Fin.castOrderIso (Finset.card_univ.trans (Fintype.card_fin n))).toEquiv σ := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n :=
    Finset.card_univ.trans (Fintype.card_fin n)
  apply Equiv.Perm.ext; intro i
  have hi := subsetPermLift_apply_orderIso (Finset.univ : Finset (Fin n)) σ (i.cast hcard.symm)
  rwa [orderIsoOfFin_univ_coe hcard, orderIsoOfFin_univ_coe hcard, Fin.cast_cast,
    Fin.cast_refl] at hi

/-- Pointwise evaluation of `subsetPermLift Finset.univ σ`. -/
theorem subsetPermLift_univ_apply {n : ℕ}
    (σ : Equiv.Perm (Fin (Finset.univ : Finset (Fin n)).card))
    (hcard : (Finset.univ : Finset (Fin n)).card = n) (i : Fin n) :
    subsetPermLift Finset.univ σ i = (σ (i.cast hcard.symm)).cast hcard := by
  rw [subsetPermLift_univ]; rfl

private theorem orderEmbOfFin_image_rev {n : ℕ} (s : Finset (Fin n))
    (hcard : (s.image Fin.rev).card = s.card) (j : Fin (s.image Fin.rev).card) :
    (s.image Fin.rev).orderEmbOfFin rfl j = (s.orderEmbOfFin rfl (j.rev.cast hcard)).rev := by
  let f : Fin (s.image Fin.rev).card → Fin n :=
    fun k ↦ (s.orderEmbOfFin rfl (k.rev.cast hcard)).rev
  refine congrFun (Finset.orderEmbOfFin_unique (f := f) rfl
    (fun k ↦ Finset.mem_image_of_mem Fin.rev (s.orderEmbOfFin_mem rfl _)) fun a b hab ↦ ?_).symm j
  rw [Fin.rev_lt_rev]
  exact (s.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp (Fin.rev_lt_rev.mpr hab)))

/-- Reversal conjugation of `subsetPermLift s σ` is `subsetPermLift` on `s.image Fin.rev`. -/
theorem subsetPermLift_revConj {n : ℕ} (s : Finset (Fin n)) (σ : Equiv.Perm (Fin s.card)) :
    Fin.revPerm * subsetPermLift s σ * Fin.revPerm =
      subsetPermLift (s.image Fin.rev)
        ((Fin.castOrderIso
          (Finset.card_image_of_injective s Fin.rev_injective).symm).toEquiv.permCongr
            (Fin.revPerm * σ * Fin.revPerm)) := by
  have hcard : (s.image Fin.rev).card = s.card := Finset.card_image_of_injective s Fin.rev_injective
  let τ := (Fin.castOrderIso hcard.symm).toEquiv.permCongr (Fin.revPerm * σ * Fin.revPerm)
  apply Equiv.Perm.ext; intro x
  by_cases hx : x ∈ s.image Fin.rev
  · let j : Fin (s.image Fin.rev).card := ((s.image Fin.rev).orderIsoOfFin rfl).symm ⟨x, hx⟩
    have hjx : x = ((s.image Fin.rev).orderIsoOfFin rfl j).1 := by simp [j]
    rw [hjx, subsetPermLift_apply_orderIso]
    simp only [Perm.mul_apply, Fin.revPerm_apply, Finset.coe_orderIsoOfFin_apply]
    rw [orderEmbOfFin_image_rev s hcard j, orderEmbOfFin_image_rev s hcard (τ j), Fin.rev_rev]
    simp only [← Finset.coe_orderIsoOfFin_apply]
    rw [subsetPermLift_apply_orderIso, Fin.rev_inj]
    apply congrArg (fun k ↦ (s.orderIsoOfFin rfl k).1)
    have hτ : τ j = ((σ (j.rev.cast hcard)).rev).cast hcard.symm := by
      simp [τ, Equiv.permCongr_apply, Fin.cast_rev]
    rw [hτ, ← Fin.cast_rev _ hcard.symm, Fin.rev_rev, Fin.cast_cast, Fin.cast_refl, Fin.cast_rev]
    rfl
  · have hrx : Fin.rev x ∉ s := fun h ↦ hx (Fin.rev_rev x ▸ Finset.mem_image_of_mem Fin.rev h)
    rw [subsetPermLift_apply_notMem _ _ hx]; simp [subsetPermLift_apply_notMem s σ hrx]

/-- The next element of a nonempty finset `s : Finset (Fin n)` after `x` in cyclic order. -/
def nextInFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (x : Fin n) : Fin n :=
  if h : (s.filter (x < ·)).Nonempty then (s.filter (x < ·)).min' h else s.min' hs

/-- The previous element of a nonempty finset `s : Finset (Fin n)` before `x` in cyclic order. -/
def prevInFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (x : Fin n) : Fin n :=
  if h : (s.filter (· < x)).Nonempty then (s.filter (· < x)).max' h else s.max' hs

/-- `nextInFinset s hs x` belongs to `s`. -/
theorem nextInFinset_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (x : Fin n) :
    nextInFinset s hs x ∈ s := by
  unfold nextInFinset; split_ifs with h
  · exact (Finset.mem_filter.mp ((s.filter (x < ·)).min'_mem h)).1
  · exact s.min'_mem hs

/-- `prevInFinset s hs x` belongs to `s`. -/
theorem prevInFinset_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (x : Fin n) :
    prevInFinset s hs x ∈ s := by
  unfold prevInFinset; split_ifs with h
  · exact (Finset.mem_filter.mp ((s.filter (· < x)).max'_mem h)).1
  · exact s.max'_mem hs

private theorem prevInFinset_eq_rev_nextInFinset {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (x : Fin n) :
    prevInFinset s hs x = (nextInFinset (s.image Fin.rev) (hs.image Fin.rev) x.rev).rev := by
  unfold prevInFinset nextInFinset
  have hiff : (s.filter (· < x)).Nonempty ↔ ((s.image Fin.rev).filter (x.rev < ·)).Nonempty :=
    ⟨fun ⟨y, hy⟩ ↦ let h := Finset.mem_filter.mp hy; ⟨y.rev, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ h.1, Fin.rev_lt_rev.mpr h.2⟩⟩,
     fun ⟨z, hz⟩ ↦ by obtain ⟨⟨y, hys, rfl⟩, hzx⟩ := by simpa using hz
                      exact ⟨y, Finset.mem_filter.mpr ⟨hys, Fin.rev_lt_rev.mp hzx⟩⟩⟩
  by_cases h : (s.filter (· < x)).Nonempty
  · rw [dite_eq_left h, dite_eq_left (hiff.mp h), ← Fin.rev_inj, Fin.rev_rev]
    refine le_antisymm (Finset.le_min' _ _ _ fun z hz ↦ ?_) (Finset.min'_le _ _ ?_)
    · obtain ⟨⟨y, hys, rfl⟩, hzx⟩ := by simpa using hz
      have hlt : y < x := Fin.rev_lt_rev.mp hzx
      exact Fin.rev_le_rev.mpr
        (Finset.le_max' (s.filter (· < x)) y (Finset.mem_filter.mpr ⟨hys, hlt⟩))
    · have hm := Finset.mem_filter.mp ((s.filter (· < x)).max'_mem h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, Fin.rev_lt_rev.mpr hm.2⟩
  · rw [dite_eq_right h, dite_eq_right (mt hiff.mpr h), ← Fin.rev_inj, Fin.rev_rev]
    refine le_antisymm (Finset.le_min' _ _ _ fun z hz ↦ ?_)
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (s.max'_mem hs)))
    obtain ⟨y, hys, rfl⟩ := Finset.mem_image.mp hz; exact Fin.rev_le_rev.mpr (s.le_max' y hys)

/-- Lifting `finRotate s.card` to `s` sends `x ∈ s` to `nextInFinset s ⟨x, hx⟩ x`. -/
theorem subsetPermLift_finRotate_apply_mem {n : ℕ} {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    subsetPermLift s (finRotate s.card) x = nextInFinset s ⟨x, hx⟩ x := by
  let e := s.orderIsoOfFin rfl; let j := e.symm ⟨x, hx⟩
  have hej : (e j).1 = x := by simp [e, j]
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hne : NeZero s.card := ⟨hpos.ne'⟩
  have hjlt_of : ∀ {y : Fin n} (hy : y ∈ s), x < y → j < e.symm ⟨y, hy⟩ := fun hy hxy ↦ by
    rw [← e.lt_iff_lt, ← Subtype.coe_lt_coe, hej, e.apply_symm_apply]; exact hxy
  rw [subsetPermLift_apply_mem s (finRotate s.card) hx, finRotate_apply]
  change (e (j + 1)).1 = nextInFinset s ⟨x, hx⟩ x; unfold nextInFinset
  by_cases hj : j.1 + 1 < s.card
  · have h1 : (1 : Fin s.card).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hjlt : j < j + 1 := by
      rw [Fin.lt_def, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
    have hxlt : x < (e (j + 1)).1 := hej ▸ e.strictMono hjlt
    have hfilt : (s.filter (x < ·)).Nonempty :=
      ⟨(e (j + 1)).1, Finset.mem_filter.mpr ⟨(e (j + 1)).2, hxlt⟩⟩
    rw [dite_eq_left hfilt]
    refine le_antisymm (Finset.le_min' _ _ _ fun y hy ↦ ?_)
      (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨(e (j + 1)).2, hxlt⟩))
    rw [Finset.mem_filter] at hy
    have hle : j + 1 ≤ e.symm ⟨y, hy.1⟩ := by
      rw [Fin.le_def, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      exact Fin.lt_def.mp (hjlt_of hy.1 hy.2)
    simpa [e] using Subtype.coe_le_coe.mpr (e.monotone hle)
  · have hjtop : j.1 + 1 = s.card := by omega
    have hnot : ¬(s.filter (x < ·)).Nonempty := by
      rintro ⟨y, hy⟩; rw [Finset.mem_filter] at hy
      have : j.1 < (e.symm ⟨y, hy.1⟩).1 := Fin.lt_def.mp (hjlt_of hy.1 hy.2)
      have := (e.symm ⟨y, hy.1⟩).isLt; omega
    have hj0 : j + 1 = 0 := by
      apply Fin.ext; rw [Fin.val_add, Fin.val_one', Fin.val_zero]
      by_cases h1 : s.card = 1
      · have : j.1 = 0 := by omega
        simp [this, h1]
      · rw [Nat.mod_eq_of_lt (by omega : 1 < s.card), hjtop, Nat.mod_self]
    rw [dite_eq_right hnot, hj0]
    refine le_antisymm (Finset.le_min' _ _ _ fun y hy ↦ ?_) (Finset.min'_le s _ (e 0).2)
    simpa [e] using Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le (e.symm ⟨y, hy⟩)))

private theorem subsetPermLift_congr_perm {n : ℕ} {s t : Finset (Fin n)} (hst : s = t)
    {σ : Equiv.Perm (Fin s.card)} {τ : Equiv.Perm (Fin t.card)}
    (hσ : Equiv.permCongr (Fin.castOrderIso (congrArg Finset.card hst)).toEquiv σ = τ) :
    subsetPermLift s σ = subsetPermLift t τ := by
  subst hst; rw [← hσ]; apply Equiv.Perm.ext; intro x; rfl

private theorem permCongr_castOrderIso_finRotate_inv {a b : ℕ} (h : a = b) :
    Equiv.permCongr (Fin.castOrderIso h).toEquiv (finRotate a)⁻¹ = (finRotate b)⁻¹ := by
  subst h; apply Equiv.Perm.ext; intro x; rfl

/-- Lifting `(finRotate s.card)⁻¹` to `s` sends `x ∈ s` to `prevInFinset s ⟨x, hx⟩ x`. -/
theorem subsetPermLift_finRotate_inv_apply_mem {n : ℕ} {s : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ s) : subsetPermLift s (finRotate s.card)⁻¹ x = prevInFinset s ⟨x, hx⟩ x := by
  let t := s.image Fin.rev
  have hts : t.image Fin.rev = s := by ext y; simp [t, Fin.rev_eq_iff]
  have hcast :
      Equiv.permCongr (Fin.castOrderIso (congrArg Finset.card hts)).toEquiv
        ((Fin.castOrderIso
          (Finset.card_image_of_injective t Fin.rev_injective).symm).toEquiv.permCongr
            (Fin.revPerm * finRotate t.card * Fin.revPerm)) = (finRotate s.card)⁻¹ := by
    rw [revPerm_mul_finRotate_mul_revPerm, permCongr_castOrderIso_finRotate_inv,
      permCongr_castOrderIso_finRotate_inv]
  have hconj := subsetPermLift_revConj t (finRotate t.card)
  rw [subsetPermLift_congr_perm hts hcast] at hconj
  have heval := congrArg (fun π ↦ π x) hconj.symm
  simp only [Perm.mul_apply, Fin.revPerm_apply] at heval
  rw [heval, subsetPermLift_finRotate_apply_mem (Finset.mem_image_of_mem Fin.rev hx),
    prevInFinset_eq_rev_nextInFinset s ⟨x, hx⟩]

/-- `nextInFinset` and `prevInFinset` are left-inverses on elements of `s`. -/
theorem nextInFinset_prevInFinset {n : ℕ} {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    nextInFinset s ⟨x, hx⟩ (prevInFinset s ⟨x, hx⟩ x) = x := by
  rw [← subsetPermLift_finRotate_apply_mem (prevInFinset_mem s ⟨x, hx⟩ x),
    ← subsetPermLift_finRotate_inv_apply_mem hx, ← subsetPermLift_inv]
  exact (subsetPermLift s (finRotate s.card)).apply_symm_apply x

/-- `prevInFinset` and `nextInFinset` are left-inverses on elements of `s`. -/
theorem prevInFinset_nextInFinset {n : ℕ} {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    prevInFinset s ⟨x, hx⟩ (nextInFinset s ⟨x, hx⟩ x) = x := by
  rw [← subsetPermLift_finRotate_inv_apply_mem (nextInFinset_mem s ⟨x, hx⟩ x),
    ← subsetPermLift_finRotate_apply_mem hx, ← subsetPermLift_inv]
  exact (subsetPermLift s (finRotate s.card)).symm_apply_apply x

/-- If `s` contains another element besides `x`, then `nextInFinset s hs x ≠ x`. -/
theorem nextInFinset_ne_self {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x : Fin n}
    (hy : ∃ y ∈ s, y ≠ x) : nextInFinset s hs x ≠ x := by
  obtain ⟨y, hys, hyx⟩ := hy; unfold nextInFinset; split_ifs with h
  · exact (Finset.mem_filter.mp ((s.filter (x < ·)).min'_mem h)).2.ne'
  · rcases lt_or_gt_of_ne hyx with hlt | hgt
    · exact ((s.min'_le y hys).trans_lt hlt).ne
    · exact absurd ⟨y, Finset.mem_filter.mpr ⟨hys, hgt⟩⟩ h

/-- If `s` contains another element besides `x`, then `prevInFinset s hs x ≠ x`. -/
theorem prevInFinset_ne_self {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x : Fin n}
    (hy : ∃ y ∈ s, y ≠ x) : prevInFinset s hs x ≠ x := by
  obtain ⟨y, hys, hyx⟩ := hy; unfold prevInFinset; split_ifs with h
  · exact (Finset.mem_filter.mp ((s.filter (· < x)).max'_mem h)).2.ne
  · rcases lt_or_gt_of_ne hyx with hlt | hgt
    · exact absurd ⟨y, Finset.mem_filter.mpr ⟨hys, hlt⟩⟩ h
    · exact (hgt.trans_le (s.le_max' y hys)).ne'

private theorem fin_sub_val_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    (a - b).val = n + a.val - b.val := by
  have := a.isLt; have := b.isLt; have : a.val < b.val := h
  rw [Fin.sub_def]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem fin_sub_val_of_le {n : ℕ} {a b : Fin n} (h : b ≤ a) :
    (a - b).val = a.val - b.val := by
  have := a.isLt; have := b.isLt; have : b.val ≤ a.val := h
  have h1 : n - b.val + a.val = (a.val - b.val) + n := by omega
  rw [Fin.sub_def]; dsimp; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem rev_sub_rev {n : ℕ} (a b : Fin n) : a.rev - b.rev = b - a := by
  rcases n with - | m
  · exact a.elim0
  · rw [← Fin.last_sub, ← Fin.last_sub]; abel

/-- For distinct `x, y ∈ s`, stepping `x` forward to `nextInFinset s hs x` strictly decreases
the cyclic distance `(y - x).val`. -/
theorem sub_nextInFinset_val_lt {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x y : Fin n}
    (hy : y ∈ s) (hxy : x ≠ y) : (y - nextInFinset s hs x).val < (y - x).val := by
  unfold nextInFinset; rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hfilt : (s.filter (x < ·)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩
    rw [dite_eq_left hfilt]; set z := (s.filter (x < ·)).min' hfilt
    have hxz : x.val < z.val := (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
    have hzy : z ≤ y := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hlt⟩)
    rw [fin_sub_val_of_le hzy, fin_sub_val_of_le hlt.le]; have : z.val ≤ y.val := hzy; omega
  · split_ifs with hfilt
    · set z := (s.filter (x < ·)).min' hfilt
      have hxz : x < z := (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
      rw [fin_sub_val_of_lt (hgt.trans hxz), fin_sub_val_of_lt hgt]
      have : x.val < z.val := hxz; have := z.isLt; omega
    · rw [fin_sub_val_of_le (s.min'_le y hy), fin_sub_val_of_lt hgt]; have := x.isLt; omega

/-- For distinct `x, y ∈ s`, stepping `x` backward to `prevInFinset s hs x` strictly decreases
the cyclic distance `(x - y).val`. -/
theorem prevInFinset_sub_val_lt {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x y : Fin n}
    (hy : y ∈ s) (hxy : x ≠ y) : (prevInFinset s hs x - y).val < (x - y).val := by
  rw [prevInFinset_eq_rev_nextInFinset, ← rev_sub_rev y, Fin.rev_rev, ← rev_sub_rev y x]
  exact sub_nextInFinset_val_lt (hs.image Fin.rev) (Finset.mem_image_of_mem _ hy)
    (Fin.rev_ne_iff.mpr (by simpa using hxy))

/-- `nextInFinset s hs x` minimizes the forward cyclic distance `(z - x).val` among `z ∈ s`
with `z ≠ x`. -/
theorem nextInFinset_sub_val_le {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (x : Fin n)
    {z : Fin n} (hz : z ∈ s) (hzx : z ≠ x) : (nextInFinset s hs x - x).val ≤ (z - x).val := by
  unfold nextInFinset; rcases lt_or_gt_of_ne hzx with hlt | hgt
  · split_ifs with hfilt
    · set w := (s.filter (x < ·)).min' hfilt
      have hxw : x < w := (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
      rw [fin_sub_val_of_le hxw.le, fin_sub_val_of_lt hlt]; have := w.isLt; omega
    · have hmin : s.min' hs ≤ z := s.min'_le z hz
      rw [fin_sub_val_of_lt (hmin.trans_lt hlt), fin_sub_val_of_lt hlt]
      have : (s.min' hs).val ≤ z.val := hmin; have : z.val < x.val := hlt; omega
  · have hfilt : (s.filter (x < ·)).Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hgt⟩⟩
    rw [dite_eq_left hfilt]; set w := (s.filter (x < ·)).min' hfilt
    have hxw : x < w := (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
    have hwz : w ≤ z := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, hgt⟩)
    rw [fin_sub_val_of_le hxw.le, fin_sub_val_of_le hgt.le]; have : w.val ≤ z.val := hwz; omega

/-- `prevInFinset s hs x` minimizes the backward cyclic distance `(x - z).val` among `z ∈ s`
with `z ≠ x`. -/
theorem sub_prevInFinset_val_le {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (x : Fin n)
    {z : Fin n} (hz : z ∈ s) (hzx : z ≠ x) : (x - prevInFinset s hs x).val ≤ (x - z).val := by
  rw [prevInFinset_eq_rev_nextInFinset, ← rev_sub_rev _ x, Fin.rev_rev, ← rev_sub_rev z x]
  exact nextInFinset_sub_val_le (hs.image Fin.rev) x.rev (Finset.mem_image_of_mem _ hz)
    (Fin.rev_ne_iff.mpr (by simpa using hzx))

/-- Definitional characterization of `nextInFinset`. -/
theorem nextInFinset_def {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (x : Fin n) :
    nextInFinset s hs x =
      if h : (s.filter (x < ·)).Nonempty then (s.filter (x < ·)).min' h else s.min' hs := rfl

/-- Definitional characterization of `prevInFinset`. -/
theorem prevInFinset_def {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (x : Fin n) :
    prevInFinset s hs x =
      if h : (s.filter (· < x)).Nonempty then (s.filter (· < x)).max' h else s.max' hs := rfl

/-- If `y ∈ s \ {x}` minimizes `(z - x).val` over `s \ {x}`, then `nextInFinset s hs x = y`. -/
theorem nextInFinset_eq_of_le_sub {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x y : Fin n}
    (hy : y ∈ s) (hyx : y ≠ x) (hmin : ∀ z ∈ s, z ≠ x → (y - x).val ≤ (z - x).val) :
    nextInFinset s hs x = y := by
  have hmem := nextInFinset_mem s hs x
  have hne := nextInFinset_ne_self hs ⟨y, hy, hyx⟩
  have h1 := nextInFinset_sub_val_le hs x hy hyx
  have h2 := hmin (nextInFinset s hs x) hmem hne
  have hval : (nextInFinset s hs x - x).val = (y - x).val := le_antisymm h1 h2
  have : NeZero n := ⟨Nat.ne_zero_of_lt x.pos⟩
  exact sub_left_injective (Fin.ext hval)

/-- If `x < y ∈ s` is the smallest element of `s` strictly above `x`, then
`nextInFinset s hs x = y`. -/
theorem nextInFinset_eq_of_lt {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x y : Fin n}
    (hy : y ∈ s) (hxy : x < y) (hleast : ∀ z ∈ s, x < z → y ≤ z) :
    nextInFinset s hs x = y := by
  have hfilt : (s.filter (x < ·)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
  rw [nextInFinset_def, dite_eq_left hfilt]
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hxy⟩))
    (Finset.le_min' _ _ _ fun z hz ↦
      let hz' := Finset.mem_filter.mp hz
      hleast z hz'.1 hz'.2)

/-- If no element of `s` exceeds `x`, then `nextInFinset s hs x = s.min' hs`. -/
theorem nextInFinset_eq_min' {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x : Fin n}
    (hmax : ∀ z ∈ s, z ≤ x) : nextInFinset s hs x = s.min' hs := by
  have hnot : ¬(s.filter (x < ·)).Nonempty := by
    rintro ⟨z, hz⟩
    have hz' := Finset.mem_filter.mp hz
    exact absurd (hmax z hz'.1) (not_le_of_gt hz'.2)
  rw [nextInFinset_def, dite_eq_right hnot]

/-- If `y ∈ s \ {x}` minimizes `(x - z).val` over `s \ {x}`, then `prevInFinset s hs x = y`. -/
theorem prevInFinset_eq_of_le_sub {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) {x y : Fin n}
    (hy : y ∈ s) (hyx : y ≠ x) (hmin : ∀ z ∈ s, z ≠ x → (x - y).val ≤ (x - z).val) :
    prevInFinset s hs x = y := by
  have hmem := prevInFinset_mem s hs x
  have hne := prevInFinset_ne_self hs ⟨y, hy, hyx⟩
  have h1 := sub_prevInFinset_val_le hs x hy hyx
  have h2 := hmin (prevInFinset s hs x) hmem hne
  have hval : (x - prevInFinset s hs x).val = (x - y).val := le_antisymm h1 h2
  have : NeZero n := ⟨Nat.ne_zero_of_lt x.pos⟩
  exact sub_right_injective (Fin.ext hval)

end SubsetPermLift

section GameDynamics

/-- The permutation applied to the current guess `γ` in one step of strategy `S` against `ω`. -/
def stepPerm {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  subsetPermLift (incorrectPositions γ ω)
    (S.component (incorrectPositions γ ω).card (card_incorrectPositions_le γ ω))

/-- The next guess `γ * (stepPerm S ω γ)⁻¹` produced from `γ` by strategy `S` against `ω`. -/
def stepGuess {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  γ * (stepPerm S ω γ)⁻¹

/-- Definitional formula for `stepPerm`. -/
theorem stepPerm_def {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) :
    stepPerm S ω γ = subsetPermLift (incorrectPositions γ ω)
      (S.component (incorrectPositions γ ω).card (card_incorrectPositions_le γ ω)) := rfl

/-- Definitional formula for `stepGuess`. -/
theorem stepGuess_def {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) :
    stepGuess S ω γ = γ * (stepPerm S ω γ)⁻¹ := rfl

/-- The sequence of guesses generated by strategy `S` against secret permutation `ω`,
starting from `1` at index `0`. -/
def guessSeq {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | t + 1 => stepGuess S ω (guessSeq S ω t)

/-- Evaluation of `stepGuess S ω γ` at `i`. -/
theorem stepGuess_apply {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) (i : Fin n) :
    stepGuess S ω γ i = γ ((stepPerm S ω γ)⁻¹ i) := rfl

/-- Entry `γ i` moves to position `stepPerm S ω γ i` in `stepGuess S ω γ`. -/
theorem stepGuess_apply_stepPerm {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) (i : Fin n) :
    stepGuess S ω γ (stepPerm S ω γ i) = γ i := by simp [stepGuess]

private theorem subsetPermLift_congr_set {n : ℕ} {s t : Finset (Fin n)} (h : s = t)
    (hs : s.card ≤ n) (ht : t.card ≤ n) (S : Strategy n) :
    subsetPermLift s (S.component s.card hs) = subsetPermLift t (S.component t.card ht) := by
  subst h; rfl

private theorem subsetPermLift_empty {n : ℕ} (σ : Equiv.Perm (Fin (∅ : Finset (Fin n)).card)) :
    subsetPermLift ∅ σ = 1 := by
  have hsub : Subsingleton (Equiv.Perm (Fin (∅ : Finset (Fin n)).card)) := by
    rw [Finset.card_empty]; infer_instance
  rw [Subsingleton.elim σ 1, subsetPermLift_one]

@[simp]
theorem stepGuess_self {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) :
    stepGuess S ω ω = ω := by
  have hperm : stepPerm S ω ω = 1 := by
    rw [stepPerm, subsetPermLift_congr_set (incorrectPositions_self ω) _ (by simp) S,
      subsetPermLift_empty]
  simp [stepGuess, hperm]

/-- Any correct position of `γ` retains its value in `stepGuess S ω γ`. -/
theorem stepGuess_apply_of_mem_correctPositions {n : ℕ} (S : Strategy n)
    {ω γ : Equiv.Perm (Fin n)} {i : Fin n} (hi : i ∈ correctPositions γ ω) :
    stepGuess S ω γ i = γ i := by
  have hnot : i ∉ incorrectPositions γ ω := by simpa using hi
  rw [stepGuess_apply, stepPerm, subsetPermLift_inv, subsetPermLift_apply_notMem _ _ hnot]

/-- Any position already equal to `ω i` in `γ` remains equal to `ω i` in `stepGuess S ω γ`. -/
theorem stepGuess_apply_eq_of_eq {n : ℕ} (S : Strategy n) {ω γ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : γ i = ω i) : stepGuess S ω γ i = ω i := by
  rw [stepGuess_apply_of_mem_correctPositions S (mem_correctPositions.mpr hi), hi]

/-- Correct positions are preserved by `stepGuess`. -/
theorem correctPositions_subset_stepGuess {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) :
    correctPositions γ ω ⊆ correctPositions (stepGuess S ω γ) ω := fun i hi ↦ by
  rw [mem_correctPositions, stepGuess_apply_of_mem_correctPositions S hi]
  exact mem_correctPositions.mp hi

/-- If `ω` is a derangement, then `stepPerm S ω 1 = S.component n le_rfl`. -/
theorem stepPerm_one_of_mem_derangements {n : ℕ} (S : Strategy n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ derangements (Fin n)) : stepPerm S ω 1 = S.component n le_rfl := by
  have huniv : incorrectPositions (1 : Equiv.Perm (Fin n)) ω = Finset.univ :=
    incorrectPositions_one_eq_univ_iff.mpr hω
  rw [stepPerm, subsetPermLift_congr_set huniv _ (by simp) S, subsetPermLift_univ]
  exact S.component_cast _ le_rfl (Finset.card_univ.trans (Fintype.card_fin n))

/-- If `ω` is a derangement, then `stepGuess S ω 1 = (S.component n le_rfl)⁻¹`. -/
theorem stepGuess_one_of_mem_derangements {n : ℕ} (S : Strategy n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ derangements (Fin n)) : stepGuess S ω 1 = (S.component n le_rfl)⁻¹ := by
  rw [stepGuess, one_mul, stepPerm_one_of_mem_derangements S hω]

@[simp]
theorem guessSeq_zero {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) : guessSeq S ω 0 = 1 := rfl

@[simp]
theorem guessSeq_succ {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) (t : ℕ) :
    guessSeq S ω (t + 1) = stepGuess S ω (guessSeq S ω t) := rfl

/-- If `ω` is a derangement, then the second guess `guessSeq S ω 1` is
`(S.component n le_rfl)⁻¹`. -/
theorem guessSeq_one_of_mem_derangements {n : ℕ} (S : Strategy n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ derangements (Fin n)) : guessSeq S ω 1 = (S.component n le_rfl)⁻¹ := by
  simpa using stepGuess_one_of_mem_derangements S hω

/-- The set of correct positions grows monotonically along `guessSeq`. -/
theorem correctPositions_guessSeq_mono {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n))
    {s t : ℕ} (hst : s ≤ t) :
    correctPositions (guessSeq S ω s) ω ⊆ correctPositions (guessSeq S ω t) ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact ih.trans (correctPositions_subset_stepGuess S ω _)

/-- Once `guessSeq S ω s i = ω i`, all later guesses `t ≥ s` also have `guessSeq S ω t i = ω i`. -/
theorem guessSeq_apply_of_eq {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n))
    {s t : ℕ} (hst : s ≤ t) {i : Fin n} (hi : guessSeq S ω s i = ω i) :
    guessSeq S ω t i = ω i :=
  mem_correctPositions.mp (correctPositions_guessSeq_mono S ω hst (mem_correctPositions.mpr hi))

/-- Once the guess sequence reaches `ω`, it remains equal to `ω` thereafter. -/
theorem guessSeq_eq_of_eq {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n))
    {t : ℕ} (ht : guessSeq S ω t = ω) (k : ℕ) : guessSeq S ω (t + k) = ω := by
  induction k with
  | zero => simpa using ht
  | succ k ih => rw [← add_assoc, guessSeq_succ, ih, stepGuess_self]

private theorem permCongr_castOrderIso_revPerm {a b : ℕ} (h : a = b) :
    Equiv.permCongr (Fin.castOrderIso h).toEquiv (Fin.revPerm : Equiv.Perm (Fin a)) =
      Fin.revPerm := by
  subst h; apply Equiv.Perm.ext; intro x; rfl

/-- Reversal conjugation intertwines `stepPerm`. -/
theorem stepPerm_revConj {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) :
    stepPerm S.revConj (Fin.revPerm * ω * Fin.revPerm) (Fin.revPerm * γ * Fin.revPerm) =
      Fin.revPerm * stepPerm S ω γ * Fin.revPerm := by
  let s := incorrectPositions γ ω
  have hcard : (s.image Fin.rev).card = s.card := Finset.card_image_of_injective s Fin.rev_injective
  have hle : (s.image Fin.rev).card ≤ n := by rw [hcard]; exact card_incorrectPositions_le γ ω
  have hcomp :
      S.revConj.component (s.image Fin.rev).card hle =
        (Fin.castOrderIso hcard.symm).toEquiv.permCongr
          (Fin.revPerm * S.component s.card (card_incorrectPositions_le γ ω) * Fin.revPerm) := by
    rw [Strategy.revConj_component]; simp only [Equiv.permCongr_mul, permCongr_castOrderIso_revPerm]
    rw [S.component_cast (card_incorrectPositions_le γ ω) _ hcard.symm]
  rw [stepPerm, subsetPermLift_congr_set (incorrectPositions_revConj γ ω) _ hle, hcomp,
    ← subsetPermLift_revConj]; rfl

/-- Reversal conjugation intertwines `stepGuess`. -/
theorem stepGuess_revConj {n : ℕ} (S : Strategy n) (ω γ : Equiv.Perm (Fin n)) :
    stepGuess S.revConj (Fin.revPerm * ω * Fin.revPerm) (Fin.revPerm * γ * Fin.revPerm) =
      Fin.revPerm * stepGuess S ω γ * Fin.revPerm := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    apply Equiv.Perm.ext; intro x; simp
  have hrinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
    apply Equiv.Perm.ext; intro x; simp
  rw [stepGuess, stepPerm_revConj, mul_inv_rev, mul_inv_rev, hrinv]
  calc Fin.revPerm * γ * Fin.revPerm * (Fin.revPerm * (stepPerm S ω γ)⁻¹ * Fin.revPerm)
      = Fin.revPerm * γ * (Fin.revPerm * Fin.revPerm) * (stepPerm S ω γ)⁻¹ * Fin.revPerm := by
        simp only [mul_assoc]
    _ = Fin.revPerm * stepGuess S ω γ * Fin.revPerm := by simp [stepGuess, hrr, mul_assoc]

/-- Reversal conjugation intertwines `guessSeq`. -/
theorem guessSeq_revConj {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) (t : ℕ) :
    guessSeq S.revConj (Fin.revPerm * ω * Fin.revPerm) t =
      Fin.revPerm * guessSeq S ω t * Fin.revPerm := by
  induction t with
  | zero => apply Equiv.Perm.ext; intro x; simp
  | succ t ih => rw [guessSeq_succ, guessSeq_succ, ih, stepGuess_revConj]

/-- A secret permutation `ω` is offending for strategy `S` if some incorrect entry in an
earlier guess is guessed again in the same position at a later step. -/
def IsOffending {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) : Prop :=
  ∃ s t : ℕ, s < t ∧ ∃ i : Fin n, guessSeq S ω s i ≠ ω i ∧ guessSeq S ω s i = guessSeq S ω t i

/-- Definitional characterization of `IsOffending`. -/
theorem isOffending_def {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) :
    IsOffending S ω ↔
      ∃ s t : ℕ, s < t ∧ ∃ i : Fin n,
        guessSeq S ω s i ≠ ω i ∧ guessSeq S ω s i = guessSeq S ω t i := Iff.rfl

/-- Strategy `S` enters an infinite loop on `ω` if `guessSeq S ω t ≠ ω` for all `t`. -/
def EntersInfiniteLoop {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) : Prop :=
  ∀ t : ℕ, guessSeq S ω t ≠ ω

/-- Definitional characterization of `EntersInfiniteLoop`. -/
theorem entersInfiniteLoop_def {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) :
    EntersInfiniteLoop S ω ↔ ∀ t : ℕ, guessSeq S ω t ≠ ω := Iff.rfl

/-- Any secret permutation causing an infinite loop is offending. -/
theorem EntersInfiniteLoop.isOffending {n : ℕ} {S : Strategy n} {ω : Equiv.Perm (Fin n)}
    (h : EntersInfiniteLoop S ω) : IsOffending S ω := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (guessSeq S ω)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm ((lt_or_gt_of_ne hab).resolve_left hlt)
  have hne : guessSeq S ω a ≠ ω := h a
  rw [Ne, Equiv.Perm.ext_iff, not_forall] at hne; obtain ⟨i, hi⟩ := hne
  exact ⟨a, b, hlt, i, hi, congrArg (fun σ ↦ σ i) heq⟩

@[simp]
theorem isOffending_revConj_iff {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) :
    IsOffending S.revConj (Fin.revPerm * ω * Fin.revPerm) ↔ IsOffending S ω := by
  refine ⟨fun ⟨s, t, hst, i, hne, heq⟩ ↦ ⟨s, t, hst, Fin.rev i, ?_, ?_⟩,
    fun ⟨s, t, hst, i, hne, heq⟩ ↦ ⟨s, t, hst, Fin.rev i, ?_, ?_⟩⟩
  · simp only [guessSeq_revConj, Perm.mul_apply, Fin.revPerm_apply] at hne; simpa using hne
  · simp only [guessSeq_revConj, Perm.mul_apply, Fin.revPerm_apply, Fin.rev_inj] at heq
    simpa using heq
  · simpa [guessSeq_revConj] using hne
  · simpa [guessSeq_revConj] using heq

@[simp]
theorem entersInfiniteLoop_revConj_iff {n : ℕ} (S : Strategy n) (ω : Equiv.Perm (Fin n)) :
    EntersInfiniteLoop S.revConj (Fin.revPerm * ω * Fin.revPerm) ↔ EntersInfiniteLoop S ω := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    apply Equiv.Perm.ext; intro x; simp
  refine ⟨fun h t hω ↦ h t (by rw [guessSeq_revConj, hω]), fun h t hω ↦ h t ?_⟩
  have h' := congrArg (fun τ ↦ Fin.revPerm * τ * Fin.revPerm) hω
  rw [guessSeq_revConj] at h'; simpa [mul_assoc, hrr] using h'

end GameDynamics

section Displacement

/-- The right displacement vector entry `disp π i := π i - i` in `Fin n`. -/
def disp {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := π i - i

/-- The left displacement vector entry `leftDisp π i := i - π i` in `Fin n`. -/
def leftDisp {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := i - π i

/-- Definitional formula for `disp`. -/
theorem disp_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : disp π i = π i - i := rfl

/-- Definitional formula for `leftDisp`. -/
theorem leftDisp_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : leftDisp π i = i - π i := rfl

@[simp]
theorem disp_eq_zero_iff {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (i : Fin n) :
    disp π i = 0 ↔ π i = i := sub_eq_zero

@[simp]
theorem leftDisp_eq_zero_iff {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (i : Fin n) :
    leftDisp π i = 0 ↔ π i = i := sub_eq_zero.trans eq_comm

/-- `π` is a derangement if and only if all entries of `disp π` are nonzero. -/
theorem mem_derangements_iff_disp_ne_zero {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    π ∈ derangements (Fin n) ↔ ∀ i : Fin n, disp π i ≠ 0 := by simp [derangements]

/-- `π` is a derangement if and only if all entries of `leftDisp π` are nonzero. -/
theorem mem_derangements_iff_leftDisp_ne_zero {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    π ∈ derangements (Fin n) ↔ ∀ i : Fin n, leftDisp π i ≠ 0 := by simp [derangements]

@[simp]
theorem disp_finRotate {n : ℕ} [NeZero n] (i : Fin n) : disp (finRotate n) i = 1 := by
  simp [disp, finRotate_apply]

/-- For `2 ≤ n`, every entry of `disp (finRotate n)` has natural-number value `1`. -/
theorem disp_finRotate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (disp (finRotate n) i).val = 1 := by
  have : NeZero n := ⟨by omega⟩; rw [disp_finRotate, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

@[simp]
theorem disp_finRotate_inv {n : ℕ} [NeZero n] (i : Fin n) : disp (finRotate n)⁻¹ i = -1 := by
  change (finRotate n).symm i - i = -1; simp [finRotate_symm_apply, sub_eq_add_neg]

private theorem neg_one_val_of_one_le {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    (-1 : Fin n).val = n - 1 := by
  by_cases h1 : n = 1
  · subst h1; simp
  · rw [Fin.neg_def]; change (n - (1 : Fin n).val) % n = n - 1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]

/-- For `1 ≤ n`, every entry of `disp (finRotate n)⁻¹` has value `n - 1`. -/
theorem disp_finRotate_inv_val {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (disp (finRotate n)⁻¹ i).val = n - 1 := by
  have : NeZero n := ⟨by omega⟩; rw [disp_finRotate_inv, neg_one_val_of_one_le hn]

@[simp]
theorem leftDisp_finRotate {n : ℕ} [NeZero n] (i : Fin n) : leftDisp (finRotate n) i = -1 := by
  simp [leftDisp, finRotate_apply, sub_eq_add_neg]

/-- For `1 ≤ n`, every entry of `leftDisp (finRotate n)` has value `n - 1`. -/
theorem leftDisp_finRotate_val {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (leftDisp (finRotate n) i).val = n - 1 := by
  have : NeZero n := ⟨by omega⟩; rw [leftDisp_finRotate, neg_one_val_of_one_le hn]

@[simp]
theorem leftDisp_finRotate_inv {n : ℕ} [NeZero n] (i : Fin n) : leftDisp (finRotate n)⁻¹ i = 1 := by
  change i - (finRotate n).symm i = 1; simp [finRotate_symm_apply]

/-- For `2 ≤ n`, every entry of `leftDisp (finRotate n)⁻¹` has value `1`. -/
theorem leftDisp_finRotate_inv_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (leftDisp (finRotate n)⁻¹ i).val = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [leftDisp_finRotate_inv, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- Left displacement of a reversal-conjugated permutation equals right displacement at the
reversed index. -/
theorem leftDisp_revConj_eq_disp {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    leftDisp (Fin.revPerm * π * Fin.revPerm) i = disp π (Fin.rev i) := by
  rcases n with - | m
  · exact i.elim0
  · simp only [leftDisp, disp, Perm.mul_apply, Fin.revPerm_apply]
    rw [← Fin.last_sub (π i.rev)]; nth_rw 1 [← Fin.rev_rev i]; rw [← Fin.last_sub i.rev]; abel

/-- Right displacement of a reversal-conjugated permutation equals left displacement at the
reversed index. -/
theorem disp_revConj_eq_leftDisp {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    disp (Fin.revPerm * π * Fin.revPerm) i = leftDisp π (Fin.rev i) := by
  rcases n with - | m
  · exact i.elim0
  · simp only [disp, leftDisp, Perm.mul_apply, Fin.revPerm_apply]
    rw [← Fin.last_sub (π i.rev), ← Fin.last_sub i]; abel

/-- The sum of all entries of `disp π` in `Fin n` vanishes when `NeZero n`. -/
theorem sum_disp_eq_zero {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, disp π i = 0 := by
  simp only [disp, Finset.sum_sub_distrib, Equiv.sum_comp π (fun i : Fin n ↦ i), sub_self]

/-- The sum of all entries of `leftDisp π` in `Fin n` vanishes when `NeZero n`. -/
theorem sum_leftDisp_eq_zero {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, leftDisp π i = 0 := by
  simp only [leftDisp, Finset.sum_sub_distrib, Equiv.sum_comp π (fun i : Fin n ↦ i), sub_self]

private theorem fin_val_sum_eq_sum_val_mod {ι : Type*} {n : ℕ} [NeZero n]
    (s : Finset ι) (f : ι → Fin n) :
    (∑ i ∈ s, f i).val = (∑ i ∈ s, (f i).val) % n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih, Nat.add_mod_mod]

/-- The sum of natural-number values of the right displacement vector is divisible by `n`. -/
theorem sum_disp_val_mod_eq_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, (disp π i).val) % n = 0 := by
  rcases n with - | n
  · simp
  · rw [← fin_val_sum_eq_sum_val_mod, sum_disp_eq_zero π, Fin.val_zero]

/-- The sum of natural-number values of the left displacement vector is divisible by `n`. -/
theorem sum_leftDisp_val_mod_eq_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, (leftDisp π i).val) % n = 0 := by
  rcases n with - | n
  · simp
  · rw [← fin_val_sum_eq_sum_val_mod, sum_leftDisp_eq_zero π, Fin.val_zero]

/-- Concrete example of a displacement vector: in `Fin 6`, the permutation
`[4, 2, 1, 5, 0, 3]` (corresponding to `[5, 3, 2, 6, 1, 4]` in 1-based indexing) has
displacement vector `[4, 1, 5, 2, 2, 4]`. -/
theorem ex_sub_disvec_disp :
    let π : Equiv.Perm (Fin 6) :=
      ⟨![4, 2, 1, 5, 0, 3], ![4, 2, 1, 5, 0, 3],
        fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    disp π = ![4, 1, 5, 2, 2, 4] := by
  ext i; fin_cases i <;> rfl

end Displacement

end Papers.arxiv_2601_05971
