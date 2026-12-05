module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "A sharp 5/8 bound for an
   Erdős–Sós pairwise-sums problem", arXiv:2606.29361, https://arxiv.org/abs/2606.29361.
   Original paper copyright (c) 2026 Ricky Cipollini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Push

/-!
# Foundational Definitions for Pairwise-Sum Triples and Folded Intervals

This module establishes the foundational definitions, decidability instances, extremal threshold
properties, and reflection symmetries for Ricky Cipollini's proof of the `5/8` bound on
Erdős Problem 865 (`arXiv:2606.29361`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29361.HasPairwiseSumTriple`: existence of pairwise distinct `a, b, c ∈ A`
  with `a + b, a + c, b + c ∈ A`.
* `Papers.arxiv_2606_29361.IsTripleFree`: absence of pairwise-sum triples in `A`.
* `Papers.arxiv_2606_29361.pairwiseSumThreshold`: the extremal threshold `f₃(N)`, defined as the
  least integer `k` such that every `A ⊆ [1, N]` with `|A| ≥ k` contains a pairwise-sum triple.
* `Papers.arxiv_2606_29361.IsFoldedSumFree`: the folded sum-freeness condition modulo `m`
  requiring `x + y ≠ m` and `x + y ∉ B (mod m)` for distinct `x, y ∈ B`.
* `Papers.arxiv_2606_29361.foldedLowSums`, `Papers.arxiv_2606_29361.foldedHighSums`,
  `Papers.arxiv_2606_29361.foldedCollisions`: the low sum set `S₀(B)`, wrapped high sum set
  `S₁(B)`, and collision set `C(B) = S₀(B) ∩ S₁(B)`.
* `Papers.arxiv_2606_29361.foldedReflect`: interval reflection `-B = {m - b : b ∈ B}` on
  `[1, m - 1]` and its collision-cardinality invariance `card_foldedCollisions_foldedReflect`.
* `Papers.arxiv_2606_29361.pivotLeft`, `Papers.arxiv_2606_29361.pivotRight`,
  `Papers.arxiv_2606_29361.pivotBoth`, `Papers.arxiv_2606_29361.pivotExterior`: the coordinate
  sets `X`, `Y`, `B_h = X ∩ Y`, and `E = [1, h - 1] \ (X ∪ Y)` obtained by folding around a pivot
  `h`.

## Source correspondence

* Abstract and Section 1 (`Erdos865.tex`, lines 34–55): `HasPairwiseSumTriple`, `IsTripleFree`,
  `pairwiseSumThreshold`, `pairwiseSumThreshold_le_iff`, `pairwiseSumThreshold_le_int_iff`.
* Section 2 (`Erdos865.tex`, lines 84–125, `\eqref{eq:foldedOK}` and
  `\eqref{eq:collision-reflection}`): `IsFoldedSumFree`, `foldedLowSums`, `foldedHighSums`,
  `foldedCollisions`, `foldedReflect`, `IsFoldedSumFree.foldedReflect`,
  `card_foldedCollisions_foldedReflect`.
* Section 3 (`Erdos865.tex`, lines 243–257): `pivotLeft`, `pivotRight`, `pivotBoth`,
  `pivotExterior`, `card_pivotLeft_add_card_pivotRight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29361

/-! ### Section 1: Pairwise-sum triples, triple-free sets, and the extremal threshold -/

/-- A finite set `A ⊆ ℕ` contains a pairwise-sum triple if there exist pairwise distinct elements
`a, b, c ∈ A` whose pairwise sums `a + b`, `a + c`, and `b + c` all belong to `A`. -/
def HasPairwiseSumTriple (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b ∈ A ∧ a + c ∈ A ∧ b + c ∈ A

/-- A finite set `A ⊆ ℕ` is triple-free if it contains no pairwise-sum triple. -/
def IsTripleFree (A : Finset ℕ) : Prop :=
  ¬ HasPairwiseSumTriple A

theorem hasPairwiseSumTriple_def (A : Finset ℕ) :
    HasPairwiseSumTriple A =
      (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b ∈ A ∧ a + c ∈ A ∧ b + c ∈ A) := by rfl

theorem hasPairwiseSumTriple_iff {A : Finset ℕ} :
    HasPairwiseSumTriple A ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b ∈ A ∧ a + c ∈ A ∧ b + c ∈ A := by rfl

theorem isTripleFree_def (A : Finset ℕ) :
    IsTripleFree A = ¬ HasPairwiseSumTriple A := by rfl

theorem isTripleFree_iff_not_hasPairwiseSumTriple {A : Finset ℕ} :
    IsTripleFree A ↔ ¬ HasPairwiseSumTriple A := by rfl

theorem isTripleFree_iff {A : Finset ℕ} :
    IsTripleFree A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
        a ≠ b → a ≠ c → b ≠ c → a + b ∈ A → a + c ∈ A → b + c ∉ A := by
  rw [isTripleFree_def, hasPairwiseSumTriple_def]
  push Not
  rfl

@[simp]
theorem not_isTripleFree_iff {A : Finset ℕ} :
    ¬ IsTripleFree A ↔ HasPairwiseSumTriple A := by exact not_not

/-- Existence of a pairwise-sum triple in a finite set of natural numbers is decidable. -/
instance instDecidableHasPairwiseSumTriple (A : Finset ℕ) :
    Decidable (HasPairwiseSumTriple A) :=
  decidable_of_iff' _ hasPairwiseSumTriple_iff

/-- Triple-freeness of a finite set of natural numbers is decidable. -/
instance instDecidableIsTripleFree (A : Finset ℕ) : Decidable (IsTripleFree A) :=
  decidable_of_iff' _ isTripleFree_iff_not_hasPairwiseSumTriple

/-- Containing a pairwise-sum triple is upward closed under subset inclusion. -/
theorem HasPairwiseSumTriple.mono {A B : Finset ℕ} (hAB : A ⊆ B)
    (h : HasPairwiseSumTriple A) : HasPairwiseSumTriple B := by
  rcases hasPairwiseSumTriple_iff.mp h with ⟨a, ha, b, hb, c, hc, hab, hac, hbc, habA, hacA, hbcA⟩
  exact hasPairwiseSumTriple_iff.mpr
    ⟨a, hAB ha, b, hAB hb, c, hAB hc, hab, hac, hbc, hAB habA, hAB hacA, hAB hbcA⟩

/-- Triple-freeness is hereditary under passing to subsets. -/
theorem IsTripleFree.mono {A B : Finset ℕ} (hBA : B ⊆ A) (h : IsTripleFree A) :
    IsTripleFree B := by exact fun hB ↦ h (hB.mono hBA)

/-- Every finite set of natural numbers of cardinality strictly less than `3` is triple-free. -/
theorem isTripleFree_of_card_lt_three {A : Finset ℕ} (h : A.card < 3) : IsTripleFree A := by
  rw [isTripleFree_iff]
  intro a ha b hb c hc hab hac hbc
  have hsub : ({a, b, c} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hle := Finset.card_le_card hsub
  omega

@[simp]
theorem isTripleFree_empty : IsTripleFree ∅ :=
  isTripleFree_of_card_lt_three (by simp)

@[simp]
theorem isTripleFree_singleton (a : ℕ) : IsTripleFree {a} :=
  isTripleFree_of_card_lt_three (by simp)

@[simp]
theorem not_hasPairwiseSumTriple_empty : ¬ HasPairwiseSumTriple ∅ := by
  exact isTripleFree_empty

@[simp]
theorem not_hasPairwiseSumTriple_singleton (a : ℕ) : ¬ HasPairwiseSumTriple {a} := by
  exact isTripleFree_singleton a

/-- The interval `[1, 5]` contains the pairwise-sum triple `(1, 2, 3)` with sums `3, 4, 5`. -/
theorem hasPairwiseSumTriple_Icc_one_five : HasPairwiseSumTriple (Finset.Icc 1 5) := by
  rw [hasPairwiseSumTriple_iff]
  refine ⟨1, ?_, 2, ?_, 3, ?_, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Finset.mem_Icc] <;> omega

/-- The `7`-element set `{1, 2, 4, 5, 6, 7, 8} = [1, 2] ∪ [4, 8]` in `[1, 8]` is triple-free. -/
theorem isTripleFree_benchmark_eight : IsTripleFree {1, 2, 4, 5, 6, 7, 8} := by
  have hmem : ∀ x ∈ ({1, 2, 4, 5, 6, 7, 8} : Finset ℕ), 1 ≤ x ∧ x ≤ 8 ∧ x ≠ 3 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  rw [isTripleFree_iff]
  intro a ha b hb c hc hab hac hbc habA hacA hbcA
  have ha' := hmem a ha
  have hb' := hmem b hb
  have hc' := hmem c hc
  have hab' := hmem (a + b) habA
  have hac' := hmem (a + c) hacA
  have hbc' := hmem (b + c) hbcA
  omega

/-- For every `N`, there exists a cardinality threshold `k` (such as `N + 1`) such that every
subset `A ⊆ [1, N]` with `|A| ≥ k` contains a pairwise-sum triple. -/
theorem exists_hasPairwiseSumTriple_bound (N : ℕ) :
    ∃ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → k ≤ A.card → HasPairwiseSumTriple A := by
  refine ⟨N + 1, fun A hA hk ↦ ?_⟩
  have hcard : A.card ≤ N := by
    have hle := Finset.card_le_card hA
    rw [Nat.card_Icc] at hle
    omega
  omega

/-- The extremal threshold `f₃(N)`: the least integer `k` such that every subset `A ⊆ [1, N]`
with `|A| ≥ k` contains a pairwise-sum triple. -/
noncomputable def pairwiseSumThreshold (N : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_hasPairwiseSumTriple_bound N)

theorem pairwiseSumThreshold_def (N : ℕ) :
    pairwiseSumThreshold N =
      @Nat.find _ (Classical.decPred _) (exists_hasPairwiseSumTriple_bound N) := by
  rfl

/-- Every subset `A ⊆ [1, N]` with `pairwiseSumThreshold N ≤ A.card` contains a pairwise-sum
triple. -/
theorem hasPairwiseSumTriple_of_pairwiseSumThreshold_le {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hk : pairwiseSumThreshold N ≤ A.card) :
    HasPairwiseSumTriple A := by
  exact @Nat.find_spec _ (Classical.decPred _) (exists_hasPairwiseSumTriple_bound N) A hA hk

/-- A natural number `k` is at least `pairwiseSumThreshold N` if and only if every subset
`A ⊆ [1, N]` of cardinality at least `k` contains a pairwise-sum triple. -/
theorem pairwiseSumThreshold_le_iff {N k : ℕ} :
    pairwiseSumThreshold N ≤ k ↔
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → k ≤ A.card → HasPairwiseSumTriple A := by
  constructor
  · intro hle A hA hk
    exact hasPairwiseSumTriple_of_pairwiseSumThreshold_le hA (hle.trans hk)
  · intro hk
    exact @Nat.find_min' _ (Classical.decPred _) (exists_hasPairwiseSumTriple_bound N) k hk

/-- Every triple-free subset `A ⊆ [1, N]` has cardinality strictly less than
`pairwiseSumThreshold N`. -/
theorem card_lt_pairwiseSumThreshold_of_isTripleFree {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hTF : IsTripleFree A) :
    A.card < pairwiseSumThreshold N := by
  by_contra hge
  exact hTF (hasPairwiseSumTriple_of_pairwiseSumThreshold_le hA (Nat.le_of_not_lt hge))

/-- Every triple-free subset `A ⊆ [1, N]` satisfies `A.card + 1 ≤ pairwiseSumThreshold N`. -/
theorem card_add_one_le_pairwiseSumThreshold_of_isTripleFree {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hTF : IsTripleFree A) :
    A.card + 1 ≤ pairwiseSumThreshold N :=
  card_lt_pairwiseSumThreshold_of_isTripleFree hA hTF

/-- The extremal threshold `pairwiseSumThreshold N` is always at least `1`. -/
theorem one_le_pairwiseSumThreshold (N : ℕ) : 1 ≤ pairwiseSumThreshold N :=
  card_add_one_le_pairwiseSumThreshold_of_isTripleFree (Finset.empty_subset _) isTripleFree_empty

/-- The extremal threshold `pairwiseSumThreshold N` is at most `N + 1`. -/
theorem pairwiseSumThreshold_le_add_one (N : ℕ) : pairwiseSumThreshold N ≤ N + 1 := by
  rw [pairwiseSumThreshold_le_iff]
  intro A hA hk
  have hle := Finset.card_le_card hA
  rw [Nat.card_Icc] at hle
  omega

/-- An integer `k` is at least `(pairwiseSumThreshold N : ℤ)` if and only if every subset
`A ⊆ [1, N]` with `k ≤ (A.card : ℤ)` contains a pairwise-sum triple. -/
theorem pairwiseSumThreshold_le_int_iff {N : ℕ} {k : ℤ} :
    (pairwiseSumThreshold N : ℤ) ≤ k ↔
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → k ≤ (A.card : ℤ) → HasPairwiseSumTriple A := by
  constructor
  · intro hle A hA hk
    have hcard : pairwiseSumThreshold N ≤ A.card := Int.ofNat_le.mp (hle.trans hk)
    exact hasPairwiseSumTriple_of_pairwiseSumThreshold_le hA hcard
  · intro hk
    have hk_pos : 0 < k := by
      by_contra hle
      have h0 : k ≤ ((∅ : Finset ℕ).card : ℤ) := by
        rw [Finset.card_empty]
        omega
      exact isTripleFree_empty (hk ∅ (Finset.empty_subset _) h0)
    have hnat : pairwiseSumThreshold N ≤ k.toNat := by
      rw [pairwiseSumThreshold_le_iff]
      intro A hA hcard
      apply hk A hA
      omega
    omega

/-- For every `N`, there exists a triple-free subset `A ⊆ [1, N]` attaining the extremal size
`A.card + 1 = pairwiseSumThreshold N`. -/
theorem exists_isTripleFree_card_add_one_eq_pairwiseSumThreshold (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsTripleFree A ∧
      A.card + 1 = pairwiseSumThreshold N := by
  have hpos : 1 ≤ pairwiseSumThreshold N := one_le_pairwiseSumThreshold N
  have hlt : pairwiseSumThreshold N - 1 < pairwiseSumThreshold N := by omega
  have hmin :=
    @Nat.find_min _ (Classical.decPred _) (exists_hasPairwiseSumTriple_bound N)
      (pairwiseSumThreshold N - 1) hlt
  push Not at hmin
  rcases hmin with ⟨A, hA, hcard, hTF⟩
  have hlt_card : A.card < pairwiseSumThreshold N :=
    card_lt_pairwiseSumThreshold_of_isTripleFree hA hTF
  exact ⟨A, hA, hTF, by omega⟩

@[simp]
theorem pairwiseSumThreshold_zero : pairwiseSumThreshold 0 = 1 := by
  have h1 := one_le_pairwiseSumThreshold 0
  have h2 := pairwiseSumThreshold_le_add_one 0
  omega

@[simp]
theorem pairwiseSumThreshold_one : pairwiseSumThreshold 1 = 2 := by
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1 := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]
    exact ⟨le_rfl, le_rfl⟩
  have h1 : ({1} : Finset ℕ).card + 1 ≤ pairwiseSumThreshold 1 :=
    card_add_one_le_pairwiseSumThreshold_of_isTripleFree hsub (isTripleFree_singleton 1)
  have h2 := pairwiseSumThreshold_le_add_one 1
  rw [Finset.card_singleton] at h1
  omega

@[simp]
theorem pairwiseSumThreshold_two : pairwiseSumThreshold 2 = 3 := by
  have hlt : (Finset.Icc 1 2).card < 3 := by
    rw [Nat.card_Icc]
    omega
  have hTF : IsTripleFree (Finset.Icc 1 2) := isTripleFree_of_card_lt_three hlt
  have h1 := card_add_one_le_pairwiseSumThreshold_of_isTripleFree Finset.Subset.rfl hTF
  have h2 := pairwiseSumThreshold_le_add_one 2
  rw [Nat.card_Icc] at h1
  omega

/-! ### Section 2: Folded interval sum sets, collisions, and reflection symmetry -/

/-- A finite set `B ⊆ ℕ` satisfies the folded sum-freeness condition modulo `m` if every pair of
distinct elements `x, y ∈ B` satisfies `x + y ≠ m` and `(x + y) % m ≠ b % m` for all `b ∈ B`. -/
def IsFoldedSumFree (m : ℕ) (B : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ m ∧ ∀ b ∈ B, (x + y) % m ≠ b % m

theorem isFoldedSumFree_def (m : ℕ) (B : Finset ℕ) :
    IsFoldedSumFree m B =
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ m ∧ ∀ b ∈ B, (x + y) % m ≠ b % m) := by
  rfl

theorem isFoldedSumFree_iff {m : ℕ} {B : Finset ℕ} :
    IsFoldedSumFree m B ↔
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ m ∧ ∀ b ∈ B, (x + y) % m ≠ b % m := by
  rfl

/-- Distinct elements of a folded-sum-free set `B` never sum to `m`. -/
theorem IsFoldedSumFree.add_ne {m x y : ℕ} {B : Finset ℕ} (h : IsFoldedSumFree m B)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) : x + y ≠ m := by
  exact (h x hx y hy hxy).1

/-- For distinct `x, y ∈ B` in a folded-sum-free set, `x + y` is incongruent modulo `m` to every
element of `B`. -/
theorem IsFoldedSumFree.mod_ne {m x y b : ℕ} {B : Finset ℕ} (h : IsFoldedSumFree m B)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (hb : b ∈ B) : (x + y) % m ≠ b % m := by
  exact (h x hx y hy hxy).2 b hb

/-- Folded sum-freeness modulo `m` is hereditary under passing to subsets. -/
theorem IsFoldedSumFree.mono {m : ℕ} {B' B : Finset ℕ} (hsub : B' ⊆ B)
    (h : IsFoldedSumFree m B) : IsFoldedSumFree m B' := by
  intro x hx y hy hxy
  exact ⟨(h x (hsub hx) y (hsub hy) hxy).1,
    fun b hb ↦ (h x (hsub hx) y (hsub hy) hxy).2 b (hsub hb)⟩

@[simp]
theorem isFoldedSumFree_empty (m : ℕ) : IsFoldedSumFree m ∅ := by
  simp [isFoldedSumFree_def]

/-- Every finite set of cardinality at most `1` is folded-sum-free modulo `m`. -/
theorem isFoldedSumFree_of_card_le_one {m : ℕ} {B : Finset ℕ} (h : B.card ≤ 1) :
    IsFoldedSumFree m B := by
  intro x hx y hy hxy
  exact False.elim (hxy (Finset.card_le_one.mp h x hx y hy))

/-- For `B ⊆ [1, m - 1]`, folded sum-freeness modulo `m` is equivalent to `x + y ≠ m` and
`(x + y) % m ∉ B` for all distinct `x, y ∈ B`. -/
theorem isFoldedSumFree_iff_mod_notMem {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    IsFoldedSumFree m B ↔ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ m ∧ (x + y) % m ∉ B := by
  rw [isFoldedSumFree_iff]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ imp_congr_right fun hxy ↦ ?_
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmod hmem
    have hlt : (x + y) % m < m := by
      have hb := Finset.mem_Icc.mp (hB hmem)
      omega
    exact hmod ((x + y) % m) hmem (Nat.mod_eq_of_lt hlt).symm
  · intro hnotMem b hb hmod
    have hbIcc := Finset.mem_Icc.mp (hB hb)
    have hbm : b % m = b := Nat.mod_eq_of_lt (by omega)
    rw [hbm] at hmod
    exact hnotMem (hmod ▸ hb)

/-- The set `S₀(B)` of non-wrapped pairwise sums `x + y` of distinct elements `x, y ∈ B` with
`x + y < m`. -/
def foldedLowSums (m : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2 ∧ p.1 + p.2 < m)).image (fun p ↦ p.1 + p.2)

/-- The set `S₁(B)` of wrapped pairwise sum residues `x + y - m` of distinct elements `x, y ∈ B`
with `m < x + y`. -/
def foldedHighSums (m : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2 ∧ m < p.1 + p.2)).image (fun p ↦ p.1 + p.2 - m)

/-- The collision set `C(B) = S₀(B) ∩ S₁(B)` of residues occurring both as a low sum and as a
wrapped high sum of distinct pairs in `B`. -/
def foldedCollisions (m : ℕ) (B : Finset ℕ) : Finset ℕ :=
  foldedLowSums m B ∩ foldedHighSums m B

theorem foldedLowSums_def (m : ℕ) (B : Finset ℕ) :
    foldedLowSums m B =
      ((B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2 ∧ p.1 + p.2 < m)).image (fun p ↦ p.1 + p.2) := by
  rfl

theorem foldedHighSums_def (m : ℕ) (B : Finset ℕ) :
    foldedHighSums m B =
      ((B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2 ∧ m < p.1 + p.2)).image (fun p ↦ p.1 + p.2 - m) := by
  rfl

theorem foldedCollisions_def (m : ℕ) (B : Finset ℕ) :
    foldedCollisions m B = foldedLowSums m B ∩ foldedHighSums m B := by
  rfl

@[simp, grind =]
theorem mem_foldedLowSums {m r : ℕ} {B : Finset ℕ} :
    r ∈ foldedLowSums m B ↔ ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x + y < m ∧ x + y = r := by
  simp only [foldedLowSums_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hne, hlt⟩, hsum⟩
    exact ⟨x, hx, y, hy, hne, hlt, hsum⟩
  · rintro ⟨x, hx, y, hy, hne, hlt, hsum⟩
    exact ⟨x, y, ⟨⟨hx, hy⟩, hne, hlt⟩, hsum⟩

@[simp, grind =]
theorem mem_foldedHighSums {m r : ℕ} {B : Finset ℕ} :
    r ∈ foldedHighSums m B ↔ ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ m < x + y ∧ x + y - m = r := by
  simp only [foldedHighSums_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hne, hgt⟩, hsum⟩
    exact ⟨x, hx, y, hy, hne, hgt, hsum⟩
  · rintro ⟨x, hx, y, hy, hne, hgt, hsum⟩
    exact ⟨x, y, ⟨⟨hx, hy⟩, hne, hgt⟩, hsum⟩

@[simp, grind =]
theorem mem_foldedCollisions {m r : ℕ} {B : Finset ℕ} :
    r ∈ foldedCollisions m B ↔ r ∈ foldedLowSums m B ∧ r ∈ foldedHighSums m B := by
  exact Finset.mem_inter

/-- The low sum set `S₀(B)` is monotone with respect to `B`. -/
theorem foldedLowSums_mono {m : ℕ} {B' B : Finset ℕ} (h : B' ⊆ B) :
    foldedLowSums m B' ⊆ foldedLowSums m B := by
  intro r hr
  rcases mem_foldedLowSums.mp hr with ⟨x, hx, y, hy, hne, hlt, hsum⟩
  exact mem_foldedLowSums.mpr ⟨x, h hx, y, h hy, hne, hlt, hsum⟩

/-- The high sum set `S₁(B)` is monotone with respect to `B`. -/
theorem foldedHighSums_mono {m : ℕ} {B' B : Finset ℕ} (h : B' ⊆ B) :
    foldedHighSums m B' ⊆ foldedHighSums m B := by
  intro r hr
  rcases mem_foldedHighSums.mp hr with ⟨x, hx, y, hy, hne, hgt, hsum⟩
  exact mem_foldedHighSums.mpr ⟨x, h hx, y, h hy, hne, hgt, hsum⟩

/-- The collision set `C(B)` is monotone with respect to `B`. -/
theorem foldedCollisions_mono {m : ℕ} {B' B : Finset ℕ} (h : B' ⊆ B) :
    foldedCollisions m B' ⊆ foldedCollisions m B := by
  rw [foldedCollisions_def, foldedCollisions_def]
  exact Finset.inter_subset_inter (foldedLowSums_mono h) (foldedHighSums_mono h)

/-- For `B ⊆ [1, m - 1]`, every low sum lies in `[1, m - 1]`. -/
theorem foldedLowSums_subset_Icc {m : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedLowSums m B ⊆ Finset.Icc 1 (m - 1) := by
  intro r hr
  rcases mem_foldedLowSums.mp hr with ⟨x, hx, y, hy, -, hlt, rfl⟩
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  rw [Finset.mem_Icc]
  omega

/-- For `B ⊆ [1, m - 1]`, every wrapped high sum residue lies in `[1, m - 1]`. -/
theorem foldedHighSums_subset_Icc {m : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedHighSums m B ⊆ Finset.Icc 1 (m - 1) := by
  intro r hr
  rcases mem_foldedHighSums.mp hr with ⟨x, hx, y, hy, -, hgt, rfl⟩
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  rw [Finset.mem_Icc]
  omega

/-- For `B ⊆ [1, m - 1]`, every collision residue lies in `[1, m - 1]`. -/
theorem foldedCollisions_subset_Icc {m : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedCollisions m B ⊆ Finset.Icc 1 (m - 1) := by
  rw [foldedCollisions_def]
  exact Finset.inter_subset_left.trans (foldedLowSums_subset_Icc hB)

@[simp]
theorem foldedLowSums_empty (m : ℕ) : foldedLowSums m ∅ = ∅ := by
  simp [foldedLowSums_def]

@[simp]
theorem foldedHighSums_empty (m : ℕ) : foldedHighSums m ∅ = ∅ := by
  simp [foldedHighSums_def]

@[simp]
theorem foldedCollisions_empty (m : ℕ) : foldedCollisions m ∅ = ∅ := by
  simp [foldedCollisions_def]

/-- A set `B` of cardinality at most `1` has no distinct pairs and hence empty `S₀(B)`. -/
theorem foldedLowSums_eq_empty_of_card_le_one {m : ℕ} {B : Finset ℕ} (h : B.card ≤ 1) :
    foldedLowSums m B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rcases mem_foldedLowSums.mp hr with ⟨x, hx, y, hy, hne, -, -⟩
  exact hne (Finset.card_le_one.mp h x hx y hy)

/-- A set `B` of cardinality at most `1` has no distinct pairs and hence empty `S₁(B)`. -/
theorem foldedHighSums_eq_empty_of_card_le_one {m : ℕ} {B : Finset ℕ} (h : B.card ≤ 1) :
    foldedHighSums m B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rcases mem_foldedHighSums.mp hr with ⟨x, hx, y, hy, hne, -, -⟩
  exact hne (Finset.card_le_one.mp h x hx y hy)

/-- A set `B` of cardinality at most `1` has empty collision set `C(B)`. -/
theorem foldedCollisions_eq_empty_of_card_le_one {m : ℕ} {B : Finset ℕ} (h : B.card ≤ 1) :
    foldedCollisions m B = ∅ := by
  rw [foldedCollisions_def, foldedLowSums_eq_empty_of_card_le_one h, Finset.empty_inter]

/-- Interval reflection `-B = {m - b : b ∈ B}` of a finite set `B` inside `[1, m - 1]`. -/
def foldedReflect (m : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.image (fun b ↦ m - b)

theorem foldedReflect_def (m : ℕ) (B : Finset ℕ) :
    foldedReflect m B = B.image (fun b ↦ m - b) := by
  rfl

@[simp, grind =]
theorem mem_foldedReflect {m r : ℕ} {B : Finset ℕ} :
    r ∈ foldedReflect m B ↔ ∃ b ∈ B, m - b = r := by
  exact Finset.mem_image

@[simp]
theorem foldedReflect_empty (m : ℕ) : foldedReflect m ∅ = ∅ := by
  simp [foldedReflect_def]

/-- Reflection preserves containment in `[1, m - 1]`. -/
theorem foldedReflect_subset_Icc {m : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedReflect m B ⊆ Finset.Icc 1 (m - 1) := by
  intro r hr
  rcases mem_foldedReflect.mp hr with ⟨b, hb, rfl⟩
  have hbIcc := Finset.mem_Icc.mp (hB hb)
  rw [Finset.mem_Icc]
  omega

/-- Reflection `b ↦ m - b` preserves cardinality on subsets of `[1, m - 1]`. -/
theorem card_foldedReflect {m : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    (foldedReflect m B).card = B.card := by
  rw [foldedReflect_def]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  dsimp only at hxy
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  omega

/-- Reflection `b ↦ m - b` is an involution on subsets of `[1, m - 1]`. -/
theorem foldedReflect_foldedReflect {m : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedReflect m (foldedReflect m B) = B := by
  ext x
  simp only [mem_foldedReflect]
  constructor
  · rintro ⟨y, ⟨b, hb, rfl⟩, rfl⟩
    have hbIcc := Finset.mem_Icc.mp (hB hb)
    have hsub : m - (m - b) = b := by omega
    rwa [hsub]
  · intro hx
    have hxIcc := Finset.mem_Icc.mp (hB hx)
    exact ⟨m - x, ⟨x, hx, rfl⟩, by omega⟩

private lemma mod_eq_sub_of_le_of_lt {u m : ℕ} (h1 : m ≤ u) (h2 : u < m + m) :
    u % m = u - m := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- Reflection preserves the folded sum-freeness condition modulo `m` for `B ⊆ [1, m - 1]`. -/
theorem IsFoldedSumFree.foldedReflect {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) (hOK : IsFoldedSumFree m B) :
    IsFoldedSumFree m (foldedReflect m B) := by
  intro x' hx' y' hy' hne'
  rcases mem_foldedReflect.mp hx' with ⟨x, hx, rfl⟩
  rcases mem_foldedReflect.mp hy' with ⟨y, hy, rfl⟩
  have hxIcc := Finset.mem_Icc.mp (hB hx)
  have hyIcc := Finset.mem_Icc.mp (hB hy)
  have hxy : x ≠ y := fun h ↦ hne' (h ▸ rfl)
  have hsum_ne : x + y ≠ m := hOK.add_ne hx hy hxy
  refine ⟨by omega, fun b' hb' hmod ↦ ?_⟩
  rcases mem_foldedReflect.mp hb' with ⟨b, hb, rfl⟩
  have hbIcc := Finset.mem_Icc.mp (hB hb)
  have hbm : (m - b) % m = m - b := Nat.mod_eq_of_lt (by omega)
  have hbm_orig : b % m = b := Nat.mod_eq_of_lt (by omega)
  rcases Nat.lt_or_gt_of_ne hsum_ne with hlt | hgt
  · have hrefl_mod : (m - x + (m - y)) % m = m - (x + y) := by
      have h1 : m ≤ m - x + (m - y) := by omega
      have h2 : m - x + (m - y) < m + m := by omega
      rw [mod_eq_sub_of_le_of_lt h1 h2]
      omega
    rw [hrefl_mod, hbm] at hmod
    have hxy_eq : x + y = b := by omega
    exact hOK.mod_ne hx hy hxy hb (by rw [hxy_eq])
  · have hrefl_mod : (m - x + (m - y)) % m = m + m - (x + y) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have horig_mod : (x + y) % m = x + y - m :=
      mod_eq_sub_of_le_of_lt (by omega) (by omega)
    rw [hrefl_mod, hbm] at hmod
    have hxy_eq : x + y - m = b := by omega
    exact hOK.mod_ne hx hy hxy hb (by rw [horig_mod, hbm_orig, hxy_eq])

/-- Low sums of `-B` coincide with reflected high sums of `B` for `B ⊆ [1, m - 1]`. -/
theorem foldedLowSums_foldedReflect {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedLowSums m (foldedReflect m B) = foldedReflect m (foldedHighSums m B) := by
  ext r
  simp only [mem_foldedLowSums, mem_foldedReflect, mem_foldedHighSums]
  constructor
  · rintro ⟨x', ⟨x, hx, rfl⟩, y', ⟨y, hy, rfl⟩, hne', hlt, rfl⟩
    have hxIcc := Finset.mem_Icc.mp (hB hx)
    have hyIcc := Finset.mem_Icc.mp (hB hy)
    have hxy : x ≠ y := fun h ↦ hne' (h ▸ rfl)
    refine ⟨x + y - m, ⟨x, hx, y, hy, hxy, by omega, rfl⟩, by omega⟩
  · rintro ⟨s, ⟨x, hx, y, hy, hxy, hgt, rfl⟩, rfl⟩
    have hxIcc := Finset.mem_Icc.mp (hB hx)
    have hyIcc := Finset.mem_Icc.mp (hB hy)
    refine ⟨m - x, ⟨x, hx, rfl⟩, m - y, ⟨y, hy, rfl⟩, by omega, by omega, by omega⟩

/-- High sums of `-B` coincide with reflected low sums of `B` for `B ⊆ [1, m - 1]`. -/
theorem foldedHighSums_foldedReflect {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedHighSums m (foldedReflect m B) = foldedReflect m (foldedLowSums m B) := by
  have hB' : foldedReflect m B ⊆ Finset.Icc 1 (m - 1) := foldedReflect_subset_Icc hB
  have hlow := foldedLowSums_foldedReflect hB'
  rw [foldedReflect_foldedReflect hB] at hlow
  have hhigh_sub : foldedHighSums m (foldedReflect m B) ⊆ Finset.Icc 1 (m - 1) :=
    foldedHighSums_subset_Icc hB'
  calc
    foldedHighSums m (foldedReflect m B) =
        foldedReflect m (foldedReflect m (foldedHighSums m (foldedReflect m B))) :=
      (foldedReflect_foldedReflect hhigh_sub).symm
    _ = foldedReflect m (foldedLowSums m B) := by rw [← hlow]

/-- Collisions of `-B` coincide with reflected collisions of `B` for `B ⊆ [1, m - 1]`. -/
theorem foldedCollisions_foldedReflect {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    foldedCollisions m (foldedReflect m B) = foldedReflect m (foldedCollisions m B) := by
  ext r
  simp only [mem_foldedCollisions, foldedLowSums_foldedReflect hB,
    foldedHighSums_foldedReflect hB, mem_foldedReflect]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have haIcc := Finset.mem_Icc.mp (foldedHighSums_subset_Icc hB ha)
    have hbIcc := Finset.mem_Icc.mp (foldedLowSums_subset_Icc hB hb)
    have hab : b = a := by omega
    exact ⟨a, ⟨hab ▸ hb, ha⟩, rfl⟩
  · rintro ⟨a, ⟨ha_low, ha_high⟩, rfl⟩
    exact ⟨⟨a, ha_high, rfl⟩, ⟨a, ha_low, rfl⟩⟩

/-- Reflection preserves the number of folded collisions `|C(-B)| = |C(B)|` on `[1, m - 1]`. -/
theorem card_foldedCollisions_foldedReflect {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 (m - 1)) :
    (foldedCollisions m (foldedReflect m B)).card = (foldedCollisions m B).card := by
  rw [foldedCollisions_foldedReflect hB, card_foldedReflect (foldedCollisions_subset_Icc hB)]

/-! ### Section 3: Pivot folding sets -/

/-- The left coordinate set `X = {r : 1 ≤ r < h, r ∈ A}` around a pivot `h`. -/
def pivotLeft (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (h - 1)).filter (· ∈ A)

/-- The right coordinate set `Y = {r : 1 ≤ r < h, h + r ≤ N, h + r ∈ A}` around a pivot `h`
inside `[1, N]`. -/
def pivotRight (N : ℕ) (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (h - 1)).filter (fun r ↦ h + r ≤ N ∧ h + r ∈ A)

/-- The doubly-occupied coordinate set `B_h = X ∩ Y` around a pivot `h`. -/
def pivotBoth (N : ℕ) (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  pivotLeft A h ∩ pivotRight N A h

/-- The exterior coordinate set `E = [1, h - 1] \ (X ∪ Y)` around a pivot `h`. -/
def pivotExterior (N : ℕ) (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  Finset.Icc 1 (h - 1) \ (pivotLeft A h ∪ pivotRight N A h)

theorem pivotLeft_def (A : Finset ℕ) (h : ℕ) :
    pivotLeft A h = (Finset.Icc 1 (h - 1)).filter (· ∈ A) := by
  rfl

theorem pivotRight_def (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    pivotRight N A h = (Finset.Icc 1 (h - 1)).filter (fun r ↦ h + r ≤ N ∧ h + r ∈ A) := by
  rfl

theorem pivotBoth_def (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    pivotBoth N A h = pivotLeft A h ∩ pivotRight N A h := by
  rfl

theorem pivotExterior_def (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    pivotExterior N A h = Finset.Icc 1 (h - 1) \ (pivotLeft A h ∪ pivotRight N A h) := by
  rfl

@[simp, grind =]
theorem mem_pivotLeft {A : Finset ℕ} {h r : ℕ} :
    r ∈ pivotLeft A h ↔ 1 ≤ r ∧ r < h ∧ r ∈ A := by
  simp only [pivotLeft_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, hrh⟩, hrA⟩
    exact ⟨hr1, by omega, hrA⟩
  · rintro ⟨hr1, hrh, hrA⟩
    exact ⟨⟨hr1, by omega⟩, hrA⟩

@[simp, grind =]
theorem mem_pivotRight {N h r : ℕ} {A : Finset ℕ} :
    r ∈ pivotRight N A h ↔ 1 ≤ r ∧ r < h ∧ h + r ≤ N ∧ h + r ∈ A := by
  simp only [pivotRight_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, hrh⟩, hle, hhrA⟩
    exact ⟨hr1, by omega, hle, hhrA⟩
  · rintro ⟨hr1, hrh, hle, hhrA⟩
    exact ⟨⟨hr1, by omega⟩, hle, hhrA⟩

@[simp, grind =]
theorem mem_pivotBoth {N h r : ℕ} {A : Finset ℕ} :
    r ∈ pivotBoth N A h ↔ r ∈ pivotLeft A h ∧ r ∈ pivotRight N A h := by
  exact Finset.mem_inter

/-- Expanded membership criterion for `B_h`: `1 ≤ r < h`, `r ∈ A`, `h + r ≤ N`, and
`h + r ∈ A`. -/
theorem mem_pivotBoth_iff {N h r : ℕ} {A : Finset ℕ} :
    r ∈ pivotBoth N A h ↔ 1 ≤ r ∧ r < h ∧ r ∈ A ∧ h + r ≤ N ∧ h + r ∈ A := by
  simp only [mem_pivotBoth, mem_pivotLeft, mem_pivotRight]
  tauto

@[simp, grind =]
theorem mem_pivotExterior {N h r : ℕ} {A : Finset ℕ} :
    r ∈ pivotExterior N A h ↔
      1 ≤ r ∧ r < h ∧ r ∉ pivotLeft A h ∧ r ∉ pivotRight N A h := by
  simp only [pivotExterior_def, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨hr1, hrh⟩, hnL, hnR⟩
    exact ⟨hr1, by omega, hnL, hnR⟩
  · rintro ⟨hr1, hrh, hnL, hnR⟩
    exact ⟨⟨hr1, by omega⟩, hnL, hnR⟩

/-- Expanded membership criterion for `E`: `1 ≤ r < h`, `r ∉ A`, and `h + r ≤ N → h + r ∉ A`. -/
theorem mem_pivotExterior_iff {N h r : ℕ} {A : Finset ℕ} :
    r ∈ pivotExterior N A h ↔ 1 ≤ r ∧ r < h ∧ r ∉ A ∧ (h + r ≤ N → h + r ∉ A) := by
  simp only [mem_pivotExterior, mem_pivotLeft, mem_pivotRight]
  constructor
  · rintro ⟨hr1, hrh, hnL, hnR⟩
    exact ⟨hr1, hrh, fun hrA ↦ hnL ⟨hr1, hrh, hrA⟩,
      fun hle hhrA ↦ hnR ⟨hr1, hrh, hle, hhrA⟩⟩
  · rintro ⟨hr1, hrh, hnA, hnhrA⟩
    exact ⟨hr1, hrh, fun ⟨_, _, hrA⟩ ↦ hnA hrA,
      fun ⟨_, _, hle, hhrA⟩ ↦ hnhrA hle hhrA⟩

/-- Every element of `pivotLeft A h` lies in `[1, h - 1]`. -/
theorem pivotLeft_subset_Icc (A : Finset ℕ) (h : ℕ) :
    pivotLeft A h ⊆ Finset.Icc 1 (h - 1) := by
  rw [pivotLeft_def]
  exact Finset.filter_subset _ _

/-- Every element of `pivotRight N A h` lies in `[1, h - 1]`. -/
theorem pivotRight_subset_Icc (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    pivotRight N A h ⊆ Finset.Icc 1 (h - 1) := by
  rw [pivotRight_def]
  exact Finset.filter_subset _ _

/-- Every element of `pivotBoth N A h` lies in `[1, h - 1]`. -/
theorem pivotBoth_subset_Icc (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    pivotBoth N A h ⊆ Finset.Icc 1 (h - 1) := by
  rw [pivotBoth_def]
  exact Finset.inter_subset_left.trans (pivotLeft_subset_Icc A h)

/-- Every element of `pivotExterior N A h` lies in `[1, h - 1]`. -/
theorem pivotExterior_subset_Icc (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    pivotExterior N A h ⊆ Finset.Icc 1 (h - 1) := by
  rw [pivotExterior_def]
  exact Finset.sdiff_subset

/-- Inclusion-exclusion decomposition `|X| + |Y| = (h - 1 - |E|) + |B_h|` on `[1, h - 1]`. -/
theorem card_pivotLeft_add_card_pivotRight (N : ℕ) (A : Finset ℕ) (h : ℕ) :
    (pivotLeft A h).card + (pivotRight N A h).card =
      h - 1 - (pivotExterior N A h).card + (pivotBoth N A h).card := by
  have hunion_sub : pivotLeft A h ∪ pivotRight N A h ⊆ Finset.Icc 1 (h - 1) :=
    Finset.union_subset (pivotLeft_subset_Icc A h) (pivotRight_subset_Icc N A h)
  have hsdiff :
      (pivotExterior N A h).card =
        (Finset.Icc 1 (h - 1)).card - (pivotLeft A h ∪ pivotRight N A h).card := by
    rw [pivotExterior_def, Finset.card_sdiff, Finset.inter_eq_left.mpr hunion_sub]
  have hIcc : (Finset.Icc 1 (h - 1)).card = h - 1 := by
    rw [Nat.card_Icc]
    omega
  have hle : (pivotLeft A h ∪ pivotRight N A h).card ≤ h - 1 := by
    rw [← hIcc]
    exact Finset.card_le_card hunion_sub
  have hinter := Finset.card_union_add_card_inter (pivotLeft A h) (pivotRight N A h)
  rw [← pivotBoth_def] at hinter
  omega

end Papers.arxiv_2606_29361
