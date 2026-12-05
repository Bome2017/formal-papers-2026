module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 1 (Part 1): Boolean Lattice Chains, Maximal Chains, and Gap Vectors

This module formalizes the core definitions and permutation model of Section 1 of Nagy and Patkós,
*"Chain Covers in the Boolean Lattice"* (`arXiv:2606.29385`):

1. **Boolean lattice chains and covering (`Definition 1.1`)**:
   - Elements of the Boolean lattice $B_n = 2^{[n]}$ are represented canonically as
     `Finset (Fin n)` ordered by inclusion `(· ⊆ ·)`.
   - A chain in $B_n$ is a finite family `C : Finset (Finset (Fin n))` satisfying
     `IsBooleanChain n C` (`IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))`).
   - A chain `C` *covers* a chain `D` (`ChainCovers C D`) if `D ⊆ C`.
   - `strictChains n r` is the `Finset` of all strict $r$-term chains in $B_n$ (chains `D` in $B_n$
     with `#D = r`).
   - `IsChainCover n r 𝒞` holds when every `C ∈ 𝒞` is a chain in $B_n$ and every
     `D ∈ strictChains n r` is covered by some `C ∈ 𝒞`.
   - `chainCoverNumber n r` ($N(n, r)$) is the minimum cardinality `#𝒞` of a chain cover `𝒞` of all
     strict $r$-term chains in $B_n$.
2. **Maximal chains and permutation model (`chain_covers.tex:87-96`)**:
   - Every permutation `π : Equiv.Perm (Fin n)` determines a maximal chain
     `maximalChainOfPerm π : Finset (Finset (Fin n))` of cardinality $n + 1$, consisting of the
     initial segments `initialSegmentOfPerm π k` ($0 \le k \le n$) of cardinalities
     $0, 1, \ldots, n$.
   - Every chain in $B_n$ is covered by `maximalChainOfPerm (extendChainToPerm C)`
     (`chainCovers_maximalChainOfPerm_extendChainToPerm`), and `chainCoverNumber n r` equals the
     minimum cardinality of a set of permutations `ℱ : Finset (Equiv.Perm (Fin n))` whose maximal
     chains cover `strictChains n r` (`exists_isPermChainCover_card_eq_chainCoverNumber`).
3. **Admissible gap vectors, `layeredMax`, and Conjecture 1.3 (`chain_covers.tex:101-146`)**:
   - `admissibleGapVectors n r` ($\mathcal{A}_{n,r}$), `gapRank a j`, `chainsOfGapVector n a`
     ($\mathcal{P}_{\mathbf{a}}$), `chainOfPermGapVector a π`, `layeredMax n r` ($M(n, r)$),
     `FixedLengthChainCoverConjecture r` (Conjecture 1.3), and `TwoTermChainCoverQuestion`
     (Question 4.1).
-/

public section

open Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2606_29385

/-! ### 1.1 Chains, covering, and `N(n, r)` -/

/-- A subset `C : Finset (Finset (Fin n))` of the Boolean lattice $B_n = 2^{[n]}$ is a chain if its
elements are pairwise comparable under inclusion `(· ⊆ ·)`. -/
def IsBooleanChain (n : ℕ) (C : Finset (Finset (Fin n))) : Prop :=
  IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))

lemma isBooleanChain_def (n : ℕ) (C : Finset (Finset (Fin n))) :
    IsBooleanChain n C = IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) := by
  rfl

@[simp]
lemma isBooleanChain_iff {n : ℕ} {C : Finset (Finset (Fin n))} :
    IsBooleanChain n C ↔ IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) := by
  rfl

theorem isBooleanChain_iff_forall {n : ℕ} {C : Finset (Finset (Fin n))} :
    IsBooleanChain n C ↔ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → A ⊆ B ∨ B ⊆ A := by
  rfl

instance instDecidableIsBooleanChain (n : ℕ) (C : Finset (Finset (Fin n))) :
    Decidable (IsBooleanChain n C) :=
  decidable_of_iff (∀ A ∈ C, ∀ B ∈ C, A ≠ B → A ⊆ B ∨ B ⊆ A) isBooleanChain_iff_forall.symm

theorem isBooleanChain_empty (n : ℕ) : IsBooleanChain n ∅ := by
  simp [IsBooleanChain]

theorem isBooleanChain_singleton (n : ℕ) (A : Finset (Fin n)) : IsBooleanChain n {A} := by
  simp [IsBooleanChain]

theorem IsBooleanChain.subset {n : ℕ} {C D : Finset (Finset (Fin n))}
    (hC : IsBooleanChain n C) (hDC : D ⊆ C) : IsBooleanChain n D :=
  hC.mono (coe_subset.mpr hDC)

/-- Distinct elements of a chain in $B_n$ have strictly distinct cardinalities. -/
theorem IsBooleanChain.card_injOn {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanChain n C) : Set.InjOn Finset.card (C : Set (Finset (Fin n))) := by
  intro A hA B hB hcard
  by_contra hne
  rcases hC hA hB hne with hAB | hBA
  · exact hne (eq_of_subset_of_card_le hAB (le_of_eq hcard.symm))
  · exact hne (eq_of_subset_of_card_le hBA (le_of_eq hcard)).symm

/-- For elements `A, B` of a chain `C` in $B_n$, `A ⊆ B` holds if and only if `#A ≤ #B`. -/
theorem IsBooleanChain.subset_iff_card_le {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanChain n C) {A B : Finset (Fin n)} (hA : A ∈ C) (hB : B ∈ C) :
    A ⊆ B ↔ #A ≤ #B := by
  constructor
  · exact card_le_card
  · intro hle
    by_cases hAB : A = B
    · subst hAB
      exact Subset.rfl
    · rcases hC hA hB hAB with hsub | hsub
      · exact hsub
      · have heq := eq_of_subset_of_card_le hsub hle
        exact False.elim (hAB heq.symm)

/-- For elements `A, B` of a chain `C` in $B_n$, `A ⊂ B` holds if and only if `#A < #B`. -/
theorem IsBooleanChain.ssubset_iff_card_lt {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanChain n C) {A B : Finset (Fin n)} (hA : A ∈ C) (hB : B ∈ C) :
    A ⊂ B ↔ #A < #B := by
  constructor
  · exact card_lt_card
  · intro hlt
    rw [Finset.ssubset_iff_subset_ne, hC.subset_iff_card_le hA hB]
    refine ⟨le_of_lt hlt, ?_⟩
    rintro rfl
    exact lt_irrefl _ hlt

/-- Every chain `C` in $B_n$ has cardinality at most $n + 1$. -/
theorem IsBooleanChain.card_le {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsBooleanChain n C) : #C ≤ n + 1 := by
  have hinj : Set.InjOn Finset.card (C : Set (Finset (Fin n))) := hC.card_injOn
  have hsub : C.image Finset.card ⊆ range (n + 1) := by
    intro k hk
    rcases mem_image.mp hk with ⟨A, _, rfl⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact (card_le_univ A).trans (by simp)
  rw [← Finset.card_image_of_injOn hinj]
  exact (card_le_card hsub).trans (by simp)

/-- **Definition 1.1** (`chain_covers.tex:83-85`): A chain `C` in $B_n$ *covers* a chain `D` if
`D ⊆ C`. -/
def ChainCovers {n : ℕ} (C D : Finset (Finset (Fin n))) : Prop :=
  D ⊆ C

lemma chainCovers_def {n : ℕ} (C D : Finset (Finset (Fin n))) :
    ChainCovers C D = (D ⊆ C) := by
  rfl

@[simp]
lemma chainCovers_iff {n : ℕ} {C D : Finset (Finset (Fin n))} :
    ChainCovers C D ↔ D ⊆ C := by
  rfl

instance instDecidableChainCovers {n : ℕ} (C D : Finset (Finset (Fin n))) :
    Decidable (ChainCovers C D) :=
  inferInstanceAs (Decidable (D ⊆ C))

theorem chainCovers_refl {n : ℕ} (C : Finset (Finset (Fin n))) : ChainCovers C C :=
  Subset.rfl

theorem ChainCovers.trans {n : ℕ} {C₁ C₂ C₃ : Finset (Finset (Fin n))}
    (h₁₂ : ChainCovers C₁ C₂) (h₂₃ : ChainCovers C₂ C₃) : ChainCovers C₁ C₃ :=
  Subset.trans h₂₃ h₁₂

/-- The `Finset` of all strict $r$-term chains in $B_n$, i.e., chains `D` in $B_n$ with `#D = r`. -/
def strictChains (n r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.filter fun D : Finset (Finset (Fin n)) ↦ IsBooleanChain n D ∧ #D = r

lemma strictChains_def (n r : ℕ) :
    strictChains n r =
      univ.filter fun D : Finset (Finset (Fin n)) ↦ IsBooleanChain n D ∧ #D = r := by
  rfl

@[simp]
theorem mem_strictChains_iff {n r : ℕ} {D : Finset (Finset (Fin n))} :
    D ∈ strictChains n r ↔ IsBooleanChain n D ∧ #D = r := by
  simp [strictChains]

/-- A finite family `𝒞` of subsets of $B_n$ is a chain cover of strict $r$-term chains if every
member `C ∈ 𝒞` is a chain in $B_n$ and every strict $r$-term chain `D ∈ strictChains n r` is
covered by some `C ∈ 𝒞`. -/
def IsChainCover (n r : ℕ) (𝒞 : Finset (Finset (Finset (Fin n)))) : Prop :=
  (∀ C ∈ 𝒞, IsBooleanChain n C) ∧ ∀ D ∈ strictChains n r, ∃ C ∈ 𝒞, ChainCovers C D

lemma isChainCover_def (n r : ℕ) (𝒞 : Finset (Finset (Finset (Fin n)))) :
    IsChainCover n r 𝒞 =
      ((∀ C ∈ 𝒞, IsBooleanChain n C) ∧ ∀ D ∈ strictChains n r, ∃ C ∈ 𝒞, ChainCovers C D) := by
  rfl

@[simp]
lemma isChainCover_iff {n r : ℕ} {𝒞 : Finset (Finset (Finset (Fin n)))} :
    IsChainCover n r 𝒞 ↔
      (∀ C ∈ 𝒞, IsBooleanChain n C) ∧ ∀ D ∈ strictChains n r, ∃ C ∈ 𝒞, ChainCovers C D := by
  rfl

theorem IsChainCover.isBooleanChain {n r : ℕ} {𝒞 : Finset (Finset (Finset (Fin n)))}
    (h𝒞 : IsChainCover n r 𝒞) {C : Finset (Finset (Fin n))} (hC : C ∈ 𝒞) :
    IsBooleanChain n C :=
  h𝒞.1 C hC

theorem IsChainCover.exists_chainCovers {n r : ℕ} {𝒞 : Finset (Finset (Finset (Fin n)))}
    (h𝒞 : IsChainCover n r 𝒞) {D : Finset (Finset (Fin n))} (hD : D ∈ strictChains n r) :
    ∃ C ∈ 𝒞, ChainCovers C D :=
  h𝒞.2 D hD

/-- `strictChains n r` is always a chain cover of itself (covering each strict $r$-chain by
itself). -/
theorem isChainCover_strictChains (n r : ℕ) : IsChainCover n r (strictChains n r) := by
  refine ⟨fun C hC ↦ (mem_strictChains_iff.mp hC).1, fun D hD ↦ ⟨D, hD, Subset.rfl⟩⟩

/-- **Definition 1.1** (`chain_covers.tex:83-85`): $N(n, r)$ (`chainCoverNumber n r`), the minimum
number of chains in $B_n$ that cover every strict chain of size $r$. -/
noncomputable def chainCoverNumber (n r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ 𝒞 : Finset (Finset (Finset (Fin n))), IsChainCover n r 𝒞 ∧ #𝒞 = k}

lemma chainCoverNumber_def (n r : ℕ) :
    chainCoverNumber n r =
      sInf {k : ℕ | ∃ 𝒞 : Finset (Finset (Finset (Fin n))), IsChainCover n r 𝒞 ∧ #𝒞 = k} := by
  rfl

theorem chainCoverNumber_le_of_isChainCover {n r : ℕ}
    {𝒞 : Finset (Finset (Finset (Fin n)))} (h𝒞 : IsChainCover n r 𝒞) :
    chainCoverNumber n r ≤ #𝒞 :=
  Nat.sInf_le ⟨𝒞, h𝒞, rfl⟩

theorem exists_isChainCover_card_eq_chainCoverNumber (n r : ℕ) :
    ∃ 𝒞 : Finset (Finset (Finset (Fin n))),
      IsChainCover n r 𝒞 ∧ #𝒞 = chainCoverNumber n r := by
  have hne :
      {k : ℕ | ∃ 𝒞 : Finset (Finset (Finset (Fin n))), IsChainCover n r 𝒞 ∧ #𝒞 = k}.Nonempty :=
    ⟨#(strictChains n r), strictChains n r, isChainCover_strictChains n r, rfl⟩
  exact Nat.sInf_mem hne

theorem le_chainCoverNumber_iff {n r k : ℕ} :
    k ≤ chainCoverNumber n r ↔
      ∀ 𝒞 : Finset (Finset (Finset (Fin n))), IsChainCover n r 𝒞 → k ≤ #𝒞 := by
  constructor
  · intro hk 𝒞 h𝒞
    exact hk.trans (chainCoverNumber_le_of_isChainCover h𝒞)
  · intro h
    rcases exists_isChainCover_card_eq_chainCoverNumber n r with ⟨𝒞, h𝒞, hcard⟩
    rw [← hcard]
    exact h 𝒞 h𝒞

/-- Trivial one-by-one covering bound (`chain_covers.tex:156`): $N(n, r) \le T(n, r) =
|\text{strictChains } n\, r|$. -/
theorem chainCoverNumber_le_card_strictChains (n r : ℕ) :
    chainCoverNumber n r ≤ #(strictChains n r) :=
  chainCoverNumber_le_of_isChainCover (isChainCover_strictChains n r)

/-! ### 1.2 Maximal chains and the permutation model -/

/-- The initial segment $\{\pi(0), \ldots, \pi(k - 1)\} \subseteq [n]$ of cardinality $\min(k, n)$
associated to a permutation `π : Equiv.Perm (Fin n)` and level `k : ℕ`. -/
def initialSegmentOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (univ.filter fun i : Fin n ↦ i.1 < k).map π.toEmbedding

lemma initialSegmentOfPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    initialSegmentOfPerm π k =
      (univ.filter fun i : Fin n ↦ i.1 < k).map π.toEmbedding := by
  rfl

@[simp]
theorem mem_initialSegmentOfPerm_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ} {x : Fin n} :
    x ∈ initialSegmentOfPerm π k ↔ (π.symm x).1 < k := by
  simp only [initialSegmentOfPerm, mem_map, mem_filter, mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hik, rfl⟩
    simpa using hik
  · intro hx
    exact ⟨π.symm x, hx, by simp⟩

theorem initialSegmentOfPerm_mono {n : ℕ} (π : Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    initialSegmentOfPerm π j ⊆ initialSegmentOfPerm π k := by
  intro x hx
  rw [mem_initialSegmentOfPerm_iff] at hx ⊢
  exact lt_of_lt_of_le hx hjk

@[simp]
theorem initialSegmentOfPerm_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    initialSegmentOfPerm π 0 = ∅ := by
  ext x
  simp

@[simp]
theorem initialSegmentOfPerm_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    initialSegmentOfPerm π n = univ := by
  ext x
  simp [(π.symm x).isLt]

@[simp]
theorem card_initialSegmentOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    #(initialSegmentOfPerm π k) = k := by
  rw [initialSegmentOfPerm, card_map]
  have hbij : #(univ.filter fun i : Fin n ↦ i.1 < k) = #(range k) := by
    refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h) fun m hm ↦ ?_
    · rw [mem_filter] at hi
      exact mem_range.mpr hi.2
    · rw [mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm hk⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
  rw [hbij, card_range]

/-- The maximal chain
$\varnothing \subset \{\pi_1\} \subset \{\pi_1, \pi_2\} \subset \cdots \subset [n]$ in $B_n$
associated to a permutation `π : Equiv.Perm (Fin n)` (`chain_covers.tex:87-94`). -/
def maximalChainOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  (range (n + 1)).image (initialSegmentOfPerm π)

lemma maximalChainOfPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    maximalChainOfPerm π = (range (n + 1)).image (initialSegmentOfPerm π) := by
  rfl

@[simp]
theorem mem_maximalChainOfPerm_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {A : Finset (Fin n)} :
    A ∈ maximalChainOfPerm π ↔ ∃ k ≤ n, initialSegmentOfPerm π k = A := by
  simp only [maximalChainOfPerm, mem_image, mem_range, Nat.lt_succ_iff]

theorem initialSegmentOfPerm_mem_maximalChainOfPerm {n : ℕ} (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k ≤ n) : initialSegmentOfPerm π k ∈ maximalChainOfPerm π :=
  mem_maximalChainOfPerm_iff.mpr ⟨k, hk, rfl⟩

/-- `maximalChainOfPerm π` is a chain in $B_n$. -/
theorem isBooleanChain_maximalChainOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsBooleanChain n (maximalChainOfPerm π) := by
  intro A hA B hB _
  rcases mem_maximalChainOfPerm_iff.mp hA with ⟨j, _, rfl⟩
  rcases mem_maximalChainOfPerm_iff.mp hB with ⟨k, _, rfl⟩
  rcases le_total j k with hjk | hkj
  · exact Or.inl (initialSegmentOfPerm_mono π hjk)
  · exact Or.inr (initialSegmentOfPerm_mono π hkj)

/-- A set `A : Finset (Fin n)` belongs to `maximalChainOfPerm π` if and only if
`A = initialSegmentOfPerm π #A`. -/
theorem mem_maximalChainOfPerm_iff_eq_initialSegment {n : ℕ} {π : Equiv.Perm (Fin n)}
    {A : Finset (Fin n)} :
    A ∈ maximalChainOfPerm π ↔ initialSegmentOfPerm π #A = A := by
  constructor
  · intro hA
    rcases mem_maximalChainOfPerm_iff.mp hA with ⟨k, hk, rfl⟩
    rw [card_initialSegmentOfPerm π hk]
  · intro hA
    have hk : #A ≤ n := (card_le_univ A).trans (by simp)
    exact mem_maximalChainOfPerm_iff.mpr ⟨#A, hk, hA⟩

/-- `maximalChainOfPerm π` has cardinality $n + 1$. -/
@[simp]
theorem card_maximalChainOfPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    #(maximalChainOfPerm π) = n + 1 := by
  rw [maximalChainOfPerm, Finset.card_image_of_injOn, card_range]
  intro j hj k hk hjk
  rw [mem_coe, mem_range, Nat.lt_succ_iff] at hj hk
  have hcard := congrArg Finset.card hjk
  rwa [card_initialSegmentOfPerm π hj, card_initialSegmentOfPerm π hk] at hcard

/-- A chain `D` in $B_n$ is covered by `maximalChainOfPerm π` if and only if every `A ∈ D` is an
initial segment `initialSegmentOfPerm π #A`. -/
theorem chainCovers_maximalChainOfPerm_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {D : Finset (Finset (Fin n))} :
    ChainCovers (maximalChainOfPerm π) D ↔ ∀ A ∈ D, initialSegmentOfPerm π #A = A := by
  simp only [ChainCovers, subset_iff, mem_maximalChainOfPerm_iff_eq_initialSegment]

/-- For a family `C : Finset (Finset (Fin n))` and `x : Fin n`, `gapIndexOfChain C x` is the number
of sets `A ∈ C` not containing `x`. When `C` is a chain, `gapIndexOfChain C x` is the index of the
gap of `C` containing `x`. -/
def gapIndexOfChain {n : ℕ} (C : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  #(C.filter fun A ↦ x ∉ A)

lemma gapIndexOfChain_def {n : ℕ} (C : Finset (Finset (Fin n))) (x : Fin n) :
    gapIndexOfChain C x = #(C.filter fun A ↦ x ∉ A) := by
  rfl

theorem gapIndexOfChain_le_card {n : ℕ} (C : Finset (Finset (Fin n))) (x : Fin n) :
    gapIndexOfChain C x ≤ #C :=
  card_filter_le C _

/-- In a chain `C`, if `A ∈ C`, `x ∈ A`, and `y ∉ A`, then
`gapIndexOfChain C x < gapIndexOfChain C y`. -/
theorem IsBooleanChain.gapIndexOfChain_lt_of_mem_of_notMem {n : ℕ}
    {C : Finset (Finset (Fin n))} (hC : IsBooleanChain n C) {A : Finset (Fin n)} (hA : A ∈ C)
    {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A) :
    gapIndexOfChain C x < gapIndexOfChain C y := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro B hB
    rw [mem_filter] at hB ⊢
    refine ⟨hB.1, ?_⟩
    have hBA : B ⊆ A := by
      by_cases hBeq : B = A
      · subst hBeq
        exact Subset.rfl
      · rcases hC hB.1 hA hBeq with hsub | hsub
        · exact hsub
        · exact False.elim (hB.2 (hsub hx))
    exact fun hyB ↦ hy (hBA hyB)
  · intro hsub
    have hAy : A ∈ C.filter (fun B ↦ y ∉ B) := mem_filter.mpr ⟨hA, hy⟩
    have hAx := mem_filter.mp (hsub hAy)
    exact hAx.2 hx

/-- `ChainCovers (maximalChainOfPerm π) C` holds for a chain `C` if and only if
`gapIndexOfChain C ∘ π` is monotone on `Fin n`. -/
theorem IsBooleanChain.chainCovers_maximalChainOfPerm_iff_monotone {n : ℕ}
    {C : Finset (Finset (Fin n))} (hC : IsBooleanChain n C) (π : Equiv.Perm (Fin n)) :
    ChainCovers (maximalChainOfPerm π) C ↔ Monotone (gapIndexOfChain C ∘ π) := by
  constructor
  · intro hcov i j hij
    rw [chainCovers_maximalChainOfPerm_iff] at hcov
    refine card_le_card fun A hA ↦ ?_
    rw [mem_filter] at hA ⊢
    refine ⟨hA.1, ?_⟩
    have hAeq := hcov A hA.1
    have hni : ¬ (π.symm (π i)).1 < #A := by
      rw [← mem_initialSegmentOfPerm_iff, hAeq]
      exact hA.2
    simp only [Equiv.symm_apply_apply] at hni
    intro hmj
    rw [← hAeq, mem_initialSegmentOfPerm_iff, Equiv.symm_apply_apply] at hmj
    have hij' : i.1 ≤ j.1 := hij
    omega
  · intro hmono
    rw [chainCovers_maximalChainOfPerm_iff]
    intro A hA
    refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rw [mem_initialSegmentOfPerm_iff] at hx
      by_contra hxA
      have hcard_lt : #A < #(initialSegmentOfPerm π ((π.symm x).1 + 1)) := by
        have hsub : A ⊆ initialSegmentOfPerm π ((π.symm x).1 + 1) := by
          intro z hz
          rw [mem_initialSegmentOfPerm_iff]
          by_contra hzx
          have hle : π.symm x ≤ π.symm z := Nat.le_of_not_lt fun hlt ↦ hzx (Nat.lt_succ_of_lt hlt)
          have hgap := hmono hle
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hgap
          exact not_lt_of_ge hgap (hC.gapIndexOfChain_lt_of_mem_of_notMem hA hz hxA)
        have hssub : A ⊂ initialSegmentOfPerm π ((π.symm x).1 + 1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          have hxmem : x ∈ initialSegmentOfPerm π ((π.symm x).1 + 1) := by
            rw [mem_initialSegmentOfPerm_iff]
            exact Nat.lt_succ_self _
          rw [← heq] at hxmem
          exact hxA hxmem
        exact card_lt_card hssub
      have hk : (π.symm x).1 + 1 ≤ n := (π.symm x).isLt
      rw [card_initialSegmentOfPerm π hk] at hcard_lt
      omega
    · have hk : #A ≤ n := (card_le_univ A).trans (by simp)
      rw [card_initialSegmentOfPerm π hk]

/-- Canonical permutation extending a chain `C` in $B_n$ to a maximal chain, obtained by sorting
elements of `Fin n` by `gapIndexOfChain C` via `Tuple.sort` (`chain_covers.tex:87`). -/
def extendChainToPerm {n : ℕ} (C : Finset (Finset (Fin n))) : Equiv.Perm (Fin n) :=
  Tuple.sort (gapIndexOfChain C)

lemma extendChainToPerm_def {n : ℕ} (C : Finset (Finset (Fin n))) :
    extendChainToPerm C = Tuple.sort (gapIndexOfChain C) := by
  rfl

/-- Every chain `C` in $B_n$ is covered by the maximal chain
`maximalChainOfPerm (extendChainToPerm C)` (`chain_covers.tex:87-95`). -/
theorem IsBooleanChain.chainCovers_maximalChainOfPerm_extendChainToPerm {n : ℕ}
    {C : Finset (Finset (Fin n))} (hC : IsBooleanChain n C) :
    ChainCovers (maximalChainOfPerm (extendChainToPerm C)) C := by
  rw [hC.chainCovers_maximalChainOfPerm_iff_monotone]
  exact Tuple.monotone_sort (gapIndexOfChain C)

/-- A set of permutations `ℱ : Finset (Equiv.Perm (Fin n))` covers all strict $r$-term chains in
$B_n$ if for every `D ∈ strictChains n r` there exists `π ∈ ℱ` such that `maximalChainOfPerm π`
covers `D`. -/
def IsPermChainCover (n r : ℕ) (ℱ : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ D ∈ strictChains n r, ∃ π ∈ ℱ, ChainCovers (maximalChainOfPerm π) D

lemma isPermChainCover_def (n r : ℕ) (ℱ : Finset (Equiv.Perm (Fin n))) :
    IsPermChainCover n r ℱ =
      (∀ D ∈ strictChains n r, ∃ π ∈ ℱ, ChainCovers (maximalChainOfPerm π) D) := by
  rfl

@[simp]
lemma isPermChainCover_iff {n r : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))} :
    IsPermChainCover n r ℱ ↔
      ∀ D ∈ strictChains n r, ∃ π ∈ ℱ, ChainCovers (maximalChainOfPerm π) D := by
  rfl

theorem IsPermChainCover.isChainCover_image {n r : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ : IsPermChainCover n r ℱ) :
    IsChainCover n r (ℱ.image maximalChainOfPerm) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    rcases mem_image.mp hC with ⟨π, _, rfl⟩
    exact isBooleanChain_maximalChainOfPerm π
  · intro D hD
    rcases hℱ D hD with ⟨π, hπ, hcov⟩
    exact ⟨maximalChainOfPerm π, mem_image_of_mem _ hπ, hcov⟩

theorem chainCoverNumber_le_of_isPermChainCover {n r : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ : IsPermChainCover n r ℱ) :
    chainCoverNumber n r ≤ #ℱ :=
  (chainCoverNumber_le_of_isChainCover hℱ.isChainCover_image).trans card_image_le

/-- Every chain cover `𝒞` of strict $r$-term chains induces a permutation cover
`𝒞.image extendChainToPerm` of cardinality at most `#𝒞`. -/
theorem IsChainCover.isPermChainCover_image_extendChainToPerm {n r : ℕ}
    {𝒞 : Finset (Finset (Finset (Fin n)))} (h𝒞 : IsChainCover n r 𝒞) :
    IsPermChainCover n r (𝒞.image extendChainToPerm) := by
  intro D hD
  rcases h𝒞.2 D hD with ⟨C, hC, hcov⟩
  refine ⟨extendChainToPerm C, mem_image_of_mem _ hC, ?_⟩
  exact ChainCovers.trans (h𝒞.1 C hC).chainCovers_maximalChainOfPerm_extendChainToPerm hcov

/-- The minimum chain cover number $N(n, r)$ is attained by a family of permutations
`ℱ : Finset (Equiv.Perm (Fin n))` (`chain_covers.tex:87-96`). -/
theorem exists_isPermChainCover_card_eq_chainCoverNumber (n r : ℕ) :
    ∃ ℱ : Finset (Equiv.Perm (Fin n)),
      IsPermChainCover n r ℱ ∧ #ℱ = chainCoverNumber n r := by
  rcases exists_isChainCover_card_eq_chainCoverNumber n r with ⟨𝒞, h𝒞, hcard⟩
  refine ⟨𝒞.image extendChainToPerm, h𝒞.isPermChainCover_image_extendChainToPerm, ?_⟩
  apply le_antisymm
  · exact card_image_le.trans (le_of_eq hcard)
  · exact chainCoverNumber_le_of_isPermChainCover h𝒞.isPermChainCover_image_extendChainToPerm

theorem le_chainCoverNumber_iff_forall_isPermChainCover {n r k : ℕ} :
    k ≤ chainCoverNumber n r ↔
      ∀ ℱ : Finset (Equiv.Perm (Fin n)), IsPermChainCover n r ℱ → k ≤ #ℱ := by
  constructor
  · intro hk ℱ hℱ
    exact hk.trans (chainCoverNumber_le_of_isPermChainCover hℱ)
  · intro h
    rcases exists_isPermChainCover_card_eq_chainCoverNumber n r with ⟨ℱ, hℱ, hcard⟩
    rw [← hcard]
    exact h ℱ hℱ

/-! ### 1.3 Admissible gap vectors, `layeredMax`, and Conjecture 1.3 -/

/-- A vector `a : Fin (r + 1) → ℕ` is an admissible gap vector in $\mathcal{A}_{n,r}$
(`chain_covers.tex:120`) if $a_0 + \cdots + a_r = n$ and $a_i \ge 1$ for all $1 \le i \le r - 1$. -/
def IsAdmissibleGapVector (n r : ℕ) (a : Fin (r + 1) → ℕ) : Prop :=
  (∑ i : Fin (r + 1), a i = n) ∧ ∀ i : Fin (r + 1), 0 < i.1 → i.1 < r → 1 ≤ a i

lemma isAdmissibleGapVector_def (n r : ℕ) (a : Fin (r + 1) → ℕ) :
    IsAdmissibleGapVector n r a =
      ((∑ i : Fin (r + 1), a i = n) ∧ ∀ i : Fin (r + 1), 0 < i.1 → i.1 < r → 1 ≤ a i) := by
  rfl

@[simp]
lemma isAdmissibleGapVector_iff {n r : ℕ} {a : Fin (r + 1) → ℕ} :
    IsAdmissibleGapVector n r a ↔
      (∑ i : Fin (r + 1), a i = n) ∧ ∀ i : Fin (r + 1), 0 < i.1 → i.1 < r → 1 ≤ a i := by
  rfl

theorem IsAdmissibleGapVector.sum_eq {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) : ∑ i : Fin (r + 1), a i = n :=
  ha.1

theorem IsAdmissibleGapVector.one_le {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) (i : Fin (r + 1)) (hi0 : 0 < i.1) (hir : i.1 < r) :
    1 ≤ a i :=
  ha.2 i hi0 hir

theorem initialSegmentOfPerm_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) (k : ℕ) :
    initialSegmentOfPerm (π * σ) k = (initialSegmentOfPerm σ k).map π.toEmbedding := by
  ext x
  simp only [mem_initialSegmentOfPerm_iff, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hx
    refine ⟨π.symm x, ?_, by simp⟩
    simpa [Equiv.Perm.mul_def] using hx
  · rintro ⟨y, hy, rfl⟩
    simpa [Equiv.Perm.mul_def] using hy

/-- The `Finset` $\mathcal{A}_{n,r}$ (`admissibleGapVectors n r`) of all admissible gap vectors for
$(n, r)$ (`chain_covers.tex:120`). -/
def admissibleGapVectors (n r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (r + 1) ↦ range (n + 1)).filter fun a ↦
    (∑ i : Fin (r + 1), a i = n) ∧ ∀ i : Fin (r + 1), 0 < i.1 → i.1 < r → 1 ≤ a i

lemma admissibleGapVectors_def (n r : ℕ) :
    admissibleGapVectors n r =
      (Fintype.piFinset fun _ : Fin (r + 1) ↦ range (n + 1)).filter fun a ↦
        (∑ i : Fin (r + 1), a i = n) ∧ ∀ i : Fin (r + 1), 0 < i.1 → i.1 < r → 1 ≤ a i := by
  rfl

@[simp]
theorem mem_admissibleGapVectors_iff {n r : ℕ} {a : Fin (r + 1) → ℕ} :
    a ∈ admissibleGapVectors n r ↔ IsAdmissibleGapVector n r a := by
  simp only [admissibleGapVectors, mem_filter, Fintype.mem_piFinset, mem_range,
    Nat.lt_succ_iff, IsAdmissibleGapVector, and_iff_right_iff_imp]
  intro h i
  rw [← h.1]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- The $j$-th chain-member rank $s_j(\mathbf{a}) = \sum_{i \le j} a_i$ ($0 \le j < r$) determined
by a gap vector `a : Fin (r + 1) → ℕ` (`chain_covers.tex:109-115`). -/
def gapRank {r : ℕ} (a : Fin (r + 1) → ℕ) (j : Fin r) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin (r + 1) ↦ i.1 ≤ j.1), a i

lemma gapRank_def {r : ℕ} (a : Fin (r + 1) → ℕ) (j : Fin r) :
    gapRank a j = ∑ i ∈ univ.filter (fun i : Fin (r + 1) ↦ i.1 ≤ j.1), a i := by
  rfl

theorem gapRank_le_sum {r : ℕ} (a : Fin (r + 1) → ℕ) (j : Fin r) :
    gapRank a j ≤ ∑ i : Fin (r + 1), a i :=
  sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem IsAdmissibleGapVector.gapRank_le {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) (j : Fin r) :
    gapRank a j ≤ n := by
  rw [← ha.1]
  exact gapRank_le_sum a j

/-- For an admissible gap vector `a ∈ admissibleGapVectors n r`, `gapRank a : Fin r → ℕ` is
strictly increasing. -/
theorem IsAdmissibleGapVector.strictMono_gapRank {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) : StrictMono (gapRank a) := by
  intro j₁ j₂ hj
  have hj' : j₁.1 < j₂.1 := hj
  set s₁ := univ.filter (fun i : Fin (r + 1) ↦ i.1 ≤ j₁.1)
  set s₂ := univ.filter (fun i : Fin (r + 1) ↦ i.1 ≤ j₂.1)
  have hsub : s₁ ⊆ s₂ := by
    intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, le_trans hi.2 (le_of_lt hj')⟩
  let i₂ : Fin (r + 1) := ⟨j₂.1, lt_trans j₂.isLt (Nat.lt_succ_self r)⟩
  have hi₂_mem : i₂ ∈ s₂ \ s₁ := by
    rw [mem_sdiff, mem_filter, mem_filter]
    refine ⟨⟨mem_univ _, le_rfl⟩, ?_⟩
    simp [i₂, not_le.mpr hj']
  have hi₂_pos : 1 ≤ a i₂ := ha.2 i₂ (lt_of_le_of_lt (Nat.zero_le _) hj') j₂.isLt
  have hsum : (∑ i ∈ s₂ \ s₁, a i) + gapRank a j₁ = gapRank a j₂ :=
    sum_sdiff hsub
  have hle : a i₂ ≤ ∑ i ∈ s₂ \ s₁, a i :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₂_mem
  omega

/-- The set $\mathcal{P}_{\mathbf{a}}$ (`chainsOfGapVector n a`) of strict $r$-term chains in $B_n$
having gap vector `a : Fin (r + 1) → ℕ` (`chain_covers.tex:264`). -/
def chainsOfGapVector (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) :
    Finset (Finset (Finset (Fin n))) :=
  (strictChains n r).filter fun D ↦ D.image Finset.card = univ.image (gapRank a)

lemma chainsOfGapVector_def (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) :
    chainsOfGapVector n a =
      (strictChains n r).filter fun D ↦ D.image Finset.card = univ.image (gapRank a) := by
  rfl

@[simp]
theorem mem_chainsOfGapVector_iff {n r : ℕ} {a : Fin (r + 1) → ℕ}
    {D : Finset (Finset (Fin n))} :
    D ∈ chainsOfGapVector n a ↔
      IsBooleanChain n D ∧ #D = r ∧ D.image Finset.card = univ.image (gapRank a) := by
  simp [chainsOfGapVector, and_assoc]

theorem chainsOfGapVector_subset_strictChains (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) :
    chainsOfGapVector n a ⊆ strictChains n r :=
  filter_subset _ _

/-- Every chain `C` in $B_n$ covers at most one chain `D ∈ chainsOfGapVector n a`
(`chain_covers.tex:134, 389`). -/
theorem IsBooleanChain.eq_of_mem_chainsOfGapVector_of_chainCovers {n r : ℕ}
    {C D₁ D₂ : Finset (Finset (Fin n))} {a : Fin (r + 1) → ℕ}
    (hC : IsBooleanChain n C) (hD₁ : D₁ ∈ chainsOfGapVector n a)
    (hD₂ : D₂ ∈ chainsOfGapVector n a) (hcov₁ : ChainCovers C D₁) (hcov₂ : ChainCovers C D₂) :
    D₁ = D₂ := by
  rcases mem_chainsOfGapVector_iff.mp hD₁ with ⟨_, _, himg₁⟩
  rcases mem_chainsOfGapVector_iff.mp hD₂ with ⟨_, _, himg₂⟩
  ext A
  constructor
  · intro hA₁
    have hcard : #A ∈ D₂.image Finset.card := by
      rw [himg₂, ← himg₁]
      exact mem_image_of_mem _ hA₁
    rcases mem_image.mp hcard with ⟨B, hB₂, hBA⟩
    have hAB : A = B := hC.card_injOn (hcov₁ hA₁) (hcov₂ hB₂) hBA.symm
    rwa [hAB]
  · intro hA₂
    have hcard : #A ∈ D₁.image Finset.card := by
      rw [himg₁, ← himg₂]
      exact mem_image_of_mem _ hA₂
    rcases mem_image.mp hcard with ⟨B, hB₁, hBA⟩
    have hAB : A = B := hC.card_injOn (hcov₂ hA₂) (hcov₁ hB₁) hBA.symm
    rwa [hAB]

/-- The unique strict $r$-chain with gap vector `a` covered by `maximalChainOfPerm π`
(`chain_covers.tex:134, 389`). -/
def chainOfPermGapVector {n r : ℕ} (a : Fin (r + 1) → ℕ) (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) :=
  univ.image fun j : Fin r ↦ initialSegmentOfPerm π (gapRank a j)

lemma chainOfPermGapVector_def {n r : ℕ} (a : Fin (r + 1) → ℕ) (π : Equiv.Perm (Fin n)) :
    chainOfPermGapVector a π =
      univ.image fun j : Fin r ↦ initialSegmentOfPerm π (gapRank a j) := by
  rfl

theorem chainCovers_maximalChainOfPerm_chainOfPermGapVector {n r : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a) (π : Equiv.Perm (Fin n)) :
    ChainCovers (maximalChainOfPerm π) (chainOfPermGapVector a π) := by
  intro A hA
  rcases mem_image.mp hA with ⟨j, _, rfl⟩
  exact initialSegmentOfPerm_mem_maximalChainOfPerm π (ha.gapRank_le j)

theorem IsAdmissibleGapVector.chainOfPermGapVector_mem_chainsOfGapVector {n r : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a) (π : Equiv.Perm (Fin n)) :
    chainOfPermGapVector a π ∈ chainsOfGapVector n a := by
  have hcov := chainCovers_maximalChainOfPerm_chainOfPermGapVector ha π
  have hchain : IsBooleanChain n (chainOfPermGapVector a π) :=
    (isBooleanChain_maximalChainOfPerm π).subset hcov
  have hinj : Function.Injective (fun j : Fin r ↦ initialSegmentOfPerm π (gapRank a j)) := by
    intro j₁ j₂ h
    have hcard := congrArg Finset.card h
    rw [card_initialSegmentOfPerm π (ha.gapRank_le j₁),
      card_initialSegmentOfPerm π (ha.gapRank_le j₂)] at hcard
    exact ha.strictMono_gapRank.injective hcard
  rw [mem_chainsOfGapVector_iff]
  refine ⟨hchain, ?_, ?_⟩
  · rw [chainOfPermGapVector, card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [chainOfPermGapVector, image_image]
    refine image_congr fun j _ ↦ ?_
    exact card_initialSegmentOfPerm π (ha.gapRank_le j)

/-- For `a ∈ admissibleGapVectors n r` and `D ∈ chainsOfGapVector n a`, `maximalChainOfPerm π`
covers `D` if and only if `chainOfPermGapVector a π = D`. -/
theorem IsAdmissibleGapVector.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector
    {n r : ℕ} {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a)
    {D : Finset (Finset (Fin n))} (hD : D ∈ chainsOfGapVector n a) (π : Equiv.Perm (Fin n)) :
    ChainCovers (maximalChainOfPerm π) D ↔ chainOfPermGapVector a π = D := by
  constructor
  · intro hcov
    exact (isBooleanChain_maximalChainOfPerm π).eq_of_mem_chainsOfGapVector_of_chainCovers
      (ha.chainOfPermGapVector_mem_chainsOfGapVector π) hD
      (chainCovers_maximalChainOfPerm_chainOfPermGapVector ha π) hcov
  · rintro rfl
    exact chainCovers_maximalChainOfPerm_chainOfPermGapVector ha π

/-- $M(n, r) := \max_{\mathbf{a} \in \mathcal{A}_{n,r}} \binom{n}{a_0, \ldots, a_r}$
(`layeredMax n r`, `chain_covers.tex:52-56, 122`). -/
def layeredMax (n r : ℕ) : ℕ :=
  (admissibleGapVectors n r).sup fun a ↦ Nat.multinomial univ a

lemma layeredMax_def (n r : ℕ) :
    layeredMax n r = (admissibleGapVectors n r).sup fun a ↦ Nat.multinomial univ a := by
  rfl

theorem multinomial_le_layeredMax {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) :
    Nat.multinomial univ a ≤ layeredMax n r :=
  le_sup (f := fun b ↦ Nat.multinomial univ b) (mem_admissibleGapVectors_iff.mpr ha)

/-- **Conjecture 1.3** (`\label{conj:fixed-r}`, `chain_covers.tex:141-146`): For a fixed integer
$r \ge 1$, the chain cover number satisfies $N(n, r) = (1 + o(1)) M(n, r)$ as $n \to \infty$, i.e.,
$\lim_{n \to \infty} \frac{N(n, r)}{M(n, r)} = 1$. -/
def FixedLengthChainCoverConjecture (r : ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (chainCoverNumber n r : ℝ) / (layeredMax n r : ℝ))
    Filter.atTop (𝓝 1)

lemma fixedLengthChainCoverConjecture_def (r : ℕ) :
    FixedLengthChainCoverConjecture r =
      Filter.Tendsto (fun n : ℕ ↦ (chainCoverNumber n r : ℝ) / (layeredMax n r : ℝ))
        Filter.atTop (𝓝 1) := by
  rfl

@[simp]
lemma fixedLengthChainCoverConjecture_iff {r : ℕ} :
    FixedLengthChainCoverConjecture r ↔
      Filter.Tendsto (fun n : ℕ ↦ (chainCoverNumber n r : ℝ) / (layeredMax n r : ℝ))
        Filter.atTop (𝓝 1) := by
  rfl

/-- **Question 4.1** (`chain_covers.tex:814-824`): The $r = 2$ case of Conjecture 1.3 asking
whether $N(n, 2) = (1 + o(1)) M(n, 2)$ as $n \to \infty$. -/
def TwoTermChainCoverQuestion : Prop :=
  FixedLengthChainCoverConjecture 2

lemma twoTermChainCoverQuestion_def :
    TwoTermChainCoverQuestion = FixedLengthChainCoverConjecture 2 := by
  rfl

@[simp]
lemma twoTermChainCoverQuestion_iff :
    TwoTermChainCoverQuestion ↔ FixedLengthChainCoverConjecture 2 := by
  rfl

end Papers.arxiv_2606_29385

end
