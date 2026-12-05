module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.ForkFree
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_30336.Traces

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Two-Layer $r$-Fork-Free Family Construction $\mathcal{F}_a(\boldsymbol{m}, X)$

This module formalizes the set-family construction $\mathcal{F}_a(\boldsymbol{m}, X)$ and Lemma 2.1
from Section 2 (Construction) of Yiyan Zhan, Mei Lu, and Xiamiao Zhao, *The second-order term for
the largest $r$-fork-free families* (`arXiv:2609.30336v1`):

1. **Modular sum map and parts**: `sigmaMap` ($\sigma(A) = \sum_{x \in A} \iota(x) \in
   \mathbb{Z}/n\mathbb{Z}$), the three pairwise disjoint parts `forkPartA` ($\mathcal{A}$),
   `forkPartB` ($\mathcal{B}$), and `forkPartC` ($\mathcal{C}_a$), and their union `forkFamily`
   ($\mathcal{F}_a(\boldsymbol{m}, X)$).
2. **Strict-superset degree bound and $r$-fork-freeness (Lemma 2.1)**:
   `card_filter_ssubset_forkFamily_lt`, `not_exists_ssubset_forkFamily`, and the canonical carrier
   bridges `isForkFree_forkFamily` and `card_forkFamily_le_forkFreeEx`.
3. **Case 1 sub-block formalization note witness**: `exists_case_one_subblock_missing_lt`
   witnessing for $r = 2$, $n = 6$, $\boldsymbol{m} = (2, 2)$ that $\delta_j((A \cup \{x\})
   \cap X)$ can drop to $r - 1 < r$ when $j < i$ and $x \in X_j \setminus A$, while
   $(A \cup \{x\}) \cap X \notin \mathcal{U} \cup \mathcal{V}$ still holds.

## Main declarations

- `Papers.arxiv_2609_30336.sigmaMap`, `Papers.arxiv_2609_30336.forkPartA`,
  `Papers.arxiv_2609_30336.forkPartB`, `Papers.arxiv_2609_30336.forkPartC`,
  `Papers.arxiv_2609_30336.forkFamily`, `Papers.arxiv_2609_30336.disjoint_forkPartA_forkPartB`,
  `Papers.arxiv_2609_30336.disjoint_forkPartA_forkPartC`,
  `Papers.arxiv_2609_30336.disjoint_forkPartB_forkPartC`,
  `Papers.arxiv_2609_30336.card_forkFamily`:
  modular sum map $\sigma$ and the three-part construction $\mathcal{F}_a(\boldsymbol{m}, X)$.
- `Papers.arxiv_2609_30336.exists_index_filter_ssubset_forkFamily_eq`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_eq_of_notMem_traceV`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_le_of_mem_traceV`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_le`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_lt`,
  `Papers.arxiv_2609_30336.not_exists_ssubset_forkFamily`,
  `Papers.arxiv_2609_30336.isForkFree_forkFamily`,
  `Papers.arxiv_2609_30336.card_forkFamily_le_forkFreeEx`:
  strict-superset degree bounds and $r$-fork-freeness of $\mathcal{F}_a(\boldsymbol{m}, X)$.
- `Papers.arxiv_2609_30336.exists_case_one_subblock_missing_lt`:
  concrete `r = 2, n = 6, m = [2, 2]` formalization note witness for Case 1.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- Equations (2) and (3) (lines 210–236):
  `Papers.arxiv_2609_30336.sigmaMap`, `Papers.arxiv_2609_30336.forkPartA`,
  `Papers.arxiv_2609_30336.forkPartB`, `Papers.arxiv_2609_30336.forkPartC`,
  `Papers.arxiv_2609_30336.forkFamily`, `Papers.arxiv_2609_30336.disjoint_forkPartA_forkPartB`,
  `Papers.arxiv_2609_30336.disjoint_forkPartA_forkPartC`,
  `Papers.arxiv_2609_30336.disjoint_forkPartB_forkPartC`,
  `Papers.arxiv_2609_30336.card_forkFamily`.
- Lemma 2.1 (lines 237–293):
  `Papers.arxiv_2609_30336.exists_index_filter_ssubset_forkFamily_eq`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_eq_of_notMem_traceV`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_le_of_mem_traceV`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_le`,
  `Papers.arxiv_2609_30336.card_filter_ssubset_forkFamily_lt`,
  `Papers.arxiv_2609_30336.not_exists_ssubset_forkFamily`,
  `Papers.arxiv_2609_30336.isForkFree_forkFamily`,
  `Papers.arxiv_2609_30336.card_forkFamily_le_forkFreeEx`.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset Function

/-! ### Modular sum map and two-layer construction $\mathcal{F}_a(\boldsymbol{m}, X)$ -/

section FamilyConstruction

/-- Modular sum map $\sigma(A) = \sum_{x \in A} \iota(x) \in \mathbb{Z}/n\mathbb{Z}$ associated to
a bijection $\iota : \mathrm{Fin}\,n \simeq \mathbb{Z}/n\mathbb{Z}$. -/
def sigmaMap {n : ℕ} (ι : Fin n ≃ ZMod n) (A : Finset (Fin n)) : ZMod n :=
  ∑ x ∈ A, ι x

/-- Definitional unfolding of `sigmaMap`. -/
theorem sigmaMap_def {n : ℕ} (ι : Fin n ≃ ZMod n) (A : Finset (Fin n)) :
    sigmaMap ι A = ∑ x ∈ A, ι x := by
  rw [sigmaMap]

/-- Modular sum of the empty set is $0$. -/
@[simp, grind =]
lemma sigmaMap_empty {n : ℕ} (ι : Fin n ≃ ZMod n) : sigmaMap ι ∅ = 0 := by
  simp [sigmaMap]

/-- Modular sum of a singleton `{x}` equals `ι x`. -/
@[simp, grind =]
lemma sigmaMap_singleton {n : ℕ} (ι : Fin n ≃ ZMod n) (x : Fin n) :
    sigmaMap ι {x} = ι x := by
  simp [sigmaMap]

/-- Inserting a fresh element $x \notin A$ adds $\iota(x)$ to $\sigma(A)$. -/
theorem sigmaMap_insert {n : ℕ} (ι : Fin n ≃ ZMod n) {x : Fin n} {A : Finset (Fin n)}
    (hx : x ∉ A) : sigmaMap ι (insert x A) = ι x + sigmaMap ι A := by
  rw [sigmaMap_def, sigmaMap_def, sum_insert hx]

/-- Lower-layer component
$\mathcal{A} = \{A \subseteq \mathrm{Fin}\,n : |A| = h - 1,\ A \cap X \notin \mathcal{U}\}$. -/
def forkPartA (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard (middleHeight n - 1)).filter fun A ↦
    A ∩ blockUnion X ∉ traceU r X

/-- Definitional unfolding of `forkPartA`. -/
theorem forkPartA_def (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) :
    forkPartA r X =
      ((univ : Finset (Fin n)).powersetCard (middleHeight n - 1)).filter fun A ↦
        A ∩ blockUnion X ∉ traceU r X := by
  rw [forkPartA]

/-- Membership characterization for `forkPartA`. -/
@[simp, grind =]
lemma mem_forkPartA {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)} {A : Finset (Fin n)} :
    A ∈ forkPartA r X ↔ #A = middleHeight n - 1 ∧ A ∩ blockUnion X ∉ traceU r X := by
  simp [forkPartA]

/-- Upper-layer $\mathcal{U}$-trace component
$\mathcal{B} = \{A \subseteq \mathrm{Fin}\,n : |A| = h,\ A \cap X \in \mathcal{U}\}$. -/
def forkPartB (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard (middleHeight n)).filter fun A ↦
    A ∩ blockUnion X ∈ traceU r X

/-- Definitional unfolding of `forkPartB`. -/
theorem forkPartB_def (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) :
    forkPartB r X =
      ((univ : Finset (Fin n)).powersetCard (middleHeight n)).filter fun A ↦
        A ∩ blockUnion X ∈ traceU r X := by
  rw [forkPartB]

/-- Membership characterization for `forkPartB`. -/
@[simp, grind =]
lemma mem_forkPartB {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)} {A : Finset (Fin n)} :
    A ∈ forkPartB r X ↔ #A = middleHeight n ∧ A ∩ blockUnion X ∈ traceU r X := by
  simp [forkPartB]

/-- Upper-layer modular-sum component
$\mathcal{C}_a = \{A \subseteq \mathrm{Fin}\,n : |A| = h,\ A \cap X \in \mathcal{V},\
\sigma(A) \in a + C\}$. -/
def forkPartC (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n)
    (C : Finset (ZMod n)) (a : ZMod n) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard (middleHeight n)).filter fun A ↦
    A ∩ blockUnion X ∈ traceV r X ∧ sigmaMap ι A ∈ C.image (a + ·)

/-- Definitional unfolding of `forkPartC`. -/
theorem forkPartC_def (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n)
    (C : Finset (ZMod n)) (a : ZMod n) :
    forkPartC r X ι C a =
      ((univ : Finset (Fin n)).powersetCard (middleHeight n)).filter fun A ↦
        A ∩ blockUnion X ∈ traceV r X ∧ sigmaMap ι A ∈ C.image (a + ·) := by
  rw [forkPartC]

/-- Membership characterization for `forkPartC`. -/
@[simp, grind =]
lemma mem_forkPartC {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)} {ι : Fin n ≃ ZMod n}
    {C : Finset (ZMod n)} {a : ZMod n} {A : Finset (Fin n)} :
    A ∈ forkPartC r X ι C a ↔
      #A = middleHeight n ∧ A ∩ blockUnion X ∈ traceV r X ∧
        sigmaMap ι A ∈ C.image (a + ·) := by
  simp [forkPartC]

/-- Equivalent membership characterization of $\mathcal{C}_a$ via $\sigma(A) - a \in C$. -/
theorem mem_forkPartC_iff_sub_mem {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)} {ι : Fin n ≃ ZMod n}
    {C : Finset (ZMod n)} {a : ZMod n} {A : Finset (Fin n)} :
    A ∈ forkPartC r X ι C a ↔
      #A = middleHeight n ∧ A ∩ blockUnion X ∈ traceV r X ∧ sigmaMap ι A - a ∈ C := by
  rw [mem_forkPartC]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_image]
  constructor
  · rintro ⟨c, hc, hac⟩
    have heq : sigmaMap ι A - a = c := by
      rw [← hac, add_sub_cancel_left]
    rwa [heq]
  · intro hsub
    exact ⟨sigmaMap ι A - a, hsub, add_sub_cancel a _⟩

/-- Full two-layer $r$-fork-free family construction
$\mathcal{F}_a(\boldsymbol{m}, X) = \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}_a$. -/
def forkFamily (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n)
    (C : Finset (ZMod n)) (a : ZMod n) : Finset (Finset (Fin n)) :=
  forkPartA r X ∪ forkPartB r X ∪ forkPartC r X ι C a

/-- Definitional unfolding of `forkFamily`. -/
theorem forkFamily_def (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n)
    (C : Finset (ZMod n)) (a : ZMod n) :
    forkFamily r X ι C a = forkPartA r X ∪ forkPartB r X ∪ forkPartC r X ι C a := by
  rw [forkFamily]

/-- Membership characterization for `forkFamily`. -/
@[simp, grind =]
lemma mem_forkFamily {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)} {ι : Fin n ≃ ZMod n}
    {C : Finset (ZMod n)} {a : ZMod n} {A : Finset (Fin n)} :
    A ∈ forkFamily r X ι C a ↔
      A ∈ forkPartA r X ∨ A ∈ forkPartB r X ∨ A ∈ forkPartC r X ι C a := by
  simp [forkFamily]

/-- Parts $\mathcal{A}$ and $\mathcal{B}$ are disjoint because they lie on distinct levels
$h - 1$ and $h$. -/
theorem disjoint_forkPartA_forkPartB (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) :
    Disjoint (forkPartA r X) (forkPartB r X) := by
  rw [Finset.disjoint_left]
  intro A hA hB
  have hcA := (mem_forkPartA.mp hA).1
  have hcB := (mem_forkPartB.mp hB).1
  rw [middleHeight_def] at hcA hcB
  omega

/-- Parts $\mathcal{A}$ and $\mathcal{C}_a$ are disjoint because they lie on distinct levels
$h - 1$ and $h$. -/
theorem disjoint_forkPartA_forkPartC (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n))
    (ι : Fin n ≃ ZMod n) (C : Finset (ZMod n)) (a : ZMod n) :
    Disjoint (forkPartA r X) (forkPartC r X ι C a) := by
  rw [Finset.disjoint_left]
  intro A hA hC
  have hcA := (mem_forkPartA.mp hA).1
  have hcC := (mem_forkPartC.mp hC).1
  rw [middleHeight_def] at hcA hcC
  omega

/-- Parts $\mathcal{B}$ and $\mathcal{C}_a$ are disjoint because their traces lie in the disjoint
families $\mathcal{U}$ and $\mathcal{V}$. -/
theorem disjoint_forkPartB_forkPartC (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n))
    (ι : Fin n ≃ ZMod n) (C : Finset (ZMod n)) (a : ZMod n) :
    Disjoint (forkPartB r X) (forkPartC r X ι C a) := by
  rw [Finset.disjoint_left]
  intro A hB hC
  exact Finset.disjoint_left.mp (disjoint_traceU_traceV r X)
    (mem_forkPartB.mp hB).2 (mem_forkPartC.mp hC).2.1

/-- Exact additive decomposition
$|\mathcal{F}_a(\boldsymbol{m}, X)| = |\mathcal{A}| + |\mathcal{B}| + |\mathcal{C}_a|$. -/
theorem card_forkFamily (r : ℕ) {n ℓ : ℕ} (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n)
    (C : Finset (ZMod n)) (a : ZMod n) :
    #(forkFamily r X ι C a) =
      #(forkPartA r X) + #(forkPartB r X) + #(forkPartC r X ι C a) := by
  rw [forkFamily_def, card_union_of_disjoint,
    card_union_of_disjoint (disjoint_forkPartA_forkPartB r X)]
  rw [disjoint_union_left]
  exact ⟨disjoint_forkPartA_forkPartC r X ι C a, disjoint_forkPartB_forkPartC r X ι C a⟩

/-- Every member of $\mathcal{F}_a(\boldsymbol{m}, X)$ has cardinality $h - 1$ or $h$. -/
theorem card_eq_of_mem_forkFamily {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)} {ι : Fin n ≃ ZMod n}
    {C : Finset (ZMod n)} {a : ZMod n} {A : Finset (Fin n)}
    (hA : A ∈ forkFamily r X ι C a) :
    #A = middleHeight n - 1 ∨ #A = middleHeight n := by
  rcases mem_forkFamily.mp hA with hA' | hB | hC
  · exact Or.inl (mem_forkPartA.mp hA').1
  · exact Or.inr (mem_forkPartB.mp hB).1
  · exact Or.inr (mem_forkPartC.mp hC).1

end FamilyConstruction

/-! ### Strict-superset degree bounds and $r$-fork-freeness -/

section ForkFreeProof

private lemma mem_forkPartA_and_card_of_ssubset {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)}
    {ι : Fin n ≃ ZMod n} {C : Finset (ZMod n)} {a : ZMod n} {A B : Finset (Fin n)}
    (hA : A ∈ forkFamily r X ι C a) (hB : B ∈ forkFamily r X ι C a) (hAB : A ⊂ B) :
    A ∈ forkPartA r X ∧ #B = middleHeight n := by
  have hlt : #A < #B := card_lt_card hAB
  have hcB_cases := card_eq_of_mem_forkFamily hB
  rcases mem_forkFamily.mp hA with hA' | hB' | hC'
  · have hcA := (mem_forkPartA.mp hA').1
    rcases hcB_cases with hcB | hcB
    · omega
    · exact ⟨hA', hcB⟩
  · have hcA := (mem_forkPartB.mp hB').1
    rw [middleHeight_def] at hcA hcB_cases
    omega
  · have hcA := (mem_forkPartC.mp hC').1
    rw [middleHeight_def] at hcA hcB_cases
    omega

private lemma filter_ssubset_forkFamily_eq_empty_of_notMem_forkPartA {r n ℓ : ℕ}
    {X : Fin ℓ → Finset (Fin n)} {ι : Fin n ≃ ZMod n} {C : Finset (ZMod n)} {a : ZMod n}
    {A : Finset (Fin n)} (hA : A ∈ forkFamily r X ι C a) (hnotA : A ∉ forkPartA r X) :
    (forkFamily r X ι C a).filter (A ⊂ ·) = ∅ := by
  rw [filter_eq_empty_iff]
  intro B hB hAB
  exact hnotA (mem_forkPartA_and_card_of_ssubset hA hB hAB).1

private lemma filter_ssubset_forkFamily_eq_image {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)}
    {ι : Fin n ≃ ZMod n} {C : Finset (ZMod n)} {a : ZMod n} {A : Finset (Fin n)}
    (hA : A ∈ forkPartA r X) :
    (forkFamily r X ι C a).filter (A ⊂ ·) =
      (univ.filter fun x : Fin n ↦ x ∉ A ∧ insert x A ∈ forkFamily r X ι C a).image
        (insert · A) := by
  have hcA : #A = middleHeight n - 1 := (mem_forkPartA.mp hA).1
  ext B
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hB, hAB⟩
    have hAF : A ∈ forkFamily r X ι C a := mem_forkFamily.mpr (Or.inl hA)
    have hcB : #B = middleHeight n := (mem_forkPartA_and_card_of_ssubset hAF hB hAB).2
    have hcard_sdiff : #(B \ A) = 1 := by
      have hpart : #(B \ A) + #(B ∩ A) = #B := by
        rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
      rw [inter_eq_right.mpr hAB.subset, hcA, hcB, middleHeight_def] at hpart
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hcard_sdiff
    have hx_mem : x ∈ B \ A := by simp [hx]
    have hxB : x ∈ B := (mem_sdiff.mp hx_mem).1
    have hxnotA : x ∉ A := (mem_sdiff.mp hx_mem).2
    have hins : insert x A = B := by
      refine eq_of_subset_of_card_le (insert_subset hxB hAB.subset) ?_
      rw [card_insert_of_notMem hxnotA, hcA, hcB, middleHeight_def]
      omega
    exact ⟨x, ⟨hxnotA, hins.symm ▸ hB⟩, hins⟩
  · rintro ⟨x, ⟨hxnotA, hinsB⟩, rfl⟩
    exact ⟨hinsB, ssubset_insert hxnotA⟩

private lemma card_filter_ssubset_forkFamily_eq_card_ext {r n ℓ : ℕ}
    {X : Fin ℓ → Finset (Fin n)} {ι : Fin n ≃ ZMod n} {C : Finset (ZMod n)} {a : ZMod n}
    {A : Finset (Fin n)} (hA : A ∈ forkPartA r X) :
    #((forkFamily r X ι C a).filter (A ⊂ ·)) =
      #(univ.filter fun x : Fin n ↦ x ∉ A ∧ insert x A ∈ forkFamily r X ι C a) := by
  rw [filter_ssubset_forkFamily_eq_image hA, card_image_of_injOn]
  intro x hx y _ hxy
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx
  dsimp only at hxy
  have hxmem : x ∈ insert y A := by
    rw [← hxy]
    exact mem_insert_self x A
  rcases mem_insert.mp hxmem with rfl | hxA
  · rfl
  · exact absurd hxA hx.1

private lemma exists_min_index_blockMissing_eq {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)}
    {A : Finset (Fin n)} (hnotU : A ∩ blockUnion X ∉ traceU r X)
    (hAV : A ∩ blockUnion X ∉ traceV r X) :
    ∃ i : Fin ℓ,
      1 ≤ r ∧ (∀ j < i, r ≤ blockMissing X A j) ∧ blockMissing X A i = r - 1 := by
  have hex : ∃ k : Fin ℓ, blockMissing X A k < r := by
    by_contra h_all
    push Not at h_all
    apply hAV
    rw [mem_traceV]
    refine ⟨inter_subset_right, fun k ↦ ?_⟩
    rw [blockMissing_inter_blockUnion]
    exact h_all k
  let bad : Finset (Fin ℓ) := univ.filter fun k : Fin ℓ ↦ blockMissing X A k < r
  have hbad_ne : bad.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
  let i : Fin ℓ := bad.min' hbad_ne
  have hi_lt : blockMissing X A i < r := (mem_filter.mp (min'_mem bad hbad_ne)).2
  have hbefore : ∀ j < i, r ≤ blockMissing X A j := by
    intro j hj
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt hj (min'_le bad j (mem_filter.mpr ⟨mem_univ j, hlt⟩))
  have hi_not_le : ¬ (blockMissing X A i + 2 ≤ r) := by
    intro hle
    apply hnotU
    rw [mem_traceU]
    refine ⟨i, ?_⟩
    rw [mem_traceUi]
    simp only [inter_subset_right, blockMissing_inter_blockUnion, true_and]
    exact ⟨hbefore, hle⟩
  exact ⟨i, by omega, hbefore, by omega⟩

private lemma mem_sdiff_of_ext_case_one {r n ℓ : ℕ} {X : Fin ℓ → Finset (Fin n)}
    {ι : Fin n ≃ ZMod n} {C : Finset (ZMod n)} {a : ZMod n} {A : Finset (Fin n)} {i : Fin ℓ}
    (hbefore : ∀ j < i, r ≤ blockMissing X A j) (hi_eq : blockMissing X A i = r - 1)
    (hr_pos : 1 ≤ r) {x : Fin n} (hxnotA : x ∉ A) (hins : insert x A ∈ forkFamily r X ι C a)
    (hcA : #A = middleHeight n - 1) :
    x ∈ X i \ A := by
  rw [mem_sdiff]
  refine ⟨?_, hxnotA⟩
  by_contra hxnotXi
  have hmiss_i : blockMissing X (insert x A) i = r - 1 := by
    rw [blockMissing_insert_of_notMem hxnotXi, hi_eq]
  have hc_ins : #(insert x A) = middleHeight n := by
    rw [card_insert_of_notMem hxnotA, hcA, middleHeight_def]
    omega
  rcases mem_forkFamily.mp hins with hA' | hB' | hC'
  · have hc' := (mem_forkPartA.mp hA').1
    rw [hc_ins, middleHeight_def] at hc'
    omega
  · obtain ⟨k, hk⟩ := mem_traceU.mp (mem_forkPartB.mp hB').2
    rw [mem_traceUi] at hk
    simp only [blockMissing_inter_blockUnion] at hk
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · have hge : r ≤ blockMissing X A k := hbefore k hlt
      have hstep := le_blockMissing_insert_add_one X A x k
      have hle := hk.2.2
      omega
    · have hle := hk.2.2
      omega
    · have hge := hk.2.1 i hgt
      omega
  · have hV := (mem_forkPartC.mp hC').2.1
    have hge := (mem_traceV.mp hV).2 i
    rw [blockMissing_inter_blockUnion, hmiss_i] at hge
    omega

/-- In Case 1 ($A \in \mathcal{A}$ and $A \cap X \notin \mathcal{V}$), when $r \ge 2$ and the
blocks $X_1, \ldots, X_\ell$ are pairwise disjoint, there exists a block index $i$ with
$|X_i \setminus A| = r - 1$ whose missing elements $X_i \setminus A$ give the exact set of
strict supersets of $A$ in $\mathcal{F}_a(\boldsymbol{m}, X)$, all belonging to $\mathcal{B}$. -/
theorem exists_index_filter_ssubset_forkFamily_eq {r n ℓ : ℕ} (hr : 2 ≤ r)
    {X : Fin ℓ → Finset (Fin n)} (hdisj : Pairwise (Disjoint on X))
    (ι : Fin n ≃ ZMod n) (C : Finset (ZMod n)) (a : ZMod n) {A : Finset (Fin n)}
    (hA : A ∈ forkPartA r X) (hAV : A ∩ blockUnion X ∉ traceV r X) :
    ∃ i : Fin ℓ,
      #(X i \ A) = r - 1 ∧
        (forkFamily r X ι C a).filter (A ⊂ ·) = (X i \ A).image (insert · A) ∧
        (X i \ A).image (insert · A) ⊆ forkPartB r X := by
  have hcA : #A = middleHeight n - 1 := (mem_forkPartA.mp hA).1
  obtain ⟨i, hr_pos, hbefore, hi_eq⟩ :=
    exists_min_index_blockMissing_eq (mem_forkPartA.mp hA).2 hAV
  have hsubB : (X i \ A).image (insert · A) ⊆ forkPartB r X := by
    intro B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
    have hxXi : x ∈ X i := (mem_sdiff.mp hx).1
    have hxnotA : x ∉ A := (mem_sdiff.mp hx).2
    rw [mem_forkPartB]
    refine ⟨?_, ?_⟩
    · rw [card_insert_of_notMem hxnotA, hcA, middleHeight_def]
      omega
    · rw [mem_traceU]
      refine ⟨i, ?_⟩
      rw [mem_traceUi]
      simp only [inter_subset_right, blockMissing_inter_blockUnion, true_and]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hxnotXj : x ∉ X j :=
          Finset.disjoint_left.mp (hdisj hj.ne') hxXi
        rw [blockMissing_insert_of_notMem hxnotXj]
        exact hbefore j hj
      · have hdec := blockMissing_insert_of_mem hx
        omega
  refine ⟨i, ?_, ?_, hsubB⟩
  · rwa [← blockMissing_def]
  · rw [filter_ssubset_forkFamily_eq_image hA]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hxnotA, hins⟩
      exact mem_sdiff_of_ext_case_one hbefore hi_eq hr_pos hxnotA hins hcA
    · intro hx
      refine ⟨(mem_sdiff.mp hx).2, mem_forkFamily.mpr (Or.inr (Or.inl ?_))⟩
      exact hsubB (mem_image_of_mem (insert · A) hx)

/-- Exact strict-superset count $r - 1$ in Case 1 ($A \in \mathcal{A}$ and $A \cap X \notin
\mathcal{V}$) when $r \ge 2$ and the blocks are pairwise disjoint. -/
theorem card_filter_ssubset_forkFamily_eq_of_notMem_traceV {r n ℓ : ℕ} (hr : 2 ≤ r)
    {X : Fin ℓ → Finset (Fin n)} (hdisj : Pairwise (Disjoint on X))
    (ι : Fin n ≃ ZMod n) (C : Finset (ZMod n)) (a : ZMod n) {A : Finset (Fin n)}
    (hA : A ∈ forkPartA r X) (hAV : A ∩ blockUnion X ∉ traceV r X) :
    #((forkFamily r X ι C a).filter (A ⊂ ·)) = r - 1 := by
  obtain ⟨i, hcard_i, hfilt, _⟩ :=
    exists_index_filter_ssubset_forkFamily_eq hr hdisj ι C a hA hAV
  rw [hfilt, card_image_of_injOn, hcard_i]
  intro x hx y _ hxy
  have hxnotA : x ∉ A := (mem_sdiff.mp hx).2
  dsimp only at hxy
  have hxmem : x ∈ insert y A := by
    rw [← hxy]
    exact mem_insert_self x A
  rcases mem_insert.mp hxmem with rfl | hxA
  · rfl
  · exact absurd hxA hxnotA

/-- In Case 2 ($A \in \mathcal{A}$ and $A \cap X \in \mathcal{V}$), the number of strict supersets
of $A$ in $\mathcal{F}_a(\boldsymbol{m}, X)$ is bounded above by $|C|$. -/
theorem card_filter_ssubset_forkFamily_le_of_mem_traceV {r n ℓ : ℕ}
    (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n) (C : Finset (ZMod n)) (a : ZMod n)
    {A : Finset (Fin n)} (hA : A ∈ forkPartA r X) (hAV : A ∩ blockUnion X ∈ traceV r X) :
    #((forkFamily r X ι C a).filter (A ⊂ ·)) ≤ #C := by
  have hcA : #A = middleHeight n - 1 := (mem_forkPartA.mp hA).1
  have hall : ∀ k : Fin ℓ, r ≤ blockMissing X A k := by
    intro k
    have hk := (mem_traceV.mp hAV).2 k
    rwa [blockMissing_inter_blockUnion] at hk
  rw [card_filter_ssubset_forkFamily_eq_card_ext hA]
  let S := univ.filter fun x : Fin n ↦ x ∉ A ∧ insert x A ∈ forkFamily r X ι C a
  have himg_sub : S.image ι ⊆ C.image (fun c ↦ a - sigmaMap ι A + c) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hxnotA : x ∉ A := (mem_filter.mp hx).2.1
    have hins : insert x A ∈ forkFamily r X ι C a := (mem_filter.mp hx).2.2
    have hc_ins : #(insert x A) = middleHeight n := by
      rw [card_insert_of_notMem hxnotA, hcA, middleHeight_def]
      omega
    rcases mem_forkFamily.mp hins with hA' | hB' | hC'
    · have hc' := (mem_forkPartA.mp hA').1
      rw [hc_ins, middleHeight_def] at hc'
      omega
    · obtain ⟨k, hk⟩ := mem_traceU.mp (mem_forkPartB.mp hB').2
      rw [mem_traceUi] at hk
      simp only [blockMissing_inter_blockUnion] at hk
      have hge := hall k
      have hstep := le_blockMissing_insert_add_one X A x k
      have hle := hk.2.2
      omega
    · have hsig := (mem_forkPartC.mp hC').2.2
      rw [sigmaMap_insert ι hxnotA] at hsig
      obtain ⟨c, hc, hac⟩ := mem_image.mp hsig
      refine mem_image.mpr ⟨c, hc, ?_⟩
      calc a - sigmaMap ι A + c
          = a + c - sigmaMap ι A := sub_add_eq_add_sub a (sigmaMap ι A) c
        _ = ι x + sigmaMap ι A - sigmaMap ι A := by rw [hac]
        _ = ι x := add_sub_cancel_right _ _
  change #S ≤ #C
  calc #S
      = #(S.image ι) := (card_image_of_injective S ι.injective).symm
    _ ≤ #(C.image (fun c ↦ a - sigmaMap ι A + c)) := card_le_card himg_sub
    _ ≤ #C := card_image_le

/-- Every member $A \in \mathcal{F}_a(\boldsymbol{m}, X)$ has at most $r - 1$ strict supersets in
$\mathcal{F}_a(\boldsymbol{m}, X)$ whenever $|C| = r - 1$. -/
theorem card_filter_ssubset_forkFamily_le {r n ℓ : ℕ}
    (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)} (hC : #C = r - 1)
    (a : ZMod n) {A : Finset (Fin n)} (hA : A ∈ forkFamily r X ι C a) :
    #((forkFamily r X ι C a).filter (A ⊂ ·)) ≤ r - 1 := by
  by_cases hA_part : A ∈ forkPartA r X
  · by_cases hAV : A ∩ blockUnion X ∈ traceV r X
    · exact (card_filter_ssubset_forkFamily_le_of_mem_traceV X ι C a hA_part hAV).trans_eq hC
    · have hcA : #A = middleHeight n - 1 := (mem_forkPartA.mp hA_part).1
      obtain ⟨i, hr_pos, hbefore, hi_eq⟩ :=
        exists_min_index_blockMissing_eq (mem_forkPartA.mp hA_part).2 hAV
      rw [card_filter_ssubset_forkFamily_eq_card_ext hA_part]
      have hsub :
          (univ.filter fun x : Fin n ↦ x ∉ A ∧ insert x A ∈ forkFamily r X ι C a) ⊆ X i \ A := by
        intro x hx
        have hxf := (mem_filter.mp hx).2
        exact mem_sdiff_of_ext_case_one hbefore hi_eq hr_pos hxf.1 hxf.2 hcA
      exact (card_le_card hsub).trans_eq (by rwa [← blockMissing_def])
  · rw [filter_ssubset_forkFamily_eq_empty_of_notMem_forkPartA hA hA_part, card_empty]
    exact Nat.zero_le _

/-- Strict degree bound ($r$-fork-freeness): for $r \ge 2$ and $|C| = r - 1$, every member of
$\mathcal{F}_a(\boldsymbol{m}, X)$ is strictly contained in fewer than $r$ members of
$\mathcal{F}_a(\boldsymbol{m}, X)$. -/
theorem card_filter_ssubset_forkFamily_lt {r n ℓ : ℕ} (hr : 2 ≤ r)
    (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)} (hC : #C = r - 1)
    (a : ZMod n) {A : Finset (Fin n)} (hA : A ∈ forkFamily r X ι C a) :
    #((forkFamily r X ι C a).filter (A ⊂ ·)) < r :=
  (card_filter_ssubset_forkFamily_le X ι hC a hA).trans_lt (by omega)

/-- Quantified $r$-fork-freeness of $\mathcal{F}_a(\boldsymbol{m}, X)$: for $r \ge 2$ and
$|C| = r - 1$, there do not exist $F \in \mathcal{F}_a(\boldsymbol{m}, X)$ and $r$ distinct strict
supersets $S_1, \ldots, S_r \in \mathcal{F}_a(\boldsymbol{m}, X)$ of $F$. -/
theorem not_exists_ssubset_forkFamily {r n ℓ : ℕ} (hr : 2 ≤ r)
    (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)} (hC : #C = r - 1)
    (a : ZMod n) :
    ¬ ∃ F ∈ forkFamily r X ι C a, ∃ S : Fin r → Finset (Fin n),
      Injective S ∧ ∀ j, S j ∈ forkFamily r X ι C a ∧ F ⊂ S j := by
  rintro ⟨F, hF, S, hSinj, hS⟩
  have hsub : univ.image S ⊆ (forkFamily r X ι C a).filter (F ⊂ ·) := by
    intro B hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨(hS j).1, (hS j).2⟩
  have hle : r ≤ #((forkFamily r X ι C a).filter (F ⊂ ·)) := by
    calc r
        = #(univ.image S) := by rw [card_image_of_injective _ hSinj, card_univ, Fintype.card_fin]
      _ ≤ #((forkFamily r X ι C a).filter (F ⊂ ·)) := card_le_card hsub
  exact not_lt_of_ge hle (card_filter_ssubset_forkFamily_lt hr X ι hC a hF)

/-- For $r \ge 2$ and $|C| = r - 1$, the constructed two-layer family
$\mathcal{F}_a(\boldsymbol{m}, X)$ is $r$-fork-free in the canonical `Set.IsForkFree` sense. -/
theorem isForkFree_forkFamily {r n ℓ : ℕ} (hr : 2 ≤ r)
    (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)} (hC : #C = r - 1)
    (a : ZMod n) :
    ((forkFamily r X ι C a : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsForkFree r := by
  rw [Finset.isForkFree_ssubset_iff]
  intro F hF
  exact card_filter_ssubset_forkFamily_lt hr X ι hC a hF

/-- Extremal upper bound for the construction: for $r \ge 2$ and $|C| = r - 1$,
$|\mathcal{F}_a(\boldsymbol{m}, X)| \le \mathrm{La}(n, V_r)$. -/
theorem card_forkFamily_le_forkFreeEx {r n ℓ : ℕ} (hr : 2 ≤ r)
    (X : Fin ℓ → Finset (Fin n)) (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)} (hC : #C = r - 1)
    (a : ZMod n) :
    #(forkFamily r X ι C a) ≤ Finset.forkFreeEx n r :=
  Finset.card_le_forkFreeEx (isForkFree_forkFamily hr X ι hC a)

end ForkFreeProof

/-! ### Formalization note witness for Case 1 sub-block missing count -/

section CaseOneWitness

/-- Concrete `r = 2, n = 6, m = [2, 2]` witness on `canonicalBlocks 6 [2, 2]` illustrating that in
Case 1 ($A \in \mathcal{A}$, $A \cap X \notin \mathcal{V}$), when $i$ is the least block index with
$\delta_i(A \cap X) \le r - 1$ and $j < i$ with $x \in X_j \setminus A$, the updated missing count
$\delta_j((A \cup \{x\}) \cap X)$ can equal $r - 1 < r$, while the trace
$(A \cup \{x\}) \cap X$ nevertheless remains outside $\mathcal{U} \cup \mathcal{V}$. -/
theorem exists_case_one_subblock_missing_lt :
    let X := canonicalBlocks 6 [2, 2]
    Pairwise (Disjoint on X) ∧
    (∀ k : Fin 2, #(X k) = 2) ∧
    ∃ A : Finset (Fin 6),
      A ∈ forkPartA 2 X ∧
      A ∩ blockUnion X ∉ traceV 2 X ∧
      ∃ i j : Fin 2,
        j < i ∧
        (∀ k < i, 2 ≤ blockMissing X A k) ∧
        blockMissing X A i = 1 ∧
        ∃ x ∈ X j \ A,
          blockMissing X (insert x A) j < 2 ∧
          insert x A ∩ blockUnion X ∉ traceU 2 X ∪ traceV 2 X := by
  dsimp only
  refine ⟨pairwise_disjoint_canonicalBlocks 6 [2, 2], ?_, ?_⟩
  · intro k
    fin_cases k <;> exact card_canonicalBlocks (by decide : ([2, 2] : List ℕ).sum ≤ 6) _
  have hX0 : canonicalBlocks 6 [2, 2] 0 = ({0, 1} : Finset (Fin 6)) := by
    ext x
    fin_cases x <;>
      simp only [canonicalBlocks_def, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] <;>
      decide
  have hX1 : canonicalBlocks 6 [2, 2] 1 = ({2, 3} : Finset (Fin 6)) := by
    ext x
    fin_cases x <;>
      simp only [canonicalBlocks_def, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] <;>
      decide
  have hBU : blockUnion (canonicalBlocks 6 [2, 2]) = ({0, 1, 2, 3} : Finset (Fin 6)) := by
    rw [blockUnion_def]
    ext x
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · have hi' : x ∈ canonicalBlocks 6 [2, 2] 0 := hi
        rw [hX0] at hi'
        exact Finset.mem_of_subset (by decide) hi'
      · have hi' : x ∈ canonicalBlocks 6 [2, 2] 1 := hi
        rw [hX1] at hi'
        exact Finset.mem_of_subset (by decide) hi'
    · intro hx
      fin_cases x
      · exact ⟨0, by rw [hX0]; decide⟩
      · exact ⟨0, by rw [hX0]; decide⟩
      · exact ⟨1, by rw [hX1]; decide⟩
      · exact ⟨1, by rw [hX1]; decide⟩
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
  have hX_eval : ∀ i : Fin 2, canonicalBlocks 6 [2, 2] i = if i = 0 then {0, 1} else {2, 3} := by
    intro i
    fin_cases i <;> simp [hX0, hX1]
  refine ⟨{2, 4, 5}, ?_, ?_, 1, 0, by decide, ?_, ?_, 0, ?_, ?_, ?_⟩
  all_goals
    simp only [mem_forkPartA, middleHeight_sub_one, mem_traceU, mem_traceUi, mem_traceV,
      blockMissing_def, hBU, hX_eval, mem_union, not_or]
  · decide
  · decide
  · intro k hk
    fin_cases k
    · decide
    · exact absurd hk (by decide)
  · decide
  · decide
  · decide
  · decide

end CaseOneWitness

end Papers.arxiv_2609_30336
