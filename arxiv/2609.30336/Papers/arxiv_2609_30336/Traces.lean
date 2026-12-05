module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2609_30336.Blocks

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Block Missing Counts, Trace Families, and Bijection Invariance

This module formalizes the missing-element counts $\delta_i(P)$, the trace families
$\mathcal{U}_1, \ldots, \mathcal{U}_\ell$, $\mathcal{U}$, and $\mathcal{V}$, their disjointness
and block-append (`Fin.snoc`) decompositions, and their invariance under blockwise bijections from
Sections 2–3 of Yiyan Zhan, Mei Lu, and Xiamiao Zhao, *The second-order term for the largest
$r$-fork-free families* (`arXiv:2609.30336v1`):

1. **Missing-element counts**: `blockMissing X P i` ($\delta_i(P) = |X_i \setminus P| =
   |X_i| - |P \cap X_i|$) and its insertion, restriction, and `Fin.snoc` rules.
2. **Trace families $\mathcal{U}_i, \mathcal{U}, \mathcal{V}$**: `traceUi`, `traceU`, and
   `traceV`, pairwise disjointness (`pairwise_disjoint_traceUi`, `disjoint_traceUi_traceV`,
   `disjoint_traceU_traceV`), nonemptiness (`empty_mem_traceV`, `traceV_nonempty`), and
   `Fin.snoc` membership characterizations (`mem_traceV_snoc_union`, `mem_traceU_snoc_union`).
3. **Blockwise-bijection invariance**: `sum_traceUi_congr`, `sum_traceU_congr`,
   `sum_traceV_congr`, and cardinality invariance `card_traceUi_congr`, `card_traceU_congr`,
   `card_traceV_congr`.

## Main declarations

- `Papers.arxiv_2609_30336.blockMissing`, `Papers.arxiv_2609_30336.blockMissing_def`,
  `Papers.arxiv_2609_30336.blockMissing_eq_sub_card_inter`,
  `Papers.arxiv_2609_30336.blockMissing_eq_getElem_sub`,
  `Papers.arxiv_2609_30336.blockMissing_eq_of_eq`:
  missing-element count $\delta_i(P) = |X_i \setminus P|$.
- `Papers.arxiv_2609_30336.traceUi`, `Papers.arxiv_2609_30336.traceU`,
  `Papers.arxiv_2609_30336.traceV`, `Papers.arxiv_2609_30336.pairwise_disjoint_traceUi`,
  `Papers.arxiv_2609_30336.card_traceU_eq_sum`,
  `Papers.arxiv_2609_30336.disjoint_traceUi_traceV`,
  `Papers.arxiv_2609_30336.disjoint_traceU_traceV`,
  `Papers.arxiv_2609_30336.empty_mem_traceV`, `Papers.arxiv_2609_30336.traceV_nonempty`:
  trace families $\mathcal{U}_i, \mathcal{U}, \mathcal{V}$ and their disjointness.
- `Papers.arxiv_2609_30336.mem_traceV_snoc_union`,
  `Papers.arxiv_2609_30336.mem_traceU_snoc_union`:
  block-append trace decompositions.
- `Papers.arxiv_2609_30336.sum_traceUi_congr`, `Papers.arxiv_2609_30336.sum_traceU_congr`,
  `Papers.arxiv_2609_30336.sum_traceV_congr`, `Papers.arxiv_2609_30336.card_traceUi_congr`,
  `Papers.arxiv_2609_30336.card_traceU_congr`, `Papers.arxiv_2609_30336.card_traceV_congr`:
  blockwise-bijection invariance of trace cardinalities and cardinality-weighted sums.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- Lines 189–194: `Papers.arxiv_2609_30336.blockMissing`,
  `Papers.arxiv_2609_30336.blockMissing_eq_getElem_sub`.
- `\label{eq:trace-families}` (lines 195–209): `Papers.arxiv_2609_30336.traceUi`,
  `Papers.arxiv_2609_30336.traceU`, `Papers.arxiv_2609_30336.traceV`,
  `Papers.arxiv_2609_30336.pairwise_disjoint_traceUi`,
  `Papers.arxiv_2609_30336.disjoint_traceUi_traceV`,
  `Papers.arxiv_2609_30336.disjoint_traceU_traceV`.
- Lines 399–403 & 478–496: `Papers.arxiv_2609_30336.empty_mem_traceV`,
  `Papers.arxiv_2609_30336.sum_traceU_congr`, `Papers.arxiv_2609_30336.sum_traceV_congr`,
  `Papers.arxiv_2609_30336.mem_traceV_snoc_union`,
  `Papers.arxiv_2609_30336.mem_traceU_snoc_union`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset Function

/-! ### Block missing counts and trace families -/

section TraceFamilies

variable {α : Type*} [DecidableEq α]

/-- Number of elements of the $i$-th block $X_i$ missing from $P$:
$\delta_i(P) = |X_i \setminus P|$. -/
def blockMissing {ℓ : ℕ} (X : Fin ℓ → Finset α) (P : Finset α) (i : Fin ℓ) : ℕ :=
  #(X i \ P)

/-- Definitional unfolding of `blockMissing`. -/
theorem blockMissing_def {ℓ : ℕ} (X : Fin ℓ → Finset α) (P : Finset α) (i : Fin ℓ) :
    blockMissing X P i = #(X i \ P) := by
  rw [blockMissing]

/-- Missing count for the empty set equals the cardinality of the $i$-th block. -/
@[simp, grind =]
lemma blockMissing_empty {ℓ : ℕ} (X : Fin ℓ → Finset α) (i : Fin ℓ) :
    blockMissing X ∅ i = #(X i) := by
  simp [blockMissing]

/-- Restricting $A$ to `blockUnion X` leaves every `blockMissing X · i` unchanged. -/
@[simp, grind =]
lemma blockMissing_inter_blockUnion {ℓ : ℕ} (X : Fin ℓ → Finset α) (A : Finset α) (i : Fin ℓ) :
    blockMissing X (A ∩ blockUnion X) i = blockMissing X A i := by
  rw [blockMissing_def, blockMissing_def]
  congr 1
  ext x
  simp only [mem_sdiff, mem_inter]
  refine ⟨fun ⟨hxX, hxnot⟩ ↦ ⟨hxX, fun hxA ↦ hxnot ⟨hxA, subset_blockUnion X i hxX⟩⟩,
    fun ⟨hxX, hxnot⟩ ↦ ⟨hxX, fun ⟨hxA, _⟩ ↦ hxnot hxA⟩⟩

/-- Congruence lemma relating `blockMissing` when corresponding blocks coincide. -/
theorem blockMissing_eq_of_eq {ℓ₁ ℓ₂ : ℕ} {X : Fin ℓ₁ → Finset α} {Y : Fin ℓ₂ → Finset α}
    {i : Fin ℓ₁} {j : Fin ℓ₂} (hXY : X i = Y j) (P : Finset α) :
    blockMissing X P i = blockMissing Y P j := by
  rw [blockMissing_def, blockMissing_def, hXY]

/-- Expression of $\delta_i(P)$ as $|X_i| - |P \cap X_i|$. -/
theorem blockMissing_eq_sub_card_inter {ℓ : ℕ} (X : Fin ℓ → Finset α) (P : Finset α)
    (i : Fin ℓ) : blockMissing X P i = #(X i) - #(P ∩ X i) := by
  rw [blockMissing_def]
  have hpart : #(X i \ P) + #(X i ∩ P) = #(X i) := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [inter_comm] at hpart
  omega

/-- When $|X_i| = m_i$ for each $i$, $\delta_i(P) = m_i - |P \cap X_i|$. -/
theorem blockMissing_eq_getElem_sub {m : List ℕ} {X : Fin m.length → Finset α}
    (hcard : ∀ i : Fin m.length, #(X i) = m[i]) (P : Finset α) (i : Fin m.length) :
    blockMissing X P i = m[i] - #(P ∩ X i) := by
  rw [blockMissing_eq_sub_card_inter, hcard i]

/-- On an appended block family `Fin.snoc X S`, missing counts at earlier indices agree with
those for `X`. -/
@[simp, grind =]
lemma blockMissing_snoc_castSucc {ℓ : ℕ} (X : Fin ℓ → Finset α) (S P : Finset α) (i : Fin ℓ) :
    blockMissing (Fin.snoc X S) P i.castSucc = blockMissing X P i := by
  simp [blockMissing]

/-- On an appended block family `Fin.snoc X S`, the missing count at the last index is
$|S \setminus P|$. -/
@[simp, grind =]
lemma blockMissing_snoc_last {ℓ : ℕ} (X : Fin ℓ → Finset α) (S P : Finset α) :
    blockMissing (Fin.snoc X S) P (Fin.last ℓ) = #(S \ P) := by
  simp [blockMissing]

/-- Inserting an element of $X_i \setminus A$ into $A$ decreases $\delta_i$ by exactly $1$. -/
lemma blockMissing_insert_of_mem {ℓ : ℕ} {X : Fin ℓ → Finset α} {A : Finset α} {i : Fin ℓ}
    {x : α} (hx : x ∈ X i \ A) :
    blockMissing X (insert x A) i + 1 = blockMissing X A i := by
  rw [blockMissing_def, blockMissing_def]
  have herase : X i \ insert x A = (X i \ A).erase x := by
    ext y
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [herase, card_erase_add_one hx]

/-- Inserting an element outside $X_i$ into $A$ leaves $\delta_i$ unchanged. -/
lemma blockMissing_insert_of_notMem {ℓ : ℕ} {X : Fin ℓ → Finset α} {A : Finset α} {i : Fin ℓ}
    {x : α} (hx : x ∉ X i) :
    blockMissing X (insert x A) i = blockMissing X A i := by
  rw [blockMissing_def, blockMissing_def]
  congr 1
  ext y
  simp only [mem_sdiff, mem_insert]
  refine ⟨fun ⟨hyX, hynot⟩ ↦ ⟨hyX, fun hyA ↦ hynot (Or.inr hyA)⟩,
    fun ⟨hyX, hyA⟩ ↦ ⟨hyX, ?_⟩⟩
  rintro (rfl | hyA')
  · exact hx hyX
  · exact hyA hyA'

/-- Inserting any single element reduces $\delta_i$ by at most $1$. -/
lemma le_blockMissing_insert_add_one {ℓ : ℕ} (X : Fin ℓ → Finset α) (A : Finset α) (x : α)
    (i : Fin ℓ) : blockMissing X A i ≤ blockMissing X (insert x A) i + 1 := by
  by_cases hx : x ∈ X i \ A
  · rw [blockMissing_insert_of_mem hx]
  · simp only [mem_sdiff, not_and] at hx
    by_cases hxX : x ∈ X i
    · have hxA : x ∈ A := by
        by_contra hnotA
        exact hx hxX hnotA
      rw [insert_eq_of_mem hxA]
      omega
    · rw [blockMissing_insert_of_notMem hxX]
      omega

/-- Indexed trace family
$\mathcal{U}_i = \{P \subseteq X : (\forall j < i,\ \delta_j(P) \ge r) \wedge
\delta_i(P) + 2 \le r\}$. -/
def traceUi {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) (i : Fin ℓ) : Finset (Finset α) :=
  (blockUnion X).powerset.filter fun P ↦
    (∀ j < i, r ≤ blockMissing X P j) ∧ blockMissing X P i + 2 ≤ r

/-- Definitional unfolding of `traceUi`. -/
theorem traceUi_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) (i : Fin ℓ) :
    traceUi r X i =
      (blockUnion X).powerset.filter fun P ↦
        (∀ j < i, r ≤ blockMissing X P j) ∧ blockMissing X P i + 2 ≤ r := by
  rw [traceUi]

/-- Membership characterization for `traceUi`. -/
@[simp, grind =]
lemma mem_traceUi {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {i : Fin ℓ} {P : Finset α} :
    P ∈ traceUi r X i ↔
      P ⊆ blockUnion X ∧ (∀ j < i, r ≤ blockMissing X P j) ∧ blockMissing X P i + 2 ≤ r := by
  simp [traceUi]

/-- For $r \ge 2$, membership in $\mathcal{U}_i$ is equivalently characterized by
$\delta_i(P) \le r - 2$. -/
theorem mem_traceUi_iff_le_sub {ℓ : ℕ} {r : ℕ} (hr : 2 ≤ r) {X : Fin ℓ → Finset α} {i : Fin ℓ}
    {P : Finset α} :
    P ∈ traceUi r X i ↔
      P ⊆ blockUnion X ∧ (∀ j < i, r ≤ blockMissing X P j) ∧ blockMissing X P i ≤ r - 2 := by
  rw [mem_traceUi, Nat.le_sub_iff_add_le hr]

/-- Every member of `traceUi r X i` is a subset of `blockUnion X`. -/
lemma subset_blockUnion_of_mem_traceUi {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {i : Fin ℓ}
    {P : Finset α} (hP : P ∈ traceUi r X i) : P ⊆ blockUnion X :=
  (mem_traceUi.mp hP).1

/-- Union trace family $\mathcal{U} = \bigcup_{i = 1}^\ell \mathcal{U}_i$. -/
def traceU {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) : Finset (Finset α) :=
  univ.biUnion (traceUi r X)

/-- Definitional unfolding of `traceU`. -/
theorem traceU_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    traceU r X = univ.biUnion (traceUi r X) := by
  rw [traceU]

/-- Membership characterization for `traceU`. -/
@[simp, grind =]
lemma mem_traceU {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {P : Finset α} :
    P ∈ traceU r X ↔ ∃ i, P ∈ traceUi r X i := by
  simp [traceU]

/-- The union trace family for zero blocks is empty. -/
@[simp, grind =]
lemma traceU_zero (r : ℕ) (X : Fin 0 → Finset α) : traceU r X = ∅ := by
  ext P
  simp

/-- Every member of `traceU r X` is a subset of `blockUnion X`. -/
lemma subset_blockUnion_of_mem_traceU {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {P : Finset α}
    (hP : P ∈ traceU r X) : P ⊆ blockUnion X := by
  obtain ⟨i, hi⟩ := mem_traceU.mp hP
  exact subset_blockUnion_of_mem_traceUi hi

/-- Large-missing trace family
$\mathcal{V} = \{P \subseteq X : \forall i,\ \delta_i(P) \ge r\}$. -/
def traceV {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) : Finset (Finset α) :=
  (blockUnion X).powerset.filter fun P ↦ ∀ i, r ≤ blockMissing X P i

/-- Definitional unfolding of `traceV`. -/
theorem traceV_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    traceV r X = (blockUnion X).powerset.filter fun P ↦ ∀ i, r ≤ blockMissing X P i := by
  rw [traceV]

/-- Membership characterization for `traceV`. -/
@[simp, grind =]
lemma mem_traceV {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {P : Finset α} :
    P ∈ traceV r X ↔ P ⊆ blockUnion X ∧ ∀ i, r ≤ blockMissing X P i := by
  simp [traceV]

/-- For zero blocks, `traceV` consists only of the empty set. -/
@[simp, grind =]
lemma traceV_zero (r : ℕ) (X : Fin 0 → Finset α) : traceV r X = {∅} := by
  ext P
  simp

/-- Every member of `traceV r X` is a subset of `blockUnion X`. -/
lemma subset_blockUnion_of_mem_traceV {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {P : Finset α}
    (hP : P ∈ traceV r X) : P ⊆ blockUnion X :=
  (mem_traceV.mp hP).1

/-- When every block has cardinality at least $r$, the empty set belongs to $\mathcal{V}$. -/
theorem empty_mem_traceV {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} (hm : ∀ i, r ≤ #(X i)) :
    ∅ ∈ traceV r X := by
  rw [mem_traceV]
  refine ⟨empty_subset _, fun i ↦ ?_⟩
  simpa using hm i

/-- When every block has cardinality at least $r$, the trace family $\mathcal{V}$ is nonempty. -/
theorem traceV_nonempty {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} (hm : ∀ i, r ≤ #(X i)) :
    (traceV r X).Nonempty :=
  ⟨∅, empty_mem_traceV hm⟩

/-- The indexed trace families $\mathcal{U}_1, \ldots, \mathcal{U}_\ell$ are pairwise disjoint. -/
theorem pairwise_disjoint_traceUi {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    Pairwise (Disjoint on traceUi r X) := by
  intro i j hij
  rw [Function.onFun, Finset.disjoint_left]
  intro P hPi hPj
  rw [mem_traceUi] at hPi hPj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hge := hPj.2.1 i hlt
    have hle := hPi.2.2
    omega
  · have hge := hPi.2.1 j hgt
    have hle := hPj.2.2
    omega

/-- Cardinality of $\mathcal{U}$ decomposes as $\sum_{i = 1}^\ell |\mathcal{U}_i|$. -/
theorem card_traceU_eq_sum {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    #(traceU r X) = ∑ i, #(traceUi r X i) := by
  rw [traceU_def, card_biUnion]
  intro i _ j _ hij
  exact pairwise_disjoint_traceUi r X hij

/-- Each indexed trace family $\mathcal{U}_i$ is disjoint from $\mathcal{V}$. -/
theorem disjoint_traceUi_traceV {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) (i : Fin ℓ) :
    Disjoint (traceUi r X i) (traceV r X) := by
  rw [Finset.disjoint_left]
  intro P hU hV
  have hle := (mem_traceUi.mp hU).2.2
  have hge := (mem_traceV.mp hV).2 i
  omega

/-- The union trace family $\mathcal{U}$ is disjoint from $\mathcal{V}$. -/
theorem disjoint_traceU_traceV {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    Disjoint (traceU r X) (traceV r X) := by
  rw [Finset.disjoint_left]
  intro P hU hV
  obtain ⟨i, hi⟩ := mem_traceU.mp hU
  exact Finset.disjoint_left.mp (disjoint_traceUi_traceV r X i) hi hV

private lemma sdiff_union_eq_left_of_disjoint {S P A : Finset α} (hSA : Disjoint S A) :
    S \ (P ∪ A) = S \ P := by
  ext x
  simp only [mem_sdiff, mem_union, not_or]
  refine ⟨fun ⟨hxS, hxP, _⟩ ↦ ⟨hxS, hxP⟩,
    fun ⟨hxS, hxP⟩ ↦ ⟨hxS, hxP, Finset.disjoint_left.mp hSA hxS⟩⟩

private lemma sdiff_union_eq_right_of_disjoint {S P A : Finset α} (hSP : Disjoint S P) :
    S \ (P ∪ A) = S \ A := by
  rw [union_comm]
  exact sdiff_union_eq_left_of_disjoint hSP

/-- Characterization of membership in $\mathcal{V}$ when appending a disjoint block $S$ via
`Fin.snoc X S`: for $P \subseteq X$ and $A \subseteq S$, $P \cup A \in \mathcal{V}'$ holds if and
only if $P \in \mathcal{V}$ and $|S \setminus A| \ge r$. -/
theorem mem_traceV_snoc_union {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {S P A : Finset α}
    (hXS : Disjoint (blockUnion X) S) (hP : P ⊆ blockUnion X) (hA : A ⊆ S) :
    P ∪ A ∈ traceV r (Fin.snoc X S) ↔ P ∈ traceV r X ∧ r ≤ #(S \ A) := by
  have hsub : P ∪ A ⊆ blockUnion (Fin.snoc X S) := by
    rw [blockUnion_snoc]
    exact union_subset_union hP hA
  have hSP : Disjoint S P := hXS.symm.mono_right hP
  rw [mem_traceV, mem_traceV]
  simp only [hsub, hP, true_and, Fin.forall_fin_succ', blockMissing_snoc_castSucc,
    blockMissing_snoc_last]
  have hcast : ∀ j : Fin ℓ, blockMissing X (P ∪ A) j = blockMissing X P j := by
    intro j
    rw [blockMissing_def, blockMissing_def]
    exact congrArg card (sdiff_union_eq_left_of_disjoint
      ((hXS.mono_left (subset_blockUnion X j)).mono_right hA))
  simp only [hcast, sdiff_union_eq_right_of_disjoint hSP]

/-- Characterization of membership in $\mathcal{U}$ when appending a disjoint block $S$ via
`Fin.snoc X S`: for $P \subseteq X$ and $A \subseteq S$, $P \cup A \in \mathcal{U}'$ holds if and
only if either $P \in \mathcal{U}$, or $P \in \mathcal{V}$ and $|S \setminus A| + 2 \le r$. -/
theorem mem_traceU_snoc_union {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {S P A : Finset α}
    (hXS : Disjoint (blockUnion X) S) (hP : P ⊆ blockUnion X) (hA : A ⊆ S) :
    P ∪ A ∈ traceU r (Fin.snoc X S) ↔
      P ∈ traceU r X ∨ (P ∈ traceV r X ∧ #(S \ A) + 2 ≤ r) := by
  have hsub : P ∪ A ⊆ blockUnion (Fin.snoc X S) := by
    rw [blockUnion_snoc]
    exact union_subset_union hP hA
  have hSP : Disjoint S P := hXS.symm.mono_right hP
  have hcast : ∀ j : Fin ℓ, blockMissing X (P ∪ A) j = blockMissing X P j := by
    intro j
    rw [blockMissing_def, blockMissing_def]
    exact congrArg card (sdiff_union_eq_left_of_disjoint
      ((hXS.mono_left (subset_blockUnion X j)).mono_right hA))
  rw [mem_traceU, Fin.exists_fin_succ']
  congr! 1
  · rw [mem_traceU]
    refine exists_congr fun i ↦ ?_
    rw [mem_traceUi, mem_traceUi]
    simp only [hsub, hP, true_and]
    refine and_congr ?_ ?_
    · refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have h1 := h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
        rwa [blockMissing_snoc_castSucc, hcast] at h1
      · revert hj
        refine Fin.lastCases ?_ ?_ j
        · intro hj
          exact absurd hj (not_lt_of_ge (Fin.le_last _))
        · intro k hk
          rw [blockMissing_snoc_castSucc, hcast]
          exact h k (Fin.castSucc_lt_castSucc_iff.mp hk)
    · rw [blockMissing_snoc_castSucc, hcast]
  · rw [mem_traceUi, mem_traceV]
    simp only [hsub, hP, true_and, blockMissing_snoc_last, sdiff_union_eq_right_of_disjoint hSP]
    refine and_congr_left' ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
    · have h1 := h j.castSucc (Fin.castSucc_lt_last j)
      rwa [blockMissing_snoc_castSucc, hcast] at h1
    · revert hj
      refine Fin.lastCases ?_ ?_ j
      · intro hj
        exact absurd hj (lt_irrefl _)
      · intro k _
        rw [blockMissing_snoc_castSucc, hcast]
        exact h k

end TraceFamilies

/-! ### Invariance of trace families under blockwise bijections -/

section TraceInvariance

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {ℓ : ℕ}

private def transportTrace {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (e : ∀ i, X i ≃ Y i) (P : Finset α) : Finset β :=
  univ.biUnion fun i ↦ ((X i).attach.filter fun x ↦ x.1 ∈ P).image fun x ↦ (e i x).1

private lemma transportTrace_subset_blockUnion {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (e : ∀ i, X i ≃ Y i) (P : Finset α) :
    transportTrace e P ⊆ blockUnion Y := by
  intro y hy
  simp only [transportTrace, mem_biUnion, mem_univ, true_and, mem_image, mem_filter,
    mem_attach] at hy
  obtain ⟨i, x, _, rfl⟩ := hy
  exact subset_blockUnion Y i (e i x).2

private lemma transportTrace_inter_block {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hY : Pairwise (Disjoint on Y)) (e : ∀ i, X i ≃ Y i) (P : Finset α) (i : Fin ℓ) :
    transportTrace e P ∩ Y i =
      ((X i).attach.filter fun x ↦ x.1 ∈ P).image fun x ↦ (e i x).1 := by
  ext y
  simp only [transportTrace, mem_inter, mem_biUnion, mem_univ, true_and, mem_image, mem_filter,
    mem_attach]
  constructor
  · rintro ⟨⟨j, x, hxP, rfl⟩, hyYi⟩
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hY hne) (e j x).2 hyYi
    subst hji
    exact ⟨x, hxP, rfl⟩
  · rintro ⟨x, hxP, rfl⟩
    exact ⟨⟨i, x, hxP, rfl⟩, (e i x).2⟩

private lemma card_transportTrace_inter_block {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hY : Pairwise (Disjoint on Y)) (e : ∀ i, X i ≃ Y i) (P : Finset α) (i : Fin ℓ) :
    #(transportTrace e P ∩ Y i) = #(P ∩ X i) := by
  rw [transportTrace_inter_block hY e P i]
  have hinj : Injective (fun x : {z // z ∈ X i} ↦ (e i x).1) :=
    fun a b hab ↦ (e i).injective (Subtype.ext hab)
  rw [card_image_of_injective _ hinj]
  have himg : ((X i).attach.filter fun x ↦ x.1 ∈ P).image Subtype.val = P ∩ X i := by
    ext x
    simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists, mem_inter]
    exact ⟨fun ⟨_, haX, haP, rfl⟩ ↦ ⟨haP, haX⟩, fun ⟨hxP, hxX⟩ ↦ ⟨x, hxX, hxP, rfl⟩⟩
  rw [← himg, card_image_of_injective _ Subtype.val_injective]

private lemma blockMissing_transportTrace {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hY : Pairwise (Disjoint on Y)) (e : ∀ i, X i ≃ Y i) (P : Finset α) (i : Fin ℓ) :
    blockMissing Y (transportTrace e P) i = blockMissing X P i := by
  have hcard_eq : #(Y i) = #(X i) := by
    have hc := Fintype.card_congr (e i)
    simpa using hc.symm
  rw [blockMissing_eq_sub_card_inter, blockMissing_eq_sub_card_inter, hcard_eq,
    card_transportTrace_inter_block hY e P i]

private lemma card_eq_sum_inter_of_subset_blockUnion {X : Fin ℓ → Finset α}
    (hX : Pairwise (Disjoint on X)) {P : Finset α} (hP : P ⊆ blockUnion X) :
    #P = ∑ i, #(P ∩ X i) := by
  have hbi : P = univ.biUnion fun i ↦ P ∩ X i := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨i, hi⟩ := mem_blockUnion.mp (hP hx)
    exact ⟨i, hx, hi⟩
  conv_lhs => rw [hbi]
  rw [card_biUnion]
  intro i _ j _ hij
  exact (hX hij).mono inter_subset_right inter_subset_right

private lemma card_transportTrace {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y)) (e : ∀ i, X i ≃ Y i)
    {P : Finset α} (hP : P ⊆ blockUnion X) :
    #(transportTrace e P) = #P := by
  rw [card_eq_sum_inter_of_subset_blockUnion hY (transportTrace_subset_blockUnion e P),
    card_eq_sum_inter_of_subset_blockUnion hX hP]
  exact sum_congr rfl fun i _ ↦ card_transportTrace_inter_block hY e P i

private lemma transportTrace_symm_left_inv {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y)) (e : ∀ i, X i ≃ Y i)
    {P : Finset α} (hP : P ⊆ blockUnion X) :
    transportTrace (fun i ↦ (e i).symm) (transportTrace e P) = P := by
  ext x
  constructor
  · intro hx
    have hxU := transportTrace_subset_blockUnion (fun i ↦ (e i).symm) (transportTrace e P) hx
    obtain ⟨i, hxi⟩ := mem_blockUnion.mp hxU
    have hxint : x ∈ transportTrace (fun i ↦ (e i).symm) (transportTrace e P) ∩ X i :=
      mem_inter.mpr ⟨hx, hxi⟩
    rw [transportTrace_inter_block hX (fun i ↦ (e i).symm) _ i] at hxint
    simp only [mem_image, mem_filter, mem_attach, true_and] at hxint
    obtain ⟨y, hyT, rfl⟩ := hxint
    have hyint : y.1 ∈ transportTrace e P ∩ Y i := mem_inter.mpr ⟨hyT, y.2⟩
    rw [transportTrace_inter_block hY e P i] at hyint
    simp only [mem_image, mem_filter, mem_attach, true_and] at hyint
    obtain ⟨z, hzP, hzy⟩ := hyint
    have heq : z = (e i).symm y := (e i).eq_symm_apply.mpr (Subtype.ext hzy)
    rwa [← heq]
  · intro hxP
    obtain ⟨i, hxi⟩ := mem_blockUnion.mp (hP hxP)
    have hyint : (e i ⟨x, hxi⟩).1 ∈ transportTrace e P ∩ Y i := by
      rw [transportTrace_inter_block hY e P i]
      simp only [mem_image, mem_filter, mem_attach, true_and]
      exact ⟨⟨x, hxi⟩, hxP, rfl⟩
    have hxint : x ∈ transportTrace (fun i ↦ (e i).symm) (transportTrace e P) ∩ X i := by
      rw [transportTrace_inter_block hX (fun i ↦ (e i).symm) _ i]
      simp only [mem_image, mem_filter, mem_attach, true_and]
      exact ⟨e i ⟨x, hxi⟩, (mem_inter.mp hyint).1, by simp⟩
    exact (mem_inter.mp hxint).1

/-- Blockwise bijections preserve sums of any cardinality-dependent weight over $\mathcal{U}_i$. -/
theorem sum_traceUi_congr {M : Type*} [AddCommMonoid M] (r : ℕ)
    {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) (i : Fin ℓ) (g : ℕ → M) :
    ∑ P ∈ traceUi r X i, g (#P) = ∑ Q ∈ traceUi r Y i, g (#Q) := by
  let e : ∀ k, X k ≃ Y k := fun k ↦ Fintype.equivOfCardEq (by simp [hcard k])
  refine sum_nbij' (transportTrace e) (transportTrace fun k ↦ (e k).symm)
    (fun P hP ↦ ?_) (fun Q hQ ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_) (fun P hP ↦ ?_)
  · rw [mem_traceUi] at hP ⊢
    refine ⟨transportTrace_subset_blockUnion e P, fun j hj ↦ ?_, ?_⟩
    · rw [blockMissing_transportTrace hY e P j]
      exact hP.2.1 j hj
    · rw [blockMissing_transportTrace hY e P i]
      exact hP.2.2
  · rw [mem_traceUi] at hQ ⊢
    refine ⟨transportTrace_subset_blockUnion _ Q, fun j hj ↦ ?_, ?_⟩
    · rw [blockMissing_transportTrace hX _ Q j]
      exact hQ.2.1 j hj
    · rw [blockMissing_transportTrace hX _ Q i]
      exact hQ.2.2
  · exact transportTrace_symm_left_inv hX hY e (subset_blockUnion_of_mem_traceUi hP)
  · simpa using transportTrace_symm_left_inv hY hX (fun k ↦ (e k).symm)
      (subset_blockUnion_of_mem_traceUi hQ)
  · rw [card_transportTrace hX hY e (subset_blockUnion_of_mem_traceUi hP)]

/-- Blockwise bijections preserve sums of any cardinality-dependent weight over $\mathcal{U}$. -/
theorem sum_traceU_congr {M : Type*} [AddCommMonoid M] (r : ℕ)
    {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) (g : ℕ → M) :
    ∑ P ∈ traceU r X, g (#P) = ∑ Q ∈ traceU r Y, g (#Q) := by
  rw [traceU_def, traceU_def, sum_biUnion, sum_biUnion]
  · exact sum_congr rfl fun i _ ↦ sum_traceUi_congr r hX hY hcard i g
  · intro i _ j _ hij
    exact pairwise_disjoint_traceUi r Y hij
  · intro i _ j _ hij
    exact pairwise_disjoint_traceUi r X hij

/-- Blockwise bijections preserve sums of any cardinality-dependent weight over $\mathcal{V}$. -/
theorem sum_traceV_congr {M : Type*} [AddCommMonoid M] (r : ℕ)
    {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) (g : ℕ → M) :
    ∑ P ∈ traceV r X, g (#P) = ∑ Q ∈ traceV r Y, g (#Q) := by
  let e : ∀ k, X k ≃ Y k := fun k ↦ Fintype.equivOfCardEq (by simp [hcard k])
  refine sum_nbij' (transportTrace e) (transportTrace fun k ↦ (e k).symm)
    (fun P hP ↦ ?_) (fun Q hQ ↦ ?_) (fun P hP ↦ ?_) (fun Q hQ ↦ ?_) (fun P hP ↦ ?_)
  · rw [mem_traceV] at hP ⊢
    refine ⟨transportTrace_subset_blockUnion e P, fun j ↦ ?_⟩
    rw [blockMissing_transportTrace hY e P j]
    exact hP.2 j
  · rw [mem_traceV] at hQ ⊢
    refine ⟨transportTrace_subset_blockUnion _ Q, fun j ↦ ?_⟩
    rw [blockMissing_transportTrace hX _ Q j]
    exact hQ.2 j
  · exact transportTrace_symm_left_inv hX hY e (subset_blockUnion_of_mem_traceV hP)
  · simpa using transportTrace_symm_left_inv hY hX (fun k ↦ (e k).symm)
      (subset_blockUnion_of_mem_traceV hQ)
  · rw [card_transportTrace hX hY e (subset_blockUnion_of_mem_traceV hP)]

/-- Cardinality of $\mathcal{U}_i$ depends only on the block sizes $|X_1|, \ldots, |X_\ell|$. -/
theorem card_traceUi_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) (i : Fin ℓ) :
    #(traceUi r X i) = #(traceUi r Y i) := by
  simpa using sum_traceUi_congr r hX hY hcard i (fun _ ↦ (1 : ℕ))

/-- Cardinality of $\mathcal{U}$ depends only on the block sizes $|X_1|, \ldots, |X_\ell|$. -/
theorem card_traceU_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) :
    #(traceU r X) = #(traceU r Y) := by
  simpa using sum_traceU_congr r hX hY hcard (fun _ ↦ (1 : ℕ))

/-- Cardinality of $\mathcal{V}$ depends only on the block sizes $|X_1|, \ldots, |X_\ell|$. -/
theorem card_traceV_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) :
    #(traceV r X) = #(traceV r Y) := by
  simpa using sum_traceV_congr r hX hY hcard (fun _ ↦ (1 : ℕ))

end TraceInvariance

end Papers.arxiv_2609_30336
