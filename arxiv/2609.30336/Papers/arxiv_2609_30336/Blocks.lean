module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin

/-!
# Middle Layer Parameters and Ordered Coordinate Blocks

This module formalizes the middle-level cardinality parameters and ordered coordinate-block
partition setup from Section 2 of Yiyan Zhan, Mei Lu, and Xiamiao
Zhao, *The second-order term for the largest $r$-fork-free families* (`arXiv:2609.30336v1`):

1. **Middle level height and parity**: `middleHeight` ($h = \lfloor n / 2 \rfloor + 1$) and
   `parityTau` ($\tau = n - 2(h - 1) \in \{0, 1\}$), together with `parityTau_eq_mod_two`,
   `parityTau_eq_zero_or_one`, and `two_mul_middleHeight_sub_one_add_parityTau`.
2. **Ordered coordinate blocks**: `blockUnion` ($X = \bigcup_{i = 1}^\ell X_i$), block-append
   behavior `blockUnion_snoc`, and union cardinalities `card_blockUnion` and
   `card_blockUnion_eq_sum` for pairwise disjoint block families.
3. **Canonical contiguous realizations**: `canonicalBlocks n m` places pairwise disjoint blocks of
   cardinalities $m_1, \ldots, m_\ell$ inside $\mathrm{Fin}\,n$ whenever $\sum_i m_i \le n$,
   yielding `exists_disjoint_blocks`.

## Main declarations

- `Papers.arxiv_2609_30336.middleHeight`, `Papers.arxiv_2609_30336.middleHeight_def`,
  `Papers.arxiv_2609_30336.middleHeight_sub_one`,
  `Papers.arxiv_2609_30336.one_le_middleHeight`,
  `Papers.arxiv_2609_30336.middleHeight_le`:
  upper middle layer height $h = \lfloor n / 2 \rfloor + 1$.
- `Papers.arxiv_2609_30336.parityTau`, `Papers.arxiv_2609_30336.parityTau_def`,
  `Papers.arxiv_2609_30336.parityTau_eq_mod_two`,
  `Papers.arxiv_2609_30336.parityTau_lt_two`,
  `Papers.arxiv_2609_30336.parityTau_eq_zero_or_one`,
  `Papers.arxiv_2609_30336.two_mul_middleHeight_sub_one_add_parityTau`:
  parity remainder $\tau = n - 2(h - 1) \in \{0, 1\}$.
- `Papers.arxiv_2609_30336.blockUnion`, `Papers.arxiv_2609_30336.blockUnion_def`,
  `Papers.arxiv_2609_30336.mem_blockUnion`, `Papers.arxiv_2609_30336.blockUnion_zero`,
  `Papers.arxiv_2609_30336.subset_blockUnion`, `Papers.arxiv_2609_30336.blockUnion_snoc`,
  `Papers.arxiv_2609_30336.card_blockUnion`,
  `Papers.arxiv_2609_30336.card_blockUnion_eq_sum`:
  ordered coordinate block union $X = \bigcup_i X_i$ and cardinality identities.
- `Papers.arxiv_2609_30336.canonicalBlocks`, `Papers.arxiv_2609_30336.canonicalBlocks_def`,
  `Papers.arxiv_2609_30336.mem_canonicalBlocks`,
  `Papers.arxiv_2609_30336.pairwise_disjoint_canonicalBlocks`,
  `Papers.arxiv_2609_30336.card_canonicalBlocks`,
  `Papers.arxiv_2609_30336.card_blockUnion_canonicalBlocks`,
  `Papers.arxiv_2609_30336.exists_disjoint_blocks`:
  canonical contiguous disjoint coordinate blocks in $\mathrm{Fin}\,n$.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- `\label{sec:construction}` (lines 177–186): `Papers.arxiv_2609_30336.middleHeight`,
  `Papers.arxiv_2609_30336.parityTau`, `Papers.arxiv_2609_30336.blockUnion`,
  `Papers.arxiv_2609_30336.card_blockUnion_eq_sum`,
  `Papers.arxiv_2609_30336.canonicalBlocks`, `Papers.arxiv_2609_30336.exists_disjoint_blocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset Function

/-! ### Middle level height and parity remainder -/

section MiddleParameters

/-- Upper middle layer height $h = \lfloor n / 2 \rfloor + 1$ on an $n$-element ground set. -/
def middleHeight (n : ℕ) : ℕ :=
  n / 2 + 1

/-- Definitional unfolding of `middleHeight`. -/
theorem middleHeight_def (n : ℕ) : middleHeight n = n / 2 + 1 := by
  rw [middleHeight]

/-- Predecessor of the middle layer height equals $\lfloor n / 2 \rfloor$. -/
@[simp, grind =]
lemma middleHeight_sub_one (n : ℕ) : middleHeight n - 1 = n / 2 := by
  rw [middleHeight_def]
  exact Nat.add_sub_cancel _ 1

/-- For every $n \in \mathbb{N}$, the middle layer height satisfies $1 \le h$. -/
theorem one_le_middleHeight (n : ℕ) : 1 ≤ middleHeight n := by
  rw [middleHeight_def]
  exact Nat.le_add_left 1 (n / 2)

/-- For every $n \ge 1$, the upper middle layer height satisfies $h \le n$. -/
theorem middleHeight_le {n : ℕ} (hn : 1 ≤ n) : middleHeight n ≤ n := by
  rw [middleHeight_def]
  omega

/-- Parity remainder $\tau = n - 2(h - 1) \in \{0, 1\}$. -/
def parityTau (n : ℕ) : ℕ :=
  n - 2 * (middleHeight n - 1)

/-- Definitional unfolding of `parityTau`. -/
theorem parityTau_def (n : ℕ) : parityTau n = n - 2 * (middleHeight n - 1) := by
  rw [parityTau]

/-- The parity parameter $\tau$ equals $n \bmod 2$. -/
theorem parityTau_eq_mod_two (n : ℕ) : parityTau n = n % 2 := by
  rw [parityTau_def, middleHeight_sub_one]
  omega

/-- Strict upper bound $\tau < 2$. -/
theorem parityTau_lt_two (n : ℕ) : parityTau n < 2 := by
  rw [parityTau_eq_mod_two]
  omega

/-- Dichotomy $\tau \in \{0, 1\}$ for every $n \in \mathbb{N}$. -/
theorem parityTau_eq_zero_or_one (n : ℕ) : parityTau n = 0 ∨ parityTau n = 1 := by
  have hlt := parityTau_lt_two n
  omega

/-- Exact decomposition $2(h - 1) + \tau = n$. -/
theorem two_mul_middleHeight_sub_one_add_parityTau (n : ℕ) :
    2 * (middleHeight n - 1) + parityTau n = n := by
  rw [parityTau_def, middleHeight_sub_one]
  omega

end MiddleParameters

/-! ### Ordered coordinate blocks and canonical realizations -/

section Blocks

section GeneralBlocks

variable {α : Type*} [DecidableEq α]

/-- Union $X = \bigcup_{i = 1}^\ell X_i$ of an ordered family of $\ell$ finite coordinate blocks. -/
def blockUnion {ℓ : ℕ} (X : Fin ℓ → Finset α) : Finset α :=
  univ.biUnion X

/-- Definitional unfolding of `blockUnion`. -/
theorem blockUnion_def {ℓ : ℕ} (X : Fin ℓ → Finset α) : blockUnion X = univ.biUnion X := by
  rw [blockUnion]

/-- Membership characterization for `blockUnion`. -/
@[simp, grind =]
lemma mem_blockUnion {ℓ : ℕ} {X : Fin ℓ → Finset α} {x : α} :
    x ∈ blockUnion X ↔ ∃ i, x ∈ X i := by
  simp [blockUnion]

/-- The union of an empty family of coordinate blocks is empty. -/
@[simp, grind =]
lemma blockUnion_zero (X : Fin 0 → Finset α) : blockUnion X = ∅ := by
  ext x
  simp

/-- Each individual block $X_i$ is contained in `blockUnion X`. -/
theorem subset_blockUnion {ℓ : ℕ} (X : Fin ℓ → Finset α) (i : Fin ℓ) : X i ⊆ blockUnion X :=
  fun _ hx ↦ mem_blockUnion.mpr ⟨i, hx⟩

/-- Appending a coordinate block $S$ via `Fin.snoc` extends `blockUnion` by union with $S$. -/
@[simp, grind =]
lemma blockUnion_snoc {ℓ : ℕ} (X : Fin ℓ → Finset α) (S : Finset α) :
    blockUnion (Fin.snoc X S) = blockUnion X ∪ S := by
  ext x
  simp only [mem_blockUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hi
      rw [Fin.snoc_last] at hi
      exact Or.inr hi
    · intro j hi
      rw [Fin.snoc_castSucc] at hi
      exact Or.inl ⟨j, hi⟩
  · rintro (⟨j, hj⟩ | hx)
    · exact ⟨j.castSucc, by rwa [Fin.snoc_castSucc]⟩
    · exact ⟨Fin.last ℓ, by rwa [Fin.snoc_last]⟩

/-- Cardinality of the union of pairwise disjoint coordinate blocks equals the sum of block
cardinalities. -/
theorem card_blockUnion {ℓ : ℕ} {X : Fin ℓ → Finset α} (hdisj : Pairwise (Disjoint on X)) :
    #(blockUnion X) = ∑ i, #(X i) := by
  rw [blockUnion_def, card_biUnion]
  intro i _ j _ hij
  exact hdisj hij

private lemma sum_fin_getElem (m : List ℕ) : ∑ i : Fin m.length, m[i] = m.sum := by
  induction m with
  | nil => simp
  | cons hd tl ih =>
    rw [List.sum_cons, ← ih]
    simpa using Fin.sum_univ_succ fun i : Fin (hd :: tl).length ↦ (hd :: tl)[i]

/-- For pairwise disjoint blocks $X_1, \ldots, X_\ell$ with $|X_i| = m_i$, their union $X$ has
cardinality $\sum_{i = 1}^\ell m_i$. -/
theorem card_blockUnion_eq_sum {m : List ℕ} {X : Fin m.length → Finset α}
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    #(blockUnion X) = m.sum := by
  rw [card_blockUnion hdisj]
  calc ∑ i : Fin m.length, #(X i)
      = ∑ i : Fin m.length, m[i] := sum_congr rfl fun i _ ↦ hcard i
    _ = m.sum := sum_fin_getElem m

end GeneralBlocks

section CanonicalBlocks

/-- Canonical contiguous coordinate blocks inside `Fin n` associated to a tuple `m : List ℕ`,
placing the $i$-th block on the half-open interval
$[\sum_{j < i} m_j, \sum_{j < i} m_j + m_i)$. -/
def canonicalBlocks (n : ℕ) (m : List ℕ) (i : Fin m.length) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ (m.take i.val).sum ≤ x.val ∧ x.val < (m.take i.val).sum + m[i]

/-- Definitional unfolding of `canonicalBlocks`. -/
theorem canonicalBlocks_def (n : ℕ) (m : List ℕ) (i : Fin m.length) :
    canonicalBlocks n m i =
      univ.filter fun x : Fin n ↦
        (m.take i.val).sum ≤ x.val ∧ x.val < (m.take i.val).sum + m[i] := by
  rw [canonicalBlocks]

/-- Membership characterization for `canonicalBlocks`. -/
@[simp, grind =]
lemma mem_canonicalBlocks {n : ℕ} {m : List ℕ} {i : Fin m.length} {x : Fin n} :
    x ∈ canonicalBlocks n m i ↔
      (m.take i.val).sum ≤ x.val ∧ x.val < (m.take i.val).sum + m[i] := by
  simp [canonicalBlocks]

private lemma sum_take_add_getElem_le_take {m : List ℕ} {i j : ℕ} (hi : i < m.length)
    (hij : i < j) : (m.take i).sum + m[i] ≤ (m.take j).sum := by
  induction m generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' => simp
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi hij
        have hrec := ih hi hij
        simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
        omega

private lemma sum_take_le_sum : ∀ (m : List ℕ) (j : ℕ), (m.take j).sum ≤ m.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: tl, j + 1 => by
      have hrec := sum_take_le_sum tl j
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- The canonical contiguous coordinate blocks `canonicalBlocks n m` are pairwise disjoint for
every $n \in \mathbb{N}$ and `m : List ℕ`. -/
theorem pairwise_disjoint_canonicalBlocks (n : ℕ) (m : List ℕ) :
    Pairwise (Disjoint on canonicalBlocks n m) := by
  intro i j hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_canonicalBlocks, Fin.getElem_fin] at hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hbound := sum_take_add_getElem_le_take i.isLt hlt
    omega
  · have hbound := sum_take_add_getElem_le_take j.isLt hgt
    omega

/-- Whenever $\sum_i m_i \le n$, the $i$-th canonical coordinate block in `Fin n` has exact
cardinality $m_i$. -/
theorem card_canonicalBlocks {n : ℕ} {m : List ℕ} (hd : m.sum ≤ n) (i : Fin m.length) :
    #(canonicalBlocks n m i) = m[i] := by
  have hbound : (m.take i.val).sum + m[i] ≤ n :=
    (sum_take_add_getElem_le_take i.isLt i.isLt).trans
      ((sum_take_le_sum m m.length).trans hd)
  let f : Fin m[i] → Fin n := fun k ↦ ⟨(m.take i.val).sum + k.val, by omega⟩
  have hfinj : Injective f := by
    intro a b hab
    ext
    have hval := congrArg Fin.val hab
    dsimp [f] at hval
    omega
  have himg : canonicalBlocks n m i = univ.image f := by
    ext x
    simp only [mem_canonicalBlocks, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨⟨x.val - (m.take i.val).sum, by omega⟩, ?_⟩
      ext
      dsimp [f]
      omega
    · rintro ⟨k, rfl⟩
      dsimp [f]
      omega
  rw [himg, card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]

/-- Whenever $\sum_i m_i \le n$, the union of `canonicalBlocks n m` has cardinality
$\sum_i m_i$. -/
theorem card_blockUnion_canonicalBlocks {n : ℕ} {m : List ℕ} (hd : m.sum ≤ n) :
    #(blockUnion (canonicalBlocks n m)) = m.sum :=
  card_blockUnion_eq_sum (pairwise_disjoint_canonicalBlocks n m) (card_canonicalBlocks hd)

/-- Existence of pairwise disjoint coordinate blocks $X_1, \ldots, X_\ell \subseteq \mathrm{Fin}\,n$
with $|X_i| = m_i$ whenever $\sum_{i = 1}^\ell m_i \le n$. -/
theorem exists_disjoint_blocks {n : ℕ} {m : List ℕ} (hd : m.sum ≤ n) :
    ∃ X : Fin m.length → Finset (Fin n),
      Pairwise (Disjoint on X) ∧ ∀ i : Fin m.length, #(X i) = m[i] :=
  ⟨canonicalBlocks n m, pairwise_disjoint_canonicalBlocks n m, card_canonicalBlocks hd⟩

end CanonicalBlocks

end Blocks

end Papers.arxiv_2609_30336
