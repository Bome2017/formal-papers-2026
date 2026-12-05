module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Donn, Lance Edward Miller, William
   D. Taylor, "Arithmetic partial differential operators on ramified extensions of $\ZZ_p$",
   arXiv:2608.19612, https://arxiv.org/abs/2608.19612v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sublists

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Words, Subwords, and Multi-Index Combinatorics

Pure combinatorial infrastructure for `arXiv:2608.19612` (*Arithmetic partial differential
operators on ramified extensions of $\mathbf{Z}_p$*, Donn–Miller–Taylor).

## Main declarations

- `Word`: words on the alphabet `Fin n`, with equivalence `wordEquivFreeMonoid` to
  `FreeMonoid (Fin n)` and repeated-letter words `powLetter`.
- `IsSubword`: subword relation `ν ≤ μ` modeled via `List.Sublist` and characterized by
  strictly increasing order embeddings (`isSubword_iff_exists_orderEmbedding`).
- `wordsEq`, `wordsLe`, `wordsLt`, `wordsPos`, `wordsLePos`, `subwords`: bounded-length and
  positive-length word sets ($\mathbb{M}_n^{=r}$, $\mathbb{M}_n^r$, $\mathbb{M}_n^{<r}$,
  $\mathbb{M}_n^+$, $\mathbb{M}_n^{r,+}$, and $\mathcal{P}_\mu$), together with `embedWord`
  embedding $\mathbb{M}_1$ into $\mathbb{M}_n$.
- `l1Norm`, `jConst`, `jInd`, `JSet`: multi-index $\ell_1$-norm, constant and indicator
  multi-indices, the index set $J_\mu$, and cons-lifting/restriction maps `liftCons`,
  `restrictCons`, and `liftSub`.
- `BetaSet`, `powAxisWords`, `BetaAxisSet`, `betaAxisEquiv`, `multiIndexLe`, `multiIndexEq`,
  `GammaBoundSet`, `GammaEqSet`, `extendMultiIndex`: bounded-exponent multi-index families
  ($\mathfrak{B}$, $B$, $\mathbf{N}_k^{\mathbb{M}^{=r}}$, and $\mathbf{N}_{=k}^{\mathbb{M}^{=r}}$).

## Source correspondence

- Section 2 (`\mathbb{M}_n`, `|\mu|`, `\nu \le \mu`, `\mathbb{M}_n^r`, `\mathbb{M}_n^+`,
  `\mathbb{M}_n^{r,+}`, `\mathbb{M}_n^{=r}`).
- Section 3 (`|\beta|_1`, `\mathcal{P}_\mu`, `j_{\mathrm{const}}`, `j_\nu`, `J_\mu`, and the
  inductive `i \cdot \mu` reindexing in Theorem `lma1`).
- Section 4 (`\mathfrak{B}`, `i^j` axis subset `B`, `\mathbf{N}_k^{\mathbb{M}^{=r}}`,
  `\mathbf{N}_{=k}^{\mathbb{M}^{=r}}`, `\gamma_\ell`, and `\mathbb{M}_1 \subset \mathbb{M}_n`).
-/

public section

namespace Papers.arxiv_2608_19612

/-! ### Words and the free monoid equivalence -/

/-- A word on `n` generators `0, ..., n - 1`, represented as a list over `Fin n`. -/
abbrev Word (n : ℕ) : Type := List (Fin n)

/-- Canonical bijection between `Word n` and `FreeMonoid (Fin n)`, matching concatenation with
monoid multiplication and `[]` with `1`. -/
def wordEquivFreeMonoid (n : ℕ) : Word n ≃ FreeMonoid (Fin n) :=
  FreeMonoid.toListEquiv.symm

@[simp]
theorem wordEquivFreeMonoid_apply (n : ℕ) (μ : Word n) :
    wordEquivFreeMonoid n μ = FreeMonoid.ofList μ := by
  unfold wordEquivFreeMonoid
  rfl

@[simp]
theorem wordEquivFreeMonoid_symm_apply (n : ℕ) (μ : FreeMonoid (Fin n)) :
    (wordEquivFreeMonoid n).symm μ = μ.toList := by
  unfold wordEquivFreeMonoid
  rfl

theorem wordEquivFreeMonoid_nil (n : ℕ) :
    wordEquivFreeMonoid n [] = 1 := by
  unfold wordEquivFreeMonoid
  rfl

theorem wordEquivFreeMonoid_singleton (n : ℕ) (i : Fin n) :
    wordEquivFreeMonoid n [i] = FreeMonoid.of i := by
  unfold wordEquivFreeMonoid
  rfl

theorem wordEquivFreeMonoid_cons (n : ℕ) (i : Fin n) (μ : Word n) :
    wordEquivFreeMonoid n (i :: μ) = FreeMonoid.of i * wordEquivFreeMonoid n μ := by
  unfold wordEquivFreeMonoid
  rfl

theorem wordEquivFreeMonoid_append (n : ℕ) (μ ν : Word n) :
    wordEquivFreeMonoid n (μ ++ ν) = wordEquivFreeMonoid n μ * wordEquivFreeMonoid n ν := by
  unfold wordEquivFreeMonoid
  rfl

/-- The `j`-fold repetition of a single generator `i : Fin n`. -/
def powLetter {n : ℕ} (i : Fin n) (j : ℕ) : Word n :=
  List.replicate j i

theorem powLetter_eq_replicate {n : ℕ} (i : Fin n) (j : ℕ) :
    powLetter i j = List.replicate j i := by
  unfold powLetter
  rfl

@[simp]
theorem powLetter_zero {n : ℕ} (i : Fin n) : powLetter i 0 = [] := by
  unfold powLetter
  rfl

theorem powLetter_succ {n : ℕ} (i : Fin n) (j : ℕ) :
    powLetter i (j + 1) = i :: powLetter i j := by
  unfold powLetter
  rfl

@[simp]
theorem length_powLetter {n : ℕ} (i : Fin n) (j : ℕ) : (powLetter i j).length = j := by
  simp [powLetter]

theorem powLetter_add {n : ℕ} (i : Fin n) (j k : ℕ) :
    powLetter i (j + k) = powLetter i j ++ powLetter i k := by
  rw [powLetter_eq_replicate, powLetter_eq_replicate, powLetter_eq_replicate, List.replicate_add]

theorem powLetter_inj {n : ℕ} (i : Fin n) : Function.Injective (powLetter i) := by
  intro j k h
  have hl := congrArg List.length h
  simpa using hl

theorem wordEquivFreeMonoid_powLetter {n : ℕ} (i : Fin n) (j : ℕ) :
    wordEquivFreeMonoid n (powLetter i j) = FreeMonoid.of i ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [powLetter_succ, wordEquivFreeMonoid_cons, ih, pow_succ']

/-! ### Subword relation -/

/-- `IsSubword ν μ` holds when `ν` is a (not necessarily contiguous) subword of `μ`. -/
def IsSubword {n : ℕ} (ν μ : Word n) : Prop :=
  List.Sublist ν μ

theorem isSubword_iff_sublist {n : ℕ} {ν μ : Word n} : IsSubword ν μ ↔ List.Sublist ν μ := by
  unfold IsSubword
  rfl

instance instDecidableIsSubword {n : ℕ} (ν μ : Word n) : Decidable (IsSubword ν μ) :=
  decidable_of_iff (List.Sublist ν μ) isSubword_iff_sublist.symm

/-- Characterization of `IsSubword ν μ` via strictly increasing index embeddings. -/
theorem isSubword_iff_exists_orderEmbedding {n : ℕ} {ν μ : Word n} :
    IsSubword ν μ ↔
      ∃ f : Fin ν.length ↪o Fin μ.length, ∀ k : Fin ν.length, μ[(f k : ℕ)] = ν[(k : ℕ)] := by
  rw [isSubword_iff_sublist, List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun k ↦ by simpa [List.get_eq_getElem] using (hf k).symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun k ↦ by simpa [List.get_eq_getElem] using (hf k).symm⟩

@[simp, refl]
theorem isSubword_refl {n : ℕ} (μ : Word n) : IsSubword μ μ := by
  rw [isSubword_iff_sublist]

theorem isSubword_trans {n : ℕ} {σ ν μ : Word n}
    (h₁ : IsSubword σ ν) (h₂ : IsSubword ν μ) : IsSubword σ μ := by
  rw [isSubword_iff_sublist] at h₁ h₂ ⊢
  exact h₁.trans h₂

theorem isSubword_antisymm {n : ℕ} {ν μ : Word n}
    (h₁ : IsSubword ν μ) (h₂ : IsSubword μ ν) : ν = μ := by
  rw [isSubword_iff_sublist] at h₁ h₂
  exact h₁.antisymm h₂

@[simp]
theorem nil_isSubword {n : ℕ} (μ : Word n) : IsSubword [] μ := by
  rw [isSubword_iff_sublist]
  exact List.nil_sublist μ

@[simp]
theorem isSubword_nil {n : ℕ} {ν : Word n} : IsSubword ν [] ↔ ν = [] := by
  rw [isSubword_iff_sublist]
  exact List.sublist_nil

theorem length_le_of_isSubword {n : ℕ} {ν μ : Word n} (h : IsSubword ν μ) :
    ν.length ≤ μ.length := by
  rw [isSubword_iff_sublist] at h
  exact h.length_le

theorem eq_of_isSubword_of_length_eq {n : ℕ} {ν μ : Word n}
    (h : IsSubword ν μ) (hl : ν.length = μ.length) : ν = μ := by
  rw [isSubword_iff_sublist] at h
  exact h.eq_of_length hl

theorem isSubword_cons_self {n : ℕ} (i : Fin n) (μ : Word n) : IsSubword μ (i :: μ) := by
  rw [isSubword_iff_sublist]
  exact List.sublist_cons_self i μ

theorem isSubword_cons_of_isSubword {n : ℕ} (i : Fin n) {ν μ : Word n} (h : IsSubword ν μ) :
    IsSubword ν (i :: μ) := by
  rw [isSubword_iff_sublist] at h ⊢
  exact List.sublist_cons_of_sublist i h

theorem cons_isSubword_cons {n : ℕ} (i : Fin n) {ν μ : Word n} :
    IsSubword (i :: ν) (i :: μ) ↔ IsSubword ν μ := by
  rw [isSubword_iff_sublist, isSubword_iff_sublist]
  exact List.cons_sublist_cons

theorem isSubword_cons_iff {n : ℕ} (i : Fin n) {ν μ : Word n} :
    IsSubword ν (i :: μ) ↔ IsSubword ν μ ∨ ∃ ν', ν = i :: ν' ∧ IsSubword ν' μ := by
  cases ν with
  | nil => simp
  | cons a ν' =>
    rw [isSubword_iff_sublist, isSubword_iff_sublist, List.cons_sublist_cons']
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ν', rfl, by simpa [isSubword_iff_sublist] using h⟩
    · rintro (h | ⟨ν'', hEq, h⟩)
      · exact Or.inl h
      · cases hEq
        exact Or.inr ⟨rfl, isSubword_iff_sublist.mp h⟩

theorem isSubword_powLetter_iff {n : ℕ} {ν : Word n} {i : Fin n} {r : ℕ} :
    IsSubword ν (powLetter i r) ↔ ∃ k ≤ r, ν = powLetter i k := by
  rw [isSubword_iff_sublist, powLetter_eq_replicate, List.sublist_replicate_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (powLetter_eq_replicate i k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, powLetter_eq_replicate i k⟩

/-! ### Bounded word finsets and subword finsets -/

/-- The finite set of all words on `Fin n` of exact length `r`. -/
def wordsEq (n r : ℕ) : Finset (Word n) :=
  (Finset.univ : Finset (Fin r → Fin n)).image List.ofFn

@[simp]
theorem mem_wordsEq {n r : ℕ} {μ : Word n} : μ ∈ wordsEq n r ↔ μ.length = r := by
  simp only [wordsEq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro h
    refine ⟨fun k ↦ μ[(Fin.cast h.symm k : ℕ)], ?_⟩
    apply List.ext_get (by simp [h])
    intro k h₁ h₂
    simp

@[simp]
theorem card_wordsEq (n r : ℕ) : (wordsEq n r).card = n ^ r := by
  rw [wordsEq, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

@[simp]
theorem wordsEq_zero (n : ℕ) : wordsEq n 0 = {([] : Word n)} := by
  ext μ
  simp

theorem pairwiseDisjoint_wordsEq (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (wordsEq n) := by
  intro r₁ _ r₂ _ hne
  change Disjoint (wordsEq n r₁) (wordsEq n r₂)
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  rw [mem_wordsEq] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- The finite set of all words on `Fin n` of length at most `r`. -/
def wordsLe (n r : ℕ) : Finset (Word n) :=
  (Finset.range (r + 1)).biUnion (wordsEq n)

@[simp]
theorem mem_wordsLe {n r : ℕ} {μ : Word n} : μ ∈ wordsLe n r ↔ μ.length ≤ r := by
  simp only [wordsLe, Finset.mem_biUnion, Finset.mem_range, mem_wordsEq]
  constructor
  · rintro ⟨k, hk, hlen⟩
    lia
  · intro hlen
    exact ⟨μ.length, Nat.lt_succ_of_le hlen, rfl⟩

@[simp]
theorem wordsLe_zero (n : ℕ) : wordsLe n 0 = {([] : Word n)} := by
  ext μ
  simp

theorem wordsLe_succ (n r : ℕ) :
    wordsLe n (r + 1) = wordsLe n r ∪ wordsEq n (r + 1) := by
  ext μ
  simp only [Finset.mem_union, mem_wordsLe, mem_wordsEq]
  lia

theorem disjoint_wordsLe_wordsEq (n r : ℕ) :
    Disjoint (wordsLe n r) (wordsEq n (r + 1)) := by
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  rw [mem_wordsLe] at h₁
  rw [mem_wordsEq] at h₂
  lia

@[simp]
theorem card_wordsLe (n r : ℕ) :
    (wordsLe n r).card = ∑ k ∈ Finset.range (r + 1), n ^ k := by
  rw [wordsLe, Finset.card_biUnion (fun a _ b _ h ↦ pairwiseDisjoint_wordsEq n trivial trivial h)]
  refine Finset.sum_congr rfl fun k _ ↦ card_wordsEq n k

theorem wordsEq_subset_wordsLe (n r : ℕ) : wordsEq n r ⊆ wordsLe n r := by
  intro μ hμ
  rw [mem_wordsEq] at hμ
  rw [mem_wordsLe, hμ]

theorem wordsLe_mono {n r s : ℕ} (h : r ≤ s) : wordsLe n r ⊆ wordsLe n s := by
  intro μ hμ
  rw [mem_wordsLe] at hμ ⊢
  exact hμ.trans h

theorem nil_mem_wordsLe (n r : ℕ) : ([] : Word n) ∈ wordsLe n r := by
  simp

theorem cons_mem_wordsLe_succ {n r : ℕ} (i : Fin n) {μ : Word n} (h : μ ∈ wordsLe n r) :
    i :: μ ∈ wordsLe n (r + 1) := by
  rw [mem_wordsLe] at h ⊢
  simpa using Nat.succ_le_succ h

theorem tail_mem_wordsLe_of_cons {n r : ℕ} {i : Fin n} {μ : Word n}
    (h : i :: μ ∈ wordsLe n (r + 1)) : μ ∈ wordsLe n r := by
  rw [mem_wordsLe] at h ⊢
  simpa using Nat.le_of_succ_le_succ h

/-- The finite set of all words on `Fin n` of length strictly less than `r` (representing
the words of length at most `r - 1` cleanly for all `r : ℕ`, including `r = 0`). -/
def wordsLt (n r : ℕ) : Finset (Word n) :=
  (Finset.range r).biUnion (wordsEq n)

@[simp]
theorem mem_wordsLt {n r : ℕ} {μ : Word n} : μ ∈ wordsLt n r ↔ μ.length < r := by
  simp only [wordsLt, Finset.mem_biUnion, Finset.mem_range, mem_wordsEq]
  constructor
  · rintro ⟨k, hk, hlen⟩
    exact hlen ▸ hk
  · intro hlen
    exact ⟨μ.length, hlen, rfl⟩

@[simp]
theorem wordsLt_zero (n : ℕ) : wordsLt n 0 = ∅ := by
  ext μ
  simp

@[simp]
theorem wordsLt_succ (n r : ℕ) : wordsLt n (r + 1) = wordsLe n r := by
  ext μ
  simp [Nat.lt_succ_iff]

theorem wordsLt_eq_wordsLe_sub_one {n r : ℕ} (hr : 1 ≤ r) :
    wordsLt n r = wordsLe n (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  simp

theorem wordsLt_subset_wordsLe (n r : ℕ) : wordsLt n r ⊆ wordsLe n r := by
  intro μ hμ
  rw [mem_wordsLt] at hμ
  rw [mem_wordsLe]
  exact hμ.le

theorem disjoint_wordsLt_wordsEq (n r : ℕ) :
    Disjoint (wordsLt n r) (wordsEq n r) := by
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  rw [mem_wordsLt] at h₁
  rw [mem_wordsEq] at h₂
  lia

theorem wordsLe_eq_wordsLt_union_wordsEq (n r : ℕ) :
    wordsLe n r = wordsLt n r ∪ wordsEq n r := by
  ext μ
  simp only [Finset.mem_union, mem_wordsLe, mem_wordsLt, mem_wordsEq]
  exact Nat.le_iff_lt_or_eq

@[simp]
theorem card_wordsLt (n r : ℕ) :
    (wordsLt n r).card = ∑ k ∈ Finset.range r, n ^ k := by
  rw [wordsLt, Finset.card_biUnion (fun a _ b _ h ↦ pairwiseDisjoint_wordsEq n trivial trivial h)]
  refine Finset.sum_congr rfl fun k _ ↦ card_wordsEq n k

/-- The set of nonempty words `𝕄_n^+` on `Fin n`. -/
def wordsPos (n : ℕ) : Set (Word n) :=
  {μ : Word n | μ ≠ []}

@[simp]
theorem mem_wordsPos {n : ℕ} {μ : Word n} : μ ∈ wordsPos n ↔ μ ≠ [] := by
  unfold wordsPos
  rfl

/-- The finite set of nonempty words on `Fin n` of length at most `r`. -/
def wordsLePos (n r : ℕ) : Finset (Word n) :=
  (wordsLe n r).erase []

@[simp]
theorem mem_wordsLePos {n r : ℕ} {μ : Word n} :
    μ ∈ wordsLePos n r ↔ μ ≠ [] ∧ μ.length ≤ r := by
  simp [wordsLePos]

theorem coe_wordsLePos (n r : ℕ) :
    (wordsLePos n r : Set (Word n)) = wordsPos n ∩ (wordsLe n r : Set (Word n)) := by
  ext μ
  simp

@[simp]
theorem wordsLePos_zero (n : ℕ) : wordsLePos n 0 = ∅ := by
  ext μ
  simp

theorem wordsLePos_subset_wordsLe (n r : ℕ) : wordsLePos n r ⊆ wordsLe n r :=
  Finset.erase_subset _ _

theorem insert_nil_wordsLePos (n r : ℕ) :
    insert ([] : Word n) (wordsLePos n r) = wordsLe n r :=
  Finset.insert_erase (nil_mem_wordsLe n r)

/-- The finite set of all subwords of `μ`. -/
def subwords {n : ℕ} (μ : Word n) : Finset (Word n) :=
  μ.sublists'.toFinset

@[simp]
theorem mem_subwords {n : ℕ} {ν μ : Word n} : ν ∈ subwords μ ↔ IsSubword ν μ := by
  rw [subwords, List.mem_toFinset, List.mem_sublists', isSubword_iff_sublist]

theorem self_mem_subwords {n : ℕ} (μ : Word n) : μ ∈ subwords μ :=
  mem_subwords.mpr (isSubword_refl μ)

theorem nil_mem_subwords {n : ℕ} (μ : Word n) : [] ∈ subwords μ :=
  mem_subwords.mpr (nil_isSubword μ)

@[simp]
theorem subwords_nil (n : ℕ) : subwords ([] : Word n) = {[]} := by
  ext ν
  simp

theorem subwords_cons {n : ℕ} (i : Fin n) (μ : Word n) :
    subwords (i :: μ) = subwords μ ∪ (subwords μ).image (i :: ·) := by
  ext ν
  simp only [Finset.mem_union, Finset.mem_image, mem_subwords, isSubword_cons_iff]
  constructor
  · rintro (h | ⟨ν', rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ν', h, rfl⟩
  · rintro (h | ⟨ν', h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ν', rfl, h⟩

theorem subwords_mono {n : ℕ} {ν μ : Word n} (h : IsSubword ν μ) :
    subwords ν ⊆ subwords μ := by
  intro σ hσ
  rw [mem_subwords] at hσ ⊢
  exact isSubword_trans hσ h

theorem subwords_subset_wordsLe {n r : ℕ} {μ : Word n} (hμ : μ ∈ wordsLe n r) :
    subwords μ ⊆ wordsLe n r := by
  intro ν hν
  rw [mem_subwords] at hν
  rw [mem_wordsLe] at hμ ⊢
  exact (length_le_of_isSubword hν).trans hμ

/-- Embed single-generator words `Word 1` into `Word n` by mapping the unique letter to `i`. -/
def embedWord {n : ℕ} (i : Fin n) (μ : Word 1) : Word n :=
  μ.map fun _ ↦ i

@[simp]
theorem embedWord_nil {n : ℕ} (i : Fin n) : embedWord i [] = [] := by
  unfold embedWord
  rfl

@[simp]
theorem embedWord_cons {n : ℕ} (i : Fin n) (j : Fin 1) (μ : Word 1) :
    embedWord i (j :: μ) = i :: embedWord i μ := by
  unfold embedWord
  rfl

@[simp]
theorem length_embedWord {n : ℕ} (i : Fin n) (μ : Word 1) :
    (embedWord i μ).length = μ.length := by
  simp [embedWord]

theorem embedWord_eq_powLetter {n : ℕ} (i : Fin n) (μ : Word 1) :
    embedWord i μ = powLetter i μ.length := by
  induction μ with
  | nil => simp
  | cons _ μ ih => simp [ih, powLetter_succ]

theorem embedWord_injective {n : ℕ} (i : Fin n) : Function.Injective (embedWord i) := by
  intro μ ν h
  have hl : μ.length = ν.length := by
    simpa [length_embedWord] using congrArg List.length h
  exact List.ext_get hl fun k h₁ h₂ ↦ Subsingleton.elim _ _

@[simp]
theorem wordsEq_one (r : ℕ) : wordsEq 1 r = {powLetter (0 : Fin 1) r} := by
  ext μ
  rw [Finset.mem_singleton, mem_wordsEq]
  constructor
  · intro h
    refine List.ext_get (by simpa using h) fun k h₁ h₂ ↦ Subsingleton.elim _ _
  · rintro rfl
    simp

theorem card_wordsLt_one (r : ℕ) : (wordsLt 1 r).card = r := by
  simp

/-! ### Multi-index L1-norm, indicator functions, and `J_μ` -/

/-- The $\ell_1$-norm $|\beta|_1 = \sum_{a \in \iota} \beta(a)$ on finitely indexed tuples
`ι → ℕ`. -/
def l1Norm {ι : Type*} [Fintype ι] (β : ι → ℕ) : ℕ :=
  ∑ a : ι, β a

theorem l1Norm_apply {ι : Type*} [Fintype ι] (β : ι → ℕ) :
    l1Norm β = ∑ a : ι, β a := by
  unfold l1Norm
  rfl

theorem l1Norm_eq_finsupp_degree {ι : Type*} [Fintype ι] (β : ι → ℕ) :
    l1Norm β = (Finsupp.equivFunOnFinite.symm β).degree := by
  rw [l1Norm_apply, Finsupp.degree_eq_sum]
  rfl

@[simp]
theorem l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : ι → ℕ) = 0 := by
  simp [l1Norm]

@[simp]
theorem l1Norm_add {ι : Type*} [Fintype ι] (β₁ β₂ : ι → ℕ) :
    l1Norm (β₁ + β₂) = l1Norm β₁ + l1Norm β₂ := by
  simp [l1Norm, Finset.sum_add_distrib]

@[simp]
theorem l1Norm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) (k : ℕ) :
    l1Norm (Pi.single x k) = k := by
  simp [l1Norm]

theorem l1Norm_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℕ) :
    l1Norm (∑ k ∈ s, f k) = ∑ k ∈ s, l1Norm (f k) := by
  simp only [l1Norm_apply, Finset.sum_apply]
  exact Finset.sum_comm

@[simp]
theorem l1Norm_eq_zero_iff {ι : Type*} [Fintype ι] {β : ι → ℕ} :
    l1Norm β = 0 ↔ β = 0 := by
  simp [l1Norm, funext_iff]

theorem apply_le_l1Norm {ι : Type*} [Fintype ι] (β : ι → ℕ) (x : ι) :
    β x ≤ l1Norm β :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)

theorem l1Norm_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → ℕ} :
    l1Norm β = 1 ↔ ∃ a : ι, β = Pi.single a 1 := by
  constructor
  · intro h
    have hne : ∃ a : ι, β a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hz : l1Norm β = 0 := l1Norm_eq_zero_iff.mpr (funext hall)
      lia
    rcases hne with ⟨a, ha⟩
    have ha1 : β a = 1 :=
      Nat.le_antisymm (h ▸ apply_le_l1Norm β a) (Nat.pos_of_ne_zero ha)
    refine ⟨a, funext fun b ↦ ?_⟩
    by_cases hb : b = a
    · subst hb
      simp [ha1]
    · have hsub : β a + β b ≤ l1Norm β := by
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({a, b} : Finset ι)) (f := β)
          fun _ ↦ Nat.zero_le _
        simpa [Finset.sum_pair (Ne.symm hb), l1Norm_apply] using hle
      rw [h, ha1] at hsub
      rw [Pi.single_eq_of_ne hb]
      lia
  · rintro ⟨a, rfl⟩
    simp

/-- The constant zero multi-index `j_const` on the subwords of `μ`. -/
def jConst {n : ℕ} (μ : Word n) : ↥(subwords μ) → ℕ := fun _ ↦ 0

@[simp]
theorem jConst_apply {n : ℕ} (μ : Word n) (σ : ↥(subwords μ)) : jConst μ σ = 0 := by
  unfold jConst
  rfl

theorem jConst_eq_zero {n : ℕ} (μ : Word n) : jConst μ = 0 := by
  unfold jConst
  rfl

theorem l1Norm_jConst {n : ℕ} (μ : Word n) : l1Norm (jConst μ) = 0 := by
  simp [jConst_eq_zero]

/-- The indicator multi-index `j_ν` on the subwords of `μ`, taking `1` at `ν` and `0`
elsewhere. -/
def jInd {n : ℕ} {μ : Word n} (ν : ↥(subwords μ)) : ↥(subwords μ) → ℕ :=
  Pi.single ν 1

theorem jInd_apply {n : ℕ} {μ : Word n} (ν σ : ↥(subwords μ)) :
    jInd ν σ = if σ = ν then 1 else 0 := by
  rw [jInd, Pi.single_apply]

@[simp]
theorem jInd_apply_self {n : ℕ} {μ : Word n} (ν : ↥(subwords μ)) :
    jInd ν ν = 1 := by
  simp [jInd]

theorem jInd_apply_of_ne {n : ℕ} {μ : Word n} {ν σ : ↥(subwords μ)} (h : σ ≠ ν) :
    jInd ν σ = 0 := by
  simp [jInd, h]

theorem jInd_injective {n : ℕ} {μ : Word n} : Function.Injective (jInd (μ := μ)) := by
  intro ν₁ ν₂ h
  have h1 := congrFun h ν₁
  rw [jInd_apply_self, jInd_apply] at h1
  split_ifs at h1 with heq
  exact heq

theorem jInd_ne_jConst {n : ℕ} {μ : Word n} (ν : ↥(subwords μ)) :
    jInd ν ≠ jConst μ := by
  intro h
  have h1 := congrFun h ν
  simp [jInd_apply_self] at h1

@[simp]
theorem l1Norm_jInd {n : ℕ} {μ : Word n} (ν : ↥(subwords μ)) :
    l1Norm (jInd ν) = 1 := by
  simp [jInd]

/-- The finite set `J_μ` of multi-indices on `subwords μ` arising in the Taylor expansion of
`δ_μ(a + π^r u)`. -/
def JSet {n : ℕ} (p : ℕ) (μ : Word n) : Finset (↥(subwords μ) → ℕ) :=
  let B := p ^ μ.length
  insert (jInd ⟨μ, self_mem_subwords μ⟩)
    ((Fintype.piFinset fun _ : ↥(subwords μ) ↦ Finset.range (B + 1)).filter
      fun j ↦ j ⟨μ, self_mem_subwords μ⟩ = 0 ∧ l1Norm j ≤ B)

@[simp]
theorem mem_JSet {n : ℕ} {p : ℕ} {μ : Word n} {j : ↥(subwords μ) → ℕ} :
    j ∈ JSet p μ ↔
      (j ⟨μ, self_mem_subwords μ⟩ = 0 ∧ l1Norm j ≤ p ^ μ.length) ∨
        j = jInd ⟨μ, self_mem_subwords μ⟩ := by
  rw [JSet, Finset.mem_insert, Finset.mem_filter, Fintype.mem_piFinset, or_comm]
  constructor
  · rintro (⟨-, hjμ, hnorm⟩ | h)
    · exact Or.inl ⟨hjμ, hnorm⟩
    · exact Or.inr h
  · rintro (⟨hjμ, hnorm⟩ | h)
    · refine Or.inl ⟨fun ν ↦ ?_, hjμ, hnorm⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (apply_le_l1Norm j ν).trans hnorm
    · exact Or.inr h

theorem jConst_mem_JSet {n : ℕ} (p : ℕ) (μ : Word n) : jConst μ ∈ JSet p μ := by
  rw [mem_JSet]
  exact Or.inl ⟨rfl, by simp [jConst_eq_zero]⟩

theorem jInd_self_mem_JSet {n : ℕ} (p : ℕ) (μ : Word n) :
    jInd ⟨μ, self_mem_subwords μ⟩ ∈ JSet p μ := by
  rw [mem_JSet]
  exact Or.inr rfl

theorem jInd_mem_JSet {n : ℕ} {p : ℕ} (hp : 1 ≤ p) {μ : Word n} (ν : ↥(subwords μ)) :
    jInd ν ∈ JSet p μ := by
  by_cases hν : ν = ⟨μ, self_mem_subwords μ⟩
  · subst hν
    exact jInd_self_mem_JSet p μ
  · rw [mem_JSet]
    refine Or.inl ⟨jInd_apply_of_ne (Ne.symm hν), ?_⟩
    rw [l1Norm_jInd]
    exact Nat.one_le_pow _ _ hp

theorem l1Norm_le_of_mem_JSet {n : ℕ} {p : ℕ} (hp : 1 ≤ p) {μ : Word n}
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) :
    l1Norm j ≤ p ^ μ.length := by
  rw [mem_JSet] at hj
  rcases hj with ⟨_, hnorm⟩ | rfl
  · exact hnorm
  · rw [l1Norm_jInd]
    exact Nat.one_le_pow _ _ hp

/-- Map a subword `ν` of `μ` to the subword `i :: ν` of `i :: μ`. -/
def consSub {n : ℕ} (i : Fin n) (μ : Word n) (ν : ↥(subwords μ)) :
    ↥(subwords (i :: μ)) :=
  ⟨i :: ν.1, mem_subwords.mpr ((cons_isSubword_cons i).mpr (mem_subwords.mp ν.2))⟩

@[simp]
theorem consSub_coe {n : ℕ} (i : Fin n) (μ : Word n) (ν : ↥(subwords μ)) :
    (consSub i μ ν).1 = i :: ν.1 := by
  unfold consSub
  rfl

theorem consSub_injective {n : ℕ} (i : Fin n) (μ : Word n) :
    Function.Injective (consSub i μ) := by
  intro ν₁ ν₂ h
  apply Subtype.ext
  have h1 := congrArg Subtype.val h
  simpa using h1

/-- Include a subword `ν` of `μ` as a subword of `i :: μ`. -/
def inclConsSub {n : ℕ} (i : Fin n) (μ : Word n) (ν : ↥(subwords μ)) :
    ↥(subwords (i :: μ)) :=
  ⟨ν.1, mem_subwords.mpr (isSubword_cons_of_isSubword i (mem_subwords.mp ν.2))⟩

@[simp]
theorem inclConsSub_coe {n : ℕ} (i : Fin n) (μ : Word n) (ν : ↥(subwords μ)) :
    (inclConsSub i μ ν).1 = ν.1 := by
  unfold inclConsSub
  rfl

theorem inclConsSub_injective {n : ℕ} (i : Fin n) (μ : Word n) :
    Function.Injective (inclConsSub i μ) := by
  intro ν₁ ν₂ h
  apply Subtype.ext
  have h1 := congrArg Subtype.val h
  simpa using h1

/-- Lift a multi-index on `subwords μ` to `subwords (i :: μ)` by prepending `i` to each
subword in the support (corresponding to applying `φ_i` to a monomial). -/
def liftCons {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ) :
    ↥(subwords (i :: μ)) → ℕ :=
  fun σ ↦ match σ.1 with
    | [] => 0
    | a :: ν =>
      if h : a = i ∧ IsSubword ν μ then j ⟨ν, mem_subwords.mpr h.2⟩ else 0

@[simp]
theorem liftCons_consSub {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ)
    (ν : ↥(subwords μ)) : liftCons i μ j (consSub i μ ν) = j ν := by
  have hν : IsSubword ν.1 μ := mem_subwords.mp ν.2
  simp [liftCons, consSub, hν]

theorem liftCons_eq_zero_of_not_range {n : ℕ} (i : Fin n) (μ : Word n)
    (j : ↥(subwords μ) → ℕ) {σ : ↥(subwords (i :: μ))}
    (hσ : σ ∉ Set.range (consSub i μ)) : liftCons i μ j σ = 0 := by
  rcases σ with ⟨σv, hσv⟩
  cases σv with
  | nil => simp [liftCons]
  | cons a ν =>
    simp only [liftCons]
    split_ifs with h
    · exfalso
      apply hσ
      refine ⟨⟨ν, mem_subwords.mpr h.2⟩, Subtype.ext ?_⟩
      simp [h.1]
    · rfl

theorem liftCons_injective {n : ℕ} (i : Fin n) (μ : Word n) :
    Function.Injective (liftCons i μ) := by
  intro j₁ j₂ h
  ext ν
  have := congrFun h (consSub i μ ν)
  simpa using this

@[simp]
theorem liftCons_jConst {n : ℕ} (i : Fin n) (μ : Word n) :
    liftCons i μ (jConst μ) = jConst (i :: μ) := by
  ext σ
  rcases σ with ⟨σv, _⟩
  cases σv <;> simp [liftCons, jConst]

@[simp]
theorem liftCons_jInd {n : ℕ} (i : Fin n) (μ : Word n) (ν : ↥(subwords μ)) :
    liftCons i μ (jInd ν) = jInd (consSub i μ ν) := by
  ext σ
  by_cases hσ : ∃ ν', σ = consSub i μ ν'
  · rcases hσ with ⟨ν', rfl⟩
    rw [liftCons_consSub, jInd_apply, jInd_apply]
    simp [(consSub_injective i μ).eq_iff]
  · have hmem : σ ∉ Set.range (consSub i μ) := fun ⟨ν', hEq⟩ ↦ hσ ⟨ν', hEq.symm⟩
    rw [liftCons_eq_zero_of_not_range i μ _ hmem, jInd_apply_of_ne]
    intro hEq
    exact hmem ⟨ν, hEq.symm⟩

@[simp]
theorem l1Norm_liftCons {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ) :
    l1Norm (liftCons i μ j) = l1Norm j := by
  rw [l1Norm_apply, l1Norm_apply]
  let s : Finset ↥(subwords (i :: μ)) := Finset.univ.image (consSub i μ)
  have hs : ∀ σ ∈ (Finset.univ : Finset ↥(subwords (i :: μ))),
      σ ∉ s → liftCons i μ j σ = 0 := by
    intro σ _ hns
    apply liftCons_eq_zero_of_not_range
    rintro ⟨ν, rfl⟩
    exact hns (Finset.mem_image_of_mem _ (Finset.mem_univ ν))
  rw [← Finset.sum_subset (Finset.subset_univ s) hs]
  rw [Finset.sum_image (fun a _ b _ hab ↦ consSub_injective i μ hab)]
  refine Finset.sum_congr rfl fun ν _ ↦ liftCons_consSub i μ j ν

theorem liftCons_mem_JSet {n p : ℕ} (i : Fin n) {μ : Word n}
    {j : ↥(subwords μ) → ℕ} (hj : j ∈ JSet p μ) :
    liftCons i μ j ∈ JSet p (i :: μ) := by
  rw [mem_JSet] at hj ⊢
  rcases hj with ⟨hjμ, hnorm⟩ | rfl
  · refine Or.inl ⟨?_, ?_⟩
    · have hself : (⟨i :: μ, self_mem_subwords (i :: μ)⟩ : ↥(subwords (i :: μ))) =
          consSub i μ ⟨μ, self_mem_subwords μ⟩ := rfl
      rw [hself, liftCons_consSub, hjμ]
    · rw [l1Norm_liftCons]
      by_cases hp : p = 0
      · subst hp
        cases μ with
        | nil =>
          have hj0 : j = 0 := by
            ext σ
            have hσ : σ = ⟨[], self_mem_subwords []⟩ := by
              apply Subtype.ext
              exact isSubword_nil.mp (mem_subwords.mp σ.2)
            rw [hσ, hjμ]
            rfl
          subst hj0
          simp
        | cons _ _ =>
          simpa using hnorm
      · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
        exact hnorm.trans (Nat.pow_le_pow_right hp1 (by simp))
  · refine Or.inr ?_
    rw [liftCons_jInd]
    rfl

/-- Restrict a multi-index on `subwords (i :: μ)` to `subwords μ` via `ν ↦ j(i :: ν)`. -/
def restrictCons {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords (i :: μ)) → ℕ) :
    ↥(subwords μ) → ℕ :=
  fun ν ↦ j (consSub i μ ν)

@[simp]
theorem restrictCons_apply {n : ℕ} (i : Fin n) (μ : Word n)
    (j : ↥(subwords (i :: μ)) → ℕ) (ν : ↥(subwords μ)) :
    restrictCons i μ j ν = j (consSub i μ ν) := by
  unfold restrictCons
  rfl

@[simp]
theorem restrictCons_liftCons {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ) :
    restrictCons i μ (liftCons i μ j) = j := by
  ext ν
  simp

theorem l1Norm_restrictCons_le {n : ℕ} (i : Fin n) (μ : Word n)
    (j : ↥(subwords (i :: μ)) → ℕ) :
    l1Norm (restrictCons i μ j) ≤ l1Norm j := by
  rw [l1Norm_apply, l1Norm_apply]
  have hsum : ∑ ν : ↥(subwords μ), j (consSub i μ ν) =
      ∑ σ ∈ Finset.univ.image (consSub i μ), j σ := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ consSub_injective i μ hab)]
  rw [show (∑ ν : ↥(subwords μ), restrictCons i μ j ν) =
      ∑ ν : ↥(subwords μ), j (consSub i μ ν) from rfl, hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem l1Norm_restrictCons_eq_of_support {n : ℕ} (i : Fin n) (μ : Word n)
    {j : ↥(subwords (i :: μ)) → ℕ}
    (hsupp : ∀ σ : ↥(subwords (i :: μ)), j σ ≠ 0 → ∃ ν : ↥(subwords μ), σ = consSub i μ ν) :
    l1Norm (restrictCons i μ j) = l1Norm j := by
  rw [l1Norm_apply, l1Norm_apply]
  let s : Finset ↥(subwords (i :: μ)) := Finset.univ.image (consSub i μ)
  have hs : ∀ σ ∈ (Finset.univ : Finset ↥(subwords (i :: μ))), σ ∉ s → j σ = 0 := by
    intro σ _ hns
    by_contra hne
    rcases hsupp σ hne with ⟨ν, rfl⟩
    exact hns (Finset.mem_image_of_mem _ (Finset.mem_univ ν))
  rw [← Finset.sum_subset (Finset.subset_univ s) hs]
  rw [Finset.sum_image (fun a _ b _ hab ↦ consSub_injective i μ hab)]
  rfl

/-- Extend a multi-index on `subwords μ` by zero to `subwords (i :: μ)`. -/
def liftSub {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ) :
    ↥(subwords (i :: μ)) → ℕ :=
  fun σ ↦ if h : IsSubword σ.1 μ then j ⟨σ.1, mem_subwords.mpr h⟩ else 0

@[simp]
theorem liftSub_inclConsSub {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ)
    (ν : ↥(subwords μ)) : liftSub i μ j (inclConsSub i μ ν) = j ν := by
  have hν : IsSubword ν.1 μ := mem_subwords.mp ν.2
  simp [liftSub, inclConsSub, hν]

@[simp]
theorem liftSub_apply_self_cons {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ) :
    liftSub i μ j ⟨i :: μ, self_mem_subwords (i :: μ)⟩ = 0 := by
  have hnot : ¬ IsSubword (i :: μ) μ := by
    intro h
    have hl := length_le_of_isSubword h
    simp at hl
  simp [liftSub, hnot]

theorem liftSub_eq_zero_of_not_range {n : ℕ} (i : Fin n) (μ : Word n)
    (j : ↥(subwords μ) → ℕ) {σ : ↥(subwords (i :: μ))}
    (hσ : σ ∉ Set.range (inclConsSub i μ)) : liftSub i μ j σ = 0 := by
  simp only [liftSub]
  split_ifs with h
  · exfalso
    apply hσ
    exact ⟨⟨σ.1, mem_subwords.mpr h⟩, Subtype.ext rfl⟩
  · rfl

@[simp]
theorem l1Norm_liftSub {n : ℕ} (i : Fin n) (μ : Word n) (j : ↥(subwords μ) → ℕ) :
    l1Norm (liftSub i μ j) = l1Norm j := by
  rw [l1Norm_apply, l1Norm_apply]
  let s : Finset ↥(subwords (i :: μ)) := Finset.univ.image (inclConsSub i μ)
  have hs : ∀ σ ∈ (Finset.univ : Finset ↥(subwords (i :: μ))),
      σ ∉ s → liftSub i μ j σ = 0 := by
    intro σ _ hns
    apply liftSub_eq_zero_of_not_range
    rintro ⟨ν, rfl⟩
    exact hns (Finset.mem_image_of_mem _ (Finset.mem_univ ν))
  rw [← Finset.sum_subset (Finset.subset_univ s) hs]
  rw [Finset.sum_image (fun a _ b _ hab ↦ inclConsSub_injective i μ hab)]
  refine Finset.sum_congr rfl fun ν _ ↦ liftSub_inclConsSub i μ j ν

theorem sum_liftSub_mem_JSet {n p : ℕ} (i : Fin n) {μ : Word n}
    (j : Fin p → ↥(JSet p μ)) :
    (∑ k : Fin p, liftSub i μ (j k).1) ∈ JSet p (i :: μ) := by
  rw [mem_JSet]
  refine Or.inl ⟨?_, ?_⟩
  · simp [Finset.sum_apply]
  · rw [l1Norm_sum]
    by_cases hp : p = 0
    · subst hp
      simp
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
      calc
        ∑ k : Fin p, l1Norm (liftSub i μ (j k).1)
          = ∑ k : Fin p, l1Norm (j k).1 := by simp [l1Norm_liftSub]
        _ ≤ ∑ _k : Fin p, p ^ μ.length :=
          Finset.sum_le_sum fun k _ ↦ l1Norm_le_of_mem_JSet hp1 (j k).2
        _ = p * p ^ μ.length := by simp
        _ = p ^ (i :: μ).length := by simp [pow_succ']

/-! ### Bounded multi-index families for Section 4 -/

/-- The finite set `\mathfrak{B}` of multi-indices `β : wordsLt n r → ℕ` with `β(μ) < p`
for every word `μ` of length `< r`. -/
def BetaSet (n r p : ℕ) : Finset (↥(wordsLt n r) → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range p

@[simp]
theorem mem_BetaSet {n r p : ℕ} {β : ↥(wordsLt n r) → ℕ} :
    β ∈ BetaSet n r p ↔ ∀ μ : ↥(wordsLt n r), β μ < p := by
  simp [BetaSet]

@[simp]
theorem card_BetaSet (n r p : ℕ) :
    (BetaSet n r p).card = p ^ (wordsLt n r).card := by
  simp [BetaSet]

/-- The `r` words `i^0, i^1, ..., i^(r-1)` along a single generator `i : Fin n`. -/
def powAxisWords (n r : ℕ) (i : Fin n) : Finset (Word n) :=
  (Finset.range r).image (powLetter i)

@[simp]
theorem mem_powAxisWords {n r : ℕ} {i : Fin n} {μ : Word n} :
    μ ∈ powAxisWords n r i ↔ ∃ j < r, μ = powLetter i j := by
  simp only [powAxisWords, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

theorem powAxisWords_subset_wordsLt (n r : ℕ) (i : Fin n) :
    powAxisWords n r i ⊆ wordsLt n r := by
  intro μ hμ
  rw [mem_powAxisWords] at hμ
  rcases hμ with ⟨j, hj, rfl⟩
  simpa using hj

@[simp]
theorem card_powAxisWords (n r : ℕ) (i : Fin n) :
    (powAxisWords n r i).card = r := by
  rw [powAxisWords, Finset.card_image_of_injective _ (powLetter_inj i), Finset.card_range]

/-- The subset `B ⊆ \mathfrak{B}` of multi-indices supported on `{i^j | j < r}`. -/
def BetaAxisSet (n r p : ℕ) (i : Fin n) : Finset (↥(wordsLt n r) → ℕ) :=
  Fintype.piFinset fun μ : ↥(wordsLt n r) ↦
    if μ.1 ∈ powAxisWords n r i then Finset.range p else {0}

@[simp]
theorem mem_BetaAxisSet {n r p : ℕ} {i : Fin n} {β : ↥(wordsLt n r) → ℕ} :
    β ∈ BetaAxisSet n r p i ↔
      β ∈ BetaSet n r p ∧ ∀ μ : ↥(wordsLt n r), μ.1 ∉ powAxisWords n r i → β μ = 0 := by
  simp only [BetaAxisSet, Fintype.mem_piFinset, mem_BetaSet]
  constructor
  · intro h
    refine ⟨fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
    · by_cases hm : μ.1 ∈ powAxisWords n r i
      · have hμ := h μ
        simp only [hm, ite_true, Finset.mem_range] at hμ
        exact hμ
      · have hμ0 := h μ
        simp only [hm, ite_false, Finset.mem_singleton] at hμ0
        have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_wordsLt.mp μ.2)
        have h0 := h (⟨[], by simp [hr]⟩ : ↥(wordsLt n r))
        have hi0 : ([] : Word n) ∈ powAxisWords n r i := by
          rw [mem_powAxisWords]
          exact ⟨0, hr, rfl⟩
        simp only [hi0, ite_true, Finset.mem_range] at h0
        exact hμ0 ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) h0
    · have hμ' := h μ
      simp only [hμ, ite_false, Finset.mem_singleton] at hμ'
      exact hμ'
  · rintro ⟨hlt, hzero⟩ μ
    split_ifs with hm
    · exact Finset.mem_range.mpr (hlt μ)
    · exact Finset.mem_singleton.mpr (hzero μ hm)

theorem BetaAxisSet_subset_BetaSet (n r p : ℕ) (i : Fin n) :
    BetaAxisSet n r p i ⊆ BetaSet n r p := by
  intro β hβ
  exact (mem_BetaAxisSet.mp hβ).1

@[simp]
theorem card_BetaAxisSet (n r p : ℕ) (i : Fin n) :
    (BetaAxisSet n r p i).card = p ^ r := by
  classical
  rw [BetaAxisSet, Fintype.card_piFinset]
  have hprod :
      (∏ μ : ↥(wordsLt n r),
          (if μ.1 ∈ powAxisWords n r i then Finset.range p else {0}).card) =
        ∏ μ ∈ (Finset.univ : Finset ↥(wordsLt n r)).filter
          (fun μ ↦ μ.1 ∈ powAxisWords n r i), p := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun μ : ↥(wordsLt n r) ↦ μ.1 ∈ powAxisWords n r i)]
    have h1 :
        (∏ μ ∈ Finset.univ.filter (fun μ : ↥(wordsLt n r) ↦ μ.1 ∈ powAxisWords n r i),
            (if μ.1 ∈ powAxisWords n r i then Finset.range p else {0}).card) =
          ∏ μ ∈ Finset.univ.filter (fun μ : ↥(wordsLt n r) ↦ μ.1 ∈ powAxisWords n r i), p := by
      refine Finset.prod_congr rfl fun μ hμ ↦ ?_
      rw [Finset.mem_filter] at hμ
      simp [hμ.2]
    have h2 :
        (∏ μ ∈ Finset.univ.filter (fun μ : ↥(wordsLt n r) ↦ ¬ μ.1 ∈ powAxisWords n r i),
            (if μ.1 ∈ powAxisWords n r i then Finset.range p else {0}).card) = 1 := by
      refine Finset.prod_eq_one fun μ hμ ↦ ?_
      rw [Finset.mem_filter] at hμ
      simp [hμ.2]
    rw [h1, h2, mul_one]
  rw [hprod, Finset.prod_const]
  suffices hcard :
      ((Finset.univ : Finset ↥(wordsLt n r)).filter
          (fun μ ↦ μ.1 ∈ powAxisWords n r i)).card = (powAxisWords n r i).card by
    rw [hcard, card_powAxisWords]
  refine Finset.card_bij (fun μ _ ↦ μ.1) ?_ ?_ ?_
  · intro μ hμ
    rw [Finset.mem_filter] at hμ
    exact hμ.2
  · intro μ₁ _ μ₂ _ h
    exact Subtype.ext h
  · intro w hw
    refine ⟨⟨w, powAxisWords_subset_wordsLt n r i hw⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hw⟩

/-- Equivalence between `BetaAxisSet n r p i` (multi-indices in `\mathfrak{B}` supported on
`{i^j | j < r}`) and tuples `Fin r → Fin p`. -/
def betaAxisEquiv (n r p : ℕ) (i : Fin n) (hp : 0 < p) :
    ↥(BetaAxisSet n r p i) ≃ (Fin r → Fin p) where
  toFun β k :=
    ⟨β.1 ⟨powLetter i k, mem_wordsLt.mpr (by simp)⟩,
      mem_BetaSet.mp (mem_BetaAxisSet.mp β.2).1
        ⟨powLetter i k, mem_wordsLt.mpr (by simp)⟩⟩
  invFun v :=
    ⟨fun μ ↦ if h : μ.1.length < r ∧ μ.1 = powLetter i μ.1.length then
        (v ⟨μ.1.length, h.1⟩).1
      else 0,
      mem_BetaAxisSet.mpr ⟨mem_BetaSet.mpr fun μ ↦ by
        split_ifs with h
        · exact (v ⟨μ.1.length, h.1⟩).isLt
        · exact hp,
        fun μ hμ ↦ by
          split_ifs with h
          · exfalso
            apply hμ
            rw [mem_powAxisWords]
            exact ⟨μ.1.length, h.1, h.2⟩
          · rfl⟩⟩
  left_inv β := by
    apply Subtype.ext
    ext μ
    dsimp only
    split_ifs with h
    · exact congrArg β.1 (Subtype.ext h.2.symm)
    · have hm : μ.1 ∉ powAxisWords n r i := by
        rw [mem_powAxisWords]
        rintro ⟨j, hj, hEq⟩
        apply h
        refine ⟨?_, ?_⟩
        · simpa [hEq] using hj
        · simp [hEq]
      exact ((mem_BetaAxisSet.mp β.2).2 μ hm).symm
  right_inv v := by
    ext k
    simp

theorem betaAxisEquiv_apply (n r p : ℕ) (i : Fin n) (hp : 0 < p)
    (β : ↥(BetaAxisSet n r p i)) (k : Fin r) :
    (betaAxisEquiv n r p i hp β k : ℕ) = β.1 ⟨powLetter i k, mem_wordsLt.mpr (by simp)⟩ := by
  unfold betaAxisEquiv
  rfl

@[simp]
theorem betaAxisEquiv_symm_apply_powLetter (n r p : ℕ) (i : Fin n) (hp : 0 < p)
    (v : Fin r → Fin p) (k : Fin r) :
    ((betaAxisEquiv n r p i hp).symm v).1 ⟨powLetter i k, mem_wordsLt.mpr (by simp)⟩ =
      (v k : ℕ) := by
  unfold betaAxisEquiv
  simp

@[simp]
theorem betaAxisEquiv_symm_apply_of_notMem (n r p : ℕ) (i : Fin n) (hp : 0 < p)
    (v : Fin r → Fin p) {μ : ↥(wordsLt n r)} (hμ : μ.1 ∉ powAxisWords n r i) :
    ((betaAxisEquiv n r p i hp).symm v).1 μ = 0 :=
  (mem_BetaAxisSet.mp ((betaAxisEquiv n r p i hp).symm v).2).2 μ hμ

/-- The finite set of multi-indices `γ : ι → ℕ` with `l1Norm γ ≤ k`. -/
def multiIndexLe (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι ↦ Finset.range (k + 1)).filter fun γ ↦ l1Norm γ ≤ k

/-- The finite set of multi-indices `γ : ι → ℕ` with `l1Norm γ = k`. -/
def multiIndexEq (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι ↦ Finset.range (k + 1)).filter fun γ ↦ l1Norm γ = k

@[simp]
theorem mem_multiIndexLe {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {γ : ι → ℕ} :
    γ ∈ multiIndexLe ι k ↔ l1Norm γ ≤ k := by
  simp only [multiIndexLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun a ↦ (apply_le_l1Norm γ a).trans hk, hk⟩⟩

@[simp]
theorem mem_multiIndexEq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {γ : ι → ℕ} :
    γ ∈ multiIndexEq ι k ↔ l1Norm γ = k := by
  simp only [multiIndexEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun a ↦ (apply_le_l1Norm γ a).trans hk.le, hk⟩⟩

theorem multiIndexEq_subset_multiIndexLe (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    multiIndexEq ι k ⊆ multiIndexLe ι k := by
  intro γ hγ
  rw [mem_multiIndexEq] at hγ
  rw [mem_multiIndexLe, hγ]

@[simp]
theorem multiIndexLe_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    multiIndexLe ι 0 = {0} := by
  ext γ
  simp

@[simp]
theorem multiIndexEq_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    multiIndexEq ι 0 = {0} := by
  ext γ
  simp

theorem multiIndexLe_succ (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    multiIndexLe ι (k + 1) = multiIndexLe ι k ∪ multiIndexEq ι (k + 1) := by
  ext γ
  simp only [Finset.mem_union, mem_multiIndexLe, mem_multiIndexEq]
  exact Nat.le_succ_iff

theorem disjoint_multiIndexLe_multiIndexEq (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Disjoint (multiIndexLe ι k) (multiIndexEq ι (k + 1)) := by
  rw [Finset.disjoint_left]
  intro γ h₁ h₂
  rw [mem_multiIndexLe] at h₁
  rw [mem_multiIndexEq] at h₂
  lia

/-- The finite set `\mathbf{N}_k^{\mathbb{M}^{=r}}` of multi-indices on `wordsEq n r` with
`l1Norm γ ≤ k`. -/
def GammaBoundSet (n r k : ℕ) : Finset (↥(wordsEq n r) → ℕ) :=
  multiIndexLe (↥(wordsEq n r)) k

/-- The finite set `\mathbf{N}_{=k}^{\mathbb{M}^{=r}}` of multi-indices on `wordsEq n r` with
`l1Norm γ = k`. -/
def GammaEqSet (n r k : ℕ) : Finset (↥(wordsEq n r) → ℕ) :=
  multiIndexEq (↥(wordsEq n r)) k

@[simp]
theorem mem_GammaBoundSet {n r k : ℕ} {γ : ↥(wordsEq n r) → ℕ} :
    γ ∈ GammaBoundSet n r k ↔ l1Norm γ ≤ k :=
  mem_multiIndexLe

@[simp]
theorem mem_GammaEqSet {n r k : ℕ} {γ : ↥(wordsEq n r) → ℕ} :
    γ ∈ GammaEqSet n r k ↔ l1Norm γ = k :=
  mem_multiIndexEq

theorem GammaEqSet_subset_GammaBoundSet (n r k : ℕ) :
    GammaEqSet n r k ⊆ GammaBoundSet n r k :=
  multiIndexEq_subset_multiIndexLe _ k

@[simp]
theorem GammaBoundSet_zero (n r : ℕ) : GammaBoundSet n r 0 = {0} :=
  multiIndexLe_zero _

@[simp]
theorem GammaEqSet_zero (n r : ℕ) : GammaEqSet n r 0 = {0} :=
  multiIndexEq_zero _

theorem GammaBoundSet_succ (n r k : ℕ) :
    GammaBoundSet n r (k + 1) = GammaBoundSet n r k ∪ GammaEqSet n r (k + 1) :=
  multiIndexLe_succ _ k

theorem disjoint_GammaBoundSet_GammaEqSet (n r k : ℕ) :
    Disjoint (GammaBoundSet n r k) (GammaEqSet n r (k + 1)) :=
  disjoint_multiIndexLe_multiIndexEq _ k

/-- Extend a multi-index `ℓ : E → ℕ` on a subset `E ⊆ wordsEq n r` by `0` outside `E` to a
multi-index on `wordsEq n r` (`γ_ℓ` in the linear-system argument). -/
def extendMultiIndex {n r : ℕ} {E : Finset (Word n)} (_hE : E ⊆ wordsEq n r)
    (ℓ : ↥E → ℕ) : ↥(wordsEq n r) → ℕ :=
  fun μ ↦ if h : μ.1 ∈ E then ℓ ⟨μ.1, h⟩ else 0

theorem extendMultiIndex_apply_of_mem {n r : ℕ} {E : Finset (Word n)}
    (hE : E ⊆ wordsEq n r) (ℓ : ↥E → ℕ) {μ : ↥(wordsEq n r)} (hμ : μ.1 ∈ E) :
    extendMultiIndex hE ℓ μ = ℓ ⟨μ.1, hμ⟩ := by
  unfold extendMultiIndex
  split_ifs
  rfl

theorem extendMultiIndex_apply_of_notMem {n r : ℕ} {E : Finset (Word n)}
    (hE : E ⊆ wordsEq n r) (ℓ : ↥E → ℕ) {μ : ↥(wordsEq n r)} (hμ : μ.1 ∉ E) :
    extendMultiIndex hE ℓ μ = 0 := by
  unfold extendMultiIndex
  split_ifs
  rfl

theorem extendMultiIndex_injective {n r : ℕ} {E : Finset (Word n)} (hE : E ⊆ wordsEq n r) :
    Function.Injective (extendMultiIndex hE) := by
  intro ℓ₁ ℓ₂ h
  ext ⟨w, hw⟩
  have h1 := congrFun h ⟨w, hE hw⟩
  rw [extendMultiIndex_apply_of_mem hE _ hw, extendMultiIndex_apply_of_mem hE _ hw] at h1
  exact h1

@[simp]
theorem l1Norm_extendMultiIndex {n r : ℕ} {E : Finset (Word n)} (hE : E ⊆ wordsEq n r)
    (ℓ : ↥E → ℕ) : l1Norm (extendMultiIndex hE ℓ) = l1Norm ℓ := by
  rw [l1Norm_apply, l1Norm_apply]
  let s : Finset ↥(wordsEq n r) := Finset.univ.filter fun μ ↦ μ.1 ∈ E
  have hs : ∀ μ ∈ (Finset.univ : Finset ↥(wordsEq n r)),
      μ ∉ s → extendMultiIndex hE ℓ μ = 0 := by
    intro μ _ hns
    rw [Finset.mem_filter] at hns
    have hnot : μ.1 ∉ E := fun h ↦ hns ⟨Finset.mem_univ _, h⟩
    exact extendMultiIndex_apply_of_notMem hE ℓ hnot
  rw [← Finset.sum_subset (Finset.subset_univ s) hs]
  refine Finset.sum_bij (fun μ hμ ↦ ⟨μ.1, (Finset.mem_filter.mp hμ).2⟩) ?_ ?_ ?_ ?_
  · intro μ _
    exact Finset.mem_univ _
  · intro μ₁ _ μ₂ _ h
    have h1 := congrArg Subtype.val h
    exact Subtype.ext h1
  · intro w _
    exact ⟨⟨w.1, hE w.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, Subtype.ext rfl⟩
  · intro μ hμ
    exact extendMultiIndex_apply_of_mem hE ℓ (Finset.mem_filter.mp hμ).2

theorem extendMultiIndex_mem_GammaEqSet {n r k : ℕ} {E : Finset (Word n)}
    (hE : E ⊆ wordsEq n r) {ℓ : ↥E → ℕ} (hℓ : ℓ ∈ multiIndexEq (↥E) k) :
    extendMultiIndex hE ℓ ∈ GammaEqSet n r k := by
  rw [mem_multiIndexEq] at hℓ
  rw [mem_GammaEqSet, l1Norm_extendMultiIndex, hℓ]

end Papers.arxiv_2608_19612
