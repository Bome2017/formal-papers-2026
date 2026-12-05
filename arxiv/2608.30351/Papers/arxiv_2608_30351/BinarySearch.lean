module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Binary-search membership on encoded row lists

Formalization of Section 3.2.1 (`sec:encoding`) and Proposition 3.4 (`prop:membership`) of
`arXiv:2608.30351`.

## Main definitions

* `decodeRowList`, `encodeRowList`: bijection between `BitString (M * ℓ)` and
  `Fin M → Fin (2 ^ ℓ)`.
* `bsearchLoop`, `bsearchIdx`, `memList`, `acceptedSet`: lower-bound binary search run on an
  arbitrary (possibly unsorted) list `A : Fin M → Fin (2 ^ ℓ)`.
* `bsearchTree`: explicit decision tree of depth `≤ (ℓ + 1) * ℓ` computing `memList`.
* `sortedPadList`: monotone length-`M` list realizing any subset `S ⊆ Fin n` of size `≤ M`.

## Main results

* `bsearchTree_depth_le`, `bsearchTree_computes`, `memList_mem_lowDegree`: `mem_A(i)` is computed
  by a decision tree of depth `≤ (ℓ + 1) * ℓ = O(log² n)` and has exact polynomial degree
  `≤ (ℓ + 1) * ℓ`.
* `exists_eq_of_memList_eq_true`, `card_acceptedSet_le`: for *every* list `A` (sorted or not),
  every accepted value appears in `A`, and `|S_A| ≤ M`.
* `memList_eq_true_iff_of_monotone`: when `A` is sorted (`Monotone A`) and `M < 2 ^ ℓ`,
  `mem_A` accepts exactly the elements appearing in `A`.
-/

public section

namespace Papers.arxiv_2608_30351

open Cslib Cslib.BitString Finset

/-! ### Bit-string encoding of row lists -/

/-- Decode a bit string of length `M * ℓ` as a list of `M` row names in `Fin (2 ^ ℓ)`. -/
def decodeRowList (M ℓ : ℕ) (y : BitString (M * ℓ)) : Fin M → Fin (2 ^ ℓ) :=
  fun idx ↦ BitString.equivFin ℓ (fun b ↦ y (finProdFinEquiv (idx, b)))

/-- Entrywise evaluation of `decodeRowList`. -/
theorem decodeRowList_apply (M ℓ : ℕ) (y : BitString (M * ℓ)) (idx : Fin M) :
    decodeRowList M ℓ y idx = BitString.equivFin ℓ (fun b ↦ y (finProdFinEquiv (idx, b))) := by
  rfl

/-- Encode a list of `M` row names in `Fin (2 ^ ℓ)` as a bit string of length `M * ℓ`. -/
def encodeRowList (M ℓ : ℕ) (A : Fin M → Fin (2 ^ ℓ)) : BitString (M * ℓ) :=
  fun p ↦ (BitString.equivFin ℓ).symm (A (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

/-- Decoding an encoded row list recovers the original list. -/
theorem decodeRowList_encodeRowList (M ℓ : ℕ) (A : Fin M → Fin (2 ^ ℓ)) :
    decodeRowList M ℓ (encodeRowList M ℓ A) = A := by
  funext idx
  simp [decodeRowList, encodeRowList]

/-- Encoding a decoded row list recovers the original bit string. -/
theorem encodeRowList_decodeRowList (M ℓ : ℕ) (y : BitString (M * ℓ)) :
    encodeRowList M ℓ (decodeRowList M ℓ y) = y := by
  funext p
  simp only [decodeRowList, encodeRowList, Equiv.symm_apply_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]

/-! ### Lower-bound binary search -/

/-- Fuel-bounded lower-bound binary search on `[lo, hi)` over `A : Fin M → Fin n`. -/
def bsearchLoop {M n : ℕ} (A : Fin M → Fin n) (i : Fin n) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
      if _h : lo < hi then
        if hm : (lo + hi) / 2 < M then
          if A ⟨(lo + hi) / 2, hm⟩ < i then
            bsearchLoop A i f ((lo + hi) / 2 + 1) hi
          else
            bsearchLoop A i f lo ((lo + hi) / 2)
        else lo
      else lo

/-- The final index returned by `ℓ`-step lower-bound binary search on `A : Fin M → Fin (2 ^ ℓ)`. -/
def bsearchIdx {M : ℕ} (ℓ : ℕ) (A : Fin M → Fin (2 ^ ℓ)) (i : Fin (2 ^ ℓ)) : ℕ :=
  bsearchLoop A i ℓ 0 M

/-- Binary-search membership predicate `mem_A(i)`: run lower-bound search and accept iff the
returned position lies in `Fin M` and stores `i`. -/
def memList {M : ℕ} (ℓ : ℕ) (A : Fin M → Fin (2 ^ ℓ)) (i : Fin (2 ^ ℓ)) : Bool :=
  if h : bsearchIdx ℓ A i < M then
    decide (A ⟨bsearchIdx ℓ A i, h⟩ = i)
  else
    false

/-- The set `S_A := {i : mem_A(i) = 1}` of values accepted by binary-search membership on `A`. -/
def acceptedSet {M : ℕ} (ℓ : ℕ) (A : Fin M → Fin (2 ^ ℓ)) : Finset (Fin (2 ^ ℓ)) :=
  Finset.univ.filter fun i ↦ memList ℓ A i = true

/-- Membership characterization for `acceptedSet`. -/
theorem mem_acceptedSet {M ℓ : ℕ} {A : Fin M → Fin (2 ^ ℓ)} {i : Fin (2 ^ ℓ)} :
    i ∈ acceptedSet ℓ A ↔ memList ℓ A i = true := by
  simp [acceptedSet]

/-- If `memList ℓ A i = true`, then `bsearchIdx ℓ A i < M` and `A` stores `i` at that position. -/
theorem bsearchIdx_spec_of_memList {M ℓ : ℕ} {A : Fin M → Fin (2 ^ ℓ)} {i : Fin (2 ^ ℓ)}
    (hi : memList ℓ A i = true) :
    ∃ h : bsearchIdx ℓ A i < M, A ⟨bsearchIdx ℓ A i, h⟩ = i := by
  unfold memList at hi
  split_ifs at hi with h
  exact ⟨h, of_decide_eq_true hi⟩

/-- Every accepted element actually appears in `A`. -/
theorem exists_eq_of_memList_eq_true {M ℓ : ℕ} {A : Fin M → Fin (2 ^ ℓ)} {i : Fin (2 ^ ℓ)}
    (hi : memList ℓ A i = true) : ∃ idx : Fin M, A idx = i := by
  obtain ⟨h, hA⟩ := bsearchIdx_spec_of_memList hi
  exact ⟨⟨bsearchIdx ℓ A i, h⟩, hA⟩

/-- Distinct accepted values are charged to distinct list positions, so `|S_A| ≤ M` regardless of
whether `A` is sorted or has duplicates. -/
theorem card_acceptedSet_le {M ℓ : ℕ} (A : Fin M → Fin (2 ^ ℓ)) :
    #(acceptedSet ℓ A) ≤ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have hemp : acceptedSet ℓ A = ∅ := by
      ext i
      simp [acceptedSet, memList]
    simp [hemp]
  have hle : #(acceptedSet ℓ A) ≤ Fintype.card (Fin M) := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun i ↦ if h : bsearchIdx ℓ A i < M then ⟨bsearchIdx ℓ A i, h⟩ else ⟨0, hMpos⟩) ?_ ?_
    · intro i _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have hm₁ : memList ℓ A i₁ = true := (Finset.mem_filter.1 hi₁).2
      have hm₂ : memList ℓ A i₂ = true := (Finset.mem_filter.1 hi₂).2
      obtain ⟨h₁, hA₁⟩ := bsearchIdx_spec_of_memList hm₁
      obtain ⟨h₂, hA₂⟩ := bsearchIdx_spec_of_memList hm₂
      simp only [h₁, h₂, ↓reduceDIte, Fin.mk.injEq] at heq
      have hfin : (⟨bsearchIdx ℓ A i₁, h₁⟩ : Fin M) = ⟨bsearchIdx ℓ A i₂, h₂⟩ := Fin.ext heq
      rw [← hA₁, ← hA₂, hfin]
  simpa using hle

/-- Loop invariant for `bsearchLoop` on a sorted (`Monotone`) list when `hi - lo < 2 ^ f`. -/
private theorem bsearchLoop_invariant {M n : ℕ} {A : Fin M → Fin n} (hmono : Monotone A)
    (i : Fin n) :
    ∀ (f lo hi : ℕ), lo ≤ hi → hi ≤ M → hi - lo < 2 ^ f →
      (∀ k : Fin M, k.1 < lo → A k < i) →
      (∀ k : Fin M, hi ≤ k.1 → i ≤ A k) →
      (∀ k : Fin M, k.1 < bsearchLoop A i f lo hi → A k < i) ∧
      (∀ k : Fin M, bsearchLoop A i f lo hi ≤ k.1 → i ≤ A k) := by
  intro f
  induction f with
  | zero =>
    intro lo hi hle _ hlen hL hR
    have heq : lo = hi := by simp only [pow_zero] at hlen; omega
    subst heq
    exact ⟨hL, hR⟩
  | succ f ih =>
    intro lo hi hle hhiM hlen hL hR
    unfold bsearchLoop
    by_cases hlt : lo < hi
    · have hm : (lo + hi) / 2 < M := by omega
      simp only [hlt, hm, ↓reduceDIte]
      by_cases hcmp : A ⟨(lo + hi) / 2, hm⟩ < i
      · simp only [hcmp, ↓reduceIte]
        have hlen' : hi - ((lo + hi) / 2 + 1) < 2 ^ f := by
          rw [pow_succ] at hlen
          omega
        refine ih ((lo + hi) / 2 + 1) hi (by omega) hhiM hlen' ?_ hR
        intro k hk
        have hkm : k ≤ ⟨(lo + hi) / 2, hm⟩ := by
          change k.1 ≤ (lo + hi) / 2
          omega
        exact lt_of_le_of_lt (hmono hkm) hcmp
      · simp only [hcmp, ↓reduceIte]
        have hlen' : (lo + hi) / 2 - lo < 2 ^ f := by
          rw [pow_succ] at hlen
          omega
        refine ih lo ((lo + hi) / 2) (by omega) (by omega) hlen' hL ?_
        intro k hk
        have hmk : (⟨(lo + hi) / 2, hm⟩ : Fin M) ≤ k := Fin.le_def.2 hk
        exact le_trans (not_lt.1 hcmp) (hmono hmk)
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hL, hR⟩

/-- On a sorted list of length `M < 2 ^ ℓ`, `memList ℓ A` accepts exactly the elements appearing
in `A`. -/
theorem memList_eq_true_iff_of_monotone {M ℓ : ℕ} (hM : M < 2 ^ ℓ) {A : Fin M → Fin (2 ^ ℓ)}
    (hmono : Monotone A) (i : Fin (2 ^ ℓ)) :
    memList ℓ A i = true ↔ ∃ idx : Fin M, A idx = i := by
  constructor
  · exact exists_eq_of_memList_eq_true
  · rintro ⟨idx, hidx⟩
    obtain ⟨hL, hR⟩ := bsearchLoop_invariant hmono i ℓ 0 M (Nat.zero_le M) le_rfl
      (by simpa using hM) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun k hk ↦ absurd hk (not_le_of_gt k.isLt))
    change (∀ k : Fin M, k.1 < bsearchIdx ℓ A i → A k < i) at hL
    change (∀ k : Fin M, bsearchIdx ℓ A i ≤ k.1 → i ≤ A k) at hR
    have hle_idx : bsearchIdx ℓ A i ≤ idx.1 := by
      by_contra hgt
      push Not at hgt
      exact (lt_irrefl i) (hidx ▸ hL idx hgt)
    have hltM : bsearchIdx ℓ A i < M := lt_of_le_of_lt hle_idx idx.isLt
    have hge : i ≤ A ⟨bsearchIdx ℓ A i, hltM⟩ := hR ⟨bsearchIdx ℓ A i, hltM⟩ le_rfl
    have hle : A ⟨bsearchIdx ℓ A i, hltM⟩ ≤ i :=
      (hmono (Fin.le_def.2 hle_idx)).trans_eq hidx
    have heq : A ⟨bsearchIdx ℓ A i, hltM⟩ = i := le_antisymm hle hge
    unfold memList
    simp [hltM, heq]

/-! ### Explicit decision tree for binary-search membership -/

/-- Query all `ℓ` bits encoding entry `idx` of a row list, then continue with `k v` where `v` is
the decoded row name. -/
def queryEntryTree {M ℓ : ℕ} {β : Type*} (idx : Fin M)
    (k : Fin (2 ^ ℓ) → DecisionTree (Fin (M * ℓ)) β) : DecisionTree (Fin (M * ℓ)) β :=
  DecisionTree.graft
    ((List.finRange ℓ).map fun b ↦ finProdFinEquiv (idx, b))
    (fun a ↦ k (decodeRowList M ℓ a idx))
    (fun _ ↦ false)

/-- Depth bound for `queryEntryTree`: querying one `ℓ`-bit entry adds at most `ℓ` to the depth. -/
theorem depth_queryEntryTree_le {M ℓ d : ℕ} {β : Type*} (idx : Fin M)
    (k : Fin (2 ^ ℓ) → DecisionTree (Fin (M * ℓ)) β) (hk : ∀ v, (k v).depth ≤ d) :
    (queryEntryTree idx k).depth ≤ ℓ + d := by
  have h := DecisionTree.depth_graft_le
    ((List.finRange ℓ).map fun b ↦ finProdFinEquiv (idx, b))
    (fun a ↦ k (decodeRowList M ℓ a idx))
    (fun _ ↦ false) (d := d) (fun a ↦ hk (decodeRowList M ℓ a idx))
  simpa [queryEntryTree] using h

/-- Evaluation of `queryEntryTree` reads entry `idx` of `decodeRowList M ℓ y`. -/
theorem eval_queryEntryTree {M ℓ : ℕ} {β : Type*} (idx : Fin M)
    (k : Fin (2 ^ ℓ) → DecisionTree (Fin (M * ℓ)) β) (y : BitString (M * ℓ)) :
    (queryEntryTree idx k).eval y = (k (decodeRowList M ℓ y idx)).eval y := by
  unfold queryEntryTree
  rw [DecisionTree.eval_graft]
  congr 2
  unfold decodeRowList
  congr 1
  funext b
  have hmem : finProdFinEquiv (idx, b) ∈
      (List.finRange ℓ).map (fun b' ↦ finProdFinEquiv (idx, b')) :=
    List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩
  simp [hmem]

/-- Decision tree implementing `f` steps of lower-bound binary search plus the final equality
check. -/
def bsearchTreeLoop {M ℓ : ℕ} (i : Fin (2 ^ ℓ)) : ℕ → ℕ → ℕ → DecisionTree (Fin (M * ℓ)) Bool
  | 0, lo, _ =>
      if h : lo < M then
        queryEntryTree ⟨lo, h⟩ (fun v ↦ DecisionTree.leaf (decide (v = i)))
      else
        DecisionTree.leaf false
  | f + 1, lo, hi =>
      if _h : lo < hi then
        if hm : (lo + hi) / 2 < M then
          queryEntryTree ⟨(lo + hi) / 2, hm⟩ fun v ↦
            if v < i then bsearchTreeLoop i f ((lo + hi) / 2 + 1) hi
            else bsearchTreeLoop i f lo ((lo + hi) / 2)
        else
          if hlo : lo < M then
            queryEntryTree ⟨lo, hlo⟩ (fun v ↦ DecisionTree.leaf (decide (v = i)))
          else
            DecisionTree.leaf false
      else
        if hlo : lo < M then
          queryEntryTree ⟨lo, hlo⟩ (fun v ↦ DecisionTree.leaf (decide (v = i)))
        else
          DecisionTree.leaf false

/-- Decision tree for binary-search membership `memList ℓ (decodeRowList M ℓ ·) i`. -/
def bsearchTree (M ℓ : ℕ) (i : Fin (2 ^ ℓ)) : DecisionTree (Fin (M * ℓ)) Bool :=
  bsearchTreeLoop i ℓ 0 M

/-- Depth bound for `bsearchTreeLoop`: at most `(f + 1) * ℓ`. -/
private theorem depth_bsearchTreeLoop_le {M ℓ : ℕ} (i : Fin (2 ^ ℓ)) :
    ∀ (f lo hi : ℕ), (bsearchTreeLoop (M := M) i f lo hi).depth ≤ (f + 1) * ℓ := by
  intro f
  induction f with
  | zero =>
    intro lo hi
    unfold bsearchTreeLoop
    by_cases h : lo < M
    · simp only [h, ↓reduceDIte]
      simpa using depth_queryEntryTree_le ⟨lo, h⟩
        (fun v ↦ DecisionTree.leaf (decide (v = i))) (d := 0) (fun _ ↦ le_rfl)
    · simp [h]
  | succ f ih =>
    intro lo hi
    unfold bsearchTreeLoop
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      by_cases hm : (lo + hi) / 2 < M
      · simp only [hm, ↓reduceDIte]
        have h := depth_queryEntryTree_le ⟨(lo + hi) / 2, hm⟩
          (fun v ↦ if v < i then bsearchTreeLoop i f ((lo + hi) / 2 + 1) hi
            else bsearchTreeLoop i f lo ((lo + hi) / 2))
          (d := (f + 1) * ℓ) fun v ↦ by
            split_ifs
            · exact ih _ _
            · exact ih _ _
        exact h.trans (by nlinarith)
      · simp only [hm, ↓reduceDIte]
        by_cases hlo : lo < M
        · simp only [hlo, ↓reduceDIte]
          have h := depth_queryEntryTree_le ⟨lo, hlo⟩
            (fun v ↦ DecisionTree.leaf (decide (v = i))) (d := 0) (fun _ ↦ le_rfl)
          have hle : ℓ ≤ (f + 1 + 1) * ℓ := by nlinarith
          omega
        · simp [hlo]
    · simp only [hlt, ↓reduceDIte]
      by_cases hlo : lo < M
      · simp only [hlo, ↓reduceDIte]
        have h := depth_queryEntryTree_le ⟨lo, hlo⟩
          (fun v ↦ DecisionTree.leaf (decide (v = i))) (d := 0) (fun _ ↦ le_rfl)
        have hle : ℓ ≤ (f + 1 + 1) * ℓ := by nlinarith
        omega
      · simp [hlo]

/-- Evaluation correctness of `bsearchTreeLoop`. -/
private theorem eval_bsearchTreeLoop {M ℓ : ℕ} (i : Fin (2 ^ ℓ)) :
    ∀ (f lo hi : ℕ) (y : BitString (M * ℓ)),
      (bsearchTreeLoop i f lo hi).eval y =
        if h : bsearchLoop (decodeRowList M ℓ y) i f lo hi < M then
          decide (decodeRowList M ℓ y ⟨bsearchLoop (decodeRowList M ℓ y) i f lo hi, h⟩ = i)
        else false := by
  intro f
  induction f with
  | zero =>
    intro lo hi y
    unfold bsearchTreeLoop bsearchLoop
    by_cases h : lo < M
    · simp only [h, ↓reduceDIte, eval_queryEntryTree, DecisionTree.eval_leaf]
    · simp [h]
  | succ f ih =>
    intro lo hi y
    unfold bsearchTreeLoop bsearchLoop
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      by_cases hm : (lo + hi) / 2 < M
      · simp only [hm, ↓reduceDIte, eval_queryEntryTree]
        by_cases hcmp : decodeRowList M ℓ y ⟨(lo + hi) / 2, hm⟩ < i
        · simp only [hcmp, ↓reduceIte]
          exact ih _ _ y
        · simp only [hcmp, ↓reduceIte]
          exact ih _ _ y
      · simp only [hm, ↓reduceDIte]
        by_cases hlo : lo < M
        · simp only [hlo, ↓reduceDIte, eval_queryEntryTree, DecisionTree.eval_leaf]
        · simp [hlo]
    · simp only [hlt, ↓reduceDIte]
      by_cases hlo : lo < M
      · simp only [hlo, ↓reduceDIte, eval_queryEntryTree, DecisionTree.eval_leaf]
      · simp [hlo]

/-- **Proposition 3.4 (`prop:membership`)**, depth bound: `bsearchTree M ℓ i` has depth at most
`(ℓ + 1) * ℓ = O(log² n)`. -/
theorem bsearchTree_depth_le (M ℓ : ℕ) (i : Fin (2 ^ ℓ)) :
    (bsearchTree M ℓ i).depth ≤ (ℓ + 1) * ℓ :=
  depth_bsearchTreeLoop_le i ℓ 0 M

/-- **Proposition 3.4 (`prop:membership`)**, computation: `bsearchTree M ℓ i` computes
`memList ℓ (decodeRowList M ℓ ·) i` on every descriptor bit string. -/
theorem bsearchTree_computes (M ℓ : ℕ) (i : Fin (2 ^ ℓ)) :
    (bsearchTree M ℓ i).Computes (fun y ↦ memList ℓ (decodeRowList M ℓ y) i) :=
  fun y ↦ eval_bsearchTreeLoop i ℓ 0 M y

/-- **Proposition 3.4 (`prop:membership`)**, polynomial degree: `mem_A(i)` is computed exactly by
a multilinear polynomial of degree at most `(ℓ + 1) * ℓ = O(log² n)` in the descriptor bits. -/
theorem memList_mem_lowDegree (M ℓ : ℕ) (i : Fin (2 ^ ℓ)) :
    (fun y : BitString (M * ℓ) ↦ bitVal ℝ (memList ℓ (decodeRowList M ℓ y) i)) ∈
      lowDegree ℝ (Fin (M * ℓ)) ((ℓ + 1) * ℓ) := by
  have heq : (fun y : BitString (M * ℓ) ↦ bitVal ℝ (memList ℓ (decodeRowList M ℓ y) i)) =
      fun y ↦ bitVal ℝ ((bsearchTree M ℓ i).eval y) :=
    funext fun y ↦ congrArg (bitVal ℝ) (bsearchTree_computes M ℓ i y).symm
  rw [heq]
  exact lowDegree_mono (bsearchTree_depth_le M ℓ i)
    (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (bsearchTree M ℓ i))

/-! ### Sorted padded row lists -/

/-- Build a monotone list `A : Fin M → Fin n` whose range is `S` when `S.Nonempty` (padded by
repeating `S`'s maximum element) and `{⟨0, hn⟩}` when `S = ∅`. -/
def sortedPadList {M n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) : Fin M → Fin n :=
  if hne : S.sort (· ≤ ·) ≠ [] then
    fun idx ↦
      if h : idx.1 < (S.sort (· ≤ ·)).length then (S.sort (· ≤ ·))[idx.1]
      else (S.sort (· ≤ ·)).getLast hne
  else
    fun _ ↦ ⟨0, hn⟩

/-- `sortedPadList` is always monotone (sorted). -/
theorem sortedPadList_monotone {M n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    Monotone (sortedPadList (M := M) hn S) := by
  unfold sortedPadList
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  generalize S.sort (· ≤ ·) = l at hsorted ⊢
  by_cases hne : l ≠ []
  · rw [dite_eq_left hne]
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    by_cases ha : a.1 < l.length
    · by_cases hb : b.1 < l.length
      · simp only [ha, hb, ↓reduceDIte]
        rcases eq_or_lt_of_le hab' with heq | hlt
        · simp [heq]
        · exact List.pairwise_iff_getElem.1 hsorted a.1 b.1 ha hb hlt
      · simp only [ha, hb, ↓reduceDIte]
        have hlast_eq : l.getLast hne = l[l.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) := List.getLast_eq_getElem hne
        rw [hlast_eq]
        rcases eq_or_lt_of_le (show a.1 ≤ l.length - 1 by omega) with heq | hlt
        · simp only [heq, le_rfl]
        · exact List.pairwise_iff_getElem.1 hsorted a.1 (l.length - 1) ha
            (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) hlt
    · have hb : ¬ b.1 < l.length := by omega
      simp only [ha, hb, ↓reduceDIte, le_rfl]
  · rw [dite_eq_right hne]
    intro _ _ _
    exact le_rfl

/-- When `S` is nonempty and `#S ≤ M`, the values appearing in `sortedPadList hn S` are exactly
the elements of `S`. -/
theorem exists_sortedPadList_eq_iff_of_nonempty {M n : ℕ} (hn : 0 < n) {S : Finset (Fin n)}
    (hSne : S.Nonempty) (hScard : #S ≤ M) (i : Fin n) :
    (∃ idx : Fin M, sortedPadList (M := M) hn S idx = i) ↔ i ∈ S := by
  unfold sortedPadList
  have hlen : (S.sort (· ≤ ·)).length = #S := S.length_sort (· ≤ ·)
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro hemp
    have h0 : #S = 0 := by rw [← hlen, hemp]; rfl
    exact hSne.ne_empty (Finset.card_eq_zero.1 h0)
  rw [dite_eq_left hne]
  constructor
  · rintro ⟨idx, hidx⟩
    split_ifs at hidx with hlt
    · rw [← hidx]
      exact (S.mem_sort (· ≤ ·)).1 (List.getElem_mem hlt)
    · rw [← hidx]
      exact (S.mem_sort (· ≤ ·)).1 (List.getLast_mem hne)
  · intro hi
    have hmem : i ∈ S.sort (· ≤ ·) := (S.mem_sort (· ≤ ·)).2 hi
    obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hmem
    refine ⟨⟨k, lt_of_lt_of_le hk (by omega)⟩, ?_⟩
    simp only [hk, ↓reduceDIte, hlk]

/-- When `S = ∅` and `1 ≤ M`, the only value appearing in `sortedPadList hn ∅` is `⟨0, hn⟩`. -/
theorem exists_sortedPadList_eq_iff_empty {M n : ℕ} (hn : 0 < n) (hM : 1 ≤ M) (i : Fin n) :
    (∃ idx : Fin M, sortedPadList (M := M) hn ∅ idx = i) ↔ i = ⟨0, hn⟩ := by
  unfold sortedPadList
  have hemp : (∅ : Finset (Fin n)).sort (· ≤ ·) = [] := by simp
  simp only [hemp, ne_eq, not_true_eq_false, ↓reduceDIte]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hM⟩, h.symm⟩⟩

end Papers.arxiv_2608_30351
