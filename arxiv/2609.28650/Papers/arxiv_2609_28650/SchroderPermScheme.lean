module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "A parking
   function analog of the Schröder numbers", arXiv:2609.28650 (2026-09-23),
   https://arxiv.org/abs/2609.28650. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28650.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The `{1234, 2134}` Permutation Enumeration Scheme and Parking Bi-Suffix Preliminaries

Formalization of Section 4.1 and Section 4.2 preliminaries of
Lucy Martinez and Doron Zeilberger, *A parking function analog of the Schröder numbers*
(`arXiv:2609.28650`):

1. **Permutation enumeration scheme (`A1234`)**: `A1234`, `A1234Last`, `A1234Asc`, `A1234Desc`,
   `a1234`, `a1234Last`, `card_A1234_eq_largeSchroder`, `val_penult_eq_zero_or_one_of_lt_last`,
   `nonempty_A1234Asc_iff`, `card_A1234Last_one`, `card_A1234Last_two`, `card_A1234Desc`,
   `card_A1234Asc_one`, `card_A1234Asc_two`, `a1234Last_base`, `a1234Last_rec`, and
   `erratum_line424_a1234_counterexample`.
2. **Descending-block lemmas**: `descending_block_of_penult_two`, `lemma_item1_r1`,
   `lemma_item2_decreasing`.
3. **Bi-suffix parking counts (`pk`, `pk1`, `pk2`)**: definitions, `pk1_eq_sum_avPerm`,
   `pk2_eq_sum_avPerm`, `pk1_eq_sum_pk2`, `pk_eq_sum_pk1`, `pk_zero`, `pk2_self_eq_zero_of_lt`,
   and `pk1_last_eq_pk2_self`.

## Main declarations

* `Papers.arxiv_2609_28650`: `A1234`, `A1234Last`, `A1234Asc`, `A1234Desc`, `a1234`,
  `a1234Last`, `card_A1234_eq_largeSchroder`, `val_penult_eq_zero_or_one_of_lt_last`,
  `nonempty_A1234Asc_iff`, `card_A1234Last_one`, `card_A1234Last_two`, `card_A1234Desc`,
  `card_A1234Asc_one`, `card_A1234Asc_two`, `a1234Last_base`, `a1234Last_rec`,
  `erratum_line424_a1234_counterexample`, `descending_block_of_penult_two`, `lemma_item1_r1`,
  `lemma_item2_decreasing`, `pk`, `pk1`, `pk2`, `pk1_eq_sum_avPerm`, `pk2_eq_sum_avPerm`,
  `pk1_eq_sum_pk2`, `pk_eq_sum_pk1`, `pk_zero`, `pk2_self_eq_zero_of_lt`, `pk1_last_eq_pk2_self`.

## Source correspondence

Corresponds to Section 4.1 and Section 4.2 (lines 439–480) of
`main.tex` (lines 406–437 for `A1234*`/`a1234*`, Definition lines 464–472, and Claim
lines 475–480).

## Formalization Notes

Line 424 of `main.tex` prints the sum from `h = 1` to `n - 1`
instead of `h = i` to `n - 1` (line 433 corrects the lower limit to `i`). Witnessed at
`n = 3, i = 3` by `erratum_line424_a1234_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2609_28650

open Combinatorics

/-! ### 1. The `{1234, 2134}` permutation enumeration scheme -/

section PermScheme

/-- The finset `A(n) = Av_n(1234, 2134)` of `{1234, 2134}`-avoiding permutations on `Fin n`. -/
def A1234 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  avPerm n {PatternPerm.perm1234, PatternPerm.perm2134}

/-- Definitional unfolding of `Papers.arxiv_2609_28650.A1234`. -/
theorem A1234_def (n : ℕ) : A1234 n = avPerm n {PatternPerm.perm1234, PatternPerm.perm2134} := rfl

/-- Index-level characterization of membership in `A1234 n`. -/
theorem mem_A1234_iff {n : ℕ} {π : Equiv.Perm (Fin n)} : π ∈ A1234 n ↔
    ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π i < π k ∧ π j < π k ∧ π k < π l) := by
  rw [A1234_def, mem_avPerm_pair, Equiv.Perm.avoidsPattern_perm1234_and_perm2134_iff]

/-- The finset `A_1(n, i)` of permutations in `A1234 n` whose final 1-indexed entry is `i`. -/
def A1234Last (n i : ℕ) : Finset (Equiv.Perm (Fin n)) := if hn : 0 < n then
  (A1234 n).filter fun π ↦ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i else ∅

/-- Definitional unfolding of `Papers.arxiv_2609_28650.A1234Last`. -/
theorem A1234Last_def (n i : ℕ) : A1234Last n i = if hn : 0 < n then
    (A1234 n).filter fun π ↦ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i else ∅ := rfl

/-- Membership characterization for `A1234Last n i`. -/
theorem mem_A1234Last {n i : ℕ} {π : Equiv.Perm (Fin n)} : π ∈ A1234Last n i ↔
    ∃ hn : 0 < n, π ∈ A1234 n ∧ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i := by
  rw [A1234Last_def]; split_ifs with hn
  · simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hn, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]; exact fun h ↦ absurd h hn

/-- The finset `A_{12}(n, j, i)` of permutations in `A1234 n` ending in `(j, i)` with `j < i`. -/
def A1234Asc (n j i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  if hn : 1 < n then (A1234 n).filter fun π ↦
    (π ⟨n - 2, by omega⟩).val + 1 = j ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ j < i else ∅

/-- Definitional unfolding of `Papers.arxiv_2609_28650.A1234Asc`. -/
theorem A1234Asc_def (n j i : ℕ) : A1234Asc n j i = if hn : 1 < n then (A1234 n).filter fun π ↦
    (π ⟨n - 2, by omega⟩).val + 1 = j ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ j < i else ∅ := rfl

/-- Membership characterization for `A1234Asc n j i`. -/
theorem mem_A1234Asc {n j i : ℕ} {π : Equiv.Perm (Fin n)} : π ∈ A1234Asc n j i ↔
    ∃ hn : 1 < n, π ∈ A1234 n ∧
      (π ⟨n - 2, by omega⟩).val + 1 = j ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ j < i := by
  rw [A1234Asc_def]; split_ifs with hn
  · simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hn, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]; exact fun h ↦ absurd h hn

/-- The finset `A_{21}(n, h, i)` of permutations in `A1234 n` ending in `(h, i)` with `i < h`. -/
def A1234Desc (n h i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  if hn : 1 < n then (A1234 n).filter fun π ↦
    (π ⟨n - 2, by omega⟩).val + 1 = h ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ i < h else ∅

/-- Definitional unfolding of `Papers.arxiv_2609_28650.A1234Desc`. -/
theorem A1234Desc_def (n h i : ℕ) : A1234Desc n h i = if hn : 1 < n then (A1234 n).filter fun π ↦
    (π ⟨n - 2, by omega⟩).val + 1 = h ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ i < h else ∅ := rfl

/-- Membership characterization for `A1234Desc n h i`. -/
theorem mem_A1234Desc {n h i : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ A1234Desc n h i ↔ ∃ hn : 1 < n, π ∈ A1234 n ∧
      (π ⟨n - 2, by omega⟩).val + 1 = h ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ i < h := by
  rw [A1234Desc_def]; split_ifs with hn
  · simp only [Finset.mem_filter]; exact ⟨fun h' ↦ ⟨hn, h'.1, h'.2⟩, fun h' ↦ ⟨h'.2.1, h'.2.2⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]; exact fun h' ↦ absurd h' hn

/-- The cardinality `a(n) = |Av_n(1234, 2134)|`. -/
def a1234 (n : ℕ) : ℕ := (A1234 n).card

/-- Definitional unfolding of `Papers.arxiv_2609_28650.a1234`. -/
theorem a1234_def (n : ℕ) : a1234 n = (A1234 n).card := rfl

/-- The cardinality `a(n, i) = |A_1(n, i)|`. -/
def a1234Last (n i : ℕ) : ℕ := (A1234Last n i).card

/-- Definitional unfolding of `Papers.arxiv_2609_28650.a1234Last`. -/
theorem a1234Last_def (n i : ℕ) : a1234Last n i = (A1234Last n i).card := rfl

/-- Kremer's enumeration theorem: `|Av_{n+1}(1234, 2134)| = Nat.largeSchroder n`. -/
theorem card_A1234_eq_largeSchroder (n : ℕ) : a1234 (n + 1) = Nat.largeSchroder n := by
  rw [a1234_def, show A1234 (n + 1) = Finset.univ.filter fun w : Equiv.Perm (Fin (n + 1)) ↦
      w.AvoidsPattern PatternPerm.perm1234 ∧ w.AvoidsPattern PatternPerm.perm2134 from by
    ext w; simp only [A1234_def, mem_avPerm_pair, Finset.mem_filter, Finset.mem_univ, true_and]]
  exact Equiv.Perm.card_avoids_perm1234_perm2134 n

/-- Disjoint partition of `A1234 n` by final entry for `1 ≤ n`. -/
theorem A1234_eq_biUnion_A1234Last {n : ℕ} (hn : 1 ≤ n) :
    A1234 n = (Finset.Icc 1 n).biUnion (A1234Last n) := by
  ext π; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_A1234Last]
  refine ⟨fun hπ ↦ ?_, fun ⟨_, _, _, hπ, _⟩ ↦ hπ⟩
  have hlt := (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).isLt
  exact ⟨(π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1, ⟨Nat.succ_pos _, by omega⟩, hn, hπ, rfl⟩

/-- Cardinality sum `a1234 n = ∑ i ∈ Icc 1 n, a1234Last n i` for `1 ≤ n`. -/
theorem a1234_eq_sum_a1234Last {n : ℕ} (hn : 1 ≤ n) :
    a1234 n = ∑ i ∈ Finset.Icc 1 n, a1234Last n i := by
  rw [a1234_def, A1234_eq_biUnion_A1234Last hn, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ (a1234Last_def n i).symm
  · intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun π h₁ h₂ ↦ hne ?_
    exact (mem_A1234Last.mp h₁).2.2.symm.trans (mem_A1234Last.mp h₂).2.2

/-- Disjoint decomposition of `A1234Last n i` into `A1234Asc` and `A1234Desc` for `2 ≤ n` and
`1 ≤ i`. -/
theorem A1234Last_eq_biUnion_12_21 {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) :
    A1234Last n i = ((Finset.Icc 1 (i - 1)).biUnion fun j ↦ A1234Asc n j i) ∪
      ((Finset.Icc (i + 1) n).biUnion fun h ↦ A1234Desc n h i) := by
  ext π; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, mem_A1234Last,
    mem_A1234Asc, mem_A1234Desc]
  refine ⟨fun ⟨_, hπ, hlast⟩ ↦ ?_, ?_⟩
  · have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hv_ne : (π ⟨n - 2, by omega⟩).val + 1 ≠ i := fun h ↦ hne (π.injective (Fin.ext (by omega)))
    have hlt := (π ⟨n - 2, by omega⟩).isLt
    rcases lt_or_gt_of_ne hv_ne with hlt_i | hgt_i
    · exact Or.inl ⟨_, ⟨Nat.succ_pos _, by omega⟩, hn, hπ, rfl, hlast, hlt_i⟩
    · exact Or.inr ⟨_, ⟨by omega, by omega⟩, hn, hπ, rfl, hlast, hgt_i⟩
  · rintro (⟨_, _, _, hπ, _, hlast, _⟩ | ⟨_, _, _, hπ, _, hlast, _⟩) <;> exact ⟨by omega, hπ, hlast⟩

/-- Cardinality decomposition of `a1234Last n i` over `A1234Asc` and `A1234Desc`. -/
theorem a1234Last_eq_sum_card_12_21 {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) :
    a1234Last n i = (∑ j ∈ Finset.Icc 1 (i - 1), (A1234Asc n j i).card) +
      (∑ h ∈ Finset.Icc (i + 1) n, (A1234Desc n h i).card) := by
  rw [a1234Last_def, A1234Last_eq_biUnion_12_21 hn hi, Finset.card_union_of_disjoint]
  · rw [Finset.card_biUnion, Finset.card_biUnion]
    · intro h₁ _ h₂ _ hne; refine Finset.disjoint_left.mpr fun π h₁' h₂' ↦ hne ?_
      exact (mem_A1234Desc.mp h₁').2.2.1.symm.trans (mem_A1234Desc.mp h₂').2.2.1
    · intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun π h₁' h₂' ↦ hne ?_
      exact (mem_A1234Asc.mp h₁').2.2.1.symm.trans (mem_A1234Asc.mp h₂').2.2.1
  · refine Finset.disjoint_left.mpr fun π h₁ h₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_A1234Asc, mem_A1234Desc] at h₁ h₂
    obtain ⟨j, _, _, _, hp₁, _, hji⟩ := h₁; obtain ⟨h, _, _, _, hp₂, _, hih⟩ := h₂; omega

/-- Structural ascent lemma: in any `{1234, 2134}`-avoiding permutation `π` of length `n ≥ 2`
with an ascent at the last position (`π_{n-1} < π_n`), the penultimate entry satisfies
`π_{n-1} = 1` or `π_{n-1} = 2` (0-indexed values `0` or `1`). -/
theorem val_penult_eq_zero_or_one_of_lt_last {n : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ A1234 n) (hlt : π ⟨n - 2, by omega⟩ < π ⟨n - 1, by omega⟩) :
    (π ⟨n - 2, by omega⟩).val = 0 ∨ (π ⟨n - 2, by omega⟩).val = 1 := by
  by_contra hnot; have hge2 : 2 ≤ (π ⟨n - 2, by omega⟩).val := by omega
  let a := π.symm ⟨0, by omega⟩; let b := π.symm ⟨1, by omega⟩
  have ha_val : π a = ⟨0, by omega⟩ := π.apply_symm_apply _
  have hb_val : π b = ⟨1, by omega⟩ := π.apply_symm_apply _
  have hab : a ≠ b := fun h ↦ Nat.zero_ne_one (congrArg Fin.val (ha_val.symm.trans (h ▸ hb_val)))
  have hlt_k : ∀ x : Fin n, (π x).val < 2 → x < ⟨n - 2, by omega⟩ := fun x hx ↦ by
    have h1 : x.val ≠ n - 2 := fun h ↦ by rw [(Fin.ext h : x = ⟨n - 2, by omega⟩)] at hx; omega
    have h2 : x.val ≠ n - 1 := fun h ↦ by
      have : (π ⟨n - 2, by omega⟩).val < (π ⟨n - 1, by omega⟩).val := hlt
      rw [(Fin.ext h : x = ⟨n - 1, by omega⟩)] at hx; omega
    have hlt_n := x.isLt; exact Fin.lt_def.mpr (by dsimp; omega)
  have ha_k := hlt_k a (by simp [ha_val]); have hb_k := hlt_k b (by simp [hb_val])
  have ha_pen : π a < π ⟨n - 2, by omega⟩ := Fin.lt_def.mpr (by rw [ha_val]; dsimp; omega)
  have hb_pen : π b < π ⟨n - 2, by omega⟩ := Fin.lt_def.mpr (by rw [hb_val]; dsimp; omega)
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact mem_A1234_iff.mp hπ a b ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ h1 hb_k
      (Fin.lt_def.mpr (by dsimp; omega)) ⟨ha_pen, hb_pen, hlt⟩
  · exact mem_A1234_iff.mp hπ b a ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ h1 ha_k
      (Fin.lt_def.mpr (by dsimp; omega)) ⟨hb_pen, ha_pen, hlt⟩

private lemma succAbove_redPerm_deletePos {m : ℕ} (pos : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (π pos).succAbove (redPerm (deletePos π pos) (deletePos_injective π.injective pos) i) =
      π (pos.succAbove i) := by
  have hne : ∀ k : Fin m, π (pos.succAbove k) ≠ π pos :=
    fun k h ↦ Fin.succAbove_ne pos k (π.injective h)
  let w : Fin m → Fin m := fun k ↦ (finSuccAboveEquiv (π pos)).symm ⟨π (pos.succAbove k), hne k⟩
  have hw_sa : ∀ k : Fin m, (π pos).succAbove (w k) = π (pos.succAbove k) := fun k ↦
    congrArg Subtype.val ((finSuccAboveEquiv (π pos)).apply_symm_apply ⟨_, hne k⟩)
  have hw_inj : Function.Injective w := fun k₁ k₂ h ↦ Fin.succAbove_right_injective
    (π.injective ((hw_sa k₁).symm.trans ((congrArg (π pos).succAbove h).trans (hw_sa k₂))))
  have hiso : IsOrderIsomorphic (Equiv.ofBijective w (Finite.injective_iff_bijective.mp hw_inj))
      (deletePos π pos) := fun a b ↦ by
    change w a < w b ↔ π (pos.succAbove a) < π (pos.succAbove b)
    rw [← (Fin.strictMono_succAbove (π pos)).lt_iff_lt, hw_sa, hw_sa]
  rw [(eq_redPerm_of_isOrderIsomorphic (deletePos_injective π.injective pos) hiso).symm]
  exact hw_sa i

private def insertAtVal {m : ℕ} (pos val : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := pos.succAboveCases val fun i ↦ val.succAbove (τ i)
  invFun := val.succAboveCases pos fun v ↦ pos.succAbove (τ.symm v)
  left_inv x := Fin.succAboveCases pos (by simp) (fun i ↦ by simp) x
  right_inv y := Fin.succAboveCases val (by simp) (fun v ↦ by simp) y

private lemma insertAtVal_apply_self {m : ℕ} (pos val : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertAtVal pos val τ pos = val := by
  change pos.succAboveCases val (fun i ↦ val.succAbove (τ i)) pos = val; simp

private lemma insertAtVal_apply_succAbove {m : ℕ} (pos val : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    insertAtVal pos val τ (pos.succAbove i) = val.succAbove (τ i) := by
  change pos.succAboveCases val (fun j ↦ val.succAbove (τ j)) (pos.succAbove i) =
    val.succAbove (τ i); simp

private lemma redPerm_deletePos_insertAtVal {m : ℕ} (pos val : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) :
    redPerm (deletePos (insertAtVal pos val τ) pos)
        (deletePos_injective (insertAtVal pos val τ).injective pos) = τ := by
  refine (eq_redPerm_of_isOrderIsomorphic (p := τ)
    (deletePos_injective (insertAtVal pos val τ).injective pos) fun i j ↦ ?_).symm
  simp only [deletePos_apply, insertAtVal_apply_succAbove]
  exact (Fin.strictMono_succAbove val).lt_iff_lt.symm

private lemma redPerm_deleteLast_eq {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    redPerm (deleteLast π) (deleteLast_injective π.injective) =
      redPerm (deletePos π (Fin.last m)) (deletePos_injective π.injective (Fin.last m)) :=
  eq_redPerm_of_isOrderIsomorphic _
    (by rw [deletePos_last]; exact isOrderIsomorphic_redPerm (deleteLast π) _)

private lemma insertAtVal_redPerm_deletePos {m : ℕ} (pos : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) :
    insertAtVal pos (π pos)
      (redPerm (deletePos π pos) (deletePos_injective π.injective pos)) = π := by
  refine Equiv.Perm.ext fun x ↦ ?_; by_cases hxp : x = pos
  · subst hxp; exact insertAtVal_apply_self _ _ _
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
    rw [insertAtVal_apply_succAbove]; exact succAbove_redPerm_deletePos pos π i

private lemma eq_of_redPerm_deletePos_eq {m : ℕ} (pos : Fin (m + 1))
    {π₁ π₂ : Equiv.Perm (Fin (m + 1))} (hv : π₁ pos = π₂ pos)
    (heq : redPerm (deletePos π₁ pos) (deletePos_injective π₁.injective pos) =
      redPerm (deletePos π₂ pos) (deletePos_injective π₂.injective pos)) : π₁ = π₂ := by
  rw [← insertAtVal_redPerm_deletePos pos π₁, ← insertAtVal_redPerm_deletePos pos π₂, hv, heq]

private lemma val_redPerm_deletePos_of_lt {m : ℕ} (pos : Fin (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) {k : Fin m} {q : Fin (m + 1)} (hq : pos.succAbove k = q)
    (hlt : π pos < π q) :
    (redPerm (deletePos π pos) (deletePos_injective π.injective pos) k).val + 1 = (π q).val := by
  let τ := redPerm (deletePos π pos) (deletePos_injective π.injective pos)
  have hsucc := succAbove_redPerm_deletePos pos π k; rw [hq] at hsucc
  have hcast_lt : ¬ (τ k).castSucc < π pos := fun hlt' ↦ by
    have hlt_sa : (π pos).val < ((π pos).succAbove (τ k)).val := by rw [hsucc]; exact hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt'] at hlt_sa
    have hv : (τ k).val < (π pos).val := hlt'; simp only [Fin.val_castSucc] at hlt_sa; omega
  rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hcast_lt)] at hsucc
  have hv := congrArg Fin.val hsucc; simp only [Fin.val_succ] at hv; change (τ k).val + 1 = _; omega

private lemma avoids_insertAtVal_of_no_quad {m : ℕ} {pos val : Fin (m + 1)}
    {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m)
    (hno : ∀ a b c d : Fin (m + 1), a < b → b < c → c < d →
      insertAtVal pos val τ a < insertAtVal pos val τ c →
      insertAtVal pos val τ b < insertAtVal pos val τ c →
      insertAtVal pos val τ c < insertAtVal pos val τ d →
      pos ∈ ({a, b, c, d} : Finset (Fin (m + 1))) → False) :
    insertAtVal pos val τ ∈ A1234 (m + 1) := by
  rw [mem_A1234_iff]; intro a b c d hab hbc hcd ⟨hac, hbc', hcd'⟩
  by_cases hmem : pos ∈ ({a, b, c, d} : Finset (Fin (m + 1)))
  · exact hno a b c d hab hbc hcd hac hbc' hcd' hmem
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.1)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.2.1)
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.2.2.1)
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hmem.2.2.2)
    simp only [insertAtVal_apply_succAbove, (Fin.strictMono_succAbove val).lt_iff_lt,
      Fin.succAbove_lt_succAbove_iff] at hab hbc hcd hac hbc' hcd'
    exact mem_A1234_iff.mp hτ a' b' c' d' hab hbc hcd ⟨hac, hbc', hcd'⟩

private lemma two_lt_inj_contradiction {m : ℕ} {val : Fin (m + 1)} (hval : val.val ≤ 1)
    {π : Equiv.Perm (Fin (m + 1))} {x y : Fin (m + 1)} (hxy : x < y)
    (hx : (π x).val < val.val) (hy : (π y).val < val.val) : False :=
  hxy.ne (π.injective ((Fin.ext (by dsimp; omega) : π x = ⟨0, Nat.succ_pos m⟩).trans
    (Fin.ext (by dsimp; omega) : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = π y)))

private lemma eq_last_of_mem_quad {m : ℕ} {a b c d : Fin (m + 1)} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hmem : Fin.last m ∈ ({a, b, c, d} : Finset (Fin (m + 1)))) : d = Fin.last m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact absurd (hab.trans (hbc.trans hcd)) (not_lt_of_ge (Fin.le_last _))
  · exact absurd (hbc.trans hcd) (not_lt_of_ge (Fin.le_last _))
  · exact absurd hcd (not_lt_of_ge (Fin.le_last _))
  · rfl

private lemma insertAtVal_last_avoids_of_val_le_one {m : ℕ} {val : Fin (m + 1)}
    (hval : val.val ≤ 1) {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m) :
    insertAtVal (Fin.last m) val τ ∈ A1234 (m + 1) := by
  refine avoids_insertAtVal_of_no_quad hτ fun a b c d hab hbc hcd hac hbc' hcd' hmem ↦ ?_
  rcases eq_last_of_mem_quad hab hbc hcd hmem with rfl; rw [insertAtVal_apply_self] at hcd'
  exact two_lt_inj_contradiction hval hab (hac.trans hcd') (hbc'.trans hcd')

private lemma insertAtVal_penult_avoids_of_val_le_one {m : ℕ} (hm : 1 ≤ m) {val : Fin (m + 1)}
    (hval : val.val ≤ 1) {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m) :
    insertAtVal ⟨m - 1, by omega⟩ val τ ∈ A1234 (m + 1) := by
  refine avoids_insertAtVal_of_no_quad hτ fun a b c d hab hbc hcd hac hbc' hcd' hmem ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have h1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).val < c.val := hab.trans hbc
    have h2 : c.val < d.val := hcd; have h3 : d.val < m + 1 := d.isLt; dsimp at h1; omega
  · have h1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).val < c.val := hbc
    have h2 : c.val < d.val := hcd; have h3 : d.val < m + 1 := d.isLt; dsimp at h1; omega
  · rw [insertAtVal_apply_self] at hac hbc'; exact two_lt_inj_contradiction hval hab hac hbc'
  · rw [insertAtVal_apply_self] at hcd'
    exact two_lt_inj_contradiction hval (hab.trans hbc) (hac.trans hcd') hcd'

private lemma card_A1234Last_le_two {n i : ℕ} (hi : i = 1 ∨ i = 2) (hn : i ≤ n) :
    a1234Last n i = a1234 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a1234Last_def, a1234_def, Nat.add_sub_cancel]; let val : Fin (m + 1) := ⟨i - 1, by omega⟩
  refine Finset.card_bij (fun π _ ↦ redPerm (deleteLast π) (deleteLast_injective π.injective))
    (fun π hπ ↦ redPerm_deleteLast_mem_avPerm (mem_A1234Last.mp hπ).2.1)
    (fun π₁ h₁ π₂ h₂ heq ↦ ?_) (fun τ hτ ↦ ?_)
  · refine eq_of_redPerm_deletePos_eq (Fin.last m) ?_
      (by rwa [← redPerm_deleteLast_eq, ← redPerm_deleteLast_eq])
    have hv₁ := (mem_A1234Last.mp h₁).2.2; have hv₂ := (mem_A1234Last.mp h₂).2.2
    change (π₁ (Fin.last m)).val + 1 = i at hv₁; change (π₂ (Fin.last m)).val + 1 = i at hv₂
    exact Fin.ext (by omega)
  · let π := insertAtVal (Fin.last m) val τ
    refine ⟨π, mem_A1234Last.mpr ⟨Nat.succ_pos m, insertAtVal_last_avoids_of_val_le_one
      (by dsimp [val]; omega) hτ, ?_⟩, (redPerm_deleteLast_eq π).trans
      (redPerm_deletePos_insertAtVal _ val τ)⟩
    change (π (Fin.last m)).val + 1 = i; rw [insertAtVal_apply_self]; dsimp [val]; omega

/-- For `1 ≤ n`, `a(n, 1) = a(n - 1)`. -/
theorem card_A1234Last_one {n : ℕ} (hn : 1 ≤ n) : a1234Last n 1 = a1234 (n - 1) :=
  card_A1234Last_le_two (Or.inl rfl) hn

/-- For `2 ≤ n`, `a(n, 2) = a(n - 1)`. -/
theorem card_A1234Last_two {n : ℕ} (hn : 2 ≤ n) : a1234Last n 2 = a1234 (n - 1) :=
  card_A1234Last_le_two (Or.inr rfl) hn

/-- For `2 ≤ n` and `1 ≤ i < h ≤ n`, `|A_{21}(n, h, i)| = a(n - 1, h - 1)`. -/
theorem card_A1234Desc {n h i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hih : i < h) (hhn : h ≤ n) :
    (A1234Desc n h i).card = a1234Last (n - 1) (h - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [a1234Last_def, Nat.add_sub_cancel]; let val : Fin (m + 1) := ⟨i - 1, by omega⟩
  have hpen_eq : (⟨m - 1, by omega⟩ : Fin (m + 1)) =
      (Fin.last m).succAbove ⟨m - 1, by omega⟩ := Fin.ext (by simp [Fin.succAbove_last])
  have hidx : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  refine Finset.card_bij (fun π _ ↦ redPerm (deleteLast π) (deleteLast_injective π.injective))
    (fun π hπ ↦ ?_) (fun π₁ h₁ π₂ h₂ heq ↦ ?_) (fun τ hτ ↦ ?_)
  · obtain ⟨_, hπ_av, hpen, hlast, _⟩ := mem_A1234Desc.mp hπ
    refine mem_A1234Last.mpr ⟨hm, redPerm_deleteLast_mem_avPerm hπ_av, ?_⟩
    rw [redPerm_deleteLast_eq]
    have h2 : (π ⟨m - 1, by omega⟩).val + 1 = h := by rwa [← hidx]
    have h1 : (π (Fin.last m)).val + 1 = i := hlast
    have hv := val_redPerm_deletePos_of_lt (Fin.last m) π hpen_eq.symm (Fin.lt_def.mpr (by omega))
    change (redPerm (deletePos π (Fin.last m)) _ ⟨m - 1, by omega⟩).val + 1 = h - 1; omega
  · refine eq_of_redPerm_deletePos_eq (Fin.last m) ?_
      (by rwa [← redPerm_deleteLast_eq, ← redPerm_deleteLast_eq])
    have hv₁ := (mem_A1234Desc.mp h₁).2.2.2.1; have hv₂ := (mem_A1234Desc.mp h₂).2.2.2.1
    change (π₁ (Fin.last m)).val + 1 = i at hv₁; change (π₂ (Fin.last m)).val + 1 = i at hv₂
    exact Fin.ext (by omega)
  · obtain ⟨_, hτ_av, hτ_last⟩ := mem_A1234Last.mp hτ; let π := insertAtVal (Fin.last m) val τ
    have hval_sa : ∀ x : Fin m, π x.castSucc = val.succAbove (τ x) := fun x ↦ by
      rw [← congrFun Fin.succAbove_last x, insertAtVal_apply_succAbove]
    have hπ_pen : π ⟨m - 1, by omega⟩ = ⟨h - 1, by omega⟩ := by
      have h' := hval_sa ⟨m - 1, by omega⟩
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr
        (by change i - 1 ≤ (τ ⟨m - 1, by omega⟩).val; omega))] at h'
      exact h'.trans (Fin.ext (by simp only [Fin.val_succ]; omega))
    have hπ_av : π ∈ A1234 (m + 1) := by
      refine avoids_insertAtVal_of_no_quad hτ_av fun a b c d hab hbc hcd hac hbc' hcd' hmem ↦ ?_
      rcases eq_last_of_mem_quad hab hbc hcd hmem with rfl; rw [insertAtVal_apply_self] at hcd'
      have hc_lt_pen : c < ⟨m - 1, by omega⟩ := by
        have hne : c ≠ ⟨m - 1, by omega⟩ := fun heq ↦ by
          rw [heq, hπ_pen] at hcd'; have : h - 1 < val.val := hcd'; dsimp [val] at this; omega
        have hle : c.val ≤ m - 1 := by
          have hcm : c.val < (Fin.last m).val := hcd; simp only [Fin.val_last] at hcm; omega
        exact Fin.lt_def.mpr (lt_of_le_of_ne hle fun h ↦ hne (Fin.ext h))
      have hcd_pen : π c < π ⟨m - 1, by omega⟩ :=
        hcd'.trans (by rw [hπ_pen]; exact Fin.lt_def.mpr (by dsimp [val]; omega))
      have ha' : π a = val.succAbove (τ ⟨a.val, hab.trans (hbc.trans hcd)⟩) :=
        hval_sa ⟨a.val, hab.trans (hbc.trans hcd)⟩
      have hb' : π b = val.succAbove (τ ⟨b.val, hbc.trans hcd⟩) := hval_sa ⟨b.val, hbc.trans hcd⟩
      have hc' : π c = val.succAbove (τ ⟨c.val, hcd⟩) := hval_sa ⟨c.val, hcd⟩
      have hpen' : π ⟨m - 1, by omega⟩ = val.succAbove (τ ⟨m - 1, by omega⟩) :=
        hval_sa ⟨m - 1, by omega⟩
      change π a < π c at hac; change π b < π c at hbc'
      rw [ha', hc', (Fin.strictMono_succAbove val).lt_iff_lt] at hac
      rw [hb', hc', (Fin.strictMono_succAbove val).lt_iff_lt] at hbc'
      rw [hc', hpen', (Fin.strictMono_succAbove val).lt_iff_lt] at hcd_pen
      exact mem_A1234_iff.mp hτ_av _ _ _ _ hab hbc hc_lt_pen ⟨hac, hbc', hcd_pen⟩
    refine ⟨π, mem_A1234Desc.mpr ⟨by omega, hπ_av, ?_, ?_, hih⟩,
      (redPerm_deleteLast_eq π).trans (redPerm_deletePos_insertAtVal (Fin.last m) val τ)⟩
    · rw [hidx, hπ_pen]; dsimp; omega
    · change (π (Fin.last m)).val + 1 = i; rw [insertAtVal_apply_self]; dsimp [val]; omega

private lemma card_A1234Asc_le_two {n j i : ℕ} (hn : 2 ≤ n) (hj : j = 1 ∨ j = 2)
    (hji : j < i) (hin : i ≤ n) : (A1234Asc n j i).card = a1234Last (n - 1) (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [a1234Last_def, Nat.add_sub_cancel]
  let pos : Fin (m + 1) := ⟨m - 1, by omega⟩; let val : Fin (m + 1) := ⟨j - 1, by omega⟩
  have hidx : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = pos := Fin.ext (by dsimp [pos]; omega)
  have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = pos.succAbove ⟨m - 1, by omega⟩ := by
    rw [Fin.succAbove_of_le_castSucc _ _ (le_rfl : pos ≤ (⟨m - 1, by omega⟩ : Fin m).castSucc)]
    exact Fin.ext (by simp only [Fin.val_succ]; omega)
  refine Finset.card_bij (fun π _ ↦ redPerm (deletePos π pos) (deletePos_injective π.injective pos))
    (fun π hπ ↦ ?_) (fun π₁ h₁ π₂ h₂ heq ↦ ?_) (fun τ hτ ↦ ?_)
  · obtain ⟨_, hπ_av, hpen, hlast, _⟩ := mem_A1234Asc.mp hπ
    refine mem_A1234Last.mpr ⟨hm, redPerm_deletePos_mem_avPerm hπ_av pos, ?_⟩
    have hpi_pos : (π pos).val + 1 = j := by rwa [← hidx]
    have hpi_last : (π ⟨m, Nat.lt_succ_self m⟩).val + 1 = i := hlast
    have hv := val_redPerm_deletePos_of_lt pos π hlast_eq.symm (Fin.lt_def.mpr (by omega))
    change (redPerm (deletePos π pos) _ ⟨m - 1, by omega⟩).val + 1 = i - 1; omega
  · refine eq_of_redPerm_deletePos_eq pos ?_ heq
    have h1 := (mem_A1234Asc.mp h₁).2.2.1; have h2 := (mem_A1234Asc.mp h₂).2.2.1
    rw [hidx] at h1 h2; exact Fin.ext (by omega)
  · obtain ⟨_, hτ_av, hτ_last⟩ := mem_A1234Last.mp hτ; let π := insertAtVal pos val τ
    have hπ_last : (π ⟨m, Nat.lt_succ_self m⟩).val + 1 = i := by
      rw [hlast_eq, insertAtVal_apply_succAbove, Fin.succAbove_of_le_castSucc _ _
        (Fin.le_iff_val_le_val.mpr (by change j - 1 ≤ (τ ⟨m - 1, by omega⟩).val; omega))]
      simp only [Fin.val_succ]; omega
    have hπ_pen : (π pos).val + 1 = j := by rw [insertAtVal_apply_self]; dsimp [val]; omega
    refine ⟨π, mem_A1234Asc.mpr ⟨by omega, insertAtVal_penult_avoids_of_val_le_one hm
      (by dsimp [val]; omega) hτ_av, by rwa [hidx], hπ_last, hji⟩,
      redPerm_deletePos_insertAtVal pos val τ⟩

/-- For `2 ≤ n` and `1 < i ≤ n`, `|A_{12}(n, 1, i)| = a(n - 1, i - 1)`. -/
theorem card_A1234Asc_one {n i : ℕ} (hn : 2 ≤ n) (hi : 1 < i) (hin : i ≤ n) :
    (A1234Asc n 1 i).card = a1234Last (n - 1) (i - 1) :=
  card_A1234Asc_le_two hn (Or.inl rfl) hi hin

/-- For `2 ≤ n` and `2 < i ≤ n`, `|A_{12}(n, 2, i)| = a(n - 1, i - 1)`. -/
theorem card_A1234Asc_two {n i : ℕ} (hn : 2 ≤ n) (hi : 2 < i) (hin : i ≤ n) :
    (A1234Asc n 2 i).card = a1234Last (n - 1) (i - 1) :=
  card_A1234Asc_le_two hn (Or.inr rfl) hi hin

private lemma one_le_a1234Last {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) : 1 ≤ a1234Last m t := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let val : Fin (k + 1) := ⟨t - 1, by omega⟩
  let π := insertAtVal (Fin.last k) val (Fin.revPerm : Equiv.Perm (Fin k))
  have hπ_av : π ∈ A1234 (k + 1) := by
    rw [mem_A1234_iff]; intro a b c d hab hbc hcd ⟨hac, _, _⟩
    have hc_lt : c < Fin.last k := lt_of_le_of_ne (Fin.le_last c) (hcd.trans_le (Fin.le_last d)).ne
    have ha_lt : a < Fin.last k := hab.trans (hbc.trans hc_lt)
    change π (⟨a.val, ha_lt⟩ : Fin k).castSucc < π (⟨c.val, hc_lt⟩ : Fin k).castSucc at hac
    rw [← congrFun (Fin.succAbove_last (n := k)) ⟨a.val, ha_lt⟩,
      ← congrFun (Fin.succAbove_last (n := k)) ⟨c.val, hc_lt⟩,
      insertAtVal_apply_succAbove, insertAtVal_apply_succAbove,
      (Fin.strictMono_succAbove val).lt_iff_lt] at hac
    have hac'' : (Fin.revPerm ⟨a.val, ha_lt⟩).val < (Fin.revPerm ⟨c.val, hc_lt⟩).val := hac
    simp only [Fin.revPerm_apply, Fin.val_rev] at hac''
    have hac_v : a.val < c.val := hab.trans hbc; omega
  rw [a1234Last_def]; refine Finset.card_pos.mpr ⟨π, mem_A1234Last.mpr ⟨Nat.succ_pos k, hπ_av, ?_⟩⟩
  change (π (Fin.last k)).val + 1 = t; rw [insertAtVal_apply_self]; dsimp [val]; omega

/-- Gap-vector characterization for `A_{12}(n, j, i)`: for `2 ≤ n` and `1 ≤ j < i ≤ n`,
`A_{12}(n, j, i)` is nonempty if and only if `j = 1` or `j = 2`. -/
theorem nonempty_A1234Asc_iff {n j i : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hji : j < i) (hin : i ≤ n) :
    (A1234Asc n j i).Nonempty ↔ j = 1 ∨ j = 2 := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun hj12 ↦ ?_⟩
  · obtain ⟨_, hπ_av, hpen, hlast, _⟩ := mem_A1234Asc.mp hπ
    rcases val_penult_eq_zero_or_one_of_lt_last hn hπ_av (Fin.lt_def.mpr (by omega)) with h0 | h1
    · left; omega
    · right; omega
  · rw [← Finset.card_pos, card_A1234Asc_le_two hn hj12 hji hin]
    exact one_le_a1234Last (by omega) (by omega)

/-- Initial conditions for `a1234Last`: `a(1, 1) = 1` and `a(1, i) = 0` for all `i ≥ 2`. -/
theorem a1234Last_base : a1234Last 1 1 = 1 ∧ ∀ i : ℕ, 2 ≤ i → a1234Last 1 i = 0 := by
  refine ⟨(card_A1234Last_one le_rfl).trans ?_, fun i hi ↦ ?_⟩
  · rw [a1234_def, A1234_def]
    have h0 : avPerm 0 {PatternPerm.perm1234, PatternPerm.perm2134} = {1} := by
      ext π; simp only [mem_avPerm, Finset.mem_singleton, Subsingleton.elim π 1, iff_true]
      intro σ _; exact Equiv.Perm.avoidsPattern_zero 1 σ
    rw [h0, Finset.card_singleton]
  · rw [a1234Last_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ; obtain ⟨_, _, hlast⟩ := mem_A1234Last.mp hπ
    have hlt := (π ⟨1 - 1, by decide⟩).isLt; omega

/-- Recurrence for `a(n, i)` when `2 ≤ n` and `1 ≤ i ≤ n`. -/
theorem a1234Last_rec {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    a1234Last n i =
      if i = 1 ∨ i = 2 then a1234 (n - 1)
      else 2 * a1234Last (n - 1) (i - 1) + ∑ j ∈ Finset.Icc i (n - 1), a1234Last (n - 1) j := by
  split_ifs with hi12
  · exact card_A1234Last_le_two hi12 (by omega)
  · rw [a1234Last_eq_sum_card_12_21 hn hi]
    have h12 : ∑ j ∈ Finset.Icc 1 (i - 1), (A1234Asc n j i).card =
        2 * a1234Last (n - 1) (i - 1) := by
      have hsplit : Finset.Icc 1 (i - 1) = insert 1 (insert 2 (Finset.Icc 3 (i - 1))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hzero : ∑ j ∈ Finset.Icc 3 (i - 1), (A1234Asc n j i).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_; obtain ⟨hj3, hji⟩ := Finset.mem_Icc.mp hj
        rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; have := (nonempty_A1234Asc_iff hn (by omega) (by omega) hin).mp hne; omega
      rw [hzero, add_zero, card_A1234Asc_one hn (by omega) hin,
        card_A1234Asc_two hn (by omega) hin, two_mul]
    have h21 : ∑ h ∈ Finset.Icc (i + 1) n, (A1234Desc n h i).card =
        ∑ j ∈ Finset.Icc i (n - 1), a1234Last (n - 1) j := by
      refine Finset.sum_bij (fun h _ ↦ h - 1)
        (fun h hh ↦ by simp only [Finset.mem_Icc] at hh ⊢; omega)
        (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hj; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩, Nat.add_sub_cancel j 1⟩)
        fun h hh ↦ card_A1234Desc hn hi (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2
    rw [h12, h21]

/-- Counterexample at `n = 3, i = 3` showing that summing `a1234Last 2 h` from `h = 1` to `2`
plus `2 * a1234Last 2 2` evaluates to `4`, whereas `a1234Last 3 3 = 2` (the true recurrence
sums `h` starting from `i`). -/
theorem erratum_line424_a1234_counterexample :
    a1234Last 3 3 = 2 ∧
      ∑ h ∈ Finset.Icc 1 2, a1234Last 2 h + 2 * a1234Last 2 2 = 4 ∧
      a1234Last 3 3 ≠ ∑ h ∈ Finset.Icc 1 2, a1234Last 2 h + 2 * a1234Last 2 2 := by
  have ha1 : a1234 1 = 1 := by
    rw [a1234_eq_sum_a1234Last le_rfl, Finset.Icc_self, Finset.sum_singleton, a1234Last_base.1]
  have h21 : a1234Last 2 1 = 1 := by
    rw [a1234Last_rec (by decide) (by decide) (by decide), ite_eq_left (by decide), ha1]
  have h22 : a1234Last 2 2 = 1 := by
    rw [a1234Last_rec (by decide) (by decide) (by decide), ite_eq_left (by decide), ha1]
  have h33 : a1234Last 3 3 = 2 := by
    rw [a1234Last_rec (by decide) (by decide) (by decide), ite_eq_right (by decide)]; simp [h22]
  have hsum : ∑ h ∈ Finset.Icc 1 2, a1234Last 2 h + 2 * a1234Last 2 2 = 4 := by
    rw [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by decide), h21, h22]
  exact ⟨h33, hsum, by omega⟩

end PermScheme

/-! ### 2. Descending-block structural lemmas -/

section DescendingBlocks

private lemma strictAnti_interval_eq {lo hi v0 : ℕ} {f : ℕ → ℕ}
    (hf_mem : ∀ t, lo ≤ t → t ≤ hi → v0 ≤ f t ∧ f t ≤ v0 + (hi - lo))
    (hf_anti : ∀ a b, lo ≤ a → a < b → b ≤ hi → f b < f a) {t : ℕ} (hlo : lo ≤ t)
    (hhi : t ≤ hi) : f t = v0 + (hi - t) := by
  have hinj : ∀ s : Finset ℕ, (∀ x ∈ s, lo ≤ x ∧ x ≤ hi) → Set.InjOn f s := fun s hs a ha b hb h ↦
    lt_trichotomy a b |>.elim (fun l ↦ absurd (h ▸ hf_anti a b (hs a ha).1 l (hs b hb).2)
      (lt_irrefl _)) (·.elim id fun g ↦ absurd (h ▸ hf_anti b a (hs b hb).1 g (hs a ha).2)
      (lt_irrefl _))
  have h1 : (Finset.Ioc t hi).card ≤ (Finset.Ico v0 (f t)).card :=
    Finset.card_le_card_of_injOn f (fun u hu ↦ Finset.mem_Ico.mpr
      ⟨(hf_mem u (hlo.trans (Finset.mem_Ioc.mp hu).1.le) (Finset.mem_Ioc.mp hu).2).1,
        hf_anti t u hlo (Finset.mem_Ioc.mp hu).1 (Finset.mem_Ioc.mp hu).2⟩)
      (hinj _ fun _ hx ↦ ⟨hlo.trans (Finset.mem_Ioc.mp hx).1.le, (Finset.mem_Ioc.mp hx).2⟩)
  have h2 : (Finset.Ico lo t).card ≤ (Finset.Ioc (f t) (v0 + (hi - lo))).card :=
    Finset.card_le_card_of_injOn f (fun u hu ↦ Finset.mem_Ioc.mpr
      ⟨hf_anti u t (Finset.mem_Ico.mp hu).1 (Finset.mem_Ico.mp hu).2 hhi,
        (hf_mem u (Finset.mem_Ico.mp hu).1 ((Finset.mem_Ico.mp hu).2.le.trans hhi)).2⟩)
      (hinj _ fun _ hx ↦ ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.le.trans hhi⟩)
  simp only [Nat.card_Ioc, Nat.card_Ico] at h1 h2; have := hf_mem t hlo hhi; omega

private lemma exists_val_notMem_Icc {n lo hi : ℕ} (π : Equiv.Perm (Fin n))
    {a : Fin n} (ha1 : lo ≤ a.val) (ha2 : a.val ≤ hi) {S : Finset ℕ}
    (hS : S.card = hi - lo + 1) (ha_nmem : (π a).val ∉ S) :
    ∃ v ∈ S, ∀ t : Fin n, lo ≤ t.val → t.val ≤ hi → (π t).val ≠ v := by
  let T := (Finset.Icc lo hi).erase a.val
  have hT_card : (T.image fun j ↦ if hj : j < n then (π ⟨j, hj⟩).val else 0).card < S.card := by
    have hcard_T : T.card = hi - lo := by
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨ha1, ha2⟩), Nat.card_Icc]; omega
    exact Finset.card_image_le.trans_lt (by omega)
  obtain ⟨v, hvS, hv_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_card
  refine ⟨v, hvS, fun t ht1 ht2 heq ↦ ?_⟩
  by_cases hta : t.val = a.val
  · have hta' : t = a := Fin.ext hta; subst hta'; exact ha_nmem (heq ▸ hvS)
  · exact hv_nmem (Finset.mem_image.mpr ⟨t.val, Finset.mem_erase.mpr
      ⟨hta, Finset.mem_Icc.mpr ⟨ht1, ht2⟩⟩, by simp [t.isLt, heq]⟩)

private lemma surj_range_of_lt {n lo hi : ℕ} (π : Equiv.Perm (Fin n)) (hlo : lo ≤ hi)
    (hhi : hi < n) (hlt : ∀ t : Fin n, lo ≤ t.val → t.val ≤ hi → (π t).val < hi - lo + 1) :
    ∀ v : Fin n, v.val < hi - lo + 1 ↔ ∃ t : Fin n, lo ≤ t.val ∧ t.val ≤ hi ∧ π t = v := by
  have himg_eq : (Finset.Icc lo hi).image
      (fun j ↦ if hj : j < n then (π ⟨j, hj⟩).val else 0) = Finset.range (hi - lo + 1) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; have hjn : j < n := by omega
      simp only [hjn, ↓reduceDIte, Finset.mem_range]; exact hlt ⟨j, hjn⟩ hj1 hj2
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · rw [Nat.card_Icc]; omega
      · intro x hx y hy heq
        obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx; obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
        have hxn : x < n := by omega
        have hyn : y < n := by omega
        simp only [hxn, hyn, ↓reduceDIte] at heq; exact congrArg Fin.val (π.injective (Fin.ext heq))
  intro v; refine ⟨fun hv ↦ ?_, fun ⟨t, ht1, ht2, heq⟩ ↦ heq ▸ hlt t ht1 ht2⟩
  have hmem := Finset.mem_range.mpr hv; rw [← himg_eq, Finset.mem_image] at hmem
  rcases hmem with ⟨j, hj, heq⟩; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hjn : j < n := by omega
  simp only [hjn, ↓reduceDIte] at heq; exact ⟨⟨j, hjn⟩, hj1, hj2, Fin.ext heq⟩

private lemma perm_interval_eq_of_lt_last {n lo hi : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ A1234 n) {pivot last : Fin n} (hpiv_lo : pivot.val < lo)
    (hpiv_val : (π pivot).val = 0) (hhi_last : hi < last.val)
    (hlt_last : ∀ t : Fin n, lo ≤ t.val → t.val ≤ hi → π t < π last)
    (hle_top : ∀ t : Fin n, lo ≤ t.val → t.val ≤ hi → (π t).val ≤ 1 + (hi - lo))
    {t : Fin n} (ht1 : lo ≤ t.val) (ht2 : t.val ≤ hi) : (π t).val = 1 + (hi - t.val) := by
  have heq := strictAnti_interval_eq (lo := lo) (hi := hi) (v0 := 1)
    (f := fun j ↦ if hj : j < n then (π ⟨j, hj⟩).val else 0) (fun u hu1 hu2 ↦ by
      have hun : u < n := lt_trans (by omega) last.isLt; simp only [hun, ↓reduceDIte]
      have hne : pivot ≠ ⟨u, hun⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hpos : (π ⟨u, hun⟩).val ≠ 0 := fun h ↦ hne (π.injective (Fin.ext (by rw [hpiv_val, h])))
      have hlt' := hle_top ⟨u, hun⟩ (by dsimp; omega) (by dsimp; omega); omega)
    (fun a b ha1 hab hb2 ↦ by
      have han : a < n := lt_trans (by omega) last.isLt
      have hbn : b < n := lt_trans (by omega) last.isLt
      simp only [han, hbn, ↓reduceDIte]; by_contra hge
      have hlt_ab : π ⟨a, han⟩ < π ⟨b, hbn⟩ :=
        lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hab.ne (congrArg Fin.val (π.injective h))
      have hpa : π pivot < π ⟨a, han⟩ := by
        have hne : pivot ≠ ⟨a, han⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hpos : (π ⟨a, han⟩).val ≠ 0 :=
          fun h ↦ hne (π.injective (Fin.ext (by rw [hpiv_val, h])))
        exact Fin.lt_def.mpr (by omega)
      exact mem_A1234_iff.mp hπ pivot ⟨a, han⟩ ⟨b, hbn⟩ last (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr hab) (Fin.lt_def.mpr (by dsimp; omega))
        ⟨hpa.trans hlt_ab, hlt_ab, hlt_last ⟨b, hbn⟩ (by dsimp; omega) hb2⟩) ht1 ht2
  simp only [t.isLt, ↓reduceDIte, Fin.eta] at heq; exact heq

/-- General descending-block lemma: for any `n ≥ 3`, `π ∈ A1234 n`, `π_{n-1} = 2` (0-indexed
`1`), `π_k = 1` (0-indexed `0`) with `n - parkingTable π ⟨n - 1, _⟩ ≤ k.val` and `k.val + 2 < n`,
setting `r1 = n - 1 - k.val`:
(1) `2 ≤ r1 < parkingTable π ⟨n - 1, _⟩`,
(2) `(π t).val = n - 2 - t.val + 1` for `k.val < t.val ≤ n - 2`,
(3) `r1 ≤ (π b).val` for `b < k`, and `(π t).val < (π b).val` for `b < k` and `k ≤ t ≤ n - 2`,
(4) `{π_k, ..., π_{n-2}} = {0, ..., r1 - 1}`,
(5) `parkingTable π t = if t.val = k.val + 1 then 2 else 1` for `k.val ≤ t.val ≤ n - 2`, and
(6) the subword `(π_k, ..., π_{n-2})` has `parkingRunLength` equal to `1, 2, 1, ..., 1`. -/
theorem descending_block_of_penult_two {n : ℕ} {π : Equiv.Perm (Fin n)} {k : Fin n}
    (hn : 3 ≤ n) (hπ : π ∈ A1234 n) (hpen : (π ⟨n - 2, by omega⟩).val = 1)
    (hk_lo : n - parkingTable π ⟨n - 1, by omega⟩ ≤ k.val)
    (hk_hi : k.val + 2 < n) (hk_val : (π k).val = 0) :
    let r1 := n - 1 - k.val
    (2 ≤ r1 ∧ r1 < parkingTable π ⟨n - 1, by omega⟩) ∧
      (∀ t : Fin n, k.val < t.val → t.val ≤ n - 2 → (π t).val = n - 2 - t.val + 1) ∧
      (∀ b : Fin n, b < k → r1 ≤ (π b).val) ∧
      (∀ b t : Fin n, b < k → k.val ≤ t.val → t.val ≤ n - 2 → (π t).val < (π b).val) ∧
      (∀ v : Fin n, v.val < r1 ↔ ∃ t : Fin n, k.val ≤ t.val ∧ t.val ≤ n - 2 ∧ π t = v) ∧
      (∀ t : Fin n, k.val ≤ t.val → t.val ≤ n - 2 →
        parkingTable π t = if t.val = k.val + 1 then 2 else 1) ∧
      (∀ u : Fin r1,
        parkingRunLength (subword π (OrderEmbedding.ofStrictMono
          (fun x : Fin r1 ↦ (⟨k.val + x.val, by omega⟩ : Fin n))
          (fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_left h _)))) u =
          if u.val = 1 then 2 else 1) := by
  intro r1; let last : Fin n := ⟨n - 1, by omega⟩
  have hr_le : parkingTable π last ≤ n := (parkingTable_le π last).trans_eq (by dsimp [last]; omega)
  have hr1_lo : 2 ≤ r1 := by dsimp [r1]; omega
  have hr1_hi : r1 < parkingTable π last := by dsimp [r1, last] at hk_lo ⊢; omega
  have hr_val : parkingTable π last ≤ (π last).val + 1 := parkingTable_le_val_add_one π last
  have hlt_last : ∀ t : Fin n, k.val ≤ t.val → t.val ≤ n - 2 → π t < π last := fun t _ _ ↦
    apply_lt_of_le_parkingTable (by dsimp [last] at hk_lo ⊢; omega)
      (Fin.lt_def.mpr (by dsimp [last]; omega))
  have hval_lt : ∀ t : Fin n, k.val ≤ t.val → t.val ≤ n - 2 → (π t).val < r1 := by
    intro a ha1 ha2; by_contra hge; push Not at hge
    have hak : k < a := Fin.lt_def.mpr (lt_of_le_of_ne ha1 fun heq ↦ by
      rw [← (Fin.ext heq : k = a), hk_val] at hge; omega)
    obtain ⟨v, hv_rng, hv_ne⟩ := exists_val_notMem_Icc π ha1 ha2 (S := Finset.range r1)
      (by rw [Finset.card_range]; dsimp [r1]; omega)
      (by simpa [Finset.mem_range] using not_lt.mpr hge)
    have hv_lt : v < r1 := Finset.mem_range.mp hv_rng
    let b := π.symm ⟨v, by dsimp [r1] at hv_lt; omega⟩
    have hbv : (π b).val = v := congrArg Fin.val (π.apply_symm_apply _)
    have hb_lt_k : b < k := by
      by_contra hbk; have hbk' : k.val ≤ b.val := not_lt.mp hbk
      rcases eq_or_lt_of_le (show b.val ≤ n - 1 by omega) with hbn | hbn
      · rw [(Fin.ext hbn : b = last)] at hbv; omega
      · exact hv_ne b hbk' (by omega) hbv
    have hv0 : 0 < v := by by_contra h0; exact hb_lt_k.ne (π.injective (Fin.ext (by omega)))
    exact mem_A1234_iff.mp hπ b k a last hb_lt_k hak (Fin.lt_def.mpr (by dsimp [last]; omega))
      ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hlt_last a ha1 ha2⟩
  have hsurj : ∀ v : Fin n, v.val < r1 ↔ ∃ t : Fin n, k.val ≤ t.val ∧ t.val ≤ n - 2 ∧ π t = v :=
    fun v ↦ by
      simpa [show n - 2 - k.val + 1 = r1 by dsimp [r1]; omega] using surj_range_of_lt (lo := k.val)
        (hi := n - 2) π (by omega) (by omega)
        (fun t ht1 ht2 ↦ by have := hval_lt t ht1 ht2; dsimp [r1] at this; omega) v
  have hb_ge : ∀ b : Fin n, b < k → r1 ≤ (π b).val := fun b hbk ↦ by
    by_contra hlt; obtain ⟨t, _, _, htb⟩ := (hsurj (π b)).mp (not_le.mp hlt)
    have := π.injective htb; have : b.val < k.val := hbk; omega
  have hbt_lt : ∀ b t : Fin n, b < k → k.val ≤ t.val → t.val ≤ n - 2 → (π t).val < (π b).val :=
    fun b t hbk ht1 ht2 ↦ (hval_lt t ht1 ht2).trans_le (hb_ge b hbk)
  have hformula : ∀ t : Fin n, k.val < t.val → t.val ≤ n - 2 → (π t).val = n - 2 - t.val + 1 :=
    fun t ht1 ht2 ↦ (perm_interval_eq_of_lt_last hπ (pivot := k) (last := last) (by omega) hk_val
      (by dsimp [last]; omega) (fun u _ hu2 ↦ hlt_last u (by omega) hu2)
      (fun u _ hu2 ↦ by have := hval_lt u (by omega) hu2; dsimp [r1] at this; omega)
      ht1 ht2).trans (by omega)
  have hpt : ∀ t : Fin n, k.val ≤ t.val → t.val ≤ n - 2 →
      parkingTable π t = if t.val = k.val + 1 then 2 else 1 := fun t ht1 ht2 ↦ by
    rcases eq_or_lt_of_le ht1 with htk | htk
    · rw [ite_eq_right (by omega), parkingTable_def]
      by_cases hk0 : k.val = 0
      · exact parkingRunLength_eq_one_of_val_eq_zero π (htk.symm.trans hk0)
      · have := hb_ge ⟨k.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        have htv : (π t).val = 0 := by rw [(Fin.ext htk.symm : t = k), hk_val]
        exact parkingRunLength_eq_one_of_lt (j := ⟨k.val - 1, by omega⟩) (by dsimp; omega)
          (Fin.lt_def.mpr (by omega))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt htk) with htk1 | htk1
      · rw [ite_eq_left htk1.symm, parkingTable_eq_iff]
        refine ⟨by decide, by omega, fun j hj1 hj2 ↦ (eq_or_lt_of_le hj2).elim
          (fun h ↦ by rw [Fin.ext h]) fun _ ↦ Fin.le_iff_val_le_val.mpr
            (by rw [(Fin.ext (by omega) : j = k), hk_val]; exact Nat.zero_le _),
          fun _ ↦ Fin.lt_def.mpr (hbt_lt _ t (Fin.lt_def.mpr (by dsimp; omega)) ht1 ht2)⟩
      · rw [ite_eq_right (by omega), parkingTable_def]
        refine parkingRunLength_eq_one_of_lt (j := ⟨t.val - 1, by omega⟩) (by dsimp; omega) ?_
        have h1 := hformula t htk ht2
        have h2 := hformula ⟨t.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        exact Fin.lt_def.mpr (by dsimp at h2 ⊢; omega)
  let e : Fin r1 ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun x : Fin r1 ↦ (⟨k.val + x.val, by omega⟩ : Fin n))
    (fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_left h _))
  have he_val : ∀ x : Fin r1, (e x).val = k.val + x.val := fun _ ↦ rfl
  have hsub : ∀ u : Fin r1, parkingRunLength (subword π e) u = if u.val = 1 then 2 else 1 :=
    fun u ↦ by
      by_cases hu0 : u.val = 0
      · rw [ite_eq_right (by omega)]; exact parkingRunLength_eq_one_of_val_eq_zero _ hu0
      · by_cases hu1 : u.val = 1
        · rw [ite_eq_left hu1]
          have hlen := parkingRunLength_eq_succ_of_forall_le (w := subword π e) (i := u) fun j hj ↦
            (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl) fun hju ↦ by
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have : j.val < u.val := hju; dsimp; omega)
              rw [hj0, subword_apply, (Fin.ext (by rw [he_val]; simp) : e ⟨0, by omega⟩ = k)]
              exact Fin.le_iff_val_le_val.mpr (by rw [hk_val]; exact Nat.zero_le _)
          omega
        · rw [ite_eq_right hu1]
          refine parkingRunLength_eq_one_of_lt (j := ⟨u.val - 1, by omega⟩) (by dsimp; omega) ?_
          have heu := he_val u; have heu1 := he_val ⟨u.val - 1, by omega⟩; dsimp only at heu1
          have h1 := hformula (e u) (by omega) (by dsimp [r1] at u ⊢; omega)
          have h2 := hformula (e ⟨u.val - 1, by omega⟩) (by omega) (by dsimp [r1] at u ⊢; omega)
          simp only [subword_apply]; exact Fin.lt_def.mpr (by omega)
  exact ⟨⟨hr1_lo, hr1_hi⟩, hformula, hb_ge, hbt_lt, hsurj, hpt, hsub⟩

/-- Descending-block structure before `π_n = n`: when `3 ≤ n`, `π ∈ A1234 n`, `π_{n-1} = 2`
(`val = 1`), `π_n = n` (`val = n - 1`), and `k : Fin n` has `k.val + 2 < n` with `π_k = 1`
(`val = 0`), setting `r1 = n - 1 - k.val` gives `2 ≤ r1 ≤ n - 1`, descending values
`(1, r1, r1 - 1, ..., 3, 2, n)`, `(π b).val ≥ r1` for all `b < k`, and parking run-lengths
`1, 2, 1, ..., 1` on `(π_k, ..., π_{n-2})` (and in `parkingTable π`). -/
theorem lemma_item1_r1 {n : ℕ} {π : Equiv.Perm (Fin n)} {k : Fin n}
    (hn : 3 ≤ n) (hπ : π ∈ A1234 n) (hpen : (π ⟨n - 2, by omega⟩).val = 1)
    (hlast : (π ⟨n - 1, by omega⟩).val = n - 1) (hk_hi : k.val + 2 < n)
    (hk_val : (π k).val = 0) :
    let r1 := n - 1 - k.val
    (2 ≤ r1 ∧ r1 ≤ n - 1) ∧
      (∀ t : Fin n, k.val < t.val → t.val ≤ n - 2 → (π t).val = n - 2 - t.val + 1) ∧
      (∀ b : Fin n, b < k → r1 ≤ (π b).val) ∧
      (∀ t : Fin n, k.val ≤ t.val → t.val ≤ n - 2 →
        parkingTable π t = if t.val = k.val + 1 then 2 else 1) ∧
      (∀ u : Fin r1,
        parkingRunLength (subword π (OrderEmbedding.ofStrictMono
          (fun x : Fin r1 ↦ (⟨k.val + x.val, by omega⟩ : Fin n))
          (fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_left h _)))) u =
          if u.val = 1 then 2 else 1) := by
  have hpt_last : parkingTable π ⟨n - 1, by omega⟩ = n := by
    rw [parkingTable_def]
    have heq := parkingRunLength_eq_succ_of_forall_le (w := π) (i := ⟨n - 1, by omega⟩) fun j _ ↦
      Fin.le_iff_val_le_val.mpr (by rw [hlast]; have := (π j).isLt; omega)
    dsimp at heq; omega
  obtain ⟨⟨hr1_lo, _⟩, hformula, hb_ge, _, _, hpt, hsub⟩ :=
    descending_block_of_penult_two hn hπ hpen (by rw [hpt_last]; omega) hk_hi hk_val
  exact ⟨⟨hr1_lo, by omega⟩, hformula, hb_ge, hpt, hsub⟩

/-- Descending-tail structure when `π_{n-1} = 2`: if `π ∈ A1234 n`, `1 ≤ r < i ≤ n`, `π_n = i`,
`π_{n-1} = 2`, `π_a = 1` for some `a ≤ n - r` (1-indexed), `π_k < i` for all
`n - r + 1 ≤ k ≤ n - 2`, and `π_{n-r} > i`, then
`(π_{n-r+1}, ..., π_{n-2}, 2, i) = (r, r - 1, ..., 3, 2, i)` and `parkingTable π` equals `1` on
all positions `[n - r + 1, n - 1]` (1-indexed). -/
theorem lemma_item2_decreasing {n i r : ℕ} {π : Equiv.Perm (Fin n)} {a : Fin n}
    (hi : 1 ≤ i) (hin : i ≤ n) (hr : 1 ≤ r) (hri : r < i)
    (hlast : (π ⟨n - 1, by omega⟩).val + 1 = i) (hpen : (π ⟨n - 2, by omega⟩).val + 1 = 2)
    (ha_le : a.val + 1 ≤ n - r) (ha_val : (π a).val + 1 = 1)
    (hlt_i : ∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 3 → (π t).val + 1 < i)
    (hπ : π ∈ A1234 n) (hgt_i : i < (π ⟨n - r - 1, by omega⟩).val + 1) :
    (∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → (π t).val + 1 = n - t.val) ∧
      (∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → parkingTable π t = 1) := by
  have hn : 0 < n := lt_of_lt_of_le hi hin
  have hr2 : 2 ≤ r := by
    by_contra hr1; rw [(Fin.ext (by dsimp; omega) : (⟨n - r - 1, by omega⟩ : Fin n) =
      ⟨n - 2, by omega⟩)] at hgt_i; omega
  have ha_lt_nr : a.val < n - r - 1 := by
    by_contra hge; rw [(Fin.ext (by dsimp; omega) : a = ⟨n - r - 1, by omega⟩)] at ha_val; omega
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlt_last : ∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → π t < π last := fun t ht1 ht2 ↦
    (eq_or_lt_of_le ht2).elim (fun h ↦ Fin.lt_def.mpr
      (by rw [(Fin.ext h : t = ⟨n - 2, by omega⟩)]; dsimp [last]; omega)) fun h ↦ by
        have := hlt_i t ht1 (by omega); exact Fin.lt_def.mpr (by dsimp [last]; omega)
  have hval_lt_r : ∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → (π t).val < r := by
    intro b hb1 hb2; by_contra hge; push Not at hge
    obtain ⟨v, hv_ico, hv_ne⟩ := exists_val_notMem_Icc π hb1 hb2 (S := Finset.Ico 1 r)
      (by rw [Nat.card_Ico]; omega) (by simp [Finset.mem_Ico]; omega)
    obtain ⟨hv1, hvr⟩ := Finset.mem_Ico.mp hv_ico; let c := π.symm ⟨v, by omega⟩
    have hcv : (π c).val = v := congrArg Fin.val (π.apply_symm_apply _)
    have hca : c ≠ a := fun h ↦ by rw [h] at hcv; omega
    have hcb : c.val < n - r - 1 := by
      by_contra hge_c; have hge_c' : n - r - 1 ≤ c.val := not_lt.mp hge_c
      rcases eq_or_lt_of_le hge_c' with hnr | hnr
      · rw [(Fin.ext hnr.symm : c = ⟨n - r - 1, by omega⟩)] at hcv; omega
      · rcases eq_or_lt_of_le (show c.val ≤ n - 1 by omega) with hcn | hcn
        · rw [(Fin.ext hcn : c = last)] at hcv; dsimp [last] at hcv; omega
        · exact hv_ne c (by omega) (by omega) hcv
    rcases lt_or_gt_of_ne hca with hlt_ca | hlt_ac
    · exact mem_A1234_iff.mp hπ c a b last hlt_ca (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by dsimp [last]; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hlt_last b hb1 hb2⟩
    · exact mem_A1234_iff.mp hπ a c b last hlt_ac (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by dsimp [last]; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hlt_last b hb1 hb2⟩
  have hformula : ∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → (π t).val + 1 = n - t.val :=
    fun t ht1 ht2 ↦ by
      have := perm_interval_eq_of_lt_last hπ (pivot := a) (last := last) (by omega) (by omega)
        (by dsimp [last]; omega) hlt_last (fun u hu1 hu2 ↦ by have := hval_lt_r u hu1 hu2; omega)
        ht1 ht2
      omega
  refine ⟨hformula, fun t ht1 ht2 ↦ ?_⟩; rw [parkingTable_def]
  rcases eq_or_lt_of_le ht1 with htnr | htnr
  · refine parkingRunLength_eq_one_of_lt (j := ⟨n - r - 1, by omega⟩) (by dsimp; omega) ?_
    have h1 := hformula t ht1 ht2; rw [← htnr] at h1; exact Fin.lt_def.mpr (by omega)
  · refine parkingRunLength_eq_one_of_lt (j := ⟨t.val - 1, by omega⟩) (by dsimp; omega) ?_
    have h1 := hformula t ht1 ht2; have h2 := hformula ⟨t.val - 1, by omega⟩ (by dsimp; omega)
      (by dsimp; omega)
    dsimp only at h2; exact Fin.lt_def.mpr (by omega)

end DescendingBlocks

/-! ### 3. Pattern-avoiding parking counts by length-1 bi-suffix -/

section ParkingCounts

/-- Total number `pk(n) = pk_n(1234, 2134)` of parking functions of length `n` whose parking
permutation avoids `1234` and `2134`. -/
def pk (n : ℕ) : ℕ := pkCount n {PatternPerm.perm1234, PatternPerm.perm2134}

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk`. -/
theorem pk_def (n : ℕ) : pk n = pkCount n {PatternPerm.perm1234, PatternPerm.perm2134} := rfl

/-- Number `pk(n, i)` of `{1234, 2134}`-avoiding parking functions of length `n` whose parking
permutation ends in `i` (1-indexed), or `0` when `n = 0`. -/
def pk1 (n i : ℕ) : ℕ :=
  if hn : 0 < n then ((pkFunctions n {PatternPerm.perm1234, PatternPerm.perm2134}).filter fun α ↦
    if h : IsParkingFunction α then
      (parkingPerm α h ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i else False).card else 0

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk1`. -/
theorem pk1_def (n i : ℕ) : pk1 n i = if hn : 0 < n then
    ((pkFunctions n {PatternPerm.perm1234, PatternPerm.perm2134}).filter fun α ↦
      if h : IsParkingFunction α then
        (parkingPerm α h ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i
      else False).card else 0 := rfl

/-- Number `pk(n, i, r)` of `{1234, 2134}`-avoiding parking functions of length `n` whose parking
permutation has length-1 bi-suffix `(i, r)` (`π_n = i`, `p_n = r`), or `0` when `n = 0`. -/
def pk2 (n i r : ℕ) : ℕ :=
  if hn : 0 < n then ((pkFunctions n {PatternPerm.perm1234, PatternPerm.perm2134}).filter fun α ↦
    if h : IsParkingFunction α then biSuffix1 hn (parkingPerm α h) = (i, r) else False).card else 0

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk2`. -/
theorem pk2_def (n i r : ℕ) : pk2 n i r = if hn : 0 < n then
    ((pkFunctions n {PatternPerm.perm1234, PatternPerm.perm2134}).filter fun α ↦
      if h : IsParkingFunction α then biSuffix1 hn (parkingPerm α h) = (i, r)
      else False).card else 0 := rfl

private lemma card_filter_pkFunctions_eq_sum {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] :
    ((pkFunctions n {PatternPerm.perm1234, PatternPerm.perm2134}).filter fun α ↦
        if h : IsParkingFunction α then P (parkingPerm α h) else False).card =
      ∑ π ∈ (A1234 n).filter P, ∏ j : Fin n, parkingTable π j := by
  classical
  let S := (pkFunctions n {PatternPerm.perm1234, PatternPerm.perm2134}).filter fun α ↦
    if h : IsParkingFunction α then P (parkingPerm α h) else False
  have hbi : S = ((A1234 n).filter P).biUnion fun π ↦
      Finset.univ.filter fun α : Fin n → Fin n ↦ parkPerm? α = some π := by
    ext α; simp only [S, Finset.mem_filter, mem_pkFunctions_iff_parkPerm?, Finset.mem_biUnion,
      Finset.mem_univ, true_and, A1234_def]
    refine ⟨fun ⟨⟨π, hπ, hout⟩, hc⟩ ↦ ?_, fun ⟨π, ⟨hπ, hP⟩, hout⟩ ↦ ?_⟩
    · have hx := (parkPerm?_isSome_iff α).mp (by simp [hout])
      rw [dite_eq_left hx,
        Option.some.inj ((parkPerm?_eq_some_parkingPerm hx).symm.trans hout)] at hc
      exact ⟨π, ⟨hπ, hc⟩, hout⟩
    · have hx := (parkPerm?_isSome_iff α).mp (by simp [hout])
      exact ⟨⟨π, hπ, hout⟩, by rw [dite_eq_left hx, Option.some.inj
        ((parkPerm?_eq_some_parkingPerm hx).symm.trans hout)]; exact hP⟩
  change S.card = _; rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun π _ ↦ card_filter_parkPerm?_eq_some π
  · intro π₁ _ π₂ _ hne; exact Finset.disjoint_left.mpr fun α h₁ h₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))

/-- Outcome-fiber sum formula for `pk1`:
`pk1 n i = ∑ π ∈ A1234Last n i, ∏ j : Fin n, parkingTable π j`. -/
theorem pk1_eq_sum_avPerm (n i : ℕ) :
    pk1 n i = ∑ π ∈ A1234Last n i, ∏ j : Fin n, parkingTable π j := by
  rw [pk1_def]; split_ifs with hn
  · rw [card_filter_pkFunctions_eq_sum (fun π ↦ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i)]
    congr 1; ext π; simp [A1234Last_def, hn]
  · rw [show A1234Last n i = ∅ from by ext π; simp [mem_A1234Last, hn], Finset.sum_empty]

/-- Outcome-fiber sum formula for `pk2`:
`pk2 n i r = ∑ π ∈ (A1234 n).filter (fun π ↦ biSuffix1 hn π = (i, r)), ∏ j, parkingTable π j`. -/
theorem pk2_eq_sum_avPerm {n : ℕ} (hn : 0 < n) (i r : ℕ) : pk2 n i r =
    ∑ π ∈ (A1234 n).filter fun π ↦ biSuffix1 hn π = (i, r), ∏ j : Fin n, parkingTable π j := by
  rw [pk2_def, dite_eq_left hn, card_filter_pkFunctions_eq_sum (fun π ↦ biSuffix1 hn π = (i, r))]

/-- Outcome-fiber sum formula for `pk2` filtered directly from `A1234Last n i`. -/
theorem pk2_eq_sum_A1234Last {n : ℕ} (hn : 0 < n) (i r : ℕ) : pk2 n i r =
    ∑ π ∈ (A1234Last n i).filter fun π ↦
      parkingTable π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = r, ∏ j : Fin n, parkingTable π j := by
  rw [pk2_eq_sum_avPerm hn]; congr 1; ext π
  simp only [Finset.mem_filter, mem_A1234Last, biSuffix1_def, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hn, h1, h2⟩, h3⟩, fun ⟨⟨_, h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Length-1 bi-suffix decomposition of `pk1`: for `1 ≤ i ≤ n`,
`pk1 n i = ∑ r ∈ Finset.Icc 1 i, pk2 n i r`. -/
theorem pk1_eq_sum_pk2 {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    pk1 n i = ∑ r ∈ Finset.Icc 1 i, pk2 n i r := by
  have hn : 0 < n := lt_of_lt_of_le hi hin; rw [pk1_eq_sum_avPerm]
  have hmap : ∀ π ∈ A1234Last n i,
      parkingTable π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ Finset.Icc 1 i := fun π hπ ↦ by
    obtain ⟨_, _, hlast⟩ := mem_A1234Last.mp hπ
    have hb := biSuffix1_bounds hn π; rw [biSuffix1_def] at hb; simp only [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  exact Finset.sum_congr rfl fun r _ ↦ (pk2_eq_sum_A1234Last hn i r).symm

/-- Total parking count decomposition by final entry: `pk(n) = ∑ i ∈ Icc 1 n, pk(n, i)` for
`1 ≤ n`. -/
theorem pk_eq_sum_pk1 {n : ℕ} (hn : 1 ≤ n) : pk n = ∑ i ∈ Finset.Icc 1 n, pk1 n i := by
  rw [pk_def, pkCount_eq_sum_prod_parkingTable, ← A1234_def, A1234_eq_biUnion_A1234Last hn,
    Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun π h₁ h₂ ↦
      hne ((mem_A1234Last.mp h₁).2.2.symm.trans (mem_A1234Last.mp h₂).2.2))]
  exact Finset.sum_congr rfl fun i _ ↦ (pk1_eq_sum_avPerm n i).symm

/-- Base case `pk(0) = 1`. -/
@[simp, grind =]
theorem pk_zero : pk 0 = 1 := pkCount_zero _

/-- When `r < n`, no `{1234, 2134}`-avoiding permutation ending in `n` has `p_n = r`, so
`pk(n, n, r) = 0`. -/
theorem pk2_self_eq_zero_of_lt {n r : ℕ} (hrn : r < n) : pk2 n n r = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hrn; rw [pk2_eq_sum_A1234Last hn]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  obtain ⟨_, _, hlast⟩ := mem_A1234Last.mp (Finset.mem_filter.mp hπ).1
  have hpt : parkingTable π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = n := by
    rw [parkingTable_def]
    have hle := parkingRunLength_eq_succ_of_forall_le (w := π)
      (i := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) fun j _ ↦
        Fin.le_iff_val_le_val.mpr (by have := (π j).isLt; omega)
    dsimp at hle; omega
  have h2 := (Finset.mem_filter.mp hπ).2; omega

/-- For `1 ≤ n`, `pk(n, n) = pk(n, n, n)`. -/
theorem pk1_last_eq_pk2_self {n : ℕ} (hn : 1 ≤ n) : pk1 n n = pk2 n n n := by
  rw [pk1_eq_sum_pk2 hn le_rfl, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_zero (fun r hr ↦
      pk2_self_eq_zero_of_lt (Finset.mem_Ico.mp hr).2), zero_add]

end ParkingCounts

end Papers.arxiv_2609_28650
