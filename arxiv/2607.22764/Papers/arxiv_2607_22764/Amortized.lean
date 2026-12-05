module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell A. Brown, "A Comparison of Two
   Dynamic k-d Trees", arXiv:2607.22764, https://arxiv.org/abs/2607.22764. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22764.Deletion
public import Papers.arxiv_2607_22764.Insertion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Amortized Rebuild Work Analysis and Non-Degenerate 3D Witnesses

This module proves the amortized node-harvest and AVL-index-update work bounds underlying
the Overmars–van Leeuwen logarithmic method described in Sections 2.1 and 2.2 of
Russell A. Brown, *A Comparison of Two Dynamic k-d Trees* (`arXiv:2607.22764`), together with
unconditional non-degenerate 3D (`k = 3`) joint-hypothesis witnesses exercising every
algorithmic branch.

## Main definitions

- `deletionCredit`, `slotPotential`, `LogKdTree.potential`: two-part Overmars–van Leeuwen
  potential function charging upward slot-index movement (`4 * (K - j) * |T_j|`) and
  below-half-full deletion deficit (`11 * (2^(j - 1) - |T_j|)`).
- `LogKdTree.insertUnimprovedWork`, `LogKdTree.deleteWork`: exact count of `k`-d nodes
  harvested/rebuilt and traversed to update AVL `k`-d index pointers
  (`main.tex:154, 180, 192, 194`).
- `LogKdOp`, `LogKdTree.runOps`, `LogKdTree.runWork`: mixed operation sequences.

## Main results

- `LogKdTree.insertUnimproved_amortized_work`: each unimproved insertion pays at most
  `4 * K + 1` amortized rebuild/index-update work when `T.firstEmpty ≤ K`.
- `LogKdTree.delete_amortized_work`: each efficient deletion pays at most `11` amortized
  rebuild/index-update work across all Cases 1, 2a, 2b, 3, and 4.
- `LogKdTree.runWork_amortized_le`: telescoping sequence bound from `LogKdTree.empty`.
- `nonvacuity_3d_multimap_and_operations`, `insertTarget_case_i_sub_one_witness`: unconditional
  non-degenerate intended-domain witnesses in 3D.
-/

public section

namespace Papers.arxiv_2607_22764

open Cslib.DataStructure

section PotentialFunction

/-- Deletion deficit credit for slot `j` of size `s`: `0` when `j = 0`, `s = 0`, or `s ≥ 2^(j-1)`,
and `2^(j - 1) - s` when `0 < s < 2^(j - 1)`. -/
def deletionCredit (j s : ℕ) : ℕ :=
  if j = 0 ∨ s = 0 then 0 else 2 ^ (j - 1) - s

@[simp]
theorem deletionCredit_zero_slot (s : ℕ) : deletionCredit 0 s = 0 := by
  simp [deletionCredit]

@[simp]
theorem deletionCredit_zero_size (j : ℕ) : deletionCredit j 0 = 0 := by
  simp [deletionCredit]

theorem deletionCredit_of_halfFull {j s : ℕ} (h : HalfFull j s) :
    deletionCredit j s = 0 := by
  unfold deletionCredit
  split_ifs with h0
  · rfl
  · push Not at h0
    rw [halfFull_of_ne_zero_iff h0.1] at h
    omega

theorem deletionCredit_sub_one_le (j s : ℕ) :
    deletionCredit j (s - 1) ≤ deletionCredit j s + 1 := by
  unfold deletionCredit
  by_cases h1 : j = 0 ∨ s - 1 = 0
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j = 0 ∨ s = 0
    · exfalso
      push Not at h1
      rcases h2 with rfl | rfl
      · exact h1.1 rfl
      · exact h1.2 rfl
    · simp only [h2, ↓reduceIte]; omega

theorem deletionCredit_at_threshold {i : ℕ} (hi : 2 ≤ i) :
    deletionCredit i (2 ^ (i - 2) + 1) = 2 ^ (i - 2) - 1 := by
  unfold deletionCredit
  have hne : ¬ (i = 0 ∨ 2 ^ (i - 2) + 1 = 0) := by
    intro h
    rcases h with h | h
    · omega
    · exact Nat.succ_ne_zero _ h
  simp only [hne, ↓reduceIte]
  have hpow : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h1 : m + 2 - 1 = m + 1 := by omega
    have h2 : m + 2 - 2 = m := by omega
    rw [h1, h2, pow_succ, mul_comm]
  omega

/-- Per-slot potential combining upward slot-index weight `4 * (K - j) * s` and deletion credit
`11 * deletionCredit j s`. -/
def slotPotential (K j s : ℕ) : ℕ :=
  4 * (K - j) * s + 11 * deletionCredit j s

@[simp]
theorem slotPotential_zero_size (K j : ℕ) : slotPotential K j 0 = 0 := by
  simp [slotPotential]

theorem slotPotential_of_halfFull {K j s : ℕ} (h : HalfFull j s) :
    slotPotential K j s = 4 * (K - j) * s := by
  simp [slotPotential, deletionCredit_of_halfFull h]

end PotentialFunction

section AmortizedAnalysis

variable {k : ℕ} [NeZero k] {α β : Type*} [LinearOrder α] [DecidableEq β]

namespace LogKdTree

/-- Total potential of `T` over slots `0, ..., K`. -/
def potential (K : ℕ) (T : LogKdTree k α β) : ℕ :=
  ∑ j ∈ Finset.range (K + 1), slotPotential K j (T.treeSize j)

omit [NeZero k] [LinearOrder α] [DecidableEq β] in
@[simp]
theorem potential_empty (K : ℕ) :
    (empty (k := k) (α := α) (β := β)).potential K = 0 := by
  simp [potential]

/-- Rebuild and AVL-index-update work of `insertUnimproved`: `0` if `x` is already present,
otherwise `s + 1` (number of harvested nodes plus the newly inserted node, `main.tex:154`). -/
def insertUnimprovedWork (T : LogKdTree k α β) (x : Lex (Fin k → α)) : ℕ :=
  match T.kdIndex x with
  | some _ => 0
  | none => T.sumSizes T.firstEmpty + 1

/-- Rebuild and AVL-index-update work of `delete`: `0` when no cross-tree rebuild or swap
occurs (absent key, nonempty remaining `TreeSet`, `i < 2`, or Case 1); `|T_{i-1}| + |T_i'|`
in Case 2; `|T_{i-2}| + |T_i'|` in Case 3; and `|T_i'|` (AVL index updates along `T_i`'s
doubly linked list, `main.tex:194`) in Case 4. -/
def deleteWork (T : LogKdTree k α β) (x : Lex (Fin k → α)) (v : β) : ℕ :=
  match T.kdIndex x with
  | none => 0
  | some i =>
      if ((T.values x).erase v).Nonempty then 0
      else if i < 2 then 0
      else if T.treeSize i - 1 > 2 ^ (i - 2) then 0
      else if T.treeSize (i - 1) ≠ 0 then T.treeSize (i - 1) + (T.treeSize i - 1)
      else if T.treeSize (i - 2) ≠ 0 then T.treeSize (i - 2) + (T.treeSize i - 1)
      else T.treeSize i - 1

private theorem sum_range_split_le {f : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range (n + 1), f j =
      (∑ j ∈ Finset.range (m + 1), f j) +
        ∑ j ∈ (Finset.range (n + 1)).filter (m < ·), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (· ≤ m)]
  congr 1
  · apply Finset.sum_congr
    · ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro _ _; rfl
  · apply Finset.sum_congr
    · ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro _ _; rfl

/-- Amortized rebuild/index-update work bound for unimproved insertion: whenever `T` is valid
and `T.firstEmpty ≤ K`,
`insertUnimprovedWork T x + potential K (T.insertUnimproved x v) ≤ 4 * K + 1 + potential K T`. -/
theorem insertUnimproved_amortized_work {T : LogKdTree k α β} (hT : T.Valid) {K : ℕ}
    (hK : T.firstEmpty ≤ K) (x : Lex (Fin k → α)) (v : β) :
    T.insertUnimprovedWork x + (T.insertUnimproved x v).potential K ≤
      4 * K + 1 + T.potential K := by
  unfold insertUnimprovedWork
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    have hpot : (T.insertUnimproved x v).potential K = T.potential K := by
      unfold potential
      apply Finset.sum_congr rfl
      intro j _
      rw [treeSize_insertUnimproved_of_mem hx v j]
    rw [hpot]
    omega
  | none =>
    dsimp only
    set i := T.firstEmpty
    set s := T.sumSizes i
    set r := insertTarget i s
    set T' := T.insertUnimproved x v
    have hsEq : s = ∑ j ∈ Finset.range i, T.treeSize j := sumSizes_eq T i
    have hHalf : HalfFull r (s + 1) := by
      rw [show r = insertTarget i (∑ j ∈ Finset.range i, T.treeSize j) by rw [← hsEq], hsEq]
      exact insertTarget_halfFull (f := T.treeSize)
        (fun j hj ↦ treeSize_pos_of_lt_firstEmpty hj)
        (fun j _ ↦ hT.sizeInv j)
    have hSize' : ∀ j, T'.treeSize j =
        if j = r then s + 1 else if j < i then 0 else T.treeSize j :=
      fun j ↦ treeSize_insertUnimproved_of_none hT hx v j
    have hr_le : r ≤ i := by
      by_cases hi0 : i = 0
      · have : r = 0 := by rw [show r = insertTarget 0 s by rw [← hi0]]; exact insertTarget_zero s
        omega
      · by_cases hle : s + 1 ≤ 2 ^ (i - 1)
        · have : r = i - 1 := insertTarget_of_le hi0 hle
          omega
        · have : r = i := insertTarget_of_gt hi0 hle
          omega
    have hEqTail :
        ∑ j ∈ (Finset.range (K + 1)).filter (i < ·), slotPotential K j (T'.treeSize j) =
          ∑ j ∈ (Finset.range (K + 1)).filter (i < ·), slotPotential K j (T.treeSize j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      have hjr : j ≠ r := by omega
      have hji : ¬ (j < i) := by omega
      simp only [hSize' j, hjr, hji, ↓reduceIte]
    have hNewHead :
        ∑ j ∈ Finset.range (i + 1), slotPotential K j (T'.treeSize j) =
          4 * (K - r) * (s + 1) := by
      rw [Finset.sum_eq_single r]
      · simp only [hSize' r, ↓reduceIte, slotPotential_of_halfFull hHalf]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        simp only [hSize' j, hne, ↓reduceIte]
        by_cases hji : j < i
        · simp only [hji, ↓reduceIte, slotPotential_zero_size]
        · have heq : j = i := by omega
          rw [heq]
          simp only [lt_irrefl, ↓reduceIte]
          rw [show T.treeSize i = 0 from treeSize_firstEmpty T, slotPotential_zero_size]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hOldHead :
        ∑ j ∈ Finset.range i, 4 * (K - j) * T.treeSize j ≤
          ∑ j ∈ Finset.range (i + 1), slotPotential K j (T.treeSize j) := by
      rw [Finset.sum_range_succ]
      have hle : ∑ j ∈ Finset.range i, 4 * (K - j) * T.treeSize j ≤
          ∑ j ∈ Finset.range i, slotPotential K j (T.treeSize j) := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.le_add_right _ _
      omega
    have hKey : (s + 1) + 4 * (K - r) * (s + 1) ≤
        4 * K + 1 + ∑ j ∈ Finset.range i, 4 * (K - j) * T.treeSize j := by
      by_cases hi0 : i = 0
      · have hr0 : r = 0 := by
          rw [show r = insertTarget 0 s by rw [← hi0]]
          exact insertTarget_zero s
        have hs0 : s = 0 := by rw [hsEq, hi0]; simp
        rw [hr0, hs0, hi0]
        simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty]
        omega
      · by_cases hle : s + 1 ≤ 2 ^ (i - 1)
        · have hrEq : r = i - 1 := insertTarget_of_le hi0 hle
          have hi4 : 4 ≤ i := by
            by_contra hlt
            have heq := insertTarget_eq_self_of_lt_four (f := T.treeSize) (Nat.lt_of_not_ge hlt)
              (fun j hj ↦ treeSize_pos_of_lt_firstEmpty hj) (fun j _ ↦ hT.sizeInv j)
            rw [← hsEq] at heq
            change r = i at heq
            omega
          set A := ∑ j ∈ Finset.range (i - 1), T.treeSize j
          have hsSplit : s = A + T.treeSize (i - 1) := by
            have hiSucc : i = (i - 1) + 1 := by omega
            rw [hsEq]
            conv_lhs => rw [hiSucc]
            rw [Finset.sum_range_succ]
          have hAlo : 2 ^ (i - 3) + (i - 1) ≤ A + 1 := by
            have h := sum_sizes_add_one_ge (f := T.treeSize) (i := i - 1) (by omega)
              (fun j hj ↦ treeSize_pos_of_lt_firstEmpty (by omega))
              (fun j _ ↦ hT.sizeInv j)
            have hsub : i - 1 - 2 = i - 3 := by omega
            rwa [hsub] at h
          have hpow4 : 2 ^ (i - 1) = 4 * 2 ^ (i - 3) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi4
            rw [hm]
            have h1 : m + 4 - 1 = (m + 1) + 2 := by omega
            have h2 : m + 4 - 3 = m + 1 := by omega
            rw [h1, h2]; ring
          have hsLe4A : s + 1 ≤ 4 * A := by omega
          have hSumSplit :
              ∑ j ∈ Finset.range i, 4 * (K - j) * T.treeSize j =
                (∑ j ∈ Finset.range (i - 1), 4 * (K - j) * T.treeSize j) +
                  4 * (K - (i - 1)) * T.treeSize (i - 1) := by
            have hiSucc : i = (i - 1) + 1 := by omega
            conv_lhs => rw [hiSucc]
            rw [Finset.sum_range_succ]
          have hSumA : 4 * (K - (i - 1) + 1) * A ≤
              ∑ j ∈ Finset.range (i - 1), 4 * (K - j) * T.treeSize j := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_range] at hj
            have hKj : K - (i - 1) + 1 ≤ K - j := by omega
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hKj)
          rw [hrEq, hSumSplit]
          have hExpand1 : 4 * (K - (i - 1)) * (s + 1) =
              4 * (K - (i - 1)) * A + 4 * (K - (i - 1)) * T.treeSize (i - 1) +
                4 * (K - (i - 1)) := by rw [hsSplit]; ring
          have hExpand2 : 4 * (K - (i - 1) + 1) * A = 4 * (K - (i - 1)) * A + 4 * A := by ring
          have hKbound : 4 * (K - (i - 1)) ≤ 4 * K := Nat.mul_le_mul_left 4 (Nat.sub_le K _)
          omega
        · have hrEq : r = i := insertTarget_of_gt hi0 hle
          have hSumI : 4 * (K - i + 1) * s ≤
              ∑ j ∈ Finset.range i, 4 * (K - j) * T.treeSize j := by
            rw [hsEq, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_range] at hj
            have hKj : K - i + 1 ≤ K - j := by omega
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hKj)
          rw [hrEq]
          have hExpand1 : 4 * (K - i) * (s + 1) = 4 * (K - i) * s + 4 * (K - i) := by ring
          have hExpand2 : 4 * (K - i + 1) * s = 4 * (K - i) * s + 4 * s := by ring
          have hKbound : 4 * (K - i) ≤ 4 * K := Nat.mul_le_mul_left 4 (Nat.sub_le K _)
          omega
    unfold potential
    rw [sum_range_split_le hK, sum_range_split_le hK, hNewHead, hEqTail]
    omega

private theorem sum_range_update_one {f g : ℕ → ℕ} {K a : ℕ} (ha : a ≤ K)
    (heq : ∀ j, j ≠ a → f j = g j) :
    (∑ j ∈ Finset.range (K + 1), f j) + g a =
      (∑ j ∈ Finset.range (K + 1), g j) + f a := by
  have haMem : a ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ haMem, ← Finset.add_sum_erase _ _ haMem]
  have hRest : ∑ j ∈ (Finset.range (K + 1)).erase a, f j =
      ∑ j ∈ (Finset.range (K + 1)).erase a, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact heq j (Finset.mem_erase.mp hj).1
  rw [hRest]
  omega

private theorem sum_range_update_two {f g : ℕ → ℕ} {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K)
    (hab : a ≠ b) (heq : ∀ j, j ≠ a → j ≠ b → f j = g j) :
    (∑ j ∈ Finset.range (K + 1), f j) + (g a + g b) =
      (∑ j ∈ Finset.range (K + 1), g j) + (f a + f b) := by
  have haMem : a ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hbMem : b ∈ (Finset.range (K + 1)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ haMem, ← Finset.add_sum_erase _ _ hbMem]
  rw [← Finset.add_sum_erase _ _ haMem, ← Finset.add_sum_erase _ _ hbMem]
  have hRest : ∑ j ∈ ((Finset.range (K + 1)).erase a).erase b, f j =
      ∑ j ∈ ((Finset.range (K + 1)).erase a).erase b, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hjb, hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hja, _⟩ := Finset.mem_erase.mp hj'
    exact heq j hja hjb
  rw [hRest]
  omega

private theorem sum_range_update_three {f g : ℕ → ℕ} {K a b c : ℕ}
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heq : ∀ j, j ≠ a → j ≠ b → j ≠ c → f j = g j) :
    (∑ j ∈ Finset.range (K + 1), f j) + (g a + g b + g c) =
      (∑ j ∈ Finset.range (K + 1), g j) + (f a + f b + f c) := by
  have haMem : a ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hbMem : b ∈ (Finset.range (K + 1)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr (by omega)⟩
  have hcMem : c ∈ ((Finset.range (K + 1)).erase a).erase b :=
    Finset.mem_erase.mpr
      ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_range.mpr (by omega)⟩⟩
  rw [← Finset.add_sum_erase _ _ haMem, ← Finset.add_sum_erase _ _ hbMem,
    ← Finset.add_sum_erase _ _ hcMem]
  rw [← Finset.add_sum_erase _ _ haMem, ← Finset.add_sum_erase _ _ hbMem,
    ← Finset.add_sum_erase _ _ hcMem]
  have hRest : ∑ j ∈ (((Finset.range (K + 1)).erase a).erase b).erase c, f j =
      ∑ j ∈ (((Finset.range (K + 1)).erase a).erase b).erase c, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hjc, hj1⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjb, hj2⟩ := Finset.mem_erase.mp hj1
    obtain ⟨hja, _⟩ := Finset.mem_erase.mp hj2
    exact heq j hja hjb hjc
  rw [hRest]
  omega

/-- Amortized rebuild/index-update work bound for efficient deletion: across all Cases 1, 2a,
2b, 3, and 4 and every `RebalanceMode`, whenever `T` is valid and the deleted tuple's index
satisfies `i ≤ K`,
`deleteWork T x v + potential K (T.delete mode x v) ≤ 11 + potential K T`. -/
theorem delete_amortized_work {T : LogKdTree k α β} (hT : T.Valid) {K : ℕ}
    (mode : RebalanceMode) (x : Lex (Fin k → α)) (v : β)
    (hK : ∀ i, T.kdIndex x = some i → i ≤ K) :
    T.deleteWork x v + (T.delete mode x v).potential K ≤ 11 + T.potential K := by
  unfold deleteWork
  cases hx : T.kdIndex x with
  | none =>
    dsimp only
    have hpot : (T.delete mode x v).potential K = T.potential K := by
      unfold potential
      apply Finset.sum_congr rfl
      intro j _
      rw [treeSize_delete_of_none mode hx v j]
    rw [hpot]
    omega
  | some i =>
    dsimp only
    have hiK : i ≤ K := hK i hx
    split_ifs with hne hi2 hcase1 hcase2 hcase3
    · have hpot : (T.delete mode x v).potential K = T.potential K := by
        unfold potential
        apply Finset.sum_congr rfl
        intro j _
        rw [treeSize_delete_of_nonempty_erase mode hx hne j]
      rw [hpot]
      omega
    · -- `i < 2`: single slot `i` decreases by 1
      have hSize' := fun j ↦ treeSize_delete_case1 hT mode hx hne (Or.inl hi2) j
      have hSum := sum_range_update_one
        (f := fun j ↦ slotPotential K j ((T.delete mode x v).treeSize j))
        (g := fun j ↦ slotPotential K j (T.treeSize j)) hiK
        (fun j hj ↦ by simp only [hSize' j, hj, ↓reduceIte])
      have hLocal : slotPotential K i ((T.delete mode x v).treeSize i) ≤
          11 + slotPotential K i (T.treeSize i) := by
        simp only [hSize' i, ↓reduceIte]
        unfold slotPotential
        have hdc := deletionCredit_sub_one_le i (T.treeSize i)
        have hmul : 4 * (K - i) * (T.treeSize i - 1) ≤ 4 * (K - i) * T.treeSize i :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      unfold potential
      omega
    · -- Case 1: `|T_i'| > 2^(i - 2)`, single slot `i` decreases by 1
      have hSize' := fun j ↦ treeSize_delete_case1 hT mode hx hne (Or.inr hcase1) j
      have hSum := sum_range_update_one
        (f := fun j ↦ slotPotential K j ((T.delete mode x v).treeSize j))
        (g := fun j ↦ slotPotential K j (T.treeSize j)) hiK
        (fun j hj ↦ by simp only [hSize' j, hj, ↓reduceIte])
      have hLocal : slotPotential K i ((T.delete mode x v).treeSize i) ≤
          11 + slotPotential K i (T.treeSize i) := by
        simp only [hSize' i, ↓reduceIte]
        unfold slotPotential
        have hdc := deletionCredit_sub_one_le i (T.treeSize i)
        have hmul : 4 * (K - i) * (T.treeSize i - 1) ≤ 4 * (K - i) * T.treeSize i :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      unfold potential
      omega
    · -- Case 2 (`|T_i'| = 2^(i - 2)` and `|T_{i-1}| ≠ 0`)
      have hge2 : 2 ≤ i := Nat.le_of_not_lt hi2
      have hTiPos : 0 < T.treeSize i := by
        rw [treeSize_eq_numNodes, ← card_kdElements (hT.kdOrdered i)]
        exact Finset.card_pos.mpr ⟨x, (hT.indexSound x i).mp hx⟩
      set m := 2 ^ (i - 2)
      have hmEq : T.treeSize i - 1 = m :=
        delete_case1_eq_pow_sub_two hge2 hTiPos (hT.sizeInv i) hcase1
      have hTiEq : T.treeSize i = m + 1 := by omega
      have hdcI : deletionCredit i (T.treeSize i) = m - 1 := by
        rw [hTiEq]; exact deletionCredit_at_threshold hge2
      have hmPos : 1 ≤ m := Nat.one_le_two_pow
      have hKsub : K - (i - 1) = (K - i) + 1 := by omega
      by_cases hle1 : T.treeSize (i - 1) ≤ m
      · -- Subcase 2a: rebuild into `i - 1`
        have hHF := (delete_case2a_eq_T1less1 hge2 rfl (Nat.pos_of_ne_zero hcase2) hle1).2
        have hSize' := fun j ↦ treeSize_delete_case2a hT mode hx hne hge2 hcase1 hcase2 hle1 j
        have hSum := sum_range_update_two
          (f := fun j ↦ slotPotential K j ((T.delete mode x v).treeSize j))
          (g := fun j ↦ slotPotential K j (T.treeSize j))
          (a := i - 1) (b := i) (by omega) hiK (by omega)
          (fun j h1 h2 ↦ by simp only [hSize' j, h1, h2, ↓reduceIte])
        have hNew1 : slotPotential K (i - 1) ((T.delete mode x v).treeSize (i - 1)) =
            4 * (K - (i - 1)) * (T.treeSize (i - 1) + m) := by
          rw [hSize' (i - 1)]
          simp only [↓reduceIte, hmEq]
          exact slotPotential_of_halfFull hHF
        have hNewI : slotPotential K i ((T.delete mode x v).treeSize i) = 0 := by
          have hne' : i ≠ i - 1 := by omega
          simp only [hSize' i, hne', ↓reduceIte, slotPotential_zero_size]
        have hOld1 : 4 * (K - (i - 1)) * T.treeSize (i - 1) ≤
            slotPotential K (i - 1) (T.treeSize (i - 1)) := Nat.le_add_right _ _
        have hOldI : slotPotential K i (T.treeSize i) =
            4 * (K - i) * (m + 1) + 11 * (m - 1) := by
          rw [slotPotential, hdcI, hTiEq]
        have hArith :
            (T.treeSize (i - 1) + (T.treeSize i - 1)) +
              4 * (K - (i - 1)) * (T.treeSize (i - 1) + m) ≤
            11 + 4 * (K - (i - 1)) * T.treeSize (i - 1) +
              (4 * (K - i) * (m + 1) + 11 * (m - 1)) := by
          rw [hmEq, hKsub]
          have hE1 : 4 * (K - i + 1) * (T.treeSize (i - 1) + m) =
              4 * (K - i + 1) * T.treeSize (i - 1) + 4 * (K - i) * m + 4 * m := by ring
          have hE2 : 4 * (K - i) * (m + 1) = 4 * (K - i) * m + 4 * (K - i) := by ring
          omega
        unfold potential
        omega
      · -- Subcase 2b: rebuild into `i`
        have hgt1 : m < T.treeSize (i - 1) := Nat.lt_of_not_ge hle1
        have hCase2b := delete_case2b_eq_T1greater hge2 rfl (hT.sizeInv (i - 1)) hgt1
        have hSize' := fun j ↦ treeSize_delete_case2b hT mode hx hne hge2 hcase1 hcase2 hle1 j
        have hSum := sum_range_update_two
          (f := fun j ↦ slotPotential K j ((T.delete mode x v).treeSize j))
          (g := fun j ↦ slotPotential K j (T.treeSize j))
          (a := i - 1) (b := i) (by omega) hiK (by omega)
          (fun j h1 h2 ↦ by simp only [hSize' j, h2, h1, ↓reduceIte])
        have hNew1 : slotPotential K (i - 1) ((T.delete mode x v).treeSize (i - 1)) = 0 := by
          have hne' : i - 1 ≠ i := by omega
          simp only [hSize' (i - 1), hne', ↓reduceIte, slotPotential_zero_size]
        have hNewI : slotPotential K i ((T.delete mode x v).treeSize i) =
            4 * (K - i) * (T.treeSize (i - 1) + m) := by
          rw [hSize' i]
          simp only [↓reduceIte, hmEq]
          exact slotPotential_of_halfFull hCase2b.2.2
        have hOld1 : 4 * (K - (i - 1)) * T.treeSize (i - 1) ≤
            slotPotential K (i - 1) (T.treeSize (i - 1)) := Nat.le_add_right _ _
        have hOldI : slotPotential K i (T.treeSize i) =
            4 * (K - i) * (m + 1) + 11 * (m - 1) := by
          rw [slotPotential, hdcI, hTiEq]
        have hLe3m : T.treeSize (i - 1) + m ≤ 3 * m := hCase2b.2.1
        have hArith :
            (T.treeSize (i - 1) + (T.treeSize i - 1)) +
              4 * (K - i) * (T.treeSize (i - 1) + m) ≤
            11 + 4 * (K - (i - 1)) * T.treeSize (i - 1) +
              (4 * (K - i) * (m + 1) + 11 * (m - 1)) := by
          rw [hmEq, hKsub]
          have hE1 : 4 * (K - i) * (T.treeSize (i - 1) + m) =
              4 * (K - i) * T.treeSize (i - 1) + 4 * (K - i) * m := by ring
          have hE2 : 4 * (K - i + 1) * T.treeSize (i - 1) =
              4 * (K - i) * T.treeSize (i - 1) + 4 * T.treeSize (i - 1) := by ring
          have hE3 : 4 * (K - i) * (m + 1) = 4 * (K - i) * m + 4 * (K - i) := by ring
          omega
        unfold potential
        omega
    · -- Case 3 (`|T_i'| = 2^(i - 2)`, `|T_{i-1}| = 0`, `|T_{i-2}| ≠ 0`)
      have hge2 : 2 ≤ i := Nat.le_of_not_lt hi2
      have hTiPos : 0 < T.treeSize i := by
        rw [treeSize_eq_numNodes, ← card_kdElements (hT.kdOrdered i)]
        exact Finset.card_pos.mpr ⟨x, (hT.indexSound x i).mp hx⟩
      set m := 2 ^ (i - 2)
      have hmEq : T.treeSize i - 1 = m :=
        delete_case1_eq_pow_sub_two hge2 hTiPos (hT.sizeInv i) hcase1
      have hTiEq : T.treeSize i = m + 1 := by omega
      have hdcI : deletionCredit i (T.treeSize i) = m - 1 := by
        rw [hTiEq]; exact deletionCredit_at_threshold hge2
      have h1z : T.treeSize (i - 1) = 0 := not_not.mp hcase2
      have hHF :=
        (delete_case3_eq_T2less1 hge2 rfl (Nat.pos_of_ne_zero hcase3) (hT.sizeInv (i - 2))).2
      have hLe2m : T.treeSize (i - 2) + m ≤ 2 * m :=
        delete_case3_eq_T2less2 rfl (hT.sizeInv (i - 2))
      have hSize' := fun j ↦ treeSize_delete_case3 hT mode hx hne hge2 hcase1 h1z hcase3 j
      have hSum := sum_range_update_three
        (f := fun j ↦ slotPotential K j ((T.delete mode x v).treeSize j))
        (g := fun j ↦ slotPotential K j (T.treeSize j))
        (a := i - 2) (b := i - 1) (c := i) (by omega) (by omega) hiK
        (by omega) (by omega) (by omega)
        (fun j h2 h1 h0 ↦ by simp only [hSize' j, h1, h2, h0, ↓reduceIte])
      have hNew2 : slotPotential K (i - 2) ((T.delete mode x v).treeSize (i - 2)) = 0 := by
        have hne' : i - 2 ≠ i - 1 := by omega
        simp only [hSize' (i - 2), hne', ↓reduceIte, slotPotential_zero_size]
      have hNew1 : slotPotential K (i - 1) ((T.delete mode x v).treeSize (i - 1)) =
          4 * (K - (i - 1)) * (T.treeSize (i - 2) + m) := by
        rw [hSize' (i - 1)]
        simp only [↓reduceIte, hmEq]
        exact slotPotential_of_halfFull hHF
      have hNewI : slotPotential K i ((T.delete mode x v).treeSize i) = 0 := by
        have hne1 : i ≠ i - 1 := by omega
        have hne2 : i ≠ i - 2 := by omega
        simp only [hSize' i, hne1, hne2, ↓reduceIte, slotPotential_zero_size]
      have hOld2 : 4 * (K - (i - 2)) * T.treeSize (i - 2) ≤
          slotPotential K (i - 2) (T.treeSize (i - 2)) := Nat.le_add_right _ _
      have hOld1 : slotPotential K (i - 1) (T.treeSize (i - 1)) = 0 := by
        rw [h1z, slotPotential_zero_size]
      have hOldI : slotPotential K i (T.treeSize i) =
          4 * (K - i) * (m + 1) + 11 * (m - 1) := by
        rw [slotPotential, hdcI, hTiEq]
      have hmPos : 1 ≤ m := Nat.one_le_two_pow
      have hKsub1 : K - (i - 1) = (K - i) + 1 := by omega
      have hKsub2 : K - (i - 2) = (K - i) + 2 := by omega
      have hArith :
          (T.treeSize (i - 2) + (T.treeSize i - 1)) +
            4 * (K - (i - 1)) * (T.treeSize (i - 2) + m) ≤
          11 + 4 * (K - (i - 2)) * T.treeSize (i - 2) +
            (4 * (K - i) * (m + 1) + 11 * (m - 1)) := by
        rw [hmEq, hKsub1, hKsub2]
        have hE1 : 4 * (K - i + 1) * (T.treeSize (i - 2) + m) =
            4 * (K - i + 1) * T.treeSize (i - 2) + 4 * (K - i) * m + 4 * m := by ring
        have hE2 : 4 * (K - i + 2) * T.treeSize (i - 2) =
            4 * (K - i + 1) * T.treeSize (i - 2) + 4 * T.treeSize (i - 2) := by ring
        have hE3 : 4 * (K - i) * (m + 1) = 4 * (K - i) * m + 4 * (K - i) := by ring
        omega
      unfold potential
      omega
    · -- Case 4 (`|T_i'| = 2^(i - 2)`, `|T_{i-1}| = |T_{i-2}| = 0`, swap `T_i` into `T_{i-2}`)
      have hge2 : 2 ≤ i := Nat.le_of_not_lt hi2
      have hTiPos : 0 < T.treeSize i := by
        rw [treeSize_eq_numNodes, ← card_kdElements (hT.kdOrdered i)]
        exact Finset.card_pos.mpr ⟨x, (hT.indexSound x i).mp hx⟩
      set m := 2 ^ (i - 2)
      have hmEq : T.treeSize i - 1 = m :=
        delete_case1_eq_pow_sub_two hge2 hTiPos (hT.sizeInv i) hcase1
      have hTiEq : T.treeSize i = m + 1 := by omega
      have hdcI : deletionCredit i (T.treeSize i) = m - 1 := by
        rw [hTiEq]; exact deletionCredit_at_threshold hge2
      have h1z : T.treeSize (i - 1) = 0 := not_not.mp hcase2
      have h2z : T.treeSize (i - 2) = 0 := not_not.mp hcase3
      have hHF := (delete_case4_swap_sizeBound i).1
      have hSize' := fun j ↦ treeSize_delete_case4 hT mode hx hne hge2 hcase1 h1z h2z j
      have hSum := sum_range_update_two
        (f := fun j ↦ slotPotential K j ((T.delete mode x v).treeSize j))
        (g := fun j ↦ slotPotential K j (T.treeSize j))
        (a := i - 2) (b := i) (by omega) hiK (by omega)
        (fun j h2 h0 ↦ by simp only [hSize' j, h2, h0, ↓reduceIte])
      have hNew2 : slotPotential K (i - 2) ((T.delete mode x v).treeSize (i - 2)) =
          4 * (K - (i - 2)) * m := by
        rw [hSize' (i - 2)]
        simp only [↓reduceIte, hmEq]
        exact slotPotential_of_halfFull hHF
      have hNewI : slotPotential K i ((T.delete mode x v).treeSize i) = 0 := by
        have hne' : i ≠ i - 2 := by omega
        simp only [hSize' i, hne', ↓reduceIte, slotPotential_zero_size]
      have hOld2 : slotPotential K (i - 2) (T.treeSize (i - 2)) = 0 := by
        rw [h2z, slotPotential_zero_size]
      have hOldI : slotPotential K i (T.treeSize i) =
          4 * (K - i) * (m + 1) + 11 * (m - 1) := by
        rw [slotPotential, hdcI, hTiEq]
      have hmPos : 1 ≤ m := Nat.one_le_two_pow
      have hKsub2 : K - (i - 2) = (K - i) + 2 := by omega
      have hArith :
          (T.treeSize i - 1) + 4 * (K - (i - 2)) * m ≤
            11 + (4 * (K - i) * (m + 1) + 11 * (m - 1)) := by
        rw [hmEq, hKsub2]
        have hE1 : 4 * (K - i + 2) * m = 4 * (K - i) * m + 8 * m := by ring
        have hE2 : 4 * (K - i) * (m + 1) = 4 * (K - i) * m + 4 * (K - i) := by ring
        omega
      unfold potential
      omega

/-- Operations for mixed-sequence amortized analysis. -/
inductive LogKdOp (k : ℕ) (α β : Type*) where
  | insert (x : Lex (Fin k → α)) (v : β)
  | delete (x : Lex (Fin k → α)) (v : β)

/-- Execute a single operation on `T`. -/
noncomputable def applyOp (mode : RebalanceMode) (T : LogKdTree k α β) :
    LogKdOp k α β → LogKdTree k α β
  | .insert x v => T.insertUnimproved x v
  | .delete x v => T.delete mode x v

/-- Rebuild and index-update work of a single operation on `T`. -/
def opWork (T : LogKdTree k α β) : LogKdOp k α β → ℕ
  | .insert x _ => T.insertUnimprovedWork x
  | .delete x v => T.deleteWork x v

/-- Execute a list of operations sequentially. -/
noncomputable def runOps (mode : RebalanceMode) :
    LogKdTree k α β → List (LogKdOp k α β) → LogKdTree k α β
  | T, [] => T
  | T, op :: rest => runOps mode (T.applyOp mode op) rest

/-- Total rebuild and index-update work accumulated across a list of operations. -/
noncomputable def runWork (mode : RebalanceMode) :
    LogKdTree k α β → List (LogKdOp k α β) → ℕ
  | _, [] => 0
  | T, op :: rest => T.opWork op + runWork mode (T.applyOp mode op) rest

/-- Predicate certifying that every operation along a run stays within active slot bound `K`. -/
def WithinBound (mode : RebalanceMode) (K : ℕ) :
    LogKdTree k α β → List (LogKdOp k α β) → Prop
  | _, [] => True
  | T, op :: rest =>
      (match op with
        | .insert _ _ => T.firstEmpty ≤ K
        | .delete x _ => ∀ i, T.kdIndex x = some i → i ≤ K) ∧
      WithinBound mode K (T.applyOp mode op) rest

/-- Number of insertions in an operation sequence. -/
def countInserts : List (LogKdOp k α β) → ℕ
  | [] => 0
  | .insert _ _ :: rest => 1 + countInserts rest
  | .delete _ _ :: rest => countInserts rest

/-- Number of deletions in an operation sequence. -/
def countDeletes : List (LogKdOp k α β) → ℕ
  | [] => 0
  | .insert _ _ :: rest => countDeletes rest
  | .delete _ _ :: rest => 1 + countDeletes rest

/-- Every sequence of insertions and deletions preserves `LogKdTree.Valid`. -/
theorem valid_runOps {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    (ops : List (LogKdOp k α β)) : (T.runOps mode ops).Valid := by
  induction ops generalizing T with
  | nil => exact hT
  | cons op rest ih =>
    cases op with
    | insert x v => exact ih (valid_insertUnimproved hT x v)
    | delete x v => exact ih (valid_delete hT mode x v)

private theorem runWork_potential_le {T : LogKdTree k α β} (hT : T.Valid)
    (mode : RebalanceMode) (K : ℕ) (ops : List (LogKdOp k α β))
    (hB : WithinBound mode K T ops) :
    T.runWork mode ops + (T.runOps mode ops).potential K ≤
      (4 * K + 1) * countInserts ops + 11 * countDeletes ops + T.potential K := by
  induction ops generalizing T with
  | nil => simp [runWork, runOps, countInserts, countDeletes]
  | cons op rest ih =>
    obtain ⟨hStep, hRest⟩ := hB
    cases op with
    | insert x v =>
      have h1 := insertUnimproved_amortized_work hT hStep x v
      have h2 := ih (valid_insertUnimproved hT x v) hRest
      simp only [runWork, runOps, applyOp, opWork, countInserts, countDeletes] at h2 ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega
    | delete x v =>
      have h1 := delete_amortized_work hT mode x v hStep
      have h2 := ih (valid_delete hT mode x v) hRest
      simp only [runWork, runOps, applyOp, opWork, countInserts, countDeletes] at h2 ⊢
      omega

/-- Telescoping Overmars–van Leeuwen amortized work theorem: starting from the empty
logarithmic `k`-d tree, any mixed sequence of insertions and deletions whose active slots stay
within `0, ..., K` incurs total rebuild and index-update work at most
`(4 * K + 1) * (#inserts) + 11 * (#deletes)`. -/
theorem runWork_amortized_le (mode : RebalanceMode) (K : ℕ) (ops : List (LogKdOp k α β))
    (hB : WithinBound mode K (empty (k := k) (α := α) (β := β)) ops) :
    (empty (k := k) (α := α) (β := β)).runWork mode ops ≤
      (4 * K + 1) * countInserts ops + 11 * countDeletes ops := by
  have h := runWork_potential_le (valid_empty (k := k) (α := α) (β := β)) mode K ops hB
  rw [potential_empty] at h
  omega

end LogKdTree

end AmortizedAnalysis

section NonVacuityWitnesses

/-- Unconditional non-degenerate intended-domain witness in 3D (`k = 3`, `α = ℕ`, `β = ℕ`):
builds a valid multi-value logarithmic `k`-d tree by inserting 5 distinct 3D tuples (including
multiple values for the same tuple), exercises `delete` (both partial value erasure preserving
all static trees and full key removal producing a non-full tree), and exercises `insertImproved`
into a non-full tree and binary-counter fallback. -/
theorem nonvacuity_3d_multimap_and_operations :
    let p0 : Lex (Fin 3 → ℕ) := toLex ![1, 2, 3]
    let p1 : Lex (Fin 3 → ℕ) := toLex ![4, 1, 5]
    let p2 : Lex (Fin 3 → ℕ) := toLex ![2, 6, 1]
    let p3 : Lex (Fin 3 → ℕ) := toLex ![5, 3, 2]
    let p4 : Lex (Fin 3 → ℕ) := toLex ![3, 4, 4]
    let T0 : LogKdTree 3 ℕ ℕ := LogKdTree.empty
    let T1 := T0.insertUnimproved p0 10
    let T2 := T1.insertUnimproved p0 20
    let T3 := T2.insertUnimproved p1 30
    let T4 := T3.insertUnimproved p2 40
    let T5 := T4.insertImproved p3 50
    let T6 := T5.delete .none p0 10
    let T7 := T6.delete .cases1And4 p1 30
    let T8 := T7.insertImproved p4 60
    T8.Valid ∧
      T2.values p0 = {10, 20} ∧
      T6.values p0 = {20} ∧
      T7.values p1 = ∅ ∧
      T8.values p4 = {60} ∧
      T8.totalTuples = 4 := by
  let p0 : Lex (Fin 3 → ℕ) := toLex ![1, 2, 3]
  let p1 : Lex (Fin 3 → ℕ) := toLex ![4, 1, 5]
  let p2 : Lex (Fin 3 → ℕ) := toLex ![2, 6, 1]
  let p3 : Lex (Fin 3 → ℕ) := toLex ![5, 3, 2]
  let p4 : Lex (Fin 3 → ℕ) := toLex ![3, 4, 4]
  have hp01 : p0 ≠ p1 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p0, p1] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p0, p2] at this
  have hp03 : p0 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p0, p3] at this
  have hp04 : p0 ≠ p4 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p0, p4] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p1, p2] at this
  have hp13 : p1 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p1, p3] at this
  have hp14 : p1 ≠ p4 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p1, p4] at this
  have hp23 : p2 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p2, p3] at this
  have hp24 : p2 ≠ p4 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p2, p4] at this
  have hp34 : p3 ≠ p4 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0; simp [p3, p4] at this
  set T0 : LogKdTree 3 ℕ ℕ := LogKdTree.empty
  set T1 := T0.insertUnimproved p0 10
  set T2 := T1.insertUnimproved p0 20
  set T3 := T2.insertUnimproved p1 30
  set T4 := T3.insertUnimproved p2 40
  set T5 := T4.insertImproved p3 50
  set T6 := T5.delete .none p0 10
  set T7 := T6.delete .cases1And4 p1 30
  set T8 := T7.insertImproved p4 60
  have hV0 : T0.Valid := LogKdTree.valid_empty
  have hV1 : T1.Valid := LogKdTree.valid_insertUnimproved hV0 p0 10
  have hV2 : T2.Valid := LogKdTree.valid_insertUnimproved hV1 p0 20
  have hV3 : T3.Valid := LogKdTree.valid_insertUnimproved hV2 p1 30
  have hV4 : T4.Valid := LogKdTree.valid_insertUnimproved hV3 p2 40
  have hV5 : T5.Valid := LogKdTree.valid_insertImproved hV4 p3 50
  have hV6 : T6.Valid := LogKdTree.valid_delete hV5 .none p0 10
  have hV7 : T7.Valid := LogKdTree.valid_delete hV6 .cases1And4 p1 30
  have hV8 : T8.Valid := LogKdTree.valid_insertImproved hV7 p4 60
  have hVal2 : T2.values p0 = {10, 20} := by
    rw [LogKdTree.values_insertUnimproved hV1, LogKdTree.values_insertUnimproved hV0]
    simp only [↓reduceIte, T0, LogKdTree.values_empty]
    ext a; simp; tauto
  have hVal5_0 : T5.values p0 = {10, 20} := by
    rw [LogKdTree.values_insertImproved hV4]; simp only [hp03, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV3]; simp only [hp02, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV2]; simp only [hp01, ↓reduceIte, hVal2]
  have hVal6_0 : T6.values p0 = {20} := by
    rw [LogKdTree.values_delete hV5]
    simp only [↓reduceIte, hVal5_0]
    decide
  have hVal6_1 : T6.values p1 = {30} := by
    rw [LogKdTree.values_delete hV5]; simp only [hp01.symm, ↓reduceIte]
    rw [LogKdTree.values_insertImproved hV4]; simp only [hp13, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV3]; simp only [hp12, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV2]; simp only [↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV1]; simp only [hp01.symm, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV0]
    simp only [hp01.symm, ↓reduceIte, T0, LogKdTree.values_empty]
    rfl
  have hVal7_1 : T7.values p1 = ∅ := by
    rw [LogKdTree.values_delete hV6]
    simp only [↓reduceIte, hVal6_1]
    decide
  have hVal7_4 : T7.values p4 = ∅ := by
    rw [LogKdTree.values_delete hV6]; simp only [hp14.symm, ↓reduceIte]
    rw [LogKdTree.values_delete hV5]; simp only [hp04.symm, ↓reduceIte]
    rw [LogKdTree.values_insertImproved hV4]; simp only [hp34.symm, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV3]; simp only [hp24.symm, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV2]; simp only [hp14.symm, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV1]; simp only [hp04.symm, ↓reduceIte]
    rw [LogKdTree.values_insertUnimproved hV0]
    simp only [hp04.symm, ↓reduceIte, T0, LogKdTree.values_empty]
  have hVal8_4 : T8.values p4 = {60} := by
    rw [LogKdTree.values_insertImproved hV7]
    simp only [↓reduceIte, hVal7_4]
    rfl
  have hAvl8 : T8.avl.elements = {p0, p2, p3, p4} := by
    ext y
    rw [hV8.avlSync, ← hV8.valuesSync]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : y = p0
    · subst h0
      have h : T8.values p0 = {20} := by
        rw [LogKdTree.values_insertImproved hV7]; simp only [hp04, ↓reduceIte]
        rw [LogKdTree.values_delete hV6]; simp only [hp01, ↓reduceIte, hVal6_0]
      simp [h]
    · by_cases h1 : y = p1
      · subst h1
        have h : T8.values p1 = ∅ := by
          rw [LogKdTree.values_insertImproved hV7]; simp only [hp14, ↓reduceIte, hVal7_1]
        simp [h, hp01.symm, hp12, hp13, hp14]
      · by_cases h2 : y = p2
        · subst h2
          have h : T8.values p2 = {40} := by
            rw [LogKdTree.values_insertImproved hV7]; simp only [hp24, ↓reduceIte]
            rw [LogKdTree.values_delete hV6]; simp only [hp12.symm, ↓reduceIte]
            rw [LogKdTree.values_delete hV5]; simp only [hp02.symm, ↓reduceIte]
            rw [LogKdTree.values_insertImproved hV4]; simp only [hp23, ↓reduceIte]
            rw [LogKdTree.values_insertUnimproved hV3]; simp only [↓reduceIte]
            rw [LogKdTree.values_insertUnimproved hV2]; simp only [hp12.symm, ↓reduceIte]
            rw [LogKdTree.values_insertUnimproved hV1]; simp only [hp02.symm, ↓reduceIte]
            rw [LogKdTree.values_insertUnimproved hV0]
            simp only [hp02.symm, ↓reduceIte, T0, LogKdTree.values_empty]
            rfl
          simp [h]
        · by_cases h3 : y = p3
          · subst h3
            have h : T8.values p3 = {50} := by
              rw [LogKdTree.values_insertImproved hV7]; simp only [hp34, ↓reduceIte]
              rw [LogKdTree.values_delete hV6]; simp only [hp13.symm, ↓reduceIte]
              rw [LogKdTree.values_delete hV5]; simp only [hp03.symm, ↓reduceIte]
              rw [LogKdTree.values_insertImproved hV4]; simp only [↓reduceIte]
              rw [LogKdTree.values_insertUnimproved hV3]; simp only [hp23.symm, ↓reduceIte]
              rw [LogKdTree.values_insertUnimproved hV2]; simp only [hp13.symm, ↓reduceIte]
              rw [LogKdTree.values_insertUnimproved hV1]; simp only [hp03.symm, ↓reduceIte]
              rw [LogKdTree.values_insertUnimproved hV0]
              simp only [hp03.symm, ↓reduceIte, T0, LogKdTree.values_empty]
              rfl
            simp [h]
          · by_cases h4 : y = p4
            · subst h4; simp [hVal8_4]
            · have h : T8.values y = ∅ := by
                rw [LogKdTree.values_insertImproved hV7]; simp only [h4, ↓reduceIte]
                rw [LogKdTree.values_delete hV6]; simp only [h1, ↓reduceIte]
                rw [LogKdTree.values_delete hV5]; simp only [h0, ↓reduceIte]
                rw [LogKdTree.values_insertImproved hV4]; simp only [h3, ↓reduceIte]
                rw [LogKdTree.values_insertUnimproved hV3]; simp only [h2, ↓reduceIte]
                rw [LogKdTree.values_insertUnimproved hV2]; simp only [h1, ↓reduceIte]
                rw [LogKdTree.values_insertUnimproved hV1]; simp only [h0, ↓reduceIte]
                rw [LogKdTree.values_insertUnimproved hV0]
                simp only [h0, ↓reduceIte, T0, LogKdTree.values_empty]
              simp [h, h0, h2, h3, h4]
  have hTot8 : T8.totalTuples = 4 := by
    rw [← hV8.avl_numNodes_eq_totalTuples, ← AVLTree.card_elements hV8.avlValid.ordered, hAvl8]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hp34]
    · simp [hp23, hp24]
    · simp [hp02, hp03, hp04]
  exact ⟨hV8, hVal2, hVal6_0, hVal7_1, hVal8_4, hTot8⟩

/-- Non-vacuity witness for the `T_{i - 1}` branch of repaired unimproved insertion (`i = 4`):
with valid sizes `[1, 1, 2, 3, 0]`, `s = 7`, `s + 1 = 8 ≤ 2^3`, so `insertTarget 4 7 = 3`
and `HalfFull 3 8` holds. -/
theorem insertTarget_case_i_sub_one_witness :
    let sizes : ℕ → ℕ := fun j ↦
      match j with
      | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
    (∀ j, SizeBound j (sizes j)) ∧
      (∀ j < 4, 0 < sizes j) ∧
      sizes 4 = 0 ∧
      ∑ j ∈ Finset.range 4, sizes j = 7 ∧
      insertTarget 4 7 = 3 ∧
      HalfFull 3 8 := by
  refine ⟨?_, ?_, rfl, ?_, insertTarget_of_le (by decide) (by norm_num), ?_⟩
  · intro j
    match j with
    | 0 => rw [sizeBound_zero_idx_iff]; right; rfl
    | 1 => rw [sizeBound_one_idx_iff]; right; norm_num
    | 2 => rw [sizeBound_iff]; right; norm_num
    | 3 => rw [sizeBound_iff]; right; norm_num
    | j + 4 => exact sizeBound_zero (j + 4)
  · intro j hj
    match j with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | j + 4 => omega
  · decide
  · rw [halfFull_of_ne_zero_iff (by decide)]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2607_22764
