/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "Claw-Free and Line Graph Edge
   Deletion on Block Graphs", arXiv:2610.20510 (v1), https://arxiv.org/abs/2610.20510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2610_20510.Defs

/-!
# Dynamic Programming Recurrences and Linear-Time Cost Grouping

Formalizes the vertex and block dynamic programming recurrences on the rooted block-vertex forest
(Section 5, Equations (5), (6), and (7)), the sorted-cost and linear-time cutoff reduction
(Section 6, Equation (8), Lemma 4, and Equation (9)), and the $K_{1,r+1}$-free $r$-slot dynamic
programming recurrences (Section 8) from:

- Rajat Adak, *"Claw-Free and Line Graph Edge Deletion on Block Graphs"*, `arXiv:2610.20510v1`.
-/

@[expose] public section

namespace Papers.arxiv_2610_20510

open SimpleGraph Set Finset
open scoped BigOperators

universe u

variable {V : Type u}

/-! ### 1. Sorted Prefix Sums for Finite Set Weight Optimization -/

/-- Sum of `L.getD i 0` over `i ∈ Finset.range k` equals `(L.take k).sum`. -/
theorem sum_range_getD_eq_sum_take (L : List ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, L.getD i 0) = (L.take k).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons]
      have h1 : (∑ i ∈ Finset.range k', (a :: L).getD (i + 1) 0) =
          ∑ i ∈ Finset.range k', L.getD i 0 := Finset.sum_congr rfl fun i _ ↦ by simp
      have h0 : (a :: L).getD 0 0 = a := rfl
      rw [h1, h0, ih k', add_comm]

/-- If `L.Pairwise (· ≥ ·)`, then `L.getD (i + 1) 0 ≤ L.getD i 0` for all `i : ℕ`. -/
theorem getD_succ_le_getD_of_pairwise_ge {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) (i : ℕ) :
    L.getD (i + 1) 0 ≤ L.getD i 0 := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rcases List.pairwise_cons.mp hL with ⟨ha, hL'⟩
    cases i with
    | zero =>
      cases L with
      | nil => simp
      | cons b L' => simpa using ha b List.mem_cons_self
    | succ i' => simpa using ih hL' i'

/-- If `(m :: M).Pairwise (· ≥ ·)`, then `(M.take k).sum ≤ ((m :: M).take k).sum` for all `k`. -/
theorem sum_take_le_sum_take_cons_of_pairwise_ge {m : ℕ} {M : List ℕ}
    (h : (m :: M).Pairwise (· ≥ ·)) (k : ℕ) : (M.take k).sum ≤ ((m :: M).take k).sum := by
  induction M generalizing m k with
  | nil => cases k <;> simp
  | cons b M' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rcases List.pairwise_cons.mp h with ⟨hm, hM⟩
      have hmb : b ≤ m := hm b List.mem_cons_self
      have hrec := ih hM k'
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- If `(m :: M).Pairwise (· ≤ ·)` and `j ≤ M.length`, `((m :: M).take j).sum ≤ (M.take j).sum`. -/
theorem sum_take_cons_le_sum_take_of_pairwise_le {m : ℕ} {M : List ℕ}
    (h : (m :: M).Pairwise (· ≤ ·)) {j : ℕ} (hj : j ≤ M.length) :
    ((m :: M).take j).sum ≤ (M.take j).sum := by
  induction M generalizing m j with
  | nil => obtain rfl : j = 0 := Nat.le_zero.mp hj; simp
  | cons b M' ih =>
    cases j with
    | zero => simp
    | succ j' =>
      rcases List.pairwise_cons.mp h with ⟨hm, hM⟩
      have hmb : m ≤ b := hm b List.mem_cons_self
      have hrec := ih hM (Nat.le_of_succ_le_succ hj)
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-- For nodup `l` with `(l.map w).Pairwise (· ≥ ·)`, any `K ⊆ l.toFinset` with `K.card ≤ k`
satisfies `∑ x ∈ K, w x ≤ ((l.map w).take k).sum`. -/
theorem sum_le_sum_take_of_pairwise_ge {α : Type*} [DecidableEq α] (w : α → ℕ)
    {l : List α} (hl : l.Nodup) (hsorted : (l.map w).Pairwise (· ≥ ·))
    {K : Finset α} (hK : K ⊆ l.toFinset) {k : ℕ} (hk : K.card ≤ k) :
    (∑ x ∈ K, w x) ≤ ((l.map w).take k).sum := by
  induction l generalizing K k with
  | nil => obtain rfl : K = ∅ := Finset.subset_empty.mp (by simpa using hK); simp
  | cons a l' ih =>
    rcases List.nodup_cons.mp hl with ⟨_, hl'⟩
    have hsorted' : (l'.map w).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsorted).2
    by_cases haK : a ∈ K
    · have hK_erase : K.erase a ⊆ l'.toFinset := fun x hx ↦ by
        simpa [List.toFinset_cons, Finset.ne_of_mem_erase hx] using hK (Finset.mem_of_mem_erase hx)
      cases k with
      | zero => have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨a, haK⟩; omega
      | succ k' =>
        have hcard_erase : (K.erase a).card ≤ k' := by have := Finset.card_erase_of_mem haK; omega
        have hrec := ih hl' hsorted' hK_erase hcard_erase
        rw [← Finset.add_sum_erase _ _ haK]
        simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
        omega
    · have hK_sub : K ⊆ l'.toFinset := fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ haK (h ▸ hx)
        simpa [List.toFinset_cons, hne] using hK hx
      exact (ih hl' hsorted' hK_sub hk).trans (sum_take_le_sum_take_cons_of_pairwise_ge hsorted k)

/-- For nodup `l` with `(l.map w).Pairwise (· ≤ ·)`, any `A ⊆ l.toFinset` satisfies
`((l.map w).take A.card).sum ≤ ∑ x ∈ A, w x`. -/
theorem sum_take_le_sum_of_pairwise_le {α : Type*} [DecidableEq α] (w : α → ℕ)
    {l : List α} (hl : l.Nodup) (hsorted : (l.map w).Pairwise (· ≤ ·))
    {A : Finset α} (hA : A ⊆ l.toFinset) : ((l.map w).take A.card).sum ≤ ∑ x ∈ A, w x := by
  induction l generalizing A with
  | nil => obtain rfl : A = ∅ := Finset.subset_empty.mp (by simpa using hA); simp
  | cons a l' ih =>
    rcases List.nodup_cons.mp hl with ⟨_, hl'⟩
    have hsorted' : (l'.map w).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsorted).2
    by_cases haA : a ∈ A
    · have hA_erase : A.erase a ⊆ l'.toFinset := fun x hx ↦ by
        simpa [List.toFinset_cons, Finset.ne_of_mem_erase hx] using hA (Finset.mem_of_mem_erase hx)
      have hrec := ih hl' hsorted' hA_erase
      rw [(Finset.card_erase_add_one haA).symm, ← Finset.add_sum_erase _ _ haA]
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
      omega
    · have hA_sub : A ⊆ l'.toFinset := fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ haA (h ▸ hx)
        simpa [List.toFinset_cons, hne] using hA hx
      have hlen : A.card ≤ (l'.map w).length := by
        have h1 : A.card ≤ l'.toFinset.card := Finset.card_le_card hA_sub
        rwa [List.toFinset_card_of_nodup hl', ← List.length_map] at h1
      exact (sum_take_cons_le_sum_take_of_pairwise_le hsorted hlen).trans (ih hl' hsorted' hA_sub)

/-- Every finite set `S : Finset α` admits a duplicate-free list `l` with `l.toFinset = S` and
`l.map w = (S.val.map w).sort (· ≤ ·)`. -/
theorem exists_nodup_toFinset_map_eq_sort {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = S ∧ l.map w = (S.val.map w).sort (· ≤ ·) := by
  classical
  let l := S.toList.insertionSort (fun a b ↦ w a ≤ w b)
  have hperm : l.Perm S.toList := List.perm_insertionSort _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList S)
  have htoFinset : l.toFinset = S := by
    ext x; rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  have hpw : (l.map w).Pairwise (· ≤ ·) := by
    have : Std.Total (fun a b : α ↦ w a ≤ w b) := ⟨fun a b ↦ le_total (w a) (w b)⟩
    have : IsTrans α (fun a b : α ↦ w a ≤ w b) := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    exact (List.pairwise_insertionSort (fun a b ↦ w a ≤ w b) S.toList).map w (fun _ _ h ↦ h)
  have hperm_w : (l.map w).Perm ((S.val.map w).sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe]
    have hc : (l : Multiset α) = S.val := by
      simpa [Finset.toList] using Multiset.coe_eq_coe.mpr hperm
    have h1 : ((l.map w : List ℕ) : Multiset ℕ) = S.val.map w := by simp [← hc]
    rw [h1, Multiset.sort_eq]
  exact ⟨l, hnodup, htoFinset, hperm_w.eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hpw (Multiset.pairwise_sort _ _)⟩

/-- For nodup `l : List α`, `(l.take k).toFinset` is a subset of `l.toFinset` of cardinality
`min k l.length` with weight sum `((l.map w).take k).sum`. -/
theorem toFinset_take_subset_card_sum {α : Type*} [DecidableEq α] (w : α → ℕ)
    {l : List α} (hl : l.Nodup) (k : ℕ) :
    (l.take k).toFinset ⊆ l.toFinset ∧ (l.take k).toFinset.card = min k l.length ∧
    (∑ x ∈ (l.take k).toFinset, w x) = ((l.map w).take k).sum := by
  have hnodup : (l.take k).Nodup := hl.take
  refine ⟨fun x hx ↦ List.mem_toFinset.mpr
    ((List.take_sublist k l).subset (List.mem_toFinset.mp hx)), ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, List.length_take]
  · rw [List.sum_toFinset _ hnodup, ← List.map_take]

/-! ### 2. Vertex and Block Dynamic Programming Recurrences: Equations (5), (6), and (7) -/

/-- Gain $\Delta_B = M_B(1) - M_B(0)$ from choosing `v` in child block `B` (Section 5, l. 323). -/
def blockGain (M₀ M₁ : Finset V → ℕ) (B : Finset V) : ℕ := M₁ B - M₀ B

/-- Child-block gains $\Delta_B$ for `B ∈ ch` sorted in non-increasing order (Section 5, l. 331). -/
noncomputable def sortedChildGains (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) : List ℕ :=
  ((ch.val.map (blockGain M₀ M₁)).sort (· ≤ ·)).reverse

theorem pairwise_ge_sortedChildGains (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) :
    (sortedChildGains ch M₀ M₁).Pairwise (· ≥ ·) :=
  List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)

/-- The `i`-th largest child-block gain $g_{i+1}(v)$ (0-indexed, padded with `0`, l. 331). -/
noncomputable def topGain (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) (i : ℕ) : ℕ :=
  (sortedChildGains ch M₀ M₁).getD i 0

/-- The child-block gains satisfy $g_1(v) \ge g_2(v) \ge \dots \ge 0$ (Section 5, l. 331). -/
theorem topGain_ge_topGain_succ (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) (i : ℕ) :
    topGain ch M₀ M₁ (i + 1) ≤ topGain ch M₀ M₁ i :=
  getD_succ_le_getD_of_pairwise_ge (pairwise_ge_sortedChildGains ch M₀ M₁) i

/-- The $r$-slot vertex DP value $D_v(x) = \sum_{B \in \ch(v)} M_B(0) + \sum_{i=1}^{r-x} g_i(v)$
(Section 5, Equation (5) for `r = 2`; Section 8, line 502 for general `r`). -/
noncomputable def dpVertexR (r : ℕ) (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) (x : ℕ) : ℕ :=
  (∑ B ∈ ch, M₀ B) + ∑ i ∈ Finset.range (r - x), topGain ch M₀ M₁ i

/-- Antitonicity of `dpVertexR` in state `x`: $D_v(1) \le D_v(0)$. -/
theorem dpVertexR_anti_state (r : ℕ) (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ)
    {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) : dpVertexR r ch M₀ M₁ x₂ ≤ dpVertexR r ch M₀ M₁ x₁ := by
  unfold dpVertexR; gcongr

/-- Congruence of `dpVertexR` when `M₀` and `M₁` agree on `ch`. -/
theorem dpVertexR_congr (r : ℕ) (ch : Finset (Finset V)) {M₀ M₁ M₀' M₁' : Finset V → ℕ}
    (h0 : ∀ B ∈ ch, M₀ B = M₀' B) (h1 : ∀ B ∈ ch, M₁ B = M₁' B) (x : ℕ) :
    dpVertexR r ch M₀ M₁ x = dpVertexR r ch M₀' M₁' x := by
  have hmap : ch.val.map (blockGain M₀ M₁) = ch.val.map (blockGain M₀' M₁') :=
    Multiset.map_congr rfl fun B hB ↦ by simp [blockGain, h0 B hB, h1 B hB]
  simp only [dpVertexR, topGain, sortedChildGains, hmap, Finset.sum_congr rfl h0]

/-- Claw-free (`r = 2`) vertex DP value $D_v(x)$ (Section 5, Equation (5), lines 333–335). -/
noncomputable def dpVertex (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) (x : ℕ) : ℕ :=
  dpVertexR 2 ch M₀ M₁ x

/-- The $r$-slot vertex cost $c_v = D_v(0) - D_v(1)$ (Section 5, Eq. (6); Section 8, l. 503). -/
noncomputable def dpVertexCostR (r : ℕ) (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) : ℕ :=
  dpVertexR r ch M₀ M₁ 0 - dpVertexR r ch M₀ M₁ 1

/-- Claw-free (`r = 2`) vertex cost $c_v = D_v(0) - D_v(1)$ (Section 5, Equation (6), line 340). -/
noncomputable def dpVertexCost (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) : ℕ :=
  dpVertexCostR 2 ch M₀ M₁

/-- **Equation (5) (`\label{eqn5}`, Section 5, line 333, state `x = 0`)**. -/
theorem eqn5_dpVertex_zero (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) :
    dpVertex ch M₀ M₁ 0 = (∑ B ∈ ch, M₀ B) + topGain ch M₀ M₁ 0 + topGain ch M₀ M₁ 1 := by
  simp only [dpVertex, dpVertexR, Nat.sub_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_one, add_assoc]

/-- **Equation (5) (`\label{eqn5}`, Section 5, line 335, state `x = 1`)**. -/
theorem eqn5_dpVertex_one (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) :
    dpVertex ch M₀ M₁ 1 = (∑ B ∈ ch, M₀ B) + topGain ch M₀ M₁ 0 := by
  simp only [dpVertex, dpVertexR]; rw [Finset.sum_range_one]

/-- **Section 8 Cost Equation (line 503)**: For `r ≥ 1`, $c_v = D_v(0) - D_v(1) = g_r(v)$. -/
theorem dpVertexCostR_eq_topGain {r : ℕ} (hr : 1 ≤ r) (ch : Finset (Finset V))
    (M₀ M₁ : Finset V → ℕ) : dpVertexCostR r ch M₀ M₁ = topGain ch M₀ M₁ (r - 1) := by
  simp only [dpVertexCostR, dpVertexR, Nat.sub_zero]
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [hr_eq, Finset.sum_range_succ, ← hr_eq]
  omega

/-- **Equation (6) (`\label{eqn6}`, Section 5, line 340)**: $c_v = D_v(0) - D_v(1) = g_2(v)$. -/
theorem eqn6_dpVertexCost (ch : Finset (Finset V)) (M₀ M₁ : Finset V → ℕ) :
    dpVertexCost ch M₀ M₁ = topGain ch M₀ M₁ 1 :=
  dpVertexCostR_eq_topGain (by decide) ch M₀ M₁

/-- Decomposition of `(∑ B ∈ K, M₁ B) + (∑ B ∈ ch \ K, M₀ B)` for `K ⊆ ch`. -/
theorem sum_childBlocks_eq_add_sum_blockGain [DecidableEq V] {ch K : Finset (Finset V)}
    {M₀ M₁ : Finset V → ℕ} (hM : ∀ B ∈ ch, M₀ B ≤ M₁ B) (hK : K ⊆ ch) :
    (∑ B ∈ K, M₁ B) + (∑ B ∈ ch \ K, M₀ B) = (∑ B ∈ ch, M₀ B) + ∑ B ∈ K, blockGain M₀ M₁ B := by
  have h1 := (Finset.sum_sdiff (f := M₀) hK).symm
  have h2 : (∑ B ∈ K, M₀ B) + (∑ B ∈ K, blockGain M₀ M₁ B) = ∑ B ∈ K, M₁ B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B hB ↦ Nat.add_sub_of_le (hM B (hK hB))
  omega

/-- **Vertex Slot Optimality (Upper Bound, Proposition 2 proof step 1, line 372)**. -/
theorem sum_le_dpVertexR [DecidableEq V] {r x : ℕ} {ch K : Finset (Finset V)}
    {M₀ M₁ : Finset V → ℕ} (hM : ∀ B ∈ ch, M₀ B ≤ M₁ B) (hK : K ⊆ ch) (hcard : K.card ≤ r - x) :
    (∑ B ∈ K, M₁ B) + (∑ B ∈ ch \ K, M₀ B) ≤ dpVertexR r ch M₀ M₁ x := by
  rw [sum_childBlocks_eq_add_sum_blockGain hM hK, dpVertexR]
  obtain ⟨l, hnodup, htoFinset, hmap⟩ := exists_nodup_toFinset_map_eq_sort ch (blockGain M₀ M₁)
  have hnodup' : l.reverse.Nodup := List.nodup_reverse.mpr hnodup
  have htoFinset' : l.reverse.toFinset = ch := by simp [htoFinset]
  have hmap' : l.reverse.map (blockGain M₀ M₁) = sortedChildGains ch M₀ M₁ := by
    rw [List.map_reverse, hmap]; rfl
  have hle := sum_le_sum_take_of_pairwise_ge (blockGain M₀ M₁) hnodup'
    (hmap' ▸ pairwise_ge_sortedChildGains ch M₀ M₁) (htoFinset'.symm ▸ hK) hcard
  rw [hmap', ← sum_range_getD_eq_sum_take] at hle; exact Nat.add_le_add_left hle _

/-- **Vertex Slot Optimality (Achievability, Proposition 2 proof step 1, line 372)**. -/
theorem exists_subset_eq_dpVertexR [DecidableEq V] (r x : ℕ) (ch : Finset (Finset V))
    {M₀ M₁ : Finset V → ℕ} (hM : ∀ B ∈ ch, M₀ B ≤ M₁ B) :
    ∃ K ⊆ ch, K.card ≤ r - x ∧ (∑ B ∈ K, M₁ B) + (∑ B ∈ ch \ K, M₀ B) = dpVertexR r ch M₀ M₁ x := by
  obtain ⟨l, hnodup, htoFinset, hmap⟩ := exists_nodup_toFinset_map_eq_sort ch (blockGain M₀ M₁)
  have hnodup' : l.reverse.Nodup := List.nodup_reverse.mpr hnodup
  have htoFinset' : l.reverse.toFinset = ch := by simp [htoFinset]
  have hmap' : l.reverse.map (blockGain M₀ M₁) = sortedChildGains ch M₀ M₁ := by
    rw [List.map_reverse, hmap]; rfl
  obtain ⟨hsub, hcard, hsum⟩ := toFinset_take_subset_card_sum (blockGain M₀ M₁) hnodup' (r - x)
  rw [htoFinset'] at hsub
  refine ⟨(l.reverse.take (r - x)).toFinset, hsub, by omega, ?_⟩
  rw [sum_childBlocks_eq_add_sum_blockGain hM hsub, hsum, hmap', ← sum_range_getD_eq_sum_take]; rfl

/-- **Vertex Slot Optimality (`sup` form, Proposition 2 proof step 1, line 372)**. -/
theorem dpVertexR_eq_sup [DecidableEq V] (r x : ℕ) (ch : Finset (Finset V))
    {M₀ M₁ : Finset V → ℕ} (hM : ∀ B ∈ ch, M₀ B ≤ M₁ B) :
    ((ch.powerset.filter (fun K ↦ K.card ≤ r - x)).sup
      (fun K ↦ (∑ B ∈ K, M₁ B) + (∑ B ∈ ch \ K, M₀ B))) = dpVertexR r ch M₀ M₁ x := by
  apply le_antisymm
  · refine Finset.sup_le fun K hK ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hK; exact sum_le_dpVertexR hM hK.1 hK.2
  · obtain ⟨K, hKsub, hKcard, hKeq⟩ := exists_subset_eq_dpVertexR r x ch hM
    rw [← hKeq]; exact Finset.le_sup (f := fun K' ↦ (∑ B ∈ K', M₁ B) + (∑ B ∈ ch \ K', M₀ B))
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKsub, hKcard⟩)

/-- **Claw-Free Vertex Slot Optimality (`r = 2`, Section 5, line 372)**. -/
theorem dpVertex_eq_sup [DecidableEq V] (x : ℕ) (ch : Finset (Finset V))
    {M₀ M₁ : Finset V → ℕ} (hM : ∀ B ∈ ch, M₀ B ≤ M₁ B) :
    ((ch.powerset.filter (fun K ↦ K.card ≤ 2 - x)).sup
      (fun K ↦ (∑ B ∈ K, M₁ B) + (∑ B ∈ ch \ K, M₀ B))) = dpVertex ch M₀ M₁ x :=
  dpVertexR_eq_sup 2 x ch hM

/-- Total kept edges in block `B` (parent `p`) and subtrees below `B \ {p}` when choosing
`A ⊆ B \ {p}` in state `x ∈ {0, 1}` (Section 5, lines 347–354). -/
def blockChoiceValue [DecidableEq V] (B : Finset V) (p : V) (D₀ D₁ : V → ℕ)
    (x : ℕ) (A : Finset V) : ℕ :=
  (A.card + x).choose 2 + (∑ u ∈ A, D₁ u) + (∑ u ∈ (B.erase p) \ A, D₀ u)

theorem blockChoiceValue_def [DecidableEq V] (B : Finset V) (p : V) (D₀ D₁ : V → ℕ)
    (x : ℕ) (A : Finset V) : blockChoiceValue B p D₀ D₁ x A =
    (A.card + x).choose 2 + (∑ u ∈ A, D₁ u) + (∑ u ∈ (B.erase p) \ A, D₀ u) := rfl

/-- Net gain $\binom{|A| + x}{2} - \sum_{u \in A} c_u$ in `ℤ` (Section 5, Eq. (7), line 353). -/
def blockNetGain (c : V → ℕ) (x : ℕ) (A : Finset V) : ℤ :=
  ((A.card + x).choose 2 : ℤ) - ∑ u ∈ A, (c u : ℤ)

@[simp]
theorem blockNetGain_empty (c : V → ℕ) (x : ℕ) :
    blockNetGain c x ∅ = (x.choose 2 : ℤ) := by simp [blockNetGain]

/-- Decomposition of `blockChoiceValue` into base sum plus `blockNetGain` (Section 5, l. 350). -/
theorem blockChoiceValue_cast_eq [DecidableEq V] {B A : Finset V} {p : V} {D₀ D₁ : V → ℕ}
    (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u) (hA : A ⊆ B.erase p) (x : ℕ) :
    (blockChoiceValue B p D₀ D₁ x A : ℤ) =
      (∑ u ∈ B.erase p, (D₀ u : ℤ)) + blockNetGain (fun u ↦ D₀ u - D₁ u) x A := by
  simp only [blockChoiceValue, blockNetGain, Nat.cast_add, Nat.cast_sum]
  have hsdiff : (∑ u ∈ B.erase p, (D₀ u : ℤ)) =
      (∑ u ∈ (B.erase p) \ A, (D₀ u : ℤ)) + ∑ u ∈ A, (D₀ u : ℤ) := (Finset.sum_sdiff hA).symm
  have hsub : (∑ u ∈ A, (D₀ u : ℤ)) - (∑ u ∈ A, ((D₀ u - D₁ u : ℕ) : ℤ)) =
      ∑ u ∈ A, (D₁ u : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ by have := hD u (hA hu); omega
  linarith

/-- Block DP value $M_B(x)$ for block `B` with parent `p` in state `x` (Section 5, Eq. (7)). -/
def dpBlock [DecidableEq V] (B : Finset V) (p : V) (D₀ D₁ : V → ℕ) (x : ℕ) : ℕ :=
  (B.erase p).powerset.sup (blockChoiceValue B p D₀ D₁ x)

/-- Congruence of `dpBlock` when `D₀` and `D₁` agree on `B.erase p`. -/
theorem dpBlock_congr [DecidableEq V] (B : Finset V) (p : V) {D₀ D₁ D₀' D₁' : V → ℕ}
    (h0 : ∀ u ∈ B.erase p, D₀ u = D₀' u) (h1 : ∀ u ∈ B.erase p, D₁ u = D₁' u) (x : ℕ) :
    dpBlock B p D₀ D₁ x = dpBlock B p D₀' D₁' x := by
  refine Finset.sup_congr rfl fun A hA ↦ ?_
  have hAsub : A ⊆ B.erase p := Finset.mem_powerset.mp hA
  unfold blockChoiceValue
  rw [Finset.sum_congr rfl fun u hu ↦ h1 u (hAsub hu),
    Finset.sum_congr rfl fun u hu ↦ h0 u (Finset.mem_sdiff.mp hu).1]

/-- Any subset `A ⊆ B \ {p}` gives a lower bound on `dpBlock B p D₀ D₁ x`. -/
theorem blockChoiceValue_le_dpBlock [DecidableEq V] {B A : Finset V} {p : V}
    (D₀ D₁ : V → ℕ) (x : ℕ) (hA : A ⊆ B.erase p) :
    blockChoiceValue B p D₀ D₁ x A ≤ dpBlock B p D₀ D₁ x :=
  Finset.le_sup (f := blockChoiceValue B p D₀ D₁ x) (Finset.mem_powerset.mpr hA)

/-- There exists an optimal subset `A ⊆ B \ {p}` attaining `dpBlock B p D₀ D₁ x`. -/
theorem exists_subset_eq_dpBlock [DecidableEq V] (B : Finset V) (p : V) (D₀ D₁ : V → ℕ) (x : ℕ) :
    ∃ A ⊆ B.erase p, blockChoiceValue B p D₀ D₁ x A = dpBlock B p D₀ D₁ x := by
  obtain ⟨A, hA, hAeq⟩ :=
    Finset.exists_mem_eq_sup (B.erase p).powerset ⟨∅, Finset.empty_mem_powerset _⟩
      (blockChoiceValue B p D₀ D₁ x)
  exact ⟨A, Finset.mem_powerset.mp hA, hAeq.symm⟩

/-- **Equation (7) (`\label{eqn7}`, Section 5, lines 350–354)**. -/
theorem eqn7_dpBlock [DecidableEq V] (B : Finset V) (p : V) {D₀ D₁ : V → ℕ}
    (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u) (x : ℕ) : (dpBlock B p D₀ D₁ x : ℤ) =
      (∑ u ∈ B.erase p, (D₀ u : ℤ)) +
        ((B.erase p).powerset.image (blockNetGain (fun u ↦ D₀ u - D₁ u) x)).max'
          (by simp [Finset.powerset_nonempty]) := by
  have hne : ((B.erase p).powerset.image (blockNetGain (fun u ↦ D₀ u - D₁ u) x)).Nonempty := by
    simp [Finset.powerset_nonempty]
  apply le_antisymm
  · obtain ⟨A, hA, hAeq⟩ := exists_subset_eq_dpBlock B p D₀ D₁ x
    rw [← hAeq, blockChoiceValue_cast_eq hD hA]; gcongr
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hA))
  · rcases Finset.mem_image.mp (Finset.max'_mem _ hne) with ⟨A, hA, hAeq⟩
    have hAsub : A ⊆ B.erase p := Finset.mem_powerset.mp hA
    rw [← hAeq, ← blockChoiceValue_cast_eq hD hAsub]
    exact Int.ofNat_le.mpr (blockChoiceValue_le_dpBlock D₀ D₁ x hAsub)

/-- **Equation (7) in `ℕ` (`\label{eqn7}`, Section 5, lines 350–354)**. -/
theorem eqn7_dpBlock_nat [DecidableEq V] (B : Finset V) (p : V) {D₀ D₁ : V → ℕ}
    (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u) (x : ℕ) :
    dpBlock B p D₀ D₁ x = (∑ u ∈ B.erase p, D₀ u) +
        (B.erase p).powerset.sup (fun A ↦ (A.card + x).choose 2 - ∑ u ∈ A, (D₀ u - D₁ u)) := by
  apply le_antisymm
  · refine Finset.sup_le fun A hA ↦ ?_
    have hAsub : A ⊆ B.erase p := Finset.mem_powerset.mp hA
    have hcast := blockChoiceValue_cast_eq hD hAsub x
    unfold blockNetGain at hcast; simp only [← Nat.cast_sum] at hcast
    have hle := Finset.le_sup (f := fun A' ↦ (A'.card + x).choose 2 - ∑ u ∈ A', (D₀ u - D₁ u)) hA
    omega
  · rw [Finset.add_sup ⟨∅, Finset.empty_mem_powerset _⟩]
    refine Finset.sup_le fun A hA ↦ ?_
    have hAsub : A ⊆ B.erase p := Finset.mem_powerset.mp hA
    have hle := blockChoiceValue_le_dpBlock D₀ D₁ x hAsub
    have h0 := blockChoiceValue_le_dpBlock D₀ D₁ x (Finset.empty_subset (B.erase p))
    have hcast := blockChoiceValue_cast_eq hD hAsub x
    have hcast0 := blockChoiceValue_cast_eq hD (Finset.empty_subset (B.erase p)) x
    unfold blockNetGain at hcast hcast0
    simp only [Finset.card_empty, zero_add, Finset.sum_empty, ← Nat.cast_sum] at hcast hcast0
    omega

/-- **Nonnegativity of Block Gain (Section 5, line 325)**: $M_B(0) \le M_B(1)$. -/
theorem dpBlock_zero_le_dpBlock_one [DecidableEq V] (B : Finset V) (p : V) (D₀ D₁ : V → ℕ) :
    dpBlock B p D₀ D₁ 0 ≤ dpBlock B p D₀ D₁ 1 := by
  refine Finset.sup_mono_fun fun A _ ↦ ?_
  unfold blockChoiceValue
  have := Nat.choose_le_choose 2 (show A.card + 0 ≤ A.card + 1 by omega)
  omega

/-! ### 3. Linear-Time Cost Grouping: Equation (8), Lemma 4, and Equation (9) (Section 6) -/

/-- Sorted list of child costs $q_1 \le \dots \le q_{s-1}$ for `u ∈ B \ {p}` (Section 6, l. 396). -/
noncomputable def sortedChildCosts [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) : List ℕ :=
  ((B.erase p).val.map c).sort (· ≤ ·)

/-- Maximizing `blockNetGain c x A` over `A ⊆ S` reduces to maximizing over `0 ≤ j ≤ S.card`. -/
theorem max_blockNetGain_powerset_eq_max_range (S : Finset V) (c : V → ℕ) (x : ℕ) :
    (S.powerset.image (blockNetGain c x)).max' (by simp [Finset.powerset_nonempty]) =
      ((Finset.range (S.card + 1)).image (fun j ↦ ((j + x).choose 2 : ℤ) -
          ∑ i ∈ Finset.range j, (((S.val.map c).sort (· ≤ ·)).getD i 0 : ℤ))).max' (by simp) := by
  classical
  let f : ℕ → ℤ := fun j ↦ ((j + x).choose 2 : ℤ) -
    ∑ i ∈ Finset.range j, (((S.val.map c).sort (· ≤ ·)).getD i 0 : ℤ)
  obtain ⟨l, hnodup, htoFinset, hmap⟩ := exists_nodup_toFinset_map_eq_sort S c
  have hpw : (l.map c).Pairwise (· ≤ ·) := hmap ▸ Multiset.pairwise_sort _ _
  have hlen : l.length = S.card := by rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
    have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
    have hAcard : A.card < S.card + 1 := Nat.lt_succ_of_le (Finset.card_le_card hAsub)
    have hsum_le := sum_take_le_sum_of_pairwise_le c hnodup hpw (htoFinset.symm ▸ hAsub)
    rw [hmap, ← sum_range_getD_eq_sum_take] at hsum_le
    have hle_z : blockNetGain c x A ≤ f A.card := by
      unfold blockNetGain f; simp only [← Nat.cast_sum]; omega
    exact hle_z.trans (Finset.le_max' _ (f A.card)
      (Finset.mem_image_of_mem f (Finset.mem_range.mpr hAcard)))
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hj_le : j ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨hsub, hcard, hsum⟩ := toFinset_take_subset_card_sum c hnodup j
    rw [htoFinset] at hsub; rw [hlen, Nat.min_eq_left hj_le] at hcard
    rw [hmap, ← sum_range_getD_eq_sum_take] at hsum
    have heq : f j = blockNetGain c x (l.take j).toFinset := by
      unfold blockNetGain f; rw [hcard]; simp only [← Nat.cast_sum, hsum]
    change f j ≤ _; rw [heq]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hsub))

/-- **Equation (8) (`\label{eqn8}`, Section 6, lines 398–406)**. -/
theorem eqn8_dpBlock [DecidableEq V] (B : Finset V) (p : V) {D₀ D₁ : V → ℕ}
    (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u) (x : ℕ) : (dpBlock B p D₀ D₁ x : ℤ) =
      (∑ u ∈ B.erase p, (D₀ u : ℤ)) + ((Finset.range ((B.erase p).card + 1)).image
          (fun j ↦ ((j + x).choose 2 : ℤ) -
            ∑ i ∈ Finset.range j,
              ((sortedChildCosts B p (fun u ↦ D₀ u - D₁ u)).getD i 0 : ℤ))).max'
          (by simp) := by
  rw [eqn7_dpBlock B p hD x, max_blockNetGain_powerset_eq_max_range]; rfl

/-- Removing `v ∈ A` from `A ⊆ B \ {p}` with `p ∈ B` and `x ≤ 1` decreases $\binom{|A| + x}{2}$
by at most $s - 1$ (Section 6, lines 417–418). -/
theorem choose_two_add_sub_le_card_sub_one [DecidableEq V] {B A : Finset V} {p v : V} {x : ℕ}
    (hp : p ∈ B) (hx : x ≤ 1) (hA : A ⊆ B.erase p) (hv : v ∈ A) :
    ((A.card + x).choose 2 : ℤ) - (((A.erase v).card + x).choose 2 : ℤ) ≤ (B.card : ℤ) - 1 := by
  have hAcard_eq : A.card = (A.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  have hAcard_le : A.card ≤ B.card - 1 := Finset.card_erase_of_mem hp ▸ Finset.card_le_card hA
  have hBcard_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hchoose : (A.card + x).choose 2 =
      ((A.erase v).card + x).choose 2 + ((A.erase v).card + x) := by
    have h1 : A.card + x = ((A.erase v).card + x) + 1 := by omega
    rw [h1, Nat.choose_succ_succ ((A.erase v).card + x) 1, Nat.choose_one_right, add_comm]
  omega

/-- **Lemma 4 (`\label{cutoff}`, Section 6, lines 410–421)**. -/
theorem lemma4_cutoff [DecidableEq V] {B A : Finset V} {p v : V} {c : V → ℕ} {x : ℕ}
    (hp : p ∈ B) (hx : x ≤ 1) (hA : A ⊆ B.erase p) (hv : v ∈ A) (hcost : B.card ≤ c v) :
    blockNetGain c x A < blockNetGain c x (A.erase v) := by
  have hchoose := choose_two_add_sub_le_card_sub_one hp hx hA hv
  have hsum := (Finset.add_sum_erase A (fun u ↦ (c u : ℤ)) hv).symm
  unfold blockNetGain
  omega

/-- **Lemma 4 (`blockChoiceValue` form, Section 6, lines 410–421)**. -/
theorem lemma4_cutoff_blockChoiceValue [DecidableEq V] {B A : Finset V} {p v : V}
    {D₀ D₁ : V → ℕ} {x : ℕ} (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u)
    (hp : p ∈ B) (hx : x ≤ 1) (hA : A ⊆ B.erase p) (hv : v ∈ A) (hcost : B.card ≤ D₀ v - D₁ v) :
    blockChoiceValue B p D₀ D₁ x A < blockChoiceValue B p D₀ D₁ x (A.erase v) := by
  rw [← Int.ofNat_lt, blockChoiceValue_cast_eq hD hA,
    blockChoiceValue_cast_eq hD ((Finset.erase_subset v A).trans hA)]
  have hlt := lemma4_cutoff (c := fun u ↦ D₀ u - D₁ u) hp hx hA hv hcost
  linarith

/-- **Lemma 4 (Maximizer exclusion form, Section 6, lines 410–412)**. -/
theorem lemma4_not_mem_of_maximizer [DecidableEq V] {B A : Finset V} {p v : V}
    {c : V → ℕ} {x : ℕ} (hp : p ∈ B) (hx : x ≤ 1) (hA : A ⊆ B.erase p)
    (hmax : ∀ A' ⊆ B.erase p, blockNetGain c x A' ≤ blockNetGain c x A)
    (hcost : B.card ≤ c v) : v ∉ A := fun hvA ↦ by
  have hlt := lemma4_cutoff hp hx hA hvA hcost
  have hle := hmax (A.erase v) ((Finset.erase_subset v A).trans hA)
  omega

/-- The relevant child vertices of `B` with cost `< s = B.card` (Section 6, lines 422–425). -/
def relevantChildren [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) : Finset V :=
  (B.erase p).filter (fun u ↦ c u < B.card)

theorem relevantChildren_subset_erase [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) :
    relevantChildren B p c ⊆ B.erase p := Finset.filter_subset _ _

/-- Sorted list of relevant child costs $q_1 \le \dots \le q_h$ (Section 6, line 426). -/
noncomputable def sortedRelevantCosts [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) : List ℕ :=
  ((relevantChildren B p c).val.map c).sort (· ≤ ·)

/-- Prefix cost sum $C_j = \sum_{i=1}^j q_i$ ($C_0 = 0$) of the `j` cheapest relevant children
(Section 6, line 428). -/
noncomputable def prefixCostSum [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (sortedRelevantCosts B p c).getD i 0

@[simp]
theorem prefixCostSum_zero [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) :
    prefixCostSum B p c 0 = 0 := by simp [prefixCostSum]

/-- **Equation (9) (`\label{eqn9}`, Section 6, lines 431–439)**. -/
theorem eqn9_dpBlock [DecidableEq V] {B : Finset V} {p : V} {D₀ D₁ : V → ℕ} {x : ℕ}
    (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u) (hp : p ∈ B) (hx : x ≤ 1) : (dpBlock B p D₀ D₁ x : ℤ) =
      (∑ u ∈ B.erase p, (D₀ u : ℤ)) +
        ((Finset.range ((relevantChildren B p (fun u ↦ D₀ u - D₁ u)).card + 1)).image
          (fun j ↦ ((j + x).choose 2 : ℤ) -
            (prefixCostSum B p (fun u ↦ D₀ u - D₁ u) j : ℤ))).max' (by simp) := by
  let c : V → ℕ := fun u ↦ D₀ u - D₁ u
  have hne : ((B.erase p).powerset.image (blockNetGain c x)).Nonempty := by
    simp [Finset.powerset_nonempty]
  rw [eqn7_dpBlock B p hD x]; congr 1
  have hmax_rel : ((B.erase p).powerset.image (blockNetGain c x)).max' hne =
      ((relevantChildren B p c).powerset.image (blockNetGain c x)).max'
        (by simp [Finset.powerset_nonempty]) := by
    apply le_antisymm
    · rcases Finset.mem_image.mp (Finset.max'_mem _ hne) with ⟨A, hA, hAeq⟩
      have hAsub : A ⊆ B.erase p := Finset.mem_powerset.mp hA
      have hAmax : ∀ A' ⊆ B.erase p, blockNetGain c x A' ≤ blockNetGain c x A := fun A' hA' ↦ by
        rw [hAeq]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hA'))
      have hArel : A ⊆ relevantChildren B p c := fun v hv ↦
        Finset.mem_filter.mpr ⟨hAsub hv, not_le.mp fun hge ↦
          lemma4_not_mem_of_maximizer hp hx hAsub hAmax hge hv⟩
      rw [← hAeq]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hArel))
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨A, hA, rfl⟩
      have hAsub := (Finset.mem_powerset.mp hA).trans (relevantChildren_subset_erase B p c)
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hAsub))
  rw [hmax_rel, max_blockNetGain_powerset_eq_max_range]
  congr 1; refine Finset.image_congr fun j _ ↦ by simp [c, prefixCostSum, sortedRelevantCosts]

/-- Cost group `k` for a block `B` of size `s` with parent `p`: all child vertices `u ∈ B \ {p}`
having cost `c u = k` (Section 6, line 423). -/
def costGroup [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) (k : ℕ) : Finset V :=
  (B.erase p).filter (fun u ↦ c u = k)

/-- Reading the `s = B.card` cost groups `0, 1, ..., s - 1` from left to right gives all relevant
child vertices in non-decreasing cost order without comparison sorting (Section 6, line 423). -/
noncomputable def bucketSortedRelevantChildren [DecidableEq V] (B : Finset V) (p : V)
    (c : V → ℕ) : List V :=
  (List.range B.card).flatMap (fun k ↦ (costGroup B p c k).toList)

/-- `bucketSortedRelevantChildren B p c` has no duplicate vertices. -/
theorem nodup_bucketSortedRelevantChildren [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) :
    (bucketSortedRelevantChildren B p c).Nodup := by
  unfold bucketSortedRelevantChildren
  rw [List.nodup_flatMap]
  refine ⟨fun k _ ↦ Finset.nodup_toList _, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
  intro u hu₁ hu₂
  rw [Finset.mem_toList, costGroup, Finset.mem_filter] at hu₁ hu₂
  exact hne (hu₁.2.symm.trans hu₂.2)

/-- The vertices of `bucketSortedRelevantChildren B p c` are exactly `relevantChildren B p c`. -/
theorem toFinset_bucketSortedRelevantChildren [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) :
    (bucketSortedRelevantChildren B p c).toFinset = relevantChildren B p c := by
  ext u
  simp only [bucketSortedRelevantChildren, List.mem_toFinset, List.mem_flatMap, List.mem_range,
    Finset.mem_toList, costGroup, relevantChildren, Finset.mem_filter]
  exact ⟨fun ⟨k, hk, hu, hcu⟩ ↦ ⟨hu, hcu ▸ hk⟩, fun ⟨hu, hlt⟩ ↦ ⟨c u, hlt, hu, rfl⟩⟩

/-- Reading the `s` cost groups left-to-right yields the exact non-decreasing relevant cost list
`sortedRelevantCosts B p c` without comparison sorting (Section 6, lines 423–428). -/
theorem map_bucketSortedRelevantChildren [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) :
    (bucketSortedRelevantChildren B p c).map c = sortedRelevantCosts B p c := by
  have hnodup := nodup_bucketSortedRelevantChildren B p c
  have hto := toFinset_bucketSortedRelevantChildren B p c
  have hpw : ((bucketSortedRelevantChildren B p c).map c).Pairwise (· ≤ ·) := by
    unfold bucketSortedRelevantChildren
    rw [List.map_flatMap, List.pairwise_flatMap]
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · have hconst : ∀ y ∈ (costGroup B p c k).toList.map c, y = k := fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
      exact List.pairwise_iff_getElem.mpr fun i j _ _ _ ↦ by
        rw [hconst _ (List.getElem_mem _), hconst _ (List.getElem_mem _)]
    · refine List.pairwise_lt_range.imp_of_mem fun {k₁ k₂} _ _ hlt y₁ hy₁ y₂ hy₂ ↦ ?_
      rcases List.mem_map.mp hy₁ with ⟨u₁, hu₁, rfl⟩
      rcases List.mem_map.mp hy₂ with ⟨u₂, hu₂, rfl⟩
      have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hu₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hu₂)).2
      omega
  have hperm : ((bucketSortedRelevantChildren B p c).map c).Perm (sortedRelevantCosts B p c) := by
    rw [← Multiset.coe_eq_coe, sortedRelevantCosts, Multiset.sort_eq]
    have hcoe : ((bucketSortedRelevantChildren B p c : List V) : Multiset V) =
        (relevantChildren B p c).val := by
      rw [← hto, List.toFinset_val, List.dedup_eq_self.mpr hnodup]
    simp [← hcoe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hpw
    (Multiset.pairwise_sort _ _)

/-- Taking the first `j` vertices from the left-to-right cost groups gives a subset of
`relevantChildren B p c` of cardinality `j` whose net gain matches Equation (9)
(Section 6, lines 441 and 456–461). -/
theorem blockNetGain_bucketTake [DecidableEq V] (B : Finset V) (p : V) (c : V → ℕ) (x : ℕ)
    {j : ℕ} (hj : j ≤ (relevantChildren B p c).card) :
    let A := ((bucketSortedRelevantChildren B p c).take j).toFinset
    A ⊆ relevantChildren B p c ∧ A.card = j ∧
      blockNetGain c x A = ((j + x).choose 2 : ℤ) - (prefixCostSum B p c j : ℤ) := by
  have hnodup := nodup_bucketSortedRelevantChildren B p c
  have hto := toFinset_bucketSortedRelevantChildren B p c
  have hmap := map_bucketSortedRelevantChildren B p c
  have hlen : (bucketSortedRelevantChildren B p c).length = (relevantChildren B p c).card := by
    rw [← hto, List.toFinset_card_of_nodup hnodup]
  obtain ⟨hsub, hcard, hsum⟩ := toFinset_take_subset_card_sum c hnodup j
  rw [hto] at hsub
  rw [hlen, Nat.min_eq_left hj] at hcard
  rw [hmap, ← sum_range_getD_eq_sum_take] at hsum
  refine ⟨hsub, hcard, ?_⟩
  simp only [blockNetGain, hcard, prefixCostSum, ← Nat.cast_sum, hsum]

/-- **Section 6 Top-Down Block Recovery via Stored Optimal Index `j` (lines 441, 456–461)**:
If `0 ≤ j ≤ h` maximizes the Equation (9) objective $\binom{j + x}{2} - C_j$, then choosing the
first `j` vertices from the `s` cost groups yields an optimal child subset `A ⊆ B \ {p}` attaining
`dpBlock B p D₀ D₁ x`. -/
theorem blockChoiceValue_bucketTake_eq_dpBlock [DecidableEq V] {B : Finset V} {p : V}
    {D₀ D₁ : V → ℕ} {x j : ℕ} (hD : ∀ u ∈ B.erase p, D₁ u ≤ D₀ u) (hp : p ∈ B) (hx : x ≤ 1)
    (hj : j ≤ (relevantChildren B p (fun u ↦ D₀ u - D₁ u)).card)
    (hmax : ∀ j' ≤ (relevantChildren B p (fun u ↦ D₀ u - D₁ u)).card,
      ((j' + x).choose 2 : ℤ) - (prefixCostSum B p (fun u ↦ D₀ u - D₁ u) j' : ℤ) ≤
      ((j + x).choose 2 : ℤ) - (prefixCostSum B p (fun u ↦ D₀ u - D₁ u) j : ℤ)) :
    let c := fun u ↦ D₀ u - D₁ u
    let A := ((bucketSortedRelevantChildren B p c).take j).toFinset
    A ⊆ B.erase p ∧ blockChoiceValue B p D₀ D₁ x A = dpBlock B p D₀ D₁ x := by
  let c := fun u ↦ D₀ u - D₁ u
  obtain ⟨hsub_rel, _, hgain⟩ := blockNetGain_bucketTake B p c x hj
  have hsub : ((bucketSortedRelevantChildren B p c).take j).toFinset ⊆ B.erase p :=
    hsub_rel.trans (relevantChildren_subset_erase B p c)
  refine ⟨hsub, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [blockChoiceValue_cast_eq hD hsub x, hgain, eqn9_dpBlock hD hp hx]
  congr 1
  apply le_antisymm
  · apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨j', hj', rfl⟩
    exact hmax j' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))

end Papers.arxiv_2610_20510
