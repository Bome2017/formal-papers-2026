module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.PRAMUtil
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Pure Combinatorics of Cole's Pipelined Parallel Merge Sort

This module establishes the self-contained combinatorial invariants for Cole's (1988)
`O(k log k)`-work, `O(log k)`-depth CREW parallel merge sort (cited at `main.tex` L209–211,
L237–238):
- Exact strided sampling (`coleSample c L`, picking `L[c * j + (c - 1)]`) and rank scaling
  `rankOf (coleSample c L) x = rankOf L x / c`.
- The universal interval `GoodCover` invariant (`cnt B [lo, hi) ≤ 2 * cnt A [lo, hi) + 3`), its
  closure under merge + `coleSample 4`, and under completion transitions `4 → 2 → 1`.
- The bracket bound `hi - lo ≤ 5` enabling `O(1)`-depth CREW cross-ranking at every stage.
- The complete binary merge-tree schedule (`coleList`, `coleSup`) with closed-form power-of-2
  node sizes and exact completion at stage `3 * h`.

## Main definitions

- `coleLt`: strict total order comparator on `0..P-1` breaking ties stably by original index.
- `coleSample`: strided sub-list `L[c * j + (c - 1)]`.
- `coleMerge`: sorted merge of two lists under a Boolean comparator.
- `rankOf`: number of elements strictly less than `x` in a sorted list.
- `GoodCover`: Cole's 3-cover invariant on half-open intervals `[lo, hi)`.
- `coleList`, `coleSup`: recursive merge-tree schedule at stage `t`.

## Main results

- `rankOf_coleSample`: `rankOf lt (coleSample c L) x = rankOf lt L x / c`.
- `goodCover_coleSup`: `GoodCover` holds between consecutive stages `t` and `t + 1` at every node.
- `bracket_width_le_five`: every cross-ranking bracket has width `≤ 5`.
- `coleList_complete_mem`: at stage `3 * i`, each node holds all leaves of its subtree.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Strict total order comparator for stable sorting on `0..P-1` -/

/-- Stable strict total order comparator on `0..P-1` where items `< k` come first sorted by
`(keys a, a)` and padded dummy items `≥ k` follow in index order. -/
@[expose] def coleLt (k : ℕ) (keys : ℕ → ℕ) (a b : ℕ) : Bool :=
  if a < k then
    if b < k then
      decide (keys a < keys b ∨ (keys a = keys b ∧ a < b))
    else true
  else
    if b < k then false else decide (a < b)

/-- `coleLt` on two in-range indices `a < k, b < k`. -/
theorem coleLt_of_lt_of_lt {k : ℕ} {keys : ℕ → ℕ} {a b : ℕ} (ha : a < k) (hb : b < k) :
    coleLt k keys a b = decide (keys a < keys b ∨ (keys a = keys b ∧ a < b)) := by
  simp only [coleLt, ha, hb, ite_true]

/-- `coleLt` comparing an in-range index `a < k` with a padded index `¬ b < k`. -/
theorem coleLt_of_lt_of_ge {k : ℕ} {keys : ℕ → ℕ} {a b : ℕ} (ha : a < k) (hb : ¬ b < k) :
    coleLt k keys a b = true := by
  simp only [coleLt, ha, hb, ite_true, ite_false]

/-- `coleLt` comparing a padded index `¬ a < k` with an in-range index `b < k`. -/
theorem coleLt_of_ge_of_lt {k : ℕ} {keys : ℕ → ℕ} {a b : ℕ} (ha : ¬ a < k) (hb : b < k) :
    coleLt k keys a b = false := by
  simp only [coleLt, ha, hb, ite_true, ite_false]

/-- `coleLt` on two padded indices `¬ a < k, ¬ b < k`. -/
theorem coleLt_of_ge_of_ge {k : ℕ} {keys : ℕ → ℕ} {a b : ℕ} (ha : ¬ a < k) (hb : ¬ b < k) :
    coleLt k keys a b = decide (a < b) := by
  simp only [coleLt, ha, hb, ite_false]

/-- `coleLt` is irreflexive. -/
theorem coleLt_irrefl (k : ℕ) (keys : ℕ → ℕ) (a : ℕ) : coleLt k keys a a = false := by
  unfold coleLt; split_ifs <;> simp

/-- `coleLt` is asymmetric. -/
theorem coleLt_asymm {k : ℕ} {keys : ℕ → ℕ} {a b : ℕ}
    (h : coleLt k keys a b = true) : coleLt k keys b a = false := by
  unfold coleLt at h ⊢
  split_ifs at h ⊢ <;> simp at h ⊢ <;> omega

/-- `coleLt` is transitive. -/
theorem coleLt_trans {k : ℕ} {keys : ℕ → ℕ} {a b c : ℕ}
    (h₁ : coleLt k keys a b = true) (h₂ : coleLt k keys b c = true) :
    coleLt k keys a c = true := by
  unfold coleLt at h₁ h₂ ⊢
  split_ifs at h₁ h₂ ⊢ <;> simp at h₁ h₂ ⊢ <;> omega

/-- `coleLt` is trichotomous (total on distinct naturals). -/
theorem coleLt_total (k : ℕ) (keys : ℕ → ℕ) (a b : ℕ) :
    coleLt k keys a b = true ∨ a = b ∨ coleLt k keys b a = true := by
  unfold coleLt
  split_ifs <;> simp <;> omega

/-! ### Rank, strided sampling, and sorted merge under a strict total order -/

section StrictOrder

variable (lt : ℕ → ℕ → Bool)

/-- Number of elements `a ∈ L` with `lt a x = true`. -/
@[expose] def rankOf (L : List ℕ) (x : ℕ) : ℕ :=
  (L.filter (fun a ↦ lt a x)).length

/-- Strided sample picking `L[c * j + (c - 1)]` for `j < L.length / c` (returns `[]` if `c = 0`). -/
def coleSample (c : ℕ) (L : List ℕ) : List ℕ :=
  if hc : c = 0 then []
  else (List.range (L.length / c)).attach.map fun ⟨j, hj⟩ ↦
    L[c * j + (c - 1)]'(by
      rw [List.mem_range] at hj
      have h1 : (j + 1) * c ≤ L.length := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)).mp hj
      rw [add_mul, one_mul, mul_comm] at h1; omega)

/-- Length of `coleSample c L` is `L.length / c` for `c ≥ 1`. -/
theorem length_coleSample {c : ℕ} (hc : 1 ≤ c) (L : List ℕ) :
    (coleSample c L).length = L.length / c := by
  have hc0 : c ≠ 0 := by omega
  simp [coleSample, hc0]

/-- Indexing into `coleSample c L`. -/
theorem getElem_coleSample {c : ℕ} (hc : 1 ≤ c) (L : List ℕ) {j : ℕ}
    (hj : j < (coleSample c L).length) :
    (coleSample c L)[j]'hj = L[c * j + (c - 1)]'(by
      rw [length_coleSample hc] at hj
      have h1 : (j + 1) * c ≤ L.length := (Nat.le_div_iff_mul_le (by omega : 0 < c)).mp hj
      rw [add_mul, one_mul, mul_comm] at h1; omega) := by
  have hc0 : c ≠ 0 := by omega
  simp [coleSample, hc0]

/-- `coleSample 1 L = L`. -/
theorem coleSample_one (L : List ℕ) : coleSample 1 L = L := by
  apply List.ext_getElem
  · simp [length_coleSample (by omega : 1 ≤ 1)]
  · intro i h1 h2
    rw [getElem_coleSample (by omega : 1 ≤ 1)]
    simp

/-- `coleSample c L` preserves strict sortedness (`List.Pairwise (fun a b ↦ lt a b = true)`). -/
theorem pairwise_coleSample {c : ℕ} (hc : 1 ≤ c) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true)) :
    (coleSample c L).Pairwise (fun a b ↦ lt a b = true) := by
  rw [List.pairwise_iff_getElem] at hL ⊢
  intro i j hi hj hij
  rw [getElem_coleSample hc, getElem_coleSample hc]
  apply hL
  have h1 : c * i + c ≤ c * j := by
    have : c * (i + 1) ≤ c * j := Nat.mul_le_mul_left c hij
    rwa [mul_add, mul_one] at this
  omega

/-- Every element of `coleSample c L` belongs to `L`. -/
theorem mem_of_mem_coleSample {c : ℕ} (hc : 1 ≤ c) {L : List ℕ} {x : ℕ}
    (hx : x ∈ coleSample c L) : x ∈ L := by
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  rw [getElem_coleSample hc]
  exact List.getElem_mem _

/-- For a strictly sorted list `L`, `L[i] < x` holds iff `i < rankOf lt L x`. -/
theorem getElem_lt_iff_lt_rankOf
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true)) (x : ℕ) :
    ∀ (i : ℕ) (hi : i < L.length), lt (L[i]'hi) x = true ↔ i < rankOf lt L x := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    rw [List.pairwise_cons] at hL
    rcases hL with ⟨ha, ht⟩
    intro i hi
    by_cases hax : lt a x = true
    · have hr : rankOf lt (a :: t) x = rankOf lt t x + 1 := by
        simp [rankOf, hax]
      rw [hr]
      cases i with
      | zero => simp [hax]
      | succ i =>
        simp only [List.getElem_cons_succ, Nat.succ_lt_succ_iff]
        exact ih ht i (by simpa using hi)
    · have haxF : lt a x = false := Bool.eq_false_iff.mpr hax
      have hallF : ∀ y ∈ t, lt y x = false := fun y hy ↦ by
        have hay : lt a y = true := ha y hy
        rcases htotal a x with h1 | rfl | h2
        · exact absurd h1 hax
        · by_contra hne
          have hyx : lt y a = true := Bool.eq_true_of_not_eq_false hne
          have hself := htrans a y a hay hyx
          rw [hirrefl] at hself; cases hself
        · by_contra hne
          have hyx : lt y x = true := Bool.eq_true_of_not_eq_false hne
          have hself := htrans a y a hay (htrans y x a hyx h2)
          rw [hirrefl] at hself; cases hself
      have hr0 : rankOf lt (a :: t) x = 0 := by
        simp only [rankOf, List.filter_cons, haxF, Bool.false_eq_true, ite_false,
          List.length_eq_zero_iff]
        rw [List.filter_eq_nil_iff]
        intro y hy; simp [hallF y hy]
      rw [hr0]
      cases i with
      | zero => simp [haxF]
      | succ i =>
        simp only [List.getElem_cons_succ, Nat.not_lt_zero, iff_false]
        have hmem : t[i]'(by simpa using hi) ∈ t := List.getElem_mem _
        rw [hallF _ hmem]; decide

/-- `rankOf lt L x ≤ L.length`. -/
theorem rankOf_le_length (L : List ℕ) (x : ℕ) : rankOf lt L x ≤ L.length :=
  List.length_filter_le _ _

/-- Monotonicity of `rankOf` in `x`. -/
theorem rankOf_mono_of_lt
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) {L : List ℕ} {x y : ℕ}
    (hxy : lt x y = true) : rankOf lt L x ≤ rankOf lt L y := by
  induction L with
  | nil => simp [rankOf]
  | cons a t ih =>
    simp only [rankOf, List.filter_cons]
    by_cases hax : lt a x = true
    · have hay : lt a y = true := htrans a x y hax hxy
      simp only [hax, hay]
      exact Nat.succ_le_succ ih
    · have haxF : lt a x = false := Bool.eq_false_iff.mpr hax
      simp only [haxF]
      cases lt a y <;> simp [rankOf] at ih ⊢ <;> omega

/-- Exact rank of `L[i]` inside strictly sorted `L` is `i`. -/
theorem rankOf_getElem
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true))
    {i : ℕ} (hi : i < L.length) :
    rankOf lt L (L[i]'hi) = i := by
  have hiff := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hL (L[i]'hi)
  have hle : i ≤ rankOf lt L (L[i]'hi) := by
    by_contra hgt
    have hlt : rankOf lt L (L[i]'hi) < L.length := lt_trans (not_le.mp hgt) hi
    have h1 := (hiff (rankOf lt L (L[i]'hi)) hlt).mpr
    have h2 : lt (L[rankOf lt L (L[i]'hi)]'hlt) (L[i]'hi) = true :=
      List.pairwise_iff_getElem.mp hL _ _ hlt hi (not_le.mp hgt)
    have := (hiff _ hlt).mp h2
    omega
  have hge : rankOf lt L (L[i]'hi) ≤ i := by
    by_contra hgt
    have h1 := (hiff i hi).mpr (not_le.mp hgt)
    rw [hirrefl] at h1; cases h1
  omega

/-- Exact strided-sample rank formula: `rankOf lt (coleSample c L) x = rankOf lt L x / c`. -/
theorem rankOf_coleSample
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {c : ℕ} (hc : 1 ≤ c) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true)) (x : ℕ) :
    rankOf lt (coleSample c L) x = rankOf lt L x / c := by
  have hS := pairwise_coleSample lt hc hL
  have hiffS := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hS x
  have hiffL := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hL x
  have hlenS : (coleSample c L).length = L.length / c := length_coleSample hc L
  have hdivLe : rankOf lt L x / c ≤ (coleSample c L).length := by
    rw [hlenS]; exact Nat.div_le_div_right (rankOf_le_length lt L x)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj : rankOf lt (coleSample c L) x < (coleSample c L).length := lt_of_lt_of_le hlt hdivLe
    have hfalse : lt ((coleSample c L)[rankOf lt (coleSample c L) x]'hj) x = false := by
      by_contra hne2
      have := (hiffS _ hj).mp (Bool.eq_true_of_not_eq_false hne2)
      omega
    rw [getElem_coleSample hc] at hfalse
    have hidx : c * rankOf lt (coleSample c L) x + (c - 1) < rankOf lt L x := by
      have h1 : (rankOf lt (coleSample c L) x + 1) * c ≤ rankOf lt L x :=
        (Nat.le_div_iff_mul_le (by omega : 0 < c)).mp hlt
      rw [add_mul, one_mul, mul_comm] at h1; omega
    have htrue := (hiffL _ (lt_of_lt_of_le hidx (rankOf_le_length lt L x))).mpr hidx
    rw [htrue] at hfalse; cases hfalse
  · have hj : rankOf lt L x / c < (coleSample c L).length :=
      lt_of_lt_of_le hgt (rankOf_le_length _ _ _)
    have htrue := (hiffS _ hj).mpr hgt
    rw [getElem_coleSample hc] at htrue
    have hidx := (hiffL _ _).mp htrue
    have h1 : (rankOf lt L x / c + 1) * c ≤ rankOf lt L x := by
      rw [add_mul, one_mul, mul_comm]; omega
    have h2 : rankOf lt L x / c + 1 ≤ rankOf lt L x / c :=
      (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr h1
    omega

/-- Sorted merge of two lists under `lt`. -/
def coleMerge : List ℕ → List ℕ → List ℕ
  | [], B => B
  | A, [] => A
  | a :: as, b :: bs =>
    if lt a b then a :: coleMerge as (b :: bs)
    else b :: coleMerge (a :: as) bs

/-- `coleMerge` is a permutation of `A ++ B`. -/
theorem coleMerge_perm (A B : List ℕ) : (coleMerge lt A B).Perm (A ++ B) := by
  induction A generalizing B with
  | nil => simp [coleMerge]
  | cons a as iha =>
    induction B with
    | nil => simp [coleMerge]
    | cons b bs ihb =>
      simp only [coleMerge]
      split_ifs
      · exact List.Perm.cons a (iha (b :: bs))
      · exact (List.Perm.cons b ihb).trans
          (List.perm_middle.symm)

/-- Length of `coleMerge`. -/
theorem length_coleMerge (A B : List ℕ) : (coleMerge lt A B).length = A.length + B.length := by
  have := (coleMerge_perm lt A B).length_eq
  simpa using this

/-- `rankOf` is additive over `coleMerge`. -/
theorem rankOf_coleMerge (A B : List ℕ) (x : ℕ) :
    rankOf lt (coleMerge lt A B) x = rankOf lt A x + rankOf lt B x := by
  have h := ((coleMerge_perm lt A B).filter (fun a ↦ lt a x)).length_eq
  simpa [rankOf, List.filter_append] using h

/-- `coleMerge` of two strictly sorted disjoint lists is strictly sorted. -/
theorem pairwise_coleMerge
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {A B : List ℕ}
    (hA : A.Pairwise (fun a b ↦ lt a b = true))
    (hB : B.Pairwise (fun a b ↦ lt a b = true))
    (hDisj : ∀ x, x ∈ A → x ∉ B) :
    (coleMerge lt A B).Pairwise (fun a b ↦ lt a b = true) := by
  induction A generalizing B with
  | nil => simpa [coleMerge] using hB
  | cons a as iha =>
    induction B with
    | nil => simpa [coleMerge] using hA
    | cons b bs ihb =>
      rw [List.pairwise_cons] at hA hB
      simp only [coleMerge]
      split_ifs with hab
      · rw [List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_,
          iha hA.2 (List.pairwise_cons.mpr hB) (fun x hx ↦ hDisj x (List.mem_cons_of_mem a hx))⟩
        have hy' := (coleMerge_perm lt as (b :: bs)).subset hy
        rcases List.mem_append.mp hy' with h1 | h2
        · exact hA.1 y h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hab
          · exact htrans a b y hab (hB.1 y h2')
      · have hba : lt b a = true := by
          rcases htotal a b with h1 | rfl | h2
          · exact absurd h1 hab
          · exact absurd (List.mem_cons_self) (hDisj a List.mem_cons_self)
          · exact h2
        rw [List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, ihb hB.2 (fun x hx hxb ↦ hDisj x hx (List.mem_cons_of_mem b hxb))⟩
        have hy' := (coleMerge_perm lt (a :: as) bs).subset hy
        rcases List.mem_append.mp hy' with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact hba
          · exact htrans b a y hba (hA.1 y h1')
        · exact hB.1 y h2

/-! ### Universal interval count and Cole's `GoodCover` invariant -/

/-- Endpoint-extended lower rank: `none` means `0`. -/
@[expose] def optRankLo (L : List ℕ) : Option ℕ → ℕ
  | none => 0
  | some x => rankOf lt L x

@[simp] theorem optRankLo_none (L : List ℕ) : optRankLo lt L none = 0 := rfl
@[simp] theorem optRankLo_some (L : List ℕ) (x : ℕ) : optRankLo lt L (some x) = rankOf lt L x := rfl

/-- Endpoint-extended upper rank: `none` means `L.length`. -/
@[expose] def optRankHi (L : List ℕ) : Option ℕ → ℕ
  | none => L.length
  | some x => rankOf lt L x

@[simp] theorem optRankHi_none (L : List ℕ) : optRankHi lt L none = L.length := rfl
@[simp] theorem optRankHi_some (L : List ℕ) (x : ℕ) : optRankHi lt L (some x) = rankOf lt L x := rfl

/-- Number of elements of `L` in the half-open interval `[lo, hi)`. -/
@[expose] def intervalCnt (L : List ℕ) (lo hi : Option ℕ) : ℕ :=
  optRankHi lt L hi - optRankLo lt L lo

/-- Formula expressing `intervalCnt` as the difference of upper and lower extended ranks. -/
theorem intervalCnt_eq (L : List ℕ) (lo hi : Option ℕ) :
    intervalCnt lt L lo hi = optRankHi lt L hi - optRankLo lt L lo := rfl

/-- Cole's `3`-cover invariant on all half-open intervals `[lo, hi)`:
`intervalCnt B lo hi ≤ 2 * intervalCnt A lo hi + 3`. -/
@[expose] def GoodCover (A B : List ℕ) : Prop :=
  ∀ lo hi, intervalCnt lt B lo hi ≤ 2 * intervalCnt lt A lo hi + 3

/-- Exact strided-sampling interval count bounds: for `c ≥ 1` and strictly sorted `L`,
`c * cnt(sample c L) ≤ cnt(L) + (c - 1)` and `cnt(L) ≤ c * cnt(sample c L) + (c - 1)`. -/
theorem intervalCnt_coleSample_bounds
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {c : ℕ} (hc : 1 ≤ c) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true)) (lo hi : Option ℕ) :
    c * intervalCnt lt (coleSample c L) lo hi ≤ intervalCnt lt L lo hi + (c - 1) ∧
    intervalCnt lt L lo hi ≤ c * intervalCnt lt (coleSample c L) lo hi + (c - 1) := by
  have hLo : optRankLo lt (coleSample c L) lo = optRankLo lt L lo / c := by
    cases lo with
    | none => simp [optRankLo]
    | some x => exact rankOf_coleSample lt hirrefl htrans htotal hc hL x
  have hHi : optRankHi lt (coleSample c L) hi = optRankHi lt L hi / c := by
    cases hi with
    | none => simp [optRankHi, length_coleSample hc]
    | some x => exact rankOf_coleSample lt hirrefl htrans htotal hc hL x
  simp only [intervalCnt, hLo, hHi]
  set a := optRankLo lt L lo
  set b := optRankHi lt L hi
  by_cases hab : a ≤ b
  · have ha : a = c * (a / c) + a % c := (Nat.div_add_mod a c).symm
    have hb : b = c * (b / c) + b % c := (Nat.div_add_mod b c).symm
    have hma : a % c < c := Nat.mod_lt a (by omega)
    have hmb : b % c < c := Nat.mod_lt b (by omega)
    have hq : a / c ≤ b / c := Nat.div_le_div_right hab
    have hmul : c * (b / c - a / c) = c * (b / c) - c * (a / c) := Nat.mul_sub _ _ _
    have hle : c * (a / c) ≤ c * (b / c) := Nat.mul_le_mul_left c hq
    omega
  · have hq : b / c ≤ a / c := Nat.div_le_div_right (le_of_not_ge hab)
    have h1 : b - a = 0 := by omega
    have h2 : b / c - a / c = 0 := by omega
    rw [h1, h2]; omega

/-- Base case: `[]` is a `GoodCover` of any list of length `≤ 3`. -/
theorem goodCover_nil {B : List ℕ} (hB : B.length ≤ 3) : GoodCover lt [] B := by
  intro lo hi
  have hhi : optRankHi lt B hi ≤ B.length := by
    cases hi with
    | none => exact le_refl _
    | some x => exact rankOf_le_length lt B x
  dsimp [intervalCnt]; omega

/-- `intervalCnt` is additive on `coleMerge` whenever `optRankLo ≤ optRankHi`. -/
theorem intervalCnt_coleMerge_le (A B : List ℕ) (lo hi : Option ℕ) :
    intervalCnt lt (coleMerge lt A B) lo hi ≤ intervalCnt lt A lo hi + intervalCnt lt B lo hi := by
  have hLo : optRankLo lt (coleMerge lt A B) lo = optRankLo lt A lo + optRankLo lt B lo := by
    cases lo with
    | none => simp [optRankLo]
    | some x => exact rankOf_coleMerge lt A B x
  have hHi : optRankHi lt (coleMerge lt A B) hi = optRankHi lt A hi + optRankHi lt B hi := by
    cases hi with
    | none => simp [optRankHi, length_coleMerge]
    | some x => exact rankOf_coleMerge lt A B x
  simp only [intervalCnt, hLo, hHi]; omega

/-- `intervalCnt` is exact on `coleMerge` when `lo < hi` (or endpoints `none`). -/
theorem intervalCnt_coleMerge_ge
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) (A B : List ℕ)
    (lo hi : Option ℕ) :
    intervalCnt lt A lo hi + intervalCnt lt B lo hi ≤ intervalCnt lt (coleMerge lt A B) lo hi ∨
    intervalCnt lt (coleMerge lt A B) lo hi = 0 := by
  have hLo : optRankLo lt (coleMerge lt A B) lo = optRankLo lt A lo + optRankLo lt B lo := by
    cases lo with
    | none => simp [optRankLo]
    | some x => exact rankOf_coleMerge lt A B x
  have hHi : optRankHi lt (coleMerge lt A B) hi = optRankHi lt A hi + optRankHi lt B hi := by
    cases hi with
    | none => simp [optRankHi, length_coleMerge]
    | some x => exact rankOf_coleMerge lt A B x
  simp only [intervalCnt, hLo, hHi]
  cases lo with
  | none =>
    simp only [optRankLo, Nat.add_zero, Nat.sub_zero]; left; exact le_refl _
  | some x =>
    cases hi with
    | none =>
      simp only [optRankLo, optRankHi]
      have h1 := rankOf_le_length lt A x
      have h2 := rankOf_le_length lt B x
      left; omega
    | some y =>
      simp only [optRankLo, optRankHi]
      rcases htotal x y with hxy | rfl | hyx
      · have h1 := rankOf_mono_of_lt lt htrans (L := A) hxy
        have h2 := rankOf_mono_of_lt lt htrans (L := B) hxy
        left; omega
      · right; omega
      · have h1 := rankOf_mono_of_lt lt htrans (L := A) hyx
        have h2 := rankOf_mono_of_lt lt htrans (L := B) hyx
        right; omega

/-- Merge + `sample 4` preserves `GoodCover`! -/
theorem goodCover_sample4_merge
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {A₁ B₁ A₂ B₂ : List ℕ}
    (hA₁ : A₁.Pairwise (fun a b ↦ lt a b = true))
    (hA₂ : A₂.Pairwise (fun a b ↦ lt a b = true))
    (hB₁ : B₁.Pairwise (fun a b ↦ lt a b = true))
    (hB₂ : B₂.Pairwise (fun a b ↦ lt a b = true))
    (hDisjA : ∀ x, x ∈ A₁ → x ∉ A₂)
    (hDisjB : ∀ x, x ∈ B₁ → x ∉ B₂)
    (h1 : GoodCover lt A₁ B₁) (h2 : GoodCover lt A₂ B₂) :
    GoodCover lt (coleSample 4 (coleMerge lt A₁ A₂)) (coleSample 4 (coleMerge lt B₁ B₂)) := by
  have hMA := pairwise_coleMerge lt htrans htotal hA₁ hA₂ hDisjA
  have hMB := pairwise_coleMerge lt htrans htotal hB₁ hB₂ hDisjB
  intro lo hi
  have hSA := intervalCnt_coleSample_bounds lt hirrefl htrans htotal (by omega : 1 ≤ 4) hMA lo hi
  have hSB := intervalCnt_coleSample_bounds lt hirrefl htrans htotal (by omega : 1 ≤ 4) hMB lo hi
  have hBle := intervalCnt_coleMerge_le lt B₁ B₂ lo hi
  rcases intervalCnt_coleMerge_ge lt htrans htotal A₁ A₂ lo hi with hAge | hA0
  · have hc1 := h1 lo hi
    have hc2 := h2 lo hi
    omega
  · -- When `intervalCnt (merge A₁ A₂) lo hi = 0`, `intervalCnt (merge B₁ B₂) lo hi ≤ 6`.
    have hB0 : intervalCnt lt (coleMerge lt B₁ B₂) lo hi ≤ 6 := by
      cases lo with
      | none =>
        cases hi with
        | none =>
          simp only [intervalCnt, optRankLo, optRankHi, Nat.sub_zero, length_coleMerge] at hA0 hBle
          have hA1z : A₁.length = 0 := by omega
          have hA2z : A₂.length = 0 := by omega
          have hc1 := h1 none none; have hc2 := h2 none none
          simp only [intervalCnt, optRankLo, optRankHi, Nat.sub_zero, hA1z, hA2z] at hc1 hc2
          simp only [intervalCnt, optRankLo, optRankHi, Nat.sub_zero, length_coleMerge]
          omega
        | some y =>
          have hc1 := h1 none (some y); have hc2 := h2 none (some y)
          simp only [intervalCnt, optRankLo, optRankHi, Nat.sub_zero,
            rankOf_coleMerge] at hA0 hc1 hc2 ⊢
          omega
      | some x =>
        cases hi with
        | none =>
          have hc1 := h1 (some x) none; have hc2 := h2 (some x) none
          simp only [intervalCnt, optRankLo, optRankHi, length_coleMerge,
            rankOf_coleMerge] at hA0 hc1 hc2 hBle ⊢
          have hle1 := rankOf_le_length lt A₁ x
          have hle2 := rankOf_le_length lt A₂ x
          omega
        | some y =>
          rcases htotal x y with hxy | rfl | hyx
          · have h1m := rankOf_mono_of_lt lt htrans (L := A₁) hxy
            have h2m := rankOf_mono_of_lt lt htrans (L := A₂) hxy
            have hc1 := h1 (some x) (some y); have hc2 := h2 (some x) (some y)
            simp only [intervalCnt, optRankLo, optRankHi, rankOf_coleMerge] at hA0 hc1 hc2 hBle ⊢
            omega
          · simp [intervalCnt, optRankLo, optRankHi]
          · have h1m := rankOf_mono_of_lt lt htrans (L := B₁) hyx
            have h2m := rankOf_mono_of_lt lt htrans (L := B₂) hyx
            simp only [intervalCnt, optRankLo, optRankHi, rankOf_coleMerge]; omega
    omega

/-- Completion transition `sample 4 → sample 2` satisfies `GoodCover`. -/
theorem goodCover_sample4_sample2
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true)) :
    GoodCover lt (coleSample 4 L) (coleSample 2 L) := by
  intro lo hi
  have h4 := intervalCnt_coleSample_bounds lt hirrefl htrans htotal (by omega : 1 ≤ 4) hL lo hi
  have h2 := intervalCnt_coleSample_bounds lt hirrefl htrans htotal (by omega : 1 ≤ 2) hL lo hi
  omega

/-- Completion transition `sample 2 → sample 1 (= L)` satisfies `GoodCover`. -/
theorem goodCover_sample2_self
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {L : List ℕ}
    (hL : L.Pairwise (fun a b ↦ lt a b = true)) :
    GoodCover lt (coleSample 2 L) L := by
  intro lo hi
  have h2 := intervalCnt_coleSample_bounds lt hirrefl htrans htotal (by omega : 1 ≤ 2) hL lo hi
  omega

/-- Key `O(1)`-depth bracket theorem: if `GoodCover lt A B` holds and `A ⊆ M` (both strictly
sorted), then for any `k ≤ M.length`, the bracket `[lo, hi)` in `B` bounded by `M[k - 1]` and
`M[k]` has width `hi - lo ≤ 5`! -/
theorem bracket_width_le_five
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) {A B M : List ℕ}
    (hA : A.Pairwise (fun a b ↦ lt a b = true))
    (hM : M.Pairwise (fun a b ↦ lt a b = true))
    (hSub : ∀ a ∈ A, a ∈ M)
    (hCov : GoodCover lt A B) (k : ℕ) (hk : k ≤ M.length) :
    let lo : Option ℕ := if h0 : 0 < k then some (M[k - 1]'(by omega)) else none
    let hi : Option ℕ := if hlt : k < M.length then some (M[k]'hlt) else none
    intervalCnt lt B lo hi ≤ 5 := by
  intro lo hi
  have hAint : intervalCnt lt A lo hi ≤ 1 := by
    by_cases h0 : 0 < k <;> by_cases hlt : k < M.length
    · simp only [lo, hi, h0, hlt, dite_true, intervalCnt, optRankLo, optRankHi]
      set x := M[k - 1]'(by omega)
      set y := M[k]'hlt
      by_contra hgt
      have hr2 : rankOf lt A x + 1 < rankOf lt A y := by omega
      have hrl1 : rankOf lt A x < A.length :=
        lt_of_lt_of_le (by omega) (rankOf_le_length lt A y)
      have hrl2 : rankOf lt A x + 1 < A.length :=
        lt_of_lt_of_le hr2 (rankOf_le_length lt A y)
      set a₁ := A[rankOf lt A x]'hrl1
      set a₂ := A[rankOf lt A x + 1]'hrl2
      have hiffA := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hA
      have ha₁Ge : ¬ lt a₁ x = true := by
        intro h; have := (hiffA x _ hrl1).mp h; omega
      have ha₂Lt : lt a₂ y = true := (hiffA y _ hrl2).mpr hr2
      have ha₁₂ : lt a₁ a₂ = true :=
        List.pairwise_iff_getElem.mp hA _ _ hrl1 hrl2 (Nat.lt_succ_self _)
      rcases List.mem_iff_getElem.mp (hSub a₁ (List.getElem_mem hrl1)) with ⟨i₁, hi₁, hM₁⟩
      rcases List.mem_iff_getElem.mp (hSub a₂ (List.getElem_mem hrl2)) with ⟨i₂, hi₂, hM₂⟩
      have hiffM := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hM
      have hrM₁ : k - 1 ≤ i₁ := by
        by_contra hlt1
        have := List.pairwise_iff_getElem.mp hM i₁ (k - 1) hi₁ (by omega) (by omega)
        rw [hM₁] at this; exact ha₁Ge this
      have hrM₂ : i₂ < k := by
        have hlt2 : lt (M[i₂]'hi₂) y = true := hM₂.symm ▸ ha₂Lt
        have hrk : rankOf lt M y = k := rankOf_getElem lt hirrefl htrans htotal hM hlt
        have := (hiffM y i₂ hi₂).mp hlt2; omega
      have h12 : i₁ < i₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt'
        · rw [hM₁] at hM₂; rw [hM₂, hirrefl] at ha₁₂; cases ha₁₂
        · have hba := List.pairwise_iff_getElem.mp hM i₂ i₁ hi₂ hi₁ hgt'
          rw [hM₁, hM₂] at hba
          have hself := htrans a₁ a₂ a₁ ha₁₂ hba
          rw [hirrefl] at hself; cases hself
      omega
    · have hkEq : k = M.length := by omega
      simp only [lo, hi, h0, hlt, dite_true, dite_false, intervalCnt, optRankLo, optRankHi]
      set x := M[k - 1]'(by omega)
      by_contra hgt
      have hrl1 : rankOf lt A x < A.length := by omega
      have hrl2 : rankOf lt A x + 1 < A.length := by omega
      set a₁ := A[rankOf lt A x]'hrl1
      set a₂ := A[rankOf lt A x + 1]'hrl2
      have hiffA := getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hA
      have ha₁Ge : ¬ lt a₁ x = true := by
        intro h; have := (hiffA x _ hrl1).mp h; omega
      have ha₁₂ : lt a₁ a₂ = true :=
        List.pairwise_iff_getElem.mp hA _ _ hrl1 hrl2 (Nat.lt_succ_self _)
      rcases List.mem_iff_getElem.mp (hSub a₁ (List.getElem_mem hrl1)) with ⟨i₁, hi₁, hM₁⟩
      rcases List.mem_iff_getElem.mp (hSub a₂ (List.getElem_mem hrl2)) with ⟨i₂, hi₂, hM₂⟩
      have hrM₁ : k - 1 ≤ i₁ := by
        by_contra hlt1
        have := List.pairwise_iff_getElem.mp hM i₁ (k - 1) hi₁ (by omega) (by omega)
        rw [hM₁] at this; exact ha₁Ge this
      have h12 : i₁ < i₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt'
        · rw [hM₁] at hM₂; rw [hM₂, hirrefl] at ha₁₂; cases ha₁₂
        · have hba := List.pairwise_iff_getElem.mp hM i₂ i₁ hi₂ hi₁ hgt'
          rw [hM₁, hM₂] at hba
          have hself := htrans a₁ a₂ a₁ ha₁₂ hba
          rw [hirrefl] at hself; cases hself
      omega
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [lo, hi, h0, hlt, dite_true, dite_false, intervalCnt, optRankLo, optRankHi,
        Nat.sub_zero]
      set y := M[0]'hlt
      by_contra hgt
      have hrl : 0 < A.length := lt_of_lt_of_le (by omega) (rankOf_le_length lt A y)
      have ha0Lt : lt (A[0]'hrl) y = true :=
        (getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hA y 0 hrl).mpr (by omega)
      rcases List.mem_iff_getElem.mp (hSub _ (List.getElem_mem hrl)) with ⟨i₀, hi₀, hM₀⟩
      have hr0 : rankOf lt M y = 0 := rankOf_getElem lt hirrefl htrans htotal hM hlt
      have := (getElem_lt_iff_lt_rankOf lt hirrefl htrans htotal hM y i₀ hi₀).mp (hM₀.symm ▸ ha0Lt)
      omega
    · have hM0 : M.length = 0 := by omega
      have hA0 : A.length = 0 := by
        cases hAe : A with
        | nil => rfl
        | cons a _ =>
          have hm := hSub a (hAe ▸ List.mem_cons_self)
          have hlen := List.length_pos_of_mem hm; omega
      simp only [lo, hi, h0, hlt, dite_false, intervalCnt, optRankLo, optRankHi, hA0]; omega
  have hc := hCov lo hi
  omega

/-! ### Complete binary merge-tree schedule (`coleList`, `coleSup`) -/

/-- Exact closed-form size of `coleList` at height `i` and stage `t`. -/
@[expose] def coleListSize (i t : ℕ) : ℕ :=
  if i = 0 then 1
  else if t ≤ 2 * i then 0
  else 2 ^ min i (t - 2 * i)

/-- Piecewise formula for `coleListSize`. -/
theorem coleListSize_eq_if (i t : ℕ) :
    coleListSize i t =
      if i = 0 then 1 else if t ≤ 2 * i then 0 else 2 ^ min i (t - 2 * i) := rfl

/-- Exact closed-form size of `coleSup` sent from height `i` at stage `t`. -/
@[expose] def coleSupSize (i t : ℕ) : ℕ :=
  if t ≤ 2 * i + 2 then 0
  else 2 ^ min i (t - 2 * i - 3)

/-- Piecewise formula for `coleSupSize`. -/
theorem coleSupSize_eq_if (i t : ℕ) :
    coleSupSize i t = if t ≤ 2 * i + 2 then 0 else 2 ^ min i (t - 2 * i - 3) := rfl

/-- Stride `c ∈ {4, 2, 1}` used by a height-`i` node to sample `coleSup` at stage `t`
from `coleList` at stage `t - 1`. -/
@[expose] def coleStride (i t : ℕ) : ℕ :=
  if t ≤ 3 * i + 1 then 4
  else if t = 3 * i + 2 then 2
  else 1

/-- Piecewise formula for `coleStride`. -/
theorem coleStride_eq_if (i t : ℕ) :
    coleStride i t = if t ≤ 3 * i + 1 then 4 else if t = 3 * i + 2 then 2 else 1 := rfl

/-- `coleStride i t ≤ 4` for all `i, t`. -/
theorem coleStride_le_four (i t : ℕ) : coleStride i t ≤ 4 := by
  unfold coleStride; split_ifs <;> omega

/-- `coleStride i t` is always in `{1, 2, 4}` (hence `≥ 1`). -/
theorem coleStride_pos (i t : ℕ) : 1 ≤ coleStride i t := by
  unfold coleStride; split_ifs <;> omega

/-- `coleListSize i (t - 1) / coleStride i t = coleSupSize i t` for all `i` and `t ≥ 1`
with `t ≤ 3 * i + 3`. -/
theorem coleListSize_div_stride {i t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 3 * i + 3) :
    coleListSize i (t - 1) / coleStride i t = coleSupSize i t := by
  unfold coleListSize coleStride coleSupSize
  by_cases hi0 : i = 0
  · subst hi0
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · by_cases hsmall : t ≤ 2 * i + 2
    · have h1 : t ≤ 3 * i + 1 := by omega
      simp only [hi0, ite_false, hsmall, ite_true, h1]
      by_cases h2 : t - 1 ≤ 2 * i
      · simp [h2]
      · have htEq : t = 2 * i + 2 := by omega
        have hm : min i (t - 1 - 2 * i) = 1 := by omega
        simp [h2, hm]
    · by_cases hmid : t ≤ 3 * i + 1
      · have hnot : ¬ t - 1 ≤ 2 * i := by omega
        have hm1 : min i (t - 1 - 2 * i) = t - 2 * i - 1 := by omega
        have hm2 : min i (t - 2 * i - 3) = t - 2 * i - 3 := by omega
        simp only [hi0, ite_false, hsmall, hmid, ite_true, hnot, hm1, hm2]
        have hpow : 2 ^ (t - 2 * i - 1) = 2 ^ (t - 2 * i - 3) * 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
        rw [hpow, Nat.mul_div_cancel _ (by omega)]
      · by_cases h2 : t = 3 * i + 2
        · subst h2
          have hnot : ¬ 3 * i + 2 - 1 ≤ 2 * i := by omega
          have hm1 : min i (3 * i + 2 - 1 - 2 * i) = i := by omega
          have hm2 : min i (3 * i + 2 - 2 * i - 3) = i - 1 := by omega
          simp only [hi0, ite_false, hsmall, hmid, ite_true, hnot, hm1, hm2]
          have hpow : 2 ^ i = 2 ^ (i - 1) * 2 := by
            rw [← pow_succ]; exact congrArg (2 ^ ·) (by omega)
          rw [hpow, Nat.mul_div_cancel _ (by omega)]
        · have ht3 : t = 3 * i + 3 := by omega
          have hnot : ¬ t - 1 ≤ 2 * i := by omega
          have hm1 : min i (t - 1 - 2 * i) = i := by omega
          have hm2 : min i (t - 2 * i - 3) = i := by omega
          simp only [hi0, ite_false, hsmall, hmid, h2, hnot, hm1, hm2, Nat.div_one]

/-- Exact size sum of two child samples equals parent list size. -/
theorem coleSupSize_add_self {i t : ℕ} (ht : t ≤ 3 * (i + 1)) :
    coleSupSize i t + coleSupSize i t = coleListSize (i + 1) t := by
  unfold coleSupSize coleListSize
  by_cases h : t ≤ 2 * (i + 1)
  · have h' : t ≤ 2 * i + 2 := by omega
    simp [h, h']
  · have h' : ¬ t ≤ 2 * i + 2 := by omega
    have hm1 : min i (t - 2 * i - 3) = t - 2 * i - 3 := by omega
    have hm2 : min (i + 1) (t - 2 * (i + 1)) = t - 2 * i - 2 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, h, h', hm1, hm2]
    have : 2 ^ (t - 2 * i - 2) = 2 ^ (t - 2 * i - 3) * 2 := by
      rw [← pow_succ]; exact congrArg (2 ^ ·) (by omega)
    omega

/-- Sorted merge-tree node list `coleList lt h i localIdx t` for the `localIdx`-th node
at height `i` (`0 ≤ localIdx < 2^(h - i)`) at stage `t`.
Defined by structural recursion on `i` (bottom-up)! -/
def coleList (i localIdx t : ℕ) : List ℕ :=
  match i with
  | 0 => [localIdx]
  | i + 1 =>
    if t = 0 then []
    else if t ≤ 3 * (i + 1) then
      coleMerge lt
        (coleSample (coleStride i t) (coleList i (2 * localIdx) (t - 1)))
        (coleSample (coleStride i t) (coleList i (2 * localIdx + 1) (t - 1)))
    else coleList (i + 1) localIdx (3 * (i + 1))

/-- Sample sent upward by node `(i, localIdx)` at stage `t ≥ 1`. -/
def coleSup (i localIdx t : ℕ) : List ℕ :=
  if t = 0 then []
  else coleSample (coleStride i t) (coleList lt i localIdx (t - 1))

/-- Exact length of `coleList lt i localIdx t`. -/
theorem length_coleList (i localIdx t : ℕ) :
    (coleList lt i localIdx t).length = coleListSize i t := by
  induction i generalizing localIdx t with
  | zero => simp [coleList, coleListSize]
  | succ i ih =>
    unfold coleList
    by_cases ht0 : t = 0
    · simp [ht0, coleListSize]
    · by_cases htle : t ≤ 3 * (i + 1)
      · simp only [ht0, htle, ite_false, ite_true, length_coleMerge,
          length_coleSample (coleStride_pos i t), ih]
        rw [coleListSize_div_stride (by omega) (by omega), coleSupSize_add_self htle]
      · simp only [ht0, htle, ite_false]
        have hEq : coleListSize (i + 1) (3 * (i + 1)) = coleListSize (i + 1) t := by
          unfold coleListSize
          have h1 : ¬ 3 * (i + 1) ≤ 2 * (i + 1) := by omega
          have h2 : ¬ t ≤ 2 * (i + 1) := by omega
          have hm1 : min (i + 1) (3 * (i + 1) - 2 * (i + 1)) = i + 1 := by omega
          have hm2 : min (i + 1) (t - 2 * (i + 1)) = i + 1 := by omega
          simp [h1, h2, hm1, hm2]
        rw [← hEq]
        -- Unfold one step at t = 3 * (i + 1)
        unfold coleList
        have h3ne : 3 * (i + 1) ≠ 0 := by omega
        simp only [h3ne, le_refl, ite_false, ite_true, length_coleMerge,
          length_coleSample (coleStride_pos i (3 * (i + 1))), ih]
        rw [coleListSize_div_stride (by omega) (by omega), coleSupSize_add_self (le_refl _)]

/-- Every element of `coleList lt i localIdx t` lies in the subtree leaf range
`[localIdx * 2^i, (localIdx + 1) * 2^i)`. -/
theorem mem_coleList_range {i localIdx t x : ℕ} (hx : x ∈ coleList lt i localIdx t) :
    localIdx * 2 ^ i ≤ x ∧ x < (localIdx + 1) * 2 ^ i := by
  induction i generalizing localIdx t with
  | zero =>
    simp only [coleList, List.mem_singleton] at hx
    subst hx; simp
  | succ i ih =>
    have hpowL : 2 * localIdx * 2 ^ i = localIdx * 2 ^ (i + 1) := by rw [pow_succ]; ring
    have hpowM : (2 * localIdx + 1) * 2 ^ i = localIdx * 2 ^ (i + 1) + 2 ^ i := by
      rw [pow_succ]; ring
    have hpowR : (2 * localIdx + 1 + 1) * 2 ^ i = (localIdx + 1) * 2 ^ (i + 1) := by
      rw [pow_succ]; ring
    have hpowStep : (localIdx + 1) * 2 ^ (i + 1) = localIdx * 2 ^ (i + 1) + 2 ^ i + 2 ^ i := by
      rw [pow_succ]; ring
    unfold coleList at hx
    split_ifs at hx with ht0 htle
    · simp at hx
    · have hmem := (coleMerge_perm lt _ _).subset hx
      rcases List.mem_append.mp hmem with hL | hR
      · have h := ih (mem_of_mem_coleSample (coleStride_pos i t) hL)
        rw [hpowL, hpowM] at h; omega
      · have h := ih (mem_of_mem_coleSample (coleStride_pos i t) hR)
        rw [hpowM, hpowR] at h; omega
    · unfold coleList at hx
      have h3ne : 3 * (i + 1) ≠ 0 := by omega
      simp only [h3ne, le_refl, ite_false, ite_true] at hx
      have hmem := (coleMerge_perm lt _ _).subset hx
      rcases List.mem_append.mp hmem with hL | hR
      · have h := ih (mem_of_mem_coleSample (coleStride_pos i (3 * (i + 1))) hL)
        rw [hpowL, hpowM] at h; omega
      · have h := ih (mem_of_mem_coleSample (coleStride_pos i (3 * (i + 1))) hR)
        rw [hpowM, hpowR] at h; omega

/-- Disjointness of sibling `coleList`s. -/
theorem coleList_disjoint_children (i localIdx t₁ t₂ : ℕ) :
    ∀ x, x ∈ coleList lt i (2 * localIdx) t₁ → x ∉ coleList lt i (2 * localIdx + 1) t₂ := by
  intro x h1 h2
  have r1 := mem_coleList_range lt h1
  have r2 := mem_coleList_range lt h2
  omega

/-- Every `coleList lt i localIdx t` is strictly sorted under `lt`. -/
theorem pairwise_coleList
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true) (i localIdx t : ℕ) :
    (coleList lt i localIdx t).Pairwise (fun a b ↦ lt a b = true) := by
  induction i generalizing localIdx t with
  | zero => simp [coleList]
  | succ i ih =>
    unfold coleList
    split_ifs with ht0 htle
    · simp
    · exact pairwise_coleMerge lt htrans htotal
        (pairwise_coleSample lt (coleStride_pos i t) (ih _ _))
        (pairwise_coleSample lt (coleStride_pos i t) (ih _ _))
        (fun x hx1 hx2 ↦ coleList_disjoint_children lt i localIdx (t - 1) (t - 1) x
          (mem_of_mem_coleSample (coleStride_pos i t) hx1)
          (mem_of_mem_coleSample (coleStride_pos i t) hx2))
    · unfold coleList
      have h3ne : 3 * (i + 1) ≠ 0 := by omega
      simp only [h3ne, le_refl, ite_false, ite_true]
      exact pairwise_coleMerge lt htrans htotal
        (pairwise_coleSample lt (coleStride_pos i (3 * (i + 1))) (ih _ _))
        (pairwise_coleSample lt (coleStride_pos i (3 * (i + 1))) (ih _ _))
        (fun x hx1 hx2 ↦ coleList_disjoint_children lt i localIdx _ _ x
          (mem_of_mem_coleSample (coleStride_pos i _) hx1)
          (mem_of_mem_coleSample (coleStride_pos i _) hx2))

/-- Exact `GoodCover` between consecutive samples `coleSup lt i localIdx t` and
`coleSup lt i localIdx (t + 1)` for EVERY height `i`, node `localIdx`, and stage `t` with
`t + 1 ≤ 3 * i + 3`! -/
theorem goodCover_coleSup
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    (i localIdx t : ℕ) (ht : t + 1 ≤ 3 * i + 3) :
    GoodCover lt (coleSup lt i localIdx t) (coleSup lt i localIdx (t + 1)) := by
  induction i generalizing localIdx t with
  | zero =>
    have hA0 : (coleSup lt 0 localIdx t).length = 0 := by
      unfold coleSup
      split_ifs with ht0
      · rfl
      · rw [length_coleSample (coleStride_pos 0 t), length_coleList]
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl <;> decide
    have hBlen : (coleSup lt 0 localIdx (t + 1)).length ≤ 3 := by
      simp only [coleSup, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        length_coleSample (coleStride_pos 0 (t + 1)), length_coleList]
      simp only [coleListSize, ite_true]
      have := Nat.div_le_self 1 (coleStride 0 (t + 1))
      omega
    rw [List.eq_nil_of_length_eq_zero hA0]
    exact goodCover_nil lt hBlen
  | succ i ih =>
    -- Case split on whether `t + 1` is empty/small (`≤ 2*(i+1)+2`), mid (`≤ 3*(i+1)+1`),
    -- `3*(i+1)+2`, or `3*(i+1)+3`
    by_cases hsmall : t + 1 ≤ 2 * (i + 1) + 2
    · have hlenB : (coleSup lt (i + 1) localIdx (t + 1)).length = 0 := by
        simp only [coleSup, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          length_coleSample (coleStride_pos (i + 1) (t + 1)), length_coleList,
          coleListSize_div_stride (by omega : 1 ≤ t + 1) ht]
        simp [coleSupSize, hsmall]
      have hBnil : coleSup lt (i + 1) localIdx (t + 1) = [] := List.eq_nil_of_length_eq_zero hlenB
      rw [hBnil]; intro lo hi; cases hi <;> simp [intervalCnt, optRankHi, optRankLo, rankOf]
    · by_cases hfirst : t + 1 = 2 * (i + 1) + 3
      · have hlenA : (coleSup lt (i + 1) localIdx t).length = 0 := by
          unfold coleSup
          split_ifs with ht0
          · rfl
          · rw [length_coleSample (coleStride_pos (i + 1) t), length_coleList,
              coleListSize_div_stride (by omega) (by omega)]
            simp [coleSupSize, show t ≤ 2 * (i + 1) + 2 by omega]
        have hlenB : (coleSup lt (i + 1) localIdx (t + 1)).length ≤ 3 := by
          simp only [coleSup, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
            length_coleSample (coleStride_pos (i + 1) (t + 1)), length_coleList,
            coleListSize_div_stride (by omega : 1 ≤ t + 1) ht]
          simp [coleSupSize, hfirst]
        rw [List.eq_nil_of_length_eq_zero hlenA]
        exact goodCover_nil lt hlenB
      · by_cases hmid : t + 1 ≤ 3 * (i + 1) + 1
        · -- Both `t` and `t + 1` use `sample 4` of `coleList (i + 1) localIdx (t - 1)` and `t`!
          have htGt1 : 2 ≤ t := by omega
          have hstA : coleStride (i + 1) t = 4 := by
            unfold coleStride; simp [show t ≤ 3 * (i + 1) + 1 by omega]
          have hstB : coleStride (i + 1) (t + 1) = 4 := by unfold coleStride; simp [hmid]
          have hLA : coleList lt (i + 1) localIdx (t - 1) =
              coleMerge lt (coleSup lt i (2 * localIdx) (t - 1))
                (coleSup lt i (2 * localIdx + 1) (t - 1)) := by
            unfold coleList coleSup
            have h1 : t - 1 ≠ 0 := by omega
            have h2 : t - 1 ≤ 3 * (i + 1) := by omega
            simp [h1, h2]
          have hLB : coleList lt (i + 1) localIdx t =
              coleMerge lt (coleSup lt i (2 * localIdx) t)
                (coleSup lt i (2 * localIdx + 1) t) := by
            unfold coleList coleSup
            have h1 : t ≠ 0 := by omega
            have h2 : t ≤ 3 * (i + 1) := by omega
            simp [h1, h2]
          have hAeq : coleSup lt (i + 1) localIdx t =
              coleSample 4 (coleMerge lt (coleSup lt i (2 * localIdx) (t - 1))
                (coleSup lt i (2 * localIdx + 1) (t - 1))) := by
            conv_lhs => unfold coleSup
            simp only [show t ≠ 0 by omega, ite_false, hstA, hLA]
          have hBeq : coleSup lt (i + 1) localIdx (t + 1) =
              coleSample 4 (coleMerge lt (coleSup lt i (2 * localIdx) t)
                (coleSup lt i (2 * localIdx + 1) t)) := by
            conv_lhs => unfold coleSup
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
              Nat.add_sub_cancel, hstB, hLB]
          rw [hAeq, hBeq]
          have hSupPw : ∀ idx s, (coleSup lt i idx s).Pairwise (fun a b ↦ lt a b = true) :=
            fun idx s ↦ by
              unfold coleSup; split_ifs
              · simp
              · exact pairwise_coleSample lt (coleStride_pos i s)
                  (pairwise_coleList lt htrans htotal _ _ _)
          have hSupDisj : ∀ s x, x ∈ coleSup lt i (2 * localIdx) s →
              x ∉ coleSup lt i (2 * localIdx + 1) s := fun s x h1 h2 ↦ by
            unfold coleSup at h1 h2
            split_ifs at h1 h2
            · simp at h1
            · exact coleList_disjoint_children lt i localIdx (s - 1) (s - 1) x
                (mem_of_mem_coleSample (coleStride_pos i s) h1)
                (mem_of_mem_coleSample (coleStride_pos i s) h2)
          have hIH1 := ih (2 * localIdx) (t - 1) (by omega)
          have hIH2 := ih (2 * localIdx + 1) (t - 1) (by omega)
          rw [show t - 1 + 1 = t by omega] at hIH1 hIH2
          exact goodCover_sample4_merge lt hirrefl htrans htotal
            (hSupPw _ _) (hSupPw _ _) (hSupPw _ _) (hSupPw _ _)
            (hSupDisj _) (hSupDisj _) hIH1 hIH2
        · by_cases h2 : t + 1 = 3 * (i + 1) + 2
          · -- Transition `sample 4 → sample 2` on the completed list
            have htEq : t = 3 * (i + 1) + 1 := by omega
            have hLstay : coleList lt (i + 1) localIdx t =
                coleList lt (i + 1) localIdx (3 * (i + 1)) := by
              conv_lhs => unfold coleList
              simp [htEq, show ¬ 3 * (i + 1) + 1 ≤ 3 * (i + 1) by omega]
            have hAeq : coleSup lt (i + 1) localIdx t =
                coleSample 4 (coleList lt (i + 1) localIdx (3 * (i + 1))) := by
              unfold coleSup
              simp only [show t ≠ 0 by omega, ite_false,
                show coleStride (i + 1) t = 4 by unfold coleStride; simp [htEq],
                show t - 1 = 3 * (i + 1) by omega]
            have hBeq : coleSup lt (i + 1) localIdx (t + 1) =
                coleSample 2 (coleList lt (i + 1) localIdx (3 * (i + 1))) := by
              unfold coleSup
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
                show coleStride (i + 1) (t + 1) = 2 by unfold coleStride; simp [h2],
                Nat.add_sub_cancel, hLstay]
            rw [hAeq, hBeq]
            exact goodCover_sample4_sample2 lt hirrefl htrans htotal
              (pairwise_coleList lt htrans htotal _ _ _)
          · -- Transition `sample 2 → sample 1` on the completed list
            have htEq : t = 3 * (i + 1) + 2 := by omega
            have hLstay1 : coleList lt (i + 1) localIdx (t - 1) =
                coleList lt (i + 1) localIdx (3 * (i + 1)) := by
              conv_lhs => unfold coleList
              simp [show t - 1 =
                3 * (i + 1) + 1 by omega, show ¬ 3 * (i + 1) + 1 ≤ 3 * (i + 1) by omega]
            have hLstay2 : coleList lt (i + 1) localIdx t =
                coleList lt (i + 1) localIdx (3 * (i + 1)) := by
              conv_lhs => unfold coleList
              simp [htEq, show ¬ 3 * (i + 1) + 2 ≤ 3 * (i + 1) by omega]
            have hAeq : coleSup lt (i + 1) localIdx t =
                coleSample 2 (coleList lt (i + 1) localIdx (3 * (i + 1))) := by
              unfold coleSup
              simp only [show t ≠ 0 by omega, ite_false,
                show coleStride (i + 1) t = 2 by unfold coleStride; simp [htEq], hLstay1]
            have hBeq : coleSup lt (i + 1) localIdx (t + 1) =
                coleList lt (i + 1) localIdx (3 * (i + 1)) := by
              unfold coleSup
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
                show coleStride (i + 1) (t + 1) = 1 by
                  unfold coleStride; simp [show t + 1 = 3 * (i + 1) + 3 by omega],
                Nat.add_sub_cancel, hLstay2, coleSample_one]
            rw [hAeq, hBeq]
            exact goodCover_sample2_self lt hirrefl htrans htotal
              (pairwise_coleList lt htrans htotal _ _ _)

/-- At completion (`t = 3 * i`), `coleList lt i localIdx (3 * i)` is a permutation of
`List.range' (localIdx * 2^i) (2^i)` (in particular for the root `i = h, localIdx = 0`, it is the
unique strictly sorted permutation of `List.range (2^h)`!). -/
theorem coleList_complete_mem (i localIdx : ℕ) :
    ∀ x, x ∈ coleList lt i localIdx (3 * i) ↔
      localIdx * 2 ^ i ≤ x ∧ x < (localIdx + 1) * 2 ^ i := by
  induction i generalizing localIdx with
  | zero =>
    intro x; simp only [coleList, List.mem_singleton, pow_zero, mul_one]; omega
  | succ i ih =>
    intro x
    unfold coleList
    have h3ne : 3 * (i + 1) ≠ 0 := by omega
    have hst : coleStride i (3 * (i + 1)) = 1 := by
      unfold coleStride
      simp [show ¬ 3 * (i + 1) ≤ 3 * i + 1 by omega, show 3 * (i + 1) ≠ 3 * i + 2 by omega]
    have hLstay : ∀ idx, coleList lt i idx (3 * (i + 1) - 1) = coleList lt i idx (3 * i) := by
      intro idx
      cases i with
      | zero => simp [coleList]
      | succ j =>
        conv_lhs => unfold coleList
        simp [show 3 * (j + 1 + 1) - 1 ≠ 0 by omega,
          show ¬ 3 * (j + 1 + 1) - 1 ≤ 3 * (j + 1) by omega]
    have hpowL : 2 * localIdx * 2 ^ i = localIdx * 2 ^ (i + 1) := by rw [pow_succ]; ring
    have hpowM : (2 * localIdx + 1) * 2 ^ i = localIdx * 2 ^ (i + 1) + 2 ^ i := by
      rw [pow_succ]; ring
    have hpowR : (2 * localIdx + 1 + 1) * 2 ^ i = (localIdx + 1) * 2 ^ (i + 1) := by
      rw [pow_succ]; ring
    have hpowStep : (localIdx + 1) * 2 ^ (i + 1) = localIdx * 2 ^ (i + 1) + 2 ^ i + 2 ^ i := by
      rw [pow_succ]; ring
    simp only [h3ne, le_refl, ite_false, ite_true, hst, coleSample_one, hLstay]
    rw [(coleMerge_perm lt _ _).mem_iff, List.mem_append, ih (2 * localIdx), ih (2 * localIdx + 1),
      hpowL, hpowM, hpowR]
    omega

/-- Closed-form stage-flat addressing offset for height `i` at stage `t` (with `t ≤ 3 * i + 2`,
`i ≤ h`). Every active height fits strictly inside `[0, 4 * 2^h)` with pairwise disjoint ranges! -/
@[expose] def coleStageOff (h t i : ℕ) : ℕ :=
  let P := 2 ^ h
  if t = 3 * i + 2 then 0
  else if t = 3 * i + 1 then P
  else
    let i0 := (t + 2) / 3
    let E0 := 2 ^ (h + t - 3 * i0)
    let Ed := 2 ^ (h + t - 3 * i)
    2 * P + 2 * E0 - 2 * Ed

/-- Piecewise formula for `coleStageOff`. -/
theorem coleStageOff_eq_if (h t i : ℕ) :
    coleStageOff h t i =
      let P := 2 ^ h
      if t = 3 * i + 2 then 0
      else if t = 3 * i + 1 then P
      else
        let i0 := (t + 2) / 3
        let E0 := 2 ^ (h + t - 3 * i0)
        let Ed := 2 ^ (h + t - 3 * i)
        2 * P + 2 * E0 - 2 * Ed := rfl

/-- Total elements at height `i` and stage `t` (for `t ≤ 3 * i + 2`). -/
@[expose] def coleHeightSpan (h t i : ℕ) : ℕ :=
  2 ^ (h - i) * coleListSize i t

/-- Product formula for `coleHeightSpan`. -/
theorem coleHeightSpan_eq_mul (h t i : ℕ) :
    coleHeightSpan h t i = 2 ^ (h - i) * coleListSize i t := rfl

/-- Exact power-of-2 value of `coleHeightSpan h t i` when active (`i ≤ h`, `2 * i < t ≤ 3 * i + 2`,
or `i = 0 ∧ t ≤ 2`). -/
theorem coleHeightSpan_eq {h t i : ℕ} (hih : i ≤ h) (ht : t ≤ 3 * i + 2) :
    coleHeightSpan h t i =
      if t = 3 * i + 2 ∨ t = 3 * i + 1 then 2 ^ h
      else if i = 0 then 2 ^ h
      else if t ≤ 2 * i then 0
      else 2 ^ (h + t - 3 * i) := by
  unfold coleHeightSpan coleListSize
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases htop : t = 3 * i + 2 ∨ t = 3 * i + 1
    · have hnot : ¬ t ≤ 2 * i := by omega
      have hm : min i (t - 2 * i) = i := by omega
      simp only [hi0, ite_false, htop, ite_true, hnot, hm, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    · simp only [hi0, ite_false, htop]
      by_cases hle : t ≤ 2 * i
      · simp [hle]
      · have hm : min i (t - 2 * i) = t - 2 * i := by omega
        simp only [hle, ite_false, hm, ← pow_add]
        exact congrArg (2 ^ ·) (by omega)

/-- Every active height `i ≤ h` with `t ≤ 3 * i + 2` has its range
`[coleStageOff h t i, coleStageOff h t i + coleHeightSpan h t i)` inside `[0, 4 * 2^h)`. -/
theorem coleStageOff_add_span_le {h t i : ℕ} (hih : i ≤ h) (ht : t ≤ 3 * i + 2) :
    coleStageOff h t i + coleHeightSpan h t i ≤ 4 * 2 ^ h := by
  rw [coleHeightSpan_eq hih ht]
  unfold coleStageOff
  dsimp only
  by_cases h2 : t = 3 * i + 2
  · simp [h2]
  · by_cases h1 : t = 3 * i + 1
    · split_ifs <;> omega
    · simp only [h1, h2, or_self, ite_false]
      by_cases hi0 : i = 0
      · subst hi0
        have ht0 : t = 0 := by omega
        simp [ht0]; omega
      · simp only [hi0, ite_false]
        by_cases hle : t ≤ 2 * i
        · simp only [hle, ite_true, Nat.add_zero]
          have hE0le : 2 ^ (h + t - 3 * ((t + 2) / 3)) ≤ 2 ^ h :=
            two_pow_le_of_le (by omega)
          omega
        · simp only [hle, ite_false]
          have hi0Le : (t + 2) / 3 ≤ i := by omega
          have hEdLeE0 : 2 ^ (h + t - 3 * i) ≤ 2 ^ (h + t - 3 * ((t + 2) / 3)) :=
            two_pow_le_of_le (by omega)
          have hE0le : 2 ^ (h + t - 3 * ((t + 2) / 3)) ≤ 2 ^ h :=
            two_pow_le_of_le (by omega)
          omega

/-- Two distinct active heights `i₁ ≠ i₂` (both `≤ h` and `t ≤ 3 * i + 2`, with nonzero span)
have completely disjoint flat ranges `[coleStageOff h t i, coleStageOff h t i +
  coleHeightSpan h t i)`. -/
theorem coleStageOff_disjoint {h t i₁ i₂ : ℕ} (h1 : i₁ ≤ h) (h2 : i₂ ≤ h)
    (ht1 : t ≤ 3 * i₁ + 2) (ht2 : t ≤ 3 * i₂ + 2)
    (hsp1 : 0 < coleHeightSpan h t i₁) (hsp2 : 0 < coleHeightSpan h t i₂)
    (hne : i₁ ≠ i₂) :
    coleStageOff h t i₁ + coleHeightSpan h t i₁ ≤ coleStageOff h t i₂ ∨
    coleStageOff h t i₂ + coleHeightSpan h t i₂ ≤ coleStageOff h t i₁ := by
  have hAux : ∀ a b : ℕ, a < b → a ≤ h → b ≤ h → t ≤ 3 * a + 2 → t ≤ 3 * b + 2 →
      0 < coleHeightSpan h t a → 0 < coleHeightSpan h t b →
      coleStageOff h t a + coleHeightSpan h t a ≤ coleStageOff h t b := by
    intro a b hab ha hb hta htb hspa hspb
    rw [coleHeightSpan_eq ha hta] at hspa ⊢
    rw [coleHeightSpan_eq hb htb] at hspb
    unfold coleStageOff
    dsimp only
    by_cases ha2 : t = 3 * a + 2
    · have hb2 : t ≠ 3 * b + 2 := by omega
      have hb1 : t ≠ 3 * b + 1 := by omega
      have hE0le : 2 ^ (h + t - 3 * b) ≤ 2 ^ (h + t - 3 * ((t + 2) / 3)) :=
        two_pow_le_of_le (by omega)
      split_ifs <;> omega
    · by_cases ha1 : t = 3 * a + 1
      · have hb2 : t ≠ 3 * b + 2 := by omega
        have hb1 : t ≠ 3 * b + 1 := by omega
        have hE0le : 2 ^ (h + t - 3 * b) ≤ 2 ^ (h + t - 3 * ((t + 2) / 3)) :=
          two_pow_le_of_le (by omega)
        split_ifs <;> omega
      · have hb2 : t ≠ 3 * b + 2 := by omega
        have hb1 : t ≠ 3 * b + 1 := by omega
        have ha0 : a ≠ 0 := by
          intro h; subst h
          have ht0 : t = 0 := by omega
          simp [ht0, show b ≠ 0 by omega] at hspb
        have hta' : ¬ t ≤ 2 * a := by
          intro h; simp [ha2, ha1, ha0, h] at hspa
        have htb' : ¬ t ≤ 2 * b := by
          intro h; simp [hb2, hb1, show b ≠ 0 by omega, h] at hspb
        simp only [ha2, ha1, hb2, hb1, ha0, hta', or_self, ite_false]
        have hi0LeA : (t + 2) / 3 ≤ a := by omega
        have hEaLeE0 : 2 ^ (h + t - 3 * a) ≤ 2 ^ (h + t - 3 * ((t + 2) / 3)) :=
          two_pow_le_of_le (by omega)
        have hEb8 : 8 * 2 ^ (h + t - 3 * b) ≤ 2 ^ (h + t - 3 * a) := by
          have : 8 * 2 ^ (h + t - 3 * b) = 2 ^ (h + t - 3 * b + 3) := by
            rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, add_comm]
          rw [this]; exact two_pow_le_of_le (by omega)
        omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; exact hAux i₁ i₂ hlt h1 h2 ht1 ht2 hsp1 hsp2
  · right; exact hAux i₂ i₁ hgt h2 h1 ht2 ht1 hsp2 hsp1

/-- Closed-form offset of the root `i = h` at stage `t = 3 * h` is always `2 * 2^h`. -/
theorem coleStageOff_root (h : ℕ) : coleStageOff h (3 * h) h = 2 * 2 ^ h := by
  unfold coleStageOff
  dsimp only
  have h1 : 3 * h ≠ 3 * h + 2 := by omega
  have h2 : 3 * h ≠ 3 * h + 1 := by omega
  have hi0 : (3 * h + 2) / 3 = h := by omega
  simp only [h1, h2, ite_false, hi0]
  omega

/-- Closed-form offset of height `0` at stage `0` is always `2 * 2^h`. -/
theorem coleStageOff_zero (h : ℕ) : coleStageOff h 0 0 = 2 * 2 ^ h := by
  unfold coleStageOff; dsimp only; simp

/-- Total active work span across all heights `i ≤ h` at any stage `t` is `≤ 4 * 2^h`. -/
theorem sum_coleHeightSpan_le (h t : ℕ) :
    ∑ i ∈ Finset.range (h + 1),
      (if t ≤ 3 * i + 2 then coleHeightSpan h t i else 0) ≤ 4 * 2 ^ h := by
  let S := (Finset.range (h + 1)).filter (fun i ↦ t ≤ 3 * i + 2 ∧ 0 < coleHeightSpan h t i)
  let I (i : ℕ) : Finset ℕ :=
    Finset.Ico (coleStageOff h t i) (coleStageOff h t i + coleHeightSpan h t i)
  have hSumEq : ∑ i ∈ Finset.range (h + 1),
      (if t ≤ 3 * i + 2 then coleHeightSpan h t i else 0) = ∑ i ∈ S, (I i).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (h + 1))
      (fun i ↦ t ≤ 3 * i + 2 ∧ 0 < coleHeightSpan h t i)]
    have hZero : ∑ i ∈ (Finset.range (h + 1)).filter
        (fun i ↦ ¬ (t ≤ 3 * i + 2 ∧ 0 < coleHeightSpan h t i)),
        (if t ≤ 3 * i + 2 then coleHeightSpan h t i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter] at hi
        by_cases ht : t ≤ 3 * i + 2
        · simp only [ht, ite_true]; omega
        · simp [ht]
    rw [hZero, Nat.add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [S, Finset.mem_filter] at hi
      simp only [I, hi.2.1, ite_true, Nat.card_Ico, Nat.add_sub_cancel_left]
  rw [hSumEq, ← Finset.card_biUnion]
  · have hSub : S.biUnion I ⊆ Finset.range (4 * 2 ^ h) := fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [S, Finset.mem_filter, Finset.mem_range] at hi
      simp only [I, Finset.mem_Ico] at hxi
      have hle := coleStageOff_add_span_le (by omega : i ≤ h) hi.2.1
      rw [Finset.mem_range]; omega
    exact le_trans (Finset.card_le_card hSub) (by simp)
  · intro i₁ hi₁ i₂ hi₂ hne
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)
    have h1r := Finset.mem_range.mp h1.1
    have h2r := Finset.mem_range.mp h2.1
    have hDisj := coleStageOff_disjoint (by omega : i₁ ≤ h) (by omega : i₂ ≤ h)
      h1.2.1 h2.2.1 h1.2.2 h2.2.2 hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [I, Finset.mem_Ico] at hx1 hx2; omega

/-- Leaf list at height `0` is always `[localIdx]`. -/
theorem coleList_zero (localIdx t : ℕ) : coleList lt 0 localIdx t = [localIdx] := by simp [coleList]

/-- Sample at stage `0` is empty. -/
theorem coleSup_zero (i localIdx : ℕ) : coleSup lt i localIdx 0 = [] := by simp [coleSup]

/-- Sample at stage `t ≥ 1` is `coleSample (coleStride i t) (coleList lt i localIdx (t - 1))`. -/
theorem coleSup_pos {i localIdx t : ℕ} (ht : 1 ≤ t) :
    coleSup lt i localIdx t = coleSample (coleStride i t) (coleList lt i localIdx (t - 1)) := by
  unfold coleSup; simp [show t ≠ 0 by omega]

/-- Exact length of `coleSup lt i u t` for every `t ≤ 3 * i + 3`. -/
theorem length_coleSup {i u t : ℕ} (ht : t ≤ 3 * i + 3) :
    (coleSup lt i u t).length = coleSupSize i t := by
  unfold coleSup
  by_cases ht0 : t = 0
  · subst ht0; simp [coleSupSize]
  · simp only [ht0, ite_false, length_coleSample (coleStride_pos i t), length_coleList]
    exact coleListSize_div_stride (by omega) ht

/-- `coleSupSize i t ≤ coleListSize i t` for all `i, t`. -/
theorem coleSupSize_le_coleListSize (i t : ℕ) : coleSupSize i t ≤ coleListSize i t := by
  unfold coleSupSize coleListSize
  by_cases hi0 : i = 0
  · subst hi0; by_cases h : t ≤ 2 <;> simp [h]
  · by_cases h1 : t ≤ 2 * i + 2
    · simp [hi0, h1]
    · have h2 : ¬ t ≤ 2 * i := by omega
      simp only [hi0, h1, h2, ite_false]
      exact two_pow_le_of_le (by omega)

/-- `coleListSize i (t - 1) ≤ coleListSize i t` for all `i, t`. -/
theorem coleListSize_pred_le (i t : ℕ) : coleListSize i (t - 1) ≤ coleListSize i t := by
  unfold coleListSize
  by_cases hi0 : i = 0
  · simp [hi0]
  · by_cases h1 : t - 1 ≤ 2 * i
    · simp [hi0, h1]
    · have h2 : ¬ t ≤ 2 * i := by omega
      simp only [hi0, h1, h2, ite_false]
      exact two_pow_le_of_le (by omega)

/-- For `i ≥ 1` and `2 * i < t ≤ 3 * i`, `coleList lt i u (t - 1)` equals the merge of the two
child samples `coleSup lt (i - 1) (2 * u) (t - 1)` and `coleSup lt (i - 1) (2 * u + 1) (t - 1)`. -/
theorem coleList_pred_eq_coleMerge_sup {i u t : ℕ}
    (hi : 1 ≤ i) (ht1 : 2 * i < t) (ht2 : t ≤ 3 * i) :
    coleList lt i u (t - 1) =
      coleMerge lt (coleSup lt (i - 1) (2 * u) (t - 1))
        (coleSup lt (i - 1) (2 * u + 1) (t - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases hbase : t = 2 * (j + 1) + 1
  · have hL0 : (coleList lt (j + 1) u (t - 1)).length = 0 := by
      rw [length_coleList]; unfold coleListSize; simp [hbase]
    have hA0 : (coleSup lt j (2 * u) (t - 1)).length = 0 := by
      rw [length_coleSup lt (by omega)]; unfold coleSupSize
      simp [hbase, show 2 * (j + 1) ≤ 2 * j + 2 by omega]
    have hB0 : (coleSup lt j (2 * u + 1) (t - 1)).length = 0 := by
      rw [length_coleSup lt (by omega)]; unfold coleSupSize
      simp [hbase, show 2 * (j + 1) ≤ 2 * j + 2 by omega]
    rw [List.eq_nil_of_length_eq_zero hL0, List.eq_nil_of_length_eq_zero hA0,
      List.eq_nil_of_length_eq_zero hB0]
    simp [coleMerge]
  · unfold coleList coleSup
    have ht1ne : t - 1 ≠ 0 := by omega
    have ht1le : t - 1 ≤ 3 * (j + 1) := by omega
    simp [ht1ne, ht1le]

/-- For `i ≥ 1` and `2 * i < t ≤ 3 * i`, `coleList lt i u t` is the merge of the two current
child samples `coleSample (coleStride (i - 1) t) (coleList lt (i - 1) _ (t - 1))`. -/
theorem coleList_active_eq {i u t : ℕ}
    (hi : 1 ≤ i) (ht1 : 2 * i < t) (ht2 : t ≤ 3 * i) :
    coleList lt i u t =
      coleMerge lt
        (coleSample (coleStride (i - 1) t) (coleList lt (i - 1) (2 * u) (t - 1)))
        (coleSample (coleStride (i - 1) t) (coleList lt (i - 1) (2 * u + 1) (t - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  conv_lhs => unfold coleList
  simp [show t ≠ 0 by omega, ht2]

/-- Once `t ≥ 3 * i`, `coleList lt i u t` is frozen equal to `coleList lt i u (3 * i)`. -/
theorem coleList_eq_complete_of_ge {i u t : ℕ} (ht : 3 * i ≤ t) :
    coleList lt i u t = coleList lt i u (3 * i) := by
  cases i with
  | zero => simp [coleList]
  | succ j =>
    by_cases hEq : t = 3 * (j + 1)
    · rw [hEq]
    · conv_lhs => unfold coleList
      simp [show t ≠ 0 by omega, show ¬ t ≤ 3 * (j + 1) by omega]

/-- For a completed node `i ≥ 1` at `t = 3 * i + 1` or `t = 3 * i + 2`, the rank of the `p`-th
element of `coleSup lt i u t` inside `coleSup lt i u (t + 1)` is identically `2 * p + 1`. -/
theorem rankOf_coleSup_completed
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (htotal : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    {i u t p : ℕ} (ht : t = 3 * i + 1 ∨ t = 3 * i + 2)
    (hp : p < coleSupSize i t) :
    rankOf lt (coleSup lt i u (t + 1))
      ((coleSup lt i u t)[p]'(by rw [length_coleSup lt (by omega)]; exact hp)) = 2 * p + 1 := by
  set L := coleList lt i u (3 * i)
  have hPw : L.Pairwise (fun a b ↦ lt a b = true) :=
    pairwise_coleList lt htrans htotal i u (3 * i)
  have hL2 : coleList lt i u t = L := coleList_eq_complete_of_ge lt (by omega)
  rcases ht with rfl | rfl
  · have hst1 : coleStride i (3 * i + 1) = 4 := by unfold coleStride; simp
    have hst2 : coleStride i (3 * i + 1 + 1) = 2 := by
      unfold coleStride; simp [show ¬ 3 * i + 1 + 1 ≤ 3 * i + 1 by omega]
    have hS1 : coleSup lt i u (3 * i + 1) = coleSample 4 L := by
      unfold coleSup; simp [hst1, L]
    have hS2 : coleSup lt i u (3 * i + 1 + 1) = coleSample 2 L := by
      unfold coleSup; simp [hst2, hL2]
    have hp4 : p < (coleSample 4 L).length := by
      rw [← hS1, length_coleSup lt (by omega)]; exact hp
    have hElem : (coleSup lt i u (3 * i + 1))[p]'(by rw [length_coleSup lt (by omega)]; exact hp) =
        (coleSample 4 L)[p]'hp4 := by congr 1
    rw [hElem, hS2, getElem_coleSample (by omega : 1 ≤ 4) L hp4,
      rankOf_coleSample lt hirrefl htrans htotal (by omega : 1 ≤ 2) hPw,
      rankOf_getElem lt hirrefl htrans htotal hPw]
    omega
  · have hst1 : coleStride i (3 * i + 2) = 2 := by
      unfold coleStride; simp [show ¬ 3 * i + 2 ≤ 3 * i + 1 by omega]
    have hst2 : coleStride i (3 * i + 2 + 1) = 1 := by
      unfold coleStride; simp [show ¬ 3 * i + 2 + 1 ≤ 3 * i + 1 by omega]
    have hL1 : coleList lt i u (3 * i + 1) = L := coleList_eq_complete_of_ge lt (by omega)
    have hS1 : coleSup lt i u (3 * i + 2) = coleSample 2 L := by
      unfold coleSup; simp [hst1, hL1]
    have hS2 : coleSup lt i u (3 * i + 2 + 1) = L := by
      unfold coleSup; simp [hst2, hL2, coleSample_one]
    have hp2 : p < (coleSample 2 L).length := by
      rw [← hS1, length_coleSup lt (by omega)]; exact hp
    have hElem : (coleSup lt i u (3 * i + 2))[p]'(by rw [length_coleSup lt (by omega)]; exact hp) =
        (coleSample 2 L)[p]'hp2 := by congr 1
    rw [hElem, hS2, getElem_coleSample (by omega : 1 ≤ 2) L hp2,
      rankOf_getElem lt hirrefl htrans htotal hPw]

end StrictOrder

end Papers.arxiv_2608_08296
