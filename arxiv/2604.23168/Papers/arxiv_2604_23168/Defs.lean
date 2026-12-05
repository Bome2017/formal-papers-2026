module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Suzuki, Yutaro Yamaguchi, "Approximate
   Maintenance of Maximum Subarray Sum in the Sliding Window Model", arXiv:2604.23168,
   https://arxiv.org/abs/2604.23168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Basic Decomposition for Sliding-Window Maximum Subarray Sum

Core definitions, structural properties, and the Basic Decomposition identity from
Ryo Suzuki and Yutaro Yamaguchi, *Approximate Maintenance of Maximum Subarray Sum in the
Sliding Window Model* (`arXiv:2604.23168`, Sections 1.1, 1.2, 2.1, 3, and 4.1).

## Main definitions

* `Papers.arxiv_2604_23168.activeWindow`: the active sliding window of size `n`
  (`eq:active_window`).
* `Papers.arxiv_2604_23168.IsApprox`, `Papers.arxiv_2604_23168.IsSignedApprox`:
  `(1 ± ε)`-approximation predicates for nonnegative and general real values
  (`eq:approximation`, Section 4.5).
* `Papers.arxiv_2604_23168.maxSubarraySum`, `Papers.arxiv_2604_23168.maxPrefixSum`,
  `Papers.arxiv_2604_23168.maxSuffixSum`: maximum subarray sum `f(W)` (`eq:MSS`),
  maximum prefix sum `Pre(W)`, and maximum suffix sum `Suf(W)` (Sections 1.2 and 4.1).
* `Papers.arxiv_2604_23168.IsWeaklyAdditive`, `Papers.arxiv_2604_23168.IsAdditive`:
  weakly additive and additive interval functions (`def:weakly_additive`).
* `Papers.arxiv_2604_23168.IsSmooth`, `Papers.arxiv_2604_23168.IsDecreasingSmooth`:
  `(α, β)`-smoothness for nondecreasing (`def:smooth`) and nonincreasing (Footnote 3)
  interval functions.

## Main results

* `Papers.arxiv_2604_23168.maxSubarraySum_eq_zero_iff`: `f(W) = 0` iff all entries of `W`
  are nonpositive (Section 1.2).
* `Papers.arxiv_2604_23168.maxSubarraySum_of_zero_one`: over bit streams `{0, 1}`,
  `f(W)` counts the occurrences of `1` (Section 1.2).
* `Papers.arxiv_2604_23168.maxSubarraySum_append`: Basic Decomposition
  `f(A ++ C) = max { f(A), f(C), Suf(A) + Pre(C) }` (`eq:decomposition`, Section 4.1).
* `Papers.arxiv_2604_23168.maxSuffixSum_append`: exact recurrence for `Suf(A ++ C)`.
* `Papers.arxiv_2604_23168.countOnes_isAdditive`: counting `1`s over a bit stream is additive.
-/

public section

namespace Papers.arxiv_2604_23168

/-! ### Sliding Window Model (Section 1.1) -/

/-- The active sliding window of size `n` over a stream prefix `s`: all of `s` when
`s.length < n`, and the most recent `n` elements of `s` when `s.length ≥ n`
(`eq:active_window`). -/
@[expose] def activeWindow {α : Type*} (n : ℕ) (s : List α) : List α :=
  s.drop (s.length - n)

@[simp] theorem activeWindow_nil {α : Type*} (n : ℕ) :
    activeWindow n ([] : List α) = [] := by
  simp [activeWindow]

/-- The length of the active window is `min s.length n`. -/
theorem activeWindow_length {α : Type*} (n : ℕ) (s : List α) :
    (activeWindow n s).length = min s.length n := by
  simp only [activeWindow, List.length_drop]
  omega

/-- The active window has length at most `n`. -/
theorem activeWindow_length_le {α : Type*} (n : ℕ) (s : List α) :
    (activeWindow n s).length ≤ n := by
  rw [activeWindow_length]
  exact Nat.min_le_right _ _

/-- When the stream has length at most `n`, the active window equals the whole stream. -/
theorem activeWindow_eq_self {α : Type*} {n : ℕ} {s : List α} (h : s.length ≤ n) :
    activeWindow n s = s := by
  simp only [activeWindow, Nat.sub_eq_zero_of_le h, List.drop_zero]

/-- The active window is a suffix of the stream. -/
theorem activeWindow_isSuffix {α : Type*} (n : ℕ) (s : List α) :
    activeWindow n s <:+ s :=
  List.drop_suffix _ _

/-- Any suffix starting at or before `s.length - n` contains `activeWindow n s` as a suffix. -/
theorem activeWindow_isSuffix_drop {α : Type*} {n d : ℕ} {s : List α} (hd : d ≤ s.length - n) :
    activeWindow n s <:+ s.drop d := by
  have hsplit : (s.drop d).drop (s.length - n - d) = activeWindow n s := by
    rw [activeWindow, List.drop_drop]
    congr 1; omega
  rw [← hsplit]
  exact List.drop_suffix _ _

/-- Any suffix starting at or after `s.length - n` is a suffix of `activeWindow n s`. -/
theorem drop_isSuffix_activeWindow {α : Type*} {n d : ℕ} {s : List α} (hd : s.length - n ≤ d) :
    s.drop d <:+ activeWindow n s := by
  have hsplit : (activeWindow n s).drop (d - (s.length - n)) = s.drop d := by
    rw [activeWindow, List.drop_drop]
    congr 1; omega
  rw [← hsplit]
  exact List.drop_suffix _ _

/-- Mapping a function over a stream commutes with taking the active window. -/
theorem activeWindow_map {α β : Type*} (f : α → β) (n : ℕ) (s : List α) :
    (activeWindow n s).map f = activeWindow n (s.map f) := by
  simp [activeWindow, List.map_drop]

/-- An element belongs to the active window iff it occurs at some index within the last `n`
positions of `s`. -/
theorem mem_activeWindow_iff {α : Type*} {n : ℕ} {s : List α} {x : α} :
    x ∈ activeWindow n s ↔ ∃ i : Fin s.length, s.length - n ≤ i.1 ∧ s[i.1] = x := by
  simp only [activeWindow, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_drop] at hj
    refine ⟨⟨s.length - n + j, by omega⟩, by dsimp only; omega, ?_⟩
    exact (List.getElem_drop (i := s.length - n) (j := j)).symm
  · rintro ⟨⟨i, hi⟩, hge, rfl⟩
    dsimp only at hge ⊢
    refine ⟨i - (s.length - n), ?_, ?_⟩
    · rw [List.length_drop]; omega
    · rw [List.getElem_drop]
      congr 1; omega

/-- The active window of a nonempty stream is nonempty when `n ≥ 1`. -/
theorem activeWindow_ne_nil {α : Type*} {n : ℕ} {s : List α} (hn : 1 ≤ n) (hs : s ≠ []) :
    activeWindow n s ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [activeWindow_length, List.length_nil] at hlen
  have hs' : 0 < s.length := List.length_pos_of_ne_nil hs
  omega

/-- Relative `(1 ± ε)`-approximation for a target value `trueVal` (`eq:approximation`):
`(1 - ε) * trueVal ≤ est ≤ (1 + ε) * trueVal`. -/
def IsApprox (ε : ℝ) (trueVal est : ℝ) : Prop :=
  (1 - ε) * trueVal ≤ est ∧ est ≤ (1 + ε) * trueVal

/-- Characterization of `IsApprox`. -/
theorem isApprox_iff {ε trueVal est : ℝ} :
    IsApprox ε trueVal est ↔ (1 - ε) * trueVal ≤ est ∧ est ≤ (1 + ε) * trueVal := Iff.rfl

/-- A one-sided `(1 - ε)`-lower approximation bounded above by `trueVal` is a
`(1 ± ε)`-approximation whenever `0 ≤ ε` and `0 ≤ trueVal`. -/
theorem isApprox_of_one_sided {ε trueVal est : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ trueVal)
    (hlo : (1 - ε) * trueVal ≤ est) (hhi : est ≤ trueVal) :
    IsApprox ε trueVal est := by
  have hmul : 0 ≤ ε * trueVal := mul_nonneg hε hv
  exact ⟨hlo, hhi.trans (by linarith)⟩

/-- Monotonicity of `IsApprox` in `ε` for nonnegative target values. -/
theorem IsApprox.mono {ε₁ ε₂ trueVal est : ℝ} (h : IsApprox ε₁ trueVal est)
    (hε : ε₁ ≤ ε₂) (hv : 0 ≤ trueVal) : IsApprox ε₂ trueVal est := by
  have hdiff : 0 ≤ (ε₂ - ε₁) * trueVal := mul_nonneg (sub_nonneg.mpr hε) hv
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Signed `(1 ± ε)`-approximation for arbitrary real target values (Section 4.5):
`|est - trueVal| ≤ ε * |trueVal|`. -/
def IsSignedApprox (ε : ℝ) (trueVal est : ℝ) : Prop :=
  |est - trueVal| ≤ ε * |trueVal|

/-- Characterization of `IsSignedApprox`. -/
theorem isSignedApprox_iff {ε trueVal est : ℝ} :
    IsSignedApprox ε trueVal est ↔ |est - trueVal| ≤ ε * |trueVal| := Iff.rfl

/-- For nonnegative `trueVal`, `IsSignedApprox` coincides with `IsApprox`. -/
theorem isSignedApprox_iff_isApprox_of_nonneg {ε trueVal est : ℝ} (hv : 0 ≤ trueVal) :
    IsSignedApprox ε trueVal est ↔ IsApprox ε trueVal est := by
  rw [isSignedApprox_iff, isApprox_iff, abs_of_nonneg hv, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For negative `trueVal`, `IsSignedApprox` is equivalent to the flipped inequality
`(1 + ε) * trueVal ≤ est ≤ (1 - ε) * trueVal` (Section 4.5). -/
theorem isSignedApprox_iff_of_neg {ε trueVal est : ℝ} (hv : trueVal < 0) :
    IsSignedApprox ε trueVal est ↔
      (1 + ε) * trueVal ≤ est ∧ est ≤ (1 - ε) * trueVal := by
  rw [isSignedApprox_iff, abs_of_neg hv, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Monotonicity of `IsSignedApprox` in `ε`. -/
theorem IsSignedApprox.mono {ε₁ ε₂ trueVal est : ℝ} (h : IsSignedApprox ε₁ trueVal est)
    (hε : ε₁ ≤ ε₂) : IsSignedApprox ε₂ trueVal est :=
  h.trans (mul_le_mul_of_nonneg_right hε (abs_nonneg _))

/-! ### Maximum Subarray, Prefix, and Suffix Sums (Sections 1.2 and 4.1) -/

/-- The maximum subarray sum of an integer sequence `W` (`eq:MSS`):
`f(W) = max { 0, max_{0 ≤ i ≤ j ≤ |W|} ∑_{k=i}^{j-1} W[k] }`. -/
def maxSubarraySum (W : List ℤ) : ℕ :=
  (Finset.univ : Finset (Fin (W.length + 1) × Fin (W.length + 1))).sup fun p ↦
    ((W.take p.2.1).drop p.1.1).sum.toNat

/-- The maximum prefix sum of an integer sequence `W` (Section 4.1, `\Pre(W)`):
`Pre(W) = max { 0, max_{0 ≤ j ≤ |W|} ∑_{k=0}^{j-1} W[k] }`. -/
def maxPrefixSum (W : List ℤ) : ℕ :=
  (Finset.univ : Finset (Fin (W.length + 1))).sup fun j ↦ (W.take j.1).sum.toNat

/-- The maximum suffix sum of an integer sequence `W` (Section 4.1, `\Suf(W)`):
`Suf(W) = max { 0, max_{0 ≤ i ≤ |W|} ∑_{k=i}^{|W|-1} W[k] }`. -/
def maxSuffixSum (W : List ℤ) : ℕ :=
  (Finset.univ : Finset (Fin (W.length + 1))).sup fun i ↦ (W.drop i.1).sum.toNat

@[simp] theorem maxSubarraySum_nil : maxSubarraySum [] = 0 := by
  simp [maxSubarraySum]

@[simp] theorem maxPrefixSum_nil : maxPrefixSum [] = 0 := by
  simp [maxPrefixSum]

@[simp] theorem maxSuffixSum_nil : maxSuffixSum [] = 0 := by
  simp [maxSuffixSum]

/-- Every contiguous slice sum (truncated at `0`) is bounded by `maxSubarraySum W`. -/
theorem slice_sum_toNat_le_maxSubarraySum (W : List ℤ) {i j : ℕ}
    (hi : i ≤ W.length) (hj : j ≤ W.length) :
    ((W.take j).drop i).sum.toNat ≤ maxSubarraySum W := by
  let p : Fin (W.length + 1) × Fin (W.length + 1) :=
    (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact Finset.le_sup (f := fun q : Fin (W.length + 1) × Fin (W.length + 1) ↦
    ((W.take q.2.1).drop q.1.1).sum.toNat) (Finset.mem_univ p)

/-- Every contiguous slice sum is bounded above by `(maxSubarraySum W : ℤ)`. -/
theorem slice_sum_le_maxSubarraySum (W : List ℤ) {i j : ℕ}
    (hi : i ≤ W.length) (hj : j ≤ W.length) :
    ((W.take j).drop i).sum ≤ (maxSubarraySum W : ℤ) := by
  have h := slice_sum_toNat_le_maxSubarraySum W hi hj
  omega

/-- Upper bound criterion for `maxSubarraySum W`. -/
theorem maxSubarraySum_le_iff {W : List ℤ} {k : ℕ} :
    maxSubarraySum W ≤ k ↔
      ∀ i j, i ≤ W.length → j ≤ W.length → ((W.take j).drop i).sum.toNat ≤ k := by
  simp only [maxSubarraySum, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Prod.forall]
  constructor
  · intro h i j hi hj
    exact h ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  · intro h i j
    exact h i.1 j.1 (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)

/-- Every prefix sum (truncated at `0`) is bounded by `maxPrefixSum W`. -/
theorem prefix_sum_toNat_le_maxPrefixSum (W : List ℤ) {j : ℕ} (hj : j ≤ W.length) :
    (W.take j).sum.toNat ≤ maxPrefixSum W :=
  Finset.le_sup (f := fun q : Fin (W.length + 1) ↦ (W.take q.1).sum.toNat)
    (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hj⟩)

/-- Upper bound criterion for `maxPrefixSum W`. -/
theorem maxPrefixSum_le_iff {W : List ℤ} {k : ℕ} :
    maxPrefixSum W ≤ k ↔ ∀ j, j ≤ W.length → (W.take j).sum.toNat ≤ k := by
  simp only [maxPrefixSum, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h j hj; exact h ⟨j, Nat.lt_succ_of_le hj⟩
  · intro h j; exact h j.1 (Nat.lt_succ_iff.mp j.2)

/-- Every suffix sum (truncated at `0`) is bounded by `maxSuffixSum W`. -/
theorem suffix_sum_toNat_le_maxSuffixSum (W : List ℤ) {i : ℕ} (hi : i ≤ W.length) :
    (W.drop i).sum.toNat ≤ maxSuffixSum W :=
  Finset.le_sup (f := fun q : Fin (W.length + 1) ↦ (W.drop q.1).sum.toNat)
    (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)

/-- Every suffix sum is bounded above by `(maxSuffixSum W : ℤ)`. -/
theorem suffix_sum_le_maxSuffixSum (W : List ℤ) {i : ℕ} (hi : i ≤ W.length) :
    (W.drop i).sum ≤ (maxSuffixSum W : ℤ) := by
  have h := suffix_sum_toNat_le_maxSuffixSum W hi
  omega

/-- Upper bound criterion for `maxSuffixSum W`. -/
theorem maxSuffixSum_le_iff {W : List ℤ} {k : ℕ} :
    maxSuffixSum W ≤ k ↔ ∀ i, i ≤ W.length → (W.drop i).sum.toNat ≤ k := by
  simp only [maxSuffixSum, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h i hi; exact h ⟨i, Nat.lt_succ_of_le hi⟩
  · intro h i; exact h i.1 (Nat.lt_succ_iff.mp i.2)

/-- There exists a suffix attaining `maxSuffixSum W`. -/
theorem exists_suffix_eq_maxSuffixSum (W : List ℤ) :
    ∃ i ≤ W.length, (W.drop i).sum.toNat = maxSuffixSum W := by
  have hne : (Finset.univ : Finset (Fin (W.length + 1))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' hne (fun q : Fin (W.length + 1) ↦ (W.drop q.1).sum.toNat)
  refine ⟨i.1, Nat.lt_succ_iff.mp i.2, ?_⟩
  simpa [maxSuffixSum, Finset.sup'_eq_sup] using hi.symm

/-- There exists a prefix attaining `maxPrefixSum W`. -/
theorem exists_prefix_eq_maxPrefixSum (W : List ℤ) :
    ∃ j ≤ W.length, (W.take j).sum.toNat = maxPrefixSum W := by
  have hne : (Finset.univ : Finset (Fin (W.length + 1))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' hne (fun q : Fin (W.length + 1) ↦ (W.take q.1).sum.toNat)
  refine ⟨j.1, Nat.lt_succ_iff.mp j.2, ?_⟩
  simpa [maxPrefixSum, Finset.sup'_eq_sup] using hj.symm

/-- The maximum prefix sum is at most the maximum subarray sum. -/
theorem maxPrefixSum_le_maxSubarraySum (W : List ℤ) :
    maxPrefixSum W ≤ maxSubarraySum W := by
  rw [maxPrefixSum_le_iff]
  intro j hj
  simpa using slice_sum_toNat_le_maxSubarraySum W (Nat.zero_le _) hj

/-- The maximum suffix sum is at most the maximum subarray sum. -/
theorem maxSuffixSum_le_maxSubarraySum (W : List ℤ) :
    maxSuffixSum W ≤ maxSubarraySum W := by
  rw [maxSuffixSum_le_iff]
  intro i hi
  simpa [List.take_length] using slice_sum_toNat_le_maxSubarraySum W hi le_rfl

/-- Singleton values of `maxSubarraySum`, `maxPrefixSum`, and `maxSuffixSum`. -/
@[simp] theorem maxSubarraySum_singleton (x : ℤ) : maxSubarraySum [x] = x.toNat := by
  apply le_antisymm
  · rw [maxSubarraySum_le_iff]
    intro i j hi hj
    simp only [List.length_singleton] at hi hj
    interval_cases i <;> interval_cases j <;> simp
  · simpa using slice_sum_toNat_le_maxSubarraySum [x] (i := 0) (j := 1) (by simp) (by simp)

@[simp] theorem maxPrefixSum_singleton (x : ℤ) : maxPrefixSum [x] = x.toNat := by
  apply le_antisymm
  · rw [maxPrefixSum_le_iff]
    intro j hj
    simp only [List.length_singleton] at hj
    interval_cases j <;> simp
  · simpa using prefix_sum_toNat_le_maxPrefixSum [x] (j := 1) (by simp)

@[simp] theorem maxSuffixSum_singleton (x : ℤ) : maxSuffixSum [x] = x.toNat := by
  apply le_antisymm
  · rw [maxSuffixSum_le_iff]
    intro i hi
    simp only [List.length_singleton] at hi
    interval_cases i <;> simp
  · simpa using suffix_sum_toNat_le_maxSuffixSum [x] (i := 0) (by simp)

/-- Section 1.2 observation: `f(W) = 0` if and only if every element of `W` is nonpositive. -/
theorem maxSubarraySum_eq_zero_iff (W : List ℤ) :
    maxSubarraySum W = 0 ↔ ∀ x ∈ W, x ≤ 0 := by
  constructor
  · intro h0 x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hslice := slice_sum_le_maxSubarraySum W (i := i) (j := i + 1) (by omega) (by omega)
    have hdrop : (W.take (i + 1)).drop i = [W[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
        List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_take]; omega),
        List.length_take, Nat.min_eq_left (by omega), Nat.sub_self, List.drop_zero,
        List.nil_append]
    rw [hdrop, List.sum_singleton, h0] at hslice
    exact hslice
  · intro hle
    apply Nat.le_zero.mp
    rw [maxSubarraySum_le_iff]
    intro i j _ _
    have hnonpos : ∀ L : List ℤ, (∀ x ∈ L, x ≤ 0) → L.sum ≤ 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        have ha := hL a (by simp)
        have ht := ih (fun x hx ↦ hL x (by simp [hx]))
        simp only [List.sum_cons]
        omega
    have hsum : ((W.take j).drop i).sum ≤ 0 :=
      hnonpos _ fun x hx ↦ hle x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
    omega

/-- Section 1.2 observation: over a bit stream `W` with entries in `{0, 1}`,
`maxSubarraySum W` counts the number of `1`s in `W`. -/
theorem maxSubarraySum_of_zero_one {W : List ℤ} (hW : ∀ x ∈ W, x = 0 ∨ x = 1) :
    maxSubarraySum W = W.count 1 := by
  have hsum_eq : ∀ L : List ℤ, (∀ x ∈ L, x = 0 ∨ x = 1) → L.sum = (L.count 1 : ℤ) := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      have ha := hL a (by simp)
      have ht := ih (fun x hx ↦ hL x (by simp [hx]))
      rcases ha with rfl | rfl
      · simp [ht]
      · simp [ht]; omega
  have hW_sum : W.sum = (W.count 1 : ℤ) := hsum_eq W hW
  apply le_antisymm
  · rw [maxSubarraySum_le_iff]
    intro i j _ _
    have hsub : ((W.take j).drop i).sum ≤ W.sum := by
      have hsplit1 : (W.take j).sum + (W.drop j).sum = W.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hnn1 : 0 ≤ (W.drop j).sum :=
        List.sum_nonneg fun x hx ↦ by
          rcases hW x (List.mem_of_mem_drop hx) with rfl | rfl <;> omega
      have hsplit2 : ((W.take j).take i).sum + ((W.take j).drop i).sum = (W.take j).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hnn2 : 0 ≤ ((W.take j).take i).sum :=
        List.sum_nonneg fun x hx ↦ by
          rcases hW x (List.mem_of_mem_take (List.mem_of_mem_take hx)) with rfl | rfl <;> omega
      omega
    omega
  · have hfull :=
      slice_sum_toNat_le_maxSubarraySum W (i := 0) (j := W.length) (Nat.zero_le _) le_rfl
    simpa [List.take_length, hW_sum] using hfull

/-- Bound on `maxSubarraySum W` when every entry satisfies `|x| ≤ M`. -/
theorem maxSubarraySum_le_length_mul {W : List ℤ} {M : ℕ} (hM : ∀ x ∈ W, |x| ≤ (M : ℤ)) :
    maxSubarraySum W ≤ W.length * M := by
  rw [maxSubarraySum_le_iff]
  intro i j _ _
  have hsum : ((W.take j).drop i).sum ≤ (((W.take j).drop i).length : ℤ) * (M : ℤ) := by
    have h1 : ∀ L : List ℤ, (∀ x ∈ L, x ≤ (M : ℤ)) → L.sum ≤ (L.length : ℤ) * (M : ℤ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        have ha := hL a (by simp)
        have ht := ih (fun x hx ↦ hL x (by simp [hx]))
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith
    refine h1 _ fun x hx ↦ ?_
    have hmem : x ∈ W := List.mem_of_mem_take (List.mem_of_mem_drop hx)
    exact (le_abs_self x).trans (hM x hmem)
  have hlen : ((W.take j).drop i).length ≤ W.length := by
    simp only [List.length_drop, List.length_take]
    omega
  have hbound : ((W.take j).drop i).sum ≤ (W.length : ℤ) * (M : ℤ) :=
    hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (Nat.cast_nonneg M))
  omega

/-- Monotonicity of `maxSubarraySum` with respect to suffixes (`B ⊆_r A → f(B) ≤ f(A)`). -/
theorem maxSubarraySum_mono_suffix {A B : List ℤ} (h : B <:+ A) :
    maxSubarraySum B ≤ maxSubarraySum A := by
  obtain ⟨P, rfl⟩ := h
  rw [maxSubarraySum_le_iff]
  intro i j hi hj
  have heq : ((P ++ B).take (P.length + j)).drop (P.length + i) = (B.take j).drop i := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]
  rw [← heq]
  exact slice_sum_toNat_le_maxSubarraySum (P ++ B)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)

/-- Monotonicity of `maxSubarraySum` with respect to prefixes (`f(A) ≤ f(A ++ C)`). -/
theorem maxSubarraySum_le_append_right (A C : List ℤ) :
    maxSubarraySum A ≤ maxSubarraySum (A ++ C) := by
  rw [maxSubarraySum_le_iff]
  intro i j hi hj
  have heq : ((A ++ C).take j).drop i = (A.take j).drop i := by
    rw [List.take_append_of_le_length hj]
  rw [← heq]
  exact slice_sum_toNat_le_maxSubarraySum (A ++ C)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)

/-- Monotonicity of `maxSuffixSum` with respect to suffixes (`B ⊆_r A → Suf(B) ≤ Suf(A)`). -/
theorem maxSuffixSum_mono_suffix {A B : List ℤ} (h : B <:+ A) :
    maxSuffixSum B ≤ maxSuffixSum A := by
  obtain ⟨P, rfl⟩ := h
  rw [maxSuffixSum_le_iff]
  intro i hi
  have heq : (P ++ B).drop (P.length + i) = B.drop i := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]
  rw [← heq]
  exact suffix_sum_toNat_le_maxSuffixSum (P ++ B) (by rw [List.length_append]; omega)

/-! ### Basic Decomposition (Section 4.1, `eq:decomposition`) -/

/-- **Basic Decomposition (`eq:decomposition`, Section 4.1)**:
for any two adjacent intervals `A` and `C`,
`f(A ++ C) = max { f(A), f(C), Suf(A) + Pre(C) }`. -/
theorem maxSubarraySum_append (A C : List ℤ) :
    maxSubarraySum (A ++ C) =
      max (maxSubarraySum A) (max (maxSubarraySum C) (maxSuffixSum A + maxPrefixSum C)) := by
  apply le_antisymm
  · rw [maxSubarraySum_le_iff]
    intro i j hi hj
    rw [List.length_append] at hi hj
    by_cases hja : j ≤ A.length
    · have heq : ((A ++ C).take j).drop i = (A.take j).drop i := by
        rw [List.take_append_of_le_length hja]
      rw [heq]
      by_cases hia : i ≤ A.length
      · exact (slice_sum_toNat_le_maxSubarraySum A hia hja).trans (le_max_left _ _)
      · have hnil : (A.take j).drop i = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
        simp [hnil]
    · by_cases hia : A.length ≤ i
      · have heq : ((A ++ C).take j).drop i = (C.take (j - A.length)).drop (i - A.length) := by
          rw [List.take_append, List.take_of_length_le (by omega),
            List.drop_append, List.drop_eq_nil_of_le hia, List.nil_append]
        rw [heq]
        exact (slice_sum_toNat_le_maxSubarraySum C (by omega) (by omega)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · have heq : ((A ++ C).take j).drop i = A.drop i ++ C.take (j - A.length) := by
          rw [List.take_append, List.take_of_length_le (by omega),
            List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
        rw [heq, List.sum_append]
        have hsuf := suffix_sum_toNat_le_maxSuffixSum A (i := i) (by omega)
        have hpre := prefix_sum_toNat_le_maxPrefixSum C (j := j - A.length) (by omega)
        have hle : ((A.drop i).sum + (C.take (j - A.length)).sum).toNat ≤
            maxSuffixSum A + maxPrefixSum C := by omega
        exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine max_le (maxSubarraySum_le_append_right A C) (max_le ?_ ?_)
    · exact maxSubarraySum_mono_suffix (List.suffix_append A C)
    · obtain ⟨i, hi, hsuf⟩ := exists_suffix_eq_maxSuffixSum A
      obtain ⟨j, hj, hpre⟩ := exists_prefix_eq_maxPrefixSum C
      rw [← hsuf, ← hpre]
      by_cases ha : (A.drop i).sum ≤ 0
      · have ha0 : (A.drop i).sum.toNat = 0 := by omega
        rw [ha0, zero_add, hpre]
        exact (maxPrefixSum_le_maxSubarraySum C).trans
          (maxSubarraySum_mono_suffix (List.suffix_append A C))
      · by_cases hc : (C.take j).sum ≤ 0
        · have hc0 : (C.take j).sum.toNat = 0 := by omega
          rw [hc0, add_zero, hsuf]
          exact (maxSuffixSum_le_maxSubarraySum A).trans (maxSubarraySum_le_append_right A C)
        · have heq : ((A ++ C).take (A.length + j)).drop i = A.drop i ++ C.take j := by
            rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
              List.drop_append, Nat.sub_eq_zero_of_le hi, List.drop_zero]
          have hslice := slice_sum_toNat_le_maxSubarraySum (A ++ C)
            (i := i) (j := A.length + j) (by rw [List.length_append]; omega)
            (by rw [List.length_append]; omega)
          rw [heq, List.sum_append] at hslice
          omega

/-- Exact decomposition of the maximum suffix sum under concatenation:
`Suf(A ++ C) = max { Suf(C), max { 0, Suf(A) + sum(C) } }`. -/
theorem maxSuffixSum_append (A C : List ℤ) :
    maxSuffixSum (A ++ C) = max (maxSuffixSum C) ((maxSuffixSum A : ℤ) + C.sum).toNat := by
  apply le_antisymm
  · rw [maxSuffixSum_le_iff]
    intro i hi
    rw [List.length_append] at hi
    by_cases hia : A.length ≤ i
    · rw [List.drop_append, List.drop_eq_nil_of_le hia, List.nil_append]
      exact (suffix_sum_toNat_le_maxSuffixSum C (by omega)).trans (le_max_left _ _)
    · rw [List.drop_append, Nat.sub_eq_zero_of_le (by omega), List.drop_zero, List.sum_append]
      have hsuf := suffix_sum_le_maxSuffixSum A (i := i) (by omega)
      have hle : ((A.drop i).sum + C.sum).toNat ≤ ((maxSuffixSum A : ℤ) + C.sum).toNat := by omega
      exact hle.trans (le_max_right _ _)
  · refine max_le (maxSuffixSum_mono_suffix (List.suffix_append A C)) ?_
    obtain ⟨i, hi, hsuf⟩ := exists_suffix_eq_maxSuffixSum A
    by_cases h0 : maxSuffixSum A = 0
    · rw [h0, Nat.cast_zero, zero_add]
      have hC : C.sum.toNat ≤ maxSuffixSum C := by
        simpa using suffix_sum_toNat_le_maxSuffixSum C (i := 0) (Nat.zero_le _)
      exact hC.trans (maxSuffixSum_mono_suffix (List.suffix_append A C))
    · have hsum_eq : (A.drop i).sum = (maxSuffixSum A : ℤ) := by omega
      have hdrop : (A ++ C).drop i = A.drop i ++ C := by
        rw [List.drop_append, Nat.sub_eq_zero_of_le hi, List.drop_zero]
      have hle := suffix_sum_toNat_le_maxSuffixSum (A ++ C) (i := i)
        (by rw [List.length_append]; omega)
      rw [hdrop, List.sum_append, hsum_eq] at hle
      exact hle

/-- One-step suffix recurrence: `Suf(A ++ [x]) = max(0, Suf(A) + x)`. -/
theorem maxSuffixSum_append_singleton (A : List ℤ) (x : ℤ) :
    maxSuffixSum (A ++ [x]) = ((maxSuffixSum A : ℤ) + x).toNat := by
  rw [maxSuffixSum_append, maxSuffixSum_singleton, List.sum_singleton]
  omega

/-- One-step maximum subarray sum recurrence: `f(A ++ [x]) = max(f(A), Suf(A ++ [x]))`. -/
theorem maxSubarraySum_append_singleton (A : List ℤ) (x : ℤ) :
    maxSubarraySum (A ++ [x]) = max (maxSubarraySum A) (maxSuffixSum (A ++ [x])) := by
  rw [maxSubarraySum_append, maxSubarraySum_singleton, maxPrefixSum_singleton,
    maxSuffixSum_append_singleton]
  have hsuf : maxSuffixSum A ≤ maxSubarraySum A := maxSuffixSum_le_maxSubarraySum A
  omega

/-! ### Weakly Additive Functions (Section 2.1, `def:weakly_additive`) -/

/-- Definition 2.1 (`def:weakly_additive`): a function `f` on intervals is *weakly additive*
(superadditive version) with bound `B` on intervals of length at most `n` and constant `C_f ≥ 1`
if `f(A) ≤ B` on intervals of length at most `n`, and for every pair of adjacent intervals
`A` and `B'`, `f(A) + f(B') ≤ f(A ++ B') ≤ C_f * (f(A) + f(B'))`. -/
structure IsWeaklyAdditive {γ : Type*} (n B : ℕ) (C_f : ℝ) (f : List γ → ℕ) : Prop where
  /-- Constant lower bound `1 ≤ C_f`. -/
  one_le_const : 1 ≤ C_f
  /-- Value bound `f(A) ≤ B` on window-sized intervals. -/
  le_bound : ∀ A : List γ, A.length ≤ n → f A ≤ B
  /-- Superadditivity: `f(A) + f(B') ≤ f(A ++ B')`. -/
  superadditive : ∀ A B' : List γ, f A + f B' ≤ f (A ++ B')
  /-- Approximate upper additivity: `f(A ++ B') ≤ C_f * (f(A) + f(B'))`. -/
  upper_additive : ∀ A B' : List γ, (f (A ++ B') : ℝ) ≤ C_f * ((f A : ℝ) + (f B' : ℝ))

/-- An *additive* interval function (Definition 2.1 with `C_f = 1`): `f(A ++ B') = f(A) + f(B')`. -/
def IsAdditive {γ : Type*} (n B : ℕ) (f : List γ → ℕ) : Prop :=
  IsWeaklyAdditive n B 1 f

/-- An additive function satisfies exact additivity `f(A ++ B') = f(A) + f(B')`. -/
theorem IsAdditive.map_append {γ : Type*} {n B : ℕ} {f : List γ → ℕ}
    (hf : IsAdditive n B f) (A B' : List γ) : f (A ++ B') = f A + f B' := by
  have h1 := hf.superadditive A B'
  have h2 := hf.upper_additive A B'
  rw [one_mul] at h2
  have h2' : f (A ++ B') ≤ f A + f B' := by exact_mod_cast h2
  omega

/-- Section 2.1 example: counting `1`s in a bit stream is additive (`C_f = 1`) with bound `n`. -/
theorem countOnes_isAdditive (n : ℕ) : IsAdditive n n (fun A : List Bool ↦ A.count true) where
  one_le_const := le_rfl
  le_bound A hA := (List.count_le_length).trans hA
  superadditive A B' := by rw [List.count_append]
  upper_additive A B' := by simp [List.count_append]

/-! ### Smooth Functions (Section 3, `def:smooth`, and Footnote 3) -/

/-- Definition 3.1 (`def:smooth`): for `0 < β ≤ α < 1`, a nonnegative interval function `f` is
`(α, β)`-smooth if it is nondecreasing under suffix inclusion and satisfies stability under
right extension: whenever `B ⊆_r A` and `(1 - β) * f(A) ≤ f(B)`, we have
`(1 - α) * f(A ++ C) ≤ f(B ++ C)` for every adjacent interval `C`. -/
structure IsSmooth {γ : Type*} (α β : ℝ) (f : List γ → ℕ) : Prop where
  /-- Positivity of `β`. -/
  beta_pos : 0 < β
  /-- Ordering `β ≤ α`. -/
  beta_le_alpha : β ≤ α
  /-- Strict upper bound `α < 1`. -/
  alpha_lt_one : α < 1
  /-- Monotonicity with respect to suffixes: `B ⊆_r A → f(B) ≤ f(A)`. -/
  mono_suffix : ∀ {A B : List γ}, B <:+ A → f B ≤ f A
  /-- Extension stability. -/
  ext_stable : ∀ {A B : List γ} (C : List γ),
    B <:+ A → (1 - β) * (f A : ℝ) ≤ (f B : ℝ) →
      (1 - α) * (f (A ++ C) : ℝ) ≤ (f (B ++ C) : ℝ)

/-- Footnote 3 (Section 4.5): `(α, β)`-smoothness for monotonically nonincreasing positive
interval functions (such as the minimum over a nonempty interval). -/
structure IsDecreasingSmooth {γ : Type*} (α β : ℝ) (f : List γ → ℕ) : Prop where
  /-- Positivity of `β`. -/
  beta_pos : 0 < β
  /-- Ordering `β ≤ α`. -/
  beta_le_alpha : β ≤ α
  /-- Antitonicity with respect to suffixes: `B ⊆_r A → f(A) ≤ f(B)`. -/
  anti_suffix : ∀ {A B : List γ}, B ≠ [] → B <:+ A → f A ≤ f B
  /-- Extension stability for nonincreasing functions. -/
  ext_stable : ∀ {A B : List γ} (C : List γ),
    B ≠ [] → B <:+ A → (f B : ℝ) ≤ (1 + β) * (f A : ℝ) →
      (f (B ++ C) : ℝ) ≤ (1 + α) * (f (A ++ C) : ℝ)

end Papers.arxiv_2604_23168
