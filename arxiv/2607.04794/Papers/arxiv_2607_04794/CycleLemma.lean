module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Engel's Interval
   Packing Problem in the Boolean Lattice", arXiv:2607.04794, https://arxiv.org/abs/2607.04794.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04794/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Negative-Sum Cycle Lemma, Cyclic Intervals, and Discrete Intermediate Values

Cycle lemma, cyclic half-open intervals `[d, e)` on `Fin N`, cyclic
adjacency between disjoint nonempty subsets, and discrete intermediate value / first-occurrence
index lemmas for sequences with upward steps at most `1`.

## Main declarations

- `prefixSum`, `cyclicPartialSum`, `maxPrefixSum`: prefix sums, cyclic partial sums, and maximum
  prefix sum of an integer sequence `a : Fin N → ℤ`.
- `existsUnique_cyclicPartialSum_neg`: the negative-sum cycle lemma, proved
  for any integer sequence `a : Fin N → ℤ` with total sum `-1`.
- `cyclicDist`, `cyclicIco`, `sum_cyclicIco_eq_cyclicPartialSum`, `cyclicIco_union_cyclicIco`,
  `disjoint_cyclicIco`, `exists_cyclic_adj_of_disjoint_nonempty`: cyclic half-open intervals on
  `Fin N` and cyclic successor pairs across disjoint nonempty subsets.
- `exists_prefixSum_eq_of_step_le_one`, `firstPrefixIndex`: discrete intermediate value theorem and
  first-occurrence index for integer sequences with steps `≤ 1`.

## Source correspondence

- `Engel_s_interval_packing_problems.tex`: Section 2, Lemma
  `\label{lem:cycle}` (lines 153–221), first-occurrence indices (lines 279–283), and cyclic
  intervals (lines 519–533).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04794

section PrefixAndCyclicSums

/-- Prefix sum $s_k = \sum_{i < k} a_i$ of a sequence `a : Fin N → ℤ`. -/
def prefixSum {N : ℕ} (a : Fin N → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), a i

/-- Definitional unfolding of `prefixSum`. -/
theorem prefixSum_def {N : ℕ} (a : Fin N → ℤ) (k : ℕ) :
    prefixSum a k = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k), a i := by
  rfl

/-- `prefixSum a 0 = 0`. -/
@[simp]
theorem prefixSum_zero {N : ℕ} (a : Fin N → ℤ) : prefixSum a 0 = 0 := by
  simp [prefixSum]

/-- Recurrence `prefixSum a (k + 1) = prefixSum a k + a ⟨k, hk⟩` for `k < N`. -/
theorem prefixSum_succ {N : ℕ} (a : Fin N → ℤ) {k : ℕ} (hk : k < N) :
    prefixSum a (k + 1) = prefixSum a k + a ⟨k, hk⟩ := by
  let S₀ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < k
  let S₁ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < k + 1
  have hS : S₁ = insert ⟨k, hk⟩ S₀ := by
    ext i
    simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hnot : (⟨k, hk⟩ : Fin N) ∉ S₀ := by
    simp [S₀]
  change ∑ i ∈ S₁, a i = (∑ i ∈ S₀, a i) + a ⟨k, hk⟩
  rw [hS, Finset.sum_insert hnot, add_comm]

/-- For `N ≤ k`, `prefixSum a k` equals the total sum `∑ i : Fin N, a i`. -/
theorem prefixSum_of_le {N : ℕ} (a : Fin N → ℤ) {k : ℕ} (hk : N ≤ k) :
    prefixSum a k = ∑ i : Fin N, a i := by
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ i.1 < k) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le i.isLt hk
  rw [prefixSum, hfilt]

/-- `prefixSum a N` equals the total sum `∑ i : Fin N, a i`. -/
@[simp]
theorem prefixSum_self {N : ℕ} (a : Fin N → ℤ) : prefixSum a N = ∑ i : Fin N, a i :=
  prefixSum_of_le a le_rfl

/-- Difference formula: for `a₀ ≤ b₀ ≤ N`, `prefixSum a b₀ - prefixSum a a₀` sums `a` over
`Finset.range (b₀ - a₀)` shifted by `a₀`. -/
theorem prefixSum_sub_prefixSum_range {N : ℕ} (a : Fin N → ℤ) {a₀ b₀ : ℕ}
    (hab : a₀ ≤ b₀) (hb : b₀ ≤ N) :
    prefixSum a b₀ - prefixSum a a₀ =
      ∑ i ∈ Finset.range (b₀ - a₀),
        if h : a₀ + i < N then a ⟨a₀ + i, h⟩ else 0 := by
  induction b₀ with
  | zero =>
    have ha : a₀ = 0 := by omega
    subst ha
    simp
  | succ b₀ ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hb₀ : b₀ < N := by omega
      have hlen : b₀ + 1 - a₀ = (b₀ - a₀) + 1 := by omega
      have hidx : a₀ + (b₀ - a₀) = b₀ := by omega
      rw [prefixSum_succ a hb₀, hlen, Finset.sum_range_succ, ← ih (by omega) (by omega)]
      simp only [hidx, hb₀, ↓reduceDIte]
      ring

/-- Cyclic partial sum $\sum_{i=0}^j a_{v + i \bmod N}$ of length `j + 1` starting at `v`. -/
def cyclicPartialSum {N : ℕ} (a : Fin N → ℤ) (v : Fin N) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1), a ⟨(v.1 + i) % N, Nat.mod_lt _ v.pos⟩

/-- Definitional unfolding of `cyclicPartialSum`. -/
theorem cyclicPartialSum_def {N : ℕ} (a : Fin N → ℤ) (v : Fin N) (j : ℕ) :
    cyclicPartialSum a v j =
      ∑ i ∈ Finset.range (j + 1), a ⟨(v.1 + i) % N, Nat.mod_lt _ v.pos⟩ := by
  rfl

/-- At `j = 0`, `cyclicPartialSum a v 0 = a v`. -/
@[simp]
theorem cyclicPartialSum_zero {N : ℕ} (a : Fin N → ℤ) (v : Fin N) :
    cyclicPartialSum a v 0 = a v := by
  simp [cyclicPartialSum, Nat.mod_eq_of_lt v.isLt]

/-- Recurrence for `cyclicPartialSum` at `j + 1`. -/
theorem cyclicPartialSum_succ {N : ℕ} (a : Fin N → ℤ) (v : Fin N) (j : ℕ) :
    cyclicPartialSum a v (j + 1) =
      cyclicPartialSum a v j + a ⟨(v.1 + (j + 1)) % N, Nat.mod_lt _ v.pos⟩ := by
  simp [cyclicPartialSum, Finset.sum_range_succ]

/-- When `v.1 + j < N`, `cyclicPartialSum a v j = prefixSum a (v.1 + j + 1) - prefixSum a v.1`. -/
theorem cyclicPartialSum_eq_sub_of_lt {N : ℕ} (a : Fin N → ℤ) {v : Fin N} {j : ℕ}
    (hvj : v.1 + j < N) :
    cyclicPartialSum a v j = prefixSum a (v.1 + j + 1) - prefixSum a v.1 := by
  rw [prefixSum_sub_prefixSum_range a (by omega) (by omega), cyclicPartialSum_def]
  have hlen : v.1 + j + 1 - v.1 = j + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlt : v.1 + i < N := by omega
  simp [hlt, Nat.mod_eq_of_lt hlt]

/-- When `N ≤ v.1 + j` and `j < N`, `cyclicPartialSum a v j` splits at `N` into
`(prefixSum a N - prefixSum a v.1) + prefixSum a (v.1 + j + 1 - N)`. -/
theorem cyclicPartialSum_eq_add_of_ge {N : ℕ} (a : Fin N → ℤ) {v : Fin N} {j : ℕ}
    (hge : N ≤ v.1 + j) (hj : j < N) :
    cyclicPartialSum a v j =
      (prefixSum a N - prefixSum a v.1) + prefixSum a (v.1 + j + 1 - N) := by
  let k₁ : ℕ := N - v.1
  let k₂ : ℕ := v.1 + j + 1 - N
  have hlen : j + 1 = k₁ + k₂ := by omega
  rw [cyclicPartialSum_def, hlen, Finset.sum_range_add]
  have hleft :
      ∑ i ∈ Finset.range k₁, a ⟨(v.1 + i) % N, Nat.mod_lt _ v.pos⟩ =
        prefixSum a N - prefixSum a v.1 := by
    rw [prefixSum_sub_prefixSum_range a (Nat.le_of_lt v.isLt) le_rfl]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k₁ := Finset.mem_range.mp hi
    have hlt : v.1 + i < N := by omega
    simp [hlt, Nat.mod_eq_of_lt hlt]
  have hright :
      ∑ i ∈ Finset.range k₂, a ⟨(v.1 + (k₁ + i)) % N, Nat.mod_lt _ v.pos⟩ =
        prefixSum a k₂ := by
    have hsub := prefixSum_sub_prefixSum_range a (Nat.zero_le k₂) (by omega : k₂ ≤ N)
    rw [prefixSum_zero, sub_zero, Nat.sub_zero] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k₂ := Finset.mem_range.mp hi
    have hiN : i < N := by omega
    have hmod : (v.1 + (k₁ + i)) % N = i := by
      have heq : v.1 + (k₁ + i) = N + i := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hiN]
    simp [hiN, hmod]
  rw [hleft, hright]

/-- Maximum of the prefix sums $s_0, s_1, \dots, s_N$ of `a : Fin N → ℤ`. -/
def maxPrefixSum {N : ℕ} (a : Fin N → ℤ) : ℤ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (prefixSum a)

/-- Definitional unfolding of `maxPrefixSum`. -/
theorem maxPrefixSum_def {N : ℕ} (a : Fin N → ℤ) :
    maxPrefixSum a =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (prefixSum a) := by
  rfl

/-- Every prefix sum `prefixSum a k` with `k ≤ N` is at most `maxPrefixSum a`. -/
theorem prefixSum_le_maxPrefixSum {N : ℕ} (a : Fin N → ℤ) {k : ℕ} (hk : k ≤ N) :
    prefixSum a k ≤ maxPrefixSum a :=
  Finset.le_sup' (prefixSum a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- `0 ≤ maxPrefixSum a` since `prefixSum a 0 = 0`. -/
theorem zero_le_maxPrefixSum {N : ℕ} (a : Fin N → ℤ) : 0 ≤ maxPrefixSum a := by
  simpa using prefixSum_le_maxPrefixSum a (Nat.zero_le N)

/-- `maxPrefixSum a` is attained by `prefixSum a k` for some `k ≤ N`. -/
theorem exists_prefixSum_eq_maxPrefixSum {N : ℕ} (a : Fin N → ℤ) :
    ∃ k : ℕ, k ≤ N ∧ prefixSum a k = maxPrefixSum a := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (prefixSum a)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hmax.symm⟩

end PrefixAndCyclicSums

section CyclicIntervals

/-- Clockwise cyclic distance from `d` to `x` on `Fin N`, taking values in `{0, …, N - 1}`. -/
def cyclicDist {N : ℕ} (d x : Fin N) : ℕ :=
  if d.1 ≤ x.1 then x.1 - d.1 else N + x.1 - d.1

/-- Definitional unfolding of `cyclicDist`. -/
theorem cyclicDist_def {N : ℕ} (d x : Fin N) :
    cyclicDist d x = if d.1 ≤ x.1 then x.1 - d.1 else N + x.1 - d.1 := by
  rfl

/-- `cyclicDist d x < N` for all `d, x : Fin N`. -/
theorem cyclicDist_lt {N : ℕ} (d x : Fin N) : cyclicDist d x < N := by
  have hd : d.1 < N := d.isLt
  have hx : x.1 < N := x.isLt
  rw [cyclicDist_def]
  split_ifs <;> omega

/-- `cyclicDist d x = 0 ↔ x = d`. -/
@[simp]
theorem cyclicDist_eq_zero_iff {N : ℕ} {d x : Fin N} : cyclicDist d x = 0 ↔ x = d := by
  have hd : d.1 < N := d.isLt
  have hx : x.1 < N := x.isLt
  rw [cyclicDist_def, Fin.ext_iff]
  split_ifs <;> omega

/-- `(d.1 + cyclicDist d x) % N = x.1`. -/
theorem add_cyclicDist_mod {N : ℕ} (d x : Fin N) :
    (d.1 + cyclicDist d x) % N = x.1 := by
  have hd : d.1 < N := d.isLt
  have hx : x.1 < N := x.isLt
  rw [cyclicDist_def]
  split_ifs with h
  · have heq : d.1 + (x.1 - d.1) = x.1 := by omega
    rw [heq, Nat.mod_eq_of_lt hx]
  · have heq : d.1 + (N + x.1 - d.1) = N + x.1 := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hx]

/-- Uniqueness of cyclic distance from modular equation: if `k < N` and `(d.1 + k) % N = x.1`,
then `cyclicDist d x = k`. -/
theorem cyclicDist_eq_of_add_mod {N : ℕ} {d x : Fin N} {k : ℕ} (hk : k < N)
    (hmod : (d.1 + k) % N = x.1) : cyclicDist d x = k := by
  have hd : d.1 < N := d.isLt
  have hx : x.1 < N := x.isLt
  rw [cyclicDist_def]
  rcases lt_or_ge (d.1 + k) N with hlt | hge
  · have hm : (d.1 + k) % N = d.1 + k := Nat.mod_eq_of_lt hlt
    have hdx : x.1 = d.1 + k := by omega
    split_ifs <;> omega
  · let r := d.1 + k - N
    have hr : r < N := by omega
    have hm : (d.1 + k) % N = r := by
      have heq : d.1 + k = N + r := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    have hdx : x.1 = r := by omega
    split_ifs <;> omega

/-- Additivity of `cyclicDist` when the sum stays below `N`. -/
theorem cyclicDist_add_of_lt {N : ℕ} {a b c : Fin N}
    (hlt : cyclicDist a b + cyclicDist b c < N) :
    cyclicDist a c = cyclicDist a b + cyclicDist b c := by
  apply cyclicDist_eq_of_add_mod hlt
  have h1 := add_cyclicDist_mod a b
  have h2 := add_cyclicDist_mod b c
  rw [← Nat.add_assoc, Nat.add_mod (a.1 + cyclicDist a b) (cyclicDist b c) N, h1,
    Nat.mod_eq_of_lt (cyclicDist_lt b c), h2]

/-- Complementary cyclic distances sum to `N` when `x ≠ d`. -/
theorem cyclicDist_add_symm {N : ℕ} {d x : Fin N} (h : x ≠ d) :
    cyclicDist d x + cyclicDist x d = N := by
  have hd : d.1 < N := d.isLt
  have hx : x.1 < N := x.isLt
  have hval : x.1 ≠ d.1 := Fin.val_ne_of_ne h
  simp only [cyclicDist_def]
  split_ifs <;> omega

/-- Cyclic half-open interval `[d, e)` on `Fin N`, defined as
`{x : Fin N | cyclicDist d x < cyclicDist d e}`. -/
def cyclicIco {N : ℕ} (d e : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ cyclicDist d x < cyclicDist d e

/-- Definitional unfolding of `cyclicIco`. -/
theorem cyclicIco_def {N : ℕ} (d e : Fin N) :
    cyclicIco d e = Finset.univ.filter fun x ↦ cyclicDist d x < cyclicDist d e := by
  rfl

/-- Membership characterization for `cyclicIco`. -/
@[simp]
theorem mem_cyclicIco {N : ℕ} {d e x : Fin N} :
    x ∈ cyclicIco d e ↔ cyclicDist d x < cyclicDist d e := by
  simp [cyclicIco]

/-- `d ∈ cyclicIco d e` if and only if `d ≠ e`. -/
theorem left_mem_cyclicIco_iff {N : ℕ} {d e : Fin N} : d ∈ cyclicIco d e ↔ d ≠ e := by
  rw [mem_cyclicIco, cyclicDist_eq_zero_iff.mpr rfl, Nat.pos_iff_ne_zero, Ne,
    cyclicDist_eq_zero_iff, eq_comm]

/-- `e ∉ cyclicIco d e`. -/
theorem right_notMem_cyclicIco {N : ℕ} (d e : Fin N) : e ∉ cyclicIco d e := by
  simp [mem_cyclicIco]

/-- For `d ≠ e`, `cyclicIco d e` and `cyclicIco e d` are disjoint. -/
theorem disjoint_cyclicIco {N : ℕ} {d e : Fin N} (hne : d ≠ e) :
    Disjoint (cyclicIco d e) (cyclicIco e d) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_cyclicIco] at hx₁ hx₂
  by_cases hxd : x = d
  · subst hxd
    exact lt_irrefl _ hx₂
  · by_cases hxe : x = e
    · subst hxe
      exact lt_irrefl _ hx₁
    · have hde := cyclicDist_add_symm hne.symm
      have hsum : cyclicDist d x + cyclicDist e x < N := by omega
      have hex := cyclicDist_add_symm hxe
      have hltN : cyclicDist d x + cyclicDist x e < N := by
        have htri : cyclicDist d e = cyclicDist d x + cyclicDist x e := by
          have hd : d.1 < N := d.isLt
          have he : e.1 < N := e.isLt
          have hx' : x.1 < N := x.isLt
          simp only [cyclicDist_def] at hx₁ ⊢
          split_ifs at hx₁ ⊢ <;> omega
        exact htri ▸ cyclicDist_lt d e
      have htri2 := cyclicDist_add_of_lt (a := e) (b := d) (c := x) (by omega)
      omega

/-- For `d ≠ e`, `cyclicIco d e ∪ cyclicIco e d = Finset.univ`. -/
theorem cyclicIco_union_cyclicIco {N : ℕ} {d e : Fin N} (hne : d ≠ e) :
    cyclicIco d e ∪ cyclicIco e d = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_cyclicIco, Finset.mem_univ, iff_true]
  by_cases hxd : x = d
  · subst hxd
    left
    rw [cyclicDist_eq_zero_iff.mpr rfl, Nat.pos_iff_ne_zero]
    exact fun h ↦ hne.symm (cyclicDist_eq_zero_iff.mp h)
  · by_cases hxe : x = e
    · subst hxe
      right
      rw [cyclicDist_eq_zero_iff.mpr rfl, Nat.pos_iff_ne_zero]
      exact fun h ↦ hne (cyclicDist_eq_zero_iff.mp h)
    · have hd : d.1 < N := d.isLt
      have he : e.1 < N := e.isLt
      have hx : x.1 < N := x.isLt
      have hvd : x.1 ≠ d.1 := Fin.val_ne_of_ne hxd
      have hve : x.1 ≠ e.1 := Fin.val_ne_of_ne hxe
      have hde : d.1 ≠ e.1 := Fin.val_ne_of_ne hne
      simp only [cyclicDist_def]
      split_ifs <;> omega

/-- Sum of `a : Fin N → ℤ` over `cyclicIco d e` equals
`cyclicPartialSum a d (cyclicDist d e - 1)` when `d ≠ e`. -/
theorem sum_cyclicIco_eq_cyclicPartialSum {N : ℕ} (a : Fin N → ℤ) {d e : Fin N} (hne : d ≠ e) :
    ∑ x ∈ cyclicIco d e, a x = cyclicPartialSum a d (cyclicDist d e - 1) := by
  have hpos : 0 < cyclicDist d e :=
    Nat.pos_iff_ne_zero.mpr fun h ↦ hne.symm (cyclicDist_eq_zero_iff.mp h)
  have hlen : cyclicDist d e - 1 + 1 = cyclicDist d e := by omega
  rw [cyclicPartialSum_def, hlen]
  refine Finset.sum_bij (fun x _ ↦ cyclicDist d x) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (mem_cyclicIco.mp hx)
  · intro x _ y _ hxy
    apply Fin.ext
    rw [← add_cyclicDist_mod d x, ← add_cyclicDist_mod d y, hxy]
  · intro i hi
    have hi_lt : i < cyclicDist d e := Finset.mem_range.mp hi
    have hiN : i < N := lt_trans hi_lt (cyclicDist_lt d e)
    let x : Fin N := ⟨(d.1 + i) % N, Nat.mod_lt _ d.pos⟩
    have hdist : cyclicDist d x = i :=
      cyclicDist_eq_of_add_mod hiN rfl
    exact ⟨x, mem_cyclicIco.mpr (hdist.symm ▸ hi_lt), hdist⟩
  · intro x _
    exact congrArg a (Fin.ext (add_cyclicDist_mod d x).symm)

/-- Given disjoint nonempty subsets `D, E : Finset (Fin N)`, there exist `d ∈ D` and `e ∈ E`
such that `e` is the cyclic successor of `d` in `D ∪ E`, i.e., `(cyclicIco d e).erase d` is
disjoint from `D ∪ E`. -/
theorem exists_cyclic_adj_of_disjoint_nonempty {N : ℕ} {D E : Finset (Fin N)}
    (hDE : Disjoint D E) (hD : D.Nonempty) (hE : E.Nonempty) :
    ∃ d ∈ D, ∃ e ∈ E, Disjoint ((cyclicIco d e).erase d) (D ∪ E) := by
  classical
  obtain ⟨d₀, hd₀⟩ := hD
  let distSet : Finset ℕ := E.image (cyclicDist d₀)
  have hdist_ne : distSet.Nonempty := hE.image (cyclicDist d₀)
  obtain ⟨e, heE, hme⟩ := Finset.mem_image.mp (Finset.min'_mem distSet hdist_ne)
  have hd₀e : d₀ ≠ e := fun h ↦ Finset.disjoint_left.mp hDE hd₀ (h ▸ heE)
  have hnoE : ∀ x ∈ cyclicIco d₀ e, x ∉ E := by
    intro x hx hxE
    have hle : distSet.min' hdist_ne ≤ cyclicDist d₀ x :=
      Finset.min'_le distSet _ (Finset.mem_image_of_mem _ hxE)
    have hlt : cyclicDist d₀ x < cyclicDist d₀ e := mem_cyclicIco.mp hx
    omega
  let D' : Finset (Fin N) := (cyclicIco d₀ e) ∩ D
  have hD'ne : D'.Nonempty :=
    ⟨d₀, Finset.mem_inter.mpr ⟨left_mem_cyclicIco_iff.mpr hd₀e, hd₀⟩⟩
  obtain ⟨d, hdD', hdmax⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (D'.image (cyclicDist d₀)) (hD'ne.image _))
  rw [Finset.mem_inter] at hdD'
  have hd_in_I : d ∈ cyclicIco d₀ e := hdD'.1
  have hdD : d ∈ D := hdD'.2
  refine ⟨d, hdD, e, heE, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx hxU
  rw [Finset.mem_erase, mem_cyclicIco] at hx
  have hxd : x ≠ d := hx.1
  have hdist_dx_lt : cyclicDist d x < cyclicDist d e := hx.2
  have hd₀_lt_e : cyclicDist d₀ d < cyclicDist d₀ e := mem_cyclicIco.mp hd_in_I
  have htri_de : cyclicDist d₀ e = cyclicDist d₀ d + cyclicDist d e := by
    have hd₀_lt : d₀.1 < N := d₀.isLt
    have hd_lt : d.1 < N := d.isLt
    have he_lt : e.1 < N := e.isLt
    simp only [cyclicDist_def] at hd₀_lt_e ⊢
    split_ifs at hd₀_lt_e ⊢ <;> omega
  have hltN : cyclicDist d₀ d + cyclicDist d x < N := by
    have hlt_e : cyclicDist d₀ d + cyclicDist d x < cyclicDist d₀ e := by omega
    exact lt_trans hlt_e (cyclicDist_lt d₀ e)
  have htri_dx : cyclicDist d₀ x = cyclicDist d₀ d + cyclicDist d x :=
    cyclicDist_add_of_lt hltN
  have hx_in_d₀e : x ∈ cyclicIco d₀ e := by
    rw [mem_cyclicIco]
    omega
  rcases Finset.mem_union.mp hxU with hxD | hxE
  · have hxD' : x ∈ D' := Finset.mem_inter.mpr ⟨hx_in_d₀e, hxD⟩
    have hle : cyclicDist d₀ x ≤ (D'.image (cyclicDist d₀)).max' (hD'ne.image _) :=
      Finset.le_max' (D'.image (cyclicDist d₀)) _ (Finset.mem_image_of_mem _ hxD')
    have hpos_dx : 0 < cyclicDist d x :=
      Nat.pos_iff_ne_zero.mpr fun h ↦ hxd (cyclicDist_eq_zero_iff.mp h)
    omega
  · exact hnoE x hx_in_d₀e hxE

end CyclicIntervals

section CycleLemma

/-- **Negative-sum cycle lemma**: if `a : Fin N → ℤ` has total sum `-1`, there exists a unique
cyclic starting index `v : Fin N` such that all cyclic partial sums `cyclicPartialSum a v j`
(`0 ≤ j < N`) are strictly negative. -/
theorem existsUnique_cyclicPartialSum_neg {N : ℕ} (a : Fin N → ℤ) (hsum : ∑ i : Fin N, a i = -1) :
    ∃! v : Fin N, ∀ j : ℕ, j < N → cyclicPartialSum a v j < 0 := by
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hsum
  let M : ℤ := maxPrefixSum a
  have hM0 : 0 ≤ M := zero_le_maxPrefixSum a
  have hsN : prefixSum a N = -1 := by
    rw [prefixSum_self, hsum]
  let S : Finset ℕ := (Finset.range N).filter fun k ↦ prefixSum a k = M
  have hSne : S.Nonempty := by
    obtain ⟨k, hkN, hkM⟩ := exists_prefixSum_eq_maxPrefixSum a
    have hklt : k < N := by
      rcases eq_or_lt_of_le hkN with rfl | hlt
      · exfalso
        omega
      · exact hlt
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hkM⟩⟩
  let p : ℕ := S.max' hSne
  have hp_mem : p ∈ S := Finset.max'_mem S hSne
  have hp_lt : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  have hp_eq : prefixSum a p = M := (Finset.mem_filter.mp hp_mem).2
  have hp_last : ∀ k, p < k → k ≤ N → prefixSum a k < M := by
    intro k hpk hkN
    have hle : prefixSum a k ≤ M := prefixSum_le_maxPrefixSum a hkN
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    rcases eq_or_lt_of_le hkN with rfl | hklt
    · omega
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hEq⟩
      have hkp : k ≤ p := Finset.le_max' S k hkS
      omega
  let v : Fin N := ⟨p, hp_lt⟩
  have hv_val : v.1 = p := rfl
  have hv : ∀ j : ℕ, j < N → cyclicPartialSum a v j < 0 := by
    intro j hj
    rcases lt_or_ge (v.1 + j) N with hlt | hge
    · rw [cyclicPartialSum_eq_sub_of_lt a hlt]
      have hltM : prefixSum a (v.1 + j + 1) < M := hp_last (v.1 + j + 1) (by omega) (by omega)
      have hvM : prefixSum a v.1 = M := hp_eq
      omega
    · rw [cyclicPartialSum_eq_add_of_ge a hge hj]
      have hleM : prefixSum a (v.1 + j + 1 - N) ≤ M :=
        prefixSum_le_maxPrefixSum a (by omega)
      have hvM : prefixSum a v.1 = M := hp_eq
      omega
  refine ⟨v, hv, ?_⟩
  intro v' hv'
  by_contra hne
  have hv_v' : v ≠ v' := Ne.symm hne
  have hunion := cyclicIco_union_cyclicIco hv_v'
  have hdisj := disjoint_cyclicIco hv_v'
  have hpart : ∑ i : Fin N, a i = (∑ x ∈ cyclicIco v v', a x) + ∑ x ∈ cyclicIco v' v, a x := by
    rw [← Finset.sum_union hdisj, hunion]
  have hd₁ : cyclicDist v v' - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) (cyclicDist_lt v v')
  have hd₂ : cyclicDist v' v - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) (cyclicDist_lt v' v)
  have hs₁ : ∑ x ∈ cyclicIco v v', a x < 0 := by
    rw [sum_cyclicIco_eq_cyclicPartialSum a hv_v']
    exact hv _ hd₁
  have hs₂ : ∑ x ∈ cyclicIco v' v, a x < 0 := by
    rw [sum_cyclicIco_eq_cyclicPartialSum a hne]
    exact hv' _ hd₂
  omega

end CycleLemma

section DiscreteIVT

/-- **Discrete intermediate value property**: if `a : Fin N → ℤ` satisfies `a i ≤ 1` for all `i`,
then every integer `m` with `0 ≤ m ≤ maxPrefixSum a` occurs as `prefixSum a k` for some
`k ≤ N`. -/
theorem exists_prefixSum_eq_of_step_le_one {N : ℕ} (a : Fin N → ℤ) (ha : ∀ i : Fin N, a i ≤ 1)
    {m : ℤ} (hm₀ : 0 ≤ m) (hmM : m ≤ maxPrefixSum a) :
    ∃ k : ℕ, k ≤ N ∧ prefixSum a k = m := by
  obtain ⟨k₀, hk₀N, hk₀M⟩ := exists_prefixSum_eq_maxPrefixSum a
  have step_bound : ∀ k < N, prefixSum a (k + 1) ≤ prefixSum a k + 1 := by
    intro k hk
    rw [prefixSum_succ a hk]
    linarith [ha ⟨k, hk⟩]
  have ivt : ∀ k ≤ N, ∀ t : ℤ, 0 ≤ t → t ≤ prefixSum a k →
      ∃ j ≤ k, prefixSum a j = t := by
    intro k
    induction k with
    | zero =>
      intro _ t ht₀ htle
      rw [prefixSum_zero] at htle
      exact ⟨0, le_rfl, by rw [prefixSum_zero]; omega⟩
    | succ k ih =>
      intro hk t ht₀ htle
      rcases le_or_gt t (prefixSum a k) with hle | hgt
      · obtain ⟨j, hjk, hj⟩ := ih (Nat.le_of_succ_le hk) t ht₀ hle
        exact ⟨j, hjk.trans (Nat.le_succ k), hj⟩
      · have hstep : prefixSum a (k + 1) ≤ prefixSum a k + 1 := step_bound k (by omega)
        have hteq : t = prefixSum a (k + 1) := by omega
        exact ⟨k + 1, le_rfl, hteq.symm⟩
  obtain ⟨j, hj, hjm⟩ := ivt k₀ hk₀N m hm₀ (hk₀M ▸ hmM)
  exact ⟨j, hj.trans hk₀N, hjm⟩

/-- For an integer sequence `a : Fin N → ℤ` with `a i ≤ 1`, and `1 ≤ m ≤ maxPrefixSum a`,
`firstPrefixIndex` returns the unique index `v : Fin N` such that `v.1 + 1` is the first time
`prefixSum a` attains `m`. -/
noncomputable def firstPrefixIndex {N : ℕ} (a : Fin N → ℤ) (ha : ∀ i : Fin N, a i ≤ 1)
    (m : ℤ) (hm₁ : 1 ≤ m) (hmM : m ≤ maxPrefixSum a) : Fin N :=
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ prefixSum a k = m
  have hSne : S.Nonempty := by
    obtain ⟨k, hkN, hkm⟩ := exists_prefixSum_eq_of_step_le_one a ha (by omega) hmM
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hkm⟩⟩
  let kmin := S.min' hSne
  have hkmin_mem : kmin ∈ S := Finset.min'_mem S hSne
  have hkmin_le : kmin ≤ N :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkmin_mem).1)
  have hkmin_eq : prefixSum a kmin = m := (Finset.mem_filter.mp hkmin_mem).2
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hz : kmin = 0 := by omega
    rw [hz, prefixSum_zero] at hkmin_eq
    omega
  ⟨kmin - 1, by omega⟩

/-- Key properties of `v = firstPrefixIndex a ha m hm₁ hmM`:
1. `prefixSum a (v.1 + 1) = m`,
2. `∀ k ≤ v.1, prefixSum a k < m`,
3. `prefixSum a v.1 = m - 1` and `a v = 1`. -/
theorem firstPrefixIndex_spec {N : ℕ} (a : Fin N → ℤ) (ha : ∀ i : Fin N, a i ≤ 1)
    (m : ℤ) (hm₁ : 1 ≤ m) (hmM : m ≤ maxPrefixSum a) :
    let v := firstPrefixIndex a ha m hm₁ hmM
    prefixSum a (v.1 + 1) = m ∧
      (∀ k : ℕ, k ≤ v.1 → prefixSum a k < m) ∧
      prefixSum a v.1 = m - 1 ∧
      a v = 1 := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ prefixSum a k = m
  have hSne : S.Nonempty := by
    obtain ⟨k, hkN, hkm⟩ := exists_prefixSum_eq_of_step_le_one a ha (by omega) hmM
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hkm⟩⟩
  let kmin := S.min' hSne
  have hkmin_mem : kmin ∈ S := Finset.min'_mem S hSne
  have hkmin_le : kmin ≤ N :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkmin_mem).1)
  have hkmin_eq : prefixSum a kmin = m := (Finset.mem_filter.mp hkmin_mem).2
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hz : kmin = 0 := by omega
    rw [hz, prefixSum_zero] at hkmin_eq
    omega
  let v := firstPrefixIndex a ha m hm₁ hmM
  have hv_val : v.1 = kmin - 1 := rfl
  have hv1 : v.1 + 1 = kmin := by
    rw [hv_val]
    omega
  have hlt : ∀ k : ℕ, k ≤ v.1 → prefixSum a k < m := by
    intro k hk
    have hk_lt_min : k < kmin := by omega
    have hk_le_N : k ≤ N := hk_lt_min.le.trans hkmin_le
    have hnot : k ∉ S := fun hmem ↦ by
      have := Finset.min'_le S k hmem
      omega
    have hne : prefixSum a k ≠ m := fun heq ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_N), heq⟩)
    by_contra hge
    push Not at hge
    obtain ⟨i, hiN, him⟩ : ∃ i ≤ k, prefixSum a i = m := by
      have h_ivt : ∀ j ≤ k, ∀ t : ℤ, 0 ≤ t → t ≤ prefixSum a j →
          ∃ i ≤ j, prefixSum a i = t := by
        intro j
        induction j with
        | zero =>
          intro _ t ht₀ htle
          rw [prefixSum_zero] at htle
          exact ⟨0, le_rfl, by rw [prefixSum_zero]; omega⟩
        | succ j ih =>
          intro hj t ht₀ htle
          rcases le_or_gt t (prefixSum a j) with h1 | h2
          · obtain ⟨i, hij, hi⟩ := ih (Nat.le_of_succ_le hj) t ht₀ h1
            exact ⟨i, hij.trans (Nat.le_succ j), hi⟩
          · have hjN : j < N := by omega
            have hsucc := prefixSum_succ a hjN
            have haj := ha ⟨j, hjN⟩
            have hteq : t = prefixSum a (j + 1) := by omega
            exact ⟨j + 1, le_rfl, hteq.symm⟩
      exact h_ivt k le_rfl m (by omega) hge
    have hiS : i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hiN.trans hk_le_N)), him⟩
    have := Finset.min'_le S i hiS
    omega
  have hv_lt : prefixSum a v.1 < m := hlt v.1 le_rfl
  have hv_eq : prefixSum a (v.1 + 1) = m := hv1 ▸ hkmin_eq
  have hsucc : prefixSum a (v.1 + 1) = prefixSum a v.1 + a v := by
    simpa [Fin.eta] using prefixSum_succ a v.isLt
  have ha_le : a v ≤ 1 := ha v
  have heq_prev : prefixSum a v.1 = m - 1 := by omega
  have heq_a : a v = 1 := by omega
  exact ⟨hv_eq, hlt, heq_prev, heq_a⟩

/-- Uniqueness characterization of `firstPrefixIndex`: if `v : Fin N` satisfies
`prefixSum a (v.1 + 1) = m` and `∀ k ≤ v.1, prefixSum a k < m`, then
`v = firstPrefixIndex a ha m hm₁ hmM`. -/
theorem eq_firstPrefixIndex {N : ℕ} {a : Fin N → ℤ} (ha : ∀ i : Fin N, a i ≤ 1)
    {m : ℤ} (hm₁ : 1 ≤ m) (hmM : m ≤ maxPrefixSum a) {v : Fin N}
    (hsum : prefixSum a (v.1 + 1) = m) (hprev : ∀ k : ℕ, k ≤ v.1 → prefixSum a k < m) :
    v = firstPrefixIndex a ha m hm₁ hmM := by
  have spec := firstPrefixIndex_spec a ha m hm₁ hmM
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : v.1 + 1 ≤ (firstPrefixIndex a ha m hm₁ hmM).1 := hlt
    have := spec.2.1 (v.1 + 1) hle
    omega
  · have hle : (firstPrefixIndex a ha m hm₁ hmM).1 + 1 ≤ v.1 := hgt
    have := hprev ((firstPrefixIndex a ha m hm₁ hmM).1 + 1) hle
    omega

end DiscreteIVT

end Papers.arxiv_2607_04794
