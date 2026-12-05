module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday Jain, Ketan Sabale, Aditya Shastri,
   Hiren Kumar Thakkar, Ashutosh Londhe, "zSort: Stable Distribution Sort using Z-Score
   Partitioning", arXiv:2605.14419, https://arxiv.org/abs/2605.14419. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2605_14419.Partition

import Mathlib.Data.Finset.Range
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Exact-Mean zSort: Correctness, Stability, and `meanEst` Analysis

Formalization of the recursive zSort algorithm (Algorithm 1, `main.tex:156–242`), its
termination, sorting correctness, stability, input-permutation invariance, comparison-sort
lower bound context (`main.tex:60, 73, 79`), and formalization-note counterexamples for the
`meanEst` recursive heuristic (`main.tex:179, 217–221, 234–242`).

## Main definitions

* `zSortRec`, `zSortDepth`, `zSortWork`: well-founded recursive exact-mean zSort, its recursion
  depth, and its total partition-pass element work.
* `zSortDefault`, `zSortDepthDefault`, `zSortWorkDefault`: top-level zSort specialized to
  Algorithm 1's parameters `k = ⌊√n⌋`, `scale = k / 4`, and insertion-sort cutoff `96`.
* `zSortTuplePerm`: the index permutation `Equiv.Perm (Fin n)` induced by `zSortRec` on tuples.
* `zVarAbout`, `zStdAbout`, `zMapAbout`, `zBucketAbout`: cluster distribution parameterized by
  an external mean estimate `μ` as in `zsortRec` (`main.tex:219–221, 234`).

## Main results

* `zSortRec_perm`, `zSortRec_sorted`, `zSortRec_stable`: exact-mean `zSortRec` terminates,
  produces a sorted permutation of the input, and preserves the exact relative order of equal keys.
* `zSortTuplePerm_eq_tuple_sort`: the tuple permutation induced by `zSortRec` is monotone and
  `IsStable`, hence equals Mathlib's canonical `Tuple.sort`.
* `zSortDepth_perm`, `zSortWork_perm`: exact invariance of recursion depth and partition work
  under arbitrary input permutations (`main.tex:152`).
* `zSortDefault_correct_and_stable`: end-to-end correctness and stability under Algorithm 1's
  default parameters (`k = ⌊√n⌋`, `scale = k / 4`, cutoff `96`).
* `comparison_sort_lower_bound`: direct recall of `Cslib.Query.IsSort.lowerBound_infinite`
  (`main.tex:60, 73, 79`).
* `meanEst_early_exit_unsorted_counterexample`: concrete 147-element integer array satisfying
  Algorithm 1's exact defaults (`k = 12, scale = 3, |C_1| = 97 > 96`) where `min == meanEst`
  triggers premature return of an unsorted cluster (`main.tex:179, 217–221, 234`).
* `meanEst_zero_progress_counterexample`: symbolic family showing that `zsortRec` with `meanEst`
  can map all `m` elements of a non-constant cluster back into bucket `0` (zero shrinkage).
-/

public section

namespace Papers.arxiv_2605_14419

section RecursiveZSort

variable {α : Type*}

/-- Recursive exact-mean zSort on a keyed list `l`, with fixed bucket count `k ≥ 2`, scaling
factor `scale ≥ 1 / 2`, and insertion-sort cutoff `threshold` (Algorithm 1, `main.tex:156–232`,
recomputing the exact mean on each recursive cluster). -/
noncomputable def zSortRec (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) (l : List α) : List α :=
  if l.length ≤ threshold then
    l.insertionSort (fun a b => key a ≤ key b)
  else if zMin key l = zMean key l then
    l
  else
    (List.range k).flatMap fun j =>
      zSortRec key k threshold scale hk hscale (cluster key k scale l j)
termination_by l.length
decreasing_by
  exact cluster_length_lt key (List.ne_nil_of_length_pos (by omega)) (by assumption) hk hscale j

/-- Exact recursion depth (number of partitioning levels executed) of `zSortRec`. -/
noncomputable def zSortDepth (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) (l : List α) : ℕ :=
  if l.length ≤ threshold then
    0
  else if zMin key l = zMean key l then
    0
  else
    1 + (List.range k).foldl (fun acc j =>
      max acc (zSortDepth key k threshold scale hk hscale (cluster key k scale l j))) 0
termination_by l.length
decreasing_by
  exact cluster_length_lt key (List.ne_nil_of_length_pos (by omega)) (by assumption) hk hscale j

/-- Total partition-pass element work of `zSortRec` across all recursive partitioning levels:
each non-base, non-constant call on a list of length `m` accounts for `m` distribution steps
plus the recursive work on all `k` clusters (`main.tex:267–280`). -/
noncomputable def zSortWork (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) (l : List α) : ℕ :=
  if l.length ≤ threshold then
    0
  else if zMin key l = zMean key l then
    0
  else
    l.length + (List.range k).foldl (fun acc j =>
      acc + zSortWork key k threshold scale hk hscale (cluster key k scale l j)) 0
termination_by l.length
decreasing_by
  exact cluster_length_lt key (List.ne_nil_of_length_pos (by omega)) (by assumption) hk hscale j

private lemma two_le_sqrt_of_gt_cutoff {n : ℕ} (hn : 96 < n) : 2 ≤ Nat.sqrt n :=
  Nat.le_sqrt.mpr (by omega)

private lemma half_le_sqrt_div_four_of_gt_cutoff {n : ℕ} (hn : 96 < n) :
    (1 : ℝ) / 2 ≤ (Nat.sqrt n : ℝ) / 4 := by
  have h2 : (2 : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_le.mpr (two_le_sqrt_of_gt_cutoff hn)
  linarith

/-- Top-level exact-mean zSort specialized to Algorithm 1's default parameters:
`threshold = 96`, `k = ⌊√n⌋`, and `scale = k / 4` (`main.tex:192–193, 217`). -/
noncomputable def zSortDefault (key : α → ℝ) (l : List α) : List α :=
  if hlen : l.length ≤ 96 then
    l.insertionSort (fun a b => key a ≤ key b)
  else
    zSortRec key (Nat.sqrt l.length) 96 ((Nat.sqrt l.length : ℝ) / 4)
      (two_le_sqrt_of_gt_cutoff (Nat.lt_of_not_ge hlen))
      (half_le_sqrt_div_four_of_gt_cutoff (Nat.lt_of_not_ge hlen)) l

/-- Recursion depth of `zSortDefault` under Algorithm 1's default parameters (`k = ⌊√n⌋`,
`scale = k / 4`, cutoff `96`). -/
noncomputable def zSortDepthDefault (key : α → ℝ) (l : List α) : ℕ :=
  if hlen : l.length ≤ 96 then
    0
  else
    zSortDepth key (Nat.sqrt l.length) 96 ((Nat.sqrt l.length : ℝ) / 4)
      (two_le_sqrt_of_gt_cutoff (Nat.lt_of_not_ge hlen))
      (half_le_sqrt_div_four_of_gt_cutoff (Nat.lt_of_not_ge hlen)) l

/-- Total partition-pass element work of `zSortDefault` under Algorithm 1's default parameters
(`k = ⌊√n⌋`, `scale = k / 4`, cutoff `96`). -/
noncomputable def zSortWorkDefault (key : α → ℝ) (l : List α) : ℕ :=
  if hlen : l.length ≤ 96 then
    0
  else
    zSortWork key (Nat.sqrt l.length) 96 ((Nat.sqrt l.length : ℝ) / 4)
      (two_le_sqrt_of_gt_cutoff (Nat.lt_of_not_ge hlen))
      (half_le_sqrt_div_four_of_gt_cutoff (Nat.lt_of_not_ge hlen)) l

end RecursiveZSort

section EquationAPI

variable {α : Type*}

private lemma foldl_max_eq_aux (f : ℕ → ℕ) (xs : List ℕ) (a : ℕ) :
    xs.foldl (fun acc j => max acc (f j)) a = max a (xs.foldl (fun acc j => max acc (f j)) 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max a (f x)), ih (f x), Nat.max_assoc]

/-- `foldl max` over `List.range k` is `≤ d` iff every `j < k` satisfies `f j ≤ d`. -/
theorem foldl_max_range_le_iff (f : ℕ → ℕ) (k d : ℕ) :
    (List.range k).foldl (fun acc j => max acc (f j)) 0 ≤ d ↔ ∀ j < k, f j ≤ d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, max_le_iff, ih]
    constructor
    · intro ⟨hk, hlast⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hk j hlt
      · exact hlast
    · intro hall
      exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall k (Nat.lt_succ_self k)⟩

/-- Any element `j < k` is bounded above by `foldl max` over `List.range k`. -/
theorem le_foldl_max_range (f : ℕ → ℕ) {k j : ℕ} (hj : j < k) :
    f j ≤ (List.range k).foldl (fun acc i => max acc (f i)) 0 :=
  (foldl_max_range_le_iff f k _).mp le_rfl j hj

/-- `foldl (+)` over `List.range k` equals the `Finset.range k` sum. -/
theorem foldl_add_range_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

/-- Base-case equation for `zSortRec` when `l.length ≤ threshold`. -/
theorem zSortRec_of_le (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α} (hlen : l.length ≤ threshold) :
    zSortRec key k threshold scale hk hscale l =
      l.insertionSort (fun a b => key a ≤ key b) := by
  rw [zSortRec, ite_eq_left hlen]

/-- Early-exit equation for `zSortRec` when `l.length > threshold` and `zMin = zMean`. -/
theorem zSortRec_of_const (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α}
    (hlen : threshold < l.length) (hconst : zMin key l = zMean key l) :
    zSortRec key k threshold scale hk hscale l = l := by
  rw [zSortRec, ite_eq_right (not_le_of_gt hlen), ite_eq_left hconst]

/-- Recursive step equation for `zSortRec`. -/
theorem zSortRec_step (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α}
    (hlen : threshold < l.length) (hconst : zMin key l ≠ zMean key l) :
    zSortRec key k threshold scale hk hscale l =
      (List.range k).flatMap fun j =>
        zSortRec key k threshold scale hk hscale (cluster key k scale l j) := by
  rw [zSortRec, ite_eq_right (not_le_of_gt hlen), ite_eq_right hconst]

/-- Base-case equation for `zSortDepth`. -/
theorem zSortDepth_of_le (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α} (hlen : l.length ≤ threshold) :
    zSortDepth key k threshold scale hk hscale l = 0 := by
  rw [zSortDepth, ite_eq_left hlen]

/-- Early-exit equation for `zSortDepth`. -/
theorem zSortDepth_of_const (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α}
    (hlen : threshold < l.length) (hconst : zMin key l = zMean key l) :
    zSortDepth key k threshold scale hk hscale l = 0 := by
  rw [zSortDepth, ite_eq_right (not_le_of_gt hlen), ite_eq_left hconst]

/-- Recursive step equation for `zSortDepth`. -/
theorem zSortDepth_step (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α}
    (hlen : threshold < l.length) (hconst : zMin key l ≠ zMean key l) :
    zSortDepth key k threshold scale hk hscale l =
      1 + (List.range k).foldl (fun acc j =>
        max acc (zSortDepth key k threshold scale hk hscale (cluster key k scale l j))) 0 := by
  rw [zSortDepth, ite_eq_right (not_le_of_gt hlen), ite_eq_right hconst]

/-- Base-case equation for `zSortWork`. -/
theorem zSortWork_of_le (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α} (hlen : l.length ≤ threshold) :
    zSortWork key k threshold scale hk hscale l = 0 := by
  rw [zSortWork, ite_eq_left hlen]

/-- Early-exit equation for `zSortWork`. -/
theorem zSortWork_of_const (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α}
    (hlen : threshold < l.length) (hconst : zMin key l = zMean key l) :
    zSortWork key k threshold scale hk hscale l = 0 := by
  rw [zSortWork, ite_eq_right (not_le_of_gt hlen), ite_eq_left hconst]

/-- Recursive step equation for `zSortWork` expressed as a `Finset.range k` sum. -/
theorem zSortWork_step (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l : List α}
    (hlen : threshold < l.length) (hconst : zMin key l ≠ zMean key l) :
    zSortWork key k threshold scale hk hscale l =
      l.length + ∑ j ∈ Finset.range k,
        zSortWork key k threshold scale hk hscale (cluster key k scale l j) := by
  rw [zSortWork, ite_eq_right (not_le_of_gt hlen), ite_eq_right hconst, foldl_add_range_eq_sum]

/-- Equation for `zSortDepthDefault` when `96 < l.length`. -/
theorem zSortDepthDefault_of_gt (key : α → ℝ) {l : List α} (hlen : 96 < l.length)
    (hk : 2 ≤ Nat.sqrt l.length) (hscale : (1 : ℝ) / 2 ≤ (Nat.sqrt l.length : ℝ) / 4) :
    zSortDepthDefault key l =
      zSortDepth key (Nat.sqrt l.length) 96 ((Nat.sqrt l.length : ℝ) / 4) hk hscale l := by
  rw [zSortDepthDefault, dite_eq_right (not_le_of_gt hlen)]

/-- Equation for `zSortWorkDefault` when `96 < l.length`. -/
theorem zSortWorkDefault_of_gt (key : α → ℝ) {l : List α} (hlen : 96 < l.length)
    (hk : 2 ≤ Nat.sqrt l.length) (hscale : (1 : ℝ) / 2 ≤ (Nat.sqrt l.length : ℝ) / 4) :
    zSortWorkDefault key l =
      zSortWork key (Nat.sqrt l.length) 96 ((Nat.sqrt l.length : ℝ) / 4) hk hscale l := by
  rw [zSortWorkDefault, dite_eq_right (not_le_of_gt hlen)]

end EquationAPI

section CorrectnessAndStability

variable {α : Type*}

private lemma insertionSort_filter_eq (key : α → ℝ) (l : List α) (v : ℝ) :
    (l.insertionSort (fun a b => key a ≤ key b)).filter (fun a => decide (key a = v)) =
      l.filter (fun a => decide (key a = v)) := by
  set p : α → Bool := fun a => decide (key a = v)
  set c := l.filter p
  have hsub : List.Sublist c l := List.filter_sublist
  have hpw : c.Pairwise (fun a b => key a ≤ key b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have hai : c[i] ∈ c := List.getElem_mem hi
    have haj : c[j] ∈ c := List.getElem_mem hj
    have hki : key c[i] = v := decide_eq_true_eq.mp (List.mem_filter.mp hai).2
    have hkj : key c[j] = v := decide_eq_true_eq.mp (List.mem_filter.mp haj).2
    rw [hki, hkj]
  have hsub_sort : List.Sublist c (l.insertionSort (fun a b => key a ≤ key b)) :=
    List.sublist_insertionSort hpw hsub
  have hfilt_sub :
      List.Sublist (c.filter p) ((l.insertionSort (fun a b => key a ≤ key b)).filter p) :=
    hsub_sort.filter p
  have hc_self : c.filter p = c := by
    rw [List.filter_eq_self]
    intro a ha
    exact (List.mem_filter.mp ha).2
  rw [hc_self] at hfilt_sub
  have hlen : c.length = ((l.insertionSort (fun a b => key a ≤ key b)).filter p).length :=
    ((List.perm_insertionSort (fun a b => key a ≤ key b) l).filter p).length_eq.symm
  exact (hfilt_sub.eq_of_length hlen).symm

private lemma pairwise_flatMap_range (f : ℕ → List α) (r : α → α → Prop) (k : ℕ)
    (hwithin : ∀ j < k, (f j).Pairwise r)
    (hcross : ∀ p q, p < q → q < k → ∀ a ∈ f p, ∀ b ∈ f q, r a b) :
    ((List.range k).flatMap f).Pairwise r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.pairwise_append]
    refine ⟨ih (fun j hj => hwithin j (Nat.lt_succ_of_lt hj))
      (fun p q hpq hqk => hcross p q hpq (Nat.lt_succ_of_lt hqk)),
      hwithin k (Nat.lt_succ_self k), ?_⟩
    intro a ha b hb
    rw [List.mem_flatMap] at ha
    obtain ⟨p, hp_mem, hap⟩ := ha
    exact hcross p k (List.mem_range.mp hp_mem) (Nat.lt_succ_self k) a hap b hb

/-- Exact-mean `zSortRec` always outputs a permutation of the input list `l`. -/
theorem zSortRec_perm (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) (l : List α) :
    List.Perm (zSortRec key k threshold scale hk hscale l) l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hlen : l.length ≤ threshold
    · rw [zSortRec_of_le key k threshold scale hk hscale hlen]
      exact List.perm_insertionSort _ l
    · push Not at hlen
      by_cases hconst : zMin key l = zMean key l
      · rw [zSortRec_of_const key k threshold scale hk hscale hlen hconst]
      · rw [zSortRec_step key k threshold scale hk hscale hlen hconst]
        have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        apply perm_flatMap_of_perm_cluster key (by omega) scale l
        intro j _
        have hlt : (cluster key k scale l j).length < n :=
          hn ▸ cluster_length_lt key hl hconst hk hscale j
        exact ih _ hlt _ rfl

/-- Exact-mean `zSortRec` always outputs a list sorted in nondecreasing order of `key`. -/
theorem zSortRec_sorted (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) (l : List α) :
    (zSortRec key k threshold scale hk hscale l).Pairwise (fun a b => key a ≤ key b) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hlen : l.length ≤ threshold
    · rw [zSortRec_of_le key k threshold scale hk hscale hlen]
      have : Std.Total (fun a b : α => key a ≤ key b) := ⟨fun a b => le_total (key a) (key b)⟩
      have : IsTrans α (fun a b => key a ≤ key b) := ⟨fun _ _ _ => le_trans⟩
      exact List.pairwise_insertionSort _ l
    · push Not at hlen
      have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      by_cases hconst : zMin key l = zMean key l
      · rw [zSortRec_of_const key k threshold scale hk hscale hlen hconst]
        have hall := (zMin_eq_zMean_iff_all_eq key hl).mp hconst
        rw [List.pairwise_iff_getElem]
        intro i j hi hj _
        exact le_of_eq (hall _ (List.getElem_mem hi) _ (List.getElem_mem hj))
      · rw [zSortRec_step key k threshold scale hk hscale hlen hconst]
        have hσ : 0 < zStd key l := zStd_pos_of_zMin_ne_zMean key hl hconst
        apply pairwise_flatMap_range
        · intro j _
          have hlt : (cluster key k scale l j).length < n :=
            hn ▸ cluster_length_lt key hl hconst hk hscale j
          exact ih _ hlt _ rfl
        · intro p q hpq _ a ha b hb
          have ha' : a ∈ cluster key k scale l p :=
            (zSortRec_perm key k threshold scale hk hscale _).mem_iff.mp ha
          have hb' : b ∈ cluster key k scale l q :=
            (zSortRec_perm key k threshold scale hk hscale _).mem_iff.mp hb
          exact le_of_lt (lt_of_mem_cluster_lt key hσ k (by linarith) hpq ha' hb')

/-- Stability of exact-mean `zSortRec` (`main.tex:152`): for every key value `v`, all elements
with `key a = v` appear in the output in their exact original relative order. -/
theorem zSortRec_stable (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) (l : List α) (v : ℝ) :
    (zSortRec key k threshold scale hk hscale l).filter (fun a => decide (key a = v)) =
      l.filter (fun a => decide (key a = v)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hlen : l.length ≤ threshold
    · rw [zSortRec_of_le key k threshold scale hk hscale hlen]
      exact insertionSort_filter_eq key l v
    · push Not at hlen
      have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      by_cases hconst : zMin key l = zMean key l
      · rw [zSortRec_of_const key k threshold scale hk hscale hlen hconst]
      · rw [zSortRec_step key k threshold scale hk hscale hlen hconst]
        apply filter_flatMap_of_filter_cluster key (by omega) scale l _ v
        intro j _
        have hlt : (cluster key k scale l j).length < n :=
          hn ▸ cluster_length_lt key hl hconst hk hscale j
        exact ih _ hlt _ rfl

/-- Exact invariance of `zSortDepth` under input permutations (`main.tex:152`). -/
theorem zSortDepth_perm (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zSortDepth key k threshold scale hk hscale l₁ =
      zSortDepth key k threshold scale hk hscale l₂ := by
  induction hn : l₁.length using Nat.strong_induction_on generalizing l₁ l₂ with
  | ind n ih =>
    by_cases hlen : l₁.length ≤ threshold
    · have hlen₂ : l₂.length ≤ threshold := h.length_eq ▸ hlen
      rw [zSortDepth_of_le key k threshold scale hk hscale hlen,
        zSortDepth_of_le key k threshold scale hk hscale hlen₂]
    · push Not at hlen
      have hlen₂ : threshold < l₂.length := h.length_eq ▸ hlen
      by_cases hconst : zMin key l₁ = zMean key l₁
      · have hconst₂ : zMin key l₂ = zMean key l₂ := by
          rwa [← zMin_perm key h, ← zMean_perm key h]
        rw [zSortDepth_of_const key k threshold scale hk hscale hlen hconst,
          zSortDepth_of_const key k threshold scale hk hscale hlen₂ hconst₂]
      · have hconst₂ : zMin key l₂ ≠ zMean key l₂ := by
          rwa [← zMin_perm key h, ← zMean_perm key h]
        rw [zSortDepth_step key k threshold scale hk hscale hlen hconst,
          zSortDepth_step key k threshold scale hk hscale hlen₂ hconst₂]
        have hl₁ : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        congr 1
        have hpoint : ∀ j,
            zSortDepth key k threshold scale hk hscale (cluster key k scale l₁ j) =
              zSortDepth key k threshold scale hk hscale (cluster key k scale l₂ j) := by
          intro j
          have hlt : (cluster key k scale l₁ j).length < n :=
            hn ▸ cluster_length_lt key hl₁ hconst hk hscale j
          exact ih _ hlt (cluster_perm key k scale h j) rfl
        simp only [hpoint]

/-- Exact invariance of `zSortWork` under input permutations (`main.tex:152`). -/
theorem zSortWork_perm (key : α → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zSortWork key k threshold scale hk hscale l₁ =
      zSortWork key k threshold scale hk hscale l₂ := by
  induction hn : l₁.length using Nat.strong_induction_on generalizing l₁ l₂ with
  | ind n ih =>
    by_cases hlen : l₁.length ≤ threshold
    · have hlen₂ : l₂.length ≤ threshold := h.length_eq ▸ hlen
      rw [zSortWork_of_le key k threshold scale hk hscale hlen,
        zSortWork_of_le key k threshold scale hk hscale hlen₂]
    · push Not at hlen
      have hlen₂ : threshold < l₂.length := h.length_eq ▸ hlen
      by_cases hconst : zMin key l₁ = zMean key l₁
      · have hconst₂ : zMin key l₂ = zMean key l₂ := by
          rwa [← zMin_perm key h, ← zMean_perm key h]
        rw [zSortWork_of_const key k threshold scale hk hscale hlen hconst,
          zSortWork_of_const key k threshold scale hk hscale hlen₂ hconst₂]
      · have hconst₂ : zMin key l₂ ≠ zMean key l₂ := by
          rwa [← zMin_perm key h, ← zMean_perm key h]
        rw [zSortWork_step key k threshold scale hk hscale hlen hconst,
          zSortWork_step key k threshold scale hk hscale hlen₂ hconst₂, h.length_eq]
        have hl₁ : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (cluster key k scale l₁ j).length < n :=
          hn ▸ cluster_length_lt key hl₁ hconst hk hscale j
        exact ih _ hlt (cluster_perm key k scale h j) rfl

/-- End-to-end correctness and stability of `zSortDefault` (`k = ⌊√n⌋`, `scale = k / 4`,
cutoff `96`, Algorithm 1, `main.tex:152, 156–232`). -/
theorem zSortDefault_correct_and_stable (key : α → ℝ) (l : List α) :
    List.Perm (zSortDefault key l) l ∧
      (zSortDefault key l).Pairwise (fun a b => key a ≤ key b) ∧
      ∀ v : ℝ,
        (zSortDefault key l).filter (fun a => decide (key a = v)) =
          l.filter (fun a => decide (key a = v)) := by
  by_cases hlen : l.length ≤ 96
  · rw [zSortDefault, dite_eq_left hlen]
    have : Std.Total (fun a b : α => key a ≤ key b) := ⟨fun a b => le_total (key a) (key b)⟩
    have : IsTrans α (fun a b => key a ≤ key b) := ⟨fun _ _ _ => le_trans⟩
    exact ⟨List.perm_insertionSort _ l, List.pairwise_insertionSort _ l,
      insertionSort_filter_eq key l⟩
  · rw [zSortDefault, dite_eq_right hlen]
    exact ⟨zSortRec_perm _ _ _ _ _ _ l, zSortRec_sorted _ _ _ _ _ _ l,
      zSortRec_stable _ _ _ _ _ _ l⟩

private lemma zSortDepth_congr_k {k₁ k₂ threshold : ℕ} {scale₁ scale₂ : ℝ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hs₁ : (1 : ℝ) / 2 ≤ scale₁) (hs₂ : (1 : ℝ) / 2 ≤ scale₂)
    (heqk : k₁ = k₂) (heqs : scale₁ = scale₂) (key : α → ℝ) (l : List α) :
    zSortDepth key k₁ threshold scale₁ hk₁ hs₁ l =
      zSortDepth key k₂ threshold scale₂ hk₂ hs₂ l := by
  subst heqk heqs
  rfl

private lemma zSortWork_congr_k {k₁ k₂ threshold : ℕ} {scale₁ scale₂ : ℝ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hs₁ : (1 : ℝ) / 2 ≤ scale₁) (hs₂ : (1 : ℝ) / 2 ≤ scale₂)
    (heqk : k₁ = k₂) (heqs : scale₁ = scale₂) (key : α → ℝ) (l : List α) :
    zSortWork key k₁ threshold scale₁ hk₁ hs₁ l =
      zSortWork key k₂ threshold scale₂ hk₂ hs₂ l := by
  subst heqk heqs
  rfl

/-- Permutation invariance of `zSortDepthDefault` and `zSortWorkDefault` (`main.tex:152`). -/
theorem zSortDefault_metrics_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zSortDepthDefault key l₁ = zSortDepthDefault key l₂ ∧
      zSortWorkDefault key l₁ = zSortWorkDefault key l₂ := by
  by_cases hlen : l₁.length ≤ 96
  · have hlen₂ : l₂.length ≤ 96 := h.length_eq ▸ hlen
    simp only [zSortDepthDefault, zSortWorkDefault, dite_eq_left hlen, dite_eq_left hlen₂, and_self]
  · have hlen₁ : 96 < l₁.length := Nat.lt_of_not_ge hlen
    have hlen₂ : 96 < l₂.length := h.length_eq ▸ hlen₁
    rw [zSortDepthDefault_of_gt key hlen₁ (two_le_sqrt_of_gt_cutoff hlen₁)
        (half_le_sqrt_div_four_of_gt_cutoff hlen₁),
      zSortDepthDefault_of_gt key hlen₂ (two_le_sqrt_of_gt_cutoff hlen₂)
        (half_le_sqrt_div_four_of_gt_cutoff hlen₂),
      zSortWorkDefault_of_gt key hlen₁ (two_le_sqrt_of_gt_cutoff hlen₁)
        (half_le_sqrt_div_four_of_gt_cutoff hlen₁),
      zSortWorkDefault_of_gt key hlen₂ (two_le_sqrt_of_gt_cutoff hlen₂)
        (half_le_sqrt_div_four_of_gt_cutoff hlen₂)]
    have hsq : Nat.sqrt l₁.length = Nat.sqrt l₂.length := congrArg Nat.sqrt h.length_eq
    have hsc : (Nat.sqrt l₁.length : ℝ) / 4 = (Nat.sqrt l₂.length : ℝ) / 4 := by rw [hsq]
    refine ⟨?_, ?_⟩
    · exact (zSortDepth_perm key _ 96 _ _ _ h).trans (zSortDepth_congr_k _ _ _ _ hsq hsc key l₂)
    · exact (zSortWork_perm key _ 96 _ _ _ h).trans (zSortWork_congr_k _ _ _ _ hsq hsc key l₂)

/-- Index permutation `Equiv.Perm (Fin n)` induced by running `zSortRec` on the indexed tuple
`s : Fin n → ℝ`. -/
noncomputable def zSortTuplePerm {n : ℕ} (s : Fin n → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) : Equiv.Perm (Fin n) :=
  let out := zSortRec s k threshold scale hk hscale (List.finRange n)
  have hperm : List.Perm out (List.finRange n) := zSortRec_perm s k threshold scale hk hscale _
  have hlen : out.length = n := hperm.length_eq.trans (List.length_finRange)
  have hnodup : out.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hinj : Function.Injective (fun p : Fin n => out[p.val]'(by omega)) := by
    intro p q hpq
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hpq
    exact Fin.ext hidx
  Equiv.ofBijective (fun p : Fin n => out[p.val]'(by omega))
    ⟨hinj, Finite.surjective_of_injective hinj⟩

private lemma pair_sublist_of_lt {β : Type*} :
    ∀ (xs : List β) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length), i < j →
      List.Sublist [xs[i], xs[j]] xs
  | [], _, _, hi, _, _ => (Nat.not_lt_zero _ hi).elim
  | x :: _, 0, _ + 1, _, hj, _ =>
    List.Sublist.cons_cons x
      (List.singleton_sublist.mpr (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
  | x :: xs, _ + 1, _ + 1, hi, hj, hij =>
    List.Sublist.cons x (pair_sublist_of_lt xs (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij))

private lemma filter_sublist_order_of_eq {n : ℕ} {out : List (Fin n)}
    (hlen : out.length = n) (s : Fin n → ℝ)
    (hfilt : ∀ v : ℝ, out.filter (fun i => decide (s i = v)) =
      (List.finRange n).filter (fun i => decide (s i = v)))
    {p q : Fin n} (hpq : p < q)
    (heq : s (out[p.val]'(by omega)) = s (out[q.val]'(by omega))) :
    out[p.val]'(by omega) < out[q.val]'(by omega) := by
  set v := s (out[p.val]'(by omega))
  have hpair_sub : List.Sublist [out[p.val]'(by omega), out[q.val]'(by omega)] out :=
    pair_sublist_of_lt out (by omega) (by omega) hpq
  have hfilt_pair : List.Sublist [out[p.val]'(by omega), out[q.val]'(by omega)]
      (out.filter (fun i => decide (s i = v))) := by
    have h := hpair_sub.filter (fun i => decide (s i = v))
    have hpv : decide (s (out[p.val]'(by omega)) = v) = true := by simp [v]
    have hqv : decide (s (out[q.val]'(by omega)) = v) = true := by simp [v, heq]
    simpa only [List.filter_cons, hpv, hqv, ↓reduceIte, List.filter_nil] using h
  rw [hfilt v] at hfilt_pair
  have hsub_fr : List.Sublist [out[p.val]'(by omega), out[q.val]'(by omega)] (List.finRange n) :=
    hfilt_pair.trans List.filter_sublist
  have hpw_fr : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Fin.lt_def]
    simpa only [List.getElem_finRange, Fin.val_cast] using hij
  have hpw_pair : [out[p.val]'(by omega), out[q.val]'(by omega)].Pairwise (· < ·) :=
    hpw_fr.sublist hsub_fr
  exact (List.pairwise_pair.mp hpw_pair)

/-- The permutation induced by exact-mean `zSortRec` on `Fin n → ℝ` sorts `s` monotonically,
is `IsStable` in Mathlib's sense, and equals Mathlib's canonical `Tuple.sort s`. -/
theorem zSortTuplePerm_eq_tuple_sort {n : ℕ} (s : Fin n → ℝ) (k threshold : ℕ) (scale : ℝ)
    (hk : 2 ≤ k) (hscale : (1 : ℝ) / 2 ≤ scale) :
    Monotone (s ∘ zSortTuplePerm s k threshold scale hk hscale) ∧
      IsStable s (zSortTuplePerm s k threshold scale hk hscale) ∧
      zSortTuplePerm s k threshold scale hk hscale = Tuple.sort s := by
  set out := zSortRec s k threshold scale hk hscale (List.finRange n)
  have hperm : List.Perm out (List.finRange n) := zSortRec_perm s k threshold scale hk hscale _
  have hlen : out.length = n := hperm.length_eq.trans List.length_finRange
  have hmono : Monotone (s ∘ zSortTuplePerm s k threshold scale hk hscale) := by
    intro p q hpq
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · have hpw := zSortRec_sorted s k threshold scale hk hscale (List.finRange n)
      rw [List.pairwise_iff_getElem] at hpw
      exact hpw p.val q.val (hlen.symm ▸ p.isLt) (hlen.symm ▸ q.isLt) hlt
    · exact le_rfl
  have hstab : IsStable s (zSortTuplePerm s k threshold scale hk hscale) := by
    intro p q hpq heq
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · exact le_of_lt (filter_sublist_order_of_eq hlen s
        (zSortRec_stable s k threshold scale hk hscale (List.finRange n)) hlt heq)
    · exact le_rfl
  exact ⟨hmono, hstab, Tuple.eq_sort_iff.mpr ⟨hmono, hstab⟩⟩

/-- Classical comparison-sorting lower bound cited in Sections 1 and 2 (`main.tex:60, 73, 79`),
recalled directly from `Cslib.Algorithms.Lean.Query.Sort.LowerBound`. -/
theorem comparison_sort_lower_bound {α : Type} [Infinite α]
    {sort : List α → Cslib.FreeM (Cslib.Query.LEQuery α) (List α)}
    (hs : Cslib.Query.IsSort sort) :
    Cslib.Query.LowerBound sort List.length (fun n => Nat.clog 2 (Nat.factorial n)) :=
  Cslib.Query.IsSort.lowerBound_infinite hs

end CorrectnessAndStability

section MeanEstHeuristicNotes

variable {α : Type*}

/-- Empirical variance computed around an external mean estimate `μ` (modeling `zsortRec` in
Algorithm 1, `main.tex:183–189, 219–221, 234`). -/
noncomputable def zVarAbout (key : α → ℝ) (μ : ℝ) (l : List α) : ℝ :=
  (l.map fun a => (key a - μ) ^ 2).sum / (l.length : ℝ)

/-- Empirical standard deviation computed around an external mean estimate `μ`. -/
noncomputable def zStdAbout (key : α → ℝ) (μ : ℝ) (l : List α) : ℝ :=
  Real.sqrt (zVarAbout key μ l)

/-- Mapping function computed around an external mean estimate `μ` (`main.tex:190, 234`). -/
noncomputable def zMapAbout (key : α → ℝ) (μ : ℝ) (l : List α) (scale x : ℝ) : ℝ :=
  ((x - μ) / zStdAbout key μ l + |(zMin key l - μ) / zStdAbout key μ l|) * scale

/-- Bucket assignment computed around an external mean estimate `μ`. -/
noncomputable def zBucketAbout (key : α → ℝ) (μ : ℝ) (l : List α)
    (k : ℕ) (scale x : ℝ) : ℕ :=
  min ⌊zMapAbout key μ l scale x⌋₊ (k - 1)

private lemma sum_map_replicate (n : ℕ) (c : ℝ) :
    ((List.replicate n c).map id).sum = (n : ℝ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.map_cons, id_eq, List.sum_cons, ih, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma sum_map_replicate_fn (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    ((List.replicate n c).map f).sum = (n : ℝ) * f c := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma filter_replicate_true (n : ℕ) (c : ℝ) (p : ℝ → Bool) (hp : p c = true) :
    (List.replicate n c).filter p = List.replicate n c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, hp, ih]

private lemma filter_replicate_false (n : ℕ) (c : ℝ) (p : ℝ → Bool) (hp : p c = false) :
    (List.replicate n c).filter p = [] := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, hp, ih]

/-- Counterexample for Algorithm 1's `min == mean` early-exit check inside `zsortRec`
(`main.tex:179–181, 217–221, 234`): on the 147-element integer array
`l = replicate 31 0 ++ [18] ++ replicate 96 15 ++ replicate 19 99` with Algorithm 1's exact
default parameters `k = Nat.sqrt 147 = 12` and `scale = 12 / 4 = 3`, cluster `C_1` has length
`97 > 96` (entering `zsortRec`), its estimated mean `meanEst` equals `15 = zMin id C_1`
(triggering `min == meanEst`), yet `C_1 = 18 :: replicate 96 15` is strictly unsorted
(`18 > 15`). -/
theorem meanEst_early_exit_unsorted_counterexample :
    let l : List ℝ :=
      List.replicate 31 0 ++ [18] ++ List.replicate 96 15 ++ List.replicate 19 99
    let k := Nat.sqrt l.length
    let scale : ℝ := (k : ℝ) / 4
    let c1 := cluster id k scale l 1
    let μEst := meanEst (zMean id l) (zStd id l) (zMinAbs id l) scale 1
    l.length = 147 ∧ k = 12 ∧ scale = 3 ∧
      c1 = 18 :: List.replicate 96 15 ∧
      96 < c1.length ∧
      zMin id c1 = μEst ∧
      ¬ c1.Pairwise (· ≤ ·) := by
  intro l k scale c1 μEst
  have hlen : l.length = 147 := by
    simp [l]
  have hk : k = 12 := by
    change Nat.sqrt l.length = 12
    rw [hlen]
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hscale : scale = 3 := by
    change (k : ℝ) / 4 = 3
    rw [hk]
    norm_num
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmin : zMin id l = 0 := by
    apply le_antisymm
    · exact zMin_le id (by simp [l] : (0 : ℝ) ∈ l)
    · rw [le_zMin_iff id hne]
      intro a ha
      simp only [l, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> norm_num
  have hmean : zMean id l = 159 / 7 := by
    have hsum : (l.map id).sum = 3339 := by
      simp only [l, List.map_append, List.sum_append, sum_map_replicate, List.map_cons,
        List.map_nil, id_eq, List.sum_cons, List.sum_nil]
      norm_num
    rw [zMean_eq_of_sum_eq id hsum, hlen]
    norm_num
  have hvar : zVar id l = 900 := by
    have hsum : (l.map fun a => (id a - zMean id l) ^ 2).sum = 132300 := by
      rw [hmean]
      simp only [l, List.map_append, List.sum_append, sum_map_replicate_fn, List.map_cons,
        List.map_nil, id_eq, List.sum_cons, List.sum_nil]
      norm_num
    rw [zVar_eq_of_sum_sq_eq id hsum, hlen]
    norm_num
  have hstd : zStd id l = 30 := by
    apply zStd_eq_of_zVar_eq_sq id (by norm_num : (0 : ℝ) ≤ 30)
    rw [hvar]
    norm_num
  have hσ_pos : 0 < zStd id l := by rw [hstd]; norm_num
  have hmap_eq : ∀ x : ℝ, zMap id l scale x = x / 10 := by
    intro x
    rw [zMap_eq_sub_zMin_div_zStd_mul id hne hσ_pos, hmin, hstd, hscale]
    ring
  have hb0 : zBucket id l k scale 0 = 0 := by
    apply zBucket_eq_zero_of_lt_one
    rw [hmap_eq 0]
    norm_num
  have hb18 : zBucket id l k scale 18 = 1 := by
    apply zBucket_eq_of_mem_Ico id l (by omega) scale 18
    · rw [hmap_eq 18]; norm_num
    · rw [hmap_eq 18]; norm_num
  have hb15 : zBucket id l k scale 15 = 1 := by
    apply zBucket_eq_of_mem_Ico id l (by omega) scale 15
    · rw [hmap_eq 15]; norm_num
    · rw [hmap_eq 15]; norm_num
  have hb99 : zBucket id l k scale 99 = 9 := by
    apply zBucket_eq_of_mem_Ico id l (by omega) scale 99
    · rw [hmap_eq 99]; norm_num
    · rw [hmap_eq 99]; norm_num
  have hc1 : c1 = 18 :: List.replicate 96 15 := by
    change cluster id k scale l 1 = 18 :: List.replicate 96 15
    rw [cluster_eq_filter_of_eqOn id k scale l 1 (fun x => zBucket id l k scale x) (fun _ _ => rfl)]
    set p : ℝ → Bool := fun x => decide (zBucket id l k scale x = 1)
    have hp0 : p 0 = false := by simp only [p, hb0]; decide
    have hp18 : p 18 = true := by simp only [p, hb18]; decide
    have hp15 : p 15 = true := by simp only [p, hb15]; decide
    have hp99 : p 99 = false := by simp only [p, hb99]; decide
    have hfilt : l.filter p = 18 :: List.replicate 96 15 := by
      simp only [l, List.filter_append, filter_replicate_false 31 0 p hp0,
        filter_replicate_true 96 15 p hp15, filter_replicate_false 19 99 p hp99,
        List.filter_cons, List.filter_nil, hp18, ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append]
    exact hfilt
  have hc1_len : 96 < c1.length := by
    rw [hc1]
    simp
  have hμEst : μEst = 15 := by
    change meanEst (zMean id l) (zStd id l) (zMinAbs id l) scale 1 = 15
    rw [meanEst_eq_zMin_add id hne hσ_pos, hmin, hstd, hscale]
    norm_num
  have hc1_min : zMin id c1 = 15 := by
    rw [hc1]
    have hne1 : (18 :: List.replicate 96 (15 : ℝ)) ≠ [] := List.cons_ne_nil _ _
    apply le_antisymm
    · exact zMin_le id (by simp : (15 : ℝ) ∈ 18 :: List.replicate 96 15)
    · rw [le_zMin_iff id hne1]
      intro a ha
      simp only [List.mem_cons, List.mem_replicate] at ha
      rcases ha with rfl | ⟨_, rfl⟩ <;> norm_num
  have hunsorted : ¬ c1.Pairwise (· ≤ ·) := by
    rw [hc1]
    intro hpw
    have h18_le_15 : (18 : ℝ) ≤ 15 :=
      List.rel_of_pairwise_cons hpw (by simp : (15 : ℝ) ∈ List.replicate 96 15)
    linarith
  exact ⟨hlen, hk, hscale, hc1, hc1_len, hc1_min.trans hμEst.symm, hunsorted⟩

/-- Counterexample showing `zsortRec` with an external `meanEst` fails strict progress
(`main.tex:219–221, 234`): on any non-constant cluster `c` with `zMin id c < zMax id c`,
whenever `μEst ≥ zMax id c + scale * (zMax id c - zMin id c) + 1`, every single element of `c`
re-maps to bucket `0` (`zBucketAbout = 0`, zero cluster shrinkage). This occurs directly on
cluster `C_0` of `[0, 1, ..., m - 1, R]` for arbitrarily large outlier `R`. -/
theorem meanEst_zero_progress_counterexample {c : List ℝ} (hc : c ≠ [])
    {k : ℕ} {scale μEst : ℝ} (hscale : 0 < scale)
    (hμ : zMax id c + scale * (zMax id c - zMin id c) + 1 ≤ μEst) :
    ∀ x ∈ c, zBucketAbout id μEst c k scale x = 0 := by
  have hlen_pos : (0 : ℝ) < (c.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hc)
  have hrange_nn : 0 ≤ zMax id c - zMin id c := sub_nonneg.mpr (zMin_le_zMax id hc)
  have hsc_nn : 0 ≤ scale * (zMax id c - zMin id c) := mul_nonneg hscale.le hrange_nn
  have hgap : 0 < μEst - zMax id c := by linarith
  have hvar_lb : (μEst - zMax id c) ^ 2 ≤ zVarAbout id μEst c := by
    rw [zVarAbout, le_div_iff₀ hlen_pos]
    have hterm : ∀ a ∈ c, (μEst - zMax id c) ^ 2 ≤ (id a - μEst) ^ 2 := by
      intro a ha
      have hle : id a ≤ zMax id c := le_zMax id ha
      nlinarith
    have hsum_const : ∀ m : List ℝ, (m.map fun _ => (μEst - zMax id c) ^ 2).sum =
        (m.length : ℝ) * (μEst - zMax id c) ^ 2 := by
      intro m
      induction m with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    have hsum_le : ∀ m : List ℝ, (∀ a ∈ m, (μEst - zMax id c) ^ 2 ≤ (id a - μEst) ^ 2) →
        (m.map fun _ => (μEst - zMax id c) ^ 2).sum ≤ (m.map fun a => (id a - μEst) ^ 2).sum := by
      intro m hm
      induction m with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hm y List.mem_cons_self)
          (ih fun a ha => hm a (List.mem_cons_of_mem y ha))
    calc
      (μEst - zMax id c) ^ 2 * (c.length : ℝ)
        = (c.map fun _ => (μEst - zMax id c) ^ 2).sum := by rw [hsum_const]; ring
      _ ≤ (c.map fun a => (id a - μEst) ^ 2).sum := hsum_le c hterm
  have hstd_lb : μEst - zMax id c ≤ zStdAbout id μEst c := by
    rw [zStdAbout, ← Real.sqrt_sq hgap.le]
    exact Real.sqrt_le_sqrt hvar_lb
  have hstd_pos : 0 < zStdAbout id μEst c := lt_of_lt_of_le hgap hstd_lb
  have hmin_le_μ : zMin id c ≤ μEst := by linarith
  intro x hx
  have hmap_simp : zMapAbout id μEst c scale x = (x - zMin id c) / zStdAbout id μEst c * scale := by
    rw [zMapAbout]
    have hdiv_np : (zMin id c - μEst) / zStdAbout id μEst c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmin_le_μ) hstd_pos.le
    rw [abs_of_nonpos hdiv_np]
    have hσ_ne : zStdAbout id μEst c ≠ 0 := ne_of_gt hstd_pos
    field_simp [hσ_ne]
    ring
  have hlt1 : zMapAbout id μEst c scale x < 1 := by
    rw [hmap_simp]
    have hnum : x - zMin id c ≤ zMax id c - zMin id c := by
      have hxle : x ≤ zMax id c := le_zMax id hx
      linarith
    have hprod : (x - zMin id c) * scale < zStdAbout id μEst c := by nlinarith
    rw [div_mul_eq_mul_div, div_lt_one hstd_pos]
    exact hprod
  have hfl : ⌊zMapAbout id μEst c scale x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt1
  simp only [zBucketAbout, hfl, zero_min]

end MeanEstHeuristicNotes

end Papers.arxiv_2605_14419
