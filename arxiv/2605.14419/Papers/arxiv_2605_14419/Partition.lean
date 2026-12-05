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

public import CslibFrontier.Algorithms.Sorting.Counting
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2605_14419.ZScore

import Mathlib.Data.Finset.Range
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.Linarith

/-!
# Cluster Partitioning and Stable Distribution Pass for zSort

Formalization of the cluster partition `C_0, ..., C_{k-1}`, adjacent ordering invariant
`max(C_j) < min(C_{j+1})`, histogram/prefix-sum scatter pass (Algorithm 1, lines 194–210),
stability, permutation invariance, and strict-progress guarantee from Section 3 of
`arXiv:2605.14419` (`main.tex`, lines 113–210).

## Main definitions

* `cluster`: the `j`-th cluster `C_j` preserving original input order (`main.tex:140`).
* `scatterPass`: concatenation of `C_0, ..., C_{k-1}` in bucket order.
* `bucketKeyAt`, `bucketCount`, `bucketOffset`: histogram and prefix-sum offsets of Algorithm 1
  (`main.tex:194–205`).
* `scatterPos`, `scatterPerm`, `clustersArr`: index bijection and scattered array built directly
  from `Cslib.Algorithms.CountingSort.position` (`main.tex:207–210`).

## Main results

* `cluster_disjoint`, `exists_mem_cluster`, `zMax_cluster_lt_zMin_cluster`: disjointness,
  coverage, and strict ordering invariant `max(C_j) < min(C_{j+1})` (`main.tex:116–118`).
* `bucketCount_eq_cluster_length`, `bucketOffset_eq_sum_bucketCount`,
  `ofFn_clustersArr_eq_scatterPass`: exact equivalence between Algorithm 1's imperative
  histogram/prefix-sum/scatter pass and cluster concatenation.
* `scatterPerm_eq_tuple_sort_bucket`, `isStable_key_scatterPerm`, `scatterPass_filter_eq`:
  single-pass stability in both Mathlib's `IsStable`/`Tuple.sort` and list-filter formulations.
* `cluster_length_perm`: histogram invariance under arbitrary input permutations (`main.tex:152`).
* `cluster_length_lt`: strict cluster shrinkage on every non-constant array when `2 ≤ k` and
  `1 / 2 ≤ scale`, guaranteeing termination of exact-mean recursive zSort.
-/

public section

namespace Papers.arxiv_2605_14419

section Definitions

variable {α : Type*}

/-- Cluster `C_j` of elements mapped to bucket `j`, preserving input order (`main.tex:140`). -/
noncomputable def cluster (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) : List α :=
  l.filter fun a => decide (zBucket key l k scale (key a) = j)

/-- Concatenation of clusters `C_0, ..., C_{k-1}` in increasing bucket order. -/
noncomputable def scatterPass (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) : List α :=
  (List.range k).flatMap (cluster key k scale l)

/-- Bucket index at position `i` of `l` (defaulting to `0` for `i ≥ l.length`), matching the
key function interface of `Cslib.Algorithms.CountingSort`. -/
noncomputable def bucketKeyAt (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (i : ℕ) : ℕ :=
  if hi : i < l.length then zBucket key l k scale (key l[i]) else 0

/-- Histogram count `counts[j]` of elements assigned to bucket `j` (Algorithm 1, lines 196–199). -/
noncomputable def bucketCount (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) : ℕ :=
  Nat.count (fun i => bucketKeyAt key k scale l i = j) l.length

/-- Prefix-sum starting offset `offsets[j]` of bucket `j` (Algorithm 1, lines 201–205). -/
noncomputable def bucketOffset (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) : ℕ :=
  Nat.count (fun i => bucketKeyAt key k scale l i < j) l.length

/-- Forward scatter bijection mapping original index `i : Fin l.length` to its destination index
in `clustersArr` via `Cslib.Algorithms.CountingSort.position` (Algorithm 1, lines 207–210). -/
noncomputable def scatterPos (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    Equiv.Perm (Fin l.length) :=
  Equiv.ofBijective
    (fun i : Fin l.length =>
      ⟨Cslib.Algorithms.CountingSort.position (bucketKeyAt key k scale l) l.length i.val,
        Cslib.Algorithms.CountingSort.position_lt (bucketKeyAt key k scale l) i.isLt⟩)
    (Cslib.Algorithms.CountingSort.position_bijective (bucketKeyAt key k scale l) l.length)

/-- Inverse scatter permutation mapping output index `p : Fin l.length` to the original index
placed at `clustersArr[p]`, matching Mathlib's `Tuple.sort` convention. -/
noncomputable def scatterPerm (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    Equiv.Perm (Fin l.length) :=
  (scatterPos key k scale l).symm

/-- The scattered output array `clustersArr` produced by Algorithm 1 lines 207–210. -/
noncomputable def clustersArr (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    Fin l.length → α :=
  fun p => l[(scatterPerm key k scale l p).val]

end Definitions

section ClusterProperties

variable {α : Type*}

/-- Congruence characterization of `cluster`: any function `f : α → ℕ` agreeing with
`zBucket key l k scale (key ·)` on elements of `l` determines `cluster key k scale l j` via
`List.filter`. -/
theorem cluster_eq_filter_of_eqOn (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ)
    (f : α → ℕ) (hf : ∀ a ∈ l, zBucket key l k scale (key a) = f a) :
    cluster key k scale l j = l.filter (fun a => decide (f a = j)) := by
  unfold cluster
  apply List.filter_congr
  intro a ha
  rw [hf a ha]

/-- Membership characterization for `cluster key k scale l j` (`main.tex:140`). -/
theorem mem_cluster_iff (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) (a : α) :
    a ∈ cluster key k scale l j ↔ a ∈ l ∧ zBucket key l k scale (key a) = j := by
  simp only [cluster, List.mem_filter, decide_eq_true_eq]

/-- Pairwise disjointness `C_p ∩ C_q = ∅` for `p ≠ q` (`main.tex:117`). -/
theorem cluster_disjoint (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α)
    {p q : ℕ} (hpq : p ≠ q) (a : α) :
    ¬ (a ∈ cluster key k scale l p ∧ a ∈ cluster key k scale l q) := by
  rintro ⟨hp, hq⟩
  rw [mem_cluster_iff] at hp hq
  exact hpq (hp.2.symm.trans hq.2)

/-- Coverage `⋃_{j=0}^{k-1} C_j = S` whenever `0 < k` (`main.tex:117`). -/
theorem exists_mem_cluster (key : α → ℝ) {k : ℕ} (hk : 0 < k) (scale : ℝ) (l : List α)
    {a : α} (ha : a ∈ l) :
    ∃ j < k, a ∈ cluster key k scale l j :=
  ⟨zBucket key l k scale (key a), zBucket_lt key l hk scale (key a),
    (mem_cluster_iff key k scale l _ a).mpr ⟨ha, rfl⟩⟩

/-- Duplicate grouping (`main.tex:153`): elements with equal keys always belong to the same
cluster. -/
theorem mem_cluster_of_eq_key (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ)
    {a b : α} (ha : a ∈ cluster key k scale l j) (hb : b ∈ l) (hkey : key a = key b) :
    b ∈ cluster key k scale l j := by
  rw [mem_cluster_iff] at ha ⊢
  exact ⟨hb, hkey ▸ ha.2⟩

/-- Cross-cluster strict ordering: every element in `C_p` has strictly smaller key than every
element in `C_q` whenever `p < q`, `σ > 0`, and `scale > 0` (`main.tex:118`). -/
theorem lt_of_mem_cluster_lt (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    (k : ℕ) {scale : ℝ} (hscale : 0 < scale) {p q : ℕ} (hpq : p < q)
    {a b : α} (ha : a ∈ cluster key k scale l p) (hb : b ∈ cluster key k scale l q) :
    key a < key b := by
  rw [mem_cluster_iff] at ha hb
  exact lt_of_zBucket_lt key hσ k hscale (ha.2.symm ▸ hb.2.symm ▸ hpq)

/-- Ordering invariant `max(C_p) < min(C_q)` for any two nonempty clusters with `p < q`
(specializing to `max(C_j) < min(C_{j+1})` for adjacent clusters, `main.tex:118`). -/
theorem zMax_cluster_lt_zMin_cluster (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    (k : ℕ) {scale : ℝ} (hscale : 0 < scale) {p q : ℕ} (hpq : p < q)
    (hp : cluster key k scale l p ≠ []) (hq : cluster key k scale l q ≠ []) :
    zMax key (cluster key k scale l p) < zMin key (cluster key k scale l q) := by
  obtain ⟨a, ha, hmax⟩ := exists_eq_zMax key hp
  obtain ⟨b, hb, hmin⟩ := exists_eq_zMin key hq
  rw [← hmax, ← hmin]
  exact lt_of_mem_cluster_lt key hσ k hscale hpq ha hb

/-- Adjacent cluster ordering invariant `max(C_j) < min(C_{j+1})` (`main.tex:118`). -/
theorem zMax_cluster_lt_zMin_cluster_succ (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    (k : ℕ) {scale : ℝ} (hscale : 0 < scale) (j : ℕ)
    (hj : cluster key k scale l j ≠ []) (hj1 : cluster key k scale l (j + 1) ≠ []) :
    zMax key (cluster key k scale l j) < zMin key (cluster key k scale l (j + 1)) :=
  zMax_cluster_lt_zMin_cluster key hσ k hscale (Nat.lt_succ_self j) hj hj1

/-- Permuting the input permutes each cluster (`main.tex:152`). -/
theorem cluster_perm (key : α → ℝ) (k : ℕ) (scale : ℝ) {l₁ l₂ : List α}
    (h : List.Perm l₁ l₂) (j : ℕ) :
    List.Perm (cluster key k scale l₁ j) (cluster key k scale l₂ j) := by
  unfold cluster
  have hfn : (fun a => decide (zBucket key l₁ k scale (key a) = j)) =
      (fun a => decide (zBucket key l₂ k scale (key a) = j)) := by
    funext a
    rw [zBucket_perm key h]
  rw [hfn]
  exact h.filter _

/-- Histogram invariance (`main.tex:152`): cluster sizes are invariant under input permutations. -/
theorem cluster_length_perm (key : α → ℝ) (k : ℕ) (scale : ℝ) {l₁ l₂ : List α}
    (h : List.Perm l₁ l₂) (j : ℕ) :
    (cluster key k scale l₁ j).length = (cluster key k scale l₂ j).length :=
  (cluster_perm key k scale h j).length_eq

/-- Strict cluster shrinkage: on any non-constant nonempty list with `2 ≤ k` and `1 / 2 ≤ scale`,
every cluster has strictly fewer elements than `l`, guaranteeing termination of exact-mean
recursive zSort. -/
theorem cluster_length_lt (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hne : zMin key l ≠ zMean key l) {k : ℕ} (hk : 2 ≤ k) {scale : ℝ}
    (hscale : (1 : ℝ) / 2 ≤ scale) (j : ℕ) :
    (cluster key k scale l j).length < l.length := by
  have hσ : 0 < zStd key l := zStd_pos_of_zMin_ne_zMean key hl hne
  rw [cluster, List.length_filter_lt_length_iff_exists]
  by_cases hj : j = 0
  · subst hj
    obtain ⟨b, hb, hmax⟩ := exists_eq_zMax key hl
    have hge := one_le_zBucket_zMax key hl hσ hk hscale
    refine ⟨b, hb, ?_⟩
    simp only [hmax, decide_eq_true_eq]
    omega
  · obtain ⟨a, ha, hmin⟩ := exists_eq_zMin key hl
    have hzero := zBucket_zMin_eq_zero key hl hσ k scale
    refine ⟨a, ha, ?_⟩
    simp only [hmin, hzero, decide_eq_true_eq]
    exact Ne.symm hj

end ClusterProperties

section CountingSortBridge

variable {α : Type*}

private lemma nat_count_filter_eq_length (l : List α) (f : α → ℕ) (j : ℕ) :
    Nat.count (fun i => (if hi : i < l.length then f l[i] else 0) = j) l.length =
      (l.filter fun a => decide (f a = j)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Nat.count_eq_card_filter_range]
    have hsplit : Finset.range (x :: xs).length =
        insert 0 ((Finset.range xs.length).image Nat.succ) := by
      ext n
      cases n with
      | zero => simp
      | succ m => simp
    have hnotmem : 0 ∉ ((Finset.range xs.length).image Nat.succ).filter
        (fun i => (if hi : i < (x :: xs).length then f (x :: xs)[i] else 0) = j) := by
      simp
    have himg :
        (((Finset.range xs.length).image Nat.succ).filter
          (fun i => (if hi : i < (x :: xs).length then f (x :: xs)[i] else 0) = j)).card =
        Nat.count (fun i => (if hi : i < xs.length then f xs[i] else 0) = j) xs.length := by
      rw [Nat.count_eq_card_filter_range, Finset.filter_image,
        Finset.card_image_of_injective _ Nat.succ_injective]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro hi
      simp [hi]
    rw [hsplit, Finset.filter_insert]
    have hpos : 0 < (x :: xs).length := Nat.zero_lt_succ _
    simp only [hpos, ↓reduceDIte, List.getElem_cons_zero]
    by_cases hx : f x = j
    · simp only [eq_true hx, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnotmem, himg, ih]
      simp only [List.filter_cons, eq_true hx, decide_true, ↓reduceIte, List.length_cons]
    · simp only [eq_false hx, ↓reduceIte]
      rw [himg, ih]
      simp only [List.filter_cons, eq_false hx, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The histogram count `bucketCount` matches the cluster cardinality `(cluster ... j).length`
(Algorithm 1, lines 196–199). -/
theorem bucketCount_eq_cluster_length (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) :
    bucketCount key k scale l j = (cluster key k scale l j).length :=
  nat_count_filter_eq_length l (fun a => zBucket key l k scale (key a)) j

/-- Prefix-sum recurrence `offsets[j + 1] = offsets[j] + counts[j]` (Algorithm 1, lines 201–205),
derived directly from `Cslib.Algorithms.CountingSort.count_lt_succ`. -/
theorem bucketOffset_succ (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) :
    bucketOffset key k scale l (j + 1) =
      bucketOffset key k scale l j + bucketCount key k scale l j :=
  Cslib.Algorithms.CountingSort.count_lt_succ (bucketKeyAt key k scale l) l.length j

/-- Prefix-sum identity `offsets[j] = ∑_{c < j} counts[c]` (Algorithm 1, lines 201–205),
derived directly from `Cslib.Algorithms.CountingSort.sum_count_eq_count_lt`. -/
theorem bucketOffset_eq_sum_bucketCount (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (j : ℕ) :
    bucketOffset key k scale l j =
      ∑ c ∈ Finset.range j, bucketCount key k scale l c :=
  (Cslib.Algorithms.CountingSort.sum_count_eq_count_lt (bucketKeyAt key k scale l) l.length j).symm

/-- The bucket counts across `0, ..., k - 1` sum to `l.length` whenever `0 < k`. -/
theorem sum_cluster_lengths (key : α → ℝ) {k : ℕ} (hk : 0 < k) (scale : ℝ) (l : List α) :
    (∑ j ∈ Finset.range k, (cluster key k scale l j).length) = l.length := by
  have hsum : (∑ j ∈ Finset.range k, (cluster key k scale l j).length) =
      bucketOffset key k scale l k := by
    rw [bucketOffset_eq_sum_bucketCount]
    refine Finset.sum_congr rfl fun j _ => (bucketCount_eq_cluster_length key k scale l j).symm
  rw [hsum, bucketOffset, Nat.count_eq_card_filter_range]
  have hall : (Finset.range l.length).filter (fun i => bucketKeyAt key k scale l i < k) =
      Finset.range l.length := by
    rw [Finset.filter_eq_self]
    intro i hi
    have hilt : i < l.length := Finset.mem_range.mp hi
    simp only [bucketKeyAt, hilt, dite_true]
    exact zBucket_lt key l hk scale _
  rw [hall, Finset.card_range]

/-- Forward scatter equation: `clustersArr` places input `l[i]` at `scatterPos i`
(Algorithm 1, lines 207–210). -/
theorem clustersArr_scatterPos (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) (i : Fin l.length) :
    clustersArr key k scale l (scatterPos key k scale l i) = l[i.val] := by
  simp only [clustersArr, scatterPerm, Equiv.symm_apply_apply]

/-- The scattered array `clustersArr` is monotone in bucket index. -/
theorem monotone_bucket_scatterPerm (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    Monotone fun p : Fin l.length =>
      zBucket key l k scale (key (clustersArr key k scale l p)) := by
  intro p q hpq
  by_contra hlt
  push Not at hlt
  set i := scatterPerm key k scale l p
  set j := scatterPerm key k scale l q
  have hpi : scatterPos key k scale l i = p := (scatterPos key k scale l).apply_symm_apply p
  have hqj : scatterPos key k scale l j = q := (scatterPos key k scale l).apply_symm_apply q
  have hkey : bucketKeyAt key k scale l j.val < bucketKeyAt key k scale l i.val := by
    simpa only [bucketKeyAt, i.isLt, j.isLt, dite_true, clustersArr] using hlt
  have hpos := Cslib.Algorithms.CountingSort.position_lt_key (bucketKeyAt key k scale l) j.isLt hkey
  have hq_lt_p : q.val < p.val := by
    simpa only [← hpi, ← hqj, scatterPos, Equiv.ofBijective_apply] using hpos
  exact not_lt_of_ge hpq hq_lt_p

/-- Stability of the scatter pass with respect to bucket index in Mathlib's `IsStable` sense. -/
theorem isStable_bucket_scatterPerm (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    IsStable (fun i : Fin l.length => zBucket key l k scale (key l[i.val]))
      (scatterPerm key k scale l) := by
  rw [Tuple.isStable_iff]
  intro i j hkey
  have hkey' : bucketKeyAt key k scale l i.val = bucketKeyAt key k scale l j.val := by
    simpa only [bucketKeyAt, i.isLt, j.isLt, dite_true] using hkey
  have hinv : (scatterPerm key k scale l)⁻¹ = scatterPos key k scale l :=
    Equiv.symm_symm (scatterPos key k scale l)
  rw [hinv]
  constructor
  · intro hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact le_of_lt (Cslib.Algorithms.CountingSort.position_lt_same
        (bucketKeyAt key k scale l) l.length hlt hkey')
    · exact le_rfl
  · intro hpos
    by_contra hji
    push Not at hji
    have hlt := Cslib.Algorithms.CountingSort.position_lt_same
      (bucketKeyAt key k scale l) l.length hji hkey'.symm
    exact not_lt_of_ge hpos hlt

/-- The scatter permutation equals Mathlib's canonical stable sort `Tuple.sort` on bucket keys. -/
theorem scatterPerm_eq_tuple_sort_bucket (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    scatterPerm key k scale l =
      Tuple.sort (fun i : Fin l.length => zBucket key l k scale (key l[i.val])) :=
  Tuple.eq_sort_iff.mpr
    ⟨monotone_bucket_scatterPerm key k scale l, isStable_bucket_scatterPerm key k scale l⟩

/-- Single-pass stability with respect to original keys `key`: equal keys preserve their exact
relative input order (`main.tex:152`). -/
theorem isStable_key_scatterPerm (key : α → ℝ) (k : ℕ) (scale : ℝ) (l : List α) :
    IsStable (fun i : Fin l.length => key l[i.val]) (scatterPerm key k scale l) := by
  intro p q hpq hkey
  exact isStable_bucket_scatterPerm key k scale l hpq (congrArg (zBucket key l k scale) hkey)

private lemma filter_getElem_of_index (l : List α) (p : α → Bool) :
    ∀ (i : ℕ) (hi : i < l.length), p l[i] = true →
      ∃ hlt : Nat.count (fun t => if ht : t < l.length then p l[t] = true else False) i <
          (l.filter p).length,
        (l.filter p)[Nat.count (fun t => if ht : t < l.length then p l[t] = true else False) i] =
          l[i] := by
  induction l with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    intro i hi hpi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hpi
      simp only [Nat.count_zero, List.filter_cons, hpi, ↓reduceIte, List.length_cons]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    | succ m =>
      have hm : m < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hpi ⊢
      obtain ⟨hlt, heq⟩ := ih m hm hpi
      have hcnt :
          Nat.count (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)
            (m + 1) =
          (if p x = true then 1 else 0) +
            Nat.count (fun t => if ht : t < xs.length then p xs[t] = true else False) m := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        have hsplit : Finset.range (m + 1) = insert 0 ((Finset.range m).image Nat.succ) := by
          ext n
          cases n with
          | zero => simp
          | succ r => simp
        rw [hsplit, Finset.filter_insert]
        have hnotmem : 0 ∉ ((Finset.range m).image Nat.succ).filter
            (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False) := by
          simp
        have himg :
            (((Finset.range m).image Nat.succ).filter
              (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)).card =
            ((Finset.range m).filter
              (fun t => if ht : t < xs.length then p xs[t] = true else False)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
          congr 1
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
          intro ht
          have htxs : t < xs.length := ht.trans hm
          simp [htxs]
        by_cases hx : p x = true
        · have h0 : (if ht : 0 < (x :: xs).length then p (x :: xs)[0] = true else False) := by
            simpa using hx
          simp only [h0, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, hx, himg]
          omega
        · have h0 : ¬ (if ht : 0 < (x :: xs).length then p (x :: xs)[0] = true else False) := by
            simpa using hx
          have hxf : p x = false := Bool.eq_false_iff.mpr hx
          simp only [h0, ↓reduceIte, hxf, Bool.false_eq_true, himg]
          omega
      simp only [List.filter_cons]
      by_cases hx : p x = true
      · simp only [hx, ↓reduceIte] at hcnt ⊢
        have hlt' :
            Nat.count (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)
              (m + 1) < (x :: xs.filter p).length := by
          have hlc : (x :: xs.filter p).length = (xs.filter p).length + 1 := rfl
          omega
        refine ⟨hlt', ?_⟩
        have hidx :
            Nat.count (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)
              (m + 1) =
            Nat.count (fun t => if ht : t < xs.length then p xs[t] = true else False) m + 1 := by
          omega
        have hstep :
            (x :: xs.filter p)[Nat.count
              (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)
              (m + 1)]'hlt' =
            (x :: xs.filter p)[Nat.count
              (fun t => if ht : t < xs.length then p xs[t] = true else False) m + 1]'(by
                have hlc : (x :: xs.filter p).length = (xs.filter p).length + 1 := rfl
                omega) := by
          congr 1
        rw [hstep, List.getElem_cons_succ]
        exact heq
      · have hxf : p x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, zero_add] at hcnt
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        have hlt' :
            Nat.count (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)
              (m + 1) < (xs.filter p).length := by
          omega
        refine ⟨hlt', ?_⟩
        have hstep :
            (xs.filter p)[Nat.count
              (fun t => if ht : t < (x :: xs).length then p (x :: xs)[t] = true else False)
              (m + 1)]'hlt' =
            (xs.filter p)[Nat.count
              (fun t => if ht : t < xs.length then p xs[t] = true else False) m]'hlt := by
          congr 1
        rw [hstep]
        exact heq

private lemma flatMap_range_length (f : ℕ → List α) (k : ℕ) :
    ((List.range k).flatMap f).length = ∑ j ∈ Finset.range k, (f j).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

private lemma flatMap_range_getElem (f : ℕ → List α) (k b r : ℕ) (hb : b < k)
    (hr : r < (f b).length) :
    ∃ hlt : (∑ c ∈ Finset.range b, (f c).length) + r < ((List.range k).flatMap f).length,
      ((List.range k).flatMap f)[(∑ c ∈ Finset.range b, (f c).length) + r] = (f b)[r] := by
  induction k with
  | zero => cases hb
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbk | rfl
    · obtain ⟨hlt, heq⟩ := ih hbk
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left hlt]
      exact heq
    · have hlen := flatMap_range_length f b
      refine ⟨by rw [List.length_append, hlen]; omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega

/-- Exact equivalence between Algorithm 1's imperative histogram/prefix-sum/scatter array
`clustersArr` (lines 194–210) and cluster concatenation `scatterPass` (`C_0 ++ ... ++ C_{k-1}`). -/
theorem ofFn_clustersArr_eq_scatterPass (key : α → ℝ) {k : ℕ} (hk : 0 < k)
    (scale : ℝ) (l : List α) :
    List.ofFn (clustersArr key k scale l) = scatterPass key k scale l := by
  have hlen : (scatterPass key k scale l).length = l.length := by
    rw [scatterPass, flatMap_range_length, sum_cluster_lengths key hk scale l]
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro p hp1 hp2
    rw [List.length_ofFn] at hp1
    set i : Fin l.length := scatterPerm key k scale l ⟨p, hp1⟩
    have hpos_val :
        Cslib.Algorithms.CountingSort.position (bucketKeyAt key k scale l) l.length i.val = p := by
      have h := (scatterPos key k scale l).apply_symm_apply ⟨p, hp1⟩
      exact congrArg Fin.val h
    set b := zBucket key l k scale (key l[i.val])
    have hb_lt : b < k := zBucket_lt key l hk scale _
    have hkey_i : bucketKeyAt key k scale l i.val = b := by
      simp only [bucketKeyAt, i.isLt, dite_true, b]
    have hcnt_eq :
        Nat.count (fun t => bucketKeyAt key k scale l t = b) i.val =
          Nat.count
            (fun t => if ht : t < l.length then decide (zBucket key l k scale (key l[t]) = b) = true
              else False) i.val := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro t ht
      have ht' : t < l.length := (Finset.mem_range.mp ht).trans i.isLt
      simp [bucketKeyAt, ht']
    have hfilt := filter_getElem_of_index l
      (fun a => decide (zBucket key l k scale (key a) = b)) i.val i.isLt (by simp [b])
    obtain ⟨hr_lt, hfilt_eq⟩ := hfilt
    have hr_lt' : Nat.count (fun t => bucketKeyAt key k scale l t = b) i.val <
        (cluster key k scale l b).length := by
      simpa only [cluster, hcnt_eq] using hr_lt
    have hfilt_eq' :
        (cluster key k scale l b)[Nat.count (fun t => bucketKeyAt key k scale l t = b) i.val] =
          l[i.val] := by
      simpa only [cluster, hcnt_eq] using hfilt_eq
    have hfm := flatMap_range_getElem (cluster key k scale l) k b
      (Nat.count (fun t => bucketKeyAt key k scale l t = b) i.val) hb_lt hr_lt'
    obtain ⟨hfm_lt, hfm_eq⟩ := hfm
    have hoff : (∑ c ∈ Finset.range b, (cluster key k scale l c).length) =
        bucketOffset key k scale l b := by
      rw [bucketOffset_eq_sum_bucketCount]
      refine Finset.sum_congr rfl fun c _ => (bucketCount_eq_cluster_length key k scale l c).symm
    have hidx : (∑ c ∈ Finset.range b, (cluster key k scale l c).length) +
        Nat.count (fun t => bucketKeyAt key k scale l t = b) i.val = p := by
      rw [hoff, ← hpos_val, bucketOffset, Cslib.Algorithms.CountingSort.position, hkey_i]
    rw [List.getElem_ofFn]
    have hleft : clustersArr key k scale l ⟨p, hp1⟩ = l[i.val] := rfl
    rw [hleft, ← hfilt_eq', ← hfm_eq]
    simp only [scatterPass, hidx]

/-- `scatterPass` is a permutation of the input list `l` whenever `0 < k`. -/
theorem scatterPass_perm (key : α → ℝ) {k : ℕ} (hk : 0 < k) (scale : ℝ) (l : List α) :
    List.Perm (scatterPass key k scale l) l := by
  rw [← ofFn_clustersArr_eq_scatterPass key hk scale l]
  have hcomp : clustersArr key k scale l = (fun i : Fin l.length => l[i.val]) ∘
      (scatterPerm key k scale l) := rfl
  rw [hcomp]
  have hperm := (scatterPerm key k scale l).ofFn_comp_perm (fun i : Fin l.length => l[i.val])
  simpa only [List.ofFn_getElem] using hperm

/-- List-level stability of a single scatter pass: for every key `v`, elements with `key a = v`
appear in `scatterPass` in their exact original relative order (`main.tex:152`). -/
theorem scatterPass_filter_eq (key : α → ℝ) {k : ℕ} (hk : 0 < k) (scale : ℝ)
    (l : List α) (v : ℝ) :
    (scatterPass key k scale l).filter (fun a => decide (key a = v)) =
      l.filter (fun a => decide (key a = v)) := by
  unfold scatterPass
  rw [List.filter_flatMap]
  set b := zBucket key l k scale v
  have hb_lt : b < k := zBucket_lt key l hk scale v
  have hother : ∀ j, j ≠ b →
      (cluster key k scale l j).filter (fun a => decide (key a = v)) = [] := by
    intro j hj
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [mem_cluster_iff] at ha
    simp only [decide_eq_true_eq]
    intro hv
    exact hj (ha.2.symm.trans (hv ▸ rfl))
  have hself : (cluster key k scale l b).filter (fun a => decide (key a = v)) =
      l.filter (fun a => decide (key a = v)) := by
    unfold cluster
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases hv : key a = v
    · simp [hv, b]
    · simp [hv]
  have hflat : ∀ n : ℕ, b < n →
      ((List.range n).flatMap fun j =>
        (cluster key k scale l j).filter (fun a => decide (key a = v))) =
      (cluster key k scale l b).filter (fun a => decide (key a = v)) := by
    intro n hn
    induction n with
    | zero => cases hn
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hbn | rfl
      · rw [hother n (ne_of_gt hbn), List.append_nil]
        exact ih hbn
      · have hzero : ((List.range b).flatMap fun j =>
            (cluster key k scale l j).filter (fun a => decide (key a = v))) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          exact hother j (ne_of_lt (List.mem_range.mp hj))
        rw [hzero, List.nil_append]
  rw [hflat k hb_lt, hself]

private lemma perm_flatMap_of_pointwise_aux {β : Type*} (xs : List β) (f g : β → List α)
    (h : ∀ x ∈ xs, List.Perm (f x) (g x)) :
    List.Perm (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Concatenating permuted clusters across `0, ..., k - 1` produces a permutation of `l`. -/
theorem perm_flatMap_of_perm_cluster (key : α → ℝ) {k : ℕ} (hk : 0 < k) (scale : ℝ)
    (l : List α) (f : ℕ → List α)
    (hf : ∀ j < k, List.Perm (f j) (cluster key k scale l j)) :
    List.Perm ((List.range k).flatMap f) l :=
  (perm_flatMap_of_pointwise_aux (List.range k) f (cluster key k scale l)
    fun j hj => hf j (List.mem_range.mp hj)).trans (scatterPass_perm key hk scale l)

/-- If each processed cluster preserves the relative order of elements with key `v`, then
concatenating them across `0, ..., k - 1` preserves the relative order of key `v` in `l`. -/
theorem filter_flatMap_of_filter_cluster (key : α → ℝ) {k : ℕ} (hk : 0 < k) (scale : ℝ)
    (l : List α) (f : ℕ → List α) (v : ℝ)
    (hf : ∀ j < k,
      (f j).filter (fun a => decide (key a = v)) =
        (cluster key k scale l j).filter (fun a => decide (key a = v))) :
    ((List.range k).flatMap f).filter (fun a => decide (key a = v)) =
      l.filter (fun a => decide (key a = v)) := by
  rw [List.filter_flatMap]
  have hcongr :
      ((List.range k).flatMap fun j => (f j).filter (fun a => decide (key a = v))) =
        ((List.range k).flatMap fun j =>
          (cluster key k scale l j).filter (fun a => decide (key a = v))) :=
    List.flatMap_congr fun j hj => hf j (List.mem_range.mp hj)
  rw [hcongr, ← List.filter_flatMap]
  exact scatterPass_filter_eq key hk scale l v

end CountingSortBridge

end Papers.arxiv_2605_14419
