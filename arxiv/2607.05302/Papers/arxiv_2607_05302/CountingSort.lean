module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Clausecker, Florian Schintke,
   "Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort", arXiv:2607.05302,
   https://arxiv.org/abs/2607.05302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Sorting.Counting
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.PiLex

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Count

/-!
# Out-of-place LSD radix sort specification (Section 1, Algorithm 1)

This module formalizes the conventional out-of-place LSD (least significant digit) radix sort
round (`radixSortStep`, Algorithm 1 of Clausecker & Schintke, `arXiv:2607.05302`,
`main.tex:91-110`) and multi-round LSD radix sort over `nt`-tuples of keys in an alphabet of
size `σ`.

## Main definitions

* `Papers.arxiv_2607_05302.histogram`: histogram `H` of bucket counts (Alg. 1, lines 95–98).
* `Papers.arxiv_2607_05302.prefixSums`: prefix sum `S` of bucket starts (Alg. 1, lines 99–102).
* `Papers.arxiv_2607_05302.radixSortStep`: imperative out-of-place LSD radix sort round
  scattering `A` into `A'` (Alg. 1, lines 94–108).
* `Papers.arxiv_2607_05302.stableBucketSort`: list-level stable bucket sort by a single key
  function `α → Fin σ`.
* `Papers.arxiv_2607_05302.lsdRadixSort`: multi-round LSD radix sort over key positions
  `nt - 1, ..., 0`.

## Main results

* `Papers.arxiv_2607_05302.radixSortStep_scatter`: Algorithm 1 places `A i` at the exact
  canonical stable counting-sort position `Cslib.Algorithms.CountingSort.position`.
* `Papers.arxiv_2607_05302.radixSortStep_eq_stableBucketSort`: `List.ofFn (radixSortStep ...)`
  equals `stableBucketSort key (List.ofFn A)`.
* `Papers.arxiv_2607_05302.lsdRadixSort_perm`, `lsdRadixSort_sorted`, `lsdRadixSort_stable`:
  multi-round LSD radix sort produces a stable, lexicographically sorted permutation of the input.
-/

public section

namespace Papers.arxiv_2607_05302

open Cslib.Algorithms.CountingSort

section SingleRound

variable {α : Type*} {n σ : ℕ}

/-- Key value of index `i` extended by `0` outside `i < n`, matching
`Cslib.Algorithms.CountingSort.position`. -/
@[expose] def keyAt (key : α → Fin σ) (A : Fin n → α) (i : ℕ) : ℕ :=
  if h : i < n then (key (A ⟨i, h⟩)).val else 0

/-- Histogram `H[c]` counting occurrences of symbol `c` in `A` (Algorithm 1, lines 95–98). -/
def histogram (key : α → Fin σ) (A : Fin n → α) : Fin σ → ℕ :=
  (List.finRange n).foldl
    (fun H i => Function.update H (key (A i)) (H (key (A i)) + 1))
    (fun _ => 0)

/-- Prefix-sum bucket starts `S[c]` (Algorithm 1, lines 99–102): `S[0] = 0` and
`S[c+1] = S[c] + H[c]`. -/
def prefixSums (H : Fin σ → ℕ) : Fin σ → ℕ
  | ⟨0, _⟩ => 0
  | ⟨c + 1, hc⟩ =>
      prefixSums H ⟨c, Nat.lt_of_succ_lt hc⟩ + H ⟨c, Nat.lt_of_succ_lt hc⟩

/-- Mutable scatter state `(A', S)` during the scatter loop of Algorithm 1 (lines 103–107). -/
structure ScatterState (α : Type*) (n σ : ℕ) where
  /-- Output array `A'` under construction. -/
  out : Fin n → α
  /-- Next write index `S[c]` for each bucket `c`. -/
  nextIdx : Fin σ → ℕ

/-- One scatter iteration of Algorithm 1 (lines 104–106): write `A[i]` to `A'[S[c]]` and
increment `S[c]`. -/
def scatterStep (key : α → Fin σ) (A : Fin n → α)
    (st : ScatterState α n σ) (i : Fin n) : ScatterState α n σ :=
  let c := key (A i)
  let pos := st.nextIdx c
  let out' := if h : pos < n then Function.update st.out ⟨pos, h⟩ (A i) else st.out
  { out := out', nextIdx := Function.update st.nextIdx c (pos + 1) }

/-- Out-of-place LSD radix sort round `radixSortStep(A', A, t)` (Algorithm 1, `main.tex:91-110`),
taking an initial output buffer `initOut` (which is completely overwritten). -/
def radixSortStep (key : α → Fin σ) (initOut A : Fin n → α) : Fin n → α :=
  let H := histogram key A
  let S := prefixSums H
  ((List.finRange n).foldl (scatterStep key A) { out := initOut, nextIdx := S }).out

/-- List-level stable bucket sort by a single key `α → Fin σ`. -/
def stableBucketSort (key : α → Fin σ) (xs : List α) : List α :=
  (List.finRange σ).flatMap fun c => xs.filter fun x => decide (key x = c)

/-- Characterization of `stableBucketSort` as a flatMap of per-bucket filters. -/
theorem stableBucketSort_eq_flatMap (key : α → Fin σ) (xs : List α) :
    stableBucketSort key xs =
      (List.finRange σ).flatMap fun c => xs.filter fun x => decide (key x = c) := by rfl

private theorem histogram_foldl_prefix (key : α → Fin σ) (A : Fin n → α) (m : ℕ)
    (hm : m ≤ n) :
    ∀ c : Fin σ,
      ((List.finRange n).take m).foldl
        (fun H i => Function.update H (key (A i)) (H (key (A i)) + 1))
        (fun _ => 0) c =
        Nat.count (fun k => keyAt key A k = c.val) m := by
  induction m with
  | zero =>
      intro c
      simp
  | succ m ih =>
      have hm' : m < n := Nat.lt_of_succ_le hm
      have htake : (List.finRange n).take (m + 1) =
          (List.finRange n).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm'])]
        simp
      intro c
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.count_succ]
      by_cases hEq : key (A ⟨m, hm'⟩) = c
      · have hAt : keyAt key A m = c.val := by simp [keyAt, hm', hEq]
        rw [hEq, Function.update_self, ih (Nat.le_of_lt hm')]
        simp [hAt]
      · have hAt : keyAt key A m ≠ c.val := by
          simp only [keyAt, hm', ↓reduceDIte]
          intro hval
          exact hEq (Fin.ext hval)
        rw [Function.update_of_ne (Ne.symm hEq), ih (Nat.le_of_lt hm')]
        simp [hAt]

/-- The histogram `H[c]` equals the exact count of indices with key `c`. -/
theorem histogram_eq_count (key : α → Fin σ) (A : Fin n → α) (c : Fin σ) :
    histogram key A c = Nat.count (fun k => keyAt key A k = c.val) n := by
  have h := histogram_foldl_prefix key A n (le_refl n) c
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- The prefix sum `S[c]` equals the count of elements with key strictly less than `c`. -/
theorem prefixSums_histogram_eq_count_lt (key : α → Fin σ) (A : Fin n → α) (c : Fin σ) :
    prefixSums (histogram key A) c =
      Nat.count (fun k => keyAt key A k < c.val) n := by
  rcases c with ⟨c, hc⟩
  induction c with
  | zero =>
      simp [prefixSums]
  | succ c ih =>
      simp only [prefixSums]
      rw [ih (Nat.lt_of_succ_lt hc), histogram_eq_count]
      exact (count_lt_succ (keyAt key A) n c).symm

private theorem scatter_foldl_prefix (key : α → Fin σ) (initOut A : Fin n → α) (m : ℕ)
    (hm : m ≤ n) :
    let st := ((List.finRange n).take m).foldl (scatterStep key A)
      { out := initOut, nextIdx := prefixSums (histogram key A) }
    (∀ c : Fin σ,
      st.nextIdx c =
        Nat.count (fun k => keyAt key A k < c.val) n +
          Nat.count (fun k => keyAt key A k = c.val) m) ∧
    (∀ (i : ℕ) (hi : i < m),
      st.out ⟨position (keyAt key A) n i, position_lt (keyAt key A) (Nat.lt_of_lt_of_le hi hm)⟩ =
        A ⟨i, Nat.lt_of_lt_of_le hi hm⟩) := by
  induction m with
  | zero =>
      refine ⟨fun c => ?_, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      simpa using prefixSums_histogram_eq_count_lt key A c
  | succ m ih =>
      have hm' : m < n := Nat.lt_of_succ_le hm
      obtain ⟨ihNext, ihOut⟩ := ih (Nat.le_of_lt hm')
      have htake : (List.finRange n).take (m + 1) =
          (List.finRange n).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm'])]
        simp
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st₀ := ((List.finRange n).take m).foldl (scatterStep key A)
        { out := initOut, nextIdx := prefixSums (histogram key A) }
      have hkey_m : keyAt key A m = (key (A ⟨m, hm'⟩)).val := by
        simp [keyAt, hm']
      have hpos_m : st₀.nextIdx (key (A ⟨m, hm'⟩)) = position (keyAt key A) n m := by
        rw [ihNext (key (A ⟨m, hm'⟩)), position, hkey_m]
      have hpos_lt : st₀.nextIdx (key (A ⟨m, hm'⟩)) < n := by
        rw [hpos_m]
        exact position_lt (keyAt key A) hm'
      refine ⟨?_, ?_⟩
      · intro c
        simp only [scatterStep]
        by_cases hEq : key (A ⟨m, hm'⟩) = c
        · have hAt : keyAt key A m = c.val := by rw [hkey_m, hEq]
          rw [hEq, Function.update_self, ihNext c, Nat.count_succ]
          simp [hAt]
          omega
        · have hAt : keyAt key A m ≠ c.val := by
            rw [hkey_m]
            intro hval
            exact hEq (Fin.ext hval)
          rw [Function.update_of_ne (Ne.symm hEq), ihNext c, Nat.count_succ]
          simp [hAt]
      · intro i hi
        simp only [scatterStep, hpos_lt, ↓reduceDIte]
        by_cases him : i = m
        · subst him
          have hfin : (⟨position (keyAt key A) n i, position_lt (keyAt key A) hm'⟩ : Fin n) =
              ⟨st₀.nextIdx (key (A ⟨i, hm'⟩)), hpos_lt⟩ := Fin.ext hpos_m.symm
          rw [hfin, Function.update_self]
        · have hi' : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him
          have hne :
              (⟨position (keyAt key A) n i, position_lt (keyAt key A) (Nat.lt_of_lt_of_le hi hm)⟩ :
                Fin n) ≠
              ⟨st₀.nextIdx (key (A ⟨m, hm'⟩)), hpos_lt⟩ := by
            intro heq
            have hval : position (keyAt key A) n i = position (keyAt key A) n m := by
              have hv := congrArg Fin.val heq
              simpa [hpos_m] using hv
            have hfin := position_injective (keyAt key A) n
              (a₁ := ⟨i, Nat.lt_of_lt_of_le hi hm⟩) (a₂ := ⟨m, hm'⟩) hval
            exact him (congrArg Fin.val hfin)
          rw [Function.update_of_ne hne]
          exact ihOut i hi'

/-- Algorithm 1 (`radixSortStep`) places every element `A[i]` at its exact canonical
stable counting-sort position `Cslib.Algorithms.CountingSort.position`. -/
theorem radixSortStep_scatter (key : α → Fin σ) (initOut A : Fin n → α) (i : Fin n) :
    radixSortStep key initOut A
        ⟨position (keyAt key A) n i.val, position_lt (keyAt key A) i.isLt⟩ =
      A i := by
  have h := (scatter_foldl_prefix key initOut A n (le_refl n)).2 i.val i.isLt
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- Algorithm 1 (`radixSortStep`) is independent of the initial contents of `A'`. -/
theorem radixSortStep_congr_initOut (key : α → Fin σ) (initOut₁ initOut₂ A : Fin n → α) :
    radixSortStep key initOut₁ A = radixSortStep key initOut₂ A := by
  funext j
  obtain ⟨i, hi⟩ := (position_bijective (keyAt key A) n).surjective j
  rw [← hi, radixSortStep_scatter, radixSortStep_scatter]

/-- For each bucket `c`, filtering `List.ofFn A` by `key x = c` matches the slice of
`radixSortStep` spanning `[count (< c), count (< c+1))`. -/
private theorem filter_ofFn_eq_ofFn_slice (key : α → Fin σ) (initOut A : Fin n → α) (c : Fin σ) :
    (List.ofFn A).filter (fun x => decide (key x = c)) =
      (List.ofFn (radixSortStep key initOut A)).extract
        (Nat.count (fun k => keyAt key A k < c.val) n)
        (Nat.count (fun k => keyAt key A k < c.val + 1) n) := by
  have hprefix : ∀ m (hm : m ≤ n),
      (((List.finRange n).take m).map A).filter (fun x => decide (key x = c)) =
        (List.ofFn (radixSortStep key initOut A)).extract
          (Nat.count (fun k => keyAt key A k < c.val) n)
          (Nat.count (fun k => keyAt key A k < c.val) n +
            Nat.count (fun k => keyAt key A k = c.val) m) := by
    intro m hm
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have hm' : m < n := Nat.lt_of_succ_le hm
        have htake : (List.finRange n).take (m + 1) =
            (List.finRange n).take m ++ [⟨m, hm'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hm'])]
          simp
        rw [htake, List.map_append, List.filter_append, ih (Nat.le_of_lt hm'), Nat.count_succ]
        by_cases hEq : key (A ⟨m, hm'⟩) = c
        · have hAt : keyAt key A m = c.val := by simp [keyAt, hm', hEq]
          have hpos : position (keyAt key A) n m =
              Nat.count (fun k => keyAt key A k < c.val) n +
                Nat.count (fun k => keyAt key A k = c.val) m := by
            simp [position, hAt]
          have hpos_lt : position (keyAt key A) n m < n := position_lt (keyAt key A) hm'
          simp only [hAt, ↓reduceIte, List.map_cons, List.map_nil, List.filter_cons, hEq,
            decide_true, List.filter_nil]
          rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
          have hsub1 :
              Nat.count (fun k => keyAt key A k < c.val) n +
                (Nat.count (fun k => keyAt key A k = c.val) m + 1) -
                Nat.count (fun k => keyAt key A k < c.val) n =
              Nat.count (fun k => keyAt key A k = c.val) m + 1 := by omega
          have hsub2 :
              Nat.count (fun k => keyAt key A k < c.val) n +
                Nat.count (fun k => keyAt key A k = c.val) m -
                Nat.count (fun k => keyAt key A k < c.val) n =
              Nat.count (fun k => keyAt key A k = c.val) m := by omega
          rw [hsub1, hsub2, List.take_succ_eq_append_getElem (by simp; omega)]
          simp only [List.getElem_drop, List.getElem_ofFn]
          congr 1
          have hidx :
              (⟨Nat.count (fun k => keyAt key A k < c.val) n +
                  Nat.count (fun k => keyAt key A k = c.val) m,
                by omega⟩ : Fin n) =
              ⟨position (keyAt key A) n m, hpos_lt⟩ := Fin.ext hpos.symm
          rw [hidx, radixSortStep_scatter key initOut A ⟨m, hm'⟩]
        · have hAt : keyAt key A m ≠ c.val := by
            simp only [keyAt, hm', ↓reduceDIte]
            intro hval
            exact hEq (Fin.ext hval)
          simp [hAt, hEq]
  have h := hprefix n (le_refl n)
  rw [List.take_of_length_le (by simp), ← count_lt_succ (keyAt key A) n c.val] at h
  simpa [List.ofFn_eq_map] using h

private theorem flatMap_extract_prefix (l : List α) (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hfMono : ∀ k, f k ≤ f (k + 1)) :
    ∀ m, ((List.finRange m).flatMap fun c => l.extract (f c.val) (f (c.val + 1))) =
      l.extract 0 (f m) := by
  intro m
  induction m with
  | zero => simp [hf0]
  | succ m ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hcast :
          (List.finRange m).flatMap
            (fun x => l.extract (f (Fin.castSucc x).val) (f ((Fin.castSucc x).val + 1))) =
            l.extract 0 (f m) := by
        simpa using ih
      rw [hcast]
      have h1 : f m ≤ f (m + 1) := hfMono m
      simp only [Fin.val_last, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      by_cases hlen : f m ≤ l.length
      · have hsplit := List.take_add (l := l) (i := f m) (j := f (m + 1) - f m)
        rw [Nat.add_sub_of_le h1] at hsplit
        exact hsplit.symm
      · have hgt : l.length ≤ f m := Nat.le_of_not_le hlen
        have hgt1 : l.length ≤ f (m + 1) := hgt.trans h1
        rw [List.take_of_length_le hgt, List.drop_of_length_le hgt, List.take_nil,
          List.append_nil, List.take_of_length_le hgt1]

/-- Algorithm 1 (`radixSortStep`) computes the exact list-level stable bucket sort
`stableBucketSort`. -/
theorem radixSortStep_eq_stableBucketSort (key : α → Fin σ) (initOut A : Fin n → α) :
    List.ofFn (radixSortStep key initOut A) = stableBucketSort key (List.ofFn A) := by
  unfold stableBucketSort
  have hflat :
      ((List.finRange σ).flatMap fun c => (List.ofFn A).filter fun x => decide (key x = c)) =
      ((List.finRange σ).flatMap fun c =>
        (List.ofFn (radixSortStep key initOut A)).extract
          (Nat.count (fun k => keyAt key A k < c.val) n)
          (Nat.count (fun k => keyAt key A k < c.val + 1) n)) := by
    congr 1
    funext c
    exact filter_ofFn_eq_ofFn_slice key initOut A c
  rw [hflat]
  rw [flatMap_extract_prefix _ (fun b => Nat.count (fun k => keyAt key A k < b) n)
    (by simp) (fun k => by rw [count_lt_succ]; omega)]
  have hall : Nat.count (fun k => keyAt key A k < σ) n = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range n).filter (fun k => keyAt key A k < σ) = Finset.range n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hk
      simp [keyAt, hk]
    rw [hfilt, Finset.card_range]
  rw [hall, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (by simp)]

/-- A single stable bucket sort preserves every bucket's subsequence (stability). -/
theorem stableBucketSort_filter_eq (key : α → Fin σ) (xs : List α) (c : Fin σ) :
    (stableBucketSort key xs).filter (fun x => decide (key x = c)) =
      xs.filter (fun x => decide (key x = c)) := by
  unfold stableBucketSort
  rw [List.filter_flatMap]
  have hsingle : ∀ d : Fin σ,
      (xs.filter fun x => decide (key x = d)).filter (fun x => decide (key x = c)) =
        if d = c then xs.filter fun x => decide (key x = c) else [] := by
    intro d
    by_cases hdc : d = c
    · subst hdc
      simp [List.filter_filter]
    · simp only [hdc, ↓reduceIte, List.filter_eq_nil_iff]
      intro x hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      simp [hx.2, hdc]
  simp_rw [hsingle]
  have hflat : ∀ (l : List (Fin σ)), l.Nodup → c ∈ l →
      (l.flatMap fun d => if d = c then xs.filter (fun x => decide (key x = c)) else []) =
        xs.filter (fun x => decide (key x = c)) := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons]
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte]
          have htail :
              (t.flatMap fun d =>
                if d = a then xs.filter (fun x => decide (key x = a)) else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro d hd
            have hne : d ≠ a := fun hda => hnd.1 (hda ▸ hd)
            simp [hne]
          rw [htail, List.append_nil]
        · simp only [hac, ↓reduceIte, List.nil_append]
          exact ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm hac) hmem)
  exact hflat (List.finRange σ) (List.nodup_finRange σ) (List.mem_finRange c)

/-- A single stable bucket sort is a permutation of its input list. -/
theorem stableBucketSort_perm (key : α → Fin σ) (xs : List α) :
    (stableBucketSort key xs).Perm xs := by
  induction xs with
  | nil =>
      unfold stableBucketSort
      simp
  | cons x xs ih =>
      unfold stableBucketSort
      have hflat :
          ((List.finRange σ).flatMap fun c =>
            (x :: xs).filter fun y => decide (key y = c)).Perm
          (x :: ((List.finRange σ).flatMap fun c =>
            xs.filter fun y => decide (key y = c))) := by
        have hstep : ∀ (l : List (Fin σ)), l.Nodup → key x ∈ l →
            (l.flatMap fun c => (x :: xs).filter fun y => decide (key y = c)).Perm
              (x :: (l.flatMap fun c => xs.filter fun y => decide (key y = c))) := by
          intro l hnd hmem
          induction l with
          | nil => cases hmem
          | cons a t ih_l =>
              rw [List.nodup_cons] at hnd
              rw [List.flatMap_cons, List.flatMap_cons, List.filter_cons]
              by_cases hax : key x = a
              · simp only [hax, decide_true, ↓reduceIte]
                have htail :
                    (t.flatMap fun c => (x :: xs).filter fun y => decide (key y = c)) =
                    (t.flatMap fun c => xs.filter fun y => decide (key y = c)) := by
                  apply List.flatMap_congr
                  intro c hc
                  have hne : key x ≠ c := fun h => hnd.1 (hax ▸ h ▸ hc)
                  simp [hne]
                rw [htail]
                exact List.Perm.refl _
              · simp only [hax, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hmem' : key x ∈ t := List.mem_of_ne_of_mem hax hmem
                have hrec := ih_l hnd.2 hmem'
                exact (List.Perm.append_left _ hrec).trans List.perm_middle
        exact hstep (List.finRange σ) (List.nodup_finRange σ) (List.mem_finRange (key x))
      exact hflat.trans (List.Perm.cons x ih)

/-- A single stable bucket sort is sorted by `key` and preserves any existing `Pairwise r`
relation among elements with equal keys. -/
theorem stableBucketSort_pairwise (key : α → Fin σ) {r : α → α → Prop} {xs : List α}
    (hr : xs.Pairwise r) :
    (stableBucketSort key xs).Pairwise
      (fun x y => key x < key y ∨ (key x = key y ∧ r x y)) := by
  unfold stableBucketSort
  have hgen : ∀ (l : List (Fin σ)), l.Pairwise (· < ·) →
      (l.flatMap fun c => xs.filter fun x => decide (key x = c)).Pairwise
        (fun x y => key x < key y ∨ (key x = key y ∧ r x y)) := by
    intro l hl
    induction l with
    | nil => simp
    | cons c t ih =>
        rw [List.pairwise_cons] at hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hl.2, ?_⟩
        · exact (hr.filter _).imp_of_mem fun {x y} hx hy hxy => by
            simp only [List.mem_filter, decide_eq_true_eq] at hx hy
            exact Or.inr ⟨hx.2.trans hy.2.symm, hxy⟩
        · intro x hx y hy
          simp only [List.mem_filter, decide_eq_true_eq] at hx
          simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hy
          rcases hy with ⟨d, hd, _, hkd⟩
          exact Or.inl (hx.2.symm ▸ hkd.symm ▸ hl.1 d hd)
  exact hgen (List.finRange σ) (List.pairwise_lt_finRange σ)

/-- Stability of `stableBucketSort`: filtering by any predicate depending only on `key` or
refining equality of `key` preserves the relative order of matching elements. -/
theorem stableBucketSort_filter_refining (key : α → Fin σ) (p : α → Bool)
    (hp : ∃ c : Fin σ, ∀ x, p x = true → key x = c) (xs : List α) :
    (stableBucketSort key xs).filter p = xs.filter p := by
  rcases hp with ⟨c, hpc⟩
  have hEq : ∀ l : List α,
      l.filter p = (l.filter fun x => decide (key x = c)).filter p := by
    intro l
    rw [List.filter_filter]
    congr 1
    funext x
    cases hpx : p x
    · simp
    · simp [hpc x hpx]
  rw [hEq (stableBucketSort key xs), stableBucketSort_filter_eq, ← hEq xs]

end SingleRound

section MultiRound

variable {α : Type*} {nt σ : ℕ}

/-- Suffix-restricted lexicographic `≤` on key positions `t ≥ k`: `x` and `y` agree on all
positions `t ≥ k` or have `key x t < key y t` at the first position `t ≥ k` where they differ. -/
def suffixLexLe (key : α → Fin nt → Fin σ) (k : ℕ) (x y : α) : Prop :=
  (∀ t : Fin nt, k ≤ t.val → key x t = key y t) ∨
    ∃ t : Fin nt, k ≤ t.val ∧
      (∀ s : Fin nt, k ≤ s.val → s < t → key x s = key y s) ∧
      key x t < key y t

/-- `suffixLexLe` at `k = 0` coincides with Mathlib's canonical `Lex` order on `Fin nt → Fin σ`. -/
theorem suffixLexLe_zero_iff (key : α → Fin nt → Fin σ) (x y : α) :
    suffixLexLe key 0 x y ↔ toLex (key x) ≤ toLex (key y) := by
  constructor
  · rintro (heq | ⟨t, _, hprev, hlt⟩)
    · have hfun : key x = key y := funext fun t => heq t (Nat.zero_le _)
      simp [hfun]
    · right
      exact ⟨t, fun s hs => hprev s (Nat.zero_le _) hs, hlt⟩
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · left
      intro t _
      have hfun : key x = key y := congrArg ofLex heq
      exact congrFun hfun t
    · right
      rcases hlt with ⟨t, hprev, ht⟩
      exact ⟨t, Nat.zero_le _, fun s _ hs => hprev s hs, ht⟩

/-- Auxiliary recursion for LSD radix sort processing key positions `nt - 1` down to `k`. -/
def lsdRadixSortFrom (key : α → Fin nt → Fin σ) : ℕ → List α → List α
  | 0, xs => xs
  | d + 1, xs =>
      if h : nt - (d + 1) < nt then
        stableBucketSort (fun x => key x ⟨nt - (d + 1), h⟩) (lsdRadixSortFrom key d xs)
      else
        lsdRadixSortFrom key d xs

/-- Multi-round LSD radix sort sorting `xs` by key positions `nt - 1, nt - 2, ..., 0`
(Section 1, `main.tex:78-89`). -/
def lsdRadixSort (key : α → Fin nt → Fin σ) (xs : List α) : List α :=
  lsdRadixSortFrom key nt xs

/-- Zero rounds of LSD radix sort leave the list unchanged. -/
@[simp]
theorem lsdRadixSortFrom_zero (key : α → Fin nt → Fin σ) (xs : List α) :
    lsdRadixSortFrom key 0 xs = xs := by rfl

/-- Step equation for `lsdRadixSortFrom`. -/
theorem lsdRadixSortFrom_succ (key : α → Fin nt → Fin σ) (d : ℕ) (xs : List α) :
    lsdRadixSortFrom key (d + 1) xs =
      if h : nt - (d + 1) < nt then
        stableBucketSort (fun x => key x ⟨nt - (d + 1), h⟩) (lsdRadixSortFrom key d xs)
      else
        lsdRadixSortFrom key d xs := by rfl

/-- `lsdRadixSort` runs `nt` passes of `lsdRadixSortFrom`. -/
theorem lsdRadixSort_eq_from (key : α → Fin nt → Fin σ) (xs : List α) :
    lsdRadixSort key xs = lsdRadixSortFrom key nt xs := by rfl

/-- `lsdRadixSortFrom` preserves the multiset of elements. -/
theorem lsdRadixSortFrom_perm (key : α → Fin nt → Fin σ) (d : ℕ) (xs : List α) :
    (lsdRadixSortFrom key d xs).Perm xs := by
  induction d with
  | zero => exact List.Perm.refl _
  | succ d ih =>
      simp only [lsdRadixSortFrom]
      split_ifs
      · exact (stableBucketSort_perm _ _).trans ih
      · exact ih

/-- `lsdRadixSort` produces a permutation of the input list. -/
theorem lsdRadixSort_perm (key : α → Fin nt → Fin σ) (xs : List α) :
    (lsdRadixSort key xs).Perm xs :=
  lsdRadixSortFrom_perm key nt xs

/-- After sorting key positions `nt - 1` down to `nt - d`, the list is lexicographically sorted
on all key positions `≥ nt - d`. -/
theorem lsdRadixSortFrom_pairwise (key : α → Fin nt → Fin σ) (d : ℕ) (hd : d ≤ nt)
    (xs : List α) :
    (lsdRadixSortFrom key d xs).Pairwise (suffixLexLe key (nt - d)) := by
  induction d with
  | zero =>
      simp only [lsdRadixSortFrom, Nat.sub_zero]
      exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => Or.inl fun t ht => absurd ht (by omega)
  | succ d ih =>
      have hd' : d ≤ nt := Nat.le_of_succ_le hd
      have hlt : nt - (d + 1) < nt := by omega
      simp only [lsdRadixSortFrom, hlt, ↓reduceDIte]
      have hpw := stableBucketSort_pairwise (fun x => key x ⟨nt - (d + 1), hlt⟩) (ih hd')
      refine hpw.imp fun {x y} hxy => ?_
      rcases hxy with hkeyLt | ⟨hkeyEq, hrem⟩
      · right
        refine ⟨⟨nt - (d + 1), hlt⟩, le_refl _, fun s hs hst => ?_, hkeyLt⟩
        exact absurd hst (by simp [Fin.lt_def]; omega)
      · rcases hrem with hAllEq | ⟨t, ht, hprev, htLt⟩
        · left
          intro s hs
          by_cases hse : s.val = nt - (d + 1)
          · have hfin : s = ⟨nt - (d + 1), hlt⟩ := Fin.ext hse
            rw [hfin]
            exact hkeyEq
          · exact hAllEq s (by omega)
        · right
          refine ⟨t, by omega, fun s hs hst => ?_, htLt⟩
          by_cases hse : s.val = nt - (d + 1)
          · have hfin : s = ⟨nt - (d + 1), hlt⟩ := Fin.ext hse
            rw [hfin]
            exact hkeyEq
          · exact hprev s (by omega) hst

/-- `lsdRadixSort` sorts the input list into lexicographic order of `key`. -/
theorem lsdRadixSort_sorted (key : α → Fin nt → Fin σ) (xs : List α) :
    (lsdRadixSort key xs).Pairwise (fun x y => toLex (key x) ≤ toLex (key y)) := by
  have h := lsdRadixSortFrom_pairwise key nt (le_refl nt) xs
  rw [Nat.sub_self] at h
  exact h.imp fun {x y} hxy => (suffixLexLe_zero_iff key x y).mp hxy

/-- `lsdRadixSort` is stable: elements sharing any full key tuple `c` retain their exact original
relative order. -/
theorem lsdRadixSort_stable (key : α → Fin nt → Fin σ) (xs : List α) (c : Fin nt → Fin σ) :
    (lsdRadixSort key xs).filter (fun x => decide (key x = c)) =
      xs.filter (fun x => decide (key x = c)) := by
  have hfrom : ∀ d, (lsdRadixSortFrom key d xs).filter (fun x => decide (key x = c)) =
      xs.filter (fun x => decide (key x = c)) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        simp only [lsdRadixSortFrom]
        split_ifs with hlt
        · rw [stableBucketSort_filter_refining (fun x => key x ⟨nt - (d + 1), hlt⟩)
            (fun x => decide (key x = c))
            ⟨c ⟨nt - (d + 1), hlt⟩, fun x hx => by
              rw [decide_eq_true_eq] at hx
              exact congrFun hx _⟩]
          exact ih
        · exact ih
  exact hfrom nt

end MultiRound

end Papers.arxiv_2607_05302
