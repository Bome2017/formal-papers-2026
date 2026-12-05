module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Groot Koerkamp, "QuadRank: Engineering a
   High Throughput Rank", arXiv:2602.04103, https://arxiv.org/abs/2602.04103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Decode
public import Papers.arxiv_2602_04103.Defs
public import Papers.arxiv_2602_04103.QuadRank

import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Appendix C: QuadFm — Count-Only FM-Index on QuadRank & Swap-Pop Batching

Formalization of Appendix C (`\label{fm-index}`, `main.tex:1025-1047`) of R. Groot Koerkamp,
*"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`), bridged directly to
upstream `CslibFrontier.Algorithms.Lean.BurrowsWheeler.{Basic,Decode}`:

- `cumCount` and `QuadFm`: count-only FM-index over a 4-symbol (`Fin 4`) BWT backed by
  `QuadRank16`, with direct bridges to `BurrowsWheeler.lfMap` (`QuadFm.lfStep_eq_lfMap`) and
  `BurrowsWheeler.rankTable` (`QuadRank16.rank1_eq_rankTable`).
- `fmStep`, `fmSearch`, and `QuadFm.search`: backward-search BWT interval computation proved
  exact against `BurrowsWheeler.bwtMatrix`: for any non-empty 4-symbol text `w` and pattern `pat`
  of length `≤ w.length`, a row of `bwtMatrix w` starts with `pat` iff its index lies in the
  interval `[lo, hi)` returned by `fmSearch` (and by `QuadFm.search` when `w.length < 2^45`), so
  `hi - lo` counts the exact matching BWT rows (`fmSearch_interval_spec`,
  `QuadFm.search_count_eq_bwtMatrix_filter`).
- `swapPop`: O(1) swap-pop removal from the active-query array in `query_batch`
  (`main.tex:1039-1046`), proved permutation-equivalent to `List.eraseIdx`
  (`swapPop_perm_eraseIdx`).
-/

public section

namespace Papers.arxiv_2602_04103

open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Cumulative Character Counts & FM-Index LF-Step Bounds -/

/-- Cumulative character count `C(c) = |{i : L[i] < c}|` for a BWT string `L` over `Fin 4`. -/
def cumCount (L : List (Fin 4)) (c : Fin 4) : ℕ :=
  L.countP (· < c)

/-- `cumCount L c + textRank L q c ≤ L.length` for every `q : ℕ`. -/
theorem cumCount_add_textRank_le (L : List (Fin 4)) (q : ℕ) (c : Fin 4) :
    cumCount L c + textRank L q c ≤ L.length := by
  unfold cumCount
  rw [textRank_eq_count_take]
  have h2 : L.countP (· < c) + L.count c = L.countP (· ≤ c) := by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.count_cons, beq_iff_eq]
      by_cases hlt : a < c
      · have hne : a ≠ c := ne_of_lt hlt
        have hle : a ≤ c := le_of_lt hlt
        simp [hlt, hne, hle]
        omega
      · by_cases heq : a = c
        · subst heq
          simp
          omega
        · have hnotle : ¬ a ≤ c := fun h ↦ hlt (lt_of_le_of_ne h heq)
          simp [hlt, heq, hnotle]
          omega
  have h1 : (L.take q).count c ≤ L.count c :=
    List.Sublist.count_le c (List.take_sublist q L)
  have h3 : L.countP (· ≤ c) ≤ L.length := List.countP_le_length
  omega

/-- Strict rank threshold lemmas for an occurrence `L[r]? = some c`:
`q ≤ r ↔ textRank L q c ≤ textRank L r c`. -/
theorem le_iff_textRank_le_of_getElem? {α : Type*} [DecidableEq α] {L : List α} {r : ℕ} {c : α}
    (hr : L[r]? = some c) {q : ℕ} (hq : q ≤ L.length) :
    q ≤ r ↔ textRank L q c ≤ textRank L r c := by
  have hrlt : r < L.length := by
    by_contra h
    have hge : L.length ≤ r := Nat.le_of_not_lt h
    rw [List.getElem?_eq_none hge] at hr
    cases hr
  have hget : L[r] = c := by
    rw [List.getElem?_eq_getElem hrlt] at hr
    exact Option.some.inj hr
  constructor
  · intro hqr
    rw [textRank_eq_sum L hq c, textRank_eq_sum L (Nat.le_of_lt hrlt) c]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hqr)
  · intro hle
    by_contra hnot
    have hr1 : r + 1 ≤ q := by omega
    have hsucc : textRank L (r + 1) c = textRank L r c + 1 := by
      rw [textRank_eq_sum L (Nat.le_trans hr1 hq) c, textRank_eq_sum L (Nat.le_of_lt hrlt) c,
        Finset.sum_range_succ, hr]
      simp
    have hmono : textRank L (r + 1) c ≤ textRank L q c := by
      rw [textRank_eq_sum L (Nat.le_trans hr1 hq) c, textRank_eq_sum L hq c]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hr1)
    omega

/-- Strict upper rank threshold for an occurrence `L[r]? = some c`:
`r < q ↔ textRank L r c < textRank L q c`. -/
theorem lt_iff_textRank_lt_of_getElem? {α : Type*} [DecidableEq α] {L : List α} {r : ℕ} {c : α}
    (hr : L[r]? = some c) {q : ℕ} (hq : q ≤ L.length) :
    r < q ↔ textRank L r c < textRank L q c := by
  have h := le_iff_textRank_le_of_getElem? hr hq
  omega

/-! ## Abstract FM-Index Backward Search & BWT Interval Correctness -/

/-- One backward-search step on interval `(lo, hi)` for symbol `c`. -/
def fmStep (L : List (Fin 4)) (c : Fin 4) (iv : ℕ × ℕ) : ℕ × ℕ :=
  (cumCount L c + textRank L iv.1 c, cumCount L c + textRank L iv.2 c)

/-- Abstract FM-index backward search for pattern `pat` starting from initial interval `iv`. -/
def fmSearch (L : List (Fin 4)) : List (Fin 4) → ℕ × ℕ → ℕ × ℕ
  | [], iv => iv
  | c :: rest, iv => fmStep L c (fmSearch L rest iv)

/-- Helper: in a sorted list `F` of `Fin 4`, `F[k]? = some c` iff
`F.countP (· < c) ≤ k < F.countP (· < c) + F.count c`. -/
private theorem getElem?_eq_some_iff_of_pairwise_le {F : List (Fin 4)}
    (hF : F.Pairwise (· ≤ ·)) (k : ℕ) (c : Fin 4) :
    F[k]? = some c ↔ F.countP (· < c) ≤ k ∧ k < F.countP (· < c) + F.count c := by
  induction F generalizing k with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hF
    rcases hF with ⟨ha_le, ht_pair⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.countP_cons, List.count_cons,
        beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro hac
        subst hac
        have hnone : t.countP (· < a) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          simp [not_lt_of_ge (ha_le x hx)]
        simp [hnone]
      · rintro ⟨h1, h2⟩
        by_cases hlt : a < c
        · simp [hlt] at h1
        · by_cases heq : a = c
          · exact heq
          · have hgt : c < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hcnt0 : t.count c = 0 := by
              rw [List.count_eq_zero]
              intro hmem
              exact absurd (ha_le c hmem) (not_le_of_gt hgt)
            have hlt0 : t.countP (· < c) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp [not_lt_of_ge (le_trans (le_of_lt hgt) (ha_le x hx))]
            simp [hlt, heq, hcnt0, hlt0] at h2
    | succ k' =>
      simp only [List.getElem?_cons_succ, List.countP_cons, List.count_cons, beq_iff_eq]
      rw [ih ht_pair k']
      by_cases hlt : a < c
      · have hne : a ≠ c := ne_of_lt hlt
        simp only [hlt, decide_true, hne, ↓reduceIte]
        omega
      · by_cases heq : a = c
        · subst heq
          have hnone : t.countP (· < a) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            simp [not_lt_of_ge (ha_le x hx)]
          simp [hnone]
        · have hgt : c < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hcnt0 : t.count c = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            exact absurd (ha_le c hmem) (not_le_of_gt hgt)
          have hlt0 : t.countP (· < c) = 0 := by
            rw [List.countP_eq_zero]
            intro x hx
            simp [not_lt_of_ge (le_trans (le_of_lt hgt) (ha_le x hx))]
          simp [hlt, heq, hcnt0, hlt0]

/-- Helper: prefix characterization under `List.rotate 1`. -/
private theorem cons_prefix_iff_head_and_rotate {α : Type*} {row rest : List α} {c : α}
    (hlen : rest.length + 1 ≤ row.length) :
    c :: rest <+: row ↔ row.head? = some c ∧ rest <+: row.rotate 1 := by
  cases row with
  | nil => simp at hlen
  | cons a tail =>
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    simp only [List.cons_prefix_cons, List.head?_cons, Option.some.injEq, List.rotate_cons_succ,
      List.rotate_zero]
    constructor
    · rintro ⟨rfl, hpre⟩
      exact ⟨rfl, hpre.trans (List.prefix_append tail [c])⟩
    · rintro ⟨rfl, hpre⟩
      refine ⟨rfl, ?_⟩
      rcases hpre with ⟨s, hs⟩
      have htake := congrArg (List.take tail.length) hs
      rw [List.take_append, List.take_of_length_le hlen, List.take_left] at htake
      exact ⟨s.take (tail.length - rest.length), htake⟩

/-- Helper: every `r' < (bwtMatrix w).length` has a preimage `r < (bwtMatrix w).length` under
`lfMap (bwtLast w)`. -/
private theorem exists_lfMap_eq (w : List (Fin 4)) {r' : ℕ} (hr' : r' < (bwtMatrix w).length) :
    ∃ r < (bwtMatrix w).length, lfMap (bwtLast w) r = r' := by
  have hmem : r' ∈ (List.range (bwtMatrix w).length).map (lfMap (bwtLast w)) :=
    (map_lfMap_range_perm w).mem_iff.mpr (List.mem_range.mpr hr')
  rcases List.mem_map.mp hmem with ⟨r, hr, heq⟩
  exact ⟨r, List.mem_range.mp hr, heq⟩

/-- Fundamental FM-index backward-search theorem on `BurrowsWheeler.bwtMatrix`:
for any non-empty 4-symbol text `w : List (Fin 4)` and any pattern `pat` with
`pat.length ≤ w.length`, let `(lo, hi) = fmSearch (bwtLast w) pat (0, w.length)`. Then:
1. `lo ≤ hi ∧ hi ≤ w.length`;
2. for every row `r < w.length`, `lo ≤ r ∧ r < hi ↔ pat <+: (bwtMatrix w)[r]`;
3. `hi - lo = ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length`. -/
theorem fmSearch_interval_spec (w : List (Fin 4)) (hw : w ≠ []) (pat : List (Fin 4))
    (hpat : pat.length ≤ w.length) :
    let iv := fmSearch (bwtLast w) pat (0, w.length)
    iv.1 ≤ iv.2 ∧ iv.2 ≤ w.length ∧
      (∀ (r : ℕ) (hr : r < (bwtMatrix w).length),
        (iv.1 ≤ r ∧ r < iv.2) ↔ pat <+: (bwtMatrix w)[r]'hr) ∧
      iv.2 - iv.1 = ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length := by
  have hMlen : (bwtMatrix w).length = w.length := length_bwtMatrix hw
  have hLlen : (bwtLast w).length = w.length := length_bwtLast w
  have hmain :
      ∀ p : List (Fin 4), p.length ≤ w.length →
        let iv := fmSearch (bwtLast w) p (0, w.length)
        iv.1 ≤ iv.2 ∧ iv.2 ≤ w.length ∧
          (∀ (r : ℕ) (hr : r < (bwtMatrix w).length),
            (iv.1 ≤ r ∧ r < iv.2) ↔ p <+: (bwtMatrix w)[r]'hr) := by
    intro p
    induction p with
    | nil =>
      intro _
      refine ⟨Nat.zero_le _, le_refl _, fun r hr ↦ ?_⟩
      exact ⟨fun _ ↦ List.nil_prefix, fun _ ↦ ⟨Nat.zero_le r, hMlen ▸ hr⟩⟩
    | cons c rest ih =>
      intro hlen
      have hrest_le : rest.length ≤ w.length := by simp at hlen; omega
      rcases ih hrest_le with ⟨hlo_hi, hhi_le, hspec⟩
      set iv := fmSearch (bwtLast w) rest (0, w.length)
      change (cumCount (bwtLast w) c + textRank (bwtLast w) iv.1 c) ≤
          (cumCount (bwtLast w) c + textRank (bwtLast w) iv.2 c) ∧
        (cumCount (bwtLast w) c + textRank (bwtLast w) iv.2 c) ≤ w.length ∧
        ∀ (r' : ℕ) (hr' : r' < (bwtMatrix w).length),
          (cumCount (bwtLast w) c + textRank (bwtLast w) iv.1 c ≤ r' ∧
            r' < cumCount (bwtLast w) c + textRank (bwtLast w) iv.2 c) ↔
          c :: rest <+: (bwtMatrix w)[r']'hr'
      have hmono : textRank (bwtLast w) iv.1 c ≤ textRank (bwtLast w) iv.2 c := by
        rw [textRank_eq_sum (bwtLast w) (by omega) c, textRank_eq_sum (bwtLast w) (by omega) c]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hlo_hi)
      refine ⟨Nat.add_le_add_left hmono _,
        (cumCount_add_textRank_le (bwtLast w) iv.2 c).trans (le_of_eq hLlen), ?_⟩
      intro r' hr'
      rcases exists_lfMap_eq w hr' with ⟨r, hr, hlf⟩
      have hrow_len : ((bwtMatrix w)[r']'hr').length = w.length :=
        length_of_mem_bwtMatrix (List.getElem_mem hr')
      have hrot : ((bwtMatrix w)[r']'hr').rotate 1 = (bwtMatrix w)[r]'hr := by
        subst hlf
        exact rotate_one_getElem_bwtMatrix_lfMap w hr
      have hhead : ((bwtMatrix w)[r']'hr').head? = (bwtFirst w)[r']? := by
        rw [getElem?_bwtFirst, List.getElem?_eq_getElem hr']
        rfl
      have hfirst_last : (bwtFirst w)[r']? = (bwtLast w)[r]? := by
        subst hlf
        exact getElem?_bwtFirst_lfMap w r
      have hpermFL : List.Perm (bwtFirst w) (bwtLast w) :=
        (bwtFirst_perm w).trans (bwtLast_perm w).symm
      have hcntP : (bwtFirst w).countP (· < c) = cumCount (bwtLast w) c := by
        unfold cumCount
        exact hpermFL.countP_eq (fun x ↦ decide (x < c))
      have hcntC : (bwtFirst w).count c = (bwtLast w).count c := hpermFL.count_eq c
      rw [cons_prefix_iff_head_and_rotate (by simpa [hrow_len] using hlen), hhead, hrot,
        ← hspec r hr]
      constructor
      · rintro ⟨hge, hlt⟩
        have hcnt_le : textRank (bwtLast w) iv.2 c ≤ (bwtLast w).count c := by
          rw [textRank_eq_count_take]
          exact List.Sublist.count_le c (List.take_sublist iv.2 (bwtLast w))
        have hfirst_c : (bwtFirst w)[r']? = some c := by
          rw [getElem?_eq_some_iff_of_pairwise_le (pairwise_bwtFirst w) r' c, hcntP, hcntC]
          omega
        have hlast_c : (bwtLast w)[r]? = some c := hfirst_last.symm.trans hfirst_c
        have hlf_val : r' = cumCount (bwtLast w) c + textRank (bwtLast w) r c := by
          rw [← hlf, lfMap, hlast_c, textRank_eq_count_take]
          rfl
        refine ⟨hfirst_c, ?_, ?_⟩
        · exact (le_iff_textRank_le_of_getElem? hlast_c (by omega)).mpr (by omega)
        · exact (lt_iff_textRank_lt_of_getElem? hlast_c (by omega)).mpr (by omega)
      · rintro ⟨hfirst_c, hlo_r, hr_hi⟩
        have hlast_c : (bwtLast w)[r]? = some c := hfirst_last.symm.trans hfirst_c
        have hlf_val : r' = cumCount (bwtLast w) c + textRank (bwtLast w) r c := by
          rw [← hlf, lfMap, hlast_c, textRank_eq_count_take]
          rfl
        have h1 := (le_iff_textRank_le_of_getElem? hlast_c (by omega)).mp hlo_r
        have h2 := (lt_iff_textRank_lt_of_getElem? hlast_c (by omega)).mp hr_hi
        omega
  rcases hmain pat hpat with ⟨hlo_hi, hhi_le, hspec⟩
  refine ⟨hlo_hi, hhi_le, hspec, ?_⟩
  set iv := fmSearch (bwtLast w) pat (0, w.length)
  have hfilt :
      ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length =
        ∑ r ∈ Finset.range (bwtMatrix w).length,
          if h : r < (bwtMatrix w).length then
            if pat <+: (bwtMatrix w)[r]'h then 1 else 0
          else 0 := by
    have hgen : ∀ (L : List (List (Fin 4))),
        (L.filter (fun row ↦ decide (pat <+: row))).length =
          ∑ r ∈ Finset.range L.length,
            if h : r < L.length then if pat <+: L[r]'h then 1 else 0 else 0 := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons, Finset.sum_range_succ', Nat.zero_lt_succ,
          ↓reduceDIte, List.getElem_cons_zero, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
        rw [← ih]
        by_cases hpa : pat <+: a <;> simp [hpa]
    exact hgen (bwtMatrix w)
  rw [hfilt]
  have hsum :
      (∑ r ∈ Finset.range (bwtMatrix w).length,
        if h : r < (bwtMatrix w).length then
          if pat <+: (bwtMatrix w)[r]'h then 1 else 0
        else 0) =
      ∑ r ∈ Finset.range (bwtMatrix w).length,
        if iv.1 ≤ r ∧ r < iv.2 then 1 else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < (bwtMatrix w).length := Finset.mem_range.mp hr
    simp only [hr', ↓reduceDIte]
    by_cases h : iv.1 ≤ r ∧ r < iv.2
    · have hp : pat <+: (bwtMatrix w)[r]'hr' := (hspec r hr').mp h
      simp [h, hp]
    · have hnp : ¬ pat <+: (bwtMatrix w)[r]'hr' := fun hp ↦ h ((hspec r hr').mpr hp)
      simp [h, hnp]
  rw [hsum, ← Finset.sum_filter]
  have hset :
      (Finset.range (bwtMatrix w).length).filter (fun r ↦ iv.1 ≤ r ∧ r < iv.2) =
        Finset.Ico iv.1 iv.2 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset]
  simp

/-! ## QuadFm Data Structure Backed by `QuadRank16` (`main.tex:1025-1047`) -/

/-- Count-only FM-index over a 4-symbol (`Fin 4`) BWT string of length `n`, backed by
`QuadRank16` and storing the cumulative symbol counts `C(c)` and sentinel position
(`main.tex:1027-1038`). -/
@[ext]
structure QuadFm (n : ℕ) where
  /-- `QuadRank16` rank structure over the BWT string. -/
  rank : QuadRank16 n
  /-- Cumulative character count array `C(c) = |{i : L[i] < c}|`. -/
  cumCounts : Fin 4 → ℕ
  /-- Position of the sentinel character in the BWT (`main.tex:1036-1037`). -/
  sentinelPos : ℕ

/-- Build `QuadFm` from a BWT string `L : Fin n → Fin 4` and sentinel index `sentinelPos`. -/
def QuadFm.build {n : ℕ} (L : Fin n → Fin 4) (sentinelPos : ℕ) : QuadFm n where
  rank := QuadRank16.build L
  cumCounts c := cumCount (List.ofFn L) c
  sentinelPos := sentinelPos

/-- Single LF-mapping step `C(c) + rank(q, c)` evaluated using `QuadRank16.rank1`. -/
def QuadFm.lfStep {n : ℕ} (fm : QuadFm n) (q : ℕ) (hq : q ≤ n) (c : Fin 4) : ℕ :=
  fm.cumCounts c + fm.rank.rank1 q hq c

/-- Direct bridge from `QuadRank16.rank1` to upstream `BurrowsWheeler.rankTable`:
for `n < 2^45` and `r < n`, `(QuadRank16.build L).rank1 r _ (L ⟨r, hr⟩)` equals entry `r` of
`BurrowsWheeler.rankTable (List.ofFn L)`. -/
theorem QuadRank16.rank1_eq_rankTable {n : ℕ} (hn : n < 2 ^ 45) (L : Fin n → Fin 4)
    {r : ℕ} (hr : r < n) :
    (QuadRank16.build L).rank1 r (Nat.le_of_lt hr) (L ⟨r, hr⟩) =
      (rankTable (List.ofFn L))[r]'(by rw [length_rankTable, List.length_ofFn]; exact hr) := by
  have hr' : r < (List.ofFn L).length := by simpa using hr
  rw [QuadRank16.rank1_eq_textRank hn L r (Nat.le_of_lt hr) (L ⟨r, hr⟩),
    getElem_rankTable (List.ofFn L) hr', List.getElem_ofFn hr', textRank_eq_count_take]

/-- Direct bridge from `QuadFm.lfStep` to upstream `BurrowsWheeler.lfMap`:
for `n < 2^45` and `r < n`, `(QuadFm.build L s).lfStep r _ (L ⟨r, hr⟩)` equals
`BurrowsWheeler.lfMap (List.ofFn L) r`. -/
theorem QuadFm.lfStep_eq_lfMap {n : ℕ} (hn : n < 2 ^ 45) (L : Fin n → Fin 4) (s : ℕ)
    {r : ℕ} (hr : r < n) :
    (QuadFm.build L s).lfStep r (Nat.le_of_lt hr) (L ⟨r, hr⟩) =
      lfMap (List.ofFn L) r := by
  unfold QuadFm.lfStep QuadFm.build
  dsimp only
  rw [QuadRank16.rank1_eq_textRank hn L r (Nat.le_of_lt hr) (L ⟨r, hr⟩), textRank_eq_count_take]
  have hr' : r < (List.ofFn L).length := by simpa using hr
  rw [lfMap, List.getElem?_eq_getElem hr', List.getElem_ofFn hr']
  rfl

/-- Backward-search step on a bounded BWT interval `iv = (lo, hi)` (`lo ≤ n`, `hi ≤ n`)
using `QuadFm.lfStep`. -/
def QuadFm.stepInterval {n : ℕ} (fm : QuadFm n) (c : Fin 4)
    (lo hi : ℕ) (hlo : lo ≤ n) (hhi : hi ≤ n) : ℕ × ℕ :=
  (fm.lfStep lo hlo c, fm.lfStep hi hhi c)

/-- Backward search on `QuadFm` for a pattern `pat : List (Fin 4)` (using safe `min _ n` clamping
for total recursion, proved in-bounds on every built `QuadFm`). -/
def QuadFm.search {n : ℕ} (fm : QuadFm n) : List (Fin 4) → ℕ × ℕ → ℕ × ℕ
  | [], iv => iv
  | c :: rest, iv =>
    let prev := fm.search rest iv
    (fm.lfStep (min prev.1 n) (Nat.min_le_right _ _) c,
     fm.lfStep (min prev.2 n) (Nat.min_le_right _ _) c)

/-- Exact equivalence between `QuadFm.search` (backed by `QuadRank16`) and abstract `fmSearch`
for any `n < 2^45`, any BWT `L : Fin n → Fin 4`, any pattern `pat`, and any initial interval
`iv` with `iv.1 ≤ n` and `iv.2 ≤ n`. -/
theorem QuadFm.search_eq_fmSearch {n : ℕ} (hn : n < 2 ^ 45) (L : Fin n → Fin 4) (s : ℕ)
    (pat : List (Fin 4)) (iv : ℕ × ℕ) (h1 : iv.1 ≤ n) (h2 : iv.2 ≤ n) :
    (QuadFm.build L s).search pat iv = fmSearch (List.ofFn L) pat iv ∧
      ((QuadFm.build L s).search pat iv).1 ≤ n ∧
      ((QuadFm.build L s).search pat iv).2 ≤ n := by
  induction pat with
  | nil => exact ⟨rfl, h1, h2⟩
  | cons c rest ih =>
    rcases ih with ⟨heq, hp1, hp2⟩
    set prev := (QuadFm.build L s).search rest iv
    have hstep :
        (QuadFm.build L s).search (c :: rest) iv =
          (cumCount (List.ofFn L) c + textRank (List.ofFn L) prev.1 c,
           cumCount (List.ofFn L) c + textRank (List.ofFn L) prev.2 c) := by
      unfold QuadFm.search QuadFm.lfStep
      dsimp only
      have hrank1 : (QuadFm.build L s).rank = QuadRank16.build L := rfl
      have hcum : (QuadFm.build L s).cumCounts c = cumCount (List.ofFn L) c := rfl
      rw [hrank1, hcum,
        QuadRank16.rank1_eq_textRank hn L _ (Nat.min_le_right _ _) c,
        QuadRank16.rank1_eq_textRank hn L _ (Nat.min_le_right _ _) c]
      change (cumCount (List.ofFn L) c + textRank (List.ofFn L) (min prev.1 n) c,
        cumCount (List.ofFn L) c + textRank (List.ofFn L) (min prev.2 n) c) = _
      rw [Nat.min_eq_left hp1, Nat.min_eq_left hp2]
    rw [hstep, fmSearch, fmStep, heq]
    have hlen : (List.ofFn L).length = n := List.length_ofFn
    refine ⟨rfl,
      (cumCount_add_textRank_le (List.ofFn L) _ c).trans (le_of_eq hlen),
      (cumCount_add_textRank_le (List.ofFn L) _ c).trans (le_of_eq hlen)⟩

/-- End-to-end QuadFm pattern-counting theorem (Appendix C, `main.tex:1025-1047`):
for any non-empty 4-symbol text `w : List (Fin 4)` of length `< 2^45` and any pattern `pat` with
`pat.length ≤ w.length`, building `QuadFm` on `bwtLast w` and executing `QuadFm.search` returns
a BWT interval `(lo, hi)` whose width `hi - lo` equals the exact number of rows in
`BurrowsWheeler.bwtMatrix w` starting with `pat`. -/
theorem QuadFm.search_count_eq_bwtMatrix_filter (w : List (Fin 4)) (hw : w ≠ [])
    (hn : w.length < 2 ^ 45) (pat : List (Fin 4)) (hpat : pat.length ≤ w.length) :
    let L : Fin (bwtLast w).length → Fin 4 := fun i ↦ (bwtLast w)[i.val]'i.isLt
    let fm := QuadFm.build L (bwtIndex w)
    let iv := fm.search pat (0, w.length)
    iv.2 - iv.1 = ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length := by
  intro L fm iv
  have hLlen : (bwtLast w).length = w.length := length_bwtLast w
  have hofFn : List.ofFn L = bwtLast w := by
    apply List.ext_getElem
    · simp [L]
    · intro i hi1 hi2
      simp [L]
  have hsearch := (QuadFm.search_eq_fmSearch (by simpa [hLlen] using hn) L (bwtIndex w) pat
    (0, w.length) (Nat.zero_le _) (le_of_eq hLlen.symm)).1
  have hspec := (fmSearch_interval_spec w hw pat hpat).2.2.2
  dsimp only [iv, fm]
  rw [hsearch, hofFn]
  exact hspec

/-! ## Swap-Pop Active-Set Removal in `query_batch` (`main.tex:1039-1046`) -/

/-- `O(1)` swap-pop removal of index `i` from a list of active queries (`main.tex:1043`):
replaces element `i` with the last element and drops the last element. -/
def swapPop {α : Type*} (xs : List α) (i : ℕ) : List α :=
  if h : i + 1 < xs.length then
    (xs.set i (xs[xs.length - 1]'(by omega))).dropLast
  else
    xs.dropLast

/-- `swapPop` reduces the length of a list by `1`. -/
theorem length_swapPop {α : Type*} (xs : List α) (i : ℕ) :
    (swapPop xs i).length = xs.length - 1 := by
  unfold swapPop
  split_ifs <;> simp

/-- `swapPop` preserves the exact multiset of remaining active queries:
for `i < xs.length`, `swapPop xs i` is a permutation of `xs.eraseIdx i`. -/
theorem swapPop_perm_eraseIdx {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    List.Perm (swapPop xs i) (xs.eraseIdx i) := by
  unfold swapPop
  by_cases hlt : i + 1 < xs.length
  · simp only [hlt, ↓reduceDIte]
    have hne : xs ≠ [] := by intro h; subst h; simp at hi
    have hsplit : xs = xs.dropLast ++ [xs[xs.length - 1]'(by omega)] := by
      have hlast : xs.getLast hne = xs[xs.length - 1]'(by omega) := List.getLast_eq_getElem hne
      rw [← hlast]
      exact (List.dropLast_append_getLast hne).symm
    set last := xs[xs.length - 1]'(by omega)
    set init := xs.dropLast
    have hilen : init.length = xs.length - 1 := List.length_dropLast
    have hi_init : i < init.length := by omega
    have hset : (xs.set i last).dropLast = init.set i last := by
      conv_lhs => rw [hsplit]
      rw [List.set_append_left _ _ hi_init, List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_singleton, List.append_nil]
    have herase : xs.eraseIdx i = init.eraseIdx i ++ [last] := by
      conv_lhs => rw [hsplit]
      exact List.eraseIdx_append_of_lt_length hi_init [last]
    rw [hset, herase]
    have hset_split : init.set i last = init.take i ++ [last] ++ init.drop (i + 1) := by
      rw [List.set_eq_take_cons_drop _ hi_init]
      simp [List.append_assoc]
    have herase_split : init.eraseIdx i = init.take i ++ init.drop (i + 1) :=
      List.eraseIdx_eq_take_drop_succ init i
    rw [hset_split, herase_split]
    have hcomm : List.Perm ([last] ++ init.drop (i + 1)) (init.drop (i + 1) ++ [last]) :=
      List.perm_append_comm
    simpa [List.append_assoc] using List.Perm.append_left (init.take i) hcomm
  · simp only [hlt, ↓reduceDIte]
    have heq : i = xs.length - 1 := by omega
    subst heq
    rw [List.eraseIdx_eq_take_drop_succ, List.dropLast_eq_take]
    have hdrop : xs.drop (xs.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil]

/-! ## Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate witness verifying `QuadFm.search_count_eq_bwtMatrix_filter` on a 12-bp DNA
sequence containing occurrences of the 2-bp pattern `[1, 2]` (`CG`). -/
theorem quadFm_nonvacuity_witness :
    let w : List (Fin 4) := [0, 1, 2, 3, 1, 2, 0, 3, 2, 1, 0, 2]
    let pat : List (Fin 4) := [1, 2]
    let L : Fin (bwtLast w).length → Fin 4 := fun i ↦ (bwtLast w)[i.val]'i.isLt
    let iv := (QuadFm.build L (bwtIndex w)).search pat (0, w.length)
    iv.2 - iv.1 = ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length ∧
      0 < iv.2 - iv.1 := by
  intro w pat L iv
  have hcnt := QuadFm.search_count_eq_bwtMatrix_filter w (by decide) (by decide) pat (by decide)
  refine ⟨hcnt, ?_⟩
  rw [hcnt]
  have hget := getElem?_bwtMatrix_iterate_lfMap w (w.length - 1) (by decide)
  have hmem : w.rotate 1 ∈ bwtMatrix w := by
    have h1 : w.length - (w.length - 1) = 1 := by decide
    rw [h1] at hget
    exact List.mem_of_getElem? hget
  have hpre : pat <+: w.rotate 1 := by decide
  have hmem_f : w.rotate 1 ∈ (bwtMatrix w).filter (fun row ↦ decide (pat <+: row)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hpre⟩
  exact List.length_pos_of_mem hmem_f

end Papers.arxiv_2602_04103
