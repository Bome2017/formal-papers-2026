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
public import Mathlib.Order.WithBot
public import Papers.arxiv_2602_04103.Defs
public import Papers.arxiv_2602_04103.QuadRank

import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Appendix C: QuadFm — Count-Only Sentinel-Terminated FM-Index on QuadRank & Swap-Pop Batching

Formalization of Appendix C (`main.tex:1025-1047`) of R. Groot Koerkamp,
*"QuadRank: Engineering a High Throughput Rank"* (`arXiv:2602.04103`), bridged directly to
upstream `CslibFrontier.Algorithms.Lean.BurrowsWheeler.{Basic,Decode}`:

- `cumCount`, `fmStep`, `fmSearch`, and `fmSearch_interval_spec`: backward-search BWT interval
  computation over any linearly ordered alphabet `α`, proved exact against
  `BurrowsWheeler.bwtMatrix`.
- `sentinelWord` and `bwtDNA`: sentinel-terminated DNA text `w$` over `WithBot (Fin 4)` (where `⊥`
  is the unique `$` sentinel strictly smaller than all 4 DNA bases) and its 2-bit `Fin 4` BWT
  encoding storing dummy symbol `0` (`'A'`) at the unique sentinel position `bwtIndex (w$)`.
- `QuadFm`: count-only DNA FM-index backed by `QuadRank16` storing `cumCounts` and `sentinelPos`,
  where `QuadFm.lfStep` adjusts `rank1` around `sentinelPos` (`if c = 0 ∧ sentinelPos < q` then
  `raw - 1` else `raw`), `QuadFm.stepInterval` steps both interval endpoints, and `QuadFm.search`
  iterates `stepInterval`, bridged directly to `BurrowsWheeler.lfMap` (`QuadFm.lfStep_eq_lfMap`)
  and `BurrowsWheeler.rankTable` (`QuadRank16.rank1_eq_rankTable`).
- `QuadFm.search_count_eq_bwtMatrix_filter` and `QuadFm.search_count_eq_occurrences`: for any
  4-symbol DNA text `w` with `w.length + 1 < 2^45` and pattern `pat`, `QuadFm.search` returns the
  exact matching BWT interval of `sentinelWord w` and counts exact non-cyclic occurrences of `pat`
  in `w` (preventing cyclic wraparound via the sentinel), plus prefix-LUT composition
  (`QuadFm.search_append`).
- `swapPop`: O(1) swap-pop removal from the active-query array in `query_batch`
  (`main.tex:1039-1046`), proved permutation-equivalent to `List.eraseIdx`
  (`swapPop_perm_eraseIdx`).
-/

public section

namespace Papers.arxiv_2602_04103

open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Cumulative Character Counts & FM-Index LF-Step Bounds -/

/-- Cumulative character count `C(c) = |{i : L[i] < c}|` for a BWT string `L` over a linearly
ordered alphabet `α`. -/
def cumCount {α : Type*} [LinearOrder α] (L : List α) (c : α) : ℕ :=
  L.countP (· < c)

/-- `cumCount L c + textRank L q c ≤ L.length` for every `q : ℕ`. -/
theorem cumCount_add_textRank_le {α : Type*} [LinearOrder α] (L : List α) (q : ℕ) (c : α) :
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
def fmStep {α : Type*} [LinearOrder α] (L : List α) (c : α) (iv : ℕ × ℕ) : ℕ × ℕ :=
  (cumCount L c + textRank L iv.1 c, cumCount L c + textRank L iv.2 c)

/-- Abstract FM-index backward search for pattern `pat` starting from initial interval `iv`. -/
def fmSearch {α : Type*} [LinearOrder α] (L : List α) : List α → ℕ × ℕ → ℕ × ℕ
  | [], iv => iv
  | c :: rest, iv => fmStep L c (fmSearch L rest iv)

/-- Helper: in a sorted list `F`, `F[k]? = some c` iff
`F.countP (· < c) ≤ k < F.countP (· < c) + F.count c`. -/
private theorem getElem?_eq_some_iff_of_pairwise_le {α : Type*} [LinearOrder α] {F : List α}
    (hF : F.Pairwise (· ≤ ·)) (k : ℕ) (c : α) :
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
private theorem exists_lfMap_eq {α : Type*} [LinearOrder α] (w : List α)
    {r' : ℕ} (hr' : r' < (bwtMatrix w).length) :
    ∃ r < (bwtMatrix w).length, lfMap (bwtLast w) r = r' := by
  have hmem : r' ∈ (List.range (bwtMatrix w).length).map (lfMap (bwtLast w)) :=
    (map_lfMap_range_perm w).mem_iff.mpr (List.mem_range.mpr hr')
  rcases List.mem_map.mp hmem with ⟨r, hr, heq⟩
  exact ⟨r, List.mem_range.mp hr, heq⟩

/-- Fundamental FM-index backward-search theorem on `BurrowsWheeler.bwtMatrix`:
for any non-empty text `w : List α` and any pattern `pat` with
`pat.length ≤ w.length`, let `(lo, hi) = fmSearch (bwtLast w) pat (0, w.length)`. Then:
1. `lo ≤ hi ∧ hi ≤ w.length`;
2. for every row `r < w.length`, `lo ≤ r ∧ r < hi ↔ pat <+: (bwtMatrix w)[r]`;
3. `hi - lo = ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length`. -/
theorem fmSearch_interval_spec {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ [])
    (pat : List α) (hpat : pat.length ≤ w.length) :
    let iv := fmSearch (bwtLast w) pat (0, w.length)
    iv.1 ≤ iv.2 ∧ iv.2 ≤ w.length ∧
      (∀ (r : ℕ) (hr : r < (bwtMatrix w).length),
        (iv.1 ≤ r ∧ r < iv.2) ↔ pat <+: (bwtMatrix w)[r]'hr) ∧
      iv.2 - iv.1 = ((bwtMatrix w).filter (fun row ↦ decide (pat <+: row))).length := by
  have hMlen : (bwtMatrix w).length = w.length := length_bwtMatrix hw
  have hLlen : (bwtLast w).length = w.length := length_bwtLast w
  have hmain :
      ∀ p : List α, p.length ≤ w.length →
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
    have hgen : ∀ (L : List (List α)),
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

/-! ## Sentinel-Terminated DNA Text & 2-Bit BWT Encoding (`main.tex:1036-1037`) -/

/-- Sentinel-terminated DNA word `w$` over `WithBot (Fin 4)`, where `⊥` represents the unique
end-of-text sentinel `$` strictly smaller than every DNA symbol (`main.tex:1036-1037`). -/
def sentinelWord (w : List (Fin 4)) : List (WithBot (Fin 4)) :=
  w.map WithBot.some ++ [⊥]

/-- `sentinelWord w` is always non-empty. -/
theorem sentinelWord_ne_nil (w : List (Fin 4)) : sentinelWord w ≠ [] := by
  simp [sentinelWord]

/-- Length of `sentinelWord w` is `w.length + 1`. -/
@[simp]
theorem length_sentinelWord (w : List (Fin 4)) : (sentinelWord w).length = w.length + 1 := by
  simp [sentinelWord]

/-- The sentinel position `bwtIndex (sentinelWord w)` is strictly less than
`(bwtLast (sentinelWord w)).length`. -/
theorem bwtIndex_sentinelWord_lt (w : List (Fin 4)) :
    bwtIndex (sentinelWord w) < (bwtLast (sentinelWord w)).length := by
  rw [length_bwtLast, ← length_bwtMatrix (sentinelWord_ne_nil w)]
  exact bwtIndex_lt_length (sentinelWord w)

/-- Entry `bwtIndex (sentinelWord w)` of `bwtLast (sentinelWord w)` is the sentinel `⊥`. -/
theorem getElem?_bwtLast_bwtIndex_sentinelWord (w : List (Fin 4)) :
    (bwtLast (sentinelWord w))[bwtIndex (sentinelWord w)]? = some (⊥ : WithBot (Fin 4)) := by
  have hlt := bwtIndex_lt_length (sentinelWord w)
  rw [getElem?_bwtLast, List.getElem?_eq_getElem hlt, getElem_bwtMatrix_bwtIndex]
  simp [sentinelWord]

/-- The sentinel `⊥` occurs exactly once in `bwtLast (sentinelWord w)`. -/
theorem count_bot_bwtLast_sentinelWord (w : List (Fin 4)) :
    (bwtLast (sentinelWord w)).count (⊥ : WithBot (Fin 4)) = 1 := by
  rw [(bwtLast_perm (sentinelWord w)).count_eq ⊥, sentinelWord, List.count_append]
  have hzero : (w.map WithBot.some).count (⊥ : WithBot (Fin 4)) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
    exact WithBot.coe_ne_bot ha
  have hone : ([⊥] : List (WithBot (Fin 4))).count ⊥ = 1 := by simp
  omega

/-- Uniqueness of the sentinel slot in `bwtLast (sentinelWord w)`: for any
`i < (bwtLast (sentinelWord w)).length`, `(bwtLast (sentinelWord w))[i] = ⊥` iff
`i = bwtIndex (sentinelWord w)`. -/
theorem getElem_bwtLast_eq_bot_iff (w : List (Fin 4))
    {i : ℕ} (hi : i < (bwtLast (sentinelWord w)).length) :
    (bwtLast (sentinelWord w))[i]'hi = ⊥ ↔ i = bwtIndex (sentinelWord w) := by
  set L := bwtLast (sentinelWord w)
  set s := bwtIndex (sentinelWord w)
  have hs : s < L.length := bwtIndex_sentinelWord_lt w
  have hget_s : L[s]'hs = ⊥ := by
    have hq := getElem?_bwtLast_bwtIndex_sentinelWord w
    rw [List.getElem?_eq_getElem hs] at hq
    exact Option.some.inj hq
  constructor
  · intro hi_bot
    by_contra hne
    have hsum1 :
        (∑ k ∈ Finset.range L.length,
          if L[k]? = some (⊥ : WithBot (Fin 4)) then 1 else 0) = 1 := by
      rw [← textRank_eq_sum L (le_refl _), textRank_eq_count_take, List.take_length]
      exact count_bot_bwtLast_sentinelWord w
    have hsub : ({i, s} : Finset ℕ) ⊆ Finset.range L.length := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
    have hle := Finset.sum_le_sum_of_subset hsub
      (f := fun k ↦ if L[k]? = some (⊥ : WithBot (Fin 4)) then 1 else 0)
    rw [Finset.sum_pair hne, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hs,
      hi_bot, hget_s] at hle
    simp only [↓reduceIte] at hle
    omega
  · intro heq
    subst heq
    exact hget_s

/-- 2-bit DNA encoding of `bwtLast (sentinelWord w)`: stores the DNA symbol `c : Fin 4` at
every non-sentinel position and replaces the unique sentinel `⊥` at `bwtIndex (sentinelWord w)`
with the dummy symbol `0` (`'A'`) (`main.tex:1036-1037`). -/
def bwtDNA (w : List (Fin 4)) : Fin (bwtLast (sentinelWord w)).length → Fin 4 :=
  fun i ↦ match (bwtLast (sentinelWord w))[i.val]'i.isLt with
    | ⊥ => 0
    | WithBot.some c => c

/-- At non-sentinel positions `i ≠ bwtIndex (sentinelWord w)`, `bwtLast (sentinelWord w)` holds
`WithBot.some (bwtDNA w i)`. -/
theorem getElem_bwtLast_eq_some_bwtDNA (w : List (Fin 4))
    {i : ℕ} (hi : i < (bwtLast (sentinelWord w)).length) (hne : i ≠ bwtIndex (sentinelWord w)) :
    (bwtLast (sentinelWord w))[i]'hi = WithBot.some (bwtDNA w ⟨i, hi⟩) := by
  have hnbot : (bwtLast (sentinelWord w))[i]'hi ≠ ⊥ := by
    intro h
    exact hne ((getElem_bwtLast_eq_bot_iff w hi).mp h)
  unfold bwtDNA
  dsimp only
  cases h : (bwtLast (sentinelWord w))[i]'hi with
  | bot => exact absurd h hnbot
  | coe c => rfl

/-- At the sentinel position `bwtIndex (sentinelWord w)`, `bwtDNA w` stores the dummy symbol `0`. -/
theorem bwtDNA_sentinelPos (w : List (Fin 4)) :
    bwtDNA w ⟨bwtIndex (sentinelWord w), bwtIndex_sentinelWord_lt w⟩ = 0 := by
  unfold bwtDNA
  dsimp only
  have hget := getElem?_bwtLast_bwtIndex_sentinelWord w
  rw [List.getElem?_eq_getElem (bwtIndex_sentinelWord_lt w)] at hget
  have hbot :
      (bwtLast (sentinelWord w))[bwtIndex (sentinelWord w)]'(bwtIndex_sentinelWord_lt w) = ⊥ :=
    Option.some.inj hget
  rw [hbot]

/-! ## QuadFm Data Structure Backed by `QuadRank16` (`main.tex:1025-1047`) -/

/-- Count-only FM-index over a 4-symbol (`Fin 4`) sentinel-terminated BWT of length `n`, backed by
`QuadRank16` and storing the cumulative symbol counts `C(c)` and sentinel position
(`main.tex:1027-1038`). -/
@[ext]
structure QuadFm (n : ℕ) where
  /-- `QuadRank16` rank structure over the 2-bit BWT string (with `0` stored at `sentinelPos`). -/
  rank : QuadRank16 n
  /-- Cumulative character count array `C(c) = 1 + |{i ≠ sentinelPos : L[i] < c}|`. -/
  cumCounts : Fin 4 → ℕ
  /-- Position of the sentinel character `$` in the BWT (`main.tex:1036-1037`). -/
  sentinelPos : ℕ

/-- Build `QuadFm` from a 2-bit DNA BWT `L : Fin n → Fin 4` (with dummy `0` at `sentinelPos`)
and sentinel index `sentinelPos` (`main.tex:1036-1037`). -/
def QuadFm.build {n : ℕ} (L : Fin n → Fin 4) (sentinelPos : ℕ) : QuadFm n where
  rank := QuadRank16.build L
  cumCounts c := 1 + ∑ i : Fin n, if i.val ≠ sentinelPos ∧ L i < c then 1 else 0
  sentinelPos := sentinelPos

/-- Single sentinel-adjusted LF-mapping step `C(c) + rank_adj(q, c)` evaluated using
`QuadRank16.rank1` and `fm.sentinelPos` (`main.tex:1036-1037`): when `c = 0` (`'A'`, the dummy
base stored at `sentinelPos`) and `fm.sentinelPos < q`, `rank1` counts the sentinel slot as `0`,
so `1` is subtracted. -/
def QuadFm.lfStep {n : ℕ} (fm : QuadFm n) (q : ℕ) (hq : q ≤ n) (c : Fin 4) : ℕ :=
  let raw := fm.rank.rank1 q hq c
  let adj := if c = 0 ∧ fm.sentinelPos < q then raw - 1 else raw
  fm.cumCounts c + adj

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

/-- Helper: `countP p` on a list `M` equals the `Finset.range M.length` sum of indicators. -/
private theorem countP_eq_sum_range {α : Type*} (M : List α) (p : α → Bool) :
    M.countP p = ∑ k ∈ Finset.range M.length,
      if h : k < M.length then (if p (M[k]'h) then 1 else 0) else 0 := by
  induction M with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons, Finset.sum_range_succ', Nat.zero_lt_succ,
      ↓reduceDIte, List.getElem_cons_zero, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
    rw [ih]

/-- Helper: `cumCounts` on `QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))` matches
`cumCount (bwtLast (sentinelWord w)) (WithBot.some c)` exactly. -/
private theorem cumCounts_build_bwtDNA (w : List (Fin 4)) (c : Fin 4) :
    (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).cumCounts c =
      cumCount (bwtLast (sentinelWord w)) (WithBot.some c) := by
  set L := bwtLast (sentinelWord w)
  set s := bwtIndex (sentinelWord w)
  have hs : s < L.length := bwtIndex_sentinelWord_lt w
  unfold QuadFm.build cumCount
  dsimp only
  have hfin_sum :
      (∑ i : Fin L.length, if i.val ≠ s ∧ bwtDNA w i < c then 1 else 0) =
        ∑ k ∈ Finset.range L.length,
          if h : k < L.length then (if k ≠ s ∧ bwtDNA w ⟨k, h⟩ < c then 1 else 0) else 0 := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.isLt
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro i _; simp [i.isLt]
  rw [countP_eq_sum_range L (fun x ↦ decide (x < WithBot.some c)), hfin_sum]
  have hs_mem : s ∈ Finset.range L.length := Finset.mem_range.mpr hs
  have hL_split := (Finset.add_sum_erase (Finset.range L.length)
    (fun k ↦ if h : k < L.length then
      (if decide (L[k]'h < WithBot.some c) then 1 else 0) else 0) hs_mem).symm
  have hfin_split := (Finset.add_sum_erase (Finset.range L.length)
    (fun k ↦ if h : k < L.length then
      (if k ≠ s ∧ bwtDNA w ⟨k, h⟩ < c then 1 else 0) else 0) hs_mem).symm
  have hbot : L[s]'hs = ⊥ := (getElem_bwtLast_eq_bot_iff w hs).mpr rfl
  have hlt_bot : (⊥ : WithBot (Fin 4)) < WithBot.some c := WithBot.bot_lt_coe c
  have hterm_sL :
      (if h : s < L.length then
        (if decide (L[s]'h < WithBot.some c) then 1 else 0) else 0) = 1 := by
    simp [hs, hbot, hlt_bot]
  have hterm_sF :
      (if h : s < L.length then (if s ≠ s ∧ bwtDNA w ⟨s, h⟩ < c then 1 else 0) else 0) = 0 := by
    simp [hs]
  have hcongr :
      ∑ k ∈ (Finset.range L.length).erase s,
        (if h : k < L.length then (if k ≠ s ∧ bwtDNA w ⟨k, h⟩ < c then 1 else 0) else 0) =
      ∑ k ∈ (Finset.range L.length).erase s,
        (if h : k < L.length then
          (if decide (L[k]'h < WithBot.some c) then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ s := (Finset.mem_erase.mp hk).1
    have hklt : k < L.length := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    simp only [hklt, ↓reduceDIte, hkne, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq]
    rw [getElem_bwtLast_eq_some_bwtDNA w hklt hkne]
    simp [WithBot.coe_lt_coe]
  rw [hL_split, hterm_sL]
  calc
    1 + ∑ k ∈ Finset.range L.length,
        (if h : k < L.length then (if k ≠ s ∧ bwtDNA w ⟨k, h⟩ < c then 1 else 0) else 0)
        = 1 + (0 + ∑ k ∈ (Finset.range L.length).erase s,
            (if h : k < L.length then
              (if k ≠ s ∧ bwtDNA w ⟨k, h⟩ < c then 1 else 0) else 0)) := by
          rw [hfin_split, hterm_sF]
    _ = 1 + ∑ k ∈ (Finset.range L.length).erase s,
          (if h : k < L.length then
            (if decide (L[k]'h < WithBot.some c) then 1 else 0) else 0) := by
          rw [Nat.zero_add, hcongr]

/-- Sentinel-adjusted `QuadRank16.rank1` on `bwtDNA w` matches `textRank (bwtLast (sentinelWord w))`
at `WithBot.some c` for every `q ≤ (bwtLast (sentinelWord w)).length` and `c : Fin 4`. -/
private theorem rank1_sentinel_adj_bwtDNA (w : List (Fin 4))
    (hn : (bwtLast (sentinelWord w)).length < 2 ^ 45)
    (q : ℕ) (hq : q ≤ (bwtLast (sentinelWord w)).length) (c : Fin 4) :
    (let raw := (QuadRank16.build (bwtDNA w)).rank1 q hq c
     if c = 0 ∧ bwtIndex (sentinelWord w) < q then raw - 1 else raw) =
      textRank (bwtLast (sentinelWord w)) q (WithBot.some c) := by
  set L := bwtLast (sentinelWord w)
  set s := bwtIndex (sentinelWord w)
  have hs : s < L.length := bwtIndex_sentinelWord_lt w
  have hofFn_len : (List.ofFn (bwtDNA w)).length = L.length := List.length_ofFn
  dsimp only
  rw [QuadRank16.rank1_eq_textRank hn (bwtDNA w) q hq c,
    textRank_eq_sum (List.ofFn (bwtDNA w)) (hofFn_len.symm ▸ hq) c,
    textRank_eq_sum L hq (WithBot.some c)]
  have hraw :
      (∑ i ∈ Finset.range q,
        if (List.ofFn (bwtDNA w))[i]? = some c then 1 else 0) =
      (∑ i ∈ Finset.range q,
        if L[i]? = some (WithBot.some c) then 1 else 0) +
        (if c = 0 ∧ s < q then 1 else 0) := by
    by_cases hsq : s < q
    · have hs_mem : s ∈ Finset.range q := Finset.mem_range.mpr hsq
      rw [← Finset.add_sum_erase (Finset.range q) _ hs_mem,
        ← Finset.add_sum_erase (Finset.range q) _ hs_mem]
      have hterm_sD :
          (if (List.ofFn (bwtDNA w))[s]? = some c then 1 else 0) =
            if c = 0 then 1 else 0 := by
        rw [List.getElem?_eq_getElem (hofFn_len.symm ▸ hs),
          List.getElem_ofFn (hofFn_len.symm ▸ hs), bwtDNA_sentinelPos w]
        by_cases hc : c = 0 <;> simp [hc, eq_comm]
      have hterm_sL :
          (if L[s]? = some (WithBot.some c) then 1 else 0) = 0 := by
        rw [getElem?_bwtLast_bwtIndex_sentinelWord w]
        simp [WithBot.bot_ne_coe]
      have hrest :
          ∑ i ∈ (Finset.range q).erase s,
            (if (List.ofFn (bwtDNA w))[i]? = some c then 1 else 0) =
          ∑ i ∈ (Finset.range q).erase s,
            (if L[i]? = some (WithBot.some c) then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hine : i ≠ s := (Finset.mem_erase.mp hi).1
        have hilt : i < L.length :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) hq
        rw [List.getElem?_eq_getElem (hofFn_len.symm ▸ hilt),
          List.getElem_ofFn (hofFn_len.symm ▸ hilt),
          List.getElem?_eq_getElem hilt, getElem_bwtLast_eq_some_bwtDNA w hilt hine]
        simp
      rw [hterm_sD, hterm_sL, hrest]
      by_cases hc : c = 0 <;> simp [hc, hsq]; omega
    · have hc_eq : (if c = 0 ∧ s < q then 1 else 0) = 0 := by simp [hsq]
      rw [hc_eq, Nat.add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt_q : i < q := Finset.mem_range.mp hi
      have hine : i ≠ s := by omega
      have hilt : i < L.length := lt_of_lt_of_le hilt_q hq
      rw [List.getElem?_eq_getElem (hofFn_len.symm ▸ hilt),
        List.getElem_ofFn (hofFn_len.symm ▸ hilt),
        List.getElem?_eq_getElem hilt, getElem_bwtLast_eq_some_bwtDNA w hilt hine]
      simp
  rw [hraw]
  split_ifs <;> omega

/-- Exact equivalence between `QuadFm.lfStep` on
`QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))` and the sentinel-terminated FM step
`cumCount (bwtLast (sentinelWord w)) (WithBot.some c) +
textRank (bwtLast (sentinelWord w)) q (WithBot.some c)` for every `q` and `c : Fin 4`. -/
theorem QuadFm.lfStep_eq_sentinel_fmStep (w : List (Fin 4))
    (hn : w.length + 1 < 2 ^ 45)
    (q : ℕ) (hq : q ≤ (bwtLast (sentinelWord w)).length) (c : Fin 4) :
    (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).lfStep q hq c =
      cumCount (bwtLast (sentinelWord w)) (WithBot.some c) +
        textRank (bwtLast (sentinelWord w)) q (WithBot.some c) := by
  have hn' : (bwtLast (sentinelWord w)).length < 2 ^ 45 := by
    simpa [length_bwtLast] using hn
  unfold QuadFm.lfStep
  have hcum := cumCounts_build_bwtDNA w c
  have hrank :
      (let raw := (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).rank.rank1 q hq c
       if c = 0 ∧ (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).sentinelPos < q
       then raw - 1 else raw) =
        textRank (bwtLast (sentinelWord w)) q (WithBot.some c) :=
    rank1_sentinel_adj_bwtDNA w hn' q hq c
  dsimp only at hrank ⊢
  rw [hcum, hrank]

/-- Direct bridge from sentinel-adjusted `QuadFm.lfStep` to upstream `BurrowsWheeler.lfMap`:
for `w.length + 1 < 2^45` and every non-sentinel row `r < (bwtLast (sentinelWord w)).length`
(`r ≠ bwtIndex (sentinelWord w)`), `QuadFm.lfStep r _ (bwtDNA w ⟨r, hr⟩)` equals
`BurrowsWheeler.lfMap (bwtLast (sentinelWord w)) r`. -/
theorem QuadFm.lfStep_eq_lfMap (w : List (Fin 4)) (hn : w.length + 1 < 2 ^ 45)
    {r : ℕ} (hr : r < (bwtLast (sentinelWord w)).length)
    (hr_ne : r ≠ bwtIndex (sentinelWord w)) :
    (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).lfStep r (Nat.le_of_lt hr)
        (bwtDNA w ⟨r, hr⟩) =
      lfMap (bwtLast (sentinelWord w)) r := by
  rw [QuadFm.lfStep_eq_sentinel_fmStep w hn r (Nat.le_of_lt hr) (bwtDNA w ⟨r, hr⟩)]
  unfold cumCount
  rw [lfMap, List.getElem?_eq_getElem hr, getElem_bwtLast_eq_some_bwtDNA w hr hr_ne,
    textRank_eq_count_take]

/-- Backward-search step on a bounded BWT interval `(lo, hi)` (`lo ≤ n`, `hi ≤ n`)
using `QuadFm.lfStep`. -/
def QuadFm.stepInterval {n : ℕ} (fm : QuadFm n) (c : Fin 4)
    (lo hi : ℕ) (hlo : lo ≤ n) (hhi : hi ≤ n) : ℕ × ℕ :=
  (fm.lfStep lo hlo c, fm.lfStep hi hhi c)

/-- Backward search on `QuadFm` for a pattern `pat : List (Fin 4)` via `QuadFm.stepInterval`
(using safe `min _ n` clamping for total recursion, proved in-bounds on every built
`QuadFm`). -/
def QuadFm.search {n : ℕ} (fm : QuadFm n) : List (Fin 4) → ℕ × ℕ → ℕ × ℕ
  | [], iv => iv
  | c :: rest, iv =>
    let prev := fm.search rest iv
    fm.stepInterval c (min prev.1 n) (min prev.2 n)
      (Nat.min_le_right _ _) (Nat.min_le_right _ _)

/-- Prefix-lookup-table composition law (`main.tex:1035`): running `QuadFm.search` on
`pre ++ suf` equals continuing `QuadFm.search pre` from the precomputed interval
`fm.search suf iv`. -/
theorem QuadFm.search_append {n : ℕ} (fm : QuadFm n) (pre suf : List (Fin 4)) (iv : ℕ × ℕ) :
    fm.search (pre ++ suf) iv = fm.search pre (fm.search suf iv) := by
  induction pre with
  | nil => rfl
  | cons c rest ih =>
    change fm.stepInterval c (min (fm.search (rest ++ suf) iv).1 n)
        (min (fm.search (rest ++ suf) iv).2 n)
        (Nat.min_le_right _ _) (Nat.min_le_right _ _) =
      fm.stepInterval c (min (fm.search rest (fm.search suf iv)).1 n)
        (min (fm.search rest (fm.search suf iv)).2 n)
        (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    simp only [ih]

/-- Exact equivalence between `QuadFm.search` (backed by sentinel-adjusted `QuadRank16`) and
abstract `fmSearch (bwtLast (sentinelWord w))` for any `w` with `w.length + 1 < 2^45`, any
pattern `pat : List (Fin 4)`, and any initial interval `iv` with `iv.1 ≤ n` and `iv.2 ≤ n`. -/
theorem QuadFm.search_eq_fmSearch (w : List (Fin 4)) (hn : w.length + 1 < 2 ^ 45)
    (pat : List (Fin 4)) (iv : ℕ × ℕ)
    (h1 : iv.1 ≤ (bwtLast (sentinelWord w)).length)
    (h2 : iv.2 ≤ (bwtLast (sentinelWord w)).length) :
    let fm := QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))
    let n := (bwtLast (sentinelWord w)).length
    fm.search pat iv = fmSearch (bwtLast (sentinelWord w)) (pat.map WithBot.some) iv ∧
      (fm.search pat iv).1 ≤ n ∧
      (fm.search pat iv).2 ≤ n := by
  dsimp only
  induction pat with
  | nil => exact ⟨rfl, h1, h2⟩
  | cons c rest ih =>
    rcases ih with ⟨heq, hp1, hp2⟩
    set L := bwtLast (sentinelWord w)
    set prev := (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).search rest iv
    have hstep :
        (QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))).search (c :: rest) iv =
          (cumCount L (WithBot.some c) + textRank L prev.1 (WithBot.some c),
           cumCount L (WithBot.some c) + textRank L prev.2 (WithBot.some c)) := by
      unfold QuadFm.search QuadFm.stepInterval
      dsimp only
      rw [QuadFm.lfStep_eq_sentinel_fmStep w hn _ (Nat.min_le_right _ _) c,
        QuadFm.lfStep_eq_sentinel_fmStep w hn _ (Nat.min_le_right _ _) c]
      change (cumCount L (WithBot.some c) + textRank L (min prev.1 L.length) (WithBot.some c),
        cumCount L (WithBot.some c) + textRank L (min prev.2 L.length) (WithBot.some c)) = _
      rw [Nat.min_eq_left hp1, Nat.min_eq_left hp2]
    rw [hstep, List.map_cons, fmSearch, fmStep, heq]
    refine ⟨rfl, cumCount_add_textRank_le L _ _, cumCount_add_textRank_le L _ _⟩

/-- End-to-end QuadFm pattern-counting theorem (Appendix C, `main.tex:1025-1047`):
for any 4-symbol DNA text `w : List (Fin 4)` with `w.length + 1 < 2^45` and any pattern `pat` with
`pat.length ≤ w.length + 1`, building `QuadFm` on the sentinel-terminated BWT `bwtDNA w` with
`sentinelPos := bwtIndex (sentinelWord w)` and executing `QuadFm.search` returns a BWT interval
`(lo, hi)` whose width `hi - lo` equals the exact number of rows in
`BurrowsWheeler.bwtMatrix (sentinelWord w)` starting with `pat.map WithBot.some`. -/
theorem QuadFm.search_count_eq_bwtMatrix_filter (w : List (Fin 4))
    (hn : w.length + 1 < 2 ^ 45) (pat : List (Fin 4)) (hpat : pat.length ≤ w.length + 1) :
    let fm := QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))
    let iv := fm.search pat (0, (sentinelWord w).length)
    iv.2 - iv.1 =
      ((bwtMatrix (sentinelWord w)).filter
        (fun row ↦ decide (pat.map WithBot.some <+: row))).length := by
  intro fm iv
  have hLlen : (bwtLast (sentinelWord w)).length = (sentinelWord w).length :=
    length_bwtLast (sentinelWord w)
  have hsearch := (QuadFm.search_eq_fmSearch w hn pat (0, (sentinelWord w).length)
    (Nat.zero_le _) (le_of_eq hLlen.symm)).1
  have hspec := (fmSearch_interval_spec (sentinelWord w) (sentinelWord_ne_nil w)
    (pat.map WithBot.some) (by simpa using hpat)).2.2.2
  dsimp only [iv, fm]
  rw [hsearch]
  exact hspec

/-- Helper: for any non-empty DNA pattern `pat` and rotation offset `i < w.length + 1`,
`pat.map WithBot.some` is a prefix of `(sentinelWord w).rotate i` iff
`i < w.length + 1 - pat.length` and `pat <+: w.drop i`. -/
private theorem map_some_prefix_rotate_sentinelWord_iff (w : List (Fin 4))
    {pat : List (Fin 4)} (hpat_ne : pat ≠ []) {i : ℕ} (hi : i < w.length + 1) :
    pat.map WithBot.some <+: (sentinelWord w).rotate i ↔
      i < w.length + 1 - pat.length ∧ pat <+: w.drop i := by
  have htake : (w.map WithBot.some).length = w.length := List.length_map _
  have hrot :
      (sentinelWord w).rotate i =
        (w.drop i).map WithBot.some ++ [⊥] ++ (w.take i).map WithBot.some := by
    unfold sentinelWord
    have hle : i ≤ (w.map WithBot.some).length := by rw [htake]; omega
    rw [List.rotate_eq_drop_append_take (by simp; omega), List.drop_append_of_le_length hle,
      List.take_append_of_le_length hle, ← List.map_drop, ← List.map_take, List.append_assoc]
  rw [hrot]
  constructor
  · intro hpre
    have hno_bot : pat.map WithBot.some <+: (w.drop i).map WithBot.some := by
      rcases hpre with ⟨s, hs⟩
      by_cases hlen : pat.length ≤ (w.drop i).length
      · have hlen' : (pat.map WithBot.some).length ≤ ((w.drop i).map WithBot.some).length := by
          simpa using hlen
        exact ⟨((w.drop i).map WithBot.some).drop (pat.map WithBot.some).length, by
          have := congrArg (List.take (pat.map WithBot.some).length) hs
          rw [List.take_left, List.append_assoc, List.take_append_of_le_length hlen'] at this
          rw [this, List.length_take_of_le hlen', List.take_append_drop]⟩
      · have hgt : (w.drop i).length < pat.length := Nat.lt_of_not_ge hlen
        have hget := congrArg (fun l ↦ l[(w.drop i).length]?) hs
        have hlt_pat : (w.drop i).length < (pat.map WithBot.some).length := by simpa using hgt
        rw [List.getElem?_append_left hlt_pat, List.getElem?_eq_getElem hlt_pat,
          List.getElem_map] at hget
        have hlen_drop : ((w.drop i).map WithBot.some).length = (w.drop i).length :=
          List.length_map _
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen_drop, Nat.sub_self]
          at hget
        simp only [List.cons_append, List.getElem?_cons_zero] at hget
        exact absurd (Option.some.inj hget) WithBot.coe_ne_bot
    have hpat_drop : pat <+: w.drop i := by
      rcases hno_bot with ⟨s, hs⟩
      have hlen_pat : pat.length ≤ (w.drop i).length := by
        have hlen_eq := congrArg List.length hs
        simp only [List.length_append, List.length_map] at hlen_eq
        omega
      refine ⟨(w.drop i).drop pat.length, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_append, List.length_drop]
        have hdl : (w.drop i).length = w.length - i := List.length_drop
        omega
      · intro k hk1 hk2
        by_cases hk : k < pat.length
        · have hk' : k < (pat.map WithBot.some).length := by simpa using hk
          have heq := congrArg (fun l ↦ l[k]?) hs
          rw [List.getElem?_append_left hk', List.getElem?_eq_getElem hk',
            List.getElem?_eq_getElem (by simpa using hk2), List.getElem_map, List.getElem_map]
            at heq
          have heq' := WithBot.coe_injective (Option.some.inj heq)
          rw [List.getElem_append_left hk]
          exact heq'
        · have hge : pat.length ≤ k := Nat.le_of_not_lt hk
          rw [List.getElem_append_right hge, List.getElem_drop]
          congr 1
          omega
    have hlen_le : pat.length ≤ w.length - i := by
      simpa [List.length_drop] using hpat_drop.length_le
    have hpos : 0 < pat.length := List.length_pos_of_ne_nil hpat_ne
    exact ⟨by omega, hpat_drop⟩
  · rintro ⟨_, hpat_drop⟩
    have hmap : pat.map WithBot.some <+: (w.drop i).map WithBot.some := hpat_drop.map WithBot.some
    exact hmap.trans (by rw [List.append_assoc]; exact List.prefix_append _ _)

/-- Exact linear occurrence counting theorem for `QuadFm`: for any DNA text `w : List (Fin 4)`
with `w.length + 1 < 2^45` and any non-empty DNA pattern `pat` (`pat.length ≤ w.length`),
`QuadFm.search` on the sentinel-terminated BWT counts the exact non-cyclic occurrences of `pat`
in `w` (no wraparound across text boundaries). -/
theorem QuadFm.search_count_eq_occurrences (w : List (Fin 4)) (hn : w.length + 1 < 2 ^ 45)
    (pat : List (Fin 4)) (hpat_ne : pat ≠ []) (hpat : pat.length ≤ w.length) :
    let fm := QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))
    let iv := fm.search pat (0, (sentinelWord w).length)
    iv.2 - iv.1 =
      (List.range (w.length + 1 - pat.length)).countP (fun i ↦ decide (pat <+: w.drop i)) := by
  intro fm iv
  rw [QuadFm.search_count_eq_bwtMatrix_filter w hn pat (by omega)]
  have hperm := (bwtMatrix_perm (sentinelWord w)).filter
    (fun row ↦ decide (pat.map WithBot.some <+: row))
  rw [hperm.length_eq]
  have hcyc : (sentinelWord w).cyclicPermutations =
      (List.range (w.length + 1)).map (fun i ↦ (sentinelWord w).rotate i) := by
    apply List.ext_getElem
    · rw [List.length_cyclicPermutations_of_ne_nil _ (sentinelWord_ne_nil w),
        length_sentinelWord, List.length_map, List.length_range]
    · intro i hi1 hi2
      rw [List.getElem_cyclicPermutations, List.getElem_map, List.getElem_range]
  rw [hcyc, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  rw [countP_eq_sum_range, countP_eq_sum_range]
  simp only [List.length_range, Function.comp_apply]
  have hsub : w.length + 1 - pat.length ≤ w.length + 1 := by omega
  have hsplit : Finset.range (w.length + 1) =
      Finset.range (w.length + 1 - pat.length) ∪
        Finset.Ico (w.length + 1 - pat.length) (w.length + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (w.length + 1 - pat.length))
      (Finset.Ico (w.length + 1 - pat.length) (w.length + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail_zero :
      ∑ k ∈ Finset.Ico (w.length + 1 - pat.length) (w.length + 1),
        (if h : k < w.length + 1 then
          (if decide (pat.map WithBot.some <+:
            (sentinelWord w).rotate ((List.range (w.length + 1))[k]'(by simpa using h)))
          then 1 else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hklt : k < w.length + 1 := hk.2
    simp only [hklt, ↓reduceDIte, List.getElem_range]
    have hnot : ¬ pat.map WithBot.some <+: (sentinelWord w).rotate k := by
      intro hpre
      have hiff := (map_some_prefix_rotate_sentinelWord_iff w hpat_ne hklt).mp hpre
      omega
    simp [hnot]
  rw [htail_zero, Nat.add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : k < w.length + 1 - pat.length := Finset.mem_range.mp hk
  have hk2 : k < w.length + 1 := lt_of_lt_of_le hk1 hsub
  simp only [hk1, hk2, ↓reduceDIte, List.getElem_range]
  have hiff := map_some_prefix_rotate_sentinelWord_iff w hpat_ne hk2
  by_cases hp : pat <+: w.drop k
  · have hp' : pat.map WithBot.some <+: (sentinelWord w).rotate k := hiff.mpr ⟨hk1, hp⟩
    simp [hp, hp']
  · have hp' : ¬ pat.map WithBot.some <+: (sentinelWord w).rotate k := fun h ↦ hp (hiff.mp h).2
    simp [hp, hp']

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

/-- Non-degenerate witness verifying sentinel-terminated `QuadFm.search` on a 12-bp DNA sequence:
- exercises sentinel rank adjustment (`sentinelPos < q` for `c = 0`, both at `[0, n)` and on a
  strict subinterval `[lo, hi)`);
- matches `bwtMatrix (sentinelWord w)` and exact linear occurrences for occurring patterns `[1, 2]`
  (count `2 > 0`) and `[0, 1, 2]` (count `1`);
- rejects cyclic wraparound pattern `[2, 0, 1]` (count `0`, even though `w` ends in `2` and begins
  with `[0, 1]`). -/
theorem quadFm_nonvacuity_witness :
    let w : List (Fin 4) := [0, 1, 2, 3, 1, 2, 0, 3, 2, 1, 0, 2]
    let fm := QuadFm.build (bwtDNA w) (bwtIndex (sentinelWord w))
    let iv1 := fm.search [1, 2] (0, (sentinelWord w).length)
    let iv2 := fm.search [0, 1, 2] (0, (sentinelWord w).length)
    let iv3 := fm.search [2, 0, 1] (0, (sentinelWord w).length)
    iv1.2 - iv1.1 =
        ((bwtMatrix (sentinelWord w)).filter
          (fun row ↦ decide ([1, 2].map WithBot.some <+: row))).length ∧
      0 < iv1.2 - iv1.1 ∧
      iv2.2 - iv2.1 = 1 ∧
      iv3.2 - iv3.1 = 0 := by
  intro w fm iv1 iv2 iv3
  have hcnt1 := QuadFm.search_count_eq_occurrences w (by decide) [1, 2] (by decide) (by decide)
  have hmat1 := QuadFm.search_count_eq_bwtMatrix_filter w (by decide) [1, 2] (by decide)
  have hcnt2 := QuadFm.search_count_eq_occurrences w (by decide) [0, 1, 2] (by decide) (by decide)
  have hcnt3 := QuadFm.search_count_eq_occurrences w (by decide) [2, 0, 1] (by decide) (by decide)
  refine ⟨hmat1, ?_, ?_, ?_⟩
  · dsimp only [iv1, fm] at hcnt1 ⊢
    rw [hcnt1]
    decide
  · dsimp only [iv2, fm] at hcnt2 ⊢
    rw [hcnt2]
    decide
  · dsimp only [iv3, fm] at hcnt3 ⊢
    rw [hcnt3]
    decide

end Papers.arxiv_2602_04103
