module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Adiesha Liyanage, Braeden
   Sopp, Binhai Zhu, "Computing Maximal Repeating Subsequences in a String", arXiv:2601.12200,
   https://arxiv.org/abs/2601.12200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2601_12200.ConstrainedMCS
public import Papers.arxiv_2601_12200.Defs
public import Papers.arxiv_2601_12200.OccTable
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Section 3: Computing a Maximal Square Subsequence in `O(n log n)` Time

This module formalizes Section 3 of Gong, Liyanage, Sopp, and Zhu (`arXiv:2601.12200`),
including Algorithms 1 and 2 (`Approx1`, `Approx2`), Lemmas 3.2–3.6 (`lemma02`–`lemma06`),
Theorem 3.1 (`thm01`), and concrete verified witnesses for Examples 1–3 (`ex01`–`ex03`).

## Main definitions

- `computeY1M`, `computeX1M`: Algorithm 1 (`Approx1`), computing `X₁ = YY` containing `σ^{2e}`
  that is neither right-extendable nor inner-extendable.
- `computeZ2M`, `computeX2M`: Algorithm 2 (`Approx2`), extending `X₁ = YY` to a maximal square
  subsequence `X₂ = ZZ` using leftmost anchors `j₁` (and `j₂` when `ℓ` is odd).
- `computeMaximalSquareSubseqM`: full `O(n log n)` maximal square subsequence algorithm for an
  arbitrary string `S` (handling the case where every letter occurs at most once).

## Main results

- `lemma_3_2_first_char_eq`: Lemma 3.2 (`lemma02`).
- `lemma_3_3_not_rightExtendable`: Lemma 3.3 (`lemma03`).
- `lemma_3_4_not_innerExtendable`: Lemma 3.4 (`lemma04`).
- `lemma_3_5_not_leftExtendable`: Lemma 3.5 (`lemma05`).
- `lemma_3_6_not_innerExtendable`: Lemma 3.6 (`lemma06`).
- `theorem_3_1_maximalSquareSubseq_of_letter`, `theorem_3_1_maximalSquareSubseq`: Theorem 3.1
  (`thm01`) establishing maximality and the `O(n log n)` running-time bound.
- `example_1_2_3_witness`: verified ground witness reproducing Examples 1–3 (`ex01`–`ex03`),
  including necessity of Line 8 in Algorithm 2.
-/

public section

namespace Papers.arxiv_2601_12200

open scoped List
open Cslib.Algorithms.Lean (TimeM)

section Helpers

variable {α : Type} [LinearOrder α]

/-- If `W = σ :: W'` is a subsequence of `S.take q`, then `W` is already a subsequence of
`slice S (occPositions S σ)[0] q`. -/
private theorem cons_sigma_sublist_slice_from_first {S W' : List α} {σ : α} {q : ℕ}
    (hq : q ≤ S.length) (hpos : 0 < (occPositions S σ).length)
    (hsub : σ :: W' <+ S.take q) :
    σ :: W' <+ slice S (occPositions S σ)[0] q := by
  set i₀ := (occPositions S σ)[0]
  have hi₀_lt : i₀ < S.length := occPositions_getElem_lt S σ 0 hpos
  have hno_before : ∀ x < i₀, (hx : x < S.length) → S[x] ≠ σ := by
    intro x hxlt hx hSx
    have hmem : x ∈ occPositions S σ :=
      (mem_occPositions_iff S σ x).mpr ⟨hx, by rw [List.getElem?_eq_getElem hx, hSx]⟩
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨idx, hidx, hidx_eq⟩
    have hle : i₀ ≤ (occPositions S σ)[idx] :=
      (occPositions_strictMono S σ).monotone
        (show (⟨0, hpos⟩ : Fin _) ≤ ⟨idx, hidx⟩ from Nat.zero_le _)
    omega
  by_cases hi₀q : i₀ ≤ q
  · have hsplit : S.take q = S.take i₀ ++ slice S i₀ q := by
      rw [← slice_zero, ← slice_zero, slice_append_slice S (Nat.zero_le i₀) hi₀q]
    rw [hsplit] at hsub
    rcases List.sublist_append_iff.mp hsub with ⟨U, V, hUV, hU, hV⟩
    cases U with
    | nil =>
      rw [List.nil_append] at hUV
      rwa [hUV]
    | cons u U' =>
      have huσ : u = σ := by
        have := congrArg List.head? hUV
        simpa using this.symm
      rw [huσ] at hU
      have hmem : σ ∈ S.take i₀ := hU.subset List.mem_cons_self
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨x, hx, hSx⟩
      rw [List.length_take_of_le (le_of_lt hi₀_lt)] at hx
      rw [List.getElem_take] at hSx
      exact absurd hSx (hno_before x hx (lt_trans hx hi₀_lt))
  · exfalso
    have hmem : σ ∈ S.take q := hsub.subset List.mem_cons_self
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨x, hx, hSx⟩
    rw [List.length_take_of_le hq] at hx
    rw [List.getElem_take] at hSx
    exact hno_before x (by omega) (lt_of_lt_of_le hx hq) hSx

/-- If `W` starts with `σ` and `W <+ slice S a b` where `S[a] = σ` and `σ` occurs `e` times in
`slice S a b`, and `W` contains `e` copies of `σ` with `e ≥ 1`, then `W` starts with `σ`.
Conversely, any `Y` containing `e ≥ 1` copies of `σ` and contained in `slice S a b` with
`S[a] = σ` and `(slice S a b).count σ = e` must start with `σ`. -/
private theorem head_eq_sigma_of_sublist_slice_count {S Y : List α} {σ : α} {a b e : ℕ}
    (ha : a < S.length) (hab : a < b)
    (hSa : S[a] = σ) (hcntS : (slice S a b).count σ = e) (he : 0 < e)
    (hrep : List.replicate e σ <+ Y) (hYS : Y <+ slice S a b) :
    ∃ Y', Y = σ :: Y' := by
  have hYcnt : e ≤ Y.count σ := (replicate_sublist_iff_le_count Y σ e).mp hrep
  cases Y with
  | nil =>
    simp at hYcnt
    omega
  | cons c Y' =>
    by_cases hc : c = σ
    · exact ⟨Y', hc ▸ rfl⟩
    · exfalso
      rw [slice_cons_left S hab ha, hSa] at hYS
      have hsub_tail : c :: Y' <+ slice S (a + 1) b := by
        cases hYS with
        | cons _ h' => exact h'
        | cons_cons _ _ => exact absurd rfl hc
      have hcnt_split : (slice S a b).count σ = 1 + (slice S (a + 1) b).count σ := by
        rw [slice_cons_left S hab ha, hSa, List.count_cons_self]
        omega
      have hle := hsub_tail.count_le σ
      omega

omit [LinearOrder α] in
/-- Any match of `σ :: W'` inside `L` starts at some position `d < L.length` with `L[d] = σ`
and `σ :: W' <+ L.drop d`. -/
private theorem exists_drop_of_cons_sublist {σ : α} {W' L : List α} (hL : σ :: W' <+ L) :
    ∃ (d : ℕ) (hd : d < L.length), L[d] = σ ∧ σ :: W' <+ L.drop d := by
  induction L with
  | nil => cases hL
  | cons x L ih =>
    cases hL with
    | cons _ h' =>
      rcases ih h' with ⟨d, hd, hLd, hsub⟩
      exact ⟨d + 1, Nat.succ_lt_succ hd, hLd, hsub⟩
    | cons_cons _ h' =>
      exact ⟨0, Nat.zero_lt_succ _, rfl, List.Sublist.cons_cons σ h'⟩

/-- Decomposition of `W ++ W <+ S` when `W = σ :: W'` and `e ≤ W.count σ`: the second copy of
`W` starts at some occurrence `pos[t]` of `σ` with `e ≤ t` and `t + e ≤ ℓ`. -/
private theorem double_sublist_split_at_occ {S W' : List α} {σ : α} {e : ℕ}
    (hcnt : e ≤ (σ :: W').count σ)
    (hWW : (σ :: W') ++ (σ :: W') <+ S) :
    ∃ (t : ℕ) (h0 : 0 < (occPositions S σ).length) (ht : t < (occPositions S σ).length),
      e ≤ t ∧ t + e ≤ (occPositions S σ).length ∧
      (σ :: W') <+ slice S (occPositions S σ)[0] (occPositions S σ)[t] ∧
      (σ :: W') <+ slice S (occPositions S σ)[t] S.length := by
  rcases append_sublist_split hWW with ⟨U, V, hUV, hWU, hWV⟩
  rcases exists_drop_of_cons_sublist hWV with ⟨d, hd, hVd, hWdrop⟩
  set q := U.length + d
  have hlenS : S.length = U.length + V.length := by rw [hUV, List.length_append]
  have hqS : q < S.length := by omega
  have hSq : S[q] = σ := by
    have h1 : S[q] = (U ++ V)[q]'(by rw [List.length_append]; omega) := by congr 1
    rw [List.getElem_append_right (by omega : U.length ≤ q)] at h1
    have hsub : q - U.length = d := by omega
    simp only [hsub] at h1
    exact h1.trans hVd
  have hq_mem : q ∈ occPositions S σ :=
    (mem_occPositions_iff S σ q).mpr ⟨hqS, by rw [List.getElem?_eq_getElem hqS, hSq]⟩
  rw [List.mem_iff_getElem] at hq_mem
  rcases hq_mem with ⟨t, ht, hqt⟩
  have hW_take : σ :: W' <+ S.take q := by
    have hpref : U <+ S.take q := by
      rw [hUV, List.take_append]
      rw [List.take_of_length_le (by omega : U.length ≤ q)]
      exact List.sublist_append_left U _
    exact hWU.trans hpref
  have hW_drop : σ :: W' <+ slice S q S.length := by
    rw [slice_length_end, hUV, List.drop_append]
    rw [List.drop_eq_nil_of_le (by omega : U.length ≤ q), List.nil_append]
    have hsub : q - U.length = d := by omega
    simpa [hsub] using hWdrop
  have hpos0 : 0 < (occPositions S σ).length := lt_of_le_of_lt (Nat.zero_le t) ht
  have hW_slice1 : σ :: W' <+ slice S (occPositions S σ)[0] q :=
    cons_sigma_sublist_slice_from_first (le_of_lt hqS) hpos0 hW_take
  have hcnt1 : e ≤ (slice S (occPositions S σ)[0] (occPositions S σ)[t]).count σ := by
    rw [hqt]
    exact le_trans hcnt (hW_slice1.count_le σ)
  rw [count_slice_occPositions_between S σ (Nat.zero_le t) ht, Nat.sub_zero] at hcnt1
  have hcnt2 : e ≤ (slice S (occPositions S σ)[t] S.length).count σ := by
    rw [hqt]
    exact le_trans hcnt (hW_drop.count_le σ)
  rw [count_slice_occPositions_from S σ ht] at hcnt2
  refine ⟨t, hpos0, ht, hcnt1, by omega, ?_, ?_⟩
  · rwa [hqt]
  · rwa [hqt]

omit [LinearOrder α] in
/-- Decomposition of `W` starting with `σ` as a subsequence of `Z`: `Z = Z₁ ++ U` where `U`
starts with `σ` and `W <+ U`. -/
private theorem split_at_first_match_sigma {σ : α} {Y' Z : List α}
    (h : σ :: Y' <+ Z) : ∃ Z₁ U', Z = Z₁ ++ (σ :: U') ∧ σ :: Y' <+ σ :: U' := by
  induction Z with
  | nil => cases h
  | cons a Z ih =>
    cases h with
    | cons _ h' =>
      rcases ih h' with ⟨Z₁, U', rfl, hsub⟩
      exact ⟨a :: Z₁, U', rfl, hsub⟩
    | cons_cons _ h' =>
      exact ⟨[], Z, rfl, List.Sublist.cons_cons σ h'⟩

end Helpers

section Algorithm1

variable {α : Type} [LinearOrder α]

/-- Algorithm 1 (`Approx1`, lines 3–6): computes the half-square `Y` (so `X₁ = Y ++ Y`). -/
def computeY1M (S : List α) (σ : α) : TimeM ℕ (List α) := do
  let pos ← occPositionsM S σ
  let ℓ := pos.length
  let e := ℓ / 2
  if h : 2 ≤ ℓ then
    have h0 : 0 < pos.length := by omega
    have he : e < pos.length := by omega
    let i₁ := pos[0]
    let i_ep1 := pos[e]
    let Y₀ ← mcsM (slice S i₁ i_ep1) (slice S i_ep1 S.length) (List.replicate e σ)
    if hodd : ℓ % 2 = 1 then
      have he2 : e + 1 < pos.length := by omega
      let i_ep2 := pos[e + 1]
      let ok ← isSublistM Y₀ (slice S i_ep2 S.length)
      if ok then
        mcsM (slice S i₁ i_ep2) (slice S i_ep2 S.length) Y₀
      else
        return Y₀
    else
      return Y₀
  else
    return []

/-- Algorithm 1 (`Approx1`): returns the square subsequence `X₁ = Y ++ Y`. -/
def computeX1M (S : List α) (σ : α) : TimeM ℕ (List α) := do
  let Y ← computeY1M S σ
  TimeM.tick Y.length
  return Y ++ Y

private theorem computeY1M_spec {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    let pos := occPositions S σ
    let ℓ := S.count σ
    let e := ℓ / 2
    have h0 : 0 < pos.length := by rw [length_occPositions]; omega
    have he : e < pos.length := by rw [length_occPositions]; omega
    let Y₀ := (mcsM (slice S pos[0] pos[e]) (slice S pos[e] S.length) (List.replicate e σ)).ret
    let Y := (computeY1M S σ).ret
    IsMaximalCommonSubseq (slice S pos[0] pos[e]) (slice S pos[e] S.length) Y₀ ∧
    List.replicate e σ <+ Y₀ ∧
    Y₀ <+ Y ∧
    (ℓ % 2 = 0 → Y = Y₀) ∧
    (∀ hodd : ℓ % 2 = 1,
      have he2 : e + 1 < pos.length := by rw [length_occPositions]; omega
      (Y₀ <+ slice S pos[e + 1] S.length →
        IsMaximalCommonSubseq (slice S pos[0] pos[e + 1]) (slice S pos[e + 1] S.length) Y) ∧
      (¬ (Y₀ <+ slice S pos[e + 1] S.length) → Y = Y₀)) := by
  set pos := occPositions S σ
  have hpos_len : pos.length = S.count σ := length_occPositions S σ
  have h2 : 2 ≤ pos.length := by omega
  have h0 : 0 < pos.length := by omega
  have he : S.count σ / 2 < pos.length := by omega
  have he' : pos.length / 2 < pos.length := by omega
  have hcomm0 : IsCommonSubseq (slice S pos[0] pos[pos.length / 2])
      (slice S pos[pos.length / 2] S.length) (List.replicate (pos.length / 2) σ) := by
    constructor
    · rw [replicate_sublist_iff_le_count,
        count_slice_occPositions_between S σ (Nat.zero_le _) he', Nat.sub_zero]
    · rw [replicate_sublist_iff_le_count, count_slice_occPositions_from S σ he']
      change pos.length / 2 ≤ pos.length - pos.length / 2
      omega
  have hmcs0 := mcsM_correct _ _ _ hcomm0
  set Y₀ := (mcsM (slice S pos[0] pos[pos.length / 2])
      (slice S pos[pos.length / 2] S.length) (List.replicate (pos.length / 2) σ)).ret
  have hret_eq : (computeY1M S σ).ret =
      if hodd : pos.length % 2 = 1 then
        let i_ep2 := pos[pos.length / 2 + 1]'(by omega)
        if (isSublistM Y₀ (slice S i_ep2 S.length)).ret then
          (mcsM (slice S pos[0] i_ep2) (slice S i_ep2 S.length) Y₀).ret
        else Y₀
      else Y₀ := by
    unfold computeY1M
    simp only [TimeM.ret_bind, occPositionsM_ret]
    have h2' : 2 ≤ (occPositions S σ).length := h2
    simp only [h2', ↓reduceDIte, TimeM.ret_bind]
    by_cases hodd : pos.length % 2 = 1
    · have hodd' : (occPositions S σ).length % 2 = 1 := hodd
      simp only [hodd, hodd', ↓reduceDIte, TimeM.ret_bind]
      by_cases hok : (isSublistM Y₀ (slice S pos[pos.length / 2 + 1] S.length)).ret = true
      · have hok' : (isSublistM
            (mcsM (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2])
              (slice S (occPositions S σ)[(occPositions S σ).length / 2] S.length)
              (List.replicate ((occPositions S σ).length / 2) σ)).ret
            (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] S.length)).ret = true :=
          hok
        simp only [hok, hok', ↓reduceIte]
        rfl
      · have hf : (isSublistM Y₀ (slice S pos[pos.length / 2 + 1] S.length)).ret = false :=
          Bool.eq_false_iff.mpr hok
        have hf' : (isSublistM
            (mcsM (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2])
              (slice S (occPositions S σ)[(occPositions S σ).length / 2] S.length)
              (List.replicate ((occPositions S σ).length / 2) σ)).ret
            (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] S.length)).ret = false :=
          hf
        simp only [hf, hf', Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        rfl
    · have hodd' : ¬ ((occPositions S σ).length % 2 = 1) := hodd
      simp only [hodd, hodd', ↓reduceDIte, TimeM.ret_pure]
      rfl
  have hpos_eq : pos.length / 2 = S.count σ / 2 := by rw [hpos_len]
  have hY0_eq : Y₀ = (mcsM (slice S pos[0] pos[S.count σ / 2])
      (slice S pos[S.count σ / 2] S.length) (List.replicate (S.count σ / 2) σ)).ret := by
    simp only [Y₀, hpos_len]
  refine ⟨by rw [← hY0_eq]; simpa [hpos_len] using hmcs0.1,
    by rw [← hY0_eq]; simpa [hpos_len] using hmcs0.2, ?_, ?_, ?_⟩
  · rw [hret_eq, ← hY0_eq]
    by_cases hodd : pos.length % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      by_cases hok : (isSublistM Y₀ (slice S pos[pos.length / 2 + 1] S.length)).ret = true
      · simp only [hok, ↓reduceIte]
        have hY0_sub2 : Y₀ <+ slice S pos[pos.length / 2 + 1] S.length :=
          (isSublistM_ret_eq_true_iff _ _).mp hok
        have hle_pos : pos[pos.length / 2] ≤ pos[pos.length / 2 + 1]'(by omega) :=
          (occPositions_strictMono S σ).monotone
            (show (⟨pos.length / 2, he'⟩ : Fin _) ≤ ⟨pos.length / 2 + 1, by omega⟩ from
              Nat.le_succ _)
        have hY0_sub1 : Y₀ <+ slice S pos[0] pos[pos.length / 2 + 1] :=
          hmcs0.1.1.1.trans (slice_sublist_of_le S le_rfl hle_pos)
        exact (mcsM_correct _ _ _ ⟨hY0_sub1, hY0_sub2⟩).2
      · have hf : (isSublistM Y₀ (slice S pos[pos.length / 2 + 1] S.length)).ret = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact List.Sublist.refl Y₀
    · simp only [hodd, ↓reduceDIte]
      exact List.Sublist.refl Y₀
  · intro heven
    rw [hret_eq, ← hY0_eq]
    have hnot : ¬ (pos.length % 2 = 1) := by omega
    simp only [hnot, ↓reduceDIte]
  · intro hodd
    have hodd' : pos.length % 2 = 1 := by omega
    have hle_pos : pos[pos.length / 2] ≤ pos[pos.length / 2 + 1]'(by omega) :=
      (occPositions_strictMono S σ).monotone
        (show (⟨pos.length / 2, he'⟩ : Fin _) ≤ ⟨pos.length / 2 + 1, by omega⟩ from Nat.le_succ _)
    constructor
    · intro hsub2
      have hsub2' : Y₀ <+ slice S pos[pos.length / 2 + 1] S.length := by
        simpa [hpos_len, hY0_eq] using hsub2
      have hok : (isSublistM Y₀ (slice S pos[pos.length / 2 + 1] S.length)).ret = true :=
        (isSublistM_ret_eq_true_iff _ _).mpr hsub2'
      rw [hret_eq]
      simp only [hodd', ↓reduceDIte, hok, ↓reduceIte]
      have hsub1 : Y₀ <+ slice S pos[0] pos[pos.length / 2 + 1] :=
        hmcs0.1.1.1.trans (slice_sublist_of_le S le_rfl hle_pos)
      have hres := (mcsM_correct _ _ _ ⟨hsub1, hsub2'⟩).1
      simpa [hpos_len] using hres
    · intro hnsub2
      have hnsub2' : ¬ (Y₀ <+ slice S pos[pos.length / 2 + 1] S.length) := by
        simpa [hpos_len, hY0_eq] using hnsub2
      have hok : (isSublistM Y₀ (slice S pos[pos.length / 2 + 1] S.length)).ret = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hnsub2' ((isSublistM_ret_eq_true_iff _ _).mp h))
      rw [hret_eq, ← hY0_eq]
      simp only [hodd', ↓reduceDIte, hok, Bool.false_eq_true, ↓reduceIte]

/-- Algorithm 1's output `Y` is a common subsequence of `slice S pos[0] k` and
`slice S k S.length` for some split index `k` strictly between `pos[0]` and `S.length`. -/
private theorem computeY1M_split {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    let pos := occPositions S σ
    have h0 : 0 < pos.length := by rw [length_occPositions]; omega
    let Y := (computeY1M S σ).ret
    ∃ k, pos[0] < k ∧ k < S.length ∧
      Y <+ slice S pos[0] k ∧ Y <+ slice S k S.length := by
  have hspec := computeY1M_spec hℓ
  set pos := occPositions S σ
  set e := S.count σ / 2
  have h0 : 0 < pos.length := by rw [length_occPositions]; omega
  have he : e < pos.length := by rw [length_occPositions]; omega
  rcases Nat.mod_two_eq_zero_or_one (S.count σ) with heven | hodd
  · refine ⟨pos[e], occPositions_strictMono S σ (show (⟨0, h0⟩ : Fin _) < ⟨e, he⟩ from by
        simp only [Fin.lt_def]; omega),
      occPositions_getElem_lt S σ e he, ?_, ?_⟩
    · rw [hspec.2.2.2.1 heven]; exact hspec.1.1.1
    · rw [hspec.2.2.2.1 heven]; exact hspec.1.1.2
  · have he2 : e + 1 < pos.length := by rw [length_occPositions]; omega
    by_cases hsub2 :
        (mcsM (slice S pos[0] pos[e]) (slice S pos[e] S.length) (List.replicate e σ)).ret <+
          slice S pos[e + 1] S.length
    · have hmcs2 := (hspec.2.2.2.2 hodd).1 hsub2
      exact ⟨pos[e + 1],
        occPositions_strictMono S σ (show (⟨0, h0⟩ : Fin _) < ⟨e + 1, he2⟩ from by
          simp only [Fin.lt_def]; omega),
        occPositions_getElem_lt S σ (e + 1) he2, hmcs2.1.1, hmcs2.1.2⟩
    · have hY := (hspec.2.2.2.2 hodd).2 hsub2
      exact ⟨pos[e],
        occPositions_strictMono S σ (show (⟨0, h0⟩ : Fin _) < ⟨e, he⟩ from by
          simp only [Fin.lt_def]; omega),
        occPositions_getElem_lt S σ e he, hY ▸ hspec.1.1.1, hY ▸ hspec.1.1.2⟩

/-- Output `Y` of Algorithm 1 satisfies `Y ++ Y <+ S` and contains `σ^e`. -/
theorem computeY1M_square_and_rep {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    let Y := (computeY1M S σ).ret
    Y ++ Y <+ S ∧ List.replicate (S.count σ / 2) σ <+ Y := by
  have hspec := computeY1M_spec hℓ
  rcases computeY1M_split hℓ with ⟨k, hkgt, hkS, hY1, hY2⟩
  refine ⟨?_, hspec.2.1.trans hspec.2.2.1⟩
  have happ := hY1.append hY2
  rw [slice_append_slice S (le_of_lt hkgt) (le_of_lt hkS)] at happ
  exact happ.trans (slice_sublist_self S _ S.length)

/-- Lemma 3.2 (`lemma02`): the first character of `Y` produced by Algorithm 1 is `σ`. -/
theorem lemma_3_2_first_char_eq {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    ∃ Y', (computeY1M S σ).ret = σ :: Y' := by
  have hspec := computeY1M_spec hℓ
  set pos := occPositions S σ
  set e := S.count σ / 2
  have h0 : 0 < pos.length := by rw [length_occPositions]; omega
  have he : e < pos.length := by rw [length_occPositions]; omega
  have he_pos : 0 < e := by omega
  have hrep : List.replicate e σ <+ (computeY1M S σ).ret := hspec.2.1.trans hspec.2.2.1
  rcases Nat.mod_two_eq_zero_or_one (S.count σ) with heven | hodd
  · have hY := hspec.2.2.2.1 heven
    have hi0_lt : pos[0] < S.length := occPositions_getElem_lt S σ 0 h0
    have hlt : pos[0] < pos[e] :=
      occPositions_strictMono S σ (show (⟨0, h0⟩ : Fin _) < ⟨e, he⟩ from he_pos)
    have hS0 : S[pos[0]] = σ := by
      have := occPositions_getElem_char S σ 0 h0
      rw [List.getElem?_eq_getElem hi0_lt] at this
      exact Option.some.inj this
    have hcnt : (slice S pos[0] pos[e]).count σ = e := by
      rw [count_slice_occPositions_between S σ (Nat.zero_le e) he, Nat.sub_zero]
    exact head_eq_sigma_of_sublist_slice_count hi0_lt hlt hS0 hcnt he_pos hrep
      (hY ▸ hspec.1.1.1)
  · have he2 : e + 1 < pos.length := by rw [length_occPositions]; omega
    by_cases hsub2 :
        (mcsM (slice S pos[0] pos[e]) (slice S pos[e] S.length) (List.replicate e σ)).ret <+
          slice S pos[e + 1] S.length
    · have hmcs2 := (hspec.2.2.2.2 hodd).1 hsub2
      have hi_lt : pos[e + 1] < S.length := occPositions_getElem_lt S σ (e + 1) he2
      have hSi : S[pos[e + 1]] = σ := by
        have := occPositions_getElem_char S σ (e + 1) he2
        rw [List.getElem?_eq_getElem hi_lt] at this
        exact Option.some.inj this
      have hcnt : (slice S pos[e + 1] S.length).count σ = e := by
        rw [count_slice_occPositions_from S σ he2, length_occPositions]
        omega
      exact head_eq_sigma_of_sublist_slice_count hi_lt hi_lt hSi hcnt he_pos hrep hmcs2.1.2
    · have hY := (hspec.2.2.2.2 hodd).2 hsub2
      have hi0_lt : pos[0] < S.length := occPositions_getElem_lt S σ 0 h0
      have hlt : pos[0] < pos[e] :=
        occPositions_strictMono S σ (show (⟨0, h0⟩ : Fin _) < ⟨e, he⟩ from he_pos)
      have hS0 : S[pos[0]] = σ := by
        have := occPositions_getElem_char S σ 0 h0
        rw [List.getElem?_eq_getElem hi0_lt] at this
        exact Option.some.inj this
      have hcnt : (slice S pos[0] pos[e]).count σ = e := by
        rw [count_slice_occPositions_between S σ (Nat.zero_le e) he, Nat.sub_zero]
      exact head_eq_sigma_of_sublist_slice_count hi0_lt hlt hS0 hcnt he_pos hrep
        (hY ▸ hspec.1.1.1)

/-- Unified suffix-maximality theorem for Algorithm 1: any `W` starting with `σ` such that
`Y <+ W` and `W ++ W <+ S` must equal `Y`. -/
theorem computeY1M_eq_of_head_sigma_square {S W' : List α} {σ : α} (hℓ : 2 ≤ S.count σ)
    (hYW : (computeY1M S σ).ret <+ σ :: W') (hWW : (σ :: W') ++ (σ :: W') <+ S) :
    σ :: W' = (computeY1M S σ).ret := by
  have hspec := computeY1M_spec hℓ
  set pos := occPositions S σ
  set e := S.count σ / 2
  have hpos_len : pos.length = S.count σ := length_occPositions S σ
  have h0 : 0 < pos.length := by omega
  have he : e < pos.length := by omega
  have he_pos : 0 < e := by omega
  have hWcnt : e ≤ (σ :: W').count σ := by
    have hrep : List.replicate e σ <+ σ :: W' := (hspec.2.1.trans hspec.2.2.1).trans hYW
    exact (replicate_sublist_iff_le_count _ σ e).mp hrep
  rcases double_sublist_split_at_occ hWcnt hWW with ⟨t, _, _, het, hte, hW1, hW2⟩
  rw [length_occPositions] at hte
  rcases Nat.mod_two_eq_zero_or_one (S.count σ) with heven | hodd
  · have hteq : t = e := by omega
    subst hteq
    have hY := hspec.2.2.2.1 heven
    rw [hY] at hYW ⊢
    exact hspec.1.2 (σ :: W') ⟨hW1, hW2⟩ hYW
  · have ht_cases : t = e ∨ t = e + 1 := by omega
    set Y₀ := (mcsM (slice S pos[0] pos[e]) (slice S pos[e] S.length) (List.replicate e σ)).ret
    rcases ht_cases with rfl | rfl
    · have hY0W : Y₀ <+ σ :: W' := hspec.2.2.1.trans hYW
      have hWeq : σ :: W' = Y₀ := hspec.1.2 (σ :: W') ⟨hW1, hW2⟩ hY0W
      have hlen1 : Y₀.length ≤ (computeY1M S σ).ret.length := hspec.2.2.1.length_le
      have hlen2 : (computeY1M S σ).ret.length ≤ Y₀.length := by
        simpa [hWeq] using hYW.length_le
      exact hWeq.trans (hspec.2.2.1.eq_of_length (le_antisymm hlen1 hlen2))
    · have hY0_sub2 : Y₀ <+ slice S pos[e + 1] S.length :=
        (hspec.2.2.1.trans hYW).trans hW2
      have hmcs2 := (hspec.2.2.2.2 hodd).1 hY0_sub2
      exact hmcs2.2 (σ :: W') ⟨hW1, hW2⟩ hYW

/-- Lemma 3.3 (`lemma03`): any square subsequence `ZZ` of `S` containing `X₁ = YY` is not
right-extendable. -/
theorem lemma_3_3_not_rightExtendable {S Z : List α} {σ : α} (hℓ : 2 ≤ S.count σ)
    (hX1Z : (computeX1M S σ).ret <+ Z ++ Z) :
    ¬ IsRightExtendable S Z := by
  rintro ⟨y, hZy⟩
  have hY_sub_Z : (computeY1M S σ).ret <+ Z := by
    rw [lemma_3_1_sublist_double_iff]
    simpa [computeX1M] using hX1Z
  have hYy : ((computeY1M S σ).ret ++ [y]) ++ ((computeY1M S σ).ret ++ [y]) <+ S :=
    ((lemma_3_1_sublist_double_iff _ _).mp (hY_sub_Z.append (List.Sublist.refl [y]))).trans hZy
  rcases lemma_3_2_first_char_eq hℓ with ⟨Y', hYeq⟩
  have hYW : (computeY1M S σ).ret <+ σ :: (Y' ++ [y]) := by
    rw [hYeq]
    exact List.Sublist.cons_cons σ (List.sublist_append_left Y' [y])
  have hWW : (σ :: (Y' ++ [y])) ++ (σ :: (Y' ++ [y])) <+ S := by
    simpa [hYeq] using hYy
  have heq := computeY1M_eq_of_head_sigma_square hℓ hYW hWW
  have hlen := congrArg List.length heq
  rw [hYeq] at hlen
  simp at hlen

/-- Lemma 3.4 (`lemma04`): `X₁ = YY` produced by Algorithm 1 is not inner-extendable. -/
theorem lemma_3_4_not_innerExtendable {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    ¬ IsInnerExtendable S (computeY1M S σ).ret := by
  rintro ⟨y, Y₁, Y₂, hYeq, hY1ne, _, hsub⟩
  rcases lemma_3_2_first_char_eq hℓ with ⟨Y', hY'⟩
  rcases List.exists_cons_of_ne_nil hY1ne with ⟨c, Y₁', rfl⟩
  have hcσ : c = σ := by
    have := congrArg List.head? (hY'.symm.trans hYeq)
    simpa using this.symm
  rw [hcσ] at hYeq hsub
  have hYW : (computeY1M S σ).ret <+ σ :: (Y₁' ++ [y] ++ Y₂) := by
    rw [hYeq]
    simp only [List.cons_append]
    refine List.Sublist.cons_cons σ ?_
    rw [List.append_assoc]
    exact List.Sublist.append (List.Sublist.refl Y₁') (List.sublist_cons_self y Y₂)
  have hWW : (σ :: (Y₁' ++ [y] ++ Y₂)) ++ (σ :: (Y₁' ++ [y] ++ Y₂)) <+ S := by
    simpa [List.cons_append] using hsub
  have heq := computeY1M_eq_of_head_sigma_square hℓ hYW hWW
  have hlen := congrArg List.length heq
  rw [hYeq] at hlen
  simp at hlen

/-- Key structural consequence of Lemmas 3.1–3.4 (paper L380 / L441 / L476): any `Z` with
`Y <+ Z` and `Z ++ Z <+ S` satisfies `Z = Z₁ ++ Y` for some prefix `Z₁`. -/
theorem suffix_of_square_containing_Y1 {S Z : List α} {σ : α} (hℓ : 2 ≤ S.count σ)
    (hYZ : (computeY1M S σ).ret <+ Z) (hZZ : Z ++ Z <+ S) :
    ∃ Z₁, Z = Z₁ ++ (computeY1M S σ).ret := by
  rcases lemma_3_2_first_char_eq hℓ with ⟨Y', hYeq⟩
  rw [hYeq] at hYZ
  rcases split_at_first_match_sigma hYZ with ⟨Z₁, U', hZeq, hYU⟩
  have hUU : (σ :: U') ++ (σ :: U') <+ S := by
    have hUZ : σ :: U' <+ Z := hZeq ▸ List.sublist_append_right Z₁ (σ :: U')
    exact ((lemma_3_1_sublist_double_iff _ _).mp hUZ).trans hZZ
  have hUeq : σ :: U' = (computeY1M S σ).ret :=
    computeY1M_eq_of_head_sigma_square hℓ (hYeq ▸ hYU) hUU
  exact ⟨Z₁, hUeq ▸ hZeq⟩

/-- Running time of Algorithm 1 (`computeY1M`): `O(n log n)`. -/
theorem computeY1M_time_le (S : List α) (σ : α) :
    (computeY1M S σ).time ≤ 68 * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  unfold computeY1M
  simp only [TimeM.time_bind, occPositionsM_time, occPositionsM_ret]
  set n := S.length
  set L := Nat.clog 2 (n + 1)
  by_cases h2 : 2 ≤ (occPositions S σ).length
  · simp only [h2, ↓reduceDIte, TimeM.time_bind]
    have h0 : 0 < (occPositions S σ).length := by omega
    have he : (occPositions S σ).length / 2 < (occPositions S σ).length := by omega
    have hcomm0 : IsCommonSubseq
        (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2])
        (slice S (occPositions S σ)[(occPositions S σ).length / 2] S.length)
        (List.replicate ((occPositions S σ).length / 2) σ) := by
      constructor
      · rw [replicate_sublist_iff_le_count,
          count_slice_occPositions_between S σ (Nat.zero_le _) he, Nat.sub_zero]
      · rw [replicate_sublist_iff_le_count, count_slice_occPositions_from S σ he]
        omega
    have hlen_sum0 :
        (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2]).length +
        (slice S (occPositions S σ)[(occPositions S σ).length / 2] S.length).length ≤ n := by
      have hle1 : (occPositions S σ)[0] ≤ (occPositions S σ)[(occPositions S σ).length / 2] :=
        (occPositions_strictMono S σ).monotone
          (show (⟨0, h0⟩ : Fin _) ≤ ⟨(occPositions S σ).length / 2, he⟩ from Nat.zero_le _)
      have hle2 : (occPositions S σ)[(occPositions S σ).length / 2] ≤ n :=
        le_of_lt (occPositions_getElem_lt S σ _ he)
      rw [length_slice_of_le S hle2, length_slice_of_le S le_rfl]
      omega
    have ht0 :
        (mcsM (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2])
          (slice S (occPositions S σ)[(occPositions S σ).length / 2] S.length)
          (List.replicate ((occPositions S σ).length / 2) σ)).time ≤
        32 * (n + 1) * (L + 1) := by
      refine le_trans (mcsM_time_le _ _ _ hcomm0) ?_
      have hc : Nat.clog 2 (
          (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2]).length +
          (slice S (occPositions S σ)[(occPositions S σ).length / 2] S.length).length + 1) ≤ L :=
        Nat.clog_monotone 2 (Nat.add_le_add_right hlen_sum0 1)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.add_le_add_right hlen_sum0 1))
        (Nat.add_le_add_right hc 1)
    by_cases hodd : (occPositions S σ).length % 2 = 1
    · simp only [hodd, ↓reduceDIte, TimeM.time_bind]
      have he2 : (occPositions S σ).length / 2 + 1 < (occPositions S σ).length := by omega
      let Y₀ :=
        (mcsM (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2])
          (slice S (occPositions S σ)[(occPositions S σ).length / 2] n)
          (List.replicate ((occPositions S σ).length / 2) σ)).ret
      have hsub_time :
          (isSublistM Y₀
            (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n)).time ≤
            n + 1 := by
        refine le_trans (isSublistM_time_le _ _) ?_
        have hle :=
          (slice_sublist_self S
            (occPositions S σ)[(occPositions S σ).length / 2 + 1] n).length_le
        omega
      by_cases hok :
          (isSublistM Y₀
            (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n)).ret =
            true
      · dsimp only [Y₀] at hok
        simp only [hok, ↓reduceIte]
        have hY0_sub2 :
            Y₀ <+ slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n :=
          (isSublistM_ret_eq_true_iff _ _).mp hok
        have hle_pos : (occPositions S σ)[(occPositions S σ).length / 2] ≤
            (occPositions S σ)[(occPositions S σ).length / 2 + 1] :=
          (occPositions_strictMono S σ).monotone
            (show (⟨(occPositions S σ).length / 2, he⟩ : Fin _) ≤
              ⟨(occPositions S σ).length / 2 + 1, he2⟩ from Nat.le_succ _)
        have hY0_sub1 : Y₀ <+
            slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2 + 1] :=
          (mcsM_correct _ _ _ hcomm0).1.1.1.trans (slice_sublist_of_le S le_rfl hle_pos)
        have hlen_sum2 :
            (slice S (occPositions S σ)[0]
              (occPositions S σ)[(occPositions S σ).length / 2 + 1]).length +
            (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n).length ≤ n := by
          have hle1 : (occPositions S σ)[0] ≤
              (occPositions S σ)[(occPositions S σ).length / 2 + 1] :=
            (occPositions_strictMono S σ).monotone
              (show (⟨0, h0⟩ : Fin _) ≤ ⟨(occPositions S σ).length / 2 + 1, he2⟩ from Nat.zero_le _)
          have hle2 : (occPositions S σ)[(occPositions S σ).length / 2 + 1] ≤ n :=
            le_of_lt (occPositions_getElem_lt S σ _ he2)
          rw [length_slice_of_le S hle2, length_slice_of_le S le_rfl]
          omega
        have ht2 :
            (mcsM
              (slice S (occPositions S σ)[0] (occPositions S σ)[(occPositions S σ).length / 2 + 1])
              (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n) Y₀).time ≤
            32 * (n + 1) * (L + 1) := by
          refine le_trans (mcsM_time_le _ _ _ ⟨hY0_sub1, hY0_sub2⟩) ?_
          have hc : Nat.clog 2 (
              (slice S (occPositions S σ)[0]
                (occPositions S σ)[(occPositions S σ).length / 2 + 1]).length +
              (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n).length +
                1) ≤ L :=
            Nat.clog_monotone 2 (Nat.add_le_add_right hlen_sum2 1)
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.add_le_add_right hlen_sum2 1))
            (Nat.add_le_add_right hc 1)
        have hlin : (n + 1) + (n + 1) ≤ 4 * (n + 1) * (L + 1) := by nlinarith
        linarith
      · have hf :
            (isSublistM Y₀
              (slice S (occPositions S σ)[(occPositions S σ).length / 2 + 1] n)).ret =
              false :=
          Bool.eq_false_iff.mpr hok
        dsimp only [Y₀] at hf
        simp only [hf, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
        have hlin : (n + 1) + (n + 1) ≤ 4 * (n + 1) * (L + 1) := by nlinarith
        linarith
    · simp only [hodd, ↓reduceDIte, TimeM.time_pure]
      have hlin : n + 1 ≤ 4 * (n + 1) * (L + 1) := by nlinarith
      linarith
  · simp only [h2, ↓reduceDIte, TimeM.time_pure]
    nlinarith

end Algorithm1

section Algorithm2

variable {α : Type} [LinearOrder α]

/-- Algorithm 2 (`Approx2`, lines 3–11): given `Y` from Algorithm 1, computes the half-square `Z`
of the maximal square subsequence `X₂ = ZZ`. -/
def computeZ2M (S : List α) (σ : α) (Y : List α) : TimeM ℕ (List α) := do
  let pos ← occPositionsM S σ
  let ℓ := pos.length
  if h : 2 ≤ ℓ then
    have h0 : 0 < pos.length := by omega
    let i₁ := pos[0]
    let j₁_opt ← leftmostAnchorM S Y i₁
    let j₁ := j₁_opt.getD 0
    let Z₀ ← mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y
    if hodd : ℓ % 2 = 1 then
      have h1 : 1 < pos.length := by omega
      let i₂ := pos[1]
      let j₂_opt ← leftmostAnchorM S Y i₂
      let j₂ := j₂_opt.getD 0
      let ok ← isSublistM Z₀ (S.drop (j₂ + 1))
      if ok then
        mcsM (S.take (j₂ + 1)) (S.drop (j₂ + 1)) Z₀
      else
        return Z₀
    else
      return Z₀
  else
    return []

/-- Full Section 3 pipeline (Algorithms 1 + 2) for a chosen letter `σ` appearing at least twice
in `S`: returns `X₂ = Z ++ Z`. -/
def computeX2M (S : List α) (σ : α) : TimeM ℕ (List α) := do
  let Y ← computeY1M S σ
  let Z ← computeZ2M S σ Y
  TimeM.tick Z.length
  return Z ++ Z

/-- Full Section 3 algorithm for an arbitrary string `S` of length `n`: finds a letter appearing
at least twice (returning `[]` if none exists), then runs Algorithms 1 and 2. -/
def computeMaximalSquareSubseqM (S : List α) : TimeM ℕ (List α) := do
  let opt ← findRepeatedLetterM 2 S
  match opt with
  | none => return []
  | some σ => computeX2M S σ

private theorem anchor_j1_exists_and_common {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    let pos := occPositions S σ
    have h0 : 0 < pos.length := by rw [length_occPositions]; omega
    let Y := (computeY1M S σ).ret
    ∃ j₁, leftmostAnchor S Y pos[0] = some j₁ ∧
      IsCommonSubseq (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y := by
  set pos := occPositions S σ
  have h0 : 0 < pos.length := by rw [length_occPositions]; omega
  set Y := (computeY1M S σ).ret
  have hi0_lt : pos[0] < S.length := occPositions_getElem_lt S σ 0 h0
  rcases computeY1M_split hℓ with ⟨k, hkgt, hkS, hY1, hY2⟩
  change pos[0] < k at hkgt
  have hY_drop : Y <+ S.drop pos[0] := by
    rw [← slice_length_end]
    exact hY1.trans (slice_sublist_of_le S le_rfl (le_of_lt hkS))
  cases hj₁ : leftmostAnchor S Y pos[0] with
  | none => exact absurd hY_drop ((leftmostAnchor_eq_none_iff S Y hi0_lt).mp hj₁)
  | some j₁ =>
    rcases (leftmostAnchor_eq_some_iff S Y hi0_lt).mp hj₁ with ⟨h1, h2, hY_slice, hmin⟩
    have hj1_lt_k : j₁ < k := by
      by_contra hge
      have hkm1 : k - 1 < j₁ := by omega
      have hkm1_ge : pos[0] ≤ k - 1 := by omega
      have hsub' : Y <+ slice S pos[0] ((k - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
      exact hmin (k - 1) hkm1_ge hkm1 hsub'
    refine ⟨j₁, hj₁, ?_, ?_⟩
    · exact hY_slice.trans
        (by rw [← slice_zero]; exact slice_sublist_of_le S (Nat.zero_le _) le_rfl)
    · rw [← slice_length_end]
      exact hY2.trans (slice_sublist_of_le S (by omega) le_rfl)

private theorem anchor_j2_exists_and_le {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ)
    (hodd : S.count σ % 2 = 1) :
    let pos := occPositions S σ
    have h0 : 0 < pos.length := by rw [length_occPositions]; omega
    have h1 : 1 < pos.length := by rw [length_occPositions]; omega
    let Y := (computeY1M S σ).ret
    ∃ j₁ j₂, leftmostAnchor S Y pos[0] = some j₁ ∧
      leftmostAnchor S Y pos[1] = some j₂ ∧ j₁ ≤ j₂ := by
  set pos := occPositions S σ
  have h0 : 0 < pos.length := by rw [length_occPositions]; omega
  have h1 : 1 < pos.length := by rw [length_occPositions]; omega
  set Y := (computeY1M S σ).ret
  rcases anchor_j1_exists_and_common hℓ with ⟨j₁, hj₁, _, hY_drop1⟩
  have hi0_lt : pos[0] < S.length := occPositions_getElem_lt S σ 0 h0
  have hi1_lt : pos[1] < S.length := occPositions_getElem_lt S σ 1 h1
  have hj1_ge : pos[0] ≤ j₁ := ((leftmostAnchor_eq_some_iff S Y hi0_lt).mp hj₁).1
  rcases lemma_3_2_first_char_eq hℓ with ⟨Y', hYeq⟩
  have hY_drop_i2 : Y <+ S.drop pos[1] := by
    have hYeq' : Y = σ :: Y' := hYeq
    rw [hYeq] at hY_drop1
    rw [hYeq']
    rcases exists_drop_of_cons_sublist hY_drop1 with ⟨d, hd, hget, hsub⟩
    rw [List.length_drop] at hd
    rw [List.getElem_drop] at hget
    rw [List.drop_drop] at hsub
    set idx := j₁ + 1 + d
    have hidx_lt : idx < S.length := by omega
    have hidx_mem : idx ∈ occPositions S σ :=
      (mem_occPositions_iff S σ idx).mpr ⟨hidx_lt, by rw [List.getElem?_eq_getElem hidx_lt, hget]⟩
    rw [List.mem_iff_getElem] at hidx_mem
    rcases hidx_mem with ⟨t, ht, ht_eq⟩
    have ht_pos : 1 ≤ t := by
      by_contra hlt
      have ht0 : t = 0 := by omega
      subst ht0
      have hj1_ge' : (occPositions S σ)[0] ≤ j₁ := hj1_ge
      omega
    have hpos1_le : pos[1] ≤ idx := by
      rw [← ht_eq]
      exact (occPositions_strictMono S σ).monotone (show (⟨1, h1⟩ : Fin _) ≤ ⟨t, ht⟩ from ht_pos)
    rw [← slice_length_end] at hsub ⊢
    exact hsub.trans (slice_sublist_of_le S hpos1_le le_rfl)
  cases hj₂ : leftmostAnchor S Y pos[1] with
  | none => exact absurd hY_drop_i2 ((leftmostAnchor_eq_none_iff S Y hi1_lt).mp hj₂)
  | some j₂ =>
    refine ⟨j₁, j₂, hj₁, hj₂, ?_⟩
    rcases (leftmostAnchor_eq_some_iff S Y hi1_lt).mp hj₂ with ⟨hi1_j2, _, hY_s2, _⟩
    rcases (leftmostAnchor_eq_some_iff S Y hi0_lt).mp hj₁ with ⟨_, _, _, hmin1⟩
    have hi01 : pos[0] ≤ pos[1] :=
      (occPositions_strictMono S σ).monotone (show (⟨0, h0⟩ : Fin _) ≤ ⟨1, h1⟩ from Nat.zero_le 1)
    have hY_s1 : Y <+ slice S pos[0] (j₂ + 1) :=
      hY_s2.trans (slice_sublist_of_le S hi01 le_rfl)
    by_contra hlt
    exact hmin1 j₂ (le_trans hi01 hi1_j2) (by omega) hY_s1

private theorem computeZ2M_spec {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    let pos := occPositions S σ
    have h0 : 0 < pos.length := by rw [length_occPositions]; omega
    let Y := (computeY1M S σ).ret
    let Z := (computeZ2M S σ Y).ret
    ∃ j₁, leftmostAnchor S Y pos[0] = some j₁ ∧
      let Z₀ := (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret
      IsMaximalCommonSubseq (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Z₀ ∧
      Y <+ Z₀ ∧ Z₀ <+ Z ∧
      Z ++ Z <+ S ∧
      (S.count σ % 2 = 0 → Z = Z₀) ∧
      (∀ hodd : S.count σ % 2 = 1,
        have h1 : 1 < pos.length := by rw [length_occPositions]; omega
        ∃ j₂, leftmostAnchor S Y pos[1] = some j₂ ∧
          (Z₀ <+ S.drop (j₂ + 1) →
            IsMaximalCommonSubseq (S.take (j₂ + 1)) (S.drop (j₂ + 1)) Z) ∧
          (¬ (Z₀ <+ S.drop (j₂ + 1)) → Z = Z₀)) := by
  set pos := occPositions S σ
  have hpos_len : pos.length = S.count σ := length_occPositions S σ
  have h2 : 2 ≤ pos.length := by omega
  set Y := (computeY1M S σ).ret
  rcases anchor_j1_exists_and_common hℓ with ⟨j₁, hj₁, hcomm1⟩
  have hmcs1 := mcsM_correct _ _ _ hcomm1
  set Z₀ := (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret
  have hret_eq : (computeZ2M S σ Y).ret =
      if hodd : pos.length % 2 = 1 then
        let j₂ := (leftmostAnchor S Y pos[1]).getD 0
        if (isSublistM Z₀ (S.drop (j₂ + 1))).ret then
          (mcsM (S.take (j₂ + 1)) (S.drop (j₂ + 1)) Z₀).ret
        else Z₀
      else Z₀ := by
    unfold computeZ2M
    simp only [TimeM.ret_bind, occPositionsM_ret]
    have h2' : 2 ≤ (occPositions S σ).length := h2
    simp only [h2', ↓reduceDIte, TimeM.ret_bind, leftmostAnchorM_ret]
    have hj₁' : leftmostAnchor S Y (occPositions S σ)[0] = some j₁ := hj₁
    simp only [hj₁', Option.getD_some]
    by_cases hodd : pos.length % 2 = 1
    · have hodd' : (occPositions S σ).length % 2 = 1 := hodd
      simp only [hodd, hodd', ↓reduceDIte, TimeM.ret_bind, leftmostAnchorM_ret]
      set j₂ := (leftmostAnchor S Y pos[1]).getD 0
      by_cases hok : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = true
      · have hok' : (isSublistM (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret
            (S.drop (j₂ + 1))).ret = true := hok
        simp only [hok, hok', ↓reduceIte]
        rfl
      · have hf : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = false := Bool.eq_false_iff.mpr hok
        have hf' : (isSublistM (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret
            (S.drop (j₂ + 1))).ret = false := hf
        simp only [hf, hf', Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        rfl
    · have hodd' : ¬ ((occPositions S σ).length % 2 = 1) := hodd
      simp only [hodd, hodd', ↓reduceDIte, TimeM.ret_pure]
      rfl
  refine ⟨j₁, hj₁, hmcs1.1, hmcs1.2, ?_, ?_, ?_, ?_⟩
  · rw [hret_eq]
    by_cases hodd : pos.length % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      have hodd' : S.count σ % 2 = 1 := by omega
      rcases anchor_j2_exists_and_le hℓ hodd' with ⟨j₁', j₂, hj₁', hj₂, hj12⟩
      have hjeq : j₁' = j₁ := Option.some.inj (hj₁'.symm.trans hj₁)
      subst hjeq
      have hj₂' : leftmostAnchor S Y pos[1] = some j₂ := hj₂
      simp only [hj₂', Option.getD_some]
      by_cases hok : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = true
      · simp only [hok, ↓reduceIte]
        have hZ0_sub2 : Z₀ <+ S.drop (j₂ + 1) := (isSublistM_ret_eq_true_iff _ _).mp hok
        have hZ0_sub1 : Z₀ <+ S.take (j₂ + 1) := by
          rw [← slice_zero]
          exact hmcs1.1.1.1.trans
            (by rw [← slice_zero]; exact slice_sublist_of_le S le_rfl (by omega))
        exact (mcsM_correct _ _ _ ⟨hZ0_sub1, hZ0_sub2⟩).2
      · have hf : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = false := Bool.eq_false_iff.mpr hok
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact List.Sublist.refl Z₀
    · simp only [hodd, ↓reduceDIte]
      exact List.Sublist.refl Z₀
  · rw [hret_eq]
    by_cases hodd : pos.length % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      have hodd' : S.count σ % 2 = 1 := by omega
      rcases anchor_j2_exists_and_le hℓ hodd' with ⟨j₁', j₂, hj₁', hj₂, hj12⟩
      have hjeq : j₁' = j₁ := Option.some.inj (hj₁'.symm.trans hj₁)
      subst hjeq
      have hj₂' : leftmostAnchor S Y pos[1] = some j₂ := hj₂
      simp only [hj₂', Option.getD_some]
      by_cases hok : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = true
      · simp only [hok, ↓reduceIte]
        have hZ0_sub2 : Z₀ <+ S.drop (j₂ + 1) := (isSublistM_ret_eq_true_iff _ _).mp hok
        have hZ0_sub1 : Z₀ <+ S.take (j₂ + 1) := by
          rw [← slice_zero]
          exact hmcs1.1.1.1.trans
            (by rw [← slice_zero]; exact slice_sublist_of_le S le_rfl (by omega))
        have hmcs2 := (mcsM_correct _ _ _ ⟨hZ0_sub1, hZ0_sub2⟩).1
        have happ := hmcs2.1.1.append hmcs2.1.2
        rwa [List.take_append_drop] at happ
      · have hf : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = false := Bool.eq_false_iff.mpr hok
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have happ := hmcs1.1.1.1.append hmcs1.1.1.2
        rwa [List.take_append_drop] at happ
    · simp only [hodd, ↓reduceDIte]
      have happ := hmcs1.1.1.1.append hmcs1.1.1.2
      rwa [List.take_append_drop] at happ
  · intro heven
    rw [hret_eq]
    have hnot : ¬ (pos.length % 2 = 1) := by omega
    simp only [hnot, ↓reduceDIte]
    rfl
  · intro hodd
    have hodd' : pos.length % 2 = 1 := by omega
    rcases anchor_j2_exists_and_le hℓ hodd with ⟨j₁', j₂, hj₁', hj₂, hj12⟩
    have hjeq : j₁' = j₁ := Option.some.inj (hj₁'.symm.trans hj₁)
    subst hjeq
    have hj₂' : leftmostAnchor S Y pos[1] = some j₂ := hj₂
    refine ⟨j₂, hj₂, ?_, ?_⟩
    · intro hsub2
      have hok : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = true :=
        (isSublistM_ret_eq_true_iff _ _).mpr hsub2
      rw [hret_eq]
      simp only [hodd', ↓reduceDIte, hj₂', Option.getD_some, hok, ↓reduceIte]
      have hZ0_sub1 : Z₀ <+ S.take (j₂ + 1) := by
        rw [← slice_zero]
        exact hmcs1.1.1.1.trans
          (by rw [← slice_zero]; exact slice_sublist_of_le S le_rfl (by omega))
      exact (mcsM_correct _ _ _ ⟨hZ0_sub1, hsub2⟩).1
    · intro hnsub2
      have hf : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hnsub2 ((isSublistM_ret_eq_true_iff _ _).mp h))
      rw [hret_eq]
      simp only [hodd', ↓reduceDIte, hj₂', Option.getD_some, hf, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Core maximality theorem for Algorithm 2: for any `W` containing `Z` with `W ++ W <+ S`,
`W = Z`. -/
theorem computeZ2M_maximal {S W : List α} {σ : α} (hℓ : 2 ≤ S.count σ)
    (hZW : (computeZ2M S σ (computeY1M S σ).ret).ret <+ W) (hWW : W ++ W <+ S) :
    W = (computeZ2M S σ (computeY1M S σ).ret).ret := by
  set pos := occPositions S σ
  set e := S.count σ / 2
  have hpos_len : pos.length = S.count σ := length_occPositions S σ
  have h0 : 0 < pos.length := by omega
  set Y := (computeY1M S σ).ret
  set Z := (computeZ2M S σ Y).ret
  rcases computeZ2M_spec hℓ with ⟨j₁, hj₁, hmcs1, hYZ₀, hZ₀Z, _, heven_eq, hodd_spec⟩
  have hYW : Y <+ W := (hYZ₀.trans hZ₀Z).trans hZW
  rcases suffix_of_square_containing_Y1 hℓ hYW hWW with ⟨W₁, hWeq⟩
  rcases lemma_3_2_first_char_eq hℓ with ⟨Y', hYeq⟩
  have hYcnt : e ≤ Y.count σ :=
    (replicate_sublist_iff_le_count Y σ e).mp (computeY1M_square_and_rep hℓ).2
  -- Split `W ++ W = (W₁ ++ (σ :: Y')) ++ W <+ S`
  have hWW' : (W₁ ++ (σ :: Y')) ++ W <+ S := by
    have : W = W₁ ++ (σ :: Y') := by rwa [← hYeq]
    conv_lhs => rw [← this]
    exact hWW
  rcases append_sublist_split hWW' with ⟨U, V, hUV, hU_sub, hV_sub⟩
  rcases append_sublist_split hU_sub with ⟨U₁, U₂, hUeq, hW1U1, hYU2⟩
  rcases exists_drop_of_cons_sublist hYU2 with ⟨d, hd, hU2d, hY_drop⟩
  set p := U₁.length + d
  have hlenS : S.length = U.length + V.length := by rw [hUV, List.length_append]
  have hlenU : U.length = U₁.length + U₂.length := by rw [hUeq, List.length_append]
  have hp_lt : p < S.length := by omega
  have hSp : S[p] = σ := by
    have h1 : S[p] = ((U₁ ++ U₂) ++ V)[p]'(by
        rw [List.length_append, List.length_append]; omega) := by
      congr 1; rw [hUV, hUeq]
    rw [List.getElem_append_left (by rw [List.length_append]; omega)] at h1
    rw [List.getElem_append_right (by omega : U₁.length ≤ p)] at h1
    have hsub : p - U₁.length = d := by omega
    simp only [hsub] at h1
    exact h1.trans hU2d
  have hp_mem : p ∈ pos :=
    (mem_occPositions_iff S σ p).mpr ⟨hp_lt, by rw [List.getElem?_eq_getElem hp_lt, hSp]⟩
  rw [List.mem_iff_getElem] at hp_mem
  rcases hp_mem with ⟨t, ht, htp⟩
  -- Count σ's in `S.drop p`: at least `2 * e`, so `t = 0` (if ℓ even) or `t ∈ {0, 1}` (if ℓ odd)
  have hdrop_p : Y ++ Y <+ slice S p S.length := by
    rw [slice_length_end, hUV, hUeq, List.append_assoc, List.drop_append]
    rw [List.drop_eq_nil_of_le (by omega : U₁.length ≤ p), List.nil_append]
    rw [List.drop_append]
    have hsub1 : p - U₁.length = d := by omega
    have hsub2 : d - U₂.length = 0 := by omega
    rw [hsub1, hsub2, List.drop_zero]
    exact (hYeq ▸ hY_drop).append (hYW.trans hV_sub)
  have hcnt_from : 2 * e ≤ (slice S pos[t] S.length).count σ := by
    rw [htp]
    have h1 := hdrop_p.count_le σ
    rw [List.count_append] at h1
    omega
  rw [count_slice_occPositions_from S σ ht, hpos_len] at hcnt_from
  -- Also `W₁ <+ S.take p`, `Y <+ slice S p U.length`, `W <+ S.drop U.length`
  have hW1_take : W₁ <+ S.take p := by
    have hpref : U₁ <+ S.take p := by
      rw [hUV, hUeq, List.append_assoc, List.take_append]
      rw [List.take_of_length_le (by omega : U₁.length ≤ p)]
      exact List.sublist_append_left U₁ _
    exact hW1U1.trans hpref
  have hY_in_pU : Y <+ slice S p U.length := by
    have hEq : slice S p U.length = U₂.drop d := by
      rw [hUV, slice_append_left U V le_rfl, hUeq, List.length_append,
        slice_append_right U₁ U₂ d U₂.length, slice_length_end]
    rw [hEq, show Y = σ :: Y' from hYeq]
    exact hY_drop
  have hW_dropU : W <+ S.drop U.length := by
    rw [hUV, List.drop_left]
    exact hV_sub
  have hU_gt_p : p < U.length := by omega
  have hcomm_at : ∀ (j : ℕ), leftmostAnchor S Y p = some j →
      IsCommonSubseq (S.take (j + 1)) (S.drop (j + 1)) W := by
    intro j hj
    rcases (leftmostAnchor_eq_some_iff S Y hp_lt).mp hj with ⟨hpj, hjS, hY_pj, hminj⟩
    have hj_lt_U : j < U.length := by
      by_contra hge
      have hUm1_lt : U.length - 1 < j := by omega
      have hUm1_ge : p ≤ U.length - 1 := by omega
      have hsub' : Y <+ slice S p ((U.length - 1) + 1) := by
        rwa [Nat.sub_add_cancel (by omega)]
      exact hminj (U.length - 1) hUm1_ge hUm1_lt hsub'
    constructor
    · rw [hWeq]
      have hsplit_j : S.take (j + 1) = S.take p ++ slice S p (j + 1) := by
        rw [← slice_zero, ← slice_zero, slice_append_slice S (Nat.zero_le p) (by omega)]
      rw [hsplit_j]
      exact hW1_take.append hY_pj
    · rw [← slice_length_end]
      have hW_dropU' : W <+ slice S U.length S.length := by rwa [slice_length_end]
      exact hW_dropU'.trans (slice_sublist_of_le S (by omega) le_rfl)
  rcases Nat.mod_two_eq_zero_or_one (S.count σ) with heven | hodd
  · have ht0 : t = 0 := by omega
    subst ht0
    have hcommW := hcomm_at j₁ (htp ▸ hj₁)
    have hZeq : Z = (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret := heven_eq heven
    rw [hZeq] at hZW ⊢
    exact hmcs1.2 W hcommW hZW
  · have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · have hcommW := hcomm_at j₁ (htp ▸ hj₁)
      have hWeqZ0 := hmcs1.2 W hcommW (hZ₀Z.trans hZW)
      exact hWeqZ0.trans (hZ₀Z.eq_of_length (le_antisymm hZ₀Z.length_le (hWeqZ0 ▸ hZW.length_le)))
    · rcases hodd_spec hodd with ⟨j₂, hj₂, hmcs2_if, _⟩
      have hcommW := hcomm_at j₂ (htp ▸ hj₂)
      have hZ0_sub2 : (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret <+ S.drop (j₂ + 1) :=
        (hZ₀Z.trans hZW).trans hcommW.2
      exact (hmcs2_if hZ0_sub2).2 W hcommW hZW

/-- Lemma 3.5 (`lemma05`): the sequence `X₂ = ZZ` produced by Algorithm 2 is not
left-extendable. -/
theorem lemma_3_5_not_leftExtendable {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    ¬ IsLeftExtendable S (computeZ2M S σ (computeY1M S σ).ret).ret := by
  rintro ⟨y, hy⟩
  set Z := (computeZ2M S σ (computeY1M S σ).ret).ret
  have heq : y :: Z = Z := computeZ2M_maximal hℓ (List.sublist_cons_self y Z) hy
  have hlen := congrArg List.length heq
  simp at hlen

/-- Lemma 3.6 (`lemma06`): the sequence `X₂ = ZZ` produced by Algorithm 2 is not
inner-extendable. -/
theorem lemma_3_6_not_innerExtendable {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    ¬ IsInnerExtendable S (computeZ2M S σ (computeY1M S σ).ret).ret := by
  rintro ⟨y, Z₁, Z₂, hZeq, _, _, hy⟩
  set Z := (computeZ2M S σ (computeY1M S σ).ret).ret
  have hsub : Z <+ Z₁ ++ [y] ++ Z₂ := by
    rw [hZeq, List.append_assoc]
    exact List.Sublist.append (List.Sublist.refl Z₁) (List.sublist_cons_self y Z₂)
  have heq : Z₁ ++ [y] ++ Z₂ = Z := computeZ2M_maximal hℓ hsub hy
  have hlen := congrArg List.length heq
  rw [hZeq] at hlen
  simp at hlen

/-- Running time of Algorithm 2 (`computeZ2M`): `O(n log n)`. -/
theorem computeZ2M_time_le {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    (computeZ2M S σ (computeY1M S σ).ret).time ≤
      70 * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  unfold computeZ2M
  simp only [TimeM.time_bind, occPositionsM_time, occPositionsM_ret]
  set n := S.length
  set L := Nat.clog 2 (n + 1)
  have hpos_len : (occPositions S σ).length = S.count σ := length_occPositions S σ
  have h2 : 2 ≤ (occPositions S σ).length := by omega
  set Y := (computeY1M S σ).ret
  rcases anchor_j1_exists_and_common hℓ with ⟨j₁, hj₁, hcomm1⟩
  have hj₁' : leftmostAnchor S Y (occPositions S σ)[0] = some j₁ := hj₁
  simp only [h2, ↓reduceDIte, TimeM.time_bind, leftmostAnchorM_ret, hj₁', Option.getD_some]
  have ht_anc1 : (leftmostAnchorM S Y (occPositions S σ)[0]).time ≤ n + 1 :=
    leftmostAnchorM_time_le S Y (occPositions S σ)[0]
  have hlen1 : (S.take (j₁ + 1)).length + (S.drop (j₁ + 1)).length = n := by
    rw [← List.length_append, List.take_append_drop]
  have ht_mcs1 : (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).time ≤
      32 * (n + 1) * (L + 1) := by
    have ht := mcsM_time_le (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y hcomm1
    rw [hlen1] at ht
    exact ht
  by_cases hodd : (occPositions S σ).length % 2 = 1
  · simp only [hodd, ↓reduceDIte, TimeM.time_bind, leftmostAnchorM_ret]
    have hodd' : S.count σ % 2 = 1 := by omega
    rcases anchor_j2_exists_and_le hℓ hodd' with ⟨j₁', j₂, hj₁', hj₂, hj12⟩
    have hjeq : j₁' = j₁ := Option.some.inj (hj₁'.symm.trans hj₁)
    rw [hjeq] at hj12
    have hj₂' : leftmostAnchor S Y (occPositions S σ)[1] = some j₂ := hj₂
    simp only [hj₂', Option.getD_some]
    let Z₀ := (mcsM (S.take (j₁ + 1)) (S.drop (j₁ + 1)) Y).ret
    have ht_anc2 : (leftmostAnchorM S Y (occPositions S σ)[1]).time ≤ n + 1 :=
      leftmostAnchorM_time_le S Y (occPositions S σ)[1]
    have ht_sub : (isSublistM Z₀ (S.drop (j₂ + 1))).time ≤ n + 1 :=
      le_trans (isSublistM_time_le _ _) (by rw [List.length_drop]; omega)
    by_cases hok : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = true
    · dsimp only [Z₀] at hok
      simp only [hok, ↓reduceIte]
      have hZ0_sub2 : Z₀ <+ S.drop (j₂ + 1) := (isSublistM_ret_eq_true_iff _ _).mp hok
      have hZ0_sub1 : Z₀ <+ S.take (j₂ + 1) := by
        rw [← slice_zero]
        exact (mcsM_correct _ _ _ hcomm1).1.1.1.trans
          (by rw [← slice_zero]; exact slice_sublist_of_le S le_rfl (by omega))
      have hlen2 : (S.take (j₂ + 1)).length + (S.drop (j₂ + 1)).length = n := by
        rw [← List.length_append, List.take_append_drop]
      have ht_mcs2 : (mcsM (S.take (j₂ + 1)) (S.drop (j₂ + 1)) Z₀).time ≤
          32 * (n + 1) * (L + 1) := by
        have ht := mcsM_time_le (S.take (j₂ + 1)) (S.drop (j₂ + 1)) Z₀ ⟨hZ0_sub1, hZ0_sub2⟩
        rw [hlen2] at ht
        exact ht
      have hlin : (n + 1) + (n + 1) + (n + 1) + (n + 1) ≤ 6 * (n + 1) * (L + 1) := by nlinarith
      linarith
    · have hf : (isSublistM Z₀ (S.drop (j₂ + 1))).ret = false := Bool.eq_false_iff.mpr hok
      dsimp only [Z₀] at hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
      have hlin : (n + 1) + (n + 1) + (n + 1) + (n + 1) ≤ 6 * (n + 1) * (L + 1) := by nlinarith
      linarith
  · simp only [hodd, ↓reduceDIte, TimeM.time_pure]
    have hlin : (n + 1) + (n + 1) ≤ 6 * (n + 1) * (L + 1) := by nlinarith
    linarith

/-- Theorem 3.1 (`thm01`, letter-parameterized version): given `S` and a letter `σ` occurring at
least twice in `S`, Algorithm 2 outputs a maximal square subsequence `X₂ = ZZ` of `S` containing
`X₁ = YY` in `O(n log n)` time. -/
theorem theorem_3_1_maximalSquareSubseq_of_letter {S : List α} {σ : α} (hℓ : 2 ≤ S.count σ) :
    IsMaximalSquareSubseq S (computeX2M S σ).ret ∧
    (computeX1M S σ).ret <+ (computeX2M S σ).ret ∧
    (computeX2M S σ).time ≤ 144 * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  have hspec := computeZ2M_spec hℓ
  rcases hspec with ⟨j₁, _, _, hYZ₀, hZ₀Z, hZZ, _, _⟩
  set Y := (computeY1M S σ).ret
  set Z := (computeZ2M S σ Y).ret
  have hret2 : (computeX2M S σ).ret = Z ++ Z := by
    simp [computeX2M, Y, Z]
  have hret1 : (computeX1M S σ).ret = Y ++ Y := by
    simp [computeX1M, Y]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret2, isMaximalSquareSubseq_iff_not_extendable hZZ]
    refine ⟨?_, lemma_3_5_not_leftExtendable hℓ, lemma_3_6_not_innerExtendable hℓ⟩
    exact lemma_3_3_not_rightExtendable hℓ
      (hret1 ▸ (lemma_3_1_sublist_double_iff Y Z).mp (hYZ₀.trans hZ₀Z))
  · rw [hret1, hret2]
    exact (lemma_3_1_sublist_double_iff Y Z).mp (hYZ₀.trans hZ₀Z)
  · unfold computeX2M
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    have ht1 := computeY1M_time_le S σ
    have ht2 := computeZ2M_time_le hℓ
    have hZlen : Z.length ≤ S.length := by
      have := hZZ.length_le
      rw [List.length_append] at this
      omega
    have hlin : (computeZ2M S σ (computeY1M S σ).ret).ret.length ≤
        6 * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
      have hZlen' : (computeZ2M S σ (computeY1M S σ).ret).ret.length ≤ S.length := hZlen
      nlinarith
    linarith

/-- Theorem 3.1 (`thm01`): given any string `S` of length `n`, `computeMaximalSquareSubseqM S`
computes a maximal square subsequence of `S` in `O(n log n)` time. -/
theorem theorem_3_1_maximalSquareSubseq (S : List α) :
    IsMaximalSquareSubseq S (computeMaximalSquareSubseqM S).ret ∧
    (computeMaximalSquareSubseqM S).time ≤
      160 * (S.length + 1) * (Nat.clog 2 (S.length + 1) + 1) := by
  unfold computeMaximalSquareSubseqM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  have ht_find := findRepeatedLetterM_time_le 2 S
  set n := S.length
  set L := Nat.clog 2 (n + 1)
  have ht_find_le : (findRepeatedLetterM 2 S).time ≤ 4 * (n + 1) * (L + 1) := by
    have hc : Nat.clog 2 n ≤ L := Nat.clog_monotone 2 (Nat.le_succ n)
    have h1 : n * Nat.clog 2 n ≤ n * L := Nat.mul_le_mul_left n hc
    nlinarith
  cases hopt : (findRepeatedLetterM 2 S).ret with
  | none =>
    simp only [TimeM.ret_pure, TimeM.time_pure, Nat.add_zero]
    refine ⟨⟨⟨[], rfl, List.nil_sublist S⟩, fun C hC _ ↦ ?_⟩, by nlinarith⟩
    rcases hC with ⟨Z, rfl, hZS⟩
    cases Z with
    | nil => rfl
    | cons a Z' =>
      exfalso
      have hcnt : 2 ≤ (a :: Z' ++ a :: Z').count a := by
        rw [List.count_append, List.count_cons_self]
        omega
      have hle : (a :: Z' ++ a :: Z').count a ≤ S.count a := hZS.count_le a
      have hlt : S.count a < 2 := findRepeatedLetterM_eq_none (by decide) hopt a
      omega
  | some σ =>
    have hℓ : 2 ≤ S.count σ := findRepeatedLetterM_eq_some (by decide) hopt
    rcases theorem_3_1_maximalSquareSubseq_of_letter hℓ with ⟨hmax, _, htime⟩
    exact ⟨hmax, by nlinarith⟩

end Algorithm2

section Examples

private def checkSublistBool {α : Type*} [DecidableEq α] (A B : List α) : Bool :=
  (greedyPrefixLen B A).isSome

private theorem checkSublistBool_eq_true_iff {α : Type*} [DecidableEq α] (A B : List α) :
    checkSublistBool A B = true ↔ A <+ B := by
  unfold checkSublistBool
  cases h : greedyPrefixLen B A with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact (greedyPrefixLen_eq_none_iff B A).mp h
  | some k =>
    simp only [Option.isSome_some, true_iff]
    rcases (greedyPrefixLen_spec B A).1 k h with ⟨_, hsub, _⟩
    exact hsub.trans (List.take_sublist k B)

/-- Concrete verified witness reproducing Examples 1, 2, and 3 (`ex01`–`ex03`, `S = abcabcaccabcac`,
`σ = 'a'`), including non-maximality of `abcac·abcac` (necessity of Algorithm 2 Line 8) and
maximality of `cabcac·cabcac`. -/
theorem example_1_2_3_witness :
    let S := "abcabcaccabcac".toList
    let Y := "abcac".toList
    let Z := "cabcac".toList
    occPositions S 'a' = [0, 3, 6, 9, 12] ∧
    leftmostAnchor S Y 0 = some 5 ∧
    leftmostAnchor S Y 3 = some 7 ∧
    IsSquareSubseq S (Y ++ Y) ∧
    ¬ IsMaximalSquareSubseq S (Y ++ Y) ∧
    IsMaximalSquareSubseq S (Z ++ Z) := by
  intro S Y Z
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨Y, rfl, ?_⟩
    exact (checkSublistBool_eq_true_iff (Y ++ Y) S).mp (by decide)
  · rintro ⟨_, hmax⟩
    have hZS : Z ++ Z <+ S := (checkSublistBool_eq_true_iff (Z ++ Z) S).mp (by decide)
    have hYZ : Y ++ Y <+ Z ++ Z := (checkSublistBool_eq_true_iff (Y ++ Y) (Z ++ Z)).mp (by decide)
    have heq := hmax (Z ++ Z) ⟨Z, rfl, hZS⟩ hYZ
    have hlen := congrArg List.length heq
    simp [Y, Z] at hlen
  · have hZS : Z ++ Z <+ S := (checkSublistBool_eq_true_iff (Z ++ Z) S).mp (by decide)
    refine ⟨⟨Z, rfl, hZS⟩, fun C hC hsub ↦ ?_⟩
    rcases hC with ⟨W, rfl, hWS⟩
    have hZW : Z <+ W := (lemma_3_1_sublist_double_iff Z W).mpr hsub
    have hSlen : S.length = 14 := by decide
    have hWlen : W.length ≤ 7 := by
      have := hWS.length_le
      rw [List.length_append, hSlen] at this
      omega
    have hZlen : Z.length = 6 := by decide
    by_cases hlen : W.length = 6
    · rw [(hZW.eq_of_length (by omega)).symm]
    · exfalso
      have hne : Z ≠ W := fun h ↦ hlen (h ▸ hZlen)
      rcases exists_single_insert_sublist hZW hne with ⟨y, Z₁, Z₂, hZeq, hins⟩
      have hsq : (Z₁ ++ [y] ++ Z₂) ++ (Z₁ ++ [y] ++ Z₂) <+ S :=
        ((lemma_3_1_sublist_double_iff _ _).mp hins).trans hWS
      have hy_mem : y ∈ S := by
        have h1 : y ∈ (Z₁ ++ [y] ++ Z₂) ++ (Z₁ ++ [y] ++ Z₂) := by simp
        exact hsq.subset h1
      have hy_abc : y = 'a' ∨ y = 'b' ∨ y = 'c' := by
        have hmem_all : S.all (fun c ↦ c == 'a' || c == 'b' || c == 'c') = true := by decide
        have hyb := List.all_eq_true.mp hmem_all y hy_mem
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hyb
      have hsplits : (Z₁, Z₂) ∈
          [([], "cabcac".toList), ("c".toList, "abcac".toList), ("ca".toList, "bcac".toList),
           ("cab".toList, "cac".toList), ("cabc".toList, "ac".toList),
           ("cabca".toList, "c".toList), ("cabcac".toList, [])] := by
        have hlen1 : Z₁.length ≤ 6 := by
          have := congrArg List.length hZeq
          rw [List.length_append, hZlen] at this; omega
        have hZ1 : Z₁ = Z.take Z₁.length := by
          rw [hZeq, List.take_left]
        have hZ2 : Z₂ = Z.drop Z₁.length := by
          rw [hZeq, List.drop_left]
        interval_cases h : Z₁.length <;> simp [hZ1, hZ2, Z]
      have hcheck :
          (['a', 'b', 'c'].all fun y ↦
            [([], "cabcac".toList), ("c".toList, "abcac".toList), ("ca".toList, "bcac".toList),
              ("cab".toList, "cac".toList), ("cabc".toList, "ac".toList),
              ("cabca".toList, "c".toList), ("cabcac".toList, [])].all fun p ↦
              !(checkSublistBool ((p.1 ++ [y] ++ p.2) ++ (p.1 ++ [y] ++ p.2)) S)) = true := by
        decide
      have hfalse : checkSublistBool ((Z₁ ++ [y] ++ Z₂) ++ (Z₁ ++ [y] ++ Z₂)) S = false := by
        have h1 := List.all_eq_true.mp hcheck y (by rcases hy_abc with rfl | rfl | rfl <;> simp)
        have h2 := List.all_eq_true.mp h1 (Z₁, Z₂) hsplits
        simpa using h2
      have htrue := (checkSublistBool_eq_true_iff _ S).mpr hsq
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue

end Examples

end Papers.arxiv_2601_12200
