module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00612.OnlineMCS

import Mathlib.Data.List.Infix

/-!
# Online Rightmost LZ77 Factorization (Section 5.1)

This module formalizes Section 5.1 of Shibata, Umezaki, Mieno, Nakashima, and Inenaga,
*Online computation of maximal closed substrings* (`arXiv:2607.00612`):

* **Proposition 1 (`prop:online_rmlz`, `main.tex:489-529`)**: online maintenance of the rightmost
  LZ77 factorization (rmLZ) of any string `T : List α` in `O(n log n)` total time and `O(n)`
  working space using `LCST` and Corollary 2 (`secondRightmostFromDi`).

It also provides the shared phrase record `RmLZPhrase`, partition predicate `IsPhrasePartition`,
and initial potential bound `init_lcst_potential_le` reused by Section 5.3 / Appendix A.3
(`ApplicationsNonOverlappingRmLZ`).

## Main definitions

* `Papers.arxiv_2607_00612.RmLZPhrase`: phrase record `(startPos, len, ref)`.
* `Papers.arxiv_2607_00612.IsPhrasePartition`: contiguous non-empty phrase partition of `[0, n)`.
* `Papers.arxiv_2607_00612.IsRmLZPhrase`, `IsRightmostLZ77`: exact specification of the
  rightmost LZ77 factorization (`main.tex:493-498`).
* `Papers.arxiv_2607_00612.OnlineRmLZState`, `OnlineRmLZState.step`,
  `OnlineRmLZState.buildOnline`: executable `TimeM`-instrumented online rmLZ algorithm.

## Main results

* `Papers.arxiv_2607_00612.online_rmlz_complexity`: Proposition 1 (`prop:online_rmlz`).

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Jacob Ziv, Abraham Lempel, *A universal algorithm for sequential data compression*,
  IEEE Trans. Inf. Theory 23(3), pp. 337–343, 1977.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean

section PhraseSpecs

variable {α : Type*}

/-- Helper: appending `c` to `T` appends `WithBot.some c` to `withSentinel T`. -/
theorem withSentinel_append_singleton (T : List α) (c : α) :
    withSentinel (T ++ [c]) = withSentinel T ++ [WithBot.some c] := by
  simpa using withSentinel_append T [c]

/-- A phrase `(p_i, |f_i|, r_i)` of a rightmost LZ77 (or non-overlapping rightmost LZ77)
factorization (`main.tex:494-498`). -/
@[ext] structure RmLZPhrase where
  /-- Beginning position `p_i = |f_1 ⋯ f_{i-1}|`. -/
  startPos : ℕ
  /-- Phrase length `|f_i| ≥ 1`. -/
  len : ℕ
  /-- Rightmost reference position `r_i < p_i`, or `none` iff `ℓ_i = 0` (single fresh char). -/
  ref : Option ℕ
  deriving DecidableEq, Repr

/-- Phrases partition `[0, n)` into contiguous non-empty intervals starting at `0`. -/
@[expose] def IsPhrasePartition (n : ℕ) (phrases : List RmLZPhrase) : Prop :=
  (∀ ph ∈ phrases, 0 < ph.len) ∧
  (∀ (k : ℕ) (hk : k < phrases.length),
    phrases[k].startPos = ((phrases.take k).map RmLZPhrase.len).sum) ∧
  (phrases.map RmLZPhrase.len).sum = n

theorem isPhrasePartition_nil : IsPhrasePartition 0 [] := by
  refine ⟨fun _ h => by simp at h, fun _ hk => by simp at hk, rfl⟩

theorem isPhrasePartition_append_singleton {n : ℕ} {ps : List RmLZPhrase} {ph : RmLZPhrase}
    (hp : IsPhrasePartition n ps) (hpos : 0 < ph.len) (hstart : ph.startPos = n) :
    IsPhrasePartition (n + ph.len) (ps ++ [ph]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hp.1 x h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hpos
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < ps.length
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length (by omega)]
      exact hp.2.1 k hlt
    · have hk_eq : k = ps.length := by omega
      subst hk_eq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton, List.take_left', hstart, hp.2.2]
  · simp [hp.2.2]

theorem IsPhrasePartition.end_le {n : ℕ} {ps : List RmLZPhrase} (hp : IsPhrasePartition n ps)
    {ph : RmLZPhrase} (hmem : ph ∈ ps) : ph.startPos + ph.len ≤ n := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  have hst := hp.2.1 k hk
  have hsum : ((ps.take k).map RmLZPhrase.len).sum + ps[k].len ≤ (ps.map RmLZPhrase.len).sum := by
    have hsplit : ps = ps.take k ++ ps[k] :: ps.drop (k + 1) := by
      have h1 := List.take_append_drop k ps
      have h2 := List.drop_eq_getElem_cons hk
      rw [h2] at h1; exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  rw [hp.2.2] at hsum; omega

/-- Concatenating the slices of a phrase partition reconstructs `T` (`T = f_1 ⋯ f_z`). -/
theorem isPhrasePartition_flatMap_eq {T : List α} {ps : List RmLZPhrase}
    (hp : IsPhrasePartition T.length ps) :
    (ps.flatMap fun ph => slice T ph.startPos (ph.startPos + ph.len - 1)) = T := by
  have haux : ∀ (ps : List RmLZPhrase) (n : ℕ), n ≤ T.length → IsPhrasePartition n ps →
      (ps.flatMap fun ph => slice T ph.startPos (ph.startPos + ph.len - 1)) = T.take n := by
    intro ps
    induction ps using List.reverseRecOn with
    | nil =>
      intro n _ hp0
      have hn0 : n = 0 := hp0.2.2.symm
      subst hn0; simp
    | append_singleton ps ph ih =>
      intro n hn hp1
      have hlen_ph : 0 < ph.len := hp1.1 ph (by simp)
      set m := (ps.map RmLZPhrase.len).sum
      have hmn : m + ph.len = n := by simpa [m] using hp1.2.2
      have hstart : ph.startPos = m := by
        have hk : ps.length < (ps ++ [ph]).length := by simp
        have h1 := hp1.2.1 ps.length hk
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.take_left'] at h1
        exact h1
      have hpm : IsPhrasePartition m ps := by
        refine ⟨fun x hx => hp1.1 x (List.mem_append_left _ hx), fun k hk => ?_, rfl⟩
        have h1 := hp1.2.1 k (by simp; omega)
        rwa [List.getElem_append_left hk, List.take_append_of_le_length (by omega)] at h1
      rw [List.flatMap_append, List.flatMap_singleton, ih m (by omega) hpm, hstart]
      have hsl : slice T m (m + ph.len - 1) = (T.take n).drop m := by
        simp only [slice_eq_take_drop, List.drop_take]
        congr 1; omega
      have htake : T.take m = (T.take n).take m := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [hsl, htake, List.take_append_drop]
  simpa using haux ps T.length le_rfl hp

/-- Exact validity of a single rightmost LZ77 phrase `ph = (p, l, ref)` in text `T`
(`main.tex:494-498`): `l` is maximal (or `l = 1` when `ℓ_i = 0`), and `ref` is the rightmost
starting position `< p` attaining the maximum common prefix length. -/
@[expose] def IsRmLZPhrase (T : List α) (ph : RmLZPhrase) : Prop :=
  0 < ph.len ∧ ph.startPos + ph.len ≤ T.length ∧
  match ph.ref with
  | none => ph.len = 1 ∧ ∀ r < ph.startPos, T[r]? ≠ T[ph.startPos]?
  | some r =>
    r < ph.startPos ∧
    slice T r (r + ph.len - 1) = slice T ph.startPos (ph.startPos + ph.len - 1) ∧
    (ph.startPos + ph.len = T.length ∨
      ∀ r' < ph.startPos, slice T r' (r' + ph.len) ≠ slice T ph.startPos (ph.startPos + ph.len)) ∧
    ∀ r' < ph.startPos,
      slice T r' (r' + ph.len - 1) = slice T ph.startPos (ph.startPos + ph.len - 1) → r' ≤ r

/-- Exact rightmost LZ77 (rmLZ) factorization specification (`main.tex:493-498`). -/
@[expose] def IsRightmostLZ77 (T : List α) (phrases : List RmLZPhrase) : Prop :=
  IsPhrasePartition T.length phrases ∧ ∀ ph ∈ phrases, IsRmLZPhrase T ph

/-- Helper: `slice T r (r + l - 1) = slice T p (p + l - 1)` for `r < p` corresponds to an
occurrence of `w = slice T p (p + l - 1)` in `T.take (p + l - 1)` ending at `r + l - 1`. -/
private theorem rmLZ_lastPos_iff [DecidableEq α] {T : List α} {p l : ℕ}
    (hl : 0 < l) (hpl : p + l ≤ T.length) :
    let w := slice T p (p + l - 1)
    let prev := T.take (p + l - 1)
    (lastPos prev w = none ↔
      ∀ r < p, slice T r (r + l - 1) ≠ w) ∧
    (∀ j, lastPos prev w = some j ↔
      l ≤ j + 1 ∧ j + 1 - l < p ∧
      slice T (j + 1 - l) j = w ∧
      ∀ r' < p, slice T r' (r' + l - 1) = w → r' ≤ j + 1 - l) := by
  have hprev_len : (T.take (p + l - 1)).length = p + l - 1 := List.length_take_of_le (by omega)
  have hwlen : (slice T p (p + l - 1)).length = l := by
    rw [length_slice (by omega) (by omega)]; omega
  have hsl_prev : ∀ a b, b < p + l - 1 → slice (T.take (p + l - 1)) a b = slice T a b := by
    intro a b hb
    by_cases hab : a ≤ b
    · simp only [slice_eq_take_drop, List.drop_take, List.take_take]
      congr 1; omega
    · rw [slice_of_gt (by omega), slice_of_gt (by omega)]
  have hsome_iff : ∀ j, lastPos (T.take (p + l - 1)) (slice T p (p + l - 1)) = some j ↔
      l ≤ j + 1 ∧ j + 1 - l < p ∧
      slice T (j + 1 - l) j = slice T p (p + l - 1) ∧
      ∀ r' < p, slice T r' (r' + l - 1) = slice T p (p + l - 1) → r' ≤ j + 1 - l := by
    intro j
    rw [lastPos_eq_some_iff_slice, hprev_len, hwlen]
    constructor
    · rintro ⟨hj, hlj, hsl, hmax⟩
      rw [hsl_prev _ _ hj] at hsl
      refine ⟨hlj, by omega, hsl, fun r' hr' heq => ?_⟩
      have hj' : r' + l - 1 < p + l - 1 := by omega
      have h1 := hmax (r' + l - 1) hj' (by omega)
        (by rw [hsl_prev _ _ hj', show r' + l - 1 + 1 - l = r' by omega]; exact heq)
      omega
    · rintro ⟨hlj, hltp, hsl, hmax⟩
      have hj : j < p + l - 1 := by omega
      refine ⟨hj, hlj, by rw [hsl_prev _ _ hj]; exact hsl, fun j' hj' hlj' hsl' => ?_⟩
      rw [hsl_prev _ _ hj'] at hsl'
      have h1 := hmax (j' + 1 - l) (by omega)
        (by rw [show j' + 1 - l + l - 1 = j' by omega]; exact hsl')
      omega
  refine ⟨?_, hsome_iff⟩
  constructor
  · intro hnone r hr heq
    have hmem : r + l - 1 ∈ occEndPositions (T.take (p + l - 1)) (slice T p (p + l - 1)) := by
      rw [mem_occEndPositions_iff, hprev_len]
      refine ⟨by omega, (isSuffix_prefixOf_iff (by rw [hprev_len]; omega)).mpr ⟨by omega, ?_⟩⟩
      rw [hwlen, hsl_prev _ _ (by omega), show r + l - 1 + 1 - l = r by omega]
      exact heq
    rw [lastPos_eq_none_iff.mp hnone] at hmem
    simp at hmem
  · intro hall
    cases hlp : lastPos (T.take (p + l - 1)) (slice T p (p + l - 1)) with
    | none => rfl
    | some j =>
      obtain ⟨hlj, hltp, hsl, _⟩ := (hsome_iff j).mp hlp
      exact absurd (by rwa [show j + 1 - l + l - 1 = j by omega]) (hall (j + 1 - l) hltp)

end PhraseSpecs

section OnlineRmLZ

variable {α : Type*} [LinearOrder α]

/-- Executable online rightmost LZ77 (rmLZ) state (`prop:online_rmlz`, `main.tex:504-529`). -/
structure OnlineRmLZState (α : Type*) where
  /-- Underlying `LCST(⊥ :: T)`. -/
  lcst : LCSTState (WithBot α)
  /-- Finalized phrases `f_1, ..., f_{k-1}`. -/
  settled : Array RmLZPhrase
  /-- Current last phrase `f_k` (`none` iff `T = []`). -/
  lastPhrase : Option RmLZPhrase

namespace OnlineRmLZState

/-- Initial empty-text rmLZ state. -/
@[expose] def init : OnlineRmLZState α :=
  { lcst := (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1
    settled := #[]
    lastPhrase := none }

/-- Current rightmost LZ77 factorization list. -/
@[expose] def phrases (s : OnlineRmLZState α) : List RmLZPhrase :=
  match s.lastPhrase with
  | none => s.settled.toList
  | some ph => s.settled.toList ++ [ph]

/-- Working space of `OnlineRmLZState`: `LCST` + current factorization array. -/
@[expose] def spaceSize (s : OnlineRmLZState α) : ℕ :=
  s.lcst.spaceSize + s.settled.size + 1

/-- Single online append step maintaining rmLZ (`main.tex:512-525`):
calls `LCSTState.step` to obtain `D_i` and runs `secondRightmostFromDi` (Corollary 2) in
`O(|D_i|)` time to test extending `f_k` (and if not, to find `f_{k+1}`'s rightmost reference). -/
@[expose] def step (s : OnlineRmLZState α) (c : α) : TimeM ℕ (OnlineRmLZState α) := do
  let i := s.lcst.st.text.size - 1
  let (lcst', di) ← LCSTState.step s.lcst (WithBot.some c)
  match s.lastPhrase with
  | none => do
    TimeM.tick 1
    pure { lcst := lcst', settled := s.settled, lastPhrase := some ⟨0, 1, none⟩ }
  | some ph => do
    let qExt := secondRightmostFromDi di (i + 1) (ph.startPos + 1)
    TimeM.tick qExt.time
    match qExt.ret with
    | some jWs =>
      pure
        { lcst := lcst'
          settled := s.settled
          lastPhrase := some ⟨ph.startPos, ph.len + 1, some (jWs - (ph.len + 1))⟩ }
    | none =>
      let qNew := secondRightmostFromDi di (i + 1) (i + 1)
      TimeM.tick qNew.time
      let newRef := qNew.ret.map (fun jWs => jWs - 1)
      pure
        { lcst := lcst'
          settled := s.settled.push ph
          lastPhrase := some ⟨i, 1, newRef⟩ }

/-- Stream characters of `S` online from state `s`. -/
@[expose] def buildFrom (s : OnlineRmLZState α) : List α → TimeM ℕ (OnlineRmLZState α)
  | [] => pure s
  | c :: cs => do
    let s' ← step s c
    buildFrom s' cs

/-- Build the rightmost LZ77 factorization of `T` online from empty text. -/
@[expose] def buildOnline (T : List α) : TimeM ℕ (OnlineRmLZState α) :=
  buildFrom init T

/-- Structural and semantic invariant of `OnlineRmLZState` for text `T`. -/
structure Inv (s : OnlineRmLZState α) (T : List α) : Prop where
  lcst_inv : LCSTInv s.lcst (withSentinel T)
  last_none_iff : s.lastPhrase = none ↔ T = []
  rmlz : IsRightmostLZ77 T s.phrases

theorem inv_init : Inv (init : OnlineRmLZState α) [] where
  lcst_inv := by
    have h0 := (lcstInv_empty (α := WithBot α)).1
    have h1 := lcst_step_spec_base h0 (⊥ : WithBot α)
    simpa [init, withSentinel_nil] using h1.1
  last_none_iff := by simp [init]
  rmlz := ⟨isPhrasePartition_nil, fun _ h => by simp [init, phrases] at h⟩

theorem Inv.spaceSize_le {s : OnlineRmLZState α} {T : List α} (h : Inv s T) :
    s.spaceSize ≤ 15 * T.length + 18 := by
  have hlcst := LCSTInv.spaceSize_le h.lcst_inv
  rw [withSentinel_length] at hlcst
  have hsettled_le : s.settled.size ≤ T.length := by
    have hsum := h.rmlz.1.2.2
    have hpos := h.rmlz.1.1
    have hlen_le : s.phrases.length ≤ (s.phrases.map RmLZPhrase.len).sum := by
      have haux : ∀ (l : List RmLZPhrase), (∀ x ∈ l, 0 < x.len) →
          l.length ≤ (l.map RmLZPhrase.len).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro hxp
          have hx := hxp x (by simp)
          have hxs := ih (fun y hy => hxp y (List.mem_cons_of_mem _ hy))
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact haux s.phrases hpos
    cases hlp : s.lastPhrase with
    | none =>
      have : s.phrases = s.settled.toList := by simp [phrases, hlp]
      rw [this] at hlen_le hsum; simp at hlen_le; omega
    | some ph =>
      have : s.phrases = s.settled.toList ++ [ph] := by simp [phrases, hlp]
      rw [this] at hlen_le hsum; simp at hlen_le hsum; omega
  unfold spaceSize; omega

omit [LinearOrder α] in
/-- Helper: settled phrases (`startPos + len < T.length`) remain valid `IsRmLZPhrase` after
appending a character `c`. -/
private theorem isRmLZPhrase_append_of_lt {T : List α} {c : α} {ph : RmLZPhrase}
    (hph : IsRmLZPhrase T ph) (hlt : ph.startPos + ph.len < T.length) :
    IsRmLZPhrase (T ++ [c]) ph := by
  obtain ⟨hpos, hle, hmatch⟩ := hph
  refine ⟨hpos, by simp; omega, ?_⟩
  cases href : ph.ref with
  | none =>
    rw [href] at hmatch
    obtain ⟨hl1, hfresh⟩ := hmatch
    refine ⟨hl1, fun r hr => ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hfresh r hr
  | some r =>
    rw [href] at hmatch
    obtain ⟨hrp, heq, hmax, hright⟩ := hmatch
    refine ⟨hrp, ?_, ?_, ?_⟩
    · rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)]
      exact heq
    · right
      rcases hmax with hend | hno
      · omega
      · intro r' hr'
        rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)]
        exact hno r' hr'
    · intro r' hr' heq'
      rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)] at heq'
      exact hright r' hr' heq'

/-- Single-step correctness and amortized `O(log B)` time bound of `OnlineRmLZState.step`. -/
theorem step_spec {s : OnlineRmLZState α} {T : List α} (h : Inv s T) (c : α)
    {B : ℕ} (hB : T.length + 2 ≤ B) :
    let res := step s c
    let s' := res.ret
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ [c]) ∧
    s'.spaceSize ≤ 15 * (T.length + 1) + 18 ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.lcst (withSentinel (T ++ [c])) +
      2 * (heavyDashedCount (lcstCfg s'.lcst.st (withSentinel (T ++ [c]))) : ℝ) ≤
      ((OnlineSTree.weinerPotential s.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.lcst (withSentinel T) +
      2 * (heavyDashedCount (lcstCfg s.lcst.st (withSentinel T)) : ℝ) +
      (82 * Nat.log 2 (B + 2) + 191 : ℝ) := by
  have hS' : HasLeadingSentinel (withSentinel T ++ [WithBot.some c]) := by
    rw [← withSentinel_append_singleton]
    exact hasLeadingSentinel_cons_fresh (fun _ => WithBot.coe_ne_bot) (T ++ [c])
  have hlen_ws : (withSentinel T).length = T.length + 1 := withSentinel_length T
  have htxt : s.lcst.st.text.size = T.length + 1 := by
    rw [← hlen_ws, ← h.lcst_inv.st_inv.text_eq]; rfl
  have hstep := LCSTState.step_spec h.lcst_inv (WithBot.some c) hS' (B := B) (by omega)
  obtain ⟨hInv_lcst', _, hDi_pair, hDi_cnt, htime_lcst⟩ := hstep
  obtain ⟨hrep, _⟩ := hDi_pair (by omega)
  set lcstRes := LCSTState.step s.lcst (WithBot.some c)
  set lcst' := lcstRes.ret.1
  set di := lcstRes.ret.2
  have hInv_ws' : LCSTInv lcst' (withSentinel (T ++ [c])) := by
    rw [withSentinel_append_singleton]; exact hInv_lcst'
  have hrep' : RepresentsDi (withSentinel (T ++ [c])) (T.length + 1)
      (OnlineSTree.nodeStr lcst'.st) di := by
    simpa [withSentinel_append_singleton, hlen_ws] using hrep
  have hS_ws' : HasLeadingSentinel (withSentinel (T ++ [c])) :=
    hasLeadingSentinel_cons_fresh (fun _ => WithBot.coe_ne_bot) (T ++ [c])
  have hpre_eq : prefixOf (withSentinel (T ++ [c])) (T.length + 1) = withSentinel (T ++ [c]) := by
    simp only [prefixOf]; exact List.take_of_length_le (by rw [withSentinel_length]; simp)
  have hpre_prev : prefixOf (withSentinel (T ++ [c])) T.length = withSentinel T := by
    simp only [prefixOf, withSentinel_append_singleton]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  cases hlast : s.lastPhrase with
  | none =>
    have hTnil : T = [] := h.last_none_iff.mp hlast
    subst hTnil
    have hsettled_nil : s.settled.toList = [] := by
      have hlen0 := h.rmlz.1.2.2
      simp only [phrases, hlast, List.length_nil] at hlen0
      cases hs : s.settled.toList with
      | nil => rfl
      | cons ph ps =>
        have hpos := h.rmlz.1.1 ph (by simp [phrases, hlast, hs])
        rw [hs] at hlen0; simp at hlen0; omega
    have hret_eq : (step s c).ret =
        { lcst := lcst', settled := s.settled, lastPhrase := some ⟨0, 1, none⟩ } := by
      unfold step
      simp only [TimeM.ret_bind, TimeM.ret_pure, hlast, lcst']
      rfl
    have htime_eq : (step s c).time = lcstRes.time + 1 := by
      unfold step
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hlast, lcstRes]
      omega
    have hInv' : Inv { lcst := lcst', settled := s.settled, lastPhrase := some ⟨0, 1, none⟩ }
        [c] := by
      refine ⟨hInv_ws', by simp, ?_, ?_⟩
      · simp only [phrases, hsettled_nil, List.nil_append]
        simpa using isPhrasePartition_append_singleton isPhrasePartition_nil
          (ph := ⟨0, 1, none⟩) (by decide) rfl
      · intro ph hmem
        simp only [phrases, hsettled_nil, List.nil_append, List.mem_singleton] at hmem
        subst hmem
        exact ⟨by decide, by simp, rfl, fun r hr => by dsimp only at hr; omega⟩
    dsimp only
    rw [hret_eq, htime_eq]
    refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
    rw [withSentinel_append_singleton]
    simp only [Nat.cast_add, Nat.cast_one]
    have hdi_nn : (0 : ℝ) ≤ (di.length : ℝ) := Nat.cast_nonneg _
    have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (B + 2) : ℝ) := Nat.cast_nonneg _
    linarith [htime_lcst, hDi_cnt]
  | some ph =>
    have hTne : T ≠ [] := fun h0 => by
      have := h.last_none_iff.mpr h0; rw [hlast] at this; simp at this
    have hTpos : 0 < T.length := List.length_pos_of_ne_nil hTne
    have hpart := h.rmlz.1
    have hph_mem : ph ∈ s.phrases := by simp [phrases, hlast]
    have hph_valid : IsRmLZPhrase T ph := h.rmlz.2 ph hph_mem
    have hsettled_part : IsPhrasePartition ph.startPos s.settled.toList := by
      have hk : s.settled.toList.length < s.phrases.length := by simp [phrases, hlast]
      have hst_eq := hpart.2.1 s.settled.toList.length hk
      simp only [phrases, hlast, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_singleton, List.take_left'] at hst_eq
      refine ⟨fun x hx => hpart.1 x (by simp [phrases, hlast, hx]), fun k hk' => ?_, hst_eq.symm⟩
      have hk_ph : k < s.phrases.length := by
        simp only [phrases, hlast, List.length_append, List.length_singleton]; omega
      have h1 := hpart.2.1 k hk_ph
      have hle_k : k ≤ s.settled.toList.length := by omega
      simp only [phrases, hlast, List.getElem_append_left hk',
        List.take_append_of_le_length hle_k] at h1
      exact h1
    have hph_end : ph.startPos + ph.len = T.length := by
      have h1 := hpart.2.2
      simp only [phrases, hlast, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton] at h1
      rw [hsettled_part.2.2] at h1; exact h1
    have hph_pos : 0 < ph.len := hph_valid.1
    have hsettled_valid' : ∀ x ∈ s.settled.toList, IsRmLZPhrase (T ++ [c]) x := by
      intro x hx
      have hlt : x.startPos + x.len < T.length := by
        have := hsettled_part.end_le hx; omega
      exact isRmLZPhrase_append_of_lt (h.rmlz.2 x (by simp [phrases, hlast, hx])) hlt
    -- Evaluate Corollary 2 query for `wExt = (T ++ [c])[ph.startPos .. T.length]`.
    have hqExt_corr := secondRightmostFromDi_correct hS_ws' (i := T.length + 1) (by omega)
      (by rw [withSentinel_length]; simp) hrep' (ph.startPos + 1)
    rw [Nat.add_sub_cancel, hpre_eq, hpre_prev] at hqExt_corr
    have hslice_ext : slice (withSentinel (T ++ [c])) (ph.startPos + 1) (T.length + 1) =
        (slice (T ++ [c]) ph.startPos T.length).map WithBot.some :=
      slice_withSentinel_succ (T ++ [c]) ph.startPos T.length
    have hw_ext_ne : slice (T ++ [c]) ph.startPos T.length ≠ [] :=
      slice_ne_nil (by omega) (by simp)
    rw [hslice_ext, lastPos_withSentinel_map hw_ext_ne] at hqExt_corr
    have htake_T : (T ++ [c]).take (ph.startPos + (ph.len + 1) - 1) = T := by
      rw [show ph.startPos + (ph.len + 1) - 1 = T.length by omega, List.take_left]
    have hrm_ext := rmLZ_lastPos_iff (T := T ++ [c]) (p := ph.startPos) (l := ph.len + 1)
      (by omega) (by simp; omega)
    rw [htake_T, show ph.startPos + (ph.len + 1) - 1 = T.length by omega] at hrm_ext
    cases hqExt : (secondRightmostFromDi di (T.length + 1) (ph.startPos + 1)).ret with
    | some jWs =>
      rw [hqExt] at hqExt_corr
      cases hlp_ext : lastPos T (slice (T ++ [c]) ph.startPos T.length) with
      | none => rw [hlp_ext] at hqExt_corr; simp at hqExt_corr
      | some j =>
        rw [hlp_ext, Option.map_some] at hqExt_corr
        have hjWs_eq : jWs = j + 1 := Option.some.inj hqExt_corr
        obtain ⟨hlj, hltp, hsl_j, hmax_j⟩ := (hrm_ext.2 j).mp hlp_ext
        have hr_eq : jWs - (ph.len + 1) = j + 1 - (ph.len + 1) := by omega
        set ph' : RmLZPhrase := ⟨ph.startPos, ph.len + 1, some (jWs - (ph.len + 1))⟩
        have hqExt' : (secondRightmostFromDi (s.lcst.step (WithBot.some c)).ret.2
            (T.length + 1) (ph.startPos + 1)).ret = some jWs := hqExt
        have hret_eq : (step s c).ret =
            { lcst := lcst', settled := s.settled, lastPhrase := some ph' } := by
          unfold step
          simp only [htxt, Nat.add_sub_cancel, TimeM.ret_bind, hlast, hqExt', TimeM.ret_pure]
          rfl
        have htime_eq : (step s c).time = lcstRes.time + di.length := by
          unfold step
          simp only [htxt, Nat.add_sub_cancel, TimeM.time_bind, TimeM.time_tick, hlast, hqExt',
            TimeM.time_pure, secondRightmostFromDi_time_le]
          dsimp only [lcstRes, di]; omega
        have hInv' : Inv { lcst := lcst', settled := s.settled, lastPhrase := some ph' }
            (T ++ [c]) := by
          refine ⟨hInv_ws', by simp, ?_, ?_⟩
          · simp only [phrases]
            have h1 := isPhrasePartition_append_singleton hsettled_part (ph := ph') (by simp [ph'])
              rfl
            have hlen_eq : ph.startPos + ph'.len = (T ++ [c]).length := by
              simp [ph']; omega
            rwa [hlen_eq] at h1
          · intro x hx
            simp only [phrases, List.mem_append, List.mem_singleton] at hx
            rcases hx with hs | rfl
            · exact hsettled_valid' x hs
            · refine ⟨by simp [ph'], by simp [ph']; omega, ?_⟩
              simp only [ph', hr_eq]
              refine ⟨hltp, ?_, Or.inl (by simp; omega), ?_⟩
              · rw [show j + 1 - (ph.len + 1) + (ph.len + 1) - 1 = j by omega,
                  show ph.startPos + (ph.len + 1) - 1 = T.length by omega]
                exact hsl_j
              · intro r' hr' heq'
                exact hmax_j r' hr' (by simpa [hph_end] using heq')
        dsimp only
        rw [hret_eq, htime_eq]
        refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
        rw [withSentinel_append_singleton, Nat.cast_add]
        have hdi_nn : (0 : ℝ) ≤ (di.length : ℝ) := Nat.cast_nonneg _
        have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (B + 2) : ℝ) := Nat.cast_nonneg _
        linarith [htime_lcst, hDi_cnt]
    | none =>
      rw [hqExt] at hqExt_corr
      have hlp_ext_none : lastPos T (slice (T ++ [c]) ph.startPos T.length) = none := by
        cases hlp : lastPos T (slice (T ++ [c]) ph.startPos T.length) with
        | none => rfl
        | some _ => rw [hlp] at hqExt_corr; simp at hqExt_corr
      have hno_ext : ∀ r' < ph.startPos,
          slice (T ++ [c]) r' (r' + ph.len) ≠ slice (T ++ [c]) ph.startPos (ph.startPos + ph.len)
          := by
        have h1 := hrm_ext.1.mp hlp_ext_none
        simpa [hph_end] using h1
      -- Evaluate Corollary 2 query for the new single-char phrase `f_{k+1} = [c]`.
      have hqNew_corr := secondRightmostFromDi_correct hS_ws' (i := T.length + 1) (by omega)
        (by rw [withSentinel_length]; simp) hrep' (T.length + 1)
      rw [Nat.add_sub_cancel, hpre_eq, hpre_prev] at hqNew_corr
      have hslice_new : slice (withSentinel (T ++ [c])) (T.length + 1) (T.length + 1) =
          ([c] : List α).map WithBot.some := by
        rw [slice_withSentinel_succ, slice_singleton (by simp)]; simp
      rw [hslice_new, lastPos_withSentinel_map (List.cons_ne_nil c [])] at hqNew_corr
      set newRef := (secondRightmostFromDi di (T.length + 1) (T.length + 1)).ret.map (· - 1)
      set phNew : RmLZPhrase := ⟨T.length, 1, newRef⟩
      have hqExt' : (secondRightmostFromDi (s.lcst.step (WithBot.some c)).ret.2
          (T.length + 1) (ph.startPos + 1)).ret = none := hqExt
      have hret_eq : (step s c).ret =
          { lcst := lcst', settled := s.settled.push ph, lastPhrase := some phNew } := by
        unfold step
        simp only [htxt, Nat.add_sub_cancel, TimeM.ret_bind, hlast, hqExt', TimeM.ret_pure]
        rfl
      have htime_eq : (step s c).time = lcstRes.time + (di.length + di.length) := by
        unfold step
        simp only [htxt, Nat.add_sub_cancel, TimeM.time_bind, TimeM.time_tick, hlast, hqExt',
          TimeM.time_pure, secondRightmostFromDi_time_le]
        dsimp only [lcstRes, di]; omega
      have hph_final : IsRmLZPhrase (T ++ [c]) ph := by
        obtain ⟨hpos, hle, hmatch⟩ := hph_valid
        refine ⟨hpos, by simp; omega, ?_⟩
        cases href : ph.ref with
        | none =>
          rw [href] at hmatch
          obtain ⟨hl1, hfresh⟩ := hmatch
          refine ⟨hl1, fun r hr => ?_⟩
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact hfresh r hr
        | some r =>
          rw [href] at hmatch
          obtain ⟨hrp, heq, _, hright⟩ := hmatch
          refine ⟨hrp, ?_, Or.inr hno_ext, ?_⟩
          · rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)]
            exact heq
          · intro r' hr' heq'
            rw [slice_append_singleton_of_lt (by omega),
              slice_append_singleton_of_lt (by omega)] at heq'
            exact hright r' hr' heq'
      have hphNew_valid : IsRmLZPhrase (T ++ [c]) phNew := by
        have hrm_new := rmLZ_lastPos_iff (T := T ++ [c]) (p := T.length) (l := 1)
          (by decide) (by simp)
        have hsl_c : slice (T ++ [c]) T.length T.length = [c] := by
          rw [slice_singleton (by simp)]; simp
        simp only [Nat.add_sub_cancel, List.take_left, hsl_c] at hrm_new
        refine ⟨by simp [phNew], by simp [phNew], ?_⟩
        dsimp only [phNew, newRef]
        cases hlp_c : lastPos T [c] with
        | none =>
          rw [hlp_c, Option.map_none] at hqNew_corr
          rw [hqNew_corr, Option.map_none]
          refine ⟨rfl, fun r hr => ?_⟩
          have hno := hrm_new.1.mp hlp_c r hr
          rw [slice_singleton (by simp; omega), List.getElem_append_left hr] at hno
          rw [List.getElem?_append_left hr, List.getElem?_append_right le_rfl,
            List.getElem?_eq_getElem hr]
          simpa using hno
        | some j =>
          rw [hlp_c, Option.map_some] at hqNew_corr
          rw [hqNew_corr, Option.map_some, Nat.add_sub_cancel]
          obtain ⟨_, hj_lt, hsl_j, hmax_j⟩ := (hrm_new.2 j).mp hlp_c
          refine ⟨hj_lt, by simpa [hsl_c] using hsl_j, Or.inl (by simp), ?_⟩
          intro r' hr' heq'
          have h1 := hmax_j r' hr' (by simpa [hsl_c] using heq')
          omega
      have hInv' : Inv { lcst := lcst', settled := s.settled.push ph, lastPhrase := some phNew }
          (T ++ [c]) := by
        refine ⟨hInv_ws', by simp, ?_, ?_⟩
        · simp only [phrases, Array.toList_push]
          have h1 : IsPhrasePartition T.length (s.settled.toList ++ [ph]) := by
            simpa [phrases, hlast] using hpart
          simpa [phNew] using
            isPhrasePartition_append_singleton h1 (ph := phNew) (by simp [phNew]) rfl
        · intro x hx
          simp only [phrases, Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hs | rfl) | rfl
          · exact hsettled_valid' x hs
          · exact hph_final
          · exact hphNew_valid
      dsimp only
      rw [hret_eq, htime_eq]
      refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
      rw [withSentinel_append_singleton, Nat.cast_add, Nat.cast_add]
      linarith [htime_lcst, hDi_cnt]

/-- Telescoping specification of `OnlineRmLZState.buildFrom` over suffix `S` appended to `T`. -/
theorem buildFrom_spec {s : OnlineRmLZState α} {T S : List α} (h : Inv s T)
    {B : ℕ} (hB : (T ++ S).length + 1 ≤ B) :
    let res := buildFrom s S
    let s' := res.ret
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ S) ∧
    s'.spaceSize ≤ 15 * (T ++ S).length + 18 ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.lcst (withSentinel (T ++ S)) +
      2 * (heavyDashedCount (lcstCfg s'.lcst.st (withSentinel (T ++ S))) : ℝ) ≤
      ((OnlineSTree.weinerPotential s.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.lcst (withSentinel T) +
      2 * (heavyDashedCount (lcstCfg s.lcst.st (withSentinel T)) : ℝ) +
      (S.length : ℝ) * (82 * Nat.log 2 (B + 2) + 191 : ℝ) := by
  induction S generalizing s T with
  | nil =>
    simp [buildFrom, h, h.spaceSize_le]
  | cons c cs ih =>
    have hB_step : T.length + 2 ≤ B := by simp at hB; omega
    have hstep := step_spec h c hB_step
    have hB_rest : ((T ++ [c]) ++ cs).length + 1 ≤ B := by simpa [List.append_assoc] using hB
    have hrec := ih hstep.1 hB_rest
    simp only [buildFrom, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨by simpa [List.append_assoc] using hrec.1,
      by simpa [List.append_assoc] using hrec.2.1, ?_⟩
    have hrec_t := hrec.2.2
    have hstep_t := hstep.2.2
    simp only [List.append_assoc, List.singleton_append, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hrec_t ⊢
    linarith

end OnlineRmLZState

/-- Initial potential bound for `LCST([⊥])` (shared by Proposition 1 and Theorem 4). -/
theorem init_lcst_potential_le {B : ℕ} (hB : 1 ≤ B) :
    let lcst0 := (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1
    let L := 4 * Nat.log 2 (B + 2) + 5
    ((OnlineSTree.weinerPotential lcst0.st * L : ℕ) : ℝ) +
      lcstPotential lcst0 (withSentinel ([] : List α)) +
      2 * (heavyDashedCount (lcstCfg lcst0.st (withSentinel ([] : List α))) : ℝ) ≤
      (40 * Nat.log 2 (B + 2) + 72 : ℝ) := by
  obtain ⟨hInv0, hpot0, hhl0⟩ := lcstInv_empty (α := WithBot α)
  have hbase := lcst_step_spec_base hInv0 (⊥ : WithBot α)
  set lcst0 := (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1
  have hst_eq : lcst0.st =
      (OnlineSTree.step (LCSTState.empty : LCSTState (WithBot α)).st ⊥).ret.1 :=
    LCSTState.step_ret_st _ _
  have hmaxB : OnlineSTree.maxOutDeg (LCSTState.empty : LCSTState (WithBot α)).st.nodes ≤ B := by
    have h1 := hInv0.st_inv.maxOutDeg_le_card_toFinset
    simp at h1; omega
  have hw := OnlineSTree.weiner_online_step_amortized hInv0.st_inv (⊥ : WithBot α) hmaxB
  have hw_le : (OnlineSTree.weinerPotential lcst0.st *
      (4 * Nat.log 2 (B + 2) + 5) : ℕ) ≤ 40 * Nat.log 2 (B + 2) + 70 := by
    rw [hst_eq]
    have hwp0 : OnlineSTree.weinerPotential (LCSTState.empty : LCSTState (WithBot α)).st = 0 :=
      OnlineSTree.weinerPotential_empty
    have h2 := hw.2
    rw [hwp0, Nat.zero_mul, Nat.zero_add] at h2
    omega
  have hw_r : ((OnlineSTree.weinerPotential lcst0.st *
      (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) ≤ (40 * Nat.log 2 (B + 2) + 70 : ℝ) := by
    exact_mod_cast hw_le
  have hhl_init : heavyDashedCount (lcstCfg lcst0.st (withSentinel ([] : List α))) = 0 := by
    have h1 : (heavyDashedCount (lcstCfg lcst0.st [⊥]) : ℝ) ≤
        (heavyDashedCount (lcstCfg (LCSTState.empty : LCSTState (WithBot α)).st []) : ℝ) :=
      hbase.2.2.2.1
    rw [hhl0, Nat.cast_zero] at h1
    have h2 : heavyDashedCount (lcstCfg lcst0.st [⊥]) ≤ 0 := by exact_mod_cast h1
    simpa [withSentinel_nil] using Nat.eq_zero_of_le_zero h2
  have hpot_init : lcstPotential lcst0 (withSentinel ([] : List α)) ≤ 2 := by
    have h1 := hbase.2.2.2.2
    rw [hpot0, sub_zero] at h1
    simpa [lcst0, withSentinel_nil] using h1
  dsimp only
  rw [hhl_init]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith

/-- **Proposition 1 (`prop:online_rmlz`, `main.tex:504-529`)**:
Using the link-cut suffix tree `LCST`, `OnlineRmLZState.buildOnline T` maintains the exact
rightmost LZ77 (rmLZ) factorization online for any string `T : List α` of length `n` in total
`O(n log n)` time (`time ≤ n * (122 * Nat.log 2 (n + 3) + 263)`) and `O(n)` working space
(`spaceSize ≤ 15 * n + 18`), with every intermediate prefix `T.take k` also maintaining its
exact rmLZ factorization in `O(k)` space. -/
theorem online_rmlz_complexity (T : List α) :
    let res := OnlineRmLZState.buildOnline T
    let sFin := res.ret
    IsRightmostLZ77 T sFin.phrases ∧
    sFin.spaceSize ≤ 15 * T.length + 18 ∧
    res.time ≤ T.length * (122 * Nat.log 2 (T.length + 3) + 263) ∧
    (∀ k ≤ T.length,
      let sk := (OnlineRmLZState.buildOnline (T.take k)).ret
      IsRightmostLZ77 (T.take k) sk.phrases ∧
      sk.spaceSize ≤ 15 * k + 18) := by
  have hprefix : ∀ k ≤ T.length,
      let sk := (OnlineRmLZState.buildOnline (T.take k)).ret
      IsRightmostLZ77 (T.take k) sk.phrases ∧
      sk.spaceSize ≤ 15 * k + 18 := by
    intro k hk
    have hb := OnlineRmLZState.buildFrom_spec (OnlineRmLZState.inv_init (α := α))
      (S := T.take k) (B := T.length + 1) (by simp)
    simp only [List.nil_append, List.length_take, Nat.min_eq_left hk] at hb
    exact ⟨hb.1.rmlz, hb.2.1⟩
  by_cases hT : T = []
  · subst hT
    have h0 := OnlineRmLZState.inv_init (α := α)
    refine ⟨h0.rmlz, by simpa [OnlineRmLZState.buildOnline, OnlineRmLZState.buildFrom] using
        h0.spaceSize_le,
      by simp [OnlineRmLZState.buildOnline, OnlineRmLZState.buildFrom], hprefix⟩
  · have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
    have hbuild := OnlineRmLZState.buildFrom_spec (OnlineRmLZState.inv_init (α := α))
      (S := T) (B := T.length + 1) (by simp)
    simp only [List.nil_append] at hbuild
    have hinit_pot := init_lcst_potential_le (α := α) (B := T.length + 1) (by omega)
    have htime_nat : (OnlineRmLZState.buildOnline T).time ≤
        T.length * (122 * Nat.log 2 (T.length + 3) + 263) := by
      have hr := hbuild.2.2
      have hnn1 : (0 : ℝ) ≤
          ((OnlineSTree.weinerPotential (OnlineRmLZState.buildOnline T).ret.lcst.st *
            (4 * Nat.log 2 (T.length + 1 + 2) + 5) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ lcstPotential (OnlineRmLZState.buildOnline T).ret.lcst (withSentinel T) :=
        lcstPotential_nonneg _ _
      have hnn3 : (0 : ℝ) ≤
          (heavyDashedCount (lcstCfg (OnlineRmLZState.buildOnline T).ret.lcst.st
            (withSentinel T)) : ℝ) := Nat.cast_nonneg _
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (T.length + 3) : ℝ) := Nat.cast_nonneg _
      have hT1 : (1 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast hTpos
      have hmul_le : (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) ≤
          (T.length : ℝ) * (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) := by nlinarith
      have hle_r : ((OnlineRmLZState.buildOnline T).time : ℝ) ≤
          ((T.length * (122 * Nat.log 2 (T.length + 3) + 263) : ℕ) : ℝ) := by
        unfold OnlineRmLZState.buildOnline at hnn1 hnn2 hnn3 ⊢
        have hadd : T.length + 1 + 2 = T.length + 3 := by omega
        rw [hadd] at hr hnn1 hinit_pot
        have hinit_lc : (OnlineRmLZState.init : OnlineRmLZState α).lcst =
            (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1 := rfl
        rw [hinit_lc] at hr
        push_cast
        linarith
      exact_mod_cast hle_r
    exact ⟨hbuild.1.rmlz, hbuild.2.1, htime_nat, hprefix⟩

end OnlineRmLZ

end Papers.arxiv_2607_00612
