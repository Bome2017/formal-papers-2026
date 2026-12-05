module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Find

import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Phrase Starting Positions, LZ-Like Factorizations, and Lempel--Ziv Factorization

This module formalizes factorizations, starting positions `b_i`, LZ-like factorizations, and
the greedy Lempel--Ziv factorization (without trailing character) together with its size `z(S)`
from Section 2.2 of Shibata and Fujie (`arXiv:2608.03351`).

## Main definitions

* `Papers.arxiv_2608_03351.phraseStart`: starting position `b_i = ∑_{k < i} |F_k|`.
* `Papers.arxiv_2608_03351.HasEarlierOcc`: `u` is empty or occurs starting before `|h|`
  in `h ++ u` (allowing self-overlap).
* `Papers.arxiv_2608_03351.IsLZLike`: LZ-like factorizations of a string `S`.
* `Papers.arxiv_2608_03351.lzParse`, `Papers.arxiv_2608_03351.lzSize`: greedy LZ
  factorization and its phrase count `z(S)`.

## Main results

* `Papers.arxiv_2608_03351.lzSize_le_of_isLZLike`: optimality of the LZ factorization among
  all LZ-like factorizations.
* `Papers.arxiv_2608_03351.lzSize_le_append_right`: `z(X) ≤ z(XY)`.
* `Papers.arxiv_2608_03351.lzSize_append_le`: `z(XY) ≤ z(X) + z(Y)`.
* `Papers.arxiv_2608_03351.lzSize_map_injective`: invariance of `z` under injective renaming.
* `Papers.arxiv_2608_03351.lzParse_no_earlier_succ`: every non-last LZ phrase extended by
  one character has no earlier occurrence.
-/

public section

namespace Papers.arxiv_2608_03351

/-! ## Phrase Starting Positions -/

section PhraseStart

variable {α : Type*}

/-- The starting position `b_i = ∑_{k < i} |F_k|` of the `i`-th phrase in a factorization `ws`. -/
def phraseStart (ws : List (List α)) (i : ℕ) : ℕ := (ws.take i).flatten.length

@[simp] theorem phraseStart_zero (ws : List (List α)) : phraseStart ws 0 = 0 := by
  simp [phraseStart]

theorem phraseStart_cons_succ (u : List α) (ws : List (List α)) (i : ℕ) :
    phraseStart (u :: ws) (i + 1) = u.length + phraseStart ws i := by
  simp [phraseStart]

theorem length_take_flatten (ws : List (List α)) (i : ℕ) :
    (ws.take i).flatten.length = phraseStart ws i := by
  rfl

theorem take_flatten_eq_take_phraseStart (ws : List (List α)) (i : ℕ) :
    (ws.take i).flatten = ws.flatten.take (phraseStart ws i) := by
  have h1 : ws.flatten = (ws.take i).flatten ++ (ws.drop i).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  conv_rhs => rw [h1]
  exact (List.take_left (l₁ := (ws.take i).flatten)).symm

theorem phraseStart_succ (ws : List (List α)) {i : ℕ} (hi : i < ws.length) :
    phraseStart ws (i + 1) = phraseStart ws i + ws[i].length := by
  unfold phraseStart
  rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton,
    List.length_append]

theorem phraseStart_of_length_le (ws : List (List α)) {i : ℕ} (hi : ws.length ≤ i) :
    phraseStart ws i = ws.flatten.length := by
  simp [phraseStart, List.take_of_length_le hi]

theorem phraseStart_le_flatten_length (ws : List (List α)) (i : ℕ) :
    phraseStart ws i ≤ ws.flatten.length := by
  have h : (ws.take i).flatten ++ (ws.drop i).flatten = ws.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hlen := congrArg List.length h
  rw [List.length_append] at hlen
  unfold phraseStart
  omega

theorem phraseStart_add_length_le (ws : List (List α)) {i : ℕ} (hi : i < ws.length) :
    phraseStart ws i + ws[i].length ≤ ws.flatten.length := by
  rw [← phraseStart_succ ws hi]
  exact phraseStart_le_flatten_length ws (i + 1)

theorem phraseStart_mono (ws : List (List α)) {i j : ℕ} (hij : i ≤ j) :
    phraseStart ws i ≤ phraseStart ws j := by
  have h : ws.take i <+: ws.take j := by
    by_cases hi : i ≤ ws.length
    · rw [List.prefix_iff_eq_take, List.length_take, Nat.min_eq_left hi, List.take_take,
        Nat.min_eq_left hij]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  obtain ⟨t, ht⟩ := h
  have hlen := congrArg (fun l => l.flatten.length) ht
  simp only [List.flatten_append, List.length_append] at hlen
  unfold phraseStart
  omega

theorem phraseStart_strictMono {ws : List (List α)} (hne : ∀ u ∈ ws, u ≠ [])
    {i j : ℕ} (hij : i < j) (hj : j ≤ ws.length) :
    phraseStart ws i < phraseStart ws j := by
  have h1 : phraseStart ws i + ws[i].length ≤ phraseStart ws j := by
    rw [← phraseStart_succ ws (by omega)]
    exact phraseStart_mono ws (by omega)
  have hpos : 0 < ws[i].length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem _))
  omega

/-- Every phrase `ws[i]` equals the corresponding slice of `ws.flatten`. -/
theorem getElem_eq_take_drop_flatten (ws : List (List α)) {i : ℕ} (hi : i < ws.length) :
    ws[i] = (ws.flatten.drop (phraseStart ws i)).take ws[i].length := by
  have hsplit : ws = ws.take i ++ ws[i] :: ws.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i ws, List.drop_eq_getElem_cons hi]
  have hflat : ws.flatten = (ws.take i).flatten ++ (ws[i] ++ (ws.drop (i + 1)).flatten) := by
    have h := congrArg List.flatten hsplit
    simp only [List.flatten_append, List.flatten_cons] at h
    exact h
  have hps : (ws.take i).flatten.length = phraseStart ws i := rfl
  rw [hflat, ← hps, List.drop_left, List.take_left]

/-- Every position `p < ws.flatten.length` belongs to a phrase `i < ws.length`. -/
theorem exists_phrase_containing {ws : List (List α)} {p : ℕ} (hp : p < ws.flatten.length) :
    ∃ i : ℕ, ∃ hi : i < ws.length,
      phraseStart ws i ≤ p ∧ p < phraseStart ws i + ws[i].length := by
  induction ws generalizing p with
  | nil => simp at hp
  | cons u ws ih =>
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases hpu : p < u.length
    · refine ⟨0, by simp, by simp [phraseStart], by simpa [phraseStart] using hpu⟩
    · obtain ⟨i, hi, hlo, hhi⟩ := ih (p := p - u.length) (by omega)
      refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
      · simp only [phraseStart, List.take_succ_cons, List.flatten_cons, List.length_append] at hlo ⊢
        omega
      · simp only [phraseStart, List.take_succ_cons, List.flatten_cons, List.length_append,
          List.getElem_cons_succ] at hhi ⊢
        omega

/-- Uniqueness of the phrase containing position `p`. -/
theorem phrase_containing_unique {ws : List (List α)} {i j p : ℕ}
    (hi : i < ws.length) (hj : j < ws.length)
    (h1 : phraseStart ws i ≤ p) (h2 : p < phraseStart ws i + ws[i].length)
    (h3 : phraseStart ws j ≤ p) (h4 : p < phraseStart ws j + ws[j].length) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := phraseStart_mono ws (i := i + 1) (j := j) (by omega)
    rw [phraseStart_succ ws hi] at this
    omega
  · have := phraseStart_mono ws (i := j + 1) (j := i) (by omega)
    rw [phraseStart_succ ws hj] at this
    omega

end PhraseStart

/-! ## Earlier Occurrences and LZ-Like Factorizations -/

section LZ

variable {α : Type*}

/-- `HasEarlierOcc h u` holds when `u` is empty or has a (possibly overlapping) occurrence in
`h ++ u` starting at some position `s < h.length`. -/
def HasEarlierOcc (h u : List α) : Prop :=
  u = [] ∨ ∃ s < h.length, u <+: (h ++ u).drop s

instance instDecidableHasEarlierOcc [DecidableEq α] (h u : List α) :
    Decidable (HasEarlierOcc h u) :=
  decidable_of_iff (u = [] ∨ ∃ s ∈ List.range h.length, u <+: (h ++ u).drop s) (by
    unfold HasEarlierOcc
    refine or_congr Iff.rfl ⟨fun ⟨s, hs, hpre⟩ => ?_, fun ⟨s, hs, hpre⟩ => ?_⟩
    · exact ⟨s, List.mem_range.mp hs, hpre⟩
    · exact ⟨s, List.mem_range.mpr hs, hpre⟩)

theorem hasEarlierOcc_nil (h : List α) : HasEarlierOcc h [] := Or.inl rfl

theorem hasEarlierOcc_iff_of_ne_nil {h u : List α} (hu : u ≠ []) :
    HasEarlierOcc h u ↔ ∃ s < h.length, u <+: (h ++ u).drop s := by
  unfold HasEarlierOcc
  exact ⟨fun h => h.resolve_left hu, Or.inr⟩

theorem HasEarlierOcc.of_prefix {h u v : List α} (hu : HasEarlierOcc h u) (hvu : v <+: u) :
    HasEarlierOcc h v := by
  rcases hu with rfl | ⟨s, hs, hpre⟩
  · exact Or.inl (List.prefix_nil.mp hvu)
  · refine Or.inr ⟨s, hs, ?_⟩
    rw [List.drop_append_of_le_length hs.le] at hpre ⊢
    exact List.prefix_of_prefix_length_le (hvu.trans hpre)
      ((List.prefix_append_right_inj _).mpr hvu) (by simp)

theorem HasEarlierOcc.drop {h v : List α} (hv : HasEarlierOcc h v) (k : ℕ) :
    HasEarlierOcc (h ++ v.take k) (v.drop k) := by
  rcases hv with rfl | ⟨s, hs, hpre⟩
  · exact Or.inl (by simp)
  · refine Or.inr ⟨s + (v.take k).length, by rw [List.length_append]; omega, ?_⟩
    have hdk : v.drop (v.take k).length = v.drop k := by
      rw [List.length_take, List.drop_eq_drop_iff, Nat.min_assoc, Nat.min_self]
    rw [List.append_assoc, List.take_append_drop, ← List.drop_drop, ← hdk]
    exact hpre.drop _

theorem hasEarlierOcc_of_infix {h u : List α} (hu : u <:+: h) : HasEarlierOcc h u := by
  rcases eq_or_ne u [] with rfl | hne
  · exact hasEarlierOcc_nil h
  · obtain ⟨s, t, rfl⟩ := hu
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hne
    refine Or.inr ⟨s.length, by simp; omega, ?_⟩
    rw [List.append_assoc, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _

theorem hasEarlierOcc_prepend_history {p h u : List α} (hocc : HasEarlierOcc h u) :
    HasEarlierOcc (p ++ h) u := by
  rcases hocc with rfl | ⟨s, hs, hpre⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨p.length + s, by rw [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]
    exact hpre

theorem hasEarlierOcc_of_earlier_in_string {h u r : List α} {s : ℕ} (hs : s < h.length)
    (heq : u = ((h ++ u ++ r).drop s).take u.length) : HasEarlierOcc h u := by
  refine Or.inr ⟨s, hs, ?_⟩
  rw [List.prefix_iff_eq_take]
  have htake : ((h ++ u ++ r).drop s).take u.length = ((h ++ u).drop s).take u.length := by
    rw [List.drop_append_of_le_length (by rw [List.length_append]; omega),
      List.take_append_of_le_length (by simp only [List.length_drop, List.length_append]; omega)]
  rw [← htake]
  exact heq

/-- Inductive predicate stating that `ws` is a valid LZ-like suffix factorization starting
after prefix `h`: every phrase is nonempty and either has length `1` or has an earlier
occurrence starting before the phrase. -/
def IsLZLikeFrom : List α → List (List α) → Prop
  | _, [] => True
  | h, u :: ws =>
    u ≠ [] ∧ (u.length = 1 ∨ HasEarlierOcc h u) ∧ IsLZLikeFrom (h ++ u) ws

@[simp] theorem isLZLikeFrom_nil (h : List α) : IsLZLikeFrom h [] := trivial

@[simp] theorem isLZLikeFrom_cons (h u : List α) (ws : List (List α)) :
    IsLZLikeFrom h (u :: ws) ↔
      u ≠ [] ∧ (u.length = 1 ∨ HasEarlierOcc h u) ∧ IsLZLikeFrom (h ++ u) ws :=
  Iff.rfl

/-- An LZ-like factorization of a string `S` (Section 2.2 of `arXiv:2608.03351`). -/
def IsLZLike (S : List α) (ws : List (List α)) : Prop :=
  ws.flatten = S ∧ IsLZLikeFrom [] ws

theorem isLZLike_iff {S : List α} {ws : List (List α)} :
    IsLZLike S ws ↔ ws.flatten = S ∧ IsLZLikeFrom [] ws := by
  rfl

/-- Every phrase of length at least `2` in an LZ-like factorization has an earlier occurrence
in `S` starting before its starting position. -/
theorem isLZLike_getElem_hasEarlierOcc {S : List α} {ws : List (List α)}
    (h : IsLZLike S ws) {i : ℕ} (hi : i < ws.length) (hlen : 2 ≤ ws[i].length) :
    ∃ s < phraseStart ws i, (S.drop s).take ws[i].length = ws[i] := by
  have hflat : ws.flatten = S := h.1
  have hrep_i : ∀ (p : List α) (us : List (List α)) (idx : ℕ) (hidx : idx < us.length),
      IsLZLikeFrom p us → 2 ≤ us[idx].length →
      HasEarlierOcc (p ++ (us.take idx).flatten) us[idx] := by
    intro p us
    induction us generalizing p with
    | nil => intro _ hidx; simp at hidx
    | cons u us ih =>
      intro idx hidx hfrom hlen2
      cases idx with
      | zero =>
        rcases hfrom with ⟨_, hu1 | hrep, _⟩
        · simp at hlen2; omega
        · simpa using hrep
      | succ idx =>
        have hih := ih (p ++ u) idx (by simpa using hidx) hfrom.2.2 (by simpa using hlen2)
        simpa [List.append_assoc] using hih
  have hrep := hrep_i [] ws i hi h.2 hlen
  simp only [List.nil_append] at hrep
  have hne : ws[i] ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨s, hs_lt, hs_pre⟩ := (hasEarlierOcc_iff_of_ne_nil hne).mp hrep
  refine ⟨s, hs_lt, ?_⟩
  set b := phraseStart ws i
  have h1 : (ws.take i).flatten ++ ws[i] = S.take (b + ws[i].length) := by
    rw [List.take_add, take_flatten_eq_take_phraseStart ws i, hflat]
    congr 1
    exact getElem_eq_take_drop_flatten ws hi |>.trans (by rw [hflat])
  rw [h1] at hs_pre
  have h2 : ws[i] = ((S.take (b + ws[i].length)).drop s).take ws[i].length :=
    List.prefix_iff_eq_take.mp hs_pre
  have hs_lt_b : s < b := hs_lt
  have h3 : ((S.take (b + ws[i].length)).drop s).take ws[i].length =
      (S.drop s).take ws[i].length := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact (h2.trans h3).symm

theorem ne_nil_of_isLZLikeFrom :
    ∀ {h : List α} {ws : List (List α)}, IsLZLikeFrom h ws → ∀ u ∈ ws, u ≠ []
  | _, [], _, _, hu => nomatch hu
  | _, _ :: _, ⟨hne, _, hws⟩, _, hu =>
    (List.mem_cons.mp hu).elim (· ▸ hne) (ne_nil_of_isLZLikeFrom hws _)

theorem isLZLikeFrom_append {h : List α} {ws₁ ws₂ : List (List α)}
    (h₁ : IsLZLikeFrom h ws₁) (h₂ : IsLZLikeFrom (h ++ ws₁.flatten) ws₂) :
    IsLZLikeFrom h (ws₁ ++ ws₂) := by
  induction ws₁ generalizing h with
  | nil => simpa using h₂
  | cons u ws₁ ih =>
    obtain ⟨hne, hrep, hrest⟩ := h₁
    refine ⟨hne, hrep, ih hrest ?_⟩
    simpa [List.append_assoc] using h₂

theorem isLZLikeFrom_prepend_history (p : List α) :
    ∀ {h : List α} {ws : List (List α)}, IsLZLikeFrom h ws → IsLZLikeFrom (p ++ h) ws
  | _, [], _ => trivial
  | h, u :: ws, ⟨hne, hrep, hrest⟩ => by
    refine ⟨hne, hrep.imp id hasEarlierOcc_prepend_history, ?_⟩
    rw [List.append_assoc]
    exact isLZLikeFrom_prepend_history p hrest

/-- Length of the longest prefix of `r` with an earlier occurrence in `h ++ r`. -/
def lzCopyLen [DecidableEq α] (h r : List α) : ℕ :=
  Nat.findGreatest (fun ℓ => HasEarlierOcc h (r.take ℓ)) r.length

theorem lzCopyLen_le_length [DecidableEq α] (h r : List α) : lzCopyLen h r ≤ r.length :=
  Nat.findGreatest_le _

theorem hasEarlierOcc_take_lzCopyLen [DecidableEq α] (h r : List α) :
    HasEarlierOcc h (r.take (lzCopyLen h r)) :=
  Nat.findGreatest_spec (P := fun ℓ => HasEarlierOcc h (r.take ℓ)) (Nat.zero_le _)
    (hasEarlierOcc_nil h)

theorem le_lzCopyLen [DecidableEq α] {h r u : List α} (hu : HasEarlierOcc h u) (hur : u <+: r) :
    u.length ≤ lzCopyLen h r :=
  Nat.le_findGreatest hur.length_le (List.prefix_iff_eq_take.mp hur ▸ hu)

/-- Greedy LZ factorization helper with fuel `n`. Each phrase has length
`max (lzCopyLen h rest) 1`, matching Section 2.2 of `arXiv:2608.03351`. -/
def lzParseAux [DecidableEq α] : ℕ → List α → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, h, a :: r =>
    let len := max (lzCopyLen h (a :: r)) 1
    (a :: r).take len :: lzParseAux n (h ++ (a :: r).take len) ((a :: r).drop len)

/-- The greedy Lempel--Ziv factorization of `S` (without trailing character). -/
def lzParse [DecidableEq α] (S : List α) : List (List α) :=
  lzParseAux S.length [] S

/-- The number of phrases `z(S)` in the Lempel--Ziv factorization of `S`. -/
noncomputable def lzSize (S : List α) : ℕ := by
  classical exact (lzParse S).length

private theorem lzParseAux_nil [DecidableEq α] (n : ℕ) (h : List α) :
    lzParseAux n h [] = [] := by
  cases n <;> rfl

private theorem flatten_lzParseAux [DecidableEq α] :
    ∀ (n : ℕ) (h r : List α), r.length ≤ n → (lzParseAux n h r).flatten = r
  | 0, _, r, hr => by
    simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hr), lzParseAux]
  | _ + 1, _, [], _ => rfl
  | n + 1, h, a :: r, hr => by
    simp only [lzParseAux, List.flatten_cons]
    have hdrop : ((a :: r).drop (max (lzCopyLen h (a :: r)) 1)).length ≤ n := by
      simp only [List.length_drop, List.length_cons] at hr ⊢
      omega
    rw [flatten_lzParseAux n _ _ hdrop, List.take_append_drop]

@[simp] theorem flatten_lzParse [DecidableEq α] (S : List α) : (lzParse S).flatten = S :=
  flatten_lzParseAux S.length [] S le_rfl

private theorem isLZLikeFrom_lzParseAux [DecidableEq α] :
    ∀ (n : ℕ) (h r : List α), IsLZLikeFrom h (lzParseAux n h r)
  | 0, _, _ => trivial
  | _ + 1, _, [] => trivial
  | n + 1, h, a :: r => by
    simp only [lzParseAux, isLZLikeFrom_cons]
    refine ⟨?_, ?_, isLZLikeFrom_lzParseAux n _ _⟩
    · intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take, List.length_cons, List.length_nil] at hlen
      omega
    · by_cases hc : lzCopyLen h (a :: r) = 0
      · left; simp [hc]
      · right
        have hmax : max (lzCopyLen h (a :: r)) 1 = lzCopyLen h (a :: r) := by omega
        rw [hmax]
        exact hasEarlierOcc_take_lzCopyLen h (a :: r)

/-- The greedy LZ factorization is an LZ-like factorization of `S`. -/
theorem isLZLike_lzParse [DecidableEq α] (S : List α) : IsLZLike S (lzParse S) :=
  ⟨flatten_lzParse S, isLZLikeFrom_lzParseAux S.length [] S⟩

private theorem lz_exchange_step [DecidableEq α] {h h' r u s : List α}
    (heq : h ++ r = h' ++ (u ++ s)) (hh : h'.length ≤ h.length)
    (hrep : u.length = 1 ∨ HasEarlierOcc h' u) :
    h'.length + u.length ≤ h.length + min (max (lzCopyLen h r) 1) r.length := by
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  obtain hle | hlt := le_or_gt (h'.length + u.length) h.length
  · omega
  generalize hk : h.length - h'.length = k
  have hku : k < u.length := by omega
  rcases hrep with hu1 | hrep
  · omega
  · obtain ⟨rfl, rfl⟩ : h = h' ++ u.take k ∧ r = u.drop k ++ s := by
      rw [← List.take_append_drop k u, List.append_assoc (u.take k),
        ← List.append_assoc h'] at heq
      exact List.append_inj heq (by simp only [List.length_append, List.length_take]; omega)
    have hle_copy := le_lzCopyLen (hrep.drop k) (List.prefix_append (u.drop k) s)
    simp only [List.length_drop, List.length_append, List.length_take] at hle_copy ⊢
    omega

private theorem length_lzParseAux_le [DecidableEq α] :
    ∀ (ws : List (List α)) (n : ℕ) (h h' r : List α), r.length ≤ n →
      h ++ r = h' ++ ws.flatten → h'.length ≤ h.length → IsLZLikeFrom h' ws →
      (lzParseAux n h r).length ≤ ws.length
  | [], n, h, h', r, _, heq, hh, _ => by
    have hlen := congrArg List.length heq
    simp only [List.flatten_nil, List.append_nil, List.length_append] at hlen
    have hr0 : r.length = 0 := by omega
    rw [List.eq_nil_of_length_eq_zero hr0, lzParseAux_nil]
  | _ :: _, 0, _, _, _, _, _, _, _ => by simp [lzParseAux]
  | _ :: _, _ + 1, _, _, [], _, _, _, _ => by simp [lzParseAux]
  | u :: ws, n + 1, h, h', a :: r, hr, heq, hh, ⟨_, hrep, hws⟩ => by
    rw [List.flatten_cons] at heq
    have hstep := lz_exchange_step heq hh hrep
    simp only [lzParseAux, List.length_cons]
    refine Nat.succ_le_succ (length_lzParseAux_le ws n _ (h' ++ u) _
      (by simp only [List.length_drop, List.length_cons] at hr ⊢; omega) ?_ ?_ hws)
    · rw [List.append_assoc, List.take_append_drop, heq, List.append_assoc]
    · simp only [List.length_append, List.length_take] at hstep ⊢
      omega

theorem length_lzParse_le_of_isLZLike [DecidableEq α] {S : List α} {ws : List (List α)}
    (hws : IsLZLike S ws) : (lzParse S).length ≤ ws.length :=
  length_lzParseAux_le ws S.length [] [] S le_rfl (by simp [hws.1]) le_rfl hws.2

theorem lzSize_eq_length_lzParse [DecidableEq α] (S : List α) :
    lzSize S = (lzParse S).length := by
  unfold lzSize
  congr 1
  exact congrFun (congrArg (@lzParse α) (Subsingleton.elim _ _)) S

/-- Optimality of the LZ factorization among all LZ-like factorizations. -/
theorem lzSize_le_of_isLZLike {S : List α} {ws : List (List α)} (hws : IsLZLike S ws) :
    lzSize S ≤ ws.length := by
  classical
  rw [lzSize_eq_length_lzParse]
  exact length_lzParse_le_of_isLZLike hws

@[simp] theorem lzSize_nil : lzSize ([] : List α) = 0 := by
  classical
  rw [lzSize_eq_length_lzParse, lzParse]
  rfl

theorem lzSize_pos {S : List α} (hS : S ≠ []) : 0 < lzSize S := by
  classical
  rw [lzSize_eq_length_lzParse]
  rcases List.exists_cons_of_ne_nil hS with ⟨a, r, rfl⟩
  simp [lzParse, lzParseAux]

theorem isLZLikeFrom_singletons (h S : List α) :
    IsLZLikeFrom h (S.map fun c => [c]) := by
  induction S generalizing h with
  | nil => exact trivial
  | cons a r ih =>
    simp only [List.map_cons, isLZLikeFrom_cons, ne_eq, List.cons_ne_self, not_false_eq_true,
      List.length_singleton, true_or, true_and]
    exact ih (h ++ [a])

theorem lzSize_le_length (S : List α) : lzSize S ≤ S.length := by
  have hflat : (S.map fun c => [c]).flatten = S := by
    induction S with
    | nil => rfl
    | cons a r ih => simp [ih]
  have h : IsLZLike S (S.map fun c => [c]) := ⟨hflat, isLZLikeFrom_singletons [] S⟩
  simpa using lzSize_le_of_isLZLike h

private theorem exists_isLZLike_prefix :
    ∀ (ws : List (List α)) (h X Y : List α), ws.flatten = X ++ Y → IsLZLikeFrom h ws →
      ∃ ws', ws'.flatten = X ∧ IsLZLikeFrom h ws' ∧ ws'.length ≤ ws.length
  | [], _, X, _, hflat, _ => by
    have hX : X = [] := by
      have hlen := congrArg List.length hflat
      simp only [List.flatten_nil, List.length_nil, List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], hX.symm, trivial, le_rfl⟩
  | u :: ws, h, X, Y, hflat, ⟨hne, hrep, hrest⟩ => by
    by_cases hX0 : X = []
    · exact ⟨[], hX0.symm, trivial, Nat.zero_le _⟩
    · rw [List.flatten_cons] at hflat
      by_cases huX : u.length ≤ X.length
      · have hsplit : X ++ Y = X.take u.length ++ (X.drop u.length ++ Y) := by
          rw [← List.append_assoc, List.take_append_drop]
        rw [hsplit] at hflat
        obtain ⟨hu_eq, htail⟩ := List.append_inj hflat (by simp [huX])
        obtain ⟨ws', hws'_flat, hws'_lz, hws'_len⟩ :=
          exists_isLZLike_prefix ws (h ++ u) (X.drop u.length) Y htail hrest
        refine ⟨u :: ws', ?_, ⟨hne, hrep, hws'_lz⟩, Nat.succ_le_succ hws'_len⟩
        rw [List.flatten_cons, hws'_flat]
        conv_lhs => arg 1; rw [hu_eq]
        exact List.take_append_drop u.length X
      · have hXpre : X <+: u := by
          have h1 : u ++ ws.flatten = u.take X.length ++ (u.drop X.length ++ ws.flatten) := by
            rw [← List.append_assoc, List.take_append_drop]
          rw [h1] at hflat
          have hXeq := (List.append_inj hflat (by simp; omega)).1
          exact hXeq ▸ List.take_prefix X.length u
        refine ⟨[X], by simp, ⟨hX0, ?_, trivial⟩, by simp⟩
        rcases hrep with hu1 | hrep
        · have hXpos : 0 < X.length := List.length_pos_of_ne_nil hX0
          omega
        · exact Or.inr (hrep.of_prefix hXpre)

/-- Monotonicity of `z` under appending a suffix: `z(X) ≤ z(XY)`. -/
theorem lzSize_le_append_right (X Y : List α) : lzSize X ≤ lzSize (X ++ Y) := by
  classical
  obtain ⟨ws', hflat, hlz, hlen⟩ :=
    exists_isLZLike_prefix (lzParse (X ++ Y)) [] X Y (flatten_lzParse _) (isLZLike_lzParse _).2
  calc
    lzSize X ≤ ws'.length := lzSize_le_of_isLZLike ⟨hflat, hlz⟩
    _ ≤ (lzParse (X ++ Y)).length := hlen
    _ = lzSize (X ++ Y) := (lzSize_eq_length_lzParse _).symm

/-- Subadditivity of `z`: `z(XY) ≤ z(X) + z(Y)`. -/
theorem lzSize_append_le (X Y : List α) : lzSize (X ++ Y) ≤ lzSize X + lzSize Y := by
  classical
  have hX := isLZLike_lzParse X
  have hY := isLZLike_lzParse Y
  have hXY : IsLZLike (X ++ Y) (lzParse X ++ lzParse Y) := by
    refine ⟨by simp [hX.1, hY.1], isLZLikeFrom_append hX.2 ?_⟩
    simpa [hX.1] using isLZLikeFrom_prepend_history X hY.2
  have hle := lzSize_le_of_isLZLike hXY
  simpa [lzSize_eq_length_lzParse] using hle

/-- A unary run `c^ℓ` has LZ size at most `2`. -/
theorem lzSize_replicate_le_two (ℓ : ℕ) (c : α) : lzSize (List.replicate ℓ c) ≤ 2 := by
  cases ℓ with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      calc lzSize (List.replicate 1 c) ≤ (List.replicate 1 c).length := lzSize_le_length _
        _ ≤ 2 := by simp
    | succ m =>
      have hws : IsLZLike (List.replicate (m + 2) c) [[c], List.replicate (m + 1) c] := by
        refine ⟨by simp [List.replicate_succ], ?_⟩
        refine ⟨by simp, Or.inl rfl, by simp, Or.inr ?_, trivial⟩
        refine Or.inr ⟨0, by simp, ?_⟩
        simp only [List.nil_append, List.drop_zero, List.prefix_iff_eq_take]
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.length_replicate] at hi
        simp only [List.getElem_replicate, List.getElem_take]
        cases i with
        | zero => simp
        | succ j => simp
      simpa using lzSize_le_of_isLZLike hws

theorem hasEarlierOcc_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    {h u : List α} : HasEarlierOcc (h.map f) (u.map f) ↔ HasEarlierOcc h u := by
  unfold HasEarlierOcc
  constructor
  · rintro (h0 | ⟨s, hs, hpre⟩)
    · exact Or.inl (List.map_eq_nil_iff.mp h0)
    · refine Or.inr ⟨s, by simpa using hs, ?_⟩
      rw [← List.map_append, ← List.map_drop] at hpre
      obtain ⟨t, ht⟩ := hpre
      rw [List.prefix_iff_eq_take]
      apply List.map_injective_iff.mpr hf
      rw [List.map_take, ← ht, ← List.length_map (f := f), List.take_left]
  · rintro (rfl | ⟨s, hs, hpre⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨s, by simpa using hs, ?_⟩
      rw [← List.map_append, ← List.map_drop]
      exact hpre.map f

theorem isLZLikeFrom_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {h : List α} {ws : List (List α)},
      IsLZLikeFrom (h.map f) (ws.map (List.map f)) ↔ IsLZLikeFrom h ws
  | _, [] => Iff.rfl
  | h, u :: ws => by
    simp only [List.map_cons, isLZLikeFrom_cons, ne_eq, List.map_eq_nil_iff, List.length_map,
      hasEarlierOcc_map_iff hf]
    rw [← List.map_append, isLZLikeFrom_map_iff hf]

/-- `lzSize` is invariant under injective character renaming. -/
theorem lzSize_map_injective {β : Type*} {f : α → β} (hf : Function.Injective f) (S : List α) :
    lzSize (S.map f) = lzSize S := by
  classical
  apply le_antisymm
  · have h := isLZLike_lzParse S
    have hmap : IsLZLike (S.map f) ((lzParse S).map (List.map f)) := by
      refine ⟨?_, (isLZLikeFrom_map_iff hf).mpr h.2⟩
      rw [← List.map_flatten, h.1]
    simpa [lzSize_eq_length_lzParse] using lzSize_le_of_isLZLike hmap
  · have h := isLZLike_lzParse (S.map f)
    have hpull : ∀ (ws : List (List β)) (h₁ r₁ : List α),
        ws.flatten = r₁.map f → IsLZLikeFrom (h₁.map f) ws →
        ∃ ws' : List (List α), ws'.flatten = r₁ ∧ IsLZLikeFrom h₁ ws' ∧ ws'.length = ws.length := by
      intro ws
      induction ws with
      | nil =>
        intro h₁ r₁ hfl _
        have hr : r₁ = [] := List.map_eq_nil_iff.mp hfl.symm
        exact ⟨[], hr.symm, trivial, rfl⟩
      | cons u ws ih =>
        intro h₁ r₁ hfl ⟨hne, hrep, hrest⟩
        rw [List.flatten_cons] at hfl
        have hlen_le : u.length ≤ r₁.length := by
          have := congrArg List.length hfl
          simp only [List.length_append, List.length_map] at this
          omega
        have hu_eq : (r₁.take u.length).map f = u := by
          have := congrArg (List.take u.length) hfl
          rw [List.take_left, ← List.map_take] at this
          exact this.symm
        have hrest_eq : ws.flatten = (r₁.drop u.length).map f := by
          have := congrArg (List.drop u.length) hfl
          rw [List.drop_left, ← List.map_drop] at this
          exact this
        have hrep' : (r₁.take u.length).length = 1 ∨ HasEarlierOcc h₁ (r₁.take u.length) := by
          rcases hrep with hu1 | hrep
          · left; rw [List.length_take_of_le hlen_le, hu1]
          · right; exact (hasEarlierOcc_map_iff hf).mp (hu_eq.symm ▸ hrep)
        have hrest' : IsLZLikeFrom ((h₁ ++ r₁.take u.length).map f) ws := by
          rw [List.map_append, hu_eq]; exact hrest
        obtain ⟨ws', hws'_fl, hws'_lz, hws'_len⟩ := ih (h₁ ++ r₁.take u.length) (r₁.drop u.length)
          hrest_eq hrest'
        refine ⟨r₁.take u.length :: ws', ?_, ⟨?_, hrep', hws'_lz⟩, by simp [hws'_len]⟩
        · rw [List.flatten_cons, hws'_fl, List.take_append_drop]
        · intro heq; exact hne (by rw [← hu_eq, heq, List.map_nil])
    obtain ⟨ws', hfl', hlz', hlen'⟩ := hpull (lzParse (S.map f)) [] S h.1 h.2
    calc
      lzSize S ≤ ws'.length := lzSize_le_of_isLZLike ⟨hfl', hlz'⟩
      _ = (lzParse (S.map f)).length := hlen'
      _ = lzSize (S.map f) := (lzSize_eq_length_lzParse _).symm

private theorem lzParseAux_not_hasEarlierOcc_succ [DecidableEq α] :
    ∀ (n : ℕ) (h r : List α) (i : ℕ), r.length ≤ n →
      ∀ (hi : i + 1 < (lzParseAux n h r).length),
      ¬ HasEarlierOcc (h ++ r.take (phraseStart (lzParseAux n h r) i))
          ((r.drop (phraseStart (lzParseAux n h r) i)).take
            (((lzParseAux n h r)[i]'(by omega)).length + 1))
  | 0, _, _, _, _, hi => by simp [lzParseAux] at hi
  | _ + 1, _, [], _, _, hi => by simp [lzParseAux] at hi
  | n + 1, h, a :: r, 0, _, hi => by
    simp only [lzParseAux, List.length_cons] at hi ⊢
    set L := max (lzCopyLen h (a :: r)) 1
    have hdrop_ne : (a :: r).drop L ≠ [] := by
      intro hnil
      rw [hnil, lzParseAux_nil] at hi
      simp at hi
    have hL_lt : L < (a :: r).length := by
      by_contra hge
      exact hdrop_ne (List.drop_eq_nil_of_le (by omega))
    have hlen_eq : ((a :: r).take L).length = L := List.length_take_of_le hL_lt.le
    simp only [phraseStart_zero, List.take_zero, List.append_nil, List.drop_zero,
      List.getElem_cons_zero]
    intro hrep
    change HasEarlierOcc h ((a :: r).take (((a :: r).take L).length + 1)) at hrep
    rw [hlen_eq] at hrep
    have hle := le_lzCopyLen hrep (List.take_prefix (L + 1) (a :: r))
    have hlen1 : ((a :: r).take (L + 1)).length = L + 1 := List.length_take_of_le (by omega)
    rw [hlen1] at hle
    omega
  | n + 1, h, a :: r, i + 1, hr, hi => by
    simp only [lzParseAux, List.length_cons] at hi ⊢
    set L := max (lzCopyLen h (a :: r)) 1
    have hdrop_le : ((a :: r).drop L).length ≤ n := by
      simp only [List.length_drop, List.length_cons] at hr ⊢
      omega
    have hih := lzParseAux_not_hasEarlierOcc_succ n (h ++ (a :: r).take L) ((a :: r).drop L) i
      hdrop_le (by omega)
    have hL_le : L ≤ (a :: r).length := by
      by_contra hgt
      have hnil : (a :: r).drop L = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, lzParseAux_nil] at hi
      simp at hi
    have htakeL : ((a :: r).take L).length = L := List.length_take_of_le hL_le
    set rest := lzParseAux n (h ++ (a :: r).take L) ((a :: r).drop L)
    have hps : phraseStart ((a :: r).take L :: rest) (i + 1) = L + phraseStart rest i := by
      simp [phraseStart, htakeL]
    change ¬ HasEarlierOcc (h ++ (a :: r).take (phraseStart ((a :: r).take L :: rest) (i + 1)))
      (((a :: r).drop (phraseStart ((a :: r).take L :: rest) (i + 1))).take
        ((((a :: r).take L :: rest)[i + 1]'(by simp [rest]; omega)).length + 1))
    rw [hps, List.getElem_cons_succ]
    have hhist : h ++ (a :: r).take (L + phraseStart rest i) =
        (h ++ (a :: r).take L) ++ ((a :: r).drop L).take (phraseStart rest i) := by
      rw [List.append_assoc, List.take_add]
    have hdrop_eq : (a :: r).drop (L + phraseStart rest i) =
        ((a :: r).drop L).drop (phraseStart rest i) := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hhist, hdrop_eq]
    exact hih

/-- For every non-last phrase `i` of `lzParse S`, the substring `S[b_i .. b_i + |F_i|]` of length
`|F_i| + 1` has no earlier occurrence starting at any `q < b_i`. -/
theorem lzParse_no_earlier_succ [DecidableEq α] (S : List α) {i : ℕ}
    (hi : i + 1 < (lzParse S).length) :
    ∀ q < phraseStart (lzParse S) i,
      (S.drop q).take (((lzParse S)[i]'(by omega)).length + 1) ≠
        (S.drop (phraseStart (lzParse S) i)).take (((lzParse S)[i]'(by omega)).length + 1) := by
  intro q hqb heq
  set b := phraseStart (lzParse S) i
  set len := ((lzParse S)[i]'(by omega)).length
  have hnot := lzParseAux_not_hasEarlierOcc_succ S.length [] S i le_rfl hi
  simp only [List.nil_append] at hnot
  have hblen : b + len < S.length := by
    have h1 := phraseStart_add_length_le (lzParse S) (i := i + 1) hi
    rw [phraseStart_succ (lzParse S) (by omega), flatten_lzParse] at h1
    have hpos : 0 < ((lzParse S)[i + 1]'hi).length :=
      List.length_pos_of_ne_nil
        (ne_nil_of_isLZLikeFrom (isLZLike_lzParse S).2 _ (List.getElem_mem _))
    omega
  have hS : S.take b ++ (S.drop b).take (len + 1) ++ (S.drop b).drop (len + 1) = S := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hrep : HasEarlierOcc (S.take b) ((S.drop b).take (len + 1)) := by
    apply hasEarlierOcc_of_earlier_in_string (r := (S.drop b).drop (len + 1)) (s := q)
    · rw [List.length_take_of_le (by omega)]; exact hqb
    · rw [hS, List.length_take_of_le (by simp; omega)]
      exact heq.symm
  exact hnot hrep

/-- Helper for LZ-like upper bounds: if `u` agrees with an earlier slice `v <:+: h` except at
most one position `p`, then `u` can be partitioned into at most `3` LZ-like phrases after `h`. -/
theorem exists_lzLikeFrom_of_agree_except_one {h u v : List α} (hv : v <:+: h)
    (hlen : u.length = v.length) (p : ℕ)
    (hagree : ∀ i (hi : i < u.length), i ≠ p → u[i] = v[i]'(by omega)) :
    ∃ ws : List (List α), ws.flatten = u ∧ IsLZLikeFrom h ws ∧ ws.length ≤ 3 := by
  have hcopy (a b : ℕ) (hab : a ≤ b) (hbu : b ≤ u.length)
      (hsub : ∀ i, a ≤ i → i < b → i ≠ p) :
      ∀ h', h <+: h' → HasEarlierOcc h' ((u.drop a).take (b - a)) := by
    intro h' hh'
    have heq : (u.drop a).take (b - a) = (v.drop a).take (b - a) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      simp only [List.length_take, List.length_drop] at hi
      simp only [List.getElem_take, List.getElem_drop]
      exact hagree (a + i) (by omega) (hsub (a + i) (by omega) (by omega))
    rw [heq]
    have hinf : (v.drop a).take (b - a) <:+: h' := by
      have h1 : (v.drop a).take (b - a) <:+: v :=
        ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
      exact (h1.trans hv).trans hh'.isInfix
    exact hasEarlierOcc_of_infix hinf
  by_cases hp : p < u.length
  · set pref := u.take p
    set mid : List α := [u[p]]
    set suff := u.drop (p + 1)
    have hu_eq : u = pref ++ mid ++ suff := by
      have h1 : u = u.take p ++ u.drop p := (List.take_append_drop p u).symm
      rw [h1, List.drop_eq_getElem_cons hp]
      simp [pref, mid, suff]
    have hpref_occ : HasEarlierOcc h pref := by
      simpa [pref] using hcopy 0 p (Nat.zero_le _) hp.le (fun i _ hi => by omega) h List.prefix_rfl
    have hsuff_occ : ∀ h', h <+: h' → HasEarlierOcc h' suff := by
      intro h' hh'
      have h1 := hcopy (p + 1) u.length (by omega) le_rfl (fun i hi _ => by omega) h' hh'
      have heq : (u.drop (p + 1)).take (u.length - (p + 1)) = suff := by
        exact List.take_of_length_le (by simp)
      rwa [heq] at h1
    by_cases h1 : pref = [] <;> by_cases h2 : suff = []
    · exact ⟨[mid], by simp [hu_eq, h1, h2], ⟨by simp [mid], Or.inl rfl, trivial⟩, by simp⟩
    · refine ⟨[mid, suff], by simp [hu_eq, h1], ?_, by simp⟩
      exact ⟨by simp [mid], Or.inl rfl, h2, Or.inr (hsuff_occ _ (List.prefix_append _ _)), trivial⟩
    · refine ⟨[pref, mid], by simp [hu_eq, h2], ?_, by simp⟩
      exact ⟨h1, Or.inr hpref_occ, by simp [mid], Or.inl rfl, trivial⟩
    · refine ⟨[pref, mid, suff], by simp [hu_eq], ?_, by simp⟩
      refine ⟨h1, Or.inr hpref_occ, by simp [mid], Or.inl rfl, h2, Or.inr ?_, trivial⟩
      exact hsuff_occ _ ((List.prefix_append _ _).trans (List.prefix_append _ _))
  · by_cases hu0 : u = []
    · exact ⟨[], hu0.symm, trivial, by simp⟩
    · have heq : u = v := List.ext_getElem hlen fun i hi _ => hagree i hi (by omega)
      refine ⟨[u], by simp, ⟨hu0, Or.inr (heq ▸ hasEarlierOcc_of_infix hv), trivial⟩, by simp⟩

/-- Helper for LZ-like upper bounds: if `u` agrees with an earlier slice `v <:+: h` except at
most two positions `p₁` and `p₂`, then `u` can be partitioned into at most `5` LZ-like phrases. -/
theorem exists_lzLikeFrom_of_agree_except_two {h u v : List α} (hv : v <:+: h)
    (hlen : u.length = v.length) (p₁ p₂ : ℕ)
    (hagree : ∀ i (hi : i < u.length), i ≠ p₁ → i ≠ p₂ → u[i] = v[i]'(by omega)) :
    ∃ ws : List (List α), ws.flatten = u ∧ IsLZLikeFrom h ws ∧ ws.length ≤ 5 := by
  by_cases hp1 : p₁ < u.length
  · set u₁ := u.take p₁
    set c₁ : List α := [u[p₁]]
    set u₂ := u.drop (p₁ + 1)
    have hu_split : u = u₁ ++ c₁ ++ u₂ := by
      have h1 : u = u.take p₁ ++ u.drop p₁ := (List.take_append_drop p₁ u).symm
      rw [h1, List.drop_eq_getElem_cons hp1]
      simp [u₁, c₁, u₂]
    by_cases h12 : p₂ < p₁
    · obtain ⟨ws₁, hfl₁, hlz₁, hlen₁⟩ := exists_lzLikeFrom_of_agree_except_one
        (h := h) (u := u₁) (v := v.take p₁)
        ((List.take_prefix _ _).isInfix.trans hv) (by simp [u₁, hlen]) p₂
        (fun i hi hne => by
          simp only [u₁, List.length_take] at hi
          simp only [u₁, List.getElem_take]
          exact hagree i (by omega) (by omega) hne)
      have hu₂_eq : u₂ = v.drop (p₁ + 1) := by
        apply List.ext_getElem (by simp [u₂, hlen])
        intro i hi _
        simp only [u₂, List.length_drop] at hi
        simp only [u₂, List.getElem_drop]
        exact hagree (p₁ + 1 + i) (by omega) (by omega) (by omega)
      have hu₂_inf : u₂ <:+: h ++ u₁ ++ c₁ := by
        rw [hu₂_eq]
        exact ((List.drop_suffix _ _).isInfix.trans hv).trans
          ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
      by_cases hu₂0 : u₂ = []
      · refine ⟨ws₁ ++ [c₁], by simp [hu_split, hfl₁, hu₂0], ?_, by simp; omega⟩
        exact isLZLikeFrom_append hlz₁ (by simp [c₁])
      · refine ⟨ws₁ ++ [c₁, u₂], by simp [hu_split, hfl₁], ?_, by simp; omega⟩
        refine isLZLikeFrom_append hlz₁ ?_
        rw [hfl₁]
        refine ⟨by simp [c₁], Or.inl rfl, hu₂0, Or.inr ?_, trivial⟩
        exact hasEarlierOcc_of_infix (by simpa [List.append_assoc] using hu₂_inf)
    · have hu₁_eq : u₁ = v.take p₁ := by
        apply List.ext_getElem (by simp [u₁, hlen])
        intro i hi _
        simp only [u₁, List.length_take] at hi
        simp only [u₁, List.getElem_take]
        exact hagree i (by omega) (by omega) (by omega)
      have hu₁_inf : u₁ <:+: h := hu₁_eq ▸ (List.take_prefix _ _).isInfix.trans hv
      obtain ⟨ws₂, hfl₂, hlz₂, hlen₂⟩ := exists_lzLikeFrom_of_agree_except_one
        (h := h ++ u₁ ++ c₁) (u := u₂) (v := v.drop (p₁ + 1))
        (((List.drop_suffix _ _).isInfix.trans hv).trans
          ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix)
        (by simp [u₂, hlen]) (p₂ - (p₁ + 1))
        (fun i hi hne => by
          simp only [u₂, List.length_drop] at hi
          simp only [u₂, List.getElem_drop]
          exact hagree (p₁ + 1 + i) (by omega) (by omega) (by omega))
      by_cases hu₁0 : u₁ = []
      · refine ⟨c₁ :: ws₂, by simp [hu_split, hu₁0, hfl₂], ?_, by simp; omega⟩
        exact ⟨by simp [c₁], Or.inl rfl, by simpa [hu₁0] using hlz₂⟩
      · refine ⟨u₁ :: c₁ :: ws₂, by simp [hu_split, hfl₂], ?_, by simp; omega⟩
        refine ⟨hu₁0, Or.inr (hasEarlierOcc_of_infix hu₁_inf), by simp [c₁], Or.inl rfl, ?_⟩
        simpa [List.append_assoc] using hlz₂
  · obtain ⟨ws, hfl, hlz, hlen'⟩ := exists_lzLikeFrom_of_agree_except_one hv hlen p₂
      (fun i hi hne => hagree i hi (by omega) hne)
    exact ⟨ws, hfl, hlz, by omega⟩

end LZ

end Papers.arxiv_2608_03351
