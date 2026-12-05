module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gabric, Wazed Imam, Lukas Janik
   Jones, Joe Sawada, "Decoding universal cycles for t-subsets and t-multisets by decoding
   bounded-weight de Bruijn sequences", arXiv:2603.11934 (v1), https://arxiv.org/abs/2603.11934v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11934.GranddaddyDecoding

/-!
# Duval Linear-Time Necklace Testing and `splitIdxFast`

Formalizes Duval's linear-time prenecklace period and necklace membership test together with
the quadratic-time, linear-space canonical longest-suffix necklace decomposition used in
Sections 3 and 4 of Gabric, Imam, Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard
Lean axioms, independent of `Finset` / `necklaces` enumeration.

## Main declarations

- `Papers.arxiv_2603_11934.repeatToLen`, `Papers.arxiv_2603_11934.IsPrenecklace`,
  `Papers.arxiv_2603_11934.duvalLoop`, `Papers.arxiv_2603_11934.duvalPeriod?`,
  `Papers.arxiv_2603_11934.isPrenecklaceFast`, `Papers.arxiv_2603_11934.isNecklaceFast`,
  `Papers.arxiv_2603_11934.isNecklaceFast_eq_decide`,
  `Papers.arxiv_2603_11934.duvalPeriod?_eq_some_iff`,
  `Papers.arxiv_2603_11934.isPrenecklaceFast_iff`,
  `Papers.arxiv_2603_11934.isLyndon_take_append_succ_of_duvalPeriod?`,
  `Papers.arxiv_2603_11934.stepsIsNecklaceFast`, `Papers.arxiv_2603_11934.spaceIsNecklaceFast`.
- `Papers.arxiv_2603_11934.splitIdxFast`, `Papers.arxiv_2603_11934.splitPFast`,
  `Papers.arxiv_2603_11934.splitQFast`, `Papers.arxiv_2603_11934.splitIdxFast_eq_splitIdx`,
  `Papers.arxiv_2603_11934.stepsSplitIdxFast`, `Papers.arxiv_2603_11934.spaceSplitIdxFast`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 3 (line 326)
  and Section 4 (lines 492, 608).
-/

public section

namespace Papers.arxiv_2603_11934

/-! ### Basic private word and order helpers -/

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem append_lt_append_of_not_isPrefix {r s : List ℕ} (hrs : r < s)
    (hnp : ¬ r <+: s) (t u : List ℕ) : r ++ t < s ++ u := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hrs with hsp | ⟨idx, _, hpre, hlt⟩
  · exact absurd hsp.isPrefix hnp
  · refine lt_of_take_eq_of_getElem_lt (idx := idx) (by simp; omega) (by simp; omega)
      (fun j hj ↦ by rw [List.getElem_append_left (by omega),
        List.getElem_append_left (by omega)]; exact hpre j hj)
      (by rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; exact hlt)

private theorem eq_take_of_isPrefix {u v : List ℕ} (h : u <+: v) : u = v.take u.length := by
  rcases h with ⟨w, rfl⟩; exact List.take_left.symm

private theorem eq_drop_of_isSuffix {u v : List ℕ} (h : u <:+ v) :
    u = v.drop (v.length - u.length) := by
  rcases h with ⟨w, rfl⟩; rw [List.length_append, Nat.add_sub_cancel, List.drop_left]

private theorem take_le_take_of_le {u v : List ℕ} (h : u ≤ v) (m : ℕ)
    (hum : m ≤ u.length) (hvm : m ≤ v.length) : u.take m ≤ v.take m := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, hp, hg⟩
  · exact absurd ((List.length_take_of_le hvm).trans (List.length_take_of_le hum).symm)
      hsp.length_lt.ne
  · simp only [List.length_take, min_eq_left hum, min_eq_left hvm, min_self] at hidx
    exact not_lt_of_ge h (lt_of_take_eq_of_getElem_lt (idx := idx) (by omega) (by omega)
      (fun i hi ↦ by simpa only [List.getElem_take] using hp i hi)
      (by simpa only [List.getElem_take] using hg))

private theorem append_lt_append_left {z u v : List ℕ} (hlt : u < v) : z ++ u < z ++ v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with ⟨⟨w, rfl⟩, hne⟩ | ⟨idx, _, hp, hg⟩
  · exact List.lt_of_strictPrefix ⟨⟨w, by rw [List.append_assoc]⟩,
      fun heq ↦ hne (List.append_cancel_left heq)⟩
  · refine lt_of_take_eq_of_getElem_lt (idx := z.length + idx)
      (by simp; omega) (by simp; omega) (fun i hi ↦ ?_) ?_
    · by_cases hiz : i < z.length
      · rw [List.getElem_append_left hiz, List.getElem_append_left hiz]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact hp (i - z.length) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa [Nat.add_sub_cancel_left] using hg

private theorem append_le_append_left {z u v : List ℕ} (h : u ≤ v) : z ++ u ≤ z ++ v :=
  (eq_or_lt_of_le h).elim (fun h0 ↦ h0 ▸ le_rfl) fun hlt ↦ (append_lt_append_left hlt).le

private theorem le_replicate_of_forall_le {s : List ℕ} {k : ℕ} (h : ∀ x ∈ s, x ≤ k) :
    s ≤ List.replicate s.length k := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
  · exact absurd (List.length_replicate (n := s.length) (a := k)) hsp.length_lt.ne
  · rw [List.length_replicate, min_self] at hidx; rw [List.getElem_replicate] at hlt
    exact not_le_of_gt hlt (h _ (List.getElem_mem hidx))

private theorem not_isPrefix_of_lt_append_replicate {k n : ℕ} {q v : List ℕ}
    (hv : v ∈ karyStrings k n) (hlt : q ++ List.replicate (n - q.length) k < v) :
    ¬ (q <+: v) := by
  rintro ⟨tail, rfl⟩; rcases mem_karyStrings_iff.mp hv with ⟨hvlen, hvsym⟩
  have htail_len : tail.length = n - q.length := by simp at hvlen; omega
  have htail_le : tail ≤ List.replicate (n - q.length) k :=
    htail_len ▸ le_replicate_of_forall_le fun x hx ↦ (hvsym x (by simp [hx])).2
  exact not_le_of_gt hlt (append_le_append_left htail_le)

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem getElem_succ_le_of_lt {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {i : ℕ}
    (hi : i + 1 < l.length) {β : List ℕ} (hβ : β ∈ l) (hlt : l[i] < β) : l[i + 1] ≤ β := by
  rcases List.mem_iff_getElem.mp hβ with ⟨j, hj, rfl⟩
  rcases lt_trichotomy j (i + 1) with hji | rfl | hij
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hlt' | rfl
    · exact absurd hlt (not_lt_of_gt (pairwise_lt_getElem hl hlt' (by omega)))
    · exact absurd hlt (lt_irrefl _)
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hij hj).le

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem not_hasPeriod_lt_of_isLyndon {γ : List ℕ} (hγ : List.IsLyndon γ) {r : ℕ}
    (hp : List.HasBoundedPeriod γ r) (hr : r < γ.length) : False := by
  rcases List.hasBoundedPeriod_iff_take_eq_drop.mp hp with ⟨_, _, heq⟩
  have hbf := List.isBifixFree_iff_forall_len.mp hγ.isBifixFree (γ.length - r)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [show γ.length - (γ.length - r) = r by omega] at hbf; exact hbf heq

private theorem wordPow_le_of_le {u v : List ℕ} (hlen : u.length = v.length) (hle : u ≤ v)
    (d : ℕ) : wordPow u d ≤ wordPow v d := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, _, hpre, hget⟩
      · exact absurd hlen hsp.length_lt.ne
      · have hne_u : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne_v : v ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hiu : idx < u.length := by omega
        have hiv : idx < v.length := by omega
        refine le_of_lt (lt_of_take_eq_of_getElem_lt (idx := idx)
          (by rw [length_wordPow]; exact lt_of_lt_of_le hiu (Nat.le_mul_of_pos_left _ hd))
          (by rw [length_wordPow]; exact lt_of_lt_of_le hiv (Nat.le_mul_of_pos_left _ hd))
          (fun j hj ↦ ?_) ?_)
        · rw [getElem_wordPow hne_u, getElem_wordPow hne_v]
          simp [Nat.mod_eq_of_lt (lt_trans hj hiu), Nat.mod_eq_of_lt (lt_trans hj hiv), hpre j hj]
        · rw [getElem_wordPow hne_u, getElem_wordPow hne_v]
          simpa [Nat.mod_eq_of_lt hiu, Nat.mod_eq_of_lt hiv] using hget

private theorem wordPow_isNecklace {t : List ℕ} (ht : IsNecklace t) {d : ℕ} (hd : 1 ≤ d) :
    IsNecklace (wordPow t d) := by
  refine isNecklace_iff.mpr ⟨fun hnil ↦ ?_, fun r ↦ ?_⟩
  · have hlen := congrArg List.length hnil
    rw [length_wordPow, List.length_nil] at hlen
    have : 0 < t.length := List.length_pos_of_ne_nil ht.ne_nil; nlinarith
  · have htr : t.rotate r ≠ [] := by simpa [List.rotate_eq_nil_iff] using ht.ne_nil
    have hrot : (wordPow t d).rotate r = wordPow (t.rotate r) d := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      have hmlt : (i + r) % (wordPow t d).length < (wordPow t d).length := Nat.mod_lt _
        (by rw [length_wordPow]; exact Nat.mul_pos hd (List.length_pos_of_ne_nil ht.ne_nil))
      rw [List.getElem_rotate, getElem_wordPow htr d i hi₂, getElem_wordPow ht.ne_nil d _ hmlt]
      simp only [List.length_rotate, List.getElem_rotate, length_wordPow,
        Nat.mod_mod_of_dvd _ (dvd_mul_left t.length d), Nat.mod_add_mod]
    rw [hrot]; exact wordPow_le_of_le (List.length_rotate t r).symm (ht.le_rotate r) d

private theorem isLyndon_lt_drop {w : List ℕ} (hw : List.IsLyndon w) {r : ℕ} (hr0 : 0 < r)
    (hr : r < w.length) : w < w.drop r := by
  have hrot : w < w.drop r ++ w.take r := by
    simpa [List.rotate_eq_drop_append_take hr.le] using hw.lt_rotate hr0 hr
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := congrArg List.length heq; rw [List.length_drop] at this; omega
  · rcases List.lt_iff_strictPrefix_or_exists.mp hlt with ⟨⟨tail, htail⟩, _⟩ |
      ⟨idx, hidx, hpre, hget⟩
    · have hbf := List.isBifixFree_iff_forall_len.mp hw.isBifixFree (w.drop r).length
        (Finset.mem_Ico.mpr ⟨by simp; omega, by simp; omega⟩)
      have htake : w.take (w.drop r).length = w.drop r :=
        (eq_take_of_isPrefix ⟨tail, htail⟩).symm
      rw [List.length_drop, show w.length - (w.length - r) = r by omega] at hbf
      exact hbf (by simpa [List.length_drop] using htake)
    · simp only [List.length_drop, min_eq_left (by omega : w.length - r ≤ w.length)] at hidx
      exact not_lt_of_gt hrot (lt_of_take_eq_of_getElem_lt (idx := idx)
        (by simp; omega) (by omega)
        (fun j hj ↦ by rw [List.getElem_append_left (by simp; omega)]; exact hpre j hj)
        (by
          rw [List.getElem_append_left (by simp only [List.length_drop]; exact hidx)]
          exact hget))

/-! ### Cyclically repeating a pattern word (`repeatToLen`) -/

/-- Cyclically repeats a nonempty word `t` to length `n` (returning `[]` when `t = []`). -/
def repeatToLen (t : List ℕ) (n : ℕ) : List ℕ :=
  if h : t = [] then []
  else (List.range n).map fun i ↦ t[i % t.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil h))

theorem repeatToLen_def (t : List ℕ) (n : ℕ) :
    repeatToLen t n =
      if h : t = [] then []
      else (List.range n).map fun i ↦
        t[i % t.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil h)) := by rfl

@[simp, grind =] theorem repeatToLen_nil (n : ℕ) : repeatToLen [] n = [] := by
  simp [repeatToLen_def]

@[simp, grind =] theorem length_repeatToLen {t : List ℕ} (ht : t ≠ []) (n : ℕ) :
    (repeatToLen t n).length = n := by
  simp [repeatToLen_def, ht]

theorem getElem_repeatToLen {t : List ℕ} (ht : t ≠ []) {n i : ℕ}
    (hi : i < (repeatToLen t n).length) :
    (repeatToLen t n)[i] = t[i % t.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil ht)) := by
  have hin : i < n := by rwa [length_repeatToLen ht] at hi
  simp [repeatToLen_def, ht]

theorem mem_repeatToLen_imp {t : List ℕ} {n a : ℕ} (ha : a ∈ repeatToLen t n) : a ∈ t := by
  by_cases ht : t = []
  · subst ht; simp at ha
  · simp only [repeatToLen_def, ht, ↓reduceDIte, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact List.getElem_mem _

theorem repeatToLen_mem_karyStrings {k n : ℕ} {t : List ℕ} (ht : t ≠ [])
    (ht_sym : ∀ a ∈ t, 1 ≤ a ∧ a ≤ k) : repeatToLen t n ∈ karyStrings k n :=
  mem_karyStrings_iff.mpr
    ⟨length_repeatToLen ht n, fun a ha ↦ ht_sym a (mem_repeatToLen_imp ha)⟩

theorem getElem_add_repeatToLen {t : List ℕ} (ht : t ≠ []) (n : ℕ) {j : ℕ}
    (hj : j + t.length < (repeatToLen t n).length) :
    (repeatToLen t n)[j + t.length] = (repeatToLen t n)[j]'(by omega) := by
  rw [getElem_repeatToLen ht hj, getElem_repeatToLen ht (by omega)]
  simp [Nat.add_mod_right]

theorem take_repeatToLen {t : List ℕ} (ht : t ≠ []) {n : ℕ} (hle : t.length ≤ n) :
    (repeatToLen t n).take t.length = t := by
  apply List.ext_getElem (by simp [length_repeatToLen ht, hle])
  intro i hi₁ hi₂
  rw [List.getElem_take, getElem_repeatToLen ht (by rw [length_repeatToLen ht]; omega)]
  simp [Nat.mod_eq_of_lt hi₂]

/-! ### Part 1: Duval linear-time period, prenecklace, and necklace test -/

/-- A string `s` is a prenecklace if it is nonempty and is a prefix of some necklace. -/
def IsPrenecklace (s : List ℕ) : Prop := s ≠ [] ∧ ∃ u : List ℕ, IsNecklace (s ++ u)

theorem isPrenecklace_def (s : List ℕ) :
    IsPrenecklace s = (s ≠ [] ∧ ∃ u : List ℕ, IsNecklace (s ++ u)) := by rfl

@[simp, grind =] theorem isPrenecklace_iff {s : List ℕ} :
    IsPrenecklace s ↔ s ≠ [] ∧ ∃ u : List ℕ, IsNecklace (s ++ u) := by rfl

/-- Inner loop of Duval's linear-time prenecklace period algorithm, advancing `i` up to
`s.length` while maintaining the candidate Lyndon period `p`. -/
def duvalLoop (s : List ℕ) (i p : ℕ) : Option ℕ :=
  if h : i < s.length then
    if s[i] < s[i - p] then none
    else if s[i] = s[i - p] then duvalLoop s (i + 1) p
    else duvalLoop s (i + 1) (i + 1)
  else some p
termination_by s.length - i

theorem duvalLoop_eq (s : List ℕ) (i p : ℕ) :
    duvalLoop s i p =
      if h : i < s.length then
        if s[i] < s[i - p] then none
        else if s[i] = s[i - p] then duvalLoop s (i + 1) p
        else duvalLoop s (i + 1) (i + 1)
      else some p := by
  rw [duvalLoop]

/-- Duval's linear-time prenecklace period function: returns `none` on `[]` or non-prenecklaces,
and `some p` with the minimal Lyndon period `1 ≤ p ≤ s.length` on nonempty prenecklaces. -/
def duvalPeriod? (s : List ℕ) : Option ℕ :=
  if s = [] then none else duvalLoop s 1 1

theorem duvalPeriod?_def (s : List ℕ) :
    duvalPeriod? s = if s = [] then none else duvalLoop s 1 1 := by rfl

@[simp, grind =] theorem duvalPeriod?_nil : duvalPeriod? [] = none := by rfl

/-- Linear-time prenecklace test via Duval's algorithm. -/
def isPrenecklaceFast (s : List ℕ) : Bool := (duvalPeriod? s).isSome

theorem isPrenecklaceFast_def (s : List ℕ) :
    isPrenecklaceFast s = (duvalPeriod? s).isSome := by rfl

@[simp, grind =] theorem isPrenecklaceFast_nil : isPrenecklaceFast [] = false := by rfl

/-- Duval's linear-time necklace membership test: checks `duvalPeriod? s = some p` and
`0 < s.length ∧ s.length % p = 0`. -/
def isNecklaceFast (s : List ℕ) : Bool :=
  match duvalPeriod? s with
  | some p => decide (0 < s.length ∧ s.length % p = 0)
  | none => false

theorem isNecklaceFast_def (s : List ℕ) :
    isNecklaceFast s =
      match duvalPeriod? s with
      | some p => decide (0 < s.length ∧ s.length % p = 0)
      | none => false := by rfl

@[simp, grind =] theorem isNecklaceFast_nil : isNecklaceFast [] = false := by rfl

private def duvalPrefix (s : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | m + 1 =>
    if h : m < s.length then
      if hm : m = 0 then some 1
      else
        match duvalPrefix s m with
        | none => none
        | some p =>
          if s[m] < s[m - p] then none
          else if s[m] = s[m - p] then some p
          else some (m + 1)
    else none

private theorem duvalPrefix_none_mono {s : List ℕ} {m k : ℕ} (hm1 : 1 ≤ m)
    (hm : duvalPrefix s m = none) (hmk : m ≤ k) : duvalPrefix s k = none := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact hm
    · have hk1 : 1 ≤ k := by omega
      have hk_none := ih (by omega)
      simp only [duvalPrefix]
      split_ifs with h1 h2
      · omega
      · rw [hk_none]
      · rfl

private theorem duvalLoop_eq_duvalPrefix {s : List ℕ} {i p : ℕ} (hi1 : 1 ≤ i)
    (his : i ≤ s.length) (hpi : duvalPrefix s i = some p) :
    duvalLoop s i p = duvalPrefix s s.length := by
  set k := s.length - i with hk; clear_value k
  induction k generalizing i p with
  | zero =>
    obtain rfl : i = s.length := by omega
    rw [duvalLoop_eq]; simp [hpi]
  | succ k ih =>
    have hilt : i < s.length := by omega
    have hi0 : i ≠ 0 := by omega
    rw [duvalLoop_eq]; simp only [hilt, ↓reduceDIte]
    split_ifs with hlt heq
    · have hst : duvalPrefix s (i + 1) = none := by simp [duvalPrefix, hilt, hi0, hpi, hlt]
      exact (duvalPrefix_none_mono (by omega) hst (by omega)).symm
    · have hst : duvalPrefix s (i + 1) = some p := by simp [duvalPrefix, hilt, hi0, hpi, heq]
      exact ih (by omega) (by omega) hst (by omega)
    · have hst : duvalPrefix s (i + 1) = some (i + 1) := by
        simp [duvalPrefix, hilt, hi0, hpi, hlt, heq]
      exact ih (by omega) (by omega) hst (by omega)

private theorem duvalPeriod?_eq_duvalPrefix {s : List ℕ} (hs : s ≠ []) :
    duvalPeriod? s = duvalPrefix s s.length := by
  rw [duvalPeriod?_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
  have hslen : 0 < s.length := List.length_pos_of_ne_nil hs
  exact duvalLoop_eq_duvalPrefix le_rfl hslen (by simp [duvalPrefix, hslen])

private theorem getElem_add_mul_of_period {s : List ℕ} {m p : ℕ} (hp : 1 ≤ p)
    (hs : m ≤ s.length)
    (hper : ∀ j (hj : j + p < m), s[j + p]'(by omega) = s[j]'(by omega)) :
    ∀ q j (hj : j + q * p < m), s[j + q * p]'(by omega) = s[j]'(by omega) := by
  intro q; induction q with
  | zero => intro j hj; simp
  | succ q ih =>
    intro j hj
    have hsum : j + q * p + p = j + (q + 1) * p := by ring
    have hj' : j + q * p + p < m := hsum ▸ hj
    exact (getElem_congr_idx s hsum.symm (by omega)).trans
      ((hper (j + q * p) hj').trans (ih j (by omega)))

private theorem lyndon_extend_duval {s : List ℕ} {m p : ℕ} (hm : m < s.length)
    (hp1 : 1 ≤ p) (hpm : p ≤ m) (hlynd : List.IsLyndon (s.take p))
    (hper : ∀ j (hj : j + p < m), s[j + p]'(by omega) = s[j]'(by omega))
    (hgt : s[m - p]'(by omega) < s[m]) :
    List.IsLyndon (s.take (m + 1)) := by
  set w := s.take (m + 1)
  have hwlen : w.length = m + 1 := List.length_take_of_le (by omega)
  have hwget : ∀ j (hj : j < m + 1), w[j]'(by omega) = s[j]'(by omega) := fun _ _ ↦
    List.getElem_take
  refine List.isLyndon_iff_lt_rotate.mpr ⟨List.ne_nil_of_length_pos (by rw [hwlen]; omega),
    fun r hr0 hr ↦ ?_⟩
  rw [hwlen] at hr
  have hmul := getElem_add_mul_of_period hp1 hm.le hper
  set q := r / p; set k := r % p
  have hqr : q * p + k = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r p
  by_cases hk0 : k = 0
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq ↦ by
      simp only [hq, hk0, Nat.zero_mul, Nat.add_zero] at hqr; omega
    have hqp : (q - 1) * p + p = q * p := by
      conv_rhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    refine lt_of_take_eq_of_getElem_lt (idx := m - r) (by omega)
      (by rw [List.length_rotate, hwlen]; omega)
      (fun j hj ↦ by
        simp only [List.getElem_rotate, hwlen, Nat.mod_eq_of_lt (by omega : j + r < m + 1)]
        rw [hwget j (by omega), hwget (j + r) (by omega)]
        exact (hmul q j (by omega)).symm.trans (getElem_congr_idx s (by omega) (by omega)))
      (by
        simp only [List.getElem_rotate, hwlen, show m - r + r = m by omega,
          Nat.mod_eq_of_lt (by omega : m < m + 1), hwget (m - r) (by omega), hwget m (by omega)]
        have hper_mr : s[m - r]'(by omega) = s[m - p]'(by omega) := by
          simpa [show m - r + (q - 1) * p = m - p by omega] using
            (hmul (q - 1) (m - r) (by omega)).symm
        rwa [hper_mr])
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hk_lt_p : k < p := Nat.mod_lt r hp1
    set L := s.take p
    have hLlen : L.length = p := List.length_take_of_le (by omega)
    have hLget : ∀ j (hj : j < p), L[j]'(by omega) = s[j]'(by omega) := fun _ _ ↦
      List.getElem_take
    have hex : ∃ idx, ∃ _ : idx < p - k,
        L[idx]'(by rw [hLlen]; omega) ≠ L[idx + k]'(by rw [hLlen]; omega) := by
      by_contra hall; push Not at hall
      exact not_hasPeriod_lt_of_isLyndon hlynd (List.hasBoundedPeriod_iff_getElem.mpr
        ⟨hk_pos, by rw [hLlen]; omega, fun j hj ↦ hall j (by rw [hLlen] at hj; omega)⟩)
        (by rw [hLlen]; exact hk_lt_p)
    set idx := Nat.find hex
    have hidx_spec := Nat.find_spec hex
    have hidx_sum : idx + k < p := Nat.lt_sub_iff_add_lt.mp hidx_spec.1
    have hidx_min : ∀ j (hj : j < idx),
        L[j]'(by rw [hLlen]; omega) = L[j + k]'(by rw [hLlen]; omega) := fun j hj ↦ by
      by_contra hne; exact absurd (Nat.find_min hex hj) (by simp [show j < p - k by omega, hne])
    have hL_lt_idx : L[idx]'(by rw [hLlen]; omega) < L[idx + k]'(by rw [hLlen]; omega) := by
      by_contra hge
      exact not_lt_of_gt (hlynd.lt_rotate hk_pos (by rw [hLlen]; exact hk_lt_p))
        (lt_of_take_eq_of_getElem_lt (idx := idx)
          (by rw [List.length_rotate, hLlen]; omega) (by rw [hLlen]; omega)
          (fun j hj ↦ by
            simp only [List.getElem_rotate, hLlen, Nat.mod_eq_of_lt (by omega : j + k < p)]
            exact (hidx_min j hj).symm)
          (by
            simp only [List.getElem_rotate, hLlen, Nat.mod_eq_of_lt (by omega : idx + k < p)]
            exact lt_of_le_of_ne (not_lt.mp hge) hidx_spec.2.symm))
    have hrot_pre : ∀ j (hj_lt : j < idx) (hjr : j + r < m),
        w[j]'(by omega) = (w.rotate r)[j]'(by rw [List.length_rotate, hwlen]; omega) :=
      fun j hj_lt hjr ↦ by
        simp only [List.getElem_rotate, hwlen, Nat.mod_eq_of_lt (by omega : j + r < m + 1)]
        rw [hwget j (by omega), hwget (j + r) (by omega)]
        have hj1 : s[j + r]'(by omega) = s[k + j]'(by omega) := by
          simpa [Nat.add_comm (k + j) (q * p), show j + r = k + j + q * p by omega] using
            hmul q (k + j) (by omega)
        rw [hj1, ← hLget j (by omega), ← hLget (k + j) (by omega)]
        simpa [Nat.add_comm j k] using hidx_min j hj_lt
    by_cases hcmp : r + idx < m
    · refine lt_of_take_eq_of_getElem_lt (idx := idx) (by omega)
        (by rw [List.length_rotate, hwlen]; omega) (fun j hj ↦ hrot_pre j hj (by omega)) ?_
      simp only [List.getElem_rotate, hwlen, Nat.mod_eq_of_lt (by omega : idx + r < m + 1)]
      rw [hwget idx (by omega), hwget (idx + r) (by omega)]
      have hi1 : s[idx + r]'(by omega) = s[k + idx]'(by omega) := by
        simpa [Nat.add_comm (k + idx) (q * p), show idx + r = k + idx + q * p by omega] using
          hmul q (k + idx) (by omega)
      rw [hi1, ← hLget idx (by omega), ← hLget (k + idx) (by omega)]
      simpa [Nat.add_comm idx k] using hL_lt_idx
    · push Not at hcmp; set t := m - r; have ht_le_idx : t ≤ idx := by omega
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq ↦ by
        simp only [hq, Nat.zero_mul, Nat.zero_add] at hqr; omega
      have hqp : (q - 1) * p + p = q * p := by
        conv_rhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      refine lt_of_take_eq_of_getElem_lt (idx := t) (by omega)
        (by rw [List.length_rotate, hwlen]; omega)
        (fun j hj ↦ hrot_pre j (lt_of_lt_of_le hj ht_le_idx) (by omega)) ?_
      simp only [List.getElem_rotate, hwlen, show t + r = m by omega,
        Nat.mod_eq_of_lt (by omega : m < m + 1), hwget t (by omega), hwget m (by omega)]
      have hkt_eq : s[m - p]'(by omega) = s[k + t]'(by omega) := by
        simpa [show m - p = k + t + (q - 1) * p by omega] using hmul (q - 1) (k + t) (by omega)
      have hst_eq : s[t]'(by omega) ≤ s[m - p]'(by omega) := by
        rw [hkt_eq, ← hLget t (by omega), ← hLget (k + t) (by omega)]
        rcases lt_or_eq_of_le ht_le_idx with htlt | hteq
        · simp only [Nat.add_comm k t, hidx_min t htlt, le_refl]
        · simp only [hteq, Nat.add_comm k idx]; exact hL_lt_idx.le
      exact lt_of_le_of_lt hst_eq hgt

private theorem duvalPrefix_invariant {s : List ℕ} :
    ∀ m, 1 ≤ m → ∀ (hm_le : m ≤ s.length),
      (∀ p, duvalPrefix s m = some p →
        1 ≤ p ∧ p ≤ m ∧ List.IsLyndon (s.take p) ∧
          ∀ j (hj : j + p < m), s[j + p]'(by omega) = s[j]'(by omega)) ∧
      (duvalPrefix s m = none → ∀ γ : List ℕ, s.take m <+: γ → ¬ IsNecklace γ) := by
  intro m hm1 hm_le
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; have hs0 : 0 < s.length := by omega
      refine ⟨fun p hp ↦ ?_, fun hnone ↦ by simp [duvalPrefix, hs0] at hnone⟩
      simp only [duvalPrefix, hs0, ↓reduceDIte] at hp; obtain rfl : 1 = p := Option.some.inj hp
      refine ⟨le_rfl, le_rfl, ?_, fun j hj ↦ by omega⟩
      cases s with | nil => simp at hs0 | cons a t => simpa using List.isLyndon_singleton a
    · have hm_lt : m < s.length := by omega
      rcases ih (by omega) hm_lt.le with ⟨ih_some, ih_none⟩
      cases hdp : duvalPrefix s m with
      | none =>
        have hdp' : duvalPrefix s (m + 1) = none := by simp [duvalPrefix, hm_lt, hm0, hdp]
        refine ⟨fun p hp ↦ (by rw [hdp'] at hp; cases hp), fun _ γ hγ hneck ↦ ?_⟩
        have hm_pref : s.take m <+: s.take (m + 1) := by
          conv_lhs => rw [← min_eq_left (by omega : m ≤ m + 1), ← List.take_take]
          exact List.take_prefix _ _
        exact ih_none hdp γ (hm_pref.trans hγ) hneck
      | some p =>
        rcases ih_some p hdp with ⟨hp1, hpm, hlynd, hper⟩
        by_cases hlt : s[m] < s[m - p]
        · have hdp' : duvalPrefix s (m + 1) = none := by simp [duvalPrefix, hm_lt, hm0, hdp, hlt]
          refine ⟨fun q hq ↦ (by rw [hdp'] at hq; cases hq), fun _ γ hγ hneck ↦ ?_⟩
          rcases hγ with ⟨tail, rfl⟩
          have hm_len : m + 1 ≤ (s.take (m + 1) ++ tail).length := by simp [List.length_take, hm_le]
          have hget_γ : ∀ j (hj : j < m + 1),
              (s.take (m + 1) ++ tail)[j]'(by omega) = s[j]'(by omega) := fun _ _ ↦ by
            rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          exact not_lt_of_ge (hneck.le_rotate p) (lt_of_take_eq_of_getElem_lt (idx := m - p)
            (by rw [List.length_rotate]; omega) (by omega)
            (fun j hj ↦ by
              simp only [List.getElem_rotate,
                Nat.mod_eq_of_lt (by omega : j + p < (s.take (m + 1) ++ tail).length)]
              rw [hget_γ (j + p) (by omega), hget_γ j (by omega)]; exact hper j (by omega))
            (by
              simp only [List.getElem_rotate, show m - p + p = m by omega,
                Nat.mod_eq_of_lt (by omega : m < (s.take (m + 1) ++ tail).length)]
              rw [hget_γ m (by omega), hget_γ (m - p) (by omega)]; exact hlt))
        · by_cases heq : s[m] = s[m - p]
          · have hdp' : duvalPrefix s (m + 1) = some p := by
              simp [duvalPrefix, hm_lt, hm0, hdp, heq]
            refine ⟨fun q hq ↦ ?_, fun hnone ↦ (by rw [hdp'] at hnone; cases hnone)⟩
            obtain rfl : p = q := Option.some.inj (hdp' ▸ hq)
            refine ⟨hp1, by omega, hlynd, fun j hj ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
            · exact hper j hj_lt
            · subst hj_eq; simpa [Nat.sub_add_cancel hpm] using heq
          · have hgt : s[m - p] < s[m] := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hdp' : duvalPrefix s (m + 1) = some (m + 1) := by
              simp [duvalPrefix, hm_lt, hm0, hdp, hlt, heq]
            refine ⟨fun q hq ↦ ?_, fun hnone ↦ (by rw [hdp'] at hnone; cases hnone)⟩
            obtain rfl : m + 1 = q := Option.some.inj (hdp' ▸ hq)
            exact ⟨by omega, le_rfl, lyndon_extend_duval hm_lt hp1 hpm hlynd hper hgt,
              fun _ hj ↦ by omega⟩

/-- Duval invariant theorem: if `duvalPeriod? s = some p`, then `1 ≤ p ≤ s.length`, `s.take p`
is a Lyndon word, and `s` is periodic with period `p`. -/
theorem duvalPeriod?_eq_some_spec {s : List ℕ} {p : ℕ} (h : duvalPeriod? s = some p) :
    1 ≤ p ∧ p ≤ s.length ∧ List.IsLyndon (s.take p) ∧
      ∀ j (hj : j + p < s.length), s[j + p]'(by omega) = s[j]'(by omega) := by
  have hs : s ≠ [] := fun hnil ↦ by subst hnil; simp at h
  rw [duvalPeriod?_eq_duvalPrefix hs] at h
  exact (duvalPrefix_invariant s.length (List.length_pos_of_ne_nil hs) le_rfl).1 p h

/-- Incrementing position `i < x.length` of a Duval prenecklace yields a Lyndon word. -/
theorem isLyndon_take_append_succ_of_duvalPeriod? {x : List ℕ} {p i : ℕ}
    (hdp : duvalPeriod? x = some p) (hi : i < x.length) :
    List.IsLyndon (x.take i ++ [x[i] + 1]) := by
  set t := x.take i ++ [x[i] + 1]
  have ht_len : t.length = i + 1 := by simp [t, List.length_take, hi.le]
  have ht_take_len : (x.take i).length = i := List.length_take_of_le hi.le
  have ht_get : ∀ j (hj : j < i), t[j]'(by omega) = x[j]'(by omega) := fun j hj ↦ by
    simp only [t, List.getElem_append_left (ht_take_len.symm ▸ hj), List.getElem_take]
  have ht_last : t[i]'(by omega) = x[i] + 1 := by simp [t, List.length_take, hi.le]
  by_cases hi0 : i = 0
  · subst hi0; simpa [t] using List.isLyndon_singleton (x[0] + 1)
  · have hdp_pre : duvalPrefix x x.length = some p := by
      rwa [← duvalPeriod?_eq_duvalPrefix (List.ne_nil_of_length_pos (by omega))]
    have hne_pre : ∀ m, 1 ≤ m → m ≤ x.length → duvalPrefix x m ≠ none := fun m h1 h2 hn' ↦ by
      have := duvalPrefix_none_mono h1 hn' h2; rw [hdp_pre] at this; cases this
    obtain ⟨pᵢ, hpᵢ⟩ := Option.ne_none_iff_exists'.mp (hne_pre i (by omega) hi.le)
    rcases (duvalPrefix_invariant i (by omega) hi.le).1 pᵢ hpᵢ with
      ⟨hpᵢ1, hpᵢ_i, hlynd_i, hper_i⟩
    have hle_i : x[i - pᵢ]'(by omega) ≤ x[i] := by
      by_contra hlt_i; push Not at hlt_i
      exact hne_pre (i + 1) (by omega) (by omega)
        (by simp [duvalPrefix, hi, hi0, hpᵢ, hlt_i])
    have ht_take : t.take pᵢ = x.take pᵢ := by
      rw [show t.take pᵢ = (x.take i).take pᵢ from by
        rw [List.take_append_of_le_length (by simp [List.length_take]; omega)],
        List.take_take, min_eq_left hpᵢ_i]
    simpa [← ht_len] using lyndon_extend_duval (s := t) (m := i) (p := pᵢ) (by omega)
      hpᵢ1 hpᵢ_i (by rwa [ht_take]) (fun j hj ↦ by
        rw [ht_get (j + pᵢ) hj, ht_get j (by omega)]; exact hper_i j hj)
      (by rw [ht_get (i - pᵢ) (by omega), ht_last]; omega)

/-- If `duvalPeriod? s = some p`, then for every `j < s.length`, `s[j] = (s.take p)[j % p]`. -/
theorem getElem_eq_take_mod_of_duvalPeriod? {s : List ℕ} {p : ℕ}
    (h : duvalPeriod? s = some p) {i : ℕ} (hi : i < s.length) :
    s[i] = (s.take p)[i % p]'(by
      have hp := duvalPeriod?_eq_some_spec h
      rw [List.length_take_of_le hp.2.1]; exact Nat.mod_lt _ hp.1) := by
  rcases duvalPeriod?_eq_some_spec h with ⟨hp1, hps, _, hper⟩
  have hdiv := Nat.div_add_mod i p; rw [Nat.mul_comm] at hdiv
  have hmul := getElem_add_mul_of_period hp1 le_rfl hper (i / p) (i % p) (by omega)
  have hget : s[i % p]'(lt_of_lt_of_le (Nat.mod_lt i hp1) hps) =
      (s.take p)[i % p]'(by rw [List.length_take_of_le hps]; exact Nat.mod_lt _ hp1) :=
    (List.getElem_take).symm
  rw [← hget]; simpa [show i % p + i / p * p = i by omega] using hmul

/-- Any necklace `γ` of length `n ≥ s.length` having prefix `s` (`duvalPeriod? s = some p`)
is lexicographically at least `repeatToLen (s.take p) n`. -/
theorem repeatToLen_le_of_isNecklace {s γ : List ℕ} {p n : ℕ}
    (hdp : duvalPeriod? s = some p) (_hsn : s.length ≤ n) (hγlen : γ.length = n)
    (hγ : IsNecklace γ) (hpref : s <+: γ) :
    repeatToLen (s.take p) n ≤ γ := by
  rcases duvalPeriod?_eq_some_spec hdp with ⟨hp1, hps, _, _⟩
  have htake_ne : s.take p ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_take_of_le hps]; exact hp1)
  have htake_len : (s.take p).length = p := List.length_take_of_le hps
  set x := repeatToLen (s.take p) n
  have hxlen : x.length = n := length_repeatToLen htake_ne n
  by_contra hlt; push Not at hlt
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hpre, hget⟩
  · exact absurd (hγlen.trans hxlen.symm) hsp.length_lt.ne
  · rw [hγlen, hxlen, min_self] at hidx
    have hidx_ge : s.length ≤ idx := by
      by_contra hlt_s; push Not at hlt_s
      rcases hpref with ⟨tail, rfl⟩
      have h1 : (s ++ tail)[idx]'(by omega) = s[idx]'hlt_s := List.getElem_append_left hlt_s
      have h2 : x[idx]'(by omega) = s[idx]'hlt_s := by
        rw [getElem_repeatToLen htake_ne (by rw [hxlen]; omega)]
        simpa [htake_len] using (getElem_eq_take_mod_of_duvalPeriod? hdp hlt_s).symm
      omega
    exact not_lt_of_ge (hγ.le_rotate p) (lt_of_take_eq_of_getElem_lt (idx := idx - p)
      (by rw [List.length_rotate, hγlen]; omega) (by omega)
      (fun j hj ↦ by
        simp only [List.getElem_rotate, hγlen, Nat.mod_eq_of_lt (by omega : j + p < n)]
        rw [hpre (j + p) (by omega), hpre j (by omega)]
        simpa [htake_len] using getElem_add_repeatToLen htake_ne n
          (by rw [length_repeatToLen htake_ne, htake_len]; omega))
      (by
        simp only [List.getElem_rotate, hγlen, show idx - p + p = idx by omega,
          Nat.mod_eq_of_lt (by omega : idx < n)]
        rw [hpre (idx - p) (by omega)]
        have heq_x : x[idx]'(by omega) = x[idx - p]'(by omega) := by
          simpa [htake_len, show idx - p + p = idx by omega] using
            getElem_add_repeatToLen htake_ne n (j := idx - p)
              (by rw [length_repeatToLen htake_ne, htake_len]; omega)
        rwa [← heq_x]))

private theorem prefix_wordPow_of_period {s : List ℕ} {p : ℕ} (hp1 : 1 ≤ p) (hps : p ≤ s.length)
    (hper : ∀ j (hj : j + p < s.length), s[j + p]'(by omega) = s[j]'(by omega)) :
    s <+: wordPow (s.take p) (s.length / p + 1) := by
  have htake_ne : s.take p ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_take_of_le hps]; exact hp1)
  have hslt : s.length < (wordPow (s.take p) (s.length / p + 1)).length := by
    rw [length_wordPow, List.length_take_of_le hps, Nat.add_mul, Nat.one_mul]
    have hdiv := Nat.div_add_mod s.length p; rw [Nat.mul_comm] at hdiv
    have := Nat.mod_lt s.length hp1; omega
  refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
  rw [List.getElem?_eq_getElem (lt_trans hi hslt), Option.some.injEq]
  simp only [getElem_wordPow htake_ne, List.length_take_of_le hps, List.getElem_take]
  have hdiv_i := Nat.div_add_mod i p; rw [Nat.mul_comm] at hdiv_i
  simpa [show i % p + i / p * p = i by omega] using
    (getElem_add_mul_of_period hp1 le_rfl hper (i / p) (i % p) (by omega)).symm

/-- Exact characterization of `duvalPeriod? s = some p`: `1 ≤ p ≤ s.length`, `s.take p` is
Lyndon, and `s` has period `p`. -/
theorem duvalPeriod?_eq_some_iff {s : List ℕ} {p : ℕ} :
    duvalPeriod? s = some p ↔
      1 ≤ p ∧ p ≤ s.length ∧ List.IsLyndon (s.take p) ∧
        ∀ j (hj : j + p < s.length), s[j + p]'(by omega) = s[j]'(by omega) := by
  refine ⟨duvalPeriod?_eq_some_spec, fun ⟨hp1, hps, hlynd, hper⟩ ↦ ?_⟩
  have hs : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hs_pref := prefix_wordPow_of_period hp1 hps hper
  have hneck_pow := wordPow_isNecklace (isNecklace_and_isAperiodic_iff_isLyndon.mpr hlynd).1
    (Nat.succ_pos (s.length / p))
  have hnot_lt : ∀ a b, 1 ≤ a → a < b → b ≤ s.length → List.IsLyndon (s.take b) →
      (∀ j (hj : j + a < s.length), s[j + a]'(by omega) = s[j]'(by omega)) → False :=
    fun a b ha hab hbs hbly haper ↦ not_hasPeriod_lt_of_isLyndon hbly
      (List.hasBoundedPeriod_iff_getElem.mpr ⟨ha, by rw [List.length_take_of_le hbs]; exact hab.le,
        fun j hj ↦ by
          rw [List.length_take_of_le hbs] at hj; rw [List.getElem_take, List.getElem_take]
          exact (haper j (by omega)).symm⟩)
      (by rw [List.length_take_of_le hbs]; exact hab)
  cases hdp : duvalPeriod? s with
  | none =>
    rw [duvalPeriod?_eq_duvalPrefix hs] at hdp
    exact absurd hneck_pow ((duvalPrefix_invariant s.length (List.length_pos_of_ne_nil hs)
      le_rfl).2 hdp _ (by simpa only [List.take_length] using hs_pref))
  | some q =>
    rcases duvalPeriod?_eq_some_spec hdp with ⟨hq1, hqs, hqlynd, hqper⟩
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact absurd (hnot_lt p q hp1 hpq hqs hqlynd hper) False.elim
    · rfl
    · exact absurd (hnot_lt q p hq1 hqp hps hlynd hqper) False.elim

/-- Combined Duval prenecklace theorem linking `duvalPeriod? s = some p` with `s.take p` Lyndon,
periodicity `p`, and prefix minimality over all extending necklaces. -/
theorem duvalPeriod?_eq_some_iff_prenecklace {s : List ℕ} {p : ℕ} :
    duvalPeriod? s = some p ↔
      1 ≤ p ∧ p ≤ s.length ∧ List.IsLyndon (s.take p) ∧
        (∀ j (hj : j + p < s.length), s[j + p]'(by omega) = s[j]'(by omega)) ∧
        ∀ γ : List ℕ, IsNecklace γ → s <+: γ → s.length ≤ γ.length →
          repeatToLen (s.take p) γ.length ≤ γ := by
  refine ⟨fun h ↦ ?_, fun ⟨hp1, hps, hly, hper, _⟩ ↦
    duvalPeriod?_eq_some_iff.mpr ⟨hp1, hps, hly, hper⟩⟩
  rcases duvalPeriod?_eq_some_spec h with ⟨hp1, hps, hly, hper⟩
  exact ⟨hp1, hps, hly, hper, fun γ hγ hpref hlen ↦
    repeatToLen_le_of_isNecklace h hlen rfl hγ hpref⟩

/-- Equivalence between `isPrenecklaceFast s = true` and `IsPrenecklace s`. -/
theorem isPrenecklaceFast_iff {s : List ℕ} : isPrenecklaceFast s = true ↔ IsPrenecklace s := by
  rw [isPrenecklaceFast_def, isPrenecklace_iff]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    rcases duvalPeriod?_eq_some_spec hp with ⟨hp1, hps, hlynd, hper⟩
    rcases prefix_wordPow_of_period hp1 hps hper with ⟨u, hu⟩
    exact ⟨List.ne_nil_of_length_pos (by omega), u, hu ▸
      wordPow_isNecklace (isNecklace_and_isAperiodic_iff_isLyndon.mpr hlynd).1 (Nat.succ_pos _)⟩
  · rintro ⟨hs, u, hneck⟩
    cases hdp : duvalPeriod? s with
    | some p => simp
    | none =>
      rw [duvalPeriod?_eq_duvalPrefix hs] at hdp
      exact absurd hneck ((duvalPrefix_invariant s.length (List.length_pos_of_ne_nil hs)
        le_rfl).2 hdp _ (by simpa only [List.take_length] using List.prefix_append s u))

/-- Prefix-suffix characterization of prenecklaces: `IsPrenecklace s` iff `s ≠ []` and
`s.take (s.length - r) ≤ s.drop r` for all `0 < r < s.length`. -/
theorem isPrenecklace_iff_forall_take_le_drop {s : List ℕ} :
    IsPrenecklace s ↔
      s ≠ [] ∧ ∀ r, 0 < r → r < s.length → s.take (s.length - r) ≤ s.drop r := by
  constructor
  · rintro ⟨hs, u, hneck⟩
    refine ⟨hs, fun r hr0 hr ↦ ?_⟩
    have ht1 : s.take (s.length - r) = (s ++ u).take (s.length - r) :=
      (List.take_append_of_le_length (by omega)).symm
    have ht2 : s.drop r = ((s ++ u).rotate r).take (s.length - r) := by
      rw [List.rotate_eq_drop_append_take (by simp; omega), List.drop_append_of_le_length hr.le,
        List.append_assoc, List.take_left' (by simp)]
    rw [ht1, ht2]
    exact take_le_take_of_le (hneck.le_rotate r) (s.length - r) (by simp; omega)
      (by rw [List.length_rotate]; simp; omega)
  · rintro ⟨hs, hdrop⟩
    by_contra hnp
    have hnot : isPrenecklaceFast s = false := by
      cases h : isPrenecklaceFast s with
      | false => rfl | true => exact absurd (isPrenecklaceFast_iff.mp h) hnp
    rw [isPrenecklaceFast_def, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      duvalPeriod?_eq_duvalPrefix hs] at hnot
    have hfirst : ∃ m, 1 ≤ m ∧ m ≤ s.length ∧ duvalPrefix s m = none :=
      ⟨s.length, List.length_pos_of_ne_nil hs, le_rfl, hnot⟩
    rcases Nat.find_spec hfirst with ⟨hm1, hmle, hmnone⟩
    set m := Nat.find hfirst with hm_def
    cases hm_val : m with
    | zero => omega
    | succ m' =>
      by_cases hm'0 : m' = 0
      · subst hm'0; rw [hm_val] at hmnone; simp [duvalPrefix, show 0 < s.length by omega] at hmnone
      · have hm'_some : duvalPrefix s m' ≠ none := fun hn ↦
          Nat.find_min hfirst (by rw [← hm_def]; omega) ⟨by omega, by omega, hn⟩
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hm'_some
        rcases (duvalPrefix_invariant m' (by omega) (by omega)).1 p hp with ⟨hp1, hpm', _, hper⟩
        have hlt : s[m']'(by omega) < s[m' - p]'(by omega) := by
          by_contra hge
          have : duvalPrefix s (m' + 1) ≠ none := by
            simp [duvalPrefix, show m' < s.length by omega, hm'0, hp, hge]; split_ifs <;> simp
          exact this (hm_val ▸ hmnone)
        exact not_lt_of_ge (hdrop p hp1 (by omega)) (lt_of_take_eq_of_getElem_lt (idx := m' - p)
          (by simp; omega) (by simp; omega)
          (fun j hj ↦ by
            rw [List.getElem_drop, List.getElem_take]
            simpa [Nat.add_comm p j] using hper j (by omega))
          (by
            rw [List.getElem_drop, List.getElem_take]
            simpa [show p + (m' - p) = m' by omega] using hlt))

/-- Exact correctness of `isNecklaceFast`: `isNecklaceFast s = decide (IsNecklace s)`. -/
theorem isNecklaceFast_eq_decide (s : List ℕ) :
    isNecklaceFast s = decide (IsNecklace s) := by
  by_cases hs : s = []
  · subst hs; simp [isNecklace_iff]
  · refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_iff, isNecklaceFast_def]
    constructor
    · intro h
      cases hdp : duvalPeriod? s with
      | none => simp [hdp] at h
      | some p =>
        simp only [hdp, decide_eq_true_eq] at h
        rcases duvalPeriod?_eq_some_spec hdp with ⟨hp1, hps, hlynd, _⟩
        have hneck_take := (isNecklace_and_isAperiodic_iff_isLyndon.mpr hlynd).1
        have hs_eq : s = wordPow (s.take p) (s.length / p) := by
          apply List.ext_getElem (by rw [length_wordPow, List.length_take_of_le hps,
            Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)])
          intro i hi₁ _
          simp only [getElem_wordPow hneck_take.ne_nil, List.length_take_of_le hps]
          exact getElem_eq_take_mod_of_duvalPeriod? hdp hi₁
        exact hs_eq ▸ wordPow_isNecklace hneck_take (Nat.div_pos hps hp1)
    · intro hneck
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
        (isPrenecklaceFast_iff.mpr ⟨hs, [], by simpa using hneck⟩)
      rw [hp, decide_eq_true_eq]
      refine ⟨List.length_pos_of_ne_nil hs, ?_⟩
      rcases duvalPeriod?_eq_some_spec hp with ⟨hp1, hps, hlynd, _⟩
      by_contra hmod
      set r := s.length % p; set q := s.length / p; set L := s.take p
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
      have hr_lt : r < p := Nat.mod_lt s.length hp1
      have hq_pos : 1 ≤ q := Nat.div_pos hps hp1
      have hL_len : L.length = p := List.length_take_of_le hps
      have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdiv_s : q * p + r = s.length := by
        have h := Nat.div_add_mod s.length p; rw [Nat.mul_comm] at h; exact h
      have hpow_len : (wordPow L q).length = q * p := by rw [length_wordPow, hL_len]
      have hs_eq : s = wordPow L q ++ L.take r := by
        apply List.ext_getElem (by
          rw [List.length_append, hpow_len, List.length_take_of_le (by omega)]; exact hdiv_s.symm)
        intro i hi₁ _
        have heq_mod := getElem_eq_take_mod_of_duvalPeriod? hp hi₁
        by_cases hiq : i < q * p
        · rw [List.getElem_append_left (by rw [hpow_len]; exact hiq),
            getElem_wordPow hL_ne q i (by rw [hpow_len]; exact hiq), heq_mod]
          exact getElem_congr_idx L (by rw [hL_len]) _
        · rw [List.getElem_append_right (by rw [hpow_len]; omega), List.getElem_take, heq_mod]
          have hqi : i / p = q :=
            Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
          have hdiv_i := Nat.div_add_mod i p
          have hmod_r : i % p = i - (wordPow L q).length := by
            rw [hpow_len]; rw [hqi, Nat.mul_comm p q] at hdiv_i; omega
          exact getElem_congr_idx L hmod_r _
      have hrot_eq : s.rotate (q * p) = L.take r ++ wordPow L q := by
        rw [List.rotate_eq_drop_append_take (by omega)]
        conv_lhs => rw [hs_eq]
        rw [← hpow_len, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
          List.take_append_of_le_length le_rfl, List.take_length]
      have hpow_q : wordPow L q = L.take r ++ (L.drop r ++ wordPow L (q - 1)) := by
        conv_lhs => rw [show q = 1 + (q - 1) by omega, wordPow_add, wordPow_one]
                    lhs; rw [← List.take_append_drop r L]
        rw [List.append_assoc]
      have hnot_pref : ¬ L <+: L.drop r := fun ⟨t, ht⟩ ↦ by
        have := congrArg List.length ht; rw [List.length_append, List.length_drop] at this; omega
      have hlt_app := append_lt_append_of_not_isPrefix (isLyndon_lt_drop hlynd hr_pos (by omega))
        hnot_pref (wordPow L (q - 1)) (wordPow L (q - 1) ++ L.take r)
      have hs_rot_lt : s.rotate (q * p) < s := by
        rw [hrot_eq, hs_eq]
        conv_lhs => rw [show q = 1 + (q - 1) by omega, wordPow_add, wordPow_one,
          ← List.append_assoc, List.append_assoc (L.take r)]
        conv_rhs => rw [hpow_q, List.append_assoc (L.take r)]
        exact append_lt_append_left (by simpa [List.append_assoc] using hlt_app)
      exact not_lt_of_ge (hneck.le_rotate (q * p)) hs_rot_lt

/-- Exact comparison step counter for `duvalLoop s i p`. -/
def duvalLoopSteps (s : List ℕ) (i p : ℕ) : ℕ :=
  if _ : i < s.length then
    if s[i] < s[i - p] then 1
    else if s[i] = s[i - p] then 1 + duvalLoopSteps s (i + 1) p
    else 1 + duvalLoopSteps s (i + 1) (i + 1)
  else 0
termination_by s.length - i

theorem duvalLoopSteps_eq (s : List ℕ) (i p : ℕ) :
    duvalLoopSteps s i p =
      if _ : i < s.length then
        if s[i] < s[i - p] then 1
        else if s[i] = s[i - p] then 1 + duvalLoopSteps s (i + 1) p
        else 1 + duvalLoopSteps s (i + 1) (i + 1)
      else 0 := by rw [duvalLoopSteps]

theorem duvalLoopSteps_le (s : List ℕ) (i p : ℕ) : duvalLoopSteps s i p ≤ s.length - i := by
  set k := s.length - i with hk; clear_value k
  induction k generalizing i p with
  | zero => rw [duvalLoopSteps_eq]; simp [show ¬ i < s.length by omega]
  | succ k ih =>
    have hi : i < s.length := by omega
    rw [duvalLoopSteps_eq]; simp only [hi, ↓reduceDIte]
    split_ifs
    · omega
    · have := ih (i + 1) p (by omega); omega
    · have := ih (i + 1) (i + 1) (by omega); omega

/-- Linear time step bound `n` for `isNecklaceFast` on length-`n` words. -/
def stepsIsNecklaceFast (n : ℕ) : ℕ := n

theorem stepsIsNecklaceFast_def (n : ℕ) : stepsIsNecklaceFast n = n := by rfl

theorem duvalLoopSteps_one_le (s : List ℕ) :
    duvalLoopSteps s 1 1 ≤ stepsIsNecklaceFast s.length :=
  (duvalLoopSteps_le s 1 1).trans (by rw [stepsIsNecklaceFast_def]; omega)

theorem stepsIsNecklaceFast_le (n : ℕ) : stepsIsNecklaceFast n ≤ n := le_rfl

/-- Linear workspace bound `n + 2 ≤ 2 * n + 2` for `isNecklaceFast` on length-`n` words. -/
def spaceIsNecklaceFast (n : ℕ) : ℕ := n + 2

theorem spaceIsNecklaceFast_def (n : ℕ) : spaceIsNecklaceFast n = n + 2 := by rfl

theorem spaceIsNecklaceFast_le (n : ℕ) : spaceIsNecklaceFast n ≤ 2 * n + 2 := by
  rw [spaceIsNecklaceFast_def]; omega

/-! ### Part 2: `O(n^2)`-time, `O(n)`-space `splitIdxFast` -/

/-- Linear-scan loop searching for the smallest rotation index `r` such that `s.rotate r` is
a necklace. -/
def splitIdxAux (s : List ℕ) (r : ℕ) : ℕ :=
  if r < s.length then
    if isNecklaceFast (s.rotate r) then r
    else splitIdxAux s (r + 1)
  else 0
termination_by s.length - r

theorem splitIdxAux_eq (s : List ℕ) (r : ℕ) :
    splitIdxAux s r =
      if r < s.length then
        if isNecklaceFast (s.rotate r) then r
        else splitIdxAux s (r + 1)
      else 0 := by rw [splitIdxAux]

/-- Quadratic-time, linear-space computation of `splitIdx s`. -/
def splitIdxFast (s : List ℕ) : ℕ := splitIdxAux s 0

theorem splitIdxFast_def (s : List ℕ) : splitIdxFast s = splitIdxAux s 0 := by rfl

/-- Fast computation of `splitP s`. -/
def splitPFast (s : List ℕ) : List ℕ := s.take (splitIdxFast s)

theorem splitPFast_def (s : List ℕ) : splitPFast s = s.take (splitIdxFast s) := by rfl

/-- Fast computation of `splitQ s`. -/
def splitQFast (s : List ℕ) : List ℕ := s.drop (splitIdxFast s)

theorem splitQFast_def (s : List ℕ) : splitQFast s = s.drop (splitIdxFast s) := by rfl

private theorem splitIdxAux_eq_splitIdx {s : List ℕ} (hs : s ≠ []) {r : ℕ}
    (hr : r ≤ splitIdx s) : splitIdxAux s r = splitIdx s := by
  set d := splitIdx s - r with hd; clear_value d
  induction d generalizing r with
  | zero =>
    obtain rfl : r = splitIdx s := by omega
    rw [splitIdxAux_eq]
    simp only [splitIdx_lt_length hs, ↓reduceIte, isNecklaceFast_eq_decide,
      decide_eq_true (isNecklace_rotate_splitIdx hs)]
  | succ d ih =>
    have hr_lt : r < splitIdx s := by omega
    have hr_len : r < s.length := lt_trans hr_lt (splitIdx_lt_length hs)
    have hnot : ¬ IsNecklace (s.rotate r) := fun hneck ↦
      not_lt_of_ge (splitIdx_le_of_isNecklace_rotate hr_len hneck) hr_lt
    rw [splitIdxAux_eq]
    simp only [hr_len, ↓reduceIte, isNecklaceFast_eq_decide, decide_eq_false hnot,
      Bool.false_eq_true]
    exact ih (by omega) (by omega)

/-- Exact correctness of `splitIdxFast`: `splitIdxFast s = splitIdx s`. -/
theorem splitIdxFast_eq_splitIdx (s : List ℕ) : splitIdxFast s = splitIdx s := by
  by_cases hs : s = []
  · subst hs; simp [splitIdxFast_def, splitIdxAux_eq]
  · exact splitIdxAux_eq_splitIdx hs (Nat.zero_le _)

/-- Exact correctness of `splitPFast`: `splitPFast s = splitP s`. -/
theorem splitPFast_eq_splitP (s : List ℕ) : splitPFast s = splitP s := by
  rw [splitPFast_def, splitP_def, splitIdxFast_eq_splitIdx]

/-- Exact correctness of `splitQFast`: `splitQFast s = splitQ s`. -/
theorem splitQFast_eq_splitQ (s : List ℕ) : splitQFast s = splitQ s := by
  rw [splitQFast_def, splitQ_def, splitIdxFast_eq_splitIdx]

/-- Exact step counter for `splitIdxAux s r`, summing rotation (`s.length`) and
`isNecklaceFast` (`duvalLoopSteps (s.rotate r) 1 1 + 1`) operations per iteration. -/
def splitIdxAuxSteps (s : List ℕ) (r : ℕ) : ℕ :=
  if r < s.length then
    let s' := s.rotate r
    s.length + duvalLoopSteps s' 1 1 + 1 +
      if isNecklaceFast s' then 0 else splitIdxAuxSteps s (r + 1)
  else 0
termination_by s.length - r

theorem splitIdxAuxSteps_eq (s : List ℕ) (r : ℕ) :
    splitIdxAuxSteps s r =
      if r < s.length then
        let s' := s.rotate r
        s.length + duvalLoopSteps s' 1 1 + 1 +
          if isNecklaceFast s' then 0 else splitIdxAuxSteps s (r + 1)
      else 0 := by rw [splitIdxAuxSteps]

theorem splitIdxAuxSteps_le (s : List ℕ) (r : ℕ) :
    splitIdxAuxSteps s r ≤ (s.length - r) * (2 * s.length) := by
  set k := s.length - r with hk; clear_value k
  induction k generalizing r with
  | zero => rw [splitIdxAuxSteps_eq]; simp [show ¬ r < s.length by omega]
  | succ k ih =>
    have hr : r < s.length := by omega
    rw [splitIdxAuxSteps_eq]; simp only [hr, ↓reduceIte]
    have hduv : duvalLoopSteps (s.rotate r) 1 1 ≤ s.length - 1 := by
      simpa [List.length_rotate] using duvalLoopSteps_le (s.rotate r) 1 1
    rw [Nat.succ_mul]
    split_ifs
    · omega
    · have hih := ih (r + 1) (by omega); omega

/-- Quadratic time step bound `2 * n ^ 2` for `splitIdxFast` on length-`n` words. -/
def stepsSplitIdxFast (n : ℕ) : ℕ := 2 * n ^ 2

theorem stepsSplitIdxFast_def (n : ℕ) : stepsSplitIdxFast n = 2 * n ^ 2 := by rfl

theorem splitIdxAuxSteps_zero_le (s : List ℕ) :
    splitIdxAuxSteps s 0 ≤ stepsSplitIdxFast s.length := by
  calc splitIdxAuxSteps s 0 ≤ (s.length - 0) * (2 * s.length) := splitIdxAuxSteps_le s 0
    _ = stepsSplitIdxFast s.length := by rw [stepsSplitIdxFast_def, Nat.sub_zero]; ring

theorem stepsSplitIdxFast_le (n : ℕ) : stepsSplitIdxFast n ≤ 2 * n ^ 2 := le_rfl

/-- Linear workspace bound `n + spaceIsNecklaceFast n ≤ 3 * n + 2` for `splitIdxFast`. -/
def spaceSplitIdxFast (n : ℕ) : ℕ := n + spaceIsNecklaceFast n

theorem spaceSplitIdxFast_def (n : ℕ) : spaceSplitIdxFast n = n + spaceIsNecklaceFast n := by rfl

theorem spaceSplitIdxFast_le (n : ℕ) : spaceSplitIdxFast n ≤ 3 * n + 2 := by
  rw [spaceSplitIdxFast_def, spaceIsNecklaceFast_def]; omega


end Papers.arxiv_2603_11934
