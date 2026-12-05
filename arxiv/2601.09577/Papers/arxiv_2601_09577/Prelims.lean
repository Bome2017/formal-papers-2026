module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preliminaries for Permutation Matching Under Parikh Budgets

This module formalizes Section 2 (`sec:prelim`, `main.tex:162-269`) of Shanto, Rahat, and Hasan,
*Permutation Matching Under Parikh Budgets: Linear-Time Detection, Packing, and Disjoint Selection*
(`arXiv:2601.09577`).

## Main definitions

* `Papers.arxiv_2601_09577.freq`: the Parikh (frequency) vector `freq S : α → ℕ` of a word
  `S : List α`.
* `Papers.arxiv_2601_09577.window`: the length-`m` sliding window `W_i = T[i..i+m-1]`.
* `Papers.arxiv_2601_09577.subword`, `subwordRange`, and `subwordInt`: contiguous substrings
  `T[l..r]` (with empty convention for `(0, -1)` as initialized in Algorithm 2).
* `Papers.arxiv_2601_09577.IsFeasible`: component-wise Parikh supply feasibility
  `freq S ≤ freq P`.
* `Papers.arxiv_2601_09577.parikhDiff` and `nonzeroCount`: the Parikh difference vector
  `Δ_i(c) = freq (W_i) c - freq P c` and nonzero coordinate count `nz_i`.
* `Papers.arxiv_2601_09577.updateDelta` and `updateNz`: the `O(1)` zero-crossing update
  primitive (`main.tex:295-302`).
* `Papers.arxiv_2601_09577.matchSet`, `matchInterval`, and `IsNonOverlapping`: match starting
  positions `ℳ`, fixed-length intervals `I_i = [i, i + m - 1]`, and pairwise disjointness.

## Main results

* `freq_eq_card_filter`: `freq S c = |{i : 0 ≤ i < |S|, S[i] = c}|`.
* `perm_iff_length_and_freq`: `X.Perm Y ↔ X.length = Y.length ∧ freq X = freq Y`.
* `freq_window_succ_int`: sliding-window Parikh update formula
  `freq (W_{i+1}) c = freq (W_i) c - 1[c = T[i]] + 1[c = T[i+m]]`.
* `nonzeroCount_eq_zero_iff` and `nonzeroCount_updateDelta`: exact zero-crossing maintenance
  of `nz`.
-/

public section

namespace Papers.arxiv_2601_09577

section WindowsAndSubwords

variable {α : Type*}

/-- The length-`m` window `W_i = T[i..i+m-1]` of text `T` starting at index `i`
(`main.tex:170`). -/
def window (T : List α) (i m : ℕ) : List α :=
  (T.drop i).take m

@[simp]
theorem window_zero_len (T : List α) (i : ℕ) : window T i 0 = [] := by
  simp [window]

theorem window_zero (T : List α) (m : ℕ) : window T 0 m = T.take m := by
  simp [window]

theorem window_length {T : List α} {i m : ℕ} (h : i + m ≤ T.length) :
    (window T i m).length = m := by
  simp only [window, List.length_take, List.length_drop]
  omega

theorem window_getElem {T : List α} {i m j : ℕ} (hj : j < (window T i m).length) :
    (window T i m)[j] = T[i + j]'(by
      simp only [window, List.length_take, List.length_drop] at hj
      omega) := by
  simp [window]

/-- Extending a window on the right by one character appends `T[i + m]`. -/
theorem window_take_succ {T : List α} {i m : ℕ} (h : i + m < T.length) :
    window T i (m + 1) = window T i m ++ [T[i + m]] := by
  have h1 : m < (T.drop i).length := by
    simp only [List.length_drop]
    omega
  simp only [window, List.take_succ_eq_append_getElem h1, List.getElem_drop]

/-- Removing the first character of `window T i (m + 1)` yields `window T (i + 1) m`. -/
theorem window_cons_shift {T : List α} {i m : ℕ} (h : i < T.length) :
    window T i (m + 1) = T[i] :: window T (i + 1) m := by
  rw [window, window, List.drop_eq_getElem_cons h, List.take_succ_cons]

/-- Mapping a function over a word commutes with taking a sliding window. -/
theorem window_map {β : Type*} (f : α → β) (T : List α) (i m : ℕ) :
    (window T i m).map f = window (T.map f) i m := by
  simp [window, List.map_take, List.map_drop]

/-- Every sliding window `window T i m` is a contiguous infix of `T`. -/
theorem window_isInfix (T : List α) (i m : ℕ) : window T i m <:+: T := by
  refine ⟨T.take i, (T.drop i).drop m, ?_⟩
  rw [window, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Half-open contiguous substring `T[l..r')` (empty when `r' ≤ l`). -/
def subwordRange (T : List α) (l r' : ℕ) : List α :=
  (T.drop l).take (r' - l)

/-- Closed contiguous substring `T[l..r]` for `0 ≤ l ≤ r < |T|` (`main.tex:166`). -/
def subword (T : List α) (l r : ℕ) : List α :=
  subwordRange T l (r + 1)

theorem subword_eq_subwordRange (T : List α) (l r : ℕ) :
    subword T l r = subwordRange T l (r + 1) := by
  rfl

/-- Closed contiguous substring with signed right endpoint `r : ℤ`, yielding `[]` when `r < l`
(in particular for `(0, -1)` as initialized in Algorithm 2, `main.tex:449`). -/
def subwordInt (T : List α) (l : ℕ) (r : ℤ) : List α :=
  if (l : ℤ) ≤ r then subword T l r.toNat else []

@[simp]
theorem subwordRange_eq_nil {T : List α} {l r' : ℕ} (h : r' ≤ l) :
    subwordRange T l r' = [] := by
  have : r' - l = 0 := Nat.sub_eq_zero_of_le h
  simp [subwordRange, this]

theorem subwordRange_length {T : List α} {l r' : ℕ} (hle : l ≤ r') (hr : r' ≤ T.length) :
    (subwordRange T l r').length = r' - l := by
  simp only [subwordRange, List.length_take, List.length_drop]
  omega

theorem subword_length {T : List α} {l r : ℕ} (hle : l ≤ r) (hr : r < T.length) :
    (subword T l r).length = r - l + 1 := by
  have h := subwordRange_length (T := T) (l := l) (r' := r + 1) (by omega) (by omega)
  simp only [subword]
  omega

theorem subwordInt_of_le {T : List α} {l : ℕ} {r : ℤ} (h : (l : ℤ) ≤ r) :
    subwordInt T l r = subword T l r.toNat := by
  simp [subwordInt, h]

theorem subwordInt_of_lt {T : List α} {l : ℕ} {r : ℤ} (h : r < l) :
    subwordInt T l r = [] := by
  have hnot : ¬((l : ℤ) ≤ r) := by omega
  simp [subwordInt, hnot]

/-- Extending `subwordRange T l r'` on the right appends `T[r']`. -/
theorem subwordRange_extend_right {T : List α} {l r' : ℕ} (hle : l ≤ r') (hr : r' < T.length) :
    subwordRange T l (r' + 1) = subwordRange T l r' ++ [T[r']] := by
  have h1 : r' - l < (T.drop l).length := by
    simp only [List.length_drop]
    omega
  have hsub : r' + 1 - l = (r' - l) + 1 := by omega
  simp only [subwordRange, hsub, List.take_succ_eq_append_getElem h1, List.getElem_drop]
  have hidx : l + (r' - l) = r' := by omega
  simp [hidx]

/-- Shrinking `subwordRange T l r'` on the left peels off `T[l]`. -/
theorem subwordRange_shrink_left {T : List α} {l r' : ℕ} (hlt : l < r') (hr : r' ≤ T.length) :
    subwordRange T l r' = T[l] :: subwordRange T (l + 1) r' := by
  have hl : l < T.length := by omega
  have hsub : r' - l = (r' - (l + 1)) + 1 := by omega
  rw [subwordRange, subwordRange, List.drop_eq_getElem_cons hl, hsub, List.take_succ_cons]

/-- Every `subwordRange T l r'` is a contiguous infix (substring) of `T`. -/
theorem subwordRange_isInfix (T : List α) (l r' : ℕ) : subwordRange T l r' <:+: T := by
  refine ⟨T.take l, (T.drop l).drop (r' - l), ?_⟩
  rw [subwordRange, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Every contiguous infix `S <:+: T` is equal to `subwordRange T l r'` for some `l ≤ r' ≤ |T|`. -/
theorem exists_subwordRange_of_isInfix {S T : List α} (h : S <:+: T) :
    ∃ l r', l ≤ r' ∧ r' ≤ T.length ∧ subwordRange T l r' = S := by
  rcases h with ⟨u, v, rfl⟩
  refine ⟨u.length, u.length + S.length, by omega, by simp, ?_⟩
  simp [subwordRange]

/-- Any element occurring in `subwordRange T l r'` occurs in `T`. -/
theorem mem_of_mem_subwordRange {T : List α} {l r' : ℕ} {c : α}
    (hc : c ∈ subwordRange T l r') : c ∈ T :=
  (subwordRange_isInfix T l r').subset hc

end WindowsAndSubwords

section ParikhVectors

variable {α : Type*} [DecidableEq α]

/-- The Parikh (frequency) vector of a word `S : List α`: `freq S c` is the number of occurrences
of symbol `c` in `S` (`main.tex:178`). -/
def freq (S : List α) (c : α) : ℕ :=
  S.count c

@[simp]
theorem freq_nil (c : α) : freq ([] : List α) c = 0 := by
  simp [freq]

@[simp]
theorem freq_cons (a : α) (S : List α) (c : α) :
    freq (a :: S) c = freq S c + if a = c then 1 else 0 := by
  simp only [freq, List.count_cons, beq_iff_eq]

@[simp]
theorem freq_append (S₁ S₂ : List α) (c : α) :
    freq (S₁ ++ S₂) c = freq S₁ c + freq S₂ c := by
  simp [freq]

/-- The Parikh vector equals the cardinality of the index set `{i : 0 ≤ i < |S| | S[i] = c}`
(`main.tex:178`). -/
theorem freq_eq_card_filter (S : List α) (c : α) :
    freq S c = (Finset.univ.filter fun i : Fin S.length ↦ S[i] = c).card := by
  induction S with
  | nil => simp
  | cons a S ih =>
    rw [freq_cons, ih]
    let f : Fin S.length ↪ Fin (S.length + 1) := Fin.succEmb S.length
    have hsplit :
        (Finset.univ.filter fun i : Fin (S.length + 1) ↦ (a :: S)[i] = c) =
          (if a = c then {(0 : Fin (S.length + 1))} else ∅) ∪
            (Finset.univ.filter fun i : Fin S.length ↦ S[i] = c).map f := by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map]
        change a = c ↔
          (0 : Fin (S.length + 1)) ∈ (if a = c then {(0 : Fin (S.length + 1))} else ∅) ∨
            ∃ j : Fin S.length, S[j] = c ∧ j.succ = 0
        constructor
        · intro h
          left
          simp [h]
        · intro h
          rcases h with h | ⟨j, _, hj⟩
          · split_ifs at h with hac
            · exact hac
            · simp at h
          · exact absurd hj (Fin.succ_ne_zero j)
      | succ j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map]
        change S[j] = c ↔
          j.succ ∈ (if a = c then {(0 : Fin (S.length + 1))} else ∅) ∨
            ∃ j' : Fin S.length, S[j'] = c ∧ j'.succ = j.succ
        constructor
        · intro h
          right
          exact ⟨j, h, rfl⟩
        · intro h
          rcases h with h | ⟨j', hj', hjj⟩
          · split_ifs at h with hac
            · simp only [Finset.mem_singleton] at h
              exact absurd h (Fin.succ_ne_zero j)
            · simp at h
          · have : j' = j := Fin.succ_injective _ hjj
            simpa [this] using hj'
    change (Finset.univ.filter fun i : Fin S.length ↦ S[i] = c).card +
        (if a = c then 1 else 0) =
      (Finset.univ.filter fun i : Fin (S.length + 1) ↦ (a :: S)[i] = c).card
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_map]
      split_ifs <;> simp [Nat.add_comm]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx2 with ⟨j, _, rfl⟩
      split_ifs at hx1 with hac
      · simp only [Finset.mem_singleton] at hx1
        exact Fin.succ_ne_zero j hx1
      · simp at hx1

/-- Every symbol count is bounded by the word length. -/
theorem freq_le_length (S : List α) (c : α) : freq S c ≤ S.length :=
  List.count_le_length

/-- A symbol not occurring in `S` has frequency `0`. -/
theorem freq_eq_zero_of_notMem {S : List α} {c : α} (hc : c ∉ S) : freq S c = 0 :=
  List.count_eq_zero.mpr hc

/-- The sum of all Parikh coordinates over a finite alphabet equals the word length. -/
theorem sum_freq_eq_length [Fintype α] (S : List α) :
    ∑ c : α, freq S c = S.length := by
  rw [← List.sum_toFinset_count_eq_length S]
  symm
  refine Finset.sum_subset (Finset.subset_univ S.toFinset) fun c _ hc ↦ ?_
  rw [List.mem_toFinset] at hc
  exact List.count_eq_zero.mpr hc

/-- Two words are permutations (anagrams) of each other if and only if they have the same length
and identical Parikh vectors (`main.tex:181-182`). -/
theorem perm_iff_length_and_freq {X Y : List α} :
    X.Perm Y ↔ X.length = Y.length ∧ freq X = freq Y := by
  constructor
  · intro h
    refine ⟨h.length_eq, funext fun c ↦ ?_⟩
    simpa [freq] using h.count_eq (a := c)
  · rintro ⟨_, hfreq⟩
    rw [List.perm_iff_count]
    intro c
    exact congrFun hfreq c

/-- Equality of Parikh vectors already implies permutation equivalence. -/
theorem perm_iff_freq_eq {X Y : List α} :
    X.Perm Y ↔ freq X = freq Y := by
  rw [List.perm_iff_count]
  exact ⟨fun h ↦ funext h, fun h c ↦ congrFun h c⟩

/-- Sliding-window Parikh update in `ℕ`: adding `T[i + m]` and removing `T[i]` relates `W_{i+1}`
and `W_i` (`main.tex:371`). -/
theorem freq_window_succ_add {T : List α} {i m : ℕ} (h : i + m < T.length) (c : α) :
    freq (window T (i + 1) m) c + (if T[i] = c then 1 else 0) =
      freq (window T i m) c + (if T[i + m] = c then 1 else 0) := by
  have h1 := congrArg (fun S ↦ freq S c) (window_take_succ (T := T) (i := i) (m := m) h)
  have h2 := congrArg (fun S ↦ freq S c)
    (window_cons_shift (T := T) (i := i) (m := m) (by omega))
  simp only [freq_append, freq_cons, freq_nil, zero_add] at h1 h2
  omega

/-- Sliding-window Parikh update in `ℤ` (`main.tex:371`):
`freq (W_{i+1}) c = freq (W_i) c - 1[c = T[i]] + 1[c = T[i+m]]`. -/
theorem freq_window_succ_int {T : List α} {i m : ℕ} (h : i + m < T.length) (c : α) :
    (freq (window T (i + 1) m) c : ℤ) =
      (freq (window T i m) c : ℤ) - (if c = T[i] then 1 else 0) +
        (if c = T[i + m] then 1 else 0) := by
  have hnat := freq_window_succ_add (T := T) (i := i) (m := m) h c
  have h1 : (if c = T[i] then (1 : ℤ) else 0) = ((if T[i] = c then 1 else 0 : ℕ) : ℤ) := by
    split_ifs with ha hb hb
    · rfl
    · exact absurd ha.symm hb
    · exact absurd hb.symm ha
    · rfl
  have h2 :
      (if c = T[i + m] then (1 : ℤ) else 0) = ((if T[i + m] = c then 1 else 0 : ℕ) : ℤ) := by
    split_ifs with ha hb hb
    · rfl
    · exact absurd ha.symm hb
    · exact absurd hb.symm ha
    · rfl
  rw [h1, h2]
  have hz :
      (freq (window T (i + 1) m) c : ℤ) + ((if T[i] = c then 1 else 0 : ℕ) : ℤ) =
        (freq (window T i m) c : ℤ) + ((if T[i + m] = c then 1 else 0 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  omega

/-- Monotonicity of `freq` under subword inclusion: enlarging a window to the left or right can only
increase symbol frequencies. -/
theorem freq_subwordRange_mono {T : List α} {l₁ l₂ r₁ r₂ : ℕ}
    (hl : l₁ ≤ l₂) (hr : r₂ ≤ r₁) (hle : l₂ ≤ r₂) (c : α) :
    freq (subwordRange T l₂ r₂) c ≤ freq (subwordRange T l₁ r₁) c := by
  have hsplit1 : subwordRange T l₁ r₁ =
      subwordRange T l₁ l₂ ++ subwordRange T l₂ r₁ := by
    have hsub : r₁ - l₁ = (l₂ - l₁) + (r₁ - l₂) := by omega
    simp only [subwordRange, hsub, List.take_add, List.drop_drop]
    have hidx : l₁ + (l₂ - l₁) = l₂ := by omega
    rw [hidx]
  have hsplit2 : subwordRange T l₂ r₁ =
      subwordRange T l₂ r₂ ++ subwordRange T r₂ r₁ := by
    have hsub : r₁ - l₂ = (r₂ - l₂) + (r₁ - r₂) := by omega
    simp only [subwordRange, hsub, List.take_add, List.drop_drop]
    have hidx : l₂ + (r₂ - l₂) = r₂ := by omega
    rw [hidx]
  rw [hsplit1, hsplit2, freq_append, freq_append]
  omega

/-- Component-wise Parikh supply feasibility `freq S ⪯ freq P` (`main.tex:197-199`). -/
def IsFeasible (P S : List α) : Prop :=
  ∀ c : α, freq S c ≤ freq P c

/-- Characterization of Parikh supply feasibility (`main.tex:197-199`). -/
theorem isFeasible_iff (P S : List α) :
    IsFeasible P S ↔ ∀ c : α, freq S c ≤ freq P c := by
  rfl

instance instDecidableIsFeasible [Fintype α] (P S : List α) : Decidable (IsFeasible P S) :=
  decidable_of_iff (∀ c : α, freq S c ≤ freq P c) (isFeasible_iff P S).symm

@[simp]
theorem isFeasible_nil (P : List α) : IsFeasible P [] := by
  intro c
  simp

theorem IsFeasible.of_subwordRange_mono {P T : List α} {l₁ l₂ r₁ r₂ : ℕ}
    (h : IsFeasible P (subwordRange T l₁ r₁))
    (hl : l₁ ≤ l₂) (hr : r₂ ≤ r₁) (hle : l₂ ≤ r₂) :
    IsFeasible P (subwordRange T l₂ r₂) := by
  intro c
  exact le_trans (freq_subwordRange_mono hl hr hle c) (h c)

/-- Any feasible word has length at most the supply pattern length `|P|`. -/
theorem IsFeasible.length_le {P S : List α} (h : IsFeasible P S) :
    S.length ≤ P.length := by
  rw [← List.sum_toFinset_count_eq_length S, ← List.sum_toFinset_count_eq_length P]
  have hsub : S.toFinset ⊆ P.toFinset := by
    intro c hc
    rw [List.mem_toFinset] at hc ⊢
    have hpos : 0 < freq S c := List.count_pos_iff.mpr hc
    exact List.count_pos_iff.mp (lt_of_lt_of_le hpos (h c))
  calc
    ∑ a ∈ S.toFinset, S.count a ≤ ∑ a ∈ S.toFinset, P.count a :=
      Finset.sum_le_sum fun c _ ↦ h c
    _ ≤ ∑ a ∈ P.toFinset, P.count a :=
      Finset.sum_le_sum_of_subset hsub

end ParikhVectors

section ParikhDiff

variable {α : Type*}

/-- The Parikh-difference vector `Δ_i(c) = freq (W_i) c - freq P c` (`main.tex:216`). -/
def parikhDiff [DecidableEq α] (T P : List α) (i : ℕ) (c : α) : ℤ :=
  (freq (window T i P.length) c : ℤ) - (freq P c : ℤ)

theorem parikhDiff_apply [DecidableEq α] (T P : List α) (i : ℕ) (c : α) :
    parikhDiff T P i c = (freq (window T i P.length) c : ℤ) - (freq P c : ℤ) := by
  rfl

/-- `W_i` has the same Parikh vector as `P` iff `Δ_i` is identically zero (`main.tex:219`). -/
theorem freq_window_eq_iff_parikhDiff_zero [DecidableEq α] (T P : List α) (i : ℕ) :
    freq (window T i P.length) = freq P ↔ ∀ c : α, parikhDiff T P i c = 0 := by
  constructor
  · intro h c
    simp only [parikhDiff, congrFun h c, sub_self]
  · intro h
    funext c
    have hc := h c
    simp only [parikhDiff] at hc
    omega

/-- The nonzero counter `nz(Δ) = |{c ∈ Σ : Δ(c) ≠ 0}|` (`main.tex:222`). -/
def nonzeroCount [Fintype α] (Δ : α → ℤ) : ℕ :=
  (Finset.univ.filter fun c : α ↦ Δ c ≠ 0).card

theorem nonzeroCount_eq_card [Fintype α] (Δ : α → ℤ) :
    nonzeroCount Δ = (Finset.univ.filter fun c : α ↦ Δ c ≠ 0).card := by
  rfl

/-- `nz(Δ) = 0` iff every coordinate of `Δ` is zero (`main.tex:224`). -/
theorem nonzeroCount_eq_zero_iff [Fintype α] (Δ : α → ℤ) :
    nonzeroCount Δ = 0 ↔ ∀ c : α, Δ c = 0 := by
  simp [nonzeroCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Window `W_i` is a permutation match of `P` iff its nonzero counter is `0` (`main.tex:224`). -/
theorem freq_window_eq_iff_nonzeroCount_zero [Fintype α] [DecidableEq α] (T P : List α) (i : ℕ) :
    freq (window T i P.length) = freq P ↔ nonzeroCount (parikhDiff T P i) = 0 := by
  rw [freq_window_eq_iff_parikhDiff_zero, nonzeroCount_eq_zero_iff]

/-- Coordinate update of a Parikh-difference vector: adds `δ` at coordinate `c`. -/
def updateDelta [DecidableEq α] (Δ : α → ℤ) (c : α) (δ : ℤ) : α → ℤ :=
  Function.update Δ c (Δ c + δ)

@[simp]
theorem updateDelta_self [DecidableEq α] (Δ : α → ℤ) (c : α) (δ : ℤ) :
    updateDelta Δ c δ c = Δ c + δ := by
  simp [updateDelta]

theorem updateDelta_of_ne [DecidableEq α] (Δ : α → ℤ) {a c : α} (h : a ≠ c) (δ : ℤ) :
    updateDelta Δ c δ a = Δ a := by
  simp [updateDelta, h]

/-- Constant-time zero-crossing update primitive for the nonzero counter (`main.tex:295-302`). -/
def updateNz (nz : ℕ) (oldVal newVal : ℤ) : ℕ :=
  if oldVal = 0 ∧ newVal ≠ 0 then nz + 1
  else if oldVal ≠ 0 ∧ newVal = 0 then nz - 1
  else nz

theorem updateNz_zero_ne (nz : ℕ) {a b : ℤ} (ha : a = 0) (hb : b ≠ 0) :
    updateNz nz a b = nz + 1 := by
  simp [updateNz, ha, hb]

theorem updateNz_ne_zero (nz : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b = 0) :
    updateNz nz a b = nz - 1 := by
  simp [updateNz, ha, hb]

theorem updateNz_same_zero (nz : ℕ) {a b : ℤ} (h : a = 0 ↔ b = 0) :
    updateNz nz a b = nz := by
  unfold updateNz
  by_cases ha : a = 0
  · have hb : b = 0 := h.mp ha
    simp [ha, hb]
  · have hb : b ≠ 0 := fun hb0 ↦ ha (h.mpr hb0)
    simp [ha, hb]

/-- Updating `Δ(c)` by `δ` and applying `updateNz` preserves the invariant
`nz = |{a : Δ(a) ≠ 0}|` (`main.tex:295-302`). -/
theorem nonzeroCount_updateDelta [Fintype α] [DecidableEq α] (Δ : α → ℤ) (c : α) (δ : ℤ) :
    nonzeroCount (updateDelta Δ c δ) = updateNz (nonzeroCount Δ) (Δ c) (Δ c + δ) := by
  let v : ℤ := Δ c + δ
  let S := Finset.univ.filter fun a : α ↦ Δ a ≠ 0
  let S' := Finset.univ.filter fun a : α ↦ Function.update Δ c v a ≠ 0
  change S'.card = updateNz S.card (Δ c) v
  have hother : ∀ a : α, a ≠ c → (a ∈ S' ↔ a ∈ S) := by
    intro a ha
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and,
      Function.update_of_ne ha]
  by_cases h0 : Δ c = 0
  · by_cases h1 : v = 0
    · have hEq : S' = S := by
        ext a
        by_cases hac : a = c
        · subst hac
          simp [S, S', h0, h1]
        · exact hother a hac
      simp [updateNz, h0, h1, hEq]
    · have hcNotMem : c ∉ S := by simp [S, h0]
      have hEq : S' = insert c S := by
        ext a
        by_cases hac : a = c
        · subst hac
          simp [S', h1]
        · simp [Finset.mem_insert, hac, hother a hac]
      simp [updateNz, h0, h1, hEq, Finset.card_insert_of_notMem hcNotMem]
  · by_cases h1 : v = 0
    · have hcMem : c ∈ S := by simp [S, h0]
      have hEq : S' = S.erase c := by
        ext a
        by_cases hac : a = c
        · subst hac
          simp [S', h1]
        · simp [Finset.mem_erase, hac, hother a hac]
      simp [updateNz, h0, h1, hEq, Finset.card_erase_of_mem hcMem]
    · have hEq : S' = S := by
        ext a
        by_cases hac : a = c
        · subst hac
          simp [S, S', h0, h1]
        · exact hother a hac
      simp [updateNz, h0, h1, hEq]

end ParikhDiff

section MatchesAndIntervals

/-- The set `ℳ = {i ∈ {0, ..., n - m} : freq (W_i) = freq P}` of all starting positions of
length-`m` permutation matches (`main.tex:207, 577`). -/
def matchSet {α : Type*} [Fintype α] [DecidableEq α] (T P : List α) : Finset ℕ :=
  if P.length ≤ T.length then
    (Finset.range (T.length - P.length + 1)).filter fun i ↦
      ∀ c : α, freq (window T i P.length) c = freq P c
  else ∅

theorem mem_matchSet_iff {α : Type*} [Fintype α] [DecidableEq α] {T P : List α} {i : ℕ} :
    i ∈ matchSet T P ↔ i + P.length ≤ T.length ∧ freq (window T i P.length) = freq P := by
  unfold matchSet
  split_ifs with hmn
  · simp only [Finset.mem_filter, Finset.mem_range, funext_iff]
    constructor
    · rintro ⟨hi, hfreq⟩
      exact ⟨by omega, hfreq⟩
    · rintro ⟨hi, hfreq⟩
      exact ⟨by omega, hfreq⟩
  · constructor
    · intro hi
      simp at hi
    · rintro ⟨hi, _⟩
      omega

/-- The match interval `I_i = [i, i + m - 1]` associated with a match starting at `i`
(`main.tex:209, 582`). -/
def matchInterval (m i : ℕ) : Set ℕ :=
  Set.Icc i (i + m - 1)

/-- A set `S` of start indices is non-overlapping (for length `m`) if the corresponding closed
intervals `I_i = [i, i + m - 1]` are pairwise disjoint (`main.tex:584-585`). -/
def IsNonOverlapping (m : ℕ) (S : Finset ℕ) : Prop :=
  (S : Set ℕ).PairwiseDisjoint (matchInterval m)

/-- For positive length `m > 0`, two closed intervals `[i, i + m - 1]` and `[j, j + m - 1]` with
`i < j` are disjoint if and only if `i + m ≤ j`. -/
theorem disjoint_matchInterval_iff_of_lt {m i j : ℕ} (hm : 0 < m) (hij : i < j) :
    Disjoint (matchInterval m i) (matchInterval m j) ↔ i + m ≤ j := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra hlt
    have hj_in_i : j ∈ matchInterval m i := by
      simp only [matchInterval, Set.mem_Icc]
      omega
    have hj_in_j : j ∈ matchInterval m j := by
      simp only [matchInterval, Set.mem_Icc]
      omega
    exact h hj_in_i hj_in_j
  · intro h x hxi hxj
    simp only [matchInterval, Set.mem_Icc] at hxi hxj
    omega

/-- Characterization of `IsNonOverlapping` in terms of index separation `i + m ≤ j` for `i < j`. -/
theorem isNonOverlapping_iff {m : ℕ} (hm : 0 < m) (S : Finset ℕ) :
    IsNonOverlapping m S ↔ ∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j := by
  constructor
  · intro h i hi j hj hij
    have hdisj : Disjoint (matchInterval m i) (matchInterval m j) :=
      h hi hj (ne_of_lt hij)
    exact (disjoint_matchInterval_iff_of_lt hm hij).mp hdisj
  · intro h i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (disjoint_matchInterval_iff_of_lt hm hij).mpr (h i hi j hj hij)
    · exact ((disjoint_matchInterval_iff_of_lt hm hji).mpr (h j hj i hi hji)).symm

end MatchesAndIntervals

end Papers.arxiv_2601_09577
