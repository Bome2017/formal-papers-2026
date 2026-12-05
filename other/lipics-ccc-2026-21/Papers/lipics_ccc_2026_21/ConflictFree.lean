module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Infix

/-!
# Conflict-Free and Double-Conflict-Free Words

This module formalizes Section 5 of Cohen and Cohen (LIPIcs CCC 2026), *Wide Replacement Products
Meet Gray Codes: Toward Optimal Small-Bias Sets*, proving all results under standard Lean axioms.

## Main definitions

* `Papers.lipics_ccc_2026_21.HasConflict`, `IsConflictFree`: words with conflicts and
  conflict-free words.
* `Papers.lipics_ccc_2026_21.IsDoubleConflictFree`: words of length less than two or containing
  two consecutive letters each occurring exactly once.
* `Papers.lipics_ccc_2026_21.IsInterval`, `IsConflictFreeOnIntervals`,
  `IsDoubleConflictFreeOnIntervals`: contiguous subwords and interval-hereditary conflict-freeness.
* `Papers.lipics_ccc_2026_21.grayConflictFreeWord`: explicit Gray-code-style word of length
  `2 ^ s - 1` over `Fin s`.
* `Papers.lipics_ccc_2026_21.doubleConflictFreeWord`: explicit word of length
  `3 * 2 ^ (s - 1) - 2` over `Fin (2 * s - 1)` for `1 ≤ s`.

## Main results

* `Papers.lipics_ccc_2026_21.not_hasConflict_iff_isConflictFree`: equivalence between having no
  conflict and being conflict-free.
* `Papers.lipics_ccc_2026_21.lemma_14_grayConflictFreeWord`: `grayConflictFreeWord s` is
  conflict-free on intervals with length `2 ^ s - 1`.
* `Papers.lipics_ccc_2026_21.remark_15_not_isConflictFreeOnIntervals`: optimality bound showing
  no word of length at least `2 ^ s` over `Fin s` is conflict-free on intervals.
* `Papers.lipics_ccc_2026_21.lemma_16_doubleConflictFreeWord`, `lemma_16`: explicit word of length
  `3 * 2 ^ (s - 1) - 2` over `Fin (2 * s - 1)` that is double conflict-free on intervals.
* `Papers.lipics_ccc_2026_21.remark_17_not_isDoubleConflictFreeOnIntervals`: tightness bound
  showing no word of length at least `3 * 2 ^ (s - 1) - 1` over `Fin (2 * s - 1)` is double
  conflict-free on intervals.
-/

public section

namespace Papers.lipics_ccc_2026_21

section Definitions

variable {α : Type*}

/-- A nonempty word has a conflict if every letter occurring in it occurs at least twice. -/
def HasConflict [DecidableEq α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ a ∈ w, 2 ≤ w.count a

/-- A word is conflict-free if it is empty or some letter occurs in it exactly once. -/
def IsConflictFree [DecidableEq α] (w : List α) : Prop :=
  w = [] ∨ ∃ a : α, w.count a = 1

theorem hasConflict_iff [DecidableEq α] (w : List α) :
    HasConflict w ↔ w ≠ [] ∧ ∀ a ∈ w, 2 ≤ w.count a := by
  rfl

theorem isConflictFree_iff [DecidableEq α] (w : List α) :
    IsConflictFree w ↔ w = [] ∨ ∃ a : α, w.count a = 1 := by
  rfl

/-- A word has no conflict if and only if it is conflict-free. -/
theorem not_hasConflict_iff_isConflictFree [DecidableEq α] (w : List α) :
    ¬ HasConflict w ↔ IsConflictFree w := by
  constructor
  · intro h
    by_cases hw : w = []
    · exact Or.inl hw
    · right
      have hnot : ¬ ∀ a ∈ w, 2 ≤ w.count a := fun hall => h ⟨hw, hall⟩
      push Not at hnot
      obtain ⟨a, ha, hlt⟩ := hnot
      have hpos : 0 < w.count a := List.count_pos_iff.mpr ha
      exact ⟨a, by omega⟩
  · rintro (rfl | ⟨a, ha⟩) ⟨hne, hall⟩
    · exact hne rfl
    · have hmem : a ∈ w := List.count_pos_iff.mp (by omega)
      have hge := hall a hmem
      omega

/-- A word is double conflict-free if its length is less than two or it contains two consecutive
letters that each occur exactly once in the word. -/
def IsDoubleConflictFree [DecidableEq α] (w : List α) : Prop :=
  w.length < 2 ∨
    ∃ (u v : List α) (a b : α), w = u ++ [a, b] ++ v ∧ w.count a = 1 ∧ w.count b = 1

theorem isDoubleConflictFree_iff [DecidableEq α] (w : List α) :
    IsDoubleConflictFree w ↔
      w.length < 2 ∨
        ∃ (u v : List α) (a b : α), w = u ++ [a, b] ++ v ∧ w.count a = 1 ∧ w.count b = 1 := by
  rfl

/-- Every double-conflict-free word of length at least two splits around two distinct consecutive
letters neither of which appears in the prefix or suffix. -/
theorem IsDoubleConflictFree.exists_split [DecidableEq α] {w : List α}
    (hw : IsDoubleConflictFree w) (hlen : 2 ≤ w.length) :
    ∃ (u v : List α) (a b : α),
      w = u ++ [a, b] ++ v ∧ a ≠ b ∧ a ∉ u ∧ a ∉ v ∧ b ∉ u ∧ b ∉ v := by
  rcases hw with hlt | ⟨u, v, a, b, hw_eq, ha, hb⟩
  · omega
  · rw [hw_eq, List.count_append, List.count_append] at ha hb
    have hab : a ≠ b := by
      intro h
      subst h
      have h2 : [a, a].count a = 2 := by simp
      omega
    have hca : [a, b].count a = 1 := by simp [hab]
    have hcb : [a, b].count b = 1 := by simp [hab]
    refine ⟨u, v, a, b, hw_eq, hab, ?_, ?_, ?_, ?_⟩
    · exact List.count_eq_zero.mp (by omega)
    · exact List.count_eq_zero.mp (by omega)
    · exact List.count_eq_zero.mp (by omega)
    · exact List.count_eq_zero.mp (by omega)

private theorem isDoubleConflictFree_of_split [DecidableEq α] {w u v : List α} {a b : α}
    (hw : w = u ++ [a, b] ++ v) (hab : a ≠ b)
    (hau : a ∉ u) (hav : a ∉ v) (hbu : b ∉ u) (hbv : b ∉ v) :
    IsDoubleConflictFree w := by
  right
  refine ⟨u, v, a, b, hw, ?_, ?_⟩
  · rw [hw, List.count_append, List.count_append, List.count_eq_zero.mpr hau,
      List.count_eq_zero.mpr hav]
    simp [hab]
  · rw [hw, List.count_append, List.count_append, List.count_eq_zero.mpr hbu,
      List.count_eq_zero.mpr hbv]
    simp [hab]

/-- A contiguous subword (interval) of a word `w` is an infix `u <:+: w`. -/
def IsInterval (u w : List α) : Prop :=
  u <:+: w

theorem isInterval_iff (u w : List α) : IsInterval u w ↔ u <:+: w := by
  rfl

/-- A word is conflict-free on intervals if every contiguous subword is conflict-free. -/
def IsConflictFreeOnIntervals [DecidableEq α] (w : List α) : Prop :=
  ∀ u, u <:+: w → IsConflictFree u

/-- A word is double conflict-free on intervals if every contiguous subword is double
conflict-free. -/
def IsDoubleConflictFreeOnIntervals [DecidableEq α] (w : List α) : Prop :=
  ∀ u, u <:+: w → IsDoubleConflictFree u

theorem isConflictFreeOnIntervals_iff [DecidableEq α] (w : List α) :
    IsConflictFreeOnIntervals w ↔ ∀ u, u <:+: w → IsConflictFree u := by
  rfl

theorem isDoubleConflictFreeOnIntervals_iff [DecidableEq α] (w : List α) :
    IsDoubleConflictFreeOnIntervals w ↔ ∀ u, u <:+: w → IsDoubleConflictFree u := by
  rfl

/-- Being conflict-free on intervals is closed under taking contiguous subwords. -/
theorem IsConflictFreeOnIntervals.of_infix [DecidableEq α] {u w : List α}
    (hw : IsConflictFreeOnIntervals w) (h : u <:+: w) :
    IsConflictFreeOnIntervals u :=
  fun t ht => hw t (ht.trans h)

/-- Being double conflict-free on intervals is closed under taking contiguous subwords. -/
theorem IsDoubleConflictFreeOnIntervals.of_infix [DecidableEq α] {u w : List α}
    (hw : IsDoubleConflictFreeOnIntervals w) (h : u <:+: w) :
    IsDoubleConflictFreeOnIntervals u :=
  fun t ht => hw t (ht.trans h)

/-- A word that is conflict-free on intervals is in particular conflict-free. -/
theorem IsConflictFreeOnIntervals.isConflictFree [DecidableEq α] {w : List α}
    (hw : IsConflictFreeOnIntervals w) : IsConflictFree w :=
  hw w (List.infix_refl w)

/-- A word that is double conflict-free on intervals is in particular double conflict-free. -/
theorem IsDoubleConflictFreeOnIntervals.isDoubleConflictFree [DecidableEq α] {w : List α}
    (hw : IsDoubleConflictFreeOnIntervals w) : IsDoubleConflictFree w :=
  hw w (List.infix_refl w)

/-- Reversing a conflict-free word preserves conflict-freeness. -/
theorem IsConflictFree.reverse [DecidableEq α] {w : List α} (hw : IsConflictFree w) :
    IsConflictFree w.reverse := by
  rcases hw with rfl | ⟨a, ha⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, by simpa [List.count_reverse] using ha⟩

/-- Reversing a word that is conflict-free on intervals preserves conflict-freeness on intervals. -/
theorem IsConflictFreeOnIntervals.reverse [DecidableEq α] {w : List α}
    (hw : IsConflictFreeOnIntervals w) : IsConflictFreeOnIntervals w.reverse := by
  intro u hu
  have hrev : u.reverse <:+: w := by
    simpa [List.reverse_reverse] using List.reverse_infix.mpr hu
  simpa [List.reverse_reverse] using (hw u.reverse hrev).reverse

/-- Reversing a double-conflict-free word preserves double conflict-freeness. -/
theorem IsDoubleConflictFree.reverse [DecidableEq α] {w : List α}
    (hw : IsDoubleConflictFree w) : IsDoubleConflictFree w.reverse := by
  rcases hw with hlt | ⟨u, v, a, b, hw_eq, ha, hb⟩
  · exact Or.inl (by simpa using hlt)
  · right
    refine ⟨v.reverse, u.reverse, b, a, ?_, ?_, ?_⟩
    · simp [hw_eq, List.append_assoc]
    · simpa [List.count_reverse] using hb
    · simpa [List.count_reverse] using ha

/-- Reversing a word that is double conflict-free on intervals preserves the property. -/
theorem IsDoubleConflictFreeOnIntervals.reverse [DecidableEq α] {w : List α}
    (hw : IsDoubleConflictFreeOnIntervals w) : IsDoubleConflictFreeOnIntervals w.reverse := by
  intro u hu
  have hrev : u.reverse <:+: w := by
    simpa [List.reverse_reverse] using List.reverse_infix.mpr hu
  simpa [List.reverse_reverse] using (hw u.reverse hrev).reverse

end Definitions

section ListAndMapHelpers

private theorem list_split_pair {α : Type*} (w : List α) (k : ℕ) (hk : k + 2 ≤ w.length) :
    w = w.take k ++ [w[k]'(by omega), w[k + 1]'(by omega)] ++ w.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k w]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp [List.append_assoc]

private theorem infix_map_exists {α β : Type*} {f : α → β} {u : List β} {w : List α}
    (hu : u <:+: w.map f) : ∃ u₀ : List α, u₀ <:+: w ∧ u₀.map f = u := by
  rcases hu with ⟨l₁, l₂, h⟩
  refine ⟨(w.drop l₁.length).take u.length, ?_, ?_⟩
  · exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · rw [List.map_take, List.map_drop, ← h]
    have hdrop : (l₁ ++ u ++ l₂).drop l₁.length = u ++ l₂ := by
      rw [List.append_assoc, List.drop_left]
    rw [hdrop, List.take_left]

private theorem isConflictFree_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    IsConflictFree (w.map f) ↔ IsConflictFree w := by
  constructor
  · rintro (hnil | ⟨b, hb⟩)
    · exact Or.inl (List.map_eq_nil_iff.mp hnil)
    · have hmem : b ∈ w.map f := List.count_pos_iff.mp (by omega)
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
      exact Or.inr ⟨a, by rwa [List.count_map_of_injective _ _ hf] at hb⟩
  · rintro (rfl | ⟨a, ha⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨f a, by rwa [List.count_map_of_injective _ _ hf]⟩

private theorem isConflictFreeOnIntervals_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    IsConflictFreeOnIntervals (w.map f) ↔ IsConflictFreeOnIntervals w := by
  constructor
  · intro hw u hu
    exact (isConflictFree_map_iff hf u).mp (hw (u.map f) (hu.map f))
  · intro hw u hu
    obtain ⟨u₀, hu₀, rfl⟩ := infix_map_exists hu
    exact (isConflictFree_map_iff hf u₀).mpr (hw u₀ hu₀)

private theorem isDoubleConflictFree_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    IsDoubleConflictFree (w.map f) ↔ IsDoubleConflictFree w := by
  constructor
  · intro hw
    by_cases hlen : w.length < 2
    · exact Or.inl hlen
    · have hlen_map : 2 ≤ (w.map f).length := by simp; omega
      obtain ⟨u, v, a, b, hEq, hab, hau, hav, hbu, hbv⟩ := hw.exists_split hlen_map
      have hsum : u.length + 2 + v.length = w.length := by
        have := congrArg List.length hEq
        simp at this
        omega
      let u₀ := w.take u.length
      let a₀ := w[u.length]'(by omega)
      let b₀ := w[u.length + 1]'(by omega)
      let v₀ := w.drop (u.length + 2)
      have hw_split : w = u₀ ++ [a₀, b₀] ++ v₀ := list_split_pair w u.length (by omega)
      have hmap_eq : u₀.map f ++ [f a₀, f b₀] ++ v₀.map f = u ++ [a, b] ++ v := by
        calc
          u₀.map f ++ [f a₀, f b₀] ++ v₀.map f = (u₀ ++ [a₀, b₀] ++ v₀).map f := by simp
          _ = w.map f := by rw [← hw_split]
          _ = u ++ [a, b] ++ v := hEq
      have hu_eq : u₀.map f = u := by
        have := congrArg (List.take u.length) hmap_eq
        have hlen_u₀ : (u₀.map f).length = u.length := by simp [u₀]; omega
        rw [List.append_assoc, List.take_left' hlen_u₀, List.append_assoc, List.take_left] at this
        exact this
      have hrest : [f a₀, f b₀] ++ v₀.map f = [a, b] ++ v := by
        rw [List.append_assoc, List.append_assoc, hu_eq] at hmap_eq
        exact List.append_cancel_left hmap_eq
      have ha₀ : f a₀ = a := by
        have := congrArg (fun l => l[0]?) hrest
        simpa using this
      have hb₀ : f b₀ = b := by
        have := congrArg (fun l => l[1]?) hrest
        simpa using this
      have hv_eq : v₀.map f = v := by
        have := congrArg (List.drop 2) hrest
        simpa using this
      apply isDoubleConflictFree_of_split hw_split
      · intro h; exact hab (by rw [← ha₀, ← hb₀, h])
      · intro h; exact hau (by rw [← hu_eq, ← ha₀]; exact List.mem_map_of_mem h)
      · intro h; exact hav (by rw [← hv_eq, ← ha₀]; exact List.mem_map_of_mem h)
      · intro h; exact hbu (by rw [← hu_eq, ← hb₀]; exact List.mem_map_of_mem h)
      · intro h; exact hbv (by rw [← hv_eq, ← hb₀]; exact List.mem_map_of_mem h)
  · rintro (hlt | ⟨u, v, a, b, hw_eq, ha, hb⟩)
    · exact Or.inl (by simpa using hlt)
    · right
      refine ⟨u.map f, v.map f, f a, f b, ?_, ?_, ?_⟩
      · simp [hw_eq]
      · rwa [List.count_map_of_injective _ _ hf]
      · rwa [List.count_map_of_injective _ _ hf]

private theorem isDoubleConflictFreeOnIntervals_map_iff {α β : Type*}
    [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f) (w : List α) :
    IsDoubleConflictFreeOnIntervals (w.map f) ↔ IsDoubleConflictFreeOnIntervals w := by
  constructor
  · intro hw u hu
    exact (isDoubleConflictFree_map_iff hf u).mp (hw (u.map f) (hu.map f))
  · intro hw u hu
    obtain ⟨u₀, hu₀, rfl⟩ := infix_map_exists hu
    exact (isDoubleConflictFree_map_iff hf u₀).mpr (hw u₀ hu₀)

end ListAndMapHelpers

section Lemma14AndRemark15

private theorem isConflictFreeOnIntervals_sandwich {α : Type*} [DecidableEq α]
    {p : List α} {c : α} (hp : IsConflictFreeOnIntervals p) (hc : c ∉ p) :
    IsConflictFreeOnIntervals (p ++ [c] ++ p) := by
  intro u hu
  rcases hu with ⟨l₁, l₂, hEq⟩
  have hlen_lhs : (l₁ ++ u ++ l₂).length = p.length + 1 + p.length := by
    rw [hEq]
    simp
    omega
  by_cases h1 : l₁.length + u.length ≤ p.length
  · have htake := congrArg (List.take p.length) hEq
    have hR : (p ++ [c] ++ p).take p.length = p := by
      rw [List.append_assoc, List.take_left]
    have hL : (l₁ ++ u ++ l₂).take p.length =
        l₁ ++ u ++ l₂.take (p.length - (l₁.length + u.length)) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
      simp
    rw [hL, hR] at htake
    exact hp u ⟨l₁, l₂.take (p.length - (l₁.length + u.length)), htake⟩
  · by_cases h2 : p.length < l₁.length
    · have hdrop := congrArg (List.drop (p.length + 1)) hEq
      have hR : (p ++ [c] ++ p).drop (p.length + 1) = p := by
        have hlen : (p ++ [c]).length = p.length + 1 := by simp
        rw [← hlen, List.drop_left]
      have hL : (l₁ ++ u ++ l₂).drop (p.length + 1) =
          l₁.drop (p.length + 1) ++ u ++ l₂ := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [hL, hR] at hdrop
      exact hp u ⟨l₁.drop (p.length + 1), l₂, hdrop⟩
    · right
      refine ⟨c, ?_⟩
      have hmem : c ∈ u := by
        have hidx : p.length - l₁.length < u.length := by omega
        have hgetL : (l₁ ++ u ++ l₂)[p.length]'(by omega) =
            u[p.length - l₁.length]'hidx := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        have hgetR : (p ++ [c] ++ p)[p.length]'(by simp) = c := by
          simp
        have hget : u[p.length - l₁.length]'hidx = c := by
          rw [← hgetL, ← hgetR]
          simp [hEq]
        rw [← hget]
        exact List.getElem_mem hidx
      have hpos : 0 < u.count c := List.count_pos_iff.mpr hmem
      have hle : u.count c ≤ (p ++ [c] ++ p).count c := by
        rw [← hEq, List.count_append, List.count_append]
        omega
      have htot : (p ++ [c] ++ p).count c = 1 := by
        rw [List.count_append, List.count_append, List.count_eq_zero.mpr hc]
        simp
      omega

/-- The explicit Gray-code-style word of length `2 ^ s - 1` over `Fin s`. -/
def grayConflictFreeWord : (s : ℕ) → List (Fin s)
  | 0 => []
  | s + 1 =>
    let prev := (grayConflictFreeWord s).map Fin.castSucc
    prev ++ [Fin.last s] ++ prev

theorem grayConflictFreeWord_zero : grayConflictFreeWord 0 = [] := by
  rfl

theorem grayConflictFreeWord_succ (s : ℕ) :
    grayConflictFreeWord (s + 1) =
      (grayConflictFreeWord s).map Fin.castSucc ++ [Fin.last s] ++
        (grayConflictFreeWord s).map Fin.castSucc := by
  rfl

/-- The Gray-code-style conflict-free word over `Fin s` has length `2 ^ s - 1`. -/
theorem length_grayConflictFreeWord (s : ℕ) :
    (grayConflictFreeWord s).length = 2 ^ s - 1 := by
  induction s with
  | zero => simp [grayConflictFreeWord]
  | succ s ih =>
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    simp [grayConflictFreeWord, ih, Nat.pow_succ]
    omega

/-- The explicit Gray-code-style word over `Fin s` is conflict-free on intervals. -/
theorem lemma_14_grayConflictFreeWord (s : ℕ) :
    IsConflictFreeOnIntervals (grayConflictFreeWord s) := by
  induction s with
  | zero =>
    intro u hu
    have hnil : u = [] := List.infix_nil.mp hu
    exact Or.inl hnil
  | succ s ih =>
    rw [grayConflictFreeWord_succ]
    apply isConflictFreeOnIntervals_sandwich
    · exact (isConflictFreeOnIntervals_map_iff (Fin.castSucc_injective s) _).mpr ih
    · intro hmem
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
      exact Fin.castSucc_ne_last a ha

/-- For every `s`, there exists a word of length `2 ^ s - 1` over `Fin s` that is conflict-free
on intervals. -/
theorem lemma_14 (s : ℕ) :
    ∃ w : List (Fin s), w.length = 2 ^ s - 1 ∧ IsConflictFreeOnIntervals w :=
  ⟨grayConflictFreeWord s, length_grayConflictFreeWord s, lemma_14_grayConflictFreeWord s⟩

private theorem card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun x : α => x ≠ a) = Finset.univ \ ({a} : Finset α) := by
    ext x
    simp
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]

private theorem not_isConflictFreeOnIntervals_of_card_le.{u} :
    ∀ (n : ℕ) {α : Type u} [Fintype α] [DecidableEq α] (w : List α),
      Fintype.card α ≤ n → 2 ^ n ≤ w.length → ¬ IsConflictFreeOnIntervals w
  | 0, α, _, _, w, hcard, hlen, _ => by
    have hne : w ≠ [] := by
      intro h; subst h; simp at hlen
    obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil w hne
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  | n + 1, α, _, _, w, hcard, hlen, hw => by
    have hne : w ≠ [] := by
      intro h; subst h
      simp at hlen
    rcases hw.isConflictFree with hnil | ⟨a, ha⟩
    · exact hne hnil
    · have hmem : a ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨u, v, hw_eq⟩ := List.append_of_mem hmem
      have hcount : u.count a + 1 + v.count a = 1 := by
        have := ha
        rw [hw_eq, List.count_append, List.count_cons_self] at this
        omega
      have hau : a ∉ u := List.count_eq_zero.mp (by omega)
      have hav : a ∉ v := List.count_eq_zero.mp (by omega)
      have hlen_uv : u.length + v.length + 1 = w.length := by
        have := congrArg List.length hw_eq
        simp at this
        omega
      have hpow : 2 ^ n ≤ u.length ∨ 2 ^ n ≤ v.length := by
        rw [Nat.pow_succ] at hlen
        omega
      have hcard' : Fintype.card { x : α // x ≠ a } ≤ n := by
        rw [card_subtype_ne a]
        omega
      rcases hpow with hu_len | hv_len
      · let u' : List { x : α // x ≠ a } :=
          u.attach.map fun x => ⟨x.1, fun hx => hau (hx ▸ x.2)⟩
        have hu'_map : u'.map Subtype.val = u := by
          simp [u', List.map_map, Function.comp_def]
        have hu'_len : 2 ^ n ≤ u'.length := by
          simpa [u'] using hu_len
        have hu'_cf : IsConflictFreeOnIntervals u' := by
          have hu_inf : u <:+: w := ⟨[], a :: v, by simpa using hw_eq.symm⟩
          have hu_cf : IsConflictFreeOnIntervals (u'.map Subtype.val) := by
            rw [hu'_map]
            exact hw.of_infix hu_inf
          exact (isConflictFreeOnIntervals_map_iff Subtype.val_injective u').mp hu_cf
        exact not_isConflictFreeOnIntervals_of_card_le n u' hcard' hu'_len hu'_cf
      · let v' : List { x : α // x ≠ a } :=
          v.attach.map fun x => ⟨x.1, fun hx => hav (hx ▸ x.2)⟩
        have hv'_map : v'.map Subtype.val = v := by
          simp [v', List.map_map, Function.comp_def]
        have hv'_len : 2 ^ n ≤ v'.length := by
          simpa [v'] using hv_len
        have hv'_cf : IsConflictFreeOnIntervals v' := by
          have hv_inf : v <:+: w := ⟨u ++ [a], [], by simp [hw_eq]⟩
          have hv_cf : IsConflictFreeOnIntervals (v'.map Subtype.val) := by
            rw [hv'_map]
            exact hw.of_infix hv_inf
          exact (isConflictFreeOnIntervals_map_iff Subtype.val_injective v').mp hv_cf
        exact not_isConflictFreeOnIntervals_of_card_le n v' hcard' hv'_len hv'_cf

/-- No word of length at least `2 ^ s` over `Fin s` is conflict-free on intervals. -/
theorem remark_15_not_isConflictFreeOnIntervals (s : ℕ) (w : List (Fin s))
    (hw : 2 ^ s ≤ w.length) : ¬ IsConflictFreeOnIntervals w :=
  not_isConflictFreeOnIntervals_of_card_le s w (by simp) hw

/-- There exists a word of length `2 ^ 2` over `Fin 2` that is conflict-free as a whole word,
while failing to be conflict-free on intervals. -/
theorem remark_15_whole_word_counterexample :
    ∃ w : List (Fin 2), w.length = 2 ^ 2 ∧ IsConflictFree w ∧ ¬ IsConflictFreeOnIntervals w := by
  refine ⟨[0, 1, 1, 1], by decide, Or.inr ⟨0, by decide⟩, ?_⟩
  intro hcf
  have hsub : [1, 1] <:+: ([0, 1, 1, 1] : List (Fin 2)) := ⟨[0], [1], rfl⟩
  rcases hcf [1, 1] hsub with hnil | ⟨a, ha⟩
  · cases hnil
  · rcases a with ⟨_ | _ | n, hn⟩
    · simp at ha
    · simp at ha
    · omega

end Lemma14AndRemark15

section Lemma16AndRemark17

private theorem isDoubleConflictFree_append_singleton {α : Type*} [DecidableEq α]
    {s : List α} {a : α} (hs : IsDoubleConflictFree s) (hne : s ≠ []) (ha : a ∉ s) :
    IsDoubleConflictFree (s ++ [a]) := by
  by_cases hlen : s.length < 2
  · match s with
    | [] => exact (hne rfl).elim
    | [x] =>
      have hxa : x ≠ a := fun h => ha (by simp [h])
      exact isDoubleConflictFree_of_split (u := []) (v := []) (a := x) (b := a)
        rfl hxa (by simp) (by simp) (by simp) (by simp)
    | _ :: _ :: _ => simp at hlen; omega
  · obtain ⟨u, v, x, y, hs_eq, hxy, hxu, hxv, hyu, hyv⟩ := hs.exists_split (by omega)
    have hxa : x ≠ a := fun h => ha (by rw [hs_eq, h]; simp)
    have hya : y ≠ a := fun h => ha (by rw [hs_eq, h]; simp)
    refine isDoubleConflictFree_of_split (u := u) (v := v ++ [a]) (a := x) (b := y)
      ?_ hxy hxu ?_ hyu ?_
    · simp [hs_eq, List.append_assoc]
    · simp [hxv, hxa]
    · simp [hyv, hya]

private theorem isDoubleConflictFree_cons {α : Type*} [DecidableEq α]
    {t : List α} {b : α} (ht : IsDoubleConflictFree t) (hne : t ≠ []) (hb : b ∉ t) :
    IsDoubleConflictFree (b :: t) := by
  have hrev : IsDoubleConflictFree (t.reverse ++ [b]) :=
    isDoubleConflictFree_append_singleton ht.reverse (by simpa using hne) (by simpa using hb)
  simpa [List.reverse_cons] using hrev.reverse

private theorem isDoubleConflictFreeOnIntervals_sandwich {α : Type*} [DecidableEq α]
    {p : List α} {a b : α} (hp : IsDoubleConflictFreeOnIntervals p)
    (hab : a ≠ b) (ha : a ∉ p) (hb : b ∉ p) :
    IsDoubleConflictFreeOnIntervals (p ++ [a, b] ++ p) := by
  intro u hu
  by_cases hshort : u.length < 2
  · exact Or.inl hshort
  · rcases hu with ⟨l₁, l₂, hEq⟩
    have htot_len : l₁.length + u.length + l₂.length = p.length + 2 + p.length := by
      have := congrArg List.length hEq
      simp at this
      omega
    have hlen_lhs : (l₁ ++ u ++ l₂).length = p.length + 2 + p.length := by
      rw [hEq]
      simp
      omega
    by_cases h1 : l₁.length + u.length ≤ p.length
    · have htake := congrArg (List.take p.length) hEq
      have hR : (p ++ [a, b] ++ p).take p.length = p := by
        rw [List.append_assoc, List.take_left]
      have hL : (l₁ ++ u ++ l₂).take p.length =
          l₁ ++ u ++ l₂.take (p.length - (l₁.length + u.length)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
        simp
      rw [hL, hR] at htake
      exact hp u ⟨l₁, l₂.take (p.length - (l₁.length + u.length)), htake⟩
    · by_cases h2 : p.length + 2 ≤ l₁.length
      · have hdrop := congrArg (List.drop (p.length + 2)) hEq
        have hR : (p ++ [a, b] ++ p).drop (p.length + 2) = p := by
          have hlen : (p ++ [a, b]).length = p.length + 2 := by simp
          rw [← hlen, List.drop_left]
        have hL : (l₁ ++ u ++ l₂).drop (p.length + 2) =
            l₁.drop (p.length + 2) ++ u ++ l₂ := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
        rw [hL, hR] at hdrop
        exact hp u ⟨l₁.drop (p.length + 2), l₂, hdrop⟩
      · by_cases h3 : l₁.length ≤ p.length ∧ p.length + 2 ≤ l₁.length + u.length
        · rcases h3 with ⟨hl₁, hlu⟩
          let k := p.length - l₁.length
          have hk : k + 2 ≤ u.length := by omega
          have hget_a : u[k]'(by omega) = a := by
            have hL : (l₁ ++ u ++ l₂)[p.length]'(by omega) = u[k]'(by omega) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hl₁]
            have hR : (p ++ [a, b] ++ p)[p.length]'(by simp) = a := by
              simp
            rw [← hL, ← hR]
            simp [hEq]
          have hget_b : u[k + 1]'(by omega) = b := by
            have hL : (l₁ ++ u ++ l₂)[p.length + 1]'(by omega) = u[k + 1]'(by omega) := by
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by omega)]
              congr 1
              omega
            have hR : (p ++ [a, b] ++ p)[p.length + 1]'(by simp) = b := by
              simp
            rw [← hL, ← hR]
            simp [hEq]
          have hu_split : u = u.take k ++ [a, b] ++ u.drop (k + 2) := by
            simpa [hget_a, hget_b] using list_split_pair u k hk
          have hca_tot : (p ++ [a, b] ++ p).count a = 1 := by
            rw [List.count_append, List.count_append, List.count_eq_zero.mpr ha]
            simp [hab]
          have hcb_tot : (p ++ [a, b] ++ p).count b = 1 := by
            rw [List.count_append, List.count_append, List.count_eq_zero.mpr hb]
            simp [hab]
          have hca_u : u.count a = 1 := by
            have hge : 1 ≤ u.count a := by
              rw [hu_split, List.count_append, List.count_append]
              simp [hab]
              omega
            have hle : u.count a ≤ (p ++ [a, b] ++ p).count a := by
              rw [← hEq, List.count_append, List.count_append]
              omega
            omega
          have hcb_u : u.count b = 1 := by
            have hge : 1 ≤ u.count b := by
              rw [hu_split, List.count_append, List.count_append]
              simp [hab]
              omega
            have hle : u.count b ≤ (p ++ [a, b] ++ p).count b := by
              rw [← hEq, List.count_append, List.count_append]
              omega
            omega
          exact Or.inr ⟨u.take k, u.drop (k + 2), a, b, hu_split, hca_u, hcb_u⟩
        · by_cases h4 : l₁.length ≤ p.length
          · have hlu : l₁.length + u.length = p.length + 1 := by omega
            have hget_a : u[u.length - 1]'(by omega) = a := by
              have hL : (l₁ ++ u ++ l₂)[p.length]'(by omega) = u[u.length - 1]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right h4]
                congr 1
                omega
              have hR : (p ++ [a, b] ++ p)[p.length]'(by simp) = a := by
                simp
              rw [← hL, ← hR]
              simp [hEq]
            have hs_split : u = u.take (u.length - 1) ++ [a] := by
              conv_lhs => rw [← List.take_append_drop (u.length - 1) u]
              rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega), hget_a]
            have hs_inf : u.take (u.length - 1) <:+: p := by
              have htake := congrArg (List.take p.length) hEq
              have hR : (p ++ [a, b] ++ p).take p.length = p := by
                rw [List.append_assoc, List.take_left]
              have hL : (l₁ ++ u ++ l₂).take p.length = l₁ ++ u.take (u.length - 1) := by
                rw [List.append_assoc, List.take_append, List.take_of_length_le h4,
                  List.take_append_of_le_length (by omega)]
                congr 2
                omega
              rw [hL, hR] at htake
              exact ⟨l₁, [], by simpa using htake⟩
            have hs_ne : u.take (u.length - 1) ≠ [] := by
              intro h
              have := congrArg List.length h
              simp at this
              omega
            have ha_not : a ∉ u.take (u.length - 1) := fun h => ha (hs_inf.subset h)
            rw [hs_split]
            exact isDoubleConflictFree_append_singleton (hp _ hs_inf) hs_ne ha_not
          · have : l₁.length = p.length + 1 := by omega
            have hget_b : u[0]'(by omega) = b := by
              have hL : (l₁ ++ u ++ l₂)[p.length + 1]'(by omega) = u[0]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by omega)]
                congr 1
                omega
              have hR : (p ++ [a, b] ++ p)[p.length + 1]'(by simp) = b := by
                simp
              rw [← hL, ← hR]
              simp [hEq]
            have ht_split : u = b :: u.drop 1 := by
              have h0 := List.drop_eq_getElem_cons (i := 0) (l := u) (by omega)
              simpa [hget_b] using h0
            have ht_inf : u.drop 1 <:+: p := by
              have hdrop := congrArg (List.drop (p.length + 2)) hEq
              have hR : (p ++ [a, b] ++ p).drop (p.length + 2) = p := by
                have hlen : (p ++ [a, b]).length = p.length + 2 := by simp
                rw [← hlen, List.drop_left]
              have hL : (l₁ ++ u ++ l₂).drop (p.length + 2) = u.drop 1 ++ l₂ := by
                rw [List.append_assoc, List.drop_append,
                  List.drop_eq_nil_of_le (by omega), List.nil_append,
                  List.drop_append_of_le_length (by omega)]
                congr 2
                omega
              rw [hL, hR] at hdrop
              exact ⟨[], l₂, by simpa using hdrop⟩
            have ht_ne : u.drop 1 ≠ [] := by
              intro h
              have := congrArg List.length h
              simp at this
              omega
            have hb_not : b ∉ u.drop 1 := fun h => hb (ht_inf.subset h)
            rw [ht_split]
            exact isDoubleConflictFree_cons (hp _ ht_inf) ht_ne hb_not

/-- Recursive helper defining the explicit double-conflict-free word over `Fin (2 * k + 1)`
of length `3 * 2 ^ k - 2`. -/
def doubleConflictFreeWordAux : (k : ℕ) → List (Fin (2 * k + 1))
  | 0 => [0]
  | k + 1 =>
    let prev := (doubleConflictFreeWordAux k).map (Fin.castLE (by omega))
    prev ++ [⟨2 * k + 1, by omega⟩, ⟨2 * k + 2, by omega⟩] ++ prev

theorem doubleConflictFreeWordAux_zero : doubleConflictFreeWordAux 0 = [0] := by
  rfl

theorem doubleConflictFreeWordAux_succ (k : ℕ) :
    doubleConflictFreeWordAux (k + 1) =
      (doubleConflictFreeWordAux k).map (Fin.castLE (by omega)) ++
        [⟨2 * k + 1, by omega⟩, ⟨2 * k + 2, by omega⟩] ++
        (doubleConflictFreeWordAux k).map (Fin.castLE (by omega)) := by
  rfl

private theorem length_doubleConflictFreeWordAux (k : ℕ) :
    (doubleConflictFreeWordAux k).length = 3 * 2 ^ k - 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp [doubleConflictFreeWordAux, ih, Nat.pow_succ]
    omega

private theorem doubleConflictFreeWordAux_isDoubleConflictFreeOnIntervals (k : ℕ) :
    IsDoubleConflictFreeOnIntervals (doubleConflictFreeWordAux k) := by
  induction k with
  | zero =>
    intro u hu
    left
    have hlen : u.length ≤ 1 := hu.length_le
    omega
  | succ k ih =>
    rw [doubleConflictFreeWordAux_succ]
    have hinj : Function.Injective (Fin.castLE (by omega : 2 * k + 1 ≤ 2 * (k + 1) + 1)) :=
      Fin.castLE_injective _
    apply isDoubleConflictFreeOnIntervals_sandwich
    · exact (isDoubleConflictFreeOnIntervals_map_iff hinj _).mpr ih
    · intro h
      have := congrArg Fin.val h
      simp at this
    · intro hmem
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
      have hval := congrArg Fin.val hx
      simp at hval
      omega
    · intro hmem
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
      have hval := congrArg Fin.val hx
      simp at hval
      omega

/-- The explicit double-conflict-free word over `Fin (2 * s - 1)` of length `3 * 2 ^ (s - 1) - 2`
for `1 ≤ s`. -/
def doubleConflictFreeWord (s : ℕ) (hs : 1 ≤ s) : List (Fin (2 * s - 1)) :=
  (doubleConflictFreeWordAux (s - 1)).map (Fin.cast (by omega))

/-- The explicit double-conflict-free word over `Fin (2 * s - 1)` has length
`3 * 2 ^ (s - 1) - 2`. -/
theorem length_doubleConflictFreeWord (s : ℕ) (hs : 1 ≤ s) :
    (doubleConflictFreeWord s hs).length = 3 * 2 ^ (s - 1) - 2 := by
  simp [doubleConflictFreeWord, length_doubleConflictFreeWordAux]

/-- The explicit word `doubleConflictFreeWord s hs` is double conflict-free on intervals. -/
theorem lemma_16_doubleConflictFreeWord (s : ℕ) (hs : 1 ≤ s) :
    IsDoubleConflictFreeOnIntervals (doubleConflictFreeWord s hs) := by
  unfold doubleConflictFreeWord
  have hinj : Function.Injective (Fin.cast (by omega : 2 * (s - 1) + 1 = 2 * s - 1)) :=
    fun x y h => Fin.ext (by simpa using congrArg Fin.val h)
  exact (isDoubleConflictFreeOnIntervals_map_iff hinj _).mpr
    (doubleConflictFreeWordAux_isDoubleConflictFreeOnIntervals (s - 1))

/-- For every `1 ≤ s`, there exists a word of length `3 * 2 ^ (s - 1) - 2` over `Fin (2 * s - 1)`
that is double conflict-free on intervals. -/
theorem lemma_16 (s : ℕ) (hs : 1 ≤ s) :
    ∃ w : List (Fin (2 * s - 1)),
      w.length = 3 * 2 ^ (s - 1) - 2 ∧ IsDoubleConflictFreeOnIntervals w :=
  ⟨doubleConflictFreeWord s hs, length_doubleConflictFreeWord s hs,
    lemma_16_doubleConflictFreeWord s hs⟩

private theorem card_subtype_ne_and_ne {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    Fintype.card { x : α // x ≠ a ∧ x ≠ b } = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun x : α => x ≠ a ∧ x ≠ b) =
      Finset.univ \ ({a, b} : Finset α) := by
    ext x
    simp
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]

private theorem not_isDoubleConflictFreeOnIntervals_of_card_le.{u} :
    ∀ (k : ℕ) {α : Type u} [Fintype α] [DecidableEq α] (w : List α),
      Fintype.card α ≤ 2 * k + 1 → 3 * 2 ^ k - 1 ≤ w.length →
        ¬ IsDoubleConflictFreeOnIntervals w
  | 0, α, _, _, w, hcard, hlen, hw => by
    have hlen2 : 2 ≤ w.length := by simpa using hlen
    obtain ⟨_, _, a, b, _, hab, _⟩ := hw.isDoubleConflictFree.exists_split hlen2
    have h2 : 2 ≤ Fintype.card α := by
      simpa [Finset.card_pair hab] using Finset.card_le_univ ({a, b} : Finset α)
    omega
  | k + 1, α, _, _, w, hcard, hlen, hw => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlen2 : 2 ≤ w.length := by
      rw [Nat.pow_succ] at hlen
      omega
    obtain ⟨u, v, a, b, hw_eq, hab, hau, hav, hbu, hbv⟩ :=
      hw.isDoubleConflictFree.exists_split hlen2
    have hlen_uv : u.length + v.length + 2 = w.length := by
      have := congrArg List.length hw_eq
      simp at this
      omega
    have hsplit_len : 3 * 2 ^ k - 1 ≤ u.length ∨ 3 * 2 ^ k - 1 ≤ v.length := by
      rw [Nat.pow_succ] at hlen
      omega
    have hcard' : Fintype.card { x : α // x ≠ a ∧ x ≠ b } ≤ 2 * k + 1 := by
      rw [card_subtype_ne_and_ne hab]
      omega
    rcases hsplit_len with hu_len | hv_len
    · let u' : List { x : α // x ≠ a ∧ x ≠ b } :=
        u.attach.map fun x => ⟨x.1, ⟨fun hx => hau (hx ▸ x.2), fun hx => hbu (hx ▸ x.2)⟩⟩
      have hu'_map : u'.map Subtype.val = u := by
        simp [u', List.map_map, Function.comp_def]
      have hu'_len : 3 * 2 ^ k - 1 ≤ u'.length := by
        simpa [u'] using hu_len
      have hu'_dcf : IsDoubleConflictFreeOnIntervals u' := by
        have hu_inf : u <:+: w := ⟨[], [a, b] ++ v, by simp [hw_eq, List.append_assoc]⟩
        have hu_dcf : IsDoubleConflictFreeOnIntervals (u'.map Subtype.val) := by
          rw [hu'_map]
          exact hw.of_infix hu_inf
        exact (isDoubleConflictFreeOnIntervals_map_iff Subtype.val_injective u').mp hu_dcf
      exact not_isDoubleConflictFreeOnIntervals_of_card_le k u' hcard' hu'_len hu'_dcf
    · let v' : List { x : α // x ≠ a ∧ x ≠ b } :=
        v.attach.map fun x => ⟨x.1, ⟨fun hx => hav (hx ▸ x.2), fun hx => hbv (hx ▸ x.2)⟩⟩
      have hv'_map : v'.map Subtype.val = v := by
        simp [v', List.map_map, Function.comp_def]
      have hv'_len : 3 * 2 ^ k - 1 ≤ v'.length := by
        simpa [v'] using hv_len
      have hv'_dcf : IsDoubleConflictFreeOnIntervals v' := by
        have hv_inf : v <:+: w := ⟨u ++ [a, b], [], by simp [hw_eq]⟩
        have hv_dcf : IsDoubleConflictFreeOnIntervals (v'.map Subtype.val) := by
          rw [hv'_map]
          exact hw.of_infix hv_inf
        exact (isDoubleConflictFreeOnIntervals_map_iff Subtype.val_injective v').mp hv_dcf
      exact not_isDoubleConflictFreeOnIntervals_of_card_le k v' hcard' hv'_len hv'_dcf

/-- No word of length at least `3 * 2 ^ (s - 1) - 1` over `Fin (2 * s - 1)` is double
conflict-free on intervals. -/
theorem remark_17_not_isDoubleConflictFreeOnIntervals (s : ℕ) (hs : 1 ≤ s)
    (w : List (Fin (2 * s - 1))) (hw : 3 * 2 ^ (s - 1) - 1 ≤ w.length) :
    ¬ IsDoubleConflictFreeOnIntervals w :=
  not_isDoubleConflictFreeOnIntervals_of_card_le (s - 1) w (by simp; omega) hw

end Lemma16AndRemark17

end Papers.lipics_ccc_2026_21
