module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15814.CriticalRotation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Pairwise Greedy Merge Invariants (`arXiv:2601.15814`)

Shared structural and overlap-preservation invariants for merging a maximum-overlap pair `(x, y)`
into `⟨x, y⟩ = mergePair x y`, used in both `MGREEDY-RC` (Algorithm 1, Lemma 1) and `GREEDY-RC`
(Algorithm 2, Lemma 2) of Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation Ratios for
the Shortest Common Superstring Problem with Reverse Complements"* (`arXiv:2601.15814`,
`main.tex` lines 226–299).

## Main definitions

* `mgreedyPairs`: candidate pair set `P` in `MGREEDY-RC` (`main.tex` line 235).
* `greedyPairs`: candidate pair set `P` in `GREEDY-RC` (`main.tex` line 260).

## Main results

* `isValidInstance_sdiff_rcClass`, `isValidInstance_merge`: validity, cardinality, `rcSet`, and
  `totalLen` preservation under closing a self-loop or merging a pair `(x, y)`.
* `ov_mergePair_left`, `ov_mergePair_right`, `ov_mergePair_self`: overlap preservation for merged
  strings `⟨x, y⟩`.
* `mergeList_expand_mergePair`: expanding `⟨x, y⟩` back to `x, y` inside `mergeList` preserves the
  exact merged string.
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-! ### Basic list and `mergePair` helpers -/

/-- `mergePair x y = pref x y ++ y`. -/
theorem mergePair_eq_pref_append (x y : List α) : mergePair x y = pref x y ++ y := by
  calc mergePair x y
      = x ++ suff x y := mergePair_eq_append_suff x y
    _ = (pref x y ++ ovStr x y) ++ suff x y := by rw [pref_append_ovStr]
    _ = pref x y ++ (ovStr x y ++ suff x y) := by rw [List.append_assoc]
    _ = pref x y ++ y := by rw [ovStr_append_suff]

/-- `x.drop (|x| - ov x y) = y.take (ov x y)`. -/
theorem drop_eq_take_ov (x y : List α) : x.drop (x.length - ov x y) = y.take (ov x y) :=
  (drop_eq_ovStr x y).trans (ovStr_eq_take x y)

omit [DecidableEq α] in
theorem list_split_at {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 := List.take_append_drop i l
  rw [← List.cons_getElem_drop_succ (h := hi)] at h1
  exact h1.symm

omit [DecidableEq α] in
theorem list_set_eq_split {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) (x : β) :
    l.set i x = l.take i ++ x :: l.drop (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    by_cases hlt : k < i
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · by_cases heq : k = i
      · subst heq
        rw [List.getElem_set_self, List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left (le_of_lt hi)]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega)]
        have hsub : k - (l.take i).length = (k - i - 1) + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
        congr 1; omega

/-! ### Candidate pair sets for `MGREEDY-RC` and `GREEDY-RC` -/

/-- Candidate pair set `P` in `MGREEDY-RC` (`main.tex` line 235):
`{(x, y) ∈ (S ∪ S̄^R)² | x = y ∨ (x ≠ y ∧ x̄^R ≠ y)}`. -/
def mgreedyPairs (comp : α → α) (S : Finset (List α)) : Finset (List α × List α) :=
  (rcSet comp S ×ˢ rcSet comp S).filter (fun p ↦ p.1 = p.2 ∨ (p.1 ≠ p.2 ∧ rc comp p.1 ≠ p.2))

theorem mem_mgreedyPairs_iff {comp : α → α} {S : Finset (List α)} {p : List α × List α} :
    p ∈ mgreedyPairs comp S ↔
      p.1 ∈ rcSet comp S ∧ p.2 ∈ rcSet comp S ∧
        (p.1 = p.2 ∨ (p.1 ≠ p.2 ∧ rc comp p.1 ≠ p.2)) := by
  simp [mgreedyPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Candidate pair set `P` in `GREEDY-RC` (`main.tex` line 260):
`{(x, y) ∈ (S ∪ S̄^R)² | x ≠ y ∧ x̄^R ≠ y}`. -/
def greedyPairs (comp : α → α) (S : Finset (List α)) : Finset (List α × List α) :=
  (rcSet comp S ×ˢ rcSet comp S).filter (fun p ↦ p.1 ≠ p.2 ∧ rc comp p.1 ≠ p.2)

theorem mem_greedyPairs_iff {comp : α → α} {S : Finset (List α)} {p : List α × List α} :
    p ∈ greedyPairs comp S ↔
      p.1 ∈ rcSet comp S ∧ p.2 ∈ rcSet comp S ∧ p.1 ≠ p.2 ∧ rc comp p.1 ≠ p.2 := by
  simp [greedyPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-! ### Orientation-class deletion and greedy merge validity -/

/-- Removing an orientation class `{x, x̄^R}` from a valid instance `S` deletes a unique element
`sx ∈ S` of the same length as `x`. -/
theorem exists_unique_of_mem_rcSet {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S) {x : List α} (hx : x ∈ rcSet comp S) :
    ∃ sx ∈ S, sx ∈ rcClass comp x ∧ sx.length = x.length ∧
      S \ rcClass comp x = S.erase sx := by
  rw [mem_rcSet_iff] at hx
  rcases hx with hxS | ⟨s, hsS, hrc⟩
  · refine ⟨x, hxS, mem_rcClass_iff.mpr (Or.inl rfl), rfl, ?_⟩
    ext u
    simp only [Finset.mem_sdiff, mem_rcClass_iff, Finset.mem_erase]
    constructor
    · rintro ⟨huS, hnot⟩
      exact ⟨fun heq ↦ hnot (Or.inl heq), huS⟩
    · rintro ⟨hne, huS⟩
      refine ⟨huS, ?_⟩
      rintro (rfl | rfl)
      · exact hne rfl
      · exact hne (hS.rcDisjoint x hxS huS).symm
  · refine ⟨s, hsS, mem_rcClass_iff.mpr (Or.inr (by rw [← hrc, rc_rc hcomp])),
      by rw [← hrc, rc_length], ?_⟩
    ext u
    simp only [Finset.mem_sdiff, mem_rcClass_iff, Finset.mem_erase]
    constructor
    · rintro ⟨huS, hnot⟩
      exact ⟨fun heq ↦ hnot (Or.inr (by rw [heq, ← hrc, rc_rc hcomp])), huS⟩
    · rintro ⟨hne, huS⟩
      refine ⟨huS, ?_⟩
      rintro (rfl | rfl)
      · have hsr : rc comp s ∈ S := hrc ▸ huS
        exact hne (by rw [← hrc, ← hS.rcDisjoint s hsS hsr])
      · exact hne (by rw [← hrc, rc_rc hcomp])

/-- `rcSet` after removing an orientation class `{x, x̄^R}` from `S`. -/
theorem rcSet_sdiff_rcClass {comp : α → α} (hcomp : Function.Involutive comp)
    (S : Finset (List α)) (x : List α) :
    rcSet comp (S \ rcClass comp x) = rcSet comp S \ rcClass comp x := by
  ext u
  simp only [mem_rcSet_iff, Finset.mem_sdiff, mem_rcClass_iff]
  constructor
  · rintro (⟨huS, hnot⟩ | ⟨s, ⟨hsS, hnot⟩, rfl⟩)
    · exact ⟨Or.inl huS, hnot⟩
    · refine ⟨Or.inr ⟨s, hsS, rfl⟩, ?_⟩
      rintro (h1 | h2)
      · exact hnot (Or.inr (by rw [← h1, rc_rc hcomp]))
      · exact hnot (Or.inl (rc_injective hcomp h2))
  · rintro ⟨hu | ⟨s, hsS, rfl⟩, hnot⟩
    · exact Or.inl ⟨hu, hnot⟩
    · refine Or.inr ⟨s, ⟨hsS, ?_⟩, rfl⟩
      rintro (rfl | rfl)
      · exact hnot (Or.inr rfl)
      · exact hnot (Or.inl (rc_rc hcomp x))

/-- Removing `{x, x̄^R}` preserves `IsValidInstance`, decreases cardinality by 1, and decreases
`totalLen` by `|x|`. -/
theorem isValidInstance_sdiff_rcClass {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S) {x : List α} (hx : x ∈ rcSet comp S) :
    IsValidInstance comp (S \ rcClass comp x) ∧
    (S \ rcClass comp x).card + 1 = S.card ∧
    totalLen (S \ rcClass comp x) + x.length = totalLen S := by
  obtain ⟨sx, hsxS, _, hsx_len, hrm⟩ := exists_unique_of_mem_rcSet hcomp hS hx
  refine ⟨⟨fun s hs ↦ hS.nonempty_mem s (Finset.mem_sdiff.mp hs).1, ?_,
    fun s hs hrc ↦ hS.rcDisjoint s (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp hrc).1⟩, ?_, ?_⟩
  · rw [rcSet_sdiff_rcClass hcomp S x, isSubstringFree_iff]
    intro a ha b hb hab
    exact hS.eq_of_infix (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
  · rw [hrm]
    exact Finset.card_erase_add_one hsxS
  · rw [totalLen_eq, totalLen_eq, hrm, ← hsx_len]
    exact Finset.sum_erase_add S List.length hsxS

/-- Merging two strings from distinct orientation classes never yields a self-reverse-complement
string. -/
theorem mergePair_ne_rc {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S)
    (hrc_ne : rc comp x ≠ y) :
    mergePair x y ≠ rc comp (mergePair x y) := by
  intro heq
  have hx_pref : x <+: mergePair x y := left_isPrefix_mergePair x y
  have hy_pref : rc comp y <+: mergePair x y := by
    rw [heq, rc_mergePair hcomp]
    exact left_isPrefix_mergePair (rc comp y) (rc comp x)
  have hrcy_mem : rc comp y ∈ rcSet comp S := (rc_mem_rcSet_iff hcomp).mpr hy
  have hcmp : x <+: rc comp y ∨ rc comp y <+: x := by
    obtain ⟨u, hu⟩ := hx_pref
    obtain ⟨v, hv⟩ := hy_pref
    by_cases hlen : x.length ≤ (rc comp y).length
    · left
      refine ⟨(rc comp y).drop x.length, ?_⟩
      have ht := congrArg (List.take x.length) (hu.trans hv.symm)
      rw [List.take_left, List.take_append_of_le_length hlen] at ht
      conv_rhs => rw [← List.take_append_drop x.length (rc comp y), ← ht]
    · right
      push Not at hlen
      refine ⟨x.drop (rc comp y).length, ?_⟩
      have ht := congrArg (List.take (rc comp y).length) (hv.trans hu.symm)
      rw [List.take_left, List.take_append_of_le_length (le_of_lt hlen)] at ht
      conv_rhs => rw [← List.take_append_drop (rc comp y).length x, ← ht]
  have hxeq : x = rc comp y := by
    rcases hcmp with h | h
    · exact hS.eq_of_infix hx hrcy_mem h.isInfix
    · exact (hS.eq_of_infix hrcy_mem hx h.isInfix).symm
  exact hrc_ne (by rw [hxeq, rc_rc hcomp])

/-- No remaining string `w ∉ {x, x̄^R, y, ȳ^R}` can be a substring of `mergePair x y` when `(x, y)`
maximizes `ov x ·` against remaining strings. -/
theorem not_infix_mergePair {comp : α → α} {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y w : List α} (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S) (hw : w ∈ rcSet comp S)
    (hwx : w ∉ rcClass comp x) (hwy : w ∉ rcClass comp y)
    (hmax : ov x w ≤ ov x y) :
    ¬ w <:+: mergePair x y := by
  intro hinf
  have hne_wx : w ≠ x := fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inl h))
  have hne_wy : w ≠ y := fun h ↦ hwy (mem_rcClass_iff.mpr (Or.inl h))
  obtain ⟨pos, hpos⟩ := occursAt_iff_infix.mp hinf
  have hle := hpos.le_length
  have heq := hpos.take_drop_eq
  have hmlen : (mergePair x y).length = dist x y + y.length := by
    rw [mergePair_eq_pref_append, List.length_append, pref_length]
  have hx_pref : (mergePair x y).take x.length = x := by
    rw [mergePair_eq_append_suff, List.take_left]
  have hy_drop : (mergePair x y).drop (dist x y) = y := by
    rw [mergePair_eq_pref_append, ← pref_length x y, List.drop_left]
  by_cases h1 : pos + w.length ≤ x.length
  · have hwx_inf : w <:+: x := by
      rw [occursAt_iff_infix]
      refine ⟨pos, ⟨h1, ?_⟩⟩
      rw [← hx_pref, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      exact heq
    exact hne_wx (hS.eq_of_infix hw hx hwx_inf)
  · push Not at h1
    by_cases h2 : dist x y ≤ pos
    · have hwy_inf : w <:+: y := by
        rw [occursAt_iff_infix]
        refine ⟨pos - dist x y, ⟨by omega, ?_⟩⟩
        have hd : y.drop (pos - dist x y) = (mergePair x y).drop pos := by
          have h := congrArg (List.drop (pos - dist x y)) hy_drop
          rw [List.drop_drop, Nat.add_sub_of_le h2] at h
          exact h.symm
        rw [hd]
        exact heq
      exact hne_wy (hS.eq_of_infix hw hy hwy_inf)
    · push Not at h2
      by_cases h0 : pos = 0
      · subst h0
        have hxw_inf : x <:+: w := by
          have hpref : x <+: w := by
            refine ⟨w.drop x.length, ?_⟩
            have ht : w.take x.length = x := by
              rw [← heq, List.drop_zero, List.take_take, Nat.min_eq_left (by omega), hx_pref]
            conv_rhs => rw [← List.take_append_drop x.length w, ht]
          exact hpref.isInfix
        exact hne_wx (hS.eq_of_infix hx hw hxw_inf).symm
      · set k := x.length - pos
        have hdo := dist_add_ov x y
        have hk_lt_x : k < x.length := by omega
        have hk_lt_w : k < w.length := by omega
        have hmatch : x.drop (x.length - k) = w.take k := by
          have hsub : x.length - k = pos := by omega
          rw [hsub]
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.length_drop, List.length_take] at hi1 hi2
            have hi_x : pos + i < x.length := by omega
            have hi_w : i < w.length := by omega
            have hleft : (x.drop pos)[i] = (mergePair x y)[pos + i]'(by omega) := by
              rw [List.getElem_drop]
              have hpx := congrArg (fun l ↦ l[pos + i]?) hx_pref
              rw [List.getElem?_take_of_lt hi_x, List.getElem?_eq_getElem hi_x,
                List.getElem?_eq_getElem (by omega)] at hpx
              exact Option.some.inj hpx.symm
            have hright : (w.take k)[i] = (mergePair x y)[pos + i]'(by omega) := by
              rw [List.getElem_take]
              have hpw := congrArg (fun l ↦ l[i]?) heq
              rw [List.getElem?_take_of_lt hi_w, List.getElem?_drop,
                List.getElem?_eq_getElem hi_w, List.getElem?_eq_getElem (by omega)] at hpw
              exact Option.some.inj hpw.symm
            exact hleft.trans hright.symm
        have hov_ge := le_ov_of_drop_take hk_lt_x hk_lt_w hmatch
        omega

/-- Validity, cardinality, `rcSet`, and `totalLen` invariants after merging a maximizing pair
`(x, y)` (`x ≠ y`, `rc comp x ≠ y`) into `z = mergePair x y` (shared by `MGREEDY-RC` and
`GREEDY-RC`). -/
theorem isValidInstance_merge {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S)
    (hne : x ≠ y) (hrc_ne : rc comp x ≠ y)
    (hmax : ∀ w ∈ rcSet comp S, w ∉ rcClass comp x → w ∉ rcClass comp y →
      ov x w ≤ ov x y ∧ ov (rc comp y) w ≤ ov x y) :
    let S' := insert (mergePair x y) ((S \ rcClass comp x) \ rcClass comp y)
    IsValidInstance comp S' ∧
    S'.card + 1 = S.card ∧
    totalLen S' + ov x y = totalLen S ∧
    rcSet comp S' =
      (rcSet comp S \ (rcClass comp x ∪ rcClass comp y)) ∪ rcClass comp (mergePair x y) := by
  set z := mergePair x y
  set S₁ := S \ rcClass comp x
  set S₂ := S₁ \ rcClass comp y
  set S' := insert z S₂
  have h1 := isValidInstance_sdiff_rcClass hcomp hS hx
  have hy1 : y ∈ rcSet comp S₁ := by
    rw [rcSet_sdiff_rcClass hcomp S x, Finset.mem_sdiff, mem_rcClass_iff]
    refine ⟨hy, ?_⟩
    rintro (rfl | rfl)
    · exact hne rfl
    · exact hrc_ne rfl
  have h2 := isValidInstance_sdiff_rcClass hcomp h1.1 hy1
  have hrcS₂ : rcSet comp S₂ = rcSet comp S \ (rcClass comp x ∪ rcClass comp y) := by
    rw [rcSet_sdiff_rcClass hcomp S₁ y, rcSet_sdiff_rcClass hcomp S x]
    ext u; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hrcS' : rcSet comp S' =
      (rcSet comp S \ (rcClass comp x ∪ rcClass comp y)) ∪ rcClass comp z := by
    rw [← hrcS₂]
    ext u
    dsimp only [S']
    simp only [mem_rcSet_iff, Finset.mem_union, Finset.mem_insert, mem_rcClass_iff]
    constructor
    · rintro ((rfl | hu) | ⟨s, rfl | hs, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
    · rintro ((hu | ⟨s, hs, rfl⟩) | (rfl | rfl))
      · exact Or.inl (Or.inr hu)
      · exact Or.inr ⟨s, Or.inr hs, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨z, Or.inl rfl, rfl⟩
  have hz_ne : z ≠ [] := by
    intro h0
    have hp := left_isPrefix_mergePair x y
    rw [show mergePair x y = [] from h0] at hp
    exact hS.ne_nil_of_mem_rcSet hx (List.prefix_nil.mp hp)
  have hno_sub_z : ∀ w ∈ rcSet comp S₂, ¬ w <:+: z ∧ ¬ z <:+: w := by
    intro w hw
    rw [hrcS₂, Finset.mem_sdiff, Finset.mem_union] at hw
    push Not at hw
    refine ⟨not_infix_mergePair hS hx hy hw.1 hw.2.1 hw.2.2 (hmax w hw.1 hw.2.1 hw.2.2).1, ?_⟩
    intro hzw
    have hxw : x <:+: w := (left_isPrefix_mergePair x y).isInfix.trans hzw
    exact hw.2.1 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hx hw.1 hxw).symm))
  have hno_sub_rcz : ∀ w ∈ rcSet comp S₂, ¬ w <:+: rc comp z ∧ ¬ rc comp z <:+: w := by
    intro w hw
    rw [hrcS₂, Finset.mem_sdiff, Finset.mem_union] at hw
    push Not at hw
    have hrcy : rc comp y ∈ rcSet comp S := (rc_mem_rcSet_iff hcomp).mpr hy
    have hrcx : rc comp x ∈ rcSet comp S := (rc_mem_rcSet_iff hcomp).mpr hx
    have hwrx : w ∉ rcClass comp (rc comp x) := by rw [rcClass_rc hcomp]; exact hw.2.1
    have hwry : w ∉ rcClass comp (rc comp y) := by rw [rcClass_rc hcomp]; exact hw.2.2
    have hmax_rc : ov (rc comp y) w ≤ ov (rc comp y) (rc comp x) := by
      rw [ov_rc hcomp]; exact (hmax w hw.1 hw.2.1 hw.2.2).2
    refine ⟨?_, ?_⟩
    · rw [rc_mergePair hcomp]
      exact not_infix_mergePair hS hrcy hrcx hw.1 hwry hwrx hmax_rc
    · intro hrzw
      have hrcyw : rc comp y <:+: w := by
        have hp : rc comp y <+: rc comp z := by
          rw [rc_mergePair hcomp]; exact left_isPrefix_mergePair _ _
        exact hp.isInfix.trans hrzw
      exact hwry (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hrcy hw.1 hrcyw).symm))
  have hz_not_S₂ : z ∉ S₂ := fun hzS₂ ↦
    (hno_sub_z z (mem_rcSet_of_mem hzS₂)).1 List.infix_rfl
  have hz_ne_rc : z ≠ rc comp z := mergePair_ne_rc hcomp hS hx hy hrc_ne
  have hvalid : IsValidInstance comp S' := by
    refine ⟨fun s hs ↦ ?_, ?_, fun s hs hrc ↦ ?_⟩
    · rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs₂
      · exact hz_ne
      · exact h2.1.nonempty_mem s hs₂
    · rw [hrcS', ← hrcS₂, isSubstringFree_iff]
      intro a ha b hb hab
      rw [Finset.mem_union, mem_rcClass_iff] at ha hb
      rcases ha with ha₂ | (rfl | rfl) <;> rcases hb with hb₂ | (rfl | rfl)
      · exact h2.1.eq_of_infix ha₂ hb₂ hab
      · exact absurd hab (hno_sub_z a ha₂).1
      · exact absurd hab (hno_sub_rcz a ha₂).1
      · exact absurd hab (hno_sub_z b hb₂).2
      · rfl
      · exfalso
        have hlen : z.length = (rc comp z).length := (rc_length comp z).symm
        obtain ⟨u, v, huv⟩ := hab
        have hl := congrArg List.length huv
        simp only [List.length_append] at hl
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hu, hv, List.nil_append, List.append_nil] at huv
        exact hz_ne_rc huv
      · exact absurd hab (hno_sub_rcz b hb₂).2
      · exfalso
        have hlen : (rc comp z).length = z.length := rc_length comp z
        obtain ⟨u, v, huv⟩ := hab
        have hl := congrArg List.length huv
        simp only [List.length_append] at hl
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hu, hv, List.nil_append, List.append_nil] at huv
        exact hz_ne_rc huv.symm
      · rfl
    · rw [Finset.mem_insert] at hs hrc
      rcases hs with rfl | hs₂ <;> rcases hrc with hrcz | hrc₂
      · exact hrcz.symm
      · exact absurd List.infix_rfl (hno_sub_rcz (rc comp z) (mem_rcSet_of_mem hrc₂)).1
      · exfalso
        have hs_eq : s = rc comp z := by rw [← hrcz, rc_rc hcomp]
        exact (hno_sub_rcz s (mem_rcSet_of_mem hs₂)).1 (hs_eq ▸ List.infix_rfl)
      · exact h2.1.rcDisjoint s hs₂ hrc₂
  refine ⟨hvalid, ?_, ?_, hrcS'⟩
  · dsimp only [S']
    rw [Finset.card_insert_of_notMem hz_not_S₂]
    have h1c : S₁.card + 1 = S.card := h1.2.1
    have h2c : S₂.card + 1 = S₁.card := h2.2.1
    omega
  · dsimp only [S']
    rw [totalLen_eq, Finset.sum_insert hz_not_S₂, ← totalLen_eq]
    have hml : z.length + ov x y = x.length + y.length := mergePair_length_add_ov x y
    have h1l : totalLen S₁ + x.length = totalLen S := h1.2.2
    have h2l : totalLen S₂ + y.length = totalLen S₁ := h2.2.2
    omega

/-! ### Overlap preservation for merged strings -/

/-- Overlap preservation on the left: `ov (mergePair x y) w = ov y w` whenever `y` is not a
substring of `w`. -/
theorem ov_mergePair_left {x y w : List α} (hynot : ¬ y <:+: w) :
    ov (mergePair x y) w = ov y w := by
  have hge : ov y w ≤ ov (mergePair x y) w := by
    by_cases hw : w = []
    · subst hw; simp
    · by_cases hy : y = []
      · subst hy; simp
      · have hlt_y : ov y w < y.length := ov_lt_left hy
        have hlt_w : ov y w < w.length := ov_lt_right hw
        have hlt_z : ov y w < (mergePair x y).length := by
          have := (right_isSuffix_mergePair x y).length_le; omega
        refine le_ov_of_drop_take hlt_z hlt_w ?_
        rw [mergePair_eq_pref_append, List.length_append,
          show (pref x y).length + y.length - ov y w = (pref x y).length + (y.length - ov y w) by
            omega,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
        exact drop_eq_take_ov y w
  have hle : ov (mergePair x y) w ≤ ov y w := by
    by_cases hw : w = []
    · subst hw; simp
    · set k := ov (mergePair x y) w
      have hk_w : k < w.length := ov_lt_right hw
      have hmatch : (mergePair x y).drop ((mergePair x y).length - k) = w.take k :=
        drop_eq_take_ov (mergePair x y) w
      by_cases hky : k < y.length
      · refine le_ov_of_drop_take hky hk_w ?_
        rw [← hmatch]
        conv_rhs =>
          rw [mergePair_eq_pref_append, List.length_append,
            show (pref x y).length + y.length - k = (pref x y).length + (y.length - k) by omega,
            List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
      · push Not at hky
        exfalso
        apply hynot
        have hy_suf : y <:+ w.take k := by
          rw [← hmatch, mergePair_eq_pref_append]
          refine ⟨(pref x y).drop ((pref x y ++ y).length - k), ?_⟩
          rw [List.drop_append_of_le_length (by rw [List.length_append]; omega)]
        exact hy_suf.isInfix.trans (List.take_prefix k w).isInfix
  exact le_antisymm hle hge

/-- Overlap preservation on the right: `ov w (mergePair x y) = ov w x` whenever `x` is not a
substring of `w`. -/
theorem ov_mergePair_right {comp : α → α} (hcomp : Function.Involutive comp)
    {x y w : List α} (hxnot : ¬ x <:+: w) :
    ov w (mergePair x y) = ov w x := by
  have hrc : ¬ rc comp x <:+: rc comp w := fun h ↦ hxnot ((rc_isInfix_iff hcomp).mp h)
  rw [← ov_rc hcomp, rc_mergePair hcomp, ov_mergePair_left hrc, ov_rc hcomp]

/-- Self-overlap preservation in `MGREEDY-RC`: when `(x, y)` maximizes `ov` over `mgreedyPairs`,
`ov (mergePair x y) (mergePair x y) = ov y x`. -/
theorem ov_mergePair_self {comp : α → α} (hcomp : Function.Involutive comp)
    {x y : List α} (hx_ne : x ≠ []) (hy_ne : y ≠ [])
    (hx_not_y : ¬ x <:+: y) (hy_not_x : ¬ y <:+: x)
    (hmax_x : ov x x ≤ ov x y) (hmax_y : ov y y ≤ ov x y) :
    ov (mergePair x y) (mergePair x y) = ov y x := by
  set z := mergePair x y
  have hge : ov y x ≤ ov z z := by
    have hlt_y : ov y x < y.length := ov_lt_left hy_ne
    have hlt_x : ov y x < x.length := ov_lt_right hx_ne
    have hlt_z : ov y x < z.length := by
      have : x.length ≤ z.length := (left_isPrefix_mergePair x y).length_le
      omega
    refine le_ov_of_drop_take hlt_z hlt_z ?_
    have hdrop : z.drop (z.length - ov y x) = y.drop (y.length - ov y x) := by
      dsimp only [z]
      rw [mergePair_eq_pref_append, List.length_append,
        show (pref x y).length + y.length - ov y x = (pref x y).length + (y.length - ov y x) by
          omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
    have htake : z.take (ov y x) = x.take (ov y x) := by
      dsimp only [z]
      rw [mergePair_eq_append_suff, List.take_append_of_le_length (le_of_lt hlt_x)]
    rw [hdrop, htake]
    exact drop_eq_take_ov y x
  have hlt_x_bound : ∀ {u v : List α}, u ≠ [] → v ≠ [] → ¬ u <:+: v → ov u u ≤ ov u v →
      ov (mergePair u v) (mergePair u v) < u.length := by
    intro u v hu hv hunv hmax_u
    by_contra hge_u
    push Not at hge_u
    set k := ov (mergePair u v) (mergePair u v)
    have hzv_ne : mergePair u v ≠ [] := by
      intro h0
      have hp := left_isPrefix_mergePair u v
      rw [h0] at hp; exact hu (List.prefix_nil.mp hp)
    have hk_lt : k < (mergePair u v).length := ov_lt_left hzv_ne
    have hmatch : (mergePair u v).drop ((mergePair u v).length - k) = (mergePair u v).take k :=
      drop_eq_take_ov (mergePair u v) (mergePair u v)
    have hu_take : (mergePair u v).take u.length = u := by
      rw [mergePair_eq_append_suff, List.take_left]
    have hu_occ : ((mergePair u v).drop ((mergePair u v).length - k)).take u.length = u := by
      rw [hmatch, List.take_take, Nat.min_eq_left hge_u, hu_take]
    set pos := (mergePair u v).length - k
    have hpos_pos : 0 < pos := by omega
    have hmlen : (mergePair u v).length = dist u v + v.length := by
      rw [mergePair_eq_pref_append, List.length_append, pref_length]
    by_cases hp : dist u v ≤ pos
    · apply hunv
      rw [occursAt_iff_infix]
      refine ⟨pos - dist u v, ⟨by omega, ?_⟩⟩
      have hv_drop : (mergePair u v).drop (dist u v) = v := by
        rw [mergePair_eq_pref_append, ← pref_length u v, List.drop_left]
      have hd : v.drop (pos - dist u v) = (mergePair u v).drop pos := by
        have h := congrArg (List.drop (pos - dist u v)) hv_drop
        rw [List.drop_drop, Nat.add_sub_of_le hp] at h
        exact h.symm
      rw [hd]
      exact hu_occ
    · push Not at hp
      have hdo := dist_add_ov u v
      set m := u.length - pos
      have hm_lt : m < u.length := by omega
      have hmatch_u : u.drop (u.length - m) = u.take m := by
        have hsub : u.length - m = pos := by omega
        rw [hsub]
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.length_drop, List.length_take] at hi1 hi2
          have hi_u : pos + i < u.length := by omega
          have h1 : (u.drop pos)[i] = (mergePair u v)[pos + i]'(by omega) := by
            rw [List.getElem_drop]
            have hpu := congrArg (fun l ↦ l[pos + i]?) hu_take
            rw [List.getElem?_take_of_lt hi_u, List.getElem?_eq_getElem hi_u,
              List.getElem?_eq_getElem (by omega)] at hpu
            exact Option.some.inj hpu.symm
          have h2 : (u.take m)[i] = (mergePair u v)[pos + i]'(by omega) := by
            rw [List.getElem_take]
            have hpo := congrArg (fun l ↦ l[i]?) hu_occ
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hpo
            exact Option.some.inj hpo.symm
          exact h1.trans h2.symm
      have hov_ge := le_ov_of_drop_take hm_lt hm_lt hmatch_u
      omega
  have hk_lt_x : ov z z < x.length := hlt_x_bound hx_ne hy_ne hx_not_y hmax_x
  have hk_lt_y : ov z z < y.length := by
    have hrc_eq : ov z z = ov (mergePair (rc comp y) (rc comp x))
        (mergePair (rc comp y) (rc comp x)) := by
      rw [← rc_mergePair hcomp, ov_rc hcomp]
    rw [hrc_eq, ← rc_length comp y]
    refine hlt_x_bound ((rc_ne_nil_iff comp y).mpr hy_ne) ((rc_ne_nil_iff comp x).mpr hx_ne) ?_ ?_
    · intro h; exact hy_not_x ((rc_isInfix_iff hcomp).mp h)
    · rw [ov_rc hcomp, ov_rc hcomp]; exact hmax_y
  have hle : ov z z ≤ ov y x := by
    set k := ov z z
    refine le_ov_of_drop_take hk_lt_y hk_lt_x ?_
    have hmatch : z.drop (z.length - k) = z.take k := drop_eq_take_ov z z
    have hdrop : z.drop (z.length - k) = y.drop (y.length - k) := by
      dsimp only [z]
      rw [mergePair_eq_pref_append, List.length_append,
        show (pref x y).length + y.length - k = (pref x y).length + (y.length - k) by omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
    have htake : z.take k = x.take k := by
      dsimp only [z]
      rw [mergePair_eq_append_suff, List.take_append_of_le_length (le_of_lt hk_lt_x)]
    rw [← hdrop, ← htake]
    exact hmatch
  exact le_antisymm hle hge

/-- Expanding `mergePair x y` back into `x, y` inside `mergeList` preserves the exact string. -/
theorem mergeList_expand_mergePair {comp : α → α} (hcomp : Function.Involutive comp)
    {x y : List α} (pre post : List (List α))
    (hpre : ∀ w ∈ pre, ¬ x <:+: w) (hpost : ∀ w ∈ post, ¬ y <:+: w) :
    mergeList (pre ++ x :: y :: post) = mergeList (pre ++ mergePair x y :: post) := by
  induction pre with
  | nil =>
    cases post with
    | nil => simp [mergePair_eq_pref_append]
    | cons b bs =>
      simp only [List.nil_append, mergeList_cons_cons]
      have hnb : ¬ y <:+: b := hpost b List.mem_cons_self
      have hov : ov (mergePair x y) b = ov y b := ov_mergePair_left hnb
      have hpref : pref (mergePair x y) b = pref x y ++ pref y b := by
        have hlen : (pref (mergePair x y) b).length = (pref x y ++ pref y b).length := by
          rw [pref_length, List.length_append, pref_length, pref_length]
          have h1 := dist_add_ov (mergePair x y) b
          have h2 := dist_add_ov y b
          have h3 := dist_add_ov x y
          have h4 := mergePair_length_add_ov x y
          omega
        have h1 : pref (mergePair x y) b <+: mergePair x y :=
          ⟨ovStr (mergePair x y) b, pref_append_ovStr _ _⟩
        have h2 : pref x y ++ pref y b <+: mergePair x y := by
          rw [mergePair_eq_pref_append]
          exact ⟨ovStr y b, by rw [List.append_assoc, pref_append_ovStr]⟩
        obtain ⟨u, hu⟩ := h1
        obtain ⟨v, hv⟩ := h2
        have ht := congrArg (List.take (pref (mergePair x y) b).length) (hu.trans hv.symm)
        rw [List.take_left, hlen, List.take_left] at ht
        exact ht
      rw [hpref, List.append_assoc]
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, mergeList_cons_cons]
      have hna : ¬ x <:+: a := hpre a List.mem_cons_self
      have hov : ov a (mergePair x y) = ov a x := ov_mergePair_right hcomp hna
      have hpref : pref a (mergePair x y) = pref a x := by
        have hlen : (pref a (mergePair x y)).length = (pref a x).length := by
          rw [pref_length, pref_length]
          have h1 := dist_add_ov a (mergePair x y)
          have h2 := dist_add_ov a x
          omega
        have h1 : pref a (mergePair x y) <+: a :=
          ⟨ovStr a (mergePair x y), pref_append_ovStr _ _⟩
        have h2 : pref a x <+: a := ⟨ovStr a x, pref_append_ovStr _ _⟩
        obtain ⟨u, hu⟩ := h1
        obtain ⟨v, hv⟩ := h2
        have ht := congrArg (List.take (pref a (mergePair x y)).length) (hu.trans hv.symm)
        rw [List.take_left, hlen, List.take_left] at ht
        exact ht
      have hih := ih (fun _ h ↦ absurd h (List.not_mem_nil))
      simp only [List.nil_append] at hih
      rw [hpref, ← mergeList_cons_cons, hih]
    | cons a' as' =>
      have hih := ih (fun w hw ↦ hpre w (List.mem_cons_of_mem a hw))
      simp only [List.cons_append, mergeList_cons_cons] at hih ⊢
      rw [hih]

end

end Papers.arxiv_2601_15814
