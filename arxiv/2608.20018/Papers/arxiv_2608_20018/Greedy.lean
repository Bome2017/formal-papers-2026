/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Half-Compression (`thm:half-compression`) and Endpoint Inheritance (`lem:endpoint-inheritance`)

This module proves the two foundational properties of the greedy superstring algorithm cited in
Section 2 (`sec:preliminaries`) of `arXiv:2608.20018`:

- **Theorem 2.1 (`thm:half-compression`, Tarhio–Ukkonen 1988, Kulikov–New 2024)**:
  For every finite nonempty substring-free set `S` and every `g ∈ GREEDY(S)`,
  `‖S‖ - |g| ≥ (1 / 2) * (‖S‖ - OPT(S))`.
- **Lemma 2.2 (`lem:endpoint-inheritance`, Blum–Jiang–Li–Tromp–Yannakakis 1991)**:
  During any execution of `GREEDY` on a `k`-SCS instance `S` (`k ≥ 1`), any two distinct strings
  `x, y` currently present satisfy `x ⋢ y` and `ov(x, y) = ov(right(x), left(y)) ≤ k - 1`, where
  `left(x) = x.take k ∈ S` and `right(x) = x.drop (|x| - k) ∈ S`.

Both theorems are proved unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2608_20018.leftStr`, `Papers.arxiv_2608_20018.rightStr`:
  the length-`k` prefix and suffix (`left(x)` and `right(x)`) of a string `x`.

## Main results

- `Papers.arxiv_2608_20018.endpoint_inheritance`:
  Lemma 2.2 (`lem:endpoint-inheritance`).
- `Papers.arxiv_2608_20018.half_compression_nat`, `Papers.arxiv_2608_20018.half_compression`:
  Theorem 2.1 (`thm:half-compression`).
-/

public section

namespace Papers.arxiv_2608_20018

variable {α : Type*}

/-! ### Straddling and overlap preservation under merges -/

/-- If `r` is a substring of `p ⊙ q` but of neither `p` nor `q`, then `r` straddles the overlap
boundary: `ov(p, q) < ov(p, r)` and `ov(p, q) < ov(r, q)`. -/
theorem overlap_lt_of_isInfix_overlapMerge {p q r : List α}
    (hr : r <:+: overlapMerge p q) (hnp : ¬ r <:+: p) (hnq : ¬ r <:+: q) :
    overlap p q < overlap p r ∧ overlap p q < overlap r q := by
  set u := overlap p q
  have hu_p : u ≤ p.length := overlap_le_left p q
  have hu_q : u ≤ q.length := overlap_le_right p q
  rw [overlapMerge_eq_append_drop] at hr
  obtain ⟨a, b, hab⟩ := hr
  have hlen1 : a.length + r.length + b.length = p.length + (q.length - u) := by
    have := congrArg List.length hab
    simp only [List.length_append, List.length_drop] at this
    omega
  have h1 : p.length < a.length + r.length := by
    by_contra hle
    push Not at hle
    apply hnp
    refine ⟨a, p.drop (a.length + r.length), ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_drop]; omega
    · intro i hi1 hi2
      have hidx : i < (a ++ r ++ b).length := by simp only [List.length_append]; omega
      have hidx2 : i < (p ++ q.drop u).length := by
        simp only [List.length_append, List.length_drop]; omega
      have hget : (a ++ r ++ b)[i] = (p ++ q.drop u)[i] := by
        have hq := congrArg (fun l : List α ↦ l[i]?) hab
        rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx2] at hq
        exact Option.some.inj hq
      rw [List.getElem_append_left hi2] at hget
      by_cases ha : i < a.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left ha,
          ← hget, List.getElem_append_left (by simp; omega), List.getElem_append_left ha]
      · by_cases har : i < a.length + r.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
            ← hget, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        · rw [List.getElem_append_right (by simp only [List.length_append]; omega),
            List.getElem_drop]
          congr 1; simp only [List.length_append]; omega
  have hab2 : a ++ r ++ b = p.take (p.length - u) ++ q := by
    rw [hab, ← overlapMerge_eq_append_drop, overlapMerge_eq_take_append]
  have hlen2 : a.length + r.length + b.length = (p.length - u) + q.length := by
    have := congrArg List.length hab2
    simp only [List.length_append, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] at this
    omega
  have h2 : a.length < p.length - u := by
    by_contra hge
    push Not at hge
    apply hnq
    refine ⟨a.drop (p.length - u), b, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_drop]; omega
    · intro i hi1 hi2
      have hidx : (p.length - u) + i < (a ++ r ++ b).length := by
        simp only [List.length_append]; omega
      have hidx2 : (p.length - u) + i < (p.take (p.length - u) ++ q).length := by
        simp only [List.length_append, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]; omega
      have hget : (a ++ r ++ b)[(p.length - u) + i] =
          (p.take (p.length - u) ++ q)[(p.length - u) + i] := by
        have hq := congrArg (fun l : List α ↦ l[(p.length - u) + i]?) hab2
        rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx2] at hq
        exact Option.some.inj hq
      have hrhs : (p.take (p.length - u) ++ q)[(p.length - u) + i] = q[i] := by
        rw [List.getElem_append_right (by
          rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]; omega)]
        congr 1
        rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
        omega
      rw [← hrhs, ← hget]
      by_cases ha : i < a.length - (p.length - u)
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_drop,
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      · by_cases har : i < a.length - (p.length - u) + r.length
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simp only [List.length_drop]
          congr 1; omega
        · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_drop]
          congr 1; omega
  have hleft : u < overlap p r := by
    set l₁ := p.length - a.length
    have hl₁_gt : u < l₁ := by omega
    have hov : HasOverlap p r l₁ := by
      rw [hasOverlap_iff]
      refine ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_take]; omega
      · intro i hi1 hi2
        have hlt_l1 : i < l₁ := by simp only [List.length_drop] at hi1; omega
        simp only [List.getElem_drop, List.getElem_take]
        have hidx : a.length + i < (a ++ r ++ b).length := by simp only [List.length_append]; omega
        have hidx2 : a.length + i < (p ++ q.drop u).length := by
          simp only [List.length_append, List.length_drop]; omega
        have hget : (a ++ r ++ b)[a.length + i] = (p ++ q.drop u)[a.length + i] := by
          have hq := congrArg (fun l : List α ↦ l[a.length + i]?) hab
          rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx2] at hq
          exact Option.some.inj hq
        rw [List.getElem_append_left (by omega : a.length + i < p.length),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega)] at hget
        have hreq : r[i] = p[a.length + i]'(by omega) := by
          simpa [Nat.add_sub_cancel_left] using hget
        rw [hreq]
        congr 1; omega
    exact lt_of_lt_of_le hl₁_gt (le_overlap_of_hasOverlap hov)
  have hright : u < overlap r q := by
    set l₂ := a.length + r.length - (p.length - u)
    have hl₂_gt : u < l₂ := by omega
    have hov : HasOverlap r q l₂ := by
      rw [hasOverlap_iff]
      refine ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_take]; omega
      · intro i hi1 hi2
        have hlt_l2 : i < l₂ := by simp only [List.length_drop] at hi1; omega
        simp only [List.getElem_drop, List.getElem_take]
        have hidx : (p.length - u) + i < (a ++ r ++ b).length := by
          simp only [List.length_append]; omega
        have hidx2 : (p.length - u) + i < (p.take (p.length - u) ++ q).length := by
          simp only [List.length_append, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]; omega
        have hget : (a ++ r ++ b)[(p.length - u) + i] =
            (p.take (p.length - u) ++ q)[(p.length - u) + i] := by
          have hq := congrArg (fun l : List α ↦ l[(p.length - u) + i]?) hab2
          rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx2] at hq
          exact Option.some.inj hq
        have hrhs : (p.take (p.length - u) ++ q)[(p.length - u) + i] = q[i] := by
          rw [List.getElem_append_right (by
            rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]; omega)]
          congr 1
          rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
          omega
        have hlhs : (a ++ r ++ b)[(p.length - u) + i] =
            r[(p.length - u) + i - a.length]'(by omega) := by
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right (by omega)]
        rw [hlhs, hrhs] at hget
        rw [← hget]
        congr 1; omega
    exact lt_of_lt_of_le hl₂_gt (le_overlap_of_hasOverlap hov)
  exact ⟨hleft, hright⟩

/-- If `u <+: v` and `HasOverlap p u l`, then `HasOverlap p v l`. -/
theorem HasOverlap.of_isPrefix_right {p u v : List α} {l : ℕ}
    (h : HasOverlap p u l) (huv : u <+: v) : HasOverlap p v l := by
  rw [hasOverlap_iff] at h ⊢
  obtain ⟨t, rfl⟩ := huv
  refine ⟨h.1, h.2.1.trans (by simp), ?_⟩
  rw [List.take_append_of_le_length h.2.1, h.2.2]

/-- If `u <:+ v` and `HasOverlap u q l`, then `HasOverlap v q l`. -/
theorem HasOverlap.of_isSuffix_left {u v q : List α} {l : ℕ}
    (h : HasOverlap u q l) (huv : u <:+ v) : HasOverlap v q l := by
  rw [hasOverlap_iff] at h ⊢
  obtain ⟨t, rfl⟩ := huv
  refine ⟨h.1.trans (by simp), h.2.1, ?_⟩
  rw [List.length_append, List.drop_append]
  have h1 : t.length + u.length - l - t.length = u.length - l := by omega
  have h2 : t.drop (t.length + u.length - l) = [] :=
    List.drop_eq_nil_of_le (by omega)
  rw [h2, List.nil_append, h1, h.2.2]

/-- If `p ⋢ x`, then `ov(x, p ⊙ q) = ov(x, p)`. -/
theorem overlap_overlapMerge_right {x p q : List α} (hnp : ¬ p <:+: x) :
    overlap x (overlapMerge p q) = overlap x p := by
  set m := overlapMerge p q
  set w := overlap x m
  apply le_antisymm
  · apply le_overlap_of_hasOverlap
    have h := hasOverlap_overlap x m
    rw [hasOverlap_iff] at h ⊢
    have hw2 : x.drop (x.length - w) = m.take w := h.2.2
    have hlt : w ≤ p.length := by
      by_contra hgt
      push Not at hgt
      apply hnp
      have hpref : p <+: m.take w := by
        refine ⟨(q.drop (overlap p q)).take (w - p.length), ?_⟩
        rw [show m = p ++ q.drop (overlap p q) from overlapMerge_eq_append_drop p q,
          List.take_append, List.take_of_length_le hgt.le]
      rw [← hw2] at hpref
      exact hpref.isInfix.trans (List.drop_suffix _ x).isInfix
    refine ⟨h.1, hlt, ?_⟩
    rw [hw2, show m = p ++ q.drop (overlap p q) from overlapMerge_eq_append_drop p q,
      List.take_append_of_le_length hlt]
  · exact le_overlap_of_hasOverlap ((hasOverlap_overlap x p).of_isPrefix_right
      (isPrefix_overlapMerge p q))

/-- If `q ⋢ x`, then `ov(p ⊙ q, x) = ov(q, x)`. -/
theorem overlap_overlapMerge_left {x p q : List α} (hnq : ¬ q <:+: x) :
    overlap (overlapMerge p q) x = overlap q x := by
  set m := overlapMerge p q
  set w := overlap m x
  apply le_antisymm
  · apply le_overlap_of_hasOverlap
    have h := hasOverlap_overlap m x
    rw [hasOverlap_iff] at h ⊢
    have hw2 : m.drop (m.length - w) = x.take w := h.2.2
    have hm_eq : m = p.take (p.length - overlap p q) ++ q := overlapMerge_eq_take_append p q
    have hlt : w ≤ q.length := by
      by_contra hgt
      push Not at hgt
      apply hnq
      have hsuf : q <:+ m.drop (m.length - w) := by
        rw [hm_eq, List.length_append, List.length_take,
          Nat.min_eq_left (Nat.sub_le _ _), List.drop_append]
        have hzero : p.length - overlap p q + q.length - w -
            (p.take (p.length - overlap p q)).length = 0 := by
          rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
          omega
        rw [hzero, List.drop_zero]
        exact List.suffix_append _ q
      rw [hw2] at hsuf
      exact hsuf.isInfix.trans (List.take_prefix _ x).isInfix
    refine ⟨hlt, h.2.1, ?_⟩
    rw [← hw2, hm_eq, List.length_append, List.length_take,
      Nat.min_eq_left (Nat.sub_le _ _), List.drop_append]
    have hnil : (p.take (p.length - overlap p q)).drop
        (p.length - overlap p q + q.length - w) = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
      omega
    rw [hnil, List.nil_append, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
    congr 1; omega
  · exact le_overlap_of_hasOverlap ((hasOverlap_overlap q x).of_isSuffix_left
      (isSuffix_overlapMerge p q))

/-! ### Preservation of substring-freeness under `GREEDY` -/

/-- One `GreedyStep` preserves `IsSubstringFree`, decreases cardinality by `1`, and decreases
`totalLength` by `overlap p q`. -/
theorem GreedyStep.preserve_isSubstringFree {T T' : Finset (List α)}
    (hfree : IsSubstringFree T) (hstep : GreedyStep T T') :
    IsSubstringFree T' ∧ T'.card + 1 = T.card ∧
      ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
        (∀ p' ∈ T, ∀ q' ∈ T, p' ≠ q' → overlap p' q' ≤ overlap p q) ∧
        (∀ x, x ∈ T' ↔ x = overlapMerge p q ∨ (x ∈ T ∧ x ≠ p ∧ x ≠ q)) ∧
        overlapMerge p q ∉ T ∧ totalLength T' = totalLength T - overlap p q := by
  classical
  obtain ⟨p, hp, q, hq, hpq, hmax, hmem⟩ := greedyStep_iff.mp hstep
  have hfree' := isSubstringFree_iff.mp hfree
  set m := overlapMerge p q
  have hnot_in_m : ∀ z ∈ T, z ≠ p → z ≠ q → ¬ z <:+: m := by
    intro z hz hzp hzq hzm
    have h1 := (overlap_lt_of_isInfix_overlapMerge hzm
      (hfree' z hz p hp hzp) (hfree' z hz q hq hzq)).1
    have h2 := hmax p hp z hz (Ne.symm hzp)
    omega
  have hm_not_in : ∀ z ∈ T, z ≠ p → z ≠ q → ¬ m <:+: z := by
    intro z hz hzp _ hmz
    exact hfree' p hp z hz (Ne.symm hzp) ((isInfix_left_overlapMerge p q).trans hmz)
  have hm_not_T : m ∉ T := by
    intro hmT
    by_cases hmp : m = p
    · have hqp : q <:+: p := hmp ▸ isInfix_right_overlapMerge p q
      exact hfree' q hq p hp hpq.symm hqp
    · by_cases hmq : m = q
      · have hpq_inf : p <:+: q := hmq ▸ isInfix_left_overlapMerge p q
        exact hfree' p hp q hq hpq hpq_inf
      · exact hnot_in_m m hmT hmp hmq (List.infix_refl m)
  have hfree_T' : IsSubstringFree T' := by
    rw [isSubstringFree_iff]
    intro x hx y hy hxy
    rcases (hmem x).mp hx with rfl | ⟨hxT, hxp, hxq⟩
    · rcases (hmem y).mp hy with rfl | ⟨hyT, hyp, hyq⟩
      · exact absurd rfl hxy
      · exact hm_not_in y hyT hyp hyq
    · rcases (hmem y).mp hy with rfl | ⟨hyT, _, _⟩
      · exact hnot_in_m x hxT hxp hxq
      · exact hfree' x hxT y hyT hxy
  have hT'_eq : T' = insert m ((T.erase p).erase q) := by
    ext x
    simp only [hmem, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hm_fresh : m ∉ (T.erase p).erase q := fun h ↦
    hm_not_T (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hq_erase : q ∈ T.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hcard : T'.card + 1 = T.card := by
    rw [hT'_eq, Finset.card_insert_of_notMem hm_fresh,
      Finset.card_erase_of_mem hq_erase, Finset.card_erase_of_mem hp]
    have h2 : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
    omega
  have htot : totalLength T' = totalLength T - overlap p q :=
    GreedyStep.totalLength_eq hp hq hpq hm_fresh hT'_eq
  exact ⟨hfree_T', hcard, p, hp, q, hq, hpq, hmax, hmem, hm_not_T, htot⟩

/-- `IsSubstringFree` is preserved along any `GreedyReaches` execution. -/
theorem GreedyReaches.isSubstringFree {S T : Finset (List α)}
    (hfree : IsSubstringFree S) (hreach : GreedyReaches S T) : IsSubstringFree T := by
  rw [greedyReaches_iff] at hreach
  induction hreach with
  | refl => exact hfree
  | tail _ hstep ih => exact (hstep.preserve_isSubstringFree ih).1

/-- `totalLength` is non-increasing along any `GreedyReaches` execution. -/
theorem GreedyReaches.totalLength_le {S T : Finset (List α)} (hreach : GreedyReaches S T) :
    totalLength T ≤ totalLength S := by
  rw [greedyReaches_iff] at hreach
  induction hreach with
  | refl => exact le_rfl
  | tail _ hstep ih => exact hstep.totalLength_le.trans ih

/-! ### Lemma 2.2 (`lem:endpoint-inheritance`) -/

/-- The leftmost length-`k` substring `left(x)` of a string `x`. -/
def leftStr (k : ℕ) (x : List α) : List α :=
  x.take k

/-- The rightmost length-`k` substring `right(x)` of a string `x`. -/
def rightStr (k : ℕ) (x : List α) : List α :=
  x.drop (x.length - k)

/-- Formula for `leftStr k x`. -/
theorem leftStr_eq_take (k : ℕ) (x : List α) : leftStr k x = x.take k := by rfl

/-- Formula for `rightStr k x`. -/
theorem rightStr_eq_drop (k : ℕ) (x : List α) : rightStr k x = x.drop (x.length - k) := by rfl

/-- `leftStr k x` has length `k` when `k ≤ x.length`. -/
theorem leftStr_length {k : ℕ} {x : List α} (hx : k ≤ x.length) :
    (leftStr k x).length = k := by
  simp [leftStr, hx]

/-- `rightStr k x` has length `k` when `k ≤ x.length`. -/
theorem rightStr_length {k : ℕ} {x : List α} (hx : k ≤ x.length) :
    (rightStr k x).length = k := by
  simp only [rightStr, List.length_drop]
  omega

/-- `leftStr k x` is a prefix of `x`. -/
theorem leftStr_isPrefix (k : ℕ) (x : List α) : leftStr k x <+: x :=
  List.take_prefix k x

/-- `rightStr k x` is a suffix of `x`. -/
theorem rightStr_isSuffix (k : ℕ) (x : List α) : rightStr k x <:+ x :=
  List.drop_suffix (x.length - k) x

/-- `leftStr k (p ⊙ q) = leftStr k p` when `k ≤ p.length`. -/
theorem leftStr_overlapMerge {k : ℕ} {p q : List α} (hp : k ≤ p.length) :
    leftStr k (overlapMerge p q) = leftStr k p := by
  unfold leftStr
  rw [overlapMerge_eq_append_drop, List.take_append_of_le_length hp]

/-- `rightStr k (p ⊙ q) = rightStr k q` when `k ≤ q.length`. -/
theorem rightStr_overlapMerge {k : ℕ} {p q : List α} (hq : k ≤ q.length) :
    rightStr k (overlapMerge p q) = rightStr k q := by
  unfold rightStr
  rw [overlapMerge_eq_take_append, List.length_append, List.length_take,
    Nat.min_eq_left (Nat.sub_le _ _), List.drop_append]
  have hnil : (p.take (p.length - overlap p q)).drop
      (p.length - overlap p q + q.length - k) = [] := by
    apply List.drop_eq_nil_of_le
    rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
    omega
  rw [hnil, List.nil_append, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
  congr 1; omega

/-- **Lemma 2.2 (`lem:endpoint-inheritance`, Blum–Jiang–Li–Tromp–Yannakakis 1991)**:
For any `k`-SCS instance `S` (`k ≥ 1`) and any pool `T` reachable during an execution of `GREEDY`:
1. Every `x ∈ T` satisfies `k ≤ |x|`, `left(x) ∈ S`, and `right(x) ∈ S`.
2. Any two distinct `x, y ∈ T` satisfy `x ⋢ y` and `ov(x, y) = ov(right(x), left(y)) ≤ k - 1`. -/
theorem endpoint_inheritance {k : ℕ} (hk : 1 ≤ k) {S T : Finset (List α)}
    (hS : IsKInstance k S) (hreach : GreedyReaches S T) :
    (∀ x ∈ T, k ≤ x.length ∧ leftStr k x ∈ S ∧ rightStr k x ∈ S) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ¬ x <:+: y ∧ overlap x y = overlap (rightStr k x) (leftStr k y) ∧ overlap x y ≤ k - 1) := by
  have hinv : (∀ x ∈ T, k ≤ x.length ∧ leftStr k x ∈ S ∧ rightStr k x ∈ S) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ leftStr k y <:+: x ∧ ¬ rightStr k x <:+: y) := by
    rw [greedyReaches_iff] at hreach
    induction hreach with
    | refl =>
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · have hlen := hS.length_eq hx
        refine ⟨hlen.ge, ?_, ?_⟩
        · rw [leftStr, ← hlen, List.take_length]; exact hx
        · simpa [rightStr, hlen] using hx
      · have hlenx := hS.length_eq hx
        have hleny := hS.length_eq hy
        have hfree := isSubstringFree_iff.mp hS.isSubstringFree
        refine ⟨?_, ?_⟩
        · rw [leftStr, ← hleny, List.take_length]; exact hfree y hy x hx hxy.symm
        · simpa [rightStr, hlenx] using hfree x hx y hy hxy
    | tail _ hstep ih =>
      obtain ⟨hih_mem, hih_disj⟩ := ih
      obtain ⟨p, hp, q, hq, hpq, hmax, hmem⟩ := greedyStep_iff.mp hstep
      set m := overlapMerge p q
      have hp_len : k ≤ p.length := (hih_mem p hp).1
      have hq_len : k ≤ q.length := (hih_mem q hq).1
      have hm_len : k ≤ m.length := by
        have := overlap_le_right p q
        rw [overlapMerge_length]
        omega
      have hm_left : leftStr k m = leftStr k p := leftStr_overlapMerge hp_len
      have hm_right : rightStr k m = rightStr k q := rightStr_overlapMerge hq_len
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases (hmem x).mp hx with rfl | ⟨hxT, _, _⟩
        · exact ⟨hm_len, hm_left ▸ (hih_mem p hp).2.1, hm_right ▸ (hih_mem q hq).2.2⟩
        · exact hih_mem x hxT
      · intro x hx y hy hxy
        rcases (hmem x).mp hx with rfl | ⟨hxT, hxp, hxq⟩
        · rcases (hmem y).mp hy with rfl | ⟨hyT, hyp, hyq⟩
          · exact absurd rfl hxy
          · refine ⟨?_, ?_⟩
            · intro hinf
              have hlt := (overlap_lt_of_isInfix_overlapMerge hinf
                (hih_disj p hp y hyT (Ne.symm hyp)).1
                (hih_disj q hq y hyT (Ne.symm hyq)).1).1
              have hle_z : overlap p (leftStr k y) ≤ overlap p y :=
                le_overlap_of_hasOverlap ((hasOverlap_overlap p (leftStr k y)).of_isPrefix_right
                  (leftStr_isPrefix k y))
              have := hmax p hp y hyT (Ne.symm hyp)
              omega
            · rw [hm_right]
              exact (hih_disj q hq y hyT (Ne.symm hyq)).2
        · rcases (hmem y).mp hy with rfl | ⟨hyT, _, _⟩
          · refine ⟨?_, ?_⟩
            · rw [hm_left]
              exact (hih_disj x hxT p hp hxp).1
            · intro hinf
              have hlt := (overlap_lt_of_isInfix_overlapMerge hinf
                (hih_disj x hxT p hp hxp).2
                (hih_disj x hxT q hq hxq).2).2
              have hle_z : overlap (rightStr k x) q ≤ overlap x q :=
                le_overlap_of_hasOverlap ((hasOverlap_overlap (rightStr k x) q).of_isSuffix_left
                  (rightStr_isSuffix k x))
              have := hmax x hxT q hq hxq
              omega
          · exact hih_disj x hxT y hyT hxy
  obtain ⟨hmem_all, hdisj_all⟩ := hinv
  refine ⟨hmem_all, fun x hx y hy hxy ↦ ?_⟩
  have hlenx : k ≤ x.length := (hmem_all x hx).1
  have hleny : k ≤ y.length := (hmem_all y hy).1
  have hnl : ¬ leftStr k y <:+: x := (hdisj_all x hx y hy hxy).1
  have hnr : ¬ rightStr k x <:+: y := (hdisj_all x hx y hy hxy).2
  have hnot_inf : ¬ x <:+: y := fun hinf ↦
    hnr ((rightStr_isSuffix k x).isInfix.trans hinf)
  have hov_lt : overlap x y < k := by
    by_contra hge
    push Not at hge
    apply hnl
    have h := hasOverlap_overlap x y
    rw [hasOverlap_iff] at h
    have hpref : leftStr k y <+: y.take (overlap x y) := by
      unfold leftStr
      have heq : y.take k = (y.take (overlap x y)).take k := by
        rw [List.take_take, Nat.min_eq_left hge]
      rw [heq]
      exact List.take_prefix k (y.take (overlap x y))
    rw [← h.2.2] at hpref
    exact hpref.isInfix.trans (List.drop_suffix _ x).isInfix
  have hov_eq : overlap x y = overlap (rightStr k x) (leftStr k y) := by
    apply le_antisymm
    · apply le_overlap_of_hasOverlap
      have h := hasOverlap_overlap x y
      rw [hasOverlap_iff] at h ⊢
      refine ⟨by rw [rightStr_length hlenx]; omega, by rw [leftStr_length hleny]; omega, ?_⟩
      unfold rightStr leftStr
      rw [List.length_drop, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
      have hidx : x.length - k + (x.length - (x.length - k) - overlap x y) =
          x.length - overlap x y := by omega
      rw [hidx, h.2.2]
    · exact le_overlap_of_hasOverlap
        (((hasOverlap_overlap (rightStr k x) (leftStr k y)).of_isSuffix_left
          (rightStr_isSuffix k x)).of_isPrefix_right (leftStr_isPrefix k y))
  exact ⟨hnot_inf, hov_eq, by omega⟩

/-! ### Theorem 2.1 (`thm:half-compression`) -/

/-- Total overlap weight along an ordered list of strings. -/
private noncomputable def pathWeight : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => overlap a b + pathWeight (b :: xs)

private theorem pathWeight_append (X Y : List (List α)) (hX : X ≠ []) (hY : Y ≠ []) :
    pathWeight (X ++ Y) = pathWeight X + overlap (X.getLast hX) (Y.head hY) + pathWeight Y := by
  induction X with
  | nil => exact absurd rfl hX
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases Y with
      | nil => exact absurd rfl hY
      | cons y ys => simp [pathWeight]
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      simp only [List.cons_append, pathWeight, List.getLast_cons_cons] at hih ⊢
      omega

private theorem pathWeight_cons_append (a : List α) (X : List (List α)) (hX : X ≠ []) :
    pathWeight (a :: X) = overlap a (X.head hX) + pathWeight X := by
  cases X with
  | nil => exact absurd rfl hX
  | cons b bs => rfl

private theorem pathWeight_concat (X : List (List α)) (b : List α) (hX : X ≠ []) :
    pathWeight (X ++ [b]) = pathWeight X + overlap (X.getLast hX) b := by
  rw [pathWeight_append X [b] hX (List.cons_ne_nil _ _)]
  simp [pathWeight]

/-- For any substring-free `S` and common superstring `w` of `S`, there is an ordering `L` of `S`
whose total overlap weight is at least `‖S‖ - |w|`. -/
private theorem exists_ordering_pathWeight_ge {S : Finset (List α)}
    (hfree : IsSubstringFree S) {w : List α} (hw : IsCommonSuperstring S w) :
    ∃ L : List (List α), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      totalLength S ≤ w.length + pathWeight L := by
  classical
  have hfree' := isSubstringFree_iff.mp hfree
  have hw' := isCommonSuperstring_iff.mp hw
  have hex_pos : ∀ s : List α, s ∈ S → ∃ i, i + s.length ≤ w.length ∧ substr s.length w i = s :=
    fun s hs ↦ (isInfix_iff_exists_substr rfl).mp (hw' s hs)
  let pos : List α → ℕ := fun s ↦ if h : s ∈ S then (hex_pos s h).choose else 0
  have hpos_spec : ∀ s ∈ S, pos s + s.length ≤ w.length ∧ substr s.length w (pos s) = s := by
    intro s hs
    simp only [pos, hs, ↓reduceDIte]
    exact (hex_pos s hs).choose_spec
  have hpos_inj : ∀ x ∈ S, ∀ y ∈ S, pos x = pos y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hspecx := hpos_spec x hx
    have hspecy := hpos_spec y hy
    by_cases hlen : x.length ≤ y.length
    · apply hfree' x hx y hy hne
      have hpref : x <+: y := by
        rw [← hspecx.2, ← hspecy.2, hxy, substr_eq_take_drop, substr_eq_take_drop]
        have heq : (w.drop (pos y)).take x.length =
            ((w.drop (pos y)).take y.length).take x.length := by
          rw [List.take_take, Nat.min_eq_left hlen]
        rw [heq]
        exact List.take_prefix x.length _
      exact hpref.isInfix
    · apply hfree' y hy x hx (Ne.symm hne)
      have hpref : y <+: x := by
        rw [← hspecx.2, ← hspecy.2, hxy, substr_eq_take_drop, substr_eq_take_drop]
        have heq : (w.drop (pos y)).take y.length =
            ((w.drop (pos y)).take x.length).take y.length := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [heq]
        exact List.take_prefix y.length _
      exact hpref.isInfix
  let P : Finset ℕ := S.image pos
  let L_idx : List ℕ := P.sort (· ≤ ·)
  have hL_idx_nd : L_idx.Nodup := P.sort_nodup (· ≤ ·)
  have hL_idx_sorted : L_idx.Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
  have hL_idx_lt : L_idx.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_idx_sorted ⊢
    intro i j hi hj hij
    have hle := hL_idx_sorted i j hi hj hij
    have hne : L_idx[i] ≠ L_idx[j] := by
      have hinj := List.nodup_iff_injective_getElem.mp hL_idx_nd
      intro heq
      have hfin : (⟨i, hi⟩ : Fin L_idx.length) = ⟨j, hj⟩ := hinj heq
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have hinv_ex : ∀ i : ℕ, i ∈ P → ∃ s ∈ S, pos s = i := fun i hi ↦ Finset.mem_image.mp hi
  let inv : ℕ → List α := fun i ↦ if h : i ∈ P then (hinv_ex i h).choose else []
  have hinv_spec : ∀ i ∈ P, inv i ∈ S ∧ pos (inv i) = i := by
    intro i hi
    simp only [inv, hi, ↓reduceDIte]
    exact (hinv_ex i hi).choose_spec
  let L : List (List α) := L_idx.map inv
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := by
    intro x
    simp only [L, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hinv_spec i ((Finset.mem_sort _).mp hi)).1
    · intro hx
      refine ⟨pos x, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem pos hx), ?_⟩
      have hsp := hinv_spec (pos x) (Finset.mem_image_of_mem pos hx)
      exact hpos_inj _ hsp.1 x hx hsp.2
  have hL_nd : L.Nodup := by
    refine hL_idx_nd.map_on ?_
    intro i hi j hj hij
    have hiP := (Finset.mem_sort _).mp hi
    have hjP := (Finset.mem_sort _).mp hj
    rw [← (hinv_spec i hiP).2, ← (hinv_spec j hjP).2, hij]
  have hL_pos_pw : L.Pairwise (fun u v ↦ pos u < pos v) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hL_idx_lt
    intro i j hi hj hij
    rw [(hinv_spec i ((Finset.mem_sort _).mp hi)).2,
      (hinv_spec j ((Finset.mem_sort _).mp hj)).2]
    exact hij
  have hL_pos_lt : L.IsChain (fun u v ↦ pos u < pos v) := hL_pos_pw.isChain
  have hstep_gap : ∀ u ∈ S, ∀ v ∈ S, pos u < pos v → u.length ≤ (pos v - pos u) + overlap u v := by
    intro u hu v hv hlt
    by_cases hdisj : pos u + u.length ≤ pos v
    · omega
    · push Not at hdisj
      have hspecu := hpos_spec u hu
      have hspecv := hpos_spec v hv
      have hend_lt : pos u + u.length < pos v + v.length := by
        by_contra hge
        push Not at hge
        have huv : u ≠ v := fun h ↦ by subst h; omega
        apply hfree' v hv u hu (Ne.symm huv)
        rw [← hspecu.2, ← hspecv.2, substr_eq_take_drop, substr_eq_take_drop]
        refine ⟨(w.drop (pos u)).take (pos v - pos u),
          (w.drop (pos v + v.length)).take (pos u + u.length - (pos v + v.length)), ?_⟩
        apply List.ext_getElem
        · simp only [List.length_append, List.length_take, List.length_drop]
          omega
        · intro idx hi1 hi2
          simp only [List.getElem_append, List.getElem_take, List.getElem_drop,
            List.length_append, List.length_take, List.length_drop]
          split_ifs with h1 h2
          · congr 1
          · congr 1; omega
          · congr 1; omega
      set l := pos u + u.length - pos v
      have hov : HasOverlap u v l := by
        rw [hasOverlap_iff]
        refine ⟨by omega, by omega, ?_⟩
        rw [← hspecu.2, ← hspecv.2, substr_eq_take_drop, substr_eq_take_drop]
        apply List.ext_getElem
        · simp only [List.length_drop, List.length_take]
          omega
        · intro idx hi1 hi2
          simp only [List.getElem_drop, List.getElem_take, List.length_take, List.length_drop]
          congr 1
          omega
      have := le_overlap_of_hasOverlap hov
      omega
  have htele : ∀ (u : List α) (rest : List (List α)),
      (∀ s ∈ u :: rest, s ∈ S) → (u :: rest).IsChain (fun a b ↦ pos a < pos b) →
      pos u + ((u :: rest).map List.length).sum ≤ w.length + pathWeight (u :: rest) := by
    intro u rest
    induction rest generalizing u with
    | nil =>
      intro hMS _
      have hspecu := hpos_spec u (hMS u List.mem_cons_self)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pathWeight]
      omega
    | cons v vs ih =>
      intro hMS hc
      have huS : u ∈ S := hMS u List.mem_cons_self
      have hvS : v ∈ S := hMS v (List.mem_cons_of_mem u List.mem_cons_self)
      have hlt : pos u < pos v := (List.isChain_cons_cons.mp hc).1
      have hgap := hstep_gap u huS v hvS hlt
      have hih := ih v (fun s hs ↦ hMS s (List.mem_cons_of_mem u hs))
        (List.isChain_cons_cons.mp hc).2
      simp only [List.map_cons, List.sum_cons, pathWeight] at hih ⊢
      omega
  have hsum_L : (L.map List.length).sum = totalLength S := by
    rw [totalLength_eq_sum]
    have hfin : L.toFinset = S := by
      ext x
      simp [hL_mem]
    rw [← hfin, ← List.sum_toFinset List.length hL_nd]
  refine ⟨L, hL_nd, hL_mem, ?_⟩
  cases hL : L with
  | nil =>
    rw [← hsum_L, hL]
    simp [pathWeight]
  | cons u rest =>
    rw [← hsum_L, hL]
    have h1 := htele u rest (fun s hs ↦ (hL_mem s).mp (hL ▸ hs)) (hL ▸ hL_pos_lt)
    omega

/-- One greedy step reduces the best ordering weight by at most `2 * ov(p, q)` (via the Monge
inequality `overlap_monge`). -/
private theorem pathWeight_step_bound {T T' : Finset (List α)}
    (hfree : IsSubstringFree T) {p q : List α} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (hmax : ∀ p' ∈ T, ∀ q' ∈ T, p' ≠ q' → overlap p' q' ≤ overlap p q)
    (hmem : ∀ x, x ∈ T' ↔ x = overlapMerge p q ∨ (x ∈ T ∧ x ≠ p ∧ x ≠ q))
    {L : List (List α)} (hL_nd : L.Nodup) (hL_mem : ∀ x, x ∈ L ↔ x ∈ T) :
    ∃ L' : List (List α), L'.Nodup ∧ (∀ x, x ∈ L' ↔ x ∈ T') ∧
      pathWeight L ≤ pathWeight L' + 2 * overlap p q := by
  have hfree' := isSubstringFree_iff.mp hfree
  set m := overlapMerge p q
  have hov_right : ∀ x ∈ T, x ≠ p → overlap x m = overlap x p := fun x hx hxp ↦
    overlap_overlapMerge_right (hfree' p hp x hx (Ne.symm hxp))
  have hov_left : ∀ x ∈ T, x ≠ q → overlap m x = overlap q x := fun x hx hxq ↦
    overlap_overlapMerge_left (hfree' q hq x hx (Ne.symm hxq))
  have hm_not_T : m ∉ T := by
    intro hmT
    by_cases hmp : m = p
    · exact hfree' q hq p hp hpq.symm (hmp ▸ isInfix_right_overlapMerge p q)
    · by_cases hmq : m = q
      · exact hfree' p hp q hq hpq (hmq ▸ isInfix_left_overlapMerge p q)
      · have hlt := (overlap_lt_of_isInfix_overlapMerge (List.infix_refl m)
          (hfree' m hmT p hp hmp) (hfree' m hmT q hq hmq)).1
        have := hmax p hp m hmT (Ne.symm hmp)
        omega
  obtain ⟨L₁, L₂, hL_p⟩ := List.append_of_mem ((hL_mem p).mpr hp)
  have hq_mem : q ∈ L₁ ∨ q ∈ L₂ := by
    have hqL : q ∈ L₁ ++ p :: L₂ := hL_p ▸ (hL_mem q).mpr hq
    rcases List.mem_append.mp hqL with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact absurd rfl hpq
      · exact Or.inr h2
  rcases hq_mem with hq1 | hq2
  · -- Case `q` appears before `p`: `L = A ++ q :: M ++ p :: L₂`
    obtain ⟨A, M, hAM⟩ := List.append_of_mem hq1
    have hL_split : L = A ++ q :: M ++ p :: L₂ := by
      rw [hL_p, hAM, List.append_assoc, List.cons_append]
    have hnd_split : (A ++ q :: M ++ p :: L₂).Nodup := hL_split ▸ hL_nd
    have hdisj_all : A.Nodup ∧ M.Nodup ∧ L₂.Nodup ∧
        A.Disjoint M ∧ A.Disjoint L₂ ∧ M.Disjoint L₂ ∧
        (∀ x ∈ A, x ∈ T ∧ x ≠ p ∧ x ≠ q) ∧
        (∀ x ∈ M, x ∈ T ∧ x ≠ p ∧ x ≠ q) ∧
        (∀ x ∈ L₂, x ∈ T ∧ x ≠ p ∧ x ≠ q) := by
      rw [List.append_assoc, List.nodup_append] at hnd_split
      obtain ⟨hA_nd, hqM_nd, hA_disj⟩ := hnd_split
      rw [List.cons_append, List.nodup_cons] at hqM_nd
      obtain ⟨hq_not, hMp_nd⟩ := hqM_nd
      rw [List.nodup_append] at hMp_nd
      obtain ⟨hM_nd, hpL2_nd, hM_disj⟩ := hMp_nd
      rw [List.nodup_cons] at hpL2_nd
      obtain ⟨hp_not, hL2_nd⟩ := hpL2_nd
      have hA_M : A.Disjoint M := List.disjoint_left.mpr fun x hxA hxM ↦
        hA_disj x hxA x (List.mem_cons_of_mem q (List.mem_append_left _ hxM)) rfl
      have hA_L2 : A.Disjoint L₂ := List.disjoint_left.mpr fun x hxA hx2 ↦
        hA_disj x hxA x
          (List.mem_cons_of_mem q (List.mem_append_right _ (List.mem_cons_of_mem p hx2))) rfl
      have hM_L2 : M.Disjoint L₂ := List.disjoint_left.mpr fun x hxM hx2 ↦
        hM_disj x hxM x (List.mem_cons_of_mem p hx2) rfl
      refine ⟨hA_nd, hM_nd, hL2_nd, hA_M, hA_L2, hM_L2, ?_, ?_, ?_⟩
      · intro x hx
        refine ⟨(hL_mem x).mp (by rw [hL_split]; simp [hx]), ?_, ?_⟩
        · intro hxp
          exact hA_disj x hx p (by simp) hxp
        · intro hxq
          exact hA_disj x hx q (by simp) hxq
      · intro x hx
        refine ⟨(hL_mem x).mp (by rw [hL_split]; simp [hx]), ?_, ?_⟩
        · intro hxp
          exact hM_disj x hx p (by simp) hxp
        · intro hxq
          exact hq_not (List.mem_append_left _ (hxq ▸ hx))
      · intro x hx
        refine ⟨(hL_mem x).mp (by rw [hL_split]; simp [hx]), ?_, ?_⟩
        · intro hxp
          exact hp_not (hxp ▸ hx)
        · intro hxq
          exact hq_not (List.mem_append_right _ (List.mem_cons_of_mem p (hxq ▸ hx)))
    obtain ⟨hA_nd, hM_nd, hL2_nd, hA_M, hA_L2, hM_L2, hAT, hMT, hL2T⟩ := hdisj_all
    let L' := A ++ L₂ ++ m :: M
    have hL'_mem : ∀ x, x ∈ L' ↔ x ∈ T' := by
      intro x
      rw [hmem]
      simp only [L', List.mem_append, List.mem_cons]
      constructor
      · rintro ((hx | hx) | rfl | hx)
        · exact Or.inr (hAT x hx)
        · exact Or.inr (hL2T x hx)
        · exact Or.inl rfl
        · exact Or.inr (hMT x hx)
      · rintro (rfl | ⟨hxT, hxp, hxq⟩)
        · exact Or.inr (Or.inl rfl)
        · have hxL : x ∈ A ++ q :: M ++ p :: L₂ := hL_split ▸ (hL_mem x).mpr hxT
          simp only [List.mem_append, List.mem_cons] at hxL
          rcases hxL with (hxA | rfl | hxM) | (rfl | hx2)
          · exact Or.inl (Or.inl hxA)
          · exact absurd rfl hxq
          · exact Or.inr (Or.inr hxM)
          · exact absurd rfl hxp
          · exact Or.inl (Or.inr hx2)
    have hL'_nd : L'.Nodup := by
      dsimp only [L']
      rw [List.nodup_append, List.nodup_append, List.nodup_cons]
      refine ⟨⟨hA_nd, hL2_nd, fun x hx y hy hxy ↦
          List.disjoint_left.mp hA_L2 hx (hxy ▸ hy)⟩,
        ⟨fun hmM ↦ hm_not_T (hMT m hmM).1, hM_nd⟩, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_append.mp hx with hxA | hx2
      · rcases List.mem_cons.mp hy with rfl | hxM
        · exact hm_not_T (hxy ▸ (hAT x hxA).1)
        · exact List.disjoint_left.mp hA_M hxA (hxy ▸ hxM)
      · rcases List.mem_cons.mp hy with rfl | hxM
        · exact hm_not_T (hxy ▸ (hL2T x hx2).1)
        · exact List.disjoint_left.mp hM_L2 (hxy ▸ hxM) hx2
    refine ⟨L', hL'_nd, hL'_mem, ?_⟩
    have hpw_L : pathWeight L =
        pathWeight A +
        (if hA : A ≠ [] then overlap (A.getLast hA) q else 0) +
        pathWeight (q :: M) +
        overlap ((q :: M).getLast (List.cons_ne_nil _ _)) p +
        (if h2 : L₂ ≠ [] then overlap p (L₂.head h2) else 0) +
        pathWeight L₂ := by
      rw [hL_split]
      have hqM_ne : q :: M ≠ [] := List.cons_ne_nil _ _
      have hp2_ne : p :: L₂ ≠ [] := List.cons_ne_nil _ _
      rw [pathWeight_append (A ++ q :: M) (p :: L₂) (by simp) hp2_ne]
      have hlast_AqM : (A ++ q :: M).getLast (by simp) = (q :: M).getLast hqM_ne :=
        List.getLast_append_of_ne_nil (by simp) hqM_ne
      rw [hlast_AqM, List.head_cons]
      have hpw_p2 : pathWeight (p :: L₂) =
          (if h2 : L₂ ≠ [] then overlap p (L₂.head h2) else 0) + pathWeight L₂ := by
        cases L₂ with
        | nil => simp [pathWeight]
        | cons c cs => simp [pathWeight]
      rw [hpw_p2]
      by_cases hA : A ≠ []
      · rw [pathWeight_append A (q :: M) hA hqM_ne, List.head_cons]
        split_ifs <;> omega
      · push Not at hA
        subst hA
        simp only [List.nil_append, pathWeight, ne_eq, not_true_eq_false, ↓reduceDIte]
        omega
    have hpw_qM_eq : pathWeight (q :: M) = pathWeight (m :: M) := by
      cases M with
      | nil => simp [pathWeight]
      | cons s ss =>
        simp only [pathWeight]
        have hs := hMT s List.mem_cons_self
        rw [hov_left s hs.1 hs.2.2]
    have hpw_L' : pathWeight A +
        (if hA : A ≠ [] then
          if h2 : L₂ ≠ [] then overlap (A.getLast hA) (L₂.head h2) else 0
        else 0) +
        pathWeight L₂ + pathWeight (m :: M) ≤ pathWeight L' := by
      dsimp only [L']
      have hmM_ne : m :: M ≠ [] := List.cons_ne_nil _ _
      by_cases hA : A ≠ []
      · by_cases h2 : L₂ ≠ []
        · rw [pathWeight_append (A ++ L₂) (m :: M) (by simp [hA]) hmM_ne,
            pathWeight_append A L₂ hA h2]
          split_ifs; omega
        · have h2nil : L₂ = [] := Classical.not_not.mp h2
          subst h2nil
          rw [List.append_nil, pathWeight_append A (m :: M) hA hmM_ne]
          split_ifs; simp only [pathWeight]; omega
      · have hAnil : A = [] := Classical.not_not.mp hA
        subst hAnil
        by_cases h2 : L₂ ≠ []
        · rw [List.nil_append, pathWeight_append L₂ (m :: M) h2 hmM_ne]
          split_ifs; simp only [pathWeight]; omega
        · have h2nil : L₂ = [] := Classical.not_not.mp h2
          subst h2nil
          simp [pathWeight]
    have hmid_le : overlap ((q :: M).getLast (List.cons_ne_nil _ _)) p ≤ overlap p q := by
      have hmem_last : (q :: M).getLast (List.cons_ne_nil _ _) ∈ T ∧
          (q :: M).getLast (List.cons_ne_nil _ _) ≠ p := by
        have hm := List.getLast_mem (List.cons_ne_nil q M)
        rcases List.mem_cons.mp hm with heq | hM
        · exact ⟨heq.symm ▸ hq, heq.symm ▸ hpq.symm⟩
        · exact ⟨(hMT _ hM).1, (hMT _ hM).2.1⟩
      exact hmax _ hmem_last.1 p hp hmem_last.2
    split_ifs at hpw_L hpw_L' with hA h2 h2'
    · have hd := hAT (A.getLast hA) (List.getLast_mem hA)
      have hc := hL2T (L₂.head h2) (List.head_mem h2)
      have hdq : overlap (A.getLast hA) q ≤ overlap p q := hmax _ hd.1 q hq hd.2.2
      have hpc : overlap p (L₂.head h2) ≤ overlap p q := hmax p hp _ hc.1 (Ne.symm hc.2.1)
      have hmonge := overlap_monge hpc hdq
      omega
    · have hd := hAT (A.getLast hA) (List.getLast_mem hA)
      have hdq : overlap (A.getLast hA) q ≤ overlap p q := hmax _ hd.1 q hq hd.2.2
      omega
    · have hc := hL2T (L₂.head h2') (List.head_mem h2')
      have hpc : overlap p (L₂.head h2') ≤ overlap p q := hmax p hp _ hc.1 (Ne.symm hc.2.1)
      omega
    · omega
  · -- Case `p` appears before `q`: `L = L₁ ++ p :: M ++ q :: B`
    obtain ⟨M, B, hMB⟩ := List.append_of_mem hq2
    have hL_split : L = L₁ ++ p :: M ++ q :: B := by
      rw [hL_p, hMB, List.append_assoc, List.cons_append]
    have hnd_split : (L₁ ++ p :: M ++ q :: B).Nodup := hL_split ▸ hL_nd
    have hdisj_all : L₁.Nodup ∧ M.Nodup ∧ B.Nodup ∧
        L₁.Disjoint M ∧ L₁.Disjoint B ∧ M.Disjoint B ∧
        (∀ x ∈ L₁, x ∈ T ∧ x ≠ p ∧ x ≠ q) ∧
        (∀ x ∈ M, x ∈ T ∧ x ≠ p ∧ x ≠ q) ∧
        (∀ x ∈ B, x ∈ T ∧ x ≠ p ∧ x ≠ q) := by
      rw [List.append_assoc, List.nodup_append] at hnd_split
      obtain ⟨h1_nd, hpM_nd, h1_disj⟩ := hnd_split
      rw [List.cons_append, List.nodup_cons] at hpM_nd
      obtain ⟨hp_not, hMq_nd⟩ := hpM_nd
      rw [List.nodup_append] at hMq_nd
      obtain ⟨hM_nd, hqB_nd, hM_disj⟩ := hMq_nd
      rw [List.nodup_cons] at hqB_nd
      obtain ⟨hq_not, hB_nd⟩ := hqB_nd
      have h1_M : L₁.Disjoint M := List.disjoint_left.mpr fun x hx1 hxM ↦
        h1_disj x hx1 x (List.mem_cons_of_mem p (List.mem_append_left _ hxM)) rfl
      have h1_B : L₁.Disjoint B := List.disjoint_left.mpr fun x hx1 hxB ↦
        h1_disj x hx1 x
          (List.mem_cons_of_mem p (List.mem_append_right _ (List.mem_cons_of_mem q hxB))) rfl
      have hM_B : M.Disjoint B := List.disjoint_left.mpr fun x hxM hxB ↦
        hM_disj x hxM x (List.mem_cons_of_mem q hxB) rfl
      refine ⟨h1_nd, hM_nd, hB_nd, h1_M, h1_B, hM_B, ?_, ?_, ?_⟩
      · intro x hx
        refine ⟨(hL_mem x).mp (by rw [hL_split]; simp [hx]), ?_, ?_⟩
        · intro hxp; exact h1_disj x hx p (by simp) hxp
        · intro hxq; exact h1_disj x hx q (by simp) hxq
      · intro x hx
        refine ⟨(hL_mem x).mp (by rw [hL_split]; simp [hx]), ?_, ?_⟩
        · intro hxp; exact hp_not (List.mem_append_left _ (hxp ▸ hx))
        · intro hxq; exact hM_disj x hx q (by simp) hxq
      · intro x hx
        refine ⟨(hL_mem x).mp (by rw [hL_split]; simp [hx]), ?_, ?_⟩
        · intro hxp; exact hp_not (List.mem_append_right _ (List.mem_cons_of_mem q (hxp ▸ hx)))
        · intro hxq; exact hq_not (hxq ▸ hx)
    obtain ⟨h1_nd, hM_nd, hB_nd, h1_M, h1_B, hM_B, h1T, hMT, hBT⟩ := hdisj_all
    let L' := L₁ ++ m :: B ++ M
    have hL'_mem : ∀ x, x ∈ L' ↔ x ∈ T' := by
      intro x
      rw [hmem]
      simp only [L', List.mem_append, List.mem_cons]
      constructor
      · rintro ((hx | rfl | hx) | hx)
        · exact Or.inr (h1T x hx)
        · exact Or.inl rfl
        · exact Or.inr (hBT x hx)
        · exact Or.inr (hMT x hx)
      · rintro (rfl | ⟨hxT, hxp, hxq⟩)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · have hxL : x ∈ L₁ ++ p :: M ++ q :: B := hL_split ▸ (hL_mem x).mpr hxT
          simp only [List.mem_append, List.mem_cons] at hxL
          rcases hxL with (hx1 | rfl | hxM) | (rfl | hxB)
          · exact Or.inl (Or.inl hx1)
          · exact absurd rfl hxp
          · exact Or.inr hxM
          · exact absurd rfl hxq
          · exact Or.inl (Or.inr (Or.inr hxB))
    have hL'_nd : L'.Nodup := by
      dsimp only [L']
      rw [List.nodup_append, List.nodup_append, List.nodup_cons]
      refine ⟨⟨h1_nd, ⟨fun hmB ↦ hm_not_T (hBT m hmB).1, hB_nd⟩, ?_⟩, hM_nd, ?_⟩
      · intro x hx1 y hy hxy
        rcases List.mem_cons.mp hy with rfl | hxB
        · exact hm_not_T (hxy ▸ (h1T x hx1).1)
        · exact List.disjoint_left.mp h1_B hx1 (hxy ▸ hxB)
      · intro x hx y hy hxy
        rcases List.mem_append.mp hx with hx1 | hxB
        · exact List.disjoint_left.mp h1_M hx1 (hxy ▸ hy)
        · rcases List.mem_cons.mp hxB with rfl | hxB
          · exact hm_not_T (hxy.symm ▸ (hMT y hy).1)
          · exact List.disjoint_left.mp hM_B (hxy ▸ hy) hxB
    refine ⟨L', hL'_nd, hL'_mem, ?_⟩
    have hpw_L : pathWeight L =
        pathWeight L₁ +
        (if h1 : L₁ ≠ [] then overlap (L₁.getLast h1) p else 0) +
        pathWeight (p :: (M ++ [q])) +
        (if hB : B ≠ [] then overlap q (B.head hB) else 0) +
        pathWeight B := by
      rw [hL_split]
      have hre : L₁ ++ p :: M ++ q :: B = (L₁ ++ (p :: (M ++ [q]))) ++ B := by
        simp [List.append_assoc]
      rw [hre]
      have hpmq_ne : p :: (M ++ [q]) ≠ [] := List.cons_ne_nil _ _
      have hlast_pmq : (L₁ ++ (p :: (M ++ [q]))).getLast (by simp) = q := by
        simp
      have h1_part : pathWeight (L₁ ++ (p :: (M ++ [q]))) =
          pathWeight L₁ + (if h1 : L₁ ≠ [] then overlap (L₁.getLast h1) p else 0) +
            pathWeight (p :: (M ++ [q])) := by
        by_cases h1 : L₁ ≠ []
        · rw [pathWeight_append L₁ (p :: (M ++ [q])) h1 hpmq_ne, List.head_cons]
          simp [h1]
        · push Not at h1
          subst h1; simp [pathWeight]
      by_cases hB : B ≠ []
      · rw [pathWeight_append (L₁ ++ (p :: (M ++ [q]))) B (by simp) hB, hlast_pmq, h1_part]
        simp [hB]
      · push Not at hB
        subst hB
        rw [List.append_nil, h1_part]
        simp [pathWeight]
    have hpw_L' : pathWeight L₁ +
        (if h1 : L₁ ≠ [] then overlap (L₁.getLast h1) p else 0) +
        (if hB : B ≠ [] then overlap q (B.head hB) else 0) +
        pathWeight B + pathWeight M ≤ pathWeight L' := by
      dsimp only [L']
      have hmB_ne : m :: B ≠ [] := List.cons_ne_nil _ _
      have hpw_mB : pathWeight (m :: B) =
          (if hB : B ≠ [] then overlap q (B.head hB) else 0) + pathWeight B := by
        cases B with
        | nil => simp [pathWeight]
        | cons b bs =>
          simp only [pathWeight, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte,
            List.head_cons]
          have hb := hBT b List.mem_cons_self
          rw [hov_left b hb.1 hb.2.2]
      have h1_part : pathWeight (L₁ ++ m :: B) =
          pathWeight L₁ + (if h1 : L₁ ≠ [] then overlap (L₁.getLast h1) p else 0) +
            pathWeight (m :: B) := by
        by_cases h1 : L₁ ≠ []
        · rw [pathWeight_append L₁ (m :: B) h1 hmB_ne, List.head_cons]
          have hlast := h1T (L₁.getLast h1) (List.getLast_mem h1)
          rw [hov_right _ hlast.1 hlast.2.1]
          simp [h1]
        · push Not at h1
          subst h1; simp [pathWeight]
      by_cases hM : M ≠ []
      · rw [pathWeight_append (L₁ ++ m :: B) M (by simp) hM, h1_part, hpw_mB]
        omega
      · push Not at hM
        subst hM
        rw [List.append_nil, h1_part, hpw_mB]
        simp only [pathWeight]
        omega
    have hmid : pathWeight (p :: (M ++ [q])) ≤ pathWeight M + 2 * overlap p q := by
      cases M with
      | nil =>
        simp only [List.nil_append, pathWeight]
        omega
      | cons c cs =>
        have hM_ne : c :: cs ≠ [] := List.cons_ne_nil _ _
        have h1 : pathWeight (p :: ((c :: cs) ++ [q])) =
            overlap p c + pathWeight (c :: cs) + overlap ((c :: cs).getLast hM_ne) q := by
          rw [List.cons_append, pathWeight_cons_append p (c :: (cs ++ [q])) (List.cons_ne_nil _ _),
            List.head_cons, ← List.cons_append, pathWeight_concat (c :: cs) q hM_ne]
          omega
        have hc := hMT c List.mem_cons_self
        have hlast := hMT ((c :: cs).getLast hM_ne) (List.getLast_mem hM_ne)
        have hpc : overlap p c ≤ overlap p q := hmax p hp c hc.1 (Ne.symm hc.2.1)
        have hdq : overlap ((c :: cs).getLast hM_ne) q ≤ overlap p q :=
          hmax _ hlast.1 q hq hlast.2.2
        omega
    omega

/-- **Theorem 2.1 (`thm:half-compression`, Tarhio–Ukkonen 1988, Kulikov–New 2024)** in natural
number form: for any finite nonempty substring-free `S` and `g ∈ GREEDY(S)`,
`‖S‖ - OPT(S) ≤ 2 * (‖S‖ - |g|)`. -/
theorem half_compression_nat {S : Finset (List α)}
    (hfree : IsSubstringFree S) {g : List α} (hg : GreedyOutput S g) :
    totalLength S - optLen S ≤ 2 * (totalLength S - g.length) := by
  have hgen : ∀ {T}, GreedyReaches S T →
      ∀ L : List (List α), L.Nodup → (∀ x, x ∈ L ↔ x ∈ S) →
        ∃ L' : List (List α), L'.Nodup ∧ (∀ x, x ∈ L' ↔ x ∈ T) ∧
          pathWeight L ≤ pathWeight L' + 2 * (totalLength S - totalLength T) := by
    intro T hreach
    rw [greedyReaches_iff] at hreach
    induction hreach with
    | refl =>
      intro L hnd hmem
      exact ⟨L, hnd, hmem, by simp⟩
    | @tail T₁ T₂ hreach₁ hstep ih =>
      intro L hnd hmem
      have hreach₁' : GreedyReaches S T₁ := greedyReaches_iff.mpr hreach₁
      have hfree₁ : IsSubstringFree T₁ := hreach₁'.isSubstringFree hfree
      obtain ⟨L₁, hL₁_nd, hL₁_mem, hL₁_wt⟩ := ih L hnd hmem
      obtain ⟨_, _, p, hp, q, hq, hpq, hmax, hmem', _, htot'⟩ :=
        hstep.preserve_isSubstringFree hfree₁
      obtain ⟨L₂, hL₂_nd, hL₂_mem, hL₂_wt⟩ :=
        pathWeight_step_bound hfree₁ hp hq hpq hmax hmem' hL₁_nd hL₁_mem
      have htot_le : totalLength T₁ ≤ totalLength S := hreach₁'.totalLength_le
      have hov_le_tot : overlap p q ≤ totalLength T₁ := by
        classical
        have h1 : overlap p q ≤ p.length := overlap_le_left p q
        have h2 : p.length ≤ totalLength T₁ := by
          rw [totalLength_eq_sum]
          exact Finset.single_le_sum (f := List.length) (fun _ _ ↦ Nat.zero_le _) hp
        exact h1.trans h2
      refine ⟨L₂, hL₂_nd, hL₂_mem, ?_⟩
      omega
  obtain ⟨w, hw, hopt⟩ := exists_isCommonSuperstring_optLen S
  obtain ⟨L, hL_nd, hL_mem, hL_bound⟩ := exists_ordering_pathWeight_ge hfree hw
  obtain ⟨L', hL'_nd, hL'_mem, hL'_wt⟩ := hgen (greedyOutput_iff.mp hg) L hL_nd hL_mem
  have hL'_eq : L' = [g] := by
    cases hL' : L' with
    | nil =>
      exfalso
      have := (hL'_mem g).mpr (Finset.mem_singleton_self g)
      simp [hL'] at this
    | cons x xs =>
      have hxg : x = g := Finset.mem_singleton.mp ((hL'_mem x).mp (by simp [hL']))
      cases xs with
      | nil => simp [hxg]
      | cons y ys =>
        exfalso
        have hyg : y = g := Finset.mem_singleton.mp ((hL'_mem y).mp (by simp [hL']))
        rw [hL', List.nodup_cons] at hL'_nd
        exact hL'_nd.1 (by simp [hxg, hyg])
  rw [hL'_eq, totalLength_singleton] at hL'_wt
  simp only [pathWeight, Nat.zero_add] at hL'_wt
  omega

/-- **Theorem 2.1 (`thm:half-compression`, Tarhio–Ukkonen 1988, Kulikov–New 2024)**:
Let `S` be a finite nonempty set of strings such that `x ⋢ y` for all distinct `x, y ∈ S`.
For every `g ∈ GREEDY(S)`, `‖S‖ - |g| ≥ (1 / 2) * (‖S‖ - OPT(S))`. -/
theorem half_compression {S : Finset (List α)}
    (hfree : IsSubstringFree S) {g : List α} (hg : GreedyOutput S g) :
    (totalLength S : ℝ) - g.length ≥ (1 / 2 : ℝ) * ((totalLength S : ℝ) - optLen S) := by
  have hnat := half_compression_nat hfree hg
  have h1 : g.length ≤ totalLength S := hg.length_le_totalLength
  have h2 : optLen S ≤ totalLength S := optLen_le_totalLength S
  have hcast : ((totalLength S - optLen S : ℕ) : ℝ) ≤
      (2 : ℝ) * ((totalLength S - g.length : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub h2, Nat.cast_sub h1] at hcast
  linarith

/-! ### Reusable execution helpers for lower-bound constructions -/

/-- Any merge of distinct strings with overlap `k - 1` in a pool reachable from a `k`-SCS instance
(`k ≥ 1`) is a legal `GreedyStep`. -/
theorem greedyStep_of_overlap_eq_sub_one [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {S T : Finset (List α)} (hS : IsKInstance k S) (hreach : GreedyReaches S T)
    {p q : List α} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (hov : overlap p q = k - 1) :
    GreedyStep T (insert (overlapMerge p q) ((T.erase p).erase q)) := by
  rw [greedyStep_iff]
  refine ⟨p, hp, q, hq, hpq, fun p' hp' q' hq' hpq' ↦ ?_, fun x ↦ ?_⟩
  · rw [hov]
    exact ((endpoint_inheritance hk hS hreach).2 p' hp' q' hq' hpq').2.2
  · simp only [Finset.mem_insert, Finset.mem_erase]
    tauto

/-- Left-associative overlap merge of a nonempty list of strings. -/
noncomputable def foldOverlapMerge : List (List α) → List α
  | [] => []
  | a :: rest => rest.foldl overlapMerge a

@[simp]
theorem foldOverlapMerge_nil : foldOverlapMerge ([] : List (List α)) = [] := by rfl

@[simp]
theorem foldOverlapMerge_singleton (a : List α) : foldOverlapMerge [a] = a := by rfl

@[simp]
theorem foldOverlapMerge_cons_cons (a b : List α) (bs : List (List α)) :
    foldOverlapMerge (a :: b :: bs) = foldOverlapMerge (overlapMerge a b :: bs) := by rfl

/-- Iteratively merging a chain of distinct strings in `T` with consecutive overlaps `k - 1`
replaces those strings by `foldOverlapMerge L`. -/
theorem greedyReaches_foldOverlapMerge_sub_one [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (List α)} (hS : IsKInstance k S) :
    ∀ (L : List (List α)) (T : Finset (List α)),
      GreedyReaches S T → L ≠ [] → L.Nodup → (∀ x ∈ L, x ∈ T) →
      L.IsChain (fun a b ↦ overlap a b = k - 1) →
      GreedyReaches T (insert (foldOverlapMerge L) (T \ L.toFinset)) := by
  intro L
  induction hlen : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    intro T hreach hne hnd hmem hchain
    cases L with
    | nil => exact absurd rfl hne
    | cons a rest =>
      cases rest with
      | nil =>
        have haT : a ∈ T := hmem a List.mem_cons_self
        have heq : insert (foldOverlapMerge [a]) (T \ [a].toFinset) = T := by
          ext x
          simp only [foldOverlapMerge_singleton, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.mem_sdiff]
          by_cases hxa : x = a
          · subst hxa; simp [haT]
          · simp [hxa]
        rw [heq]
        exact GreedyReaches.refl T
      | cons b bs =>
        have haT : a ∈ T := hmem a List.mem_cons_self
        have hbT : b ∈ T := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
        have hab_ne : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        have hab_ov : overlap a b = k - 1 := (List.isChain_cons_cons.mp hchain).1
        have hstep := greedyStep_of_overlap_eq_sub_one hk hS hreach haT hbT hab_ne hab_ov
        set m := overlapMerge a b
        let T₁ := insert m ((T.erase a).erase b)
        have hreach₁ : GreedyReaches S T₁ := hreach.trans hstep.reaches
        have hfreeT : IsSubstringFree T := hreach.isSubstringFree hS.isSubstringFree
        have hm_not_T : m ∉ T := by
          intro hmT
          have hfree' := isSubstringFree_iff.mp hfreeT
          by_cases hma : m = a
          · exact hfree' b hbT a haT hab_ne.symm (hma ▸ isInfix_right_overlapMerge a b)
          · by_cases hmb : m = b
            · exact hfree' a haT b hbT hab_ne (hmb ▸ isInfix_left_overlapMerge a b)
            · have hlt := (overlap_lt_of_isInfix_overlapMerge (List.infix_refl m)
                (hfree' m hmT a haT hma) (hfree' m hmT b hbT hmb)).1
              have hle :=
                ((endpoint_inheritance hk hS hreach).2 a haT m hmT (Ne.symm hma)).2.2
              omega
        have hL₁_nd : (m :: bs).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hmbs ↦
            hm_not_T (hmem m (List.mem_cons_of_mem a (List.mem_cons_of_mem b hmbs))),
            (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
        have hL₁_mem : ∀ x ∈ m :: bs, x ∈ T₁ := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxbs
          · exact Finset.mem_insert_self m _
          · have hxT : x ∈ T := hmem x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hxbs))
            have hxa : x ≠ a := fun h ↦ (List.nodup_cons.mp hnd).1
              (List.mem_cons_of_mem b (h ▸ hxbs))
            have hxb : x ≠ b := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
              (h ▸ hxbs)
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxT⟩⟩)
        have hL₁_chain : (m :: bs).IsChain (fun x y ↦ overlap x y = k - 1) := by
          cases bs with
          | nil => exact List.isChain_singleton m
          | cons c cs =>
            rw [List.isChain_cons_cons]
            have hbc : overlap b c = k - 1 :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
            have hcT : c ∈ T :=
              hmem c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
            have hcb : b ≠ c := fun h ↦
              (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ List.mem_cons_self)
            have hov_mc : overlap m c = overlap b c :=
              overlap_overlapMerge_left (isSubstringFree_iff.mp hfreeT b hbT c hcT hcb)
            exact ⟨hov_mc.trans hbc,
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2⟩
        have hrec := ih (m :: bs).length (by simp only [List.length_cons] at hlen ⊢; omega)
          (m :: bs) rfl T₁ hreach₁ (List.cons_ne_nil _ _) hL₁_nd hL₁_mem hL₁_chain
        have hT_eq : insert (foldOverlapMerge (m :: bs)) (T₁ \ (m :: bs).toFinset) =
            insert (foldOverlapMerge (a :: b :: bs)) (T \ (a :: b :: bs).toFinset) := by
          rw [foldOverlapMerge_cons_cons]
          congr 1
          ext x
          simp only [T₁, List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase, not_or]
          constructor
          · rintro ⟨rfl | ⟨hxb, hxa, hxT⟩, hxm, hxbs⟩
            · exact absurd rfl hxm
            · exact ⟨hxT, hxa, hxb, hxbs⟩
          · rintro ⟨hxT, hxa, hxb, hxbs⟩
            refine ⟨Or.inr ⟨hxb, hxa, hxT⟩, fun hxm ↦ hm_not_T (hxm ▸ hxT), hxbs⟩
        rw [hT_eq] at hrec
        exact hstep.reaches.trans hrec

/-- If every pair of distinct strings in a reachable nonempty pool `T` has overlap `0`, then
`GREEDY` can merge `T` down to a single string of length `totalLength T`. -/
theorem exists_greedyOutput_of_all_overlap_zero {k : ℕ} {S T : Finset (List α)}
    (hS : IsKInstance k S) (hreach : GreedyReaches S T) (hTne : T.Nonempty)
    (hzero : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → overlap x y = 0) :
    ∃ g : List α, GreedyReaches T {g} ∧ g.length = totalLength T := by
  classical
  induction hcard : T.card using Nat.strongRecOn generalizing T with
  | ind n ih =>
    by_cases h1 : T.card ≤ 1
    · have hcard1 : T.card = 1 := le_antisymm h1 (Finset.card_pos.mpr hTne)
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨g, GreedyReaches.refl {g}, (totalLength_singleton g).symm⟩
    · push Not at h1
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1
      set m := overlapMerge p q
      let T' := insert m ((T.erase p).erase q)
      have hstep : GreedyStep T T' := by
        rw [greedyStep_iff]
        refine ⟨p, hp, q, hq, hpq, fun p' hp' q' hq' hpq' ↦ ?_, fun x ↦ ?_⟩
        · rw [hzero p' hp' q' hq' hpq']; exact Nat.zero_le _
        · simp only [T', Finset.mem_insert, Finset.mem_erase]; tauto
      have hfreeT : IsSubstringFree T := hreach.isSubstringFree hS.isSubstringFree
      have hcard' : T'.card + 1 = T.card := (hstep.preserve_isSubstringFree hfreeT).2.1
      have hov0 : overlap p q = 0 := hzero p hp q hq hpq
      have htot_eq : totalLength T' = totalLength T := by
        have hm_not : m ∉ (T.erase p).erase q := by
          intro hm
          have hmT : m ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
          have hmp : m ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
          have hmq : m ≠ q := (Finset.mem_erase.mp hm).1
          have hfree' := isSubstringFree_iff.mp hfreeT
          have hlt := (overlap_lt_of_isInfix_overlapMerge (List.infix_refl m)
            (hfree' m hmT p hp hmp) (hfree' m hmT q hq hmq)).1
          have := hzero p hp m hmT (Ne.symm hmp)
          omega
        rw [GreedyStep.totalLength_eq hp hq hpq hm_not rfl, hov0, Nat.sub_zero]
      have hzero' : ∀ x ∈ T', ∀ y ∈ T', x ≠ y → overlap x y = 0 := by
        intro x hx y hy hxy
        have hfree' := isSubstringFree_iff.mp hfreeT
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · have hyT : y ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy')
            have hyq : y ≠ q := (Finset.mem_erase.mp hy').1
            rw [overlap_overlapMerge_left (hfree' q hq y hyT (Ne.symm hyq))]
            exact hzero q hq y hyT (Ne.symm hyq)
        · have hxT : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx')
          have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx')).1
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [overlap_overlapMerge_right (hfree' p hp x hxT (Ne.symm hxp))]
            exact hzero x hxT p hp hxp
          · have hyT : y ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy')
            exact hzero x hxT y hyT hxy
      obtain ⟨g, hreach', hlen⟩ := ih T'.card (by omega) (hreach.trans hstep.reaches)
        ⟨m, Finset.mem_insert_self m _⟩ hzero' rfl
      exact ⟨g, hstep.reaches.trans hreach', hlen.trans htot_eq⟩

/-- Asymptotic lower-bound helper: if `(a * t) / (b * t + c) ≤ R` for all `t ≥ 1` with `b > 0`,
then `a / b ≤ R`. -/
theorem div_le_of_forall_linear_div_le {a b c : ℕ} (hb : 0 < b) {R : ℝ}
    (h : ∀ t : ℕ, 1 ≤ t → ((a * t : ℕ) : ℝ) / ((b * t + c : ℕ) : ℝ) ≤ R) :
    (a : ℝ) / (b : ℝ) ≤ R := by
  by_contra hlt
  push Not at hlt
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hdiff_pos : (0 : ℝ) < (a : ℝ) - R * (b : ℝ) := by
    have := (lt_div_iff₀ hb_pos).mp hlt
    linarith
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt ((R * (c : ℝ)) / ((a : ℝ) - R * (b : ℝ)))
  let t : ℕ := max t₀ 1
  have ht1 : 1 ≤ t := le_max_right t₀ 1
  have ht_gt : (R * (c : ℝ)) / ((a : ℝ) - R * (b : ℝ)) < (t : ℝ) :=
    lt_of_lt_of_le ht₀ (by exact_mod_cast le_max_left t₀ 1)
  have hmul : R * (c : ℝ) < (t : ℝ) * ((a : ℝ) - R * (b : ℝ)) :=
    (div_lt_iff₀ hdiff_pos).mp ht_gt
  have hbt_pos : (0 : ℝ) < ((b * t + c : ℕ) : ℝ) := by
    have : 0 < b * t + c := by
      have : 0 < b * t := Nat.mul_pos hb (by omega)
      omega
    exact_mod_cast this
  have hle := (div_le_iff₀ hbt_pos).mp (h t ht1)
  push_cast at hle
  nlinarith

/-- Any merge of distinct strings achieving an upper bound `d` on pairwise overlaps in `T` is a
legal `GreedyStep`. -/
theorem greedyStep_of_overlap_eq [DecidableEq α] {T : Finset (List α)} {d : ℕ}
    {p q : List α} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (hmax : ∀ p' ∈ T, ∀ q' ∈ T, p' ≠ q' → overlap p' q' ≤ d) (hov : overlap p q = d) :
    GreedyStep T (insert (overlapMerge p q) ((T.erase p).erase q)) := by
  rw [greedyStep_iff]
  refine ⟨p, hp, q, hq, hpq, fun p' hp' q' hq' hpq' ↦ ?_, fun x ↦ ?_⟩
  · rw [hov]; exact hmax p' hp' q' hq' hpq'
  · simp only [Finset.mem_insert, Finset.mem_erase]; tauto

end Papers.arxiv_2608_20018
