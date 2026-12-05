module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Tsuruzono, Hiroki Arimura, Shunsuke
   Inenaga, "Output-Sensitive Construction of CDAWGs from BWT-Runs", arXiv:2607.01636,
   https://arxiv.org/abs/2607.01636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Papers.arxiv_2607_01636.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-!
# Marked Working Strings, Closure Commutativity, and BWT-Run Bounds

This module develops the properties of the marked working string `T = $S#` introduced in
Section 3 of `arXiv:2607.01636`:

* `IsMarkedString`: formal specification of `T = dollar :: S ++ [hash]` with fresh distinct
  sentinels `dollar` and `hash`, and `revDollar S dollar = S^R$`.
* Closure maximality and commutativity on repeated substrings of `T = $S#`:
  `isRightMaximal_rightClosure`, `isLeftMaximal_leftClosure`, `isMaximalRepeat_bothClosure`,
  `bothClosure_comm`, and `bothClosure_reverse`.
* Combinatorial bounds on maximal repeats and left extensions (`card_rightMaximal_lt_length`,
  `card_mrep_lt_length`, `eL_le_sq_length`), plus `bwtRuns` over `CslibFrontier`'s `bwtLast`.
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib.Algorithms.Lean.BurrowsWheeler Cslib.Algorithms.Lean.SuffixArray

section MarkedBasic

variable {α : Type*}

/-- `T = $S#` is a marked working string for `S` with fresh distinct sentinels `dollar` and `hash`.
Section 3 of `arXiv:2607.01636`. -/
structure IsMarkedString (S : List α) (dollar hash : α) (T : List α) : Prop where
  /-- The left sentinel `$` does not occur in `S`. -/
  dollar_not_mem : dollar ∉ S
  /-- The right sentinel `#` does not occur in `S`. -/
  hash_not_mem : hash ∉ S
  /-- The two sentinels `$` and `#` are distinct. -/
  dollar_ne_hash : dollar ≠ hash
  /-- `T` is formed by prepending `$` and appending `#` to `S`. -/
  eq_marked : T = dollar :: S ++ [hash]

/-- The target string `S^R$` whose CDAWG is constructed by Algorithm 1. -/
def revDollar (S : List α) (dollar : α) : List α :=
  S.reverse ++ [dollar]

/-- Unfolding identity for `revDollar`. -/
theorem revDollar_eq (S : List α) (dollar : α) : revDollar S dollar = S.reverse ++ [dollar] := by
  rfl

variable {S T : List α} {dollar hash : α}

/-- The length of `T = $S#` is `|S| + 2`. -/
theorem IsMarkedString.length_eq (h : IsMarkedString S dollar hash T) :
    T.length = S.length + 2 := by
  rw [h.eq_marked]; simp

/-- Every marked string `T = $S#` has length at least `2`. -/
theorem IsMarkedString.two_le_length (h : IsMarkedString S dollar hash T) :
    2 ≤ T.length := by
  rw [h.length_eq]; omega

/-- Every marked string `T = $S#` is non-empty. -/
theorem IsMarkedString.ne_nil (h : IsMarkedString S dollar hash T) : T ≠ [] := by
  have := h.two_le_length
  intro hnil; simp [hnil] at this

/-- Position `0` of `T = $S#` holds `dollar`. -/
theorem IsMarkedString.getElem_zero (h : IsMarkedString S dollar hash T) :
    T[0]'(by have := h.two_le_length; omega) = dollar := by
  rcases h with ⟨_, _, _, rfl⟩
  rfl

/-- The last position `T.length - 1` of `T = $S#` holds `hash`. -/
theorem IsMarkedString.getElem_last (h : IsMarkedString S dollar hash T) :
    T[T.length - 1]'(by have := h.two_le_length; omega) = hash := by
  rcases h with ⟨_, _, _, rfl⟩
  have hle : (dollar :: S).length ≤ (dollar :: S ++ [hash]).length - 1 := by simp
  rw [List.getElem_append_right hle]
  simp

/-- No position `i > 0` in `T = $S#` equals `dollar`. -/
theorem IsMarkedString.getElem_ne_dollar_of_pos (h : IsMarkedString S dollar hash T)
    {i : ℕ} (hi0 : 0 < i) (hi : i < T.length) : T[i]'hi ≠ dollar := by
  rcases h with ⟨hd, _, hne, rfl⟩
  cases i with
  | zero => omega
  | succ k =>
    simp only [List.cons_append, List.getElem_cons_succ]
    rcases lt_or_ge k S.length with hk | hk
    · rw [List.getElem_append_left hk]
      intro heq
      exact hd (heq ▸ List.getElem_mem hk)
    · have hk' : k = S.length := by simp at hi; omega
      subst hk'
      rw [List.getElem_append_right le_rfl]
      simpa using hne.symm

/-- No position `i < T.length - 1` in `T = $S#` equals `hash`. -/
theorem IsMarkedString.getElem_ne_hash_of_lt_last (h : IsMarkedString S dollar hash T)
    {i : ℕ} (hi : i < T.length - 1) : T[i]'(by omega) ≠ hash := by
  rcases h with ⟨_, hh, hne, rfl⟩
  cases i with
  | zero =>
    simp only [List.cons_append, List.getElem_cons_zero]
    exact hne
  | succ k =>
    simp only [List.cons_append, List.getElem_cons_succ]
    have hk : k < S.length := by simp at hi; omega
    rw [List.getElem_append_left hk]
    intro heq
    exact hh (heq ▸ List.getElem_mem hk)

/-- `T^R = #S^R$`. -/
theorem IsMarkedString.reverse_eq (h : IsMarkedString S dollar hash T) :
    T.reverse = hash :: revDollar S dollar := by
  rw [h.eq_marked, revDollar]
  simp

/-- The reversal of a marked string `$S#` is the marked string `#S^R$`. -/
theorem IsMarkedString.isMarkedString_reverse (h : IsMarkedString S dollar hash T) :
    IsMarkedString S.reverse hash dollar T.reverse where
  dollar_not_mem := by simpa using h.hash_not_mem
  hash_not_mem := by simpa using h.dollar_not_mem
  dollar_ne_hash := h.dollar_ne_hash.symm
  eq_marked := h.reverse_eq

end MarkedBasic

section MarkedClosures

variable {α : Type*} [DecidableEq α] {S T : List α} {dollar hash : α}

/-- `lChar T []` consists of all characters appearing in `T`. -/
theorem IsMarkedString.mem_lChar_nil (_h : IsMarkedString S dollar hash T) {a : α} :
    a ∈ lChar T [] ↔ a ∈ T := by
  rw [mem_lChar_iff]
  exact singleton_isSubstr_iff

/-- `rChar T []` consists of all characters appearing in `T`. -/
theorem IsMarkedString.mem_rChar_nil (_h : IsMarkedString S dollar hash T) {a : α} :
    a ∈ rChar T [] ↔ a ∈ T := by
  rw [mem_rChar_iff, List.nil_append]
  exact singleton_isSubstr_iff

/-- In a marked string `T = $S#`, the empty string `ε` is always a maximal repeat. -/
theorem IsMarkedString.isMaximalRepeat_nil (h : IsMarkedString S dollar hash T) :
    IsMaximalRepeat T [] := by
  have hd_mem : dollar ∈ T := by rw [h.eq_marked]; simp
  have hh_mem : hash ∈ T := by rw [h.eq_marked]; simp
  have hsub : ({dollar, hash} : Finset α) ⊆ lChar T [] := by
    intro a ha
    rw [h.mem_lChar_nil]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hsubR : ({dollar, hash} : Finset α) ⊆ rChar T [] := by
    intro a ha
    rw [h.mem_rChar_nil]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hcard : ({dollar, hash} : Finset α).card = 2 := Finset.card_pair h.dollar_ne_hash
  rw [isMaximalRepeat_iff, isLeftMaximal_iff, isRightMaximal_iff]
  exact ⟨⟨List.nil_infix, hcard ▸ Finset.card_le_card hsub⟩,
    ⟨List.nil_infix, hcard ▸ Finset.card_le_card hsubR⟩⟩

/-- In `T = $S#`, no non-empty repeated substring occurs at position `0`. -/
theorem IsMarkedString.pos_of_mem_startPositions_of_two_le_occ
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : w ≠ []) (hocc : 2 ≤ occ T w)
    {i : ℕ} (hi : i ∈ startPositions T w) : 0 < i := by
  by_contra h0
  have hi0 : i = 0 := by omega
  subst hi0
  have h1 : occ T w ≤ 1 := by
    rw [occ_eq_card_startPositions]
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    have hc0 : c = dollar := by
      have hpre := (mem_startPositions_iff.mp hi).2
      rw [List.drop_eq_getElem_cons (by have := h.two_le_length; omega),
        List.cons_prefix_cons] at hpre
      simpa [h.getElem_zero] using hpre.1
    have eq_zero : ∀ j, j ∈ startPositions T (c :: w') → j = 0 := by
      intro j hj
      have hjlt := startPositions_lt_length_of_ne_nil hj (List.cons_ne_nil c w')
      have hpre := (mem_startPositions_iff.mp hj).2
      rw [List.drop_eq_getElem_cons hjlt, List.cons_prefix_cons] at hpre
      by_contra hjpos
      exact h.getElem_ne_dollar_of_pos (by omega) hjlt (hpre.1.symm.trans hc0)
    exact (eq_zero j₁ hj₁).trans (eq_zero j₂ hj₂).symm
  omega

/-- In `T = $S#`, no non-empty repeated substring ends at `T.length`. -/
theorem IsMarkedString.end_lt_length_of_two_le_occ
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : w ≠ []) (hocc : 2 ≤ occ T w)
    {i : ℕ} (hi : i ∈ startPositions T w) : i + w.length < T.length := by
  have hlen := startPositions_le_length hi
  by_contra hge
  have heq : i + w.length = T.length := by omega
  have hrev := h.isMarkedString_reverse
  have h0 : 0 ∈ startPositions T.reverse w.reverse := by
    rw [mem_startPositions_reverse_iff]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Nat.sub_zero, ← heq]
    exact mem_startPositions_iff_add_mem_endPositions.mp hi
  have hpos := hrev.pos_of_mem_startPositions_of_two_le_occ
    (List.reverse_ne_nil_iff.mpr hw) (by rwa [occ_reverse]) h0
  omega

/-- For any repeated substring `x` of `T = $S#` (`occ_T(x) ≥ 2`), `rightClosure T x` is
right-maximal. -/
theorem IsMarkedString.isRightMaximal_rightClosure
    (h : IsMarkedString S dollar hash T) {x : List α} (hocc : 2 ≤ occ T x) :
    IsRightMaximal T (rightClosure T x) := by
  have hx : IsSubstr T x := isSubstr_iff_occ_pos.mpr (by omega)
  set q := rightClosure T x with hq_def
  have hq : IsSubstr T q := isSubstr_rightClosure hx
  have hocc_q_eq : occ T q = occ T x := occ_rightClosure hx
  have hocc_q : 2 ≤ occ T q := by omega
  rw [isRightMaximal_iff]
  refine ⟨hq, ?_⟩
  rcases eq_or_ne q [] with hnil | hne
  · rw [hnil]
    exact h.isMaximalRepeat_nil.rightMaximal.two_le_card
  · by_contra hlt
    have hcard : (rChar T q).card ≤ 1 := by omega
    obtain ⟨i₀, hi₀⟩ := isSubstr_iff_startPositions_nonempty.mp hq
    have hlt0 := h.end_lt_length_of_two_le_occ hne hocc_q hi₀
    set c := T[i₀ + q.length]'hlt0
    have hc_mem : c ∈ rChar T q := by
      rw [mem_rChar_iff]
      obtain ⟨r, hr⟩ := (mem_startPositions_iff.mp hi₀).2
      have hr_ne : r ≠ [] := by
        intro hnil'
        subst hnil'
        have := congrArg List.length hr
        simp only [List.append_nil, List.length_drop] at this
        omega
      obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr_ne
      have hbc : b = c := by
        have hget : (T.drop i₀)[q.length]'(by simp; omega) =
            (q ++ b :: r')[q.length]'(by simp) := by simp [hr]
        simpa [List.getElem_drop, c] using hget.symm
      subst hbc
      exact isSubstr_iff_startPositions_nonempty.mpr
        ⟨i₀, mem_startPositions_iff.mpr ⟨by omega, r', by simpa [List.append_assoc] using hr⟩⟩
    have hall : ∀ i ∈ startPositions T q,
        ∃ hi : i + q.length < T.length, T[i + q.length]'hi = c := by
      intro i hi
      have hlti := h.end_lt_length_of_two_le_occ hne hocc_q hi
      refine ⟨hlti, ?_⟩
      have hmem : T[i + q.length]'hlti ∈ rChar T q := by
        rw [mem_rChar_iff]
        obtain ⟨r, hr⟩ := (mem_startPositions_iff.mp hi).2
        have hr_ne : r ≠ [] := by
          intro hnil'
          subst hnil'
          have := congrArg List.length hr
          simp only [List.append_nil, List.length_drop] at this
          omega
        obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr_ne
        have hbc : b = T[i + q.length]'hlti := by
          have hget : (T.drop i)[q.length]'(by simp; omega) =
              (q ++ b :: r')[q.length]'(by simp) := by simp [hr]
          simpa [List.getElem_drop] using hget.symm
        subst hbc
        exact isSubstr_iff_startPositions_nonempty.mpr
          ⟨i, mem_startPositions_iff.mpr ⟨by omega, r', by simpa [List.append_assoc] using hr⟩⟩
      exact Finset.card_le_one.mp hcard _ hmem _ hc_mem
    have hsub : startPositions T q ⊆ startPositions T (q ++ [c]) := by
      intro i hi
      obtain ⟨hlti, heqc⟩ := hall i hi
      rw [mem_startPositions_iff] at hi ⊢
      obtain ⟨r, hr⟩ := hi.2
      have hr_ne : r ≠ [] := by
        intro hnil'
        subst hnil'
        have := congrArg List.length hr
        simp only [List.append_nil, List.length_drop] at this
        omega
      obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr_ne
      have hbc : b = c := by
        have hget : (T.drop i)[q.length]'(by simp; omega) =
            (q ++ b :: r')[q.length]'(by simp) := by simp [hr]
        simpa [List.getElem_drop, heqc] using hget.symm
      subst hbc
      exact ⟨hi.1, r', by simpa [List.append_assoc] using hr⟩
    have hocc_qc : occ T (q ++ [c]) = occ T x := by
      have h1 : occ T q ≤ occ T (q ++ [c]) := by
        rw [occ_eq_card_startPositions, occ_eq_card_startPositions]
        exact Finset.card_le_card hsub
      have h2 : occ T (q ++ [c]) ≤ occ T q := occ_le_of_prefix (List.prefix_append q [c])
      omega
    have hqc_sub : IsSubstr T (q ++ [c]) := mem_rChar_iff.mp hc_mem
    have hlen_le := length_le_length_rightClosure hx hqc_sub
      ((prefix_rightClosure hx).trans (List.prefix_append q [c])) hocc_qc
    rw [← hq_def] at hlen_le
    simp only [List.length_append, List.length_singleton] at hlen_le
    omega

/-- For any repeated substring `x` of `T = $S#` (`occ_T(x) ≥ 2`), `leftClosure T x` is
left-maximal. -/
theorem IsMarkedString.isLeftMaximal_leftClosure
    (h : IsMarkedString S dollar hash T) {x : List α} (hocc : 2 ≤ occ T x) :
    IsLeftMaximal T (leftClosure T x) := by
  have hx : IsSubstr T x := isSubstr_iff_occ_pos.mpr (by omega)
  have hrev := h.isMarkedString_reverse.isRightMaximal_rightClosure (x := x.reverse)
    (by rwa [occ_reverse])
  rw [rightClosure_reverse hx] at hrev
  exact isRightMaximal_reverse_iff.mp hrev

/-- For any repeated substring `x` of `T = $S#` (`occ_T(x) ≥ 2`), `bothClosure T x` is a
maximal repeat of `T` (Section 2, Preliminaries). -/
theorem IsMarkedString.isMaximalRepeat_bothClosure
    (h : IsMarkedString S dollar hash T) {x : List α} (hocc : 2 ≤ occ T x) :
    IsMaximalRepeat T (bothClosure T x) := by
  have hx : IsSubstr T x := isSubstr_iff_occ_pos.mpr (by omega)
  set q := rightClosure T x
  have hq : IsSubstr T q := isSubstr_rightClosure hx
  have hocc_q : 2 ≤ occ T q := by rwa [occ_rightClosure hx]
  have hrm_q : IsRightMaximal T q := h.isRightMaximal_rightClosure hocc
  have hlm_h : IsLeftMaximal T (leftClosure T q) := h.isLeftMaximal_leftClosure hocc_q
  have hrchar : rChar T (leftClosure T q) = rChar T q :=
    rChar_eq_of_endPositions_eq (endPositions_leftClosure hq)
  rw [bothClosure_eq, isMaximalRepeat_iff, isRightMaximal_iff]
  exact ⟨hlm_h, hlm_h.isSubstr, hrchar ▸ hrm_q.two_le_card⟩

/-- Left closure and right closure commute on every repeated substring `x` of `T = $S#`. -/
theorem IsMarkedString.bothClosure_comm
    (h : IsMarkedString S dollar hash T) {x : List α} (hocc : 2 ≤ occ T x) :
    leftClosure T (rightClosure T x) = rightClosure T (leftClosure T x) := by
  have hx : IsSubstr T x := isSubstr_iff_occ_pos.mpr (by omega)
  set q := rightClosure T x with hq_def
  set l := leftClosure T x with hl_def
  set h₁ := leftClosure T q with hh₁_def
  have hq : IsSubstr T q := isSubstr_rightClosure hx
  have hl : IsSubstr T l := isSubstr_leftClosure hx
  obtain ⟨y, hy⟩ := prefix_rightClosure hx
  rw [← hq_def] at hy
  obtain ⟨z, hz⟩ := suffix_leftClosure hq
  rw [← hh₁_def] at hz
  have hzx_sub : startPositions T x ⊆ (startPositions T (z ++ x)).image (· + z.length) := by
    intro i hi
    have hiq : i ∈ startPositions T q := (startPositions_rightClosure hx).symm ▸ hi
    have hj : i + q.length ∈ endPositions T q := mem_startPositions_iff_add_mem_endPositions.mp hiq
    have hjh : i + q.length ∈ endPositions T h₁ := (endPositions_leftClosure hq).symm ▸ hj
    have hge := endPositions_ge_length hjh
    have hih : i + q.length - h₁.length ∈ startPositions T h₁ := by
      rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]
      exact hjh
    have hlen_h : h₁.length = z.length + q.length := by
      have := congrArg List.length hz
      simpa [List.length_append] using this.symm
    have hih_eq : i + q.length - h₁.length = i - z.length := by omega
    have hiz : z.length ≤ i := by omega
    have hzx_pre : z ++ x <+: h₁ := by
      rw [← hz, ← hy]
      simp
    have hmem_zx : i - z.length ∈ startPositions T (z ++ x) :=
      startPositions_prefix_subset hzx_pre (hih_eq ▸ hih)
    exact Finset.mem_image.mpr ⟨i - z.length, hmem_zx, Nat.sub_add_cancel hiz⟩
  have hocc_zx : occ T (z ++ x) = occ T x := by
    have h1 : occ T x ≤ occ T (z ++ x) := by
      calc occ T x = (startPositions T x).card := occ_eq_card_startPositions T x
        _ ≤ ((startPositions T (z ++ x)).image (· + z.length)).card := Finset.card_le_card hzx_sub
        _ ≤ (startPositions T (z ++ x)).card := Finset.card_image_le
        _ = occ T (z ++ x) := (occ_eq_card_startPositions T _).symm
    exact le_antisymm (occ_le_of_suffix (List.suffix_append z x)) h1
  have hzx_isSub : IsSubstr T (z ++ x) := isSubstr_iff_occ_pos.mpr (by omega)
  have hzx_suf_l : z ++ x <:+ l :=
    suffix_leftClosure_of_mem hx hzx_isSub (List.suffix_append z x) hocc_zx
  obtain ⟨z', hz'⟩ := suffix_leftClosure hx
  rw [← hl_def] at hz'
  have hly_eq : l ++ y = z' ++ q := by rw [← hz', ← hy, List.append_assoc]
  have hly_sub : endPositions T q ⊆ endPositions T (z' ++ q) := by
    intro j hj
    have hge_q := endPositions_ge_length hj
    have hiq : j - q.length ∈ startPositions T q := by
      rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge_q]
      exact hj
    have hix : j - q.length ∈ startPositions T x := (startPositions_rightClosure hx) ▸ hiq
    have hjx : j - q.length + x.length ∈ endPositions T x :=
      mem_startPositions_iff_add_mem_endPositions.mp hix
    have hjl : j - q.length + x.length ∈ endPositions T l :=
      (endPositions_leftClosure hx).symm ▸ hjx
    have hge_l := endPositions_ge_length hjl
    have hil : j - q.length + x.length - l.length ∈ startPositions T l := by
      rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge_l]
      exact hjl
    have hlen_l : l.length = z'.length + x.length := by
      have := congrArg List.length hz'
      simpa [List.length_append] using this.symm
    have hlen_q : q.length = x.length + y.length := by
      have := congrArg List.length hy
      simpa [List.length_append] using this.symm
    have hz'le : z'.length ≤ j - q.length := by omega
    have hil_eq : j - q.length + x.length - l.length = j - q.length - z'.length := by omega
    have hil' : j - q.length - z'.length ∈ startPositions T l := hil_eq ▸ hil
    have hpre_l := (mem_startPositions_iff.mp hil').2
    have hpre_q := (mem_startPositions_iff.mp hiq).2
    have hdrop_eq : (T.drop (j - q.length - z'.length)).drop z'.length =
        T.drop (j - q.length) := by
      rw [List.drop_drop, Nat.sub_add_cancel hz'le]
    have hpre_z' : z' <+: T.drop (j - q.length - z'.length) :=
      (List.prefix_append z' x).trans (hz'.symm ▸ hpre_l)
    obtain ⟨r_q, hr_q⟩ := hpre_q
    have hpre_z'q : z' ++ q <+: T.drop (j - q.length - z'.length) := by
      obtain ⟨r', hr'⟩ := hpre_z'
      have hr'_eq : r' = T.drop (j - q.length) := by
        have := congrArg (List.drop z'.length) hr'
        rw [List.drop_left, hdrop_eq] at this
        exact this
      refine ⟨r_q, ?_⟩
      rw [List.append_assoc, hr_q, ← hr'_eq, hr']
    have hstart : j - q.length - z'.length ∈ startPositions T (z' ++ q) :=
      mem_startPositions_iff.mpr ⟨by have := (mem_startPositions_iff.mp hil').1; omega, hpre_z'q⟩
    have hend := mem_startPositions_iff_add_mem_endPositions.mp hstart
    have hadd : j - q.length - z'.length + (z' ++ q).length = j := by
      simp only [List.length_append]; omega
    rwa [hadd] at hend
  have hocc_z'q : occ T (z' ++ q) = occ T q := by
    have h1 : occ T q ≤ occ T (z' ++ q) := by
      rw [← card_endPositions_eq_occ, ← card_endPositions_eq_occ]
      exact Finset.card_le_card hly_sub
    exact le_antisymm (occ_le_of_suffix (List.suffix_append z' q)) h1
  have hz'q_sub : IsSubstr T (z' ++ q) := isSubstr_iff_occ_pos.mpr (by
    rw [hocc_z'q, occ_rightClosure hx]; omega)
  have hz'q_suf_h1 : z' ++ q <:+ h₁ :=
    suffix_leftClosure_of_mem hq hz'q_sub (List.suffix_append z' q) hocc_z'q
  have hlen_z' : z'.length ≤ z.length := by
    have hle := hz'q_suf_h1.length_le
    rw [← hz] at hle
    simp only [List.length_append] at hle
    omega
  have hlen_z : z.length ≤ z'.length := by
    have hle := hzx_suf_l.length_le
    rw [← hz'] at hle
    simp only [List.length_append] at hle
    omega
  have hz_eq : z' ++ q = h₁ := List.IsSuffix.eq_of_length hz'q_suf_h1 (by
    rw [← hz]; simp only [List.length_append]; omega)
  have hly_eq_h1 : l ++ y = h₁ := hly_eq.trans hz_eq
  have hrm_h1 : IsRightMaximal T h₁ := by
    have hrm := (h.isMaximalRepeat_bothClosure hocc).rightMaximal
    rwa [bothClosure_eq] at hrm
  have hocc_h1_l : occ T h₁ = occ T l := by
    rw [hh₁_def, occ_leftClosure hq, hq_def, occ_rightClosure hx, hl_def, occ_leftClosure hx]
  exact eq_rightClosure_of_isRightMaximal hl hrm_h1 (hly_eq_h1 ▸ List.prefix_append l y) hocc_h1_l

/-- Bidirectional closure commutes with string reversal on repeated substrings of `T = $S#`. -/
theorem IsMarkedString.bothClosure_reverse
    (h : IsMarkedString S dollar hash T) {x : List α} (hocc : 2 ≤ occ T x) :
    bothClosure T.reverse x.reverse = (bothClosure T x).reverse := by
  have hx : IsSubstr T x := isSubstr_iff_occ_pos.mpr (by omega)
  rw [bothClosure_eq, bothClosure_eq, rightClosure_reverse hx,
    leftClosure_reverse (isSubstr_leftClosure hx), ← h.bothClosure_comm hocc]

/-- Every maximal repeat `w` of `T = $S#` has `2 ≤ occ_T(w)`. -/
theorem IsMarkedString.two_le_occ_of_isMaximalRepeat
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : IsMaximalRepeat T w) :
    2 ≤ occ T w := by
  rcases eq_or_ne w [] with rfl | hne
  · rw [occ_nil]; have := h.two_le_length; omega
  · have h2 : 2 ≤ (rChar T w).card := hw.rightMaximal.two_le_card
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (rChar T w).card)
    obtain ⟨ia, hia⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp ha)
    obtain ⟨ib, hib⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp hb)
    have hia_w : ia ∈ startPositions T w :=
      startPositions_prefix_subset (List.prefix_append w [a]) hia
    have hib_w : ib ∈ startPositions T w :=
      startPositions_prefix_subset (List.prefix_append w [b]) hib
    have hne_pos : ia ≠ ib := by
      intro heq
      subst heq
      have h1 := (mem_startPositions_iff.mp hia).2
      have h2' := (mem_startPositions_iff.mp hib).2
      obtain ⟨r₁, hr₁⟩ := h1
      obtain ⟨r₂, hr₂⟩ := h2'
      have := hr₁.trans hr₂.symm
      rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at this
      exact hab (List.cons.inj this).1
    have hsub : ({ia, ib} : Finset ℕ) ⊆ startPositions T w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({ia, ib} : Finset ℕ).card := (Finset.card_pair hne_pos).symm
      _ ≤ (startPositions T w).card := Finset.card_le_card hsub
      _ = occ T w := (occ_eq_card_startPositions T w).symm

/-- Every marked string `T = $S#` satisfies `2 ≤ e_L(T)`. -/
theorem IsMarkedString.two_le_eL (h : IsMarkedString S dollar hash T) : 2 ≤ eL T := by
  have h1 : 1 ≤ (mrepFinset T).card :=
    Finset.card_pos.mpr ⟨[], mem_mrepFinset_iff.mpr h.isMaximalRepeat_nil⟩
  have h2 := two_mul_card_mrep_le_eL T
  omega

end MarkedClosures

/-! ## BWT-runs and combinatorial bounds using the suffix array -/

section BWTRunsAndBounds

variable {α : Type*}

/-- Number of maximal equal-letter runs in a list `L`. -/
def runCount [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: xs => (if a = b then 0 else 1) + runCount (b :: xs)

/-- Number `r` of equal-letter runs in the Burrows–Wheeler transform `BWT(T)`. -/
def bwtRuns [LinearOrder α] (T : List α) : ℕ :=
  runCount (bwtLast T)

/-- `runCount L ≤ L.length` for every list `L`. -/
theorem runCount_le_length [DecidableEq α] : ∀ L : List α, runCount L ≤ L.length
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: xs => by
    have ih := runCount_le_length (b :: xs)
    simp only [runCount, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- Every non-empty list has at least one run. -/
theorem one_le_runCount_of_ne_nil [DecidableEq α] : ∀ {L : List α}, L ≠ [] → 1 ≤ runCount L
  | [], h => (h rfl).elim
  | [_], _ => le_rfl
  | _ :: b :: xs, _ => by
    have ih := one_le_runCount_of_ne_nil (L := b :: xs) (List.cons_ne_nil b xs)
    simp only [runCount]
    split_ifs <;> omega

/-- Any list containing two distinct elements has at least two runs. -/
theorem two_le_runCount_of_exists_ne [DecidableEq α] :
    ∀ {L : List α} {a b : α}, a ∈ L → b ∈ L → a ≠ b → 2 ≤ runCount L
  | [], _, _, ha, _, _ => by simp at ha
  | [x], a, b, ha, hb, hab => by
    simp only [List.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  | x :: y :: xs, a, b, ha, hb, hab => by
    simp only [runCount]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Nat.zero_add]
      have ha' : a ∈ x :: xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact List.mem_cons_self
        · exact h
      have hb' : b ∈ x :: xs := by
        rcases List.mem_cons.mp hb with rfl | h
        · exact List.mem_cons_self
        · exact h
      exact two_le_runCount_of_exists_ne ha' hb' hab
    · simp only [hxy, ↓reduceIte]
      have h1 := one_le_runCount_of_ne_nil (L := y :: xs) (List.cons_ne_nil y xs)
      omega

/-- The number of BWT-runs of `T` is at most `T.length`. -/
theorem bwtRuns_le_length [LinearOrder α] (T : List α) : bwtRuns T ≤ T.length := by
  rw [bwtRuns, ← length_bwtLast T]
  exact runCount_le_length (bwtLast T)

/-- Every marked string `T = $S#` has at least `2` BWT-runs. -/
theorem IsMarkedString.two_le_bwtRuns [LinearOrder α] {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) : 2 ≤ bwtRuns T := by
  have hd : dollar ∈ bwtLast T := (bwtLast_perm T).mem_iff.mpr (by rw [h.eq_marked]; simp)
  have hh : hash ∈ bwtLast T := (bwtLast_perm T).mem_iff.mpr (by rw [h.eq_marked]; simp)
  exact two_le_runCount_of_exists_ne hd hh h.dollar_ne_hash

/-- Bound on right-maximal substrings of `T = $S#`: there are strictly fewer than `|T|`
right-maximal substrings (each maps to an index `r ∈ [1, |T|)` where `lcp[r] = |w|`). -/
theorem IsMarkedString.card_rightMaximal_lt_length [LinearOrder α] {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) :
    ((substrFinset T).filter (IsRightMaximal T)).card < T.length := by
  set sa := suffixArray T
  have hsa : IsSuffixArray T sa := isSuffixArray_suffixArray T
  have hsalen : sa.length = T.length := hsa.length_eq
  let f : ℕ → List α := fun r ↦
    if hr : 0 < r ∧ r < sa.length then
      (T.drop (sa[r]'hr.2)).take
        (List.lcpLen (T.drop (sa[r - 1]'(by omega))) (T.drop (sa[r]'hr.2)))
    else []
  have hex : ∀ w ∈ (substrFinset T).filter (IsRightMaximal T),
      ∃ r ∈ Finset.Ico 1 T.length, f r = w := by
    intro w hw
    have hrm : IsRightMaximal T w := (Finset.mem_filter.mp hw).2
    have h2card : 2 ≤ (rChar T w).card := hrm.two_le_card
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (rChar T w).card)
    obtain ⟨ia, hia⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp ha)
    obtain ⟨ib, hib⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp hb)
    have hia_lt : ia < T.length :=
      startPositions_lt_length_of_ne_nil hia
        (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a []))
    have hib_lt : ib < T.length :=
      startPositions_lt_length_of_ne_nil hib
        (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil b []))
    obtain ⟨ra, hra, hsa_ra⟩ := hsa.exists_getElem_eq hia_lt
    obtain ⟨rb, hrb, hsa_rb⟩ := hsa.exists_getElem_eq hib_lt
    have hpre_a : w ++ [a] <+: T.drop (sa[ra]'hra) := hsa_ra ▸ (mem_startPositions_iff.mp hia).2
    have hpre_b : w ++ [b] <+: T.drop (sa[rb]'hrb) := hsa_rb ▸ (mem_startPositions_iff.mp hib).2
    have hstep : ∀ (c₁ c₂ : α) (r₁ r₂ : ℕ) (hr₁ : r₁ < sa.length) (hr₂ : r₂ < sa.length),
        c₁ ≠ c₂ → r₁ < r₂ →
        w ++ [c₁] <+: T.drop (sa[r₁]'hr₁) → w ++ [c₂] <+: T.drop (sa[r₂]'hr₂) →
        ∃ r ∈ Finset.Ico 1 T.length, f r = w := by
      intro c₁ c₂ r₁ r₂ hr₁ hr₂ hcne hlt_r hp₁ hp₂
      have hlcp_12 : List.lcpLen (T.drop (sa[r₁]'hr₁)) (T.drop (sa[r₂]'hr₂)) = w.length := by
        have hge : w.length ≤ List.lcpLen (T.drop (sa[r₁]'hr₁)) (T.drop (sa[r₂]'hr₂)) := by
          rw [List.le_lcpLen_iff]
          have h1 := (List.prefix_append w [c₁]).trans hp₁
          have h2 := (List.prefix_append w [c₂]).trans hp₂
          exact ⟨h1.length_le, h2.length_le,
            (List.prefix_iff_eq_take.mp h1).symm.trans (List.prefix_iff_eq_take.mp h2)⟩
        have hle : ¬ w.length + 1 ≤
            List.lcpLen (T.drop (sa[r₁]'hr₁)) (T.drop (sa[r₂]'hr₂)) := by
          intro hsucc
          obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hsucc
          have h1_eq : (T.drop (sa[r₁]'hr₁)).take (w.length + 1) = w ++ [c₁] := by
            simpa [List.length_append] using (List.prefix_iff_eq_take.mp hp₁).symm
          have h2_eq : (T.drop (sa[r₂]'hr₂)).take (w.length + 1) = w ++ [c₂] := by
            simpa [List.length_append] using (List.prefix_iff_eq_take.mp hp₂).symm
          rw [h1_eq, h2_eq] at htake
          exact hcne (List.cons.inj (List.append_cancel_left htake)).1
        omega
      have hpre_mid : ∀ r (hr : r < sa.length), r₁ ≤ r → r ≤ r₂ → w <+: T.drop (sa[r]'hr) := by
        intro r hr h1 h2
        have hle1 : T.drop (sa[r₁]'hr₁) ≤ T.drop (sa[r]'hr) := by
          rcases eq_or_lt_of_le h1 with rfl | hlt1
          · exact le_rfl
          · exact (hsa.drop_lt_drop hlt1 hr).le
        have hle2 : T.drop (sa[r]'hr) ≤ T.drop (sa[r₂]'hr₂) := by
          rcases eq_or_lt_of_le h2 with rfl | hlt2
          · exact le_rfl
          · exact (hsa.drop_lt_drop hlt2 hr₂).le
        have hge := List.lcpLen_le_lcpLen_of_le_of_le_left hle1 hle2
        rw [hlcp_12] at hge
        obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hge
        have hwa := List.prefix_iff_eq_take.mp ((List.prefix_append w [c₁]).trans hp₁)
        rw [List.prefix_iff_eq_take]
        exact hwa.trans htake
      have hex_adj : ∃ r, ∃ (_ : r₁ < r), ∃ (_ : r ≤ r₂),
          List.lcpLen (T.drop (sa[r - 1]'(by omega))) (T.drop (sa[r]'(by omega))) = w.length := by
        by_contra hall
        push Not at hall
        have hge_all : ∀ k, (hkle : r₁ + k ≤ r₂) →
            (T.drop (sa[r₁]'hr₁)).take (w.length + 1) =
              (T.drop (sa[r₁ + k]'(by omega))).take (w.length + 1) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hkle
            have hk_prev := ih (by omega)
            have hne_w := hall (r₁ + k + 1) (by omega) (by omega)
            have hpre1 := hpre_mid (r₁ + k) (by omega) (by omega) (by omega)
            have hpre2 := hpre_mid (r₁ + k + 1) (by omega) (by omega) (by omega)
            have hlcp_ge : w.length ≤ List.lcpLen (T.drop (sa[r₁ + k]'(by omega)))
                (T.drop (sa[r₁ + k + 1]'(by omega))) := by
              rw [List.le_lcpLen_iff]
              exact ⟨hpre1.length_le, hpre2.length_le,
                (List.prefix_iff_eq_take.mp hpre1).symm.trans (List.prefix_iff_eq_take.mp hpre2)⟩
            have hlcp_gt : w.length + 1 ≤ List.lcpLen (T.drop (sa[r₁ + k]'(by omega)))
                (T.drop (sa[r₁ + k + 1]'(by omega))) := by
              have : r₁ + k + 1 - 1 = r₁ + k := by omega
              simp only [this] at hne_w
              omega
            exact hk_prev.trans (List.le_lcpLen_iff.mp hlcp_gt).2.2
        have hsame := hge_all (r₂ - r₁) (by omega)
        have hr2eq : r₁ + (r₂ - r₁) = r₂ := by omega
        simp only [hr2eq] at hsame
        have h1_eq : (T.drop (sa[r₁]'hr₁)).take (w.length + 1) = w ++ [c₁] := by
          simpa [List.length_append] using (List.prefix_iff_eq_take.mp hp₁).symm
        have h2_eq : (T.drop (sa[r₂]'hr₂)).take (w.length + 1) = w ++ [c₂] := by
          simpa [List.length_append] using (List.prefix_iff_eq_take.mp hp₂).symm
        rw [h1_eq, h2_eq] at hsame
        exact hcne (List.cons.inj (List.append_cancel_left hsame)).1
      obtain ⟨r, hr1', hr2', hlcp_r⟩ := hex_adj
      refine ⟨r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have hcond : 0 < r ∧ r < sa.length := ⟨by omega, by omega⟩
      dsimp only [f]
      rw [dite_eq_left hcond, hlcp_r]
      exact (List.prefix_iff_eq_take.mp (hpre_mid r (by omega) (by omega) hr2')).symm
    have hne_r : ra ≠ rb := by
      intro heq
      subst heq
      have h1 := List.prefix_iff_eq_take.mp hpre_a
      have h2 := List.prefix_iff_eq_take.mp hpre_b
      simp only [List.length_append, List.length_singleton] at h1 h2
      exact hab (List.cons.inj (List.append_cancel_left (h1.trans h2.symm))).1
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · exact hstep a b ra rb hra hrb hab hlt hpre_a hpre_b
    · exact hstep b a rb ra hrb hra hab.symm hgt hpre_b hpre_a
  have hsub : (substrFinset T).filter (IsRightMaximal T) ⊆ (Finset.Ico 1 T.length).image f := by
    intro w hw
    obtain ⟨r, hr, hfr⟩ := hex w hw
    exact Finset.mem_image.mpr ⟨r, hr, hfr⟩
  have hcard_le : ((substrFinset T).filter (IsRightMaximal T)).card ≤
      (Finset.Ico 1 T.length).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hico : (Finset.Ico 1 T.length).card = T.length - 1 := Nat.card_Ico 1 T.length
  have h2 := h.two_le_length
  omega

/-- Every marked string `T = $S#` has strictly fewer than `|T|` maximal repeats. -/
theorem IsMarkedString.card_mrep_lt_length [LinearOrder α] {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) : (mrepFinset T).card < T.length := by
  have hsub : mrepFinset T ⊆ (substrFinset T).filter (IsRightMaximal T) := by
    intro w hw
    have hmr := mem_mrepFinset_iff.mp hw
    exact Finset.mem_filter.mpr ⟨mem_substrFinset_iff.mpr hmr.isSubstr, hmr.rightMaximal⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) h.card_rightMaximal_lt_length

/-- `e_L(T) ≤ |T|^2` for every marked string `T = $S#`. -/
theorem IsMarkedString.eL_le_sq_length [LinearOrder α] {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) : eL T ≤ T.length * T.length := by
  calc eL T = ∑ w ∈ mrepFinset T, (lChar T w).card := eL_eq_sum T
    _ ≤ ∑ _w ∈ mrepFinset T, T.length := Finset.sum_le_sum fun w _ ↦ card_lChar_le_length T w
    _ = (mrepFinset T).card * T.length := Finset.sum_const_nat (fun _ _ ↦ rfl)
    _ ≤ T.length * T.length := Nat.mul_le_mul_right T.length (le_of_lt h.card_mrep_lt_length)

end BWTRunsAndBounds

end Papers.arxiv_2607_01636
