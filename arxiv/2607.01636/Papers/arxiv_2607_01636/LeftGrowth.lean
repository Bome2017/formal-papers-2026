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

public import Papers.arxiv_2607_01636.SuffixBWT
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-!
# Right-Closure Depth, Valid Left-Growth Test, and Bidirectional Closure Intervals

This module formalizes Section 4.1–4.2 of `arXiv:2607.01636`:

* `rightClosure_lce_spec`: `|rightClosure T x| = LCE(SA[L], SA[R])` for non-singleton intervals.
* `leftShiftBounds` and `ValidLeftGrowth` (`Valid(L, R, m, d)`).
* **Lemma 1** (`lem:valid-left-growth`, `validLeftGrowth_iff`).
* **Corollary 1** (`cor:left-closure-search`, `leftClosure_search_spec`).
* **Lemma 2** (`lem:closure`, `closure_interval_spec`).
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib.Algorithms.Lean.BurrowsWheeler Cslib.Algorithms.Lean.SuffixArray

section LeftGrowth

variable {α : Type*} [LinearOrder α]

private theorem append_left_lt_of_lt {z u v : List α} (h : u < v) : z ++ u < z ++ v := by
  induction z with
  | nil => exact h
  | cons a z ih => exact List.Lex.cons ih

/-- On `T = $S#`, for any substring `x` with non-singleton SA interval `[L, R]` (`L < R`), the
right-closure `q = rightClosure T x` has length `LCE(SA[L], SA[R])` and SA interval `[L, R]`. -/
theorem IsMarkedString.rightClosure_lce_spec {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) {x : List α} {L R : ℕ}
    (hrng : IsSARange T x L R) (hLR : L < R) :
    (rightClosure T x).length =
        lce T
          ((suffixArray T)[L]'(by
            rw [length_suffixArray]; have := (isSARange_iff.mp hrng).2.1; omega))
          ((suffixArray T)[R]'(by
            rw [length_suffixArray]; have := (isSARange_iff.mp hrng).2.1; omega)) ∧
      IsSARange T (rightClosure T x) L R := by
  obtain ⟨_, hR, hrange⟩ := isSARange_iff.mp hrng
  have hsa := isSuffixArray_suffixArray T
  have hsalen := hsa.length_eq
  have hL_sa : L < (suffixArray T).length := by omega
  have hR_sa : R < (suffixArray T).length := by omega
  set iL := (suffixArray T)[L]'hL_sa
  set iR := (suffixArray T)[R]'hR_sa
  set m := lce T iL iR with hm_def
  set q := (T.drop iL).take m
  have hm_lcp : m = List.lcpLen (T.drop iL) (T.drop iR) := lce_eq T iL iR
  have hpreL : x <+: T.drop iL := (hrange L hL_sa).mpr ⟨le_rfl, hLR.le⟩
  have hpreR : x <+: T.drop iR := (hrange R hR_sa).mpr ⟨hLR.le, le_rfl⟩
  have hx_le_m : x.length ≤ m := by
    rw [hm_lcp, List.le_lcpLen_iff]
    exact ⟨hpreL.length_le, hpreR.length_le,
      (List.prefix_iff_eq_take.mp hpreL).symm.trans (List.prefix_iff_eq_take.mp hpreR)⟩
  have hiL_lt : iL < T.length := hsa.getElem_lt hL_sa
  have hiR_lt : iR < T.length := hsa.getElem_lt hR_sa
  have hne_i : iL ≠ iR := fun heq ↦
    (ne_of_lt hLR) ((hsa.getElem_eq_getElem_iff hL_sa hR_sa).mp heq)
  have hm_lt := h.lcpLen_drop_lt hiL_lt hiR_lt hne_i
  have hm_lt_L : m < (T.drop iL).length := hm_lcp ▸ hm_lt.1
  have hm_lt_R : m < (T.drop iR).length := hm_lcp ▸ hm_lt.2
  have hq_len : q.length = m := List.length_take_of_le hm_lt_L.le
  have hxq : x <+: q := by
    rw [List.prefix_iff_eq_take, List.take_take, Nat.min_eq_left hx_le_m]
    exact List.prefix_iff_eq_take.mp hpreL
  have htake_LR : (T.drop iL).take m = (T.drop iR).take m :=
    (List.le_lcpLen_iff.mp hm_lcp.le).2.2
  have hq_pre_L : q <+: T.drop iL := List.take_prefix m (T.drop iL)
  have hq_pre_R : q <+: T.drop iR := by
    change (T.drop iL).take m <+: T.drop iR
    rw [htake_LR]
    exact List.take_prefix m (T.drop iR)
  have hq_rng : IsSARange T q L R := by
    rw [isSARange_iff]
    refine ⟨hLR.le, hR, fun r hr ↦ ?_⟩
    constructor
    · intro hpre
      exact (hrange r hr).mp (hxq.trans hpre)
    · rintro ⟨h1, h2⟩
      have hle1 : T.drop iL ≤ T.drop ((suffixArray T)[r]'hr) := by
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact le_rfl
        · exact (hsa.drop_lt_drop hlt hr).le
      have hle2 : T.drop ((suffixArray T)[r]'hr) ≤ T.drop iR := by
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact le_rfl
        · exact (hsa.drop_lt_drop hlt hR_sa).le
      exact List.IsPrefix.of_prefix_of_le_of_le hq_pre_L hq_pre_R hle1 hle2
  have hne_char : (T.drop iL)[m]'hm_lt_L ≠ (T.drop iR)[m]'hm_lt_R := by
    intro heq
    have hsucc : m + 1 ≤ List.lcpLen (T.drop iL) (T.drop iR) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by omega, by omega, ?_⟩
      rw [List.take_add_one, List.take_add_one, htake_LR,
        List.getElem?_eq_getElem hm_lt_L, List.getElem?_eq_getElem hm_lt_R, heq]
    omega
  have hmem_cL : (T.drop iL)[m]'hm_lt_L ∈ rChar T q := by
    rw [mem_rChar_iff]
    refine isSubstr_iff_startPositions_nonempty.mpr ⟨iL, mem_startPositions_iff.mpr ⟨hiL_lt.le, ?_⟩⟩
    rw [List.prefix_iff_eq_take, List.length_append, List.length_singleton, hq_len,
      List.take_add_one, List.getElem?_eq_getElem hm_lt_L, Option.toList_some]
  have hmem_cR : (T.drop iR)[m]'hm_lt_R ∈ rChar T q := by
    rw [mem_rChar_iff]
    refine isSubstr_iff_startPositions_nonempty.mpr ⟨iR, mem_startPositions_iff.mpr ⟨hiR_lt.le, ?_⟩⟩
    rw [List.prefix_iff_eq_take, List.length_append, List.length_singleton, hq_len,
      List.take_add_one, List.getElem?_eq_getElem hm_lt_R, Option.toList_some]
    simp only [q, htake_LR]
  have hq_sub : IsSubstr T q :=
    isSubstr_iff_startPositions_nonempty.mpr ⟨iL, mem_startPositions_iff.mpr ⟨hiL_lt.le, hq_pre_L⟩⟩
  have hrm_q : IsRightMaximal T q := by
    rw [isRightMaximal_iff]
    refine ⟨hq_sub, ?_⟩
    have hpair : ({(T.drop iL)[m]'hm_lt_L, (T.drop iR)[m]'hm_lt_R} : Finset α) ⊆ rChar T q := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption
    calc 2 = ({(T.drop iL)[m]'hm_lt_L, (T.drop iR)[m]'hm_lt_R} : Finset α).card :=
          (Finset.card_pair hne_char).symm
      _ ≤ (rChar T q).card := Finset.card_le_card hpair
  have hx_sub : IsSubstr T x :=
    isSubstr_iff_startPositions_nonempty.mpr ⟨iL, mem_startPositions_iff.mpr ⟨hiL_lt.le, hpreL⟩⟩
  have hocc_eq : occ T q = occ T x := by
    rcases eq_or_ne x [] with rfl | hxne
    · have hnil := isSARange_nil h.ne_nil
      obtain ⟨rfl, rfl⟩ := isSARange_unique hrng hnil
      have hm0 : m = 0 := by
        by_contra hm_pos
        have h1 : 1 ≤ List.lcpLen (T.drop iL) (T.drop iR) := by omega
        have hall_eq : ∀ r (hr : r < (suffixArray T).length),
            (T.drop ((suffixArray T)[r]'hr)).take 1 = (T.drop iL).take 1 := by
          intro r hr
          have hle1 : T.drop iL ≤ T.drop ((suffixArray T)[r]'hr) := by
            rcases Nat.eq_zero_or_pos r with rfl | hpos
            · exact le_rfl
            · exact (hsa.drop_lt_drop hpos hr).le
          have hle2 : T.drop ((suffixArray T)[r]'hr) ≤ T.drop iR := by
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt (by omega : r < T.length)) with heq | hlt
            · simp only [iR, heq]; exact le_rfl
            · exact (hsa.drop_lt_drop hlt hR_sa).le
          have hge := List.lcpLen_le_lcpLen_of_le_of_le_left hle1 hle2
          exact (List.le_lcpLen_iff.mp (h1.trans hge)).2.2.symm
        obtain ⟨r0, hr0, hsr0⟩ :=
          hsa.exists_getElem_eq (by have := h.two_le_length; omega : 0 < T.length)
        obtain ⟨rl, hrl, hsrl⟩ :=
          hsa.exists_getElem_eq (by have := h.two_le_length; omega : T.length - 1 < T.length)
        have hsame := (hall_eq r0 hr0).trans (hall_eq rl hrl).symm
        rw [hsr0, hsrl, List.drop_zero,
          List.drop_eq_getElem_cons (by have := h.two_le_length; omega), h.getElem_last] at hsame
        have htake_0 : T.take 1 = [dollar] := by
          rw [List.take_one, List.head?_eq_getElem?,
            List.getElem?_eq_getElem (by have := h.two_le_length; omega), h.getElem_zero]
          rfl
        rw [htake_0, List.take_succ_cons, List.take_zero] at hsame
        exact h.dollar_ne_hash (List.cons.inj hsame).1
      have hqnil : q = [] := by simp [q, hm0]
      rw [hqnil]
    · have hqne : q ≠ [] := by
        intro hnil
        have := hxq.length_le
        rw [hnil, List.length_nil] at this
        exact hxne (List.eq_nil_of_length_eq_zero (by omega))
      rw [occ_eq_range_width hqne hq_rng, occ_eq_range_width hxne hrng]
  have hrc_eq : q = rightClosure T x := eq_rightClosure_of_isRightMaximal hx_sub hrm_q hxq hocc_eq
  rw [← hrc_eq]
  exact ⟨hq_len, hq_rng⟩

/-- Shifted suffix-array endpoints `(α_d, β_d)` obtained by shifting `SA[L]` and `SA[R]` left by
`d` characters (Section 4.2). -/
def leftShiftBounds (T : List α) (L R d : ℕ) : ℕ × ℕ :=
  let sa := suffixArray T
  let i_d := sa[L]! - d
  let j_d := sa[R]! - d
  (min (isa T i_d) (isa T j_d), max (isa T i_d) (isa T j_d))

/-- Explicit coordinate formula for `leftShiftBounds`. -/
theorem leftShiftBounds_eq (T : List α) (L R d : ℕ) :
    leftShiftBounds T L R d =
      (min (isa T ((suffixArray T)[L]! - d)) (isa T ((suffixArray T)[R]! - d)),
       max (isa T ((suffixArray T)[L]! - d)) (isa T ((suffixArray T)[R]! - d))) := by rfl

/-- Predicate `Valid(L, R, m, d)` of Section 4.2 (`arXiv:2607.01636`, L241-247). -/
def ValidLeftGrowth (T : List α) (L R m d : ℕ) : Prop :=
  ∃ hL : L < (suffixArray T).length, ∃ hR : R < (suffixArray T).length,
    d ≤ (suffixArray T)[L]'hL ∧ d ≤ (suffixArray T)[R]'hR ∧
      let i_d := (suffixArray T)[L]'hL - d
      let j_d := (suffixArray T)[R]'hR - d
      let α_d := min (isa T i_d) (isa T j_d)
      let β_d := max (isa T i_d) (isa T j_d)
      m + d ≤ lce T ((suffixArray T)[α_d]!) ((suffixArray T)[β_d]!) ∧ β_d - α_d = R - L

/-- Characterization of `ValidLeftGrowth` in terms of suffix-array bounds and LCE. -/
theorem validLeftGrowth_iff_bounds {T : List α} {L R m d : ℕ} :
    ValidLeftGrowth T L R m d ↔
      ∃ hL : L < (suffixArray T).length, ∃ hR : R < (suffixArray T).length,
        d ≤ (suffixArray T)[L]'hL ∧ d ≤ (suffixArray T)[R]'hR ∧
          let i_d := (suffixArray T)[L]'hL - d
          let j_d := (suffixArray T)[R]'hR - d
          let α_d := min (isa T i_d) (isa T j_d)
          let β_d := max (isa T i_d) (isa T j_d)
          m + d ≤ lce T ((suffixArray T)[α_d]!) ((suffixArray T)[β_d]!) ∧ β_d - α_d = R - L :=
  by rfl

/-- Common length-`d` left extension property of all occurrences of `q` in `T`. -/
def AllOccsExtendLeftBy (T q : List α) (d : ℕ) (z : List α) : Prop :=
  z.length = d ∧ ∀ i ∈ startPositions T q, d ≤ i ∧ z ++ q <+: T.drop (i - d)

/-- **Lemma 1**: For every non-empty substring `q` of `T` with
suffix-array interval `[L, R]` (`L < R`), `m = |q|`, and every `d ≥ 0`:
1. `ValidLeftGrowth T L R m d` holds iff all occurrences of `q` can be extended by the same
   length-`d` string `z` to the left.
2. Whenever `z` witnesses this common length-`d` left extension, `z ++ q` has suffix-array
   interval `[α_d, β_d] = leftShiftBounds T L R d`. -/
theorem validLeftGrowth_iff {T q : List α} (hq : q ≠ []) {L R : ℕ}
    (hrng : IsSARange T q L R) (hLR : L < R) (d : ℕ) :
    (ValidLeftGrowth T L R q.length d ↔ ∃ z : List α, AllOccsExtendLeftBy T q d z) ∧
      (∀ z : List α, AllOccsExtendLeftBy T q d z →
        IsSARange T (z ++ q) (leftShiftBounds T L R d).1 (leftShiftBounds T L R d).2) := by
  obtain ⟨_, hR, hrange⟩ := isSARange_iff.mp hrng
  have hsa := isSuffixArray_suffixArray T
  have hsalen := hsa.length_eq
  have hL_sa : L < (suffixArray T).length := by omega
  have hR_sa : R < (suffixArray T).length := by omega
  have hq_pos : 0 < q.length := List.length_pos_iff.mpr hq
  have hocc_q : occ T q = R - L + 1 := occ_eq_range_width hq hrng
  have hconv : ∀ z : List α, AllOccsExtendLeftBy T q d z →
      IsSARange T (z ++ q) (leftShiftBounds T L R d).1 (leftShiftBounds T L R d).2 ∧
        ValidLeftGrowth T L R q.length d := by
    intro z ⟨hzlen, hall⟩
    have hstartL : (suffixArray T)[L]'hL_sa ∈ startPositions T q :=
      mem_startPositions_iff.mpr ⟨(hsa.getElem_lt hL_sa).le, (hrange L hL_sa).mpr ⟨le_rfl, hLR.le⟩⟩
    have hstartR : (suffixArray T)[R]'hR_sa ∈ startPositions T q :=
      mem_startPositions_iff.mpr ⟨(hsa.getElem_lt hR_sa).le, (hrange R hR_sa).mpr ⟨hLR.le, le_rfl⟩⟩
    have hdL : d ≤ (suffixArray T)[L]'hL_sa := (hall _ hstartL).1
    have hdR : d ≤ (suffixArray T)[R]'hR_sa := (hall _ hstartR).1
    set i_d := (suffixArray T)[L]'hL_sa - d with hi_d_def
    set j_d := (suffixArray T)[R]'hR_sa - d with hj_d_def
    have hi_lt : i_d < T.length := by have := hsa.getElem_lt hL_sa; omega
    have hj_lt : j_d < T.length := by have := hsa.getElem_lt hR_sa; omega
    have hdrop_shift : ∀ r (hr : r < (suffixArray T).length), L ≤ r → r ≤ R →
        d ≤ (suffixArray T)[r]'hr ∧
          T.drop ((suffixArray T)[r]'hr - d) = z ++ T.drop ((suffixArray T)[r]'hr) := by
      intro r hr hr1 hr2
      have hsr : (suffixArray T)[r]'hr ∈ startPositions T q :=
        mem_startPositions_iff.mpr ⟨(hsa.getElem_lt hr).le, (hrange r hr).mpr ⟨hr1, hr2⟩⟩
      obtain ⟨hdr, hpre⟩ := hall _ hsr
      refine ⟨hdr, ?_⟩
      have htake : (T.drop ((suffixArray T)[r]'hr - d)).take z.length = z :=
        (List.prefix_iff_eq_take.mp ((List.prefix_append z q).trans hpre)).symm
      have hdrop : (T.drop ((suffixArray T)[r]'hr - d)).drop z.length =
          T.drop ((suffixArray T)[r]'hr) := by
        rw [List.drop_drop, hzlen, Nat.sub_add_cancel hdr]
      calc T.drop ((suffixArray T)[r]'hr - d)
          = (T.drop ((suffixArray T)[r]'hr - d)).take z.length ++
              (T.drop ((suffixArray T)[r]'hr - d)).drop z.length :=
            (List.take_append_drop _ _).symm
        _ = z ++ T.drop ((suffixArray T)[r]'hr) := by rw [htake, hdrop]
    have hisa_mono : ∀ r₁ r₂ (hr₁ : r₁ < (suffixArray T).length)
        (hr₂ : r₂ < (suffixArray T).length),
        L ≤ r₁ → r₁ < r₂ → r₂ ≤ R →
        isa T ((suffixArray T)[r₁]'hr₁ - d) < isa T ((suffixArray T)[r₂]'hr₂ - d) := by
      intro r₁ r₂ hr₁ hr₂ h1 h12 h2
      have hlt1 : (suffixArray T)[r₁]'hr₁ - d < T.length := by have := hsa.getElem_lt hr₁; omega
      have hlt2 : (suffixArray T)[r₂]'hr₂ - d < T.length := by have := hsa.getElem_lt hr₂; omega
      rw [isa_lt_isa_iff_drop_lt hlt1 hlt2, (hdrop_shift r₁ hr₁ h1 (by omega)).2,
        (hdrop_shift r₂ hr₂ (by omega) h2).2]
      exact append_left_lt_of_lt (hsa.drop_lt_drop h12 hr₂)
    have hij_lt : isa T i_d < isa T j_d := hisa_mono L R hL_sa hR_sa le_rfl hLR le_rfl
    have hbounds : leftShiftBounds T L R d = (isa T i_d, isa T j_d) := by
      simp only [leftShiftBounds, getElem!_pos (suffixArray T) L hL_sa,
        getElem!_pos (suffixArray T) R hR_sa]
      exact Prod.ext (Nat.min_eq_left hij_lt.le) (Nat.max_eq_right hij_lt.le)
    have hzq_rng : IsSARange T (z ++ q) (isa T i_d) (isa T j_d) := by
      have hpre_i : z ++ q <+: T.drop ((suffixArray T)[isa T i_d]'(by
          rw [hsalen]; exact isa_lt hi_lt)) := by
        rw [getElem_suffixArray_isa hi_lt]; exact (hall _ hstartL).2
      have hpre_j : z ++ q <+: T.drop ((suffixArray T)[isa T j_d]'(by
          rw [hsalen]; exact isa_lt hj_lt)) := by
        rw [getElem_suffixArray_isa hj_lt]; exact (hall _ hstartR).2
      rw [isSARange_iff]
      refine ⟨hij_lt.le, isa_lt hj_lt, fun r' hr' ↦ ?_⟩
      constructor
      · intro hpre
        have hlen := hpre.length_le
        simp only [List.length_append, List.length_drop] at hlen
        have hadd_lt : (suffixArray T)[r']'hr' + d < T.length := by omega
        obtain ⟨r, hr, hsar⟩ := hsa.exists_getElem_eq hadd_lt
        have hq_pre : q <+: T.drop ((suffixArray T)[r]'hr) := by
          rw [hsar]
          obtain ⟨rest, hrest⟩ := hpre
          refine ⟨rest, ?_⟩
          have hdrop := congrArg (List.drop z.length) hrest
          rw [List.drop_drop, List.append_assoc, List.drop_left, hzlen] at hdrop
          exact hdrop
        have hr_in : L ≤ r ∧ r ≤ R := (hrange r hr).mp hq_pre
        have hr'_eq : r' = isa T ((suffixArray T)[r]'hr - d) := by
          rw [hsar, Nat.add_sub_cancel, isa_getElem_suffixArray hr']
        rw [hr'_eq]
        constructor
        · rcases eq_or_lt_of_le hr_in.1 with rfl | hlt
          · exact le_rfl
          · exact (hisa_mono L r hL_sa hr le_rfl hlt hr_in.2).le
        · rcases eq_or_lt_of_le hr_in.2 with rfl | hlt
          · exact le_rfl
          · exact (hisa_mono r R hr hR_sa hr_in.1 hlt le_rfl).le
      · rintro ⟨h1, h2⟩
        have hle1 : T.drop ((suffixArray T)[isa T i_d]'(by rw [hsalen]; exact isa_lt hi_lt)) ≤
            T.drop ((suffixArray T)[r']'hr') := by
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact le_rfl
          · exact (hsa.drop_lt_drop hlt hr').le
        have hle2 : T.drop ((suffixArray T)[r']'hr') ≤
            T.drop ((suffixArray T)[isa T j_d]'(by rw [hsalen]; exact isa_lt hj_lt)) := by
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact le_rfl
          · exact (hsa.drop_lt_drop hlt (by rw [hsalen]; exact isa_lt hj_lt)).le
        exact List.IsPrefix.of_prefix_of_le_of_le hpre_i hpre_j hle1 hle2
    have hzq_ne : z ++ q ≠ [] := List.append_ne_nil_of_right_ne_nil z hq
    have hocc_zq : occ T (z ++ q) = occ T q := by
      have h1 : occ T q ≤ occ T (z ++ q) := by
        rw [occ_eq_card_startPositions, occ_eq_card_startPositions]
        have hsub : startPositions T q ⊆ (startPositions T (z ++ q)).image (· + d) := by
          intro i hi
          obtain ⟨hdi, hpre⟩ := hall i hi
          have hmem : i - d ∈ startPositions T (z ++ q) :=
            mem_startPositions_iff.mpr ⟨by have := (mem_startPositions_iff.mp hi).1; omega, hpre⟩
          exact Finset.mem_image.mpr ⟨i - d, hmem, Nat.sub_add_cancel hdi⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      exact le_antisymm (occ_le_of_suffix (List.suffix_append z q)) h1
    have hwidth_zq := occ_eq_range_width hzq_ne hzq_rng
    have hdiff : isa T j_d - isa T i_d = R - L := by omega
    have hlce_ge : q.length + d ≤ lce T i_d j_d := by
      rw [lce_eq, List.le_lcpLen_iff]
      have h1 : z ++ q <+: T.drop i_d := (hall _ hstartL).2
      have h2 : z ++ q <+: T.drop j_d := (hall _ hstartR).2
      have hlen_zq : (z ++ q).length = q.length + d := by simp [hzlen]; omega
      have hlen1 : q.length + d ≤ (T.drop i_d).length := hlen_zq ▸ h1.length_le
      have hlen2 : q.length + d ≤ (T.drop j_d).length := hlen_zq ▸ h2.length_le
      exact ⟨hlen1, hlen2, by
        rw [← hlen_zq, ← List.prefix_iff_eq_take.mp h1, ← List.prefix_iff_eq_take.mp h2]⟩
    refine ⟨by simpa only [hbounds] using hzq_rng, hL_sa, hR_sa, hdL, hdR, ?_⟩
    dsimp only
    rw [← hi_d_def, ← hj_d_def, Nat.min_eq_left hij_lt.le, Nat.max_eq_right hij_lt.le,
      getElem!_pos (suffixArray T) (isa T i_d) (by rw [hsalen]; exact isa_lt hi_lt),
      getElem!_pos (suffixArray T) (isa T j_d) (by rw [hsalen]; exact isa_lt hj_lt),
      getElem_suffixArray_isa hi_lt, getElem_suffixArray_isa hj_lt]
    exact ⟨hlce_ge, hdiff⟩
  refine ⟨⟨?_, fun ⟨z, hz⟩ ↦ (hconv z hz).2⟩, fun z hz ↦ (hconv z hz).1⟩
  rintro ⟨hL', hR', hdL, hdR, hlce, hdiff⟩
  set i_d := (suffixArray T)[L]'hL' - d
  set j_d := (suffixArray T)[R]'hR' - d
  set α_d := min (isa T i_d) (isa T j_d)
  set β_d := max (isa T i_d) (isa T j_d)
  have hi_lt : i_d < T.length := by have := hsa.getElem_lt hL'; omega
  have hj_lt : j_d < T.length := by have := hsa.getElem_lt hR'; omega
  have hα_lt : α_d < (suffixArray T).length := by
    rw [hsalen]; exact min_lt_iff.mpr (Or.inl (isa_lt hi_lt))
  have hβ_lt : β_d < (suffixArray T).length := by
    rw [hsalen]; exact max_lt (isa_lt hi_lt) (isa_lt hj_lt)
  have hαβ : α_d ≤ β_d := le_trans (min_le_left _ _) (le_max_left _ _)
  rw [getElem!_pos (suffixArray T) α_d hα_lt, getElem!_pos (suffixArray T) β_d hβ_lt,
    lce_eq] at hlce
  set x := (T.drop ((suffixArray T)[α_d]'hα_lt)).take (q.length + d)
  have hx_len : x.length = q.length + d :=
    List.length_take_of_le (List.le_lcpLen_iff.mp hlce).1
  have hx_drop : x.drop d = q := by
    have hsa_α : (suffixArray T)[α_d]'hα_lt = i_d ∨ (suffixArray T)[α_d]'hα_lt = j_d := by
      rcases min_choice (isa T i_d) (isa T j_d) with hmin | hmin
      · left; simp only [α_d, hmin, getElem_suffixArray_isa hi_lt]
      · right; simp only [α_d, hmin, getElem_suffixArray_isa hj_lt]
    have hadd : (suffixArray T)[α_d]'hα_lt + d = (suffixArray T)[L]'hL' ∨
        (suffixArray T)[α_d]'hα_lt + d = (suffixArray T)[R]'hR' := by
      rcases hsa_α with heq | heq
      · left; rw [heq]; exact Nat.sub_add_cancel hdL
      · right; rw [heq]; exact Nat.sub_add_cancel hdR
    have hpre_q : q <+: T.drop ((suffixArray T)[α_d]'hα_lt + d) := by
      rcases hadd with heq | heq
      · rw [heq]; exact (hrange L hL').mpr ⟨le_rfl, hLR.le⟩
      · rw [heq]; exact (hrange R hR').mpr ⟨hLR.le, le_rfl⟩
    rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel]
    exact (List.prefix_iff_eq_take.mp hpre_q).symm
  set z := x.take d
  have hz_len : z.length = d := List.length_take_of_le (by omega)
  have hzq_eq : z ++ q = x := by
    rw [← hx_drop]; exact List.take_append_drop d x
  have hx_pre_mid : ∀ r (hr : r < (suffixArray T).length), α_d ≤ r → r ≤ β_d →
      x <+: T.drop ((suffixArray T)[r]'hr) := by
    intro r hr h1 h2
    have hle1 : T.drop ((suffixArray T)[α_d]'hα_lt) ≤ T.drop ((suffixArray T)[r]'hr) := by
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact le_rfl
      · exact (hsa.drop_lt_drop hlt hr).le
    have hle2 : T.drop ((suffixArray T)[r]'hr) ≤ T.drop ((suffixArray T)[β_d]'hβ_lt) := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact le_rfl
      · exact (hsa.drop_lt_drop hlt hβ_lt).le
    have hge := hlce.trans (List.lcpLen_le_lcpLen_of_le_of_le_left hle1 hle2)
    obtain ⟨_, _, htake_r⟩ := List.le_lcpLen_iff.mp hge
    rw [List.prefix_iff_eq_take, hx_len]
    exact htake_r
  let img := (Finset.Icc α_d β_d).image fun r ↦ (suffixArray T)[r]! + d
  have himg_sub : img ⊆ startPositions T q := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
    have hr_sa : r < (suffixArray T).length := by omega
    rw [getElem!_pos (suffixArray T) r hr_sa]
    have hpre_x := hx_pre_mid r hr_sa h1 h2
    have hlen_x := hpre_x.length_le
    rw [hx_len, List.length_drop] at hlen_x
    rw [mem_startPositions_iff]
    refine ⟨by omega, ?_⟩
    rw [← hzq_eq] at hpre_x
    obtain ⟨rest, hrest⟩ := hpre_x
    refine ⟨rest, ?_⟩
    have hdrop := congrArg (List.drop z.length) hrest
    rw [List.drop_drop, List.append_assoc, List.drop_left, hz_len] at hdrop
    exact hdrop
  have himg_card : img.card = (Finset.Icc α_d β_d).card := by
    refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq ↦ ?_
    have hr₁_sa : r₁ < (suffixArray T).length := by
      have := (Finset.mem_Icc.mp hr₁).2; omega
    have hr₂_sa : r₂ < (suffixArray T).length := by
      have := (Finset.mem_Icc.mp hr₂).2; omega
    rw [getElem!_pos (suffixArray T) r₁ hr₁_sa, getElem!_pos (suffixArray T) r₂ hr₂_sa] at heq
    exact (hsa.getElem_eq_getElem_iff hr₁_sa hr₂_sa).mp (by omega)
  have hcard_eq : (startPositions T q).card ≤ img.card := by
    rw [himg_card, Nat.card_Icc, ← occ_eq_card_startPositions, hocc_q]
    omega
  have himg_eq : img = startPositions T q := Finset.eq_of_subset_of_card_le himg_sub hcard_eq
  refine ⟨z, hz_len, fun i hi ↦ ?_⟩
  rw [← himg_eq] at hi
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
  have hr_sa : r < (suffixArray T).length := by omega
  rw [getElem!_pos (suffixArray T) r hr_sa, Nat.add_sub_cancel]
  exact ⟨Nat.le_add_left d _, hzq_eq.symm ▸ hx_pre_mid r hr_sa h1 h2⟩

/-- **Corollary 1**: For any non-empty substring `q` of `T`
with SA interval `[L, R]` (`L < R`) and `m = |q|`, the set of valid values of `d` is an interval
`{0, 1, …, d*}` where `d* = |leftClosure T q| - m`. Moreover, `leftClosure T q` has string depth
`m + d*` and suffix-array interval `[α_{d*}, β_{d*}] = leftShiftBounds T L R d*`. -/
theorem leftClosure_search_spec {T q : List α} (hq : q ≠ []) {L R : ℕ}
    (hrng : IsSARange T q L R) (hLR : L < R) :
    let dStar := (leftClosure T q).length - q.length
    (∀ d : ℕ, ValidLeftGrowth T L R q.length d ↔ d ≤ dStar) ∧
      (leftClosure T q).length = q.length + dStar ∧
      IsSARange T (leftClosure T q)
        (leftShiftBounds T L R dStar).1 (leftShiftBounds T L R dStar).2 := by
  have hq_sub : IsSubstr T q := by
    obtain ⟨h1, h2, hspec⟩ := isSARange_iff.mp hrng
    have hL : L < (suffixArray T).length := by rw [length_suffixArray]; omega
    exact isSubstr_iff_startPositions_nonempty.mpr
      ⟨(suffixArray T)[L]'hL,
        mem_startPositions_iff.mpr
          ⟨((isSuffixArray_suffixArray T).getElem_lt hL).le, (hspec L hL).mpr ⟨le_rfl, h1⟩⟩⟩
  obtain ⟨zStar, hzStar⟩ := suffix_leftClosure hq_sub
  have hdStar_len : zStar.length = (leftClosure T q).length - q.length := by
    have := congrArg List.length hzStar
    simp only [List.length_append] at this
    omega
  have hAllStar : AllOccsExtendLeftBy T q zStar.length zStar := by
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have hj : i + q.length ∈ endPositions T q := mem_startPositions_iff_add_mem_endPositions.mp hi
    have hjl : i + q.length ∈ endPositions T (leftClosure T q) :=
      (endPositions_leftClosure hq_sub).symm ▸ hj
    have hge := endPositions_ge_length hjl
    have hil : i + q.length - (leftClosure T q).length ∈ startPositions T (leftClosure T q) := by
      rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]
      exact hjl
    have hlen_l : (leftClosure T q).length = zStar.length + q.length := by
      have := congrArg List.length hzStar
      simpa [List.length_append] using this.symm
    have hsub_eq : i + q.length - (leftClosure T q).length = i - zStar.length := by omega
    rw [hsub_eq, ← hzStar] at hil
    exact ⟨by omega, (mem_startPositions_iff.mp hil).2⟩
  dsimp only
  rw [← hdStar_len]
  refine ⟨fun d ↦ ?_, by have := congrArg List.length hzStar; simp at this; omega,
    hzStar ▸ (validLeftGrowth_iff hq hrng hLR zStar.length).2 zStar hAllStar⟩
  rw [(validLeftGrowth_iff hq hrng hLR d).1]
  constructor
  · rintro ⟨z, hzlen, hall⟩
    have hocc_zq : occ T (z ++ q) = occ T q := by
      have h1 : occ T q ≤ occ T (z ++ q) := by
        rw [occ_eq_card_startPositions, occ_eq_card_startPositions]
        have hsub : startPositions T q ⊆ (startPositions T (z ++ q)).image (· + d) := by
          intro i hi
          obtain ⟨hdi, hpre⟩ := hall i hi
          exact Finset.mem_image.mpr
            ⟨i - d, mem_startPositions_iff.mpr
              ⟨by have := (mem_startPositions_iff.mp hi).1; omega, hpre⟩, Nat.sub_add_cancel hdi⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      exact le_antisymm (occ_le_of_suffix (List.suffix_append z q)) h1
    have hzq_sub : IsSubstr T (z ++ q) := isSubstr_iff_occ_pos.mpr (by
      rw [hocc_zq]; exact isSubstr_iff_occ_pos.mp hq_sub)
    have hle := length_le_length_leftClosure hq_sub hzq_sub (List.suffix_append z q) hocc_zq
    rw [← hzStar] at hle
    simp only [List.length_append] at hle
    omega
  · intro hdle
    set k := zStar.length - d with hk_def
    let pref := zStar.take k
    let z := zStar.drop k
    have hsplit : pref ++ z = zStar := List.take_append_drop k zStar
    have hlen_p : pref.length = k := List.length_take_of_le (by omega)
    refine ⟨z, by simp [z, hk_def]; omega, fun i hi ↦ ?_⟩
    obtain ⟨hge, hpre⟩ := hAllStar.2 i hi
    refine ⟨by omega, ?_⟩
    obtain ⟨rest, hrest⟩ := hpre
    refine ⟨rest, ?_⟩
    have hrest' : pref ++ (z ++ q ++ rest) = T.drop (i - zStar.length) := by
      calc pref ++ (z ++ q ++ rest) = (pref ++ z) ++ q ++ rest := by simp [List.append_assoc]
        _ = zStar ++ q ++ rest := by rw [hsplit]
        _ = T.drop (i - zStar.length) := hrest
    have hdrop := congrArg (List.drop pref.length) hrest'
    rw [List.drop_left, List.drop_drop, hlen_p] at hdrop
    have hidx : i - zStar.length + k = i - d := by omega
    rwa [hidx] at hdrop

/-- **Lemma 2**: For every maximal repeat `w ∈ MRep(T)` with SA interval
`[L_w, R_w]` and every left-extension character `a ∈ LChar_T(w)` such that `a :: w` has at least
two occurrences, the interval operations (BWT range-distinct + LF-mapping + LCE + left-growth
validity search) compute the exact suffix-array interval and string depth of
`bothClosure T (a :: w)`. -/
theorem IsMarkedString.closure_interval_spec {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : IsMaximalRepeat T w)
    {L_w R_w : ℕ} (hrng_w : IsSARange T w L_w R_w)
    {a : α} (ha : a ∈ lChar T w) (hocc2 : 2 ≤ occ T (a :: w)) :
    ∃ p_a q_a : ℕ,
      (a, p_a, q_a) ∈ bwtRangeDistinct (bwtLast T) L_w R_w ∧
      let L := lfMap (bwtLast T) p_a
      let R := lfMap (bwtLast T) q_a
      L < R ∧
      let m := lce T ((suffixArray T)[L]!) ((suffixArray T)[R]!)
      let dStar := (bothClosure T (a :: w)).length - m
      m = (rightClosure T (a :: w)).length ∧
      (∀ d : ℕ, ValidLeftGrowth T L R m d ↔ d ≤ dStar) ∧
      (bothClosure T (a :: w)).length = m + dStar ∧
      IsSARange T (bothClosure T (a :: w))
        (leftShiftBounds T L R dStar).1 (leftShiftBounds T L R dStar).2 := by
  have ha_fst : a ∈ (bwtRangeDistinct (bwtLast T) L_w R_w).map Prod.fst :=
    (h.mem_bwtRangeDistinct_fst_iff_lChar hw hrng_w).mpr ha
  obtain ⟨⟨a', p_a, q_a⟩, htriple, ha_eq⟩ := List.mem_map.mp ha_fst
  dsimp only at ha_eq
  subst ha_eq
  have hrng_aw : IsSARange T (a' :: w) (lfMap (bwtLast T) p_a) (lfMap (bwtLast T) q_a) :=
    h.isSARange_cons_of_lfMap hw hrng_w htriple
  have hwidth := occ_eq_range_width (List.cons_ne_nil a' w) hrng_aw
  have hLR : lfMap (bwtLast T) p_a < lfMap (bwtLast T) q_a := by omega
  have hrc := h.rightClosure_lce_spec hrng_aw hLR
  have hR_lt : lfMap (bwtLast T) q_a < (suffixArray T).length := by
    rw [length_suffixArray]; exact (isSARange_iff.mp hrng_aw).2.1
  have hL_lt : lfMap (bwtLast T) p_a < (suffixArray T).length := by omega
  have hq_ne : rightClosure T (a' :: w) ≠ [] := by
    intro hnil
    have hpre := prefix_rightClosure (mem_lChar_iff.mp ha)
    rw [hnil] at hpre
    exact List.cons_ne_nil a' w (List.prefix_nil.mp hpre)
  have hlc := leftClosure_search_spec hq_ne hrc.2 hLR
  refine ⟨p_a, q_a, htriple, hLR, ?_⟩
  dsimp only
  have hm_eq : lce T ((suffixArray T)[lfMap (bwtLast T) p_a]!)
      ((suffixArray T)[lfMap (bwtLast T) q_a]!) = (rightClosure T (a' :: w)).length := by
    rw [getElem!_pos (suffixArray T) _ hL_lt, getElem!_pos (suffixArray T) _ hR_lt]
    exact hrc.1.symm
  rw [bothClosure_eq]
  refine ⟨hm_eq, ?_, ?_, ?_⟩
  · rw [hm_eq]; exact hlc.1
  · rw [hm_eq]; exact hlc.2.1
  · rw [hm_eq]; exact hlc.2.2

end LeftGrowth

end Papers.arxiv_2607_01636
