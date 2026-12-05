module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16297.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Thread Invariant (Lemma 1), Section 6 Completeness, Counterexamples, and Figure 1 Witness

Formalizes the repaired thread invariant of Lemma 1 (`\label{lemma:invariant}`, Section 5) and
the unified handling of arbitrary segment widths `k_i ≥ 1` (Section 6) for `arXiv:2603.16297`.

Also provides compiling counterexamples under standard Lean axioms documenting four statement /
initialization discrepancies in the literal text of Lemma 1 (`main.tex:417-436`) and Section 4
(`main.tex:338`), together with a concrete verification of the Figure 1 DNA
example.

## Main results

* `thread_invariant`: repaired Lemma 1 invariant holding for every `r ≤ T.numSegments` and every
  `h : Fin m`, without requiring `k_i < m`.
* `runThreads_matched_iff_f1`: under `∀ i, (T.segments i).width < m`,
  `(runThreads T P h).matched = true ↔ f1Oracle T P h`.
* `hasMatch_iff_inSegment_or_exists_thread`: for arbitrary `GDString`s (dropping `k_i < m`),
  `HasMatch T P ↔ HasInSegmentMatch T P ∨ ∃ h : Fin m, (runThreads T P h).matched = true`.
* `counterexample_*`: compiling witnesses for the literal Lemma 1 discrepancies noted in
  `README.md` (`## Formalization Notes`).
* `figGD_hasMatch`: verification of the concrete DNA instance from Figure 1.
-/

public section

namespace Papers.arxiv_2603_16297

universe u

section Helpers

variable {α : Type u}

private theorem charAt_eq_of_eq (T : GDString α) (choice : T.Choice) {a b : ℕ}
    (ha : a < T.width) (hb : b < T.width) (hab : a = b) :
    T.charAt choice a ha = T.charAt choice b hb := by
  subst hab
  rfl

private theorem colSegment_lt_of_lt_prefixWidth (T : GDString α) {r col : ℕ}
    (hcol_pref : col < T.prefixWidth r) (hcol : col < T.width) :
    (T.shape.colSegment col hcol).val < r := by
  by_contra hge
  have hle : r ≤ (T.shape.colSegment col hcol).val := Nat.le_of_not_lt hge
  have h1 : T.prefixWidth r ≤ T.prefixWidth (T.shape.colSegment col hcol).val :=
    T.prefixWidth_mono hle
  have h2 : T.prefixWidth (T.shape.colSegment col hcol).val ≤ col :=
    T.shape.prefixWidth_colSegment_le col hcol
  omega

private theorem prefixWidth_succ_and_le (T : GDString α) {r : ℕ} (hr : r < T.numSegments)
    (i : Fin T.numSegments) (hi : i = ⟨r, hr⟩) :
    T.prefixWidth (r + 1) = T.prefixWidth r + (T.segments i).width ∧
      T.prefixWidth (r + 1) ≤ T.width := by
  subst hi
  exact ⟨T.prefixWidth_succ ⟨r, hr⟩, T.prefixWidth_le_width (r + 1)⟩

/-- Extending a suffix match across segment `i` by `k_i` characters. -/
theorem suffixMatch_succ_add_width_iff [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    {r : ℕ} (hr : r < T.numSegments) {len : ℕ}
    (hlen_m : len + (T.segments ⟨r, hr⟩).width ≤ m) :
    SuffixMatch T P (r + 1) (len + (T.segments ⟨r, hr⟩).width) ↔
      SuffixMatch T P r len ∧ extPred T P ⟨r, hr⟩ len = true := by
  set i : Fin T.numSegments := ⟨r, hr⟩
  set ki := (T.segments i).width
  have hival : i.val = r := rfl
  obtain ⟨hsucc, hle_w⟩ := prefixWidth_succ_and_le T hr i rfl
  constructor
  · rintro ⟨hlen_w, _, choice, hmatch⟩
    have hlen_wr : len ≤ T.prefixWidth r := by omega
    refine ⟨⟨hlen_wr, by omega, choice, fun t => ?_⟩, ?_⟩
    · have ht := hmatch ⟨t.val, by omega⟩
      have hcol : T.prefixWidth (r + 1) - (len + ki) + t.val = T.prefixWidth r - len + t.val := by
        omega
      exact (charAt_eq_of_eq T choice _ _ hcol.symm).trans ht
    · rw [extPred_eq_true]
      refine ⟨hlen_m, choice i, fun c => ?_⟩
      have ht := hmatch ⟨len + c.val, by omega⟩
      have hcol : T.prefixWidth (r + 1) - (len + ki) + (len + c.val) =
          T.prefixWidth r + c.val := by omega
      have hchar := T.charAt_prefixWidth_add choice i c (by rw [hival]; omega)
      have hcol' : T.prefixWidth i.val + c.val =
          T.prefixWidth (r + 1) - (len + ki) + (len + c.val) := by
        rw [hival]; omega
      exact hchar.symm.trans ((charAt_eq_of_eq T choice _ _ hcol').trans ht)
  · rintro ⟨⟨hlen_wr, _, choice₁, hmatch₁⟩, hext⟩
    rw [extPred_eq_true] at hext
    rcases hext with ⟨_, s, hs⟩
    refine ⟨by omega, hlen_m, ?_⟩
    let choice : T.Choice := fun t => if ht : t = i then ht ▸ s else choice₁ t
    refine ⟨choice, fun t => ?_⟩
    by_cases ht_lt : t.val < len
    · have hcol : T.prefixWidth (r + 1) - (len + ki) + t.val =
          T.prefixWidth r - len + t.val := by omega
      have hlt_wr : T.prefixWidth r - len + t.val < T.prefixWidth r := by omega
      have hlt_w : T.prefixWidth r - len + t.val < T.width :=
        lt_of_lt_of_le hlt_wr (T.prefixWidth_le_width r)
      have hseg_lt := colSegment_lt_of_lt_prefixWidth T hlt_wr hlt_w
      have hne : T.shape.colSegment (T.prefixWidth r - len + t.val) hlt_w ≠ i := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [hival] at hval
        omega
      have hchoice_eq : choice (T.shape.colSegment (T.prefixWidth r - len + t.val) hlt_w) =
          choice₁ (T.shape.colSegment (T.prefixWidth r - len + t.val) hlt_w) := by
        dsimp only [choice]
        split_ifs with ht
        · exact absurd ht hne
        · rfl
      exact (charAt_eq_of_eq T choice _ hlt_w hcol).trans
        ((T.charAt_congr hlt_w hchoice_eq).trans (hmatch₁ ⟨t.val, ht_lt⟩))
    · have hcol : T.prefixWidth (r + 1) - (len + ki) + t.val =
          T.prefixWidth i.val + (t.val - len) := by rw [hival]; omega
      have hlt_w : T.prefixWidth i.val + (t.val - len) < T.width := by rw [hival]; omega
      have hchar := T.charAt_prefixWidth_add choice i ⟨t.val - len, by omega⟩ hlt_w
      have hci : choice i = s := by simp [choice]
      rw [hci] at hchar
      have harg : (⟨len + (t.val - len), by omega⟩ : Fin m) = ⟨t.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact (charAt_eq_of_eq T choice _ hlt_w hcol).trans
        (hchar.trans ((hs ⟨t.val - len, by omega⟩).trans (congrArg P harg)))

/-- A suffix match of length `len' ≤ k_i` after segment `i` lies entirely inside segment `i`, so it
is equivalent to `pmPred T P i len' = true`. -/
theorem suffixMatch_succ_of_le_width_iff [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    {r : ℕ} (hr : r < T.numSegments) {len' : ℕ}
    (hlen'_m : len' ≤ m) (hlen'_k : len' ≤ (T.segments ⟨r, hr⟩).width) :
    SuffixMatch T P (r + 1) len' ↔ pmPred T P ⟨r, hr⟩ len' = true := by
  set i : Fin T.numSegments := ⟨r, hr⟩
  set ki := (T.segments i).width
  have hival : i.val = r := rfl
  obtain ⟨hsucc, hle_w⟩ := prefixWidth_succ_and_le T hr i rfl
  rw [pmPred_eq_true]
  constructor
  · rintro ⟨_, _, choice, hmatch⟩
    refine ⟨⟨hlen'_m, hlen'_k⟩, choice i, fun c => ?_⟩
    have hcol : T.prefixWidth i.val + (ki - len' + c.val) =
        T.prefixWidth (r + 1) - len' + c.val := by rw [hival]; omega
    have hlt_w : T.prefixWidth i.val + (ki - len' + c.val) < T.width := by rw [hival]; omega
    have hchar := T.charAt_prefixWidth_add choice i ⟨ki - len' + c.val, by omega⟩ hlt_w
    exact hchar.symm.trans ((charAt_eq_of_eq T choice hlt_w _ hcol).trans (hmatch c))
  · rintro ⟨_, s, hs⟩
    refine ⟨by omega, hlen'_m, ?_⟩
    let choice : T.Choice := fun t => if ht : t = i then ht ▸ s else T.defaultChoice t
    refine ⟨choice, fun c => ?_⟩
    have hcol : T.prefixWidth (r + 1) - len' + c.val =
        T.prefixWidth i.val + (ki - len' + c.val) := by rw [hival]; omega
    have hlt_w : T.prefixWidth i.val + (ki - len' + c.val) < T.width := by rw [hival]; omega
    have hchar := T.charAt_prefixWidth_add choice i ⟨ki - len' + c.val, by omega⟩ hlt_w
    have hci : choice i = s := by simp [choice]
    rw [hci] at hchar
    exact (charAt_eq_of_eq T choice _ hlt_w hcol).trans (hchar.trans (hs c))

/-- Completing a match of `P` that has `j` characters in `T[0..r-1]` and `m - j` characters as a
prefix of segment `i = r`. -/
theorem suffixMatch_and_smPred_iff [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    {r : ℕ} (hr : r < T.numSegments) {j : ℕ}
    (hj_m : j < m) (hj_k : m ≤ j + (T.segments ⟨r, hr⟩).width) :
    (SuffixMatch T P r j ∧ smPred T P ⟨r, hr⟩ j = true) ↔
      (j ≤ T.prefixWidth r ∧ HasMatchAtInPrefix T P (r + 1) (T.prefixWidth r - j)) := by
  set i : Fin T.numSegments := ⟨r, hr⟩
  set ki := (T.segments i).width
  have hival : i.val = r := rfl
  obtain ⟨hsucc, hle_w⟩ := prefixWidth_succ_and_le T hr i rfl
  rw [smPred_eq_true]
  constructor
  · rintro ⟨⟨hj_wr, _, choice₁, hmatch₁⟩, ⟨_, s, hs⟩⟩
    refine ⟨hj_wr, by omega, ?_⟩
    let choice : T.Choice := fun t => if ht : t = i then ht ▸ s else choice₁ t
    refine ⟨choice, fun t => ?_⟩
    by_cases ht_lt : t.val < j
    · have hlt_wr : T.prefixWidth r - j + t.val < T.prefixWidth r := by omega
      have hlt_w : T.prefixWidth r - j + t.val < T.width :=
        lt_of_lt_of_le hlt_wr (T.prefixWidth_le_width r)
      have hseg_lt := colSegment_lt_of_lt_prefixWidth T hlt_wr hlt_w
      have hne : T.shape.colSegment (T.prefixWidth r - j + t.val) hlt_w ≠ i := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [hival] at hval
        omega
      have hchoice_eq : choice (T.shape.colSegment (T.prefixWidth r - j + t.val) hlt_w) =
          choice₁ (T.shape.colSegment (T.prefixWidth r - j + t.val) hlt_w) := by
        dsimp only [choice]
        split_ifs with ht
        · exact absurd ht hne
        · rfl
      exact (T.charAt_congr hlt_w hchoice_eq).trans (hmatch₁ ⟨t.val, ht_lt⟩)
    · have hcol : T.prefixWidth r - j + t.val = T.prefixWidth i.val + (t.val - j) := by
        rw [hival]; omega
      have hlt_w : T.prefixWidth i.val + (t.val - j) < T.width := by rw [hival]; omega
      have hchar := T.charAt_prefixWidth_add choice i ⟨t.val - j, by omega⟩ hlt_w
      have hci : choice i = s := by simp [choice]
      rw [hci] at hchar
      have harg : (⟨j + (t.val - j), by omega⟩ : Fin m) = t := Fin.ext (by dsimp only; omega)
      exact (charAt_eq_of_eq T choice _ hlt_w hcol).trans
        (hchar.trans ((hs ⟨t.val - j, by omega⟩).trans (congrArg P harg)))
  · rintro ⟨hj_wr, _, choice, hmatch⟩
    refine ⟨⟨hj_wr, by omega, choice, fun t => ?_⟩, ⟨⟨by omega, by omega⟩, choice i, fun c => ?_⟩⟩
    · exact hmatch ⟨t.val, by omega⟩
    · have hcol : T.prefixWidth i.val + c.val = T.prefixWidth r - j + (j + c.val) := by
        rw [hival]; omega
      have hlt_w : T.prefixWidth i.val + c.val < T.width := by rw [hival]; omega
      have hchar := T.charAt_prefixWidth_add choice i ⟨c.val, by omega⟩ hlt_w
      exact hchar.symm.trans ((charAt_eq_of_eq T choice hlt_w _ hcol).trans
        (hmatch ⟨j + c.val, by omega⟩))

/-- Boundary-crossing match condition tracked by thread `h` in `T[0..r-1]`: there is a segment
`i < r` and a match starting at column `c ≡ h (mod m)` with `c ≤ prefixWidth i < c + m ≤
prefixWidth (i + 1)`. Every cross-segment match (and every match when `k_i < m`) satisfies this
condition for its ending segment `i`. -/
def HasBoundaryMatchInPrefix (T : GDString α) {m : ℕ} (P : Fin m → α)
    (h : Fin m) (r : ℕ) : Prop :=
  ∃ (i : Fin T.numSegments), i.val < r ∧
    ∃ c : ℕ, c % m = h.val ∧ c ≤ T.prefixWidth i.val ∧
      T.prefixWidth i.val < c + m ∧ HasMatchAtInPrefix T P (i.val + 1) c

end Helpers

/-! ### Repaired Lemma 1 -/

section Invariant

variable {α : Type u}

/-- **Repaired Lemma 1**: for every pattern `P` of length `m > 0`,
every thread `h : Fin m`, and every iteration `r ≤ T.numSegments`, the thread state
`st = runThreadsPrefix T P h r` satisfies:
1. `st.pref < m` and `st.pref = (T.prefixWidth r + (m - h.val)) % m` (equivalently
   `(st.pref + h.val) % m = T.prefixWidth r % m`);
2. `st.active = true ↔ SuffixMatch T P r st.pref`;
3. `st.matched = true ↔ HasBoundaryMatchInPrefix T P h r`.

This holds for **all** GD strings `T` without requiring `k_i < m`. -/
theorem thread_invariant [DecidableEq α] (T : GDString α) {m : ℕ} (hm : 0 < m)
    (P : Fin m → α) (h : Fin m) :
    ∀ r ≤ T.numSegments,
      let st := runThreadsPrefix T P h r
      (st.pref < m ∧ st.pref = (T.prefixWidth r + (m - h.val)) % m) ∧
        (st.active = true ↔ SuffixMatch T P r st.pref) ∧
        (st.matched = true ↔ HasBoundaryMatchInPrefix T P h r)
  | 0, _ => by
    dsimp only
    simp only [runThreadsPrefix_zero, initThreadState_pref, initThreadState_active,
      initThreadState_matched, GDString.prefixWidth_zero, zero_add]
    have hlt : (m - h.val) % m < m := Nat.mod_lt _ hm
    refine ⟨⟨hlt, trivial⟩, ?_, ?_⟩
    · rw [suffixMatch_prefix_zero_iff]
      by_cases hh : h.val = 0
      · simp [hh]
      · have hpos : 0 < m - h.val := by omega
        have hlt' : m - h.val < m := by omega
        rw [Nat.mod_eq_of_lt hlt']
        simp only [decide_eq_true_eq, hh, false_iff]
        omega
    · simp only [Bool.false_eq_true, false_iff, HasBoundaryMatchInPrefix, not_exists, not_and]
      intro i hi
      omega
  | r + 1, hr => by
    have hr_lt : r < T.numSegments := hr
    have ih := thread_invariant T hm P h r (Nat.le_of_succ_le hr)
    rcases ih with ⟨⟨hj_lt, hj_eq⟩, hact_ih, hmat_ih⟩
    set st := runThreadsPrefix T P h r
    set i : Fin T.numSegments := ⟨r, hr_lt⟩
    set ki := (T.segments i).width
    have hsucc : T.prefixWidth (r + 1) = T.prefixWidth r + ki := T.prefixWidth_succ i
    have hstep : runThreadsPrefix T P h (r + 1) = threadStep T P i st :=
      runThreadsPrefix_succ T P h hr_lt
    dsimp only
    rw [hstep]
    have hmod_next : (st.pref + ki) % m = (T.prefixWidth (r + 1) + (m - h.val)) % m := by
      rw [hj_eq, hsucc, Nat.mod_add_mod, show T.prefixWidth r + (m - h.val) + ki =
        T.prefixWidth r + ki + (m - h.val) by omega]
    by_cases hlt : st.pref + ki < m
    · -- Case 1: `st.pref + ki < m` (extension branch).
      rw [threadStep_of_lt T P i st hlt]
      dsimp only
      have hlt' : st.pref + (T.segments ⟨r, hr_lt⟩).width < m := hlt
      refine ⟨⟨hlt, by rw [← Nat.mod_eq_of_lt hlt, hmod_next]⟩, ?_, ?_⟩
      · rw [Bool.and_eq_true, hact_ih]
        exact (suffixMatch_succ_add_width_iff T P hr_lt (by omega)).symm
      · rw [hmat_ih]
        constructor
        · rintro ⟨i', hi', c, hc⟩
          exact ⟨i', Nat.lt_succ_of_lt hi', c, hc⟩
        · rintro ⟨i', hi', c, hc_mod, hc_le, hc_gt, hc_match⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi_lt | hi_eq
          · exact ⟨i', hi_lt, c, hc_mod, hc_le, hc_gt, hc_match⟩
          · -- Cannot have a boundary-crossing match ending in segment `i` when `st.pref + ki < m`.
            exfalso
            have hi'eq : i' = i := Fin.ext hi_eq
            subst hi'eq
            rcases hc_match with ⟨hcm, _⟩
            have hdif_lt : T.prefixWidth r - c < m := by
              simp only [i] at hc_gt; omega
            have hmod_dif : (T.prefixWidth r - c) % m = st.pref := by
              rw [hj_eq]
              have hc_le' : c ≤ T.prefixWidth r := hc_le
              have h1 : (T.prefixWidth r - c) + c = T.prefixWidth r := Nat.sub_add_cancel hc_le'
              have h3 : (c + (m - h.val)) % m = 0 := by
                rw [Nat.add_mod, hc_mod]
                have : (h.val + (m - h.val) % m) % m = (h.val + (m - h.val)) % m := by
                  rw [Nat.add_mod_mod]
                rw [this, Nat.add_sub_of_le h.isLt.le, Nat.mod_self]
              calc
                (T.prefixWidth r - c) % m
                  = ((T.prefixWidth r - c) + 0) % m := by simp
                _ = ((T.prefixWidth r - c) + (c + (m - h.val)) % m) % m := by rw [h3]
                _ = ((T.prefixWidth r - c) + (c + (m - h.val))) % m := by rw [Nat.add_mod_mod]
                _ = (T.prefixWidth r + (m - h.val)) % m := by rw [← Nat.add_assoc, h1]
            rw [Nat.mod_eq_of_lt hdif_lt] at hmod_dif
            change c + m ≤ T.prefixWidth (r + 1) at hcm
            have hc_le' : c ≤ T.prefixWidth r := hc_le
            omega
    · -- Case 2: `st.pref + ki ≥ m` (suffix-match completion + prefix-match restart branch).
      have hge : m ≤ st.pref + ki := Nat.le_of_not_lt hlt
      rw [threadStep_of_ge T P i st hge]
      dsimp only
      have hpref'_lt : (st.pref + ki) % m < m := Nat.mod_lt _ hm
      have hpref'_le_k : (st.pref + ki) % m ≤ ki := by
        by_cases hkm : ki < m
        · have hsub : (st.pref + ki) % m = st.pref + ki - m := by
            have hlt2 : st.pref + ki - m < m := by omega
            have h1 : st.pref + ki = (st.pref + ki - m) + m := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          omega
        · omega
      refine ⟨⟨hpref'_lt, hmod_next⟩, ?_, ?_⟩
      · exact (suffixMatch_succ_of_le_width_iff T P hr_lt hpref'_lt.le hpref'_le_k).symm
      · rw [Bool.or_eq_true, Bool.and_eq_true, hmat_ih, hact_ih, and_comm,
          suffixMatch_and_smPred_iff T P hr_lt hj_lt hge]
        constructor
        · rintro (⟨i', hi', c, hc⟩ | ⟨hj_wr, hmatch⟩)
          · exact ⟨i', Nat.lt_succ_of_lt hi', c, hc⟩
          · refine ⟨i, Nat.lt_succ_self r, T.prefixWidth r - st.pref, ?_, Nat.sub_le _ _,
              by simp only [i]; omega, hmatch⟩
            -- Verify `(T.prefixWidth r - st.pref) % m = h.val`.
            have hsum_mod : (st.pref + h.val) % m = T.prefixWidth r % m := by
              rw [hj_eq, Nat.mod_add_mod]
              have h1 : T.prefixWidth r + (m - h.val) + h.val = T.prefixWidth r + m := by omega
              rw [h1, Nat.add_mod_right]
            have hsub_add : (T.prefixWidth r - st.pref) + st.pref = T.prefixWidth r :=
              Nat.sub_add_cancel hj_wr
            have hmod_eq : ((T.prefixWidth r - st.pref) % m + st.pref) % m =
                (h.val + st.pref) % m := by
              rw [Nat.mod_add_mod, hsub_add, add_comm h.val st.pref, hsum_mod]
            have ha_lt : (T.prefixWidth r - st.pref) % m < m := Nat.mod_lt _ hm
            have hb_lt : h.val < m := h.isLt
            set a := (T.prefixWidth r - st.pref) % m
            have hdiff : (a + st.pref) % m = (h.val + st.pref) % m := hmod_eq
            by_cases h1 : a + st.pref < m
            · by_cases h2 : h.val + st.pref < m
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hdiff; omega
              · have h2' : h.val + st.pref - m < m := by omega
                have hb_mod : (h.val + st.pref) % m = h.val + st.pref - m := by
                  have hsplit : h.val + st.pref = (h.val + st.pref - m) + m := by omega
                  conv_lhs => rw [hsplit]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2']
                rw [Nat.mod_eq_of_lt h1, hb_mod] at hdiff; omega
            · have h1' : a + st.pref - m < m := by omega
              have ha_mod : (a + st.pref) % m = a + st.pref - m := by
                have hsplit : a + st.pref = (a + st.pref - m) + m := by omega
                conv_lhs => rw [hsplit]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1']
              by_cases h2 : h.val + st.pref < m
              · rw [ha_mod, Nat.mod_eq_of_lt h2] at hdiff; omega
              · have h2' : h.val + st.pref - m < m := by omega
                have hb_mod : (h.val + st.pref) % m = h.val + st.pref - m := by
                  have hsplit : h.val + st.pref = (h.val + st.pref - m) + m := by omega
                  conv_lhs => rw [hsplit]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2']
                rw [ha_mod, hb_mod] at hdiff; omega
        · rintro ⟨i', hi', c, hc_mod, hc_le, hc_gt, hc_match⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi_lt | hi_eq
          · left; exact ⟨i', hi_lt, c, hc_mod, hc_le, hc_gt, hc_match⟩
          · right
            have hi'eq : i' = i := Fin.ext hi_eq
            subst hi'eq
            have hc_le' : c ≤ T.prefixWidth r := hc_le
            have hc_gt' : T.prefixWidth r < c + m := hc_gt
            have hdif_lt : T.prefixWidth r - c < m := by omega
            have hmod_dif : (T.prefixWidth r - c) % m = st.pref := by
              rw [hj_eq]
              have h1 : (T.prefixWidth r - c) + c = T.prefixWidth r := Nat.sub_add_cancel hc_le'
              have h3 : (c + (m - h.val)) % m = 0 := by
                rw [Nat.add_mod, hc_mod]
                have : (h.val + (m - h.val) % m) % m = (h.val + (m - h.val)) % m := by
                  rw [Nat.add_mod_mod]
                rw [this, Nat.add_sub_of_le h.isLt.le, Nat.mod_self]
              calc
                (T.prefixWidth r - c) % m
                  = ((T.prefixWidth r - c) + 0) % m := by simp
                _ = ((T.prefixWidth r - c) + (c + (m - h.val)) % m) % m := by rw [h3]
                _ = ((T.prefixWidth r - c) + (c + (m - h.val))) % m := by rw [Nat.add_mod_mod]
                _ = (T.prefixWidth r + (m - h.val)) % m := by rw [← Nat.add_assoc, h1]
            rw [Nat.mod_eq_of_lt hdif_lt] at hmod_dif
            have hceq : T.prefixWidth r - st.pref = c := by omega
            exact ⟨by omega, hceq.symm ▸ hc_match⟩

/-- Adjacent threads satisfy the cyclic shift relation
`(runThreadsPrefix T P ⟨(h + 1) % m, _⟩ r).pref = ((runThreadsPrefix T P h r).pref + m - 1) % m`
(and conversely shifting by `m - 1` increments `pref` by `+ 1 mod m`). -/
theorem thread_invariant_shift [DecidableEq α] (T : GDString α) {m : ℕ} (hm : 0 < m)
    (P : Fin m → α) (h : Fin m) {r : ℕ} (hr : r ≤ T.numSegments) :
    ((runThreadsPrefix T P h r).pref + h.val) % m = T.prefixWidth r % m := by
  have hpref := (thread_invariant T hm P h r hr).1.2
  rw [hpref, Nat.mod_add_mod]
  have h1 : T.prefixWidth r + (m - h.val) + h.val = T.prefixWidth r + m := by omega
  rw [h1, Nat.add_mod_right]

/-- Soundness of `runThreads` for **all** GD strings (no `k_i < m` restriction): if thread `h`
sets `matched = true`, then `f1Oracle T P h` holds (hence `HasMatch T P`). -/
theorem f1Oracle_of_runThreads_matched [DecidableEq α] (T : GDString α) {m : ℕ} (hm : 0 < m)
    (P : Fin m → α) (h : Fin m) (hm_true : (runThreads T P h).matched = true) :
    f1Oracle T P h := by
  have hbm := ((thread_invariant T hm P h T.numSegments le_rfl).2.2).mp hm_true
  rcases hbm with ⟨i, _hi, c, hc_mod, _hc_le, _hc_gt, hcm, choice, hmatch⟩
  refine ⟨c / m, ?_⟩
  have hc_eq : h.val + (c / m) * m = c := by
    rw [← hc_mod, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod c m
  rw [hc_eq]
  refine ⟨hcm.trans (T.prefixWidth_le_width (i.val + 1)), choice, fun r => ?_⟩
  exact hmatch r

/-- **Restricted completeness (Sections 4–5)**: under the standing assumption
`∀ i, (T.segments i).width < m`, `(runThreads T P h).matched = true ↔ f1Oracle T P h`. -/
theorem runThreads_matched_iff_f1 [DecidableEq α] (T : GDString α) {m : ℕ} (hm : 0 < m)
    (P : Fin m → α) (hshort : ∀ i : Fin T.numSegments, (T.segments i).width < m) (h : Fin m) :
    (runThreads T P h).matched = true ↔ f1Oracle T P h := by
  constructor
  · exact f1Oracle_of_runThreads_matched T hm P h
  · rintro ⟨q, hcm, choice, hmatch⟩
    rw [runThreads_eq_prefix]
    rw [(thread_invariant T hm P h T.numSegments le_rfl).2.2]
    set c := h.val + q * m
    have hend : c + m - 1 < T.width := by omega
    set i := T.shape.colSegment (c + m - 1) hend
    have hi_lo : T.prefixWidth i.val ≤ c + m - 1 :=
      T.shape.prefixWidth_colSegment_le (c + m - 1) hend
    have hi_hi : c + m - 1 < T.prefixWidth (i.val + 1) :=
      T.shape.lt_prefixWidth_colSegment_succ (c + m - 1) hend
    have hsucc : T.prefixWidth (i.val + 1) = T.prefixWidth i.val + (T.segments i).width :=
      T.prefixWidth_succ i
    have hki : (T.segments i).width < m := hshort i
    have hc_mod : c % m = h.val := by
      simp only [c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.isLt]
    refine ⟨i, i.isLt, c, hc_mod, by omega, by omega, by omega, choice, fun r => hmatch r⟩

/-- Under `∀ i, (T.segments i).width < m`, `HasMatch T P` holds iff some thread detects a match
(`f₁(0) ∨ ... ∨ f₁(m - 1)`). -/
theorem hasMatch_iff_exists_f1 (T : GDString α) {m : ℕ} (hm : 0 < m) (P : Fin m → α) :
    HasMatch T P ↔ ∃ h : Fin m, f1Oracle T P h := by
  constructor
  · rintro ⟨c, hmatch⟩
    refine ⟨⟨c % m, Nat.mod_lt c hm⟩, c / m, ?_⟩
    have hc_eq : c % m + (c / m) * m = c := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.div_add_mod c m
    rwa [hc_eq]
  · rintro ⟨h, r, hmatch⟩
    exact ⟨h.val + r * m, hmatch⟩

/-- **General completeness (Section 6, dropping `k_i < m`)**: for **every** GD string `T` and
non-empty pattern `P` (`0 < m`), `HasMatch T P` holds if and only if either `P` occurs inside a
single segment string (`HasInSegmentMatch`) or some thread `h : Fin m` sets
`(runThreads T P h).matched = true`. -/
theorem hasMatch_iff_inSegment_or_exists_thread [DecidableEq α] (T : GDString α) {m : ℕ}
    (hm : 0 < m) (P : Fin m → α) :
    HasMatch T P ↔ HasInSegmentMatch T P ∨ ∃ h : Fin m, (runThreads T P h).matched = true := by
  constructor
  · intro hmatch
    rw [hasMatch_iff_inSegment_or_crossSegment T hm P] at hmatch
    rcases hmatch with hin | ⟨i, j, hij, a, b, ha, hb0, hb, heq, hcm, choice, hchars⟩
    · exact Or.inl hin
    · right
      set c := T.prefixWidth i.val + a
      let h : Fin m := ⟨c % m, Nat.mod_lt c hm⟩
      refine ⟨h, ?_⟩
      rw [runThreads_eq_prefix]
      rw [(thread_invariant T hm P h T.numSegments le_rfl).2.2]
      have hsucc_i : T.prefixWidth (i.val + 1) = T.prefixWidth i.val + (T.segments i).width :=
        T.prefixWidth_succ i
      have hsucc_j : T.prefixWidth (j.val + 1) = T.prefixWidth j.val + (T.segments j).width :=
        T.prefixWidth_succ j
      have hmono : T.prefixWidth (i.val + 1) ≤ T.prefixWidth j.val :=
        T.prefixWidth_mono hij
      refine ⟨j, j.isLt, c, rfl, by omega, by omega, by omega, choice, fun r => hchars r⟩
  · rintro (hin | ⟨h, hm_true⟩)
    · exact (hasMatch_iff_inSegment_or_crossSegment T hm P).mpr (Or.inl hin)
    · exact (hasMatch_iff_exists_f1 T hm P).mpr ⟨h, f1Oracle_of_runThreads_matched T hm P h hm_true⟩

end Invariant

/-! ### Formalization Notes: Compiling Counterexamples to Literal Lemma 1 Discrepancies -/

section Counterexamples

/-- Helper to construct a 1-string segment of length `k` from a function `Fin k → α`. -/
@[expose] def singletonSeg {α : Type u} {k : ℕ} (hk : 0 < k) (s : Fin k → α) : GDSegment α where
  width := k
  card := 1
  width_pos := hk
  card_pos := Nat.one_pos
  strings := fun _ => s

/-- Minimal 2-segment GD string `T = [{false}, {true}]` (`n = 2`, `k₁ = k₂ = 1 < 2 = m`). -/
@[expose] def gdAB : GDString Bool where
  numSegments := 2
  segments
    | ⟨0, _⟩ => singletonSeg Nat.one_pos (fun _ => false)
    | ⟨1, _⟩ => singletonSeg Nat.one_pos (fun _ => true)

/-- Pattern `P = [false, true]` of length `m = 2`. -/
@[expose] def patAB : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

/-- Running Subroutine 1 (`threadStep`) from an arbitrary initial state `init` for `r` segments. -/
@[expose] def runFromInit {α : Type u} [DecidableEq α] (T : GDString α) {m : ℕ} (P : Fin m → α)
    (init : ThreadState) : ℕ → ThreadState
  | 0 => init
  | r + 1 =>
    if hr : r < T.numSegments then
      threadStep T P ⟨r, hr⟩ (runFromInit T P init r)
    else
      runFromInit T P init r

/-- **Counterexample 1 (`main.tex:433`, base case `a_{1,h} = 0` for all `h`)**:
On `T = [{false}, {true}]` and `P = [false, true]` (satisfying `k_i = 1 < 2 = m` and
`HasMatch T P`), initializing `a_{1,h} = false` for every thread `h : Fin 2` (as stated in the
proof of Lemma 1, `main.tex:433`) leaves `matched = false` in every thread after scanning `T`. -/
theorem counterexample_zero_init_misses_col_zero :
    (∀ i : Fin gdAB.numSegments, (gdAB.segments i).width < 2) ∧
      HasMatch gdAB patAB ∧
      ∀ h : Fin 2,
        (runFromInit gdAB patAB { pref := h.val, active := false, matched := false }
          gdAB.numSegments).matched = false := by
  have hmatch : HasMatch gdAB patAB := by
    refine (hasMatch_iff_inSegment_or_exists_thread gdAB (by decide) patAB).mpr (Or.inr ?_)
    exact ⟨⟨0, by decide⟩, by decide⟩
  refine ⟨fun i => by fin_cases i <;> decide, hmatch, fun h => by fin_cases h <;> decide⟩

/-- **Counterexample 2 (`main.tex:433`, "all threads active" `a_{1,h} = true` for all `h`)**:
On `T = [{true}, {true}]` and `P = [false, true]` (satisfying `k_i = 1 < 2 = m` and
`¬ HasMatch T P`), initializing `a_{1,h} = true` for all threads produces a false positive in
thread `h = 1`. -/
theorem counterexample_all_active_false_positive :
    let gdBB : GDString Bool :=
      { numSegments := 2
        segments := fun _ => singletonSeg Nat.one_pos (fun _ => true) }
    (∀ i : Fin gdBB.numSegments, (gdBB.segments i).width < 2) ∧
      ¬ HasMatch gdBB patAB ∧
      (runFromInit gdBB patAB { pref := 1, active := true, matched := false }
        gdBB.numSegments).matched = true := by
  intro gdBB
  refine ⟨fun i => by fin_cases i <;> decide, ?_, by decide⟩
  rw [hasMatch_iff_inSegment_or_exists_thread gdBB (by decide) patAB]
  rintro (⟨i, s, a, ha, _⟩ | ⟨h, hm⟩)
  · have hw : (gdBB.segments i).width = 1 := rfl
    omega
  · have hf : (runThreads gdBB patAB h).matched = false := by fin_cases h <;> decide
    rw [hf] at hm
    exact Bool.noConfusion hm

/-- **Counterexample 3 (`main.tex:423-424`, literal Bullet 1 vs. Bullet 2 of Lemma 1)**:
For `m = 2` and any constant `S : ℕ`, no assignment `j : Fin 2 → ℕ` can simultaneously satisfy
`∀ h, j h = S` (literal Bullet 1, omitting `+ h` and `mod m`) and
`∀ h, j ⟨(h.val + 1) % 2, _⟩ = (j h + 1) % 2` (Bullet 2). -/
theorem counterexample_literal_invariant_j_contradiction (S : ℕ) :
    ¬ ∃ j : Fin 2 → ℕ,
        (∀ h : Fin 2, j h = S) ∧
        (∀ h : Fin 2, j ⟨(h.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ = (j h + 1) % 2) := by
  rintro ⟨j, hconst, hshift⟩
  have h0 := hshift ⟨0, by decide⟩
  have hj0 : j 0 = S := hconst 0
  have hj1 : j 1 = S := hconst 1
  have h0' : S = (S + 1) % 2 := by
    change j 1 = (j 0 + 1) % 2 at h0
    rw [hj0, hj1] at h0
    exact h0
  omega

/-- **Counterexample 4 (`main.tex:426`, literal Bullet 4 omitting thread phase)**:
On `T = [{false}, {true}]` and `P = [false, true]`, `HasMatch gdAB patAB` holds, yet thread
`h = 1` finishes with `(runThreads gdAB patAB ⟨1, _⟩).matched = false` because the unique match
starts at column `0 ≢ 1 (mod 2)`. -/
theorem counterexample_literal_invariant_m_phase :
    HasMatch gdAB patAB ∧ (runThreads gdAB patAB ⟨1, by decide⟩).matched = false := by
  have hmatch : HasMatch gdAB patAB :=
    (hasMatch_iff_inSegment_or_exists_thread gdAB (by decide) patAB).mpr
      (Or.inr ⟨⟨0, by decide⟩, by decide⟩)
  exact ⟨hmatch, by decide⟩

/-- **Counterexample 5 (`main.tex:338`, positive-sign initialization `j_{1,h} = h`)**:
On `m = 3`, `T = [{3}, {0}, {1}, {2}]`, `P = [0, 1, 2]` (unique match at column `1`, so
`f1Oracle T P 1` holds while `f1Oracle T P 2` fails), initializing `pref := h.val` (instead of
`(m - h.val) % m`) detects the match in thread `h = 2` rather than `h = 1`, showing that
`pref := h.val` detects columns `c ≡ -h (mod m)` rather than `c ≡ h (mod m)`. -/
theorem counterexample_positive_h_init_phase_sign :
    let gd3 : GDString (Fin 4) :=
      { numSegments := 4
        segments
          | ⟨0, _⟩ => singletonSeg Nat.one_pos (fun _ => 3)
          | ⟨1, _⟩ => singletonSeg Nat.one_pos (fun _ => 0)
          | ⟨2, _⟩ => singletonSeg Nat.one_pos (fun _ => 1)
          | ⟨3, _⟩ => singletonSeg Nat.one_pos (fun _ => 2) }
    let pat3 : Fin 3 → Fin 4
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 2
    f1Oracle gd3 pat3 ⟨1, by decide⟩ ∧
      ¬ f1Oracle gd3 pat3 ⟨2, by decide⟩ ∧
      (runFromInit gd3 pat3 { pref := 1, active := false, matched := false }
        gd3.numSegments).matched = false ∧
      (runFromInit gd3 pat3 { pref := 2, active := false, matched := false }
        gd3.numSegments).matched = true := by
  intro gd3 pat3
  have hshort : ∀ i : Fin gd3.numSegments, (gd3.segments i).width < 3 := by
    intro i; fin_cases i <;> decide
  have hf1 : f1Oracle gd3 pat3 ⟨1, by decide⟩ :=
    (runThreads_matched_iff_f1 gd3 (by decide) pat3 hshort ⟨1, by decide⟩).mp (by decide)
  refine ⟨hf1, ?_, by decide, by decide⟩
  rintro ⟨r, hcm, _, _⟩
  have hw : gd3.width = 4 := by decide
  change 2 + r * 3 + 3 ≤ gd3.width at hcm
  omega

end Counterexamples

/-! ### Non-Vacuity Witness: Figure 1 DNA Example -/

section Figure1Witness

/-- DNA encoding `A = 0, C = 1, G = 2, T = 3` for Figure 1 (`\label{fig:GD}`, `main.tex:204`). -/
@[expose] def dnaA : Fin 4 := 0
/-- DNA cytosine encoding `C = 1`. -/
@[expose] def dnaC : Fin 4 := 1
/-- DNA guanine encoding `G = 2`. -/
@[expose] def dnaG : Fin 4 := 2
/-- DNA thymine encoding `T = 3`. -/
@[expose] def dnaT : Fin 4 := 3

/-- The 5-segment GD string from Figure 1 (`\label{fig:GD}`, `main.tex:204`):
`T[1] = {ACG, TAA, CGT, GTA}`, `T[2] = {GATC, CGGT}`, `T[3] = {AC, GT, CA}`,
`T[4] = {TAAGT, ATGCA}`, `T[5] = {ACG, TTA}`. -/
@[expose] def figGD : GDString (Fin 4) where
  numSegments := 5
  segments
    | ⟨0, _⟩ =>
      { width := 3, card := 4, width_pos := by decide, card_pos := by decide
        strings
          | ⟨0, _⟩ => ![dnaA, dnaC, dnaG]
          | ⟨1, _⟩ => ![dnaT, dnaA, dnaA]
          | ⟨2, _⟩ => ![dnaC, dnaG, dnaT]
          | ⟨3, _⟩ => ![dnaG, dnaT, dnaA] }
    | ⟨1, _⟩ =>
      { width := 4, card := 2, width_pos := by decide, card_pos := by decide
        strings
          | ⟨0, _⟩ => ![dnaG, dnaA, dnaT, dnaC]
          | ⟨1, _⟩ => ![dnaC, dnaG, dnaG, dnaT] }
    | ⟨2, _⟩ =>
      { width := 2, card := 3, width_pos := by decide, card_pos := by decide
        strings
          | ⟨0, _⟩ => ![dnaA, dnaC]
          | ⟨1, _⟩ => ![dnaG, dnaT]
          | ⟨2, _⟩ => ![dnaC, dnaA] }
    | ⟨3, _⟩ =>
      { width := 5, card := 2, width_pos := by decide, card_pos := by decide
        strings
          | ⟨0, _⟩ => ![dnaT, dnaA, dnaA, dnaG, dnaT]
          | ⟨1, _⟩ => ![dnaA, dnaT, dnaG, dnaC, dnaA] }
    | ⟨4, _⟩ =>
      { width := 3, card := 2, width_pos := by decide, card_pos := by decide
        strings
          | ⟨0, _⟩ => ![dnaA, dnaC, dnaG]
          | ⟨1, _⟩ => ![dnaT, dnaT, dnaA] }

/-- The DNA pattern `P = GTGTTAA` of length `m = 7` from Figure 1 (`main.tex:204`). -/
@[expose] def figPattern : Fin 7 → Fin 4 :=
  ![dnaG, dnaT, dnaG, dnaT, dnaT, dnaA, dnaA]

/-- Verification of Figure 1 (`\label{fig:GD}`, `main.tex:204,246`): `figGD` has `n = 5` segments,
width `W = 17`, size `N = 42`, all `k_i < 7`, and `figPattern = GTGTTAA` matches starting at
0-indexed column `5` (1-indexed column `6`), detected by thread `h = 5`. -/
theorem figGD_witness :
    figGD.numSegments = 5 ∧ figGD.width = 17 ∧ figGD.size = 42 ∧
      (∀ i : Fin figGD.numSegments, (figGD.segments i).width < 7) ∧
      HasMatchAt figGD figPattern 5 ∧
      HasMatch figGD figPattern ∧
      (runThreads figGD figPattern ⟨5, by decide⟩).matched = true := by
  have hshort : ∀ i : Fin figGD.numSegments, (figGD.segments i).width < 7 := by
    intro i; fin_cases i <;> decide
  have hthread : (runThreads figGD figPattern ⟨5, by decide⟩).matched = true := by decide
  have hf1 : f1Oracle figGD figPattern ⟨5, by decide⟩ :=
    (runThreads_matched_iff_f1 figGD (by decide) figPattern hshort ⟨5, by decide⟩).mp hthread
  have hmatchAt : HasMatchAt figGD figPattern 5 := by
    rcases hf1 with ⟨q, hcm, choice, hchars⟩
    have hw : figGD.width = 17 := by decide
    change 5 + q * 7 + 7 ≤ figGD.width at hcm
    have hq0 : q = 0 := by omega
    subst hq0
    refine ⟨by simpa using hcm, choice, fun r => ?_⟩
    simpa using hchars r
  exact ⟨rfl, by decide, by decide, hshort, hmatchAt, ⟨5, hmatchAt⟩, hthread⟩

end Figure1Witness

end Papers.arxiv_2603_16297
