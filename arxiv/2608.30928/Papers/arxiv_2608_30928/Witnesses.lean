module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30928.Defs
public import Papers.arxiv_2608_30928.RunsAndConjugates
public import Papers.arxiv_2608_30928.Nondeterministic
public import Papers.arxiv_2608_30928.DelimiterAutomata
public import Papers.arxiv_2608_30928.Reversals
public import Papers.arxiv_2608_30928.DetVsNondet

import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses

Ground witnesses on concrete intended-domain words and automata verifying that the definitions and
theorem hypotheses across `Papers.arxiv_2608_30928` are jointly inhabited and non-degenerate.
-/

public section

namespace Papers.arxiv_2608_30928

/-- Concrete 2-state DFA accepting binary words whose last symbol is `true`. -/
private def lastBitDFA : DFA Bool Bool where
  step _ b := b
  start := false
  accept := {true}

private theorem lastBitDFA_eval_append_singleton (u : List Bool) (b : Bool) :
    lastBitDFA.eval (u ++ [b]) = b := by
  rw [DFA.eval_append_singleton]
  rfl

/-- Concrete non-degenerate witness for Section 2 (`thm_few_runs`, `cor_hamming_dist`):
the length-5 words `w = 01100` and `x = 00001` have `diffRuns w x = 2`, `listHammingDist w x = 3`,
and `sep w x = 2`. -/
theorem witness_few_runs_pair :
    let w : List Bool := [false, true, true, false, false]
    let x : List Bool := [false, false, false, false, true]
    w.length = 5 ∧ x.length = 5 ∧ w ≠ x ∧
      diffRuns w x = 2 ∧ listHammingDist w x = 3 ∧ sep w x = 2 := by
  intro w x
  have hne : w ≠ x := by decide
  have hdiff_len : (diffWord w x).length = 5 := by simp [w, x]
  have hget : ∀ i : ℕ, (diffWord w x)[i]?.getD false =
      ([false, true, true, false, true] : List Bool)[i]?.getD false := by
    intro i
    by_cases hi : i < 5
    · have hi' : i < (diffWord w x).length := by omega
      rw [List.getElem?_eq_getElem hi', Option.getD_some, diffWord_getElem hi',
        List.getElem?_eq_getElem hi, Option.getD_some]
      interval_cases i <;> rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by dsimp; omega)]
  have hprev : ∀ i : ℕ, prevBit (diffWord w x) i =
      prevBit [false, true, true, false, true] i := by
    intro i
    cases i with
    | zero => simp
    | succ j => simp [hget]
  have hbdy : boundarySet (diffWord w x) = {1, 3, 4, 5} := by
    ext i
    rw [mem_boundarySet_iff, hdiff_len, isBoundary_iff, hprev, hget]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hne_b⟩
      interval_cases i <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hruns : diffRuns w x = 2 := by
    have hcard := card_boundarySet_diffWord w x
    rw [hbdy] at hcard
    norm_num at hcard
    omega
  have hham : listHammingDist w x = 3 := by
    rw [listHammingDist_eq_card, hdiff_len]
    have hfilt : (Finset.range 5).filter (fun i ↦ (diffWord w x)[i]?.getD false = true) =
        {1, 2, 4} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, hget, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hi, ht⟩
        interval_cases i <;> simp_all
      · rintro (rfl | rfl | rfl) <;> decide
    rw [hfilt]
    decide
  have hsep : sep w x = 2 := by
    have hge : 2 ≤ sep w x := two_le_sep hne
    have hle : sep w x ≤ 2 := by
      have hsepM : DFASeparates lastBitDFA w x := by
        rw [dfaSeparates_iff, DFA.mem_accepts, DFA.mem_accepts]
        have hw : w = [false, true, true, false] ++ [false] := rfl
        have hx : x = [false, false, false, false] ++ [true] := rfl
        rw [hw, hx, lastBitDFA_eval_append_singleton, lastBitDFA_eval_append_singleton]
        simp [lastBitDFA]
      simpa using sep_le_card hsepM
    omega
  exact ⟨rfl, rfl, hne, hruns, hham, hsep⟩

/-- Concrete non-degenerate witness for Section 3 (`thm_conjugates`, `prop_conjugate_lower`,
`prop_small_shift`): the length-6 word `W = 100010` differs from its shift `W.rotate 2`,
giving `2 ≤ sep W (W.rotate 2) ≤ R 6 2 ≤ 5` and `S 2 ≤ R 6 2`. -/
theorem witness_conjugate_pair :
    let W : List Bool := [true, false, false, false, true, false]
    W.length = 6 ∧ W ≠ W.rotate 2 ∧ 2 ≤ R 6 2 ∧ S 2 ≤ R 6 2 ∧ R 6 2 ≤ 5 := by
  intro W
  have hne : W ≠ W.rotate 2 := by decide
  have h2_le : 2 ≤ R 6 2 := le_trans (two_le_sep hne) (sep_rotate_le_R rfl hne)
  have hS_le : S 2 ≤ R 6 2 := by
    have h := prop_conjugate_lower (n := 6) (k := 2) (by omega) (by omega)
    simpa using h
  have hR_le : R 6 2 ≤ 5 := by
    have h := prop_small_shift_explicit (n := 6) (k := 2) (by omega) (by omega)
    omega
  exact ⟨rfl, hne, h2_le, hS_le, hR_le⟩

/-- Concrete non-degenerate witness for Section 4.1 (`thm_nsep_asymmetry`, `A_bounds`):
at `s = 2`, the equal-length words `asymWordU 2` and `asymWordV 2` differ in 2 positions and
satisfy `4 < nsep (asymWordU 2) (asymWordV 2)` and `nsep (asymWordV 2) (asymWordU 2) ≤ 3`,
giving `5 ≤ A 3 ≤ 8`. -/
theorem witness_nsep_asymmetry :
    (asymWordU 2).length = (asymWordV 2).length ∧
      listHammingDist (asymWordU 2) (asymWordV 2) = 2 ∧
      4 < nsep (asymWordU 2) (asymWordV 2) ∧
      nsep (asymWordV 2) (asymWordU 2) ≤ 3 ∧
      5 ≤ A 3 ∧ A 3 ≤ 8 := by
  have hA := A_bounds (q := 3) (by omega)
  exact ⟨asymWords_length_eq 2, asymWords_hammingDist_eq_two 2, asymWord_nsep_gt 2,
    asymWord_nsep_le 2 (by omega), by omega, by omega⟩

/-- Concrete non-degenerate witness for Section 5.1 (`lem_delimiter_automata`):
for `k = 2`, `@ 2 2 # ∈ delimLang 2` whereas `@ 1 2 # ∉ delimLang 2`, and their reversals are
separated by a DFA of size at most `6`. -/
theorem witness_delimiter_automaton :
    let u : List DelimSym := [.atSym, .two, .two, .hash]
    let v : List DelimSym := [.atSym, .one, .two, .hash]
    u ∈ delimLang 2 ∧ v ∉ delimLang 2 ∧
      2 ≤ sep u.reverse v.reverse ∧ sep u.reverse v.reverse ≤ 6 := by
  intro u v
  have hgood_v : ([.one, .two, .hash] : List DelimSym) ∈ goodLang 2 := by
    rw [mem_goodLang_iff]
    refine ⟨[[.one, .two, .hash]], by simp, ?_, by simp⟩
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [mem_goodBlock_iff]
    refine ⟨[], [.two], by simp, ?_, rfl, by simp⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact isDigit_two
  have hnot_good_u : ([.two, .two, .hash] : List DelimSym) ∉ goodLang 2 := by
    rw [mem_goodLang_iff]
    rintro ⟨bs, hne, hbs, hflat⟩
    cases bs with
    | nil => exact hne rfl
    | cons b bs' =>
      have hb := hbs b List.mem_cons_self
      rw [mem_goodBlock_iff] at hb
      rcases hb with ⟨x, y, _, _, _, rfl⟩
      have h1_mem : DelimSym.one ∈ (x ++ [.one] ++ y ++ [.hash]) ++ bs'.flatten := by simp
      rw [← List.flatten_cons, ← hflat] at h1_mem
      simp at h1_mem
  have hu_mem : u ∈ delimLang 2 := by
    apply delimLang_cons_at
    rw [mem_goodLangCompl_iff]
    refine ⟨mem_gammaLang_iff.mpr (by decide), hnot_good_u⟩
  have hv_not : v ∉ delimLang 2 := by
    intro hv
    have hcomp := at_subword_mem_goodLangCompl_of_mem_delimLang (k := 2) (p := []) (s := [])
      (z := [.one, .two, .hash]) (by decide) (by
        have hvv : v ++ [.atSym] ∈ delimLang 2 := by
          have hat : [.atSym] ∈ delimLang 2 := by
            apply delimLang_cons_at
            rw [mem_goodLangCompl_iff]
            refine ⟨mem_gammaLang_iff.mpr (by decide), ?_⟩
            rw [mem_goodLang_iff]
            rintro ⟨bs, hne, hbs, hflat⟩
            cases bs with
            | nil => exact hne rfl
            | cons b bs' =>
              have hb := hbs b List.mem_cons_self
              rw [mem_goodBlock_iff] at hb
              rcases hb with ⟨x, y, _, _, _, rfl⟩
              have hlen := congrArg List.length hflat
              simp at hlen
          exact delimLang_append hv hat
        simpa [v] using hvv)
    exact (mem_goodLangCompl_iff.mp hcomp).2 hgood_v
  have hne_rev : u.reverse ≠ v.reverse := by decide
  have hge : 2 ≤ sep u.reverse v.reverse := two_le_sep hne_rev
  have hle : sep u.reverse v.reverse ≤ 6 := by
    obtain ⟨σ, _, M, hcard, hacc⟩ := lem_delimiter_automata 2 (by omega)
    have hsepM : DFASeparates M u.reverse v.reverse := by
      rw [dfaSeparates_iff, hacc]
      change (u.reverse.reverse ∈ delimLang 2) ≠ (v.reverse.reverse ∈ delimLang 2)
      rw [List.reverse_reverse, List.reverse_reverse]
      intro h
      exact hv_not (h.mp hu_mem)
    have hle_card := sep_le_card hsepM
    omega
  exact ⟨hu_mem, hv_not, hge, hle⟩

/-- Concrete non-degenerate witness for Section 5.3 (`lem_palindromic_code`):
encoding `[.atSym, .one, .two, .hash]` produces a length-12 binary word commuting with reversal. -/
theorem witness_palindromic_code :
    let w : List DelimSym := [.atSym, .one, .two, .hash]
    (palindromicEncode w).length = 12 ∧
      (palindromicEncode w).reverse = palindromicEncode w.reverse := by
  intro w
  exact ⟨by rw [palindromicEncode_length]; rfl, palindromicEncode_reverse w⟩

end Papers.arxiv_2608_30928

end
