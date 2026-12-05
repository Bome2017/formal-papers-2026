module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.PrefixLetterVec

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# General-Case Antemer Recurrence (Section 3.2, Proposition `prop:antemer:general_case`)

This module formalizes the general-case antemer recurrence (`\label{prop:antemer:general_case}`)
from Section 3.2 (`antemers.tex`) of Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël
Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer*
(`arXiv:2602.03337v1`):

For `0 < i < min αlen (iMax w γ + 1)` (with `1 ≤ m`):
$$A_i(\alpha) = |\Sigma_A^{=0}(i)| \cdot A(\alpha - (i + 1)) +
  \sum_{a \in \Sigma_A^{\neq 0}(i)} \sum_{i' = i - \mathbf{T}_i(a) + 2}^{i_{\max}}
    A_{i'}(\alpha - \mathbf{T}_i(a) + 1).$$

## Main declarations

- `Papers.arxiv_2602_03337.take_add_singleton_of_prefixLetterVec_ne_zero`: prefix extension
  identity when $\mathbf{T}_i(a) \neq 0$.
- `Papers.arxiv_2602_03337.antemerCountPrefix_general`: general recurrence for $A_i(\alpha)$
  (Proposition `\label{prop:antemer:general_case}`).

## Source correspondence

- `antemers.tex` (Section 3.2, lines 48–58):
  - `\label{prop:antemer:general_case}`: `antemerCountPrefix_general`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section GeneralCase

variable {α : Type*} {m : ℕ} [AddCommGroup α] [LinearOrder α]

private theorem antemer_prefix_factor_at_zero'
    (w γ : List.Vector α m) {i : ℕ} (him : i < m) (a : α) (rest : List α)
    (ha_ne : a ≠ w.toList[i]'(by rw [vec_len w]; omega)) :
    wordXor w.toList γ.toList <
        wordXor (factorAt (w.toList.take i ++ [a] ++ rest ++ w.toList) 0 m) γ.toList ↔
      w.toList[i]'(by rw [vec_len w]; omega) + γ.toList[i]'(by rw [vec_len γ]; omega) <
        a + γ.toList[i]'(by rw [vec_len γ]; omega) := by
  have hw : w.toList.length = m := w.2
  have hg : γ.toList.length = m := γ.2
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  have hL_len : L.length = i + 1 + rest.length :=
    length_take_append_singleton_append w.toList rest hw (le_of_lt him) a
  have hfac_len : (factorAt (L ++ w.toList) 0 m).length = m := by
    apply length_factorAt
    rw [List.length_append, hL_len, hw]
    omega
  have hlen1 : i < (wordXor w.toList γ.toList).length := by
    rw [length_wordXor, hw, hg, min_self]; exact him
  have hlen2 : i < (wordXor (factorAt (L ++ w.toList) 0 m) γ.toList).length := by
    rw [length_wordXor, hfac_len, hg, min_self]; exact him
  have htake : (wordXor w.toList γ.toList).take i =
      (wordXor (factorAt (L ++ w.toList) 0 m) γ.toList).take i := by
    rw [wordXor_take, wordXor_take]
    congr 1
    rw [take_factorAt _ _ _ _ (le_of_lt him), factorAt_def, List.drop_zero]
    simp only [L, List.append_assoc]
    exact (take_take_append_cons w.toList (rest ++ w.toList) hti_le a).symm
  have hg1 : (wordXor w.toList γ.toList)[i]'hlen1 =
      w.toList[i]'(by omega) + γ.toList[i]'(by omega) :=
    getElem_wordXor w.toList γ.toList i (by omega) (by omega)
  have hg2 : (wordXor (factorAt (L ++ w.toList) 0 m) γ.toList)[i]'hlen2 =
      a + γ.toList[i]'(by omega) := by
    rw [getElem_wordXor (factorAt (L ++ w.toList) 0 m) γ.toList i
      (by rw [hfac_len]; exact him) (by omega)]
    congr 1
    rw [getElem_factorAt_eq (L ++ w.toList) 0 m i i him
      (by rw [List.length_append, hL_len, hw]; omega) (Nat.zero_add i)]
    simp only [L, List.append_assoc]
    exact getElem_take_append_cons w.toList (rest ++ w.toList) hti_le a
  have hne : (wordXor w.toList γ.toList)[i]'hlen1 ≠
      (wordXor (factorAt (L ++ w.toList) 0 m) γ.toList)[i]'hlen2 := by
    rw [hg1, hg2]
    exact fun h ↦ ha_ne.symm ((xor_right_inj _ _ _).mp h)
  rw [list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 htake hne, hg1, hg2]

private theorem antemer_prefix_factor_at_pos_lt [Fintype α]
    (w γ : List.Vector α m) {i r : ℕ} (hr1 : 1 ≤ r) (hri : r < i) (him : i < m)
    (hi_imax : i ≤ iMax w γ) (a : α) (rest : List α)
    (ha_strict : autocorrEq w γ i (r + 1) = 1 →
      a ∈ specAlphabet w γ (i + 1 - r)) :
    wordXor w.toList γ.toList <
      wordXor (factorAt (w.toList.take i ++ [a] ++ rest ++ w.toList) r m) γ.toList := by
  have hw : w.toList.length = m := w.2
  have hg : γ.toList.length = m := γ.2
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  set j := r + 1
  set len := i - r
  have hj2 : 2 ≤ j := by omega
  have hji : j ≤ i := by omega
  have hL_len : L.length = i + 1 + rest.length :=
    length_take_append_singleton_append w.toList rest hw (le_of_lt him) a
  have hfac_len : (factorAt (L ++ w.toList) r m).length = m := by
    apply length_factorAt; rw [List.length_append, hL_len, hw]; omega
  have htake_fac : (factorAt (L ++ w.toList) r m).take len = (w.toList.drop r).take len := by
    rw [take_factorAt _ _ _ _ (by omega), factorAt_def]
    have hL_take : (L ++ w.toList).take i = w.toList.take i := by
      simp only [L, List.append_assoc]
      exact take_take_append_cons w.toList (rest ++ w.toList) hti_le a
    have h1 : ((L ++ w.toList).drop r).take len =
        (((L ++ w.toList).take i).drop r).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (w.toList.drop r).take len = ((w.toList.take i).drop r).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, hL_take, ← h2]
  rcases autocorr_trichotomy w γ i j with hlt | heq | hgt
  · exact absurd hlt (autocorrLt_eq_zero_of_le_iMax w γ (by omega) hj2 hji hi_imax)
  · have hlen1 : len < (wordXor w.toList γ.toList).length := by
      rw [length_wordXor, hw, hg, min_self]; omega
    have hlen2 : len < (wordXor (factorAt (L ++ w.toList) r m) γ.toList).length := by
      rw [length_wordXor, hfac_len, hg, min_self]; omega
    have htake : (wordXor w.toList γ.toList).take len =
        (wordXor (factorAt (L ++ w.toList) r m) γ.toList).take len := by
      rw [wordXor_take, wordXor_take, htake_fac]
      have h1 := (autocorrEq_eq_one_iff w γ i j).mp heq
      have hlen_eq : i + 1 - j = len := by omega
      have hj_eq : j - 1 = r := by omega
      rw [hlen_eq, hj_eq] at h1
      exact h1.symm
    have hg1 : (wordXor w.toList γ.toList)[len]'hlen1 =
        w.toList[len]'(by omega) + γ.toList[len]'(by omega) :=
      getElem_wordXor w.toList γ.toList len (by omega) (by omega)
    have hg2 : (wordXor (factorAt (L ++ w.toList) r m) γ.toList)[len]'hlen2 =
        a + γ.toList[len]'(by omega) := by
      rw [getElem_wordXor (factorAt (L ++ w.toList) r m) γ.toList len
        (by rw [hfac_len]; omega) (by omega)]
      congr 1
      rw [getElem_factorAt_eq (L ++ w.toList) r m len i (by omega)
        (by rw [List.length_append, hL_len, hw]; omega) (by omega)]
      simp only [L, List.append_assoc]
      exact getElem_take_append_cons w.toList (rest ++ w.toList) hti_le a
    have hmem := ha_strict heq
    rw [mem_specAlphabet_iff w γ (by omega) (by omega)] at hmem
    have hidx_eq : i + 1 - r - 1 = len := by omega
    apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 htake
    rw [hg1, hg2]
    exact (add_lt_add_of_idx_eq w.toList γ.toList a hidx_eq (by omega) (by omega)).mp hmem
  · apply list_lt_of_take_lt (n := len)
    rw [wordXor_take, wordXor_take, htake_fac]
    have h1 := (autocorrGt_eq_one_iff w γ i j).mp hgt
    have hlen_eq : i + 1 - j = len := by omega
    have hj_eq : j - 1 = r := by omega
    rw [hlen_eq, hj_eq] at h1
    exact h1

private theorem antemer_prefix_factor_at_eq [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    (a : α) (rest : List α) (ha_strict : a ∈ specAlphabet w γ 1) :
    wordXor w.toList γ.toList <
      wordXor (factorAt (w.toList.take i ++ [a] ++ rest ++ w.toList) i m) γ.toList := by
  obtain ⟨hw, hg⟩ : w.toList.length = m ∧ γ.toList.length = m := ⟨w.2, γ.2⟩
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  have hL_len : L.length = i + 1 + rest.length :=
    length_take_append_singleton_append w.toList rest hw (le_of_lt him) a
  have hfac_len : (factorAt (L ++ w.toList) i m).length = m := by
    apply length_factorAt; rw [List.length_append, hL_len, hw]; omega
  have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
    rw [length_wordXor, hw, hg, min_self]; omega
  have hlen2 : 0 < (wordXor (factorAt (L ++ w.toList) i m) γ.toList).length := by
    rw [length_wordXor, hfac_len, hg, min_self]; omega
  apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 (by simp)
  have hgetL : (L ++ w.toList)[i]'(by rw [List.length_append, hL_len, hw]; omega) = a := by
    simp only [L, List.append_assoc]
    exact getElem_take_append_cons w.toList (rest ++ w.toList) hti_le a
  rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
    getElem_wordXor (factorAt (L ++ w.toList) i m) γ.toList 0
      (by rw [hfac_len]; omega) (by omega),
    getElem_factorAt_eq (L ++ w.toList) i m 0 i (by omega)
      (by rw [List.length_append, hL_len, hw]; omega) (Nat.add_zero i), hgetL]
  exact (mem_specAlphabet_iff w γ le_rfl (by omega) a).mp ha_strict

private theorem antemer_append_iff_of_prefixLetterVec_zero
    [Fintype α] (w γ : List.Vector α m) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < m) (hi_imax : i ≤ iMax w γ)
    {a : α} (ha : a ∈ antemerAlphabet w γ i) (hT0 : prefixLetterVec w γ i a = 0)
    (rest : List α) :
    isAntemer w γ (w.toList.take i ++ [a] ++ rest) ↔ isAntemer w γ rest := by
  have hw : w.toList.length = m := w.2
  set L := w.toList.take i ++ [a] ++ rest
  have hti : (w.toList.take i).length = i := by simp [hw, le_of_lt him]
  have hLlen : L.length = i + 1 + rest.length := by
    simp only [L, List.length_append, List.length_singleton, hti]
  rw [mem_antemerAlphabet_iff w γ hi1 him] at ha
  obtain ⟨ha_succ, ha_one, ha_mid⟩ := ha
  obtain ⟨hne_a0, hne_mid⟩ := prefixLetterVec_eq_zero_props w γ hi1 (le_of_lt him) a hT0
  have ha_spec1 : a ∈ specAlphabet w γ 1 := by
    rcases Finset.mem_insert.mp ha_one with h0 | h1
    · exact (hne_a0 h0).elim
    · exact h1
  have hlen_ia : (w.toList.take i ++ [a]).length = i + 1 := by simp [hti]
  constructor
  · intro hant r hr
    have hr' : i + 1 + r < L.length := by rw [hLlen]; omega
    have hfac : factorAt (rest ++ w.toList) r m =
        factorAt (L ++ w.toList) (i + 1 + r) m := by
      have hsplit : L ++ w.toList = (w.toList.take i ++ [a]) ++ (rest ++ w.toList) := by
        simp only [L, List.append_assoc]
      rw [hsplit]
      have h := factorAt_append_add (w.toList.take i ++ [a]) (rest ++ w.toList) r m
      rw [hlen_ia] at h
      exact h.symm
    rw [hfac]
    exact hant (i + 1 + r) hr'
  · intro hrest r hr
    rw [hLlen] at hr
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · rw [antemer_prefix_factor_at_zero' w γ him a rest
        (ne_of_mem_specAlphabet w γ (by omega) him ha_succ)]
      exact (mem_specAlphabet_iff w γ (by omega) him a).mp ha_succ
    · rcases lt_trichotomy r i with hri | rfl | hir
      · apply antemer_prefix_factor_at_pos_lt w γ hr0 hri him hi_imax a rest
        intro heq
        rcases Finset.mem_insert.mp (ha_mid (r + 1) (by omega) (by omega) heq) with h_eq | h_spec
        · exact absurd h_eq (hne_mid (r + 1) (by omega) (by omega) heq)
        · have hidx : i + 2 - (r + 1) = i + 1 - r := by omega
          rwa [hidx] at h_spec
      · exact antemer_prefix_factor_at_eq w γ hi1 him a rest ha_spec1
      · set r' := r - (i + 1)
        have hr' : r' < rest.length := by omega
        have hfac : factorAt (L ++ w.toList) r m = factorAt (rest ++ w.toList) r' m := by
          have hsplit : L ++ w.toList = (w.toList.take i ++ [a]) ++ (rest ++ w.toList) := by
            simp only [L, List.append_assoc]
          have hr_eq : r = (w.toList.take i ++ [a]).length + r' := by omega
          rw [hsplit, hr_eq, factorAt_append_add]
        rw [hfac]
        exact hrest r' hr'

private theorem antemer_append_iff_of_prefixLetterVec_ne_zero
    [Module (ZMod 2) α] [Fintype α]
    (w γ : List.Vector α m) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < m) (hi_imax : i ≤ iMax w γ)
    {a : α} (ha : a ∈ antemerAlphabet w γ i) (hTne : prefixLetterVec w γ i a ≠ 0)
    (rest : List α) :
    let t := prefixLetterVec w γ i a
    isAntemer w γ (w.toList.take i ++ [a] ++ rest) ↔
      isAntemer w γ (w.toList.take (i + 1 - t) ++ [a] ++ rest) := by
  have hw : w.toList.length = m := w.2
  dsimp only
  set t := prefixLetterVec w γ i a
  set L := w.toList.take i ++ [a] ++ rest
  set yRem := w.toList.take (i + 1 - t) ++ [a] ++ rest
  obtain ⟨ht2, hti1, hcases, hmin_prop⟩ :=
    prefixLetterVec_ne_zero_props w γ hi1 (le_of_lt him) a hTne
  rw [mem_antemerAlphabet_iff w γ hi1 him] at ha
  obtain ⟨ha_succ, ha_one, ha_mid⟩ := ha
  have hw_split : w.toList.take i = w.toList.take (t - 1) ++ w.toList.take (i + 1 - t) := by
    rcases hcases with ⟨ht_eq, _⟩ | ⟨hti, heq, _⟩
    · have ht_eq' : t = i + 1 := ht_eq
      rw [ht_eq']
      simp
    · have hsum : (t - 1) + (i + 1 - t) = i := by omega
      conv_lhs => rw [← hsum, List.take_add]
      rw [wordXor_take_eq_take_of_autocorrEq w γ heq]
  have hL_split : L = w.toList.take (t - 1) ++ yRem := by
    simp only [L, yRem, hw_split, List.append_assoc]
  have hwt1 : (w.toList.take (t - 1)).length = t - 1 := by simp [hw]; omega
  constructor
  · intro hant r' hr'
    have hfac : factorAt (yRem ++ w.toList) r' m =
        factorAt (L ++ w.toList) ((t - 1) + r') m := by
      have h := factorAt_append_add (w.toList.take (t - 1)) (yRem ++ w.toList) r' m
      have hsplit : L ++ w.toList = w.toList.take (t - 1) ++ (yRem ++ w.toList) := by
        rw [hL_split, List.append_assoc]
      rw [hsplit]
      conv_rhs => arg 2; rw [← hwt1]
      exact h.symm
    rw [hfac]
    apply hant ((t - 1) + r')
    rw [hL_split, List.length_append, hwt1]
    exact Nat.add_lt_add_left hr' (t - 1)
  · intro hyRem r hr
    rw [hL_split, List.length_append, hwt1] at hr
    rcases lt_or_ge r (t - 1) with hrt | htr
    · rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
      · rw [antemer_prefix_factor_at_zero' w γ him a rest
          (ne_of_mem_specAlphabet w γ (by omega) him ha_succ)]
        exact (mem_specAlphabet_iff w γ (by omega) him a).mp ha_succ
      · have hri : r < i := by omega
        apply antemer_prefix_factor_at_pos_lt w γ hr0 hri him hi_imax a rest
        intro heq
        have hne_a := hmin_prop (r + 1) (by omega) (by omega) (by omega) heq
        rcases Finset.mem_insert.mp (ha_mid (r + 1) (by omega) (by omega) heq) with h_eq | h_spec
        · exact absurd h_eq hne_a
        · have hidx : i + 2 - (r + 1) = i + 1 - r := by omega
          rwa [hidx] at h_spec
    · have hr' : r - (t - 1) < yRem.length := Nat.sub_lt_left_of_lt_add htr hr
      have hfac : factorAt (L ++ w.toList) r m =
          factorAt (yRem ++ w.toList) (r - (t - 1)) m := by
        rw [hL_split, List.append_assoc,
          factorAt_append_right _ _ _ _ (by rw [hwt1]; exact htr), hwt1]
      rw [hfac]
      exact hyRem (r - (t - 1)) hr'

/-- Appending `a` to the `(i + 1 - T_i(a))`-prefix of `w` yields the `(i + 2 - T_i(a))`-prefix
whenever $\mathbf{T}_i(a) \neq 0$. -/
theorem take_add_singleton_of_prefixLetterVec_ne_zero
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    {a : α} (hTne : prefixLetterVec w γ i a ≠ 0) :
    let t := prefixLetterVec w γ i a
    w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) := by
  have hw : w.toList.length = m := w.2
  dsimp only
  set t := prefixLetterVec w γ i a
  obtain ⟨ht2, hti1, hcases, _⟩ := prefixLetterVec_ne_zero_props w γ hi1 him a hTne
  rcases hcases with ⟨ht_eq, ha0⟩ | ⟨hti, _, hat⟩
  · have ht_eq' : t = i + 1 := ht_eq
    have h1 : i + 1 - t = 0 := by omega
    have h2 : i + 2 - t = 1 := by omega
    rw [h1, h2]
    exact take_add_singleton_getElem w.toList (by omega) a ha0
  · have hsum : i + 2 - t = (i + 1 - t) + 1 := by omega
    rw [hsum]
    exact take_add_singleton_getElem w.toList (by omega) a hat

private noncomputable def antemerZeroFiberEquiv [Fintype α]
    (w γ : List.Vector α m) {i αlen : ℕ}
    (hi1 : 1 ≤ i) (him : i < m) (hi_imax : i ≤ iMax w γ) (hiα : i < αlen) :
    {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
        prefixLetterVec w γ i (y.toList[i]'(by rw [vec_len y]; omega)) = 0} ≃
      antemerAlphabetZero w γ i ×
        {y' : List.Vector α (αlen - (i + 1)) // isAntemer w γ y'.toList} where
  toFun
    | ⟨y, hant, hlcp, hT0⟩ =>
      have hy : y.toList.length = αlen := y.2
      let a := y.toList[i]'(by omega)
      let ha : a ∈ antemerAlphabetZero w γ i :=
        Finset.mem_filter.mpr ⟨antemer_next_letter_mem w γ hi1 him hiα hant hlcp, hT0⟩
      let rest : List.Vector α (αlen - (i + 1)) := ⟨y.toList.drop (i + 1), by simp [hy]⟩
      have hdecomp : y.toList = w.toList.take i ++ [a] ++ rest.toList := by
        have h1 := List.take_append_drop (i + 1) y.toList
        have h2 : y.toList.take (i + 1) = y.toList.take i ++ [a] :=
          List.take_succ_eq_append_getElem (by omega)
        have h3 : y.toList.take i = w.toList.take i :=
          take_eq_of_le_lcp y.toList w.toList i (by omega)
        rw [h2, h3] at h1
        exact h1.symm
      ⟨⟨a, ha⟩, ⟨rest, by
        rw [hdecomp] at hant
        exact (antemer_append_iff_of_prefixLetterVec_zero w γ hi1 him hi_imax
          (Finset.mem_filter.mp ha).1 hT0 rest.toList).mp hant⟩⟩
  invFun
    | ⟨⟨a, ha⟩, ⟨rest, hrest⟩⟩ =>
      have hw : w.toList.length = m := w.2
      have hrest_len : rest.toList.length = αlen - (i + 1) := rest.2
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hT0 := (Finset.mem_filter.mp ha).2
      let y : List.Vector α αlen :=
        ⟨w.toList.take i ++ [a] ++ rest.toList, by simp [hw, hrest_len]; omega⟩
      have hy_eq : y.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
      ⟨y, by
        have hy : y.toList.length = αlen := y.2
        have hti_le : i ≤ w.toList.length := by omega
        have hget : y.toList[i]'(by omega) = a :=
          getElem_eq_of_eq_take_append y.toList w.toList rest.toList (by omega) hti_le a hy_eq
        refine ⟨?_, ?_, ?_⟩
        · exact (antemer_append_iff_of_prefixLetterVec_zero w γ hi1 him hi_imax
            ha_mem hT0 rest.toList).mpr hrest
        · rw [lcp_eq_iff]
          refine ⟨by omega, by omega,
            take_eq_of_eq_take_append y.toList w.toList rest.toList hti_le a hy_eq, fun hx _ ↦ ?_⟩
          have hget' : y.toList[i]'hx = a :=
            getElem_eq_of_eq_take_append y.toList w.toList rest.toList hx hti_le a hy_eq
          rw [hget']
          exact ne_of_mem_antemerAlphabet w γ hi1 him ha_mem
        · exact hget.symm ▸ hT0⟩
  left_inv := by
    rintro ⟨y, hant, hlcp, hT0⟩
    have hy : y.toList.length = αlen := y.2
    apply Subtype.ext; apply List.Vector.toList_injective
    have h1 := List.take_append_drop (i + 1) y.toList
    have h2 : y.toList.take (i + 1) = y.toList.take i ++ [y.toList[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have h3 : y.toList.take i = w.toList.take i := take_eq_of_le_lcp y.toList w.toList i (by omega)
    change w.toList.take i ++ [y.toList[i]'(by omega)] ++ y.toList.drop (i + 1) = y.toList
    rw [← h3, ← h2]
    exact h1
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨rest, hrest⟩⟩
    have hw : w.toList.length = m := w.2
    have hti_le : i ≤ w.toList.length := by omega
    have hti : (w.toList.take i).length = i := List.length_take_of_le hti_le
    ext1
    · exact Subtype.ext (getElem_take_append_singleton_append w.toList rest.toList hti_le a)
    · apply Subtype.ext; apply List.Vector.toList_injective
      have hlen_ia : (w.toList.take i ++ [a]).length = i + 1 := by simp [hti]
      change ((w.toList.take i ++ [a]) ++ rest.toList).drop (i + 1) = rest.toList
      rw [List.drop_append_of_le_length (le_of_eq hlen_ia.symm)]
      simp [hlen_ia]

private noncomputable def antemerNonzeroFiberEquiv
    [Module (ZMod 2) α] [Fintype α]
    (w γ : List.Vector α m) {i αlen : ℕ}
    (hi1 : 1 ≤ i) (him : i < m) (hi_imax : i ≤ iMax w γ) (hiα : i < αlen)
    (a : α) (ha : a ∈ antemerAlphabetNonzero w γ i) :
    {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
        y.toList[i]'(by rw [vec_len y]; omega) = a} ≃
      {yRem : List.Vector α (αlen - prefixLetterVec w γ i a + 1) //
        isAntemer w γ yRem.toList ∧
          i + 2 - prefixLetterVec w γ i a ≤ lcp yRem.toList w.toList} where
  toFun
    | ⟨y, hant, hlcp, hya⟩ =>
      have hw : w.toList.length = m := w.2
      have hy : y.toList.length = αlen := y.2
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hTne := (Finset.mem_filter.mp ha).2
      let t := prefixLetterVec w γ i a
      have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (le_of_lt him) a hTne
      have ht2 : 2 ≤ t := ht_bounds.1
      have hti1 : t ≤ i + 1 := ht_bounds.2.1
      let rest : List.Vector α (αlen - (i + 1)) := ⟨y.toList.drop (i + 1), by simp [hy]⟩
      have hrest_len : rest.toList.length = αlen - (i + 1) := rest.2
      have hdecomp : y.toList = w.toList.take i ++ [a] ++ rest.toList := by
        have h1 := List.take_append_drop (i + 1) y.toList
        have h2 : y.toList.take (i + 1) = y.toList.take i ++ [a] :=
          (take_add_singleton_getElem y.toList (by omega) a hya.symm).symm
        have h3 : y.toList.take i = w.toList.take i :=
          take_eq_of_le_lcp y.toList w.toList i (by omega)
        rw [h2, h3] at h1
        exact h1.symm
      let yRem : List.Vector α (αlen - t + 1) :=
        ⟨w.toList.take (i + 1 - t) ++ [a] ++ rest.toList, by
          simp only [List.length_append, List.length_singleton, List.length_take, hw, hrest_len]
          omega⟩
      have hyRem_def : yRem.toList = w.toList.take (i + 1 - t) ++ [a] ++ rest.toList := rfl
      ⟨yRem, by
        have hyRem_len : yRem.toList.length = αlen - t + 1 := yRem.2
        refine ⟨?_, ?_⟩
        · rw [hdecomp] at hant
          exact (antemer_append_iff_of_prefixLetterVec_ne_zero w γ hi1 him hi_imax
            ha_mem hTne rest.toList).mp hant
        · have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) :=
            take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 (le_of_lt him) hTne
          have hyRem_eq : yRem.toList = w.toList.take (i + 2 - t) ++ rest.toList := by
            rw [hyRem_def, hpref]
          apply le_lcp_of_take_eq yRem.toList w.toList (i + 2 - t) (by omega) (by omega)
          rw [hyRem_eq]
          have hlen_p : (w.toList.take (i + 2 - t)).length = i + 2 - t := by simp [hw]; omega
          rw [List.take_append_of_le_length (le_of_eq hlen_p.symm)]
          simp⟩
  invFun
    | ⟨yRem, hyRem, hlcp_ge⟩ =>
      have hw : w.toList.length = m := w.2
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hTne := (Finset.mem_filter.mp ha).2
      let t := prefixLetterVec w γ i a
      have hyRem_len : yRem.toList.length = αlen - t + 1 := yRem.2
      have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (le_of_lt him) a hTne
      have ht2 : 2 ≤ t := ht_bounds.1
      have hti1 : t ≤ i + 1 := ht_bounds.2.1
      have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) :=
        take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 (le_of_lt him) hTne
      let rest : List.Vector α (αlen - (i + 1)) :=
        ⟨yRem.toList.drop (i + 2 - t), by simp only [List.length_drop, hyRem_len]; omega⟩
      have hrest_len : rest.toList.length = αlen - (i + 1) := rest.2
      have hyRem_eq : yRem.toList = w.toList.take (i + 1 - t) ++ [a] ++ rest.toList := by
        have h1 := List.take_append_drop (i + 2 - t) yRem.toList
        have htake : yRem.toList.take (i + 2 - t) = w.toList.take (i + 2 - t) :=
          take_eq_of_le_lcp yRem.toList w.toList (i + 2 - t) (by omega)
        rw [htake, ← hpref] at h1
        exact h1.symm
      let y : List.Vector α αlen :=
        ⟨w.toList.take i ++ [a] ++ rest.toList, by
          simp only [List.length_append, List.length_singleton, List.length_take, hw, hrest_len]
          omega⟩
      have hy_def : y.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
      ⟨y, by
        have hy : y.toList.length = αlen := y.2
        have hti_le : i ≤ w.toList.length := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hyRem_eq] at hyRem
          exact (antemer_append_iff_of_prefixLetterVec_ne_zero w γ hi1 him hi_imax
            ha_mem hTne rest.toList).mpr hyRem
        · rw [lcp_eq_iff]
          refine ⟨by omega, by omega,
            take_eq_of_eq_take_append y.toList w.toList rest.toList hti_le a hy_def,
            fun hx _ ↦ ?_⟩
          have hget' : y.toList[i]'hx = a :=
            getElem_eq_of_eq_take_append y.toList w.toList rest.toList hx hti_le a hy_def
          rw [hget']
          exact ne_of_mem_antemerAlphabet w γ hi1 him ha_mem
        · exact getElem_eq_of_eq_take_append y.toList w.toList rest.toList
            (by omega) hti_le a hy_def⟩
  left_inv := by
    rintro ⟨y, hant, hlcp, hya⟩
    have hw : w.toList.length = m := w.2
    have hy : y.toList.length = αlen := y.2
    let hTne := (Finset.mem_filter.mp ha).2
    set t := prefixLetterVec w γ i a
    have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (le_of_lt him) a hTne
    have ht2 : 2 ≤ t := ht_bounds.1
    have hti1 : t ≤ i + 1 := ht_bounds.2.1
    apply Subtype.ext; apply List.Vector.toList_injective
    have hlen_p : (w.toList.take (i + 1 - t) ++ [a]).length = i + 2 - t := by simp [hw]; omega
    have hdrop : ((w.toList.take (i + 1 - t) ++ [a]) ++ y.toList.drop (i + 1)).drop (i + 2 - t) =
        y.toList.drop (i + 1) := by
      rw [List.drop_append_of_le_length (le_of_eq hlen_p.symm)]
      simp [hlen_p]
    have h1 := List.take_append_drop (i + 1) y.toList
    have h2 : y.toList.take (i + 1) = w.toList.take i ++ [a] := by
      rw [← take_eq_of_le_lcp y.toList w.toList i (by omega)]
      exact (take_add_singleton_getElem y.toList (by omega) a hya.symm).symm
    change w.toList.take i ++ [a] ++
        ((w.toList.take (i + 1 - t) ++ [a] ++ y.toList.drop (i + 1)).drop (i + 2 - t)) = y.toList
    rw [hdrop, ← h2]
    exact h1
  right_inv := by
    rintro ⟨y₀, hy₀, hlcp_ge⟩
    have hw : w.toList.length = m := w.2
    let hTne := (Finset.mem_filter.mp ha).2
    let t := prefixLetterVec w γ i a
    have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (le_of_lt him) a hTne
    have ht2 : 2 ≤ t := ht_bounds.1
    have hti1 : t ≤ i + 1 := ht_bounds.2.1
    have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) :=
      take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 (le_of_lt him) hTne
    apply Subtype.ext; apply List.Vector.toList_injective
    have hti : (w.toList.take i).length = i := by simp [hw, le_of_lt him]
    have hlen_ia : (w.toList.take i ++ [a]).length = i + 1 := by simp [hti]
    have hdrop : ((w.toList.take i ++ [a]) ++ y₀.toList.drop (i + 2 - t)).drop (i + 1) =
        y₀.toList.drop (i + 2 - t) := by
      rw [List.drop_append_of_le_length (le_of_eq hlen_ia.symm)]
      simp [hlen_ia]
    have htake : w.toList.take (i + 2 - t) = y₀.toList.take (i + 2 - t) :=
      (take_eq_of_le_lcp y₀.toList w.toList (i + 2 - t) hlcp_ge).symm
    have hgoal : w.toList.take (i + 1 - t) ++ [a] ++
        ((w.toList.take i ++ [a]) ++ y₀.toList.drop (i + 2 - t)).drop (i + 1) = y₀.toList := by
      rw [hdrop, hpref, htake]
      exact List.take_append_drop (i + 2 - t) y₀.toList
    exact hgoal

private theorem card_antemer_lcp_ge [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (lb len : ℕ) :
    Fintype.card {y : List.Vector α len // isAntemer w γ y.toList ∧ lb ≤ lcp y.toList w.toList} =
      ∑ i' ∈ Finset.Icc lb (iMax w γ), antemerCountPrefix w γ i' len := by
  rw [Fintype.card_subtype]
  have hmaps : ∀ y ∈ Finset.univ.filter
      (fun y : List.Vector α len ↦ isAntemer w γ y.toList ∧ lb ≤ lcp y.toList w.toList),
      lcp y.toList w.toList ∈ Finset.Icc lb (m + 1) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_Icc]
    have hr := lcp_le_right y.toList w.toList
    rw [vec_len w] at hr
    exact ⟨hy.2.2, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsub : Finset.Icc lb (iMax w γ) ⊆ Finset.Icc lb (m + 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    have him := iMax_lt_of_pos w γ hm
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [Finset.mem_Icc] at hi'
    rw [antemerCountPrefix_def]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hant, _⟩, hlcp⟩ ↦ ⟨hant, hlcp⟩, fun ⟨hant, hlcp⟩ ↦ ⟨⟨hant, hlcp ▸ hi'.1⟩, hlcp⟩⟩
  · intro i' hi' hnot
    rw [Finset.mem_Icc] at hi' hnot
    have himax_lt : iMax w γ < i' := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hlcp
    rw [Finset.mem_filter] at hy
    rcases hy with ⟨_, hant, _⟩
    have hpos : 0 < antemerCountPrefix w γ i' len := by
      rw [antemerCountPrefix_def, Finset.card_pos]
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hant, hlcp⟩⟩
    have hzero := antemerCountPrefix_eq_zero_of_iMax_lt w γ hm himax_lt len
    omega

/-- General antemer recurrence: for `0 < i < min αlen (iMax w γ + 1)` (with `1 ≤ m`),
$$A_i(\alpha) = |\Sigma_A^{=0}(i)| \cdot A(\alpha - (i + 1)) +
  \sum_{a \in \Sigma_A^{\neq 0}(i)} \sum_{i' = i - \mathbf{T}_i(a) + 2}^{i_{\max}}
    A_{i'}(\alpha - \mathbf{T}_i(a) + 1).$$ -/
theorem antemerCountPrefix_general [Module (ZMod 2) α] [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) {i αlen : ℕ}
    (hi_pos : 0 < i) (hi_min : i < min αlen (iMax w γ + 1)) :
    antemerCountPrefix w γ i αlen =
      (antemerAlphabetZero w γ i).card * antemerCount w γ (αlen - (i + 1)) +
        ∑ a ∈ antemerAlphabetNonzero w γ i,
          ∑ i' ∈ Finset.Icc (i + 2 - prefixLetterVec w γ i a) (iMax w γ),
            antemerCountPrefix w γ i' (αlen - prefixLetterVec w γ i a + 1) := by
  have hi1 : 1 ≤ i := hi_pos
  have hi_imax : i ≤ iMax w γ := by omega
  have hiα : i < αlen := by omega
  have him : i < m := lt_of_le_of_lt hi_imax (iMax_lt_of_pos w γ hm)
  rw [antemerCountPrefix_def]
  have hpart :
      (Finset.univ.filter fun y : List.Vector α αlen ↦
        isAntemer w γ y.toList ∧ lcp y.toList w.toList = i).card =
      Fintype.card {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
        prefixLetterVec w γ i (y.toList[i]'(by rw [vec_len y]; omega)) = 0} +
      Fintype.card {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
        prefixLetterVec w γ i (y.toList[i]'(by rw [vec_len y]; omega)) ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1; ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact hy2.2.2 hy1.2.2
  rw [hpart]
  congr 1
  · have h1 := Fintype.card_congr (antemerZeroFiberEquiv w γ hi1 him hi_imax hiα)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype, Fintype.card_subtype] at h1
    rw [Fintype.card_subtype, antemerCount_def]
    exact h1
  · have hsigma :
        {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
          prefixLetterVec w γ i (y.toList[i]'(by rw [vec_len y]; omega)) ≠ 0} ≃
        Σ a : antemerAlphabetNonzero w γ i,
          {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
            y.toList[i]'(by rw [vec_len y]; omega) = a.1} :=
      { toFun := fun ⟨y, hant, hlcp, hTne⟩ ↦
          ⟨⟨y.toList[i]'(by rw [vec_len y]; omega),
            Finset.mem_filter.mpr ⟨antemer_next_letter_mem w γ hi1 him hiα hant hlcp, hTne⟩⟩,
            ⟨y, hant, hlcp, rfl⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨y, hant, hlcp, hya⟩⟩ ↦
          ⟨y, hant, hlcp, by simpa [hya] using (Finset.mem_filter.mp ha).2⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨a, ha⟩, ⟨y, hant, hlcp, hya⟩⟩ ↦ by cases hya; rfl }
    have hcard_sig := Fintype.card_congr hsigma
    rw [Fintype.card_sigma, Finset.univ_eq_attach, Finset.sum_attach
      (antemerAlphabetNonzero w γ i) (fun a ↦ Fintype.card
        {y : List.Vector α αlen // isAntemer w γ y.toList ∧ lcp y.toList w.toList = i ∧
          y.toList[i]'(by rw [vec_len y]; omega) = a})] at hcard_sig
    rw [hcard_sig]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hcard_fib := Fintype.card_congr
      (antemerNonzeroFiberEquiv w γ hi1 him hi_imax hiα a ha)
    rw [hcard_fib]
    exact card_antemer_lcp_ge w γ hm (i + 2 - prefixLetterVec w γ i a)
      (αlen - prefixLetterVec w γ i a + 1)

end GeneralCase

end Papers.arxiv_2602_03337
