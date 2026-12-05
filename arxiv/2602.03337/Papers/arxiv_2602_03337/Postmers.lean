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

public import Papers.arxiv_2602_03337.PostmerAlphabet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# General-Case Postmer Recurrence (Section 4.2, Proposition `prop:postmers:general_case`)

This module formalizes the general-case postmer recurrence (`\label{prop:postmers:general_case}`)
for $\beta > m$ and $1 \le i \le m$ from Section 4.2 (`postmers.tex`) of Florian Ingels, Antoine
Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the
same XOR-based minimizer* (`arXiv:2602.03337v1`):

$$P_i(\beta) = |\Sigma_P^{=0}(i, \beta)| \cdot P(\beta - (i + 1)) +
  \sum_{a \in \Sigma_P^{\neq 0}(i, \beta)}
    \sum_{i' = i - \widetilde{\mathbf{T}}_i(a, \beta) + 2}^{m}
      P_{i'}(\beta - \widetilde{\mathbf{T}}_i(a, \beta) + 1).$$

## Main declarations

- `Papers.arxiv_2602_03337.postmerCountPrefix_general_of_no_autocorrLt`: general postmer
  recurrence under the absence of active forbidden configurations $\mathbf{R}_{i,j}^< = 1$ with
  $2 \le j \le i$ and $m - 1 + j \le \beta$.
- `Papers.arxiv_2602_03337.postmerCountPrefix_general`: repaired Proposition
  `\label{prop:postmers:general_case}` for all $m < \beta \le m + \beta_{\max}(w, \gamma, k)$ and
  $1 \le i \le m$.

## Source correspondence

- `postmers.tex` (Section 4.2, lines 53–58):
  - `\label{prop:postmers:general_case}`: `postmerCountPrefix_general`.

## Formalization notes

- In `\label{prop:postmers:general_case}` (`postmers.tex`, lines 54–56), the recurrence sums over
  the erroneous alphabet $\Sigma_P(i, \beta)$ from `\label{lemma:postmers:letters_possible}`
  (where $L_i(\beta)$ ranges over $2 \le j \le m$ and filters by
  $\widetilde{\mathbf{T}}_i(a_l, \beta) \neq 0$) and omits the standing range bound
  $\beta \le m + \beta_{\max}(w, \gamma, k)$ stated at the top of Section 4 (`postmers.tex`,
  line 1). The repaired recurrence is proved here, and a concrete counterexample on `m = 5, β = 7`
  is in `Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section PostmerRecurrence

variable {α : Type*} {m : ℕ} [AddCommGroup α] [LinearOrder α]

private theorem postmer_prefix_factor_at_zero [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ} (him : i ≤ m) (hmβ : m < β)
    (a : α) (rest : List α) (hlen : (w.toList.take i ++ [a] ++ rest).length = β)
    (ha : a ∈ specAlphabet w γ (i + 1)) :
    wordXor w.toList γ.toList ≤
      wordXor (factorAt (w.toList.take i ++ [a] ++ rest) 0 m) γ.toList := by
  obtain ⟨hw, hg⟩ : w.toList.length = m ∧ γ.toList.length = m := ⟨vec_len w, vec_len γ⟩
  set L := w.toList.take i ++ [a] ++ rest
  rcases lt_or_eq_of_le him with him' | him_eq
  · have hti_le : i ≤ w.toList.length := by omega
    have hfac_len : (factorAt L 0 m).length = m := length_factorAt L 0 m (by omega)
    have hlen1 : i < (wordXor w.toList γ.toList).length := by
      rw [length_wordXor, hw, hg, min_self]; exact him'
    have hlen2 : i < (wordXor (factorAt L 0 m) γ.toList).length := by
      rw [length_wordXor, hfac_len, hg, min_self]; exact him'
    have htake : (wordXor w.toList γ.toList).take i =
        (wordXor (factorAt L 0 m) γ.toList).take i := by
      rw [wordXor_take, wordXor_take]
      congr 1
      rw [take_factorAt _ _ _ _ him, factorAt_def, List.drop_zero]
      simp only [L, List.append_assoc]
      exact (take_take_append_cons w.toList rest hti_le a).symm
    apply le_of_lt
    apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 htake
    rw [getElem_wordXor w.toList γ.toList i (by omega) (by omega),
      getElem_wordXor (factorAt L 0 m) γ.toList i (by rw [hfac_len]; exact him') (by omega),
      getElem_factorAt_eq L 0 m i i him' (by omega) (Nat.zero_add i)]
    have hgetL : L[i]'(by omega) = a := by
      simp only [L, List.append_assoc]
      exact getElem_take_append_cons w.toList rest hti_le a
    rw [hgetL]
    exact (mem_specAlphabet_iff w γ (by omega) him' a).mp ha
  · subst him_eq
    have hfac : factorAt L 0 i = w.toList := by
      rw [factorAt_def, List.drop_zero]
      have hL_take : L.take i = w.toList.take i := by
        simp only [L, List.append_assoc]
        exact take_take_append_cons w.toList rest (le_of_eq hw.symm) a
      rw [hL_take, List.take_of_length_le (le_of_eq hw)]
    rw [hfac]

private theorem postmer_prefix_factor_at_pos_lt [Fintype α]
    (w γ : List.Vector α m) {i r β : ℕ} (hr1 : 1 ≤ r) (hri : r < i) (him : i ≤ m)
    (hrm : r + m ≤ β) (hno_lt : autocorrLt w γ i (r + 1) ≠ 1)
    (a : α) (rest : List α) (hlen : (w.toList.take i ++ [a] ++ rest).length = β)
    (ha_strict : autocorrEq w γ i (r + 1) = 1 → a ∈ specAlphabet w γ (i + 1 - r)) :
    wordXor w.toList γ.toList ≤
      wordXor (factorAt (w.toList.take i ++ [a] ++ rest) r m) γ.toList := by
  obtain ⟨hw, hg⟩ : w.toList.length = m ∧ γ.toList.length = m := ⟨vec_len w, vec_len γ⟩
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  set j := r + 1
  set len := i - r
  have hfac_len : (factorAt L r m).length = m := length_factorAt L r m (by omega)
  have htake_fac : (factorAt L r m).take len = (w.toList.drop r).take len := by
    rw [take_factorAt _ _ _ _ (by omega), factorAt_def]
    have hL_take : L.take i = w.toList.take i := by
      simp only [L, List.append_assoc]
      exact take_take_append_cons w.toList rest hti_le a
    have h1 : (L.drop r).take len = ((L.take i).drop r).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (w.toList.drop r).take len = ((w.toList.take i).drop r).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, hL_take, ← h2]
  rcases autocorr_trichotomy w γ i j with hlt | heq | hgt
  · exact absurd hlt hno_lt
  · have hlen1 : len < (wordXor w.toList γ.toList).length := by
      rw [length_wordXor, hw, hg, min_self]; omega
    have hlen2 : len < (wordXor (factorAt L r m) γ.toList).length := by
      rw [length_wordXor, hfac_len, hg, min_self]; omega
    have htake : (wordXor w.toList γ.toList).take len =
        (wordXor (factorAt L r m) γ.toList).take len := by
      rw [wordXor_take, wordXor_take, htake_fac]
      have h1 := (autocorrEq_eq_one_iff w γ i j).mp heq
      have hlen_eq : i + 1 - j = len := by omega
      have hj_eq : j - 1 = r := by omega
      rw [hlen_eq, hj_eq] at h1
      exact h1.symm
    have hg1 : (wordXor w.toList γ.toList)[len]'hlen1 =
        w.toList[len]'(by omega) + γ.toList[len]'(by omega) :=
      getElem_wordXor w.toList γ.toList len (by omega) (by omega)
    have hg2 : (wordXor (factorAt L r m) γ.toList)[len]'hlen2 =
        a + γ.toList[len]'(by omega) := by
      rw [getElem_wordXor (factorAt L r m) γ.toList len (by rw [hfac_len]; omega) (by omega)]
      congr 1
      rw [getElem_factorAt_eq L r m len i (by omega) (by omega) (by omega)]
      simp only [L, List.append_assoc]
      exact getElem_take_append_cons w.toList rest hti_le a
    have hmem := ha_strict heq
    rw [mem_specAlphabet_iff w γ (by omega) (by omega)] at hmem
    have hidx_eq : i + 1 - r - 1 = len := by omega
    apply le_of_lt
    apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 htake
    rw [hg1, hg2]
    exact (add_lt_add_of_idx_eq w.toList γ.toList a hidx_eq (by omega) (by omega)).mp hmem
  · apply le_of_lt
    apply list_lt_of_take_lt (n := len)
    rw [wordXor_take, wordXor_take, htake_fac]
    have h1 := (autocorrGt_eq_one_iff w γ i j).mp hgt
    have hlen_eq : i + 1 - j = len := by omega
    have hj_eq : j - 1 = r := by omega
    rw [hlen_eq, hj_eq] at h1
    exact h1

private theorem postmer_prefix_factor_at_eq [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (himβ : i + m ≤ β)
    (a : α) (rest : List α) (hlen : (w.toList.take i ++ [a] ++ rest).length = β)
    (ha_strict : a ∈ specAlphabet w γ 1) :
    wordXor w.toList γ.toList ≤
      wordXor (factorAt (w.toList.take i ++ [a] ++ rest) i m) γ.toList := by
  obtain ⟨hw, hg⟩ : w.toList.length = m ∧ γ.toList.length = m := ⟨vec_len w, vec_len γ⟩
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  have hfac_len : (factorAt L i m).length = m := length_factorAt L i m (by omega)
  have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
    rw [length_wordXor, hw, hg, min_self]; omega
  have hlen2 : 0 < (wordXor (factorAt L i m) γ.toList).length := by
    rw [length_wordXor, hfac_len, hg, min_self]; omega
  apply le_of_lt
  apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 (by simp)
  have hgetL : L[i]'(by omega) = a := by
    simp only [L, List.append_assoc]
    exact getElem_take_append_cons w.toList rest hti_le a
  rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
    getElem_wordXor (factorAt L i m) γ.toList 0 (by rw [hfac_len]; omega) (by omega),
    getElem_factorAt_eq L i m 0 i (by omega) (by omega) (Nat.add_zero i), hgetL]
  exact (mem_specAlphabet_iff w γ le_rfl (by omega) a).mp ha_strict

private theorem postmer_append_iff_of_nextLetterVec_zero
    [Fintype α] (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    (hno_lt : ∀ j : ℕ, 2 ≤ j → j ≤ i → m - 1 + j ≤ β → autocorrLt w γ i j ≠ 1)
    {a : α} (ha : a ∈ postmerAlphabet w γ i β) (hT0 : postmerNextLetterVec w γ i a β = 0)
    (rest : List α) (hrest_len : rest.length = β - (i + 1)) :
    isPostmer w γ (w.toList.take i ++ [a] ++ rest) ↔ isPostmer w γ rest := by
  have hw : w.toList.length = m := vec_len w
  set L := w.toList.take i ++ [a] ++ rest
  have hLlen : L.length = β := by
    rw [length_take_append_singleton_append w.toList rest hw him a, hrest_len]
    omega
  rw [mem_postmerAlphabet_iff w γ hi1 him β] at ha
  obtain ⟨ha_succ, ha_one, ha_mid⟩ := ha
  have hlen_ia : (w.toList.take i ++ [a]).length = i + 1 := by simp [hw, him]
  constructor
  · intro hpost r hr
    have hfac : factorAt rest r m = factorAt L (i + 1 + r) m := by
      have hsplit : L = (w.toList.take i ++ [a]) ++ rest := by simp only [L, List.append_assoc]
      rw [hsplit]
      have h := factorAt_append_add (w.toList.take i ++ [a]) rest r m
      rw [hlen_ia] at h
      exact h.symm
    rw [hfac]
    exact hpost (i + 1 + r) (by omega)
  · intro hrest r hr
    rw [hLlen] at hr
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · exact postmer_prefix_factor_at_zero w γ him hmβ a rest hLlen ha_succ
    · rcases lt_trichotomy r i with hri | hir_eq | hir
      · apply postmer_prefix_factor_at_pos_lt w γ hr0 hri him hr
          (hno_lt (r + 1) (by omega) (by omega) (by omega)) a rest hLlen
        intro heq
        have hmem := ha_mid (r + 1) (by omega) (by omega) (by omega) heq
        have hne_a : a ≠ w.toList[i + 1 - (r + 1)]'(by omega) := by
          by_cases hTpre : prefixLetterVec w γ i a = 0
          · exact (prefixLetterVec_eq_zero_props w γ hi1 him a hTpre).2 (r + 1)
              (by omega) (by omega) heq
          · have hlt_pre : r + 1 < prefixLetterVec w γ i a := by
              rw [postmerNextLetterVec_def] at hT0
              split_ifs at hT0 with hle
              · exact absurd hT0 hTpre
              · omega
            exact (prefixLetterVec_ne_zero_props w γ hi1 him a hTpre).2.2.2 (r + 1)
              (by omega) (by omega) hlt_pre heq
        rcases Finset.mem_insert.mp hmem with h_eq | h_spec
        · exact absurd h_eq hne_a
        · have hidx : i + 2 - (r + 1) = i + 1 - r := by omega
          rwa [hidx] at h_spec
      · subst r
        apply postmer_prefix_factor_at_eq w γ hi1 him hr a rest hLlen
        have hne_a0 : a ≠ w.toList[0]'(by omega) := by
          by_cases hTpre : prefixLetterVec w γ i a = 0
          · exact (prefixLetterVec_eq_zero_props w γ hi1 him a hTpre).1
          · have hle_pre := prefixLetterVec_le w γ hi1 him a
            rw [postmerNextLetterVec_def] at hT0
            split_ifs at hT0 with hle
            · exact absurd hT0 hTpre
            · omega
        rcases Finset.mem_insert.mp (ha_one (by omega)) with h0 | h1
        · exact absurd h0 hne_a0
        · exact h1
      · set r' := r - (i + 1)
        have hfac : factorAt L r m = factorAt rest r' m := by
          have hsplit : L = (w.toList.take i ++ [a]) ++ rest := by simp only [L, List.append_assoc]
          have hr_eq : r = (w.toList.take i ++ [a]).length + r' := by omega
          rw [hsplit, hr_eq, factorAt_append_add]
        rw [hfac]
        exact hrest r' (by omega)

private theorem postmer_append_iff_of_nextLetterVec_ne_zero
    [Module (ZMod 2) α] [Fintype α] (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    (hno_lt : ∀ j : ℕ, 2 ≤ j → j ≤ i → m - 1 + j ≤ β → autocorrLt w γ i j ≠ 1)
    {a : α} (ha : a ∈ postmerAlphabet w γ i β) (hTne : postmerNextLetterVec w γ i a β ≠ 0)
    (rest : List α) (hrest_len : rest.length = β - (i + 1)) :
    let t := postmerNextLetterVec w γ i a β
    isPostmer w γ (w.toList.take i ++ [a] ++ rest) ↔
      isPostmer w γ (w.toList.take (i + 1 - t) ++ [a] ++ rest) := by
  have hw : w.toList.length = m := vec_len w
  dsimp only
  set t := postmerNextLetterVec w γ i a β
  obtain ⟨ht_eq_pre, ht2, hti1, hm_t⟩ :=
    postmerNextLetterVec_ne_zero_spec w γ hi1 him a β hTne
  have hTpre_ne : prefixLetterVec w γ i a ≠ 0 := by rw [← ht_eq_pre]; exact hTne
  obtain ⟨_, _, hcases, hmin_prop⟩ :=
    prefixLetterVec_ne_zero_props w γ hi1 him a hTpre_ne
  set L := w.toList.take i ++ [a] ++ rest
  set zRem := w.toList.take (i + 1 - t) ++ [a] ++ rest
  have hLlen : L.length = β := by
    rw [length_take_append_singleton_append w.toList rest hw him a, hrest_len]; omega
  rw [mem_postmerAlphabet_iff w γ hi1 him β] at ha
  obtain ⟨ha_succ, _, ha_mid⟩ := ha
  have hw_split : w.toList.take i = w.toList.take (t - 1) ++ w.toList.take (i + 1 - t) := by
    rcases hcases with ⟨ht_eq, _⟩ | ⟨_, heq, _⟩
    · have ht_i1 : t = i + 1 := ht_eq_pre.trans ht_eq
      rw [ht_i1]
      simp
    · have hsum : (t - 1) + (i + 1 - t) = i := by omega
      conv_lhs => rw [← hsum, List.take_add]
      have heq_t : autocorrEq w γ i t = 1 := by
        have h1 := (autocorrEq_eq_one_iff w γ i (prefixLetterVec w γ i a)).mp heq
        rw [← ht_eq_pre] at h1
        exact (autocorrEq_eq_one_iff w γ i t).mpr h1
      rw [wordXor_take_eq_take_of_autocorrEq w γ heq_t]
  have hL_split : L = w.toList.take (t - 1) ++ zRem := by
    simp only [L, zRem, hw_split, List.append_assoc]
  have hwt1 : (w.toList.take (t - 1)).length = t - 1 := by simp [hw]; omega
  constructor
  · intro hpost r' hr'
    have hfac : factorAt zRem r' m = factorAt L ((t - 1) + r') m := by
      have h := factorAt_append_add (w.toList.take (t - 1)) zRem r' m
      conv_rhs => arg 1; rw [hL_split]
      conv_rhs => arg 2; rw [← hwt1]
      exact h.symm
    rw [hfac]
    apply hpost ((t - 1) + r')
    rw [hL_split, List.length_append, hwt1]
    omega
  · intro hzRem r hr
    rw [hLlen] at hr
    rcases lt_or_ge r (t - 1) with hrt | htr
    · rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
      · exact postmer_prefix_factor_at_zero w γ him hmβ a rest hLlen ha_succ
      · have hri : r < i := by omega
        apply postmer_prefix_factor_at_pos_lt w γ hr0 hri him hr
          (hno_lt (r + 1) (by omega) (by omega) (by omega)) a rest hLlen
        intro heq
        have hne_a := hmin_prop (r + 1) (by omega) (by omega) (by omega) heq
        rcases Finset.mem_insert.mp (ha_mid (r + 1) (by omega) (by omega) (by omega) heq) with
          h_eq | h_spec
        · exact absurd h_eq hne_a
        · have hidx : i + 2 - (r + 1) = i + 1 - r := by omega
          rwa [hidx] at h_spec
    · have hfac : factorAt L r m = factorAt zRem (r - (t - 1)) m := by
        rw [hL_split, factorAt_append_right _ _ _ _ (by rw [hwt1]; exact htr), hwt1]
      rw [hfac]
      apply hzRem (r - (t - 1))
      rw [← hLlen, hL_split, List.length_append, hwt1] at hr
      omega

private noncomputable def postmerZeroFiberEquiv [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    (hno_lt : ∀ j : ℕ, 2 ≤ j → j ≤ i → m - 1 + j ≤ β → autocorrLt w γ i j ≠ 1) :
    {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        postmerNextLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) β = 0} ≃
      postmerAlphabetZero w γ i β ×
        {z' : List.Vector α (β - (i + 1)) // isPostmer w γ z'.toList} where
  toFun
    | ⟨z, hpost, hlcp, hT0⟩ =>
      have hz : z.toList.length = β := vec_len z
      have hw : w.toList.length = m := vec_len w
      let a := z.toList[i]'(by omega)
      let ha : a ∈ postmerAlphabetZero w γ i β :=
        Finset.mem_filter.mpr ⟨postmer_next_letter_mem w γ hi1 him hmβ hpost hlcp, hT0⟩
      let rest : List.Vector α (β - (i + 1)) := ⟨z.toList.drop (i + 1), by simp [hz]⟩
      have hdecomp : z.toList = w.toList.take i ++ [a] ++ rest.toList := by
        have h1 := List.take_append_drop (i + 1) z.toList
        have h2 : z.toList.take (i + 1) = z.toList.take i ++ [a] :=
          List.take_succ_eq_append_getElem (by omega)
        have h3 : z.toList.take i = w.toList.take i :=
          take_eq_of_le_lcp z.toList w.toList i (by omega)
        rw [h2, h3] at h1
        exact h1.symm
      ⟨⟨a, ha⟩, ⟨rest, by
        rw [hdecomp] at hpost
        exact (postmer_append_iff_of_nextLetterVec_zero w γ hi1 him hmβ hno_lt
          (Finset.mem_filter.mp ha).1 hT0 rest.toList (vec_len rest)).mp hpost⟩⟩
  invFun
    | ⟨⟨a, ha⟩, ⟨rest, hrest⟩⟩ =>
      have hw : w.toList.length = m := vec_len w
      have hrest_len : rest.toList.length = β - (i + 1) := vec_len rest
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hT0 := (Finset.mem_filter.mp ha).2
      let z : List.Vector α β :=
        ⟨w.toList.take i ++ [a] ++ rest.toList, by simp [hw, hrest_len]; omega⟩
      have hz_eq : z.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
      ⟨z, by
        have hz : z.toList.length = β := vec_len z
        have hti_le : i ≤ w.toList.length := by omega
        have hget : z.toList[i]'(by omega) = a :=
          getElem_eq_of_eq_take_append z.toList w.toList rest.toList (by omega) hti_le a hz_eq
        refine ⟨?_, ?_, hget.symm ▸ hT0⟩
        · exact (postmer_append_iff_of_nextLetterVec_zero w γ hi1 him hmβ hno_lt
            ha_mem hT0 rest.toList hrest_len).mpr hrest
        · rw [lcp_eq_iff]
          refine ⟨by omega, by omega,
            take_eq_of_eq_take_append z.toList w.toList rest.toList hti_le a hz_eq,
            fun hx hy ↦ ?_⟩
          rw [getElem_eq_of_eq_take_append z.toList w.toList rest.toList hx hti_le a hz_eq]
          exact ne_of_mem_postmerAlphabet w γ hi1 (by omega) β ha_mem⟩
  left_inv := by
    rintro ⟨z, _, hlcp, _⟩
    have hz : z.toList.length = β := vec_len z
    apply Subtype.ext; apply List.Vector.toList_injective
    have h1 := List.take_append_drop (i + 1) z.toList
    have h2 : z.toList.take (i + 1) = z.toList.take i ++ [z.toList[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have h3 : z.toList.take i = w.toList.take i := take_eq_of_le_lcp z.toList w.toList i (by omega)
    change w.toList.take i ++ [z.toList[i]'(by omega)] ++ z.toList.drop (i + 1) = z.toList
    rw [← h3, ← h2]; exact h1
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨rest, _⟩⟩
    have hti_le : i ≤ w.toList.length := by rw [vec_len w]; omega
    ext1
    · exact Subtype.ext (getElem_take_append_singleton_append w.toList rest.toList hti_le a)
    · exact Subtype.ext (List.Vector.toList_injective
        (drop_take_append_singleton w.toList rest.toList hti_le a))

private noncomputable def postmerNonzeroFiberEquiv
    [Module (ZMod 2) α] [Fintype α] (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    (hno_lt : ∀ j : ℕ, 2 ≤ j → j ≤ i → m - 1 + j ≤ β → autocorrLt w γ i j ≠ 1)
    (a : α) (ha : a ∈ postmerAlphabetNonzero w γ i β) :
    {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        z.toList[i]'(by rw [vec_len z]; omega) = a} ≃
      {zRem : List.Vector α (β + 1 - postmerNextLetterVec w γ i a β) //
        isPostmer w γ zRem.toList ∧
          i + 2 - postmerNextLetterVec w γ i a β ≤ lcp zRem.toList w.toList} where
  toFun
    | ⟨z, hpost, hlcp, hza⟩ =>
      have hw : w.toList.length = m := vec_len w
      have hz : z.toList.length = β := vec_len z
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hTne := (Finset.mem_filter.mp ha).2
      let t := postmerNextLetterVec w γ i a β
      let ht_spec := postmerNextLetterVec_ne_zero_spec w γ hi1 him a β hTne
      have ht_eq_pre : t = prefixLetterVec w γ i a := ht_spec.1
      have ht2 : 2 ≤ t := ht_spec.2.1
      have hti1 : t ≤ i + 1 := ht_spec.2.2.1
      have hm_t : m + t ≤ β + 1 := ht_spec.2.2.2
      have hTpre_ne : prefixLetterVec w γ i a ≠ 0 := by rw [← ht_eq_pre]; exact hTne
      let rest : List.Vector α (β - (i + 1)) := ⟨z.toList.drop (i + 1), by simp [hz]⟩
      have hrest : rest.toList.length = β - (i + 1) := vec_len rest
      have hdecomp : z.toList = w.toList.take i ++ [a] ++ rest.toList := by
        have h1 := List.take_append_drop (i + 1) z.toList
        have h2 : z.toList.take (i + 1) = z.toList.take i ++ [a] := by
          rw [← hza]; exact List.take_succ_eq_append_getElem (by omega)
        have h3 : z.toList.take i = w.toList.take i :=
          take_eq_of_le_lcp z.toList w.toList i (by omega)
        rw [h2, h3] at h1
        exact h1.symm
      let zRem : List.Vector α (β + 1 - t) :=
        ⟨w.toList.take (i + 1 - t) ++ [a] ++ rest.toList, by
          simp only [List.length_append, List.length_singleton, List.length_take, hw, hrest]
          omega⟩
      have hzRem_def : zRem.toList = w.toList.take (i + 1 - t) ++ [a] ++ rest.toList := rfl
      ⟨zRem, by
        have hzRem_len : zRem.toList.length = β + 1 - t := vec_len zRem
        refine ⟨?_, ?_⟩
        · rw [hdecomp] at hpost
          exact (postmer_append_iff_of_nextLetterVec_ne_zero w γ hi1 him hmβ hno_lt
            ha_mem hTne rest.toList hrest).mp hpost
        · have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) := by
            have h := take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 him hTpre_ne
            dsimp only at h
            rwa [← ht_eq_pre] at h
          have hzRem_eq : zRem.toList = w.toList.take (i + 2 - t) ++ rest.toList := by
            rw [hzRem_def, hpref]
          apply le_lcp_of_take_eq zRem.toList w.toList (i + 2 - t) (by omega) (by omega)
          rw [hzRem_eq]
          have hlen_p : (w.toList.take (i + 2 - t)).length = i + 2 - t := by simp [hw]; omega
          rw [List.take_append_of_le_length (le_of_eq hlen_p.symm)]
          simp⟩
  invFun
    | ⟨zRem, hzRem, hlcp_ge⟩ =>
      have hw : w.toList.length = m := vec_len w
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hTne := (Finset.mem_filter.mp ha).2
      let t := postmerNextLetterVec w γ i a β
      have hzRem_len : zRem.toList.length = β + 1 - t := vec_len zRem
      let ht_spec := postmerNextLetterVec_ne_zero_spec w γ hi1 him a β hTne
      have ht_eq_pre : t = prefixLetterVec w γ i a := ht_spec.1
      have ht2 : 2 ≤ t := ht_spec.2.1
      have hti1 : t ≤ i + 1 := ht_spec.2.2.1
      have hm_t : m + t ≤ β + 1 := ht_spec.2.2.2
      have hTpre_ne : prefixLetterVec w γ i a ≠ 0 := by rw [← ht_eq_pre]; exact hTne
      have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) := by
        have h := take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 him hTpre_ne
        dsimp only at h
        rwa [← ht_eq_pre] at h
      let rest : List.Vector α (β - (i + 1)) :=
        ⟨zRem.toList.drop (i + 2 - t), by simp only [List.length_drop, hzRem_len]; omega⟩
      have hrest : rest.toList.length = β - (i + 1) := vec_len rest
      have hzRem_eq : zRem.toList = w.toList.take (i + 1 - t) ++ [a] ++ rest.toList := by
        have h1 := List.take_append_drop (i + 2 - t) zRem.toList
        have htake : zRem.toList.take (i + 2 - t) = w.toList.take (i + 2 - t) :=
          take_eq_of_le_lcp zRem.toList w.toList (i + 2 - t) (by omega)
        rw [htake, ← hpref] at h1
        exact h1.symm
      let z : List.Vector α β :=
        ⟨w.toList.take i ++ [a] ++ rest.toList, by
          simp only [List.length_append, List.length_singleton, List.length_take, hw, hrest]
          omega⟩
      have hz_def : z.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
      ⟨z, by
        have hz : z.toList.length = β := vec_len z
        have hti_le : i ≤ w.toList.length := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hzRem_eq] at hzRem
          exact (postmer_append_iff_of_nextLetterVec_ne_zero w γ hi1 him hmβ hno_lt
            ha_mem hTne rest.toList hrest).mpr hzRem
        · rw [lcp_eq_iff]
          refine ⟨by omega, by omega,
            take_eq_of_eq_take_append z.toList w.toList rest.toList hti_le a hz_def,
            fun hx hy ↦ ?_⟩
          rw [getElem_eq_of_eq_take_append z.toList w.toList rest.toList hx hti_le a hz_def]
          exact ne_of_mem_postmerAlphabet w γ hi1 (by omega) β ha_mem
        · exact getElem_eq_of_eq_take_append z.toList w.toList rest.toList
            (by omega) hti_le a hz_def⟩
  left_inv := by
    rintro ⟨z, _, hlcp, hza⟩
    have hw : w.toList.length = m := vec_len w
    have hz : z.toList.length = β := vec_len z
    let hTne := (Finset.mem_filter.mp ha).2
    set t := postmerNextLetterVec w γ i a β
    obtain ⟨_, ht2, hti1, _⟩ := postmerNextLetterVec_ne_zero_spec w γ hi1 him a β hTne
    apply Subtype.ext; apply List.Vector.toList_injective
    have hlen_p : (w.toList.take (i + 1 - t) ++ [a]).length = i + 2 - t := by simp [hw]; omega
    have hdrop : ((w.toList.take (i + 1 - t) ++ [a]) ++ z.toList.drop (i + 1)).drop (i + 2 - t) =
        z.toList.drop (i + 1) := by
      rw [List.drop_append_of_le_length (le_of_eq hlen_p.symm)]
      simp [hlen_p]
    have h1 := List.take_append_drop (i + 1) z.toList
    have h2 : z.toList.take (i + 1) = w.toList.take i ++ [a] := by
      rw [List.take_succ_eq_append_getElem (by omega),
        take_eq_of_le_lcp z.toList w.toList i (by omega), hza]
    change w.toList.take i ++ [a] ++
        ((w.toList.take (i + 1 - t) ++ [a] ++ z.toList.drop (i + 1)).drop (i + 2 - t)) = z.toList
    rw [hdrop, ← h2]
    exact h1
  right_inv := by
    rintro ⟨z₀, _, hlcp_ge⟩
    have hw : w.toList.length = m := vec_len w
    let hTne := (Finset.mem_filter.mp ha).2
    let t := postmerNextLetterVec w γ i a β
    obtain ⟨ht_eq_pre, ht2, hti1, _⟩ :=
      postmerNextLetterVec_ne_zero_spec w γ hi1 him a β hTne
    have hTpre_ne : prefixLetterVec w γ i a ≠ 0 := by rw [← ht_eq_pre]; exact hTne
    have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) := by
      have h := take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 him hTpre_ne
      dsimp only at h
      rwa [← ht_eq_pre] at h
    apply Subtype.ext; apply List.Vector.toList_injective
    have hdrop :=
      drop_take_append_singleton w.toList (z₀.toList.drop (i + 2 - t)) (i := i) (by omega) a
    have htake : w.toList.take (i + 2 - t) = z₀.toList.take (i + 2 - t) :=
      (take_eq_of_le_lcp z₀.toList w.toList (i + 2 - t) hlcp_ge).symm
    have hgoal : w.toList.take (i + 1 - t) ++ [a] ++
        ((w.toList.take i ++ [a]) ++ z₀.toList.drop (i + 2 - t)).drop (i + 1) = z₀.toList := by
      rw [hdrop, hpref, htake]
      exact List.take_append_drop (i + 2 - t) z₀.toList
    exact hgoal

/-- Unconstrained general postmer recurrence: for `1 ≤ i ≤ m` and `m < β` whenever no forbidden
configuration $\mathbf{R}_{i,j}^< = 1$ occurs with `2 ≤ j ≤ i` and `m - 1 + j ≤ β`,
$$P_i(\beta) = |\Sigma_P^{=0}(i, \beta)| \cdot P(\beta - (i + 1)) +
  \sum_{a \in \Sigma_P^{\neq 0}(i, \beta)}
    \sum_{i' = i - \widetilde{\mathbf{T}}_i(a, \beta) + 2}^{m}
      P_{i'}(\beta - \widetilde{\mathbf{T}}_i(a, \beta) + 1).$$ -/
theorem postmerCountPrefix_general_of_no_autocorrLt
    [Module (ZMod 2) α] [Fintype α] (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    (hno_lt : ∀ j : ℕ, 2 ≤ j → j ≤ i → m - 1 + j ≤ β → autocorrLt w γ i j ≠ 1) :
    postmerCountPrefix w γ i β =
      (postmerAlphabetZero w γ i β).card * postmerCount w γ (β - (i + 1)) +
        ∑ a ∈ postmerAlphabetNonzero w γ i β,
          ∑ i' ∈ Finset.Icc (i + 2 - postmerNextLetterVec w γ i a β) m,
            postmerCountPrefix w γ i' (β + 1 - postmerNextLetterVec w γ i a β) := by
  rw [postmerCountPrefix_def]
  have hpart :
      (Finset.univ.filter fun z : List.Vector α β ↦
        isPostmer w γ z.toList ∧ lcp z.toList w.toList = i).card =
      Fintype.card {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        postmerNextLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) β = 0} +
      Fintype.card {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        postmerNextLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) β ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1; ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      exact hz2.2.2 hz1.2.2
  rw [hpart]
  congr 1
  · have h1 := Fintype.card_congr (postmerZeroFiberEquiv w γ hi1 him hmβ hno_lt)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype, Fintype.card_subtype] at h1
    rw [Fintype.card_subtype, postmerCount_def]
    exact h1
  · have hsigma :
        {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
          postmerNextLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) β ≠ 0} ≃
        Σ a : postmerAlphabetNonzero w γ i β,
          {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
            z.toList[i]'(by rw [vec_len z]; omega) = a.1} :=
      { toFun := fun ⟨z, hpost, hlcp, hTne⟩ ↦
          ⟨⟨z.toList[i]'(by rw [vec_len z]; omega), Finset.mem_filter.mpr
            ⟨postmer_next_letter_mem w γ hi1 him hmβ hpost hlcp, hTne⟩⟩,
            ⟨z, hpost, hlcp, rfl⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨z, hpost, hlcp, hza⟩⟩ ↦
          ⟨z, hpost, hlcp, by simpa [hza] using (Finset.mem_filter.mp ha).2⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨a, ha⟩, ⟨z, hpost, hlcp, hza⟩⟩ ↦ by cases hza; rfl }
    have hcard_sig := Fintype.card_congr hsigma
    rw [Fintype.card_sigma, Finset.univ_eq_attach, Finset.sum_attach
      (postmerAlphabetNonzero w γ i β) (fun a ↦ Fintype.card
        {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
          z.toList[i]'(by rw [vec_len z]; omega) = a})] at hcard_sig
    rw [hcard_sig]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hcard_fib := Fintype.card_congr
      (postmerNonzeroFiberEquiv w γ hi1 him hmβ hno_lt a ha)
    rw [hcard_fib]
    exact card_postmer_lcp_ge w γ (i + 2 - postmerNextLetterVec w γ i a β) m
      (β + 1 - postmerNextLetterVec w γ i a β) (Nat.min_le_right _ _)

/-- General postmer recurrence: for $\beta > m$ and `1 ≤ i ≤ m` with
$\beta \le m + \beta_{\max}(w, \gamma, k)$,
$$P_i(\beta) = |\Sigma_P^{=0}(i, \beta)| \cdot P(\beta - (i + 1)) +
  \sum_{a \in \Sigma_P^{\neq 0}(i, \beta)}
    \sum_{i' = i - \widetilde{\mathbf{T}}_i(a, \beta) + 2}^{m}
      P_{i'}(\beta - \widetilde{\mathbf{T}}_i(a, \beta) + 1).$$ -/
theorem postmerCountPrefix_general [Module (ZMod 2) α] [Fintype α]
    (w γ : List.Vector α m) {k i β : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hmβ : m < β) (hβmax : β ≤ m + betaMax w γ k) :
    postmerCountPrefix w γ i β =
      (postmerAlphabetZero w γ i β).card * postmerCount w γ (β - (i + 1)) +
        ∑ a ∈ postmerAlphabetNonzero w γ i β,
          ∑ i' ∈ Finset.Icc (i + 2 - postmerNextLetterVec w γ i a β) m,
            postmerCountPrefix w γ i' (β + 1 - postmerNextLetterVec w γ i a β) := by
  refine postmerCountPrefix_general_of_no_autocorrLt w γ hi1 him hmβ ?_
  intro j hj2 hji hmj hlt
  have hlt_b := lt_add_sub_one_of_le_add_betaMax w γ k hβmax hj2 hji him hlt
  omega

end PostmerRecurrence

end Papers.arxiv_2602_03337
