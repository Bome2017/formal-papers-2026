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

public import Papers.arxiv_2602_03337.Reformulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Antemer Boundary Recurrences ($i = 0$ and $i = \alpha$, Section 3.1)

This module formalizes Section 3.1 of Florian Ingels, Antoine Limasset, Camille Marchet, and
Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer*
(`arXiv:2602.03337v1`):

1. **Boundary case $i = 0$ (`\label{lemma:antemer_i=0}`)**:
   $A_0(\alpha) = |\Sigma_1| \cdot A(\alpha - 1)$ for $\alpha \ge 1$
   (`antemerCountPrefix_zero_succ`, `antemerCountPrefix_zero`).
2. **Boundary case $i = \alpha$ (`\label{lemma:antemer_i=alpha}`)**:
   Suffix comparison indicator $\mathbf{S}_l$ (`antemerSuffixInd`) and the product formula
   $$A_i(i) = \prod_{j=1}^i (\mathbf{R}_{i,j}^> + \mathbf{R}_{i,j}^= \cdot \mathbf{S}_{i-j})$$
   (`antemerCountPrefix_self`).

## Main declarations

- `Papers.arxiv_2602_03337.antemerCountPrefix_zero_succ`,
  `Papers.arxiv_2602_03337.antemerCountPrefix_zero`:
  $A_0(\alpha) = |\Sigma_1| \cdot A(\alpha - 1)$.
- `Papers.arxiv_2602_03337.antemerSuffixInd`,
  `Papers.arxiv_2602_03337.antemerCountPrefix_self`:
  suffix comparison indicator $\mathbf{S}_l$ and $A_i(i)$ formula.

## Source correspondence

- `antemers.tex` (Section 3.1, lines 3–21):
  - `\label{lemma:antemer_i=0}`: `antemerCountPrefix_zero_succ`, `antemerCountPrefix_zero`.
  - `\label{lemma:antemer_i=alpha}`: `antemerSuffixInd`, `antemerCountPrefix_self`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section SuffixIndicator

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

/-- Suffix comparison indicator $\mathbf{S}_l$ (`0` or `1`) for `0 ≤ l ≤ m - 1`:
$\mathbf{S}_l = [(a_1 \cdots a_{m-l-1}) \oplus (c_{l+2} \cdots c_m) >
  (a_{l+2} \cdots a_m) \oplus (c_{l+2} \cdots c_m)]$. -/
def antemerSuffixInd (w γ : List.Vector α m) (l : ℕ) : ℕ :=
  if wordXor (w.toList.drop (l + 1)) (γ.toList.drop (l + 1)) <
      wordXor (w.toList.take (m - l - 1)) (γ.toList.drop (l + 1)) then 1 else 0

/-- Definitional unfolding of `antemerSuffixInd`. -/
theorem antemerSuffixInd_def (w γ : List.Vector α m) (l : ℕ) :
    antemerSuffixInd w γ l =
      if wordXor (w.toList.drop (l + 1)) (γ.toList.drop (l + 1)) <
          wordXor (w.toList.take (m - l - 1)) (γ.toList.drop (l + 1)) then 1 else 0 :=
  rfl

@[simp, grind =]
theorem antemerSuffixInd_eq_one_iff (w γ : List.Vector α m) (l : ℕ) :
    antemerSuffixInd w γ l = 1 ↔
      wordXor (w.toList.drop (l + 1)) (γ.toList.drop (l + 1)) <
        wordXor (w.toList.take (m - l - 1)) (γ.toList.drop (l + 1)) := by
  rw [antemerSuffixInd_def]; split_ifs <;> simp_all

end SuffixIndicator

section BoundaryCases

variable {α : Type*} {m : ℕ} [AddCommGroup α] [LinearOrder α]

private noncomputable def antemerZeroFwd [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (αlen : ℕ) :
    {y : List.Vector α (αlen + 1) // isAntemer w γ y.toList ∧ lcp y.toList w.toList = 0} →
      specAlphabet w γ 1 × {y' : List.Vector α αlen // isAntemer w γ y'.toList}
  | ⟨y, hant, hlcp⟩ =>
    let b := y.toList[0]'(by simp)
    let y' : List.Vector α αlen := ⟨y.toList.drop 1, by simp⟩
    ⟨⟨b, by
      have hw : w.toList.length = m := w.2
      have hg : γ.toList.length = m := γ.2
      have hy : y.toList.length = αlen + 1 := y.2
      rw [mem_specAlphabet_iff w γ le_rfl hm]
      have hne : b ≠ w.toList[0]'(by omega) := by
        simpa [hlcp, b] using getElem_lcp_ne y.toList w.toList (by omega) (by omega)
      have hxor_ne : w.toList[0]'(by omega) + γ.toList[0]'(by omega) ≠
          b + γ.toList[0]'(by omega) := fun h ↦ hne.symm ((xor_right_inj _ _ _).mp h)
      have h0 := hant 0 (by omega)
      have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
        rw [length_wordXor, hw, hg, min_self]; exact hm
      have hfac_len : (factorAt (y.toList ++ w.toList) 0 m).length = m :=
        length_factorAt _ 0 m (by rw [List.length_append, hy, hw]; omega)
      have hlen2 : 0 < (wordXor (factorAt (y.toList ++ w.toList) 0 m) γ.toList).length := by
        rw [length_wordXor, hfac_len, hg, min_self]; exact hm
      have hfac0 : (factorAt (y.toList ++ w.toList) 0 m)[0]'(by rw [hfac_len]; exact hm) = b := by
        rw [getElem_factorAt_eq (y.toList ++ w.toList) 0 m 0 0 hm
          (by rw [List.length_append, hy, hw]; omega) rfl, List.getElem_append_left (by omega)]
      have hiff := list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2
        (by simp) (by
          rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
            getElem_wordXor (factorAt (y.toList ++ w.toList) 0 m) γ.toList 0
              (by rw [hfac_len]; exact hm) (by omega), hfac0]
          exact hxor_ne)
      rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
        getElem_wordXor (factorAt (y.toList ++ w.toList) 0 m) γ.toList 0
          (by rw [hfac_len]; exact hm) (by omega), hfac0] at hiff
      exact hiff.mp h0⟩,
    ⟨y', by
      intro j hj
      have hy' : y'.toList.length = αlen := y'.2
      have hy : y.toList.length = αlen + 1 := y.2
      have hfac : factorAt (y'.toList ++ w.toList) j m =
          factorAt (y.toList ++ w.toList) (j + 1) m := by
        change factorAt (y.toList.drop 1 ++ w.toList) j m =
          factorAt (y.toList ++ w.toList) (j + 1) m
        rw [factorAt_def, factorAt_def,
          ← List.drop_append_of_le_length (by omega), List.drop_drop, Nat.add_comm 1 j]
      rw [hfac]
      exact hant (j + 1) (by omega)⟩⟩

private def antemerZeroInv [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (αlen : ℕ) :
    specAlphabet w γ 1 × {y' : List.Vector α αlen // isAntemer w γ y'.toList} →
      {y : List.Vector α (αlen + 1) // isAntemer w γ y.toList ∧ lcp y.toList w.toList = 0}
  | ⟨⟨b, hb⟩, ⟨y', hy'⟩⟩ =>
    let y : List.Vector α (αlen + 1) := ⟨b :: y'.toList, by simp⟩
    ⟨y, by
      have hw : w.toList.length = m := w.2
      have hg : γ.toList.length = m := γ.2
      have hy'len : y'.toList.length = αlen := y'.2
      have hylen : y.toList.length = αlen + 1 := y.2
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [hylen] at hj
        cases j with
        | zero =>
          have hmem := (mem_specAlphabet_iff w γ le_rfl hm b).mp hb
          have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
            rw [length_wordXor, hw, hg, min_self]; exact hm
          have hfac_len : (factorAt (y.toList ++ w.toList) 0 m).length = m := by
            apply length_factorAt
            rw [List.length_append, hylen, hw]
            omega
          have hlen2 : 0 < (wordXor (factorAt (y.toList ++ w.toList) 0 m) γ.toList).length := by
            rw [length_wordXor, hfac_len, hg, min_self]; exact hm
          have hfac0 :
              (factorAt (y.toList ++ w.toList) 0 m)[0]'(by rw [hfac_len]; exact hm) = b := by
            rw [getElem_factorAt_eq (y.toList ++ w.toList) 0 m 0 0 hm
              (by rw [List.length_append, hylen, hw]; omega) rfl]
            rfl
          apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 (by simp)
          rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
            getElem_wordXor (factorAt (y.toList ++ w.toList) 0 m) γ.toList 0
              (by rw [hfac_len]; exact hm) (by omega), hfac0]
          exact hmem
        | succ j' =>
          have hj' : j' < y'.toList.length := by omega
          have hfac : factorAt (y.toList ++ w.toList) (j' + 1) m =
              factorAt (y'.toList ++ w.toList) j' m := by
            change factorAt ((b :: y'.toList) ++ w.toList) (j' + 1) m =
              factorAt (y'.toList ++ w.toList) j' m
            rw [factorAt_def, factorAt_def, List.cons_append, List.drop_succ_cons]
          rw [hfac]
          exact hy' j' hj'
      · rw [lcp_eq_iff]
        refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ _ ↦ ?_⟩
        change (b :: y'.toList)[0] ≠ w.toList[0]
        exact ne_of_mem_specAlphabet w γ le_rfl hm hb⟩

/-- Zero-prefix antemer recurrence (successor form): for `1 ≤ m` and any `αlen : ℕ`,
$A_0(\alpha + 1) = |\Sigma_1| \cdot A(\alpha)$. -/
theorem antemerCountPrefix_zero_succ [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (αlen : ℕ) :
    antemerCountPrefix w γ 0 (αlen + 1) =
      (specAlphabet w γ 1).card * antemerCount w γ αlen := by
  have heq :
      {y : List.Vector α (αlen + 1) // isAntemer w γ y.toList ∧ lcp y.toList w.toList = 0} ≃
      specAlphabet w γ 1 × {y' : List.Vector α αlen // isAntemer w γ y'.toList} :=
    { toFun := antemerZeroFwd w γ hm αlen
      invFun := antemerZeroInv w γ hm αlen
      left_inv := by
        rintro ⟨⟨yl, hyl⟩, hant, hlcp⟩
        ext1
        apply List.Vector.toList_injective
        change yl[0]'(by simp [hyl]) :: yl.drop 1 = yl
        cases yl with
        | nil => simp at hyl
        | cons a tl => rfl
      right_inv := by
        rintro ⟨⟨b, hb⟩, ⟨⟨y'l, hy'l⟩, hy'⟩⟩
        ext1
        · rfl
        · ext1
          apply List.Vector.toList_injective
          rfl }
  have hcard := Fintype.card_congr heq
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype] at hcard
  simpa [antemerCountPrefix_def, antemerCount_def] using hcard

/-- Zero-prefix antemer recurrence: for `1 ≤ m` and `1 ≤ αlen`,
$A_0(\alpha) = |\Sigma_1| \cdot A(\alpha - 1)$. -/
theorem antemerCountPrefix_zero [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) {αlen : ℕ} (hα : 1 ≤ αlen) :
    antemerCountPrefix w γ 0 αlen =
      (specAlphabet w γ 1).card * antemerCount w γ (αlen - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : αlen ≠ 0)
  exact antemerCountPrefix_zero_succ w γ hm k

private theorem self_antemer_factor_gt_iff
    (w γ : List.Vector α m) {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) (him : i ≤ m) :
    wordXor w.toList γ.toList <
        wordXor (factorAt (w.toList.take i ++ w.toList) (j - 1) m) γ.toList ↔
      autocorrGt w γ i j = 1 ∨
        (autocorrEq w γ i j = 1 ∧ antemerSuffixInd w γ (i - j) = 1) := by
  have hw : w.toList.length = m := w.2
  have hg : γ.toList.length = m := γ.2
  set len := i + 1 - j
  have hti : (w.toList.take i).length = i := by simp [hw, him]
  have hfac_len : (factorAt (w.toList.take i ++ w.toList) (j - 1) m).length = m := by
    apply length_factorAt
    simp [hti, hw]
    omega
  have htake_fac : (factorAt (w.toList.take i ++ w.toList) (j - 1) m).take len =
      (w.toList.drop (j - 1)).take len := by
    rw [take_factorAt _ _ _ _ (by omega), factorAt_def]
    have hdrop1 : ((w.toList.take i ++ w.toList).drop (j - 1)).take len =
        ((w.toList.take i).drop (j - 1)).take len := by
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hti]; omega)]
    have hdrop2 : (w.toList.drop (j - 1)).take len =
        ((w.toList.take i).drop (j - 1)).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hdrop1, ← hdrop2]
  rcases autocorr_trichotomy w γ i j with hlt | heq | hgt
  · have hlt' := (autocorrLt_eq_one_iff w γ i j).mp hlt
    have hnot_gt : autocorrGt w γ i j ≠ 1 :=
      fun h ↦ lt_asymm hlt' ((autocorrGt_eq_one_iff w γ i j).mp h)
    have hnot_eq : autocorrEq w γ i j ≠ 1 :=
      fun h ↦ ne_of_lt hlt' ((autocorrEq_eq_one_iff w γ i j).mp h)
    simp only [hnot_gt, hnot_eq, false_and, or_self, iff_false, not_lt]
    apply le_of_lt
    apply list_lt_of_take_lt (n := len)
    rw [wordXor_take, wordXor_take, htake_fac]
    exact hlt'
  · have heq' := (autocorrEq_eq_one_iff w γ i j).mp heq
    have hnot_gt : autocorrGt w γ i j ≠ 1 := by
      intro h
      rw [autocorrGt_eq_one_iff, heq'] at h
      exact lt_irrefl _ h
    simp only [hnot_gt, heq, true_and, false_or, antemerSuffixInd_eq_one_iff]
    have htake_xor :
        (wordXor w.toList γ.toList).take len =
        (wordXor (factorAt (w.toList.take i ++ w.toList) (j - 1) m) γ.toList).take len := by
      rw [wordXor_take, wordXor_take, htake_fac]
      exact heq'.symm
    rw [list_lt_iff_drop_lt_of_take_eq htake_xor, wordXor_drop, wordXor_drop]
    have hdrop_w : w.toList.drop len = w.toList.drop (i - j + 1) := by
      congr 1; omega
    have hdrop_g : γ.toList.drop len = γ.toList.drop (i - j + 1) := by
      congr 1; omega
    have hdrop_fac : (factorAt (w.toList.take i ++ w.toList) (j - 1) m).drop len =
        w.toList.take (m - (i - j) - 1) := by
      rw [factorAt_def, List.drop_take]
      have hdrop_eq : (w.toList.take i ++ w.toList).drop (j - 1 + len) = w.toList := by
        have hidx : j - 1 + len = i := by omega
        simp [hidx, hti]
      rw [List.drop_drop, hdrop_eq]
      congr 1
      omega
    rw [hdrop_w, hdrop_g, hdrop_fac]
  · simp only [hgt, true_or, iff_true]
    apply list_lt_of_take_lt (n := len)
    rw [wordXor_take, wordXor_take, htake_fac]
    exact (autocorrGt_eq_one_iff w γ i j).mp hgt

/-- Diagonal antemer formula ($i = \alpha$): for any `i ≤ m`,
$A_i(i) = \prod_{j=1}^i (\mathbf{R}_{i,j}^> + \mathbf{R}_{i,j}^= \cdot \mathbf{S}_{i-j})$. -/
theorem antemerCountPrefix_self [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (him : i ≤ m) :
    antemerCountPrefix w γ i i =
      ∏ j ∈ Finset.Icc 1 i,
        (autocorrGt w γ i j + autocorrEq w γ i j * antemerSuffixInd w γ (i - j)) := by
  have hw : w.toList.length = m := w.2
  let y₀ : List.Vector α i := ⟨w.toList.take i, by simp [hw, him]⟩
  have hy₀_len : y₀.toList.length = i := y₀.2
  have huniq : ∀ y : List.Vector α i, lcp y.toList w.toList = i ↔ y = y₀ := by
    intro y
    constructor
    · intro hlcp
      apply List.Vector.toList_injective
      have ht := take_lcp_eq y.toList w.toList
      rw [hlcp, List.take_of_length_le (le_of_eq (vec_len y))] at ht
      exact ht
    · rintro rfl
      rw [lcp_eq_iff]
      refine ⟨le_of_eq hy₀_len.symm, by omega, by simp [y₀], fun hy _ ↦ ?_⟩
      omega
  have hfilter :
      (Finset.univ.filter fun y : List.Vector α i ↦
        isAntemer w γ y.toList ∧ lcp y.toList w.toList = i) =
      if isAntemer w γ y₀.toList then {y₀} else ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, huniq y]
    split_ifs with hant
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨hant, rfl⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hy, rfl⟩
      exact hant hy
  rw [antemerCountPrefix_def, hfilter]
  have hant_iff : isAntemer w γ y₀.toList ↔
      ∀ j ∈ Finset.Icc 1 i,
        autocorrGt w γ i j = 1 ∨
          (autocorrEq w γ i j = 1 ∧ antemerSuffixInd w γ (i - j) = 1) := by
    rw [isAntemer_def, hy₀_len]
    constructor
    · intro h j hj
      rw [Finset.mem_Icc] at hj
      exact (self_antemer_factor_gt_iff w γ hj.1 hj.2 him).mp (h (j - 1) (by omega))
    · intro h r hr
      have hmem : r + 1 ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 := (self_antemer_factor_gt_iff w γ (by omega : 1 ≤ r + 1)
        (by omega : r + 1 ≤ i) him).mpr (h (r + 1) hmem)
      have hidx1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      change wordXor w.toList γ.toList <
        wordXor (factorAt (w.toList.take i ++ w.toList) r m) γ.toList
      simpa only [hidx1] using h1
  split_ifs with hant
  · rw [Finset.card_singleton]
    have hall := hant_iff.mp hant
    symm
    apply Finset.prod_eq_one
    intro j hj
    rcases hall j hj with hgt | ⟨heq, hs⟩
    · have hne : autocorrEq w γ i j = 0 := by
        by_contra h0
        have heq1 : autocorrEq w γ i j = 1 := by
          rw [autocorrEq_def] at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
        rw [autocorrEq_eq_one_iff] at heq1
        rw [autocorrGt_eq_one_iff, heq1] at hgt
        exact lt_irrefl _ hgt
      rw [hgt, hne, zero_mul, add_zero]
    · have hne : autocorrGt w γ i j = 0 := by
        by_contra h0
        have hgt1 : autocorrGt w γ i j = 1 := by
          rw [autocorrGt_def] at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
        rw [autocorrGt_eq_one_iff, (autocorrEq_eq_one_iff w γ i j).mp heq] at hgt1
        exact lt_irrefl _ hgt1
      rw [hne, heq, hs, mul_one, zero_add]
  · rw [Finset.card_empty]
    rw [hant_iff] at hant
    push Not at hant
    rcases hant with ⟨j, hj, hnot⟩
    symm
    apply Finset.prod_eq_zero hj
    rcases autocorr_trichotomy w γ i j with hlt | heq | hgt
    · have h1 : autocorrGt w γ i j = 0 := by
        rw [autocorrGt_def]
        rw [autocorrLt_def] at hlt
        split_ifs at hlt ⊢ <;> simp_all
      have h2 : autocorrEq w γ i j = 0 := by
        rw [autocorrEq_def]
        rw [autocorrLt_def] at hlt
        split_ifs at hlt ⊢ <;> simp_all
      rw [h1, h2, zero_mul, add_zero]
    · have h1 : autocorrGt w γ i j = 0 := by
        rw [autocorrGt_def]
        rw [autocorrEq_def] at heq
        split_ifs at heq ⊢ <;> simp_all
      have hs0 : antemerSuffixInd w γ (i - j) = 0 := by
        have hne : ¬ (wordXor (w.toList.drop (i - j + 1)) (γ.toList.drop (i - j + 1)) <
            wordXor (w.toList.take (m - (i - j) - 1)) (γ.toList.drop (i - j + 1))) := by
          intro h
          exact hnot.2 heq ((antemerSuffixInd_eq_one_iff w γ (i - j)).mpr h)
        simp [antemerSuffixInd_def, hne]
      rw [h1, heq, hs0, mul_zero, add_zero]
    · exact absurd hgt hnot.1

end BoundaryCases

end Papers.arxiv_2602_03337
