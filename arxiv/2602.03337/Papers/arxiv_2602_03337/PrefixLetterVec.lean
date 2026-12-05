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

public import Papers.arxiv_2602_03337.AntemerBoundary

import Mathlib.Data.Finset.Card

/-!
# Prefix-Letter Vectors and Antemer Transition Alphabets (Section 3.2)

This module formalizes prefix-letter vectors and antemer next-letter alphabets from Section 3.2
(`antemers.tex`) of Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël Salson, *Vigemers:
on the number of $k$-mers sharing the same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **Prefix-letter vector $\mathbf{T}_i$ (`\label{def:prefix_letter_vectors}`)**:
   `prefixLetterVec`, its base value $\mathbf{T}_1(a) = 2 \cdot [a = a_1]$, bounds
   $2 \le \mathbf{T}_i(a) \le i + 1$ when nonzero, and characterizing specifications
   `prefixLetterVec_eq_zero_props` and `prefixLetterVec_ne_zero_props`.
2. **Antemer next-letter alphabet $\Sigma_A(i)$ (`\label{lemma:antemers:letters_possible}`)**:
   `antemerAlphabet`, its partition into `antemerAlphabetZero` ($\Sigma_A^{=0}(i)$) and
   `antemerAlphabetNonzero` ($\Sigma_A^{\neq 0}(i)$), and the next-letter constraint
   `antemer_next_letter_mem`.

## Main declarations

- `Papers.arxiv_2602_03337.prefixLetterVec`, `Papers.arxiv_2602_03337.prefixLetterVec_one`,
  `Papers.arxiv_2602_03337.prefixLetterVec_le`,
  `Papers.arxiv_2602_03337.two_le_prefixLetterVec_of_ne_zero`,
  `Papers.arxiv_2602_03337.prefixLetterVec_eq_zero_props`,
  `Papers.arxiv_2602_03337.prefixLetterVec_ne_zero_props`: prefix-letter vector $\mathbf{T}_i$.
- `Papers.arxiv_2602_03337.antemerAlphabet`, `Papers.arxiv_2602_03337.antemerAlphabetZero`,
  `Papers.arxiv_2602_03337.antemerAlphabetNonzero`,
  `Papers.arxiv_2602_03337.antemer_next_letter_mem`: antemer transition alphabets and Lemma
  `\label{lemma:antemers:letters_possible}`.

## Source correspondence

- `antemers.tex` (Section 3.2, lines 22–52):
  - `\label{lemma:antemers:letters_possible}`: `antemerAlphabet`, `antemer_next_letter_mem`.
  - `\label{def:prefix_letter_vectors}`: `prefixLetterVec`, `prefixLetterVec_one`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

/-! ### 1. Prefix-Letter Vector $\mathbf{T}_i$ (`\label{def:prefix_letter_vectors}`) -/

section PrefixLetterVec

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

/-- The `i`-th prefix-letter vector $\mathbf{T}_i(a) \in [\![0, i + 1]\!]$ for `1 ≤ i ≤ m` and
`a : α`:
- $\mathbf{T}_1(a) = 2 \cdot [a = a_1]$;
- for `2 ≤ i ≤ m`,
  $\mathbf{T}_i(a) = \min \{2 \le j \le i : \mathbf{R}_{i,j}^= = 1 \wedge a_{i-j+2} = a\}$
  if nonempty, and $(i + 1) \cdot [a = a_1]$ otherwise. -/
def prefixLetterVec (w γ : List.Vector α m) (i : ℕ) (a : α) : ℕ :=
  if hi1 : 1 ≤ i then
    if him : i ≤ m then
      let S := (Finset.Icc 2 i).filter fun j ↦
        if _hj : 2 ≤ j ∧ j ≤ i then
          autocorrEq w γ i j = 1 ∧
            w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
        else False
      if hS : S.Nonempty then S.min' hS
      else if a = w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0
    else 0
  else 0

/-- Definitional unfolding of `prefixLetterVec`. -/
theorem prefixLetterVec_def (w γ : List.Vector α m) (i : ℕ) (a : α) :
    prefixLetterVec w γ i a =
      if hi1 : 1 ≤ i then
        if him : i ≤ m then
          let S := (Finset.Icc 2 i).filter fun j ↦
            if _hj : 2 ≤ j ∧ j ≤ i then
              autocorrEq w γ i j = 1 ∧
                w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
            else False
          if hS : S.Nonempty then S.min' hS
          else if a = w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0
        else 0
      else 0 :=
  rfl

/-- At `i = 0`, `prefixLetterVec w γ 0 a = 0`. -/
@[simp]
theorem prefixLetterVec_zero (w γ : List.Vector α m) (a : α) :
    prefixLetterVec w γ 0 a = 0 :=
  rfl

/-- For `i = 1` (`1 ≤ m`), $\mathbf{T}_1(a) = 2 \cdot [a = a_1]$. -/
@[simp]
theorem prefixLetterVec_one (w γ : List.Vector α m) (hm : 1 ≤ m) (a : α) :
    prefixLetterVec w γ 1 a = if a = w.toList[0]'(by rw [vec_len w]; omega) then 2 else 0 := by
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  rw [prefixLetterVec, dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hm)]
  have hS : ¬ ((Finset.Icc 2 1).filter fun j ↦
      if _hj : 2 ≤ j ∧ j ≤ 1 then
        autocorrEq w γ 1 j = 1 ∧
          w.toList[1 + 1 - j]'(by rw [vec_len w]; omega) = a
      else False).Nonempty := by
    simp
  rw [dite_eq_right_of_eq_false (eq_false hS)]

/-- Upper bound $\mathbf{T}_i(a) \le i + 1$ for `1 ≤ i ≤ m`. -/
theorem prefixLetterVec_le (w γ : List.Vector α m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (a : α) :
    prefixLetterVec w γ i a ≤ i + 1 := by
  rw [prefixLetterVec, dite_eq_left_of_eq_true (eq_true hi1),
    dite_eq_left_of_eq_true (eq_true him)]
  by_cases hS : ((Finset.Icc 2 i).filter fun j ↦
      if _hj : 2 ≤ j ∧ j ≤ i then
        autocorrEq w γ i j = 1 ∧
          w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
      else False).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hS)]
    obtain ⟨j, hj⟩ := hS
    have hle := Finset.min'_le _ j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    omega
  · rw [dite_eq_right_of_eq_false (eq_false hS)]
    split_ifs <;> omega

/-- Lower bound: whenever `prefixLetterVec w γ i a ≠ 0` (`1 ≤ i ≤ m`), we have
`2 ≤ prefixLetterVec w γ i a`. -/
theorem two_le_prefixLetterVec_of_ne_zero (w γ : List.Vector α m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (a : α)
    (hne : prefixLetterVec w γ i a ≠ 0) :
    2 ≤ prefixLetterVec w γ i a := by
  rw [prefixLetterVec, dite_eq_left_of_eq_true (eq_true hi1),
    dite_eq_left_of_eq_true (eq_true him)] at hne ⊢
  by_cases hS : ((Finset.Icc 2 i).filter fun j ↦
      if _hj : 2 ≤ j ∧ j ≤ i then
        autocorrEq w γ i j = 1 ∧
          w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
      else False).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hS)]
    have hmem := Finset.min'_mem _ hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    exact hmem.1.1
  · rw [dite_eq_right_of_eq_false (eq_false hS)] at hne ⊢
    split_ifs at hne ⊢
    · omega
    · exact absurd rfl hne

/-- Characterization when $\mathbf{T}_i(a) = 0$: `a ≠ a₁` and no `2 ≤ j ≤ i` has
$\mathbf{R}_{i,j}^= = 1$ with `a_{i-j+2} = a`. -/
theorem prefixLetterVec_eq_zero_props
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (a : α)
    (hT0 : prefixLetterVec w γ i a = 0) :
    a ≠ w.toList[0]'(by rw [vec_len w]; omega) ∧
    ∀ j : ℕ, ∀ (hj2 : 2 ≤ j) (hji : j ≤ i), autocorrEq w γ i j = 1 →
      a ≠ w.toList[i + 1 - j]'(by rw [vec_len w]; omega) := by
  have hw : w.toList.length = m := w.2
  let S := (Finset.Icc 2 i).filter fun j ↦
    if _hj : 2 ≤ j ∧ j ≤ i then
      autocorrEq w γ i j = 1 ∧
        w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
    else False
  have hTdef : prefixLetterVec w γ i a =
      if hS : S.Nonempty then S.min' hS
      else if a = w.toList[0]'(by omega) then i + 1 else 0 := by
    rw [prefixLetterVec, dite_eq_left_of_eq_true (eq_true hi1),
      dite_eq_left_of_eq_true (eq_true him)]
  by_cases hS : S.Nonempty
  · rw [hTdef, dite_eq_left_of_eq_true (eq_true hS)] at hT0
    have hmem := Finset.min'_mem S hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega
  · rw [hTdef, dite_eq_right_of_eq_false (eq_false hS)] at hT0
    by_cases ha0 : a = w.toList[0]'(by omega)
    · simp [ha0] at hT0
    · refine ⟨ha0, fun j hj2 hji heq heq_a ↦ ?_⟩
      apply hS
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hji⟩, ?_⟩⟩
      rw [dite_eq_left_of_eq_true (eq_true ⟨hj2, hji⟩)]
      exact ⟨heq, heq_a.symm⟩

/-- Characterization when $\mathbf{T}_i(a) \neq 0$: bounds `2 ≤ T_i(a) ≤ i + 1`, matching
autocorrelation equality witness, and minimality. -/
theorem prefixLetterVec_ne_zero_props
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (a : α)
    (hTne : prefixLetterVec w γ i a ≠ 0) :
    2 ≤ prefixLetterVec w γ i a ∧ prefixLetterVec w γ i a ≤ i + 1 ∧
    ((prefixLetterVec w γ i a = i + 1 ∧ a = w.toList[0]'(by rw [vec_len w]; omega)) ∨
      (prefixLetterVec w γ i a ≤ i ∧ autocorrEq w γ i (prefixLetterVec w γ i a) = 1 ∧
        a = w.toList[i + 1 - prefixLetterVec w γ i a]'(by
          have hw : w.toList.length = m := w.2
          have h2 := two_le_prefixLetterVec_of_ne_zero w γ hi1 him a hTne
          have hle := prefixLetterVec_le w γ hi1 him a
          omega))) ∧
    ∀ j : ℕ, ∀ (hj2 : 2 ≤ j) (hji : j ≤ i), j < prefixLetterVec w γ i a → autocorrEq w γ i j = 1 →
      a ≠ w.toList[i + 1 - j]'(by rw [vec_len w]; omega) := by
  have hw : w.toList.length = m := w.2
  let S := (Finset.Icc 2 i).filter fun j ↦
    if _hj : 2 ≤ j ∧ j ≤ i then
      autocorrEq w γ i j = 1 ∧
        w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
    else False
  have hTdef : prefixLetterVec w γ i a =
      if hS : S.Nonempty then S.min' hS
      else if a = w.toList[0]'(by omega) then i + 1 else 0 := by
    rw [prefixLetterVec, dite_eq_left_of_eq_true (eq_true hi1),
      dite_eq_left_of_eq_true (eq_true him)]
  by_cases hS : S.Nonempty
  · have hT_eq : prefixLetterVec w γ i a = S.min' hS := by
      rw [hTdef, dite_eq_left_of_eq_true (eq_true hS)]
    have hmem := Finset.min'_mem S hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have hmin2 : 2 ≤ S.min' hS := hmem.1.1
    have hmini : S.min' hS ≤ i := hmem.1.2
    have hpred := hmem.2
    rw [dite_eq_left_of_eq_true (eq_true ⟨hmin2, hmini⟩)] at hpred
    simp_rw [hT_eq]
    refine ⟨hmin2, by omega, Or.inr ⟨hmini, hpred.1, hpred.2.symm⟩, ?_⟩
    intro j hj2 hji hjt heq ha_eq
    have hj_mem : j ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hji⟩, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true ⟨hj2, hji⟩)]
      exact ⟨heq, ha_eq.symm⟩
    have hle := Finset.min'_le S j hj_mem
    omega
  · by_cases ha0 : a = w.toList[0]'(by omega)
    · have hT_eq : prefixLetterVec w γ i a = i + 1 := by
        rw [hTdef, dite_eq_right_of_eq_false (eq_false hS)]
        simp [ha0]
      simp_rw [hT_eq]
      refine ⟨by omega, by simp, Or.inl ⟨by simp, ha0⟩, ?_⟩
      intro j hj2 hji _ heq ha_eq
      apply hS
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hji⟩, ?_⟩⟩
      rw [dite_eq_left_of_eq_true (eq_true ⟨hj2, hji⟩)]
      exact ⟨heq, ha_eq.symm⟩
    · have hT_eq : prefixLetterVec w γ i a = 0 := by
        rw [hTdef, dite_eq_right_of_eq_false (eq_false hS)]
        simp [ha0]
      exact absurd hT_eq hTne

end PrefixLetterVec

/-! ### 2. Antemer Next-Letter Alphabet $\Sigma_A(i)$ (`\label{lemma:antemers:letters_possible}`) -/

section AntemerAlphabet

variable {α : Type*} {m : ℕ} [AddCommGroup α] [LinearOrder α]

/-- Possible next letters $\Sigma_A(i)$ at position `i + 1` of an antemer sharing prefix `i` with
`w` (`1 ≤ i < m`):
$\Sigma_A(i) = \Sigma_{i+1} \cap (\Sigma_1 \cup \{a_1\}) \cap
  \bigcap_{2 \le j \le i,\, \mathbf{R}_{i,j}^= = 1} (\Sigma_{i-j+2} \cup \{a_{i-j+2}\})$. -/
def antemerAlphabet [Fintype α] (w γ : List.Vector α m) (i : ℕ) : Finset α :=
  if hi1 : 1 ≤ i then
    if him : i < m then
      Finset.univ.filter fun a : α ↦
        a ∈ specAlphabet w γ (i + 1) ∧
        a ∈ insert (w.toList[0]'(by rw [vec_len w]; omega)) (specAlphabet w γ 1) ∧
        ∀ j ∈ Finset.Icc 2 i,
          if _hj : 2 ≤ j ∧ j ≤ i then
            autocorrEq w γ i j = 1 →
              a ∈ insert
                (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))
                (specAlphabet w γ (i + 2 - j))
          else True
    else ∅
  else ∅

/-- Membership characterization for `antemerAlphabet` (`1 ≤ i < m`). -/
@[simp, grind =]
theorem mem_antemerAlphabet_iff [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) (a : α) :
    a ∈ antemerAlphabet w γ i ↔
      a ∈ specAlphabet w γ (i + 1) ∧
      a ∈ insert (w.toList[0]'(by rw [vec_len w]; omega)) (specAlphabet w γ 1) ∧
      ∀ j : ℕ, ∀ (_hj2 : 2 ≤ j) (_hji : j ≤ i), autocorrEq w γ i j = 1 →
        a ∈ insert
          (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))
          (specAlphabet w γ (i + 2 - j)) := by
  rw [antemerAlphabet, dite_eq_left_of_eq_true (eq_true hi1),
    dite_eq_left_of_eq_true (eq_true him), Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_Icc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h j hj2 hji
    simpa [hj2, hji] using h j ⟨hj2, hji⟩
  · intro h j hj
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    exact h j hj.1 hj.2

/-- Every letter `a ∈ antemerAlphabet w γ i` (`1 ≤ i < m`) satisfies `a ≠ a_{i+1}`. -/
theorem ne_of_mem_antemerAlphabet [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    {a : α} (ha : a ∈ antemerAlphabet w γ i) :
    a ≠ w.toList[i]'(by rw [vec_len w]; omega) := by
  rw [mem_antemerAlphabet_iff w γ hi1 him] at ha
  exact ne_of_mem_specAlphabet w γ (by omega) him ha.1

/-- Partition of $\Sigma_A(i)$ into
$\Sigma_A^{=0}(i) = \{a \in \Sigma_A(i) : \mathbf{T}_i(a) = 0\}$. -/
def antemerAlphabetZero [Fintype α]
    (w γ : List.Vector α m) (i : ℕ) : Finset α :=
  (antemerAlphabet w γ i).filter fun a ↦ prefixLetterVec w γ i a = 0

/-- Partition of $\Sigma_A(i)$ into
$\Sigma_A^{\neq 0}(i) = \{a \in \Sigma_A(i) : \mathbf{T}_i(a) \neq 0\}$. -/
def antemerAlphabetNonzero [Fintype α]
    (w γ : List.Vector α m) (i : ℕ) : Finset α :=
  (antemerAlphabet w γ i).filter fun a ↦ prefixLetterVec w γ i a ≠ 0

private theorem antemer_prefix_factor_at_zero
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

private theorem antemer_prefix_mem_alphabet [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    (a : α) (rest : List α) (ha_ne : a ≠ w.toList[i]'(by rw [vec_len w]; omega))
    (hant : isAntemer w γ (w.toList.take i ++ [a] ++ rest)) :
    a ∈ antemerAlphabet w γ i := by
  obtain ⟨hw, hg⟩ : w.toList.length = m ∧ γ.toList.length = m := ⟨w.2, γ.2⟩
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  have hL_len : L.length = i + 1 + rest.length :=
    length_take_append_singleton_append w.toList rest hw (le_of_lt him) a
  rw [mem_antemerAlphabet_iff w γ hi1 him]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_specAlphabet_iff w γ (by omega) him]
    exact (antemer_prefix_factor_at_zero w γ him a rest ha_ne).mp (hant 0 (by rw [hL_len]; omega))
  · by_cases ha0 : a = w.toList[0]'(by omega)
    · exact ha0 ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [mem_specAlphabet_iff w γ le_rfl (by omega)]
      have hlt := hant i (by rw [hL_len]; omega)
      have hfac_len : (factorAt (L ++ w.toList) i m).length = m := by
        apply length_factorAt; rw [List.length_append, hL_len, hw]; omega
      have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
        rw [length_wordXor, hw, hg, min_self]; omega
      have hlen2 : 0 < (wordXor (factorAt (L ++ w.toList) i m) γ.toList).length := by
        rw [length_wordXor, hfac_len, hg, min_self]; omega
      have hgetL : (L ++ w.toList)[i]'(by rw [List.length_append, hL_len, hw]; omega) = a := by
        simp only [L, List.append_assoc]
        exact getElem_take_append_cons w.toList (rest ++ w.toList) hti_le a
      have hfac0 : (factorAt (L ++ w.toList) i m)[0]'(by rw [hfac_len]; omega) = a := by
        rw [getElem_factorAt_eq (L ++ w.toList) i m 0 i (by omega)
          (by rw [List.length_append, hL_len, hw]; omega) (Nat.add_zero i), hgetL]
      have hxor_ne : (wordXor w.toList γ.toList)[0]'hlen1 ≠
          (wordXor (factorAt (L ++ w.toList) i m) γ.toList)[0]'hlen2 := by
        rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
          getElem_wordXor (factorAt (L ++ w.toList) i m) γ.toList 0
            (by rw [hfac_len]; omega) (by omega), hfac0]
        exact fun h ↦ ha0 ((xor_right_inj _ _ _).mp h).symm
      have hiff := list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 (by simp) hxor_ne
      rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
        getElem_wordXor (factorAt (L ++ w.toList) i m) γ.toList 0
          (by rw [hfac_len]; omega) (by omega), hfac0] at hiff
      exact hiff.mp hlt
  · intro j hj2 hji heq
    by_cases haj : a = w.toList[i + 1 - j]'(by omega)
    · exact haj ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [mem_specAlphabet_iff w γ (by omega) (by omega)]
      set r := j - 1
      set len := i - r
      have hlt := hant r (by rw [hL_len]; omega)
      have hfac_len : (factorAt (L ++ w.toList) r m).length = m := by
        apply length_factorAt; rw [List.length_append, hL_len, hw]; omega
      have hlen1 : len < (wordXor w.toList γ.toList).length := by
        rw [length_wordXor, hw, hg, min_self]; omega
      have hlen2 : len < (wordXor (factorAt (L ++ w.toList) r m) γ.toList).length := by
        rw [length_wordXor, hfac_len, hg, min_self]; omega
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
      have htake : (wordXor w.toList γ.toList).take len =
          (wordXor (factorAt (L ++ w.toList) r m) γ.toList).take len := by
        rw [wordXor_take, wordXor_take, htake_fac]
        have h1 := (autocorrEq_eq_one_iff w γ i j).mp heq
        have hlen_eq : i + 1 - j = len := by omega
        have hj_eq : j - 1 = r := rfl
        rw [hlen_eq, hj_eq] at h1
        exact h1.symm
      have hgetL : (factorAt (L ++ w.toList) r m)[len]'(by rw [hfac_len]; omega) = a := by
        rw [getElem_factorAt_eq (L ++ w.toList) r m len i (by omega)
          (by rw [List.length_append, hL_len, hw]; omega) (by omega)]
        simp only [L, List.append_assoc]
        exact getElem_take_append_cons w.toList (rest ++ w.toList) hti_le a
      have haj_len : a ≠ w.toList[len]'(by omega) := by
        intro h_eq; apply haj
        refine h_eq.trans ?_
        congr 1
        omega
      have hxor_ne : (wordXor w.toList γ.toList)[len]'hlen1 ≠
          (wordXor (factorAt (L ++ w.toList) r m) γ.toList)[len]'hlen2 := by
        rw [getElem_wordXor w.toList γ.toList len (by omega) (by omega),
          getElem_wordXor (factorAt (L ++ w.toList) r m) γ.toList len
            (by rw [hfac_len]; omega) (by omega), hgetL]
        exact fun h ↦ haj_len ((xor_right_inj _ _ _).mp h).symm
      have hiff := list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 htake hxor_ne
      rw [getElem_wordXor w.toList γ.toList len (by omega) (by omega),
        getElem_wordXor (factorAt (L ++ w.toList) r m) γ.toList len
          (by rw [hfac_len]; omega) (by omega), hgetL] at hiff
      have hlt_w : w.toList[len]'(by omega) + γ.toList[len]'(by omega) <
          a + γ.toList[len]'(by omega) := hiff.mp hlt
      exact (add_lt_add_of_idx_eq w.toList γ.toList a (by omega) (by omega) (by omega)).mp hlt_w

/-- For any `1 ≤ i < m`, if `y` is an antemer sharing a prefix of length `i` with `w` and having
length `> i`, then its `(i+1)`-th letter `y[i]` belongs to $\Sigma_A(i)$
(`antemerAlphabet w γ i`). -/
theorem antemer_next_letter_mem [Fintype α]
    (w γ : List.Vector α m) {i αlen : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hiα : i < αlen)
    {y : List.Vector α αlen} (hant : isAntemer w γ y.toList) (hlcp : lcp y.toList w.toList = i) :
    y.toList[i]'(by rw [vec_len y]; omega) ∈ antemerAlphabet w γ i := by
  have hylen : y.toList.length = αlen := y.2
  have hwlen : w.toList.length = m := w.2
  have ha_ne : y.toList[i]'(by omega) ≠ w.toList[i]'(by omega) := by
    simpa [hlcp] using getElem_lcp_ne y.toList w.toList (by omega) (by omega)
  have hdecomp :
      y.toList = w.toList.take i ++ [y.toList[i]'(by omega)] ++ y.toList.drop (i + 1) := by
    have h1 := List.take_append_drop (i + 1) y.toList
    have h2 : y.toList.take (i + 1) = y.toList.take i ++ [y.toList[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have h3 : y.toList.take i = w.toList.take i := take_eq_of_le_lcp y.toList w.toList i (by omega)
    rw [h2, h3] at h1
    exact h1.symm
  rw [hdecomp] at hant
  exact antemer_prefix_mem_alphabet w γ hi1 him _ _ ha_ne hant

end AntemerAlphabet

end Papers.arxiv_2602_03337
