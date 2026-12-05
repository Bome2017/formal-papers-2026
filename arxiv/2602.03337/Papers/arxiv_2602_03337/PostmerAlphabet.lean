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

public import Papers.arxiv_2602_03337.PostmerEdgeCases

import Mathlib.Data.Finset.Card

/-!
# Thresholded Prefix-Letter Vectors and Postmer Transition Alphabets (Section 4.2)

This module formalizes the first half of Section 4.2 (`postmers.tex`) of Florian Ingels, Antoine
Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the
same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **Thresholded prefix-letter vector (`\eqref{eq:tilde_prefix}`)**:
   $$\widetilde{\mathbf{T}}_i(a, \beta) =
     \mathbf{T}_i(a) \cdot [\beta \ge m + \mathbf{T}_i(a) - 1]$$
   (`postmerNextLetterVec`).
2. **Repaired next-letter alphabet (`\label{lemma:postmers:letters_possible}`)**:
   $\Sigma_P(i, \beta)$ (`postmerAlphabet`), its partitions `postmerAlphabetZero`
   ($\Sigma_P^{=0}(i, \beta)$) and `postmerAlphabetNonzero` ($\Sigma_P^{\neq 0}(i, \beta)$), and
   next-letter membership `postmer_next_letter_mem`.

## Main declarations

- `Papers.arxiv_2602_03337.postmerNextLetterVec`: thresholded prefix-letter vector
  $\widetilde{\mathbf{T}}_i(a, \beta)$.
- `Papers.arxiv_2602_03337.postmerAlphabet`,
  `Papers.arxiv_2602_03337.postmerAlphabetZero`,
  `Papers.arxiv_2602_03337.postmerAlphabetNonzero`,
  `Papers.arxiv_2602_03337.postmer_next_letter_mem`: transition alphabets and next-letter
  membership.

## Source correspondence

- `postmers.tex` (Section 4.2, lines 26–53):
  - `\eqref{eq:tilde_prefix}`: `postmerNextLetterVec`.
  - `\label{lemma:postmers:letters_possible}`: `postmerAlphabet`, `postmer_next_letter_mem`.

## Formalization notes

- In `\label{lemma:postmers:letters_possible}` (`postmers.tex`, lines 50–51), the index set
  $L_i(\beta)$ ranges over $2 \le j \le m$ (out of bounds for $j > i$) and filters by
  $\widetilde{\mathbf{T}}_i(a_l, \beta) \neq 0$ instead of the exact $m$-mer existence thresholds
  $\beta \ge m + i$ ($l = 1$) and $\beta \ge m - 1 + j$ ($2 \le j \le i$). The repaired alphabet
  and membership theorem are proved here; a counterexample is in `Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

/-! ### 1. Thresholded Prefix-Letter Vector (`\eqref{eq:tilde_prefix}`) -/

section ThresholdedVector

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

/-- Thresholded prefix-letter vector
$\widetilde{\mathbf{T}}_i(a, \beta) =
  \mathbf{T}_i(a) \cdot [\beta \ge m + \mathbf{T}_i(a) - 1]$. -/
def postmerNextLetterVec (w γ : List.Vector α m) (i : ℕ) (a : α) (β : ℕ) : ℕ :=
  if m + prefixLetterVec w γ i a ≤ β + 1 then prefixLetterVec w γ i a else 0

/-- Definitional unfolding of `postmerNextLetterVec`. -/
theorem postmerNextLetterVec_def (w γ : List.Vector α m) (i : ℕ) (a : α) (β : ℕ) :
    postmerNextLetterVec w γ i a β =
      if m + prefixLetterVec w γ i a ≤ β + 1 then prefixLetterVec w γ i a else 0 :=
  rfl

/-- Upper bound $\widetilde{\mathbf{T}}_i(a, \beta) \le i + 1$ for `1 ≤ i ≤ m`. -/
theorem postmerNextLetterVec_le (w γ : List.Vector α m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (a : α) (β : ℕ) :
    postmerNextLetterVec w γ i a β ≤ i + 1 := by
  rw [postmerNextLetterVec_def]
  split_ifs
  · exact prefixLetterVec_le w γ hi1 him a
  · exact Nat.zero_le _

/-- Whenever `postmerNextLetterVec w γ i a β ≠ 0` (`1 ≤ i ≤ m`), it equals
`prefixLetterVec w γ i a`, is at least `2`, and satisfies
`m + postmerNextLetterVec w γ i a β ≤ β + 1`. -/
theorem postmerNextLetterVec_ne_zero_spec (w γ : List.Vector α m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (a : α) (β : ℕ)
    (hne : postmerNextLetterVec w γ i a β ≠ 0) :
    postmerNextLetterVec w γ i a β = prefixLetterVec w γ i a ∧
      2 ≤ postmerNextLetterVec w γ i a β ∧
      postmerNextLetterVec w γ i a β ≤ i + 1 ∧
      m + postmerNextLetterVec w γ i a β ≤ β + 1 := by
  rw [postmerNextLetterVec_def] at hne ⊢
  split_ifs at hne ⊢ with hle
  · have h2 := two_le_prefixLetterVec_of_ne_zero w γ hi1 him a hne
    have hi := prefixLetterVec_le w γ hi1 him a
    exact ⟨rfl, h2, hi, hle⟩
  · exact absurd rfl hne

end ThresholdedVector

/-! ### 2. Postmer Transition Alphabets (`\label{lemma:postmers:letters_possible}`) -/

section PostmerAlphabet

variable {α : Type*} {m : ℕ} [AddCommGroup α] [LinearOrder α]

/-- Repaired next-letter alphabet $\Sigma_P(i, \beta)$ for $\beta > m$ and `1 ≤ i ≤ m`:
$$\Sigma_P(i, \beta) = \Sigma_{i+1} \cap
  (\text{if } m + i \le \beta \text{ then } \Sigma_1 \cup \{a_1\} \text{ else } \Sigma) \cap
  \bigcap_{\substack{2 \le j \le i \\ m - 1 + j \le \beta,\, \mathbf{R}_{i,j}^= = 1}}
    (\Sigma_{i-j+2} \cup \{a_{i-j+2}\}).$$ -/
def postmerAlphabet [Fintype α]
    (w γ : List.Vector α m) (i β : ℕ) : Finset α :=
  if hi1 : 1 ≤ i then
    if him : i ≤ m then
      Finset.univ.filter fun a : α ↦
        a ∈ specAlphabet w γ (i + 1) ∧
        (m + i ≤ β →
          a ∈ insert (w.toList[0]'(by rw [vec_len w]; omega)) (specAlphabet w γ 1)) ∧
        ∀ j ∈ Finset.Icc 2 i,
          if _hj : 2 ≤ j ∧ j ≤ i then
            m - 1 + j ≤ β → autocorrEq w γ i j = 1 →
              a ∈ insert
                (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))
                (specAlphabet w γ (i + 2 - j))
          else True
    else ∅
  else ∅

/-- Membership characterization for `postmerAlphabet` (`1 ≤ i ≤ m`). -/
@[simp, grind =]
theorem mem_postmerAlphabet_iff [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (β : ℕ) (a : α) :
    a ∈ postmerAlphabet w γ i β ↔
      a ∈ specAlphabet w γ (i + 1) ∧
      (m + i ≤ β →
        a ∈ insert (w.toList[0]'(by rw [vec_len w]; omega)) (specAlphabet w γ 1)) ∧
      ∀ j : ℕ, ∀ (_hj2 : 2 ≤ j) (_hji : j ≤ i), m - 1 + j ≤ β → autocorrEq w γ i j = 1 →
        a ∈ insert
          (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))
          (specAlphabet w γ (i + 2 - j)) := by
  rw [postmerAlphabet, dite_eq_left_of_eq_true (eq_true hi1),
    dite_eq_left_of_eq_true (eq_true him), Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_Icc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h j hj2 hji
    simpa [hj2, hji] using h j ⟨hj2, hji⟩
  · intro h j hj
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    exact h j hj.1 hj.2

/-- Whenever `1 ≤ i < m`, every `a ∈ postmerAlphabet w γ i β` satisfies `a ≠ a_{i+1}`. -/
theorem ne_of_mem_postmerAlphabet [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) (β : ℕ)
    {a : α} (ha : a ∈ postmerAlphabet w γ i β) :
    a ≠ w.toList[i]'(by rw [vec_len w]; omega) := by
  rw [mem_postmerAlphabet_iff w γ hi1 (le_of_lt him) β] at ha
  exact ne_of_mem_specAlphabet w γ (by omega) him ha.1

/-- Partition
$\Sigma_P^{=0}(i, \beta) =
  \{a \in \Sigma_P(i, \beta) : \widetilde{\mathbf{T}}_i(a, \beta) = 0\}$. -/
def postmerAlphabetZero [Fintype α]
    (w γ : List.Vector α m) (i β : ℕ) : Finset α :=
  (postmerAlphabet w γ i β).filter fun a ↦ postmerNextLetterVec w γ i a β = 0

/-- Partition
$\Sigma_P^{\neq 0}(i, \beta) =
  \{a \in \Sigma_P(i, \beta) : \widetilde{\mathbf{T}}_i(a, \beta) \neq 0\}$. -/
def postmerAlphabetNonzero [Fintype α]
    (w γ : List.Vector α m) (i β : ℕ) : Finset α :=
  (postmerAlphabet w γ i β).filter fun a ↦ postmerNextLetterVec w γ i a β ≠ 0

private theorem postmer_prefix_mem_alphabet [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    (a : α) (rest : List α) (hlen : (w.toList.take i ++ [a] ++ rest).length = β)
    (ha_ne : ∀ him' : i < m, a ≠ w.toList[i]'(by rw [vec_len w]; omega))
    (hpost : isPostmer w γ (w.toList.take i ++ [a] ++ rest)) :
    a ∈ postmerAlphabet w γ i β := by
  obtain ⟨hw, hg⟩ : w.toList.length = m ∧ γ.toList.length = m := ⟨vec_len w, vec_len γ⟩
  have hti_le : i ≤ w.toList.length := by omega
  set L := w.toList.take i ++ [a] ++ rest
  have hL_len : L.length = i + 1 + rest.length :=
    length_take_append_singleton_append w.toList rest hw him a
  rw [mem_postmerAlphabet_iff w γ hi1 him β]
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_eq_of_le him with him' | rfl
    · rw [mem_specAlphabet_iff w γ (by omega) him']
      have hle0 := hpost 0 (by omega)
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
      have hg1 : (wordXor w.toList γ.toList)[i]'hlen1 =
          w.toList[i]'(by omega) + γ.toList[i]'(by omega) :=
        getElem_wordXor w.toList γ.toList i (by omega) (by omega)
      have hg2 : (wordXor (factorAt L 0 m) γ.toList)[i]'hlen2 =
          a + γ.toList[i]'(by omega) := by
        rw [getElem_wordXor (factorAt L 0 m) γ.toList i (by rw [hfac_len]; exact him') (by omega)]
        congr 1
        rw [getElem_factorAt_eq L 0 m i i him' (by omega) (Nat.zero_add i)]
        simp only [L, List.append_assoc]
        exact getElem_take_append_cons w.toList rest hti_le a
      have hne : (wordXor w.toList γ.toList)[i]'hlen1 ≠
          (wordXor (factorAt L 0 m) γ.toList)[i]'hlen2 := by
        rw [hg1, hg2]
        exact fun h ↦ (ha_ne him').symm ((xor_right_inj _ _ _).mp h)
      have hlt : wordXor w.toList γ.toList < wordXor (factorAt L 0 m) γ.toList :=
        lt_of_le_of_ne hle0 fun heq ↦ hne (by simp [heq])
      rw [list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 htake hne, hg1, hg2] at hlt
      exact hlt
    · simp
  · intro hmi
    rw [Finset.mem_insert, mem_specAlphabet_iff w γ le_rfl (by omega)]
    have hle := hpost i (by omega)
    have hfac_len : (factorAt L i m).length = m := length_factorAt L i m (by omega)
    have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
      rw [length_wordXor, hw, hg, min_self]; omega
    have hlen2 : 0 < (wordXor (factorAt L i m) γ.toList).length := by
      rw [length_wordXor, hfac_len, hg, min_self]; omega
    have hgetL : L[i]'(by omega) = a := by
      simp only [L, List.append_assoc]
      exact getElem_take_append_cons w.toList rest hti_le a
    have hfac0 : (factorAt L i m)[0]'(by rw [hfac_len]; omega) = a := by
      rw [getElem_factorAt_eq L i m 0 i (by omega) (by omega) (Nat.add_zero i), hgetL]
    by_cases ha0 : a = w.toList[0]'(by omega)
    · exact Or.inl ha0
    · refine Or.inr ?_
      have hne : (wordXor w.toList γ.toList)[0]'hlen1 ≠
          (wordXor (factorAt L i m) γ.toList)[0]'hlen2 := by
        rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
          getElem_wordXor (factorAt L i m) γ.toList 0 (by rw [hfac_len]; omega) (by omega), hfac0]
        exact fun h ↦ ha0 ((xor_right_inj _ _ _).mp h).symm
      have hlt : wordXor w.toList γ.toList < wordXor (factorAt L i m) γ.toList :=
        lt_of_le_of_ne hle fun heq ↦ hne (by simp [heq])
      rw [list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 (by simp) hne,
        getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
        getElem_wordXor (factorAt L i m) γ.toList 0 (by rw [hfac_len]; omega) (by omega),
        hfac0] at hlt
      exact hlt
  · intro j hj2 hji hmj heq
    rw [Finset.mem_insert, mem_specAlphabet_iff w γ (by omega) (by omega)]
    set r := j - 1
    set len := i - r
    have hle := hpost r (by omega)
    have hfac_len : (factorAt L r m).length = m := length_factorAt L r m (by omega)
    have hlen1 : len < (wordXor w.toList γ.toList).length := by
      rw [length_wordXor, hw, hg, min_self]; omega
    have hlen2 : len < (wordXor (factorAt L r m) γ.toList).length := by
      rw [length_wordXor, hfac_len, hg, min_self]; omega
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
    have htake : (wordXor w.toList γ.toList).take len =
        (wordXor (factorAt L r m) γ.toList).take len := by
      rw [wordXor_take, wordXor_take, htake_fac]
      have h1 := (autocorrEq_eq_one_iff w γ i j).mp heq
      have hlen_eq : i + 1 - j = len := by omega
      have hj_eq : j - 1 = r := rfl
      rw [hlen_eq, hj_eq] at h1
      exact h1.symm
    have hgetL : (factorAt L r m)[len]'(by rw [hfac_len]; omega) = a := by
      rw [getElem_factorAt_eq L r m len i (by omega) (by omega) (by omega)]
      simp only [L, List.append_assoc]
      exact getElem_take_append_cons w.toList rest hti_le a
    have hidx_eq : i + 2 - j - 1 = len := by omega
    by_cases haj : a = w.toList[len]'(by omega)
    · refine Or.inl (haj.trans ?_)
      congr 1; omega
    · refine Or.inr ?_
      have hne : (wordXor w.toList γ.toList)[len]'hlen1 ≠
          (wordXor (factorAt L r m) γ.toList)[len]'hlen2 := by
        rw [getElem_wordXor w.toList γ.toList len (by omega) (by omega),
          getElem_wordXor (factorAt L r m) γ.toList len (by rw [hfac_len]; omega) (by omega),
          hgetL]
        exact fun h ↦ haj ((xor_right_inj _ _ _).mp h).symm
      have hlt : wordXor w.toList γ.toList < wordXor (factorAt L r m) γ.toList :=
        lt_of_le_of_ne hle fun heq' ↦ hne (by simp [heq'])
      rw [list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 htake hne,
        getElem_wordXor w.toList γ.toList len (by omega) (by omega),
        getElem_wordXor (factorAt L r m) γ.toList len (by rw [hfac_len]; omega) (by omega),
        hgetL] at hlt
      exact (add_lt_add_of_idx_eq w.toList γ.toList a hidx_eq.symm
        (by omega) (by omega)).mp hlt

/-- For $\beta > m$ and `1 ≤ i ≤ m`, if `z` is a postmer of length `β` sharing a prefix of length
`i` with `w`, then its `(i+1)`-th letter `z[i]` belongs to $\Sigma_P(i, \beta)$
(`postmerAlphabet w γ i β`). -/
theorem postmer_next_letter_mem [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hmβ : m < β)
    {z : List.Vector α β} (hpost : isPostmer w γ z.toList) (hlcp : lcp z.toList w.toList = i) :
    z.toList[i]'(by rw [vec_len z]; omega) ∈ postmerAlphabet w γ i β := by
  have hz : z.toList.length = β := vec_len z
  have hw : w.toList.length = m := vec_len w
  have ha_ne : ∀ him' : i < m, z.toList[i]'(by omega) ≠ w.toList[i]'(by omega) := by
    intro him'
    simpa [hlcp] using getElem_lcp_ne z.toList w.toList (by omega) (by omega)
  have hdecomp :
      z.toList = w.toList.take i ++ [z.toList[i]'(by omega)] ++ z.toList.drop (i + 1) := by
    have h1 := List.take_append_drop (i + 1) z.toList
    have h2 : z.toList.take (i + 1) = z.toList.take i ++ [z.toList[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have h3 : z.toList.take i = w.toList.take i := take_eq_of_le_lcp z.toList w.toList i (by omega)
    rw [h2, h3] at h1
    exact h1.symm
  have hlen :
      (w.toList.take i ++ [z.toList[i]'(by omega)] ++ z.toList.drop (i + 1)).length = β := by
    rw [← hdecomp, hz]
  rw [hdecomp] at hpost
  exact postmer_prefix_mem_alphabet w γ hi1 him hmβ _ _ hlen ha_ne hpost

end PostmerAlphabet

end Papers.arxiv_2602_03337
