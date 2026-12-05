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

public import Papers.arxiv_2602_03337.Antemers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Postmer Boundary and Small-Length Recurrences (Section 4.1)

This module formalizes the edge cases of Section 4 (`postmers.tex`) of Florian Ingels, Antoine
Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the
same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **Edge cases $0 < \beta \le m - 1$ (`lemma:postmers:small_values`)**:
   - Disjoint-extension alphabets $\Sigma_D(i)$ (`postmerDisjointAlphabet`),
     $\Sigma_D^{=0}(i)$ (`postmerDisjointAlphabetZero`), and
     $\Sigma_D^{\neq 0}(i)$ (`postmerDisjointAlphabetNonzero`).
   - $P_0(\beta) = (|\Sigma| - 1) \cdot P(\beta - 1)$ (`postmerCountPrefix_small_zero`),
     $P_\beta(\beta) = 1$ (`postmerCountPrefix_small_self`), and the repaired small-length
     recurrence `postmerCountPrefix_small` for $0 < i < \beta \le m - 1$.
2. **Boundary case $\beta = m$ (`lemma:postmers:m`)**:
   - $P_i(m) = |\Sigma_{i+1}| \cdot |\Sigma|^{m - (i + 1)}$ for $0 \le i \le m - 1$
     (`postmerCountPrefix_m`) and $P_m(m) = 1$ (`postmerCountPrefix_m_self`).
3. **Boundary case $\beta > m, i = 0$ (`lemma:postmers:i_0`)**:
   - $P_0(\beta) = |\Sigma_1| \cdot P(\beta - 1)$ (`postmerCountPrefix_zero_of_m_lt`).

## Main declarations

- `Papers.arxiv_2602_03337.postmerDisjointAlphabetZero`,
  `Papers.arxiv_2602_03337.postmerDisjointAlphabetNonzero`,
  `Papers.arxiv_2602_03337.postmerCountPrefix_small_zero`,
  `Papers.arxiv_2602_03337.postmerCountPrefix_small`,
  `Papers.arxiv_2602_03337.postmerCountPrefix_small_self`:
  disjoint-extension alphabets and repaired small-postmer recurrences.
- `Papers.arxiv_2602_03337.postmerCountPrefix_m`,
  `Papers.arxiv_2602_03337.postmerCountPrefix_m_self`: exact formulas at length $m$.
- `Papers.arxiv_2602_03337.postmerCountPrefix_zero_of_m_lt`: boundary recurrence at $i = 0$.

## Source correspondence

- `postmers.tex` (Section 4.1):
  - `\label{lemma:postmers:small_values}`: `postmerCountPrefix_small_zero`,
    `postmerCountPrefix_small`, `postmerCountPrefix_small_self`.
  - `\label{lemma:postmers:m}`: `postmerCountPrefix_m`, `postmerCountPrefix_m_self`.
  - `\label{lemma:postmers:i_0}`: `postmerCountPrefix_zero_of_m_lt`.

## Formalization notes

- In `\label{lemma:postmers:small_values}` (`postmers.tex`, line 9), the inner sum evaluates
  $P_{i'}(\beta + \mathbf{T}_i(a) + 1)$ instead of $P_{i'}(\beta - \mathbf{T}_i(a) + 1)$.
  The repaired recurrence is proved in `postmerCountPrefix_small`, and a counterexample to the
  published index is in `Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

/-! ### 1. Edge Cases $0 < \beta \le m - 1$ (`lemma:postmers:small_values`) -/

section SmallPostmers

variable {α : Type*} {m : ℕ}

/-- Disjoint next-letter alphabet $\Sigma_D(i) = \{a \in \Sigma : a \neq a_{i+1}\}$ for
`1 ≤ i < m`. -/
def postmerDisjointAlphabet [Fintype α] [DecidableEq α]
    (w : List.Vector α m) (i : ℕ) : Finset α :=
  if hi1 : 1 ≤ i then
    if him : i < m then
      Finset.univ.filter fun a : α ↦ a ≠ w.toList[i]'(by rw [vec_len w]; omega)
    else ∅
  else ∅

/-- Membership characterization for `postmerDisjointAlphabet` (`1 ≤ i < m`). -/
@[simp, grind =]
theorem mem_postmerDisjointAlphabet_iff [Fintype α] [DecidableEq α]
    (w : List.Vector α m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) (a : α) :
    a ∈ postmerDisjointAlphabet w i ↔ a ≠ w.toList[i]'(by rw [vec_len w]; omega) := by
  rw [postmerDisjointAlphabet, dite_eq_left_of_eq_true (eq_true hi1),
    dite_eq_left_of_eq_true (eq_true him), Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Partition
$\Sigma_D^{=0}(i) = \{a \in \Sigma : (a \neq a_{i+1}) \wedge (\mathbf{T}_i(a) = 0)\}$. -/
def postmerDisjointAlphabetZero [Add α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (i : ℕ) : Finset α :=
  (postmerDisjointAlphabet w i).filter fun a ↦ prefixLetterVec w γ i a = 0

/-- Partition
$\Sigma_D^{\neq 0}(i) = \{a \in \Sigma : (a \neq a_{i+1}) \wedge (\mathbf{T}_i(a) \neq 0)\}$. -/
def postmerDisjointAlphabetNonzero [Add α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (i : ℕ) : Finset α :=
  (postmerDisjointAlphabet w i).filter fun a ↦ prefixLetterVec w γ i a ≠ 0

/-- Small-postmer zero-prefix recurrence ($i = 0$): for $0 < \beta \le m - 1$,
$P_0(\beta) = (|\Sigma| - 1) \cdot P(\beta - 1)$. -/
theorem postmerCountPrefix_small_zero [Add α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β < m) :
    postmerCountPrefix w γ 0 β = (Fintype.card α - 1) * postmerCount w γ (β - 1) := by
  have hw : w.toList.length = m := vec_len w
  let a₀ : α := w.toList[0]'(by omega)
  let heq :
      {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = 0} ≃
      {b : α // b ≠ a₀} × List.Vector α (β - 1) :=
    { toFun := fun ⟨z, _, hlcp⟩ ↦
        have hz : z.toList.length = β := vec_len z
        ⟨⟨z.toList[0]'(by omega), by
          have hne := getElem_lcp_ne z.toList w.toList (by omega) (by omega)
          simpa [hlcp, a₀] using hne⟩,
        ⟨z.toList.drop 1, by simp [hz]⟩⟩
      invFun := fun ⟨⟨b, hb⟩, rest⟩ ↦
        have hrest : rest.toList.length = β - 1 := vec_len rest
        let z : List.Vector α β := ⟨b :: rest.toList, by simp [hrest]; omega⟩
        ⟨z, isPostmer_of_length_lt w γ (by rw [vec_len z]; exact hβm), by
          rw [lcp_eq_iff]
          refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ _ ↦ hb⟩⟩
      left_inv := by
        rintro ⟨⟨zl, hzl⟩, _, _⟩
        apply Subtype.ext; apply List.Vector.toList_injective
        cases zl with
        | nil => simp at hzl; omega
        | cons _ _ => rfl
      right_inv := by
        rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        rfl }
  have hcard := Fintype.card_congr heq
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_subtype] at hcard
  have hvec : Fintype.card (List.Vector α (β - 1)) = Fintype.card α ^ (β - 1) :=
    card_vector (β - 1)
  have herase : (Finset.univ.filter fun b : α ↦ b ≠ a₀).card = Fintype.card α - 1 := by
    have hset : (Finset.univ.filter fun b : α ↦ b ≠ a₀) = Finset.univ.erase a₀ := by
      ext b; simp [Finset.mem_erase]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
  rw [postmerCountPrefix_def, hcard, hvec, herase, postmerCount_of_lt w γ (by omega)]

/-- Small-postmer diagonal base case ($i = \beta$): for $0 \le \beta \le m - 1$,
$P_\beta(\beta) = 1$. -/
theorem postmerCountPrefix_small_self [Add α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) {β : ℕ} (hβm : β < m) :
    postmerCountPrefix w γ β β = 1 := by
  have hw : w.toList.length = m := vec_len w
  let z₀ : List.Vector α β := ⟨w.toList.take β, by simp [hw, le_of_lt hβm]⟩
  have hset : (Finset.univ.filter fun z : List.Vector α β ↦
      isPostmer w γ z.toList ∧ lcp z.toList w.toList = β) = {z₀} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hlcp⟩
      apply List.Vector.toList_injective
      have ht := take_eq_of_le_lcp z.toList w.toList β (le_of_eq hlcp.symm)
      rwa [List.take_of_length_le (le_of_eq (vec_len z))] at ht
    · rintro rfl
      refine ⟨isPostmer_of_length_lt w γ (by rw [vec_len z₀]; exact hβm), ?_⟩
      exact le_antisymm (by simpa [vec_len z₀] using lcp_le_left z₀.toList w.toList)
        (le_lcp_of_take_eq z₀.toList w.toList β (by simp [vec_len z₀]) (by omega)
          (by simp [z₀]))
  rw [postmerCountPrefix_def, hset, Finset.card_singleton]

private noncomputable def postmerSmallZeroFiberEquiv [Add α] [LinearOrder α]
    [Fintype α] (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (hiβ : i < β) (hβm : β < m) :
    {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        prefixLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) = 0} ≃
      postmerDisjointAlphabetZero w γ i ×
        {z' : List.Vector α (β - (i + 1)) // isPostmer w γ z'.toList} where
  toFun
    | ⟨z, _, hlcp, hT0⟩ =>
      have hz : z.toList.length = β := vec_len z
      have hw : w.toList.length = m := vec_len w
      let a := z.toList[i]'(by omega)
      have ha_ne : a ≠ w.toList[i]'(by omega) := by
        simpa [hlcp, a] using getElem_lcp_ne z.toList w.toList (by omega) (by omega)
      let ha : a ∈ postmerDisjointAlphabetZero w γ i :=
        Finset.mem_filter.mpr
          ⟨(mem_postmerDisjointAlphabet_iff w hi1 (by omega) a).mpr ha_ne, hT0⟩
      let rest : List.Vector α (β - (i + 1)) := ⟨z.toList.drop (i + 1), by simp [hz]⟩
      ⟨⟨a, ha⟩, ⟨rest, isPostmer_of_length_lt w γ (by rw [vec_len rest]; omega)⟩⟩
  invFun
    | ⟨⟨a, ha⟩, ⟨rest, _⟩⟩ =>
      have hw : w.toList.length = m := vec_len w
      have hrest : rest.toList.length = β - (i + 1) := vec_len rest
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hT0 := (Finset.mem_filter.mp ha).2
      let z : List.Vector α β :=
        ⟨w.toList.take i ++ [a] ++ rest.toList, by simp [hw, hrest]; omega⟩
      have hz_eq : z.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
      ⟨z, by
        have hz : z.toList.length = β := vec_len z
        have hti_le : i ≤ w.toList.length := by omega
        have hget : z.toList[i]'(by omega) = a :=
          getElem_eq_of_eq_take_append z.toList w.toList rest.toList (by omega) hti_le a hz_eq
        refine ⟨isPostmer_of_length_lt w γ (by omega), ?_, hget.symm ▸ hT0⟩
        rw [lcp_eq_iff]
        refine ⟨by omega, by omega,
          take_eq_of_eq_take_append z.toList w.toList rest.toList hti_le a hz_eq, fun hx _ ↦ ?_⟩
        rw [getElem_eq_of_eq_take_append z.toList w.toList rest.toList hx hti_le a hz_eq]
        exact (mem_postmerDisjointAlphabet_iff w hi1 (by omega) a).mp ha_mem⟩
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

private noncomputable def postmerSmallNonzeroFiberEquiv
    [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ}
    (hi1 : 1 ≤ i) (hiβ : i < β) (hβm : β < m)
    (a : α) (ha : a ∈ postmerDisjointAlphabetNonzero w γ i) :
    {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        z.toList[i]'(by rw [vec_len z]; omega) = a} ≃
      {zRem : List.Vector α (β + 1 - prefixLetterVec w γ i a) //
        isPostmer w γ zRem.toList ∧
          i + 2 - prefixLetterVec w γ i a ≤ lcp zRem.toList w.toList} where
  toFun
    | ⟨z, _, hlcp, hza⟩ =>
      have hw : w.toList.length = m := vec_len w
      have hz : z.toList.length = β := vec_len z
      let hTne := (Finset.mem_filter.mp ha).2
      let t := prefixLetterVec w γ i a
      have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (by omega) a hTne
      have ht2 : 2 ≤ t := ht_bounds.1
      have hti1 : t ≤ i + 1 := ht_bounds.2.1
      let rest : List.Vector α (β - (i + 1)) := ⟨z.toList.drop (i + 1), by simp [hz]⟩
      have hrest : rest.toList.length = β - (i + 1) := vec_len rest
      let zRem : List.Vector α (β + 1 - t) :=
        ⟨w.toList.take (i + 1 - t) ++ [a] ++ rest.toList, by
          simp only [List.length_append, List.length_singleton, List.length_take, hw, hrest]
          omega⟩
      have hzRem_def : zRem.toList = w.toList.take (i + 1 - t) ++ [a] ++ rest.toList := rfl
      ⟨zRem, by
        have hzRem_len : zRem.toList.length = β + 1 - t := vec_len zRem
        refine ⟨isPostmer_of_length_lt w γ (by omega), ?_⟩
        have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) :=
          take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 (by omega) hTne
        have hzRem_eq : zRem.toList = w.toList.take (i + 2 - t) ++ rest.toList := by
          rw [hzRem_def, hpref]
        apply le_lcp_of_take_eq zRem.toList w.toList (i + 2 - t) (by omega) (by omega)
        rw [hzRem_eq]
        have hlen_p : (w.toList.take (i + 2 - t)).length = i + 2 - t := by simp [hw]; omega
        rw [List.take_append_of_le_length (le_of_eq hlen_p.symm)]
        simp⟩
  invFun
    | ⟨zRem, _, hlcp_ge⟩ =>
      have hw : w.toList.length = m := vec_len w
      let ha_mem := (Finset.mem_filter.mp ha).1
      let hTne := (Finset.mem_filter.mp ha).2
      let t := prefixLetterVec w γ i a
      have hzRem_len : zRem.toList.length = β + 1 - t := vec_len zRem
      have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (by omega) a hTne
      have ht2 : 2 ≤ t := ht_bounds.1
      have hti1 : t ≤ i + 1 := ht_bounds.2.1
      let rest : List.Vector α (β - (i + 1)) :=
        ⟨zRem.toList.drop (i + 2 - t), by simp only [List.length_drop, hzRem_len]; omega⟩
      have hrest : rest.toList.length = β - (i + 1) := vec_len rest
      let z : List.Vector α β :=
        ⟨w.toList.take i ++ [a] ++ rest.toList, by
          simp only [List.length_append, List.length_singleton, List.length_take, hw, hrest]
          omega⟩
      have hz_def : z.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
      ⟨z, by
        have hz : z.toList.length = β := vec_len z
        have hti_le : i ≤ w.toList.length := by omega
        refine ⟨isPostmer_of_length_lt w γ (by omega), ?_, ?_⟩
        · rw [lcp_eq_iff]
          refine ⟨by omega, by omega,
            take_eq_of_eq_take_append z.toList w.toList rest.toList hti_le a hz_def,
            fun hx _ ↦ ?_⟩
          rw [getElem_eq_of_eq_take_append z.toList w.toList rest.toList hx hti_le a hz_def]
          exact (mem_postmerDisjointAlphabet_iff w hi1 (by omega) a).mp ha_mem
        · exact getElem_eq_of_eq_take_append z.toList w.toList rest.toList
            (by omega) hti_le a hz_def⟩
  left_inv := by
    rintro ⟨z, _, hlcp, hza⟩
    have hw : w.toList.length = m := vec_len w
    have hz : z.toList.length = β := vec_len z
    let hTne := (Finset.mem_filter.mp ha).2
    set t := prefixLetterVec w γ i a
    have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (by omega) a hTne
    have ht2 : 2 ≤ t := ht_bounds.1
    have hti1 : t ≤ i + 1 := ht_bounds.2.1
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
    let t := prefixLetterVec w γ i a
    have ht_bounds := prefixLetterVec_ne_zero_props w γ hi1 (by omega) a hTne
    have ht2 : 2 ≤ t := ht_bounds.1
    have hti1 : t ≤ i + 1 := ht_bounds.2.1
    have hpref : w.toList.take (i + 1 - t) ++ [a] = w.toList.take (i + 2 - t) :=
      take_add_singleton_of_prefixLetterVec_ne_zero w γ hi1 (by omega) hTne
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

/-- Fiberwise decomposition of postmers of length `len` whose longest common prefix with `w` is at
least `lb`. -/
theorem card_postmer_lcp_ge [Add α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (lb ub len : ℕ) (hle : min len m ≤ ub) :
    Fintype.card {z : List.Vector α len // isPostmer w γ z.toList ∧ lb ≤ lcp z.toList w.toList} =
      ∑ i' ∈ Finset.Icc lb ub, postmerCountPrefix w γ i' len := by
  rw [Fintype.card_subtype]
  have hmaps : ∀ z ∈ Finset.univ.filter
      (fun z : List.Vector α len ↦ isPostmer w γ z.toList ∧ lb ≤ lcp z.toList w.toList),
      lcp z.toList w.toList ∈ Finset.Icc lb ub := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_Icc]
    have hl := lcp_le_left z.toList w.toList
    have hr := lcp_le_right z.toList w.toList
    rw [vec_len z] at hl
    rw [vec_len w] at hr
    exact ⟨hz.2.2, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i' hi' ↦ ?_
  rw [Finset.mem_Icc] at hi'
  rw [postmerCountPrefix_def]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hp, _⟩, hlcp⟩ ↦ ⟨hp, hlcp⟩, fun ⟨hp, hlcp⟩ ↦ ⟨⟨hp, hlcp ▸ hi'.1⟩, hlcp⟩⟩

/-- Small-postmer general recurrence: for $0 < i < \beta \le m - 1$,
$$P_i(\beta) = |\Sigma_D^{=0}(i)| \cdot P(\beta - (i + 1)) +
  \sum_{a \in \Sigma_D^{\neq 0}(i)}
    \sum_{i' = i - \mathbf{T}_i(a) + 2}^{\beta - \mathbf{T}_i(a) + 1}
      P_{i'}(\beta - \mathbf{T}_i(a) + 1).$$ -/
theorem postmerCountPrefix_small [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ}
    (hi_pos : 0 < i) (hiβ : i < β) (hβm : β < m) :
    postmerCountPrefix w γ i β =
      (postmerDisjointAlphabetZero w γ i).card * postmerCount w γ (β - (i + 1)) +
        ∑ a ∈ postmerDisjointAlphabetNonzero w γ i,
          ∑ i' ∈ Finset.Icc (i + 2 - prefixLetterVec w γ i a)
              (β + 1 - prefixLetterVec w γ i a),
            postmerCountPrefix w γ i' (β + 1 - prefixLetterVec w γ i a) := by
  have hi1 : 1 ≤ i := hi_pos
  rw [postmerCountPrefix_def]
  have hpart :
      (Finset.univ.filter fun z : List.Vector α β ↦
        isPostmer w γ z.toList ∧ lcp z.toList w.toList = i).card =
      Fintype.card {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        prefixLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) = 0} +
      Fintype.card {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
        prefixLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1; ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      exact hz2.2.2 hz1.2.2
  rw [hpart]
  congr 1
  · have h1 := Fintype.card_congr (postmerSmallZeroFiberEquiv w γ hi1 hiβ hβm)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype, Fintype.card_subtype] at h1
    rw [Fintype.card_subtype, postmerCount_def]
    exact h1
  · have hw : w.toList.length = m := vec_len w
    have hsigma :
        {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
          prefixLetterVec w γ i (z.toList[i]'(by rw [vec_len z]; omega)) ≠ 0} ≃
        Σ a : postmerDisjointAlphabetNonzero w γ i,
          {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
            z.toList[i]'(by rw [vec_len z]; omega) = a.1} :=
      { toFun := fun ⟨z, hpost, hlcp, hTne⟩ ↦
          have hz : z.toList.length = β := vec_len z
          have ha_ne : z.toList[i]'(by omega) ≠ w.toList[i]'(by omega) := by
            simpa [hlcp] using getElem_lcp_ne z.toList w.toList (by omega) (by omega)
          ⟨⟨z.toList[i]'(by omega), Finset.mem_filter.mpr
            ⟨(mem_postmerDisjointAlphabet_iff w hi1 (by omega) _).mpr ha_ne, hTne⟩⟩,
            ⟨z, hpost, hlcp, rfl⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨z, hpost, hlcp, hza⟩⟩ ↦
          ⟨z, hpost, hlcp, by simpa [hza] using (Finset.mem_filter.mp ha).2⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨a, ha⟩, ⟨z, hpost, hlcp, hza⟩⟩ ↦ by cases hza; rfl }
    have hcard_sig := Fintype.card_congr hsigma
    rw [Fintype.card_sigma, Finset.univ_eq_attach, Finset.sum_attach
      (postmerDisjointAlphabetNonzero w γ i) (fun a ↦ Fintype.card
        {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i ∧
          z.toList[i]'(by rw [vec_len z]; omega) = a})] at hcard_sig
    rw [hcard_sig]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hcard_fib := Fintype.card_congr
      (postmerSmallNonzeroFiberEquiv w γ hi1 hiβ hβm a ha)
    rw [hcard_fib]
    exact card_postmer_lcp_ge w γ (i + 2 - prefixLetterVec w γ i a)
      (β + 1 - prefixLetterVec w γ i a) (β + 1 - prefixLetterVec w γ i a) (Nat.min_le_left _ _)

end SmallPostmers

/-! ### 2. Boundary Cases $\beta = m$ and $\beta > m, i = 0$ -/

section LengthMAndZero

variable {α : Type*} {m : ℕ} [AddCommGroup α] [LinearOrder α]

/-- Length-`m` postmer count for prefix length `0 ≤ i < m`:
$P_i(m) = |\Sigma_{i+1}| \cdot |\Sigma|^{m - (i + 1)}$. -/
theorem postmerCountPrefix_m [Fintype α]
    (w γ : List.Vector α m) {i : ℕ} (him : i < m) :
    postmerCountPrefix w γ i m =
      (specAlphabet w γ (i + 1)).card * (Fintype.card α) ^ (m - (i + 1)) := by
  have hw : w.toList.length = m := vec_len w
  have hg : γ.toList.length = m := vec_len γ
  let heq :
      {z : List.Vector α m // isPostmer w γ z.toList ∧ lcp z.toList w.toList = i} ≃
      specAlphabet w γ (i + 1) × List.Vector α (m - (i + 1)) :=
    { toFun := fun ⟨z, hpost, hlcp⟩ ↦
        have hz : z.toList.length = m := vec_len z
        let a := z.toList[i]'(by omega)
        have ha_ne : a ≠ w.toList[i]'(by omega) := by
          simpa [hlcp, a] using getElem_lcp_ne z.toList w.toList (by omega) (by omega)
        have ha_spec : a ∈ specAlphabet w γ (i + 1) := by
          rw [mem_specAlphabet_iff w γ (by omega) him]
          have hle := hpost 0 (by omega)
          have hfac : factorAt z.toList 0 m = z.toList := by
            rw [factorAt_def, List.drop_zero, List.take_of_length_le (le_of_eq hz)]
          rw [hfac] at hle
          have hlen1 : i < (wordXor w.toList γ.toList).length := by
            rw [length_wordXor, hw, hg, min_self]; exact him
          have hlen2 : i < (wordXor z.toList γ.toList).length := by
            rw [length_wordXor, hz, hg, min_self]; exact him
          have htake : (wordXor w.toList γ.toList).take i =
              (wordXor z.toList γ.toList).take i := by
            rw [wordXor_take, wordXor_take,
              (take_eq_of_le_lcp z.toList w.toList i (by omega)).symm]
          have hne_xor : (wordXor w.toList γ.toList)[i]'hlen1 ≠
              (wordXor z.toList γ.toList)[i]'hlen2 := by
            rw [getElem_wordXor w.toList γ.toList i (by omega) (by omega),
              getElem_wordXor z.toList γ.toList i (by omega) (by omega)]
            exact fun h ↦ ha_ne.symm ((xor_right_inj _ _ _).mp h)
          have hlt : wordXor w.toList γ.toList < wordXor z.toList γ.toList :=
            lt_of_le_of_ne hle fun heq_w ↦ hne_xor (by simp [heq_w])
          rw [list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 htake hne_xor,
            getElem_wordXor w.toList γ.toList i (by omega) (by omega),
            getElem_wordXor z.toList γ.toList i (by omega) (by omega)] at hlt
          exact hlt
        ⟨⟨a, ha_spec⟩, ⟨z.toList.drop (i + 1), by simp [hz]⟩⟩
      invFun := fun ⟨⟨a, ha⟩, rest⟩ ↦
        have hrest : rest.toList.length = m - (i + 1) := vec_len rest
        let z : List.Vector α m :=
          ⟨w.toList.take i ++ [a] ++ rest.toList, by simp [hw, hrest]; omega⟩
        have hz_eq : z.toList = w.toList.take i ++ [a] ++ rest.toList := rfl
        have hz : z.toList.length = m := vec_len z
        have hti_le : i ≤ w.toList.length := by omega
        ⟨z, by
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · have hj0 : j = 0 := by omega
            subst hj0
            have hfac : factorAt z.toList 0 m = z.toList := by
              rw [factorAt_def, List.drop_zero, List.take_of_length_le (le_of_eq hz)]
            rw [hfac]
            apply le_of_lt
            have hlen1 : i < (wordXor w.toList γ.toList).length := by
              rw [length_wordXor, hw, hg, min_self]; exact him
            have hlen2 : i < (wordXor z.toList γ.toList).length := by
              rw [length_wordXor, hz, hg, min_self]; exact him
            have htake : (wordXor w.toList γ.toList).take i =
                (wordXor z.toList γ.toList).take i := by
              rw [wordXor_take, wordXor_take,
                (take_eq_of_eq_take_append z.toList w.toList rest.toList hti_le a hz_eq).symm]
            apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 htake
            rw [getElem_wordXor w.toList γ.toList i (by omega) (by omega),
              getElem_wordXor z.toList γ.toList i (by omega) (by omega),
              getElem_eq_of_eq_take_append z.toList w.toList rest.toList (by omega) hti_le a hz_eq]
            exact (mem_specAlphabet_iff w γ (by omega) him a).mp ha
          · rw [lcp_eq_iff]
            refine ⟨by omega, by omega,
              take_eq_of_eq_take_append z.toList w.toList rest.toList hti_le a hz_eq,
              fun hx _ ↦ ?_⟩
            rw [getElem_eq_of_eq_take_append z.toList w.toList rest.toList hx hti_le a hz_eq]
            exact ne_of_mem_specAlphabet w γ (by omega) him ha⟩
      left_inv := by
        rintro ⟨z, _, hlcp⟩
        have hz : z.toList.length = m := vec_len z
        apply Subtype.ext; apply List.Vector.toList_injective
        have h1 := List.take_append_drop (i + 1) z.toList
        have h2 : z.toList.take (i + 1) = z.toList.take i ++ [z.toList[i]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have h3 : z.toList.take i = w.toList.take i :=
          take_eq_of_le_lcp z.toList w.toList i (by omega)
        change w.toList.take i ++ [z.toList[i]'(by omega)] ++ z.toList.drop (i + 1) = z.toList
        rw [← h3, ← h2]; exact h1
      right_inv := by
        rintro ⟨⟨a, ha⟩, rest⟩
        have hti_le : i ≤ w.toList.length := by omega
        ext1
        · exact Subtype.ext (getElem_take_append_singleton_append w.toList rest.toList hti_le a)
        · exact List.Vector.toList_injective
            (drop_take_append_singleton w.toList rest.toList hti_le a) }
  have hcard := Fintype.card_congr heq
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_coe] at hcard
  have hvec : Fintype.card (List.Vector α (m - (i + 1))) = Fintype.card α ^ (m - (i + 1)) :=
    card_vector (m - (i + 1))
  rw [postmerCountPrefix_def, hcard, hvec]

/-- Length-`m` postmer diagonal base case ($i = m$): $P_m(m) = 1$. -/
theorem postmerCountPrefix_m_self [Fintype α]
    (w γ : List.Vector α m) :
    postmerCountPrefix w γ m m = 1 := by
  have hw : w.toList.length = m := vec_len w
  have hset : (Finset.univ.filter fun z : List.Vector α m ↦
      isPostmer w γ z.toList ∧ lcp z.toList w.toList = m) = {w} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hlcp⟩
      apply List.Vector.toList_injective
      have ht := take_eq_of_le_lcp z.toList w.toList m (le_of_eq hlcp.symm)
      rwa [List.take_of_length_le (le_of_eq (vec_len z)),
        List.take_of_length_le (le_of_eq hw)] at ht
    · rintro rfl
      have hz : z.toList.length = m := vec_len z
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [factorAt_def, List.drop_zero, List.take_of_length_le (le_of_eq hz)]
      · exact le_antisymm (by simpa [hz] using lcp_le_left z.toList z.toList)
          (le_lcp_of_take_eq z.toList z.toList m (le_of_eq hz.symm) (le_of_eq hz.symm) rfl)
  rw [postmerCountPrefix_def, hset, Finset.card_singleton]

private noncomputable def postmerZeroLargeFiberEquiv [Fintype α]
    (w γ : List.Vector α m) {β : ℕ} (hmβ : m < β) :
    {z : List.Vector α β // isPostmer w γ z.toList ∧ lcp z.toList w.toList = 0} ≃
      specAlphabet w γ 1 × {z' : List.Vector α (β - 1) // isPostmer w γ z'.toList} where
  toFun
    | ⟨z, hpost, hlcp⟩ =>
      have hz : z.toList.length = β := vec_len z
      have hw : w.toList.length = m := vec_len w
      have hg : γ.toList.length = m := vec_len γ
      let b := z.toList[0]'(by omega)
      let z' : List.Vector α (β - 1) := ⟨z.toList.drop 1, by simp [hz]⟩
      ⟨⟨b, by
        by_cases hm0 : m = 0
        · subst hm0
          simp
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          rw [mem_specAlphabet_iff w γ le_rfl hm1]
          have hne : b ≠ w.toList[0]'(by omega) := by
            simpa [hlcp, b] using getElem_lcp_ne z.toList w.toList (by omega) (by omega)
          have hxor_ne : w.toList[0]'(by omega) + γ.toList[0]'(by omega) ≠
              b + γ.toList[0]'(by omega) :=
            fun h ↦ hne.symm ((xor_right_inj _ _ _).mp h)
          have h0 := hpost 0 (by omega)
          have hfac_len : (factorAt z.toList 0 m).length = m :=
            length_factorAt z.toList 0 m (by omega)
          have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
            rw [length_wordXor, hw, hg, min_self]; exact hm1
          have hlen2 : 0 < (wordXor (factorAt z.toList 0 m) γ.toList).length := by
            rw [length_wordXor, hfac_len, hg, min_self]; exact hm1
          have hfac0 : (factorAt z.toList 0 m)[0]'(by rw [hfac_len]; exact hm1) = b := by
            rw [getElem_factorAt_eq z.toList 0 m 0 0 hm1 (by omega) rfl]
          have hxor_ne' : (wordXor w.toList γ.toList)[0]'hlen1 ≠
              (wordXor (factorAt z.toList 0 m) γ.toList)[0]'hlen2 := by
            rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
              getElem_wordXor (factorAt z.toList 0 m) γ.toList 0
                (by rw [hfac_len]; exact hm1) (by omega), hfac0]
            exact hxor_ne
          have hlt : wordXor w.toList γ.toList <
              wordXor (factorAt z.toList 0 m) γ.toList :=
            lt_of_le_of_ne h0 fun heq ↦ hxor_ne' (by simp [heq])
          rw [list_lt_iff_getElem_lt_of_take_eq_of_ne hlen1 hlen2 (by simp) hxor_ne',
            getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
            getElem_wordXor (factorAt z.toList 0 m) γ.toList 0
              (by rw [hfac_len]; exact hm1) (by omega), hfac0] at hlt
          exact hlt⟩,
      ⟨z', fun j hj ↦ by
        have hz' : z'.toList.length = β - 1 := vec_len z'
        have hfac : factorAt z'.toList j m = factorAt z.toList (j + 1) m := by
          change factorAt (z.toList.drop 1) j m = factorAt z.toList (j + 1) m
          rw [factorAt_def, factorAt_def, List.drop_drop, Nat.add_comm 1 j]
        rw [hfac]
        exact hpost (j + 1) (by omega)⟩⟩
  invFun
    | ⟨⟨b, hb⟩, ⟨z', hz'⟩⟩ =>
      have hw : w.toList.length = m := vec_len w
      have hg : γ.toList.length = m := vec_len γ
      have hz'len : z'.toList.length = β - 1 := vec_len z'
      let z : List.Vector α β := ⟨b :: z'.toList, by simp [hz'len]; omega⟩
      have hzlen : z.toList.length = β := vec_len z
      ⟨z, by
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero =>
            by_cases hm0 : m = 0
            · subst hm0
              simp [factorAt_def]
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
              have hmem := (mem_specAlphabet_iff w γ le_rfl hm1 b).mp hb
              have hfac_len : (factorAt z.toList 0 m).length = m :=
                length_factorAt z.toList 0 m (by omega)
              have hlen1 : 0 < (wordXor w.toList γ.toList).length := by
                rw [length_wordXor, hw, hg, min_self]; exact hm1
              have hlen2 : 0 < (wordXor (factorAt z.toList 0 m) γ.toList).length := by
                rw [length_wordXor, hfac_len, hg, min_self]; exact hm1
              have hfac0 : (factorAt z.toList 0 m)[0]'(by rw [hfac_len]; exact hm1) = b := by
                rw [getElem_factorAt_eq z.toList 0 m 0 0 hm1 (by omega) rfl]; rfl
              apply le_of_lt
              apply list_lt_of_take_eq_of_getElem_lt hlen1 hlen2 (by simp)
              rw [getElem_wordXor w.toList γ.toList 0 (by omega) (by omega),
                getElem_wordXor (factorAt z.toList 0 m) γ.toList 0
                  (by rw [hfac_len]; exact hm1) (by omega), hfac0]
              exact hmem
          | succ j' =>
            have hfac : factorAt z.toList (j' + 1) m = factorAt z'.toList j' m := by
              change factorAt (b :: z'.toList) (j' + 1) m = factorAt z'.toList j' m
              rw [factorAt_def, factorAt_def, List.drop_succ_cons]
            rw [hfac]
            exact hz' j' (by omega)
        · rw [lcp_eq_iff]
          refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ hy ↦ ?_⟩
          have hm1 : 1 ≤ m := by omega
          change (b :: z'.toList)[0] ≠ w.toList[0]
          exact ne_of_mem_specAlphabet w γ le_rfl hm1 hb⟩
  left_inv := by
    rintro ⟨⟨zl, hzl⟩, _, _⟩
    apply Subtype.ext; apply List.Vector.toList_injective
    cases zl with
    | nil => simp at hzl; omega
    | cons _ _ => rfl
  right_inv := by
    rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl

/-- Large-postmer zero-prefix recurrence ($i = 0$): for $\beta > m$,
$P_0(\beta) = |\Sigma_1| \cdot P(\beta - 1)$. -/
theorem postmerCountPrefix_zero_of_m_lt [Fintype α]
    (w γ : List.Vector α m) {β : ℕ} (hmβ : m < β) :
    postmerCountPrefix w γ 0 β = (specAlphabet w γ 1).card * postmerCount w γ (β - 1) := by
  have hcard := Fintype.card_congr (postmerZeroLargeFiberEquiv w γ hmβ)
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype] at hcard
  simpa [postmerCountPrefix_def, postmerCount_def] using hcard

end LengthMAndZero

end Papers.arxiv_2602_03337
