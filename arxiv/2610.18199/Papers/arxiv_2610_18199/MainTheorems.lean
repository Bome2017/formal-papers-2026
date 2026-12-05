module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Bean,
   "A counting proof for the smallest critical set in a Latin square", arXiv:2610.18199 (v1),
   https://arxiv.org/abs/2610.18199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18199.DummyRemoval
public import Papers.arxiv_2610_18199.SmallOrderExamples

/-!
# Parity of Sub-Threshold Completions and Smallest Critical-Set Size

This module combines the modulo-2 square-free tag algebra (`ParityRules`), the row-expression
expansion and dummy-entry coefficient invariance (`RowExpressions`), the iterated dummy-entry
removal bound (`DummyRemoval`), the cyclic corner defining sets (`CornerSets`), and the
small-order witnesses (`SmallOrderExamples`) to formalize the two main theorems of
`arXiv:2610.18199v1` along with all section-level verification corollaries:
- **Sub-threshold completion parity** (Theorem A, Section 10): every partial Latin square of order
  `n` with fewer than `n ^ 2 / 4` filled cells has an even number of completions, forcing every
  defining set to have at least `n ^ 2 / 4` filled cells and yielding `n ^ 2 / 4 ≤ L.scs` and
  `n ^ 2 / 4 ≤ scsOrder n`.
- **Smallest critical-set size** (Theorem B, Section 11): the corner partial Latin square
  `cornerSet n` of `cyclicSquare n` is critical for every `n : ℕ`, giving
  `scsOrder n = (cyclicSquare n).scs = n ^ 2 / 4` together with threshold checks at order `3`.
- **Worked example verifications** (Sections 3, 4, 6.4, and 7–9): explicit top-row expression,
  coefficient, squaring, repeated-tag cancellation, post-removal pigeonhole sums, evenness, and
  multiple-completion corollaries for `exampleP3` through `exampleP7` and `exampleQ5`.

## Main declarations

- `Papers.arxiv_2610_18199.sq_sub_div_two_lt_sum_emptyColsInRow_sub`,
  `Papers.arxiv_2610_18199.toTagParityAlg_prod_matchingSum_markedTagTable_eq_zero`,
  `Papers.arxiv_2610_18199.even_completionCount_of_filledCellCount_lt`,
  `Papers.arxiv_2610_18199.even_completionCount_of_filledCellCount_lt_card`,
  `Papers.arxiv_2610_18199.two_le_completionCount_of_partialExtends_of_lt`,
  `Papers.arxiv_2610_18199.two_le_completionCount_of_partialExtends_of_lt_card`,
  `Papers.arxiv_2610_18199.exists_ne_partialExtends_of_lt`,
  `Papers.arxiv_2610_18199.exists_ne_partialExtends_of_lt_card`,
  `Papers.arxiv_2610_18199.sq_div_four_le_filledCellCount_of_isDefiningSet`,
  `Papers.arxiv_2610_18199.sq_div_four_le_filledCellCount_of_isDefiningSet_card`,
  `Papers.arxiv_2610_18199.sq_div_four_le_scs`, `Papers.arxiv_2610_18199.sq_div_four_le_scsOrder`:
  pigeonhole vanishing in `TagParityAlg n`, completion-count parity below `n ^ 2 / 4`, and
  defining-set / critical-set lower bounds.
- `Papers.arxiv_2610_18199.filledCellCount_cornerSet_three`,
  `Papers.arxiv_2610_18199.not_even_completionCount_cornerSet_three`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_cornerSet_three`,
  `Papers.arxiv_2610_18199.isCriticalSet_cornerSet`, `Papers.arxiv_2610_18199.scs_cyclicSquare`,
  `Papers.arxiv_2610_18199.scsOrder_eq_sq_div_four`,
  `Papers.arxiv_2610_18199.scsOrder_eq_scs_cyclicSquare`: order-`3` threshold checks, criticality
  of `cornerSet n`, and exact evaluation `scsOrder n = (cyclicSquare n).scs = n ^ 2 / 4`.
- `Papers.arxiv_2610_18199.matchingSum_tagTable_exampleP3_row_zero`,
  `Papers.arxiv_2610_18199.coeff_unsuppliedMonomial_prod_exampleP3`,
  `Papers.arxiv_2610_18199.toTagParityAlg_exampleP3_row_zero_sq`,
  `Papers.arxiv_2610_18199.nonLatinExampleP3`,
  `Papers.arxiv_2610_18199.row_bijective_nonLatinExampleP3`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP3_nonLatinExampleP3`,
  `Papers.arxiv_2610_18199.not_isLatinSquare_nonLatinExampleP3`,
  `Papers.arxiv_2610_18199.nonLatinExampleP3_tagProd_eq_zero`: row-expression and parity-rule
  verifications at order `3`.
- `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP3`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP4`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP5`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP6`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP7`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleQ5`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP3`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP4`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP5`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP6`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP7`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleQ5`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP4`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP5`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP6`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP7`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleQ5`: post-removal sum bounds, completion
  parity, and multiplicity checks for orders `3` through `7`.

## Source correspondence

`qu2.tex`:
- Theorem A and Section 10: `Papers.arxiv_2610_18199.sq_sub_div_two_lt_sum_emptyColsInRow_sub`,
  `Papers.arxiv_2610_18199.toTagParityAlg_prod_matchingSum_markedTagTable_eq_zero`,
  `Papers.arxiv_2610_18199.even_completionCount_of_filledCellCount_lt`,
  `Papers.arxiv_2610_18199.even_completionCount_of_filledCellCount_lt_card`,
  `Papers.arxiv_2610_18199.two_le_completionCount_of_partialExtends_of_lt`,
  `Papers.arxiv_2610_18199.two_le_completionCount_of_partialExtends_of_lt_card`,
  `Papers.arxiv_2610_18199.exists_ne_partialExtends_of_lt`,
  `Papers.arxiv_2610_18199.exists_ne_partialExtends_of_lt_card`,
  `Papers.arxiv_2610_18199.sq_div_four_le_filledCellCount_of_isDefiningSet`,
  `Papers.arxiv_2610_18199.sq_div_four_le_filledCellCount_of_isDefiningSet_card`,
  `Papers.arxiv_2610_18199.sq_div_four_le_scs`, `Papers.arxiv_2610_18199.sq_div_four_le_scsOrder`.
- Theorem B and Section 11: `Papers.arxiv_2610_18199.filledCellCount_cornerSet_three`,
  `Papers.arxiv_2610_18199.not_even_completionCount_cornerSet_three`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_cornerSet_three`,
  `Papers.arxiv_2610_18199.isCriticalSet_cornerSet`, `Papers.arxiv_2610_18199.scs_cyclicSquare`,
  `Papers.arxiv_2610_18199.scsOrder_eq_sq_div_four`,
  `Papers.arxiv_2610_18199.scsOrder_eq_scs_cyclicSquare`.
- Sections 3, 4, 6.4, and 7–9: `Papers.arxiv_2610_18199.matchingSum_tagTable_exampleP3_row_zero`,
  `Papers.arxiv_2610_18199.coeff_unsuppliedMonomial_prod_exampleP3`,
  `Papers.arxiv_2610_18199.toTagParityAlg_exampleP3_row_zero_sq`,
  `Papers.arxiv_2610_18199.nonLatinExampleP3_tagProd_eq_zero`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP3`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP4`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP5`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP6`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleP7`,
  `Papers.arxiv_2610_18199.sum_emptyColsInRow_sub_exampleQ5`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP3`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP4`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP5`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP6`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleP7`,
  `Papers.arxiv_2610_18199.even_completionCount_exampleQ5`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP4`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP5`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP6`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleP7`,
  `Papers.arxiv_2610_18199.two_le_completionCount_exampleQ5`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18199

open LatinSquare

/-! ### Sub-threshold completion parity and defining-set lower bounds -/

section SubThresholdParity

/-- For any partial array `P` on `Fin n` with `filledCellCount P < n ^ 2 / 4`, the total
excess of empty columns per row over `n / 2` strictly exceeds `(n - n / 2) ^ 2`. -/
theorem sq_sub_div_two_lt_sum_emptyColsInRow_sub {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (hm : filledCellCount P < n ^ 2 / 4) :
    (n - n / 2) ^ 2 < ∑ r : Fin n, ((emptyColsInRow P r).card - n / 2) := by
  set k := n / 2
  set q := n - k
  have hkq : k * q = n ^ 2 / 4 := div_two_mul_sub_div_two_eq_sq_div_four n
  have hm' : filledCellCount P < k * q := hkq ▸ hm
  have hsum_empty : ∑ r : Fin n, (emptyColsInRow P r).card = n ^ 2 - filledCellCount P :=
    sum_card_emptyColsInRow P
  have hle_sum :
      ∑ r : Fin n, (emptyColsInRow P r).card ≤
        (∑ r : Fin n, ((emptyColsInRow P r).card - k)) + n * k := by
    calc
      ∑ r : Fin n, (emptyColsInRow P r).card
          ≤ ∑ r : Fin n, ((emptyColsInRow P r).card - k + k) :=
            Finset.sum_le_sum fun r _ ↦ by omega
      _ = (∑ r : Fin n, ((emptyColsInRow P r).card - k)) + ∑ _ : Fin n, k :=
            Finset.sum_add_distrib
      _ = (∑ r : Fin n, ((emptyColsInRow P r).card - k)) + n * k := by
            simp [Finset.sum_const, Fintype.card_fin, smul_eq_mul]
  have hn_eq : n = k + q := by
    have hk_le : k ≤ n := Nat.div_le_self n 2
    omega
  have hn_sq : n ^ 2 = n * k + q ^ 2 + k * q := by
    calc
      n ^ 2 = (k + q) ^ 2 := by rw [← hn_eq]
      _ = (k + q) * k + q ^ 2 + k * q := by ring
      _ = n * k + q ^ 2 + k * q := by rw [← hn_eq]
  set W := ∑ r : Fin n, ((emptyColsInRow P r).card - k)
  set nk := n * k
  set q2 := q ^ 2
  set kq := k * q
  omega

private lemma prod_mem_pow_ideal_sum {ι R : Type*} [CommRing R] (E : Ideal R)
    (s : Finset ι) (f : ι → R) (k : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ E ^ (k i)) :
    (∏ i ∈ s, f i) ∈ E ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact Ideal.mul_mem_mul (hf a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- For any partial Latin square `P` on `Fin n` with `filledCellCount P < n ^ 2 / 4`, the
product of its `markedTagTable n` row expressions vanishes in `TagParityAlg n`. -/
theorem toTagParityAlg_prod_matchingSum_markedTagTable_eq_zero {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P)
    (hm : filledCellCount P < n ^ 2 / 4) :
    toTagParityAlg n
      (∏ r : Fin n,
        matchingSum (markedTagTable n) (emptyColsInRow P r) (missingSymsInRow P r)) = 0 := by
  classical
  let I := remainingIndexSet n (n / 2)
  let Y := tableAfterRemovals n (n / 2)
  let S : Finset (TagParityAlg n) := (I ×ˢ I).image fun p : Fin n × Fin n ↦ Y p.1 p.2
  let E : Ideal (TagParityAlg n) := Ideal.span (S : Set (TagParityAlg n))
  have hE_eq : E = Ideal.span ((fun p : Fin n × Fin n ↦ Y p.1 p.2) '' ↑(I ×ˢ I)) := by
    simp [E, S, Finset.coe_image]
  have hmem_row : ∀ r : Fin n,
      toTagParityAlg n
        (matchingSum (markedTagTable n) (emptyColsInRow P r) (missingSymsInRow P r)) ∈
        E ^ ((emptyColsInRow P r).card - n / 2) := by
    intro r
    have hmem_ideal := matchingSum_markedTagTable_mem_matchingIdeal_tableAfterRemovals
      (emptyColsInRow P r) (missingSymsInRow P r)
      (card_missingSymsInRow_eq_card_emptyColsInRow hP r).symm
    rw [hE_eq]
    exact matchingIdeal_le_pow_span_entries Y I I _ hmem_ideal
  have hmem_prod :
      toTagParityAlg n
        (∏ r : Fin n,
          matchingSum (markedTagTable n) (emptyColsInRow P r) (missingSymsInRow P r)) ∈
        E ^ (∑ r : Fin n, ((emptyColsInRow P r).card - n / 2)) := by
    rw [map_prod]
    exact prod_mem_pow_ideal_sum E Finset.univ _ _ fun r _ ↦ hmem_row r
  have hsq : ∀ z ∈ S, z ^ 2 = 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨v, s⟩, hvs, rfl⟩
    rw [Finset.mem_product] at hvs
    exact sq_eq_zero_of_parityConstantCoeff_eq_zero
      (parityConstantCoeff_tableAfterRemovals_div_two_eq_zero hvs.1 hvs.2)
  have hcard_le : S.card ≤ (n - n / 2) ^ 2 := by
    calc
      S.card ≤ (I ×ˢ I).card := Finset.card_image_le
      _ = I.card * I.card := Finset.card_product I I
      _ = (n - n / 2) * (n - n / 2) := by simp [I, card_remainingIndexSet]
      _ = (n - n / 2) ^ 2 := (sq (n - n / 2)).symm
  have hcard_lt : S.card < ∑ r : Fin n, ((emptyColsInRow P r).card - n / 2) :=
    hcard_le.trans_lt (sq_sub_div_two_lt_sum_emptyColsInRow_sub hm)
  have hbot : E ^ (∑ r : Fin n, ((emptyColsInRow P r).card - n / 2)) = ⊥ :=
    pow_span_eq_bot_of_sq_eq_zero_of_card_lt hsq hcard_lt
  rw [hbot] at hmem_prod
  exact Ideal.mem_bot.mp hmem_prod

/-- Every partial Latin square `P` on `Fin n` with `filledCellCount P < n ^ 2 / 4` has an even
number of completions. -/
theorem even_completionCount_of_filledCellCount_lt {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P)
    (hm : filledCellCount P < n ^ 2 / 4) :
    Even (completionCount P) := by
  rw [← coeff_unsuppliedMonomial_prod_matchingSum_markedTagTable hP]
  exact even_coeff_of_toTagParityAlg_eq_zero (unsuppliedMonomial_le_one P)
    (toTagParityAlg_prod_matchingSum_markedTagTable_eq_zero hP hm)

/-- Every partial Latin square `P` on a finite carrier `α` with
`filledCellCount P < (Fintype.card α) ^ 2 / 4` has an even number of completions. -/
theorem even_completionCount_of_filledCellCount_lt_card {α : Type*} [Fintype α]
    {P : α → α → Option α} (hP : IsPartialLatinSquare P)
    (hm : filledCellCount P < (Fintype.card α) ^ 2 / 4) :
    Even (completionCount P) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let Q : Fin (Fintype.card α) → Fin (Fintype.card α) → Option (Fin (Fintype.card α)) :=
    fun r c ↦ (P (e.symm r) (e.symm c)).map e
  have hQ : IsPartialLatinSquare Q := by
    rw [isPartialLatinSquare_iff] at hP ⊢
    refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, hes₁⟩
      rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, hes₂⟩
      have hs_eq : s₁ = s₂ := e.injective (hes₁.trans hes₂.symm)
      subst hs_eq
      exact e.symm.injective (hP.1 (e.symm r) (e.symm c₁) (e.symm c₂) s₁ hs₁ hs₂)
    · rcases Option.map_eq_some_iff.mp h₁ with ⟨s₁, hs₁, hes₁⟩
      rcases Option.map_eq_some_iff.mp h₂ with ⟨s₂, hs₂, hes₂⟩
      have hs_eq : s₁ = s₂ := e.injective (hes₁.trans hes₂.symm)
      subst hs_eq
      exact e.symm.injective (hP.2 (e.symm c) (e.symm r₁) (e.symm r₂) s₁ hs₁ hs₂)
  have hcard : filledCellCount Q = filledCellCount P := by
    rw [filledCellCount_def, filledCellCount_def]
    refine Finset.card_equiv (e.symm.prodCongr e.symm) fun ⟨r, c⟩ ↦ ?_
    simp [Q]
  have hcnt : completionCount P = completionCount Q :=
    completionCount_congr_equiv e e e fun r c ↦ by simp [Q]
  rw [hcnt]
  exact even_completionCount_of_filledCellCount_lt hQ (hcard.symm ▸ hm)

/-- Any partial array `P` on `Fin n` extending to `L` with `filledCellCount P < n ^ 2 / 4` has at
least two completions. -/
theorem two_le_completionCount_of_partialExtends_of_lt {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} {L : LatinSquare (Fin n)}
    (hExt : PartialExtends P L) (hm : filledCellCount P < n ^ 2 / 4) :
    2 ≤ completionCount P := by
  have heven := even_completionCount_of_filledCellCount_lt
    (L.isPartialLatinSquare_of_partialExtends hExt) hm
  have hpos := completionCount_pos_of_partialExtends hExt
  obtain ⟨k, hk⟩ := heven
  omega

/-- Any partial array `P` on a finite carrier `α` extending to `L` with
`filledCellCount P < (Fintype.card α) ^ 2 / 4` has at least two completions. -/
theorem two_le_completionCount_of_partialExtends_of_lt_card {α : Type*} [Fintype α]
    {P : α → α → Option α} {L : LatinSquare α} (hExt : PartialExtends P L)
    (hm : filledCellCount P < (Fintype.card α) ^ 2 / 4) :
    2 ≤ completionCount P := by
  have heven := even_completionCount_of_filledCellCount_lt_card
    (L.isPartialLatinSquare_of_partialExtends hExt) hm
  have hpos := completionCount_pos_of_partialExtends hExt
  obtain ⟨k, hk⟩ := heven
  omega

/-- Any partial array `P` on `Fin n` extending to `L` with `filledCellCount P < n ^ 2 / 4` admits
a distinct completion `L' ≠ L`. -/
theorem exists_ne_partialExtends_of_lt {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    {L : LatinSquare (Fin n)} (hExt : PartialExtends P L) (hm : filledCellCount P < n ^ 2 / 4) :
    ∃ L' : LatinSquare (Fin n), L' ≠ L ∧ PartialExtends P L' := by
  have h2 := two_le_completionCount_of_partialExtends_of_lt hExt hm
  obtain ⟨L₁, L₂, hne, h₁, h₂⟩ := one_lt_completionCount_iff.mp (by omega : 1 < completionCount P)
  by_cases h1L : L₁ = L
  · exact ⟨L₂, fun h2L ↦ hne (h1L.trans h2L.symm), h₂⟩
  · exact ⟨L₁, h1L, h₁⟩

/-- Any partial array `P` on a finite carrier `α` extending to `L` with
`filledCellCount P < (Fintype.card α) ^ 2 / 4` admits a distinct completion `L' ≠ L`. -/
theorem exists_ne_partialExtends_of_lt_card {α : Type*} [Fintype α]
    {P : α → α → Option α} {L : LatinSquare α} (hExt : PartialExtends P L)
    (hm : filledCellCount P < (Fintype.card α) ^ 2 / 4) :
    ∃ L' : LatinSquare α, L' ≠ L ∧ PartialExtends P L' := by
  have h2 := two_le_completionCount_of_partialExtends_of_lt_card hExt hm
  obtain ⟨L₁, L₂, hne, h₁, h₂⟩ := one_lt_completionCount_iff.mp (by omega : 1 < completionCount P)
  by_cases h1L : L₁ = L
  · exact ⟨L₂, fun h2L ↦ hne (h1L.trans h2L.symm), h₂⟩
  · exact ⟨L₁, h1L, h₁⟩

/-- Every defining set `P` of a Latin square `L` on a finite carrier `α` has at least
`(Fintype.card α) ^ 2 / 4` filled cells. -/
theorem sq_div_four_le_filledCellCount_of_isDefiningSet_card {α : Type*} [Fintype α]
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsDefiningSet P L) :
    (Fintype.card α) ^ 2 / 4 ≤ filledCellCount P := by
  by_contra hlt
  have hlt' : filledCellCount P < (Fintype.card α) ^ 2 / 4 := by omega
  have h1 := (isDefiningSet_iff_completionCount_eq_one.mp hP).2
  have h2 := two_le_completionCount_of_partialExtends_of_lt_card hP.2.1 hlt'
  omega

/-- Every defining set `P` of a Latin square `L` on `Fin n` has at least `n ^ 2 / 4` filled
cells. -/
theorem sq_div_four_le_filledCellCount_of_isDefiningSet {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} {L : LatinSquare (Fin n)} (hP : IsDefiningSet P L) :
    n ^ 2 / 4 ≤ filledCellCount P := by
  simpa using sq_div_four_le_filledCellCount_of_isDefiningSet_card hP

/-- Every Latin square `L` on a finite carrier `α` with decidable equality satisfies
`(Fintype.card α) ^ 2 / 4 ≤ L.scs`. -/
theorem sq_div_four_le_scs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    (Fintype.card α) ^ 2 / 4 ≤ L.scs := by
  obtain ⟨P, hP, hcnt⟩ := exists_isCriticalSet_filledCellCount_eq_scs L
  rw [← hcnt]
  exact sq_div_four_le_filledCellCount_of_isDefiningSet_card hP.isDefiningSet

/-- For every `n : ℕ`, the minimum critical-set size satisfies `n ^ 2 / 4 ≤ scsOrder n`. -/
theorem sq_div_four_le_scsOrder (n : ℕ) : n ^ 2 / 4 ≤ scsOrder n := by
  rw [le_scsOrder_iff]
  intro L
  simpa using sq_div_four_le_scs L

end SubThresholdParity

/-! ### Order-`3` threshold checks, criticality of `cornerSet n`, and exact `scsOrder` -/

section ExactSmallestCriticalSet

/-- At order `3`, `cornerSet 3` has exactly `2 = 3 ^ 2 / 4` filled cells. -/
theorem filledCellCount_cornerSet_three : filledCellCount (cornerSet 3) = 2 := by
  rw [filledCellCount_cornerSet]
  decide

/-- At order `3`, the unique completion count `1` of `cornerSet 3` is not even. -/
theorem not_even_completionCount_cornerSet_three : ¬ Even (completionCount (cornerSet 3)) := by
  rw [completionCount_cornerSet 3]
  exact Nat.not_even_one

/-- At order `3`, the post-removal lower bound on `cornerSet 3` row sizes equals `4`, matching the
`2 × 2` remaining table without forcing repetition. -/
theorem sum_emptyColsInRow_sub_cornerSet_three :
    ∑ r : Fin 3, ((emptyColsInRow (cornerSet 3) r).card - 3 / 2) = 4 := by
  decide

/-- For every `n : ℕ`, the corner partial Latin square `cornerSet n` is a critical set for
`cyclicSquare n`. -/
theorem isCriticalSet_cornerSet (n : ℕ) : IsCriticalSet (cornerSet n) (cyclicSquare n) := by
  rw [isCriticalSet_iff]
  refine ⟨isDefiningSet_cornerSet n, fun r c hrc ↦ ?_⟩
  have hlt : filledCellCount (eraseCell (cornerSet n) r c) < n ^ 2 / 4 := by
    have hadd := filledCellCount_eraseCell_add_one_of_isSome hrc
    rw [filledCellCount_cornerSet] at hadd
    omega
  exact exists_ne_partialExtends_of_lt ((partialExtends_cornerSet_cyclicSquare n).eraseCell r c) hlt

/-- For every `n : ℕ`, the smallest critical-set size of `cyclicSquare n` is `n ^ 2 / 4`. -/
theorem scs_cyclicSquare (n : ℕ) : (cyclicSquare n).scs = n ^ 2 / 4 := by
  refine le_antisymm ?_ ?_
  · exact (scs_le_filledCellCount_of_isCriticalSet (isCriticalSet_cornerSet n)).trans_eq
      (filledCellCount_cornerSet n)
  · simpa using sq_div_four_le_scs (cyclicSquare n)

/-- For every `n : ℕ`, the minimum critical-set size over order-`n` Latin squares is `n ^ 2 / 4`.
-/
theorem scsOrder_eq_sq_div_four (n : ℕ) : scsOrder n = n ^ 2 / 4 := by
  refine le_antisymm ?_ (sq_div_four_le_scsOrder n)
  exact (scsOrder_le_scs (cyclicSquare n)).trans_eq (scs_cyclicSquare n)

/-- For every `n : ℕ`, `scsOrder n = (cyclicSquare n).scs` and `(cyclicSquare n).scs = n ^ 2 / 4`.
-/
theorem scsOrder_eq_scs_cyclicSquare (n : ℕ) :
    scsOrder n = (cyclicSquare n).scs ∧ (cyclicSquare n).scs = n ^ 2 / 4 :=
  ⟨(scsOrder_eq_sq_div_four n).trans (scs_cyclicSquare n).symm, scs_cyclicSquare n⟩

end ExactSmallestCriticalSet

/-! ### Worked example and section verification corollaries -/

section WorkedExamples

private lemma matchingSum_pair {α R : Type*} [DecidableEq α] [CommSemiring R]
    (Y : α → α → R) {r₁ r₂ c₁ c₂ : α} (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂) :
    matchingSum Y {r₁, r₂} {c₁, c₂} = Y r₁ c₁ * Y r₂ c₂ + Y r₁ c₂ * Y r₂ c₁ := by
  classical
  let F : Finset α := {r₁, r₂}
  let G : Finset α := {c₁, c₂}
  have hr1 : r₁ ∈ F := Finset.mem_insert_self r₁ {r₂}
  have hr2 : r₂ ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
  have hc1 : c₁ ∈ G := Finset.mem_insert_self c₁ {c₂}
  have hc2 : c₂ ∈ G := Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  let σ₀ : ↥F ≃ ↥G :=
    { toFun := fun x ↦ if x.1 = r₁ then ⟨c₁, hc1⟩ else ⟨c₂, hc2⟩
      invFun := fun y ↦ if y.1 = c₁ then ⟨r₁, hr1⟩ else ⟨r₂, hr2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · simp
        · have hx2' : x = r₂ := Finset.mem_singleton.mp hx2
          simp [hx2', hr.symm, hc.symm]
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · simp
        · have hy2' : y = c₂ := Finset.mem_singleton.mp hy2
          simp [hy2', hc.symm, hr.symm] }
  let σ₁ : ↥F ≃ ↥G :=
    { toFun := fun x ↦ if x.1 = r₁ then ⟨c₂, hc2⟩ else ⟨c₁, hc1⟩
      invFun := fun y ↦ if y.1 = c₂ then ⟨r₁, hr1⟩ else ⟨r₂, hr2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · simp
        · have hx2' : x = r₂ := Finset.mem_singleton.mp hx2
          simp [hx2', hr.symm, hc]
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · simp [hc, hr.symm]
        · have hy2' : y = c₂ := Finset.mem_singleton.mp hy2
          simp [hy2'] }
  let e : Bool ≃ (↥F ≃ ↥G) :=
    { toFun := fun b ↦ if b then σ₁ else σ₀
      invFun := fun σ ↦ decide ((σ ⟨r₁, hr1⟩).1 = c₂)
      left_inv := fun b ↦ by cases b <;> simp [σ₀, σ₁, hc]
      right_inv := fun σ ↦ by
        have h1m : (σ ⟨r₁, hr1⟩).1 ∈ ({c₁, c₂} : Finset α) := (σ ⟨r₁, hr1⟩).2
        have h1 : (σ ⟨r₁, hr1⟩).1 = c₁ ∨ (σ ⟨r₁, hr1⟩).1 = c₂ :=
          (Finset.mem_insert.mp h1m).imp id Finset.mem_singleton.mp
        have h2m : (σ ⟨r₂, hr2⟩).1 ∈ ({c₁, c₂} : Finset α) := (σ ⟨r₂, hr2⟩).2
        have h2 : (σ ⟨r₂, hr2⟩).1 = c₁ ∨ (σ ⟨r₂, hr2⟩).1 = c₂ :=
          (Finset.mem_insert.mp h2m).imp id Finset.mem_singleton.mp
        have hne : (σ ⟨r₁, hr1⟩).1 ≠ (σ ⟨r₂, hr2⟩).1 := fun heq ↦
          hr (congrArg Subtype.val (σ.injective (Subtype.ext heq)))
        ext ⟨x, hx⟩
        rcases h1 with h1c | h1c
        · have h2c : (σ ⟨r₂, hr2⟩).1 = c₂ := h2.resolve_left fun h ↦ hne (h1c.trans h.symm)
          have hfalse : decide ((σ ⟨r₁, hr1⟩).1 = c₂) = false := by simp [h1c, hc]
          change ((if decide ((σ ⟨r₁, hr1⟩).1 = c₂) = true then σ₁ else σ₀) ⟨x, hx⟩).1 =
            (σ ⟨x, hx⟩).1
          rw [hfalse]
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · simp [σ₀, h1c]
          · have hx2' : x = r₂ := Finset.mem_singleton.mp hx2
            simp [σ₀, hx2', hr.symm, h2c]
        · have h2c : (σ ⟨r₂, hr2⟩).1 = c₁ := h2.resolve_right fun h ↦ hne (h1c.trans h.symm)
          have htrue : decide ((σ ⟨r₁, hr1⟩).1 = c₂) = true := by simp [h1c]
          change ((if decide ((σ ⟨r₁, hr1⟩).1 = c₂) = true then σ₁ else σ₀) ⟨x, hx⟩).1 =
            (σ ⟨x, hx⟩).1
          rw [htrue]
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · simp [σ₁, h1c]
          · have hx2' : x = r₂ := Finset.mem_singleton.mp hx2
            simp [σ₁, hx2', hr.symm, h2c] }
  let _ : Fintype (↥F ≃ ↥G) := Fintype.ofFinite (↥F ≃ ↥G)
  have hsum : matchingSum Y F G = ∑ σ : ↥F ≃ ↥G, ∏ c : ↥F, Y c.1 (σ c).1 :=
    matchingSum_def Y F G
  have huniv : (Finset.univ : Finset ↥F) = {⟨r₁, hr1⟩, ⟨r₂, hr2⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact (Finset.mem_insert.mp hx).imp id Finset.mem_singleton.mp
  have hrr : (⟨r₁, hr1⟩ : ↥F) ≠ ⟨r₂, hr2⟩ := fun h ↦ hr (congrArg Subtype.val h)
  rw [hsum, ← Fintype.sum_equiv e (fun b ↦ ∏ c : ↥F, Y c.1 (e b c).1)
    (fun σ ↦ ∏ c : ↥F, Y c.1 (σ c).1) fun _ ↦ rfl]
  rw [Fintype.sum_bool, huniv, Finset.prod_pair hrr, Finset.prod_pair hrr]
  simp [e, σ₀, σ₁, hr.symm, add_comm]

/-- The row-`0` expression of `exampleP3` equals `x_{1,1} x_{2,2} + x_{1,2} x_{2,1}`. -/
theorem matchingSum_tagTable_exampleP3_row_zero :
    matchingSum (tagTable 3) (emptyColsInRow exampleP3 0) (missingSymsInRow exampleP3 0) =
      tagTable 3 1 1 * tagTable 3 2 2 + tagTable 3 1 2 * tagTable 3 2 1 := by
  have hempty : emptyColsInRow exampleP3 0 = {1, 2} := by decide
  have hmiss : missingSymsInRow exampleP3 0 = {1, 2} := by decide
  rw [hempty, hmiss, matchingSum_pair (tagTable 3) (by decide) (by decide)]

/-- The coefficient of the target monomial `unsuppliedMonomial exampleP3` in the product of the
three `tagTable 3` row expressions of `exampleP3` equals `4`. -/
theorem coeff_unsuppliedMonomial_prod_exampleP3 :
    (∏ r : Fin 3,
        matchingSum (tagTable 3) (emptyColsInRow exampleP3 r) (missingSymsInRow exampleP3 r)).coeff
      (unsuppliedMonomial exampleP3) = 4 := by
  rw [coeff_unsuppliedMonomial_prod_matchingSum_tagTable isPartialLatinSquare_exampleP3,
    completionCount_exampleP3]

/-- In `TagParityAlg 3`, the square of the row-`0` expression of `exampleP3` vanishes. -/
theorem toTagParityAlg_exampleP3_row_zero_sq :
    (toTagParityAlg 3
      (matchingSum (tagTable 3) (emptyColsInRow exampleP3 0)
        (missingSymsInRow exampleP3 0))) ^ 2 = 0 := by
  rw [matchingSum_tagTable_exampleP3_row_zero]
  refine sq_eq_zero_of_parityConstantCoeff_eq_zero ?_
  simp [MvPolynomial.constantCoeff_X]

/-- The order-`3` filling `[[0, 1, 2], [1, 0, 2], [1, 2, 0]]`, whose rows are bijections extending
`exampleP3` while column `0` repeats `1` (and column `2` repeats `2`). -/
def nonLatinExampleP3 (r c : Fin 3) : Fin 3 :=
  match r.val, c.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 1 | 2, 1 => 2 | _, _ => 0

/-- Definitional unfolding of `nonLatinExampleP3`. -/
lemma nonLatinExampleP3_def :
    nonLatinExampleP3 = fun r c : Fin 3 ↦
      match r.val, c.val with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
      | 2, 0 => 1 | 2, 1 => 2 | _, _ => 0 := rfl

/-- Every row of `nonLatinExampleP3` is a bijection on `Fin 3`. -/
theorem row_bijective_nonLatinExampleP3 (r : Fin 3) :
    Function.Bijective (nonLatinExampleP3 r) := by
  rw [← Finite.injective_iff_bijective]
  revert r
  decide

/-- `nonLatinExampleP3` agrees with `exampleP3` on its filled cell `(0, 0)`. -/
theorem partialExtends_exampleP3_nonLatinExampleP3 :
    PartialExtends exampleP3 nonLatinExampleP3 := by
  rw [partialExtends_iff]
  decide

/-- `nonLatinExampleP3` is not a Latin square because column `0` repeats symbol `1`. -/
theorem not_isLatinSquare_nonLatinExampleP3 : ¬ IsLatinSquare nonLatinExampleP3 := by
  intro h
  have hcol : nonLatinExampleP3 1 0 = nonLatinExampleP3 2 0 := by decide
  exact (by decide : (1 : Fin 3) ≠ 2) ((h.2 0).injective hcol)

/-- The tag product over the empty cells of `exampleP3` for the non-Latin filling
`nonLatinExampleP3` vanishes in `TagParityAlg 3` due to the repeated tag `x_{0, 1}`. -/
theorem nonLatinExampleP3_tagProd_eq_zero :
    toTagParityAlg 3
      (∏ r : Fin 3, ∏ c : ↥(emptyColsInRow exampleP3 r),
        tagTable 3 c.1 (nonLatinExampleP3 r c.1)) = 0 := by
  have hc1 : (0 : Fin 3) ∈ emptyColsInRow exampleP3 1 := by decide
  have hc2 : (0 : Fin 3) ∈ emptyColsInRow exampleP3 2 := by decide
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Fin 3)),
    ← Finset.mul_prod_erase (Finset.univ.erase (1 : Fin 3)) _
      (by decide : (2 : Fin 3) ∈ Finset.univ.erase 1)]
  simp only [map_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hc1⟩ : ↥(emptyColsInRow exampleP3 1))),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hc2⟩ : ↥(emptyColsInRow exampleP3 2)))]
  have h10 : nonLatinExampleP3 1 0 = 1 := rfl
  have h20 : nonLatinExampleP3 2 0 = 1 := rfl
  rw [h10, h20, tagTable_apply, ← parityTag_def]
  set p := parityTag 3 0 1
  set rprod := ∏ x ∈ (Finset.univ.erase (1 : Fin 3)).erase 2,
    ∏ c : ↥(emptyColsInRow exampleP3 x), toTagParityAlg 3 (tagTable 3 c.1 (nonLatinExampleP3 x c.1))
  set b := ∏ x ∈ Finset.univ.erase (⟨0, hc1⟩ : ↥(emptyColsInRow exampleP3 1)),
    toTagParityAlg 3 (tagTable 3 x.1 (nonLatinExampleP3 1 x.1))
  set c := ∏ x ∈ Finset.univ.erase (⟨0, hc2⟩ : ↥(emptyColsInRow exampleP3 2)),
    toTagParityAlg 3 (tagTable 3 x.1 (nonLatinExampleP3 2 x.1))
  calc
    (p * b) * ((p * c) * rprod) = b * c * rprod * p ^ 2 := by ring
    _ = b * c * rprod * 0 := by rw [parityTag_sq]
    _ = 0 := mul_zero _

/-- For `exampleP3`, the post-removal lower bound sum is `5 > (3 - 3 / 2) ^ 2 = 4`. -/
theorem sum_emptyColsInRow_sub_exampleP3 :
    ∑ r : Fin 3, ((emptyColsInRow exampleP3 r).card - 3 / 2) = 5 := by
  decide

/-- For `exampleP4`, the post-removal lower bound sum is `5 > (4 - 4 / 2) ^ 2 = 4`. -/
theorem sum_emptyColsInRow_sub_exampleP4 :
    ∑ r : Fin 4, ((emptyColsInRow exampleP4 r).card - 4 / 2) = 5 := by
  decide

/-- For `exampleP5`, the post-removal lower bound sum is `10 > (5 - 5 / 2) ^ 2 = 9`. -/
theorem sum_emptyColsInRow_sub_exampleP5 :
    ∑ r : Fin 5, ((emptyColsInRow exampleP5 r).card - 5 / 2) = 10 := by
  decide

/-- For `exampleP6`, the post-removal lower bound sum is `10 > (6 - 6 / 2) ^ 2 = 9`. -/
theorem sum_emptyColsInRow_sub_exampleP6 :
    ∑ r : Fin 6, ((emptyColsInRow exampleP6 r).card - 6 / 2) = 10 := by
  decide

/-- For `exampleP7`, the post-removal lower bound sum is `17 > (7 - 7 / 2) ^ 2 = 16`. -/
theorem sum_emptyColsInRow_sub_exampleP7 :
    ∑ r : Fin 7, ((emptyColsInRow exampleP7 r).card - 7 / 2) = 17 := by
  decide

/-- For `exampleQ5`, the post-removal lower bound sum is `12 > (5 - 5 / 2) ^ 2 = 9`. -/
theorem sum_emptyColsInRow_sub_exampleQ5 :
    ∑ r : Fin 5, ((emptyColsInRow exampleQ5 r).card - 5 / 2) = 12 := by
  decide

/-- `exampleP3` has an even number of Latin square completions. -/
theorem even_completionCount_exampleP3 : Even (completionCount exampleP3) :=
  even_completionCount_of_filledCellCount_lt isPartialLatinSquare_exampleP3
    (by rw [filledCellCount_exampleP3]; decide)

/-- `exampleP4` has an even number of Latin square completions. -/
theorem even_completionCount_exampleP4 : Even (completionCount exampleP4) :=
  even_completionCount_of_filledCellCount_lt isPartialLatinSquare_exampleP4
    (by rw [filledCellCount_exampleP4]; decide)

/-- `exampleP5` has an even number of Latin square completions. -/
theorem even_completionCount_exampleP5 : Even (completionCount exampleP5) :=
  even_completionCount_of_filledCellCount_lt isPartialLatinSquare_exampleP5
    (by rw [filledCellCount_exampleP5]; decide)

/-- `exampleP6` has an even number of Latin square completions. -/
theorem even_completionCount_exampleP6 : Even (completionCount exampleP6) :=
  even_completionCount_of_filledCellCount_lt isPartialLatinSquare_exampleP6
    (by rw [filledCellCount_exampleP6]; decide)

/-- `exampleP7` has an even number of Latin square completions. -/
theorem even_completionCount_exampleP7 : Even (completionCount exampleP7) :=
  even_completionCount_of_filledCellCount_lt isPartialLatinSquare_exampleP7
    (by rw [filledCellCount_exampleP7]; decide)

/-- `exampleQ5` has an even number of Latin square completions. -/
theorem even_completionCount_exampleQ5 : Even (completionCount exampleQ5) :=
  even_completionCount_of_filledCellCount_lt isPartialLatinSquare_exampleQ5
    (by rw [filledCellCount_exampleQ5]; decide)

/-- `exampleP4` has at least two Latin square completions. -/
theorem two_le_completionCount_exampleP4 : 2 ≤ completionCount exampleP4 :=
  two_le_completionCount_of_partialExtends_of_lt partialExtends_exampleP4_cyclicSquare
    (by rw [filledCellCount_exampleP4]; decide)

/-- `exampleP5` has at least two Latin square completions. -/
theorem two_le_completionCount_exampleP5 : 2 ≤ completionCount exampleP5 :=
  two_le_completionCount_of_partialExtends_of_lt partialExtends_exampleP5_cyclicSquare
    (by rw [filledCellCount_exampleP5]; decide)

/-- `exampleP6` has at least two Latin square completions. -/
theorem two_le_completionCount_exampleP6 : 2 ≤ completionCount exampleP6 :=
  two_le_completionCount_of_partialExtends_of_lt partialExtends_exampleP6_cyclicSquare
    (by rw [filledCellCount_exampleP6]; decide)

/-- `exampleP7` has at least two Latin square completions. -/
theorem two_le_completionCount_exampleP7 : 2 ≤ completionCount exampleP7 :=
  two_le_completionCount_of_partialExtends_of_lt partialExtends_exampleP7_cyclicSquare
    (by rw [filledCellCount_exampleP7]; decide)

/-- `exampleQ5` has at least two Latin square completions. -/
theorem two_le_completionCount_exampleQ5 : 2 ≤ completionCount exampleQ5 :=
  two_le_completionCount_of_partialExtends_of_lt partialExtends_exampleQ5_cyclicSquare
    (by rw [filledCellCount_exampleQ5]; decide)

end WorkedExamples

end Papers.arxiv_2610_18199
