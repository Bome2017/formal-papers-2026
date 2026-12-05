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

public import PaperLib.Combinatorics.LatinSquare.CompletionGraph
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Matching Sums, Row Expressions, and Dummy Entries

This module formalizes the polynomial encoding of row-by-row completions of a partial Latin square
and the dummy-entry invariance of the target monomial coefficient from `arXiv:2610.18199v1`.

Given a table `Y : α → β → R` over a commutative semiring `R` and finite subsets `F : Finset α` and
`G : Finset β`, the matching sum `matchingSum Y F G` sums `∏ c : ↥F, Y c.1 (σ c).1` over all
bijections `σ : ↥F ≃ ↥G`. Specializing `Y` to the indeterminate tag table `tagTable n` in
`TagExpr n = MvPolynomial (Fin n × Fin n) ℕ` and taking `F = emptyColsInRow P r` and
`G = missingSymsInRow P r` for each row `r` of a partial Latin square `P`, the coefficient of the
unsupplied column-symbol monomial `unsuppliedMonomial P` in the product of row expressions equals
the number of completions `completionCount P`. Replacing `tagTable n` by `markedTagTable n` — which
adds a dummy `1` to the first `n / 2` diagonal entries — leaves that target coefficient unchanged
because choosing `1` at any empty cell strictly decreases the total degree below the support size
of `unsuppliedMonomial P`.

## Main declarations

- `Papers.arxiv_2610_18199.matchingSum`, `Papers.arxiv_2610_18199.matchingSum_empty`,
  `Papers.arxiv_2610_18199.matchingSum_eq_zero_of_card_ne`,
  `Papers.arxiv_2610_18199.map_matchingSum`, `Papers.arxiv_2610_18199.matchingSum_congr`,
  `Papers.arxiv_2610_18199.matchingSum_transpose`: matching sums over bijections `↥F ≃ ↥G` and
  their algebraic and symmetry properties.
- `Papers.arxiv_2610_18199.TagExpr`, `Papers.arxiv_2610_18199.tagTable`,
  `Papers.arxiv_2610_18199.markedTagTable`: multivariate polynomial ring in `n × n` column-symbol
  tags and its unmarked and dummy-marked tag tables.
- `Papers.arxiv_2610_18199.emptyColsInRow`, `Papers.arxiv_2610_18199.missingSymsInRow`,
  `Papers.arxiv_2610_18199.suppliedPairs`, `Papers.arxiv_2610_18199.unsuppliedMonomial`,
  `Papers.arxiv_2610_18199.targetTagProd`: row-wise empty columns and missing symbols,
  column-symbol supplied pairs, and the target unsupplied-tag monomial.
- `Papers.arxiv_2610_18199.coeff_unsuppliedMonomial_prod_matchingSum_tagTable`,
  `Papers.arxiv_2610_18199.coeff_unsuppliedMonomial_prod_matchingSum_markedTagTable`: exact equality
  between the target monomial coefficient of the product of row expressions (for both `tagTable n`
  and `markedTagTable n`) and `completionCount P`.

## Source correspondence

- Section 3 and Equation (1) (`qu2.tex`, lines 147–254): `Papers.arxiv_2610_18199.matchingSum`,
  `Papers.arxiv_2610_18199.matchingSum_empty`,
  `Papers.arxiv_2610_18199.matchingSum_eq_zero_of_card_ne`,
  `Papers.arxiv_2610_18199.map_matchingSum`, `Papers.arxiv_2610_18199.matchingSum_congr`,
  `Papers.arxiv_2610_18199.matchingSum_transpose`, `Papers.arxiv_2610_18199.TagExpr`,
  `Papers.arxiv_2610_18199.tagTable`, `Papers.arxiv_2610_18199.emptyColsInRow`,
  `Papers.arxiv_2610_18199.sum_card_emptyColsInRow`, `Papers.arxiv_2610_18199.missingSymsInRow`,
  `Papers.arxiv_2610_18199.card_missingSymsInRow_eq_card_emptyColsInRow`,
  `Papers.arxiv_2610_18199.suppliedPairs`,
  `Papers.arxiv_2610_18199.card_suppliedPairs_eq_filledCellCount`,
  `Papers.arxiv_2610_18199.unsuppliedMonomial`, `Papers.arxiv_2610_18199.sum_unsuppliedMonomial`,
  `Papers.arxiv_2610_18199.targetTagProd`, `Papers.arxiv_2610_18199.targetTagProd_eq_prod`,
  `Papers.arxiv_2610_18199.coeff_unsuppliedMonomial_prod_matchingSum_tagTable`.
- Section 5 (`qu2.tex`, lines 300–334): `Papers.arxiv_2610_18199.markedTagTable`,
  `Papers.arxiv_2610_18199.coeff_unsuppliedMonomial_prod_matchingSum_markedTagTable`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18199

open LatinSquare

/-! ### Matching sums over finite subsets -/

section MatchingSum

/-- The matching sum $M_Y(F, G) = \sum_{\sigma : F \simeq G} \prod_{c \in F} Y(c, \sigma(c))$ of
entries of a table `Y : α → β → R` over all bijections between finite subsets `F` and `G`. -/
noncomputable def matchingSum {α β R : Type*} [CommSemiring R]
    (Y : α → β → R) (F : Finset α) (G : Finset β) : R :=
  let _ : Fintype (↥F ≃ ↥G) := Fintype.ofFinite (↥F ≃ ↥G)
  ∑ σ : ↥F ≃ ↥G, ∏ c : ↥F, Y c.1 (σ c).1

/-- Definitional unfolding of `matchingSum`. -/
lemma matchingSum_def {α β R : Type*} [CommSemiring R]
    (Y : α → β → R) (F : Finset α) (G : Finset β) :
    matchingSum Y F G =
      let _ : Fintype (↥F ≃ ↥G) := Fintype.ofFinite (↥F ≃ ↥G)
      ∑ σ : ↥F ≃ ↥G, ∏ c : ↥F, Y c.1 (σ c).1 := rfl

private lemma matchingSum_eq_sum {α β R : Type*} [CommSemiring R]
    (Y : α → β → R) (F : Finset α) (G : Finset β) [Fintype (↥F ≃ ↥G)] :
    matchingSum Y F G = ∑ σ : ↥F ≃ ↥G, ∏ c : ↥F, Y c.1 (σ c).1 := by
  rw [matchingSum_def]
  congr!

/-- The matching sum of any table `Y` over two empty subsets equals `1`. -/
@[simp]
theorem matchingSum_empty {α β R : Type*} [CommSemiring R] (Y : α → β → R) :
    matchingSum Y ∅ ∅ = 1 := by
  classical
  rw [matchingSum_eq_sum]
  have huniq : Unique (↥(∅ : Finset α) ≃ ↥(∅ : Finset β)) :=
    { default := Equiv.equivOfIsEmpty _ _
      uniq := fun σ ↦ Equiv.ext fun x ↦ IsEmpty.elim inferInstance x }
  rw [Fintype.sum_unique]
  simp

/-- If `F` and `G` have unequal cardinalities, there is no bijection `↥F ≃ ↥G` and the matching
sum `matchingSum Y F G` vanishes. -/
theorem matchingSum_eq_zero_of_card_ne {α β R : Type*} [CommSemiring R] (Y : α → β → R)
    {F : Finset α} {G : Finset β} (h : F.card ≠ G.card) :
    matchingSum Y F G = 0 := by
  classical
  rw [matchingSum_eq_sum]
  have hempty : IsEmpty (↥F ≃ ↥G) := ⟨fun σ ↦ h (by simpa using Fintype.card_congr σ)⟩
  exact Fintype.sum_empty _

/-- Ring homomorphisms commute with `matchingSum`. -/
theorem map_matchingSum {α β R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (Y : α → β → R) (F : Finset α) (G : Finset β) :
    φ (matchingSum Y F G) = matchingSum (fun c s ↦ φ (Y c s)) F G := by
  classical
  rw [matchingSum_eq_sum, matchingSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_prod]

/-- `matchingSum Y F G` depends only on the entries `Y c s` for `c ∈ F` and `s ∈ G`. -/
theorem matchingSum_congr {α β R : Type*} [CommSemiring R] {Y₁ Y₂ : α → β → R}
    {F : Finset α} {G : Finset β} (h : ∀ c ∈ F, ∀ s ∈ G, Y₁ c s = Y₂ c s) :
    matchingSum Y₁ F G = matchingSum Y₂ F G := by
  classical
  rw [matchingSum_eq_sum, matchingSum_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
  exact h c.1 c.2 (σ c).1 (σ c).2

/-- Transposing the table `Y` and swapping `F` and `G` preserves `matchingSum`. -/
theorem matchingSum_transpose {α β R : Type*} [CommSemiring R] (Y : α → β → R)
    (F : Finset α) (G : Finset β) :
    matchingSum (fun s c ↦ Y c s) G F = matchingSum Y F G := by
  classical
  rw [matchingSum_eq_sum, matchingSum_eq_sum]
  let e : (↥G ≃ ↥F) ≃ (↥F ≃ ↥G) :=
    { toFun := Equiv.symm
      invFun := Equiv.symm
      left_inv := Equiv.symm_symm
      right_inv := Equiv.symm_symm }
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  exact Fintype.prod_equiv τ _ _ fun s ↦ by
    change Y (τ s).1 s.1 = Y (τ s).1 ((e τ) (τ s)).1
    simp [e]

end MatchingSum

/-! ### Tag expressions and tables -/

section TagTables

/-- Multivariate polynomial expressions with natural-number coefficients in the $n^2$ column-symbol
tags `(c, s) : Fin n × Fin n`. -/
abbrev TagExpr (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) ℕ

/-- The $n \times n$ indeterminate tag table $X_{c, s} = x_{c, s}$ in `TagExpr n`. -/
noncomputable def tagTable (n : ℕ) : Fin n → Fin n → TagExpr n :=
  fun c s ↦ MvPolynomial.X (c, s)

/-- Definitional unfolding of `tagTable`. -/
lemma tagTable_def (n : ℕ) :
    tagTable n = fun c s ↦ MvPolynomial.X (c, s) := rfl

@[simp, grind =]
lemma tagTable_apply (n : ℕ) (c s : Fin n) :
    tagTable n c s = MvPolynomial.X (c, s) := rfl

/-- The marked tag table obtained from `tagTable n` by adding a dummy `1` to the first `n / 2`
diagonal positions `(j, j)` with `j.val < n / 2`. -/
noncomputable def markedTagTable (n : ℕ) : Fin n → Fin n → TagExpr n :=
  fun c s ↦ if c = s ∧ c.val < n / 2 then 1 + MvPolynomial.X (c, s) else MvPolynomial.X (c, s)

/-- Definitional unfolding of `markedTagTable`. -/
lemma markedTagTable_def (n : ℕ) :
    markedTagTable n = fun c s ↦
      if c = s ∧ c.val < n / 2 then 1 + MvPolynomial.X (c, s) else MvPolynomial.X (c, s) := rfl

@[simp, grind =]
lemma markedTagTable_apply (n : ℕ) (c s : Fin n) :
    markedTagTable n c s =
      if c = s ∧ c.val < n / 2 then 1 + MvPolynomial.X (c, s) else MvPolynomial.X (c, s) := rfl

end TagTables

/-! ### Row empty columns, missing symbols, supplied pairs, and target monomial -/

section RowAndSuppliedSets

/-- The finset $F_r$ of empty columns (`P r c = none`) in row `r` of `P`. -/
def emptyColsInRow {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c ↦ P r c = none

/-- Definitional unfolding of `emptyColsInRow`. -/
lemma emptyColsInRow_def {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) (r : Fin n) :
    emptyColsInRow P r = Finset.univ.filter fun c ↦ P r c = none := rfl

@[simp, grind =]
lemma mem_emptyColsInRow_iff {n : ℕ} {P : Fin n → Fin n → Option (Fin n)} {r c : Fin n} :
    c ∈ emptyColsInRow P r ↔ P r c = none := by
  simp [emptyColsInRow_def]

/-- In each row `r`, the empty columns and filled columns partition `Fin n`, so their cardinalities
sum to `n`. -/
theorem card_emptyColsInRow_add_card_filledColsInRow {n : ℕ}
    (P : Fin n → Fin n → Option (Fin n)) (r : Fin n) :
    (emptyColsInRow P r).card + (filledColsInRow P r).card = n := by
  have hdisj : Disjoint (emptyColsInRow P r) (filledColsInRow P r) := by
    rw [Finset.disjoint_left]
    intro c he hf
    exact (mem_filledColsInRow_iff.mp hf) (mem_emptyColsInRow_iff.mp he)
  have hunion : emptyColsInRow P r ∪ filledColsInRow P r = Finset.univ := by
    ext c
    simp only [Finset.mem_union, mem_emptyColsInRow_iff, mem_filledColsInRow_iff, Finset.mem_univ,
      iff_true]
    exact em (P r c = none)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- The number of empty columns in row `r` is `n - (filledColsInRow P r).card`. -/
theorem card_emptyColsInRow {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) (r : Fin n) :
    (emptyColsInRow P r).card = n - (filledColsInRow P r).card := by
  have h := card_emptyColsInRow_add_card_filledColsInRow P r
  omega

/-- The total number of empty cells across all rows of `P` equals `n ^ 2 - filledCellCount P`. -/
theorem sum_card_emptyColsInRow {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) :
    ∑ r : Fin n, (emptyColsInRow P r).card = n ^ 2 - filledCellCount P := by
  have hsum_filled : ∑ r : Fin n, (filledColsInRow P r).card = filledCellCount P := by
    rw [filledCellCount_eq_sum_row]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg Finset.card ?_
    ext c
    simp [Option.isSome_iff_ne_none]
  have hsum_add :
      ∑ r : Fin n, (emptyColsInRow P r).card + ∑ r : Fin n, (filledColsInRow P r).card = n ^ 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [card_emptyColsInRow_add_card_filledColsInRow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
  rw [hsum_filled] at hsum_add
  omega

/-- The finset $G_r$ of symbols not yet appearing in row `r` of `P`. -/
def missingSymsInRow {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) (r : Fin n) : Finset (Fin n) :=
  Finset.univ \ usedSymsInRow P r

/-- Definitional unfolding of `missingSymsInRow`. -/
lemma missingSymsInRow_def {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) (r : Fin n) :
    missingSymsInRow P r = Finset.univ \ usedSymsInRow P r := rfl

@[simp, grind =]
lemma mem_missingSymsInRow_iff {n : ℕ} {P : Fin n → Fin n → Option (Fin n)} {r s : Fin n} :
    s ∈ missingSymsInRow P r ↔ s ∉ usedSymsInRow P r := by
  simp [missingSymsInRow_def]

/-- In a partial Latin square `P`, no symbol is repeated in row `r`, so the number of used symbols
in row `r` equals the number of filled columns in row `r`. -/
theorem card_usedSymsInRow_eq_card_filledColsInRow {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) (r : Fin n) :
    (usedSymsInRow P r).card = (filledColsInRow P r).card := by
  symm
  refine Finset.card_bij (fun c _ ↦ (P r c).getD r)
    (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨s, hs⟩ := mem_filledColsInRow_iff_exists.mp hc
    exact mem_usedSymsInRow_iff.mpr ⟨c, by simp [hs]⟩
  · obtain ⟨s₁, hs₁⟩ := mem_filledColsInRow_iff_exists.mp hc₁
    obtain ⟨s₂, hs₂⟩ := mem_filledColsInRow_iff_exists.mp hc₂
    simp only [hs₁, hs₂, Option.getD_some] at heq
    subst heq
    exact (isPartialLatinSquare_iff.mp hP).1 r c₁ c₂ s₁ hs₁ hs₂
  · obtain ⟨c, hc⟩ := mem_usedSymsInRow_iff.mp hs
    exact ⟨c, mem_filledColsInRow_iff.mpr (by simp [hc]), by simp [hc]⟩

/-- In a partial Latin square `P`, the number of missing symbols in row `r` equals the number of
empty columns in row `r`. -/
theorem card_missingSymsInRow_eq_card_emptyColsInRow {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) (r : Fin n) :
    (missingSymsInRow P r).card = (emptyColsInRow P r).card := by
  rw [missingSymsInRow_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_usedSymsInRow_eq_card_filledColsInRow hP r, card_emptyColsInRow]

/-- The finset of column-symbol pairs `(c, s)` already supplied by some filled cell in column `c`
of `P`. -/
def suppliedPairs {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.2 ∈ usedSymsInCol P p.1

/-- Definitional unfolding of `suppliedPairs`. -/
lemma suppliedPairs_def {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) :
    suppliedPairs P = Finset.univ.filter fun p ↦ p.2 ∈ usedSymsInCol P p.1 := rfl

@[simp, grind =]
lemma mem_suppliedPairs_iff {n : ℕ} {P : Fin n → Fin n → Option (Fin n)} {p : Fin n × Fin n} :
    p ∈ suppliedPairs P ↔ p.2 ∈ usedSymsInCol P p.1 := by
  simp [suppliedPairs_def]

/-- In a partial Latin square `P`, distinct filled cells supply distinct `(column, symbol)` pairs,
so `(suppliedPairs P).card = filledCellCount P`. -/
theorem card_suppliedPairs_eq_filledCellCount {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) :
    (suppliedPairs P).card = filledCellCount P := by
  symm
  rw [filledCellCount_def]
  refine Finset.card_bij (fun rc _ ↦ (rc.2, (P rc.1 rc.2).getD rc.1))
    (fun rc hrc ↦ ?_) (fun rc₁ h₁ rc₂ h₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (mem_filledCells_iff.mp hrc)
    exact mem_suppliedPairs_iff.mpr (mem_usedSymsInCol_iff.mpr ⟨rc.1, by simp [hs]⟩)
  · obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (mem_filledCells_iff.mp h₁)
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (mem_filledCells_iff.mp h₂)
    simp only [hs₁, hs₂, Option.getD_some, Prod.mk.injEq] at heq
    rcases heq with ⟨hc, hs⟩
    have hr : rc₁.1 = rc₂.1 :=
      (isPartialLatinSquare_iff.mp hP).2 rc₁.2 rc₁.1 rc₂.1 s₁ hs₁ (hc ▸ hs ▸ hs₂)
    exact Prod.ext hr hc
  · obtain ⟨r, hr⟩ := mem_usedSymsInCol_iff.mp (mem_suppliedPairs_iff.mp hp)
    exact ⟨(r, p.1), mem_filledCells_iff.mpr (by simp [hr]), by simp [hr]⟩

/-- The exponent vector of the target monomial $V$, assigning exponent `1` to every unsupplied
column-symbol pair and `0` to every supplied pair. -/
noncomputable def unsuppliedMonomial {n : ℕ}
    (P : Fin n → Fin n → Option (Fin n)) : (Fin n × Fin n) →₀ ℕ :=
  (Finset.univ \ suppliedPairs P).sum fun p ↦ Finsupp.single p 1

/-- Definitional unfolding of `unsuppliedMonomial`. -/
lemma unsuppliedMonomial_def {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) :
    unsuppliedMonomial P = (Finset.univ \ suppliedPairs P).sum fun p ↦ Finsupp.single p 1 := rfl

@[simp, grind =]
lemma unsuppliedMonomial_apply {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) (p : Fin n × Fin n) :
    unsuppliedMonomial P p = if p ∈ suppliedPairs P then 0 else 1 := by
  rw [unsuppliedMonomial_def, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  split_ifs with hp <;> simp [hp]

/-- Every variable exponent in `unsuppliedMonomial P` is at most `1`. -/
theorem unsuppliedMonomial_le_one {n : ℕ} (P : Fin n → Fin n → Option (Fin n))
    (p : Fin n × Fin n) :
    unsuppliedMonomial P p ≤ 1 := by
  rw [unsuppliedMonomial_apply]
  split_ifs <;> omega

/-- For a partial Latin square `P`, the total degree (sum of exponents) of `unsuppliedMonomial P`
equals `n ^ 2 - filledCellCount P`. -/
theorem sum_unsuppliedMonomial {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) :
    (unsuppliedMonomial P).sum (fun _ k ↦ k) = n ^ 2 - filledCellCount P := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hsum : ∑ p : Fin n × Fin n, unsuppliedMonomial P p =
      (Finset.univ \ suppliedPairs P).card := by
    simp_rw [unsuppliedMonomial_apply]
    have hfilt : (∑ p : Fin n × Fin n, if p ∈ suppliedPairs P then 0 else 1) =
        (Finset.univ.filter fun p ↦ p ∉ suppliedPairs P).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> rfl
    rw [hfilt]
    refine congrArg Finset.card ?_
    ext p
    simp
  rw [hsum, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq, card_suppliedPairs_eq_filledCellCount hP]

/-- The target tag product $V = \prod_{(c, s) \notin \mathrm{suppliedPairs}(P)} x_{c, s}$ as a
monic monomial in `TagExpr n`. -/
noncomputable def targetTagProd {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) : TagExpr n :=
  MvPolynomial.monomial (unsuppliedMonomial P) 1

/-- Definitional unfolding of `targetTagProd`. -/
lemma targetTagProd_def {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) :
    targetTagProd P = MvPolynomial.monomial (unsuppliedMonomial P) 1 := rfl

/-- `targetTagProd P` equals the product of the indeterminates `MvPolynomial.X p` over all
unsupplied pairs `p ∈ Finset.univ \ suppliedPairs P`. -/
theorem targetTagProd_eq_prod {n : ℕ} (P : Fin n → Fin n → Option (Fin n)) :
    targetTagProd P = ∏ p ∈ Finset.univ \ suppliedPairs P, MvPolynomial.X p := by
  rw [targetTagProd_def, unsuppliedMonomial_def]
  have hX : ∀ p : Fin n × Fin n,
      (MvPolynomial.X p : TagExpr n) = MvPolynomial.monomial (Finsupp.single p 1) 1 := fun p ↦ by
    rw [← pow_one (MvPolynomial.X p : TagExpr n), MvPolynomial.X_pow_eq_monomial]
  simp_rw [hX]
  induction (Finset.univ \ suppliedPairs P) using Finset.cons_induction with
  | empty => simp
  | cons p s hp ih =>
    rw [Finset.sum_cons, Finset.prod_cons, ← ih, MvPolynomial.monomial_mul_monomial, mul_one]

end RowAndSuppliedSets

/-! ### Row-choice bijection and target coefficient invariance -/

section TargetCoefficient

private noncomputable def rowChoiceMonomial {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r)) :
    (Fin n × Fin n) →₀ ℕ :=
  ∑ r : Fin n, ∑ c : ↥(emptyColsInRow P r), Finsupp.single (c.1, (σ r c).1) 1

private lemma prod_monomial_one {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (MvPolynomial.monomial (f i) 1 : MvPolynomial σ ℕ)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma prod_tagTable_eq_monomial {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r)) :
    (∏ r : Fin n, ∏ c : ↥(emptyColsInRow P r), tagTable n c.1 (σ r c).1) =
      MvPolynomial.monomial (rowChoiceMonomial σ) 1 := by
  unfold rowChoiceMonomial
  have hrow : ∀ r : Fin n,
      (∏ c : ↥(emptyColsInRow P r), tagTable n c.1 (σ r c).1) =
        MvPolynomial.monomial
          (∑ c : ↥(emptyColsInRow P r), Finsupp.single (c.1, (σ r c).1) 1) 1 := by
    intro r
    have hX : ∀ c : ↥(emptyColsInRow P r),
        tagTable n c.1 (σ r c).1 =
          MvPolynomial.monomial (Finsupp.single (c.1, (σ r c).1) 1) 1 := fun c ↦ by
      rw [tagTable_apply, ← pow_one (MvPolynomial.X _ : TagExpr n), MvPolynomial.X_pow_eq_monomial]
    simp_rw [hX]
    exact prod_monomial_one Finset.univ _
  simp_rw [hrow]
  exact prod_monomial_one Finset.univ _

private lemma rowChoiceMonomial_apply {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r)) (c s : Fin n) :
    rowChoiceMonomial σ (c, s) =
      (Finset.univ.filter fun r : Fin n ↦
        ∃ hc : c ∈ emptyColsInRow P r, (σ r ⟨c, hc⟩).1 = s).card := by
  unfold rowChoiceMonomial
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finsupp.finsetSum_apply]
  by_cases hc : c ∈ emptyColsInRow P r
  · rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp [hc, Finsupp.single_apply, eq_comm]
    · intro c' _ hc'
      have hne : c'.1 ≠ c := fun h ↦ hc' (Subtype.ext h)
      simp [hne]
    · intro habs
      exact (habs (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · simp [hc]
    · intro c' _
      have hne : c'.1 ≠ c := fun h ↦ hc (h ▸ c'.2)
      simp [hne]

private def tableOfRowChoices {n : ℕ} (P : Fin n → Fin n → Option (Fin n))
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r))
    (r c : Fin n) : Fin n :=
  match hp : P r c with
  | some s => s
  | none => (σ r ⟨c, mem_emptyColsInRow_iff.mpr hp⟩).1

private lemma tableOfRowChoices_of_some {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r))
    {r c s : Fin n} (h : P r c = some s) :
    tableOfRowChoices P σ r c = s := by
  unfold tableOfRowChoices
  split
  · next s' hs' => exact Option.some.inj (hs'.symm.trans h)
  · next hs' => exact absurd h (by simp [hs'])

private lemma tableOfRowChoices_of_none {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r))
    {r c : Fin n} (h : P r c = none) :
    tableOfRowChoices P σ r c = (σ r ⟨c, mem_emptyColsInRow_iff.mpr h⟩).1 := by
  unfold tableOfRowChoices
  split
  · next s' hs' => exact absurd hs' (by simp [h])
  · next => rfl

private lemma row_bijective_tableOfRowChoices {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (hP : IsPartialLatinSquare P)
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r)) (r : Fin n) :
    Function.Bijective (tableOfRowChoices P σ r) := by
  rw [← Finite.injective_iff_bijective]
  intro c₁ c₂ heq
  cases h₁ : P r c₁ with
  | some s₁ =>
    rw [tableOfRowChoices_of_some σ h₁] at heq
    cases h₂ : P r c₂ with
    | some s₂ =>
      rw [tableOfRowChoices_of_some σ h₂] at heq
      subst heq
      exact (isPartialLatinSquare_iff.mp hP).1 r c₁ c₂ s₁ h₁ h₂
    | none =>
      rw [tableOfRowChoices_of_none σ h₂] at heq
      have hmem := (σ r ⟨c₂, mem_emptyColsInRow_iff.mpr h₂⟩).2
      rw [mem_missingSymsInRow_iff, ← heq] at hmem
      exact (hmem (mem_usedSymsInRow_iff.mpr ⟨c₁, h₁⟩)).elim
  | none =>
    rw [tableOfRowChoices_of_none σ h₁] at heq
    cases h₂ : P r c₂ with
    | some s₂ =>
      rw [tableOfRowChoices_of_some σ h₂] at heq
      have hmem := (σ r ⟨c₁, mem_emptyColsInRow_iff.mpr h₁⟩).2
      rw [mem_missingSymsInRow_iff, heq] at hmem
      exact (hmem (mem_usedSymsInRow_iff.mpr ⟨c₂, h₂⟩)).elim
    | none =>
      rw [tableOfRowChoices_of_none σ h₂] at heq
      have hinj := (σ r).injective (Subtype.ext heq)
      exact congrArg Subtype.val hinj

private lemma rowChoiceMonomial_eq_unsuppliedMonomial_iff {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)}
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r)) :
    rowChoiceMonomial σ = unsuppliedMonomial P ↔
      ∀ c : Fin n, Function.Bijective (fun r ↦ tableOfRowChoices P σ r c) := by
  constructor
  · intro hmon c
    rw [← Finite.surjective_iff_bijective]
    intro s
    have hval := Finsupp.ext_iff.mp hmon (c, s)
    rw [rowChoiceMonomial_apply, unsuppliedMonomial_apply] at hval
    by_cases hs : s ∈ usedSymsInCol P c
    · obtain ⟨r, hr⟩ := mem_usedSymsInCol_iff.mp hs
      exact ⟨r, tableOfRowChoices_of_some σ hr⟩
    · have hnot : (c, s) ∉ suppliedPairs P := by simpa [mem_suppliedPairs_iff] using hs
      rw [ite_eq_right hnot] at hval
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hval
      have hmem : r ∈ Finset.univ.filter (fun r : Fin n ↦
          ∃ hc : c ∈ emptyColsInRow P r, (σ r ⟨c, hc⟩).1 = s) := by
        rw [hr]; exact Finset.mem_singleton_self r
      obtain ⟨_, hc, hσ⟩ := Finset.mem_filter.mp hmem
      exact ⟨r, (tableOfRowChoices_of_none σ (mem_emptyColsInRow_iff.mp hc)).trans hσ⟩
  · intro hcol
    ext ⟨c, s⟩
    rw [rowChoiceMonomial_apply, unsuppliedMonomial_apply]
    by_cases hs : s ∈ usedSymsInCol P c
    · have hmemP : (c, s) ∈ suppliedPairs P := mem_suppliedPairs_iff.mpr hs
      rw [ite_eq_left hmemP]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      rintro ⟨hc, hσ⟩
      obtain ⟨r₀, hr₀⟩ := mem_usedSymsInCol_iff.mp hs
      have h1 : tableOfRowChoices P σ r c = s :=
        (tableOfRowChoices_of_none σ (mem_emptyColsInRow_iff.mp hc)).trans hσ
      have h2 : tableOfRowChoices P σ r₀ c = s := tableOfRowChoices_of_some σ hr₀
      have hrr₀ : r = r₀ := (hcol c).injective (h1.trans h2.symm)
      subst hrr₀
      exact Option.some_ne_none s (hr₀.symm.trans (mem_emptyColsInRow_iff.mp hc))
    · have hnotP : (c, s) ∉ suppliedPairs P := by simpa [mem_suppliedPairs_iff] using hs
      rw [ite_eq_right hnotP]
      obtain ⟨r₀, hr₀⟩ := (hcol c).surjective s
      dsimp only at hr₀
      rw [Finset.card_eq_one]
      refine ⟨r₀, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, hσ⟩
        exact (hcol c).injective
          ((tableOfRowChoices_of_none σ (mem_emptyColsInRow_iff.mp hc)).trans (hσ.trans hr₀.symm))
      · intro hr_eq
        subst hr_eq
        cases hp : P r c with
        | some s' =>
          rw [tableOfRowChoices_of_some σ hp] at hr₀
          subst hr₀
          exact (hs (mem_usedSymsInCol_iff.mpr ⟨r, hp⟩)).elim
        | none =>
          rw [tableOfRowChoices_of_none σ hp] at hr₀
          exact ⟨mem_emptyColsInRow_iff.mpr hp, hr₀⟩

private noncomputable def rowChoicesOfCompletion {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (L : LatinSquare (Fin n)) (hExt : PartialExtends P L) (r : Fin n) :
    ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r) :=
  Equiv.ofBijective
    (fun c ↦ ⟨L r c.1, by
      rw [mem_missingSymsInRow_iff, mem_usedSymsInRow_iff]
      rintro ⟨c', hc'⟩
      have heq : L r c' = L r c.1 := (partialExtends_iff.mp hExt) r c' _ hc'
      have hcc' : c' = c.1 := L.row_injective r heq
      subst hcc'
      exact Option.some_ne_none _ (hc'.symm.trans (mem_emptyColsInRow_iff.mp c.2))⟩)
    ⟨fun c₁ c₂ h ↦ Subtype.ext (L.row_injective r (congrArg Subtype.val h)),
      fun s ↦ by
        obtain ⟨c, hc⟩ := L.row_surjective r s.1
        have hnone : P r c = none := by
          cases hp : P r c with
          | none => rfl
          | some s' =>
            have hs' : L r c = s' := (partialExtends_iff.mp hExt) r c s' hp
            have hss' : s.1 = s' := hc.symm.trans hs'
            subst hss'
            exact ((mem_missingSymsInRow_iff.mp s.2)
              (mem_usedSymsInRow_iff.mpr ⟨c, hp⟩)).elim
        exact ⟨⟨c, mem_emptyColsInRow_iff.mpr hnone⟩, Subtype.ext hc⟩⟩

@[simp]
private lemma rowChoicesOfCompletion_apply_coe {n : ℕ} {P : Fin n → Fin n → Option (Fin n)}
    (L : LatinSquare (Fin n)) (hExt : PartialExtends P L) (r : Fin n)
    (c : ↥(emptyColsInRow P r)) :
    (rowChoicesOfCompletion L hExt r c).1 = L r c.1 := rfl

private noncomputable def validRowChoicesEquivCompletions {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) :
    {σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r) //
        rowChoiceMonomial σ = unsuppliedMonomial P} ≃
      {L : LatinSquare (Fin n) // PartialExtends P L} where
  toFun := fun ⟨σ, hσ⟩ ↦
    ⟨⟨tableOfRowChoices P σ,
        row_bijective_tableOfRowChoices hP σ,
        (rowChoiceMonomial_eq_unsuppliedMonomial_iff σ).mp hσ⟩,
      partialExtends_iff.mpr fun _ _ _ h ↦ tableOfRowChoices_of_some σ h⟩
  invFun := fun ⟨L, hExt⟩ ↦
    ⟨rowChoicesOfCompletion L hExt, by
      have htbl : tableOfRowChoices P (rowChoicesOfCompletion L hExt) = L := by
        ext r c
        cases hp : P r c with
        | some s =>
          rw [tableOfRowChoices_of_some _ hp, (partialExtends_iff.mp hExt) r c s hp]
        | none =>
          rw [tableOfRowChoices_of_none _ hp, rowChoicesOfCompletion_apply_coe]
      exact (rowChoiceMonomial_eq_unsuppliedMonomial_iff _).mpr fun c ↦ by
        rw [htbl]
        exact L.col_bijective c⟩
  left_inv := fun ⟨σ, _⟩ ↦ by
    refine Subtype.ext (funext fun r ↦ Equiv.ext fun c ↦ Subtype.ext ?_)
    rw [rowChoicesOfCompletion_apply_coe]
    exact tableOfRowChoices_of_none σ (mem_emptyColsInRow_iff.mp c.2)
  right_inv := fun ⟨L, hExt⟩ ↦ by
    refine Subtype.ext (LatinSquare.ext fun r c ↦ ?_)
    change tableOfRowChoices P (rowChoicesOfCompletion L hExt) r c = L r c
    cases hp : P r c with
    | some s =>
      rw [tableOfRowChoices_of_some _ hp, (partialExtends_iff.mp hExt) r c s hp]
    | none =>
      rw [tableOfRowChoices_of_none _ hp, rowChoicesOfCompletion_apply_coe]

/-- In the ordinary multivariate polynomial expansion of the product of row expressions formed from
`tagTable n`, the coefficient of `unsuppliedMonomial P` equals `completionCount P`. -/
theorem coeff_unsuppliedMonomial_prod_matchingSum_tagTable {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) :
    (∏ r : Fin n, matchingSum (tagTable n) (emptyColsInRow P r) (missingSymsInRow P r)).coeff
      (unsuppliedMonomial P) = completionCount P := by
  classical
  simp_rw [matchingSum_eq_sum]
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [prod_tagTable_eq_monomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Nat.cast_id, completionCount_def,
    ← Nat.card_congr (validRowChoicesEquivCompletions hP)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma prod_markedTagTable_eq_prod_tagTable_add_lower {n : ℕ}
    {α : Type*} (s : Finset α) (f g : α → Fin n) :
    ∃ R : TagExpr n,
      (∏ a ∈ s, markedTagTable n (f a) (g a)) =
        (∏ a ∈ s, tagTable n (f a) (g a)) + R ∧
      (R = 0 ∨ R.totalDegree < s.card) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨0, by simp, Or.inl rfl⟩
  | cons a s ha ih =>
    obtain ⟨R, hprod, hdegR⟩ := ih
    rw [Finset.prod_cons, Finset.prod_cons, hprod]
    by_cases hmark : f a = g a ∧ (f a).val < n / 2
    · have hm : markedTagTable n (f a) (g a) = 1 + tagTable n (f a) (g a) := by
        rw [markedTagTable_apply, tagTable_apply, ite_eq_left hmark]
      let P_tag : TagExpr n := ∏ b ∈ s, tagTable n (f b) (g b)
      refine ⟨P_tag + R + tagTable n (f a) (g a) * R, ?_, Or.inr ?_⟩
      · change markedTagTable n (f a) (g a) * (P_tag + R) =
            tagTable n (f a) (g a) * P_tag + (P_tag + R + tagTable n (f a) (g a) * R)
        rw [hm]
        ring
      · have hdegP : P_tag.totalDegree ≤ s.card := by
          refine (MvPolynomial.totalDegree_finsetProd s _).trans ?_
          have h1 : ∀ b ∈ s, (tagTable n (f b) (g b)).totalDegree ≤ 1 := fun b _ ↦ by
            simp [tagTable_apply, MvPolynomial.totalDegree_X]
          exact (Finset.sum_le_sum h1).trans (by simp)
        have hdegX : (tagTable n (f a) (g a)).totalDegree ≤ 1 := by
          simp [tagTable_apply, MvPolynomial.totalDegree_X]
        have h1 : P_tag.totalDegree < (Finset.cons a s ha).card := by
          rw [Finset.card_cons]; omega
        rcases hdegR with rfl | hlt
        · simpa using h1
        · have h2 : R.totalDegree < (Finset.cons a s ha).card := by
            rw [Finset.card_cons]; omega
          have h3 : (tagTable n (f a) (g a) * R).totalDegree < (Finset.cons a s ha).card := by
            have := MvPolynomial.totalDegree_mul (tagTable n (f a) (g a)) R
            rw [Finset.card_cons]
            omega
          exact ((MvPolynomial.totalDegree_add _ _).trans
            (max_le_max (MvPolynomial.totalDegree_add _ _) le_rfl)).trans_lt
            (max_lt (max_lt h1 h2) h3)
    · have hm : markedTagTable n (f a) (g a) = tagTable n (f a) (g a) := by
        rw [markedTagTable_apply, tagTable_apply, ite_eq_right hmark]
      refine ⟨tagTable n (f a) (g a) * R, ?_, ?_⟩
      · rw [hm, mul_add]
      · rcases hdegR with rfl | hlt
        · exact Or.inl (mul_zero _)
        · right
          have hdegX : (tagTable n (f a) (g a)).totalDegree ≤ 1 := by
            simp [tagTable_apply, MvPolynomial.totalDegree_X]
          have := MvPolynomial.totalDegree_mul (tagTable n (f a) (g a)) R
          rw [Finset.card_cons]
          omega

private lemma prod_row_markedTagTable_eq_tagTable_add_lower {n : ℕ}
    (P : Fin n → Fin n → Option (Fin n))
    (σ : ∀ r : Fin n, ↥(emptyColsInRow P r) ≃ ↥(missingSymsInRow P r)) :
    ∃ R : TagExpr n,
      (∏ r : Fin n, ∏ c : ↥(emptyColsInRow P r), markedTagTable n c.1 (σ r c).1) =
        (∏ r : Fin n, ∏ c : ↥(emptyColsInRow P r), tagTable n c.1 (σ r c).1) + R ∧
      (R = 0 ∨ R.totalDegree < n ^ 2 - filledCellCount P) := by
  let S : Finset (Σ r : Fin n, ↥(emptyColsInRow P r)) := Finset.univ
  have hcardS : S.card = n ^ 2 - filledCellCount P := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simp_rw [Fintype.card_coe]
    exact sum_card_emptyColsInRow P
  obtain ⟨R, hR, hdeg⟩ := prod_markedTagTable_eq_prod_tagTable_add_lower S
    (fun x ↦ x.2.1) (fun x ↦ (σ x.1 x.2).1)
  have hM : (∏ x ∈ S, markedTagTable n x.2.1 (σ x.1 x.2).1) =
      ∏ r : Fin n, ∏ c : ↥(emptyColsInRow P r), markedTagTable n c.1 (σ r c).1 := by
    simpa [S] using (Fintype.prod_sigma (f := fun x : Σ r, ↥(emptyColsInRow P r) ↦
      markedTagTable n x.2.1 (σ x.1 x.2).1))
  have hT : (∏ x ∈ S, tagTable n x.2.1 (σ x.1 x.2).1) =
      ∏ r : Fin n, ∏ c : ↥(emptyColsInRow P r), tagTable n c.1 (σ r c).1 := by
    simpa [S] using (Fintype.prod_sigma (f := fun x : Σ r, ↥(emptyColsInRow P r) ↦
      tagTable n x.2.1 (σ x.1 x.2).1))
  rw [hM, hT] at hR
  rw [hcardS] at hdeg
  exact ⟨R, hR, hdeg⟩

/-- Replacing `tagTable n` by `markedTagTable n` (adding dummy `1`s on the first `n / 2` diagonal
entries) leaves the coefficient of `unsuppliedMonomial P` in the product of row expressions equal
to `completionCount P`. -/
theorem coeff_unsuppliedMonomial_prod_matchingSum_markedTagTable {n : ℕ}
    {P : Fin n → Fin n → Option (Fin n)} (hP : IsPartialLatinSquare P) :
    (∏ r : Fin n, matchingSum (markedTagTable n) (emptyColsInRow P r) (missingSymsInRow P r)).coeff
      (unsuppliedMonomial P) = completionCount P := by
  classical
  rw [← coeff_unsuppliedMonomial_prod_matchingSum_tagTable hP]
  simp_rw [matchingSum_eq_sum]
  rw [Fintype.prod_sum, Fintype.prod_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  obtain ⟨R, hR, hdeg⟩ := prod_row_markedTagTable_eq_tagTable_add_lower P σ
  rw [hR, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hR0 : R.coeff (unsuppliedMonomial P) = 0 := by
    rcases hdeg with rfl | hlt
    · simp
    · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have hsum : ∑ i ∈ (unsuppliedMonomial P).support, unsuppliedMonomial P i =
          n ^ 2 - filledCellCount P := by
        simpa [Finsupp.sum] using sum_unsuppliedMonomial hP
      omega
  rw [hR0, add_zero]

end TargetCoefficient

end Papers.arxiv_2610_18199
