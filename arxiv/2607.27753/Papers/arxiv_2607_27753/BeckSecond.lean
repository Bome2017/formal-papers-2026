module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine and Roberto Tauraso,
"Franklin's identity for n-color partitions and companion Beck-type identities",
arXiv:2607.27753 (v1), https://arxiv.org/abs/2607.27753. Original paper copyright (c) 2026
Cristina Ballantine and Roberto Tauraso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2607_27753/README.md.
-/

public import Papers.arxiv_2607_27753.BeckSecondZero

/-!
# Second $n$-Color Beck-Type Identity (Combinatorial Proof)

Combinatorial proof of the second $n$-color Beck-type identity (Section 4) of Cristina Ballantine
and Roberto Tauraso, *Franklin's identity for $n$-color partitions and companion Beck-type
identities* (`arXiv:2607.27753v1`): for all $r \ge 2$ and $m, j \ge 0$,
$$T_{j+1,r}(m) - T_{j,r}(m) =
  \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{\ell}(\lambda) -
  \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bar{\ell}(\lambda),$$
established under standard Lean axioms by extending the $j = 0$ identity
(`Papers.arxiv_2607_27753.second_beck_identity_zero`) via $\bar{g}(\lambda)$ and the
$\mathcal{B}_{j,r}(s)$-augmented fiber families $\mathcal{D}^{\hat{\beta}}_{j,r}(m)$ and
$\mathcal{D}^{\beta^*}_{j+1,r}(m)$.

## Main declarations

- **General $j \ge 0$ statistics, fiber sets, and double-counting identities**
  (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.ColoredPartition.numNonMultipleRepeatedParts`: number
    $\bar{g}(\Lambda)$ of distinct parts occurring with multiplicity $\ge r$ and not divisible
    by $r$.
  - `Papers.arxiv_2607_27753.ColoredPartition.numDistinctParts_add_numNonMultipleRepeatedParts`:
    inclusion-exclusion identity
    $\bar{\ell}(\Lambda) + \bar{g}(\Lambda) =
    \bar{\ell}(\Lambda^{<r}) + \bar{\ell}(\Lambda^r)$.
  - `Papers.arxiv_2607_27753.sub_numDistinctParts_nColorFranklinEquiv_symm`,
    `Papers.arxiv_2607_27753.sum_numDistinctParts_repeated_sub_divisible_eq`.
  - `Papers.arxiv_2607_27753.repeatedAugmentedSameSet`,
    `Papers.arxiv_2607_27753.repeatedAugmentedNextSet`,
    `Papers.arxiv_2607_27753.card_repeatedAugmentedSameSet_add_repeatedAugmentedNextSet`,
    `Papers.arxiv_2607_27753.sum_card_repeatedAugmentedSameSet_eq`,
    `Papers.arxiv_2607_27753.sum_card_repeatedAugmentedNextSet_eq`,
    `Papers.arxiv_2607_27753.sum_nColorMidMultiplicityTotal_one_eq`,
    `Papers.arxiv_2607_27753.sum_numNonMultipleRepeatedParts_eq`.
- **Main theorem and benchmarks** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.second_beck_identity`,
    `Papers.arxiv_2607_27753.second_beck_benchmark_evaluations`.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 4, Theorem 4.1 and Equation (10) (lines 294--300):
  `Papers.arxiv_2607_27753.second_beck_identity`,
  `Papers.arxiv_2607_27753.second_beck_benchmark_evaluations`.
- Section 4, Combinatorial proof, general $j \ge 1$ (lines 422--465):
  `Papers.arxiv_2607_27753.ColoredPartition.numNonMultipleRepeatedParts`,
  `Papers.arxiv_2607_27753.ColoredPartition.numDistinctParts_add_numNonMultipleRepeatedParts`,
  `Papers.arxiv_2607_27753.sub_numDistinctParts_nColorFranklinEquiv_symm`,
  `Papers.arxiv_2607_27753.sum_numDistinctParts_repeated_sub_divisible_eq` (Equation (14)),
  `Papers.arxiv_2607_27753.repeatedAugmentedSameSet`,
  `Papers.arxiv_2607_27753.repeatedAugmentedNextSet`,
  `Papers.arxiv_2607_27753.card_repeatedAugmentedSameSet_add_repeatedAugmentedNextSet`,
  `Papers.arxiv_2607_27753.sum_card_repeatedAugmentedSameSet_eq`,
  `Papers.arxiv_2607_27753.sum_card_repeatedAugmentedNextSet_eq`,
  `Papers.arxiv_2607_27753.sum_nColorMidMultiplicityTotal_one_eq` (Equation (15)),
  `Papers.arxiv_2607_27753.sum_numNonMultipleRepeatedParts_eq` (Equation (16)).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

/-! ### General $j \ge 0$: $\bar{g}(\lambda)$ and $\mathcal{B}_{j,r}(s)$-fiber reduction -/

namespace ColoredPartition

open Combinatorics.ColoredPartition

/-- The number $\bar{g}(\Lambda)$ of distinct colored parts of `Λ` occurring with multiplicity at
least `r` and not divisible by `r`. -/
def numNonMultipleRepeatedParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) : ℕ :=
  (Λ.parts.toFinset.filter fun p ↦ r ≤ Λ.parts.count p ∧ ¬ r ∣ Λ.parts.count p).card

/-- Definitional unfolding of `numNonMultipleRepeatedParts`. -/
theorem numNonMultipleRepeatedParts_def (r : ℕ) {α : ℕ → ℕ} {m : ℕ}
    (Λ : ColoredPartition α m) :
    numNonMultipleRepeatedParts r Λ =
      (Λ.parts.toFinset.filter fun p ↦ r ≤ Λ.parts.count p ∧ ¬ r ∣ Λ.parts.count p).card := by rfl

@[simp] theorem numNonMultipleRepeatedParts_empty (r : ℕ) (α : ℕ → ℕ) :
    numNonMultipleRepeatedParts r (empty α) = 0 := by
  simp [numNonMultipleRepeatedParts_def]

@[simp] theorem numNonMultipleRepeatedParts_cast (r : ℕ) {α : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Λ : ColoredPartition α m₁) :
    numNonMultipleRepeatedParts r (Λ.cast h) = numNonMultipleRepeatedParts r Λ := by rfl

/-- `numNonMultipleRepeatedParts r Λ` is at most `numDistinctParts Λ`. -/
theorem numNonMultipleRepeatedParts_le_numDistinctParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ}
    (Λ : ColoredPartition α m) :
    numNonMultipleRepeatedParts r Λ ≤ numDistinctParts Λ :=
  Finset.card_filter_le _ _

/-- Inclusion-exclusion identity
$\bar{\ell}(\Lambda) + \bar{g}(\Lambda) = \bar{\ell}(\Lambda^{<r}) + \bar{\ell}(\Lambda^r)$
for `1 ≤ r`. -/
theorem numDistinctParts_add_numNonMultipleRepeatedParts {r : ℕ} (hr : 1 ≤ r) {m : ℕ}
    (Λ : ColoredPartition id m) :
    numDistinctParts Λ + numNonMultipleRepeatedParts r Λ =
      (ltRepeatedMultiset r Λ).toFinset.card + (repeatedMultipleMultiset r Λ).toFinset.card := by
  let A := (ltRepeatedMultiset r Λ).toFinset
  let B := (repeatedMultipleMultiset r Λ).toFinset
  have hunion : A ∪ B = Λ.parts.toFinset := by
    rw [← Multiset.toFinset_add, ltRepeatedMultiset_add_repeatedMultipleMultiset]
  have hinter : A ∩ B =
      Λ.parts.toFinset.filter fun p ↦ r ≤ Λ.parts.count p ∧ ¬ r ∣ Λ.parts.count p := by
    ext p; simp only [A, B, Finset.mem_inter, Finset.mem_filter, Multiset.mem_toFinset,
      mem_ltRepeatedMultiset, mem_repeatedMultipleMultiset, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun ⟨hm, _, hge⟩ ↦ ⟨Multiset.count_pos.mp (by omega), hge, by omega⟩,
      fun ⟨_, hge, hm⟩ ↦ ⟨by omega, hr, hge⟩⟩
  rw [numDistinctParts_def, numNonMultipleRepeatedParts_def, ← hinter, ← hunion]
  exact Finset.card_union_add_card_inter A B

end ColoredPartition

private lemma toFinset_repeatedMultipleMultiset {r m : ℕ} (hr : 1 ≤ r)
    (Λ : ColoredPartition id m) :
    (repeatedMultipleMultiset r Λ).toFinset =
      Λ.parts.toFinset.filter fun p ↦ r ≤ Λ.parts.count p := by
  ext p; simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_repeatedMultipleMultiset]
  exact ⟨fun ⟨_, hge⟩ ↦ ⟨Multiset.count_pos.mp (by omega), hge⟩, fun ⟨_, hge⟩ ↦ ⟨hr, hge⟩⟩

private lemma card_toFinset_repeatedMultipleMultiset {j r m : ℕ} (hr : 1 ≤ r)
    {Λ : ColoredPartition id m} (hΛ : Λ ∈ nColorRepeatedSet j r m) :
    (repeatedMultipleMultiset r Λ).toFinset.card = j := by
  rw [toFinset_repeatedMultipleMultiset hr, ← numRepeatedParts_def]
  exact mem_nColorRepeatedSet.mp hΛ

/-- Pointwise distinct-part difference under $\varphi_j^{-1}$ (`2 ≤ r`):
$\bar{\ell}(\mu) - \bar{\ell}(\varphi_j^{-1}(\mu)) =
\bar{\ell}(\mu^{<r}) - \bar{\ell}(\varphi_0^{-1}(\mu^{<r})) - \bar{g}(\mu)$. -/
theorem sub_numDistinctParts_nColorFranklinEquiv_symm {r : ℕ} (hr : 2 ≤ r) {j m : ℕ}
    (μ : nColorRepeatedSet j r m) :
    (numDistinctParts μ.1 : ℤ) -
      (numDistinctParts ((nColorFranklinEquiv hr j m).symm μ).1 : ℤ) =
      ((numDistinctParts (nColorRepeatedSplitEquiv (by omega) j m μ).2.2.1 : ℤ) -
        (numDistinctParts ((nColorFranklinZeroEquiv hr
          (m - (nColorRepeatedSplitEquiv (by omega) j m μ).1.val)).symm
            (nColorRepeatedSplitEquiv (by omega) j m μ).2.2).1 : ℤ)) -
        (numNonMultipleRepeatedParts r μ.1 : ℤ) := by
  have h1 := congrArg (Nat.cast (R := ℤ))
    (numDistinctParts_add_numNonMultipleRepeatedParts (by omega : 1 ≤ r) μ.1)
  have h2 := congrArg (Nat.cast (R := ℤ)) (numDistinctParts_nColorFranklinEquiv_symm hr μ)
  have hlt : numDistinctParts (nColorRepeatedSplitEquiv (by omega) j m μ).2.2.1 =
      (ltRepeatedMultiset r μ.1).toFinset.card := by
    rw [numDistinctParts_def, nColorRepeatedSplitEquiv_apply_snd_parts]
  have hrep : numDistinctParts (nColorRepeatedSplitEquiv (by omega) j m μ).2.1.1 =
      (repeatedMultipleMultiset r μ.1).toFinset.card := by
    rw [numDistinctParts_def, nColorRepeatedSplitEquiv_apply_fst_parts]
  rw [← hlt, ← hrep] at h1; push_cast at h1 h2; linarith

/-- Fiberwise distinct-part difference expansion for `2 ≤ r` and `m, j ≥ 0`:
$$\sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{\ell}(\lambda)
  - \sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bar{\ell}(\lambda)
  = \sum_{s=0}^m \sum_{\beta \in \mathcal{B}_{j,r}(s)} T_{1,r}(m - s)
  - \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{g}(\lambda).$$ -/
theorem sum_numDistinctParts_repeated_sub_divisible_eq {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
      ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) =
      (∑ s ∈ Finset.range (m + 1), ∑ _β ∈ pureRepeatedMultipleSet j r s,
        (nColorMidMultiplicityTotal 1 r (m - s) : ℤ)) -
        ∑ Λ ∈ nColorRepeatedSet j r m, (numNonMultipleRepeatedParts r Λ : ℤ) := by
  rw [← Finset.sum_coe_sort (nColorRepeatedSet j r m) (fun Λ ↦ (numDistinctParts Λ : ℤ)),
    ← Finset.sum_coe_sort (nColorDivisibleSet j r m),
    ← Equiv.sum_comp (nColorFranklinEquiv hr j m).symm (fun Λ ↦ (numDistinctParts Λ.1 : ℤ)),
    ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun μ _ ↦ sub_numDistinctParts_nColorFranklinEquiv_symm hr μ,
    Finset.sum_sub_distrib,
    Finset.sum_coe_sort (nColorRepeatedSet j r m)
      (fun Λ ↦ (numNonMultipleRepeatedParts r Λ : ℤ))]
  congr 1
  have h3 :
      (∑ μ : nColorRepeatedSet j r m,
        ((numDistinctParts (nColorRepeatedSplitEquiv (by omega) j m μ).2.2.1 : ℤ) -
          (numDistinctParts ((nColorFranklinZeroEquiv hr
            (m - (nColorRepeatedSplitEquiv (by omega) j m μ).1.val)).symm
              (nColorRepeatedSplitEquiv (by omega) j m μ).2.2).1 : ℤ))) =
      ∑ x : Σ s : Fin (m + 1),
        pureRepeatedMultipleSet j r s.val × nColorRepeatedSet 0 r (m - s.val),
        ((numDistinctParts x.2.2.1 : ℤ) -
          (numDistinctParts ((nColorFranklinZeroEquiv hr (m - x.1.val)).symm x.2.2).1 : ℤ)) := by
    rw [← Equiv.sum_comp (nColorRepeatedSplitEquiv (by omega : 1 ≤ r) j m)]
  rw [h3, Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun s ↦
    ∑ p : pureRepeatedMultipleSet j r s × nColorRepeatedSet 0 r (m - s),
      ((numDistinctParts p.2.1 : ℤ) -
        (numDistinctParts ((nColorFranklinZeroEquiv hr (m - s)).symm p.2).1 : ℤ))) (m + 1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_coe_sort (pureRepeatedMultipleSet j r s) (fun _ ↦
    ∑ α : nColorRepeatedSet 0 r (m - s),
      ((numDistinctParts α.1 : ℤ) -
        (numDistinctParts ((nColorFranklinZeroEquiv hr (m - s)).symm α).1 : ℤ)))]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_sub_distrib,
    Equiv.sum_comp (nColorFranklinZeroEquiv hr (m - s)).symm (fun Λ ↦ (numDistinctParts Λ.1 : ℤ)),
    Finset.sum_coe_sort (nColorRepeatedSet 0 r (m - s)) (fun α ↦ (numDistinctParts α : ℤ)),
    Finset.sum_coe_sort (nColorDivisibleSet 0 r (m - s)) (fun Λ ↦ (numDistinctParts Λ : ℤ)),
    second_beck_identity_zero hr (m - s)]

/-! ### Augmented fiber families $\mathcal{D}^{\hat{\beta}}_{j,r}(m)$ and
$\mathcal{D}^{\beta^*}_{j+1,r}(m)$ -/

/-- Same-stratum augmented fiber set $\mathcal{D}^{\hat{\beta}}_{j,r}(m)$. -/
noncomputable def repeatedAugmentedSameSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) : Finset (ColoredPartition id m) :=
  (nColorRepeatedSet j r m).filter fun Λ ↦ β.parts ≤ repeatedMultipleMultiset r Λ ∧
    (repeatedMultipleMultiset r Λ - β.parts).card = r ∧
    ∀ x ∈ repeatedMultipleMultiset r Λ - β.parts,
      2 * r ≤ Λ.parts.count x ∧ ¬ r ∣ Λ.parts.count x

/-- Definitional unfolding of `repeatedAugmentedSameSet`. -/
theorem repeatedAugmentedSameSet_def (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    repeatedAugmentedSameSet j r m β = (nColorRepeatedSet j r m).filter fun Λ ↦
      β.parts ≤ repeatedMultipleMultiset r Λ ∧
      (repeatedMultipleMultiset r Λ - β.parts).card = r ∧
      ∀ x ∈ repeatedMultipleMultiset r Λ - β.parts,
        2 * r ≤ Λ.parts.count x ∧ ¬ r ∣ Λ.parts.count x := by rfl

@[simp, grind =] theorem mem_repeatedAugmentedSameSet {j r m s : ℕ}
    {β : ColoredPartition id s} {Λ : ColoredPartition id m} :
    Λ ∈ repeatedAugmentedSameSet j r m β ↔
      numRepeatedParts r Λ = j ∧ β.parts ≤ repeatedMultipleMultiset r Λ ∧
        (repeatedMultipleMultiset r Λ - β.parts).card = r ∧
        ∀ x ∈ repeatedMultipleMultiset r Λ - β.parts,
          2 * r ≤ Λ.parts.count x ∧ ¬ r ∣ Λ.parts.count x := by
  simp [repeatedAugmentedSameSet_def]

/-- Next-stratum augmented fiber set $\mathcal{D}^{\beta^*}_{j+1,r}(m)$. -/
noncomputable def repeatedAugmentedNextSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) : Finset (ColoredPartition id m) :=
  (nColorRepeatedSet (j + 1) r m).filter fun Λ ↦ β.parts ≤ repeatedMultipleMultiset r Λ ∧
    ∀ x ∈ repeatedMultipleMultiset r Λ - β.parts, r < Λ.parts.count x ∧ Λ.parts.count x < 2 * r

/-- Definitional unfolding of `repeatedAugmentedNextSet`. -/
theorem repeatedAugmentedNextSet_def (j r m : ℕ) {s : ℕ} (β : ColoredPartition id s) :
    repeatedAugmentedNextSet j r m β = (nColorRepeatedSet (j + 1) r m).filter fun Λ ↦
      β.parts ≤ repeatedMultipleMultiset r Λ ∧
      ∀ x ∈ repeatedMultipleMultiset r Λ - β.parts,
        r < Λ.parts.count x ∧ Λ.parts.count x < 2 * r := by rfl

@[simp, grind =] theorem mem_repeatedAugmentedNextSet {j r m s : ℕ}
    {β : ColoredPartition id s} {Λ : ColoredPartition id m} :
    Λ ∈ repeatedAugmentedNextSet j r m β ↔
      numRepeatedParts r Λ = j + 1 ∧ β.parts ≤ repeatedMultipleMultiset r Λ ∧
        ∀ x ∈ repeatedMultipleMultiset r Λ - β.parts,
          r < Λ.parts.count x ∧ Λ.parts.count x < 2 * r := by
  simp [repeatedAugmentedNextSet_def]

/-- `repeatedAugmentedSameSet j r m β` and `repeatedAugmentedNextSet j r m β` are disjoint. -/
theorem disjoint_repeatedAugmentedSameSet_repeatedAugmentedNextSet (j r m : ℕ) {s : ℕ}
    (β : ColoredPartition id s) :
    Disjoint (repeatedAugmentedSameSet j r m β) (repeatedAugmentedNextSet j r m β) := by
  rw [Finset.disjoint_left]; intro Λ h₁ h₂
  have hc₁ := (mem_repeatedAugmentedSameSet.mp h₁).1
  have hc₂ := (mem_repeatedAugmentedNextSet.mp h₂).1; omega

private def addPartsPartition {m s : ℕ} (hs : s ≤ m) (μ : ColoredPartition id (m - s))
    (β : ColoredPartition id s) : ColoredPartition id m where
  parts := μ.parts + β.parts
  parts_pos hp := (Multiset.mem_add.mp hp).elim μ.parts_pos β.parts_pos
  parts_color hp := (Multiset.mem_add.mp hp).elim μ.parts_color β.parts_color
  parts_sum := by
    rw [Multiset.map_add, Multiset.sum_add, μ.parts_sum, β.parts_sum]; exact Nat.sub_add_cancel hs

private def subPartsPartition {m s : ℕ} (Λ : ColoredPartition id m) (β : ColoredPartition id s)
    (hsub : β.parts ≤ Λ.parts) : ColoredPartition id (m - s) where
  parts := Λ.parts - β.parts
  parts_pos hp := Λ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)
  parts_color hp := Λ.parts_color (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)
  parts_sum := by
    have hsum := congrArg (fun a : Multiset (ℕ × ℕ) ↦ (a.map Prod.fst).sum)
      (Multiset.sub_add_cancel hsub)
    simp only [Multiset.map_add, Multiset.sum_add, β.parts_sum, Λ.parts_sum] at hsum; omega

private lemma dvd_count_pure {j r s : ℕ} {β : ColoredPartition id s}
    (hβ : β ∈ pureRepeatedMultipleSet j r s) (p : ℕ × ℕ) : r ∣ β.parts.count p := by
  by_cases hp : p ∈ β.parts
  · exact (mem_pureRepeatedMultipleSet.mp hβ).1 p hp
  · rw [Multiset.count_eq_zero.mpr hp]; exact dvd_zero r

private lemma repeatedMultipleMultiset_addParts {j r m s : ℕ} (hr : 1 ≤ r) (hs : s ≤ m)
    (μ : ColoredPartition id (m - s)) {β : ColoredPartition id s}
    (hβ : β ∈ pureRepeatedMultipleSet j r s) :
    repeatedMultipleMultiset r (addPartsPartition hs μ β) =
      repeatedMultipleMultiset r μ + β.parts := by
  rw [Multiset.ext]; intro p; rw [count_repeatedMultipleMultiset,
    Multiset.count_add, count_repeatedMultipleMultiset]
  change r * ((μ.parts + β.parts).count p / r) = _; rw [Multiset.count_add]
  obtain ⟨k, hk⟩ := dvd_count_pure hβ p
  rw [hk, mul_comm r k, Nat.add_mul_div_right _ _ hr, mul_add, mul_comm k r]

private lemma repeatedMultipleMultiset_subParts {j r m s : ℕ} (hr : 1 ≤ r)
    {Λ : ColoredPartition id m} {β : ColoredPartition id s}
    (hsub : β.parts ≤ repeatedMultipleMultiset r Λ) (hβ : β ∈ pureRepeatedMultipleSet j r s) :
    repeatedMultipleMultiset r
        (subPartsPartition Λ β (hsub.trans (repeatedMultipleMultiset_le r Λ))) =
      repeatedMultipleMultiset r Λ - β.parts := by
  rw [Multiset.ext]; intro p; rw [count_repeatedMultipleMultiset,
    Multiset.count_sub, count_repeatedMultipleMultiset]
  change r * ((Λ.parts - β.parts).count p / r) = _; rw [Multiset.count_sub]
  obtain ⟨k, hk⟩ := dvd_count_pure hβ p
  have hle_rep : β.parts.count p ≤ r * (Λ.parts.count p / r) := by
    simpa [count_repeatedMultipleMultiset] using Multiset.le_iff_count.mp hsub p
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle_rep.trans (Nat.mul_div_le _ r))
  rw [show Λ.parts.count p - β.parts.count p = d by omega, hd, hk, mul_comm r k,
    add_comm (k * r) d, Nat.add_mul_div_right _ _ hr, mul_add, mul_comm k r, Nat.add_sub_cancel]

private lemma div_eq_one_of_between {r c : ℕ} (hr : 1 ≤ r) (hgt : r < c) (hlt : c < 2 * r) :
    c / r = 1 :=
  le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith)))
    ((Nat.le_div_iff_mul_le hr).mpr (by linarith))

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α] {s : Multiset α} {n : ℕ} {a : α}
    (h : n ≤ s.count a) : Multiset.replicate n a ≤ s := by
  rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
  split_ifs with hx <;> [exact hx ▸ h; exact Nat.zero_le _]

private lemma eq_replicate_of_dvd_count_of_card_eq {α : Type*} [DecidableEq α]
    {D : Multiset α} {r : ℕ} (hr : 1 ≤ r) (hdvd : ∀ x, r ∣ D.count x) (hcard : D.card = r) :
    ∃ q, D = Multiset.replicate r q := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero (fun h0 : D = 0 ↦ by
    rw [h0, Multiset.card_zero] at hcard; omega)
  obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp
    (replicate_le_of_le_count (Nat.le_of_dvd (Multiset.count_pos.mpr hq) (hdvd q)))
  have hc := congrArg Multiset.card hrest
  rw [Multiset.card_add, Multiset.card_replicate, hcard] at hc
  rw [Multiset.card_eq_zero.mp (show rest.card = 0 by omega), add_zero] at hrest; exact ⟨q, hrest⟩

private lemma replicate_eq_inj {α : Type*} {r : ℕ} (hr : 1 ≤ r) {q₁ q₂ : α}
    (h : Multiset.replicate r q₁ = Multiset.replicate r q₂) : q₁ = q₂ :=
  (Multiset.mem_replicate.mp (h ▸ Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)).2

private lemma sameFiber_diff_eq_replicate {j r m s : ℕ}
    {β : ColoredPartition id s} (hβ : β ∈ pureRepeatedMultipleSet j r s)
    {Λ : ColoredPartition id m} (hΛ : Λ ∈ repeatedAugmentedSameSet j r m β) (hr : 2 ≤ r) :
    ∃ q, repeatedMultipleMultiset r Λ - β.parts = Multiset.replicate r q ∧
      2 * r ≤ Λ.parts.count q ∧ ¬ r ∣ Λ.parts.count q := by
  obtain ⟨_, _, hcard_r, hcond⟩ := mem_repeatedAugmentedSameSet.mp hΛ
  have hdvd_D : ∀ x, r ∣ (repeatedMultipleMultiset r Λ - β.parts).count x := fun x ↦ by
    rw [Multiset.count_sub, count_repeatedMultipleMultiset]
    exact Nat.dvd_sub (dvd_mul_right r _) (dvd_count_pure hβ x)
  obtain ⟨q, hq_eq⟩ := eq_replicate_of_dvd_count_of_card_eq (by omega) hdvd_D hcard_r
  obtain ⟨hq2r, hqnd⟩ := hcond q (hq_eq ▸ Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  exact ⟨q, hq_eq, hq2r, hqnd⟩

private lemma nextFiber_diff_eq_replicate {j r m s : ℕ}
    {β : ColoredPartition id s} (hβ : β ∈ pureRepeatedMultipleSet j r s)
    {Λ : ColoredPartition id m} (hΛ : Λ ∈ repeatedAugmentedNextSet j r m β) (hr : 2 ≤ r) :
    ∃ q, repeatedMultipleMultiset r Λ - β.parts = Multiset.replicate r q ∧
      q ∉ β.parts ∧ r < Λ.parts.count q ∧ Λ.parts.count q < 2 * r := by
  obtain ⟨hnum, hsub, hmid⟩ := mem_repeatedAugmentedNextSet.mp hΛ
  have hβ_card : β.parts.toFinset.card = j := by
    rw [← numDistinctParts_def]; exact (mem_pureRepeatedMultipleSet.mp hβ).2
  have hΛ_card : (repeatedMultipleMultiset r Λ).toFinset.card = j + 1 :=
    card_toFinset_repeatedMultipleMultiset (by omega) (mem_nColorRepeatedSet.mpr hnum)
  set D := repeatedMultipleMultiset r Λ - β.parts
  have hnot_β : ∀ x ∈ D, x ∉ β.parts := fun x hx hxβ ↦ by
    obtain ⟨hgt, hlt2⟩ := hmid x hx
    have hdiv1 := div_eq_one_of_between (by omega) hgt hlt2
    have hβ_ge : r ≤ β.parts.count x :=
      Nat.le_of_dvd (Multiset.count_pos.mpr hxβ) ((mem_pureRepeatedMultipleSet.mp hβ).1 x hxβ)
    refine (Multiset.count_pos.mpr hx).ne' ?_
    simp only [D, Multiset.count_sub, count_repeatedMultipleMultiset, hdiv1, mul_one]; omega
  have hdisj : Disjoint D.toFinset β.parts.toFinset := Finset.disjoint_left.mpr fun x hxD hxβ ↦
    hnot_β x (Multiset.mem_toFinset.mp hxD) (Multiset.mem_toFinset.mp hxβ)
  have hunion : D.toFinset ∪ β.parts.toFinset = (repeatedMultipleMultiset r Λ).toFinset := by
    rw [← Multiset.toFinset_add, Multiset.sub_add_cancel hsub]
  have hc := Finset.card_union_of_disjoint hdisj; rw [hunion, hΛ_card, hβ_card] at hc
  obtain ⟨q, hq_fin⟩ := Finset.card_eq_one.mp (show D.toFinset.card = 1 by omega)
  have hqD : q ∈ D := Multiset.mem_toFinset.mp (hq_fin ▸ Finset.mem_singleton_self q)
  have hq_not_β : q ∉ β.parts := hnot_β q hqD; obtain ⟨hq_gt, hq_lt2⟩ := hmid q hqD
  refine ⟨q, Multiset.ext.mpr fun x ↦ ?_, hq_not_β, hq_gt, hq_lt2⟩; rw [Multiset.count_replicate]
  by_cases hxq : q = x
  · subst hxq; simp [D, Multiset.count_eq_zero.mpr hq_not_β,
      div_eq_one_of_between (by omega) hq_gt hq_lt2]
  · simp only [hxq, ite_false, Multiset.count_eq_zero]
    exact fun hxD ↦ hxq (Finset.mem_singleton.mp (hq_fin ▸ Multiset.mem_toFinset.mpr hxD)).symm

/-- For `2 ≤ r`, `s ≤ m`, and `β ∈ pureRepeatedMultipleSet j r s`, the union map `μ ↦ μ ∪ β`
gives `|(repeatedAugmentedSameSet j r m β)| + |(repeatedAugmentedNextSet j r m β)| =
T_{1,r}(m - s)`. -/
theorem card_repeatedAugmentedSameSet_add_repeatedAugmentedNextSet {j r m s : ℕ} (hr : 2 ≤ r)
    (hs : s ≤ m) {β : ColoredPartition id s} (hβ : β ∈ pureRepeatedMultipleSet j r s) :
    (repeatedAugmentedSameSet j r m β).card + (repeatedAugmentedNextSet j r m β).card =
      nColorMidMultiplicityTotal 1 r (m - s) := by
  rw [← card_nColorMidMultiplicityByCount_one_eq r (m - s), ← Finset.card_union_of_disjoint
    (disjoint_repeatedAugmentedSameSet_repeatedAugmentedNextSet j r m β)]; symm
  have hβ_card : β.parts.toFinset.card = j := by
    rw [← numDistinctParts_def]; exact (mem_pureRepeatedMultipleSet.mp hβ).2
  refine Finset.card_bij (fun μ _ ↦ addPartsPartition hs μ β)
    (fun μ hμ ↦ by
      obtain ⟨q, _, hq_gt, hq_lt2, hlt_other⟩ :=
        exists_of_mem_nColorMidMultiplicityByCount_one hμ
      have hμ_rep_eq : repeatedMultipleMultiset r μ = Multiset.replicate r q := by
        rw [Multiset.ext]; intro x
        rw [count_repeatedMultipleMultiset, Multiset.count_replicate]
        by_cases hxq : q = x
        · subst hxq; simp [div_eq_one_of_between (by omega) hq_gt hq_lt2]
        · simp only [hxq, ite_false]
          rw [Nat.div_eq_of_lt (hlt_other x fun h ↦ hxq h.symm), mul_zero]
      let Λ := addPartsPartition hs μ β
      have hΛ_rep : repeatedMultipleMultiset r Λ = Multiset.replicate r q + β.parts := by
        rw [repeatedMultipleMultiset_addParts (by omega) hs μ hβ, hμ_rep_eq]
      have hsub_β : β.parts ≤ repeatedMultipleMultiset r Λ := hΛ_rep ▸ le_add_left le_rfl
      have hdiff : repeatedMultipleMultiset r Λ - β.parts = Multiset.replicate r q := by
        rw [hΛ_rep, Multiset.add_sub_cancel_right]
      have hΛ_num : numRepeatedParts r Λ = (insert q β.parts.toFinset).card := by
        rw [numRepeatedParts_def, ← toFinset_repeatedMultipleMultiset (by omega),
          hΛ_rep, Multiset.toFinset_add, Multiset.toFinset_replicate, ite_eq_right (by omega),
          Finset.singleton_union]
      rw [Finset.mem_union, mem_repeatedAugmentedSameSet, mem_repeatedAugmentedNextSet]
      by_cases hqβ : q ∈ β.parts
      · left; rw [hΛ_num, Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr hqβ), hβ_card]
        refine ⟨rfl, hsub_β, by rw [hdiff, Multiset.card_replicate], fun x hx ↦ ?_⟩
        rw [hdiff] at hx; rw [(Multiset.mem_replicate.mp hx).2]
        have hβ_ge : r ≤ β.parts.count q :=
          Nat.le_of_dvd (Multiset.count_pos.mpr hqβ) ((mem_pureRepeatedMultipleSet.mp hβ).1 q hqβ)
        have hcnt_Λ : Λ.parts.count q = μ.parts.count q + β.parts.count q :=
          Multiset.count_add q μ.parts β.parts
        refine ⟨by linarith, ?_⟩; rw [hcnt_Λ, Nat.dvd_add_left (dvd_count_pure hβ q)]
        rintro ⟨k, hk⟩; rcases k with _ | _ | k <;> nlinarith
      · right; rw [hΛ_num, Finset.card_insert_of_notMem (by simpa using hqβ), hβ_card, add_comm]
        refine ⟨rfl, hsub_β, fun x hx ↦ ?_⟩
        rw [hdiff] at hx; rw [(Multiset.mem_replicate.mp hx).2]
        have hcnt_Λ : Λ.parts.count q = μ.parts.count q := by
          change (μ.parts + β.parts).count q = _
          rw [Multiset.count_add, Multiset.count_eq_zero.mpr hqβ, add_zero]
        rw [hcnt_Λ]; exact ⟨hq_gt, hq_lt2⟩)
    (fun μ₁ _ μ₂ _ heq ↦
      ColoredPartition.ext (add_right_cancel (congrArg ColoredPartition.parts heq)))
    (fun Λ hΛ ↦ by
      have hsub_rep : β.parts ≤ repeatedMultipleMultiset r Λ := (Finset.mem_union.mp hΛ).elim
        (fun h ↦ (mem_repeatedAugmentedSameSet.mp h).2.1)
        (fun h ↦ (mem_repeatedAugmentedNextSet.mp h).2.1)
      have hsub_parts : β.parts ≤ Λ.parts := hsub_rep.trans (repeatedMultipleMultiset_le r Λ)
      let μ := subPartsPartition Λ β hsub_parts
      have hμ_rep : repeatedMultipleMultiset r μ = repeatedMultipleMultiset r Λ - β.parts :=
        repeatedMultipleMultiset_subParts (by omega) hsub_rep hβ
      have hq_ex : ∃ q, repeatedMultipleMultiset r μ = Multiset.replicate r q ∧
          r < μ.parts.count q ∧ μ.parts.count q < 2 * r := by
        rcases Finset.mem_union.mp hΛ with hsame | hnext
        · obtain ⟨q, hq_eq, _, hndvd⟩ := sameFiber_diff_eq_replicate hβ hsame hr
          have hμ_rep_q := hμ_rep.trans hq_eq
          have hdiv1 : μ.parts.count q / r = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
            (by simpa [count_repeatedMultipleMultiset] using
              congrArg (fun M : Multiset (ℕ × ℕ) ↦ M.count q) hμ_rep_q)
          have hge_r : r ≤ μ.parts.count q := by
            simpa [one_mul] using (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hdiv1.ge
          have hlt_2r : μ.parts.count q < 2 * r := by
            by_contra! hge2; have := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hge2; omega
          have hne_r : μ.parts.count q ≠ r := fun heq_r ↦ hndvd (by
            have hle_c := Multiset.le_iff_count.mp hsub_parts q
            have hadd_cnt : Λ.parts.count q = μ.parts.count q + β.parts.count q := by
              change Λ.parts.count q = (Λ.parts - β.parts).count q + β.parts.count q
              rw [Multiset.count_sub]; omega
            rw [hadd_cnt, heq_r]; exact dvd_add dvd_rfl (dvd_count_pure hβ q))
          exact ⟨q, hμ_rep_q, by omega, hlt_2r⟩
        · obtain ⟨q, hq_eq, hq_not_β, hq_gt, hq_lt2⟩ := nextFiber_diff_eq_replicate hβ hnext hr
          have hcnt_eq : μ.parts.count q = Λ.parts.count q := by
            change (Λ.parts - β.parts).count q = _
            rw [Multiset.count_sub, Multiset.count_eq_zero.mpr hq_not_β, Nat.sub_zero]
          exact ⟨q, hμ_rep.trans hq_eq, by omega, by omega⟩
      obtain ⟨q, hμ_rep_q, hq_gt, hq_lt2⟩ := hq_ex
      have hrep_fin : (repeatedMultipleMultiset r μ).toFinset = {q} := by
        rw [hμ_rep_q, Multiset.toFinset_replicate, ite_eq_right (by omega)]
      have hmid_fin : μ.parts.toFinset.filter
          (fun p ↦ r < μ.parts.count p ∧ μ.parts.count p < 2 * r) = {q} := by
        ext x; simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
        refine ⟨fun ⟨_, hx_gt, _⟩ ↦ ?_,
          fun h ↦ h ▸ ⟨Multiset.count_pos.mp (by omega), hq_gt, hq_lt2⟩⟩
        have hx_rep : x ∈ (repeatedMultipleMultiset r μ).toFinset := by
          rw [toFinset_repeatedMultipleMultiset (by omega), Finset.mem_filter,
            Multiset.mem_toFinset]
          exact ⟨Multiset.count_pos.mp (by omega), hx_gt.le⟩
        rwa [hrep_fin, Finset.mem_singleton] at hx_rep
      refine ⟨μ, ?_, ColoredPartition.ext (Multiset.sub_add_cancel hsub_parts)⟩
      rw [mem_nColorMidMultiplicityByCount, numRepeatedParts_def,
        ← toFinset_repeatedMultipleMultiset (by omega), hrep_fin,
        numMidMultiplicityParts_def, hmid_fin, Finset.card_singleton]
      exact ⟨rfl, rfl⟩)

/-! ### Double-counting identities, main theorem, and intended-domain benchmarks -/

private lemma sum_map_fst_le_of_le {s₁ s₂ : Multiset (ℕ × ℕ)} (hle : s₁ ≤ s₂) :
    (s₁.map Prod.fst).sum ≤ (s₂.map Prod.fst).sum := by
  obtain ⟨d, hd⟩ := Multiset.le_iff_exists_add.mp hle
  rw [hd, Multiset.map_add, Multiset.sum_add]; exact Nat.le_add_right _ _

private def subRepeatedPartition {r m : ℕ} (Λ : ColoredPartition id m)
    (M : Multiset (ℕ × ℕ)) (hM : M ≤ repeatedMultipleMultiset r Λ) :
    ColoredPartition id (M.map Prod.fst).sum where
  parts := M
  parts_pos hp := Λ.parts_pos (Multiset.mem_of_le (hM.trans (repeatedMultipleMultiset_le r Λ)) hp)
  parts_color hp :=
    Λ.parts_color (Multiset.mem_of_le (hM.trans (repeatedMultipleMultiset_le r Λ)) hp)
  parts_sum := rfl

private lemma sum_fst_le_of_le_repeated {r m : ℕ} {Λ : ColoredPartition id m}
    {M : Multiset (ℕ × ℕ)} (hM : M ≤ repeatedMultipleMultiset r Λ) :
    (M.map Prod.fst).sum ≤ m :=
  (sum_map_fst_le_of_le (hM.trans (repeatedMultipleMultiset_le r Λ))).trans Λ.parts_sum.le

private lemma sigma_coloredPartition_ext {s₁ s₂ : ℕ} {β₁ : ColoredPartition id s₁}
    {β₂ : ColoredPartition id s₂} (hs : s₁ = s₂) (hp : β₁.parts = β₂.parts) :
    (⟨s₁, β₁⟩ : Σ s : ℕ, ColoredPartition id s) = ⟨s₂, β₂⟩ := by
  subst hs; exact congrArg (Sigma.mk _) (ColoredPartition.ext hp)

private lemma parts_eq_of_sigma_eq {s₁ s₂ : ℕ} {β₁ : ColoredPartition id s₁}
    {β₂ : ColoredPartition id s₂}
    (h : (⟨s₁, β₁⟩ : Σ s : ℕ, ColoredPartition id s) = ⟨s₂, β₂⟩) : β₁.parts = β₂.parts := by
  obtain ⟨hs, hβ⟩ := Sigma.ext_iff.mp h
  dsimp only at hs hβ; subst hs; exact congrArg ColoredPartition.parts (eq_of_heq hβ)

private lemma sum_swap_pureRepeated {α : Type*} (j r m : ℕ) (S : Finset α)
    (f : ∀ {s : ℕ}, ColoredPartition id s → α → ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s, ∑ x ∈ S, f β x) =
      ∑ x ∈ S, ∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s, f β x := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_swap_pureRepeated_filter_card (j r m : ℕ) (S : Finset (ColoredPartition id m))
    (P : ∀ {s : ℕ}, ColoredPartition id s → ColoredPartition id m → Prop)
    [∀ s (β : ColoredPartition id s) (Λ : ColoredPartition id m), Decidable (P β Λ)] :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s,
      (S.filter fun Λ ↦ P β Λ).card) =
      ∑ Λ ∈ S, ((Finset.range (m + 1)).sigma fun s ↦
        (pureRepeatedMultipleSet j r s).filter fun β ↦ P β Λ).card := by
  simp_rw [Finset.card_filter]; rw [sum_swap_pureRepeated]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.card_filter _ _).symm

private lemma sub_sub_replicate_of_ge {Dmult : Multiset (ℕ × ℕ)} {r : ℕ} {q : ℕ × ℕ}
    (hle : r ≤ Dmult.count q) :
    Dmult - (Dmult - Multiset.replicate r q) = Multiset.replicate r q := by
  rw [Multiset.ext]; intro p; rw [Multiset.count_sub, Multiset.count_sub, Multiset.count_replicate]
  split_ifs with hp <;> [subst hp; skip] <;> omega

private lemma subRepeatedPartition_mem_pure {j r m : ℕ} {Λ : ColoredPartition id m} {q : ℕ × ℕ}
    (hcard : (repeatedMultipleMultiset r Λ - Multiset.replicate r q).toFinset.card = j) :
    subRepeatedPartition Λ (repeatedMultipleMultiset r Λ - Multiset.replicate r q)
      (Multiset.sub_le_self _ _) ∈ pureRepeatedMultipleSet j r
        ((repeatedMultipleMultiset r Λ - Multiset.replicate r q).map Prod.fst).sum := by
  rw [mem_pureRepeatedMultipleSet]
  refine ⟨fun p _ ↦ ?_, by rw [numDistinctParts_def]; exact hcard⟩
  change r ∣ (repeatedMultipleMultiset r Λ - Multiset.replicate r q).count p
  rw [Multiset.count_sub, count_repeatedMultipleMultiset, Multiset.count_replicate]
  split_ifs <;> [exact Nat.dvd_sub (dvd_mul_right r _) dvd_rfl; simp [dvd_mul_right]]

private lemma eq_sub_of_le_of_sub_eq {α : Type*} [DecidableEq α] {A B C : Multiset α}
    (hle : B ≤ A) (hsub : A - B = C) : B = A - C := by
  rw [← hsub, Multiset.ext]; intro x; have := Multiset.le_iff_count.mp hle x
  rw [Multiset.count_sub, Multiset.count_sub]; omega

/-- Double-counting identity for `repeatedAugmentedSameSet` (`2 ≤ r`). -/
theorem sum_card_repeatedAugmentedSameSet_eq {r : ℕ} (hr : 2 ≤ r) (j m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s,
      (repeatedAugmentedSameSet j r m β).card) =
      ∑ Λ ∈ nColorRepeatedSet j r m,
        (Λ.parts.toFinset.filter fun p ↦ 2 * r ≤ Λ.parts.count p ∧ ¬ r ∣ Λ.parts.count p).card := by
  classical
  simp_rw [repeatedAugmentedSameSet_def]; rw [sum_swap_pureRepeated_filter_card]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  let Dmult := repeatedMultipleMultiset r Λ
  have hD_card : Dmult.toFinset.card = j := card_toFinset_repeatedMultipleMultiset (by omega) hΛ
  symm; refine Finset.card_bij
    (fun q _ ↦ ⟨((Dmult - Multiset.replicate r q).map Prod.fst).sum,
      subRepeatedPartition Λ (Dmult - Multiset.replicate r q) (Multiset.sub_le_self _ _)⟩)
    (fun q hq ↦ by
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hq; obtain ⟨_, hq2r, hqnd⟩ := hq
      have hdiv2 : 2 ≤ Λ.parts.count q / r :=
        (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by linarith)
      have hDcnt : 2 * r ≤ Dmult.count q := by
        simp only [Dmult, count_repeatedMultipleMultiset]; nlinarith
      have htoFin : (Dmult - Multiset.replicate r q).toFinset = Dmult.toFinset := by
        ext p; simp only [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_sub,
          Multiset.count_replicate]; split_ifs with hp <;> [ (subst hp; omega); rfl ]
      have hsub_eq := sub_sub_replicate_of_ge (by omega : r ≤ Dmult.count q)
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨Nat.lt_succ_of_le (sum_fst_le_of_le_repeated (Multiset.sub_le_self _ _)),
        subRepeatedPartition_mem_pure (by rw [htoFin, hD_card]), Multiset.sub_le_self _ _,
        by dsimp only [subRepeatedPartition]; rw [hsub_eq, Multiset.card_replicate], fun x hx ↦ ?_⟩
      dsimp only [subRepeatedPartition] at hx
      rw [hsub_eq] at hx; rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨hq2r, hqnd⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ by
      rw [Finset.mem_filter] at hq₁ hq₂
      have h1 : r ≤ Dmult.count q₁ := by
        have hd : 1 ≤ Λ.parts.count q₁ / r :=
          (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by linarith [hq₁.2.1])
        simp only [Dmult, count_repeatedMultipleMultiset]; nlinarith
      have h2 : r ≤ Dmult.count q₂ := by
        have hd : 1 ≤ Λ.parts.count q₂ / r :=
          (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by linarith [hq₂.2.1])
        simp only [Dmult, count_repeatedMultipleMultiset]; nlinarith
      have hp := parts_eq_of_sigma_eq heq; dsimp only [subRepeatedPartition] at hp
      exact replicate_eq_inj (by omega : 1 ≤ r)
        (by rw [← sub_sub_replicate_of_ge h1, hp, sub_sub_replicate_of_ge h2]))
    (fun ⟨s, β⟩ hy ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy
      obtain ⟨_, hβ_mem, hle_D, hcard_r, hcond⟩ := hy
      obtain ⟨q, hq_eq, hq2r, hqnd⟩ := sameFiber_diff_eq_replicate hβ_mem
        (mem_repeatedAugmentedSameSet.mpr ⟨mem_nColorRepeatedSet.mp hΛ, hle_D, hcard_r, hcond⟩) hr
      have hparts_eq := eq_sub_of_le_of_sub_eq hle_D hq_eq
      exact ⟨q, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), hq2r, hqnd⟩,
        sigma_coloredPartition_ext (by rw [← hparts_eq, β.parts_sum]) hparts_eq.symm⟩)

/-- Double-counting identity for `repeatedAugmentedNextSet` (`2 ≤ r`):
$\sum_{s=0}^m \sum_{\beta \in \mathcal{B}_{j,r}(s)} |\mathcal{D}^{\beta^*}_{j+1,r}(m)| =
T_{j+1,r}(m)$. -/
theorem sum_card_repeatedAugmentedNextSet_eq {r : ℕ} (hr : 2 ≤ r) (j m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s,
      (repeatedAugmentedNextSet j r m β).card) = nColorMidMultiplicityTotal (j + 1) r m := by
  classical
  rw [nColorMidMultiplicityTotal_def]
  simp_rw [repeatedAugmentedNextSet_def, numMidMultiplicityParts_def]
  rw [sum_swap_pureRepeated_filter_card]; refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  let Dmult := repeatedMultipleMultiset r Λ
  have hD_card : Dmult.toFinset.card = j + 1 := card_toFinset_repeatedMultipleMultiset (by omega) hΛ
  symm; refine Finset.card_bij
    (fun q _ ↦ ⟨((Dmult - Multiset.replicate r q).map Prod.fst).sum,
      subRepeatedPartition Λ (Dmult - Multiset.replicate r q) (Multiset.sub_le_self _ _)⟩)
    (fun q hq ↦ by
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hq; obtain ⟨_, hq_gt, hq_lt2⟩ := hq
      have hDcnt : Dmult.count q = r := by
        simp [Dmult, div_eq_one_of_between (by omega) hq_gt hq_lt2]
      have htoFin : (Dmult - Multiset.replicate r q).toFinset = Dmult.toFinset.erase q := by
        ext p; simp only [Multiset.mem_toFinset, Finset.mem_erase, ← Multiset.count_pos,
          Multiset.count_sub, Multiset.count_replicate]
        by_cases hp : q = p <;> [ (subst hp; simp [hDcnt]); simp [hp, Ne.symm hp] ]
      have hM_card : (Dmult - Multiset.replicate r q).toFinset.card = j := by
        rw [htoFin, Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (by omega))), hD_card, Nat.add_sub_cancel]
      have hsub_eq := sub_sub_replicate_of_ge hDcnt.ge
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨Nat.lt_succ_of_le (sum_fst_le_of_le_repeated (Multiset.sub_le_self _ _)),
        subRepeatedPartition_mem_pure hM_card, Multiset.sub_le_self _ _, fun x hx ↦ ?_⟩
      dsimp only [subRepeatedPartition] at hx
      rw [hsub_eq] at hx; rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨hq_gt, hq_lt2⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ by
      rw [Finset.mem_filter] at hq₁ hq₂
      have h1 : Dmult.count q₁ = r := by
        simp [Dmult, div_eq_one_of_between (by omega) hq₁.2.1 hq₁.2.2]
      have h2 : Dmult.count q₂ = r := by
        simp [Dmult, div_eq_one_of_between (by omega) hq₂.2.1 hq₂.2.2]
      have hp := parts_eq_of_sigma_eq heq; dsimp only [subRepeatedPartition] at hp
      exact replicate_eq_inj (by omega : 1 ≤ r)
        (by rw [← sub_sub_replicate_of_ge h1.ge, hp, sub_sub_replicate_of_ge h2.ge]))
    (fun ⟨s, β⟩ hy ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy
      obtain ⟨_, hβ_mem, hle_D, hmid⟩ := hy
      obtain ⟨q, hq_eq, _, hq_gt, hq_lt2⟩ := nextFiber_diff_eq_replicate hβ_mem
        (mem_repeatedAugmentedNextSet.mpr ⟨mem_nColorRepeatedSet.mp hΛ, hle_D, hmid⟩) hr
      have hparts_eq := eq_sub_of_le_of_sub_eq hle_D hq_eq
      exact ⟨q, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), hq_gt, hq_lt2⟩,
        sigma_coloredPartition_ext (by rw [← hparts_eq, β.parts_sum]) hparts_eq.symm⟩)

/-- Decomposition of the $T_{1,r}(m - s)$ double sum (`2 ≤ r`):
$\sum_{s=0}^m \sum_{\beta \in \mathcal{B}_{j,r}(s)} T_{1,r}(m - s) =
\sum_{s=0}^m \sum_{\beta \in \mathcal{B}_{j,r}(s)} |\mathcal{D}^{\hat{\beta}}_{j,r}(m)| +
T_{j+1,r}(m)$. -/
theorem sum_nColorMidMultiplicityTotal_one_eq {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (∑ s ∈ Finset.range (m + 1), ∑ _β ∈ pureRepeatedMultipleSet j r s,
      nColorMidMultiplicityTotal 1 r (m - s)) =
      (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s,
        (repeatedAugmentedSameSet j r m β).card) + nColorMidMultiplicityTotal (j + 1) r m := by
  have h1 : (∑ s ∈ Finset.range (m + 1), ∑ _β ∈ pureRepeatedMultipleSet j r s,
      nColorMidMultiplicityTotal 1 r (m - s)) =
      ∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s,
        ((repeatedAugmentedSameSet j r m β).card + (repeatedAugmentedNextSet j r m β).card) :=
    Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun β hβ ↦
      (card_repeatedAugmentedSameSet_add_repeatedAugmentedNextSet hr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hβ).symm
  rw [h1, ← sum_card_repeatedAugmentedNextSet_eq hr j m, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_add_distrib

/-- Total $\bar{g}(\lambda)$ decomposition (`2 ≤ r`):
$\sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{g}(\lambda) =
\sum_{s=0}^m \sum_{\beta \in \mathcal{B}_{j,r}(s)} |\mathcal{D}^{\hat{\beta}}_{j,r}(m)| +
T_{j,r}(m)$. -/
theorem sum_numNonMultipleRepeatedParts_eq {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (∑ Λ ∈ nColorRepeatedSet j r m, numNonMultipleRepeatedParts r Λ) =
      (∑ s ∈ Finset.range (m + 1), ∑ β ∈ pureRepeatedMultipleSet j r s,
        (repeatedAugmentedSameSet j r m β).card) + nColorMidMultiplicityTotal j r m := by
  rw [sum_card_repeatedAugmentedSameSet_eq hr j m, nColorMidMultiplicityTotal_def,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  rw [numNonMultipleRepeatedParts_def, numMidMultiplicityParts_def, ← Finset.card_union_of_disjoint
    (by rw [Finset.disjoint_left]; intro p hp1 hp2; rw [Finset.mem_filter] at hp1 hp2; omega)]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨hp, hge, hnd⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h2r : 2 * r ≤ Λ.parts.count p
    · exact Or.inl ⟨hp, h2r, hnd⟩
    · have hne : Λ.parts.count p ≠ r := fun heq ↦ hnd (heq ▸ dvd_rfl)
      exact Or.inr ⟨hp, by omega, by omega⟩
  · rcases h with ⟨hp, h2r, hnd⟩ | ⟨hp, hgt, hlt2⟩
    · exact ⟨hp, by omega, hnd⟩
    · refine ⟨hp, hgt.le, ?_⟩; rintro ⟨k, hk⟩; rcases k with _ | _ | k <;> nlinarith

/-- **Second $n$-color Beck-type identity (combinatorial proof)**: for all `r ≥ 2` and `m, j ≥ 0`,
$T_{j+1,r}(m) - T_{j,r}(m) = \sum_{\lambda \in \mathcal{D}_{j,r}(m)} \bar{\ell}(\lambda) -
\sum_{\lambda \in \mathcal{O}_{j,r}(m)} \bar{\ell}(\lambda)$. -/
theorem second_beck_identity {r : ℕ} (hr : 2 ≤ r) (m j : ℕ) :
    (nColorMidMultiplicityTotal (j + 1) r m : ℤ) - (nColorMidMultiplicityTotal j r m : ℤ) =
      (∑ Λ ∈ nColorRepeatedSet j r m, (numDistinctParts Λ : ℤ)) -
        ∑ Λ ∈ nColorDivisibleSet j r m, (numDistinctParts Λ : ℤ) := by
  rw [sum_numDistinctParts_repeated_sub_divisible_eq hr m j]
  have htt := congrArg (Nat.cast (R := ℤ)) (sum_nColorMidMultiplicityTotal_one_eq hr m j)
  have hgg := congrArg (Nat.cast (R := ℤ)) (sum_numNonMultipleRepeatedParts_eq hr m j)
  push_cast at htt hgg; linarith

private def cp4 (s : Multiset (ℕ × ℕ)) (h₁ : ∀ {p}, p ∈ s → 0 < p.1 := by decide)
    (h₂ : ∀ {p}, p ∈ s → p.2 < id p.1 := by decide)
    (h₃ : (s.map Prod.fst).sum = 4 := by decide) : ColoredPartition id 4 := ⟨s, h₁, h₂, h₃⟩

private lemma univ_coloredPartition_four_eq :
    (Finset.univ : Finset (ColoredPartition id 4)) =
      {cp4 {(4, 0)}, cp4 {(4, 1)}, cp4 {(4, 2)}, cp4 {(4, 3)}, cp4 {(3, 0), (1, 0)},
       cp4 {(3, 1), (1, 0)}, cp4 {(3, 2), (1, 0)}, cp4 {(2, 0), (2, 0)}, cp4 {(2, 1), (2, 0)},
       cp4 {(2, 1), (2, 1)}, cp4 {(2, 0), (1, 0), (1, 0)}, cp4 {(2, 1), (1, 0), (1, 0)},
       cp4 {(1, 0), (1, 0), (1, 0), (1, 0)}} := by
  let S : Finset (ColoredPartition id 4) :=
    {cp4 {(4, 0)}, cp4 {(4, 1)}, cp4 {(4, 2)}, cp4 {(4, 3)}, cp4 {(3, 0), (1, 0)},
     cp4 {(3, 1), (1, 0)}, cp4 {(3, 2), (1, 0)}, cp4 {(2, 0), (2, 0)}, cp4 {(2, 1), (2, 0)},
     cp4 {(2, 1), (2, 1)}, cp4 {(2, 0), (1, 0), (1, 0)}, cp4 {(2, 1), (1, 0), (1, 0)},
     cp4 {(1, 0), (1, 0), (1, 0), (1, 0)}}
  have hcard : S.card = 13 := by decide
  symm; refine Finset.eq_of_subset_of_card_le (Finset.subset_univ S) ?_
  rw [Finset.card_univ, nColorPartition_initial_counts.2.2.2.2.1, hcard]

/-- Intended-domain benchmark evaluations of `second_beck_identity` at positive (`r = 2, m = 3,
j = 0`, value `1`), negative (`r = 2, m = 3, j = 1`, value `-1`), and odd-modulus (`r = 3, m = 4,
j = 0`, value `1`) parameters. -/
theorem second_beck_benchmark_evaluations :
    (nColorMidMultiplicityTotal 1 2 3 : ℤ) - (nColorMidMultiplicityTotal 0 2 3 : ℤ) = 1 ∧
      (∑ Λ ∈ nColorRepeatedSet 0 2 3, (numDistinctParts Λ : ℤ)) -
        ∑ Λ ∈ nColorDivisibleSet 0 2 3, (numDistinctParts Λ : ℤ) = 1 ∧
      (nColorMidMultiplicityTotal 2 2 3 : ℤ) - (nColorMidMultiplicityTotal 1 2 3 : ℤ) = -1 ∧
      (∑ Λ ∈ nColorRepeatedSet 1 2 3, (numDistinctParts Λ : ℤ)) -
        ∑ Λ ∈ nColorDivisibleSet 1 2 3, (numDistinctParts Λ : ℤ) = -1 ∧
      (nColorMidMultiplicityTotal 1 3 4 : ℤ) - (nColorMidMultiplicityTotal 0 3 4 : ℤ) = 1 ∧
      (∑ Λ ∈ nColorRepeatedSet 0 3 4, (numDistinctParts Λ : ℤ)) -
        ∑ Λ ∈ nColorDivisibleSet 0 3 4, (numDistinctParts Λ : ℤ) = 1 := by
  have hid230 := second_beck_identity (by omega : 2 ≤ 2) 3 0
  have hid231 := second_beck_identity (by omega : 2 ≤ 2) 3 1
  have hid340 := second_beck_identity (by omega : 2 ≤ 3) 4 0
  have ht123 : nColorMidMultiplicityTotal 1 2 3 = 1 := by
    rw [← card_nColorMidMultiplicityByCount_one_eq, nColorMidMultiplicityByCount_def,
      nColorRepeatedSet_def, ← nColorPartitions_three_enumeration.2]
    simp_rw [numRepeatedParts_def, numMidMultiplicityParts_def]
    decide
  have ht223 : nColorMidMultiplicityTotal 2 2 3 = 0 := by
    have hemp : nColorRepeatedSet 2 2 3 = ∅ := by
      rw [nColorRepeatedSet_def, ← nColorPartitions_three_enumeration.2]
      simp_rw [numRepeatedParts_def]; decide
    rw [nColorMidMultiplicityTotal_def, hemp, Finset.sum_empty]
  have ht134 : nColorMidMultiplicityTotal 1 3 4 = 1 := by
    rw [← card_nColorMidMultiplicityByCount_one_eq, nColorMidMultiplicityByCount_def,
      nColorRepeatedSet_def, univ_coloredPartition_four_eq]
    simp_rw [numRepeatedParts_def, numMidMultiplicityParts_def]
    decide
  have h230 : (nColorMidMultiplicityTotal 1 2 3 : ℤ) - nColorMidMultiplicityTotal 0 2 3 = 1 := by
    rw [ht123, nColorMidMultiplicityTotal_zero_left]; norm_num
  have h231 : (nColorMidMultiplicityTotal 2 2 3 : ℤ) - nColorMidMultiplicityTotal 1 2 3 = -1 := by
    rw [ht223, ht123]; norm_num
  have h340 : (nColorMidMultiplicityTotal 1 3 4 : ℤ) - nColorMidMultiplicityTotal 0 3 4 = 1 := by
    rw [ht134, nColorMidMultiplicityTotal_zero_left]; norm_num
  exact ⟨h230, hid230.symm.trans h230, h231, hid231.symm.trans h231, h340, hid340.symm.trans h340⟩

end Papers.arxiv_2607_27753
